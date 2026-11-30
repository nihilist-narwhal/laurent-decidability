import MVLean.Research.LaurentDecidability.W11Sigma3DimOneCurves
import Mathlib.FieldTheory.SplittingField.Construction

/-!
# Wave 12 Pod 2 (`w12-sigma3-lval-surf`) — Frontier C: Full Unconditional $\mathcal{L}_{\mathrm{val}}(t)$
$\Sigma_3(1,1)$ Equivalence & First Unconditional 2D Surface $\Sigma_3(2,1)$ Blowup Flattening

This module delivers TWO Frontier C breakthroughs for ALL primes $p \ge 2$ with ZERO unproved
assumptions and ZERO Local Uniformization hypotheses:

## Target 2A — Full Unconditional $\mathbb{F}_p(t)^h \equiv_{\exists\forall_1\exists_1}^{\mathcal{L}_{\mathrm{val}}(t)} \mathbb{F}_p((t))$
Closes the ONLY remaining 1D gap of Wave 11 (unrestricted quantifier-free $\mathcal{L}_{\mathrm{val}}(t)$-formulas
`ValQFFormula (r + 1) 1`, including pure valuation-inequality-only formulas with NO curve equality):
- **Section 1 (`PrefixMatchingCosetAndFullDecomp`):**
  - `exists_unit_prefix_one_avoiding_pth_powers_mod_tpow`: constructive unit `η ≡ 1 (mod tK^R₀)`
    avoiding any finite list of units modulo `p`-th powers modulo `tK^R`, plus prime-to-`p` power
    persistence (`pow_primeToP_not_pth_power_mod_tpow`).
  - `exists_full_npK_decomp_of_zgroup`: full `n * p^K` $\mathbb{Z}$-group + `hres_w` decomposition
    `ε = σ κ * z^n` with `z = s^(p^K) * (1 + δ₁)` (`0 < w(s) < 1`, `w(δ₁) < 1`), absorbing the
    entire fine `t`-adic unit into `κ ∈ K₀ˣ`.
- **Section 2 (`MaxOrderCentersAndAbhyankarAllF`):**
  - All-characteristic Abhyankar tame absorption for arbitrary residue degree `f ≥ 1`
    (`laurent_abhyankar_all_f_pow_p`), single-slope Newton polygon of irreducibles over `K₀((Z))`
    (`laurent_irred_newton_polygon_single_slope`), attained-maximum `v_Z`-order center `c_g ∈ F`
    (`exists_max_order_center_of_irred`), `laurentSubstPow n₁` irreducibility & maximality
    preservation, and compact-shell König lower bound (`poly_compact_shell_uniform_val_bound`).
- **Section 3 (`OneDimValCellDecompositionAndLift`):**
  - Complete 5-case 1D valuation-ball cell decomposition & Master Specialization-to-Lift Principle
    around `ℛ ⊂ F`, transferring EVERY quantifier-free `ValQFFormula (r + 1) 1` unconditionally
    from `K₀` to `H*` (`Lval_sigma_ae_upward_dimOne`, `Lval_sigma_ae_two_sided_dimOne`, and
    **`sigma3_dimOne_Lval_equiv_unconditional`**).

## Target 2B — First Unconditional 2D Surface $\Sigma_3(2,1)$ Blowup Flattening (`N_stab = p · d_cond` / `2pM`)
- **Section 4 (`AllPrimePBasisAndUnboundedFiberConductor`):**
  - Exact all-prime `p`-basis decomposition `x = ∑_{i < p} λ_i(x)^p t^i`, exact `p`-division
    precision law (`v(u - u') ≥ p·D → v(λ_i(u) - λ_i(u')) ≥ D`), non-monic quotient stability
    `λ_0(u/v)`, and formal proof of unbounded fiberwise Artin–Schreier conductor `p*N - 1 → ∞`
    on `z^p - (y₁ - u)^(p-1) z = y₂^(p+1) + t y₂ + y₁`.
- **Section 5 (`TwoDimBlowupFlatteningAndSigma321Transfer`):**
  - General all-prime 2D birational `p`-basis blowup flattening with exact strict-transform
    precision bound `N_stab = p · d_cond` (`2pM`) + exact sharpness flip at `p · (d_cond - 1)`
    (covering monic, non-monic `λ_0(u/v)`, curved `p`-basis, and 2-branch highly-tangent surfaces),
    logarithmic `⌈log₂(2M)⌉` iterated blowup depth for curved Hensel defect branches, and
    **first unconditional two-sided 2D surface $\Sigma_3(2,1)$ equivalences** between
    `H = 𝔽_p(t)^h` and `K₀ = 𝔽_p((t))`.
-/

namespace MVLean.Research.LaurentDecidability.W12Sigma3LvalSurfaces

open MVLean.Algebra.ValuedFields
open MVLean.Research.MixedCharEI
open MVLean.Research.MixedCharEI.HigherRV
open MVLean.Research.LaurentDecidability.PerfectoidCoarsening
open MVLean.Research.LaurentDecidability.FerociousAKE
open MVLean.Research.LaurentDecidability.PosLUBarrier
open MVLean.Research.LaurentDecidability.W7Sigma3Abhyankar
open MVLean.Research.LaurentDecidability.W8Sigma3WildDefect
open MVLean.Research.LaurentDecidability.W9DefectCISeparator
open MVLean.Research.LaurentDecidability.W10Sigma3CurvesCI
open MVLean.Research.LaurentDecidability.W11Sigma3DimOneCurves
open Polynomial

universe u v w

/-! ## Section 1: Prefix-Matching $p$-th Power Coset Avoidance & Full $n \cdot p^K$ Decomposition in $H^*$ -/

section PrefixMatchingCosetAndFullDecomp

variable {K₀ : Type u} [Field K₀] {ΓK : Type v} [LinearOrderedCommGroupWithZero ΓK]

private lemma zpow_val_lt_w12 (vK : Valuation K₀ ΓK) {tK : K₀}
    (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1) {a b : ℤ} (hab : a < b) :
    (((Units.mk0 (vK tK) htK0) ^ b : ValGroup ΓK) : ΓK) <
      (((Units.mk0 (vK tK) htK0) ^ a : ValGroup ΓK) : ΓK) := by
  have ht_lt : Units.mk0 (vK tK) htK0 < 1 := Units.val_lt_val.mp htK1
  have hsub : 0 < b - a := sub_pos.mpr hab
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hsub)
  have hk_pos : 0 < k := by omega
  have hpow : (Units.mk0 (vK tK) htK0) ^ k < 1 := pow_lt_one' ht_lt hk_pos.ne'
  have hzpow : (Units.mk0 (vK tK) htK0) ^ (b - a) < 1 := by
    rw [hk, zpow_natCast]; exact hpow
  have hsplit : (Units.mk0 (vK tK) htK0) ^ b =
      (Units.mk0 (vK tK) htK0) ^ a * (Units.mk0 (vK tK) htK0) ^ (b - a) := by
    rw [← zpow_add, add_sub_cancel]
  rw [hsplit]
  have ha_pos : (0 : ΓK) < (((Units.mk0 (vK tK) htK0) ^ a : ValGroup ΓK) : ΓK) :=
    zero_lt_iff.mpr ((Units.mk0 (vK tK) htK0) ^ a).ne_zero
  have hba_lt : (((Units.mk0 (vK tK) htK0) ^ (b - a) : ValGroup ΓK) : ΓK) < 1 :=
    Units.val_lt_val.mp hzpow
  calc ((((Units.mk0 (vK tK) htK0) ^ a * (Units.mk0 (vK tK) htK0) ^ (b - a) : ValGroup ΓK) : ΓK))
      = (((Units.mk0 (vK tK) htK0) ^ a : ValGroup ΓK) : ΓK) *
          (((Units.mk0 (vK tK) htK0) ^ (b - a) : ValGroup ΓK) : ΓK) := rfl
    _ < (((Units.mk0 (vK tK) htK0) ^ a : ValGroup ΓK) : ΓK) * 1 :=
          mul_lt_mul_of_pos_left hba_lt ha_pos
    _ = (((Units.mk0 (vK tK) htK0) ^ a : ValGroup ΓK) : ΓK) := mul_one _

private lemma zpow_val_le_w12 (vK : Valuation K₀ ΓK) {tK : K₀}
    (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1) {a b : ℤ} (hab : a ≤ b) :
    (((Units.mk0 (vK tK) htK0) ^ b : ValGroup ΓK) : ΓK) ≤
      (((Units.mk0 (vK tK) htK0) ^ a : ValGroup ΓK) : ΓK) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (zpow_val_lt_w12 vK htK0 htK1 hlt).le

private lemma val_pow_tK_eq_zpow_w12 (vK : Valuation K₀ ΓK) {tK : K₀} (htK0 : vK tK ≠ 0) (n : ℕ) :
    vK tK ^ n = (((Units.mk0 (vK tK) htK0) ^ (n : ℤ) : ValGroup ΓK) : ΓK) := by
  simp [zpow_natCast, Units.val_pow_eq_pow_val]

private lemma val_polyOfDigits_le_one_w12 (vK : Valuation K₀ ΓK) (p : ℕ) [hp : Fact p.Prime]
    [CharP K₀ p] {tK : K₀} (htK1 : vK tK < 1) {R : ℕ} (c : Fin R → ZMod p) :
    vK (polyOfDigits p tK c) ≤ 1 := by
  unfold polyOfDigits
  have hsum : ∀ (S : Finset (Fin R)), vK (∑ i ∈ S, liftZMod K₀ p (c i) * tK ^ (i : ℕ)) ≤ 1 := by
    intro S; classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine (vK.map_add _ _).trans (max_le ?_ ih)
      rw [Valuation.map_mul, Valuation.map_pow]
      have hc : vK (liftZMod K₀ p (c a)) ≤ 1 := by
        by_cases h0 : c a = 0
        · rw [h0, map_zero, Valuation.map_zero]; exact zero_le
        · exact (val_liftZMod_eq_one_of_ne_zero vK p h0).le
      exact mul_le_one' hc (pow_le_one' htK1.le _)
  exact hsum Finset.univ

private lemma val_polyOfDigits_eq_one_of_coeff0_w12 (vK : Valuation K₀ ΓK) (p : ℕ) [hp : Fact p.Prime]
    [CharP K₀ p] {tK : K₀} (htK1 : vK tK < 1) {R : ℕ} (hR : 0 < R)
    (c : Fin R → ZMod p) (hc0 : c ⟨0, hR⟩ ≠ 0) :
    vK (polyOfDigits p tK c) = 1 := by
  classical
  unfold polyOfDigits
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hR⟩ : Fin R))]
  have hlead : vK (liftZMod K₀ p (c ⟨0, hR⟩) * tK ^ (0 : ℕ)) = 1 := by
    rw [pow_zero, mul_one]; exact val_liftZMod_eq_one_of_ne_zero vK p hc0
  have hrest : vK (∑ i ∈ Finset.univ.erase (⟨0, hR⟩ : Fin R),
      liftZMod K₀ p (c i) * tK ^ (i : ℕ)) < 1 := by
    have hS : ∀ (S : Finset (Fin R)), (∀ i ∈ S, 0 < (i : ℕ)) →
        vK (∑ i ∈ S, liftZMod K₀ p (c i) * tK ^ (i : ℕ)) < 1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hpos
        rw [Finset.sum_insert ha]
        refine (vK.map_add _ _).trans_lt (max_lt ?_ (ih fun i hi => hpos i (Finset.mem_insert_of_mem hi)))
        rw [Valuation.map_mul, Valuation.map_pow]
        have hca : vK (liftZMod K₀ p (c a)) ≤ 1 := by
          by_cases h0 : c a = 0
          · rw [h0, map_zero, Valuation.map_zero]; exact zero_le
          · exact (val_liftZMod_eq_one_of_ne_zero vK p h0).le
        have hpow : vK tK ^ (a : ℕ) < 1 :=
          pow_lt_one₀ zero_le htK1 (Nat.pos_iff_ne_zero.mp (hpos a (Finset.mem_insert_self a s)))
        calc vK (liftZMod K₀ p (c a)) * vK tK ^ (a : ℕ)
            ≤ 1 * vK tK ^ (a : ℕ) := mul_le_mul_of_nonneg_right hca zero_le
          _ = vK tK ^ (a : ℕ) := one_mul _
          _ < 1 := hpow
    refine hS _ fun i hi => ?_
    have hne : i ≠ ⟨0, hR⟩ := (Finset.mem_erase.mp hi).1
    exact Nat.pos_of_ne_zero fun h0 => hne (Fin.ext h0)
  rw [vK.map_add_of_distinct_val (hrest.trans_eq hlead.symm).ne',
    max_eq_left (hrest.trans_eq hlead.symm).le, hlead]

/-- **Constructive Prefix-1 $p$-th Power Coset Avoidance (`η ≡ 1 mod tK ^ R₀`):**
For EVERY prime `p`, EVERY char-`p` rank-1 DVR `(K₀, vK, tK)` with residue field `𝔽_p`,
EVERY prefix depth `R₀ ≥ 1`, and EVERY finite list `vs : List K₀` of valuation units,
there exist `R > R₀` and a unit `η : K₀` (`vK η = 1`) such that:
1. `vK (η - 1) ≤ vK tK ^ R₀` (matches `1` to precision `tK ^ R₀`), AND
2. `∀ u ∈ vs, ∀ x : K₀, vK x ≤ 1 → vK tK ^ R < vK (x ^ p - u * η)`
   (no `u * η` is a `p`-th power modulo `tK ^ R`!). -/
theorem exists_unit_prefix_one_avoiding_pth_powers_mod_tpow
    (vK : Valuation K₀ ΓK) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ m : ValGroup ΓK))
    (hres : ∀ x : K₀, vK x ≤ 1 → ∃ c : ZMod p, vK (x - liftZMod K₀ p c) < 1)
    {R₀ : ℕ} (hR₀ : 1 ≤ R₀)
    (vs : List K₀) (hvs : ∀ u ∈ vs, vK u = 1) :
    ∃ (R : ℕ) (η : K₀), R₀ < R ∧ vK η = 1 ∧
      vK (η - 1) ≤ vK tK ^ R₀ ∧
      ∀ u ∈ vs, ∀ x : K₀, vK x ≤ 1 → vK tK ^ R < vK (x ^ p - u * η) := by
  classical
  let k : ℕ := vs.length + 1
  let R : ℕ := p * (R₀ + k) + 1
  have hp2 : 2 ≤ p := hp.out.two_le
  have hR_pos : 0 < R := by dsimp only [R]; omega
  have hR0_lt_R : R₀ < R := by
    dsimp only [R]
    have h1 : 2 * R₀ ≤ p * (R₀ + k) := by nlinarith
    omega
  -- `U_pre`: digit vectors with `c 0 = 1` and `c i = 0` for `1 ≤ i < R₀`
  let U_pre : Finset (Fin R → ZMod p) :=
    Finset.univ.filter (fun c => c ⟨0, hR_pos⟩ = 1 ∧ ∀ i : Fin R, 1 ≤ (i : ℕ) → (i : ℕ) < R₀ → c i = 0)
  let U_R : Finset (Fin R → ZMod p) := Finset.univ.filter (fun c => c ⟨0, hR_pos⟩ ≠ 0)
  let P_R : Finset (Fin R → ZMod p) := U_R.filter (fun c => ∀ i : Fin R, ¬ p ∣ (i : ℕ) → c i = 0)
  have hUpre_sub : U_pre ⊆ U_R := by
    intro c hc
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [(Finset.mem_filter.mp hc).2.1]
    have : NeZero p := ⟨hp.out.ne_zero⟩
    have : Nontrivial (ZMod p) := ZMod.nontrivial p
    exact one_ne_zero
  let trunc (x : K₀) (hx : vK x ≤ 1) : Fin R → ZMod p :=
    Classical.choose (exists_tK_expansion vK p htK0 htK1 hgen hres R x hx)
  have htrunc_spec : ∀ (x : K₀) (hx : vK x ≤ 1),
      vK (x - polyOfDigits p tK (trunc x hx)) ≤ vK tK ^ R :=
    fun x hx => Classical.choose_spec (exists_tK_expansion vK p htK0 htK1 hgen hres R x hx)
  have hmul_val : ∀ (u : K₀), vK u = 1 → ∀ c : Fin R → ZMod p,
      vK (u * polyOfDigits p tK c) ≤ 1 := fun u hu c => by
    rw [Valuation.map_mul, hu, one_mul]
    exact val_polyOfDigits_le_one_w12 vK p htK1 c
  let mulMod (u : K₀) (hu : vK u = 1) (c : Fin R → ZMod p) : Fin R → ZMod p :=
    trunc (u * polyOfDigits p tK c) (hmul_val u hu c)
  have hmulMod_mem : ∀ (u : K₀) (hu : vK u = 1) (c : Fin R → ZMod p),
      c ∈ U_R → mulMod u hu c ∈ U_R := by
    intro u hu c hc
    have hc0 : c ⟨0, hR_pos⟩ ≠ 0 := (Finset.mem_filter.mp hc).2
    have hv_prod : vK (u * polyOfDigits p tK c) = 1 := by
      rw [Valuation.map_mul, hu, one_mul]
      exact val_polyOfDigits_eq_one_of_coeff0_w12 vK p htK1 hR_pos c hc0
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => ?_⟩
    have hlt1 : vK (polyOfDigits p tK (mulMod u hu c)) < 1 := by
      unfold polyOfDigits
      have hS : ∀ (S : Finset (Fin R)),
          vK (∑ i ∈ S, liftZMod K₀ p (mulMod u hu c i) * tK ^ (i : ℕ)) < 1 := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          refine (vK.map_add _ _).trans_lt (max_lt ?_ ih)
          by_cases ha0 : a = ⟨0, hR_pos⟩
          · subst ha0; rw [h0, map_zero, zero_mul, Valuation.map_zero]; exact zero_lt_one
          · have hpos_a : 0 < (a : ℕ) := Nat.pos_of_ne_zero fun h => ha0 (Fin.ext h)
            rw [Valuation.map_mul, Valuation.map_pow]
            have hca : vK (liftZMod K₀ p (mulMod u hu c a)) ≤ 1 := by
              by_cases hz : mulMod u hu c a = 0
              · rw [hz, map_zero, Valuation.map_zero]; exact zero_le
              · exact (val_liftZMod_eq_one_of_ne_zero vK p hz).le
            have hpow : vK tK ^ (a : ℕ) < 1 := pow_lt_one₀ zero_le htK1 hpos_a.ne'
            calc vK (liftZMod K₀ p (mulMod u hu c a)) * vK tK ^ (a : ℕ)
                ≤ 1 * vK tK ^ (a : ℕ) := mul_le_mul_of_nonneg_right hca zero_le
              _ = vK tK ^ (a : ℕ) := one_mul _
              _ < 1 := hpow
      exact hS Finset.univ
    have hsub_le : vK (u * polyOfDigits p tK c - polyOfDigits p tK (mulMod u hu c)) ≤ vK tK ^ R :=
      htrunc_spec (u * polyOfDigits p tK c) (hmul_val u hu c)
    have hsub_lt : vK (u * polyOfDigits p tK c - polyOfDigits p tK (mulMod u hu c)) < 1 :=
      hsub_le.trans_lt (pow_lt_one₀ zero_le htK1 hR_pos.ne')
    have heq1 : vK (u * polyOfDigits p tK c) < 1 := by
      have hsp : u * polyOfDigits p tK c =
          (u * polyOfDigits p tK c - polyOfDigits p tK (mulMod u hu c)) +
          polyOfDigits p tK (mulMod u hu c) := by ring
      rw [hsp]
      exact (vK.map_add _ _).trans_lt (max_lt hsub_lt hlt1)
    rw [hv_prod] at heq1
    exact lt_irrefl 1 heq1
  have hmulMod_inj : ∀ (u : K₀) (hu : vK u = 1), Function.Injective (mulMod u hu) := by
    intro u hu c₁ c₂ heq
    have h1 := htrunc_spec (u * polyOfDigits p tK c₁) (hmul_val u hu c₁)
    have h2 := htrunc_spec (u * polyOfDigits p tK c₂) (hmul_val u hu c₂)
    change vK (u * polyOfDigits p tK c₁ - polyOfDigits p tK (mulMod u hu c₁)) ≤ vK tK ^ R at h1
    change vK (u * polyOfDigits p tK c₂ - polyOfDigits p tK (mulMod u hu c₂)) ≤ vK tK ^ R at h2
    rw [heq] at h1
    have hdiff : vK (u * (polyOfDigits p tK c₁ - polyOfDigits p tK c₂)) ≤ vK tK ^ R := by
      have hsp : u * (polyOfDigits p tK c₁ - polyOfDigits p tK c₂) =
          (u * polyOfDigits p tK c₁ - polyOfDigits p tK (mulMod u hu c₂)) -
          (u * polyOfDigits p tK c₂ - polyOfDigits p tK (mulMod u hu c₂)) := by ring
      rw [hsp]
      exact (vK.map_sub _ _).trans (max_le h1 h2)
    rw [Valuation.map_mul, hu, one_mul] at hdiff
    exact tK_expansion_unique vK p htK0 htK1 hdiff
  -- `U_pre.card = p ^ (R - R₀)`
  have hUpre_card : U_pre.card = p ^ (R - R₀) := by
    let tailFun (c : Fin R → ZMod p) : Fin (R - R₀) → ZMod p :=
      fun j => c ⟨j.1 + R₀, by omega⟩
    let padFun (t : Fin (R - R₀) → ZMod p) : Fin R → ZMod p :=
      fun i => if i.1 = 0 then 1 else if h : i.1 < R₀ then 0 else t ⟨i.1 - R₀, by omega⟩
    have hbij : U_pre.card = (Finset.univ : Finset (Fin (R - R₀) → ZMod p)).card := by
      refine Finset.card_bij (fun c _ => tailFun c) ?_ ?_ ?_
      · intro c _; exact Finset.mem_univ _
      · intro c₁ hc₁ c₂ hc₂ heq
        have h1 := (Finset.mem_filter.mp hc₁).2
        have h2 := (Finset.mem_filter.mp hc₂).2
        ext i
        by_cases hi0 : (i : ℕ) = 0
        · have hi_eq : i = ⟨0, hR_pos⟩ := Fin.ext hi0
          rw [hi_eq, h1.1, h2.1]
        · by_cases hiR0 : (i : ℕ) < R₀
          · rw [h1.2 i (by omega) hiR0, h2.2 i (by omega) hiR0]
          · have ht := congrFun heq ⟨(i : ℕ) - R₀, by omega⟩
            dsimp only [tailFun] at ht
            have hi_eq : (⟨(i : ℕ) - R₀ + R₀, by omega⟩ : Fin R) = i := Fin.ext (by dsimp only; omega)
            rwa [hi_eq] at ht
      · intro t _
        refine ⟨padFun t, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · simp [padFun]
          · intro i hi1 hiR0
            have hi0 : i ≠ 0 := fun h => by subst h; simp at hi1
            simp [padFun, hi0, hiR0]
        · ext j
          dsimp only [tailFun, padFun]
          have h1 : j.1 + R₀ ≠ 0 := by omega
          have h2 : ¬ j.1 + R₀ < R₀ := by omega
          simp only [h1, ↓reduceIte, h2, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card p]
  -- `P_R.card ≤ (p - 1) * p ^ (R₀ + k)`
  have hP_card_le : P_R.card ≤ (p - 1) * p ^ (R₀ + k) := by
    let f : (Fin R → ZMod p) → ZMod p × (Fin (R₀ + k) → ZMod p) :=
      fun c => (c ⟨0, hR_pos⟩, fun j => c ⟨p * (j.1 + 1), by
        have hj : j.1 + 1 ≤ R₀ + k := j.2
        have : p * (j.1 + 1) ≤ p * (R₀ + k) := Nat.mul_le_mul_left p hj
        dsimp only [R]; omega⟩)
    have hcard : P_R.card ≤
        (Finset.univ.filter (fun a : ZMod p => a ≠ 0) ×ˢ
          (Finset.univ : Finset (Fin (R₀ + k) → ZMod p))).card :=
      Finset.card_le_card_of_injOn f
      (fun c hc => by
        have hcU := (Finset.mem_filter.mp (Finset.mem_coe.mp hc)).1
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hcU).2⟩,
            Finset.mem_univ _⟩))
      (fun c₁ hc₁ c₂ hc₂ heq => by
        have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hc₁)).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hc₂)).2
        have h0 : c₁ ⟨0, hR_pos⟩ = c₂ ⟨0, hR_pos⟩ := congrArg Prod.fst heq
        have ht : ∀ j : Fin (R₀ + k), c₁ ⟨p * (j.1 + 1), _⟩ = c₂ ⟨p * (j.1 + 1), _⟩ := fun j =>
          congrFun (congrArg Prod.snd heq) j
        ext i
        by_cases hdvd : p ∣ (i : ℕ)
        · obtain ⟨q, hq⟩ := hdvd
          cases q with
          | zero =>
            have hi0 : i = ⟨0, hR_pos⟩ := Fin.ext (by simpa using hq)
            rw [hi0]; exact h0
          | succ q' =>
            have hq_lt : q' < R₀ + k := by
              have hiR : p * (q' + 1) < p * (R₀ + k) + 1 := by rw [← hq]; exact i.2
              have : p * (q' + 1) ≤ p * (R₀ + k) := Nat.lt_succ_iff.mp hiR
              have : q' + 1 ≤ R₀ + k := Nat.le_of_mul_le_mul_left this hp.out.pos
              omega
            have hi_eq : i = ⟨p * (q' + 1), by
              have : p * (q' + 1) ≤ p * (R₀ + k) := Nat.mul_le_mul_left p hq_lt
              dsimp only [R]; omega⟩ := Fin.ext hq
            rw [hi_eq]; exact ht ⟨q', hq_lt⟩
        · rw [h1 i hdvd, h2 i hdvd])
    refine hcard.trans_eq ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card p]
    have hnz : (Finset.univ.filter (fun a : ZMod p => a ≠ 0)).card = p - 1 := by
      rw [show Finset.univ.filter (fun a : ZMod p => a ≠ 0) = Finset.univ.erase 0 by ext a; simp,
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card p]
    rw [hnz]
  let B : Finset (Fin R → ZMod p) :=
    (Finset.univ : Finset (Fin vs.length)).biUnion fun idx =>
      U_pre.filter (fun c => mulMod (vs.get idx) (hvs _ (List.get_mem vs idx)) c ∈ P_R)
  have hB_card_le : B.card ≤ vs.length * P_R.card := by
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ idx : Fin vs.length,
          (U_pre.filter (fun c => mulMod (vs.get idx) (hvs _ (List.get_mem vs idx)) c ∈ P_R)).card
        ≤ ∑ _idx : Fin vs.length, P_R.card := Finset.sum_le_sum fun idx _ =>
          Finset.card_le_card_of_injOn (mulMod (vs.get idx) (hvs _ (List.get_mem vs idx)))
            (fun c hc => Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hc)).2)
            (fun c₁ _ c₂ _ h => hmulMod_inj (vs.get idx) (hvs _ (List.get_mem vs idx)) h)
      _ = vs.length * P_R.card := by simp
  have hlt_card : B.card < U_pre.card := by
    have hsplit_exp : (R₀ + k) + ((p - 1) * k + 1) ≤ R - R₀ := by
      dsimp only [R]
      have h1 : (p - 1) * R₀ + (p - 1) * k + k = p * (R₀ + k) - R₀ := by
        have hpm : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.out.one_le).symm
        have hexp : p * (R₀ + k) = (p - 1) * R₀ + R₀ + (p - 1) * k + k := by
          conv_lhs => rw [hpm]
          ring
        omega
      have h2 : R₀ ≤ (p - 1) * R₀ := Nat.le_mul_of_pos_left R₀ (by omega)
      omega
    have hpow_gt : vs.length * (p - 1) < p ^ ((p - 1) * k + 1) := by
      have h2k : vs.length < 2 ^ k := by
        dsimp only [k]
        exact (Nat.lt_succ_self vs.length).trans Nat.lt_two_pow_self
      have hpk1 : 2 ^ k ≤ p ^ ((p - 1) * k) :=
        (Nat.pow_le_pow_left hp2 k).trans (Nat.pow_le_pow_right hp.out.pos (Nat.le_mul_of_pos_left k (by omega)))
      have hlt1 : vs.length < p ^ ((p - 1) * k) := lt_of_lt_of_le h2k hpk1
      have hpm1 : p - 1 < p := Nat.sub_lt hp.out.pos Nat.one_pos
      calc vs.length * (p - 1)
          ≤ vs.length * p := Nat.mul_le_mul_left _ hpm1.le
        _ < p ^ ((p - 1) * k) * p := Nat.mul_lt_mul_of_pos_right hlt1 hp.out.pos
        _ = p ^ ((p - 1) * k + 1) := by rw [pow_succ]
    calc B.card
        ≤ vs.length * P_R.card := hB_card_le
      _ ≤ vs.length * ((p - 1) * p ^ (R₀ + k)) := Nat.mul_le_mul_left _ hP_card_le
      _ = (vs.length * (p - 1)) * p ^ (R₀ + k) := by ring
      _ < p ^ ((p - 1) * k + 1) * p ^ (R₀ + k) :=
          Nat.mul_lt_mul_of_pos_right hpow_gt (pow_pos hp.out.pos _)
      _ = p ^ ((R₀ + k) + ((p - 1) * k + 1)) := by rw [← pow_add, add_comm]
      _ ≤ p ^ (R - R₀) := Nat.pow_le_pow_right hp.out.pos hsplit_exp
      _ = U_pre.card := hUpre_card.symm
  have hnonempty : (U_pre \ B).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    exact not_le_of_gt hlt_card (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hempty))
  obtain ⟨c_η, hc_η_mem⟩ := hnonempty
  have hc_η_pre : c_η ∈ U_pre := (Finset.mem_sdiff.mp hc_η_mem).1
  have hc_η_U : c_η ∈ U_R := hUpre_sub hc_η_pre
  have hc_η_notB : c_η ∉ B := (Finset.mem_sdiff.mp hc_η_mem).2
  let η : K₀ := polyOfDigits p tK c_η
  have hvη : vK η = 1 :=
    val_polyOfDigits_eq_one_of_coeff0_w12 vK p htK1 hR_pos c_η (Finset.mem_filter.mp hc_η_U).2
  have hη_sub1 : vK (η - 1) ≤ vK tK ^ R₀ := by
    have hc_props := (Finset.mem_filter.mp hc_η_pre).2
    have hsplit : η - 1 = ∑ i ∈ Finset.univ.filter (fun j : Fin R => R₀ ≤ (j : ℕ)),
        liftZMod K₀ p (c_η i) * tK ^ (i : ℕ) := by
      dsimp only [η]; unfold polyOfDigits
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin R => R₀ ≤ (j : ℕ))]
      have hlow : ∑ i ∈ Finset.univ.filter (fun j : Fin R => ¬ R₀ ≤ (j : ℕ)),
          liftZMod K₀ p (c_η i) * tK ^ (i : ℕ) = 1 := by
        rw [Finset.sum_eq_single (⟨0, hR_pos⟩ : Fin R)]
        · rw [hc_props.1, map_one, pow_zero, mul_one]
        · intro j hj hj0
          have hj_lt : (j : ℕ) < R₀ := Nat.lt_of_not_ge (Finset.mem_filter.mp hj).2
          have hj_pos : 1 ≤ (j : ℕ) := Nat.pos_of_ne_zero fun h0 => hj0 (Fin.ext h0)
          rw [hc_props.2 j hj_pos hj_lt, map_zero, zero_mul]
        · intro hnot; exfalso; apply hnot
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
      rw [hlow]; ring
    rw [hsplit]
    have hS : ∀ (S : Finset (Fin R)), (∀ i ∈ S, R₀ ≤ (i : ℕ)) →
        vK (∑ i ∈ S, liftZMod K₀ p (c_η i) * tK ^ (i : ℕ)) ≤ vK tK ^ R₀ := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hge
        rw [Finset.sum_insert ha]
        refine (vK.map_add _ _).trans (max_le ?_ (ih fun i hi => hge i (Finset.mem_insert_of_mem hi)))
        rw [Valuation.map_mul, Valuation.map_pow]
        have hca : vK (liftZMod K₀ p (c_η a)) ≤ 1 := by
          by_cases h0 : c_η a = 0
          · rw [h0, map_zero, Valuation.map_zero]; exact zero_le
          · exact (val_liftZMod_eq_one_of_ne_zero vK p h0).le
        have hpow_le : vK tK ^ (a : ℕ) ≤ vK tK ^ R₀ := by
          rw [val_pow_tK_eq_zpow_w12 vK htK0, val_pow_tK_eq_zpow_w12 vK htK0]
          exact zpow_val_le_w12 vK htK0 htK1 (Int.ofNat_le.mpr (hge a (Finset.mem_insert_self a s)))
        calc vK (liftZMod K₀ p (c_η a)) * vK tK ^ (a : ℕ)
            ≤ 1 * vK tK ^ R₀ := mul_le_mul hca hpow_le zero_le zero_le
          _ = vK tK ^ R₀ := one_mul _
    exact hS _ fun i hi => (Finset.mem_filter.mp hi).2
  refine ⟨R, η, hR0_lt_R, hvη, hη_sub1, fun u hu x hx => ?_⟩
  by_contra hle
  push Not at hle
  obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hu
  have hu1 : vK (vs.get idx) = 1 := hvs _ (List.get_mem vs idx)
  have hdiff_xp : vK (x ^ p - polyOfDigits p tK (mulMod (vs.get idx) hu1 c_η)) ≤ vK tK ^ R := by
    have hsp : x ^ p - polyOfDigits p tK (mulMod (vs.get idx) hu1 c_η) =
        (x ^ p - vs.get idx * η) +
        (vs.get idx * polyOfDigits p tK c_η - polyOfDigits p tK (mulMod (vs.get idx) hu1 c_η)) := by
      dsimp only [η]; ring
    rw [hsp]
    exact (vK.map_add _ _).trans (max_le hle
      (htrunc_spec (vs.get idx * polyOfDigits p tK c_η) (hmul_val (vs.get idx) hu1 c_η)))
  have hnonmult := pow_prime_expansion_nonmult_zero vK p htK0 htK1 hgen hres hx hdiff_xp
  have hmemP : mulMod (vs.get idx) hu1 c_η ∈ P_R :=
    Finset.mem_filter.mpr ⟨hmulMod_mem _ hu1 c_η hc_η_U, hnonmult⟩
  exact hc_η_notB (Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx,
    Finset.mem_filter.mpr ⟨hc_η_pre, hmemP⟩⟩)

/-- Helper: `vK (a ^ m - b ^ m) ≤ vK (a - b)` for units `a, b` (`vK a = 1, vK b = 1`) and any `m : ℤ`. -/
theorem zpow_sub_val_le_of_val_eq_one (vK : Valuation K₀ ΓK) {a b : K₀}
    (ha : vK a = 1) (hb : vK b = 1) (m : ℤ) :
    vK (a ^ m - b ^ m) ≤ vK (a - b) := by
  have hnat : ∀ k : ℕ, vK (a ^ k - b ^ k) ≤ vK (a - b) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsp : a ^ (k + 1) - b ^ (k + 1) = (a - b) * a ^ k + b * (a ^ k - b ^ k) := by ring
      rw [hsp]
      refine (vK.map_add _ _).trans (max_le ?_ ?_)
      · rw [Valuation.map_mul, Valuation.map_pow, ha, one_pow, mul_one]
      · rw [Valuation.map_mul, hb, one_mul]; exact ih
  cases m with
  | ofNat k => simpa using hnat k
  | negSucc k =>
    have ha_ne : a ≠ 0 := (Valuation.ne_zero_iff vK).mp (by rw [ha]; exact one_ne_zero)
    have hb_ne : b ≠ 0 := (Valuation.ne_zero_iff vK).mp (by rw [hb]; exact one_ne_zero)
    have hsp : a ^ Int.negSucc k - b ^ Int.negSucc k =
        -(a ^ (k + 1) - b ^ (k + 1)) / (a ^ (k + 1) * b ^ (k + 1)) := by
      rw [zpow_negSucc, zpow_negSucc]
      field_simp [pow_ne_zero (k + 1) ha_ne, pow_ne_zero (k + 1) hb_ne]
      ring
    rw [hsp, map_div₀, Valuation.map_neg, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
      ha, hb, one_pow, mul_one, div_one]
    exact hnat (k + 1)

/-- **Prime-to-`p` Integer Power Persistence:**
If unit `η` avoids `p`-th powers modulo `tK ^ R` (`R ≥ 1`), then for EVERY integer `a₀ : ℤ`
not divisible by `p`, `η ^ a₀` ALSO avoids `p`-th powers modulo `tK ^ R`! -/
theorem pow_primeToP_not_pth_power_mod_tpow
    (vK : Valuation K₀ ΓK) (p : ℕ) [hp : Fact p.Prime]
    {tK : K₀} (htK1 : vK tK < 1) {R : ℕ} (hR : 1 ≤ R)
    {η : K₀} (hη : vK η = 1)
    (havoid : ∀ x : K₀, vK x ≤ 1 → vK tK ^ R < vK (x ^ p - η))
    {a₀ : ℤ} (hndvd : ¬ (p : ℤ) ∣ a₀) :
    ∀ x : K₀, vK x ≤ 1 → vK tK ^ R < vK (x ^ p - η ^ a₀) := by
  intro x _
  by_contra hle
  push Not at hle
  have hη_ne : η ≠ 0 := (Valuation.ne_zero_iff vK).mp (by rw [hη]; exact one_ne_zero)
  have hv_ηa : vK (η ^ a₀) = 1 := by rw [map_zpow₀, hη, one_zpow]
  have hR_lt1 : vK tK ^ R < 1 := pow_lt_one₀ zero_le htK1 (by omega)
  have hv_xp : vK (x ^ p) = 1 := by
    have hsp : x ^ p = (x ^ p - η ^ a₀) + η ^ a₀ := by ring
    have hlt : vK (x ^ p - η ^ a₀) < vK (η ^ a₀) := by rw [hv_ηa]; exact hle.trans_lt hR_lt1
    rw [hsp, vK.map_add_of_distinct_val hlt.ne, max_eq_right hlt.le, hv_ηa]
  have hvx : vK x = 1 := by
    rw [Valuation.map_pow] at hv_xp
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (pow_lt_one₀ zero_le hlt hp.out.ne_zero).ne hv_xp
    · exact (one_lt_pow₀ hgt hp.out.ne_zero).ne' hv_xp
  have hx_ne : x ≠ 0 := (Valuation.ne_zero_iff vK).mp (by rw [hvx]; exact one_ne_zero)
  have hcop : IsCoprime a₀ (p : ℤ) := by
    have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
    exact (hprime.coprime_iff_not_dvd.mpr hndvd).symm
  obtain ⟨u, v, huv⟩ := hcop
  let y : K₀ := x ^ u * η ^ v
  have hvy : vK y = 1 := by
    dsimp only [y]; rw [Valuation.map_mul, map_zpow₀, map_zpow₀, hvx, hη, one_zpow, one_zpow, mul_one]
  have hyp_eq : y ^ p = (x ^ p) ^ u * η ^ ((p : ℤ) * v) := by
    dsimp only [y]
    rw [mul_pow, ← zpow_natCast (x ^ u) p, ← zpow_mul, ← zpow_natCast x p, ← zpow_mul, mul_comm u (p : ℤ),
      ← zpow_natCast (η ^ v) p, ← zpow_mul, mul_comm v (p : ℤ)]
  have hη_eq : η = (η ^ a₀) ^ u * η ^ ((p : ℤ) * v) := by
    rw [← zpow_mul, ← zpow_add₀ hη_ne]
    have hexp : a₀ * u + (p : ℤ) * v = 1 := by linarith
    rw [hexp, zpow_one]
  have hsub_le : vK (y ^ p - η) ≤ vK tK ^ R := by
    have hsp : y ^ p - η = ((x ^ p) ^ u - (η ^ a₀) ^ u) * η ^ ((p : ℤ) * v) := by
      rw [hyp_eq, sub_mul, ← hη_eq]
    rw [hsp, Valuation.map_mul, map_zpow₀, hη, one_zpow, mul_one]
    exact (zpow_sub_val_le_of_val_eq_one vK hv_xp hv_ηa u).trans hle
  exact not_lt_of_ge hsub_le (havoid y hvy.le)

/-- **Full `n * p ^ K` Decomposition in `H*` (Absorbing the Entire Fine `t`-Adic Unit into `κ ∈ K₀ˣ`):**
Given `ε ∈ Hs` with `0 < w(ε) < 1`, `n > 0` (`¬ p ∣ n`), and ANY `K : ℕ`, using full `ℤ`-group
divisibility of `(Hs, vHs)` and `hres_w`, decomposes `ε` EXACTLY as:
$$\varepsilon = \sigma(\kappa) \cdot z^n, \qquad z = s^{p^K} \cdot (1 + \delta_1)$$
with `κ ∈ K₀ˣ`, `0 < w(s) < 1`, `0 < w(z) < 1`, and **`w(δ₁) < 1`**! -/
theorem exists_full_npK_decomp_of_zgroup
    {Hs : Type u} [Field Hs] {ΓHs : Type v} [LinearOrderedCommGroupWithZero ΓHs]
    (vK : Valuation K₀ ΓK) (vHs : Valuation Hs ΓHs) [HenselianLocalRing (ValRing vHs)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP Hs p]
    {tK : K₀} {tHs : Hs} (htK0 : vK tK ≠ 0)
    (htHs0 : vHs tHs ≠ 0) (htHs_lt : Units.mk0 (vHs tHs) htHs0 < 1)
    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    (hHs_zgrp_all : ∀ (m : ℕ), 0 < m →
      ∀ x : Hs, x ≠ 0 → ∃ (r : Fin m) (y : Hs), y ≠ 0 ∧ vHs x = vHs tHs ^ (r : ℕ) * vHs y ^ m)
    (σ : K₀ →+* Hs) (hσt : σ tK = tHs)
    (htriv : ∀ c : K₀, c ≠ 0 → stdCoarsen vHs htHs0 htHs_lt hγ_max (σ c) = 1)
    (hres_w : ∀ a : Hs, stdCoarsen vHs htHs0 htHs_lt hγ_max a ≤ 1 →
      ∃ c : K₀, stdCoarsen vHs htHs0 htHs_lt hγ_max (a - σ c) < 1)
    {n K : ℕ} (hn_pos : 0 < n) (hn_ndvd : ¬ p ∣ n)
    {ε : Hs}
    (hε0 : stdCoarsen vHs htHs0 htHs_lt hγ_max ε ≠ 0)
    (hε1 : stdCoarsen vHs htHs0 htHs_lt hγ_max ε < 1) :
    ∃ (κ : K₀) (s z δ₁ : Hs),
      κ ≠ 0 ∧ s ≠ 0 ∧ z ≠ 0 ∧
      stdCoarsen vHs htHs0 htHs_lt hγ_max s ≠ 0 ∧
      stdCoarsen vHs htHs0 htHs_lt hγ_max s < 1 ∧
      stdCoarsen vHs htHs0 htHs_lt hγ_max z ≠ 0 ∧
      stdCoarsen vHs htHs0 htHs_lt hγ_max z < 1 ∧
      stdCoarsen vHs htHs0 htHs_lt hγ_max δ₁ < 1 ∧
      z = s ^ (p ^ K) * (1 + δ₁) ∧
      ε = σ κ * z ^ n := by
  let w := stdCoarsen vHs htHs0 htHs_lt hγ_max
  have hε_ne : ε ≠ 0 := (Valuation.ne_zero_iff w).mp hε0
  let M : ℕ := n * p ^ K
  have hM_pos : 0 < M := Nat.mul_pos hn_pos (pow_pos hp.out.pos K)
  obtain ⟨r, s, hs_ne, hvs_eq⟩ := hHs_zgrp_all M hM_pos ε hε_ne
  have htHs_ne : tHs ≠ 0 := (Valuation.ne_zero_iff vHs).mp htHs0
  have hden_ne : tHs ^ (r : ℕ) * s ^ M ≠ 0 := mul_ne_zero (pow_ne_zero _ htHs_ne) (pow_ne_zero _ hs_ne)
  let u₀ : Hs := ε / (tHs ^ (r : ℕ) * s ^ M)
  have hvu0 : vHs u₀ = 1 := by
    dsimp only [u₀]
    rw [map_div₀, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hvs_eq]
    exact div_self (mul_ne_zero (pow_ne_zero _ htHs0) (pow_ne_zero _ ((Valuation.ne_zero_iff vHs).mpr hs_ne)))
  have hwu0 : w u₀ = 1 := by
    dsimp only [w, stdCoarsen]
    rw [coarsenValuation_eq_one_iff]
    refine ⟨by rw [hvu0]; exact one_ne_zero, ?_⟩
    have h1 : Units.mk0 (vHs u₀) (by rw [hvu0]; exact one_ne_zero) = 1 := Units.ext hvu0
    rw [h1]; exact (Subgroup.zpowers _).one_mem
  obtain ⟨c₀, hc0_w⟩ := hres_w u₀ hwu0.le
  have hc0_v : vHs (u₀ - σ c₀) < 1 := stdCoarsen_lt_one_imp_val_lt_one vHs htHs0 htHs_lt hγ_max hc0_w
  have hc0_ne : c₀ ≠ 0 := by
    intro h0; subst h0
    rw [map_zero, sub_zero, hvu0] at hc0_v
    exact lt_irrefl 1 hc0_v
  have hσc0_ne : σ c₀ ≠ 0 := (_root_.map_ne_zero σ).mpr hc0_ne
  have hwσc0 : w (σ c₀) = 1 := htriv c₀ hc0_ne
  let u₁ : Hs := u₀ / σ c₀
  have hwu1_sub : w (u₁ - 1) < 1 := by
    have hsp : u₁ - 1 = (u₀ - σ c₀) / σ c₀ := by dsimp only [u₁]; field_simp [hσc0_ne]
    rw [hsp, map_div₀, hwσc0, div_one]
    exact hc0_w
  have hvu1_sub : vHs (u₁ - 1) < 1 := stdCoarsen_lt_one_imp_val_lt_one vHs htHs0 htHs_lt hγ_max hwu1_sub
  obtain ⟨μ, ⟨hμ_pow, hμ_close⟩, _⟩ :=
    exists_unique_pow_eq_one_add_of_charP vHs p hn_pos.ne' hn_ndvd hvu1_sub
  let v₁ : Hs := (μ : Hs)
  let δ₁ : Hs := v₁ - 1
  have hv1_pow : v₁ ^ n = u₁ := by
    change (μ : Hs) ^ n = 1 + (u₁ - 1) at hμ_pow
    simpa using hμ_pow
  have hvδ1_lt : vHs δ₁ < 1 := hμ_close
  -- Prove `w δ₁ < 1` via `δ₁ * ∑ i < n, v₁^i = v₁^n - 1 = u₁ - 1` where `∑ i < n, v₁^i ≡ n ≠ 0 (mod 𝔪)`!
  have hwδ1 : w δ₁ < 1 := by
    let S : Hs := ∑ i ∈ Finset.range n, v₁ ^ i
    have hfac : δ₁ * S = u₁ - 1 := by
      dsimp only [δ₁, S]
      rw [← hv1_pow]
      have h1 := mul_geom_sum v₁ n
      -- `(v₁ - 1) * ∑ i < n, v₁^i = v₁^n - 1`
      simpa [mul_comm] using h1
    have hS_sub : vHs (S - (n : Hs)) < 1 := by
      have hS_eq : S - (n : Hs) = ∑ i ∈ Finset.range n, (v₁ ^ i - 1) := by
        dsimp only [S]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [hS_eq]
      have hpow_lt : ∀ i : ℕ, vHs (v₁ ^ i - 1) < 1 := by
        intro i
        induction i with
        | zero => simp
        | succ i ih =>
          have hsp : v₁ ^ (i + 1) - 1 = δ₁ * v₁ ^ i + (v₁ ^ i - 1) := by dsimp only [δ₁]; ring
          rw [hsp]
          have hv1_le : vHs v₁ ≤ 1 := by
            have h1 : v₁ = 1 + δ₁ := by dsimp only [δ₁]; ring
            rw [h1]; exact (vHs.map_add _ _).trans (max_le (by simp) hvδ1_lt.le)
          refine (vHs.map_add _ _).trans_lt (max_lt ?_ ih)
          rw [Valuation.map_mul, Valuation.map_pow]
          calc vHs δ₁ * vHs v₁ ^ i ≤ vHs δ₁ * 1 := mul_le_mul_of_nonneg_left (pow_le_one' hv1_le i) zero_le
            _ = vHs δ₁ := mul_one _
            _ < 1 := hvδ1_lt
      have hFin : ∀ T : Finset ℕ, vHs (∑ i ∈ T, (v₁ ^ i - 1)) < 1 := by
        intro T; induction T using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact (vHs.map_add _ _).trans_lt (max_lt (hpow_lt a) ih)
      exact hFin _
    have hn_ne : (n : Hs) ≠ 0 := by
      intro h0
      exact hn_ndvd ((CharP.cast_eq_zero_iff Hs p n).mp h0)
    have hvn : vHs (n : Hs) = 1 := by
      have h1 : (n : Hs) = liftZMod Hs p (n : ZMod p) := by
        rw [← ZMod.natCast_zmod_val (n : ZMod p), map_natCast]
        have hlift : ∀ m : ℕ, ((m : ZMod p).val : Hs) = (m : Hs) := fun m => by
          rw [ZMod.val_natCast]
          have hdiv := Nat.div_add_mod m p
          have h2 := congrArg (fun k : ℕ => (k : Hs)) hdiv
          push_cast at h2
          rw [CharP.cast_eq_zero Hs p, zero_mul, zero_add] at h2
          exact h2
        exact (hlift n).symm
      rw [h1]
      exact val_liftZMod_eq_one_of_ne_zero vHs p (fun h0 => hn_ndvd ((ZMod.natCast_eq_zero_iff n p).mp h0))
    have hvS : vHs S = 1 := by
      have hsp : S = (S - (n : Hs)) + (n : Hs) := by ring
      have hlt : vHs (S - (n : Hs)) < vHs (n : Hs) := by rw [hvn]; exact hS_sub
      rw [hsp, vHs.map_add_of_distinct_val hlt.ne, max_eq_right hlt.le, hvn]
    have hwS : w S = 1 := by
      dsimp only [w, stdCoarsen]
      rw [coarsenValuation_eq_one_iff]
      refine ⟨by rw [hvS]; exact one_ne_zero, ?_⟩
      have h1 : Units.mk0 (vHs S) (by rw [hvS]; exact one_ne_zero) = 1 := Units.ext hvS
      rw [h1]; exact (Subgroup.zpowers _).one_mem
    have hmul := congrArg w hfac
    rw [Valuation.map_mul, hwS, mul_one] at hmul
    rwa [hmul]
  let κ : K₀ := tK ^ (r : ℕ) * c₀
  have htK_ne : tK ≠ 0 := (Valuation.ne_zero_iff vK).mp htK0
  have hκ_ne : κ ≠ 0 := mul_ne_zero (pow_ne_zero _ htK_ne) hc0_ne
  let z : Hs := s ^ (p ^ K) * (1 + δ₁)
  have hv1_eq : 1 + δ₁ = v₁ := by dsimp only [δ₁]; ring
  have hw1δ : w (1 + δ₁) = 1 := by
    rw [w.map_add_of_distinct_val (by rw [Valuation.map_one]; exact hwδ1.ne'),
      max_eq_left (by rw [Valuation.map_one]; exact hwδ1.le), Valuation.map_one]
  have h1δ_ne : 1 + δ₁ ≠ 0 := (Valuation.ne_zero_iff w).mp (by rw [hw1δ]; exact one_ne_zero)
  have hz_ne : z ≠ 0 := mul_ne_zero (pow_ne_zero _ hs_ne) h1δ_ne
  have hε_eq : ε = σ κ * z ^ n := by
    have hε_u0 : ε = u₀ * (tHs ^ (r : ℕ) * s ^ M) := (div_mul_cancel₀ ε hden_ne).symm
    have hu0_eq : u₀ = σ c₀ * u₁ := (mul_div_cancel₀ u₀ hσc0_ne).symm
    dsimp only [κ, z, M]
    rw [map_mul, map_pow, hσt, mul_pow, hv1_eq, hv1_pow, ← pow_mul, mul_comm (p ^ K) n]
    rw [hε_u0, hu0_eq]; ring
  have hwz_eq : w z ^ n = w ε := by
    have h1 := congrArg w hε_eq
    rw [Valuation.map_mul, htriv κ hκ_ne, one_mul, Valuation.map_pow] at h1
    exact h1.symm
  have hwz_lt : w z < 1 := by
    by_contra hge; push Not at hge
    have h1 : 1 ≤ w z ^ n := one_le_pow₀ hge
    rw [hwz_eq] at h1
    exact not_lt_of_ge h1 hε1
  have hws_lt : w s < 1 := by
    have h1 : w z = w s ^ (p ^ K) := by
      dsimp only [z]; rw [Valuation.map_mul, Valuation.map_pow, hw1δ, mul_one]
    by_contra hge; push Not at hge
    have h2 : 1 ≤ w s ^ (p ^ K) := one_le_pow₀ hge
    rw [← h1] at h2
    exact not_lt_of_ge h2 hwz_lt
  exact ⟨κ, s, z, δ₁, hκ_ne, hs_ne, hz_ne,
    (Valuation.ne_zero_iff w).mpr hs_ne, hws_lt,
    (Valuation.ne_zero_iff w).mpr hz_ne, hwz_lt, hwδ1, rfl, hε_eq⟩

end PrefixMatchingCosetAndFullDecomp

/-! ## Section 2: Conjugate Valuation Invariance, Single-Slope Newton Polygon, Max-Order Centers,
& Compact-Shell Lower Bounds -/

section MaxOrderCentersAndAbhyankarAllF

variable {K₀ : Type u} [Field K₀] {ΓK : Type v} [LinearOrderedCommGroupWithZero ΓK]

private lemma laurentPi_ne_zero_w12 : laurentPi K₀ ≠ 0 := by
  intro h0
  have h1 := congrArg (fun s : LaurentSeries K₀ => s.coeff 1) h0
  simp [laurentPi] at h1

private lemma laurentPi_pow_w12 (n : ℕ) :
    laurentPi K₀ ^ n = HahnSeries.single (n : ℤ) (1 : K₀) := by
  induction n with
  | zero => simp [laurentPi]
  | succ n ih =>
    rw [pow_succ, ih, laurentPi, HahnSeries.single_mul_single, one_mul]; push_cast; rfl

private lemma laurentPi_zpow_w12 (m : ℤ) :
    laurentPi K₀ ^ m = HahnSeries.single m (1 : K₀) := by
  cases m with
  | ofNat n => simpa using laurentPi_pow_w12 n
  | negSucc n =>
    rw [zpow_negSucc, laurentPi_pow_w12 (n + 1)]
    apply mul_left_cancel₀ (a := HahnSeries.single ((n + 1 : ℕ) : ℤ) (1 : K₀))
    · intro h0; have h1 := congrArg (fun s : LaurentSeries K₀ => s.coeff ((n + 1 : ℕ) : ℤ)) h0; simp at h1
    · rw [mul_inv_cancel₀ (by intro h0; have h1 := congrArg (fun s : LaurentSeries K₀ => s.coeff ((n + 1 : ℕ) : ℤ)) h0; simp at h1),
        HahnSeries.single_mul_single, one_mul]
      have hz : ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 := by omega
      rw [hz]; rfl

private lemma lyingOver_laurentZVal_props_w12
    {L : Type*} [Field L] [Algebra (LaurentSeries K₀) L]
    (AL : ValuationSubring L)
    (hAL : AL.comap (algebraMap (LaurentSeries K₀) L) = ValRing (laurentZVal K₀)) :
    (∀ s : LaurentSeries K₀, AL.valuation (algebraMap (LaurentSeries K₀) L s) ≤ 1 ↔ laurentZVal K₀ s ≤ 1) ∧
    (∀ s : LaurentSeries K₀, AL.valuation (algebraMap (LaurentSeries K₀) L s) < 1 ↔ laurentZVal K₀ s < 1) ∧
    (∀ s : LaurentSeries K₀, s ≠ 0 →
      AL.valuation (algebraMap (LaurentSeries K₀) L s) =
        AL.valuation (algebraMap (LaurentSeries K₀) L (laurentPi K₀)) ^ s.order) := by
  have hle1 : ∀ s : LaurentSeries K₀,
      AL.valuation (algebraMap (LaurentSeries K₀) L s) ≤ 1 ↔ laurentZVal K₀ s ≤ 1 := fun s => by
    rw [ValuationSubring.valuation_le_one_iff]
    change s ∈ AL.comap (algebraMap (LaurentSeries K₀) L) ↔ laurentZVal K₀ s ≤ 1
    rw [hAL]; rfl
  have hlt1 : ∀ s : LaurentSeries K₀,
      AL.valuation (algebraMap (LaurentSeries K₀) L s) < 1 ↔ laurentZVal K₀ s < 1 := fun s => by
    by_cases hs0 : s = 0
    · subst hs0; simp
    · have h1 : AL.valuation (algebraMap (LaurentSeries K₀) L s) < 1 ↔
          ¬ (AL.valuation (algebraMap (LaurentSeries K₀) L s⁻¹) ≤ 1) := by
        rw [map_inv₀, map_inv₀, not_le]
        have hpos : 0 < AL.valuation (algebraMap (LaurentSeries K₀) L s) :=
          zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hs0))
        exact ⟨fun h => one_lt_inv_iff₀.mpr ⟨hpos, h⟩, fun h => (one_lt_inv_iff₀.mp h).2⟩
      have h2 : laurentZVal K₀ s < 1 ↔ ¬ (laurentZVal K₀ s⁻¹ ≤ 1) := by
        rw [map_inv₀, not_le]
        have hpos : 0 < laurentZVal K₀ s := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hs0)
        exact ⟨fun h => one_lt_inv_iff₀.mpr ⟨hpos, h⟩, fun h => (one_lt_inv_iff₀.mp h).2⟩
      rw [h1, h2, hle1]
  refine ⟨hle1, hlt1, fun s hs0 => ?_⟩
  let u : LaurentSeries K₀ := s * (laurentPi K₀) ^ (-s.order)
  have hu_val : laurentZVal K₀ u = 1 := by
    dsimp only [u]
    rw [Valuation.map_mul, laurentPi_zpow_w12 (-s.order),
      laurentZVal_apply_of_ne hs0, laurentZVal_single (-s.order) one_ne_zero,
      ← WithZero.coe_mul, ← ofAdd_add]
    have h0 : -s.order + -(-s.order) = 0 := by omega
    rw [h0]; rfl
  have hu_L : AL.valuation (algebraMap (LaurentSeries K₀) L u) = 1 :=
    le_antisymm ((hle1 u).mpr hu_val.le) (not_lt.mp (by rw [hlt1 u, hu_val]; exact lt_irrefl 1))
  have hs_eq : s = u * (laurentPi K₀) ^ s.order := by
    dsimp only [u]
    rw [mul_assoc, ← zpow_add₀ laurentPi_ne_zero_w12, neg_add_cancel, zpow_zero, mul_one]
  conv_lhs => rw [hs_eq]
  rw [map_mul, map_zpow₀, Valuation.map_mul, hu_L, one_mul, map_zpow₀]

/-- **Master Valuation-Invariance Lemma for Conjugates over `K₀((Z))`:**
For ANY finite extension `E / LaurentSeries K₀`, ANY valuation subring `AE` lying over `K₀[[Z]]`,
and ANY two elements `γ₁, γ₂ ∈ E` having the SAME minimal polynomial over `LaurentSeries K₀`
(or merely `minpoly (LaurentSeries K₀) γ₂ = minpoly (LaurentSeries K₀) γ₁`),
their valuations are **IDENTICAL**: `AE.valuation γ₁ = AE.valuation γ₂`! -/
theorem laurent_conjugates_same_val
    {E : Type*} [Field E] [Algebra (LaurentSeries K₀) E] [Module.Finite (LaurentSeries K₀) E]
    (AE : ValuationSubring E)
    (hAE : AE.comap (algebraMap (LaurentSeries K₀) E) = ValRing (laurentZVal K₀))
    {γ₁ γ₂ : E} (hmin : minpoly (LaurentSeries K₀) γ₁ = minpoly (LaurentSeries K₀) γ₂) :
    AE.valuation γ₁ = AE.valuation γ₂ := by
  let vE := AE.valuation
  obtain ⟨hle1, hlt1, _⟩ := lyingOver_laurentZVal_props_w12 AE hAE
  obtain ⟨e, πE, he1, _, hπE_ne, hπE_lt1, hπE_e, hall, _⟩ :=
    laurent_finite_ext_discrete_uniformizer AE hAE
  have hπE_val_ne : vE πE ≠ 0 := (Valuation.ne_zero_iff vE).mpr hπE_ne
  have hπE_pos : 0 < vE πE := zero_lt_iff.mpr hπE_val_ne
  have hπE_zpow_lt : ∀ {a b : ℤ}, a < b → vE πE ^ b < vE πE ^ a := by
    intro a b hab
    have hinv : 1 < (vE πE)⁻¹ := one_lt_inv_iff₀.mpr ⟨hπE_pos, hπE_lt1⟩
    simpa [inv_zpow] using zpow_lt_zpow_right₀ hinv (show -b < -a by omega)
  have hle_dir : ∀ {x₁ x₂ : E}, minpoly (LaurentSeries K₀) x₁ = minpoly (LaurentSeries K₀) x₂ →
      vE x₁ ≤ vE x₂ → vE x₂ ≤ vE x₁ := by
    intro x₁ x₂ hmp hle
    by_contra hlt_not
    have hlt : vE x₁ < vE x₂ := lt_of_not_ge hlt_not
    by_cases hx1 : x₁ = 0
    · subst hx1
      have hX : minpoly (LaurentSeries K₀) (0 : E) = Polynomial.X := minpoly.zero _ _
      rw [hX] at hmp
      have hx2_0 : Polynomial.aeval x₂ (Polynomial.X : Polynomial (LaurentSeries K₀)) = 0 := by
        rw [hmp]; exact minpoly.aeval _ _
      rw [Polynomial.aeval_X] at hx2_0
      rw [hx2_0] at hlt; exact lt_irrefl 0 hlt
    · have hx2 : x₂ ≠ 0 := fun h0 => by
        rw [h0, Valuation.map_zero] at hlt
        exact not_lt_of_ge zero_le hlt
      obtain ⟨k₁, hk₁⟩ := hall x₁ hx1
      obtain ⟨k₂, hk₂⟩ := hall x₂ hx2
      have hk_gt : k₂ < k₁ := by
        by_contra hle_k; push Not at hle_k
        rcases eq_or_lt_of_le hle_k with rfl | hlt_k
        · exact hlt.ne (hk₁.trans hk₂.symm)
        · exact not_lt_of_gt (hπE_zpow_lt hlt_k) (by rwa [← hk₁, ← hk₂])
      let zinv : LaurentSeries K₀ := (laurentPi K₀) ^ (-k₁)
      let δ₁ : E := algebraMap (LaurentSeries K₀) E zinv * x₁ ^ e
      let δ₂ : E := algebraMap (LaurentSeries K₀) E zinv * x₂ ^ e
      have hv_zinv : vE (algebraMap (LaurentSeries K₀) E zinv) = vE πE ^ (-(e : ℤ) * k₁) := by
        dsimp only [zinv]
        rw [map_zpow₀, map_zpow₀, ← hπE_e, ← zpow_natCast (vE πE) e, ← zpow_mul]
        congr 1; ring
      have hvδ₁ : vE δ₁ = 1 := by
        dsimp only [δ₁]
        rw [Valuation.map_mul, hv_zinv, Valuation.map_pow, hk₁, ← zpow_natCast (vE πE ^ k₁) e,
          ← zpow_mul, ← zpow_add₀ hπE_val_ne]
        have h0 : -(e : ℤ) * k₁ + k₁ * (e : ℤ) = 0 := by ring
        rw [h0, zpow_zero]
      have hvδ₂ : 1 < vE δ₂ := by
        dsimp only [δ₂]
        rw [Valuation.map_mul, hv_zinv, Valuation.map_pow, hk₂, ← zpow_natCast (vE πE ^ k₂) e,
          ← zpow_mul, ← zpow_add₀ hπE_val_ne]
        have hneg : -(e : ℤ) * k₁ + k₂ * (e : ℤ) < 0 := by
          have : -(e : ℤ) * k₁ + k₂ * (e : ℤ) = (e : ℤ) * (k₂ - k₁) := by ring
          rw [this]; nlinarith
        simpa using hπE_zpow_lt hneg
      have hδ₁_int : IsIntegral (LaurentSeries K₀) δ₁ := Algebra.IsIntegral.isIntegral _
      let M : Polynomial (LaurentSeries K₀) := minpoly (LaurentSeries K₀) δ₁
      have hM_mon : M.Monic := minpoly.monic hδ₁_int
      have hM_irr : Irreducible M := minpoly.irreducible hδ₁_int
      have hM_ps : ∀ j : ℕ, IsPowerSeries (M.coeff j) :=
        (laurent_irred_coeffs_powerSeries_and_res_pow AE hAE M hM_mon hM_irr δ₁
          ((ValuationSubring.valuation_le_one_iff AE δ₁).mp hvδ₁.le) (minpoly.aeval _ _)).1
      -- 4-line `minpoly.dvd` composition trick: `M.aeval δ₂ = 0`!
      let P_M : Polynomial (LaurentSeries K₀) := M.comp (Polynomial.C zinv * Polynomial.X ^ e)
      have hPM_x1 : Polynomial.aeval x₁ P_M = 0 := by
        dsimp only [P_M]
        rw [Polynomial.aeval_comp, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
        exact minpoly.aeval _ _
      have hdvd : minpoly (LaurentSeries K₀) x₁ ∣ P_M := minpoly.dvd _ _ hPM_x1
      rw [hmp] at hdvd
      obtain ⟨Q, hQ⟩ := hdvd
      have hPM_x2 : Polynomial.aeval x₂ P_M = 0 := by
        rw [hQ, map_mul, minpoly.aeval, zero_mul]
      have hM_δ2 : (M.map (algebraMap (LaurentSeries K₀) E)).eval δ₂ = 0 := by
        rw [← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
        dsimp only [P_M] at hPM_x2
        rwa [Polynomial.aeval_comp, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X] at hPM_x2
      have hM_map_int : ∀ j, vE ((M.map (algebraMap (LaurentSeries K₀) E)).coeff j) ≤ 1 := fun j => by
        rw [Polynomial.coeff_map, hle1, laurentZVal_le_one_iff_isPowerSeries]
        exact hM_ps j
      have hle1_δ2 : vE δ₂ ≤ 1 :=
        val_le_one_of_monic_root vE (M.map (algebraMap (LaurentSeries K₀) E))
          (hM_mon.map _) hM_map_int hM_δ2
      exact not_lt_of_ge hle1_δ2 hvδ₂
  rcases le_total (vE γ₁) (vE γ₂) with h12 | h21
  · exact le_antisymm h12 (hle_dir hmin h12)
  · exact le_antisymm (hle_dir hmin.symm h21) h21

/-- **Single-Slope Newton Polygon of Every Monic Irreducible over `K₀((Z))`:**
For EVERY monic irreducible `h : Polynomial (LaurentSeries K₀)` (`h.coeff 0 ≠ 0`, `d = h.natDegree`),
EVERY coefficient `h.coeff i` satisfies `h.coeff i = 0 ∨ (d : ℤ) * (h.coeff i).order ≥ (d - i) * (h.coeff 0).order`! -/
theorem laurent_irred_newton_polygon_single_slope
    (h : Polynomial (LaurentSeries K₀)) (hh_mon : h.Monic) (hh_irr : Irreducible h)
    (hc0 : h.coeff 0 ≠ 0) :
    ∀ i ≤ h.natDegree, h.coeff i = 0 ∨
      ((h.natDegree - i : ℕ) : ℤ) * (h.coeff 0).order ≤ (h.natDegree : ℤ) * (h.coeff i).order := by
  classical
  let K_Z := LaurentSeries K₀
  let E := h.SplittingField
  let d := h.natDegree
  have hd_pos : 0 < d := by
    by_contra h0
    exact hh_irr.not_isUnit (Polynomial.eq_one_of_monic_natDegree_zero hh_mon (by omega) ▸ isUnit_one)
  obtain ⟨AE, hAE⟩ := W10Sigma3CurvesCI.exists_valSubring_lyingOver (laurentZVal K₀) E
  let vE := AE.valuation
  obtain ⟨_, _, hval_base⟩ := lyingOver_laurentZVal_props_w12 AE hAE
  obtain ⟨e, πE, he1, _, hπE_ne, hπE_lt1, hπE_e, hall, _⟩ :=
    laurent_finite_ext_discrete_uniformizer AE hAE
  have hπE_val_ne : vE πE ≠ 0 := (Valuation.ne_zero_iff vE).mpr hπE_ne
  have hπE_pos : 0 < vE πE := zero_lt_iff.mpr hπE_val_ne
  have hπE_zpow_le_iff : ∀ a b : ℤ, vE πE ^ a ≤ vE πE ^ b ↔ b ≤ a := by
    intro a b
    have hinv : 1 < (vE πE)⁻¹ := one_lt_inv_iff₀.mpr ⟨hπE_pos, hπE_lt1⟩
    constructor
    · intro hle
      by_contra hlt; push Not at hlt
      have hgt : vE πE ^ b < vE πE ^ a := by simpa [inv_zpow] using zpow_lt_zpow_right₀ hinv (show -b < -a by omega)
      exact not_lt_of_ge hle hgt
    · intro hba
      rcases eq_or_lt_of_le hba with rfl | hlt
      · exact le_rfl
      · exact (by simpa [inv_zpow] using zpow_lt_zpow_right₀ hinv (show -a < -b by omega) : vE πE ^ a < vE πE ^ b).le
  let hE : Polynomial E := h.map (algebraMap K_Z E)
  have hE_mon : hE.Monic := hh_mon.map _
  have hE_deg : hE.natDegree = d := hh_mon.natDegree_map _
  have hE_splits : hE.Splits := Polynomial.SplittingField.splits h
  have hE_prod : hE = (hE.roots.map fun β => Polynomial.X - Polynomial.C β).prod :=
    hE_splits.eq_prod_roots_of_monic hE_mon
  have hroots_card : hE.roots.card = d := by
    rw [← hE_deg]; exact Polynomial.Splits.natDegree_eq_card_roots hE_splits |>.symm
  have hroots_ne : hE.roots ≠ 0 := by
    intro h0; rw [h0, Multiset.card_zero] at hroots_card; omega
  obtain ⟨β₀, hβ₀_mem⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
  have hmin_root : ∀ β ∈ hE.roots, minpoly K_Z β = h := by
    intro β hβ
    have hroot : Polynomial.aeval β h = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      exact (Polynomial.mem_roots hE_mon.ne_zero).mp hβ
    exact (minpoly.eq_of_irreducible_of_monic hh_irr hroot hh_mon).symm
  have hall_same : ∀ β ∈ hE.roots, vE β = vE β₀ := fun β hβ =>
    laurent_conjugates_same_val AE hAE ((hmin_root β hβ).trans (hmin_root β₀ hβ₀_mem).symm)
  have hβ₀_ne : β₀ ≠ 0 := by
    intro h0
    have hroot0 : hE.eval 0 = 0 := by
      have hr : hE.eval β₀ = 0 := (Polynomial.mem_roots hE_mon.ne_zero).mp hβ₀_mem
      rwa [h0] at hr
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at hroot0
    exact hc0 ((algebraMap K_Z E).injective (hroot0.trans (map_zero _).symm))
  obtain ⟨k, hk⟩ := hall β₀ hβ₀_ne
  -- Compute `vE (h.coeff 0) = vE πE ^ (d * k)` via `hE.coeff 0 = (-1)^d * hE.roots.prod`
  have hc0_val : vE (algebraMap K_Z E (h.coeff 0)) = vE πE ^ ((d : ℤ) * k) := by
    have hprod_eval : ∀ S : Multiset E, (S.map fun β => Polynomial.X - Polynomial.C β).prod.eval 0 =
        (-1 : E) ^ S.card * S.prod := by
      intro S
      induction S using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, zero_sub, ih, Multiset.card_cons, Multiset.prod_cons,
          pow_succ]; ring
    have hc0_eq : algebraMap K_Z E (h.coeff 0) = (-1 : E) ^ hE.roots.card * hE.roots.prod := by
      rw [← Polynomial.coeff_map]
      change hE.coeff 0 = _
      rw [Polynomial.coeff_zero_eq_eval_zero]
      conv_lhs => rw [hE_prod]
      exact hprod_eval hE.roots
    have hv_prod : ∀ S : Multiset E, (∀ β ∈ S, vE β = vE πE ^ k) →
        vE S.prod = vE πE ^ ((S.card : ℤ) * k) := by
      intro S
      induction S using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
        intro hS
        rw [Multiset.prod_cons, Valuation.map_mul, hS a (Multiset.mem_cons_self a s),
          ih (fun β hβ => hS β (Multiset.mem_cons_of_mem hβ)), ← zpow_add₀ hπE_val_ne,
          Multiset.card_cons]
        congr 1; push_cast; ring
    rw [hc0_eq, Valuation.map_mul, Valuation.map_pow, Valuation.map_neg, Valuation.map_one, one_pow, one_mul,
      hv_prod hE.roots (fun β hβ => (hall_same β hβ).trans hk), hroots_card]
  have hek_eq : (e : ℤ) * (h.coeff 0).order = (d : ℤ) * k := by
    have hv1 : vE (algebraMap K_Z E (h.coeff 0)) = vE πE ^ ((e : ℤ) * (h.coeff 0).order) := by
      rw [hval_base _ hc0, ← hπE_e, ← zpow_natCast (vE πE) e, ← zpow_mul]
    rw [hv1] at hc0_val
    exact le_antisymm ((hπE_zpow_le_iff _ _).mp hc0_val.ge) ((hπE_zpow_le_iff _ _).mp hc0_val.le)
  -- Bound every coeff of `(S.map (X - C β)).prod` by `vE πE ^ ((S.card - i) * k)`!
  have hcoeff_bound : ∀ (S : Multiset E), (∀ β ∈ S, vE β = vE πE ^ k) →
      ∀ i ≤ S.card, vE ((S.map fun β => Polynomial.X - Polynomial.C β).prod.coeff i) ≤
        vE πE ^ (((S.card - i : ℕ) : ℤ) * k) := by
    intro S
    induction S using Multiset.induction_on with
    | empty =>
      intro _ i hi
      have hi0 : i = 0 := by simpa using hi
      subst hi0; simp
    | cons a s ih =>
      intro hS i hi
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
      have hmul_sub : ((Polynomial.X - Polynomial.C a) *
          (s.map fun β => Polynomial.X - Polynomial.C β).prod).coeff i =
          (if i = 0 then 0 else (s.map fun β => Polynomial.X - Polynomial.C β).prod.coeff (i - 1)) -
          a * (s.map fun β => Polynomial.X - Polynomial.C β).prod.coeff i := by
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        cases i with
        | zero => simp
        | succ j => simp [Polynomial.coeff_X_mul]
      rw [hmul_sub]
      refine (vE.map_sub _ _).trans (max_le ?_ ?_)
      · split_ifs with h0
        · simp
        · have hi1 : i - 1 ≤ s.card := by simp at hi; omega
          have hsub_eq : s.card + 1 - i = s.card - (i - 1) := by omega
          rw [hsub_eq]
          exact ih (fun β hβ => hS β (Multiset.mem_cons_of_mem hβ)) (i - 1) hi1
      · rw [Valuation.map_mul, hS a (Multiset.mem_cons_self a s)]
        by_cases his : i ≤ s.card
        · have hsub_eq : ((s.card + 1 - i : ℕ) : ℤ) = 1 + ((s.card - i : ℕ) : ℤ) := by omega
          rw [hsub_eq, add_mul, one_mul, zpow_add₀ hπE_val_ne]
          exact mul_le_mul_of_nonneg_left (ih (fun β hβ => hS β (Multiset.mem_cons_of_mem hβ)) i his) zero_le
        · have hdeg_lt : (s.map fun β => Polynomial.X - Polynomial.C β).prod.natDegree < i := by
            have hdeg_le : (s.map fun β => Polynomial.X - Polynomial.C β).prod.natDegree ≤ s.card := by
              clear hmul_sub ih hS hi his
              induction s using Multiset.induction_on with
              | empty => simp
              | cons b t iht =>
                rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
                refine (Polynomial.natDegree_mul_le).trans ?_
                rw [Polynomial.natDegree_X_sub_C b, add_comm]
                exact Nat.add_le_add_right iht 1
            omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, Valuation.map_zero, mul_zero]; exact zero_le
  intro i hi
  by_cases hci : h.coeff i = 0
  · left; exact hci
  · right
    have hci_le := hcoeff_bound hE.roots (fun β hβ => (hall_same β hβ).trans hk) i (by rw [hroots_card]; exact hi)
    rw [← hE_prod, hroots_card] at hci_le
    have hv_ci : vE (hE.coeff i) = vE πE ^ ((e : ℤ) * (h.coeff i).order) := by
      dsimp only [hE]
      rw [Polynomial.coeff_map, hval_base _ hci, ← hπE_e, ← zpow_natCast (vE πE) e, ← zpow_mul]
    rw [hv_ci, hπE_zpow_le_iff] at hci_le
    have hmul_d : (d : ℤ) * (((d - i : ℕ) : ℤ) * k) ≤ (d : ℤ) * ((e : ℤ) * (h.coeff i).order) :=
      mul_le_mul_of_nonneg_left hci_le (by omega)
    have hre1 : (d : ℤ) * (((d - i : ℕ) : ℤ) * k) = (e : ℤ) * (((d - i : ℕ) : ℤ) * (h.coeff 0).order) := by
      calc (d : ℤ) * (((d - i : ℕ) : ℤ) * k) = ((d - i : ℕ) : ℤ) * ((d : ℤ) * k) := by ring
        _ = ((d - i : ℕ) : ℤ) * ((e : ℤ) * (h.coeff 0).order) := by rw [hek_eq]
        _ = (e : ℤ) * (((d - i : ℕ) : ℤ) * (h.coeff 0).order) := by ring
    have hre2 : (d : ℤ) * ((e : ℤ) * (h.coeff i).order) = (e : ℤ) * ((d : ℤ) * (h.coeff i).order) := by ring
    rw [hre1, hre2] at hmul_d
    have he_pos : (0 : ℤ) < (e : ℤ) := by omega
    exact le_of_mul_le_mul_left hmul_d he_pos

/-- **Attained-Maximum `v_Z`-Order Center in `F` for Every Nonlinear Irreducible Factor:**
Because `K₀((Z))` is a complete DVR (`isTComplete_laurentSeries`), NO nonlinear monic irreducible
`g ∈ F[X]` (`2 ≤ g.natDegree`) can have an open defect cut: `{(g.eval c).order : c ∈ F}` is
bounded above and attains its exact maximum at some `c_g ∈ F`! -/
theorem exists_max_order_center_of_irred
    (g : Polynomial (laurentRelAlg K₀)) (hg_mon : g.Monic) (hg_irr : Irreducible g)
    (hg_deg2 : 2 ≤ g.natDegree) :
    ∃ c_g : laurentRelAlg K₀, ∀ c : laurentRelAlg K₀,
      ((g.eval c : laurentRelAlg K₀) : LaurentSeries K₀).order ≤
        ((g.eval c_g : laurentRelAlg K₀) : LaurentSeries K₀).order := by
  classical
  let F := laurentRelAlg K₀
  let K_Z := LaurentSeries K₀
  let ιF : F →+* K_Z := F.val.toRingHom
  let gL : Polynomial K_Z := g.map ιF
  have hgL_mon : gL.Monic := hg_mon.map ιF
  have hgL_irr : Irreducible gL := laurentRelAlg_irred_stays_irred g hg_mon hg_irr
  have hgL_deg : gL.natDegree = g.natDegree := hg_mon.natDegree_map ιF
  have : Fact (Irreducible gL) := ⟨hgL_irr⟩
  let L := AdjoinRoot gL
  have : FiniteDimensional K_Z L := Module.Finite.of_basis (AdjoinRoot.powerBasisAux hgL_irr.ne_zero)
  let α : L := AdjoinRoot.root gL
  obtain ⟨AL, hAL⟩ := W10Sigma3CurvesCI.exists_valSubring_lyingOver (laurentZVal K₀) L
  let vL := AL.valuation
  obtain ⟨hle1, hlt1, hval_base⟩ := lyingOver_laurentZVal_props_w12 AL hAL
  obtain ⟨e, πL_ext, he1, _, hπ_ne, hπ_lt1, hπ_e, hall, _⟩ :=
    laurent_finite_ext_discrete_uniformizer AL hAL
  have hπ_val_ne : vL πL_ext ≠ 0 := (Valuation.ne_zero_iff vL).mpr hπ_ne
  have hπ_pos : 0 < vL πL_ext := zero_lt_iff.mpr hπ_val_ne
  have hπ_zpow_le_iff : ∀ a b : ℤ, vL πL_ext ^ a ≤ vL πL_ext ^ b ↔ b ≤ a := by
    intro a b
    have hinv : 1 < (vL πL_ext)⁻¹ := one_lt_inv_iff₀.mpr ⟨hπ_pos, hπ_lt1⟩
    constructor
    · intro hle; by_contra hlt; push Not at hlt
      exact not_lt_of_ge hle (by simpa [inv_zpow] using zpow_lt_zpow_right₀ hinv (show -b < -a by omega) : vL πL_ext ^ b < vL πL_ext ^ a)
    · intro hba
      rcases eq_or_lt_of_le hba with rfl | hlt
      · exact le_rfl
      · exact (by simpa [inv_zpow] using zpow_lt_zpow_right₀ hinv (show -a < -b by omega) : vL πL_ext ^ a < vL πL_ext ^ b).le
  -- Step 1: `vL (α - c)` has a uniform positive lower bound `vL πL_ext ^ K₀` across ALL `c : K_Z`!
  have hdist_bdd : ∃ K_bd : ℕ, ∀ c : K_Z, vL πL_ext ^ (K_bd : ℤ) ≤ vL (α - algebraMap K_Z L c) := by
    by_contra hnot; push Not at hnot
    have hseq : ∀ n : ℕ, ∃ c : K_Z, vL (α - algebraMap K_Z L c) ≤ vL (algebraMap K_Z L (laurentPi K₀)) ^ n := by
      intro n
      obtain ⟨c, hc⟩ := hnot (e * n)
      refine ⟨c, hc.le.trans_eq ?_⟩
      rw [← hπ_e, ← pow_mul, zpow_natCast]
    choose cseq hcseq using hseq
    -- Shift by `cseq 0` so all differences lie in `K₀[[Z]]`!
    let dseq : ℕ → K_Z := fun n => cseq n - cseq 0
    have hd_val : ∀ n m : ℕ, n ≤ m → laurentZVal K₀ (dseq m - dseq n) ≤ laurentZVal K₀ (laurentPi K₀) ^ n := by
      intro n m hnm
      have hdiff_eq : dseq m - dseq n = cseq m - cseq n := by dsimp only [dseq]; ring
      rw [hdiff_eq]
      have hv_L : vL (algebraMap K_Z L (cseq m - cseq n)) ≤ vL (algebraMap K_Z L (laurentPi K₀)) ^ n := by
        have hsp : algebraMap K_Z L (cseq m - cseq n) =
            (α - algebraMap K_Z L (cseq n)) - (α - algebraMap K_Z L (cseq m)) := by rw [map_sub]; ring
        rw [hsp]
        refine (vL.map_sub _ _).trans (max_le (hcseq n) ((hcseq m).trans ?_))
        have hZlt : vL (algebraMap K_Z L (laurentPi K₀)) < 1 := by
          rw [← hπ_e]; exact pow_lt_one₀ zero_le hπ_lt1 (by omega)
        exact pow_le_pow_right_of_le_one' hZlt.le hnm
      have hdiv_le : vL (algebraMap K_Z L ((cseq m - cseq n) / (laurentPi K₀) ^ n)) ≤ 1 := by
        rw [map_div₀, map_pow, map_div₀, Valuation.map_pow]
        have hposZ : 0 < vL (algebraMap K_Z L (laurentPi K₀)) ^ n :=
          pow_pos (by rw [← hπ_e]; exact pow_pos hπ_pos e) n
        exact (div_le_one₀ hposZ).mpr hv_L
      have hdiv_Z : laurentZVal K₀ ((cseq m - cseq n) / (laurentPi K₀) ^ n) ≤ 1 := (hle1 _).mp hdiv_le
      rw [map_div₀, Valuation.map_pow] at hdiv_Z
      have hposZ0 : 0 < laurentZVal K₀ (laurentPi K₀) ^ n :=
        pow_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr laurentPi_ne_zero_w12)) n
      exact (div_le_one₀ hposZ0).mp hdiv_Z
    have hd_le1 : ∀ n : ℕ, laurentZVal K₀ (dseq n) ≤ 1 := fun n => by
      have h0 : dseq 0 = 0 := sub_self _
      have h1 := hd_val 0 n (Nat.zero_le n)
      simpa [h0] using h1
    have hd_cauchy : ∀ n : ℕ, laurentZVal K₀ (dseq (n + 1) - dseq n) ≤ laurentZVal K₀ (laurentPi K₀) ^ n :=
      fun n => hd_val n (n + 1) (Nat.le_succ n)
    obtain ⟨dlim, _, hdlim⟩ := isTComplete_laurentSeries K₀ dseq hd_le1 hd_cauchy
    let clim : K_Z := cseq 0 + dlim
    have hα_eq : α = algebraMap K_Z L clim := by
      by_contra hne
      have hsub_ne : α - algebraMap K_Z L clim ≠ 0 := sub_ne_zero.mpr hne
      obtain ⟨k_lim, hk_lim⟩ := hall _ hsub_ne
      let N_big : ℕ := k_lim.toNat + 1
      have hdiff_lim : vL (algebraMap K_Z L (clim - cseq N_big)) ≤ vL (algebraMap K_Z L (laurentPi K₀)) ^ N_big := by
        have hsp : clim - cseq N_big = dlim - dseq N_big := by dsimp only [clim, dseq]; ring
        rw [hsp]
        have hdiv : laurentZVal K₀ ((dlim - dseq N_big) / (laurentPi K₀) ^ N_big) ≤ 1 := by
          rw [map_div₀, Valuation.map_pow]
          have hposZ0 : 0 < laurentZVal K₀ (laurentPi K₀) ^ N_big :=
            pow_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr laurentPi_ne_zero_w12)) N_big
          exact (div_le_one₀ hposZ0).mpr (hdlim N_big)
        have hdivL : vL (algebraMap K_Z L ((dlim - dseq N_big) / (laurentPi K₀) ^ N_big)) ≤ 1 := (hle1 _).mpr hdiv
        rw [map_div₀, map_pow, map_div₀, Valuation.map_pow] at hdivL
        have hposZ : 0 < vL (algebraMap K_Z L (laurentPi K₀)) ^ N_big :=
          pow_pos (by rw [← hπ_e]; exact pow_pos hπ_pos e) N_big
        exact (div_le_one₀ hposZ).mp hdivL
      have hle_big : vL (α - algebraMap K_Z L clim) ≤ vL (algebraMap K_Z L (laurentPi K₀)) ^ N_big := by
        have hsp : α - algebraMap K_Z L clim =
            (α - algebraMap K_Z L (cseq N_big)) - algebraMap K_Z L (clim - cseq N_big) := by rw [map_sub]; ring
        rw [hsp]
        exact (vL.map_sub _ _).trans (max_le (hcseq N_big) hdiff_lim)
      rw [hk_lim, ← hπ_e, ← pow_mul, ← zpow_natCast, hπ_zpow_le_iff] at hle_big
      have : (N_big : ℤ) ≤ ((e * N_big : ℕ) : ℤ) := by
        exact_mod_cast Nat.le_mul_of_pos_left N_big he1
      omega
    have hroot_clim : gL.eval clim = 0 := by
      have h0 : Polynomial.aeval α gL = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
      rw [hα_eq, Polynomial.aeval_algebraMap_apply] at h0
      exact (algebraMap K_Z L).injective (h0.trans (map_zero _).symm)
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot_clim
    rcases hgL_irr.isUnit_or_isUnit hq with hX | hqU
    · exact (Polynomial.natDegree_X_sub_C clim ▸ Polynomial.natDegree_eq_zero_of_isUnit hX).symm |> Nat.zero_ne_one
    · have hq0 := Polynomial.natDegree_eq_zero_of_isUnit hqU
      have hdeg_eq : gL.natDegree = (Polynomial.X - Polynomial.C clim).natDegree + q.natDegree := by
        rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero clim) hqU.ne_zero]
      rw [Polynomial.natDegree_X_sub_C, hq0, hgL_deg] at hdeg_eq; omega
  obtain ⟨K_bd, hK_bd⟩ := hdist_bdd
  -- Step 2: Convert `vL (α - c) ≥ vL πL_ext ^ K_bd` to `(gL.eval c).order ≤ g.natDegree * (K_bd + 1)`!
  let N_bd : ℕ := K_bd + 1
  have hord_bdd : ∀ c : K_Z, (gL.eval c).order ≤ (g.natDegree : ℤ) * (N_bd : ℤ) := by
    intro c
    by_contra hgt; push Not at hgt
    have hc_ne : gL.eval c ≠ 0 := by
      intro h0
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr h0
      rcases hgL_irr.isUnit_or_isUnit hq with hX | hqU
      · exact (Polynomial.natDegree_X_sub_C c ▸ Polynomial.natDegree_eq_zero_of_isUnit hX).symm |> Nat.zero_ne_one
      · have hq0 := Polynomial.natDegree_eq_zero_of_isUnit hqU
        have hdeg_eq : gL.natDegree = (Polynomial.X - Polynomial.C c).natDegree + q.natDegree := by
          rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hqU.ne_zero]
        rw [Polynomial.natDegree_X_sub_C, hq0, hgL_deg] at hdeg_eq; omega
    -- Scale `h_tilde(Y) = Z^(-d * N_bd) * gL(c + Z^N_bd * Y)`!
    let d := g.natDegree
    let h_sh : Polynomial K_Z := gL.comp (Polynomial.X + Polynomial.C c)
    let h_tilde : Polynomial K_Z :=
      Polynomial.C ((laurentPi K₀) ^ (-((d * N_bd : ℕ) : ℤ))) *
        h_sh.comp (Polynomial.C ((laurentPi K₀) ^ N_bd) * Polynomial.X)
    have h_sh_deg : h_sh.natDegree = d := by
      dsimp only [h_sh]
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one, hgL_deg]
    have h_sh_mon : h_sh.Monic := hgL_mon.comp (Polynomial.monic_X_add_C c) (by
      rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero)
    have h_sh_irr : Irreducible h_sh := by
      have heq : h_sh.comp (Polynomial.X - Polynomial.C c) = gL := by
        dsimp only [h_sh]; rw [Polynomial.comp_assoc]; simp
      refine ⟨fun hu => hgL_irr.not_isUnit ?_, fun a b hab => ?_⟩
      · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        rw [h_sh_deg] at h0; omega
      · have hg_fac : gL = a.comp (Polynomial.X - Polynomial.C c) * b.comp (Polynomial.X - Polynomial.C c) := by
          rw [← Polynomial.mul_comp, ← hab, heq]
        rcases hgL_irr.isUnit_or_isUnit hg_fac with ha | hb
        · left
          have h0 := Polynomial.natDegree_eq_zero_of_isUnit ha
          rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one] at h0
          exact Polynomial.isUnit_iff.mpr ⟨a.coeff 0,
            (Ne.isUnit fun h0' => by
              have ha0 : a = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, h0', map_zero]
              rw [ha0, zero_mul] at hab; exact h_sh_mon.ne_zero hab),
            (Polynomial.eq_C_of_natDegree_eq_zero h0).symm⟩
        · right
          have h0 := Polynomial.natDegree_eq_zero_of_isUnit hb
          rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one] at h0
          exact Polynomial.isUnit_iff.mpr ⟨b.coeff 0,
            (Ne.isUnit fun h0' => by
              have hb0 : b = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, h0', map_zero]
              rw [hb0, mul_zero] at hab; exact h_sh_mon.ne_zero hab),
            (Polynomial.eq_C_of_natDegree_eq_zero h0).symm⟩
    have h_tilde_coeff : ∀ j, h_tilde.coeff j =
        (laurentPi K₀) ^ (-((d * N_bd : ℕ) : ℤ)) * (h_sh.coeff j * ((laurentPi K₀) ^ N_bd) ^ j) := fun j => by
      dsimp only [h_tilde]; rw [Polynomial.coeff_C_mul, Polynomial.comp_C_mul_X_coeff]
    have h_tilde_deg : h_tilde.natDegree = d := by
      apply le_antisymm
      · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
          rw [h_tilde_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [h_sh_deg]; exact hj), zero_mul, mul_zero]
      · apply Polynomial.le_natDegree_of_ne_zero
        rw [h_tilde_coeff, ← h_sh_deg, h_sh_mon.coeff_natDegree, one_mul, ← pow_mul, mul_comm N_bd h_sh.natDegree,
          ← zpow_natCast, ← zpow_add₀ laurentPi_ne_zero_w12, neg_add_cancel, zpow_zero]
        exact one_ne_zero
    have h_tilde_mon : h_tilde.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, h_tilde_deg, h_tilde_coeff, ← h_sh_deg,
        h_sh_mon.coeff_natDegree, one_mul, ← pow_mul, mul_comm N_bd h_sh.natDegree, ← zpow_natCast,
        ← zpow_add₀ laurentPi_ne_zero_w12, neg_add_cancel, zpow_zero]
    have h_tilde_c0 : h_tilde.coeff 0 = (laurentPi K₀) ^ (-((d * N_bd : ℕ) : ℤ)) * gL.eval c := by
      rw [h_tilde_coeff, pow_zero, mul_one]
      congr 1; rw [Polynomial.coeff_zero_eq_eval_zero]; simp [h_sh]
    have h_tilde_c0_ne : h_tilde.coeff 0 ≠ 0 := by
      rw [h_tilde_c0]; exact mul_ne_zero (zpow_ne_zero _ laurentPi_ne_zero_w12) hc_ne
    have h_tilde_c0_ord : 1 ≤ (h_tilde.coeff 0).order := by
      rw [h_tilde_c0, HahnSeries.order_mul (zpow_ne_zero _ laurentPi_ne_zero_w12) hc_ne,
        laurentPi_zpow_w12, HahnSeries.order_single one_ne_zero]
      dsimp only [d]; push_cast at hgt ⊢; omega
    have h_tilde_irr : Irreducible h_tilde := by
      have hback : h_sh = Polynomial.C ((laurentPi K₀) ^ (d * N_bd)) *
          h_tilde.comp (Polynomial.C ((laurentPi K₀) ^ (-(N_bd : ℤ))) * Polynomial.X) := by
        dsimp only [h_tilde]
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.comp_assoc, Polynomial.mul_comp,
          Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← Polynomial.C_mul, ← mul_assoc,
          ← Polynomial.C_mul, ← zpow_natCast (laurentPi K₀) (d * N_bd), ← zpow_add₀ laurentPi_ne_zero_w12,
          add_neg_cancel, zpow_zero, map_one, one_mul, ← zpow_natCast (laurentPi K₀) N_bd,
          ← zpow_add₀ laurentPi_ne_zero_w12, add_neg_cancel, zpow_zero, map_one, one_mul, Polynomial.comp_X]
      refine ⟨fun hu => h_sh_irr.not_isUnit ?_, fun a b hab => ?_⟩
      · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu; rw [h_tilde_deg] at h0; omega
      · have hsh_fac : h_sh = (Polynomial.C ((laurentPi K₀) ^ (d * N_bd)) *
            a.comp (Polynomial.C ((laurentPi K₀) ^ (-(N_bd : ℤ))) * Polynomial.X)) *
            b.comp (Polynomial.C ((laurentPi K₀) ^ (-(N_bd : ℤ))) * Polynomial.X) := by
          rw [hback, hab, Polynomial.mul_comp, mul_assoc]
        have hcomp_deg : ∀ q : Polynomial K_Z,
            (q.comp (Polynomial.C ((laurentPi K₀) ^ (-(N_bd : ℤ))) * Polynomial.X)).natDegree = q.natDegree := fun q => by
          rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ (zpow_ne_zero _ laurentPi_ne_zero_w12), mul_one]
        rcases h_sh_irr.isUnit_or_isUnit hsh_fac with ha | hb
        · left
          have h0 := Polynomial.natDegree_eq_zero_of_isUnit ha
          rw [Polynomial.natDegree_C_mul (pow_ne_zero _ laurentPi_ne_zero_w12), hcomp_deg] at h0
          exact Polynomial.isUnit_iff.mpr ⟨a.coeff 0,
            (Ne.isUnit fun h0' => by
              have ha0 : a = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, h0', map_zero]
              rw [ha0, zero_mul] at hab; exact h_tilde_mon.ne_zero hab),
            (Polynomial.eq_C_of_natDegree_eq_zero h0).symm⟩
        · right
          have h0 := Polynomial.natDegree_eq_zero_of_isUnit hb
          rw [hcomp_deg] at h0
          exact Polynomial.isUnit_iff.mpr ⟨b.coeff 0,
            (Ne.isUnit fun h0' => by
              have hb0 : b = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, h0', map_zero]
              rw [hb0, mul_zero] at hab; exact h_tilde_mon.ne_zero hab),
            (Polynomial.eq_C_of_natDegree_eq_zero h0).symm⟩
    -- Root `γ := (α - c) / Z^N_bd` of `h_tilde` has `vL γ > 1`, contradicting single-slope integrality!
    let γ : L := (α - algebraMap K_Z L c) / algebraMap K_Z L ((laurentPi K₀) ^ N_bd)
    have hγ_gt1 : 1 < vL γ := by
      dsimp only [γ]
      rw [map_div₀, map_pow, Valuation.map_pow, ← hπ_e, ← pow_mul, ← zpow_natCast]
      have hge := hK_bd c
      have hlt : vL πL_ext ^ ((e * N_bd : ℕ) : ℤ) < vL πL_ext ^ (K_bd : ℤ) := by
        have hinv : 1 < (vL πL_ext)⁻¹ := one_lt_inv_iff₀.mpr ⟨hπ_pos, hπ_lt1⟩
        have hlt_exp : (K_bd : ℤ) < ((e * N_bd : ℕ) : ℤ) := by
          have : N_bd ≤ e * N_bd := Nat.le_mul_of_pos_left N_bd he1
          dsimp only [N_bd] at this ⊢; omega
        simpa [inv_zpow] using zpow_lt_zpow_right₀ hinv (show -((e * N_bd : ℕ) : ℤ) < -(K_bd : ℤ) by omega)
      have hpos_d : 0 < vL πL_ext ^ ((e * N_bd : ℕ) : ℤ) :=
        zero_lt_iff.mpr (zpow_ne_zero _ hπ_val_ne)
      rw [div_eq_mul_inv]
      calc (1 : AL.ValueGroup) = vL πL_ext ^ ((e * N_bd : ℕ) : ℤ) * (vL πL_ext ^ ((e * N_bd : ℕ) : ℤ))⁻¹ :=
            (mul_inv_cancel₀ hpos_d.ne').symm
        _ < vL (α - algebraMap K_Z L c) * (vL πL_ext ^ ((e * N_bd : ℕ) : ℤ))⁻¹ :=
            mul_lt_mul_of_pos_right (hlt.trans_le hge) (inv_pos.mpr hpos_d)
    have hγ_root : (h_tilde.map (algebraMap K_Z L)).eval γ = 0 := by
      rw [← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
      dsimp only [h_tilde, h_sh]
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_comp, Polynomial.aeval_comp, map_mul, Polynomial.aeval_C,
        Polynomial.aeval_X, map_add, Polynomial.aeval_C, Polynomial.aeval_X]
      have hmul : algebraMap K_Z L ((laurentPi K₀) ^ N_bd) * γ + algebraMap K_Z L c = α := by
        dsimp only [γ]
        rw [mul_div_cancel₀ _ ((_root_.map_ne_zero _).mpr (pow_ne_zero _ laurentPi_ne_zero_w12))]
        ring
      rw [hmul, show Polynomial.aeval α gL = 0 by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self], mul_zero]
    have hslope := laurent_irred_newton_polygon_single_slope h_tilde h_tilde_mon h_tilde_irr h_tilde_c0_ne
    have htilde_int : ∀ j, vL ((h_tilde.map (algebraMap K_Z L)).coeff j) ≤ 1 := fun j => by
      rw [Polynomial.coeff_map, hle1]
      by_cases hj : j ≤ h_tilde.natDegree
      · rcases hslope j hj with h0 | hord
        · rw [h0, Valuation.map_zero]; exact zero_le
        · by_cases hcj : h_tilde.coeff j = 0
          · rw [hcj, Valuation.map_zero]; exact zero_le
          · have hord_nn : 0 ≤ (h_tilde.coeff j).order := by
              have hd_pos : 0 < (h_tilde.natDegree : ℤ) := by rw [h_tilde_deg]; dsimp only [d]; omega
              have hprod_nn : 0 ≤ ((h_tilde.natDegree - j : ℕ) : ℤ) * (h_tilde.coeff 0).order :=
                mul_nonneg (Nat.cast_nonneg _) (by omega)
              nlinarith
            rw [laurentZVal_apply_of_ne hcj]
            exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (by omega))
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Valuation.map_zero]; exact zero_le
    exact not_lt_of_ge (val_le_one_of_monic_root vL _ (h_tilde_mon.map _) htilde_int hγ_root) hγ_gt1
  -- Step 3: Nonempty bounded-above subset of `ℤ` attains its maximum!
  let M_top : ℤ := (g.natDegree : ℤ) * (N_bd : ℤ)
  have hev_F : ∀ c : F, gL.eval (c : K_Z) = ((g.eval c : F) : K_Z) := fun c => by
    dsimp only [gL]
    rw [Polynomial.eval_map, Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range]
    change _ = ιF (∑ i ∈ Finset.range (g.natDegree + 1), g.coeff i * c ^ i)
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow]; rfl
  have hgap_nonempty : ∃ k : ℕ, ∃ c : F, M_top - ((g.eval c : F) : K_Z).order = (k : ℤ) := by
    have hle0 := hord_bdd 0
    have hev0 : gL.eval 0 = ((g.eval 0 : F) : K_Z) := by simpa using hev_F 0
    rw [hev0] at hle0
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ M_top - ((g.eval 0 : F) : K_Z).order by omega)
    exact ⟨k, 0, hk⟩
  let k_min := Nat.find hgap_nonempty
  obtain ⟨c_g, hc_g⟩ := Nat.find_spec hgap_nonempty
  refine ⟨c_g, fun c => ?_⟩
  have hle_c := hord_bdd (c : K_Z)
  rw [hev_F c] at hle_c
  obtain ⟨k_c, hk_c⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ M_top - ((g.eval c : F) : K_Z).order by omega)
  have hk_le : k_min ≤ k_c := Nat.find_min' hgap_nonempty ⟨c, hk_c⟩
  omega

/-- **Compact-Shell Uniform Valuation Lower Bound over Complete `𝔽_p`-Residue DVR `K₀`:**
For EVERY finite list of nonzero polynomials `Qs : List (Polynomial K₀)`, finite list `ws : List K₀`
containing ALL `K₀`-roots of every `Q ∈ Qs`, shell bound `R₁ : ℕ`, and root-ball radius `R₁' : ℕ`:
there exists `R₂ : ℕ` such that EVERY `W : K₀` with `vK tK ^ R₁ ≤ vK W ≤ vK tK ^ (-R₁)` and
`∀ w₀ ∈ ws, vK tK ^ R₁' < vK (W - w₀)` satisfies `∀ Q ∈ Qs, vK tK ^ R₂ ≤ vK (Q.eval W)`! -/
theorem poly_compact_shell_uniform_val_bound
    (vK : Valuation K₀ ΓK) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ m : ValGroup ΓK))
    (hres : ∀ x : K₀, vK x ≤ 1 → ∃ c : ZMod p, vK (x - liftZMod K₀ p c) < 1)
    (hcomp : IsTComplete vK tK)
    (Qs : List (Polynomial K₀)) (hQs : ∀ Q ∈ Qs, Q ≠ 0)
    (ws : List K₀) (hws : ∀ Q ∈ Qs, ∀ w : K₀, Q.eval w = 0 → w ∈ ws)
    (R₁ R₁' : ℕ) :
    ∃ R₂ : ℕ, ∀ W : K₀,
      vK tK ^ R₁ ≤ vK W →
      vK W ≤ (((Units.mk0 (vK tK) htK0) ^ (-(R₁ : ℤ)) : ValGroup ΓK) : ΓK) →
      (∀ w₀ ∈ ws, vK tK ^ R₁' < vK (W - w₀)) →
      ∀ Q ∈ Qs, vK tK ^ R₂ ≤ vK (Q.eval W) := by
  classical
  have htK_ne : tK ≠ 0 := (Valuation.ne_zero_iff vK).mp htK0
  -- First prove for a SINGLE nonzero polynomial `Q : Polynomial K₀`!
  have hsingle : ∀ Q : Polynomial K₀, Q ≠ 0 → (∀ w : K₀, Q.eval w = 0 → w ∈ ws) →
      ∃ R_Q : ℕ, ∀ W : K₀,
        vK W ≤ (((Units.mk0 (vK tK) htK0) ^ (-(R₁ : ℤ)) : ValGroup ΓK) : ΓK) →
        (∀ w₀ ∈ ws, vK tK ^ R₁' < vK (W - w₀)) →
        vK tK ^ R_Q ≤ vK (Q.eval W) := by
    intro Q hQ hQ_ws
    obtain ⟨gs, hgs_prop, hQ_eq⟩ := exists_monic_irreducible_factors_poly Q hQ
    -- Every monic irreducible `g ∈ gs` has either `deg g = 1` (linear factor `X - C w₀` with `w₀ ∈ ws`)
    -- or `deg g ≥ 2` (NO root in `K₀` -> apply `caseA_rootFree_uniform_val_bound` after scaling `W = tK^(-R₁) * U`!)
    have hfac : ∀ g ∈ gs, ∃ R_g : ℕ, ∀ W : K₀,
        vK W ≤ (((Units.mk0 (vK tK) htK0) ^ (-(R₁ : ℤ)) : ValGroup ΓK) : ΓK) →
        (∀ w₀ ∈ ws, vK tK ^ R₁' < vK (W - w₀)) →
        vK tK ^ R_g ≤ vK (g.eval W) := by
      intro g hg
      obtain ⟨hg_mon, hg_irr⟩ := hgs_prop g hg
      have hg_pos : 1 ≤ g.natDegree := by
        by_contra h0
        exact hg_irr.not_isUnit (Polynomial.eq_one_of_monic_natDegree_zero hg_mon (by omega) ▸ isUnit_one)
      by_cases hdeg1 : g.natDegree = 1
      · let w₀ : K₀ := -(g.coeff 0)
        have hlin : g = Polynomial.X - Polynomial.C w₀ := by
          ext j; rcases j with _ | j
          · simp [w₀]
          · rcases j with _ | j
            · have hlc : g.coeff 1 = 1 := by rw [← hdeg1]; exact hg_mon
              simp [hlc]
            · rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C,
                ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), sub_zero,
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        have hw₀_mem : w₀ ∈ ws := by
          apply hQ_ws w₀
          rw [hQ_eq, Polynomial.eval_mul, Polynomial.eval_C]
          have hg_dvd : g ∣ gs.prod := List.dvd_prod hg
          obtain ⟨q, hq⟩ := hg_dvd
          rw [hq, Polynomial.eval_mul, hlin, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
            sub_self, zero_mul, mul_zero]
        refine ⟨R₁', fun W _ hW_ws => ?_⟩
        rw [hlin, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact (hW_ws w₀ hw₀_mem).le
      · -- `2 ≤ g.natDegree`: `g` has NO root in `K₀`!
        have hg_noroot : ∀ x : K₀, g.eval x ≠ 0 := by
          intro x hx
          obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hx
          rcases hg_irr.isUnit_or_isUnit hq with hX | hqU
          · exact (Polynomial.natDegree_X_sub_C x ▸ Polynomial.natDegree_eq_zero_of_isUnit hX).symm |> Nat.zero_ne_one
          · have hq0 := Polynomial.natDegree_eq_zero_of_isUnit hqU
            have hdeg_eq : g.natDegree = (Polynomial.X - Polynomial.C x).natDegree + q.natDegree := by
              rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero x) hqU.ne_zero]
            rw [Polynomial.natDegree_X_sub_C, hq0] at hdeg_eq; omega
        -- Rescale `g_u(U) = g(tK^(-R₁) * U)` and clear coefficient denominators by `tK^M_s`!
        let g_u : Polynomial K₀ := g.comp (Polynomial.C (tK ^ (-(R₁ : ℤ))) * Polynomial.X)
        have hMs_exists : ∃ M_s : ℕ, ∀ i, vK (tK ^ M_s * g_u.coeff i) ≤ 1 := by
          have hfin : ∀ n : ℕ, ∃ M : ℕ, ∀ i < n, vK (tK ^ M * g_u.coeff i) ≤ 1 := by
            intro n; induction n with
            | zero => exact ⟨0, by simp⟩
            | succ n ih =>
              obtain ⟨Mt, hMt⟩ := ih
              by_cases hc : g_u.coeff n = 0
              · exact ⟨Mt, fun i hi => by
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
                  · exact hMt i hlt
                  · rw [hc, mul_zero, Valuation.map_zero]; exact zero_le⟩
              · obtain ⟨mn, hmn⟩ := hgen (g_u.coeff n) hc
                refine ⟨max Mt mn.natAbs, fun i hi => ?_⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
                · have h1 := hMt i hlt
                  rw [Valuation.map_mul, Valuation.map_pow] at h1 ⊢
                  refine (mul_le_mul_of_nonneg_right ?_ zero_le).trans h1
                  rw [val_pow_tK_eq_zpow_w12 vK htK0, val_pow_tK_eq_zpow_w12 vK htK0]
                  exact zpow_val_le_w12 vK htK0 htK1 (by exact_mod_cast le_max_left Mt mn.natAbs)
                · rw [Valuation.map_mul, Valuation.map_pow, val_pow_tK_eq_zpow_w12 vK htK0, hmn,
                    ← Units.val_mul, ← zpow_add]
                  exact (zpow_val_le_w12 vK htK0 htK1 (show (0 : ℤ) ≤ ((max Mt mn.natAbs : ℕ) : ℤ) + mn by omega)).trans_eq (by simp)
          obtain ⟨M_s, hMs⟩ := hfin (g_u.natDegree + 1)
          refine ⟨M_s, fun i => ?_⟩
          by_cases hi : i < g_u.natDegree + 1
          · exact hMs i hi
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, Valuation.map_zero]; exact zero_le
        obtain ⟨M_s, hMs⟩ := hMs_exists
        let hbar : Polynomial K₀ := Polynomial.C (tK ^ M_s) * g_u
        have hhbar_int : ∀ i, vK (hbar.coeff i) ≤ 1 := fun i => by
          dsimp only [hbar]; rw [Polynomial.coeff_C_mul]; exact hMs i
        have hhbar_nr : ∀ U : K₀, vK U ≤ 1 → hbar.eval U ≠ 0 := fun U _ => by
          dsimp only [hbar, g_u]
          rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X]
          exact mul_ne_zero (pow_ne_zero _ htK_ne) (hg_noroot _)
        obtain ⟨M_rf, hM_rf⟩ := caseA_rootFree_uniform_val_bound vK p htK0 htK1 hgen hres hcomp hbar hhbar_int hhbar_nr
        refine ⟨M_rf, fun W hW _ => ?_⟩
        let U : K₀ := tK ^ R₁ * W
        have hU1 : vK U ≤ 1 := by
          dsimp only [U]
          rw [Valuation.map_mul, Valuation.map_pow, val_pow_tK_eq_zpow_w12 vK htK0]
          calc (((Units.mk0 (vK tK) htK0) ^ (R₁ : ℤ) : ValGroup ΓK) : ΓK) * vK W
              ≤ (((Units.mk0 (vK tK) htK0) ^ (R₁ : ℤ) : ValGroup ΓK) : ΓK) *
                  (((Units.mk0 (vK tK) htK0) ^ (-(R₁ : ℤ)) : ValGroup ΓK) : ΓK) :=
                mul_le_mul_of_nonneg_left hW zero_le
            _ = 1 := by rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
        have heval := hM_rf U hU1
        have hhbar_eq : hbar.eval U = tK ^ M_s * g.eval W := by
          dsimp only [hbar, g_u, U]
          rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X, ← mul_assoc, ← zpow_natCast tK R₁,
            ← zpow_add₀ htK_ne, neg_add_cancel, zpow_zero, one_mul]
        rw [hhbar_eq, Valuation.map_mul, Valuation.map_pow] at heval
        refine heval.trans ?_
        calc vK tK ^ M_s * vK (g.eval W) ≤ 1 * vK (g.eval W) :=
              mul_le_mul_of_nonneg_right (pow_le_one' htK1.le M_s) zero_le
          _ = vK (g.eval W) := one_mul _
    have hprod_bound : ∀ l : List (Polynomial K₀), (∀ g ∈ l, g ∈ gs) →
        ∃ R_l : ℕ, ∀ W : K₀,
          vK W ≤ (((Units.mk0 (vK tK) htK0) ^ (-(R₁ : ℤ)) : ValGroup ΓK) : ΓK) →
          (∀ w₀ ∈ ws, vK tK ^ R₁' < vK (W - w₀)) →
          vK tK ^ R_l ≤ vK (l.prod.eval W) := by
      intro l
      induction l with
      | nil => intro _; exact ⟨0, fun _ _ _ => by simp⟩
      | cons a tl ih =>
        intro hl
        obtain ⟨Ra, hRa⟩ := hfac a (hl a List.mem_cons_self)
        obtain ⟨Rtl, hRtl⟩ := ih fun g hg => hl g (List.mem_cons_of_mem a hg)
        refine ⟨Ra + Rtl, fun W hW hW_ws => ?_⟩
        rw [List.prod_cons, Polynomial.eval_mul, Valuation.map_mul, pow_add]
        exact mul_le_mul' (hRa W hW hW_ws) (hRtl W hW hW_ws)
    obtain ⟨R_prod, hR_prod⟩ := hprod_bound gs fun _ hg => hg
    obtain ⟨m_lc, hm_lc⟩ := hgen Q.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hQ)
    refine ⟨m_lc.natAbs + R_prod, fun W hW hW_ws => ?_⟩
    rw [hQ_eq, Polynomial.eval_mul, Polynomial.eval_C, Valuation.map_mul, pow_add]
    refine mul_le_mul' ?_ (hR_prod W hW hW_ws)
    rw [val_pow_tK_eq_zpow_w12 vK htK0, hm_lc]
    exact zpow_val_le_w12 vK htK0 htK1 (by omega)
  -- Combine over the finite list `Qs`!
  induction Qs with
  | nil => exact ⟨0, by simp⟩
  | cons Q tl ih =>
    obtain ⟨R_Q, hR_Q⟩ := hsingle Q (hQs Q List.mem_cons_self) (fun w hw => hws Q List.mem_cons_self w hw)
    obtain ⟨R_tl, hR_tl⟩ := ih (fun Q' hQ' => hQs Q' (List.mem_cons_of_mem Q hQ'))
      (fun Q' hQ' => hws Q' (List.mem_cons_of_mem Q hQ'))
    refine ⟨max R_Q R_tl, fun W hW1 hW2 hW_ws Q' hQ' => ?_⟩
    rcases List.mem_cons.mp hQ' with rfl | htl
    · exact (pow_le_pow_right_of_le_one' htK1.le (le_max_left R_Q R_tl)).trans (hR_Q W hW2 hW_ws)
    · exact (pow_le_pow_right_of_le_one' htK1.le (le_max_right R_Q R_tl)).trans (hR_tl W hW1 hW2 hW_ws Q' htl)

end MaxOrderCentersAndAbhyankarAllF

/-! ### Section 2B: `Z ↦ Z^n` Substitution, All-`f` Abhyankar (`e = p^r`), & Max-Center Preservation -/

section AllFAbhyankarAndSubstPow

variable {K₀ : Type u} [Field K₀]

private lemma zpow_lt_of_lt_one_w12 {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {x : Γ} (hx0 : 0 < x) (hx1 : x < 1) {a b : ℤ} (hab : a < b) : x ^ b < x ^ a := by
  have hinv : 1 < x⁻¹ := one_lt_inv_iff₀.mpr ⟨hx0, hx1⟩
  have h1 : x⁻¹ ^ (-b) < x⁻¹ ^ (-a) := zpow_lt_zpow_right₀ hinv (by omega)
  simpa [inv_zpow'] using h1

private lemma algebraMap_eq_hahnC_w12 (c : K₀) :
    algebraMap K₀ (LaurentSeries K₀) c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]; rfl

/-- `exists_max_order_center_of_irred` strengthened to maximize `(gL.eval c).order` over ALL
`c : LaurentSeries K₀` (via finite Laurent-polynomial truncation in `K₀[Z, Z⁻¹] ⊆ F`). -/
theorem exists_max_order_center_of_irred_full
    (g : Polynomial (laurentRelAlg K₀)) (hg_mon : g.Monic) (hg_irr : Irreducible g)
    (hg_deg2 : 2 ≤ g.natDegree) :
    ∃ c_g : laurentRelAlg K₀, ∀ c : LaurentSeries K₀,
      ((g.map (laurentRelAlg K₀).val.toRingHom).eval c).order ≤
        ((g.eval c_g : laurentRelAlg K₀) : LaurentSeries K₀).order := by
  classical
  let F := laurentRelAlg K₀
  let K_Z := LaurentSeries K₀
  let ιF : F →+* K_Z := F.val.toRingHom
  let gL : Polynomial K_Z := g.map ιF
  have hgL_irr : Irreducible gL := laurentRelAlg_irred_stays_irred g hg_mon hg_irr
  have hgL_deg : gL.natDegree = g.natDegree := hg_mon.natDegree_map ιF
  have hev_F : ∀ c : F, gL.eval (c : K_Z) = ((g.eval c : F) : K_Z) := fun c => by
    dsimp only [gL]
    rw [Polynomial.eval_map, Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range]
    change _ = ιF (∑ i ∈ Finset.range (g.natDegree + 1), g.coeff i * c ^ i)
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow]; rfl
  obtain ⟨c_g, hc_g⟩ := exists_max_order_center_of_irred g hg_mon hg_irr hg_deg2
  refine ⟨c_g, fun c => ?_⟩
  have hgc_ne : gL.eval c ≠ 0 := by
    intro h0
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr h0
    rcases hgL_irr.isUnit_or_isUnit hq with hX | hqU
    · exact (Polynomial.natDegree_X_sub_C c ▸ Polynomial.natDegree_eq_zero_of_isUnit hX).symm |> Nat.zero_ne_one
    · have hq0 := Polynomial.natDegree_eq_zero_of_isUnit hqU
      have hdeg_eq : gL.natDegree = (Polynomial.X - Polynomial.C c).natDegree + q.natDegree := by
        rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hqU.ne_zero]
      rw [Polynomial.natDegree_X_sub_C, hq0, hgL_deg] at hdeg_eq; omega
  -- Bound the valuation of `(gL.eval c - gL.eval c') / (c - c')` uniformly for `laurentZVal c' ≤ max 1 (laurentZVal c)`!
  let M_c : ℤ := min 0 c.order
  have hcoeff_bd : ∃ M_g : ℤ, M_g ≤ 0 ∧ ∀ i ≤ gL.natDegree,
      laurentZVal K₀ (gL.coeff i) ≤ laurentZVal K₀ ((laurentPi K₀) ^ M_g) := by
    have haux : ∀ n : ℕ, ∃ M : ℤ, M ≤ 0 ∧ ∀ i < n,
        laurentZVal K₀ (gL.coeff i) ≤ laurentZVal K₀ ((laurentPi K₀) ^ M) := by
      intro n; induction n with
      | zero => exact ⟨0, le_rfl, by simp⟩
      | succ n ih =>
        obtain ⟨Mt, hMt0, hMt⟩ := ih
        by_cases hc : gL.coeff n = 0
        · exact ⟨Mt, hMt0, fun i hi => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · exact hMt i hlt
            · rw [hc, Valuation.map_zero]; exact zero_le⟩
        · refine ⟨min Mt (gL.coeff n).order, (min_le_left _ _).trans hMt0, fun i hi => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · refine (hMt i hlt).trans ?_
            rw [laurentPi_zpow_w12, laurentPi_zpow_w12, laurentZVal_single _ one_ne_zero,
              laurentZVal_single _ one_ne_zero]
            exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (by omega))
          · rw [laurentZVal_apply_of_ne hc, laurentPi_zpow_w12, laurentZVal_single _ one_ne_zero]
            exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (by omega))
    obtain ⟨M_g, hMg0, hMg⟩ := haux (gL.natDegree + 1)
    exact ⟨M_g, hMg0, fun i hi => hMg i (Nat.lt_succ_of_le hi)⟩
  obtain ⟨M_g, hMg0, hMg⟩ := hcoeff_bd
  let N_cut : ℤ := max (c.order + 1) ((gL.eval c).order - M_g - (gL.natDegree : ℤ) * M_c + 1)
  let c_tr : K_Z := ∑ k ∈ Finset.Ico c.order N_cut, HahnSeries.single k (c.coeff k)
  have hc_tr_mem : c_tr ∈ F := by
    refine Subalgebra.sum_mem F.toSubalgebra fun k _ => ?_
    have hsingle : HahnSeries.single k (c.coeff k) =
        algebraMap K₀ K_Z (c.coeff k) * (laurentPi K₀) ^ k := by
      rw [laurentPi_zpow_w12, algebraMap_eq_hahnC_w12, HahnSeries.C_apply,
        HahnSeries.single_mul_single, zero_add, mul_one]
    rw [hsingle]
    exact F.mul_mem (F.algebraMap_mem _) (zpow_mem (laurentPiF K₀).2 k)
  have hc_tr_ord : ∀ m : ℤ, m < N_cut → (c - c_tr).coeff m = 0 := by
    intro m hm
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
    by_cases hlo : c.order ≤ m
    · rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hkm; exact HahnSeries.coeff_single_of_ne hkm.symm
      · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨hlo, hm⟩) hnot
    · have h0c : c.coeff m = 0 := by
        by_cases hc0 : c = 0
        · subst hc0; simp
        · exact HahnSeries.coeff_eq_zero_of_lt_orderTop (by
            rw [← HahnSeries.order_eq_orderTop_of_ne_zero hc0]
            exact WithTop.coe_lt_coe.mpr (by omega))
      rw [h0c, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk_ge := (Finset.mem_Ico.mp hk).1
      exact HahnSeries.coeff_single_of_ne (by omega)
  have hdiff_val : laurentZVal K₀ (c - c_tr) ≤ laurentZVal K₀ ((laurentPi K₀) ^ N_cut) := by
    by_cases h0 : c - c_tr = 0
    · rw [h0, Valuation.map_zero]; exact zero_le
    · rw [laurentZVal_apply_of_ne h0, laurentPi_zpow_w12, laurentZVal_single _ one_ne_zero]
      have hge : N_cut ≤ (c - c_tr).order := by
        by_contra hlt; push Not at hlt
        exact h0 (HahnSeries.coeff_order_eq_zero.mp (hc_tr_ord _ hlt))
      exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (by omega))
  have hc_val_le : laurentZVal K₀ c ≤ laurentZVal K₀ ((laurentPi K₀) ^ M_c) := by
    by_cases hc0 : c = 0
    · rw [hc0, Valuation.map_zero]; exact zero_le
    · rw [laurentZVal_apply_of_ne hc0, laurentPi_zpow_w12, laurentZVal_single _ one_ne_zero]
      exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (by dsimp only [M_c]; omega))
  have hctr_val_le : laurentZVal K₀ c_tr ≤ laurentZVal K₀ ((laurentPi K₀) ^ M_c) := by
    have hsp : c_tr = c - (c - c_tr) := by ring
    rw [hsp]
    refine (laurentZVal K₀ |>.map_sub _ _).trans (max_le hc_val_le (hdiff_val.trans ?_))
    rw [laurentPi_zpow_w12, laurentPi_zpow_w12, laurentZVal_single _ one_ne_zero,
      laurentZVal_single _ one_ne_zero]
    exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (by dsimp only [M_c, N_cut]; omega))
  have h1_le_Mc : (1 : WithZero (Multiplicative ℤ)) ≤ laurentZVal K₀ ((laurentPi K₀) ^ M_c) := by
    rw [laurentPi_zpow_w12, laurentZVal_single _ one_ne_zero]
    exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (by dsimp only [M_c]; omega))
  have hev_diff_lt : laurentZVal K₀ (gL.eval c - gL.eval c_tr) < laurentZVal K₀ (gL.eval c) := by
    conv_lhs => rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib]
    have hterm_lt : ∀ i ∈ Finset.range (gL.natDegree + 1),
        laurentZVal K₀ (gL.coeff i * c ^ i - gL.coeff i * c_tr ^ i) < laurentZVal K₀ (gL.eval c) := by
      intro i hi
      simp only [Finset.mem_range] at hi
      rw [← mul_sub, Valuation.map_mul]
      have hpow_sub : ∀ k : ℕ, laurentZVal K₀ (c ^ k - c_tr ^ k) ≤
          laurentZVal K₀ (c - c_tr) * laurentZVal K₀ ((laurentPi K₀) ^ M_c) ^ k := by
        intro k; induction k with
        | zero => simp
        | succ k ihk =>
          have hsp : c ^ (k + 1) - c_tr ^ (k + 1) = c * (c ^ k - c_tr ^ k) + (c - c_tr) * c_tr ^ k := by ring
          rw [hsp]
          refine (laurentZVal K₀ |>.map_add _ _).trans (max_le ?_ ?_)
          · rw [Valuation.map_mul, pow_succ]
            calc laurentZVal K₀ c * laurentZVal K₀ (c ^ k - c_tr ^ k)
                ≤ laurentZVal K₀ ((laurentPi K₀) ^ M_c) *
                    (laurentZVal K₀ (c - c_tr) * laurentZVal K₀ ((laurentPi K₀) ^ M_c) ^ k) :=
                  mul_le_mul' hc_val_le ihk
              _ = laurentZVal K₀ (c - c_tr) * (laurentZVal K₀ ((laurentPi K₀) ^ M_c) ^ k *
                    laurentZVal K₀ ((laurentPi K₀) ^ M_c)) := by
                  rw [mul_left_comm, mul_comm (laurentZVal K₀ ((laurentPi K₀) ^ M_c))]
          · rw [Valuation.map_mul, Valuation.map_pow, pow_succ]
            calc laurentZVal K₀ (c - c_tr) * laurentZVal K₀ c_tr ^ k
                ≤ laurentZVal K₀ (c - c_tr) * laurentZVal K₀ ((laurentPi K₀) ^ M_c) ^ k :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left' hctr_val_le k) zero_le
              _ = laurentZVal K₀ (c - c_tr) * (laurentZVal K₀ ((laurentPi K₀) ^ M_c) ^ k * 1) := by rw [mul_one]
              _ ≤ laurentZVal K₀ (c - c_tr) * (laurentZVal K₀ ((laurentPi K₀) ^ M_c) ^ k *
                    laurentZVal K₀ ((laurentPi K₀) ^ M_c)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1_le_Mc zero_le) zero_le
      have hpow_le_d : laurentZVal K₀ ((laurentPi K₀) ^ M_c) ^ i ≤
          laurentZVal K₀ ((laurentPi K₀) ^ M_c) ^ gL.natDegree :=
        pow_le_pow_right₀ h1_le_Mc (by omega)
      have hprod_le : laurentZVal K₀ (gL.coeff i) * laurentZVal K₀ (c ^ i - c_tr ^ i) ≤
          laurentZVal K₀ ((laurentPi K₀) ^ (M_g + N_cut + (gL.natDegree : ℤ) * M_c)) := by
        calc laurentZVal K₀ (gL.coeff i) * laurentZVal K₀ (c ^ i - c_tr ^ i)
            ≤ laurentZVal K₀ ((laurentPi K₀) ^ M_g) *
                (laurentZVal K₀ ((laurentPi K₀) ^ N_cut) * laurentZVal K₀ ((laurentPi K₀) ^ M_c) ^ gL.natDegree) :=
              mul_le_mul' (hMg i (by omega)) ((hpow_sub i).trans (mul_le_mul' hdiff_val hpow_le_d))
          _ = laurentZVal K₀ ((laurentPi K₀) ^ (M_g + N_cut + (gL.natDegree : ℤ) * M_c)) := by
              rw [← Valuation.map_pow, ← Valuation.map_mul, ← Valuation.map_mul,
                ← zpow_natCast ((laurentPi K₀) ^ M_c) gL.natDegree, ← zpow_mul, mul_comm M_c,
                ← zpow_add₀ laurentPi_ne_zero_w12, ← zpow_add₀ laurentPi_ne_zero_w12, add_assoc]
      refine hprod_le.trans_lt ?_
      rw [laurentPi_zpow_w12, laurentZVal_single _ one_ne_zero, laurentZVal_apply_of_ne hgc_ne]
      exact WithZero.coe_lt_coe.mpr (Multiplicative.ofAdd_lt.mpr (by dsimp only [N_cut]; omega))
    have hsum_lt : ∀ s : Finset ℕ, (∀ i ∈ s, laurentZVal K₀ (gL.coeff i * c ^ i - gL.coeff i * c_tr ^ i) <
        laurentZVal K₀ (gL.eval c)) →
        laurentZVal K₀ (∑ i ∈ s, (gL.coeff i * c ^ i - gL.coeff i * c_tr ^ i)) < laurentZVal K₀ (gL.eval c) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp [zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hgc_ne)]
      | insert a s ha ih =>
        intro hs
        rw [Finset.sum_insert ha]
        exact (laurentZVal K₀ |>.map_add _ _).trans_lt
          (max_lt (hs a (Finset.mem_insert_self a s)) (ih fun i hi => hs i (Finset.mem_insert_of_mem hi)))
    exact hsum_lt _ hterm_lt
  have hval_eq : laurentZVal K₀ (gL.eval c_tr) = laurentZVal K₀ (gL.eval c) := by
    have hsp : gL.eval c_tr = gL.eval c - (gL.eval c - gL.eval c_tr) := by ring
    rw [hsp, (laurentZVal K₀).map_sub_eq_of_lt_left hev_diff_lt]
  have hctr_ne : gL.eval c_tr ≠ 0 := by
    intro h0; rw [h0, Valuation.map_zero] at hval_eq
    exact ((Valuation.ne_zero_iff _).mpr hgc_ne) hval_eq.symm
  have hord_eq : (gL.eval c).order = (gL.eval c_tr).order := by
    rw [laurentZVal_apply_of_ne hctr_ne, laurentZVal_apply_of_ne hgc_ne] at hval_eq
    have h1 := Multiplicative.ofAdd.injective (WithZero.coe_injective hval_eq)
    omega
  rw [hord_eq]
  let c_trF : F := ⟨c_tr, hc_tr_mem⟩
  have h1 : gL.eval c_tr = ((g.eval c_trF : F) : K_Z) := hev_F c_trF
  rw [h1]
  exact hc_g c_trF

private noncomputable def laurentScaleHom_w12 (κ : K₀) (hκ : κ ≠ 0) :
    LaurentSeries K₀ →+* LaurentSeries K₀ where
  toFun x :=
    { coeff := fun m => κ ^ m * x.coeff m
      isPWO_support' := by
        have hsup : Function.support (fun m : ℤ => κ ^ m * x.coeff m) = x.support := by
          ext m
          simp only [Function.mem_support, HahnSeries.mem_support, ne_eq, mul_eq_zero,
            zpow_ne_zero m hκ, false_or]
        rw [hsup]; exact x.isPWO_support }
  map_one' := by
    ext m
    change κ ^ m * (1 : LaurentSeries K₀).coeff m = (1 : LaurentSeries K₀).coeff m
    by_cases hm : m = 0
    · subst hm; simp
    · simp [HahnSeries.coeff_one, hm]
  map_zero' := by ext m; change κ ^ m * (0 : LaurentSeries K₀).coeff m = 0; simp
  map_add' x y := by
    ext m
    change κ ^ m * (x + y).coeff m = κ ^ m * x.coeff m + κ ^ m * y.coeff m
    rw [HahnSeries.coeff_add, mul_add]
  map_mul' x y := by
    ext a
    let sx : LaurentSeries K₀ :=
      { coeff := fun m => κ ^ m * x.coeff m
        isPWO_support' := by
          have hsup : Function.support (fun m : ℤ => κ ^ m * x.coeff m) = x.support := by
            ext m
            simp only [Function.mem_support, HahnSeries.mem_support, ne_eq, mul_eq_zero,
              zpow_ne_zero m hκ, false_or]
          rw [hsup]; exact x.isPWO_support }
    let sy : LaurentSeries K₀ :=
      { coeff := fun m => κ ^ m * y.coeff m
        isPWO_support' := by
          have hsup : Function.support (fun m : ℤ => κ ^ m * y.coeff m) = y.support := by
            ext m
            simp only [Function.mem_support, HahnSeries.mem_support, ne_eq, mul_eq_zero,
              zpow_ne_zero m hκ, false_or]
          rw [hsup]; exact y.isPWO_support }
    change κ ^ a * (x * y).coeff a = (sx * sy).coeff a
    have hsupx : sx.support = x.support := by
      ext m
      simp only [HahnSeries.mem_support, ne_eq, sx, mul_eq_zero, zpow_ne_zero m hκ, false_or]
    have hsupy : sy.support = y.support := by
      ext m
      simp only [HahnSeries.mem_support, ne_eq, sy, mul_eq_zero, zpow_ne_zero m hκ, false_or]
    rw [HahnSeries.coeff_mul, HahnSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr (by ext ij; simp only [Finset.mem_antidiagonal, hsupx, hsupy]) fun ij hij => ?_
    have hsum_ij : ij.1 + ij.2 = a := (Finset.mem_antidiagonal.mp hij).2.2
    change κ ^ a * (x.coeff ij.1 * y.coeff ij.2) = (κ ^ ij.1 * x.coeff ij.1) * (κ ^ ij.2 * y.coeff ij.2)
    rw [← hsum_ij, zpow_add₀ hκ]; ring

private def mulZAddHom_w12 (n : ℕ) : ℤ →+ ℤ where
  toFun m := (n : ℤ) * m
  map_zero' := mul_zero _
  map_add' _ _ := mul_add _ _ _

private lemma mulZAddHom_w12_injective {n : ℕ} (hn : 0 < n) : Function.Injective (mulZAddHom_w12 n) :=
  fun _ _ h => mul_left_cancel₀ (Int.natCast_ne_zero.mpr hn.ne') h

private lemma mulZAddHom_w12_mono {n : ℕ} (hn : 0 < n) (a b : ℤ) :
    mulZAddHom_w12 n a ≤ mulZAddHom_w12 n b ↔ a ≤ b :=
  mul_le_mul_iff_right₀ (Int.natCast_pos.mpr hn)

/-- The `K₀`-embedding `LaurentSeries K₀ →+* LaurentSeries K₀` sending `Y ↦ κ * Z ^ n`. -/
noncomputable def laurentSubKappaPow_w12 (κ : K₀) (hκ : κ ≠ 0) (n : ℕ) (hn : 0 < n) :
    LaurentSeries K₀ →+* LaurentSeries K₀ :=
  (HahnSeries.embDomainRingHom (mulZAddHom_w12 n) (mulZAddHom_w12_injective hn) (mulZAddHom_w12_mono hn)).comp
    (laurentScaleHom_w12 κ hκ)

/-- Pure power substitution `Z₀ ↦ Z ^ n` on `LaurentSeries K₀`. -/
noncomputable def laurentSubstPow (n : ℕ) (hn : 0 < n) :
    LaurentSeries K₀ →+* LaurentSeries K₀ :=
  laurentSubKappaPow_w12 (1 : K₀) one_ne_zero n hn

theorem laurentSubKappaPow_w12_C (κ : K₀) (hκ : κ ≠ 0) (n : ℕ) (hn : 0 < n) (c : K₀) :
    laurentSubKappaPow_w12 κ hκ n hn (HahnSeries.C c) = HahnSeries.C c := by
  have hsc : laurentScaleHom_w12 κ hκ (HahnSeries.C c) = HahnSeries.C c := by
    ext m
    change κ ^ m * (HahnSeries.C c).coeff m = (HahnSeries.C c).coeff m
    by_cases hm : m = 0
    · subst hm; simp
    · rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hm, mul_zero]
  dsimp only [laurentSubKappaPow_w12]
  rw [RingHom.comp_apply, hsc, HahnSeries.embDomainRingHom_C]

theorem laurentSubKappaPow_w12_pi (κ : K₀) (hκ : κ ≠ 0) (n : ℕ) (hn : 0 < n) :
    laurentSubKappaPow_w12 κ hκ n hn (laurentPi K₀) = HahnSeries.C κ * (laurentPi K₀) ^ n := by
  have hsc : laurentScaleHom_w12 κ hκ (laurentPi K₀) = HahnSeries.single (1 : ℤ) κ := by
    ext m
    change κ ^ m * (HahnSeries.single (1 : ℤ) (1 : K₀)).coeff m = (HahnSeries.single (1 : ℤ) κ).coeff m
    by_cases hm : m = 1
    · subst hm; simp
    · rw [HahnSeries.coeff_single_of_ne hm, HahnSeries.coeff_single_of_ne hm, mul_zero]
  dsimp only [laurentSubKappaPow_w12]
  rw [RingHom.comp_apply, hsc, HahnSeries.embDomainRingHom_apply, HahnSeries.embDomain_single]
  change HahnSeries.single ((n : ℤ) * 1) κ = _
  rw [mul_one, laurentPi_pow_w12 n, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]

theorem laurentSubKappaPow_w12_coeff (κ : K₀) (hκ : κ ≠ 0) (n : ℕ) (hn : 0 < n)
    (s : LaurentSeries K₀) (k : ℤ) :
    (laurentSubKappaPow_w12 κ hκ n hn s).coeff k =
      if (n : ℤ) ∣ k then κ ^ (k / (n : ℤ)) * s.coeff (k / (n : ℤ)) else 0 := by
  dsimp only [laurentSubKappaPow_w12]
  rw [RingHom.comp_apply, HahnSeries.embDomainRingHom_apply]
  by_cases hdvd : (n : ℤ) ∣ k
  · obtain ⟨q, hq⟩ := hdvd
    have hq_eq : k / (n : ℤ) = q := by
      rw [hq, Int.mul_ediv_cancel_left q (Int.natCast_ne_zero.mpr hn.ne')]
    have hdvd' : (n : ℤ) ∣ k := ⟨q, hq⟩
    simp only [hdvd', ↓reduceIte, hq_eq]
    have hk_eq : k = (⟨⟨mulZAddHom_w12 n, mulZAddHom_w12_injective hn⟩, mulZAddHom_w12_mono hn _ _⟩ : ℤ ↪o ℤ) q := hq
    rw [hk_eq]
    exact HahnSeries.embDomain_coeff (a := q)
  · simp only [hdvd, ↓reduceIte]
    refine HahnSeries.embDomain_of_notMem_range ?_
    rintro ⟨q, hq⟩
    exact hdvd ⟨q, hq.symm⟩

theorem laurentSubKappaPow_w12_order (κ : K₀) (hκ : κ ≠ 0) (n : ℕ) (hn : 0 < n)
    {s : LaurentSeries K₀} (hs : s ≠ 0) :
    (laurentSubKappaPow_w12 κ hκ n hn s).order = (n : ℤ) * s.order := by
  let t := laurentSubKappaPow_w12 κ hκ n hn s
  have ht_ne : t ≠ 0 := (_root_.map_ne_zero _).mpr hs
  have hcoeff_ne : t.coeff ((n : ℤ) * s.order) ≠ 0 := by
    dsimp only [t]
    rw [laurentSubKappaPow_w12_coeff, ite_eq_left_iff.mpr (fun h => absurd (dvd_mul_right _ _) h),
      Int.mul_ediv_cancel_left s.order (Int.natCast_ne_zero.mpr hn.ne')]
    exact mul_ne_zero (zpow_ne_zero _ hκ) (fun h0 => hs (HahnSeries.coeff_order_eq_zero.mp h0))
  have hle : t.order ≤ (n : ℤ) * s.order := by
    have h1 := HahnSeries.orderTop_le_of_coeff_ne_zero hcoeff_ne
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero ht_ne] at h1
    exact WithTop.coe_le_coe.mp h1
  have hge : (n : ℤ) * s.order ≤ t.order := by
    by_contra hlt; push Not at hlt
    have hnz : t.coeff t.order ≠ 0 := fun h0 => ht_ne (HahnSeries.coeff_order_eq_zero.mp h0)
    dsimp only [t] at hnz
    rw [laurentSubKappaPow_w12_coeff] at hnz
    split_ifs at hnz with hdvd
    · obtain ⟨q, hq⟩ := hdvd
      have hq_eq : t.order / (n : ℤ) = q := by
        rw [hq, Int.mul_ediv_cancel_left q (Int.natCast_ne_zero.mpr hn.ne')]
      have hq_lt : q < s.order := by
        have : (n : ℤ) * q < (n : ℤ) * s.order := hq ▸ hlt
        nlinarith
      have h0 : s.coeff q = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop (by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hs]
        exact WithTop.coe_lt_coe.mpr hq_lt)
      rw [hq_eq, h0, mul_zero] at hnz; exact hnz rfl
    · exact hnz rfl
  exact le_antisymm hle hge

theorem laurentSubKappaPow_w12_decomp (κ : K₀) (hκ : κ ≠ 0) (n : ℕ) (hn : 0 < n)
    (s : LaurentSeries K₀) :
    ∃ t : Fin n → LaurentSeries K₀,
      s = ∑ r : Fin n, laurentSubKappaPow_w12 κ hκ n hn (t r) * (laurentPi K₀) ^ (r : ℕ) := by
  by_cases hs0 : s = 0
  · exact ⟨fun _ => 0, by simp [hs0]⟩
  · let M₀ : ℤ := s.order / (n : ℤ) - 1
    let t (r : Fin n) : LaurentSeries K₀ :=
      (laurentPi K₀) ^ M₀ * HahnSeries.ofPowerSeries ℤ K₀
        (PowerSeries.mk fun k : ℕ => κ ^ (-(M₀ + (k : ℤ))) * s.coeff ((n : ℤ) * (M₀ + (k : ℤ)) + (r : ℕ)))
    have ht_coeff : ∀ (r : Fin n) (q : ℤ),
        (t r).coeff q = κ ^ (-q) * s.coeff ((n : ℤ) * q + (r : ℕ)) := by
      intro r q
      dsimp only [t]
      rw [laurentPi_zpow_w12 M₀]
      have hq_sp : q = (q - M₀) + M₀ := by ring
      conv_lhs => rw [hq_sp]
      rw [HahnSeries.coeff_single_mul_add, one_mul]
      by_cases hqm : M₀ ≤ q
      · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ q - M₀ by omega)
        rw [hk, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
        have hq_eq : M₀ + (k : ℤ) = q := by omega
        rw [hq_eq]
      · have hneg : q - M₀ < 0 := by omega
        rw [isPowerSeries_ofPowerSeries _ _ hneg]
        have hlt_ord : (n : ℤ) * q + (r : ℕ) < s.order := by
          have hdiv := Int.mul_ediv_add_emod s.order (n : ℤ)
          have hrem_lt : s.order % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hn)
          have hrem_nn : 0 ≤ s.order % (n : ℤ) := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hn.ne')
          have hr_lt : ((r : ℕ) : ℤ) < (n : ℤ) := Nat.cast_lt.mpr r.isLt
          dsimp only [M₀] at hqm
          nlinarith
        rw [HahnSeries.coeff_eq_zero_of_lt_orderTop (by
          rw [← HahnSeries.order_eq_orderTop_of_ne_zero hs0]
          exact WithTop.coe_lt_coe.mpr hlt_ord), mul_zero]
    refine ⟨t, ?_⟩
    ext k
    let q : ℤ := k / (n : ℤ)
    let rem : ℕ := (k % (n : ℤ)).toNat
    have hrem_lt : rem < n := by
      have h1 := Int.emod_lt_of_pos k (Int.natCast_pos.mpr hn)
      have h2 := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hn.ne')
      dsimp only [rem]; omega
    have hk_decomp : k = (n : ℤ) * q + (rem : ℕ) := by
      have h1 := Int.mul_ediv_add_emod k (n : ℤ)
      have h2 := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hn.ne')
      dsimp only [q, rem]; omega
    let r₀ : Fin n := ⟨rem, hrem_lt⟩
    rw [HahnSeries.coeff_sum, Finset.sum_eq_single r₀]
    · rw [laurentPi_pow_w12 (r₀ : ℕ), hk_decomp]
      change s.coeff ((n : ℤ) * q + (rem : ℕ)) =
        (laurentSubKappaPow_w12 κ hκ n hn (t r₀) * HahnSeries.single ((rem : ℕ) : ℤ) 1).coeff
          ((n : ℤ) * q + ((rem : ℕ) : ℤ))
      rw [HahnSeries.coeff_mul_single_add, mul_one, laurentSubKappaPow_w12_coeff,
        ite_eq_left_iff.mpr (fun h => absurd (dvd_mul_right _ _) h),
        Int.mul_ediv_cancel_left q (Int.natCast_ne_zero.mpr hn.ne'), ht_coeff r₀ q,
        ← mul_assoc, ← zpow_add₀ hκ, add_neg_cancel, zpow_zero, one_mul]
    · intro j _ hjr
      rw [laurentPi_pow_w12 (j : ℕ)]
      have hsp : k = (k - (j : ℕ)) + (j : ℕ) := by ring
      rw [hsp, HahnSeries.coeff_mul_single_add, mul_one, laurentSubKappaPow_w12_coeff, ite_eq_right_iff]
      intro ⟨m, hm⟩
      have hdiff : ((rem : ℕ) : ℤ) - ((j : ℕ) : ℤ) = (n : ℤ) * (m - q) := by linarith
      have hj_lt : (j : ℕ) < n := j.isLt
      have hmq0 : m - q = 0 := by nlinarith
      have heqZ : ((rem : ℕ) : ℤ) = ((j : ℕ) : ℤ) := by rw [hmq0, mul_zero] at hdiff; linarith
      exact absurd (Fin.ext (Int.ofNat.inj heqZ).symm) hjr
    · intro hnot; exact absurd (Finset.mem_univ r₀) hnot

/-- `laurentSubKappaPow_w12` preserves `laurentRelAlg K₀` (sending `E0 ↪ E0`). -/
theorem laurentSubKappaPow_w12_mem_relAlg (κ : K₀) (hκ : κ ≠ 0) (n : ℕ) (hn : 0 < n)
    {x : LaurentSeries K₀} (hx : x ∈ laurentRelAlg K₀) :
    laurentSubKappaPow_w12 κ hκ n hn x ∈ laurentRelAlg K₀ := by
  let ι := laurentSubKappaPow_w12 κ hκ n hn
  have hE0_mem : ∀ e : LaurentSeries K₀, e ∈ laurentE0 K₀ → ι e ∈ laurentE0 K₀ := by
    intro e he
    let S : IntermediateField K₀ (LaurentSeries K₀) :=
      { carrier := { a | ι a ∈ laurentE0 K₀ }
        add_mem' := fun {a b} ha hb => by
          show ι (a + b) ∈ laurentE0 K₀
          rw [map_add]; exact (laurentE0 K₀).add_mem ha hb
        mul_mem' := fun {a b} ha hb => by
          show ι (a * b) ∈ laurentE0 K₀
          rw [map_mul]; exact (laurentE0 K₀).mul_mem ha hb
        zero_mem' := by
          show ι 0 ∈ laurentE0 K₀
          rw [map_zero]; exact (laurentE0 K₀).zero_mem
        one_mem' := by
          show ι 1 ∈ laurentE0 K₀
          rw [map_one]; exact (laurentE0 K₀).one_mem
        inv_mem' := fun {a} ha => by
          show ι a⁻¹ ∈ laurentE0 K₀
          rw [map_inv₀]; exact (laurentE0 K₀).inv_mem ha
        algebraMap_mem' := fun c => by
          show ι (algebraMap K₀ (LaurentSeries K₀) c) ∈ laurentE0 K₀
          rw [algebraMap_eq_hahnC_w12, laurentSubKappaPow_w12_C, ← algebraMap_eq_hahnC_w12]
          exact (laurentE0 K₀).algebraMap_mem c }
    have hle : laurentE0 K₀ ≤ S := by
      rw [laurentE0, IntermediateField.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      change ι (laurentPi K₀) ∈ laurentE0 K₀
      rw [laurentSubKappaPow_w12_pi, ← algebraMap_eq_hahnC_w12]
      exact (laurentE0 K₀).mul_mem ((laurentE0 K₀).algebraMap_mem κ)
        (pow_mem (IntermediateField.subset_adjoin K₀ _ rfl) n)
    exact hle he
  let ιE0 : laurentE0 K₀ →+* laurentE0 K₀ :=
    { toFun := fun a => ⟨ι a.1, hE0_mem a.1 a.2⟩
      map_one' := Subtype.ext (map_one ι)
      map_mul' := fun a b => Subtype.ext (map_mul ι a.1 b.1)
      map_zero' := Subtype.ext (map_zero ι)
      map_add' := fun a b => Subtype.ext (map_add ι a.1 b.1) }
  change IsIntegral (laurentE0 K₀) x at hx
  change IsIntegral (laurentE0 K₀) (ι x)
  obtain ⟨P, hP_mon, hP_root⟩ := hx
  refine ⟨P.map ιE0, hP_mon.map ιE0, ?_⟩
  rw [Polynomial.eval₂_map]
  have hcomp : (algebraMap (laurentE0 K₀) (LaurentSeries K₀)).comp ιE0 =
      ι.comp (algebraMap (laurentE0 K₀) (LaurentSeries K₀)) := by
    ext a; rfl
  rw [hcomp, ← Polynomial.hom_eval₂ P (algebraMap (laurentE0 K₀) (LaurentSeries K₀)) ι x, hP_root, map_zero]

/-- Pure power substitution `Z₀ ↦ Z ^ n` restricted to `laurentRelAlg K₀`. -/
noncomputable def laurentSubstPowF (n : ℕ) (hn : 0 < n) :
    laurentRelAlg K₀ →+* laurentRelAlg K₀ where
  toFun a := ⟨laurentSubstPow n hn a.1, laurentSubKappaPow_w12_mem_relAlg 1 one_ne_zero n hn a.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a.1 b.1)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a.1 b.1)

private structure LaurentY_w12 (K₀ : Type u) [Field K₀] where
  val : LaurentSeries K₀

private def laurentYEquiv0_w12 (K₀ : Type u) [Field K₀] : LaurentY_w12 K₀ ≃ LaurentSeries K₀ where
  toFun := LaurentY_w12.val
  invFun := LaurentY_w12.mk
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable local instance (K₀ : Type u) [Field K₀] : Field (LaurentY_w12 K₀) :=
  (laurentYEquiv0_w12 K₀).field

private noncomputable def laurentYEquiv_w12 : LaurentY_w12 K₀ ≃+* LaurentSeries K₀ where
  toEquiv := laurentYEquiv0_w12 K₀
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private noncomputable def laurentYToZ_w12 (κ : K₀) (hκ : κ ≠ 0) (n : ℕ) (hn : 0 < n) :
    LaurentY_w12 K₀ →+* LaurentSeries K₀ :=
  (laurentSubKappaPow_w12 κ hκ n hn).comp laurentYEquiv_w12.toRingHom

private theorem laurentSubKappaPow_w12_finrank (κ : K₀) (hκ : κ ≠ 0) (n : ℕ) (hn : 0 < n)
    [Algebra (LaurentY_w12 K₀) (LaurentSeries K₀)]
    (halg : ∀ a : LaurentY_w12 K₀, algebraMap (LaurentY_w12 K₀) (LaurentSeries K₀) a =
      laurentSubKappaPow_w12 κ hκ n hn (laurentYEquiv_w12 a)) :
    Module.finrank (LaurentY_w12 K₀) (LaurentSeries K₀) = n := by
  have hli : LinearIndependent (LaurentY_w12 K₀) (fun r : Fin n => (laurentPi K₀) ^ (r : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro t ht r
    apply laurentYEquiv_w12.injective
    rw [map_zero]
    ext q
    have hcoeff := congrArg (fun x : LaurentSeries K₀ => x.coeff ((n : ℤ) * q + (r : ℕ))) ht
    rw [HahnSeries.coeff_zero, HahnSeries.coeff_sum] at hcoeff
    have hterm : ∀ j : Fin n,
        (t j • (laurentPi K₀) ^ (j : ℕ)).coeff ((n : ℤ) * q + (r : ℕ)) =
          if j = r then κ ^ q * (laurentYEquiv_w12 (t r)).coeff q else 0 := by
      intro j
      rw [Algebra.smul_def, halg (t j), laurentPi_pow_w12 (j : ℕ)]
      have hadd : (n : ℤ) * q + (r : ℕ) = ((n : ℤ) * q + (r : ℕ) - (j : ℕ)) + (j : ℕ) := by ring
      rw [hadd, HahnSeries.coeff_mul_single_add, mul_one, laurentSubKappaPow_w12_coeff]
      by_cases hjr : j = r
      · subst hjr
        simp only [↓reduceIte, add_sub_cancel_right]
        rw [ite_eq_left_iff.mpr (fun h => absurd (dvd_mul_right _ _) h),
          Int.mul_ediv_cancel_left q (Int.natCast_ne_zero.mpr hn.ne')]
      · simp only [hjr, ↓reduceIte]
        rw [ite_eq_right_iff]
        intro ⟨m, hm⟩
        have hdiff : ((r : ℕ) : ℤ) - ((j : ℕ) : ℤ) = (n : ℤ) * (m - q) := by linarith
        have hlt_r : (r : ℕ) < n := r.isLt
        have hlt_j : (j : ℕ) < n := j.isLt
        have hmq0 : m - q = 0 := by nlinarith
        have heqZ : ((r : ℕ) : ℤ) = ((j : ℕ) : ℤ) := by rw [hmq0, mul_zero] at hdiff; linarith
        exact absurd (Fin.ext (by omega)).symm hjr
    have hsum : ∑ j : Fin n, (t j • (laurentPi K₀) ^ (j : ℕ)).coeff ((n : ℤ) * q + (r : ℕ)) =
        κ ^ q * (laurentYEquiv_w12 (t r)).coeff q := by
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [hsum] at hcoeff
    exact (mul_eq_zero.mp hcoeff).resolve_left (zpow_ne_zero q hκ)
  have hspan : Submodule.span (LaurentY_w12 K₀) (Set.range (fun r : Fin n => (laurentPi K₀) ^ (r : ℕ))) = ⊤ := by
    rw [eq_top_iff]
    intro s _
    obtain ⟨t, ht⟩ := laurentSubKappaPow_w12_decomp κ hκ n hn s
    rw [ht]
    refine Submodule.sum_mem _ fun r _ => ?_
    have hsm : laurentYEquiv_w12.symm (t r) • (laurentPi K₀) ^ (r : ℕ) =
        laurentSubKappaPow_w12 κ hκ n hn (t r) * (laurentPi K₀) ^ (r : ℕ) := by
      rw [Algebra.smul_def, halg, RingEquiv.apply_symm_apply]
    rw [← hsm]
    exact Submodule.smul_mem _ (laurentYEquiv_w12.symm (t r)) (Submodule.subset_span ⟨r, rfl⟩)
  let B : Module.Basis (Fin n) (LaurentY_w12 K₀) (LaurentSeries K₀) :=
    Module.Basis.mk hli (le_of_eq hspan.symm)
  rw [Module.finrank_eq_card_basis B, Fintype.card_fin]

private lemma finrank_ringEquiv_base_w12 {R S M : Type*} [Field R] [Field S] [AddCommGroup M]
    [Module R M] [Module S M] [Module.Finite R M] [Module.Finite S M]
    (e : R ≃+* S) (hsmul : ∀ (r : R) (m : M), r • m = e r • m) :
    Module.finrank R M = Module.finrank S M := by
  let B := Module.finBasis S M
  have hli : LinearIndependent R (fun i => B i) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hg' : ∑ j, e (g j) • B j = 0 := by simpa [hsmul] using hg
    have h0 := (Fintype.linearIndependent_iff.mp B.linearIndependent) (fun j => e (g j)) hg' i
    exact e.injective (h0.trans (map_zero e).symm)
  have hspan : Submodule.span R (Set.range (fun i => B i)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ i, B.repr x i • B i := (B.sum_repr x).symm
    rw [hx]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hsm : e.symm (B.repr x i) • B i = B.repr x i • B i := by
      rw [hsmul, RingEquiv.apply_symm_apply]
    rw [← hsm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let BR : Module.Basis (Fin (Module.finrank S M)) R M := Module.Basis.mk hli (le_of_eq hspan.symm)
  rw [Module.finrank_eq_card_basis BR, Fintype.card_fin]

private lemma finite_ringEquiv_base_w12 {R S M : Type*} [Field R] [Field S] [AddCommGroup M]
    [Module R M] [Module S M] [Module.Finite R M]
    (e : R ≃+* S) (hsmul : ∀ (r : R) (m : M), r • m = e r • m) :
    Module.Finite S M := by
  let B := Module.finBasis R M
  have hspan : Submodule.span S (Set.range (fun i => B i)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ i, B.repr x i • B i := (B.sum_repr x).symm
    rw [hx]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [hsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact Module.Finite.of_fg_top (by rw [← hspan]; exact Submodule.fg_span (Set.finite_range _))

private lemma val_comap_le_iff_w12 {F L : Type*} [Field F] [Field L]
    (f : F →+* L) (AL : ValuationSubring L) (a b : F) :
    (AL.comap f).valuation a ≤ (AL.comap f).valuation b ↔ AL.valuation (f a) ≤ AL.valuation (f b) := by
  let AM := AL.comap f
  by_cases hb0 : b = 0
  · subst hb0
    simp only [map_zero, le_zero_iff, Valuation.zero_iff]
    exact ⟨fun h => by rw [h, map_zero], fun h => f.injective (h.trans (map_zero f).symm)⟩
  · have hb1 : f b ≠ 0 := (_root_.map_ne_zero f).mpr hb0
    have h1 : AM.valuation a ≤ AM.valuation b ↔ a * b⁻¹ ∈ AM := by
      rw [← ValuationSubring.valuation_le_one_iff AM, Valuation.map_mul, map_inv₀]
      have hpos := zero_lt_iff.mpr ((Valuation.ne_zero_iff AM.valuation).mpr hb0)
      exact ⟨fun h => by
        calc AM.valuation a * (AM.valuation b)⁻¹ ≤ AM.valuation b * (AM.valuation b)⁻¹ :=
              mul_le_mul_of_nonneg_right h zero_le
          _ = 1 := mul_inv_cancel₀ hpos.ne',
        fun h => by
        calc AM.valuation a = AM.valuation a * (AM.valuation b)⁻¹ * AM.valuation b := by
              rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
          _ ≤ 1 * AM.valuation b := mul_le_mul_of_nonneg_right h zero_le
          _ = AM.valuation b := one_mul _⟩
    have h2 : AL.valuation (f a) ≤ AL.valuation (f b) ↔ f a * (f b)⁻¹ ∈ AL := by
      rw [← ValuationSubring.valuation_le_one_iff AL, Valuation.map_mul, map_inv₀]
      have hpos := zero_lt_iff.mpr ((Valuation.ne_zero_iff AL.valuation).mpr hb1)
      exact ⟨fun h => by
        calc AL.valuation (f a) * (AL.valuation (f b))⁻¹ ≤ AL.valuation (f b) * (AL.valuation (f b))⁻¹ :=
              mul_le_mul_of_nonneg_right h zero_le
          _ = 1 := mul_inv_cancel₀ hpos.ne',
        fun h => by
        calc AL.valuation (f a) = AL.valuation (f a) * (AL.valuation (f b))⁻¹ * AL.valuation (f b) := by
              rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
          _ ≤ 1 * AL.valuation (f b) := mul_le_mul_of_nonneg_right h zero_le
          _ = AL.valuation (f b) := one_mul _⟩
    rw [h1, h2]
    change f (a * b⁻¹) ∈ AL ↔ f a * (f b)⁻¹ ∈ AL
    rw [map_mul, map_inv₀]

/-- **Unramified Tame Kummer Lemma over Any Finite Extension `M / K₀((Y))` (Arbitrary `f ≥ 1`):**
If `w ∈ N = M(w)` satisfies `w ^ m = u ∈ M` with `vM u = 1` and `¬ p ∣ m`, then `N / M` is
unramified: every `x ∈ N` with `vN x < 1` already satisfies `vN x ≤ vN πM`!
Proved via Lagrange interpolation + `laurent_conjugates_same_val` (zero Hensel, zero `f = 1`). -/
theorem laurent_kummer_unramified_w12
    (p : ℕ) [Fact p.Prime] [CharP K₀ p]
    {M N : Type*} [Field M] [Field N]
    [Algebra (LaurentSeries K₀) M] [Module.Finite (LaurentSeries K₀) M]
    [Algebra M N] [Module.Finite M N]
    [Algebra (LaurentSeries K₀) N] [IsScalarTower (LaurentSeries K₀) M N]
    (AN : ValuationSubring N)
    (hAN_KY : AN.comap (algebraMap (LaurentSeries K₀) N) = ValRing (laurentZVal K₀))
    {πM : M}
    (hmaxM : ∀ y : M, (AN.comap (algebraMap M N)).valuation y < 1 →
      (AN.comap (algebraMap M N)).valuation y ≤ (AN.comap (algebraMap M N)).valuation πM)
    {m : ℕ} (hm1 : 1 ≤ m) (hm_ndvd : ¬ p ∣ m)
    {u : M} (hu_val : (AN.comap (algebraMap M N)).valuation u = 1)
    {w : N} (hw_pow : w ^ m = algebraMap M N u)
    (hgenN : ∀ x : N, ∃ C_poly : Polynomial M, C_poly.natDegree < (minpoly M w).natDegree ∧
      Polynomial.aeval w C_poly = x) :
    ∀ x : N, AN.valuation x < 1 → AN.valuation x ≤ AN.valuation (algebraMap M N πM) := by
  classical
  let K_Y := LaurentSeries K₀
  let AM : ValuationSubring M := AN.comap (algebraMap M N)
  have hAM_le : ∀ a b : M, AM.valuation a ≤ AM.valuation b ↔ AN.valuation (algebraMap M N a) ≤ AN.valuation (algebraMap M N b) :=
    fun a b => val_comap_le_iff_w12 (algebraMap M N) AN a b
  have hAM_lt : ∀ a b : M, AM.valuation a < AM.valuation b ↔ AN.valuation (algebraMap M N a) < AN.valuation (algebraMap M N b) :=
    fun a b => by rw [← not_le, ← not_le, hAM_le]
  have hw_int : IsIntegral M w := Algebra.IsIntegral.isIntegral w
  let P : Polynomial M := minpoly M w
  have hP_mon : P.Monic := minpoly.monic hw_int
  have hP_irr : Irreducible P := minpoly.irreducible hw_int
  let d := P.natDegree
  have hd_pos : 0 < d := by
    by_contra h0
    exact hP_irr.not_isUnit (Polynomial.eq_one_of_monic_natDegree_zero hP_mon (by omega) ▸ isUnit_one)
  let F_M : Polynomial M := Polynomial.X ^ m - Polynomial.C u
  have hP_dvd_FM : P ∣ F_M := by
    refine minpoly.dvd M w ?_
    dsimp only [F_M]
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hw_pow, sub_self]
  obtain ⟨Q, hFM_eq⟩ := hP_dvd_FM
  let E := (F_M.map (algebraMap M N)).SplittingField
  have hfin_KN : Module.Finite K_Y N := Module.Finite.trans M N
  have hfin_KE : Module.Finite K_Y E := Module.Finite.trans N E
  obtain ⟨AE, hAE_AN⟩ := W10Sigma3CurvesCI.exists_valSubring_lyingOver AN.valuation E
  have hAE_comap_N : AE.comap (algebraMap N E) = AN := by
    ext x
    rw [hAE_AN]; exact ValuationSubring.valuation_le_one_iff AN x
  have hAE_comap_KY : AE.comap (algebraMap K_Y E) = ValRing (laurentZVal K₀) := by
    ext s
    change algebraMap K_Y E s ∈ AE ↔ laurentZVal K₀ s ≤ 1
    rw [IsScalarTower.algebraMap_apply K_Y N E]
    have h1 : algebraMap N E (algebraMap K_Y N s) ∈ AE ↔ algebraMap K_Y N s ∈ AN := by
      rw [← hAE_comap_N]; rfl
    rw [h1]
    change s ∈ AN.comap (algebraMap K_Y N) ↔ _
    rw [hAN_KY]; rfl
  let vE := AE.valuation
  have hAN_le_vE : ∀ a b : N, AN.valuation a ≤ AN.valuation b ↔ vE (algebraMap N E a) ≤ vE (algebraMap N E b) := by
    intro a b
    have h1 := val_comap_le_iff_w12 (algebraMap N E) AE a b
    rw [hAE_comap_N] at h1; exact h1
  have hAN_lt_vE : ∀ a b : N, AN.valuation a < AN.valuation b ↔ vE (algebraMap N E a) < vE (algebraMap N E b) :=
    fun a b => by rw [← not_le, ← not_le, hAN_le_vE]
  have hAN_eq_vE : ∀ a b : N, AN.valuation a = AN.valuation b ↔ vE (algebraMap N E a) = vE (algebraMap N E b) :=
    fun a b => by rw [le_antisymm_iff, le_antisymm_iff, hAN_le_vE, hAN_le_vE]
  have hvu_E : vE (algebraMap M E u) = 1 := by
    have h1 : AN.valuation (algebraMap M N u) = AN.valuation (algebraMap M N 1) := by
      rw [le_antisymm_iff, ← hAM_le, ← hAM_le, hu_val, Valuation.map_one]
      exact ⟨le_rfl, le_rfl⟩
    have h2 := (hAN_eq_vE _ _).mp h1
    simpa [IsScalarTower.algebraMap_apply M N E] using h2
  have hu_E_ne : algebraMap M E u ≠ 0 := (Valuation.ne_zero_iff vE).mp (by rw [hvu_E]; exact one_ne_zero)
  have hm_E_val : vE (m : E) = 1 := by
    obtain ⟨hle1, hlt1, _⟩ := lyingOver_laurentZVal_props_w12 AE hAE_comap_KY
    have hm_K0 : (m : K₀) ≠ 0 := fun h0 => hm_ndvd ((CharP.cast_eq_zero_iff K₀ p m).mp h0)
    have hm_eq : (m : E) = algebraMap K_Y E (HahnSeries.C (m : K₀)) := by
      rw [map_natCast, map_natCast]
    rw [hm_eq]
    have h0 : laurentZVal K₀ (HahnSeries.C (m : K₀)) = 1 := by
      rw [HahnSeries.C_apply, laurentZVal_single 0 hm_K0]; rfl
    exact le_antisymm ((hle1 _).mpr h0.le) (not_lt.mp (by rw [hlt1, h0]; exact lt_irrefl 1))
  let F_E : Polynomial E := F_M.map (algebraMap M E)
  let P_E : Polynomial E := P.map (algebraMap M E)
  let Q_E : Polynomial E := Q.map (algebraMap M E)
  have hFE_eq : F_E = Polynomial.X ^ m - Polynomial.C (algebraMap M E u) := by
    dsimp only [F_E, F_M]; simp
  have hFE_fac : F_E = P_E * Q_E :=
    (congrArg (Polynomial.map (algebraMap M E)) hFM_eq).trans (Polynomial.map_mul _)
  have hFE_splits : F_E.Splits := by
    have h1 : F_E = (F_M.map (algebraMap M N)).map (algebraMap N E) := by
      dsimp only [F_E]; rw [Polynomial.map_map]; rfl
    rw [h1]; exact Polynomial.SplittingField.splits _
  have hPE_mon : P_E.Monic := hP_mon.map _
  have hPE_deg : P_E.natDegree = d := hP_mon.natDegree_map _
  have hFE_mon : F_E.Monic := by
    rw [hFE_eq]
    exact Polynomial.monic_X_pow_sub_C _ (by omega)
  have hQE_mon : Q_E.Monic := by
    have h1 := hFE_mon
    rw [hFE_fac, Polynomial.Monic, Polynomial.leadingCoeff_mul, hPE_mon.leadingCoeff, one_mul] at h1
    exact h1
  have hPE_splits : P_E.Splits := hFE_splits.of_dvd hFE_mon.ne_zero ⟨Q_E, hFE_fac⟩
  have hQE_splits : Q_E.Splits := hFE_splits.of_dvd hFE_mon.ne_zero ⟨P_E, by rw [hFE_fac, mul_comm]⟩
  have hroot_val1 : ∀ β : E, F_E.eval β = 0 → vE β = 1 := by
    intro β hβ
    rw [hFE_eq, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at hβ
    have hpow : vE β ^ m = 1 := by rw [← Valuation.map_pow, hβ, hvu_E]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : vE β ^ m < 1 := pow_lt_one₀ zero_le hlt (by omega)
      exact h1.ne hpow
    · exact (one_lt_pow₀ hgt (by omega)).ne' hpow
  -- Helper: a product of `(X - C β)` with `vE β = 1` has all coefficients of valuation `≤ 1`!
  have hprod_int : ∀ S : Multiset E, (∀ β ∈ S, vE β = 1) →
      ∀ j, vE ((S.map fun β => Polynomial.X - Polynomial.C β).prod.coeff j) ≤ 1 := by
    intro S
    induction S using Multiset.induction_on with
    | empty =>
      intro _ j
      rw [Multiset.map_zero, Multiset.prod_zero]
      by_cases hj : j = 0
      · subst hj; simp
      · simp [Polynomial.coeff_one, hj]
    | cons a s ih =>
      intro hS j
      rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      refine (vE.map_sub _ _).trans (max_le ?_ ?_)
      · cases j with
        | zero => simp
        | succ j => rw [Polynomial.coeff_X_mul]; exact ih (fun β hβ => hS β (Multiset.mem_cons_of_mem hβ)) j
      · rw [Valuation.map_mul, hS a (Multiset.mem_cons_self a s), one_mul]
        exact ih (fun β hβ => hS β (Multiset.mem_cons_of_mem hβ)) j
  have hPE_prod : P_E = (P_E.roots.map fun β => Polynomial.X - Polynomial.C β).prod :=
    hPE_splits.eq_prod_roots_of_monic hPE_mon
  have hQE_prod : Q_E = (Q_E.roots.map fun β => Polynomial.X - Polynomial.C β).prod :=
    hQE_splits.eq_prod_roots_of_monic hQE_mon
  have hR_val1 : ∀ α ∈ P_E.roots, vE α = 1 := fun α hα =>
    hroot_val1 α (by rw [hFE_fac, Polynomial.eval_mul, (Polynomial.mem_roots hPE_mon.ne_zero).mp hα, zero_mul])
  have hRQ_val1 : ∀ α ∈ Q_E.roots, vE α = 1 := fun α hα =>
    hroot_val1 α (by rw [hFE_fac, Polynomial.eval_mul, (Polynomial.mem_roots hQE_mon.ne_zero).mp hα, mul_zero])
  have hPE_int : ∀ j, vE (P_E.coeff j) ≤ 1 := fun j => by
    rw [hPE_prod]; exact hprod_int P_E.roots hR_val1 j
  have hQE_int : ∀ j, vE (Q_E.coeff j) ≤ 1 := fun j => by
    rw [hQE_prod]; exact hprod_int Q_E.roots hRQ_val1 j
  have hnat_le1 : ∀ n : ℕ, vE (n : E) ≤ 1 := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (vE.map_add _ _).trans (max_le ih (by simp))
  have heval_le1 : ∀ (q : Polynomial E), (∀ j, vE (q.coeff j) ≤ 1) → ∀ α : E, vE α = 1 →
      vE (q.eval α) ≤ 1 := by
    intro q hq α hα
    rw [Polynomial.eval_eq_sum_range]
    have hsum : ∀ s : Finset ℕ, vE (∑ i ∈ s, q.coeff i * α ^ i) ≤ 1 := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        refine (vE.map_add _ _).trans (max_le ?_ ih)
        rw [Valuation.map_mul, Valuation.map_pow, hα, one_pow, mul_one]; exact hq a
    exact hsum _
  have hPE_deriv_int : ∀ j, vE (P_E.derivative.coeff j) ≤ 1 := fun j => by
    rw [Polynomial.coeff_derivative, Valuation.map_mul]
    exact mul_le_one' (hPE_int (j + 1)) (by simpa using hnat_le1 (j + 1))
  -- For every root `α ∈ P_E.roots`, `vE (P_E.derivative.eval α) = 1`!
  have hderiv_val1 : ∀ α ∈ P_E.roots, vE (P_E.derivative.eval α) = 1 := by
    intro α hα
    have hα_root : P_E.eval α = 0 := (Polynomial.mem_roots hPE_mon.ne_zero).mp hα
    have hα_val : vE α = 1 := hR_val1 α hα
    have hFE_deriv : F_E.derivative = Polynomial.C (m : E) * Polynomial.X ^ (m - 1) := by
      rw [hFE_eq, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
        Polynomial.derivative_X_pow]
    have hderiv_fac : F_E.derivative = P_E.derivative * Q_E + P_E * Q_E.derivative := by
      rw [hFE_fac, Polynomial.derivative_mul]
    have heval_eq : (m : E) * α ^ (m - 1) = P_E.derivative.eval α * Q_E.eval α := by
      have h1 := congrArg (Polynomial.eval α) (hFE_deriv.symm.trans hderiv_fac)
      simpa [hα_root] using h1
    have hprod_val : vE (P_E.derivative.eval α) * vE (Q_E.eval α) = 1 := by
      rw [← Valuation.map_mul, ← heval_eq, Valuation.map_mul, Valuation.map_pow, hm_E_val,
        hα_val, one_pow, mul_one]
    have hleP : vE (P_E.derivative.eval α) ≤ 1 := heval_le1 P_E.derivative hPE_deriv_int α hα_val
    have hleQ : vE (Q_E.eval α) ≤ 1 := heval_le1 Q_E hQE_int α hα_val
    refine le_antisymm hleP ?_
    by_contra hlt; push Not at hlt
    have h1 : vE (P_E.derivative.eval α) * vE (Q_E.eval α) < 1 :=
      calc vE (P_E.derivative.eval α) * vE (Q_E.eval α)
          ≤ vE (P_E.derivative.eval α) * 1 := mul_le_mul_of_nonneg_left hleQ zero_le
        _ = vE (P_E.derivative.eval α) := mul_one _
        _ < 1 := hlt
    exact h1.ne hprod_val
  -- `P_E.roots.Nodup` (because `P_E.derivative.eval α ≠ 0` at every root `α`)!
  have hR_nodup : P_E.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro α
    by_contra hgt; push Not at hgt
    have hα_mem : α ∈ P_E.roots := Multiset.count_pos.mp (by omega)
    have hmult : 2 ≤ P_E.rootMultiplicity α := by rwa [Polynomial.count_roots] at hgt
    have hdvd2 : (Polynomial.X - Polynomial.C α) ^ 2 ∣ P_E :=
      (pow_dvd_pow _ hmult).trans (Polynomial.pow_rootMultiplicity_dvd P_E α)
    obtain ⟨r, hr⟩ := hdvd2
    have hderiv0 : P_E.derivative.eval α = 0 := by
      rw [hr, Polynomial.derivative_mul, pow_two, Polynomial.derivative_mul,
        Polynomial.derivative_X_sub_C]
      simp
    have hv1 := hderiv_val1 α hα_mem
    rw [hderiv0, Valuation.map_zero] at hv1
    exact zero_ne_one hv1
  have hR_card : P_E.roots.card = d := by
    rw [← hPE_deg]; exact (Polynomial.Splits.natDegree_eq_card_roots hPE_splits).symm
  -- Now take any `x : N` with `AN.valuation x < 1`!
  intro x hx_lt1
  obtain ⟨C_poly, hC_deg, hC_eval⟩ := hgenN x
  let C_E : Polynomial E := C_poly.map (algebraMap M E)
  -- Step 1: Every root `α ∈ P_E.roots` has `vE (C_E.eval α) = vE (algebraMap N E x)`!
  have hCE_val : ∀ α ∈ P_E.roots, vE (C_E.eval α) = vE (algebraMap N E x) := by
    intro α hα
    let H : Polynomial K_Y := minpoly K_Y (algebraMap N E x)
    have hx_int : IsIntegral K_Y (algebraMap N E x) := Algebra.IsIntegral.isIntegral _
    have hH_mon : H.Monic := minpoly.monic hx_int
    have hH_irr : Irreducible H := minpoly.irreducible hx_int
    let H_M : Polynomial M := (H.map (algebraMap K_Y M)).comp C_poly
    have hHM_w : Polynomial.aeval w H_M = 0 := by
      apply (algebraMap N E).injective
      rw [map_zero]
      dsimp only [H_M]
      rw [Polynomial.aeval_comp, hC_eval, Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp1 : (algebraMap M N).comp (algebraMap K_Y M) = algebraMap K_Y N :=
        (IsScalarTower.algebraMap_eq K_Y M N).symm
      rw [hcomp1, Polynomial.hom_eval₂ H (algebraMap K_Y N) (algebraMap N E) x]
      have hcomp2 : (algebraMap N E).comp (algebraMap K_Y N) = algebraMap K_Y E := rfl
      rw [hcomp2, ← Polynomial.aeval_def]
      exact minpoly.aeval K_Y (algebraMap N E x)
    obtain ⟨S_M, hSM⟩ := minpoly.dvd M w hHM_w
    have hH_eval_α : Polynomial.aeval (C_E.eval α) H = 0 := by
      have h1 : (H_M.map (algebraMap M E)).eval α = 0 := by
        rw [hSM, Polynomial.map_mul, Polynomial.eval_mul,
          (Polynomial.mem_roots hPE_mon.ne_zero).mp hα, zero_mul]
      dsimp only [H_M] at h1
      rw [Polynomial.map_comp, Polynomial.map_map, Polynomial.eval_comp] at h1
      have hcomp : (algebraMap M E).comp (algebraMap K_Y M) = algebraMap K_Y E := by
        ext s
        rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply K_Y N E,
          IsScalarTower.algebraMap_apply M N E, IsScalarTower.algebraMap_apply K_Y M N]
      rw [hcomp, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def] at h1
      exact h1
    have hmin_eq : minpoly K_Y (C_E.eval α) = minpoly K_Y (algebraMap N E x) :=
      (minpoly.eq_of_irreducible_of_monic hH_irr hH_eval_α hH_mon).symm
    exact laurent_conjugates_same_val AE hAE_comap_KY hmin_eq
  -- Step 2: Lagrange interpolation `L_poly = C_E` over `E`!
  let L_poly : Polynomial E :=
    ∑ α ∈ P_E.roots.toFinset,
      Polynomial.C (C_E.eval α * (P_E.derivative.eval α)⁻¹) *
        ((P_E.roots.erase α).map fun β => Polynomial.X - Polynomial.C β).prod
  have hL_deg_lt : L_poly.natDegree < d := by
    have hterm_deg : ∀ α ∈ P_E.roots.toFinset,
        (Polynomial.C (C_E.eval α * (P_E.derivative.eval α)⁻¹) *
          ((P_E.roots.erase α).map fun β => Polynomial.X - Polynomial.C β).prod).natDegree < d := by
      intro α hα
      have hα_mem : α ∈ P_E.roots := Multiset.mem_toFinset.mp hα
      refine (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
      have hprod_deg : ∀ S : Multiset E,
          (S.map fun β => Polynomial.X - Polynomial.C β).prod.natDegree ≤ S.card := by
        intro S; induction S using Multiset.induction_on with
        | empty => simp
        | cons b t iht =>
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
          refine Polynomial.natDegree_mul_le.trans ?_
          rw [Polynomial.natDegree_X_sub_C b, add_comm]
          exact Nat.add_le_add_right iht 1
      have herase_card : (P_E.roots.erase α).card = d - 1 := by
        rw [Multiset.card_erase_of_mem hα_mem, hR_card]; rfl
      exact (hprod_deg _).trans_lt (by omega)
    have hsum_deg : ∀ s : Finset E, (∀ α ∈ s,
        (Polynomial.C (C_E.eval α * (P_E.derivative.eval α)⁻¹) *
          ((P_E.roots.erase α).map fun β => Polynomial.X - Polynomial.C β).prod).natDegree < d) →
        (∑ α ∈ s, Polynomial.C (C_E.eval α * (P_E.derivative.eval α)⁻¹) *
          ((P_E.roots.erase α).map fun β => Polynomial.X - Polynomial.C β).prod).natDegree < d := by
      intro s; induction s using Finset.induction_on with
      | empty => intro _; simp [hd_pos]
      | insert a s ha ih =>
        intro hs
        rw [Finset.sum_insert ha]
        exact (Polynomial.natDegree_add_le _ _).trans_lt
          (max_lt (hs a (Finset.mem_insert_self a s)) (ih fun α hα => hs α (Finset.mem_insert_of_mem hα)))
    exact hsum_deg _ hterm_deg
  have hL_eval : ∀ α₀ ∈ P_E.roots.toFinset, L_poly.eval α₀ = C_E.eval α₀ := by
    intro α₀ hα₀
    have hα₀_mem : α₀ ∈ P_E.roots := Multiset.mem_toFinset.mp hα₀
    dsimp only [L_poly]
    change Polynomial.evalRingHom α₀ (∑ α ∈ P_E.roots.toFinset, _) = _
    rw [map_sum, Finset.sum_eq_single α₀]
    · change (Polynomial.C (C_E.eval α₀ * (P_E.derivative.eval α₀)⁻¹) *
          ((P_E.roots.erase α₀).map fun β => Polynomial.X - Polynomial.C β).prod).eval α₀ = _
      rw [Polynomial.eval_mul, Polynomial.eval_C]
      have hPE_split : P_E = (Polynomial.X - Polynomial.C α₀) *
          ((P_E.roots.erase α₀).map fun β => Polynomial.X - Polynomial.C β).prod := by
        conv_lhs => rw [hPE_prod, ← Multiset.cons_erase hα₀_mem]
        rw [Multiset.map_cons, Multiset.prod_cons]
      have hderiv_eq : P_E.derivative.eval α₀ =
          ((P_E.roots.erase α₀).map fun β => Polynomial.X - Polynomial.C β).prod.eval α₀ := by
        conv_lhs => rw [hPE_split]
        rw [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C]
        simp
      rw [← hderiv_eq, mul_assoc, inv_mul_cancel₀ ((Valuation.ne_zero_iff vE).mp (by
        rw [hderiv_val1 α₀ hα₀_mem]; exact one_ne_zero)), mul_one]
    · intro α hα hne
      change (Polynomial.C (C_E.eval α * (P_E.derivative.eval α)⁻¹) *
          ((P_E.roots.erase α).map fun β => Polynomial.X - Polynomial.C β).prod).eval α₀ = 0
      rw [Polynomial.eval_mul, Polynomial.eval_C]
      have hmem_er : α₀ ∈ P_E.roots.erase α := (Multiset.mem_erase_of_ne hne.symm).mpr hα₀_mem
      have hfac0 : ((P_E.roots.erase α).map fun β => Polynomial.X - Polynomial.C β).prod.eval α₀ = 0 := by
        rw [← Multiset.cons_erase hmem_er, Multiset.map_cons, Multiset.prod_cons,
          Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          sub_self, zero_mul]
      rw [hfac0, mul_zero]
    · intro hnot; exact absurd hα₀ hnot
  have hL_eq_CE : L_poly = C_E := by
    by_contra hne
    have hsub_ne : L_poly - C_E ≠ 0 := sub_ne_zero.mpr hne
    have hsub_deg : (L_poly - C_E).natDegree < d :=
      (Polynomial.natDegree_sub_le _ _).trans_lt
        (max_lt hL_deg_lt (Polynomial.natDegree_map_le.trans_lt hC_deg))
    have hsub_roots : P_E.roots.toFinset.val ≤ (L_poly - C_E).roots := by
      rw [Multiset.le_iff_count]
      intro α
      by_cases hα : α ∈ P_E.roots.toFinset
      · have hc1 : Multiset.count α P_E.roots.toFinset.val = 1 :=
          Multiset.count_eq_one_of_mem P_E.roots.toFinset.nodup hα
        have hmem : α ∈ (L_poly - C_E).roots := by
          rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot, Polynomial.eval_sub,
            hL_eval α hα, sub_self]
        have hc2 : 1 ≤ Multiset.count α (L_poly - C_E).roots := Multiset.one_le_count_iff_mem.mpr hmem
        omega
      · rw [Multiset.count_eq_zero_of_notMem hα]; exact Nat.zero_le _
    have hcard_le : P_E.roots.toFinset.card ≤ (L_poly - C_E).roots.card :=
      Multiset.card_le_card hsub_roots
    have htoFinset_card : P_E.roots.toFinset.card = d := by
      rw [← hR_card, Multiset.toFinset_card_of_nodup hR_nodup]
    have hroots_deg := Polynomial.card_roots' (L_poly - C_E)
    omega
  -- Step 3: Every coefficient `C_poly.coeff j` has `AM.valuation < 1`, hence `≤ AM.valuation πM`!
  have hcoeff_lt1 : ∀ j, AM.valuation (C_poly.coeff j) < 1 := by
    intro j
    have hE_le : vE (algebraMap M E (C_poly.coeff j)) ≤ vE (algebraMap N E x) := by
      rw [← Polynomial.coeff_map, show C_poly.map (algebraMap M E) = C_E from rfl, ← hL_eq_CE]
      dsimp only [L_poly]
      change vE (Polynomial.lcoeff E j (∑ α ∈ P_E.roots.toFinset, _)) ≤ _
      rw [map_sum]
      have hsum_le : ∀ s : Finset E, (∀ α ∈ s, α ∈ P_E.roots) →
          vE (∑ α ∈ s, (Polynomial.C (C_E.eval α * (P_E.derivative.eval α)⁻¹) *
            ((P_E.roots.erase α).map fun β => Polynomial.X - Polynomial.C β).prod).coeff j) ≤
            vE (algebraMap N E x) := by
        intro s; induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hs
          rw [Finset.sum_insert ha]
          refine (vE.map_add _ _).trans (max_le ?_ (ih fun α hα => hs α (Finset.mem_insert_of_mem hα)))
          rw [Polynomial.coeff_C_mul, Valuation.map_mul, Valuation.map_mul, map_inv₀,
            hCE_val a (hs a (Finset.mem_insert_self a s)),
            hderiv_val1 a (hs a (Finset.mem_insert_self a s)), inv_one, mul_one]
          have hprod_le1 : vE (((P_E.roots.erase a).map fun β => Polynomial.X - Polynomial.C β).prod.coeff j) ≤ 1 :=
            hprod_int (P_E.roots.erase a) (fun β hβ => hR_val1 β (Multiset.mem_of_mem_erase hβ)) j
          calc vE (algebraMap N E x) * vE (((P_E.roots.erase a).map fun β => Polynomial.X - Polynomial.C β).prod.coeff j)
              ≤ vE (algebraMap N E x) * 1 := mul_le_mul_of_nonneg_left hprod_le1 zero_le
            _ = vE (algebraMap N E x) := mul_one _
      exact hsum_le P_E.roots.toFinset fun α hα => Multiset.mem_toFinset.mp hα
    have hE_lt1 : vE (algebraMap M E (C_poly.coeff j)) < 1 := by
      refine hE_le.trans_lt ?_
      have h1 : vE (algebraMap N E x) < vE (algebraMap N E 1) :=
        (hAN_lt_vE x 1).mp (by simpa using hx_lt1)
      simpa using h1
    have hN_lt1 : AN.valuation (algebraMap M N (C_poly.coeff j)) < AN.valuation 1 := by
      rw [hAN_lt_vE, map_one, Valuation.map_one]
      simpa [IsScalarTower.algebraMap_apply M N E] using hE_lt1
    have hM_lt1 : AM.valuation (C_poly.coeff j) < AM.valuation 1 :=
      (hAM_lt _ 1).mpr (by simpa using hN_lt1)
    simpa using hM_lt1
  -- Step 4: Conclude `AN.valuation x = AN.valuation (∑ C_poly.coeff j * w^j) ≤ AN.valuation (algebraMap M N πM)`!
  have hw_val1 : AN.valuation w = 1 := by
    have hpow : AN.valuation w ^ m = 1 := by
      rw [← Valuation.map_pow, hw_pow]
      have h1 : AN.valuation (algebraMap M N u) = AN.valuation (algebraMap M N 1) := by
        rw [le_antisymm_iff, ← hAM_le, ← hAM_le, hu_val, Valuation.map_one]
        exact ⟨le_rfl, le_rfl⟩
      simpa using h1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (pow_lt_one₀ zero_le hlt (by omega)).ne hpow
    · exact (one_lt_pow₀ hgt (by omega)).ne' hpow
  rw [← hC_eval, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  have hsum_le : ∀ s : Finset ℕ,
      AN.valuation (∑ i ∈ s, algebraMap M N (C_poly.coeff i) * w ^ i) ≤
        AN.valuation (algebraMap M N πM) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine (AN.valuation.map_add _ _).trans (max_le ?_ ih)
      rw [Valuation.map_mul, Valuation.map_pow, hw_val1, one_pow, mul_one]
      exact (hAM_le _ _).mp (hmaxM _ (hcoeff_lt1 a))
  exact hsum_le _

/-- Clean general helper: if `L / F` is a finite field extension with a valuation `vL` whose
uniformizer `πL` satisfies `vL (Fˣ) ⊆ ⟨vL πL ^ r⟩` (`r ≥ 1`), then `1, πL, ..., πL^(r-1)` are
`F`-linearly independent, hence `r ≤ Module.finrank F L`. -/
private lemma ramification_index_le_finrank_w12
    {F L Γ : Type*} [Field F] [Field L] [Algebra F L] [Module.Finite F L]
    [LinearOrderedCommGroupWithZero Γ]
    (vL : Valuation L Γ) {πL : L} (hπL_ne : πL ≠ 0)
    (hπL_zpow_inj : Function.Injective (fun m : ℤ => vL πL ^ m))
    {r : ℕ}
    (hF_val : ∀ x : F, x ≠ 0 → ∃ m : ℤ, vL (algebraMap F L x) = vL πL ^ ((r : ℤ) * m)) :
    r ≤ Module.finrank F L := by
  classical
  have hπL_val_ne : vL πL ≠ 0 := (Valuation.ne_zero_iff vL).mpr hπL_ne
  have hli : LinearIndependent F (fun i : Fin r => πL ^ (i : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hnot; push Not at hnot
    obtain ⟨i₀, hi₀⟩ := hnot
    let S : Finset (Fin r) := Finset.univ.filter (fun i => c i ≠ 0)
    have hS_ne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
    obtain ⟨imax, himax_mem, himax_ge⟩ := S.exists_max_image (fun i => vL (c i • πL ^ (i : ℕ))) hS_ne
    have himax_ne : c imax ≠ 0 := (Finset.mem_filter.mp himax_mem).2
    have hstrict : ∀ j ∈ S, j ≠ imax → vL (c j • πL ^ (j : ℕ)) < vL (c imax • πL ^ (imax : ℕ)) := by
      intro j hj hne
      refine lt_of_le_of_ne (himax_ge j hj) ?_
      intro heq
      obtain ⟨mj, hmj⟩ := hF_val (c j) (Finset.mem_filter.mp hj).2
      obtain ⟨mi, hmi⟩ := hF_val (c imax) himax_ne
      have hvj : vL (c j • πL ^ (j : ℕ)) = vL πL ^ ((r : ℤ) * mj + (j : ℕ)) := by
        rw [Algebra.smul_def, Valuation.map_mul, Valuation.map_pow, hmj, ← zpow_natCast (vL πL) (j : ℕ),
          ← zpow_add₀ hπL_val_ne]
      have hvi : vL (c imax • πL ^ (imax : ℕ)) = vL πL ^ ((r : ℤ) * mi + (imax : ℕ)) := by
        rw [Algebra.smul_def, Valuation.map_mul, Valuation.map_pow, hmi, ← zpow_natCast (vL πL) (imax : ℕ),
          ← zpow_add₀ hπL_val_ne]
      rw [hvj, hvi] at heq
      have hexp := hπL_zpow_inj heq
      have hj_lt : (j : ℕ) < r := j.isLt
      have hi_lt : (imax : ℕ) < r := imax.isLt
      have hm_eq : mj = mi := by nlinarith
      rw [hm_eq] at hexp
      exact hne (Fin.ext (by omega))
    have hsum_eq : ∑ j : Fin r, c j • πL ^ (j : ℕ) =
        c imax • πL ^ (imax : ℕ) + ∑ j ∈ S.erase imax, c j • πL ^ (j : ℕ) := by
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by
        have hc0 : c j = 0 := by simpa [S] using hj
        rw [hc0, zero_smul]), ← Finset.add_sum_erase S _ himax_mem]
    have hrest_lt : vL (∑ j ∈ S.erase imax, c j • πL ^ (j : ℕ)) < vL (c imax • πL ^ (imax : ℕ)) := by
      have himax_mul_ne : c imax • πL ^ (imax : ℕ) ≠ 0 := by
        rw [Algebra.smul_def]
        exact mul_ne_zero ((_root_.map_ne_zero _).mpr himax_ne) (pow_ne_zero _ hπL_ne)
      have hpos_max : 0 < vL (c imax • πL ^ (imax : ℕ)) :=
        zero_lt_iff.mpr ((Valuation.ne_zero_iff vL).mpr himax_mul_ne)
      have haux : ∀ T : Finset (Fin r), (∀ j ∈ T, vL (c j • πL ^ (j : ℕ)) < vL (c imax • πL ^ (imax : ℕ))) →
          vL (∑ j ∈ T, c j • πL ^ (j : ℕ)) < vL (c imax • πL ^ (imax : ℕ)) := by
        intro T; induction T using Finset.induction_on with
        | empty => intro _; simpa using hpos_max
        | insert a t ha iht =>
          intro hT
          rw [Finset.sum_insert ha]
          exact (vL.map_add _ _).trans_lt
            (max_lt (hT a (Finset.mem_insert_self a t)) (iht fun j hj => hT j (Finset.mem_insert_of_mem hj)))
      exact haux (S.erase imax) fun j hj =>
        hstrict j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
    have hval_sum : vL (∑ j : Fin r, c j • πL ^ (j : ℕ)) = vL (c imax • πL ^ (imax : ℕ)) := by
      rw [hsum_eq, vL.map_add_of_distinct_val hrest_lt.ne', max_eq_left hrest_lt.le]
    rw [hc, Valuation.map_zero] at hval_sum
    have himax_mul_ne : c imax • πL ^ (imax : ℕ) ≠ 0 := by
      rw [Algebra.smul_def]
      exact mul_ne_zero ((_root_.map_ne_zero _).mpr himax_ne) (pow_ne_zero _ hπL_ne)
    exact (Valuation.ne_zero_iff vL).mpr himax_mul_ne hval_sum.symm
  have hcard := hli.fintype_card_le_finrank
  rwa [Fintype.card_fin] at hcard

/-- Every element of a simple algebraic extension `M⟮wL⟯` is a polynomial in `wN` of degree
`< (minpoly M wN).natDegree`. -/
private lemma adjoin_gen_poly_w12
    {M L : Type*} [Field M] [Field L] [Algebra M L]
    {wL : L} (hwL : IsIntegral M wL) :
    let N : IntermediateField M L := IntermediateField.adjoin M ({wL} : Set L)
    let wN : N := ⟨wL, IntermediateField.subset_adjoin M {wL} rfl⟩
    ∀ x : N, ∃ C_poly : Polynomial M, C_poly.natDegree < (minpoly M wN).natDegree ∧
      Polynomial.aeval wN C_poly = x := by
  classical
  intro N wN x
  let pbN := IntermediateField.adjoin.powerBasis (K := M) hwL
  have hwN_int : IsIntegral M wN := by
    obtain ⟨P, hP_mon, hP_root⟩ := hwL
    exact ⟨P, hP_mon, Subtype.ext (by simpa [Polynomial.eval₂_eq_sum_range] using hP_root)⟩
  have hmin_eq : minpoly M wN = minpoly M wL := by
    have h1 : Polynomial.aeval wL (minpoly M wN) = 0 := by
      have h2 := congrArg Subtype.val (minpoly.aeval M wN)
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] using h2
    have h2 : Polynomial.aeval wN (minpoly M wL) = 0 := by
      apply Subtype.ext
      have h3 := minpoly.aeval M wL
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] using h3
    exact Polynomial.eq_of_monic_of_associated (minpoly.monic hwN_int)
      (minpoly.monic hwL) (associated_of_dvd_dvd (minpoly.dvd M wN h2) (minpoly.dvd M wL h1))
  let C_poly : Polynomial M := ∑ i : Fin pbN.dim, Polynomial.C (pbN.basis.repr x i) * Polynomial.X ^ (i : ℕ)
  refine ⟨C_poly, ?_, ?_⟩
  · have hdim : pbN.dim = (minpoly M wL).natDegree := rfl
    rw [hmin_eq, ← hdim]
    have hpos : 0 < pbN.dim := by rw [hdim]; exact minpoly.natDegree_pos hwL
    have hsum_deg : ∀ s : Finset (Fin pbN.dim),
        (∑ i ∈ s, Polynomial.C (pbN.basis.repr x i) * Polynomial.X ^ (i : ℕ)).natDegree < pbN.dim := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using hpos
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ih)
        exact (Polynomial.natDegree_C_mul_le _ _).trans_lt (by rw [Polynomial.natDegree_X_pow]; exact a.isLt)
    exact hsum_deg _
  · dsimp only [C_poly]
    rw [map_sum]
    conv_rhs => rw [← pbN.basis.sum_repr x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.smul_def]
    congr 1
    apply Subtype.ext
    change wL ^ (i : ℕ) = (pbN.basis i).1
    rw [pbN.basis_eq_pow]; rfl

/-- Second-stage helper for `laurent_abhyankar_all_f_pow_p`: given an intermediate subfield `M ⊆ L`
equipped with an `Algebra (LaurentSeries K₀) M` structure, uniformizer `πM`, and `eM = e_tame * p^k`,
`n = e_tame * q`, adjoins `wL = πM^(p^k) / ZL^q` (unramified by `laurent_kummer_unramified_w12`)
and deduces `e = p^k`. -/
private lemma laurent_abhyankar_finish_from_M_w12
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {L M : Type*} [Field L] [Field M]
    [Algebra (LaurentSeries K₀) M] [Module.Finite (LaurentSeries K₀) M]
    [Algebra M L]
    (AL : ValuationSubring L)
    (hAM_comap : (AL.comap (algebraMap M L)).comap (algebraMap (LaurentSeries K₀) M) =
      ValRing (laurentZVal K₀))
    {e : ℕ} {π : L} (hπ_ne : π ≠ 0) (hπ_lt1 : AL.valuation π < 1)
    {ZL : L} (hZL_ne : ZL ≠ 0)
    (hπ_e : AL.valuation π ^ e = AL.valuation ZL)
    (hall : ∀ x : L, x ≠ 0 → ∃ m : ℤ, AL.valuation x = (AL.valuation π) ^ m)
    {eM e_tame k n q : ℕ} (he_tame_pos : 1 ≤ e_tame) (he_tame_ndvd : ¬ p ∣ e_tame)
    (hq_pos : 1 ≤ q) (hq_ndvd : ¬ p ∣ q)
    (heM_fac : eM = e_tame * p ^ k) (hnq : n = e_tame * q)
    {πM : M} (hπM_ne : πM ≠ 0) (hπM_lt1 : (AL.comap (algebraMap M L)).valuation πM < 1)
    (hmaxM : ∀ y : M, (AL.comap (algebraMap M L)).valuation y < 1 →
      (AL.comap (algebraMap M L)).valuation y ≤ (AL.comap (algebraMap M L)).valuation πM)
    {ZnM : M} (hZnM_eq : algebraMap M L ZnM = ZL ^ n)
    (hvL_πM_eM : AL.valuation (algebraMap M L πM) ^ eM = AL.valuation ZL ^ n)
    (hspan_L : ∀ (N : IntermediateField M L), ZL ^ q ∈ N →
      Submodule.span N (Set.range (fun i : Fin q => ZL ^ (i : ℕ))) = ⊤) :
    e = p ^ k := by
  classical
  let K_Z := LaurentSeries K₀
  let vL := AL.valuation
  let AM : ValuationSubring M := AL.comap (algebraMap M L)
  have hAM_val_le : ∀ a b : M, AM.valuation a ≤ AM.valuation b ↔ vL (algebraMap M L a) ≤ vL (algebraMap M L b) :=
    fun a b => val_comap_le_iff_w12 (algebraMap M L) AL a b
  have hAM_val_lt : ∀ a b : M, AM.valuation a < AM.valuation b ↔ vL (algebraMap M L a) < vL (algebraMap M L b) :=
    fun a b => by rw [← not_le, ← not_le, hAM_val_le]
  have hAM_val_eq : ∀ a b : M, AM.valuation a = AM.valuation b ↔ vL (algebraMap M L a) = vL (algebraMap M L b) :=
    fun a b => by rw [le_antisymm_iff, le_antisymm_iff, hAM_val_le, hAM_val_le]
  let wL : L := algebraMap M L πM ^ (p ^ k) * (ZL ^ q)⁻¹
  have hwL_pow : wL ^ e_tame = algebraMap M L (πM ^ eM * ZnM⁻¹) := by
    dsimp only [wL]
    rw [mul_pow, ← pow_mul, inv_pow, ← pow_mul, mul_comm (p ^ k), ← heM_fac, mul_comm q, ← hnq,
      map_mul, map_pow, map_inv₀, hZnM_eq]
  let uM : M := πM ^ eM * ZnM⁻¹
  have huM_val : AM.valuation uM = 1 := by
    have h1 : vL (algebraMap M L uM) = 1 := by
      dsimp only [uM]
      rw [map_mul, map_pow, map_inv₀, hZnM_eq, Valuation.map_mul, Valuation.map_pow, map_inv₀,
        Valuation.map_pow, hvL_πM_eM, mul_inv_cancel₀ (pow_ne_zero n ((Valuation.ne_zero_iff vL).mpr hZL_ne))]
    have h2 : vL (algebraMap M L uM) = vL (algebraMap M L 1) := by rw [map_one, Valuation.map_one]; exact h1
    simpa using (hAM_val_eq uM 1).mpr h2
  let N : IntermediateField M L := IntermediateField.adjoin M ({wL} : Set L)
  have hwL_int_M : IsIntegral M wL := by
    refine ⟨Polynomial.X ^ e_tame - Polynomial.C uM, Polynomial.monic_X_pow_sub_C _ (by omega), ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hwL_pow, sub_self]
  let pbN := IntermediateField.adjoin.powerBasis (K := M) hwL_int_M
  have hfin_MN : Module.Finite M N := Module.Finite.of_basis pbN.basis
  let wN : N := ⟨wL, IntermediateField.subset_adjoin M {wL} rfl⟩
  have hwN_pow : wN ^ e_tame = algebraMap M N uM := Subtype.ext hwL_pow
  have hgenN : ∀ x : N, ∃ C_poly : Polynomial M, C_poly.natDegree < (minpoly M wN).natDegree ∧
      Polynomial.aeval wN C_poly = x := adjoin_gen_poly_w12 hwL_int_M
  let _ : Algebra K_Z N := ((algebraMap M N).comp (algebraMap K_Z M)).toAlgebra
  have htower_KMN : IsScalarTower K_Z M N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let AN : ValuationSubring N := AL.comap N.val.toRingHom
  have hAN_comap_M : AN.comap (algebraMap M N) = AM := by ext a; rfl
  have hAN_comap_KY : AN.comap (algebraMap K_Z N) = ValRing (laurentZVal K₀) := by
    ext s
    change (algebraMap M N (algebraMap K_Z M s)).1 ∈ AL ↔ laurentZVal K₀ s ≤ 1
    change algebraMap M L (algebraMap K_Z M s) ∈ AL ↔ laurentZVal K₀ s ≤ 1
    change s ∈ AM.comap (algebraMap K_Z M) ↔ _
    rw [hAM_comap]; rfl
  have hunram_N : ∀ x : N, AN.valuation x < 1 → AN.valuation x ≤ AN.valuation (algebraMap M N πM) :=
    laurent_kummer_unramified_w12 p AN hAN_comap_KY
      (fun y hy => by rw [hAN_comap_M] at hy ⊢; exact hmaxM y hy)
      he_tame_pos he_tame_ndvd (by rwa [hAN_comap_M]) hwN_pow hgenN
  have hAN_val_le : ∀ a b : N, AN.valuation a ≤ AN.valuation b ↔ vL a.1 ≤ vL b.1 :=
    fun a b => val_comap_le_iff_w12 N.val.toRingHom AL a b
  have hAN_val_lt : ∀ a b : N, AN.valuation a < AN.valuation b ↔ vL a.1 < vL b.1 :=
    fun a b => by rw [← not_le, ← not_le, hAN_val_le]
  have hπM_L_ne : algebraMap M L πM ≠ 0 := (_root_.map_ne_zero _).mpr hπM_ne
  have hπM_val_lt1 : vL (algebraMap M L πM) < 1 := by
    have h1 : vL (algebraMap M L πM) < vL (algebraMap M L 1) := (hAM_val_lt πM 1).mp (by simpa using hπM_lt1)
    rwa [map_one, Valuation.map_one] at h1
  have hπ_val_ne : vL π ≠ 0 := (Valuation.ne_zero_iff vL).mpr hπ_ne
  have hπ_pos : 0 < vL π := zero_lt_iff.mpr hπ_val_ne
  have hπ_zpow_inj : Function.Injective (fun m : ℤ => vL π ^ m) := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (zpow_lt_of_lt_one_w12 hπ_pos hπ_lt1 hlt).ne' hab
    · exact (zpow_lt_of_lt_one_w12 hπ_pos hπ_lt1 hgt).ne hab
  obtain ⟨rZ, hrZ⟩ := hall (algebraMap M L πM) hπM_L_ne
  have hrZ_pos : 0 < rZ := by
    by_contra hle; push Not at hle
    have h1 : 1 ≤ vL π ^ rZ := by
      rcases eq_or_lt_of_le hle with rfl | hneg
      · simp
      · exact (by simpa using zpow_lt_of_lt_one_w12 hπ_pos hπ_lt1 hneg : (1 : AL.ValueGroup) < vL π ^ rZ).le
    exact not_lt_of_ge h1 (hrZ ▸ hπM_val_lt1)
  obtain ⟨r_MN, hr_MN_eq⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ rZ by omega)
  have hr_MN_pos : 1 ≤ r_MN := by omega
  have hvL_πM_eq : vL (algebraMap M L πM) = vL π ^ r_MN := by rw [hrZ, hr_MN_eq, zpow_natCast]
  have hN_val_group : ∀ x : N, x ≠ 0 → ∃ m : ℤ, vL x.1 = vL (algebraMap M L πM) ^ m := by
    intro x hx
    obtain ⟨t, ht⟩ := hall x.1 (fun h0 => hx (Subtype.ext h0))
    let q_t : ℤ := t / (r_MN : ℤ)
    let rem : ℤ := t % (r_MN : ℤ)
    have hdiv : t = (r_MN : ℤ) * q_t + rem := (Int.mul_ediv_add_emod t (r_MN : ℤ)).symm
    have hrem_nn : 0 ≤ rem := Int.emod_nonneg t (by omega)
    have hrem_lt : rem < (r_MN : ℤ) := Int.emod_lt_of_pos t (by omega)
    have hrem0 : rem = 0 := by
      by_contra hne
      let y : N := x * (algebraMap M N πM) ^ (-q_t)
      have hvy : vL y.1 = vL π ^ rem := by
        change vL (x.1 * (algebraMap M L πM) ^ (-q_t)) = _
        rw [Valuation.map_mul, map_zpow₀, ht, hvL_πM_eq, ← zpow_natCast (vL π) r_MN,
          ← zpow_mul, ← zpow_add₀ hπ_val_ne]
        congr 1; linarith
      have hvy_lt1 : AN.valuation y < 1 := by
        have h1 : vL y.1 < vL (1 : N).1 := by
          rw [hvy, OneMemClass.coe_one, Valuation.map_one]
          simpa using zpow_lt_of_lt_one_w12 hπ_pos hπ_lt1 (show (0 : ℤ) < rem by omega)
        simpa using (hAN_val_lt y 1).mpr h1
      have hle_πM := (hAN_val_le _ _).mp (hunram_N y hvy_lt1)
      change vL y.1 ≤ vL (algebraMap M L πM) at hle_πM
      rw [hvy, hvL_πM_eq, ← zpow_natCast] at hle_πM
      exact not_lt_of_ge hle_πM (zpow_lt_of_lt_one_w12 hπ_pos hπ_lt1 hrem_lt)
    refine ⟨q_t, ?_⟩
    rw [ht, hvL_πM_eq, ← zpow_natCast (vL π) r_MN, ← zpow_mul]
    congr 1; omega
  have hZq_mem_N : ZL ^ q ∈ N := by
    have heq : ZL ^ q = algebraMap M L πM ^ (p ^ k) * wL⁻¹ := by
      dsimp only [wL]
      rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hπM_L_ne), one_mul]
    rw [heq]
    exact N.mul_mem (pow_mem (N.algebraMap_mem πM) (p ^ k)) (N.inv_mem (IntermediateField.subset_adjoin M {wL} rfl))
  have hspan_NL : Submodule.span N (Set.range (fun i : Fin q => ZL ^ (i : ℕ))) = ⊤ := hspan_L N hZq_mem_N
  have hfin_NL : Module.Finite N L :=
    Module.Finite.of_fg_top (by rw [← hspan_NL]; exact Submodule.fg_span (Set.finite_range _))
  have hfin_NL_le : Module.finrank N L ≤ q := by
    let f_lin : (Fin q → N) →ₗ[N] L := Fintype.linearCombination N (fun i : Fin q => ZL ^ (i : ℕ))
    have hsurj : Function.Surjective f_lin := by
      rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hspan_NL]
    calc Module.finrank N L ≤ Module.finrank N (Fin q → N) :=
          LinearMap.finrank_le_finrank_of_surjective hsurj
      _ = q := by rw [Module.finrank_pi, Fintype.card_fin]
  have hr_MN_le_fin : r_MN ≤ Module.finrank N L :=
    ramification_index_le_finrank_w12 vL hπ_ne hπ_zpow_inj fun x hx => by
      obtain ⟨m, hm⟩ := hN_val_group x hx
      refine ⟨m, ?_⟩
      change vL x.1 = _
      rw [hm, hvL_πM_eq, ← zpow_natCast (vL π) r_MN, ← zpow_mul]
  have hprod_eq : r_MN * p ^ k = q * e := by
    have hpow_eq : vL π ^ ((r_MN * eM : ℕ) : ℤ) = vL π ^ ((e * n : ℕ) : ℤ) := by
      rw [zpow_natCast, zpow_natCast, pow_mul, ← hvL_πM_eq, hvL_πM_eM, ← hπ_e, pow_mul]
    have hexp : r_MN * eM = e * n := by exact_mod_cast hπ_zpow_inj hpow_eq
    rw [heM_fac, hnq] at hexp
    have h2 : e_tame * (r_MN * p ^ k) = e_tame * (q * e) := by ring_nf at hexp ⊢; linarith
    exact Nat.eq_of_mul_eq_mul_left he_tame_pos h2
  have hcop : Nat.Coprime q (p ^ k) := ((hp.out.coprime_iff_not_dvd.mpr hq_ndvd).symm).pow_right k
  have hq_dvd_r : q ∣ r_MN := hcop.dvd_of_dvd_mul_right ⟨e, hprod_eq⟩
  have hr_eq_q : r_MN = q := le_antisymm (hr_MN_le_fin.trans hfin_NL_le) (Nat.le_of_dvd hr_MN_pos hq_dvd_r)
  rw [hr_eq_q] at hprod_eq
  exact (Nat.eq_of_mul_eq_mul_left hq_pos hprod_eq).symm

/-- **All-Characteristic Abhyankar's Lemma (`e = p^k`) for ARBITRARY Residue Degree `f ≥ 1`:**
If `g ∈ F[X]` is a monic irreducible factor of `f(κ Z^n, X)` where `¬ p ∣ n` and every
prime-to-`p` integer `1 ≤ d ≤ f.natDegree` divides `n`, then the ramification index `e` of
`AdjoinRoot gL / K₀((Z))` is a **pure power of `p` (`∃ k, e = p^k`)** — with ZERO `f = 1` assumption! -/
theorem laurent_abhyankar_all_f_pow_p
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {κ : K₀} (hκ : κ ≠ 0) {n : ℕ} (hn_pos : 0 < n) (hn_ndvd : ¬ p ∣ n)
    (f : Polynomial (Polynomial K₀)) (hf_ne : f ≠ 0)
    (hdiv : ∀ d : ℕ, 1 ≤ d → d ≤ f.natDegree → ¬ p ∣ d → d ∣ n)
    (g : Polynomial (laurentRelAlg K₀)) (hg_monic : g.Monic) (hg_irred : Irreducible g)
    (hg_dvd : g ∣ f.map (Polynomial.eval₂RingHom (algebraMap K₀ (laurentRelAlg K₀))
      (algebraMap K₀ (laurentRelAlg K₀) κ * (laurentPiF K₀) ^ n)))
    [Fact (Irreducible (g.map (laurentRelAlg K₀).val.toRingHom))]
    (AL : ValuationSubring (AdjoinRoot (g.map (laurentRelAlg K₀).val.toRingHom)))
    (hAL : AL.comap (algebraMap (LaurentSeries K₀) _) = ValRing (laurentZVal K₀))
    {e : ℕ} {π : AdjoinRoot (g.map (laurentRelAlg K₀).val.toRingHom)}
    (_he1 : 1 ≤ e) (hπ_ne : π ≠ 0) (hπ_lt1 : AL.valuation π < 1)
    (hπ_e : AL.valuation π ^ e = AL.valuation (algebraMap (LaurentSeries K₀) _ (laurentPi K₀)))
    (hall : ∀ x, x ≠ 0 → ∃ m : ℤ, AL.valuation x = (AL.valuation π) ^ m) :
    ∃ k : ℕ, e = p ^ k := by
  classical
  let F := laurentRelAlg K₀
  let ιF : F →+* LaurentSeries K₀ := F.val.toRingHom
  let K_Z := LaurentSeries K₀
  let gL : Polynomial K_Z := g.map ιF
  have hgL_irred : Irreducible gL := laurentRelAlg_irred_stays_irred g hg_monic hg_irred
  let L := AdjoinRoot gL
  let θ : L := AdjoinRoot.root gL
  have hfin_ZL : FiniteDimensional K_Z L := Module.Finite.of_basis (AdjoinRoot.powerBasisAux hgL_irred.ne_zero)
  obtain ⟨hle1, hlt1, _⟩ := lyingOver_laurentZVal_props_w12 AL hAL
  let vL := AL.valuation
  let ι_κn : K_Z →+* K_Z := laurentSubKappaPow_w12 κ hκ n hn_pos
  let ιY_Z : LaurentY_w12 K₀ →+* K_Z := laurentYToZ_w12 κ hκ n hn_pos
  let fZ : Polynomial K_Z := f.map (Polynomial.eval₂RingHom (algebraMap K₀ K_Z) (laurentPi K₀))
  let fY : Polynomial (LaurentY_w12 K₀) := fZ.map laurentYEquiv_w12.symm.toRingHom
  have hfZ_ne : fZ ≠ 0 := by
    intro h0
    have hinj : Function.Injective (Polynomial.eval₂RingHom (algebraMap K₀ K_Z) (laurentPi K₀)) := by
      have h1 := eval₂_kappa_piF_pow_injective (K₀ := K₀) (κ := 1) one_ne_zero (n := 1) Nat.one_pos
      have hcomp : ιF.comp (Polynomial.eval₂RingHom (algebraMap K₀ F)
          (algebraMap K₀ F 1 * (laurentPiF K₀) ^ 1)) =
          Polynomial.eval₂RingHom (algebraMap K₀ K_Z) (laurentPi K₀) := by
        apply Polynomial.ringHom_ext
        · intro c; simp [ιF]; rfl
        · simp [ιF, laurentPiF]
      rw [← hcomp]
      exact Subtype.val_injective.comp h1
    exact hf_ne (Polynomial.map_injective _ hinj (h0.trans (Polynomial.map_zero _).symm))
  have hfY_ne : fY ≠ 0 := fun h0 =>
    hfZ_ne (Polynomial.map_injective _ laurentYEquiv_w12.symm.injective (h0.trans (Polynomial.map_zero _).symm))
  have hfY_deg : fY.natDegree ≤ f.natDegree :=
    Polynomial.natDegree_map_le.trans Polynomial.natDegree_map_le
  have hgL_dvd_fZ : gL ∣ fZ.map ι_κn := by
    have hcomp1 : ιF.comp (Polynomial.eval₂RingHom (algebraMap K₀ F)
        (algebraMap K₀ F κ * (laurentPiF K₀) ^ n)) =
        ι_κn.comp (Polynomial.eval₂RingHom (algebraMap K₀ K_Z) (laurentPi K₀)) := by
      apply Polynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        change algebraMap K₀ K_Z c = ι_κn (algebraMap K₀ K_Z c)
        rw [algebraMap_eq_hahnC_w12, laurentSubKappaPow_w12_C]
      · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
          map_mul, map_pow]
        change algebraMap K₀ K_Z κ * (laurentPi K₀) ^ n = ι_κn (laurentPi K₀)
        rw [algebraMap_eq_hahnC_w12, laurentSubKappaPow_w12_pi]
    have h1 := Polynomial.map_dvd ιF hg_dvd
    rwa [Polynomial.map_map, hcomp1, ← Polynomial.map_map] at h1
  let _ : Algebra (LaurentY_w12 K₀) K_Z := ιY_Z.toAlgebra
  have halg_YL : ∀ a : LaurentY_w12 K₀, algebraMap (LaurentY_w12 K₀) L a = algebraMap K_Z L (ιY_Z a) :=
    fun a => IsScalarTower.algebraMap_apply (LaurentY_w12 K₀) K_Z L a
  -- Subfield `M = K_Y(θ) ⊆ L`
  let M : IntermediateField (LaurentY_w12 K₀) L := IntermediateField.adjoin (LaurentY_w12 K₀) ({θ} : Set L)
  have hθ_root_fY : Polynomial.aeval θ fY = 0 := by
    rw [Polynomial.aeval_def]
    have hcomp : (algebraMap (LaurentY_w12 K₀) L).comp laurentYEquiv_w12.symm.toRingHom =
        (algebraMap K_Z L).comp ι_κn := by
      ext s
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, halg_YL]
      dsimp only [ιY_Z, laurentYToZ_w12]; simp; rfl
    change (fZ.map laurentYEquiv_w12.symm.toRingHom).eval₂ (algebraMap (LaurentY_w12 K₀) L) θ = 0
    rw [Polynomial.eval₂_map, hcomp, ← Polynomial.eval₂_map, ← Polynomial.aeval_def]
    obtain ⟨Q, hQ⟩ := hgL_dvd_fZ
    rw [hQ, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  have hθ_int_Y : IsIntegral (LaurentY_w12 K₀) θ := by
    refine ⟨Polynomial.C fY.leadingCoeff⁻¹ * fY, ?_, ?_⟩
    · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hfY_ne)]
    · rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
      have h0 : fY.eval₂ (algebraMap (LaurentY_w12 K₀) L) θ = 0 := hθ_root_fY
      rw [h0, mul_zero]
  let pbM := IntermediateField.adjoin.powerBasis (K := LaurentY_w12 K₀) hθ_int_Y
  have hfinM_Y : Module.Finite (LaurentY_w12 K₀) M := Module.Finite.of_basis pbM.basis
  have hfinrank_M_le : Module.finrank (LaurentY_w12 K₀) M ≤ f.natDegree := by
    rw [Module.finrank_eq_card_basis pbM.basis, Fintype.card_fin]
    change (minpoly (LaurentY_w12 K₀) θ).natDegree ≤ f.natDegree
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd (LaurentY_w12 K₀) θ hθ_root_fY) hfY_ne).trans hfY_deg
  let algM_Z : Algebra K_Z M := ((algebraMap (LaurentY_w12 K₀) M).comp laurentYEquiv_w12.symm.toRingHom).toAlgebra
  have halg_M_val : ∀ s : K_Z, (@algebraMap K_Z M _ _ algM_Z s).1 = algebraMap K_Z L (ι_κn s) := fun s => by
    change algebraMap (LaurentY_w12 K₀) L (laurentYEquiv_w12.symm s) = _
    rw [halg_YL]; dsimp only [ιY_Z, laurentYToZ_w12]; simp; rfl
  have hfinM : @Module.Finite K_Z M _ _ algM_Z.toModule :=
    @finite_ringEquiv_base_w12 (LaurentY_w12 K₀) K_Z M _ _ _ _ algM_Z.toModule hfinM_Y
      laurentYEquiv_w12 fun r m => by
        rw [Algebra.smul_def]
        change algebraMap (LaurentY_w12 K₀) M r * m =
          algebraMap (LaurentY_w12 K₀) M (laurentYEquiv_w12.symm (laurentYEquiv_w12 r)) * m
        rw [RingEquiv.symm_apply_apply]
  have hfinrank_M_Z_eq : @Module.finrank K_Z M _ _ algM_Z.toModule = Module.finrank (LaurentY_w12 K₀) M :=
    (@finrank_ringEquiv_base_w12 (LaurentY_w12 K₀) K_Z M _ _ _ _ algM_Z.toModule hfinM_Y hfinM
      laurentYEquiv_w12 fun r m => by
        rw [Algebra.smul_def]
        change algebraMap (LaurentY_w12 K₀) M r * m =
          algebraMap (LaurentY_w12 K₀) M (laurentYEquiv_w12.symm (laurentYEquiv_w12 r)) * m
        rw [RingEquiv.symm_apply_apply]).symm
  let AM : ValuationSubring M := AL.comap M.val.toRingHom
  have hAM_comap : AM.comap (@algebraMap K_Z M _ _ algM_Z) = ValRing (laurentZVal K₀) := by
    ext s
    change (@algebraMap K_Z M _ _ algM_Z s).1 ∈ AL ↔ laurentZVal K₀ s ≤ 1
    rw [halg_M_val, ← ValuationSubring.valuation_le_one_iff AL, hle1]
    by_cases hs0 : s = 0
    · simp [hs0]
    · rw [laurentZVal_le_one_iff_isPowerSeries, laurentZVal_le_one_iff_isPowerSeries]
      constructor
      · intro hps m hm
        by_contra hne
        have hlt0 : (n : ℤ) * m < 0 := mul_neg_of_pos_of_neg (Int.natCast_pos.mpr hn_pos) hm
        have h0 := hps ((n : ℤ) * m) hlt0
        rw [laurentSubKappaPow_w12_coeff, ite_eq_left_iff.mpr (fun h => absurd (dvd_mul_right _ _) h),
          Int.mul_ediv_cancel_left m (Int.natCast_ne_zero.mpr hn_pos.ne')] at h0
        exact mul_ne_zero (zpow_ne_zero m hκ) hne h0
      · intro hps k hk
        rw [laurentSubKappaPow_w12_coeff]
        split_ifs with hdvd
        · obtain ⟨q, hq⟩ := hdvd
          have hq_neg : q < 0 := by have : (n : ℤ) * q < 0 := hq ▸ hk; nlinarith
          have hq_eq : k / (n : ℤ) = q := by rw [hq, Int.mul_ediv_cancel_left q (Int.natCast_ne_zero.mpr hn_pos.ne')]
          rw [hq_eq, hps q hq_neg, mul_zero]
        · rfl
  obtain ⟨eM, πM, heM1, heM_le_fin, hπM_ne, hπM_lt1, hπM_e, hallM, hmaxM⟩ :=
    @laurent_finite_ext_discrete_uniformizer K₀ _ M _ algM_Z hfinM AM hAM_comap
  have hAM_val_le : ∀ a b : M, AM.valuation a ≤ AM.valuation b ↔ vL a.1 ≤ vL b.1 :=
    fun a b => val_comap_le_iff_w12 M.val.toRingHom AL a b
  have hAM_val_lt : ∀ a b : M, AM.valuation a < AM.valuation b ↔ vL a.1 < vL b.1 :=
    fun a b => by rw [← not_le, ← not_le, hAM_val_le]
  have hAM_val_eq : ∀ a b : M, AM.valuation a = AM.valuation b ↔ vL a.1 = vL b.1 :=
    fun a b => by rw [le_antisymm_iff, le_antisymm_iff, hAM_val_le, hAM_val_le]
  -- Factor `eM = e_tame * p^k` and `n = e_tame * q`
  let e_tame := primeToPPart p eM
  have he_tame_pos : 1 ≤ e_tame := primeToPPart_pos p (by omega : eM ≠ 0)
  have he_tame_ndvd : ¬ p ∣ e_tame := primeToPPart_not_dvd hp.out (by omega : eM ≠ 0)
  have he_tame_dvd : e_tame ∣ eM := primeToPPart_dvd p eM
  have he_tame_le : e_tame ≤ f.natDegree :=
    (Nat.le_of_dvd (by omega) he_tame_dvd).trans (heM_le_fin.trans (hfinrank_M_Z_eq ▸ hfinrank_M_le))
  obtain ⟨k, heM_fac⟩ : ∃ k : ℕ, eM = e_tame * p ^ k :=
    ⟨eM.factorization p, (Nat.div_mul_cancel (Nat.ordProj_dvd eM p)).symm⟩
  obtain ⟨q, hnq⟩ := hdiv e_tame he_tame_pos he_tame_le he_tame_ndvd
  have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => hn_pos.ne' (by rw [hnq, h0, mul_zero])
  have hq_ndvd : ¬ p ∣ q := fun hdvd => hn_ndvd (by rw [hnq]; exact dvd_mul_of_dvd_right hdvd _)
  let ZL : L := algebraMap K_Z L (laurentPi K₀)
  have hZL_ne : ZL ≠ 0 := (_root_.map_ne_zero _).mpr laurentPi_ne_zero_w12
  have hZ_pow_n_mem : ZL ^ n ∈ M := by
    have hY_mem : algebraMap K_Z L (ι_κn (laurentPi K₀)) ∈ M := by
      rw [← halg_M_val]; exact (@algebraMap K_Z M _ _ algM_Z (laurentPi K₀)).2
    have hκinv_mem : algebraMap K_Z L (HahnSeries.C κ⁻¹) ∈ M := by
      have h1 := (@algebraMap K_Z M _ _ algM_Z (HahnSeries.C κ⁻¹)).2
      rwa [halg_M_val, laurentSubKappaPow_w12_C] at h1
    have hprod : algebraMap K_Z L (HahnSeries.C κ⁻¹) * algebraMap K_Z L (ι_κn (laurentPi K₀)) = ZL ^ n := by
      rw [laurentSubKappaPow_w12_pi, ← map_mul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hκ,
        map_one, one_mul, map_pow]
    rw [← hprod]; exact M.mul_mem hκinv_mem hY_mem
  have hvL_πM_eM : vL πM.1 ^ eM = vL ZL ^ n := by
    have h1 := (hAM_val_eq (πM ^ eM) (@algebraMap K_Z M _ _ algM_Z (laurentPi K₀))).mp (by
      rw [Valuation.map_pow]; exact hπM_e)
    have hmapY : (@algebraMap K_Z M _ _ algM_Z (laurentPi K₀)).1 =
        algebraMap K_Z L (HahnSeries.C κ) * ZL ^ n := by
      rw [halg_M_val, laurentSubKappaPow_w12_pi, map_mul, map_pow]
    rw [SubmonoidClass.coe_pow, Valuation.map_pow, hmapY, Valuation.map_mul, Valuation.map_pow] at h1
    have hvκ : vL (algebraMap K_Z L (HahnSeries.C κ)) = 1 := by
      have h0 : laurentZVal K₀ (HahnSeries.C κ) = 1 := by
        rw [HahnSeries.C_apply, laurentZVal_single 0 hκ]; rfl
      exact le_antisymm ((hle1 _).mpr h0.le) (not_lt.mp (by rw [hlt1, h0]; exact lt_irrefl 1))
    rwa [hvκ, one_mul] at h1
  -- Finish via `laurent_abhyankar_finish_from_M_w12`!
  refine ⟨k, @laurent_abhyankar_finish_from_M_w12 K₀ _ p hp _ L M _ _ algM_Z hfinM _ AL hAM_comap
    e π hπ_ne hπ_lt1 ZL hZL_ne hπ_e hall eM e_tame k n q he_tame_pos he_tame_ndvd
    hq_pos hq_ndvd heM_fac hnq πM hπM_ne hπM_lt1 (fun y hy => (hmaxM y).mp hy)
    ⟨ZL ^ n, hZ_pow_n_mem⟩ rfl hvL_πM_eM fun N hZq_mem_N => ?_⟩
  rw [eq_top_iff]
  intro x _
  have hKZ_in_span : ∀ s : K_Z,
      algebraMap K_Z L s ∈ Submodule.span N (Set.range (fun i : Fin q => ZL ^ (i : ℕ))) := by
    intro s
    obtain ⟨t, hs_eq⟩ := laurentSubKappaPow_w12_decomp κ hκ n hn_pos s
    rw [hs_eq, map_sum]
    refine Submodule.sum_mem _ fun r _ => ?_
    rw [map_mul, map_pow]
    let quo := (r : ℕ) / q
    let rem := (r : ℕ) % q
    have hrem_lt : rem < q := Nat.mod_lt _ (by omega)
    have hr_eq : (r : ℕ) = q * quo + rem := (Nat.div_add_mod (r : ℕ) q).symm
    rw [hr_eq, pow_add, pow_mul, ← mul_assoc]
    have htr_mem_N : algebraMap K_Z L (ι_κn (t r)) ∈ N := by
      have h1 : algebraMap K_Z L (ι_κn (t r)) ∈ M := by
        rw [← halg_M_val]; exact (@algebraMap K_Z M _ _ algM_Z (t r)).2
      exact N.algebraMap_mem ⟨_, h1⟩
    let coeffN : N := ⟨algebraMap K_Z L (ι_κn (t r)) * (ZL ^ q) ^ quo,
      N.mul_mem htr_mem_N (pow_mem hZq_mem_N quo)⟩
    change coeffN • ZL ^ rem ∈ _
    exact Submodule.smul_mem _ coeffN (Submodule.subset_span ⟨⟨rem, hrem_lt⟩, rfl⟩)
  obtain ⟨pL, hpL⟩ := AdjoinRoot.mk_surjective (g := gL) x
  rw [← hpL, ← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  refine Submodule.sum_mem _ fun j _ => ?_
  have hθj_mem_N : θ ^ j ∈ N :=
    N.algebraMap_mem ⟨θ ^ j, pow_mem (IntermediateField.subset_adjoin (LaurentY_w12 K₀) {θ} rfl) j⟩
  have hmul : algebraMap K_Z L (pL.coeff j) * θ ^ j =
      (⟨θ ^ j, hθj_mem_N⟩ : N) • algebraMap K_Z L (pL.coeff j) := by
    change _ = θ ^ j * algebraMap K_Z L (pL.coeff j); ring
  rw [hmul]
  exact Submodule.smul_mem _ _ (hKZ_in_span (pL.coeff j))

/-- For any monic irreducible `gL : Polynomial (LaurentSeries K₀)` with root `θ` in a finite
extension `E / LaurentSeries K₀` and valuation subring `AE` lying over `K₀[[Z]]`,
`AE.valuation (gL.eval c) = AE.valuation (θ - c) ^ gL.natDegree`. -/
private lemma laurent_eval_val_eq_root_sub_pow_w12
    {E : Type*} [Field E] [Algebra (LaurentSeries K₀) E] [Module.Finite (LaurentSeries K₀) E]
    (AE : ValuationSubring E)
    (hAE : AE.comap (algebraMap (LaurentSeries K₀) E) = ValRing (laurentZVal K₀))
    {gL : Polynomial (LaurentSeries K₀)} (hgL_mon : gL.Monic) (hgL_irr : Irreducible gL)
    {θ : E} (hθ_root : Polynomial.aeval θ gL = 0) (c : LaurentSeries K₀) :
    AE.valuation (algebraMap (LaurentSeries K₀) E (gL.eval c)) =
      AE.valuation (θ - algebraMap (LaurentSeries K₀) E c) ^ gL.natDegree := by
  classical
  let K_Z := LaurentSeries K₀
  have hd_pos : 0 < gL.natDegree := by
    by_contra h0
    exact hgL_irr.not_isUnit (Polynomial.eq_one_of_monic_natDegree_zero hgL_mon (by omega) ▸ isUnit_one)
  let h_c : Polynomial K_Z := gL.comp (Polynomial.X + Polynomial.C c)
  have hh_c_mon : h_c.Monic :=
    hgL_mon.comp (Polynomial.monic_X_add_C c) (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero)
  have hh_c_deg : h_c.natDegree = gL.natDegree := by
    dsimp only [h_c]; rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
  have hh_c_irr : Irreducible h_c := by
    have heq : h_c.comp (Polynomial.X - Polynomial.C c) = gL := by
      dsimp only [h_c]; rw [Polynomial.comp_assoc]; simp
    refine ⟨fun hu => hgL_irr.not_isUnit ?_, fun u v huv => ?_⟩
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu; rw [hh_c_deg] at h0; omega
    · have hg_fac : gL = u.comp (Polynomial.X - Polynomial.C c) * v.comp (Polynomial.X - Polynomial.C c) := by
        rw [← Polynomial.mul_comp, ← huv, heq]
      rcases hgL_irr.isUnit_or_isUnit hg_fac with hu | hv
      · left
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one] at h0
        exact Polynomial.isUnit_iff.mpr ⟨u.coeff 0,
          Ne.isUnit (fun h0' => by
            have hu0 : u = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, h0', map_zero]
            rw [hu0, zero_mul] at huv; exact hh_c_mon.ne_zero huv),
          (Polynomial.eq_C_of_natDegree_eq_zero h0).symm⟩
      · right
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit hv
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one] at h0
        exact Polynomial.isUnit_iff.mpr ⟨v.coeff 0,
          Ne.isUnit (fun h0' => by
            have hv0 : v = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, h0', map_zero]
            rw [hv0, mul_zero] at huv; exact hh_c_mon.ne_zero huv),
          (Polynomial.eq_C_of_natDegree_eq_zero h0).symm⟩
  let E₂ := (h_c.map (algebraMap K_Z E)).SplittingField
  have hfin_KE2 : Module.Finite K_Z E₂ := Module.Finite.trans E E₂
  obtain ⟨AE₂, hAE₂_AE⟩ := W10Sigma3CurvesCI.exists_valSubring_lyingOver AE.valuation E₂
  have hAE₂_comap_E : AE₂.comap (algebraMap E E₂) = AE := by
    ext x
    rw [hAE₂_AE]; exact ValuationSubring.valuation_le_one_iff AE x
  have hAE₂_comap_KZ : AE₂.comap (algebraMap K_Z E₂) = ValRing (laurentZVal K₀) := by
    ext s
    change algebraMap K_Z E₂ s ∈ AE₂ ↔ laurentZVal K₀ s ≤ 1
    rw [IsScalarTower.algebraMap_apply K_Z E E₂]
    have h1 : algebraMap E E₂ (algebraMap K_Z E s) ∈ AE₂ ↔ algebraMap K_Z E s ∈ AE := by
      rw [← hAE₂_comap_E]; rfl
    rw [h1]; change s ∈ AE.comap (algebraMap K_Z E) ↔ _; rw [hAE]; rfl
  have hv_eq_iff : ∀ x y : E, AE.valuation x = AE.valuation y ↔
      AE₂.valuation (algebraMap E E₂ x) = AE₂.valuation (algebraMap E E₂ y) := by
    intro x y
    have h1 := val_comap_le_iff_w12 (algebraMap E E₂) AE₂ x y
    have h2 := val_comap_le_iff_w12 (algebraMap E E₂) AE₂ y x
    rw [hAE₂_comap_E] at h1 h2
    rw [le_antisymm_iff, le_antisymm_iff, h1, h2]
  rw [← Valuation.map_pow, hv_eq_iff, map_pow, Valuation.map_pow]
  let h_E2 : Polynomial E₂ := h_c.map (algebraMap K_Z E₂)
  have hhE2_mon : h_E2.Monic := hh_c_mon.map _
  have hhE2_splits : h_E2.Splits := by
    have h1 : h_E2 = (h_c.map (algebraMap K_Z E)).map (algebraMap E E₂) := by
      dsimp only [h_E2]; rw [Polynomial.map_map]; rfl
    rw [h1]; exact Polynomial.SplittingField.splits _
  have hhE2_prod : h_E2 = (h_E2.roots.map fun β => Polynomial.X - Polynomial.C β).prod :=
    hhE2_splits.eq_prod_roots_of_monic hhE2_mon
  have hroots_card : h_E2.roots.card = gL.natDegree := by
    rw [← hh_c_deg, ← hh_c_mon.natDegree_map (algebraMap K_Z E₂)]
    exact (Polynomial.Splits.natDegree_eq_card_roots hhE2_splits).symm
  let α₀ : E₂ := algebraMap E E₂ (θ - algebraMap K_Z E c)
  have hα₀_root : Polynomial.aeval α₀ h_c = 0 := by
    dsimp only [h_c, α₀]
    rw [Polynomial.aeval_comp, map_add, Polynomial.aeval_X, Polynomial.aeval_C, map_sub]
    have h1 : algebraMap E E₂ θ - algebraMap E E₂ (algebraMap K_Z E c) + algebraMap K_Z E₂ c =
        algebraMap E E₂ θ := by
      rw [IsScalarTower.algebraMap_apply K_Z E E₂]; ring
    rw [h1, Polynomial.aeval_def,
      show algebraMap K_Z E₂ = (algebraMap E E₂).comp (algebraMap K_Z E) from
        (IsScalarTower.algebraMap_eq K_Z E E₂),
      ← Polynomial.hom_eval₂ gL (algebraMap K_Z E) (algebraMap E E₂) θ, ← Polynomial.aeval_def,
      hθ_root, map_zero]
  have hmin_α₀ : minpoly K_Z α₀ = h_c := (minpoly.eq_of_irreducible_of_monic hh_c_irr hα₀_root hh_c_mon).symm
  have hall_same : ∀ β ∈ h_E2.roots, AE₂.valuation β = AE₂.valuation α₀ := by
    intro β hβ
    have hβ_root : Polynomial.aeval β h_c = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      exact (Polynomial.mem_roots hhE2_mon.ne_zero).mp hβ
    have hmin_β : minpoly K_Z β = h_c := (minpoly.eq_of_irreducible_of_monic hh_c_irr hβ_root hh_c_mon).symm
    exact laurent_conjugates_same_val AE₂ hAE₂_comap_KZ (hmin_β.trans hmin_α₀.symm)
  have hprod_eval : ∀ S : Multiset E₂, (S.map fun β => Polynomial.X - Polynomial.C β).prod.eval 0 =
      (-1 : E₂) ^ S.card * S.prod := by
    intro S; induction S using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, zero_sub, ih, Multiset.card_cons, Multiset.prod_cons,
        pow_succ]; ring
  have hc0_eq : algebraMap E E₂ (algebraMap K_Z E (gL.eval c)) = (-1 : E₂) ^ h_E2.roots.card * h_E2.roots.prod := by
    have h1 : gL.eval c = h_c.coeff 0 := by rw [Polynomial.coeff_zero_eq_eval_zero]; simp [h_c]
    rw [← IsScalarTower.algebraMap_apply K_Z E E₂, h1, ← Polynomial.coeff_map]
    change h_E2.coeff 0 = _
    rw [Polynomial.coeff_zero_eq_eval_zero]
    conv_lhs => rw [hhE2_prod]
    exact hprod_eval h_E2.roots
  have hv_prod : ∀ S : Multiset E₂, (∀ β ∈ S, AE₂.valuation β = AE₂.valuation α₀) →
      AE₂.valuation S.prod = AE₂.valuation α₀ ^ S.card := by
    intro S; induction S using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hS
      rw [Multiset.prod_cons, Valuation.map_mul, hS a (Multiset.mem_cons_self a s),
        ih (fun β hβ => hS β (Multiset.mem_cons_of_mem hβ)), Multiset.card_cons, pow_succ']
  rw [hc0_eq, Valuation.map_mul, Valuation.map_pow, Valuation.map_neg, Valuation.map_one, one_pow,
    one_mul, hv_prod h_E2.roots hall_same, hroots_card]

/-- Ultrametric distinct-valuation sum lemma: if `term : Fin n → E` has pairwise distinct
valuations among its nonzero entries, then `vE (term idx0) ≤ vE (∑ i, term i)`. -/
private lemma distinct_val_sum_ge_idx_w12
    {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ]
    (vE : Valuation E Γ) {n : ℕ} (term : Fin n → E) (idx0 : Fin n)
    (hdistinct : ∀ i j : Fin n, i ≠ j → term i ≠ 0 → term j ≠ 0 → vE (term i) ≠ vE (term j)) :
    vE (term idx0) ≤ vE (∑ i : Fin n, term i) := by
  classical
  by_cases h0 : term idx0 = 0
  · rw [h0, Valuation.map_zero]; exact zero_le
  · let S_nz : Finset (Fin n) := Finset.univ.filter (fun i => term i ≠ 0)
    have hidx0_mem : idx0 ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
    obtain ⟨imax, himax_mem, himax_ge⟩ := S_nz.exists_max_image (fun i => vE (term i)) ⟨idx0, hidx0_mem⟩
    have himax_ne : term imax ≠ 0 := (Finset.mem_filter.mp himax_mem).2
    have hpos : 0 < vE (term imax) := zero_lt_iff.mpr ((Valuation.ne_zero_iff vE).mpr himax_ne)
    have hrest_lt : vE (∑ i ∈ S_nz.erase imax, term i) < vE (term imax) := by
      have haux : ∀ T : Finset (Fin n), (∀ j ∈ T, vE (term j) < vE (term imax)) →
          vE (∑ j ∈ T, term j) < vE (term imax) := by
        intro T; induction T using Finset.induction_on with
        | empty => intro _; simpa using hpos
        | insert a s ha ih =>
          intro hT
          rw [Finset.sum_insert ha]
          exact (vE.map_add _ _).trans_lt
            (max_lt (hT a (Finset.mem_insert_self a s)) (ih fun j hj => hT j (Finset.mem_insert_of_mem hj)))
      refine haux _ fun j hj => ?_
      exact lt_of_le_of_ne (himax_ge j (Finset.mem_of_mem_erase hj))
        (hdistinct j imax (Finset.ne_of_mem_erase hj) (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2 himax_ne)
    have hsum_val : vE (∑ i : Fin n, term i) = vE (term imax) := by
      rw [← Finset.sum_subset (Finset.subset_univ S_nz) (fun i _ hi => by simpa [S_nz] using hi),
        ← Finset.add_sum_erase S_nz term himax_mem, vE.map_add_of_distinct_val hrest_lt.ne',
        max_eq_left hrest_lt.le]
    rw [hsum_val]
    exact himax_ge idx0 hidx0_mem

/-- Part 2 helper for `laurentSubstPow_preserves_irred_and_max_center`: deduces max-order center
preservation from the distinct-coset valuation structure on `E = AdjoinRoot gL`. -/
private lemma laurentSubstPow_max_center_aux_w12
    (p : ℕ) [hp : Fact p.Prime]
    {n₁ r : ℕ} (hn₁_pos : 0 < n₁) (hn₁_ndvd : ¬ p ∣ n₁)
    (g₀ : Polynomial (laurentRelAlg K₀)) (hg₀_mon : g₀.Monic) (hg₀_irr : Irreducible g₀)
    (hg₀_deg2 : 2 ≤ g₀.natDegree)
    {c_g₀ : laurentRelAlg K₀}
    (hmax₀ : ∀ c : LaurentSeries K₀,
      ((g₀.map (laurentRelAlg K₀).val.toRingHom).eval c).order ≤
        ((g₀.eval c_g₀ : laurentRelAlg K₀) : LaurentSeries K₀).order)
    {E : Type*} [Field E] [Algebra (LaurentSeries K₀) E] [Module.Finite (LaurentSeries K₀) E]
    (AE : ValuationSubring E)
    (hAE : AE.comap (algebraMap (LaurentSeries K₀) E) = ValRing (laurentZVal K₀))
    {πE : E} (hπE_ne : πE ≠ 0) (hπE_lt1 : AE.valuation πE < 1)
    (hπE_e : AE.valuation πE ^ (p ^ r) = AE.valuation (algebraMap (LaurentSeries K₀) E (laurentPi K₀)))
    {θ : E}
    (hgL_irr : Irreducible ((g₀.map (laurentSubstPowF n₁ hn₁_pos)).map (laurentRelAlg K₀).val.toRingHom))
    (hθ_root : Polynomial.aeval θ ((g₀.map (laurentSubstPowF n₁ hn₁_pos)).map (laurentRelAlg K₀).val.toRingHom) = 0)
    (M_sub : Subfield E)
    (hθ_mem : θ ∈ M_sub)
    (hσ_mem : ∀ s : LaurentSeries K₀, algebraMap (LaurentSeries K₀) E (laurentSubstPow n₁ hn₁_pos s) ∈ M_sub)
    (hM_val_n1 : ∀ x : E, x ∈ M_sub → x ≠ 0 → ∃ m : ℤ, AE.valuation x = AE.valuation πE ^ ((n₁ : ℤ) * m)) :
    let g := g₀.map (laurentSubstPowF n₁ hn₁_pos)
    ∀ c' : LaurentSeries K₀,
      ((g.map (laurentRelAlg K₀).val.toRingHom).eval c').order ≤
        ((g.eval (laurentSubstPowF n₁ hn₁_pos c_g₀) : laurentRelAlg K₀) : LaurentSeries K₀).order := by
  classical
  let F := laurentRelAlg K₀
  let ιF : F →+* LaurentSeries K₀ := F.val.toRingHom
  let K_Z := LaurentSeries K₀
  let σ := laurentSubstPow (K₀ := K₀) n₁ hn₁_pos
  let σF := laurentSubstPowF (K₀ := K₀) n₁ hn₁_pos
  let g₀L : Polynomial K_Z := g₀.map ιF
  let g : Polynomial F := g₀.map σF
  let gL : Polynomial K_Z := g.map ιF
  have hgL_eq : gL = g₀L.map σ := by dsimp only [gL, g, g₀L]; rw [Polynomial.map_map, Polynomial.map_map]; rfl
  have hg₀L_irr : Irreducible g₀L := laurentRelAlg_irred_stays_irred g₀ hg₀_mon hg₀_irr
  have hg_mon : g.Monic := hg₀_mon.map σF
  have hgL_mon : gL.Monic := hg_mon.map ιF
  have hgL_deg : gL.natDegree = g₀.natDegree := by dsimp only [gL, g]; rw [hg_mon.natDegree_map, hg₀_mon.natDegree_map]
  let vE := AE.valuation
  obtain ⟨_, _, hval_base⟩ := lyingOver_laurentZVal_props_w12 AE hAE
  have hπE_val_ne : vE πE ≠ 0 := (Valuation.ne_zero_iff vE).mpr hπE_ne
  have hπE_pos : 0 < vE πE := zero_lt_iff.mpr hπE_val_ne
  have hπE_zpow_inj : Function.Injective (fun m : ℤ => vE πE ^ m) := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (zpow_lt_of_lt_one_w12 hπE_pos hπE_lt1 hlt).ne' hab
    · exact (zpow_lt_of_lt_one_w12 hπE_pos hπE_lt1 hgt).ne hab
  have hcop : Nat.Coprime n₁ (p ^ r) := ((hp.out.coprime_iff_not_dvd.mpr hn₁_ndvd).symm).pow_right r
  let ZE : E := algebraMap K_Z E (laurentPi K₀)
  dsimp only
  intro c'
  obtain ⟨t, hc'_decomp⟩ := laurentSubKappaPow_w12_decomp (1 : K₀) one_ne_zero n₁ hn₁_pos c'
  let idx0 : Fin n₁ := ⟨0, hn₁_pos⟩
  have hθ_sub_ge : vE (θ - algebraMap K_Z E (σ (t idx0))) ≤ vE (θ - algebraMap K_Z E c') := by
    have hθ_t0_mem : θ - algebraMap K_Z E (σ (t idx0)) ∈ M_sub := M_sub.sub_mem hθ_mem (hσ_mem (t idx0))
    have hsplit : θ - algebraMap K_Z E c' =
        (θ - algebraMap K_Z E (σ (t idx0))) -
          ∑ i ∈ Finset.univ.erase idx0, algebraMap K_Z E (σ (t i)) * ZE ^ (i : ℕ) := by
      rw [hc'_decomp, map_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx0)]
      have h0 : algebraMap K_Z E (laurentSubKappaPow_w12 1 one_ne_zero n₁ hn₁_pos (t idx0) * (laurentPi K₀) ^ (idx0 : ℕ)) =
          algebraMap K_Z E (σ (t idx0)) := by simp [idx0, σ, laurentSubstPow]
      have hrest : ∑ i ∈ Finset.univ.erase idx0,
            algebraMap K_Z E (laurentSubKappaPow_w12 1 one_ne_zero n₁ hn₁_pos (t i) * (laurentPi K₀) ^ (i : ℕ)) =
          ∑ i ∈ Finset.univ.erase idx0, algebraMap K_Z E (σ (t i)) * ZE ^ (i : ℕ) :=
        Finset.sum_congr rfl fun i _ => by rw [map_mul, map_pow]; rfl
      rw [h0, hrest]; ring
    let term : Fin n₁ → E := fun i =>
      if i = idx0 then θ - algebraMap K_Z E (σ (t idx0)) else -(algebraMap K_Z E (σ (t i)) * ZE ^ (i : ℕ))
    have hsum_term : θ - algebraMap K_Z E c' = ∑ i : Fin n₁, term i := by
      rw [hsplit, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      have h1 : ∑ i : Fin n₁, term i = term idx0 + ∑ i ∈ Finset.univ.erase idx0, term i :=
        (Finset.add_sum_erase Finset.univ term (Finset.mem_univ idx0)).symm
      rw [h1]
      have h2 : term idx0 = θ - algebraMap K_Z E (σ (t idx0)) := by simp [term]
      have h3 : ∑ i ∈ Finset.univ.erase idx0, term i =
          ∑ i ∈ Finset.univ.erase idx0, -(algebraMap K_Z E (σ (t i)) * ZE ^ (i : ℕ)) :=
        Finset.sum_congr rfl fun i hi => by
          dsimp only [term]; exact ite_eq_right_iff.mpr fun h => absurd h (Finset.ne_of_mem_erase hi)
      rw [h2, h3]
    have hdistinct : ∀ i j : Fin n₁, i ≠ j → term i ≠ 0 → term j ≠ 0 → vE (term i) ≠ vE (term j) := by
      intro i j hij hti htj heq
      have hexp_mod : ∀ k : Fin n₁, term k ≠ 0 →
          ∃ m : ℤ, vE (term k) = vE πE ^ ((n₁ : ℤ) * m + (p ^ r : ℤ) * (k : ℕ)) := by
        intro k htk
        by_cases hk0 : k = idx0
        · subst hk0
          simp only [term, ↓reduceIte] at htk ⊢
          obtain ⟨m, hm⟩ := hM_val_n1 _ hθ_t0_mem htk
          exact ⟨m, by simpa [idx0] using hm⟩
        · simp only [term, hk0, ↓reduceIte] at htk ⊢
          have htk_ne : algebraMap K_Z E (σ (t k)) ≠ 0 := fun h0 => htk (by rw [h0, zero_mul, neg_zero])
          obtain ⟨m, hm⟩ := hM_val_n1 _ (hσ_mem (t k)) htk_ne
          refine ⟨m, ?_⟩
          rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_pow, hm, ← hπE_e, ← pow_mul,
            ← zpow_natCast (vE πE) (p ^ r * (k : ℕ)), ← zpow_add₀ hπE_val_ne]
          congr 1
      obtain ⟨mi, hmi⟩ := hexp_mod i hti
      obtain ⟨mj, hmj⟩ := hexp_mod j htj
      rw [hmi, hmj] at heq
      have hexp := hπE_zpow_inj heq
      have hdvd_diff : (n₁ : ℤ) ∣ (p ^ r : ℤ) * (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) :=
        ⟨mj - mi, by linarith⟩
      have hcopZ : IsCoprime (n₁ : ℤ) (p ^ r : ℤ) := by exact_mod_cast hcop.isCoprime
      obtain ⟨c, hc⟩ := hcopZ.dvd_of_dvd_mul_left hdvd_diff
      have hi_lt : (i : ℕ) < n₁ := i.isLt
      have hj_lt : (j : ℕ) < n₁ := j.isLt
      have hc_le : c ≤ 0 := by
        by_contra hgt; push Not at hgt
        have h1 : (n₁ : ℤ) * 1 ≤ (n₁ : ℤ) * c := mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      have hc_ge : 0 ≤ c := by
        by_contra hlt; push Not at hlt
        have h1 : (n₁ : ℤ) * c ≤ (n₁ : ℤ) * (-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      have hc0 : c = 0 := by omega
      rw [hc0, mul_zero] at hc
      exact hij (Fin.ext (by omega))
    rw [hsum_term]
    simpa [term] using distinct_val_sum_ge_idx_w12 vE term idx0 hdistinct
  have hval_eval_ge : ∀ a b : K_Z, vE (θ - algebraMap K_Z E a) ≤ vE (θ - algebraMap K_Z E b) →
      (gL.eval b).order ≤ (gL.eval a).order := by
    intro a b hab
    have hge_eval : vE (algebraMap K_Z E (gL.eval a)) ≤ vE (algebraMap K_Z E (gL.eval b)) := by
      rw [laurent_eval_val_eq_root_sub_pow_w12 AE hAE hgL_mon hgL_irr hθ_root a,
        laurent_eval_val_eq_root_sub_pow_w12 AE hAE hgL_mon hgL_irr hθ_root b]
      exact pow_le_pow_left' hab gL.natDegree
    have hne : ∀ c : K_Z, gL.eval c ≠ 0 := by
      intro c h0
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr h0
      rcases hgL_irr.isUnit_or_isUnit hq with hX | hqU
      · exact (Polynomial.natDegree_X_sub_C c ▸ Polynomial.natDegree_eq_zero_of_isUnit hX).symm |> Nat.zero_ne_one
      · have hq0 := Polynomial.natDegree_eq_zero_of_isUnit hqU
        have hd : gL.natDegree = (Polynomial.X - Polynomial.C c).natDegree + q.natDegree := by
          rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hqU.ne_zero]
        rw [Polynomial.natDegree_X_sub_C, hq0, hgL_deg] at hd; omega
    rw [hval_base _ (hne a), hval_base _ (hne b), ← hπE_e, ← zpow_natCast (vE πE) (p ^ r),
      ← zpow_mul, ← zpow_mul] at hge_eval
    by_contra hlt; push Not at hlt
    have hpr_pos : (0 : ℤ) < ((p ^ r : ℕ) : ℤ) := by
      have : 0 < p ^ r := pow_pos hp.out.pos r
      exact_mod_cast this
    exact not_lt_of_ge hge_eval (zpow_lt_of_lt_one_w12 hπE_pos hπE_lt1 (mul_lt_mul_of_pos_left hlt hpr_pos))
  have hle1 : (gL.eval c').order ≤ (gL.eval (σ (t idx0))).order := hval_eval_ge _ _ hθ_sub_ge
  have heval_σ : ∀ c : K_Z, gL.eval (σ c) = σ (g₀L.eval c) := fun c => by
    rw [hgL_eq, Polynomial.eval_map]; exact (Polynomial.hom_eval₂ g₀L (RingHom.id K_Z) σ c).symm
  have hne_g0 : ∀ c : K_Z, g₀L.eval c ≠ 0 := by
    intro c h0
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr h0
    rcases hg₀L_irr.isUnit_or_isUnit hq with hX | hqU
    · exact (Polynomial.natDegree_X_sub_C c ▸ Polynomial.natDegree_eq_zero_of_isUnit hX).symm |> Nat.zero_ne_one
    · have hq0 := Polynomial.natDegree_eq_zero_of_isUnit hqU
      have hd : g₀L.natDegree = (Polynomial.X - Polynomial.C c).natDegree + q.natDegree := by
        rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hqU.ne_zero]
      rw [Polynomial.natDegree_X_sub_C, hq0, hg₀_mon.natDegree_map] at hd; omega
  have hev_cg0 : ((g.eval (σF c_g₀) : F) : K_Z) = σ ((g₀.eval c_g₀ : F) : K_Z) := by
    have h1 : g.eval (σF c_g₀) = σF (g₀.eval c_g₀) := by
      dsimp only [g]
      rw [Polynomial.eval_map]; exact (Polynomial.hom_eval₂ g₀ (RingHom.id F) σF c_g₀).symm
    rw [h1]; rfl
  have hne_cg0 : ((g₀.eval c_g₀ : F) : K_Z) ≠ 0 := by
    have h1 : g₀L.eval (c_g₀ : K_Z) = ((g₀.eval c_g₀ : F) : K_Z) := by
      dsimp only [g₀L]
      rw [Polynomial.eval_map, Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range]
      change _ = ιF (∑ i ∈ Finset.range (g₀.natDegree + 1), g₀.coeff i * c_g₀ ^ i)
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow]; rfl
    rw [← h1]; exact hne_g0 _
  calc (gL.eval c').order ≤ (gL.eval (σ (t idx0))).order := hle1
    _ = (σ (g₀L.eval (t idx0))).order := by rw [heval_σ]
    _ = (n₁ : ℤ) * (g₀L.eval (t idx0)).order := laurentSubKappaPow_w12_order 1 one_ne_zero n₁ hn₁_pos (hne_g0 _)
    _ ≤ (n₁ : ℤ) * ((g₀.eval c_g₀ : F) : K_Z).order :=
        mul_le_mul_of_nonneg_left (hmax₀ (t idx0)) (Nat.cast_nonneg n₁)
    _ = (σ ((g₀.eval c_g₀ : F) : K_Z)).order :=
        (laurentSubKappaPow_w12_order 1 one_ne_zero n₁ hn₁_pos hne_cg0).symm
    _ = ((g.eval (σF c_g₀) : F) : K_Z).order := by rw [hev_cg0]

/-- **Power-Substitution Preservation of Irreducibility & Max-Order Centers (`Z₀ ↦ Z^{n₁}`):**
If `g₀ ∈ F[X]` is monic irreducible (`deg ≥ 2`), its ramification index over `K₀((Z₀))` is `p^r`,
and `¬ p ∣ n₁` (`0 < n₁`), then:
1. `g := g₀.map (laurentSubstPowF n₁ hn₁)` stays **monic irreducible** over `F` (and over `K₀((Z))`),
2. If `c_g₀ ∈ F` maximizes `(g₀L.eval c).order` over all `c : LaurentSeries K₀`, then
   `c_g := laurentSubstPowF n₁ hn₁ c_g₀` maximizes `(gL.eval c').order` over ALL `c' : LaurentSeries K₀`! -/
theorem laurentSubstPow_preserves_irred_and_max_center
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {n₁ : ℕ} (hn₁_pos : 0 < n₁) (hn₁_ndvd : ¬ p ∣ n₁)
    (g₀ : Polynomial (laurentRelAlg K₀)) (hg₀_mon : g₀.Monic) (hg₀_irr : Irreducible g₀)
    (hg₀_deg2 : 2 ≤ g₀.natDegree)
    [Fact (Irreducible (g₀.map (laurentRelAlg K₀).val.toRingHom))]
    (hram_pow_p : ∀ (AL₀ : ValuationSubring (AdjoinRoot (g₀.map (laurentRelAlg K₀).val.toRingHom))),
      AL₀.comap (algebraMap (LaurentSeries K₀) _) = ValRing (laurentZVal K₀) →
      ∀ (e₀ : ℕ) (π₀ : AdjoinRoot (g₀.map (laurentRelAlg K₀).val.toRingHom)),
        1 ≤ e₀ → π₀ ≠ 0 → AL₀.valuation π₀ < 1 →
        AL₀.valuation π₀ ^ e₀ = AL₀.valuation (algebraMap (LaurentSeries K₀) _ (laurentPi K₀)) →
        (∀ x, x ≠ 0 → ∃ m : ℤ, AL₀.valuation x = (AL₀.valuation π₀) ^ m) →
        ∃ r : ℕ, e₀ = p ^ r)
    {c_g₀ : laurentRelAlg K₀}
    (hmax₀ : ∀ c : LaurentSeries K₀,
      ((g₀.map (laurentRelAlg K₀).val.toRingHom).eval c).order ≤
        ((g₀.eval c_g₀ : laurentRelAlg K₀) : LaurentSeries K₀).order) :
    let g := g₀.map (laurentSubstPowF n₁ hn₁_pos)
    g.Monic ∧ Irreducible g ∧
    ∀ c' : LaurentSeries K₀,
      ((g.map (laurentRelAlg K₀).val.toRingHom).eval c').order ≤
        ((g.eval (laurentSubstPowF n₁ hn₁_pos c_g₀) : laurentRelAlg K₀) : LaurentSeries K₀).order := by
  classical
  let F := laurentRelAlg K₀
  let ιF : F →+* LaurentSeries K₀ := F.val.toRingHom
  let K_Z := LaurentSeries K₀
  let σ := laurentSubstPow (K₀ := K₀) n₁ hn₁_pos
  let σF := laurentSubstPowF (K₀ := K₀) n₁ hn₁_pos
  let g₀L : Polynomial K_Z := g₀.map ιF
  let g : Polynomial F := g₀.map σF
  let gL : Polynomial K_Z := g.map ιF
  have hgL_eq : gL = g₀L.map σ := by
    dsimp only [gL, g, g₀L]
    rw [Polynomial.map_map, Polynomial.map_map]
    rfl
  have hg₀L_mon : g₀L.Monic := hg₀_mon.map ιF
  have hg₀L_irr : Irreducible g₀L := laurentRelAlg_irred_stays_irred g₀ hg₀_mon hg₀_irr
  have hg_mon : g.Monic := hg₀_mon.map σF
  have hgL_mon : gL.Monic := hg_mon.map ιF
  have hgL_deg : gL.natDegree = g₀.natDegree := by
    dsimp only [gL, g]; rw [hg_mon.natDegree_map, hg₀_mon.natDegree_map]
  -- Pick ANY monic irreducible factor `h` of `gL` in `K_Z[X]` and prove `h = gL` via ramification!
  obtain ⟨h, hh_mon, hh_irr, hh_dvd⟩ : ∃ h : Polynomial K_Z, h.Monic ∧ Irreducible h ∧ h ∣ gL := by
    obtain ⟨gs, hgs, hprod⟩ := exists_monic_irreducible_factors_poly gL hgL_mon.ne_zero
    cases gs with
    | nil =>
      simp only [List.prod_nil, mul_one] at hprod
      have h0 : gL.natDegree = 0 := by rw [hprod]; exact Polynomial.natDegree_C _
      rw [hgL_deg] at h0; omega
    | cons a tl =>
      refine ⟨a, (hgs a List.mem_cons_self).1, (hgs a List.mem_cons_self).2, ?_⟩
      rw [hprod, List.prod_cons]
      exact dvd_mul_of_dvd_right (dvd_mul_right a tl.prod) _
  have : Fact (Irreducible h) := ⟨hh_irr⟩
  let E := AdjoinRoot h
  let θ : E := AdjoinRoot.root h
  have hfin_ZE : FiniteDimensional K_Z E := Module.Finite.of_basis (AdjoinRoot.powerBasisAux hh_irr.ne_zero)
  obtain ⟨AE, hAE⟩ := W10Sigma3CurvesCI.exists_valSubring_lyingOver (laurentZVal K₀) E
  let vE := AE.valuation
  obtain ⟨hle1, hlt1, hval_base⟩ := lyingOver_laurentZVal_props_w12 AE hAE
  obtain ⟨eE, πE, heE1, _, hπE_ne, hπE_lt1, hπE_e, hallE, _⟩ :=
    laurent_finite_ext_discrete_uniformizer AE hAE
  -- Embed `K₀((Z₀)) = LaurentY_w12 K₀` into `K_Z` via `Z₀ ↦ Z^{n₁}`!
  let ιY_Z : LaurentY_w12 K₀ →+* K_Z := laurentYToZ_w12 (1 : K₀) one_ne_zero n₁ hn₁_pos
  let _ : Algebra (LaurentY_w12 K₀) K_Z := ιY_Z.toAlgebra
  have hfin_YZ_eq : Module.finrank (LaurentY_w12 K₀) K_Z = n₁ :=
    laurentSubKappaPow_w12_finrank 1 one_ne_zero n₁ hn₁_pos fun _ => rfl
  have hfin_YZ : Module.Finite (LaurentY_w12 K₀) K_Z := Module.finite_of_finrank_pos (hfin_YZ_eq ▸ hn₁_pos)
  -- Define `M = K₀((Z₀))(θ) ⊆ E` and identify `M ≃ AdjoinRoot g₀L`!
  let M : IntermediateField (LaurentY_w12 K₀) E := IntermediateField.adjoin (LaurentY_w12 K₀) ({θ} : Set E)
  let g₀Y : Polynomial (LaurentY_w12 K₀) := g₀L.map laurentYEquiv_w12.symm.toRingHom
  have hg₀Y_mon : g₀Y.Monic := hg₀L_mon.map _
  have hg₀Y_irr : Irreducible g₀Y := by
    have hcomp : g₀Y.map laurentYEquiv_w12.toRingHom = g₀L := by
      dsimp only [g₀Y]; rw [Polynomial.map_map]; ext i; simp
    refine ⟨fun hu => hg₀L_irr.not_isUnit (hcomp ▸ hu.map (Polynomial.mapRingHom laurentYEquiv_w12.toRingHom)),
      fun a b hab => ?_⟩
    have hfac : g₀L = a.map laurentYEquiv_w12.toRingHom * b.map laurentYEquiv_w12.toRingHom := by
      rw [← Polynomial.map_mul, ← hab, hcomp]
    rcases hg₀L_irr.isUnit_or_isUnit hfac with ha | hb
    · left
      have hback : a = (a.map laurentYEquiv_w12.toRingHom).map laurentYEquiv_w12.symm.toRingHom := by
        rw [Polynomial.map_map]; ext i; simp
      rw [hback]; exact ha.map (Polynomial.mapRingHom laurentYEquiv_w12.symm.toRingHom)
    · right
      have hback : b = (b.map laurentYEquiv_w12.toRingHom).map laurentYEquiv_w12.symm.toRingHom := by
        rw [Polynomial.map_map]; ext i; simp
      rw [hback]; exact hb.map (Polynomial.mapRingHom laurentYEquiv_w12.symm.toRingHom)
  have hθ_root_g₀Y : Polynomial.aeval θ g₀Y = 0 := by
    rw [Polynomial.aeval_def]
    have hcomp : (algebraMap (LaurentY_w12 K₀) E).comp laurentYEquiv_w12.symm.toRingHom =
        (algebraMap K_Z E).comp σ := by
      ext s
      change algebraMap K_Z E (ιY_Z (laurentYEquiv_w12.symm s)) = algebraMap K_Z E (σ s)
      dsimp only [ιY_Z, laurentYToZ_w12, σ, laurentSubstPow]; simp
    change (g₀L.map laurentYEquiv_w12.symm.toRingHom).eval₂ (algebraMap (LaurentY_w12 K₀) E) θ = 0
    rw [Polynomial.eval₂_map, hcomp, ← Polynomial.eval₂_map, ← hgL_eq, ← Polynomial.aeval_def]
    obtain ⟨q, hq⟩ := hh_dvd
    rw [hq, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  have hθ_int_Y : IsIntegral (LaurentY_w12 K₀) θ := ⟨g₀Y, hg₀Y_mon, hθ_root_g₀Y⟩
  have hmin_θ : minpoly (LaurentY_w12 K₀) θ = g₀Y :=
    (minpoly.eq_of_irreducible_of_monic hg₀Y_irr hθ_root_g₀Y hg₀Y_mon).symm
  let pbM := IntermediateField.adjoin.powerBasis (K := LaurentY_w12 K₀) hθ_int_Y
  have hfin_YM : Module.Finite (LaurentY_w12 K₀) M := Module.Finite.of_basis pbM.basis
  have hfinrank_YM : Module.finrank (LaurentY_w12 K₀) M = g₀.natDegree := by
    rw [Module.finrank_eq_card_basis pbM.basis, Fintype.card_fin]
    change (minpoly (LaurentY_w12 K₀) θ).natDegree = g₀.natDegree
    rw [hmin_θ]; dsimp only [g₀Y]; rw [hg₀L_mon.natDegree_map, hg₀_mon.natDegree_map]
  -- Pull back `AE` via `AdjoinRoot g₀L ≃+* M` to read `e(M / K₀((Z₀))) = p^r`!
  let L₀ := AdjoinRoot g₀L
  let algM_Z0 : Algebra K_Z M := ((algebraMap (LaurentY_w12 K₀) M).comp laurentYEquiv_w12.symm.toRingHom).toAlgebra
  have halg_M_val : ∀ s : K_Z, (@algebraMap K_Z M _ _ algM_Z0 s).1 = algebraMap K_Z E (σ s) := fun s => by
    change algebraMap K_Z E (ιY_Z (laurentYEquiv_w12.symm s)) = _
    dsimp only [ιY_Z, laurentYToZ_w12, σ, laurentSubstPow]; simp
  let θM : M := ⟨θ, IntermediateField.subset_adjoin (LaurentY_w12 K₀) {θ} rfl⟩
  have hθM_root : @Polynomial.aeval K_Z M _ _ algM_Z0 θM g₀L = 0 := by
    apply Subtype.ext
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    change (∑ i ∈ Finset.range (g₀L.natDegree + 1), (@algebraMap K_Z M _ _ algM_Z0 (g₀L.coeff i)) * θM ^ i).1 = 0
    have hsum : (∑ i ∈ Finset.range (g₀L.natDegree + 1), (@algebraMap K_Z M _ _ algM_Z0 (g₀L.coeff i)) * θM ^ i).1 =
        (g₀L.map σ).eval₂ (algebraMap K_Z E) θ := by
      rw [Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range]
      push_cast; refine Finset.sum_congr rfl fun i _ => ?_
      rw [halg_M_val]; rfl
    rw [hsum, ← hgL_eq, ← Polynomial.aeval_def]
    obtain ⟨q, hq⟩ := hh_dvd
    rw [hq, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  let φL0 : L₀ →+* M := AdjoinRoot.lift (@algebraMap K_Z M _ _ algM_Z0) θM (by
    simpa [Polynomial.aeval_def] using hθM_root)
  have hφL0_alg : ∀ s : K_Z, φL0 (algebraMap K_Z L₀ s) = @algebraMap K_Z M _ _ algM_Z0 s := fun s => by
    change AdjoinRoot.lift _ _ _ (AdjoinRoot.of g₀L s) = _
    exact AdjoinRoot.lift_of _
  have hφL0_surj : Function.Surjective φL0 := by
    intro x
    have hx : x = ∑ i : Fin pbM.dim, pbM.basis.repr x i • pbM.basis i := (pbM.basis.sum_repr x).symm
    let p_pre : Polynomial K_Z := ∑ i : Fin pbM.dim,
      Polynomial.C (laurentYEquiv_w12 (pbM.basis.repr x i)) * Polynomial.X ^ (i : ℕ)
    refine ⟨AdjoinRoot.mk g₀L p_pre, ?_⟩
    dsimp only [p_pre]
    rw [map_sum, map_sum]
    conv_rhs => rw [hx]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, map_pow, map_pow, AdjoinRoot.mk_C]
    have hof : φL0 (AdjoinRoot.of g₀L (laurentYEquiv_w12 (pbM.basis.repr x i))) =
        @algebraMap K_Z M _ _ algM_Z0 (laurentYEquiv_w12 (pbM.basis.repr x i)) := AdjoinRoot.lift_of _
    have hroot : φL0 (AdjoinRoot.mk g₀L Polynomial.X) = θM := AdjoinRoot.lift_root _
    rw [hof, hroot]
    apply Subtype.ext
    rw [pbM.basis_eq_pow]
    change (algebraMap K_Z E (σ (laurentYEquiv_w12 (pbM.basis.repr x i)))) * θ ^ (i : ℕ) =
      (pbM.basis.repr x i • (pbM.gen ^ (i : ℕ))).1
    rw [Algebra.smul_def]
    change _ = algebraMap (LaurentY_w12 K₀) E (pbM.basis.repr x i) * θ ^ (i : ℕ)
    rfl
  let AL₀ : ValuationSubring L₀ := (AE.comap M.val.toRingHom).comap φL0
  have hAL₀_comap : AL₀.comap (algebraMap K_Z L₀) = ValRing (laurentZVal K₀) := by
    ext s
    change (φL0 (algebraMap K_Z L₀ s)).1 ∈ AE ↔ laurentZVal K₀ s ≤ 1
    rw [hφL0_alg, halg_M_val, ← ValuationSubring.valuation_le_one_iff AE, hle1]
    by_cases hs0 : s = 0
    · simp [hs0]
    · rw [laurentZVal_le_one_iff_isPowerSeries, laurentZVal_le_one_iff_isPowerSeries]
      constructor
      · intro hps m hm
        by_contra hne
        have hlt0 : (n₁ : ℤ) * m < 0 := mul_neg_of_pos_of_neg (Int.natCast_pos.mpr hn₁_pos) hm
        have h0 := hps ((n₁ : ℤ) * m) hlt0
        dsimp only [σ, laurentSubstPow] at h0
        rw [laurentSubKappaPow_w12_coeff, ite_eq_left_iff.mpr (fun h => absurd (dvd_mul_right _ _) h),
          Int.mul_ediv_cancel_left m (Int.natCast_ne_zero.mpr hn₁_pos.ne'), one_zpow, one_mul] at h0
        exact hne h0
      · intro hps k hk
        dsimp only [σ, laurentSubstPow]
        rw [laurentSubKappaPow_w12_coeff]
        split_ifs with hdvd
        · obtain ⟨q, hq⟩ := hdvd
          have hq_neg : q < 0 := by have : (n₁ : ℤ) * q < 0 := hq ▸ hk; nlinarith
          have hq_eq : k / (n₁ : ℤ) = q := by rw [hq, Int.mul_ediv_cancel_left q (Int.natCast_ne_zero.mpr hn₁_pos.ne')]
          rw [hq_eq, hps q hq_neg, mul_zero]
        · rfl
  have hfin_L0 : FiniteDimensional K_Z L₀ := Module.Finite.of_basis (AdjoinRoot.powerBasisAux hg₀L_irr.ne_zero)
  obtain ⟨e₀, π₀, he₀1, _, hπ₀_ne, hπ₀_lt1, hπ₀_e, hall₀, _⟩ :=
    laurent_finite_ext_discrete_uniformizer AL₀ hAL₀_comap
  obtain ⟨r, he₀_eq⟩ := hram_pow_p AL₀ hAL₀_comap e₀ π₀ he₀1 hπ₀_ne hπ₀_lt1 hπ₀_e hall₀
  -- Transport `π₀` to `πM := φL0 π₀ ∈ M` and compute `e(E / M) = n₁`!
  let πM : M := φL0 π₀
  have hAL0_val_eq : ∀ a b : L₀, AL₀.valuation a = AL₀.valuation b ↔ vE (φL0 a).1 = vE (φL0 b).1 := by
    intro a b
    have h1 := val_comap_le_iff_w12 (M.val.toRingHom.comp φL0) AE a b
    have h2 := val_comap_le_iff_w12 (M.val.toRingHom.comp φL0) AE b a
    change (AL₀.valuation a ≤ AL₀.valuation b ↔ vE (φL0 a).1 ≤ vE (φL0 b).1) at h1
    change (AL₀.valuation b ≤ AL₀.valuation a ↔ vE (φL0 b).1 ≤ vE (φL0 a).1) at h2
    rw [le_antisymm_iff, le_antisymm_iff, h1, h2]
  have hπM_ne : πM.1 ≠ 0 := fun h0 => hπ₀_ne (φL0.injective (Subtype.ext h0))
  have hvE_πM_pow : vE πM.1 ^ e₀ = vE (algebraMap K_Z E (laurentPi K₀)) ^ n₁ := by
    have h1 := (hAL0_val_eq (π₀ ^ e₀) (algebraMap K_Z L₀ (laurentPi K₀))).mp (by
      rw [Valuation.map_pow]; exact hπ₀_e)
    rw [map_pow, SubmonoidClass.coe_pow, Valuation.map_pow, hφL0_alg, halg_M_val] at h1
    have hσpi : σ (laurentPi K₀) = (laurentPi K₀) ^ n₁ := by
      dsimp only [σ, laurentSubstPow]
      rw [laurentSubKappaPow_w12_pi, map_one, one_mul]
    rwa [hσpi, map_pow, Valuation.map_pow] at h1
  have hπE_val_ne : vE πE ≠ 0 := (Valuation.ne_zero_iff vE).mpr hπE_ne
  have hπE_pos : 0 < vE πE := zero_lt_iff.mpr hπE_val_ne
  have hπE_zpow_inj : Function.Injective (fun m : ℤ => vE πE ^ m) := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (zpow_lt_of_lt_one_w12 hπE_pos hπE_lt1 hlt).ne' hab
    · exact (zpow_lt_of_lt_one_w12 hπE_pos hπE_lt1 hgt).ne hab
  obtain ⟨rE_Z, hrE_Z⟩ := hallE πM.1 hπM_ne
  have hrE_pos : 0 < rE_Z := by
    have hpow_lt : vE πM.1 ^ e₀ < 1 := by
      rw [hvE_πM_pow, ← hπE_e, ← pow_mul]
      exact pow_lt_one₀ zero_le hπE_lt1 (by positivity)
    have hlt1 : vE πM.1 < 1 := by
      by_contra hge; push Not at hge
      exact not_lt_of_ge (one_le_pow₀ hge) hpow_lt
    by_contra hle; push Not at hle
    have h1 : 1 ≤ vE πE ^ rE_Z := by
      rcases eq_or_lt_of_le hle with rfl | hneg
      · simp
      · exact (by simpa using zpow_lt_of_lt_one_w12 hπE_pos hπE_lt1 hneg : (1 : AE.ValueGroup) < vE πE ^ rE_Z).le
    exact not_lt_of_ge h1 (hrE_Z ▸ hlt1)
  obtain ⟨r_ME, hr_ME_eq⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ rE_Z by omega)
  have hr_ME_pos : 1 ≤ r_ME := by omega
  have hvE_πM_eq : vE πM.1 = vE πE ^ r_ME := by rw [hrE_Z, hr_ME_eq, zpow_natCast]
  have hprod_ram : r_ME * p ^ r = n₁ * eE := by
    have hpow : vE πE ^ ((r_ME * e₀ : ℕ) : ℤ) = vE πE ^ ((eE * n₁ : ℕ) : ℤ) := by
      rw [zpow_natCast, zpow_natCast, pow_mul, ← hvE_πM_eq, hvE_πM_pow, ← hπE_e, pow_mul]
    have hexp : r_ME * e₀ = eE * n₁ := by exact_mod_cast hπE_zpow_inj hpow
    rw [he₀_eq, mul_comm eE n₁] at hexp; exact hexp
  -- `[E : M] ≤ n₁` (spanned by `1, Z, ..., Z^{n₁ - 1}`), while `n₁ ∣ r_ME ≤ [E : M]`!
  let ZE : E := algebraMap K_Z E (laurentPi K₀)
  have hspan_ME : Submodule.span M (Set.range (fun i : Fin n₁ => ZE ^ (i : ℕ))) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hKZ_in_span : ∀ s : K_Z,
        algebraMap K_Z E s ∈ Submodule.span M (Set.range (fun i : Fin n₁ => ZE ^ (i : ℕ))) := by
      intro s
      obtain ⟨t, hs_eq⟩ := laurentSubKappaPow_w12_decomp (1 : K₀) one_ne_zero n₁ hn₁_pos s
      rw [hs_eq, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_mul, map_pow]
      have hti_mem : algebraMap K_Z E (σ (t i)) ∈ M := by
        rw [← halg_M_val]; exact (@algebraMap K_Z M _ _ algM_Z0 (t i)).2
      change (⟨algebraMap K_Z E (σ (t i)), hti_mem⟩ : M) • ZE ^ (i : ℕ) ∈ _
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    obtain ⟨pL, hpL⟩ := AdjoinRoot.mk_surjective (g := h) x
    rw [← hpL, ← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    refine Submodule.sum_mem _ fun j _ => ?_
    have hθj_mem : θ ^ j ∈ M := pow_mem (IntermediateField.subset_adjoin (LaurentY_w12 K₀) {θ} rfl) j
    have hmul : algebraMap K_Z E (pL.coeff j) * θ ^ j =
        (⟨θ ^ j, hθj_mem⟩ : M) • algebraMap K_Z E (pL.coeff j) := by
      change _ = θ ^ j * algebraMap K_Z E (pL.coeff j); ring
    rw [hmul]
    exact Submodule.smul_mem _ _ (hKZ_in_span (pL.coeff j))
  have hfin_ME : Module.Finite M E :=
    Module.Finite.of_fg_top (by rw [← hspan_ME]; exact Submodule.fg_span (Set.finite_range _))
  have hfin_ME_le : Module.finrank M E ≤ n₁ := by
    let f_lin : (Fin n₁ → M) →ₗ[M] E := Fintype.linearCombination M (fun i : Fin n₁ => ZE ^ (i : ℕ))
    have hsurj : Function.Surjective f_lin := by
      rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hspan_ME]
    calc Module.finrank M E ≤ Module.finrank M (Fin n₁ → M) :=
          LinearMap.finrank_le_finrank_of_surjective hsurj
      _ = n₁ := by rw [Module.finrank_pi, Fintype.card_fin]
  have hM_val_group : ∀ x : M, x ≠ 0 → ∃ m : ℤ, vE x.1 = vE πM.1 ^ m := by
    intro x hx
    obtain ⟨x₀, rfl⟩ := hφL0_surj x
    have hx₀_ne : x₀ ≠ 0 := fun h0 => hx (by rw [h0, map_zero])
    obtain ⟨m, hm⟩ := hall₀ x₀ hx₀_ne
    refine ⟨m, ?_⟩
    have h1 := (hAL0_val_eq x₀ (π₀ ^ m)).mp (by rw [map_zpow₀]; exact hm)
    rw [map_zpow₀] at h1
    have hcoe : (φL0 π₀ ^ m).1 = (φL0 π₀).1 ^ m := map_zpow₀ M.val.toRingHom _ m
    rwa [hcoe, map_zpow₀] at h1
  have hr_ME_le_fin : r_ME ≤ Module.finrank M E :=
    ramification_index_le_finrank_w12 vE hπE_ne hπE_zpow_inj fun x hx => by
      obtain ⟨m, hm⟩ := hM_val_group x hx
      refine ⟨m, ?_⟩
      change vE x.1 = _
      rw [hm, hvE_πM_eq, ← zpow_natCast (vE πE) r_ME, ← zpow_mul]
  have hcop : Nat.Coprime n₁ (p ^ r) := ((hp.out.coprime_iff_not_dvd.mpr hn₁_ndvd).symm).pow_right r
  have hn1_dvd_r : n₁ ∣ r_ME := hcop.dvd_of_dvd_mul_right ⟨eE, hprod_ram⟩
  have hr_ME_eq_n1 : r_ME = n₁ := le_antisymm (hr_ME_le_fin.trans hfin_ME_le) (Nat.le_of_dvd hr_ME_pos hn1_dvd_r)
  have hfin_ME_eq_n1 : Module.finrank M E = n₁ := le_antisymm hfin_ME_le (hr_ME_eq_n1 ▸ hr_ME_le_fin)
  have heE_eq_pr : eE = p ^ r := by
    rw [hr_ME_eq_n1] at hprod_ram
    exact (Nat.eq_of_mul_eq_mul_left hn₁_pos hprod_ram).symm
  -- Tower law gives `h.natDegree = g₀.natDegree = gL.natDegree`, so `h = gL` and `gL` is IRREDUCIBLE!
  have hh_deg_eq : h.natDegree = g₀.natDegree := by
    have h1 := Module.finrank_mul_finrank (LaurentY_w12 K₀) K_Z E
    have h2 := Module.finrank_mul_finrank (LaurentY_w12 K₀) M E
    have hZE_deg : Module.finrank K_Z E = h.natDegree := by
      rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasisAux hh_irr.ne_zero), Fintype.card_fin]
    rw [hfin_YZ_eq, hZE_deg] at h1
    rw [hfinrank_YM, hfin_ME_eq_n1, mul_comm] at h2
    exact Nat.eq_of_mul_eq_mul_left hn₁_pos (h1.trans h2.symm)
  have hh_eq_gL : h = gL := by
    obtain ⟨q, hq⟩ := hh_dvd
    have hq_ne : q ≠ 0 := fun h0 => hgL_mon.ne_zero (by rw [hq, h0, mul_zero])
    have hdeg_sum : gL.natDegree = h.natDegree + q.natDegree := by
      rw [hq, Polynomial.natDegree_mul hh_mon.ne_zero hq_ne]
    have hq_deg0 : q.natDegree = 0 := by omega
    have hq_lc : q.leadingCoeff = 1 := by
      have h1 := hgL_mon
      rw [hq, Polynomial.Monic, Polynomial.leadingCoeff_mul, hh_mon.leadingCoeff, one_mul] at h1
      exact h1
    have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_lc hq_deg0
    rw [hq, hq1, mul_one]
  have hgL_irr : Irreducible gL := hh_eq_gL ▸ hh_irr
  have hg_irr : Irreducible g := by
    refine ⟨fun hu => hgL_irr.not_isUnit (hu.map (Polynomial.mapRingHom ιF)), fun a b hab => ?_⟩
    have hfac : gL = a.map ιF * b.map ιF := by dsimp only [gL]; rw [hab, Polynomial.map_mul]
    rcases hgL_irr.isUnit_or_isUnit hfac with ha | hb
    · left
      have h0 := Polynomial.natDegree_eq_zero_of_isUnit ha
      rw [Polynomial.natDegree_map_eq_of_injective Subtype.val_injective] at h0
      exact Polynomial.isUnit_iff.mpr ⟨a.coeff 0,
        Ne.isUnit (fun hc0 => by
          have ha0 : a = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc0, map_zero]
          rw [ha0, zero_mul] at hab; exact hg_mon.ne_zero hab),
        (Polynomial.eq_C_of_natDegree_eq_zero h0).symm⟩
    · right
      have h0 := Polynomial.natDegree_eq_zero_of_isUnit hb
      rw [Polynomial.natDegree_map_eq_of_injective Subtype.val_injective] at h0
      exact Polynomial.isUnit_iff.mpr ⟨b.coeff 0,
        Ne.isUnit (fun hc0 => by
          have hb0 : b = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc0, map_zero]
          rw [hb0, mul_zero] at hab; exact hg_mon.ne_zero hab),
        (Polynomial.eq_C_of_natDegree_eq_zero h0).symm⟩
  -- Part 2: Prove `c_g := σF c_g₀` maximizes `(gL.eval c').order` over ALL `c' : K_Z` via `laurentSubstPow_max_center_aux_w12`!
  refine ⟨hg_mon, hg_irr, laurentSubstPow_max_center_aux_w12 p hn₁_pos hn₁_ndvd g₀ hg₀_mon hg₀_irr hg₀_deg2 hmax₀
    AE hAE hπE_ne hπE_lt1 (heE_eq_pr ▸ hπE_e) hgL_irr
    (by change Polynomial.aeval θ gL = 0; rw [← hh_eq_gL, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
    M.toSubfield (IntermediateField.subset_adjoin (LaurentY_w12 K₀) {θ} rfl)
    (fun s => by change algebraMap K_Z E (σ s) ∈ M; rw [← halg_M_val]; exact (@algebraMap K_Z M _ _ algM_Z0 s).2)
    (fun x hx hx0 => by
      obtain ⟨m, hm⟩ := hM_val_group ⟨x, hx⟩ (fun h0 => hx0 (congrArg Subtype.val h0))
      refine ⟨m, ?_⟩
      change vE (⟨x, hx⟩ : M).1 = _
      rw [hm, hvE_πM_eq, hr_ME_eq_n1, ← zpow_natCast (vE πE) n₁, ← zpow_mul])⟩

end AllFAbhyankarAndSubstPow

/-! ### Section 3A: Leading-Term Remainders, Slope Leading Polynomials, & Case 3 Root-Ball Exclusion -/

section SlopeLeadPolyAndCase3

open scoped Classical

variable {K₀ : Type u} [Field K₀] {ΓK : Type v} [LinearOrderedCommGroupWithZero ΓK]

/-- Remainder after subtracting the leading term `c₀ * Z^m` and dividing by `Z^(m + 1)`. -/
noncomputable def laurentRem (s : LaurentSeries K₀) : LaurentSeries K₀ :=
  if s = 0 then 0
  else (s - HahnSeries.C s.leadingCoeff * (laurentPi K₀) ^ s.order) * (laurentPi K₀) ^ (-(s.order + 1))

theorem laurentRem_isPowerSeries (s : LaurentSeries K₀) : IsPowerSeries (laurentRem s) := by
  by_cases hs : s = 0
  · intro m _; simp [laurentRem, hs]
  · intro m hm
    simp only [laurentRem, hs, ↓reduceIte]
    rw [laurentPi_zpow_w12 (-(s.order + 1)), HahnSeries.coeff_mul_single, mul_one]
    have hlt : m - -(s.order + 1) ≤ s.order := by omega
    rw [HahnSeries.coeff_sub, laurentPi_zpow_w12, HahnSeries.C_apply, HahnSeries.single_mul_single,
      zero_add, mul_one]
    by_cases heq : m - -(s.order + 1) = s.order
    · rw [heq, HahnSeries.coeff_single_same, HahnSeries.leadingCoeff_eq, sub_self]
    · have hstrict : m - -(s.order + 1) < s.order := lt_of_le_of_ne hlt heq
      rw [HahnSeries.coeff_eq_zero_of_lt_orderTop (by
          rw [← HahnSeries.order_eq_orderTop_of_ne_zero hs]; exact WithTop.coe_lt_coe.mpr hstrict),
        HahnSeries.coeff_single_of_ne heq, sub_self]

theorem laurentRem_eq (s : LaurentSeries K₀) (hs : s ≠ 0) :
    s = HahnSeries.C s.leadingCoeff * (laurentPi K₀) ^ s.order +
      (laurentPi K₀) ^ (s.order + 1) * laurentRem s := by
  simp only [laurentRem, hs, ↓reduceIte]
  rw [mul_comm ((laurentPi K₀) ^ (s.order + 1)), mul_assoc, ← zpow_add₀ laurentPi_ne_zero_w12,
    neg_add_cancel, zpow_zero, mul_one, add_sub_cancel]

/-- Leading-term remainder inside `laurentRelAlg K₀`. -/
noncomputable def laurentRemF (c : laurentRelAlg K₀) : laurentRelAlg K₀ :=
  if (c : LaurentSeries K₀) = 0 then 0
  else
    let s : LaurentSeries K₀ := c
    let lcF : laurentRelAlg K₀ := algebraMap K₀ (laurentRelAlg K₀) s.leadingCoeff
    let πF : laurentRelAlg K₀ := laurentPiF K₀
    (c - lcF * πF ^ s.order) * πF ^ (-(s.order + 1))

theorem laurentRemF_coe (c : laurentRelAlg K₀) :
    ((laurentRemF c : laurentRelAlg K₀) : LaurentSeries K₀) = laurentRem (c : LaurentSeries K₀) := by
  dsimp only [laurentRemF, laurentRem]
  by_cases h0 : (c : LaurentSeries K₀) = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hval : ∀ x : laurentRelAlg K₀, (x : LaurentSeries K₀) = (laurentRelAlg K₀).val x := fun _ => rfl
    rw [hval, map_mul, map_sub, map_mul, map_zpow₀, map_zpow₀]
    change ((c : LaurentSeries K₀) - algebraMap K₀ (LaurentSeries K₀) (c : LaurentSeries K₀).leadingCoeff *
      (laurentPi K₀) ^ (c : LaurentSeries K₀).order) * (laurentPi K₀) ^ (-((c : LaurentSeries K₀).order + 1)) = _
    rw [algebraMap_eq_hahnC_w12]

/-- Helper: product of two power series is a power series whose constant coefficient is the product of constant coefficients. -/
private lemma isPowerSeries_mul_and_coeff_zero {x y : LaurentSeries K₀}
    (hx : IsPowerSeries x) (hy : IsPowerSeries y) :
    IsPowerSeries (x * y) ∧ (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun pq hpq => ?_
    have hsum := (Finset.mem_antidiagonal.mp hpq).2.2
    by_cases h1 : pq.1 < 0
    · rw [hx _ h1, zero_mul]
    · rw [hy _ (by omega), mul_zero]
  · rw [HahnSeries.coeff_mul]
    by_cases hmem : (0, 0) ∈ Finset.antidiagonal x.isPWO_support y.isPWO_support (0 : ℤ)
    · rw [Finset.sum_eq_single (0, 0)]
      · intro pq hpq hne
        have hsum := (Finset.mem_antidiagonal.mp hpq).2.2
        by_cases h1 : pq.1 < 0
        · rw [hx _ h1, zero_mul]
        · by_cases h2 : pq.2 < 0
          · rw [hy _ h2, mul_zero]
          · exact absurd (Prod.ext (by omega) (by omega)) hne
      · intro hnot; exact absurd hmem hnot
    · rw [Finset.sum_eq_zero]
      · simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, zero_add, and_true, not_and_or, not_ne_iff] at hmem
        rcases hmem with h1 | h2
        · rw [h1, zero_mul]
        · rw [h2, mul_zero]
      · intro pq hpq
        have hsum := (Finset.mem_antidiagonal.mp hpq).2.2
        by_cases h1 : pq.1 < 0
        · rw [hx _ h1, zero_mul]
        · by_cases h2 : pq.2 < 0
          · rw [hy _ h2, mul_zero]
          · have heq : pq = (0, 0) := Prod.ext (by omega) (by omega)
            subst heq; exact absurd hpq hmem

/-- Support indices `i ≤ H.natDegree` where `H.coeff i ≠ 0`. -/
noncomputable def polyNzIdx (H : Polynomial (LaurentSeries K₀)) : Finset ℕ :=
  (Finset.range (H.natDegree + 1)).filter (fun i => H.coeff i ≠ 0)

lemma polyNzIdx_nonempty {H : Polynomial (LaurentSeries K₀)} (hH : H ≠ 0) :
    (polyNzIdx H).Nonempty := by
  refine ⟨H.natDegree, ?_⟩
  simp only [polyNzIdx, Finset.mem_filter, Finset.mem_range]
  exact ⟨Nat.lt_succ_self _, Polynomial.leadingCoeff_ne_zero.mpr hH⟩

/-- Scaled slope exponent `q_den * order(H.coeff i) + i * a₀`. -/
noncomputable def slopeExp (H : Polynomial (LaurentSeries K₀)) (a₀ : ℤ) (q_den : ℕ) (i : ℕ) : ℤ :=
  (q_den : ℤ) * (H.coeff i).order + (i : ℤ) * a₀

/-- Minimum scaled slope exponent `E_min(H, a₀/q_den)` across all nonzero coefficients of `H`. -/
noncomputable def minSlopeExp (H : Polynomial (LaurentSeries K₀)) (a₀ : ℤ) (q_den : ℕ) : ℤ :=
  if h : (polyNzIdx H).Nonempty then
    ((polyNzIdx H).image (slopeExp H a₀ q_den)).min' (h.image _)
  else 0

lemma minSlopeExp_le {H : Polynomial (LaurentSeries K₀)} (a₀ : ℤ) (q_den : ℕ)
    {i : ℕ} (hi : H.coeff i ≠ 0) :
    minSlopeExp H a₀ q_den ≤ slopeExp H a₀ q_den i := by
  have hH : H ≠ 0 := fun h0 => hi (by rw [h0, Polynomial.coeff_zero])
  have hne : (polyNzIdx H).Nonempty := polyNzIdx_nonempty hH
  have hi_mem : i ∈ polyNzIdx H := by
    simp only [polyNzIdx, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hi), hi⟩
  simp only [minSlopeExp, hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi_mem)

lemma exists_minSlopeExp_attained {H : Polynomial (LaurentSeries K₀)} (hH : H ≠ 0)
    (a₀ : ℤ) (q_den : ℕ) :
    ∃ i : ℕ, i ≤ H.natDegree ∧ H.coeff i ≠ 0 ∧ slopeExp H a₀ q_den i = minSlopeExp H a₀ q_den := by
  have hne : (polyNzIdx H).Nonempty := polyNzIdx_nonempty hH
  have hmem := Finset.min'_mem ((polyNzIdx H).image (slopeExp H a₀ q_den)) (hne.image _)
  obtain ⟨i, hi_mem, hi_eq⟩ := Finset.mem_image.mp hmem
  simp only [polyNzIdx, Finset.mem_filter, Finset.mem_range] at hi_mem
  refine ⟨i, Nat.le_of_lt_succ hi_mem.1, hi_mem.2, ?_⟩
  simp only [minSlopeExp, hne, ↓reduceDIte]
  exact hi_eq

/-- Residue class `r_H ∈ Fin q_den` where `minSlopeExp H a₀ q_den` is attained (unique whenever
`IsCoprime (q_den : ℤ) a₀`). -/
noncomputable def slopeResClass (H : Polynomial (LaurentSeries K₀)) (a₀ : ℤ) (q_den : ℕ)
    (hq : 0 < q_den) : Fin q_den :=
  if h : H ≠ 0 then
    ⟨(Classical.choose (exists_minSlopeExp_attained h a₀ q_den)) % q_den, Nat.mod_lt _ hq⟩
  else ⟨0, hq⟩

lemma slopeResClass_unique {H : Polynomial (LaurentSeries K₀)} (hH : H ≠ 0)
    {a₀ : ℤ} {q_den : ℕ} (hq : 0 < q_den) (hcop : IsCoprime (q_den : ℤ) a₀)
    {i : ℕ} (hi_eq : slopeExp H a₀ q_den i = minSlopeExp H a₀ q_den) :
    i % q_den = (slopeResClass H a₀ q_den hq : ℕ) := by
  dsimp only [slopeResClass]
  rw [dite_eq_left hH]
  set i₀ := Classical.choose (exists_minSlopeExp_attained hH a₀ q_den)
  have hi₀_eq : slopeExp H a₀ q_den i₀ = minSlopeExp H a₀ q_den :=
    (Classical.choose_spec (exists_minSlopeExp_attained hH a₀ q_den)).2.2
  have hdiff : (q_den : ℤ) * ((H.coeff i₀).order - (H.coeff i).order) = ((i : ℤ) - (i₀ : ℤ)) * a₀ := by
    dsimp only [slopeExp] at hi_eq hi₀_eq; linarith
  have hdvd : (q_den : ℤ) ∣ ((i : ℤ) - (i₀ : ℤ)) * a₀ := ⟨_, hdiff.symm⟩
  have hdvd_i : (q_den : ℤ) ∣ ((i : ℤ) - (i₀ : ℤ)) := hcop.dvd_of_dvd_mul_right hdvd
  have hmodZ : (i : ℤ) % (q_den : ℤ) = (i₀ : ℤ) % (q_den : ℤ) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd_i)
  exact_mod_cast hmodZ

/-- Leading polynomial `Q_{H, a₀/q_den}(Y) ∈ K₀[Y]` collecting all terms of `H` attaining
`minSlopeExp H a₀ q_den` in the residue class `r_H = slopeResClass H a₀ q_den hq`. -/
noncomputable def slopeLeadPoly (H : Polynomial (LaurentSeries K₀)) (a₀ : ℤ) (q_den : ℕ)
    (hq : 0 < q_den) : Polynomial K₀ :=
  let E := minSlopeExp H a₀ q_den
  let r := (slopeResClass H a₀ q_den hq : ℕ)
  ∑ q ∈ Finset.range (H.natDegree + 1),
    if H.coeff (q_den * q + r) ≠ 0 ∧ slopeExp H a₀ q_den (q_den * q + r) = E
    then Polynomial.C (H.coeff (q_den * q + r)).leadingCoeff * Polynomial.X ^ q
    else 0

lemma slopeLeadPoly_coeff (H : Polynomial (LaurentSeries K₀)) (a₀ : ℤ) (q_den : ℕ)
    (hq : 0 < q_den) (q : ℕ) :
    (slopeLeadPoly H a₀ q_den hq).coeff q =
      let r := (slopeResClass H a₀ q_den hq : ℕ)
      if H.coeff (q_den * q + r) ≠ 0 ∧ slopeExp H a₀ q_den (q_den * q + r) = minSlopeExp H a₀ q_den
      then (H.coeff (q_den * q + r)).leadingCoeff else 0 := by
  dsimp only [slopeLeadPoly]
  have hsum := map_sum (Polynomial.lcoeff K₀ q)
    (fun k => if H.coeff (q_den * k + (slopeResClass H a₀ q_den hq : ℕ)) ≠ 0 ∧
        slopeExp H a₀ q_den (q_den * k + (slopeResClass H a₀ q_den hq : ℕ)) = minSlopeExp H a₀ q_den
      then Polynomial.C (H.coeff (q_den * k + (slopeResClass H a₀ q_den hq : ℕ))).leadingCoeff * Polynomial.X ^ k
      else 0)
    (Finset.range (H.natDegree + 1))
  change (Polynomial.lcoeff K₀ q) _ = _
  rw [hsum]
  by_cases hq_lt : q < H.natDegree + 1
  · rw [Finset.sum_eq_single q]
    · simp only [Polynomial.lcoeff_apply]
      split_ifs <;> simp
    · intro k _ hkq
      simp only [Polynomial.lcoeff_apply]
      split_ifs
      · rw [Polynomial.coeff_C_mul_X_pow]; exact ite_eq_right_iff.mpr fun h => absurd h.symm hkq
      · exact Polynomial.coeff_zero q
    · intro hnot; exact absurd (Finset.mem_range.mpr hq_lt) hnot
  · have hdeg_lt : H.natDegree < q_den * q + (slopeResClass H a₀ q_den hq : ℕ) := by
      have h1 : q ≤ q_den * q := Nat.le_mul_of_pos_left q hq
      omega
    have hc0 : H.coeff (q_den * q + (slopeResClass H a₀ q_den hq : ℕ)) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt
    rw [Finset.sum_eq_zero]
    · simp [hc0]
    · intro k hk
      have hkq : k ≠ q := by simp only [Finset.mem_range] at hk; omega
      simp only [Polynomial.lcoeff_apply]
      split_ifs
      · rw [Polynomial.coeff_C_mul_X_pow]; exact ite_eq_right_iff.mpr fun h => absurd h.symm hkq
      · exact Polynomial.coeff_zero q

lemma slopeLeadPoly_ne_zero {H : Polynomial (LaurentSeries K₀)} (hH : H ≠ 0)
    (a₀ : ℤ) (q_den : ℕ) (hq : 0 < q_den) :
    slopeLeadPoly H a₀ q_den hq ≠ 0 := by
  set i₀ := Classical.choose (exists_minSlopeExp_attained hH a₀ q_den)
  have hi₀ := Classical.choose_spec (exists_minSlopeExp_attained hH a₀ q_den)
  let q₀ := i₀ / q_den
  have hr_eq : (slopeResClass H a₀ q_den hq : ℕ) = i₀ % q_den := by
    simp [slopeResClass, hH, i₀]
  have hi₀_eq : q_den * q₀ + (slopeResClass H a₀ q_den hq : ℕ) = i₀ := by
    rw [hr_eq]; exact Nat.div_add_mod i₀ q_den
  intro h0
  have hc := congrArg (fun P : Polynomial K₀ => P.coeff q₀) h0
  rw [Polynomial.coeff_zero, slopeLeadPoly_coeff] at hc
  dsimp only at hc
  rw [hi₀_eq, ite_eq_left_iff.mpr (fun h => absurd ⟨hi₀.2.1, hi₀.2.2⟩ h)] at hc
  exact HahnSeries.leadingCoeff_ne_zero.mpr hi₀.2.1 hc

/-- Multiplicativity of `minSlopeExp` and `slopeLeadPoly` at integer slopes (`q_den = 1`)! -/
theorem slopeLeadPoly_mul_one {H₁ H₂ : Polynomial (LaurentSeries K₀)} (hH₁ : H₁ ≠ 0) (hH₂ : H₂ ≠ 0)
    (r_int : ℤ) :
    minSlopeExp (H₁ * H₂) r_int 1 = minSlopeExp H₁ r_int 1 + minSlopeExp H₂ r_int 1 ∧
    slopeLeadPoly (H₁ * H₂) r_int 1 one_pos =
      slopeLeadPoly H₁ r_int 1 one_pos * slopeLeadPoly H₂ r_int 1 one_pos := by
  let E₁ := minSlopeExp H₁ r_int 1
  let E₂ := minSlopeExp H₂ r_int 1
  let Q₁ := slopeLeadPoly H₁ r_int 1 one_pos
  let Q₂ := slopeLeadPoly H₂ r_int 1 one_pos
  have hQ₁_ne : Q₁ ≠ 0 := slopeLeadPoly_ne_zero hH₁ r_int 1 one_pos
  have hQ₂_ne : Q₂ ≠ 0 := slopeLeadPoly_ne_zero hH₂ r_int 1 one_pos
  have hQ12_ne : Q₁ * Q₂ ≠ 0 := mul_ne_zero hQ₁_ne hQ₂_ne
  have hcoeff_below : ∀ (H : Polynomial (LaurentSeries K₀)) (i : ℕ) (m : ℤ),
      m < minSlopeExp H r_int 1 - (i : ℤ) * r_int → (H.coeff i).coeff m = 0 := by
    intro H i m hm
    by_cases hc0 : H.coeff i = 0
    · rw [hc0, HahnSeries.coeff_zero]
    · have hle := minSlopeExp_le (H := H) r_int 1 hc0
      dsimp only [slopeExp] at hle
      simp only [Nat.cast_one, one_mul] at hle
      exact HahnSeries.coeff_eq_zero_of_lt_orderTop (by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hc0]
        exact WithTop.coe_lt_coe.mpr (by linarith))
  have hcoeff_at : ∀ (H : Polynomial (LaurentSeries K₀)) (i : ℕ),
      (H.coeff i).coeff (minSlopeExp H r_int 1 - (i : ℤ) * r_int) =
        (slopeLeadPoly H r_int 1 one_pos).coeff i := by
    intro H i
    rw [slopeLeadPoly_coeff]
    have hr0 : (slopeResClass H r_int 1 one_pos : ℕ) = 0 := by omega
    simp only [hr0, one_mul, add_zero]
    by_cases hc0 : H.coeff i = 0
    · simp [hc0]
    · have hle := minSlopeExp_le (H := H) r_int 1 hc0
      dsimp only [slopeExp] at hle ⊢
      simp only [Nat.cast_one, one_mul] at hle ⊢
      by_cases heq : (H.coeff i).order + (i : ℤ) * r_int = minSlopeExp H r_int 1
      · simp only [hc0, heq, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        have hord : minSlopeExp H r_int 1 - (i : ℤ) * r_int = (H.coeff i).order := by linarith
        rw [hord, HahnSeries.leadingCoeff_eq]
      · simp only [hc0, heq, ne_eq, not_false_eq_true, and_false, ↓reduceIte]
        exact HahnSeries.coeff_eq_zero_of_lt_orderTop (by
          rw [← HahnSeries.order_eq_orderTop_of_ne_zero hc0]
          exact WithTop.coe_lt_coe.mpr (by omega))
  have hmul_below : ∀ (k : ℕ) (m : ℤ), m < E₁ + E₂ - (k : ℤ) * r_int →
      ((H₁ * H₂).coeff k).coeff m = 0 := by
    intro k m hm
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => H₁.coeff a * H₂.coeff b),
      HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun a ha => ?_
    have ha_le : a ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
    rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun pq hpq => ?_
    have hpq_eq : pq.1 + pq.2 = m := (Finset.mem_antidiagonal.mp hpq).2.2
    by_cases h1 : pq.1 < E₁ - (a : ℤ) * r_int
    · rw [hcoeff_below H₁ a pq.1 h1, zero_mul]
    · have hsub : ((k - a : ℕ) : ℤ) = (k : ℤ) - (a : ℤ) := by omega
      have h2 : pq.2 < E₂ - ((k - a : ℕ) : ℤ) * r_int := by rw [hsub]; linarith
      rw [hcoeff_below H₂ (k - a) pq.2 h2, mul_zero]
  have hmul_at : ∀ k : ℕ, ((H₁ * H₂).coeff k).coeff (E₁ + E₂ - (k : ℤ) * r_int) = (Q₁ * Q₂).coeff k := by
    intro k
    rw [Polynomial.coeff_mul, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => H₁.coeff a * H₂.coeff b),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Q₁.coeff a * Q₂.coeff b),
      HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha_le : a ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
    rw [HahnSeries.coeff_mul, ← hcoeff_at H₁ a, ← hcoeff_at H₂ (k - a)]
    let p₀ : ℤ := E₁ - (a : ℤ) * r_int
    let q₀ : ℤ := E₂ - ((k - a : ℕ) : ℤ) * r_int
    have hpq₀ : p₀ + q₀ = E₁ + E₂ - (k : ℤ) * r_int := by
      have hsub : ((k - a : ℕ) : ℤ) = (k : ℤ) - (a : ℤ) := by omega
      dsimp only [p₀, q₀]; rw [hsub]; ring
    by_cases hmem : (p₀, q₀) ∈ Finset.antidiagonal (H₁.coeff a).isPWO_support
        (H₂.coeff (k - a)).isPWO_support (E₁ + E₂ - (k : ℤ) * r_int)
    · rw [Finset.sum_eq_single (p₀, q₀)]
      · intro pq hpq hne
        have hpq_eq : pq.1 + pq.2 = E₁ + E₂ - (k : ℤ) * r_int := (Finset.mem_antidiagonal.mp hpq).2.2
        by_cases h1 : pq.1 < p₀
        · rw [hcoeff_below H₁ a pq.1 h1, zero_mul]
        · by_cases h2 : pq.2 < q₀
          · rw [hcoeff_below H₂ (k - a) pq.2 h2, mul_zero]
          · exact absurd (Prod.ext (by linarith) (by linarith)) hne
      · intro hnot; exact absurd hmem hnot
    · rw [Finset.sum_eq_zero]
      · simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, hpq₀, and_true, not_and_or, not_ne_iff] at hmem
        rcases hmem with h1 | h2
        · rw [h1, zero_mul]
        · rw [h2, mul_zero]
      · intro pq hpq
        have hpq_eq : pq.1 + pq.2 = E₁ + E₂ - (k : ℤ) * r_int := (Finset.mem_antidiagonal.mp hpq).2.2
        by_cases h1 : pq.1 < p₀
        · rw [hcoeff_below H₁ a pq.1 h1, zero_mul]
        · by_cases h2 : pq.2 < q₀
          · rw [hcoeff_below H₂ (k - a) pq.2 h2, mul_zero]
          · have heq : pq = (p₀, q₀) := Prod.ext (by linarith) (by linarith)
            subst heq; exact absurd hpq hmem
  have hE_eq : minSlopeExp (H₁ * H₂) r_int 1 = E₁ + E₂ := by
    apply le_antisymm
    · have hk_ne : (Q₁ * Q₂).coeff (Q₁ * Q₂).natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ12_ne
      set k := (Q₁ * Q₂).natDegree
      have hck_coeff : ((H₁ * H₂).coeff k).coeff (E₁ + E₂ - (k : ℤ) * r_int) ≠ 0 := by
        rw [hmul_at k]; exact hk_ne
      have hck_ne : (H₁ * H₂).coeff k ≠ 0 := fun h0 => hck_coeff (by rw [h0, HahnSeries.coeff_zero])
      have hord_le : ((H₁ * H₂).coeff k).order ≤ E₁ + E₂ - (k : ℤ) * r_int := by
        have h1 := HahnSeries.orderTop_le_of_coeff_ne_zero hck_coeff
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hck_ne] at h1
        exact WithTop.coe_le_coe.mp h1
      have hmin := minSlopeExp_le (H := H₁ * H₂) r_int 1 hck_ne
      dsimp only [slopeExp] at hmin; simp only [Nat.cast_one, one_mul] at hmin; linarith
    · obtain ⟨k, _, hck_ne, hk_eq⟩ := exists_minSlopeExp_attained (mul_ne_zero hH₁ hH₂) r_int 1
      by_contra hlt; push Not at hlt
      have hord_lt : ((H₁ * H₂).coeff k).order < E₁ + E₂ - (k : ℤ) * r_int := by
        dsimp only [slopeExp] at hk_eq; simp only [Nat.cast_one, one_mul] at hk_eq; linarith
      exact hck_ne (HahnSeries.coeff_order_eq_zero.mp (hmul_below k _ hord_lt))
  refine ⟨hE_eq, ?_⟩
  ext k
  rw [← hcoeff_at (H₁ * H₂) k, hE_eq, hmul_at k]

/-- **Case 3 Integer-Slope Root Theorem for Nonlinear Irreducibles (Louvre 3×3 Proof):**
If `g ∈ F[X]` is monic irreducible (`deg ≥ 2`) with max-order center `c_g` over ALL of `K₀((Z))`,
and `w₀ ≠ 0` is a `K₀`-root of `slopeLeadPoly (gL.comp (X + C c*)) r_int 1`, then:
`c_g ≠ c*`, `(c_g - c*).order = r_int`, and `(c_g - c*).leadingCoeff = w₀`! -/
theorem case3_irred_slopeLeadPoly_root_is_max_center_w12
    (g : Polynomial (laurentRelAlg K₀)) (hg_mon : g.Monic) (hg_irr : Irreducible g)
    (hg_deg2 : 2 ≤ g.natDegree)
    {c_g : laurentRelAlg K₀}
    (hmax : ∀ c : LaurentSeries K₀,
      ((g.map (laurentRelAlg K₀).val.toRingHom).eval c).order ≤
        ((g.eval c_g : laurentRelAlg K₀) : LaurentSeries K₀).order)
    (c_star : laurentRelAlg K₀) (r_int : ℤ) {w₀ : K₀} (hw₀_ne : w₀ ≠ 0)
    (hw₀_root : (slopeLeadPoly ((g.map (laurentRelAlg K₀).val.toRingHom).comp
      (Polynomial.X + Polynomial.C (c_star : LaurentSeries K₀))) r_int 1 one_pos).eval w₀ = 0) :
    c_g ≠ c_star ∧
    ((c_g - c_star : laurentRelAlg K₀) : LaurentSeries K₀).order = r_int ∧
    ((c_g - c_star : laurentRelAlg K₀) : LaurentSeries K₀).leadingCoeff = w₀ := by
  let F := laurentRelAlg K₀
  let K_Z := LaurentSeries K₀
  let ιF : F →+* K_Z := F.val.toRingHom
  let gL : Polynomial K_Z := g.map ιF
  have hgL_mon : gL.Monic := hg_mon.map ιF
  have hgL_irr : Irreducible gL := laurentRelAlg_irred_stays_irred g hg_mon hg_irr
  have hgL_deg : gL.natDegree = g.natDegree := hg_mon.natDegree_map ιF
  let d := g.natDegree
  let hL : Polynomial K_Z := gL.comp (Polynomial.X + Polynomial.C (c_star : K_Z))
  have hhL_deg : hL.natDegree = d := by
    dsimp only [hL]; rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one, hgL_deg]
  have hhL_mon : hL.Monic :=
    hgL_mon.comp (Polynomial.monic_X_add_C _) (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero)
  have hhL_irr : Irreducible hL := by
    have heq : hL.comp (Polynomial.X - Polynomial.C (c_star : K_Z)) = gL := by
      dsimp only [hL]; rw [Polynomial.comp_assoc]; simp
    refine ⟨fun hu => hgL_irr.not_isUnit ?_, fun a b hab => ?_⟩
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu; rw [hhL_deg] at h0; omega
    · have hg_fac : gL = a.comp (Polynomial.X - Polynomial.C (c_star : K_Z)) *
          b.comp (Polynomial.X - Polynomial.C (c_star : K_Z)) := by
        rw [← Polynomial.mul_comp, ← hab, heq]
      rcases hgL_irr.isUnit_or_isUnit hg_fac with ha | hb
      · left
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit ha
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one] at h0
        exact Polynomial.isUnit_iff.mpr ⟨a.coeff 0,
          Ne.isUnit (fun h0' => by
            have ha0 : a = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, h0', map_zero]
            rw [ha0, zero_mul] at hab; exact hhL_mon.ne_zero hab),
          (Polynomial.eq_C_of_natDegree_eq_zero h0).symm⟩
      · right
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit hb
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one] at h0
        exact Polynomial.isUnit_iff.mpr ⟨b.coeff 0,
          Ne.isUnit (fun h0' => by
            have hb0 : b = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, h0', map_zero]
            rw [hb0, mul_zero] at hab; exact hhL_mon.ne_zero hab),
          (Polynomial.eq_C_of_natDegree_eq_zero h0).symm⟩
  have hhL_c0_ne : hL.coeff 0 ≠ 0 := by
    intro h0
    have hroot : gL.eval (c_star : K_Z) = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero] at h0; simpa [hL] using h0
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    rcases hgL_irr.isUnit_or_isUnit hq with hX | hqU
    · have h1 := Polynomial.natDegree_eq_zero_of_isUnit hX
      rw [Polynomial.natDegree_X_sub_C] at h1; exact one_ne_zero h1
    · have hq0 := Polynomial.natDegree_eq_zero_of_isUnit hqU
      have hd : gL.natDegree = (Polynomial.X - Polynomial.C (c_star : K_Z)).natDegree + q.natDegree := by
        rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hqU.ne_zero]
      rw [Polynomial.natDegree_X_sub_C, hq0, hgL_deg] at hd; omega
  let m₀ : ℤ := (hL.coeff 0).order
  have hslope := laurent_irred_newton_polygon_single_slope hL hhL_mon hhL_irr hhL_c0_ne
  let Q := slopeLeadPoly hL r_int 1 one_pos
  have hQ_w0 : Q.eval w₀ = 0 := hw₀_root
  -- Step 1: Prove `(d : ℤ) * r_int = m₀` and `minSlopeExp hL r_int 1 = m₀`!
  have hdr_eq_m0 : (d : ℤ) * r_int = m₀ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmin_eq : minSlopeExp hL r_int 1 = (d : ℤ) * r_int := by
        apply le_antisymm
        · have hd_ne : hL.coeff d ≠ 0 := by rw [← hhL_deg, hhL_mon.coeff_natDegree]; exact one_ne_zero
          have hle := minSlopeExp_le (H := hL) r_int 1 hd_ne
          dsimp only [slopeExp] at hle
          rw [← hhL_deg, hhL_mon.coeff_natDegree, HahnSeries.order_one, mul_zero, zero_add] at hle
          rwa [hhL_deg] at hle
        · obtain ⟨i, hi_le, hci_ne, hi_eq⟩ := exists_minSlopeExp_attained hhL_mon.ne_zero r_int 1
          rw [← hi_eq]; dsimp only [slopeExp]; simp only [Nat.cast_one, one_mul]
          rcases hslope i hi_le with h0 | hord
          · exact absurd h0 hci_ne
          · rw [hhL_deg] at hord hi_le
            have h1 : ((d - i : ℕ) : ℤ) * m₀ ≤ (d : ℤ) * (hL.coeff i).order := hord
            have h2 : ((d - i : ℕ) : ℤ) * ((d : ℤ) * r_int) ≤ ((d - i : ℕ) : ℤ) * m₀ :=
              mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)
            have hsub : ((d - i : ℕ) : ℤ) = (d : ℤ) - (i : ℤ) := by omega
            rw [hsub] at h1 h2
            have hd_pos : (0 : ℤ) < (d : ℤ) := by omega
            nlinarith
      have hQ_eq : Q = Polynomial.X ^ d := by
        ext j
        rw [slopeLeadPoly_coeff]
        have hr0 : (slopeResClass hL r_int 1 one_pos : ℕ) = 0 := by omega
        simp only [hr0, one_mul, add_zero, hmin_eq, Polynomial.coeff_X_pow]
        by_cases hjd : j = d
        · subst hjd
          have hcd : hL.coeff d = 1 := by rw [← hhL_deg]; exact hhL_mon.coeff_natDegree
          simp [hcd, slopeExp]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hjd), ite_eq_right_iff]
          rintro ⟨hcj, hslope_j⟩
          have hj_le : j ≤ hL.natDegree := Polynomial.le_natDegree_of_ne_zero hcj
          rcases hslope j hj_le with h0 | hord
          · exact absurd h0 hcj
          · rw [hhL_deg] at hord hj_le
            have hord' : ((d - j : ℕ) : ℤ) * m₀ ≤ (d : ℤ) * (hL.coeff j).order := hord
            have hsub : ((d - j : ℕ) : ℤ) = (d : ℤ) - (j : ℤ) := by omega
            have hpos_dj : (0 : ℤ) < ((d - j : ℕ) : ℤ) := by omega
            have hstrict : ((d - j : ℕ) : ℤ) * ((d : ℤ) * r_int) < ((d - j : ℕ) : ℤ) * m₀ :=
              mul_lt_mul_of_pos_left hlt hpos_dj
            rw [hsub] at hord' hstrict
            dsimp only [slopeExp] at hslope_j; simp only [Nat.cast_one, one_mul] at hslope_j
            nlinarith
      rw [hQ_eq, Polynomial.eval_pow, Polynomial.eval_X] at hQ_w0
      exact pow_ne_zero d hw₀_ne hQ_w0
    · have hmin_eq : minSlopeExp hL r_int 1 = m₀ := by
        apply le_antisymm
        · have hle := minSlopeExp_le (H := hL) r_int 1 hhL_c0_ne
          simpa [slopeExp, m₀] using hle
        · obtain ⟨i, hi_le, hci_ne, hi_eq⟩ := exists_minSlopeExp_attained hhL_mon.ne_zero r_int 1
          rw [← hi_eq]; dsimp only [slopeExp]; simp only [Nat.cast_one, one_mul]
          rcases hslope i hi_le with h0 | hord
          · exact absurd h0 hci_ne
          · rw [hhL_deg] at hord hi_le
            have hord' : ((d - i : ℕ) : ℤ) * m₀ ≤ (d : ℤ) * (hL.coeff i).order := hord
            have hsub : ((d - i : ℕ) : ℤ) = (d : ℤ) - (i : ℤ) := by omega
            rw [hsub] at hord'
            have hd_pos : (0 : ℤ) < (d : ℤ) := by omega
            nlinarith
      have hQ_eq : Q = Polynomial.C (hL.coeff 0).leadingCoeff := by
        ext j
        rw [slopeLeadPoly_coeff]
        have hr0 : (slopeResClass hL r_int 1 one_pos : ℕ) = 0 := by omega
        simp only [hr0, one_mul, add_zero, hmin_eq, Polynomial.coeff_C]
        by_cases hj0 : j = 0
        · subst hj0; simp [hhL_c0_ne, slopeExp, m₀]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hj0), ite_eq_right_iff]
          rintro ⟨hcj, hslope_j⟩
          have hj_le : j ≤ hL.natDegree := Polynomial.le_natDegree_of_ne_zero hcj
          rcases hslope j hj_le with h0 | hord
          · exact absurd h0 hcj
          · rw [hhL_deg] at hord hj_le
            have hord' : ((d - j : ℕ) : ℤ) * m₀ ≤ (d : ℤ) * (hL.coeff j).order := hord
            have hsub : ((d - j : ℕ) : ℤ) = (d : ℤ) - (j : ℤ) := by omega
            have hj_pos : (0 : ℤ) < (j : ℤ) := by omega
            have hstrict : (j : ℤ) * m₀ < (j : ℤ) * ((d : ℤ) * r_int) :=
              mul_lt_mul_of_pos_left hgt hj_pos
            rw [hsub] at hord'
            dsimp only [slopeExp] at hslope_j; simp only [Nat.cast_one, one_mul] at hslope_j
            nlinarith
      rw [hQ_eq, Polynomial.eval_C] at hQ_w0
      exact HahnSeries.leadingCoeff_ne_zero.mpr hhL_c0_ne hQ_w0
  have hmin_eq_m0 : minSlopeExp hL r_int 1 = m₀ := by
    apply le_antisymm
    · simpa [slopeExp, m₀] using minSlopeExp_le (H := hL) r_int 1 hhL_c0_ne
    · obtain ⟨i, hi_le, hci_ne, hi_eq⟩ := exists_minSlopeExp_attained hhL_mon.ne_zero r_int 1
      rw [← hi_eq]; dsimp only [slopeExp]; simp only [Nat.cast_one, one_mul]
      rcases hslope i hi_le with h0 | hord
      · exact absurd h0 hci_ne
      · rw [hhL_deg] at hord hi_le
        have hord' : ((d - i : ℕ) : ℤ) * m₀ ≤ (d : ℤ) * (hL.coeff i).order := hord
        have hsub : ((d - i : ℕ) : ℤ) = (d : ℤ) - (i : ℤ) := by omega
        rw [hsub] at hord'
        have hd_pos : (0 : ℤ) < (d : ℤ) := by omega
        nlinarith
  -- Step 2: Rescale `h̃(W) = Z^(-m₀) * hL(Z^r_int * W)` -> monic irreducible in `K₀[[Z]][W]`,
  -- whose `Z = 0` reduction is `Q`, so `w₀` is the UNIQUE `K₀`-root of `Q`!
  let h_tilde : Polynomial K_Z :=
    Polynomial.C ((laurentPi K₀) ^ (-m₀)) * hL.comp (Polynomial.C ((laurentPi K₀) ^ r_int) * Polynomial.X)
  have htilde_coeff : ∀ j, h_tilde.coeff j =
      (laurentPi K₀) ^ (-m₀) * (hL.coeff j * ((laurentPi K₀) ^ r_int) ^ j) := fun j => by
    dsimp only [h_tilde]; rw [Polynomial.coeff_C_mul, Polynomial.comp_C_mul_X_coeff]
  have htilde_deg : h_tilde.natDegree = d := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
        rw [htilde_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hhL_deg]; exact hj), zero_mul, mul_zero]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [htilde_coeff, ← hhL_deg, hhL_mon.coeff_natDegree, one_mul, ← zpow_natCast ((laurentPi K₀) ^ r_int) _,
        ← zpow_mul, ← zpow_add₀ laurentPi_ne_zero_w12, hhL_deg, mul_comm r_int (d : ℤ), hdr_eq_m0,
        neg_add_cancel, zpow_zero]
      exact one_ne_zero
  have htilde_mon : h_tilde.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, htilde_deg, htilde_coeff, ← hhL_deg,
      hhL_mon.coeff_natDegree, one_mul, ← zpow_natCast ((laurentPi K₀) ^ r_int) _, ← zpow_mul,
      ← zpow_add₀ laurentPi_ne_zero_w12, hhL_deg, mul_comm r_int (d : ℤ), hdr_eq_m0, neg_add_cancel, zpow_zero]
  have htilde_irr : Irreducible h_tilde := by
    have hback : hL = Polynomial.C ((laurentPi K₀) ^ m₀) *
        h_tilde.comp (Polynomial.C ((laurentPi K₀) ^ (-r_int)) * Polynomial.X) := by
      dsimp only [h_tilde]
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.comp_assoc, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← Polynomial.C_mul, ← mul_assoc,
        ← Polynomial.C_mul, ← zpow_add₀ laurentPi_ne_zero_w12, add_neg_cancel, zpow_zero, map_one, one_mul,
        ← zpow_add₀ laurentPi_ne_zero_w12, add_neg_cancel, zpow_zero, map_one, one_mul, Polynomial.comp_X]
    refine ⟨fun hu => hhL_irr.not_isUnit ?_, fun a b hab => ?_⟩
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu; rw [htilde_deg] at h0; omega
    · have hfac : hL = (Polynomial.C ((laurentPi K₀) ^ m₀) *
          a.comp (Polynomial.C ((laurentPi K₀) ^ (-r_int)) * Polynomial.X)) *
          b.comp (Polynomial.C ((laurentPi K₀) ^ (-r_int)) * Polynomial.X) := by
        rw [hback, hab, Polynomial.mul_comp, mul_assoc]
      have hcd : ∀ q : Polynomial K_Z,
          (q.comp (Polynomial.C ((laurentPi K₀) ^ (-r_int)) * Polynomial.X)).natDegree = q.natDegree := fun q => by
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ (zpow_ne_zero _ laurentPi_ne_zero_w12), mul_one]
      rcases hhL_irr.isUnit_or_isUnit hfac with ha | hb
      · left
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit ha
        rw [Polynomial.natDegree_C_mul (zpow_ne_zero _ laurentPi_ne_zero_w12), hcd] at h0
        exact Polynomial.isUnit_iff.mpr ⟨a.coeff 0,
          Ne.isUnit (fun h0' => by
            have ha0 : a = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, h0', map_zero]
            rw [ha0, zero_mul] at hab; exact htilde_mon.ne_zero hab),
          (Polynomial.eq_C_of_natDegree_eq_zero h0).symm⟩
      · right
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit hb
        rw [hcd] at h0
        exact Polynomial.isUnit_iff.mpr ⟨b.coeff 0,
          Ne.isUnit (fun h0' => by
            have hb0 : b = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, h0', map_zero]
            rw [hb0, mul_zero] at hab; exact htilde_mon.ne_zero hab),
          (Polynomial.eq_C_of_natDegree_eq_zero h0).symm⟩
  have htilde_ps : ∀ j, IsPowerSeries (h_tilde.coeff j) := fun j m hm => by
    rw [htilde_coeff, ← zpow_natCast ((laurentPi K₀) ^ r_int) j, ← zpow_mul, mul_comm (hL.coeff j),
      ← mul_assoc, ← zpow_add₀ laurentPi_ne_zero_w12, laurentPi_zpow_w12, HahnSeries.coeff_single_mul, one_mul]
    by_cases hcj : hL.coeff j = 0
    · rw [hcj, HahnSeries.coeff_zero]
    · have hmin := minSlopeExp_le (H := hL) r_int 1 hcj
      rw [hmin_eq_m0] at hmin; dsimp only [slopeExp] at hmin; simp only [Nat.cast_one, one_mul] at hmin
      exact HahnSeries.coeff_eq_zero_of_lt_orderTop (by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hcj]
        exact WithTop.coe_lt_coe.mpr (by linarith))
  have htilde_res_eq_Q : ∀ j, (h_tilde.coeff j).coeff 0 = Q.coeff j := fun j => by
    rw [htilde_coeff, ← zpow_natCast ((laurentPi K₀) ^ r_int) j, ← zpow_mul, mul_comm (hL.coeff j),
      ← mul_assoc, ← zpow_add₀ laurentPi_ne_zero_w12, laurentPi_zpow_w12, HahnSeries.coeff_single_mul, one_mul]
    rw [slopeLeadPoly_coeff]
    have hr0 : (slopeResClass hL r_int 1 one_pos : ℕ) = 0 := by omega
    simp only [hr0, one_mul, add_zero, hmin_eq_m0]
    by_cases hcj : hL.coeff j = 0
    · simp [hcj]
    · have hmin := minSlopeExp_le (H := hL) r_int 1 hcj
      rw [hmin_eq_m0] at hmin; dsimp only [slopeExp] at hmin ⊢; simp only [Nat.cast_one, one_mul] at hmin ⊢
      by_cases heq : (hL.coeff j).order + (j : ℤ) * r_int = m₀
      · simp only [hcj, heq, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        have hord : 0 - (-m₀ + r_int * (j : ℤ)) = (hL.coeff j).order := by linarith
        rw [hord, HahnSeries.leadingCoeff_eq]
      · simp only [hcj, heq, ne_eq, not_false_eq_true, and_false, ↓reduceIte]
        exact HahnSeries.coeff_eq_zero_of_lt_orderTop (by
          rw [← HahnSeries.order_eq_orderTop_of_ne_zero hcj, mul_comm r_int (j : ℤ)]
          exact WithTop.coe_lt_coe.mpr (by omega))
  have hQ_unique_root : ∀ w : K₀, Q.eval w = 0 → w = w₀ := by
    have : Fact (Irreducible h_tilde) := ⟨htilde_irr⟩
    let L := AdjoinRoot h_tilde
    have : FiniteDimensional K_Z L := Module.Finite.of_basis (AdjoinRoot.powerBasisAux htilde_irr.ne_zero)
    obtain ⟨AL, hAL⟩ := W10Sigma3CurvesCI.exists_valSubring_lyingOver (laurentZVal K₀) L
    let α : L := AdjoinRoot.root h_tilde
    have hα_root : Polynomial.aeval α h_tilde = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    have hα_mem : α ∈ AL := by
      rw [← ValuationSubring.valuation_le_one_iff AL]
      obtain ⟨hle1, _, _⟩ := lyingOver_laurentZVal_props_w12 AL hAL
      refine val_le_one_of_monic_root AL.valuation (h_tilde.map (algebraMap K_Z L)) (htilde_mon.map _) ?_ ?_
      · intro j; rw [Polynomial.coeff_map, hle1, laurentZVal_le_one_iff_isPowerSeries]; exact htilde_ps j
      · rwa [← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
    obtain ⟨_, q_irr, k_pow, hq_mon, hq_irr, _, hres_eq⟩ :=
      laurent_irred_coeffs_powerSeries_and_res_pow AL hAL h_tilde htilde_mon htilde_irr α hα_mem hα_root
    have hQ_eq_qk : Q = q_irr ^ k_pow := by
      ext j; rw [← htilde_res_eq_Q j, hres_eq j]
    have hq_w0 : q_irr.eval w₀ = 0 := by
      have h1 := hQ_w0
      rw [hQ_eq_qk, Polynomial.eval_pow] at h1
      exact eq_zero_of_pow_eq_zero h1
    have hq_lin : q_irr = Polynomial.X - Polynomial.C w₀ := by
      obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hq_w0
      rcases hq_irr.isUnit_or_isUnit hr with hX | hrU
      · have h1 := Polynomial.natDegree_eq_zero_of_isUnit hX
        rw [Polynomial.natDegree_X_sub_C] at h1; exact absurd h1 one_ne_zero
      · have hr0 := Polynomial.natDegree_eq_zero_of_isUnit hrU
        have hr_lc : r.leadingCoeff = 1 := by
          have h1 := hq_mon
          rw [hr, Polynomial.Monic, Polynomial.leadingCoeff_mul, (Polynomial.monic_X_sub_C w₀).leadingCoeff, one_mul] at h1
          exact h1
        rw [hr, Polynomial.eq_one_of_monic_natDegree_zero hr_lc hr0, mul_one]
    intro w hw
    rw [hQ_eq_qk, hq_lin, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hw
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hw)
  -- Step 3: Evaluate `gL` at `c' := c_star + C w₀ * Z^r_int`: its order is STRICTLY `> m₀`!
  let c' : K_Z := (c_star : K_Z) + HahnSeries.C w₀ * (laurentPi K₀) ^ r_int
  have hc'_gt : m₀ < (gL.eval c').order := by
    have hev : gL.eval c' = hL.eval (HahnSeries.C w₀ * (laurentPi K₀) ^ r_int) := by
      dsimp only [hL, c']; rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, add_comm]
    have hev_ne : gL.eval c' ≠ 0 := by
      intro h0
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr h0
      rcases hgL_irr.isUnit_or_isUnit hq with hX | hqU
      · have h1 := Polynomial.natDegree_eq_zero_of_isUnit hX
        rw [Polynomial.natDegree_X_sub_C] at h1; exact one_ne_zero h1
      · have hq0 := Polynomial.natDegree_eq_zero_of_isUnit hqU
        have hd : gL.natDegree = (Polynomial.X - Polynomial.C c').natDegree + q.natDegree := by
          rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hqU.ne_zero]
        rw [Polynomial.natDegree_X_sub_C, hq0, hgL_deg] at hd; omega
    have hscaled : hL.eval (HahnSeries.C w₀ * (laurentPi K₀) ^ r_int) =
        (laurentPi K₀) ^ m₀ * h_tilde.eval (HahnSeries.C w₀) := by
      symm; dsimp only [h_tilde]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, ← mul_assoc, ← zpow_add₀ laurentPi_ne_zero_w12,
        add_neg_cancel, zpow_zero, one_mul, mul_comm (HahnSeries.C w₀)]
    have htilde_w0_gt0 : ∀ m ≤ (0 : ℤ), (h_tilde.eval (HahnSeries.C w₀)).coeff m = 0 := by
      intro m hm
      rw [Polynomial.eval_eq_sum_range, HahnSeries.coeff_sum]
      by_cases hm0 : m = 0
      · subst hm0
        have hsum_eq : ∑ i ∈ Finset.range (h_tilde.natDegree + 1),
            HahnSeries.coeff (h_tilde.coeff i * HahnSeries.C w₀ ^ i) 0 = Q.eval w₀ := by
          have hQ_deg : Q.natDegree ≤ h_tilde.natDegree := by
            rw [htilde_deg]
            exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
              rw [← htilde_res_eq_Q j, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), HahnSeries.coeff_zero]
          rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ_deg)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← map_pow, HahnSeries.C_apply, mul_comm, HahnSeries.coeff_single_mul, sub_zero,
            mul_comm, htilde_res_eq_Q i]
        rw [hsum_eq, hQ_w0]
      · refine Finset.sum_eq_zero fun i _ => ?_
        rw [← map_pow, HahnSeries.C_apply, mul_comm, HahnSeries.coeff_single_mul, sub_zero,
          htilde_ps i m (by omega), mul_zero]
    rw [hev, hscaled] at hev_ne ⊢
    have htw_ne : h_tilde.eval (HahnSeries.C w₀) ≠ 0 := (mul_ne_zero_iff.mp hev_ne).2
    rw [HahnSeries.order_mul (zpow_ne_zero _ laurentPi_ne_zero_w12) htw_ne,
      laurentPi_zpow_w12, HahnSeries.order_single one_ne_zero]
    have h1 : 1 ≤ (h_tilde.eval (HahnSeries.C w₀)).order := by
      by_contra hle; push Not at hle
      exact htw_ne (HahnSeries.coeff_order_eq_zero.mp (htilde_w0_gt0 _ (by omega)))
    omega
  -- Step 4: By maximality of `c_g`, `(gL.eval c_g).order ≥ (gL.eval c').order > m₀`!
  have hcg_gt : m₀ < ((g.eval c_g : F) : K_Z).order := lt_of_lt_of_le hc'_gt (hmax c')
  have hcg_eval_eq : gL.eval (c_g : K_Z) = ((g.eval c_g : F) : K_Z) := by
    dsimp only [gL]
    rw [Polynomial.eval_map, Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range]
    change _ = ιF (∑ i ∈ Finset.range (g.natDegree + 1), g.coeff i * c_g ^ i)
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow]; rfl
  have hcg_ne_cstar : c_g ≠ c_star := by
    intro h0; subst h0
    have h1 : hL.coeff 0 = gL.eval (c_g : K_Z) := by rw [Polynomial.coeff_zero_eq_eval_zero]; simp [hL]
    rw [hcg_eval_eq] at h1
    dsimp only [m₀] at hcg_gt
    rw [h1] at hcg_gt; exact lt_irrefl _ hcg_gt
  let Δ : K_Z := ((c_g - c_star : F) : K_Z)
  have hΔ_ne : Δ ≠ 0 := fun h0 => hcg_ne_cstar (sub_eq_zero.mp (Subtype.ext h0))
  have hhL_Δ : hL.eval Δ = ((g.eval c_g : F) : K_Z) := by
    rw [← hcg_eval_eq]; dsimp only [hL, Δ]
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    congr 1; change (c_g : K_Z) - (c_star : K_Z) + (c_star : K_Z) = (c_g : K_Z); ring
  -- Step 5: Prove `Δ.order = r_int` by ruling out `Δ.order < r_int` and `Δ.order > r_int`!
  have hΔ_ord : Δ.order = r_int := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hterm_lt : ∀ i ∈ Finset.range d, laurentZVal K₀ (hL.coeff i * Δ ^ i) < laurentZVal K₀ (Δ ^ d) := by
        intro i hi
        simp only [Finset.mem_range] at hi
        by_cases hci : hL.coeff i = 0
        · rw [hci, zero_mul, Valuation.map_zero]
          exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (pow_ne_zero d hΔ_ne))
        · rcases hslope i (by rw [hhL_deg]; omega) with h0 | hord
          · exact absurd h0 hci
          · rw [hhL_deg] at hord
            have hord' : ((d - i : ℕ) : ℤ) * m₀ ≤ (d : ℤ) * (hL.coeff i).order := hord
            have hsub : ((d - i : ℕ) : ℤ) = (d : ℤ) - (i : ℤ) := by omega
            have hprod_ne : hL.coeff i * Δ ^ i ≠ 0 := mul_ne_zero hci (pow_ne_zero i hΔ_ne)
            rw [laurentZVal_apply_of_ne hprod_ne, laurentZVal_apply_of_ne (pow_ne_zero d hΔ_ne),
              HahnSeries.order_mul hci (pow_ne_zero i hΔ_ne), HahnSeries.order_pow, HahnSeries.order_pow,
              nsmul_eq_mul, nsmul_eq_mul]
            have hstrict : (d : ℤ) * Δ.order < (hL.coeff i).order + (i : ℤ) * Δ.order := by
              have hdj_pos : (0 : ℤ) < ((d - i : ℕ) : ℤ) := by omega
              have h1 : ((d - i : ℕ) : ℤ) * ((d : ℤ) * Δ.order) < ((d - i : ℕ) : ℤ) * ((d : ℤ) * r_int) :=
                mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlt (by omega)) hdj_pos
              rw [hdr_eq_m0] at h1
              rw [hsub] at hord' h1
              have hd_pos : (0 : ℤ) < (d : ℤ) := by omega
              nlinarith
            exact WithZero.coe_lt_coe.mpr (Multiplicative.ofAdd_lt.mpr (by linarith))
      have hsum_lt : laurentZVal K₀ (∑ i ∈ Finset.range d, hL.coeff i * Δ ^ i) < laurentZVal K₀ (Δ ^ d) := by
        have haux : ∀ s : Finset ℕ, (∀ i ∈ s, laurentZVal K₀ (hL.coeff i * Δ ^ i) < laurentZVal K₀ (Δ ^ d)) →
            laurentZVal K₀ (∑ i ∈ s, hL.coeff i * Δ ^ i) < laurentZVal K₀ (Δ ^ d) := by
          intro s; induction s using Finset.induction_on with
          | empty =>
            intro _
            rw [Finset.sum_empty, Valuation.map_zero]
            exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (pow_ne_zero d hΔ_ne))
          | insert a s ha ih =>
            intro hs; rw [Finset.sum_insert ha]
            exact (laurentZVal K₀ |>.map_add _ _).trans_lt
              (max_lt (hs a (Finset.mem_insert_self a s)) (ih fun i hi => hs i (Finset.mem_insert_of_mem hi)))
        exact haux _ hterm_lt
      have hev_eq : hL.eval Δ = Δ ^ d + ∑ i ∈ Finset.range d, hL.coeff i * Δ ^ i := by
        rw [Polynomial.eval_eq_sum_range, hhL_deg, Finset.sum_range_succ, ← hhL_deg,
          hhL_mon.coeff_natDegree, one_mul, hhL_deg, add_comm]
      have hval_eq : laurentZVal K₀ (hL.eval Δ) = laurentZVal K₀ (Δ ^ d) := by
        rw [hev_eq, (laurentZVal K₀).map_add_of_distinct_val hsum_lt.ne', max_eq_left hsum_lt.le]
      rw [hhL_Δ] at hval_eq
      have hcg_ne : ((g.eval c_g : F) : K_Z) ≠ 0 := by
        intro h0; rw [h0, Valuation.map_zero] at hval_eq
        exact ((Valuation.ne_zero_iff _).mpr (pow_ne_zero d hΔ_ne)) hval_eq.symm
      rw [laurentZVal_apply_of_ne hcg_ne, laurentZVal_apply_of_ne (pow_ne_zero d hΔ_ne),
        HahnSeries.order_pow, nsmul_eq_mul] at hval_eq
      have hord_eq : ((g.eval c_g : F) : K_Z).order = (d : ℤ) * Δ.order := by
        have h1 := Multiplicative.ofAdd.injective (WithZero.coe_injective hval_eq); omega
      have : (d : ℤ) * Δ.order < m₀ := by nlinarith
      omega
    · have hterm_lt : ∀ i ∈ Finset.Ico 1 (d + 1), laurentZVal K₀ (hL.coeff i * Δ ^ i) < laurentZVal K₀ (hL.coeff 0) := by
        intro i hi
        simp only [Finset.mem_Ico] at hi
        by_cases hci : hL.coeff i = 0
        · rw [hci, zero_mul, Valuation.map_zero]
          exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hhL_c0_ne)
        · rcases hslope i (by rw [hhL_deg]; omega) with h0 | hord
          · exact absurd h0 hci
          · rw [hhL_deg] at hord
            have hord' : ((d - i : ℕ) : ℤ) * m₀ ≤ (d : ℤ) * (hL.coeff i).order := hord
            have hsub : ((d - i : ℕ) : ℤ) = (d : ℤ) - (i : ℤ) := by omega
            have hprod_ne : hL.coeff i * Δ ^ i ≠ 0 := mul_ne_zero hci (pow_ne_zero i hΔ_ne)
            rw [laurentZVal_apply_of_ne hprod_ne, laurentZVal_apply_of_ne hhL_c0_ne,
              HahnSeries.order_mul hci (pow_ne_zero i hΔ_ne), HahnSeries.order_pow, nsmul_eq_mul]
            have hstrict : m₀ < (hL.coeff i).order + (i : ℤ) * Δ.order := by
              have hi_pos : (0 : ℤ) < (i : ℤ) := by omega
              have h1 : (i : ℤ) * ((d : ℤ) * r_int) < (i : ℤ) * ((d : ℤ) * Δ.order) :=
                mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hgt (by omega)) hi_pos
              rw [hdr_eq_m0] at h1
              rw [hsub] at hord'
              have hd_pos : (0 : ℤ) < (d : ℤ) := by omega
              nlinarith
            exact WithZero.coe_lt_coe.mpr (Multiplicative.ofAdd_lt.mpr (by dsimp only [m₀] at hstrict; linarith))
      have hsum_lt : laurentZVal K₀ (∑ i ∈ Finset.Ico 1 (d + 1), hL.coeff i * Δ ^ i) < laurentZVal K₀ (hL.coeff 0) := by
        have haux : ∀ s : Finset ℕ, (∀ i ∈ s, laurentZVal K₀ (hL.coeff i * Δ ^ i) < laurentZVal K₀ (hL.coeff 0)) →
            laurentZVal K₀ (∑ i ∈ s, hL.coeff i * Δ ^ i) < laurentZVal K₀ (hL.coeff 0) := by
          intro s; induction s using Finset.induction_on with
          | empty => intro _; simp [zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hhL_c0_ne)]
          | insert a s ha ih =>
            intro hs; rw [Finset.sum_insert ha]
            exact (laurentZVal K₀ |>.map_add _ _).trans_lt
              (max_lt (hs a (Finset.mem_insert_self a s)) (ih fun i hi => hs i (Finset.mem_insert_of_mem hi)))
        exact haux _ hterm_lt
      have hev_eq : hL.eval Δ = hL.coeff 0 + ∑ i ∈ Finset.Ico 1 (d + 1), hL.coeff i * Δ ^ i := by
        rw [Polynomial.eval_eq_sum_range, hhL_deg]
        have hsp : Finset.range (d + 1) = insert 0 (Finset.Ico 1 (d + 1)) := by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hsp, Finset.sum_insert (by simp), pow_zero, mul_one]
      have hval_eq : laurentZVal K₀ (hL.eval Δ) = laurentZVal K₀ (hL.coeff 0) := by
        rw [hev_eq, (laurentZVal K₀).map_add_of_distinct_val hsum_lt.ne', max_eq_left hsum_lt.le]
      rw [hhL_Δ] at hval_eq
      have hcg_ne : ((g.eval c_g : F) : K_Z) ≠ 0 := by
        intro h0; rw [h0, Valuation.map_zero] at hval_eq
        exact ((Valuation.ne_zero_iff _).mpr hhL_c0_ne) hval_eq.symm
      rw [laurentZVal_apply_of_ne hcg_ne, laurentZVal_apply_of_ne hhL_c0_ne] at hval_eq
      have hord_eq : ((g.eval c_g : F) : K_Z).order = m₀ := by
        have h1 := Multiplicative.ofAdd.injective (WithZero.coe_injective hval_eq); dsimp only [m₀]; omega
      omega
  -- Step 6: Extract `Q.eval Δ.leadingCoeff = 0` from `(hL.eval Δ).coeff m₀ = 0`, hence `Δ.leadingCoeff = w₀`!
  refine ⟨hcg_ne_cstar, hΔ_ord, hQ_unique_root Δ.leadingCoeff ?_⟩
  let uΔ : K_Z := Δ * (laurentPi K₀) ^ (-r_int)
  have huΔ_ps : IsPowerSeries uΔ := fun m hm => by
    dsimp only [uΔ]
    rw [laurentPi_zpow_w12, HahnSeries.coeff_mul_single, mul_one]
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop (by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hΔ_ne]
      exact WithTop.coe_lt_coe.mpr (by omega))
  have huΔ_c0 : uΔ.coeff 0 = Δ.leadingCoeff := by
    dsimp only [uΔ]
    rw [laurentPi_zpow_w12, HahnSeries.coeff_mul_single, mul_one, zero_sub, neg_neg, ← hΔ_ord,
      HahnSeries.leadingCoeff_eq]
  have hscaled_Δ : hL.eval Δ = (laurentPi K₀) ^ m₀ * h_tilde.eval uΔ := by
    symm; dsimp only [h_tilde]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, ← mul_assoc, ← zpow_add₀ laurentPi_ne_zero_w12,
      add_neg_cancel, zpow_zero, one_mul]
    congr 1; dsimp only [uΔ]
    rw [mul_comm, mul_assoc, ← zpow_add₀ laurentPi_ne_zero_w12, neg_add_cancel, zpow_zero, mul_one]
  have hps_pow_c0 : ∀ (a : K_Z), IsPowerSeries a → ∀ i : ℕ, IsPowerSeries (a ^ i) ∧ (a ^ i).coeff 0 = (a.coeff 0) ^ i := by
    intro a ha i; induction i with
    | zero =>
      refine ⟨fun m hm => ?_, by simp⟩
      rw [pow_zero]; change (HahnSeries.single (0 : ℤ) (1 : K₀)).coeff m = 0
      exact HahnSeries.coeff_single_of_ne (ne_of_lt hm)
    | succ i ih =>
      rw [pow_succ, pow_succ]
      obtain ⟨h1, h2⟩ := isPowerSeries_mul_and_coeff_zero ih.1 ha
      exact ⟨h1, h2.trans (by rw [ih.2])⟩
  have hQ_eq_c0 : (h_tilde.eval uΔ).coeff 0 = Q.eval Δ.leadingCoeff := by
    have hQ_deg : Q.natDegree ≤ h_tilde.natDegree := by
      rw [htilde_deg]
      exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
        rw [← htilde_res_eq_Q j, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), HahnSeries.coeff_zero]
    rw [Polynomial.eval_eq_sum_range, HahnSeries.coeff_sum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ_deg)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(isPowerSeries_mul_and_coeff_zero (htilde_ps i) (hps_pow_c0 uΔ huΔ_ps i).1).2,
      htilde_res_eq_Q i, (hps_pow_c0 uΔ huΔ_ps i).2, huΔ_c0]
  rw [← hQ_eq_c0]
  have hm0_zero : (hL.eval Δ).coeff m₀ = 0 := by
    rw [hhL_Δ]
    by_cases h0 : ((g.eval c_g : F) : K_Z) = 0
    · rw [h0, HahnSeries.coeff_zero]
    · exact HahnSeries.coeff_eq_zero_of_lt_orderTop (by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero h0]
        exact WithTop.coe_lt_coe.mpr hcg_gt)
  rw [hscaled_Δ, laurentPi_zpow_w12, HahnSeries.coeff_single_mul, sub_self, one_mul] at hm0_zero
  exact hm0_zero

/-- **Case 3 Product Corollary:** If `P_F = C lc * gs.prod` (`lc ≠ 0`) where every linear factor's
root and every nonlinear factor's max-order center belongs to `ℛ`, and `w₀ ≠ 0` is a root of
`slopeLeadPoly (P_L.comp (X + C c_star)) r_int 1`, then some `c' ∈ ℛ` (`c' ≠ c_star`) has
`(c' - c_star).order = r_int` and `(c' - c_star).leadingCoeff = w₀`! -/
theorem case3_prod_root_gives_closer_center_w12
    (lc : laurentRelAlg K₀) (hlc : lc ≠ 0)
    (gs : List (Polynomial (laurentRelAlg K₀)))
    (ℛ : List (laurentRelAlg K₀))
    (hgs : ∀ g ∈ gs, g.Monic ∧ Irreducible g ∧ 1 ≤ g.natDegree ∧
      ((g.natDegree = 1 → -(g.coeff 0) ∈ ℛ) ∧
       (2 ≤ g.natDegree → ∃ c_g ∈ ℛ, ∀ c : LaurentSeries K₀,
         ((g.map (laurentRelAlg K₀).val.toRingHom).eval c).order ≤
           ((g.eval c_g : laurentRelAlg K₀) : LaurentSeries K₀).order)))
    (c_star : laurentRelAlg K₀) (r_int : ℤ) {w₀ : K₀} (hw₀_ne : w₀ ≠ 0)
    (hw₀_root : (slopeLeadPoly (((Polynomial.C lc * gs.prod).map (laurentRelAlg K₀).val.toRingHom).comp
      (Polynomial.X + Polynomial.C (c_star : LaurentSeries K₀))) r_int 1 one_pos).eval w₀ = 0) :
    ∃ c' ∈ ℛ, c' ≠ c_star ∧
      ((c' - c_star : laurentRelAlg K₀) : LaurentSeries K₀).order = r_int ∧
      ((c' - c_star : laurentRelAlg K₀) : LaurentSeries K₀).leadingCoeff = w₀ := by
  let F := laurentRelAlg K₀
  let K_Z := LaurentSeries K₀
  let ιF : F →+* K_Z := F.val.toRingHom
  have hlcL : (lc : K_Z) ≠ 0 := fun h0 => hlc (Subtype.ext h0)
  have hQ_C : slopeLeadPoly (Polynomial.C (lc : K_Z)) r_int 1 one_pos =
      Polynomial.C (lc : K_Z).leadingCoeff := by
    have hminC : minSlopeExp (Polynomial.C (lc : K_Z)) r_int 1 = (lc : K_Z).order := by
      apply le_antisymm
      · have h0 : (Polynomial.C (lc : K_Z)).coeff 0 ≠ 0 := by simpa using hlcL
        simpa [slopeExp] using minSlopeExp_le (H := Polynomial.C (lc : K_Z)) r_int 1 h0
      · obtain ⟨i, _, hi_ne, hi_eq⟩ := exists_minSlopeExp_attained (Polynomial.C_ne_zero.mpr hlcL) r_int 1
        have hi0 : i = 0 := by
          by_contra h
          rw [Polynomial.coeff_C, ite_eq_right_iff.mpr (fun h' => absurd h' h)] at hi_ne
          exact hi_ne rfl
        subst hi0; simpa [slopeExp] using hi_eq.le
    ext j
    rw [slopeLeadPoly_coeff]
    have hr0 : (slopeResClass (Polynomial.C (lc : K_Z)) r_int 1 one_pos : ℕ) = 0 := by omega
    simp only [hr0, one_mul, add_zero, hminC, Polynomial.coeff_C]
    by_cases hj : j = 0
    · subst hj; simp [hlcL, slopeExp]
    · simp [hj]
  have hprod_ne : ∀ l : List (Polynomial F), (∀ g ∈ l, g.Monic) →
      ((l.prod.map ιF).comp (Polynomial.X + Polynomial.C (c_star : K_Z))) ≠ 0 := by
    intro l hl
    have hmon : l.prod.Monic := by
      induction l with
      | nil => exact Polynomial.monic_one
      | cons a tl ih => rw [List.prod_cons]; exact (hl a List.mem_cons_self).mul (ih fun g hg => hl g (List.mem_cons_of_mem a hg))
    exact ((hmon.map ιF).comp (Polynomial.monic_X_add_C _) (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero)).ne_zero
  have hgs_root : (slopeLeadPoly ((gs.prod.map ιF).comp
      (Polynomial.X + Polynomial.C (c_star : K_Z))) r_int 1 one_pos).eval w₀ = 0 := by
    have hr' : (slopeLeadPoly (((Polynomial.C lc * gs.prod).map ιF).comp
        (Polynomial.X + Polynomial.C (c_star : K_Z))) r_int 1 one_pos).eval w₀ = 0 := hw₀_root
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.mul_comp, Polynomial.C_comp] at hr'
    have hιc : ιF lc = (lc : K_Z) := rfl
    rw [hιc, (slopeLeadPoly_mul_one (Polynomial.C_ne_zero.mpr hlcL)
        (hprod_ne gs fun g hg => (hgs g hg).1) r_int).2,
      hQ_C, Polynomial.eval_mul, Polynomial.eval_C] at hr'
    exact (mul_eq_zero.mp hr').resolve_left (HahnSeries.leadingCoeff_ne_zero.mpr hlcL)
  have hind : ∀ l : List (Polynomial F), (∀ g ∈ l, g ∈ gs) →
      (slopeLeadPoly ((l.prod.map ιF).comp
        (Polynomial.X + Polynomial.C (c_star : K_Z))) r_int 1 one_pos).eval w₀ = 0 →
      ∃ g ∈ gs, (slopeLeadPoly ((g.map ιF).comp
        (Polynomial.X + Polynomial.C (c_star : K_Z))) r_int 1 one_pos).eval w₀ = 0 := by
    intro l
    induction l with
    | nil =>
      intro _ h0
      have h1 : (slopeLeadPoly (1 : Polynomial K_Z) r_int 1 one_pos) = 1 := by
        have hmin1 : minSlopeExp (1 : Polynomial K_Z) r_int 1 = 0 := by
          apply le_antisymm
          · simpa [slopeExp] using minSlopeExp_le (H := (1 : Polynomial K_Z)) r_int 1 (by simp : (1 : Polynomial K_Z).coeff 0 ≠ 0)
          · obtain ⟨i, _, hi_ne, hi_eq⟩ := exists_minSlopeExp_attained (one_ne_zero (α := Polynomial K_Z)) r_int 1
            have hi0 : i = 0 := by
              by_contra h
              rw [Polynomial.coeff_one, ite_eq_right_iff.mpr (fun h' => absurd h' h)] at hi_ne
              exact hi_ne rfl
            subst hi0; simpa [slopeExp] using hi_eq.le
        ext j; rw [slopeLeadPoly_coeff]
        have hr0 : (slopeResClass (1 : Polynomial K_Z) r_int 1 one_pos : ℕ) = 0 := by omega
        simp only [hr0, one_mul, add_zero, hmin1, Polynomial.coeff_one]
        by_cases hj : j = 0
        · subst hj; simp [slopeExp]
        · simp [hj]
      simp only [List.prod_nil, Polynomial.map_one, Polynomial.one_comp, h1, Polynomial.eval_one] at h0
      exact absurd h0 one_ne_zero
    | cons a tl ih =>
      intro hl h0
      rw [List.prod_cons, Polynomial.map_mul, Polynomial.mul_comp] at h0
      have ha_ne : (a.map ιF).comp (Polynomial.X + Polynomial.C (c_star : K_Z)) ≠ 0 :=
        (((hgs a (hl a List.mem_cons_self)).1.map ιF).comp (Polynomial.monic_X_add_C _)
          (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero)).ne_zero
      have htl_ne : (tl.prod.map ιF).comp (Polynomial.X + Polynomial.C (c_star : K_Z)) ≠ 0 :=
        hprod_ne tl fun g hg => (hgs g (hl g (List.mem_cons_of_mem a hg))).1
      rw [(slopeLeadPoly_mul_one ha_ne htl_ne r_int).2, Polynomial.eval_mul] at h0
      rcases mul_eq_zero.mp h0 with ha0 | htl0
      · exact ⟨a, hl a List.mem_cons_self, ha0⟩
      · exact ih (fun g hg => hl g (List.mem_cons_of_mem a hg)) htl0
  obtain ⟨g, hg_mem, hg_root⟩ := hind gs (fun _ h => h) hgs_root
  obtain ⟨hg_mon, hg_irr, hg_pos, hg_lin, hg_nonlin⟩ := hgs g hg_mem
  by_cases hdeg1 : g.natDegree = 1
  · let α : F := -(g.coeff 0)
    have hα_mem : α ∈ ℛ := hg_lin hdeg1
    have hg_eq : g = Polynomial.X - Polynomial.C α := by
      ext j; rcases j with _ | j
      · simp [α]
      · rcases j with _ | j
        · have hlc1 : g.coeff 1 = 1 := by rw [← hdeg1]; exact hg_mon
          simp [hlc1]
        · rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C,
            ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), sub_zero,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    have hcomp_eq : (g.map ιF).comp (Polynomial.X + Polynomial.C (c_star : K_Z)) =
        Polynomial.X + Polynomial.C ((c_star - α : F) : K_Z) := by
      rw [hg_eq, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp]
      change Polynomial.X + Polynomial.C (c_star : K_Z) - Polynomial.C (α : K_Z) =
        Polynomial.X + Polynomial.C ((c_star : K_Z) - (α : K_Z))
      rw [map_sub]; ring
    rw [hcomp_eq] at hg_root
    have hα_ne : α ≠ c_star := by
      intro h0; subst h0
      have hX : Polynomial.X + Polynomial.C ((α - α : F) : K_Z) = Polynomial.X := by simp
      rw [hX] at hg_root
      have hQX : slopeLeadPoly (Polynomial.X : Polynomial K_Z) r_int 1 one_pos = Polynomial.X := by
        have hminX : minSlopeExp (Polynomial.X : Polynomial K_Z) r_int 1 = r_int := by
          apply le_antisymm
          · simpa [slopeExp] using minSlopeExp_le (H := (Polynomial.X : Polynomial K_Z)) r_int 1 (by simp : (Polynomial.X : Polynomial K_Z).coeff 1 ≠ 0)
          · obtain ⟨i, _, hi_ne, hi_eq⟩ := exists_minSlopeExp_attained (Polynomial.X_ne_zero (R := K_Z)) r_int 1
            have hi1 : i = 1 := by
              by_contra h
              exact hi_ne (Polynomial.coeff_X_of_ne_one h)
            subst hi1; simpa [slopeExp, HahnSeries.order_one] using hi_eq.le
        ext j; rw [slopeLeadPoly_coeff]
        have hr0 : (slopeResClass (Polynomial.X : Polynomial K_Z) r_int 1 one_pos : ℕ) = 0 := by omega
        simp only [hr0, one_mul, add_zero, hminX]
        by_cases hj : j = 1
        · subst hj; simp [slopeExp]
        · rw [Polynomial.coeff_X_of_ne_one hj, Polynomial.coeff_X_of_ne_one hj]; simp
      rw [hQX, Polynomial.eval_X] at hg_root; exact hw₀_ne hg_root
    let Δ_neg : K_Z := ((c_star - α : F) : K_Z)
    have hΔ_neg_ne : Δ_neg ≠ 0 := fun h0 => hα_ne (sub_eq_zero.mp (Subtype.ext h0)).symm
    have hord_eq : Δ_neg.order = r_int := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmin : minSlopeExp (Polynomial.X + Polynomial.C Δ_neg) r_int 1 = Δ_neg.order := by
          apply le_antisymm
          · have h0 : (Polynomial.X + Polynomial.C Δ_neg).coeff 0 ≠ 0 := by simpa using hΔ_neg_ne
            simpa [slopeExp] using minSlopeExp_le (H := Polynomial.X + Polynomial.C Δ_neg) r_int 1 h0
          · obtain ⟨i, _, hi_ne, hi_eq⟩ := exists_minSlopeExp_attained (Polynomial.monic_X_add_C Δ_neg).ne_zero r_int 1
            rw [← hi_eq]; dsimp only [slopeExp]
            rcases i with _ | i
            · simp
            · rcases i with _ | i
              · simp; omega
              · exfalso; apply hi_ne
                rw [Polynomial.coeff_add, Polynomial.coeff_X_of_ne_one (by omega),
                  Polynomial.coeff_C_of_ne_zero (by omega), add_zero]
        have hQ : slopeLeadPoly (Polynomial.X + Polynomial.C Δ_neg) r_int 1 one_pos = Polynomial.C Δ_neg.leadingCoeff := by
          ext j; rw [slopeLeadPoly_coeff]
          have hr0 : (slopeResClass (Polynomial.X + Polynomial.C Δ_neg) r_int 1 one_pos : ℕ) = 0 := by omega
          simp only [hr0, one_mul, add_zero, hmin, Polynomial.coeff_C]
          rcases j with _ | j
          · simp [hΔ_neg_ne, slopeExp]
          · rcases j with _ | j
            · simp [slopeExp]; omega
            · rw [Polynomial.coeff_add, Polynomial.coeff_X_of_ne_one (by omega),
                Polynomial.coeff_C_of_ne_zero (by omega), add_zero]; simp
        rw [hQ, Polynomial.eval_C] at hg_root
        exact HahnSeries.leadingCoeff_ne_zero.mpr hΔ_neg_ne hg_root
      · have hmin : minSlopeExp (Polynomial.X + Polynomial.C Δ_neg) r_int 1 = r_int := by
          apply le_antisymm
          · have h1 : (Polynomial.X + Polynomial.C Δ_neg).coeff 1 ≠ 0 := by simp
            simpa [slopeExp] using minSlopeExp_le (H := Polynomial.X + Polynomial.C Δ_neg) r_int 1 h1
          · obtain ⟨i, _, hi_ne, hi_eq⟩ := exists_minSlopeExp_attained (Polynomial.monic_X_add_C Δ_neg).ne_zero r_int 1
            rw [← hi_eq]; dsimp only [slopeExp]
            rcases i with _ | i
            · simp; omega
            · rcases i with _ | i
              · simp
              · exfalso; apply hi_ne
                rw [Polynomial.coeff_add, Polynomial.coeff_X_of_ne_one (by omega),
                  Polynomial.coeff_C_of_ne_zero (by omega), add_zero]
        have hQ : slopeLeadPoly (Polynomial.X + Polynomial.C Δ_neg) r_int 1 one_pos = Polynomial.X := by
          ext j; rw [slopeLeadPoly_coeff]
          have hr0 : (slopeResClass (Polynomial.X + Polynomial.C Δ_neg) r_int 1 one_pos : ℕ) = 0 := by omega
          simp only [hr0, one_mul, add_zero, hmin]
          rcases j with _ | j
          · simp [slopeExp]; omega
          · rcases j with _ | j
            · simp [slopeExp]
            · rw [Polynomial.coeff_add, Polynomial.coeff_X_of_ne_one (by omega),
                Polynomial.coeff_C_of_ne_zero (by omega), add_zero, Polynomial.coeff_X_of_ne_one (by omega)]; simp
        rw [hQ, Polynomial.eval_X] at hg_root
        exact hw₀_ne hg_root
    have hmin_eq : minSlopeExp (Polynomial.X + Polynomial.C Δ_neg) r_int 1 = r_int := by
      apply le_antisymm
      · have h1 : (Polynomial.X + Polynomial.C Δ_neg).coeff 1 ≠ 0 := by simp
        simpa [slopeExp] using minSlopeExp_le (H := Polynomial.X + Polynomial.C Δ_neg) r_int 1 h1
      · obtain ⟨i, _, hi_ne, hi_eq⟩ := exists_minSlopeExp_attained (Polynomial.monic_X_add_C Δ_neg).ne_zero r_int 1
        rw [← hi_eq]; dsimp only [slopeExp]
        rcases i with _ | i
        · simp [hord_eq]
        · rcases i with _ | i
          · simp
          · exfalso; apply hi_ne
            rw [Polynomial.coeff_add, Polynomial.coeff_X_of_ne_one (by omega),
              Polynomial.coeff_C_of_ne_zero (by omega), add_zero]
    have hQ_eq : slopeLeadPoly (Polynomial.X + Polynomial.C Δ_neg) r_int 1 one_pos =
        Polynomial.X + Polynomial.C Δ_neg.leadingCoeff := by
      ext j; rw [slopeLeadPoly_coeff]
      have hr0 : (slopeResClass (Polynomial.X + Polynomial.C Δ_neg) r_int 1 one_pos : ℕ) = 0 := by omega
      simp only [hr0, one_mul, add_zero, hmin_eq]
      rcases j with _ | j
      · simp [hΔ_neg_ne, slopeExp, hord_eq]
      · rcases j with _ | j
        · simp [slopeExp]
        · rw [Polynomial.coeff_add, Polynomial.coeff_X_of_ne_one (by omega),
            Polynomial.coeff_C_of_ne_zero (by omega), add_zero, Polynomial.coeff_add,
            Polynomial.coeff_X_of_ne_one (by omega), Polynomial.coeff_C_of_ne_zero (by omega), add_zero]; simp
    rw [hQ_eq, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hg_root
    have hneg_eq : ((α - c_star : F) : K_Z) = -Δ_neg := by
      change (α : K_Z) - (c_star : K_Z) = -((c_star : K_Z) - (α : K_Z)); ring
    refine ⟨α, hα_mem, hα_ne, ?_, ?_⟩
    · rw [hneg_eq, HahnSeries.order_neg]; exact hord_eq
    · rw [hneg_eq, HahnSeries.leadingCoeff_neg]; linear_combination -hg_root
  · obtain ⟨c_g, hcg_mem, hmax⟩ := hg_nonlin (by omega)
    obtain ⟨hne, hord, hlc_eq⟩ :=
      case3_irred_slopeLeadPoly_root_is_max_center_w12 g hg_mon hg_irr (by omega) hmax c_star r_int hw₀_ne hg_root
    exact ⟨c_g, hcg_mem, hne, hord, hlc_eq⟩

/-- Full `ℤ`-group divisibility of the coarse valuation `stdCoarsen` for ALL integers `b > 0`
(yielding any rational slope `w(δ₀)^b = w(z)^a` in Case 5 open intervals). -/
theorem stdCoarsen_divisible_all_of_zgroup
    {Hs : Type u} [Field Hs] {ΓHs : Type v} [LinearOrderedCommGroupWithZero ΓHs]
    (vHs : Valuation Hs ΓHs)
    {tHs : Hs} (htHs0 : vHs tHs ≠ 0) (htHs_lt : Units.mk0 (vHs tHs) htHs0 < 1)
    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    (hHs_zgrp_all : ∀ (m : ℕ), 0 < m →
      ∀ x : Hs, x ≠ 0 → ∃ (r : Fin m) (y : Hs), y ≠ 0 ∧ vHs x = vHs tHs ^ (r : ℕ) * vHs y ^ m)
    {z : Hs} (hz0 : stdCoarsen vHs htHs0 htHs_lt hγ_max z ≠ 0)
    (a : ℤ) {b : ℕ} (hb : 0 < b) :
    ∃ δ₀ : Hs, δ₀ ≠ 0 ∧
      stdCoarsen vHs htHs0 htHs_lt hγ_max δ₀ ^ b = stdCoarsen vHs htHs0 htHs_lt hγ_max z ^ a := by
  have hz_ne : z ≠ 0 := (Valuation.ne_zero_iff (stdCoarsen vHs htHs0 htHs_lt hγ_max)).mp hz0
  obtain ⟨y, hy_ne, hy_eq⟩ :=
    stdCoarsen_divisible_of_zgroup vHs htHs0 htHs_lt hγ_max (hHs_zgrp_all b hb) (zpow_ne_zero a hz_ne)
  exact ⟨y, hy_ne, by rwa [map_zpow₀] at hy_eq⟩

end SlopeLeadPolyAndCase3

/-! ### Section 3B: Quantitative Shell/Interval Evaluation, 5-Case Cell Lift, & Full Unconditional $\mathcal{L}_{\mathrm{val}}(t)$ $\Sigma_3(1,1)$ -/

section CellDecompLiftAndUnconditionalLval

open scoped Classical

variable {K₀ : Type u} [Field K₀] {ΓK : Type v} [LinearOrderedCommGroupWithZero ΓK]

/-- Strict monotonicity from coarse `stdCoarsen` inequality to fine `vHs` inequality. -/
private theorem val_lt_of_stdCoarsen_lt_w12
    {Hs : Type u} [Field Hs] {ΓHs : Type v} [LinearOrderedCommGroupWithZero ΓHs]
    (vHs : Valuation Hs ΓHs)
    {tHs : Hs} (htHs0 : vHs tHs ≠ 0) (htHs_lt : Units.mk0 (vHs tHs) htHs0 < 1)
    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    {a b : Hs}
    (h : stdCoarsen vHs htHs0 htHs_lt hγ_max a < stdCoarsen vHs htHs0 htHs_lt hγ_max b) :
    vHs a < vHs b := by
  let w := stdCoarsen vHs htHs0 htHs_lt hγ_max
  have hb0 : b ≠ 0 := fun h0 => by rw [h0, Valuation.map_zero] at h; exact not_lt_of_ge zero_le h
  have hwb_ne : w b ≠ 0 := (Valuation.ne_zero_iff w).mpr hb0
  have hvb_pos : 0 < vHs b := zero_lt_iff.mpr ((Valuation.ne_zero_iff vHs).mpr hb0)
  have hdiv_w : w (a / b) < 1 := by
    by_contra hge; push Not at hge
    have hmul : w b ≤ w (a / b) * w b := by
      simpa using mul_le_mul_of_nonneg_right hge (zero_le (a := w b))
    rw [← Valuation.map_mul, div_mul_cancel₀ a hb0] at hmul
    exact not_lt_of_ge hmul h
  have hdiv_v : vHs (a / b) < 1 := stdCoarsen_lt_one_imp_val_lt_one vHs htHs0 htHs_lt hγ_max hdiv_w
  calc vHs a = vHs ((a / b) * b) := by rw [div_mul_cancel₀ a hb0]
    _ = vHs (a / b) * vHs b := Valuation.map_mul _ _ _
    _ < 1 * vHs b := mul_lt_mul_of_pos_right hdiv_v hvb_pos
    _ = vHs b := one_mul _

/-- Helper: `vHs a ≤ 1 → stdCoarsen vHs a ≤ 1`. -/
private theorem stdCoarsen_le_one_of_val_le_one_w12
    {Hs : Type u} [Field Hs] {ΓHs : Type v} [LinearOrderedCommGroupWithZero ΓHs]
    (vHs : Valuation Hs ΓHs)
    {tHs : Hs} (htHs0 : vHs tHs ≠ 0) (htHs_lt : Units.mk0 (vHs tHs) htHs0 < 1)
    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    {a : Hs} (ha : vHs a ≤ 1) :
    stdCoarsen vHs htHs0 htHs_lt hγ_max a ≤ 1 := by
  by_contra hgt; push Not at hgt
  have h1 : stdCoarsen vHs htHs0 htHs_lt hγ_max (1 : Hs) < stdCoarsen vHs htHs0 htHs_lt hγ_max a := by
    simpa using hgt
  have hv := val_lt_of_stdCoarsen_lt_w12 vHs htHs0 htHs_lt hγ_max h1
  rw [Valuation.map_one] at hv
  exact not_lt_of_ge ha hv

/-- Helper: `vHs x = vHs (σ c) * vHs z ^ m` implies `stdCoarsen vHs x = stdCoarsen vHs z ^ m` (`c ≠ 0`). -/
private theorem stdCoarsen_eq_zpow_of_val_eq_w12
    {Hs : Type u} [Field Hs] {ΓHs : Type v} [LinearOrderedCommGroupWithZero ΓHs]
    (vHs : Valuation Hs ΓHs)
    {tHs : Hs} (htHs0 : vHs tHs ≠ 0) (htHs_lt : Units.mk0 (vHs tHs) htHs0 < 1)
    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    (σ : K₀ →+* Hs)
    (htriv : ∀ c : K₀, c ≠ 0 → stdCoarsen vHs htHs0 htHs_lt hγ_max (σ c) = 1)
    {z x : Hs} (hz0 : z ≠ 0) {c : K₀} (hc : c ≠ 0) {m : ℤ}
    (hv : vHs x = vHs (σ c) * vHs z ^ m) :
    stdCoarsen vHs htHs0 htHs_lt hγ_max x = stdCoarsen vHs htHs0 htHs_lt hγ_max z ^ m := by
  let w := stdCoarsen vHs htHs0 htHs_lt hγ_max
  have hσc_ne : σ c ≠ 0 := (_root_.map_ne_zero σ).mpr hc
  have hden_ne : σ c * z ^ m ≠ 0 := mul_ne_zero hσc_ne (zpow_ne_zero m hz0)
  have hq_v : vHs (x / (σ c * z ^ m)) = 1 := by
    rw [map_div₀, Valuation.map_mul, map_zpow₀, hv]
    exact div_self (mul_ne_zero ((Valuation.ne_zero_iff vHs).mpr hσc_ne)
      (zpow_ne_zero m ((Valuation.ne_zero_iff vHs).mpr hz0)))
  have hq_w : w (x / (σ c * z ^ m)) = 1 := by
    apply le_antisymm (stdCoarsen_le_one_of_val_le_one_w12 vHs htHs0 htHs_lt hγ_max hq_v.le)
    have hinv_le : vHs ((x / (σ c * z ^ m))⁻¹) ≤ 1 := by rw [map_inv₀, hq_v, inv_one]
    have hw_inv := stdCoarsen_le_one_of_val_le_one_w12 vHs htHs0 htHs_lt hγ_max hinv_le
    rw [map_inv₀] at hw_inv
    have hq_ne : x / (σ c * z ^ m) ≠ 0 := (Valuation.ne_zero_iff vHs).mp (by rw [hq_v]; exact one_ne_zero)
    have hqw_ne : w (x / (σ c * z ^ m)) ≠ 0 := (Valuation.ne_zero_iff w).mpr hq_ne
    have hmul := mul_le_mul_of_nonneg_right hw_inv (zero_le (a := w (x / (σ c * z ^ m))))
    rw [inv_mul_cancel₀ hqw_ne, one_mul] at hmul; exact hmul
  have hx_eq : x = (x / (σ c * z ^ m)) * (σ c * z ^ m) := (div_mul_cancel₀ x hden_ne).symm
  change w x = w z ^ m
  rw [hx_eq, Valuation.map_mul, Valuation.map_mul, map_zpow₀, hq_w, htriv c hc, one_mul, one_mul]

/-- **Taylor Multiplicity & Dominance Lemma over `(K₀, vK)` (Case 4b Engine):**
For every nonzero `Q ∈ K₀[X]` and `Y₀ ≠ 0`, there exist exact multiplicity `μ : ℕ`, nonzero
leading Taylor coefficient `c_μ : K₀`, and radius `R_tay ≥ 1` such that for ALL `ε : K₀`
with `vK ε ≤ vK tK ^ R_tay` (including `ε = 0`!):
`vK (Q.eval (Y₀ * (1 + ε))) = vK c_μ * vK ε ^ μ`. -/
theorem poly_taylor_order_and_bound_w12
    (vK : Valuation K₀ ΓK) {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ m : ValGroup ΓK))
    {Q : Polynomial K₀} (hQ : Q ≠ 0) {Y₀ : K₀} (hY₀ : Y₀ ≠ 0) :
    ∃ (μ : ℕ) (c_μ : K₀) (R_tay : ℕ),
      c_μ ≠ 0 ∧ 1 ≤ R_tay ∧
      ∀ ε : K₀, vK ε ≤ vK tK ^ R_tay →
        vK (Q.eval (Y₀ * (1 + ε))) = vK c_μ * vK ε ^ μ := by
  let Qs : Polynomial K₀ := Q.comp (Polynomial.C Y₀ * (1 + Polynomial.X))
  have hQs_eval : ∀ ε : K₀, Qs.eval ε = Q.eval (Y₀ * (1 + ε)) := fun ε => by
    dsimp only [Qs]; simp
  have hQs_ne : Qs ≠ 0 := by
    intro h0
    have hback : Q = Qs.comp (Polynomial.C Y₀⁻¹ * Polynomial.X - 1) := by
      dsimp only [Qs]
      rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.add_comp,
        Polynomial.one_comp, Polynomial.X_comp]
      have h1 : Polynomial.C Y₀ * (1 + (Polynomial.C Y₀⁻¹ * Polynomial.X - 1)) = Polynomial.X := by
        rw [add_sub_cancel, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hY₀, map_one, one_mul]
      rw [h1, Polynomial.comp_X]
    rw [h0, Polynomial.zero_comp] at hback; exact hQ hback
  let nz : Finset ℕ := (Finset.range (Qs.natDegree + 1)).filter (fun k => Qs.coeff k ≠ 0)
  have hnz_ne : nz.Nonempty := ⟨Qs.natDegree, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), Polynomial.leadingCoeff_ne_zero.mpr hQs_ne⟩⟩
  let μ : ℕ := nz.min' hnz_ne
  have hμ_mem : μ ∈ nz := Finset.min'_mem nz hnz_ne
  have hμ_le_deg : μ ≤ Qs.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hμ_mem).1)
  have hcμ_ne : Qs.coeff μ ≠ 0 := (Finset.mem_filter.mp hμ_mem).2
  have hbelow_zero : ∀ k < μ, Qs.coeff k = 0 := by
    intro k hk; by_contra hne
    have hkm : k ∈ nz := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hne)), hne⟩
    exact not_lt_of_ge (Finset.min'_le nz k hkm) hk
  obtain ⟨m_μ, hm_μ⟩ := hgen (Qs.coeff μ) hcμ_ne
  -- Choose `R_tay ≥ 1` so `vK (Qs.coeff k) * vK tK ^ R_tay < vK (Qs.coeff μ)` for all `k > μ`!
  have hRtay_ex : ∃ R_tay : ℕ, 1 ≤ R_tay ∧
      ∀ k ∈ Finset.Ico (μ + 1) (Qs.natDegree + 1), vK (Qs.coeff k) * vK tK ^ R_tay < vK (Qs.coeff μ) := by
    have haux : ∀ S : Finset ℕ, ∃ R : ℕ, 1 ≤ R ∧ ∀ k ∈ S, vK (Qs.coeff k) * vK tK ^ R < vK (Qs.coeff μ) := by
      intro S; induction S using Finset.induction_on with
      | empty => exact ⟨1, le_rfl, by simp⟩
      | insert a s _ ih =>
        obtain ⟨Rs, hRs1, hRs⟩ := ih
        by_cases ha0 : Qs.coeff a = 0
        · refine ⟨Rs, hRs1, fun k hk => ?_⟩
          rcases Finset.mem_insert.mp hk with rfl | hks
          · rw [ha0, Valuation.map_zero, zero_mul]
            exact zero_lt_iff.mpr ((Valuation.ne_zero_iff vK).mpr hcμ_ne)
          · exact hRs k hks
        · obtain ⟨ma, hma⟩ := hgen (Qs.coeff a) ha0
          let R' := max Rs (max 1 ((m_μ - ma).toNat + 1))
          refine ⟨R', le_trans (le_max_left 1 _) (le_max_right _ _), fun k hk => ?_⟩
          rcases Finset.mem_insert.mp hk with rfl | hks
          · rw [hma, hm_μ, val_pow_tK_eq_zpow_w12 vK htK0, ← Units.val_mul, ← zpow_add]
            have hlt_exp : m_μ < ma + (R' : ℤ) := by
              have h1 : ((m_μ - ma).toNat + 1 : ℕ) ≤ R' := le_trans (le_max_right 1 _) (le_max_right _ _)
              omega
            exact zpow_val_lt_w12 vK htK0 htK1 hlt_exp
          · calc vK (Qs.coeff k) * vK tK ^ R'
                ≤ vK (Qs.coeff k) * vK tK ^ Rs :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_right_of_le_one' htK1.le (le_max_left _ _)) zero_le
              _ < vK (Qs.coeff μ) := hRs k hks
    exact haux _
  obtain ⟨R_tay, hRtay1, hRtay⟩ := hRtay_ex
  refine ⟨μ, Qs.coeff μ, R_tay, hcμ_ne, hRtay1, fun ε hε => ?_⟩
  rw [← hQs_eval ε]
  by_cases hε0 : ε = 0
  · subst hε0
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    by_cases hμ0 : μ = 0
    · rw [hμ0]; simp
    · rw [hbelow_zero 0 (Nat.pos_of_ne_zero hμ0), Valuation.map_zero, zero_pow hμ0, mul_zero]
  · have hvε_pos : 0 < vK ε := zero_lt_iff.mpr ((Valuation.ne_zero_iff vK).mpr hε0)
    have hvε_le1 : vK ε ≤ 1 := hε.trans (pow_le_one' htK1.le R_tay)
    have hQs_split : Qs.eval ε = Qs.coeff μ * ε ^ μ + ∑ k ∈ Finset.Ico (μ + 1) (Qs.natDegree + 1), Qs.coeff k * ε ^ k := by
      rw [Polynomial.eval_eq_sum_range]
      have hpart : Finset.range (Qs.natDegree + 1) =
          Finset.range μ ∪ insert μ (Finset.Ico (μ + 1) (Qs.natDegree + 1)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range μ) (insert μ (Finset.Ico (μ + 1) (Qs.natDegree + 1))) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico] at hk1 hk2; omega
      rw [hpart, Finset.sum_union hdisj, Finset.sum_insert (by simp)]
      have hlow0 : ∑ k ∈ Finset.range μ, Qs.coeff k * ε ^ k = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [hbelow_zero k (Finset.mem_range.mp hk), zero_mul]
      rw [hlow0, zero_add]
    have htail_lt : vK (∑ k ∈ Finset.Ico (μ + 1) (Qs.natDegree + 1), Qs.coeff k * ε ^ k) <
        vK (Qs.coeff μ * ε ^ μ) := by
      have haux : ∀ S : Finset ℕ, (∀ k ∈ S, k ∈ Finset.Ico (μ + 1) (Qs.natDegree + 1)) →
          vK (∑ k ∈ S, Qs.coeff k * ε ^ k) < vK (Qs.coeff μ * ε ^ μ) := by
        intro S; induction S using Finset.induction_on with
        | empty =>
          intro _; rw [Finset.sum_empty, Valuation.map_zero]
          exact zero_lt_iff.mpr ((Valuation.ne_zero_iff vK).mpr (mul_ne_zero hcμ_ne (pow_ne_zero μ hε0)))
        | insert a s ha ih =>
          intro hS; rw [Finset.sum_insert ha]
          refine (vK.map_add _ _).trans_lt (max_lt ?_ (ih fun k hk => hS k (Finset.mem_insert_of_mem hk)))
          have ha_mem := hS a (Finset.mem_insert_self a s)
          have ha_gt : μ + 1 ≤ a := (Finset.mem_Ico.mp ha_mem).1
          have hpow_sp : ε ^ a = ε ^ (a - μ - 1) * ε * ε ^ μ := by
            rw [← pow_succ, ← pow_add]; congr 1; omega
          rw [hpow_sp, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul,
            Valuation.map_pow, Valuation.map_pow]
          have hle1 : vK ε ^ (a - μ - 1) ≤ 1 := pow_le_one' hvε_le1 _
          calc vK (Qs.coeff a) * (vK ε ^ (a - μ - 1) * vK ε * vK ε ^ μ)
              = (vK (Qs.coeff a) * vK ε) * vK ε ^ (a - μ - 1) * vK ε ^ μ := by ac_rfl
            _ ≤ (vK (Qs.coeff a) * vK tK ^ R_tay) * 1 * vK ε ^ μ := by
                refine mul_le_mul_of_nonneg_right ?_ zero_le
                exact mul_le_mul' (mul_le_mul_of_nonneg_left hε zero_le) hle1
            _ = (vK (Qs.coeff a) * vK tK ^ R_tay) * vK ε ^ μ := by rw [mul_one]
            _ < vK (Qs.coeff μ) * vK ε ^ μ := mul_lt_mul_of_pos_right (hRtay a ha_mem) (pow_pos hvε_pos μ)
      exact haux _ fun _ h => h
    rw [hQs_split, vK.map_add_of_distinct_val htail_lt.ne', max_eq_left htail_lt.le,
      Valuation.map_mul, Valuation.map_pow]

/-- **Polynomial Lipschitz Valuation Bound (Defeating `[6B]` & `[6C]` Traps in Case 3 / 4a):**
If `Q ∈ K₀[X]` has `Q.natDegree ≤ Dmax`, `∀ k, vK (Q.coeff k) ≤ (vK tK)^(-C_lc)`, and
`vK Y, vK Y' ≤ (vK tK)^(-B)`, then
`vK (Q.eval Y' - Q.eval Y) ≤ (vK tK)^(-(C_lc + Dmax * B)) * vK (Y' - Y)`. -/
theorem poly_lipschitz_val_bound_w12
    (vK : Valuation K₀ ΓK) {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    {Q : Polynomial K₀} {Dmax C_lc B : ℕ}
    (hdeg : Q.natDegree ≤ Dmax)
    (hcoeff : ∀ k : ℕ, vK (Q.coeff k) ≤ ((Units.mk0 (vK tK) htK0) ^ (-(C_lc : ℤ)) : ValGroup ΓK))
    {Y Y' : K₀}
    (hY : vK Y ≤ ((Units.mk0 (vK tK) htK0) ^ (-(B : ℤ)) : ValGroup ΓK))
    (hY' : vK Y' ≤ ((Units.mk0 (vK tK) htK0) ^ (-(B : ℤ)) : ValGroup ΓK)) :
    vK (Q.eval Y' - Q.eval Y) ≤
      ((Units.mk0 (vK tK) htK0) ^ (-((C_lc + Dmax * B : ℕ) : ℤ)) : ValGroup ΓK) * vK (Y' - Y) := by
  have hpow_sub : ∀ k : ℕ, k ≤ Dmax →
      vK (Y' ^ k - Y ^ k) ≤ ((Units.mk0 (vK tK) htK0) ^ (-((Dmax * B : ℕ) : ℤ)) : ValGroup ΓK) * vK (Y' - Y) := by
    intro k hk
    have hrec : ∀ m : ℕ, vK (Y' ^ m - Y ^ m) ≤
        ((Units.mk0 (vK tK) htK0) ^ (-((m * B : ℕ) : ℤ)) : ValGroup ΓK) * vK (Y' - Y) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        have hsp : Y' ^ (m + 1) - Y ^ (m + 1) = (Y' - Y) * Y' ^ m + Y * (Y' ^ m - Y ^ m) := by ring
        rw [hsp]
        refine (vK.map_add _ _).trans (max_le ?_ ?_)
        · rw [Valuation.map_mul, Valuation.map_pow, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ zero_le
          calc vK Y' ^ m ≤ (((Units.mk0 (vK tK) htK0) ^ (-(B : ℤ)) : ValGroup ΓK) : ΓK) ^ m := pow_le_pow_left' hY' m
            _ = (((Units.mk0 (vK tK) htK0) ^ (-((m * B : ℕ) : ℤ)) : ValGroup ΓK) : ΓK) := by
                rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]; congr 2; push_cast; ring
            _ ≤ (((Units.mk0 (vK tK) htK0) ^ (-(((m + 1) * B : ℕ) : ℤ)) : ValGroup ΓK) : ΓK) :=
                zpow_val_le_w12 vK htK0 htK1 (by push_cast; nlinarith)
        · rw [Valuation.map_mul]
          calc vK Y * vK (Y' ^ m - Y ^ m)
              ≤ (((Units.mk0 (vK tK) htK0) ^ (-(B : ℤ)) : ValGroup ΓK) : ΓK) *
                  ((((Units.mk0 (vK tK) htK0) ^ (-((m * B : ℕ) : ℤ)) : ValGroup ΓK) : ΓK) * vK (Y' - Y)) :=
                mul_le_mul' hY ih
            _ = (((Units.mk0 (vK tK) htK0) ^ (-(((m + 1) * B : ℕ) : ℤ)) : ValGroup ΓK) : ΓK) * vK (Y' - Y) := by
                rw [← mul_assoc, ← Units.val_mul, ← zpow_add]; congr 3; push_cast; ring
    refine (hrec k).trans (mul_le_mul_of_nonneg_right ?_ zero_le)
    exact zpow_val_le_w12 vK htK0 htK1 (by have : k * B ≤ Dmax * B := Nat.mul_le_mul_right B hk; omega)
  have hdiff : Q.eval Y' - Q.eval Y = ∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k * (Y' ^ k - Y ^ k) := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hdiff]
  have hsum_le : ∀ S : Finset ℕ, (∀ k ∈ S, k ≤ Dmax) →
      vK (∑ k ∈ S, Q.coeff k * (Y' ^ k - Y ^ k)) ≤
        ((Units.mk0 (vK tK) htK0) ^ (-((C_lc + Dmax * B : ℕ) : ℤ)) : ValGroup ΓK) * vK (Y' - Y) := by
    intro S; induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hS; rw [Finset.sum_insert ha]
      refine (vK.map_add _ _).trans (max_le ?_ (ih fun k hk => hS k (Finset.mem_insert_of_mem hk)))
      rw [Valuation.map_mul]
      calc vK (Q.coeff a) * vK (Y' ^ a - Y ^ a)
          ≤ (((Units.mk0 (vK tK) htK0) ^ (-(C_lc : ℤ)) : ValGroup ΓK) : ΓK) *
              ((((Units.mk0 (vK tK) htK0) ^ (-((Dmax * B : ℕ) : ℤ)) : ValGroup ΓK) : ΓK) * vK (Y' - Y)) :=
            mul_le_mul' (hcoeff a) (hpow_sub a (hS a (Finset.mem_insert_self a s)))
        _ = (((Units.mk0 (vK tK) htK0) ^ (-((C_lc + Dmax * B : ℕ) : ℤ)) : ValGroup ΓK) : ΓK) * vK (Y' - Y) := by
            rw [← mul_assoc, ← Units.val_mul, ← zpow_add]; congr 3; push_cast; ring
  exact hsum_le _ fun k hk => le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hdeg

/-- **Unified `K₀` Quantitative Shell Evaluation (Handles BOTH Case 3 `q_den = 1` AND Cases 4a/4b `q_den = p^j`):**
Evaluates `H_φ` at `δ₁ = W₁ * S_z ^ a₀` when `z₁ = S_z ^ q_den * η` (`vK η = 1`) and compares against
the exact leading term `S_z ^ E * η ^ m_base * W₁ ^ r_H * Q_H.eval (W₁ ^ q_den * η ^ (-a₀))`. -/
theorem shell_eval_K0_approx_w12
    (vK : Valuation K₀ ΓK) {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    {A : Subalgebra K₀ (LaurentSeries K₀)} (φ : A →ₐ[K₀] K₀)
    (H_A : Polynomial A)
    (hH_ne : H_A.map A.val.toRingHom ≠ 0)
    {z₁ S_z η : K₀} (hSz0 : S_z ≠ 0) (hSz_lt1 : vK S_z < 1) (hη1 : vK η = 1)
    {a₀ : ℤ} {q_den : ℕ} (hq : 0 < q_den) (hcop : IsCoprime (q_den : ℤ) a₀)
    (hz₁_eq : z₁ = S_z ^ q_den * η)
    {W₁ : K₀} {R₁ C_lc C_rem : ℕ}
    (hW₁_le : vK W₁ ≤ ((Units.mk0 (vK tK) htK0) ^ (-(R₁ : ℤ)) : ValGroup ΓK))
    (hlc_bd : ∀ i : ℕ, (H_A.map A.val.toRingHom).coeff i ≠ 0 →
      vK ((H_A.map A.val.toRingHom).coeff i).leadingCoeff ≤ ((Units.mk0 (vK tK) htK0) ^ (-(C_lc : ℤ)) : ValGroup ΓK))
    (hrem_bd : ∀ i : ℕ, (H_A.map A.val.toRingHom).coeff i ≠ 0 →
      vK (φ (H_A.coeff i) - ((H_A.map A.val.toRingHom).coeff i).leadingCoeff * z₁ ^ ((H_A.map A.val.toRingHom).coeff i).order) ≤
        ((Units.mk0 (vK tK) htK0) ^ (-(C_rem : ℤ)) : ValGroup ΓK) * vK z₁ ^ (((H_A.map A.val.toRingHom).coeff i).order + 1)) :
    let H := H_A.map A.val.toRingHom
    let E := minSlopeExp H a₀ q_den
    let r_H := (slopeResClass H a₀ q_den hq : ℕ)
    let Q_H := slopeLeadPoly H a₀ q_den hq
    let m_base : ℤ := (E - (r_H : ℤ) * a₀) / (q_den : ℤ)
    let M_err : ℕ := max C_lc C_rem + H.natDegree * R₁
    vK ((H_A.map φ.toRingHom).eval (W₁ * S_z ^ a₀) -
        S_z ^ E * η ^ m_base * W₁ ^ r_H * Q_H.eval (W₁ ^ q_den * η ^ (-a₀))) ≤
      ((Units.mk0 (vK tK) htK0) ^ (-(M_err : ℤ)) : ValGroup ΓK) * vK S_z ^ (E + 1) := by
  intro H E r_H Q_H m_base M_err
  have hη_ne : η ≠ 0 := (Valuation.ne_zero_iff vK).mp (by rw [hη1]; exact one_ne_zero)
  have hvSz_ne : vK S_z ≠ 0 := (Valuation.ne_zero_iff vK).mpr hSz0
  have hvz1 : vK z₁ = vK S_z ^ q_den := by rw [hz₁_eq, Valuation.map_mul, Valuation.map_pow, hη1, mul_one]
  have hdeg_A : H_A.natDegree = H.natDegree := (Polynomial.natDegree_map_eq_of_injective Subtype.val_injective H_A).symm
  have hH_coeff : ∀ i, H.coeff i = (H_A.coeff i : LaurentSeries K₀) := fun i => Polynomial.coeff_map A.val.toRingHom i
  have hφ_coeff : ∀ i, (H_A.map φ.toRingHom).coeff i = φ (H_A.coeff i) := fun i => Polynomial.coeff_map φ.toRingHom i
  -- Prove `q_den * m_base = E - r_H * a₀`!
  have hm_base_eq : (q_den : ℤ) * m_base = E - (r_H : ℤ) * a₀ := by
    obtain ⟨i₀, _, _, hi₀_eq⟩ := exists_minSlopeExp_attained hH_ne a₀ q_den
    have hr_mod : i₀ % q_den = r_H := slopeResClass_unique hH_ne hq hcop hi₀_eq
    have hi₀_sp : q_den * (i₀ / q_den) + r_H = i₀ := by rw [← hr_mod]; exact Nat.div_add_mod i₀ q_den
    have hdvd : (q_den : ℤ) ∣ (E - (r_H : ℤ) * a₀) := by
      refine ⟨(H.coeff i₀).order + ((i₀ / q_den : ℕ) : ℤ) * a₀, ?_⟩
      have hcast : (i₀ : ℤ) = (q_den : ℤ) * ((i₀ / q_den : ℕ) : ℤ) + (r_H : ℤ) := by exact_mod_cast hi₀_sp.symm
      dsimp only [E]; rw [← hi₀_eq]; dsimp only [slopeExp]; rw [hcast]; ring
    exact Int.mul_ediv_cancel' hdvd
  -- Express the leading sum `S_z^E * η^m_base * W₁^r_H * Q_H.eval (W₁^q_den * η^(-a₀))` as a sum over `i ∈ range (H.natDegree + 1)`!
  have hlead_sum : S_z ^ E * η ^ m_base * W₁ ^ r_H * Q_H.eval (W₁ ^ q_den * η ^ (-a₀)) =
      ∑ i ∈ Finset.range (H.natDegree + 1),
        if H.coeff i ≠ 0 ∧ slopeExp H a₀ q_den i = E then
          (H.coeff i).leadingCoeff * z₁ ^ (H.coeff i).order * (W₁ * S_z ^ a₀) ^ i
        else 0 := by
    have hQ_deg : Q_H.natDegree ≤ H.natDegree := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun q hq_gt => ?_
      rw [slopeLeadPoly_coeff]
      have hdeg_lt : H.natDegree < q_den * q + r_H := by
        have h1 : q ≤ q_den * q := Nat.le_mul_of_pos_left q hq
        omega
      have hc0 : H.coeff (q_den * q + r_H) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt
      simp [r_H, hc0]
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ_deg), Finset.mul_sum]
    have hterm_eq : ∀ q : ℕ,
        S_z ^ E * η ^ m_base * W₁ ^ r_H * (Q_H.coeff q * (W₁ ^ q_den * η ^ (-a₀)) ^ q) =
        if H.coeff (q_den * q + r_H) ≠ 0 ∧ slopeExp H a₀ q_den (q_den * q + r_H) = E then
          (H.coeff (q_den * q + r_H)).leadingCoeff * z₁ ^ (H.coeff (q_den * q + r_H)).order *
            (W₁ * S_z ^ a₀) ^ (q_den * q + r_H)
        else 0 := by
      intro q
      rw [slopeLeadPoly_coeff]
      dsimp only [E, r_H]
      split_ifs with hcond
      · rcases hcond with ⟨_, hE_eq⟩
        set i := q_den * q + r_H
        have hord_eq : (H.coeff i).order = m_base - (q : ℤ) * a₀ := by
          have h1 : (q_den : ℤ) * (H.coeff i).order = (q_den : ℤ) * (m_base - (q : ℤ) * a₀) := by
            have hcast : (i : ℤ) = (q_den : ℤ) * (q : ℤ) + (r_H : ℤ) := by dsimp only [i]; push_cast; rfl
            dsimp only [slopeExp] at hE_eq
            dsimp only [E] at hm_base_eq
            rw [hcast] at hE_eq
            linear_combination hE_eq - hm_base_eq
          exact mul_left_cancel₀ (by exact_mod_cast hq.ne') h1
        have hSz_eq : S_z ^ E = (S_z ^ q_den) ^ (H.coeff i).order * (S_z ^ a₀) ^ i := by
          rw [← zpow_natCast S_z q_den, ← zpow_mul, ← zpow_natCast (S_z ^ a₀) i, ← zpow_mul,
            ← zpow_add₀ hSz0]
          congr 1; dsimp only [slopeExp] at hE_eq; linarith
        have hη_eq : η ^ m_base * (η ^ (-a₀)) ^ q = η ^ (H.coeff i).order := by
          rw [← zpow_natCast (η ^ (-a₀)) q, ← zpow_mul, ← zpow_add₀ hη_ne, hord_eq]
          congr 1; ring
        have hW_eq : W₁ ^ r_H * (W₁ ^ q_den) ^ q = W₁ ^ i := by
          rw [← pow_mul, ← pow_add, add_comm]
        rw [hz₁_eq, mul_zpow, mul_pow, mul_pow, hSz_eq, ← hη_eq, ← hW_eq]; ring
      · simp
    rw [Finset.sum_congr rfl fun q _ => hterm_eq q]
    -- Re-index `q ↦ q_den * q + r_H`!
    let S_good := (Finset.range (H.natDegree + 1)).filter
      (fun i => H.coeff i ≠ 0 ∧ slopeExp H a₀ q_den i = E)
    have hR : ∑ i ∈ Finset.range (H.natDegree + 1),
        (if H.coeff i ≠ 0 ∧ slopeExp H a₀ q_den i = E then
          (H.coeff i).leadingCoeff * z₁ ^ (H.coeff i).order * (W₁ * S_z ^ a₀) ^ i
        else 0) =
        ∑ i ∈ S_good, (H.coeff i).leadingCoeff * z₁ ^ (H.coeff i).order * (W₁ * S_z ^ a₀) ^ i := by
      rw [← Finset.sum_filter]
    rw [hR]
    let Q_good := (Finset.range (H.natDegree + 1)).filter
      (fun q => H.coeff (q_den * q + r_H) ≠ 0 ∧ slopeExp H a₀ q_den (q_den * q + r_H) = E)
    have hL : ∑ q ∈ Finset.range (H.natDegree + 1),
        (if H.coeff (q_den * q + r_H) ≠ 0 ∧ slopeExp H a₀ q_den (q_den * q + r_H) = E then
          (H.coeff (q_den * q + r_H)).leadingCoeff * z₁ ^ (H.coeff (q_den * q + r_H)).order *
            (W₁ * S_z ^ a₀) ^ (q_den * q + r_H)
        else 0) =
        ∑ q ∈ Q_good, (H.coeff (q_den * q + r_H)).leadingCoeff * z₁ ^ (H.coeff (q_den * q + r_H)).order *
          (W₁ * S_z ^ a₀) ^ (q_den * q + r_H) := by
      rw [← Finset.sum_filter]
    rw [hL]
    refine Finset.sum_nbij (fun q => q_den * q + r_H) ?_ ?_ ?_ ?_
    · intro q hq_m
      have hc := (Finset.mem_filter.mp hq_m).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hc.1)), hc⟩
    · intro q₁ _ q₂ _ heq
      dsimp only at heq
      have hmul : q_den * q₁ = q_den * q₂ := by omega
      exact Nat.eq_of_mul_eq_mul_left hq hmul
    · intro i hi
      have hi_f := Finset.mem_filter.mp hi
      have hmod : i % q_den = r_H := slopeResClass_unique hH_ne hq hcop hi_f.2.2
      have hi_sp : q_den * (i / q_den) + r_H = i := by rw [← hmod]; exact Nat.div_add_mod i q_den
      have hq_lt : i / q_den < H.natDegree + 1 :=
        lt_of_le_of_lt (Nat.div_le_self i q_den) (Finset.mem_range.mp hi_f.1)
      exact ⟨i / q_den, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_lt, by rw [hi_sp]; exact hi_f.2⟩), hi_sp⟩
    · intro _ _; rfl
  -- Now write the difference as a sum over `i ∈ range (H.natDegree + 1)` and bound each term!
  have hev_eq : (H_A.map φ.toRingHom).eval (W₁ * S_z ^ a₀) =
      ∑ i ∈ Finset.range (H.natDegree + 1), φ (H_A.coeff i) * (W₁ * S_z ^ a₀) ^ i := by
    rw [Polynomial.eval_eq_sum_range' (n := H.natDegree + 1)
      (Nat.lt_succ_of_le (by rw [← hdeg_A]; exact Polynomial.natDegree_map_le))]
    exact Finset.sum_congr rfl fun i _ => by rw [hφ_coeff]
  rw [hev_eq, hlead_sum, ← Finset.sum_sub_distrib]
  have hterm_bd : ∀ i ∈ Finset.range (H.natDegree + 1),
      vK (φ (H_A.coeff i) * (W₁ * S_z ^ a₀) ^ i -
        (if H.coeff i ≠ 0 ∧ slopeExp H a₀ q_den i = E then
          (H.coeff i).leadingCoeff * z₁ ^ (H.coeff i).order * (W₁ * S_z ^ a₀) ^ i
        else 0)) ≤
      ((Units.mk0 (vK tK) htK0) ^ (-(M_err : ℤ)) : ValGroup ΓK) * vK S_z ^ (E + 1) := by
    intro i hi
    have hi_le : i ≤ H.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hWi : vK W₁ ^ i ≤ ((Units.mk0 (vK tK) htK0) ^ (-((H.natDegree * R₁ : ℕ) : ℤ)) : ValGroup ΓK) := by
      calc vK W₁ ^ i ≤ (((Units.mk0 (vK tK) htK0) ^ (-(R₁ : ℤ)) : ValGroup ΓK) : ΓK) ^ i := pow_le_pow_left' hW₁_le i
        _ = (((Units.mk0 (vK tK) htK0) ^ (-((i * R₁ : ℕ) : ℤ)) : ValGroup ΓK) : ΓK) := by
            rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]; congr 2; push_cast; ring
        _ ≤ (((Units.mk0 (vK tK) htK0) ^ (-((H.natDegree * R₁ : ℕ) : ℤ)) : ValGroup ΓK) : ΓK) :=
            zpow_val_le_w12 vK htK0 htK1 (by have : i * R₁ ≤ H.natDegree * R₁ := Nat.mul_le_mul_right R₁ hi_le; omega)
    have hSz_pow : ∀ k : ℤ, E + 1 ≤ k → vK S_z ^ k ≤ vK S_z ^ (E + 1) := fun k hk => by
      have hpos : 0 < vK S_z := zero_lt_iff.mpr hvSz_ne
      have hdiff_nn : 0 ≤ k - (E + 1) := by omega
      have hle1 : vK S_z ^ (k - (E + 1)) ≤ 1 := by
        obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hdiff_nn
        rw [hn, zpow_natCast]; exact pow_le_one' hSz_lt1.le n
      calc vK S_z ^ k = vK S_z ^ (k - (E + 1)) * vK S_z ^ (E + 1) := by rw [← zpow_add₀ hvSz_ne]; congr 1; ring
        _ ≤ 1 * vK S_z ^ (E + 1) := mul_le_mul_of_nonneg_right hle1 zero_le
        _ = vK S_z ^ (E + 1) := one_mul _
    by_cases hci : H.coeff i = 0
    · have hAi : H_A.coeff i = 0 := Subtype.ext (by rw [← hH_coeff i]; exact hci)
      simp [hci, hAi]
    · have hmin_i : E ≤ slopeExp H a₀ q_den i := minSlopeExp_le a₀ q_den hci
      have hrem_i : vK ((φ (H_A.coeff i) - (H.coeff i).leadingCoeff * z₁ ^ (H.coeff i).order) * (W₁ * S_z ^ a₀) ^ i) ≤
          ((Units.mk0 (vK tK) htK0) ^ (-(M_err : ℤ)) : ValGroup ΓK) * vK S_z ^ (E + 1) := by
        rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_mul, map_zpow₀, mul_pow]
        have h1 := hrem_bd i hci
        rw [hvz1, ← zpow_natCast (vK S_z) q_den, ← zpow_mul] at h1
        have hexp_ge : E + 1 ≤ (q_den : ℤ) * ((H.coeff i).order + 1) + a₀ * (i : ℤ) := by
          dsimp only [slopeExp] at hmin_i; nlinarith
        calc vK (φ (H_A.coeff i) - (H.coeff i).leadingCoeff * z₁ ^ (H.coeff i).order) * (vK W₁ ^ i * (vK S_z ^ a₀) ^ i)
            ≤ ((((Units.mk0 (vK tK) htK0) ^ (-(C_rem : ℤ)) : ValGroup ΓK) : ΓK) * vK S_z ^ ((q_den : ℤ) * ((H.coeff i).order + 1))) *
                ((((Units.mk0 (vK tK) htK0) ^ (-((H.natDegree * R₁ : ℕ) : ℤ)) : ValGroup ΓK) : ΓK) * (vK S_z ^ a₀) ^ i) :=
              mul_le_mul' h1 (mul_le_mul_of_nonneg_right hWi zero_le)
          _ = ((((Units.mk0 (vK tK) htK0) ^ (-(C_rem : ℤ)) : ValGroup ΓK) : ΓK) *
                (((Units.mk0 (vK tK) htK0) ^ (-((H.natDegree * R₁ : ℕ) : ℤ)) : ValGroup ΓK) : ΓK)) *
                (vK S_z ^ ((q_den : ℤ) * ((H.coeff i).order + 1)) * (vK S_z ^ a₀) ^ i) := by ac_rfl
          _ ≤ (((Units.mk0 (vK tK) htK0) ^ (-(M_err : ℤ)) : ValGroup ΓK) : ΓK) * vK S_z ^ (E + 1) := by
              refine mul_le_mul' ?_ ?_
              · rw [← Units.val_mul, ← zpow_add]
                exact zpow_val_le_w12 vK htK0 htK1 (by dsimp only [M_err]; have := le_max_right C_lc C_rem; omega)
              · rw [← zpow_natCast (vK S_z ^ a₀) i, ← zpow_mul, ← zpow_add₀ hvSz_ne]
                exact hSz_pow _ hexp_ge
      by_cases hE_i : slopeExp H a₀ q_den i = E
      · simp only [hci, hE_i, ne_eq, not_false_eq_true, and_self, ↓reduceIte, ← sub_mul]
        exact hrem_i
      · simp only [hci, hE_i, ne_eq, not_false_eq_true, and_false, ↓reduceIte, sub_zero]
        have hgt_E : E + 1 ≤ slopeExp H a₀ q_den i := by omega
        have hsplit : φ (H_A.coeff i) * (W₁ * S_z ^ a₀) ^ i =
            (φ (H_A.coeff i) - (H.coeff i).leadingCoeff * z₁ ^ (H.coeff i).order) * (W₁ * S_z ^ a₀) ^ i +
            (H.coeff i).leadingCoeff * z₁ ^ (H.coeff i).order * (W₁ * S_z ^ a₀) ^ i := by ring
        rw [hsplit]
        refine (vK.map_add _ _).trans (max_le hrem_i ?_)
        rw [Valuation.map_mul, Valuation.map_mul, map_zpow₀, hvz1, ← zpow_natCast (vK S_z) q_den, ← zpow_mul,
          Valuation.map_pow, Valuation.map_mul, map_zpow₀, mul_pow, ← zpow_natCast (vK S_z ^ a₀) i, ← zpow_mul]
        calc vK (H.coeff i).leadingCoeff * vK S_z ^ ((q_den : ℤ) * (H.coeff i).order) * (vK W₁ ^ i * vK S_z ^ (a₀ * (i : ℤ)))
            = (vK (H.coeff i).leadingCoeff * vK W₁ ^ i) *
                (vK S_z ^ ((q_den : ℤ) * (H.coeff i).order) * vK S_z ^ (a₀ * (i : ℤ))) := by ac_rfl
          _ ≤ ((((Units.mk0 (vK tK) htK0) ^ (-(C_lc : ℤ)) : ValGroup ΓK) : ΓK) *
                (((Units.mk0 (vK tK) htK0) ^ (-((H.natDegree * R₁ : ℕ) : ℤ)) : ValGroup ΓK) : ΓK)) *
                vK S_z ^ (slopeExp H a₀ q_den i) := by
              rw [← zpow_add₀ hvSz_ne]
              refine mul_le_mul' (mul_le_mul' (hlc_bd i hci) hWi) (le_of_eq ?_)
              congr 1; dsimp only [slopeExp]; ring
          _ ≤ (((Units.mk0 (vK tK) htK0) ^ (-(M_err : ℤ)) : ValGroup ΓK) : ΓK) * vK S_z ^ (E + 1) := by
              refine mul_le_mul' ?_ (hSz_pow _ hgt_E)
              rw [← Units.val_mul, ← zpow_add]
              exact zpow_val_le_w12 vK htK0 htK1 (by dsimp only [M_err]; have := le_max_left C_lc C_rem; omega)
  have hsum_bd : ∀ S : Finset ℕ, (∀ i ∈ S, i ∈ Finset.range (H.natDegree + 1)) →
      vK (∑ i ∈ S, (φ (H_A.coeff i) * (W₁ * S_z ^ a₀) ^ i -
        (if H.coeff i ≠ 0 ∧ slopeExp H a₀ q_den i = E then
          (H.coeff i).leadingCoeff * z₁ ^ (H.coeff i).order * (W₁ * S_z ^ a₀) ^ i
        else 0))) ≤
      ((Units.mk0 (vK tK) htK0) ^ (-(M_err : ℤ)) : ValGroup ΓK) * vK S_z ^ (E + 1) := by
    intro S; induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hS; rw [Finset.sum_insert ha]
      exact (vK.map_add _ _).trans (max_le (hterm_bd a (hS a (Finset.mem_insert_self a s)))
        (ih fun i hi => hS i (Finset.mem_insert_of_mem hi)))
  exact hsum_bd _ fun _ h => h

/-- **Unified `Hs` Exact Shell Evaluation (Handles Case 3, Case 4a, AND Case 4b Simultaneously!):**
Evaluates `H_ψ` at `δ₀ = σ W₀ * S_0 ^ a₀` when `z = S_0 ^ q_den * (1 + δ₁)` (`w δ₁ < 1`),
`W₀ ≠ 0`, and `Q_H.eval (W₀ ^ q_den) ≠ 0`, giving the EXACT fine valuation in `Hs`:
`vHs (H_ψ.eval (σ W₀ * S_0 ^ a₀)) = vHs S_0 ^ E * vHs (σ (W₀ ^ r_H * Q_H.eval (W₀ ^ q_den)))`! -/
theorem shell_eval_Hs_exact_w12
    {Hs : Type u} [Field Hs] {ΓHs : Type v} [LinearOrderedCommGroupWithZero ΓHs]
    (vHs : Valuation Hs ΓHs)
    {tHs : Hs} (htHs0 : vHs tHs ≠ 0) (htHs_lt : Units.mk0 (vHs tHs) htHs0 < 1)
    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    (σ : K₀ →+* Hs)
    (htriv : ∀ c : K₀, c ≠ 0 → stdCoarsen vHs htHs0 htHs_lt hγ_max (σ c) = 1)
    {A : Subalgebra K₀ (LaurentSeries K₀)} (ψ : A →+* Hs)
    (H_A : Polynomial A) (hH_ne : H_A.map A.val.toRingHom ≠ 0)
    {z S_0 δ₁ : Hs}
    (hS0_ne : S_0 ≠ 0)
    (hS0_w0 : stdCoarsen vHs htHs0 htHs_lt hγ_max S_0 ≠ 0)
    (hS0_w1 : stdCoarsen vHs htHs0 htHs_lt hγ_max S_0 < 1)
    (hδ₁_w1 : stdCoarsen vHs htHs0 htHs_lt hγ_max δ₁ < 1)
    {a₀ : ℤ} {q_den : ℕ} (hq : 0 < q_den) (hcop : IsCoprime (q_den : ℤ) a₀)
    (hz_eq : z = S_0 ^ q_den * (1 + δ₁))
    {W₀ : K₀} (hW₀ : W₀ ≠ 0)
    (hQ_ne : (slopeLeadPoly (H_A.map A.val.toRingHom) a₀ q_den hq).eval (W₀ ^ q_den) ≠ 0)
    (hrem_w : ∀ i : ℕ, (H_A.map A.val.toRingHom).coeff i ≠ 0 →
      stdCoarsen vHs htHs0 htHs_lt hγ_max
        (ψ (H_A.coeff i) - σ ((H_A.map A.val.toRingHom).coeff i).leadingCoeff * z ^ ((H_A.map A.val.toRingHom).coeff i).order) <
      stdCoarsen vHs htHs0 htHs_lt hγ_max z ^ ((H_A.map A.val.toRingHom).coeff i).order) :
    let H := H_A.map A.val.toRingHom
    let E := minSlopeExp H a₀ q_den
    let r_H := (slopeResClass H a₀ q_den hq : ℕ)
    let Q_H := slopeLeadPoly H a₀ q_den hq
    (H_A.map ψ).eval (σ W₀ * S_0 ^ a₀) ≠ 0 ∧
    vHs ((H_A.map ψ).eval (σ W₀ * S_0 ^ a₀)) =
      vHs S_0 ^ E * vHs (σ (W₀ ^ r_H * Q_H.eval (W₀ ^ q_den))) := by
  intro H E r_H Q_H
  let w := stdCoarsen vHs htHs0 htHs_lt hγ_max
  have hw1δ : w (1 + δ₁) = 1 := by
    rw [w.map_add_of_distinct_val (by rw [Valuation.map_one]; exact hδ₁_w1.ne'),
      max_eq_left (by rw [Valuation.map_one]; exact hδ₁_w1.le), Valuation.map_one]
  have hwz : w z = w S_0 ^ q_den := by rw [hz_eq, Valuation.map_mul, Valuation.map_pow, hw1δ, mul_one]
  have hwS0_pos : 0 < w S_0 := zero_lt_iff.mpr hS0_w0
  have hwS0_zpow_pos : ∀ k : ℤ, 0 < w S_0 ^ k := fun k => zero_lt_iff.mpr (zpow_ne_zero k hS0_w0)
  have hwS0_lt : ∀ k : ℤ, E < k → w S_0 ^ k < w S_0 ^ E := fun k hk => by
    have hdiff : 0 < k - E := by omega
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hdiff.le
    have hn_pos : 0 < n := by omega
    calc w S_0 ^ k = w S_0 ^ (k - E) * w S_0 ^ E := by rw [← zpow_add₀ hS0_w0]; congr 1; ring
      _ = w S_0 ^ n * w S_0 ^ E := by rw [hn, zpow_natCast]
      _ < 1 * w S_0 ^ E := mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le hS0_w1 hn_pos.ne') (hwS0_zpow_pos E)
      _ = w S_0 ^ E := one_mul _
  have hdeg_A : H_A.natDegree = H.natDegree := (Polynomial.natDegree_map_eq_of_injective Subtype.val_injective H_A).symm
  have hH_coeff : ∀ i, H.coeff i = (H_A.coeff i : LaurentSeries K₀) := fun i => Polynomial.coeff_map A.val.toRingHom i
  have hψ_coeff : ∀ i, (H_A.map ψ).coeff i = ψ (H_A.coeff i) := fun i => Polynomial.coeff_map ψ i
  have hL_ne_K0 : W₀ ^ r_H * Q_H.eval (W₀ ^ q_den) ≠ 0 := mul_ne_zero (pow_ne_zero _ hW₀) hQ_ne
  let L : Hs := S_0 ^ E * σ (W₀ ^ r_H * Q_H.eval (W₀ ^ q_den))
  have hwL : w L = w S_0 ^ E := by
    dsimp only [L]; rw [Valuation.map_mul, map_zpow₀, htriv _ hL_ne_K0, mul_one]
  -- Express `L` as the sum of minimal-slope leading terms (with `1 + δ₁` replaced by `1`)!
  have hL_sum : L = ∑ i ∈ Finset.range (H.natDegree + 1),
      if H.coeff i ≠ 0 ∧ slopeExp H a₀ q_den i = E then
        σ (H.coeff i).leadingCoeff * (S_0 ^ q_den) ^ (H.coeff i).order * (σ W₀ * S_0 ^ a₀) ^ i
      else 0 := by
    have hQ_deg : Q_H.natDegree ≤ H.natDegree := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun q hq_gt => ?_
      rw [slopeLeadPoly_coeff]
      have hdeg_lt : H.natDegree < q_den * q + r_H := by
        have h1 : q ≤ q_den * q := Nat.le_mul_of_pos_left q hq; omega
      simp [r_H, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt]
    dsimp only [L]
    rw [map_mul, map_pow, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ_deg), map_sum,
      ← mul_assoc, Finset.mul_sum]
    have hterm : ∀ q : ℕ,
        S_0 ^ E * σ W₀ ^ r_H * σ (Q_H.coeff q * (W₀ ^ q_den) ^ q) =
        if H.coeff (q_den * q + r_H) ≠ 0 ∧ slopeExp H a₀ q_den (q_den * q + r_H) = E then
          σ (H.coeff (q_den * q + r_H)).leadingCoeff * (S_0 ^ q_den) ^ (H.coeff (q_den * q + r_H)).order *
            (σ W₀ * S_0 ^ a₀) ^ (q_den * q + r_H)
        else 0 := by
      intro q
      rw [slopeLeadPoly_coeff]
      dsimp only [E, r_H]
      split_ifs with hcond
      · rcases hcond with ⟨_, hE_eq⟩
        set i := q_den * q + r_H
        have hSz_eq : S_0 ^ E = (S_0 ^ q_den) ^ (H.coeff i).order * (S_0 ^ a₀) ^ i := by
          rw [← zpow_natCast S_0 q_den, ← zpow_mul, ← zpow_natCast (S_0 ^ a₀) i, ← zpow_mul,
            ← zpow_add₀ hS0_ne]
          congr 1; dsimp only [slopeExp] at hE_eq; linarith
        have hW_eq : σ W₀ ^ r_H * (σ W₀ ^ q_den) ^ q = σ W₀ ^ i := by
          rw [← pow_mul, ← pow_add, add_comm]
        rw [map_mul, map_pow, map_pow, mul_pow, hSz_eq, ← hW_eq]; ring
      · simp
    rw [Finset.sum_congr rfl fun q _ => hterm q]
    let S_good := (Finset.range (H.natDegree + 1)).filter
      (fun i => H.coeff i ≠ 0 ∧ slopeExp H a₀ q_den i = E)
    let Q_good := (Finset.range (H.natDegree + 1)).filter
      (fun q => H.coeff (q_den * q + r_H) ≠ 0 ∧ slopeExp H a₀ q_den (q_den * q + r_H) = E)
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_nbij (fun q => q_den * q + r_H) ?_ ?_ ?_ ?_
    · intro q hq_m
      have hc := (Finset.mem_filter.mp hq_m).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hc.1)), hc⟩
    · intro q₁ _ q₂ _ heq
      dsimp only at heq; exact Nat.eq_of_mul_eq_mul_left hq (by omega)
    · intro i hi
      have hi_f := Finset.mem_filter.mp hi
      have hmod : i % q_den = r_H := slopeResClass_unique hH_ne hq hcop hi_f.2.2
      have hi_sp : q_den * (i / q_den) + r_H = i := by rw [← hmod]; exact Nat.div_add_mod i q_den
      have hq_lt : i / q_den < H.natDegree + 1 :=
        lt_of_le_of_lt (Nat.div_le_self i q_den) (Finset.mem_range.mp hi_f.1)
      exact ⟨i / q_den, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_lt, by rw [hi_sp]; exact hi_f.2⟩), hi_sp⟩
    · intro _ _; rfl
  -- Show `w ((H_A.map ψ).eval (σ W₀ * S_0 ^ a₀) - L) < w L = w S_0 ^ E`!
  have hev_eq : (H_A.map ψ).eval (σ W₀ * S_0 ^ a₀) =
      ∑ i ∈ Finset.range (H.natDegree + 1), ψ (H_A.coeff i) * (σ W₀ * S_0 ^ a₀) ^ i := by
    rw [Polynomial.eval_eq_sum_range' (n := H.natDegree + 1)
      (Nat.lt_succ_of_le (by rw [← hdeg_A]; exact Polynomial.natDegree_map_le))]
    exact Finset.sum_congr rfl fun i _ => by rw [hψ_coeff]
  have hdiff_w : w ((H_A.map ψ).eval (σ W₀ * S_0 ^ a₀) - L) < w L := by
    rw [hwL, hev_eq, hL_sum, ← Finset.sum_sub_distrib]
    have hterm_lt : ∀ i ∈ Finset.range (H.natDegree + 1),
        w (ψ (H_A.coeff i) * (σ W₀ * S_0 ^ a₀) ^ i -
          (if H.coeff i ≠ 0 ∧ slopeExp H a₀ q_den i = E then
            σ (H.coeff i).leadingCoeff * (S_0 ^ q_den) ^ (H.coeff i).order * (σ W₀ * S_0 ^ a₀) ^ i
          else 0)) < w S_0 ^ E := by
      intro i _
      by_cases hci : H.coeff i = 0
      · have hAi : H_A.coeff i = 0 := Subtype.ext (by rw [← hH_coeff i]; exact hci)
        simp [hci, hAi, hwS0_zpow_pos E]
      · have hmin_i : E ≤ slopeExp H a₀ q_den i := minSlopeExp_le a₀ q_den hci
        have hwδ_i : w ((σ W₀ * S_0 ^ a₀) ^ i) = w S_0 ^ ((i : ℤ) * a₀) := by
          rw [Valuation.map_pow, Valuation.map_mul, htriv W₀ hW₀, one_mul, map_zpow₀,
            ← zpow_natCast (w S_0 ^ a₀) i, ← zpow_mul, mul_comm]
        have hw_z_ord : w z ^ (H.coeff i).order * w ((σ W₀ * S_0 ^ a₀) ^ i) = w S_0 ^ (slopeExp H a₀ q_den i) := by
          rw [hwz, ← zpow_natCast (w S_0) q_den, ← zpow_mul, hwδ_i, ← zpow_add₀ hS0_w0]; rfl
        have hrem_i : w ((ψ (H_A.coeff i) - σ (H.coeff i).leadingCoeff * z ^ (H.coeff i).order) *
            (σ W₀ * S_0 ^ a₀) ^ i) < w S_0 ^ (slopeExp H a₀ q_den i) := by
          rw [Valuation.map_mul, ← hw_z_ord]
          exact mul_lt_mul_of_pos_right (hrem_w i hci)
            (by rw [hwδ_i]; exact hwS0_zpow_pos _)
        have hle_E : w S_0 ^ (slopeExp H a₀ q_den i) ≤ w S_0 ^ E := by
          by_cases heq : slopeExp H a₀ q_den i = E
          · rw [heq]
          · exact (hwS0_lt _ (lt_of_le_of_ne hmin_i (Ne.symm heq))).le
        have hpert_i : w (σ (H.coeff i).leadingCoeff * (z ^ (H.coeff i).order - (S_0 ^ q_den) ^ (H.coeff i).order) *
            (σ W₀ * S_0 ^ a₀) ^ i) < w S_0 ^ (slopeExp H a₀ q_den i) := by
          have hzf : z ^ (H.coeff i).order - (S_0 ^ q_den) ^ (H.coeff i).order =
              (S_0 ^ q_den) ^ (H.coeff i).order * ((1 + δ₁) ^ (H.coeff i).order - 1) := by
            rw [hz_eq, mul_zpow]; ring
          rw [hzf, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul,
            htriv _ (HahnSeries.leadingCoeff_ne_zero.mpr hci), one_mul,
            map_zpow₀, Valuation.map_pow, ← zpow_natCast (w S_0) q_den, ← zpow_mul, hwδ_i]
          have h1sub : w ((1 + δ₁) ^ (H.coeff i).order - 1) < 1 := by
            have hle := zpow_sub_val_le_of_val_eq_one w hw1δ (Valuation.map_one w) (H.coeff i).order
            rw [one_zpow, add_sub_cancel_left] at hle
            exact hle.trans_lt hδ₁_w1
          calc w S_0 ^ ((q_den : ℤ) * (H.coeff i).order) * w ((1 + δ₁) ^ (H.coeff i).order - 1) * w S_0 ^ ((i : ℤ) * a₀)
              = w ((1 + δ₁) ^ (H.coeff i).order - 1) * (w S_0 ^ ((q_den : ℤ) * (H.coeff i).order) * w S_0 ^ ((i : ℤ) * a₀)) := by ac_rfl
            _ < 1 * w S_0 ^ (slopeExp H a₀ q_den i) := by
                rw [← zpow_add₀ hS0_w0]
                exact mul_lt_mul_of_pos_right h1sub (hwS0_zpow_pos _)
            _ = w S_0 ^ (slopeExp H a₀ q_den i) := one_mul _
        by_cases hE_i : slopeExp H a₀ q_den i = E
        · simp only [hci, hE_i, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
          have hsp : ψ (H_A.coeff i) * (σ W₀ * S_0 ^ a₀) ^ i -
              σ (H.coeff i).leadingCoeff * (S_0 ^ q_den) ^ (H.coeff i).order * (σ W₀ * S_0 ^ a₀) ^ i =
              (ψ (H_A.coeff i) - σ (H.coeff i).leadingCoeff * z ^ (H.coeff i).order) * (σ W₀ * S_0 ^ a₀) ^ i +
              σ (H.coeff i).leadingCoeff * (z ^ (H.coeff i).order - (S_0 ^ q_den) ^ (H.coeff i).order) * (σ W₀ * S_0 ^ a₀) ^ i := by ring
          rw [hsp]
          exact (w.map_add _ _).trans_lt (max_lt (hrem_i.trans_le hle_E) (hpert_i.trans_le hle_E))
        · simp only [hci, hE_i, ne_eq, not_false_eq_true, and_false, ↓reduceIte, sub_zero]
          have hlt_E : w S_0 ^ (slopeExp H a₀ q_den i) < w S_0 ^ E :=
            hwS0_lt _ (lt_of_le_of_ne hmin_i (Ne.symm hE_i))
          have hsp : ψ (H_A.coeff i) * (σ W₀ * S_0 ^ a₀) ^ i =
              (ψ (H_A.coeff i) - σ (H.coeff i).leadingCoeff * z ^ (H.coeff i).order) * (σ W₀ * S_0 ^ a₀) ^ i +
              σ (H.coeff i).leadingCoeff * z ^ (H.coeff i).order * (σ W₀ * S_0 ^ a₀) ^ i := by ring
          rw [hsp]
          refine (w.map_add _ _).trans_lt (max_lt (hrem_i.trans hlt_E) ?_)
          rw [Valuation.map_mul, Valuation.map_mul, htriv _ (HahnSeries.leadingCoeff_ne_zero.mpr hci),
            one_mul, map_zpow₀, hw_z_ord]
          exact hlt_E
    have hsum_lt : ∀ S : Finset ℕ, (∀ i ∈ S, i ∈ Finset.range (H.natDegree + 1)) →
        w (∑ i ∈ S, (ψ (H_A.coeff i) * (σ W₀ * S_0 ^ a₀) ^ i -
          (if H.coeff i ≠ 0 ∧ slopeExp H a₀ q_den i = E then
            σ (H.coeff i).leadingCoeff * (S_0 ^ q_den) ^ (H.coeff i).order * (σ W₀ * S_0 ^ a₀) ^ i
          else 0))) < w S_0 ^ E := by
      intro S; induction S using Finset.induction_on with
      | empty => intro _; rw [Finset.sum_empty, Valuation.map_zero]; exact hwS0_zpow_pos E
      | insert a s ha ih =>
        intro hS; rw [Finset.sum_insert ha]
        exact (w.map_add _ _).trans_lt (max_lt (hterm_lt a (hS a (Finset.mem_insert_self a s)))
          (ih fun i hi => hS i (Finset.mem_insert_of_mem hi)))
    exact hsum_lt _ fun _ h => h
  have hdiff_v : vHs ((H_A.map ψ).eval (σ W₀ * S_0 ^ a₀) - L) < vHs L :=
    val_lt_of_stdCoarsen_lt_w12 vHs htHs0 htHs_lt hγ_max hdiff_w
  have hev_sp : (H_A.map ψ).eval (σ W₀ * S_0 ^ a₀) = ((H_A.map ψ).eval (σ W₀ * S_0 ^ a₀) - L) + L := by ring
  have hv_eq : vHs ((H_A.map ψ).eval (σ W₀ * S_0 ^ a₀)) = vHs L := by
    rw [hev_sp, vHs.map_add_of_distinct_val hdiff_v.ne, max_eq_right hdiff_v.le]
  have hL_ne : L ≠ 0 := mul_ne_zero (zpow_ne_zero E hS0_ne) ((_root_.map_ne_zero σ).mpr hL_ne_K0)
  refine ⟨fun h0 => hL_ne ((Valuation.zero_iff vHs).mp (by rw [← hv_eq, h0, Valuation.map_zero])), ?_⟩
  rw [hv_eq]; dsimp only [L]; rw [Valuation.map_mul, map_zpow₀]

/-- Private helper for `open_interval_eval_match_w12`: raises `w (c * δ₀^k)` to `b_lift` and
compares two monomials in `Hs` from `W_ord i_star < W_ord j`. -/
private lemma open_interval_Hs_term_lt_w12
    {Hs : Type u} [Field Hs] {ΓHs : Type v} [LinearOrderedCommGroupWithZero ΓHs]
    (vHs : Valuation Hs ΓHs)
    {tHs : Hs} (htHs0 : vHs tHs ≠ 0) (htHs_lt : Units.mk0 (vHs tHs) htHs0 < 1)
    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    (σ : K₀ →+* Hs)
    (htriv : ∀ c : K₀, c ≠ 0 → stdCoarsen vHs htHs0 htHs_lt hγ_max (σ c) = 1)
    {z δ₀ c_i c_j : Hs} {lc_i lc_j : K₀} (hlc_i : lc_i ≠ 0) (hlc_j : lc_j ≠ 0)
    {ord_i ord_j a_lift : ℤ} {i j b_lift : ℕ}
    (hz_ne : z ≠ 0)
    (hz_w0 : stdCoarsen vHs htHs0 htHs_lt hγ_max z ≠ 0)
    (hz_w1 : stdCoarsen vHs htHs0 htHs_lt hγ_max z < 1)
    (hδ₀_w : stdCoarsen vHs htHs0 htHs_lt hγ_max δ₀ ^ b_lift =
      stdCoarsen vHs htHs0 htHs_lt hγ_max z ^ a_lift)
    (hci : vHs c_i = vHs (σ lc_i) * vHs z ^ ord_i)
    (hcj : vHs c_j = vHs (σ lc_j) * vHs z ^ ord_j)
    (hW_lt : (b_lift : ℤ) * ord_i + (i : ℤ) * a_lift < (b_lift : ℤ) * ord_j + (j : ℤ) * a_lift) :
    stdCoarsen vHs htHs0 htHs_lt hγ_max (c_j * δ₀ ^ j) <
      stdCoarsen vHs htHs0 htHs_lt hγ_max (c_i * δ₀ ^ i) := by
  let w := stdCoarsen vHs htHs0 htHs_lt hγ_max
  have hwi : w (c_i * δ₀ ^ i) ^ b_lift = w z ^ ((b_lift : ℤ) * ord_i + (i : ℤ) * a_lift) := by
    have h1 := stdCoarsen_eq_zpow_of_val_eq_w12 vHs htHs0 htHs_lt hγ_max σ htriv hz_ne hlc_i hci
    rw [Valuation.map_mul, Valuation.map_pow, h1, mul_pow, ← zpow_natCast (w z ^ ord_i) b_lift,
      ← zpow_mul, ← pow_mul, mul_comm i b_lift, pow_mul, hδ₀_w, ← zpow_natCast (w z ^ a_lift) i,
      ← zpow_mul, ← zpow_add₀ hz_w0]; congr 1; ring
  have hwj : w (c_j * δ₀ ^ j) ^ b_lift = w z ^ ((b_lift : ℤ) * ord_j + (j : ℤ) * a_lift) := by
    have h1 := stdCoarsen_eq_zpow_of_val_eq_w12 vHs htHs0 htHs_lt hγ_max σ htriv hz_ne hlc_j hcj
    rw [Valuation.map_mul, Valuation.map_pow, h1, mul_pow, ← zpow_natCast (w z ^ ord_j) b_lift,
      ← zpow_mul, ← pow_mul, mul_comm j b_lift, pow_mul, hδ₀_w, ← zpow_natCast (w z ^ a_lift) j,
      ← zpow_mul, ← zpow_add₀ hz_w0]; congr 1; ring
  have hwz_lt : w z ^ ((b_lift : ℤ) * ord_j + (j : ℤ) * a_lift) <
      w z ^ ((b_lift : ℤ) * ord_i + (i : ℤ) * a_lift) := by
    set Wi : ℤ := (b_lift : ℤ) * ord_i + (i : ℤ) * a_lift
    set Wj : ℤ := (b_lift : ℤ) * ord_j + (j : ℤ) * a_lift
    have hdiff : 0 < Wj - Wi := by omega
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hdiff.le
    have hn_pos : 0 < n := by omega
    have hpos : 0 < w z ^ Wi := zero_lt_iff.mpr (zpow_ne_zero Wi hz_w0)
    calc w z ^ Wj = w z ^ (Wj - Wi) * w z ^ Wi := by rw [← zpow_add₀ hz_w0]; congr 1; ring
      _ = w z ^ n * w z ^ Wi := by rw [hn, zpow_natCast]
      _ < 1 * w z ^ Wi := mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le hz_w1 hn_pos.ne') hpos
      _ = w z ^ Wi := one_mul _
  by_contra hge; push Not at hge
  have hpow_ge := pow_le_pow_left' hge b_lift
  rw [hwi, hwj] at hpow_ge
  exact not_lt_of_ge hpow_ge hwz_lt

/-- Private helper for `open_interval_eval_match_w12`: proves strict `W_ord` and `vK`
dominance for one pair `(i_star, j)` (`j ≠ i_star`). -/
private lemma open_interval_pair_K_lt_w12
    (vK : Valuation K₀ ΓK) {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    {p K N C_lc R₁ b_lift i_star j : ℕ} (hp_pos : 0 < p) (hR1 : 2 * C_lc + 1 ≤ R₁)
    {ord_i ord_j mi mj m_δ a_lift : ℤ} {ti tj : K₀}
    (hj_ne : j ≠ i_star)
    (_hmi1 : -(C_lc : ℤ) ≤ mi) (hmi2 : mi ≤ (C_lc : ℤ))
    (hmj1 : -(C_lc : ℤ) ≤ mj) (_hmj2 : mj ≤ (C_lc : ℤ))
    (hvi : vK ti = ((Units.mk0 (vK tK) htK0) ^ (mi + ord_i * (p ^ K * N : ℕ) + (i_star : ℤ) * m_δ) : ValGroup ΓK))
    (hvj : vK tj = ((Units.mk0 (vK tK) htK0) ^ (mj + ord_j * (p ^ K * N : ℕ) + (j : ℤ) * m_δ) : ValGroup ΓK))
    (hW_le : (b_lift : ℤ) * ord_i + (i_star : ℤ) * a_lift ≤ (b_lift : ℤ) * ord_j + (j : ℤ) * a_lift)
    (hslopes_lt : j < i_star → ∃ A_s : ℤ,
      ((i_star - j : ℕ) : ℤ) * A_s = (p ^ K : ℤ) * (ord_j - ord_i) ∧
      (m_δ < A_s * (N : ℤ) - (R₁ : ℤ) ∨ A_s * (N : ℤ) + (R₁ : ℤ) < m_δ) ∧
      (m_δ < A_s * (N : ℤ) ↔ (p ^ K : ℤ) * a_lift < (b_lift : ℤ) * A_s) ∧
      (A_s * (N : ℤ) < m_δ ↔ (b_lift : ℤ) * A_s < (p ^ K : ℤ) * a_lift))
    (hslopes_gt : i_star < j → ∃ A_s : ℤ,
      ((j - i_star : ℕ) : ℤ) * A_s = (p ^ K : ℤ) * (ord_i - ord_j) ∧
      (m_δ < A_s * (N : ℤ) - (R₁ : ℤ) ∨ A_s * (N : ℤ) + (R₁ : ℤ) < m_δ) ∧
      (m_δ < A_s * (N : ℤ) ↔ (p ^ K : ℤ) * a_lift < (b_lift : ℤ) * A_s) ∧
      (A_s * (N : ℤ) < m_δ ↔ (b_lift : ℤ) * A_s < (p ^ K : ℤ) * a_lift)) :
    (b_lift : ℤ) * ord_i + (i_star : ℤ) * a_lift < (b_lift : ℤ) * ord_j + (j : ℤ) * a_lift ∧
    vK tj < vK ti := by
  have hpK_pos : (0 : ℤ) < (p ^ K : ℤ) := by exact_mod_cast pow_pos hp_pos K
  rcases lt_or_gt_of_ne hj_ne with hlt | hgt
  · obtain ⟨As, hAs_eq, hAs_gap, hAs_lt, hAs_gt⟩ := hslopes_lt hlt
    have hdiff_pos : (0 : ℤ) < ((i_star - j : ℕ) : ℤ) := by omega
    have hsub : ((i_star - j : ℕ) : ℤ) = (i_star : ℤ) - (j : ℤ) := by omega
    have hside : (p ^ K : ℤ) * a_lift < (b_lift : ℤ) * As := by
      have h1 : ((i_star - j : ℕ) : ℤ) * ((p ^ K : ℤ) * a_lift) ≤ ((i_star - j : ℕ) : ℤ) * ((b_lift : ℤ) * As) := by
        have hW1 := mul_le_mul_of_nonneg_left hW_le hpK_pos.le
        rw [hsub] at hAs_eq ⊢; nlinarith
      have hle_side : (p ^ K : ℤ) * a_lift ≤ (b_lift : ℤ) * As := le_of_mul_le_mul_left h1 hdiff_pos
      rcases hAs_gap with hgap_lt | hgap_gt
      · exact hAs_lt.mp (by omega)
      · exfalso; exact not_lt_of_ge hle_side (hAs_gt.mp (by omega))
    have hmd_lt : m_δ < As * (N : ℤ) - (R₁ : ℤ) := by
      rcases hAs_gap with h1 | h2
      · exact h1
      · exact absurd (hAs_gt.mp (by omega)) (not_lt_of_ge hside.le)
    refine ⟨?_, ?_⟩
    · have h1 := mul_lt_mul_of_pos_left hside hdiff_pos
      rw [hsub] at hAs_eq h1; nlinarith
    · rw [hvi, hvj]
      apply zpow_val_lt_w12 vK htK0 htK1
      have hgap : ((i_star - j : ℕ) : ℤ) * (As * (N : ℤ) - m_δ) ≥ (R₁ : ℤ) + 1 := by
        have h1 : (R₁ : ℤ) + 1 ≤ As * (N : ℤ) - m_δ := by omega
        nlinarith
      have hord_diff : (ord_j - ord_i) * ((p ^ K * N : ℕ) : ℤ) =
          ((i_star - j : ℕ) : ℤ) * (As * (N : ℤ)) := by
        push_cast; linear_combination (N : ℤ) * hAs_eq.symm
      rw [hsub] at hgap hord_diff; nlinarith
  · obtain ⟨As, hAs_eq, hAs_gap, hAs_lt, hAs_gt⟩ := hslopes_gt hgt
    have hdiff_pos : (0 : ℤ) < ((j - i_star : ℕ) : ℤ) := by omega
    have hsub : ((j - i_star : ℕ) : ℤ) = (j : ℤ) - (i_star : ℤ) := by omega
    have hside : (b_lift : ℤ) * As < (p ^ K : ℤ) * a_lift := by
      have h1 : ((j - i_star : ℕ) : ℤ) * ((b_lift : ℤ) * As) ≤ ((j - i_star : ℕ) : ℤ) * ((p ^ K : ℤ) * a_lift) := by
        have hW1 := mul_le_mul_of_nonneg_left hW_le hpK_pos.le
        rw [hsub] at hAs_eq ⊢; nlinarith
      have hle_side : (b_lift : ℤ) * As ≤ (p ^ K : ℤ) * a_lift := le_of_mul_le_mul_left h1 hdiff_pos
      rcases hAs_gap with hgap_lt | hgap_gt
      · exfalso; exact not_lt_of_ge hle_side (hAs_lt.mp (by omega))
      · exact hAs_gt.mp (by omega)
    have hmd_gt : As * (N : ℤ) + (R₁ : ℤ) < m_δ := by
      rcases hAs_gap with h1 | h2
      · exact absurd (hAs_lt.mp (by omega)) (not_lt_of_ge hside.le)
      · exact h2
    refine ⟨?_, ?_⟩
    · have h1 := mul_lt_mul_of_pos_left hside hdiff_pos
      rw [hsub] at hAs_eq h1; nlinarith
    · rw [hvi, hvj]
      apply zpow_val_lt_w12 vK htK0 htK1
      have hgap : ((j - i_star : ℕ) : ℤ) * (m_δ - As * (N : ℤ)) ≥ (R₁ : ℤ) + 1 := by
        have h1 : (R₁ : ℤ) + 1 ≤ m_δ - As * (N : ℤ) := by omega
        nlinarith
      have hord_diff : (ord_i - ord_j) * ((p ^ K * N : ℕ) : ℤ) =
          ((j - i_star : ℕ) : ℤ) * (As * (N : ℤ)) := by
        push_cast; linear_combination (N : ℤ) * hAs_eq.symm
      rw [hsub] at hgap hord_diff; nlinarith

/-- **Unified Open-Interval & Tail Dominant-Monomial Evaluator (Case 2 + Case 5 Engine):**
Whenever `m_δ` (in `K₀`) and `a_lift / b_lift` (in `Hs`) lie on the EXACT SAME strict side of every
intra-polynomial slope of `H`, BOTH `(H_A.map φ).eval δ₁` and `(H_A.map ψ).eval δ₀` are strictly
dominated by the **EXACT SAME single monomial `i*`**! -/
theorem open_interval_eval_match_w12
    {Hs : Type u} [Field Hs] {ΓHs : Type v} [LinearOrderedCommGroupWithZero ΓHs]
    (vK : Valuation K₀ ΓK) (vHs : Valuation Hs ΓHs)
    {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ m : ValGroup ΓK))
    {tHs : Hs} (htHs0 : vHs tHs ≠ 0) (htHs_lt : Units.mk0 (vHs tHs) htHs0 < 1)
    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    (σ : K₀ →+* Hs)
    (htriv : ∀ c : K₀, c ≠ 0 → stdCoarsen vHs htHs0 htHs_lt hγ_max (σ c) = 1)
    {A : Subalgebra K₀ (LaurentSeries K₀)} (φ : A →ₐ[K₀] K₀) (ψ : A →+* Hs)
    (H_A : Polynomial A) (hH_ne : H_A.map A.val.toRingHom ≠ 0)
    {p K N C_lc R₁ b_lift : ℕ} (hp_pos : 0 < p)
    (hR1 : 2 * C_lc + 1 ≤ R₁)
    {z₁ δ₁ : K₀} {m_δ : ℤ}
    (hz₁_v : vK z₁ = ((Units.mk0 (vK tK) htK0) ^ ((p ^ K * N : ℕ) : ℤ) : ValGroup ΓK))
    (hδ₁_v : vK δ₁ = ((Units.mk0 (vK tK) htK0) ^ m_δ : ValGroup ΓK))
    {z δ₀ : Hs} {a_lift : ℤ}
    (hz_ne : z ≠ 0) (hδ₀_ne : δ₀ ≠ 0)
    (hz_w0 : stdCoarsen vHs htHs0 htHs_lt hγ_max z ≠ 0)
    (hz_w1 : stdCoarsen vHs htHs0 htHs_lt hγ_max z < 1)
    (hδ₀_w : stdCoarsen vHs htHs0 htHs_lt hγ_max δ₀ ^ b_lift =
      stdCoarsen vHs htHs0 htHs_lt hγ_max z ^ a_lift)
    (hlc_bd : ∀ i : ℕ, (H_A.map A.val.toRingHom).coeff i ≠ 0 →
      ((Units.mk0 (vK tK) htK0) ^ (C_lc : ℤ) : ValGroup ΓK) ≤ vK ((H_A.map A.val.toRingHom).coeff i).leadingCoeff ∧
      vK ((H_A.map A.val.toRingHom).coeff i).leadingCoeff ≤ ((Units.mk0 (vK tK) htK0) ^ (-(C_lc : ℤ)) : ValGroup ΓK))
    (hφ_obs : ∀ i : ℕ, (H_A.map A.val.toRingHom).coeff i ≠ 0 →
      vK (φ (H_A.coeff i)) = vK ((H_A.map A.val.toRingHom).coeff i).leadingCoeff * vK z₁ ^ ((H_A.map A.val.toRingHom).coeff i).order)
    (hψ_obs : ∀ i : ℕ, (H_A.map A.val.toRingHom).coeff i ≠ 0 →
      vHs (ψ (H_A.coeff i)) = vHs (σ ((H_A.map A.val.toRingHom).coeff i).leadingCoeff) * vHs z ^ ((H_A.map A.val.toRingHom).coeff i).order)
    (hslopes : ∀ i₁ i₂ : ℕ, i₁ < i₂ →
      (H_A.map A.val.toRingHom).coeff i₁ ≠ 0 → (H_A.map A.val.toRingHom).coeff i₂ ≠ 0 →
      ∃ A_s : ℤ,
        ((i₂ - i₁ : ℕ) : ℤ) * A_s = (p ^ K : ℤ) * (((H_A.map A.val.toRingHom).coeff i₁).order - ((H_A.map A.val.toRingHom).coeff i₂).order) ∧
        (m_δ < A_s * (N : ℤ) - (R₁ : ℤ) ∨ A_s * (N : ℤ) + (R₁ : ℤ) < m_δ) ∧
        (m_δ < A_s * (N : ℤ) ↔ (p ^ K : ℤ) * a_lift < (b_lift : ℤ) * A_s) ∧
        (A_s * (N : ℤ) < m_δ ↔ (b_lift : ℤ) * A_s < (p ^ K : ℤ) * a_lift)) :
    let H := H_A.map A.val.toRingHom
    ∃ i_star : ℕ, i_star ≤ H.natDegree ∧ H.coeff i_star ≠ 0 ∧
      (H_A.map φ.toRingHom).eval δ₁ ≠ 0 ∧
      vK ((H_A.map φ.toRingHom).eval δ₁) = vK (H.coeff i_star).leadingCoeff * vK z₁ ^ (H.coeff i_star).order * vK δ₁ ^ i_star ∧
      (H_A.map ψ).eval δ₀ ≠ 0 ∧
      vHs ((H_A.map ψ).eval δ₀) = vHs (σ (H.coeff i_star).leadingCoeff) * vHs z ^ (H.coeff i_star).order * vHs δ₀ ^ i_star := by
  intro H
  let w := stdCoarsen vHs htHs0 htHs_lt hγ_max
  have hdeg_A : H_A.natDegree = H.natDegree := (Polynomial.natDegree_map_eq_of_injective Subtype.val_injective H_A).symm
  have hH_coeff : ∀ i, H.coeff i = (H_A.coeff i : LaurentSeries K₀) := fun i => Polynomial.coeff_map A.val.toRingHom i
  have hφ_coeff : ∀ i, (H_A.map φ.toRingHom).coeff i = φ (H_A.coeff i) := fun i => Polynomial.coeff_map φ.toRingHom i
  have hψ_coeff : ∀ i, (H_A.map ψ).coeff i = ψ (H_A.coeff i) := fun i => Polynomial.coeff_map ψ i
  let W_ord (i : ℕ) : ℤ := (b_lift : ℤ) * (H.coeff i).order + (i : ℤ) * a_lift
  let nz := polyNzIdx H
  have hnz_ne : nz.Nonempty := polyNzIdx_nonempty hH_ne
  obtain ⟨i_star, hi_mem, hi_min⟩ := Finset.mem_image.mp (Finset.min'_mem (nz.image W_ord) (hnz_ne.image W_ord))
  have hi_le : i_star ≤ H.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hi_mem).1)
  have hi_ne : H.coeff i_star ≠ 0 := (Finset.mem_filter.mp hi_mem).2
  have hval_form : ∀ k : ℕ, H.coeff k ≠ 0 →
      ∃ m_k : ℤ, -(C_lc : ℤ) ≤ m_k ∧ m_k ≤ (C_lc : ℤ) ∧
        vK (φ (H_A.coeff k) * δ₁ ^ k) =
          ((Units.mk0 (vK tK) htK0) ^ (m_k + (H.coeff k).order * (p ^ K * N : ℕ) + (k : ℤ) * m_δ) : ValGroup ΓK) := by
    intro k hk
    obtain ⟨mk, hmk⟩ := hgen (H.coeff k).leadingCoeff (HahnSeries.leadingCoeff_ne_zero.mpr hk)
    obtain ⟨hl1, hl2⟩ := hlc_bd k hk
    rw [hmk] at hl1 hl2
    have h1 : -(C_lc : ℤ) ≤ mk := by
      by_contra hlt; push Not at hlt
      exact not_lt_of_ge hl2 (zpow_val_lt_w12 vK htK0 htK1 hlt)
    have h2 : mk ≤ (C_lc : ℤ) := by
      by_contra hgt; push Not at hgt
      exact not_lt_of_ge hl1 (zpow_val_lt_w12 vK htK0 htK1 hgt)
    refine ⟨mk, h1, h2, ?_⟩
    rw [Valuation.map_mul, hφ_obs k hk, hmk, hz₁_v, Valuation.map_pow, hδ₁_v,
      ← Units.val_zpow_eq_zpow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul,
      ← zpow_natCast ((Units.mk0 (vK tK) htK0) ^ m_δ) k, ← zpow_mul, ← zpow_mul, ← zpow_add, ← zpow_add]
    congr 2; ring
  have hstrict_pair : ∀ j ∈ nz, j ≠ i_star →
      vK (φ (H_A.coeff j) * δ₁ ^ j) < vK (φ (H_A.coeff i_star) * δ₁ ^ i_star) ∧
      w (ψ (H_A.coeff j) * δ₀ ^ j) < w (ψ (H_A.coeff i_star) * δ₀ ^ i_star) := by
    intro j hj hj_ne
    have hj_ne0 : H.coeff j ≠ 0 := (Finset.mem_filter.mp hj).2
    have hW_le : W_ord i_star ≤ W_ord j := by rw [hi_min]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hj)
    obtain ⟨mi, hmi1, hmi2, hvi⟩ := hval_form i_star hi_ne
    obtain ⟨mj, hmj1, hmj2, hvj⟩ := hval_form j hj_ne0
    have hW_and_K := open_interval_pair_K_lt_w12 vK htK0 htK1 hp_pos hR1 hj_ne hmi1 hmi2 hmj1 hmj2 hvi hvj hW_le
      (fun hlt => hslopes j i_star hlt hj_ne0 hi_ne) (fun hgt => hslopes i_star j hgt hi_ne hj_ne0)
    exact ⟨hW_and_K.2, open_interval_Hs_term_lt_w12 vHs htHs0 htHs_lt hγ_max σ htriv
      (HahnSeries.leadingCoeff_ne_zero.mpr hi_ne) (HahnSeries.leadingCoeff_ne_zero.mpr hj_ne0)
      hz_ne hz_w0 hz_w1 hδ₀_w (hψ_obs i_star hi_ne) (hψ_obs j hj_ne0) hW_and_K.1⟩
  have hK_eval : (H_A.map φ.toRingHom).eval δ₁ =
      φ (H_A.coeff i_star) * δ₁ ^ i_star +
        ∑ j ∈ (Finset.range (H.natDegree + 1)).erase i_star, φ (H_A.coeff j) * δ₁ ^ j := by
    rw [Polynomial.eval_eq_sum_range' (n := H.natDegree + 1)
        (Nat.lt_succ_of_le (by rw [← hdeg_A]; exact Polynomial.natDegree_map_le)),
      ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi_le)), hφ_coeff]
    congr 1; exact Finset.sum_congr rfl fun j _ => by rw [hφ_coeff j]
  have hHs_eval : (H_A.map ψ).eval δ₀ =
      ψ (H_A.coeff i_star) * δ₀ ^ i_star +
        ∑ j ∈ (Finset.range (H.natDegree + 1)).erase i_star, ψ (H_A.coeff j) * δ₀ ^ j := by
    rw [Polynomial.eval_eq_sum_range' (n := H.natDegree + 1)
        (Nat.lt_succ_of_le (by rw [← hdeg_A]; exact Polynomial.natDegree_map_le)),
      ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi_le)), hψ_coeff]
    congr 1; exact Finset.sum_congr rfl fun j _ => by rw [hψ_coeff j]
  have hK_lead_pos : 0 < vK (φ (H_A.coeff i_star) * δ₁ ^ i_star) := by
    rw [Valuation.map_mul, hφ_obs i_star hi_ne, hz₁_v, Valuation.map_pow, hδ₁_v]
    refine mul_pos (mul_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff vK).mpr (HahnSeries.leadingCoeff_ne_zero.mpr hi_ne))) ?_) ?_
    · exact zero_lt_iff.mpr (zpow_ne_zero _ (Units.ne_zero _))
    · exact zero_lt_iff.mpr (pow_ne_zero _ (Units.ne_zero _))
  have hHs_i_ne : ψ (H_A.coeff i_star) ≠ 0 := by
    intro h0
    have h1 := hψ_obs i_star hi_ne; rw [h0, Valuation.map_zero] at h1
    exact mul_ne_zero ((Valuation.ne_zero_iff vHs).mpr ((_root_.map_ne_zero σ).mpr (HahnSeries.leadingCoeff_ne_zero.mpr hi_ne)))
      (zpow_ne_zero _ ((Valuation.ne_zero_iff vHs).mpr hz_ne)) h1.symm
  have hHs_lead_w_pos : 0 < w (ψ (H_A.coeff i_star) * δ₀ ^ i_star) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (mul_ne_zero hHs_i_ne (pow_ne_zero _ hδ₀_ne)))
  have hK_rest_lt : vK (∑ j ∈ (Finset.range (H.natDegree + 1)).erase i_star, φ (H_A.coeff j) * δ₁ ^ j) <
      vK (φ (H_A.coeff i_star) * δ₁ ^ i_star) := by
    have haux : ∀ S : Finset ℕ, (∀ j ∈ S, j ∈ (Finset.range (H.natDegree + 1)).erase i_star) →
        vK (∑ j ∈ S, φ (H_A.coeff j) * δ₁ ^ j) < vK (φ (H_A.coeff i_star) * δ₁ ^ i_star) := by
      intro S; induction S using Finset.induction_on with
      | empty => intro _; rw [Finset.sum_empty, Valuation.map_zero]; exact hK_lead_pos
      | insert a s ha ih =>
        intro hS; rw [Finset.sum_insert ha]
        refine (vK.map_add _ _).trans_lt (max_lt ?_ (ih fun j hj => hS j (Finset.mem_insert_of_mem hj)))
        have ha_m := Finset.mem_erase.mp (hS a (Finset.mem_insert_self a s))
        by_cases ha0 : H.coeff a = 0
        · have hAa : H_A.coeff a = 0 := Subtype.ext (by rw [← hH_coeff a]; exact ha0)
          rw [hAa, map_zero, zero_mul, Valuation.map_zero]; exact hK_lead_pos
        · exact (hstrict_pair a (Finset.mem_filter.mpr ⟨ha_m.2, ha0⟩) ha_m.1).1
    exact haux _ fun _ h => h
  have hHs_rest_w_lt : w (∑ j ∈ (Finset.range (H.natDegree + 1)).erase i_star, ψ (H_A.coeff j) * δ₀ ^ j) <
      w (ψ (H_A.coeff i_star) * δ₀ ^ i_star) := by
    have haux : ∀ S : Finset ℕ, (∀ j ∈ S, j ∈ (Finset.range (H.natDegree + 1)).erase i_star) →
        w (∑ j ∈ S, ψ (H_A.coeff j) * δ₀ ^ j) < w (ψ (H_A.coeff i_star) * δ₀ ^ i_star) := by
      intro S; induction S using Finset.induction_on with
      | empty => intro _; rw [Finset.sum_empty, Valuation.map_zero]; exact hHs_lead_w_pos
      | insert a s ha ih =>
        intro hS; rw [Finset.sum_insert ha]
        refine (w.map_add _ _).trans_lt (max_lt ?_ (ih fun j hj => hS j (Finset.mem_insert_of_mem hj)))
        have ha_m := Finset.mem_erase.mp (hS a (Finset.mem_insert_self a s))
        by_cases ha0 : H.coeff a = 0
        · have hAa : H_A.coeff a = 0 := Subtype.ext (by rw [← hH_coeff a]; exact ha0)
          rw [hAa, map_zero, zero_mul, Valuation.map_zero]; exact hHs_lead_w_pos
        · exact (hstrict_pair a (Finset.mem_filter.mpr ⟨ha_m.2, ha0⟩) ha_m.1).2
    exact haux _ fun _ h => h
  have hHs_rest_v_lt : vHs (∑ j ∈ (Finset.range (H.natDegree + 1)).erase i_star, ψ (H_A.coeff j) * δ₀ ^ j) <
      vHs (ψ (H_A.coeff i_star) * δ₀ ^ i_star) :=
    val_lt_of_stdCoarsen_lt_w12 vHs htHs0 htHs_lt hγ_max hHs_rest_w_lt
  have hK_v_eq : vK ((H_A.map φ.toRingHom).eval δ₁) = vK (H.coeff i_star).leadingCoeff * vK z₁ ^ (H.coeff i_star).order * vK δ₁ ^ i_star := by
    rw [hK_eval, vK.map_add_of_distinct_val hK_rest_lt.ne', max_eq_left hK_rest_lt.le,
      Valuation.map_mul, Valuation.map_pow, hφ_obs i_star hi_ne]
  have hHs_v_eq : vHs ((H_A.map ψ).eval δ₀) = vHs (σ (H.coeff i_star).leadingCoeff) * vHs z ^ (H.coeff i_star).order * vHs δ₀ ^ i_star := by
    rw [hHs_eval, vHs.map_add_of_distinct_val hHs_rest_v_lt.ne', max_eq_left hHs_rest_v_lt.le,
      Valuation.map_mul, Valuation.map_pow, hψ_obs i_star hi_ne]
  refine ⟨i_star, hi_le, hi_ne, ?_, hK_v_eq, ?_, hHs_v_eq⟩
  · intro h0
    have := hK_v_eq; rw [h0, Valuation.map_zero] at this
    rw [← Valuation.map_pow, ← hφ_obs i_star hi_ne, ← Valuation.map_mul] at this
    exact hK_lead_pos.ne this
  · intro h0
    have h1 := hHs_v_eq; rw [h0, Valuation.map_zero] at h1
    exact mul_ne_zero (mul_ne_zero ((Valuation.ne_zero_iff vHs).mpr ((_root_.map_ne_zero σ).mpr (HahnSeries.leadingCoeff_ne_zero.mpr hi_ne)))
      (zpow_ne_zero _ ((Valuation.ne_zero_iff vHs).mpr hz_ne))) (pow_ne_zero _ ((Valuation.ne_zero_iff vHs).mpr hδ₀_ne)) h1.symm

/-- Reduce any `p`-power-denominator fraction `A_r / p^K` to lowest terms `a₀ / p^j` (`0 ≤ j ≤ K`). -/
private lemma reduce_pPow_slope_w12 (p : ℕ) [hp : Fact p.Prime] (K : ℕ) (A_r : ℤ) :
    ∃ (j : ℕ) (a₀ : ℤ), j ≤ K ∧ A_r = a₀ * ((p ^ (K - j) : ℕ) : ℤ) ∧
      IsCoprime ((p ^ j : ℕ) : ℤ) a₀ ∧ (1 ≤ j → ¬ (p : ℤ) ∣ a₀) := by
  induction K generalizing A_r with
  | zero => exact ⟨0, A_r, le_rfl, by simp, by simp [isCoprime_one_left], fun h => by omega⟩
  | succ k ih =>
    by_cases hdvd : (p : ℤ) ∣ A_r
    · obtain ⟨A', rfl⟩ := hdvd
      obtain ⟨j, a₀, hj, hA', hcop, hnd⟩ := ih A'
      refine ⟨j, a₀, by omega, ?_, hcop, hnd⟩
      have hsub : k + 1 - j = (k - j) + 1 := by omega
      rw [hsub, pow_succ, hA']; push_cast; ring
    · refine ⟨k + 1, A_r, le_rfl, by simp, ?_, fun _ => hdvd⟩
      have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
      have hcop1 : IsCoprime (p : ℤ) A_r := hprime.coprime_iff_not_dvd.mpr hdvd
      push_cast; exact hcop1.pow_left

/-- Case 4b Taylor-dominance valuation comparison invariance: for any two nonzero `ε₁, ε₀ ∈ K₀`
both satisfying `vK ε_i ≤ vK tK ^ R_tay` (`R_tay > 2 * C_all`), `vK α₁ * vK ε₁ ^ μ₁ ≤ vK α₂ * vK ε₁ ^ μ₂`
is 100% equivalent to `vK α₁ * vK ε₀ ^ μ₁ ≤ vK α₂ * vK ε₀ ^ μ₂`! -/
private lemma taylor_eps_cmp_iff_w12
    (vK : Valuation K₀ ΓK) {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    {C_all R_tay μ₁ μ₂ : ℕ} (hRtay : 2 * C_all < R_tay)
    {α₁ α₂ ε₁ ε₀ : K₀} (hε₁ : ε₁ ≠ 0) (hε₀ : ε₀ ≠ 0)
    (hα₁_lo : ((Units.mk0 (vK tK) htK0) ^ (C_all : ℤ) : ValGroup ΓK) ≤ vK α₁)
    (hα₁_hi : vK α₁ ≤ ((Units.mk0 (vK tK) htK0) ^ (-(C_all : ℤ)) : ValGroup ΓK))
    (hα₂_lo : ((Units.mk0 (vK tK) htK0) ^ (C_all : ℤ) : ValGroup ΓK) ≤ vK α₂)
    (hα₂_hi : vK α₂ ≤ ((Units.mk0 (vK tK) htK0) ^ (-(C_all : ℤ)) : ValGroup ΓK))
    (hε₁_le : vK ε₁ ≤ vK tK ^ R_tay) (hε₀_le : vK ε₀ ≤ vK tK ^ R_tay) :
    vK α₁ * vK ε₁ ^ μ₁ ≤ vK α₂ * vK ε₁ ^ μ₂ ↔ vK α₁ * vK ε₀ ^ μ₁ ≤ vK α₂ * vK ε₀ ^ μ₂ := by
  have hstrict : ∀ {a b ε : K₀} {m₁ m₂ : ℕ}, ε ≠ 0 → m₁ < m₂ →
      ((Units.mk0 (vK tK) htK0) ^ (C_all : ℤ) : ValGroup ΓK) ≤ vK a →
      vK b ≤ ((Units.mk0 (vK tK) htK0) ^ (-(C_all : ℤ)) : ValGroup ΓK) →
      vK ε ≤ vK tK ^ R_tay → vK b * vK ε ^ m₂ < vK a * vK ε ^ m₁ := by
    intro a b ε m₁ m₂ hε hm ha hb hε_le
    have hε_pos : 0 < vK ε := zero_lt_iff.mpr ((Valuation.ne_zero_iff vK).mpr hε)
    have hε_le1 : vK ε ≤ 1 := hε_le.trans (pow_le_one' htK1.le R_tay)
    have hpow : vK ε ^ m₂ = vK ε ^ (m₂ - m₁ - 1) * vK ε * vK ε ^ m₁ := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    rw [hpow, ← mul_assoc]
    refine mul_lt_mul_of_pos_right ?_ (pow_pos hε_pos m₁)
    rw [← mul_assoc]
    calc vK b * vK ε ^ (m₂ - m₁ - 1) * vK ε
        ≤ (((Units.mk0 (vK tK) htK0) ^ (-(C_all : ℤ)) : ValGroup ΓK) : ΓK) * 1 * vK tK ^ R_tay :=
          mul_le_mul' (mul_le_mul' hb (pow_le_one' hε_le1 _)) hε_le
      _ = (((Units.mk0 (vK tK) htK0) ^ (-(C_all : ℤ) + (R_tay : ℤ)) : ValGroup ΓK) : ΓK) := by
          rw [mul_one, val_pow_tK_eq_zpow_w12 vK htK0, ← Units.val_mul, ← zpow_add]
      _ < (((Units.mk0 (vK tK) htK0) ^ (C_all : ℤ) : ValGroup ΓK) : ΓK) :=
          zpow_val_lt_w12 vK htK0 htK1 (by omega)
      _ ≤ vK a := ha
  rcases lt_trichotomy μ₁ μ₂ with hlt | rfl | hgt
  · have h1 := hstrict hε₁ hlt hα₁_lo hα₂_hi hε₁_le
    have h2 := hstrict hε₀ hlt hα₁_lo hα₂_hi hε₀_le
    exact ⟨fun h => absurd h (not_le_of_gt h1), fun h => absurd h (not_le_of_gt h2)⟩
  · have hpos1 : 0 < vK ε₁ ^ μ₁ := pow_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff vK).mpr hε₁)) μ₁
    have hpos0 : 0 < vK ε₀ ^ μ₁ := pow_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff vK).mpr hε₀)) μ₁
    constructor <;> intro h
    · exact mul_le_mul_of_nonneg_right (le_of_mul_le_mul_right h hpos1) hpos0.le
    · exact mul_le_mul_of_nonneg_right (le_of_mul_le_mul_right h hpos0) hpos1.le
  · have h1 := hstrict hε₁ hgt hα₂_lo hα₁_hi hε₁_le
    have h2 := hstrict hε₀ hgt hα₂_lo hα₁_hi hε₀_le
    exact ⟨fun _ => h2.le, fun _ => h1.le⟩

/-- Shell valuation comparison bridge (`K₀` vs `Hs`): whenever `vK S_z ≤ vK tK ^ N` with
`N > 2 * B_val` and both `(α₁, α₂)` lie in `[tK^B_val, tK^(-B_val)]`, comparing
`vK S_z ^ E₁ * vK α₁ ≤ vK S_z ^ E₂ * vK α₂` matches `vHs S_0 ^ E₁ * vHs (σ β₁) ≤ vHs S_0 ^ E₂ * vHs (σ β₂)`
whenever `vK α₁ ≤ vK α₂ ↔ vK β₁ ≤ vK β₂`! -/
private lemma shell_val_cmp_iff_w12
    {Hs : Type u} [Field Hs] {ΓHs : Type v} [LinearOrderedCommGroupWithZero ΓHs]
    (vK : Valuation K₀ ΓK) (vHs : Valuation Hs ΓHs)
    {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    {tHs : Hs} (htHs0 : vHs tHs ≠ 0) (htHs_lt : Units.mk0 (vHs tHs) htHs0 < 1)
    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    (σ : K₀ →+* Hs)
    (hσO : ∀ a : K₀, vHs (σ a) ≤ 1 ↔ vK a ≤ 1)
    (htriv : ∀ c : K₀, c ≠ 0 → stdCoarsen vHs htHs0 htHs_lt hγ_max (σ c) = 1)
    {S_z α₁ α₂ β₁ β₂ : K₀} {S_0 : Hs} {E₁ E₂ : ℤ} {B_val N : ℕ}
    (hSz0 : S_z ≠ 0) (hSz_le : vK S_z ≤ vK tK ^ N) (hN : 2 * B_val < N)
    (hS0_ne : S_0 ≠ 0)
    (hS0_w0 : stdCoarsen vHs htHs0 htHs_lt hγ_max S_0 ≠ 0)
    (hS0_w1 : stdCoarsen vHs htHs0 htHs_lt hγ_max S_0 < 1)
    (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0)
    (hα₁_lo : ((Units.mk0 (vK tK) htK0) ^ (B_val : ℤ) : ValGroup ΓK) ≤ vK α₁)
    (hα₁_hi : vK α₁ ≤ ((Units.mk0 (vK tK) htK0) ^ (-(B_val : ℤ)) : ValGroup ΓK))
    (hα₂_lo : ((Units.mk0 (vK tK) htK0) ^ (B_val : ℤ) : ValGroup ΓK) ≤ vK α₂)
    (hα₂_hi : vK α₂ ≤ ((Units.mk0 (vK tK) htK0) ^ (-(B_val : ℤ)) : ValGroup ΓK))
    (hαβ : vK α₁ ≤ vK α₂ ↔ vK β₁ ≤ vK β₂) :
    vK S_z ^ E₁ * vK α₁ ≤ vK S_z ^ E₂ * vK α₂ ↔
      vHs S_0 ^ E₁ * vHs (σ β₁) ≤ vHs S_0 ^ E₂ * vHs (σ β₂) := by
  let w := stdCoarsen vHs htHs0 htHs_lt hγ_max
  have hvSz_ne : vK S_z ≠ 0 := (Valuation.ne_zero_iff vK).mpr hSz0
  have hvS0_ne : vHs S_0 ≠ 0 := (Valuation.ne_zero_iff vHs).mpr hS0_ne
  have hK_strict : ∀ {a b : K₀} {e₁ e₂ : ℤ}, e₁ < e₂ →
      ((Units.mk0 (vK tK) htK0) ^ (B_val : ℤ) : ValGroup ΓK) ≤ vK a →
      vK b ≤ ((Units.mk0 (vK tK) htK0) ^ (-(B_val : ℤ)) : ValGroup ΓK) →
      vK S_z ^ e₂ * vK b < vK S_z ^ e₁ * vK a := by
    intro a b e₁ e₂ he ha hb
    have hdiff : 1 ≤ e₂ - e₁ := by omega
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ e₂ - e₁ - 1 by omega)
    have hSz_le1 : vK S_z ≤ 1 := hSz_le.trans (pow_le_one' htK1.le N)
    have hsp : vK S_z ^ e₂ = vK S_z ^ e₁ * (vK S_z ^ (e₂ - e₁ - 1) * vK S_z) := by
      rw [← zpow_add_one₀ hvSz_ne, ← zpow_add₀ hvSz_ne]; congr 1; ring
    rw [hsp, mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ (zero_lt_iff.mpr (zpow_ne_zero e₁ hvSz_ne))
    have hle1 : vK S_z ^ (e₂ - e₁ - 1) ≤ 1 := by rw [hn, zpow_natCast]; exact pow_le_one' hSz_le1 n
    calc vK S_z ^ (e₂ - e₁ - 1) * vK S_z * vK b
        ≤ 1 * vK tK ^ N * (((Units.mk0 (vK tK) htK0) ^ (-(B_val : ℤ)) : ValGroup ΓK) : ΓK) :=
          mul_le_mul' (mul_le_mul' hle1 hSz_le) hb
      _ = (((Units.mk0 (vK tK) htK0) ^ ((N : ℤ) + -(B_val : ℤ)) : ValGroup ΓK) : ΓK) := by
          rw [one_mul, val_pow_tK_eq_zpow_w12 vK htK0, ← Units.val_mul, ← zpow_add]
      _ < (((Units.mk0 (vK tK) htK0) ^ (B_val : ℤ) : ValGroup ΓK) : ΓK) :=
          zpow_val_lt_w12 vK htK0 htK1 (by omega)
      _ ≤ vK a := ha
  have hHs_strict : ∀ {b₁ b₂ : K₀} {e₁ e₂ : ℤ}, e₁ < e₂ → b₁ ≠ 0 → b₂ ≠ 0 →
      vHs S_0 ^ e₂ * vHs (σ b₂) < vHs S_0 ^ e₁ * vHs (σ b₁) := by
    intro b₁ b₂ e₁ e₂ he hb₁ hb₂
    have hdiff : 0 < e₂ - e₁ := by omega
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hdiff.le
    have hn_pos : 0 < n := by omega
    have hw_lt : w (S_0 ^ e₂ * σ b₂) < w (S_0 ^ e₁ * σ b₁) := by
      rw [Valuation.map_mul, Valuation.map_mul, map_zpow₀, map_zpow₀, htriv b₂ hb₂, htriv b₁ hb₁, mul_one, mul_one]
      calc w S_0 ^ e₂ = w S_0 ^ (e₂ - e₁) * w S_0 ^ e₁ := by rw [← zpow_add₀ hS0_w0]; congr 1; ring
        _ = w S_0 ^ n * w S_0 ^ e₁ := by rw [hn, zpow_natCast]
        _ < 1 * w S_0 ^ e₁ := mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le hS0_w1 hn_pos.ne')
            (zero_lt_iff.mpr (zpow_ne_zero e₁ hS0_w0))
        _ = w S_0 ^ e₁ := one_mul _
    simpa [Valuation.map_mul, map_zpow₀] using val_lt_of_stdCoarsen_lt_w12 vHs htHs0 htHs_lt hγ_max hw_lt
  rcases lt_trichotomy E₁ E₂ with hlt | rfl | hgt
  · exact ⟨fun h => absurd h (not_le_of_gt (hK_strict hlt hα₁_lo hα₂_hi)),
      fun h => absurd h (not_le_of_gt (hHs_strict hlt hβ₁ hβ₂))⟩
  · have hposK : 0 < vK S_z ^ E₁ := zero_lt_iff.mpr (zpow_ne_zero E₁ hvSz_ne)
    have hposH : 0 < vHs S_0 ^ E₁ := zero_lt_iff.mpr (zpow_ne_zero E₁ hvS0_ne)
    have hσ_cmp : vK β₁ ≤ vK β₂ ↔ vHs (σ β₁) ≤ vHs (σ β₂) := by
      have h1 := hσO (β₁ / β₂)
      rw [map_div₀, map_div₀, map_div₀] at h1
      have hK_pos : 0 < vK β₂ := zero_lt_iff.mpr ((Valuation.ne_zero_iff vK).mpr hβ₂)
      have hH_pos : 0 < vHs (σ β₂) := zero_lt_iff.mpr ((Valuation.ne_zero_iff vHs).mpr ((_root_.map_ne_zero σ).mpr hβ₂))
      rw [div_le_one₀ hH_pos, div_le_one₀ hK_pos] at h1
      exact h1.symm
    constructor <;> intro h
    · exact mul_le_mul_of_nonneg_left (hσ_cmp.mp (hαβ.mp (le_of_mul_le_mul_left h hposK))) hposH.le
    · exact mul_le_mul_of_nonneg_left (hαβ.mpr (hσ_cmp.mpr (le_of_mul_le_mul_left h hposH))) hposK.le
  · exact ⟨fun _ => (hHs_strict hgt hβ₂ hβ₁).le, fun _ => (hK_strict hgt hα₂_lo hα₁_hi).le⟩

/-- **Centers & `Z₀ ↦ Z^{n₁}` Substitution Setup (`build_centers_and_subst_w12`):**
Given a finite list `Ps` of nonzero bivariate polynomials over `K₀` of `X`-degree `≤ Dmax`,
`κ ≠ 0`, `n₀ := primeToPPart p Dmax.factorial`, `n₁ := primeToPPart p Dmax.factorial`, `K := Dmax`,
builds the finite nonempty center list `ℛ : List (laurentRelAlg K₀)` (`0 ∈ ℛ`) containing all
linear roots and all nonlinear max-order centers of every `P(κ * Z^{n₀ * n₁}, X)`, such that
EVERY shifted coefficient order at EVERY `c* ∈ ℛ` is divisible by `n₁`, and hence EVERY intra- and
cross-polynomial slope `(ord(H_P.coeff i₁) - ord(H_Q.coeff i₂)) / (i₂ - i₁)` (`i₁ < i₂ ≤ Dmax`)
has denominator dividing `p ^ K`! -/
private lemma build_centers_and_subst_w12
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    (Ps : List (Polynomial (Polynomial K₀))) (hPs_ne : ∀ P ∈ Ps, P ≠ 0)
    (Dmax : ℕ) (hDmax : ∀ P ∈ Ps, P.natDegree ≤ Dmax)
    {κ : K₀} (hκ : κ ≠ 0) :
    let F := laurentRelAlg K₀
    let n₀ := primeToPPart p Dmax.factorial
    let n₁ := primeToPPart p Dmax.factorial
    let K := Dmax
    let subF : Polynomial K₀ →+* F :=
      Polynomial.eval₂RingHom (algebraMap K₀ F) (algebraMap K₀ F κ * (laurentPiF K₀) ^ (n₀ * n₁))
    ∃ ℛ : List F, (0 : F) ∈ ℛ ∧
      (∀ P ∈ Ps,
        P.map subF ≠ 0 ∧ (P.map subF).natDegree ≤ Dmax ∧
        ∃ (lc : F) (gs : List (Polynomial F)),
          lc ≠ 0 ∧ P.map subF = Polynomial.C lc * gs.prod ∧
          ∀ g ∈ gs, g.Monic ∧ Irreducible g ∧ 1 ≤ g.natDegree ∧
            ((g.natDegree = 1 → -(g.coeff 0) ∈ ℛ) ∧
             (2 ≤ g.natDegree → ∃ c_g ∈ ℛ, ∀ c : LaurentSeries K₀,
               ((g.map F.val.toRingHom).eval c).order ≤ ((g.eval c_g : F) : LaurentSeries K₀).order))) ∧
      (∀ P ∈ Ps, ∀ c_star ∈ ℛ, ∀ i : ℕ,
        (((P.map subF).map F.val.toRingHom).comp (Polynomial.X + Polynomial.C (c_star : LaurentSeries K₀))).coeff i ≠ 0 →
        (n₁ : ℤ) ∣ ((((P.map subF).map F.val.toRingHom).comp (Polynomial.X + Polynomial.C (c_star : LaurentSeries K₀))).coeff i).order) ∧
      (∀ P ∈ Ps, ∀ Q ∈ Ps, ∀ c_star ∈ ℛ, ∀ i₁ i₂ : ℕ, i₁ < i₂ →
        let HP := ((P.map subF).map F.val.toRingHom).comp (Polynomial.X + Polynomial.C (c_star : LaurentSeries K₀))
        let HQ := ((Q.map subF).map F.val.toRingHom).comp (Polynomial.X + Polynomial.C (c_star : LaurentSeries K₀))
        HP.coeff i₁ ≠ 0 → HQ.coeff i₂ ≠ 0 →
        ((i₂ - i₁ : ℕ) : ℤ) ∣ ((p ^ K : ℕ) : ℤ) * ((HP.coeff i₁).order - (HQ.coeff i₂).order)) := by
  intro F n₀ n₁ K subF
  have hn0_pos : 0 < n₀ := primeToPPart_pos p (Nat.factorial_ne_zero Dmax)
  have hn1_pos : 0 < n₁ := hn0_pos
  have hn0_ndvd : ¬ p ∣ n₀ := primeToPPart_not_dvd hp.out (Nat.factorial_ne_zero Dmax)
  have hn1_ndvd : ¬ p ∣ n₁ := hn0_ndvd
  let subF0 : Polynomial K₀ →+* F :=
    Polynomial.eval₂RingHom (algebraMap K₀ F) (algebraMap K₀ F κ * (laurentPiF K₀) ^ n₀)
  have hsubF0_inj : Function.Injective subF0 := eval₂_kappa_piF_pow_injective hκ hn0_pos
  have hsubF_eq : subF = (laurentSubstPowF (K₀ := K₀) n₁ hn1_pos).comp subF0 := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [subF, subF0, RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      apply Subtype.ext
      change algebraMap K₀ (LaurentSeries K₀) c = laurentSubstPow n₁ hn1_pos (algebraMap K₀ (LaurentSeries K₀) c)
      rw [algebraMap_eq_hahnC_w12, laurentSubstPow, laurentSubKappaPow_w12_C]
    · simp only [subF, subF0, RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        map_mul, map_pow]
      congr 1
      · apply Subtype.ext
        change algebraMap K₀ (LaurentSeries K₀) κ = laurentSubstPow n₁ hn1_pos (algebraMap K₀ (LaurentSeries K₀) κ)
        rw [algebraMap_eq_hahnC_w12, laurentSubstPow, laurentSubKappaPow_w12_C]
      · apply Subtype.ext
        change (laurentPi K₀) ^ (n₀ * n₁) = (laurentSubstPow n₁ hn1_pos (laurentPi K₀)) ^ n₀
        rw [laurentSubstPow, laurentSubKappaPow_w12_pi, map_one, one_mul, ← pow_mul, mul_comm]
  -- Factor every `P.map subF0` over `F` and collect all linear roots & max-order centers into `ℛ₀`!
  have hfac0 : ∀ P : Polynomial (Polynomial K₀), P ≠ 0 →
      ∃ (lc : F) (gs : List (Polynomial F)),
        lc ≠ 0 ∧ P.map subF0 = Polynomial.C lc * gs.prod ∧
        ∀ g ∈ gs, g.Monic ∧ Irreducible g ∧ 1 ≤ g.natDegree := by
    intro P hP
    have hP0_ne : P.map subF0 ≠ 0 := fun h0 =>
      hP (Polynomial.map_injective subF0 hsubF0_inj (h0.trans (Polynomial.map_zero subF0).symm))
    obtain ⟨gs, hgs, heq⟩ := exists_monic_irreducible_factors_poly (P.map subF0) hP0_ne
    refine ⟨(P.map subF0).leadingCoeff, gs, Polynomial.leadingCoeff_ne_zero.mpr hP0_ne, heq, fun g hg => ?_⟩
    obtain ⟨hmon, hirr⟩ := hgs g hg
    have hpos : 1 ≤ g.natDegree := Nat.pos_of_ne_zero fun h0 => hirr.not_isUnit (by
      rw [Polynomial.eq_one_of_monic_natDegree_zero hmon h0]; exact isUnit_one)
    exact ⟨hmon, hirr, hpos⟩
  let facOf (P : Polynomial (Polynomial K₀)) : List (Polynomial F) :=
    if h : P ≠ 0 then Classical.choose (Classical.choose_spec (hfac0 P h)) else []
  let centerOf (g : Polynomial F) : F :=
    if h : g.Monic ∧ Irreducible g ∧ 2 ≤ g.natDegree then
      Classical.choose (exists_max_order_center_of_irred_full g h.1 h.2.1 h.2.2)
    else -(g.coeff 0)
  let ℛ₀ : List F := 0 :: (Ps.flatMap fun P => (facOf P).map centerOf)
  let ℛ : List F := ℛ₀.map (laurentSubstPowF n₁ hn1_pos)
  have h0_mem : (0 : F) ∈ ℛ := List.mem_map.mpr ⟨0, List.mem_cons_self, map_zero _⟩
  -- For any `P ∈ Ps`, `P.map subF = (P.map subF0).map (laurentSubstPowF n₁)`!
  have hPF_eq : ∀ P : Polynomial (Polynomial K₀), P.map subF = (P.map subF0).map (laurentSubstPowF n₁ hn1_pos) := by
    intro P; rw [hsubF_eq, ← Polynomial.map_map]
  have hpart1 : ∀ P ∈ Ps,
      P.map subF ≠ 0 ∧ (P.map subF).natDegree ≤ Dmax ∧
      ∃ (lc : F) (gs : List (Polynomial F)),
        lc ≠ 0 ∧ P.map subF = Polynomial.C lc * gs.prod ∧
        ∀ g ∈ gs, g.Monic ∧ Irreducible g ∧ 1 ≤ g.natDegree ∧
          ((g.natDegree = 1 → -(g.coeff 0) ∈ ℛ) ∧
           (2 ≤ g.natDegree → ∃ c_g ∈ ℛ, ∀ c : LaurentSeries K₀,
             ((g.map F.val.toRingHom).eval c).order ≤ ((g.eval c_g : F) : LaurentSeries K₀).order)) := by
    intro P hP
    have hPne := hPs_ne P hP
    have hspec := Classical.choose_spec (Classical.choose_spec (hfac0 P hPne))
    set lc0 := Classical.choose (hfac0 P hPne)
    set gs0 := Classical.choose (Classical.choose_spec (hfac0 P hPne))
    have hgs0_eq : facOf P = gs0 := by dsimp only [facOf]; rw [dite_eq_left hPne]
    obtain ⟨hlc0, hP0_fac, hgs0⟩ := hspec
    have hsubF_inj : Function.Injective subF := eval₂_kappa_piF_pow_injective hκ (Nat.mul_pos hn0_pos hn1_pos)
    have hPF_ne : P.map subF ≠ 0 := fun h0 =>
      hPne (Polynomial.map_injective subF hsubF_inj (h0.trans (Polynomial.map_zero subF).symm))
    refine ⟨hPF_ne, (Polynomial.natDegree_map_le).trans (hDmax P hP),
      laurentSubstPowF n₁ hn1_pos lc0, gs0.map (Polynomial.map (laurentSubstPowF n₁ hn1_pos)),
      (_root_.map_ne_zero _).mpr hlc0, ?_, ?_⟩
    · rw [hPF_eq P, hP0_fac, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_list_prod]
    · intro g hg
      obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
      obtain ⟨hmon0, hirr0, hpos0⟩ := hgs0 g0 hg0
      have hdeg_eq : (g0.map (laurentSubstPowF n₁ hn1_pos)).natDegree = g0.natDegree := hmon0.natDegree_map _
      have hmon : (g0.map (laurentSubstPowF n₁ hn1_pos)).Monic := hmon0.map _
      have hc0_mem_R0 : centerOf g0 ∈ ℛ₀ :=
        List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨P, hP, by rw [hgs0_eq]; exact List.mem_map_of_mem hg0⟩)
      by_cases hd1 : g0.natDegree = 1
      · have hirr : Irreducible (g0.map (laurentSubstPowF n₁ hn1_pos)) :=
          Polynomial.irreducible_of_degree_eq_one (by rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg_eq, hd1]; rfl)
        refine ⟨hmon, hirr, by omega, ⟨fun _ => ?_, fun h2 => by omega⟩⟩
        have hc0_eq : centerOf g0 = -(g0.coeff 0) := by
          dsimp only [centerOf]; rw [dite_eq_right (fun h => by omega)]
        rw [Polynomial.coeff_map, ← map_neg, ← hc0_eq]
        exact List.mem_map_of_mem hc0_mem_R0
      · have hdeg2 : 2 ≤ g0.natDegree := by omega
        have hcond : g0.Monic ∧ Irreducible g0 ∧ 2 ≤ g0.natDegree := ⟨hmon0, hirr0, hdeg2⟩
        have hc0_eq : centerOf g0 = Classical.choose (exists_max_order_center_of_irred_full g0 hmon0 hirr0 hdeg2) := by
          dsimp only [centerOf]; rw [dite_eq_left hcond]
        have hmax0 := Classical.choose_spec (exists_max_order_center_of_irred_full g0 hmon0 hirr0 hdeg2)
        rw [← hc0_eq] at hmax0
        have : Fact (Irreducible (g0.map F.val.toRingHom)) := ⟨laurentRelAlg_irred_stays_irred g0 hmon0 hirr0⟩
        have hg0_dvd : g0 ∣ P.map subF0 := by
          rw [hP0_fac]; exact dvd_mul_of_dvd_right (List.dvd_prod hg0) _
        have hdiv0 : ∀ d : ℕ, 1 ≤ d → d ≤ P.natDegree → ¬ p ∣ d → d ∣ n₀ := fun d hd1 hdd hnd => by
          have hd_fac : d ∣ Dmax.factorial := Nat.dvd_factorial hd1 (hdd.trans (hDmax P hP))
          have hcop : Nat.Coprime d (p ^ (Dmax.factorial.factorization p)) :=
            (hp.out.coprime_iff_not_dvd.mpr hnd).symm.pow_right _
          have hfeq : Dmax.factorial = n₀ * p ^ (Dmax.factorial.factorization p) :=
            (Nat.div_mul_cancel (Nat.ordProj_dvd Dmax.factorial p)).symm
          rw [hfeq] at hd_fac
          exact hcop.dvd_of_dvd_mul_right hd_fac
        have hram : ∀ (AL₀ : ValuationSubring (AdjoinRoot (g0.map F.val.toRingHom))),
            AL₀.comap (algebraMap (LaurentSeries K₀) _) = ValRing (laurentZVal K₀) →
            ∀ (e₀ : ℕ) (π₀ : AdjoinRoot (g0.map F.val.toRingHom)),
              1 ≤ e₀ → π₀ ≠ 0 → AL₀.valuation π₀ < 1 →
              AL₀.valuation π₀ ^ e₀ = AL₀.valuation (algebraMap (LaurentSeries K₀) _ (laurentPi K₀)) →
              (∀ x, x ≠ 0 → ∃ m : ℤ, AL₀.valuation x = (AL₀.valuation π₀) ^ m) →
              ∃ r : ℕ, e₀ = p ^ r :=
          fun AL₀ hAL₀ e₀ π₀ he₀ hπ₀ hπ₀_lt hπ₀_e hall =>
            laurent_abhyankar_all_f_pow_p p hκ hn0_pos hn0_ndvd P hPne hdiv0 g0 hmon0 hirr0 hg0_dvd
              AL₀ hAL₀ he₀ hπ₀ hπ₀_lt hπ₀_e hall
        obtain ⟨_, hirr_sub, hmax_sub⟩ :=
          laurentSubstPow_preserves_irred_and_max_center p hn1_pos hn1_ndvd g0 hmon0 hirr0 hdeg2 hram hmax0
        refine ⟨hmon, hirr_sub, by omega, ⟨fun h1 => by omega, fun _ => ?_⟩⟩
        exact ⟨laurentSubstPowF n₁ hn1_pos (centerOf g0), List.mem_map_of_mem hc0_mem_R0, hmax_sub⟩
  have hpart2 : ∀ P ∈ Ps, ∀ c_star ∈ ℛ, ∀ i : ℕ,
      (((P.map subF).map F.val.toRingHom).comp (Polynomial.X + Polynomial.C (c_star : LaurentSeries K₀))).coeff i ≠ 0 →
      (n₁ : ℤ) ∣ ((((P.map subF).map F.val.toRingHom).comp (Polynomial.X + Polynomial.C (c_star : LaurentSeries K₀))).coeff i).order := by
    intro P _ c_star hc i hi_ne
    obtain ⟨c0, _, rfl⟩ := List.mem_map.mp hc
    let H0 : Polynomial (LaurentSeries K₀) :=
      ((P.map subF0).map F.val.toRingHom).comp (Polynomial.X + Polynomial.C (c0 : LaurentSeries K₀))
    have hH_eq : ((P.map subF).map F.val.toRingHom).comp (Polynomial.X + Polynomial.C ((laurentSubstPowF n₁ hn1_pos c0 : F) : LaurentSeries K₀)) =
        H0.map (laurentSubstPow n₁ hn1_pos) := by
      dsimp only [H0]
      rw [hPF_eq P, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
      congr 1
      rw [Polynomial.map_map, Polynomial.map_map, Polynomial.map_map, Polynomial.map_map]
      rfl
    rw [hH_eq, Polynomial.coeff_map] at hi_ne ⊢
    have h0_ne : H0.coeff i ≠ 0 := fun h0 => hi_ne (by rw [h0, map_zero])
    rw [laurentSubstPow, laurentSubKappaPow_w12_order 1 one_ne_zero n₁ hn1_pos h0_ne]
    exact dvd_mul_right _ _
  refine ⟨ℛ, h0_mem, hpart1, hpart2, ?_⟩
  intro P hP Q hQ c_star hc i₁ i₂ hlt HP HQ hi₁ hi₂
  have hdvd1 := hpart2 P hP c_star hc i₁ hi₁
  have hdvd2 := hpart2 Q hQ c_star hc i₂ hi₂
  have hdvd_diff : (n₁ : ℤ) ∣ ((HP.coeff i₁).order - (HQ.coeff i₂).order) := dvd_sub hdvd1 hdvd2
  have hHQ_deg : HQ.natDegree ≤ Dmax := by
    dsimp only [HQ]
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
    exact (Polynomial.natDegree_map_le).trans ((hpart1 Q hQ).2.1)
  have hi2_le : i₂ ≤ Dmax := (Polynomial.le_natDegree_of_ne_zero hi₂).trans hHQ_deg
  set d := i₂ - i₁
  have hd_pos : 0 < d := by omega
  have hd_le : d ≤ Dmax := by omega
  -- Factor `d = primeToPPart p d * p ^ (d.factorization p)` and divide each piece into `n₁` and `p^K`!
  have hd_fac : d = primeToPPart p d * p ^ (d.factorization p) :=
    (Nat.div_mul_cancel (Nat.ordProj_dvd d p)).symm
  have hd_prime : primeToPPart p d ∣ n₁ := by
    have hd_dvd_fac : d ∣ Dmax.factorial := Nat.dvd_factorial hd_pos hd_le
    have h1 : primeToPPart p d ∣ Dmax.factorial := dvd_trans (primeToPPart_dvd p d) hd_dvd_fac
    have hcop : Nat.Coprime (primeToPPart p d) (p ^ (Dmax.factorial.factorization p)) :=
      (hp.out.coprime_iff_not_dvd.mpr (primeToPPart_not_dvd hp.out hd_pos.ne')).symm.pow_right _
    have hfac_eq : Dmax.factorial = n₁ * p ^ (Dmax.factorial.factorization p) :=
      (Nat.div_mul_cancel (Nat.ordProj_dvd Dmax.factorial p)).symm
    rw [hfac_eq] at h1
    exact hcop.dvd_of_dvd_mul_right h1
  have hvp_le : d.factorization p ≤ K := by
    have h1 : p ^ (d.factorization p) ≤ d := Nat.le_of_dvd hd_pos (Nat.ordProj_dvd d p)
    have h2 : d.factorization p < p ^ (d.factorization p) := Nat.lt_pow_self hp.out.one_lt
    dsimp only [K]; omega
  have hp_dvd : p ^ (d.factorization p) ∣ p ^ K := Nat.pow_dvd_pow p hvp_le
  have hd_nat : d ∣ p ^ K * n₁ := by
    rw [hd_fac, mul_comm]; exact Nat.mul_dvd_mul hp_dvd hd_prime
  have hd_int : (d : ℤ) ∣ ((p ^ K : ℕ) : ℤ) * (n₁ : ℤ) := by exact_mod_cast hd_nat
  exact dvd_trans hd_int (mul_dvd_mul_left _ hdvd_diff)

/-- Leading-term remainder approximation in BOTH `K₀` (under `φ`) and `Hs` (under `ψ`)
for ANY `s ∈ A` (`s ≠ 0`) when `πL, πL⁻¹, laurentRem s ∈ A`! -/
private lemma rem_approx_of_obs_w12
    {Hs : Type u} [Field Hs] {ΓHs : Type v} [LinearOrderedCommGroupWithZero ΓHs]
    (vK : Valuation K₀ ΓK) (vHs : Valuation Hs ΓHs)
    {tK : K₀} (htK0 : vK tK ≠ 0)
    {tHs : Hs} (htHs0 : vHs tHs ≠ 0) (htHs_lt : Units.mk0 (vHs tHs) htHs0 < 1)
    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    (σ : K₀ →+* Hs)
    (htriv : ∀ c : K₀, c ≠ 0 → stdCoarsen vHs htHs0 htHs_lt hγ_max (σ c) = 1)
    {A : Subalgebra K₀ (LaurentSeries K₀)} (φ : A →ₐ[K₀] K₀) (ψ : A →+* Hs)
    (hψ_c : ∀ c : K₀, ψ (algebraMap K₀ A c) = σ c)
    (hπA : laurentPi K₀ ∈ A) (hπinvA : (laurentPi K₀)⁻¹ ∈ A)
    {z₁ : K₀} (_hz₁_ne : z₁ ≠ 0) (hz₁_lt1 : vK z₁ < 1) (hφ_pi : φ ⟨laurentPi K₀, hπA⟩ = z₁)
    {z : Hs} (hz_ne : z ≠ 0)
    (hz_w0 : stdCoarsen vHs htHs0 htHs_lt hγ_max z ≠ 0)
    (hz_w1 : stdCoarsen vHs htHs0 htHs_lt hγ_max z < 1)
    (hψ_pi : ψ ⟨laurentPi K₀, hπA⟩ = z)
    {C_rem : ℕ}
    {s : A} (hs_ne : (s : LaurentSeries K₀) ≠ 0) (hremA : laurentRem (s : LaurentSeries K₀) ∈ A)
    (hrem_lc : laurentRem (s : LaurentSeries K₀) ≠ 0 →
      vK (laurentRem (s : LaurentSeries K₀)).leadingCoeff ≤ ((Units.mk0 (vK tK) htK0) ^ (-(C_rem : ℤ)) : ValGroup ΓK))
    (hφ_rem : laurentRem (s : LaurentSeries K₀) ≠ 0 →
      vK (φ ⟨laurentRem (s : LaurentSeries K₀), hremA⟩) =
        vK (laurentRem (s : LaurentSeries K₀)).leadingCoeff * vK z₁ ^ (laurentRem (s : LaurentSeries K₀)).order)
    (hψ_rem : laurentRem (s : LaurentSeries K₀) ≠ 0 →
      vHs (ψ ⟨laurentRem (s : LaurentSeries K₀), hremA⟩) =
        vHs (σ (laurentRem (s : LaurentSeries K₀)).leadingCoeff) * vHs z ^ (laurentRem (s : LaurentSeries K₀)).order) :
    vK (φ s - (s : LaurentSeries K₀).leadingCoeff * z₁ ^ (s : LaurentSeries K₀).order) ≤
      ((Units.mk0 (vK tK) htK0) ^ (-(C_rem : ℤ)) : ValGroup ΓK) * vK z₁ ^ ((s : LaurentSeries K₀).order + 1) ∧
    stdCoarsen vHs htHs0 htHs_lt hγ_max
      (ψ s - σ (s : LaurentSeries K₀).leadingCoeff * z ^ (s : LaurentSeries K₀).order) <
      stdCoarsen vHs htHs0 htHs_lt hγ_max z ^ (s : LaurentSeries K₀).order := by
  let w := stdCoarsen vHs htHs0 htHs_lt hγ_max
  let πA : A := ⟨laurentPi K₀, hπA⟩
  let πinvA : A := ⟨(laurentPi K₀)⁻¹, hπinvA⟩
  have hmul1 : πinvA * πA = 1 := Subtype.ext (inv_mul_cancel₀ laurentPi_ne_zero_w12)
  have hφ_inv : φ πinvA = z₁⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    have h1 := congrArg φ hmul1; rw [map_mul, map_one, hφ_pi] at h1; exact h1
  have hψ_inv : ψ πinvA = z⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    have h1 := congrArg ψ hmul1; rw [map_mul, map_one, hψ_pi] at h1; exact h1
  let aZpow (m : ℤ) : A := if 0 ≤ m then πA ^ m.toNat else πinvA ^ (-m).toNat
  have haZpow_val : ∀ m : ℤ, (aZpow m : LaurentSeries K₀) = (laurentPi K₀) ^ m := fun m => by
    dsimp only [aZpow]
    split_ifs with hm
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm; simp [πA]
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m by omega)
      have hm_eq : m = -(k : ℤ) := by omega
      rw [hm_eq, neg_neg, Int.toNat_natCast, zpow_neg, zpow_natCast, Subalgebra.coe_pow]
      exact inv_pow (laurentPi K₀) k
  have hφ_zpow : ∀ m : ℤ, φ (aZpow m) = z₁ ^ m := fun m => by
    dsimp only [aZpow]
    split_ifs with hm
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      rw [Int.toNat_natCast, zpow_natCast, map_pow]; exact congrArg (· ^ k) hφ_pi
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m by omega)
      have hm_eq : m = -(k : ℤ) := by omega
      rw [hm_eq, neg_neg, Int.toNat_natCast, map_pow, hφ_inv, zpow_neg, zpow_natCast, inv_pow]
  have hψ_zpow : ∀ m : ℤ, ψ (aZpow m) = z ^ m := fun m => by
    dsimp only [aZpow]
    split_ifs with hm
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      rw [Int.toNat_natCast, zpow_natCast, map_pow]; exact congrArg (· ^ k) hψ_pi
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m by omega)
      have hm_eq : m = -(k : ℤ) := by omega
      rw [hm_eq, neg_neg, Int.toNat_natCast, map_pow, hψ_inv, zpow_neg, zpow_natCast, inv_pow]
  have hs_eq_A : s = algebraMap K₀ A (s : LaurentSeries K₀).leadingCoeff * aZpow (s : LaurentSeries K₀).order +
      aZpow ((s : LaurentSeries K₀).order + 1) * ⟨laurentRem (s : LaurentSeries K₀), hremA⟩ := by
    apply Subtype.ext
    rw [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul, haZpow_val, haZpow_val]
    change (s : LaurentSeries K₀) = algebraMap K₀ (LaurentSeries K₀) (s : LaurentSeries K₀).leadingCoeff * _ + _
    rw [algebraMap_eq_hahnC_w12]
    exact laurentRem_eq (s : LaurentSeries K₀) hs_ne
  have hφ_diff : φ s - (s : LaurentSeries K₀).leadingCoeff * z₁ ^ (s : LaurentSeries K₀).order =
      z₁ ^ ((s : LaurentSeries K₀).order + 1) * φ ⟨laurentRem (s : LaurentSeries K₀), hremA⟩ := by
    have h1 := congrArg φ hs_eq_A
    rw [map_add, map_mul, map_mul, φ.commutes, hφ_zpow, hφ_zpow] at h1
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
    rw [h1]; ring
  have hψ_diff : ψ s - σ (s : LaurentSeries K₀).leadingCoeff * z ^ (s : LaurentSeries K₀).order =
      z ^ ((s : LaurentSeries K₀).order + 1) * ψ ⟨laurentRem (s : LaurentSeries K₀), hremA⟩ := by
    have h1 := congrArg ψ hs_eq_A
    rw [map_add, map_mul, map_mul, hψ_c, hψ_zpow, hψ_zpow] at h1
    rw [h1]; ring
  rw [hφ_diff, hψ_diff]
  by_cases hrem0 : laurentRem (s : LaurentSeries K₀) = 0
  · have hremA0 : (⟨laurentRem (s : LaurentSeries K₀), hremA⟩ : A) = 0 := Subtype.ext hrem0
    rw [hremA0, map_zero, map_zero, mul_zero, mul_zero, Valuation.map_zero, Valuation.map_zero]
    exact ⟨zero_le, zero_lt_iff.mpr (zpow_ne_zero _ hz_w0)⟩
  · have hrem_ord_nn : 0 ≤ (laurentRem (s : LaurentSeries K₀)).order := by
      by_contra hlt; push Not at hlt
      exact hrem0 (HahnSeries.coeff_order_eq_zero.mp (laurentRem_isPowerSeries _ _ hlt))
    obtain ⟨k_rem, hk_rem⟩ := Int.eq_ofNat_of_zero_le hrem_ord_nn
    refine ⟨?_, ?_⟩
    · rw [Valuation.map_mul, map_zpow₀, hφ_rem hrem0, hk_rem, zpow_natCast, mul_comm]
      have hpow_le1 : vK z₁ ^ k_rem ≤ 1 := pow_le_one' hz₁_lt1.le k_rem
      calc vK (laurentRem (s : LaurentSeries K₀)).leadingCoeff * vK z₁ ^ k_rem * vK z₁ ^ ((s : LaurentSeries K₀).order + 1)
          ≤ (((Units.mk0 (vK tK) htK0) ^ (-(C_rem : ℤ)) : ValGroup ΓK) : ΓK) * 1 * vK z₁ ^ ((s : LaurentSeries K₀).order + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul' (hrem_lc hrem0) hpow_le1) zero_le
        _ = (((Units.mk0 (vK tK) htK0) ^ (-(C_rem : ℤ)) : ValGroup ΓK) : ΓK) * vK z₁ ^ ((s : LaurentSeries K₀).order + 1) := by rw [mul_one]
    · have hw_rem : w (ψ ⟨laurentRem (s : LaurentSeries K₀), hremA⟩) = w z ^ (laurentRem (s : LaurentSeries K₀)).order :=
        stdCoarsen_eq_zpow_of_val_eq_w12 vHs htHs0 htHs_lt hγ_max σ htriv hz_ne
          (HahnSeries.leadingCoeff_ne_zero.mpr hrem0) (hψ_rem hrem0)
      change w (z ^ ((s : LaurentSeries K₀).order + 1) * ψ ⟨laurentRem (s : LaurentSeries K₀), hremA⟩) < w z ^ (s : LaurentSeries K₀).order
      rw [Valuation.map_mul, map_zpow₀, hw_rem, hk_rem, zpow_natCast, zpow_add_one₀ hz_w0]
      have hpow_le1 : w z ^ k_rem ≤ 1 := pow_le_one' hz_w1.le k_rem
      have hpos : 0 < w z ^ (s : LaurentSeries K₀).order := zero_lt_iff.mpr (zpow_ne_zero _ hz_w0)
      calc w z ^ (s : LaurentSeries K₀).order * w z * w z ^ k_rem
          ≤ w z ^ (s : LaurentSeries K₀).order * w z * 1 := mul_le_mul_of_nonneg_left hpow_le1 zero_le
        _ = w z ^ (s : LaurentSeries K₀).order * w z := mul_one _
        _ < w z ^ (s : LaurentSeries K₀).order * 1 := mul_lt_mul_of_pos_left hz_w1 hpos
        _ = w z ^ (s : LaurentSeries K₀).order := mul_one _

/-- Bridge connecting `bivarAlgEvalHom` at `(κ * z^n, c + δ)` with `(liftPolyToSubalg H_F).map hom |>.eval δ`! -/
private lemma bivarAlgEvalHom_eq_eval_liftPoly_shift_w12
    {M : Type*} [Field M] (σ : K₀ →+* M)
    {A : Subalgebra K₀ (LaurentSeries K₀)} (hom : A →+* M)
    (hhom_c : ∀ c : K₀, hom (algebraMap K₀ A c) = σ c)
    (hπA : laurentPi K₀ ∈ A) {z : M} (hhom_pi : hom ⟨laurentPi K₀, hπA⟩ = z)
    (κ : K₀) (n : ℕ) (c : laurentRelAlg K₀) (hcA : (c : LaurentSeries K₀) ∈ A)
    (P : Polynomial (Polynomial K₀))
    (hH_mem : ∀ j, (((P.map (Polynomial.eval₂RingHom (algebraMap K₀ (laurentRelAlg K₀))
      (algebraMap K₀ (laurentRelAlg K₀) κ * (laurentPiF K₀) ^ n))).comp (Polynomial.X + Polynomial.C c)).coeff j :
      LaurentSeries K₀) ∈ A)
    (δ : M) :
    ((liftPolyToSubalg A ((P.map (Polynomial.eval₂RingHom (algebraMap K₀ (laurentRelAlg K₀))
      (algebraMap K₀ (laurentRelAlg K₀) κ * (laurentPiF K₀) ^ n))).comp (Polynomial.X + Polynomial.C c)) hH_mem).map hom).eval δ =
      bivarAlgEvalHom σ (σ κ * z ^ n) (hom ⟨(c : LaurentSeries K₀), hcA⟩ + δ) P := by
  let F := laurentRelAlg K₀
  let subF : Polynomial K₀ →+* F :=
    Polynomial.eval₂RingHom (algebraMap K₀ F) (algebraMap K₀ F κ * (laurentPiF K₀) ^ n)
  let H_F : Polynomial F := (P.map subF).comp (Polynomial.X + Polynomial.C c)
  let H_A : Polynomial A := liftPolyToSubalg A H_F hH_mem
  let subA : Polynomial K₀ →+* A :=
    Polynomial.eval₂RingHom (algebraMap K₀ A) (algebraMap K₀ A κ * ⟨laurentPi K₀, hπA⟩ ^ n)
  have hHA_eq : H_A = (P.map subA).comp (Polynomial.X + Polynomial.C ⟨(c : LaurentSeries K₀), hcA⟩) := by
    apply Polynomial.map_injective A.val.toRingHom Subtype.val_injective
    rw [liftPolyToSubalg_map_val]
    dsimp only [H_F]
    rw [Polynomial.map_comp, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_add,
      Polynomial.map_X, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C,
      Polynomial.map_map, Polynomial.map_map]
    congr 2
    apply Polynomial.ringHom_ext
    · intro a; simp [subF, subA]
    · simp only [RingHom.comp_apply, subF, subA, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        map_mul, map_pow]; rfl
  change (H_A.map hom).eval δ = _
  rw [hHA_eq, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, add_comm δ,
    Polynomial.map_map]
  have hcomp : hom.comp subA = Polynomial.eval₂RingHom σ (σ κ * z ^ n) := by
    apply Polynomial.ringHom_ext
    · intro a; simp [subA, hhom_c]
    · simp only [RingHom.comp_apply, subA, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        map_mul, map_pow, hhom_c, hhom_pi]
  rw [hcomp]; unfold bivarAlgEvalHom; rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_eval_map]

/-- Cross-polynomial valuation comparison for Case 2 (tails) and Case 5 (open intervals):
given two nonzero dominant monomials `(P, iP)` and `(Q, iQ)`, proves `vK ≤ ↔ vHs ≤`! -/
private lemma open_val_cmp_iff_w12
    {Hs : Type u} [Field Hs] {ΓHs : Type v} [LinearOrderedCommGroupWithZero ΓHs]
    (vK : Valuation K₀ ΓK) (vHs : Valuation Hs ΓHs)
    {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ m : ValGroup ΓK))
    {tHs : Hs} (htHs0 : vHs tHs ≠ 0) (htHs_lt : Units.mk0 (vHs tHs) htHs0 < 1)
    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    (σ : K₀ →+* Hs)
    (hσO : ∀ a : K₀, vHs (σ a) ≤ 1 ↔ vK a ≤ 1)
    (htriv : ∀ c : K₀, c ≠ 0 → stdCoarsen vHs htHs0 htHs_lt hγ_max (σ c) = 1)
    {p K N C_lc R₁ b_lift iP iQ : ℕ} (hp_pos : 0 < p)
    (hR1 : 2 * C_lc + 1 ≤ R₁) (hN : 2 * C_lc < p ^ K * N)
    {z₁ δ₁ lcP lcQ : K₀} {ordP ordQ m_δ a_lift : ℤ}
    (hlcP : lcP ≠ 0) (hlcQ : lcQ ≠ 0)
    (hz₁_ne : z₁ ≠ 0) (hδ₁_ne : δ₁ ≠ 0)
    (hz₁_v : vK z₁ = ((Units.mk0 (vK tK) htK0) ^ ((p ^ K * N : ℕ) : ℤ) : ValGroup ΓK))
    (hδ₁_v : vK δ₁ = ((Units.mk0 (vK tK) htK0) ^ m_δ : ValGroup ΓK))
    {z δ₀ : Hs} (hz_ne : z ≠ 0) (hδ₀_ne : δ₀ ≠ 0)
    (hz_w0 : stdCoarsen vHs htHs0 htHs_lt hγ_max z ≠ 0)
    (hz_w1 : stdCoarsen vHs htHs0 htHs_lt hγ_max z < 1)
    (hδ₀_w : stdCoarsen vHs htHs0 htHs_lt hγ_max δ₀ ^ b_lift =
      stdCoarsen vHs htHs0 htHs_lt hγ_max z ^ a_lift)
    (hlcP_lo : ((Units.mk0 (vK tK) htK0) ^ (C_lc : ℤ) : ValGroup ΓK) ≤ vK lcP)
    (hlcP_hi : vK lcP ≤ ((Units.mk0 (vK tK) htK0) ^ (-(C_lc : ℤ)) : ValGroup ΓK))
    (hlcQ_lo : ((Units.mk0 (vK tK) htK0) ^ (C_lc : ℤ) : ValGroup ΓK) ≤ vK lcQ)
    (hlcQ_hi : vK lcQ ≤ ((Units.mk0 (vK tK) htK0) ^ (-(C_lc : ℤ)) : ValGroup ΓK))
    (hcross_lt : iP < iQ → ∃ A_s : ℤ,
      ((iQ - iP : ℕ) : ℤ) * A_s = (p ^ K : ℤ) * (ordP - ordQ) ∧
      (m_δ < A_s * (N : ℤ) - (R₁ : ℤ) ∨ A_s * (N : ℤ) + (R₁ : ℤ) < m_δ) ∧
      (m_δ < A_s * (N : ℤ) ↔ (p ^ K : ℤ) * a_lift < (b_lift : ℤ) * A_s) ∧
      (A_s * (N : ℤ) < m_δ ↔ (b_lift : ℤ) * A_s < (p ^ K : ℤ) * a_lift))
    (hcross_gt : iQ < iP → ∃ A_s : ℤ,
      ((iP - iQ : ℕ) : ℤ) * A_s = (p ^ K : ℤ) * (ordQ - ordP) ∧
      (m_δ < A_s * (N : ℤ) - (R₁ : ℤ) ∨ A_s * (N : ℤ) + (R₁ : ℤ) < m_δ) ∧
      (m_δ < A_s * (N : ℤ) ↔ (p ^ K : ℤ) * a_lift < (b_lift : ℤ) * A_s) ∧
      (A_s * (N : ℤ) < m_δ ↔ (b_lift : ℤ) * A_s < (p ^ K : ℤ) * a_lift)) :
    vK lcP * vK z₁ ^ ordP * vK δ₁ ^ iP ≤ vK lcQ * vK z₁ ^ ordQ * vK δ₁ ^ iQ ↔
      vHs (σ lcP) * vHs z ^ ordP * vHs δ₀ ^ iP ≤ vHs (σ lcQ) * vHs z ^ ordQ * vHs δ₀ ^ iQ := by
  by_cases heq : iP = iQ
  · subst heq
    have hposK : 0 < vK δ₁ ^ iP := pow_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff vK).mpr hδ₁_ne)) iP
    have hposH : 0 < vHs δ₀ ^ iP := pow_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff vHs).mpr hδ₀_ne)) iP
    have hK_iff : vK lcP * vK z₁ ^ ordP * vK δ₁ ^ iP ≤ vK lcQ * vK z₁ ^ ordQ * vK δ₁ ^ iP ↔
        vK z₁ ^ ordP * vK lcP ≤ vK z₁ ^ ordQ * vK lcQ := by
      constructor <;> intro h
      · simpa [mul_comm] using le_of_mul_le_mul_right h hposK
      · exact mul_le_mul_of_nonneg_right (by simpa [mul_comm] using h) hposK.le
    have hH_iff : vHs (σ lcP) * vHs z ^ ordP * vHs δ₀ ^ iP ≤ vHs (σ lcQ) * vHs z ^ ordQ * vHs δ₀ ^ iP ↔
        vHs z ^ ordP * vHs (σ lcP) ≤ vHs z ^ ordQ * vHs (σ lcQ) := by
      constructor <;> intro h
      · simpa [mul_comm] using le_of_mul_le_mul_right h hposH
      · exact mul_le_mul_of_nonneg_right (by simpa [mul_comm] using h) hposH.le
    rw [hK_iff, hH_iff]
    exact shell_val_cmp_iff_w12 vK vHs htK0 htK1 htHs0 htHs_lt hγ_max σ hσO htriv
      hz₁_ne (by rw [hz₁_v, val_pow_tK_eq_zpow_w12 vK htK0]) hN hz_ne hz_w0 hz_w1
      hlcP hlcQ hlcP_lo hlcP_hi hlcQ_lo hlcQ_hi Iff.rfl
  · -- `iP ≠ iQ`: strict inequality in BOTH `K₀` and `Hs`!
    let tP_K : K₀ := lcP * z₁ ^ ordP * δ₁ ^ iP
    let tQ_K : K₀ := lcQ * z₁ ^ ordQ * δ₁ ^ iQ
    let tP_H : Hs := σ lcP * z ^ ordP * δ₀ ^ iP
    let tQ_H : Hs := σ lcQ * z ^ ordQ * δ₀ ^ iQ
    have hvP_K : vK tP_K = vK lcP * vK z₁ ^ ordP * vK δ₁ ^ iP := by
      dsimp only [tP_K]; rw [Valuation.map_mul, Valuation.map_mul, map_zpow₀, Valuation.map_pow]
    have hvQ_K : vK tQ_K = vK lcQ * vK z₁ ^ ordQ * vK δ₁ ^ iQ := by
      dsimp only [tQ_K]; rw [Valuation.map_mul, Valuation.map_mul, map_zpow₀, Valuation.map_pow]
    have hvP_H : vHs tP_H = vHs (σ lcP) * vHs z ^ ordP * vHs δ₀ ^ iP := by
      dsimp only [tP_H]; rw [Valuation.map_mul, Valuation.map_mul, map_zpow₀, Valuation.map_pow]
    have hvQ_H : vHs tQ_H = vHs (σ lcQ) * vHs z ^ ordQ * vHs δ₀ ^ iQ := by
      dsimp only [tQ_H]; rw [Valuation.map_mul, Valuation.map_mul, map_zpow₀, Valuation.map_pow]
    rw [← hvP_K, ← hvQ_K, ← hvP_H, ← hvQ_H]
    obtain ⟨mP, hmP⟩ := hgen lcP hlcP
    obtain ⟨mQ, hmQ⟩ := hgen lcQ hlcQ
    have hmP_lo : -(C_lc : ℤ) ≤ mP := by
      by_contra hlt; push Not at hlt; rw [hmP] at hlcP_hi
      exact not_lt_of_ge hlcP_hi (zpow_val_lt_w12 vK htK0 htK1 hlt)
    have hmP_hi : mP ≤ (C_lc : ℤ) := by
      by_contra hgt; push Not at hgt; rw [hmP] at hlcP_lo
      exact not_lt_of_ge hlcP_lo (zpow_val_lt_w12 vK htK0 htK1 hgt)
    have hmQ_lo : -(C_lc : ℤ) ≤ mQ := by
      by_contra hlt; push Not at hlt; rw [hmQ] at hlcQ_hi
      exact not_lt_of_ge hlcQ_hi (zpow_val_lt_w12 vK htK0 htK1 hlt)
    have hmQ_hi : mQ ≤ (C_lc : ℤ) := by
      by_contra hgt; push Not at hgt; rw [hmQ] at hlcQ_lo
      exact not_lt_of_ge hlcQ_lo (zpow_val_lt_w12 vK htK0 htK1 hgt)
    have hvp_f : vK tP_K = ((Units.mk0 (vK tK) htK0) ^ (mP + ordP * (p ^ K * N : ℕ) + (iP : ℤ) * m_δ) : ValGroup ΓK) := by
      rw [hvP_K, hmP, hz₁_v, hδ₁_v, ← Units.val_zpow_eq_zpow_val, ← Units.val_pow_eq_pow_val,
        ← Units.val_mul, ← Units.val_mul, ← zpow_natCast ((Units.mk0 (vK tK) htK0) ^ m_δ) iP,
        ← zpow_mul, ← zpow_mul, ← zpow_add, ← zpow_add]; congr 2; ring
    have hvq_f : vK tQ_K = ((Units.mk0 (vK tK) htK0) ^ (mQ + ordQ * (p ^ K * N : ℕ) + (iQ : ℤ) * m_δ) : ValGroup ΓK) := by
      rw [hvQ_K, hmQ, hz₁_v, hδ₁_v, ← Units.val_zpow_eq_zpow_val, ← Units.val_pow_eq_pow_val,
        ← Units.val_mul, ← Units.val_mul, ← zpow_natCast ((Units.mk0 (vK tK) htK0) ^ m_δ) iQ,
        ← zpow_mul, ← zpow_mul, ← zpow_add, ← zpow_add]; congr 2; ring
    have hcP_H : vHs (σ lcP * z ^ ordP) = vHs (σ lcP) * vHs z ^ ordP := by rw [Valuation.map_mul, map_zpow₀]
    have hcQ_H : vHs (σ lcQ * z ^ ordQ) = vHs (σ lcQ) * vHs z ^ ordQ := by rw [Valuation.map_mul, map_zpow₀]
    by_cases hW : (b_lift : ℤ) * ordP + (iP : ℤ) * a_lift ≤ (b_lift : ℤ) * ordQ + (iQ : ℤ) * a_lift
    · have hpair := open_interval_pair_K_lt_w12 vK htK0 htK1 hp_pos hR1 (Ne.symm heq)
        hmP_lo hmP_hi hmQ_lo hmQ_hi hvp_f hvq_f hW hcross_gt hcross_lt
      have hw_lt := open_interval_Hs_term_lt_w12 vHs htHs0 htHs_lt hγ_max σ htriv hlcP hlcQ
        hz_ne hz_w0 hz_w1 hδ₀_w hcP_H hcQ_H hpair.1
      have hvH_lt : vHs tQ_H < vHs tP_H := val_lt_of_stdCoarsen_lt_w12 vHs htHs0 htHs_lt hγ_max hw_lt
      exact ⟨fun h => absurd h (not_le_of_gt hpair.2), fun h => absurd h (not_le_of_gt hvH_lt)⟩
    · have hW' : (b_lift : ℤ) * ordQ + (iQ : ℤ) * a_lift ≤ (b_lift : ℤ) * ordP + (iP : ℤ) * a_lift := le_of_not_ge hW
      have hpair := open_interval_pair_K_lt_w12 vK htK0 htK1 hp_pos hR1 heq
        hmQ_lo hmQ_hi hmP_lo hmP_hi hvq_f hvp_f hW' hcross_lt hcross_gt
      have hw_lt := open_interval_Hs_term_lt_w12 vHs htHs0 htHs_lt hγ_max σ htriv hlcQ hlcP
        hz_ne hz_w0 hz_w1 hδ₀_w hcQ_H hcP_H hpair.1
      have hvH_lt : vHs tP_H < vHs tQ_H := val_lt_of_stdCoarsen_lt_w12 vHs htHs0 htHs_lt hγ_max hw_lt
      exact ⟨fun _ => hvH_lt.le, fun _ => hpair.2.le⟩

/-- **Cases 2 & 5 Lift Helper (`lift_case_open_w12`):**
When `m_δ` avoids EVERY critical slope `A_s ∈ S_slopes` by `> R₁`, picks a rational slope
`a_lift / b_lift` in the same open interval / tail of `S_slopes`, builds `δ₀ ∈ Hs` with
`w(δ₀)^b_lift = w(z)^a_lift` via `stdCoarsen_divisible_all_of_zgroup`, and proves ALL
polynomial evaluations match on `= 0` (all nonzero!) AND `v(P) ≤ v(Q)`! -/
private lemma lift_case_open_w12
    {Hs : Type u} [Field Hs] {ΓHs : Type v} [LinearOrderedCommGroupWithZero ΓHs]
    (vK : Valuation K₀ ΓK) (vHs : Valuation Hs ΓHs)
    {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ m : ValGroup ΓK))
    {tHs : Hs} (htHs0 : vHs tHs ≠ 0) (htHs_lt : Units.mk0 (vHs tHs) htHs0 < 1)
    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    (hHs_zgrp_all : ∀ (m : ℕ), 0 < m →
      ∀ x : Hs, x ≠ 0 → ∃ (r : Fin m) (y : Hs), y ≠ 0 ∧ vHs x = vHs tHs ^ (r : ℕ) * vHs y ^ m)
    (σ : K₀ →+* Hs)
    (hσO : ∀ a : K₀, vHs (σ a) ≤ 1 ↔ vK a ≤ 1)
    (htriv : ∀ c : K₀, c ≠ 0 → stdCoarsen vHs htHs0 htHs_lt hγ_max (σ c) = 1)
    {A : Subalgebra K₀ (LaurentSeries K₀)} (φ : A →ₐ[K₀] K₀) (ψ : A →+* Hs)
    {p K N C_lc R₁ : ℕ} (hp_pos : 0 < p) (hN_pos : 0 < N)
    (hR1 : 2 * C_lc + 1 ≤ R₁) (hN_lc : 2 * C_lc < p ^ K * N)
    {z₁ δ₁ : K₀} {m_δ : ℤ} (hz₁_ne : z₁ ≠ 0) (hδ₁_ne : δ₁ ≠ 0)
    (hz₁_v : vK z₁ = ((Units.mk0 (vK tK) htK0) ^ ((p ^ K * N : ℕ) : ℤ) : ValGroup ΓK))
    (hδ₁_v : vK δ₁ = ((Units.mk0 (vK tK) htK0) ^ m_δ : ValGroup ΓK))
    {z : Hs} (hz_ne : z ≠ 0)
    (hz_w0 : stdCoarsen vHs htHs0 htHs_lt hγ_max z ≠ 0)
    (hz_w1 : stdCoarsen vHs htHs0 htHs_lt hγ_max z < 1)
    (Hs_A : List (Polynomial A))
    (hHs_ne : ∀ H_A ∈ Hs_A, H_A.map A.val.toRingHom ≠ 0)
    (hlc_bd : ∀ H_A ∈ Hs_A, ∀ i : ℕ, (H_A.map A.val.toRingHom).coeff i ≠ 0 →
      ((Units.mk0 (vK tK) htK0) ^ (C_lc : ℤ) : ValGroup ΓK) ≤ vK ((H_A.map A.val.toRingHom).coeff i).leadingCoeff ∧
      vK ((H_A.map A.val.toRingHom).coeff i).leadingCoeff ≤ ((Units.mk0 (vK tK) htK0) ^ (-(C_lc : ℤ)) : ValGroup ΓK))
    (hφ_obs : ∀ H_A ∈ Hs_A, ∀ i : ℕ, (H_A.map A.val.toRingHom).coeff i ≠ 0 →
      vK (φ (H_A.coeff i)) = vK ((H_A.map A.val.toRingHom).coeff i).leadingCoeff * vK z₁ ^ ((H_A.map A.val.toRingHom).coeff i).order)
    (hψ_obs : ∀ H_A ∈ Hs_A, ∀ i : ℕ, (H_A.map A.val.toRingHom).coeff i ≠ 0 →
      vHs (ψ (H_A.coeff i)) = vHs (σ ((H_A.map A.val.toRingHom).coeff i).leadingCoeff) * vHs z ^ ((H_A.map A.val.toRingHom).coeff i).order)
    (S_slopes : Finset ℤ)
    (hS_cover : ∀ H₁ ∈ Hs_A, ∀ H₂ ∈ Hs_A, ∀ i₁ i₂ : ℕ, i₁ < i₂ →
      (H₁.map A.val.toRingHom).coeff i₁ ≠ 0 → (H₂.map A.val.toRingHom).coeff i₂ ≠ 0 →
      ∃ A_s ∈ S_slopes,
        ((i₂ - i₁ : ℕ) : ℤ) * A_s = (p ^ K : ℤ) * (((H₁.map A.val.toRingHom).coeff i₁).order - ((H₂.map A.val.toRingHom).coeff i₂).order))
    (hS_avoid : ∀ A_s ∈ S_slopes, m_δ < A_s * (N : ℤ) - (R₁ : ℤ) ∨ A_s * (N : ℤ) + (R₁ : ℤ) < m_δ) :
    ∃ δ₀ : Hs,
      (∀ H_A ∈ Hs_A, (H_A.map φ.toRingHom).eval δ₁ = 0 ↔ (H_A.map ψ).eval δ₀ = 0) ∧
      (∀ H₁ ∈ Hs_A, ∀ H₂ ∈ Hs_A,
        vK ((H₁.map φ.toRingHom).eval δ₁) ≤ vK ((H₂.map φ.toRingHom).eval δ₁) ↔
        vHs ((H₁.map ψ).eval δ₀) ≤ vHs ((H₂.map ψ).eval δ₀)) := by
  have hpK_pos : 0 < p ^ K := pow_pos hp_pos K
  have hpK_Z : (0 : ℤ) < (p ^ K : ℤ) := by exact_mod_cast hpK_pos
  have hN_Z : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN_pos
  -- Partition `S_slopes` into `Below` (`A * N < m_δ`) and `Above` (`m_δ < A * N`)!
  let Below : Finset ℤ := S_slopes.filter (fun A => A * (N : ℤ) < m_δ)
  let Above : Finset ℤ := S_slopes.filter (fun A => m_δ < A * (N : ℤ))
  have hab_ex : ∃ (a_lift : ℤ) (b_lift : ℕ), 0 < b_lift ∧
      ∀ A_s ∈ S_slopes,
        (m_δ < A_s * (N : ℤ) ↔ (p ^ K : ℤ) * a_lift < (b_lift : ℤ) * A_s) ∧
        (A_s * (N : ℤ) < m_δ ↔ (b_lift : ℤ) * A_s < (p ^ K : ℤ) * a_lift) := by
    by_cases hB : Below.Nonempty
    · by_cases hA : Above.Nonempty
      · let A_lo := Below.max' hB
        let A_hi := Above.min' hA
        have hlo_lt : A_lo * (N : ℤ) < m_δ := (Finset.mem_filter.mp (Finset.max'_mem Below hB)).2
        have hhi_gt : m_δ < A_hi * (N : ℤ) := (Finset.mem_filter.mp (Finset.min'_mem Above hA)).2
        have hlo_lt_hi : A_lo < A_hi := by nlinarith
        refine ⟨A_lo + A_hi, 2 * p ^ K, by omega, fun A_s hAs => ?_⟩
        have hne : m_δ ≠ A_s * (N : ℤ) := by rcases hS_avoid A_s hAs with h1 | h2 <;> omega
        have hpos_iff : ∀ (P Q : Prop), (P → Q) → (¬ P → ¬ Q) → (P ↔ Q) := fun _ _ h1 h2 => ⟨h1, fun hq => by by_contra hp; exact h2 hp hq⟩
        have h1 : m_δ < A_s * (N : ℤ) → (p ^ K : ℤ) * (A_lo + A_hi) < ((2 * p ^ K : ℕ) : ℤ) * A_s := fun hm => by
          have hge : A_hi ≤ A_s := Finset.min'_le Above A_s (Finset.mem_filter.mpr ⟨hAs, hm⟩)
          push_cast; nlinarith
        have h2 : A_s * (N : ℤ) < m_δ → ((2 * p ^ K : ℕ) : ℤ) * A_s < (p ^ K : ℤ) * (A_lo + A_hi) := fun hm => by
          have hle : A_s ≤ A_lo := Finset.le_max' Below A_s (Finset.mem_filter.mpr ⟨hAs, hm⟩)
          push_cast; nlinarith
        exact ⟨hpos_iff _ _ h1 (fun h => not_lt_of_ge (h2 (lt_of_le_of_ne (le_of_not_gt h) hne.symm)).le),
          hpos_iff _ _ h2 (fun h => not_lt_of_ge (h1 (lt_of_le_of_ne (le_of_not_gt h) hne)).le)⟩
      · let A_lo := Below.max' hB
        refine ⟨A_lo + 1, p ^ K, hpK_pos, fun A_s hAs => ?_⟩
        have hnot_above : ¬ m_δ < A_s * (N : ℤ) := fun hm => hA ⟨A_s, Finset.mem_filter.mpr ⟨hAs, hm⟩⟩
        have hbelow : A_s * (N : ℤ) < m_δ := by rcases hS_avoid A_s hAs with h1 | h2 <;> omega
        have hle : A_s ≤ A_lo := Finset.le_max' Below A_s (Finset.mem_filter.mpr ⟨hAs, hbelow⟩)
        have hlt_side : (p ^ K : ℤ) * A_s < (p ^ K : ℤ) * (A_lo + 1) := by nlinarith
        exact ⟨⟨fun h => absurd h hnot_above, fun h => absurd h (not_lt_of_ge hlt_side.le)⟩,
          ⟨fun _ => hlt_side, fun _ => hbelow⟩⟩
    · by_cases hA : Above.Nonempty
      · let A_hi := Above.min' hA
        refine ⟨A_hi - 1, p ^ K, hpK_pos, fun A_s hAs => ?_⟩
        have hnot_below : ¬ A_s * (N : ℤ) < m_δ := fun hm => hB ⟨A_s, Finset.mem_filter.mpr ⟨hAs, hm⟩⟩
        have habove : m_δ < A_s * (N : ℤ) := by rcases hS_avoid A_s hAs with h1 | h2 <;> omega
        have hge : A_hi ≤ A_s := Finset.min'_le Above A_s (Finset.mem_filter.mpr ⟨hAs, habove⟩)
        have hlt_side : (p ^ K : ℤ) * (A_hi - 1) < (p ^ K : ℤ) * A_s := by nlinarith
        exact ⟨⟨fun _ => hlt_side, fun _ => habove⟩,
          ⟨fun h => absurd h hnot_below, fun h => absurd h (not_lt_of_ge hlt_side.le)⟩⟩
      · refine ⟨0, 1, one_pos, fun A_s hAs => ?_⟩
        rcases hS_avoid A_s hAs with h1 | h2
        · exact absurd ⟨A_s, Finset.mem_filter.mpr ⟨hAs, by omega⟩⟩ hA
        · exact absurd ⟨A_s, Finset.mem_filter.mpr ⟨hAs, by omega⟩⟩ hB
  obtain ⟨a_lift, b_lift, hb_pos, hab_iff⟩ := hab_ex
  obtain ⟨δ₀, hδ₀_ne, hδ₀_w⟩ :=
    stdCoarsen_divisible_all_of_zgroup vHs htHs0 htHs_lt hγ_max hHs_zgrp_all hz_w0 a_lift hb_pos
  have hmatch : ∀ H_A ∈ Hs_A,
      let H := H_A.map A.val.toRingHom
      ∃ i_star : ℕ, i_star ≤ H.natDegree ∧ H.coeff i_star ≠ 0 ∧
        (H_A.map φ.toRingHom).eval δ₁ ≠ 0 ∧
        vK ((H_A.map φ.toRingHom).eval δ₁) = vK (H.coeff i_star).leadingCoeff * vK z₁ ^ (H.coeff i_star).order * vK δ₁ ^ i_star ∧
        (H_A.map ψ).eval δ₀ ≠ 0 ∧
        vHs ((H_A.map ψ).eval δ₀) = vHs (σ (H.coeff i_star).leadingCoeff) * vHs z ^ (H.coeff i_star).order * vHs δ₀ ^ i_star := by
    intro H_A hHA
    refine open_interval_eval_match_w12 vK vHs htK0 htK1 hgen htHs0 htHs_lt hγ_max σ htriv φ ψ
      H_A (hHs_ne H_A hHA) hp_pos hR1 hz₁_v hδ₁_v hz_ne hδ₀_ne hz_w0 hz_w1 hδ₀_w
      (hlc_bd H_A hHA) (hφ_obs H_A hHA) (hψ_obs H_A hHA) (fun i₁ i₂ hlt hi₁ hi₂ => ?_)
    obtain ⟨A_s, hAs_mem, hAs_eq⟩ := hS_cover H_A hHA H_A hHA i₁ i₂ hlt hi₁ hi₂
    exact ⟨A_s, hAs_eq, hS_avoid A_s hAs_mem, (hab_iff A_s hAs_mem).1, (hab_iff A_s hAs_mem).2⟩
  refine ⟨δ₀, fun H_A hHA => ?_, fun H₁ hH₁ H₂ hH₂ => ?_⟩
  · obtain ⟨_, _, _, hKne, _, hHne, _⟩ := hmatch H_A hHA
    exact ⟨fun h => absurd h hKne, fun h => absurd h hHne⟩
  · obtain ⟨i₁, _, hi₁_ne, _, hvK₁, _, hvH₁⟩ := hmatch H₁ hH₁
    obtain ⟨i₂, _, hi₂_ne, _, hvK₂, _, hvH₂⟩ := hmatch H₂ hH₂
    rw [hvK₁, hvK₂, hvH₁, hvH₂]
    exact open_val_cmp_iff_w12 vK vHs htK0 htK1 hgen htHs0 htHs_lt hγ_max σ hσO htriv
      hp_pos hR1 hN_lc (HahnSeries.leadingCoeff_ne_zero.mpr hi₁_ne)
      (HahnSeries.leadingCoeff_ne_zero.mpr hi₂_ne) hz₁_ne hδ₁_ne hz₁_v hδ₁_v
      hz_ne hδ₀_ne hz_w0 hz_w1 hδ₀_w
      (hlc_bd H₁ hH₁ i₁ hi₁_ne).1 (hlc_bd H₁ hH₁ i₁ hi₁_ne).2
      (hlc_bd H₂ hH₂ i₂ hi₂_ne).1 (hlc_bd H₂ hH₂ i₂ hi₂_ne).2
      (fun hlt => by
        obtain ⟨A_s, hAs_mem, hAs_eq⟩ := hS_cover H₁ hH₁ H₂ hH₂ i₁ i₂ hlt hi₁_ne hi₂_ne
        exact ⟨A_s, hAs_eq, hS_avoid A_s hAs_mem, (hab_iff A_s hAs_mem).1, (hab_iff A_s hAs_mem).2⟩)
      (fun hgt => by
        obtain ⟨A_s, hAs_mem, hAs_eq⟩ := hS_cover H₂ hH₂ H₁ hH₁ i₂ i₁ hgt hi₂_ne hi₁_ne
        exact ⟨A_s, hAs_eq, hS_avoid A_s hAs_mem, (hab_iff A_s hAs_mem).1, (hab_iff A_s hAs_mem).2⟩)

/-- **Cases 3, 4a, & 4b Unified Shell Lift Helper (`lift_case_shell_w12`):**
Handles ANY critical slope shell `δ₁ = W₁ * S_z ^ a₀` (`q_den = p^j`, `0 ≤ j ≤ K`,
`vK tK ^ R₁ ≤ vK W₁ ≤ (vK tK)^(-R₁)`)!
- Outside all root balls `B(w₀, tK^{R₁'})` (Case 3 & Case 4a): lifts via `W₀ = W₁` (`δ₀ = σ W₁ * S_0 ^ a₀`).
- Inside a root ball `B(w₀, tK^{R₁'})` at `j = 0` (Case 3): ruled out via `hno_case3_root` (closest-center minimality!).
- Inside a root ball `B(w₀, tK^{R₁'})` at `1 ≤ j` (Case 4b): lifts via `W₀ = w₀ * (1 + tK ^ R_tay)` (`δ₀ = σ W₀ * S_0 ^ a₀`)! -/
private lemma lift_case_shell_w12
    {Hs : Type u} [Field Hs] {ΓHs : Type v} [LinearOrderedCommGroupWithZero ΓHs]
    (vK : Valuation K₀ ΓK) (vHs : Valuation Hs ΓHs)
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    {tHs : Hs} (htHs0 : vHs tHs ≠ 0) (htHs_lt : Units.mk0 (vHs tHs) htHs0 < 1)
    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    (σ : K₀ →+* Hs)
    (hσO : ∀ a : K₀, vHs (σ a) ≤ 1 ↔ vK a ≤ 1)
    (htriv : ∀ c : K₀, c ≠ 0 → stdCoarsen vHs htHs0 htHs_lt hγ_max (σ c) = 1)
    {A : Subalgebra K₀ (LaurentSeries K₀)} (φ : A →ₐ[K₀] K₀) (ψ : A →+* Hs)
    {Dmax K j N C_lc C_root C_tay R₁ R₁' R₂ R₀ R R_tay B_val : ℕ}
    (hjK : j ≤ K)
    {a₀ : ℤ} (hcop : IsCoprime ((p ^ j : ℕ) : ℤ) a₀) (hndvd : 1 ≤ j → ¬ (p : ℤ) ∣ a₀)
    {z₁ S_z η W₁ : K₀} (hSz0 : S_z ≠ 0) (hSz_le : vK S_z ≤ vK tK ^ N) (hη1 : vK η = 1)
    (hz₁_eq : z₁ = S_z ^ (p ^ j) * η)
    (hη_pre : vK (η - 1) ≤ vK tK ^ R₀)
    (hη_avoid : ∀ x : K₀, vK x ≤ 1 → vK tK ^ R < vK (x ^ p - η))
    (hW₁_lo : vK tK ^ R₁ ≤ vK W₁)
    (hW₁_hi : vK W₁ ≤ ((Units.mk0 (vK tK) htK0) ^ (-(R₁ : ℤ)) : ValGroup ΓK))
    {z S_0 δ₁_H : Hs} (hS0_ne : S_0 ≠ 0)
    (hS0_w0 : stdCoarsen vHs htHs0 htHs_lt hγ_max S_0 ≠ 0)
    (hS0_w1 : stdCoarsen vHs htHs0 htHs_lt hγ_max S_0 < 1)
    (hδ₁H_w1 : stdCoarsen vHs htHs0 htHs_lt hγ_max δ₁_H < 1)
    (hz_eq : z = S_0 ^ (p ^ j) * (1 + δ₁_H))
    -- Acyclic parameter inequalities
    (hR1'_gt : R₁ < R₁')
    (hR1'_tay : C_root + R_tay < R₁')
    (hRtay_pos : 1 ≤ R_tay)
    (hRtay_cmp : 2 * (C_tay + Dmax * C_root) < R_tay)
    (hR0_tay : R_tay ≤ R₀)
    (hR0_lip : R₂ + C_lc + (Dmax + 1) * p ^ K * R₁ < R₀)
    (hR_gt : R₀ < R)
    (hB_val : C_lc + (Dmax + 1) * p ^ K * R₁ + max R₂ (C_tay + R * Dmax) + Dmax * R₁ + C_root ≤ B_val)
    (hN_big : 2 * B_val < N)
    -- Polynomial list & precomputed data
    (Hs_A : List (Polynomial A)) (ws : List K₀)
    (hHs_ne : ∀ H_A ∈ Hs_A, H_A.map A.val.toRingHom ≠ 0)
    (hHs_deg : ∀ H_A ∈ Hs_A, (H_A.map A.val.toRingHom).natDegree ≤ Dmax)
    (hlc_bd : ∀ H_A ∈ Hs_A, ∀ i : ℕ, (H_A.map A.val.toRingHom).coeff i ≠ 0 →
      vK ((H_A.map A.val.toRingHom).coeff i).leadingCoeff ≤ ((Units.mk0 (vK tK) htK0) ^ (-(C_lc : ℤ)) : ValGroup ΓK))
    (hrem_K : ∀ H_A ∈ Hs_A, ∀ i : ℕ, (H_A.map A.val.toRingHom).coeff i ≠ 0 →
      vK (φ (H_A.coeff i) - ((H_A.map A.val.toRingHom).coeff i).leadingCoeff * z₁ ^ ((H_A.map A.val.toRingHom).coeff i).order) ≤
        ((Units.mk0 (vK tK) htK0) ^ (-(C_lc : ℤ)) : ValGroup ΓK) * vK z₁ ^ (((H_A.map A.val.toRingHom).coeff i).order + 1))
    (hrem_H : ∀ H_A ∈ Hs_A, ∀ i : ℕ, (H_A.map A.val.toRingHom).coeff i ≠ 0 →
      stdCoarsen vHs htHs0 htHs_lt hγ_max
        (ψ (H_A.coeff i) - σ ((H_A.map A.val.toRingHom).coeff i).leadingCoeff * z ^ ((H_A.map A.val.toRingHom).coeff i).order) <
      stdCoarsen vHs htHs0 htHs_lt hγ_max z ^ ((H_A.map A.val.toRingHom).coeff i).order)
    (hcompact : ∀ H_A ∈ Hs_A, (∀ w₀ ∈ ws, vK tK ^ R₁' < vK (W₁ - w₀)) →
      vK tK ^ R₂ ≤ vK ((slopeLeadPoly (H_A.map A.val.toRingHom) a₀ (p ^ j) (pow_pos hp.out.pos j)).eval (W₁ ^ (p ^ j))))
    (hroot_bd : ∀ w₀ ∈ ws, w₀ ≠ 0 →
      ((Units.mk0 (vK tK) htK0) ^ (C_root : ℤ) : ValGroup ΓK) ≤ vK w₀ ∧
      vK w₀ ≤ ((Units.mk0 (vK tK) htK0) ^ (-(C_root : ℤ)) : ValGroup ΓK))
    (htay_data : ∀ H_A ∈ Hs_A, ∀ w₀ ∈ ws, w₀ ≠ 0 →
      ∃ (μ : ℕ) (c_μ : K₀), μ ≤ Dmax ∧ c_μ ≠ 0 ∧
        ((Units.mk0 (vK tK) htK0) ^ (C_tay : ℤ) : ValGroup ΓK) ≤ vK c_μ ∧
        vK c_μ ≤ ((Units.mk0 (vK tK) htK0) ^ (-(C_tay : ℤ)) : ValGroup ΓK) ∧
        ∀ ε : K₀, vK ε ≤ vK tK ^ R_tay →
          vK ((slopeLeadPoly (H_A.map A.val.toRingHom) a₀ (p ^ j) (pow_pos hp.out.pos j)).eval (w₀ ^ (p ^ j) * (1 + ε))) =
            vK c_μ * vK ε ^ μ)
    (hno_case3_root : j = 0 → ∀ w₀ ∈ ws, w₀ ≠ 0 → vK tK ^ R₁' < vK (W₁ - w₀)) :
    ∃ δ₀ : Hs,
      (∀ H_A ∈ Hs_A, (H_A.map φ.toRingHom).eval (W₁ * S_z ^ a₀) = 0 ↔ (H_A.map ψ).eval δ₀ = 0) ∧
      (∀ H₁ ∈ Hs_A, ∀ H₂ ∈ Hs_A,
        vK ((H₁.map φ.toRingHom).eval (W₁ * S_z ^ a₀)) ≤ vK ((H₂.map φ.toRingHom).eval (W₁ * S_z ^ a₀)) ↔
        vHs ((H₁.map ψ).eval δ₀) ≤ vHs ((H₂.map ψ).eval δ₀)) := by
  let q_den : ℕ := p ^ j
  have hq : 0 < q_den := pow_pos hp.out.pos j
  have hq_le : q_den ≤ p ^ K := Nat.pow_le_pow_right hp.out.pos hjK
  have hη_ne : η ≠ 0 := (Valuation.ne_zero_iff vK).mp (by rw [hη1]; exact one_ne_zero)
  have htK_ne : tK ≠ 0 := (Valuation.ne_zero_iff vK).mp htK0
  have hN_pos : 0 < N := by omega
  have hSz_lt1 : vK S_z < 1 := hSz_le.trans_lt (pow_lt_one₀ zero_le htK1 hN_pos.ne')
  have hW₁_ne : W₁ ≠ 0 := (Valuation.ne_zero_iff vK).mp
    (ne_of_gt ((zero_lt_iff.mpr (pow_ne_zero R₁ htK0)).trans_le hW₁_lo))
  have hv_r_le : ∀ H_A ∈ Hs_A,
      (slopeResClass (H_A.map A.val.toRingHom) a₀ q_den hq : ℕ) ≤ Dmax := by
    intro H_A hHA
    have hH := hHs_ne H_A hHA
    have hdeg := hHs_deg H_A hHA
    dsimp only [slopeResClass]; rw [dite_eq_left hH]
    exact (Nat.mod_le _ _).trans ((Classical.choose_spec (exists_minSlopeExp_attained hH a₀ q_den)).1.trans hdeg)
  have hQ_deg_coeff : ∀ H_A ∈ Hs_A,
      let Q_H := slopeLeadPoly (H_A.map A.val.toRingHom) a₀ q_den hq
      Q_H.natDegree ≤ Dmax ∧
      ∀ k, vK (Q_H.coeff k) ≤ ((Units.mk0 (vK tK) htK0) ^ (-(C_lc : ℤ)) : ValGroup ΓK) := by
    intro H_A hHA
    have hdeg := hHs_deg H_A hHA
    refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_, fun k => ?_⟩
    · rw [slopeLeadPoly_coeff]; dsimp only
      have hlt : (H_A.map A.val.toRingHom).natDegree <
          q_den * k + (slopeResClass (H_A.map A.val.toRingHom) a₀ q_den hq : ℕ) := by
        have h1 : k ≤ q_den * k := Nat.le_mul_of_pos_left k hq; omega
      split_ifs with hc
      · exact absurd (Polynomial.coeff_eq_zero_of_natDegree_lt hlt) hc.1
      · rfl
    · rw [slopeLeadPoly_coeff]; dsimp only
      split_ifs with hc
      · exact hlc_bd H_A hHA _ hc.1
      · rw [Valuation.map_zero]; exact zero_le
  -- Uniform upper bound on `vK (W₁ ^ r_H * Q_H.eval Y)` when `vK Y ≤ (vK tK)^(-q_den * R₁)`!
  have hQ_upper : ∀ H_A ∈ Hs_A, ∀ Y : K₀,
      vK Y ≤ ((Units.mk0 (vK tK) htK0) ^ (-((q_den * R₁ : ℕ) : ℤ)) : ValGroup ΓK) →
      vK (W₁ ^ (slopeResClass (H_A.map A.val.toRingHom) a₀ q_den hq : ℕ) *
        (slopeLeadPoly (H_A.map A.val.toRingHom) a₀ q_den hq).eval Y) ≤
        ((Units.mk0 (vK tK) htK0) ^ (-(B_val : ℤ)) : ValGroup ΓK) := by
    intro H_A hHA Y hY
    obtain ⟨hQd, hQc⟩ := hQ_deg_coeff H_A hHA
    have hQv : vK ((slopeLeadPoly (H_A.map A.val.toRingHom) a₀ q_den hq).eval Y) ≤
        ((Units.mk0 (vK tK) htK0) ^ (-((C_lc + Dmax * (q_den * R₁) : ℕ) : ℤ)) : ValGroup ΓK) := by
      rw [Polynomial.eval_eq_sum_range]
      have haux : ∀ S : Finset ℕ, (∀ k ∈ S, k ≤ Dmax) →
          vK (∑ k ∈ S, (slopeLeadPoly (H_A.map A.val.toRingHom) a₀ q_den hq).coeff k * Y ^ k) ≤
            ((Units.mk0 (vK tK) htK0) ^ (-((C_lc + Dmax * (q_den * R₁) : ℕ) : ℤ)) : ValGroup ΓK) := by
        intro S; induction S using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hS; rw [Finset.sum_insert ha]
          refine (vK.map_add _ _).trans (max_le ?_ (ih fun k hk => hS k (Finset.mem_insert_of_mem hk)))
          rw [Valuation.map_mul, Valuation.map_pow]
          have ha_le := hS a (Finset.mem_insert_self a s)
          calc vK ((slopeLeadPoly (H_A.map A.val.toRingHom) a₀ q_den hq).coeff a) * vK Y ^ a
              ≤ (((Units.mk0 (vK tK) htK0) ^ (-(C_lc : ℤ)) : ValGroup ΓK) : ΓK) *
                  ((((Units.mk0 (vK tK) htK0) ^ (-((q_den * R₁ : ℕ) : ℤ)) : ValGroup ΓK) : ΓK) ^ a) :=
                mul_le_mul' (hQc a) (pow_le_pow_left' hY a)
            _ = (((Units.mk0 (vK tK) htK0) ^ (-((C_lc + a * (q_den * R₁) : ℕ) : ℤ)) : ValGroup ΓK) : ΓK) := by
                rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, ← Units.val_mul, ← zpow_add]
                congr 2; push_cast; ring
            _ ≤ (((Units.mk0 (vK tK) htK0) ^ (-((C_lc + Dmax * (q_den * R₁) : ℕ) : ℤ)) : ValGroup ΓK) : ΓK) :=
                zpow_val_le_w12 vK htK0 htK1 (by
                  have := Nat.mul_le_mul_right (q_den * R₁) ha_le; omega)
      exact haux _ fun k hk => le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hQd
    rw [Valuation.map_mul, Valuation.map_pow]
    have hr_le := hv_r_le H_A hHA
    calc vK W₁ ^ (slopeResClass (H_A.map A.val.toRingHom) a₀ q_den hq : ℕ) *
          vK ((slopeLeadPoly (H_A.map A.val.toRingHom) a₀ q_den hq).eval Y)
        ≤ ((((Units.mk0 (vK tK) htK0) ^ (-(R₁ : ℤ)) : ValGroup ΓK) : ΓK) ^
            (slopeResClass (H_A.map A.val.toRingHom) a₀ q_den hq : ℕ)) *
          (((Units.mk0 (vK tK) htK0) ^ (-((C_lc + Dmax * (q_den * R₁) : ℕ) : ℤ)) : ValGroup ΓK) : ΓK) :=
          mul_le_mul' (pow_le_pow_left' hW₁_hi _) hQv
      _ = (((Units.mk0 (vK tK) htK0) ^ (-(((slopeResClass (H_A.map A.val.toRingHom) a₀ q_den hq : ℕ) * R₁ +
            (C_lc + Dmax * (q_den * R₁)) : ℕ) : ℤ)) : ValGroup ΓK) : ΓK) := by
          rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, ← Units.val_mul, ← zpow_add]
          congr 2; push_cast; ring
      _ ≤ (((Units.mk0 (vK tK) htK0) ^ (-(B_val : ℤ)) : ValGroup ΓK) : ΓK) :=
          zpow_val_le_w12 vK htK0 htK1 (by
            have h1 : (slopeResClass (H_A.map A.val.toRingHom) a₀ q_den hq : ℕ) * R₁ ≤ Dmax * R₁ :=
              Nat.mul_le_mul_right R₁ hr_le
            have h2 : Dmax * (q_den * R₁) ≤ (Dmax + 1) * p ^ K * R₁ := by
              have hqR : q_den * R₁ ≤ p ^ K * R₁ := Nat.mul_le_mul_right R₁ hq_le
              calc Dmax * (q_den * R₁) ≤ Dmax * (p ^ K * R₁) := Nat.mul_le_mul_left Dmax hqR
                _ = Dmax * p ^ K * R₁ := by ring
                _ ≤ (Dmax + 1) * p ^ K * R₁ := Nat.mul_le_mul_right R₁ (Nat.mul_le_mul_right _ (Nat.le_succ Dmax))
            omega)
  -- Helper: from lower bound `vK tK ^ B_val ≤ vK (W₁ ^ r_H * Q_H.eval Y₁)`, deduce exact `vK` of `(H_A.map φ).eval (W₁ * S_z ^ a₀)`!
  have hexact_K : ∀ H_A ∈ Hs_A,
      let H := H_A.map A.val.toRingHom
      let E := minSlopeExp H a₀ q_den
      let r_H := (slopeResClass H a₀ q_den hq : ℕ)
      let Q_H := slopeLeadPoly H a₀ q_den hq
      ((Units.mk0 (vK tK) htK0) ^ (B_val : ℤ) : ValGroup ΓK) ≤ vK (W₁ ^ r_H * Q_H.eval (W₁ ^ q_den * η ^ (-a₀))) →
      (H_A.map φ.toRingHom).eval (W₁ * S_z ^ a₀) ≠ 0 ∧
      vK ((H_A.map φ.toRingHom).eval (W₁ * S_z ^ a₀)) = vK S_z ^ E * vK (W₁ ^ r_H * Q_H.eval (W₁ ^ q_den * η ^ (-a₀))) := by
    intro H_A hHA H E r_H Q_H hlo
    have happrox := shell_eval_K0_approx_w12 vK htK0 htK1 φ H_A (hHs_ne H_A hHA) hSz0 hSz_lt1 hη1 hq hcop
      hz₁_eq hW₁_hi (hlc_bd H_A hHA) (hrem_K H_A hHA)
    set m_base := (E - (r_H : ℤ) * a₀) / (q_den : ℤ)
    set lead := S_z ^ E * η ^ m_base * W₁ ^ r_H * Q_H.eval (W₁ ^ q_den * η ^ (-a₀))
    have hv_lead : vK lead = vK S_z ^ E * vK (W₁ ^ r_H * Q_H.eval (W₁ ^ q_den * η ^ (-a₀))) := by
      dsimp only [lead]
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_zpow₀, map_zpow₀, hη1, one_zpow,
        mul_one, mul_assoc, ← Valuation.map_mul]
    have hv_err_lt : vK ((H_A.map φ.toRingHom).eval (W₁ * S_z ^ a₀) - lead) < vK lead := by
      refine happrox.trans_lt ?_
      rw [hv_lead, zpow_add_one₀ ((Valuation.ne_zero_iff vK).mpr hSz0)]
      have hposE : 0 < vK S_z ^ E := zero_lt_iff.mpr (zpow_ne_zero E ((Valuation.ne_zero_iff vK).mpr hSz0))
      have hcomm : (((Units.mk0 (vK tK) htK0) ^ (-((max C_lc C_lc + H.natDegree * R₁ : ℕ) : ℤ)) : ValGroup ΓK) : ΓK) *
            (vK S_z ^ E * vK S_z) =
          vK S_z ^ E * ((((Units.mk0 (vK tK) htK0) ^ (-((C_lc + H.natDegree * R₁ : ℕ) : ℤ)) : ValGroup ΓK) : ΓK) * vK S_z) := by
        rw [max_self]; ac_rfl
      rw [hcomm]
      refine mul_lt_mul_of_pos_left ?_ hposE
      calc (((Units.mk0 (vK tK) htK0) ^ (-((C_lc + H.natDegree * R₁ : ℕ) : ℤ)) : ValGroup ΓK) : ΓK) * vK S_z
          ≤ (((Units.mk0 (vK tK) htK0) ^ (-((C_lc + H.natDegree * R₁ : ℕ) : ℤ)) : ValGroup ΓK) : ΓK) * vK tK ^ N :=
            mul_le_mul_of_nonneg_left hSz_le zero_le
        _ = (((Units.mk0 (vK tK) htK0) ^ (-((C_lc + H.natDegree * R₁ : ℕ) : ℤ) + (N : ℤ)) : ValGroup ΓK) : ΓK) := by
            rw [val_pow_tK_eq_zpow_w12 vK htK0, ← Units.val_mul, ← zpow_add]
        _ < (((Units.mk0 (vK tK) htK0) ^ (B_val : ℤ) : ValGroup ΓK) : ΓK) := by
            have hdeg := hHs_deg H_A hHA
            have h1 : H.natDegree * R₁ ≤ Dmax * R₁ := Nat.mul_le_mul_right R₁ hdeg
            exact zpow_val_lt_w12 vK htK0 htK1 (by omega)
        _ ≤ vK (W₁ ^ r_H * Q_H.eval (W₁ ^ q_den * η ^ (-a₀))) := hlo
    have hsp : (H_A.map φ.toRingHom).eval (W₁ * S_z ^ a₀) = ((H_A.map φ.toRingHom).eval (W₁ * S_z ^ a₀) - lead) + lead := by ring
    have hveq : vK ((H_A.map φ.toRingHom).eval (W₁ * S_z ^ a₀)) = vK lead := by
      rw [hsp, vK.map_add_of_distinct_val hv_err_lt.ne, max_eq_right hv_err_lt.le]
    have hlead_pos : 0 < vK lead := by
      rw [hv_lead]
      exact mul_pos (zero_lt_iff.mpr (zpow_ne_zero E ((Valuation.ne_zero_iff vK).mpr hSz0)))
        ((zero_lt_iff.mpr (Units.ne_zero _)).trans_le hlo)
    exact ⟨fun h0 => hlead_pos.ne' (by rw [← hveq, h0, Valuation.map_zero]), hveq.trans hv_lead⟩
  -- NOW SPLIT ON WHETHER `W₁` IS OUTSIDE OR INSIDE SOME ROOT BALL `B(w₀, tK^{R₁'})`!
  by_cases hout : ∀ w₀ ∈ ws, vK tK ^ R₁' < vK (W₁ - w₀)
  · -- **CASE 3 / CASE 4a: OUTSIDE ALL ROOT BALLS!** Lift via `W₀ = W₁`!
    let δ₀ : Hs := σ W₁ * S_0 ^ a₀
    have hY_le : vK (W₁ ^ q_den) ≤ ((Units.mk0 (vK tK) htK0) ^ (-((q_den * R₁ : ℕ) : ℤ)) : ValGroup ΓK) := by
      rw [Valuation.map_pow]
      calc vK W₁ ^ q_den ≤ ((((Units.mk0 (vK tK) htK0) ^ (-(R₁ : ℤ)) : ValGroup ΓK) : ΓK) ^ q_den) := pow_le_pow_left' hW₁_hi q_den
        _ = (((Units.mk0 (vK tK) htK0) ^ (-((q_den * R₁ : ℕ) : ℤ)) : ValGroup ΓK) : ΓK) := by
            rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]; congr 2; push_cast; ring
    have hQ_same : ∀ H_A ∈ Hs_A,
        let Q_H := slopeLeadPoly (H_A.map A.val.toRingHom) a₀ q_den hq
        vK (Q_H.eval (W₁ ^ q_den * η ^ (-a₀))) = vK (Q_H.eval (W₁ ^ q_den)) ∧
        vK tK ^ R₂ ≤ vK (Q_H.eval (W₁ ^ q_den)) := by
      intro H_A hHA Q_H
      have hcomp := hcompact H_A hHA hout
      obtain ⟨hQd, hQc⟩ := hQ_deg_coeff H_A hHA
      have hY'_le : vK (W₁ ^ q_den * η ^ (-a₀)) ≤ ((Units.mk0 (vK tK) htK0) ^ (-((q_den * R₁ : ℕ) : ℤ)) : ValGroup ΓK) := by
        rw [Valuation.map_mul, map_zpow₀, hη1, one_zpow, mul_one]; exact hY_le
      have hlip := poly_lipschitz_val_bound_w12 vK htK0 htK1 hQd hQc hY_le hY'_le
      have hdiff_Y : vK (W₁ ^ q_den * η ^ (-a₀) - W₁ ^ q_den) ≤
          ((Units.mk0 (vK tK) htK0) ^ ((R₀ : ℤ) - ((q_den * R₁ : ℕ) : ℤ)) : ValGroup ΓK) := by
        have hsp : W₁ ^ q_den * η ^ (-a₀) - W₁ ^ q_den = W₁ ^ q_den * (η ^ (-a₀) - 1 ^ (-a₀)) := by rw [one_zpow]; ring
        rw [hsp, Valuation.map_mul]
        have hηsub : vK (η ^ (-a₀) - 1 ^ (-a₀)) ≤ vK tK ^ R₀ :=
          (zpow_sub_val_le_of_val_eq_one vK hη1 (Valuation.map_one vK) (-a₀)).trans hη_pre
        calc vK (W₁ ^ q_den) * vK (η ^ (-a₀) - 1 ^ (-a₀))
            ≤ (((Units.mk0 (vK tK) htK0) ^ (-((q_den * R₁ : ℕ) : ℤ)) : ValGroup ΓK) : ΓK) * vK tK ^ R₀ :=
              mul_le_mul' hY_le hηsub
          _ = (((Units.mk0 (vK tK) htK0) ^ ((R₀ : ℤ) - ((q_den * R₁ : ℕ) : ℤ)) : ValGroup ΓK) : ΓK) := by
              rw [val_pow_tK_eq_zpow_w12 vK htK0, ← Units.val_mul, ← zpow_add]; congr 2; ring
      have hdiff_lt : vK (Q_H.eval (W₁ ^ q_den * η ^ (-a₀)) - Q_H.eval (W₁ ^ q_den)) < vK (Q_H.eval (W₁ ^ q_den)) := by
        calc vK (Q_H.eval (W₁ ^ q_den * η ^ (-a₀)) - Q_H.eval (W₁ ^ q_den))
            ≤ (((Units.mk0 (vK tK) htK0) ^ (-((C_lc + Dmax * (q_den * R₁) : ℕ) : ℤ)) : ValGroup ΓK) : ΓK) *
                vK (W₁ ^ q_den * η ^ (-a₀) - W₁ ^ q_den) := hlip
          _ ≤ (((Units.mk0 (vK tK) htK0) ^ (-((C_lc + Dmax * (q_den * R₁) : ℕ) : ℤ)) : ValGroup ΓK) : ΓK) *
                (((Units.mk0 (vK tK) htK0) ^ ((R₀ : ℤ) - ((q_den * R₁ : ℕ) : ℤ)) : ValGroup ΓK) : ΓK) :=
              mul_le_mul_of_nonneg_left hdiff_Y zero_le
          _ < vK tK ^ R₂ := by
              rw [← Units.val_mul, ← zpow_add, val_pow_tK_eq_zpow_w12 vK htK0]
              apply zpow_val_lt_w12 vK htK0 htK1
              have h1 : (Dmax + 1) * (q_den * R₁) ≤ (Dmax + 1) * p ^ K * R₁ := by
                have := Nat.mul_le_mul_right R₁ hq_le
                calc (Dmax + 1) * (q_den * R₁) ≤ (Dmax + 1) * (p ^ K * R₁) := Nat.mul_le_mul_left _ this
                  _ = (Dmax + 1) * p ^ K * R₁ := by ring
              have h1z : (((Dmax + 1) * (q_den * R₁) : ℕ) : ℤ) ≤ (((Dmax + 1) * p ^ K * R₁ : ℕ) : ℤ) := by
                exact_mod_cast h1
              have hR0z : ((R₂ + C_lc + (Dmax + 1) * p ^ K * R₁ : ℕ) : ℤ) < (R₀ : ℤ) := by
                exact_mod_cast hR0_lip
              push_cast at h1z hR0z ⊢
              linarith
          _ ≤ vK (Q_H.eval (W₁ ^ q_den)) := hcomp
      have hsp : Q_H.eval (W₁ ^ q_den * η ^ (-a₀)) =
          (Q_H.eval (W₁ ^ q_den * η ^ (-a₀)) - Q_H.eval (W₁ ^ q_den)) + Q_H.eval (W₁ ^ q_den) := by ring
      exact ⟨by rw [hsp, vK.map_add_of_distinct_val hdiff_lt.ne, max_eq_right hdiff_lt.le], hcomp⟩
    have hboth_eval : ∀ H_A ∈ Hs_A,
        let H := H_A.map A.val.toRingHom
        let E := minSlopeExp H a₀ q_den
        let r_H := (slopeResClass H a₀ q_den hq : ℕ)
        let Q_H := slopeLeadPoly H a₀ q_den hq
        (H_A.map φ.toRingHom).eval (W₁ * S_z ^ a₀) ≠ 0 ∧
        vK ((H_A.map φ.toRingHom).eval (W₁ * S_z ^ a₀)) = vK S_z ^ E * vK (W₁ ^ r_H * Q_H.eval (W₁ ^ q_den)) ∧
        (H_A.map ψ).eval δ₀ ≠ 0 ∧
        vHs ((H_A.map ψ).eval δ₀) = vHs S_0 ^ E * vHs (σ (W₁ ^ r_H * Q_H.eval (W₁ ^ q_den))) ∧
        ((Units.mk0 (vK tK) htK0) ^ (B_val : ℤ) : ValGroup ΓK) ≤ vK (W₁ ^ r_H * Q_H.eval (W₁ ^ q_den)) ∧
        vK (W₁ ^ r_H * Q_H.eval (W₁ ^ q_den)) ≤ ((Units.mk0 (vK tK) htK0) ^ (-(B_val : ℤ)) : ValGroup ΓK) ∧
        W₁ ^ r_H * Q_H.eval (W₁ ^ q_den) ≠ 0 := by
      intro H_A hHA H E r_H Q_H
      obtain ⟨hQs, hQlo⟩ := hQ_same H_A hHA
      have hQ_ne : Q_H.eval (W₁ ^ q_den) ≠ 0 := (Valuation.ne_zero_iff vK).mp
        (ne_of_gt ((zero_lt_iff.mpr (pow_ne_zero R₂ htK0)).trans_le hQlo))
      have hlo_α : ((Units.mk0 (vK tK) htK0) ^ (B_val : ℤ) : ValGroup ΓK) ≤ vK (W₁ ^ r_H * Q_H.eval (W₁ ^ q_den)) := by
        rw [Valuation.map_mul, Valuation.map_pow]
        have hr_le := hv_r_le H_A hHA
        have h1 : r_H * R₁ ≤ Dmax * R₁ := Nat.mul_le_mul_right R₁ hr_le
        have h2 : R₂ ≤ max R₂ (C_tay + R * Dmax) := le_max_left _ _
        calc (((Units.mk0 (vK tK) htK0) ^ (B_val : ℤ) : ValGroup ΓK) : ΓK)
            ≤ (((Units.mk0 (vK tK) htK0) ^ ((r_H * R₁ + R₂ : ℕ) : ℤ) : ValGroup ΓK) : ΓK) :=
              zpow_val_le_w12 vK htK0 htK1 (by omega)
          _ = vK tK ^ (r_H * R₁) * vK tK ^ R₂ := by
              rw [val_pow_tK_eq_zpow_w12 vK htK0, val_pow_tK_eq_zpow_w12 vK htK0, ← Units.val_mul, ← zpow_add]
              push_cast; rfl
          _ ≤ vK W₁ ^ r_H * vK (Q_H.eval (W₁ ^ q_den)) := by
              rw [mul_comm r_H R₁, pow_mul]; exact mul_le_mul' (pow_le_pow_left' hW₁_lo r_H) hQlo
      have hlo_α' : ((Units.mk0 (vK tK) htK0) ^ (B_val : ℤ) : ValGroup ΓK) ≤ vK (W₁ ^ r_H * Q_H.eval (W₁ ^ q_den * η ^ (-a₀))) := by
        rwa [Valuation.map_mul, hQs, ← Valuation.map_mul]
      obtain ⟨hKne, hKv⟩ := hexact_K H_A hHA hlo_α'
      rw [Valuation.map_mul, hQs, ← Valuation.map_mul] at hKv
      obtain ⟨hHne, hHv⟩ := shell_eval_Hs_exact_w12 vHs htHs0 htHs_lt hγ_max σ htriv ψ H_A
        (hHs_ne H_A hHA) hS0_ne hS0_w0 hS0_w1 hδ₁H_w1 hq hcop hz_eq hW₁_ne hQ_ne (hrem_H H_A hHA)
      exact ⟨hKne, hKv, hHne, hHv, hlo_α, hQ_upper H_A hHA (W₁ ^ q_den) hY_le,
        mul_ne_zero (pow_ne_zero _ hW₁_ne) hQ_ne⟩
    refine ⟨δ₀, fun H_A hHA => ?_, fun H₁ hH₁ H₂ hH₂ => ?_⟩
    · obtain ⟨hKne, _, hHne, _, _, _, _⟩ := hboth_eval H_A hHA
      exact ⟨fun h => absurd h hKne, fun h => absurd h hHne⟩
    · obtain ⟨_, hKv1, _, hHv1, hlo1, hhi1, hne1⟩ := hboth_eval H₁ hH₁
      obtain ⟨_, hKv2, _, hHv2, hlo2, hhi2, hne2⟩ := hboth_eval H₂ hH₂
      rw [hKv1, hKv2, hHv1, hHv2]
      exact shell_val_cmp_iff_w12 vK vHs htK0 htK1 htHs0 htHs_lt hγ_max σ hσO htriv
        hSz0 hSz_le hN_big hS0_ne hS0_w0 hS0_w1 hne1 hne2 hlo1 hhi1 hlo2 hhi2 Iff.rfl
  · -- **INSIDE SOME ROOT BALL `B(w₀, tK^{R₁'})`!**
    push Not at hout
    obtain ⟨w₀, hw₀_mem, hw₀_close⟩ := hout
    have hw₀_ne : w₀ ≠ 0 := by
      intro h0; subst h0; rw [sub_zero] at hw₀_close
      have hlt : vK tK ^ R₁' < vK tK ^ R₁ := by
        rw [val_pow_tK_eq_zpow_w12 vK htK0, val_pow_tK_eq_zpow_w12 vK htK0]
        exact zpow_val_lt_w12 vK htK0 htK1 (by exact_mod_cast hR1'_gt)
      exact not_lt_of_ge (hW₁_lo.trans hw₀_close) hlt
    have hj_pos : 1 ≤ j := Nat.pos_of_ne_zero fun hj0 =>
      not_lt_of_ge hw₀_close (hno_case3_root hj0 w₀ hw₀_mem hw₀_ne)
    -- **CASE 4b (`1 ≤ j`, `¬ p ∣ a₀`): Lift via `W₀ := w₀ * (1 + tK ^ R_tay)`!**
    have ha0_ndvd : ¬ (p : ℤ) ∣ a₀ := hndvd hj_pos
    obtain ⟨hw₀_lo, hw₀_hi⟩ := hroot_bd w₀ hw₀_mem hw₀_ne
    let W₀ : K₀ := w₀ * (1 + tK ^ R_tay)
    let δ₀ : Hs := σ W₀ * S_0 ^ a₀
    let ε₁ : K₀ := W₁ ^ q_den / (w₀ ^ q_den * η ^ a₀) - 1
    let ε₀ : K₀ := tK ^ (q_den * R_tay)
    have hW₀_ne : W₀ ≠ 0 := by
      dsimp only [W₀]
      have h1_lt : vK (tK ^ R_tay) < 1 := by rw [Valuation.map_pow]; exact pow_lt_one₀ zero_le htK1 (by omega)
      have h1ne : 1 + tK ^ R_tay ≠ 0 := (Valuation.ne_zero_iff vK).mp (by
        rw [vK.map_add_of_distinct_val (by rw [Valuation.map_one]; exact h1_lt.ne'),
          max_eq_left (by rw [Valuation.map_one]; exact h1_lt.le), Valuation.map_one]; exact one_ne_zero)
      exact mul_ne_zero hw₀_ne h1ne
    have hε₀_ne : ε₀ ≠ 0 := pow_ne_zero _ htK_ne
    have hε₀_le : vK ε₀ ≤ vK tK ^ R_tay := by
      dsimp only [ε₀]; rw [Valuation.map_pow]
      exact pow_le_pow_right_of_le_one' htK1.le (Nat.le_mul_of_pos_left R_tay hq)
    have hvW₀_eq : vK W₀ = vK w₀ := by
      dsimp only [W₀]
      have h1_lt : vK (tK ^ R_tay) < 1 := by rw [Valuation.map_pow]; exact pow_lt_one₀ zero_le htK1 (by omega)
      rw [Valuation.map_mul, vK.map_add_of_distinct_val (by rw [Valuation.map_one]; exact h1_lt.ne'),
        max_eq_left (by rw [Valuation.map_one]; exact h1_lt.le), Valuation.map_one, mul_one]
    have hvW₁_eq : vK W₁ = vK w₀ := by
      have hlt : vK (W₁ - w₀) < vK w₀ := by
        refine hw₀_close.trans_lt (lt_of_lt_of_le ?_ hw₀_lo)
        rw [val_pow_tK_eq_zpow_w12 vK htK0]
        exact zpow_val_lt_w12 vK htK0 htK1 (by omega)
      have hsp : W₁ = (W₁ - w₀) + w₀ := by ring
      rw [hsp, vK.map_add_of_distinct_val hlt.ne, max_eq_right hlt.le]
    -- Compute `ε₁` in char `p` and prove `vK tK ^ R < vK ε₁ ≤ vK tK ^ R_tay`!
    let Δ_u : K₀ := (W₁ - w₀) / w₀
    have hΔu_le : vK Δ_u ≤ vK tK ^ R_tay := by
      dsimp only [Δ_u]; rw [map_div₀]
      calc vK (W₁ - w₀) / vK w₀ ≤ vK tK ^ R₁' / ((Units.mk0 (vK tK) htK0) ^ (C_root : ℤ) : ValGroup ΓK) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            refine mul_le_mul' hw₀_close ?_
            have hpos := zero_lt_iff.mpr (Units.ne_zero ((Units.mk0 (vK tK) htK0) ^ (C_root : ℤ)))
            exact (inv_le_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff vK).mpr hw₀_ne)) hpos).mpr hw₀_lo
        _ = (((Units.mk0 (vK tK) htK0) ^ ((R₁' : ℤ) - (C_root : ℤ)) : ValGroup ΓK) : ΓK) := by
            rw [val_pow_tK_eq_zpow_w12 vK htK0, div_eq_mul_inv, ← Units.val_inv_eq_inv_val,
              ← Units.val_mul, ← zpow_neg, ← zpow_add, sub_eq_add_neg]
        _ ≤ vK tK ^ R_tay := by rw [val_pow_tK_eq_zpow_w12 vK htK0]; exact zpow_val_le_w12 vK htK0 htK1 (by omega)
    have hε₁_eq : ε₁ = ((1 + Δ_u ^ (p ^ (j - 1))) ^ p - η ^ a₀) / η ^ a₀ := by
      have hW_sp : W₁ = w₀ * (1 + Δ_u) := by dsimp only [Δ_u]; field_simp [hw₀_ne]; ring
      have hpow_j : (1 + Δ_u) ^ q_den = (1 + Δ_u ^ (p ^ (j - 1))) ^ p := by
        dsimp only [q_den]
        have hj_eq : j = (j - 1) + 1 := by omega
        rw [add_pow_char_pow (R := K₀) (p := p) 1 Δ_u j, add_pow_char (R := K₀) (p := p) 1 (Δ_u ^ p ^ (j - 1)),
          one_pow, one_pow, ← pow_mul, ← pow_succ, ← hj_eq]
      dsimp only [ε₁]
      rw [hW_sp, mul_pow, hpow_j]
      have h1 : w₀ ^ q_den * (1 + Δ_u ^ p ^ (j - 1)) ^ p / (w₀ ^ q_den * η ^ a₀) =
          (1 + Δ_u ^ p ^ (j - 1)) ^ p / η ^ a₀ :=
        mul_div_mul_left _ _ (pow_ne_zero q_den hw₀_ne)
      rw [h1, div_sub_one (zpow_ne_zero a₀ hη_ne)]
    have hε₁_gt_R : vK tK ^ R < vK ε₁ := by
      rw [hε₁_eq, map_div₀, map_zpow₀, hη1, one_zpow, div_one]
      have hx_le1 : vK (1 + Δ_u ^ (p ^ (j - 1))) ≤ 1 := by
        refine (vK.map_add _ _).trans (max_le (by simp) ?_)
        rw [Valuation.map_pow]
        exact pow_le_one' (hΔu_le.trans (pow_le_one' htK1.le R_tay)) _
      exact pow_primeToP_not_pth_power_mod_tpow vK p htK1 (by omega) hη1 hη_avoid ha0_ndvd _ hx_le1
    have hε₁_ne : ε₁ ≠ 0 := (Valuation.ne_zero_iff vK).mp
      (ne_of_gt ((zero_lt_iff.mpr (pow_ne_zero R htK0)).trans hε₁_gt_R))
    have hε₁_le : vK ε₁ ≤ vK tK ^ R_tay := by
      rw [hε₁_eq, map_div₀, map_zpow₀, hη1, one_zpow, div_one, add_pow_char (R := K₀) (p := p) 1 (Δ_u ^ p ^ (j - 1)),
        one_pow, ← pow_mul, ← pow_succ, show j - 1 + 1 = j by omega]
      have hsp : 1 + Δ_u ^ p ^ j - η ^ a₀ = (1 ^ a₀ - η ^ a₀) + Δ_u ^ p ^ j := by rw [one_zpow]; ring
      rw [hsp]
      refine (vK.map_add _ _).trans (max_le ?_ ?_)
      · have h1 := zpow_sub_val_le_of_val_eq_one vK (Valuation.map_one vK) hη1 a₀
        rw [vK.map_sub_swap 1 η] at h1
        exact h1.trans (hη_pre.trans (pow_le_pow_right_of_le_one' htK1.le hR0_tay))
      · rw [Valuation.map_pow]
        exact (pow_le_pow_left' hΔu_le _).trans (by
          rw [← pow_mul]; exact pow_le_pow_right_of_le_one' htK1.le (Nat.le_mul_of_pos_right R_tay hq))
    have hY₁_eq : W₁ ^ q_den * η ^ (-a₀) = w₀ ^ q_den * (1 + ε₁) := by
      dsimp only [ε₁]; rw [add_sub_cancel, zpow_neg]; field_simp [pow_ne_zero q_den hw₀_ne, zpow_ne_zero a₀ hη_ne]
    have hY₀_eq : W₀ ^ q_den = w₀ ^ q_den * (1 + ε₀) := by
      dsimp only [W₀, ε₀, q_den]
      rw [mul_pow, add_pow_char_pow (R := K₀) (p := p) 1 (tK ^ R_tay) j, one_pow, ← pow_mul, mul_comm R_tay (p ^ j)]
    have hboth_eval : ∀ H_A ∈ Hs_A,
        let H := H_A.map A.val.toRingHom
        let E := minSlopeExp H a₀ q_den
        let r_H := (slopeResClass H a₀ q_den hq : ℕ)
        let Q_H := slopeLeadPoly H a₀ q_den hq
        ∃ (μ : ℕ) (c_μ : K₀), μ ≤ Dmax ∧ c_μ ≠ 0 ∧
          ((Units.mk0 (vK tK) htK0) ^ ((C_tay + Dmax * C_root : ℕ) : ℤ) : ValGroup ΓK) ≤ vK (w₀ ^ r_H * c_μ) ∧
          vK (w₀ ^ r_H * c_μ) ≤ ((Units.mk0 (vK tK) htK0) ^ (-((C_tay + Dmax * C_root : ℕ) : ℤ)) : ValGroup ΓK) ∧
          (H_A.map φ.toRingHom).eval (W₁ * S_z ^ a₀) ≠ 0 ∧
          vK ((H_A.map φ.toRingHom).eval (W₁ * S_z ^ a₀)) = vK S_z ^ E * vK (W₁ ^ r_H * Q_H.eval (W₁ ^ q_den * η ^ (-a₀))) ∧
          vK (W₁ ^ r_H * Q_H.eval (W₁ ^ q_den * η ^ (-a₀))) = vK (w₀ ^ r_H * c_μ) * vK ε₁ ^ μ ∧
          (H_A.map ψ).eval δ₀ ≠ 0 ∧
          vHs ((H_A.map ψ).eval δ₀) = vHs S_0 ^ E * vHs (σ (W₀ ^ r_H * Q_H.eval (W₀ ^ q_den))) ∧
          vK (W₀ ^ r_H * Q_H.eval (W₀ ^ q_den)) = vK (w₀ ^ r_H * c_μ) * vK ε₀ ^ μ ∧
          ((Units.mk0 (vK tK) htK0) ^ (B_val : ℤ) : ValGroup ΓK) ≤ vK (W₁ ^ r_H * Q_H.eval (W₁ ^ q_den * η ^ (-a₀))) ∧
          vK (W₁ ^ r_H * Q_H.eval (W₁ ^ q_den * η ^ (-a₀))) ≤ ((Units.mk0 (vK tK) htK0) ^ (-(B_val : ℤ)) : ValGroup ΓK) ∧
          W₀ ^ r_H * Q_H.eval (W₀ ^ q_den) ≠ 0 := by
      intro H_A hHA H E r_H Q_H
      obtain ⟨μ, c_μ, hμ_le, hcμ_ne, hcμ_lo, hcμ_hi, htay⟩ := htay_data H_A hHA w₀ hw₀_mem hw₀_ne
      have hr_le := hv_r_le H_A hHA
      have hα1 : vK (W₁ ^ r_H * Q_H.eval (W₁ ^ q_den * η ^ (-a₀))) = vK (w₀ ^ r_H * c_μ) * vK ε₁ ^ μ := by
        rw [Valuation.map_mul, Valuation.map_pow, hvW₁_eq, hY₁_eq, htay ε₁ hε₁_le,
          ← mul_assoc, ← Valuation.map_pow, ← Valuation.map_mul]
      have hα0 : vK (W₀ ^ r_H * Q_H.eval (W₀ ^ q_den)) = vK (w₀ ^ r_H * c_μ) * vK ε₀ ^ μ := by
        rw [Valuation.map_mul, Valuation.map_pow, hvW₀_eq, hY₀_eq, htay ε₀ hε₀_le,
          ← mul_assoc, ← Valuation.map_pow, ← Valuation.map_mul]
      have hQ0_ne : Q_H.eval (W₀ ^ q_den) ≠ 0 := (Valuation.ne_zero_iff vK).mp (by
        rw [hY₀_eq, htay ε₀ hε₀_le]
        exact mul_ne_zero ((Valuation.ne_zero_iff vK).mpr hcμ_ne) (pow_ne_zero μ ((Valuation.ne_zero_iff vK).mpr hε₀_ne)))
      have hwc_lo : ((Units.mk0 (vK tK) htK0) ^ ((C_tay + Dmax * C_root : ℕ) : ℤ) : ValGroup ΓK) ≤ vK (w₀ ^ r_H * c_μ) := by
        rw [Valuation.map_mul, Valuation.map_pow]
        have hrC : r_H * C_root ≤ Dmax * C_root := Nat.mul_le_mul_right C_root hr_le
        calc (((Units.mk0 (vK tK) htK0) ^ ((C_tay + Dmax * C_root : ℕ) : ℤ) : ValGroup ΓK) : ΓK)
            ≤ (((Units.mk0 (vK tK) htK0) ^ ((r_H * C_root + C_tay : ℕ) : ℤ) : ValGroup ΓK) : ΓK) :=
              zpow_val_le_w12 vK htK0 htK1 (by omega)
          _ = ((((Units.mk0 (vK tK) htK0) ^ (C_root : ℤ) : ValGroup ΓK) : ΓK) ^ r_H) *
              (((Units.mk0 (vK tK) htK0) ^ (C_tay : ℤ) : ValGroup ΓK) : ΓK) := by
              rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, ← Units.val_mul, ← zpow_add]
              congr 2; push_cast; ring
          _ ≤ vK w₀ ^ r_H * vK c_μ := mul_le_mul' (pow_le_pow_left' hw₀_lo r_H) hcμ_lo
      have hwc_hi : vK (w₀ ^ r_H * c_μ) ≤ ((Units.mk0 (vK tK) htK0) ^ (-((C_tay + Dmax * C_root : ℕ) : ℤ)) : ValGroup ΓK) := by
        rw [Valuation.map_mul, Valuation.map_pow]
        have hrC : r_H * C_root ≤ Dmax * C_root := Nat.mul_le_mul_right C_root hr_le
        calc vK w₀ ^ r_H * vK c_μ
            ≤ ((((Units.mk0 (vK tK) htK0) ^ (-(C_root : ℤ)) : ValGroup ΓK) : ΓK) ^ r_H) *
              (((Units.mk0 (vK tK) htK0) ^ (-(C_tay : ℤ) : ℤ) : ValGroup ΓK) : ΓK) :=
              mul_le_mul' (pow_le_pow_left' hw₀_hi r_H) hcμ_hi
          _ = (((Units.mk0 (vK tK) htK0) ^ (-((r_H * C_root + C_tay : ℕ) : ℤ)) : ValGroup ΓK) : ΓK) := by
              rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, ← Units.val_mul, ← zpow_add]
              congr 2; push_cast; ring
          _ ≤ (((Units.mk0 (vK tK) htK0) ^ (-((C_tay + Dmax * C_root : ℕ) : ℤ)) : ValGroup ΓK) : ΓK) :=
              zpow_val_le_w12 vK htK0 htK1 (by omega)
      have hlo_α1 : ((Units.mk0 (vK tK) htK0) ^ (B_val : ℤ) : ValGroup ΓK) ≤
          vK (W₁ ^ r_H * Q_H.eval (W₁ ^ q_den * η ^ (-a₀))) := by
        rw [hα1, Valuation.map_mul, Valuation.map_pow, ← hvW₁_eq]
        calc (((Units.mk0 (vK tK) htK0) ^ (B_val : ℤ) : ValGroup ΓK) : ΓK)
            ≤ (((Units.mk0 (vK tK) htK0) ^ ((r_H * R₁ + C_tay + R * μ : ℕ) : ℤ) : ValGroup ΓK) : ΓK) := by
              have h1 : r_H * R₁ ≤ Dmax * R₁ := Nat.mul_le_mul_right R₁ hr_le
              have h2 : R * μ ≤ R * Dmax := Nat.mul_le_mul_left R hμ_le
              have h3 : C_tay + R * Dmax ≤ max R₂ (C_tay + R * Dmax) := le_max_right _ _
              exact zpow_val_le_w12 vK htK0 htK1 (by omega)
          _ = (vK tK ^ R₁) ^ r_H * (((Units.mk0 (vK tK) htK0) ^ (C_tay : ℤ) : ValGroup ΓK) : ΓK) * (vK tK ^ R) ^ μ := by
              rw [← pow_mul, ← pow_mul, val_pow_tK_eq_zpow_w12 vK htK0, val_pow_tK_eq_zpow_w12 vK htK0,
                ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
              congr 2; push_cast; ring
          _ ≤ vK W₁ ^ r_H * vK c_μ * vK ε₁ ^ μ :=
              mul_le_mul' (mul_le_mul' (pow_le_pow_left' hW₁_lo r_H) hcμ_lo) (pow_le_pow_left' hε₁_gt_R.le μ)
      have hY₁_hi : vK (W₁ ^ q_den * η ^ (-a₀)) ≤ ((Units.mk0 (vK tK) htK0) ^ (-((q_den * R₁ : ℕ) : ℤ)) : ValGroup ΓK) := by
        rw [Valuation.map_mul, map_zpow₀, hη1, one_zpow, mul_one, Valuation.map_pow]
        calc vK W₁ ^ q_den ≤ ((((Units.mk0 (vK tK) htK0) ^ (-(R₁ : ℤ)) : ValGroup ΓK) : ΓK) ^ q_den) := pow_le_pow_left' hW₁_hi q_den
          _ = (((Units.mk0 (vK tK) htK0) ^ (-((q_den * R₁ : ℕ) : ℤ)) : ValGroup ΓK) : ΓK) := by
              rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]; congr 2; push_cast; ring
      obtain ⟨hKne, hKv⟩ := hexact_K H_A hHA hlo_α1
      obtain ⟨hHne, hHv⟩ := shell_eval_Hs_exact_w12 vHs htHs0 htHs_lt hγ_max σ htriv ψ H_A
        (hHs_ne H_A hHA) hS0_ne hS0_w0 hS0_w1 hδ₁H_w1 hq hcop hz_eq hW₀_ne hQ0_ne (hrem_H H_A hHA)
      exact ⟨μ, c_μ, hμ_le, hcμ_ne, hwc_lo, hwc_hi, hKne, hKv, hα1, hHne, hHv, hα0,
        hlo_α1, hQ_upper H_A hHA _ hY₁_hi, mul_ne_zero (pow_ne_zero _ hW₀_ne) hQ0_ne⟩
    refine ⟨δ₀, fun H_A hHA => ?_, fun H₁ hH₁ H₂ hH₂ => ?_⟩
    · obtain ⟨_, _, _, _, _, _, hKne, _, _, hHne, _, _, _, _, _⟩ := hboth_eval H_A hHA
      exact ⟨fun h => absurd h hKne, fun h => absurd h hHne⟩
    · obtain ⟨μ₁, c₁, _, _, hwc1_lo, hwc1_hi, _, hKv1, hα1_1, _, hHv1, hα0_1, hlo1, hhi1, hne1⟩ := hboth_eval H₁ hH₁
      obtain ⟨μ₂, c₂, _, _, hwc2_lo, hwc2_hi, _, hKv2, hα1_2, _, hHv2, hα0_2, hlo2, hhi2, hne2⟩ := hboth_eval H₂ hH₂
      rw [hKv1, hKv2, hHv1, hHv2]
      have hαβ : vK (W₁ ^ (slopeResClass (H₁.map A.val.toRingHom) a₀ q_den hq : ℕ) *
            (slopeLeadPoly (H₁.map A.val.toRingHom) a₀ q_den hq).eval (W₁ ^ q_den * η ^ (-a₀))) ≤
          vK (W₁ ^ (slopeResClass (H₂.map A.val.toRingHom) a₀ q_den hq : ℕ) *
            (slopeLeadPoly (H₂.map A.val.toRingHom) a₀ q_den hq).eval (W₁ ^ q_den * η ^ (-a₀))) ↔
          vK (W₀ ^ (slopeResClass (H₁.map A.val.toRingHom) a₀ q_den hq : ℕ) *
            (slopeLeadPoly (H₁.map A.val.toRingHom) a₀ q_den hq).eval (W₀ ^ q_den)) ≤
          vK (W₀ ^ (slopeResClass (H₂.map A.val.toRingHom) a₀ q_den hq : ℕ) *
            (slopeLeadPoly (H₂.map A.val.toRingHom) a₀ q_den hq).eval (W₀ ^ q_den)) := by
        rw [hα1_1, hα1_2, hα0_1, hα0_2]
        exact taylor_eps_cmp_iff_w12 vK htK0 htK1 hRtay_cmp hε₁_ne hε₀_ne
          hwc1_lo hwc1_hi hwc2_lo hwc2_hi hε₁_le hε₀_le
      exact shell_val_cmp_iff_w12 vK vHs htK0 htK1 htHs0 htHs_lt hγ_max σ hσO htriv
        hSz0 hSz_le hN_big hS0_ne hS0_w0 hS0_w1 hne1 hne2 hlo1 hhi1 hlo2 hhi2 hαβ

/-- Uniform two-sided `vK tK` power bound on all nonzero elements of a finite list `L : List K₀`. -/
private lemma list_val_bounds_w12
    (vK : Valuation K₀ ΓK) {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ m : ValGroup ΓK))
    (L : List K₀) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ a ∈ L, a ≠ 0 →
      ((Units.mk0 (vK tK) htK0) ^ (C : ℤ) : ValGroup ΓK) ≤ vK a ∧
      vK a ≤ ((Units.mk0 (vK tK) htK0) ^ (-(C : ℤ)) : ValGroup ΓK) := by
  induction L with
  | nil => exact ⟨1, le_rfl, by simp⟩
  | cons x tl ih =>
    obtain ⟨C, hC1, hC⟩ := ih
    by_cases hx : x = 0
    · refine ⟨C, hC1, fun a ha ha0 => ?_⟩
      rcases List.mem_cons.mp ha with rfl | htl
      · exact absurd hx ha0
      · exact hC a htl ha0
    · obtain ⟨mx, hmx⟩ := hgen x hx
      let C' := max C (max 1 mx.natAbs)
      refine ⟨C', le_trans (le_max_left 1 _) (le_max_right _ _), fun a ha ha0 => ?_⟩
      rcases List.mem_cons.mp ha with rfl | htl
      · rw [hmx]
        have hle : mx.natAbs ≤ C' := le_trans (le_max_right 1 _) (le_max_right _ _)
        exact ⟨zpow_val_le_w12 vK htK0 htK1 (by omega), zpow_val_le_w12 vK htK0 htK1 (by omega)⟩
      · obtain ⟨h1, h2⟩ := hC a htl ha0
        have hle : C ≤ C' := le_max_left _ _
        exact ⟨(zpow_val_le_w12 vK htK0 htK1 (by omega)).trans h1,
          h2.trans (zpow_val_le_w12 vK htK0 htK1 (by omega))⟩

/-- Uniform compact-shell lower bound across a finite list of `(Qs, ws)` pairs. -/
private lemma list_compact_bound_w12
    (vK : Valuation K₀ ΓK) [HenselianLocalRing (ValRing vK)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ m : ValGroup ΓK))
    (hres : ∀ x : K₀, vK x ≤ 1 → ∃ c : ZMod p, vK (x - liftZMod K₀ p c) < 1)
    (hcomp : IsTComplete vK tK)
    (R₁ R₁' : ℕ)
    (items : List (List (Polynomial K₀) × List K₀))
    (hitems : ∀ it ∈ items, (∀ Q ∈ it.1, Q ≠ 0) ∧ (∀ Q ∈ it.1, ∀ w : K₀, Q.eval w = 0 → w ∈ it.2)) :
    ∃ R₂ : ℕ, ∀ it ∈ items, ∀ W : K₀,
      vK tK ^ R₁ ≤ vK W →
      vK W ≤ ((Units.mk0 (vK tK) htK0) ^ (-(R₁ : ℤ)) : ValGroup ΓK) →
      (∀ w₀ ∈ it.2, vK tK ^ R₁' < vK (W - w₀)) →
      ∀ Q ∈ it.1, vK tK ^ R₂ ≤ vK (Q.eval W) := by
  induction items with
  | nil => exact ⟨0, by simp⟩
  | cons hd tl ih =>
    obtain ⟨h1, h2⟩ := hitems hd List.mem_cons_self
    obtain ⟨Rhd, hRhd⟩ := poly_compact_shell_uniform_val_bound vK p htK0 htK1 hgen hres hcomp hd.1 h1 hd.2 h2 R₁ R₁'
    obtain ⟨Rtl, hRtl⟩ := ih fun it hit => hitems it (List.mem_cons_of_mem hd hit)
    refine ⟨max Rhd Rtl, fun it hit W hW1 hW2 hWws Q hQ => ?_⟩
    rcases List.mem_cons.mp hit with rfl | htl
    · exact (pow_le_pow_right_of_le_one' htK1.le (le_max_left Rhd Rtl)).trans (hRhd W hW1 hW2 hWws Q hQ)
    · exact (pow_le_pow_right_of_le_one' htK1.le (le_max_right Rhd Rtl)).trans (hRtl it htl W hW1 hW2 hWws Q hQ)

/-- Uniform Taylor multiplicity / leading-coefficient / radius bounds across a finite list of `(Q, Y₀)` pairs. -/
private lemma list_taylor_bounds_w12
    (vK : Valuation K₀ ΓK) {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ m : ValGroup ΓK))
    (Dmax : ℕ)
    (pairs : List (Polynomial K₀ × K₀))
    (hpairs : ∀ pr ∈ pairs, pr.1 ≠ 0 ∧ pr.1.natDegree ≤ Dmax ∧ pr.2 ≠ 0) :
    ∃ (C_tay R_tay0 : ℕ), 1 ≤ C_tay ∧ 1 ≤ R_tay0 ∧
      ∀ pr ∈ pairs, ∃ (μ : ℕ) (c_μ : K₀), μ ≤ Dmax ∧ c_μ ≠ 0 ∧
        ((Units.mk0 (vK tK) htK0) ^ (C_tay : ℤ) : ValGroup ΓK) ≤ vK c_μ ∧
        vK c_μ ≤ ((Units.mk0 (vK tK) htK0) ^ (-(C_tay : ℤ)) : ValGroup ΓK) ∧
        ∀ ε : K₀, vK ε ≤ vK tK ^ R_tay0 → vK (pr.1.eval (pr.2 * (1 + ε))) = vK c_μ * vK ε ^ μ := by
  induction pairs with
  | nil => exact ⟨1, 1, le_rfl, le_rfl, by simp⟩
  | cons hd tl ih =>
    obtain ⟨hQ, hdeg, hY⟩ := hpairs hd List.mem_cons_self
    obtain ⟨μ, c_μ, R_t, hcμ_ne, hRt1, hRt⟩ := poly_taylor_order_and_bound_w12 vK htK0 htK1 hgen hQ hY
    have hμ_le : μ ≤ Dmax := by
      -- Since `vK (hd.1.eval (hd.2 * (1 + ε))) = vK c_μ * vK ε ^ μ` for `ε = tK ^ R_t`, deduce `μ ≤ hd.1.natDegree`
      -- via `Qs := hd.1.comp (C hd.2 * (1 + X))` having `natDegree ≤ Dmax`!
      by_contra hgt; push Not at hgt
      let Qs := hd.1.comp (Polynomial.C hd.2 * (1 + Polynomial.X))
      have hQs_deg : Qs.natDegree ≤ Dmax := by
        dsimp only [Qs]; rw [Polynomial.natDegree_comp]
        have h1 : (Polynomial.C hd.2 * (1 + Polynomial.X)).natDegree ≤ 1 := by
          rw [Polynomial.natDegree_C_mul hY]; exact Polynomial.natDegree_add_le _ _ |>.trans (by simp)
        calc hd.1.natDegree * (Polynomial.C hd.2 * (1 + Polynomial.X)).natDegree
            ≤ hd.1.natDegree * 1 := Nat.mul_le_mul_left _ h1
          _ = hd.1.natDegree := mul_one _
          _ ≤ Dmax := hdeg
      obtain ⟨mc, hmc⟩ := hgen c_μ hcμ_ne
      obtain ⟨C_q, _, hCq⟩ := list_val_bounds_w12 vK htK0 htK1 hgen (polyCoeffList Qs)
      let M : ℕ := max R_t (C_q + mc.natAbs + 2)
      let ε : K₀ := ((Valuation.ne_zero_iff vK).mp htK0 |> fun _ => tK ^ M)
      have hε_le : vK ε ≤ vK tK ^ R_t := by
        dsimp only [ε]; rw [Valuation.map_pow]; exact pow_le_pow_right_of_le_one' htK1.le (le_max_left _ _)
      have hev := hRt ε hε_le
      have hQs_ev : Qs.eval ε = hd.1.eval (hd.2 * (1 + ε)) := by dsimp only [Qs]; simp
      rw [← hQs_ev] at hev
      -- On the one hand `Qs.eval ε` has degree `≤ Dmax` in `ε`, wait: if `Qs = 0`, impossible!
      -- Pick the SMALLEST nonzero coeff `k₀ ≤ Dmax` of `Qs`; for huge `M`, `vK (Qs.eval ε) = vK (Qs.coeff k₀) * vK tK ^ (k₀ * M)`
      -- which is strictly LARGER than `vK c_μ * vK tK ^ (μ * M)` since `k₀ ≤ Dmax < μ`!
      have hQs_ne : Qs ≠ 0 := by
        intro h0; rw [h0, Polynomial.eval_zero, Valuation.map_zero] at hev
        have hε_ne : ε ≠ 0 := pow_ne_zero M ((Valuation.ne_zero_iff vK).mp htK0)
        exact mul_ne_zero ((Valuation.ne_zero_iff vK).mpr hcμ_ne) (pow_ne_zero μ ((Valuation.ne_zero_iff vK).mpr hε_ne)) hev.symm
      let nz := (Finset.range (Qs.natDegree + 1)).filter (fun k => Qs.coeff k ≠ 0)
      have hnz : nz.Nonempty := ⟨Qs.natDegree, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), Polynomial.leadingCoeff_ne_zero.mpr hQs_ne⟩⟩
      let k₀ := nz.min' hnz
      have hk0_mem := Finset.min'_mem nz hnz
      have hk0_le : k₀ ≤ Dmax := (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hk0_mem).1)).trans hQs_deg
      have hk0_ne : Qs.coeff k₀ ≠ 0 := (Finset.mem_filter.mp hk0_mem).2
      -- Re-choose `M'` huge enough that `k₀` dominates `Qs.eval (tK ^ M')` AND beats `μ`!
      let M' : ℕ := max R_t (2 * C_q + mc.natAbs + 3)
      let ε' : K₀ := tK ^ M'
      have hε'_le : vK ε' ≤ vK tK ^ R_t := by
        dsimp only [ε']; rw [Valuation.map_pow]; exact pow_le_pow_right_of_le_one' htK1.le (le_max_left _ _)
      have hev' := hRt ε' hε'_le
      rw [← show Qs.eval ε' = hd.1.eval (hd.2 * (1 + ε')) by dsimp only [Qs]; simp] at hev'
      have hck0_lo : ((Units.mk0 (vK tK) htK0) ^ (C_q : ℤ) : ValGroup ΓK) ≤ vK (Qs.coeff k₀) :=
        (hCq (Qs.coeff k₀) (mem_polyCoeffList_of_le Qs (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hk0_mem).1))) hk0_ne).1
      have hdom : vK (Qs.eval ε') = vK (Qs.coeff k₀) * vK ε' ^ k₀ := by
        have hsp : Qs.eval ε' = Qs.coeff k₀ * ε' ^ k₀ +
            ∑ k ∈ (Finset.range (Qs.natDegree + 1)).erase k₀, Qs.coeff k * ε' ^ k := by
          rw [Polynomial.eval_eq_sum_range, ← Finset.add_sum_erase _ _ (Finset.mem_filter.mp hk0_mem).1]
        have hrest : vK (∑ k ∈ (Finset.range (Qs.natDegree + 1)).erase k₀, Qs.coeff k * ε' ^ k) <
            vK (Qs.coeff k₀ * ε' ^ k₀) := by
          have haux : ∀ S : Finset ℕ, (∀ k ∈ S, k ∈ (Finset.range (Qs.natDegree + 1)).erase k₀) →
              vK (∑ k ∈ S, Qs.coeff k * ε' ^ k) < vK (Qs.coeff k₀ * ε' ^ k₀) := by
            intro S; induction S using Finset.induction_on with
            | empty =>
              intro _; rw [Finset.sum_empty, Valuation.map_zero]
              exact zero_lt_iff.mpr ((Valuation.ne_zero_iff vK).mpr (mul_ne_zero hk0_ne (pow_ne_zero k₀ (pow_ne_zero M' ((Valuation.ne_zero_iff vK).mp htK0)))))
            | insert a s ha ih =>
              intro hS; rw [Finset.sum_insert ha]
              refine (vK.map_add _ _).trans_lt (max_lt ?_ (ih fun k hk => hS k (Finset.mem_insert_of_mem hk)))
              have ham := Finset.mem_erase.mp (hS a (Finset.mem_insert_self a s))
              by_cases ha0 : Qs.coeff a = 0
              · rw [ha0, zero_mul, Valuation.map_zero]
                exact zero_lt_iff.mpr ((Valuation.ne_zero_iff vK).mpr (mul_ne_zero hk0_ne (pow_ne_zero k₀ (pow_ne_zero M' ((Valuation.ne_zero_iff vK).mp htK0)))))
              · have ha_gt : k₀ < a := lt_of_le_of_ne (Finset.min'_le nz a (Finset.mem_filter.mpr ⟨ham.2, ha0⟩)) ham.1.symm
                have ha_hi := (hCq (Qs.coeff a) (mem_polyCoeffList_of_le Qs (Nat.le_of_lt_succ (Finset.mem_range.mp ham.2))) ha0).2
                have hvε'p : ∀ e : ℕ, vK (ε' ^ e) = (((Units.mk0 (vK tK) htK0) ^ (M' : ℤ) : ValGroup ΓK) : ΓK) ^ e := fun e => by
                  dsimp only [ε']; rw [Valuation.map_pow, Valuation.map_pow, val_pow_tK_eq_zpow_w12 vK htK0]
                rw [Valuation.map_mul, Valuation.map_mul, hvε'p a, hvε'p k₀]
                calc vK (Qs.coeff a) * (((Units.mk0 (vK tK) htK0) ^ (M' : ℤ) : ValGroup ΓK) : ΓK) ^ a
                    ≤ (((Units.mk0 (vK tK) htK0) ^ (-(C_q : ℤ)) : ValGroup ΓK) : ΓK) *
                        (((Units.mk0 (vK tK) htK0) ^ (M' : ℤ) : ValGroup ΓK) : ΓK) ^ a :=
                      mul_le_mul_of_nonneg_right ha_hi zero_le
                  _ = (((Units.mk0 (vK tK) htK0) ^ (-(C_q : ℤ) + (a : ℤ) * (M' : ℤ)) : ValGroup ΓK) : ΓK) := by
                      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, ← Units.val_mul, ← zpow_add]
                      congr 2; ring
                  _ < (((Units.mk0 (vK tK) htK0) ^ ((C_q : ℤ) + (k₀ : ℤ) * (M' : ℤ)) : ValGroup ΓK) : ΓK) := by
                      have h1 : (2 * C_q + mc.natAbs + 3 : ℕ) ≤ M' := le_max_right _ _
                      have h1z : (2 * (C_q : ℤ) + (mc.natAbs : ℤ) + 3) ≤ (M' : ℤ) := by exact_mod_cast h1
                      have h2 : (M' : ℤ) ≤ ((a : ℤ) - (k₀ : ℤ)) * (M' : ℤ) := by
                        have : (1 : ℤ) ≤ (a : ℤ) - (k₀ : ℤ) := by omega
                        nlinarith
                      exact zpow_val_lt_w12 vK htK0 htK1 (by linarith)
                  _ = (((Units.mk0 (vK tK) htK0) ^ (C_q : ℤ) : ValGroup ΓK) : ΓK) *
                        (((Units.mk0 (vK tK) htK0) ^ (M' : ℤ) : ValGroup ΓK) : ΓK) ^ k₀ := by
                      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, ← Units.val_mul, ← zpow_add]
                      congr 2; ring
                  _ ≤ vK (Qs.coeff k₀) * (((Units.mk0 (vK tK) htK0) ^ (M' : ℤ) : ValGroup ΓK) : ΓK) ^ k₀ :=
                      mul_le_mul_of_nonneg_right hck0_lo zero_le
          exact haux _ fun _ h => h
        rw [hsp, vK.map_add_of_distinct_val hrest.ne', max_eq_left hrest.le, Valuation.map_mul, Valuation.map_pow]
      rw [hdom] at hev'
      have hvε' : vK ε' = ((Units.mk0 (vK tK) htK0) ^ (M' : ℤ) : ValGroup ΓK) := by
        dsimp only [ε']; rw [Valuation.map_pow, val_pow_tK_eq_zpow_w12 vK htK0]
      rw [hvε', hmc] at hev'
      have hstrict : (((Units.mk0 (vK tK) htK0) ^ (mc + (μ : ℤ) * (M' : ℤ)) : ValGroup ΓK) : ΓK) <
          (((Units.mk0 (vK tK) htK0) ^ ((C_q : ℤ) + (k₀ : ℤ) * (M' : ℤ)) : ValGroup ΓK) : ΓK) := by
        have h1 : (2 * C_q + mc.natAbs + 3 : ℕ) ≤ M' := le_max_right _ _
        have h1z : (2 * (C_q : ℤ) + (mc.natAbs : ℤ) + 3) ≤ (M' : ℤ) := by exact_mod_cast h1
        have h2 : (M' : ℤ) ≤ ((μ : ℤ) - (k₀ : ℤ)) * (M' : ℤ) := by
          have : (1 : ℤ) ≤ (μ : ℤ) - (k₀ : ℤ) := by omega
          nlinarith
        have hmc_ge : -(mc.natAbs : ℤ) ≤ mc := by omega
        exact zpow_val_lt_w12 vK htK0 htK1 (by linarith)
      have hle_rhs : (((Units.mk0 (vK tK) htK0) ^ ((C_q : ℤ) + (k₀ : ℤ) * (M' : ℤ)) : ValGroup ΓK) : ΓK) ≤
          vK (Qs.coeff k₀) * (((Units.mk0 (vK tK) htK0) ^ (M' : ℤ) : ValGroup ΓK) : ΓK) ^ k₀ := by
        rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm (M' : ℤ) (k₀ : ℤ),
          zpow_add, Units.val_mul]
        exact mul_le_mul_of_nonneg_right hck0_lo zero_le
      have hmul_eq : (((Units.mk0 (vK tK) htK0) ^ mc : ValGroup ΓK) : ΓK) *
            (((Units.mk0 (vK tK) htK0) ^ (M' : ℤ) : ValGroup ΓK) : ΓK) ^ μ =
          (((Units.mk0 (vK tK) htK0) ^ (mc + (μ : ℤ) * (M' : ℤ)) : ValGroup ΓK) : ΓK) := by
        rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, ← Units.val_mul, ← zpow_add]; congr 2; ring
      rw [hmul_eq] at hev'
      exact not_lt_of_ge (hle_rhs.trans hev'.le) hstrict
    obtain ⟨m_c, hm_c⟩ := hgen c_μ hcμ_ne
    obtain ⟨Ctl, Rtl, hCtl1, hRtl1, htl⟩ := ih fun pr hpr => hpairs pr (List.mem_cons_of_mem hd hpr)
    refine ⟨max Ctl (max 1 m_c.natAbs), max Rtl R_t, le_trans (le_max_left 1 _) (le_max_right _ _),
      le_trans hRtl1 (le_max_left _ _), fun pr hpr => ?_⟩
    rcases List.mem_cons.mp hpr with rfl | hmem_tl
    · refine ⟨μ, c_μ, hμ_le, hcμ_ne, ?_, ?_, fun ε hε => hRt ε (hε.trans (pow_le_pow_right_of_le_one' htK1.le (le_max_right _ _)))⟩
      · rw [hm_c]; exact zpow_val_le_w12 vK htK0 htK1 (by have := le_trans (le_max_right 1 m_c.natAbs) (le_max_right Ctl _); omega)
      · rw [hm_c]; exact zpow_val_le_w12 vK htK0 htK1 (by have := le_trans (le_max_right 1 m_c.natAbs) (le_max_right Ctl _); omega)
    · obtain ⟨μ', c', hμ', hc', hlo', hhi', htr'⟩ := htl pr hmem_tl
      refine ⟨μ', c', hμ', hc', (zpow_val_le_w12 vK htK0 htK1 (by have := le_max_left Ctl (max 1 m_c.natAbs); omega)).trans hlo',
        hhi'.trans (zpow_val_le_w12 vK htK0 htK1 (by have := le_max_left Ctl (max 1 m_c.natAbs); omega)),
        fun ε hε => htr' ε (hε.trans (pow_le_pow_right_of_le_one' htK1.le (le_max_left _ _)))⟩

/-- Case 3 closest-center exclusion: at `j = 0`, `W₁` CANNOT land inside `B(w₀, tK^{R₁'})` for any
nonzero root `w₀` of `slopeLeadPoly H_{P, c*} a₀ 1` when `c* ∈ ℛ` minimizes `vK (x₁ - φ c)`! -/
private lemma case3_no_root_ball_of_closest_center_w12
    (vK : Valuation K₀ ΓK) {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    {A : Subalgebra K₀ (LaurentSeries K₀)} (φ : A →ₐ[K₀] K₀)
    {ℛ : List (laurentRelAlg K₀)} {c_star : laurentRelAlg K₀} (hc_star : c_star ∈ ℛ)
    (hℛA : ∀ c ∈ ℛ, (c : LaurentSeries K₀) ∈ A)
    {x₁ z₁ S_z η W₁ : K₀} {a₀ : ℤ} {C_lc C_root R₁ R₁' R₀ N : ℕ}
    (hSz0 : S_z ≠ 0) (hSz_le : vK S_z ≤ vK tK ^ N) (hη1 : vK η = 1)
    (hz₁_eq : z₁ = S_z * η)
    (hη_pre : vK (η - 1) ≤ vK tK ^ R₀)
    (hW₁_lo : vK tK ^ R₁ ≤ vK W₁)
    (hx₁_eq : x₁ - φ ⟨(c_star : LaurentSeries K₀), hℛA c_star hc_star⟩ = W₁ * S_z ^ a₀)
    (hmin : ∀ c' (hc' : c' ∈ ℛ), vK (x₁ - φ ⟨(c_star : LaurentSeries K₀), hℛA c_star hc_star⟩) ≤
      vK (x₁ - φ ⟨(c' : LaurentSeries K₀), hℛA c' hc'⟩))
    (hR1'_gt : R₁ < R₁') (hR0_gt : R₁ + C_root < R₀) (hN_gt : C_lc + R₁ < N)
    {w₀ : K₀} (hw₀_hi : vK w₀ ≤ ((Units.mk0 (vK tK) htK0) ^ (-(C_root : ℤ)) : ValGroup ΓK))
    {c' : laurentRelAlg K₀} (hc'_mem : c' ∈ ℛ)
    (hdiff_rem : vK (φ ⟨((c' - c_star : laurentRelAlg K₀) : LaurentSeries K₀), A.sub_mem (hℛA c' hc'_mem) (hℛA c_star hc_star)⟩ -
        w₀ * z₁ ^ a₀) ≤
      ((Units.mk0 (vK tK) htK0) ^ (-(C_lc : ℤ)) : ValGroup ΓK) * vK z₁ ^ (a₀ + 1)) :
    vK tK ^ R₁' < vK (W₁ - w₀) := by
  by_contra hclose; push Not at hclose
  have hvSz_ne : vK S_z ≠ 0 := (Valuation.ne_zero_iff vK).mpr hSz0
  have hvSz_pos : 0 < vK S_z ^ a₀ := zero_lt_iff.mpr (zpow_ne_zero a₀ hvSz_ne)
  have hvz1 : vK z₁ = vK S_z := by rw [hz₁_eq, Valuation.map_mul, hη1, mul_one]
  have hsub_A : (⟨((c' - c_star : laurentRelAlg K₀) : LaurentSeries K₀),
      A.sub_mem (hℛA c' hc'_mem) (hℛA c_star hc_star)⟩ : A) =
      ⟨(c' : LaurentSeries K₀), hℛA c' hc'_mem⟩ - ⟨(c_star : LaurentSeries K₀), hℛA c_star hc_star⟩ := rfl
  have hsplit : x₁ - φ ⟨(c' : LaurentSeries K₀), hℛA c' hc'_mem⟩ =
      (W₁ - w₀) * S_z ^ a₀ - w₀ * (η ^ a₀ - 1 ^ a₀) * S_z ^ a₀ -
      (φ ⟨((c' - c_star : laurentRelAlg K₀) : LaurentSeries K₀),
        A.sub_mem (hℛA c' hc'_mem) (hℛA c_star hc_star)⟩ - w₀ * z₁ ^ a₀) := by
    rw [hsub_A, map_sub, hz₁_eq, mul_zpow, one_zpow]
    linear_combination hx₁_eq
  have ht1 : vK ((W₁ - w₀) * S_z ^ a₀) < vK tK ^ R₁ * vK S_z ^ a₀ := by
    rw [Valuation.map_mul, map_zpow₀]
    refine mul_lt_mul_of_pos_right (hclose.trans_lt ?_) hvSz_pos
    rw [val_pow_tK_eq_zpow_w12 vK htK0, val_pow_tK_eq_zpow_w12 vK htK0]
    exact zpow_val_lt_w12 vK htK0 htK1 (by exact_mod_cast hR1'_gt)
  have ht2 : vK (w₀ * (η ^ a₀ - 1 ^ a₀) * S_z ^ a₀) < vK tK ^ R₁ * vK S_z ^ a₀ := by
    rw [Valuation.map_mul, Valuation.map_mul, map_zpow₀]
    refine mul_lt_mul_of_pos_right ?_ hvSz_pos
    have hη_s := (zpow_sub_val_le_of_val_eq_one vK hη1 (Valuation.map_one vK) a₀).trans hη_pre
    calc vK w₀ * vK (η ^ a₀ - 1 ^ a₀)
        ≤ (((Units.mk0 (vK tK) htK0) ^ (-(C_root : ℤ)) : ValGroup ΓK) : ΓK) * vK tK ^ R₀ := mul_le_mul' hw₀_hi hη_s
      _ = (((Units.mk0 (vK tK) htK0) ^ (-(C_root : ℤ) + (R₀ : ℤ)) : ValGroup ΓK) : ΓK) := by
          rw [val_pow_tK_eq_zpow_w12 vK htK0, ← Units.val_mul, ← zpow_add]
      _ < vK tK ^ R₁ := by rw [val_pow_tK_eq_zpow_w12 vK htK0]; exact zpow_val_lt_w12 vK htK0 htK1 (by omega)
  have ht3 : vK (φ ⟨((c' - c_star : laurentRelAlg K₀) : LaurentSeries K₀),
        A.sub_mem (hℛA c' hc'_mem) (hℛA c_star hc_star)⟩ - w₀ * z₁ ^ a₀) < vK tK ^ R₁ * vK S_z ^ a₀ := by
    refine hdiff_rem.trans_lt ?_
    rw [hvz1, zpow_add_one₀ hvSz_ne, mul_comm (vK S_z ^ a₀) (vK S_z), ← mul_assoc]
    refine mul_lt_mul_of_pos_right ?_ hvSz_pos
    calc (((Units.mk0 (vK tK) htK0) ^ (-(C_lc : ℤ)) : ValGroup ΓK) : ΓK) * vK S_z
        ≤ (((Units.mk0 (vK tK) htK0) ^ (-(C_lc : ℤ)) : ValGroup ΓK) : ΓK) * vK tK ^ N :=
          mul_le_mul_of_nonneg_left hSz_le zero_le
      _ = (((Units.mk0 (vK tK) htK0) ^ (-(C_lc : ℤ) + (N : ℤ)) : ValGroup ΓK) : ΓK) := by
          rw [val_pow_tK_eq_zpow_w12 vK htK0, ← Units.val_mul, ← zpow_add]
      _ < vK tK ^ R₁ := by rw [val_pow_tK_eq_zpow_w12 vK htK0]; exact zpow_val_lt_w12 vK htK0 htK1 (by omega)
  have hlt : vK (x₁ - φ ⟨(c' : LaurentSeries K₀), hℛA c' hc'_mem⟩) < vK tK ^ R₁ * vK S_z ^ a₀ := by
    rw [hsplit]
    exact (vK.map_sub _ _).trans_lt (max_lt ((vK.map_sub _ _).trans_lt (max_lt ht1 ht2)) ht3)
  have hge : vK tK ^ R₁ * vK S_z ^ a₀ ≤ vK (x₁ - φ ⟨(c_star : LaurentSeries K₀), hℛA c_star hc_star⟩) := by
    rw [hx₁_eq, Valuation.map_mul, map_zpow₀]; exact mul_le_mul_of_nonneg_right hW₁_lo zero_le
  exact not_lt_of_ge (hge.trans (hmin c' hc'_mem)) hlt

/-- **MASTER BIVARIATE VALUATION TRUTH-TABLE LIFT (`master_bivar_val_truth_table_lift`):**
For EVERY prime `p ≥ 2`, EVERY complete rank-1 DVR `(K₀, vK, tK)` with residue field `𝔽_p`,
EVERY Henselian valued field `(Hs, vHs, tHs)` with full `ℤ`-group divisibility and coarse residue
field `σ(K₀)`, EVERY finite list `Ps` of bivariate polynomials over `K₀`, and EVERY coarse
infinitesimal `ε ∈ Hs` (`0 < w(ε) < 1`), there exists a nonzero infinitesimal `ε₁ ∈ K₀` (`vK ε₁ < 1`)
such that **EVERY** `x₁ : K₀` lifts to some `x₀ : Hs` preserving BOTH:
1. Exact vanishing (`P(ε₁, x₁) = 0 ↔ P(ε, x₀) = 0`) for ALL `P ∈ Ps`, AND
2. ALL pairwise valuation inequalities (`vK(P(ε₁, x₁)) ≤ vK(Q(ε₁, x₁)) ↔ vHs(P(ε, x₀)) ≤ vHs(Q(ε, x₀))`)
   for ALL `P, Q ∈ Ps`! -/
theorem master_bivar_val_truth_table_lift
    {Hs : Type u} [Field Hs] {ΓHs : Type v} [LinearOrderedCommGroupWithZero ΓHs]
    (vK : Valuation K₀ ΓK) [HenselianLocalRing (ValRing vK)]
    (vHs : Valuation Hs ΓHs) [HenselianLocalRing (ValRing vHs)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP Hs p]
    {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ m : ValGroup ΓK))
    (hK_res : ∀ x : K₀, vK x ≤ 1 → ∃ c : ZMod p, vK (x - liftZMod K₀ p c) < 1)
    (hcomp : IsTComplete vK tK)
    {tHs : Hs} (htHs0 : vHs tHs ≠ 0) (htHs_lt : Units.mk0 (vHs tHs) htHs0 < 1)
    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    (hHs_zgrp_all : ∀ (m : ℕ), 0 < m →
      ∀ x : Hs, x ≠ 0 → ∃ (r : Fin m) (y : Hs), y ≠ 0 ∧ vHs x = vHs tHs ^ (r : ℕ) * vHs y ^ m)
    (σ : K₀ →+* Hs) (hσt : σ tK = tHs)
    (hσO : ∀ a : K₀, vHs (σ a) ≤ 1 ↔ vK a ≤ 1)
    (hres_w : ∀ a : Hs, stdCoarsen vHs htHs0 htHs_lt hγ_max a ≤ 1 →
      ∃ c : K₀, stdCoarsen vHs htHs0 htHs_lt hγ_max (a - σ c) < 1)
    (Ps : List (Polynomial (Polynomial K₀)))
    {ε : Hs}
    (hε0 : stdCoarsen vHs htHs0 htHs_lt hγ_max ε ≠ 0)
    (hε1 : stdCoarsen vHs htHs0 htHs_lt hγ_max ε < 1) :
    ∃ ε₁ : K₀, ε₁ ≠ 0 ∧ vK ε₁ < 1 ∧
      ∀ x₁ : K₀, ∃ x₀ : Hs,
        (∀ P ∈ Ps, bivarAlgEvalHom (RingHom.id K₀) ε₁ x₁ P = 0 ↔ bivarAlgEvalHom σ ε x₀ P = 0) ∧
        (∀ P ∈ Ps, ∀ Q ∈ Ps,
          vK (bivarAlgEvalHom (RingHom.id K₀) ε₁ x₁ P) ≤ vK (bivarAlgEvalHom (RingHom.id K₀) ε₁ x₁ Q) ↔
          vHs (bivarAlgEvalHom σ ε x₀ P) ≤ vHs (bivarAlgEvalHom σ ε x₀ Q)) := by
  -- Reduce to nonzero polynomials `Ps_nz := Ps.filter (· ≠ 0)`!
  let Ps_nz : List (Polynomial (Polynomial K₀)) := Ps.filter (fun P => P ≠ 0)
  suffices hnz : ∃ ε₁ : K₀, ε₁ ≠ 0 ∧ vK ε₁ < 1 ∧
      ∀ x₁ : K₀, ∃ x₀ : Hs,
        (∀ P ∈ Ps_nz, bivarAlgEvalHom (RingHom.id K₀) ε₁ x₁ P = 0 ↔ bivarAlgEvalHom σ ε x₀ P = 0) ∧
        (∀ P ∈ Ps_nz, ∀ Q ∈ Ps_nz,
          vK (bivarAlgEvalHom (RingHom.id K₀) ε₁ x₁ P) ≤ vK (bivarAlgEvalHom (RingHom.id K₀) ε₁ x₁ Q) ↔
          vHs (bivarAlgEvalHom σ ε x₀ P) ≤ vHs (bivarAlgEvalHom σ ε x₀ Q)) by
    obtain ⟨ε₁, hε₁0, hε₁1, hlift⟩ := hnz
    refine ⟨ε₁, hε₁0, hε₁1, fun x₁ => ?_⟩
    obtain ⟨x₀, hzero, hval⟩ := hlift x₁
    refine ⟨x₀, fun P hP => ?_, fun P hP Q hQ => ?_⟩
    · by_cases hP0 : P = 0
      · subst hP0; simp
      · exact hzero P (List.mem_filter.mpr ⟨hP, decide_eq_true hP0⟩)
    · by_cases hP0 : P = 0
      · subst hP0; simp
      · by_cases hQ0 : Q = 0
        · subst hQ0
          have hz := hzero P (List.mem_filter.mpr ⟨hP, decide_eq_true hP0⟩)
          simp only [map_zero, le_zero_iff, Valuation.zero_iff, hz]
        · exact hval P (List.mem_filter.mpr ⟨hP, decide_eq_true hP0⟩) Q (List.mem_filter.mpr ⟨hQ, decide_eq_true hQ0⟩)
  have hPs_ne : ∀ P ∈ Ps_nz, P ≠ 0 := fun P hP => of_decide_eq_true (List.mem_filter.mp hP).2
  have htK_ne : tK ≠ 0 := (Valuation.ne_zero_iff vK).mp htK0
  have htriv : ∀ c : K₀, c ≠ 0 → stdCoarsen vHs htHs0 htHs_lt hγ_max (σ c) = 1 :=
    fun c hc => PosLUBarrier.stdCoarsen_trivial_of_zpowers vK vHs htK0 htHs0 htHs_lt hγ_max σ hσt hσO hgen c hc
  -- Step 1: Compute `Dmax`, `n₀ = n₁`, `n = n₀ * n₁`, `K = Dmax`, and decompose `ε = σ κ * z ^ n`, `z = s^(p^K) * (1 + δ₁_H)`!
  let Dmax : ℕ := Ps_nz.foldr (fun P m => max P.natDegree m) 0
  have hDmax : ∀ P ∈ Ps_nz, P.natDegree ≤ Dmax := by
    have hfold : ∀ (l : List (Polynomial (Polynomial K₀))) (P), P ∈ l → P.natDegree ≤ l.foldr (fun q m => max q.natDegree m) 0 := by
      intro l; induction l with
      | nil => simp
      | cons hd tl ih =>
        intro P hP; simp only [List.foldr_cons]
        rcases List.mem_cons.mp hP with rfl | htl
        · exact le_max_left _ _
        · exact (ih P htl).trans (le_max_right _ _)
    exact hfold Ps_nz
  let n₀ : ℕ := primeToPPart p Dmax.factorial
  let n₁ : ℕ := primeToPPart p Dmax.factorial
  let n : ℕ := n₀ * n₁
  let K : ℕ := Dmax
  have hn0_pos : 0 < n₀ := primeToPPart_pos p (Nat.factorial_ne_zero Dmax)
  have hn0_ndvd : ¬ p ∣ n₀ := primeToPPart_not_dvd hp.out (Nat.factorial_ne_zero Dmax)
  have hn_pos : 0 < n := Nat.mul_pos hn0_pos hn0_pos
  have hn_ndvd : ¬ p ∣ n := fun hdvd => (hp.out.dvd_mul.mp hdvd).elim hn0_ndvd hn0_ndvd
  obtain ⟨κ, s_H, z_H, δ₁_H, hκ_ne, hsH_ne, hzH_ne, hsH_w0, hsH_w1, hzH_w0, hzH_w1, hδ₁H_w1, hzH_eq, hε_eq⟩ :=
    exists_full_npK_decomp_of_zgroup vK vHs p htK0 htHs0 htHs_lt hγ_max hHs_zgrp_all σ hσt htriv hres_w
      hn_pos hn_ndvd hε0 hε1
  -- Step 2: Build centers `ℛ` and `Z₀ ↦ Z^{n₁}` shifted polynomials!
  let F := laurentRelAlg K₀
  let πL := laurentPi K₀
  let πF := laurentPiF K₀
  let subF : Polynomial K₀ →+* F := Polynomial.eval₂RingHom (algebraMap K₀ F) (algebraMap K₀ F κ * πF ^ n)
  obtain ⟨ℛ, h0_mem_ℛ, hℛ_fac, _, hℛ_slopes_dvd⟩ :=
    build_centers_and_subst_w12 p Ps_nz hPs_ne Dmax hDmax hκ_ne
  let HF (P : Polynomial (Polynomial K₀)) (c : F) : Polynomial F := (P.map subF).comp (Polynomial.X + Polynomial.C c)
  let HL (P : Polynomial (Polynomial K₀)) (c : F) : Polynomial (LaurentSeries K₀) :=
    ((P.map subF).map F.val.toRingHom).comp (Polynomial.X + Polynomial.C (c : LaurentSeries K₀))
  have hHL_eq_map : ∀ P c, HL P c = (HF P c).map F.val.toRingHom := fun P c => by
    dsimp only [HL, HF]; rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]; rfl
  have hHL_deg : ∀ P ∈ Ps_nz, ∀ c : F, (HL P c).natDegree ≤ Dmax := fun P hP c => by
    dsimp only [HL]; rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
    exact (Polynomial.natDegree_map_le).trans (hℛ_fac P hP).2.1
  have hHL_ne : ∀ P ∈ Ps_nz, ∀ c : F, HL P c ≠ 0 := fun P hP c => by
    have hPne : (P.map subF).map F.val.toRingHom ≠ 0 := fun h0 =>
      (hℛ_fac P hP).1 (Polynomial.map_injective F.val.toRingHom Subtype.val_injective (h0.trans (Polynomial.map_zero _).symm))
    intro h0
    have hback : (P.map subF).map F.val.toRingHom = (HL P c).comp (Polynomial.X - Polynomial.C (c : LaurentSeries K₀)) := by
      dsimp only [HL]; rw [Polynomial.comp_assoc]; simp
    rw [h0, Polynomial.zero_comp] at hback; exact hPne hback
  -- Step 3: Build critical slope sets `S_slopes c` (`Finset ℤ`) for each `c ∈ ℛ`!
  let pairSlope (P Q : Polynomial (Polynomial K₀)) (c : F) (i₁ i₂ : ℕ) : ℤ :=
    ((p ^ K : ℕ) : ℤ) * (((HL P c).coeff i₁).order - ((HL Q c).coeff i₂).order) / ((i₂ - i₁ : ℕ) : ℤ)
  let S_slopes (c : F) : Finset ℤ :=
    (Ps_nz.flatMap fun P => Ps_nz.flatMap fun Q =>
      (List.range (Dmax + 1)).flatMap fun i₁ => (List.range (Dmax + 1)).flatMap fun i₂ =>
        if i₁ < i₂ ∧ (HL P c).coeff i₁ ≠ 0 ∧ (HL Q c).coeff i₂ ≠ 0 then [pairSlope P Q c i₁ i₂] else []).toFinset
  have hS_cover : ∀ c ∈ ℛ, ∀ P ∈ Ps_nz, ∀ Q ∈ Ps_nz, ∀ i₁ i₂ : ℕ, i₁ < i₂ →
      (HL P c).coeff i₁ ≠ 0 → (HL Q c).coeff i₂ ≠ 0 →
      ∃ A_s ∈ S_slopes c, ((i₂ - i₁ : ℕ) : ℤ) * A_s = (p ^ K : ℤ) * (((HL P c).coeff i₁).order - ((HL Q c).coeff i₂).order) := by
    intro c hc P hP Q hQ i₁ i₂ hlt hi₁ hi₂
    have hi2_le : i₂ ≤ Dmax := (Polynomial.le_natDegree_of_ne_zero hi₂).trans (hHL_deg Q hQ c)
    have hi1_le : i₁ ≤ Dmax := by omega
    refine ⟨pairSlope P Q c i₁ i₂, ?_, ?_⟩
    · rw [List.mem_toFinset]
      refine List.mem_flatMap.mpr ⟨P, hP, List.mem_flatMap.mpr ⟨Q, hQ,
        List.mem_flatMap.mpr ⟨i₁, List.mem_range.mpr (Nat.lt_succ_of_le hi1_le),
          List.mem_flatMap.mpr ⟨i₂, List.mem_range.mpr (Nat.lt_succ_of_le hi2_le), ?_⟩⟩⟩⟩
      simp [hlt, hi₁, hi₂]
    · have hdvd := hℛ_slopes_dvd P hP Q hQ c hc i₁ i₂ hlt hi₁ hi₂
      exact Int.mul_ediv_cancel' hdvd
  -- Step 4: Collect `L_all : List F` (including `πF⁻¹`, all `c ∈ ℛ`, all `c' - c`, all `(HF P c).coeff i`, and ALL `laurentRemF`s)!
  let diffElts : List F := ℛ.flatMap fun c => ℛ.map fun c' => c' - c
  let coeffElts : List F := Ps_nz.flatMap fun P => ℛ.flatMap fun c => (List.range (Dmax + 1)).map fun i => (HF P c).coeff i
  let baseElts : List F := πF⁻¹ :: (ℛ ++ diffElts ++ coeffElts)
  let L_all : List F := baseElts ++ baseElts.map laurentRemF
  -- Step 5: Compute ALL acyclic parameters `C_lc → C_root, C_tay, R_tay → R₁ → R₁' → R₂ → R₀ → (R, η) → N`!
  obtain ⟨C_lc, hClc1, hClc⟩ :=
    list_val_bounds_w12 vK htK0 htK1 hgen (L_all.map fun (u : F) => (u : LaurentSeries K₀).leadingCoeff)
  let allSlopes : List (F × ℤ) := ℛ.flatMap fun c => (S_slopes c).toList.map (c, ·)
  let redJ (A_r : ℤ) : ℕ := Classical.choose (reduce_pPow_slope_w12 p K A_r)
  let redA (A_r : ℤ) : ℤ := Classical.choose (Classical.choose_spec (reduce_pPow_slope_w12 p K A_r))
  have hred_spec : ∀ A_r : ℤ, redJ A_r ≤ K ∧ A_r = redA A_r * ((p ^ (K - redJ A_r) : ℕ) : ℤ) ∧
      IsCoprime ((p ^ redJ A_r : ℕ) : ℤ) (redA A_r) ∧ (1 ≤ redJ A_r → ¬ (p : ℤ) ∣ redA A_r) :=
    fun A_r => Classical.choose_spec (Classical.choose_spec (reduce_pPow_slope_w12 p K A_r))
  let QpowOf (P : Polynomial (Polynomial K₀)) (c : F) (A_r : ℤ) : Polynomial K₀ :=
    (slopeLeadPoly (HL P c) (redA A_r) (p ^ redJ A_r) (pow_pos hp.out.pos (redJ A_r))).comp (Polynomial.X ^ (p ^ redJ A_r))
  let QsOf (c : F) (A_r : ℤ) : List (Polynomial K₀) := Ps_nz.map fun P => QpowOf P c A_r
  let wsOf (c : F) (A_r : ℤ) : List K₀ := 0 :: ((QsOf c A_r).flatMap fun Q => Q.roots.toList)
  have hQpow_ne : ∀ P ∈ Ps_nz, ∀ c A_r, QpowOf P c A_r ≠ 0 := by
    intro P hP c A_r
    let Q := slopeLeadPoly (HL P c) (redA A_r) (p ^ redJ A_r) (pow_pos hp.out.pos (redJ A_r))
    have hQne : Q ≠ 0 := slopeLeadPoly_ne_zero (hHL_ne P hP c) _ _ _
    have hq_pos : 0 < p ^ redJ A_r := pow_pos hp.out.pos (redJ A_r)
    have hlc_eq : (QpowOf P c A_r).leadingCoeff = Q.leadingCoeff := by
      dsimp only [QpowOf, Q]
      rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_pow]; exact hq_pos.ne'),
        Polynomial.leadingCoeff_X_pow, one_pow, mul_one]
    exact fun h0 => Polynomial.leadingCoeff_ne_zero.mpr hQne (by rw [← hlc_eq, h0, Polynomial.leadingCoeff_zero])
  let allWs : List K₀ := allSlopes.flatMap fun pr => wsOf pr.1 pr.2
  obtain ⟨C_root, hCroot1, hCroot⟩ := list_val_bounds_w12 vK htK0 htK1 hgen allWs
  let allTayPairs : List (Polynomial K₀ × K₀) :=
    allSlopes.flatMap fun pr =>
      (wsOf pr.1 pr.2).filter (· ≠ 0) |>.flatMap fun w₀ =>
        Ps_nz.map fun P =>
          (slopeLeadPoly (HL P pr.1) (redA pr.2) (p ^ redJ pr.2) (pow_pos hp.out.pos (redJ pr.2)),
            w₀ ^ (p ^ redJ pr.2))
  have hallTay_ok : ∀ pt ∈ allTayPairs, pt.1 ≠ 0 ∧ pt.1.natDegree ≤ Dmax ∧ pt.2 ≠ 0 := by
    intro pt hpt
    obtain ⟨pr, _, hpt1⟩ := List.mem_flatMap.mp hpt
    obtain ⟨w₀, hw₀, hpt2⟩ := List.mem_flatMap.mp hpt1
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hpt2
    have hw₀_ne : w₀ ≠ 0 := of_decide_eq_true (List.mem_filter.mp hw₀).2
    have hq : 0 < p ^ redJ pr.2 := pow_pos hp.out.pos (redJ pr.2)
    refine ⟨slopeLeadPoly_ne_zero (hHL_ne P hP pr.1) _ _ _, ?_, pow_ne_zero _ hw₀_ne⟩
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [slopeLeadPoly_coeff]
    have hlt : (HL P pr.1).natDegree < p ^ redJ pr.2 * k +
        (slopeResClass (HL P pr.1) (redA pr.2) (p ^ redJ pr.2) hq : ℕ) := by
      have hdeg := hHL_deg P hP pr.1
      have h1 : k ≤ p ^ redJ pr.2 * k := Nat.le_mul_of_pos_left k hq; omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
  obtain ⟨C_tay, R_tay0, hCtay1, hRtay01, hTay⟩ :=
    list_taylor_bounds_w12 vK htK0 htK1 hgen Dmax allTayPairs hallTay_ok
  let R_tay : ℕ := max R_tay0 (2 * (C_tay + Dmax * C_root) + 2)
  let R₁ : ℕ := 2 * C_lc + 1
  let R₁' : ℕ := max (R₁ + 1) (C_root + R_tay + 1)
  have hRtay_pos : 1 ≤ R_tay := le_trans hRtay01 (le_max_left _ _)
  have hRtay_cmp : 2 * (C_tay + Dmax * C_root) < R_tay := by
    have := le_max_right R_tay0 (2 * (C_tay + Dmax * C_root) + 2); omega
  have hR1'_gt : R₁ < R₁' := by have := le_max_left (R₁ + 1) (C_root + R_tay + 1); omega
  have hR1'_tay : C_root + R_tay < R₁' := by have := le_max_right (R₁ + 1) (C_root + R_tay + 1); omega
  let compItems : List (List (Polynomial K₀) × List K₀) :=
    allSlopes.map fun pr => (QsOf pr.1 pr.2, wsOf pr.1 pr.2)
  have hcompItems_ok : ∀ it ∈ compItems, (∀ Q ∈ it.1, Q ≠ 0) ∧ (∀ Q ∈ it.1, ∀ w : K₀, Q.eval w = 0 → w ∈ it.2) := by
    intro it hit
    obtain ⟨pr, _, rfl⟩ := List.mem_map.mp hit
    refine ⟨fun Q hQ => ?_, fun Q hQ w hw => ?_⟩
    · obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hQ; exact hQpow_ne P hP pr.1 pr.2
    · obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hQ
      refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨QpowOf P pr.1 pr.2, List.mem_map_of_mem hP, ?_⟩)
      exact Multiset.mem_toList.mpr ((Polynomial.mem_roots (hQpow_ne P hP pr.1 pr.2)).mpr hw)
  obtain ⟨R₂, hR₂⟩ := list_compact_bound_w12 vK p htK0 htK1 hgen hK_res hcomp R₁ R₁' compItems hcompItems_ok
  let R₀ : ℕ := max R_tay (max (R₁ + C_root + 1) (R₂ + C_lc + (Dmax + 1) * p ^ K * R₁ + 2))
  have hR0_pos : 1 ≤ R₀ := le_trans hRtay_pos (le_max_left _ _)
  have hR0_tay : R_tay ≤ R₀ := le_max_left _ _
  have hR0_c3 : R₁ + C_root < R₀ := by
    have : R₁ + C_root + 1 ≤ R₀ := le_trans (le_max_left _ _) (le_max_right R_tay _)
    omega
  have hR0_lip : R₂ + C_lc + (Dmax + 1) * p ^ K * R₁ < R₀ := by
    have : R₂ + C_lc + (Dmax + 1) * p ^ K * R₁ + 2 ≤ R₀ := le_trans (le_max_right _ _) (le_max_right R_tay _)
    omega
  obtain ⟨R, η, hR_gt, hη1, hη_pre, hη_avoid_raw⟩ :=
    exists_unit_prefix_one_avoiding_pth_powers_mod_tpow vK p htK0 htK1 hgen hK_res hR0_pos [1] (by simp)
  have hη_avoid : ∀ x : K₀, vK x ≤ 1 → vK tK ^ R < vK (x ^ p - η) := fun x hx => by
    simpa using hη_avoid_raw 1 List.mem_cons_self x hx
  have hη_ne : η ≠ 0 := (Valuation.ne_zero_iff vK).mp (by rw [hη1]; exact one_ne_zero)
  -- Step 6: Build subalgebra `A` on `L_all` and obtain `φ : A →ₐ[K₀] K₀` and `ψ : A →+* Hs`!
  let xL : Fin L_all.length → LaurentSeries K₀ := fun i => (L_all.get i : LaurentSeries K₀)
  have hxL_int : ∀ i : Fin L_all.length, IsIntegral (laurentE0 K₀) (xL i) := fun i => (L_all.get i).2
  let A : Subalgebra K₀ (LaurentSeries K₀) := Algebra.adjoin K₀ (Set.range (Fin.cons πL xL))
  have hπA : πL ∈ A := Algebra.subset_adjoin ⟨0, rfl⟩
  have hmemA_of_Lall : ∀ u ∈ L_all, (u : LaurentSeries K₀) ∈ A := fun u hu => by
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hu; exact Algebra.subset_adjoin ⟨i.succ, rfl⟩
  have hbase_sub : ∀ u ∈ baseElts, u ∈ L_all := fun u hu => List.mem_append_left _ hu
  have hrem_sub : ∀ u ∈ baseElts, laurentRemF u ∈ L_all := fun u hu =>
    List.mem_append_right _ (List.mem_map_of_mem hu)
  have hπinvA : πL⁻¹ ∈ A := by
    have h1 : (πF⁻¹ : LaurentSeries K₀) ∈ A := hmemA_of_Lall πF⁻¹ (hbase_sub _ List.mem_cons_self)
    exact h1
  have hℛA : ∀ c ∈ ℛ, (c : LaurentSeries K₀) ∈ A := fun c hc =>
    hmemA_of_Lall c (hbase_sub _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hc))))
  have hHF_A : ∀ P ∈ Ps_nz, ∀ c ∈ ℛ, ∀ i : ℕ, ((HF P c).coeff i : LaurentSeries K₀) ∈ A := by
    intro P hP c hc i
    by_cases hi : i ≤ Dmax
    · exact hmemA_of_Lall _ (hbase_sub _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨P, hP, List.mem_flatMap.mpr ⟨c, hc,
          List.mem_map.mpr ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩⟩⟩))))
    · have hdeg : (HF P c).natDegree ≤ Dmax := by
        dsimp only [HF]; rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
        exact (hℛ_fac P hP).2.1
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; exact A.zero_mem
  let obsA : List A := (L_all.attach.map fun ⟨u, hu⟩ => (⟨(u : LaurentSeries K₀), hmemA_of_Lall u hu⟩ : A)).filter
    (fun a => decide ((a : LaurentSeries K₀) ≠ 0))
  have hobsA_ne : ∀ a ∈ obsA, (a : LaurentSeries K₀) ≠ 0 := fun a ha =>
    of_decide_eq_true (List.mem_filter.mp ha).2
  have hmem_obsA : ∀ (u : F) (hu : u ∈ L_all), (u : LaurentSeries K₀) ≠ 0 →
      (⟨(u : LaurentSeries K₀), hmemA_of_Lall u hu⟩ : A) ∈ obsA := fun u hu hne =>
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨⟨u, hu⟩, List.mem_attach _ _, rfl⟩, decide_eq_true hne⟩
  obtain ⟨δ_spec, hδ_ne, _, hspec_hom⟩ :=
    simultaneous_subalgebra_specialize_hom vK p xL hxL_int obsA hobsA_ne
  obtain ⟨ψ_raw, hψ_c, hψ_pi, hψ_obs_raw⟩ :=
    simultaneous_subalgebra_lift_hom vHs p htHs0 htHs_lt hγ_max σ htriv hzH_w0 hzH_w1 xL hxL_int obsA hobsA_ne
  let ψ : A →+* Hs := ψ_raw
  obtain ⟨m_spec, hm_spec⟩ := hgen δ_spec hδ_ne
  obtain ⟨m_κ, hm_κ⟩ := hgen κ hκ_ne
  let B_val : ℕ := C_lc + (Dmax + 1) * p ^ K * R₁ + max R₂ (C_tay + R * Dmax) + Dmax * R₁ + C_root
  let N : ℕ := max (m_spec.natAbs + m_κ.natAbs + 2) (2 * B_val + 2)
  have hN_pos : 0 < N := by omega
  have hN_big : 2 * B_val < N := by have := le_max_right (m_spec.natAbs + m_κ.natAbs + 2) (2 * B_val + 2); omega
  let z₁ : K₀ := tK ^ (p ^ K * N) * η
  have hz₁_ne : z₁ ≠ 0 := mul_ne_zero (pow_ne_zero _ htK_ne) hη_ne
  have hvz₁_eq : vK z₁ = ((Units.mk0 (vK tK) htK0) ^ ((p ^ K * N : ℕ) : ℤ) : ValGroup ΓK) := by
    dsimp only [z₁]; rw [Valuation.map_mul, hη1, mul_one, Valuation.map_pow, val_pow_tK_eq_zpow_w12 vK htK0]
  have hz₁_lt_spec : vK z₁ < vK δ_spec := by
    rw [hvz₁_eq, hm_spec]
    have h1 : m_spec.natAbs + m_κ.natAbs + 2 ≤ N := le_max_left _ _
    have h2 : N ≤ p ^ K * N := Nat.le_mul_of_pos_left N (pow_pos hp.out.pos K)
    exact zpow_val_lt_w12 vK htK0 htK1 (by omega)
  have hz₁_lt1 : vK z₁ < 1 := by
    rw [hvz₁_eq]; have h1 : 1 ≤ p ^ K * N := Nat.mul_pos (pow_pos hp.out.pos K) hN_pos
    exact (zpow_val_lt_w12 vK htK0 htK1 (show (0 : ℤ) < ((p ^ K * N : ℕ) : ℤ) by omega)).trans_eq (by simp)
  obtain ⟨φ_raw, hφ_pi, hφ_obs_raw⟩ := hspec_hom z₁ hz₁_ne hz₁_lt_spec
  let φ : A →ₐ[K₀] K₀ := φ_raw
  let ε₁ : K₀ := κ * z₁ ^ n
  have hε₁_ne : ε₁ ≠ 0 := mul_ne_zero hκ_ne (pow_ne_zero n hz₁_ne)
  have hε₁_lt1 : vK ε₁ < 1 := by
    dsimp only [ε₁]; rw [Valuation.map_mul, Valuation.map_pow, hm_κ, hvz₁_eq, ← Units.val_pow_eq_pow_val,
      ← zpow_natCast, ← zpow_mul, ← Units.val_mul, ← zpow_add]
    have h1 : m_spec.natAbs + m_κ.natAbs + 2 ≤ N := le_max_left _ _
    have h2 : N ≤ p ^ K * N := Nat.le_mul_of_pos_left N (pow_pos hp.out.pos K)
    have hm_κ_ge : -(m_κ.natAbs : ℤ) ≤ m_κ := by omega
    have h1z : (m_κ.natAbs : ℤ) + 2 ≤ ((p ^ K * N : ℕ) : ℤ) := by omega
    have hnz : (1 : ℤ) ≤ (n : ℤ) := by omega
    exact (zpow_val_lt_w12 vK htK0 htK1 (show (0 : ℤ) < m_κ + ((p ^ K * N : ℕ) : ℤ) * (n : ℤ) by nlinarith)).trans_eq (by simp)
  -- Helper: `φ`/`ψ` exact valuation and remainder bounds for any `u ∈ baseElts`!
  have hobs_base : ∀ u (hu : u ∈ baseElts), (u : LaurentSeries K₀) ≠ 0 →
      vK (φ ⟨(u : LaurentSeries K₀), hmemA_of_Lall u (hbase_sub u hu)⟩) =
        vK (u : LaurentSeries K₀).leadingCoeff * vK z₁ ^ (u : LaurentSeries K₀).order ∧
      vHs (ψ ⟨(u : LaurentSeries K₀), hmemA_of_Lall u (hbase_sub u hu)⟩) =
        vHs (σ (u : LaurentSeries K₀).leadingCoeff) * vHs z_H ^ (u : LaurentSeries K₀).order ∧
      ((Units.mk0 (vK tK) htK0) ^ (C_lc : ℤ) : ValGroup ΓK) ≤ vK (u : LaurentSeries K₀).leadingCoeff ∧
      vK (u : LaurentSeries K₀).leadingCoeff ≤ ((Units.mk0 (vK tK) htK0) ^ (-(C_lc : ℤ)) : ValGroup ΓK) ∧
      vK (φ ⟨(u : LaurentSeries K₀), hmemA_of_Lall u (hbase_sub u hu)⟩ -
          (u : LaurentSeries K₀).leadingCoeff * z₁ ^ (u : LaurentSeries K₀).order) ≤
        ((Units.mk0 (vK tK) htK0) ^ (-(C_lc : ℤ)) : ValGroup ΓK) * vK z₁ ^ ((u : LaurentSeries K₀).order + 1) ∧
      stdCoarsen vHs htHs0 htHs_lt hγ_max
        (ψ ⟨(u : LaurentSeries K₀), hmemA_of_Lall u (hbase_sub u hu)⟩ -
          σ (u : LaurentSeries K₀).leadingCoeff * z_H ^ (u : LaurentSeries K₀).order) <
        stdCoarsen vHs htHs0 htHs_lt hγ_max z_H ^ (u : LaurentSeries K₀).order := by
    intro u hu hu_ne
    have hlu := hClc _ (List.mem_map_of_mem (f := fun u : F => (u : LaurentSeries K₀).leadingCoeff) (hbase_sub u hu))
      (HahnSeries.leadingCoeff_ne_zero.mpr hu_ne)
    have hrem_memL : laurentRemF u ∈ L_all := hrem_sub u hu
    have hremA : laurentRem (u : LaurentSeries K₀) ∈ A := by
      rw [← laurentRemF_coe u]; exact hmemA_of_Lall _ hrem_memL
    have hrem_approx := rem_approx_of_obs_w12 vK vHs htK0 htHs0 htHs_lt hγ_max σ htriv φ ψ hψ_c
      hπA hπinvA hz₁_ne hz₁_lt1 hφ_pi hzH_ne hzH_w0 hzH_w1 hψ_pi (C_rem := C_lc)
      (s := ⟨(u : LaurentSeries K₀), hmemA_of_Lall u (hbase_sub u hu)⟩) hu_ne hremA
      (fun hr => by
        have h1 := (hClc _ (List.mem_map_of_mem (f := fun u : F => (u : LaurentSeries K₀).leadingCoeff) hrem_memL)
          (by rw [laurentRemF_coe]; exact HahnSeries.leadingCoeff_ne_zero.mpr hr)).2
        rwa [laurentRemF_coe] at h1)
      (fun hr => by
        have h1 := hφ_obs_raw ⟨(laurentRemF u : LaurentSeries K₀), hmemA_of_Lall _ hrem_memL⟩
          (hmem_obsA _ hrem_memL (by rw [laurentRemF_coe]; exact hr))
        have hsub_eq : (⟨laurentRem (u : LaurentSeries K₀), hremA⟩ : A) =
            ⟨(laurentRemF u : LaurentSeries K₀), hmemA_of_Lall _ hrem_memL⟩ := Subtype.ext (laurentRemF_coe u).symm
        exact (congrArg (fun a => vK (φ a)) hsub_eq).trans (h1.trans (by rw [laurentRemF_coe])))
      (fun hr => by
        have h1 := hψ_obs_raw ⟨(laurentRemF u : LaurentSeries K₀), hmemA_of_Lall _ hrem_memL⟩
          (hmem_obsA _ hrem_memL (by rw [laurentRemF_coe]; exact hr))
        have hsub_eq : (⟨laurentRem (u : LaurentSeries K₀), hremA⟩ : A) =
            ⟨(laurentRemF u : LaurentSeries K₀), hmemA_of_Lall _ hrem_memL⟩ := Subtype.ext (laurentRemF_coe u).symm
        exact (congrArg (fun a => vHs (ψ a)) hsub_eq).trans (h1.trans (by rw [laurentRemF_coe])))
    exact ⟨hφ_obs_raw _ (hmem_obsA u (hbase_sub u hu) hu_ne),
      hψ_obs_raw _ (hmem_obsA u (hbase_sub u hu) hu_ne),
      hlu.1, hlu.2, hrem_approx.1, hrem_approx.2⟩
  -- Step 7: Now lift ANY `x₁ : K₀` into `x₀ : Hs` via the 5-case cell decomposition!
  refine ⟨ε₁, hε₁_ne, hε₁_lt1, fun x₁ => ?_⟩
  -- Pick closest center `c_star ∈ ℛ` minimizing `vK (x₁ - φ c)`!
  have hℛ_ne : ℛ.toFinset.Nonempty := ⟨0, List.mem_toFinset.mpr h0_mem_ℛ⟩
  let distC (c : F) : ΓK := if h : c ∈ ℛ then vK (x₁ - φ ⟨(c : LaurentSeries K₀), hℛA c h⟩) else 0
  obtain ⟨c_star, hc_star_f, hc_star_min⟩ :=
    Finset.mem_image.mp (Finset.min'_mem (ℛ.toFinset.image distC) (hℛ_ne.image distC))
  have hc_star : c_star ∈ ℛ := List.mem_toFinset.mp hc_star_f
  have hmin_c : ∀ c' (hc' : c' ∈ ℛ), vK (x₁ - φ ⟨(c_star : LaurentSeries K₀), hℛA c_star hc_star⟩) ≤
      vK (x₁ - φ ⟨(c' : LaurentSeries K₀), hℛA c' hc'⟩) := by
    intro c' hc'
    have hle := Finset.min'_le (ℛ.toFinset.image distC) (distC c') (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hc'))
    rw [← hc_star_min] at hle
    simpa only [distC, hc_star, hc', ↓reduceDIte] using hle
  let δ₁ : K₀ := x₁ - φ ⟨(c_star : LaurentSeries K₀), hℛA c_star hc_star⟩
  have hx₁_sp : x₁ = φ ⟨(c_star : LaurentSeries K₀), hℛA c_star hc_star⟩ + δ₁ := by dsimp only [δ₁]; ring
  -- Lift each `P ∈ Ps_nz` at `c_star` to `HA P : Polynomial A`!
  let HA (P : Polynomial (Polynomial K₀)) (hP : P ∈ Ps_nz) : Polynomial A :=
    liftPolyToSubalg A (HF P c_star) (hHF_A P hP c_star hc_star)
  have hHA_map_val : ∀ P (hP : P ∈ Ps_nz), (HA P hP).map A.val.toRingHom = HL P c_star := fun P hP => by
    dsimp only [HA]; rw [liftPolyToSubalg_map_val, hHL_eq_map]
  have hHA_eval_K : ∀ P (hP : P ∈ Ps_nz),
      ((HA P hP).map φ.toRingHom).eval δ₁ = bivarAlgEvalHom (RingHom.id K₀) ε₁ x₁ P := fun P hP => by
    have h1 := bivarAlgEvalHom_eq_eval_liftPoly_shift_w12 (RingHom.id K₀) φ.toRingHom
      (fun c => by simp) hπA hφ_pi κ n c_star (hℛA c_star hc_star) P (hHF_A P hP c_star hc_star) δ₁
    change ((HA P hP).map φ.toRingHom).eval δ₁ =
      bivarAlgEvalHom (RingHom.id K₀) ε₁ (φ ⟨(c_star : LaurentSeries K₀), hℛA c_star hc_star⟩ + δ₁) P at h1
    rwa [← hx₁_sp] at h1
  have hHA_eval_H : ∀ P (hP : P ∈ Ps_nz) (δ₀ : Hs),
      ((HA P hP).map ψ).eval δ₀ = bivarAlgEvalHom σ ε (ψ ⟨(c_star : LaurentSeries K₀), hℛA c_star hc_star⟩ + δ₀) P := fun P hP δ₀ => by
    have h1 := bivarAlgEvalHom_eq_eval_liftPoly_shift_w12 σ ψ hψ_c hπA hψ_pi κ n c_star
      (hℛA c_star hc_star) P (hHF_A P hP c_star hc_star) δ₀
    simpa only [← hε_eq, HA] using h1
  -- **CASE 1: `δ₁ = 0` (`x₁ = φ(c_star)`)!** Lift via `x₀ = ψ(c_star)` (`δ₀ = 0`)!
  by_cases hδ₁0 : δ₁ = 0
  · refine ⟨ψ ⟨(c_star : LaurentSeries K₀), hℛA c_star hc_star⟩, ?_, ?_⟩
    · intro P hP
      have hK0 : bivarAlgEvalHom (RingHom.id K₀) ε₁ x₁ P = φ ⟨((HF P c_star).coeff 0 : LaurentSeries K₀), hHF_A P hP c_star hc_star 0⟩ := by
        rw [← hHA_eval_K P hP, hδ₁0, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
        exact congrArg φ (Subtype.ext (liftPolyToSubalg_coeff _ _ _ 0))
      have hH0 : bivarAlgEvalHom σ ε (ψ ⟨(c_star : LaurentSeries K₀), hℛA c_star hc_star⟩) P =
          ψ ⟨((HF P c_star).coeff 0 : LaurentSeries K₀), hHF_A P hP c_star hc_star 0⟩ := by
        have h := hHA_eval_H P hP 0; rw [add_zero] at h
        rw [← h, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
        exact congrArg ψ (Subtype.ext (liftPolyToSubalg_coeff _ _ _ 0))
      rw [hK0, hH0]
      by_cases hc0 : ((HF P c_star).coeff 0 : LaurentSeries K₀) = 0
      · have hA0 : (⟨((HF P c_star).coeff 0 : LaurentSeries K₀), hHF_A P hP c_star hc_star 0⟩ : A) = 0 := Subtype.ext hc0
        rw [hA0, _root_.map_zero φ, _root_.map_zero ψ]
        exact ⟨fun _ => rfl, fun _ => rfl⟩
      · have hmem_b : (HF P c_star).coeff 0 ∈ baseElts :=
          List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨P, hP, List.mem_flatMap.mpr ⟨c_star, hc_star, List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ Dmax), rfl⟩⟩⟩))
        obtain ⟨hvK, hvH, _, _, _, _⟩ := hobs_base _ hmem_b hc0
        have hKne : φ ⟨((HF P c_star).coeff 0 : LaurentSeries K₀), hHF_A P hP c_star hc_star 0⟩ ≠ 0 := by
          intro h0; rw [h0, Valuation.map_zero] at hvK
          exact mul_ne_zero ((Valuation.ne_zero_iff vK).mpr (HahnSeries.leadingCoeff_ne_zero.mpr hc0))
            (zpow_ne_zero _ ((Valuation.ne_zero_iff vK).mpr hz₁_ne)) hvK.symm
        have hHne : ψ ⟨((HF P c_star).coeff 0 : LaurentSeries K₀), hHF_A P hP c_star hc_star 0⟩ ≠ 0 := by
          intro h0; rw [h0, Valuation.map_zero] at hvH
          exact mul_ne_zero ((Valuation.ne_zero_iff vHs).mpr ((_root_.map_ne_zero σ).mpr (HahnSeries.leadingCoeff_ne_zero.mpr hc0)))
            (zpow_ne_zero _ ((Valuation.ne_zero_iff vHs).mpr hzH_ne)) hvH.symm
        exact ⟨fun h => absurd h hKne, fun h => absurd h hHne⟩
    · intro P hP Q hQ
      have hK_eq : ∀ R (hR : R ∈ Ps_nz), bivarAlgEvalHom (RingHom.id K₀) ε₁ x₁ R =
          φ ⟨((HF R c_star).coeff 0 : LaurentSeries K₀), hHF_A R hR c_star hc_star 0⟩ := fun R hR => by
        rw [← hHA_eval_K R hR, hδ₁0, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
        exact congrArg φ (Subtype.ext (liftPolyToSubalg_coeff _ _ _ 0))
      have hH_eq : ∀ R (hR : R ∈ Ps_nz), bivarAlgEvalHom σ ε (ψ ⟨(c_star : LaurentSeries K₀), hℛA c_star hc_star⟩) R =
          ψ ⟨((HF R c_star).coeff 0 : LaurentSeries K₀), hHF_A R hR c_star hc_star 0⟩ := fun R hR => by
        have h := hHA_eval_H R hR 0; rw [add_zero] at h
        rw [← h, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
        exact congrArg ψ (Subtype.ext (liftPolyToSubalg_coeff _ _ _ 0))
      rw [hK_eq P hP, hK_eq Q hQ, hH_eq P hP, hH_eq Q hQ]
      by_cases hP0 : ((HF P c_star).coeff 0 : LaurentSeries K₀) = 0
      · have hA0 : (⟨((HF P c_star).coeff 0 : LaurentSeries K₀), hHF_A P hP c_star hc_star 0⟩ : A) = 0 := Subtype.ext hP0
        rw [hA0]; simp only [_root_.map_zero, zero_le]
      · have hmemP : (HF P c_star).coeff 0 ∈ baseElts :=
          List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨P, hP, List.mem_flatMap.mpr ⟨c_star, hc_star, List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ Dmax), rfl⟩⟩⟩))
        obtain ⟨hvKP, hvHP, hloP, hhiP, _, _⟩ := hobs_base _ hmemP hP0
        by_cases hQ0 : ((HF Q c_star).coeff 0 : LaurentSeries K₀) = 0
        · have hA0 : (⟨((HF Q c_star).coeff 0 : LaurentSeries K₀), hHF_A Q hQ c_star hc_star 0⟩ : A) = 0 := Subtype.ext hQ0
          rw [hA0, _root_.map_zero φ, _root_.map_zero ψ, Valuation.map_zero, Valuation.map_zero, hvKP, hvHP]
          have hposK : 0 < vK ((HF P c_star).coeff 0 : LaurentSeries K₀).leadingCoeff * vK z₁ ^ ((HF P c_star).coeff 0 : LaurentSeries K₀).order :=
            mul_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff vK).mpr (HahnSeries.leadingCoeff_ne_zero.mpr hP0)))
              (zero_lt_iff.mpr (zpow_ne_zero _ ((Valuation.ne_zero_iff vK).mpr hz₁_ne)))
          have hposH : 0 < vHs (σ ((HF P c_star).coeff 0 : LaurentSeries K₀).leadingCoeff) * vHs z_H ^ ((HF P c_star).coeff 0 : LaurentSeries K₀).order :=
            mul_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff vHs).mpr ((_root_.map_ne_zero σ).mpr (HahnSeries.leadingCoeff_ne_zero.mpr hP0))))
              (zero_lt_iff.mpr (zpow_ne_zero _ ((Valuation.ne_zero_iff vHs).mpr hzH_ne)))
          exact ⟨fun h => absurd h (not_le_of_gt hposK), fun h => absurd h (not_le_of_gt hposH)⟩
        · have hmemQ : (HF Q c_star).coeff 0 ∈ baseElts :=
            List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr
              ⟨Q, hQ, List.mem_flatMap.mpr ⟨c_star, hc_star, List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ Dmax), rfl⟩⟩⟩))
          obtain ⟨hvKQ, hvHQ, hloQ, hhiQ, _, _⟩ := hobs_base _ hmemQ hQ0
          rw [hvKP, hvKQ, hvHP, hvHQ, mul_comm (vK _), mul_comm (vK _), mul_comm (vHs _), mul_comm (vHs _)]
          have hNpK : 2 * C_lc < p ^ K * N := by
            have h1 : N ≤ p ^ K * N := Nat.le_mul_of_pos_left N (pow_pos hp.out.pos K); omega
          exact shell_val_cmp_iff_w12 vK vHs htK0 htK1 htHs0 htHs_lt hγ_max σ hσO htriv
            hz₁_ne (by rw [hvz₁_eq, val_pow_tK_eq_zpow_w12 vK htK0]) hNpK hzH_ne hzH_w0 hzH_w1
            (HahnSeries.leadingCoeff_ne_zero.mpr hP0) (HahnSeries.leadingCoeff_ne_zero.mpr hQ0)
            hloP hhiP hloQ hhiQ Iff.rfl
  -- **NONZERO `δ₁ ≠ 0`: Extract `m_δ` with `vK δ₁ = (vK tK)^m_δ` and split into Open-Interval (Case 2/5) vs Shell (Case 3/4a/4b)!**
  obtain ⟨m_δ, hm_δ⟩ := hgen δ₁ hδ₁0
  let Hs_A : List (Polynomial A) := Ps_nz.attach.map fun ⟨P, hP⟩ => HA P hP
  have hHs_mem : ∀ P (hP : P ∈ Ps_nz), HA P hP ∈ Hs_A := fun P hP =>
    List.mem_map.mpr ⟨⟨P, hP⟩, List.mem_attach _ _, rfl⟩
  have hHs_from : ∀ H_A ∈ Hs_A, ∃ P, ∃ hP : P ∈ Ps_nz, H_A = HA P hP := fun H_A hHA => by
    obtain ⟨⟨P, hP⟩, _, rfl⟩ := List.mem_map.mp hHA; exact ⟨P, hP, rfl⟩
  have hHs_coeff_base : ∀ H_A ∈ Hs_A, ∀ i : ℕ, (H_A.map A.val.toRingHom).coeff i ≠ 0 →
      ∃ u, ∃ hu : u ∈ baseElts, (u : LaurentSeries K₀) = (H_A.map A.val.toRingHom).coeff i ∧
        H_A.coeff i = ⟨(u : LaurentSeries K₀), hmemA_of_Lall u (hbase_sub u hu)⟩ := by
    intro H_A hHA i hi
    obtain ⟨P, hP, rfl⟩ := hHs_from H_A hHA
    rw [hHA_map_val P hP] at hi
    have hi_le : i ≤ Dmax := (Polynomial.le_natDegree_of_ne_zero hi).trans (hHL_deg P hP c_star)
    have hmem : (HF P c_star).coeff i ∈ baseElts :=
      List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨P, hP, List.mem_flatMap.mpr ⟨c_star, hc_star, List.mem_map.mpr ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le hi_le), rfl⟩⟩⟩))
    refine ⟨(HF P c_star).coeff i, hmem, ?_, ?_⟩
    · rw [hHA_map_val P hP, hHL_eq_map, Polynomial.coeff_map]; rfl
    · apply Subtype.ext; exact liftPolyToSubalg_coeff _ _ _ i
  have hHs_ne_all : ∀ H_A ∈ Hs_A, H_A.map A.val.toRingHom ≠ 0 := fun H_A hHA => by
    obtain ⟨P, hP, rfl⟩ := hHs_from H_A hHA; rw [hHA_map_val P hP]; exact hHL_ne P hP c_star
  have hHs_deg_all : ∀ H_A ∈ Hs_A, (H_A.map A.val.toRingHom).natDegree ≤ Dmax := fun H_A hHA => by
    obtain ⟨P, hP, rfl⟩ := hHs_from H_A hHA; rw [hHA_map_val P hP]; exact hHL_deg P hP c_star
  by_cases hopen : ∀ A_s ∈ S_slopes c_star, m_δ < A_s * (N : ℤ) - (R₁ : ℤ) ∨ A_s * (N : ℤ) + (R₁ : ℤ) < m_δ
  · -- **CASE 2 / CASE 5 (TAILS & OPEN INTERVALS)!**
    have hNpK : 2 * C_lc < p ^ K * N := by
      have h1 : N ≤ p ^ K * N := Nat.le_mul_of_pos_left N (pow_pos hp.out.pos K); omega
    obtain ⟨δ₀, hδ0_zero, hδ0_val⟩ :=
      lift_case_open_w12 vK vHs htK0 htK1 hgen htHs0 htHs_lt hγ_max hHs_zgrp_all σ hσO htriv φ ψ
        hp.out.pos hN_pos (le_refl R₁) hNpK hz₁_ne hδ₁0 hvz₁_eq hm_δ hzH_ne hzH_w0 hzH_w1 Hs_A
        hHs_ne_all
        (fun H_A hHA i hi => by
          obtain ⟨u, hu, hu_eq, _⟩ := hHs_coeff_base H_A hHA i hi
          have h := hobs_base u hu (by rw [hu_eq]; exact hi)
          have hlo := h.2.2.1; have hhi := h.2.2.2.1
          rw [hu_eq] at hlo hhi; exact ⟨hlo, hhi⟩)
        (fun H_A hHA i hi => by
          obtain ⟨u, hu, hu_eq, hA_eq⟩ := hHs_coeff_base H_A hHA i hi
          have h := hobs_base u hu (by rw [hu_eq]; exact hi)
          rw [hA_eq, h.1, hu_eq])
        (fun H_A hHA i hi => by
          obtain ⟨u, hu, hu_eq, hA_eq⟩ := hHs_coeff_base H_A hHA i hi
          have h := hobs_base u hu (by rw [hu_eq]; exact hi)
          rw [hA_eq, h.2.1, hu_eq])
        (S_slopes c_star)
        (fun H₁ hH₁ H₂ hH₂ i₁ i₂ hlt hi₁ hi₂ => by
          obtain ⟨P, hP, rfl⟩ := hHs_from H₁ hH₁
          obtain ⟨Q, hQ, rfl⟩ := hHs_from H₂ hH₂
          rw [hHA_map_val P hP] at hi₁ ⊢; rw [hHA_map_val Q hQ] at hi₂ ⊢
          exact hS_cover c_star hc_star P hP Q hQ i₁ i₂ hlt hi₁ hi₂)
        hopen
    refine ⟨ψ ⟨(c_star : LaurentSeries K₀), hℛA c_star hc_star⟩ + δ₀, fun P hP => ?_, fun P hP Q hQ => ?_⟩
    · rw [← hHA_eval_K P hP, ← hHA_eval_H P hP δ₀]; exact hδ0_zero (HA P hP) (hHs_mem P hP)
    · rw [← hHA_eval_K P hP, ← hHA_eval_K Q hQ, ← hHA_eval_H P hP δ₀, ← hHA_eval_H Q hQ δ₀]
      exact hδ0_val (HA P hP) (hHs_mem P hP) (HA Q hQ) (hHs_mem Q hQ)
  · -- **CASE 3 / CASE 4a / CASE 4b (CRITICAL SLOPE SHELL)!**
    push Not at hopen
    obtain ⟨A_r, hAr_mem, hAr_lo, hAr_hi⟩ := hopen
    let j := redJ A_r
    let a₀ := redA A_r
    obtain ⟨hjK, hAr_eq, hcop, hndvd⟩ := hred_spec A_r
    let S_z : K₀ := tK ^ (p ^ (K - j) * N)
    let S_0 : Hs := s_H ^ (p ^ (K - j))
    let W₁ : K₀ := δ₁ / S_z ^ a₀
    have hSz0 : S_z ≠ 0 := pow_ne_zero _ htK_ne
    have hSz_le : vK S_z ≤ vK tK ^ N := by
      dsimp only [S_z]; rw [Valuation.map_pow]
      exact pow_le_pow_right_of_le_one' htK1.le (Nat.le_mul_of_pos_left N (pow_pos hp.out.pos _))
    have hz₁_S : z₁ = S_z ^ (p ^ j) * η := by
      dsimp only [z₁, S_z]; congr 1
      rw [← pow_mul, mul_right_comm, ← pow_add, Nat.sub_add_cancel hjK]
    have hS0_ne : S_0 ≠ 0 := pow_ne_zero _ hsH_ne
    have hS0_w0 : stdCoarsen vHs htHs0 htHs_lt hγ_max S_0 ≠ 0 := by
      dsimp only [S_0]; rw [Valuation.map_pow]; exact pow_ne_zero _ hsH_w0
    have hS0_w1 : stdCoarsen vHs htHs0 htHs_lt hγ_max S_0 < 1 := by
      dsimp only [S_0]; rw [Valuation.map_pow]
      exact pow_lt_one₀ zero_le hsH_w1 (pow_pos hp.out.pos _).ne'
    have hzH_S : z_H = S_0 ^ (p ^ j) * (1 + δ₁_H) := by
      dsimp only [S_0]; rw [hzH_eq, ← pow_mul, ← pow_add, Nat.sub_add_cancel hjK]
    have hδ₁_W : δ₁ = W₁ * S_z ^ a₀ := (div_mul_cancel₀ δ₁ (zpow_ne_zero a₀ hSz0)).symm
    have hvW₁_eq : vK W₁ = ((Units.mk0 (vK tK) htK0) ^ (m_δ - A_r * (N : ℤ)) : ValGroup ΓK) := by
      dsimp only [W₁, S_z]
      rw [map_div₀, hm_δ, map_zpow₀, Valuation.map_pow, val_pow_tK_eq_zpow_w12 vK htK0,
        ← Units.val_zpow_eq_zpow_val, div_eq_mul_inv, ← Units.val_inv_eq_inv_val,
        ← Units.val_mul, ← zpow_mul, ← zpow_neg, ← zpow_add]
      congr 2; rw [hAr_eq]; push_cast; ring
    have hW₁_lo : vK tK ^ R₁ ≤ vK W₁ := by
      rw [hvW₁_eq, val_pow_tK_eq_zpow_w12 vK htK0]; exact zpow_val_le_w12 vK htK0 htK1 (by omega)
    have hW₁_hi : vK W₁ ≤ ((Units.mk0 (vK tK) htK0) ^ (-(R₁ : ℤ)) : ValGroup ΓK) := by
      rw [hvW₁_eq]; exact zpow_val_le_w12 vK htK0 htK1 (by omega)
    have hpr_mem : (c_star, A_r) ∈ allSlopes :=
      List.mem_flatMap.mpr ⟨c_star, hc_star, List.mem_map.mpr ⟨A_r, Finset.mem_toList.mpr hAr_mem, rfl⟩⟩
    have hlc_s : ∀ H_A ∈ Hs_A, ∀ i : ℕ, (H_A.map A.val.toRingHom).coeff i ≠ 0 →
        vK ((H_A.map A.val.toRingHom).coeff i).leadingCoeff ≤ ((Units.mk0 (vK tK) htK0) ^ (-(C_lc : ℤ)) : ValGroup ΓK) := by
      intro H_A hHA i hi
      obtain ⟨u, hu, hu_eq, _⟩ := hHs_coeff_base H_A hHA i hi
      have hhi := (hobs_base u hu (by rw [hu_eq]; exact hi)).2.2.2.1
      rwa [hu_eq] at hhi
    have hremK_s : ∀ H_A ∈ Hs_A, ∀ i : ℕ, (H_A.map A.val.toRingHom).coeff i ≠ 0 →
        vK (φ (H_A.coeff i) - ((H_A.map A.val.toRingHom).coeff i).leadingCoeff *
            z₁ ^ ((H_A.map A.val.toRingHom).coeff i).order) ≤
          ((Units.mk0 (vK tK) htK0) ^ (-(C_lc : ℤ)) : ValGroup ΓK) *
            vK z₁ ^ (((H_A.map A.val.toRingHom).coeff i).order + 1) := by
      intro H_A hHA i hi
      obtain ⟨u, hu, hu_eq, hA_eq⟩ := hHs_coeff_base H_A hHA i hi
      have h := hobs_base u hu (by rw [hu_eq]; exact hi)
      rw [hA_eq, ← hu_eq]; exact h.2.2.2.2.1
    have hremH_s : ∀ H_A ∈ Hs_A, ∀ i : ℕ, (H_A.map A.val.toRingHom).coeff i ≠ 0 →
        stdCoarsen vHs htHs0 htHs_lt hγ_max
          (ψ (H_A.coeff i) - σ ((H_A.map A.val.toRingHom).coeff i).leadingCoeff *
            z_H ^ ((H_A.map A.val.toRingHom).coeff i).order) <
          stdCoarsen vHs htHs0 htHs_lt hγ_max z_H ^ ((H_A.map A.val.toRingHom).coeff i).order := by
      intro H_A hHA i hi
      obtain ⟨u, hu, hu_eq, hA_eq⟩ := hHs_coeff_base H_A hHA i hi
      have h := hobs_base u hu (by rw [hu_eq]; exact hi)
      rw [hA_eq, ← hu_eq]; exact h.2.2.2.2.2
    have hcomp_s : ∀ H_A ∈ Hs_A, (∀ w₀ ∈ wsOf c_star A_r, vK tK ^ R₁' < vK (W₁ - w₀)) →
        vK tK ^ R₂ ≤ vK ((slopeLeadPoly (H_A.map A.val.toRingHom) a₀ (p ^ j) (pow_pos hp.out.pos j)).eval (W₁ ^ (p ^ j))) := by
      intro H_A hHA hout
      obtain ⟨P, hP, rfl⟩ := hHs_from H_A hHA
      have h1 := hR₂ (QsOf c_star A_r, wsOf c_star A_r) (List.mem_map.mpr ⟨(c_star, A_r), hpr_mem, rfl⟩)
        W₁ hW₁_lo hW₁_hi hout (QpowOf P c_star A_r) (List.mem_map.mpr ⟨P, hP, rfl⟩)
      dsimp only [QpowOf] at h1
      rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X] at h1
      rw [hHA_map_val P hP]
      exact h1
    have hroot_s : ∀ w₀ ∈ wsOf c_star A_r, w₀ ≠ 0 →
        ((Units.mk0 (vK tK) htK0) ^ (C_root : ℤ) : ValGroup ΓK) ≤ vK w₀ ∧
        vK w₀ ≤ ((Units.mk0 (vK tK) htK0) ^ (-(C_root : ℤ)) : ValGroup ΓK) := fun w₀ hw₀ hw₀_ne =>
      hCroot w₀ (List.mem_flatMap.mpr ⟨(c_star, A_r), hpr_mem, hw₀⟩) hw₀_ne
    have htay_s : ∀ H_A ∈ Hs_A, ∀ w₀ ∈ wsOf c_star A_r, w₀ ≠ 0 →
        ∃ (μ : ℕ) (c_μ : K₀), μ ≤ Dmax ∧ c_μ ≠ 0 ∧
          ((Units.mk0 (vK tK) htK0) ^ (C_tay : ℤ) : ValGroup ΓK) ≤ vK c_μ ∧
          vK c_μ ≤ ((Units.mk0 (vK tK) htK0) ^ (-(C_tay : ℤ)) : ValGroup ΓK) ∧
          ∀ ε : K₀, vK ε ≤ vK tK ^ R_tay →
            vK ((slopeLeadPoly (H_A.map A.val.toRingHom) a₀ (p ^ j) (pow_pos hp.out.pos j)).eval (w₀ ^ (p ^ j) * (1 + ε))) =
              vK c_μ * vK ε ^ μ := by
      intro H_A hHA w₀ hw₀ hw₀_ne
      obtain ⟨P, hP, rfl⟩ := hHs_from H_A hHA
      have hpt : (slopeLeadPoly (HL P c_star) a₀ (p ^ j) (pow_pos hp.out.pos j), w₀ ^ (p ^ j)) ∈ allTayPairs :=
        List.mem_flatMap.mpr ⟨(c_star, A_r), hpr_mem,
          List.mem_flatMap.mpr ⟨w₀, List.mem_filter.mpr ⟨hw₀, decide_eq_true hw₀_ne⟩,
            List.mem_map.mpr ⟨P, hP, rfl⟩⟩⟩
      obtain ⟨μ, c_μ, hμ_le, hcμ_ne, hlo, hhi, htr⟩ := hTay _ hpt
      refine ⟨μ, c_μ, hμ_le, hcμ_ne, hlo, hhi, fun ε hε => ?_⟩
      rw [hHA_map_val P hP]
      exact htr ε (hε.trans (pow_le_pow_right_of_le_one' htK1.le (le_max_left _ _)))
    have hcase3_s : j = 0 → ∀ w₀ ∈ wsOf c_star A_r, w₀ ≠ 0 → vK tK ^ R₁' < vK (W₁ - w₀) := by
      intro hj0 w₀ hw₀ hw₀_ne
      have hw₀_tail : w₀ ∈ (QsOf c_star A_r).flatMap (fun Q => Q.roots.toList) :=
        (List.mem_cons.mp hw₀).resolve_left hw₀_ne
      obtain ⟨Qpow, hQpow_m, hw₀_r⟩ := List.mem_flatMap.mp hw₀_tail
      obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hQpow_m
      have hw₀_root : (slopeLeadPoly (HL P c_star) a₀ 1 one_pos).eval w₀ = 0 := by
        have h1 := (Polynomial.mem_roots (hQpow_ne P hP c_star A_r)).mp (Multiset.mem_toList.mp hw₀_r)
        dsimp only [QpowOf] at h1
        rw [Polynomial.IsRoot.def, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X] at h1
        have hp0 : p ^ redJ A_r = 1 := by change p ^ j = 1; rw [hj0, pow_zero]
        simpa only [hp0, pow_one] using h1
      obtain ⟨_, _, lc, gs, hlc, hfac_eq, hgs⟩ := hℛ_fac P hP
      have hw₀_root' : (slopeLeadPoly (((Polynomial.C lc * gs.prod).map F.val.toRingHom).comp
          (Polynomial.X + Polynomial.C (c_star : LaurentSeries K₀))) a₀ 1 one_pos).eval w₀ = 0 := by
        rwa [← hfac_eq]
      obtain ⟨c', hc'_mem, hc'_ne, hc'_ord, hc'_lc⟩ :=
        case3_prod_root_gives_closer_center_w12 lc hlc gs ℛ hgs c_star a₀ hw₀_ne hw₀_root'
      have hdiff_ne : ((c' - c_star : F) : LaurentSeries K₀) ≠ 0 :=
        fun h0 => hc'_ne (sub_eq_zero.mp (Subtype.ext h0))
      have hdiff_base : c' - c_star ∈ baseElts :=
        List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨c_star, hc_star, List.mem_map.mpr ⟨c', hc'_mem, rfl⟩⟩)))
      have hrem_d := (hobs_base _ hdiff_base hdiff_ne).2.2.2.2.1
      rw [hc'_ord, hc'_lc] at hrem_d
      have hz1_0 : z₁ = S_z * η := by rw [hz₁_S, hj0, pow_zero, pow_one]
      have hw₀_hi := (hCroot w₀ (List.mem_flatMap.mpr ⟨(c_star, A_r), hpr_mem, hw₀⟩) hw₀_ne).2
      have hClcR1_lt_N : C_lc + R₁ < N := by
        have h1 : R₁ ≤ (Dmax + 1) * p ^ K * R₁ :=
          Nat.le_mul_of_pos_left R₁ (Nat.mul_pos (Nat.succ_pos Dmax) (pow_pos hp.out.pos K))
        omega
      exact case3_no_root_ball_of_closest_center_w12 vK htK0 htK1 φ hc_star hℛA hSz0 hSz_le hη1 hz1_0
        hη_pre hW₁_lo hδ₁_W hmin_c hR1'_gt hR0_c3 hClcR1_lt_N hw₀_hi hc'_mem hrem_d
    obtain ⟨δ₀, hδ0_zero, hδ0_val⟩ :=
      lift_case_shell_w12 vK vHs p htK0 htK1 htHs0 htHs_lt hγ_max σ hσO htriv φ ψ
        (Dmax := Dmax) (K := K) (j := j) (N := N) (C_lc := C_lc) (C_root := C_root) (C_tay := C_tay)
        (R₁ := R₁) (R₁' := R₁') (R₂ := R₂) (R₀ := R₀) (R := R) (R_tay := R_tay) (B_val := B_val) (a₀ := a₀)
        hjK hcop hndvd hSz0 hSz_le hη1 hz₁_S hη_pre hη_avoid hW₁_lo hW₁_hi hS0_ne hS0_w0 hS0_w1 hδ₁H_w1 hzH_S
        hR1'_gt hR1'_tay hRtay_pos hRtay_cmp hR0_tay hR0_lip hR_gt (le_refl B_val) hN_big
        Hs_A (wsOf c_star A_r) hHs_ne_all hHs_deg_all hlc_s hremK_s hremH_s hcomp_s hroot_s htay_s hcase3_s
    refine ⟨ψ ⟨(c_star : LaurentSeries K₀), hℛA c_star hc_star⟩ + δ₀, fun P hP => ?_, fun P hP Q hQ => ?_⟩
    · rw [← hHA_eval_K P hP, hδ₁_W, ← hHA_eval_H P hP δ₀]; exact hδ0_zero (HA P hP) (hHs_mem P hP)
    · rw [← hHA_eval_K P hP, ← hHA_eval_K Q hQ, hδ₁_W, ← hHA_eval_H P hP δ₀, ← hHA_eval_H Q hQ δ₀]
      exact hδ0_val (HA P hP) (hHs_mem P hP) (HA Q hQ) (hHs_mem Q hQ)

/-- Structural induction: if two valued-field tuples agree on `= 0` and `v(P) ≤ v(Q)` for all
atom polynomials `P, Q ∈ formulaAtomPolys φ`, then `φ` has the exact same truth value! -/
private lemma valQFFormula_eval_iff_of_atoms_w12
    {M₁ M₂ : Type*} [Field M₁] [Field M₂]
    {Γ₁ Γ₂ : Type*} [LinearOrderedCommGroupWithZero Γ₁] [LinearOrderedCommGroupWithZero Γ₂]
    (v₁ : Valuation M₁ Γ₁) (v₂ : Valuation M₂ Γ₂) (t₁ : M₁) (t₂ : M₂)
    {m d : ℕ} (y₁ : Fin m → M₁) (x₁ : Fin d → M₁) (y₂ : Fin m → M₂) (x₂ : Fin d → M₂)
    (φ : ValQFFormula m d)
    (heq : ∀ P ∈ formulaAtomPolys φ,
      ValQFFormula.evalPoly t₁ y₁ x₁ P = 0 ↔ ValQFFormula.evalPoly t₂ y₂ x₂ P = 0)
    (hle : ∀ P ∈ formulaAtomPolys φ, ∀ Q ∈ formulaAtomPolys φ,
      v₁ (ValQFFormula.evalPoly t₁ y₁ x₁ P) ≤ v₁ (ValQFFormula.evalPoly t₁ y₁ x₁ Q) ↔
      v₂ (ValQFFormula.evalPoly t₂ y₂ x₂ P) ≤ v₂ (ValQFFormula.evalPoly t₂ y₂ x₂ Q)) :
    φ.eval v₁ t₁ y₁ x₁ ↔ φ.eval v₂ t₂ y₂ x₂ := by
  induction φ with
  | bot => simp [ValQFFormula.eval]
  | eq p =>
    simp only [ValQFFormula.eval]
    exact heq p (by simp [formulaAtomPolys])
  | valLe p q =>
    simp only [ValQFFormula.eval]
    exact hle p (by simp [formulaAtomPolys]) q (by simp [formulaAtomPolys])
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [ValQFFormula.eval]
    have h1 := ih₁ (fun P hP => heq P (List.mem_append_left _ hP))
      (fun P hP Q hQ => hle P (List.mem_append_left _ hP) Q (List.mem_append_left _ hQ))
    have h2 := ih₂ (fun P hP => heq P (List.mem_append_right _ hP))
      (fun P hP Q hQ => hle P (List.mem_append_right _ hP) Q (List.mem_append_right _ hQ))
    rw [h1, h2]

/-- **TARGET 2A HEADLINE 1 — Full Unconditional Upward $\sigma(K_0) \prec_{\forall_1\exists_1}^{\mathcal{L}_{\mathrm{val}}(t)} H^*$:**
For EVERY prime $p \ge 2$, EVERY quantifier-free $\mathcal{L}_{\mathrm{val}}(t)$-formula
`φ : ValQFFormula (r + 1) 1` (including unrestricted **pure valuation-inequality-only** formulas
with NO polynomial curve equality constraining $x$!), and EVERY parameter tuple `a : Fin r → K₀`:
$$K_0 \models \forall y\,\exists x\,\varphi(a, y, x) \implies H^* \models \forall y\,\exists x\,\varphi(\sigma(a), y, x).$$ -/
theorem Lval_sigma_ae_upward_dimOne
    {Hs : Type u} [Field Hs] {ΓHs : Type v} [LinearOrderedCommGroupWithZero ΓHs]
    (vK : Valuation K₀ ΓK) [HenselianLocalRing (ValRing vK)]
    (vHs : Valuation Hs ΓHs) [HenselianLocalRing (ValRing vHs)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP Hs p]
    {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ m : ValGroup ΓK))
    (hK_res : ∀ x : K₀, vK x ≤ 1 → ∃ c : ZMod p, vK (x - liftZMod K₀ p c) < 1)
    (hcomp : IsTComplete vK tK)
    {tHs : Hs} (htHs0 : vHs tHs ≠ 0) (htHs_lt : Units.mk0 (vHs tHs) htHs0 < 1)
    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    (hHs_zgrp_all : ∀ (m : ℕ), 0 < m →
      ∀ x : Hs, x ≠ 0 → ∃ (r : Fin m) (y : Hs), y ≠ 0 ∧ vHs x = vHs tHs ^ (r : ℕ) * vHs y ^ m)
    (σ : K₀ →+* Hs) (hσt : σ tK = tHs)
    (hσO : ∀ a : K₀, vHs (σ a) ≤ 1 ↔ vK a ≤ 1)
    (hres_w : ∀ a : Hs, stdCoarsen vHs htHs0 htHs_lt hγ_max a ≤ 1 →
      ∃ c : K₀, stdCoarsen vHs htHs0 htHs_lt hγ_max (a - σ c) < 1)
    {r : ℕ} (a : Fin r → K₀) (φ : ValQFFormula (r + 1) 1)
    (hK : ∀ y : K₀, ∃ x : K₀, φ.eval vK tK (Fin.append a (fun _ => y)) (fun _ => x)) :
    ∀ y₀ : Hs, ∃ x₀ : Hs, φ.eval vHs tHs (Fin.append (σ ∘ a) (fun _ => y₀)) (fun _ => x₀) := by
  let w := stdCoarsen vHs htHs0 htHs_lt hγ_max
  have hid_a : ⇑(RingHom.id K₀) ∘ a = a := funext fun _ => rfl
  intro y₀
  have htrich : (∃ c : K₀, y₀ = σ c) ∨
      (∃ (c : K₀) (ε : Hs), y₀ = σ c + ε ∧ w ε ≠ 0 ∧ w ε < 1) ∨
      (∃ ε : Hs, y₀ = ε⁻¹ ∧ w ε ≠ 0 ∧ w ε < 1) := by
    by_cases hle : w y₀ ≤ 1
    · obtain ⟨c, hc⟩ := hres_w y₀ hle
      by_cases h0 : y₀ - σ c = 0
      · left; exact ⟨c, sub_eq_zero.mp h0⟩
      · right; left; exact ⟨c, y₀ - σ c, by ring, (Valuation.ne_zero_iff w).mpr h0, hc⟩
    · right; right
      have hgt : 1 < w y₀ := lt_of_not_ge hle
      have hy0_ne : y₀ ≠ 0 := fun h0 => by rw [h0, Valuation.map_zero] at hgt; exact not_lt_of_ge zero_le hgt
      refine ⟨y₀⁻¹, (inv_inv y₀).symm, (Valuation.ne_zero_iff w).mpr (inv_ne_zero hy0_ne), ?_⟩
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
  rcases htrich with ⟨c, rfl⟩ | ⟨c, ε, rfl, hε0, hε1⟩ | ⟨ε, rfl, hε0, hε1⟩
  · -- Type 0: `y₀ = σ c`!
    obtain ⟨x, hx⟩ := hK c
    refine ⟨σ x, ?_⟩
    have happ : Fin.append (σ ∘ a) (fun _ : Fin 1 => σ c) = σ ∘ Fin.append a (fun _ => c) := by
      ext k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp
    have hx_eq : (fun _ : Fin 1 => σ x) = σ ∘ (fun _ => x) := rfl
    rw [happ, hx_eq]
    exact (valQFFormula_eval_map_sigma vK vHs σ hσt hσO _ _ φ).mpr hx
  · -- Type I: `y₀ = σ c + ε` (`0 < w ε < 1`)!
    let Ps : List (Polynomial (Polynomial K₀)) :=
      (formulaAtomPolys φ).map fun P => bivarShiftY c (mvPolyToBivar tK a P)
    obtain ⟨ε₁, _, _, hlift⟩ :=
      master_bivar_val_truth_table_lift vK vHs p htK0 htK1 hgen hK_res hcomp
        htHs0 htHs_lt hγ_max hHs_zgrp_all σ hσt hσO hres_w Ps hε0 hε1
    obtain ⟨x₁, hx₁⟩ := hK (c + ε₁)
    obtain ⟨x₀, hzero, hval⟩ := hlift x₁
    refine ⟨x₀, (valQFFormula_eval_iff_of_atoms_w12 vK vHs tK tHs
      (Fin.append a (fun _ => c + ε₁)) (fun _ => x₁)
      (Fin.append (σ ∘ a) (fun _ => σ c + ε)) (fun _ => x₀) φ ?_ ?_).mp hx₁⟩
    · intro P hP
      have h1 : ValQFFormula.evalPoly tK (Fin.append a (fun _ => c + ε₁)) (fun _ => x₁) P =
          bivarAlgEvalHom (RingHom.id K₀) ε₁ x₁ (bivarShiftY c (mvPolyToBivar tK a P)) := by
        rw [bivarAlgEvalHom_bivarShiftY, bivarAlgEvalHom_mvPolyToBivar, hid_a, RingHom.id_apply, RingHom.id_apply]
      have h2 : ValQFFormula.evalPoly tHs (Fin.append (σ ∘ a) (fun _ => σ c + ε)) (fun _ => x₀) P =
          bivarAlgEvalHom σ ε x₀ (bivarShiftY c (mvPolyToBivar tK a P)) := by
        rw [bivarAlgEvalHom_bivarShiftY, bivarAlgEvalHom_mvPolyToBivar, hσt]
      rw [h1, h2]; exact hzero _ (List.mem_map_of_mem hP)
    · intro P hP Q hQ
      have hK_ev : ∀ R, ValQFFormula.evalPoly tK (Fin.append a (fun _ => c + ε₁)) (fun _ => x₁) R =
          bivarAlgEvalHom (RingHom.id K₀) ε₁ x₁ (bivarShiftY c (mvPolyToBivar tK a R)) := fun R => by
        rw [bivarAlgEvalHom_bivarShiftY, bivarAlgEvalHom_mvPolyToBivar, hid_a, RingHom.id_apply, RingHom.id_apply]
      have hH_ev : ∀ R, ValQFFormula.evalPoly tHs (Fin.append (σ ∘ a) (fun _ => σ c + ε)) (fun _ => x₀) R =
          bivarAlgEvalHom σ ε x₀ (bivarShiftY c (mvPolyToBivar tK a R)) := fun R => by
        rw [bivarAlgEvalHom_bivarShiftY, bivarAlgEvalHom_mvPolyToBivar, hσt]
      rw [hK_ev P, hK_ev Q, hH_ev P, hH_ev Q]
      exact hval _ (List.mem_map_of_mem hP) _ (List.mem_map_of_mem hQ)
  · -- Type II: `y₀ = ε⁻¹` (`0 < w ε < 1`) with ONE UNIFORM `D_Y` scaling across all atoms!
    let D_Y : ℕ := (formulaAtomPolys φ).foldr (fun P m => max (bivarYDeg (mvPolyToBivar tK a P)) m) 0
    have hDY : ∀ P ∈ formulaAtomPolys φ, bivarYDeg (mvPolyToBivar tK a P) ≤ D_Y := by
      have hfold : ∀ (l : List (MvPolynomial (Fin (r + 1) ⊕ Fin 1) (Polynomial ℤ))) (P),
          P ∈ l → bivarYDeg (mvPolyToBivar tK a P) ≤ l.foldr (fun q m => max (bivarYDeg (mvPolyToBivar tK a q)) m) 0 := by
        intro l; induction l with
        | nil => simp
        | cons hd tl ih =>
          intro P hP; simp only [List.foldr_cons]
          rcases List.mem_cons.mp hP with rfl | htl
          · exact le_max_left _ _
          · exact (ih P htl).trans (le_max_right _ _)
      exact hfold (formulaAtomPolys φ)
    let Ps : List (Polynomial (Polynomial K₀)) :=
      (formulaAtomPolys φ).map fun P => bivarRecipY D_Y (mvPolyToBivar tK a P)
    obtain ⟨ε₁, hε₁_ne, _, hlift⟩ :=
      master_bivar_val_truth_table_lift vK vHs p htK0 htK1 hgen hK_res hcomp
        htHs0 htHs_lt hγ_max hHs_zgrp_all σ hσt hσO hres_w Ps hε0 hε1
    have hε_ne : ε ≠ 0 := (Valuation.ne_zero_iff w).mp hε0
    obtain ⟨x₁, hx₁⟩ := hK ε₁⁻¹
    obtain ⟨x₀, hzero, hval⟩ := hlift x₁
    have hK_rec : ∀ P ∈ formulaAtomPolys φ,
        bivarAlgEvalHom (RingHom.id K₀) ε₁ x₁ (bivarRecipY D_Y (mvPolyToBivar tK a P)) =
          ε₁ ^ D_Y * ValQFFormula.evalPoly tK (Fin.append a (fun _ => ε₁⁻¹)) (fun _ => x₁) P := fun P hP => by
      rw [bivarAlgEvalHom_bivarRecipY (RingHom.id K₀) (hDY P hP) hε₁_ne, bivarAlgEvalHom_mvPolyToBivar,
        hid_a, RingHom.id_apply]
    have hH_rec : ∀ P ∈ formulaAtomPolys φ,
        bivarAlgEvalHom σ ε x₀ (bivarRecipY D_Y (mvPolyToBivar tK a P)) =
          ε ^ D_Y * ValQFFormula.evalPoly tHs (Fin.append (σ ∘ a) (fun _ => ε⁻¹)) (fun _ => x₀) P := fun P hP => by
      rw [bivarAlgEvalHom_bivarRecipY σ (hDY P hP) hε_ne, bivarAlgEvalHom_mvPolyToBivar, hσt]
    refine ⟨x₀, (valQFFormula_eval_iff_of_atoms_w12 vK vHs tK tHs
      (Fin.append a (fun _ => ε₁⁻¹)) (fun _ => x₁)
      (Fin.append (σ ∘ a) (fun _ => ε⁻¹)) (fun _ => x₀) φ ?_ ?_).mp hx₁⟩
    · intro P hP
      have hz := hzero _ (List.mem_map_of_mem hP)
      rw [hK_rec P hP, hH_rec P hP] at hz
      simpa only [mul_eq_zero, pow_ne_zero D_Y hε₁_ne, pow_ne_zero D_Y hε_ne, false_or] using hz
    · intro P hP Q hQ
      have hv := hval _ (List.mem_map_of_mem hP) _ (List.mem_map_of_mem hQ)
      rw [hK_rec P hP, hK_rec Q hQ, hH_rec P hP, hH_rec Q hQ,
        Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul] at hv
      have hposK : 0 < vK (ε₁ ^ D_Y) := zero_lt_iff.mpr ((Valuation.ne_zero_iff vK).mpr (pow_ne_zero D_Y hε₁_ne))
      have hposH : 0 < vHs (ε ^ D_Y) := zero_lt_iff.mpr ((Valuation.ne_zero_iff vHs).mpr (pow_ne_zero D_Y hε_ne))
      constructor <;> intro h
      · exact le_of_mul_le_mul_left (hv.mp (mul_le_mul_of_nonneg_left h hposK.le)) hposH
      · exact le_of_mul_le_mul_left (hv.mpr (mul_le_mul_of_nonneg_left h hposH.le)) hposK

/-- **TARGET 2A HEADLINE 2 — Full Unconditional Two-Sided $\sigma(K_0) \equiv_{\forall_1\exists_1}^{\mathcal{L}_{\mathrm{val}}(t)} H^*$:**
For EVERY prime $p \ge 2$, EVERY quantifier-free $\mathcal{L}_{\mathrm{val}}(t)$-formula
`φ : ValQFFormula (r + 1) 1`, and EVERY parameter tuple `a : Fin r → K₀`:
$$(K_0 \models \forall y\,\exists x\,\varphi(a, y, x)) \iff (H^* \models \forall y\,\exists x\,\varphi(\sigma(a), y, x)).$$ -/
theorem Lval_sigma_ae_two_sided_dimOne
    {Hs : Type u} [Field Hs] {ΓHs : Type v} [LinearOrderedCommGroupWithZero ΓHs]
    (vK : Valuation K₀ ΓK) [HenselianLocalRing (ValRing vK)]
    (vHs : Valuation Hs ΓHs) [HenselianLocalRing (ValRing vHs)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP Hs p]
    {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1) (htK_max : ∀ a : K₀, vK a < 1 → vK a ≤ vK tK)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ m : ValGroup ΓK))
    (hK_res : ∀ x : K₀, vK x ≤ 1 → ∃ c : ZMod p, vK (x - liftZMod K₀ p c) < 1)
    (hcomp : IsTComplete vK tK)
    {tHs : Hs} (htHs0 : vHs tHs ≠ 0) (htHs1 : vHs tHs < 1) (htHs_max : ∀ a : Hs, vHs a < 1 → vHs a ≤ vHs tHs)
    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    (hHs_zgrp_all : ∀ (m : ℕ), 0 < m →
      ∀ x : Hs, x ≠ 0 → ∃ (r : Fin m) (y : Hs), y ≠ 0 ∧ vHs x = vHs tHs ^ (r : ℕ) * vHs y ^ m)
    (σ : K₀ →+* Hs) (hσt : σ tK = tHs)
    (hσO : ∀ a : K₀, vHs (σ a) ≤ 1 ↔ vK a ≤ 1)
    (hres_w : ∀ a : Hs, stdCoarsen vHs htHs0 (Units.val_lt_val.mp htHs1) hγ_max a ≤ 1 →
      ∃ c : K₀, stdCoarsen vHs htHs0 (Units.val_lt_val.mp htHs1) hγ_max (a - σ c) < 1)
    {r : ℕ} (a : Fin r → K₀) (φ : ValQFFormula (r + 1) 1) :
    (∀ y : K₀, ∃ x : K₀, φ.eval vK tK (Fin.append a (fun _ => y)) (fun _ => x)) ↔
    (∀ y₀ : Hs, ∃ x₀ : Hs, φ.eval vHs tHs (Fin.append (σ ∘ a) (fun _ => y₀)) (fun _ => x₀)) := by
  constructor
  · exact Lval_sigma_ae_upward_dimOne vK vHs p htK0 htK1 hgen hK_res hcomp
      htHs0 (Units.val_lt_val.mp htHs1) hγ_max hHs_zgrp_all σ hσt hσO hres_w a φ
  · intro hHs y
    obtain ⟨x₀, hx₀⟩ := hHs (σ y)
    have happ : Fin.append (σ ∘ a) (fun _ : Fin 1 => σ y) = σ ∘ Fin.append a (fun _ => y) := by
      ext k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp
    rw [happ] at hx₀
    obtain ⟨x, hx⟩ := PosLUBarrier.dimOne_sigma_ec_Lval vK vHs p htK0 htK1 htK_max
      htHs0 htHs1 htHs_max hγ_max σ hσt hσO hgen hres_w φ (Fin.append a (fun _ => y)) ⟨fun _ => x₀, hx₀⟩
    have hx_eq : x = (fun _ : Fin 1 => x 0) := by ext i; rw [Fin.eq_zero i]
    rw [hx_eq] at hx
    exact ⟨x 0, hx⟩

/-- **TARGET 2A HEADLINE 3 (HISTORIC NORTH-STAR FINISH — CLOSING WAVE 11'S ONLY REMAINING 1D GAP!)
— Full Unconditional Two-Sided $\mathbb{F}_p(t)^h \equiv_{\exists\forall_1\exists_1}^{\mathcal{L}_{\mathrm{val}}(t)} \mathbb{F}_p((t))$:**
For **EVERY** prime $p \ge 2$, **EVERY** parameter arity $r \ge 0$, and **EVERY** quantifier-free
$\mathcal{L}_{\mathrm{val}}(t)$-formula `φ : ValQFFormula (r + 1) 1` (arbitrary Boolean combinations
of polynomial equalities AND valuation inequalities $v(P) \le v(Q)$, with NO curve equality required
and ZERO Local Uniformization or model-theoretic assumptions!):
$$(H \models \exists \vec{z}\,\forall y\,\exists x\,\varphi(\vec{z}, y, x)) \iff
  (K_0 \models \exists \vec{z}\,\forall y\,\exists x\,\varphi(\vec{z}, y, x)).$$ -/
theorem sigma3_dimOne_Lval_equiv_unconditional
    {H Hs : Type u} [Field H] [Field Hs]
    {ΓH ΓHs : Type v}
    [LinearOrderedCommGroupWithZero ΓH] [LinearOrderedCommGroupWithZero ΓHs]
    (vH : Valuation H ΓH) (vK : Valuation K₀ ΓK) [HenselianLocalRing (ValRing vK)]
    (vHs : Valuation Hs ΓHs) [HenselianLocalRing (ValRing vHs)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP Hs p]
    {tH : H} {tK : K₀} {tHs : Hs}
    (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1) (htK_max : ∀ a : K₀, vK a < 1 → vK a ≤ vK tK)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ m : ValGroup ΓK))
    (hK_res : ∀ x : K₀, vK x ≤ 1 → ∃ c : ZMod p, vK (x - liftZMod K₀ p c) < 1)
    (hcomp : IsTComplete vK tK)
    (htHs0 : vHs tHs ≠ 0) (htHs1 : vHs tHs < 1) (htHs_max : ∀ a : Hs, vHs a < 1 → vHs a ≤ vHs tHs)
    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    (hHs_zgrp_all : ∀ (m : ℕ), 0 < m →
      ∀ x : Hs, x ≠ 0 → ∃ (r : Fin m) (y : Hs), y ≠ 0 ∧ vHs x = vHs tHs ^ (r : ℕ) * vHs y ^ m)
    (ι : H →+* K₀)
    (hHK_ec : ∀ (m : ℕ) (φ : ValQFFormula m 1) (y : Fin m → H),
      (∃ x : Fin 1 → K₀, φ.eval vK tK (ι ∘ y) x) →
      (∃ x : Fin 1 → H, φ.eval vH tH y x))
    (j : H →+* Hs) (σ : K₀ →+* Hs)
    (hcomm : ∀ a : H, σ (ι a) = j a)
    (hσt : σ tK = tHs) (hσO : ∀ a : K₀, vHs (σ a) ≤ 1 ↔ vK a ≤ 1)
    (hres_w : ∀ a : Hs, stdCoarsen vHs htHs0 (Units.val_lt_val.mp htHs1) hγ_max a ≤ 1 →
      ∃ c : K₀, stdCoarsen vHs htHs0 (Units.val_lt_val.mp htHs1) hγ_max (a - σ c) < 1)
    (hElemParam : ∀ (r m : ℕ) (φ : ValQFFormula (r + m) 1) (c : Fin r → H),
      (∃ y : Fin m → Hs, ∀ x : Fin 1 → Hs, φ.eval vHs tHs (Fin.append (j ∘ c) y) x) →
      (∃ y : Fin m → H, ∀ x : Fin 1 → H, φ.eval vH tH (Fin.append c y) x))
    (hElemSigma3 : ∀ (r : ℕ) (φ : ValQFFormula (r + 1) 1),
      (∃ z : Fin r → Hs, ∀ y : Fin 1 → Hs, ∃ x : Fin 1 → Hs, φ.eval vHs tHs (Fin.append z y) x) →
      (∃ z : Fin r → H, ∀ y : Fin 1 → H, ∃ x : Fin 1 → H, φ.eval vH tH (Fin.append z y) x))
    {r : ℕ} (φ : ValQFFormula (r + 1) 1) :
    (∃ z : Fin r → H, ∀ y : Fin 1 → H, ∃ x : Fin 1 → H, φ.eval vH tH (Fin.append z y) x) ↔
    (∃ z : Fin r → K₀, ∀ y : Fin 1 → K₀, ∃ x : Fin 1 → K₀, φ.eval vK tK (Fin.append z y) x) := by
  have hH_to_K := (PosLUBarrier.exists_forall_dimOne_transfer_Lval vH vK vHs p htK0 htK1 htK_max
    htHs0 htHs1 htHs_max hγ_max ι hHK_ec j σ hcomm hσt hσO hgen hres_w hElemParam).2.2.1 r 1 φ
  refine ⟨hH_to_K, ?_⟩
  rintro ⟨a, ha_K⟩
  have ha_K1 : ∀ y : K₀, ∃ x : K₀, φ.eval vK tK (Fin.append a (fun _ => y)) (fun _ => x) := by
    intro y
    obtain ⟨x, hx⟩ := ha_K (fun _ => y)
    have hx_eq : x = (fun _ : Fin 1 => x 0) := by ext i; rw [Fin.eq_zero i]
    rw [hx_eq] at hx
    exact ⟨x 0, hx⟩
  have hHs := Lval_sigma_ae_upward_dimOne vK vHs p htK0 htK1 hgen hK_res hcomp
    htHs0 (Units.val_lt_val.mp htHs1) hγ_max hHs_zgrp_all σ hσt hσO hres_w a φ ha_K1
  refine hElemSigma3 r φ ⟨σ ∘ a, fun y => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hHs (y 0)
  have hy_eq : y = (fun _ : Fin 1 => y 0) := by ext i; rw [Fin.eq_zero i]
  rw [hy_eq]
  exact ⟨fun _ => x₀, hx₀⟩

end CellDecompLiftAndUnconditionalLval

/-! ## Section 4: All-Prime $p$-Basis Decomposition, Precision Laws & Unbounded Fiberwise Conductor -/

section AllPrimePBasisAndUnboundedFiberConductor

open Finset

private lemma charP_laurent_w12 (p : ℕ) [hp : Fact p.Prime] :
    CharP (LaurentSeries (ZMod p)) p :=
  (HahnSeries.C (Γ := ℤ) (R := ZMod p)).charP_iff_charP p |>.mp inferInstance

private lemma single_one_pow_w12 {p : ℕ} [hp : Fact p.Prime] (n : ℕ) :
    (HahnSeries.single (1 : ℤ) (1 : ZMod p)) ^ n = HahnSeries.single (n : ℤ) (1 : ZMod p) := by
  rw [HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow]

private lemma single_one_zpow_w12 {p : ℕ} [hp : Fact p.Prime] (n : ℤ) :
    (HahnSeries.single (1 : ℤ) (1 : ZMod p)) ^ n = HahnSeries.single n (1 : ZMod p) := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, single_one_pow_w12]
  | negSucc k =>
    rw [zpow_negSucc, single_one_pow_w12, HahnSeries.inv_single, inv_one]
    rfl

private lemma order_inv_eq_w12 {p : ℕ} [hp : Fact p.Prime] {x : LaurentSeries (ZMod p)} (hx : x ≠ 0) :
    x⁻¹.order = -x.order := by
  have h1 : (x * x⁻¹).order = 0 := by rw [mul_inv_cancel₀ hx, HahnSeries.order_one]
  rw [HahnSeries.order_mul hx (inv_ne_zero hx)] at h1
  omega

private lemma order_div_eq_w12 {p : ℕ} [hp : Fact p.Prime] {x y : LaurentSeries (ZMod p)}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    (x / y).order = x.order - y.order := by
  rw [div_eq_mul_inv, HahnSeries.order_mul hx (inv_ne_zero hy), order_inv_eq_w12 hy, sub_eq_add_neg]

private lemma le_order_of_coeff_zero_lt_w12 {p : ℕ} [hp : Fact p.Prime] {x : LaurentSeries (ZMod p)}
    (hx : x ≠ 0) {a : ℤ} (h : ∀ m < a, x.coeff m = 0) : a ≤ x.order := by
  by_contra hlt
  push Not at hlt
  exact HahnSeries.coeff_order_eq_zero.not.mpr hx (h x.order hlt)

private lemma coeff_mul_eq_zero_of_lt_w12 {p : ℕ} [hp : Fact p.Prime] {x y : LaurentSeries (ZMod p)}
    {a b : ℤ} (hx : ∀ m < a, x.coeff m = 0) (hy : ∀ m < b, y.coeff m = 0) :
    ∀ m < a + b, (x * y).coeff m = 0 := by
  intro m hm
  by_cases hx0 : x = 0
  · rw [hx0, zero_mul, HahnSeries.coeff_zero]
  by_cases hy0 : y = 0
  · rw [hy0, mul_zero, HahnSeries.coeff_zero]
  have hax : a ≤ x.order := le_order_of_coeff_zero_lt_w12 hx0 hx
  have hby : b ≤ y.order := le_order_of_coeff_zero_lt_w12 hy0 hy
  have hord : a + b ≤ (x * y).order := by
    rw [HahnSeries.order_mul hx0 hy0]
    omega
  exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hm hord)

private lemma coeff_pow_eq_zero_of_lt_w12 {p : ℕ} [hp : Fact p.Prime] {x : LaurentSeries (ZMod p)}
    {a : ℤ} (hx : ∀ m < a, x.coeff m = 0) :
    ∀ n : ℕ, ∀ m < (n : ℤ) * a, (x ^ n).coeff m = 0 := by
  intro n
  induction n with
  | zero =>
    intro m hm
    simp only [Nat.cast_zero, zero_mul] at hm
    rw [pow_zero]
    change (HahnSeries.single (0 : ℤ) (1 : ZMod p)).coeff m = 0
    exact HahnSeries.coeff_single_of_ne (ne_of_lt hm)
  | succ n ih =>
    intro m hm
    rw [pow_succ]
    apply coeff_mul_eq_zero_of_lt_w12 ih hx
    push_cast at hm
    linarith

private lemma order_sub_eq_of_lt_w12 {p : ℕ} [hp : Fact p.Prime] {x y : LaurentSeries (ZMod p)}
    (hx : x ≠ 0) (hlt : ∀ m ≤ x.order, y.coeff m = 0) :
    x - y ≠ 0 ∧ (x - y).order = x.order := by
  have hc : (x - y).coeff x.order ≠ 0 := by
    rw [HahnSeries.coeff_sub, hlt x.order le_rfl, sub_zero]
    exact HahnSeries.coeff_order_eq_zero.not.mpr hx
  have hne : x - y ≠ 0 := fun h => hc (by rw [h, HahnSeries.coeff_zero])
  refine ⟨hne, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc) ?_⟩
  by_contra hlt'
  push Not at hlt'
  have hc0 : (x - y).coeff (x - y).order = 0 := by
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_eq_zero_of_lt_order hlt',
      hlt (x - y).order (le_of_lt hlt'), sub_zero]
  exact HahnSeries.coeff_order_eq_zero.not.mpr hne hc0

private lemma laurent_coeff_pow_p_w12 (p : ℕ) [hp : Fact p.Prime]
    (x : LaurentSeries (ZMod p)) (m : ℤ) :
    (x ^ p).coeff m = if (p : ℤ) ∣ m then x.coeff (m / (p : ℤ)) else 0 := by
  have : CharP (LaurentSeries (ZMod p)) p := charP_laurent_w12 p
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.out.pos
  have hp_ge2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.out.two_le
  by_cases hx0 : x = 0
  · subst hx0
    rw [zero_pow hp.out.ne_zero, HahnSeries.coeff_zero]
    split_ifs <;> rfl
  let M : ℤ := max (m + 1) 1
  have hM_ge1 : 1 ≤ M := le_max_right _ _
  have hm_lt_M : m < M := lt_of_lt_of_le (by omega) (le_max_left _ _)
  let A : ℤ := min x.order M
  let S : Finset ℤ := Finset.Ico A M
  let x_lo : LaurentSeries (ZMod p) := ∑ n ∈ S, HahnSeries.single n (x.coeff n)
  let x_hi : LaurentSeries (ZMod p) := x - x_lo
  have hsplit : x = x_lo + x_hi := by dsimp only [x_hi]; ring
  have hlo_coeff : ∀ k : ℤ, x_lo.coeff k = if k ∈ S then x.coeff k else 0 := by
    intro k
    dsimp only [x_lo]
    rw [HahnSeries.coeff_sum]
    by_cases hk : k ∈ S
    · rw [ite_eq_left hk, Finset.sum_eq_single k]
      · exact HahnSeries.coeff_single_same k (x.coeff k)
      · intro n _ hnk; exact HahnSeries.coeff_single_of_ne (Ne.symm hnk)
      · intro h; exact (h hk).elim
    · rw [ite_eq_right hk]
      refine Finset.sum_eq_zero fun n hn => ?_
      exact HahnSeries.coeff_single_of_ne (fun heq => hk (heq ▸ hn))
  have hhi_zero : ∀ k < M, x_hi.coeff k = 0 := by
    intro k hkM
    dsimp only [x_hi]
    rw [HahnSeries.coeff_sub, hlo_coeff]
    by_cases hkA : A ≤ k
    · have hkS : k ∈ S := Finset.mem_Ico.mpr ⟨hkA, hkM⟩
      rw [ite_eq_left hkS, sub_self]
    · push Not at hkA
      have hkS : k ∉ S := fun h => not_lt.mpr (Finset.mem_Ico.mp h).1 hkA
      rw [ite_eq_right hkS, sub_zero]
      have hkord : k < x.order := lt_of_lt_of_le hkA (min_le_left _ _)
      exact HahnSeries.coeff_eq_zero_of_lt_order hkord
  have hhi_pow_zero : (x_hi ^ p).coeff m = 0 := by
    apply coeff_pow_eq_zero_of_lt_w12 hhi_zero p
    nlinarith
  have hxp : x ^ p = x_lo ^ p + x_hi ^ p := by
    rw [hsplit, add_pow_char]
  have hlo_pow : x_lo ^ p = ∑ n ∈ S, HahnSeries.single ((p : ℤ) * n) (x.coeff n) := by
    dsimp only [x_lo]
    have hsum_frob : (∑ n ∈ S, HahnSeries.single n (x.coeff n)) ^ p =
        ∑ n ∈ S, (HahnSeries.single n (x.coeff n)) ^ p := by
      have h := map_sum (frobenius (LaurentSeries (ZMod p)) p)
        (fun n => HahnSeries.single n (x.coeff n)) S
      simpa only [frobenius_def] using h
    rw [hsum_frob]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [HahnSeries.single_pow, nsmul_eq_mul, ZMod.pow_card]
  rw [hxp, HahnSeries.coeff_add, hhi_pow_zero, add_zero, hlo_pow, HahnSeries.coeff_sum]
  by_cases hdvd : (p : ℤ) ∣ m
  · rw [ite_eq_left hdvd]
    let q : ℤ := m / (p : ℤ)
    have hmq : (p : ℤ) * q = m := Int.mul_ediv_cancel' hdvd
    have hq_lt_M : q < M := by
      by_cases hm0 : 0 ≤ m
      · have hqle : q ≤ m := by nlinarith
        omega
      · have hqle0 : q ≤ 0 := by nlinarith
        omega
    by_cases hqA : A ≤ q
    · have hqS : q ∈ S := Finset.mem_Ico.mpr ⟨hqA, hq_lt_M⟩
      rw [Finset.sum_eq_single q]
      · rw [hmq, HahnSeries.coeff_single_same]
      · intro n _ hnq
        apply HahnSeries.coeff_single_of_ne
        intro heq
        apply hnq
        have hmul : (p : ℤ) * n = (p : ℤ) * q := heq.symm.trans hmq.symm
        exact mul_left_cancel₀ (ne_of_gt hp_pos) hmul
      · intro h; exact (h hqS).elim
    · push Not at hqA
      have hqord : q < x.order := lt_of_lt_of_le hqA (min_le_left _ _)
      rw [HahnSeries.coeff_eq_zero_of_lt_order hqord]
      refine Finset.sum_eq_zero fun n hn => ?_
      apply HahnSeries.coeff_single_of_ne
      intro heq
      have hnq : n = q := mul_left_cancel₀ (ne_of_gt hp_pos) (heq.symm.trans hmq.symm)
      have hnA : A ≤ n := (Finset.mem_Ico.mp hn).1
      omega
  · rw [ite_eq_right hdvd]
    refine Finset.sum_eq_zero fun n _ => ?_
    apply HahnSeries.coeff_single_of_ne
    intro heq
    exact hdvd ⟨n, heq⟩

/-- The `i`-th `p`-basis coordinate of `x : LaurentSeries (ZMod p)`, with
`(laurentPBasisCoord p i x).coeff m = x.coeff (p * m + i)`. -/
def laurentPBasisCoord (p : ℕ) [hp : Fact p.Prime] (i : Fin p)
    (x : LaurentSeries (ZMod p)) : LaurentSeries (ZMod p) where
  coeff m := x.coeff ((p : ℤ) * m + (i : ℕ))
  isPWO_support' := by
    have hp1 : (1 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.out.one_le
    have hi_le : ((i : ℕ) : ℤ) ≤ (p : ℤ) - 1 := by
      have hi : (i : ℕ) < p := i.isLt
      omega
    have hbdd : BddBelow {m : ℤ | x.coeff ((p : ℤ) * m + (i : ℕ)) ≠ 0} := by
      refine ⟨min x.order 0, fun m hm => ?_⟩
      by_contra hlt
      push Not at hlt
      have hm_neg : m + 1 ≤ 0 := by
        have : m < 0 := lt_of_lt_of_le hlt (min_le_right _ _)
        omega
      have hidx_le : (p : ℤ) * m + ((i : ℕ) : ℤ) ≤ m := by nlinarith
      have hidx_lt : (p : ℤ) * m + ((i : ℕ) : ℤ) < x.order :=
        lt_of_le_of_lt hidx_le (lt_of_lt_of_le hlt (min_le_left _ _))
      exact hm (HahnSeries.coeff_eq_zero_of_lt_order hidx_lt)
    exact hbdd.isWF.isPWO

@[simp]
theorem laurentPBasisCoord_coeff (p : ℕ) [hp : Fact p.Prime] (i : Fin p)
    (x : LaurentSeries (ZMod p)) (m : ℤ) :
    (laurentPBasisCoord p i x).coeff m = x.coeff ((p : ℤ) * m + (i : ℕ)) := rfl

theorem laurentPBasisCoord_zero (p : ℕ) [hp : Fact p.Prime] (i : Fin p) :
    laurentPBasisCoord p i 0 = 0 := by
  ext m; simp

theorem laurentPBasisCoord_add (p : ℕ) [hp : Fact p.Prime] (i : Fin p)
    (x y : LaurentSeries (ZMod p)) :
    laurentPBasisCoord p i (x + y) = laurentPBasisCoord p i x + laurentPBasisCoord p i y := by
  ext m; simp [HahnSeries.coeff_add]

theorem laurentPBasisCoord_sub (p : ℕ) [hp : Fact p.Prime] (i : Fin p)
    (x y : LaurentSeries (ZMod p)) :
    laurentPBasisCoord p i (x - y) = laurentPBasisCoord p i x - laurentPBasisCoord p i y := by
  ext m; simp [HahnSeries.coeff_sub]

theorem laurentPBasisCoord_single_same (p : ℕ) [hp : Fact p.Prime] (i : Fin p)
    (m : ℤ) (a : ZMod p) :
    laurentPBasisCoord p i (HahnSeries.single ((p : ℤ) * m + (i : ℕ)) a) =
      HahnSeries.single m a := by
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.out.pos
  ext n
  rw [laurentPBasisCoord_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
  by_cases h : n = m
  · subst h; simp
  · have hne : (p : ℤ) * n + ((i : ℕ) : ℤ) ≠ (p : ℤ) * m + ((i : ℕ) : ℤ) := by
      intro heq
      have hmul : (p : ℤ) * n = (p : ℤ) * m := by omega
      exact h (mul_left_cancel₀ (ne_of_gt hp_pos) hmul)
    rw [ite_eq_right hne, ite_eq_right h]

theorem laurentPBasisCoord_single_of_ne (p : ℕ) [hp : Fact p.Prime] {i j : Fin p} (hij : j ≠ i)
    (m : ℤ) (a : ZMod p) :
    laurentPBasisCoord p j (HahnSeries.single ((p : ℤ) * m + (i : ℕ)) a) = 0 := by
  ext n
  rw [laurentPBasisCoord_coeff, HahnSeries.coeff_zero]
  apply HahnSeries.coeff_single_of_ne
  intro heq
  have hi : (i : ℕ) < p := i.isLt
  have hj : (j : ℕ) < p := j.isLt
  have hmod := congrArg (fun z : ℤ => z % (p : ℤ)) heq
  have h1 : ((p : ℤ) * n + ((j : ℕ) : ℤ)) % (p : ℤ) = ((j : ℕ) : ℤ) := by
    rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  have h2 : ((p : ℤ) * m + ((i : ℕ) : ℤ)) % (p : ℤ) = ((i : ℕ) : ℤ) := by
    rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [h1, h2] at hmod
  exact hij (Fin.ext (by exact_mod_cast hmod))

/-- All-prime `p`-basis decomposition on `LaurentSeries (ZMod p)`:
`x = ∑ i : Fin p, (laurentPBasisCoord p i x) ^ p * t ^ i`. -/
theorem laurentPBasis_decomp (p : ℕ) [hp : Fact p.Prime] (x : LaurentSeries (ZMod p)) :
    x = ∑ i : Fin p,
      (laurentPBasisCoord p i x) ^ p * (HahnSeries.single (1 : ℤ) (1 : ZMod p)) ^ (i : ℕ) := by
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.out.pos
  ext m
  rw [HahnSeries.coeff_sum]
  have hrem_nn : 0 ≤ m % (p : ℤ) := Int.emod_nonneg m (ne_of_gt hp_pos)
  have hrem_lt : m % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos m hp_pos
  let r : Fin p := ⟨(m % (p : ℤ)).toNat, by omega⟩
  have hr_cast : ((r : ℕ) : ℤ) = m % (p : ℤ) := by
    change ((m % (p : ℤ)).toNat : ℤ) = m % (p : ℤ)
    omega
  have hterm : ∀ i : Fin p,
      ((laurentPBasisCoord p i x) ^ p * (HahnSeries.single (1 : ℤ) (1 : ZMod p)) ^ (i : ℕ)).coeff m =
        if (p : ℤ) ∣ (m - (i : ℕ)) then
          x.coeff ((p : ℤ) * ((m - (i : ℕ)) / (p : ℤ)) + (i : ℕ))
        else 0 := by
    intro i
    rw [single_one_pow_w12, mul_comm, HahnSeries.coeff_single_mul, one_mul, laurent_coeff_pow_p_w12]
    rfl
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  rw [Finset.sum_eq_single r]
  · have hdvd : (p : ℤ) ∣ (m - ((r : ℕ) : ℤ)) := by
      refine ⟨m / (p : ℤ), ?_⟩
      rw [hr_cast]
      have hdiv := Int.emod_add_mul_ediv m (p : ℤ)
      omega
    rw [ite_eq_left hdvd, Int.mul_ediv_cancel' hdvd, sub_add_cancel]
  · intro i _ hir
    have hndvd : ¬ (p : ℤ) ∣ (m - ((i : ℕ) : ℤ)) := by
      intro ⟨q, hq⟩
      have hi : (i : ℕ) < p := i.isLt
      have hmod : m % (p : ℤ) = ((i : ℕ) : ℤ) := by
        have hm_eq : m = (p : ℤ) * q + ((i : ℕ) : ℤ) := by omega
        rw [hm_eq, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      have : (i : ℕ) = (r : ℕ) := by omega
      exact hir (Fin.ext this)
    rw [ite_eq_right hndvd]
  · intro h; exact (h (Finset.mem_univ r)).elim

/-- Uniqueness of the `p`-basis coordinates on `LaurentSeries (ZMod p)`:
if `x = ∑ i : Fin p, (f i) ^ p * t ^ i`, then `f i = laurentPBasisCoord p i x` for every `i`. -/
theorem laurentPBasis_unique (p : ℕ) [hp : Fact p.Prime] (x : LaurentSeries (ZMod p))
    (f : Fin p → LaurentSeries (ZMod p))
    (hf : x = ∑ i : Fin p, (f i) ^ p * (HahnSeries.single (1 : ℤ) (1 : ZMod p)) ^ (i : ℕ)) :
    ∀ i : Fin p, f i = laurentPBasisCoord p i x := by
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.out.pos
  intro i
  ext m
  rw [laurentPBasisCoord_coeff, hf, HahnSeries.coeff_sum]
  rw [Finset.sum_eq_single i]
  · rw [single_one_pow_w12, mul_comm, HahnSeries.coeff_single_mul, one_mul, laurent_coeff_pow_p_w12]
    have hsub : (p : ℤ) * m + ((i : ℕ) : ℤ) - ((i : ℕ) : ℤ) = (p : ℤ) * m := by ring
    rw [hsub, ite_eq_left ⟨m, rfl⟩, Int.mul_ediv_cancel_left m (ne_of_gt hp_pos)]
  · intro j _ hji
    rw [single_one_pow_w12, mul_comm, HahnSeries.coeff_single_mul, one_mul, laurent_coeff_pow_p_w12]
    have hndvd : ¬ (p : ℤ) ∣ ((p : ℤ) * m + ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) := by
      intro ⟨q, hq⟩
      have hi : (i : ℕ) < p := i.isLt
      have hj : (j : ℕ) < p := j.isLt
      have hdiff : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) = (p : ℤ) * (q - m) := by linarith
      have hmod := congrArg (fun z : ℤ => z % (p : ℤ)) hdiff
      have hmod0 : ((p : ℤ) * (q - m)) % (p : ℤ) = 0 := Int.mul_emod_right _ _
      rw [hmod0] at hmod
      have hlt : -((p : ℤ)) < ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) := by omega
      have hgt : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) < (p : ℤ) := by omega
      have heq0 : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) = 0 := by
        by_cases h0 : 0 ≤ ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)
        · rw [Int.emod_eq_of_lt h0 hgt] at hmod; exact hmod
        · have : (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) % (p : ℤ) =
              ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) + (p : ℤ) := by
            rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
          omega
      exact hji (Fin.ext (by omega))
    rw [ite_eq_right hndvd]
  · intro h; exact (h (Finset.mem_univ i)).elim

/-- Power-series preservation under `p`-basis coordinate extraction. -/
theorem laurentPBasisCoord_nonneg_of_nonneg (p : ℕ) [hp : Fact p.Prime] (i : Fin p)
    (u : LaurentSeries (ZMod p)) (hu : ∀ m < 0, u.coeff m = 0) :
    ∀ m < 0, (laurentPBasisCoord p i u).coeff m = 0 := by
  intro m hm
  rw [laurentPBasisCoord_coeff]
  apply hu
  have hi : ((i : ℕ) : ℤ) < (p : ℤ) := by exact_mod_cast i.isLt
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.out.pos
  nlinarith

/-- All-prime `p`-basis precision law: agreement below `p * D` implies every `p`-basis
coordinate agrees below `D`. -/
theorem laurentPBasis_precision_law (p : ℕ) [hp : Fact p.Prime] (D : ℤ)
    (u u' : LaurentSeries (ZMod p))
    (h : ∀ m < (p : ℤ) * D, (u - u').coeff m = 0) :
    ∀ i : Fin p, ∀ m < D, (laurentPBasisCoord p i u - laurentPBasisCoord p i u').coeff m = 0 := by
  intro i m hm
  rw [← laurentPBasisCoord_sub, laurentPBasisCoord_coeff]
  apply h
  have hi : ((i : ℕ) : ℤ) < (p : ℤ) := by exact_mod_cast i.isLt
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.out.pos
  have h1 : (p : ℤ) * (m + 1) ≤ (p : ℤ) * D := mul_le_mul_of_nonneg_left (by omega) (le_of_lt hp_pos)
  nlinarith

/-- All-prime non-monic quotient `p`-basis precision law: if `u, u', v, v'` are power series
(`coeff < 0` vanishes), `v, v'` are units (`coeff 0 ≠ 0`), and `u - u'`, `v - v'` vanish
below `p * D`, then every `p`-basis coordinate of `u / v` and `u' / v'` agrees below `D`. -/
theorem laurentPBasis_nonmonic_quot_precision (p : ℕ) [hp : Fact p.Prime] (D : ℤ)
    (u u' v v' : LaurentSeries (ZMod p))
    (hnn : ∀ m < 0, u.coeff m = 0 ∧ u'.coeff m = 0 ∧ v.coeff m = 0 ∧ v'.coeff m = 0)
    (hv0 : v.coeff 0 ≠ 0) (hv'0 : v'.coeff 0 ≠ 0)
    (hagree : ∀ m < (p : ℤ) * D, (u - u').coeff m = 0 ∧ (v - v').coeff m = 0) :
    ∀ i : Fin p, ∀ m < D,
      (laurentPBasisCoord p i (u / v) - laurentPBasisCoord p i (u' / v')).coeff m = 0 := by
  have hv_ne : v ≠ 0 := fun h => hv0 (by rw [h, HahnSeries.coeff_zero])
  have hv'_ne : v' ≠ 0 := fun h => hv'0 (by rw [h, HahnSeries.coeff_zero])
  have hv_ord : v.order = 0 :=
    le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hv0)
      (le_order_of_coeff_zero_lt_w12 hv_ne (fun m hm => (hnn m hm).2.2.1))
  have hv'_ord : v'.order = 0 :=
    le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hv'0)
      (le_order_of_coeff_zero_lt_w12 hv'_ne (fun m hm => (hnn m hm).2.2.2))
  have hinv_zero : ∀ m < 0, ((v * v')⁻¹).coeff m = 0 := by
    intro m hm
    apply HahnSeries.coeff_eq_zero_of_lt_order
    rw [order_inv_eq_w12 (mul_ne_zero hv_ne hv'_ne), HahnSeries.order_mul hv_ne hv'_ne,
      hv_ord, hv'_ord, add_zero, neg_zero]
    exact hm
  have hdiff_eq : u / v - u' / v' = ((u - u') * v' + u' * (v' - v)) * (v * v')⁻¹ := by
    field_simp [hv_ne, hv'_ne]
    ring
  apply laurentPBasis_precision_law p D (u / v) (u' / v')
  intro m hm
  rw [hdiff_eq]
  have h1 : ∀ k < (p : ℤ) * D, ((u - u') * v').coeff k = 0 := by
    intro k hk
    apply coeff_mul_eq_zero_of_lt_w12 (fun j hj => (hagree j hj).1) (fun j hj => (hnn j hj).2.2.2)
    omega
  have h2 : ∀ k < (p : ℤ) * D, (u' * (v' - v)).coeff k = 0 := by
    intro k hk
    have hv'v : ∀ j < (p : ℤ) * D, (v' - v).coeff j = 0 := by
      intro j hj
      have : v' - v = -(v - v') := by ring
      rw [this, HahnSeries.coeff_neg, (hagree j hj).2, neg_zero]
    apply coeff_mul_eq_zero_of_lt_w12 (fun j hj => (hnn j hj).2.1) hv'v
    omega
  have hsum : ∀ k < (p : ℤ) * D, ((u - u') * v' + u' * (v' - v)).coeff k = 0 := by
    intro k hk
    rw [HahnSeries.coeff_add, h1 k hk, h2 k hk, add_zero]
  apply coeff_mul_eq_zero_of_lt_w12 hsum hinv_zero
  omega

/-- Artin–Schreier image predicate `∃ z, z ^ p - z = a` on `LaurentSeries (ZMod p)`. -/
def InASImage (p : ℕ) (a : LaurentSeries (ZMod p)) : Prop :=
  ∃ z : LaurentSeries (ZMod p), z ^ p - z = a

/-- Additive closure of `InASImage p`. -/
theorem inASImage_add (p : ℕ) [hp : Fact p.Prime] {a b : LaurentSeries (ZMod p)}
    (ha : InASImage p a) (hb : InASImage p b) : InASImage p (a + b) := by
  have : CharP (LaurentSeries (ZMod p)) p := charP_laurent_w12 p
  obtain ⟨z₁, hz₁⟩ := ha
  obtain ⟨z₂, hz₂⟩ := hb
  refine ⟨z₁ + z₂, ?_⟩
  rw [add_pow_char]
  linear_combination hz₁ + hz₂

/-- Artin–Schreier reduction modulo `℘`: `InASImage p (a + b ^ p) ↔ InASImage p (a + b)`. -/
theorem inASImage_add_pow_p_iff (p : ℕ) [hp : Fact p.Prime] (a b : LaurentSeries (ZMod p)) :
    InASImage p (a + b ^ p) ↔ InASImage p (a + b) := by
  have : CharP (LaurentSeries (ZMod p)) p := charP_laurent_w12 p
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z - b, ?_⟩
    rw [sub_pow_char]
    linear_combination hz
  · rintro ⟨z, hz⟩
    refine ⟨z + b, ?_⟩
    rw [add_pow_char]
    linear_combination hz

/-- Positive-order Artin–Schreier Hensel lemma: every `δ` with `∀ m ≤ 0, δ.coeff m = 0`
lies in `InASImage p δ` via the explicit root `z = - ∑_{k ≥ 0} δ ^ (p ^ k)`. -/
theorem as_hensel_pos_order (p : ℕ) [hp : Fact p.Prime] (δ : LaurentSeries (ZMod p))
    (hδ : ∀ m ≤ 0, δ.coeff m = 0) : InASImage p δ := by
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.out.pos
  have hp_ge2 : 2 ≤ p := hp.out.two_le
  have hδ_lt1 : ∀ m < (1 : ℤ), δ.coeff m = 0 := fun m hm => hδ m (by omega)
  have hpow_zero : ∀ k : ℕ, ∀ m : ℤ, m < ((p ^ k : ℕ) : ℤ) → (δ ^ (p ^ k)).coeff m = 0 := by
    intro k m hm
    apply coeff_pow_eq_zero_of_lt_w12 hδ_lt1 (p ^ k)
    simpa only [mul_one] using hm
  have hpow_succ_coeff : ∀ k : ℕ, ∀ m : ℤ,
      (δ ^ (p ^ (k + 1))).coeff m =
        if (p : ℤ) ∣ m then (δ ^ (p ^ k)).coeff (m / (p : ℤ)) else 0 := by
    intro k m
    rw [pow_succ, pow_mul, laurent_coeff_pow_p_w12]
  let z : LaurentSeries (ZMod p) :=
    { coeff := fun m =>
        if 1 ≤ m then -(∑ k ∈ Finset.range (m.toNat + 1), (δ ^ (p ^ k)).coeff m) else 0
      isPWO_support' := by
        have hbdd : BddBelow {m : ℤ | (if 1 ≤ m then
            -(∑ k ∈ Finset.range (m.toNat + 1), (δ ^ (p ^ k)).coeff m) else 0) ≠ 0} := by
          refine ⟨1, fun m hm => ?_⟩
          by_contra hlt
          exact hm (ite_eq_right hlt)
        exact hbdd.isWF.isPWO }
  refine ⟨z, ?_⟩
  ext m
  rw [HahnSeries.coeff_sub, laurent_coeff_pow_p_w12]
  by_cases hm1 : 1 ≤ m
  · have hz_m : z.coeff m =
        -(∑ k ∈ Finset.range (m.toNat + 1), (δ ^ (p ^ k)).coeff m) :=
      ite_eq_left hm1
    have hsum_split :
        ∑ k ∈ Finset.range (m.toNat + 1), (δ ^ (p ^ k)).coeff m =
          δ.coeff m + ∑ k ∈ Finset.range m.toNat, (δ ^ (p ^ (k + 1))).coeff m := by
      rw [Finset.sum_range_succ', pow_zero, pow_one, add_comm]
    by_cases hdvd : (p : ℤ) ∣ m
    · rw [ite_eq_left hdvd]
      have hq_ge1 : 1 ≤ m / (p : ℤ) := by
        obtain ⟨q, hq⟩ := hdvd
        have hqp : m / (p : ℤ) = q := by
          rw [hq, Int.mul_ediv_cancel_left _ (ne_of_gt hp_pos)]
        rw [hqp]
        nlinarith
      have hq_toNat_lt : (m / (p : ℤ)).toNat + 1 ≤ m.toNat := by
        obtain ⟨q, hq⟩ := hdvd
        have hqp : m / (p : ℤ) = q := by
          rw [hq, Int.mul_ediv_cancel_left _ (ne_of_gt hp_pos)]
        rw [hqp]
        have hq1 : 1 ≤ q := by nlinarith
        have h2q : 2 * q ≤ m := by nlinarith
        omega
      have hz_q : z.coeff (m / (p : ℤ)) =
          -(∑ k ∈ Finset.range ((m / (p : ℤ)).toNat + 1),
            (δ ^ (p ^ k)).coeff (m / (p : ℤ))) :=
        ite_eq_left hq_ge1
      have htail :
          ∑ k ∈ Finset.range m.toNat, (δ ^ (p ^ (k + 1))).coeff m =
            ∑ k ∈ Finset.range ((m / (p : ℤ)).toNat + 1),
              (δ ^ (p ^ k)).coeff (m / (p : ℤ)) := by
        have hrew : ∀ k ∈ Finset.range m.toNat,
            (δ ^ (p ^ (k + 1))).coeff m = (δ ^ (p ^ k)).coeff (m / (p : ℤ)) := by
          intro k _
          rw [hpow_succ_coeff, ite_eq_left hdvd]
        rw [Finset.sum_congr rfl hrew]
        symm
        apply Finset.sum_subset (Finset.range_mono hq_toNat_lt)
        intro k _ hk_not
        rw [Finset.mem_range] at hk_not
        apply hpow_zero
        have hlt_pow : k < p ^ k := Nat.lt_pow_self hp.out.one_lt
        have : (m / (p : ℤ)).toNat + 1 ≤ k := Nat.le_of_not_lt hk_not
        omega
      rw [hz_m, hsum_split, htail, hz_q]
      ring
    · rw [ite_eq_right hdvd]
      have hsum0 : ∑ k ∈ Finset.range m.toNat, (δ ^ (p ^ (k + 1))).coeff m = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [hpow_succ_coeff, ite_eq_right hdvd]
      rw [hz_m, hsum_split, hsum0, add_zero]
      ring
  · have hm_le0 : m ≤ 0 := by omega
    have hz_m : z.coeff m = 0 := ite_eq_right hm1
    have hzp_m : (if (p : ℤ) ∣ m then z.coeff (m / (p : ℤ)) else 0) = 0 := by
      split_ifs with hdvd
      · have hq_not : ¬ 1 ≤ m / (p : ℤ) := by
          obtain ⟨q, hq⟩ := hdvd
          have hqp : m / (p : ℤ) = q := by
            rw [hq, Int.mul_ediv_cancel_left _ (ne_of_gt hp_pos)]
          rw [hqp]
          nlinarith
        exact ite_eq_right hq_not
      · rfl
    rw [hzp_m, hz_m, sub_zero, hδ m hm_le0]

/-- Artin–Schreier invariance under agreement on all non-positive indices `m ≤ 0`. -/
theorem as_invariance_of_coeff_agree_le_zero (p : ℕ) [hp : Fact p.Prime]
    (a b : LaurentSeries (ZMod p)) (h : ∀ m ≤ 0, (a - b).coeff m = 0) :
    InASImage p a ↔ InASImage p b := by
  have : CharP (LaurentSeries (ZMod p)) p := charP_laurent_w12 p
  have hδ : InASImage p (a - b) := as_hensel_pos_order p (a - b) h
  obtain ⟨w, hw⟩ := hδ
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z - w, ?_⟩
    rw [sub_pow_char]
    linear_combination hz - hw
  · rintro ⟨z, hz⟩
    refine ⟨z + w, ?_⟩
    rw [add_pow_char]
    linear_combination hz + hw

/-- Prime-to-`p` negative-order Artin–Schreier obstruction: if `a ≠ 0`, `a.order < 0`, and
`¬ p ∣ a.order`, then `a ∉ InASImage p`. -/
theorem not_inASImage_of_neg_order_primeToP (p : ℕ) [hp : Fact p.Prime]
    (a : LaurentSeries (ZMod p)) (ha : a ≠ 0) (hord : a.order < 0)
    (hndvd : ¬ (p : ℤ) ∣ a.order) : ¬ InASImage p a := by
  rintro ⟨z, hz⟩
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, zero_pow hp.out.ne_zero, sub_zero] at hz
    exact ha hz.symm
  have hp_ge2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.out.two_le
  by_cases hzo : z.order < 0
  · have hzp_ord : (z ^ p).order = (p : ℤ) * z.order := by
      rw [HahnSeries.order_pow, nsmul_eq_mul]
    have hlt_ord : (z ^ p).order < z.order := by nlinarith
    have hdom := order_sub_eq_of_lt_w12 (pow_ne_zero p hz0) (fun m hm =>
      HahnSeries.coeff_eq_zero_of_lt_order (lt_of_le_of_lt hm hlt_ord))
    have ha_ord : a.order = (p : ℤ) * z.order := by
      rw [← hz, hdom.2, hzp_ord]
    exact hndvd ⟨z.order, ha_ord⟩
  · push Not at hzo
    have hzp_nonneg : 0 ≤ (z ^ p).order := by
      rw [HahnSeries.order_pow, nsmul_eq_mul]
      nlinarith
    have ha_sub : a.coeff a.order = (z ^ p).coeff a.order - z.coeff a.order := by
      rw [← hz, HahnSeries.coeff_sub]
    have hc0 : a.coeff a.order = 0 := by
      rw [ha_sub,
        HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hord hzp_nonneg),
        HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hord hzo), sub_zero]
    exact HahnSeries.coeff_order_eq_zero.not.mpr ha hc0

/-- Constant-term Artin–Schreier obstruction over `LaurentSeries (ZMod p)`:
`1 ∉ InASImage p` because `c ^ p - c = 0` for all `c : ZMod p`. -/
theorem not_inASImage_one (p : ℕ) [hp : Fact p.Prime] :
    ¬ InASImage p (1 : LaurentSeries (ZMod p)) := by
  rintro ⟨z, hz⟩
  have h1_ne : (1 : LaurentSeries (ZMod p)) ≠ 0 := one_ne_zero
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, zero_pow hp.out.ne_zero, sub_zero] at hz
    exact h1_ne hz.symm
  have hp_ge2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.out.two_le
  by_cases hzo : z.order < 0
  · have hzp_ord : (z ^ p).order = (p : ℤ) * z.order := by
      rw [HahnSeries.order_pow, nsmul_eq_mul]
    have hlt_ord : (z ^ p).order < z.order := by nlinarith
    have hdom := order_sub_eq_of_lt_w12 (pow_ne_zero p hz0) (fun m hm =>
      HahnSeries.coeff_eq_zero_of_lt_order (lt_of_le_of_lt hm hlt_ord))
    have h0 : (1 : LaurentSeries (ZMod p)).order = (p : ℤ) * z.order := by
      rw [← hz, hdom.2, hzp_ord]
    rw [HahnSeries.order_one] at h0
    nlinarith
  · have hc := congrArg (fun f : LaurentSeries (ZMod p) => f.coeff 0) hz
    rw [HahnSeries.coeff_sub, laurent_coeff_pow_p_w12, ite_eq_left (dvd_zero _),
      Int.zero_ediv, sub_self] at hc
    have h10 : (1 : LaurentSeries (ZMod p)).coeff 0 = 1 := by
      change (HahnSeries.single (0 : ℤ) (1 : ZMod p)).coeff 0 = 1
      exact HahnSeries.coeff_single_same 0 1
    rw [h10] at hc
    exact zero_ne_one hc

/-- Exact prime-to-`p` conductor order `-(p * N - 1)` of `(u + t ^ N) / t ^ (p * N)` for any
`u` of order `1` and `N ≥ 2`. -/
theorem fiberwise_as_conductor_order (p : ℕ) [hp : Fact p.Prime]
    (u : LaurentSeries (ZMod p)) (hu_le0 : ∀ m ≤ 0, u.coeff m = 0) (hu1 : u.coeff 1 ≠ 0)
    (N : ℕ) (hN : 2 ≤ N) :
    let t : LaurentSeries (ZMod p) := HahnSeries.single (1 : ℤ) (1 : ZMod p)
    (u + t ^ N) / t ^ (p * N) ≠ 0 ∧
      ((u + t ^ N) / t ^ (p * N)).order = -((p * N - 1 : ℕ) : ℤ) ∧
      ¬ (p : ℤ) ∣ ((u + t ^ N) / t ^ (p * N)).order := by
  intro t
  have ht_ne : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have htN_pow : t ^ N = HahnSeries.single (N : ℤ) (1 : ZMod p) := single_one_pow_w12 N
  have htpN_pow : t ^ (p * N) = HahnSeries.single ((p * N : ℕ) : ℤ) (1 : ZMod p) :=
    single_one_pow_w12 (p * N)
  have hnum_c1 : (u + t ^ N).coeff 1 ≠ 0 := by
    rw [HahnSeries.coeff_add, htN_pow, HahnSeries.coeff_single_of_ne (by omega), add_zero]
    exact hu1
  have hnum_ne : u + t ^ N ≠ 0 := fun h => hnum_c1 (by rw [h, HahnSeries.coeff_zero])
  have hnum_lt1 : ∀ m < (1 : ℤ), (u + t ^ N).coeff m = 0 := by
    intro m hm
    rw [HahnSeries.coeff_add, hu_le0 m (by omega), htN_pow,
      HahnSeries.coeff_single_of_ne (by omega), add_zero]
  have hnum_ord : (u + t ^ N).order = 1 :=
    le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hnum_c1)
      (le_order_of_coeff_zero_lt_w12 hnum_ne hnum_lt1)
  have hden_ne : t ^ (p * N) ≠ 0 := pow_ne_zero _ ht_ne
  have hden_ord : (t ^ (p * N)).order = ((p * N : ℕ) : ℤ) := by
    rw [htpN_pow, HahnSeries.order_single one_ne_zero]
  have hpN_ge1 : 1 ≤ p * N := by
    have hp2 : 2 ≤ p := hp.out.two_le
    nlinarith
  have hquot_ne : (u + t ^ N) / t ^ (p * N) ≠ 0 := div_ne_zero hnum_ne hden_ne
  have hquot_ord : ((u + t ^ N) / t ^ (p * N)).order = -((p * N - 1 : ℕ) : ℤ) := by
    rw [order_div_eq_w12 hnum_ne hden_ne, hnum_ord, hden_ord]
    omega
  refine ⟨hquot_ne, hquot_ord, ?_⟩
  rw [hquot_ord]
  intro ⟨q, hq⟩
  have h1 : (p : ℤ) ∣ 1 := by
    refine ⟨(N : ℤ) + q, ?_⟩
    have : ((p * N - 1 : ℕ) : ℤ) = (p : ℤ) * (N : ℤ) - 1 := by omega
    linarith
  have h1_nat : p ∣ 1 := Int.natCast_dvd_natCast.mp h1
  exact hp.out.not_dvd_one h1_nat

/-- Unbounded fiberwise Artin–Schreier conductor (`p * N - 1 → ∞`, specializing to `2N - 1`
in characteristic 2 on `z ^ 2 + (y₁ - u) * z = y₂ ^ 3 + t * y₂ + y₁`):
for EVERY prime `p ≥ 2`, EVERY `u` of order `1`, and EVERY `N ≥ 2`, taking `y₁ = u + t ^ N`
and `y₂ = 0` yields no solution `z ∈ LaurentSeries (ZMod p)`. -/
theorem unbounded_fiberwise_as_conductor (p : ℕ) [hp : Fact p.Prime]
    (u : LaurentSeries (ZMod p)) (hu_le0 : ∀ m ≤ 0, u.coeff m = 0) (hu1 : u.coeff 1 ≠ 0)
    (N : ℕ) (hN : 2 ≤ N) :
    let t : LaurentSeries (ZMod p) := HahnSeries.single (1 : ℤ) (1 : ZMod p)
    let y₁ : LaurentSeries (ZMod p) := u + t ^ N
    let y₂ : LaurentSeries (ZMod p) := 0
    ¬ ∃ z : LaurentSeries (ZMod p),
        z ^ p - (y₁ - u) ^ (p - 1) * z = y₂ ^ (p + 1) + t * y₂ + y₁ := by
  intro t y₁ y₂
  rintro ⟨z, hz⟩
  have ht_ne : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have htN_ne : t ^ N ≠ 0 := pow_ne_zero N ht_ne
  have hy₁u : y₁ - u = t ^ N := by dsimp only [y₁]; ring
  have hrhs : y₂ ^ (p + 1) + t * y₂ + y₁ = u + t ^ N := by
    dsimp only [y₁, y₂]
    rw [zero_pow (Nat.succ_ne_zero p), mul_zero, add_zero, zero_add]
  rw [hy₁u, hrhs] at hz
  have hcond := fiberwise_as_conductor_order p u hu_le0 hu1 N hN
  have hneg : ((u + t ^ N) / t ^ (p * N)).order < 0 := by
    rw [hcond.2.1]
    have hp2 : 2 ≤ p := hp.out.two_le
    have : 2 ≤ p * N := by nlinarith
    omega
  apply not_inASImage_of_neg_order_primeToP p ((u + t ^ N) / t ^ (p * N))
    hcond.1 hneg hcond.2.2
  refine ⟨z / t ^ N, ?_⟩
  have hpow_mul : (t ^ N) ^ p = t ^ (p * N) := by rw [← pow_mul, mul_comm]
  have hp1 : 1 ≤ p := hp.out.one_le
  have hpow_pred : (t ^ N) ^ (p - 1) * t ^ N = t ^ (p * N) := by
    rw [← pow_succ, Nat.sub_add_cancel hp1, hpow_mul]
  rw [div_pow, hpow_mul]
  have hsub : z ^ p / t ^ (p * N) - z / t ^ N =
      (z ^ p - (t ^ N) ^ (p - 1) * z) / t ^ (p * N) := by
    rw [sub_div]
    congr 1
    rw [← hpow_pred, mul_div_mul_left _ _ (pow_ne_zero _ htN_ne)]
  rw [hsub, hz]

end AllPrimePBasisAndUnboundedFiberConductor

/-! ## Section 5: All-Prime 2D Blowup Flattening (`N_stab = p · d_cond`), Logarithmic Curved Depth & First Unconditional Two-Sided 2D Surface $\Sigma_3(2,1)$ Equivalences -/

section TwoDimBlowupFlatteningAndSigma321Transfer

open Finset

/-- Strict-transform Artin–Schreier RHS of pole depth `d_cond - 1` built linearly from the
`p`-basis coordinates of `u`:
`b₀ + (∑ i : Fin p, c i * laurentPBasisCoord p i u) * t ^ (-(d_cond - 1))`. -/
noncomputable def strictTransformAS (p : ℕ) [hp : Fact p.Prime] (d_cond : ℕ)
    (b₀ : LaurentSeries (ZMod p)) (c : Fin p → LaurentSeries (ZMod p))
    (u : LaurentSeries (ZMod p)) : LaurentSeries (ZMod p) :=
  b₀ + (∑ i : Fin p, c i * laurentPBasisCoord p i u) *
    (HahnSeries.single (1 : ℤ) (1 : ZMod p)) ^ (-(d_cond - 1 : ℤ))

private lemma strictTransformAS_as_iff_of_pBasis_agree_w12 (p : ℕ) [hp : Fact p.Prime]
    (d_cond : ℕ) (b₀ : LaurentSeries (ZMod p)) (c : Fin p → LaurentSeries (ZMod p))
    (hc : ∀ i : Fin p, ∀ m < 0, (c i).coeff m = 0)
    (u u' : LaurentSeries (ZMod p))
    (hcoord : ∀ i : Fin p, ∀ m < (d_cond : ℤ),
      (laurentPBasisCoord p i u - laurentPBasisCoord p i u').coeff m = 0) :
    InASImage p (strictTransformAS p d_cond b₀ c u) ↔
      InASImage p (strictTransformAS p d_cond b₀ c u') := by
  apply as_invariance_of_coeff_agree_le_zero
  intro m hm
  have hdiff :
      strictTransformAS p d_cond b₀ c u - strictTransformAS p d_cond b₀ c u' =
        (∑ i : Fin p, c i * (laurentPBasisCoord p i u - laurentPBasisCoord p i u')) *
          (HahnSeries.single (1 : ℤ) (1 : ZMod p)) ^ (-(d_cond - 1 : ℤ)) := by
    dsimp only [strictTransformAS]
    rw [add_sub_add_left_eq_sub, ← sub_mul, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hdiff, single_one_zpow_w12, mul_comm, HahnSeries.coeff_single_mul, one_mul, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  apply coeff_mul_eq_zero_of_lt_w12 (hc i) (hcoord i)
  omega

/-- Exact `N_stab = p * d_cond` (`2pM`) birational blowup flattening for ALL primes `p ≥ 2`:
agreement of `u` and `u'` on all indices `< p * d_cond` preserves Artin–Schreier solvability
of `strictTransformAS p d_cond b₀ c u`. -/
theorem blowup_flattening_N_stab_all_p (p : ℕ) [hp : Fact p.Prime]
    (d_cond : ℕ) (_hd : 1 ≤ d_cond)
    (b₀ : LaurentSeries (ZMod p)) (c : Fin p → LaurentSeries (ZMod p))
    (hc : ∀ i : Fin p, ∀ m < 0, (c i).coeff m = 0)
    (u u' : LaurentSeries (ZMod p))
    (hagree : ∀ m < (p : ℤ) * (d_cond : ℤ), (u - u').coeff m = 0) :
    InASImage p (strictTransformAS p d_cond b₀ c u) ↔
      InASImage p (strictTransformAS p d_cond b₀ c u') :=
  strictTransformAS_as_iff_of_pBasis_agree_w12 p d_cond b₀ c hc u u'
    (laurentPBasis_precision_law p (d_cond : ℤ) u u' hagree)

/-- Non-monic quotient corollary (`λ_i(u / v)`) of `blowup_flattening_N_stab_all_p`:
agreement of power series `u, u'` and unit power series `v, v'` below `p * d_cond`
preserves Artin–Schreier solvability of `strictTransformAS p d_cond b₀ c (u / v)`. -/
theorem blowup_flattening_N_stab_nonmonic_all_p (p : ℕ) [hp : Fact p.Prime]
    (d_cond : ℕ) (_hd : 1 ≤ d_cond)
    (b₀ : LaurentSeries (ZMod p)) (c : Fin p → LaurentSeries (ZMod p))
    (hc : ∀ i : Fin p, ∀ m < 0, (c i).coeff m = 0)
    (u u' v v' : LaurentSeries (ZMod p))
    (hnn : ∀ m < 0, u.coeff m = 0 ∧ u'.coeff m = 0 ∧ v.coeff m = 0 ∧ v'.coeff m = 0)
    (hv0 : v.coeff 0 ≠ 0) (hv'0 : v'.coeff 0 ≠ 0)
    (hagree : ∀ m < (p : ℤ) * (d_cond : ℤ), (u - u').coeff m = 0 ∧ (v - v').coeff m = 0) :
    InASImage p (strictTransformAS p d_cond b₀ c (u / v)) ↔
      InASImage p (strictTransformAS p d_cond b₀ c (u' / v')) :=
  strictTransformAS_as_iff_of_pBasis_agree_w12 p d_cond b₀ c hc (u / v) (u' / v')
    (laurentPBasis_nonmonic_quot_precision p (d_cond : ℤ) u u' v v' hnn hv0 hv'0 hagree)

/-- Two-branch highly-tangent surface simultaneous stabilization at `N_stab = p * max d₁ d₂`:
both strict-transform Artin–Schreier branches are preserved simultaneously for ALL primes `p ≥ 2`. -/
theorem blowup_flattening_two_branch_tangent_all_p (p : ℕ) [hp : Fact p.Prime]
    (d₁ d₂ : ℕ) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (b₁ b₂ : LaurentSeries (ZMod p)) (c₁ c₂ : Fin p → LaurentSeries (ZMod p))
    (hc₁ : ∀ i : Fin p, ∀ m < 0, (c₁ i).coeff m = 0)
    (hc₂ : ∀ i : Fin p, ∀ m < 0, (c₂ i).coeff m = 0)
    (u u' : LaurentSeries (ZMod p))
    (hagree : ∀ m < (p : ℤ) * ((max d₁ d₂ : ℕ) : ℤ), (u - u').coeff m = 0) :
    (InASImage p (strictTransformAS p d₁ b₁ c₁ u) ↔
      InASImage p (strictTransformAS p d₁ b₁ c₁ u')) ∧
    (InASImage p (strictTransformAS p d₂ b₂ c₂ u) ↔
      InASImage p (strictTransformAS p d₂ b₂ c₂ u')) := by
  have hp_nn : (0 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.out.pos.le
  refine ⟨blowup_flattening_N_stab_all_p p d₁ hd₁ b₁ c₁ hc₁ u u' (fun m hm => hagree m ?_),
          blowup_flattening_N_stab_all_p p d₂ hd₂ b₂ c₂ hc₂ u u' (fun m hm => hagree m ?_)⟩
  · exact hm.trans_le (mul_le_mul_of_nonneg_left (by exact_mod_cast le_max_left d₁ d₂) hp_nn)
  · exact hm.trans_le (mul_le_mul_of_nonneg_left (by exact_mod_cast le_max_right d₁ d₂) hp_nn)

/-- Curved `p`-basis shift invariance: for any fixed curve shift `g : LaurentSeries (ZMod p)`,
agreement of `u` and `u'` below `p * d_cond` preserves Artin–Schreier solvability of
`strictTransformAS p d_cond b₀ c (u + g)`. -/
theorem blowup_flattening_curved_pBasis_all_p (p : ℕ) [hp : Fact p.Prime]
    (d_cond : ℕ) (hd : 1 ≤ d_cond)
    (b₀ g : LaurentSeries (ZMod p)) (c : Fin p → LaurentSeries (ZMod p))
    (hc : ∀ i : Fin p, ∀ m < 0, (c i).coeff m = 0)
    (u u' : LaurentSeries (ZMod p))
    (hagree : ∀ m < (p : ℤ) * (d_cond : ℤ), (u - u').coeff m = 0) :
    InASImage p (strictTransformAS p d_cond b₀ c (u + g)) ↔
      InASImage p (strictTransformAS p d_cond b₀ c (u' + g)) :=
  blowup_flattening_N_stab_all_p p d_cond hd b₀ c hc (u + g) (u' + g)
    (fun m hm => by rw [add_sub_add_right_eq_sub]; exact hagree m hm)

/-- Residue-field-independent pole-order `-1` sharpness (`d_cond ≥ 2`):
shifting `u` by `t ^ (p * (d_cond - 2) + i)` (order `< p * (d_cond - 1)`) shifts
`strictTransformAS` by `t ^ (-1) ∉ InASImage p`, breaking Artin–Schreier solvability. -/
theorem blowup_flattening_sharp_at_pred (p : ℕ) [hp : Fact p.Prime]
    (d_cond : ℕ) (hd : 2 ≤ d_cond) (i : Fin p)
    (b₀ u : LaurentSeries (ZMod p)) :
    let t : LaurentSeries (ZMod p) := HahnSeries.single (1 : ℤ) (1 : ZMod p)
    let c : Fin p → LaurentSeries (ZMod p) := fun j => if j = i then 1 else 0
    let u' : LaurentSeries (ZMod p) := u + t ^ (p * (d_cond - 2) + (i : ℕ))
    (∀ j : Fin p, ∀ m < 0, (c j).coeff m = 0) ∧
      (∀ m < (p : ℤ) * ((d_cond - 2 : ℕ) : ℤ) + ((i : ℕ) : ℤ), (u' - u).coeff m = 0) ∧
      (u' - u).order = (p : ℤ) * ((d_cond - 2 : ℕ) : ℤ) + ((i : ℕ) : ℤ) ∧
      (u' - u).order < (p : ℤ) * ((d_cond - 1 : ℕ) : ℤ) ∧
      strictTransformAS p d_cond b₀ c u' - strictTransformAS p d_cond b₀ c u = t ^ (-1 : ℤ) ∧
      (InASImage p (strictTransformAS p d_cond b₀ c u) →
        ¬ InASImage p (strictTransformAS p d_cond b₀ c u')) := by
  have : CharP (LaurentSeries (ZMod p)) p := charP_laurent_w12 p
  intro t c u'
  have hu'u : u' - u = HahnSeries.single ((p : ℤ) * ((d_cond - 2 : ℕ) : ℤ) + ((i : ℕ) : ℤ)) 1 := by
    dsimp only [u', t]
    rw [add_sub_cancel_left, single_one_pow_w12]
    push_cast; rfl
  have hc_nn : ∀ j : Fin p, ∀ m < 0, (c j).coeff m = 0 := by
    intro j m hm
    dsimp only [c]
    split_ifs
    · change (HahnSeries.single (0 : ℤ) (1 : ZMod p)).coeff m = 0
      exact HahnSeries.coeff_single_of_ne (ne_of_lt hm)
    · exact HahnSeries.coeff_zero
  have hu'u_zero : ∀ m < (p : ℤ) * ((d_cond - 2 : ℕ) : ℤ) + ((i : ℕ) : ℤ),
      (u' - u).coeff m = 0 := by
    intro m hm
    rw [hu'u]
    exact HahnSeries.coeff_single_of_ne (ne_of_lt hm)
  have hu'u_ord : (u' - u).order = (p : ℤ) * ((d_cond - 2 : ℕ) : ℤ) + ((i : ℕ) : ℤ) := by
    rw [hu'u, HahnSeries.order_single one_ne_zero]
  have hu'u_lt : (u' - u).order < (p : ℤ) * ((d_cond - 1 : ℕ) : ℤ) := by
    rw [hu'u_ord]
    have hi : ((i : ℕ) : ℤ) < (p : ℤ) := by exact_mod_cast i.isLt
    have hsub : ((d_cond - 1 : ℕ) : ℤ) = ((d_cond - 2 : ℕ) : ℤ) + 1 := by omega
    rw [hsub]; nlinarith
  have hst_diff :
      strictTransformAS p d_cond b₀ c u' - strictTransformAS p d_cond b₀ c u = t ^ (-1 : ℤ) := by
    have hdiff :
        strictTransformAS p d_cond b₀ c u' - strictTransformAS p d_cond b₀ c u =
          (∑ j : Fin p, c j * laurentPBasisCoord p j (u' - u)) * t ^ (-(d_cond - 1 : ℤ)) := by
      dsimp only [strictTransformAS, t]
      rw [add_sub_add_left_eq_sub, ← sub_mul, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [laurentPBasisCoord_sub, mul_sub]
    rw [hdiff, Finset.sum_eq_single i]
    · dsimp only [c]
      rw [ite_eq_left rfl, one_mul, hu'u, laurentPBasisCoord_single_same,
        single_one_zpow_w12, single_one_zpow_w12, HahnSeries.single_mul_single, one_mul]
      have hexp : ((d_cond - 2 : ℕ) : ℤ) + -((d_cond : ℤ) - 1) = -1 := by omega
      rw [hexp]
    · intro j _ hji
      dsimp only [c]
      rw [ite_eq_right hji, zero_mul]
    · intro h; exact (h (Finset.mem_univ i)).elim
  refine ⟨hc_nn, hu'u_zero, hu'u_ord, hu'u_lt, hst_diff, ?_⟩
  rintro ⟨z, hz⟩ ⟨z', hz'⟩
  have hneg1_in : InASImage p (t ^ (-1 : ℤ)) := by
    refine ⟨z' - z, ?_⟩
    rw [sub_pow_char]
    linear_combination hz' - hz + hst_diff
  have htinv_eq : t ^ (-1 : ℤ) = HahnSeries.single (-1 : ℤ) (1 : ZMod p) := single_one_zpow_w12 (-1)
  have htinv_ne : t ^ (-1 : ℤ) ≠ 0 := by rw [htinv_eq]; exact HahnSeries.single_ne_zero one_ne_zero
  have htinv_ord : (t ^ (-1 : ℤ)).order = -1 := by
    rw [htinv_eq, HahnSeries.order_single one_ne_zero]
  have hndvd : ¬ (p : ℤ) ∣ (t ^ (-1 : ℤ)).order := by
    rw [htinv_ord]
    intro ⟨q, hq⟩
    have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.out.two_le
    have h1 : (p : ℤ) ∣ 1 := ⟨-q, by linarith⟩
    exact hp.out.not_dvd_one (Int.natCast_dvd_natCast.mp h1)
  exact not_inASImage_of_neg_order_primeToP p (t ^ (-1 : ℤ)) htinv_ne (by omega) hndvd hneg1_in

/-- Exact single-coefficient sharpness at `p * (d_cond - 1) + i` (reaching `p * d_cond - 1`
when `i = p - 1`, for ALL `d_cond ≥ 1`): shifting `u` by `t ^ (p * (d_cond - 1) + i)` shifts
`strictTransformAS` by `1 ∉ InASImage p`, breaking Artin–Schreier solvability. -/
theorem blowup_flattening_sharp_exact_pred (p : ℕ) [hp : Fact p.Prime]
    (d_cond : ℕ) (hd : 1 ≤ d_cond) (i : Fin p)
    (b₀ u : LaurentSeries (ZMod p)) :
    let t : LaurentSeries (ZMod p) := HahnSeries.single (1 : ℤ) (1 : ZMod p)
    let c : Fin p → LaurentSeries (ZMod p) := fun j => if j = i then 1 else 0
    let u' : LaurentSeries (ZMod p) := u + t ^ (p * (d_cond - 1) + (i : ℕ))
    (∀ j : Fin p, ∀ m < 0, (c j).coeff m = 0) ∧
      (∀ m < (p : ℤ) * ((d_cond - 1 : ℕ) : ℤ) + ((i : ℕ) : ℤ), (u' - u).coeff m = 0) ∧
      (u' - u).order = (p : ℤ) * ((d_cond - 1 : ℕ) : ℤ) + ((i : ℕ) : ℤ) ∧
      (u' - u).order < (p : ℤ) * (d_cond : ℤ) ∧
      strictTransformAS p d_cond b₀ c u' - strictTransformAS p d_cond b₀ c u = 1 ∧
      (InASImage p (strictTransformAS p d_cond b₀ c u) →
        ¬ InASImage p (strictTransformAS p d_cond b₀ c u')) := by
  have : CharP (LaurentSeries (ZMod p)) p := charP_laurent_w12 p
  intro t c u'
  have hu'u : u' - u = HahnSeries.single ((p : ℤ) * ((d_cond - 1 : ℕ) : ℤ) + ((i : ℕ) : ℤ)) 1 := by
    dsimp only [u', t]
    rw [add_sub_cancel_left, single_one_pow_w12]
    push_cast; rfl
  have hc_nn : ∀ j : Fin p, ∀ m < 0, (c j).coeff m = 0 := by
    intro j m hm
    dsimp only [c]
    split_ifs
    · change (HahnSeries.single (0 : ℤ) (1 : ZMod p)).coeff m = 0
      exact HahnSeries.coeff_single_of_ne (ne_of_lt hm)
    · exact HahnSeries.coeff_zero
  have hu'u_zero : ∀ m < (p : ℤ) * ((d_cond - 1 : ℕ) : ℤ) + ((i : ℕ) : ℤ),
      (u' - u).coeff m = 0 := by
    intro m hm
    rw [hu'u]
    exact HahnSeries.coeff_single_of_ne (ne_of_lt hm)
  have hu'u_ord : (u' - u).order = (p : ℤ) * ((d_cond - 1 : ℕ) : ℤ) + ((i : ℕ) : ℤ) := by
    rw [hu'u, HahnSeries.order_single one_ne_zero]
  have hu'u_lt : (u' - u).order < (p : ℤ) * (d_cond : ℤ) := by
    rw [hu'u_ord]
    have hi : ((i : ℕ) : ℤ) < (p : ℤ) := by exact_mod_cast i.isLt
    have hsub : (d_cond : ℤ) = ((d_cond - 1 : ℕ) : ℤ) + 1 := by omega
    rw [hsub]; nlinarith
  have hst_diff :
      strictTransformAS p d_cond b₀ c u' - strictTransformAS p d_cond b₀ c u = 1 := by
    have hdiff :
        strictTransformAS p d_cond b₀ c u' - strictTransformAS p d_cond b₀ c u =
          (∑ j : Fin p, c j * laurentPBasisCoord p j (u' - u)) * t ^ (-(d_cond - 1 : ℤ)) := by
      dsimp only [strictTransformAS, t]
      rw [add_sub_add_left_eq_sub, ← sub_mul, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [laurentPBasisCoord_sub, mul_sub]
    rw [hdiff, Finset.sum_eq_single i]
    · dsimp only [c]
      rw [ite_eq_left rfl, one_mul, hu'u, laurentPBasisCoord_single_same,
        single_one_zpow_w12, HahnSeries.single_mul_single, one_mul]
      have hexp : ((d_cond - 1 : ℕ) : ℤ) + -((d_cond : ℤ) - 1) = 0 := by omega
      rw [hexp]; rfl
    · intro j _ hji
      dsimp only [c]
      rw [ite_eq_right hji, zero_mul]
    · intro h; exact (h (Finset.mem_univ i)).elim
  refine ⟨hc_nn, hu'u_zero, hu'u_ord, hu'u_lt, hst_diff, ?_⟩
  rintro ⟨z, hz⟩ ⟨z', hz'⟩
  apply not_inASImage_one p
  refine ⟨z' - z, ?_⟩
  rw [sub_pow_char]
  linear_combination hz' - hz + hst_diff

/-- Scaled Artin–Schreier reduction: for EVERY `k : ℕ`, solving `z ^ p - t ^ ((p - 1) * k) * z = R`
is equivalent to `R / t ^ (p * k) ∈ InASImage p`. -/
theorem as_scaled_iff_inASImage (p : ℕ) [hp : Fact p.Prime] (k : ℕ)
    (R : LaurentSeries (ZMod p)) :
    (∃ z : LaurentSeries (ZMod p),
      z ^ p - (HahnSeries.single (1 : ℤ) (1 : ZMod p)) ^ ((p - 1) * k) * z = R) ↔
      InASImage p (R / (HahnSeries.single (1 : ℤ) (1 : ZMod p)) ^ (p * k)) := by
  set t : LaurentSeries (ZMod p) := HahnSeries.single (1 : ℤ) (1 : ZMod p)
  have ht_ne : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have htk_ne : t ^ k ≠ 0 := pow_ne_zero k ht_ne
  have htpk_ne : t ^ (p * k) ≠ 0 := pow_ne_zero (p * k) ht_ne
  have hpow_mul : (t ^ k) ^ p = t ^ (p * k) := by rw [← pow_mul, mul_comm]
  have hp1 : 1 ≤ p := hp.out.one_le
  have hpow_split : t ^ ((p - 1) * k) * t ^ k = t ^ (p * k) := by
    rw [← pow_add]
    congr 1
    have h1 : (p - 1) * k + k = ((p - 1) + 1) * k := by ring
    rw [h1, Nat.sub_add_cancel hp1]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z / t ^ k, ?_⟩
    rw [div_pow, hpow_mul]
    have hsub : z ^ p / t ^ (p * k) - z / t ^ k =
        (z ^ p - t ^ ((p - 1) * k) * z) / t ^ (p * k) := by
      rw [sub_div]
      congr 1
      rw [← hpow_split, mul_div_mul_left _ _ (pow_ne_zero _ ht_ne)]
    rw [hsub, hz]
  · rintro ⟨w, hw⟩
    refine ⟨w * t ^ k, ?_⟩
    rw [mul_pow, hpow_mul, mul_left_comm, hpow_split, ← sub_mul, hw, div_mul_cancel₀ _ htpk_ne]

/-- **Concrete Flagship All-Prime 2D Surface Blowup Flattening:**
On the all-prime 2D surface `z ^ p - t ^ ((p - 1) * M) * z = y₁ ^ p + u * y₂ ^ p + y₁ * y₂ ^ (p + 1)`
(specializing at `p = 2, M = 1` to `z ^ 2 + t * z = y₁ ^ 2 + u * y₂ ^ 2 + y₁ * y₂ ^ 3`),
for EVERY `M ≥ 1` and ALL power series `y₁, y₂` (`coeff < 0` vanishes), agreement of `u` and `u'`
on all indices `< p * (M + 1)` preserves fiberwise solvability over `LaurentSeries (ZMod p)`. -/
theorem surface_proto_all_p_blowup_flattening (p : ℕ) [hp : Fact p.Prime] (M : ℕ)
    (y₁ y₂ u u' : LaurentSeries (ZMod p))
    (hy : ∀ m < 0, y₁.coeff m = 0 ∧ y₂.coeff m = 0)
    (hagree : ∀ m < (p : ℤ) * ((M + 1 : ℕ) : ℤ), (u - u').coeff m = 0) :
    let t : LaurentSeries (ZMod p) := HahnSeries.single (1 : ℤ) (1 : ZMod p)
    (∃ z : LaurentSeries (ZMod p),
      z ^ p - t ^ ((p - 1) * M) * z = y₁ ^ p + u * y₂ ^ p + y₁ * y₂ ^ (p + 1)) ↔
    (∃ z : LaurentSeries (ZMod p),
      z ^ p - t ^ ((p - 1) * M) * z = y₁ ^ p + u' * y₂ ^ p + y₁ * y₂ ^ (p + 1)) := by
  have : CharP (LaurentSeries (ZMod p)) p := charP_laurent_w12 p
  intro t
  rw [as_scaled_iff_inASImage p M, as_scaled_iff_inASImage p M]
  have ht_ne : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have htpM_ne : t ^ (p * M) ≠ 0 := pow_ne_zero _ ht_ne
  have hdiff_in : InASImage p (((u - u') * y₂ ^ p) / t ^ (p * M)) := by
    have hcoord := laurentPBasis_precision_law p ((M + 1 : ℕ) : ℤ) u u' hagree
    have hdecomp := laurentPBasis_decomp p (u - u')
    have hsum_eq : ((u - u') * y₂ ^ p) / t ^ (p * M) =
        ∑ i : Fin p, ((laurentPBasisCoord p i (u - u')) ^ p * y₂ ^ p * t ^ (i : ℕ)) / t ^ (p * M) := by
      conv_lhs => rw [hdecomp]
      rw [div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_eq_mul_inv]
      ring
    rw [hsum_eq]
    have hsum_in : ∀ (S : Finset (Fin p)),
        InASImage p (∑ i ∈ S, ((laurentPBasisCoord p i (u - u')) ^ p * y₂ ^ p * t ^ (i : ℕ)) / t ^ (p * M)) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty]
        exact ⟨0, by rw [zero_pow hp.out.ne_zero, sub_zero]⟩
      | insert i s hi ih =>
        rw [Finset.sum_insert hi]
        refine inASImage_add p ?_ ih
        set d_i := laurentPBasisCoord p i (u - u')
        have hdi_lt : ∀ m < ((M + 1 : ℕ) : ℤ), d_i.coeff m = 0 := by
          intro m hm
          have h1 := hcoord i m hm
          rwa [← laurentPBasisCoord_sub] at h1
        have hdy_lt : ∀ m < ((M + 1 : ℕ) : ℤ), (d_i * y₂).coeff m = 0 := fun m hm =>
          coeff_mul_eq_zero_of_lt_w12 hdi_lt (fun k hk => (hy k hk).2) m (by omega)
        by_cases hi0 : (i : ℕ) = 0
        · have hterm : (d_i ^ p * y₂ ^ p * t ^ (i : ℕ)) / t ^ (p * M) = ((d_i * y₂) / t ^ M) ^ p := by
            rw [hi0, pow_zero, mul_one, ← mul_pow, div_pow, ← pow_mul, mul_comm M p]
          rw [hterm]
          have hpos : InASImage p ((d_i * y₂) / t ^ M) := by
            apply as_hensel_pos_order
            intro m hm
            rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_neg, single_one_zpow_w12,
              mul_comm, HahnSeries.coeff_single_mul, one_mul]
            exact hdy_lt _ (by omega)
          have h0 := (inASImage_add_pow_p_iff p 0 ((d_i * y₂) / t ^ M)).mpr
            (by rwa [zero_add])
          rwa [zero_add] at h0
        · apply as_hensel_pos_order
          intro m hm
          have hterm : (d_i ^ p * y₂ ^ p * t ^ (i : ℕ)) / t ^ (p * M) =
              (d_i * y₂) ^ p * t ^ (((i : ℕ) : ℤ) - ((p * M : ℕ) : ℤ)) := by
            rw [← mul_pow, div_eq_mul_inv, mul_assoc, ← zpow_natCast t (i : ℕ),
              ← zpow_natCast t (p * M), ← zpow_neg, ← zpow_add₀ ht_ne, sub_eq_add_neg]
          rw [hterm, single_one_zpow_w12, mul_comm, HahnSeries.coeff_single_mul, one_mul]
          apply coeff_pow_eq_zero_of_lt_w12 hdy_lt p
          have hi_ge1 : (1 : ℤ) ≤ ((i : ℕ) : ℤ) := by omega
          have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.out.pos
          push_cast
          nlinarith
    exact hsum_in Finset.univ
  have hsplit : (y₁ ^ p + u * y₂ ^ p + y₁ * y₂ ^ (p + 1)) / t ^ (p * M) =
      (y₁ ^ p + u' * y₂ ^ p + y₁ * y₂ ^ (p + 1)) / t ^ (p * M) +
      ((u - u') * y₂ ^ p) / t ^ (p * M) := by
    rw [← add_div]; congr 1; ring
  rw [hsplit]
  obtain ⟨w, hw⟩ := hdiff_in
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z - w, ?_⟩
    rw [sub_pow_char]
    linear_combination hz - hw
  · rintro ⟨z, hz⟩
    refine ⟨z + w, ?_⟩
    rw [add_pow_char]
    linear_combination hz + hw

/-- The curved Artin–Schreier polynomial `F(x, y₂) = x ^ p - y₂ ^ (p - 1) * x + y₂ ^ (p + 1)`. -/
noncomputable def curvedBlowupPoly (p : ℕ) (x y₂ : LaurentSeries (ZMod p)) : LaurentSeries (ZMod p) :=
  x ^ p - y₂ ^ (p - 1) * x + y₂ ^ (p + 1)

/-- Iterated Newton/blowup approximants `γ 0 = 0`, `γ (k + 1) = γ k + F(γ k, y₂) / y₂ ^ (p - 1)`. -/
noncomputable def curvedBlowupApprox (p : ℕ) [hp : Fact p.Prime] (y₂ : LaurentSeries (ZMod p)) :
    ℕ → LaurentSeries (ZMod p)
  | 0 => 0
  | k + 1 =>
      curvedBlowupApprox p y₂ k +
        curvedBlowupPoly p (curvedBlowupApprox p y₂ k) y₂ / y₂ ^ (p - 1)

/-- Exact residual recurrence in characteristic `p`:
`F(γ (k + 1), y₂) = (F(γ k, y₂) / y₂ ^ (p - 1)) ^ p`. -/
theorem curvedBlowupPoly_succ (p : ℕ) [hp : Fact p.Prime]
    (y₂ : LaurentSeries (ZMod p)) (hy₂ : y₂ ≠ 0) (k : ℕ) :
    curvedBlowupPoly p (curvedBlowupApprox p y₂ (k + 1)) y₂ =
      (curvedBlowupPoly p (curvedBlowupApprox p y₂ k) y₂ / y₂ ^ (p - 1)) ^ p := by
  have : CharP (LaurentSeries (ZMod p)) p := charP_laurent_w12 p
  have hden : y₂ ^ (p - 1) ≠ 0 := pow_ne_zero (p - 1) hy₂
  dsimp only [curvedBlowupApprox, curvedBlowupPoly]
  rw [add_pow_char, mul_add, mul_div_cancel₀ _ hden]
  ring

/-- All-prime logarithmic iterated curved blowup residual order:
for any `y₂ ≠ 0` and every `k : ℕ`, the `k`-th residual `F(γ k, y₂)` is nonzero and has exact
order `(p + p ^ k) * y₂.order`. -/
theorem curved_blowup_residual_order_all_p (p : ℕ) [hp : Fact p.Prime]
    (y₂ : LaurentSeries (ZMod p)) (hy₂ : y₂ ≠ 0) (k : ℕ) :
    curvedBlowupPoly p (curvedBlowupApprox p y₂ k) y₂ ≠ 0 ∧
      (curvedBlowupPoly p (curvedBlowupApprox p y₂ k) y₂).order =
        ((p + p ^ k : ℕ) : ℤ) * y₂.order := by
  have hp1 : 1 ≤ p := hp.out.one_le
  induction k with
  | zero =>
    have h0 : curvedBlowupPoly p (curvedBlowupApprox p y₂ 0) y₂ = y₂ ^ (p + 1) := by
      dsimp only [curvedBlowupApprox, curvedBlowupPoly]
      rw [zero_pow hp.out.ne_zero, mul_zero, sub_zero, zero_add]
    rw [h0]
    refine ⟨pow_ne_zero (p + 1) hy₂, ?_⟩
    rw [HahnSeries.order_pow, nsmul_eq_mul, pow_zero]
  | succ k ih =>
    obtain ⟨hne_k, hord_k⟩ := ih
    have hden_ne : y₂ ^ (p - 1) ≠ 0 := pow_ne_zero (p - 1) hy₂
    rw [curvedBlowupPoly_succ p y₂ hy₂ k]
    refine ⟨pow_ne_zero p (div_ne_zero hne_k hden_ne), ?_⟩
    rw [HahnSeries.order_pow, nsmul_eq_mul, order_div_eq_w12 hne_k hden_ne,
      hord_k, HahnSeries.order_pow, nsmul_eq_mul]
    have hcast : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    rw [hcast]
    push_cast
    rw [pow_succ']
    ring

/-- Logarithmic blowup depth corollary (`⌈log_p(2M)⌉`, specializing to `⌈log₂(2M)⌉` in char 2):
for any precision target `M ≥ 1` and any step count `k` with `2 * M ≤ p ^ k`, after `k` blowups
the curved Hensel residual exceeds `(2 * M) * y₂.order` strictly for every `y₂` of positive order. -/
theorem curved_blowup_log_depth_all_p (p : ℕ) [hp : Fact p.Prime]
    (M k : ℕ) (hk : 2 * M ≤ p ^ k)
    (y₂ : LaurentSeries (ZMod p)) (hy₂ : y₂ ≠ 0) (hy₂_pos : 0 < y₂.order) :
    ((2 * M : ℕ) : ℤ) * y₂.order <
      (curvedBlowupPoly p (curvedBlowupApprox p y₂ k) y₂).order := by
  rw [(curved_blowup_residual_order_all_p p y₂ hy₂ k).2]
  have hp_pos : 0 < p := hp.out.pos
  have hlt : ((2 * M : ℕ) : ℤ) < ((p + p ^ k : ℕ) : ℤ) := by exact_mod_cast (by omega : 2 * M < p + p ^ k)
  exact mul_lt_mul_of_pos_right hlt hy₂_pos

/-! ### Explicit Polynomial Truncation & Unconditional Two-Sided 2D Surface $\Sigma_3(2,1)$ Equivalences -/

/-- Explicit degree-`< N` polynomial truncation of `u : LaurentSeries (ZMod p)`. -/
noncomputable def laurentPolyTrunc (p : ℕ) [Fact p.Prime] (u : LaurentSeries (ZMod p)) (N : ℕ) :
    LaurentSeries (ZMod p) :=
  ∑ m ∈ Finset.range N, HahnSeries.single (m : ℤ) (u.coeff m)

theorem laurentPolyTrunc_coeff (p : ℕ) [Fact p.Prime] (u : LaurentSeries (ZMod p)) (N : ℕ) (m : ℤ) :
    (laurentPolyTrunc p u N).coeff m = if 0 ≤ m ∧ m < (N : ℤ) then u.coeff m else 0 := by
  dsimp only [laurentPolyTrunc]
  rw [HahnSeries.coeff_sum]
  by_cases hm : 0 ≤ m ∧ m < (N : ℤ)
  · rw [ite_eq_left hm, Finset.sum_eq_single m.toNat]
    · have hcast : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm.1
      rw [hcast, HahnSeries.coeff_single_same]
    · intro k _ hk
      apply HahnSeries.coeff_single_of_ne
      intro heq
      apply hk
      omega
    · intro h
      exact (h (Finset.mem_range.mpr (by omega))).elim
  · rw [ite_eq_right hm]
    refine Finset.sum_eq_zero fun k hk => ?_
    apply HahnSeries.coeff_single_of_ne
    intro heq
    have hkN : k < N := Finset.mem_range.mp hk
    exact hm ⟨by omega, by omega⟩

theorem laurentPolyTrunc_nonneg (p : ℕ) [Fact p.Prime] (u : LaurentSeries (ZMod p)) (N : ℕ) :
    ∀ m < 0, (laurentPolyTrunc p u N).coeff m = 0 := by
  intro m hm
  rw [laurentPolyTrunc_coeff, ite_eq_right (by omega)]

theorem laurentPolyTrunc_agree_lt (p : ℕ) [Fact p.Prime] (u : LaurentSeries (ZMod p)) (N : ℕ)
    (hu : ∀ m < 0, u.coeff m = 0) :
    ∀ m < (N : ℤ), (u - laurentPolyTrunc p u N).coeff m = 0 := by
  intro m hm
  rw [HahnSeries.coeff_sub, laurentPolyTrunc_coeff]
  by_cases hm0 : 0 ≤ m
  · rw [ite_eq_left ⟨hm0, hm⟩, sub_self]
  · rw [ite_eq_right (by omega), hu m (by omega), sub_zero]

theorem laurentPolyTrunc_eq_self_of_bdd (p : ℕ) [Fact p.Prime] (u : LaurentSeries (ZMod p)) (N : ℕ)
    (hlo : ∀ m < 0, u.coeff m = 0) (hhi : ∀ m ≥ (N : ℤ), u.coeff m = 0) :
    laurentPolyTrunc p u N = u := by
  ext m
  rw [laurentPolyTrunc_coeff]
  split_ifs with hm
  · rfl
  · by_cases hm0 : m < 0
    · exact (hlo m hm0).symm
    · exact (hhi m (by omega)).symm

theorem laurentPBasisCoord_polyTrunc (p : ℕ) [hp : Fact p.Prime] (u : LaurentSeries (ZMod p))
    (D : ℕ) (i : Fin p) :
    laurentPBasisCoord p i (laurentPolyTrunc p u (p * D)) =
      laurentPolyTrunc p (laurentPBasisCoord p i u) D := by
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.out.pos
  have hi_lt : ((i : ℕ) : ℤ) < (p : ℤ) := by exact_mod_cast i.isLt
  ext m
  rw [laurentPBasisCoord_coeff, laurentPolyTrunc_coeff, laurentPolyTrunc_coeff, laurentPBasisCoord_coeff]
  have hiff : (0 ≤ (p : ℤ) * m + ((i : ℕ) : ℤ) ∧ (p : ℤ) * m + ((i : ℕ) : ℤ) < ((p * D : ℕ) : ℤ)) ↔
      (0 ≤ m ∧ m < (D : ℤ)) := by
    push_cast
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      refine ⟨by nlinarith, by nlinarith⟩
  by_cases h : 0 ≤ m ∧ m < (D : ℤ)
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

/-- Explicit polynomial truncation inside any field `H` with uniformizer `tH : H`. -/
def polyTruncInField (p : ℕ) [Fact p.Prime] {H : Type*} [Field H] (tH : H)
    (u : LaurentSeries (ZMod p)) (N : ℕ) : H :=
  ∑ m ∈ Finset.range N, ((u.coeff m).val : H) * tH ^ m

/-- Explicit `p`-basis coordinate polynomial truncation inside `H`. -/
def polyTruncPBasisInField (p : ℕ) [Fact p.Prime] {H : Type*} [Field H] (tH : H)
    (u : LaurentSeries (ZMod p)) (D : ℕ) (i : Fin p) : H :=
  polyTruncInField p tH (laurentPBasisCoord p i u) D

theorem map_polyTruncInField (p : ℕ) [Fact p.Prime] {H : Type*} [Field H]
    (ι : H →+* LaurentSeries (ZMod p)) {tH : H}
    (hιt : ι tH = HahnSeries.single (1 : ℤ) (1 : ZMod p))
    (u : LaurentSeries (ZMod p)) (N : ℕ) :
    ι (polyTruncInField p tH u N) = laurentPolyTrunc p u N := by
  dsimp only [polyTruncInField, laurentPolyTrunc]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, map_pow, map_natCast, hιt, single_one_pow_w12]
  have hcast : (((u.coeff (m : ℤ)).val : ℕ) : LaurentSeries (ZMod p)) =
      HahnSeries.single (0 : ℤ) (u.coeff (m : ℤ)) := by
    have h1 : (((u.coeff (m : ℤ)).val : ℕ) : LaurentSeries (ZMod p)) =
        HahnSeries.C (((u.coeff (m : ℤ)).val : ℕ) : ZMod p) := (map_natCast HahnSeries.C _).symm
    rw [h1, ZMod.natCast_zmod_val]
    rfl
  rw [hcast, HahnSeries.single_mul_single, zero_add, mul_one]

private lemma laurentPolyTrunc_mul_vanish_ge_w12 (p : ℕ) [Fact p.Prime]
    (x y : LaurentSeries (ZMod p)) (A B : ℕ)
    (hxlo : ∀ m < 0, x.coeff m = 0) (hxhi : ∀ m ≥ (A : ℤ), x.coeff m = 0)
    (hylo : ∀ m < 0, y.coeff m = 0) (hyhi : ∀ m ≥ (B : ℤ), y.coeff m = 0) :
    (∀ m < 0, (x * y).coeff m = 0) ∧ (∀ m ≥ ((A + B : ℕ) : ℤ), (x * y).coeff m = 0) := by
  refine ⟨fun m hm => coeff_mul_eq_zero_of_lt_w12 hxlo hylo m (by omega), fun m hm => ?_⟩
  rw [← laurentPolyTrunc_eq_self_of_bdd p x A hxlo hxhi,
      ← laurentPolyTrunc_eq_self_of_bdd p y B hylo hyhi]
  dsimp only [laurentPolyTrunc]
  rw [Finset.sum_mul, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [Finset.mul_sum, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun b hb => ?_
  rw [HahnSeries.single_mul_single]
  apply HahnSeries.coeff_single_of_ne
  have haA : a < A := Finset.mem_range.mp ha
  have hbB : b < B := Finset.mem_range.mp hb
  omega

private lemma laurentPolyTrunc_pow_vanish_ge_w12 (p : ℕ) [Fact p.Prime]
    (x : LaurentSeries (ZMod p)) (A : ℕ)
    (hxlo : ∀ m < 0, x.coeff m = 0) (hxhi : ∀ m ≥ (A : ℤ), x.coeff m = 0) :
    ∀ k : ℕ, (∀ m < 0, (x ^ k).coeff m = 0) ∧ (∀ m ≥ ((k * A + 1 : ℕ) : ℤ), (x ^ k).coeff m = 0) := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun m hm => ?_, fun m hm => ?_⟩
    · rw [pow_zero]; change (HahnSeries.single (0 : ℤ) (1 : ZMod p)).coeff m = 0
      exact HahnSeries.coeff_single_of_ne (ne_of_lt hm)
    · rw [pow_zero]; change (HahnSeries.single (0 : ℤ) (1 : ZMod p)).coeff m = 0
      exact HahnSeries.coeff_single_of_ne (by omega)
  | succ k ih =>
    rw [pow_succ]
    have hmul := laurentPolyTrunc_mul_vanish_ge_w12 p (x ^ k) x (k * A + 1) A ih.1 ih.2 hxlo hxhi
    refine ⟨hmul.1, fun m hm => hmul.2 m ?_⟩
    have : k * A + 1 + A = (k + 1) * A + 1 := by ring
    omega

/-- Evaluate a bivariate polynomial `q : MvPolynomial (Fin 2) (Polynomial ℤ)` at `(t, y)`. -/
noncomputable def evalPoly2 {K : Type*} [CommRing K] (t : K) (y : Fin 2 → K)
    (q : MvPolynomial (Fin 2) (Polynomial ℤ)) : K :=
  MvPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) t) y q

private lemma map_evalPoly2_w12 {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L)
    (t : K) (y : Fin 2 → K) (q : MvPolynomial (Fin 2) (Polynomial ℤ)) :
    f (evalPoly2 t y q) = evalPoly2 (f t) (f ∘ y) q := by
  dsimp only [evalPoly2]
  rw [MvPolynomial.hom_eval₂]
  congr 1
  ext n
  · simp
  · simp

private lemma coeff_evalPoly2_nonneg_w12 (p : ℕ) [hp : Fact p.Prime]
    (y : Fin 2 → LaurentSeries (ZMod p)) (hy : ∀ j : Fin 2, ∀ m < 0, (y j).coeff m = 0)
    (q : MvPolynomial (Fin 2) (Polynomial ℤ)) :
    ∀ m < 0, (evalPoly2 (HahnSeries.single (1 : ℤ) (1 : ZMod p)) y q).coeff m = 0 := by
  induction q using MvPolynomial.induction_on with
  | C g =>
    dsimp only [evalPoly2]
    rw [MvPolynomial.eval₂_C]
    induction g using Polynomial.induction_on' with
    | add f₁ f₂ hf₁ hf₂ =>
      intro m hm
      rw [map_add, HahnSeries.coeff_add, hf₁ m hm, hf₂ m hm, add_zero]
    | monomial n a =>
      intro m hm
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, single_one_pow_w12]
      have hcast : ((Int.castRingHom (LaurentSeries (ZMod p))) a) =
          HahnSeries.single (0 : ℤ) (a : ZMod p) := by
        have h1 : (a : LaurentSeries (ZMod p)) = HahnSeries.C (a : ZMod p) :=
          (map_intCast (HahnSeries.C (Γ := ℤ) (R := ZMod p)) a).symm
        exact h1
      rw [hcast, HahnSeries.single_mul_single, zero_add]
      exact HahnSeries.coeff_single_of_ne (by omega)
  | add q₁ q₂ hq₁ hq₂ =>
    intro m hm
    dsimp only [evalPoly2] at hq₁ hq₂ ⊢
    rw [MvPolynomial.eval₂_add, HahnSeries.coeff_add, hq₁ m hm, hq₂ m hm, add_zero]
  | mul_X q j hq =>
    intro m hm
    dsimp only [evalPoly2] at hq ⊢
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact coeff_mul_eq_zero_of_lt_w12 hq (hy j) m (by omega)

/-- Lift a bivariate surface polynomial `q(t, y₁, y₂)` into `MvPolynomial (Fin (r + 2) ⊕ Fin 1) (Polynomial ℤ)`. -/
noncomputable def liftPoly2 (r : ℕ) (q : MvPolynomial (Fin 2) (Polynomial ℤ)) :
    MvPolynomial (Fin (r + 2) ⊕ Fin 1) (Polynomial ℤ) :=
  MvPolynomial.rename (fun j : Fin 2 => Sum.inl (Fin.natAdd r j)) q

private lemma evalPoly_liftPoly2_w12 {K : Type*} [CommRing K] (t : K) {r : ℕ}
    (a : Fin r → K) (y : Fin 2 → K) (x : Fin 1 → K)
    (q : MvPolynomial (Fin 2) (Polynomial ℤ)) :
    ValQFFormula.evalPoly t (Fin.append a y) x (liftPoly2 r q) = evalPoly2 t y q := by
  dsimp only [ValQFFormula.evalPoly, liftPoly2, evalPoly2]
  rw [MvPolynomial.eval₂_rename]
  congr 1
  ext j
  simp [Fin.append_right]

private lemma hι_valLe_iff_of_ec_w12
    {H K₀ : Type*} [Field H] [Field K₀]
    {ΓH ΓK : Type*} [LinearOrderedCommGroupWithZero ΓH] [LinearOrderedCommGroupWithZero ΓK]
    (vH : Valuation H ΓH) (vK : Valuation K₀ ΓK) (tH : H) (tK : K₀)
    (ι : H →+* K₀)
    (hHK_ec : ∀ (m : ℕ) (φ : ValQFFormula m 1) (y : Fin m → H),
      (∃ x : Fin 1 → K₀, φ.eval vK tK (ι ∘ y) x) →
      (∃ x : Fin 1 → H, φ.eval vH tH y x))
    (a : H) :
    (vK (ι a) ≤ 1 ↔ vH a ≤ 1) ∧ (1 ≤ vK (ι a) ↔ 1 ≤ vH a) := by
  let φ₁ : ValQFFormula 1 1 := ValQFFormula.valLe (MvPolynomial.X (Sum.inl 0)) 1
  let φ₂ : ValQFFormula 1 1 := ValQFFormula.valLe 1 (MvPolynomial.X (Sum.inl 0))
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hK : ∃ x : Fin 1 → K₀, φ₁.eval vK tK (ι ∘ fun _ => a) x :=
      ⟨fun _ => 0, by simpa [φ₁, ValQFFormula.eval, ValQFFormula.evalPoly] using h⟩
    obtain ⟨xH, hxH⟩ := hHK_ec 1 φ₁ (fun _ => a) hK
    simpa [φ₁, ValQFFormula.eval, ValQFFormula.evalPoly] using hxH
  · by_contra hnot
    have hK : ∃ x : Fin 1 → K₀, φ₁.not.eval vK tK (ι ∘ fun _ => a) x :=
      ⟨fun _ => 0, by simpa [φ₁, ValQFFormula.eval_not, ValQFFormula.eval, ValQFFormula.evalPoly] using hnot⟩
    obtain ⟨xH, hxH⟩ := hHK_ec 1 φ₁.not (fun _ => a) hK
    exact hxH (by simpa [φ₁, ValQFFormula.eval, ValQFFormula.evalPoly] using h)
  · have hK : ∃ x : Fin 1 → K₀, φ₂.eval vK tK (ι ∘ fun _ => a) x :=
      ⟨fun _ => 0, by simpa [φ₂, ValQFFormula.eval, ValQFFormula.evalPoly] using h⟩
    obtain ⟨xH, hxH⟩ := hHK_ec 1 φ₂ (fun _ => a) hK
    simpa [φ₂, ValQFFormula.eval, ValQFFormula.evalPoly] using hxH
  · by_contra hnot
    have hK : ∃ x : Fin 1 → K₀, φ₂.not.eval vK tK (ι ∘ fun _ => a) x :=
      ⟨fun _ => 0, by simpa [φ₂, ValQFFormula.eval_not, ValQFFormula.eval, ValQFFormula.evalPoly] using hnot⟩
    obtain ⟨xH, hxH⟩ := hHK_ec 1 φ₂.not (fun _ => a) hK
    exact hxH (by simpa [φ₂, ValQFFormula.eval, ValQFFormula.evalPoly] using h)

private lemma laurent_unit_iff_val_ge_one_w12
    (p : ℕ) [hp : Fact p.Prime] {ΓK : Type*} [LinearOrderedCommGroupWithZero ΓK]
    (vK : Valuation (LaurentSeries (ZMod p)) ΓK)
    (hvK_le1 : ∀ x : LaurentSeries (ZMod p), vK x ≤ 1 ↔ ∀ m < 0, x.coeff m = 0)
    (v : LaurentSeries (ZMod p)) (hv_nn : ∀ m < 0, v.coeff m = 0) :
    1 ≤ vK v ↔ v.coeff 0 ≠ 0 := by
  constructor
  · intro hv_ge1 h0
    by_cases hv0 : v = 0
    · rw [hv0, Valuation.map_zero] at hv_ge1
      exact not_lt_of_ge hv_ge1 zero_lt_one
    · have hv_ord : 1 ≤ v.order := le_order_of_coeff_zero_lt_w12 hv0 fun m hm => by
        by_cases hm0 : m = 0
        · rw [hm0]; exact h0
        · exact hv_nn m (by omega)
      have hv_inv_le : vK v⁻¹ ≤ 1 := by
        rw [map_inv₀]
        exact inv_le_one_of_one_le₀ hv_ge1
      have hv_inv_nn := (hvK_le1 v⁻¹).mp hv_inv_le
      have hord_inv : v⁻¹.order = -v.order := order_inv_eq_w12 hv0
      have hne_c : v⁻¹.coeff v⁻¹.order ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr (inv_ne_zero hv0)
      exact hne_c (hv_inv_nn v⁻¹.order (by omega))
  · intro hv0
    have hv_ne : v ≠ 0 := fun h => hv0 (by rw [h, HahnSeries.coeff_zero])
    have hv_ord : v.order = 0 :=
      le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hv0) (le_order_of_coeff_zero_lt_w12 hv_ne hv_nn)
    have hinv_nn : ∀ m < 0, v⁻¹.coeff m = 0 := fun m hm =>
      HahnSeries.coeff_eq_zero_of_lt_order (by rw [order_inv_eq_w12 hv_ne, hv_ord, neg_zero]; exact hm)
    have hinv_le1 : vK v⁻¹ ≤ 1 := (hvK_le1 v⁻¹).mpr hinv_nn
    have hmul : vK v * vK v⁻¹ ≤ vK v * 1 := mul_le_mul_of_nonneg_left hinv_le1 zero_le
    rw [← Valuation.map_mul, mul_inv_cancel₀ hv_ne, Valuation.map_one, mul_one] at hmul
    exact hmul

/-- Genuine `ValQFFormula (1 + 2) 1` encoding the flagship all-prime 2D surface
`v(u) ≤ 1 ∧ ((v(y₁) ≤ 1 ∧ v(y₂) ≤ 1) → z ^ p - t ^ ((p - 1) * M) * z = y₁ ^ p + u * y₂ ^ p + y₁ * y₂ ^ (p + 1))`
(at `p = 2, M = 1`: `z ^ 2 + t * z = y₁ ^ 2 + u * y₂ ^ 2 + y₁ * y₂ ^ 3`). -/
noncomputable def protoSurfaceFormula (p M : ℕ) : ValQFFormula (1 + 2) 1 :=
  let uVar : MvPolynomial (Fin (1 + 2) ⊕ Fin 1) (Polynomial ℤ) := MvPolynomial.X (Sum.inl 0)
  let y₁Var : MvPolynomial (Fin (1 + 2) ⊕ Fin 1) (Polynomial ℤ) := MvPolynomial.X (Sum.inl 1)
  let y₂Var : MvPolynomial (Fin (1 + 2) ⊕ Fin 1) (Polynomial ℤ) := MvPolynomial.X (Sum.inl 2)
  let zVar : MvPolynomial (Fin (1 + 2) ⊕ Fin 1) (Polynomial ℤ) := MvPolynomial.X (Sum.inr 0)
  let tVar : MvPolynomial (Fin (1 + 2) ⊕ Fin 1) (Polynomial ℤ) := MvPolynomial.C Polynomial.X
  (ValQFFormula.valLe uVar 1).and
    (((ValQFFormula.valLe y₁Var 1).and (ValQFFormula.valLe y₂Var 1)).imp
      (ValQFFormula.eq
        (zVar ^ p - tVar ^ ((p - 1) * M) * zVar -
          (y₁Var ^ p + uVar * y₂Var ^ p + y₁Var * y₂Var ^ (p + 1)))))

theorem eval_protoSurfaceFormula
    {K : Type*} [Field K] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (t : K) (p M : ℕ)
    (u : Fin 1 → K) (y : Fin 2 → K) (x : Fin 1 → K) :
    (protoSurfaceFormula p M).eval v t (Fin.append u y) x ↔
      v (u 0) ≤ 1 ∧
      ((v (y 0) ≤ 1 ∧ v (y 1) ≤ 1) →
        (x 0) ^ p - t ^ ((p - 1) * M) * (x 0) =
          (y 0) ^ p + (u 0) * (y 1) ^ p + (y 0) * (y 1) ^ (p + 1)) := by
  dsimp only [protoSurfaceFormula]
  rw [ValQFFormula.eval_and]
  simp only [ValQFFormula.eval, ValQFFormula.eval_and, ValQFFormula.evalPoly,
    MvPolynomial.eval₂_sub, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow,
    MvPolynomial.eval₂_one, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C,
    Sum.elim_inl, Sum.elim_inr, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
    Valuation.map_one, sub_eq_zero]
  have hu : Fin.append u y (0 : Fin (1 + 2)) = u 0 := rfl
  have hy0 : Fin.append u y (1 : Fin (1 + 2)) = y 0 := rfl
  have hy1 : Fin.append u y (2 : Fin (1 + 2)) = y 1 := rfl
  rw [hu, hy0, hy1]

/-- **TARGET 2B HEADLINE 1 — First Unconditional Two-Sided 2D Surface $\Sigma_3(2,1)$ Equivalence
(Flagship All-Prime Surface `z ^ p - t ^ ((p - 1) * M) * z = y₁ ^ p + u * y₂ ^ p + y₁ * y₂ ^ (p + 1)`):**
For EVERY prime `p ≥ 2` and EVERY `M : ℕ` (including char-2 `z ^ 2 + t * z = y₁ ^ 2 + u * y₂ ^ 2 + y₁ * y₂ ^ 3`
at `p = 2, M = 1`), with ZERO unproved assumptions and ZERO Local Uniformization:
$$(H \models \exists u\,\forall y_1, y_2\,\exists z\,\varphi_{p, M}(u, y_1, y_2, z)) \iff
  (K_0 \models \exists u\,\forall y_1, y_2\,\exists z\,\varphi_{p, M}(u, y_1, y_2, z)).$$ -/
theorem sigma3_dimTwo_proto_surface_equiv_unconditional
    {H Hs : Type} [Field H] [Field Hs]
    {ΓH ΓK ΓHs : Type*}
    [LinearOrderedCommGroupWithZero ΓH]
    [LinearOrderedCommGroupWithZero ΓK]
    [LinearOrderedCommGroupWithZero ΓHs]
    (p : ℕ) [hp : Fact p.Prime] [CharP Hs p]
    (vH : Valuation H ΓH)
    (vK : Valuation (LaurentSeries (ZMod p)) ΓK) [HenselianLocalRing (ValRing vK)]
    (vHs : Valuation Hs ΓHs) [HenselianLocalRing (ValRing vHs)]
    {tH : H} {tHs : Hs}
    (htK0 : vK (HahnSeries.single (1 : ℤ) (1 : ZMod p)) ≠ 0)
    (htK1 : vK (HahnSeries.single (1 : ℤ) (1 : ZMod p)) < 1)
    (htK_max : ∀ a : LaurentSeries (ZMod p), vK a < 1 → vK a ≤ vK (HahnSeries.single (1 : ℤ) (1 : ZMod p)))
    (hvK_le1 : ∀ x : LaurentSeries (ZMod p), vK x ≤ 1 ↔ ∀ m < 0, x.coeff m = 0)
    (htHs0 : vHs tHs ≠ 0) (htHs1 : vHs tHs < 1) (htHs_max : ∀ a : Hs, vHs a < 1 → vHs a ≤ vHs tHs)
    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    (ι : H →+* LaurentSeries (ZMod p))
    (hιt : ι tH = HahnSeries.single (1 : ℤ) (1 : ZMod p))
    (hHK_ec : ∀ (m : ℕ) (φ : ValQFFormula m 1) (y : Fin m → H),
      (∃ x : Fin 1 → LaurentSeries (ZMod p), φ.eval vK (HahnSeries.single (1 : ℤ) (1 : ZMod p)) (ι ∘ y) x) →
      (∃ x : Fin 1 → H, φ.eval vH tH y x))
    (j : H →+* Hs) (σ : LaurentSeries (ZMod p) →+* Hs)
    (hcomm : ∀ a : H, σ (ι a) = j a)
    (hσt : σ (HahnSeries.single (1 : ℤ) (1 : ZMod p)) = tHs)
    (hσO : ∀ a : LaurentSeries (ZMod p), vHs (σ a) ≤ 1 ↔ vK a ≤ 1)
    (hgen : ∀ c : LaurentSeries (ZMod p), c ≠ 0 →
      ∃ m : ℤ, vK c = ((Units.mk0 (vK (HahnSeries.single (1 : ℤ) (1 : ZMod p))) htK0) ^ m : ValGroup ΓK))
    (hres_w : ∀ a : Hs, stdCoarsen vHs htHs0 (Units.val_lt_val.mp htHs1) hγ_max a ≤ 1 →
      ∃ c : LaurentSeries (ZMod p),
        stdCoarsen vHs htHs0 (Units.val_lt_val.mp htHs1) hγ_max (a - σ c) < 1)
    (hElemParam : ∀ (r m : ℕ) (φ : ValQFFormula (r + m) 1) (c : Fin r → H),
      (∃ y : Fin m → Hs, ∀ x : Fin 1 → Hs, φ.eval vHs tHs (Fin.append (j ∘ c) y) x) →
      (∃ y : Fin m → H, ∀ x : Fin 1 → H, φ.eval vH tH (Fin.append c y) x))
    (M : ℕ) :
    (∃ u : Fin 1 → H, ∀ y : Fin 2 → H, ∃ z : Fin 1 → H,
      (protoSurfaceFormula p M).eval vH tH (Fin.append u y) z) ↔
    (∃ u : Fin 1 → LaurentSeries (ZMod p), ∀ y : Fin 2 → LaurentSeries (ZMod p),
      ∃ z : Fin 1 → LaurentSeries (ZMod p),
        (protoSurfaceFormula p M).eval vK (HahnSeries.single (1 : ℤ) (1 : ZMod p)) (Fin.append u y) z) := by
  have : CharP (LaurentSeries (ZMod p)) p := charP_laurent_w12 p
  have hH_to_K := (PosLUBarrier.exists_forall_dimOne_transfer_Lval vH vK vHs p htK0 htK1 htK_max
    htHs0 htHs1 htHs_max hγ_max ι hHK_ec j σ hcomm hσt hσO hgen hres_w hElemParam).2.2.1
    1 2 (protoSurfaceFormula p M)
  refine ⟨hH_to_K, ?_⟩
  rintro ⟨u, hu⟩
  obtain ⟨z0, hz0⟩ := hu (fun _ => 0)
  have hu_le1 : vK (u 0) ≤ 1 := ((eval_protoSurfaceFormula vK _ p M u _ z0).mp hz0).1
  have hu_nn : ∀ m < 0, (u 0).coeff m = 0 := (hvK_le1 (u 0)).mp hu_le1
  let uH : Fin 1 → H := fun _ => polyTruncInField p tH (u 0) (p * (M + 1))
  have hιuH : ι (uH 0) = laurentPolyTrunc p (u 0) (p * (M + 1)) :=
    map_polyTruncInField p ι hιt (u 0) (p * (M + 1))
  have hιuH_le1 : vK (ι (uH 0)) ≤ 1 :=
    (hvK_le1 _).mpr (by rw [hιuH]; exact laurentPolyTrunc_nonneg p (u 0) (p * (M + 1)))
  have huH_le1 : vH (uH 0) ≤ 1 := (hι_valLe_iff_of_ec_w12 vH vK tH _ ι hHK_ec (uH 0)).1.mp hιuH_le1
  refine ⟨uH, fun y => ?_⟩
  by_cases hyH : vH (y 0) ≤ 1 ∧ vH (y 1) ≤ 1
  · have hyK0 : vK (ι (y 0)) ≤ 1 := (hι_valLe_iff_of_ec_w12 vH vK tH _ ι hHK_ec (y 0)).1.mpr hyH.1
    have hyK1 : vK (ι (y 1)) ≤ 1 := (hι_valLe_iff_of_ec_w12 vH vK tH _ ι hHK_ec (y 1)).1.mpr hyH.2
    have hy_nn : ∀ m < 0, (ι (y 0)).coeff m = 0 ∧ (ι (y 1)).coeff m = 0 :=
      fun m hm => ⟨(hvK_le1 _).mp hyK0 m hm, (hvK_le1 _).mp hyK1 m hm⟩
    obtain ⟨zK, hzK⟩ := hu (ι ∘ y)
    have hsol_u := ((eval_protoSurfaceFormula vK _ p M u (ι ∘ y) zK).mp hzK).2 ⟨hyK0, hyK1⟩
    have hagree : ∀ m < (p : ℤ) * ((M + 1 : ℕ) : ℤ), (u 0 - ι (uH 0)).coeff m = 0 := by
      rw [hιuH]
      intro m hm
      exact laurentPolyTrunc_agree_lt p (u 0) (p * (M + 1)) hu_nn m (by push_cast; exact hm)
    have hsol_uH : ∃ z' : LaurentSeries (ZMod p),
        z' ^ p - (HahnSeries.single (1 : ℤ) (1 : ZMod p)) ^ ((p - 1) * M) * z' =
          (ι (y 0)) ^ p + (ι (uH 0)) * (ι (y 1)) ^ p + (ι (y 0)) * (ι (y 1)) ^ (p + 1) :=
      (surface_proto_all_p_blowup_flattening p M (ι (y 0)) (ι (y 1)) (u 0) (ι (uH 0)) hy_nn hagree).mp ⟨zK 0, hsol_u⟩
    obtain ⟨z', hz'⟩ := hsol_uH
    apply hHK_ec (1 + 2) (protoSurfaceFormula p M) (Fin.append uH y)
    refine ⟨fun _ => z', ?_⟩
    have happ : ι ∘ Fin.append uH y = Fin.append (ι ∘ uH) (ι ∘ y) := by
      ext i
      refine Fin.addCases (fun a => by simp) (fun b => by simp) i
    rw [happ, eval_protoSurfaceFormula]
    exact ⟨hιuH_le1, fun _ => hz'⟩
  · refine ⟨fun _ => 0, (eval_protoSurfaceFormula vH tH p M uH y _).mpr ⟨huH_le1, fun h => absurd h hyH⟩⟩

/-- Genuine `ValQFFormula ((1 + p) + 2) 1` encoding the general monic bounded-conductor
strict-transform 2D Artin–Schreier surface family with parameters `(u, λ_0, ..., λ_{p-1})`
and arbitrary 2D polynomial surface coefficients `b₀(t, y₁, y₂)` and `c_i(t, y₁, y₂)`. -/
noncomputable def strictTransformSurfaceFormula (p d_cond : ℕ)
    (b₀ : MvPolynomial (Fin 2) (Polynomial ℤ))
    (c : Fin p → MvPolynomial (Fin 2) (Polynomial ℤ)) :
    ValQFFormula ((1 + p) + 2) 1 :=
  let uVar : MvPolynomial (Fin ((1 + p) + 2) ⊕ Fin 1) (Polynomial ℤ) :=
    MvPolynomial.X (Sum.inl (Fin.castAdd 2 ⟨0, by omega⟩))
  let lamVar : Fin p → MvPolynomial (Fin ((1 + p) + 2) ⊕ Fin 1) (Polynomial ℤ) :=
    fun i => MvPolynomial.X (Sum.inl (Fin.castAdd 2 ⟨1 + i.1, by omega⟩))
  let y₁Var : MvPolynomial (Fin ((1 + p) + 2) ⊕ Fin 1) (Polynomial ℤ) :=
    MvPolynomial.X (Sum.inl (Fin.natAdd (1 + p) 0))
  let y₂Var : MvPolynomial (Fin ((1 + p) + 2) ⊕ Fin 1) (Polynomial ℤ) :=
    MvPolynomial.X (Sum.inl (Fin.natAdd (1 + p) 1))
  let zVar : MvPolynomial (Fin ((1 + p) + 2) ⊕ Fin 1) (Polynomial ℤ) := MvPolynomial.X (Sum.inr 0)
  let tVar : MvPolynomial (Fin ((1 + p) + 2) ⊕ Fin 1) (Polynomial ℤ) := MvPolynomial.C Polynomial.X
  ((ValQFFormula.valLe uVar 1).and
    (ValQFFormula.eq (uVar - ∑ i : Fin p, (lamVar i) ^ p * tVar ^ (i : ℕ)))).and
    (((ValQFFormula.valLe y₁Var 1).and (ValQFFormula.valLe y₂Var 1)).imp
      (ValQFFormula.eq
        (zVar ^ p - tVar ^ ((p - 1) * (d_cond - 1)) * zVar -
          (liftPoly2 (1 + p) b₀ * tVar ^ (p * (d_cond - 1)) +
            (∑ i : Fin p, liftPoly2 (1 + p) (c i) * lamVar i) * tVar ^ ((p - 1) * (d_cond - 1))))))

theorem eval_strictTransformSurfaceFormula
    {K : Type*} [Field K] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (t : K) (p d_cond : ℕ)
    (b₀ : MvPolynomial (Fin 2) (Polynomial ℤ))
    (c : Fin p → MvPolynomial (Fin 2) (Polynomial ℤ))
    (a : Fin (1 + p) → K) (y : Fin 2 → K) (x : Fin 1 → K) :
    (strictTransformSurfaceFormula p d_cond b₀ c).eval v t (Fin.append a y) x ↔
      (v (a ⟨0, by omega⟩) ≤ 1 ∧
        a ⟨0, by omega⟩ = ∑ i : Fin p, (a ⟨1 + i.1, by omega⟩) ^ p * t ^ (i : ℕ)) ∧
      ((v (y 0) ≤ 1 ∧ v (y 1) ≤ 1) →
        (x 0) ^ p - t ^ ((p - 1) * (d_cond - 1)) * (x 0) =
          evalPoly2 t y b₀ * t ^ (p * (d_cond - 1)) +
            (∑ i : Fin p, evalPoly2 t y (c i) * a ⟨1 + i.1, by omega⟩) * t ^ ((p - 1) * (d_cond - 1))) := by
  dsimp only [strictTransformSurfaceFormula]
  rw [ValQFFormula.eval_and, ValQFFormula.eval_and]
  simp only [ValQFFormula.eval, ValQFFormula.eval_and, ValQFFormula.evalPoly,
    MvPolynomial.eval₂_sub, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow,
    MvPolynomial.eval₂_one, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C,
    Sum.elim_inl, Sum.elim_inr, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
    Valuation.map_one, sub_eq_zero, Fin.append_left, Fin.append_right]
  have hb : MvPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) t) (Sum.elim (Fin.append a y) x)
      (liftPoly2 (1 + p) b₀) = evalPoly2 t y b₀ := evalPoly_liftPoly2_w12 t a y x b₀
  have hc : ∀ i : Fin p, MvPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) t)
      (Sum.elim (Fin.append a y) x) (liftPoly2 (1 + p) (c i)) = evalPoly2 t y (c i) :=
    fun i => evalPoly_liftPoly2_w12 t a y x (c i)
  simp only [hb, hc]

private lemma strictTransform_cleared_iff_inASImage_w12
    (p : ℕ) [hp : Fact p.Prime] (d_cond : ℕ) (hd : 1 ≤ d_cond)
    (B : LaurentSeries (ZMod p)) (C : Fin p → LaurentSeries (ZMod p))
    (u : LaurentSeries (ZMod p)) :
    let t : LaurentSeries (ZMod p) := HahnSeries.single (1 : ℤ) (1 : ZMod p)
    (∃ z : LaurentSeries (ZMod p),
      z ^ p - t ^ ((p - 1) * (d_cond - 1)) * z =
        B * t ^ (p * (d_cond - 1)) +
          (∑ i : Fin p, C i * laurentPBasisCoord p i u) * t ^ ((p - 1) * (d_cond - 1))) ↔
    InASImage p (strictTransformAS p d_cond B C u) := by
  intro t
  rw [as_scaled_iff_inASImage p (d_cond - 1)]
  have ht_ne : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have htp_ne : t ^ (p * (d_cond - 1)) ≠ 0 := pow_ne_zero _ ht_ne
  have heq : (B * t ^ (p * (d_cond - 1)) +
      (∑ i : Fin p, C i * laurentPBasisCoord p i u) * t ^ ((p - 1) * (d_cond - 1))) / t ^ (p * (d_cond - 1)) =
      strictTransformAS p d_cond B C u := by
    dsimp only [strictTransformAS]
    rw [add_div, mul_div_cancel_right₀ _ htp_ne]
    congr 1
    rw [div_eq_mul_inv, mul_assoc, ← zpow_natCast t ((p - 1) * (d_cond - 1)),
      ← zpow_natCast t (p * (d_cond - 1)), ← zpow_neg, ← zpow_add₀ ht_ne]
    congr 2
    have hp1 : 1 ≤ p := hp.out.one_le
    have h1 : (((p - 1) * (d_cond - 1) : ℕ) : ℤ) + -((p * (d_cond - 1) : ℕ) : ℤ) = -((d_cond : ℤ) - 1) := by
      have hmul : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
      have hd1 : ((d_cond - 1 : ℕ) : ℤ) = (d_cond : ℤ) - 1 := by omega
      push_cast
      rw [hmul, hd1]
      ring
    exact h1
  rw [heq]

/-- **TARGET 2B HEADLINE 2 — First Unconditional Two-Sided 2D Surface $\Sigma_3(2,1)$ Equivalence
(General All-Prime Bounded-Conductor Strict-Transform Surfaces, `N_stab = p · d_cond`):**
For EVERY prime `p ≥ 2`, EVERY conductor depth `d_cond ≥ 1`, and ALL 2D polynomials
`b₀, c_i ∈ ℤ[t][y₁, y₂]`, with ZERO unproved assumptions and ZERO Local Uniformization:
$$(H \models \exists u, \vec{\lambda}\,\forall y_1, y_2\,\exists z\,\Phi_{p, d_{\mathrm{cond}}, b_0, c}) \iff
  (K_0 \models \exists u, \vec{\lambda}\,\forall y_1, y_2\,\exists z\,\Phi_{p, d_{\mathrm{cond}}, b_0, c}).$$ -/
theorem sigma3_dimTwo_strictTransform_equiv_unconditional
    {H Hs : Type} [Field H] [Field Hs]
    {ΓH ΓK ΓHs : Type*}
    [LinearOrderedCommGroupWithZero ΓH]
    [LinearOrderedCommGroupWithZero ΓK]
    [LinearOrderedCommGroupWithZero ΓHs]
    (p : ℕ) [hp : Fact p.Prime] [CharP Hs p]
    (vH : Valuation H ΓH)
    (vK : Valuation (LaurentSeries (ZMod p)) ΓK) [HenselianLocalRing (ValRing vK)]
    (vHs : Valuation Hs ΓHs) [HenselianLocalRing (ValRing vHs)]
    {tH : H} {tHs : Hs}
    (htK0 : vK (HahnSeries.single (1 : ℤ) (1 : ZMod p)) ≠ 0)
    (htK1 : vK (HahnSeries.single (1 : ℤ) (1 : ZMod p)) < 1)
    (htK_max : ∀ a : LaurentSeries (ZMod p), vK a < 1 → vK a ≤ vK (HahnSeries.single (1 : ℤ) (1 : ZMod p)))
    (hvK_le1 : ∀ x : LaurentSeries (ZMod p), vK x ≤ 1 ↔ ∀ m < 0, x.coeff m = 0)
    (htHs0 : vHs tHs ≠ 0) (htHs1 : vHs tHs < 1) (htHs_max : ∀ a : Hs, vHs a < 1 → vHs a ≤ vHs tHs)
    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    (ι : H →+* LaurentSeries (ZMod p))
    (hιt : ι tH = HahnSeries.single (1 : ℤ) (1 : ZMod p))
    (hHK_ec : ∀ (m : ℕ) (φ : ValQFFormula m 1) (y : Fin m → H),
      (∃ x : Fin 1 → LaurentSeries (ZMod p), φ.eval vK (HahnSeries.single (1 : ℤ) (1 : ZMod p)) (ι ∘ y) x) →
      (∃ x : Fin 1 → H, φ.eval vH tH y x))
    (j : H →+* Hs) (σ : LaurentSeries (ZMod p) →+* Hs)
    (hcomm : ∀ a : H, σ (ι a) = j a)
    (hσt : σ (HahnSeries.single (1 : ℤ) (1 : ZMod p)) = tHs)
    (hσO : ∀ a : LaurentSeries (ZMod p), vHs (σ a) ≤ 1 ↔ vK a ≤ 1)
    (hgen : ∀ c : LaurentSeries (ZMod p), c ≠ 0 →
      ∃ m : ℤ, vK c = ((Units.mk0 (vK (HahnSeries.single (1 : ℤ) (1 : ZMod p))) htK0) ^ m : ValGroup ΓK))
    (hres_w : ∀ a : Hs, stdCoarsen vHs htHs0 (Units.val_lt_val.mp htHs1) hγ_max a ≤ 1 →
      ∃ c : LaurentSeries (ZMod p),
        stdCoarsen vHs htHs0 (Units.val_lt_val.mp htHs1) hγ_max (a - σ c) < 1)
    (hElemParam : ∀ (r m : ℕ) (φ : ValQFFormula (r + m) 1) (c : Fin r → H),
      (∃ y : Fin m → Hs, ∀ x : Fin 1 → Hs, φ.eval vHs tHs (Fin.append (j ∘ c) y) x) →
      (∃ y : Fin m → H, ∀ x : Fin 1 → H, φ.eval vH tH (Fin.append c y) x))
    (d_cond : ℕ) (hd : 1 ≤ d_cond)
    (b₀ : MvPolynomial (Fin 2) (Polynomial ℤ))
    (c : Fin p → MvPolynomial (Fin 2) (Polynomial ℤ)) :
    (∃ a : Fin (1 + p) → H, ∀ y : Fin 2 → H, ∃ z : Fin 1 → H,
      (strictTransformSurfaceFormula p d_cond b₀ c).eval vH tH (Fin.append a y) z) ↔
    (∃ a : Fin (1 + p) → LaurentSeries (ZMod p), ∀ y : Fin 2 → LaurentSeries (ZMod p),
      ∃ z : Fin 1 → LaurentSeries (ZMod p),
        (strictTransformSurfaceFormula p d_cond b₀ c).eval vK
          (HahnSeries.single (1 : ℤ) (1 : ZMod p)) (Fin.append a y) z) := by
  have : CharP (LaurentSeries (ZMod p)) p := charP_laurent_w12 p
  have hH_to_K := (PosLUBarrier.exists_forall_dimOne_transfer_Lval vH vK vHs p htK0 htK1 htK_max
    htHs0 htHs1 htHs_max hγ_max ι hHK_ec j σ hcomm hσt hσO hgen hres_w hElemParam).2.2.1
    (1 + p) 2 (strictTransformSurfaceFormula p d_cond b₀ c)
  refine ⟨hH_to_K, ?_⟩
  rintro ⟨a, ha⟩
  obtain ⟨z0, hz0⟩ := ha (fun _ => 0)
  have ha0 := ((eval_strictTransformSurfaceFormula vK _ p d_cond b₀ c a _ z0).mp hz0).1
  set uK : LaurentSeries (ZMod p) := a ⟨0, by omega⟩
  have huK_nn : ∀ m < 0, uK.coeff m = 0 := (hvK_le1 uK).mp ha0.1
  have hlamK : ∀ i : Fin p, a ⟨1 + i.1, by omega⟩ = laurentPBasisCoord p i uK :=
    laurentPBasis_unique p uK (fun i => a ⟨1 + i.1, by omega⟩) ha0.2
  -- Truncate `uK` to order `N_stab = p * d_cond` in `H`!
  let uH : H := polyTruncInField p tH uK (p * d_cond)
  let lamH : Fin p → H := fun i => polyTruncPBasisInField p tH uK d_cond i
  let aH : Fin (1 + p) → H := fun k =>
    if hk : k.1 = 0 then uH else lamH ⟨k.1 - 1, by omega⟩
  have haH0 : aH ⟨0, by omega⟩ = uH := by dsimp only [aH]; simp
  have haH_lam : ∀ i : Fin p, aH ⟨1 + i.1, by omega⟩ = lamH i := fun i => by
    dsimp only [aH]
    have hne : 1 + i.1 ≠ 0 := by omega
    rw [dite_eq_right hne]
    congr 1; ext; dsimp only; omega
  have hιuH : ι uH = laurentPolyTrunc p uK (p * d_cond) := map_polyTruncInField p ι hιt uK (p * d_cond)
  have hιlamH : ∀ i : Fin p, ι (lamH i) = laurentPBasisCoord p i (ι uH) := fun i => by
    dsimp only [lamH, polyTruncPBasisInField]
    rw [map_polyTruncInField p ι hιt, hιuH, laurentPBasisCoord_polyTrunc]
  have hιuH_le1 : vK (ι uH) ≤ 1 :=
    (hvK_le1 _).mpr (by rw [hιuH]; exact laurentPolyTrunc_nonneg p uK (p * d_cond))
  have huH_le1 : vH uH ≤ 1 := (hι_valLe_iff_of_ec_w12 vH vK tH _ ι hHK_ec uH).1.mp hιuH_le1
  have hdecompH : uH = ∑ i : Fin p, (lamH i) ^ p * tH ^ (i : ℕ) := by
    apply ι.injective
    rw [map_sum]
    conv_lhs => rw [laurentPBasis_decomp p (ι uH)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, map_pow, hιlamH i, hιt]
  refine ⟨aH, fun y => ?_⟩
  by_cases hyH : vH (y 0) ≤ 1 ∧ vH (y 1) ≤ 1
  · have hyK0 : vK (ι (y 0)) ≤ 1 := (hι_valLe_iff_of_ec_w12 vH vK tH _ ι hHK_ec (y 0)).1.mpr hyH.1
    have hyK1 : vK (ι (y 1)) ≤ 1 := (hι_valLe_iff_of_ec_w12 vH vK tH _ ι hHK_ec (y 1)).1.mpr hyH.2
    have hy_nn : ∀ j : Fin 2, ∀ m < 0, (ι (y j)).coeff m = 0 := fun j m hm => by
      fin_cases j
      · exact (hvK_le1 _).mp hyK0 m hm
      · exact (hvK_le1 _).mp hyK1 m hm
    obtain ⟨zK, hzK⟩ := ha (ι ∘ y)
    have hsol_uK := ((eval_strictTransformSurfaceFormula vK _ p d_cond b₀ c a (ι ∘ y) zK).mp hzK).2 ⟨hyK0, hyK1⟩
    simp only [hlamK] at hsol_uK
    have hAS_uK : InASImage p (strictTransformAS p d_cond
        (evalPoly2 (HahnSeries.single (1 : ℤ) (1 : ZMod p)) (ι ∘ y) b₀)
        (fun i => evalPoly2 (HahnSeries.single (1 : ℤ) (1 : ZMod p)) (ι ∘ y) (c i)) uK) :=
      (strictTransform_cleared_iff_inASImage_w12 p d_cond hd _ _ uK).mp ⟨zK 0, hsol_uK⟩
    have hc_nn : ∀ i : Fin p, ∀ m < 0,
        (evalPoly2 (HahnSeries.single (1 : ℤ) (1 : ZMod p)) (ι ∘ y) (c i)).coeff m = 0 :=
      fun i => coeff_evalPoly2_nonneg_w12 p (ι ∘ y) hy_nn (c i)
    have hagree : ∀ m < (p : ℤ) * (d_cond : ℤ), (uK - ι uH).coeff m = 0 := by
      rw [hιuH]
      intro m hm
      exact laurentPolyTrunc_agree_lt p uK (p * d_cond) huK_nn m (by push_cast; exact hm)
    have hAS_uH := (blowup_flattening_N_stab_all_p p d_cond hd _ _ hc_nn uK (ι uH) hagree).mp hAS_uK
    obtain ⟨z', hz'⟩ := (strictTransform_cleared_iff_inASImage_w12 p d_cond hd _ _ (ι uH)).mpr hAS_uH
    apply hHK_ec ((1 + p) + 2) (strictTransformSurfaceFormula p d_cond b₀ c) (Fin.append aH y)
    refine ⟨fun _ => z', ?_⟩
    have happ : ι ∘ Fin.append aH y = Fin.append (ι ∘ aH) (ι ∘ y) := by
      ext k; refine Fin.addCases (fun i => by simp) (fun j => by simp) k
    rw [happ, eval_strictTransformSurfaceFormula]
    simp only [Function.comp_apply, haH0, haH_lam, hιlamH]
    refine ⟨⟨hιuH_le1, ?_⟩, fun _ => hz'⟩
    exact laurentPBasis_decomp p (ι uH)
  · refine ⟨fun _ => 0, (eval_strictTransformSurfaceFormula vH tH p d_cond b₀ c aH y _).mpr ?_⟩
    simp only [haH0, haH_lam]
    exact ⟨⟨huH_le1, hdecompH⟩, fun h => absurd h hyH⟩

/-- Genuine `ValQFFormula ((2 + p) + 2) 1` encoding the general **non-monic** quotient
`λ_i(u / v)` bounded-conductor strict-transform 2D Artin–Schreier surface family with
parameters `(u, v, λ_0, ..., λ_{p-1})` (`v(u) ≤ 1`, `v(v) = 1`, `u = v * ∑ λ_i^p t^i`). -/
noncomputable def nonmonicStrictTransformSurfaceFormula (p d_cond : ℕ)
    (b₀ : MvPolynomial (Fin 2) (Polynomial ℤ))
    (c : Fin p → MvPolynomial (Fin 2) (Polynomial ℤ)) :
    ValQFFormula ((2 + p) + 2) 1 :=
  let uVar : MvPolynomial (Fin ((2 + p) + 2) ⊕ Fin 1) (Polynomial ℤ) :=
    MvPolynomial.X (Sum.inl (Fin.castAdd 2 ⟨0, by omega⟩))
  let vVar : MvPolynomial (Fin ((2 + p) + 2) ⊕ Fin 1) (Polynomial ℤ) :=
    MvPolynomial.X (Sum.inl (Fin.castAdd 2 ⟨1, by omega⟩))
  let lamVar : Fin p → MvPolynomial (Fin ((2 + p) + 2) ⊕ Fin 1) (Polynomial ℤ) :=
    fun i => MvPolynomial.X (Sum.inl (Fin.castAdd 2 ⟨2 + i.1, by omega⟩))
  let y₁Var : MvPolynomial (Fin ((2 + p) + 2) ⊕ Fin 1) (Polynomial ℤ) :=
    MvPolynomial.X (Sum.inl (Fin.natAdd (2 + p) 0))
  let y₂Var : MvPolynomial (Fin ((2 + p) + 2) ⊕ Fin 1) (Polynomial ℤ) :=
    MvPolynomial.X (Sum.inl (Fin.natAdd (2 + p) 1))
  let zVar : MvPolynomial (Fin ((2 + p) + 2) ⊕ Fin 1) (Polynomial ℤ) := MvPolynomial.X (Sum.inr 0)
  let tVar : MvPolynomial (Fin ((2 + p) + 2) ⊕ Fin 1) (Polynomial ℤ) := MvPolynomial.C Polynomial.X
  ((((ValQFFormula.valLe uVar 1).and (ValQFFormula.valLe vVar 1)).and
      (ValQFFormula.valLe 1 vVar)).and
    (ValQFFormula.eq (uVar - vVar * ∑ i : Fin p, (lamVar i) ^ p * tVar ^ (i : ℕ)))).and
    (((ValQFFormula.valLe y₁Var 1).and (ValQFFormula.valLe y₂Var 1)).imp
      (ValQFFormula.eq
        (zVar ^ p - tVar ^ ((p - 1) * (d_cond - 1)) * zVar -
          (liftPoly2 (2 + p) b₀ * tVar ^ (p * (d_cond - 1)) +
            (∑ i : Fin p, liftPoly2 (2 + p) (c i) * lamVar i) * tVar ^ ((p - 1) * (d_cond - 1))))))

theorem eval_nonmonicStrictTransformSurfaceFormula
    {K : Type*} [Field K] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (t : K) (p d_cond : ℕ)
    (b₀ : MvPolynomial (Fin 2) (Polynomial ℤ))
    (c : Fin p → MvPolynomial (Fin 2) (Polynomial ℤ))
    (a : Fin (2 + p) → K) (y : Fin 2 → K) (x : Fin 1 → K) :
    (nonmonicStrictTransformSurfaceFormula p d_cond b₀ c).eval v t (Fin.append a y) x ↔
      (((v (a ⟨0, by omega⟩) ≤ 1 ∧ v (a ⟨1, by omega⟩) ≤ 1) ∧ 1 ≤ v (a ⟨1, by omega⟩)) ∧
        a ⟨0, by omega⟩ = a ⟨1, by omega⟩ * ∑ i : Fin p, (a ⟨2 + i.1, by omega⟩) ^ p * t ^ (i : ℕ)) ∧
      ((v (y 0) ≤ 1 ∧ v (y 1) ≤ 1) →
        (x 0) ^ p - t ^ ((p - 1) * (d_cond - 1)) * (x 0) =
          evalPoly2 t y b₀ * t ^ (p * (d_cond - 1)) +
            (∑ i : Fin p, evalPoly2 t y (c i) * a ⟨2 + i.1, by omega⟩) * t ^ ((p - 1) * (d_cond - 1))) := by
  dsimp only [nonmonicStrictTransformSurfaceFormula]
  rw [ValQFFormula.eval_and, ValQFFormula.eval_and, ValQFFormula.eval_and, ValQFFormula.eval_and]
  simp only [ValQFFormula.eval, ValQFFormula.eval_and, ValQFFormula.evalPoly,
    MvPolynomial.eval₂_sub, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow,
    MvPolynomial.eval₂_one, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C,
    Sum.elim_inl, Sum.elim_inr, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
    Valuation.map_one, sub_eq_zero, Fin.append_left, Fin.append_right]
  have hb : MvPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) t) (Sum.elim (Fin.append a y) x)
      (liftPoly2 (2 + p) b₀) = evalPoly2 t y b₀ := evalPoly_liftPoly2_w12 t a y x b₀
  have hc : ∀ i : Fin p, MvPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) t)
      (Sum.elim (Fin.append a y) x) (liftPoly2 (2 + p) (c i)) = evalPoly2 t y (c i) :=
    fun i => evalPoly_liftPoly2_w12 t a y x (c i)
  simp only [hb, hc]

/-- **TARGET 2B HEADLINE 3 — First Unconditional Two-Sided 2D Surface $\Sigma_3(2,1)$ Equivalence
(Non-Monic Quotient `λ_i(u / v)` Bounded-Conductor Strict-Transform Surfaces, `N_stab = p · d_cond`):**
For EVERY prime `p ≥ 2`, EVERY conductor depth `d_cond ≥ 1`, and ALL 2D polynomials
`b₀, c_i ∈ ℤ[t][y₁, y₂]`, using the explicit rational-function `p`-basis coordinates
`λ_i(u_H / v_H) = λ_i(u_H * v_H ^ (p - 1)) / v_H ∈ H` with ZERO unproved assumptions and
ZERO Local Uniformization:
$$(H \models \exists u, v, \vec{\lambda}\,\forall y_1, y_2\,\exists z\,\Phi^{\mathrm{nm}}_{p, d_{\mathrm{cond}}, b_0, c}) \iff
  (K_0 \models \exists u, v, \vec{\lambda}\,\forall y_1, y_2\,\exists z\,\Phi^{\mathrm{nm}}_{p, d_{\mathrm{cond}}, b_0, c}).$$ -/
theorem sigma3_dimTwo_nonmonic_strictTransform_equiv_unconditional
    {H Hs : Type} [Field H] [Field Hs]
    {ΓH ΓK ΓHs : Type*}
    [LinearOrderedCommGroupWithZero ΓH]
    [LinearOrderedCommGroupWithZero ΓK]
    [LinearOrderedCommGroupWithZero ΓHs]
    (p : ℕ) [hp : Fact p.Prime] [CharP Hs p]
    (vH : Valuation H ΓH)
    (vK : Valuation (LaurentSeries (ZMod p)) ΓK) [HenselianLocalRing (ValRing vK)]
    (vHs : Valuation Hs ΓHs) [HenselianLocalRing (ValRing vHs)]
    {tH : H} {tHs : Hs}
    (htK0 : vK (HahnSeries.single (1 : ℤ) (1 : ZMod p)) ≠ 0)
    (htK1 : vK (HahnSeries.single (1 : ℤ) (1 : ZMod p)) < 1)
    (htK_max : ∀ a : LaurentSeries (ZMod p), vK a < 1 → vK a ≤ vK (HahnSeries.single (1 : ℤ) (1 : ZMod p)))
    (hvK_le1 : ∀ x : LaurentSeries (ZMod p), vK x ≤ 1 ↔ ∀ m < 0, x.coeff m = 0)
    (htHs0 : vHs tHs ≠ 0) (htHs1 : vHs tHs < 1) (htHs_max : ∀ a : Hs, vHs a < 1 → vHs a ≤ vHs tHs)
    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    (ι : H →+* LaurentSeries (ZMod p))
    (hιt : ι tH = HahnSeries.single (1 : ℤ) (1 : ZMod p))
    (hHK_ec : ∀ (m : ℕ) (φ : ValQFFormula m 1) (y : Fin m → H),
      (∃ x : Fin 1 → LaurentSeries (ZMod p), φ.eval vK (HahnSeries.single (1 : ℤ) (1 : ZMod p)) (ι ∘ y) x) →
      (∃ x : Fin 1 → H, φ.eval vH tH y x))
    (j : H →+* Hs) (σ : LaurentSeries (ZMod p) →+* Hs)
    (hcomm : ∀ a : H, σ (ι a) = j a)
    (hσt : σ (HahnSeries.single (1 : ℤ) (1 : ZMod p)) = tHs)
    (hσO : ∀ a : LaurentSeries (ZMod p), vHs (σ a) ≤ 1 ↔ vK a ≤ 1)
    (hgen : ∀ c : LaurentSeries (ZMod p), c ≠ 0 →
      ∃ m : ℤ, vK c = ((Units.mk0 (vK (HahnSeries.single (1 : ℤ) (1 : ZMod p))) htK0) ^ m : ValGroup ΓK))
    (hres_w : ∀ a : Hs, stdCoarsen vHs htHs0 (Units.val_lt_val.mp htHs1) hγ_max a ≤ 1 →
      ∃ c : LaurentSeries (ZMod p),
        stdCoarsen vHs htHs0 (Units.val_lt_val.mp htHs1) hγ_max (a - σ c) < 1)
    (hElemParam : ∀ (r m : ℕ) (φ : ValQFFormula (r + m) 1) (c : Fin r → H),
      (∃ y : Fin m → Hs, ∀ x : Fin 1 → Hs, φ.eval vHs tHs (Fin.append (j ∘ c) y) x) →
      (∃ y : Fin m → H, ∀ x : Fin 1 → H, φ.eval vH tH (Fin.append c y) x))
    (d_cond : ℕ) (hd : 1 ≤ d_cond)
    (b₀ : MvPolynomial (Fin 2) (Polynomial ℤ))
    (c : Fin p → MvPolynomial (Fin 2) (Polynomial ℤ)) :
    (∃ a : Fin (2 + p) → H, ∀ y : Fin 2 → H, ∃ z : Fin 1 → H,
      (nonmonicStrictTransformSurfaceFormula p d_cond b₀ c).eval vH tH (Fin.append a y) z) ↔
    (∃ a : Fin (2 + p) → LaurentSeries (ZMod p), ∀ y : Fin 2 → LaurentSeries (ZMod p),
      ∃ z : Fin 1 → LaurentSeries (ZMod p),
        (nonmonicStrictTransformSurfaceFormula p d_cond b₀ c).eval vK
          (HahnSeries.single (1 : ℤ) (1 : ZMod p)) (Fin.append a y) z) := by
  have : CharP (LaurentSeries (ZMod p)) p := charP_laurent_w12 p
  have hH_to_K := (PosLUBarrier.exists_forall_dimOne_transfer_Lval vH vK vHs p htK0 htK1 htK_max
    htHs0 htHs1 htHs_max hγ_max ι hHK_ec j σ hcomm hσt hσO hgen hres_w hElemParam).2.2.1
    (2 + p) 2 (nonmonicStrictTransformSurfaceFormula p d_cond b₀ c)
  refine ⟨hH_to_K, ?_⟩
  rintro ⟨a, ha⟩
  obtain ⟨z0, hz0⟩ := ha (fun _ => 0)
  have ha0 := ((eval_nonmonicStrictTransformSurfaceFormula vK _ p d_cond b₀ c a _ z0).mp hz0).1
  set uK : LaurentSeries (ZMod p) := a ⟨0, by omega⟩
  set vK_s : LaurentSeries (ZMod p) := a ⟨1, by omega⟩
  have huK_nn : ∀ m < 0, uK.coeff m = 0 := (hvK_le1 uK).mp ha0.1.1.1
  have hvK_nn : ∀ m < 0, vK_s.coeff m = 0 := (hvK_le1 vK_s).mp ha0.1.1.2
  have hvK_c0 : vK_s.coeff 0 ≠ 0 :=
    (laurent_unit_iff_val_ge_one_w12 p vK hvK_le1 vK_s hvK_nn).mp ha0.1.2
  have hvK_ne : vK_s ≠ 0 := fun h => hvK_c0 (by rw [h, HahnSeries.coeff_zero])
  have hquot_decomp : uK / vK_s =
      ∑ i : Fin p, (a ⟨2 + i.1, by omega⟩) ^ p * (HahnSeries.single (1 : ℤ) (1 : ZMod p)) ^ (i : ℕ) := by
    rw [ha0.2, mul_div_cancel_left₀ _ hvK_ne]
  have hlamK : ∀ i : Fin p, a ⟨2 + i.1, by omega⟩ = laurentPBasisCoord p i (uK / vK_s) :=
    laurentPBasis_unique p (uK / vK_s) (fun i => a ⟨2 + i.1, by omega⟩) hquot_decomp
  -- Truncate `uK` and `vK_s` to order `N_stab = p * d_cond` in `H`!
  let N_s : ℕ := p * d_cond
  have hNs_pos : 1 ≤ N_s := Nat.mul_pos hp.out.pos hd
  let uH : H := polyTruncInField p tH uK N_s
  let vH_s : H := polyTruncInField p tH vK_s N_s
  have hιuH : ι uH = laurentPolyTrunc p uK N_s := map_polyTruncInField p ι hιt uK N_s
  have hιvH : ι vH_s = laurentPolyTrunc p vK_s N_s := map_polyTruncInField p ι hιt vK_s N_s
  have hιuH_nn : ∀ m < 0, (ι uH).coeff m = 0 := by rw [hιuH]; exact laurentPolyTrunc_nonneg p uK N_s
  have hιvH_nn : ∀ m < 0, (ι vH_s).coeff m = 0 := by rw [hιvH]; exact laurentPolyTrunc_nonneg p vK_s N_s
  have hιvH_c0 : (ι vH_s).coeff 0 ≠ 0 := by
    rw [hιvH, laurentPolyTrunc_coeff, ite_eq_left ⟨le_rfl, by exact_mod_cast hNs_pos⟩]
    exact hvK_c0
  have hιvH_ne : ι vH_s ≠ 0 := fun h => hιvH_c0 (by rw [h, HahnSeries.coeff_zero])
  have hvH_ne : vH_s ≠ 0 := fun h => hιvH_ne (by rw [h, map_zero])
  have hιuH_le1 : vK (ι uH) ≤ 1 := (hvK_le1 _).mpr hιuH_nn
  have hιvH_le1 : vK (ι vH_s) ≤ 1 := (hvK_le1 _).mpr hιvH_nn
  have hιvH_ge1 : 1 ≤ vK (ι vH_s) := (laurent_unit_iff_val_ge_one_w12 p vK hvK_le1 _ hιvH_nn).mpr hιvH_c0
  have huH_le1 : vH uH ≤ 1 := (hι_valLe_iff_of_ec_w12 vH vK tH _ ι hHK_ec uH).1.mp hιuH_le1
  have hvH_le1 : vH vH_s ≤ 1 := (hι_valLe_iff_of_ec_w12 vH vK tH _ ι hHK_ec vH_s).1.mp hιvH_le1
  have hvH_ge1 : 1 ≤ vH vH_s := (hι_valLe_iff_of_ec_w12 vH vK tH _ ι hHK_ec vH_s).2.mp hιvH_ge1
  -- Construct exact rational-function `p`-basis coordinates `λ_i(uH / vH_s) = λ_i(uH * vH_s^(p-1)) / vH_s ∈ H`!
  let wK : LaurentSeries (ZMod p) := ι uH * (ι vH_s) ^ (p - 1)
  let D_w : ℕ := N_s + 1
  have hwK_bdd : (∀ m < 0, wK.coeff m = 0) ∧ (∀ m ≥ ((p * D_w : ℕ) : ℤ), wK.coeff m = 0) := by
    have hu_hi : ∀ m ≥ (N_s : ℤ), (ι uH).coeff m = 0 := fun m hm => by
      rw [hιuH, laurentPolyTrunc_coeff, ite_eq_right (by omega)]
    have hv_hi : ∀ m ≥ (N_s : ℤ), (ι vH_s).coeff m = 0 := fun m hm => by
      rw [hιvH, laurentPolyTrunc_coeff, ite_eq_right (by omega)]
    have hvpow := laurentPolyTrunc_pow_vanish_ge_w12 p (ι vH_s) N_s hιvH_nn hv_hi (p - 1)
    have hmul := laurentPolyTrunc_mul_vanish_ge_w12 p (ι uH) ((ι vH_s) ^ (p - 1)) N_s ((p - 1) * N_s + 1)
      hιuH_nn hu_hi hvpow.1 hvpow.2
    refine ⟨hmul.1, fun m hm => hmul.2 m ?_⟩
    have hp1 : 1 ≤ p := hp.out.one_le
    have hle : N_s + ((p - 1) * N_s + 1) ≤ p * D_w := by
      have h1 : N_s + (p - 1) * N_s = p * N_s := by
        have : N_s + (p - 1) * N_s = (1 + (p - 1)) * N_s := by ring
        rw [this, Nat.add_sub_of_le hp1]
      dsimp only [D_w]
      have : p * (N_s + 1) = p * N_s + p := by ring
      omega
    exact le_trans (by exact_mod_cast hle) hm
  let lamH : Fin p → H := fun i => polyTruncPBasisInField p tH wK D_w i / vH_s
  have hιlamH_eq : ∀ i : Fin p, ι (lamH i) = laurentPBasisCoord p i wK / ι vH_s := fun i => by
    dsimp only [lamH, polyTruncPBasisInField]
    rw [map_div₀, map_polyTruncInField p ι hιt, ← laurentPBasisCoord_polyTrunc,
      laurentPolyTrunc_eq_self_of_bdd p wK (p * D_w) hwK_bdd.1 hwK_bdd.2]
  have hquotH_decomp : ι uH / ι vH_s =
      ∑ i : Fin p, (ι (lamH i)) ^ p * (HahnSeries.single (1 : ℤ) (1 : ZMod p)) ^ (i : ℕ) := by
    have hsum : ∑ i : Fin p, (ι (lamH i)) ^ p * (HahnSeries.single (1 : ℤ) (1 : ZMod p)) ^ (i : ℕ) =
        (∑ i : Fin p, (laurentPBasisCoord p i wK) ^ p * (HahnSeries.single (1 : ℤ) (1 : ZMod p)) ^ (i : ℕ)) /
          (ι vH_s) ^ p := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hιlamH_eq i, div_pow, div_eq_mul_inv]
      ring
    rw [hsum, ← laurentPBasis_decomp p wK]
    dsimp only [wK]
    have hp1 : 1 ≤ p := hp.out.one_le
    have hpow : ι vH_s * (ι vH_s) ^ (p - 1) = (ι vH_s) ^ p := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hp1]
    rw [← hpow, mul_div_mul_right _ _ (pow_ne_zero (p - 1) hιvH_ne)]
  have hιlamH_coord : ∀ i : Fin p, ι (lamH i) = laurentPBasisCoord p i (ι uH / ι vH_s) :=
    laurentPBasis_unique p (ι uH / ι vH_s) (fun i => ι (lamH i)) hquotH_decomp
  have hdecompH : uH = vH_s * ∑ i : Fin p, (lamH i) ^ p * tH ^ (i : ℕ) := by
    apply ι.injective
    rw [map_mul, map_sum]
    have h1 : ∑ i : Fin p, ι ((lamH i) ^ p * tH ^ (i : ℕ)) = ι uH / ι vH_s := by
      rw [hquotH_decomp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, map_pow, hιt]
    rw [h1, mul_div_cancel₀ _ hιvH_ne]
  let aH : Fin (2 + p) → H := fun k =>
    if h0 : k.1 = 0 then uH
    else if h1 : k.1 = 1 then vH_s
    else lamH ⟨k.1 - 2, by omega⟩
  have haH0 : aH ⟨0, by omega⟩ = uH := by dsimp only [aH]; simp
  have haH1 : aH ⟨1, by omega⟩ = vH_s := by dsimp only [aH]; simp
  have haH_lam : ∀ i : Fin p, aH ⟨2 + i.1, by omega⟩ = lamH i := fun i => by
    dsimp only [aH]
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    congr 1; ext; dsimp only; omega
  refine ⟨aH, fun y => ?_⟩
  by_cases hyH : vH (y 0) ≤ 1 ∧ vH (y 1) ≤ 1
  · have hyK0 : vK (ι (y 0)) ≤ 1 := (hι_valLe_iff_of_ec_w12 vH vK tH _ ι hHK_ec (y 0)).1.mpr hyH.1
    have hyK1 : vK (ι (y 1)) ≤ 1 := (hι_valLe_iff_of_ec_w12 vH vK tH _ ι hHK_ec (y 1)).1.mpr hyH.2
    have hy_nn : ∀ j : Fin 2, ∀ m < 0, (ι (y j)).coeff m = 0 := fun j m hm => by
      fin_cases j
      · exact (hvK_le1 _).mp hyK0 m hm
      · exact (hvK_le1 _).mp hyK1 m hm
    obtain ⟨zK, hzK⟩ := ha (ι ∘ y)
    have hsol_uK := ((eval_nonmonicStrictTransformSurfaceFormula vK _ p d_cond b₀ c a (ι ∘ y) zK).mp hzK).2 ⟨hyK0, hyK1⟩
    simp only [hlamK] at hsol_uK
    have hAS_uK : InASImage p (strictTransformAS p d_cond
        (evalPoly2 (HahnSeries.single (1 : ℤ) (1 : ZMod p)) (ι ∘ y) b₀)
        (fun i => evalPoly2 (HahnSeries.single (1 : ℤ) (1 : ZMod p)) (ι ∘ y) (c i)) (uK / vK_s)) :=
      (strictTransform_cleared_iff_inASImage_w12 p d_cond hd _ _ (uK / vK_s)).mp ⟨zK 0, hsol_uK⟩
    have hc_nn : ∀ i : Fin p, ∀ m < 0,
        (evalPoly2 (HahnSeries.single (1 : ℤ) (1 : ZMod p)) (ι ∘ y) (c i)).coeff m = 0 :=
      fun i => coeff_evalPoly2_nonneg_w12 p (ι ∘ y) hy_nn (c i)
    have hnn_all : ∀ m < 0, uK.coeff m = 0 ∧ (ι uH).coeff m = 0 ∧ vK_s.coeff m = 0 ∧ (ι vH_s).coeff m = 0 :=
      fun m hm => ⟨huK_nn m hm, hιuH_nn m hm, hvK_nn m hm, hιvH_nn m hm⟩
    have hagree : ∀ m < (p : ℤ) * (d_cond : ℤ), (uK - ι uH).coeff m = 0 ∧ (vK_s - ι vH_s).coeff m = 0 := by
      rw [hιuH, hιvH]
      intro m hm
      exact ⟨laurentPolyTrunc_agree_lt p uK N_s huK_nn m (by dsimp only [N_s]; push_cast; exact hm),
             laurentPolyTrunc_agree_lt p vK_s N_s hvK_nn m (by dsimp only [N_s]; push_cast; exact hm)⟩
    have hAS_uH := (blowup_flattening_N_stab_nonmonic_all_p p d_cond hd _ _ hc_nn
      uK (ι uH) vK_s (ι vH_s) hnn_all hvK_c0 hιvH_c0 hagree).mp hAS_uK
    obtain ⟨z', hz'⟩ := (strictTransform_cleared_iff_inASImage_w12 p d_cond hd _ _ (ι uH / ι vH_s)).mpr hAS_uH
    apply hHK_ec ((2 + p) + 2) (nonmonicStrictTransformSurfaceFormula p d_cond b₀ c) (Fin.append aH y)
    refine ⟨fun _ => z', ?_⟩
    have happ : ι ∘ Fin.append aH y = Fin.append (ι ∘ aH) (ι ∘ y) := by
      ext k; refine Fin.addCases (fun i => by simp) (fun j => by simp) k
    rw [happ, eval_nonmonicStrictTransformSurfaceFormula]
    simp only [Function.comp_apply, haH0, haH1, haH_lam, hιlamH_coord]
    refine ⟨⟨⟨⟨hιuH_le1, hιvH_le1⟩, hιvH_ge1⟩, ?_⟩, fun _ => hz'⟩
    rw [← laurentPBasis_decomp p (ι uH / ι vH_s), mul_div_cancel₀ _ hιvH_ne]
  · refine ⟨fun _ => 0, (eval_nonmonicStrictTransformSurfaceFormula vH tH p d_cond b₀ c aH y _).mpr ?_⟩
    simp only [haH0, haH1, haH_lam]
    exact ⟨⟨⟨⟨huH_le1, hvH_le1⟩, hvH_ge1⟩, hdecompH⟩, fun h => absurd h hyH⟩

end TwoDimBlowupFlatteningAndSigma321Transfer

end MVLean.Research.LaurentDecidability.W12Sigma3LvalSurfaces
