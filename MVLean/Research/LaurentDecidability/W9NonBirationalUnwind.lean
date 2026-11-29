import MVLean.Research.LaurentDecidability.W8PopescuSmoothInd
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.HahnSeries.Valuation

/-!
# Wave 9 Pod 1 (`w9-nonbirational-unwind`): Non-Birational Defect Unwinding Inside `(H*, w)`, Refutation of Unconditional Relative Ind-Smoothness, & Popescu Néron-Desingularization Equivalence

This module formalizes Targets 1A and 1B of Wave 9 on Frontier C (Positive Pivot: exploiting
non-birational `H*`-embedding elbow room against the residual `d = 4` rank-1 algebraic char-`p`
defect wall), building directly on `W8PopescuSmoothInd.lean`, `W8Dim4WallReduction.lean`,
`W7Sigma3Abhyankar.lean`, `PosLUBarrier.lean`, and `FerociousAKE.lean`.

## Contents
- **Section 1 (`NonBirationalTransferEngine`):**
  1. `intermediateField_residue_preserving_of_ambient`: every non-birational overfield
     `F ⊆ M ⊆ H*` (of arbitrary, even infinite, transcendence degree) automatically preserves
     residue field `k_w(M) = K₀`.
  2. `nonbirational_cohen_Lval_transfer` & `nonbirational_overfield_indSmooth_Lval_transfer`:
     unconditional `L_{val}(t)`-existential transfer (all `d ≥ 1`, zero custom axioms) whenever
     `F = K₀(x̄, w̄)` embeds into SOME non-birational overfield `M ⊆ H*` admitting a Cohen
     `IterLaurent` embedding or Popescu ind-smooth subalgebra chart.
- **Section 2 (`EtaleASTowerPowerSeriesUnwinding`):**
  Constructive multivariable power-series Artin–Schreier lifting (`y_root = -∑ α^{p^n}`),
  `MvPowerSeries (Fin s) K₀ ↪ IterLaurent K₀ s`, standard-étale AS extension & unit-localization
  preservation of local power-series embeddings, rank-1 denominator clearance
  `(y^{p-1} - 1)^N z ∈ O_{E,w}[y]`, and the arbitrary-depth tower unwinding transfer theorem
  `nonbirational_as_tower_unwind_Lval_transfer`.
- **Section 3 (`ConcreteDefectUnwinding`):**
  1. Absolute `K₀`-unwinding of Kuhlmann AS defect `K₀(ε^{1/p^∞})(z)` (`π_N = v_N^p / (1 - v_N^{p-1})`)
     AND its transcendental perturbation `K₀(ε^{1/p^∞})(u)` into a 2D standard-étale `K₀`-algebra
     with unit Jacobian `∂_{π_N} H ≡ 1 (mod m_w)` for all primes `p ≥ 2` and all `N ≥ 1`.
  2. Purely inseparable defect unwinding in `K₀((ε))`, Mac Lane `p`-independence collapse of
     `p`-power polynomial equations, linear unwinding of `X^p = ε Y^p`, and **Selective `p`-Basis
     Unwinding** of bilinear pure-inseparable hypersurfaces `∑ X_k^p t₀^k + U V = 0` (`dreamer-bee-w9` `#77`).
  3. Divisible-value-group tame `m`-th root unwinding `x = c₀ σ^m` in `(H*, w)` (`p ∤ m`).
  4. **Coupled AS Chain Cascade vs. Single `℘^{k+1}`-Preimage Miracle** (`dreamer-bee-w9` `#77`):
     naive 1-step splitting cascades fresh defect into layer 1, whereas a single `(k+1)`-step
     preimage `u` unwinds all `k+1` layers simultaneously into `ValRing w`.
- **Section 4 (`StructuralObstructionsPartA` & `PopescuHahnCounterexample`):**
  1. **Obstruction O1 (`infinitesimal_splitting_reemerges_defect_in_residue`):** adjoining an
     infinitesimal splitting element `u = z - η` (`w(η) ≪ Γ_{E(z)}`) makes `E(u, z)/E(u)`
     standard-étale at the exact cost of re-embedding `E(z)/E` verbatim in `ResField(w₁|_{E(u)})`.
  2. **Obstruction O2 (Constructive Hahn-Series Refutation of Unconditional Relative Ind-Smoothness
     for Pure Transcendental Immediate Extensions — Refining Popescu `arXiv:2206.00472` Thm. 4 /
     `2507.06743` Thm. 14):**
     Using the explicit Liouville gap series `liouvilleGapSeries` (`helper-bee` `#69`), constructs
     `K = kuhlmannBase ⊂ K(u) = popescuTransField` inside `HahnSeries (ZInvPSubring p) K₀`, proves
     `K(u)/K` is trdeg-1 pure transcendental and immediate, proves `ε⁻¹ ∉ ℘(L)` for every
     valuation-dense overfield `L` (`K^h`, `K̂`), proves NO `V_K`-subalgebra `A ⊆ V_trans` containing
     `{y, X₁}` admits a `V_K`-homomorphism to ANY Henselian valuation ring `ValRing wL` with
     `ε⁻¹ ∉ ℘(L)`, and proves standard-smooth rel-dim-1 `V_K`-algebras DO lift to `ValRing wL`.
- **Section 5 (`PopescuNeronEquivalence`):**
  1. Exact 3-way `↔` Popescu Néron-desingularization meta-theorem
     (`sigma_ec_Lval_iff_ring_ec_iff_local_iterLaurent_factorizable`).
  2. Stubborn coupled defect CIs (`coupled_kuhlmann_ci_jacobian_rank_drop` and
     `cartier_coupled_ci_forces_pth_power`) shared with Pod 2 (`w9-defect-ci-separator`).
-/

namespace MVLean.Research.LaurentDecidability.W9NonBirationalUnwind

open MVLean.Algebra.ValuedFields
open MVLean.Research.MixedCharEI
open MVLean.Research.MixedCharEI.HigherRV
open MVLean.Research.LaurentDecidability.PerfectoidCoarsening
open MVLean.Research.LaurentDecidability.FerociousAKE
open MVLean.Research.LaurentDecidability.PosLUBarrier
open MVLean.Research.LaurentDecidability.W7Sigma3Abhyankar
open MVLean.Research.LaurentDecidability.W8Dim4WallReduction
open MVLean.Research.LaurentDecidability.W8PopescuSmoothInd

universe u v w

/-! ## Section 1: Non-Birational Overfield Smooth-Transfer Engine -/

section NonBirationalTransferEngine

/-- **Automatic Zero Residue Jump on Every Non-Birational Overfield inside `(H*, w)`:**
If the ambient valued field `(H, w)` over `K₀` is residue-preserving (`k_w(H) = K₀`), then EVERY
intermediate subfield `M : IntermediateField K₀ H` (of ANY transcendence degree, even infinite!)
automatically has `IsResiduePreservingVal K₀ M (w.comap M.val.toRingHom)`.
Unlike Temkin `p`-alterations outside `H*`, non-birational overfields inside `H*` NEVER suffer
a residue-field jump! -/
theorem intermediateField_residue_preserving_of_ambient
    {K₀ H : Type*} [Field K₀] [Field H] [Algebra K₀ H]
    {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation H Γw)
    (hres : IsResiduePreservingVal K₀ H w)
    (M : IntermediateField K₀ H) :
    IsResiduePreservingVal K₀ M (w.comap M.val.toRingHom) := by
  refine ⟨fun c hc => ?_, fun z hz => ?_⟩
  · change w (M.val (algebraMap K₀ M c)) = 1
    rw [AlgHom.commutes]
    exact hres.1 c hc
  · obtain ⟨c, hc⟩ := hres.2 z.1 hz
    refine ⟨c, ?_⟩
    change w (M.val (z - algebraMap K₀ M c)) < 1
    rw [map_sub, AlgHom.commutes]
    exact hc

/-- **Non-Birational Overfield Cohen `L_{val}(t)`-Transfer Engine (ALL `d ≥ 1`, ZERO Custom Axioms):**
If every witness field `F = K₀(x̄, w̄)` embeds into SOME non-birational overfield
`M : IntermediateField K₀ H` (of arbitrary, possibly infinite, transcendence degree!) admitting a
`K₀`-algebra Cohen embedding `M →ₐ[K₀] IterLaurent K₀ k`, then EVERY quantifier-free
`L_{val}(t)`-formula realized by `x` in `(H, vH, tH)` transfers unconditionally to `(K₀, v₀, t₀)`! -/
theorem nonbirational_cohen_Lval_transfer
    {K₀ H : Type u} [Field K₀] [Field H] [Algebra K₀ H]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    {ΓH : Type w} [LinearOrderedCommGroupWithZero ΓH]
    (v₀ : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v₀)]
    (vH : Valuation H ΓH) [HenselianLocalRing (ValRing vH)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP H p]
    {t₀ : K₀}
    (ht₀_ne : v₀ t₀ ≠ 0) (ht₀_lt : v₀ t₀ < 1)
    (ht₀_max : ∀ a : K₀, v₀ a < 1 → v₀ a ≤ v₀ t₀)
    (htH_ne : vH (algebraMap K₀ H t₀) ≠ 0)
    (htH_lt : vH (algebraMap K₀ H t₀) < 1)
    (htH_max : ∀ a : H, vH a < 1 → vH a ≤ vH (algebraMap K₀ H t₀))
    (hLargeK₀ : IsLargeField K₀)
    (hLargeLaurent : ∀ (L : Type u) [Field L], IsLargeField (LaurentSeries L))
    {m d : ℕ} (y : Fin m → K₀) (x : Fin d → H) (φ : ValQFFormula m d)
    (hφ : φ.eval vH (algebraMap K₀ H t₀) (algebraMap K₀ H ∘ y) x)
    (hOverfield : ∀ (r : ℕ) (w_wit : Fin r → H),
      (∀ i : Fin r, w_wit i ^ valDefExp p ∈ IntermediateField.adjoin K₀ (Set.range x)) →
      ∃ (M : IntermediateField K₀ H) (k : ℕ),
        IntermediateField.adjoin K₀ (Set.range x ∪ Set.range w_wit) ≤ M ∧
        Nonempty (M →ₐ[K₀] IterLaurent K₀ k)) :
    ∃ x' : Fin d → K₀, φ.eval v₀ t₀ y x' := by
  refine cohen_iterLaurent_Lval_transfer v₀ vH p ht₀_ne ht₀_lt ht₀_max htH_ne htH_lt htH_max
    hLargeK₀ hLargeLaurent y x φ hφ (fun r w_wit hpow => ?_)
  obtain ⟨M, k, hle, ⟨ι⟩⟩ := hOverfield r w_wit hpow
  exact ⟨k, ⟨ι.comp (IntermediateField.inclusion hle)⟩⟩

/-- **Non-Birational Overfield Ind-Smooth `L_{val}(t)`-Transfer Engine (ALL `d ≥ 1`, ZERO Custom Axioms):**
We do NOT need `O_{F, w}` itself to be ind-smooth, nor do we need `O_{H*, w}` globally ind-smooth:
if the witness tuple `x : Fin d → H` lies in SOME non-birational overfield
`M : IntermediateField K₀ H` (of ANY transcendence degree, containing the tame `O_v`-witnesses)
whose restricted valuation ring `ValRing (w.comap M.val.toRingHom)` satisfies Popescu's
`HasIndSmoothCohenApprox` over `K₀`, then `φ` transfers unconditionally from `H` to `K₀`! -/
theorem nonbirational_overfield_indSmooth_Lval_transfer
    {K₀ H : Type u} [Field K₀] [Field H] [Algebra K₀ H]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    {ΓH : Type w} [LinearOrderedCommGroupWithZero ΓH]
    {Γw : Type v} [LinearOrderedCommGroupWithZero Γw]
    (v₀ : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v₀)]
    (vH : Valuation H ΓH) [HenselianLocalRing (ValRing vH)]
    (w : Valuation H Γw)
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ H c) = 1)
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP H p]
    {t₀ : K₀}
    (ht₀_ne : v₀ t₀ ≠ 0) (ht₀_lt : v₀ t₀ < 1)
    (ht₀_max : ∀ a : K₀, v₀ a < 1 → v₀ a ≤ v₀ t₀)
    (htH_ne : vH (algebraMap K₀ H t₀) ≠ 0)
    (htH_lt : vH (algebraMap K₀ H t₀) < 1)
    (htH_max : ∀ a : H, vH a < 1 → vH a ≤ vH (algebraMap K₀ H t₀))
    (hLargeK₀ : IsLargeField K₀)
    (hLargeLaurent : ∀ (L : Type u) [Field L], IsLargeField (LaurentSeries L))
    {m d : ℕ} (y : Fin m → K₀) (x : Fin d → H) (φ : ValQFFormula m d)
    (hφ : φ.eval vH (algebraMap K₀ H t₀) (algebraMap K₀ H ∘ y) x)
    (M : IntermediateField K₀ H)
    (hM_x : ∀ i : Fin d, x i ∈ M)
    (hM_wit : ∀ (r : ℕ) (w_wit : Fin r → H),
      (∀ i : Fin r, w_wit i ^ valDefExp p ∈ IntermediateField.adjoin K₀ (Set.range x)) →
      ∀ i : Fin r, w_wit i ∈ M)
    (hIndSmoothM : HasIndSmoothCohenApprox (w.comap M.val.toRingHom)
      (fun c hc => by change w (M.val (algebraMap K₀ M c)) = 1; rw [AlgHom.commutes]; exact htriv c hc)) :
    ∃ x' : Fin d → K₀, φ.eval v₀ t₀ y x' := by
  classical
  let wM : Valuation M Γw := w.comap M.val.toRingHom
  have htrivM : ∀ c : K₀, c ≠ 0 → wM (algebraMap K₀ M c) = 1 := fun c hc => by
    change w (M.val (algebraMap K₀ M c)) = 1
    rw [AlgHom.commutes]
    exact htriv c hc
  obtain ⟨r, w_wit, eqs, neqs, hpow, heqs, hneqs, hback⟩ :=
    ValQFFormula.elim_to_ringSystem v₀ vH p ht₀_ne ht₀_lt ht₀_max htH_ne htH_lt htH_max
      y x φ true (iff_of_true hφ rfl)
  have hwM_mem : ∀ i : Fin r, w_wit i ∈ M := hM_wit r w_wit hpow
  let e : Fin d ⊕ Fin r ≃ Fin (d + r) := finSumFinEquiv
  let aM : Fin (d + r) → M := fun j =>
    match e.symm j with
    | Sum.inl i => ⟨x i, hM_x i⟩
    | Sum.inr i => ⟨w_wit i, hwM_mem i⟩
  let ren : MvPolynomial (Fin d ⊕ Fin r) K₀ →ₐ[K₀] MvPolynomial (Fin (d + r)) K₀ :=
    MvPolynomial.rename e
  let eqs₁ := eqs.map ren
  let neqs₁ := neqs.map ren
  have haM_val : (M.val ∘ aM) ∘ e = Sum.elim x w_wit := by
    ext (i | i) <;> simp [aM]
  have hmapM : ∀ q : MvPolynomial (Fin (d + r)) K₀,
      M.val (MvPolynomial.aeval aM q) = MvPolynomial.aeval (M.val ∘ aM) q := by
    intro q
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def]
    simpa [AlgHom.comp_algebraMap, Function.comp_def] using
      MvPolynomial.hom_eval₂ q (algebraMap K₀ M) M.val.toRingHom aM
  have haM_eqs : ∀ f ∈ eqs₁, MvPolynomial.aeval aM f = 0 := by
    intro f hf
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
    apply M.val.injective
    change M.val (MvPolynomial.aeval aM (ren q)) = M.val 0
    rw [map_zero, hmapM, MvPolynomial.aeval_rename, haM_val]
    exact heqs q hq
  have haM_neqs : ∀ g ∈ neqs₁, MvPolynomial.aeval aM g ≠ 0 := by
    intro g hg h0
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg
    apply hneqs q hq
    have h1 := congrArg M.val h0
    rwa [map_zero, hmapM, MvPolynomial.aeval_rename, haM_val] at h1
  -- Invert coordinates with `wM (aM j) > 1` to obtain an `O_{M,w}`-integral tuple `b : Fin (d+r) → ValRing wM`.
  let inv : Fin (d + r) → Bool := fun j => decide (1 < wM (aM j))
  have hb_mem : ∀ j : Fin (d + r), wM (if inv j then (aM j)⁻¹ else aM j) ≤ 1 := by
    intro j
    by_cases hgt : 1 < wM (aM j)
    · simp only [inv, hgt, decide_true, ↓reduceIte, map_inv₀]
      exact (inv_lt_one_of_one_lt₀ hgt).le
    · simp only [inv, hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact not_lt.mp hgt
  let b : Fin (d + r) → ValRing wM := fun j => ⟨if inv j then (aM j)⁻¹ else aM j, hb_mem j⟩
  have hb_ne : ∀ j : Fin (d + r), inv j = true → (b j).1 ≠ 0 := by
    intro j hinv
    have hgt : 1 < wM (aM j) := of_decide_eq_true hinv
    have ha0 : aM j ≠ 0 := fun h0 => by
      rw [h0, Valuation.map_zero] at hgt; exact not_lt_of_ge zero_le hgt
    simp only [b, hinv, ↓reduceIte]
    exact inv_ne_zero ha0
  have haM_from_b : (fun j => if inv j then ((b j).1)⁻¹ else (b j).1) = aM := by
    ext j
    cases hinv : inv j <;> simp [b, hinv]
  let invX : List (MvPolynomial (Fin (d + r)) K₀) :=
    (List.finRange (d + r)).filterMap (fun j => if inv j then some (MvPolynomial.X j) else none)
  let eqs' := eqs₁.map (clearInvPoly inv)
  let neqs' := neqs₁.map (clearInvPoly inv) ++ invX
  have hb_eqs : ∀ f ∈ eqs', MvPolynomial.aeval (fun j => (b j).1) f = 0 := by
    intro f hf
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
    rw [aeval_clearInvPoly inv q (fun j => (b j).1) hb_ne, haM_from_b, haM_eqs q hq, mul_zero]
  have hb_neqs : ∀ g ∈ neqs', MvPolynomial.aeval (fun j => (b j).1) g ≠ 0 := by
    intro g hg
    rcases List.mem_append.mp hg with hg1 | hg2
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg1
      rw [aeval_clearInvPoly inv q (fun j => (b j).1) hb_ne, haM_from_b]
      refine mul_ne_zero ?_ (haM_neqs q hq)
      refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      cases hinv : inv j
      · simp
      · simp only [↓reduceIte]; exact pow_ne_zero _ (hb_ne j hinv)
    · obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hg2
      by_cases hinv : inv j = true
      · simp only [hinv, ↓reduceIte, Option.some.injEq] at hj
        subst hj
        simpa using hb_ne j hinv
      · simp [hinv] at hj
  let _ : Algebra K₀ (ValRing wM) :=
    RingHom.toAlgebra
      { toFun := fun c => ⟨algebraMap K₀ M c, by
          by_cases hc : c = 0
          · rw [hc, map_zero]; exact (ValRing wM).zero_mem
          · exact (htrivM c hc).le⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun a₁ a₂ => Subtype.ext (map_mul _ a₁ a₂)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun a₁ a₂ => Subtype.ext (map_add _ a₁ a₂) }
  obtain ⟨A, s, ι, hι_inj, hbA⟩ := hIndSmoothM (d + r) b
  let bA : Fin (d + r) → A := fun j => ⟨b j, hbA j⟩
  let toM : A →ₐ[K₀] M :=
    { toFun := fun z => z.1.1
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have htoM_inj : Function.Injective toM := fun a₁ a₂ h => Subtype.ext (Subtype.ext h)
  have hmapA : ∀ f : MvPolynomial (Fin (d + r)) K₀,
      toM (MvPolynomial.aeval bA f) = MvPolynomial.aeval (fun j => (b j).1) f := by
    intro f
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def]
    have hcomp : toM.toRingHom.comp (algebraMap K₀ A) = algebraMap K₀ M := toM.comp_algebraMap
    exact (MvPolynomial.hom_eval₂ f (algebraMap K₀ A) toM.toRingHom bA).trans
      (congrArg (fun ψ => MvPolynomial.eval₂ ψ (fun j => (b j).1) f) hcomp)
  have hmapI : ∀ f : MvPolynomial (Fin (d + r)) K₀,
      MvPolynomial.aeval (ι ∘ bA) f = ι (MvPolynomial.aeval bA f) := by
    intro f
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def]
    have hcomp : ι.toRingHom.comp (algebraMap K₀ A) = algebraMap K₀ (IterLaurent K₀ s) := ι.comp_algebraMap
    exact (congrArg (fun ψ => MvPolynomial.eval₂ ψ (ι ∘ bA) f) hcomp.symm).trans
      (MvPolynomial.hom_eval₂ f (algebraMap K₀ A) ι.toRingHom bA).symm
  have hI_eqs : ∀ f ∈ eqs', MvPolynomial.aeval (ι ∘ bA) f = 0 := by
    intro f hf
    rw [hmapI]
    have h0 : MvPolynomial.aeval bA f = 0 := htoM_inj (by rw [hmapA, map_zero]; exact hb_eqs f hf)
    rw [h0, map_zero]
  have hI_neqs : ∀ g ∈ neqs', MvPolynomial.aeval (ι ∘ bA) g ≠ 0 := by
    intro g hg h0
    rw [hmapI] at h0
    have hA0 : MvPolynomial.aeval bA g = 0 := hι_inj (h0.trans (map_zero ι).symm)
    apply hb_neqs g hg
    rw [← hmapA, hA0, map_zero]
  obtain ⟨b', hb'_eqs, hb'_neqs⟩ :=
    iterLaurent_existential_transfer hLargeK₀ hLargeLaurent s (d + r) eqs' neqs' (ι ∘ bA) hI_eqs hI_neqs
  have hb'_inv_ne : ∀ j : Fin (d + r), inv j = true → b' j ≠ 0 := by
    intro j hinv
    have hmem : MvPolynomial.X j ∈ neqs' := by
      refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨j, List.mem_finRange j, ?_⟩)
      simp [hinv]
    simpa using hb'_neqs (MvPolynomial.X j) hmem
  let a' : Fin (d + r) → K₀ := fun j => if inv j then (b' j)⁻¹ else b' j
  have ha'_eqs : ∀ q ∈ eqs₁, MvPolynomial.aeval a' q = 0 := by
    intro q hq
    have h1 := hb'_eqs (clearInvPoly inv q) (List.mem_map_of_mem hq)
    rw [aeval_clearInvPoly inv q b' hb'_inv_ne] at h1
    have hfac_ne : (∏ j : Fin (d + r), if inv j then b' j ^ q.degreeOf j else 1) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      cases hinv : inv j
      · simp
      · simp only [↓reduceIte]; exact pow_ne_zero _ (hb'_inv_ne j hinv)
    exact (mul_eq_zero.mp h1).resolve_left hfac_ne
  have ha'_neqs : ∀ q ∈ neqs₁, MvPolynomial.aeval a' q ≠ 0 := by
    intro q hq
    have h1 := hb'_neqs (clearInvPoly inv q) (List.mem_append_left _ (List.mem_map_of_mem hq))
    rw [aeval_clearInvPoly inv q b' hb'_inv_ne] at h1
    exact right_ne_zero_of_mul h1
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

end NonBirationalTransferEngine

/-! ## Section 2: Constructive Multivariable Power-Series AS Lifting & Arbitrary-Depth Defect-Tower Unwinding -/

section EtaleASTowerPowerSeriesUnwinding

/-- Canonical `K₀`-algebra embedding `MvPowerSeries (Fin s) K₀ →ₐ[K₀] IterLaurent K₀ s`,
constructed inductively via `MvPowerSeries.finSuccEquiv` and `HahnSeries.ofPowerSeries`. -/
noncomputable def mvPowerSeriesToIterLaurent (K₀ : Type u) [Field K₀] :
    ∀ s : ℕ, MvPowerSeries (Fin s) K₀ →ₐ[K₀] IterLaurent K₀ s
  | 0 => (MvPowerSeries.isEmptyEquiv (Fin 0) K₀).toAlgHom
  | s + 1 =>
    let ih := mvPowerSeriesToIterLaurent K₀ s
    let toRing : MvPowerSeries (Fin (s + 1)) K₀ →+* IterLaurent K₀ (s + 1) :=
      ((HahnSeries.ofPowerSeries ℤ (IterLaurent K₀ s)).comp
        (PowerSeries.map ih.toRingHom)).comp
        (MvPowerSeries.finSuccEquiv K₀ s).toRingHom
    { toRing with
      commutes' := fun c => by
        change HahnSeries.ofPowerSeries ℤ (IterLaurent K₀ s)
            (PowerSeries.map ih.toRingHom
              (MvPowerSeries.finSuccEquiv K₀ s (MvPowerSeries.C c))) =
          algebraMap K₀ (IterLaurent K₀ (s + 1)) c
        rw [MvPowerSeries.finSuccEquiv_C]
        have hmapC : PowerSeries.map ih.toRingHom (PowerSeries.C (MvPowerSeries.C c)) =
            PowerSeries.C (ih (MvPowerSeries.C c)) := by
          ext k; simp [PowerSeries.coeff_C]
        rw [hmapC, HahnSeries.ofPowerSeries_C]
        have hih : ih (MvPowerSeries.C c) = algebraMap K₀ (IterLaurent K₀ s) c := by
          simpa [MvPowerSeries.algebraMap_apply] using ih.commutes c
        rw [hih]; rfl }

/-- Injectivity of `mvPowerSeriesToIterLaurent K₀ s` for all `s : ℕ`. -/
theorem mvPowerSeriesToIterLaurent_injective (K₀ : Type u) [Field K₀] :
    ∀ s : ℕ, Function.Injective (mvPowerSeriesToIterLaurent K₀ s)
  | 0 => (MvPowerSeries.isEmptyEquiv (Fin 0) K₀).injective
  | s + 1 => by
    have hih := mvPowerSeriesToIterLaurent_injective K₀ s
    have hmap : Function.Injective
        (PowerSeries.map (mvPowerSeriesToIterLaurent K₀ s).toRingHom) := by
      intro f g hfg
      refine PowerSeries.ext fun k => hih ?_
      have hk := congrArg (PowerSeries.coeff k) hfg
      simpa [PowerSeries.coeff_map] using hk
    exact (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := IterLaurent K₀ s)).comp
      (hmap.comp (MvPowerSeries.finSuccEquiv K₀ s).injective)

private def totalDeg {s : ℕ} (e : Fin s →₀ ℕ) : ℕ := ∑ i : Fin s, e i

private lemma totalDeg_add {s : ℕ} (a b : Fin s →₀ ℕ) :
    totalDeg (a + b) = totalDeg a + totalDeg b := by
  simp [totalDeg, Finset.sum_add_distrib]

private lemma eq_zero_of_totalDeg_eq_zero {s : ℕ} {e : Fin s →₀ ℕ} (h : totalDeg e = 0) :
    e = 0 := by
  ext i; exact (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)

private lemma coeff_pow_eq_zero_of_totalDeg_lt {K₀ : Type u} [CommSemiring K₀] {s : ℕ}
    {α : MvPowerSeries (Fin s) K₀} (hα : MvPowerSeries.constantCoeff α = 0) :
    ∀ (n : ℕ) (e : Fin s →₀ ℕ), totalDeg e < n → MvPowerSeries.coeff e (α ^ n) = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, e, h => by
    rw [pow_succ, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    by_cases hb : ab.2 = 0
    · rw [hb, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hα, mul_zero]
    · have hb_pos : 0 < totalDeg ab.2 :=
        Nat.pos_of_ne_zero fun h0 => hb (eq_zero_of_totalDeg_eq_zero h0)
      have ha_lt : totalDeg ab.1 < n := by
        have hsum : totalDeg ab.1 + totalDeg ab.2 = totalDeg e := by rw [← totalDeg_add, hab]
        omega
      rw [coeff_pow_eq_zero_of_totalDeg_lt hα n ab.1 ha_lt, zero_mul]

private lemma charP_mvPowerSeries {K₀ : Type u} [CommRing K₀] (p : ℕ) [CharP K₀ p] (s : ℕ) :
    CharP (MvPowerSeries (Fin s) K₀) p := by
  constructor; intro n
  have hC : (n : MvPowerSeries (Fin s) K₀) = MvPowerSeries.C (n : K₀) := by simp
  rw [hC]; constructor
  · intro h
    have h0 : (n : K₀) = 0 := by simpa using congrArg MvPowerSeries.constantCoeff h
    exact (CharP.cast_eq_zero_iff K₀ p n).mp h0
  · intro h; rw [(CharP.cast_eq_zero_iff K₀ p n).mpr h, map_zero]

private lemma sum_range_pow_char {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (f : ℕ → R) :
    ∀ M : ℕ, (∑ k ∈ Finset.range M, f k) ^ p = ∑ k ∈ Finset.range M, (f k) ^ p
  | 0 => by simp [zero_pow (Fact.out : p.Prime).ne_zero]
  | M + 1 => by
    rw [Finset.sum_range_succ, add_pow_char, sum_range_pow_char p f M, Finset.sum_range_succ]

private lemma neg_pow_char {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (x : R) :
    (-x) ^ p = -(x ^ p) := by
  have h : (-x) ^ p + x ^ p = 0 := by
    rw [← add_pow_char, neg_add_cancel, zero_pow (Fact.out : p.Prime).ne_zero]
  exact eq_neg_of_add_eq_zero_left h

private lemma sum_range_sub_shift {R : Type*} [AddCommGroup R] (f : ℕ → R) :
    ∀ M : ℕ, (∑ k ∈ Finset.range M, f k) - (∑ k ∈ Finset.range M, f (k + 1)) = f 0 - f M
  | 0 => by simp
  | M + 1 => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_sub_add_comm, sum_range_sub_shift f M]
    abel

/-- **Constructive Multivariable Power-Series Artin–Schreier Root (ALL Primes `p ≥ 2`, ALL `s : ℕ`):**
For ANY `α : MvPowerSeries (Fin s) K₀` with zero constant term (`constantCoeff α = 0`),
the explicit power series `y := -∑_{k=0}^∞ α^{p^k}` has zero constant term and solves `y^p - y = α`! -/
theorem mvPowerSeries_as_root {K₀ : Type u} [Field K₀]
    (p : ℕ) [Fact p.Prime] [CharP K₀ p] (s : ℕ)
    (α : MvPowerSeries (Fin s) K₀) (hα : MvPowerSeries.constantCoeff α = 0) :
    ∃ y : MvPowerSeries (Fin s) K₀,
      MvPowerSeries.constantCoeff y = 0 ∧ y ^ p - y = α := by
  have : CharP (MvPowerSeries (Fin s) K₀) p := charP_mvPowerSeries p s
  have hp : p.Prime := Fact.out
  let y : MvPowerSeries (Fin s) K₀ :=
    fun e => - ∑ k ∈ Finset.range (totalDeg e + 1), MvPowerSeries.coeff e (α ^ (p ^ k))
  have hy_coeff : ∀ e : Fin s →₀ ℕ,
      MvPowerSeries.coeff e y =
        - ∑ k ∈ Finset.range (totalDeg e + 1), MvPowerSeries.coeff e (α ^ (p ^ k)) := fun _ => rfl
  refine ⟨y, ?_, ?_⟩
  · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hy_coeff]
    have h0 : totalDeg (0 : Fin s →₀ ℕ) = 0 := by simp [totalDeg]
    rw [h0, Finset.sum_range_one, pow_zero, pow_one,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hα, neg_zero]
  · ext e
    let M : ℕ := totalDeg e + 1
    let yM : MvPowerSeries (Fin s) K₀ := - ∑ k ∈ Finset.range M, α ^ (p ^ k)
    let r : MvPowerSeries (Fin s) K₀ := y - yM
    have hr_vanish : ∀ d : Fin s →₀ ℕ, totalDeg d < M → MvPowerSeries.coeff d r = 0 := by
      intro d hd
      change MvPowerSeries.coeff d (y - yM) = 0
      rw [map_sub, hy_coeff, show MvPowerSeries.coeff d yM =
          - ∑ k ∈ Finset.range M, MvPowerSeries.coeff d (α ^ (p ^ k)) by
        simp [yM, map_neg, map_sum]]
      rw [sub_eq_zero, neg_inj]
      refine Finset.sum_subset (Finset.range_mono hd) ?_
      intro k hkM hkd
      rw [Finset.mem_range] at hkM hkd
      exact coeff_pow_eq_zero_of_totalDeg_lt hα (p ^ k) d
        (lt_of_lt_of_le (by omega) (Nat.le_of_lt (Nat.lt_pow_self hp.one_lt)))
    have hrp_zero : MvPowerSeries.coeff e (r ^ p) = 0 := by
      have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_lt.le).symm
      rw [hp1, pow_succ, MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      have hb_lt : totalDeg ab.2 < M := by
        have hsum : totalDeg ab.1 + totalDeg ab.2 = totalDeg e := by rw [← totalDeg_add, hab]
        omega
      rw [hr_vanish ab.2 hb_lt, mul_zero]
    have hyM_as : yM ^ p - yM = α - α ^ (p ^ M) := by
      have hpow : yM ^ p = - ∑ k ∈ Finset.range M, α ^ (p ^ (k + 1)) := by
        simp only [yM]; rw [neg_pow_char p, sum_range_pow_char p]; congr 1
        refine Finset.sum_congr rfl fun k _ => ?_; rw [← pow_mul, ← pow_succ]
      rw [hpow, show - (∑ k ∈ Finset.range M, α ^ (p ^ (k + 1))) -
          (- ∑ k ∈ Finset.range M, α ^ (p ^ k)) =
          (∑ k ∈ Finset.range M, α ^ (p ^ k)) - (∑ k ∈ Finset.range M, α ^ (p ^ (k + 1))) by abel]
      simpa using sum_range_sub_shift (fun k => α ^ (p ^ k)) M
    have hy_eq : y ^ p - y = (yM ^ p - yM) + r ^ p - r := by
      have hy_decomp : y = yM + r := by simp [r]
      conv_lhs => rw [hy_decomp, add_pow_char]
      abel
    rw [hy_eq, hyM_as, map_sub, map_add, map_sub, hrp_zero, hr_vanish e (Nat.lt_succ_self _)]
    have hαM : MvPowerSeries.coeff e (α ^ (p ^ M)) = 0 :=
      coeff_pow_eq_zero_of_totalDeg_lt hα (p ^ M) e
        (lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_lt (Nat.lt_pow_self hp.one_lt)))
    rw [hαM]; ring

/-- **Local Multivariable Power-Series Ind-Smoothness Criterion:**
Strengthening `HasIndSmoothCohenApprox` with the valuation-compatible smooth-`K₀`-point condition:
every finite integral tuple `b : Fin n → ValRing w` lands in a `K₀`-subalgebra `A ≤ ValRing w`
admitting an injective `K₀`-algebra embedding `ι : A →ₐ[K₀] MvPowerSeries (Fin s) K₀` that is
**local** (`w a < 1 ↔ constantCoeff (ι a) = 0`). -/
def HasLocalPowerSeriesApprox {K₀ M : Type u} [Field K₀] [Field M] [Algebra K₀ M]
    {Γw : Type v} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation M Γw) (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ M c) = 1) : Prop :=
  letI : Algebra K₀ (ValRing w) :=
    RingHom.toAlgebra
      { toFun := fun c => ⟨algebraMap K₀ M c, by
          by_cases hc : c = 0
          · rw [hc, map_zero]; exact (ValRing w).zero_mem
          · exact (htriv c hc).le⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun a b => Subtype.ext (map_mul _ a b)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun a b => Subtype.ext (map_add _ a b) }
  ∀ (n : ℕ) (b : Fin n → ValRing w),
    ∃ (A : Subalgebra K₀ (ValRing w)) (s : ℕ) (ι : A →ₐ[K₀] MvPowerSeries (Fin s) K₀),
      Function.Injective ι ∧
      (∀ a : A, w a.1.1 < 1 ↔ MvPowerSeries.constantCoeff (ι a) = 0) ∧
      ∀ j : Fin n, b j ∈ A

/-- Every `HasLocalPowerSeriesApprox` valuation ring satisfies `HasIndSmoothCohenApprox`. -/
theorem HasLocalPowerSeriesApprox.toHasIndSmoothCohenApprox
    {K₀ M : Type u} [Field K₀] [Field M] [Algebra K₀ M]
    {Γw : Type v} [LinearOrderedCommGroupWithZero Γw]
    {w : Valuation M Γw} {htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ M c) = 1}
    (h : HasLocalPowerSeriesApprox w htriv) :
    HasIndSmoothCohenApprox w htriv := by
  intro n b
  obtain ⟨A, s, ι, hι_inj, _, hbA⟩ := h n b
  exact ⟨A, s, (mvPowerSeriesToIterLaurent K₀ s).comp ι,
    (mvPowerSeriesToIterLaurent_injective K₀ s).comp hι_inj, hbA⟩

/-- **Artin–Schreier Irreducibility Criterion (ALL Primes `p ≥ 2`, Any Char-`p` Field `L`):**
If `a : L` is not in `℘(L)` (`∀ r : L, r^p - r ≠ a`), then `X^p - X - C a` is irreducible over `L`
(hence every nonzero polynomial `g : Polynomial L` with `g.natDegree < p` is nonvanishing at any
root `y` of `y^p - y = a` in any overfield `E / L`!). -/
theorem as_poly_irreducible_of_no_root
    {L : Type u} [Field L] (p : ℕ) [hp : Fact p.Prime] [CharP L p]
    {a : L} (hno : ∀ r : L, r ^ p - r ≠ a) :
    Irreducible (Polynomial.X ^ p - Polynomial.X - Polynomial.C a : Polynomial L) := by
  classical
  let P : Polynomial L := Polynomial.X ^ p - Polynomial.X - Polynomial.C a
  have hP_deg : P.natDegree = p := by
    have h1 : (Polynomial.X : Polynomial L).natDegree < (Polynomial.X ^ p : Polynomial L).natDegree := by
      rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hp.out.one_lt
    have hdeg1 : (Polynomial.X ^ p - Polynomial.X : Polynomial L).natDegree = p := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
    have h2 : (Polynomial.C a : Polynomial L).natDegree < (Polynomial.X ^ p - Polynomial.X : Polynomial L).natDegree := by
      rw [Polynomial.natDegree_C, hdeg1]; exact hp.out.pos
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h2, hdeg1]
  have hP_monic : P.Monic := by
    have h1 : (Polynomial.X : Polynomial L).degree < (Polynomial.X ^ p : Polynomial L).degree := by
      rw [Polynomial.degree_X, Polynomial.degree_X_pow]; exact_mod_cast hp.out.one_lt
    have hm1 : (Polynomial.X ^ p - Polynomial.X : Polynomial L).Monic :=
      (Polynomial.monic_X_pow p).sub_of_left h1
    have h2 : (Polynomial.C a : Polynomial L).degree < (Polynomial.X ^ p - Polynomial.X : Polynomial L).degree := by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt h1, Polynomial.degree_X_pow]
      exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast hp.out.pos)
    exact hm1.sub_of_left h2
  -- Monic divisor of a product of distinct linear factors equals a subproduct.
  have hsubprod : ∀ {S : Type u} [Field S] (U : Finset (Fin p)) (r : Fin p → S),
      Function.Injective r →
      ∀ g : Polynomial S, g.Monic → g ∣ ∏ j ∈ U, (Polynomial.X - Polynomial.C (r j)) →
        ∃ T ⊆ U, g = ∏ j ∈ T, (Polynomial.X - Polynomial.C (r j)) := by
    intro S _ U r hr
    induction U using Finset.induction_on with
    | empty =>
      intro g hg hdvd
      refine ⟨∅, Finset.Subset.refl _, ?_⟩
      rw [Finset.prod_empty] at hdvd ⊢
      exact Polynomial.eq_one_of_monic_natDegree_zero hg (Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hdvd))
    | insert j₀ U hj₀ ih =>
      intro g hg hdvd
      rw [Finset.prod_insert hj₀] at hdvd
      have hpr : Prime (Polynomial.X - Polynomial.C (r j₀)) := Polynomial.prime_X_sub_C (r j₀)
      by_cases hdiv : (Polynomial.X - Polynomial.C (r j₀)) ∣ g
      · obtain ⟨g', hg'⟩ := hdiv
        have hg'_monic : g'.Monic := by
          have hm := Polynomial.monic_X_sub_C (r j₀)
          have hlc : g.leadingCoeff = (Polynomial.X - Polynomial.C (r j₀)).leadingCoeff * g'.leadingCoeff := by
            rw [hg', Polynomial.leadingCoeff_mul]
          rw [hg.leadingCoeff, hm.leadingCoeff, one_mul] at hlc
          exact hlc.symm
        have hg'_dvd : g' ∣ ∏ j ∈ U, (Polynomial.X - Polynomial.C (r j)) := by
          rw [hg'] at hdvd
          exact (mul_dvd_mul_iff_left (Polynomial.monic_X_sub_C (r j₀)).ne_zero).mp hdvd
        obtain ⟨T, hTU, rfl⟩ := ih g' hg'_monic hg'_dvd
        have hj₀T : j₀ ∉ T := fun h => hj₀ (hTU h)
        refine ⟨insert j₀ T, Finset.insert_subset_insert j₀ hTU, ?_⟩
        rw [Finset.prod_insert hj₀T, hg']
      · have hcop : IsCoprime (Polynomial.X - Polynomial.C (r j₀)) g :=
          hpr.irreducible.coprime_iff_not_dvd.mpr hdiv
        have hg_dvd : g ∣ ∏ j ∈ U, (Polynomial.X - Polynomial.C (r j)) :=
          hcop.symm.dvd_of_dvd_mul_left hdvd
        obtain ⟨T, hTU, rfl⟩ := ih g hg hg_dvd
        exact ⟨T, hTU.trans (Finset.subset_insert j₀ U), rfl⟩
  -- Next-to-leading coefficient of `∏ j ∈ T, (X - C (r j))` is `- ∑ j ∈ T, r j`!
  have hnext : ∀ {S : Type u} [Field S] (T : Finset (Fin p)) (r : Fin p → S),
      T.Nonempty →
      (∏ j ∈ T, (Polynomial.X - Polynomial.C (r j))).coeff (T.card - 1) = - ∑ j ∈ T, r j := by
    intro S _ T r
    induction T using Finset.induction_on with
    | empty => intro h; exact absurd h Finset.not_nonempty_empty
    | insert j₀ T hj₀ ih =>
      intro _
      rw [Finset.prod_insert hj₀, Finset.card_insert_of_notMem hj₀, Nat.add_sub_cancel,
        Finset.sum_insert hj₀]
      by_cases hT : T.Nonempty
      · let Q : Polynomial S := ∏ j ∈ T, (Polynomial.X - Polynomial.C (r j))
        have hQ_monic : Q.Monic :=
          Polynomial.monic_prod_of_monic T _ (fun j _ => Polynomial.monic_X_sub_C _)
        have hQ_deg : Q.natDegree = T.card := by
          rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)]
          simp
        have hQ_lead : Q.coeff T.card = 1 := by
          rw [← hQ_deg]; exact hQ_monic.leadingCoeff
        change ((Polynomial.X - Polynomial.C (r j₀)) * Q).coeff T.card = _
        have hmul_c : ((Polynomial.X - Polynomial.C (r j₀)) * Q).coeff T.card =
            Q.coeff (T.card - 1) - r j₀ * Q.coeff T.card := by
          rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          have hpred : T.card = (T.card - 1) + 1 := (Nat.sub_add_cancel hT.card_pos).symm
          have hX : (Polynomial.X * Q).coeff ((T.card - 1) + 1) = Q.coeff (T.card - 1) :=
            Polynomial.coeff_X_mul Q (T.card - 1)
          rw [← hpred] at hX
          rw [hX]
        rw [hmul_c, ih hT, hQ_lead, mul_one]
        ring
      · rw [Finset.not_nonempty_iff_eq_empty] at hT
        subst hT
        simp
  -- Now prove `Irreducible P`!
  rw [irreducible_iff]
  refine ⟨fun hu => ?_, fun f g hfg => ?_⟩
  · have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [hP_deg] at hdeg0
    exact hp.out.ne_zero hdeg0
  · by_contra hnot
    push Not at hnot
    obtain ⟨hf_nu, hg_nu⟩ := hnot
    change P = f * g at hfg
    have hf_ne : f ≠ 0 := fun h0 => hP_monic.ne_zero (by rw [hfg, h0, zero_mul])
    have hg_ne : g ≠ 0 := fun h0 => hP_monic.ne_zero (by rw [hfg, h0, mul_zero])
    have hf_pos : 0 < f.natDegree :=
      Nat.pos_of_ne_zero fun h0 => hf_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hf_ne, h0]; rfl))
    have hg_pos : 0 < g.natDegree :=
      Nat.pos_of_ne_zero fun h0 => hg_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hg_ne, h0]; rfl))
    have hdeg_add : f.natDegree + g.natDegree = p := by
      rw [← Polynomial.natDegree_mul hf_ne hg_ne, ← hfg, hP_deg]
    have hf_lt : f.natDegree < p := by omega
    -- Normalize `f` to be monic: `f₁ := C (f.leadingCoeff)⁻¹ * f`.
    let f₁ : Polynomial L := Polynomial.C f.leadingCoeff⁻¹ * f
    have hf₁_monic : f₁.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf_ne)]
    have hf₁_deg : f₁.natDegree = f.natDegree := by
      dsimp only [f₁]
      rw [Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf_ne))]
    have hf₁_dvd : f₁ ∣ P := by
      refine ⟨Polynomial.C f.leadingCoeff * g, ?_⟩
      dsimp only [f₁]
      rw [show Polynomial.C f.leadingCoeff⁻¹ * f * (Polynomial.C f.leadingCoeff * g) =
          (Polynomial.C f.leadingCoeff⁻¹ * Polynomial.C f.leadingCoeff) * (f * g) by ring,
        ← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf_ne), map_one, one_mul, hfg]
    -- Move to the splitting field `S := Polynomial.SplittingField P`!
    let S := Polynomial.SplittingField P
    have : CharP S p := charP_of_injective_algebraMap (algebraMap L S).injective p
    have hPS_splits : (P.map (algebraMap L S)).Splits := Polynomial.SplittingField.splits P
    have hPS_deg : (P.map (algebraMap L S)).natDegree = p := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap L S).injective, hP_deg]
    have hPS_ne_deg0 : (P.map (algebraMap L S)).degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree (hP_monic.map (algebraMap L S)).ne_zero, hPS_deg]
      exact_mod_cast hp.out.ne_zero
    obtain ⟨α, hα_root⟩ := Polynomial.Splits.exists_eval_eq_zero hPS_splits hPS_ne_deg0
    have hα_as : α ^ p - α = algebraMap L S a := by
      have h1 : (P.map (algebraMap L S)).eval α = α ^ p - α - algebraMap L S a := by
        simp [P]
      rw [h1] at hα_root
      exact sub_eq_zero.mp hα_root
    -- Factor `P.map (algebraMap L S) = ∏ j : Fin p, (X - C (α + j))`!
    let r : Fin p → S := fun j => α + (j.1 : S)
    have hr_inj : Function.Injective r := by
      intro j₁ j₂ heq
      have hcast : (j₁.1 : S) = (j₂.1 : S) := add_left_cancel heq
      have hsub : (((j₁.1 : ℤ) - (j₂.1 : ℤ) : ℤ) : S) = 0 := by
        push_cast; exact sub_eq_zero.mpr hcast
      obtain ⟨k, hk⟩ := (CharP.intCast_eq_zero_iff S p _).mp hsub
      have h1 : j₁.1 < p := j₁.2
      have h2 : j₂.1 < p := j₂.2
      have hk0 : k = 0 := by nlinarith
      rw [hk0, mul_zero] at hk
      exact Fin.ext (by omega)
    have hQ_eq_PS : ∏ j : Fin p, (Polynomial.X - Polynomial.C (r j)) = P.map (algebraMap L S) := by
      let Q : Polynomial S := ∏ j : Fin p, (Polynomial.X - Polynomial.C (r j))
      have hQ_monic : Q.Monic :=
        Polynomial.monic_prod_of_monic Finset.univ _ (fun j _ => Polynomial.monic_X_sub_C _)
      have hQ_deg : Q.natDegree = p := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)]
        simp
      have hroot : ∀ j : Fin p, (P.map (algebraMap L S)).IsRoot (r j) := by
        intro j
        simp only [Polynomial.IsRoot.def, P, Polynomial.map_sub, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, r, add_pow_char]
        have hcast : ∀ k : ℕ, ((k : S) ^ p) = (k : S) := by
          intro k; induction k with
          | zero => simp [zero_pow hp.out.ne_zero]
          | succ k ih => rw [Nat.cast_succ, add_pow_char, one_pow, ih]
        rw [hcast j.1]
        calc α ^ p + (j.1 : S) - (α + (j.1 : S)) - algebraMap L S a
            = (α ^ p - α) - algebraMap L S a := by ring
          _ = 0 := by rw [hα_as, sub_self]
      have hdvdQ : Q ∣ P.map (algebraMap L S) := by
        refine Finset.prod_dvd_of_coprime ?_ (fun j _ => Polynomial.dvd_iff_isRoot.mpr (hroot j))
        intro j₁ _ j₂ _ hne
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (IsUnit.mk0 _ (sub_ne_zero.mpr (fun h => hne (hr_inj h))))
      obtain ⟨R, hR⟩ := hdvdQ
      have hR_ne : R ≠ 0 := fun h0 => (hP_monic.map (algebraMap L S)).ne_zero (by rw [hR, h0, mul_zero])
      have hR_deg : R.natDegree = 0 := by
        have h1 := congrArg Polynomial.natDegree hR
        rw [hPS_deg, Polynomial.natDegree_mul hQ_monic.ne_zero hR_ne, hQ_deg] at h1
        omega
      have hR_one : R = 1 := by
        have hlc := congrArg Polynomial.leadingCoeff hR
        rw [(hP_monic.map (algebraMap L S)).leadingCoeff, Polynomial.leadingCoeff_mul,
          hQ_monic.leadingCoeff, one_mul] at hlc
        rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg]
        have hlcR : R.coeff 0 = 1 := by have := hlc.symm; rwa [Polynomial.leadingCoeff, hR_deg] at this
        rw [hlcR, map_one]
      rw [hR, hR_one, mul_one]
    have hf₁S_dvd : f₁.map (algebraMap L S) ∣ ∏ j : Fin p, (Polynomial.X - Polynomial.C (r j)) := by
      rw [hQ_eq_PS]; exact Polynomial.map_dvd (algebraMap L S) hf₁_dvd
    obtain ⟨T, _, hT_eq⟩ := hsubprod Finset.univ r hr_inj (f₁.map (algebraMap L S))
      (hf₁_monic.map (algebraMap L S)) hf₁S_dvd
    have hT_card : T.card = f₁.natDegree := by
      have h1 := congrArg Polynomial.natDegree hT_eq
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap L S).injective,
        Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)] at h1
      simpa using h1.symm
    have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
    have hcoeff_eq : algebraMap L S (f₁.coeff (T.card - 1)) = - ∑ j ∈ T, r j := by
      have h1 := congrArg (fun q : Polynomial S => q.coeff (T.card - 1)) hT_eq
      rw [Polynomial.coeff_map, hnext T r hT_ne] at h1
      exact h1
    have hsum_r : ∑ j ∈ T, r j = (T.card : S) * α + algebraMap L S (∑ j ∈ T, (j.1 : L)) := by
      simp only [r, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, map_sum, map_natCast]
    have hd_ne : (T.card : L) ≠ 0 := by
      intro h0
      have hdvd := (CharP.cast_eq_zero_iff L p T.card).mp h0
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd
    let r₀ : L := -(f₁.coeff (T.card - 1) + ∑ j ∈ T, (j.1 : L)) / (T.card : L)
    have hα_eq : α = algebraMap L S r₀ := by
      have hdS_ne : (T.card : S) ≠ 0 := by
        simpa [map_natCast] using (map_ne_zero_iff (algebraMap L S) (algebraMap L S).injective).mpr hd_ne
      rw [hsum_r] at hcoeff_eq
      have hmul : (T.card : S) * α = -(algebraMap L S (f₁.coeff (T.card - 1)) +
          algebraMap L S (∑ j ∈ T, (j.1 : L))) := by
        calc (T.card : S) * α = ((T.card : S) * α + algebraMap L S (∑ j ∈ T, (j.1 : L))) -
              algebraMap L S (∑ j ∈ T, (j.1 : L)) := by ring
          _ = -algebraMap L S (f₁.coeff (T.card - 1)) - algebraMap L S (∑ j ∈ T, (j.1 : L)) := by
              rw [← neg_eq_iff_eq_neg.mpr hcoeff_eq]
          _ = -(algebraMap L S (f₁.coeff (T.card - 1)) + algebraMap L S (∑ j ∈ T, (j.1 : L))) := by ring
      dsimp only [r₀]
      rw [map_div₀, map_neg, map_add, map_natCast]
      exact eq_div_of_mul_eq hdS_ne (by rw [mul_comm]; exact hmul)
    apply hno r₀
    apply (algebraMap L S).injective
    rw [map_sub, map_pow, ← hα_eq, hα_as]

/-- **Non-Birational Ostrowski-Cut / Defect-Splitting Shift into `MaxIdeal w`:**
In any residue-preserving ambient valued field `(H, w)` over `K₀` (`k_w(H) = K₀`), if an
Artin–Schreier equation `z^p - z = a` admits a splitting element `u ∈ H` shifting `a` into
`ValRing w` (`w (a - (u^p - u)) ≤ 1`), then shifting `u` by a residue `c ∈ K₀` puts BOTH
`y := z - (u + c)` and `a_tilde := a - ((u + c)^p - (u + c))` strictly inside `MaxIdeal w`
with unit Jacobian derivative `-1`! -/
theorem as_defect_shift_to_maxIdeal
    {K₀ H : Type*} [Field K₀] [Field H] [Algebra K₀ H]
    {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation H Γw) (p : ℕ) [hp : Fact p.Prime] [CharP H p]
    (hres : IsResiduePreservingVal K₀ H w)
    {a z u : H} (hz : z ^ p - z = a)
    (hsplit : w (a - (u ^ p - u)) ≤ 1) :
    ∃ c : K₀,
      let y : H := z - (u + algebraMap K₀ H c)
      let a_tilde : H := a - ((u + algebraMap K₀ H c) ^ p - (u + algebraMap K₀ H c))
      w y < 1 ∧ w a_tilde < 1 ∧ y ^ p - y = a_tilde := by
  have hzu_as : (z - u) ^ p - (z - u) = a - (u ^ p - u) := by
    rw [sub_pow_char, ← hz]; ring
  have hzu_le : w (z - u) ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hpow_gt : w (z - u) < w ((z - u) ^ p) := by
      rw [Valuation.map_pow]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp.out.two_le
      rw [show 2 + k = (1 + k) + 1 by omega, pow_succ]
      calc w (z - u) = 1 * w (z - u) := (one_mul _).symm
        _ < w (z - u) ^ (1 + k) * w (z - u) :=
            mul_lt_mul_of_pos_right (one_lt_pow₀ hgt (by omega)) (zero_lt_one.trans hgt)
    have hwa : w (a - (u ^ p - u)) = w ((z - u) ^ p) := by
      rw [← hzu_as, sub_eq_add_neg,
        w.map_add_of_distinct_val (by rw [Valuation.map_neg]; exact hpow_gt.ne'),
        Valuation.map_neg, max_eq_left hpow_gt.le]
    exact not_lt_of_ge hsplit (hwa ▸ hgt.trans hpow_gt)
  obtain ⟨c, hc⟩ := hres.2 (z - u) hzu_le
  refine ⟨c, ?_, ?_, ?_⟩
  · have hrew : z - (u + algebraMap K₀ H c) = (z - u) - algebraMap K₀ H c := by ring
    rwa [hrew]
  · have hrew : z - (u + algebraMap K₀ H c) = (z - u) - algebraMap K₀ H c := by ring
    have hy_lt : w (z - (u + algebraMap K₀ H c)) < 1 := by rwa [hrew]
    have has : (z - (u + algebraMap K₀ H c)) ^ p - (z - (u + algebraMap K₀ H c)) =
        a - ((u + algebraMap K₀ H c) ^ p - (u + algebraMap K₀ H c)) := by
      rw [sub_pow_char, ← hz]; ring
    rw [← has]
    exact (w.map_sub _ _).trans_lt (max_lt (by rw [Valuation.map_pow]; exact pow_lt_one₀ zero_le hy_lt hp.out.ne_zero) hy_lt)
  · rw [sub_pow_char, ← hz]; ring

/-- **Standard-Étale Artin–Schreier Step Preserves Local Power-Series Embeddings (SAME Dimension `s`!):**
Given ANY `K₀`-subalgebra `A ≤ ValRing w` with an injective local embedding
`ι : A →ₐ[K₀] MvPowerSeries (Fin s) K₀` (`w a < 1 ↔ constantCoeff (ι a) = 0`), and ANY
`y : ValRing w` with `w y < 1`, `y^p - y = a_tilde ∈ A`, and `Y^p - Y - a_tilde` irreducible over
`Frac(A)` (no root `r / q` in `Frac(A)`):
`B := Algebra.adjoin K₀ (A ∪ {y})` admits an injective local `K₀`-embedding
`ι' : B →ₐ[K₀] MvPowerSeries (Fin s) K₀` extending `ι` with the **EXACT SAME** `s`! -/
theorem etale_as_step_extends_local_ps_embed
    {K₀ H : Type u} [Field K₀] [Field H] [Algebra K₀ H]
    {Γw : Type v} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation H Γw) [Algebra K₀ (ValRing w)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP H p]
    {s : ℕ}
    (A : Subalgebra K₀ (ValRing w))
    (ι : A →ₐ[K₀] MvPowerSeries (Fin s) K₀)
    (hι_inj : Function.Injective ι)
    (hι_loc : ∀ a : A, w a.1.1 < 1 ↔ MvPowerSeries.constantCoeff (ι a) = 0)
    {y : ValRing w} {a_tilde : A}
    (hy_lt : w y.1 < 1)
    (hy_as : y ^ p - y = a_tilde.1)
    (hno_root : ∀ (r q : A), q ≠ 0 → (r.1.1 / q.1.1) ^ p - (r.1.1 / q.1.1) ≠ a_tilde.1.1) :
    let B : Subalgebra K₀ (ValRing w) := Algebra.adjoin K₀ ((A : Set (ValRing w)) ∪ {y})
    ∃ ι' : B →ₐ[K₀] MvPowerSeries (Fin s) K₀,
      Function.Injective ι' ∧
      (∀ z : B, w z.1.1 < 1 ↔ MvPowerSeries.constantCoeff (ι' z) = 0) ∧
      (∀ a : A, ι' ⟨a.1, Algebra.subset_adjoin (Or.inl a.2)⟩ = ι a) := by
  classical
  let B : Subalgebra K₀ (ValRing w) := Algebra.adjoin K₀ ((A : Set (ValRing w)) ∪ {y})
  -- First obtain `y_root ∈ MvPowerSeries (Fin s) K₀` with `constantCoeff y_root = 0` and `y_root^p - y_root = ι a_tilde`!
  have ha_lt : w a_tilde.1.1 < 1 := by
    have h1 : a_tilde.1.1 = y.1 ^ p - y.1 := by
      have := congrArg Subtype.val hy_as
      simpa using this.symm
    rw [h1]
    exact (w.map_sub _ _).trans_lt
      (max_lt (by rw [Valuation.map_pow]; exact pow_lt_one₀ zero_le hy_lt hp.out.ne_zero) hy_lt)
  have hα0 : MvPowerSeries.constantCoeff (ι a_tilde) = 0 := (hι_loc a_tilde).mp ha_lt
  obtain ⟨y_root, hy_root0, hy_root_as⟩ := mvPowerSeries_as_root p s (ι a_tilde) hα0
  -- Define `evB : Polynomial A →+* ValRing w` and `evPS : Polynomial A →+* MvPowerSeries (Fin s) K₀`.
  let incA : A →+* ValRing w := A.val.toRingHom
  let evB : Polynomial A →+* ValRing w := Polynomial.eval₂RingHom incA y
  let evPS : Polynomial A →+* MvPowerSeries (Fin s) K₀ := Polynomial.eval₂RingHom ι.toRingHom y_root
  let P_A : Polynomial A := Polynomial.X ^ p - Polynomial.X - Polynomial.C a_tilde
  have hPA_monic : P_A.Monic := by
    have h1 : (Polynomial.X : Polynomial A).degree < (Polynomial.X ^ p : Polynomial A).degree := by
      rw [Polynomial.degree_X, Polynomial.degree_X_pow]; exact_mod_cast hp.out.one_lt
    have hm1 : (Polynomial.X ^ p - Polynomial.X : Polynomial A).Monic :=
      (Polynomial.monic_X_pow p).sub_of_left h1
    have h2 : (Polynomial.C a_tilde : Polynomial A).degree <
        (Polynomial.X ^ p - Polynomial.X : Polynomial A).degree := by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt h1, Polynomial.degree_X_pow]
      exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast hp.out.pos)
    exact hm1.sub_of_left h2
  have hPA_deg : P_A.natDegree = p := by
    have h1 : (Polynomial.X : Polynomial A).natDegree < (Polynomial.X ^ p : Polynomial A).natDegree := by
      rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hp.out.one_lt
    have hdeg1 : (Polynomial.X ^ p - Polynomial.X : Polynomial A).natDegree = p := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
    have h2 : (Polynomial.C a_tilde : Polynomial A).natDegree <
        (Polynomial.X ^ p - Polynomial.X : Polynomial A).natDegree := by
      rw [Polynomial.natDegree_C, hdeg1]; exact hp.out.pos
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h2, hdeg1]
  have hevB_PA : evB P_A = 0 := by
    change Polynomial.eval₂ incA y (Polynomial.X ^ p - Polynomial.X - Polynomial.C a_tilde) = 0
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C]
    change y ^ p - y - a_tilde.1 = 0
    exact sub_eq_zero.mpr hy_as
  have hevPS_PA : evPS P_A = 0 := by
    change Polynomial.eval₂ ι.toRingHom y_root (Polynomial.X ^ p - Polynomial.X - Polynomial.C a_tilde) = 0
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C]
    exact sub_eq_zero.mpr hy_root_as
  -- Build the concrete fraction subfield `FracA : Subfield H` of `A` inside `H`!
  let FracA : Subfield H :=
    { carrier := {x : H | ∃ (r q : A), q ≠ 0 ∧ x = r.1.1 / q.1.1}
      mul_mem' := by
        rintro _ _ ⟨r₁, q₁, hq₁, rfl⟩ ⟨r₂, q₂, hq₂, rfl⟩
        refine ⟨r₁ * r₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
        push_cast; ring
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨r₁, q₁, hq₁, rfl⟩ ⟨r₂, q₂, hq₂, rfl⟩
        refine ⟨r₁ * q₂ + r₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
        have hq1H : q₁.1.1 ≠ 0 := fun h0 => hq₁ (Subtype.ext (Subtype.ext h0))
        have hq2H : q₂.1.1 ≠ 0 := fun h0 => hq₂ (Subtype.ext (Subtype.ext h0))
        push_cast; field_simp [hq1H, hq2H]
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      neg_mem' := by
        rintro _ ⟨r, q, hq, rfl⟩
        exact ⟨-r, q, hq, by push_cast; ring⟩
      inv_mem' := by
        rintro _ ⟨r, q, hq, rfl⟩
        by_cases hr : r = 0
        · refine ⟨0, 1, one_ne_zero, ?_⟩; subst hr; simp
        · refine ⟨q, r, hr, ?_⟩; rw [inv_div] }
  have : CharP FracA p := ⟨fun n => by
    constructor
    · intro h
      have hH : (n : H) = 0 := by simpa using congrArg Subtype.val h
      exact (CharP.cast_eq_zero_iff H p n).mp hH
    · intro hdvd; apply Subtype.ext; simpa using (CharP.cast_eq_zero_iff H p n).mpr hdvd⟩
  have hFracA_no_root : ∀ z : FracA, z ^ p - z ≠ ⟨a_tilde.1.1, ⟨a_tilde, 1, one_ne_zero, by simp⟩⟩ := by
    rintro ⟨_, r, q, hq, rfl⟩ heq
    have hH := congrArg Subtype.val heq
    exact hno_root r q hq (by simpa using hH)
  have hPA_irred_H : Irreducible (Polynomial.X ^ p - Polynomial.X -
      Polynomial.C (⟨a_tilde.1.1, ⟨a_tilde, 1, one_ne_zero, by simp⟩⟩ : FracA) : Polynomial FracA) :=
    as_poly_irreducible_of_no_root p hFracA_no_root
  -- Any `r : Polynomial A` with `r.natDegree < p` and `evB r = 0` must be `0`!
  have hevB_lt_zero : ∀ r : Polynomial A, r.natDegree < p → evB r = 0 → r = 0 := by
    intro r hr_deg hr0
    by_contra hr_ne
    let toFracA : A →+* FracA :=
      { toFun := fun a => ⟨a.1.1, ⟨a, 1, one_ne_zero, by simp⟩⟩
        map_one' := Subtype.ext rfl
        map_mul' := fun _ _ => Subtype.ext rfl
        map_zero' := Subtype.ext rfl
        map_add' := fun _ _ => Subtype.ext rfl }
    have htoFracA_inj : Function.Injective toFracA := fun a₁ a₂ h =>
      Subtype.ext (Subtype.ext (congrArg (Subtype.val : FracA → H) h))
    let rF : Polynomial FracA := r.map toFracA
    have hrF_ne : rF ≠ 0 := by
      intro h0
      have hk := congrArg (fun q : Polynomial FracA => q.coeff r.natDegree) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hk
      exact Polynomial.leadingCoeff_ne_zero.mpr hr_ne
        (htoFracA_inj (hk.trans (map_zero toFracA).symm))
    have hrF_deg : rF.natDegree < p := by
      rw [Polynomial.natDegree_map_eq_of_injective htoFracA_inj]; exact hr_deg
    have hrF_eval : Polynomial.eval₂ FracA.subtype y.1 rF = 0 := by
      rw [Polynomial.eval₂_map]
      have hcomp : FracA.subtype.comp toFracA = (ValRing w).subtype.comp incA := by ext a; rfl
      rw [hcomp]
      have h1 : (ValRing w).subtype (Polynomial.eval₂ incA y r) = 0 := congrArg Subtype.val hr0
      rwa [Polynomial.hom_eval₂] at h1
    let PF : Polynomial FracA := Polynomial.X ^ p - Polynomial.X -
      Polynomial.C (⟨a_tilde.1.1, ⟨a_tilde, 1, one_ne_zero, by simp⟩⟩ : FracA)
    have hPF_eval : Polynomial.eval₂ FracA.subtype y.1 PF = 0 := by
      simp only [PF, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_C]
      have h1 := congrArg Subtype.val hy_as
      simpa using sub_eq_zero.mpr h1
    have hcop : IsCoprime PF rF := by
      refine hPA_irred_H.coprime_iff_not_dvd.mpr fun hdvd => ?_
      have hle := Polynomial.natDegree_le_of_dvd hdvd hrF_ne
      have hPF_deg : PF.natDegree = p := by
        have h1 : (Polynomial.X : Polynomial FracA).natDegree < (Polynomial.X ^ p : Polynomial FracA).natDegree := by
          rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hp.out.one_lt
        have hdeg1 : (Polynomial.X ^ p - Polynomial.X : Polynomial FracA).natDegree = p := by
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
        have h2 : (Polynomial.C (⟨a_tilde.1.1, ⟨a_tilde, 1, one_ne_zero, by simp⟩⟩ : FracA) :
            Polynomial FracA).natDegree < (Polynomial.X ^ p - Polynomial.X : Polynomial FracA).natDegree := by
          rw [Polynomial.natDegree_C, hdeg1]; exact hp.out.pos
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h2, hdeg1]
      exact absurd (hPF_deg ▸ hle) (not_le_of_gt hrF_deg)
    obtain ⟨u, v, huv⟩ := hcop
    have h1 := congrArg (Polynomial.eval₂ FracA.subtype y.1) huv
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, hPF_eval, hrF_eval,
      mul_zero, mul_zero, add_zero, Polynomial.eval₂_one] at h1
    exact zero_ne_one h1
  -- Same irreducibility inside `L_iter := IterLaurent K₀ s` via `mvPowerSeriesToIterLaurent`!
  let embL : MvPowerSeries (Fin s) K₀ →ₐ[K₀] IterLaurent K₀ s := mvPowerSeriesToIterLaurent K₀ s
  have hembL_inj : Function.Injective embL := mvPowerSeriesToIterLaurent_injective K₀ s
  let ιL : A →+* IterLaurent K₀ s := embL.toRingHom.comp ι.toRingHom
  have hιL_inj : Function.Injective ιL := hembL_inj.comp hι_inj
  let FracL : Subfield (IterLaurent K₀ s) :=
    { carrier := {x | ∃ (r q : A), q ≠ 0 ∧ x = ιL r / ιL q}
      mul_mem' := by
        rintro _ _ ⟨r₁, q₁, hq₁, rfl⟩ ⟨r₂, q₂, hq₂, rfl⟩
        refine ⟨r₁ * r₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
        rw [map_mul, map_mul]; ring
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨r₁, q₁, hq₁, rfl⟩ ⟨r₂, q₂, hq₂, rfl⟩
        refine ⟨r₁ * q₂ + r₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
        have hq1L : ιL q₁ ≠ 0 := fun h0 => hq₁ (hιL_inj (h0.trans (map_zero ιL).symm))
        have hq2L : ιL q₂ ≠ 0 := fun h0 => hq₂ (hιL_inj (h0.trans (map_zero ιL).symm))
        rw [map_add, map_mul, map_mul, map_mul]; field_simp [hq1L, hq2L]
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      neg_mem' := by
        rintro _ ⟨r, q, hq, rfl⟩
        exact ⟨-r, q, hq, by rw [map_neg]; ring⟩
      inv_mem' := by
        rintro _ ⟨r, q, hq, rfl⟩
        by_cases hr : r = 0
        · refine ⟨0, 1, one_ne_zero, ?_⟩; subst hr; simp
        · refine ⟨q, r, hr, ?_⟩; rw [inv_div] }
  have : CharP (IterLaurent K₀ s) p :=
    charP_of_injective_algebraMap (algebraMap K₀ (IterLaurent K₀ s)).injective p
  have : CharP FracL p := ⟨fun n => by
    constructor
    · intro h
      have hL : (n : IterLaurent K₀ s) = 0 := by simpa using congrArg Subtype.val h
      exact (CharP.cast_eq_zero_iff (IterLaurent K₀ s) p n).mp hL
    · intro hdvd; apply Subtype.ext
      simpa using (CharP.cast_eq_zero_iff (IterLaurent K₀ s) p n).mpr hdvd⟩
  have hFracL_no_root : ∀ z : FracL, z ^ p - z ≠ ⟨ιL a_tilde, ⟨a_tilde, 1, one_ne_zero, by simp⟩⟩ := by
    rintro ⟨_, r, q, hq, rfl⟩ heq
    have hL := congrArg (Subtype.val : FracL → IterLaurent K₀ s) heq
    push_cast at hL
    have hqL : ιL q ≠ 0 := fun h0 => hq (hιL_inj (h0.trans (map_zero ιL).symm))
    have hqH : q.1.1 ≠ 0 := fun h0 => hq (Subtype.ext (Subtype.ext h0))
    have hclearL : ιL (r ^ p - r * q ^ (p - 1)) = ιL (a_tilde * q ^ p) := by
      rw [map_sub, map_pow, map_mul, map_pow, map_mul, map_pow]
      have hqp : ιL q ^ (p - 1) * ιL q = ιL q ^ p := by
        rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
      have hdiv : (ιL r / ιL q) ^ p - ιL r / ιL q = ιL a_tilde := hL
      rw [div_pow] at hdiv
      have hmul := congrArg (· * ιL q ^ p) hdiv
      rw [sub_mul, div_mul_cancel₀ _ (pow_ne_zero p hqL)] at hmul
      have hterm : ιL r / ιL q * ιL q ^ p = ιL r * ιL q ^ (p - 1) := by
        rw [← hqp, mul_comm (ιL q ^ (p - 1)), ← mul_assoc, div_mul_cancel₀ _ hqL]
      rw [hterm] at hmul
      exact hmul
    have hclearA : r ^ p - r * q ^ (p - 1) = a_tilde * q ^ p := hιL_inj hclearL
    have hclearH := congrArg (fun a : A => a.1.1) hclearA
    push_cast at hclearH
    apply hno_root r q hq
    rw [div_pow]
    have hqp : q.1.1 ^ (p - 1) * q.1.1 = q.1.1 ^ p := by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
    calc r.1.1 ^ p / q.1.1 ^ p - r.1.1 / q.1.1
        = r.1.1 ^ p / q.1.1 ^ p - (r.1.1 * q.1.1 ^ (p - 1)) / (q.1.1 * q.1.1 ^ (p - 1)) := by
            rw [mul_div_mul_right _ _ (pow_ne_zero (p - 1) hqH)]
      _ = (r.1.1 ^ p - r.1.1 * q.1.1 ^ (p - 1)) / q.1.1 ^ p := by
            rw [mul_comm q.1.1, hqp, sub_div]
      _ = (a_tilde.1.1 * q.1.1 ^ p) / q.1.1 ^ p := by rw [hclearH]
      _ = a_tilde.1.1 := mul_div_cancel_right₀ _ (pow_ne_zero p hqH)
  have hPA_irred_L : Irreducible (Polynomial.X ^ p - Polynomial.X -
      Polynomial.C (⟨ιL a_tilde, ⟨a_tilde, 1, one_ne_zero, by simp⟩⟩ : FracL) : Polynomial FracL) :=
    as_poly_irreducible_of_no_root p hFracL_no_root
  have hevPS_lt_zero : ∀ r : Polynomial A, r.natDegree < p → evPS r = 0 → r = 0 := by
    intro r hr_deg hr0
    by_contra hr_ne
    let toFracL : A →+* FracL :=
      { toFun := fun a => ⟨ιL a, ⟨a, 1, one_ne_zero, by simp⟩⟩
        map_one' := Subtype.ext (map_one ιL)
        map_mul' := fun a b => Subtype.ext (map_mul ιL a b)
        map_zero' := Subtype.ext (map_zero ιL)
        map_add' := fun a b => Subtype.ext (map_add ιL a b) }
    have htoFracL_inj : Function.Injective toFracL := fun a₁ a₂ h =>
      hιL_inj (congrArg (Subtype.val : FracL → IterLaurent K₀ s) h)
    let rL : Polynomial FracL := r.map toFracL
    have hrL_ne : rL ≠ 0 := by
      intro h0
      have hk := congrArg (fun q : Polynomial FracL => q.coeff r.natDegree) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hk
      exact Polynomial.leadingCoeff_ne_zero.mpr hr_ne
        (htoFracL_inj (hk.trans (map_zero toFracL).symm))
    have hrL_deg : rL.natDegree < p := by
      rw [Polynomial.natDegree_map_eq_of_injective htoFracL_inj]; exact hr_deg
    have hrL_eval : Polynomial.eval₂ FracL.subtype (embL y_root) rL = 0 := by
      rw [Polynomial.eval₂_map]
      have hcomp : FracL.subtype.comp toFracL = embL.toRingHom.comp ι.toRingHom := by ext a; rfl
      rw [hcomp]
      have h1 : embL.toRingHom (Polynomial.eval₂ ι.toRingHom y_root r) = 0 := by
        change embL (evPS r) = 0; rw [hr0, map_zero]
      rwa [Polynomial.hom_eval₂] at h1
    let PL : Polynomial FracL := Polynomial.X ^ p - Polynomial.X -
      Polynomial.C (⟨ιL a_tilde, ⟨a_tilde, 1, one_ne_zero, by simp⟩⟩ : FracL)
    have hPL_eval : Polynomial.eval₂ FracL.subtype (embL y_root) PL = 0 := by
      simp only [PL, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_C]
      have h1 := congrArg embL hy_root_as
      rw [map_sub, map_pow] at h1
      exact sub_eq_zero.mpr h1
    have hcop : IsCoprime PL rL := by
      refine hPA_irred_L.coprime_iff_not_dvd.mpr fun hdvd => ?_
      have hle := Polynomial.natDegree_le_of_dvd hdvd hrL_ne
      have hPL_deg : PL.natDegree = p := by
        have h1 : (Polynomial.X : Polynomial FracL).natDegree < (Polynomial.X ^ p : Polynomial FracL).natDegree := by
          rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hp.out.one_lt
        have hdeg1 : (Polynomial.X ^ p - Polynomial.X : Polynomial FracL).natDegree = p := by
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
        have h2 : (Polynomial.C (⟨ιL a_tilde, ⟨a_tilde, 1, one_ne_zero, by simp⟩⟩ : FracL) :
            Polynomial FracL).natDegree < (Polynomial.X ^ p - Polynomial.X : Polynomial FracL).natDegree := by
          rw [Polynomial.natDegree_C, hdeg1]; exact hp.out.pos
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h2, hdeg1]
      exact absurd (hPL_deg ▸ hle) (not_le_of_gt hrL_deg)
    obtain ⟨u, v, huv⟩ := hcop
    have h1 := congrArg (Polynomial.eval₂ FracL.subtype (embL y_root)) huv
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, hPL_eval, hrL_eval,
      mul_zero, mul_zero, add_zero, Polynomial.eval₂_one] at h1
    exact zero_ne_one h1
  -- Exact Euclidean remainder mod monic `P_A`!
  have hrem_iff : ∀ f : Polynomial A, evB f = 0 ↔ evPS f = 0 := by
    intro f
    let q := f /ₘ P_A
    let r := f %ₘ P_A
    have hdiv : f = r + P_A * q := (Polynomial.modByMonic_add_div f P_A).symm
    have hr_deg : r.natDegree < p := by
      by_cases hr0 : r = 0
      · rw [hr0, Polynomial.natDegree_zero]; exact hp.out.pos
      · have hlt := Polynomial.degree_modByMonic_lt f hPA_monic
        rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hPA_monic.ne_zero,
          hPA_deg] at hlt
        exact WithBot.coe_lt_coe.mp hlt
    have hevB_f : evB f = evB r := by rw [hdiv, map_add, map_mul, hevB_PA, zero_mul, add_zero]
    have hevPS_f : evPS f = evPS r := by rw [hdiv, map_add, map_mul, hevPS_PA, zero_mul, add_zero]
    rw [hevB_f, hevPS_f]
    exact ⟨fun h => by rw [hevB_lt_zero r hr_deg h, map_zero],
      fun h => by rw [hevPS_lt_zero r hr_deg h, map_zero]⟩
  -- Surjectivity of `evB` onto `B`!
  have hsurj : ∀ z : B, ∃ f : Polynomial A, evB f = z.1 := by
    intro ⟨z, hz⟩
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
    · rintro x (hxA | rfl)
      · exact ⟨Polynomial.C ⟨x, hxA⟩, by simp [evB, incA]⟩
      · exact ⟨Polynomial.X, by simp [evB]⟩
    · intro c
      exact ⟨Polynomial.C (algebraMap K₀ A c), by simp [evB, incA]⟩
    · rintro x₁ x₂ _ _ ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩
      exact ⟨f₁ + f₂, by rw [map_add, hf₁, hf₂]⟩
    · rintro x₁ x₂ _ _ ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩
      exact ⟨f₁ * f₂, by rw [map_mul, hf₁, hf₂]⟩
  have hwd : ∀ f₁ f₂ : Polynomial A, evB f₁ = evB f₂ → evPS f₁ = evPS f₂ := by
    intro f₁ f₂ heq
    have h0 : evB (f₁ - f₂) = 0 := by rw [map_sub, heq, sub_self]
    have hps0 : evPS (f₁ - f₂) = 0 := (hrem_iff (f₁ - f₂)).mp h0
    rw [map_sub] at hps0
    exact sub_eq_zero.mp hps0
  let ι' : B →ₐ[K₀] MvPowerSeries (Fin s) K₀ :=
    { toFun := fun z => evPS (Classical.choose (hsurj z))
      map_one' := by
        have h := hwd (Classical.choose (hsurj 1)) 1 (by
          rw [Classical.choose_spec (hsurj 1), map_one]; rfl)
        rwa [map_one] at h
      map_zero' := by
        have h := hwd (Classical.choose (hsurj 0)) 0 (by
          rw [Classical.choose_spec (hsurj 0), map_zero]; rfl)
        rwa [map_zero] at h
      map_add' := fun z₁ z₂ => by
        have h := hwd (Classical.choose (hsurj (z₁ + z₂)))
          (Classical.choose (hsurj z₁) + Classical.choose (hsurj z₂)) (by
            rw [Classical.choose_spec (hsurj (z₁ + z₂)), map_add,
              Classical.choose_spec (hsurj z₁), Classical.choose_spec (hsurj z₂)]; rfl)
        rwa [map_add] at h
      map_mul' := fun z₁ z₂ => by
        have h := hwd (Classical.choose (hsurj (z₁ * z₂)))
          (Classical.choose (hsurj z₁) * Classical.choose (hsurj z₂)) (by
            rw [Classical.choose_spec (hsurj (z₁ * z₂)), map_mul,
              Classical.choose_spec (hsurj z₁), Classical.choose_spec (hsurj z₂)]; rfl)
        rwa [map_mul] at h
      commutes' := fun c => by
        have h := hwd (Classical.choose (hsurj (algebraMap K₀ B c))) (Polynomial.C (algebraMap K₀ A c)) (by
          rw [Classical.choose_spec (hsurj (algebraMap K₀ B c))]; simp [evB, incA])
        rw [h]
        simp [evPS, ι.commutes] }
  refine ⟨ι', ?_, ?_, ?_⟩
  · -- Injectivity of `ι'`!
    intro z₁ z₂ hEq
    have h0 : evPS (Classical.choose (hsurj z₁) - Classical.choose (hsurj z₂)) = 0 := by
      rw [map_sub]; exact sub_eq_zero.mpr hEq
    have hB0 : evB (Classical.choose (hsurj z₁) - Classical.choose (hsurj z₂)) = 0 :=
      (hrem_iff _).mpr h0
    rw [map_sub, Classical.choose_spec (hsurj z₁), Classical.choose_spec (hsurj z₂)] at hB0
    exact Subtype.ext (sub_eq_zero.mp hB0)
  · -- Locality of `ι'` (`w z < 1 ↔ constantCoeff (ι' z) = 0`)!
    intro z
    let f := Classical.choose (hsurj z)
    let r := f %ₘ P_A
    have hdiv : f = r + P_A * (f /ₘ P_A) := (Polynomial.modByMonic_add_div f P_A).symm
    have hz_eq : z.1 = evB r := by
      rw [← Classical.choose_spec (hsurj z)]
      change evB f = evB r
      rw [hdiv, map_add, map_mul, hevB_PA, zero_mul, add_zero]
    have hιz_eq : ι' z = evPS r := by
      change evPS f = evPS r
      rw [hdiv, map_add, map_mul, hevPS_PA, zero_mul, add_zero]
    -- `constantCoeff (evPS r) = constantCoeff (ι (r.coeff 0))` since `constantCoeff y_root = 0`!
    have hcc : MvPowerSeries.constantCoeff (evPS r) = MvPowerSeries.constantCoeff (ι (r.coeff 0)) := by
      have h1 : ∀ g : Polynomial A,
          MvPowerSeries.constantCoeff (evPS g) = MvPowerSeries.constantCoeff (ι (g.coeff 0)) := by
        intro g
        induction g using Polynomial.induction_on' with
        | add g₁ g₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
        | monomial n c =>
          change MvPowerSeries.constantCoeff (Polynomial.eval₂ ι.toRingHom y_root (Polynomial.monomial n c)) = _
          rw [Polynomial.eval₂_monomial, map_mul, map_pow, Polynomial.coeff_monomial]
          cases n with
          | zero => simp
          | succ n => simp [hy_root0, zero_pow (Nat.succ_ne_zero n)]
      exact h1 r
    -- `w (evB r) < 1 ↔ w (r.coeff 0) < 1` since `w y < 1` and `∀ k, w (r.coeff k) ≤ 1`!
    have hw_iff : w (evB r).1 < 1 ↔ w (r.coeff 0).1.1 < 1 := by
      have htail : w ((evB r).1 - (r.coeff 0).1.1) < 1 := by
        have h1 : ∀ g : Polynomial A, w ((evB g).1 - (g.coeff 0).1.1) < 1 := by
          intro g
          induction g using Polynomial.induction_on' with
          | add g₁ g₂ ih₁ ih₂ =>
            have hrew : (evB (g₁ + g₂)).1 - ((g₁ + g₂).coeff 0).1.1 =
                ((evB g₁).1 - (g₁.coeff 0).1.1) + ((evB g₂).1 - (g₂.coeff 0).1.1) := by
              simp only [map_add, Polynomial.coeff_add]; push_cast; ring
            rw [hrew]
            exact (w.map_add _ _).trans_lt (max_lt ih₁ ih₂)
          | monomial n c =>
            change w ((Polynomial.eval₂ incA y (Polynomial.monomial n c)).1 -
              ((Polynomial.monomial n c).coeff 0).1.1) < 1
            cases n with
            | zero => simp [incA]
            | succ n =>
              have hcoeff0 : (Polynomial.monomial (n + 1) c).coeff 0 = 0 := by
                rw [Polynomial.coeff_monomial]
                exact Finsupp.single_eq_of_ne (Nat.succ_ne_zero n).symm
              rw [Polynomial.eval₂_monomial, hcoeff0]
              change w ((incA c * y ^ (n + 1)).1 - 0) < 1
              rw [sub_zero]
              push_cast
              rw [Valuation.map_mul, Valuation.map_pow]
              calc w (incA c).1 * w y.1 ^ (n + 1)
                  ≤ 1 * w y.1 ^ (n + 1) := mul_le_mul_of_nonneg_right (incA c).2 zero_le
                _ = w y.1 ^ (n + 1) := one_mul _
                _ < 1 := pow_lt_one₀ zero_le hy_lt (Nat.succ_ne_zero n)
        exact h1 r
      constructor
      · intro hlt
        have hrew : (r.coeff 0).1.1 = (evB r).1 - ((evB r).1 - (r.coeff 0).1.1) := by ring
        rw [hrew]; exact (w.map_sub _ _).trans_lt (max_lt hlt htail)
      · intro hlt
        have hrew : (evB r).1 = ((evB r).1 - (r.coeff 0).1.1) + (r.coeff 0).1.1 := by ring
        rw [hrew]; exact (w.map_add _ _).trans_lt (max_lt htail hlt)
    rw [hz_eq, hιz_eq, hcc, hw_iff]
    exact hι_loc (r.coeff 0)
  · -- Extension property on `A`!
    intro a
    change evPS (Classical.choose (hsurj ⟨a.1, _⟩)) = ι a
    have h := hwd (Classical.choose (hsurj ⟨a.1, Algebra.subset_adjoin (Or.inl a.2)⟩))
      (Polynomial.C a) (by
        rw [Classical.choose_spec (hsurj ⟨a.1, Algebra.subset_adjoin (Or.inl a.2)⟩)]
        simp [evB, incA])
    rw [h]; simp [evPS]

/-- **Unit-Localization Preservation of Local Power-Series Embeddings (SAME Dimension `s`!):**
Given ANY `A ≤ ValRing w` with injective local `ι : A →ₐ[K₀] MvPowerSeries (Fin s) K₀` and ANY
`u ∈ A` with `w u = 1` (so `u⁻¹ ∈ ValRing w`), `ι` extends injectively and locally to
`Algebra.adjoin K₀ (A ∪ {u⁻¹})` with the EXACT SAME `s`! -/
theorem local_ps_embed_adjoin_unit_inv
    {K₀ H : Type u} [Field K₀] [Field H] [Algebra K₀ H]
    {Γw : Type v} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation H Γw) [Algebra K₀ (ValRing w)]
    {s : ℕ}
    (A : Subalgebra K₀ (ValRing w))
    (ι : A →ₐ[K₀] MvPowerSeries (Fin s) K₀)
    (hι_inj : Function.Injective ι)
    (hι_loc : ∀ a : A, w a.1.1 < 1 ↔ MvPowerSeries.constantCoeff (ι a) = 0)
    (u : A) (hu : w u.1.1 = 1) :
    let uInv : ValRing w := ⟨u.1.1⁻¹, by change w u.1.1⁻¹ ≤ 1; rw [map_inv₀, hu, inv_one]⟩
    let B : Subalgebra K₀ (ValRing w) := Algebra.adjoin K₀ ((A : Set (ValRing w)) ∪ {uInv})
    ∃ ι' : B →ₐ[K₀] MvPowerSeries (Fin s) K₀,
      Function.Injective ι' ∧
      (∀ z : B, w z.1.1 < 1 ↔ MvPowerSeries.constantCoeff (ι' z) = 0) ∧
      (∀ a : A, ι' ⟨a.1, Algebra.subset_adjoin (Or.inl a.2)⟩ = ι a) := by
  classical
  let uInv : ValRing w := ⟨u.1.1⁻¹, by change w u.1.1⁻¹ ≤ 1; rw [map_inv₀, hu, inv_one]⟩
  let B : Subalgebra K₀ (ValRing w) := Algebra.adjoin K₀ ((A : Set (ValRing w)) ∪ {uInv})
  have hu_ne : u.1.1 ≠ 0 := fun h0 => by rw [h0, Valuation.map_zero] at hu; exact zero_ne_one hu
  have hu_mul : u.1 * uInv = 1 := Subtype.ext (mul_inv_cancel₀ hu_ne)
  have hcc_ne : MvPowerSeries.constantCoeff (ι u) ≠ 0 := by
    intro h0
    have hlt := (hι_loc u).mpr h0
    rw [hu] at hlt
    exact lt_irrefl 1 hlt
  have hunit : IsUnit (ι u) :=
    MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hcc_ne)
  let uInvPS : MvPowerSeries (Fin s) K₀ := ↑(hunit.unit⁻¹)
  have huPS_mul : ι u * uInvPS = 1 := by
    calc ι u * uInvPS = (hunit.unit : MvPowerSeries (Fin s) K₀) * ↑(hunit.unit⁻¹) := by
          rw [hunit.unit_spec]
      _ = 1 := hunit.unit.mul_inv
  have hcc_inv_ne : MvPowerSeries.constantCoeff uInvPS ≠ 0 := by
    intro h0
    have h1 := congrArg MvPowerSeries.constantCoeff huPS_mul
    rw [map_mul, h0, mul_zero, map_one] at h1
    exact zero_ne_one h1
  -- Every `z ∈ B` equals `a * uInv ^ k` for some `a : A, k : ℕ`!
  have hrep : ∀ z : B, ∃ (a : A) (k : ℕ), z.1 = a.1 * uInv ^ k := by
    intro ⟨z, hz⟩
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
    · rintro x (hxA | rfl)
      · exact ⟨⟨x, hxA⟩, 0, by simp⟩
      · exact ⟨1, 1, by simp⟩
    · intro c
      exact ⟨algebraMap K₀ A c, 0, by simp⟩
    · rintro x₁ x₂ _ _ ⟨a₁, k₁, rfl⟩ ⟨a₂, k₂, rfl⟩
      refine ⟨a₁ * u ^ k₂ + a₂ * u ^ k₁, k₁ + k₂, ?_⟩
      apply Subtype.ext; push_cast
      have h1 : u.1.1 ^ k₂ * u.1.1⁻¹ ^ (k₁ + k₂) = u.1.1⁻¹ ^ k₁ := by
        rw [add_comm k₁ k₂, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hu_ne, one_pow, one_mul]
      have h2 : u.1.1 ^ k₁ * u.1.1⁻¹ ^ (k₁ + k₂) = u.1.1⁻¹ ^ k₂ := by
        rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hu_ne, one_pow, one_mul]
      dsimp only [uInv]
      calc a₁.1.1 * u.1.1⁻¹ ^ k₁ + a₂.1.1 * u.1.1⁻¹ ^ k₂
          = a₁.1.1 * (u.1.1 ^ k₂ * u.1.1⁻¹ ^ (k₁ + k₂)) +
            a₂.1.1 * (u.1.1 ^ k₁ * u.1.1⁻¹ ^ (k₁ + k₂)) := by rw [h1, h2]
        _ = (a₁.1.1 * u.1.1 ^ k₂ + a₂.1.1 * u.1.1 ^ k₁) * u.1.1⁻¹ ^ (k₁ + k₂) := by ring
    · rintro x₁ x₂ _ _ ⟨a₁, k₁, rfl⟩ ⟨a₂, k₂, rfl⟩
      refine ⟨a₁ * a₂, k₁ + k₂, ?_⟩
      rw [pow_add]; push_cast; ring
  have hwd : ∀ (a₁ a₂ : A) (k₁ k₂ : ℕ),
      a₁.1 * uInv ^ k₁ = a₂.1 * uInv ^ k₂ ↔ ι a₁ * uInvPS ^ k₁ = ι a₂ * uInvPS ^ k₂ := by
    intro a₁ a₂ k₁ k₂
    have hA_iff : a₁.1 * uInv ^ k₁ = a₂.1 * uInv ^ k₂ ↔ a₁ * u ^ k₂ = a₂ * u ^ k₁ := by
      constructor
      · intro h
        apply Subtype.ext
        have hmul := congrArg (· * u.1 ^ (k₁ + k₂)) h
        have hu1 : uInv ^ k₁ * u.1 ^ (k₁ + k₂) = u.1 ^ k₂ := by
          rw [pow_add, ← mul_assoc, ← mul_pow, mul_comm uInv u.1, hu_mul, one_pow, one_mul]
        have hu2 : uInv ^ k₂ * u.1 ^ (k₁ + k₂) = u.1 ^ k₁ := by
          rw [add_comm k₁ k₂, pow_add, ← mul_assoc, ← mul_pow, mul_comm uInv u.1, hu_mul, one_pow, one_mul]
        rw [mul_assoc, hu1, mul_assoc, hu2] at hmul
        simpa using hmul
      · intro h
        have hval := congrArg Subtype.val h
        push_cast at hval
        have hmul := congrArg (· * uInv ^ (k₁ + k₂)) hval
        have hu1 : u.1 ^ k₂ * uInv ^ (k₁ + k₂) = uInv ^ k₁ := by
          rw [add_comm k₁ k₂, pow_add, ← mul_assoc, ← mul_pow, hu_mul, one_pow, one_mul]
        have hu2 : u.1 ^ k₁ * uInv ^ (k₁ + k₂) = uInv ^ k₂ := by
          rw [pow_add, ← mul_assoc, ← mul_pow, hu_mul, one_pow, one_mul]
        rw [mul_assoc, hu1, mul_assoc, hu2] at hmul
        exact hmul
    have hPS_iff : ι a₁ * uInvPS ^ k₁ = ι a₂ * uInvPS ^ k₂ ↔ ι (a₁ * u ^ k₂) = ι (a₂ * u ^ k₁) := by
      rw [map_mul, map_pow, map_mul, map_pow]
      constructor
      · intro h
        have hmul := congrArg (· * ι u ^ (k₁ + k₂)) h
        have hu1 : uInvPS ^ k₁ * ι u ^ (k₁ + k₂) = ι u ^ k₂ := by
          rw [pow_add, ← mul_assoc, ← mul_pow, mul_comm uInvPS (ι u), huPS_mul, one_pow, one_mul]
        have hu2 : uInvPS ^ k₂ * ι u ^ (k₁ + k₂) = ι u ^ k₁ := by
          rw [add_comm k₁ k₂, pow_add, ← mul_assoc, ← mul_pow, mul_comm uInvPS (ι u), huPS_mul, one_pow, one_mul]
        rw [mul_assoc, hu1, mul_assoc, hu2] at hmul
        exact hmul
      · intro h
        have hmul := congrArg (· * uInvPS ^ (k₁ + k₂)) h
        have hu1 : ι u ^ k₂ * uInvPS ^ (k₁ + k₂) = uInvPS ^ k₁ := by
          rw [add_comm k₁ k₂, pow_add, ← mul_assoc, ← mul_pow, huPS_mul, one_pow, one_mul]
        have hu2 : ι u ^ k₁ * uInvPS ^ (k₁ + k₂) = uInvPS ^ k₂ := by
          rw [pow_add, ← mul_assoc, ← mul_pow, huPS_mul, one_pow, one_mul]
        rw [mul_assoc, hu1, mul_assoc, hu2] at hmul
        exact hmul
    rw [hA_iff, hPS_iff]
    exact ⟨fun h => congrArg ι h, fun h => hι_inj h⟩
  let repA (z : B) : A := Classical.choose (hrep z)
  let repK (z : B) : ℕ := Classical.choose (Classical.choose_spec (hrep z))
  have hrep_spec (z : B) : z.1 = (repA z).1 * uInv ^ repK z :=
    Classical.choose_spec (Classical.choose_spec (hrep z))
  let ι' : B →ₐ[K₀] MvPowerSeries (Fin s) K₀ :=
    { toFun := fun z => ι (repA z) * uInvPS ^ repK z
      map_one' := by
        have h := (hwd (repA 1) 1 (repK 1) 0).mp (by rw [← hrep_spec 1]; simp)
        simpa using h
      map_zero' := by
        have h := (hwd (repA 0) 0 (repK 0) 0).mp (by rw [← hrep_spec 0]; simp)
        simpa using h
      map_add' := fun z₁ z₂ => by
        let a₁ := repA z₁; let k₁ := repK z₁
        let a₂ := repA z₂; let k₂ := repK z₂
        have hsum_eq : (z₁ + z₂).1 = (a₁ * u ^ k₂ + a₂ * u ^ k₁).1 * uInv ^ (k₁ + k₂) := by
          change z₁.1 + z₂.1 = _
          rw [hrep_spec z₁, hrep_spec z₂]
          apply Subtype.ext; push_cast
          have h1 : u.1.1 ^ k₂ * u.1.1⁻¹ ^ (k₁ + k₂) = u.1.1⁻¹ ^ k₁ := by
            rw [add_comm k₁ k₂, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hu_ne, one_pow, one_mul]
          have h2 : u.1.1 ^ k₁ * u.1.1⁻¹ ^ (k₁ + k₂) = u.1.1⁻¹ ^ k₂ := by
            rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hu_ne, one_pow, one_mul]
          dsimp only [uInv]
          calc a₁.1.1 * u.1.1⁻¹ ^ k₁ + a₂.1.1 * u.1.1⁻¹ ^ k₂
              = a₁.1.1 * (u.1.1 ^ k₂ * u.1.1⁻¹ ^ (k₁ + k₂)) +
                a₂.1.1 * (u.1.1 ^ k₁ * u.1.1⁻¹ ^ (k₁ + k₂)) := by rw [h1, h2]
            _ = (a₁.1.1 * u.1.1 ^ k₂ + a₂.1.1 * u.1.1 ^ k₁) * u.1.1⁻¹ ^ (k₁ + k₂) := by ring
        have h := (hwd (repA (z₁ + z₂)) (a₁ * u ^ k₂ + a₂ * u ^ k₁) (repK (z₁ + z₂)) (k₁ + k₂)).mp
          ((hrep_spec (z₁ + z₂)).symm.trans hsum_eq)
        rw [h, map_add, map_mul, map_pow, map_mul, map_pow, add_mul]
        have hp1 : ι u ^ k₂ * uInvPS ^ (k₁ + k₂) = uInvPS ^ k₁ := by
          rw [add_comm k₁ k₂, pow_add, ← mul_assoc, ← mul_pow, huPS_mul, one_pow, one_mul]
        have hp2 : ι u ^ k₁ * uInvPS ^ (k₁ + k₂) = uInvPS ^ k₂ := by
          rw [pow_add, ← mul_assoc, ← mul_pow, huPS_mul, one_pow, one_mul]
        rw [mul_assoc, hp1, mul_assoc, hp2]
      map_mul' := fun z₁ z₂ => by
        have hmul_eq : (z₁ * z₂).1 = (repA z₁ * repA z₂).1 * uInv ^ (repK z₁ + repK z₂) := by
          change z₁.1 * z₂.1 = _
          rw [hrep_spec z₁, hrep_spec z₂, pow_add]; push_cast; ring
        have h := (hwd (repA (z₁ * z₂)) (repA z₁ * repA z₂) (repK (z₁ * z₂)) (repK z₁ + repK z₂)).mp
          ((hrep_spec (z₁ * z₂)).symm.trans hmul_eq)
        rw [h, map_mul, pow_add]; ring
      commutes' := fun c => by
        have h := (hwd (repA (algebraMap K₀ B c)) (algebraMap K₀ A c) (repK (algebraMap K₀ B c)) 0).mp
          (by rw [← hrep_spec]; simp)
        simpa [ι.commutes] using h }
  refine ⟨ι', ?_, ?_, ?_⟩
  · intro z₁ z₂ hEq
    have h := (hwd (repA z₁) (repA z₂) (repK z₁) (repK z₂)).mpr hEq
    exact Subtype.ext ((hrep_spec z₁).trans (h.trans (hrep_spec z₂).symm))
  · intro z
    have hw_z : w z.1.1 = w (repA z).1.1 := by
      have h1 := congrArg Subtype.val (hrep_spec z)
      push_cast at h1
      rw [h1, Valuation.map_mul, Valuation.map_pow]
      have huinv : w uInv.1 = 1 := by simp [uInv, map_inv₀, hu]
      rw [huinv, one_pow, mul_one]
    have hcc_z : MvPowerSeries.constantCoeff (ι' z) = 0 ↔
        MvPowerSeries.constantCoeff (ι (repA z)) = 0 := by
      change MvPowerSeries.constantCoeff (ι (repA z) * uInvPS ^ repK z) = 0 ↔ _
      rw [map_mul, map_pow, mul_eq_zero]
      exact ⟨fun h => h.resolve_right (pow_ne_zero _ hcc_inv_ne), fun h => Or.inl h⟩
    rw [hw_z, hcc_z]
    exact hι_loc (repA z)
  · intro a
    have h := (hwd (repA ⟨a.1, Algebra.subset_adjoin (Or.inl a.2)⟩) a
      (repK ⟨a.1, Algebra.subset_adjoin (Or.inl a.2)⟩) 0).mp (by rw [← hrep_spec]; simp)
    change ι (repA ⟨a.1, Algebra.subset_adjoin (Or.inl a.2)⟩) *
        uInvPS ^ repK ⟨a.1, Algebra.subset_adjoin (Or.inl a.2)⟩ = ι a
    simpa using h

/-- **Rank-1 Standard-Étale Artin–Schreier Denominator Clearance (`O_{E(y), w} = O_{E, w}[y]_{y^{p-1} - 1}`):**
For ANY rank-1 (Archimedean) valued field `(L, w)` of char `p` containing a subfield `E` and
`y ∈ MaxIdeal w` with `y^p - y = a_tilde ∈ MaxIdeal (w|_E)` (`a_tilde ≠ 0`):
EVERY integral element `z = ∑_{j < p} c_j y^j` (`c_j ∈ E`, `w z ≤ 1`) satisfies
`(y^{p-1} - 1)^N * z = ∑_{j < p} d_j y^j` with ALL `d_j ∈ ValRing (w|_E)` for some `N : ℕ`
(and `w (y^{p-1} - 1) = 1`, a unit in `ValRing w`!)! -/
theorem rankOne_etale_as_valRing_eq_unit_loc
    {E L : Type*} [Field E] [Field L] [Algebra E L]
    {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation L Γw) (p : ℕ) [hp : Fact p.Prime] [CharP L p]
    (hArch : ∀ (γ M : Γw), γ < 1 → ∃ N : ℕ, γ ^ N * M ≤ 1)
    {a_tilde : E} {y : L}
    (hy_lt : w y < 1)
    (hy_as : y ^ p - y = algebraMap E L a_tilde)
    (c : Fin p → E)
    (hz_le : w (∑ j : Fin p, algebraMap E L (c j) * y ^ (j : ℕ)) ≤ 1) :
    w (y ^ (p - 1) - 1) = 1 ∧
      ∃ (N : ℕ) (d : Fin p → E),
        (∀ j : Fin p, w (algebraMap E L (d j)) ≤ 1) ∧
        (y ^ (p - 1) - 1) ^ N * (∑ j : Fin p, algebraMap E L (c j) * y ^ (j : ℕ)) =
          ∑ j : Fin p, algebraMap E L (d j) * y ^ (j : ℕ) := by
  have hp1_ne : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.out.one_lt
  have hyp1_lt : w (y ^ (p - 1)) < 1 := by
    rw [Valuation.map_pow]; exact pow_lt_one₀ zero_le hy_lt hp1_ne
  have hu_unit : w (y ^ (p - 1) - 1) = 1 := by
    rw [sub_eq_add_neg, w.map_add_of_distinct_val (by rw [Valuation.map_neg, Valuation.map_one]; exact hyp1_lt.ne),
      Valuation.map_neg, Valuation.map_one, max_eq_right hyp1_lt.le]
  -- Single-step contraction: multiplying `z = ∑ c_j y^j` by `y^{p-1} - 1` drops max coeff valuation
  -- from `M` to `max 1 (w y * M)`!
  have hstep : ∀ (f : Fin p → E) (M : Γw),
      (∀ j : Fin p, w (algebraMap E L (f j)) ≤ M) →
      w (∑ j : Fin p, algebraMap E L (f j) * y ^ (j : ℕ)) ≤ 1 →
      ∃ g : Fin p → E,
        (∀ j : Fin p, w (algebraMap E L (g j)) ≤ max 1 (w y * M)) ∧
        (y ^ (p - 1) - 1) * (∑ j : Fin p, algebraMap E L (f j) * y ^ (j : ℕ)) =
          ∑ j : Fin p, algebraMap E L (g j) * y ^ (j : ℕ) := by
    intro f M hfM hzf
    let i0 : Fin p := ⟨0, hp.out.pos⟩
    let ilast : Fin p := ⟨p - 1, Nat.sub_lt hp.out.pos Nat.one_pos⟩
    let g : Fin p → E := fun j =>
      if hj0 : j.1 = 0 then -f i0 + a_tilde * f ⟨1, hp.out.one_lt⟩
      else if hjlast : j.1 = p - 1 then f i0
      else a_tilde * f ⟨j.1 + 1, by omega⟩
    have hmul_id : (y ^ (p - 1) - 1) * (∑ j : Fin p, algebraMap E L (f j) * y ^ (j : ℕ)) =
        ∑ j : Fin p, algebraMap E L (g j) * y ^ (j : ℕ) := by
      have hsplit : ∑ j : Fin p, algebraMap E L (f j) * y ^ (j : ℕ) =
          algebraMap E L (f i0) + ∑ j ∈ Finset.univ.erase i0, algebraMap E L (f j) * y ^ (j : ℕ) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
        simp [i0]
      rw [hsplit, mul_add, Finset.mul_sum]
      have htail : ∑ j ∈ Finset.univ.erase i0, (y ^ (p - 1) - 1) * (algebraMap E L (f j) * y ^ (j : ℕ)) =
          ∑ j ∈ Finset.univ.erase i0, algebraMap E L (a_tilde * f j) * y ^ (j.1 - 1) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_pos : 1 ≤ j.1 := by
          have hne : j ≠ i0 := (Finset.mem_erase.mp hj).1
          have : j.1 ≠ 0 := fun h => hne (Fin.ext h)
          omega
        have hyj : y ^ (j : ℕ) = y * y ^ (j.1 - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hj_pos]
        rw [hyj, map_mul, ← hy_as]
        have hyp : y ^ (p - 1) * y = y ^ p := by
          rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
        calc (y ^ (p - 1) - 1) * (algebraMap E L (f j) * (y * y ^ (j.1 - 1)))
            = (y ^ (p - 1) * y - y) * algebraMap E L (f j) * y ^ (j.1 - 1) := by ring
          _ = (y ^ p - y) * algebraMap E L (f j) * y ^ (j.1 - 1) := by rw [hyp]
      rw [htail]
      have hilast_mem : ilast ∈ (Finset.univ : Finset (Fin p)).erase i0 :=
        Finset.mem_erase.mpr ⟨fun h => by
          have hv := congrArg Fin.val h; dsimp [i0, ilast] at hv; omega, Finset.mem_univ ilast⟩
      let i1 : Fin p := ⟨1, hp.out.one_lt⟩
      have hi1_mem : i1 ∈ (Finset.univ : Finset (Fin p)).erase i0 :=
        Finset.mem_erase.mpr ⟨fun h => by
          have hv := congrArg Fin.val h; dsimp [i0, i1] at hv; omega, Finset.mem_univ i1⟩
      -- Split `i1` out of LHS `univ.erase i0`, and split `i0, ilast` out of RHS `univ`!
      conv_lhs =>
        rw [← Finset.add_sum_erase ((Finset.univ : Finset (Fin p)).erase i0)
          (fun j : Fin p => algebraMap E L (a_tilde * f j) * y ^ (j.1 - 1)) hi1_mem]
      conv_rhs =>
        rw [← Finset.add_sum_erase Finset.univ (fun j : Fin p => algebraMap E L (g j) * y ^ (j : ℕ))
            (Finset.mem_univ i0),
          ← Finset.add_sum_erase _ _ hilast_mem]
      have hmid_eq : ∑ j ∈ ((Finset.univ : Finset (Fin p)).erase i0).erase i1,
            algebraMap E L (a_tilde * f j) * y ^ (j.1 - 1) =
          ∑ j ∈ ((Finset.univ : Finset (Fin p)).erase i0).erase ilast,
            algebraMap E L (g j) * y ^ (j : ℕ) := by
        refine Finset.sum_bij (fun j _ => ⟨j.1 - 1, by omega⟩) ?_ ?_ ?_ ?_
        · intro j hj
          have hj1 : j.1 ≠ 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
          have hj0 : j.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1 (Fin.ext h)
          refine Finset.mem_erase.mpr ⟨fun h => by
            have hv := congrArg Fin.val h; dsimp [ilast] at hv; omega,
            Finset.mem_erase.mpr ⟨fun h => by
              have hv := congrArg Fin.val h; dsimp [i0] at hv; omega, Finset.mem_univ _⟩⟩
        · intro j₁ hj₁ j₂ hj₂ hEq
          have h10 : j₁.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj₁)).1 (Fin.ext h)
          have h20 : j₂.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj₂)).1 (Fin.ext h)
          have hv := congrArg Fin.val hEq
          dsimp at hv
          exact Fin.ext (by omega)
        · intro j' hj'
          have hjl : j'.1 ≠ p - 1 := fun h => (Finset.mem_erase.mp hj').1 (Fin.ext h)
          have hj0 : j'.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj')).1 (Fin.ext h)
          have hlt : j'.1 + 1 < p := by have := j'.2; omega
          refine ⟨⟨j'.1 + 1, hlt⟩, ?_, Fin.ext (Nat.add_sub_cancel j'.1 1)⟩
          refine Finset.mem_erase.mpr ⟨fun h => by
            have hv := congrArg Fin.val h; dsimp [i1] at hv; omega,
            Finset.mem_erase.mpr ⟨fun h => by
              have hv := congrArg Fin.val h; dsimp [i0] at hv; omega, Finset.mem_univ _⟩⟩
        · intro j hj
          have hj1 : j.1 ≠ 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
          have hj0 : j.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1 (Fin.ext h)
          have hsub0 : j.1 - 1 ≠ 0 := by omega
          have hsubl : j.1 - 1 ≠ p - 1 := by omega
          simp only [g, hsub0, hsubl, ↓reduceDIte]
          have hidx : (⟨j.1 - 1 + 1, by omega⟩ : Fin p) = j :=
            Fin.ext (Nat.sub_add_cancel (show 1 ≤ j.1 by omega))
          rw [hidx]
      rw [hmid_eq]
      have hg0 : g i0 = -f i0 + a_tilde * f i1 := by simp [g, i0, i1]
      have hgl : g ilast = f i0 := by
        have hne : ilast.1 ≠ 0 := by dsimp [ilast]; omega
        simp [g, ilast, hne]
      rw [hg0, hgl]
      simp only [i0, i1, ilast, pow_zero, mul_one, Nat.sub_self, map_add, map_neg]
      ring
    -- Now bound `w (algebraMap E L (g j)) ≤ max 1 (w y * M)` for EVERY `j : Fin p`!
    have hfi0_le : w (algebraMap E L (f i0)) ≤ max 1 (w y * M) := by
      have hsplit : algebraMap E L (f i0) =
          (∑ j : Fin p, algebraMap E L (f j) * y ^ (j : ℕ)) -
          ∑ j ∈ Finset.univ.erase i0, algebraMap E L (f j) * y ^ (j : ℕ) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
        simp [i0]
      rw [hsplit]
      refine (w.map_sub _ _).trans (max_le (hzf.trans (le_max_left _ _)) ?_)
      have hsum_le : ∀ s : Finset (Fin p), i0 ∉ s →
          w (∑ j ∈ s, algebraMap E L (f j) * y ^ (j : ℕ)) ≤ w y * M := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; rw [Finset.sum_empty, Valuation.map_zero]; exact zero_le
        | insert j s hj ih =>
          intro hi0s
          rw [Finset.sum_insert hj]
          have hne0 : j ≠ i0 := fun h => hi0s (h ▸ Finset.mem_insert_self j s)
          have hj_pos : 1 ≤ j.1 := by have : j.1 ≠ 0 := fun h => hne0 (Fin.ext h); omega
          refine (w.map_add _ _).trans (max_le ?_ (ih fun h => hi0s (Finset.mem_insert_of_mem h)))
          rw [Valuation.map_mul, Valuation.map_pow]
          have hyj_le : w y ^ (j : ℕ) ≤ w y := by
            have h1 : w y ^ (j.1 - 1) ≤ 1 := pow_le_one' hy_lt.le (j.1 - 1)
            calc w y ^ (j : ℕ) = w y * w y ^ (j.1 - 1) := by rw [← pow_succ', Nat.sub_add_cancel hj_pos]
              _ ≤ w y * 1 := mul_le_mul_of_nonneg_left h1 zero_le
              _ = w y := mul_one _
          calc w (algebraMap E L (f j)) * w y ^ (j : ℕ)
              ≤ M * w y := mul_le_mul' (hfM j) hyj_le
            _ = w y * M := mul_comm _ _
      exact (hsum_le _ (Finset.notMem_erase i0 _)).trans (le_max_right _ _)
    have hat_le : w (algebraMap E L a_tilde) ≤ w y := by
      rw [← hy_as]
      refine (w.map_sub _ _).trans (max_le ?_ le_rfl)
      rw [Valuation.map_pow]
      have h1 : w y ^ (p - 1) ≤ 1 := pow_le_one' hy_lt.le (p - 1)
      calc w y ^ p = w y * w y ^ (p - 1) := by rw [← pow_succ', Nat.sub_add_cancel hp.out.pos]
        _ ≤ w y * 1 := mul_le_mul_of_nonneg_left h1 zero_le
        _ = w y := mul_one _
    refine ⟨g, fun j => ?_, hmul_id⟩
    dsimp only [g]
    split_ifs with hj0 hjlast
    · rw [map_add, map_neg, map_mul]
      refine (w.map_add _ _).trans (max_le ?_ ?_)
      · rw [Valuation.map_neg]; exact hfi0_le
      · rw [Valuation.map_mul]
        exact (mul_le_mul' hat_le (hfM ⟨1, hp.out.one_lt⟩)).trans (le_max_right _ _)
    · exact hfi0_le
    · rw [map_mul, Valuation.map_mul]
      exact (mul_le_mul' hat_le (hfM ⟨j.1 + 1, by omega⟩)).trans (le_max_right _ _)
  -- Iterate `hstep` `N` times!
  have hiter : ∀ (N : ℕ) (M : Γw),
      (∀ j : Fin p, w (algebraMap E L (c j)) ≤ M) →
      ∃ d : Fin p → E,
        (∀ j : Fin p, w (algebraMap E L (d j)) ≤ max 1 (w y ^ N * M)) ∧
        (y ^ (p - 1) - 1) ^ N * (∑ j : Fin p, algebraMap E L (c j) * y ^ (j : ℕ)) =
          ∑ j : Fin p, algebraMap E L (d j) * y ^ (j : ℕ) := by
    intro N M hcM
    induction N with
    | zero =>
      refine ⟨c, fun j => (hcM j).trans (by simp), by simp⟩
    | succ N ih =>
      obtain ⟨d, hdM, hdeq⟩ := ih
      have hzd : w (∑ j : Fin p, algebraMap E L (d j) * y ^ (j : ℕ)) ≤ 1 := by
        rw [← hdeq, Valuation.map_mul, Valuation.map_pow, hu_unit, one_pow, one_mul]
        exact hz_le
      obtain ⟨g, hgM, hgeq⟩ := hstep d (max 1 (w y ^ N * M)) hdM hzd
      refine ⟨g, fun j => (hgM j).trans ?_, ?_⟩
      · refine max_le (le_max_left _ _) ?_
        rcases le_total (1 : Γw) (w y ^ N * M) with h1 | h1
        · rw [max_eq_right h1, ← mul_assoc, ← pow_succ']
          exact le_max_right _ _
        · rw [max_eq_left h1, mul_one]
          exact hy_lt.le.trans (le_max_left _ _)
      · rw [pow_succ', mul_assoc, hdeq, hgeq]
  -- Pick `M := max_{j < p} w (c j)` and `N` with `w y ^ N * M ≤ 1` via `hArch`!
  obtain ⟨jmax, _, hjmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin p))
    (fun j => w (algebraMap E L (c j))) Finset.univ_nonempty
  let M := w (algebraMap E L (c jmax))
  obtain ⟨N, hN⟩ := hArch (w y) M hy_lt
  obtain ⟨d, hdM, hdeq⟩ := hiter N M (fun j => hjmax j (Finset.mem_univ j))
  exact ⟨hu_unit, N, d, fun j => (hdM j).trans (max_le le_rfl hN), hdeq⟩

/-- **Arbitrary-Depth Standard-Étale Artin–Schreier Tower Preserves Local Power-Series Embeddings:**
By induction on tower depth `k : ℕ`, if `A₀ ≤ ValRing w` admits an injective local embedding
`A₀ →ₐ[K₀] MvPowerSeries (Fin s) K₀` and `y : Fin k → ValRing w` is ANY coupled `k`-step tower
of standard-étale Artin–Schreier steps (`w (y i) < 1`, `y i ^ p - y i ∈ A_i`, irreducible over
`Frac(A_i)`), then the entire top algebra `A_k = A₀[y₀, ..., y_{k-1}]` embeds locally and
injectively into `MvPowerSeries (Fin s) K₀` with the **EXACT SAME** `s`! -/
theorem etale_as_tower_preserves_local_ps_embed
    {K₀ H : Type u} [Field K₀] [Field H] [Algebra K₀ H]
    {Γw : Type v} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation H Γw) [Algebra K₀ (ValRing w)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP H p]
    {s : ℕ} :
    ∀ (k : ℕ) (A : Fin (k + 1) → Subalgebra K₀ (ValRing w)) (y : Fin k → ValRing w),
      (∀ i : Fin k, A i.succ = Algebra.adjoin K₀ ((A i.castSucc : Set (ValRing w)) ∪ {y i})) →
      (∀ i : Fin k, w (y i).1 < 1) →
      (∀ i : Fin k, y i ^ p - y i ∈ A i.castSucc) →
      (∀ i : Fin k, ∀ (r q : A i.castSucc), q ≠ 0 →
        (r.1.1 / q.1.1) ^ p - (r.1.1 / q.1.1) ≠ (y i ^ p - y i).1) →
      (∃ ι₀ : A 0 →ₐ[K₀] MvPowerSeries (Fin s) K₀,
        Function.Injective ι₀ ∧
        ∀ a : A 0, w a.1.1 < 1 ↔ MvPowerSeries.constantCoeff (ι₀ a) = 0) →
      ∃ ι_k : A (Fin.last k) →ₐ[K₀] MvPowerSeries (Fin s) K₀,
        Function.Injective ι_k ∧
        ∀ a : A (Fin.last k), w a.1.1 < 1 ↔ MvPowerSeries.constantCoeff (ι_k a) = 0 := by
  intro k
  induction k with
  | zero =>
    intro A _ _ _ _ _ h0
    exact h0
  | succ k ih =>
    intro A y hstep hy_lt hy_as hno h0
    obtain ⟨ι_k, hιk_inj, hιk_loc⟩ := ih (fun i => A i.castSucc) (fun i => y i.castSucc)
      (fun i => hstep i.castSucc) (fun i => hy_lt i.castSucc) (fun i => hy_as i.castSucc)
      (fun i => hno i.castSucc) h0
    let a_tilde : A (Fin.last k).castSucc := ⟨y (Fin.last k) ^ p - y (Fin.last k), hy_as (Fin.last k)⟩
    obtain ⟨ι_next, hnext_inj, hnext_loc, _⟩ :=
      etale_as_step_extends_local_ps_embed w p (A (Fin.last k).castSucc) ι_k hιk_inj hιk_loc
        (y := y (Fin.last k)) (a_tilde := a_tilde) (hy_lt (Fin.last k)) rfl (hno (Fin.last k))
    have hlast : A (Fin.last (k + 1)) =
        Algebra.adjoin K₀ ((A (Fin.last k).castSucc : Set (ValRing w)) ∪ {y (Fin.last k)}) := by
      have h1 := hstep (Fin.last k)
      simpa using h1
    let eqv : A (Fin.last (k + 1)) ≃ₐ[K₀]
        Algebra.adjoin K₀ ((A (Fin.last k).castSucc : Set (ValRing w)) ∪ {y (Fin.last k)}) :=
      Subalgebra.equivOfEq _ _ hlast
    refine ⟨ι_next.comp eqv.toAlgHom, hnext_inj.comp eqv.injective, fun a => ?_⟩
    exact hnext_loc (eqv a)

/-- **Headline Positive Unwinding Theorem — Non-Birational Arbitrary-Depth AS Defect-Tower `L_{val}(t)`-Transfer:**
Suppose a witness tuple `x : Fin d → H` (realizing a quantifier-free `L_{val}(t)`-formula `φ` in
`(H, vH, tH)`) is unwound by SOME non-birational overfield `E_base ⊆ H` (arbitrary trdeg!) whose
valuation ring has `HasLocalPowerSeriesApprox`, followed by an arbitrary `k`-step coupled tower of
standard-étale Artin–Schreier extensions `y : Fin k → ValRing w` (arising from defect AS steps
shifted into `MaxIdeal w` via `as_defect_shift_to_maxIdeal`!) containing all eliminated integral
chart coordinates `b`.
Then `φ` transfers **UNCONDITIONALLY** from `(H, vH, tH)` to `(K₀, v₀, t₀)`! -/
theorem nonbirational_as_tower_unwind_Lval_transfer
    {K₀ H : Type u} [Field K₀] [Field H] [Algebra K₀ H]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    {ΓH : Type w} [LinearOrderedCommGroupWithZero ΓH]
    {Γw : Type v} [LinearOrderedCommGroupWithZero Γw]
    (v₀ : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v₀)]
    (vH : Valuation H ΓH) [HenselianLocalRing (ValRing vH)]
    (w : Valuation H Γw)
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ H c) = 1)
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP H p]
    {t₀ : K₀}
    (ht₀_ne : v₀ t₀ ≠ 0) (ht₀_lt : v₀ t₀ < 1)
    (ht₀_max : ∀ a : K₀, v₀ a < 1 → v₀ a ≤ v₀ t₀)
    (htH_ne : vH (algebraMap K₀ H t₀) ≠ 0)
    (htH_lt : vH (algebraMap K₀ H t₀) < 1)
    (htH_max : ∀ a : H, vH a < 1 → vH a ≤ vH (algebraMap K₀ H t₀))
    (hLargeK₀ : IsLargeField K₀)
    (hLargeLaurent : ∀ (L : Type u) [Field L], IsLargeField (LaurentSeries L))
    {m d : ℕ} (y : Fin m → K₀) (x : Fin d → H) (φ : ValQFFormula m d)
    (hφ : φ.eval vH (algebraMap K₀ H t₀) (algebraMap K₀ H ∘ y) x)
    (hUnwind :
      letI : Algebra K₀ (ValRing w) :=
        RingHom.toAlgebra
          { toFun := fun c => ⟨algebraMap K₀ H c, by
              by_cases hc : c = 0
              · rw [hc, map_zero]; exact (ValRing w).zero_mem
              · exact (htriv c hc).le⟩
            map_one' := Subtype.ext (map_one _)
            map_mul' := fun a b => Subtype.ext (map_mul _ a b)
            map_zero' := Subtype.ext (map_zero _)
            map_add' := fun a b => Subtype.ext (map_add _ a b) };
      ∀ (n : ℕ) (b : Fin n → ValRing w),
        ∃ (k s : ℕ) (A : Fin (k + 1) → Subalgebra K₀ (ValRing w)) (yt : Fin k → ValRing w),
          (∀ i : Fin k, A i.succ = Algebra.adjoin K₀ ((A i.castSucc : Set (ValRing w)) ∪ {yt i})) ∧
          (∀ i : Fin k, w (yt i).1 < 1) ∧
          (∀ i : Fin k, yt i ^ p - yt i ∈ A i.castSucc) ∧
          (∀ i : Fin k, ∀ (r q : A i.castSucc), q ≠ 0 →
            (r.1.1 / q.1.1) ^ p - (r.1.1 / q.1.1) ≠ (yt i ^ p - yt i).1) ∧
          (∃ ι₀ : A 0 →ₐ[K₀] MvPowerSeries (Fin s) K₀,
            Function.Injective ι₀ ∧
            ∀ a : A 0, w a.1.1 < 1 ↔ MvPowerSeries.constantCoeff (ι₀ a) = 0) ∧
          (∀ j : Fin n, b j ∈ A (Fin.last k))) :
    ∃ x' : Fin d → K₀, φ.eval v₀ t₀ y x' := by
  refine indSmooth_Lval_transfer v₀ vH w htriv p ht₀_ne ht₀_lt ht₀_max htH_ne htH_lt htH_max
    hLargeK₀ hLargeLaurent ?_ y x φ hφ
  intro n b
  obtain ⟨k, s, A, yt, hstep, hyt_lt, hyt_as, hno, h0, hbA⟩ := hUnwind n b
  let : Algebra K₀ (ValRing w) :=
    RingHom.toAlgebra
      { toFun := fun c => ⟨algebraMap K₀ H c, by
          by_cases hc : c = 0
          · rw [hc, map_zero]; exact (ValRing w).zero_mem
          · exact (htriv c hc).le⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun a b => Subtype.ext (map_mul _ a b)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun a b => Subtype.ext (map_add _ a b) }
  obtain ⟨ι_k, hιk_inj, _⟩ :=
    etale_as_tower_preserves_local_ps_embed w p k A yt hstep hyt_lt hyt_as hno h0
  exact ⟨A (Fin.last k), s, (mvPowerSeriesToIterLaurent K₀ s).comp ι_k,
    (mvPowerSeriesToIterLaurent_injective K₀ s).comp hιk_inj, hbA⟩

end EtaleASTowerPowerSeriesUnwinding

/-! ## Section 3: Concrete Non-Birational Unwinding Classes -/

section ConcreteDefectUnwinding

/-- **Exact Kuhlmann Finite-Stage Telescoping Identity (ALL Primes `p ≥ 2`, ALL `N ≥ 1`):**
For `π_N : F` (`π_N ≠ 0`) and `e_N := ∑_{k < N} π_N^(-p^k)`,
we have `e_N^p - e_N = π_N^(-p^N) - π_N⁻¹`! -/
theorem kuhlmann_finiteStage_telescope
    {F : Type*} [Field F] (p : ℕ) [hp : Fact p.Prime] [CharP F p]
    (π_N : F) (N : ℕ) :
    let e_N : F := ∑ k ∈ Finset.range N, (π_N ^ (p ^ k))⁻¹
    e_N ^ p - e_N = (π_N ^ (p ^ N))⁻¹ - π_N⁻¹ := by
  dsimp only
  induction N with
  | zero =>
    simp [zero_pow hp.out.ne_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, add_pow_char]
    have hpow : ((π_N ^ (p ^ N))⁻¹) ^ p = (π_N ^ (p ^ (N + 1)))⁻¹ := by
      rw [inv_pow, ← pow_mul, pow_succ]
    rw [hpow]
    calc (∑ k ∈ Finset.range N, (π_N ^ (p ^ k))⁻¹) ^ p + (π_N ^ (p ^ (N + 1)))⁻¹ -
          ((∑ k ∈ Finset.range N, (π_N ^ (p ^ k))⁻¹) + (π_N ^ (p ^ N))⁻¹)
        = ((∑ k ∈ Finset.range N, (π_N ^ (p ^ k))⁻¹) ^ p -
            (∑ k ∈ Finset.range N, (π_N ^ (p ^ k))⁻¹)) +
            (π_N ^ (p ^ (N + 1)))⁻¹ - (π_N ^ (p ^ N))⁻¹ := by ring
      _ = ((π_N ^ (p ^ N))⁻¹ - π_N⁻¹) + (π_N ^ (p ^ (N + 1)))⁻¹ - (π_N ^ (p ^ N))⁻¹ := by rw [ih]
      _ = (π_N ^ (p ^ (N + 1)))⁻¹ - π_N⁻¹ := by ring

/-- **Absolute `K₀`-Unwinding of Kuhlmann Artin–Schreier Defect (`K₀(π_N, z)` Smooth 1D Chart!):**
Even though `K(z)/K` (`K = K₀(ε^{1/p^∞})`, `z^p - z = ε⁻¹`) is a genuine degree-`p` Artin–Schreier
defect extension (non-ind-smooth over `O_{K, w}`!), breaking out of `O_{K, w}` over `K₀` unwinds
EVERY finite stage `K₀(π_N, z)` (`π_N^{p^N} = ε`) into a 1-dimensional smooth localized polynomial
ring `K₀[v_N]_{(1 - v_N^{p-1})}` via `v_N := (z - e_N)⁻¹`:
1. `w v_N < 1` and `w (1 - v_N^{p-1}) = 1` (unit denominator!),
2. `π_N = v_N^p / (1 - v_N^{p-1})` and `ε = (v_N^p / (1 - v_N^{p-1}))^{p^N}`! -/
theorem kuhlmann_finiteStage_z_smooth_param
    {F : Type*} [Field F] {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation F Γw) (p : ℕ) [hp : Fact p.Prime] [CharP F p]
    {ε π_N z : F} {N : ℕ}
    (hπ_ne : π_N ≠ 0) (hπ_lt : w π_N < 1)
    (hπ_pow : π_N ^ (p ^ N) = ε)
    (hz : z ^ p - z = ε⁻¹) :
    let e_N : F := ∑ k ∈ Finset.range N, (π_N ^ (p ^ k))⁻¹
    let v_N : F := (z - e_N)⁻¹
    w v_N < 1 ∧ w (1 - v_N ^ (p - 1)) = 1 ∧
      π_N = v_N ^ p / (1 - v_N ^ (p - 1)) ∧
      ε = (v_N ^ p / (1 - v_N ^ (p - 1))) ^ (p ^ N) := by
  intro e_N v_N
  have hze : (z - e_N) ^ p - (z - e_N) = π_N⁻¹ := by
    rw [sub_pow_char]
    have htel := kuhlmann_finiteStage_telescope p π_N N
    rw [hπ_pow] at htel
    calc z ^ p - e_N ^ p - (z - e_N)
        = (z ^ p - z) - (e_N ^ p - e_N) := by ring
      _ = ε⁻¹ - (ε⁻¹ - π_N⁻¹) := by rw [hz, htel]
      _ = π_N⁻¹ := by ring
  have hπinv_gt : 1 < w π_N⁻¹ := by
    rw [map_inv₀]
    exact one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hπ_ne)) |>.mpr hπ_lt
  have ⟨hze_gt, _, hvN_lt⟩ := artinSchreier_pole_forces_val_gt_one w p hze hπinv_gt
  have hze_ne : z - e_N ≠ 0 := by
    intro h0; rw [h0, Valuation.map_zero] at hze_gt; exact not_lt_of_ge zero_le hze_gt
  have hvN_ne : v_N ≠ 0 := inv_ne_zero hze_ne
  have hp1_ne : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.out.one_lt
  have hvpow_lt : w (v_N ^ (p - 1)) < 1 := by
    rw [Valuation.map_pow]; exact pow_lt_one₀ zero_le hvN_lt hp1_ne
  have hden_unit : w (1 - v_N ^ (p - 1)) = 1 := by
    rw [sub_eq_add_neg, w.map_add_of_distinct_val (by rw [Valuation.map_one, Valuation.map_neg]; exact hvpow_lt.ne'),
      Valuation.map_one, Valuation.map_neg, max_eq_left hvpow_lt.le]
  have hden_ne : 1 - v_N ^ (p - 1) ≠ 0 := by
    intro h0; rw [h0, Valuation.map_zero] at hden_unit; exact zero_ne_one hden_unit
  have hpi_eq : π_N = v_N ^ p / (1 - v_N ^ (p - 1)) := by
    have hmul : π_N * (1 - v_N ^ (p - 1)) = v_N ^ p := by
      have h1 : (v_N⁻¹) ^ p - v_N⁻¹ = π_N⁻¹ := by simpa [v_N] using hze
      have hvp_ne : v_N ^ p ≠ 0 := pow_ne_zero p hvN_ne
      have hsub : 1 - v_N ^ (p - 1) = v_N ^ p * ((v_N⁻¹) ^ p - v_N⁻¹) := by
        have hvp : v_N ^ p = v_N ^ (p - 1) * v_N := by
          rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
        rw [mul_sub, ← mul_pow, mul_inv_cancel₀ hvN_ne, one_pow, hvp, mul_assoc,
          mul_inv_cancel₀ hvN_ne, mul_one]
      rw [hsub, h1]
      calc π_N * (v_N ^ p * π_N⁻¹) = (π_N * π_N⁻¹) * v_N ^ p := by ring
        _ = 1 * v_N ^ p := by rw [mul_inv_cancel₀ hπ_ne]
        _ = v_N ^ p := one_mul _
    exact eq_div_of_mul_eq hden_ne hmul
  refine ⟨hvN_lt, hden_unit, hpi_eq, ?_⟩
  rw [← hπ_pow, hpi_eq]

/-- **Absolute `K₀`-Unwinding of the Popescu Counterexample (`K₀(π_N, u)` Standard-Étale 2D Chart!):**
Even though `V ⊂ V' = O_{K(u), w}` (`u = z - η`, `X₁ = ε⁻¹(u^p - u - ε⁻¹)`) FAILS relative
ind-smoothness over `V = O_{K, w}` (Section 4), breaking out of `V` over `K₀` unwinds EVERY finite
stage `K₀(π_N, u)` (`N ≥ 1`) into a **2D standard-étale (smooth!) `K₀`-algebra** over `K₀[v_N, X₁]`:
setting `v_N := (u - e_N)⁻¹`, the polynomial
`H(T) := T * (1 - v_N^{p-1} - T^{p^N} * v_N^p * X₁) - v_N^p` satisfies:
1. `H(π_N) = 0`,
2. **Unit Jacobian derivative `w (H'(π_N) - 1) < 1` (hence `w (H'(π_N)) = 1`) for ALL primes `p ≥ 2`**,
3. `1 - v_N^{p-1} - π_N^{p^N} v_N^p X₁` is a unit in `ValRing w`, AND
4. `π_N / v_N = v_N^{p-1} / (1 - v_N^{p-1} - π_N^{p^N} v_N^p X₁)` is directly integral in the
   localized étale chart! -/
theorem kuhlmann_finiteStage_u_etale_jacobian_unit
    {F : Type*} [Field F] {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation F Γw) (p : ℕ) [hp : Fact p.Prime] [CharP F p]
    {ε π_N u X₁ : F} {N : ℕ} (hN : 1 ≤ N)
    (hπ_ne : π_N ≠ 0) (hπ_lt : w π_N < 1)
    (hπ_pow : π_N ^ (p ^ N) = ε)
    (hX₁_le : w X₁ ≤ 1)
    (hu_eq : u ^ p - u - ε⁻¹ = ε * X₁) :
    let e_N : F := ∑ k ∈ Finset.range N, (π_N ^ (p ^ k))⁻¹
    let v_N : F := (u - e_N)⁻¹
    let H : Polynomial F :=
      Polynomial.X * (Polynomial.C (1 - v_N ^ (p - 1)) -
        Polynomial.X ^ (p ^ N) * Polynomial.C (v_N ^ p * X₁)) - Polynomial.C (v_N ^ p)
    w v_N < 1 ∧
      H.eval π_N = 0 ∧
      w (H.derivative.eval π_N - 1) < 1 ∧
      w (H.derivative.eval π_N) = 1 ∧
      w (1 - v_N ^ (p - 1) - ε * v_N ^ p * X₁) = 1 ∧
      π_N / v_N = v_N ^ (p - 1) / (1 - v_N ^ (p - 1) - ε * v_N ^ p * X₁) := by
  intro e_N v_N H
  have hue : (u - e_N) ^ p - (u - e_N) = π_N⁻¹ + ε * X₁ := by
    rw [sub_pow_char]
    have htel := kuhlmann_finiteStage_telescope p π_N N
    rw [hπ_pow] at htel
    calc u ^ p - e_N ^ p - (u - e_N)
        = (u ^ p - u - ε⁻¹) + ε⁻¹ - (e_N ^ p - e_N) := by ring
      _ = ε * X₁ + ε⁻¹ - (ε⁻¹ - π_N⁻¹) := by rw [hu_eq, htel]
      _ = π_N⁻¹ + ε * X₁ := by ring
  have hε_lt : w ε < 1 := by
    rw [← hπ_pow, Valuation.map_pow]
    exact pow_lt_one₀ zero_le hπ_lt (pow_ne_zero N hp.out.ne_zero)
  have hεX_lt : w (ε * X₁) < 1 := by
    rw [Valuation.map_mul]
    exact (mul_le_mul_of_nonneg_left hX₁_le zero_le).trans_lt (by simpa using hε_lt)
  have hπinv_gt : 1 < w π_N⁻¹ := by
    rw [map_inv₀]
    exact (one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hπ_ne))).mpr hπ_lt
  have hrhs_gt : 1 < w (π_N⁻¹ + ε * X₁) := by
    have hlt : w (ε * X₁) < w π_N⁻¹ := hεX_lt.trans hπinv_gt
    rw [w.map_add_of_distinct_val hlt.ne', max_eq_left hlt.le]
    exact hπinv_gt
  have ⟨hue_gt, _, hvN_lt⟩ := artinSchreier_pole_forces_val_gt_one w p hue hrhs_gt
  have hue_ne : u - e_N ≠ 0 := by
    intro h0; rw [h0, Valuation.map_zero] at hue_gt; exact not_lt_of_ge zero_le hue_gt
  have hvN_ne : v_N ≠ 0 := inv_ne_zero hue_ne
  have hp1_ne : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.out.one_lt
  have hvpm1_lt : w (v_N ^ (p - 1)) < 1 := by
    rw [Valuation.map_pow]; exact pow_lt_one₀ zero_le hvN_lt hp1_ne
  have hvp_lt : w (v_N ^ p) < 1 := by
    rw [Valuation.map_pow]; exact pow_lt_one₀ zero_le hvN_lt hp.out.ne_zero
  have hεvpX_lt : w (ε * v_N ^ p * X₁) < 1 := by
    rw [Valuation.map_mul, Valuation.map_mul]
    calc w ε * w (v_N ^ p) * w X₁
        ≤ w ε * 1 * 1 := mul_le_mul' (mul_le_mul_of_nonneg_left hvp_lt.le zero_le) hX₁_le
      _ = w ε := by simp
      _ < 1 := hε_lt
  have hsmall_lt : w (v_N ^ (p - 1) + ε * v_N ^ p * X₁) < 1 :=
    (w.map_add _ _).trans_lt (max_lt hvpm1_lt hεvpX_lt)
  have hden_unit : w (1 - v_N ^ (p - 1) - ε * v_N ^ p * X₁) = 1 := by
    have hrew : 1 - v_N ^ (p - 1) - ε * v_N ^ p * X₁ = 1 + -(v_N ^ (p - 1) + ε * v_N ^ p * X₁) := by ring
    rw [hrew, w.map_add_of_distinct_val (by rw [Valuation.map_one, Valuation.map_neg]; exact hsmall_lt.ne'),
      Valuation.map_one, Valuation.map_neg, max_eq_left hsmall_lt.le]
  have hden_ne : 1 - v_N ^ (p - 1) - ε * v_N ^ p * X₁ ≠ 0 := by
    intro h0; rw [h0, Valuation.map_zero] at hden_unit; exact zero_ne_one hden_unit
  have hmul_eq : π_N * (1 - v_N ^ (p - 1) - ε * v_N ^ p * X₁) = v_N ^ p := by
    have h1 : (v_N⁻¹) ^ p - v_N⁻¹ = π_N⁻¹ + ε * X₁ := by simpa [v_N] using hue
    have hvp : v_N ^ p = v_N ^ (p - 1) * v_N := by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
    have hsub : 1 - v_N ^ (p - 1) = v_N ^ p * ((v_N⁻¹) ^ p - v_N⁻¹) := by
      rw [mul_sub, ← mul_pow, mul_inv_cancel₀ hvN_ne, one_pow, hvp, mul_assoc,
        mul_inv_cancel₀ hvN_ne, mul_one]
    have h2 : 1 - v_N ^ (p - 1) - ε * v_N ^ p * X₁ = v_N ^ p * π_N⁻¹ := by
      rw [hsub, h1]; ring
    rw [h2]
    calc π_N * (v_N ^ p * π_N⁻¹) = (π_N * π_N⁻¹) * v_N ^ p := by ring
      _ = 1 * v_N ^ p := by rw [mul_inv_cancel₀ hπ_ne]
      _ = v_N ^ p := one_mul _
  have hHeval : H.eval π_N = 0 := by
    simp only [H, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_pow, hπ_pow]
    have hrew : π_N * (1 - v_N ^ (p - 1) - ε * (v_N ^ p * X₁)) - v_N ^ p =
        π_N * (1 - v_N ^ (p - 1) - ε * v_N ^ p * X₁) - v_N ^ p := by ring
    rw [hrew, hmul_eq, sub_self]
  -- Compute H'(π_N): since `p ∣ p^N` (as `N ≥ 1`), `(p^N + 1 : F) = 1` in `CharP F p`!
  have hpN_zero : ((p ^ N : ℕ) : F) = 0 := by
    rw [CharP.cast_eq_zero_iff F p]
    exact dvd_pow_self p (by omega)
  have hH_rew : H = Polynomial.C (1 - v_N ^ (p - 1)) * Polynomial.X -
      Polynomial.C (v_N ^ p * X₁) * Polynomial.X ^ (p ^ N + 1) - Polynomial.C (v_N ^ p) := by
    dsimp only [H]; rw [pow_succ]; ring
  have hHderiv : H.derivative.eval π_N = 1 - v_N ^ (p - 1) - ε * v_N ^ p * X₁ := by
    rw [hH_rew]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_X, Polynomial.derivative_X_pow, zero_mul, zero_add, mul_one,
      sub_zero, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    have hcast : ((p ^ N + 1 : ℕ) : F) = 1 := by
      rw [Nat.cast_add, hpN_zero, zero_add, Nat.cast_one]
    rw [hcast, Nat.add_sub_cancel, hπ_pow]
    ring
  have hderiv_sub : w (H.derivative.eval π_N - 1) < 1 := by
    rw [hHderiv]
    have hrew : 1 - v_N ^ (p - 1) - ε * v_N ^ p * X₁ - 1 = -(v_N ^ (p - 1) + ε * v_N ^ p * X₁) := by ring
    rw [hrew, Valuation.map_neg]
    exact hsmall_lt
  have hderiv_unit : w (H.derivative.eval π_N) = 1 := by
    rw [hHderiv]; exact hden_unit
  have hdiv_eq : π_N / v_N = v_N ^ (p - 1) / (1 - v_N ^ (p - 1) - ε * v_N ^ p * X₁) := by
    rw [div_eq_div_iff hvN_ne hden_ne, hmul_eq, ← pow_succ, Nat.sub_add_cancel hp.out.pos]
  exact ⟨hvN_lt, hHeval, hderiv_sub, hderiv_unit, hden_unit, hdiv_eq⟩

/-- **Mac Lane `p`-Independence Collapse of Pure `p`-Power Polynomial Equations in `(H*, w)`:**
Over any char-`p` field `E` with `t₀ ∉ E^p` (such as `H*` or any coarsening residue field
`ResField w₁` from `W8Dim4WallReduction.not_pth_power_t_in_coarsening_residue`), any relation
`z^p = ∑_{i < p} (P_i(x̄))^p * t₀^i` forces `P_i(x̄) = 0` for all `i ≥ 1` and `z = P_0(x̄)`!
Hence no nontrivial purely inseparable extension can arise from pure `p`-th-power polynomials. -/
theorem pth_power_poly_collapses_of_not_pth_pow
    {E : Type*} [Field E] (p : ℕ) [hp : Fact p.Prime] [CharP E p]
    {t₀ : E} (ht₀ : ∀ x : E, x ^ p ≠ t₀)
    (a : Fin p → E) (z : E)
    (heq : z ^ p = ∑ i : Fin p, a i ^ p * t₀ ^ (i : ℕ)) :
    z = a ⟨0, hp.out.pos⟩ ∧ ∀ i : Fin p, i.1 ≠ 0 → a i = 0 := by
  let i0 : Fin p := ⟨0, hp.out.pos⟩
  let c : Fin p → E := fun i => if i = i0 then a i - z else a i
  have hsum : ∑ i : Fin p, c i ^ p * t₀ ^ (i : ℕ) = 0 := by
    have hsplit_c := (Finset.add_sum_erase Finset.univ (fun i : Fin p => c i ^ p * t₀ ^ (i : ℕ))
      (Finset.mem_univ i0)).symm
    have hsplit_a := (Finset.add_sum_erase Finset.univ (fun i : Fin p => a i ^ p * t₀ ^ (i : ℕ))
      (Finset.mem_univ i0)).symm
    rw [hsplit_c]
    have hrest : ∑ i ∈ Finset.univ.erase i0, c i ^ p * t₀ ^ (i : ℕ) =
        ∑ i ∈ Finset.univ.erase i0, a i ^ p * t₀ ^ (i : ℕ) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
      simp [c, hne]
    rw [hrest]
    simp only [c, ↓reduceIte, sub_pow_char]
    have ht0_i0 : t₀ ^ (i0 : ℕ) = 1 := by simp [i0]
    rw [ht0_i0, mul_one]
    have ha0 : a i0 ^ p * t₀ ^ (i0 : ℕ) = a i0 ^ p := by simp [i0]
    rw [hsplit_a, ha0] at heq
    rw [heq]; ring
  have hall := linearIndep_pow_of_not_pth_pow p ht₀ c hsum
  refine ⟨?_, fun i hi => ?_⟩
  · have h0 := hall i0
    simp only [c, ↓reduceIte] at h0
    exact (sub_eq_zero.mp h0).symm
  · have hi0 : i ≠ i0 := fun h => hi (congrArg Fin.val h)
    have h := hall i
    simpa [c, hi0] using h

/-- **Linear Unwinding of Ramified Singular CI `X^p = ε Y^p` (`Y ≠ 0`):**
In any field of char `p`, any solution `(X, Y, ε)` of the singular hypersurface `X^p = ε Y^p` with
`Y ≠ 0` forces `ε = π^p` (`π := X / Y`) and unwinds linearly into `X = π Y, ε = π^p`! -/
theorem ramified_pth_root_unwinds_linear
    {F : Type*} [Field F] (p : ℕ)
    {X Y ε : F} (hY : Y ≠ 0) (heq : X ^ p = ε * Y ^ p) :
    ∃ π : F, ε = π ^ p ∧ X = π * Y := by
  refine ⟨X / Y, ?_, ?_⟩
  · rw [div_pow, eq_div_iff (pow_ne_zero p hY)]
    exact heq.symm
  · exact (div_mul_cancel₀ X hY).symm

/-- **Purely Inseparable Defect Unwinding Inside `PowerSeries K₀`:**
Over any field `K₀` of char `p`, if `z : PowerSeries K₀` (`a := z^p`) creates a purely inseparable
defect extension `K₀(ε, a) ⊂ K₀(ε, z) ⊂ K₀((ε))`, then EVERY quotient `f(ε, z) / g(ε, z) ∈ K₀[[ε]]`
clears directly into a localized polynomial ring `K₀[ε, y]_{P_G}` with nonvanishing `K₀`-rational
residue point via `powerSeries_truncation_smooth_clearance`! -/
theorem insep_defect_powerSeries_unwind
    {K₀ : Type*} [Field K₀] (z : PowerSeries K₀)
    (f g : MvPolynomial (Fin 2) K₀) (m : ℕ)
    (hg_dvd : PowerSeries.X ^ m ∣ MvPolynomial.aeval (Fin.cons PowerSeries.X (fun _ : Fin 1 => z)) g)
    (hg_ord : PowerSeries.constantCoeff (Classical.choose hg_dvd) ≠ 0)
    (hf_dvd : PowerSeries.X ^ m ∣ MvPolynomial.aeval (Fin.cons PowerSeries.X (fun _ : Fin 1 => z)) f) :
    ∃ (N : ℕ) (a : Polynomial K₀) (y : PowerSeries K₀)
      (P_F P_G : MvPolynomial (Fin 2) K₀),
      z = (a : PowerSeries K₀) + PowerSeries.X ^ N * y ∧
      MvPolynomial.aeval (Fin.cons PowerSeries.X (fun _ : Fin 1 => z)) f =
        PowerSeries.X ^ m * MvPolynomial.aeval (Fin.cons PowerSeries.X (fun _ : Fin 1 => y)) P_F ∧
      MvPolynomial.aeval (Fin.cons PowerSeries.X (fun _ : Fin 1 => z)) g =
        PowerSeries.X ^ m * MvPolynomial.aeval (Fin.cons PowerSeries.X (fun _ : Fin 1 => y)) P_G ∧
      PowerSeries.constantCoeff
        (MvPolynomial.aeval (Fin.cons PowerSeries.X (fun _ : Fin 1 => y)) P_G) ≠ 0 := by
  obtain ⟨N, a, y, P_F, P_G, htr, hPF, hPG, hnz⟩ :=
    powerSeries_truncation_smooth_clearance (fun _ : Fin 1 => z) f g m hg_dvd hg_ord hf_dvd
  have hy_eq : (fun _ : Fin 1 => y 0) = y := by ext i; fin_cases i; rfl
  refine ⟨N, a 0, y 0, P_F, P_G, htr 0, ?_, ?_, ?_⟩
  · simpa [hy_eq] using hPF
  · simpa [hy_eq] using hPG
  · simpa [hy_eq] using hnz

/-- **Divisible Coarse Value-Group Tame `m`-th Root Unwinding inside `(H*, w)`:**
For ANY Henselian valued field `(H, w)` over `K₀` with residue field `k_w(H) = K₀`
(`IsResiduePreservingVal K₀ H w`) and `m`-divisible coarse value group (`p ∤ m`, satisfied by
`(H*, stdCoarsen)` via `FerociousAKE.coarseGroup_divisible_stdCoarsen`!), EVERY nonzero `x : H`
decomposes non-birationally inside `H` as `x = c₀ * σ ^ m` with `c₀ ∈ K₀ˣ` and `σ ∈ H`! -/
theorem divisible_coarse_tame_root_decomp
    {K₀ H : Type*} [Field K₀] [Field H] [Algebra K₀ H]
    {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation H Γw) [HenselianLocalRing (ValRing w)]
    (p m : ℕ) [hp : Fact p.Prime] [CharP H p]
    (hm_ne : m ≠ 0) (hndvd : ¬ p ∣ m)
    (hres : IsResiduePreservingVal K₀ H w)
    (hdiv : ∀ x : H, x ≠ 0 → ∃ σ : H, w σ ^ m = w x)
    {x : H} (hx : x ≠ 0) :
    ∃ (c₀ : K₀) (σ : H), c₀ ≠ 0 ∧ x = algebraMap K₀ H c₀ * σ ^ m := by
  obtain ⟨σ₀, hσ₀⟩ := hdiv x hx
  have hσ₀_ne : σ₀ ≠ 0 := by
    intro h0; rw [h0, Valuation.map_zero, zero_pow hm_ne] at hσ₀
    exact (Valuation.ne_zero_iff w).mpr hx hσ₀.symm
  have hratio_val : w (x / σ₀ ^ m) = 1 := by
    rw [map_div₀, Valuation.map_pow, hσ₀, div_self ((Valuation.ne_zero_iff w).mpr hx)]
  obtain ⟨c₀, hc₀⟩ := hres.2 (x / σ₀ ^ m) hratio_val.le
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0; rw [h0, map_zero, sub_zero, hratio_val] at hc₀; exact lt_irrefl 1 hc₀
  have hc₀_val : w (algebraMap K₀ H c₀) = 1 := hres.1 c₀ hc₀_ne
  let a : H := (x / σ₀ ^ m - algebraMap K₀ H c₀) / algebraMap K₀ H c₀
  have ha_lt : w a < 1 := by
    rw [map_div₀, hc₀_val, div_one]; exact hc₀
  obtain ⟨u, ⟨hu_pow, _⟩, _⟩ :=
    exists_unique_pow_eq_one_add_of_charP w p hm_ne hndvd ha_lt
  refine ⟨c₀, σ₀ * u.1, hc₀_ne, ?_⟩
  have h1a : 1 + a = (x / σ₀ ^ m) / algebraMap K₀ H c₀ := by
    dsimp only [a]
    have hne : algebraMap K₀ H c₀ ≠ 0 := (map_ne_zero_iff _ (algebraMap K₀ H).injective).mpr hc₀_ne
    field_simp [hne]; ring
  rw [mul_pow, hu_pow, h1a]
  have hne : algebraMap K₀ H c₀ ≠ 0 := (map_ne_zero_iff _ (algebraMap K₀ H).injective).mpr hc₀_ne
  have hσp : σ₀ ^ m ≠ 0 := pow_ne_zero m hσ₀_ne
  field_simp [hne, hσp]

private lemma finset_sum_pow_char {R : Type*} [CommRing R] (p : ℕ) [hp : Fact p.Prime] [CharP R p]
    {ι : Type*} (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow hp.out.ne_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_pow_char, ih, Finset.sum_insert ha]

/-- **Selective `p`-Basis Non-Birational Unwinding of Bilinear Pure-Inseparable Hypersurfaces
(All Primes `p ≥ 2`, crediting `dreamer-bee-w9` `#77`):**
Over ANY char-`p` field `E` with `t₀ ∉ E^p`, suppose `U = ∑_{i<p} u_i^p t₀^i` and
`V = ∑_{j<p} v_j^p t₀^j` are Cartier `p`-basis expansions in a non-birational overfield `E`.
Then the singular bilinear pure-inseparable hypersurface
`X₀^p + ∑_{k=1}^{p-1} t₀^k X_k^p + U * V = 0` (at `p = 2`: `Z^2 + t₀ X^2 + U V = 0`)
**UNWINDS COMPLETELY** into the explicit free smooth polynomial chart
`X_k = -P_k(u, v)` (`k : Fin p`)! -/
theorem selective_pBasis_unwind_bilinear_ci
    {E : Type*} [Field E] (p : ℕ) [hp : Fact p.Prime] [CharP E p]
    {t₀ : E} (ht₀ : ∀ x : E, x ^ p ≠ t₀)
    (u v X : Fin p → E) :
    let U : E := ∑ i : Fin p, u i ^ p * t₀ ^ (i : ℕ)
    let V : E := ∑ j : Fin p, v j ^ p * t₀ ^ (j : ℕ)
    let P : Fin p → E := fun k =>
      ∑ i : Fin p, ∑ j : Fin p,
        if (i.1 + j.1) % p = k.1 then
          (if i.1 + j.1 < p then u i * v j else t₀ * (u i * v j))
        else 0
    (∑ k : Fin p, X k ^ p * t₀ ^ (k : ℕ)) + U * V = 0 ↔ ∀ k : Fin p, X k = -P k := by
  intro U V P
  have hUV : U * V = ∑ k : Fin p, P k ^ p * t₀ ^ (k : ℕ) := by
    have hRHS : ∑ k : Fin p, P k ^ p * t₀ ^ (k : ℕ) =
        ∑ i : Fin p, ∑ j : Fin p,
          ∑ k : Fin p,
            (if (i.1 + j.1) % p = k.1 then
              (if i.1 + j.1 < p then u i * v j else t₀ * (u i * v j))
            else 0) ^ p * t₀ ^ (k : ℕ) := by
      have h1 : ∀ k : Fin p, P k ^ p * t₀ ^ (k : ℕ) =
          ∑ i : Fin p, ∑ j : Fin p,
            (if (i.1 + j.1) % p = k.1 then
              (if i.1 + j.1 < p then u i * v j else t₀ * (u i * v j))
            else 0) ^ p * t₀ ^ (k : ℕ) := by
        intro k
        dsimp only [P]
        rw [finset_sum_pow_char p, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [finset_sum_pow_char p, Finset.sum_mul]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
    rw [hRHS]
    dsimp only [U, V]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    let k₀ : Fin p := ⟨(i.1 + j.1) % p, Nat.mod_lt _ hp.out.pos⟩
    rw [Finset.sum_eq_single k₀]
    · simp only [k₀, ↓reduceIte]
      by_cases hlt : i.1 + j.1 < p
      · simp only [hlt, ↓reduceIte, Nat.mod_eq_of_lt hlt, mul_pow, pow_add]
        ring
      · simp only [hlt, ↓reduceIte, mul_pow]
        have hge : p ≤ i.1 + j.1 := le_of_not_gt hlt
        have hlt2 : i.1 + j.1 < p + p := by omega
        have hmod : (i.1 + j.1) % p = i.1 + j.1 - p := by
          have h1 : i.1 + j.1 = p + (i.1 + j.1 - p) := by omega
          conv_lhs => rw [h1]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have hpow : t₀ ^ p * t₀ ^ (i.1 + j.1 - p) = t₀ ^ i.1 * t₀ ^ j.1 := by
          rw [← pow_add, ← pow_add, Nat.add_sub_of_le hge]
        calc u i ^ p * t₀ ^ i.1 * (v j ^ p * t₀ ^ j.1)
            = u i ^ p * v j ^ p * (t₀ ^ i.1 * t₀ ^ j.1) := by ring
          _ = u i ^ p * v j ^ p * (t₀ ^ p * t₀ ^ (i.1 + j.1 - p)) := by rw [hpow]
          _ = t₀ ^ p * (u i ^ p * v j ^ p) * t₀ ^ (i.1 + j.1 - p) := by ring
    · intro k _ hk
      have hne : (i.1 + j.1) % p ≠ k.1 := fun heq => hk (Fin.ext heq.symm)
      simp [hne, zero_pow hp.out.ne_zero]
    · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
  have hcomb : (∑ k : Fin p, X k ^ p * t₀ ^ (k : ℕ)) + U * V =
      ∑ k : Fin p, (X k + P k) ^ p * t₀ ^ (k : ℕ) := by
    rw [hUV, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [add_pow_char]; ring
  rw [hcomb]
  constructor
  · intro h0 k
    obtain ⟨hz0, hrest⟩ := pth_power_poly_collapses_of_not_pth_pow p ht₀
      (fun k => X k + P k) 0 (by rw [zero_pow hp.out.ne_zero]; exact h0.symm)
    by_cases hk0 : k.1 = 0
    · have hkeq : k = ⟨0, hp.out.pos⟩ := Fin.ext hk0
      rw [hkeq]
      exact eq_neg_of_add_eq_zero_left hz0.symm
    · exact eq_neg_of_add_eq_zero_left (hrest k hk0)
  · intro hneg
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [hneg k, neg_add_cancel, zero_pow hp.out.ne_zero, zero_mul]

/-- Iterated Artin–Schreier operator `℘^n(x)` (`℘^0(x) = x`, `℘^{n+1}(x) = ℘^n(x)^p - ℘^n(x)`). -/
def wpIter {R : Type*} [Ring R] (p : ℕ) : ℕ → R → R
  | 0, x => x
  | n + 1, x => wpIter p n x ^ p - wpIter p n x

private lemma wpIter_sub {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] :
    ∀ (n : ℕ) (x y : R), wpIter p n (x - y) = wpIter p n x - wpIter p n y
  | 0, _, _ => rfl
  | n + 1, x, y => by
    simp only [wpIter, wpIter_sub p n x y, sub_pow_char]
    ring

private lemma val_le_one_of_wp_le_one
    {H : Type*} [Field H] {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation H Γw) (p : ℕ) [hp : Fact p.Prime] {x : H}
    (hwp : w (x ^ p - x) ≤ 1) : w x ≤ 1 := by
  by_contra hnot
  have hgt : 1 < w x := lt_of_not_ge hnot
  have hpow_gt : w x < w (x ^ p) := by
    rw [Valuation.map_pow]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp.out.two_le
    rw [show 2 + k = (1 + k) + 1 by omega, pow_succ]
    have h1lt : (1 : Γw) < w x ^ (1 + k) := one_lt_pow₀ hgt (by omega)
    calc w x = 1 * w x := (one_mul _).symm
      _ < w x ^ (1 + k) * w x := mul_lt_mul_of_pos_right h1lt (zero_lt_one.trans hgt)
  have hval : w (x ^ p - x) = w (x ^ p) := by
    rw [sub_eq_add_neg, w.map_add_of_distinct_val (by rw [Valuation.map_neg]; exact hpow_gt.ne'),
      Valuation.map_neg, max_eq_left hpow_gt.le]
  rw [hval] at hwp
  exact not_lt_of_ge hwp (hgt.trans hpow_gt)

/-- **Coupled Artin–Schreier Chain Cascade vs. Single `℘^{k+1}`-Preimage Unwinding Miracle
(All Primes `p ≥ 2`, All Depths `k : ℕ`, crediting `dreamer-bee-w9` `#77`):**
Let `z : Fin (k + 1) → H` be a coupled `(k+1)`-layer AS chain (`z 0 ^ p - z 0 = a₀`,
`z (i+1) ^ p - z (i+1) = z i`) inside `(H, w)`:
1. **Naive 1-step splitting cascade (`k ≥ 1`):** shifting layer `0` by `u₀` with
   `w (a₀ - (u₀^p - u₀)) < 1` makes `z₀' := z 0 - u₀` integral (`w z₀' ≤ 1`), **AND**
   shifts layer `1` to `z₁^p - z₁ = z₀' + u₀`; whenever `u₀` itself carries an AS defect
   `w (u₀ - (v^p - v)) > 1`, layer `1` inherits the EXACT fresh defect distance
   `w ((z₁ - v)^p - (z₁ - v)) = w (u₀ - (v^p - v)) > 1`!
2. **Single `℘^{k+1}`-preimage simultaneous unwinding:** if `H` supplies a SINGLE element `u`
   with `w (a₀ - wpIter p (k + 1) u) < 1`, then setting `z̃ i := z i - wpIter p (k - i.1) u`
   unwinds **ALL `k + 1` LAYERS SIMULTANEOUSLY** into `ValRing w` (`w (z̃ i) ≤ 1`), with
   `w (z̃ 0 ^ p - z̃ 0) < 1` and `z̃ (i+1) ^ p - z̃ (i+1) = z̃ i` (and when `k_w(H) = K₀`,
   every `z̃ i` decomposes as `c_i + y_i` with `c_i ∈ K₀` and `w y_i < 1`)! -/
theorem as_coupled_chain_cascade_and_preimage_unwind
    {K₀ H : Type*} [Field K₀] [Field H] [Algebra K₀ H]
    {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation H Γw) (p : ℕ) [hp : Fact p.Prime] [CharP H p]
    (k : ℕ) (a₀ : H) (z : Fin (k + 1) → H)
    (hz0 : z 0 ^ p - z 0 = a₀)
    (hz_step : ∀ i : Fin k, z i.succ ^ p - z i.succ = z i.castSucc) :
    -- Part (a): Naive 1-step splitting cascades defect into layer 1
    (∀ (hk : 1 ≤ k) (u₀ : H), w (a₀ - (u₀ ^ p - u₀)) < 1 →
      let z₀' : H := z 0 - u₀
      let i1 : Fin (k + 1) := ⟨1, by omega⟩
      w (z₀' ^ p - z₀') < 1 ∧ w z₀' ≤ 1 ∧ z i1 ^ p - z i1 = z₀' + u₀ ∧
        ∀ v : H, 1 < w (u₀ - (v ^ p - v)) →
          w ((z i1 - v) ^ p - (z i1 - v)) = w (u₀ - (v ^ p - v))) ∧
    -- Part (b): Single `℘^{k+1}`-preimage unwinds ALL `k + 1` layers simultaneously!
    (∀ u : H, w (a₀ - wpIter p (k + 1) u) < 1 →
      let z_tilde : Fin (k + 1) → H := fun i => z i - wpIter p (k - i.1) u
      z_tilde 0 ^ p - z_tilde 0 = a₀ - wpIter p (k + 1) u ∧
      w (z_tilde 0 ^ p - z_tilde 0) < 1 ∧
      (∀ i : Fin k, z_tilde i.succ ^ p - z_tilde i.succ = z_tilde i.castSucc) ∧
      (∀ i : Fin (k + 1), w (z_tilde i) ≤ 1) ∧
      (IsResiduePreservingVal K₀ H w →
        ∀ i : Fin (k + 1), ∃ (c : K₀) (y : ValRing w),
          w y.1 < 1 ∧ z_tilde i = algebraMap K₀ H c + y.1)) := by
  constructor
  · intro hk u₀ hu₀ z₀' i1
    have hz0'_eq : z₀' ^ p - z₀' = a₀ - (u₀ ^ p - u₀) := by
      dsimp only [z₀']; rw [sub_pow_char, ← hz0]; ring
    have hz0'_lt : w (z₀' ^ p - z₀') < 1 := hz0'_eq ▸ hu₀
    have hz0'_le : w z₀' ≤ 1 := val_le_one_of_wp_le_one w p hz0'_lt.le
    have hz1_eq : z i1 ^ p - z i1 = z₀' + u₀ := by
      have hstep0 := hz_step ⟨0, by omega⟩
      have hi1_eq : (⟨0, by omega⟩ : Fin k).succ = i1 := Fin.ext rfl
      have hi0_eq : (⟨0, by omega⟩ : Fin k).castSucc = (0 : Fin (k + 1)) := Fin.ext rfl
      rw [hi1_eq, hi0_eq] at hstep0
      rw [hstep0]; dsimp only [z₀']; ring
    refine ⟨hz0'_lt, hz0'_le, hz1_eq, fun v hv => ?_⟩
    have hshift : (z i1 - v) ^ p - (z i1 - v) = z₀' + (u₀ - (v ^ p - v)) := by
      rw [sub_pow_char]
      calc z i1 ^ p - v ^ p - (z i1 - v)
          = (z i1 ^ p - z i1) - (v ^ p - v) := by ring
        _ = (z₀' + u₀) - (v ^ p - v) := by rw [hz1_eq]
        _ = z₀' + (u₀ - (v ^ p - v)) := by ring
    rw [hshift, w.map_add_of_distinct_val (lt_of_le_of_lt hz0'_le hv).ne,
      max_eq_right (le_of_lt (lt_of_le_of_lt hz0'_le hv))]
  · intro u hu z_tilde
    have h0_eq : z_tilde 0 ^ p - z_tilde 0 = a₀ - wpIter p (k + 1) u := by
      dsimp only [z_tilde]
      have hsub : k - (0 : Fin (k + 1)).1 = k := Nat.sub_zero k
      rw [hsub, sub_pow_char]
      simp only [wpIter]
      rw [← hz0]; ring
    have hstep_eq : ∀ i : Fin k, z_tilde i.succ ^ p - z_tilde i.succ = z_tilde i.castSucc := by
      intro i
      dsimp only [z_tilde]
      have hidx : k - i.castSucc.1 = (k - i.succ.1) + 1 := by
        simp only [Fin.val_castSucc, Fin.val_succ]; omega
      rw [hidx, sub_pow_char]
      simp only [wpIter]
      have hzi := hz_step i
      calc z i.succ ^ p - wpIter p (k - i.succ.1) u ^ p - (z i.succ - wpIter p (k - i.succ.1) u)
          = (z i.succ ^ p - z i.succ) - (wpIter p (k - i.succ.1) u ^ p - wpIter p (k - i.succ.1) u) := by ring
        _ = z i.castSucc - (wpIter p (k - i.succ.1) u ^ p - wpIter p (k - i.succ.1) u) := by rw [hzi]
    have hall_le : ∀ i : Fin (k + 1), w (z_tilde i) ≤ 1 := by
      intro ⟨m, hm⟩
      induction m with
      | zero =>
        exact val_le_one_of_wp_le_one w p (by simpa [h0_eq] using hu.le)
      | succ m ih =>
        have hprev := ih (by omega)
        have hstepm := hstep_eq ⟨m, by omega⟩
        have hs1 : (⟨m, by omega⟩ : Fin k).succ = ⟨m + 1, hm⟩ := Fin.ext rfl
        have hs0 : (⟨m, by omega⟩ : Fin k).castSucc = ⟨m, by omega⟩ := Fin.ext rfl
        rw [hs1, hs0] at hstepm
        exact val_le_one_of_wp_le_one w p (hstepm.symm ▸ hprev)
    refine ⟨h0_eq, h0_eq ▸ hu, hstep_eq, hall_le, fun hres i => ?_⟩
    obtain ⟨c, hc⟩ := hres.2 (z_tilde i) (hall_le i)
    exact ⟨c, ⟨z_tilde i - algebraMap K₀ H c, hc.le⟩, hc, by ring⟩

end ConcreteDefectUnwinding

/-! ## Section 4 (Part A): Structural Obstructions — Infinitesimal Re-Emergence & Henselian Non-Lifting -/

section StructuralObstructionsPartA

/-- **Obstruction O1 — Infinitesimal Splitting Re-Emergence Theorem:**
Suppose `E ⊆ H` has an Artin–Schreier element `z ∈ H` (`z^p - z = a ∈ E`), and we adjoin a
splitting perturbation `u := z - η` where `η ∈ m_w \ {0}` is **infinitesimal** relative to `E(z)`
(captured by a coarsening `w₁` of `w` that is trivial on `E(z)` with `w₁ η < 1`):
1. Over `E(u)`, the defect equation DOES become standard-étale: `w (a - (u^p - u)) = w η < 1`;
2. **HOWEVER**, in `ResField w₁`, `resMap w₁ u = resMap w₁ z`, so `E(z)` embeds verbatim into
   the residue field of `w₁|_{E(u)}` — re-embedding the exact original algebraic extension `E(z)/E`
   inside the coarsened residue field! -/
theorem infinitesimal_splitting_reemerges_defect_in_residue
    {K₀ H : Type*} [Field K₀] [Field H] [Algebra K₀ H]
    {Γw Γ₁ : Type*} [LinearOrderedCommGroupWithZero Γw] [LinearOrderedCommGroupWithZero Γ₁]
    (w : Valuation H Γw) (w₁ : Valuation H Γ₁)
    (hcoarsen : IsCoarseningOf w₁ w)
    (p : ℕ) [hp : Fact p.Prime] [CharP H p]
    (E : IntermediateField K₀ H)
    {a z η : H} (hz : z ^ p - z = a)
    (hEz_triv : ∀ e : H, e ∈ IntermediateField.adjoin K₀ ((E : Set H) ∪ {z}) → e ≠ 0 → w₁ e = 1)
    (hη_ne : η ≠ 0) (hη_lt1 : w₁ η < 1) :
    let u : H := z - η
    have hz_mem : z ∈ ValRing w₁ := by
      by_cases hz0 : z = 0
      · rw [hz0]; exact (ValRing w₁).zero_mem
      · exact (hEz_triv z (IntermediateField.subset_adjoin K₀ _ (Or.inr rfl)) hz0).le
    have hu_mem : u ∈ ValRing w₁ :=
      (ValRing w₁).sub_mem hz_mem (hη_lt1.le)
    w (a - (u ^ p - u)) = w η ∧ w (a - (u ^ p - u)) < 1 ∧
      resMap w₁ ⟨u, hu_mem⟩ = resMap w₁ ⟨z, hz_mem⟩ ∧
      ∀ e : H, e ∈ IntermediateField.adjoin K₀ ((E : Set H) ∪ {z}) →
        ∃ e' : ValRing w₁, e'.1 = e ∧ (e ≠ 0 → resMap w₁ e' ≠ 0) := by
  intro u hz_mem hu_mem
  have hη_wlt : w η < 1 := hcoarsen η hη_lt1
  have hdiff : a - (u ^ p - u) = η ^ p - η := by
    dsimp only [u]; rw [sub_pow_char, ← hz]; ring
  have hηp_lt : w (η ^ p) < w η := by
    rw [Valuation.map_pow]
    have hη_pos : 0 < w η := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hη_ne)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp.out.two_le
    rw [show 2 + k = (1 + k) + 1 by omega, pow_succ]
    calc w η ^ (1 + k) * w η < 1 * w η :=
        mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le hη_wlt (by omega)) hη_pos
      _ = w η := one_mul _
  have hw_eq : w (a - (u ^ p - u)) = w η := by
    rw [hdiff, sub_eq_add_neg, w.map_add_of_distinct_val (by rw [Valuation.map_neg]; exact hηp_lt.ne),
      Valuation.map_neg, max_eq_right hηp_lt.le]
  have hres_eq : resMap w₁ ⟨u, hu_mem⟩ = resMap w₁ ⟨z, hz_mem⟩ := by
    rw [← sub_eq_zero, ← map_sub, resMap_eq_zero_iff]
    change w₁ (u - z) < 1
    have hsub : u - z = -η := by dsimp only [u]; ring
    rw [hsub, Valuation.map_neg]
    exact hη_lt1
  refine ⟨hw_eq, hw_eq.symm ▸ hη_wlt, hres_eq, fun e he => ?_⟩
  have he_le : w₁ e ≤ 1 := by
    by_cases he0 : e = 0
    · rw [he0, Valuation.map_zero]; exact zero_le
    · exact (hEz_triv e he he0).le
  refine ⟨⟨e, he_le⟩, rfl, fun he0 h0 => ?_⟩
  have hlt := (resMap_eq_zero_iff w₁ ⟨e, he_le⟩).mp h0
  rw [hEz_triv e he he0] at hlt
  exact lt_irrefl 1 hlt

/-- **Core Henselian Non-Lifting Lemma for the Popescu Counterexample CI:**
Let `(K, w)` be a char-`p` valued field with valuation ring `V := ValRing w`, `c ∈ m_V \ {0}` with
`ε := c^p`, and let `V ⊂ V'` be an overring containing elements `y, X₁ ∈ V'` satisfying
`y^p - c^{p-1} * y - 1 = ε^2 * X₁`.
Then for **ANY** `V`-subalgebra `A ≤ V'` containing `{y, X₁}` and **ANY** Henselian valued
overfield `(L, wL)` of `(K, w)` (with `ι : K →+* L` valuation-preserving and `ε⁻¹ ∉ ℘(L)`!),
there is **NO** `V`-algebra homomorphism `ψ : A →+* ValRing wL`! -/
theorem popescu_ci_no_henselian_hom
    {K L : Type*} [Field K] [Field L]
    {ΓK ΓL : Type*} [LinearOrderedCommGroupWithZero ΓK] [LinearOrderedCommGroupWithZero ΓL]
    (wK : Valuation K ΓK) (wL : Valuation L ΓL) [HenselianLocalRing (ValRing wL)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] [CharP L p]
    (ι : K →+* L)
    (hι_lt : ∀ x : K, wK x < 1 → wL (ι x) < 1)
    {c : K} (hc_ne : c ≠ 0) (hc_lt : wK c < 1)
    (hno_root : ∀ r : L, r ^ p - r ≠ (ι (c ^ p))⁻¹)
    {V' : Type*} [CommRing V'] [Algebra (ValRing wK) V']
    (A : Subalgebra (ValRing wK) V')
    {y X₁ : V'} (hyA : y ∈ A) (hXA : X₁ ∈ A)
    (hci : y ^ p - algebraMap (ValRing wK) V' (⟨c, hc_lt.le⟩ ^ (p - 1)) * y - 1 =
      algebraMap (ValRing wK) V' (⟨c, hc_lt.le⟩ ^ (2 * p)) * X₁)
    (ψ : A →+* ValRing wL)
    (hψ_V : ∀ v : ValRing wK, (ψ (algebraMap (ValRing wK) A v) : L) = ι v.1) :
    False := by
  have hA_eq : (⟨y, hyA⟩ : A) ^ p -
      algebraMap (ValRing wK) A (⟨c, hc_lt.le⟩ ^ (p - 1)) * ⟨y, hyA⟩ - 1 =
      algebraMap (ValRing wK) A (⟨c, hc_lt.le⟩ ^ (2 * p)) * ⟨X₁, hXA⟩ := by
    apply Subtype.ext
    simpa using hci
  have hL_eq := congrArg (fun z : A => (ψ z : L)) hA_eq
  simp only [map_sub, map_pow, map_mul, map_one] at hL_eq
  push_cast at hL_eq
  rw [hψ_V] at hL_eq
  have hc_coe : ((⟨c, hc_lt.le⟩ : ValRing wK) : K) = c := rfl
  rw [hc_coe] at hL_eq
  let yL : L := (ψ ⟨y, hyA⟩ : L)
  let XL : L := (ψ ⟨X₁, hXA⟩ : L)
  have hXL_le : wL XL ≤ 1 := (ψ ⟨X₁, hXA⟩).2
  have hcL_ne : ι c ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hc_ne
  have hcLp_ne : ι c ^ p ≠ 0 := pow_ne_zero p hcL_ne
  let uL : L := yL / ι c
  have huL_eq : uL ^ p - uL - (ι (c ^ p))⁻¹ = ι c ^ p * XL := by
    rw [map_pow]
    dsimp only [uL]
    rw [div_pow]
    have hpow1 : ι c ^ (p - 1) * ι c = ι c ^ p := by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
    have hpow2 : ι c ^ (2 * p) = ι c ^ p * ι c ^ p := by
      rw [two_mul, pow_add]
    have h1 : yL ^ p - ι c ^ (p - 1) * yL - 1 = ι c ^ p * (ι c ^ p * XL) := by
      rw [← mul_assoc, ← hpow2]; exact hL_eq
    have h2 : yL ^ p - ι c ^ p * (yL / ι c) - 1 = ι c ^ p * (ι c ^ p * XL) := by
      have hmul : ι c ^ p * (yL / ι c) = ι c ^ (p - 1) * yL := by
        rw [← hpow1]; field_simp [hcL_ne]
      rwa [hmul]
    calc yL ^ p / ι c ^ p - yL / ι c - (ι c ^ p)⁻¹
        = (yL ^ p - ι c ^ p * (yL / ι c) - 1) / ι c ^ p := by field_simp [hcLp_ne]
      _ = (ι c ^ p * (ι c ^ p * XL)) / ι c ^ p := by rw [h2]
      _ = ι c ^ p * XL := mul_div_cancel_left₀ _ hcLp_ne
  -- Now `dL := ι c ^ p * XL` satisfies `wL dL < 1`, so by Hensel's lemma in `ValRing wL`,
  -- `T^p - T + dL = 0` has a root `ηL ∈ ValRing wL`!
  let dL : L := ι c ^ p * XL
  have hdL_lt : wL dL < 1 := by
    have hcL_lt : wL (ι c) < 1 := hι_lt c hc_lt
    have hcLp_lt : wL (ι c ^ p) < 1 := by
      rw [Valuation.map_pow]; exact pow_lt_one₀ zero_le hcL_lt hp.out.ne_zero
    dsimp only [dL]
    rw [Valuation.map_mul]
    exact (mul_le_mul_of_nonneg_left hXL_le zero_le).trans_lt (by simpa using hcLp_lt)
  let dO : ValRing wL := ⟨dL, hdL_lt.le⟩
  let P : Polynomial (ValRing wL) := Polynomial.X ^ p - Polynomial.X + Polynomial.C dO
  have hP_monic : P.Monic := by
    have h1 : (Polynomial.X ^ p - Polynomial.X : Polynomial (ValRing wL)).Monic := by
      have hlt : (Polynomial.X : Polynomial (ValRing wL)).degree <
          (Polynomial.X ^ p : Polynomial (ValRing wL)).degree := by
        rw [Polynomial.degree_X, Polynomial.degree_X_pow]
        exact_mod_cast hp.out.one_lt
      exact (Polynomial.monic_X_pow p).sub_of_left hlt
    have hlt2 : (Polynomial.C dO : Polynomial (ValRing wL)).degree <
        (Polynomial.X ^ p - Polynomial.X : Polynomial (ValRing wL)).degree := by
      have hdeg1 : (Polynomial.X ^ p - Polynomial.X : Polynomial (ValRing wL)).degree = (p : WithBot ℕ) := by
        have hlt : (Polynomial.X : Polynomial (ValRing wL)).degree <
            (Polynomial.X ^ p : Polynomial (ValRing wL)).degree := by
          rw [Polynomial.degree_X, Polynomial.degree_X_pow]; exact_mod_cast hp.out.one_lt
        rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
      rw [hdeg1]
      exact (Polynomial.degree_C_le).trans_lt (by exact_mod_cast hp.out.pos)
    exact h1.add_of_left hlt2
  have hP_eval0 : wL ((P.eval 0 : ValRing wL) : L) < 1 := by
    have hev : ((P.eval 0 : ValRing wL) : L) = dL := by
      simp [P, dO, zero_pow hp.out.ne_zero]
    rwa [hev]
  have hP_deriv0 : wL ((P.derivative.eval 0 : ValRing wL) : L) = 1 := by
    have hd : P.derivative = Polynomial.C (p : ValRing wL) * Polynomial.X ^ (p - 1) - 1 := by
      simp [P, Polynomial.derivative_X_pow]
    have hVR : CharP (ValRing wL) p := ⟨fun n => by
      constructor
      · intro h
        have hM : (n : L) = 0 := by simpa using congrArg Subtype.val h
        exact (CharP.cast_eq_zero_iff L p n).mp hM
      · intro hdvd
        apply Subtype.ext
        simpa using (CharP.cast_eq_zero_iff L p n).mpr hdvd⟩
    have hp0 : (p : ValRing wL) = 0 := (@CharP.cast_eq_zero_iff (ValRing wL) _ p hVR p).mpr dvd_rfl
    have hev : ((P.derivative.eval 0 : ValRing wL) : L) = -1 := by
      rw [hd, hp0, map_zero, zero_mul, zero_sub]
      simp
    rw [hev, Valuation.map_neg, Valuation.map_one]
  obtain ⟨ηO, ⟨hη_root, _⟩, _⟩ := hensel_lift_simple_root wL P hP_monic 0 hP_eval0 hP_deriv0
  have hη_eq : (ηO : L) ^ p - (ηO : L) = -dL := by
    have h0 : ((P.eval ηO : ValRing wL) : L) = 0 := by rw [hη_root]; rfl
    have hcalc : ((P.eval ηO : ValRing wL) : L) = (ηO : L) ^ p - (ηO : L) + dL := by
      simp [P, dO]
    rw [hcalc] at h0
    exact eq_neg_of_add_eq_zero_left h0
  -- Combine `uL` and `ηO` to produce a root `zL := uL + ηO ∈ L` of `Z^p - Z = (ι(c^p))⁻¹`!
  apply hno_root (uL + (ηO : L))
  rw [add_pow_char]
  calc uL ^ p + (ηO : L) ^ p - (uL + (ηO : L))
      = (uL ^ p - uL) + ((ηO : L) ^ p - (ηO : L)) := by ring
    _ = ((ι (c ^ p))⁻¹ + dL) + (-dL) := by
        rw [hη_eq]
        have hu1 : uL ^ p - uL = (ι (c ^ p))⁻¹ + dL := sub_eq_iff_eq_add'.mp huL_eq
        rw [hu1]
    _ = (ι (c ^ p))⁻¹ := by ring

/-- **Hensel Lifting Property for Standard-Smooth Relative-Dim-1 `V`-Algebras:**
For ANY valuation ring `V := ValRing wK`, any Henselian local valuation ring `R := ValRing wL`
extending `V` via `ιV : V →+* R` with `wK x < 1 → wL (ιV x) < 1`, and any **standard-smooth
relative-dimension-1 `V`-algebra** `B = (V[T₁, T₂] / (f(T₁, T₂)))_g` (where `f` is monic in `T₂`,
has a `V`-section mod `m_V` at `(t₁, t₂) ∈ V²`, and both `∂_{T₂} f(t₁, t₂)` and `g(t₁, t₂)` are
units in `V`!):
there exists a `V`-algebra homomorphism `ψ : V[T₁, T₂] →+* R` killing `f` and sending `g` to a unit
in `R` (hence factoring through `(V[T₁, T₂] / (f))_g →+* R`)! -/
theorem standard_smooth_relDimOne_lifts_to_henselian
    {K L : Type*} [Field K] [Field L]
    {ΓK ΓL : Type*} [LinearOrderedCommGroupWithZero ΓK] [LinearOrderedCommGroupWithZero ΓL]
    (wK : Valuation K ΓK) (wL : Valuation L ΓL) [HenselianLocalRing (ValRing wL)]
    (ι : K →+* L)
    (hι_le : ∀ x : K, wK x ≤ 1 → wL (ι x) ≤ 1)
    (hι_lt : ∀ x : K, wK x < 1 → wL (ι x) < 1)
    (hι_eq1 : ∀ x : K, wK x = 1 → wL (ι x) = 1)
    (f g : Polynomial (Polynomial (ValRing wK)))
    (t₁ t₂ : ValRing wK)
    (hf_monic : (f.map (Polynomial.evalRingHom t₁)).Monic)
    (hf_eval : wK ((f.map (Polynomial.evalRingHom t₁)).eval t₂).1 < 1)
    (hf_deriv : wK ((f.map (Polynomial.evalRingHom t₁)).derivative.eval t₂).1 = 1)
    (hg_unit : wK ((g.map (Polynomial.evalRingHom t₁)).eval t₂).1 = 1) :
    let ιV : ValRing wK →+* ValRing wL :=
      { toFun := fun v => ⟨ι v.1, hι_le v.1 v.2⟩
        map_one' := Subtype.ext (map_one ι)
        map_mul' := fun a b => Subtype.ext (map_mul ι a.1 b.1)
        map_zero' := Subtype.ext (map_zero ι)
        map_add' := fun a b => Subtype.ext (map_add ι a.1 b.1) }
    ∃ r₂ : ValRing wL,
      ((f.map (Polynomial.evalRingHom t₁)).map ιV).eval r₂ = 0 ∧
      wL (((g.map (Polynomial.evalRingHom t₁)).map ιV).eval r₂).1 = 1 := by
  intro ιV
  let f₁ : Polynomial (ValRing wK) := f.map (Polynomial.evalRingHom t₁)
  let g₁ : Polynomial (ValRing wK) := g.map (Polynomial.evalRingHom t₁)
  let fL : Polynomial (ValRing wL) := f₁.map ιV
  let gL : Polynomial (ValRing wL) := g₁.map ιV
  have hfL_monic : fL.Monic := hf_monic.map ιV
  have hfL_eval : wL (fL.eval (ιV t₂)).1 < 1 := by
    have hev : fL.eval (ιV t₂) = ιV (f₁.eval t₂) := by
      simp [fL, Polynomial.eval_map]
    rw [hev]
    exact hι_lt (f₁.eval t₂).1 hf_eval
  have hfL_deriv : wL (fL.derivative.eval (ιV t₂)).1 = 1 := by
    have hd : fL.derivative = f₁.derivative.map ιV := Polynomial.derivative_map f₁ ιV
    have hev : fL.derivative.eval (ιV t₂) = ιV (f₁.derivative.eval t₂) := by
      rw [hd]; simp [Polynomial.eval_map]
    rw [hev]
    exact hι_eq1 (f₁.derivative.eval t₂).1 hf_deriv
  obtain ⟨r₂, ⟨hr₂_root, hr₂_close⟩, _⟩ :=
    hensel_lift_simple_root wL fL hfL_monic (ιV t₂) hfL_eval hfL_deriv
  refine ⟨r₂, hr₂_root, ?_⟩
  -- Since `wL (r₂ - ιV t₂) < 1`, `gL(r₂) - gL(ιV t₂)` lies in `MaxIdeal wL`, so `wL (gL r₂) = 1`!
  have hgL_t₂ : wL (gL.eval (ιV t₂)).1 = 1 := by
    have hev : gL.eval (ιV t₂) = ιV (g₁.eval t₂) := by
      simp [gL, Polynomial.eval_map]
    rw [hev]
    exact hι_eq1 (g₁.eval t₂).1 hg_unit
  have hdiff_lt : wL ((gL.eval r₂ - gL.eval (ιV t₂) : ValRing wL) : L) < 1 := by
    have hdvd : (r₂ - ιV t₂) ∣ (gL.eval r₂ - gL.eval (ιV t₂)) :=
      Polynomial.sub_dvd_eval_sub r₂ (ιV t₂) gL
    obtain ⟨q, hq⟩ := hdvd
    rw [hq]
    push_cast
    rw [Valuation.map_mul]
    calc wL ((r₂ : L) - (ιV t₂ : L)) * wL (q : L)
        ≤ wL ((r₂ : L) - (ιV t₂ : L)) * 1 := mul_le_mul_of_nonneg_left q.2 zero_le
      _ = wL ((r₂ : L) - (ιV t₂ : L)) := mul_one _
      _ < 1 := hr₂_close
  have hadd : (gL.eval r₂).1 = (gL.eval (ιV t₂)).1 + (gL.eval r₂ - gL.eval (ιV t₂)).1 := by
    have hsub : (gL.eval r₂ - gL.eval (ιV t₂)).1 = (gL.eval r₂).1 - (gL.eval (ιV t₂)).1 := rfl
    rw [hsub]; ring
  rw [hadd, wL.map_add_of_distinct_val (by rw [hgL_t₂]; exact hdiff_lt.ne'), hgL_t₂,
    max_eq_left hdiff_lt.le]

end StructuralObstructionsPartA

/-! ## Section 4 (Part B): Constructive Hahn-Series Refutation of Unconditional Relative Ind-Smoothness -/

section PopescuHahnCounterexample

/-- Fast-growing gap exponents `d(0) = 1`, `d(m+1) = (m+2) * d(m) + 1` (helper-bee `#69`). -/
def gapExp : ℕ → ℕ
  | 0 => 1
  | m + 1 => (m + 2) * gapExp m + 1

/-- Explicit Liouville lacunary power series `η = ∑_{m≥0} X^{gapExp m} ∈ K₀[[X]]` (helper-bee `#69`). -/
noncomputable def liouvilleGapSeries (K₀ : Type*) [Field K₀] : PowerSeries K₀ := by
  classical
  exact PowerSeries.mk fun k => if ∃ m, gapExp m = k then 1 else 0

private lemma gapExp_ge_succ : ∀ m : ℕ, m + 1 ≤ gapExp m
  | 0 => le_rfl
  | m + 1 => by
    have ih := gapExp_ge_succ m; simp only [gapExp]
    have h2 : 2 * (m + 1) ≤ (m + 2) * gapExp m := Nat.mul_le_mul (by omega) ih; omega

private lemma gapExp_pos (m : ℕ) : 0 < gapExp m :=
  lt_of_lt_of_le (Nat.succ_pos m) (gapExp_ge_succ m)

private lemma gapExp_strictMono : StrictMono gapExp := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  simp only [gapExp]; have hpos := gapExp_pos m
  have h1 : 1 * gapExp m ≤ (m + 2) * gapExp m := Nat.mul_le_mul_right _ (by omega); omega

private lemma add_pow_taylor {R : Type*} [CommRing R] (a h : R) :
    ∀ n : ℕ, ∃ q : R, (a + h) ^ n = a ^ n + (n : R) * a ^ (n - 1) * h + h ^ 2 * q
  | 0 => ⟨0, by simp⟩
  | 1 => ⟨0, by simp⟩
  | n + 2 => by
    rcases add_pow_taylor a h (n + 1) with ⟨q, hq⟩
    refine ⟨((n + 1 : ℕ) : R) * a ^ n + q * (a + h), ?_⟩
    have hsub1 : n + 1 - 1 = n := rfl
    have hsub2 : n + 2 - 1 = n + 1 := rfl
    rw [hsub1] at hq; rw [hsub2, pow_succ, hq]; simp only [Nat.cast_add, Nat.cast_one]; ring

private lemma poly_eval_add_taylor {R : Type*} [CommRing R] (f : Polynomial R) (a h : R) :
    ∃ rem : R, f.eval (a + h) = f.eval a + f.derivative.eval a * h + h ^ 2 * rem := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨r₁, hr₁⟩; rcases ih₂ with ⟨r₂, hr₂⟩
    refine ⟨r₁ + r₂, ?_⟩; simp only [Polynomial.eval_add, Polynomial.derivative_add, hr₁, hr₂]; ring
  | monomial n c =>
    rcases add_pow_taylor a h n with ⟨q, hq⟩
    refine ⟨c * q, ?_⟩
    simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial]; rw [hq]
    cases n with
    | zero => simp; ring
    | succ k => simp only [Nat.add_sub_cancel]; ring

private lemma poly_eval_add_sub_dvd {R : Type*} [CommRing R] (f : Polynomial R) (a h : R) :
    h ∣ f.eval (a + h) - f.eval a := by
  rcases poly_eval_add_taylor f a h with ⟨rem, hrem⟩
  exact ⟨f.derivative.eval a + h * rem, by rw [hrem]; ring⟩

private lemma powerSeries_coeff_eq_zero_of_X_pow_dvd {R : Type*} [CommRing R]
    {m k : ℕ} {f : PowerSeries R} (hdvd : PowerSeries.X ^ m ∣ f) (hk : k < m) :
    PowerSeries.coeff k f = 0 := by
  rcases hdvd with ⟨g, rfl⟩; rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  have ha : ab.1 ≠ m := by omega
  rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h => absurd h ha), zero_mul]

private lemma powerSeries_coeff_mul_leading {R : Type*} [CommRing R]
    {A B : PowerSeries R} {m n : ℕ}
    (hA : ∀ i < m, PowerSeries.coeff i A = 0) (hB : ∀ j < n, PowerSeries.coeff j B = 0) :
    PowerSeries.coeff (m + n) (A * B) = PowerSeries.coeff m A * PowerSeries.coeff n B := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (m, n)]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    by_cases hi : i < m
    · rw [hA i hi, zero_mul]
    · have hj : j < n := by
        have : i ≠ m := fun him => hne (Prod.ext him (by omega)); omega
      rw [hB j hj, mul_zero]
  · intro hmem; exact absurd ((Finset.HasAntidiagonal.mem_antidiagonal (a := (m, n))).mpr rfl) hmem

private lemma charP_powerSeries {K₀ : Type*} [CommRing K₀] (p : ℕ) [CharP K₀ p] :
    CharP (PowerSeries K₀) p := by
  constructor; intro n
  have hC : (n : PowerSeries K₀) = PowerSeries.C (n : K₀) := by simp
  rw [hC]; constructor
  · intro h
    have h0 : (n : K₀) = 0 := by simpa using congrArg PowerSeries.constantCoeff h
    exact (CharP.cast_eq_zero_iff K₀ p n).mp h0
  · intro h; rw [(CharP.cast_eq_zero_iff K₀ p n).mpr h, map_zero]

private lemma liouville_tail_decomp {K₀ : Type*} [Field K₀] (N : ℕ) :
    let ι := Polynomial.coeToPowerSeries.ringHom (R := K₀)
    let ηPoly : Polynomial K₀ :=
      ∑ m ∈ Finset.range (N + 1), (Polynomial.X : Polynomial K₀) ^ gapExp m
    ∃ u : PowerSeries K₀,
      PowerSeries.constantCoeff u = 1 ∧
      liouvilleGapSeries K₀ - ι ηPoly = PowerSeries.X ^ gapExp (N + 1) * u := by
  classical
  intro ι ηPoly
  let δ : PowerSeries K₀ := liouvilleGapSeries K₀ - ι ηPoly
  have hηPoly_coeff : ∀ k : ℕ,
      PowerSeries.coeff k (ι ηPoly) = if ∃ m ≤ N, gapExp m = k then 1 else 0 := by
    intro k; rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe]
    have hsum : ηPoly.coeff k = ∑ m ∈ Finset.range (N + 1), ((Polynomial.X : Polynomial K₀) ^ gapExp m).coeff k := by
      dsimp only [ηPoly]; rw [← Polynomial.lcoeff_apply, map_sum]; rfl
    rw [hsum]; simp only [Polynomial.coeff_X_pow]
    by_cases h : ∃ m ≤ N, gapExp m = k
    · rcases h with ⟨m, hmN, rfl⟩
      have hex : ∃ m_1 ≤ N, gapExp m_1 = gapExp m := ⟨m, hmN, rfl⟩
      simp only [hex, ↓reduceIte]; rw [Finset.sum_eq_single m]
      · simp
      · intro j _ hjm
        have hne : gapExp m ≠ gapExp j := fun heq => hjm (gapExp_strictMono.injective heq).symm
        simp [hne]
      · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmN)) hm
    · simp only [h, ↓reduceIte]; refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hne : k ≠ gapExp j := fun heq => h ⟨j, Nat.lt_succ_iff.mp hj, heq.symm⟩
      simp [hne]
  have hδ_lt : ∀ k < gapExp (N + 1), PowerSeries.coeff k δ = 0 := by
    intro k hk; simp only [δ, map_sub, liouvilleGapSeries, PowerSeries.coeff_mk, hηPoly_coeff]
    have hiff : (∃ m, gapExp m = k) ↔ (∃ m ≤ N, gapExp m = k) := by
      constructor
      · rintro ⟨m, rfl⟩; refine ⟨m, ?_, rfl⟩; by_contra hgt
        exact absurd hk (not_lt_of_ge (gapExp_strictMono.monotone (by omega : N + 1 ≤ m)))
      · rintro ⟨m, _, hmk⟩; exact ⟨m, hmk⟩
    by_cases h : ∃ m, gapExp m = k
    · simp [h, hiff.mp h]
    · simp [h, mt hiff.mpr h]
  have hδ_at : PowerSeries.coeff (gapExp (N + 1)) δ = 1 := by
    simp only [δ, map_sub, liouvilleGapSeries, PowerSeries.coeff_mk, hηPoly_coeff]
    have h1 : ∃ m, gapExp m = gapExp (N + 1) := ⟨N + 1, rfl⟩
    have h2 : ¬ ∃ m ≤ N, gapExp m = gapExp (N + 1) := by
      rintro ⟨m, hmN, heq⟩; have := gapExp_strictMono.injective heq; omega
    simp [h1, h2]
  let u : PowerSeries K₀ := PowerSeries.mk fun j => PowerSeries.coeff (j + gapExp (N + 1)) δ
  refine ⟨u, by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simpa [u] using hδ_at, ?_⟩
  ext k
  by_cases hk : k < gapExp (N + 1)
  · rw [hδ_lt k hk, powerSeries_coeff_eq_zero_of_X_pow_dvd ⟨u, rfl⟩ hk]
  · have hle : gapExp (N + 1) ≤ k := Nat.le_of_not_lt hk
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (gapExp (N + 1), k - gapExp (N + 1))]
    · simp only [PowerSeries.coeff_X_pow, ↓reduceIte, one_mul, u, PowerSeries.coeff_mk]
      rw [Nat.sub_add_cancel hle]
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      have hi : i ≠ gapExp (N + 1) := fun him => hne (Prod.ext him (by omega))
      simp [PowerSeries.coeff_X_pow, hi]
    · intro hmem
      exact absurd ((Finset.HasAntidiagonal.mem_antidiagonal
        (a := (gapExp (N + 1), k - gapExp (N + 1)))).mpr (Nat.add_sub_of_le hle)) hmem

private lemma natDegree_eval_le_bound {K₀ : Type*} [Field K₀]
    (P : Polynomial (Polynomial K₀)) (Z : Polynomial K₀) :
    (P.eval Z).natDegree ≤
      (Finset.range (P.natDegree + 1)).sup (fun j => (P.coeff j).natDegree) +
        P.natDegree * Z.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  rw [Finset.mem_range] at hj
  refine le_trans Polynomial.natDegree_mul_le (Nat.add_le_add
    (Finset.le_sup (f := fun i => (P.coeff i).natDegree) (Finset.mem_range.mpr hj))
    (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp hj))))

private lemma liouvilleGapSeries_pow_transcendental_aux
    {K₀ : Type*} [Field K₀] (p : ℕ) [Fact p.Prime] [CharP K₀ p] :
    ∀ (d : ℕ) (r : ℕ) (P : Polynomial (Polynomial K₀)),
      P.natDegree = d → P ≠ 0 →
      Polynomial.eval₂ (Polynomial.coeToPowerSeries.ringHom (R := K₀))
        (liouvilleGapSeries K₀ ^ (p ^ r)) P ≠ 0 := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro r P hdeg hP heval
    have hp : p.Prime := Fact.out
    have : CharP (PowerSeries K₀) p := charP_powerSeries p
    let ι := Polynomial.coeToPowerSeries.ringHom (R := K₀)
    by_cases hd0 : d = 0
    · have hPeq : P = Polynomial.C (P.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (hdeg.trans hd0)
      have hc0 : P.coeff 0 ≠ 0 := fun hc => hP (by rw [hPeq, hc, map_zero])
      rw [hPeq, Polynomial.eval₂_C] at heval
      exact hc0 (Polynomial.coe_injective K₀ heval)
    · by_cases hderiv : P.derivative = 0
      · let Q : Polynomial (Polynomial K₀) := Polynomial.contract p P
        have hPQ : Polynomial.expand (Polynomial K₀) p Q = P :=
          Polynomial.expand_contract (p := p) hderiv hp.ne_zero
        have hQne : Q ≠ 0 := fun hQ => hP (by rw [← hPQ, hQ, map_zero])
        have hQdeg : Q.natDegree < d := by
          have hmul : Q.natDegree * p = d := by rw [← Polynomial.natDegree_expand, hPQ, hdeg]
          have hpos : 0 < Q.natDegree := by
            by_contra h0; have hq0 : Q.natDegree = 0 := by omega
            rw [hq0, zero_mul] at hmul; exact hd0 hmul.symm
          have h2 : Q.natDegree * 2 ≤ Q.natDegree * p := Nat.mul_le_mul_left _ hp.two_le; omega
        have hQeval : Polynomial.eval₂ ι (liouvilleGapSeries K₀ ^ (p ^ (r + 1))) Q = 0 := by
          rw [← hPQ] at heval
          have h1 : Polynomial.eval₂ ι (liouvilleGapSeries K₀ ^ (p ^ r))
              (Polynomial.expand (Polynomial K₀) p Q) =
              Polynomial.eval₂ ι ((liouvilleGapSeries K₀ ^ (p ^ r)) ^ p) Q := by
            rw [Polynomial.eval₂_eq_eval_map, Polynomial.map_expand, Polynomial.expand_eval,
              Polynomial.eval₂_eq_eval_map]
          rw [h1, ← pow_mul, ← pow_succ] at heval; exact heval
        exact ih Q.natDegree hQdeg (r + 1) Q rfl hQne hQeval
      · have hderiv_deg : P.derivative.natDegree < d := by
          rw [← hdeg]; exact Polynomial.natDegree_derivative_lt (by omega)
        let q : ℕ := p ^ r
        have hq_pos : 0 < q := pow_pos hp.pos r
        let D : PowerSeries K₀ := Polynomial.eval₂ ι (liouvilleGapSeries K₀ ^ q) P.derivative
        have hDne : D ≠ 0 := ih P.derivative.natDegree hderiv_deg r P.derivative rfl hderiv
        have hD_exists : ∃ k, PowerSeries.coeff k D ≠ 0 := by
          by_contra hall; push Not at hall; exact hDne (PowerSeries.ext hall)
        classical
        let M₀ : ℕ := Nat.find hD_exists
        have hM₀_ne : PowerSeries.coeff M₀ D ≠ 0 := Nat.find_spec hD_exists
        have hM₀_lt : ∀ k < M₀, PowerSeries.coeff k D = 0 := fun k hk => by
          by_contra hne; exact Nat.find_min hD_exists hk hne
        let B : ℕ := (Finset.range (P.natDegree + 1)).sup (fun j => (P.coeff j).natDegree)
        let N : ℕ := max (B + P.natDegree) M₀
        let ηPoly : Polynomial K₀ :=
          ∑ m ∈ Finset.range (N + 1), (Polynomial.X : Polynomial K₀) ^ gapExp m
        rcases liouville_tail_decomp (K₀ := K₀) N with ⟨u, hu0, hdecomp⟩
        let δ : PowerSeries K₀ := liouvilleGapSeries K₀ - ι ηPoly
        let Z : Polynomial K₀ := ηPoly ^ q
        let H : PowerSeries K₀ := δ ^ q
        have hη_pow : liouvilleGapSeries K₀ ^ q = ι Z + H := by
          have h1 : liouvilleGapSeries K₀ = ι ηPoly + δ := by simp [δ]
          rw [h1, add_pow_char_pow]; simp [Z, H, q, map_pow]
        have hH_eq : H = PowerSeries.X ^ (q * gapExp (N + 1)) * (u ^ q) := by
          dsimp only [H, δ, ηPoly, ι]
          rw [hdecomp, mul_pow, ← pow_mul, mul_comm (gapExp (N + 1)) q]
        have hH_dvd : PowerSeries.X ^ (q * gapExp (N + 1)) ∣ H := ⟨u ^ q, hH_eq⟩
        have hH_lt : ∀ j < q * gapExp (N + 1), PowerSeries.coeff j H = 0 :=
          fun j hj => powerSeries_coeff_eq_zero_of_X_pow_dvd hH_dvd hj
        have hH_at : PowerSeries.coeff (q * gapExp (N + 1)) H = 1 := by
          rw [hH_eq, PowerSeries.coeff_mul, Finset.sum_eq_single (q * gapExp (N + 1), 0)]
          · simp only [PowerSeries.coeff_X_pow, ↓reduceIte, one_mul]
            rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hu0, one_pow]
          · rintro ⟨i, j⟩ hij hne
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
            have hi : i ≠ q * gapExp (N + 1) := fun him => hne (Prod.ext him (by omega))
            simp [PowerSeries.coeff_X_pow, hi]
          · intro hmem
            exact absurd ((Finset.HasAntidiagonal.mem_antidiagonal
              (a := (q * gapExp (N + 1), 0))).mpr (Nat.add_zero _)) hmem
        have hM₀_lt_gap : M₀ < q * gapExp (N + 1) := by
          have h1 : N + 2 ≤ gapExp (N + 1) := gapExp_ge_succ (N + 1)
          have h2 : M₀ ≤ N := le_max_right _ _
          have h3 : gapExp (N + 1) ≤ q * gapExp (N + 1) := Nat.le_mul_of_pos_left _ hq_pos; omega
        let Pps : Polynomial (PowerSeries K₀) := P.map ι
        have hPps_deriv : Pps.derivative = P.derivative.map ι := Polynomial.derivative_map P ι
        rcases poly_eval_add_taylor Pps (ι Z) H with ⟨rem, hTaylor⟩
        have hPps_eval_zero : Pps.eval (ι Z + H) = 0 := by
          rw [← hη_pow]; simpa [Pps, Polynomial.eval₂_eq_eval_map] using heval
        let A : PowerSeries K₀ := Pps.derivative.eval (ι Z)
        have hDA_dvd : H ∣ D - A := by
          have hD_eq : D = Pps.derivative.eval (ι Z + H) := by
            rw [← hη_pow]; simp [D, Pps, hPps_deriv, Polynomial.eval₂_eq_eval_map]
          rw [hD_eq]; exact poly_eval_add_sub_dvd Pps.derivative (ι Z) H
        have hDA_coeff : ∀ k ≤ M₀, PowerSeries.coeff k A = PowerSeries.coeff k D := by
          intro k hk
          have hsub : PowerSeries.coeff k (D - A) = 0 :=
            powerSeries_coeff_eq_zero_of_X_pow_dvd (dvd_trans hH_dvd hDA_dvd)
              (lt_of_le_of_lt hk hM₀_lt_gap)
          rw [map_sub, sub_eq_zero] at hsub; exact hsub.symm
        let K : ℕ := M₀ + q * gapExp (N + 1)
        have hterm2 : PowerSeries.coeff K (A * H) = PowerSeries.coeff M₀ D := by
          rw [powerSeries_coeff_mul_leading
            (fun i hi => by rw [hDA_coeff i hi.le, hM₀_lt i hi]) hH_lt]
          rw [hDA_coeff M₀ le_rfl, hH_at, mul_one]
        have hterm3 : PowerSeries.coeff K (H ^ 2 * rem) = 0 := by
          have hdvd2 : PowerSeries.X ^ (2 * (q * gapExp (N + 1))) ∣ H ^ 2 * rem := by
            rcases hH_dvd with ⟨w, hw⟩
            exact ⟨w ^ 2 * rem, by rw [hw, mul_pow, ← pow_mul, mul_comm 2]; ring⟩
          exact powerSeries_coeff_eq_zero_of_X_pow_dvd hdvd2 (by omega)
        have hηPoly_deg : ηPoly.natDegree ≤ gapExp N := by
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
          rw [Finset.mem_range] at hm
          exact le_trans (Polynomial.natDegree_X_pow_le (gapExp m))
            (gapExp_strictMono.monotone (Nat.lt_succ_iff.mp hm))
        have hZ_deg : Z.natDegree ≤ q * gapExp N :=
          le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left q hηPoly_deg)
        have hPZ_deg_lt : (P.eval Z).natDegree < K := by
          have h1 := natDegree_eval_le_bound P Z
          have h2 : B + P.natDegree * Z.natDegree ≤ B + P.natDegree * (q * gapExp N) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ hZ_deg) B
          have hqg_pos : 1 ≤ q * gapExp N := Nat.mul_pos hq_pos (gapExp_pos N)
          have hB_le : B ≤ B * (q * gapExp N) := Nat.le_mul_of_pos_right B hqg_pos
          have hBN : B + P.natDegree ≤ N := le_max_left _ _
          have h3 : B + P.natDegree * (q * gapExp N) ≤ N * (q * gapExp N) := by
            calc B + P.natDegree * (q * gapExp N)
                ≤ B * (q * gapExp N) + P.natDegree * (q * gapExp N) := Nat.add_le_add_right hB_le _
              _ = (B + P.natDegree) * (q * gapExp N) := (Nat.add_mul _ _ _).symm
              _ ≤ N * (q * gapExp N) := Nat.mul_le_mul_right _ hBN
          have h4 : N * (q * gapExp N) < q * gapExp (N + 1) := by
            change N * (q * gapExp N) < q * ((N + 2) * gapExp N + 1)
            have : q * ((N + 2) * gapExp N + 1) = (N + 2) * (q * gapExp N) + q := by ring
            rw [this]
            have hmul : N * (q * gapExp N) ≤ (N + 2) * (q * gapExp N) :=
              Nat.mul_le_mul_right _ (by omega)
            omega
          omega
        have hterm1 : PowerSeries.coeff K (Pps.eval (ι Z)) = 0 := by
          have hhom : Pps.eval (ι Z) = ι (P.eval Z) := by simp [Pps, Polynomial.eval_map]
          rw [hhom, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt hPZ_deg_lt
        have hsum0 : PowerSeries.coeff K (Pps.eval (ι Z) + A * H + H ^ 2 * rem) = 0 := by
          rw [← hTaylor, hPps_eval_zero, map_zero]
        rw [map_add, map_add, hterm1, hterm2, hterm3, zero_add, add_zero] at hsum0
        exact hM₀_ne hsum0

/-- **Transcendence of the Explicit Liouville Lacunary Series in Char `p` (helper-bee `#69`):**
`liouvilleGapSeries K₀ ∈ K₀[[X]]` is transcendental over `K₀[X]` for every char-`p` field `K₀`! -/
theorem liouvilleGapSeries_transcendental
    {K₀ : Type*} [Field K₀] (p : ℕ) [Fact p.Prime] [CharP K₀ p]
    (P : Polynomial (Polynomial K₀)) (hP : P ≠ 0) :
    Polynomial.eval₂ (Polynomial.coeToPowerSeries.ringHom (R := K₀))
      (liouvilleGapSeries K₀) P ≠ 0 := by
  simpa using liouvilleGapSeries_pow_transcendental_aux (K₀ := K₀) p P.natDegree 0 P rfl hP

/-- The ordered subring `ℤ[1/p] ⊂ ℚ`, serving as the exact value group of the Kuhlmann
base `K₀(ε^{1/p^∞})` and its Hahn-series ambient `HahnSeries (ZInvPSubring p) K₀`. -/
def ZInvPSubring (p : ℕ) [hp : Fact p.Prime] : Subring ℚ where
  carrier := {q : ℚ | ∃ (m : ℤ) (n : ℕ), q = (m : ℚ) / (p : ℚ) ^ n}
  mul_mem' := by
    rintro _ _ ⟨m₁, n₁, rfl⟩ ⟨m₂, n₂, rfl⟩
    exact ⟨m₁ * m₂, n₁ + n₂, by push_cast; rw [pow_add]; ring⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨m₁, n₁, rfl⟩ ⟨m₂, n₂, rfl⟩
    have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    exact ⟨m₁ * (p : ℤ) ^ n₂ + m₂ * (p : ℤ) ^ n₁, n₁ + n₂, by
      push_cast; rw [pow_add]; field_simp [hpq]⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨m, n, rfl⟩
    exact ⟨-m, n, by push_cast; ring⟩

instance (p : ℕ) [Fact p.Prime] : IsStrictOrderedRing (ZInvPSubring p) where
  add_le_add_left a b h c := show a.1 + c.1 ≤ b.1 + c.1 by linarith [show a.1 ≤ b.1 from h]
  le_of_add_le_add_left a b c h := show b.1 ≤ c.1 by linarith [show a.1 + b.1 ≤ a.1 + c.1 from h]
  zero_le_one := by change (0 : ℚ) ≤ 1; norm_num
  mul_lt_mul_of_pos_left a ha b c hbc := mul_lt_mul_of_pos_left (a := a.1) hbc ha
  mul_lt_mul_of_pos_right a ha b c hbc := mul_lt_mul_of_pos_right (a := a.1) hbc ha
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩

private lemma algebraMap_hahnZInvP_eq_single_zero
    {K₀ : Type*} [Field K₀] (p : ℕ) [Fact p.Prime] (c : K₀) :
    algebraMap K₀ (HahnSeries (ZInvPSubring p) K₀) c = HahnSeries.single 0 c := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]

private lemma charP_hahnSeries {Γ : Type*} [AddCommMonoid Γ] [PartialOrder Γ]
    [IsOrderedCancelAddMonoid Γ] {K₀ : Type*} [CommRing K₀] (p : ℕ) [CharP K₀ p] :
    CharP (HahnSeries Γ K₀) p := by
  constructor; intro n
  have hC : (n : HahnSeries Γ K₀) = HahnSeries.single (0 : Γ) (n : K₀) := by
    rw [← map_natCast (algebraMap K₀ (HahnSeries Γ K₀)), ← HahnSeries.C_eq_algebraMap,
      HahnSeries.C_apply]
  rw [hC]; constructor
  · intro h
    have hc := congrArg (fun f : HahnSeries Γ K₀ => f.coeff 0) h
    rw [HahnSeries.coeff_single_same, HahnSeries.coeff_zero] at hc
    exact (CharP.cast_eq_zero_iff K₀ p n).mp hc
  · intro h; rw [(CharP.cast_eq_zero_iff K₀ p n).mpr h, map_zero]

/-- Canonical rank-1 valuation on `HahnSeries (ZInvPSubring p) K₀` with value group `ℤ[1/p]`. -/
noncomputable def hahnZInvPVal (K₀ : Type*) [Field K₀] (p : ℕ) [Fact p.Prime] :
    Valuation (HahnSeries (ZInvPSubring p) K₀)
      (WithZero (Multiplicative (ZInvPSubring p)ᵒᵈ)) where
  toFun x := by
    classical
    exact if x = 0 then 0 else WithZero.coe (Multiplicative.ofAdd (OrderDual.toDual x.order))
  map_zero' := by classical simp
  map_one' := by
    classical
    rw [ite_eq_right (fun h => absurd h one_ne_zero), HahnSeries.order_one]
    rfl
  map_mul' x y := by
    classical
    by_cases hx : x = 0
    · simp [hx]
    · by_cases hy : y = 0
      · simp [hy]
      · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
        simp only [hx, hy, hxy, ↓reduceIte]
        rw [HahnSeries.order_mul hx hy]
        rfl
  map_add_le_max' x y := by
    classical
    by_cases hxy : x + y = 0
    · simp [hxy]
    · by_cases hx : x = 0
      · simp [hx]
      · by_cases hy : y = 0
        · simp [hy]
        · simp only [hxy, hx, hy, ↓reduceIte]
          have hmin : min x.orderTop y.orderTop ≤ (x + y).orderTop :=
            HahnSeries.min_orderTop_le_orderTop_add
          rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx,
            ← HahnSeries.order_eq_orderTop_of_ne_zero hy,
            ← HahnSeries.order_eq_orderTop_of_ne_zero hxy] at hmin
          have hle : min x.order y.order ≤ (x + y).order := by
            rw [← WithTop.coe_min, WithTop.coe_le_coe] at hmin
            exact hmin
          rcases le_total x.order y.order with hord | hord
          · rw [min_eq_left hord] at hle
            exact le_trans (WithZero.coe_le_coe.mpr hle) (le_max_left _ _)
          · rw [min_eq_right hord] at hle
            exact le_trans (WithZero.coe_le_coe.mpr hle) (le_max_right _ _)

private lemma hahnZInvPVal_of_ne {K₀ : Type*} [Field K₀] {p : ℕ} [Fact p.Prime]
    {x : HahnSeries (ZInvPSubring p) K₀} (hx : x ≠ 0) :
    hahnZInvPVal K₀ p x = WithZero.coe (Multiplicative.ofAdd (OrderDual.toDual x.order)) := by
  classical
  change (if x = 0 then 0 else _) = _
  simp [hx]

private lemma hahnZInvPVal_le_one_iff {K₀ : Type*} [Field K₀] {p : ℕ} [Fact p.Prime]
    (x : HahnSeries (ZInvPSubring p) K₀) :
    hahnZInvPVal K₀ p x ≤ 1 ↔ x = 0 ∨ (0 : ZInvPSubring p) ≤ x.order := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [hahnZInvPVal_of_ne hx]
    simp only [hx, false_or]
    change WithZero.coe (Multiplicative.ofAdd (OrderDual.toDual x.order)) ≤
      WithZero.coe (Multiplicative.ofAdd (OrderDual.toDual (0 : ZInvPSubring p))) ↔ _
    rw [WithZero.coe_le_coe]
    rfl

private lemma hahnZInvPVal_lt_one_iff {K₀ : Type*} [Field K₀] {p : ℕ} [Fact p.Prime]
    (x : HahnSeries (ZInvPSubring p) K₀) :
    hahnZInvPVal K₀ p x < 1 ↔ x = 0 ∨ (0 : ZInvPSubring p) < x.order := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [hahnZInvPVal_of_ne hx]
    simp only [hx, false_or]
    change WithZero.coe (Multiplicative.ofAdd (OrderDual.toDual x.order)) <
      WithZero.coe (Multiplicative.ofAdd (OrderDual.toDual (0 : ZInvPSubring p))) ↔ _
    rw [WithZero.coe_lt_coe]
    rfl

private lemma hahnZInvPVal_gt_one_iff {K₀ : Type*} [Field K₀] {p : ℕ} [Fact p.Prime]
    (x : HahnSeries (ZInvPSubring p) K₀) :
    1 < hahnZInvPVal K₀ p x ↔ x ≠ 0 ∧ x.order < (0 : ZInvPSubring p) := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [hahnZInvPVal_of_ne hx]
    simp only [hx, ne_eq, not_false_eq_true, true_and]
    change WithZero.coe (Multiplicative.ofAdd (OrderDual.toDual (0 : ZInvPSubring p))) <
      WithZero.coe (Multiplicative.ofAdd (OrderDual.toDual x.order)) ↔ _
    rw [WithZero.coe_lt_coe]
    rfl

private lemma hahnZInvPVal_lt_iff_order_gt {K₀ : Type*} [Field K₀] {p : ℕ} [Fact p.Prime]
    {x y : HahnSeries (ZInvPSubring p) K₀} (hx : x ≠ 0) (hy : y ≠ 0) :
    hahnZInvPVal K₀ p x < hahnZInvPVal K₀ p y ↔ y.order < x.order := by
  rw [hahnZInvPVal_of_ne hx, hahnZInvPVal_of_ne hy, WithZero.coe_lt_coe]
  rfl

/-- Element `1 / p^n ∈ ℤ[1/p]`. -/
def zInvPRoot (p : ℕ) [Fact p.Prime] (n : ℕ) : ZInvPSubring p :=
  ⟨(1 : ℚ) / (p : ℚ) ^ n, ⟨1, n, by simp⟩⟩

private lemma zInvPRoot_pos (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    (0 : ZInvPSubring p) < zInvPRoot p n := by
  change (0 : ℚ) < (1 : ℚ) / (p : ℚ) ^ n
  have hppos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  positivity

private lemma zInvPRoot_strictAnti (p : ℕ) [hp : Fact p.Prime] :
    StrictAnti (zInvPRoot p) := by
  refine strictAnti_nat_of_succ_lt fun n => ?_
  change (1 : ℚ) / (p : ℚ) ^ (n + 1) < (1 : ℚ) / (p : ℚ) ^ n
  have hppos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  have hpos1 : (0 : ℚ) < (p : ℚ) ^ n := by positivity
  have hp1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.one_lt
  rw [div_lt_div_iff₀ (by positivity) hpos1, one_mul, one_mul, pow_succ]
  exact lt_mul_of_one_lt_right hpos1 hp1

private lemma zInvPRoot_nsmul_succ (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    p • zInvPRoot p (n + 1) = zInvPRoot p n := by
  apply Subtype.ext
  change (p : ℚ) * ((1 : ℚ) / (p : ℚ) ^ (n + 1)) = (1 : ℚ) / (p : ℚ) ^ n
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [pow_succ]; field_simp [hpq]

/-- `ε = t^1 ∈ HahnSeries (ZInvPSubring p) K₀`. -/
noncomputable def epsHahn (K₀ : Type*) [Field K₀] (p : ℕ) [Fact p.Prime] :
    HahnSeries (ZInvPSubring p) K₀ :=
  HahnSeries.single (1 : ZInvPSubring p) (1 : K₀)

/-- `ε^{1/p^n} = t^{1/p^n} ∈ HahnSeries (ZInvPSubring p) K₀`. -/
noncomputable def epsRootHahn (K₀ : Type*) [Field K₀] (p : ℕ) [Fact p.Prime] (n : ℕ) :
    HahnSeries (ZInvPSubring p) K₀ :=
  HahnSeries.single (zInvPRoot p n) (1 : K₀)

private lemma epsRootHahn_zero (K₀ : Type*) [Field K₀] (p : ℕ) [Fact p.Prime] :
    epsRootHahn K₀ p 0 = epsHahn K₀ p := by
  dsimp only [epsRootHahn, epsHahn]
  have h0 : zInvPRoot p 0 = (1 : ZInvPSubring p) := Subtype.ext (by simp [zInvPRoot])
  rw [h0]

private lemma epsRootHahn_pow_p (K₀ : Type*) [Field K₀] (p : ℕ) [Fact p.Prime] (n : ℕ) :
    epsRootHahn K₀ p (n + 1) ^ p = epsRootHahn K₀ p n := by
  dsimp only [epsRootHahn]
  rw [HahnSeries.single_pow, one_pow, zInvPRoot_nsmul_succ]

private lemma epsRootHahn_pow_p_pow (K₀ : Type*) [Field K₀] (p : ℕ) [Fact p.Prime] :
    ∀ (d n : ℕ), epsRootHahn K₀ p (n + d) ^ (p ^ d) = epsRootHahn K₀ p n
  | 0, n => by simp
  | d + 1, n => by
    rw [pow_succ, pow_mul, show n + (d + 1) = (n + 1) + d by omega,
      epsRootHahn_pow_p_pow K₀ p d (n + 1), epsRootHahn_pow_p]

private lemma single_inv_eq {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] {K₀ : Type*} [Field K₀] (g : Γ) :
    (HahnSeries.single g (1 : K₀))⁻¹ = HahnSeries.single (-g) (1 : K₀) := by
  apply inv_eq_of_mul_eq_one_right
  rw [HahnSeries.single_mul_single, add_neg_cancel, one_mul]
  rfl

/-- The Kuhlmann base subfield `K = K₀(ε^{1/p^∞}) ⊂ HahnSeries (ZInvPSubring p) K₀`. -/
noncomputable def kuhlmannBase (K₀ : Type*) [Field K₀] (p : ℕ) [Fact p.Prime] :
    IntermediateField K₀ (HahnSeries (ZInvPSubring p) K₀) :=
  IntermediateField.adjoin K₀ (Set.range (epsRootHahn K₀ p))

private lemma epsHahn_mem_kuhlmannBase (K₀ : Type*) [Field K₀] (p : ℕ) [Fact p.Prime] :
    epsHahn K₀ p ∈ kuhlmannBase K₀ p := by
  rw [← epsRootHahn_zero K₀ p]
  exact IntermediateField.subset_adjoin K₀ _ ⟨0, rfl⟩

/-- Explicit Kuhlmann Artin–Schreier root `z = ∑_{n≥1} ε^{-1/p^n} ∈ HahnSeries (ZInvPSubring p) K₀`. -/
noncomputable def zKuhlmann (K₀ : Type*) [Field K₀] (p : ℕ) [hp : Fact p.Prime] :
    HahnSeries (ZInvPSubring p) K₀ where
  coeff g := by
    classical
    exact if ∃ n : ℕ, g = -zInvPRoot p (n + 1) then (1 : K₀) else 0
  isPWO_support' := by
    classical
    rw [Set.isPWO_iff_exists_monotone_subseq]
    intro f hf
    have hex : ∀ k : ℕ, ∃ n : ℕ, f k = -zInvPRoot p (n + 1) := by
      intro k
      have hk := hf k
      simp only [Function.mem_support, ne_eq] at hk
      by_contra hno
      simp only [hno, ↓reduceIte, not_true_eq_false] at hk
    let a : ℕ → ℕ := fun k => Classical.choose (hex k)
    have ha : ∀ k : ℕ, f k = -zInvPRoot p (a k + 1) := fun k => Classical.choose_spec (hex k)
    have hmono : StrictMono (fun n : ℕ => -zInvPRoot p (n + 1)) := fun m n hmn =>
      neg_lt_neg (zInvPRoot_strictAnti p (Nat.add_lt_add_right hmn 1))
    -- Any sequence `a : ℕ → ℕ` has a pair `i < j` with `a i ≤ a j` (no infinite strict descent in `ℕ`)!
    have hex_pair : ∃ i j : ℕ, i < j ∧ a i ≤ a j := by
      by_contra hno
      push Not at hno
      have hdec : ∀ k : ℕ, a k + k ≤ a 0 := by
        intro k
        induction k with
        | zero => omega
        | succ k ih =>
          have hlt := hno k (k + 1) (Nat.lt_succ_self k)
          omega
      have := hdec (a 0 + 1)
      omega
    obtain ⟨i, j, hij, haij⟩ := hex_pair
    -- Wait: `Set.isPWO_iff_exists_monotone_subseq` wants a monotone subsequence; use `Set.IsPWO` directly
    -- via `Set.isPWO_of_isWF`? Actually let's use `StrictMono.isPWO_range`!
    -- Even better: `Set.IsPWO.mono` on `Set.range (fun n => -zInvPRoot p (n + 1))`!
    -- For any `f` in the range, wait: `isPWO_iff_exists_monotone_subseq` requires a full `StrictMono` `g : ℕ → ℕ`!
    -- Prove `∃ g : ℕ → ℕ, StrictMono g ∧ Monotone (a ∘ g)` by taking `g 0 := argmin_k (a k)`, etc.!
    have hsub : ∃ g : ℕ → ℕ, StrictMono g ∧ Monotone (a ∘ g) := by
      -- Since `ℕ` is well-ordered, every nonempty suffix `{k | m ≤ k}` has a minimizer of `a k`!
      have hmin : ∀ m : ℕ, ∃ k ≥ m, ∀ j ≥ m, a k ≤ a j := fun m => by
        let S : Set ℕ := {v | ∃ k ≥ m, a k = v}
        have hne : S.Nonempty := ⟨a m, m, le_rfl, rfl⟩
        obtain ⟨k, hkm, hkeq⟩ := Nat.sInf_mem hne
        exact ⟨k, hkm, fun j hjm => hkeq ▸ Nat.sInf_le ⟨j, hjm, rfl⟩⟩
      let next (m : ℕ) : ℕ := Classical.choose (hmin m)
      have hnext_ge : ∀ m, m ≤ next m := fun m => (Classical.choose_spec (hmin m)).1
      have hnext_min : ∀ m j, m ≤ j → a (next m) ≤ a j := fun m => (Classical.choose_spec (hmin m)).2
      let g : ℕ → ℕ := Nat.rec (next 0) (fun _ prev => next (prev + 1))
      have hg_strict : StrictMono g := strictMono_nat_of_lt_succ fun n =>
        Nat.lt_of_succ_le (hnext_ge (g n + 1))
      have hag_mono : Monotone (a ∘ g) := monotone_nat_of_le_succ fun n => by
        change a (g n) ≤ a (g (n + 1))
        cases n with
        | zero => exact hnext_min 0 (g 1) (Nat.zero_le _)
        | succ m =>
          have hge : g m + 1 ≤ g (m + 2) := Nat.succ_le_of_lt (hg_strict (by omega : m < m + 2))
          exact hnext_min (g m + 1) (g (m + 2)) hge
      exact ⟨g, hg_strict, hag_mono⟩
    obtain ⟨g, hg_strict, hag_mono⟩ := hsub
    exact ⟨OrderEmbedding.ofStrictMono g hg_strict, fun m n hmn => by
      change f (g m) ≤ f (g n)
      rw [ha (g m), ha (g n)]
      exact hmono.monotone (hag_mono hmn)⟩

private lemma support_pow_neg_of_support_neg
    {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ]
    {K₀ : Type*} [Field K₀] {f : HahnSeries Γ K₀}
    (hneg : ∀ g ∈ f.support, g < 0) :
    ∀ k : ℕ, 1 ≤ k → ∀ g ∈ (f ^ k).support, g < 0 := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa using hneg
    | succ m =>
      intro g hg
      rw [pow_succ] at hg
      obtain ⟨a, ha, b, hb, rfl⟩ := HahnSeries.support_mul_subset hg
      exact add_neg (ih (by omega) a ha) (hneg b hb)

/-- **Exact Artin–Schreier Identity for `zKuhlmann` in `HahnSeries (ZInvPSubring p) K₀`:**
`zKuhlmann^p - zKuhlmann = ε⁻¹`! -/
theorem zKuhlmann_as_eq
    (K₀ : Type*) [Field K₀] (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] :
    zKuhlmann K₀ p ^ p - zKuhlmann K₀ p = (epsHahn K₀ p)⁻¹ := by
  classical
  have : CharP (HahnSeries (ZInvPSubring p) K₀) p := charP_hahnSeries p
  rw [epsHahn, single_inv_eq]
  have hz_neg : ∀ g ∈ (zKuhlmann K₀ p).support, g < 0 := by
    intro g hg
    simp only [HahnSeries.mem_support, zKuhlmann] at hg
    by_contra hge
    have hno : ¬ ∃ n : ℕ, g = -zInvPRoot p (n + 1) := by
      rintro ⟨n, rfl⟩
      exact hge (neg_lt_zero.mpr (zInvPRoot_pos p (n + 1)))
    simp [hno] at hg
  ext q
  by_cases hq : 0 ≤ q
  · -- For `q ≥ 0`, every term of `z`, `z^p`, and `single (-1) 1` has strictly negative exponent!
    have hzp0 : (zKuhlmann K₀ p ^ p).coeff q = 0 := by
      by_contra hne
      exact not_lt_of_ge hq (support_pow_neg_of_support_neg hz_neg p hp.out.pos q hne)
    have hz0 : (zKuhlmann K₀ p).coeff q = 0 := by
      by_contra hne
      exact not_lt_of_ge hq (hz_neg q hne)
    have hs0 : (HahnSeries.single (-(1 : ZInvPSubring p)) (1 : K₀)).coeff q = 0 := by
      rw [HahnSeries.coeff_single]
      have hne : -(1 : ZInvPSubring p) ≠ q := by
        intro heq
        have hlt : -(1 : ZInvPSubring p) < 0 := by change (-1 : ℚ) < 0; norm_num
        exact not_lt_of_ge hq (heq ▸ hlt)
      exact ite_eq_right (fun h => absurd h.symm hne)
    rw [HahnSeries.coeff_sub, hzp0, hz0, sub_self, hs0]
  · -- For `q < 0`, pick `N` so `q < -1/p^N` and split `z = zN + rN`!
    have hq_lt : q < 0 := lt_of_not_ge hq
    have hq_neg : (0 : ℚ) < -q.1 := by
      have : q.1 < 0 := hq_lt; linarith
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (-q.1)⁻¹
    have hq_lt_root : q < -zInvPRoot p N := by
      change q.1 < -((1 : ℚ) / (p : ℚ) ^ N)
      have hNp : (N : ℚ) < (p : ℚ) ^ N := by
        have hnat : N < p ^ N := Nat.lt_pow_self hp.out.one_lt
        exact_mod_cast hnat
      have hinv : (-q.1)⁻¹ < (p : ℚ) ^ N := hN_gt.trans hNp
      have hdiv : (1 : ℚ) / (p : ℚ) ^ N < -q.1 := by
        rw [one_div, ← inv_inv (-q.1)]
        exact inv_strictAnti₀ (inv_pos.mpr hq_neg) hinv
      linarith
    let zN : HahnSeries (ZInvPSubring p) K₀ :=
      ∑ n ∈ Finset.range N, HahnSeries.single (-zInvPRoot p (n + 1)) (1 : K₀)
    let rN : HahnSeries (ZInvPSubring p) K₀ := zKuhlmann K₀ p - zN
    have hz_split : zKuhlmann K₀ p = zN + rN := by simp [rN]
    have hzN_coeff : ∀ g : ZInvPSubring p,
        zN.coeff g = if ∃ n < N, g = -zInvPRoot p (n + 1) then (1 : K₀) else 0 := by
      intro g
      dsimp only [zN]
      rw [HahnSeries.coeff_sum]
      by_cases h : ∃ n < N, g = -zInvPRoot p (n + 1)
      · rcases h with ⟨n, hnN, rfl⟩
        have hex : ∃ m < N, -zInvPRoot p (n + 1) = -zInvPRoot p (m + 1) := ⟨n, hnN, rfl⟩
        simp only [hex, ↓reduceIte]
        rw [Finset.sum_eq_single n]
        · simp
        · intro m _ hmn
          rw [HahnSeries.coeff_single]
          have hne : -zInvPRoot p (n + 1) ≠ -zInvPRoot p (m + 1) := fun heq => by
            have h1 := neg_inj.mp heq
            have h2 := zInvPRoot_strictAnti p |>.injective h1
            exact hmn (Nat.succ.inj h2).symm
          exact ite_eq_right (fun heq => absurd heq hne)
        · intro hn; exact absurd (Finset.mem_range.mpr hnN) hn
      · simp only [h, ↓reduceIte]
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [Finset.mem_range] at hm
        rw [HahnSeries.coeff_single]
        have hne : g ≠ -zInvPRoot p (m + 1) := fun heq => h ⟨m, hm, heq⟩
        exact ite_eq_right (fun heq => absurd heq hne)
    have hrN_ge : ∀ g ∈ rN.support, -zInvPRoot p (N + 1) ≤ g := by
      intro g hg
      rw [HahnSeries.mem_support, HahnSeries.coeff_sub, hzN_coeff] at hg
      change (if ∃ n, g = -zInvPRoot p (n + 1) then (1 : K₀) else 0) -
        (if ∃ n < N, g = -zInvPRoot p (n + 1) then (1 : K₀) else 0) ≠ 0 at hg
      by_cases h1 : ∃ n, g = -zInvPRoot p (n + 1)
      · rcases h1 with ⟨n, rfl⟩
        by_cases hn : n < N
        · exfalso
          have h1' : ∃ m, zInvPRoot p (n + 1) = zInvPRoot p (m + 1) := ⟨n, rfl⟩
          have h2 : ∃ m < N, zInvPRoot p (n + 1) = zInvPRoot p (m + 1) := ⟨n, hn, rfl⟩
          simp only [neg_inj] at hg
          simp [h1', h2] at hg
        · exact neg_le_neg (zInvPRoot_strictAnti p |>.antitone (by omega : N + 1 ≤ n + 1))
      · have h2 : ¬ ∃ n < N, g = -zInvPRoot p (n + 1) := fun ⟨n, _, hn⟩ => h1 ⟨n, hn⟩
        simp [h1, h2] at hg
    have hrN_order : ((-zInvPRoot p (N + 1) : ZInvPSubring p) : WithTop (ZInvPSubring p)) ≤ rN.orderTop := by
      by_cases hr0 : rN = 0
      · rw [hr0, HahnSeries.orderTop_zero]; exact le_top
      · rw [← HahnSeries.order_eq_orderTop_of_ne_zero hr0, WithTop.coe_le_coe]
        exact hrN_ge rN.order (by rw [HahnSeries.mem_support, ← HahnSeries.leadingCoeff_eq]; exact HahnSeries.leadingCoeff_ne_zero.mpr hr0)
    have hrNp_order : ((-zInvPRoot p N : ZInvPSubring p) : WithTop (ZInvPSubring p)) ≤ (rN ^ p).orderTop := by
      have hnsmul : (p • (-zInvPRoot p (N + 1)) : ZInvPSubring p) = -zInvPRoot p N := by
        rw [smul_neg, zInvPRoot_nsmul_succ]
      have h1 : (p • ((-zInvPRoot p (N + 1) : ZInvPSubring p) : WithTop (ZInvPSubring p))) ≤ p • rN.orderTop :=
        nsmul_le_nsmul_right hrN_order p
      have h2 := HahnSeries.orderTop_nsmul_le_orderTop_pow (x := rN) (n := p)
      have h3 : (p • ((-zInvPRoot p (N + 1) : ZInvPSubring p) : WithTop (ZInvPSubring p))) =
          ((-zInvPRoot p N : ZInvPSubring p) : WithTop (ZInvPSubring p)) := by
        rw [← WithTop.coe_nsmul, hnsmul]
      exact h3 ▸ h1.trans h2
    have hrN_q : rN.coeff q = 0 := by
      by_contra hne
      have hle := hrN_ge q hne
      have hlt : -zInvPRoot p N < -zInvPRoot p (N + 1) :=
        neg_lt_neg (zInvPRoot_strictAnti p (Nat.lt_succ_self N))
      exact not_lt_of_ge hle (hq_lt_root.trans hlt)
    have hrNp_q : (rN ^ p).coeff q = 0 := by
      by_cases hrp0 : rN ^ p = 0
      · rw [hrp0, HahnSeries.coeff_zero]
      · rw [← HahnSeries.order_eq_orderTop_of_ne_zero hrp0, WithTop.coe_le_coe] at hrNp_order
        exact HahnSeries.coeff_eq_zero_of_lt_order (hq_lt_root.trans_le hrNp_order)
    -- Finite telescoping `zN ^ p - zN = single (-1) 1 - single (-zInvPRoot p N) 1`!
    have hzN_tele : zN ^ p - zN =
        HahnSeries.single (-(1 : ZInvPSubring p)) (1 : K₀) -
          HahnSeries.single (-zInvPRoot p N) (1 : K₀) := by
      have hgen : ∀ M : ℕ,
          (∑ n ∈ Finset.range M, HahnSeries.single (-zInvPRoot p (n + 1)) (1 : K₀)) ^ p -
          (∑ n ∈ Finset.range M, HahnSeries.single (-zInvPRoot p (n + 1)) (1 : K₀)) =
          HahnSeries.single (-(1 : ZInvPSubring p)) (1 : K₀) -
            HahnSeries.single (-zInvPRoot p M) (1 : K₀) := by
        intro M
        induction M with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty, zero_pow hp.out.ne_zero, sub_self]
          have h0 : zInvPRoot p 0 = (1 : ZInvPSubring p) := by apply Subtype.ext; simp [zInvPRoot]
          rw [h0, sub_self]
        | succ M ih =>
          rw [Finset.sum_range_succ, add_pow_char, HahnSeries.single_pow, one_pow,
            smul_neg, zInvPRoot_nsmul_succ]
          calc (∑ n ∈ Finset.range M, HahnSeries.single (-zInvPRoot p (n + 1)) (1 : K₀)) ^ p +
                HahnSeries.single (-zInvPRoot p M) (1 : K₀) -
                ((∑ n ∈ Finset.range M, HahnSeries.single (-zInvPRoot p (n + 1)) (1 : K₀)) +
                  HahnSeries.single (-zInvPRoot p (M + 1)) (1 : K₀))
              = ((∑ n ∈ Finset.range M, HahnSeries.single (-zInvPRoot p (n + 1)) (1 : K₀)) ^ p -
                  (∑ n ∈ Finset.range M, HahnSeries.single (-zInvPRoot p (n + 1)) (1 : K₀))) +
                HahnSeries.single (-zInvPRoot p M) (1 : K₀) -
                HahnSeries.single (-zInvPRoot p (M + 1)) (1 : K₀) := by ring
            _ = (HahnSeries.single (-(1 : ZInvPSubring p)) (1 : K₀) -
                  HahnSeries.single (-zInvPRoot p M) (1 : K₀)) +
                HahnSeries.single (-zInvPRoot p M) (1 : K₀) -
                HahnSeries.single (-zInvPRoot p (M + 1)) (1 : K₀) := by rw [ih]
            _ = HahnSeries.single (-(1 : ZInvPSubring p)) (1 : K₀) -
                HahnSeries.single (-zInvPRoot p (M + 1)) (1 : K₀) := by ring
      exact hgen N
    have hsplit_as : zKuhlmann K₀ p ^ p - zKuhlmann K₀ p =
        (zN ^ p - zN) + (rN ^ p - rN) := by
      conv_lhs => rw [hz_split, add_pow_char]
      ring
    rw [hsplit_as, hzN_tele, HahnSeries.coeff_add, HahnSeries.coeff_sub, HahnSeries.coeff_sub,
      hrNp_q, hrN_q, sub_self, add_zero]
    have hsN_q : (HahnSeries.single (-zInvPRoot p N) (1 : K₀)).coeff q = 0 := by
      rw [HahnSeries.coeff_single]
      exact ite_eq_right (fun heq => absurd heq hq_lt_root.ne)
    rw [hsN_q, sub_zero]

/-- **Kuhlmann Artin–Schreier Distance Lower Bound (`1 < w(ε⁻¹ - (e^p - e))` for ALL `e ∈ K`):**
Every element `e ∈ K = K₀(ε^{1/p^∞})` lies in some finite stage `K₀(ε^{1/p^N})`, whose orders are
integer multiples of `1/p^N`; by `kuhlmann_finiteStage_telescope`, `ε⁻¹ - (e^p - e)` ALWAYS has
strictly negative order (`1 < hahnZInvPVal (ε⁻¹ - (e^p - e))`)! -/
theorem kuhlmannBase_as_val_gt_one
    (K₀ : Type*) [Field K₀] (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    (e : kuhlmannBase K₀ p) :
    1 < hahnZInvPVal K₀ p ((epsHahn K₀ p)⁻¹ - (e.1 ^ p - e.1)) := by
  have : CharP (HahnSeries (ZInvPSubring p) K₀) p := charP_hahnSeries p
  -- Step 1: Every `e ∈ kuhlmannBase` lies in `IntermediateField.adjoin K₀ {epsRootHahn N}` for some `N ≥ 1`!
  let UnionStages : IntermediateField K₀ (HahnSeries (ZInvPSubring p) K₀) :=
    { carrier := {x | ∃ N : ℕ, 1 ≤ N ∧ x ∈ IntermediateField.adjoin K₀ ({epsRootHahn K₀ p N} : Set _)}
      mul_mem' := by
        rintro x₁ x₂ ⟨N₁, hN₁, hx₁⟩ ⟨N₂, hN₂, hx₂⟩
        let M := max N₁ N₂
        have hsub : ∀ N ≤ M,
            IntermediateField.adjoin K₀ ({epsRootHahn K₀ p N} : Set _) ≤
            IntermediateField.adjoin K₀ ({epsRootHahn K₀ p M} : Set _) := by
          intro N hNM
          rw [IntermediateField.adjoin_le_iff]
          rintro _ rfl
          have heq : epsRootHahn K₀ p N = epsRootHahn K₀ p M ^ (p ^ (M - N)) := by
            have h := epsRootHahn_pow_p_pow K₀ p (M - N) N
            rw [Nat.add_sub_of_le hNM] at h
            exact h.symm
          rw [heq]; exact pow_mem (IntermediateField.subset_adjoin K₀ _ rfl) _
        exact ⟨M, hN₁.trans (le_max_left _ _),
          mul_mem (hsub N₁ (le_max_left _ _) hx₁) (hsub N₂ (le_max_right _ _) hx₂)⟩
      add_mem' := by
        rintro x₁ x₂ ⟨N₁, hN₁, hx₁⟩ ⟨N₂, hN₂, hx₂⟩
        let M := max N₁ N₂
        have hsub : ∀ N ≤ M,
            IntermediateField.adjoin K₀ ({epsRootHahn K₀ p N} : Set _) ≤
            IntermediateField.adjoin K₀ ({epsRootHahn K₀ p M} : Set _) := by
          intro N hNM
          rw [IntermediateField.adjoin_le_iff]
          rintro _ rfl
          have heq : epsRootHahn K₀ p N = epsRootHahn K₀ p M ^ (p ^ (M - N)) := by
            have h := epsRootHahn_pow_p_pow K₀ p (M - N) N
            rw [Nat.add_sub_of_le hNM] at h
            exact h.symm
          rw [heq]; exact pow_mem (IntermediateField.subset_adjoin K₀ _ rfl) _
        exact ⟨M, hN₁.trans (le_max_left _ _),
          add_mem (hsub N₁ (le_max_left _ _) hx₁) (hsub N₂ (le_max_right _ _) hx₂)⟩
      algebraMap_mem' := fun c => ⟨1, le_rfl, IntermediateField.algebraMap_mem _ c⟩
      inv_mem' := by rintro x₁ ⟨N₁, hN₁, hx₁⟩; exact ⟨N₁, hN₁, inv_mem hx₁⟩ }
  have hle_union : kuhlmannBase K₀ p ≤ UnionStages := by
    rw [kuhlmannBase, IntermediateField.adjoin_le_iff]
    rintro _ ⟨k, rfl⟩
    refine ⟨max k 1, le_max_right _ _, ?_⟩
    have hle : k ≤ max k 1 := le_max_left _ _
    have heq : epsRootHahn K₀ p k = epsRootHahn K₀ p (max k 1) ^ (p ^ (max k 1 - k)) := by
      have h := epsRootHahn_pow_p_pow K₀ p (max k 1 - k) k
      rw [Nat.add_sub_of_le hle] at h
      exact h.symm
    rw [heq]
    exact pow_mem (IntermediateField.subset_adjoin K₀ _ rfl) _
  obtain ⟨N, hN1, heN⟩ := hle_union e.2
  -- Step 2: Every nonzero element of stage `N` has order `m • zInvPRoot p N` for some `m : ℤ`,
  -- via `HahnSeries.embDomainRingHom : HahnSeries ℤ K₀ →+* HahnSeries (ZInvPSubring p) K₀`!
  let scaleN : ℤ →+ ZInvPSubring p :=
    { toFun := fun m => m • zInvPRoot p N
      map_zero' := zero_zsmul _
      map_add' := fun a b => add_zsmul _ a b }
  have hscaleN_mono : ∀ a b : ℤ, scaleN a ≤ scaleN b ↔ a ≤ b := by
    intro a b
    change (a : ℚ) * ((1 : ℚ) / (p : ℚ) ^ N) ≤ (b : ℚ) * ((1 : ℚ) / (p : ℚ) ^ N) ↔ a ≤ b
    have hppos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
    have hpos : (0 : ℚ) < (1 : ℚ) / (p : ℚ) ^ N := by positivity
    rw [mul_le_mul_iff_left₀ hpos, Int.cast_le]
  have hscaleN_inj : Function.Injective scaleN := fun a b h =>
    le_antisymm ((hscaleN_mono a b).mp h.le) ((hscaleN_mono b a).mp h.ge)
  let scaleNEmb : ℤ ↪o ZInvPSubring p :=
    ⟨⟨scaleN, hscaleN_inj⟩, fun {a b} => hscaleN_mono a b⟩
  let embN : HahnSeries ℤ K₀ →+* HahnSeries (ZInvPSubring p) K₀ :=
    HahnSeries.embDomainRingHom scaleN hscaleN_inj hscaleN_mono
  let EmbField : IntermediateField K₀ (HahnSeries (ZInvPSubring p) K₀) :=
    { carrier := Set.range embN
      mul_mem' := by rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩; exact ⟨y₁ * y₂, map_mul embN y₁ y₂⟩
      add_mem' := by rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩; exact ⟨y₁ + y₂, map_add embN y₁ y₂⟩
      algebraMap_mem' := fun c => by
        refine ⟨HahnSeries.single (0 : ℤ) c, ?_⟩
        rw [algebraMap_hahnZInvP_eq_single_zero p c]
        ext g
        change (HahnSeries.embDomain scaleNEmb (HahnSeries.single (0 : ℤ) c)).coeff g =
          (HahnSeries.single (0 : ZInvPSubring p) c).coeff g
        rw [HahnSeries.embDomain_single]
        have hz : scaleNEmb 0 = (0 : ZInvPSubring p) := zero_zsmul _
        rw [hz]
      inv_mem' := by rintro _ ⟨y₁, rfl⟩; exact ⟨y₁⁻¹, map_inv₀ embN y₁⟩ }
  have hstage_sub : IntermediateField.adjoin K₀ ({epsRootHahn K₀ p N} : Set _) ≤ EmbField := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ rfl
    refine ⟨HahnSeries.single (1 : ℤ) (1 : K₀), ?_⟩
    ext g
    change (HahnSeries.embDomain scaleNEmb (HahnSeries.single (1 : ℤ) (1 : K₀))).coeff g =
      (epsRootHahn K₀ p N).coeff g
    rw [HahnSeries.embDomain_single]
    have h1 : scaleNEmb 1 = zInvPRoot p N := one_zsmul _
    rw [h1]; rfl
  -- Step 3: Telescope `ε⁻¹ = π_N⁻¹ + (e_N^p - e_N)` with `e_N ∈ stage N`!
  let π_N : HahnSeries (ZInvPSubring p) K₀ := epsRootHahn K₀ p N
  let e_N : HahnSeries (ZInvPSubring p) K₀ := ∑ k ∈ Finset.range N, (π_N ^ (p ^ k))⁻¹
  have heN_mem : e_N ∈ IntermediateField.adjoin K₀ ({π_N} : Set _) :=
    sum_mem fun k _ => inv_mem (pow_mem (IntermediateField.subset_adjoin K₀ _ rfl) _)
  have htele : e_N ^ p - e_N = (π_N ^ (p ^ N))⁻¹ - π_N⁻¹ :=
    kuhlmann_finiteStage_telescope p π_N N
  have hπN_pow : π_N ^ (p ^ N) = epsHahn K₀ p := by
    have h1 := epsRootHahn_pow_p_pow K₀ p N 0
    rw [zero_add, epsRootHahn_zero] at h1
    exact h1
  rw [hπN_pow] at htele
  let f : HahnSeries (ZInvPSubring p) K₀ := e.1 - e_N
  have hf_mem : f ∈ IntermediateField.adjoin K₀ ({π_N} : Set _) := sub_mem heN heN_mem
  have hdiff_eq : (epsHahn K₀ p)⁻¹ - (e.1 ^ p - e.1) = π_N⁻¹ - (f ^ p - f) := by
    have he_eq : e.1 = f + e_N := by simp [f]
    rw [he_eq, add_pow_char]
    calc (epsHahn K₀ p)⁻¹ - (f ^ p + e_N ^ p - (f + e_N))
        = (epsHahn K₀ p)⁻¹ - (e_N ^ p - e_N) - (f ^ p - f) := by ring
      _ = (epsHahn K₀ p)⁻¹ - ((epsHahn K₀ p)⁻¹ - π_N⁻¹) - (f ^ p - f) := by rw [htele]
      _ = π_N⁻¹ - (f ^ p - f) := by ring
  rw [hdiff_eq]
  have hπ_inv_val : 1 < hahnZInvPVal K₀ p π_N⁻¹ := by
    rw [hahnZInvPVal_gt_one_iff]
    have hinv : π_N⁻¹ = HahnSeries.single (-zInvPRoot p N) (1 : K₀) := single_inv_eq _
    rw [hinv]
    refine ⟨HahnSeries.single_ne_zero one_ne_zero, ?_⟩
    rw [HahnSeries.order_single one_ne_zero]
    exact neg_lt_zero.mpr (zInvPRoot_pos p N)
  by_cases hf_le : hahnZInvPVal K₀ p f ≤ 1
  · -- Case 1: `w(f) ≤ 1`, so `w(f^p - f) ≤ 1 < w(π_N⁻¹)`, hence `w(π_N⁻¹ - (f^p - f)) = w(π_N⁻¹) > 1`!
    have hfp_le : hahnZInvPVal K₀ p (f ^ p - f) ≤ 1 := by
      refine ((hahnZInvPVal K₀ p).map_sub _ _).trans (max_le ?_ hf_le)
      rw [Valuation.map_pow]; exact pow_le_one₀ zero_le hf_le
    have hval := (hahnZInvPVal K₀ p).map_add_of_distinct_val (x := π_N⁻¹) (y := -(f ^ p - f))
      (by rw [Valuation.map_neg]; exact (hfp_le.trans_lt hπ_inv_val).ne')
    rw [← sub_eq_add_neg, Valuation.map_neg, max_eq_left (hfp_le.trans_lt hπ_inv_val).le] at hval
    rw [hval]; exact hπ_inv_val
  · -- Case 2: `w(f) > 1`, so `f ≠ 0` and `f.order = m • zInvPRoot p N` with `m ≤ -1`!
    have hf_gt : 1 < hahnZInvPVal K₀ p f := lt_of_not_ge hf_le
    obtain ⟨hf_ne, hf_ord_neg⟩ := (hahnZInvPVal_gt_one_iff f).mp hf_gt
    obtain ⟨y, hy_eq⟩ := hstage_sub hf_mem
    have hy_ne : y ≠ 0 := fun h0 => hf_ne (by rw [← hy_eq, h0, map_zero])
    have hf_ord : f.order = scaleN y.order := by
      rw [← hy_eq]
      apply le_antisymm
      · refine HahnSeries.order_le_of_coeff_ne_zero ?_
        change (HahnSeries.embDomain scaleNEmb y).coeff (scaleNEmb y.order) ≠ 0
        rw [HahnSeries.embDomain_coeff, ← HahnSeries.leadingCoeff_eq]
        exact HahnSeries.leadingCoeff_ne_zero.mpr hy_ne
      · by_contra hlt
        have hlt' : (embN y).order < scaleN y.order := lt_of_not_ge hlt
        have hcoeff : (embN y).coeff (embN y).order ≠ 0 := by
          rw [← HahnSeries.leadingCoeff_eq]; exact HahnSeries.leadingCoeff_ne_zero.mpr (hy_eq ▸ hf_ne)
        change (HahnSeries.embDomain scaleNEmb y).coeff (embN y).order ≠ 0 at hcoeff
        by_cases hmem : (embN y).order ∈ Set.range scaleNEmb
        · rcases hmem with ⟨m, hm⟩
          rw [← hm, HahnSeries.embDomain_coeff] at hcoeff
          have hmlt : m < y.order := by
            by_contra hge
            exact not_le_of_gt hlt' (hm ▸ (hscaleN_mono y.order m).mpr (le_of_not_gt hge))
          exact hcoeff (HahnSeries.coeff_eq_zero_of_lt_order hmlt)
        · exact hcoeff (HahnSeries.embDomain_of_notMem_range hmem)
    have hy_neg : y.order ≤ -1 := by
      have hlt0 : y.order < 0 := by
        by_contra hge
        have h0le : (0 : ZInvPSubring p) ≤ scaleN y.order := by
          rw [← map_zero scaleN]; exact (hscaleN_mono 0 y.order).mpr (le_of_not_gt hge)
        exact not_le_of_gt hf_ord_neg (hf_ord ▸ h0le)
      omega
    -- Hence `(f^p).order = p • f.order ≤ -p • zInvPRoot p N < -zInvPRoot p N = (π_N⁻¹).order` and `< f.order`!
    have hfp_gt_f : hahnZInvPVal K₀ p f < hahnZInvPVal K₀ p (f ^ p) := by
      rw [Valuation.map_pow]
      have hp_eq : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.out.pos).symm
      have hp1_ne : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.out.one_lt
      calc hahnZInvPVal K₀ p f = 1 * hahnZInvPVal K₀ p f := (one_mul _).symm
        _ < hahnZInvPVal K₀ p f ^ (p - 1) * hahnZInvPVal K₀ p f :=
            mul_lt_mul_of_pos_right (one_lt_pow₀ hf_gt hp1_ne) (zero_lt_one.trans hf_gt)
        _ = hahnZInvPVal K₀ p f ^ p := by rw [← pow_succ, ← hp_eq]
    have hfp_gt_π : hahnZInvPVal K₀ p π_N⁻¹ < hahnZInvPVal K₀ p (f ^ p) := by
      have hinv : π_N⁻¹ = HahnSeries.single (-zInvPRoot p N) (1 : K₀) := single_inv_eq _
      rw [hinv, hahnZInvPVal_lt_iff_order_gt (HahnSeries.single_ne_zero one_ne_zero) (pow_ne_zero p hf_ne),
        HahnSeries.order_single one_ne_zero, HahnSeries.order_pow, hf_ord]
      change ((p : ℚ) * ((y.order : ℚ) * ((1 : ℚ) / (p : ℚ) ^ N))) < -((1 : ℚ) / (p : ℚ) ^ N)
      have hppos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
      have hpos : (0 : ℚ) < (1 : ℚ) / (p : ℚ) ^ N := by positivity
      have hpm : (p : ℚ) * (y.order : ℚ) ≤ -(p : ℚ) := by
        have hyle : (y.order : ℚ) ≤ -1 := by exact_mod_cast hy_neg
        have hppos : (0 : ℚ) ≤ (p : ℚ) := by positivity
        nlinarith
      have h1lt : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.one_lt
      nlinarith
    have hsub_val : hahnZInvPVal K₀ p (π_N⁻¹ - (f ^ p - f)) = hahnZInvPVal K₀ p (f ^ p) := by
      have hrew : π_N⁻¹ - (f ^ p - f) = -(f ^ p) + (π_N⁻¹ + f) := by ring
      have hsmall : hahnZInvPVal K₀ p (π_N⁻¹ + f) < hahnZInvPVal K₀ p (-(f ^ p)) := by
        rw [Valuation.map_neg]
        exact ((hahnZInvPVal K₀ p).map_add _ _).trans_lt (max_lt hfp_gt_π hfp_gt_f)
      rw [hrew, (hahnZInvPVal K₀ p).map_add_of_distinct_val hsmall.ne',
        max_eq_left hsmall.le, Valuation.map_neg]
    rw [hsub_val]
    exact hf_gt.trans hfp_gt_f

/-- **No Artin–Schreier Root of `ε⁻¹` in ANY Valuation-Dense Overfield of `kuhlmannBase`
(e.g., its Henselization `K^h` or Completion `K̂`):** -/
theorem kuhlmannBase_as_no_root_in_dense_overfield
    (K₀ : Type*) [Field K₀] (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {L : Type*} [Field L] {ΓL : Type*} [LinearOrderedCommGroupWithZero ΓL]
    (wL : Valuation L ΓL) [CharP L p]
    (ι : kuhlmannBase K₀ p →+* L)
    (hι_gt : ∀ x : kuhlmannBase K₀ p, 1 < hahnZInvPVal K₀ p x.1 → 1 < wL (ι x))
    (hdense : ∀ r : L, ∃ e : kuhlmannBase K₀ p, wL (r - ι e) < 1) :
    ∀ r : L, r ^ p - r ≠ (ι ⟨epsHahn K₀ p, epsHahn_mem_kuhlmannBase K₀ p⟩)⁻¹ := by
  intro r hr
  obtain ⟨e, he⟩ := hdense r
  let epsK : kuhlmannBase K₀ p := ⟨epsHahn K₀ p, epsHahn_mem_kuhlmannBase K₀ p⟩
  have hgt : 1 < wL (ι (epsK⁻¹ - (e ^ p - e))) :=
    hι_gt (epsK⁻¹ - (e ^ p - e)) (kuhlmannBase_as_val_gt_one K₀ p e)
  have heq : ι (epsK⁻¹ - (e ^ p - e)) = (r - ι e) ^ p - (r - ι e) := by
    rw [map_sub, map_inv₀, map_sub, map_pow, ← hr, sub_pow_char]; ring
  rw [heq] at hgt
  have hlt : wL ((r - ι e) ^ p - (r - ι e)) < 1 := by
    refine (wL.map_sub _ _).trans_lt (max_lt ?_ he)
    rw [Valuation.map_pow]; exact pow_lt_one₀ zero_le he hp.out.ne_zero
  exact not_lt_of_gt hgt hlt

/-- The lacunary gap element `η = ofPowerSeries (liouvilleGapSeries K₀) ∈ HahnSeries (ZInvPSubring p) K₀`. -/
noncomputable def etaHahn (K₀ : Type*) [Field K₀] (p : ℕ) [Fact p.Prime] :
    HahnSeries (ZInvPSubring p) K₀ :=
  HahnSeries.ofPowerSeries (ZInvPSubring p) K₀ (liouvilleGapSeries K₀)

/-- The Popescu transcendental perturbation `u := zKuhlmann - etaHahn ∈ HahnSeries (ZInvPSubring p) K₀`. -/
noncomputable def uPopescu (K₀ : Type*) [Field K₀] (p : ℕ) [Fact p.Prime] :
    HahnSeries (ZInvPSubring p) K₀ :=
  zKuhlmann K₀ p - etaHahn K₀ p

/-- The pure-transcendental immediate overfield `K(u) ⊂ HahnSeries (ZInvPSubring p) K₀`. -/
noncomputable def popescuTransField (K₀ : Type*) [Field K₀] (p : ℕ) [Fact p.Prime] :
    IntermediateField (kuhlmannBase K₀ p) (HahnSeries (ZInvPSubring p) K₀) :=
  IntermediateField.adjoin (kuhlmannBase K₀ p) {uPopescu K₀ p}

private lemma etaHahn_not_algebraic_over_keps
    (K₀ : Type*) [Field K₀] (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] :
    ¬ IsAlgebraic
        (IntermediateField.adjoin K₀ ({epsHahn K₀ p} : Set (HahnSeries (ZInvPSubring p) K₀)))
        (etaHahn K₀ p) := by
  rintro ⟨Q, hQne, hQ0⟩
  let H := HahnSeries (ZInvPSubring p) K₀
  let K_eps : IntermediateField K₀ H := IntermediateField.adjoin K₀ {epsHahn K₀ p}
  let evEps : Polynomial K₀ →+* H := Polynomial.eval₂RingHom HahnSeries.C (epsHahn K₀ p)
  have hevEps_eq : ∀ f : Polynomial K₀,
      evEps f = HahnSeries.ofPowerSeries (ZInvPSubring p) K₀ (Polynomial.coeToPowerSeries.ringHom f) := by
    intro f
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
      have hC : evEps (Polynomial.C c) = HahnSeries.C c := Polynomial.eval₂_C _ _
      have hX : evEps Polynomial.X = epsHahn K₀ p := Polynomial.eval₂_X _ _
      rw [hC, hX, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_C, Polynomial.coe_X, map_mul, map_pow, HahnSeries.ofPowerSeries_C,
        HahnSeries.ofPowerSeries_X, epsHahn]
  have hevEps_inj : Function.Injective evEps := fun f₁ f₂ h => by
    rw [hevEps_eq, hevEps_eq] at h
    exact Polynomial.coe_injective K₀ (HahnSeries.ofPowerSeries_injective h)
  let RatField : IntermediateField K₀ H :=
    { carrier := {x | ∃ f g : Polynomial K₀, g ≠ 0 ∧ x = evEps f / evEps g}
      mul_mem' := by
        rintro _ _ ⟨f₁, g₁, hg₁, rfl⟩ ⟨f₂, g₂, hg₂, rfl⟩
        refine ⟨f₁ * f₂, g₁ * g₂, mul_ne_zero hg₁ hg₂, ?_⟩
        rw [map_mul, map_mul]; ring
      add_mem' := by
        rintro _ _ ⟨f₁, g₁, hg₁, rfl⟩ ⟨f₂, g₂, hg₂, rfl⟩
        have h1 : evEps g₁ ≠ 0 := fun h => hg₁ (hevEps_inj (h.trans (map_zero evEps).symm))
        have h2 : evEps g₂ ≠ 0 := fun h => hg₂ (hevEps_inj (h.trans (map_zero evEps).symm))
        refine ⟨f₁ * g₂ + f₂ * g₁, g₁ * g₂, mul_ne_zero hg₁ hg₂, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul]; field_simp [h1, h2]
      algebraMap_mem' := fun c => ⟨Polynomial.C c, 1, one_ne_zero, by
        have hC : evEps (Polynomial.C c) = HahnSeries.C c := Polynomial.eval₂_C _ _
        rw [hC, map_one, div_one, algebraMap_hahnZInvP_eq_single_zero p c, HahnSeries.C_apply]⟩
      inv_mem' := by
        rintro _ ⟨f₁, g₁, hg₁, rfl⟩
        by_cases hf₁ : f₁ = 0
        · subst hf₁; exact ⟨0, 1, one_ne_zero, by simp⟩
        · exact ⟨g₁, f₁, hf₁, by rw [inv_div]⟩ }
  have hKeps_le : K_eps ≤ RatField := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ rfl
    exact ⟨Polynomial.X, 1, one_ne_zero, by simp [evEps]⟩
  have hKeps_rat : ∀ x : K_eps, ∃ f g : Polynomial K₀, g ≠ 0 ∧ x.1 = evEps f / evEps g :=
    fun x => hKeps_le x.2
  classical
  let numQ (i : ℕ) : Polynomial K₀ := Classical.choose (hKeps_rat (Q.coeff i))
  let denQ (i : ℕ) : Polynomial K₀ := Classical.choose (Classical.choose_spec (hKeps_rat (Q.coeff i)))
  have hdenQ_ne (i : ℕ) : denQ i ≠ 0 := (Classical.choose_spec (Classical.choose_spec (hKeps_rat (Q.coeff i)))).1
  have hQ_rep (i : ℕ) : (Q.coeff i).1 = evEps (numQ i) / evEps (denQ i) :=
    (Classical.choose_spec (Classical.choose_spec (hKeps_rat (Q.coeff i)))).2
  let D : Polynomial K₀ := ∏ j ∈ Finset.range (Q.natDegree + 1), denQ j
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hdenQ_ne j
  let P₀ : Polynomial (Polynomial K₀) :=
    ∑ i ∈ Finset.range (Q.natDegree + 1),
      Polynomial.monomial i (numQ i * ∏ j ∈ (Finset.range (Q.natDegree + 1)).erase i, denQ j)
  have hP₀_coeff : ∀ i ≤ Q.natDegree,
      evEps (P₀.coeff i) = evEps D * (Q.coeff i).1 := by
    intro i hi
    have hi_mem : i ∈ Finset.range (Q.natDegree + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
    have hcoeff : P₀.coeff i = numQ i * ∏ j ∈ (Finset.range (Q.natDegree + 1)).erase i, denQ j := by
      dsimp only [P₀]
      rw [← Polynomial.lcoeff_apply, map_sum]
      change ∑ k ∈ Finset.range (Q.natDegree + 1),
        (Polynomial.monomial k (numQ k * ∏ j ∈ (Finset.range (Q.natDegree + 1)).erase k, denQ j)).coeff i = _
      rw [Finset.sum_eq_single i]
      · simp [Polynomial.coeff_monomial]
      · intro k _ hki
        rw [Polynomial.coeff_monomial]
        exact Finsupp.single_eq_of_ne hki.symm
      · intro hni; exact absurd hi_mem hni
    rw [hcoeff, hQ_rep]
    have hD_split : D = denQ i * ∏ j ∈ (Finset.range (Q.natDegree + 1)).erase i, denQ j :=
      (Finset.mul_prod_erase _ denQ hi_mem).symm
    have hdi_ne : evEps (denQ i) ≠ 0 := fun h => hdenQ_ne i (hevEps_inj (h.trans (map_zero evEps).symm))
    rw [hD_split, map_mul, map_mul]
    field_simp [hdi_ne]
  have hP₀_ne : P₀ ≠ 0 := by
    intro h0
    have hlead := hP₀_coeff Q.natDegree le_rfl
    rw [h0, Polynomial.coeff_zero, map_zero] at hlead
    have hD_ev : evEps D ≠ 0 := fun h => hD_ne (hevEps_inj (h.trans (map_zero evEps).symm))
    have hQ_lead : (Q.coeff Q.natDegree).1 ≠ 0 := fun h =>
      Polynomial.leadingCoeff_ne_zero.mpr hQne (Subtype.ext h)
    exact mul_ne_zero hD_ev hQ_lead hlead.symm
  have hP₀_eval : Polynomial.eval₂ evEps (etaHahn K₀ p) P₀ = 0 := by
    rw [Polynomial.eval₂_eq_sum_range' (n := Q.natDegree + 1)]
    · have hsum : ∑ i ∈ Finset.range (Q.natDegree + 1), evEps (P₀.coeff i) * etaHahn K₀ p ^ i =
          evEps D * ∑ i ∈ Finset.range (Q.natDegree + 1), (Q.coeff i).1 * etaHahn K₀ p ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hP₀_coeff i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), mul_assoc]
      rw [hsum]
      have hQ_sum : ∑ i ∈ Finset.range (Q.natDegree + 1), (Q.coeff i).1 * etaHahn K₀ p ^ i = 0 := by
        have := hQ0
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] at this
        exact this
      rw [hQ_sum, mul_zero]
    · by_contra hge
      have hdeg_le : P₀.natDegree ≤ Q.natDegree := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
        exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      omega
  have hps0 : Polynomial.eval₂ (Polynomial.coeToPowerSeries.ringHom (R := K₀))
      (liouvilleGapSeries K₀) P₀ = 0 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ZInvPSubring p) (R := K₀)
    rw [map_zero, Polynomial.hom_eval₂]
    have hcomp : (HahnSeries.ofPowerSeries (ZInvPSubring p) K₀).comp
        (Polynomial.coeToPowerSeries.ringHom (R := K₀)) = evEps :=
      RingHom.ext fun f => (hevEps_eq f).symm
    rw [hcomp]
    exact hP₀_eval
  exact liouvilleGapSeries_transcendental p P₀ hP₀_ne hps0

/-- **Pure Transcendence of `K(u) / K` (`uPopescu` is Transcendental Over `kuhlmannBase`):**
Since `kuhlmannBase(zKuhlmann)` is algebraic over `K₀(ε)` whereas `etaHahn` is transcendental over
`K₀(ε)` (by `liouvilleGapSeries_transcendental`), `u = z - η` is strictly transcendental over `K`! -/
theorem uPopescu_transcendental_over_kuhlmannBase
    (K₀ : Type*) [Field K₀] (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    (P : Polynomial (kuhlmannBase K₀ p)) (hP : P ≠ 0) :
    Polynomial.aeval (uPopescu K₀ p) P ≠ 0 := by
  intro hPu0
  let H := HahnSeries (ZInvPSubring p) K₀
  let K_eps : IntermediateField K₀ H := IntermediateField.adjoin K₀ {epsHahn K₀ p}
  have hgen_int : ∀ x ∈ (Set.range (epsRootHahn K₀ p) ∪ {zKuhlmann K₀ p} : Set H),
      IsIntegral K_eps x := by
    rintro x (⟨n, rfl⟩ | rfl)
    · refine ⟨Polynomial.X ^ (p ^ n) - Polynomial.C ⟨epsHahn K₀ p, IntermediateField.subset_adjoin K₀ _ rfl⟩,
        ?_, ?_⟩
      · have hlt : (Polynomial.C (⟨epsHahn K₀ p, IntermediateField.subset_adjoin K₀ _ rfl⟩ : K_eps) :
            Polynomial K_eps).degree < (Polynomial.X ^ (p ^ n) : Polynomial K_eps).degree := by
          rw [Polynomial.degree_X_pow]
          exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast pow_pos hp.out.pos n)
        exact (Polynomial.monic_X_pow (p ^ n)).sub_of_left hlt
      · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
        change epsRootHahn K₀ p n ^ (p ^ n) - epsHahn K₀ p = 0
        have h1 := epsRootHahn_pow_p_pow K₀ p n 0
        rw [zero_add, epsRootHahn_zero] at h1
        rw [h1, sub_self]
    · let epsInv : K_eps := (⟨epsHahn K₀ p, IntermediateField.subset_adjoin K₀ _ rfl⟩ : K_eps)⁻¹
      refine ⟨Polynomial.X ^ p - Polynomial.X - Polynomial.C epsInv, ?_, ?_⟩
      · have h1 : (Polynomial.X ^ p - Polynomial.X : Polynomial K_eps).Monic := by
          have hlt : (Polynomial.X : Polynomial K_eps).degree < (Polynomial.X ^ p : Polynomial K_eps).degree := by
            rw [Polynomial.degree_X, Polynomial.degree_X_pow]; exact_mod_cast hp.out.one_lt
          exact (Polynomial.monic_X_pow p).sub_of_left hlt
        have hdeg1 : (Polynomial.X ^ p - Polynomial.X : Polynomial K_eps).degree = (p : WithBot ℕ) := by
          have hlt : (Polynomial.X : Polynomial K_eps).degree < (Polynomial.X ^ p : Polynomial K_eps).degree := by
            rw [Polynomial.degree_X, Polynomial.degree_X_pow]; exact_mod_cast hp.out.one_lt
          rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
        have hlt2 : (Polynomial.C epsInv : Polynomial K_eps).degree <
            (Polynomial.X ^ p - Polynomial.X : Polynomial K_eps).degree := by
          rw [hdeg1]; exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast hp.out.pos)
        exact h1.sub_of_left hlt2
      · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
        change zKuhlmann K₀ p ^ p - zKuhlmann K₀ p - (epsHahn K₀ p)⁻¹ = 0
        rw [zKuhlmann_as_eq K₀ p, sub_self]
  let M : IntermediateField K_eps H :=
    IntermediateField.adjoin K_eps (Set.range (epsRootHahn K₀ p) ∪ {zKuhlmann K₀ p})
  have hM_alg : Algebra.IsAlgebraic K_eps M := IntermediateField.isAlgebraic_adjoin hgen_int
  have hK_le_M : (kuhlmannBase K₀ p : Set H) ⊆ (M : Set H) := by
    have hle : kuhlmannBase K₀ p ≤ M.restrictScalars K₀ := by
      rw [kuhlmannBase, IntermediateField.adjoin_le_iff]
      rintro _ ⟨n, rfl⟩
      exact IntermediateField.subset_adjoin K_eps _ (Or.inl ⟨n, rfl⟩)
    exact fun x hx => hle hx
  let incKM : kuhlmannBase K₀ p →+* M :=
    { toFun := fun x => ⟨x.1, hK_le_M x.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  have hincKM_inj : Function.Injective incKM := fun a b h =>
    Subtype.ext (congrArg (Subtype.val : M → H) h)
  have hu_alg_M : IsAlgebraic M (uPopescu K₀ p) := by
    refine ⟨P.map incKM, ?_, ?_⟩
    · intro h0
      have hk := congrArg (fun q : Polynomial M => q.coeff P.natDegree) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hk
      exact Polynomial.leadingCoeff_ne_zero.mpr hP (hincKM_inj (hk.trans (map_zero incKM).symm))
    · have h1 : Polynomial.aeval (uPopescu K₀ p) (P.map incKM) =
          Polynomial.eval₂ (M.val.toRingHom.comp incKM) (uPopescu K₀ p) P := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]; rfl
      rw [h1]
      have hcomp : M.val.toRingHom.comp incKM = (kuhlmannBase K₀ p).val.toRingHom := by
        ext x; rfl
      rw [hcomp]
      exact hPu0
  have hz_alg_M : IsAlgebraic M (zKuhlmann K₀ p) := by
    have hzM : zKuhlmann K₀ p ∈ M := IntermediateField.subset_adjoin K_eps _ (Or.inr rfl)
    exact isAlgebraic_algebraMap (R := M) (⟨zKuhlmann K₀ p, hzM⟩ : M)
  have heta_alg_M : IsAlgebraic M (etaHahn K₀ p) := by
    have heq : etaHahn K₀ p = zKuhlmann K₀ p - uPopescu K₀ p := by simp [uPopescu]
    rw [heq]
    exact hz_alg_M.sub hu_alg_M
  have heta_alg_Keps : IsAlgebraic K_eps (etaHahn K₀ p) := by
    let L_eta : IntermediateField M H := IntermediateField.adjoin M ({etaHahn K₀ p} : Set H)
    have hM_alg_eta : Algebra.IsAlgebraic M L_eta :=
      IntermediateField.isAlgebraic_adjoin (by rintro _ rfl; exact heta_alg_M.isIntegral)
    have htrans : Algebra.IsAlgebraic K_eps L_eta := Algebra.IsAlgebraic.trans K_eps M L_eta
    have hmem : etaHahn K₀ p ∈ L_eta := IntermediateField.subset_adjoin M _ rfl
    obtain ⟨Q, hQne, hQ0⟩ := htrans.isAlgebraic ⟨etaHahn K₀ p, hmem⟩
    refine ⟨Q, hQne, ?_⟩
    have hval := congrArg L_eta.val.toRingHom hQ0
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero] at hval
    have hcomp : L_eta.val.toRingHom.comp (algebraMap K_eps L_eta) = algebraMap K_eps H := by
      ext x; rfl
    rw [hcomp] at hval
    exact hval
  exact etaHahn_not_algebraic_over_keps K₀ p heta_alg_Keps

/-- **Immediacy of `K(u) / K` (`popescuTransField` over `kuhlmannBase`):**
Because `kuhlmannBase` already attains EVERY value in `ZInvPSubring p` and EVERY residue in `K₀`,
EVERY nonzero element `x ∈ popescuTransField K₀ p` (in fact, every nonzero element of
`HahnSeries (ZInvPSubring p) K₀`!) admits an approximation `e ∈ kuhlmannBase K₀ p` with
`w(x - e) < w(x)` (identical value group `ℤ[1/p]` and identical residue field `K₀`)! -/
theorem popescu_trans_immediate
    (K₀ : Type*) [Field K₀] (p : ℕ) [hp : Fact p.Prime]
    (x : popescuTransField K₀ p) (hx : x ≠ 0) :
    ∃ e : kuhlmannBase K₀ p, e ≠ 0 ∧
      hahnZInvPVal K₀ p (x.1 - e.1) < hahnZInvPVal K₀ p x.1 := by
  have hx1 : x.1 ≠ 0 := fun h => hx (Subtype.ext h)
  obtain ⟨m, n, hord⟩ := x.1.order.2
  let c : K₀ := x.1.leadingCoeff
  have hc_ne : c ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr hx1
  let e_val : HahnSeries (ZInvPSubring p) K₀ :=
    algebraMap K₀ (HahnSeries (ZInvPSubring p) K₀) c * (epsRootHahn K₀ p n) ^ m
  have he_mem : e_val ∈ kuhlmannBase K₀ p :=
    mul_mem (IntermediateField.algebraMap_mem (kuhlmannBase K₀ p) c)
      (zpow_mem (IntermediateField.subset_adjoin K₀ (Set.range (epsRootHahn K₀ p)) ⟨n, rfl⟩) m)
  have hsingle_zpow : (epsRootHahn K₀ p n) ^ m = HahnSeries.single (m • zInvPRoot p n) (1 : K₀) := by
    cases m with
    | ofNat k =>
      simp only [Int.ofNat_eq_natCast, zpow_natCast, natCast_zsmul]
      dsimp only [epsRootHahn]
      rw [HahnSeries.single_pow, one_pow]
    | negSucc k =>
      rw [zpow_negSucc, negSucc_zsmul]
      dsimp only [epsRootHahn]
      rw [HahnSeries.single_pow, one_pow, single_inv_eq]
  have hm_eq : m • zInvPRoot p n = x.1.order := by
    apply Subtype.ext
    change (m : ℚ) * ((1 : ℚ) / (p : ℚ) ^ n) = x.1.order.1
    rw [hord]; ring
  have he_single : e_val = HahnSeries.single x.1.order c := by
    dsimp only [e_val]
    rw [algebraMap_hahnZInvP_eq_single_zero p c, hsingle_zpow, hm_eq,
      HahnSeries.single_mul_single, zero_add, mul_one]
  have he_ne : e_val ≠ 0 := by rw [he_single]; exact HahnSeries.single_ne_zero hc_ne
  refine ⟨⟨e_val, he_mem⟩, fun h0 => he_ne (congrArg Subtype.val h0), ?_⟩
  by_cases hsub0 : x.1 - e_val = 0
  · rw [hsub0, Valuation.map_zero]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx1)
  · rw [hahnZInvPVal_lt_iff_order_gt hsub0 hx1]
    by_contra hle
    have hle' : (x.1 - e_val).order ≤ x.1.order := le_of_not_gt hle
    have hcoeff_ne : (x.1 - e_val).coeff (x.1 - e_val).order ≠ 0 := by
      rw [← HahnSeries.leadingCoeff_eq]; exact HahnSeries.leadingCoeff_ne_zero.mpr hsub0
    rcases lt_or_eq_of_le hle' with hlt | heq
    · have hne : (x.1 - e_val).order ≠ x.1.order := hlt.ne
      have he_c : e_val.coeff (x.1 - e_val).order = 0 := by
        have hne' : (x.1 - HahnSeries.single x.1.order c).order ≠ x.1.order := he_single ▸ hne
        rw [he_single, HahnSeries.coeff_single]
        exact ite_eq_right (fun h => absurd h hne')
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_eq_zero_of_lt_order hlt, he_c, sub_self] at hcoeff_ne
      exact hcoeff_ne rfl
    · rw [heq, HahnSeries.coeff_sub, ← HahnSeries.leadingCoeff_eq, he_single,
        HahnSeries.coeff_single_same, sub_self] at hcoeff_ne
      exact hcoeff_ne rfl

/-- **Constructive Refutation of Unconditional Relative Ind-Smoothness for Pure Transcendental
Immediate Valuation Extensions (Refining Popescu `arXiv:2206.00472` Thm. 4 / `2507.06743` Thm. 14):**
Inside `HahnSeries (ZInvPSubring p) K₀` (for ANY char-`p` field `K₀` and ANY prime `p ≥ 2`):
1. `K = kuhlmannBase K₀ p ⊂ K(u) = popescuTransField K₀ p` is **trdeg-1 pure transcendental**
   (`uPopescu_transcendental_over_kuhlmannBase`) and **immediate** (`popescu_trans_immediate`);
2. Setting `c := ε^{1/p} ∈ m_{V_K}`, `y := c * u`, `X₁ := ε⁻¹ * (u^p - u - ε⁻¹)`:
   BOTH `y, X₁` lie in `V' = ValRing w_trans` and satisfy the exact CI equation
   `y^p - c^{p-1} * y - 1 = ε^2 * X₁`;
3. For **ANY** `V_K`-subalgebra `A ≤ V'` containing `{y, X₁}` and **ANY** Henselian valued
   overfield `(L, wL)` in which `K` is valuation-dense (such as its Henselization `K^h` or
   completion `K̂`), there exists **NO** `V_K`-algebra homomorphism `ψ : A →+* ValRing wL`!
   (Contrast `standard_smooth_relDimOne_lifts_to_henselian`: EVERY standard-smooth rel-dim-1
   `V_K`-algebra with a `k_{V_K}`-point DOES lift to `ValRing wL`!) -/
theorem popescu_relative_indSmooth_refutation
    (K₀ : Type*) [Field K₀] (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] :
    let wK := (hahnZInvPVal K₀ p).comap (kuhlmannBase K₀ p).val.toRingHom
    let wT := (hahnZInvPVal K₀ p).comap (popescuTransField K₀ p).val.toRingHom
    let cK : kuhlmannBase K₀ p := ⟨epsRootHahn K₀ p 1, IntermediateField.subset_adjoin K₀ _ ⟨1, rfl⟩⟩
    have hcK_lt : wK cK < 1 := by
      change hahnZInvPVal K₀ p (epsRootHahn K₀ p 1) < 1
      rw [hahnZInvPVal_lt_one_iff]
      right; rw [epsRootHahn, HahnSeries.order_single one_ne_zero]; exact zInvPRoot_pos p 1
    letI : Algebra (ValRing wK) (ValRing wT) :=
      RingHom.toAlgebra
        { toFun := fun v => ⟨algebraMap (kuhlmannBase K₀ p) (popescuTransField K₀ p) v.1, v.2⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
    ∃ y X₁ : ValRing wT,
      y ^ p - algebraMap (ValRing wK) (ValRing wT) (⟨cK, hcK_lt.le⟩ ^ (p - 1)) * y - 1 =
        algebraMap (ValRing wK) (ValRing wT) (⟨cK, hcK_lt.le⟩ ^ (2 * p)) * X₁ ∧
      ∀ (A : Subalgebra (ValRing wK) (ValRing wT)), y ∈ A → X₁ ∈ A →
        ∀ {L : Type*} [Field L] {ΓL : Type*} [LinearOrderedCommGroupWithZero ΓL]
          (wL : Valuation L ΓL) [HenselianLocalRing (ValRing wL)] [CharP L p]
          (ι : kuhlmannBase K₀ p →+* L),
          (∀ x : kuhlmannBase K₀ p, wK x < 1 → wL (ι x) < 1) →
          (∀ x : kuhlmannBase K₀ p, 1 < wK x → 1 < wL (ι x)) →
          (∀ r : L, ∃ e : kuhlmannBase K₀ p, wL (r - ι e) < 1) →
          ∀ ψ : A →+* ValRing wL,
            (∀ v : ValRing wK, (ψ (algebraMap (ValRing wK) A v) : L) = ι v.1) → False := by
  classical
  have : CharP (HahnSeries (ZInvPSubring p) K₀) p := charP_hahnSeries p
  have : CharP (kuhlmannBase K₀ p) p := ⟨fun n => by
    constructor
    · intro h
      have hH : (n : HahnSeries (ZInvPSubring p) K₀) = 0 := by simpa using congrArg Subtype.val h
      exact (CharP.cast_eq_zero_iff (HahnSeries (ZInvPSubring p) K₀) p n).mp hH
    · intro hdvd; apply Subtype.ext
      simpa using (CharP.cast_eq_zero_iff (HahnSeries (ZInvPSubring p) K₀) p n).mpr hdvd⟩
  intro wK wT cK hcK_lt
  let : Algebra (ValRing wK) (ValRing wT) :=
    RingHom.toAlgebra
      { toFun := fun v => ⟨algebraMap (kuhlmannBase K₀ p) (popescuTransField K₀ p) v.1, v.2⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  -- Compute exact valuation of `etaHahn`, `zKuhlmann`, `uPopescu`, `y`, and `X₁`!
  have heta_lt : hahnZInvPVal K₀ p (etaHahn K₀ p) < 1 := by
    rw [hahnZInvPVal_lt_one_iff]
    by_cases h0 : etaHahn K₀ p = 0
    · exact Or.inl h0
    · right
      by_contra hle
      have hord_le : (etaHahn K₀ p).order ≤ 0 := le_of_not_gt hle
      have hcoeff_ne : (etaHahn K₀ p).coeff (etaHahn K₀ p).order ≠ 0 := by
        rw [← HahnSeries.leadingCoeff_eq]; exact HahnSeries.leadingCoeff_ne_zero.mpr h0
      have h0coeff : (etaHahn K₀ p).coeff 0 = 0 := by
        change (HahnSeries.ofPowerSeries (ZInvPSubring p) K₀ (liouvilleGapSeries K₀)).coeff (0 : ℕ) = 0
        rw [HahnSeries.ofPowerSeries_apply_coeff, liouvilleGapSeries, PowerSeries.coeff_mk]
        have hno : ¬ ∃ m, gapExp m = 0 := fun ⟨m, hm⟩ => (gapExp_pos m).ne' hm
        exact ite_eq_right (fun h => absurd h hno)
      have hneg_coeff : ∀ g : ZInvPSubring p, g ≤ 0 → (etaHahn K₀ p).coeff g = 0 := by
        intro g hg
        rcases eq_or_lt_of_le hg with rfl | hlt
        · exact h0coeff
        · change (HahnSeries.embDomain _ _).coeff g = 0
          apply HahnSeries.embDomain_of_notMem_range
          rintro ⟨k, hk⟩
          have hk0 : (0 : ZInvPSubring p) ≤ (k : ZInvPSubring p) := Nat.cast_nonneg k
          exact not_lt_of_ge (hk ▸ hk0) hlt
      exact hcoeff_ne (hneg_coeff _ hord_le)
  have heta_ge1 : ∀ g : ZInvPSubring p, g < 1 → (etaHahn K₀ p).coeff g = 0 := by
    intro g hg
    by_cases hmem : g ∈ Set.range (Nat.cast : ℕ → ZInvPSubring p)
    · rcases hmem with ⟨k, rfl⟩
      have hk0 : k = 0 := by
        have hklt : (k : ℚ) < 1 := hg
        have : k < 1 := by exact_mod_cast hklt
        omega
      subst hk0
      change (HahnSeries.ofPowerSeries (ZInvPSubring p) K₀ (liouvilleGapSeries K₀)).coeff (0 : ℕ) = 0
      rw [HahnSeries.ofPowerSeries_apply_coeff, liouvilleGapSeries, PowerSeries.coeff_mk]
      have hno : ¬ ∃ m, gapExp m = 0 := fun ⟨m, hm⟩ => (gapExp_pos m).ne' hm
      exact ite_eq_right (fun h => absurd h hno)
    · change (HahnSeries.embDomain _ _).coeff g = 0
      exact HahnSeries.embDomain_of_notMem_range hmem
  have heta_div_eps_le : hahnZInvPVal K₀ p ((epsHahn K₀ p)⁻¹ * etaHahn K₀ p) ≤ 1 := by
    rw [hahnZInvPVal_le_one_iff]
    by_cases h0 : (epsHahn K₀ p)⁻¹ * etaHahn K₀ p = 0
    · exact Or.inl h0
    · right
      have heta_ne : etaHahn K₀ p ≠ 0 := fun h => h0 (by rw [h, mul_zero])
      have heps_ne : (epsHahn K₀ p)⁻¹ ≠ 0 := by
        rw [epsHahn, single_inv_eq]; exact HahnSeries.single_ne_zero one_ne_zero
      rw [HahnSeries.order_mul heps_ne heta_ne, epsHahn, single_inv_eq,
        HahnSeries.order_single one_ne_zero]
      have h1le : (1 : ZInvPSubring p) ≤ (etaHahn K₀ p).order := by
        by_contra hlt
        have hcoeff := heta_ge1 (etaHahn K₀ p).order (lt_of_not_ge hlt)
        rw [← HahnSeries.leadingCoeff_eq] at hcoeff
        exact HahnSeries.leadingCoeff_ne_zero.mpr heta_ne hcoeff
      linarith [show (1 : ℚ) ≤ (etaHahn K₀ p).order.1 from h1le]
  have hz_ge : ∀ g : ZInvPSubring p, g < -zInvPRoot p 1 → (zKuhlmann K₀ p).coeff g = 0 := by
    intro g hg
    change (if ∃ n, g = -zInvPRoot p (n + 1) then (1 : K₀) else 0) = 0
    refine ite_eq_right fun ⟨n, hn⟩ => ?_
    have hle : -zInvPRoot p 1 ≤ -zInvPRoot p (n + 1) :=
      neg_le_neg (zInvPRoot_strictAnti p |>.antitone (Nat.succ_le_succ (Nat.zero_le n)))
    exact absurd (hn ▸ hle) (not_le_of_gt hg)
  have hcz_le : hahnZInvPVal K₀ p (cK.1 * zKuhlmann K₀ p) ≤ 1 := by
    rw [hahnZInvPVal_le_one_iff]
    by_cases h0 : cK.1 * zKuhlmann K₀ p = 0
    · exact Or.inl h0
    · right
      have hc_ne : cK.1 ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
      have hz_ne : zKuhlmann K₀ p ≠ 0 := fun h => h0 (by rw [h, mul_zero])
      rw [HahnSeries.order_mul hc_ne hz_ne]
      have hc_ord : cK.1.order = zInvPRoot p 1 := HahnSeries.order_single one_ne_zero
      have hz_ord : -zInvPRoot p 1 ≤ (zKuhlmann K₀ p).order := by
        by_contra hlt
        have hcoeff := hz_ge (zKuhlmann K₀ p).order (lt_of_not_ge hlt)
        rw [← HahnSeries.leadingCoeff_eq] at hcoeff
        exact HahnSeries.leadingCoeff_ne_zero.mpr hz_ne hcoeff
      rw [hc_ord]
      show (0 : ℚ) ≤ (zInvPRoot p 1).1 + (zKuhlmann K₀ p).order.1
      linarith [show -(zInvPRoot p 1).1 ≤ (zKuhlmann K₀ p).order.1 from hz_ord]
  -- Define `uT`, `yT`, `X1T` in `popescuTransField K₀ p` and verify `wT yT ≤ 1`, `wT X1T ≤ 1`!
  let uT : popescuTransField K₀ p := ⟨uPopescu K₀ p, IntermediateField.subset_adjoin _ _ rfl⟩
  let cT : popescuTransField K₀ p := algebraMap (kuhlmannBase K₀ p) (popescuTransField K₀ p) cK
  let epsT : popescuTransField K₀ p := cT ^ p
  have hepsT_val : epsT.1 = epsHahn K₀ p := by
    change cK.1 ^ p = epsHahn K₀ p
    change epsRootHahn K₀ p 1 ^ p = epsHahn K₀ p
    rw [epsRootHahn_pow_p, epsRootHahn_zero]
  let yT : popescuTransField K₀ p := cT * uT
  let X1T : popescuTransField K₀ p := epsT⁻¹ * (uT ^ p - uT - epsT⁻¹)
  have hyT_le : wT yT ≤ 1 := by
    change hahnZInvPVal K₀ p (cK.1 * (zKuhlmann K₀ p - etaHahn K₀ p)) ≤ 1
    rw [mul_sub]
    refine ((hahnZInvPVal K₀ p).map_sub _ _).trans (max_le hcz_le ?_)
    rw [Valuation.map_mul]
    have hc_le : hahnZInvPVal K₀ p cK.1 ≤ 1 := hcK_lt.le
    exact (mul_le_mul_of_nonneg_left heta_lt.le zero_le).trans (by simpa using hc_le)
  have hX1T_le : wT X1T ≤ 1 := by
    change hahnZInvPVal K₀ p (epsT.1⁻¹ * (uPopescu K₀ p ^ p - uPopescu K₀ p - epsT.1⁻¹)) ≤ 1
    rw [hepsT_val]
    have hu_as : uPopescu K₀ p ^ p - uPopescu K₀ p - (epsHahn K₀ p)⁻¹ = etaHahn K₀ p - etaHahn K₀ p ^ p := by
      dsimp only [uPopescu]
      rw [sub_pow_char]
      calc zKuhlmann K₀ p ^ p - etaHahn K₀ p ^ p - (zKuhlmann K₀ p - etaHahn K₀ p) - (epsHahn K₀ p)⁻¹
          = (zKuhlmann K₀ p ^ p - zKuhlmann K₀ p) - (epsHahn K₀ p)⁻¹ + (etaHahn K₀ p - etaHahn K₀ p ^ p) := by ring
        _ = (epsHahn K₀ p)⁻¹ - (epsHahn K₀ p)⁻¹ + (etaHahn K₀ p - etaHahn K₀ p ^ p) := by rw [zKuhlmann_as_eq K₀ p]
        _ = etaHahn K₀ p - etaHahn K₀ p ^ p := by ring
    rw [hu_as, mul_sub]
    refine ((hahnZInvPVal K₀ p).map_sub _ _).trans (max_le heta_div_eps_le ?_)
    have hpow_rw : (epsHahn K₀ p)⁻¹ * etaHahn K₀ p ^ p =
        ((epsHahn K₀ p)⁻¹ * etaHahn K₀ p) * etaHahn K₀ p ^ (p - 1) := by
      rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hp.out.pos]
    rw [hpow_rw, Valuation.map_mul, Valuation.map_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ zero_le heta_lt.le) zero_le).trans (by simpa using heta_div_eps_le)
  let y : ValRing wT := ⟨yT, hyT_le⟩
  let X₁ : ValRing wT := ⟨X1T, hX1T_le⟩
  have hci : y ^ p - algebraMap (ValRing wK) (ValRing wT) (⟨cK, hcK_lt.le⟩ ^ (p - 1)) * y - 1 =
      algebraMap (ValRing wK) (ValRing wT) (⟨cK, hcK_lt.le⟩ ^ (2 * p)) * X₁ := by
    apply Subtype.ext; apply Subtype.ext
    have h1 : ((y ^ p - algebraMap (ValRing wK) (ValRing wT) (⟨cK, hcK_lt.le⟩ ^ (p - 1)) * y - 1 :
          ValRing wT) : popescuTransField K₀ p).1 =
        (cK.1 * uPopescu K₀ p) ^ p - cK.1 ^ (p - 1) * (cK.1 * uPopescu K₀ p) - 1 := by
      push_cast; rfl
    have h2 : ((algebraMap (ValRing wK) (ValRing wT) (⟨cK, hcK_lt.le⟩ ^ (2 * p)) * X₁ :
          ValRing wT) : popescuTransField K₀ p).1 =
        cK.1 ^ (2 * p) * (epsT.1⁻¹ * (uPopescu K₀ p ^ p - uPopescu K₀ p - epsT.1⁻¹)) := by
      push_cast; rfl
    rw [h1, h2, mul_pow]
    have hc_pow1 : cK.1 ^ (p - 1) * cK.1 = cK.1 ^ p := by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
    have hc_pow2 : cK.1 ^ (2 * p) = epsT.1 * epsT.1 := by
      rw [two_mul, pow_add]; rfl
    have heps_ne : epsT.1 ≠ 0 := by rw [hepsT_val]; exact HahnSeries.single_ne_zero one_ne_zero
    have hcp_eq : cK.1 ^ p = epsT.1 := rfl
    rw [← mul_assoc, hc_pow1, hcp_eq, hc_pow2]
    field_simp [heps_ne]
  refine ⟨y, X₁, hci, ?_⟩
  -- Apply `popescu_ci_no_henselian_hom` + `kuhlmannBase_as_no_root_in_dense_overfield`!
  intro A hyA hXA L _ ΓL _ wL _ _ ι hι_lt hι_gt hdense ψ hψ_V
  have hcK_ne : cK ≠ 0 := fun h0 =>
    HahnSeries.single_ne_zero (one_ne_zero (α := K₀)) (congrArg Subtype.val h0)
  have hno_root : ∀ r : L, r ^ p - r ≠ (ι (cK ^ p))⁻¹ := by
    have hcp : cK ^ p = ⟨epsHahn K₀ p, epsHahn_mem_kuhlmannBase K₀ p⟩ := by
      apply Subtype.ext; exact hepsT_val
    rw [hcp]
    exact kuhlmannBase_as_no_root_in_dense_overfield K₀ p wL ι hι_gt hdense
  exact popescu_ci_no_henselian_hom wK wL p ι hι_lt hcK_ne hcK_lt hno_root A hyA hXA hci ψ hψ_V

end PopescuHahnCounterexample

/-! ## Section 5: Target 1B — Exact Popescu Néron-Desingularization Equivalence & Stubborn Coupled CIs -/

section PopescuNeronEquivalence

/-- **Helper: Convert any finite polynomial system `(eqs, neqs)` over `K₀` into a `ValQFFormula`!**
Every finite list of polynomials `MvPolynomial (Fin d) K₀` uses only finitely many coefficients
from `K₀`; placing those coefficients into a parameter tuple `y : Fin m → K₀` realizes the entire
conjunction `(∀ f ∈ eqs, f(x) = 0) ∧ (∀ g ∈ neqs, g(x) ≠ 0)` as a `ValQFFormula m d`! -/
private lemma mvPoly_to_valPoly {K₀ : Type u} [CommRing K₀] {d : ℕ}
    (f : MvPolynomial (Fin d) K₀) :
    ∃ (m : ℕ) (y : Fin m → K₀) (P : MvPolynomial (Fin m ⊕ Fin d) (Polynomial ℤ)),
      ∀ {L : Type u} [CommRing L] [Algebra K₀ L] (t : L) (x : Fin d → L),
        ValQFFormula.evalPoly t (algebraMap K₀ L ∘ y) x P = MvPolynomial.aeval x f := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨1, fun _ => c, MvPolynomial.X (Sum.inl 0), ?_⟩
    intro L _ _ t x
    simp [ValQFFormula.evalPoly]
  | add f₁ f₂ ih₁ ih₂ =>
    obtain ⟨m₁, y₁, P₁, h₁⟩ := ih₁
    obtain ⟨m₂, y₂, P₂, h₂⟩ := ih₂
    let e : Fin m₁ ⊕ Fin m₂ ≃ Fin (m₁ + m₂) := finSumFinEquiv
    let y : Fin (m₁ + m₂) → K₀ := Sum.elim y₁ y₂ ∘ e.symm
    let P₁' := MvPolynomial.rename (Sum.map (fun i => e (Sum.inl i)) id) P₁
    let P₂' := MvPolynomial.rename (Sum.map (fun i => e (Sum.inr i)) id) P₂
    refine ⟨m₁ + m₂, y, P₁' + P₂', ?_⟩
    intro L _ _ t x
    have hy1 : (algebraMap K₀ L ∘ y) ∘ (fun i => e (Sum.inl i)) = algebraMap K₀ L ∘ y₁ := by
      ext i; simp [y]
    have hy2 : (algebraMap K₀ L ∘ y) ∘ (fun i => e (Sum.inr i)) = algebraMap K₀ L ∘ y₂ := by
      ext i; simp [y]
    have he1 : ValQFFormula.evalPoly t (algebraMap K₀ L ∘ y) x P₁' =
        ValQFFormula.evalPoly t (algebraMap K₀ L ∘ y₁) x P₁ := by
      rw [evalPoly_rename_both, hy1]; rfl
    have he2 : ValQFFormula.evalPoly t (algebraMap K₀ L ∘ y) x P₂' =
        ValQFFormula.evalPoly t (algebraMap K₀ L ∘ y₂) x P₂ := by
      rw [evalPoly_rename_both, hy2]; rfl
    have hadd_eval : ValQFFormula.evalPoly t (algebraMap K₀ L ∘ y) x (P₁' + P₂') =
        ValQFFormula.evalPoly t (algebraMap K₀ L ∘ y) x P₁' +
        ValQFFormula.evalPoly t (algebraMap K₀ L ∘ y) x P₂' := by
      unfold ValQFFormula.evalPoly
      exact MvPolynomial.eval₂_add _ _
    rw [hadd_eval, he1, he2, h₁, h₂, map_add]
  | mul_X f i ih =>
    obtain ⟨m, y, P, hP⟩ := ih
    refine ⟨m, y, P * MvPolynomial.X (Sum.inr i), ?_⟩
    intro L _ _ t x
    have hmul_eval : ValQFFormula.evalPoly t (algebraMap K₀ L ∘ y) x (P * MvPolynomial.X (Sum.inr i)) =
        ValQFFormula.evalPoly t (algebraMap K₀ L ∘ y) x P * x i := by
      unfold ValQFFormula.evalPoly
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
      rfl
    rw [hmul_eval, hP, map_mul, MvPolynomial.aeval_X]

private lemma ringSystem_to_valQFFormula
    {K₀ H : Type u} [Field K₀] [Field H] [Algebra K₀ H]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    {ΓH : Type w} [LinearOrderedCommGroupWithZero ΓH]
    (v₀ : Valuation K₀ Γ₀) (vH : Valuation H ΓH)
    (t₀ : K₀) {d : ℕ}
    (eqs neqs : List (MvPolynomial (Fin d) K₀)) :
    ∃ (m : ℕ) (y : Fin m → K₀) (φ : ValQFFormula m d),
      (∀ x : Fin d → H,
        φ.eval vH (algebraMap K₀ H t₀) (algebraMap K₀ H ∘ y) x ↔
          (∀ f ∈ eqs, MvPolynomial.aeval x f = 0) ∧
          (∀ g ∈ neqs, MvPolynomial.aeval x g ≠ 0)) ∧
      (∀ x' : Fin d → K₀,
        φ.eval v₀ t₀ y x' ↔
          (∀ f ∈ eqs, MvPolynomial.aeval x' f = 0) ∧
          (∀ g ∈ neqs, MvPolynomial.aeval x' g ≠ 0)) := by
  classical
  have hconj : ∀ {m₁ m₂ : ℕ} (y₁ : Fin m₁ → K₀) (y₂ : Fin m₂ → K₀)
      (φ₁ : ValQFFormula m₁ d) (φ₂ : ValQFFormula m₂ d),
      ∃ (m : ℕ) (y : Fin m → K₀) (φ : ValQFFormula m d),
        (∀ x : Fin d → H,
          φ.eval vH (algebraMap K₀ H t₀) (algebraMap K₀ H ∘ y) x ↔
            φ₁.eval vH (algebraMap K₀ H t₀) (algebraMap K₀ H ∘ y₁) x ∧
            φ₂.eval vH (algebraMap K₀ H t₀) (algebraMap K₀ H ∘ y₂) x) ∧
        (∀ x' : Fin d → K₀,
          φ.eval v₀ t₀ y x' ↔ φ₁.eval v₀ t₀ y₁ x' ∧ φ₂.eval v₀ t₀ y₂ x') := by
    intro m₁ m₂ y₁ y₂ φ₁ φ₂
    let e : Fin m₁ ⊕ Fin m₂ ≃ Fin (m₁ + m₂) := finSumFinEquiv
    let y : Fin (m₁ + m₂) → K₀ := Sum.elim y₁ y₂ ∘ e.symm
    let ψ₁ := reindexBoth (fun i => e (Sum.inl i)) id φ₁
    let ψ₂ := reindexBoth (fun i => e (Sum.inr i)) id φ₂
    refine ⟨m₁ + m₂, y, .imp (.imp ψ₁ (.imp ψ₂ .bot)) .bot, ?_, ?_⟩
    · intro x
      have hy1 : (algebraMap K₀ H ∘ y) ∘ (fun i => e (Sum.inl i)) = algebraMap K₀ H ∘ y₁ := by
        ext i; simp [y]
      have hy2 : (algebraMap K₀ H ∘ y) ∘ (fun i => e (Sum.inr i)) = algebraMap K₀ H ∘ y₂ := by
        ext i; simp [y]
      simp only [ValQFFormula.eval, ψ₁, ψ₂, eval_reindexBoth, hy1, hy2, Function.comp_id]
      tauto
    · intro x'
      have hy1 : y ∘ (fun i => e (Sum.inl i)) = y₁ := by ext i; simp [y]
      have hy2 : y ∘ (fun i => e (Sum.inr i)) = y₂ := by ext i; simp [y]
      simp only [ValQFFormula.eval, ψ₁, ψ₂, eval_reindexBoth, hy1, hy2, Function.comp_id]
      tauto
  have heqs_enc : ∀ l : List (MvPolynomial (Fin d) K₀),
      ∃ (m : ℕ) (y : Fin m → K₀) (φ : ValQFFormula m d),
        (∀ x : Fin d → H, φ.eval vH (algebraMap K₀ H t₀) (algebraMap K₀ H ∘ y) x ↔
          ∀ f ∈ l, MvPolynomial.aeval x f = 0) ∧
        (∀ x' : Fin d → K₀, φ.eval v₀ t₀ y x' ↔ ∀ f ∈ l, MvPolynomial.aeval x' f = 0) := by
    intro l
    induction l with
    | nil =>
      refine ⟨0, Fin.elim0, .imp .bot .bot, ?_, ?_⟩
      · intro x; simp [ValQFFormula.eval]
      · intro x'; simp [ValQFFormula.eval]
    | cons f l ih =>
      obtain ⟨m₁, y₁, P₁, hP₁⟩ := mvPoly_to_valPoly f
      obtain ⟨m₂, y₂, φ₂, hφ₂H, hφ₂K⟩ := ih
      obtain ⟨m, y, φ, hφH, hφK⟩ := hconj y₁ y₂ (.eq P₁) φ₂
      refine ⟨m, y, φ, ?_, ?_⟩
      · intro x
        rw [hφH, ValQFFormula.eval, hP₁ (algebraMap K₀ H t₀) x, hφ₂H]
        simp
      · intro x'
        rw [hφK, ValQFFormula.eval, hφ₂K]
        have hK1 := hP₁ (L := K₀) t₀ x'
        have hid : algebraMap K₀ K₀ ∘ y₁ = y₁ := rfl
        rw [hid] at hK1
        rw [hK1]; simp
  have hneqs_enc : ∀ l : List (MvPolynomial (Fin d) K₀),
      ∃ (m : ℕ) (y : Fin m → K₀) (φ : ValQFFormula m d),
        (∀ x : Fin d → H, φ.eval vH (algebraMap K₀ H t₀) (algebraMap K₀ H ∘ y) x ↔
          ∀ g ∈ l, MvPolynomial.aeval x g ≠ 0) ∧
        (∀ x' : Fin d → K₀, φ.eval v₀ t₀ y x' ↔ ∀ g ∈ l, MvPolynomial.aeval x' g ≠ 0) := by
    intro l
    induction l with
    | nil =>
      refine ⟨0, Fin.elim0, .imp .bot .bot, ?_, ?_⟩
      · intro x; simp [ValQFFormula.eval]
      · intro x'; simp [ValQFFormula.eval]
    | cons g l ih =>
      obtain ⟨m₁, y₁, P₁, hP₁⟩ := mvPoly_to_valPoly g
      obtain ⟨m₂, y₂, φ₂, hφ₂H, hφ₂K⟩ := ih
      obtain ⟨m, y, φ, hφH, hφK⟩ := hconj y₁ y₂ (.imp (.eq P₁) .bot) φ₂
      refine ⟨m, y, φ, ?_, ?_⟩
      · intro x
        rw [hφH, ValQFFormula.eval, ValQFFormula.eval, ValQFFormula.eval, hP₁ (algebraMap K₀ H t₀) x, hφ₂H]
        simp
      · intro x'
        rw [hφK, ValQFFormula.eval, ValQFFormula.eval, ValQFFormula.eval, hφ₂K]
        have hK1 := hP₁ (L := K₀) t₀ x'
        have hid : algebraMap K₀ K₀ ∘ y₁ = y₁ := rfl
        rw [hid] at hK1
        rw [hK1]; simp
  obtain ⟨m₁, y₁, φ₁, hφ₁H, hφ₁K⟩ := heqs_enc eqs
  obtain ⟨m₂, y₂, φ₂, hφ₂H, hφ₂K⟩ := hneqs_enc neqs
  obtain ⟨m, y, φ, hφH, hφK⟩ := hconj y₁ y₂ φ₁ φ₂
  refine ⟨m, y, φ, fun x => ?_, fun x' => ?_⟩
  · rw [hφH, hφ₁H, hφ₂H]
  · rw [hφK, hφ₁K, hφ₂K]

/-- **Headline Target 1B Theorem — Exact 3-Way Popescu Néron-Desingularization Equivalence (ALL `d ≥ 1`, ZERO Custom Axioms!):**
For any Henselian equichar-`p` extension `(K₀, v₀) ↪ (H, vH)` with uniformizer `t₀`, coarsening
`w` trivial on `K₀`, and Pop largeness (`IsLargeField K₀` and `IsLargeField (LaurentSeries L)`),
the following THREE conditions are **LOGICALLY EQUIVALENT (`↔`)**:
1. **Full `L_{val}(t)`-Existential Closure (`σ(K₀) ≺_∃ H` for ALL `d ≥ 1`):**
   every quantifier-free `L_{val}(t)`-formula realized in `H` over `K₀` is realized in `K₀`;
2. **Full Pure-Ring Existential Closure (`K₀ ≺_∃ H` on `O_{H, w}`):**
   every finite polynomial system `(eqs, neqs)` over `K₀` realized by a tuple `b : Fin n → ValRing w`
   is already realized in `K₀`;
3. **Local `IterLaurent`-Factorizability of Finite `K₀`-Subalgebras of `ValRing w`:**
   for EVERY finitely generated `K₀`-subalgebra `R = K₀[b₀, ..., b_{n-1}] ≤ ValRing w` and EVERY
   nonzero element `g ∈ R`, there exists `s : ℕ` and a `K₀`-algebra homomorphism
   `ψ : R →ₐ[K₀] IterLaurent K₀ s` with `ψ g ≠ 0`! -/
theorem sigma_ec_Lval_iff_ring_ec_iff_local_iterLaurent_factorizable
    {K₀ H : Type u} [Field K₀] [Field H] [Algebra K₀ H]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    {ΓH : Type w} [LinearOrderedCommGroupWithZero ΓH]
    {Γw : Type v} [LinearOrderedCommGroupWithZero Γw]
    (v₀ : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v₀)]
    (vH : Valuation H ΓH) [HenselianLocalRing (ValRing vH)]
    (w : Valuation H Γw)
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ H c) = 1)
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP H p]
    {t₀ : K₀}
    (ht₀_ne : v₀ t₀ ≠ 0) (ht₀_lt : v₀ t₀ < 1)
    (ht₀_max : ∀ a : K₀, v₀ a < 1 → v₀ a ≤ v₀ t₀)
    (htH_ne : vH (algebraMap K₀ H t₀) ≠ 0)
    (htH_lt : vH (algebraMap K₀ H t₀) < 1)
    (htH_max : ∀ a : H, vH a < 1 → vH a ≤ vH (algebraMap K₀ H t₀))
    (hLargeK₀ : IsLargeField K₀)
    (hLargeLaurent : ∀ (L : Type u) [Field L], IsLargeField (LaurentSeries L)) :
    letI : Algebra K₀ (ValRing w) :=
      RingHom.toAlgebra
        { toFun := fun c => ⟨algebraMap K₀ H c, by
            by_cases hc : c = 0
            · rw [hc, map_zero]; exact (ValRing w).zero_mem
            · exact (htriv c hc).le⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun a b => Subtype.ext (map_mul _ a b)
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun a b => Subtype.ext (map_add _ a b) }
    ((∀ (m d : ℕ) (y : Fin m → K₀) (x : Fin d → H) (φ : ValQFFormula m d),
        φ.eval vH (algebraMap K₀ H t₀) (algebraMap K₀ H ∘ y) x →
        ∃ x' : Fin d → K₀, φ.eval v₀ t₀ y x') ↔
     (∀ (n : ℕ) (b : Fin n → ValRing w) (eqs neqs : List (MvPolynomial (Fin n) K₀)),
        (∀ f ∈ eqs, MvPolynomial.aeval (fun j => (b j).1) f = 0) →
        (∀ g ∈ neqs, MvPolynomial.aeval (fun j => (b j).1) g ≠ 0) →
        ∃ b' : Fin n → K₀,
          (∀ f ∈ eqs, MvPolynomial.aeval b' f = 0) ∧
          (∀ g ∈ neqs, MvPolynomial.aeval b' g ≠ 0))) ∧
    ((∀ (n : ℕ) (b : Fin n → ValRing w) (eqs neqs : List (MvPolynomial (Fin n) K₀)),
        (∀ f ∈ eqs, MvPolynomial.aeval (fun j => (b j).1) f = 0) →
        (∀ g ∈ neqs, MvPolynomial.aeval (fun j => (b j).1) g ≠ 0) →
        ∃ b' : Fin n → K₀,
          (∀ f ∈ eqs, MvPolynomial.aeval b' f = 0) ∧
          (∀ g ∈ neqs, MvPolynomial.aeval b' g ≠ 0)) ↔
     (∀ (n : ℕ) (b : Fin n → ValRing w) (g : MvPolynomial (Fin n) K₀),
        MvPolynomial.aeval (fun j => (b j).1) g ≠ 0 →
        ∃ (s : ℕ) (ψ : Algebra.adjoin K₀ (Set.range b) →ₐ[K₀] IterLaurent K₀ s),
          ψ ⟨MvPolynomial.aeval b g, by
            have hmem : ∀ q : MvPolynomial (Fin n) K₀,
                MvPolynomial.aeval b q ∈ Algebra.adjoin K₀ (Set.range b) := by
              intro q
              induction q using MvPolynomial.induction_on with
              | C c => rw [MvPolynomial.aeval_C]; exact Subalgebra.algebraMap_mem _ c
              | add q₁ q₂ ih₁ ih₂ => rw [map_add]; exact Subalgebra.add_mem _ ih₁ ih₂
              | mul_X q j ih =>
                rw [map_mul, MvPolynomial.aeval_X]
                exact Subalgebra.mul_mem _ ih (Algebra.subset_adjoin ⟨j, rfl⟩)
            exact hmem g⟩ ≠ 0)) := by
  let : Algebra K₀ (ValRing w) :=
    RingHom.toAlgebra
      { toFun := fun c => ⟨algebraMap K₀ H c, by
          by_cases hc : c = 0
          · rw [hc, map_zero]; exact (ValRing w).zero_mem
          · exact (htriv c hc).le⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun a b => Subtype.ext (map_mul _ a b)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun a b => Subtype.ext (map_add _ a b) }
  have hval_eval : ∀ (n : ℕ) (b : Fin n → ValRing w) (q : MvPolynomial (Fin n) K₀),
      (MvPolynomial.aeval b q).1 = MvPolynomial.aeval (fun j => (b j).1) q := by
    intro n b q
    let toH : ValRing w →ₐ[K₀] H :=
      { toFun := Subtype.val
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    change toH (MvPolynomial.aeval b q) = _
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def]
    have hcomp : toH.toRingHom.comp (algebraMap K₀ (ValRing w)) = algebraMap K₀ H := toH.comp_algebraMap
    exact (MvPolynomial.hom_eval₂ q (algebraMap K₀ (ValRing w)) toH.toRingHom b).trans
      (congrArg (fun ψ => MvPolynomial.eval₂ ψ (fun j => (b j).1) q) hcomp)
  have hmem_adjoin : ∀ (n : ℕ) (b : Fin n → ValRing w) (q : MvPolynomial (Fin n) K₀),
      MvPolynomial.aeval b q ∈ Algebra.adjoin K₀ (Set.range b) := by
    intro n b q
    induction q using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.aeval_C]; exact Subalgebra.algebraMap_mem _ c
    | add q₁ q₂ ih₁ ih₂ => rw [map_add]; exact Subalgebra.add_mem _ ih₁ ih₂
    | mul_X q j ih =>
      rw [map_mul, MvPolynomial.aeval_X]
      exact Subalgebra.mul_mem _ ih (Algebra.subset_adjoin ⟨j, rfl⟩)
  -- (1) ↔ (2)
  have h12 : (∀ (m d : ℕ) (y : Fin m → K₀) (x : Fin d → H) (φ : ValQFFormula m d),
        φ.eval vH (algebraMap K₀ H t₀) (algebraMap K₀ H ∘ y) x →
        ∃ x' : Fin d → K₀, φ.eval v₀ t₀ y x') ↔
      (∀ (n : ℕ) (b : Fin n → ValRing w) (eqs neqs : List (MvPolynomial (Fin n) K₀)),
        (∀ f ∈ eqs, MvPolynomial.aeval (fun j => (b j).1) f = 0) →
        (∀ g ∈ neqs, MvPolynomial.aeval (fun j => (b j).1) g ≠ 0) →
        ∃ b' : Fin n → K₀,
          (∀ f ∈ eqs, MvPolynomial.aeval b' f = 0) ∧
          (∀ g ∈ neqs, MvPolynomial.aeval b' g ≠ 0)) := by
    constructor
    · intro hLval n b eqs neqs heqs hneqs
      obtain ⟨m, y, φ, hφH, hφK⟩ := ringSystem_to_valQFFormula v₀ vH t₀ eqs neqs
      have hH : φ.eval vH (algebraMap K₀ H t₀) (algebraMap K₀ H ∘ y) (fun j => (b j).1) :=
        (hφH (fun j => (b j).1)).mpr ⟨heqs, hneqs⟩
      obtain ⟨b', hb'⟩ := hLval m n y (fun j => (b j).1) φ hH
      exact ⟨b', (hφK b').mp hb'⟩
    · intro hRing m d y x φ hφ
      obtain ⟨n, b, eqs', neqs', hb_eqs, hb_neqs, hb_back⟩ :=
        elim_to_integral_ringSystem v₀ vH w p ht₀_ne ht₀_lt ht₀_max htH_ne htH_lt htH_max y x φ hφ
      obtain ⟨b', hb'_eqs, hb'_neqs⟩ := hRing n b eqs' neqs' hb_eqs hb_neqs
      exact hb_back b' hb'_eqs hb'_neqs
  -- (2) ↔ (3)
  have h23 : (∀ (n : ℕ) (b : Fin n → ValRing w) (eqs neqs : List (MvPolynomial (Fin n) K₀)),
        (∀ f ∈ eqs, MvPolynomial.aeval (fun j => (b j).1) f = 0) →
        (∀ g ∈ neqs, MvPolynomial.aeval (fun j => (b j).1) g ≠ 0) →
        ∃ b' : Fin n → K₀,
          (∀ f ∈ eqs, MvPolynomial.aeval b' f = 0) ∧
          (∀ g ∈ neqs, MvPolynomial.aeval b' g ≠ 0)) ↔
      (∀ (n : ℕ) (b : Fin n → ValRing w) (g : MvPolynomial (Fin n) K₀),
        MvPolynomial.aeval (fun j => (b j).1) g ≠ 0 →
        ∃ (s : ℕ) (ψ : Algebra.adjoin K₀ (Set.range b) →ₐ[K₀] IterLaurent K₀ s),
          ψ ⟨MvPolynomial.aeval b g, hmem_adjoin n b g⟩ ≠ 0) := by
    constructor
    · intro hRing n b g hg_ne
      -- The ideal `I := ker (aeval b)` in the Noetherian ring `MvPolynomial (Fin n) K₀` is finitely generated!
      let evH : MvPolynomial (Fin n) K₀ →ₐ[K₀] H := MvPolynomial.aeval (fun j => (b j).1)
      let I : Ideal (MvPolynomial (Fin n) K₀) := RingHom.ker evH.toRingHom
      have hfg : I.FG := IsNoetherian.noetherian I
      obtain ⟨S, hS⟩ := hfg
      obtain ⟨b', hb'_eqs, hb'_neqs⟩ := hRing n b S.toList [g]
        (fun f hf => by
          have hfI : f ∈ I := hS ▸ Ideal.subset_span (Finset.mem_toList.mp hf)
          exact hfI)
        (fun q hq => by
          simp only [List.mem_singleton] at hq; subst hq; exact hg_ne)
      have hker_le : I ≤ RingHom.ker (MvPolynomial.aeval b').toRingHom := by
        rw [← hS, Ideal.span_le]
        intro f hf
        exact hb'_eqs f (Finset.mem_toList.mpr hf)
      -- Factor `aeval b' : MvPolynomial (Fin n) K₀ →ₐ[K₀] K₀` through `Algebra.adjoin K₀ (Set.range b)`!
      let R := Algebra.adjoin K₀ (Set.range b)
      have hsurj : ∀ z : R, ∃ q : MvPolynomial (Fin n) K₀, MvPolynomial.aeval b q = z.1 := by
        intro ⟨z, hz⟩
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨j, rfl⟩
          exact ⟨MvPolynomial.X j, MvPolynomial.aeval_X b j⟩
        · intro c
          exact ⟨MvPolynomial.C c, MvPolynomial.aeval_C b c⟩
        · rintro x₁ x₂ _ _ ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩
          exact ⟨q₁ + q₂, by rw [map_add, hq₁, hq₂]⟩
        · rintro x₁ x₂ _ _ ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩
          exact ⟨q₁ * q₂, by rw [map_mul, hq₁, hq₂]⟩
      have hwd : ∀ q₁ q₂ : MvPolynomial (Fin n) K₀,
          MvPolynomial.aeval b q₁ = MvPolynomial.aeval b q₂ →
          MvPolynomial.aeval b' q₁ = MvPolynomial.aeval b' q₂ := by
        intro q₁ q₂ heq
        have hsub : q₁ - q₂ ∈ I := by
          change MvPolynomial.aeval (fun j => (b j).1) (q₁ - q₂) = 0
          rw [map_sub, ← hval_eval, ← hval_eval, heq, sub_self]
        have h0 : MvPolynomial.aeval b' (q₁ - q₂) = 0 := hker_le hsub
        rw [map_sub] at h0
        exact sub_eq_zero.mp h0
      let ψ : R →ₐ[K₀] IterLaurent K₀ 0 :=
        { toFun := fun z => MvPolynomial.aeval b' (Classical.choose (hsurj z))
          map_one' := by
            have h1 := hwd (Classical.choose (hsurj 1)) 1 (by
              rw [Classical.choose_spec (hsurj 1), map_one]; rfl)
            change MvPolynomial.aeval b' (Classical.choose (hsurj 1)) = (1 : K₀)
            rwa [map_one] at h1
          map_zero' := by
            have h0 := hwd (Classical.choose (hsurj 0)) 0 (by
              rw [Classical.choose_spec (hsurj 0), map_zero]; rfl)
            change MvPolynomial.aeval b' (Classical.choose (hsurj 0)) = (0 : K₀)
            rwa [map_zero] at h0
          map_add' := fun z₁ z₂ => by
            have hadd := hwd (Classical.choose (hsurj (z₁ + z₂)))
              (Classical.choose (hsurj z₁) + Classical.choose (hsurj z₂)) (by
                rw [Classical.choose_spec (hsurj (z₁ + z₂)), map_add,
                  Classical.choose_spec (hsurj z₁), Classical.choose_spec (hsurj z₂)]; rfl)
            change MvPolynomial.aeval b' (Classical.choose (hsurj (z₁ + z₂))) =
              MvPolynomial.aeval b' (Classical.choose (hsurj z₁)) +
              MvPolynomial.aeval b' (Classical.choose (hsurj z₂))
            rwa [map_add] at hadd
          map_mul' := fun z₁ z₂ => by
            have hmul := hwd (Classical.choose (hsurj (z₁ * z₂)))
              (Classical.choose (hsurj z₁) * Classical.choose (hsurj z₂)) (by
                rw [Classical.choose_spec (hsurj (z₁ * z₂)), map_mul,
                  Classical.choose_spec (hsurj z₁), Classical.choose_spec (hsurj z₂)]; rfl)
            change MvPolynomial.aeval b' (Classical.choose (hsurj (z₁ * z₂))) =
              MvPolynomial.aeval b' (Classical.choose (hsurj z₁)) *
              MvPolynomial.aeval b' (Classical.choose (hsurj z₂))
            rwa [map_mul] at hmul
          commutes' := fun c => by
            have hc := hwd (Classical.choose (hsurj (algebraMap K₀ R c))) (MvPolynomial.C c) (by
              rw [Classical.choose_spec (hsurj (algebraMap K₀ R c)), MvPolynomial.aeval_C]; rfl)
            change MvPolynomial.aeval b' (Classical.choose (hsurj (algebraMap K₀ R c))) = c
            rwa [MvPolynomial.aeval_C] at hc }
      refine ⟨0, ψ, ?_⟩
      have hψg : ψ ⟨MvPolynomial.aeval b g, hmem_adjoin n b g⟩ = MvPolynomial.aeval b' g :=
        hwd _ g (Classical.choose_spec (hsurj ⟨MvPolynomial.aeval b g, hmem_adjoin n b g⟩))
      rw [hψg]
      exact hb'_neqs g (List.mem_singleton.mpr rfl)
    · intro hFact n b eqs neqs heqs hneqs
      let gProd : MvPolynomial (Fin n) K₀ := neqs.prod
      have hgProd_ne : MvPolynomial.aeval (fun j => (b j).1) gProd ≠ 0 := by
        have hlist : ∀ l : List (MvPolynomial (Fin n) K₀),
            (∀ q ∈ l, MvPolynomial.aeval (fun j => (b j).1) q ≠ 0) →
            MvPolynomial.aeval (fun j => (b j).1) l.prod ≠ 0 := by
          intro l hl
          induction l with
          | nil => simp
          | cons q l ih =>
            rw [List.prod_cons, map_mul]
            exact mul_ne_zero (hl q (List.mem_cons_self ..))
              (ih fun r hr => hl r (List.mem_cons_of_mem q hr))
        exact hlist neqs hneqs
      obtain ⟨s, ψ, hψ_ne⟩ := hFact n b gProd hgProd_ne
      let R := Algebra.adjoin K₀ (Set.range b)
      let bR : Fin n → R := fun j => ⟨b j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
      have hmapR : ∀ q : MvPolynomial (Fin n) K₀,
          (MvPolynomial.aeval bR q : R) = ⟨MvPolynomial.aeval b q, hmem_adjoin n b q⟩ := by
        intro q
        apply Subtype.ext
        let inc : R →ₐ[K₀] ValRing w := R.val
        change inc (MvPolynomial.aeval bR q) = MvPolynomial.aeval b q
        rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def]
        simpa [AlgHom.comp_algebraMap, Function.comp_def, inc, bR] using
          MvPolynomial.hom_eval₂ q (algebraMap K₀ R) inc.toRingHom bR
      have hmapI : ∀ q : MvPolynomial (Fin n) K₀,
          MvPolynomial.aeval (ψ ∘ bR) q = ψ (MvPolynomial.aeval bR q) := by
        intro q
        rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def]
        simpa [AlgHom.comp_algebraMap, Function.comp_def] using
          (MvPolynomial.hom_eval₂ q (algebraMap K₀ R) ψ.toRingHom bR).symm
      have hI_eqs : ∀ f ∈ eqs, MvPolynomial.aeval (ψ ∘ bR) f = 0 := by
        intro f hf
        rw [hmapI, hmapR]
        have h0 : (⟨MvPolynomial.aeval b f, hmem_adjoin n b f⟩ : R) = 0 := by
          apply Subtype.ext; apply Subtype.ext
          rw [hval_eval]; exact heqs f hf
        rw [h0, map_zero]
      have hI_neqs : ∀ q ∈ neqs, MvPolynomial.aeval (ψ ∘ bR) q ≠ 0 := by
        intro q hq h0
        apply hψ_ne
        rw [← hmapR, ← hmapI]
        have hlist0 : ∀ l : List (MvPolynomial (Fin n) K₀), q ∈ l →
            MvPolynomial.aeval (ψ ∘ bR) l.prod = 0 := by
          intro l hl
          induction l with
          | nil => simp at hl
          | cons r l ih =>
            rw [List.prod_cons, map_mul]
            rcases List.mem_cons.mp hl with rfl | hmem
            · rw [h0, zero_mul]
            · rw [ih hmem, mul_zero]
        exact hlist0 neqs hq
      exact iterLaurent_existential_transfer hLargeK₀ hLargeLaurent s n eqs neqs (ψ ∘ bR) hI_eqs hI_neqs
  exact ⟨h12, h23⟩

/-- **Stubborn Coupled Defect CI #1 (Shared-Base Coupled Kuhlmann CI — Jacobian Rank Collapse Over `K₀`):**
Consider the 2-equation coupled Kuhlmann complete intersection over `K₀` in `(c, Y₁, Y₂, X₁, X₂)`:
- `F₁ = Y₁^p - c^{p-1} Y₁ - 1 - c^p d X₁ = 0`
- `F₂ = Y₂^p - c^{p-1} Y₂ - (1 + c X₁) - c^p d X₂ = 0`.
At EVERY `K₀`-residue point `(c = 0, Y₁ = 1, Y₂ = 1, X₁ = x₁, X₂ = x₂)`:
1. Both equations vanish (`(0, 1, 1, x₁, x₂)` is a `K₀`-point),
2. ALL FOUR coordinate-slice derivatives in `(Y₁, Y₂, X₁, X₂)` vanish identically for ALL primes `p ≥ 2`
   (so the `2 × 5` Jacobian has at most ONE nonzero column — the `c`-column — hence rank `≤ 1 < 2`!),
3. For `p ≥ 3` and `x₁ = 0`, even the `c`-derivatives vanish identically (Jacobian rank `= 0`!). -/
theorem coupled_kuhlmann_ci_jacobian_rank_drop
    {K₀ : Type*} [Field K₀] (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    (d x₁ x₂ : K₀) :
    -- Coordinate slices of F₁ at (c=0, Y₁=1, Y₂=1, X₁=x₁, X₂=x₂):
    let f1_Y1 : Polynomial K₀ := Polynomial.X ^ p - Polynomial.C ((0 : K₀) ^ (p - 1)) * Polynomial.X - 1 -
      Polynomial.C ((0 : K₀) ^ p * d * x₁)
    let f1_X1 : Polynomial K₀ := Polynomial.C ((1 : K₀) ^ p - (0 : K₀) ^ (p - 1) * 1 - 1) -
      Polynomial.C ((0 : K₀) ^ p * d) * Polynomial.X
    let f2_Y2 : Polynomial K₀ := Polynomial.X ^ p - Polynomial.C ((0 : K₀) ^ (p - 1)) * Polynomial.X -
      Polynomial.C (1 + (0 : K₀) * x₁) - Polynomial.C ((0 : K₀) ^ p * d * x₂)
    let f2_X1 : Polynomial K₀ := Polynomial.C ((1 : K₀) ^ p - (0 : K₀) ^ (p - 1) * 1 - 1) -
      Polynomial.C (0 : K₀) * Polynomial.X - Polynomial.C ((0 : K₀) ^ p * d * x₂)
    let f2_X2 : Polynomial K₀ := Polynomial.C ((1 : K₀) ^ p - (0 : K₀) ^ (p - 1) * 1 - (1 + 0 * x₁)) -
      Polynomial.C ((0 : K₀) ^ p * d) * Polynomial.X
    let f1_c : Polynomial K₀ := Polynomial.C ((1 : K₀) ^ p) - Polynomial.X ^ (p - 1) * Polynomial.C 1 - 1 -
      Polynomial.X ^ p * Polynomial.C (d * x₁)
    let f2_c : Polynomial K₀ := Polynomial.C ((1 : K₀) ^ p) - Polynomial.X ^ (p - 1) * Polynomial.C 1 -
      (1 + Polynomial.X * Polynomial.C x₁) - Polynomial.X ^ p * Polynomial.C (d * x₂)
    -- (1) `(0, 1, 1, x₁, x₂)` is a `K₀`-point:
    f1_Y1.eval 1 = 0 ∧ f2_Y2.eval 1 = 0 ∧
    -- (2) All `(Y₁, Y₂, X₁, X₂)` partials vanish at `(0, 1, 1, x₁, x₂)` (rank ≤ 1 < 2 for all p ≥ 2):
    f1_Y1.derivative.eval 1 = 0 ∧ f1_X1.derivative.eval x₁ = 0 ∧
    f2_Y2.derivative.eval 1 = 0 ∧ f2_X1.derivative.eval x₁ = 0 ∧ f2_X2.derivative.eval x₂ = 0 ∧
    -- (3) For `p ≥ 3` and `x₁ = 0`, the `c`-partials ALSO vanish (rank = 0!):
    (3 ≤ p → x₁ = 0 → f1_c.derivative.eval 0 = 0 ∧ f2_c.derivative.eval 0 = 0) := by
  intro f1_Y1 f1_X1 f2_Y2 f2_X1 f2_X2 f1_c f2_c
  have hp1_ne : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.out.one_lt
  have h0p : (0 : K₀) ^ p = 0 := zero_pow hp.out.ne_zero
  have h0p1 : (0 : K₀) ^ (p - 1) = 0 := zero_pow hp1_ne
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [f1_Y1, h0p, h0p1]
  · simp [f2_Y2, h0p, h0p1]
  · simp [f1_Y1, h0p, h0p1, Polynomial.derivative_X_pow, CharP.cast_eq_zero]
  · simp [f1_X1, h0p, h0p1]
  · simp [f2_Y2, h0p, h0p1, Polynomial.derivative_X_pow, CharP.cast_eq_zero]
  · simp [f2_X1, h0p, h0p1]
  · simp [f2_X2, h0p, h0p1]
  · intro hp3 hx1
    subst hx1
    have hp2_ne : p - 1 - 1 ≠ 0 := by omega
    have h0p2 : (0 : K₀) ^ (p - 1 - 1) = 0 := zero_pow hp2_ne
    constructor
    · simp [f1_c, Polynomial.derivative_X_pow, h0p2]
    · simp [f2_c, Polynomial.derivative_X_pow, h0p2]

/-- **Stubborn Coupled Defect CI #2 (Cartier-Coupled Inseparable CI, `p ≥ 3`):**
For any char-`p` field `K` (`p ≥ 3`) with `t₀ ∉ K^p`, the 2-equation complete intersection
`U₁^p + t₀ V₁^p = ε W₁^p` AND `U₂^p + t₀^2 V₂^p = ε W₂^p` has:
1. Identical gradients `(0, ..., 0, -1, 0, 0)` at `ε = 0, W₁ = W₂ = 1` (Jacobian rank `1 < 2`),
2. Every solution with `W₁ ≠ 0` and `W₂ ≠ 0` FORCES `V₁ = 0`, `V₂ = 0`, and `ε = (U₁ / W₁)^p ∈ K^p`! -/
theorem cartier_coupled_ci_forces_pth_power
    {K : Type*} [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p] (hp3 : 3 ≤ p)
    {t₀ : K} (ht₀ : ∀ x : K, x ^ p ≠ t₀)
    {U₁ V₁ W₁ U₂ V₂ W₂ ε : K}
    (hW₁ : W₁ ≠ 0) (hW₂ : W₂ ≠ 0)
    (heq₁ : U₁ ^ p + t₀ * V₁ ^ p = ε * W₁ ^ p)
    (heq₂ : U₂ ^ p + t₀ ^ 2 * V₂ ^ p = ε * W₂ ^ p) :
    V₁ = 0 ∧ V₂ = 0 ∧ ε = (U₁ / W₁) ^ p := by
  have h1 : (U₁ / W₁) ^ p + t₀ * (V₁ / W₁) ^ p = ε := by
    rw [div_pow, div_pow, ← mul_div_assoc, ← add_div, heq₁, mul_div_cancel_right₀ _ (pow_ne_zero p hW₁)]
  have h2 : (U₂ / W₂) ^ p + t₀ ^ 2 * (V₂ / W₂) ^ p = ε := by
    rw [div_pow, div_pow, ← mul_div_assoc, ← add_div, heq₂, mul_div_cancel_right₀ _ (pow_ne_zero p hW₂)]
  let i0 : Fin p := ⟨0, by omega⟩
  let i1 : Fin p := ⟨1, by omega⟩
  let i2 : Fin p := ⟨2, by omega⟩
  let c : Fin p → K := fun i =>
    if i = i0 then U₁ / W₁ - U₂ / W₂
    else if i = i1 then V₁ / W₁
    else if i = i2 then -(V₂ / W₂)
    else 0
  have hneg_pow : ∀ x : K, (-x) ^ p = -(x ^ p) := by
    intro x
    have h := sub_pow_char (0 : K) x
    simpa [zero_pow hp.out.ne_zero] using h
  have hne10 : i1 ≠ i0 := fun h => absurd (congrArg Fin.val h) (by simp [i0, i1])
  have hne20 : i2 ≠ i0 := fun h => absurd (congrArg Fin.val h) (by simp [i0, i2])
  have hne21 : i2 ≠ i1 := fun h => absurd (congrArg Fin.val h) (by simp [i1, i2])
  have hsum : ∑ i : Fin p, c i ^ p * t₀ ^ (i : ℕ) = 0 := by
    have hi1_mem : i1 ∈ (Finset.univ : Finset (Fin p)).erase i0 :=
      Finset.mem_erase.mpr ⟨hne10, Finset.mem_univ i1⟩
    have hi2_mem : i2 ∈ ((Finset.univ : Finset (Fin p)).erase i0).erase i1 :=
      Finset.mem_erase.mpr ⟨hne21, Finset.mem_erase.mpr ⟨hne20, Finset.mem_univ i2⟩⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ hi1_mem,
      ← Finset.add_sum_erase _ _ hi2_mem]
    have hrest0 : ∑ i ∈ (((Finset.univ : Finset (Fin p)).erase i0).erase i1).erase i2,
        c i ^ p * t₀ ^ (i : ℕ) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne2 : i ≠ i2 := (Finset.mem_erase.mp hi).1
      have hne1 : i ≠ i1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
      have hne0 : i ≠ i0 :=
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))).1
      simp [c, hne0, hne1, hne2, zero_pow hp.out.ne_zero]
    rw [hrest0, add_zero]
    have hc0 : c i0 = U₁ / W₁ - U₂ / W₂ := by simp [c]
    have hc1 : c i1 = V₁ / W₁ := by simp [c, hne10]
    have hc2 : c i2 = -(V₂ / W₂) := by simp [c, hne20, hne21]
    rw [hc0, hc1, hc2, sub_pow_char, hneg_pow]
    have ht0_0 : t₀ ^ (i0 : ℕ) = 1 := by simp [i0]
    have ht0_1 : t₀ ^ (i1 : ℕ) = t₀ := by simp [i1]
    have ht0_2 : t₀ ^ (i2 : ℕ) = t₀ ^ 2 := by simp [i2]
    rw [ht0_0, ht0_1, ht0_2]
    calc ((U₁ / W₁) ^ p - (U₂ / W₂) ^ p) * 1 + ((V₁ / W₁) ^ p * t₀ + -((V₂ / W₂) ^ p) * t₀ ^ 2)
        = ((U₁ / W₁) ^ p + t₀ * (V₁ / W₁) ^ p) - ((U₂ / W₂) ^ p + t₀ ^ 2 * (V₂ / W₂) ^ p) := by ring
      _ = ε - ε := by rw [h1, h2]
      _ = 0 := sub_self ε
  have hall := linearIndep_pow_of_not_pth_pow p ht₀ c hsum
  have hc1 : V₁ / W₁ = 0 := by
    have h := hall i1
    simpa [c, hne10] using h
  have hc2 : -(V₂ / W₂) = 0 := by
    have h := hall i2
    simpa [c, hne20, hne21] using h
  have hV1 : V₁ = 0 := (div_eq_zero_iff.mp hc1).resolve_right hW₁
  have hV2 : V₂ = 0 := (div_eq_zero_iff.mp (neg_eq_zero.mp hc2)).resolve_right hW₂
  refine ⟨hV1, hV2, ?_⟩
  rw [← h1, hV1, zero_div, zero_pow hp.out.ne_zero, mul_zero, add_zero]

end PopescuNeronEquivalence

end MVLean.Research.LaurentDecidability.W9NonBirationalUnwind
