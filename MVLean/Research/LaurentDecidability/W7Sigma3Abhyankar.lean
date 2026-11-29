import MVLean.Research.LaurentDecidability.PosLUBarrier
import MVLean.Research.LaurentDecidability.FerociousAKE
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Wave 7 Pod 4 (`w7-sig3-abhy`): Two-Sided $\Sigma_3$ at $m = 1, d = 1$ and Abhyankar Valuations

This module formalizes Targets 4A and 4B of Wave 7 on Frontier C (Positive Pivot:
$\mathbb{F}_p(t)^h \stackrel{?}{\equiv} \mathbb{F}_p((t))$), building directly on
`PosLUBarrier.lean`, `FerociousAKE.lean`, and `HigherRV.lean`.

## Contents
- **Section 1 (`Sigma3Saturation`):**
  Exact two-sided $\Sigma_3$ saturation equivalences in BOTH regimes:
  1. *Pure-logic fixed-$m$, arbitrary-$d$* (`sigma3_fixedM_anyD_equiv_iff_sigma_ae_upward`):
     $\mathrm{Th}_{\exists\forall_m\exists}(K) \subseteq \mathrm{Th}_{\exists\forall_m\exists}(H)
     \iff \exists \sigma : K \hookrightarrow H^*,\; \sigma(K) \prec^+_{\forall_m\exists} H^*$.
  2. *Valued-field fixed-$(m+1, d)$ Disjoint-Ball Quantifier Compression*
     (`forall_exists_conj_compress`, `sigma3_fixed_md_downward_iff_sigma_ae_upward`,
     `sigma3_dimOne_equiv_iff_sigma_ae_elem`): using only $0 < v(t) < 1$, finite conjunctions
     of $\forall_{m+1}\exists_d$ formulas compress with ZERO arity growth, yielding exact two-sided
     saturation even at fixed $(m = 1, d = 1)$:
     $H \equiv_{\exists\forall_1\exists_1} K \iff \exists \sigma : K \hookrightarrow H^*,\;
     \sigma(K) \prec_{\forall_1\exists_1} H^*$.
  Also proves the parameter-direction barrier (`param_sigma3_and_sigma4_barrier`) and
  automatic $\exists_d$-elementary closure for $d \le m$ (`sigma_ae_two_sided_of_upward_le`).
- **Section 2 (`CoarseTamePuiseuxTransfer`):**
  `stdCoarsen` trichotomy (`coarse_elem_trichotomy`), fine-valuation trailing-term formula
  (`val_poly_infinitesimal_eq_trailing`), tame $n$-th root decomposition (`exists_tame_root_decomp_of_zgroup`),
  bivariate power-series $w$-Newton–Hensel lifting (`coarse_hensel_lift_simple_root`,
  `coarse_newton_hensel_lift_powerSeries`), unconditional non-compact smooth + tame-Puiseux-stratified
  $\Sigma_3(1,1)$ transfer (`noncompact_tame_stratified_sigma3_transfer`), and Cartier
  De-Inseparabilization `stdCoarsen` minor-valuation stability (`cartier_minor_val_stable_of_stdCoarsen`).
- **Section 3 (`WildForallExistsRigidity`):**
  Unconditional non-compact purely inseparable $\forall_1\exists_1$ rigidity & transfer
  (`insep_poly_forall_small_implies_pth_pow`, `insep_poly_noncompact_transfer`) and unconditional
  non-compact wild Artin–Schreier polynomial/polar $\forall_1\exists_1$ rigidity & transfer
  (`artinSchreier_laurentPoly_forall_small_implies_in_wp`, `artinSchreier_poly_noncompact_transfer`)
  for ALL primes $p \ge 2$ via Cartier reduction.
- **Section 4 (`AbhyankarValuations`):**
  Value-group rational rank (`valSubgroup`, `valRatRk`), Abhyankar's inequality
  (`algIndep_of_val_zlinindep`, `abhyankar_inequality`), algebraic preservation of rational rank
  and the exact Abhyankar criterion (`val_pow_mem_base_of_isAlgebraic`, `valRatRk_eq_of_isAlgebraic`,
  `IsAbhyankarVal`, `isAbhyankar_iff_of_isAlgebraic`), exact preservation under $\mathcal{O}_v$-witness
  adjunction (`isAbhyankar_adjoin_valWitnesses_iff`), and Abhyankar-preserving
  $\mathcal{L}_{\mathrm{val}}(t)$-to-pure-ring elimination in ALL dimensions $d \ge 1$
  (`abhyankar_elim_to_ringSystem`).
- **Section 5 (`AbhyankarTaxonomy`):**
  Complete positive vs. obstructive all-$d$ taxonomy: $\operatorname{trdeg} \le 1$
  (`isAbhyankar_of_trdeg_le_one`), $\mathbb{Q}$-independent coarse valuations
  (`isAbhyankar_of_val_zlinindep`), algebraic towers over Abhyankar bases
  (`isAbhyankar_of_alg_over_val_zlinindep`), Cartier-depth-2 Regime A2 equal-valuation +
  independent-difference-valuation Abhyankarity (`cartier_depth2_abhyankar_of_indep_diff`),
  rank-1 $\operatorname{trdeg} \ge 2$ non-Abhyankar obstruction
  (`not_isAbhyankar_of_rank_one_trdeg_ge_two`), and assumption-parametric Knaf–Kuhlmann 2005
  all-$d$ $\mathcal{L}_{\mathrm{val}}(t)$-transfer interface (`abhyankar_localUniformization_Lval_transfer`).
-/

namespace MVLean.Research.LaurentDecidability.W7Sigma3Abhyankar

open MVLean.Algebra.ValuedFields
open MVLean.Research.MixedCharEI
open MVLean.Research.MixedCharEI.HigherRV
open MVLean.Research.LaurentDecidability.PerfectoidCoarsening
open MVLean.Research.LaurentDecidability.FerociousAKE
open MVLean.Research.LaurentDecidability.PosLUBarrier
open Polynomial

universe u v w

/-! ## Section 1: Target 4A — $\Sigma_3$ Saturation Equivalences & Disjoint-Ball Quantifier Compression -/

section Sigma3Saturation

/-- Reindex both the parameter/outer variables (`Fin m → Fin m'`) and the inner existential
variables (`Fin d → Fin d'`) of a `ValQFFormula m d`. -/
noncomputable def reindexBoth {m m' d d' : ℕ}
    (fY : Fin m → Fin m') (fX : Fin d → Fin d') :
    ValQFFormula m d → ValQFFormula m' d'
  | .bot => .bot
  | .eq p => .eq (MvPolynomial.rename (Sum.map fY fX) p)
  | .valLe p q => .valLe (MvPolynomial.rename (Sum.map fY fX) p) (MvPolynomial.rename (Sum.map fY fX) q)
  | .imp φ ψ => .imp (reindexBoth fY fX φ) (reindexBoth fY fX ψ)

theorem evalPoly_rename_both {K : Type*} [CommRing K] (t : K) {m m' d d' : ℕ}
    (fY : Fin m → Fin m') (fX : Fin d → Fin d')
    (y : Fin m' → K) (x : Fin d' → K)
    (p : MvPolynomial (Fin m ⊕ Fin d) (Polynomial ℤ)) :
    ValQFFormula.evalPoly t y x (MvPolynomial.rename (Sum.map fY fX) p) =
      ValQFFormula.evalPoly t (y ∘ fY) (x ∘ fX) p := by
  unfold ValQFFormula.evalPoly
  rw [MvPolynomial.eval₂_rename]
  congr 1
  ext (i | j) <;> rfl

theorem eval_reindexBoth {K : Type*} [Field K] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (t : K) {m m' d d' : ℕ}
    (fY : Fin m → Fin m') (fX : Fin d → Fin d')
    (y : Fin m' → K) (x : Fin d' → K) (φ : ValQFFormula m d) :
    (reindexBoth fY fX φ).eval v t y x ↔ φ.eval v t (y ∘ fY) (x ∘ fX) := by
  induction φ with
  | bot => rfl
  | eq p => simp only [reindexBoth, ValQFFormula.eval, evalPoly_rename_both]
  | valLe p q => simp only [reindexBoth, ValQFFormula.eval, evalPoly_rename_both]
  | imp φ ψ ihφ ihψ => simp only [reindexBoth, ValQFFormula.eval, ihφ, ihψ]

/-- Reindex ONLY the inner existential variables `Fin d → Fin d'` of a `ValQFFormula m d`. -/
noncomputable def reindexX {m d d' : ℕ} (fX : Fin d → Fin d')
    (φ : ValQFFormula m d) : ValQFFormula m d' :=
  reindexBoth id fX φ

theorem eval_reindexX {K : Type*} [Field K] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (t : K) {m d d' : ℕ}
    (fX : Fin d → Fin d') (y : Fin m → K) (x : Fin d' → K) (φ : ValQFFormula m d) :
    (reindexX fX φ).eval v t y x ↔ φ.eval v t y (x ∘ fX) := by
  simpa [reindexX] using eval_reindexBoth v t id fX y x φ

/-- Embed a `ValQFFormula r d` into `ValQFFormula (r + m) d'` when `d ≤ m`, binding the `d`
variables into the first `d` universal coordinates of `Fin m` (with dummy inner `Fin d'`). -/
noncomputable def embedForallToAE {r m d d' : ℕ} (hdm : d ≤ m) :
    ValQFFormula r d → ValQFFormula (r + m) d'
  | .bot => .bot
  | .eq p =>
      .eq (MvPolynomial.rename
        (Sum.elim (fun i => Sum.inl (Fin.castAdd m i))
          (fun j => Sum.inl (Fin.natAdd r (Fin.castLE hdm j)))) p)
  | .valLe p q =>
      .valLe
        (MvPolynomial.rename
          (Sum.elim (fun i => Sum.inl (Fin.castAdd m i))
            (fun j => Sum.inl (Fin.natAdd r (Fin.castLE hdm j)))) p)
        (MvPolynomial.rename
          (Sum.elim (fun i => Sum.inl (Fin.castAdd m i))
            (fun j => Sum.inl (Fin.natAdd r (Fin.castLE hdm j)))) q)
  | .imp φ ψ => .imp (embedForallToAE hdm φ) (embedForallToAE hdm ψ)

theorem eval_embedForallToAE {K : Type*} [Field K] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (t : K) {r m d d' : ℕ} (hdm : d ≤ m)
    (z : Fin r → K) (y : Fin m → K) (x : Fin d' → K) (φ : ValQFFormula r d) :
    (embedForallToAE (d' := d') hdm φ).eval v t (Fin.append z y) x ↔
      φ.eval v t z (fun j => y (Fin.castLE hdm j)) := by
  have hpoly : ∀ p : MvPolynomial (Fin r ⊕ Fin d) (Polynomial ℤ),
      ValQFFormula.evalPoly t (Fin.append z y) x
        (MvPolynomial.rename
          (Sum.elim (fun i => Sum.inl (Fin.castAdd m i))
            (fun j => Sum.inl (Fin.natAdd r (Fin.castLE hdm j)))) p) =
      ValQFFormula.evalPoly t z (fun j => y (Fin.castLE hdm j)) p := by
    intro p
    unfold ValQFFormula.evalPoly
    rw [MvPolynomial.eval₂_rename]
    congr 1
    ext (i | j) <;> simp
  induction φ with
  | bot => rfl
  | eq p => simp only [embedForallToAE, ValQFFormula.eval, hpoly]
  | valLe p q => simp only [embedForallToAE, ValQFFormula.eval, hpoly]
  | imp φ ψ ihφ ihψ => simp only [embedForallToAE, ValQFFormula.eval, ihφ, ihψ]

/-- **One-Way Downward $\Sigma_3(m, d)$ Transfer:**
For ANY fixed `(m, d)`, if `σ : K →+* Hs` satisfies upward `∀_m ∃_d` transfer (`σ(K) ≺^+_{∀_m ∃_d} Hs`)
and `H` agrees with `Hs` on `∃∀_m∃_d` sentences, then EVERY `∃∀_m∃_d` sentence true in `K` holds in `H`. -/
theorem sigma3_downward_of_sigma_ae_upward
    {H K Hs : Type*} [Field H] [Field K] [Field Hs]
    {ΓH ΓK ΓHs : Type*}
    [LinearOrderedCommGroupWithZero ΓH]
    [LinearOrderedCommGroupWithZero ΓK]
    [LinearOrderedCommGroupWithZero ΓHs]
    (vH : Valuation H ΓH) (vK : Valuation K ΓK) (vHs : Valuation Hs ΓHs)
    (tH : H) (tK : K) (tHs : Hs)
    {m d : ℕ}
    (hElem : ∀ (r : ℕ) (φ : ValQFFormula (r + m) d),
      (∃ z : Fin r → Hs, ∀ y : Fin m → Hs, ∃ x : Fin d → Hs, φ.eval vHs tHs (Fin.append z y) x) →
      (∃ z : Fin r → H, ∀ y : Fin m → H, ∃ x : Fin d → H, φ.eval vH tH (Fin.append z y) x))
    (σ : K →+* Hs)
    (hσ_ae_up : ∀ (r : ℕ) (φ : ValQFFormula (r + m) d) (a : Fin r → K),
      (∀ y : Fin m → K, ∃ x : Fin d → K, φ.eval vK tK (Fin.append a y) x) →
      (∀ y : Fin m → Hs, ∃ x : Fin d → Hs, φ.eval vHs tHs (Fin.append (σ ∘ a) y) x))
    {r : ℕ} (φ : ValQFFormula (r + m) d)
    (hK : ∃ z : Fin r → K, ∀ y : Fin m → K, ∃ x : Fin d → K, φ.eval vK tK (Fin.append z y) x) :
    ∃ z : Fin r → H, ∀ y : Fin m → H, ∃ x : Fin d → H, φ.eval vH tH (Fin.append z y) x := by
  obtain ⟨a, ha⟩ := hK
  exact hElem r φ ⟨σ ∘ a, hσ_ae_up r φ a ha⟩

/-- **Parameterized $\Sigma_3(m, d)$ Transfer & One-Sided $\Pi_4 / \Sigma_4$ Barriers:**
Whenever `σ : K →+* Hs` fixes `H` pointwise (`σ ∘ ι = j`) and satisfies upward `∀_m ∃_d` transfer
(`σ(K) ≺^+_{∀_m ∃_d} Hs`), we obtain:
1. Parameterized `K → H` transfer of `∃ z̄ ∀ ȳ ∃ x̄ φ(c̄, z̄, ȳ, x̄)` for all `c̄ ∈ H^s`;
2. **One-Sided $\Pi_4$ Barrier:** every `∀ c̄ ∃ z̄ ∀ ȳ ∃ x̄ φ` true in `K` holds in `H`;
3. **One-Sided $\Sigma_4$ Barrier:** every `∃ c̄ ∀ z̄ ∃ ȳ ∀ x̄ φ` true in `H` holds in `K`. -/
theorem param_sigma3_and_sigma4_barrier
    {H K Hs : Type*} [Field H] [Field K] [Field Hs]
    {ΓH ΓK ΓHs : Type*}
    [LinearOrderedCommGroupWithZero ΓH]
    [LinearOrderedCommGroupWithZero ΓK]
    [LinearOrderedCommGroupWithZero ΓHs]
    (vH : Valuation H ΓH) (vK : Valuation K ΓK) (vHs : Valuation Hs ΓHs)
    (tH : H) (tK : K) (tHs : Hs)
    (ι : H →+* K) (j : H →+* Hs) (σ : K →+* Hs)
    (hcomm : ∀ a : H, σ (ι a) = j a)
    {m d : ℕ}
    (hElemParam : ∀ (s r : ℕ) (φ : ValQFFormula ((s + r) + m) d) (c : Fin s → H),
      (∃ z : Fin r → Hs, ∀ y : Fin m → Hs, ∃ x : Fin d → Hs,
        φ.eval vHs tHs (Fin.append (Fin.append (j ∘ c) z) y) x) →
      (∃ z : Fin r → H, ∀ y : Fin m → H, ∃ x : Fin d → H,
        φ.eval vH tH (Fin.append (Fin.append c z) y) x))
    (hσ_ae_up : ∀ (n : ℕ) (φ : ValQFFormula (n + m) d) (a : Fin n → K),
      (∀ y : Fin m → K, ∃ x : Fin d → K, φ.eval vK tK (Fin.append a y) x) →
      (∀ y : Fin m → Hs, ∃ x : Fin d → Hs, φ.eval vHs tHs (Fin.append (σ ∘ a) y) x)) :
    (∀ (s r : ℕ) (φ : ValQFFormula ((s + r) + m) d) (c : Fin s → H),
      (∃ z : Fin r → K, ∀ y : Fin m → K, ∃ x : Fin d → K,
        φ.eval vK tK (Fin.append (Fin.append (ι ∘ c) z) y) x) →
      (∃ z : Fin r → H, ∀ y : Fin m → H, ∃ x : Fin d → H,
        φ.eval vH tH (Fin.append (Fin.append c z) y) x)) ∧
    (∀ (s r : ℕ) (φ : ValQFFormula ((s + r) + m) d),
      (∀ c : Fin s → K, ∃ z : Fin r → K, ∀ y : Fin m → K, ∃ x : Fin d → K,
        φ.eval vK tK (Fin.append (Fin.append c z) y) x) →
      (∀ c : Fin s → H, ∃ z : Fin r → H, ∀ y : Fin m → H, ∃ x : Fin d → H,
        φ.eval vH tH (Fin.append (Fin.append c z) y) x)) ∧
    (∀ (s r : ℕ) (φ : ValQFFormula ((s + r) + m) d),
      (∃ c : Fin s → H, ∀ z : Fin r → H, ∃ y : Fin m → H, ∀ x : Fin d → H,
        φ.eval vH tH (Fin.append (Fin.append c z) y) x) →
      (∃ c : Fin s → K, ∀ z : Fin r → K, ∃ y : Fin m → K, ∀ x : Fin d → K,
        φ.eval vK tK (Fin.append (Fin.append c z) y) x)) := by
  have hParam : ∀ (s r : ℕ) (φ : ValQFFormula ((s + r) + m) d) (c : Fin s → H),
      (∃ z : Fin r → K, ∀ y : Fin m → K, ∃ x : Fin d → K,
        φ.eval vK tK (Fin.append (Fin.append (ι ∘ c) z) y) x) →
      (∃ z : Fin r → H, ∀ y : Fin m → H, ∃ x : Fin d → H,
        φ.eval vH tH (Fin.append (Fin.append c z) y) x) := by
    intro s r φ c ⟨z, hz⟩
    apply hElemParam s r φ c
    refine ⟨σ ∘ z, ?_⟩
    have happ : Fin.append (j ∘ c) (σ ∘ z) = σ ∘ Fin.append (ι ∘ c) z := by
      ext i
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · simp [hcomm]
      · simp
    rw [happ]
    exact hσ_ae_up (s + r) φ (Fin.append (ι ∘ c) z) hz
  refine ⟨hParam, ?_, ?_⟩
  · intro s r φ hK c
    exact hParam s r φ c (hK (ι ∘ c))
  · intro s r φ ⟨c, hc⟩
    refine ⟨ι ∘ c, fun z => ?_⟩
    by_contra hnot
    have hK_neg : ∃ z' : Fin r → K, ∀ y : Fin m → K, ∃ x : Fin d → K,
        φ.not.eval vK tK (Fin.append (Fin.append (ι ∘ c) z') y) x := by
      refine ⟨z, fun y => ?_⟩
      by_contra hnx
      exact hnot ⟨y, fun x => by
        by_contra hfx
        exact hnx ⟨x, hfx⟩⟩
    obtain ⟨zH, hzH⟩ := hParam s r φ.not c hK_neg
    obtain ⟨yH, hyH⟩ := hc zH
    obtain ⟨xH, hxH⟩ := hzH yH
    exact hxH (hyH xH)

/-- **Precision Equivalence Between Upward `≺^+_{∀_m ∃_d}` and Two-Sided `≺_{∀_m ∃_d}`:**
For ANY `(m, d)`, two-sided `σ(K) ≺_{∀_m ∃_d} Hs` follows from upward `σ(K) ≺^+_{∀_m ∃_d} Hs`
PLUS `σ(K) ≺_{∃_d} Hs` (which gives downward `∀_m ∃_d` transfer `Hs → K`). -/
theorem sigma_ae_two_sided_of_upward_and_ec
    {K Hs : Type*} [Field K] [Field Hs]
    {ΓK ΓHs : Type*}
    [LinearOrderedCommGroupWithZero ΓK]
    [LinearOrderedCommGroupWithZero ΓHs]
    (vK : Valuation K ΓK) (vHs : Valuation Hs ΓHs)
    (tK : K) (tHs : Hs)
    (σ : K →+* Hs) {m d : ℕ}
    (hσ_ae_up : ∀ (r : ℕ) (φ : ValQFFormula (r + m) d) (a : Fin r → K),
      (∀ y : Fin m → K, ∃ x : Fin d → K, φ.eval vK tK (Fin.append a y) x) →
      (∀ y : Fin m → Hs, ∃ x : Fin d → Hs, φ.eval vHs tHs (Fin.append (σ ∘ a) y) x))
    (hσ_ec : ∀ (n : ℕ) (φ : ValQFFormula n d) (a : Fin n → K),
      (∃ x : Fin d → Hs, φ.eval vHs tHs (σ ∘ a) x) →
      (∃ x : Fin d → K, φ.eval vK tK a x)) :
    ∀ (r : ℕ) (φ : ValQFFormula (r + m) d) (a : Fin r → K),
      (∀ y : Fin m → K, ∃ x : Fin d → K, φ.eval vK tK (Fin.append a y) x) ↔
      (∀ y : Fin m → Hs, ∃ x : Fin d → Hs, φ.eval vHs tHs (Fin.append (σ ∘ a) y) x) := by
  intro r φ a
  refine ⟨hσ_ae_up r φ a, fun hHs y => ?_⟩
  have hcomp : Fin.append (σ ∘ a) (σ ∘ y) = σ ∘ Fin.append a y := by
    ext i
    refine Fin.addCases (fun _ => by simp) (fun _ => by simp) i
  have hex : ∃ x : Fin d → Hs, φ.eval vHs tHs (σ ∘ Fin.append a y) x := by
    rw [← hcomp]
    exact hHs (σ ∘ y)
  exact hσ_ec (r + m) φ (Fin.append a y) hex

/-- Whenever `d ≤ m`, upward `σ(K) ≺^+_{∀_m ∃_{d'}} Hs` AUTOMATICALLY implies `σ(K) ≺_{∃_d} Hs`!
(In particular, for `m = 1`, `σ(K) ≺^+_{∀_1 ∃_1} Hs` or `σ(K) ≺^+_{∀_1 ∃_0} Hs` automatically
yields `σ(K) ≺_{∃_1} Hs`!) -/
theorem sigma_ec_of_ae_upward_le
    {K Hs : Type*} [Field K] [Field Hs]
    {ΓK ΓHs : Type*}
    [LinearOrderedCommGroupWithZero ΓK]
    [LinearOrderedCommGroupWithZero ΓHs]
    (vK : Valuation K ΓK) (vHs : Valuation Hs ΓHs)
    (tK : K) (tHs : Hs)
    (σ : K →+* Hs) {m d d' : ℕ} (hdm : d ≤ m)
    (hσ_ae_up : ∀ (r : ℕ) (φ : ValQFFormula (r + m) d') (a : Fin r → K),
      (∀ y : Fin m → K, ∃ x : Fin d' → K, φ.eval vK tK (Fin.append a y) x) →
      (∀ y : Fin m → Hs, ∃ x : Fin d' → Hs, φ.eval vHs tHs (Fin.append (σ ∘ a) y) x)) :
    ∀ (n : ℕ) (φ : ValQFFormula n d) (a : Fin n → K),
      (∃ x : Fin d → Hs, φ.eval vHs tHs (σ ∘ a) x) →
      (∃ x : Fin d → K, φ.eval vK tK a x) := by
  intro n φ a ⟨xHs, hxHs⟩
  by_contra hnot
  have hallK : ∀ y : Fin m → K, ∃ x : Fin d' → K,
      (embedForallToAE (d' := d') hdm φ.not).eval vK tK (Fin.append a y) x := by
    intro y
    refine ⟨fun _ => 0, ?_⟩
    rw [eval_embedForallToAE]
    intro h
    exact hnot ⟨fun j => y (Fin.castLE hdm j), h⟩
  have hallHs := hσ_ae_up n (embedForallToAE (d' := d') hdm φ.not) a hallK
  let yHs : Fin m → Hs := fun i =>
    if hi : i.1 < d then xHs ⟨i.1, hi⟩ else 0
  obtain ⟨x0, hx0⟩ := hallHs yHs
  rw [eval_embedForallToAE] at hx0
  have heq : (fun j : Fin d => yHs (Fin.castLE hdm j)) = xHs := by
    ext j
    simp [yHs, j.2]
  rw [heq] at hx0
  exact hx0 hxHs

/-- Whenever `d ≤ m` (in particular at `m = 1, d = 1`), upward `σ(K) ≺^+_{∀_m ∃_d} Hs` is
automatically **full two-sided** `σ(K) ≺_{∀_m ∃_d} Hs`! -/
theorem sigma_ae_two_sided_of_upward_le
    {K Hs : Type*} [Field K] [Field Hs]
    {ΓK ΓHs : Type*}
    [LinearOrderedCommGroupWithZero ΓK]
    [LinearOrderedCommGroupWithZero ΓHs]
    (vK : Valuation K ΓK) (vHs : Valuation Hs ΓHs)
    (tK : K) (tHs : Hs)
    (σ : K →+* Hs) {m d : ℕ} (hdm : d ≤ m)
    (hσ_ae_up : ∀ (r : ℕ) (φ : ValQFFormula (r + m) d) (a : Fin r → K),
      (∀ y : Fin m → K, ∃ x : Fin d → K, φ.eval vK tK (Fin.append a y) x) →
      (∀ y : Fin m → Hs, ∃ x : Fin d → Hs, φ.eval vHs tHs (Fin.append (σ ∘ a) y) x)) :
    ∀ (r : ℕ) (φ : ValQFFormula (r + m) d) (a : Fin r → K),
      (∀ y : Fin m → K, ∃ x : Fin d → K, φ.eval vK tK (Fin.append a y) x) ↔
      (∀ y : Fin m → Hs, ∃ x : Fin d → Hs, φ.eval vHs tHs (Fin.append (σ ∘ a) y) x) :=
  sigma_ae_two_sided_of_upward_and_ec vK vHs tK tHs σ hσ_ae_up
    (sigma_ec_of_ae_upward_le vK vHs tK tHs σ hdm hσ_ae_up)

/-! ### Part 1A: Pure-Logic Saturation Equivalence at Fixed `m`, Arbitrary `d` -/

/-- A single `∀_m ∃_d` condition over parameters from `K` with arbitrary existential arity `d`. -/
structure ForallMExistsAnyCond (K : Type u) (m : ℕ) where
  r : ℕ
  d : ℕ
  params : Fin r → K
  formula : ValQFFormula (r + m) d

/-- Realization of a `ForallMExistsAnyCond` under a map `σ : K → M`. -/
def ForallMExistsAnyCond.Realized {K M : Type*} [Field M] {ΓM : Type*}
    [LinearOrderedCommGroupWithZero ΓM]
    (vM : Valuation M ΓM) (tM : M) {m : ℕ} (σ : K → M) (c : ForallMExistsAnyCond K m) : Prop :=
  ∀ y : Fin m → M, ∃ x : Fin c.d → M, c.formula.eval vM tM (Fin.append (σ ∘ c.params) y) x

/-- Helper: extract valued-field embedding properties `(σ : K →+* Hs, σ tK = tHs, O_v-preservation)`
from any realization of dummy `∀_m ∃_d` quantifier-free conditions. -/
private theorem valEmb_of_realized_qf_ae
    {K Hs : Type u} [Field K] [Field Hs]
    {ΓK ΓHs : Type v}
    [LinearOrderedCommGroupWithZero ΓK]
    [LinearOrderedCommGroupWithZero ΓHs]
    (vK : Valuation K ΓK) (vHs : Valuation Hs ΓHs)
    (tK : K) (tHs : Hs) {m d : ℕ}
    (σ_fun : K → Hs)
    (hreal : ∀ (r : ℕ) (a : Fin r → K) (φ : ValQFFormula (r + m) d),
      (∀ y : Fin m → K, ∃ x : Fin d → K, φ.eval vK tK (Fin.append a y) x) →
      (∀ y : Fin m → Hs, ∃ x : Fin d → Hs, φ.eval vHs tHs (Fin.append (σ_fun ∘ a) y) x)) :
    ∃ σ : K →+* Hs, (∀ a : K, σ a = σ_fun a) ∧ σ tK = tHs ∧
      (∀ a : K, vHs (σ a) ≤ 1 ↔ vK a ≤ 1) := by
  let inParam {r : ℕ} (i : Fin r) : Fin (r + m) ⊕ Fin d := Sum.inl (Fin.castAdd m i)
  have hσ_one : σ_fun 1 = 1 := by
    let φ : ValQFFormula (1 + m) d := ValQFFormula.eq (MvPolynomial.X (inParam 0) - 1)
    have hK : ∀ y : Fin m → K, ∃ x : Fin d → K, φ.eval vK tK (Fin.append (fun _ => 1) y) x :=
      fun _ => ⟨fun _ => 0, by
        change ValQFFormula.evalPoly tK (Fin.append (fun _ => (1 : K)) _) (fun _ => 0) _ = 0
        simp [ValQFFormula.evalPoly, inParam]⟩
    obtain ⟨x, hx⟩ := hreal 1 (fun _ => 1) φ hK (fun _ => 0)
    change ValQFFormula.evalPoly tHs (Fin.append (σ_fun ∘ fun _ => (1 : K)) (fun _ => 0)) x _ = 0 at hx
    rw [ValQFFormula.evalPoly, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, MvPolynomial.eval₂_one] at hx
    simpa [inParam, sub_eq_zero] using hx
  have hσ_zero : σ_fun 0 = 0 := by
    let φ : ValQFFormula (1 + m) d := ValQFFormula.eq (MvPolynomial.X (inParam 0))
    have hK : ∀ y : Fin m → K, ∃ x : Fin d → K, φ.eval vK tK (Fin.append (fun _ => 0) y) x :=
      fun _ => ⟨fun _ => 0, by
        change ValQFFormula.evalPoly tK (Fin.append (fun _ => (0 : K)) _) (fun _ => 0) _ = 0
        simp [ValQFFormula.evalPoly, inParam]⟩
    obtain ⟨x, hx⟩ := hreal 1 (fun _ => 0) φ hK (fun _ => 0)
    change ValQFFormula.evalPoly tHs (Fin.append (σ_fun ∘ fun _ => (0 : K)) (fun _ => 0)) x _ = 0 at hx
    simpa [ValQFFormula.evalPoly, inParam] using hx
  have hσ_add : ∀ a b : K, σ_fun (a + b) = σ_fun a + σ_fun b := by
    intro a b
    let φ : ValQFFormula (3 + m) d :=
      ValQFFormula.eq (MvPolynomial.X (inParam 2) -
        (MvPolynomial.X (inParam 0) + MvPolynomial.X (inParam 1)))
    have hK : ∀ y : Fin m → K, ∃ x : Fin d → K, φ.eval vK tK (Fin.append ![a, b, a + b] y) x :=
      fun _ => ⟨fun _ => 0, by
        change ValQFFormula.evalPoly tK (Fin.append ![a, b, a + b] _) (fun _ => 0) _ = 0
        simp [ValQFFormula.evalPoly, inParam]⟩
    obtain ⟨x, hx⟩ := hreal 3 ![a, b, a + b] φ hK (fun _ => 0)
    change ValQFFormula.evalPoly tHs (Fin.append (σ_fun ∘ ![a, b, a + b]) (fun _ => 0)) x _ = 0 at hx
    rw [ValQFFormula.evalPoly, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_add,
      MvPolynomial.eval₂_X, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X] at hx
    simpa [inParam, sub_eq_zero] using hx
  have hσ_mul : ∀ a b : K, σ_fun (a * b) = σ_fun a * σ_fun b := by
    intro a b
    let φ : ValQFFormula (3 + m) d :=
      ValQFFormula.eq (MvPolynomial.X (inParam 2) -
        (MvPolynomial.X (inParam 0) * MvPolynomial.X (inParam 1)))
    have hK : ∀ y : Fin m → K, ∃ x : Fin d → K, φ.eval vK tK (Fin.append ![a, b, a * b] y) x :=
      fun _ => ⟨fun _ => 0, by
        change ValQFFormula.evalPoly tK (Fin.append ![a, b, a * b] _) (fun _ => 0) _ = 0
        simp [ValQFFormula.evalPoly, inParam]⟩
    obtain ⟨x, hx⟩ := hreal 3 ![a, b, a * b] φ hK (fun _ => 0)
    change ValQFFormula.evalPoly tHs (Fin.append (σ_fun ∘ ![a, b, a * b]) (fun _ => 0)) x _ = 0 at hx
    rw [ValQFFormula.evalPoly, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_X, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X] at hx
    simpa [inParam, sub_eq_zero] using hx
  let σ : K →+* Hs :=
    { toFun := σ_fun
      map_one' := hσ_one
      map_mul' := hσ_mul
      map_zero' := hσ_zero
      map_add' := hσ_add }
  have hσt : σ tK = tHs := by
    let φ : ValQFFormula (1 + m) d :=
      ValQFFormula.eq (MvPolynomial.X (inParam 0) - MvPolynomial.C Polynomial.X)
    have hK : ∀ y : Fin m → K, ∃ x : Fin d → K, φ.eval vK tK (Fin.append (fun _ => tK) y) x :=
      fun _ => ⟨fun _ => 0, by
        change ValQFFormula.evalPoly tK (Fin.append (fun _ => tK) _) (fun _ => 0) _ = 0
        simp [ValQFFormula.evalPoly, inParam]⟩
    obtain ⟨x, hx⟩ := hreal 1 (fun _ => tK) φ hK (fun _ => 0)
    change ValQFFormula.evalPoly tHs (Fin.append (σ_fun ∘ fun _ => tK) (fun _ => 0)) x _ = 0 at hx
    rw [ValQFFormula.evalPoly, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C] at hx
    simpa [σ, inParam, sub_eq_zero] using hx
  have hσO : ∀ a : K, vHs (σ a) ≤ 1 ↔ vK a ≤ 1 := by
    intro a
    constructor
    · intro hle
      by_contra hnot
      let φ : ValQFFormula (1 + m) d := (ValQFFormula.valLe (MvPolynomial.X (inParam 0)) 1).not
      have hK : ∀ y : Fin m → K, ∃ x : Fin d → K, φ.eval vK tK (Fin.append (fun _ => a) y) x :=
        fun _ => ⟨fun _ => 0, fun h => by
          simp only [ValQFFormula.eval, ValQFFormula.evalPoly, MvPolynomial.eval₂_X,
            MvPolynomial.eval₂_one, inParam, Sum.elim_inl, Fin.append_left, Valuation.map_one] at h
          exact hnot h⟩
      obtain ⟨x, hx⟩ := hreal 1 (fun _ => a) φ hK (fun _ => 0)
      apply hx
      change vHs (ValQFFormula.evalPoly tHs (Fin.append (σ_fun ∘ fun _ => a) (fun _ => 0)) x
        (MvPolynomial.X (inParam 0))) ≤
        vHs (ValQFFormula.evalPoly tHs (Fin.append (σ_fun ∘ fun _ => a) (fun _ => 0)) x 1)
      simpa [σ, ValQFFormula.evalPoly, inParam] using hle
    · intro hle
      let φ : ValQFFormula (1 + m) d := ValQFFormula.valLe (MvPolynomial.X (inParam 0)) 1
      have hK : ∀ y : Fin m → K, ∃ x : Fin d → K, φ.eval vK tK (Fin.append (fun _ => a) y) x :=
        fun _ => ⟨fun _ => 0, by
          change vK (ValQFFormula.evalPoly tK (Fin.append (fun _ => a) _) (fun _ => 0)
            (MvPolynomial.X (inParam 0))) ≤
            vK (ValQFFormula.evalPoly tK (Fin.append (fun _ => a) _) (fun _ => 0) 1)
          simpa [ValQFFormula.evalPoly, inParam] using hle⟩
      obtain ⟨x, hx⟩ := hreal 1 (fun _ => a) φ hK (fun _ => 0)
      change vHs (ValQFFormula.evalPoly tHs (Fin.append (σ_fun ∘ fun _ => a) (fun _ => 0)) x
        (MvPolynomial.X (inParam 0))) ≤
        vHs (ValQFFormula.evalPoly tHs (Fin.append (σ_fun ∘ fun _ => a) (fun _ => 0)) x 1) at hx
      simpa [σ, ValQFFormula.evalPoly, inParam] using hx
  exact ⟨σ, fun _ => rfl, hσt, hσO⟩

/-- Helper: merge a list of `ForallMExistsAnyCond` into ONE `ValQFFormula (M + m) D` (summing `d`). -/
private noncomputable def mergeAnyCondList {K : Type u} {m M : ℕ}
    (S : Finset (ForallMExistsAnyCond K m))
    (idxOf : ∀ c : ForallMExistsAnyCond K m, c ∈ S → Fin c.r → Fin M) :
    ∀ (l : List (ForallMExistsAnyCond K m)), (∀ c ∈ l, c ∈ S) → Σ D : ℕ, ValQFFormula (M + m) D
  | [], _ => ⟨0, ValQFFormula.top⟩
  | c :: rest, hsub =>
      let ⟨D_rest, Φ_rest⟩ := mergeAnyCondList S idxOf rest (fun c' hc' => hsub c' (List.mem_cons_of_mem c hc'))
      let fY : Fin (c.r + m) → Fin (M + m) :=
        Fin.addCases (fun i => Fin.castAdd m (idxOf c (hsub c List.mem_cons_self) i))
          (fun j => Fin.natAdd M j)
      let φ_head : ValQFFormula (M + m) (c.d + D_rest) :=
        reindexBoth fY (Fin.castAdd D_rest) c.formula
      let φ_tail : ValQFFormula (M + m) (c.d + D_rest) :=
        reindexX (Fin.natAdd c.d) Φ_rest
      ⟨c.d + D_rest, φ_head.and φ_tail⟩

private theorem eval_mergeAnyCondList {K F : Type u} [Field F] {ΓF : Type v}
    [LinearOrderedCommGroupWithZero ΓF]
    (vF : Valuation F ΓF) (tF : F) {m M : ℕ}
    (S : Finset (ForallMExistsAnyCond K m))
    (idxOf : ∀ c : ForallMExistsAnyCond K m, c ∈ S → Fin c.r → Fin M)
    (zF : Fin M → F) (y : Fin m → F)
    (l : List (ForallMExistsAnyCond K m)) (hsub : ∀ c ∈ l, c ∈ S) :
    (∃ x : Fin (mergeAnyCondList S idxOf l hsub).1 → F,
      (mergeAnyCondList S idxOf l hsub).2.eval vF tF (Fin.append zF y) x) ↔
      ∀ c (hc : c ∈ l), ∃ x : Fin c.d → F,
        c.formula.eval vF tF (Fin.append (zF ∘ idxOf c (hsub c hc)) y) x := by
  induction l with
  | nil =>
    simp only [mergeAnyCondList, ValQFFormula.eval_top, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, iff_true]
    exact ⟨Fin.elim0, trivial⟩
  | cons c rest ih =>
    let hsub_rest := fun c' hc' => hsub c' (List.mem_cons_of_mem c hc')
    have ih' := ih hsub_rest
    simp only [mergeAnyCondList, ValQFFormula.eval_and, eval_reindexBoth, eval_reindexX]
    have hcompY : Fin.append zF y ∘
        Fin.addCases (fun i => Fin.castAdd m (idxOf c (hsub c List.mem_cons_self) i))
          (fun j => Fin.natAdd M j) =
        Fin.append (zF ∘ idxOf c (hsub c List.mem_cons_self)) y := by
      ext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp
    rw [hcompY]
    constructor
    · rintro ⟨x, hx1, hx2⟩ c' hc'
      rcases List.mem_cons.mp hc' with rfl | hmem
      · exact ⟨x ∘ Fin.castAdd (mergeAnyCondList S idxOf rest hsub_rest).1, hx1⟩
      · exact ih'.mp ⟨x ∘ Fin.natAdd c.d, hx2⟩ c' hmem
    · intro hall
      obtain ⟨x1, hx1⟩ := hall c List.mem_cons_self
      obtain ⟨x2, hx2⟩ := ih'.mpr (fun c' hc' => hall c' (List.mem_cons_of_mem c hc'))
      refine ⟨Fin.append x1 x2, ?_, ?_⟩
      · have h1 : Fin.append x1 x2 ∘ Fin.castAdd (mergeAnyCondList S idxOf rest hsub_rest).1 = x1 := by
          ext i; simp
        rwa [h1]
      · have h2 : Fin.append x1 x2 ∘ Fin.natAdd c.d = x2 := by
          ext j; simp
        rwa [h2]

/-- **Pure-Logic Saturation Equivalence at Fixed `m`, Arbitrary `d` (`m = 1` covers `Th_{∃∀_1∃}`):**
Without any valued-field coding (so valid for ALL `m ≥ 0`, blowing `d = ∑ d_i` across finite
conjunctions):
$$\mathrm{Th}_{\exists\forall_m\exists}(K) \subseteq \mathrm{Th}_{\exists\forall_m\exists}(H)
  \;\Longleftrightarrow\;
  \exists \text{ valued-field embedding } \sigma : K \hookrightarrow H^*,\;
  \sigma(K) \prec^+_{\forall_m \exists} H^*.$$
Moreover, at `m = 1`, every such `σ` automatically satisfies **two-sided** `σ(K) ≺_{∀_1 ∃_1} H*`
(via `sigma_ae_two_sided_of_upward_le`)! -/
theorem sigma3_fixedM_anyD_equiv_iff_sigma_ae_upward
    {H K Hs : Type u} [Field H] [Field K] [Field Hs]
    {ΓH ΓK ΓHs : Type v}
    [LinearOrderedCommGroupWithZero ΓH]
    [LinearOrderedCommGroupWithZero ΓK]
    [LinearOrderedCommGroupWithZero ΓHs]
    (vH : Valuation H ΓH) (vK : Valuation K ΓK) (vHs : Valuation Hs ΓHs)
    (tH : H) (tK : K) (tHs : Hs)
    (m : ℕ)
    (hElem : ∀ (r d : ℕ) (φ : ValQFFormula (r + m) d),
      (∃ z : Fin r → H, ∀ y : Fin m → H, ∃ x : Fin d → H, φ.eval vH tH (Fin.append z y) x) ↔
      (∃ z : Fin r → Hs, ∀ y : Fin m → Hs, ∃ x : Fin d → Hs, φ.eval vHs tHs (Fin.append z y) x))
    (hSat : ∀ (T : Set (ForallMExistsAnyCond K m)),
      (∀ (S : Finset (ForallMExistsAnyCond K m)), (↑S : Set _) ⊆ T →
        ∃ σ₀ : K → Hs, ∀ c ∈ S, c.Realized vHs tHs σ₀) →
      ∃ σ : K → Hs, ∀ c ∈ T, c.Realized vHs tHs σ) :
    (∀ (r d : ℕ) (φ : ValQFFormula (r + m) d),
      (∃ z : Fin r → K, ∀ y : Fin m → K, ∃ x : Fin d → K, φ.eval vK tK (Fin.append z y) x) →
      (∃ z : Fin r → H, ∀ y : Fin m → H, ∃ x : Fin d → H, φ.eval vH tH (Fin.append z y) x))
    ↔
    (∃ σ : K →+* Hs, σ tK = tHs ∧
      (∀ a : K, vHs (σ a) ≤ 1 ↔ vK a ≤ 1) ∧
      (∀ (r d : ℕ) (φ : ValQFFormula (r + m) d) (a : Fin r → K),
        (∀ y : Fin m → K, ∃ x : Fin d → K, φ.eval vK tK (Fin.append a y) x) →
        (∀ y : Fin m → Hs, ∃ x : Fin d → Hs, φ.eval vHs tHs (Fin.append (σ ∘ a) y) x))) := by
  classical
  constructor
  · intro hDown
    let T : Set (ForallMExistsAnyCond K m) := { c | c.Realized vK tK id }
    have hFinSat : ∀ (S : Finset (ForallMExistsAnyCond K m)), (↑S : Set _) ⊆ T →
        ∃ σ₀ : K → Hs, ∀ c ∈ S, c.Realized vHs tHs σ₀ := by
      intro S hST
      let L : List (ForallMExistsAnyCond K m) := S.toList
      have hLT : ∀ c ∈ L, c.Realized vK tK id := fun c hc => hST (Finset.mem_toList.mp hc)
      let paramFinset : Finset K := S.biUnion fun c => Finset.univ.image c.params
      let M : ℕ := paramFinset.card
      let e : Fin M ≃ paramFinset := (Fintype.equivFinOfCardEq (Fintype.card_coe paramFinset)).symm
      let Z : Fin M → K := fun i => (e i).1
      have hidx : ∀ c ∈ S, ∀ i : Fin c.r, ∃ j : Fin M, Z j = c.params i := by
        intro c hc i
        have hmem : c.params i ∈ paramFinset :=
          Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        exact ⟨e.symm ⟨c.params i, hmem⟩, by simp [Z]⟩
      let idxOf (c : ForallMExistsAnyCond K m) (hc : c ∈ S) (i : Fin c.r) : Fin M :=
        Classical.choose (hidx c hc i)
      have hidxOf : ∀ c (hc : c ∈ S) i, Z (idxOf c hc i) = c.params i :=
        fun c hc i => Classical.choose_spec (hidx c hc i)
      have hLsub : ∀ c ∈ L, c ∈ S := fun c hc => Finset.mem_toList.mp hc
      let D := (mergeAnyCondList S idxOf L hLsub).1
      let Φ : ValQFFormula (M + m) D := (mergeAnyCondList S idxOf L hLsub).2
      have hK_sat : ∃ z : Fin M → K, ∀ y : Fin m → K, ∃ x : Fin D → K,
          Φ.eval vK tK (Fin.append z y) x := by
        refine ⟨Z, fun y => (eval_mergeAnyCondList vK tK S idxOf Z y L hLsub).mpr fun c hc => ?_⟩
        have hcomp : Z ∘ idxOf c (hLsub c hc) = id ∘ c.params := by
          ext i; exact hidxOf c (hLsub c hc) i
        rw [hcomp]
        exact hLT c hc y
      obtain ⟨zHs, hzHs⟩ := (hElem M D Φ).mp (hDown M D Φ hK_sat)
      let σ₀ : K → Hs := fun a =>
        if ha : a ∈ paramFinset then zHs (e.symm ⟨a, ha⟩) else 0
      refine ⟨σ₀, fun c hc y => ?_⟩
      have hreal := (eval_mergeAnyCondList vHs tHs S idxOf zHs y L hLsub).mp (hzHs y) c (Finset.mem_toList.mpr hc)
      have hcomp : σ₀ ∘ c.params = zHs ∘ idxOf c hc := by
        ext i
        have hmem : c.params i ∈ paramFinset :=
          Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        have hidx_eq : idxOf c hc i = e.symm ⟨c.params i, hmem⟩ := by
          apply e.injective; apply Subtype.ext; simpa [Z] using hidxOf c hc i
        simp only [Function.comp_apply, σ₀, hmem, ↓reduceDIte, hidx_eq]
      rwa [hcomp]
    obtain ⟨σ_fun, hσ_real⟩ := hSat T hFinSat
    have hreal_all : ∀ (r d : ℕ) (a : Fin r → K) (φ : ValQFFormula (r + m) d),
        (∀ y : Fin m → K, ∃ x : Fin d → K, φ.eval vK tK (Fin.append a y) x) →
        (∀ y : Fin m → Hs, ∃ x : Fin d → Hs, φ.eval vHs tHs (Fin.append (σ_fun ∘ a) y) x) :=
      fun r d a φ hK => hσ_real ⟨r, d, a, φ⟩ hK
    obtain ⟨σ, hσ_eq, hσt, hσO⟩ :=
      valEmb_of_realized_qf_ae vK vHs tK tHs σ_fun (d := 0) (fun r a φ hK => hreal_all r 0 a φ hK)
    have hcomp_eq : ∀ {r : ℕ} (a : Fin r → K), σ ∘ a = σ_fun ∘ a := fun a => funext fun i => hσ_eq (a i)
    refine ⟨σ, hσt, hσO, fun r d φ a hK => ?_⟩
    rw [hcomp_eq]
    exact hreal_all r d a φ hK
  · rintro ⟨σ, _, _, hσ_ae_up⟩ r d φ hK
    exact sigma3_downward_of_sigma_ae_upward vH vK vHs tH tK tHs
      (fun r' φ' => (hElem r' d φ').mpr) σ (fun r' φ' a => hσ_ae_up r' d φ' a) φ hK

/-! ### Part 1B: Valued-Field Disjoint-Ball Quantifier Compression & Exact Fixed-`(m=1, d=1)` Saturation Equivalence -/

/-- Homogenized rational substitution into a single variable `idx` of `p : MvPolynomial σ R`:
replaces `X idx` by `num / den` and multiplies through by `den ^ D` (zero divisions!). -/
noncomputable def substFracVar {σ R : Type*} [CommSemiring R] [DecidableEq σ]
    (idx : σ) (num den : MvPolynomial σ R) (D : ℕ) (p : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ s ∈ p.support,
    MvPolynomial.C (p.coeff s) *
      num ^ (s idx) *
      den ^ (D - s idx) *
      ∏ j ∈ s.support.erase idx, MvPolynomial.X j ^ (s j)

theorem eval₂_substFracVar {σ R K : Type*} [CommSemiring R] [Field K] [DecidableEq σ]
    (f : R →+* K) (val : σ → K) (idx : σ) (num den : MvPolynomial σ R) (D : ℕ)
    (p : MvPolynomial σ R) (hD : p.degreeOf idx ≤ D)
    (hden : MvPolynomial.eval₂ f val den ≠ 0) :
    MvPolynomial.eval₂ f val (substFracVar idx num den D p) =
      (MvPolynomial.eval₂ f val den) ^ D *
        MvPolynomial.eval₂ f
          (Function.update val idx (MvPolynomial.eval₂ f val num / MvPolynomial.eval₂ f val den)) p := by
  classical
  let N := MvPolynomial.eval₂ f val num
  let Q := MvPolynomial.eval₂ f val den
  let val' := Function.update val idx (N / Q)
  unfold substFracVar
  rw [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_eq f val' p, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs_le : s idx ≤ D := by
    have h1 : s idx ≤ p.degreeOf idx := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun m : σ →₀ ℕ => m idx) hs
    exact h1.trans hD
  have hpow_eq : N ^ (s idx) * Q ^ (D - s idx) = Q ^ D * (N / Q) ^ (s idx) := by
    rw [div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero (s idx) hden)]
    calc N ^ (s idx) * Q ^ (D - s idx) * Q ^ (s idx)
        = N ^ (s idx) * (Q ^ (D - s idx) * Q ^ (s idx)) := by ring
      _ = N ^ (s idx) * Q ^ (D - s idx + s idx) := by rw [pow_add]
      _ = N ^ (s idx) * Q ^ D := by rw [Nat.sub_add_cancel hs_le]
      _ = Q ^ D * N ^ (s idx) := by ring
  have hprod_other :
      ∏ j ∈ s.support.erase idx, val j ^ (s j) = ∏ j ∈ s.support.erase idx, val' j ^ (s j) :=
    Finset.prod_congr rfl fun j hj => by
      have hne : j ≠ idx := (Finset.mem_erase.mp hj).1
      simp [val', hne]
  have hprod_full :
      (N / Q) ^ (s idx) * ∏ j ∈ s.support.erase idx, val' j ^ (s j) =
        s.prod (fun j e => val' j ^ e) := by
    rw [Finsupp.prod]
    by_cases hmem : idx ∈ s.support
    · have hval'_idx : val' idx = N / Q := Function.update_self idx (N / Q) val
      rw [← hval'_idx, Finset.mul_prod_erase s.support (fun j => val' j ^ (s j)) hmem]
    · have hs0 : s idx = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [hs0, pow_zero, one_mul, Finset.erase_eq_of_notMem hmem]
  have heval_prod :
      MvPolynomial.eval₂ f val (∏ j ∈ s.support.erase idx, MvPolynomial.X j ^ (s j)) =
        ∏ j ∈ s.support.erase idx, val j ^ (s j) := by
    rw [MvPolynomial.eval₂_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X]
  rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_C, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_pow, heval_prod, hprod_other]
  change f (p.coeff s) * N ^ (s idx) * Q ^ (D - s idx) *
      ∏ j ∈ s.support.erase idx, val' j ^ (s j) =
    Q ^ D * (f (p.coeff s) * s.prod (fun j e => val' j ^ e))
  rw [← hprod_full]
  calc f (p.coeff s) * N ^ (s idx) * Q ^ (D - s idx) * ∏ j ∈ s.support.erase idx, val' j ^ (s j)
      = f (p.coeff s) * (N ^ (s idx) * Q ^ (D - s idx)) * ∏ j ∈ s.support.erase idx, val' j ^ (s j) := by ring
    _ = f (p.coeff s) * (Q ^ D * (N / Q) ^ (s idx)) * ∏ j ∈ s.support.erase idx, val' j ^ (s j) := by rw [hpow_eq]
    _ = Q ^ D * (f (p.coeff s) * ((N / Q) ^ (s idx) * ∏ j ∈ s.support.erase idx, val' j ^ (s j))) := by ring

/-- Substitute the first universal variable `y_0` (`Sum.inl (Fin.natAdd r 0)`) of a
`ValQFFormula (r + (m + 1)) d` by the rational expression `num / den` (clearing denominators
inside every `eq` and `valLe` atom — zero extra quantifiers or variables!). -/
noncomputable def substFracY0 {r m d : ℕ}
    (num den : MvPolynomial (Fin (r + (m + 1)) ⊕ Fin d) (Polynomial ℤ)) :
    ValQFFormula (r + (m + 1)) d → ValQFFormula (r + (m + 1)) d
  | .bot => .bot
  | .eq p =>
      let idx : Fin (r + (m + 1)) ⊕ Fin d := Sum.inl (Fin.natAdd r 0)
      .eq (substFracVar idx num den (p.degreeOf idx) p)
  | .valLe p q =>
      let idx : Fin (r + (m + 1)) ⊕ Fin d := Sum.inl (Fin.natAdd r 0)
      let D := max (p.degreeOf idx) (q.degreeOf idx)
      .valLe (substFracVar idx num den D p) (substFracVar idx num den D q)
  | .imp φ ψ => .imp (substFracY0 num den φ) (substFracY0 num den ψ)

theorem eval_substFracY0
    {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (t : K) {r m d : ℕ}
    (z : Fin r → K) (y : Fin (m + 1) → K) (x : Fin d → K)
    (num den : MvPolynomial (Fin (r + (m + 1)) ⊕ Fin d) (Polynomial ℤ))
    (hden : ValQFFormula.evalPoly t (Fin.append z y) x den ≠ 0)
    (φ : ValQFFormula (r + (m + 1)) d) :
    (substFracY0 num den φ).eval v t (Fin.append z y) x ↔
      φ.eval v t (Fin.append z (Function.update y 0
        (ValQFFormula.evalPoly t (Fin.append z y) x num /
         ValQFFormula.evalPoly t (Fin.append z y) x den))) x := by
  let idx : Fin (r + (m + 1)) ⊕ Fin d := Sum.inl (Fin.natAdd r 0)
  let u : K := ValQFFormula.evalPoly t (Fin.append z y) x num /
    ValQFFormula.evalPoly t (Fin.append z y) x den
  have hupd : Function.update (Sum.elim (Fin.append z y) x) idx u =
      Sum.elim (Fin.append z (Function.update y 0 u)) x := by
    ext (i | j)
    · refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · have hne : (Sum.inl (Fin.castAdd (m + 1) a) : Fin (r + (m + 1)) ⊕ Fin d) ≠ idx := by
          intro h
          have h1 := Sum.inl.inj h
          have h2 : (Fin.castAdd (m + 1) a).1 = (Fin.natAdd r (0 : Fin (m + 1))).1 := congrArg Fin.val h1
          simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero, add_zero] at h2
          exact absurd h2 (ne_of_lt a.2)
        simp [Function.update_of_ne hne]
      · by_cases hb : b = 0
        · subst hb
          simp [idx]
        · have hne : (Sum.inl (Fin.natAdd r b) : Fin (r + (m + 1)) ⊕ Fin d) ≠ idx := by
            intro h
            have h1 : Fin.natAdd r b = Fin.natAdd r (0 : Fin (m + 1)) := Sum.inl.inj h
            have h2 : (Fin.natAdd r b).1 = (Fin.natAdd r (0 : Fin (m + 1))).1 := congrArg Fin.val h1
            simp only [Fin.val_natAdd, Fin.val_zero] at h2
            exact hb (Fin.ext (Nat.add_left_cancel h2))
          simp [Function.update_of_ne hne, Function.update_of_ne hb]
    · simp [idx]
  have hpoly : ∀ (p : MvPolynomial (Fin (r + (m + 1)) ⊕ Fin d) (Polynomial ℤ)) (D : ℕ),
      p.degreeOf idx ≤ D →
      ValQFFormula.evalPoly t (Fin.append z y) x (substFracVar idx num den D p) =
        (ValQFFormula.evalPoly t (Fin.append z y) x den) ^ D *
          ValQFFormula.evalPoly t (Fin.append z (Function.update y 0 u)) x p := by
    intro p D hD
    have h1 := eval₂_substFracVar
      (Polynomial.eval₂RingHom (Int.castRingHom K) t) (Sum.elim (Fin.append z y) x)
      idx num den D p hD hden
    have hu_eq :
        MvPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) t)
          (Sum.elim (Fin.append z y) x) num /
        MvPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) t)
          (Sum.elim (Fin.append z y) x) den = u := rfl
    rw [hu_eq, hupd] at h1
    exact h1
  have hQ_pow_ne : ∀ D : ℕ, (ValQFFormula.evalPoly t (Fin.append z y) x den) ^ D ≠ 0 :=
    fun D => pow_ne_zero D hden
  induction φ with
  | bot => rfl
  | eq p =>
    simp only [substFracY0, ValQFFormula.eval]
    rw [hpoly p (p.degreeOf idx) le_rfl, mul_eq_zero]
    exact or_iff_right (hQ_pow_ne _)
  | valLe p q =>
    simp only [substFracY0, ValQFFormula.eval]
    let D := max (p.degreeOf idx) (q.degreeOf idx)
    rw [hpoly p D (le_max_left _ _), hpoly q D (le_max_right _ _),
      Valuation.map_mul, Valuation.map_mul]
    have hvpos : 0 < v ((ValQFFormula.evalPoly t (Fin.append z y) x den) ^ D) :=
      zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr (hQ_pow_ne D))
    exact mul_le_mul_iff_right₀ hvpos
  | imp φ ψ ihφ ihψ =>
    simp only [substFracY0, ValQFFormula.eval, ihφ, ihψ]

/-- **Disjoint-Ball Valuation Signature:**
In ANY valued field `(M, v)` with `0 < v(t) < 1`, every element `y` in the ball
`D_j = {y : v(y - t^j) ≤ v(t)^(j+1)}` satisfies `v(y) = v(t)^j`.
In particular, the balls `D_1, D_2, D_3, ...` are **PAIRWISE DISJOINT**! -/
theorem disjoint_ball_val_eq {M : Type*} [Field M] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation M Γ₀) {t : M} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    {j : ℕ} {y : M} (hy : v (y - t ^ j) ≤ v t ^ (j + 1)) :
    v y = v t ^ j := by
  have hlt : v (y - t ^ j) < v (t ^ j) := by
    rw [Valuation.map_pow]
    calc v (y - t ^ j) ≤ v t ^ (j + 1) := hy
      _ = v t ^ j * v t := by rw [pow_succ]
      _ < v t ^ j * 1 := mul_lt_mul_of_pos_left ht1 (pow_pos (zero_lt_iff.mpr ht0) j)
      _ = v t ^ j := mul_one _
  have hsplit : y = t ^ j + (y - t ^ j) := by ring
  rw [hsplit, v.map_add_of_distinct_val hlt.ne', max_eq_left hlt.le, Valuation.map_pow]

theorem disjoint_ball_inj {M : Type*} [Field M] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation M Γ₀) {t : M} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    {j₁ j₂ : ℕ} {y : M}
    (h1 : v (y - t ^ j₁) ≤ v t ^ (j₁ + 1)) (h2 : v (y - t ^ j₂) ≤ v t ^ (j₂ + 1)) :
    j₁ = j₂ := by
  have heq : v t ^ j₁ = v t ^ j₂ :=
    (disjoint_ball_val_eq v ht0 ht1 h1).symm.trans (disjoint_ball_val_eq v ht0 ht1 h2)
  by_contra hne
  have hstrict : ∀ {a b : ℕ}, a < b → v t ^ b < v t ^ a := by
    intro a b hab
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hab
    rw [hk, pow_succ, pow_add, mul_assoc]
    have hlt1 : v t ^ k * v t < 1 := by
      calc v t ^ k * v t ≤ 1 * v t := mul_le_mul_of_nonneg_right (pow_le_one' ht1.le k) zero_le
        _ = v t := one_mul _
        _ < 1 := ht1
    calc v t ^ a * (v t ^ k * v t) < v t ^ a * 1 :=
          mul_lt_mul_of_pos_left hlt1 (pow_pos (zero_lt_iff.mpr ht0) a)
      _ = v t ^ a := mul_one _
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (hstrict hlt).ne' heq
  · exact (hstrict hgt).ne heq

/-- Helper builders for disjoint-ball quantifier compression. -/
private noncomputable def dbY0Poly (r m d : ℕ) : MvPolynomial (Fin (r + (m + 1)) ⊕ Fin d) (Polynomial ℤ) :=
  MvPolynomial.X (Sum.inl (Fin.natAdd r 0))

private noncomputable def dbTPowPoly (r m d k : ℕ) : MvPolynomial (Fin (r + (m + 1)) ⊕ Fin d) (Polynomial ℤ) :=
  MvPolynomial.C (Polynomial.X ^ k)

private noncomputable def dbInBall (r m d j : ℕ) : ValQFFormula (r + (m + 1)) d :=
  ValQFFormula.valLe (dbY0Poly r m d - dbTPowPoly r m d j) (dbTPowPoly r m d (j + 1))

private noncomputable def dbNeCenter (r m d j : ℕ) : ValQFFormula (r + (m + 1)) d :=
  (ValQFFormula.eq (dbY0Poly r m d - dbTPowPoly r m d j)).not

private noncomputable def dbGuardPair {r m d : ℕ} (idx : ℕ)
    (φ : ValQFFormula (r + (m + 1)) d) : ValQFFormula (r + (m + 1)) d :=
  (ValQFFormula.imp (dbInBall r m d (2 * idx + 1))
    (substFracY0 (dbY0Poly r m d - dbTPowPoly r m d (2 * idx + 1))
      (dbTPowPoly r m d (2 * idx + 2)) φ)).and
  (ValQFFormula.imp ((dbInBall r m d (2 * idx + 2)).and (dbNeCenter r m d (2 * idx + 2)))
    (substFracY0 (dbTPowPoly r m d (2 * idx + 3))
      (dbY0Poly r m d - dbTPowPoly r m d (2 * idx + 2)) φ))

private noncomputable def dbBuildConj {r m d : ℕ} (start : ℕ) :
    List (ValQFFormula (r + (m + 1)) d) → ValQFFormula (r + (m + 1)) d
  | [] => ValQFFormula.top
  | φ :: rest => (dbGuardPair start φ).and (dbBuildConj (start + 1) rest)

private theorem eval_dbBuildConj {M : Type*} [Field M] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation M Γ₀) (t : M) {r m d : ℕ}
    (z : Fin r → M) (y : Fin (m + 1) → M) (x : Fin d → M)
    (start : ℕ) (rest : List (ValQFFormula (r + (m + 1)) d)) :
    (dbBuildConj start rest).eval v t (Fin.append z y) x ↔
      ∀ (k : Fin rest.length),
        (dbGuardPair (start + k.1) (rest.get k)).eval v t (Fin.append z y) x := by
  induction rest generalizing start with
  | nil =>
    simp [dbBuildConj]
  | cons φ tl ih =>
    simp only [dbBuildConj, ValQFFormula.eval_and, ih (start + 1)]
    constructor
    · rintro ⟨hhead, htail⟩ k
      refine Fin.cases ?_ (fun k' => ?_) k
      · exact hhead
      · have h1 := htail k'
        have heq : start + (k'.succ).1 = start + 1 + k'.1 := by
          rw [Fin.val_succ]; omega
        rw [heq]
        exact h1
    · intro hall
      refine ⟨hall 0, fun k' => ?_⟩
      have h1 := hall k'.succ
      have heq : start + (k'.succ).1 = start + 1 + k'.1 := by
        rw [Fin.val_succ]; omega
      rw [← heq]
      exact h1

/-- **Valued-Field Disjoint-Ball Quantifier Compression (`m ≥ 1`, FIXED `m` AND FIXED `d`!):**
In EVERY valued field `(M, v, t)` with `0 < v(t) < 1` (zero Henselianity, zero characteristic
assumption!), ANY finite list `l` of `ValQFFormula (r + (m + 1)) d` formulas compresses into a
**SINGLE** `ValQFFormula (r + (m + 1)) d` formula `Φ` with **ZERO** increase in `m + 1` or `d`:
$$\Big(\forall \varphi \in l,\; \forall \bar y \in M^{m+1},\; \exists \bar x \in M^d,\; \varphi(\bar z, \bar y, \bar x)\Big)
  \;\Longleftrightarrow\;
  \Big(\forall \bar y \in M^{m+1},\; \exists \bar x \in M^d,\; \Phi(\bar z, \bar y, \bar x)\Big).$$ -/
theorem forall_exists_conj_compress {r m d : ℕ} (l : List (ValQFFormula (r + (m + 1)) d)) :
    ∃ Φ : ValQFFormula (r + (m + 1)) d,
      ∀ {M : Type u} [Field M] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
        (v : Valuation M Γ₀) (t : M), v t ≠ 0 → v t < 1 →
        ∀ z : Fin r → M,
          (∀ φ ∈ l, ∀ y : Fin (m + 1) → M, ∃ x : Fin d → M, φ.eval v t (Fin.append z y) x) ↔
          (∀ y : Fin (m + 1) → M, ∃ x : Fin d → M, Φ.eval v t (Fin.append z y) x) := by
  refine ⟨dbBuildConj 0 l, fun {M} _ {Γ₀} _ v t ht0 ht1 z => ?_⟩
  have heval_y0 : ∀ (y : Fin (m + 1) → M) (x : Fin d → M),
      ValQFFormula.evalPoly t (Fin.append z y) x (dbY0Poly r m d) = y 0 := fun y x => by
    simp [ValQFFormula.evalPoly, dbY0Poly]
  have heval_tPow : ∀ (y : Fin (m + 1) → M) (x : Fin d → M) (k : ℕ),
      ValQFFormula.evalPoly t (Fin.append z y) x (dbTPowPoly r m d k) = t ^ k := fun y x k => by
    simp [ValQFFormula.evalPoly, dbTPowPoly]
  have heval_sub : ∀ (y : Fin (m + 1) → M) (x : Fin d → M) (k : ℕ),
      ValQFFormula.evalPoly t (Fin.append z y) x (dbY0Poly r m d - dbTPowPoly r m d k) = y 0 - t ^ k := by
    intro y x k
    change MvPolynomial.eval₂ _ _ (dbY0Poly r m d - dbTPowPoly r m d k) = y 0 - t ^ k
    rw [MvPolynomial.eval₂_sub]
    exact congrArg₂ (· - ·) (heval_y0 y x) (heval_tPow y x k)
  have heval_inBall : ∀ (y : Fin (m + 1) → M) (x : Fin d → M) (j : ℕ),
      (dbInBall r m d j).eval v t (Fin.append z y) x ↔ v (y 0 - t ^ j) ≤ v t ^ (j + 1) := by
    intro y x j
    change v (ValQFFormula.evalPoly t (Fin.append z y) x (dbY0Poly r m d - dbTPowPoly r m d j)) ≤
      v (ValQFFormula.evalPoly t (Fin.append z y) x (dbTPowPoly r m d (j + 1))) ↔ _
    rw [heval_sub, heval_tPow, Valuation.map_pow]
  have heval_neCenter : ∀ (y : Fin (m + 1) → M) (x : Fin d → M) (j : ℕ),
      (dbNeCenter r m d j).eval v t (Fin.append z y) x ↔ y 0 - t ^ j ≠ 0 := by
    intro y x j
    change ¬ (ValQFFormula.evalPoly t (Fin.append z y) x (dbY0Poly r m d - dbTPowPoly r m d j) = 0) ↔ _
    rw [heval_sub]
  have ht_ne : t ≠ 0 := (Valuation.ne_zero_iff v).mp ht0
  constructor
  · intro hall y
    by_cases hA : ∃ k : Fin l.length, v (y 0 - t ^ (2 * k.1 + 1)) ≤ v t ^ (2 * k.1 + 2)
    · obtain ⟨k₀, hk₀⟩ := hA
      let u : M := (y 0 - t ^ (2 * k₀.1 + 1)) / t ^ (2 * k₀.1 + 2)
      obtain ⟨x, hx⟩ := hall (l.get k₀) (List.get_mem l k₀) (Function.update y 0 u)
      refine ⟨x, (eval_dbBuildConj v t z y x 0 l).mpr fun k => ?_⟩
      simp only [zero_add, dbGuardPair, ValQFFormula.eval_and]
      constructor
      · intro hIn
        rw [heval_inBall] at hIn
        have hidx_eq : 2 * k.1 + 1 = 2 * k₀.1 + 1 := disjoint_ball_inj v ht0 ht1 hIn hk₀
        have hk_eq : k = k₀ := Fin.ext (by omega)
        subst hk_eq
        have hden_ne : ValQFFormula.evalPoly t (Fin.append z y) x (dbTPowPoly r m d (2 * k.1 + 2)) ≠ 0 := by
          rw [heval_tPow]; exact pow_ne_zero _ ht_ne
        rw [eval_substFracY0 v t z y x _ _ hden_ne, heval_sub, heval_tPow]
        exact hx
      · intro hIn
        rw [ValQFFormula.eval_and, heval_inBall] at hIn
        have hidx_eq : 2 * k.1 + 2 = 2 * k₀.1 + 1 := disjoint_ball_inj v ht0 ht1 hIn.1 hk₀
        omega
    · by_cases hB : ∃ k : Fin l.length,
          v (y 0 - t ^ (2 * k.1 + 2)) ≤ v t ^ (2 * k.1 + 3) ∧ y 0 - t ^ (2 * k.1 + 2) ≠ 0
      · obtain ⟨k₀, hk₀_ball, hk₀_ne⟩ := hB
        let u : M := t ^ (2 * k₀.1 + 3) / (y 0 - t ^ (2 * k₀.1 + 2))
        obtain ⟨x, hx⟩ := hall (l.get k₀) (List.get_mem l k₀) (Function.update y 0 u)
        refine ⟨x, (eval_dbBuildConj v t z y x 0 l).mpr fun k => ?_⟩
        simp only [zero_add, dbGuardPair, ValQFFormula.eval_and]
        constructor
        · intro hIn
          rw [heval_inBall] at hIn
          exact False.elim (hA ⟨k, hIn⟩)
        · intro hIn
          rw [ValQFFormula.eval_and, heval_inBall, heval_neCenter] at hIn
          have hidx_eq : 2 * k.1 + 2 = 2 * k₀.1 + 2 := disjoint_ball_inj v ht0 ht1 hIn.1 hk₀_ball
          have hk_eq : k = k₀ := Fin.ext (by omega)
          subst hk_eq
          have hden_ne : ValQFFormula.evalPoly t (Fin.append z y) x (dbY0Poly r m d - dbTPowPoly r m d (2 * k.1 + 2)) ≠ 0 := by
            rw [heval_sub]; exact hk₀_ne
          rw [eval_substFracY0 v t z y x _ _ hden_ne, heval_tPow, heval_sub]
          exact hx
      · refine ⟨fun _ => 0, (eval_dbBuildConj v t z y (fun _ => 0) 0 l).mpr fun k => ?_⟩
        simp only [zero_add, dbGuardPair, ValQFFormula.eval_and]
        refine ⟨fun hIn => ?_, fun hIn => ?_⟩
        · rw [heval_inBall] at hIn
          exact False.elim (hA ⟨k, hIn⟩)
        · rw [ValQFFormula.eval_and, heval_inBall, heval_neCenter] at hIn
          exact False.elim (hB ⟨k, hIn⟩)
  · intro hall φ hφ y
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hφ
    rcases le_or_gt (v (y 0)) 1 with hle | hgt
    · let y0' : M := t ^ (2 * k.1 + 1) + t ^ (2 * k.1 + 2) * y 0
      let y' : Fin (m + 1) → M := Function.update y 0 y0'
      obtain ⟨x, hx⟩ := hall y'
      have hpair := ((eval_dbBuildConj v t z y' x 0 l).mp hx k)
      simp only [zero_add, dbGuardPair, ValQFFormula.eval_and] at hpair
      have hIn : (dbInBall r m d (2 * k.1 + 1)).eval v t (Fin.append z y') x := by
        rw [heval_inBall]
        have hy'0 : y' 0 = y0' := Function.update_self 0 y0' y
        rw [hy'0]
        have hsub : y0' - t ^ (2 * k.1 + 1) = t ^ (2 * k.1 + 2) * y 0 := by simp [y0']
        rw [hsub, Valuation.map_mul, Valuation.map_pow]
        simpa using mul_le_mul_of_nonneg_left hle (zero_le : (0 : Γ₀) ≤ v t ^ (2 * k.1 + 2))
      have hres := hpair.1 hIn
      have hden_ne : ValQFFormula.evalPoly t (Fin.append z y') x (dbTPowPoly r m d (2 * k.1 + 2)) ≠ 0 := by
        rw [heval_tPow]; exact pow_ne_zero _ ht_ne
      rw [eval_substFracY0 v t z y' x _ _ hden_ne, heval_sub, heval_tPow] at hres
      have hrec : (y' 0 - t ^ (2 * k.1 + 1)) / t ^ (2 * k.1 + 2) = y 0 := by
        have hy'0 : y' 0 = y0' := Function.update_self 0 y0' y
        rw [hy'0]
        have hsub : y0' - t ^ (2 * k.1 + 1) = t ^ (2 * k.1 + 2) * y 0 := by simp [y0']
        rw [hsub, mul_div_cancel_left₀ _ (pow_ne_zero _ ht_ne)]
      rw [hrec] at hres
      have hy_upd : Function.update y' 0 (y 0) = y := by
        ext i
        by_cases hi : i = 0
        · subst hi; simp
        · simp [y', hi]
      rw [hy_upd] at hres
      exact ⟨x, hres⟩
    · have hy0_ne : y 0 ≠ 0 := fun h0 => by
        rw [h0, Valuation.map_zero] at hgt
        exact not_lt_of_ge (zero_le : (0 : Γ₀) ≤ 1) hgt
      let y0' : M := t ^ (2 * k.1 + 2) + t ^ (2 * k.1 + 3) / y 0
      let y' : Fin (m + 1) → M := Function.update y 0 y0'
      obtain ⟨x, hx⟩ := hall y'
      have hpair := ((eval_dbBuildConj v t z y' x 0 l).mp hx k)
      simp only [zero_add, dbGuardPair, ValQFFormula.eval_and] at hpair
      have hsub_eq : y' 0 - t ^ (2 * k.1 + 2) = t ^ (2 * k.1 + 3) / y 0 := by
        have hy'0 : y' 0 = y0' := Function.update_self 0 y0' y
        rw [hy'0]; simp [y0']
      have hsub_ne : y' 0 - t ^ (2 * k.1 + 2) ≠ 0 := by
        rw [hsub_eq]
        exact div_ne_zero (pow_ne_zero _ ht_ne) hy0_ne
      have hIn : ((dbInBall r m d (2 * k.1 + 2)).and (dbNeCenter r m d (2 * k.1 + 2))).eval v t (Fin.append z y') x := by
        rw [ValQFFormula.eval_and, heval_inBall, heval_neCenter]
        refine ⟨?_, hsub_ne⟩
        rw [hsub_eq, map_div₀, Valuation.map_pow]
        have hpos : 0 < v (y 0) := zero_lt_one.trans hgt
        have hle1 : (v (y 0))⁻¹ ≤ 1 := (inv_le_one₀ hpos).mpr hgt.le
        rw [div_eq_mul_inv]
        simpa using mul_le_mul_of_nonneg_left hle1 (zero_le : (0 : Γ₀) ≤ v t ^ (2 * k.1 + 3))
      have hres := hpair.2 hIn
      have hden_ne : ValQFFormula.evalPoly t (Fin.append z y') x (dbY0Poly r m d - dbTPowPoly r m d (2 * k.1 + 2)) ≠ 0 := by
        rw [heval_sub]; exact hsub_ne
      rw [eval_substFracY0 v t z y' x _ _ hden_ne, heval_tPow, heval_sub] at hres
      have hrec : t ^ (2 * k.1 + 3) / (y' 0 - t ^ (2 * k.1 + 2)) = y 0 := by
        rw [hsub_eq, div_div_cancel₀ (pow_ne_zero _ ht_ne)]
      rw [hrec] at hres
      have hy_upd : Function.update y' 0 (y 0) = y := by
        ext i
        by_cases hi : i = 0
        · subst hi; simp
        · simp [y', hi]
      rw [hy_upd] at hres
      exact ⟨x, hres⟩

/-- A single fixed-`(m, d)` `∀_m ∃_d` condition over parameters from `K`. -/
structure ForallMExistsDCond (K : Type u) (m d : ℕ) where
  r : ℕ
  params : Fin r → K
  formula : ValQFFormula (r + m) d

/-- Realization of a fixed-`(m, d)` `ForallMExistsDCond` under `σ : K → M`. -/
def ForallMExistsDCond.Realized {K M : Type*} [Field M] {ΓM : Type*}
    [LinearOrderedCommGroupWithZero ΓM]
    (vM : Valuation M ΓM) (tM : M) {m d : ℕ} (σ : K → M) (c : ForallMExistsDCond K m d) : Prop :=
  ∀ y : Fin m → M, ∃ x : Fin d → M, c.formula.eval vM tM (Fin.append (σ ∘ c.params) y) x

/-- **Exact Fixed-`(m + 1, d)` Downward $\Sigma_3$ Saturation Equivalence in $\mathcal{L}_{\mathrm{val}}(t)$:**
Because `forall_exists_conj_compress` compresses finite conjunctions of `∀_{m+1} ∃_d` formulas
with ZERO increase in `m + 1` or `d` (using ONLY `0 < v(t) < 1`), for EVERY fixed `m ≥ 0` and
EVERY fixed `d ≥ 0`:
$$\mathrm{Th}_{\exists\forall_{m+1}\exists_d}(K) \subseteq \mathrm{Th}_{\exists\forall_{m+1}\exists_d}(H)
  \;\Longleftrightarrow\;
  \exists \text{ valued-field embedding } \sigma : K \hookrightarrow H^*,\;
  \sigma(K) \prec^+_{\forall_{m+1}\exists_d} H^*.$$ -/
theorem sigma3_fixed_md_downward_iff_sigma_ae_upward
    {H K Hs : Type u} [Field H] [Field K] [Field Hs]
    {ΓH ΓK ΓHs : Type v}
    [LinearOrderedCommGroupWithZero ΓH]
    [LinearOrderedCommGroupWithZero ΓK]
    [LinearOrderedCommGroupWithZero ΓHs]
    (vH : Valuation H ΓH) (vK : Valuation K ΓK) (vHs : Valuation Hs ΓHs)
    (tH : H) (tK : K) (tHs : Hs)
    (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    (htHs0 : vHs tHs ≠ 0) (htHs1 : vHs tHs < 1)
    (m d : ℕ)
    (hElem : ∀ (r : ℕ) (φ : ValQFFormula (r + (m + 1)) d),
      (∃ z : Fin r → H, ∀ y : Fin (m + 1) → H, ∃ x : Fin d → H, φ.eval vH tH (Fin.append z y) x) ↔
      (∃ z : Fin r → Hs, ∀ y : Fin (m + 1) → Hs, ∃ x : Fin d → Hs, φ.eval vHs tHs (Fin.append z y) x))
    (hSat : ∀ (T : Set (ForallMExistsDCond K (m + 1) d)),
      (∀ (S : Finset (ForallMExistsDCond K (m + 1) d)), (↑S : Set _) ⊆ T →
        ∃ σ₀ : K → Hs, ∀ c ∈ S, c.Realized vHs tHs σ₀) →
      ∃ σ : K → Hs, ∀ c ∈ T, c.Realized vHs tHs σ) :
    (∀ (r : ℕ) (φ : ValQFFormula (r + (m + 1)) d),
      (∃ z : Fin r → K, ∀ y : Fin (m + 1) → K, ∃ x : Fin d → K, φ.eval vK tK (Fin.append z y) x) →
      (∃ z : Fin r → H, ∀ y : Fin (m + 1) → H, ∃ x : Fin d → H, φ.eval vH tH (Fin.append z y) x))
    ↔
    (∃ σ : K →+* Hs, σ tK = tHs ∧
      (∀ a : K, vHs (σ a) ≤ 1 ↔ vK a ≤ 1) ∧
      (∀ (r : ℕ) (φ : ValQFFormula (r + (m + 1)) d) (a : Fin r → K),
        (∀ y : Fin (m + 1) → K, ∃ x : Fin d → K, φ.eval vK tK (Fin.append a y) x) →
        (∀ y : Fin (m + 1) → Hs, ∃ x : Fin d → Hs, φ.eval vHs tHs (Fin.append (σ ∘ a) y) x))) := by
  classical
  constructor
  · intro hDown
    let T : Set (ForallMExistsDCond K (m + 1) d) := { c | c.Realized vK tK id }
    have hFinSat : ∀ (S : Finset (ForallMExistsDCond K (m + 1) d)), (↑S : Set _) ⊆ T →
        ∃ σ₀ : K → Hs, ∀ c ∈ S, c.Realized vHs tHs σ₀ := by
      intro S hST
      let L : List (ForallMExistsDCond K (m + 1) d) := S.toList
      have hLT : ∀ c ∈ L, c.Realized vK tK id := fun c hc => hST (Finset.mem_toList.mp hc)
      let paramFinset : Finset K := S.biUnion fun c => Finset.univ.image c.params
      let M : ℕ := paramFinset.card
      let e : Fin M ≃ paramFinset := (Fintype.equivFinOfCardEq (Fintype.card_coe paramFinset)).symm
      let Z : Fin M → K := fun i => (e i).1
      have hidx : ∀ c ∈ S, ∀ i : Fin c.r, ∃ j : Fin M, Z j = c.params i := by
        intro c hc i
        have hmem : c.params i ∈ paramFinset :=
          Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        exact ⟨e.symm ⟨c.params i, hmem⟩, by simp [Z]⟩
      let idxOf (c : ForallMExistsDCond K (m + 1) d) (hc : c ∈ S) (i : Fin c.r) : Fin M :=
        Classical.choose (hidx c hc i)
      have hidxOf : ∀ c (hc : c ∈ S) i, Z (idxOf c hc i) = c.params i :=
        fun c hc i => Classical.choose_spec (hidx c hc i)
      let reindexCond (c : ForallMExistsDCond K (m + 1) d) (hc : c ∈ S) :
          ValQFFormula (M + (m + 1)) d :=
        c.formula.reindexY
          (Fin.addCases (fun i => Fin.castAdd (m + 1) (idxOf c hc i)) (fun j => Fin.natAdd M j))
      let fList : List (ValQFFormula (M + (m + 1)) d) :=
        L.attach.map fun ⟨c, hc⟩ => reindexCond c (Finset.mem_toList.mp hc)
      obtain ⟨Φ, hΦ⟩ := forall_exists_conj_compress.{u, v} fList
      have hreind_eval : ∀ {F : Type u} [Field F] {ΓF : Type v} [LinearOrderedCommGroupWithZero ΓF]
          (vF : Valuation F ΓF) (tF : F) (zF : Fin M → F) (y : Fin (m + 1) → F) (x : Fin d → F)
          (c : ForallMExistsDCond K (m + 1) d) (hc : c ∈ S),
          (reindexCond c hc).eval vF tF (Fin.append zF y) x ↔
            c.formula.eval vF tF (Fin.append (zF ∘ idxOf c hc) y) x := by
        intro F _ ΓF _ vF tF zF y x c hc
        dsimp only [reindexCond]
        rw [ValQFFormula.eval_reindexY]
        have hcomp : Fin.append zF y ∘
            Fin.addCases (fun i => Fin.castAdd (m + 1) (idxOf c hc i)) (fun j => Fin.natAdd M j) =
            Fin.append (zF ∘ idxOf c hc) y := by
          ext k
          refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp
        rw [hcomp]
      have hK_sat : ∃ z : Fin M → K, ∀ y : Fin (m + 1) → K, ∃ x : Fin d → K,
          Φ.eval vK tK (Fin.append z y) x := by
        refine ⟨Z, (hΦ vK tK htK0 htK1 Z).mp ?_⟩
        intro ψ hψ y
        obtain ⟨⟨c, hcL⟩, _, rfl⟩ := List.mem_map.mp hψ
        have hcomp : Z ∘ idxOf c (Finset.mem_toList.mp hcL) = id ∘ c.params := by
          ext i; exact hidxOf c (Finset.mem_toList.mp hcL) i
        obtain ⟨x, hx⟩ := hLT c hcL y
        refine ⟨x, (hreind_eval vK tK Z y x c (Finset.mem_toList.mp hcL)).mpr ?_⟩
        rwa [hcomp]
      obtain ⟨zHs, hzHs⟩ := (hElem M Φ).mp (hDown M Φ hK_sat)
      have hHs_list := (hΦ vHs tHs htHs0 htHs1 zHs).mpr hzHs
      let σ₀ : K → Hs := fun a =>
        if ha : a ∈ paramFinset then zHs (e.symm ⟨a, ha⟩) else 0
      refine ⟨σ₀, fun c hc y => ?_⟩
      have hmem_f : reindexCond c hc ∈ fList :=
        List.mem_map.mpr ⟨⟨c, Finset.mem_toList.mpr hc⟩, List.mem_attach _ _, rfl⟩
      obtain ⟨x, hx⟩ := hHs_list (reindexCond c hc) hmem_f y
      have hx' := (hreind_eval vHs tHs zHs y x c hc).mp hx
      have hcomp : σ₀ ∘ c.params = zHs ∘ idxOf c hc := by
        ext i
        have hmem : c.params i ∈ paramFinset :=
          Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        have hidx_eq : idxOf c hc i = e.symm ⟨c.params i, hmem⟩ := by
          apply e.injective; apply Subtype.ext; simpa [Z] using hidxOf c hc i
        simp only [Function.comp_apply, σ₀, hmem, ↓reduceDIte, hidx_eq]
      rw [hcomp]
      exact ⟨x, hx'⟩
    obtain ⟨σ_fun, hσ_real⟩ := hSat T hFinSat
    have hreal_all : ∀ (r : ℕ) (a : Fin r → K) (φ : ValQFFormula (r + (m + 1)) d),
        (∀ y : Fin (m + 1) → K, ∃ x : Fin d → K, φ.eval vK tK (Fin.append a y) x) →
        (∀ y : Fin (m + 1) → Hs, ∃ x : Fin d → Hs, φ.eval vHs tHs (Fin.append (σ_fun ∘ a) y) x) :=
      fun r a φ hK => hσ_real ⟨r, a, φ⟩ hK
    obtain ⟨σ, hσ_eq, hσt, hσO⟩ :=
      valEmb_of_realized_qf_ae vK vHs tK tHs σ_fun hreal_all
    have hcomp_eq : ∀ {r : ℕ} (a : Fin r → K), σ ∘ a = σ_fun ∘ a := fun a => funext fun i => hσ_eq (a i)
    refine ⟨σ, hσt, hσO, fun r φ a hK => ?_⟩
    rw [hcomp_eq]
    exact hreal_all r a φ hK
  · rintro ⟨σ, _, _, hσ_ae_up⟩ r φ hK
    exact sigma3_downward_of_sigma_ae_upward vH vK vHs tH tK tHs
      (fun r' φ' => (hElem r' φ').mpr) σ hσ_ae_up φ hK

/-- **Headline Target 4A Saturation Theorem — Exact Two-Sided $\Sigma_3(m = 1, d = 1)$ Equivalence:**
Given Wave 6's unconditional one-sided `H → K` $\Sigma_3(m=1, d=1)$ transfer (from
`PosLUBarrier.exists_forall_dimOne_transfer_Lval`) and `0 < v(t) < 1` in `K` and `H*`:
$$H \equiv_{\exists\forall_1\exists_1}^{\mathcal{L}_{\mathrm{val}}(t)} K
  \;\Longleftrightarrow\;
  \exists \text{ valued-field embedding } \sigma : K \hookrightarrow H^*,\;
  \sigma(K) \prec_{\forall_1 \exists_1}^{\mathcal{L}_{\mathrm{val}}(t)} H^*,$$
with FULL TWO-SIDED `↔` on both sides (since `d = 1 ≤ m = 1`, `σ(K) ≺^+_{∀_1∃_1} H*` automatically
gives `σ(K) ≺_{∃_1} H*` and full two-sided `σ(K) ≺_{∀_1∃_1} H*`)! -/
theorem sigma3_dimOne_equiv_iff_sigma_ae_elem
    {H K Hs : Type u} [Field H] [Field K] [Field Hs]
    {ΓH ΓK ΓHs : Type v}
    [LinearOrderedCommGroupWithZero ΓH]
    [LinearOrderedCommGroupWithZero ΓK]
    [LinearOrderedCommGroupWithZero ΓHs]
    (vH : Valuation H ΓH) (vK : Valuation K ΓK) (vHs : Valuation Hs ΓHs)
    (tH : H) (tK : K) (tHs : Hs)
    (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    (htHs0 : vHs tHs ≠ 0) (htHs1 : vHs tHs < 1)
    (hUpward : ∀ (r : ℕ) (φ : ValQFFormula (r + 1) 1),
      (∃ z : Fin r → H, ∀ y : Fin 1 → H, ∃ x : Fin 1 → H, φ.eval vH tH (Fin.append z y) x) →
      (∃ z : Fin r → K, ∀ y : Fin 1 → K, ∃ x : Fin 1 → K, φ.eval vK tK (Fin.append z y) x))
    (hElem : ∀ (r : ℕ) (φ : ValQFFormula (r + 1) 1),
      (∃ z : Fin r → H, ∀ y : Fin 1 → H, ∃ x : Fin 1 → H, φ.eval vH tH (Fin.append z y) x) ↔
      (∃ z : Fin r → Hs, ∀ y : Fin 1 → Hs, ∃ x : Fin 1 → Hs, φ.eval vHs tHs (Fin.append z y) x))
    (hSat : ∀ (T : Set (ForallMExistsDCond K 1 1)),
      (∀ (S : Finset (ForallMExistsDCond K 1 1)), (↑S : Set _) ⊆ T →
        ∃ σ₀ : K → Hs, ∀ c ∈ S, c.Realized vHs tHs σ₀) →
      ∃ σ : K → Hs, ∀ c ∈ T, c.Realized vHs tHs σ) :
    (∀ (r : ℕ) (φ : ValQFFormula (r + 1) 1),
      (∃ z : Fin r → K, ∀ y : Fin 1 → K, ∃ x : Fin 1 → K, φ.eval vK tK (Fin.append z y) x) ↔
      (∃ z : Fin r → H, ∀ y : Fin 1 → H, ∃ x : Fin 1 → H, φ.eval vH tH (Fin.append z y) x))
    ↔
    (∃ σ : K →+* Hs, σ tK = tHs ∧
      (∀ a : K, vHs (σ a) ≤ 1 ↔ vK a ≤ 1) ∧
      (∀ (r : ℕ) (φ : ValQFFormula (r + 1) 1) (a : Fin r → K),
        (∀ y : Fin 1 → K, ∃ x : Fin 1 → K, φ.eval vK tK (Fin.append a y) x) ↔
        (∀ y : Fin 1 → Hs, ∃ x : Fin 1 → Hs, φ.eval vHs tHs (Fin.append (σ ∘ a) y) x))) := by
  have hbase := sigma3_fixed_md_downward_iff_sigma_ae_upward
    vH vK vHs tH tK tHs htK0 htK1 htHs0 htHs1 0 1 hElem hSat
  constructor
  · intro hEquiv
    obtain ⟨σ, hσt, hσO, hσ_up⟩ := hbase.mp (fun r φ => (hEquiv r φ).mp)
    exact ⟨σ, hσt, hσO, sigma_ae_two_sided_of_upward_le vK vHs tK tHs σ le_rfl hσ_up⟩
  · rintro ⟨σ, hσt, hσO, hσ_two⟩ r φ
    refine ⟨?_, hUpward r φ⟩
    exact hbase.mpr ⟨σ, hσt, hσO, fun r' φ' a => (hσ_two r' φ' a).mp⟩ r φ

end Sigma3Saturation

/-! ## Section 2: Target 4A — Coarse Trichotomy, Tame Puiseux Lifting & Non-Compact $\Sigma_3(1,1)$ Transfer -/

section CoarseTamePuiseuxTransfer

/-- Strict monotonicity bridge: `stdCoarsen v x < stdCoarsen v y → v x < v y`. -/
theorem val_lt_of_stdCoarsen_lt
    {M : Type*} [Field M] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation M Γ₀) {t : M} (ht0 : v t ≠ 0)
    (ht_lt : Units.mk0 (v t) ht0 < 1)
    (hγ_max : ∀ γ : ValGroup Γ₀, γ < 1 → γ ≤ Units.mk0 (v t) ht0)
    {x y : M}
    (hlt : stdCoarsen v ht0 ht_lt hγ_max x < stdCoarsen v ht0 ht_lt hγ_max y) :
    v x < v y := by
  by_contra hnot
  push Not at hnot
  have hle : stdCoarsen v ht0 ht_lt hγ_max y ≤ stdCoarsen v ht0 ht_lt hγ_max x :=
    coarseValMap_mono _ (zpowers_uniformizer_convex ht_lt hγ_max) hnot
  exact not_lt_of_ge hle hlt

/-- **Exact Fine-Valuation Stability under Infinitesimal Perturbation:**
If `w(a) = 1` (e.g., `a ∈ σ(K)^\times`) and `w(δ) < 1` (`δ ∈ 𝔪_w`), then `v(a + δ) = v(a)`. -/
theorem val_add_eq_of_stdCoarsen_lt_one
    {M : Type*} [Field M] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation M Γ₀) {t : M} (ht0 : v t ≠ 0)
    (ht_lt : Units.mk0 (v t) ht0 < 1)
    (hγ_max : ∀ γ : ValGroup Γ₀, γ < 1 → γ ≤ Units.mk0 (v t) ht0)
    {a δ : M}
    (ha : stdCoarsen v ht0 ht_lt hγ_max a = 1)
    (hδ : stdCoarsen v ht0 ht_lt hγ_max δ < 1) :
    v (a + δ) = v a := by
  have hlt : v δ < v a :=
    val_lt_of_stdCoarsen_lt v ht0 ht_lt hγ_max (hδ.trans_eq ha.symm)
  rw [v.map_add_of_distinct_val hlt.ne', max_eq_left hlt.le]

/-- **Coarse Element Trichotomy for Every `y ∈ H*`:**
Relative to a coefficient field `σ(K) ⊆ O_w` surjecting onto `k_w(M)`, EVERY `y : M` is either:
1. Standard (`y = σ c`), OR
2. Type I (`y = σ c + ε` with `0 < w(ε) < 1`), OR
3. Type II (`y = ε⁻¹` with `0 < w(ε) < 1`, i.e., nonstandard infinite pole). -/
theorem coarse_elem_trichotomy
    {K M : Type*} [Field K] [Field M] {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation M Γw) (σ : K →+* M)
    (hres : ∀ a : M, w a ≤ 1 → ∃ c : K, w (a - σ c) < 1)
    (y : M) :
    (∃ c : K, y = σ c) ∨
    (∃ c : K, ∃ ε : M, w ε ≠ 0 ∧ w ε < 1 ∧ y = σ c + ε) ∨
    (∃ ε : M, w ε ≠ 0 ∧ w ε < 1 ∧ y = ε⁻¹) := by
  rcases le_or_gt (w y) 1 with hle | hgt
  · obtain ⟨c, hc⟩ := hres y hle
    by_cases h0 : y - σ c = 0
    · exact Or.inl ⟨c, sub_eq_zero.mp h0⟩
    · refine Or.inr (Or.inl ⟨c, y - σ c, (Valuation.ne_zero_iff w).mpr h0, hc, ?_⟩)
      ring
  · have hy0 : y ≠ 0 := fun h0 => by
      rw [h0, Valuation.map_zero] at hgt
      exact not_lt_of_ge (zero_le : (0 : Γw) ≤ 1) hgt
    refine Or.inr (Or.inr ⟨y⁻¹, ?_, ?_, (inv_inv y).symm⟩)
    · exact (Valuation.ne_zero_iff w).mpr (inv_ne_zero hy0)
    · rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt

/-- **Exact Fine Valuation of a Polynomial Evaluated at an Infinitesimal `ε ∈ 𝔪_w \ {0}`:**
For ANY nonzero `f : Polynomial K₀` with trailing degree `k = f.natTrailingDegree` and ANY
`ε : M` with `0 < w(ε) < 1` (`w = stdCoarsen vM`, trivial on `σ(K₀)`):
$$v_M(f(\varepsilon)) = v_M(\sigma(f.\mathrm{coeff}\, k)) \cdot v_M(\varepsilon)^k.$$ -/
theorem val_poly_infinitesimal_eq_trailing
    {K₀ M : Type*} [Field K₀] [Field M] {ΓM : Type*} [LinearOrderedCommGroupWithZero ΓM]
    (vM : Valuation M ΓM) {tM : M} (htM0 : vM tM ≠ 0)
    (htM_lt : Units.mk0 (vM tM) htM0 < 1)
    (hγ_max : ∀ γ : ValGroup ΓM, γ < 1 → γ ≤ Units.mk0 (vM tM) htM0)
    (σ : K₀ →+* M)
    (htriv : ∀ c : K₀, c ≠ 0 → stdCoarsen vM htM0 htM_lt hγ_max (σ c) = 1)
    {ε : M}
    (hε0 : stdCoarsen vM htM0 htM_lt hγ_max ε ≠ 0)
    (hε1 : stdCoarsen vM htM0 htM_lt hγ_max ε < 1)
    {f : Polynomial K₀} (hf : f ≠ 0) :
    vM (Polynomial.eval₂ σ ε f) =
      vM (σ (f.coeff f.natTrailingDegree)) * vM ε ^ f.natTrailingDegree := by
  let w := stdCoarsen vM htM0 htM_lt hγ_max
  let k := f.natTrailingDegree
  have hk_ne : f.coeff k ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hf
  have hsplit : Polynomial.eval₂ σ ε f =
      σ (f.coeff k) * ε ^ k + ∑ i ∈ f.support.erase k, σ (f.coeff i) * ε ^ i := by
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    exact (Finset.add_sum_erase _ _ (Polynomial.mem_support_iff.mpr hk_ne)).symm
  have hw_lead : w (σ (f.coeff k) * ε ^ k) = w ε ^ k := by
    rw [Valuation.map_mul, Valuation.map_pow, htriv _ hk_ne, one_mul]
  have hw_rest : w (∑ i ∈ f.support.erase k, σ (f.coeff i) * ε ^ i) < w (σ (f.coeff k) * ε ^ k) := by
    rw [hw_lead]
    have hpos : 0 < w ε ^ k := pow_pos (zero_lt_iff.mpr hε0) k
    have hsum_lt : ∀ (s : Finset ℕ),
        (∀ i ∈ s, w (σ (f.coeff i) * ε ^ i) < w ε ^ k) →
        w (∑ i ∈ s, σ (f.coeff i) * ε ^ i) < w ε ^ k := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simpa using hpos
      | insert a s ha ih =>
        intro hall
        rw [Finset.sum_insert ha]
        exact (w.map_add _ _).trans_lt (max_lt
          (hall a (Finset.mem_insert_self a s))
          (ih fun i hi => hall i (Finset.mem_insert_of_mem hi)))
    refine hsum_lt _ fun i hi => ?_
    have hi_ne : i ≠ k := (Finset.mem_erase.mp hi).1
    have hi_mem : i ∈ f.support := Finset.mem_of_mem_erase hi
    have hi_coeff : f.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi_mem
    have hki : k < i := lt_of_le_of_ne (Polynomial.natTrailingDegree_le_of_ne_zero hi_coeff) hi_ne.symm
    rw [Valuation.map_mul, Valuation.map_pow, htriv _ hi_coeff, one_mul]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hki
    rw [hd, pow_succ, pow_add, mul_assoc]
    have hlt1 : w ε ^ d * w ε < 1 := by
      calc w ε ^ d * w ε ≤ 1 * w ε := mul_le_mul_of_nonneg_right (pow_le_one' hε1.le d) zero_le
        _ = w ε := one_mul _
        _ < 1 := hε1
    calc w ε ^ k * (w ε ^ d * w ε) < w ε ^ k * 1 := mul_lt_mul_of_pos_left hlt1 hpos
      _ = w ε ^ k := mul_one _
  have hv_lt : vM (∑ i ∈ f.support.erase k, σ (f.coeff i) * ε ^ i) < vM (σ (f.coeff k) * ε ^ k) :=
    val_lt_of_stdCoarsen_lt vM htM0 htM_lt hγ_max hw_rest
  rw [hsplit, vM.map_add_of_distinct_val hv_lt.ne', max_eq_left hv_lt.le,
    Valuation.map_mul, Valuation.map_pow]

/-- **Tame $n$-th Root Decomposition in Any $\mathbb{Z}$-Group Henselian Valued Field (`p ∤ n`):**
For every `n ≥ 1` with `¬ p ∣ n` and every nonzero `ε : M`, there exist `r : Fin n`, a nonzero
residue unit `u : ZMod p`, and `π : M^\times` such that:
$$\varepsilon = \mathrm{liftZMod}\, M\, p\, u \cdot t^{(r : \mathbb{N})} \cdot \pi^n.$$
Moreover, under `stdCoarsen`, `w(ε) < 1 → 0 < w(π) < 1`! -/
theorem exists_tame_root_decomp_of_zgroup
    {M : Type*} [Field M] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation M Γ₀) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP M p]
    {t : M} (ht0 : v t ≠ 0)
    (hres : ∀ x : M, v x ≤ 1 → ∃ c : ZMod p, v (x - liftZMod M p c) < 1)
    {n : ℕ} (hn_pos : 0 < n) (hndvd : ¬ p ∣ n)
    (hz : ∀ x : M, x ≠ 0 → ∃ (r : Fin n) (y : M), y ≠ 0 ∧ v x = v t ^ (r : ℕ) * v y ^ n)
    {ε : M} (hε : ε ≠ 0) :
    ∃ (r : Fin n) (u : ZMod p) (π : M),
      u ≠ 0 ∧ π ≠ 0 ∧ ε = liftZMod M p u * t ^ (r : ℕ) * π ^ n := by
  obtain ⟨r, y, hy0, hvy⟩ := hz ε hε
  have ht_ne : t ≠ 0 := (Valuation.ne_zero_iff v).mp ht0
  have hden_ne : t ^ (r : ℕ) * y ^ n ≠ 0 := mul_ne_zero (pow_ne_zero _ ht_ne) (pow_ne_zero _ hy0)
  let q : M := ε / (t ^ (r : ℕ) * y ^ n)
  have hvq : v q = 1 := by
    rw [map_div₀, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hvy]
    exact div_self (mul_ne_zero (pow_ne_zero _ ht0) (pow_ne_zero _ ((Valuation.ne_zero_iff v).mpr hy0)))
  obtain ⟨u, hu_lt⟩ := hres q hvq.le
  have hu0 : u ≠ 0 := by
    intro h0; subst h0
    rw [map_zero, sub_zero, hvq] at hu_lt
    exact lt_irrefl 1 hu_lt
  have hvu : v (liftZMod M p u) = 1 := val_liftZMod_eq_one_of_ne_zero v p hu0
  have hlu_ne : liftZMod M p u ≠ 0 := (Valuation.ne_zero_iff v).mp (by rw [hvu]; exact one_ne_zero)
  let m : M := (q - liftZMod M p u) / liftZMod M p u
  have hvm : v m < 1 := by
    rw [map_div₀, hvu, div_one]
    exact hu_lt
  obtain ⟨μ, ⟨hμ_pow, _⟩, _⟩ :=
    exists_unique_pow_eq_one_add_of_charP v p hn_pos.ne' hndvd hvm
  have hq_eq : q = liftZMod M p u * (μ : M) ^ n := by
    rw [hμ_pow]
    dsimp only [m]
    field_simp [hlu_ne]
    ring
  have hμ0 : (μ : M) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hn_pos.ne', mul_zero] at hq_eq
    have h1 : v q = 0 := by rw [hq_eq, Valuation.map_zero]
    rw [hvq] at h1
    exact one_ne_zero h1
  refine ⟨r, u, y * (μ : M), hu0, mul_ne_zero hy0 hμ0, ?_⟩
  have hε_eq : ε = q * (t ^ (r : ℕ) * y ^ n) := (div_mul_cancel₀ ε hden_ne).symm
  rw [hε_eq, hq_eq, mul_pow]
  ring

theorem tame_root_coarse_lt_one
    {M : Type*} [Field M] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation M Γ₀) (p : ℕ) [hp : Fact p.Prime] [CharP M p]
    {t : M} (ht0 : v t ≠ 0) (ht_lt : Units.mk0 (v t) ht0 < 1)
    (hγ_max : ∀ γ : ValGroup Γ₀, γ < 1 → γ ≤ Units.mk0 (v t) ht0)
    {n : ℕ} {r : Fin n} {u : ZMod p} (hu0 : u ≠ 0)
    {ε π : M} (hπ0 : π ≠ 0)
    (heq : ε = liftZMod M p u * t ^ (r : ℕ) * π ^ n)
    (hε1 : stdCoarsen v ht0 ht_lt hγ_max ε < 1) :
    stdCoarsen v ht0 ht_lt hγ_max π ≠ 0 ∧ stdCoarsen v ht0 ht_lt hγ_max π < 1 := by
  let w := stdCoarsen v ht0 ht_lt hγ_max
  have hwu : w (liftZMod M p u) = 1 := by
    change stdCoarsen v ht0 ht_lt hγ_max (liftZMod M p u) = 1
    rw [stdCoarsen, coarsenValuation_eq_one_iff]
    have hv1 : v (liftZMod M p u) = 1 := val_liftZMod_eq_one_of_ne_zero v p hu0
    refine ⟨by rw [hv1]; exact one_ne_zero, ?_⟩
    have h1 : Units.mk0 (v (liftZMod M p u)) (by rw [hv1]; exact one_ne_zero) = 1 := Units.ext hv1
    rw [h1]
    exact (Subgroup.zpowers _).one_mem
  have hwt : w (t ^ (r : ℕ)) = 1 := by
    rw [Valuation.map_pow, stdCoarsen_uniformizer_eq_one, one_pow]
  have hwε : w ε = w π ^ n := by
    rw [heq, Valuation.map_mul, Valuation.map_mul, hwu, hwt, one_mul, one_mul, Valuation.map_pow]
  refine ⟨(Valuation.ne_zero_iff w).mpr hπ0, ?_⟩
  by_contra hge
  push Not at hge
  have h1 : 1 ≤ w π ^ n := one_le_pow₀ hge
  rw [← hwε] at h1
  exact not_lt_of_ge h1 hε1

/-- Bivariate evaluation `K₀[X][Y] →+* M` sending `(X, Y) ↦ (π, y)` along `σ : K₀ →+* M`. -/
noncomputable def bivarAlgEvalHom {K₀ M : Type*} [CommRing K₀] [CommRing M]
    (σ : K₀ →+* M) (π y : M) : Polynomial (Polynomial K₀) →+* M :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom σ π) y

/-- Helper: bivariate polynomial `Q : Polynomial (Polynomial K₀)` evaluated at `(π, y)` viewed as a
univariate polynomial over `ValRing w` when `w` is trivial on `σ(K₀)` and `π ∈ ValRing w`. -/
private noncomputable def bivarToValRingPoly
    {K₀ M : Type*} [Field K₀] [Field M] {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation M Γw) (σ : K₀ →+* M)
    (htriv : ∀ c : K₀, c ≠ 0 → w (σ c) = 1)
    {π : M} (hπ : w π ≤ 1) (Q : Polynomial (Polynomial K₀)) : Polynomial (ValRing w) :=
  let σO : K₀ →+* ValRing w :=
    { toFun := fun c => ⟨σ c, by
        by_cases hc : c = 0
        · subst hc; simp
        · exact (htriv c hc).le⟩
      map_one' := Subtype.ext (map_one σ)
      map_mul' := fun a b => Subtype.ext (map_mul σ a b)
      map_zero' := Subtype.ext (map_zero σ)
      map_add' := fun a b => Subtype.ext (map_add σ a b) }
  Q.map (Polynomial.eval₂RingHom σO ⟨π, hπ⟩)

private theorem bivarToValRingPoly_eval
    {K₀ M : Type*} [Field K₀] [Field M] {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation M Γw) (σ : K₀ →+* M)
    (htriv : ∀ c : K₀, c ≠ 0 → w (σ c) = 1)
    {π : M} (hπ : w π ≤ 1) (Q : Polynomial (Polynomial K₀)) (a : ValRing w) :
    (((bivarToValRingPoly w σ htriv hπ Q).eval a : ValRing w) : M) =
      bivarAlgEvalHom σ π (a : M) Q := by
  induction Q using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ =>
    simp only [bivarToValRingPoly, Polynomial.map_add, Polynomial.eval_add, map_add] at ih₁ ih₂ ⊢
    exact congrArg₂ (· + ·) ih₁ ih₂
  | monomial j c =>
    have hcoeff : ∀ p : Polynomial K₀,
        ((Polynomial.eval₂RingHom
          ({ toFun := fun d => (⟨σ d, by
              by_cases hd : d = 0
              · subst hd; simp
              · exact (htriv d hd).le⟩ : ValRing w)
             map_one' := Subtype.ext (map_one σ)
             map_mul' := fun x y => Subtype.ext (map_mul σ x y)
             map_zero' := Subtype.ext (map_zero σ)
             map_add' := fun x y => Subtype.ext (map_add σ x y) } : K₀ →+* ValRing w)
          ⟨π, hπ⟩ p : ValRing w) : M) = Polynomial.eval₂ σ π p := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ =>
        rw [map_add, Polynomial.eval₂_add]
        exact congrArg₂ (· + ·) hp₁ hp₂
      | monomial k d =>
        simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
        rfl
    simp only [bivarToValRingPoly, bivarAlgEvalHom, Polynomial.map_monomial, Polynomial.eval_monomial,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
    change ((Polynomial.eval₂RingHom _ ⟨π, hπ⟩ c : ValRing w) : M) * (a : M) ^ j =
      Polynomial.eval₂ σ π c * (a : M) ^ j
    rw [hcoeff c]

private theorem bivarToValRingPoly_derivative
    {K₀ M : Type*} [Field K₀] [Field M] {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation M Γw) (σ : K₀ →+* M)
    (htriv : ∀ c : K₀, c ≠ 0 → w (σ c) = 1)
    {π : M} (hπ : w π ≤ 1) (Q : Polynomial (Polynomial K₀)) :
    (bivarToValRingPoly w σ htriv hπ Q).derivative =
      bivarToValRingPoly w σ htriv hπ Q.derivative := by
  simp only [bivarToValRingPoly, Polynomial.derivative_map]

/-- Truncation of a power series `α : PowerSeries K₀` at degree `< M`, as a `Polynomial K₀`. -/
noncomputable def powerSeriesTrunc {K₀ : Type*} [Semiring K₀] (α : PowerSeries K₀) (M : ℕ) :
    Polynomial K₀ :=
  ∑ i ∈ Finset.range M, Polynomial.monomial i (α.coeff i)

private theorem powerSeriesTrunc_coeff {K₀ : Type*} [Semiring K₀] (α : PowerSeries K₀) (M k : ℕ) :
    (powerSeriesTrunc α M).coeff k = if k < M then α.coeff k else 0 := by
  unfold powerSeriesTrunc
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, Polynomial.coeff_add, ih, Polynomial.coeff_monomial]
    by_cases hk : k = M
    · subst hk; simp
    · by_cases hlt : k < M
      · have hlt' : k < M + 1 := Nat.lt_succ_of_lt hlt
        simp [hlt, hlt', Ne.symm hk]
      · have hlt' : ¬ k < M + 1 := by omega
        simp [hlt, hlt', Ne.symm hk]

private theorem powerSeries_sub_trunc_coeff_zero {K₀ : Type*} [Field K₀]
    (α : PowerSeries K₀) (M k : ℕ) (hk : k < M) :
    (α - polyToPowerSeries (powerSeriesTrunc α M)).coeff k = 0 := by
  rw [map_sub]
  have h1 : (polyToPowerSeries (powerSeriesTrunc α M)).coeff k = (powerSeriesTrunc α M).coeff k := by
    have hcoeff : ∀ q : Polynomial K₀, (polyToPowerSeries q).coeff k = q.coeff k := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | monomial j c =>
        simp only [polyToPowerSeries, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
          Polynomial.coeff_monomial, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
        by_cases hjk : j = k
        · subst hjk; simp
        · simp [Ne.symm hjk]
    exact hcoeff _
  rw [h1, powerSeriesTrunc_coeff]
  simp [hk]

private theorem bivarPowerEval_sub_trunc_coeff_zero {K₀ : Type*} [Field K₀]
    (α : PowerSeries K₀) (Q : Polynomial (Polynomial K₀)) (M k : ℕ) (hk : k < M) :
    (bivarPowerEvalHom α Q).coeff k =
      (bivarPowerEvalHom (polyToPowerSeries (powerSeriesTrunc α M)) Q).coeff k := by
  let β : PowerSeries K₀ := polyToPowerSeries (powerSeriesTrunc α M)
  have hdvd : (PowerSeries.X : PowerSeries K₀) ^ M ∣ (α - β) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro d hd
    exact powerSeries_sub_trunc_coeff_zero α M d hd
  have hQdvd : (α - β) ∣ (bivarPowerEvalHom α Q - bivarPowerEvalHom β Q) := by
    let Qps : Polynomial (PowerSeries K₀) := Q.map polyToPowerSeries
    have h1 : bivarPowerEvalHom α Q = Qps.eval α := by
      simp [bivarPowerEvalHom, Qps, Polynomial.eval_map]
    have h2 : bivarPowerEvalHom β Q = Qps.eval β := by
      simp [bivarPowerEvalHom, Qps, Polynomial.eval_map]
    rw [h1, h2]
    exact Polynomial.sub_dvd_eval_sub α β Qps
  have hXdvd : (PowerSeries.X : PowerSeries K₀) ^ M ∣
      (bivarPowerEvalHom α Q - bivarPowerEvalHom β Q) := hdvd.trans hQdvd
  have hzero : (bivarPowerEvalHom α Q - bivarPowerEvalHom β Q).coeff k = 0 :=
    PowerSeries.X_pow_dvd_iff.mp hXdvd k hk
  rw [map_sub] at hzero
  exact sub_eq_zero.mp hzero

private theorem bivarPowerEval_poly_eq {K₀ : Type*} [Field K₀]
    (q : Polynomial K₀) (Q : Polynomial (Polynomial K₀)) :
    bivarPowerEvalHom (polyToPowerSeries q) Q =
      polyToPowerSeries (Polynomial.eval₂ (RingHom.id (Polynomial K₀)) q Q) := by
  induction Q using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ =>
    simp only [map_add, Polynomial.eval₂_add, ih₁, ih₂]
  | monomial j c =>
    simp only [bivarPowerEvalHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      RingHom.id_apply, map_mul, map_pow]

private theorem bivarAlgEval_poly_eq {K₀ M : Type*} [CommRing K₀] [CommRing M]
    (σ : K₀ →+* M) (π : M) (q : Polynomial K₀) (Q : Polynomial (Polynomial K₀)) :
    bivarAlgEvalHom σ π (Polynomial.eval₂ σ π q) Q =
      Polynomial.eval₂ σ π (Polynomial.eval₂ (RingHom.id (Polynomial K₀)) q Q) := by
  induction Q using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ =>
    simp only [map_add, Polynomial.eval₂_add, ih₁, ih₂]
  | monomial j c =>
    simp only [bivarAlgEvalHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      RingHom.id_apply]
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow]

/-- **Smooth Simple-Root $w$-Hensel Lifting into `(M, vM)` (`y = σ c + ε`, `w(ε) < 1`):**
For ANY smooth root `(c, x₀) ∈ K₀^2` of `P` (`P(c, x₀) = 0`, `P_Y(c, x₀) ≠ 0`), EVERY finite list
`H_list` of polynomials nonvanishing at `(c, x₀)`, and EVERY `y = σ c + ε ∈ M` with `w(ε) < 1`,
there exists `x* ∈ M` with `w(x* - σ x₀) < 1`, `P(y, x*) = 0`, and **EXACT** fine valuation match
`vM(H(y, x*)) = vM(σ(H(c, x₀)))` for all `H ∈ H_list`! -/
theorem coarse_hensel_lift_simple_root
    {K₀ M : Type*} [Field K₀] [Field M] {ΓM : Type*} [LinearOrderedCommGroupWithZero ΓM]
    (vM : Valuation M ΓM) [HenselianLocalRing (ValRing vM)]
    {tM : M} (htM0 : vM tM ≠ 0) (htM_lt : Units.mk0 (vM tM) htM0 < 1)
    (hγ_max : ∀ γ : ValGroup ΓM, γ < 1 → γ ≤ Units.mk0 (vM tM) htM0)
    (σ : K₀ →+* M)
    (htriv : ∀ c : K₀, c ≠ 0 → stdCoarsen vM htM0 htM_lt hγ_max (σ c) = 1)
    (P : Polynomial (Polynomial K₀)) (H_list : List (Polynomial (Polynomial K₀)))
    (c x₀ : K₀)
    (hP0 : bivarEvalHom c x₀ P = 0)
    (hP' : bivarEvalHom c x₀ P.derivative ≠ 0)
    (hH_ne : ∀ H ∈ H_list, bivarEvalHom c x₀ H ≠ 0)
    {y : M} (hy : stdCoarsen vM htM0 htM_lt hγ_max (y - σ c) < 1) :
    ∃ x : M,
      stdCoarsen vM htM0 htM_lt hγ_max (x - σ x₀) < 1 ∧
      bivarAlgEvalHom σ y x P = 0 ∧
      ∀ H ∈ H_list, vM (bivarAlgEvalHom σ y x H) = vM (σ (bivarEvalHom c x₀ H)) := by
  let w := stdCoarsen vM htM0 htM_lt hγ_max
  have : HenselianLocalRing (ValRing w) := henselianLocalRing_stdCoarsen vM htM0 htM_lt hγ_max
  have hw_le_K : ∀ d : K₀, w (σ d) ≤ 1 := fun d => by
    by_cases hd : d = 0
    · subst hd; simp
    · exact (htriv d hd).le
  have hwy : w y ≤ 1 := by
    have hsplit : y = σ c + (y - σ c) := by ring
    rw [hsplit]
    exact (w.map_add _ _).trans (max_le (hw_le_K c) hy.le)
  have hpow_y_lt : ∀ k : ℕ, w (y ^ k - σ c ^ k) < 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk =>
      have hsp2 : y ^ (k + 1) - σ c ^ (k + 1) =
          (y - σ c) * y ^ k + σ c * (y ^ k - σ c ^ k) := by ring
      rw [hsp2]
      refine (w.map_add _ _).trans_lt (max_lt ?_ ?_)
      · rw [Valuation.map_mul, Valuation.map_pow]
        calc w (y - σ c) * w y ^ k ≤ w (y - σ c) * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one' hwy k) zero_le
          _ = w (y - σ c) := mul_one _
          _ < 1 := hy
      · rw [Valuation.map_mul]
        calc w (σ c) * w (y ^ k - σ c ^ k) ≤ 1 * w (y ^ k - σ c ^ k) :=
              mul_le_mul_of_nonneg_right (hw_le_K c) zero_le
          _ = w (y ^ k - σ c ^ k) := one_mul _
          _ < 1 := ihk
  -- Helper: `bivarAlgEvalHom σ y x Q - σ (bivarEvalHom c x₀ Q)` has `w < 1` whenever `w (x - σ x₀) < 1`
  have hdiff_lt : ∀ (Q : Polynomial (Polynomial K₀)) (x : M), w (x - σ x₀) < 1 →
      w (bivarAlgEvalHom σ y x Q - σ (bivarEvalHom c x₀ Q)) < 1 := by
    intro Q x hx
    have hwx : w x ≤ 1 := by
      have hsplit : x = σ x₀ + (x - σ x₀) := by ring
      rw [hsplit]
      exact (w.map_add _ _).trans (max_le (hw_le_K x₀) hx.le)
    have hpow_x_lt : ∀ j : ℕ, w (x ^ j - σ x₀ ^ j) < 1 := by
      intro j
      induction j with
      | zero => simp
      | succ j ihj =>
        have hsp2 : x ^ (j + 1) - σ x₀ ^ (j + 1) =
            (x - σ x₀) * x ^ j + σ x₀ * (x ^ j - σ x₀ ^ j) := by ring
        rw [hsp2]
        refine (w.map_add _ _).trans_lt (max_lt ?_ ?_)
        · rw [Valuation.map_mul, Valuation.map_pow]
          calc w (x - σ x₀) * w x ^ j ≤ w (x - σ x₀) * 1 :=
                mul_le_mul_of_nonneg_left (pow_le_one' hwx j) zero_le
            _ = w (x - σ x₀) := mul_one _
            _ < 1 := hx
        · rw [Valuation.map_mul]
          calc w (σ x₀) * w (x ^ j - σ x₀ ^ j) ≤ 1 * w (x ^ j - σ x₀ ^ j) :=
                mul_le_mul_of_nonneg_right (hw_le_K x₀) zero_le
            _ = w (x ^ j - σ x₀ ^ j) := one_mul _
            _ < 1 := ihj
    have hpoly_diff : ∀ q : Polynomial K₀,
        w (Polynomial.eval₂ σ y q - σ (q.eval c)) < 1 := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ ih₁ ih₂ =>
        have hsp : Polynomial.eval₂ σ y (q₁ + q₂) - σ ((q₁ + q₂).eval c) =
            (Polynomial.eval₂ σ y q₁ - σ (q₁.eval c)) +
            (Polynomial.eval₂ σ y q₂ - σ (q₂.eval c)) := by
          simp only [Polynomial.eval₂_add, Polynomial.eval_add, map_add]; ring
        rw [hsp]
        exact (w.map_add _ _).trans_lt (max_lt ih₁ ih₂)
      | monomial k d =>
        simp only [Polynomial.eval₂_monomial, Polynomial.eval_monomial, map_mul, map_pow]
        have hsp : σ d * y ^ k - σ d * σ c ^ k = σ d * (y ^ k - σ c ^ k) := by ring
        rw [hsp, Valuation.map_mul]
        calc w (σ d) * w (y ^ k - σ c ^ k) ≤ 1 * w (y ^ k - σ c ^ k) :=
              mul_le_mul_of_nonneg_right (hw_le_K d) zero_le
          _ = w (y ^ k - σ c ^ k) := one_mul _
          _ < 1 := hpow_y_lt k
    induction Q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      have hsp : bivarAlgEvalHom σ y x (q₁ + q₂) - σ (bivarEvalHom c x₀ (q₁ + q₂)) =
          (bivarAlgEvalHom σ y x q₁ - σ (bivarEvalHom c x₀ q₁)) +
          (bivarAlgEvalHom σ y x q₂ - σ (bivarEvalHom c x₀ q₂)) := by
        simp only [map_add]; ring
      rw [hsp]
      exact (w.map_add _ _).trans_lt (max_lt ih₁ ih₂)
    | monomial j q =>
      simp only [bivarAlgEvalHom, bivarEvalHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
        Polynomial.coe_evalRingHom, map_mul, map_pow]
      have hsp : Polynomial.eval₂ σ y q * x ^ j - σ (q.eval c) * σ x₀ ^ j =
          (Polynomial.eval₂ σ y q - σ (q.eval c)) * x ^ j +
          σ (q.eval c) * (x ^ j - σ x₀ ^ j) := by ring
      rw [hsp]
      refine (w.map_add _ _).trans_lt (max_lt ?_ ?_)
      · rw [Valuation.map_mul, Valuation.map_pow]
        calc w (Polynomial.eval₂ σ y q - σ (q.eval c)) * w x ^ j
            ≤ w (Polynomial.eval₂ σ y q - σ (q.eval c)) * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one' hwx j) zero_le
          _ = w (Polynomial.eval₂ σ y q - σ (q.eval c)) := mul_one _
          _ < 1 := hpoly_diff q
      · rw [Valuation.map_mul]
        calc w (σ (q.eval c)) * w (x ^ j - σ x₀ ^ j)
            ≤ 1 * w (x ^ j - σ x₀ ^ j) := mul_le_mul_of_nonneg_right (hw_le_K _) zero_le
          _ = w (x ^ j - σ x₀ ^ j) := one_mul _
          _ < 1 := hpow_x_lt j
  let f : Polynomial (ValRing w) := bivarToValRingPoly w σ htriv hwy P
  let a₀ : ValRing w := ⟨σ x₀, hw_le_K x₀⟩
  have hf_a0 : w ((f.eval a₀ : ValRing w) : M) < 1 := by
    rw [bivarToValRingPoly_eval]
    have h0 := hdiff_lt P (σ x₀) (by simp)
    rwa [hP0, map_zero, sub_zero] at h0
  have hf'_a0 : w ((f.derivative.eval a₀ : ValRing w) : M) = 1 := by
    rw [bivarToValRingPoly_derivative, bivarToValRingPoly_eval]
    have hlt := hdiff_lt P.derivative (σ x₀) (by simp)
    have hw1 : w (σ (bivarEvalHom c x₀ P.derivative)) = 1 := htriv _ hP'
    have hsp : bivarAlgEvalHom σ y (σ x₀) P.derivative =
        σ (bivarEvalHom c x₀ P.derivative) +
        (bivarAlgEvalHom σ y (σ x₀) P.derivative - σ (bivarEvalHom c x₀ P.derivative)) := by ring
    rw [hsp, w.map_add_of_distinct_val (hlt.trans_eq hw1.symm).ne', max_eq_left (hlt.trans_eq hw1.symm).le, hw1]
  have hf'_ne : f.derivative.eval a₀ ≠ 0 := fun h0 => by
    have : w ((f.derivative.eval a₀ : ValRing w) : M) = 0 := by rw [h0]; simp
    rw [hf'_a0] at this
    exact one_ne_zero this
  have hlt_sq : w ((f.eval a₀ : ValRing w) : M) < w ((f.derivative.eval a₀ : ValRing w) : M) ^ 2 := by
    rw [hf'_a0, one_pow]
    exact hf_a0
  obtain ⟨a, ha_root, ha_lt, _, _⟩ := newton_hensel_lift_with_val w f a₀ hf'_ne hlt_sq
  rw [hf'_a0] at ha_lt
  refine ⟨(a : M), ha_lt, ?_, ?_⟩
  · rw [← bivarToValRingPoly_eval w σ htriv hwy P a, ha_root]
    rfl
  · intro H hH
    have hH_diff := hdiff_lt H (a : M) ha_lt
    have hH_unit : w (σ (bivarEvalHom c x₀ H)) = 1 := htriv _ (hH_ne H hH)
    have hsp : bivarAlgEvalHom σ y (a : M) H =
        σ (bivarEvalHom c x₀ H) + (bivarAlgEvalHom σ y (a : M) H - σ (bivarEvalHom c x₀ H)) := by ring
    rw [hsp]
    exact val_add_eq_of_stdCoarsen_lt_one vM htM0 htM_lt hγ_max hH_unit hH_diff

/-- **Exact Fine-Valuation $w$-Newton–Hensel Lifting of Algebraic Power Series into `(H*, vH*)`:**
Given ANY infinitesimal `π ∈ 𝔪_w(M) \ {0}`, ANY power series `α : PowerSeries K₀` solving
`P(X, α) = 0` with `P_Y(X, α) ≠ 0` (automatically satisfied for EVERY algebraic `α ∈ K₀[[X]]` over
imperfect `K₀` by `PosLUBarrier.laurentSeries_isSeparable_elem`!), and ANY finite list `H_list`
with `H(X, α) ≠ 0`:
Applying `HigherRV.newton_hensel_lift_with_val` to `(M, stdCoarsen vM)` produces an EXACT root
`x* ∈ ValRing w` solving `P(π, x*) = 0` AND matching the **EXACT FINE VALUATION** of every `H ∈ H_list`:
$$v_M(H(\pi, x^*)) = v_M(\sigma(c_H)) \cdot v_M(\pi)^{r_H},$$
where `r_H` is the leading order of `bivarPowerEvalHom α H` and `c_H ≠ 0` is its leading coefficient! -/
theorem coarse_newton_hensel_lift_powerSeries
    {K₀ M : Type u} [Field K₀] [Field M] {ΓM : Type*} [LinearOrderedCommGroupWithZero ΓM]
    (vM : Valuation M ΓM) [HenselianLocalRing (ValRing vM)]
    {tM : M} (htM0 : vM tM ≠ 0) (htM_lt : Units.mk0 (vM tM) htM0 < 1)
    (hγ_max : ∀ γ : ValGroup ΓM, γ < 1 → γ ≤ Units.mk0 (vM tM) htM0)
    (σ : K₀ →+* M)
    (htriv : ∀ c : K₀, c ≠ 0 → stdCoarsen vM htM0 htM_lt hγ_max (σ c) = 1)
    {π : M}
    (hπ0 : stdCoarsen vM htM0 htM_lt hγ_max π ≠ 0)
    (hπ1 : stdCoarsen vM htM0 htM_lt hγ_max π < 1)
    (α : PowerSeries K₀)
    (P : Polynomial (Polynomial K₀))
    (hP_zero : bivarPowerEvalHom α P = 0)
    (hP'_ne : bivarPowerEvalHom α P.derivative ≠ 0)
    (H_list : List (Polynomial (Polynomial K₀)))
    (hH_ne : ∀ H ∈ H_list, bivarPowerEvalHom α H ≠ 0) :
    ∃ x : M,
      stdCoarsen vM htM0 htM_lt hγ_max x ≤ 1 ∧
      bivarAlgEvalHom σ π x P = 0 ∧
      ∀ H ∈ H_list,
        ∃ (r : ℕ) (c : K₀),
          c ≠ 0 ∧
          (bivarPowerEvalHom α H).coeff r = c ∧
          (∀ k < r, (bivarPowerEvalHom α H).coeff k = 0) ∧
          vM (bivarAlgEvalHom σ π x H) = vM (σ c) * vM π ^ r := by
  classical
  let w := stdCoarsen vM htM0 htM_lt hγ_max
  have : HenselianLocalRing (ValRing w) := henselianLocalRing_stdCoarsen vM htM0 htM_lt hγ_max
  -- Order extraction for nonzero power series
  have hex_ord : ∀ g : PowerSeries K₀, g ≠ 0 → ∃ k : ℕ, g.coeff k ≠ 0 := by
    intro g hg
    by_contra hall
    push Not at hall
    exact hg (PowerSeries.ext fun k => by simpa using hall k)
  let psOrd (g : PowerSeries K₀) (hg : g ≠ 0) : ℕ := Nat.find (hex_ord g hg)
  have hpsOrd_ne : ∀ (g : PowerSeries K₀) (hg : g ≠ 0), g.coeff (psOrd g hg) ≠ 0 :=
    fun g hg => Nat.find_spec (hex_ord g hg)
  have hpsOrd_lt : ∀ (g : PowerSeries K₀) (hg : g ≠ 0) (k : ℕ), k < psOrd g hg → g.coeff k = 0 :=
    fun g hg k hk => not_not.mp (Nat.find_min (hex_ord g hg) hk)
  let s : ℕ := psOrd (bivarPowerEvalHom α P.derivative) hP'_ne
  let rMax : ℕ := H_list.foldr (fun H acc =>
    if h : bivarPowerEvalHom α H ≠ 0 then max (psOrd (bivarPowerEvalHom α H) h) acc else acc) 0
  have hrMax_ge : ∀ H (hH : H ∈ H_list), psOrd (bivarPowerEvalHom α H) (hH_ne H hH) ≤ rMax := by
    suffices ∀ (L : List (Polynomial (Polynomial K₀))) (hL : ∀ H ∈ L, bivarPowerEvalHom α H ≠ 0),
        ∀ H (hH : H ∈ L),
          psOrd (bivarPowerEvalHom α H) (hL H hH) ≤
            L.foldr (fun H acc => if h : bivarPowerEvalHom α H ≠ 0 then max (psOrd (bivarPowerEvalHom α H) h) acc else acc) 0 by
      exact this H_list hH_ne
    intro L
    induction L with
    | nil => intro _ _ hH; cases hH
    | cons H₀ tl ih =>
      intro hL H hH
      simp only [List.foldr_cons]
      have h0 : bivarPowerEvalHom α H₀ ≠ 0 := hL H₀ List.mem_cons_self
      split_ifs
      rcases List.mem_cons.mp hH with rfl | hmem
      · exact le_max_left _ _
      · exact (ih (fun H' hH' => hL H' (List.mem_cons_of_mem _ hH')) H hmem).trans (le_max_right _ _)
  let Mdeg : ℕ := 2 * s + rMax + 2
  let αM : Polynomial K₀ := powerSeriesTrunc α Mdeg
  let y₀ : M := Polynomial.eval₂ σ π αM
  have hwy₀ : w y₀ ≤ 1 := by
    dsimp only [y₀]
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    have hsum_le : ∀ (t : Finset ℕ), w (∑ i ∈ t, σ (αM.coeff i) * π ^ i) ≤ 1 := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha]
        refine (w.map_add _ _).trans (max_le ?_ ih)
        rw [Valuation.map_mul, Valuation.map_pow]
        have hc : w (σ (αM.coeff a)) ≤ 1 := by
          by_cases h0 : αM.coeff a = 0
          · rw [h0, map_zero, Valuation.map_zero]; exact zero_le
          · exact (htriv _ h0).le
        exact mul_le_one' hc (pow_le_one' hπ1.le a)
    exact hsum_le _
  -- Helper: evaluate `Q(π, y₀)` via the univariate polynomial `qQ := Polynomial.eval₂ id αM Q`
  have hpoly_coeff_match : ∀ (Q : Polynomial (Polynomial K₀)) (k : ℕ), k < Mdeg →
      (Polynomial.eval₂ (RingHom.id (Polynomial K₀)) αM Q).coeff k = (bivarPowerEvalHom α Q).coeff k := by
    intro Q k hk
    rw [bivarPowerEval_sub_trunc_coeff_zero α Q Mdeg k hk, bivarPowerEval_poly_eq]
    have hcoeff : ∀ q : Polynomial K₀, (polyToPowerSeries q).coeff k = q.coeff k := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | monomial j c =>
        simp only [polyToPowerSeries, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
          Polynomial.coeff_monomial, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
        by_cases hjk : j = k
        · subst hjk; simp
        · simp [Ne.symm hjk]
    exact (hcoeff _).symm
  -- Step 1: `w(P(π, y₀)) ≤ w(π)^Mdeg`
  have hw_P : w (bivarAlgEvalHom σ π y₀ P) ≤ w π ^ Mdeg := by
    rw [bivarAlgEval_poly_eq]
    set qP := Polynomial.eval₂ (RingHom.id (Polynomial K₀)) αM P
    by_cases hqP : qP = 0
    · rw [hqP, Polynomial.eval₂_zero, Valuation.map_zero]; exact zero_le
    · have htr_ge : Mdeg ≤ qP.natTrailingDegree := by
        by_contra hlt
        push Not at hlt
        have hc0 : qP.coeff qP.natTrailingDegree = 0 := by
          rw [hpoly_coeff_match P qP.natTrailingDegree hlt, hP_zero, map_zero]
        exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hqP hc0
      have hv_eq : w (Polynomial.eval₂ σ π qP) = w π ^ qP.natTrailingDegree := by
        let _ : Algebra K₀ M := σ.toAlgebra
        exact val_aeval_poly_eq_pow_trailing (K₀ := K₀) (F := M) w htriv hπ0 hπ1 hqP
      rw [hv_eq]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le htr_ge
      rw [hd, pow_add]
      simpa using mul_le_mul_of_nonneg_left (pow_le_one' hπ1.le d) (zero_le : (0 : _) ≤ w π ^ Mdeg)
  -- Step 2: For any `Q` with `g := bivarPowerEvalHom α Q ≠ 0` and `r := psOrd g hg < Mdeg`,
  --         `w(Q(π, y₀)) = w(π)^r` AND `vM(Q(π, y₀)) = vM(σ(g.coeff r)) * vM(π)^r`!
  have hQ_vals : ∀ (Q : Polynomial (Polynomial K₀)) (hg : bivarPowerEvalHom α Q ≠ 0),
      psOrd (bivarPowerEvalHom α Q) hg < Mdeg →
      w (bivarAlgEvalHom σ π y₀ Q) = w π ^ psOrd (bivarPowerEvalHom α Q) hg ∧
      vM (bivarAlgEvalHom σ π y₀ Q) =
        vM (σ ((bivarPowerEvalHom α Q).coeff (psOrd (bivarPowerEvalHom α Q) hg))) *
          vM π ^ psOrd (bivarPowerEvalHom α Q) hg := by
    intro Q hg hr_lt
    let r := psOrd (bivarPowerEvalHom α Q) hg
    let qQ := Polynomial.eval₂ (RingHom.id (Polynomial K₀)) αM Q
    have hqQ_r : qQ.coeff r ≠ 0 := by
      rw [hpoly_coeff_match Q r hr_lt]
      exact hpsOrd_ne _ hg
    have hqQ_ne : qQ ≠ 0 := fun h0 => hqQ_r (by rw [h0]; simp)
    have htr_eq : qQ.natTrailingDegree = r := by
      apply le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero hqQ_r)
      by_contra hlt
      push Not at hlt
      have hc0 : qQ.coeff qQ.natTrailingDegree = 0 := by
        rw [hpoly_coeff_match Q qQ.natTrailingDegree (hlt.trans hr_lt)]
        exact hpsOrd_lt _ hg _ hlt
      exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hqQ_ne hc0
    rw [bivarAlgEval_poly_eq]
    constructor
    · let _ : Algebra K₀ M := σ.toAlgebra
      have hw_eq : w (Polynomial.eval₂ σ π qQ) = w π ^ qQ.natTrailingDegree :=
        val_aeval_poly_eq_pow_trailing (K₀ := K₀) (F := M) w htriv hπ0 hπ1 hqQ_ne
      rw [hw_eq, htr_eq]
    · have hv_eq := val_poly_infinitesimal_eq_trailing vM htM0 htM_lt hγ_max σ htriv hπ0 hπ1 hqQ_ne
      rw [htr_eq, hpoly_coeff_match Q r hr_lt] at hv_eq
      exact hv_eq
  -- Step 3: Apply `HigherRV.newton_hensel_lift_with_val` to `f(Y) = P(π, Y)` at `a₀ = y₀`!
  have hs_lt : s < Mdeg := by omega
  have hw_P' : w (bivarAlgEvalHom σ π y₀ P.derivative) = w π ^ s := (hQ_vals P.derivative hP'_ne hs_lt).1
  let f : Polynomial (ValRing w) := bivarToValRingPoly w σ htriv hπ1.le P
  let a₀ : ValRing w := ⟨y₀, hwy₀⟩
  have hf_val : w ((f.eval a₀ : ValRing w) : M) ≤ w π ^ Mdeg := by
    rw [bivarToValRingPoly_eval]; exact hw_P
  have hf'_val : w ((f.derivative.eval a₀ : ValRing w) : M) = w π ^ s := by
    rw [bivarToValRingPoly_derivative, bivarToValRingPoly_eval]; exact hw_P'
  have hf'_ne : f.derivative.eval a₀ ≠ 0 := fun h0 => by
    have : w ((f.derivative.eval a₀ : ValRing w) : M) = 0 := by rw [h0]; simp
    rw [hf'_val] at this
    exact pow_ne_zero s hπ0 this
  have hpow_strict : ∀ {a b : ℕ}, a < b → w π ^ b < w π ^ a := by
    intro a b hab
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hab
    rw [hk, pow_succ, pow_add, mul_assoc]
    have hlt1 : w π ^ k * w π < 1 := by
      calc w π ^ k * w π ≤ 1 * w π := mul_le_mul_of_nonneg_right (pow_le_one' hπ1.le k) zero_le
        _ = w π := one_mul _
        _ < 1 := hπ1
    calc w π ^ a * (w π ^ k * w π) < w π ^ a * 1 :=
          mul_lt_mul_of_pos_left hlt1 (pow_pos (zero_lt_iff.mpr hπ0) a)
      _ = w π ^ a := mul_one _
  have hlt_sq : w ((f.eval a₀ : ValRing w) : M) < w ((f.derivative.eval a₀ : ValRing w) : M) ^ 2 := by
    rw [hf'_val, ← pow_mul]
    exact hf_val.trans_lt (hpow_strict (by omega))
  obtain ⟨a, ha_root, _, ha_dist_eq, _⟩ := newton_hensel_lift_with_val w f a₀ hf'_ne hlt_sq
  have hdist_le : w ((a : M) - y₀) ≤ w π ^ (s + rMax + 2) := by
    change w ((a : M) - (a₀ : M)) ≤ w π ^ (s + rMax + 2)
    rw [ha_dist_eq, hf'_val]
    have hdiv_le : w ((f.eval a₀ : ValRing w) : M) / w π ^ s ≤ w π ^ Mdeg / w π ^ s :=
      div_le_div_of_nonneg_right hf_val zero_le
    refine hdiv_le.trans ?_
    have hM_split : Mdeg = (s + rMax + 2) + s := by omega
    rw [hM_split, pow_add, mul_div_cancel_right₀ _ (pow_ne_zero s hπ0)]
  refine ⟨(a : M), a.2, ?_, ?_⟩
  · rw [← bivarToValRingPoly_eval w σ htriv hπ1.le P a, ha_root]
    rfl
  · intro H hH
    let g := bivarPowerEvalHom α H
    have hg : g ≠ 0 := hH_ne H hH
    let r := psOrd g hg
    have hr_le : r ≤ rMax := hrMax_ge H hH
    have hr_lt : r < Mdeg := by omega
    obtain ⟨hwH0, hvH0⟩ := hQ_vals H hg hr_lt
    -- Lipschitz bound in `ValRing w`: `w(H(π, a) - H(π, y₀)) ≤ w(a - y₀) < w(π)^r = w(H(π, y₀))`!
    let fH : Polynomial (ValRing w) := bivarToValRingPoly w σ htriv hπ1.le H
    have hdvd : (a - a₀) ∣ (fH.eval a - fH.eval a₀) := Polynomial.sub_dvd_eval_sub a a₀ fH
    obtain ⟨q_lip, hq_lip⟩ := hdvd
    have hw_diff : w (bivarAlgEvalHom σ π (a : M) H - bivarAlgEvalHom σ π y₀ H) ≤ w ((a : M) - y₀) := by
      have hcoe : bivarAlgEvalHom σ π (a : M) H - bivarAlgEvalHom σ π y₀ H =
          ((a : M) - y₀) * (q_lip : M) := by
        rw [← bivarToValRingPoly_eval w σ htriv hπ1.le H a,
          ← bivarToValRingPoly_eval w σ htriv hπ1.le H a₀]
        have := congrArg (fun z : ValRing w => (z : M)) hq_lip
        simpa [fH, a₀] using this
      rw [hcoe, Valuation.map_mul]
      simpa using mul_le_mul_of_nonneg_left q_lip.2 (zero_le : (0 : _) ≤ w ((a : M) - y₀))
    have hw_lt : w (bivarAlgEvalHom σ π (a : M) H - bivarAlgEvalHom σ π y₀ H) <
        w (bivarAlgEvalHom σ π y₀ H) := by
      rw [hwH0]
      have hr_lt_bound : psOrd (bivarPowerEvalHom α H) hg < s + rMax + 2 := by
        have : psOrd (bivarPowerEvalHom α H) hg = r := rfl
        omega
      exact (hw_diff.trans hdist_le).trans_lt (hpow_strict hr_lt_bound)
    have hv_lt : vM (bivarAlgEvalHom σ π (a : M) H - bivarAlgEvalHom σ π y₀ H) <
        vM (bivarAlgEvalHom σ π y₀ H) :=
      val_lt_of_stdCoarsen_lt vM htM0 htM_lt hγ_max hw_lt
    have hv_eq : vM (bivarAlgEvalHom σ π (a : M) H) = vM (bivarAlgEvalHom σ π y₀ H) := by
      have hsp : bivarAlgEvalHom σ π (a : M) H =
          bivarAlgEvalHom σ π y₀ H + (bivarAlgEvalHom σ π (a : M) H - bivarAlgEvalHom σ π y₀ H) := by ring
      rw [hsp, vM.map_add_of_distinct_val hv_lt.ne', max_eq_left hv_lt.le]
    refine ⟨r, g.coeff r, hpsOrd_ne g hg, rfl, fun k hk => hpsOrd_lt g hg k hk, ?_⟩
    rw [hv_eq, hvH0]

/-- **Headline Target 4A Non-Compact Transfer Theorem (`Σ_3(m = 1, d = 1)`, All Primes $p \ge 2$):**
Strictly generalizing Wave 6's Compactness–Krasner Barrier to **ALL of $K$ (NON-COMPACT, unbounded
poles!)** AND to **singular/tame-Puiseux fibers** (`p ∤ n`):
Given `a : Fin r → K` and `φ : ValQFFormula (r + 1) 1`:
- If `K ⊨ ∀ y_1 ∃ x_1 φ(a, y_1, x_1)` (covering Standard `y ∈ σ(K)`), AND
- For EVERY finite center `c ∈ K` (Type I: `y = σ c + ε`) AND at `∞` (Type II: `y = ε⁻¹`), there
  exists `n ≥ 1` with `¬ p ∣ n` such that on each of the finitely many tame cosets
  `(r : Fin n, u : ZMod p)` (`u ≠ 0`), `φ(σ(a), y, x)` admits a smooth or tame-Puiseux witness over
  `ε = lift(u) * t^r * π^n` (`0 < w(π) < 1`),
THEN `H* ⊨ ∀ y_1 ∃ x_1 φ(σ(a), y_1, x_1)` unconditionally over ALL of `H*`, hence
`H ⊨ ∃ z̄ ∀ y_1 ∃ x_1 φ(z̄, y_1, x_1)`! -/
theorem noncompact_tame_stratified_sigma3_transfer
    {H K Hs : Type u} [Field H] [Field K] [Field Hs]
    {ΓH ΓK ΓHs : Type v}
    [LinearOrderedCommGroupWithZero ΓH]
    [LinearOrderedCommGroupWithZero ΓK]
    [LinearOrderedCommGroupWithZero ΓHs]
    (vH : Valuation H ΓH) (vK : Valuation K ΓK)
    (vHs : Valuation Hs ΓHs) [HenselianLocalRing (ValRing vHs)]
    (p : ℕ) [hp : Fact p.Prime] [CharP Hs p]
    (tH : H) (tK : K) (tHs : Hs)
    (htHs0 : vHs tHs ≠ 0) (htHs_lt : Units.mk0 (vHs tHs) htHs0 < 1)
    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    (hHs_res_Fp : ∀ x : Hs, vHs x ≤ 1 → ∃ c : ZMod p, vHs (x - liftZMod Hs p c) < 1)
    (hHs_zgrp : ∀ (n : ℕ), 0 < n → ¬ p ∣ n →
      ∀ x : Hs, x ≠ 0 → ∃ (r : Fin n) (y : Hs), y ≠ 0 ∧ vHs x = vHs tHs ^ (r : ℕ) * vHs y ^ n)
    (σ : K →+* Hs) (hσt : σ tK = tHs)
    (hσO : ∀ a : K, vHs (σ a) ≤ 1 ↔ vK a ≤ 1)
    (hres : ∀ a : Hs, stdCoarsen vHs htHs0 htHs_lt hγ_max a ≤ 1 →
      ∃ c : K, stdCoarsen vHs htHs0 htHs_lt hγ_max (a - σ c) < 1)
    {r : ℕ} (φ : ValQFFormula (r + 1) 1) (a : Fin r → K)
    (hElem : (∃ z : Fin r → Hs, ∀ y : Fin 1 → Hs, ∃ x : Fin 1 → Hs, φ.eval vHs tHs (Fin.append z y) x) →
      (∃ z : Fin r → H, ∀ y : Fin 1 → H, ∃ x : Fin 1 → H, φ.eval vH tH (Fin.append z y) x))
    (hStd : ∀ y : Fin 1 → K, ∃ x : Fin 1 → K, φ.eval vK tK (Fin.append a y) x)
    (hTypeI : ∀ c : K, ∃ (n : ℕ), 0 < n ∧ ¬ p ∣ n ∧
      ∀ (k : Fin n) (u : ZMod p), u ≠ 0 →
        ∀ π : Hs, stdCoarsen vHs htHs0 htHs_lt hγ_max π ≠ 0 →
          stdCoarsen vHs htHs0 htHs_lt hγ_max π < 1 →
          ∃ x : Fin 1 → Hs,
            φ.eval vHs tHs
              (Fin.append (σ ∘ a) (fun _ => σ c + liftZMod Hs p u * tHs ^ (k : ℕ) * π ^ n)) x)
    (hTypeII : ∃ (n : ℕ), 0 < n ∧ ¬ p ∣ n ∧
      ∀ (k : Fin n) (u : ZMod p), u ≠ 0 →
        ∀ π : Hs, stdCoarsen vHs htHs0 htHs_lt hγ_max π ≠ 0 →
          stdCoarsen vHs htHs0 htHs_lt hγ_max π < 1 →
          ∃ x : Fin 1 → Hs,
            φ.eval vHs tHs
              (Fin.append (σ ∘ a) (fun _ => (liftZMod Hs p u * tHs ^ (k : ℕ) * π ^ n)⁻¹)) x) :
    (∀ y : Fin 1 → Hs, ∃ x : Fin 1 → Hs, φ.eval vHs tHs (Fin.append (σ ∘ a) y) x) ∧
    (∃ z : Fin r → H, ∀ y : Fin 1 → H, ∃ x : Fin 1 → H, φ.eval vH tH (Fin.append z y) x) := by
  let w := stdCoarsen vHs htHs0 htHs_lt hγ_max
  have hHs : ∀ y : Fin 1 → Hs, ∃ x : Fin 1 → Hs, φ.eval vHs tHs (Fin.append (σ ∘ a) y) x := by
    intro y
    have hy_fun : y = fun _ => y 0 := funext fun i => by fin_cases i; rfl
    rcases coarse_elem_trichotomy w σ hres (y 0) with ⟨c, hc⟩ | ⟨c, ε, hε0, hε1, hyeq⟩ | ⟨ε, hε0, hε1, hyeq⟩
    · obtain ⟨xK, hxK⟩ := hStd (fun _ => c)
      refine ⟨σ ∘ xK, ?_⟩
      have happ : Fin.append (σ ∘ a) y = σ ∘ Fin.append a (fun _ => c) := by
        ext i
        refine Fin.addCases (fun _ => by simp) (fun j => ?_) i
        fin_cases j; simp [hc]
      rw [happ]
      exact (ValQFFormula.eval_map_of_valEmb vK vHs σ hσt hσO (Fin.append a (fun _ => c)) xK φ).mpr hxK
    · obtain ⟨n, hn_pos, hndvd, hbranch⟩ := hTypeI c
      have hε_ne : ε ≠ 0 := (Valuation.ne_zero_iff w).mp hε0
      obtain ⟨k, u, π, hu0, hπ0, hε_eq⟩ :=
        exists_tame_root_decomp_of_zgroup vHs p htHs0 hHs_res_Fp hn_pos hndvd
          (hHs_zgrp n hn_pos hndvd) hε_ne
      obtain ⟨hwπ0, hwπ1⟩ :=
        tame_root_coarse_lt_one vHs p htHs0 htHs_lt hγ_max hu0 hπ0 hε_eq hε1
      rw [hy_fun, hyeq, hε_eq]
      exact hbranch k u hu0 π hwπ0 hwπ1
    · obtain ⟨n, hn_pos, hndvd, hbranch⟩ := hTypeII
      have hε_ne : ε ≠ 0 := (Valuation.ne_zero_iff w).mp hε0
      obtain ⟨k, u, π, hu0, hπ0, hε_eq⟩ :=
        exists_tame_root_decomp_of_zgroup vHs p htHs0 hHs_res_Fp hn_pos hndvd
          (hHs_zgrp n hn_pos hndvd) hε_ne
      obtain ⟨hwπ0, hwπ1⟩ :=
        tame_root_coarse_lt_one vHs p htHs0 htHs_lt hγ_max hu0 hπ0 hε_eq hε1
      rw [hy_fun, hyeq, hε_eq]
      exact hbranch k u hu0 π hwπ0 hwπ1
  exact ⟨hHs, hElem ⟨σ ∘ a, hHs⟩⟩

/-- **Cartier De-Inseparabilization `stdCoarsen` Valuation-Stability Bridge (Peer Collaboration w/ `@w7-imp-bilinear`):**
For ANY `y ∈ O_{v_M}` with `y = σ c + ε` (`ε ∈ 𝔪_w`), Cartier coordinates satisfy
`λ_j(y) = σ(λ_j(c)) + λ_j(ε)` with `w(λ_j(ε)) < 1` (`FerociousAKE.cartier_mem_stdCoarsen_maxIdeal_iff`),
so ANY nonzero polynomial minor `M(λ_0(c), ..., λ_{p-1}(c)) ≠ 0` preserves its **EXACT** fine
valuation `v_M` at `y = σ c + ε` across ALL primes `p ≥ 2` (even for `p ≥ 5` beyond `d ≤ 3`)! -/
theorem cartier_minor_val_stable_of_stdCoarsen
    {K₀ M : Type*} [Field K₀] [Field M] {ΓM : Type*} [LinearOrderedCommGroupWithZero ΓM]
    (vM : Valuation M ΓM) (p : ℕ) [hp : Fact p.Prime] [CharP M p]
    {tM : M} (htM0 : vM tM ≠ 0) (htM_lt : Units.mk0 (vM tM) htM0 < 1)
    (hγ_max : ∀ γ : ValGroup ΓM, γ < 1 → γ ≤ Units.mk0 (vM tM) htM0)
    (hcoset : ∀ (i j : Fin p) (a b : M), a ≠ 0 → b ≠ 0 →
      vM a ^ p * vM tM ^ (i : ℕ) = vM b ^ p * vM tM ^ (j : ℕ) → i = j)
    (σ : K₀ →+* M)
    (htriv : ∀ c : K₀, c ≠ 0 → stdCoarsen vM htM0 htM_lt hγ_max (σ c) = 1)
    {c_lam : Fin p → K₀} {ε_lam : Fin p → M}
    (hε_lt : stdCoarsen vM htM0 htM_lt hγ_max (∑ j : Fin p, ε_lam j ^ p * tM ^ (j : ℕ)) < 1)
    (P : MvPolynomial (Fin p) K₀)
    (hP_ne : MvPolynomial.eval c_lam P ≠ 0) :
    vM (MvPolynomial.eval₂ σ (fun j => σ (c_lam j) + ε_lam j) P) =
      vM (σ (MvPolynomial.eval c_lam P)) := by
  let w := stdCoarsen vM htM0 htM_lt hγ_max
  have hε_each : ∀ j : Fin p, w (ε_lam j) < 1 := by
    have hmem := (cartier_mem_stdCoarsen_maxIdeal_iff vM p htM0 htM_lt hγ_max hcoset ε_lam).mp hε_lt
    exact hmem
  have hw_le_K : ∀ d : K₀, w (σ d) ≤ 1 := fun d => by
    by_cases hd : d = 0
    · subst hd; simp
    · exact (htriv d hd).le
  have hwy : ∀ j : Fin p, w (σ (c_lam j) + ε_lam j) ≤ 1 := fun j =>
    (w.map_add _ _).trans (max_le (hw_le_K _) (hε_each j).le)
  have hdiff_lt : ∀ Q : MvPolynomial (Fin p) K₀,
      w (MvPolynomial.eval₂ σ (fun j => σ (c_lam j) + ε_lam j) Q - σ (MvPolynomial.eval c_lam Q)) < 1 := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C d =>
      simp only [MvPolynomial.eval₂_C, MvPolynomial.eval_C, sub_self, Valuation.map_zero]
      exact zero_lt_one
    | add p₁ p₂ ih₁ ih₂ =>
      have hsp : MvPolynomial.eval₂ σ (fun j => σ (c_lam j) + ε_lam j) (p₁ + p₂) -
            σ (MvPolynomial.eval c_lam (p₁ + p₂)) =
          (MvPolynomial.eval₂ σ (fun j => σ (c_lam j) + ε_lam j) p₁ - σ (MvPolynomial.eval c_lam p₁)) +
          (MvPolynomial.eval₂ σ (fun j => σ (c_lam j) + ε_lam j) p₂ - σ (MvPolynomial.eval c_lam p₂)) := by
        simp only [MvPolynomial.eval₂_add, map_add]; ring
      rw [hsp]
      exact (w.map_add _ _).trans_lt (max_lt ih₁ ih₂)
    | mul_X p₁ j ih =>
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, MvPolynomial.eval_X]
      have hsp : MvPolynomial.eval₂ σ (fun i => σ (c_lam i) + ε_lam i) p₁ * (σ (c_lam j) + ε_lam j) -
            σ (MvPolynomial.eval c_lam p₁) * σ (c_lam j) =
          (MvPolynomial.eval₂ σ (fun i => σ (c_lam i) + ε_lam i) p₁ - σ (MvPolynomial.eval c_lam p₁)) *
            (σ (c_lam j) + ε_lam j) +
          σ (MvPolynomial.eval c_lam p₁) * ε_lam j := by ring
      rw [hsp]
      refine (w.map_add _ _).trans_lt (max_lt ?_ ?_)
      · rw [Valuation.map_mul]
        calc w (MvPolynomial.eval₂ σ (fun i => σ (c_lam i) + ε_lam i) p₁ - σ (MvPolynomial.eval c_lam p₁)) *
              w (σ (c_lam j) + ε_lam j)
            ≤ w (MvPolynomial.eval₂ σ (fun i => σ (c_lam i) + ε_lam i) p₁ - σ (MvPolynomial.eval c_lam p₁)) * 1 :=
              mul_le_mul_of_nonneg_left (hwy j) zero_le
          _ = w _ := mul_one _
          _ < 1 := ih
      · rw [Valuation.map_mul]
        calc w (σ (MvPolynomial.eval c_lam p₁)) * w (ε_lam j)
            ≤ 1 * w (ε_lam j) := mul_le_mul_of_nonneg_right (hw_le_K _) zero_le
          _ = w (ε_lam j) := one_mul _
          _ < 1 := hε_each j
  have hsp : MvPolynomial.eval₂ σ (fun j => σ (c_lam j) + ε_lam j) P =
      σ (MvPolynomial.eval c_lam P) +
      (MvPolynomial.eval₂ σ (fun j => σ (c_lam j) + ε_lam j) P - σ (MvPolynomial.eval c_lam P)) := by ring
  rw [hsp]
  exact val_add_eq_of_stdCoarsen_lt_one vM htM0 htM_lt hγ_max (htriv _ hP_ne) (hdiff_lt P)

end CoarseTamePuiseuxTransfer

/-! ## Section 3: Target 4A — Non-Compact Purely Inseparable & Wild Artin–Schreier $\forall_1 \exists_1$ Rigidity -/

section WildForallExistsRigidity

variable {K₀ : Type u} [Field K₀] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]

/-- Helper: strict anti-monotonicity of `z ↦ (Units.mk0 (v t) ht0) ^ z` when `0 < v t < 1`. -/
private lemma zpow_val_lt (v : Valuation K₀ Γ₀) {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    {a b : ℤ} (hab : a < b) :
    (((Units.mk0 (v t) ht0) ^ b : ValGroup Γ₀) : Γ₀) <
      (((Units.mk0 (v t) ht0) ^ a : ValGroup Γ₀) : Γ₀) := by
  have htU_lt : Units.mk0 (v t) ht0 < 1 := ht1
  have hd : 0 < b - a := sub_pos.mpr hab
  lift (b - a) to ℕ using hd.le with k hk
  have hk0 : k ≠ 0 := by omega
  have hpow_lt : (Units.mk0 (v t) ht0) ^ k < 1 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    clear hk hd hk0
    induction j with
    | zero => simpa using htU_lt
    | succ j ih =>
      rw [pow_succ]
      calc (Units.mk0 (v t) ht0) ^ (j + 1) * Units.mk0 (v t) ht0
          < 1 * Units.mk0 (v t) ht0 := mul_lt_mul_left ih _
        _ = Units.mk0 (v t) ht0 := one_mul _
        _ < 1 := htU_lt
  have hmul := mul_lt_mul_right hpow_lt ((Units.mk0 (v t) ht0) ^ a)
  rw [mul_one, ← zpow_natCast, ← zpow_add, hk, add_sub_cancel] at hmul
  exact hmul

/-- Helper: injectivity of `z ↦ (Units.mk0 (v t) ht0) ^ z` when `0 < v t < 1`. -/
private lemma zpow_val_injective (v : Valuation K₀ Γ₀) {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    {m n : ℤ}
    (heq : (((Units.mk0 (v t) ht0) ^ m : ValGroup Γ₀) : Γ₀) =
      (((Units.mk0 (v t) ht0) ^ n : ValGroup Γ₀) : Γ₀)) : m = n := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (zpow_val_lt v ht0 ht1 hlt).ne' heq
  · exact (zpow_val_lt v ht0 ht1 hgt).ne heq

/-- Helper: convert `(v t ^ M) ^ k` to `((Units.mk0 (v t) ht0) ^ (M * k))`. -/
private lemma val_pow_pow_eq_zpow (v : Valuation K₀ Γ₀) {t : K₀} (ht0 : v t ≠ 0) (M k : ℕ) :
    ((v t ^ M) ^ k : Γ₀) = (((Units.mk0 (v t) ht0) ^ ((M : ℤ) * (k : ℤ)) : ValGroup Γ₀) : Γ₀) := by
  have h1 : ((Units.mk0 (v t) ht0) ^ ((M : ℤ) * (k : ℤ)) : ValGroup Γ₀) =
      ((Units.mk0 (v t) ht0) ^ M) ^ k := by
    rw [← pow_mul, ← zpow_natCast, Nat.cast_mul]
  rw [h1]
  simp

/-- Helper: convert `((v t ^ M)⁻¹) ^ k` to `((Units.mk0 (v t) ht0) ^ (-(k * M)))`. -/
private lemma val_inv_pow_eq_zpow (v : Valuation K₀ Γ₀) {t : K₀} (ht0 : v t ≠ 0) (M k : ℕ) :
    (((v t ^ M)⁻¹) ^ k : Γ₀) =
      (((Units.mk0 (v t) ht0) ^ (-((k : ℤ) * (M : ℤ))) : ValGroup Γ₀) : Γ₀) := by
  have h1 : ((Units.mk0 (v t) ht0) ^ (-((k : ℤ) * (M : ℤ))) : ValGroup Γ₀) =
      (((Units.mk0 (v t) ht0) ^ M)⁻¹) ^ k := by
    rw [inv_pow, ← pow_mul, mul_comm M k, zpow_neg, ← Nat.cast_mul, zpow_natCast]
  rw [h1]
  simp

/-- Helper: if `v y = v(t)^e` with `¬ (p : ℤ) ∣ e`, then `y ∉ K₀^p`! -/
private lemma not_pth_pow_of_val_ndvd (v : Valuation K₀ Γ₀) (p : ℕ)
    {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, v c = ((Units.mk0 (v t) ht0) ^ m : ValGroup Γ₀))
    {y : K₀} {e : ℤ} (hvy : v y = ((Units.mk0 (v t) ht0) ^ e : ValGroup Γ₀))
    (hndvd : ¬ (p : ℤ) ∣ e) :
    ∀ x : K₀, x ^ p ≠ y := by
  intro x hxp
  have hx0 : x ≠ 0 := by
    intro h0; subst h0
    have hy0 : v y = 0 := by
      by_cases hp0 : p = 0
      · subst hp0
        have he0 : e = 0 := by
          have : v y = 1 := by rw [← hxp, pow_zero, Valuation.map_one]
          have h1 : (((Units.mk0 (v t) ht0) ^ e : ValGroup Γ₀) : Γ₀) =
              (((Units.mk0 (v t) ht0) ^ (0 : ℤ) : ValGroup Γ₀) : Γ₀) := by
            rw [← hvy, this]; simp
          exact zpow_val_injective v ht0 ht1 h1
        exact False.elim (hndvd ⟨0, by simp [he0]⟩)
      · rw [← hxp, zero_pow hp0, Valuation.map_zero]
    rw [hy0] at hvy
    exact ((Units.mk0 (v t) ht0) ^ e).ne_zero hvy.symm
  obtain ⟨k, hk⟩ := hgen x hx0
  have hpow : v y = (((Units.mk0 (v t) ht0) ^ ((p : ℤ) * k) : ValGroup Γ₀) : Γ₀) := by
    rw [← hxp, Valuation.map_pow, hk]
    have h1 : ((Units.mk0 (v t) ht0) ^ k : ValGroup Γ₀) ^ p =
        (Units.mk0 (v t) ht0) ^ ((p : ℤ) * k) := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm]
    exact_mod_cast h1
  have heq : e = (p : ℤ) * k := zpow_val_injective v ht0 ht1 (hvy.symm.trans hpow)
  exact hndvd ⟨k, heq⟩

/-- **Valuation Non-`p`-Divisibility Obstruction for Artin–Schreier (`℘(K₀)`):**
If `v y = v(t)^(-m)` with `m > 0` and `¬ (p : ℤ) ∣ m`, then `y ∉ ℘(K₀)` (`∀ x, x^p - x ≠ y`). -/
theorem not_mem_wp_of_neg_val_ndvd (v : Valuation K₀ Γ₀) (p : ℕ) [hp : Fact p.Prime]
    {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, v c = ((Units.mk0 (v t) ht0) ^ m : ValGroup Γ₀))
    {y : K₀} {m : ℤ} (hm_pos : 0 < m) (hndvd : ¬ (p : ℤ) ∣ m)
    (hvy : v y = ((Units.mk0 (v t) ht0) ^ (-m) : ValGroup Γ₀)) :
    ∀ x : K₀, x ^ p - x ≠ y := by
  have hvy_gt1 : 1 < v y := by
    rw [hvy]
    have h1 : (1 : Γ₀) = (((Units.mk0 (v t) ht0) ^ (0 : ℤ) : ValGroup Γ₀) : Γ₀) := by simp
    rw [h1]
    exact zpow_val_lt v ht0 ht1 (by omega)
  intro x hx
  rcases le_or_gt (v x) 1 with hle | hgt
  · have hle_y : v y ≤ 1 := by
      rw [← hx]
      exact (v.map_sub _ _).trans (max_le (by rw [Valuation.map_pow]; exact pow_le_one' hle p) hle)
    exact not_lt_of_ge hle_y hvy_gt1
  · have hlt_xp : v x < v (x ^ p) := by
      rw [Valuation.map_pow]
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hp.out.two_le
      rw [hj, pow_add, pow_two, mul_assoc]
      have hpos : 0 < v x := zero_lt_one.trans hgt
      have h1 : 1 < v x * v x ^ j := by
        calc (1 : Γ₀) < v x := hgt
          _ = v x * 1 := (mul_one _).symm
          _ ≤ v x * v x ^ j := mul_le_mul_of_nonneg_left (one_le_pow₀ hgt.le) zero_le
      calc v x = v x * 1 := (mul_one _).symm
        _ < v x * (v x * v x ^ j) := mul_lt_mul_of_pos_left h1 hpos
    have hvy_eq : v y = v x ^ p := by
      rw [← hx, sub_eq_add_neg,
        v.map_add_of_distinct_val (by rw [Valuation.map_neg]; exact hlt_xp.ne'),
        max_eq_left (by rw [Valuation.map_neg]; exact hlt_xp.le), Valuation.map_pow]
    have hx0 : x ≠ 0 := (Valuation.ne_zero_iff v).mp (zero_lt_one.trans hgt).ne'
    obtain ⟨k, hk⟩ := hgen x hx0
    have hpow : v y = (((Units.mk0 (v t) ht0) ^ ((p : ℤ) * k) : ValGroup Γ₀) : Γ₀) := by
      rw [hvy_eq, hk]
      have h1 : ((Units.mk0 (v t) ht0) ^ k : ValGroup Γ₀) ^ p =
          (Units.mk0 (v t) ht0) ^ ((p : ℤ) * k) := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm]
      exact_mod_cast h1
    have heq : -m = (p : ℤ) * k := zpow_val_injective v ht0 ht1 (hvy.symm.trans hpow)
    exact hndvd ⟨-k, by linarith⟩

/-- **Cartier-Reduced Non-`p`-th-Power Valuation Lemma:**
If `a = ∑_{j : Fin p} c_j^p t^j` has `c_0 = 0` and `a ≠ 0` under Cartier orthogonality, then
`v a = v(t)^e` with `¬ (p : ℤ) ∣ e`! -/
private lemma val_ndvd_of_cartier_zero_const (v : Valuation K₀ Γ₀) (p : ℕ) [hp : Fact p.Prime]
    {t : K₀} (ht0 : v t ≠ 0)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, v c = ((Units.mk0 (v t) ht0) ^ m : ValGroup Γ₀))
    (hcoset : ∀ (i j : Fin p) (a b : K₀), a ≠ 0 → b ≠ 0 →
      v a ^ p * v t ^ (i : ℕ) = v b ^ p * v t ^ (j : ℕ) → i = j)
    (c : Fin p → K₀) (hc0 : c ⟨0, hp.out.pos⟩ = 0)
    (hne : ∑ i : Fin p, c i ^ p * t ^ (i : ℕ) ≠ 0) :
    ∃ e : ℤ, v (∑ i : Fin p, c i ^ p * t ^ (i : ℕ)) = ((Units.mk0 (v t) ht0) ^ e : ValGroup Γ₀) ∧
      ¬ (p : ℤ) ∣ e := by
  obtain ⟨j, hj⟩ := val_cartier_eq_exists_max v p hcoset c
  have hcj_ne : c j ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero, zero_pow hp.out.ne_zero, zero_mul] at hj
    exact hne ((Valuation.zero_iff v).mp hj)
  have hj_ne0 : j.1 ≠ 0 := by
    intro h0
    have hjeq : j = ⟨0, hp.out.pos⟩ := Fin.ext h0
    rw [hjeq] at hcj_ne
    exact hcj_ne hc0
  obtain ⟨k, hk⟩ := hgen (c j) hcj_ne
  refine ⟨(p : ℤ) * k + (j.1 : ℤ), ?_, ?_⟩
  · rw [hj, hk]
    have h1 : ((Units.mk0 (v t) ht0) ^ k : ValGroup Γ₀) ^ p *
        (Units.mk0 (v t) ht0) ^ (j : ℕ) =
        (Units.mk0 (v t) ht0) ^ ((p : ℤ) * k + (j.1 : ℤ)) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, mul_comm k (p : ℤ), ← zpow_add]
    simpa using congrArg Units.val h1
  · rintro ⟨q, hq⟩
    have hdiv : (p : ℤ) ∣ (j.1 : ℤ) := ⟨q - k, by linarith⟩
    have hdivN : p ∣ j.1 := Int.natCast_dvd_natCast.mp hdiv
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hj_ne0) j.2 hdivN

/-- **Unconditional Non-Compact Purely Inseparable $\forall_1 \exists_1$ Rigidity (All Primes $p \ge 2$):**
Over any char-`p` rank-1 valued field `(K₀, v, t)` with Cartier decomposition and orthogonality
(covering `F_p((t))` for ALL primes `p ≥ 2`):
If a polynomial `f : Polynomial K₀` satisfies `f(t^M) ∈ K₀^p` for all sufficiently large `M ≥ N`,
then `f = g^p` for some `g : Polynomial K₀`!
Consequently, `∀ y ∈ M, ∃ x ∈ M, x^p = f(y)` transfers unconditionally to EVERY extension `M/K₀`! -/
theorem insep_poly_forall_small_implies_pth_pow
    (v : Valuation K₀ Γ₀) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, v c = ((Units.mk0 (v t) ht0) ^ m : ValGroup Γ₀))
    (hcoset : ∀ (i j : Fin p) (a b : K₀), a ≠ 0 → b ≠ 0 →
      v a ^ p * v t ^ (i : ℕ) = v b ^ p * v t ^ (j : ℕ) → i = j)
    (hcartier : ∀ a : K₀, ∃ c : Fin p → K₀, a = ∑ i : Fin p, c i ^ p * t ^ (i : ℕ))
    (f : Polynomial K₀) (N : ℕ)
    (hsmall : ∀ M : ℕ, N ≤ M → ∃ x : K₀, x ^ p = f.eval (t ^ M)) :
    ∃ g : Polynomial K₀, f = g ^ p := by
  classical
  -- Strong induction on the number of terms in `f.support`!
  suffices hmain : ∀ (n : ℕ) (f : Polynomial K₀), f.support.card ≤ n →
      (∀ M : ℕ, N ≤ M → ∃ x : K₀, x ^ p = f.eval (t ^ M)) →
      ∃ g : Polynomial K₀, f = g ^ p from hmain f.support.card f le_rfl hsmall
  intro n
  induction n with
  | zero =>
    intro f hcard _
    have hf0 : f = 0 := Polynomial.support_eq_empty.mp (Finset.card_eq_zero.mp (Nat.le_zero.mp hcard))
    exact ⟨0, by rw [hf0, zero_pow hp.out.ne_zero]⟩
  | succ n ih =>
    intro f hcard hf
    by_cases hf0 : f = 0
    · exact ⟨0, by rw [hf0, zero_pow hp.out.ne_zero]⟩
    · let k := f.natTrailingDegree
      have hk_ne : f.coeff k ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hf0
      obtain ⟨c, hc⟩ := hcartier (f.coeff k)
      have hdom : ∀ (a₀ : K₀) (e₀ : ℤ),
          v a₀ = ((Units.mk0 (v t) ht0) ^ e₀ : ValGroup Γ₀) →
          ∃ M₀ : ℕ, ∀ M ≥ M₀,
            v (∑ i ∈ f.support.erase k, f.coeff i * (t ^ M) ^ i) <
              v (a₀ * (t ^ M) ^ k) := by
        intro a₀ e₀ ha₀
        have hex_bound : ∃ B : ℤ, ∀ i ∈ f.support.erase k,
            v (f.coeff i) ≤ ((Units.mk0 (v t) ht0) ^ B : ValGroup Γ₀) := by
          have hfin : ∀ (s : Finset ℕ), ∃ B : ℤ, ∀ i ∈ s,
              v (f.coeff i) ≤ ((Units.mk0 (v t) ht0) ^ B : ValGroup Γ₀) := by
            intro s
            induction s using Finset.induction_on with
            | empty => exact ⟨0, by simp⟩
            | insert a s ha ihs =>
              obtain ⟨B, hB⟩ := ihs
              by_cases hfa : f.coeff a = 0
              · refine ⟨B, fun i hi => ?_⟩
                rcases Finset.mem_insert.mp hi with rfl | hmem
                · rw [hfa, Valuation.map_zero]; exact zero_le
                · exact hB i hmem
              · obtain ⟨e, he⟩ := hgen (f.coeff a) hfa
                refine ⟨min B e, fun i hi => ?_⟩
                rcases Finset.mem_insert.mp hi with rfl | hmem
                · rw [he]
                  rcases eq_or_lt_of_le (min_le_right B e) with h | h
                  · rw [h]
                  · exact (zpow_val_lt v ht0 ht1 h).le
                · refine (hB i hmem).trans ?_
                  rcases eq_or_lt_of_le (min_le_left B e) with h | h
                  · rw [h]
                  · exact (zpow_val_lt v ht0 ht1 h).le
          exact hfin _
        obtain ⟨B, hB⟩ := hex_bound
        refine ⟨(e₀ - B).toNat + 1, fun M hM => ?_⟩
        have hpos : 0 < v (a₀ * (t ^ M) ^ k) := by
          rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, ha₀]
          exact mul_pos (zero_lt_iff.mpr ((Units.mk0 (v t) ht0) ^ e₀).ne_zero)
            (pow_pos (pow_pos (zero_lt_iff.mpr ht0) M) k)
        have hsum_lt : ∀ (s : Finset ℕ),
            (∀ i ∈ s, v (f.coeff i * (t ^ M) ^ i) < v (a₀ * (t ^ M) ^ k)) →
            v (∑ i ∈ s, f.coeff i * (t ^ M) ^ i) < v (a₀ * (t ^ M) ^ k) := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; simpa using hpos
          | insert a s ha ihs =>
            intro hall
            rw [Finset.sum_insert ha]
            exact (v.map_add _ _).trans_lt (max_lt
              (hall a (Finset.mem_insert_self a s))
              (ihs fun i hi => hall i (Finset.mem_insert_of_mem hi)))
        refine hsum_lt _ fun i hi => ?_
        have hi_ne : i ≠ k := (Finset.mem_erase.mp hi).1
        have hi_coeff : f.coeff i ≠ 0 := Polynomial.mem_support_iff.mp (Finset.mem_of_mem_erase hi)
        have hki : k < i := lt_of_le_of_ne (Polynomial.natTrailingDegree_le_of_ne_zero hi_coeff) hi_ne.symm
        rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
          Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, ha₀]
        have h1 : v (f.coeff i) * (v t ^ M) ^ i ≤
            (((Units.mk0 (v t) ht0) ^ (B + (M : ℤ) * (i : ℤ)) : ValGroup Γ₀) : Γ₀) := by
          rw [val_pow_pow_eq_zpow v ht0 M i]
          have hmul := mul_le_mul_of_nonneg_right (hB i hi)
            (zero_le : (0 : Γ₀) ≤ (((Units.mk0 (v t) ht0) ^ ((M : ℤ) * (i : ℤ)) : ValGroup Γ₀) : Γ₀))
          refine hmul.trans_eq ?_
          have h2 : ((Units.mk0 (v t) ht0) ^ B : ValGroup Γ₀) *
              (Units.mk0 (v t) ht0) ^ ((M : ℤ) * (i : ℤ)) =
              (Units.mk0 (v t) ht0) ^ (B + (M : ℤ) * (i : ℤ)) := by rw [← zpow_add]
          exact_mod_cast h2
        have h2 : (((Units.mk0 (v t) ht0) ^ e₀ : ValGroup Γ₀) : Γ₀) * (v t ^ M) ^ k =
            (((Units.mk0 (v t) ht0) ^ (e₀ + (M : ℤ) * (k : ℤ)) : ValGroup Γ₀) : Γ₀) := by
          rw [val_pow_pow_eq_zpow v ht0 M k]
          have h3 : ((Units.mk0 (v t) ht0) ^ e₀ : ValGroup Γ₀) *
              (Units.mk0 (v t) ht0) ^ ((M : ℤ) * (k : ℤ)) =
              (Units.mk0 (v t) ht0) ^ (e₀ + (M : ℤ) * (k : ℤ)) := by rw [← zpow_add]
          exact_mod_cast h3
        rw [h2]
        refine h1.trans_lt (zpow_val_lt v ht0 ht1 ?_)
        have hkiZ : (k : ℤ) + 1 ≤ (i : ℤ) := by omega
        have hM_gt : e₀ - B < (M : ℤ) := by omega
        nlinarith
      by_cases hpk : p ∣ k
      · obtain ⟨q, hkq⟩ := hpk
        have hrem_eq_gen : f.coeff k - (c ⟨0, hp.out.pos⟩) ^ p =
            ∑ i : Fin p, (if i.1 = 0 then (0 : K₀) else c i) ^ p * t ^ (i : ℕ) := by
          rw [hc]
          have hsingle : (c ⟨0, hp.out.pos⟩) ^ p =
              ∑ i : Fin p, (if i.1 = 0 then (c i) ^ p * t ^ (i : ℕ) else 0) := by
            rw [Finset.sum_eq_single ⟨0, hp.out.pos⟩]
            · simp
            · intro i _ hi
              have hne : i.1 ≠ 0 := fun h0 => hi (Fin.ext h0)
              simp [hne]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          rw [hsingle, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : i.1 = 0
          · simp [hi, zero_pow hp.out.ne_zero]
          · simp [hi]
        have hrest_zero : ∑ i : Fin p, (if i.1 = 0 then (0 : K₀) else c i) ^ p * t ^ (i : ℕ) = 0 := by
          by_contra hrem_ne
          let c' : Fin p → K₀ := fun i => if i.1 = 0 then 0 else c i
          have hc'0 : c' ⟨0, hp.out.pos⟩ = 0 := by simp [c']
          obtain ⟨e₀, hve₀, hndvd_e₀⟩ :=
            val_ndvd_of_cartier_zero_const v p ht0 hgen hcoset c' hc'0 hrem_ne
          obtain ⟨M₀, hM₀⟩ := hdom (∑ i : Fin p, c' i ^ p * t ^ (i : ℕ)) e₀ hve₀
          let M := max N M₀
          obtain ⟨x, hx⟩ := hf M (le_max_left _ _)
          have heval_split : f.eval (t ^ M) - (c ⟨0, hp.out.pos⟩ * (t ^ M) ^ q) ^ p =
              (∑ i : Fin p, c' i ^ p * t ^ (i : ℕ)) * (t ^ M) ^ k +
                ∑ i ∈ f.support.erase k, f.coeff i * (t ^ M) ^ i := by
            dsimp only [c']
            have hpq : ((t ^ M) ^ q) ^ p = (t ^ M) ^ k := by
              rw [← pow_mul, mul_comm q p, ← hkq]
            rw [Polynomial.eval_eq_sum, Polynomial.sum_def,
              ← Finset.add_sum_erase _ _ (Polynomial.mem_support_iff.mpr hk_ne),
              mul_pow, hpq, ← hrem_eq_gen]
            ring
          have hval_diff : v (f.eval (t ^ M) - (c ⟨0, hp.out.pos⟩ * (t ^ M) ^ q) ^ p) =
              (((Units.mk0 (v t) ht0) ^ (e₀ + (M : ℤ) * (k : ℤ)) : ValGroup Γ₀) : Γ₀) := by
            rw [heval_split, v.map_add_of_distinct_val (hM₀ M (le_max_right _ _)).ne',
              max_eq_left (hM₀ M (le_max_right _ _)).le, Valuation.map_mul, Valuation.map_pow,
              Valuation.map_pow, hve₀, val_pow_pow_eq_zpow v ht0 M k]
            have h3 : ((Units.mk0 (v t) ht0) ^ e₀ : ValGroup Γ₀) *
                (Units.mk0 (v t) ht0) ^ ((M : ℤ) * (k : ℤ)) =
                (Units.mk0 (v t) ht0) ^ (e₀ + (M : ℤ) * (k : ℤ)) := by rw [← zpow_add]
            exact_mod_cast h3
          have hndvd_tot : ¬ (p : ℤ) ∣ (e₀ + (M : ℤ) * (k : ℤ)) := by
            rintro ⟨r, hr⟩
            rw [hkq, Nat.cast_mul] at hr
            exact hndvd_e₀ ⟨r - (M : ℤ) * (q : ℤ), by linarith⟩
          have hsub_pow : (x - c ⟨0, hp.out.pos⟩ * (t ^ M) ^ q) ^ p =
              f.eval (t ^ M) - (c ⟨0, hp.out.pos⟩ * (t ^ M) ^ q) ^ p := by
            rw [sub_pow_char, hx]
          exact not_pth_pow_of_val_ndvd v p ht0 ht1 hgen hval_diff hndvd_tot _ hsub_pow
        have hfk_eq : f.coeff k = (c ⟨0, hp.out.pos⟩) ^ p := by
          rw [hrest_zero] at hrem_eq_gen
          exact sub_eq_zero.mp hrem_eq_gen
        let mPoly : Polynomial K₀ := Polynomial.monomial q (c ⟨0, hp.out.pos⟩)
        let f' : Polynomial K₀ := f - mPoly ^ p
        have hmPoly_pow : mPoly ^ p = Polynomial.monomial k (f.coeff k) := by
          dsimp only [mPoly]
          rw [Polynomial.monomial_pow, mul_comm q p, ← hkq, ← hfk_eq]
        have hf'_supp : f'.support ⊆ f.support.erase k := by
          intro i hi
          rw [Polynomial.mem_support_iff] at hi
          have hi_ne : i ≠ k := by
            intro h0; subst h0
            simp [f', hmPoly_pow] at hi
          refine Finset.mem_erase.mpr ⟨hi_ne, Polynomial.mem_support_iff.mpr ?_⟩
          simpa [f', hmPoly_pow, Polynomial.coeff_monomial, Ne.symm hi_ne] using hi
        have hf'_card : f'.support.card ≤ n := by
          have h1 : f'.support.card ≤ (f.support.erase k).card := Finset.card_le_card hf'_supp
          have h2 : (f.support.erase k).card = f.support.card - 1 :=
            Finset.card_erase_of_mem (Polynomial.mem_support_iff.mpr hk_ne)
          omega
        have hf'_small : ∀ M : ℕ, N ≤ M → ∃ x : K₀, x ^ p = f'.eval (t ^ M) := by
          intro M hM
          obtain ⟨x, hx⟩ := hf M hM
          refine ⟨x - mPoly.eval (t ^ M), ?_⟩
          rw [sub_pow_char, hx]
          simp [f']
        obtain ⟨g', hg'⟩ := ih f' hf'_card hf'_small
        refine ⟨g' + mPoly, ?_⟩
        rw [add_pow_char, ← hg']
        dsimp only [f']
        ring
      · obtain ⟨e₀, hve₀⟩ := hgen (f.coeff k) hk_ne
        obtain ⟨M₀, hM₀⟩ := hdom (f.coeff k) e₀ hve₀
        let M₁ := max N M₀
        have hchoose : ∃ M : ℕ, N ≤ M ∧ M₀ ≤ M ∧ ¬ (p : ℤ) ∣ (e₀ + (M : ℤ) * (k : ℤ)) := by
          by_cases hdvd : (p : ℤ) ∣ (e₀ + (M₁ : ℤ) * (k : ℤ))
          · refine ⟨M₁ + 1, by omega, by omega, ?_⟩
            rintro ⟨r, hr⟩
            obtain ⟨q, hq⟩ := hdvd
            have hpkZ : (p : ℤ) ∣ (k : ℤ) := ⟨r - q, by push_cast at hr; linarith⟩
            exact hpk (Int.natCast_dvd_natCast.mp hpkZ)
          · exact ⟨M₁, le_max_left _ _, le_max_right _ _, hdvd⟩
        obtain ⟨M, hMN, hMM0, hndvd⟩ := hchoose
        obtain ⟨x, hx⟩ := hf M hMN
        have heval_split : f.eval (t ^ M) =
            f.coeff k * (t ^ M) ^ k + ∑ i ∈ f.support.erase k, f.coeff i * (t ^ M) ^ i := by
          rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
          exact (Finset.add_sum_erase _ _ (Polynomial.mem_support_iff.mpr hk_ne)).symm
        have hval_f : v (f.eval (t ^ M)) =
            (((Units.mk0 (v t) ht0) ^ (e₀ + (M : ℤ) * (k : ℤ)) : ValGroup Γ₀) : Γ₀) := by
          rw [heval_split, v.map_add_of_distinct_val (hM₀ M hMM0).ne',
            max_eq_left (hM₀ M hMM0).le, Valuation.map_mul, Valuation.map_pow,
            Valuation.map_pow, hve₀, val_pow_pow_eq_zpow v ht0 M k]
          have h3 : ((Units.mk0 (v t) ht0) ^ e₀ : ValGroup Γ₀) *
              (Units.mk0 (v t) ht0) ^ ((M : ℤ) * (k : ℤ)) =
              (Units.mk0 (v t) ht0) ^ (e₀ + (M : ℤ) * (k : ℤ)) := by rw [← zpow_add]
          exact_mod_cast h3
        exact False.elim (not_pth_pow_of_val_ndvd v p ht0 ht1 hgen hval_f hndvd x hx)

/-- **Corollary — Unconditional Non-Compact Purely Inseparable $\forall_1\exists_1$ Transfer:**
If `∀ y ∈ K₀, ∃ x ∈ K₀, x^p = f(y)` holds in `(K₀, v, t)`, then `f = g^p` in `K₀[X]` and
consequently `∀ y ∈ M, ∃ x ∈ M, x^p = (f.map σ).eval y` holds in **EVERY** extension `σ : K₀ →+* M`! -/
theorem insep_poly_noncompact_transfer
    (v : Valuation K₀ Γ₀) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, v c = ((Units.mk0 (v t) ht0) ^ m : ValGroup Γ₀))
    (hcoset : ∀ (i j : Fin p) (a b : K₀), a ≠ 0 → b ≠ 0 →
      v a ^ p * v t ^ (i : ℕ) = v b ^ p * v t ^ (j : ℕ) → i = j)
    (hcartier : ∀ a : K₀, ∃ c : Fin p → K₀, a = ∑ i : Fin p, c i ^ p * t ^ (i : ℕ))
    (f : Polynomial K₀)
    (hall : ∀ y : K₀, ∃ x : K₀, x ^ p = f.eval y) :
    (∃ g : Polynomial K₀, f = g ^ p) ∧
    (∀ {M : Type*} [Field M] (σ : K₀ →+* M) (y : M), ∃ x : M, x ^ p = (f.map σ).eval y) := by
  obtain ⟨g, hfg⟩ :=
    insep_poly_forall_small_implies_pth_pow v p ht0 ht1 hgen hcoset hcartier f 0
      (fun M _ => hall (t ^ M))
  refine ⟨⟨g, hfg⟩, fun {M} _ σ y => ⟨(g.map σ).eval y, ?_⟩⟩
  rw [hfg, Polynomial.map_pow, Polynomial.eval_pow]

/-- **Cartier Reduction of Polar Polynomials (`P ∈ U K₀[U]`):**
Every `P : Polynomial K₀` with `P.coeff 0 = 0` decomposes as `P = Q^p - Q + R` with
`Q.coeff 0 = 0`, `R.coeff 0 = 0`, `R.natDegree ≤ degBound`, and `R` Cartier-reduced at its
leading term (if `R ≠ 0` and `p ∣ R.natDegree`, then `v(R.coeff R.natDegree) = v(t)^e` with `p ∤ e`). -/
private theorem polar_cartier_reduction
    (v : Valuation K₀ Γ₀) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {t : K₀} (ht0 : v t ≠ 0)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, v c = ((Units.mk0 (v t) ht0) ^ m : ValGroup Γ₀))
    (hcoset : ∀ (i j : Fin p) (a b : K₀), a ≠ 0 → b ≠ 0 →
      v a ^ p * v t ^ (i : ℕ) = v b ^ p * v t ^ (j : ℕ) → i = j)
    (hcartier : ∀ a : K₀, ∃ c : Fin p → K₀, a = ∑ i : Fin p, c i ^ p * t ^ (i : ℕ)) :
    ∀ (degBound : ℕ) (P : Polynomial K₀), P.natDegree ≤ degBound → P.coeff 0 = 0 →
      ∃ Q R : Polynomial K₀,
        Q.coeff 0 = 0 ∧ R.coeff 0 = 0 ∧ R.natDegree ≤ degBound ∧ P = Q ^ p - Q + R ∧
        (R ≠ 0 → ∃ e : ℤ,
          v (R.coeff R.natDegree) = ((Units.mk0 (v t) ht0) ^ e : ValGroup Γ₀) ∧
          (p ∣ R.natDegree → ¬ (p : ℤ) ∣ e)) := by
  intro degBound
  induction degBound with
  | zero =>
    intro P hdeg hP0
    have hPzero : P = 0 := by
      ext k
      cases k with
      | zero => exact hP0
      | succ k => exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    exact ⟨0, 0, by simp, by simp, by simp, by simp [hPzero, zero_pow hp.out.ne_zero], fun h => absurd rfl h⟩
  | succ D ih =>
    intro P hdeg hP0
    by_cases hlt : P.natDegree ≤ D
    · obtain ⟨Q, R, hQ0, hR0, hRdeg, hPeq, hRred⟩ := ih P hlt hP0
      exact ⟨Q, R, hQ0, hR0, hRdeg.trans (Nat.le_succ D), hPeq, hRred⟩
    · have hDeq : P.natDegree = D + 1 := by omega
      by_cases hpD : p ∣ (D + 1)
      · obtain ⟨k, hk⟩ := hpD
        have hk_pos : 0 < k := by
          by_contra hk0
          have : k = 0 := by omega
          subst this; omega
        obtain ⟨c, hc⟩ := hcartier (P.coeff (D + 1))
        let Q₁ : Polynomial K₀ := Polynomial.monomial k (c ⟨0, hp.out.pos⟩)
        have hQ₁_0 : Q₁.coeff 0 = 0 := by
          simp [Q₁, Polynomial.coeff_monomial, hk_pos.ne']
        let c' : Fin p → K₀ := fun i => if i.1 = 0 then 0 else c i
        let r_lead : K₀ := ∑ i : Fin p, c' i ^ p * t ^ (i : ℕ)
        have hlead_eq : P.coeff (D + 1) - (c ⟨0, hp.out.pos⟩) ^ p = r_lead := by
          rw [hc]
          have hsingle : (c ⟨0, hp.out.pos⟩) ^ p =
              ∑ i : Fin p, (if i.1 = 0 then (c i) ^ p * t ^ (i : ℕ) else 0) := by
            rw [Finset.sum_eq_single ⟨0, hp.out.pos⟩]
            · simp
            · intro i _ hi
              have hne : i.1 ≠ 0 := fun h0 => hi (Fin.ext h0)
              simp [hne]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          rw [hsingle, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [c']
          split_ifs with hi
          · simp [zero_pow hp.out.ne_zero]
          · simp
        let P_lo : Polynomial K₀ := P - (Q₁ ^ p - Q₁) - Polynomial.monomial (D + 1) r_lead
        have hQ₁_pow : Q₁ ^ p = Polynomial.monomial (D + 1) ((c ⟨0, hp.out.pos⟩) ^ p) := by
          dsimp only [Q₁]
          rw [Polynomial.monomial_pow, mul_comm k p, ← hk]
        have hPlo_0 : P_lo.coeff 0 = 0 := by
          simp [P_lo, hQ₁_pow, hP0, hQ₁_0, Polynomial.coeff_monomial]
        have hPlo_deg : P_lo.natDegree ≤ D := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro m hm
          have hmk : m ≠ k := by
            have hp2 : 2 ≤ p := hp.out.two_le
            have : k ≤ D := by nlinarith
            omega
          dsimp only [P_lo]
          rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_sub, hQ₁_pow]
          by_cases hmD : m = D + 1
          · subst hmD
            have h1 : (Polynomial.monomial (D + 1) ((c ⟨0, hp.out.pos⟩) ^ p)).coeff (D + 1) =
                (c ⟨0, hp.out.pos⟩) ^ p := by simp
            have h2 : Q₁.coeff (D + 1) = 0 := by simp [Q₁, Ne.symm hmk]
            have h3 : (Polynomial.monomial (D + 1) r_lead).coeff (D + 1) = r_lead := by simp
            rw [h1, h2, h3, sub_zero, hlead_eq, sub_self]
          · have hm_gt : P.natDegree < m := by omega
            simp [Q₁, Polynomial.coeff_monomial, Ne.symm hmD, Ne.symm hmk,
              Polynomial.coeff_eq_zero_of_natDegree_lt hm_gt]
        obtain ⟨Q_lo, R_lo, hQlo0, hRlo0, hRlo_deg, hPlo_eq, hRlo_red⟩ := ih P_lo hPlo_deg hPlo_0
        by_cases hr0 : r_lead = 0
        · refine ⟨Q₁ + Q_lo, R_lo, by simp [hQ₁_0, hQlo0], hRlo0, hRlo_deg.trans (Nat.le_succ D), ?_, hRlo_red⟩
          rw [add_pow_char]
          have hP_rec : P = (Q₁ ^ p - Q₁) + P_lo := by
            dsimp only [P_lo]; rw [hr0, Polynomial.monomial_zero_right, sub_zero]; ring
          rw [hP_rec, hPlo_eq]; ring
        · let R := Polynomial.monomial (D + 1) r_lead + R_lo
          have hR_deg : R.natDegree = D + 1 := by
            apply le_antisymm
            · exact (Polynomial.natDegree_add_le _ _).trans
                (max_le (Polynomial.natDegree_monomial_le r_lead) (hRlo_deg.trans (Nat.le_succ D)))
            · apply Polynomial.le_natDegree_of_ne_zero
              have hRlo_D1 : R_lo.coeff (D + 1) = 0 :=
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              simp [R, Polynomial.coeff_monomial, hRlo_D1, hr0]
          have hR_coeff : R.coeff (D + 1) = r_lead := by
            have hRlo_D1 : R_lo.coeff (D + 1) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            simp [R, Polynomial.coeff_monomial, hRlo_D1]
          refine ⟨Q₁ + Q_lo, R, by simp [hQ₁_0, hQlo0], by simp [R, hRlo0, Polynomial.coeff_monomial],
            hR_deg.le, ?_, fun _ => ?_⟩
          · rw [add_pow_char]
            have hP_rec : P = (Q₁ ^ p - Q₁) + Polynomial.monomial (D + 1) r_lead + P_lo := by
              dsimp only [P_lo]; ring
            rw [hP_rec, hPlo_eq]; dsimp only [R]; ring
          · rw [hR_deg, hR_coeff]
            obtain ⟨e, hve, hndvd⟩ :=
              val_ndvd_of_cartier_zero_const v p ht0 hgen hcoset c' (by simp [c']) hr0
            exact ⟨e, hve, fun _ => hndvd⟩
      · -- `¬ p ∣ (D + 1)`: peel leading monomial straight into `R`!
        let P_lo : Polynomial K₀ := P - Polynomial.monomial (D + 1) (P.coeff (D + 1))
        have hPlo_0 : P_lo.coeff 0 = 0 := by simp [P_lo, hP0, Polynomial.coeff_monomial]
        have hPlo_deg : P_lo.natDegree ≤ D := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro m hm
          by_cases hmD : m = D + 1
          · subst hmD; simp [P_lo, Polynomial.coeff_monomial]
          · have hm_gt : P.natDegree < m := by omega
            simp [P_lo, Polynomial.coeff_monomial, Ne.symm hmD,
              Polynomial.coeff_eq_zero_of_natDegree_lt hm_gt]
        obtain ⟨Q_lo, R_lo, hQlo0, hRlo0, hRlo_deg, hPlo_eq, _⟩ := ih P_lo hPlo_deg hPlo_0
        have hlead_ne : P.coeff (D + 1) ≠ 0 := by
          rw [← hDeq]
          refine Polynomial.leadingCoeff_ne_zero.mpr (fun h0 => ?_)
          rw [h0, Polynomial.natDegree_zero] at hDeq
          omega
        let R := Polynomial.monomial (D + 1) (P.coeff (D + 1)) + R_lo
        have hR_deg : R.natDegree = D + 1 := by
          apply le_antisymm
          · exact (Polynomial.natDegree_add_le _ _).trans
              (max_le (Polynomial.natDegree_monomial_le _) (hRlo_deg.trans (Nat.le_succ D)))
          · apply Polynomial.le_natDegree_of_ne_zero
            have hRlo_D1 : R_lo.coeff (D + 1) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            simp [R, Polynomial.coeff_monomial, hRlo_D1, hlead_ne]
        have hR_coeff : R.coeff (D + 1) = P.coeff (D + 1) := by
          have hRlo_D1 : R_lo.coeff (D + 1) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          simp [R, Polynomial.coeff_monomial, hRlo_D1]
        refine ⟨Q_lo, R, hQlo0, by simp [R, hRlo0, Polynomial.coeff_monomial], hR_deg.le, ?_, fun _ => ?_⟩
        · have hP_rec : P = Polynomial.monomial (D + 1) (P.coeff (D + 1)) + P_lo := by
            dsimp only [P_lo]; ring
          rw [hP_rec, hPlo_eq]; dsimp only [R]; ring
        · rw [hR_deg, hR_coeff]
          obtain ⟨e, hve⟩ := hgen (P.coeff (D + 1)) hlead_ne
          exact ⟨e, hve, fun hdvd => absurd hdvd hpD⟩

/-- **Unconditional Non-Compact Wild Artin–Schreier Polar Rigidity (All Primes $p \ge 2$):**
Over ANY char-`p` Henselian rank-1 valued field `(K₀, v, t)` with Cartier decomposition and
orthogonality (covering `F_p((t))` for ALL primes `p ≥ 2`):
For ANY polar polynomial `P ∈ U K₀[U]` (`P.coeff 0 = 0`), constant `b₀ : K₀`, and convergent tail
`g : ℕ → K₀` with `∀ M ≥ N, v (g M) < 1`:
If `P(t^(-M)) + b₀ + g M ∈ ℘(K₀)` for all `M ≥ N`, then:
1. `∃ Q : Polynomial K₀, Q.coeff 0 = 0 ∧ P = Q ^ p - Q` (the Cartier-reduced polar part vanishes!),
2. `∃ α₀ : K₀, α₀ ^ p - α₀ = b₀`! -/
theorem artinSchreier_laurentPoly_forall_small_implies_in_wp
    (v : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, v c = ((Units.mk0 (v t) ht0) ^ m : ValGroup Γ₀))
    (hcoset : ∀ (i j : Fin p) (a b : K₀), a ≠ 0 → b ≠ 0 →
      v a ^ p * v t ^ (i : ℕ) = v b ^ p * v t ^ (j : ℕ) → i = j)
    (hcartier : ∀ a : K₀, ∃ c : Fin p → K₀, a = ∑ i : Fin p, c i ^ p * t ^ (i : ℕ))
    (P : Polynomial K₀) (hP0 : P.coeff 0 = 0) (b₀ : K₀)
    (g : ℕ → K₀) (N : ℕ) (hg_lt : ∀ M ≥ N, v (g M) < 1)
    (hsmall : ∀ M ≥ N, ∃ x : K₀, x ^ p - x = P.eval ((t ^ M)⁻¹) + b₀ + g M) :
    (∃ Q : Polynomial K₀, Q.coeff 0 = 0 ∧ P = Q ^ p - Q) ∧
    (∃ α₀ : K₀, α₀ ^ p - α₀ = b₀) := by
  classical
  obtain ⟨Q, R, hQ0, hR0, _, hPeq, hRred⟩ :=
    polar_cartier_reduction v p ht0 hgen hcoset hcartier P.natDegree P le_rfl hP0
  have hR_small : ∀ M ≥ N, ∃ x : K₀, x ^ p - x = R.eval ((t ^ M)⁻¹) + b₀ + g M := by
    intro M hM
    obtain ⟨x, hx⟩ := hsmall M hM
    refine ⟨x - Q.eval ((t ^ M)⁻¹), ?_⟩
    rw [sub_pow_char]
    have hPQ : P.eval ((t ^ M)⁻¹) = (Q.eval ((t ^ M)⁻¹)) ^ p - Q.eval ((t ^ M)⁻¹) + R.eval ((t ^ M)⁻¹) := by
      rw [hPeq]; simp
    rw [hPQ] at hx
    calc x ^ p - Q.eval (t ^ M)⁻¹ ^ p - (x - Q.eval (t ^ M)⁻¹)
        = (x ^ p - x) - (Q.eval (t ^ M)⁻¹ ^ p - Q.eval (t ^ M)⁻¹) := by ring
      _ = R.eval (t ^ M)⁻¹ + b₀ + g M := by rw [hx]; ring
  have hR_zero : R = 0 := by
    by_contra hRne
    let D := R.natDegree
    have hD_pos : 0 < D := by
      by_contra h0
      have hD0 : D = 0 := by omega
      apply hRne
      ext k
      cases k with
      | zero => exact hR0
      | succ k => exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    obtain ⟨e, hve, hndvd_pD⟩ := hRred hRne
    have hex_B : ∃ B : ℤ, B ≤ 0 ∧ v b₀ ≤ (((Units.mk0 (v t) ht0) ^ B : ValGroup Γ₀) : Γ₀) ∧
        ∀ i ∈ R.support.erase D, v (R.coeff i) ≤ (((Units.mk0 (v t) ht0) ^ B : ValGroup Γ₀) : Γ₀) := by
      have hfin : ∀ (s : Finset ℕ), ∃ B : ℤ, B ≤ 0 ∧
          v b₀ ≤ (((Units.mk0 (v t) ht0) ^ B : ValGroup Γ₀) : Γ₀) ∧
          ∀ i ∈ s, v (R.coeff i) ≤ (((Units.mk0 (v t) ht0) ^ B : ValGroup Γ₀) : Γ₀) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          by_cases hb0 : b₀ = 0
          · exact ⟨0, le_rfl, by rw [hb0, Valuation.map_zero]; exact zero_le, by simp⟩
          · obtain ⟨eb, heb⟩ := hgen b₀ hb0
            refine ⟨min 0 eb, min_le_left _ _, ?_, by simp⟩
            rw [heb]
            rcases eq_or_lt_of_le (min_le_right 0 eb) with h | h
            · rw [h]
            · exact (zpow_val_lt v ht0 ht1 h).le
        | insert a s ha ihs =>
          obtain ⟨B, hB0, hBb, hBs⟩ := ihs
          by_cases hra : R.coeff a = 0
          · refine ⟨B, hB0, hBb, fun i hi => ?_⟩
            rcases Finset.mem_insert.mp hi with rfl | hmem
            · rw [hra, Valuation.map_zero]; exact zero_le
            · exact hBs i hmem
          · obtain ⟨ea, hea⟩ := hgen (R.coeff a) hra
            refine ⟨min B ea, (min_le_left _ _).trans hB0, ?_, fun i hi => ?_⟩
            · refine hBb.trans ?_
              rcases eq_or_lt_of_le (min_le_left B ea) with h | h
              · rw [h]
              · exact (zpow_val_lt v ht0 ht1 h).le
            · rcases Finset.mem_insert.mp hi with rfl | hmem
              · rw [hea]
                rcases eq_or_lt_of_le (min_le_right B ea) with h | h
                · rw [h]
                · exact (zpow_val_lt v ht0 ht1 h).le
              · refine (hBs i hmem).trans ?_
                rcases eq_or_lt_of_le (min_le_left B ea) with h | h
                · rw [h]
                · exact (zpow_val_lt v ht0 ht1 h).le
      exact hfin _
    obtain ⟨B, hB0, hBb, hBs⟩ := hex_B
    let M₀ : ℕ := max N ((e - B).toNat + e.toNat + 2)
    have hchoose : ∃ M : ℕ, M₀ ≤ M ∧ ¬ (p : ℤ) ∣ ((D : ℤ) * (M : ℤ) - e) := by
      by_cases hpD : p ∣ D
      · refine ⟨M₀, le_rfl, ?_⟩
        rintro ⟨q, hq⟩
        have hpD' : p ∣ R.natDegree := hpD
        obtain ⟨k, hk⟩ := hpD
        rw [hk, Nat.cast_mul] at hq
        exact hndvd_pD hpD' ⟨(k : ℤ) * (M₀ : ℤ) - q, by linarith⟩
      · by_cases hdvd : (p : ℤ) ∣ ((D : ℤ) * (M₀ : ℤ) - e)
        · refine ⟨M₀ + 1, Nat.le_succ _, ?_⟩
          rintro ⟨q₁, hq₁⟩
          obtain ⟨q₀, hq₀⟩ := hdvd
          have hdivZ : (p : ℤ) ∣ (D : ℤ) := ⟨q₁ - q₀, by push_cast at hq₁; linarith⟩
          exact hpD (Int.natCast_dvd_natCast.mp hdivZ)
        · exact ⟨M₀, le_rfl, hdvd⟩
    obtain ⟨M, hMM0, hndvd⟩ := hchoose
    have hMN : N ≤ M := (le_max_left _ _).trans hMM0
    have hM_big : e - B < (M : ℤ) ∧ e < (D : ℤ) * (M : ℤ) := by
      have h1 : ((e - B).toNat : ℤ) + (e.toNat : ℤ) + 2 ≤ (M : ℤ) := by
        have hle := (le_max_right N ((e - B).toNat + e.toNat + 2)).trans hMM0
        exact_mod_cast hle
      have hD1 : (1 : ℤ) ≤ (D : ℤ) := by omega
      have heM : e < (M : ℤ) := by omega
      have heBM : e - B < (M : ℤ) := by omega
      have hM_nonneg : (0 : ℤ) ≤ (M : ℤ) := Int.natCast_nonneg M
      refine ⟨heBM, ?_⟩
      calc e < (M : ℤ) := heM
        _ = 1 * (M : ℤ) := (one_mul _).symm
        _ ≤ (D : ℤ) * (M : ℤ) := mul_le_mul_of_nonneg_right hD1 hM_nonneg
    have hlead_val : v (R.coeff D * ((t ^ M)⁻¹) ^ D) =
        (((Units.mk0 (v t) ht0) ^ (e - (D : ℤ) * (M : ℤ)) : ValGroup Γ₀) : Γ₀) := by
      rw [Valuation.map_mul, Valuation.map_pow, map_inv₀, Valuation.map_pow, hve,
        val_inv_pow_eq_zpow v ht0 M D]
      have h3 : ((Units.mk0 (v t) ht0) ^ e : ValGroup Γ₀) *
          (Units.mk0 (v t) ht0) ^ (-((D : ℤ) * (M : ℤ))) =
          (Units.mk0 (v t) ht0) ^ (e - (D : ℤ) * (M : ℤ)) := by
        rw [← zpow_add, sub_eq_add_neg]
      exact_mod_cast h3
    have hpos_lead : 0 < v (R.coeff D * ((t ^ M)⁻¹) ^ D) := by
      rw [hlead_val]; exact zero_lt_iff.mpr ((Units.mk0 (v t) ht0) ^ (e - (D : ℤ) * (M : ℤ))).ne_zero
    have hrest_lt : v ((∑ i ∈ R.support.erase D, R.coeff i * ((t ^ M)⁻¹) ^ i) + b₀ + g M) <
        v (R.coeff D * ((t ^ M)⁻¹) ^ D) := by
      refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
      · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
        · have hsum_lt : ∀ (s : Finset ℕ),
              (∀ i ∈ s, v (R.coeff i * ((t ^ M)⁻¹) ^ i) < v (R.coeff D * ((t ^ M)⁻¹) ^ D)) →
              v (∑ i ∈ s, R.coeff i * ((t ^ M)⁻¹) ^ i) < v (R.coeff D * ((t ^ M)⁻¹) ^ D) := by
            intro s
            induction s using Finset.induction_on with
            | empty => intro _; simpa using hpos_lead
            | insert a s ha ihs =>
              intro hall
              rw [Finset.sum_insert ha]
              exact (v.map_add _ _).trans_lt (max_lt
                (hall a (Finset.mem_insert_self a s))
                (ihs fun i hi => hall i (Finset.mem_insert_of_mem hi)))
          refine hsum_lt _ fun i hi => ?_
          have hi_ne : i ≠ D := (Finset.mem_erase.mp hi).1
          have hi_le : i ≤ D := Polynomial.le_natDegree_of_mem_supp i (Finset.mem_of_mem_erase hi)
          have hi_lt : i < D := lt_of_le_of_ne hi_le hi_ne
          rw [hlead_val, Valuation.map_mul, Valuation.map_pow, map_inv₀, Valuation.map_pow,
            val_inv_pow_eq_zpow v ht0 M i]
          have hle1 : v (R.coeff i) * (((Units.mk0 (v t) ht0) ^ (-((i : ℤ) * (M : ℤ))) : ValGroup Γ₀) : Γ₀) ≤
              (((Units.mk0 (v t) ht0) ^ (B - (i : ℤ) * (M : ℤ)) : ValGroup Γ₀) : Γ₀) := by
            have hmul := mul_le_mul_of_nonneg_right (hBs i hi)
              (zero_le : (0 : Γ₀) ≤ (((Units.mk0 (v t) ht0) ^ (-((i : ℤ) * (M : ℤ))) : ValGroup Γ₀) : Γ₀))
            refine hmul.trans_eq ?_
            have h3 : ((Units.mk0 (v t) ht0) ^ B : ValGroup Γ₀) *
                (Units.mk0 (v t) ht0) ^ (-((i : ℤ) * (M : ℤ))) =
                (Units.mk0 (v t) ht0) ^ (B - (i : ℤ) * (M : ℤ)) := by
              rw [← zpow_add, sub_eq_add_neg]
            exact_mod_cast h3
          refine hle1.trans_lt (zpow_val_lt v ht0 ht1 ?_)
          have hiZ : (i : ℤ) + 1 ≤ (D : ℤ) := by omega
          nlinarith
        · rw [hlead_val]
          refine hBb.trans_lt (zpow_val_lt v ht0 ht1 ?_)
          have hD1 : (1 : ℤ) ≤ (D : ℤ) := by omega
          nlinarith
      · rw [hlead_val]
        refine (hg_lt M hMN).trans (by
          have h1 : (1 : Γ₀) = (((Units.mk0 (v t) ht0) ^ (0 : ℤ) : ValGroup Γ₀) : Γ₀) := by simp
          rw [h1]
          exact zpow_val_lt v ht0 ht1 (by linarith [hM_big.2]))
    have hval_tot : v (R.eval ((t ^ M)⁻¹) + b₀ + g M) =
        (((Units.mk0 (v t) ht0) ^ (-((D : ℤ) * (M : ℤ) - e)) : ValGroup Γ₀) : Γ₀) := by
      have hR_split : R.eval ((t ^ M)⁻¹) + b₀ + g M =
          R.coeff D * ((t ^ M)⁻¹) ^ D +
            ((∑ i ∈ R.support.erase D, R.coeff i * ((t ^ M)⁻¹) ^ i) + b₀ + g M) := by
        have hD_mem : D ∈ R.support := Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hRne)
        rw [Polynomial.eval_eq_sum, Polynomial.sum_def, ← Finset.add_sum_erase _ _ hD_mem]
        ring
      rw [hR_split, v.map_add_of_distinct_val hrest_lt.ne', max_eq_left hrest_lt.le, hlead_val]
      have heq_exp : e - (D : ℤ) * (M : ℤ) = -((D : ℤ) * (M : ℤ) - e) := by ring
      rw [heq_exp]
    obtain ⟨x, hx⟩ := hR_small M hMN
    exact not_mem_wp_of_neg_val_ndvd v p ht0 ht1 hgen (by linarith [hM_big.2]) hndvd hval_tot x hx
  refine ⟨⟨Q, hQ0, by rw [hPeq, hR_zero, add_zero]⟩, ?_⟩
  obtain ⟨x, hx⟩ := hR_small N le_rfl
  rw [hR_zero, Polynomial.eval_zero, zero_add] at hx
  -- By Henselian Artin–Schreier ball invariance (`v(g N) < 1`), `b₀ ∈ ℘(K₀)`!
  have hg_diff : v ((b₀ + g N) - b₀) < 1 := by simpa using hg_lt N le_rfl
  exact (henselian_artin_schreier_ball_invariance v p hg_diff).mp ⟨x, hx⟩

/-- **Corollary — Unconditional Non-Compact Transfer of ALL Polynomial Artin–Schreier $\forall_1 \exists_1$ Formulas:**
Over `(K₀, v, t)` (char-`p` Henselian rank-1 valued field with Cartier orthogonality, e.g. `F_p((t))`):
If `P : Polynomial K₀` satisfies `∀ y : K₀, ∃ x : K₀, x^p - x = P.eval y`, then `∃ Q : Polynomial K₀, P = Q^p - Q`!
Consequently, for **EVERY** field extension `σ : K₀ →+* M` (including `H*`),
`∀ y : M, ∃ x : M, x^p - x = (P.map σ).eval y` holds unconditionally! -/
theorem artinSchreier_poly_noncompact_transfer
    (v : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, v c = ((Units.mk0 (v t) ht0) ^ m : ValGroup Γ₀))
    (hcoset : ∀ (i j : Fin p) (a b : K₀), a ≠ 0 → b ≠ 0 →
      v a ^ p * v t ^ (i : ℕ) = v b ^ p * v t ^ (j : ℕ) → i = j)
    (hcartier : ∀ a : K₀, ∃ c : Fin p → K₀, a = ∑ i : Fin p, c i ^ p * t ^ (i : ℕ))
    (P : Polynomial K₀)
    (hall : ∀ y : K₀, ∃ x : K₀, x ^ p - x = P.eval y) :
    (∃ Q : Polynomial K₀, P = Q ^ p - Q) ∧
    ∀ {M : Type*} [Field M] (σ : K₀ →+* M) (y : M), ∃ x : M, x ^ p - x = (P.map σ).eval y := by
  let P₀ : Polynomial K₀ := P - Polynomial.C (P.coeff 0)
  have hP₀_0 : P₀.coeff 0 = 0 := by simp [P₀]
  have hsmall : ∀ M ≥ 0, ∃ x : K₀, x ^ p - x = P₀.eval ((t ^ M)⁻¹) + P.coeff 0 + 0 := by
    intro M _
    obtain ⟨x, hx⟩ := hall ((t ^ M)⁻¹)
    refine ⟨x, ?_⟩
    rw [hx]; simp [P₀]
  obtain ⟨⟨Q₀, _, hQ₀⟩, ⟨α₀, hα₀⟩⟩ :=
    artinSchreier_laurentPoly_forall_small_implies_in_wp v p ht0 ht1 hgen hcoset hcartier
      P₀ hP₀_0 (P.coeff 0) (fun _ => 0) 0 (fun _ _ => by simp) hsmall
  let Q : Polynomial K₀ := Q₀ + Polynomial.C α₀
  have hPQ : P = Q ^ p - Q := by
    have h1 : Q ^ p - Q = (Q₀ ^ p - Q₀) + Polynomial.C (α₀ ^ p - α₀) := by
      dsimp only [Q]
      rw [add_pow_char, ← Polynomial.C_pow, map_sub]
      ring
    rw [h1, ← hQ₀, hα₀]
    dsimp only [P₀]
    ring
  refine ⟨⟨Q, hPQ⟩, fun {M} _ σ y => ?_⟩
  refine ⟨(Q.map σ).eval y, ?_⟩
  rw [hPQ, Polynomial.map_sub, Polynomial.map_pow, Polynomial.eval_sub, Polynomial.eval_pow]

end WildForallExistsRigidity

/-! ## Section 4: Target 4B — Rational Rank, Abhyankar's Inequality, Exact Criterion & $\mathcal{O}_v$-Witness Preservation -/

section AbhyankarValuations

/-- The multiplicative value subgroup `Γ_w(F) ≤ ValGroup Γ₀` of a valued field `(F, w)`. -/
def valSubgroup {F : Type*} [Field F] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (w : Valuation F Γ₀) : Subgroup (ValGroup Γ₀) where
  carrier := { γ : ValGroup Γ₀ | ∃ x : F, w x = (γ : Γ₀) }
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro a b ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x * y, by rw [Valuation.map_mul, hx, hy]; rfl⟩
  inv_mem' := by
    rintro a ⟨x, hx⟩
    exact ⟨x⁻¹, by rw [map_inv₀, hx]; exact (Units.val_inv_eq_inv_val a).symm⟩

/-- The rational rank `rat.rk(w|_F) := dim_ℚ(Γ_w(F) ⊗ ℚ) = Module.rank ℤ (Additive (valSubgroup w))`. -/
noncomputable def valRatRk {F : Type*} [Field F] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (w : Valuation F Γ₀) : Cardinal :=
  Module.rank ℤ (Additive (valSubgroup w))

/-- Bridge: any `ℤ`-linearly independent family in `Additive (valSubgroup w)` gives pairwise distinct
monomial valuations over a trivial base `K₀`, hence is **algebraically independent** over `K₀`! -/
theorem algIndep_of_val_zlinindep
    {K₀ F : Type*} [Field K₀] [Field F] [Algebra K₀ F]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (w : Valuation F Γ₀)
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1)
    {ι : Type*} (x : ι → F) (hx_ne : ∀ i : ι, w (x i) ≠ 0)
    (hind : LinearIndependent ℤ
      (fun i : ι => Additive.ofMul (⟨Units.mk0 (w (x i)) (hx_ne i), ⟨x i, rfl⟩⟩ : valSubgroup w))) :
    AlgebraicIndependent K₀ x := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hp_ne
  have hsupp_ne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp_ne
  let term (s : ι →₀ ℕ) : F := algebraMap K₀ F (p.coeff s) * s.prod (fun i e => x i ^ e)
  have hval_term : ∀ s ∈ p.support, w (term s) = s.prod (fun i e => w (x i) ^ e) := by
    intro s hs
    have hc_ne : p.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    dsimp only [term]
    rw [Valuation.map_mul, htriv _ hc_ne, one_mul, Finsupp.prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => Valuation.map_pow w (x i) (s i)
  have hdistinct : ∀ s₁ ∈ p.support, ∀ s₂ ∈ p.support, s₁ ≠ s₂ → w (term s₁) ≠ w (term s₂) := by
    intro s₁ hs₁ s₂ hs₂ hne heq
    rw [hval_term s₁ hs₁, hval_term s₂ hs₂] at heq
    let S : Finset ι := s₁.support ∪ s₂.support
    let c : ι → ℤ := fun i => (s₁ i : ℤ) - (s₂ i : ℤ)
    let v : ι → Additive (valSubgroup w) :=
      fun i => Additive.ofMul (⟨Units.mk0 (w (x i)) (hx_ne i), ⟨x i, rfl⟩⟩ : valSubgroup w)
    have hsum0 : ∑ i ∈ S, c i • v i = 0 := by
      apply Additive.toMul.injective
      rw [toMul_sum, toMul_zero]
      apply Subtype.ext
      apply Units.ext
      have hprod_toMul :
          ((∏ i ∈ S, (c i • v i).toMul : valSubgroup w) : ValGroup Γ₀) =
            (∏ i ∈ S, (Units.mk0 (w (x i)) (hx_ne i)) ^ (s₁ i)) *
            (∏ i ∈ S, (Units.mk0 (w (x i)) (hx_ne i)) ^ (s₂ i))⁻¹ := by
        change (valSubgroup w).subtype (∏ i ∈ S, (c i • v i).toMul) = _
        rw [map_prod, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        change ((c i • v i).toMul : valSubgroup w).1 = _
        rw [toMul_zsmul]
        change (Units.mk0 (w (x i)) (hx_ne i)) ^ ((s₁ i : ℤ) - (s₂ i : ℤ)) = _
        rw [zpow_sub, zpow_natCast, zpow_natCast]
      change (((∏ i ∈ S, (c i • v i).toMul : valSubgroup w) : ValGroup Γ₀) : Γ₀) = 1
      rw [hprod_toMul]
      have hval_S : ∀ (s : ι →₀ ℕ), s.support ⊆ S →
          (((∏ i ∈ S, (Units.mk0 (w (x i)) (hx_ne i)) ^ (s i) : ValGroup Γ₀) : Γ₀)) =
            s.prod (fun i e => w (x i) ^ e) := by
        intro s hsub
        change (Units.coeHom Γ₀) (∏ i ∈ S, (Units.mk0 (w (x i)) (hx_ne i)) ^ (s i)) = _
        rw [map_prod, Finsupp.prod, ← Finset.prod_subset hsub]
        · refine Finset.prod_congr rfl fun i _ => by simp
        · intro i _ hi_not
          have h0 : s i = 0 := Finsupp.notMem_support_iff.mp hi_not
          simp [h0]
      have hU_eq : (∏ i ∈ S, (Units.mk0 (w (x i)) (hx_ne i)) ^ (s₁ i) : ValGroup Γ₀) =
          (∏ i ∈ S, (Units.mk0 (w (x i)) (hx_ne i)) ^ (s₂ i) : ValGroup Γ₀) := by
        apply Units.ext
        rw [hval_S s₁ Finset.subset_union_left, hval_S s₂ Finset.subset_union_right]
        exact heq
      rw [hU_eq, mul_inv_cancel]
      rfl
    have hc0 := linearIndependent_iff'.mp hind S c hsum0
    apply hne
    ext i
    by_cases hi : i ∈ S
    · have hci := hc0 i hi
      dsimp only [c] at hci
      omega
    · have h1 : i ∉ s₁.support := fun h => hi (Finset.mem_union_left _ h)
      have h2 : i ∉ s₂.support := fun h => hi (Finset.mem_union_right _ h)
      rw [Finsupp.notMem_support_iff.mp h1, Finsupp.notMem_support_iff.mp h2]
  obtain ⟨s₀, hs₀_mem, hs₀_max⟩ := Finset.exists_max_image p.support (fun s => w (term s)) hsupp_ne
  have hs₀_pos : 0 < w (term s₀) := by
    rw [hval_term s₀ hs₀_mem, Finsupp.prod]
    exact Finset.prod_pos fun i _ => pow_pos (zero_lt_iff.mpr (hx_ne i)) _
  have hrest_lt : w (∑ s ∈ p.support.erase s₀, term s) < w (term s₀) := by
    have hsum_lt : ∀ (t : Finset (ι →₀ ℕ)),
        (∀ s ∈ t, w (term s) < w (term s₀)) → w (∑ s ∈ t, term s) < w (term s₀) := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; simpa using hs₀_pos
      | insert a t ha iht =>
        intro hall
        rw [Finset.sum_insert ha]
        exact (w.map_add _ _).trans_lt (max_lt
          (hall a (Finset.mem_insert_self a t))
          (iht fun s hs => hall s (Finset.mem_insert_of_mem hs)))
    refine hsum_lt _ fun s hs => ?_
    have hs_ne : s ≠ s₀ := (Finset.mem_erase.mp hs).1
    have hs_mem : s ∈ p.support := Finset.mem_of_mem_erase hs
    exact lt_of_le_of_ne (hs₀_max s hs_mem) (hdistinct s hs_mem s₀ hs₀_mem hs_ne)
  have haeval_sum : MvPolynomial.aeval x p = term s₀ + ∑ s ∈ p.support.erase s₀, term s := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, ← Finset.add_sum_erase _ _ hs₀_mem]
    rfl
  have hw0 : w (MvPolynomial.aeval x p) = w (term s₀) := by
    rw [haeval_sum, w.map_add_of_distinct_val hrest_lt.ne', max_eq_left hrest_lt.le]
  rw [hp, Valuation.map_zero] at hw0
  exact hs₀_pos.ne hw0

/-- **Abhyankar's Inequality for Trivial-Base Valuations (`rat.rk(w|_F) ≤ trdeg_{K₀} F`):**
For ANY field extension `F / K₀` and ANY valuation `w` on `F` trivial on `K₀`:
$$\operatorname{rat.rk}(\Gamma_w(F)) \le \operatorname{trdeg}_{K_0} F.$$ -/
theorem abhyankar_inequality
    {K₀ : Type*} [Field K₀] {F : Type u} [Field F] [Algebra K₀ F]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (w : Valuation F Γ₀)
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1) :
    Cardinal.lift.{u} (valRatRk w) ≤ Cardinal.lift.{v} (Algebra.trdeg K₀ F) := by
  classical
  unfold valRatRk
  rw [Module.rank_def, Cardinal.lift_iSup Cardinal.bddAbove_of_small]
  refine ciSup_le fun ⟨s, hs⟩ => ?_
  have hex : ∀ g : s, ∃ x : F, w x = ((g.1.toMul : valSubgroup w) : ValGroup Γ₀) :=
    fun g => g.1.toMul.2
  choose x hx using hex
  have hx_ne : ∀ g : s, w (x g) ≠ 0 := fun g => by
    rw [hx g]; exact ((g.1.toMul : valSubgroup w) : ValGroup Γ₀).ne_zero
  have hind : LinearIndependent ℤ
      (fun g : s => Additive.ofMul (⟨Units.mk0 (w (x g)) (hx_ne g), ⟨x g, rfl⟩⟩ : valSubgroup w)) := by
    have heq : (fun g : s => Additive.ofMul
        (⟨Units.mk0 (w (x g)) (hx_ne g), ⟨x g, rfl⟩⟩ : valSubgroup w)) = fun g : s => g.1 := by
      funext g
      apply Additive.toMul.injective
      apply Subtype.ext
      apply Units.ext
      simpa using hx g
    rw [heq]
    exact hs
  have halg : AlgebraicIndependent K₀ x := algIndep_of_val_zlinindep w htriv x hx_ne hind
  exact halg.lift_cardinalMk_le_trdeg

/-- **Torsion Lemma for Algebraic Extensions:**
If `y ∈ F^\times` is algebraic over a subfield `E ≤ F`, then `∃ n > 0` such that
`w(y)^n ∈ valSubgroup (w|_E)`! -/
theorem val_pow_mem_base_of_isAlgebraic
    {K₀ F : Type*} [Field K₀] [Field F] [Algebra K₀ F]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (w : Valuation F Γ₀) (E : IntermediateField K₀ F)
    {y : F} (hy0 : y ≠ 0) (halg : IsAlgebraic E y) :
    ∃ n : ℕ, 0 < n ∧
      (Units.mk0 (w y) ((Valuation.ne_zero_iff w).mpr hy0)) ^ n ∈ valSubgroup (w.comap E.val.toRingHom) := by
  classical
  obtain ⟨f, hf_ne, hf_eval⟩ := halg
  have hsupp_ne : f.support.Nonempty := Polynomial.support_nonempty.mpr hf_ne
  let term (j : ℕ) : F := (f.coeff j : F) * y ^ j
  obtain ⟨j₀, hj₀_mem, hj₀_max⟩ := Finset.exists_max_image f.support (fun j => w (term j)) hsupp_ne
  have hj₀_ne : f.coeff j₀ ≠ 0 := Polynomial.mem_support_iff.mp hj₀_mem
  have hj₀_pos : 0 < w (term j₀) := by
    dsimp only [term]
    rw [Valuation.map_mul, Valuation.map_pow]
    have h1 : (f.coeff j₀ : F) ≠ 0 := fun h0 => hj₀_ne (Subtype.ext h0)
    exact mul_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h1))
      (pow_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hy0)) j₀)
  -- There MUST exist `j₁ ∈ f.support.erase j₀` achieving the exact same max valuation!
  have hex_tie : ∃ j₁ ∈ f.support.erase j₀, w (term j₁) = w (term j₀) := by
    by_contra hno
    push Not at hno
    have hrest_lt : w (∑ j ∈ f.support.erase j₀, term j) < w (term j₀) := by
      have hsum_lt : ∀ (t : Finset ℕ),
          (∀ j ∈ t, w (term j) < w (term j₀)) → w (∑ j ∈ t, term j) < w (term j₀) := by
        intro t
        induction t using Finset.induction_on with
        | empty => intro _; simpa using hj₀_pos
        | insert a t ha iht =>
          intro hall
          rw [Finset.sum_insert ha]
          exact (w.map_add _ _).trans_lt (max_lt
            (hall a (Finset.mem_insert_self a t))
            (iht fun j hj => hall j (Finset.mem_insert_of_mem hj)))
      refine hsum_lt _ fun j hj => lt_of_le_of_ne (hj₀_max j (Finset.mem_of_mem_erase hj)) (hno j hj)
    have hsum : Polynomial.aeval y f = term j₀ + ∑ j ∈ f.support.erase j₀, term j := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
        ← Finset.add_sum_erase _ _ hj₀_mem]
      rfl
    have hw_eval : w (Polynomial.aeval y f) = w (term j₀) := by
      rw [hsum, w.map_add_of_distinct_val hrest_lt.ne', max_eq_left hrest_lt.le]
    rw [hf_eval, Valuation.map_zero] at hw_eval
    exact hj₀_pos.ne hw_eval
  obtain ⟨j₁, hj₁_erase, hj₁_eq⟩ := hex_tie
  have hj₁_ne_j₀ : j₁ ≠ j₀ := (Finset.mem_erase.mp hj₁_erase).1
  have hj₁_coeff : f.coeff j₁ ≠ 0 := Polynomial.mem_support_iff.mp (Finset.mem_of_mem_erase hj₁_erase)
  have hc0_F : (f.coeff j₀ : F) ≠ 0 := fun h => hj₀_ne (Subtype.ext h)
  have hc1_F : (f.coeff j₁ : F) ≠ 0 := fun h => hj₁_coeff (Subtype.ext h)
  dsimp only [term] at hj₁_eq
  rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow] at hj₁_eq
  rcases lt_or_gt_of_ne hj₁_ne_j₀ with hlt | hgt
  · refine ⟨j₀ - j₁, Nat.sub_pos_of_lt hlt, ⟨f.coeff j₁ / f.coeff j₀, ?_⟩⟩
    change w ((f.coeff j₁ : F) / (f.coeff j₀ : F)) = (w y) ^ (j₀ - j₁)
    rw [map_div₀, div_eq_iff ((Valuation.ne_zero_iff w).mpr hc0_F)]
    have hpow : w y ^ j₀ = w y ^ (j₀ - j₁) * w y ^ j₁ := by
      rw [← pow_add, Nat.sub_add_cancel hlt.le]
    have hmul : w (f.coeff j₁ : F) * w y ^ j₁ = (w y ^ (j₀ - j₁) * w (f.coeff j₀ : F)) * w y ^ j₁ := by
      rw [hj₁_eq, hpow, ← mul_assoc, mul_comm (w (f.coeff j₀ : F))]
    exact mul_right_cancel₀ (pow_ne_zero j₁ ((Valuation.ne_zero_iff w).mpr hy0)) hmul
  · refine ⟨j₁ - j₀, Nat.sub_pos_of_lt hgt, ⟨f.coeff j₀ / f.coeff j₁, ?_⟩⟩
    change w ((f.coeff j₀ : F) / (f.coeff j₁ : F)) = (w y) ^ (j₁ - j₀)
    rw [map_div₀, div_eq_iff ((Valuation.ne_zero_iff w).mpr hc1_F)]
    have hpow : w y ^ j₁ = w y ^ (j₁ - j₀) * w y ^ j₀ := by
      rw [← pow_add, Nat.sub_add_cancel hgt.le]
    have hmul : w (f.coeff j₀ : F) * w y ^ j₀ = (w y ^ (j₁ - j₀) * w (f.coeff j₁ : F)) * w y ^ j₀ := by
      rw [← hj₁_eq, hpow, ← mul_assoc, mul_comm (w (f.coeff j₁ : F))]
    exact mul_right_cancel₀ (pow_ne_zero j₀ ((Valuation.ne_zero_iff w).mpr hy0)) hmul

/-- **Exact Rational-Rank Preservation under Algebraic Extensions (`rat.rk(w|_F) = rat.rk(w|_E)`):**
Whenever `F / E` is algebraic, `Γ_w(F) / Γ_w(E)` is torsion, hence `valRatRk w = valRatRk (w|_E)`! -/
theorem valRatRk_eq_of_isAlgebraic
    {K₀ F : Type*} [Field K₀] [Field F] [Algebra K₀ F]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (w : Valuation F Γ₀) (E : IntermediateField K₀ F)
    (halg : Algebra.IsAlgebraic E F) :
    valRatRk w = valRatRk (w.comap E.val.toRingHom) := by
  classical
  let wE := w.comap E.val.toRingHom
  apply le_antisymm
  · -- `valRatRk w ≤ valRatRk wE` by scaling each generator of an independent set into `valSubgroup wE`!
    unfold valRatRk
    rw [Module.rank_def]
    refine ciSup_le fun ⟨s, hs⟩ => ?_
    have hex_n : ∀ g : s, ∃ n : ℕ, 0 < n ∧
        ((g.1.toMul : valSubgroup w) : ValGroup Γ₀) ^ n ∈ valSubgroup wE := by
      intro g
      obtain ⟨y, hy⟩ := g.1.toMul.2
      have hy0 : y ≠ 0 := (Valuation.ne_zero_iff w).mp (by rw [hy]; exact (g.1.toMul : ValGroup Γ₀).ne_zero)
      obtain ⟨n, hn, hmem⟩ := val_pow_mem_base_of_isAlgebraic w E hy0 (halg.isAlgebraic y)
      refine ⟨n, hn, ?_⟩
      have hU : Units.mk0 (w y) ((Valuation.ne_zero_iff w).mpr hy0) = (g.1.toMul : ValGroup Γ₀) :=
        Units.ext hy
      rwa [← hU]
    choose n hn_pos hn_mem using hex_n
    let v : s → Additive (valSubgroup wE) :=
      fun g => Additive.ofMul (⟨((g.1.toMul : valSubgroup w) : ValGroup Γ₀) ^ n g, hn_mem g⟩ : valSubgroup wE)
    have hv_ind : LinearIndependent ℤ v := by
      rw [linearIndependent_iff']
      intro t c hc g hg
      have hsumF : ∑ i ∈ t, (c i * (n i : ℤ)) • i.1 = 0 := by
        apply Additive.toMul.injective
        rw [toMul_sum, toMul_zero]
        apply Subtype.ext
        have hsumE := congrArg Additive.toMul hc
        rw [toMul_sum, toMul_zero] at hsumE
        have hvalE := congrArg (valSubgroup wE).subtype hsumE
        rw [map_prod, map_one] at hvalE
        change (valSubgroup w).subtype (∏ i ∈ t, ((c i * (n i : ℤ)) • i.1).toMul) = 1
        rw [map_prod, ← hvalE]
        refine Finset.prod_congr rfl fun i _ => ?_
        change (((c i * (n i : ℤ)) • i.1).toMul : valSubgroup w).1 = ((c i • v i).toMul : valSubgroup wE).1
        rw [toMul_zsmul, toMul_zsmul]
        change ((i.1.toMul : valSubgroup w) : ValGroup Γ₀) ^ (c i * (n i : ℤ)) =
          (((i.1.toMul : valSubgroup w) : ValGroup Γ₀) ^ n i) ^ c i
        rw [← zpow_natCast, ← zpow_mul, mul_comm]
      have hmul0 : c g * (n g : ℤ) = 0 := linearIndependent_iff'.mp hs t (fun i => c i * (n i : ℤ)) hsumF g hg
      have hng_ne : (n g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (hn_pos g).ne'
      exact (mul_eq_zero.mp hmul0).resolve_right hng_ne
    exact hv_ind.cardinal_le_rank
  · -- `valRatRk wE ≤ valRatRk w` via the canonical injective inclusion `valSubgroup wE ↪ valSubgroup w`!
    let incl : Additive (valSubgroup wE) →ₗ[ℤ] Additive (valSubgroup w) :=
      { toFun := fun a => Additive.ofMul ⟨a.toMul.1, by
          obtain ⟨e, he⟩ := a.toMul.2
          exact ⟨e.1, he⟩⟩
        map_add' := fun a b => rfl
        map_smul' := fun n a => by
          apply Additive.toMul.injective
          apply Subtype.ext
          change (a.toMul.1) ^ n = ((n • a).toMul : valSubgroup wE).1
          rw [toMul_zsmul]
          rfl }
    have hinj : Function.Injective incl := by
      intro a b hab
      apply Additive.toMul.injective
      apply Subtype.ext
      have h1 := congrArg (fun z : Additive (valSubgroup w) => z.toMul.1) hab
      exact h1
    exact LinearMap.rank_le_of_injective incl hinj

/-- **Exact Abhyankar Valuation Criterion (with Residue Field `K₀`):**
A valuation `w` on an extension `F / K₀` (trivial on `K₀`, residue field `k_w(F) = K₀`, so
`trdeg_{K₀} k_w(F) = 0`) is **Abhyankar** iff equality holds in Abhyankar's inequality:
$$\operatorname{rat.rk}(\Gamma_w(F)) = \operatorname{trdeg}_{K_0} F.$$ -/
def IsAbhyankarVal (K₀ : Type u) [Field K₀] (F : Type u) [Field F] [Algebra K₀ F]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation F Γ₀) : Prop :=
  (∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1) ∧
  (∀ x : F, w x ≤ 1 → ∃ c : K₀, w (x - algebraMap K₀ F c) < 1) ∧
  Cardinal.lift.{u} (valRatRk w) = Cardinal.lift.{v} (Algebra.trdeg K₀ F)

/-- **Exact Preservation of the Abhyankar Property under Algebraic Extensions:**
If `E ≤ F` is an algebraic extension inside `(M, w)` with `w` trivial on `K₀` and residue field `K₀`,
then `F` is Abhyankar over `K₀` **IF AND ONLY IF** `E` is Abhyankar over `K₀`! -/
theorem isAbhyankar_iff_of_isAlgebraic
    {K₀ M : Type u} [Field K₀] [Field M] [Algebra K₀ M]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (w : Valuation M Γ₀)
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ M c) = 1)
    (hres : ∀ a : M, w a ≤ 1 → ∃ c : K₀, w (a - algebraMap K₀ M c) < 1)
    (E F : IntermediateField K₀ M) (hEF : E ≤ F)
    (halg : ∀ y : F, IsAlgebraic E y.1) :
    IsAbhyankarVal K₀ F (w.comap F.val.toRingHom) ↔
      IsAbhyankarVal K₀ E (w.comap E.val.toRingHom) := by
  let EF : IntermediateField K₀ F :=
    { carrier := { y : F | y.1 ∈ E }
      mul_mem' := fun hx hy => E.mul_mem hx hy
      add_mem' := fun hx hy => E.add_mem hx hy
      inv_mem' := fun _ hx => E.inv_mem hx
      algebraMap_mem' := fun c => E.algebraMap_mem c }
  have hEF_alg : Algebra.IsAlgebraic EF F := by
    rw [Algebra.isAlgebraic_def]
    intro y
    obtain ⟨f, hf_ne, hf_eval⟩ := halg y
    let eEquiv : E ≃+* EF :=
      { toFun := fun a => ⟨⟨a.1, hEF a.2⟩, a.2⟩
        invFun := fun b => ⟨b.1.1, b.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl }
    refine ⟨f.map eEquiv.toRingHom, ?_, ?_⟩
    · intro h0
      exact hf_ne (Polynomial.map_injective eEquiv.toRingHom eEquiv.injective (h0.trans (Polynomial.map_zero _).symm))
    · apply F.val.injective
      rw [map_zero]
      have hcomm : ∀ q : Polynomial E,
          F.val (Polynomial.aeval y (q.map eEquiv.toRingHom)) = Polynomial.aeval y.1 q := by
        intro q
        induction q using Polynomial.induction_on' with
        | add q₁ q₂ ih₁ ih₂ => simp only [Polynomial.map_add, map_add, ih₁, ih₂]
        | monomial j c => simp [Polynomial.map_monomial, Polynomial.aeval_monomial, eEquiv]
      change F.val (Polynomial.aeval y (f.map eEquiv.toRingHom)) = 0
      rw [hcomm f, hf_eval]
  have hequiv : EF ≃ₐ[K₀] E :=
    { toFun := fun b => ⟨b.1.1, b.2⟩
      invFun := fun a => ⟨⟨a.1, hEF a.2⟩, a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have htrdeg : Algebra.trdeg K₀ F = Algebra.trdeg K₀ E := by
    have hadd := trdeg_add_eq K₀ EF (A := F)
    rw [trdeg_eq_zero_iff.mpr hEF_alg, add_zero] at hadd
    rw [← hadd, hequiv.trdeg_eq]
  have hrat : valRatRk (w.comap F.val.toRingHom) = valRatRk (w.comap E.val.toRingHom) := by
    rw [valRatRk_eq_of_isAlgebraic (w.comap F.val.toRingHom) EF hEF_alg]
    -- `valSubgroup ((w.comap F).comap EF)` equals `valSubgroup (w.comap E)` literally!
    have hsub_eq : valSubgroup ((w.comap F.val.toRingHom).comap EF.val.toRingHom) =
        valSubgroup (w.comap E.val.toRingHom) := by
      ext γ
      constructor
      · rintro ⟨⟨⟨x, hxF⟩, hxE⟩, hx⟩; exact ⟨⟨x, hxE⟩, hx⟩
      · rintro ⟨⟨x, hxE⟩, hx⟩; exact ⟨⟨⟨x, hEF hxE⟩, hxE⟩, hx⟩
    unfold valRatRk
    rw [hsub_eq]
  have htrivF : ∀ c : K₀, c ≠ 0 → (w.comap F.val.toRingHom) (algebraMap K₀ F c) = 1 :=
    fun c hc => htriv c hc
  have hresF : ∀ x : F, (w.comap F.val.toRingHom) x ≤ 1 →
      ∃ c : K₀, (w.comap F.val.toRingHom) (x - algebraMap K₀ F c) < 1 := fun x hx => hres x.1 hx
  have htrivE : ∀ c : K₀, c ≠ 0 → (w.comap E.val.toRingHom) (algebraMap K₀ E c) = 1 :=
    fun c hc => htriv c hc
  have hresE : ∀ x : E, (w.comap E.val.toRingHom) x ≤ 1 →
      ∃ c : K₀, (w.comap E.val.toRingHom) (x - algebraMap K₀ E c) < 1 := fun x hx => hres x.1 hx
  exact ⟨fun h => ⟨htrivE, hresE, by rw [← hrat, ← htrdeg]; exact h.2.2⟩,
    fun h => ⟨htrivF, hresF, by rw [hrat, htrdeg]; exact h.2.2⟩⟩

/-- **Headline Target 4B Theorem 1 — Exact Preservation of the Abhyankar Property under $\mathcal{O}_v$-Witness Adjunction:**
Adjoining ANY finite family `w_wit : Fin r → M` of `ℓ_i`-th root valuation witnesses
(`w_wit i ^ ℓ_i ∈ K₀(x̄)`, `ℓ_i ≠ 0`) preserves the Abhyankar property **EXACTLY (`↔`)**:
$$K_0(\bar x, \bar w) \text{ is Abhyankar over } K_0 \;\Longleftrightarrow\; K_0(\bar x) \text{ is Abhyankar over } K_0.$$ -/
theorem isAbhyankar_adjoin_valWitnesses_iff
    {K₀ M : Type u} [Field K₀] [Field M] [Algebra K₀ M]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (w : Valuation M Γ₀)
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ M c) = 1)
    (hres : ∀ a : M, w a ≤ 1 → ∃ c : K₀, w (a - algebraMap K₀ M c) < 1)
    {d r : ℕ} (x : Fin d → M) (w_wit : Fin r → M)
    (hpow : ∀ i : Fin r, ∃ ℓ : ℕ, ℓ ≠ 0 ∧
      w_wit i ^ ℓ ∈ IntermediateField.adjoin K₀ (Set.range x)) :
    IsAbhyankarVal K₀ (IntermediateField.adjoin K₀ (Set.range x ∪ Set.range w_wit))
      (w.comap (IntermediateField.adjoin K₀ (Set.range x ∪ Set.range w_wit)).val.toRingHom)
    ↔
    IsAbhyankarVal K₀ (IntermediateField.adjoin K₀ (Set.range x))
      (w.comap (IntermediateField.adjoin K₀ (Set.range x)).val.toRingHom) := by
  let E := IntermediateField.adjoin K₀ (Set.range x)
  let F := IntermediateField.adjoin K₀ (Set.range x ∪ Set.range w_wit)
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
  refine isAbhyankar_iff_of_isAlgebraic w htriv hres E F hEF fun y => ?_
  have hyA : y.1 ∈ A := hFA y.1 y.2
  obtain ⟨f, hf_ne, hf_eval⟩ := hAlg.isAlgebraic ⟨y.1, hyA⟩
  refine ⟨f, hf_ne, ?_⟩
  have hval := congrArg A.val hf_eval
  rw [map_zero, ← Polynomial.aeval_algHom_apply] at hval
  exact hval

/-- **Headline Target 4B Theorem 2 — Abhyankar-Preserving $\mathcal{L}_{\mathrm{val}}(t)$-to-Pure-Ring Elimination (ALL `d ≥ 1`!):**
Every quantifier-free $\mathcal{L}_{\mathrm{val}}(t)$-formula `φ(σ(ȳ), x̄)` realized in `(M, vM, tM)`
by an **Abhyankar tuple** `x̄ : Fin d → M` eliminates via `PosLUBarrier.ValQFFormula.elim_to_ringSystem`
to a finite pure-ring polynomial system `(eqs, neqs)` over `K₀` whose witness field `F = K₀(x̄, w̄)` is
**finitely generated AND Abhyankar** over `K₀` with residue field `k_{w_F} = K₀` (separable over `K₀`)
and `trdeg_{K₀} F ≤ d` — matching the EXACT hypotheses of Knaf–Kuhlmann (2005, Thm. 1.1) in ALL `d ≥ 1`! -/
theorem abhyankar_elim_to_ringSystem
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
    (hM_max_grp : ∀ γ : ValGroup ΓM, γ < 1 → γ ≤ Units.mk0 (vM (algebraMap K₀ M t₀)) htM_ne)
    (htriv : ∀ c : K₀, c ≠ 0 →
      stdCoarsen vM htM_ne (Units.val_lt_val.mp htM_lt) hM_max_grp (algebraMap K₀ M c) = 1)
    (hres : ∀ a : M, stdCoarsen vM htM_ne (Units.val_lt_val.mp htM_lt) hM_max_grp a ≤ 1 →
      ∃ c : K₀, stdCoarsen vM htM_ne (Units.val_lt_val.mp htM_lt) hM_max_grp (a - algebraMap K₀ M c) < 1)
    {m d : ℕ} (y : Fin m → K₀) (x : Fin d → M) (φ : ValQFFormula m d)
    (hAbh : IsAbhyankarVal K₀ (IntermediateField.adjoin K₀ (Set.range x))
      ((stdCoarsen vM htM_ne (Units.val_lt_val.mp htM_lt) hM_max_grp).comap
        (IntermediateField.adjoin K₀ (Set.range x)).val.toRingHom))
    (hφ : φ.eval vM (algebraMap K₀ M t₀) (algebraMap K₀ M ∘ y) x) :
    ∃ (r : ℕ) (w_wit : Fin r → M)
      (eqs neqs : List (MvPolynomial (Fin d ⊕ Fin r) K₀)),
      IsAbhyankarVal K₀ (IntermediateField.adjoin K₀ (Set.range x ∪ Set.range w_wit))
        ((stdCoarsen vM htM_ne (Units.val_lt_val.mp htM_lt) hM_max_grp).comap
          (IntermediateField.adjoin K₀ (Set.range x ∪ Set.range w_wit)).val.toRingHom) ∧
      Algebra.trdeg K₀ (IntermediateField.adjoin K₀ (Set.range x ∪ Set.range w_wit)) ≤ (d : Cardinal.{u}) ∧
      (∀ f ∈ eqs, MvPolynomial.aeval (Sum.elim x w_wit) f = 0) ∧
      (∀ g ∈ neqs, MvPolynomial.aeval (Sum.elim x w_wit) g ≠ 0) ∧
      (∀ (x' : Fin d → K₀) (w' : Fin r → K₀),
        (∀ f ∈ eqs, MvPolynomial.aeval (Sum.elim x' w') f = 0) →
        (∀ g ∈ neqs, MvPolynomial.aeval (Sum.elim x' w') g ≠ 0) →
        φ.eval v₀ t₀ y x') := by
  obtain ⟨r, w_wit, eqs, neqs, hpow, heqs, hneqs, hback⟩ :=
    ValQFFormula.elim_to_ringSystem v₀ vM p ht₀_ne ht₀_lt ht₀_max htM_ne htM_lt htM_max
      y x φ true (iff_of_true hφ rfl)
  have hpow' : ∀ i : Fin r, ∃ ℓ : ℕ, ℓ ≠ 0 ∧ w_wit i ^ ℓ ∈ IntermediateField.adjoin K₀ (Set.range x) :=
    fun i => ⟨valDefExp p, valDefExp_ne_zero p, hpow i⟩
  refine ⟨r, w_wit, eqs, neqs, ?_, trdeg_adjoin_valWitnesses_le x w_wit hpow', heqs, hneqs,
    fun x' w' he hn => (hback x' w' he hn).mpr rfl⟩
  exact (isAbhyankar_adjoin_valWitnesses_iff
    (stdCoarsen vM htM_ne (Units.val_lt_val.mp htM_lt) hM_max_grp) htriv hres x w_wit hpow').mpr hAbh

end AbhyankarValuations

/-! ## Section 5: Target 4B — Positive All-$d$ Abhyankar Taxonomy vs. Cartier-Depth-2 & Rank-1 Obstructions -/

section AbhyankarTaxonomy

/-- **Class 0 — Every `trdeg ≤ 1` Extension with Residue Field `K₀` is Automatically Abhyankar:** -/
theorem isAbhyankar_of_trdeg_le_one
    {K₀ F : Type u} [Field K₀] [Field F] [Algebra K₀ F]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (w : Valuation F Γ₀)
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1)
    (hres : ∀ x : F, w x ≤ 1 → ∃ c : K₀, w (x - algebraMap K₀ F c) < 1)
    (htrdeg : Algebra.trdeg K₀ F ≤ 1) :
    IsAbhyankarVal K₀ F w := by
  refine ⟨htriv, hres, ?_⟩
  apply le_antisymm (abhyankar_inequality w htriv)
  by_cases h0 : Algebra.trdeg K₀ F = 0
  · rw [h0, Cardinal.lift_zero]; exact bot_le
  · -- `trdeg K₀ F = 1`, so `F` is not algebraic over `K₀`, hence `w` is nontrivial on `F`!
    have htr_eq1 : Algebra.trdeg K₀ F = 1 := by
      have hpos : (1 : Cardinal.{u}) ≤ Algebra.trdeg K₀ F := by
        rw [Cardinal.one_le_iff_ne_zero]; exact h0
      exact le_antisymm htrdeg hpos
    rw [htr_eq1, Cardinal.lift_one]
    -- Show `∃ u : F, w u ≠ 0 ∧ w u ≠ 1` (otherwise `F = K₀` by `hres`, giving `trdeg = 0`!)
    have hex_nt : ∃ u : F, w u ≠ 0 ∧ w u ≠ 1 := by
      by_contra hall
      push Not at hall
      have hsurj : Function.Surjective (algebraMap K₀ F) := by
        intro x
        have hle : w x ≤ 1 := by
          by_cases hx0 : w x = 0
          · rw [hx0]; exact zero_le
          · exact (hall x hx0).le
        obtain ⟨c, hc⟩ := hres x hle
        refine ⟨c, ?_⟩
        by_contra hne
        have hsub0 : x - algebraMap K₀ F c ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
        have hw1 : w (x - algebraMap K₀ F c) = 1 := hall _ ((Valuation.ne_zero_iff w).mpr hsub0)
        rw [hw1] at hc
        exact lt_irrefl 1 hc
      have hAlg : Algebra.IsAlgebraic K₀ F := by
        rw [Algebra.isAlgebraic_def]
        intro x
        obtain ⟨c, rfl⟩ := hsurj x
        exact isAlgebraic_algebraMap c
      exact h0 (trdeg_eq_zero_iff.mpr hAlg)
    obtain ⟨u, hu0, hu1⟩ := hex_nt
    let g : Additive (valSubgroup w) := Additive.ofMul ⟨Units.mk0 (w u) hu0, ⟨u, rfl⟩⟩
    have hg_ne : g ≠ 0 := by
      intro hzero
      have h1 := congrArg (fun a : Additive (valSubgroup w) => ((a.toMul : valSubgroup w) : ValGroup Γ₀).1) hzero
      exact hu1 h1
    have hind1 : LinearIndependent ℤ (fun _ : Fin 1 => g) := by
      rw [linearIndependent_iff']
      intro s c hc i hi
      have hs : s = {0} := by
        ext j
        have hj0 : j = 0 := Fin.eq_zero j
        have hi0 : i = 0 := Fin.eq_zero i
        subst hj0; subst hi0
        simp [hi]
      rw [hs, Finset.sum_singleton] at hc
      by_contra hc0
      have hU_pow : (Units.mk0 (w u) hu0) ^ (c 0) = 1 := by
        have h1 := congrArg (fun a : Additive (valSubgroup w) => (a.toMul : valSubgroup w).1) hc
        simpa [g, toMul_zsmul] using h1
      -- In a linearly ordered group, `γ ≠ 1` has no torsion (`γ^z = 1 → z = 0`)!
      have hpow_ne : ∀ {γ : ValGroup Γ₀}, γ ≠ 1 → ∀ {z : ℤ}, z ≠ 0 → γ ^ z ≠ 1 := by
        intro γ hγ z hz
        have hnat : ∀ {δ : ValGroup Γ₀}, δ < 1 → ∀ {k : ℕ}, k ≠ 0 → δ ^ k < 1 := by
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
            have hk0 : k ≠ 0 := by omega
            have hinv : 1 < γ ^ z := by
              have h1 : γ ^ k < 1 := hnat hγ1 hk0
              have hz_eq : z = -(k : ℤ) := by omega
              rw [hz_eq, zpow_neg, zpow_natCast]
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
            have hk0 : k ≠ 0 := by omega
            have h1 : (γ⁻¹) ^ k < 1 := hnat hinv1 hk0
            have hz_eq : z = -(k : ℤ) := by omega
            rw [hz_eq, zpow_neg, zpow_natCast] at heq'
            exact (one_lt_inv'.mpr h1).ne' heq'
          · lift z to ℕ using hz_pos.le with k hk
            rw [zpow_natCast] at heq'
            exact (hnat hinv1 (by omega)).ne heq'
      have hi0 : i = 0 := Fin.eq_zero i
      rw [hi0] at hc0
      exact hpow_ne (fun h => hu1 (congrArg Units.val h)) hc0 hU_pow
    have h1_le : (1 : Cardinal.{v}) ≤ valRatRk w := by
      have hcard := hind1.cardinal_lift_le_rank
      simpa [valRatRk] using hcard
    have h1_lift := Cardinal.lift_le.{u}.mpr h1_le
    simpa using h1_lift

/-- **Class 1 — Monomial / $\mathbb{Q}$-Independent Coarse Valuation $d$-Tuples are Abhyankar in ALL Dimensions $d \ge 1$:**
If `x : Fin d → M` has `ℤ`-linearly independent coarse valuations in `valSubgroup w`, then
`K₀(x̄)` has `trdeg = d = rat.rk`, hence `IsAbhyankarVal K₀ K₀(x̄) w` holds unconditionally for ALL `d`! -/
theorem isAbhyankar_of_val_zlinindep
    {K₀ M : Type u} [Field K₀] [Field M] [Algebra K₀ M]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (w : Valuation M Γ₀)
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ M c) = 1)
    (hres : ∀ a : M, w a ≤ 1 → ∃ c : K₀, w (a - algebraMap K₀ M c) < 1)
    {d : ℕ} (x : Fin d → M) (hx_ne : ∀ i : Fin d, w (x i) ≠ 0)
    (hind : LinearIndependent ℤ
      (fun i : Fin d => Additive.ofMul (⟨Units.mk0 (w (x i)) (hx_ne i), ⟨x i, rfl⟩⟩ : valSubgroup w))) :
    let F := IntermediateField.adjoin K₀ (Set.range x)
    IsAbhyankarVal K₀ F (w.comap F.val.toRingHom) ∧
      Algebra.trdeg K₀ F = (d : Cardinal.{u}) ∧
      valRatRk (w.comap F.val.toRingHom) = (d : Cardinal.{v}) := by
  intro F
  let wF := w.comap F.val.toRingHom
  have htrivF : ∀ c : K₀, c ≠ 0 → wF (algebraMap K₀ F c) = 1 := fun c hc => htriv c hc
  have hresF : ∀ a : F, wF a ≤ 1 → ∃ c : K₀, wF (a - algebraMap K₀ F c) < 1 := fun a ha => hres a.1 ha
  let xF : Fin d → F := fun i => ⟨x i, IntermediateField.subset_adjoin K₀ _ ⟨i, rfl⟩⟩
  have hxF_ne : ∀ i : Fin d, wF (xF i) ≠ 0 := hx_ne
  have hindF : LinearIndependent ℤ
      (fun i : Fin d => Additive.ofMul (⟨Units.mk0 (wF (xF i)) (hxF_ne i), ⟨xF i, rfl⟩⟩ : valSubgroup wF)) := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    apply linearIndependent_iff'.mp hind s c _ i hi
    apply Additive.toMul.injective
    rw [toMul_sum, toMul_zero]
    apply Subtype.ext
    have h1 := congrArg (valSubgroup wF).subtype (congrArg Additive.toMul hc)
    rw [toMul_sum, toMul_zero, map_prod, map_one] at h1
    change (valSubgroup w).subtype
      (∏ j ∈ s, (c j • Additive.ofMul (⟨Units.mk0 (w (x j)) (hx_ne j), ⟨x j, rfl⟩⟩ : valSubgroup w)).toMul) = 1
    rw [map_prod, ← h1]
    refine Finset.prod_congr rfl fun j _ => ?_
    change ((c j • Additive.ofMul (⟨Units.mk0 (w (x j)) (hx_ne j), ⟨x j, rfl⟩⟩ : valSubgroup w)).toMul : valSubgroup w).1 =
      ((c j • Additive.ofMul (⟨Units.mk0 (wF (xF j)) (hxF_ne j), ⟨xF j, rfl⟩⟩ : valSubgroup wF)).toMul : valSubgroup wF).1
    rw [toMul_zsmul, toMul_zsmul]
    rfl
  have hd_le_rk : (d : Cardinal.{v}) ≤ valRatRk wF := by
    have h1 := hindF.cardinal_lift_le_rank
    simpa [valRatRk] using h1
  have htr_le_d : Algebra.trdeg K₀ F ≤ (d : Cardinal.{u}) := trdeg_adjoin_fin_le x
  have habh := abhyankar_inequality wF htrivF
  have hlift_d_le : (d : Cardinal.{max u v}) ≤ Cardinal.lift.{u} (valRatRk wF) := by
    simpa using Cardinal.lift_le.{u}.mpr hd_le_rk
  have hlift_tr_le : Cardinal.lift.{v} (Algebra.trdeg K₀ F) ≤ (d : Cardinal.{max u v}) := by
    simpa using Cardinal.lift_le.{v}.mpr htr_le_d
  have hlift_eq : Cardinal.lift.{u} (valRatRk wF) = Cardinal.lift.{v} (Algebra.trdeg K₀ F) :=
    le_antisymm habh (hlift_tr_le.trans hlift_d_le)
  have htr_eq : Algebra.trdeg K₀ F = (d : Cardinal.{u}) := by
    apply le_antisymm htr_le_d
    have h1 : Cardinal.lift.{v} (d : Cardinal.{u}) ≤ Cardinal.lift.{v} (Algebra.trdeg K₀ F) := by
      simpa using hlift_d_le.trans habh
    exact Cardinal.lift_le.mp h1
  have hrk_eq : valRatRk wF = (d : Cardinal.{v}) := by
    apply le_antisymm _ hd_le_rk
    have h1 : Cardinal.lift.{u} (valRatRk wF) ≤ Cardinal.lift.{u} (d : Cardinal.{v}) := by
      simpa using habh.trans hlift_tr_le
    exact Cardinal.lift_le.mp h1
  exact ⟨⟨htrivF, hresF, hlift_eq⟩, htr_eq, hrk_eq⟩

/-- **Class 2 — Arbitrary Algebraic Towers (Artin–Schreier / Heisenberg / Witt) over Abhyankar Bases Stay Abhyankar (ALL $d = e + m \ge 4$!):**
If `x : Fin e → M` has `ℤ`-linearly independent coarse valuations and `y : Fin m → M` are algebraic
over `K₀(x̄)`, then `K₀(x̄, ȳ)` is **UNCONDITIONALLY ABHYANKAR** (of rank `e`)! -/
theorem isAbhyankar_of_alg_over_val_zlinindep
    {K₀ M : Type u} [Field K₀] [Field M] [Algebra K₀ M]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (w : Valuation M Γ₀)
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ M c) = 1)
    (hres : ∀ a : M, w a ≤ 1 → ∃ c : K₀, w (a - algebraMap K₀ M c) < 1)
    {e m : ℕ} (x : Fin e → M) (y : Fin m → M)
    (hx_ne : ∀ i : Fin e, w (x i) ≠ 0)
    (hind : LinearIndependent ℤ
      (fun i : Fin e => Additive.ofMul (⟨Units.mk0 (w (x i)) (hx_ne i), ⟨x i, rfl⟩⟩ : valSubgroup w)))
    (hy_alg : ∀ j : Fin m, IsAlgebraic (IntermediateField.adjoin K₀ (Set.range x)) (y j)) :
    let F := IntermediateField.adjoin K₀ (Set.range x ∪ Set.range y)
    IsAbhyankarVal K₀ F (w.comap F.val.toRingHom) := by
  intro F
  let E := IntermediateField.adjoin K₀ (Set.range x)
  have hE_abh := (isAbhyankar_of_val_zlinindep w htriv hres x hx_ne hind).1
  have hEF : E ≤ F := IntermediateField.adjoin.mono K₀ _ _ Set.subset_union_left
  let A : IntermediateField E M := IntermediateField.adjoin E (Set.range y)
  have hAlg : Algebra.IsAlgebraic E A := by
    refine IntermediateField.isAlgebraic_adjoin ?_
    rintro _ ⟨j, rfl⟩
    exact (hy_alg j).isIntegral
  have hFA : ∀ z ∈ F, z ∈ A := by
    have hle : F ≤ A.restrictScalars K₀ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro z (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · change x i ∈ A
        exact A.algebraMap_mem ⟨x i, IntermediateField.subset_adjoin K₀ _ ⟨i, rfl⟩⟩
      · exact IntermediateField.subset_adjoin E _ ⟨j, rfl⟩
    exact fun z hz => hle hz
  refine (isAbhyankar_iff_of_isAlgebraic w htriv hres E F hEF fun z => ?_).mpr hE_abh
  obtain ⟨f, hf_ne, hf_eval⟩ := hAlg.isAlgebraic ⟨z.1, hFA z.1 z.2⟩
  refine ⟨f, hf_ne, ?_⟩
  have hval := congrArg A.val hf_eval
  rw [map_zero, ← Polynomial.aeval_algHom_apply] at hval
  exact hval

/-- **Class 3 (Wave 7 Catch — Cartier Depth-2 Regime A2): Equal Coarse Valuations + Independent Difference Valuations STILL Stay Abhyankar (ALL $d = p^2 \ge 4$!):**
Even when ALL leaves `u_0, ..., u_{d-1}` have the **EXACT SAME** coarse valuation `w(u_r) = w(u_0)`,
if for `r ≥ 1` we write `u_r / u_0 = c_r + δ_r` (`c_r ∈ K₀`) and the tuple `(w(u_0), w(δ_1), ..., w(δ_{d-1}))`
is `ℤ`-linearly independent in `valSubgroup w`, then `F = K₀(u_0, ..., u_{d-1})` STILL has
`trdeg = d = rat.rk` — **PROVABLY ABHYANKAR** (hence transferring unconditionally in dimension
`d = p^2 ≥ 4` via Knaf–Kuhlmann 2005)! -/
theorem cartier_depth2_abhyankar_of_indep_diff
    {K₀ M : Type u} [Field K₀] [Field M] [Algebra K₀ M]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (w : Valuation M Γ₀)
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ M c) = 1)
    (hres : ∀ a : M, w a ≤ 1 → ∃ c : K₀, w (a - algebraMap K₀ M c) < 1)
    {d : ℕ} (hd : 0 < d) (u : Fin d → M) (c : Fin d → K₀)
    (hu0 : u ⟨0, hd⟩ ≠ 0)
    (hdiff_ne : ∀ i : Fin d,
      w (if i.1 = 0 then u ⟨0, hd⟩ else u i / u ⟨0, hd⟩ - algebraMap K₀ M (c i)) ≠ 0)
    (hind : LinearIndependent ℤ
      (fun i : Fin d => Additive.ofMul
        (⟨Units.mk0 _ (hdiff_ne i), ⟨_, rfl⟩⟩ : valSubgroup w))) :
    let F := IntermediateField.adjoin K₀ (Set.range u)
    IsAbhyankarVal K₀ F (w.comap F.val.toRingHom) ∧
      Algebra.trdeg K₀ F = (d : Cardinal.{u}) ∧
      valRatRk (w.comap F.val.toRingHom) = (d : Cardinal.{v}) := by
  intro F
  let δ : Fin d → M := fun i => if i.1 = 0 then u ⟨0, hd⟩ else u i / u ⟨0, hd⟩ - algebraMap K₀ M (c i)
  let G := IntermediateField.adjoin K₀ (Set.range δ)
  have hFG : F = G := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      by_cases hi : i.1 = 0
      · have hieq : i = ⟨0, hd⟩ := Fin.ext hi
        rw [hieq]
        have hδ0 : δ ⟨0, hd⟩ = u ⟨0, hd⟩ := by simp [δ]
        rw [← hδ0]
        exact IntermediateField.subset_adjoin K₀ _ ⟨⟨0, hd⟩, rfl⟩
      · have hδ0 : δ ⟨0, hd⟩ = u ⟨0, hd⟩ := by simp [δ]
        have hδi : δ i = u i / u ⟨0, hd⟩ - algebraMap K₀ M (c i) := by simp [δ, hi]
        have hui : u i = (δ i + algebraMap K₀ M (c i)) * δ ⟨0, hd⟩ := by
          rw [hδi, hδ0, sub_add_cancel, div_mul_cancel₀ _ hu0]
        rw [hui]
        exact G.mul_mem
          (G.add_mem (IntermediateField.subset_adjoin K₀ _ ⟨i, rfl⟩) (G.algebraMap_mem (c i)))
          (IntermediateField.subset_adjoin K₀ _ ⟨⟨0, hd⟩, rfl⟩)
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      by_cases hi : i.1 = 0
      · have hδi : δ i = u ⟨0, hd⟩ := by simp [δ, hi]
        rw [hδi]
        exact IntermediateField.subset_adjoin K₀ _ ⟨⟨0, hd⟩, rfl⟩
      · have hδi : δ i = u i / u ⟨0, hd⟩ - algebraMap K₀ M (c i) := by simp [δ, hi]
        rw [hδi]
        exact F.sub_mem
          (F.div_mem (IntermediateField.subset_adjoin K₀ _ ⟨i, rfl⟩)
            (IntermediateField.subset_adjoin K₀ _ ⟨⟨0, hd⟩, rfl⟩))
          (F.algebraMap_mem (c i))
  have hG := isAbhyankar_of_val_zlinindep w htriv hres δ hdiff_ne hind
  have hgoal : ∀ S : IntermediateField K₀ M, S = G →
      IsAbhyankarVal K₀ S (w.comap S.val.toRingHom) ∧
      Algebra.trdeg K₀ S = (d : Cardinal.{u}) ∧
      valRatRk (w.comap S.val.toRingHom) = (d : Cardinal.{v}) := by
    intro S hS; subst hS; exact hG
  exact hgoal F hFG

/-- **Class 4 (Cartier Depth-2 Regime B — Genuine Non-Abhyankar Obstruction):**
Whenever `valSubgroup w ≤ Subgroup.zpowers γ` (rank `≤ 1`, e.g., `F ⊆ K₀((ε))`!) AND
`2 ≤ Algebra.trdeg K₀ F` (in particular Cartier depth-2 leaves `d = p^2 ≥ 4` inside `K₀((ε))`!),
we have `valRatRk w ≤ 1 < 2 ≤ trdeg_{K₀} F`, so `F` is **PROVABLY NON-ABHYANKAR**! -/
theorem not_isAbhyankar_of_rank_one_trdeg_ge_two
    {K₀ F : Type u} [Field K₀] [Field F] [Algebra K₀ F]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (w : Valuation F Γ₀)
    (γ : ValGroup Γ₀)
    (hcyc : ∀ a ∈ valSubgroup w, a ∈ Subgroup.zpowers γ)
    (htrdeg : (2 : Cardinal.{u}) ≤ Algebra.trdeg K₀ F) :
    ¬ IsAbhyankarVal K₀ F w := by
  intro hAbh
  -- Build a `ℤ`-linear injection `Additive (valSubgroup w) ↪ ℤ` (or rank `≤ 1` via cyclic generator `γ`)
  have hrk_le1 : valRatRk w ≤ 1 := by
    -- Every element of `Additive (valSubgroup w)` maps into `Additive (Subgroup.zpowers γ)`
    -- which is generated by ONE element `Additive.ofMul γ` over `ℤ`, hence has `Module.rank ℤ ≤ 1`!
    let Zsub := Additive (Subgroup.zpowers γ)
    let incl : Additive (valSubgroup w) →ₗ[ℤ] Zsub :=
      { toFun := fun a => Additive.ofMul ⟨a.toMul.1, hcyc a.toMul.1 a.toMul.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun n a => by
          apply Additive.toMul.injective
          apply Subtype.ext
          change (a.toMul.1) ^ n = ((n • a).toMul : valSubgroup w).1
          rw [toMul_zsmul]; rfl }
    have hinj : Function.Injective incl := fun a b hab => by
      apply Additive.toMul.injective
      apply Subtype.ext
      exact congrArg (fun z : Zsub => z.toMul.1) hab
    have hle_Z : valRatRk w ≤ Module.rank ℤ Zsub := LinearMap.rank_le_of_injective incl hinj
    -- Surjective `ℤ →ₗ[ℤ] Zsub` sending `k ↦ k • ofMul γ` gives `Module.rank ℤ Zsub ≤ Module.rank ℤ ℤ ≤ 1`!
    let surj : ℤ →ₗ[ℤ] Zsub :=
      { toFun := fun k => Additive.ofMul ⟨γ ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩
        map_add' := fun k₁ k₂ => by
          apply Additive.toMul.injective; apply Subtype.ext
          change γ ^ (k₁ + k₂) = γ ^ k₁ * γ ^ k₂
          exact zpow_add γ k₁ k₂
        map_smul' := fun m k => by
          apply Additive.toMul.injective; apply Subtype.ext
          change γ ^ (m * k) = (γ ^ k) ^ m
          rw [mul_comm, zpow_mul] }
    have hsurj : Function.Surjective surj := by
      intro z
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp z.toMul.2
      refine ⟨k, ?_⟩
      apply Additive.toMul.injective; apply Subtype.ext
      exact hk
    have hZ_le1 : Module.rank ℤ Zsub ≤ 1 := by
      have h1 := LinearMap.lift_rank_le_of_surjective surj hsurj
      have hrankZ : Module.rank ℤ ℤ ≤ 1 := by
        rw [Module.rank_def]
        refine ciSup_le fun ⟨s, hs⟩ => ?_
        by_contra hgt
        push Not at hgt
        rw [Cardinal.one_lt_iff_nontrivial] at hgt
        obtain ⟨sa, sb, hab⟩ := hgt.exists_pair_ne
        have hab' : sa.1 ≠ sb.1 := fun h => hab (Subtype.ext h)
        have hcomb : ∑ x ∈ ({sa, sb} : Finset s), (if x = sa then sb.1 else -sa.1) • x.1 = 0 := by
          rw [Finset.sum_pair hab]
          simp [hab.symm]
          ring
        have h0 := linearIndependent_iff'.mp hs ({sa, sb} : Finset s)
          (fun x => if x = sa then sb.1 else -sa.1) hcomb
        have hsb0 : sb.1 = 0 := by simpa using h0 sa (Finset.mem_insert_self sa _)
        have hsa0 : -sa.1 = 0 := by
          simpa [hab.symm] using h0 sb (Finset.mem_insert_of_mem (Finset.mem_singleton_self sb))
        exact hab' (by omega)
      have h2 := h1.trans (Cardinal.lift_le.{v}.mpr hrankZ)
      simpa using h2
    exact hle_Z.trans hZ_le1
  have h1_eq : Cardinal.lift.{u} (valRatRk w) ≤ (1 : Cardinal.{max u v}) := by
    simpa using Cardinal.lift_le.{u}.mpr hrk_le1
  have h2_le : (2 : Cardinal.{max u v}) ≤ Cardinal.lift.{v} (Algebra.trdeg K₀ F) := by
    simpa using Cardinal.lift_le.{v}.mpr htrdeg
  rw [← hAbh.2.2] at h2_le
  have h21 : (2 : Cardinal.{max u v}) ≤ 1 := h2_le.trans h1_eq
  norm_num at h21

/-- **Conditional All-$d$ Abhyankar $\mathcal{L}_{\mathrm{val}}(t)$-Transfer Wrapper (Knaf–Kuhlmann 2005 Interface — ZERO Custom Axioms!):**
Given ANY Abhyankar local-uniformization specialization principle `hKK05` over `(K₀, v₀)` (supplied
mathematically by Knaf–Kuhlmann 2005 + Stacks `00TV`/`038X` + Pop 1996 Prop. 1.1), EVERY
quantifier-free $\mathcal{L}_{\mathrm{val}}(t)$-formula `φ(σ(ȳ), x̄)` realized in `M` by an
Abhyankar tuple `x̄ : Fin d → M` (in **ANY dimension `d ≥ 1`**!) transfers unconditionally to `K₀`! -/
theorem abhyankar_localUniformization_Lval_transfer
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
    (hM_max_grp : ∀ γ : ValGroup ΓM, γ < 1 → γ ≤ Units.mk0 (vM (algebraMap K₀ M t₀)) htM_ne)
    (htriv : ∀ c : K₀, c ≠ 0 →
      stdCoarsen vM htM_ne (Units.val_lt_val.mp htM_lt) hM_max_grp (algebraMap K₀ M c) = 1)
    (hres : ∀ a : M, stdCoarsen vM htM_ne (Units.val_lt_val.mp htM_lt) hM_max_grp a ≤ 1 →
      ∃ c : K₀, stdCoarsen vM htM_ne (Units.val_lt_val.mp htM_lt) hM_max_grp (a - algebraMap K₀ M c) < 1)
    (hKK05 : ∀ (n : ℕ) (a : Fin n → M) (eqs neqs : List (MvPolynomial (Fin n) K₀)),
      IsAbhyankarVal K₀ (IntermediateField.adjoin K₀ (Set.range a))
        ((stdCoarsen vM htM_ne (Units.val_lt_val.mp htM_lt) hM_max_grp).comap
          (IntermediateField.adjoin K₀ (Set.range a)).val.toRingHom) →
      (∀ f ∈ eqs, MvPolynomial.aeval a f = 0) →
      (∀ g ∈ neqs, MvPolynomial.aeval a g ≠ 0) →
      ∃ a' : Fin n → K₀,
        (∀ f ∈ eqs, MvPolynomial.aeval a' f = 0) ∧
        (∀ g ∈ neqs, MvPolynomial.aeval a' g ≠ 0))
    {m d : ℕ} (y : Fin m → K₀) (x : Fin d → M) (φ : ValQFFormula m d)
    (hAbh : IsAbhyankarVal K₀ (IntermediateField.adjoin K₀ (Set.range x))
      ((stdCoarsen vM htM_ne (Units.val_lt_val.mp htM_lt) hM_max_grp).comap
        (IntermediateField.adjoin K₀ (Set.range x)).val.toRingHom))
    (hφ : φ.eval vM (algebraMap K₀ M t₀) (algebraMap K₀ M ∘ y) x) :
    ∃ x' : Fin d → K₀, φ.eval v₀ t₀ y x' := by
  obtain ⟨r, w_wit, eqs, neqs, hAbh_ext, _, heqs, hneqs, hback⟩ :=
    abhyankar_elim_to_ringSystem v₀ vM p ht₀_ne ht₀_lt ht₀_max htM_ne htM_lt htM_max
      hM_max_grp htriv hres y x φ hAbh hφ
  let e : Fin d ⊕ Fin r ≃ Fin (d + r) := finSumFinEquiv
  let a : Fin (d + r) → M := Sum.elim x w_wit ∘ e.symm
  have hrange : Set.range a = Set.range x ∪ Set.range w_wit := by
    ext z
    simp only [Set.mem_range, Set.mem_union, a, Function.comp_apply]
    constructor
    · rintro ⟨k, rfl⟩
      rcases e.symm k with i | j
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨j, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨e (Sum.inl i), by simp⟩
      · exact ⟨e (Sum.inr j), by simp⟩
  have hAbh_a : IsAbhyankarVal K₀ (IntermediateField.adjoin K₀ (Set.range a))
      ((stdCoarsen vM htM_ne (Units.val_lt_val.mp htM_lt) hM_max_grp).comap
        (IntermediateField.adjoin K₀ (Set.range a)).val.toRingHom) := by
    rw [hrange]
    exact hAbh_ext
  let ren : MvPolynomial (Fin d ⊕ Fin r) K₀ →ₐ[K₀] MvPolynomial (Fin (d + r)) K₀ :=
    MvPolynomial.rename e
  have ha_eqs : ∀ f ∈ eqs.map ren, MvPolynomial.aeval a f = 0 := by
    intro f hf
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
    rw [MvPolynomial.aeval_rename]
    have hcomp : a ∘ e = Sum.elim x w_wit := by ext z; simp [a]
    rw [hcomp]
    exact heqs q hq
  have ha_neqs : ∀ g ∈ neqs.map ren, MvPolynomial.aeval a g ≠ 0 := by
    intro g hg
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg
    rw [MvPolynomial.aeval_rename]
    have hcomp : a ∘ e = Sum.elim x w_wit := by ext z; simp [a]
    rw [hcomp]
    exact hneqs q hq
  obtain ⟨a', ha'_eqs, ha'_neqs⟩ := hKK05 (d + r) a (eqs.map ren) (neqs.map ren) hAbh_a ha_eqs ha_neqs
  let x' : Fin d → K₀ := fun i => a' (e (Sum.inl i))
  let w' : Fin r → K₀ := fun j => a' (e (Sum.inr j))
  have ha'_elim : a' ∘ e = Sum.elim x' w' := by ext (i | j) <;> rfl
  refine ⟨x', hback x' w' ?_ ?_⟩
  · intro f hf
    have h1 := ha'_eqs (ren f) (List.mem_map_of_mem hf)
    rwa [MvPolynomial.aeval_rename, ha'_elim] at h1
  · intro g hg
    have h1 := ha'_neqs (ren g) (List.mem_map_of_mem hg)
    rwa [MvPolynomial.aeval_rename, ha'_elim] at h1

end AbhyankarTaxonomy

end MVLean.Research.LaurentDecidability.W7Sigma3Abhyankar

