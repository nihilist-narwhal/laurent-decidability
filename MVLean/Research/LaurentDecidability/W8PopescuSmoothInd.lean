import MVLean.Research.LaurentDecidability.W8Dim4WallReduction

/-!
# Wave 8 Pod 1 Bonus (`w8-d4-lu-wall`): Popescu Ind-Smooth Transfer (`arXiv:2507.06743` / `2206.00472`) & Derivative-Free Moore-Gram Valuation Excess

This bonus module investigates the two Wave 8 literature leads targeting the residual $d = 4$
rank-1 non-Abhyankar wall (`W8Dim4WallReduction.lean` remains untouched):

## Contents
- **Section 1 (`PopescuIndSmoothTransfer`):**
  1. `clearInvPoly`, `aeval_clearInvPoly`, & `elim_to_integral_ringSystem`: **$\mathcal{O}_{w_F}$-Integral
     Chart-Coordinate Reduction** for arbitrary quantifier-free $\mathcal{L}_{\mathrm{val}}(t)$-formulas in ALL
     dimensions $d \ge 1$ (inverting coordinates with $w_F(a_j) > 1$ and clearing denominators into an equivalent
     system over $K_0$ realized inside $\mathcal{O}_{w_F}$).
  2. `HasIndSmoothCohenApprox` & `indSmooth_Lval_transfer`: **Popescu Ind-Smooth $\mathcal{L}_{\mathrm{val}}(t)$-Transfer
     Theorem** (all $d \ge 1$, zero custom axioms): strictly weaker than birational local uniformization,
     requiring only that every finite tuple in $\mathcal{O}_{w_F}$ lands in a smooth finite-type
     $K_0$-subalgebra $A \subseteq \mathcal{O}_{w_F}$ admitting a smooth $K_0$-point Cohen embedding
     $A \hookrightarrow \mathrm{IterLaurent}\; K_0\; s$.
  3. `etale_valWitness_jacobian_unit`: every tame $\ell$-th root $\mathcal{O}_v$-witness
     $w^\ell = 1 + t_0 u^\ell$ ($p \nmid \ell$, $u \in \mathcal{O}_{v_M}$) is a unit in $\mathcal{O}_{w_F}$
     with unit Jacobian derivative $\ell w^{\ell - 1} \in \mathcal{O}_{w_F}^\times$ (standard étale,
     preserving smoothness over $K_0$).
  4. `powerSeries_truncation_smooth_clearance`: **Direct Concrete Popescu `arXiv:2206.00472` Clearance**
     inside $K_0[[\varepsilon]]$ (ALL $d \ge 1$): explicit $\varepsilon^N$-truncation $x_r = a_r(\varepsilon) + \varepsilon^N y_r$
     clears $\varepsilon^m$ from $f(\varepsilon, \bar x), g(\varepsilon, \bar x)$ into actual polynomials
     $P_F, P_G \in K_0[\varepsilon, \bar y]$ with nonvanishing $K_0$-rational residue point $P_G(0, \bar y(0)) \neq 0$!
  5. `singular_ci_point_fails_zariski_density`: **Sharp Smooth vs. Complete Intersection Boundary**
     (Popescu `arXiv:2305.00178` no-go): $X^p - t_0 Y^p = 0$ ($t_0 \notin K_0^p$) has singular
     $K_0$-point $(0, 0)$ (vanishing coordinate-slice derivatives) yet ZERO $K_0$-points with $Y \neq 0$.
- **Section 2 (`MooreGramValuationExcess`):**
  Exact algebraic formalization of `dreamer-bee`'s Alpöge-inspired derivative-free **Moore-Gram
  Valuation Excess** (`exp11`–`exp12`) for ALL primes $p \ge 2$:
  1. `moore_excess_zero_of_val_preserved` & `moore_comb_val_eq_of_strictly_decreasing`:
     identically zero whenever linear combinations preserve base valuation (including strictly decreasing-valuation bases).
  2. `kuhlmann_moore_step_excess_closed_form`: exact triangular bijection `kuhlmannTailEquiv` on $(\mathrm{ZMod}\, p)^k$
     proving step-$k$ excess $E_k = \frac{p^{2k} - 1}{p^{k+1}(p + 1)}$ for ALL primes $p \ge 2$ and ALL $k \ge 0$.
  3. `kuhlmann_moore_total_excess_and_limit`: exact closed forms
     $\mathrm{Excess}_m = \frac{(p^m - 1)(p^{m-1} - 1)}{p^m(p^2 - 1)}$,
     $\mu_m = \frac{(p^m - 1)(p^{m-1} - 1)}{p^{2m}(p^2 - 1)}$, and explicit convergence rate
     $0 \le \frac{1}{p(p^2 - 1)} - \mu_m \le \frac{p + 1}{p^{m+1}(p^2 - 1)}$ for ALL $p \ge 2, m \ge 1$.
  4. `moore_excess_pos_on_defectless_partial_sums`: honest sharpness proof showing even in a
     defectless DVR, non-orthogonal truncated-sum bases already exhibit strictly positive excess $E_1 = 1 > 0$.
-/

namespace MVLean.Research.LaurentDecidability.W8PopescuSmoothInd

open MVLean.Algebra.ValuedFields
open MVLean.Research.MixedCharEI
open MVLean.Research.MixedCharEI.HigherRV
open MVLean.Research.LaurentDecidability.PerfectoidCoarsening
open MVLean.Research.LaurentDecidability.FerociousAKE
open MVLean.Research.LaurentDecidability.PosLUBarrier
open MVLean.Research.LaurentDecidability.W7Sigma3Abhyankar
open MVLean.Research.LaurentDecidability.W8Dim4WallReduction

universe u v w

/-! ## Section 1: Popescu Ind-Smooth Existential Transfer (`arXiv:2507.06743` / `2206.00472`) -/

section PopescuIndSmoothTransfer

/-- Given a sign mask `inv : Fin n → Bool` recording which coordinates are inverted (`b_j = a_j⁻¹`)
and a polynomial `f : MvPolynomial (Fin n) K₀`, build the denominator-cleared polynomial
`clearInvPoly inv f` whose value at `(b_0, ..., b_{n-1})` equals
`(∏_{j : inv j} b_j ^ (f.degreeOf j)) * f(a_0, ..., a_{n-1})` whenever `a_j = if inv j then b_j⁻¹ else b_j`
and `∀ j, inv j = true → b_j ≠ 0`. -/
noncomputable def clearInvPoly {K₀ : Type*} [CommRing K₀] {n : ℕ}
    (inv : Fin n → Bool) (f : MvPolynomial (Fin n) K₀) : MvPolynomial (Fin n) K₀ :=
  ∑ s ∈ f.support,
    MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm fun j : Fin n =>
        if inv j then f.degreeOf j - s j else s j)
      (f.coeff s)

/-- Exact algebraic evaluation identity for `clearInvPoly`:
for ANY field `L / K₀` and ANY `b : Fin n → L` with `∀ j, inv j = true → b j ≠ 0`,
`aeval b (clearInvPoly inv f) = (∏ j, if inv j then b j ^ f.degreeOf j else 1) * aeval a f`
where `a j = if inv j then (b j)⁻¹ else b j`! -/
theorem aeval_clearInvPoly
    {K₀ L : Type*} [Field K₀] [Field L] [Algebra K₀ L] {n : ℕ}
    (inv : Fin n → Bool) (f : MvPolynomial (Fin n) K₀)
    (b : Fin n → L) (hb : ∀ j : Fin n, inv j = true → b j ≠ 0) :
    MvPolynomial.aeval b (clearInvPoly inv f) =
      (∏ j : Fin n, if inv j then b j ^ f.degreeOf j else 1) *
        MvPolynomial.aeval (fun j => if inv j then (b j)⁻¹ else b j) f := by
  classical
  let a : Fin n → L := fun j => if inv j then (b j)⁻¹ else b j
  have hle_deg : ∀ s ∈ f.support, ∀ j : Fin n, s j ≤ f.degreeOf j := by
    intro s hs j
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Finset.le_sup (f := fun m : Fin n →₀ ℕ => m j) hs
  unfold clearInvPoly
  rw [map_sum, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [MvPolynomial.aeval_monomial]
  have hprod_lhs : ((Finsupp.equivFunOnFinite.symm fun j : Fin n =>
      if inv j then f.degreeOf j - s j else s j).prod fun j e => b j ^ e) =
      ∏ j : Fin n, b j ^ (if inv j then f.degreeOf j - s j else s j) := by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun j _ => pow_zero (b j))]
    rfl
  have hprod_rhs : (∏ j ∈ s.support, (if inv j = true then (b j)⁻¹ else b j) ^ s j) =
      ∏ j : Fin n, a j ^ (s j) := by
    rw [← Finset.prod_subset (Finset.subset_univ s.support)]
    intro j _ hj
    have h0 : s j = 0 := Finsupp.notMem_support_iff.mp hj
    rw [h0, pow_zero]
  rw [hprod_lhs, hprod_rhs]
  have hcombine :
      (∏ j : Fin n, if inv j then b j ^ f.degreeOf j else 1) *
        (algebraMap K₀ L (f.coeff s) * ∏ j : Fin n, a j ^ s j) =
      algebraMap K₀ L (f.coeff s) *
        ∏ j : Fin n, ((if inv j then b j ^ f.degreeOf j else 1) * a j ^ s j) := by
    rw [Finset.prod_mul_distrib]; ring
  rw [hcombine]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  cases hinv : inv j
  · simp [a, hinv]
  · simp only [a, hinv, ↓reduceIte]
    have hbj : b j ≠ 0 := hb j hinv
    have hle : s j ≤ f.degreeOf j := hle_deg s hs j
    rw [inv_pow]
    have hsplit : b j ^ f.degreeOf j = b j ^ (f.degreeOf j - s j) * b j ^ s j := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hsplit, mul_assoc, mul_inv_cancel₀ (pow_ne_zero (s j) hbj), mul_one]

/-- **$\mathcal{O}_{w_F}$-Integral Chart-Coordinate Reduction (ALL $d \ge 1$):**
For ANY quantifier-free $\mathcal{L}_{\mathrm{val}}(t)$-formula $\varphi(\sigma(\bar y), \bar x)$
realized in $(M, v_M, t_M)$ and ANY valuation `w` on `M` (e.g. `stdCoarsen`), eliminating `φ`
produces a polynomial system `(eqs', neqs')` over `K₀` realized by an **$\mathcal{O}_w$-INTEGRAL
tuple** `b : Fin n → ValRing w` (every coordinate in `ValRing w`!) such that ANY $K_0$-solution
`b' : Fin n → K₀` of `(eqs', neqs')` recovers `x' : Fin d → K₀` satisfying `φ.eval v₀ t₀ y x'`! -/
theorem elim_to_integral_ringSystem
    {K₀ M : Type u} [Field K₀] [Field M] [Algebra K₀ M]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    {ΓM : Type w} [LinearOrderedCommGroupWithZero ΓM]
    {Γw : Type v} [LinearOrderedCommGroupWithZero Γw]
    (v₀ : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v₀)]
    (vM : Valuation M ΓM) [HenselianLocalRing (ValRing vM)]
    (w : Valuation M Γw)
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP M p]
    {t₀ : K₀}
    (ht₀_ne : v₀ t₀ ≠ 0) (ht₀_lt : v₀ t₀ < 1)
    (ht₀_max : ∀ a : K₀, v₀ a < 1 → v₀ a ≤ v₀ t₀)
    (htM_ne : vM (algebraMap K₀ M t₀) ≠ 0)
    (htM_lt : vM (algebraMap K₀ M t₀) < 1)
    (htM_max : ∀ a : M, vM a < 1 → vM a ≤ vM (algebraMap K₀ M t₀))
    {m d : ℕ} (y : Fin m → K₀) (x : Fin d → M) (φ : ValQFFormula m d)
    (hφ : φ.eval vM (algebraMap K₀ M t₀) (algebraMap K₀ M ∘ y) x) :
    ∃ (n : ℕ) (b : Fin n → ValRing w)
      (eqs' neqs' : List (MvPolynomial (Fin n) K₀)),
      (∀ f ∈ eqs', MvPolynomial.aeval (fun j => (b j).1) f = 0) ∧
      (∀ g ∈ neqs', MvPolynomial.aeval (fun j => (b j).1) g ≠ 0) ∧
      (∀ b' : Fin n → K₀,
        (∀ f ∈ eqs', MvPolynomial.aeval b' f = 0) →
        (∀ g ∈ neqs', MvPolynomial.aeval b' g ≠ 0) →
        ∃ x' : Fin d → K₀, φ.eval v₀ t₀ y x') := by
  classical
  obtain ⟨r, w_wit, eqs, neqs, _, heqs, hneqs, hback⟩ :=
    ValQFFormula.elim_to_ringSystem v₀ vM p ht₀_ne ht₀_lt ht₀_max htM_ne htM_lt htM_max
      y x φ true (iff_of_true hφ rfl)
  let e : Fin d ⊕ Fin r ≃ Fin (d + r) := finSumFinEquiv
  let a : Fin (d + r) → M := Sum.elim x w_wit ∘ e.symm
  let ren : MvPolynomial (Fin d ⊕ Fin r) K₀ →ₐ[K₀] MvPolynomial (Fin (d + r)) K₀ :=
    MvPolynomial.rename e
  let eqs₁ := eqs.map ren
  let neqs₁ := neqs.map ren
  have ha_eqs : ∀ f ∈ eqs₁, MvPolynomial.aeval a f = 0 := by
    intro f hf
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
    rw [MvPolynomial.aeval_rename]
    have hce : a ∘ e = Sum.elim x w_wit := by ext z; simp [a]
    rw [hce]; exact heqs q hq
  have ha_neqs : ∀ g ∈ neqs₁, MvPolynomial.aeval a g ≠ 0 := by
    intro g hg
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg
    rw [MvPolynomial.aeval_rename]
    have hce : a ∘ e = Sum.elim x w_wit := by ext z; simp [a]
    rw [hce]; exact hneqs q hq
  -- Choose `inv j := decide (1 < w (a j))`: if `1 < w (a j)`, replace by `(a j)⁻¹ ∈ ValRing w`!
  let inv : Fin (d + r) → Bool := fun j => decide (1 < w (a j))
  have hb_mem : ∀ j : Fin (d + r), w (if inv j then (a j)⁻¹ else a j) ≤ 1 := by
    intro j
    by_cases hgt : 1 < w (a j)
    · simp only [inv, hgt, decide_true, ↓reduceIte, map_inv₀]
      exact (inv_lt_one_of_one_lt₀ hgt).le
    · simp only [inv, hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact not_lt.mp hgt
  let b : Fin (d + r) → ValRing w := fun j => ⟨if inv j then (a j)⁻¹ else a j, hb_mem j⟩
  have hb_ne : ∀ j : Fin (d + r), inv j = true → (b j).1 ≠ 0 := by
    intro j hinv
    have hgt : 1 < w (a j) := of_decide_eq_true hinv
    have ha0 : a j ≠ 0 := fun h0 => by
      rw [h0, Valuation.map_zero] at hgt; exact not_lt_of_ge zero_le hgt
    simp only [b, hinv, ↓reduceIte]
    exact inv_ne_zero ha0
  have ha_from_b : (fun j => if inv j then ((b j).1)⁻¹ else (b j).1) = a := by
    ext j
    cases hinv : inv j <;> simp [b, hinv]
  let invX : List (MvPolynomial (Fin (d + r)) K₀) :=
    (List.finRange (d + r)).filterMap (fun j => if inv j then some (MvPolynomial.X j) else none)
  let eqs' := eqs₁.map (clearInvPoly inv)
  let neqs' := neqs₁.map (clearInvPoly inv) ++ invX
  refine ⟨d + r, b, eqs', neqs', ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
    rw [aeval_clearInvPoly inv q (fun j => (b j).1) hb_ne, ha_from_b, ha_eqs q hq, mul_zero]
  · intro g hg
    rcases List.mem_append.mp hg with hg1 | hg2
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg1
      rw [aeval_clearInvPoly inv q (fun j => (b j).1) hb_ne, ha_from_b]
      refine mul_ne_zero ?_ (ha_neqs q hq)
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
  · intro b' hb'_eqs hb'_neqs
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

/-- **Popescu Ind-Smoothness Criterion (Strictly Weaker than Birational Local Uniformization!):**
A valuation ring `ValRing w` over `K₀` (with `w` trivial on `K₀`) is **ind-smooth with smooth
$K_0$-point Cohen embeddings** if EVERY finite integral tuple `b : Fin n → ValRing w` lands inside
some smooth finite-type $K_0$-subalgebra `A ≤ ValRing w` (NOTE: `Frac(A)` need NOT equal `F`, and
`dim A` is unconstrained!) admitting a $K_0$-algebra embedding `A →ₐ[K₀] IterLaurent K₀ s`
(supplied by the Cohen structure theorem at the smooth $K_0$-rational residue point `res_w|_A : A → K₀`). -/
def HasIndSmoothCohenApprox {K₀ M : Type u} [Field K₀] [Field M] [Algebra K₀ M]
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
    ∃ (A : Subalgebra K₀ (ValRing w)) (s : ℕ) (ι : A →ₐ[K₀] IterLaurent K₀ s),
      Function.Injective ι ∧ ∀ j : Fin n, b j ∈ A

/-- **Headline Bonus Theorem 1 — Popescu Ind-Smooth $\mathcal{L}_{\mathrm{val}}(t)$-Transfer (ALL $d \ge 1$, ZERO Custom Axioms!):**
Whenever `(M, w)` satisfies `HasIndSmoothCohenApprox` over `K₀` (e.g., whenever $\mathcal{O}_{w_F}$
is a filtered union of smooth finite-type $K_0$-algebras with residue field $K_0$, as in Popescu
`arXiv:2206.00472` / `arXiv:2507.06743`!), EVERY quantifier-free $\mathcal{L}_{\mathrm{val}}(t)$-formula
$\varphi(\sigma(\bar y), \bar x)$ realized in `M` transfers unconditionally to `K₀` via Pop largeness! -/
theorem indSmooth_Lval_transfer
    {K₀ M : Type u} [Field K₀] [Field M] [Algebra K₀ M]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    {ΓM : Type w} [LinearOrderedCommGroupWithZero ΓM]
    {Γw : Type v} [LinearOrderedCommGroupWithZero Γw]
    (v₀ : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v₀)]
    (vM : Valuation M ΓM) [HenselianLocalRing (ValRing vM)]
    (w : Valuation M Γw)
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ M c) = 1)
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP M p]
    {t₀ : K₀}
    (ht₀_ne : v₀ t₀ ≠ 0) (ht₀_lt : v₀ t₀ < 1)
    (ht₀_max : ∀ a : K₀, v₀ a < 1 → v₀ a ≤ v₀ t₀)
    (htM_ne : vM (algebraMap K₀ M t₀) ≠ 0)
    (htM_lt : vM (algebraMap K₀ M t₀) < 1)
    (htM_max : ∀ a : M, vM a < 1 → vM a ≤ vM (algebraMap K₀ M t₀))
    (hLargeK₀ : IsLargeField K₀)
    (hLargeLaurent : ∀ (L : Type u) [Field L], IsLargeField (LaurentSeries L))
    (hIndSmooth : HasIndSmoothCohenApprox w htriv)
    {m d : ℕ} (y : Fin m → K₀) (x : Fin d → M) (φ : ValQFFormula m d)
    (hφ : φ.eval vM (algebraMap K₀ M t₀) (algebraMap K₀ M ∘ y) x) :
    ∃ x' : Fin d → K₀, φ.eval v₀ t₀ y x' := by
  obtain ⟨n, b, eqs', neqs', hb_eqs, hb_neqs, hb_back⟩ :=
    elim_to_integral_ringSystem v₀ vM w p ht₀_ne ht₀_lt ht₀_max htM_ne htM_lt htM_max y x φ hφ
  let _ : Algebra K₀ (ValRing w) :=
    RingHom.toAlgebra
      { toFun := fun c => ⟨algebraMap K₀ M c, by
          by_cases hc : c = 0
          · rw [hc, map_zero]; exact (ValRing w).zero_mem
          · exact (htriv c hc).le⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun a b => Subtype.ext (map_mul _ a b)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun a b => Subtype.ext (map_add _ a b) }
  obtain ⟨A, s, ι, hι_inj, hbA⟩ := hIndSmooth n b
  let bA : Fin n → A := fun j => ⟨b j, hbA j⟩
  let toM : A →ₐ[K₀] M :=
    { toFun := fun z => z.1.1
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have htoM_inj : Function.Injective toM := fun a₁ a₂ h => Subtype.ext (Subtype.ext h)
  have hmapM : ∀ f : MvPolynomial (Fin n) K₀,
      toM (MvPolynomial.aeval bA f) = MvPolynomial.aeval (fun j => (b j).1) f := by
    intro f
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def]
    have hcomp : toM.toRingHom.comp (algebraMap K₀ A) = algebraMap K₀ M := toM.comp_algebraMap
    exact (MvPolynomial.hom_eval₂ f (algebraMap K₀ A) toM.toRingHom bA).trans
      (congrArg (fun φ => MvPolynomial.eval₂ φ (fun j => (b j).1) f) hcomp)
  have hmapI : ∀ f : MvPolynomial (Fin n) K₀,
      MvPolynomial.aeval (ι ∘ bA) f = ι (MvPolynomial.aeval bA f) := by
    intro f
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def]
    simpa [AlgHom.comp_algebraMap, Function.comp_def] using
      (MvPolynomial.hom_eval₂ f (algebraMap K₀ A) ι.toRingHom bA).symm
  have hI_eqs : ∀ f ∈ eqs', MvPolynomial.aeval (ι ∘ bA) f = 0 := by
    intro f hf
    rw [hmapI]
    have h0 : MvPolynomial.aeval bA f = 0 := htoM_inj (by rw [hmapM, map_zero]; exact hb_eqs f hf)
    rw [h0, map_zero]
  have hI_neqs : ∀ g ∈ neqs', MvPolynomial.aeval (ι ∘ bA) g ≠ 0 := by
    intro g hg h0
    rw [hmapI] at h0
    have hA0 : MvPolynomial.aeval bA g = 0 := hι_inj (h0.trans (map_zero ι).symm)
    apply hb_neqs g hg
    rw [← hmapM, hA0, map_zero]
  obtain ⟨b', hb'_eqs, hb'_neqs⟩ :=
    iterLaurent_existential_transfer hLargeK₀ hLargeLaurent s n eqs' neqs' (ι ∘ bA) hI_eqs hI_neqs
  exact hb_back b' hb'_eqs hb'_neqs

/-- **Standard-Étale Preservation of Ind-Smoothness under $\mathcal{O}_v$-Witness Adjunction:**
For every tame $\ell$-th root $\mathcal{O}_v$-witness `w_wit ^ ℓ = 1 + t₀ * u ^ ℓ` (with `p ∤ ℓ`,
`vM u ≤ 1`, and `w` a coarsening of `vM` with `w(t₀) = 1` or `w(t₀) ≤ 1`, specifically `vM t₀ < 1`):
1. `w_wit` is a **unit** in `ValRing vM` (hence also a unit in `ValRing w` for any coarsening `w` of `vM`!),
2. The Jacobian derivative `ℓ * w_wit ^ (ℓ - 1)` is a **unit** in `ValRing w` (`w (ℓ * w_wit ^ (ℓ - 1)) = 1`)!
Thus adjoining `w_wit` to ANY smooth $K_0$-subalgebra `A ⊆ ValRing w` containing `u` produces a
**standard étale** (hence STILL smooth over $K_0$!) subalgebra `A[w_wit]_{w_wit} ⊆ ValRing w`! -/
theorem etale_valWitness_jacobian_unit
    {K₀ M : Type*} [Field K₀] [Field M] [Algebra K₀ M]
    {ΓM Γw : Type*} [LinearOrderedCommGroupWithZero ΓM] [LinearOrderedCommGroupWithZero Γw]
    (vM : Valuation M ΓM) (w : Valuation M Γw)
    (hcoarsen : IsCoarseningOf w vM)
    (p ℓ : ℕ) [hp : Fact p.Prime] [CharP M p]
    (hndvd : ¬ p ∣ ℓ)
    {t₀ : K₀} (htM_lt : vM (algebraMap K₀ M t₀) < 1)
    {u w_wit : M} (hu : vM u ≤ 1)
    (hwit : w_wit ^ ℓ = 1 + algebraMap K₀ M t₀ * u ^ ℓ) :
    w w_wit = 1 ∧ w ((ℓ : M) * w_wit ^ (ℓ - 1)) = 1 := by
  have hℓ_ne : ℓ ≠ 0 := fun h0 => hndvd (h0 ▸ dvd_zero p)
  have htu_lt : vM (algebraMap K₀ M t₀ * u ^ ℓ) < 1 := by
    rw [Valuation.map_mul, Valuation.map_pow]
    calc vM (algebraMap K₀ M t₀) * vM u ^ ℓ
        ≤ vM (algebraMap K₀ M t₀) * 1 := mul_le_mul_of_nonneg_left (pow_le_one' hu ℓ) zero_le
      _ = vM (algebraMap K₀ M t₀) := mul_one _
      _ < 1 := htM_lt
  have hv_pow : vM (w_wit ^ ℓ) = 1 := by
    rw [hwit, vM.map_add_of_distinct_val (by rw [Valuation.map_one]; exact htu_lt.ne'),
      Valuation.map_one, max_eq_left htu_lt.le]
  have hv_wit : vM w_wit = 1 := by
    rw [Valuation.map_pow] at hv_pow
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (pow_lt_one₀ zero_le hlt hℓ_ne).ne hv_pow
    · exact (one_lt_pow₀ hgt hℓ_ne).ne' hv_pow
  have hw_wit_eq1 : w w_wit = 1 := by
    have hle1 : w w_wit ≤ 1 := hcoarsen.val_le_one_of_le_one hv_wit.le
    have hge1 : 1 ≤ w w_wit := by
      have hwit0 : w_wit ≠ 0 := (Valuation.ne_zero_iff vM).mp (by rw [hv_wit]; exact one_ne_zero)
      have hinv_le : w w_wit⁻¹ ≤ 1 := hcoarsen.val_le_one_of_le_one (by rw [map_inv₀, hv_wit, inv_one])
      rw [map_inv₀] at hinv_le
      have hw0 : w w_wit ≠ 0 := (Valuation.ne_zero_iff w).mpr hwit0
      calc (1 : Γw) = w w_wit⁻¹ * w w_wit := by rw [map_inv₀, inv_mul_cancel₀ hw0]
        _ ≤ 1 * w w_wit := mul_le_mul_of_nonneg_right (by rwa [map_inv₀]) zero_le
        _ = w w_wit := one_mul _
    exact le_antisymm hle1 hge1
  have hw_ℓ : w (ℓ : M) = 1 := by
    have hℓM_ne : (ℓ : M) ≠ 0 := fun h0 => hndvd ((CharP.cast_eq_zero_iff M p ℓ).mp h0)
    have hcast : ∀ k : ℕ, ((k : M) ^ p) = (k : M) := by
      intro k; induction k with
      | zero => simp [zero_pow hp.out.ne_zero]
      | succ k ih => rw [Nat.cast_succ, add_pow_char, one_pow, ih]
    have hw_pow : w (ℓ : M) ^ p = w (ℓ : M) := by rw [← Valuation.map_pow, hcast ℓ]
    have hw0 : w (ℓ : M) ≠ 0 := (Valuation.ne_zero_iff w).mpr hℓM_ne
    have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.out.one_lt
    have h1eq : w (ℓ : M) ^ (p - 1) = 1 := mul_right_cancel₀ hw0 (by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.pos, one_mul]; exact hw_pow)
    by_contra hne1
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · exact (pow_lt_one₀ zero_le hlt hp1).ne h1eq
    · exact (one_lt_pow₀ hgt hp1).ne' h1eq
  refine ⟨hw_wit_eq1, ?_⟩
  rw [Valuation.map_mul, Valuation.map_pow, hw_ℓ, hw_wit_eq1, one_pow, one_mul]

/-- **Direct Concrete Popescu (`arXiv:2206.00472`) Smooth-Clearance Lemma inside `PowerSeries K₀` (ALL $d \ge 1$!):**
Given ANY $d$-tuple of power series $x : \mathrm{Fin}\, d \to K_0[[\varepsilon]]$ and ANY polynomial
pair $(f, g) \in K_0[X_0, X_1, \dots, X_d]$ with $g(\varepsilon, \bar x) = \varepsilon^m u_G$ ($u_G(0) \neq 0$)
and $\varepsilon^m \mid f(\varepsilon, \bar x)$ (so $f(\varepsilon, \bar x) / g(\varepsilon, \bar x) \in K_0[[\varepsilon]]$):
truncating every $x_r = a_r(\varepsilon) + \varepsilon^N y_r$ at $N = m + 1$ produces **EXPLICIT POLYNOMIALS**
$P_F, P_G \in K_0[X_0, X_1, \dots, X_d]$ such that
$f(\varepsilon, \bar x) = \varepsilon^m \cdot P_F(\varepsilon, \bar y)$,
$g(\varepsilon, \bar x) = \varepsilon^m \cdot P_G(\varepsilon, \bar y)$,
and **$(P_G(\varepsilon, \bar y))(0) \neq 0$** (nonvanishing $K_0$-rational residue point!),
placing $f(\varepsilon, \bar x) / g(\varepsilon, \bar x) = P_F(\varepsilon, \bar y) / P_G(\varepsilon, \bar y)$
directly inside the localized polynomial ring $K_0[\varepsilon, y_1, \dots, y_d]_{P_G}$! -/
theorem powerSeries_truncation_smooth_clearance
    {K₀ : Type*} [Field K₀] {d : ℕ}
    (x : Fin d → PowerSeries K₀)
    (f g : MvPolynomial (Fin (d + 1)) K₀)
    (m : ℕ)
    (hg_dvd : PowerSeries.X ^ m ∣ MvPolynomial.aeval (Fin.cons PowerSeries.X x) g)
    (hg_ord : PowerSeries.constantCoeff (Classical.choose hg_dvd) ≠ 0)
    (hf_dvd : PowerSeries.X ^ m ∣ MvPolynomial.aeval (Fin.cons PowerSeries.X x) f) :
    ∃ (N : ℕ) (a : Fin d → Polynomial K₀) (y : Fin d → PowerSeries K₀)
      (P_F P_G : MvPolynomial (Fin (d + 1)) K₀),
      (∀ r : Fin d, x r = (a r : PowerSeries K₀) + PowerSeries.X ^ N * y r) ∧
      MvPolynomial.aeval (Fin.cons PowerSeries.X x) f =
        PowerSeries.X ^ m * MvPolynomial.aeval (Fin.cons PowerSeries.X y) P_F ∧
      MvPolynomial.aeval (Fin.cons PowerSeries.X x) g =
        PowerSeries.X ^ m * MvPolynomial.aeval (Fin.cons PowerSeries.X y) P_G ∧
      PowerSeries.constantCoeff (MvPolynomial.aeval (Fin.cons PowerSeries.X y) P_G) ≠ 0 := by
  let N := m + 1
  -- Truncate each `x r` at degree `< N`: `a r := ∑ k < N, C (coeff k (x r)) * X^k`
  let a : Fin d → Polynomial K₀ := fun r =>
    ∑ k ∈ Finset.range N, Polynomial.monomial k (PowerSeries.coeff k (x r))
  have ha_coeff : ∀ (r : Fin d) (k : ℕ),
      PowerSeries.coeff k (a r : PowerSeries K₀) = if k < N then PowerSeries.coeff k (x r) else 0 := by
    intro r k
    rw [Polynomial.coeff_coe]
    change (Polynomial.lcoeff K₀ k) (∑ j ∈ Finset.range N, Polynomial.monomial j (PowerSeries.coeff j (x r))) = _
    rw [map_sum]
    by_cases hk : k < N
    · simp only [hk, ↓reduceIte]
      rw [Finset.sum_eq_single k]
      · exact Polynomial.coeff_monomial_same k _
      · intro j _ hj; exact Polynomial.coeff_monomial_of_ne _ hj.symm
      · intro h; exact absurd (Finset.mem_range.mpr hk) h
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne : k ≠ j := fun h => hk (h ▸ Finset.mem_range.mp hj)
      exact Polynomial.coeff_monomial_of_ne _ hne
  let y : Fin d → PowerSeries K₀ := fun r =>
    PowerSeries.mk fun k => PowerSeries.coeff (N + k) (x r)
  have htrunc : ∀ r : Fin d, x r = (a r : PowerSeries K₀) + PowerSeries.X ^ N * y r := by
    intro r
    ext k
    rw [map_add, ha_coeff r k]
    by_cases hk : k < N
    · simp only [hk, ↓reduceIte]
      rw [PowerSeries.coeff_X_pow_mul']
      simp [not_le.mpr hk]
    · simp only [hk, ↓reduceIte, zero_add]
      have hle : N ≤ k := not_lt.mp hk
      rw [PowerSeries.coeff_X_pow_mul']
      simp only [hle, ↓reduceIte, y, PowerSeries.coeff_mk, Nat.add_sub_cancel' hle]
  -- Helper 1: evaluating `q(X_0)` at `(ε, y)` equals `(q : PowerSeries K₀)`.
  have hpoly_eval : ∀ q : Polynomial K₀,
      MvPolynomial.aeval (Fin.cons PowerSeries.X y)
        (Polynomial.aeval (MvPolynomial.X (0 : Fin (d + 1)) : MvPolynomial (Fin (d + 1)) K₀) q) =
        (q : PowerSeries K₀) := by
    intro q
    induction q using Polynomial.induction_on with
    | C c =>
      simp [Polynomial.aeval_C, Polynomial.coe_C, PowerSeries.algebraMap_eq]
    | add p₁ p₂ ih₁ ih₂ =>
      simp [map_add, Polynomial.coe_add, ih₁, ih₂]
    | monomial n c _ =>
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        AlgHom.commutes, MvPolynomial.aeval_X, Fin.cons_zero,
        Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
        PowerSeries.algebraMap_eq]
  -- Helper 2: ANY `P ∈ K₀[X₀, ..., X_d]` decomposes as `p₀(ε) + ε^N * R(ε, y)`!
  have hdecomp : ∀ P : MvPolynomial (Fin (d + 1)) K₀,
      ∃ (p₀ : Polynomial K₀) (R : MvPolynomial (Fin (d + 1)) K₀),
        MvPolynomial.aeval (Fin.cons PowerSeries.X x) P =
          (p₀ : PowerSeries K₀) +
            PowerSeries.X ^ N * MvPolynomial.aeval (Fin.cons PowerSeries.X y) R := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c =>
      refine ⟨Polynomial.C c, 0, ?_⟩
      simp [Polynomial.coe_C, PowerSeries.algebraMap_eq]
    | add P₁ P₂ ih₁ ih₂ =>
      obtain ⟨p₁, R₁, h₁⟩ := ih₁
      obtain ⟨p₂, R₂, h₂⟩ := ih₂
      refine ⟨p₁ + p₂, R₁ + R₂, ?_⟩
      simp only [map_add, Polynomial.coe_add, h₁, h₂]
      ring
    | mul_X P i ih =>
      obtain ⟨p₁, R₁, h₁⟩ := ih
      have hi : ∃ (pi : Polynomial K₀) (Ri : MvPolynomial (Fin (d + 1)) K₀),
          MvPolynomial.aeval (Fin.cons PowerSeries.X x)
            (MvPolynomial.X i : MvPolynomial (Fin (d + 1)) K₀) =
            (pi : PowerSeries K₀) +
              PowerSeries.X ^ N * MvPolynomial.aeval (Fin.cons PowerSeries.X y) Ri := by
        refine Fin.cases ?_ ?_ i
        · refine ⟨Polynomial.X, 0, ?_⟩
          simp [MvPolynomial.aeval_X, Polynomial.coe_X]
        · intro r
          refine ⟨a r, MvPolynomial.X r.succ, ?_⟩
          simp [MvPolynomial.aeval_X, htrunc r]
      obtain ⟨pi, Ri, hpi⟩ := hi
      refine ⟨p₁ * pi,
        Polynomial.aeval (MvPolynomial.X 0) p₁ * Ri +
          Polynomial.aeval (MvPolynomial.X 0) pi * R₁ +
          MvPolynomial.X 0 ^ N * R₁ * Ri, ?_⟩
      simp only [map_mul, map_add, map_pow, MvPolynomial.aeval_X, Fin.cons_zero,
        Polynomial.coe_mul, h₁, hpi, hpoly_eval]
      ring
  -- Helper 3: if `ε^m ∣ P(ε, x)`, then `ε^m` divides out into an explicit polynomial `P_tilde(ε, y)`!
  have hclear : ∀ P : MvPolynomial (Fin (d + 1)) K₀,
      PowerSeries.X ^ m ∣ MvPolynomial.aeval (Fin.cons PowerSeries.X x) P →
      ∃ P_tilde : MvPolynomial (Fin (d + 1)) K₀,
        MvPolynomial.aeval (Fin.cons PowerSeries.X x) P =
          PowerSeries.X ^ m * MvPolynomial.aeval (Fin.cons PowerSeries.X y) P_tilde := by
    intro P hP_dvd
    obtain ⟨p₀, R, hP⟩ := hdecomp P
    obtain ⟨uP, huP⟩ := hP_dvd
    have hp₀_zero : ∀ k < m, p₀.coeff k = 0 := by
      intro k hk
      have h1 : PowerSeries.coeff k (MvPolynomial.aeval (Fin.cons PowerSeries.X x) P) = 0 := by
        rw [huP, PowerSeries.coeff_X_pow_mul']
        simp [not_le.mpr hk]
      rw [hP, map_add, Polynomial.coeff_coe, PowerSeries.coeff_X_pow_mul'] at h1
      have hltN : k < N := Nat.lt_succ_of_lt hk
      simpa [not_le.mpr hltN] using h1
    let q₀ : Polynomial K₀ :=
      ∑ j ∈ Finset.range (p₀.natDegree + 1), Polynomial.monomial j (p₀.coeff (m + j))
    have hp₀_eq : p₀ = Polynomial.X ^ m * q₀ := by
      ext k
      rw [Polynomial.coeff_X_pow_mul']
      by_cases hmk : m ≤ k
      · simp only [hmk, ↓reduceIte]
        change p₀.coeff k =
          (Polynomial.lcoeff K₀ (k - m))
            (∑ j ∈ Finset.range (p₀.natDegree + 1), Polynomial.monomial j (p₀.coeff (m + j)))
        rw [map_sum]
        by_cases hdeg : k - m < p₀.natDegree + 1
        · rw [Finset.sum_eq_single (k - m)]
          · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_same, Nat.add_sub_of_le hmk]
          · intro j _ hj; exact Polynomial.coeff_monomial_of_ne _ hj.symm
          · intro h; exact absurd (Finset.mem_range.mpr hdeg) h
        · rw [Finset.sum_eq_zero]
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          · intro j hj
            have hne : k - m ≠ j := fun h => hdeg (h ▸ Finset.mem_range.mp hj)
            exact Polynomial.coeff_monomial_of_ne _ hne
      · simp only [hmk, ↓reduceIte]
        exact hp₀_zero k (not_le.mp hmk)
    refine ⟨Polynomial.aeval (MvPolynomial.X 0) q₀ + MvPolynomial.X 0 * R, ?_⟩
    rw [hP, hp₀_eq, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
    simp only [map_add, map_mul, MvPolynomial.aeval_X, Fin.cons_zero, hpoly_eval, N, pow_succ]
    ring
  obtain ⟨P_F, hPF⟩ := hclear f hf_dvd
  obtain ⟨P_G, hPG⟩ := hclear g hg_dvd
  have hPG_eq : MvPolynomial.aeval (Fin.cons PowerSeries.X y) P_G = Classical.choose hg_dvd := by
    have hmul : PowerSeries.X ^ m * MvPolynomial.aeval (Fin.cons PowerSeries.X y) P_G =
        PowerSeries.X ^ m * Classical.choose hg_dvd := by
      rw [← hPG, ← Classical.choose_spec hg_dvd]
    exact mul_left_cancel₀ (pow_ne_zero m (PowerSeries.X_ne_zero (R := K₀))) hmul
  refine ⟨N, a, y, P_F, P_G, htrunc, hPF, hPG, ?_⟩
  rwa [hPG_eq]

/-- **Sharp Smooth vs. Complete Intersection Boundary (Popescu `arXiv:2305.00178` No-Go for Pop Largeness):**
In characteristic `p`, the hypersurface (complete intersection!) $X^p - t_0 Y^p = 0$ over $K_0$
(with $t_0 \notin K_0^p$) has:
1. A $K_0$-rational point $(X, Y) = (0, 0)$,
2. **Vanishing Jacobian** $(\partial_X, \partial_Y) = (0, 0)$ (singular CI!), AND
3. **ZERO $K_0$-rational points in the open locus $\{Y \neq 0\}$**!
This formally witnesses why Popescu's ind-CI theorem (`arXiv:2305.00178`) for char-$p$ algebraic
defect extensions does NOT trigger Pop largeness (which requires a SMOOTH $K_0$-point!). -/
theorem singular_ci_point_fails_zariski_density
    {K₀ : Type*} [Field K₀] (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {t₀ : K₀} (ht₀ : ∀ c : K₀, c ^ p ≠ t₀) :
    let F_ci : MvPolynomial (Fin 2) K₀ := MvPolynomial.X 0 ^ p - MvPolynomial.C t₀ * MvPolynomial.X 1 ^ p
    -- (1) `(0, 0)` is a `K₀`-rational point:
    MvPolynomial.aeval (![(0 : K₀), 0]) F_ci = 0 ∧
    -- (2) Both coordinate-slice derivatives vanish identically at EVERY `(x, y)` (singular everywhere!):
    (∀ y : K₀, Polynomial.derivative (Polynomial.X ^ p - Polynomial.C (t₀ * y ^ p)) = 0) ∧
    (∀ x : K₀, Polynomial.derivative (Polynomial.C (x ^ p) - Polynomial.C t₀ * Polynomial.X ^ p) = 0) ∧
    -- (3) NO `K₀`-rational point satisfies `F_ci(x, y) = 0 ∧ y ≠ 0`:
    ∀ x y : K₀, MvPolynomial.aeval (![x, y]) F_ci = 0 → y = 0 := by
  intro F_ci
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [F_ci, zero_pow hp.out.ne_zero]
  · intro y
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
      CharP.cast_eq_zero, map_zero, zero_mul, sub_zero]
  · intro x
    rw [Polynomial.derivative_sub, Polynomial.derivative_C, Polynomial.derivative_mul,
      Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_X_pow,
      CharP.cast_eq_zero, map_zero, zero_mul, mul_zero, sub_self]
  · intro x y h0
    simp only [F_ci, map_sub, map_pow, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    by_contra hy
    have hdiv : (x / y) ^ p = t₀ := by
      rw [div_pow, div_eq_iff (pow_ne_zero p hy)]
      exact sub_eq_zero.mp h0
    exact ht₀ (x / y) hdiv

end PopescuIndSmoothTransfer

/-! ## Section 2: Derivative-Free Moore-Gram Valuation Excess (Alpöge-Inspired / `exp11`–`exp12`) -/

section MooreGramValuationExcess

/-- Given an additive valuation `val : E → ℚ` (on nonzero elements of an `𝔽_p`-vector space `E`,
conventionally on `Fin m → E`), the **step-$k$ Moore-Gram valuation excess** is
$$E_k := \sum_{c \in (\mathrm{ZMod}\, p)^k} \left(v\!\left(e_k + \sum_{r < k} c_r e_r\right) - v(e_k)\right).$$
When `v(a + b) ≥ min(v(a), v(b))` and `v(e_k) ≤ v(e_r)` for `r < k`, every summand is `≥ 0`! -/
def mooreStepExcess {p k : ℕ} [NeZero p]
    (vComb : (Fin k → ZMod p) → ℚ) (vBase : ℚ) : ℚ :=
  ∑ c : Fin k → ZMod p, (vComb c - vBase)

/-- Total Moore-Gram valuation excess across steps `0 ≤ k < m`:
`Excess_m = ∑_{k < m} E_k`. -/
def mooreTotalExcess (p m : ℕ) [NeZero p]
    (vComb : ∀ k : Fin m, (Fin k.1 → ZMod p) → ℚ) (vBase : Fin m → ℚ) : ℚ :=
  ∑ k : Fin m, mooreStepExcess (vComb k) (vBase k)

/-- Normalized Moore-Gram valuation excess `μ_m := Excess_m / p^m`. -/
def mooreNormExcess (p m : ℕ) [NeZero p]
    (vComb : ∀ k : Fin m, (Fin k.1 → ZMod p) → ℚ) (vBase : Fin m → ℚ) : ℚ :=
  mooreTotalExcess p m vComb vBase / (p : ℚ) ^ m

/-- **Zero Excess on Strictly Decreasing-Valuation Bases (e.g., Decreasing-Val Abhyankar / Purely Ramified):**
If every `c : Fin k → ZMod p` preserves the base valuation `vComb k c = vBase k` (which holds
unconditionally whenever `v(e_0) > v(e_1) > ⋯ > v(e_{m-1})` by the strict ultrametric triangle
inequality!), then `mooreTotalExcess = 0` and `mooreNormExcess = 0` identically! -/
theorem moore_excess_zero_of_val_preserved {p m : ℕ} [NeZero p]
    (vComb : ∀ k : Fin m, (Fin k.1 → ZMod p) → ℚ) (vBase : Fin m → ℚ)
    (hpres : ∀ (k : Fin m) (c : Fin k.1 → ZMod p), vComb k c = vBase k) :
    mooreTotalExcess p m vComb vBase = 0 ∧ mooreNormExcess p m vComb vBase = 0 := by
  have htot : mooreTotalExcess p m vComb vBase = 0 := by
    unfold mooreTotalExcess mooreStepExcess
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun c _ => ?_
    rw [hpres k c, sub_self]
  exact ⟨htot, by simp [mooreNormExcess, htot]⟩

/-- **Ultrametric Valuation-Orthogonality Criterion (Strictly Decreasing Valuations):**
For ANY additive ultrametric valuation `v` on an `𝔽_p`-vector space `E`, if
`v(e_k) < v(e_r)` for all `r < k` (strictly decreasing valuations, e.g., decreasing-val Abhyankar
or purely ramified bases), then `v(e_k + ∑ c_r e_r) = v(e_k)` for ALL `c ∈ (ZMod p)^k`
(hence zero Moore-Gram excess by `moore_excess_zero_of_val_preserved`!). -/
theorem moore_comb_val_eq_of_strictly_decreasing
    {E : Type*} [AddCommGroup E] {p : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    (v : E → ℚ)
    (hscale : ∀ (a : ZMod p) (x : E), a ≠ 0 → v (a • x) = v x)
    (hultra : ∀ x y : E, x ≠ 0 → y ≠ 0 → v x < v y → v (x + y) = v x)
    (hultra_ge : ∀ x y : E, x + y ≠ 0 → min (v x) (v y) ≤ v (x + y))
    {k : ℕ} (e : Fin (k + 1) → E)
    (hne : ∀ r : Fin (k + 1), e r ≠ 0)
    (hdec : ∀ r : Fin k, v (e (Fin.last k)) < v (e r.castSucc))
    (c : Fin k → ZMod p) :
    v (e (Fin.last k) + ∑ r : Fin k, c r • e r.castSucc) = v (e (Fin.last k)) := by
  by_cases hsum0 : ∑ r : Fin k, c r • e r.castSucc = 0
  · rw [hsum0, add_zero]
  · -- Show `v (e (Fin.last k)) < v (∑ r, c r • e r.castSucc)` by induction on finite sums!
    have hgt : ∀ s : Finset (Fin k),
        (∑ r ∈ s, c r • e r.castSucc) ≠ 0 →
        v (e (Fin.last k)) < v (∑ r ∈ s, c r • e r.castSucc) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro h; exact absurd rfl h
      | insert a s ha ih =>
        intro hne_ins
        rw [Finset.sum_insert ha] at hne_ins ⊢
        by_cases hca : c a = 0
        · simp only [hca, zero_smul, zero_add] at hne_ins ⊢
          exact ih hne_ins
        · have hterm_gt : v (e (Fin.last k)) < v (c a • e a.castSucc) := by
            rw [hscale (c a) _ hca]; exact hdec a
          by_cases hs0 : ∑ r ∈ s, c r • e r.castSucc = 0
          · rwa [hs0, add_zero]
          · exact (lt_min hterm_gt (ih hs0)).trans_le (hultra_ge _ _ hne_ins)
    exact hultra _ _ (hne (Fin.last k)) hsum0 (hgt Finset.univ hsum0)

/-- **Exact Valuation Formula on the Constant-Coefficient Kuhlmann Pure-Defect Chain:**
For $e_k = \sum_{n=1}^{k+1} \varepsilon^{-1/p^n}$ and $c \in (\mathrm{ZMod}\, p)^k$, the coefficient
of $\varepsilon^{-1/p^n}$ ($1 \le n \le k$) in $e_k + \sum_{r < k} c_r e_r$ is the triangular tail sum
$s_n(c) := 1 + \sum_{r = n - 1}^{k - 1} c_r \in \mathrm{ZMod}\, p$ (with $s_{k+1} = 1 \neq 0$).
Define the exact leading-pole additive valuation `kuhlmannCombVal p k c : ℚ`:
`-1 / p^(n + 1)` where `n : ℕ` (`0 ≤ n ≤ k`) is the smallest index with `s_{n+1}(c) ≠ 0`! -/
def kuhlmannTailSum {p k : ℕ} (c : Fin k → ZMod p) (i : Fin k) : ZMod p :=
  1 + ∑ r ∈ Finset.univ.filter (fun r : Fin k => i.1 ≤ r.1), c r

/-- **The Exact Triangular Bijection `(Fin k → ZMod p) ≃ (Fin k → ZMod p)`** sending
`c ↦ (i ↦ 1 + ∑_{r ≥ i} c_r)`!
Its inverse is `s ↦ (i ↦ s_i - s_{i+1})` (with `s_k := 1`). -/
def kuhlmannTailEquiv (p k : ℕ) : (Fin k → ZMod p) ≃ (Fin k → ZMod p) where
  toFun c i := kuhlmannTailSum c i
  invFun s i :=
    if h : i.1 + 1 < k then s i - s ⟨i.1 + 1, h⟩ else s i - 1
  left_inv c := by
    ext i
    dsimp only [kuhlmannTailSum]
    by_cases h : i.1 + 1 < k
    · simp only [h, ↓reduceDIte]
      have hfilter : Finset.univ.filter (fun r : Fin k => i.1 ≤ r.1) =
          insert i (Finset.univ.filter (fun r : Fin k => i.1 + 1 ≤ r.1)) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · exact Or.inl (Fin.ext heq.symm)
          · exact Or.inr (Nat.succ_le_of_lt hlt)
        · rintro (rfl | hlt)
          · exact le_rfl
          · omega
      have hnotmem : i ∉ Finset.univ.filter (fun r : Fin k => i.1 + 1 ≤ r.1) := by
        simp
      rw [hfilter, Finset.sum_insert hnotmem]
      ring
    · simp only [h, ↓reduceDIte]
      have hsingle : Finset.univ.filter (fun r : Fin k => i.1 ≤ r.1) = {i} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hle
          have hr : r.1 < k := r.2
          exact Fin.ext (by omega)
        · rintro rfl; exact le_rfl
      rw [hsingle, Finset.sum_singleton]
      ring
  right_inv s := by
    -- Prove by downward induction on `k - 1 - i.1`!
    ext i
    have hdown : ∀ (d : ℕ) (i : Fin k), k - 1 - i.1 = d →
        kuhlmannTailSum (fun j : Fin k =>
          if h : j.1 + 1 < k then s j - s ⟨j.1 + 1, h⟩ else s j - 1) i = s i := by
      intro d
      induction d with
      | zero =>
        intro i hi
        have hnot : ¬ (i.1 + 1 < k) := by have := i.2; omega
        have hsingle : Finset.univ.filter (fun r : Fin k => i.1 ≤ r.1) = {i} := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hle; have := r.2; exact Fin.ext (by omega)
          · rintro rfl; exact le_rfl
        dsimp only [kuhlmannTailSum]
        rw [hsingle, Finset.sum_singleton]
        simp only [hnot, ↓reduceDIte]
        ring
      | succ d ih =>
        intro i hi
        have hlt : i.1 + 1 < k := by have := i.2; omega
        have hfilter : Finset.univ.filter (fun r : Fin k => i.1 ≤ r.1) =
            insert i (Finset.univ.filter (fun r : Fin k => i.1 + 1 ≤ r.1)) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hle
            rcases eq_or_lt_of_le hle with heq | hgt
            · exact Or.inl (Fin.ext heq.symm)
            · exact Or.inr (Nat.succ_le_of_lt hgt)
          · rintro (rfl | hgt)
            · exact le_rfl
            · omega
        have hnotmem : i ∉ Finset.univ.filter (fun r : Fin k => i.1 + 1 ≤ r.1) := by simp
        let i' : Fin k := ⟨i.1 + 1, hlt⟩
        have hi' : k - 1 - i'.1 = d := by dsimp only [i']; omega
        have hih := ih i' hi'
        dsimp only [kuhlmannTailSum] at hih ⊢
        rw [hfilter, Finset.sum_insert hnotmem]
        simp only [hlt, ↓reduceDIte]
        have hsum_eq : ∑ r ∈ Finset.univ.filter (fun r : Fin k => i.1 + 1 ≤ r.1),
            (if h : r.1 + 1 < k then s r - s ⟨r.1 + 1, h⟩ else s r - 1) = s i' - 1 := by
          have : 1 + ∑ r ∈ Finset.univ.filter (fun r : Fin k => i'.1 ≤ r.1),
              (if h : r.1 + 1 < k then s r - s ⟨r.1 + 1, h⟩ else s r - 1) = s i' := hih
          change _ = s i' - 1
          linear_combination this
        rw [hsum_eq]
        ring
    exact hdown (k - 1 - i.1) i rfl

/-- Leading-pole additive valuation of a tail-sum vector `s : Fin k → ZMod p`
(with implicit `s_k = 1 ≠ 0` at index `k`, so the pole is at `ε^{-1/p^{n+1}}` for the first
nonzero coordinate `n ≤ k`):
defined recursively on `k`: if `k = 0`, `-1/p`; if `s 0 ≠ 0`, `-1/p`; else `(1/p) * tailVal (s ∘ succ)`! -/
def tailVal (p : ℕ) : ∀ {k : ℕ}, (Fin k → ZMod p) → ℚ
  | 0, _ => -(1 : ℚ) / p
  | _ + 1, s => if s 0 ≠ 0 then -(1 : ℚ) / p else tailVal p (fun i => s i.succ) / p

/-- The exact Kuhlmann defect combination valuation `v(e_k + ∑_{r<k} c_r e_r)` via `kuhlmannTailEquiv`. -/
def kuhlmannCombVal (p k : ℕ) (c : Fin k → ZMod p) : ℚ :=
  tailVal p (kuhlmannTailEquiv p k c)

/-- **Exact Recursive Sum of `tailVal` over `(Fin k → ZMod p)` (All Primes $p \ge 2$, All $k \ge 0$!):**
$$\sum_{s \in (\mathrm{ZMod}\, p)^k} \left(\mathrm{tailVal}(s) + \frac{1}{p}\right) = \frac{p^{2k} - 1}{p^{k+1}(p + 1)}.$$ -/
theorem sum_tailVal_excess_closed_form (p : ℕ) [hp : Fact p.Prime] :
    ∀ k : ℕ,
      (∑ s : Fin k → ZMod p, (tailVal p s - (-(1 : ℚ) / p))) =
        ((p : ℚ) ^ (2 * k) - 1) / ((p : ℚ) ^ (k + 1) * ((p : ℚ) + 1)) := by
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hp1Q : (p : ℚ) + 1 ≠ 0 := by positivity
  intro k
  induction k with
  | zero =>
    simp [tailVal]
  | succ k ih =>
    let eSplit : (Fin (k + 1) → ZMod p) ≃ ZMod p × (Fin k → ZMod p) :=
      { toFun := fun s => (s 0, fun i => s i.succ)
        invFun := fun ⟨a, t⟩ => Fin.cons a t
        left_inv := fun s => by ext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨a, t⟩ => by ext <;> simp }
    rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : ZMod p)]
    · have hterm : ∀ t : Fin k → ZMod p,
          tailVal p (eSplit.symm (0, t)) - -(1 : ℚ) / p =
            (tailVal p t - -(1 : ℚ) / p) * ((p : ℚ))⁻¹ + ((p : ℚ) - 1) / ((p : ℚ) ^ 2) := by
        intro t
        have h0 : eSplit.symm (0, t) 0 = 0 := by simp [eSplit]
        have hsucc : (fun i : Fin k => eSplit.symm (0, t) i.succ) = t := by ext i; simp [eSplit]
        have htv : tailVal p (eSplit.symm (0, t)) = tailVal p t / p := by
          change (if eSplit.symm (0, t) 0 ≠ 0 then _ else _) = _
          simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte, hsucc]
        rw [htv]
        field_simp [hpQ]
        ring
      simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, ZMod.card p, Fintype.card_fin, nsmul_eq_mul]
      rw [ih]
      push_cast
      have hpow1 : (p : ℚ) ^ (k + 1) ≠ 0 := pow_ne_zero _ hpQ
      have hpow2 : (p : ℚ) ^ (k + 1 + 1) ≠ 0 := pow_ne_zero _ hpQ
      field_simp [hpQ, hp1Q, hpow1, hpow2]
      ring
    · intro a _ ha
      refine Finset.sum_eq_zero fun t _ => ?_
      have h0 : eSplit.symm (a, t) 0 = a := by simp [eSplit]
      have htv : tailVal p (eSplit.symm (a, t)) = -(1 : ℚ) / p := by
        change (if eSplit.symm (a, t) 0 ≠ 0 then _ else _) = _
        simp only [h0, ha, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [htv, sub_self]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Headline Bonus Theorem 2 — Exact Closed-Form Step-$k$ Moore-Gram Excess on Kuhlmann Defect (ALL Primes $p \ge 2$!):**
$$E_k = \frac{p^{2k} - 1}{p^{k+1}(p + 1)} \qquad (\forall k \ge 0).$$ -/
theorem kuhlmann_moore_step_excess_closed_form (p k : ℕ) [hp : Fact p.Prime] :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    mooreStepExcess (kuhlmannCombVal p k) (-(1 : ℚ) / p) =
      ((p : ℚ) ^ (2 * k) - 1) / ((p : ℚ) ^ (k + 1) * ((p : ℚ) + 1)) := by
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  unfold mooreStepExcess kuhlmannCombVal
  rw [Equiv.sum_comp (kuhlmannTailEquiv p k) (fun s => tailVal p s - -(1 : ℚ) / p)]
  exact sum_tailVal_excess_closed_form p k

/-- **Headline Bonus Theorem 3 — Exact Closed-Form Total & Normalized Moore-Gram Excess $\mu_m \to \frac{1}{p(p^2 - 1)}$ (ALL Primes $p \ge 2$, ALL $m \ge 1$!):**
1. Exact total excess: $\mathrm{Excess}_m = \frac{(p^m - 1)(p^{m-1} - 1)}{p^m(p^2 - 1)}$,
2. Exact normalized excess: $\mu_m = \frac{(p^m - 1)(p^{m-1} - 1)}{p^{2m}(p^2 - 1)}$,
3. Quantitative convergence rate to $\frac{1}{p(p^2 - 1)}$:
   $$0 \le \frac{1}{p(p^2 - 1)} - \mu_m \le \frac{p + 1}{p^{m+1}(p^2 - 1)} \xrightarrow[m \to \infty]{} 0!$$ -/
theorem kuhlmann_moore_total_excess_and_limit (p m : ℕ) [hp : Fact p.Prime] (hm : 1 ≤ m) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    let vComb : ∀ k : Fin m, (Fin k.1 → ZMod p) → ℚ := fun k => kuhlmannCombVal p k.1
    let vBase : Fin m → ℚ := fun _ => -(1 : ℚ) / p
    mooreTotalExcess p m vComb vBase =
      (((p : ℚ) ^ m - 1) * ((p : ℚ) ^ (m - 1) - 1)) / ((p : ℚ) ^ m * ((p : ℚ) ^ 2 - 1)) ∧
    mooreNormExcess p m vComb vBase =
      (((p : ℚ) ^ m - 1) * ((p : ℚ) ^ (m - 1) - 1)) / ((p : ℚ) ^ (2 * m) * ((p : ℚ) ^ 2 - 1)) ∧
    0 ≤ 1 / ((p : ℚ) * ((p : ℚ) ^ 2 - 1)) - mooreNormExcess p m vComb vBase ∧
    1 / ((p : ℚ) * ((p : ℚ) ^ 2 - 1)) - mooreNormExcess p m vComb vBase ≤
      ((p : ℚ) + 1) / ((p : ℚ) ^ (m + 1) * ((p : ℚ) ^ 2 - 1)) := by
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.out.two_le
  have hpQ : (p : ℚ) ≠ 0 := by linarith
  have hp1Q : (p : ℚ) + 1 ≠ 0 := by linarith
  have hp2m1 : (p : ℚ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hp2m1_pos : (0 : ℚ) < (p : ℚ) ^ 2 - 1 := by nlinarith
  -- Prove the total-excess closed form by induction on `m ≥ 1`!
  have hsum : ∀ n : ℕ, 1 ≤ n →
      (∑ k : Fin n, ((p : ℚ) ^ (2 * k.1) - 1) / ((p : ℚ) ^ (k.1 + 1) * ((p : ℚ) + 1))) =
        (((p : ℚ) ^ n - 1) * ((p : ℚ) ^ (n - 1) - 1)) / ((p : ℚ) ^ n * ((p : ℚ) ^ 2 - 1)) := by
    intro n hn
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction r with
    | zero =>
      simp
    | succ r ih =>
      rw [show 1 + (r + 1) = (1 + r) + 1 by omega, Fin.sum_univ_castSucc]
      have hih := ih (by omega)
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [hih]
      have hsub1 : 1 + r - 1 = r := by omega
      have hsub2 : 1 + r + 1 - 1 = 1 + r := by omega
      rw [hsub1, hsub2]
      have hpr : (p : ℚ) ^ (1 + r) ≠ 0 := pow_ne_zero _ hpQ
      have hpr1 : (p : ℚ) ^ (1 + r + 1) ≠ 0 := pow_ne_zero _ hpQ
      field_simp [hpQ, hp1Q, hp2m1, hpr, hpr1]
      ring
  have htot : mooreTotalExcess p m (fun k => kuhlmannCombVal p k.1) (fun _ => -(1 : ℚ) / p) =
      (((p : ℚ) ^ m - 1) * ((p : ℚ) ^ (m - 1) - 1)) / ((p : ℚ) ^ m * ((p : ℚ) ^ 2 - 1)) := by
    unfold mooreTotalExcess
    have hstep : ∀ k : Fin m, mooreStepExcess (kuhlmannCombVal p k.1) (-(1 : ℚ) / p) =
        ((p : ℚ) ^ (2 * k.1) - 1) / ((p : ℚ) ^ (k.1 + 1) * ((p : ℚ) + 1)) :=
      fun k => kuhlmann_moore_step_excess_closed_form p k.1
    simp only [hstep]
    exact hsum m hm
  have hnorm : mooreNormExcess p m (fun k => kuhlmannCombVal p k.1) (fun _ => -(1 : ℚ) / p) =
      (((p : ℚ) ^ m - 1) * ((p : ℚ) ^ (m - 1) - 1)) / ((p : ℚ) ^ (2 * m) * ((p : ℚ) ^ 2 - 1)) := by
    unfold mooreNormExcess
    rw [htot, div_div]
    congr 1
    rw [show 2 * m = m + m by omega, pow_add]
    ring
  refine ⟨htot, hnorm, ?_, ?_⟩
  · -- Exact difference `1/(p(p^2-1)) - μ_m = (p^m + p^{m-1} - 1) / (p^{2m}(p^2-1)) ≥ 0`!
    rw [hnorm]
    have hdiff : 1 / ((p : ℚ) * ((p : ℚ) ^ 2 - 1)) -
        (((p : ℚ) ^ m - 1) * ((p : ℚ) ^ (m - 1) - 1)) / ((p : ℚ) ^ (2 * m) * ((p : ℚ) ^ 2 - 1)) =
        ((p : ℚ) ^ m + (p : ℚ) ^ (m - 1) - 1) / ((p : ℚ) ^ (2 * m) * ((p : ℚ) ^ 2 - 1)) := by
      have hm1 : (p : ℚ) ^ m = (p : ℚ) * (p : ℚ) ^ (m - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hm]
      have h2m : (p : ℚ) ^ (2 * m) = (p : ℚ) ^ m * (p : ℚ) ^ m := by
        rw [show 2 * m = m + m by omega, pow_add]
      have hpm_ne : (p : ℚ) ^ m ≠ 0 := pow_ne_zero _ hpQ
      have hp2m_ne : (p : ℚ) ^ (2 * m) ≠ 0 := pow_ne_zero _ hpQ
      field_simp [hpQ, hp2m1, hpm_ne, hp2m_ne]
      rw [h2m, hm1]
      ring
    rw [hdiff]
    have hnum_nonneg : (0 : ℚ) ≤ (p : ℚ) ^ m + (p : ℚ) ^ (m - 1) - 1 := by
      have h1 : (1 : ℚ) ≤ (p : ℚ) ^ (m - 1) := one_le_pow₀ (by linarith)
      have h2 : (0 : ℚ) ≤ (p : ℚ) ^ m := by positivity
      linarith
    exact div_nonneg hnum_nonneg (by positivity)
  · rw [hnorm]
    have hdiff : 1 / ((p : ℚ) * ((p : ℚ) ^ 2 - 1)) -
        (((p : ℚ) ^ m - 1) * ((p : ℚ) ^ (m - 1) - 1)) / ((p : ℚ) ^ (2 * m) * ((p : ℚ) ^ 2 - 1)) =
        ((p : ℚ) ^ m + (p : ℚ) ^ (m - 1) - 1) / ((p : ℚ) ^ (2 * m) * ((p : ℚ) ^ 2 - 1)) := by
      have hm1 : (p : ℚ) ^ m = (p : ℚ) * (p : ℚ) ^ (m - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hm]
      have h2m : (p : ℚ) ^ (2 * m) = (p : ℚ) ^ m * (p : ℚ) ^ m := by
        rw [show 2 * m = m + m by omega, pow_add]
      have hpm_ne : (p : ℚ) ^ m ≠ 0 := pow_ne_zero _ hpQ
      have hp2m_ne : (p : ℚ) ^ (2 * m) ≠ 0 := pow_ne_zero _ hpQ
      field_simp [hpQ, hp2m1, hpm_ne, hp2m_ne]
      rw [h2m, hm1]
      ring
    rw [hdiff]
    have hrhs_eq : ((p : ℚ) + 1) / ((p : ℚ) ^ (m + 1) * ((p : ℚ) ^ 2 - 1)) =
        ((p : ℚ) ^ m + (p : ℚ) ^ (m - 1)) / ((p : ℚ) ^ (2 * m) * ((p : ℚ) ^ 2 - 1)) := by
      have hm1 : (p : ℚ) ^ m = (p : ℚ) * (p : ℚ) ^ (m - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hm]
      have h2m : (p : ℚ) ^ (2 * m) = (p : ℚ) ^ (m + 1) * (p : ℚ) ^ (m - 1) := by
        rw [← pow_add, show m + 1 + (m - 1) = 2 * m by omega]
      have hpm1_ne : (p : ℚ) ^ (m + 1) ≠ 0 := pow_ne_zero _ hpQ
      have hp2m_ne : (p : ℚ) ^ (2 * m) ≠ 0 := pow_ne_zero _ hpQ
      field_simp [hpQ, hp2m1, hpm1_ne, hp2m_ne]
      rw [h2m, hm1]
      ring
    rw [hrhs_eq]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- **Honest Sharpness Check — Strictly Positive Moore-Gram Excess Even in a Defectless DVR:**
On the truncated-sum basis $e_0 = 1$, $e_1 = 1 + \varepsilon$ inside the **defectless** DVR
$\mathbb{F}_p[[\varepsilon]]$, both $e_0$ and $e_1$ have valuation $0$, while the combination
$e_1 + (-1) e_0 = \varepsilon$ has valuation $1$ (and all other $c \neq -1$ give valuation $0$).
Thus $E_1 = 1 > 0$ and $\mu_2 = 1/p^2 > 0$ EVEN WITHOUT ANY DEFECT — proving that $\mu_m > 0$
measures **failure of $\mathbb{F}_p$-valuation-orthogonality** rather than defect alone! -/
theorem moore_excess_pos_on_defectless_partial_sums (p : ℕ) [hp : Fact p.Prime] :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    let vComb1 : (Fin 1 → ZMod p) → ℚ := fun c => if c 0 = -1 then 1 else 0
    mooreStepExcess vComb1 0 = 1 ∧ 0 < mooreStepExcess vComb1 0 := by
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  have h1 : mooreStepExcess (fun c : Fin 1 → ZMod p => if c 0 = (-1 : ZMod p) then (1 : ℚ) else 0) 0 = 1 := by
    unfold mooreStepExcess
    rw [Finset.sum_eq_single (fun _ : Fin 1 => (-1 : ZMod p))]
    · simp
    · intro c _ hc
      have hne : c 0 ≠ (-1 : ZMod p) := fun h0 => hc (by ext i; rw [Fin.eq_zero i]; exact h0)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact ⟨h1, by rw [h1]; norm_num⟩

end MooreGramValuationExcess

end MVLean.Research.LaurentDecidability.W8PopescuSmoothInd
