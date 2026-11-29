import MVLean.Research.LaurentDecidability.W8Sigma3WildDefect
import MVLean.Research.LaurentDecidability.W8PopescuSmoothInd
import MVLean.Research.LaurentDecidability.W7Sigma3Abhyankar
import MVLean.Research.LaurentDecidability.FerociousAKE
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Solvable
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Wave 9 Pod 2 (`w9-defect-ci-separator`): Defect CI Non-Krasner-Open Collapse,
Pro-Solvable Non-Solvable Galois Transfer (`A₅`), General Rational-Function `(W-Disj)`,
and $\Sigma_3(m=1, d=2)$ Genus-$\ge 1$ Curves

This module formalizes Targets 2A and 2B of Wave 9 on the Frontier C Dual / $\Sigma_3$ frontier,
reusing and extending `W8Sigma3WildDefect.lean`, `W8PopescuSmoothInd.lean`,
`W7Sigma3Abhyankar.lean`, and `FerociousAKE.lean`.

## Contents
- **Section 1 (`DefectCINonKrasnerAndCollapse` — Target 2A):**
  - `coarse_henselian_additive_maxIdeal_surj` & `henselian_additive_tpow_ball_invariance`:
    $w$-Henselian surjectivity onto $\mathfrak{m}_w(H^*)$ and explicit $v(t)^M$-ball invariance
    for arbitrary mixed-rank `SeparableAdditiveOp K₀`.
  - `ferocious_ci_no_sol_of_val_not_pth_pow`: universal valuation barrier ($v(a_1)^p \le v(d)^{p-1}$
    with $v(d) \notin \Gamma^p \implies \forall z,\, z^p + a_1 z \neq d$).
  - `singular_ci_non_krasner_open` & `ferocious_ci_non_krasner_open`: strict violation of
    `PosLUBarrier.compact_krasner_exists_forall_exists_transfer`'s `hOpen` for BOTH singular CI
    $X^p - a Y^p = 0$ and degenerating ferocious CI $Z^p + a_1 Z = c$.
  - `ferocious_ci_open_failure_ball_of_not_pth_power` & `ferocious_ci_edge_solvable_sharp`:
    sharp open failure ball around $a_1 = 0$ whenever $c \notin K_0^p$.
  - `ferociousOp`, `ferocious_fixed_a1_disj_transfer`, &
    `degenerating_ferocious_ci_stdCoarsen_transfer`: unconditional collapse and transfer to ALL
    of $H^*$ for fixed-$a_1$ ferocious disjunctions AND degenerating non-Krasner-open ferocious
    CIs $Z^p + (y - a)^m Z = P(y)$ (all primes $p \ge 2$, all $m \ge 1$, even when $(p-1) \nmid m$!).
  - `undeformed_singular_ci_as_universal` & `twisted_singular_ci_rigid_iff_pth_power`:
    exact collapse of deformed ($K^p + \wp(K) = K$) and $t$-twisted ($a \in K_0^p$) singular CIs.
  - `as_not_mem_wp_sound_canonical_witness`, `as_not_mem_wp_iff_canonical_witness`, &
    `kuhlmann_defect_no_canonical_witness`: exact $\exists_2$ canonical witness for $c \notin \wp(K)$
    in discrete/$\mathbb{Z}$-group $\mathbb{F}_p$-residue Henselian fields vs. failure on Kuhlmann
    $p$-divisible defect subfields.
- **Section 2 (`ProSolvableGaloisTransfer` — Target 2B.1):**
  - Lean verification of Wave 8's $A_5$ pro-solvable Galois transfer bridge (closing the paper bridge
    100% inside Lean!).
- **Section 3 (`GeneralRationalWildDisjTransfer` — Target 2B.2):**
  - Exact algebraic local Laurent / partial-fraction splitting and unconditional global transfer of
    general rational-function mixed-rank Katz–Gabber `(W-Disj)` $P_i(y)/Q_i(y) \in L_i(K_0)$
    (arbitrary pole clusters AND non-split irreducible denominators!), purely inseparable rational
    rigidity, AND the all-prime degree-1 Berkovich open-cover counterexample proving global
    single-branch section rigidity fails for rational `(W-Disj)`.
- **Section 4 (`GenusGeOneCurvesSigma3D2` — Target 2B.3):**
  - Master all-prime genus-$g \ge 1$ Artin–Schreier superelliptic curve universal solvability theorem
    ($x_1^p - x_1 = A x_2^m + B$, $p \nmid m$, $m \ge 2$) + sharp $p \mid m$ counterexample
    ($x_1^p - x_1 = t x_2^p + 1$) + bounded-$x_2$ collapse.
  - Normic conic $\Sigma_3(1,2)$ obstruction over $K_0((\varepsilon))$ vs. unconditional transfer to $H^*$.
  - General 2-variable smooth curve $w$-Hensel lifting & $\Sigma_3(m=1, d=2)$ non-compact
    tame-stratified transfer engine.
-/

namespace MVLean.Research.LaurentDecidability.W9DefectCISeparator

open MVLean.Algebra.ValuedFields
open MVLean.Research.MixedCharEI
open MVLean.Research.MixedCharEI.HigherRV
open MVLean.Research.LaurentDecidability.PerfectoidCoarsening
open MVLean.Research.LaurentDecidability.FerociousAKE
open MVLean.Research.LaurentDecidability.PosLUBarrier
open MVLean.Research.LaurentDecidability.W7Sigma3Abhyankar
open MVLean.Research.LaurentDecidability.W8Sigma3WildDefect
open Polynomial

universe u v

/-! ## Section 1: Target 2A — Char-$p$ Algebraic Defect Complete Intersections:
Non-Krasner-Openness, Sharp Failure-Ball Barriers, Degenerating Ferocious Collapse,
Deformed / $t$-Twisted Singular CIs, and Exact $\exists_2$ AS Non-Splitting Witness -/

section DefectCINonKrasnerAndCollapse

variable {K₀ : Type u} [Field K₀] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]

/-- Helper: `zpow` strict monotonicity for a uniformizer `0 < v t < 1`. -/
private lemma zpow_val_lt_w9 (v : Valuation K₀ Γ₀) {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    {m n : ℤ} (hmn : m < n) :
    (((Units.mk0 (v t) ht0) ^ n : ValGroup Γ₀) : Γ₀) <
      (((Units.mk0 (v t) ht0) ^ m : ValGroup Γ₀) : Γ₀) := by
  have htU : Units.mk0 (v t) ht0 < 1 := Units.val_lt_val.mp ht1
  have hd : 0 < n - m := sub_pos.mpr hmn
  lift (n - m) to ℕ using hd.le with k hk
  have hk0 : k ≠ 0 := by omega
  have hpow : (Units.mk0 (v t) ht0) ^ k < 1 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    clear hk0 hk hd
    induction j with
    | zero => simpa using htU
    | succ j ih =>
      rw [pow_succ]
      calc (Units.mk0 (v t) ht0) ^ (j + 1) * Units.mk0 (v t) ht0
          < 1 * Units.mk0 (v t) ht0 := mul_lt_mul_left ih _
        _ = Units.mk0 (v t) ht0 := one_mul _
        _ < 1 := htU
  have hmul : (Units.mk0 (v t) ht0) ^ n < (Units.mk0 (v t) ht0) ^ m := by
    have h1 : (Units.mk0 (v t) ht0) ^ m * (Units.mk0 (v t) ht0) ^ (k : ℤ) <
        (Units.mk0 (v t) ht0) ^ m * 1 := by
      rw [zpow_natCast]
      exact mul_lt_mul_right hpow _
    rw [← zpow_add, mul_one, hk, add_sub_cancel] at h1
    exact h1
  exact Units.val_lt_val.mpr hmul

/-- Helper: `zpow` weak monotonicity for `0 < v t < 1`. -/
private lemma zpow_val_le_w9 (v : Valuation K₀ Γ₀) {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    {m n : ℤ} (hmn : m ≤ n) :
    (((Units.mk0 (v t) ht0) ^ n : ValGroup Γ₀) : Γ₀) ≤
      (((Units.mk0 (v t) ht0) ^ m : ValGroup Γ₀) : Γ₀) := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact le_rfl
  · exact (zpow_val_lt_w9 v ht0 ht1 hlt).le

/-- Helper: if `v (t ^ m) = v x ^ p` with `0 < v t < 1`, then `p ∣ m` (for `m : ℤ`). -/
private lemma prime_dvd_of_zpow_eq_pow_prime (v : Valuation K₀ Γ₀) (p : ℕ) [hp : Fact p.Prime]
    {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ k : ℤ, v c = ((Units.mk0 (v t) ht0) ^ k : ValGroup Γ₀))
    {m : ℤ} {x : K₀}
    (heq : v x ^ p = (((Units.mk0 (v t) ht0) ^ m : ValGroup Γ₀) : Γ₀)) :
    (p : ℤ) ∣ m := by
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero, zero_pow hp.out.ne_zero] at heq
    exact ((Units.mk0 (v t) ht0) ^ m).ne_zero heq.symm
  obtain ⟨k, hk⟩ := hgen x hx0
  have hpow : (((Units.mk0 (v t) ht0) ^ ((p : ℤ) * k) : ValGroup Γ₀) : Γ₀) =
      (((Units.mk0 (v t) ht0) ^ m : ValGroup Γ₀) : Γ₀) := by
    rw [← heq, hk]
    have h1 : ((Units.mk0 (v t) ht0) ^ k : ValGroup Γ₀) ^ p =
        (Units.mk0 (v t) ht0) ^ ((p : ℤ) * k) := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm]
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h1.symm
  have hmk : (p : ℤ) * k = m := by
    rcases lt_trichotomy ((p : ℤ) * k) m with hlt | he | hgt
    · exact absurd hpow (zpow_val_lt_w9 v ht0 ht1 hlt).ne'
    · exact he
    · exact absurd hpow (zpow_val_lt_w9 v ht0 ht1 hgt).ne
  exact ⟨k, hmk.symm⟩

/-- Helper: `v (t ^ n) = ((Units.mk0 (v t) ht0) ^ (n : ℤ))`. -/
private lemma val_pow_t_eq_zpow (v : Valuation K₀ Γ₀) {t : K₀} (ht0 : v t ≠ 0) (n : ℕ) :
    v (t ^ n) = (((Units.mk0 (v t) ht0) ^ (n : ℤ) : ValGroup Γ₀) : Γ₀) := by
  rw [Valuation.map_pow, zpow_natCast]
  simp [Units.val_pow_eq_pow_val]

/-- Helper: common `v(t)^B` upper bound on any finite set of elements in `K₀`. -/
private lemma exists_common_val_bound_w9 (v : Valuation K₀ Γ₀) {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ k : ℤ, v c = ((Units.mk0 (v t) ht0) ^ k : ValGroup Γ₀))
    {ι : Type*} (S : Finset ι) (f : ι → K₀) :
    ∃ B : ℤ, B ≤ 0 ∧ ∀ i ∈ S, v (f i) ≤ (((Units.mk0 (v t) ht0) ^ B : ValGroup Γ₀) : Γ₀) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | insert a S ha ih =>
    obtain ⟨B, hB0, hB⟩ := ih
    by_cases hfa : f a = 0
    · refine ⟨B, hB0, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · rw [hfa, Valuation.map_zero]; exact zero_le
      · exact hB i hiS
    · obtain ⟨ma, hma⟩ := hgen (f a) hfa
      refine ⟨min B ma, (min_le_left _ _).trans hB0, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · rw [hma]; exact zpow_val_le_w9 v ht0 ht1 (min_le_right _ _)
      · exact (hB i hiS).trans (zpow_val_le_w9 v ht0 ht1 (min_le_left _ _))

/-- **$w$-Henselian Surjectivity of Any Mixed-Rank `SeparableAdditiveOp K₀` onto $\mathfrak{m}_w(H^*)$:**
If `(M, w)` is Henselian and `σ : K₀ →+* M` maps `K₀^\times` into `w`-units (`w (σ c) = 1` for
`c ≠ 0`), then for EVERY `L : SeparableAdditiveOp K₀` (arbitrary rank `r ≥ 1`) and EVERY
`δ ∈ 𝔪_w(M)` (`w δ < 1`), there exists `u ∈ 𝔪_w(M)` solving `(L.map σ).eval p u = δ`! -/
theorem coarse_henselian_additive_maxIdeal_surj
    {M : Type*} [Field M] {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation M Γw) [HenselianLocalRing (ValRing w)]
    (p : ℕ) [hp : Fact p.Prime] [CharP M p]
    (σ : K₀ →+* M) (htriv : ∀ c : K₀, c ≠ 0 → w (σ c) = 1)
    (L : SeparableAdditiveOp K₀) {δ : M} (hδ : w δ < 1) :
    ∃ u : M, w u < 1 ∧ (L.map σ).eval p u = δ := by
  have hw_le : ∀ c : K₀, w (σ c) ≤ 1 := fun c => by
    by_cases hc : c = 0
    · subst hc; simp
    · exact (htriv c hc).le
  let cO : Fin L.rank → ValRing w := fun j => ⟨σ (L.coeff j), hw_le (L.coeff j)⟩
  let δO : ValRing w := ⟨δ, hδ.le⟩
  let f : Polynomial (ValRing w) :=
    Polynomial.X ^ (p ^ L.rank) +
      (∑ j : Fin L.rank, Polynomial.C (cO j) * Polynomial.X ^ (p ^ (j : ℕ))) -
      Polynomial.C δO
  have hf_monic : f.Monic := by
    have hdeg_lt :
        ((∑ j : Fin L.rank, Polynomial.C (cO j) * Polynomial.X ^ (p ^ (j : ℕ))) -
          Polynomial.C δO : Polynomial (ValRing w)).degree <
          (Polynomial.X ^ (p ^ L.rank) : Polynomial (ValRing w)).degree := by
      rw [Polynomial.degree_X_pow]
      refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
        intro j _
        have hmul_le : (Polynomial.C (cO j) * Polynomial.X ^ (p ^ (j : ℕ))).degree ≤
            ((p ^ (j : ℕ) : ℕ) : WithBot ℕ) := by
          refine (Polynomial.degree_mul_le _ _).trans ?_
          rw [Polynomial.degree_X_pow]
          exact add_le_of_nonpos_left Polynomial.degree_C_le
        exact hmul_le.trans_lt (by exact_mod_cast Nat.pow_lt_pow_right hp.out.one_lt j.2)
      · refine Polynomial.degree_C_le.trans_lt ?_
        have hpos : 0 < p ^ L.rank := pow_pos hp.out.pos L.rank
        exact_mod_cast hpos
    have hf_eq : f = Polynomial.X ^ (p ^ L.rank) +
        ((∑ j : Fin L.rank, Polynomial.C (cO j) * Polynomial.X ^ (p ^ (j : ℕ))) -
          Polynomial.C δO) := by dsimp only [f]; ring
    rw [hf_eq]
    exact (Polynomial.monic_X_pow _).add_of_left hdeg_lt
  have hcharO : CharP (ValRing w) p := by
    refine ⟨fun n => ?_⟩
    constructor
    · intro h
      have hM : (n : M) = 0 := congrArg Subtype.val h
      exact (CharP.cast_eq_zero_iff M p n).mp hM
    · intro h
      apply Subtype.ext
      exact (CharP.cast_eq_zero_iff M p n).mpr h
  have hderiv_pow_p : ∀ k : ℕ, 1 ≤ k →
      (Polynomial.X ^ (p ^ k) : Polynomial (ValRing w)).derivative = 0 := by
    intro k hk
    rw [Polynomial.derivative_X_pow]
    have hdvd : p ∣ p ^ k := dvd_pow_self p (by omega)
    have hcast : ((p ^ k : ℕ) : ValRing w) = 0 := (CharP.cast_eq_zero_iff (ValRing w) p _).mpr hdvd
    rw [hcast, map_zero, zero_mul]
  have hdf : f.derivative = Polynomial.C (cO ⟨0, L.rank_pos⟩) := by
    dsimp only [f]
    rw [Polynomial.derivative_sub, Polynomial.derivative_add,
      hderiv_pow_p L.rank L.rank_pos, Polynomial.derivative_C, sub_zero, zero_add,
      Polynomial.derivative_sum]
    rw [Finset.sum_eq_single (⟨0, L.rank_pos⟩ : Fin L.rank)]
    · simp
    · intro j _ hj
      have hj_pos : 1 ≤ (j : ℕ) := Nat.pos_of_ne_zero fun h0 => hj (Fin.ext h0)
      rw [Polynomial.derivative_C_mul, hderiv_pow_p j.1 hj_pos, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hf0 : w ((f.eval 0 : ValRing w) : M) < 1 := by
    have hev : ((f.eval 0 : ValRing w) : M) = -δ := by
      have h0p : ∀ k : ℕ, (0 : ValRing w) ^ (p ^ k) = 0 :=
        fun k => zero_pow (pow_ne_zero k hp.out.ne_zero)
      have hsum0 : (∑ j : Fin L.rank, Polynomial.C (cO j) * Polynomial.X ^ (p ^ (j : ℕ))).eval 0 = 0 := by
        change (Polynomial.evalRingHom (0 : ValRing w)) _ = 0
        rw [map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [h0p]
      have hf_ev : f.eval 0 = -δO := by
        dsimp only [f]
        rw [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C, h0p, hsum0, add_zero, zero_sub]
      rw [hf_ev]; rfl
    rw [hev, Valuation.map_neg]
    exact hδ
  have hf'0 : w ((f.derivative.eval 0 : ValRing w) : M) = 1 := by
    rw [hdf, Polynomial.eval_C]
    exact htriv (L.coeff ⟨0, L.rank_pos⟩) L.coeff_zero_ne
  obtain ⟨u, ⟨hu_root, hu_close⟩, _⟩ := hensel_lift_simple_root w f hf_monic 0 hf0 hf'0
  refine ⟨u.1, by simpa using hu_close, ?_⟩
  have hval0 : ((f.eval u : ValRing w) : M) = 0 := congrArg Subtype.val hu_root
  have heval_eq : ((f.eval u : ValRing w) : M) = (L.map σ).eval p u.1 - δ := by
    change (ValRing w).subtype ((Polynomial.evalRingHom u) f) = _
    dsimp only [f]
    rw [map_sub, map_add, map_sum, map_sub, map_add, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C,
      map_pow, map_mul, SeparableAdditiveOp.map, SeparableAdditiveOp.eval, cO, δO]
    rfl
  rw [heval_eq] at hval0
  exact sub_eq_zero.mp hval0

/-- **Explicit $v(t)^M$-Ball Invariance for Arbitrary `SeparableAdditiveOp K₀`:**
Refines `W8Sigma3WildDefect.henselian_additive_ball_invariance` to return an EXPLICIT power
`v t ^ M` as the invariance radius (requiring ZERO Archimedean hypothesis on `Γ₀`). -/
theorem henselian_additive_tpow_ball_invariance
    (v : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, v c = ((Units.mk0 (v t) ht0) ^ m : ValGroup Γ₀))
    (L : SeparableAdditiveOp K₀) :
    ∃ M : ℕ, ∀ y y' : K₀, v (y' - y) < v t ^ M →
      ((∃ x : K₀, L.eval p x = y') ↔ (∃ x : K₀, L.eval p x = y)) := by
  let c₀ : K₀ := L.coeff ⟨0, L.rank_pos⟩
  have hc₀ : c₀ ≠ 0 := L.coeff_zero_ne
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_common_val_bound_w9 v ht0 ht1 hgen Finset.univ
    (fun j : Fin L.rank => L.coeff j * c₀⁻¹)
  obtain ⟨e₀, he₀⟩ := hgen c₀⁻¹ (inv_ne_zero hc₀)
  let B : ℤ := min B₁ e₀
  have hB0 : B ≤ 0 := (min_le_left _ _).trans hB₁0
  let k : ℕ := (-B).toNat + 1
  let s : K₀ := t ^ k
  have hs0 : v s ≠ 0 := by rw [show s = t ^ k from rfl, Valuation.map_pow]; exact pow_ne_zero k ht0
  have hvs_lt : v s < 1 := by
    have h1 := zpow_val_lt_w9 v ht0 ht1 (show (0 : ℤ) < (k : ℤ) by dsimp only [k]; omega)
    simpa [s, zpow_natCast, Units.val_pow_eq_pow_val] using h1
  have hvs_le_invB : (((Units.mk0 (v t) ht0) ^ B : ValGroup Γ₀) : Γ₀) * v s ≤ 1 := by
    have h1 : (((Units.mk0 (v t) ht0) ^ B : ValGroup Γ₀) : Γ₀) * v s =
        (((Units.mk0 (v t) ht0) ^ (B + (k : ℤ)) : ValGroup Γ₀) : Γ₀) := by
      have hpow : ((Units.mk0 (v t) ht0) ^ B : ValGroup Γ₀) * (Units.mk0 (v t) ht0) ^ k =
          (Units.mk0 (v t) ht0) ^ (B + (k : ℤ)) := by rw [← zpow_natCast _ k, ← zpow_add]
      simpa [s, Units.val_pow_eq_pow_val] using congrArg Units.val hpow
    rw [h1]
    simpa using (zpow_val_lt_w9 v ht0 ht1 (show (0 : ℤ) < B + (k : ℤ) by dsimp only [k]; omega)).le
  have hinv_le : v c₀⁻¹ ≤ (((Units.mk0 (v t) ht0) ^ B : ValGroup Γ₀) : Γ₀) := by
    rw [he₀]; exact zpow_val_le_w9 v ht0 ht1 (min_le_right B₁ e₀)
  have hcj_le : ∀ j : Fin L.rank,
      v (L.coeff j * c₀⁻¹) ≤ (((Units.mk0 (v t) ht0) ^ B : ValGroup Γ₀) : Γ₀) := fun j =>
    (hB₁ j (Finset.mem_univ j)).trans (zpow_val_le_w9 v ht0 ht1 (min_le_left B₁ e₀))
  have hlift : ∀ d : K₀, v d < v (c₀ * s) → ∃ x : K₀, L.eval p x = d := by
    intro d hd
    have ha_top : c₀⁻¹ * s ^ (p ^ L.rank - 1) ∈ ValRing v := by
      rw [mem_valRing_iff, Valuation.map_mul, Valuation.map_pow]
      have hge1 : 1 ≤ p ^ L.rank - 1 := by
        have hp2 : 2 ≤ p := hp.out.two_le
        have hpr : p ≤ p ^ L.rank := Nat.le_self_pow L.rank_pos.ne' p
        omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hge1
      rw [hm, pow_add, pow_one]
      calc v c₀⁻¹ * (v s * v s ^ m)
          ≤ (((Units.mk0 (v t) ht0) ^ B : ValGroup Γ₀) : Γ₀) * (v s * 1) :=
            mul_le_mul hinv_le (mul_le_mul_of_nonneg_left (pow_le_one' hvs_lt.le m) zero_le) zero_le zero_le
        _ = (((Units.mk0 (v t) ht0) ^ B : ValGroup Γ₀) : Γ₀) * v s := by rw [mul_one]
        _ ≤ 1 := hvs_le_invB
    have ha_j : ∀ j : Fin L.rank, j.1 ≠ 0 → L.coeff j * c₀⁻¹ * s ^ (p ^ j.1 - 1) ∈ ValRing v := by
      intro j hj0
      rw [mem_valRing_iff, Valuation.map_mul, Valuation.map_pow]
      have hge1 : 1 ≤ p ^ j.1 - 1 := by
        have hp2 : 2 ≤ p := hp.out.two_le
        have hpj : p ≤ p ^ j.1 := Nat.le_self_pow hj0 p
        omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hge1
      rw [hm, pow_add, pow_one]
      calc v (L.coeff j * c₀⁻¹) * (v s * v s ^ m)
          ≤ (((Units.mk0 (v t) ht0) ^ B : ValGroup Γ₀) : Γ₀) * (v s * 1) :=
            mul_le_mul (hcj_le j) (mul_le_mul_of_nonneg_left (pow_le_one' hvs_lt.le m) zero_le) zero_le zero_le
        _ = (((Units.mk0 (v t) ht0) ^ B : ValGroup Γ₀) : Γ₀) * v s := by rw [mul_one]
        _ ≤ 1 := hvs_le_invB
    have hd_lt1 : v ((c₀ * s)⁻¹ * d) < 1 := by
      rw [Valuation.map_mul, map_inv₀]
      have hcs0 : v (c₀ * s) ≠ 0 := by rw [Valuation.map_mul]; exact mul_ne_zero ((Valuation.ne_zero_iff v).mpr hc₀) hs0
      have hpos : 0 < (v (c₀ * s))⁻¹ := inv_pos.mpr (zero_lt_iff.mpr hcs0)
      calc (v (c₀ * s))⁻¹ * v d < (v (c₀ * s))⁻¹ * v (c₀ * s) := mul_lt_mul_of_pos_left hd hpos
        _ = 1 := inv_mul_cancel₀ hcs0
    let aTopO : ValRing v := ⟨c₀⁻¹ * s ^ (p ^ L.rank - 1), ha_top⟩
    let aJO : Fin L.rank → ValRing v := fun j =>
      if hj : j.1 = 0 then 1 else ⟨L.coeff j * c₀⁻¹ * s ^ (p ^ j.1 - 1), ha_j j hj⟩
    let dO : ValRing v := ⟨(c₀ * s)⁻¹ * d, hd_lt1.le⟩
    let h : Polynomial (ValRing v) :=
      Polynomial.C aTopO * Polynomial.X ^ (p ^ L.rank) +
        (∑ j : Fin L.rank, Polynomial.C (aJO j) * Polynomial.X ^ (p ^ j.1)) -
        Polynomial.C dO
    have hcharO : CharP (ValRing v) p := ⟨fun n => by
      constructor
      · intro h0; exact (CharP.cast_eq_zero_iff K₀ p n).mp (congrArg Subtype.val h0)
      · intro h0; exact Subtype.ext ((CharP.cast_eq_zero_iff K₀ p n).mpr h0)⟩
    have hderiv_pow_p : ∀ r : ℕ, 1 ≤ r →
        (Polynomial.X ^ (p ^ r) : Polynomial (ValRing v)).derivative = 0 := by
      intro r hr
      rw [Polynomial.derivative_X_pow]
      have hcast : ((p ^ r : ℕ) : ValRing v) = 0 :=
        (CharP.cast_eq_zero_iff (ValRing v) p _).mpr (dvd_pow_self p (by omega))
      rw [hcast, map_zero, zero_mul]
    have hdh : h.derivative = 1 := by
      dsimp only [h]
      rw [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_C_mul,
        hderiv_pow_p L.rank L.rank_pos, mul_zero, zero_add, Polynomial.derivative_C, sub_zero,
        Polynomial.derivative_sum]
      rw [Finset.sum_eq_single (⟨0, L.rank_pos⟩ : Fin L.rank)]
      · simp [aJO]
      · intro j _ hj
        have hj_pos : 1 ≤ j.1 := Nat.pos_of_ne_zero fun h0 => hj (Fin.ext h0)
        rw [Polynomial.derivative_C_mul, hderiv_pow_p j.1 hj_pos, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hh0_lt : v ((h.eval 0 : ValRing v) : K₀) < v ((h.derivative.eval 0 : ValRing v) : K₀) ^ 2 := by
      have hev0 : ((h.eval 0 : ValRing v) : K₀) = -((c₀ * s)⁻¹ * d) := by
        have h0p : ∀ r : ℕ, (0 : ValRing v) ^ (p ^ r) = 0 :=
          fun r => zero_pow (pow_ne_zero r hp.out.ne_zero)
        have hsum0 : (∑ j : Fin L.rank, Polynomial.C (aJO j) * Polynomial.X ^ (p ^ j.1)).eval 0 = 0 := by
          change (Polynomial.evalRingHom (0 : ValRing v)) _ = 0
          rw [map_sum]
          refine Finset.sum_eq_zero fun j _ => ?_
          simp [h0p]
        have hh_ev : h.eval 0 = -dO := by
          dsimp only [h]
          rw [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C, h0p, mul_zero, hsum0, add_zero, zero_sub]
        rw [hh_ev]; rfl
      rw [hdh, Polynomial.eval_one, hev0, Valuation.map_neg]
      simpa using hd_lt1
    have hh'0_ne : h.derivative.eval 0 ≠ 0 := by rw [hdh, Polynomial.eval_one]; exact one_ne_zero
    obtain ⟨u, hu_root, _, _, _⟩ := newton_hensel_lift_with_val v h 0 hh'0_ne hh0_lt
    refine ⟨s * u.1, ?_⟩
    have hval0 : ((h.eval u : ValRing v) : K₀) = 0 := congrArg Subtype.val hu_root
    have hcs_ne : c₀ * s ≠ 0 := mul_ne_zero hc₀ ((Valuation.ne_zero_iff v).mp hs0)
    have hmul0 : (c₀ * s) * ((h.eval u : ValRing v) : K₀) = 0 := by rw [hval0, mul_zero]
    have hcalc : (c₀ * s) * ((h.eval u : ValRing v) : K₀) = L.eval p (s * u.1) - d := by
      have hterm_top : (c₀ * s) * (aTopO.1 * u.1 ^ (p ^ L.rank)) = (s * u.1) ^ (p ^ L.rank) := by
        dsimp only [aTopO]
        rw [mul_pow]
        have hsp : s * s ^ (p ^ L.rank - 1) = s ^ (p ^ L.rank) := by
          rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.out.pos)]
        calc (c₀ * s) * (c₀⁻¹ * s ^ (p ^ L.rank - 1) * u.1 ^ (p ^ L.rank))
            = (c₀ * c₀⁻¹) * (s * s ^ (p ^ L.rank - 1)) * u.1 ^ (p ^ L.rank) := by ring
          _ = 1 * s ^ (p ^ L.rank) * u.1 ^ (p ^ L.rank) := by rw [mul_inv_cancel₀ hc₀, hsp]
          _ = s ^ (p ^ L.rank) * u.1 ^ (p ^ L.rank) := by ring
      have hterm_j : ∀ j : Fin L.rank,
          (c₀ * s) * ((aJO j).1 * u.1 ^ (p ^ j.1)) = L.coeff j * (s * u.1) ^ (p ^ j.1) := by
        intro j
        by_cases hj : j.1 = 0
        · have hj_eq : j = ⟨0, L.rank_pos⟩ := Fin.ext hj
          subst hj_eq
          simp only [aJO, ↓reduceDIte, OneMemClass.coe_one, one_mul, pow_zero, pow_one, c₀]
          ring
        · simp only [aJO, hj, ↓reduceDIte]
          rw [mul_pow]
          have hsp : s * s ^ (p ^ j.1 - 1) = s ^ (p ^ j.1) := by
            rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.out.pos)]
          calc (c₀ * s) * (L.coeff j * c₀⁻¹ * s ^ (p ^ j.1 - 1) * u.1 ^ (p ^ j.1))
              = (c₀ * c₀⁻¹) * L.coeff j * (s * s ^ (p ^ j.1 - 1)) * u.1 ^ (p ^ j.1) := by ring
            _ = 1 * L.coeff j * s ^ (p ^ j.1) * u.1 ^ (p ^ j.1) := by rw [mul_inv_cancel₀ hc₀, hsp]
            _ = L.coeff j * (s ^ (p ^ j.1) * u.1 ^ (p ^ j.1)) := by ring
      have heval_h : ((h.eval u : ValRing v) : K₀) =
          aTopO.1 * u.1 ^ (p ^ L.rank) +
            (∑ j : Fin L.rank, (aJO j).1 * u.1 ^ (p ^ j.1)) - (c₀ * s)⁻¹ * d := by
        change (ValRing v).subtype ((Polynomial.evalRingHom u) h) = _
        dsimp only [h]
        rw [map_sub, map_add, map_sum, map_sub, map_add, map_sum]
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C,
          map_pow, map_mul, dO]
        rfl
      rw [heval_h, mul_sub, mul_add, Finset.mul_sum, hterm_top]
      have hsum_eq : ∑ j : Fin L.rank, c₀ * s * ((aJO j).1 * u.1 ^ (p ^ j.1)) =
          ∑ j : Fin L.rank, L.coeff j * (s * u.1) ^ (p ^ j.1) :=
        Finset.sum_congr rfl fun j _ => hterm_j j
      rw [hsum_eq, ← mul_assoc, mul_inv_cancel₀ hcs_ne, one_mul]
      rfl
    rw [hcalc] at hmul0
    exact sub_eq_zero.mp hmul0
  have hcs_ne : c₀ * s ≠ 0 := mul_ne_zero hc₀ ((Valuation.ne_zero_iff v).mp hs0)
  obtain ⟨mcs, hmcs⟩ := hgen (c₀ * s) hcs_ne
  refine ⟨mcs.toNat, fun y y' hlt => ?_⟩
  have hlt_cs : v (y' - y) < v (c₀ * s) := by
    refine hlt.trans_le ?_
    rw [hmcs, ← Valuation.map_pow, val_pow_t_eq_zpow v ht0]
    exact zpow_val_le_w9 v ht0 ht1 (Int.self_le_toNat mcs)
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨u, hu⟩ := hlift (y' - y) hlt_cs
    refine ⟨x - u, ?_⟩
    rw [L.eval_sub p, hx, hu]; ring
  · rintro ⟨x, hx⟩
    obtain ⟨u, hu⟩ := hlift (y' - y) hlt_cs
    refine ⟨x + u, ?_⟩
    rw [L.eval_add p, hx, hu]; ring

/-- **Universal Valuation Barrier for Ferocious Defect Hypersurface $Z^p + a_1 Z = d$:**
Over ANY valued field `(K₀, v)` (arbitrary rank, no Henselianity, no characteristic assumption!)
and ANY `p ≥ 2`: if `v d ∉ Γ^p` (`∀ u, v u ^ p ≠ v d`) and `v a₁ ^ p ≤ v d ^ (p - 1)`,
then `Z^p + a₁ * Z = d` has **ZERO** solutions in `K₀`! -/
theorem ferocious_ci_no_sol_of_val_not_pth_pow
    (v : Valuation K₀ Γ₀) (p : ℕ) (hp2 : 2 ≤ p)
    {a₁ d : K₀} (hd_not_pow : ∀ u : K₀, v u ^ p ≠ v d)
    (ha₁_small : v a₁ ^ p ≤ v d ^ (p - 1)) :
    ∀ z : K₀, z ^ p + a₁ * z ≠ d := by
  intro z hz
  have hp0 : p ≠ 0 := by omega
  have hp1_pos : 0 < p - 1 := by omega
  have hvd_ne : v d ≠ 0 := fun h0 => hd_not_pow 0 (by rw [Valuation.map_zero, zero_pow hp0, h0])
  have hzp_ne : v (z ^ p) ≠ v d := by rw [Valuation.map_pow]; exact hd_not_pow z
  have ha₁_ne : v a₁ ≠ 0 := by
    intro h0
    have ha0 : a₁ = 0 := (Valuation.zero_iff v).mp h0
    rw [ha0, zero_mul, add_zero] at hz
    exact hzp_ne (congrArg v hz)
  have ha₁_pos : 0 < v a₁ := zero_lt_iff.mpr ha₁_ne
  rcases lt_or_gt_of_ne hzp_ne with hlt | hgt
  · have hvaz : v (a₁ * z) = v d := by
      have heq : a₁ * z = d + -(z ^ p) := by rw [← hz]; ring
      have hneg : v (-(z ^ p)) < v d := by rwa [Valuation.map_neg]
      rw [heq, v.map_add_of_distinct_val hneg.ne', max_eq_left hneg.le]
    have hmul_p : v a₁ ^ p * v z ^ p = v d ^ p := by
      rw [← mul_pow, ← Valuation.map_mul, hvaz]
    have hlt_p : v a₁ ^ p * v z ^ p < v a₁ ^ p * v d := by
      rw [Valuation.map_pow] at hlt
      exact mul_lt_mul_of_pos_left hlt (pow_pos ha₁_pos p)
    rw [hmul_p] at hlt_p
    have hpow_split : v d ^ p = v d ^ (p - 1) * v d := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hpow_split] at hlt_p
    have hlt_fin : v d ^ (p - 1) < v a₁ ^ p := lt_of_mul_lt_mul_right hlt_p (zero_le : (0 : Γ₀) ≤ v d)
    exact not_lt_of_ge ha₁_small hlt_fin
  · have hvaz : v (a₁ * z) = v (z ^ p) := by
      have heq : a₁ * z = -(z ^ p) + d := by rw [← hz]; ring
      have hneg : v d < v (-(z ^ p)) := by rwa [Valuation.map_neg]
      rw [heq, v.map_add_of_distinct_val hneg.ne', max_eq_left hneg.le, Valuation.map_neg]
    have hvz_ne : v z ≠ 0 := by
      intro h0
      rw [Valuation.map_pow, h0, zero_pow hp0] at hgt
      exact not_lt_of_ge (zero_le : (0 : Γ₀) ≤ v d) hgt
    have hzp_split : v (z ^ p) = v z ^ (p - 1) * v z := by
      rw [Valuation.map_pow, ← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [Valuation.map_mul, hzp_split] at hvaz
    have hva1_eq : v a₁ = v z ^ (p - 1) := mul_right_cancel₀ hvz_ne hvaz
    have hpow_lt : v d ^ (p - 1) < (v (z ^ p)) ^ (p - 1) :=
      pow_lt_pow_left₀ hgt (zero_le : (0 : Γ₀) ≤ v d) hp1_pos.ne'
    have hrhs_eq : (v (z ^ p)) ^ (p - 1) = v a₁ ^ p := by
      rw [Valuation.map_pow, hva1_eq, ← pow_mul, ← pow_mul, mul_comm]
    rw [hrhs_eq] at hpow_lt
    exact not_lt_of_ge ha₁_small hpow_lt

/-- **Strict Non-Krasner-Openness of the Purely Inseparable Singular CI $X^p - a Y^p = 0$:**
Over ANY char-`p` rank-1 valued field `(K₀, v, t)` with `0 < v t < 1` and `v(t)`-generated value group:
1. `(a, y) = (1, 1)` IS in the existential locus (`∃ x, x^p - a * y^p = 0`), YET
2. Arbitrarily close to `(1, 1)` (for every `N : ℕ`, taking `a' = 1 + t^(p * N + 1)` with
   `v (a' - 1) ≤ v t ^ N`), `(a', 1)` has **NO** solution `x ∈ K₀`!
Hence `{(a, y) | ∃ x, x^p - a * y^p = 0}` strictly fails `hOpen` in
`PosLUBarrier.compact_krasner_exists_forall_exists_transfer`. -/
theorem singular_ci_non_krasner_open
    (v : Valuation K₀ Γ₀) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ k : ℤ, v c = ((Units.mk0 (v t) ht0) ^ k : ValGroup Γ₀)) :
    (∃ x : K₀, x ^ p - (1 : K₀) * (1 : K₀) ^ p = 0) ∧
    ∀ N : ℕ, ∃ a' : K₀, v (a' - 1) ≤ v t ^ N ∧ ∀ x : K₀, x ^ p - a' * (1 : K₀) ^ p ≠ 0 := by
  refine ⟨⟨1, by simp⟩, fun N => ?_⟩
  refine ⟨1 + t ^ (p * N + 1), ?_, fun x hx => ?_⟩
  · have hsub : (1 + t ^ (p * N + 1) : K₀) - 1 = t ^ (p * N + 1) := by ring
    rw [hsub, Valuation.map_pow]
    have hle : N ≤ p * N + 1 := by nlinarith [hp.out.two_le]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd, pow_add]
    simpa using mul_le_mul_of_nonneg_left (pow_le_one' ht1.le d) (zero_le : (0 : Γ₀) ≤ v t ^ N)
  · have hxp : (x - 1) ^ p = t ^ (p * N + 1) := by
      rw [sub_pow_char, one_pow]
      have h1 : x ^ p = 1 + t ^ (p * N + 1) := by
        have := sub_eq_zero.mp hx; simpa using this
      rw [h1]; ring
    have hveq : v (x - 1) ^ p =
        (((Units.mk0 (v t) ht0) ^ ((p * N + 1 : ℕ) : ℤ) : ValGroup Γ₀) : Γ₀) := by
      rw [← Valuation.map_pow, hxp, val_pow_t_eq_zpow v ht0]
    have hdvd : (p : ℤ) ∣ ((p * N + 1 : ℕ) : ℤ) :=
      prime_dvd_of_zpow_eq_pow_prime v p ht0 ht1 hgen hveq
    have hdvdN : p ∣ (p * N + 1) := by exact_mod_cast hdvd
    obtain ⟨q, hq⟩ := hdvdN
    have h1 : p ∣ 1 := ⟨q - N, by rw [Nat.mul_sub_left_distrib]; omega⟩
    exact hp.out.not_dvd_one h1

/-- **Strict Non-Krasner-Openness of the Ferocious Defect Hypersurface $Z^p + a_1 Z = c$:**
Over ANY char-`p` rank-1 valued field `(K₀, v, t)` with `0 < v t < 1` and `v(t)`-generated value group:
1. `(a₁, c) = (0, 0)` IS in the existential locus (`z = 0`), YET
2. For EVERY `N : ℕ`, `a₁' = t^(p * N + 2)` and `c' = t^(p * N + 1)` satisfy
   `v a₁' ≤ v t ^ N`, `v c' ≤ v t ^ N`, AND `∀ z : K₀, z^p + a₁' * z ≠ c'`!
Hence the ferocious defect CI locus strictly fails `hOpen` in
`PosLUBarrier.compact_krasner_exists_forall_exists_transfer`. -/
theorem ferocious_ci_non_krasner_open
    (v : Valuation K₀ Γ₀) (p : ℕ) [hp : Fact p.Prime]
    {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ k : ℤ, v c = ((Units.mk0 (v t) ht0) ^ k : ValGroup Γ₀)) :
    (∃ z : K₀, z ^ p + (0 : K₀) * z = 0) ∧
    ∀ N : ℕ, ∃ a₁' c' : K₀,
      v a₁' ≤ v t ^ N ∧ v c' ≤ v t ^ N ∧ ∀ z : K₀, z ^ p + a₁' * z ≠ c' := by
  refine ⟨⟨0, by simp [zero_pow hp.out.ne_zero]⟩, fun N => ?_⟩
  refine ⟨t ^ (p * N + 2), t ^ (p * N + 1), ?_, ?_, ?_⟩
  · rw [Valuation.map_pow]
    have hle : N ≤ p * N + 2 := by nlinarith [hp.out.two_le]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd, pow_add]
    simpa using mul_le_mul_of_nonneg_left (pow_le_one' ht1.le d) (zero_le : (0 : Γ₀) ≤ v t ^ N)
  · rw [Valuation.map_pow]
    have hle : N ≤ p * N + 1 := by nlinarith [hp.out.two_le]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd, pow_add]
    simpa using mul_le_mul_of_nonneg_left (pow_le_one' ht1.le d) (zero_le : (0 : Γ₀) ≤ v t ^ N)
  · refine ferocious_ci_no_sol_of_val_not_pth_pow v p hp.out.two_le ?_ ?_
    · intro u hu
      rw [val_pow_t_eq_zpow v ht0] at hu
      have hdvd : (p : ℤ) ∣ ((p * N + 1 : ℕ) : ℤ) :=
        prime_dvd_of_zpow_eq_pow_prime v p ht0 ht1 hgen hu
      have hdvdN : p ∣ (p * N + 1) := by exact_mod_cast hdvd
      obtain ⟨q, hq⟩ := hdvdN
      exact hp.out.not_dvd_one ⟨q - N, by rw [Nat.mul_sub_left_distrib]; omega⟩
    · rw [Valuation.map_pow, Valuation.map_pow, ← pow_mul, ← pow_mul]
      have hle : (p * N + 1) * (p - 1) ≤ (p * N + 2) * p :=
        Nat.mul_le_mul (by omega) (Nat.sub_le p 1)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      rw [hd, pow_add]
      simpa using mul_le_mul_of_nonneg_left (pow_le_one' ht1.le d) (zero_le : (0 : Γ₀) ≤ v t ^ ((p * N + 1) * (p - 1)))

/-- **Open Failure-Ball Barrier Around $a_1 = 0$ for Ferocious Defect CI ($c \notin K_0^p$):**
Despite failing Krasner-openness of the *existential locus* at `a₁ = 0`, for EVERY `c ∉ K₀^p`
there is an EXPLICIT open ball `{a₁ | v a₁ < γ}` around `a₁ = 0` on which `Z^p + a₁ * Z = c`
has **ZERO** solutions in `K₀`! Thus no dense-subfield `∀ a₁ ∃ Z` separator can hide at `a₁ = 0`. -/
theorem ferocious_ci_open_failure_ball_of_not_pth_power
    (v : Valuation K₀ Γ₀) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {t : K₀} (hcoset : ∀ (i j : Fin p) (a b : K₀), a ≠ 0 → b ≠ 0 →
      v a ^ p * v t ^ (i : ℕ) = v b ^ p * v t ^ (j : ℕ) → i = j)
    (hcartier : ∀ a : K₀, ∃ c : Fin p → K₀, a = ∑ i : Fin p, c i ^ p * t ^ (i : ℕ))
    {c : K₀} (hc_not_pow : ∀ x : K₀, x ^ p ≠ c) :
    ∃ γ : Γ₀, 0 < γ ∧ ∀ a₁ : K₀, v a₁ < γ → ∀ z : K₀, z ^ p + a₁ * z ≠ c := by
  obtain ⟨cc, hcc⟩ := hcartier c
  let c₀ : K₀ := cc ⟨0, hp.out.pos⟩
  let d : K₀ := c - c₀ ^ p
  let cc' : Fin p → K₀ := fun i => if i.1 = 0 then 0 else cc i
  have hd_eq : d = ∑ i : Fin p, cc' i ^ p * t ^ (i : ℕ) := by
    have hsplit : ∑ i : Fin p, cc i ^ p * t ^ (i : ℕ) =
        c₀ ^ p + ∑ i : Fin p, cc' i ^ p * t ^ (i : ℕ) := by
      have h0 : (⟨0, hp.out.pos⟩ : Fin p) ∈ (Finset.univ : Finset (Fin p)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ h0]
      have h0' : (∑ i : Fin p, cc' i ^ p * t ^ (i : ℕ)) =
          ∑ i ∈ Finset.univ.erase ⟨0, hp.out.pos⟩, cc i ^ p * t ^ (i : ℕ) := by
        rw [← Finset.add_sum_erase _ _ h0]
        have hzero : cc' ⟨0, hp.out.pos⟩ ^ p * t ^ (0 : ℕ) = 0 := by
          simp [cc', zero_pow hp.out.ne_zero]
        rw [hzero, zero_add]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        dsimp only [cc']; simp [hi0]
      rw [h0']; simp [c₀]
    dsimp only [d]; rw [hcc, hsplit]; ring
  have hd_ne : d ≠ 0 := fun h0 => hc_not_pow c₀ (sub_eq_zero.mp h0).symm
  obtain ⟨jmax, hjmax⟩ := val_cartier_eq_exists_max v p hcoset cc'
  rw [← hd_eq] at hjmax
  have hcc'_ne : cc' jmax ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero, zero_pow hp.out.ne_zero, zero_mul] at hjmax
    exact (Valuation.ne_zero_iff v).mpr hd_ne hjmax
  have hjmax_ne0 : jmax ≠ ⟨0, hp.out.pos⟩ := by
    intro h0; subst h0; exact hcc'_ne (by simp [cc'])
  have hvd_not_pow : ∀ u : K₀, v u ^ p ≠ v d := by
    intro u hu
    have hu_ne : u ≠ 0 := fun h0 => by
      rw [h0, Valuation.map_zero, zero_pow hp.out.ne_zero] at hu
      exact (Valuation.ne_zero_iff v).mpr hd_ne hu.symm
    have hmul : v u ^ p * v t ^ ((⟨0, hp.out.pos⟩ : Fin p) : ℕ) =
        v (cc' jmax) ^ p * v t ^ (jmax : ℕ) := by simpa [hjmax] using hu
    exact hjmax_ne0 (hcoset ⟨0, hp.out.pos⟩ jmax u (cc' jmax) hu_ne hcc'_ne hmul).symm
  have hvd_pos : 0 < v d := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hd_ne)
  by_cases hc0 : c₀ = 0
  · refine ⟨min (v d) 1, lt_min hvd_pos zero_lt_one, fun a₁ ha₁ z hz => ?_⟩
    have ha₁_lt_vd : v a₁ < v d := ha₁.trans_le (min_le_left _ _)
    have ha₁_lt_1 : v a₁ < 1 := ha₁.trans_le (min_le_right _ _)
    have hd_c : d = c := by dsimp only [d]; rw [hc0, zero_pow hp.out.ne_zero, sub_zero]
    rw [← hd_c] at hz
    have hle_p : v a₁ ^ p ≤ v d ^ (p - 1) := by
      have h1 : v a₁ ^ p = v a₁ ^ (p - 1) * v a₁ := by
        rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
      rw [h1]
      calc v a₁ ^ (p - 1) * v a₁
          ≤ v d ^ (p - 1) * v a₁ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left' ha₁_lt_vd.le _) zero_le
        _ ≤ v d ^ (p - 1) * 1 := mul_le_mul_of_nonneg_left ha₁_lt_1.le zero_le
        _ = v d ^ (p - 1) := mul_one _
    exact ferocious_ci_no_sol_of_val_not_pth_pow v p hp.out.two_le hvd_not_pow hle_p z hz
  · have hvc0_ne : v c₀ ≠ 0 := (Valuation.ne_zero_iff v).mpr hc0
    have hvc0_pos : 0 < v c₀ := zero_lt_iff.mpr hvc0_ne
    let γ1 : Γ₀ := min (v d) (min 1 (v d * (v c₀)⁻¹))
    have hγ1_pos : 0 < γ1 :=
      lt_min hvd_pos (lt_min zero_lt_one (mul_pos hvd_pos (inv_pos.mpr hvc0_pos)))
    refine ⟨γ1, hγ1_pos, fun a₁ ha₁ z hz => ?_⟩
    have ha₁_lt_vd : v a₁ < v d := ha₁.trans_le (min_le_left _ _)
    have ha₁_lt_1 : v a₁ < 1 := ha₁.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have ha₁_c0 : v (a₁ * c₀) < v d := by
      have ha₁_inv : v a₁ < v d * (v c₀)⁻¹ :=
        ha₁.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      rw [Valuation.map_mul]
      calc v a₁ * v c₀ < (v d * (v c₀)⁻¹) * v c₀ := mul_lt_mul_of_pos_right ha₁_inv hvc0_pos
        _ = v d := by rw [mul_assoc, inv_mul_cancel₀ hvc0_ne, mul_one]
    let d' : K₀ := d - a₁ * c₀
    have hvd' : v d' = v d := by
      have hneg : v (-(a₁ * c₀)) < v d := by rwa [Valuation.map_neg]
      rw [show d' = d + -(a₁ * c₀) from sub_eq_add_neg _ _,
        v.map_add_of_distinct_val hneg.ne', max_eq_left hneg.le]
    have hw_eq : (z - c₀) ^ p + a₁ * (z - c₀) = d' := by
      rw [sub_pow_char]; dsimp only [d', d]; rw [← hz]; ring
    have hle_p : v a₁ ^ p ≤ v d' ^ (p - 1) := by
      rw [hvd']
      have h1 : v a₁ ^ p = v a₁ ^ (p - 1) * v a₁ := by
        rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
      rw [h1]
      calc v a₁ ^ (p - 1) * v a₁
          ≤ v d ^ (p - 1) * v a₁ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left' ha₁_lt_vd.le _) zero_le
        _ ≤ v d ^ (p - 1) * 1 := mul_le_mul_of_nonneg_left ha₁_lt_1.le zero_le
        _ = v d ^ (p - 1) := mul_one _
    exact ferocious_ci_no_sol_of_val_not_pth_pow v p hp.out.two_le
      (fun u => by rw [hvd']; exact hvd_not_pow u) hle_p (z - c₀) hw_eq

/-- **Sharpness of the Open Failure-Ball Threshold:**
For `c = 1 + t^(p + 1) ∉ K₀^p`, at the exact boundary `a₁ = t^(p + 1)` (where `v (a₁ * 1) = v d`),
`Z^p + a₁ * Z = c` IS solved by `Z = 1`! -/
theorem ferocious_ci_edge_solvable_sharp
    (v : Valuation K₀ Γ₀) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ k : ℤ, v c = ((Units.mk0 (v t) ht0) ^ k : ValGroup Γ₀)) :
    (∀ x : K₀, x ^ p ≠ 1 + t ^ (p + 1)) ∧
    (∃ z : K₀, z ^ p + t ^ (p + 1) * z = 1 + t ^ (p + 1)) := by
  refine ⟨fun x hx => ?_, ⟨1, by simp⟩⟩
  have hxp : (x - 1) ^ p = t ^ (p + 1) := by rw [sub_pow_char, one_pow, hx]; ring
  have hveq : v (x - 1) ^ p = (((Units.mk0 (v t) ht0) ^ ((p + 1 : ℕ) : ℤ) : ValGroup Γ₀) : Γ₀) := by
    rw [← Valuation.map_pow, hxp, val_pow_t_eq_zpow v ht0]
  have hdvd : (p : ℤ) ∣ ((p + 1 : ℕ) : ℤ) := prime_dvd_of_zpow_eq_pow_prime v p ht0 ht1 hgen hveq
  have hdvdN : p ∣ (p + 1) := by exact_mod_cast hdvd
  obtain ⟨q, hq⟩ := hdvdN
  exact hp.out.not_dvd_one ⟨q - 1, by rw [Nat.mul_sub_left_distrib]; omega⟩

/-- A fixed-`a₁ ≠ 0` ferocious operator `Z^p + a₁ Z` is a rank-1 `SeparableAdditiveOp K₀`. -/
def ferociousOp {a₁ : K₀} (ha₁ : a₁ ≠ 0) : SeparableAdditiveOp K₀ where
  rank := 1
  rank_pos := Nat.one_pos
  coeff := fun _ => a₁
  coeff_zero_ne := ha₁

theorem ferociousOp_eval {a₁ : K₀} (ha₁ : a₁ ≠ 0) (p : ℕ) (x : K₀) :
    (ferociousOp ha₁).eval p x = x ^ p + a₁ * x := by
  unfold ferociousOp SeparableAdditiveOp.eval
  rw [Fin.sum_univ_one]
  simp

/-- **Fixed-$a_1$ Ferocious Multi-Branch Disjunction Collapse & Universal Transfer (All Primes $p \ge 2$):**
Every finite disjunction of fixed-$a_{1,i} \neq 0$ ferocious defect equations
`∀ y : K₀, ∃ i, ∃ z, z^p + a₁ i * z = (P i).eval y` collapses rigidly to a single branch polynomial
section `P i = Q^p + a₁ i * Q` and transfers unconditionally to EVERY field extension `M / K₀`! -/
theorem ferocious_fixed_a1_disj_transfer
    (v : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, v c = ((Units.mk0 (v t) ht0) ^ m : ValGroup Γ₀))
    (hcartier : ∀ a : K₀, ∃ c : Fin p → K₀, a = ∑ i : Fin p, c i ^ p * t ^ (i : ℕ))
    {k : ℕ} (a₁ : Fin k → K₀) (ha₁ : ∀ i, a₁ i ≠ 0) (P : Fin k → Polynomial K₀)
    (hdisj : ∀ y : K₀, ∃ i : Fin k, ∃ z : K₀, z ^ p + a₁ i * z = (P i).eval y) :
    (∃ i : Fin k, ∃ Q : Polynomial K₀, P i = Q ^ p + Polynomial.C (a₁ i) * Q) ∧
    ∀ {M : Type*} [Field M] (σ : K₀ →+* M) (y : M),
      ∃ i : Fin k, ∃ z : M, z ^ p + σ (a₁ i) * z = ((P i).map σ).eval y := by
  let L : Fin k → SeparableAdditiveOp K₀ := fun i => ferociousOp (ha₁ i)
  have h1 := additive_disj_poly_noncompact_transfer v p ht0 ht1 hgen hcartier L P
    (fun y => by obtain ⟨i, z, hz⟩ := hdisj y; exact ⟨i, z, by rw [ferociousOp_eval]; exact hz⟩)
  refine ⟨?_, ?_⟩
  · obtain ⟨i, Q, hPQ⟩ := h1.1
    refine ⟨i, Q, ?_⟩
    rw [hPQ]
    unfold L ferociousOp SeparableAdditiveOp.evalPoly
    rw [Fin.sum_univ_one]
    simp
  · intro M _ σ y
    obtain ⟨i, z, hz⟩ := h1.2 σ y
    refine ⟨i, z, ?_⟩
    have hmap : ((L i).map σ).eval p z = z ^ p + σ (a₁ i) * z := by
      unfold L ferociousOp SeparableAdditiveOp.map SeparableAdditiveOp.eval
      rw [Fin.sum_univ_one]
      simp
    rwa [hmap] at hz

/-- Helper: polynomial Laurent split of `P(X) / X^D` into `A(X⁻¹) + b + X * R(X)`. -/
private lemma poly_div_X_pow_split {K : Type*} [Field K] (P : Polynomial K) (D : ℕ) :
    ∃ (A : Polynomial K) (b : K) (R : Polynomial K),
      A.coeff 0 = 0 ∧
      ∀ {M : Type*} [Field M] (σ : K →+* M) (u : M), u ≠ 0 →
        (P.map σ).eval u / u ^ D = (A.map σ).eval u⁻¹ + σ b + u * (R.map σ).eval u := by
  let A : Polynomial K := ∑ j ∈ Finset.range D, Polynomial.monomial (D - j) (P.coeff j)
  let b : K := P.coeff D
  let R : Polynomial K :=
    ∑ j ∈ Finset.range (P.natDegree + 1), Polynomial.monomial j (P.coeff (D + 1 + j))
  refine ⟨A, b, R, ?_, fun {M} _ σ u hu => ?_⟩
  · dsimp only [A]
    change (Polynomial.lcoeff K 0) _ = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjD : j < D := Finset.mem_range.mp hj
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    exact Finsupp.single_eq_of_ne (by omega)
  · have hA : u ^ D * (A.map σ).eval u⁻¹ = ∑ j ∈ Finset.range D, σ (P.coeff j) * u ^ j := by
      dsimp only [A]
      rw [Polynomial.map_sum]
      change u ^ D * (Polynomial.evalRingHom u⁻¹) _ = _
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjD : j < D := Finset.mem_range.mp hj
      rw [Polynomial.map_monomial, Polynomial.coe_evalRingHom, Polynomial.eval_monomial, inv_pow]
      have hsplit : u ^ D = u ^ j * u ^ (D - j) := by rw [← pow_add, Nat.add_sub_of_le hjD.le]
      rw [hsplit]
      field_simp [pow_ne_zero (D - j) hu]
    have hR : u ^ D * (u * (R.map σ).eval u) =
        ∑ j ∈ Finset.range (P.natDegree + 1), σ (P.coeff (D + 1 + j)) * u ^ (D + 1 + j) := by
      dsimp only [R]
      rw [Polynomial.map_sum]
      change u ^ D * (u * (Polynomial.evalRingHom u) _) = _
      rw [map_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.map_monomial, Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
      have hexp : u ^ (D + 1 + j) = u ^ D * u * u ^ j := by rw [pow_add, pow_add, pow_one]
      rw [hexp]; ring
    have hP : (P.map σ).eval u =
        (∑ j ∈ Finset.range D, σ (P.coeff j) * u ^ j) + σ (P.coeff D) * u ^ D +
          ∑ j ∈ Finset.range (P.natDegree + 1), σ (P.coeff (D + 1 + j)) * u ^ (D + 1 + j) := by
      have hdeg : (P.map σ).natDegree < D + 1 + (P.natDegree + 1) :=
        Polynomial.natDegree_map_le.trans_lt (by omega)
      rw [Polynomial.eval_eq_sum_range' hdeg, Finset.sum_range_add, Finset.sum_range_succ]
      simp only [Polynomial.coeff_map]
    rw [div_eq_iff (pow_ne_zero D hu)]
    have hrhs : ((A.map σ).eval u⁻¹ + σ b + u * (R.map σ).eval u) * u ^ D =
        u ^ D * (A.map σ).eval u⁻¹ + σ b * u ^ D + u ^ D * (u * (R.map σ).eval u) := by ring
    rw [hrhs, hA, hR, hP]

/-- Helper: `vK (y * R.eval y) < vK tK ^ M` for small `vK y ≤ vK tK ^ N'` (no Archimedean hyp!). -/
private lemma poly_mul_X_val_lt_tpow
    (vK : Valuation K₀ Γ₀) {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ k : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ k : ValGroup Γ₀))
    (R : Polynomial K₀) (M : ℕ) :
    ∃ N' : ℕ, ∀ y : K₀, vK y ≤ vK tK ^ N' → vK (y * R.eval y) < vK tK ^ M := by
  obtain ⟨B, hB0, hB⟩ := exists_common_val_bound_w9 vK htK0 htK1 hgen R.support R.coeff
  let N' : ℕ := (-B).toNat + M + 1
  refine ⟨N', fun y hvy => ?_⟩
  have hvy_le1 : vK y ≤ 1 := hvy.trans (pow_le_one' htK1.le N')
  have hRle : vK (R.eval y) ≤ (((Units.mk0 (vK tK) htK0) ^ B : ValGroup Γ₀) : Γ₀) := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    have hS : ∀ S : Finset ℕ, (∀ j ∈ S, j ∈ R.support) →
        vK (∑ j ∈ S, R.coeff j * y ^ j) ≤ (((Units.mk0 (vK tK) htK0) ^ B : ValGroup Γ₀) : Γ₀) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | insert j S hj ih =>
        intro hmem
        rw [Finset.sum_insert hj]
        refine (vK.map_add _ _).trans (max_le ?_ (ih fun i hi => hmem i (Finset.mem_insert_of_mem hi)))
        rw [Valuation.map_mul, Valuation.map_pow]
        calc vK (R.coeff j) * vK y ^ j
            ≤ (((Units.mk0 (vK tK) htK0) ^ B : ValGroup Γ₀) : Γ₀) * 1 :=
              mul_le_mul (hB j (hmem j (Finset.mem_insert_self j S))) (pow_le_one' hvy_le1 j) zero_le zero_le
          _ = (((Units.mk0 (vK tK) htK0) ^ B : ValGroup Γ₀) : Γ₀) := mul_one _
    exact hS R.support fun _ h => h
  rw [Valuation.map_mul]
  have hmul : vK y * vK (R.eval y) ≤
      vK tK ^ N' * (((Units.mk0 (vK tK) htK0) ^ B : ValGroup Γ₀) : Γ₀) :=
    mul_le_mul hvy hRle zero_le zero_le
  refine hmul.trans_lt ?_
  have hcomb : vK tK ^ N' * (((Units.mk0 (vK tK) htK0) ^ B : ValGroup Γ₀) : Γ₀) =
      (((Units.mk0 (vK tK) htK0) ^ ((N' : ℤ) + B) : ValGroup Γ₀) : Γ₀) := by
    have h1 : (Units.mk0 (vK tK) htK0) ^ N' * (Units.mk0 (vK tK) htK0) ^ B =
        (Units.mk0 (vK tK) htK0) ^ ((N' : ℤ) + B) := by rw [← zpow_natCast, ← zpow_add]
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h1
  rw [hcomb, ← Valuation.map_pow, val_pow_t_eq_zpow vK htK0 M]
  exact zpow_val_lt_w9 vK htK0 htK1 (show (M : ℤ) < (N' : ℤ) + B by dsimp only [N']; omega)

/-- **Master Non-Krasner-Open Degenerating Ferocious Defect CI Transfer (All Primes $p \ge 2$, All $m \ge 1$):**
Even though the degenerating ferocious defect hypersurface $Z^p + (y - a)^m Z = P(y)$ strictly
violates Krasner-openness at $y = a$ (`ferocious_ci_non_krasner_open`), ANY such family that is
universally solvable over $K_0$ STILL transfers **UNCONDITIONALLY** to **ALL** of $H^*$ (even when
$(p - 1) \nmid m$!):
- Standard $y = \sigma(c)$ transfers directly;
- Type I away from $a$ ($y = \sigma(c) + \varepsilon, c \neq a$) transfers by $w$-Hensel lifting since
  $(c - a)^m \neq 0$ is a $w$-unit;
- Type I at the singular locus ($y = \sigma(a) + \varepsilon$) AND Type II at $\infty$ ($y = \varepsilon^{-1}$)
  reduce via tame $(p-1)$-th root substitution $\varepsilon = u t^r \pi^{p-1}$ (`exists_tame_root_decomp_of_zgroup`)
  and rescaling $Z = \pi^{\pm m} W$ to rank-1 `SeparableAdditiveOp` polar rigidity
  (`W8Sigma3WildDefect.additive_disj_polar_rigidity`) + `coarse_henselian_additive_maxIdeal_surj`! -/
theorem degenerating_ferocious_ci_stdCoarsen_transfer
    {Hs : Type u} [Field Hs] {ΓHs : Type v} [LinearOrderedCommGroupWithZero ΓHs]
    (vK : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing vK)]
    (vHs : Valuation Hs ΓHs) [HenselianLocalRing (ValRing vHs)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP Hs p]
    {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ k : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ k : ValGroup Γ₀))
    (hcartier : ∀ x : K₀, ∃ c : Fin p → K₀, x = ∑ i : Fin p, c i ^ p * tK ^ (i : ℕ))
    {tHs : Hs} (htHs0 : vHs tHs ≠ 0) (htHs_lt : Units.mk0 (vHs tHs) htHs0 < 1)
    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    (hHs_res_Fp : ∀ x : Hs, vHs x ≤ 1 → ∃ c : ZMod p, vHs (x - liftZMod Hs p c) < 1)
    (hHs_zgrp : ∀ (n : ℕ), 0 < n → ¬ p ∣ n →
      ∀ x : Hs, x ≠ 0 → ∃ (r : Fin n) (y : Hs), y ≠ 0 ∧ vHs x = vHs tHs ^ (r : ℕ) * vHs y ^ n)
    (σ : K₀ →+* Hs) (hσt : σ tK = tHs)
    (htriv : ∀ c : K₀, c ≠ 0 → stdCoarsen vHs htHs0 htHs_lt hγ_max (σ c) = 1)
    (hres : ∀ x : Hs, stdCoarsen vHs htHs0 htHs_lt hγ_max x ≤ 1 →
      ∃ c : K₀, stdCoarsen vHs htHs0 htHs_lt hγ_max (x - σ c) < 1)
    (m : ℕ) (a : K₀) (P : Polynomial K₀)
    (hK : ∀ y : K₀, ∃ z : K₀, z ^ p + (y - a) ^ m * z = P.eval y) :
    ∀ y : Hs, ∃ z : Hs, z ^ p + (y - σ a) ^ m * z = (P.map σ).eval y := by
  let w := stdCoarsen vHs htHs0 htHs_lt hγ_max
  have : HenselianLocalRing (ValRing w) := henselianLocalRing_stdCoarsen vHs htHs0 htHs_lt hγ_max
  have hpm1_pos : 0 < p - 1 := by have := hp.out.two_le; omega
  have hpm1_ndvd : ¬ p ∣ (p - 1) :=
    Nat.not_dvd_of_pos_of_lt hpm1_pos (Nat.sub_lt hp.out.pos Nat.one_pos)
  have htK_ne : tK ≠ 0 := (Valuation.ne_zero_iff vK).mp htK0
  have hσ_lift : ∀ u : ZMod p, σ (liftZMod K₀ p u) = liftZMod Hs p u := fun u =>
    RingHom.congr_fun (Subsingleton.elim (σ.comp (liftZMod K₀ p)) (liftZMod Hs p)) u
  have hliftK_ne : ∀ u : ZMod p, u ≠ 0 → liftZMod K₀ p u ≠ 0 := fun u hu h0 =>
    hu ((map_eq_zero_iff (liftZMod K₀ p) (liftZMod K₀ p).injective).mp h0)
  have hpoly_mw_mul : ∀ (R : Polynomial K₀) (π : Hs), w π < 1 → w (π * (R.map σ).eval π) < 1 := by
    intro R π hπ1
    have hRle : w ((R.map σ).eval π) ≤ 1 := by
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
      have hS : ∀ S : Finset ℕ, w (∑ j ∈ S, (R.map σ).coeff j * π ^ j) ≤ 1 := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert j S hj ih =>
          rw [Finset.sum_insert hj]
          refine (w.map_add _ _).trans (max_le ?_ ih)
          rw [Valuation.map_mul, Valuation.map_pow, Polynomial.coeff_map]
          have hc : w (σ (R.coeff j)) ≤ 1 := by
            by_cases h0 : R.coeff j = 0
            · rw [h0, map_zero, Valuation.map_zero]; exact zero_le
            · exact (htriv _ h0).le
          exact mul_le_one' hc (pow_le_one' hπ1.le j)
      exact hS _
    rw [Valuation.map_mul]
    calc w π * w ((R.map σ).eval π) ≤ w π * 1 := mul_le_mul_of_nonneg_left hRle zero_le
      _ = w π := mul_one _
      _ < 1 := hπ1
  -- Helper for evaluating `poly.comp` mapped by `σ`
  have hmap_comp_eval : ∀ (f g : Polynomial K₀) (x : Hs),
      ((f.comp g).map σ).eval x = (f.map σ).eval ((g.map σ).eval x) := fun f g x => by
    rw [Polynomial.map_comp, Polynomial.eval_comp]
  intro y
  rcases coarse_elem_trichotomy w σ hres y with ⟨c, rfl⟩ | ⟨c, ε, hε0, hε1, rfl⟩ | ⟨ε, hε0, hε1, rfl⟩
  · -- Case 1: Standard `y = σ c`
    obtain ⟨z, hz⟩ := hK c
    refine ⟨σ z, ?_⟩
    have h1 : σ (z ^ p + (c - a) ^ m * z) = σ (P.eval c) := congrArg σ hz
    simpa [Polynomial.eval_map_apply] using h1
  · -- Case 2: Type I `y = σ c + ε` (`0 < w ε < 1`)
    by_cases hca : c = a
    · -- Subcase 2a: At the singular locus `c = a`! Use tame `(p-1)`-th root decomposition of `ε`!
      subst c
      have hε_ne : ε ≠ 0 := (Valuation.ne_zero_iff w).mp hε0
      obtain ⟨r, u, π, hu0, hπ0, hε_eq⟩ :=
        exists_tame_root_decomp_of_zgroup vHs p htHs0 hHs_res_Fp hpm1_pos hpm1_ndvd
          (hHs_zgrp (p - 1) hpm1_pos hpm1_ndvd) hε_ne
      obtain ⟨_, hwπ1⟩ := tame_root_coarse_lt_one vHs p htHs0 htHs_lt hγ_max hu0 hπ0 hε_eq hε1
      let κ : K₀ := liftZMod K₀ p u * tK ^ (r : ℕ)
      have hκ_ne : κ ≠ 0 := mul_ne_zero (hliftK_ne u hu0) (pow_ne_zero _ htK_ne)
      have hσκ : σ κ = liftZMod Hs p u * tHs ^ (r : ℕ) := by
        dsimp only [κ]; rw [map_mul, map_pow, hσ_lift, hσt]
      have hκm_ne : κ ^ m ≠ 0 := pow_ne_zero m hκ_ne
      let L : SeparableAdditiveOp K₀ := ferociousOp hκm_ne
      -- Build polynomial `P_sub(V) = P(a + κ * V^(p-1))`
      let gSub : Polynomial K₀ := Polynomial.C a + Polynomial.C κ * Polynomial.X ^ (p - 1)
      let Psub : Polynomial K₀ := P.comp gSub
      obtain ⟨A, b, R, hA0, hsplit⟩ := poly_div_X_pow_split Psub (p * m)
      -- Obtain `vK`-ball invariance radius `M_ball` for `L` and tail threshold `N'`
      obtain ⟨M_ball, hM_ball⟩ := henselian_additive_tpow_ball_invariance vK p htK0 htK1 hgen L
      obtain ⟨N', hN'⟩ := poly_mul_X_val_lt_tpow vK htK0 htK1 hgen R M_ball
      -- For every `v ∈ B×(0, tK^N')`, `(A.eval v⁻¹ + b) ∈ L(K₀)`!
      have hsmall : ∀ v : K₀, v ≠ 0 → vK v ≤ vK tK ^ N' →
          ∃ i : Fin 1, ∃ x : K₀, ((fun _ : Fin 1 => L) i).eval p x =
            ((fun _ : Fin 1 => A) i).eval v⁻¹ + (fun _ : Fin 1 => b) i + 0 := by
        intro v hv hv_le
        let yK : K₀ := a + κ * v ^ (p - 1)
        obtain ⟨zK, hzK⟩ := hK yK
        have hvpm : v ^ (p * m) ≠ 0 := pow_ne_zero _ hv
        have hvm : v ^ m ≠ 0 := pow_ne_zero _ hv
        have hL_eq : L.eval p (zK / v ^ m) = A.eval v⁻¹ + b + v * R.eval v := by
          rw [ferociousOp_eval, div_pow, ← pow_mul, mul_comm m p]
          have hsub_y : yK - a = κ * v ^ (p - 1) := by dsimp only [yK]; ring
          have hlhs : zK ^ p / v ^ (p * m) + κ ^ m * (zK / v ^ m) =
              (zK ^ p + (yK - a) ^ m * zK) / v ^ (p * m) := by
            rw [hsub_y, mul_pow, ← pow_mul]
            have hexp : v ^ ((p - 1) * m) * v ^ m = v ^ (p * m) := by
              rw [← pow_add]
              congr 1
              have hp1 : 1 ≤ p := hp.out.one_le
              calc (p - 1) * m + m = (p - 1 + 1) * m := by ring
                _ = p * m := by rw [Nat.sub_add_cancel hp1]
            field_simp [hvpm, hvm]
            rw [← hexp]
            ring
          rw [hlhs, hzK]
          have hPsub_eval : Psub.eval v = P.eval yK := by
            simp [Psub, gSub, yK, Polynomial.eval_comp]
          rw [← hPsub_eval]
          simpa using hsplit (RingHom.id K₀) v hv
        have hclose : vK ((A.eval v⁻¹ + b + v * R.eval v) - (A.eval v⁻¹ + b)) < vK tK ^ M_ball := by
          simpa using hN' v hv_le
        obtain ⟨x', hx'⟩ := (hM_ball (A.eval v⁻¹ + b) (A.eval v⁻¹ + b + v * R.eval v) hclose).mp
          ⟨zK / v ^ m, hL_eq⟩
        exact ⟨0, x', by simpa using hx'⟩
      obtain ⟨_, ⟨Q, _, hAQ⟩, ⟨α, hα⟩⟩ :=
        additive_disj_polar_rigidity vK p htK0 htK1 hgen hcartier
          (fun _ : Fin 1 => L) (fun _ => A) (fun _ => hA0) (fun _ => b) (fun _ _ => 0) N'
          (fun _ γ hγ => ⟨0, fun _ _ _ => by simpa using hγ⟩) hsmall
      -- Lift the `𝔪_w` tail `π * (R.map σ).eval π` in `(Hs, w)` via `coarse_henselian_additive_maxIdeal_surj`!
      obtain ⟨u_tail, _, hu_tail⟩ := coarse_henselian_additive_maxIdeal_surj w p σ htriv L
        (hpoly_mw_mul R π hwπ1)
      let wSol : Hs := (Q.map σ).eval π⁻¹ + σ α + u_tail
      refine ⟨π ^ m * wSol, ?_⟩
      have hL_wSol : (L.map σ).eval p wSol = (Psub.map σ).eval π / π ^ (p * m) := by
        rw [hsplit σ π hπ0]
        dsimp only [wSol]
        rw [(L.map σ).eval_add p, (L.map σ).eval_add p, hu_tail]
        have hQ_eval : (L.map σ).eval p ((Q.map σ).eval π⁻¹) = (A.map σ).eval π⁻¹ := by
          rw [hAQ, L.evalPoly_map σ p Q, (L.map σ).evalPoly_eval p]
        have hα_eval : (L.map σ).eval p (σ α) = σ b := by
          have : (L.map σ).eval p (σ α) = σ (L.eval p α) := by
            unfold L ferociousOp SeparableAdditiveOp.map SeparableAdditiveOp.eval
            rw [Fin.sum_univ_one, Fin.sum_univ_one]; simp
          rw [this, hα]
        rw [hQ_eval, hα_eval]
      have hL_form : (L.map σ).eval p wSol = wSol ^ p + σ (κ ^ m) * wSol := by
        unfold L ferociousOp SeparableAdditiveOp.map SeparableAdditiveOp.eval
        rw [Fin.sum_univ_one]; simp
      rw [hL_form] at hL_wSol
      have hPsub_Hs : (Psub.map σ).eval π = (P.map σ).eval (σ a + ε) := by
        rw [show Psub = P.comp gSub from rfl, hmap_comp_eval]
        congr 1
        simp only [gSub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hσκ, hε_eq]
      rw [hPsub_Hs] at hL_wSol
      have hpm_ne : π ^ (p * m) ≠ 0 := pow_ne_zero _ hπ0
      have hmul_eq : (wSol ^ p + σ (κ ^ m) * wSol) * π ^ (p * m) = (P.map σ).eval (σ a + ε) := by
        rw [hL_wSol, div_mul_cancel₀ _ hpm_ne]
      rw [← hmul_eq, mul_pow, ← pow_mul, mul_comm m p]
      have hsub_ε : σ a + ε - σ a = ε := by ring
      rw [hsub_ε, hε_eq, mul_pow, ← hσκ, ← map_pow, ← pow_mul]
      have hexp : π ^ ((p - 1) * m) * π ^ m = π ^ (p * m) := by
        rw [← pow_add]
        congr 1
        calc (p - 1) * m + m = (p - 1 + 1) * m := by ring
          _ = p * m := by rw [Nat.sub_add_cancel hp.out.one_le]
      calc π ^ (p * m) * wSol ^ p + σ (κ ^ m) * π ^ ((p - 1) * m) * (π ^ m * wSol)
          = π ^ (p * m) * wSol ^ p + σ (κ ^ m) * (π ^ ((p - 1) * m) * π ^ m) * wSol := by ring
        _ = π ^ (p * m) * wSol ^ p + σ (κ ^ m) * π ^ (p * m) * wSol := by rw [hexp]
        _ = (wSol ^ p + σ (κ ^ m) * wSol) * π ^ (p * m) := by ring
    · -- Subcase 2b: Away from the singular locus `c ≠ a`! Direct `w`-Hensel lift!
      obtain ⟨z₀, hz₀⟩ := hK c
      have hca_ne : (c - a) ^ m ≠ 0 := pow_ne_zero m (sub_ne_zero.mpr hca)
      -- Let `f(Z) = Z^p + (σ c + ε - σ a)^m * Z - (P.map σ).eval (σ c + ε)` over `ValRing w`
      have hwy : w (σ c + ε) ≤ 1 := by
        have hc_le : w (σ c) ≤ 1 := by
          by_cases hc0 : c = 0
          · subst hc0; simp
          · exact (htriv c hc0).le
        exact (w.map_add _ _).trans (max_le hc_le hε1.le)
      have hdiff_pow : w ((σ c + ε - σ a) ^ m - σ ((c - a) ^ m)) < 1 := by
        have heq_sub : σ c + ε - σ a = σ (c - a) + ε := by rw [map_sub]; ring
        rw [heq_sub, map_pow]
        have hstep : ∀ k : ℕ, w ((σ (c - a) + ε) ^ k - σ (c - a) ^ k) < 1 := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            have hsp : (σ (c - a) + ε) ^ (k + 1) - σ (c - a) ^ (k + 1) =
                ((σ (c - a) + ε) ^ k - σ (c - a) ^ k) * (σ (c - a) + ε) +
                σ (c - a) ^ k * ε := by ring
            rw [hsp]
            refine (w.map_add _ _).trans_lt (max_lt ?_ ?_)
            · rw [Valuation.map_mul]
              have hle1 : w (σ (c - a) + ε) ≤ 1 :=
                (w.map_add _ _).trans (max_le (htriv _ (sub_ne_zero.mpr hca)).le hε1.le)
              calc w ((σ (c - a) + ε) ^ k - σ (c - a) ^ k) * w (σ (c - a) + ε)
                  ≤ w ((σ (c - a) + ε) ^ k - σ (c - a) ^ k) * 1 :=
                    mul_le_mul_of_nonneg_left hle1 zero_le
                _ = w ((σ (c - a) + ε) ^ k - σ (c - a) ^ k) := mul_one _
                _ < 1 := ih
            · rw [Valuation.map_mul, Valuation.map_pow, htriv _ (sub_ne_zero.mpr hca), one_pow, one_mul]
              exact hε1
        exact hstep m
      have hdiff_P_gen : ∀ Q : Polynomial K₀, w ((Q.map σ).eval (σ c + ε) - σ (Q.eval c)) < 1 := by
        have hpow_lt : ∀ k : ℕ, w ((σ c + ε) ^ k - σ c ^ k) < 1 := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            have hsp : (σ c + ε) ^ (k + 1) - σ c ^ (k + 1) =
                ((σ c + ε) ^ k - σ c ^ k) * (σ c + ε) + σ c ^ k * ε := by ring
            rw [hsp]
            have hc_le : w (σ c) ≤ 1 := by
              by_cases hc0 : c = 0
              · subst hc0; simp
              · exact (htriv c hc0).le
            refine (w.map_add _ _).trans_lt (max_lt ?_ ?_)
            · rw [Valuation.map_mul]
              calc w ((σ c + ε) ^ k - σ c ^ k) * w (σ c + ε)
                  ≤ w ((σ c + ε) ^ k - σ c ^ k) * 1 := mul_le_mul_of_nonneg_left hwy zero_le
                _ = w ((σ c + ε) ^ k - σ c ^ k) := mul_one _
                _ < 1 := ih
            · rw [Valuation.map_mul, Valuation.map_pow]
              calc w (σ c) ^ k * w ε ≤ 1 * w ε :=
                    mul_le_mul_of_nonneg_right (pow_le_one' hc_le k) zero_le
                _ = w ε := one_mul _
                _ < 1 := hε1
        intro Q
        induction Q using Polynomial.induction_on' with
        | add q₁ q₂ ih₁ ih₂ =>
          have hsp : ((q₁ + q₂).map σ).eval (σ c + ε) - σ ((q₁ + q₂).eval c) =
              ((q₁.map σ).eval (σ c + ε) - σ (q₁.eval c)) +
              ((q₂.map σ).eval (σ c + ε) - σ (q₂.eval c)) := by
            simp only [Polynomial.map_add, Polynomial.eval_add, map_add]; ring
          rw [hsp]
          exact (w.map_add _ _).trans_lt (max_lt ih₁ ih₂)
        | monomial j d =>
          simp only [Polynomial.map_monomial, Polynomial.eval_monomial, map_mul, map_pow]
          have hsp : σ d * (σ c + ε) ^ j - σ d * σ c ^ j = σ d * ((σ c + ε) ^ j - σ c ^ j) := by ring
          rw [hsp, Valuation.map_mul]
          have hd_le : w (σ d) ≤ 1 := by
            by_cases hd0 : d = 0
            · subst hd0; simp
            · exact (htriv d hd0).le
          calc w (σ d) * w ((σ c + ε) ^ j - σ c ^ j)
              ≤ 1 * w ((σ c + ε) ^ j - σ c ^ j) := mul_le_mul_of_nonneg_right hd_le zero_le
            _ = w ((σ c + ε) ^ j - σ c ^ j) := one_mul _
            _ < 1 := hpow_lt j
      have hdiff_P : w ((P.map σ).eval (σ c + ε) - σ (P.eval c)) < 1 := hdiff_P_gen P
      have hcoeff_le : w ((σ c + ε - σ a) ^ m) ≤ 1 := by
        have h1 : (σ c + ε - σ a) ^ m = σ ((c - a) ^ m) + ((σ c + ε - σ a) ^ m - σ ((c - a) ^ m)) := by ring
        rw [h1]
        exact (w.map_add _ _).trans (max_le (htriv _ hca_ne).le hdiff_pow.le)
      have hP_le : w ((P.map σ).eval (σ c + ε)) ≤ 1 := by
        have h1 : (P.map σ).eval (σ c + ε) = σ (P.eval c) + ((P.map σ).eval (σ c + ε) - σ (P.eval c)) := by ring
        rw [h1]
        have hPc_le : w (σ (P.eval c)) ≤ 1 := by
          by_cases h0 : P.eval c = 0
          · rw [h0, map_zero, Valuation.map_zero]; exact zero_le
          · exact (htriv _ h0).le
        exact (w.map_add _ _).trans (max_le hPc_le hdiff_P.le)
      have hz0_le : w (σ z₀) ≤ 1 := by
        by_cases h0 : z₀ = 0
        · rw [h0, map_zero, Valuation.map_zero]; exact zero_le
        · exact (htriv _ h0).le
      let aO : ValRing w := ⟨(σ c + ε - σ a) ^ m, hcoeff_le⟩
      let pO : ValRing w := ⟨(P.map σ).eval (σ c + ε), hP_le⟩
      let z0O : ValRing w := ⟨σ z₀, hz0_le⟩
      let f : Polynomial (ValRing w) := Polynomial.X ^ p + Polynomial.C aO * Polynomial.X - Polynomial.C pO
      have hf_monic : f.Monic := by
        have hdeg : (Polynomial.C aO * Polynomial.X - Polynomial.C pO : Polynomial (ValRing w)).degree <
            (Polynomial.X ^ p : Polynomial (ValRing w)).degree := by
          rw [Polynomial.degree_X_pow]
          refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
          · exact (Polynomial.degree_C_mul_X_le aO).trans_lt (by exact_mod_cast hp.out.one_lt)
          · exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast hp.out.pos)
        have hf_eq : f = Polynomial.X ^ p + (Polynomial.C aO * Polynomial.X - Polynomial.C pO) := by
          dsimp only [f]; ring
        rw [hf_eq]
        exact (Polynomial.monic_X_pow p).add_of_left hdeg
      have hcharO : CharP (ValRing w) p := ⟨fun n => by
        constructor
        · intro h0; exact (CharP.cast_eq_zero_iff Hs p n).mp (congrArg Subtype.val h0)
        · intro h0; exact Subtype.ext ((CharP.cast_eq_zero_iff Hs p n).mpr h0)⟩
      have hdf : f.derivative = Polynomial.C aO := by
        dsimp only [f]
        rw [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_X_pow,
          CharP.cast_eq_zero, map_zero, zero_mul, zero_add, Polynomial.derivative_C_mul,
          Polynomial.derivative_X, mul_one, Polynomial.derivative_C, sub_zero]
      have hf_z0 : w ((f.eval z0O : ValRing w) : Hs) < 1 := by
        have hev : ((f.eval z0O : ValRing w) : Hs) =
            ((σ c + ε - σ a) ^ m - σ ((c - a) ^ m)) * σ z₀ - ((P.map σ).eval (σ c + ε) - σ (P.eval c)) := by
          have hσz : σ z₀ ^ p + σ ((c - a) ^ m) * σ z₀ = σ (P.eval c) := by
            have := congrArg σ hz₀; simpa using this
          have hf_eval : ((f.eval z0O : ValRing w) : Hs) =
              σ z₀ ^ p + (σ c + ε - σ a) ^ m * σ z₀ - (P.map σ).eval (σ c + ε) := by
            change (ValRing w).subtype ((Polynomial.evalRingHom z0O) f) = _
            dsimp only [f]
            rw [map_sub, map_add, map_sub, map_add]
            simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C,
              map_pow, map_mul, aO, pO, z0O]
            rfl
          rw [hf_eval]
          linear_combination hσz
        rw [hev, sub_eq_add_neg]
        refine (w.map_add _ _).trans_lt (max_lt ?_ ?_)
        · rw [Valuation.map_mul]
          calc w ((σ c + ε - σ a) ^ m - σ ((c - a) ^ m)) * w (σ z₀)
              ≤ w ((σ c + ε - σ a) ^ m - σ ((c - a) ^ m)) * 1 := mul_le_mul_of_nonneg_left hz0_le zero_le
            _ = w ((σ c + ε - σ a) ^ m - σ ((c - a) ^ m)) := mul_one _
            _ < 1 := hdiff_pow
        · rwa [Valuation.map_neg]
      have hf'_z0 : w ((f.derivative.eval z0O : ValRing w) : Hs) = 1 := by
        rw [hdf, Polynomial.eval_C]
        change w ((σ c + ε - σ a) ^ m) = 1
        have h1 : (σ c + ε - σ a) ^ m = σ ((c - a) ^ m) + ((σ c + ε - σ a) ^ m - σ ((c - a) ^ m)) := by ring
        have hunit : w (σ ((c - a) ^ m)) = 1 := htriv _ hca_ne
        rw [h1, w.map_add_of_distinct_val (hdiff_pow.trans_eq hunit.symm).ne',
          max_eq_left (hdiff_pow.trans_eq hunit.symm).le, hunit]
      obtain ⟨zSol, ⟨hzSol_root, _⟩, _⟩ := hensel_lift_simple_root w f hf_monic z0O hf_z0 hf'_z0
      refine ⟨zSol.1, ?_⟩
      have h0 : ((f.eval zSol : ValRing w) : Hs) = 0 := congrArg Subtype.val hzSol_root
      have hev_zSol : ((f.eval zSol : ValRing w) : Hs) =
          zSol.1 ^ p + (σ c + ε - σ a) ^ m * zSol.1 - (P.map σ).eval (σ c + ε) := by
        change (ValRing w).subtype ((Polynomial.evalRingHom zSol) f) = _
        dsimp only [f]
        rw [map_sub, map_add, map_sub, map_add]
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C,
          map_pow, map_mul, aO, pO]
        rfl
      rw [hev_zSol] at h0
      exact sub_eq_zero.mp h0
  · -- Case 3: Type II `y = ε⁻¹` (`0 < w ε < 1`)! Tame `(p-1)`-th root decomp of `ε` at `∞`!
    have hε_ne : ε ≠ 0 := (Valuation.ne_zero_iff w).mp hε0
    obtain ⟨r, u, π, hu0, hπ0, hε_eq⟩ :=
      exists_tame_root_decomp_of_zgroup vHs p htHs0 hHs_res_Fp hpm1_pos hpm1_ndvd
        (hHs_zgrp (p - 1) hpm1_pos hpm1_ndvd) hε_ne
    obtain ⟨_, hwπ1⟩ := tame_root_coarse_lt_one vHs p htHs0 htHs_lt hγ_max hu0 hπ0 hε_eq hε1
    let κ : K₀ := (liftZMod K₀ p u * tK ^ (r : ℕ))⁻¹
    have hκ_ne : κ ≠ 0 := inv_ne_zero (mul_ne_zero (hliftK_ne u hu0) (pow_ne_zero _ htK_ne))
    have hσκ : σ κ = (liftZMod Hs p u * tHs ^ (r : ℕ))⁻¹ := by
      dsimp only [κ]; rw [map_inv₀, map_mul, map_pow, hσ_lift, hσt]
    -- Write `ε⁻¹ = σ κ * π^(-(p-1))`!
    have hεinv_eq : ε⁻¹ = σ κ * (π ^ (p - 1))⁻¹ := by
      rw [hε_eq, mul_inv, hσκ]
    have hκm_ne : κ ^ m ≠ 0 := pow_ne_zero m hκ_ne
    let L : SeparableAdditiveOp K₀ := ferociousOp hκm_ne
    -- Wait: `(ε⁻¹ - σ a)^m = σ κ^m * π^(-m(p-1)) * (1 - σ(a / κ) * π^(p-1))^m`!
    -- Notice: if `a ≠ 0`, `(1 - a/κ * v^(p-1))` has a `1 + O(v^(p-1))` factor on `a₁`, NOT pure `κ^m`!
    -- Wait: let's handle `(y - a)` cleanly by shifting `y' = y - a` FIRST!
    -- Check! For `y = ε⁻¹`, put `y' = ε⁻¹ - σ a = (ε / (1 - σ a * ε))⁻¹`!
    -- Since `w (σ a * ε) < 1`, `ε' := ε / (1 - σ a * ε)` STILL satisfies `0 < w ε' < 1` AND `y - σ a = ε'⁻¹`!
    -- Wait: that eliminates `a` COMPLETELY with 5 lines of algebra!!
    let denom : Hs := 1 - σ a * ε
    have haε_lt : w (σ a * ε) < 1 := by
      rw [Valuation.map_mul]
      have ha_le : w (σ a) ≤ 1 := by
        by_cases ha0 : a = 0
        · subst ha0; simp
        · exact (htriv a ha0).le
      calc w (σ a) * w ε ≤ 1 * w ε := mul_le_mul_of_nonneg_right ha_le zero_le
        _ = w ε := one_mul _
        _ < 1 := hε1
    have hw_denom : w denom = 1 := by
      dsimp only [denom]
      have hneg : w (-(σ a * ε)) < 1 := by rwa [Valuation.map_neg]
      rw [sub_eq_add_neg, w.map_add_of_distinct_val (by simpa using hneg.ne'),
        max_eq_left (by simpa using hneg.le), map_one]
    have hdenom_ne : denom ≠ 0 := (Valuation.ne_zero_iff w).mp (by rw [hw_denom]; exact one_ne_zero)
    let ε' : Hs := ε / denom
    have hε'0 : w ε' ≠ 0 := by
      dsimp only [ε']; rw [map_div₀, hw_denom, div_one]; exact hε0
    have hε'1 : w ε' < 1 := by
      dsimp only [ε']; rw [map_div₀, hw_denom, div_one]; exact hε1
    have hε'_ne : ε' ≠ 0 := (Valuation.ne_zero_iff w).mp hε'0
    have hy_eq : ε⁻¹ = σ a + ε'⁻¹ := by
      dsimp only [ε', denom]
      field_simp [hε_ne, hdenom_ne]
      ring
    -- Now decompose `ε' = liftZMod u' * tHs^r' * π'^(p-1)`!
    obtain ⟨r', u', π', hu'0, hπ'0, hε'_eq⟩ :=
      exists_tame_root_decomp_of_zgroup vHs p htHs0 hHs_res_Fp hpm1_pos hpm1_ndvd
        (hHs_zgrp (p - 1) hpm1_pos hpm1_ndvd) hε'_ne
    obtain ⟨_, hwπ'1⟩ := tame_root_coarse_lt_one vHs p htHs0 htHs_lt hγ_max hu'0 hπ'0 hε'_eq hε'1
    let κ' : K₀ := (liftZMod K₀ p u' * tK ^ (r' : ℕ))⁻¹
    have hκ'_ne : κ' ≠ 0 := inv_ne_zero (mul_ne_zero (hliftK_ne u' hu'0) (pow_ne_zero _ htK_ne))
    have hσκ' : σ κ' = (liftZMod Hs p u' * tHs ^ (r' : ℕ))⁻¹ := by
      dsimp only [κ']; rw [map_inv₀, map_mul, map_pow, hσ_lift, hσt]
    have hε'inv_eq : ε'⁻¹ = σ κ' * (π' ^ (p - 1))⁻¹ := by rw [hε'_eq, mul_inv, hσκ']
    have hκ'm_ne : κ' ^ m ≠ 0 := pow_ne_zero m hκ'_ne
    let L' : SeparableAdditiveOp K₀ := ferociousOp hκ'm_ne
    -- Build shifted polynomial `Pa(U) = P(a + U)` and clear powers of `v^(-(p-1))`:
    -- Let `dP = P.natDegree`. Write `P(a + κ' * v^(-(p-1))) * v^(p*m) = P_inf(v) / v^(dP*(p-1))`!
    -- Explicitly: `P_inf(V) := ∑ j ∈ range(dP+1), C (Pa.coeff j * κ'^j) * V^((dP - j)*(p-1) + p*m)`.
    let Pa : Polynomial K₀ := P.comp (Polynomial.C a + Polynomial.X)
    let dP : ℕ := Pa.natDegree
    let Pinf : Polynomial K₀ :=
      ∑ j ∈ Finset.range (dP + 1),
        Polynomial.C (Pa.coeff j * κ' ^ j) * Polynomial.X ^ ((dP - j) * (p - 1) + p * m)
    have hPinf_eval : ∀ {M : Type u} [Field M] (τ : K₀ →+* M) (v : M), v ≠ 0 →
        (Pinf.map τ).eval v / v ^ (dP * (p - 1)) =
          (P.map τ).eval (τ a + τ κ' * (v ^ (p - 1))⁻¹) * v ^ (p * m) := by
      intro M _ τ v hv
      have hPa_eval : (Pa.map τ).eval (τ κ' * (v ^ (p - 1))⁻¹) =
          (P.map τ).eval (τ a + τ κ' * (v ^ (p - 1))⁻¹) := by
        dsimp only [Pa]; rw [Polynomial.map_comp, Polynomial.eval_comp]; simp
      rw [← hPa_eval]
      have hdeg_Pa : (Pa.map τ).natDegree < dP + 1 :=
        Polynomial.natDegree_map_le.trans_lt (Nat.lt_succ_self dP)
      rw [Polynomial.eval_eq_sum_range' hdeg_Pa, Finset.sum_mul]
      dsimp only [Pinf]
      rw [Polynomial.map_sum]
      change ((Polynomial.evalRingHom v) _) / v ^ (dP * (p - 1)) = _
      rw [map_sum, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← div_eq_mul_inv]
      have hj_le : j ≤ dP := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [Polynomial.coe_evalRingHom, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.coeff_map, map_mul, map_pow, mul_pow, inv_pow]
      have hexp : (dP - j) * (p - 1) + j * (p - 1) = dP * (p - 1) := by
        rw [← add_mul, Nat.sub_add_cancel hj_le]
      rw [pow_add, ← pow_mul]
      have hne1 : v ^ (dP * (p - 1)) ≠ 0 := pow_ne_zero _ hv
      have hne2 : v ^ (j * (p - 1)) ≠ 0 := pow_ne_zero _ hv
      rw [div_eq_iff hne1]
      have hv_split : v ^ (dP * (p - 1)) = v ^ ((dP - j) * (p - 1)) * v ^ (j * (p - 1)) := by
        rw [← pow_add, hexp]
      calc τ (Pa.coeff j) * τ κ' ^ j * (v ^ ((dP - j) * (p - 1)) * v ^ (p * m))
          = τ (Pa.coeff j) * τ κ' ^ j * ((v ^ (j * (p - 1)))⁻¹ * v ^ (j * (p - 1))) *
              v ^ ((dP - j) * (p - 1)) * v ^ (p * m) := by rw [inv_mul_cancel₀ hne2, mul_one]; ring
        _ = τ (Pa.coeff j) * (τ κ' ^ j * (v ^ (j * (p - 1)))⁻¹) * v ^ (p * m) *
              (v ^ ((dP - j) * (p - 1)) * v ^ (j * (p - 1))) := by ring
        _ = τ (Pa.coeff j) * (τ κ' ^ j * (v ^ (j * (p - 1)))⁻¹) * v ^ (p * m) *
              v ^ (dP * (p - 1)) := by rw [← hv_split]
        _ = τ (Pa.coeff j) * (τ κ' ^ j * (v ^ ((p - 1) * j))⁻¹) * v ^ (p * m) *
              v ^ (dP * (p - 1)) := by rw [mul_comm j (p - 1)]
    obtain ⟨A, b, R, hA0, hsplit⟩ := poly_div_X_pow_split Pinf (dP * (p - 1))
    obtain ⟨M_ball, hM_ball⟩ := henselian_additive_tpow_ball_invariance vK p htK0 htK1 hgen L'
    obtain ⟨N', hN'⟩ := poly_mul_X_val_lt_tpow vK htK0 htK1 hgen R M_ball
    have hsmall : ∀ v : K₀, v ≠ 0 → vK v ≤ vK tK ^ N' →
        ∃ i : Fin 1, ∃ x : K₀, ((fun _ : Fin 1 => L') i).eval p x =
          ((fun _ : Fin 1 => A) i).eval v⁻¹ + (fun _ : Fin 1 => b) i + 0 := by
      intro v hv hv_le
      let yK : K₀ := a + κ' * (v ^ (p - 1))⁻¹
      obtain ⟨zK, hzK⟩ := hK yK
      have hL_eq : L'.eval p (v ^ m * zK) = A.eval v⁻¹ + b + v * R.eval v := by
        rw [ferociousOp_eval, mul_pow, ← pow_mul, mul_comm m p]
        have hsub_y : yK - a = κ' * (v ^ (p - 1))⁻¹ := by dsimp only [yK]; ring
        have hlhs : v ^ (p * m) * zK ^ p + κ' ^ m * (v ^ m * zK) =
            (zK ^ p + (yK - a) ^ m * zK) * v ^ (p * m) := by
          rw [hsub_y, mul_pow, inv_pow (v ^ (p - 1)), ← pow_mul]
          have hne_pm1 : v ^ ((p - 1) * m) ≠ 0 := pow_ne_zero _ hv
          have hexp : v ^ (p * m) = v ^ ((p - 1) * m) * v ^ m := by
            rw [← pow_add]; congr 1
            calc p * m = (p - 1 + 1) * m := by rw [Nat.sub_add_cancel hp.out.one_le]
              _ = (p - 1) * m + m := by ring
          rw [add_mul, hexp]
          have hcan : (v ^ ((p - 1) * m))⁻¹ * v ^ ((p - 1) * m) = 1 := inv_mul_cancel₀ hne_pm1
          calc v ^ ((p - 1) * m) * v ^ m * zK ^ p + κ' ^ m * (v ^ m * zK)
              = zK ^ p * (v ^ ((p - 1) * m) * v ^ m) +
                  κ' ^ m * ((v ^ ((p - 1) * m))⁻¹ * v ^ ((p - 1) * m)) * v ^ m * zK := by
                rw [hcan, mul_one]; ring
            _ = zK ^ p * (v ^ ((p - 1) * m) * v ^ m) +
                  κ' ^ m * (v ^ ((p - 1) * m))⁻¹ * zK * (v ^ ((p - 1) * m) * v ^ m) := by ring
        rw [hlhs, hzK]
        have h1 := hPinf_eval (RingHom.id K₀) v hv
        have h2 := hsplit (RingHom.id K₀) v hv
        simpa [yK] using h1.symm.trans h2
      have hclose : vK ((A.eval v⁻¹ + b + v * R.eval v) - (A.eval v⁻¹ + b)) < vK tK ^ M_ball := by
        simpa using hN' v hv_le
      obtain ⟨x', hx'⟩ := (hM_ball (A.eval v⁻¹ + b) (A.eval v⁻¹ + b + v * R.eval v) hclose).mp
        ⟨v ^ m * zK, hL_eq⟩
      exact ⟨0, x', by simpa using hx'⟩
    obtain ⟨_, ⟨Q, _, hAQ⟩, ⟨α, hα⟩⟩ :=
      additive_disj_polar_rigidity vK p htK0 htK1 hgen hcartier
        (fun _ : Fin 1 => L') (fun _ => A) (fun _ => hA0) (fun _ => b) (fun _ _ => 0) N'
        (fun _ γ hγ => ⟨0, fun _ _ _ => by simpa using hγ⟩) hsmall
    obtain ⟨u_tail, _, hu_tail⟩ := coarse_henselian_additive_maxIdeal_surj w p σ htriv L'
      (hpoly_mw_mul R π' hwπ'1)
    let wSol : Hs := (Q.map σ).eval π'⁻¹ + σ α + u_tail
    refine ⟨wSol / π' ^ m, ?_⟩
    have hL_wSol : (L'.map σ).eval p wSol = (P.map σ).eval ε⁻¹ * π' ^ (p * m) := by
      have h1 := hPinf_eval σ π' hπ'0
      rw [← hε'inv_eq, ← hy_eq] at h1
      rw [← h1, hsplit σ π' hπ'0]
      dsimp only [wSol]
      rw [(L'.map σ).eval_add p, (L'.map σ).eval_add p, hu_tail]
      have hQ_eval : (L'.map σ).eval p ((Q.map σ).eval π'⁻¹) = (A.map σ).eval π'⁻¹ := by
        rw [hAQ, L'.evalPoly_map σ p Q, (L'.map σ).evalPoly_eval p]
      have hα_eval : (L'.map σ).eval p (σ α) = σ b := by
        have : (L'.map σ).eval p (σ α) = σ (L'.eval p α) := by
          unfold L' ferociousOp SeparableAdditiveOp.map SeparableAdditiveOp.eval
          rw [Fin.sum_univ_one, Fin.sum_univ_one]; simp
        rw [this, hα]
      rw [hQ_eval, hα_eval]
    have hL_form : (L'.map σ).eval p wSol = wSol ^ p + σ (κ' ^ m) * wSol := by
      unfold L' ferociousOp SeparableAdditiveOp.map SeparableAdditiveOp.eval
      rw [Fin.sum_univ_one]; simp
    rw [hL_form] at hL_wSol
    have hpm_ne : π' ^ (p * m) ≠ 0 := pow_ne_zero _ hπ'0
    have hm_ne : π' ^ m ≠ 0 := pow_ne_zero _ hπ'0
    have hpm1_ne : π' ^ ((p - 1) * m) ≠ 0 := pow_ne_zero _ hπ'0
    have hsub_y : ε⁻¹ - σ a = σ κ' * (π' ^ (p - 1))⁻¹ := by rw [hy_eq, hε'inv_eq]; ring
    rw [hsub_y, div_pow, ← pow_mul, mul_comm m p, mul_pow, inv_pow (π' ^ (p - 1)), ← pow_mul, ← map_pow]
    have hexp : π' ^ (p * m) = π' ^ ((p - 1) * m) * π' ^ m := by
      rw [← pow_add]; congr 1
      calc p * m = (p - 1 + 1) * m := by rw [Nat.sub_add_cancel hp.out.one_le]
        _ = (p - 1) * m + m := by ring
    have hdiv_eq : wSol ^ p / π' ^ (p * m) + σ (κ' ^ m) * (π' ^ ((p - 1) * m))⁻¹ * (wSol / π' ^ m) =
        (wSol ^ p + σ (κ' ^ m) * wSol) / π' ^ (p * m) := by
      generalize hwS : wSol = zS
      rw [add_div]
      congr 1
      rw [hexp]
      field_simp [hpm1_ne, hm_ne]
    rw [hdiv_eq, hL_wSol, mul_div_cancel_right₀ _ hpm_ne]

/-- **Universal Collapse of Undeformed Singular CI + AS Deformation (`x₁^p - a y^p = x₂^p - x₂`):**
In EVERY characteristic-`p` commutative ring `R`, `R^p + ℘(R) = R` universally via `x₁ = x₂ = a y^p`! -/
theorem undeformed_singular_ci_as_universal
    {R : Type*} [CommRing R] (p : ℕ) (a y : R) :
    ∃ x₁ x₂ : R, x₁ ^ p - a * y ^ p = x₂ ^ p - x₂ :=
  ⟨a * y ^ p, a * y ^ p, by ring⟩

/-- **$t$-Twisted Singular CI Exact Rigidity (`x₁^p - a y^p = t (x₂^p - x₂)` — All Primes $p \ge 2$):**
Over ANY char-`p` valued field `(K₀, v, t)` with `0 < v t < 1`, residue field `𝔽_p`,
and Cartier decomposition + orthogonality (simultaneously `H`, `K₀`, and `H*`!):
$$\bigl(\forall y \in K_0,\; \exists x_1, x_2 \in K_0,\; x_1^p - a y^p = t (x_2^p - x_2)\bigr)
  \;\Longleftrightarrow\; \exists c \in K_0,\; c^p = a!$$
Hence this non-Krasner-open singular CI collapses identically across `H`, `K₀`, and `H*`! -/
theorem twisted_singular_ci_rigid_iff_pth_power
    (v : Valuation K₀ Γ₀) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hres : ∀ x : K₀, v x ≤ 1 → ∃ c : ZMod p, v (x - liftZMod K₀ p c) < 1)
    (hcoset : ∀ (i j : Fin p) (a b : K₀), a ≠ 0 → b ≠ 0 →
      v a ^ p * v t ^ (i : ℕ) = v b ^ p * v t ^ (j : ℕ) → i = j)
    (hcartier : ∀ x : K₀, ∃ c : Fin p → K₀, x = ∑ i : Fin p, c i ^ p * t ^ (i : ℕ))
    (a : K₀) :
    (∀ y : K₀, ∃ x₁ x₂ : K₀, x₁ ^ p - a * y ^ p = t * (x₂ ^ p - x₂)) ↔
      ∃ c : K₀, c ^ p = a := by
  have ht_ne : t ≠ 0 := (Valuation.ne_zero_iff v).mp ht0
  -- Key valuation lemma: in any char-p valued field with residue `𝔽_p`, `x₂^p - x₂` NEVER has
  -- valuation `= 1`, and if `v (x₂^p - x₂) > 1` then `v (x₂^p - x₂) = v x₂ ^ p ∈ Γ^p`!
  have hwp_val : ∀ x₂ : K₀,
      v (x₂ ^ p - x₂) < 1 ∨ (1 < v (x₂ ^ p - x₂) ∧ v (x₂ ^ p - x₂) = v x₂ ^ p) := by
    intro x₂
    rcases lt_trichotomy (v x₂) 1 with hlt | heq | hgt
    · left
      have hp_lt : v (x₂ ^ p) < 1 := by
        rw [Valuation.map_pow]
        have h1 : v x₂ ^ p = v x₂ * v x₂ ^ (p - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le]
        rw [h1]
        calc v x₂ * v x₂ ^ (p - 1) ≤ v x₂ * 1 := mul_le_mul_of_nonneg_left (pow_le_one' hlt.le _) zero_le
          _ = v x₂ := mul_one _
          _ < 1 := hlt
      exact (v.map_sub _ _).trans_lt (max_lt hp_lt hlt)
    · left
      obtain ⟨c, hc⟩ := hres x₂ heq.le
      have hferm : liftZMod K₀ p c ^ p = liftZMod K₀ p c := by
        rw [← map_pow, ZMod.pow_card]
      have hsp : x₂ ^ p - x₂ = (x₂ - liftZMod K₀ p c) ^ p - (x₂ - liftZMod K₀ p c) := by
        rw [sub_pow_char, hferm]; ring
      rw [hsp]
      have hp_lt : v ((x₂ - liftZMod K₀ p c) ^ p) < 1 := by
        rw [Valuation.map_pow]
        have h1 : v (x₂ - liftZMod K₀ p c) ^ p =
            v (x₂ - liftZMod K₀ p c) * v (x₂ - liftZMod K₀ p c) ^ (p - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le]
        rw [h1]
        calc v (x₂ - liftZMod K₀ p c) * v (x₂ - liftZMod K₀ p c) ^ (p - 1)
            ≤ v (x₂ - liftZMod K₀ p c) * 1 := mul_le_mul_of_nonneg_left (pow_le_one' hc.le _) zero_le
          _ = v (x₂ - liftZMod K₀ p c) := mul_one _
          _ < 1 := hc
      exact (v.map_sub _ _).trans_lt (max_lt hp_lt hc)
    · right
      have hlt_pow : v x₂ < v (x₂ ^ p) := by
        rw [Valuation.map_pow]
        have h1 : v x₂ ^ p = v x₂ * v x₂ ^ (p - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le]
        rw [h1]
        have hgt1 : 1 < v x₂ ^ (p - 1) := by
          have hp1 : 0 < p - 1 := by have := hp.out.two_le; omega
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp1.ne'
          rw [hk, pow_succ]
          calc (1 : Γ₀) = 1 * 1 := (one_mul 1).symm
            _ < 1 * v x₂ := mul_lt_mul_of_pos_left hgt zero_lt_one
            _ ≤ v x₂ ^ k * v x₂ := mul_le_mul_of_nonneg_right (one_le_pow₀ hgt.le) zero_le
        calc v x₂ = v x₂ * 1 := (mul_one _).symm
          _ < v x₂ * v x₂ ^ (p - 1) := mul_lt_mul_of_pos_left hgt1 (zero_lt_one.trans hgt)
      have hv_eq : v (x₂ ^ p - x₂) = v x₂ ^ p := by
        have hneg : v (-x₂) < v (x₂ ^ p) := by rwa [Valuation.map_neg]
        rw [sub_eq_add_neg, v.map_add_of_distinct_val hneg.ne', max_eq_left hneg.le, Valuation.map_pow]
      exact ⟨hgt.trans (by rw [hv_eq, ← Valuation.map_pow]; exact hlt_pow), hv_eq⟩
  constructor
  · intro hall
    obtain ⟨cc, hcc⟩ := hcartier a
    -- Helper: for any `y : K₀` and `(x₁, x₂)` solving `x₁^p - a * y^p = t * (x₂^p - x₂)`,
    -- rewrite `x₂^p - x₂` as an exact Cartier expansion `∑ i, d i ^ p * t ^ i`!
    have hcartier_rhs : ∀ (y x₁ x₂ : K₀), x₁ ^ p - a * y ^ p = t * (x₂ ^ p - x₂) →
        let d : Fin p → K₀ := fun i =>
          if hi : i.1 = p - 1 then (x₁ - cc ⟨0, hp.out.pos⟩ * y) * t⁻¹
          else -(cc ⟨i.1 + 1, by omega⟩ * y)
        x₂ ^ p - x₂ = ∑ i : Fin p, d i ^ p * t ^ (i : ℕ) := by
      intro y x₁ x₂ hx d
      have h1 : t * (x₂ ^ p - x₂) = (x₁ - cc ⟨0, hp.out.pos⟩ * y) ^ p -
          ∑ r ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p), (cc r * y) ^ p * t ^ (r : ℕ) := by
        rw [← hx, hcc, Finset.sum_mul, sub_pow_char, mul_pow]
        have h0 : (⟨0, hp.out.pos⟩ : Fin p) ∈ (Finset.univ : Finset (Fin p)) := Finset.mem_univ _
        rw [← Finset.add_sum_erase _ _ h0]
        simp only [pow_zero, mul_one]
        have hsum_mul : ∑ r ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p), cc r ^ p * t ^ (r : ℕ) * y ^ p =
            ∑ r ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p), (cc r * y) ^ p * t ^ (r : ℕ) := by
          refine Finset.sum_congr rfl fun r _ => by rw [mul_pow]; ring
        rw [hsum_mul]; ring
      have h2 : t * (∑ i : Fin p, d i ^ p * t ^ (i : ℕ)) =
          (x₁ - cc ⟨0, hp.out.pos⟩ * y) ^ p -
          ∑ r ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p), (cc r * y) ^ p * t ^ (r : ℕ) := by
        rw [Finset.mul_sum]
        have hlast : (⟨p - 1, Nat.sub_lt hp.out.pos Nat.one_pos⟩ : Fin p) ∈
            (Finset.univ : Finset (Fin p)) := Finset.mem_univ _
        rw [← Finset.add_sum_erase _ _ hlast]
        have htop : t * (d ⟨p - 1, Nat.sub_lt hp.out.pos Nat.one_pos⟩ ^ p * t ^ (p - 1)) =
            (x₁ - cc ⟨0, hp.out.pos⟩ * y) ^ p := by
          simp only [d, ↓reduceDIte, mul_pow, inv_pow]
          have htp : t * t ^ (p - 1) = t ^ p := by
            rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le]
          calc t * ((x₁ - cc ⟨0, hp.out.pos⟩ * y) ^ p * (t ^ p)⁻¹ * t ^ (p - 1))
              = (x₁ - cc ⟨0, hp.out.pos⟩ * y) ^ p * ((t ^ p)⁻¹ * (t * t ^ (p - 1))) := by ring
            _ = (x₁ - cc ⟨0, hp.out.pos⟩ * y) ^ p := by rw [htp, inv_mul_cancel₀ (pow_ne_zero p ht_ne), mul_one]
        rw [htop]
        change (x₁ - cc ⟨0, hp.out.pos⟩ * y) ^ p + _ = _
        rw [sub_eq_add_neg ((x₁ - cc ⟨0, hp.out.pos⟩ * y) ^ p)]
        congr 1
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun i _ => ⟨i.1 + 1, by
          have hi_ne : i ≠ ⟨p - 1, Nat.sub_lt hp.out.pos Nat.one_pos⟩ :=
            (Finset.mem_erase.mp ‹_›).1
          have : i.1 ≠ p - 1 := fun h => hi_ne (Fin.ext h)
          omega⟩) ?_ ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_erase.mpr ⟨fun h => Nat.succ_ne_zero i.1 (congrArg Fin.val h), Finset.mem_univ _⟩
        · intro i₁ _ i₂ _ h
          exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))
        · intro r hr
          have hr0 : r.1 ≠ 0 := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
          refine ⟨⟨r.1 - 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩,
            Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hr0))⟩
          have : r.1 - 1 = p - 1 := congrArg Fin.val h
          omega
        · intro i hi
          have hi_ne : i.1 ≠ p - 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
          simp only [d, hi_ne, ↓reduceDIte]
          have hneg_p : (-(cc ⟨i.1 + 1, by omega⟩ * y)) ^ p = -((cc ⟨i.1 + 1, by omega⟩ * y) ^ p) := by
            rcases hp.out.eq_two_or_odd with rfl | hodd
            · have hneg1 : (-1 : K₀) = 1 := by
                have h2 : (2 : K₀) = 0 := CharP.cast_eq_zero K₀ 2
                have : (1 : K₀) + 1 = 0 := by rw [one_add_one_eq_two]; exact h2
                exact (eq_neg_of_add_eq_zero_left this).symm
              rw [neg_eq_neg_one_mul, hneg1, one_mul, neg_eq_neg_one_mul, hneg1, one_mul]
            · exact Odd.neg_pow (Nat.odd_iff.mpr hodd) _
          rw [hneg_p, pow_succ']
          ring
      exact mul_left_cancel₀ ht_ne (h1.trans h2.symm)
    -- Step 1: Prove `cc 1 = 0` first!
    have hcc1_zero : cc ⟨1, hp.out.one_lt⟩ = 0 := by
      by_contra hc1_ne
      let y : K₀ := (cc ⟨1, hp.out.one_lt⟩)⁻¹
      obtain ⟨x₁, x₂, hx⟩ := hall y
      have hsum_eq := hcartier_rhs y x₁ x₂ hx
      set d : Fin p → K₀ := fun i =>
        if hi : i.1 = p - 1 then (x₁ - cc ⟨0, hp.out.pos⟩ * y) * t⁻¹
        else -(cc ⟨i.1 + 1, by omega⟩ * y)
      have hd0 : d ⟨0, hp.out.pos⟩ = -1 := by
        have h0_ne : (0 : ℕ) ≠ p - 1 := by have := hp.out.two_le; omega
        simp only [d, h0_ne, ↓reduceDIte, zero_add, y, mul_inv_cancel₀ hc1_ne]
      have hv_ge1 : 1 ≤ v (x₂ ^ p - x₂) := by
        have hle := val_cartier_orthogonality_le v p hcoset d ⟨0, hp.out.pos⟩
        rw [← hsum_eq, hd0, Valuation.map_neg, map_one, one_pow, pow_zero, mul_one] at hle
        exact hle
      rcases hwp_val x₂ with hlt1 | ⟨hgt1, hv_eq⟩
      · exact not_lt_of_ge hv_ge1 hlt1
      · obtain ⟨imax, himax⟩ := val_cartier_eq_exists_max v p hcoset d
        rw [← hsum_eq] at himax
        have hdimax_ne : d imax ≠ 0 := by
          intro h0
          rw [h0, Valuation.map_zero, zero_pow hp.out.ne_zero, zero_mul] at himax
          exact (zero_lt_one.trans hgt1).ne' himax
        have hx2_ne : x₂ ≠ 0 := by
          intro h0
          rw [h0, zero_pow hp.out.ne_zero, sub_self, Valuation.map_zero] at hgt1
          exact not_lt_of_ge (zero_le : (0 : Γ₀) ≤ 1) hgt1
        have himax0 : imax = ⟨0, hp.out.pos⟩ := by
          have hmul : v x₂ ^ p * v t ^ ((⟨0, hp.out.pos⟩ : Fin p) : ℕ) =
              v (d imax) ^ p * v t ^ (imax : ℕ) := by simpa [← hv_eq] using himax
          exact (hcoset ⟨0, hp.out.pos⟩ imax x₂ (d imax) hx2_ne hdimax_ne hmul).symm
        rw [himax0, hd0, Valuation.map_neg, map_one, one_pow, pow_zero, mul_one] at himax
        exact hgt1.ne' himax
    -- Step 2: Now prove `cc j = 0` for EVERY `j ≠ 0` (using `hcc1_zero` so `d 0 = 0`!)
    have hzero_rest : ∀ j : Fin p, j.1 ≠ 0 → cc j = 0 := by
      intro j hj0
      by_cases hj1 : j.1 = 1
      · have hj_eq : j = ⟨1, hp.out.one_lt⟩ := Fin.ext hj1
        rwa [hj_eq]
      · by_contra hcj_ne
        let y : K₀ := (t * cc j)⁻¹
        obtain ⟨x₁, x₂, hx⟩ := hall y
        have hsum_eq := hcartier_rhs y x₁ x₂ hx
        set d : Fin p → K₀ := fun i =>
          if hi : i.1 = p - 1 then (x₁ - cc ⟨0, hp.out.pos⟩ * y) * t⁻¹
          else -(cc ⟨i.1 + 1, by omega⟩ * y)
        let j' : Fin p := ⟨j.1 - 1, by omega⟩
        have hj'_ne : j'.1 ≠ p - 1 := by dsimp only [j']; omega
        have hj'_eq : (⟨j'.1 + 1, by dsimp only [j']; omega⟩ : Fin p) = j :=
          Fin.ext (Nat.sub_add_cancel (by omega))
        have hdj' : d j' = -t⁻¹ := by
          simp only [d, hj'_ne, ↓reduceDIte, hj'_eq, y]
          have : cc j * (t * cc j)⁻¹ = t⁻¹ := by field_simp [ht_ne, hcj_ne]
          rw [this]
        have hvj'_gt1 : 1 < v (d j') ^ p * v t ^ (j' : ℕ) := by
          rw [hdj', Valuation.map_neg, map_inv₀, inv_pow]
          have hpow_lt : v t ^ p < v t ^ (j' : ℕ) := by
            have h1 := zpow_val_lt_w9 v ht0 ht1 (show ((j' : ℕ) : ℤ) < (p : ℤ) by exact_mod_cast j'.2)
            simpa [zpow_natCast, Units.val_pow_eq_pow_val] using h1
          have hpos : 0 < (v t ^ p)⁻¹ := inv_pos.mpr (pow_pos (zero_lt_iff.mpr ht0) p)
          calc (1 : Γ₀) = (v t ^ p)⁻¹ * v t ^ p := (inv_mul_cancel₀ (pow_ne_zero p ht0)).symm
            _ < (v t ^ p)⁻¹ * v t ^ (j' : ℕ) := mul_lt_mul_of_pos_left hpow_lt hpos
        have hv_gt1 : 1 < v (x₂ ^ p - x₂) :=
          hvj'_gt1.trans_le (by rw [hsum_eq]; exact val_cartier_orthogonality_le v p hcoset d j')
        rcases hwp_val x₂ with hlt1 | ⟨_, hv_eq⟩
        · exact not_lt_of_gt hv_gt1 hlt1
        · obtain ⟨imax, himax⟩ := val_cartier_eq_exists_max v p hcoset d
          rw [← hsum_eq] at himax
          have hdimax_ne : d imax ≠ 0 := by
            intro h0
            rw [h0, Valuation.map_zero, zero_pow hp.out.ne_zero, zero_mul] at himax
            exact (zero_lt_one.trans hv_gt1).ne' himax
          have hx2_ne : x₂ ≠ 0 := by
            intro h0
            rw [h0, zero_pow hp.out.ne_zero, sub_self, Valuation.map_zero] at hv_gt1
            exact not_lt_of_ge (zero_le : (0 : Γ₀) ≤ 1) hv_gt1
          have himax0 : imax = ⟨0, hp.out.pos⟩ := by
            have hmul : v x₂ ^ p * v t ^ ((⟨0, hp.out.pos⟩ : Fin p) : ℕ) =
                v (d imax) ^ p * v t ^ (imax : ℕ) := by simpa [← hv_eq] using himax
            exact (hcoset ⟨0, hp.out.pos⟩ imax x₂ (d imax) hx2_ne hdimax_ne hmul).symm
          have hd0 : d ⟨0, hp.out.pos⟩ = 0 := by
            have h0_ne : (0 : ℕ) ≠ p - 1 := by have := hp.out.two_le; omega
            simp only [d, h0_ne, ↓reduceDIte, zero_add, hcc1_zero, zero_mul, neg_zero]
          exact hdimax_ne (by rw [himax0]; exact hd0)
    refine ⟨cc ⟨0, hp.out.pos⟩, ?_⟩
    rw [hcc, Finset.sum_eq_single (⟨0, hp.out.pos⟩ : Fin p)]
    · simp
    · intro j _ hj; rw [hzero_rest j (fun h => hj (Fin.ext h)), zero_pow hp.out.ne_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rintro ⟨c, rfl⟩ y
    exact ⟨c * y, 0, by rw [mul_pow, zero_pow hp.out.ne_zero, sub_self, sub_self, mul_zero]⟩

/-- **Exact Collapse of Pod 1's Cartier-Coupled Inseparable CI (`#65`, $p \ge 3$):**
In any char-`p` (`p ≥ 3`) valued field `(K₀, v, t)` with Cartier orthogonality (`hcoset`),
the coupled complete intersection
$$U_1^p + t V_1^p = \varepsilon W_1^p \;\wedge\; U_2^p + t^2 V_2^p = \varepsilon W_2^p \;\wedge\; W_1 \neq 0 \;\wedge\; W_2 \neq 0$$
is solvable IF AND ONLY IF $\varepsilon \in K_0^p$! Hence it collapses identically across `H`, `K₀`, and `H*`! -/
theorem cartier_coupled_insep_ci_iff_pth_power
    (v : Valuation K₀ Γ₀) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] (hp3 : 3 ≤ p)
    {t : K₀} (ht0 : v t ≠ 0)
    (hcoset : ∀ (i j : Fin p) (a b : K₀), a ≠ 0 → b ≠ 0 →
      v a ^ p * v t ^ (i : ℕ) = v b ^ p * v t ^ (j : ℕ) → i = j)
    (ε : K₀) :
    (∃ U₁ V₁ W₁ U₂ V₂ W₂ : K₀, W₁ ≠ 0 ∧ W₂ ≠ 0 ∧
      U₁ ^ p + t * V₁ ^ p = ε * W₁ ^ p ∧ U₂ ^ p + t ^ 2 * V₂ ^ p = ε * W₂ ^ p) ↔
    (∃ c : K₀, c ^ p = ε) := by
  constructor
  · rintro ⟨U₁, V₁, W₁, U₂, V₂, W₂, hW₁, hW₂, h1, h2⟩
    let a₀ : K₀ := U₁ / W₁
    let a₁ : K₀ := V₁ / W₁
    let b₀ : K₀ := U₂ / W₂
    let b₂ : K₀ := V₂ / W₂
    have heq1 : ε = a₀ ^ p + a₁ ^ p * t := by
      dsimp only [a₀, a₁]
      rw [div_pow, div_pow]
      field_simp [pow_ne_zero p hW₁]
      linear_combination -h1
    have heq2 : ε = b₀ ^ p + b₂ ^ p * t ^ 2 := by
      dsimp only [b₀, b₂]
      rw [div_pow, div_pow]
      field_simp [pow_ne_zero p hW₂]
      linear_combination -h2
    let c : Fin p → K₀ := fun i =>
      if i.1 = 0 then a₀ else if i.1 = 1 then a₁ else 0
    let d : Fin p → K₀ := fun i =>
      if i.1 = 0 then b₀ else if i.1 = 2 then b₂ else 0
    have hc_sum : ∑ i : Fin p, c i ^ p * t ^ (i : ℕ) = ε := by
      rw [heq1]
      have h0 : (⟨0, by omega⟩ : Fin p) ∈ (Finset.univ : Finset (Fin p)) := Finset.mem_univ _
      have h1m : (⟨1, by omega⟩ : Fin p) ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin p)) :=
        Finset.mem_erase.mpr ⟨fun h => Nat.one_ne_zero (congrArg Fin.val h), Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1m]
      have hrest : ∑ i ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin p)).erase (⟨1, by omega⟩ : Fin p),
          c i ^ p * t ^ (i : ℕ) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi1 : i.1 ≠ 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have hi0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
        dsimp only [c]; simp [hi0, hi1, zero_pow hp.out.ne_zero]
      rw [hrest, add_zero]
      simp [c]
    have hd_sum : ∑ i : Fin p, d i ^ p * t ^ (i : ℕ) = ε := by
      rw [heq2]
      have h0 : (⟨0, by omega⟩ : Fin p) ∈ (Finset.univ : Finset (Fin p)) := Finset.mem_univ _
      have h2m : (⟨2, by omega⟩ : Fin p) ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin p)) :=
        Finset.mem_erase.mpr ⟨fun h => (show (2 : ℕ) ≠ 0 by omega) (congrArg Fin.val h), Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h2m]
      have hrest : ∑ i ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin p)).erase (⟨2, by omega⟩ : Fin p),
          d i ^ p * t ^ (i : ℕ) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi2 : i.1 ≠ 2 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have hi0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
        dsimp only [d]; simp [hi0, hi2, zero_pow hp.out.ne_zero]
      rw [hrest, add_zero]
      simp [d]
    have huniq := cartier_unique v p ht0 hcoset (hc_sum.trans hd_sum.symm)
    have ha1_zero : a₁ = 0 := by
      have h := congrFun huniq ⟨1, by omega⟩
      simpa [c, d] using h
    exact ⟨a₀, by rw [heq1, ha1_zero, zero_pow hp.out.ne_zero, zero_mul, add_zero]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, 0, 1, c, 0, 1, one_ne_zero, one_ne_zero,
      by simp [zero_pow hp.out.ne_zero], by simp [zero_pow hp.out.ne_zero]⟩

/-- **Exact Collapse of Pod 1's Shared-Base Coupled Kuhlmann CI (`#65`) on Bounded `d * X₁ ∈ O_v`:**
For any char-`p` valued field `(K₀, v)`, whenever `v c < 1` and
`v c ∉ Γ^p` (`∀ u, v u ^ p ≠ v c`) and `v (d * X₁) ≤ 1`, the first Kuhlmann equation
`Y₁^p - c^(p-1) * Y₁ - 1 = c^p * d * X₁` has **ZERO** solutions `Y₁ ∈ K₀`! -/
theorem shared_base_kuhlmann_ci_bounded_obs
    (v : Valuation K₀ Γ₀) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {c d X₁ : K₀} (hc0 : c ≠ 0) (hc_lt1 : v c < 1)
    (hc_not_pow : ∀ u : K₀, v u ^ p ≠ v c) (hdX : v (d * X₁) ≤ 1) :
    ∀ Y₁ : K₀, Y₁ ^ p - c ^ (p - 1) * Y₁ - 1 ≠ c ^ p * d * X₁ := by
  intro Y₁ hY
  let Z : K₀ := Y₁ / c - c⁻¹
  have hZ : Z ^ p - Z = c⁻¹ + d * X₁ := by
    have h1 : (Y₁ / c) ^ p - Y₁ / c = c⁻¹ ^ p + d * X₁ := by
      rw [div_pow, inv_pow]
      have hcp_ne : c ^ p ≠ 0 := pow_ne_zero p hc0
      have hcm : c ^ (p - 1) * c = c ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
      field_simp [hc0, hcp_ne]
      rw [← hcm] at hY ⊢
      linear_combination c * hY
    dsimp only [Z]
    rw [sub_pow_char]
    calc (Y₁ / c) ^ p - c⁻¹ ^ p - (Y₁ / c - c⁻¹)
        = ((Y₁ / c) ^ p - Y₁ / c) - c⁻¹ ^ p + c⁻¹ := by ring
      _ = (c⁻¹ ^ p + d * X₁) - c⁻¹ ^ p + c⁻¹ := by rw [h1]
      _ = c⁻¹ + d * X₁ := by ring
  have hcinv_gt1 : 1 < v c⁻¹ := by
    rw [map_inv₀]
    exact one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hc0)) |>.mpr hc_lt1
  have hrhs_val : v (c⁻¹ + d * X₁) = v c⁻¹ := by
    have hlt : v (d * X₁) < v c⁻¹ := hdX.trans_lt hcinv_gt1
    rw [v.map_add_of_distinct_val hlt.ne', max_eq_left hlt.le]
  have hZ_gt1 : 1 < v Z := by
    by_contra hle
    push Not at hle
    have hZp : v (Z ^ p) ≤ 1 := by rw [Valuation.map_pow]; exact pow_le_one' hle p
    have hsub : v (Z ^ p - Z) ≤ 1 := (v.map_sub _ _).trans (max_le hZp hle)
    rw [hZ, hrhs_val] at hsub
    exact not_lt_of_ge hsub hcinv_gt1
  have hZ_lt_Zp : v Z < v (Z ^ p) := by
    rw [Valuation.map_pow]
    have h1 : v Z ^ p = v Z * v Z ^ (p - 1) := by rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le]
    rw [h1]
    have hgt1 : 1 < v Z ^ (p - 1) := by
      have hp1 : 0 < p - 1 := by have := hp.out.two_le; omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp1.ne'
      rw [hk, pow_succ]
      calc (1 : Γ₀) = 1 * 1 := (one_mul 1).symm
        _ < 1 * v Z := mul_lt_mul_of_pos_left hZ_gt1 zero_lt_one
        _ ≤ v Z ^ k * v Z := mul_le_mul_of_nonneg_right (one_le_pow₀ hZ_gt1.le) zero_le
    calc v Z = v Z * 1 := (mul_one _).symm
      _ < v Z * v Z ^ (p - 1) := mul_lt_mul_of_pos_left hgt1 (zero_lt_one.trans hZ_gt1)
  have hval_Zp : v (Z ^ p - Z) = v Z ^ p := by
    have hneg : v (-Z) < v (Z ^ p) := by rwa [Valuation.map_neg]
    rw [sub_eq_add_neg, v.map_add_of_distinct_val hneg.ne', max_eq_left hneg.le, Valuation.map_pow]
  rw [hZ, hrhs_val] at hval_Zp
  have hZ_ne : Z ≠ 0 := (Valuation.ne_zero_iff v).mp (zero_lt_one.trans hZ_gt1).ne'
  refine hc_not_pow Z⁻¹ ?_
  rw [map_inv₀, inv_pow, ← hval_Zp, map_inv₀, inv_inv]

/-- **Soundness of Canonical Artin–Schreier Non-Splitting Witness (All $\mathbb{F}_p$-Residue Valued Fields,
Including $H, K_0,$ and Nonstandard $H^*$!):**
In ANY char-`p` valued field `(K, v)` with residue field `𝔽_p`, if there exists `z : K` such that
`c' = c - (z^p - z)` satisfies EITHER `v c' = 1` OR (`1 < v c'` and `v c' ∉ Γ^p`), then `c ∉ ℘(K)`! -/
theorem as_not_mem_wp_sound_canonical_witness
    (v : Valuation K₀ Γ₀) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    (hres : ∀ x : K₀, v x ≤ 1 → ∃ r : ZMod p, v (x - liftZMod K₀ p r) < 1)
    {c : K₀}
    (hwit : ∃ z : K₀, v (c - (z ^ p - z)) = 1 ∨
      (1 < v (c - (z ^ p - z)) ∧ ∀ u : K₀, v u ^ p ≠ v (c - (z ^ p - z)))) :
    ∀ x : K₀, x ^ p - x ≠ c := by
  obtain ⟨z, hz⟩ := hwit
  intro x hx
  let w : K₀ := x - z
  have hw : w ^ p - w = c - (z ^ p - z) := by
    dsimp only [w]; rw [sub_pow_char, ← hx]; ring
  rcases lt_trichotomy (v w) 1 with hlt | heq | hgt
  · have hlt_wp : v (w ^ p - w) < 1 := by
      have hp_lt : v (w ^ p) < 1 := by
        rw [Valuation.map_pow]
        have h1 : v w ^ p = v w * v w ^ (p - 1) := by rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le]
        rw [h1]
        calc v w * v w ^ (p - 1) ≤ v w * 1 := mul_le_mul_of_nonneg_left (pow_le_one' hlt.le _) zero_le
          _ = v w := mul_one _
          _ < 1 := hlt
      exact (v.map_sub _ _).trans_lt (max_lt hp_lt hlt)
    rw [hw] at hlt_wp
    rcases hz with h1 | ⟨hgt1, _⟩
    · exact hlt_wp.ne h1
    · exact not_lt_of_gt hgt1 hlt_wp
  · obtain ⟨r, hr⟩ := hres w heq.le
    have hferm : liftZMod K₀ p r ^ p = liftZMod K₀ p r := by
      rw [← map_pow, ZMod.pow_card]
    have hsp : w ^ p - w = (w - liftZMod K₀ p r) ^ p - (w - liftZMod K₀ p r) := by
      rw [sub_pow_char w (liftZMod K₀ p r), hferm]; ring
    have hlt_wp : v (w ^ p - w) < 1 := by
      rw [hsp]
      have hp_lt : v ((w - liftZMod K₀ p r) ^ p) < 1 := by
        rw [Valuation.map_pow]
        have h1 : v (w - liftZMod K₀ p r) ^ p =
            v (w - liftZMod K₀ p r) * v (w - liftZMod K₀ p r) ^ (p - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le]
        rw [h1]
        calc v (w - liftZMod K₀ p r) * v (w - liftZMod K₀ p r) ^ (p - 1)
            ≤ v (w - liftZMod K₀ p r) * 1 := mul_le_mul_of_nonneg_left (pow_le_one' hr.le _) zero_le
          _ = v (w - liftZMod K₀ p r) := mul_one _
          _ < 1 := hr
      exact (v.map_sub _ _).trans_lt (max_lt hp_lt hr)
    rw [hw] at hlt_wp
    rcases hz with h1 | ⟨hgt1, _⟩
    · exact hlt_wp.ne h1
    · exact not_lt_of_gt hgt1 hlt_wp
  · have hlt_pow : v w < v (w ^ p) := by
      rw [Valuation.map_pow]
      have h1 : v w ^ p = v w * v w ^ (p - 1) := by rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le]
      rw [h1]
      have hgt1 : 1 < v w ^ (p - 1) := by
        have hp1 : 0 < p - 1 := by have := hp.out.two_le; omega
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp1.ne'
        rw [hk, pow_succ]
        calc (1 : Γ₀) = 1 * 1 := (one_mul 1).symm
          _ < 1 * v w := mul_lt_mul_of_pos_left hgt zero_lt_one
          _ ≤ v w ^ k * v w := mul_le_mul_of_nonneg_right (one_le_pow₀ hgt.le) zero_le
      calc v w = v w * 1 := (mul_one _).symm
        _ < v w * v w ^ (p - 1) := mul_lt_mul_of_pos_left hgt1 (zero_lt_one.trans hgt)
    have hv_eq : v (w ^ p - w) = v w ^ p := by
      have hneg : v (-w) < v (w ^ p) := by rwa [Valuation.map_neg]
      rw [sub_eq_add_neg, v.map_add_of_distinct_val hneg.ne', max_eq_left hneg.le, Valuation.map_pow]
    rw [hw] at hv_eq
    have hwp_gt1 : 1 < v (c - (z ^ p - z)) := hgt.trans (by rw [hv_eq, ← Valuation.map_pow]; exact hlt_pow)
    rcases hz with h1 | ⟨_, hnotpow⟩
    · exact hwp_gt1.ne' h1
    · exact hnotpow w hv_eq.symm

/-- **Exact $\exists_2$ Canonical Witness Characterization of $c \notin \wp(K)$ on Discrete
$\mathbb{F}_p$-Residue Henselian Fields (Simultaneously $H = \mathbb{F}_p(t)^h$ and $K_0 = \mathbb{F}_p((t))$,
hence transferring to $H^*$ by elementary equivalence $H \equiv H^*$!):**
Over any char-`p` Henselian discrete valued field `(K₀, v, t)` with residue field `𝔽_p`:
$$c \notin \wp(K_0) \;\Longleftrightarrow\; \exists z \in K_0,\; \Bigl(v(c - \wp(z)) = 1 \;\vee\;
  \bigl(1 < v(c - \wp(z)) \;\wedge\; \exists r \in \{1, \dots, p-1\},\; \exists u \in K_0,\;
  v(c - \wp(z)) = v(t^{-r} u^p)\bigr)\Bigr).$$ -/
theorem as_not_mem_wp_iff_canonical_witness
    (v : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ k : ℤ, v c = ((Units.mk0 (v t) ht0) ^ k : ValGroup Γ₀))
    (hres : ∀ x : K₀, v x ≤ 1 → ∃ r : ZMod p, v (x - liftZMod K₀ p r) < 1)
    (c : K₀) :
    (∀ x : K₀, x ^ p - x ≠ c) ↔
      ∃ z : K₀, v (c - (z ^ p - z)) = 1 ∨
        (1 < v (c - (z ^ p - z)) ∧
          ∃ (r : Fin p) (u : K₀), r.1 ≠ 0 ∧ v (c - (z ^ p - z)) = v ((t ^ (r : ℕ))⁻¹ * u ^ p)) := by
  have ht_ne : t ≠ 0 := (Valuation.ne_zero_iff v).mp ht0
  constructor
  · intro hnot
    -- Strong induction on pole height `n : ℕ` (where `v c = v t ^ (-n)` or `v c ≤ 1`)!
    suffices hrec : ∀ (n : ℕ) (a : K₀),
        (∀ x : K₀, x ^ p - x ≠ a) →
        v a ≤ (((Units.mk0 (v t) ht0) ^ (-(n : ℤ)) : ValGroup Γ₀) : Γ₀) →
        ∃ z : K₀, v (a - (z ^ p - z)) = 1 ∨
          (1 < v (a - (z ^ p - z)) ∧
            ∃ (r : Fin p) (u : K₀), r.1 ≠ 0 ∧ v (a - (z ^ p - z)) = v ((t ^ (r : ℕ))⁻¹ * u ^ p)) by
      by_cases hc0 : c = 0
      · exact absurd (by simp [hc0, zero_pow hp.out.ne_zero]) (hnot 0)
      · obtain ⟨k, hk⟩ := hgen c hc0
        refine hrec (-k).toNat c hnot ?_
        rw [hk]
        exact zpow_val_le_w9 v ht0 ht1 (by omega)
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a ha_not hva_le
      rcases lt_trichotomy (v a) 1 with hlt1 | heq1 | hgt1
      · -- `v a < 1` => `a ∈ ℘(K₀)` by Hensel, contradicting `ha_not`!
        have hclose : v (a - 0) < 1 := by simpa using hlt1
        obtain ⟨x, hx⟩ := (henselian_artin_schreier_ball_invariance v p hclose).mpr
          ⟨0, by simp [zero_pow hp.out.ne_zero]⟩
        exact absurd hx (ha_not x)
      · exact ⟨0, Or.inl (by simpa [zero_pow hp.out.ne_zero] using heq1)⟩
      · have ha0 : a ≠ 0 := (Valuation.ne_zero_iff v).mp (zero_lt_one.trans hgt1).ne'
        obtain ⟨k, hk⟩ := hgen a ha0
        have hk_neg : k < 0 := by
          by_contra hge; push Not at hge
          have hle1 : v a ≤ 1 := by
            rw [hk]; simpa using zpow_val_le_w9 v ht0 ht1 hge
          exact not_lt_of_ge hle1 hgt1
        let m : ℕ := (-k).toNat
        have hm_pos : 0 < m := by dsimp only [m]; omega
        have hk_eq : k = -(m : ℤ) := by dsimp only [m]; omega
        have hm_le_n : m ≤ n := by
          by_contra hgt; push Not at hgt
          have hlt_v : (((Units.mk0 (v t) ht0) ^ (-(n : ℤ)) : ValGroup Γ₀) : Γ₀) < v a := by
            rw [hk, hk_eq]; exact zpow_val_lt_w9 v ht0 ht1 (by omega)
          exact not_lt_of_ge hva_le hlt_v
        by_cases hdvd : p ∣ m
        · -- Reduce the leading pole by subtracting `℘(c_r * t^(-q))`!
          obtain ⟨q, hq⟩ := hdvd
          have hq_pos : 0 < q := by nlinarith [hp.out.pos]
          have hq_lt_m : q < m := by nlinarith [hp.out.one_lt]
          have hva_tm : v (a * t ^ m) = 1 := by
            rw [Valuation.map_mul, hk, hk_eq, val_pow_t_eq_zpow v ht0 m]
            have h1 : ((Units.mk0 (v t) ht0) ^ (-(m : ℤ)) : ValGroup Γ₀) *
                (Units.mk0 (v t) ht0) ^ (m : ℤ) = 1 := by rw [← zpow_add, neg_add_cancel, zpow_zero]
            exact_mod_cast h1
          obtain ⟨r, hr⟩ := hres (a * t ^ m) hva_tm.le
          have hferm : liftZMod K₀ p r ^ p = liftZMod K₀ p r := by
            rw [← map_pow, ZMod.pow_card]
          let z₀ : K₀ := liftZMod K₀ p r * (t ^ q)⁻¹
          let a' : K₀ := a - (z₀ ^ p - z₀)
          have ha'_not : ∀ x : K₀, x ^ p - x ≠ a' := by
            intro x hx
            apply ha_not (x + z₀)
            rw [add_pow_char]
            dsimp only [a'] at hx
            linear_combination hx
          -- Show `v a' ≤ v t ^ (-(m - 1))`!
          have hv_sub_lt : v (a - z₀ ^ p) < v a := by
            have hzp : z₀ ^ p = liftZMod K₀ p r * (t ^ m)⁻¹ := by
              dsimp only [z₀]; rw [mul_pow, hferm, inv_pow, ← pow_mul, mul_comm q p, ← hq]
            rw [hzp]
            have hfac : a - liftZMod K₀ p r * (t ^ m)⁻¹ = (a * t ^ m - liftZMod K₀ p r) * (t ^ m)⁻¹ := by
              field_simp [pow_ne_zero m ht_ne]
            rw [hfac, Valuation.map_mul, map_inv₀, val_pow_t_eq_zpow v ht0 m]
            have h1 : v a = (((Units.mk0 (v t) ht0) ^ (m : ℤ) : ValGroup Γ₀) : Γ₀)⁻¹ := by
              rw [hk, hk_eq]
              have : ((Units.mk0 (v t) ht0) ^ (-(m : ℤ)) : ValGroup Γ₀) =
                  ((Units.mk0 (v t) ht0) ^ (m : ℤ))⁻¹ := by rw [zpow_neg]
              simp [zpow_natCast, Units.val_pow_eq_pow_val]
            rw [h1]
            have hpos : 0 < ((((Units.mk0 (v t) ht0) ^ (m : ℤ) : ValGroup Γ₀) : Γ₀)⁻¹) :=
              inv_pos.mpr (zero_lt_iff.mpr ((Units.mk0 (v t) ht0) ^ (m : ℤ)).ne_zero)
            simpa using mul_lt_mul_of_pos_right hr hpos
          have hvz0_lt : v z₀ < v a := by
            dsimp only [z₀]
            rw [Valuation.map_mul, map_inv₀, val_pow_t_eq_zpow v ht0 q, hk, hk_eq]
            have hr_le : v (liftZMod K₀ p r) ≤ 1 := by
              by_cases hr0 : r = 0
              · subst hr0; simp [liftZMod]
              · exact (val_liftZMod_eq_one_of_ne_zero v p hr0).le
            have hq_inv : ((((Units.mk0 (v t) ht0) ^ (q : ℤ) : ValGroup Γ₀) : Γ₀)⁻¹) =
                (((Units.mk0 (v t) ht0) ^ (-(q : ℤ)) : ValGroup Γ₀) : Γ₀) := by
              have : ((Units.mk0 (v t) ht0) ^ (q : ℤ) : ValGroup Γ₀)⁻¹ =
                  (Units.mk0 (v t) ht0) ^ (-(q : ℤ)) := by rw [zpow_neg]
              exact_mod_cast this
            rw [hq_inv]
            calc v (liftZMod K₀ p r) * (((Units.mk0 (v t) ht0) ^ (-(q : ℤ)) : ValGroup Γ₀) : Γ₀)
                ≤ 1 * (((Units.mk0 (v t) ht0) ^ (-(q : ℤ)) : ValGroup Γ₀) : Γ₀) :=
                  mul_le_mul_of_nonneg_right hr_le zero_le
              _ = (((Units.mk0 (v t) ht0) ^ (-(q : ℤ)) : ValGroup Γ₀) : Γ₀) := one_mul _
              _ < (((Units.mk0 (v t) ht0) ^ (-(m : ℤ)) : ValGroup Γ₀) : Γ₀) :=
                zpow_val_lt_w9 v ht0 ht1 (by omega)
          have hva'_lt : v a' < v a := by
            have hsp : a' = (a - z₀ ^ p) + z₀ := by dsimp only [a']; ring
            rw [hsp]
            exact (v.map_add _ _).trans_lt (max_lt hv_sub_lt hvz0_lt)
          have hva'_le : v a' ≤ (((Units.mk0 (v t) ht0) ^ (-((m - 1 : ℕ) : ℤ)) : ValGroup Γ₀) : Γ₀) := by
            by_cases ha'0 : a' = 0
            · rw [ha'0, Valuation.map_zero]; exact zero_le
            · obtain ⟨k', hk'⟩ := hgen a' ha'0
              have hk'_gt : -(m : ℤ) < k' := by
                by_contra hle; push Not at hle
                have hge : v a ≤ v a' := by rw [hk, hk_eq, hk']; exact zpow_val_le_w9 v ht0 ht1 hle
                exact not_lt_of_ge hge hva'_lt
              rw [hk']
              exact zpow_val_le_w9 v ht0 ht1 (by omega)
          obtain ⟨z₁, hz₁⟩ := ih (m - 1) (by omega) a' ha'_not hva'_le
          refine ⟨z₀ + z₁, ?_⟩
          have heq_sub : a - ((z₀ + z₁) ^ p - (z₀ + z₁)) = a' - (z₁ ^ p - z₁) := by
            rw [add_pow_char]; dsimp only [a']; ring
          rwa [heq_sub]
        · -- `¬ p ∣ m`: `z = 0` already witnesses `v a = v (t^(-r) * (t^(-q))^p)` with `r = m % p ≠ 0`!
          refine ⟨0, Or.inr ⟨by simpa [zero_pow hp.out.ne_zero] using hgt1, ?_⟩⟩
          let r : Fin p := ⟨m % p, Nat.mod_lt m hp.out.pos⟩
          have hr0 : r.1 ≠ 0 := fun h0 => hdvd (Nat.dvd_of_mod_eq_zero h0)
          let q : ℕ := m / p
          refine ⟨r, (t ^ q)⁻¹, hr0, ?_⟩
          have hm_split : m = r.1 + p * q := by
            dsimp only [r, q]; linarith [Nat.div_add_mod m p]
          simp only [zero_pow hp.out.ne_zero, sub_zero, Valuation.map_mul, map_inv₀,
            Valuation.map_pow, inv_pow, ← pow_mul]
          rw [hk, hk_eq]
          have hrhs : (v t ^ (r : ℕ))⁻¹ * (v t ^ (q * p))⁻¹ =
              (((Units.mk0 (v t) ht0) ^ (-(m : ℤ)) : ValGroup Γ₀) : Γ₀) := by
            rw [← mul_inv, ← pow_add, mul_comm q p, ← hm_split]
            have h1 : ((Units.mk0 (v t) ht0) ^ (m : ℤ) : ValGroup Γ₀)⁻¹ =
                (Units.mk0 (v t) ht0) ^ (-(m : ℤ)) := by rw [zpow_neg]
            simp [zpow_natCast, Units.val_pow_eq_pow_val]
          exact hrhs.symm
  · rintro ⟨z, hz⟩
    refine as_not_mem_wp_sound_canonical_witness v p hres ⟨z, ?_⟩
    rcases hz with h1 | ⟨hgt1, r, u, hr0, hveq⟩
    · exact Or.inl h1
    · refine Or.inr ⟨hgt1, fun w hw => ?_⟩
      -- `v w ^ p = v (t^(-r) * u^p)` forces `p ∣ r`, contradicting `0 < r < p`!
      have hu_ne : u ≠ 0 := by
        intro h0
        rw [h0, zero_pow hp.out.ne_zero, mul_zero, Valuation.map_zero] at hveq
        exact (zero_lt_one.trans hgt1).ne' hveq
      have hdiv : v (w / u) ^ p = (((Units.mk0 (v t) ht0) ^ (-((r : ℕ) : ℤ)) : ValGroup Γ₀) : Γ₀) := by
        rw [map_div₀, div_pow, hw, hveq, Valuation.map_mul, map_inv₀, Valuation.map_pow,
          Valuation.map_pow, mul_div_cancel_right₀ _ (pow_ne_zero p ((Valuation.ne_zero_iff v).mpr hu_ne))]
        have h1 : ((Units.mk0 (v t) ht0) ^ ((r : ℕ) : ℤ) : ValGroup Γ₀)⁻¹ =
            (Units.mk0 (v t) ht0) ^ (-((r : ℕ) : ℤ)) := by rw [zpow_neg]
        simp [zpow_natCast, Units.val_pow_eq_pow_val]
      have hdvdZ : (p : ℤ) ∣ (-((r : ℕ) : ℤ)) := prime_dvd_of_zpow_eq_pow_prime v p ht0 ht1 hgen hdiv
      have hdvdN : p ∣ r.1 := by exact_mod_cast (dvd_neg.mp hdvdZ)
      exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hr0) r.2 hdvdN

/-- **Kuhlmann Defect Chasm (Exact Dual of Ambient `H*` Unwinding):**
In ANY valued field `(E, w)` with `p`-divisible value group (`∀ a ≠ 0, ∃ u, w u ^ p = w a`),
NO element `c ∈ E` whose entire Artin–Schreier coset `c + ℘(E)` has valuation `> 1` (such as
Kuhlmann's constant-coefficient defect element `a = ε⁻¹` over `K₀(ε^{1/p^∞})`) admits a canonical
AS non-splitting witness! Contrast with `as_not_mem_wp_iff_canonical_witness` in `H, K₀, H*`. -/
theorem kuhlmann_defect_no_canonical_witness
    {E : Type*} [Field E] {ΓE : Type*} [LinearOrderedCommGroupWithZero ΓE]
    (w : Valuation E ΓE) (p : ℕ)
    (hpdiv : ∀ a : E, a ≠ 0 → ∃ u : E, w u ^ p = w a)
    {c : E} (hkuhl : ∀ z : E, 1 < w (c - (z ^ p - z))) :
    ¬ ∃ z : E, w (c - (z ^ p - z)) = 1 ∨
      (1 < w (c - (z ^ p - z)) ∧ ∀ u : E, w u ^ p ≠ w (c - (z ^ p - z))) := by
  rintro ⟨z, hz1 | ⟨hgt, hnotpow⟩⟩
  · exact (hkuhl z).ne' hz1
  · have hne : c - (z ^ p - z) ≠ 0 := (Valuation.ne_zero_iff w).mp (zero_lt_one.trans hgt).ne'
    obtain ⟨u, hu⟩ := hpdiv _ hne
    exact hnotpow u hu

end DefectCINonKrasnerAndCollapse

/-! ## Section 2: Target 2B.1 — Pro-Solvable Non-Solvable Galois Transfer Bridge (`A₅`) -/

section ProSolvableGaloisTransfer

/-- **Galois Fixed-Field Embedding ↔ Conjugate Subgroup Inclusion:**
For any finite Galois extension `E / F` and subgroups `M, D ≤ Gal(E / F)`, the fixed field `E^M`
embeds `F`-linearly into `E^D` IF AND ONLY IF `D` is contained in a conjugate `g M g⁻¹` of `M`. -/
theorem galois_fixedField_embeds_iff_conj_le
    {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    (M D : Subgroup (E ≃ₐ[F] E)) :
    Nonempty (IntermediateField.fixedField M →ₐ[F] IntermediateField.fixedField D) ↔
      ∃ g : E ≃ₐ[F] E, D ≤ Subgroup.map (MulAut.conj g).toMonoidHom M := by
  constructor
  · rintro ⟨φ⟩
    let ψ : IntermediateField.fixedField M →ₐ[F] E := (IntermediateField.fixedField D).val.comp φ
    let g : E ≃ₐ[F] E :=
      AlgEquiv.ofBijective (ψ.liftNormal E) (AlgHom.normal_bijective F E E _)
    refine ⟨g, fun d hd => ?_⟩
    have hconj_mem : g⁻¹ * d * g ∈ M := by
      rw [← IntermediateField.fixingSubgroup_fixedField (F := F) (E := E) M]
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have hgx : g x = (φ ⟨x, hx⟩ : E) := by
        simpa [g, ψ] using ψ.liftNormal_commutes E ⟨x, hx⟩
      have hdgx : d (g x) = g x := by
        rw [hgx]
        exact (φ ⟨x, hx⟩).2 ⟨d, hd⟩
      show g⁻¹ (d (g x)) = x
      rw [hdgx]
      exact g.symm_apply_apply x
    refine ⟨g⁻¹ * d * g, hconj_mem, ?_⟩
    simp [MulAut.conj_apply, mul_assoc]
  · rintro ⟨g, hD⟩
    have hmem : ∀ x : IntermediateField.fixedField M, g x.1 ∈ IntermediateField.fixedField D := by
      intro x
      rw [IntermediateField.mem_fixedField_iff]
      intro d hd
      rcases hD hd with ⟨m, hm, rfl⟩
      have hmx : m x.1 = x.1 := x.2 ⟨m, hm⟩
      change (g * m * g⁻¹) (g x.1) = g x.1
      simp [AlgEquiv.mul_apply, hmx]
    refine ⟨{
      toFun := fun x => ⟨g x.1, hmem x⟩
      map_one' := Subtype.ext (map_one g)
      map_mul' := fun x y => Subtype.ext (map_mul g x.1 y.1)
      map_zero' := Subtype.ext (map_zero g)
      map_add' := fun x y => Subtype.ext (map_add g x.1 y.1)
      commutes' := fun a => Subtype.ext (g.commutes a)
    }⟩

/-- **Primitive Minimal-Polynomial Splitting ↔ Conjugate Subgroup Inclusion:**
If `α ∈ E` is a primitive element for `E^M` over `F`, then `minpoly F α` has a root in `E^D`
IF AND ONLY IF `D ≤ g M g⁻¹` for some `g ∈ Gal(E / F)`. -/
theorem galois_minpoly_hasRoot_iff_conj_le
    {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    (M D : Subgroup (E ≃ₐ[F] E)) (α : E)
    (hprim : IntermediateField.adjoin F ({α} : Set E) = IntermediateField.fixedField M) :
    (∃ r : IntermediateField.fixedField D, Polynomial.aeval r (minpoly F α) = 0) ↔
      ∃ g : E ≃ₐ[F] E, D ≤ Subgroup.map (MulAut.conj g).toMonoidHom M := by
  rw [← galois_fixedField_embeds_iff_conj_le M D]
  constructor
  · rintro ⟨r, hr⟩
    have hint : IsIntegral F α := Algebra.IsIntegral.isIntegral α
    let pb : PowerBasis F (IntermediateField.adjoin F ({α} : Set E)) :=
      IntermediateField.adjoin.powerBasis hint
    have hmin : minpoly F pb.gen = minpoly F α := by
      have hgen : (IntermediateField.adjoin F ({α} : Set E)).val pb.gen = α := by
        simp [pb]
      have h := minpoly.algHom_eq (IntermediateField.adjoin F ({α} : Set E)).val
        (IntermediateField.adjoin F ({α} : Set E)).val.injective pb.gen
      rw [hgen] at h
      exact h.symm
    let φ₁ : IntermediateField.adjoin F ({α} : Set E) →ₐ[F] IntermediateField.fixedField D :=
      pb.lift r (hmin.symm ▸ hr)
    exact ⟨φ₁.comp (IntermediateField.equivOfEq hprim).symm.toAlgHom⟩
  · rintro ⟨φ⟩
    have hα : α ∈ IntermediateField.fixedField M :=
      hprim ▸ IntermediateField.mem_adjoin_simple_self F α
    refine ⟨φ ⟨α, hα⟩, ?_⟩
    have hzero : Polynomial.aeval (⟨α, hα⟩ : IntermediateField.fixedField M) (minpoly F α) = 0 := by
      apply (IntermediateField.fixedField M).val.injective
      change (IntermediateField.fixedField M).val
          (Polynomial.aeval (⟨α, hα⟩ : IntermediateField.fixedField M) (minpoly F α)) =
        (IntermediateField.fixedField M).val 0
      rw [map_zero, ← Polynomial.aeval_algHom_apply]
      exact minpoly.aeval F α
    rw [Polynomial.aeval_algHom_apply, hzero, map_zero]

/-- **Ramification-Filtration Solvability Criterion (`1 ◁ P ◁ I ◁ G`):**
Any finite group `G` admitting a normal tower `P ≤ I ≤ G` with wild inertia `P` a `p`-group,
tame inertia `I / P` solvable, and residue Galois quotient `G / I` solvable is itself solvable! -/
theorem solvable_of_normal_tower_pgroup
    {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    (I P : Subgroup G) [I.Normal] [P.Normal] (hPI : P ≤ I)
    (hP : IsPGroup p P)
    (hIP : Group.IsSolvable (I ⧸ P.subgroupOf I))
    (hGI : Group.IsSolvable (G ⧸ I)) :
    Group.IsSolvable G := by
  have : Group.IsNilpotent P := hP.isNilpotent
  have : Group.IsSolvable P := inferInstance
  have : Group.IsSolvable (P.subgroupOf I) :=
    Group.isSolvable_of_isSolvable_injective
      (f := (Subgroup.subgroupOfEquivOfLe hPI).toMonoidHom)
      (Subgroup.subgroupOfEquivOfLe hPI).injective
  have : Group.IsSolvable I :=
    Group.isSolvable_of_subgroup_quotient (P.subgroupOf I)
  exact Group.isSolvable_of_subgroup_quotient I

/-- Every finite Galois extension of a finite field (in particular `𝔽_p = ZMod p`) has cyclic,
hence solvable, Galois group! -/
theorem finiteField_galois_isSolvable
    {k L : Type*} [Field k] [Finite k] [Field L] [Algebra k L] [FiniteDimensional k L] :
    Group.IsSolvable (L ≃ₐ[k] L) := by
  have : Finite L := Module.finite_of_finite k
  have : IsCyclic (L ≃ₐ[k] L) := inferInstance
  rcases IsCyclic.exists_generator (α := L ≃ₐ[k] L) with ⟨g, hg⟩
  apply Group.isSolvable_of_comm
  intro a b
  rcases hg a with ⟨m, rfl⟩
  rcases hg b with ⟨n, rfl⟩
  rw [← zpow_add, add_comm, zpow_add]

/-- A field `F` is **pro-solvable** (`Gal(F^sep / F)` pro-solvable) iff every finite Galois
extension `L / F` has a solvable Galois group `L ≃ₐ[F] L`. -/
def IsProSolvableField (F : Type u) [Field F] : Prop :=
  ∀ (L : Type u) [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L],
    Group.IsSolvable (L ≃ₐ[F] L)

/-- Every finite field `k` is pro-solvable (`IsProSolvableField k`). -/
theorem isProSolvableField_of_finite (k : Type u) [Field k] [Finite k] :
    IsProSolvableField k :=
  fun L _ _ _ _ => finiteField_galois_isSolvable (k := k) (L := L)

/-- **Henselian Ramification-Tower Criterion for Pro-Solvability:**
If every finite Galois extension `L / F` admits a ramification filtration `P ◁ I ◁ Gal(L / F)`
with wild `p`-group `P`, solvable tame quotient `I / P`, and solvable residue Galois quotient
`Gal(L / F) / I` (satisfied by `K₀ = 𝔽_p((t))`, `H = 𝔽_p(t)^h`, and `H*`), then `F` is pro-solvable! -/
theorem isProSolvableField_of_ramification_tower (F : Type u) [Field F] (p : ℕ) [Fact p.Prime]
    (hram : ∀ (L : Type u) [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L],
      ∃ (I P : Subgroup (L ≃ₐ[F] L)) (_ : I.Normal) (_ : P.Normal),
        P ≤ I ∧ IsPGroup p P ∧
        Group.IsSolvable (I ⧸ P.subgroupOf I) ∧
        Group.IsSolvable ((L ≃ₐ[F] L) ⧸ I)) :
    IsProSolvableField F := by
  intro L _ _ _ _
  obtain ⟨I, P, hIn, hPn, hPI, hP, hIP, hGI⟩ := hram L
  exact solvable_of_normal_tower_pgroup p I P hPI hP hIP hGI

/-- **Coset Fixed-Point Equivalence:**
A subgroup `D ≤ G` lies in a conjugate `g M g⁻¹` IF AND ONLY IF `D` fixes the left coset
`g M ∈ G ⧸ M` (i.e., the quotient cover `X / M` has a rational point over a fiber with
decomposition group `D`). -/
theorem conj_le_iff_exists_fixed_coset {G : Type*} [Group G] (M D : Subgroup G) :
    (∃ g : G, D ≤ Subgroup.map (MulAut.conj g).toMonoidHom M) ↔
      ∃ c : G ⧸ M, ∀ d ∈ D, d • c = c := by
  constructor
  · rintro ⟨g, hD⟩
    refine ⟨(g : G ⧸ M), fun d hd => ?_⟩
    rcases hD hd with ⟨m, hm, hgm⟩
    have hd_eq : d = g * m * g⁻¹ := hgm.symm
    change ((d * g : G) : G ⧸ M) = (g : G ⧸ M)
    rw [QuotientGroup.eq]
    have hcalc : (d * g)⁻¹ * g = m⁻¹ := by rw [hd_eq]; group
    rw [hcalc]
    exact M.inv_mem hm
  · rintro ⟨c, hc⟩
    induction c using QuotientGroup.induction_on with
    | H g =>
      refine ⟨g, fun d hd => ?_⟩
      have hfix := hc d hd
      change ((d * g : G) : G ⧸ M) = (g : G ⧸ M) at hfix
      rw [QuotientGroup.eq] at hfix
      have hmem : g⁻¹ * d * g ∈ M := by
        have h1 := M.inv_mem hfix
        have hcalc : ((d * g)⁻¹ * g)⁻¹ = g⁻¹ * d * g := by group
        rwa [hcalc] at h1
      exact ⟨g⁻¹ * d * g, hmem, by simp [MulAut.conj_apply, mul_assoc]⟩

/-- **Master Pro-Solvable Non-Solvable Galois Cover Disjunction Transfer Theorem:**
Let `G` be a finite group and `M : Fin k → Subgroup G` a finite family of proper subgroups
(`∀ i, M i ≠ ⊤`) covering EVERY solvable subgroup of `G` up to conjugacy. Then:
1. **No Generic Single-Branch Section:** For ANY generic Galois `G`-extension `E / K_gen` with
   `e : G ≃* (E ≃ₐ[K_gen] E)`, NO branch `M i` admits an embedding `E^{e(M i)} →ₐ[K_gen] K_gen`
   (equivalently, NO primitive minimal polynomial `minpoly K_gen α_i` has a root in `K_gen`).
2. **Simultaneous Unconditional Fiber Disjunction in BOTH `K₀` and `H*`:** For ANY pro-solvable
   field `F` (`IsProSolvableField F`, applying identically to `K₀ = 𝔽_p((t))` and `H*`!) and
   ANY finite Galois specialization fiber `L / F` with decomposition embedding `ρ : Gal(L/F) ↪ G`:
   there exists a branch `i : Fin k` such that `ρ.range` fixes a coset in `G ⧸ M i` (equivalently
   `ρ.range ≤ g (M i) g⁻¹`, i.e., the quotient cover `X / M_i` splits over `F` at that fiber!). -/
theorem proSolvable_galois_disj_transfer
    {G : Type*} [Group G] {k : ℕ} (M : Fin k → Subgroup G)
    (hproper : ∀ i : Fin k, M i ≠ ⊤)
    (hcover : ∀ S : Subgroup G, Group.IsSolvable S →
      ∃ i : Fin k, ∃ g : G, S ≤ Subgroup.map (MulAut.conj g).toMonoidHom (M i)) :
    -- (1) No generic single-branch section over any Galois `G`-extension `E / K_gen`:
    (∀ {K_gen E : Type*} [Field K_gen] [Field E] [Algebra K_gen E]
      [FiniteDimensional K_gen E] [IsGalois K_gen E]
      (e : G ≃* (E ≃ₐ[K_gen] E)) (i : Fin k),
      IsEmpty (IntermediateField.fixedField (Subgroup.map e.toMonoidHom (M i)) →ₐ[K_gen]
        IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[K_gen] E)))) ∧
    -- (2) Simultaneous unconditional transfer to EVERY pro-solvable field `F` (both `K₀` and `H*`!):
    (∀ {F : Type u} [Field F], IsProSolvableField F →
      ∀ (L : Type u) [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
        (ρ : (L ≃ₐ[F] L) →* G),
      ∃ i : Fin k,
        (∃ g : G, ρ.range ≤ Subgroup.map (MulAut.conj g).toMonoidHom (M i)) ∧
        (∃ c : G ⧸ M i, ∀ σ : L ≃ₐ[F] L, ρ σ • c = c)) := by
  refine ⟨?_, ?_⟩
  · intro K_gen E _ _ _ _ _ e i
    refine ⟨fun φ => ?_⟩
    obtain ⟨g, htop⟩ := (galois_fixedField_embeds_iff_conj_le
      (Subgroup.map e.toMonoidHom (M i)) ⊤).mp ⟨φ⟩
    apply hproper i
    rw [eq_top_iff]
    intro x _
    have hmem : g * e x * g⁻¹ ∈ Subgroup.map (MulAut.conj g).toMonoidHom (Subgroup.map e.toMonoidHom (M i)) :=
      htop (show g * e x * g⁻¹ ∈ (⊤ : Subgroup (E ≃ₐ[K_gen] E)) from trivial)
    rcases hmem with ⟨z, ⟨m, hm, rfl⟩, hconj⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hconj
    have heq : e m = e x := mul_left_cancel (mul_right_cancel hconj)
    rw [← e.injective heq]
    exact hm
  · intro F _ hpro L _ _ _ _ ρ
    have : Group.IsSolvable (L ≃ₐ[F] L) := hpro L
    have : Group.IsSolvable ρ.range :=
      Group.isSolvable_of_surjective (f := ρ.rangeRestrict) ρ.rangeRestrict_surjective
    obtain ⟨i, g, hle⟩ := hcover ρ.range inferInstance
    obtain ⟨c, hc⟩ := (conj_le_iff_exists_fixed_coset (M i) ρ.range).mp ⟨g, hle⟩
    exact ⟨i, ⟨g, hle⟩, ⟨c, fun σ => hc (ρ σ) ⟨σ, rfl⟩⟩⟩

/-- **Headline Target 2B.1 — Lean-Verified $A_5$ Pro-Solvable 3-Branch Disjunction Transfer Bridge
(Closing Wave 8's Paper-Level $A_5$ Bridge 100% Inside Lean, ZERO `native_decide`):**
Instantiates `proSolvable_galois_disj_transfer` on `G = alternatingGroup (Fin 5)` with the three
maximal subgroups `(A5_M1 ≅ A₄ [index 5], A5_M2 ≅ D₁₀ [index 6], A5_M3 ≅ S₃ [index 10])` from
`W8Sigma3WildDefect`:
1. No single branch `M_i` (`i ∈ Fin 3`) has a generic section over ANY Galois `A₅`-extension `E / K_gen`;
2. Over EVERY pro-solvable field `F` (simultaneously `K₀ = 𝔽_p((t))` AND `H*`!), EVERY finite
   Galois fiber `L / F` with decomposition homomorphism `ρ : Gal(L / F) →* A₅` splits in at
   least one of the 3 quotient covers `A₅ ⧸ M_i`! -/
theorem A5_proSolvable_three_branch_disj_transfer :
    let M : Fin 3 → Subgroup (alternatingGroup (Fin 5)) := ![A5_M1, A5_M2, A5_M3]
    (∀ {K_gen E : Type*} [Field K_gen] [Field E] [Algebra K_gen E]
      [FiniteDimensional K_gen E] [IsGalois K_gen E]
      (e : alternatingGroup (Fin 5) ≃* (E ≃ₐ[K_gen] E)) (i : Fin 3),
      IsEmpty (IntermediateField.fixedField (Subgroup.map e.toMonoidHom (M i)) →ₐ[K_gen]
        IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[K_gen] E)))) ∧
    (∀ {F : Type u} [Field F], IsProSolvableField F →
      ∀ (L : Type u) [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
        (ρ : (L ≃ₐ[F] L) →* alternatingGroup (Fin 5)),
      ∃ i : Fin 3,
        (∃ g : alternatingGroup (Fin 5), ρ.range ≤ Subgroup.map (MulAut.conj g).toMonoidHom (M i)) ∧
        (∃ c : alternatingGroup (Fin 5) ⧸ M i, ∀ σ : L ≃ₐ[F] L, ρ σ • c = c)) := by
  intro M
  refine proSolvable_galois_disj_transfer M ?_ ?_
  · intro i
    fin_cases i
    · exact A5_every_proper_subgroup_in_three_maximals.1.1
    · exact A5_every_proper_subgroup_in_three_maximals.1.2.1
    · exact A5_every_proper_subgroup_in_three_maximals.1.2.2
  · intro S hS
    have := hS
    obtain ⟨g, h1 | h2 | h3⟩ := A5_every_solvable_subgroup_in_three_maximals S
    · exact ⟨0, g, h1⟩
    · exact ⟨1, g, h2⟩
    · exact ⟨2, g, h3⟩

end ProSolvableGaloisTransfer

/-! ## Section 3: Target 2B.2 — General Rational-Function Mixed-Rank Katz–Gabber `(W-Disj)`
Global Transfer (Arbitrary Pole Clusters & Non-Split Irreducible Denominators) -/

section GeneralRationalWildDisjTransfer

variable {K₀ : Type u} [Field K₀] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]

/-- **Exact Polynomial Taylor Division by a Unit-Constant Denominator mod $X^{d+1}$:**
For any field `K`, polynomials `P Qt : Polynomial K` with `Qt.coeff 0 ≠ 0`, and any `d : ℕ`,
there exist coefficients `h : Fin (d + 1) → K` and a quotient polynomial `S : Polynomial K`
such that `P = (∑ j, C (h j) * X^j) * Qt + X^(d + 1) * S`. -/
theorem poly_taylor_unit_div_mod_X_pow {K : Type*} [Field K]
    (P Qt : Polynomial K) (hQt0 : Qt.coeff 0 ≠ 0) (d : ℕ) :
    ∃ (h : Fin (d + 1) → K) (S : Polynomial K),
      P = (∑ j : Fin (d + 1), Polynomial.C (h j) * Polynomial.X ^ (j : ℕ)) * Qt +
        Polynomial.X ^ (d + 1) * S := by
  induction d generalizing P with
  | zero =>
    let h0 : K := P.coeff 0 * (Qt.coeff 0)⁻¹
    have hcoeff0 : (P - Polynomial.C h0 * Qt).coeff 0 = 0 := by
      simp [h0, mul_assoc, inv_mul_cancel₀ hQt0]
    obtain ⟨S, hS⟩ := Polynomial.X_dvd_iff.mpr hcoeff0
    refine ⟨fun _ => h0, S, ?_⟩
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, mul_one]
    linear_combination hS
  | succ d ih =>
    obtain ⟨h_prev, S_prev, hP_prev⟩ := ih P
    let hd1 : K := S_prev.coeff 0 * (Qt.coeff 0)⁻¹
    have hcoeff0 : (S_prev - Polynomial.C hd1 * Qt).coeff 0 = 0 := by
      simp [hd1, mul_assoc, inv_mul_cancel₀ hQt0]
    obtain ⟨S_next, hS_next⟩ := Polynomial.X_dvd_iff.mpr hcoeff0
    let h_next : Fin (d + 2) → K := Fin.snoc h_prev hd1
    refine ⟨h_next, S_next, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [h_next, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    have hS_prev_eq : S_prev = Polynomial.C hd1 * Qt + Polynomial.X * S_next := by
      linear_combination hS_next
    rw [hP_prev, hS_prev_eq, pow_succ]
    ring

/-- **Exact Algebraic Local Laurent / Partial-Fraction Decomposition at Any Finite Center `c ∈ K`:**
For any field `K`, polynomials `P, Q : Polynomial K` (`Q ≠ 0`), and center `c : K`:
there exist `d : ℕ`, `A S Qt : Polynomial K`, and `b : K` with `Qt.coeff 0 ≠ 0`, `A.coeff 0 = 0`,
`Q.comp (C c + X) = X^d * Qt`, AND for every field `M`, `σ : K →+* M`, and `u ≠ 0` with
`(Qt.map σ).eval u ≠ 0`:
$$\frac{(P.\mathrm{map}\; \sigma).\mathrm{eval}(\sigma c + u)}{(Q.\mathrm{map}\; \sigma).\mathrm{eval}(\sigma c + u)}
  = (A.\mathrm{map}\; \sigma).\mathrm{eval}\; u^{-1} + \sigma b +
    u \cdot \frac{(S.\mathrm{map}\; \sigma).\mathrm{eval}\; u}{(\widetilde{Q}.\mathrm{map}\; \sigma).\mathrm{eval}\; u}!$$ -/
theorem rat_local_laurent_split_at_center {K : Type u} [Field K]
    (P Q : Polynomial K) (hQ : Q ≠ 0) (c : K) :
    ∃ (d : ℕ) (A : Polynomial K) (b : K) (S Qt : Polynomial K),
      Qt.coeff 0 ≠ 0 ∧ A.coeff 0 = 0 ∧
      Q.comp (Polynomial.C c + Polynomial.X) = Polynomial.X ^ d * Qt ∧
      ∀ {M : Type u} [Field M] (σ : K →+* M) (u : M),
        u ≠ 0 → (Qt.map σ).eval u ≠ 0 →
        (P.map σ).eval (σ c + u) / (Q.map σ).eval (σ c + u) =
          (A.map σ).eval u⁻¹ + σ b + u * ((S.map σ).eval u / (Qt.map σ).eval u) := by
  let Ps : Polynomial K := P.comp (Polynomial.C c + Polynomial.X)
  let Qs : Polynomial K := Q.comp (Polynomial.C c + Polynomial.X)
  have hQs_ne : Qs ≠ 0 := by
    intro h0
    apply hQ
    have hcomp : Qs.comp (Polynomial.X - Polynomial.C c) = Q := by
      dsimp only [Qs]
      rw [Polynomial.comp_assoc]
      have hid : (Polynomial.C c + Polynomial.X).comp (Polynomial.X - Polynomial.C c) = Polynomial.X := by
        simp [Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp]
      rw [hid, Polynomial.comp_X]
    rw [← hcomp, h0, Polynomial.zero_comp]
  let d : ℕ := Qs.natTrailingDegree
  -- Factor `Qs = X^d * Qt` with `Qt.coeff 0 = Qs.coeff d ≠ 0`
  let Qt : Polynomial K :=
    ∑ j ∈ Finset.range (Qs.natDegree + 1), Polynomial.monomial j (Qs.coeff (d + j))
  have hQt_eq : Qs = Polynomial.X ^ d * Qt := by
    ext k
    rw [Polynomial.coeff_X_pow_mul']
    by_cases hdk : d ≤ k
    · simp only [hdk, ↓reduceIte]
      change Qs.coeff k = (Polynomial.lcoeff K (k - d)) _
      dsimp only [Qt]
      rw [map_sum]
      by_cases hlt : k - d < Qs.natDegree + 1
      · rw [Finset.sum_eq_single (k - d)]
        · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_same, Nat.add_sub_of_le hdk]
        · intro j _ hj
          simp only [Polynomial.lcoeff_apply]
          exact Polynomial.coeff_monomial_of_ne _ hj.symm
        · intro h; exact absurd (Finset.mem_range.mpr hlt) h
      · rw [Finset.sum_eq_zero]
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        · intro j hj
          have hne : k - d ≠ j := fun h => hlt (h ▸ Finset.mem_range.mp hj)
          simp only [Polynomial.lcoeff_apply]
          exact Polynomial.coeff_monomial_of_ne _ hne
    · simp only [hdk, ↓reduceIte]
      exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (not_le.mp hdk)
  have hQt0 : Qt.coeff 0 ≠ 0 := by
    have hcoeff_d : Qs.coeff d = Qt.coeff 0 := by
      have h := congrArg (fun f : Polynomial K => f.coeff d) hQt_eq
      rw [Polynomial.coeff_X_pow_mul'] at h
      simpa using h
    rw [← hcoeff_d]
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hQs_ne
  obtain ⟨h, S, hPs_eq⟩ := poly_taylor_unit_div_mod_X_pow Ps Qt hQt0 d
  let A : Polynomial K :=
    ∑ j : Fin d, Polynomial.monomial (d - j.1) (h ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
  let b : K := h ⟨d, Nat.lt_succ_self d⟩
  refine ⟨d, A, b, S, Qt, hQt0, ?_, hQt_eq, fun {M} _ σ u hu hQtu => ?_⟩
  · dsimp only [A]
    change (Polynomial.lcoeff K 0) _ = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    exact Finsupp.single_eq_of_ne (by omega)
  · have hP_eval : (P.map σ).eval (σ c + u) = (Ps.map σ).eval u := by
      dsimp only [Ps]; rw [Polynomial.map_comp, Polynomial.eval_comp]; simp
    have hQ_eval : (Q.map σ).eval (σ c + u) = u ^ d * (Qt.map σ).eval u := by
      have h1 : (Q.map σ).eval (σ c + u) = (Qs.map σ).eval u := by
        dsimp only [Qs]; rw [Polynomial.map_comp, Polynomial.eval_comp]; simp
      rw [h1, hQt_eq, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    have hPs_eval : (Ps.map σ).eval u =
        (∑ j : Fin (d + 1), σ (h j) * u ^ (j : ℕ)) * (Qt.map σ).eval u +
          u ^ (d + 1) * (S.map σ).eval u := by
      rw [hPs_eq, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_sum, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
      congr 2
      change (Polynomial.evalRingHom u) _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp
    have hA_eval : u ^ d * ((A.map σ).eval u⁻¹ + σ b) =
        ∑ j : Fin (d + 1), σ (h j) * u ^ (j : ℕ) := by
      rw [Fin.sum_univ_castSucc, mul_add]
      congr 1
      · dsimp only [A]
        rw [Polynomial.map_sum]
        change u ^ d * (Polynomial.evalRingHom u⁻¹) _ = _
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Polynomial.map_monomial, Polynomial.coe_evalRingHom, Polynomial.eval_monomial, inv_pow]
        have hsplit : u ^ d = u ^ j.1 * u ^ (d - j.1) := by rw [← pow_add, Nat.add_sub_of_le j.2.le]
        rw [hsplit]
        have hfin_eq : (⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (d + 1)) = j.castSucc := rfl
        rw [hfin_eq]
        simp only [Fin.val_castSucc]
        field_simp [pow_ne_zero (d - j.1) hu]
      · dsimp only [b]
        have hlast : (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) = Fin.last d := rfl
        rw [hlast, Fin.val_last, mul_comm]
    rw [hP_eval, hQ_eval, hPs_eval, ← hA_eval]
    have hud : u ^ d ≠ 0 := pow_ne_zero d hu
    field_simp [hud, hQtu]
    rw [pow_succ]
    ring

/-- **Exact Algebraic Local Laurent Decomposition at $\infty$ (`y = u⁻¹`):**
For any field `K` and `P, Q : Polynomial K` (`Q ≠ 0`), constructs `(A, b, S, Qt)` with
`Qt.coeff 0 ≠ 0`, `A.coeff 0 = 0`, and `Q_rev = X^d * Qt` (so `Q(u⁻¹) = 0 ↔ Qt(u) = 0` for `u ≠ 0`)
such that for all `u ≠ 0` with `(Qt.map σ).eval u ≠ 0`:
$$\frac{(P.\mathrm{map}\; \sigma).\mathrm{eval}\; u^{-1}}{(Q.\mathrm{map}\; \sigma).\mathrm{eval}\; u^{-1}}
  = (A.\mathrm{map}\; \sigma).\mathrm{eval}\; u^{-1} + \sigma b +
    u \cdot \frac{(S.\mathrm{map}\; \sigma).\mathrm{eval}\; u}{(\widetilde{Q}.\mathrm{map}\; \sigma).\mathrm{eval}\; u}!$$ -/
theorem rat_local_laurent_split_at_infty {K : Type u} [Field K]
    (P Q : Polynomial K) (hQ : Q ≠ 0) :
    ∃ (A : Polynomial K) (b : K) (S Qt : Polynomial K),
      Qt.coeff 0 ≠ 0 ∧ A.coeff 0 = 0 ∧
      (∀ {M : Type u} [Field M] (σ : K →+* M) (u : M),
        u ≠ 0 → ((Q.map σ).eval u⁻¹ ≠ 0 ↔ (Qt.map σ).eval u ≠ 0)) ∧
      ∀ {M : Type u} [Field M] (σ : K →+* M) (u : M),
        u ≠ 0 → (Qt.map σ).eval u ≠ 0 →
        (P.map σ).eval u⁻¹ / (Q.map σ).eval u⁻¹ =
          (A.map σ).eval u⁻¹ + σ b + u * ((S.map σ).eval u / (Qt.map σ).eval u) := by
  let D : ℕ := max P.natDegree Q.natDegree
  let revPoly (f : Polynomial K) : Polynomial K :=
    ∑ j ∈ Finset.range (D + 1), Polynomial.monomial (D - j) (f.coeff j)
  have hrev_eval : ∀ (f : Polynomial K), f.natDegree ≤ D →
      ∀ {M : Type u} [Field M] (σ : K →+* M) (u : M), u ≠ 0 →
        ((revPoly f).map σ).eval u = u ^ D * (f.map σ).eval u⁻¹ := by
    intro f hfD M _ σ u hu
    have hdeg_map : (f.map σ).natDegree < D + 1 :=
      Polynomial.natDegree_map_le.trans_lt (Nat.lt_succ_of_le hfD)
    rw [Polynomial.eval_eq_sum_range' hdeg_map, Finset.mul_sum]
    dsimp only [revPoly]
    rw [Polynomial.map_sum]
    change (Polynomial.evalRingHom u) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjD : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Polynomial.map_monomial, Polynomial.coe_evalRingHom, Polynomial.eval_monomial,
      Polynomial.coeff_map, inv_pow]
    have hsplit : u ^ D = u ^ (D - j) * u ^ j := by rw [← pow_add, Nat.sub_add_cancel hjD]
    rw [hsplit]
    field_simp [pow_ne_zero j hu]
  have hQrev_ne : revPoly Q ≠ 0 := by
    intro h0
    have hc : (revPoly Q).coeff (D - Q.natDegree) = 0 := by rw [h0, Polynomial.coeff_zero]
    have hc_val : (revPoly Q).coeff (D - Q.natDegree) = Q.leadingCoeff := by
      dsimp only [revPoly]
      change (Polynomial.lcoeff K (D - Q.natDegree)) _ = _
      rw [map_sum, Finset.sum_eq_single Q.natDegree]
      · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_same]; rfl
      · intro j hj hne
        have hjD : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hQD : Q.natDegree ≤ D := le_max_right _ _
        simp only [Polynomial.lcoeff_apply]
        exact Polynomial.coeff_monomial_of_ne _ (by omega)
      · intro hmem
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right _ _))) hmem
    rw [hc_val] at hc
    exact hQ (Polynomial.leadingCoeff_eq_zero.mp hc)
  obtain ⟨d, A, b, S, Qt, hQt0, hA0, hQt_eq, hsplit⟩ :=
    rat_local_laurent_split_at_center (revPoly P) (revPoly Q) hQrev_ne 0
  have hQt_eq0 : revPoly Q = Polynomial.X ^ d * Qt := by simpa using hQt_eq
  refine ⟨A, b, S, Qt, hQt0, hA0, ?_, ?_⟩
  · intro M _ σ u hu
    have hQrev_u := hrev_eval Q (le_max_right _ _) σ u hu
    rw [hQt_eq0, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hQrev_u
    constructor
    · intro hne h0
      rw [h0, mul_zero] at hQrev_u
      exact mul_ne_zero (pow_ne_zero D hu) hne hQrev_u.symm
    · intro hne h0
      rw [h0, mul_zero] at hQrev_u
      exact mul_ne_zero (pow_ne_zero d hu) hne hQrev_u
  · intro M _ σ u hu hQtu
    have hP_u := hrev_eval P (le_max_left _ _) σ u hu
    have hQ_u := hrev_eval Q (le_max_right _ _) σ u hu
    have hfrac : (P.map σ).eval u⁻¹ / (Q.map σ).eval u⁻¹ =
        ((revPoly P).map σ).eval u / ((revPoly Q).map σ).eval u := by
      rw [hP_u, hQ_u, mul_div_mul_left _ _ (pow_ne_zero D hu)]
    rw [hfrac]
    simpa using hsplit σ u hu hQtu

/-- **Pole-Cluster Avoidance & Rational Tail Bound:**
Given `S Qt : Polynomial K₀` with `Qt.coeff 0 ≠ 0` and any `M : ℕ`, there exists `N' : ℕ` such
that for ALL `u : K₀` with `vK u ≤ vK tK ^ N'`:
1. `Qt.eval u ≠ 0` (avoiding all other poles in the cluster!), AND
2. `vK (u * S.eval u / Qt.eval u) < vK tK ^ M`! -/
private lemma rat_tail_val_lt_tpow
    (vK : Valuation K₀ Γ₀) {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ k : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ k : ValGroup Γ₀))
    (S Qt : Polynomial K₀) (hQt0 : Qt.coeff 0 ≠ 0) (M : ℕ) :
    ∃ N' : ℕ, ∀ u : K₀, vK u ≤ vK tK ^ N' →
      Qt.eval u ≠ 0 ∧ vK (u * (S.eval u / Qt.eval u)) < vK tK ^ M := by
  -- Write `Qt = C (Qt.coeff 0) + X * Qt_tail`
  have hsub0 : (Qt - Polynomial.C (Qt.coeff 0)).coeff 0 = 0 := by simp
  obtain ⟨Qt_tail, hQt_tail⟩ := Polynomial.X_dvd_iff.mpr hsub0
  have hQt_split : Qt = Polynomial.C (Qt.coeff 0) + Polynomial.X * Qt_tail := by
    linear_combination hQt_tail
  obtain ⟨m0, hm0⟩ := hgen (Qt.coeff 0) hQt0
  let M_q : ℕ := m0.toNat + 1
  obtain ⟨N₁, hN₁⟩ := poly_mul_X_val_lt_tpow vK htK0 htK1 hgen Qt_tail M_q
  let M_s : ℕ := M + m0.toNat + 1
  obtain ⟨N₂, hN₂⟩ := poly_mul_X_val_lt_tpow vK htK0 htK1 hgen S M_s
  refine ⟨max N₁ N₂, fun u hu => ?_⟩
  have hu1 : vK u ≤ vK tK ^ N₁ := hu.trans (by
    rw [← Valuation.map_pow, ← Valuation.map_pow, val_pow_t_eq_zpow vK htK0, val_pow_t_eq_zpow vK htK0]
    exact zpow_val_le_w9 vK htK0 htK1 (by exact_mod_cast le_max_left N₁ N₂))
  have hu2 : vK u ≤ vK tK ^ N₂ := hu.trans (by
    rw [← Valuation.map_pow, ← Valuation.map_pow, val_pow_t_eq_zpow vK htK0, val_pow_t_eq_zpow vK htK0]
    exact zpow_val_le_w9 vK htK0 htK1 (by exact_mod_cast le_max_right N₁ N₂))
  have htail_lt : vK (u * Qt_tail.eval u) < vK (Qt.coeff 0) := by
    refine (hN₁ u hu1).trans_le ?_
    rw [hm0, ← Valuation.map_pow, val_pow_t_eq_zpow vK htK0]
    exact zpow_val_le_w9 vK htK0 htK1 (by dsimp only [M_q]; omega)
  have hvQt : vK (Qt.eval u) = vK (Qt.coeff 0) := by
    conv_lhs => rw [hQt_split]
    rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
    rw [vK.map_add_of_distinct_val htail_lt.ne', max_eq_left htail_lt.le]
  have hQtu_ne : Qt.eval u ≠ 0 :=
    (Valuation.ne_zero_iff vK).mp (by rw [hvQt]; exact (Valuation.ne_zero_iff vK).mpr hQt0)
  refine ⟨hQtu_ne, ?_⟩
  rw [← mul_div_assoc, map_div₀, hvQt, div_eq_mul_inv]
  have hS_lt : vK (u * S.eval u) < vK tK ^ M_s := hN₂ u hu2
  have hpos_inv : 0 < (vK (Qt.coeff 0))⁻¹ :=
    inv_pos.mpr (zero_lt_iff.mpr ((Valuation.ne_zero_iff vK).mpr hQt0))
  have hstep := mul_lt_mul_of_pos_right hS_lt hpos_inv
  refine hstep.trans_le ?_
  rw [hm0, ← Valuation.map_pow, val_pow_t_eq_zpow vK htK0 M_s, ← Valuation.map_pow, val_pow_t_eq_zpow vK htK0 M]
  have hcomb : (((Units.mk0 (vK tK) htK0) ^ (M_s : ℤ) : ValGroup Γ₀) : Γ₀) *
      ((((Units.mk0 (vK tK) htK0) ^ m0 : ValGroup Γ₀) : Γ₀)⁻¹) =
      (((Units.mk0 (vK tK) htK0) ^ ((M_s : ℤ) - m0) : ValGroup Γ₀) : Γ₀) := by
    have h1 : ((Units.mk0 (vK tK) htK0) ^ (M_s : ℤ) : ValGroup Γ₀) *
        ((Units.mk0 (vK tK) htK0) ^ m0)⁻¹ =
        (Units.mk0 (vK tK) htK0) ^ ((M_s : ℤ) - m0) := by rw [← zpow_neg, ← zpow_add, sub_eq_add_neg]
    exact_mod_cast h1
  rw [hcomb]
  exact zpow_val_le_w9 vK htK0 htK1 (by dsimp only [M_s]; omega)

/-- **Master Target 2B.2 Theorem — General Rational-Function Mixed-Rank Katz–Gabber `(W-Disj)`
Global Transfer to ALL of `H*` (All Primes $p \ge 2$, Arbitrary Mixed Ranks $r_i \ge 1$,
Arbitrary Pole Clusters & Non-Split Irreducible Denominators!):**
Extends Wave 8's `artinSchreier_disj_fullLaurent_stdCoarsen_transfer` from Laurent polynomials
`K₀[y, y⁻¹]` to **ARBITRARY general rational functions** `P_i(y) / Q_i(y) ∈ K₀(y)` AND arbitrary
mixed-rank separable additive operators `L_i`:
$$\Bigl(\forall y \in K_0,\; (\forall i, Q_i(y) \neq 0) \to \exists i < k,\; \exists x \in K_0,\;
  L_i(x) = \frac{P_i(y)}{Q_i(y)}\Bigr)
  \;\Longrightarrow\;
  \Bigl(\forall y \in H^*,\; (\forall i, Q_i^\sigma(y) \neq 0) \to \exists i < k,\; \exists x \in H^*,\;
  L_i^\sigma(x) = \frac{P_i^\sigma(y)}{Q_i^\sigma(y)}\Bigr)!$$ -/
theorem additive_disj_general_rational_stdCoarsen_transfer
    {Hs : Type u} [Field Hs] {ΓHs : Type v} [LinearOrderedCommGroupWithZero ΓHs]
    (vK : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing vK)]
    (vHs : Valuation Hs ΓHs) [HenselianLocalRing (ValRing vHs)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP Hs p]
    {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ m : ValGroup Γ₀))
    (hcartier : ∀ a : K₀, ∃ c : Fin p → K₀, a = ∑ i : Fin p, c i ^ p * tK ^ (i : ℕ))
    {tHs : Hs} (htHs0 : vHs tHs ≠ 0) (htHs_lt : Units.mk0 (vHs tHs) htHs0 < 1)
    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    (σ : K₀ →+* Hs)
    (htriv : ∀ c : K₀, c ≠ 0 → stdCoarsen vHs htHs0 htHs_lt hγ_max (σ c) = 1)
    (hres : ∀ a : Hs, stdCoarsen vHs htHs0 htHs_lt hγ_max a ≤ 1 →
      ∃ c : K₀, stdCoarsen vHs htHs0 htHs_lt hγ_max (a - σ c) < 1)
    {k : ℕ} (L : Fin k → SeparableAdditiveOp K₀)
    (P Q : Fin k → Polynomial K₀) (hQ : ∀ i, Q i ≠ 0)
    (hK : ∀ y : K₀, (∀ i : Fin k, (Q i).eval y ≠ 0) →
      ∃ i : Fin k, ∃ x : K₀, (L i).eval p x = (P i).eval y / (Q i).eval y) :
    ∀ y : Hs, (∀ i : Fin k, ((Q i).map σ).eval y ≠ 0) →
      ∃ i : Fin k, ∃ x : Hs, ((L i).map σ).eval p x = ((P i).map σ).eval y / ((Q i).map σ).eval y := by
  classical
  let w := stdCoarsen vHs htHs0 htHs_lt hγ_max
  have : HenselianLocalRing (ValRing w) := henselianLocalRing_stdCoarsen vHs htHs0 htHs_lt hγ_max
  -- Helper: any polynomial `q : Polynomial K₀` with `q.coeff 0 ≠ 0` has `w ((q.map σ).eval ε) = 1`
  -- and any `S : Polynomial K₀` has `w (ε * (S.map σ).eval ε / (q.map σ).eval ε) < 1` for `w ε < 1`!
  have hpoly_val_le1 : ∀ (R : Polynomial K₀) (ε : Hs), w ε < 1 → w ((R.map σ).eval ε) ≤ 1 := by
    intro R ε hε1
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    have hS : ∀ s : Finset ℕ, w (∑ j ∈ s, (R.map σ).coeff j * ε ^ j) ≤ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.sum_insert hj]
        refine (w.map_add _ _).trans (max_le ?_ ih)
        rw [Valuation.map_mul, Valuation.map_pow, Polynomial.coeff_map]
        have hc : w (σ (R.coeff j)) ≤ 1 := by
          by_cases h0 : R.coeff j = 0
          · rw [h0, map_zero, Valuation.map_zero]; exact zero_le
          · exact (htriv _ h0).le
        exact mul_le_one' hc (pow_le_one' hε1.le j)
    exact hS _
  have hrat_mw_tail : ∀ (S Qt : Polynomial K₀) (hQt0 : Qt.coeff 0 ≠ 0) (ε : Hs), w ε < 1 →
      (Qt.map σ).eval ε ≠ 0 ∧ w (ε * ((S.map σ).eval ε / (Qt.map σ).eval ε)) < 1 := by
    intro S Qt hQt0 ε hε1
    have hsub0 : (Qt - Polynomial.C (Qt.coeff 0)).coeff 0 = 0 := by simp
    obtain ⟨Qt_tail, hQt_tail⟩ := Polynomial.X_dvd_iff.mpr hsub0
    have hQt_split : Qt = Polynomial.C (Qt.coeff 0) + Polynomial.X * Qt_tail := by
      linear_combination hQt_tail
    have hw_tail : w (ε * (Qt_tail.map σ).eval ε) < 1 := by
      rw [Valuation.map_mul]
      calc w ε * w ((Qt_tail.map σ).eval ε) ≤ w ε * 1 :=
            mul_le_mul_of_nonneg_left (hpoly_val_le1 Qt_tail ε hε1) zero_le
        _ = w ε := mul_one _
        _ < 1 := hε1
    have hw_Qt : w ((Qt.map σ).eval ε) = 1 := by
      rw [hQt_split, Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X,
        Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
      have hunit : w (σ (Qt.coeff 0)) = 1 := htriv _ hQt0
      rw [w.map_add_of_distinct_val (hw_tail.trans_eq hunit.symm).ne',
        max_eq_left (hw_tail.trans_eq hunit.symm).le, hunit]
    refine ⟨(Valuation.ne_zero_iff w).mp (by rw [hw_Qt]; exact one_ne_zero), ?_⟩
    rw [Valuation.map_mul, map_div₀, hw_Qt, div_one]
    calc w ε * w ((S.map σ).eval ε) ≤ w ε * 1 :=
          mul_le_mul_of_nonneg_left (hpoly_val_le1 S ε hε1) zero_le
      _ = w ε := mul_one _
      _ < 1 := hε1
  -- Precompute `vK`-ball invariance radii `M_ball i` for every branch `i < k`
  have hM_all : ∀ i : Fin k, ∃ M : ℕ, ∀ y y' : K₀, vK (y' - y) < vK tK ^ M →
      ((∃ x : K₀, (L i).eval p x = y') ↔ (∃ x : K₀, (L i).eval p x = y)) :=
    fun i => henselian_additive_tpow_ball_invariance vK p htK0 htK1 hgen (L i)
  choose M_ball hM_ball using hM_all
  intro y hyQ
  rcases coarse_elem_trichotomy w σ hres y with ⟨c, rfl⟩ | ⟨c, ε, hε0, hε1, rfl⟩ | ⟨ε, hε0, hε1, rfl⟩
  · -- Case 1: Standard `y = σ c`
    have hcQ : ∀ i : Fin k, (Q i).eval c ≠ 0 := fun i h0 =>
      hyQ i (by rw [Polynomial.eval_map_apply, h0, map_zero])
    obtain ⟨i, x, hx⟩ := hK c hcQ
    refine ⟨i, σ x, ?_⟩
    have hLσ : ((L i).map σ).eval p (σ x) = σ ((L i).eval p x) := by
      unfold SeparableAdditiveOp.map SeparableAdditiveOp.eval
      rw [map_add, map_pow, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by rw [map_mul, map_pow]
    rw [hLσ, hx, map_div₀, Polynomial.eval_map_apply, Polynomial.eval_map_apply]
  · -- Case 2: Type I `y = σ c + ε` (`0 < w ε < 1`) — unified for regular centers, clustered poles,
    -- and non-split irreducible denominators!
    have hε_ne : ε ≠ 0 := (Valuation.ne_zero_iff w).mp hε0
    have hsplit_all : ∀ i : Fin k, ∃ (d : ℕ) (A : Polynomial K₀) (b : K₀) (S Qt : Polynomial K₀),
        Qt.coeff 0 ≠ 0 ∧ A.coeff 0 = 0 ∧
        (Q i).comp (Polynomial.C c + Polynomial.X) = Polynomial.X ^ d * Qt ∧
        ∀ {M : Type u} [Field M] (τ : K₀ →+* M) (u : M),
          u ≠ 0 → (Qt.map τ).eval u ≠ 0 →
          ((P i).map τ).eval (τ c + u) / ((Q i).map τ).eval (τ c + u) =
            (A.map τ).eval u⁻¹ + τ b + u * ((S.map τ).eval u / (Qt.map τ).eval u) :=
      fun i => rat_local_laurent_split_at_center (P i) (Q i) (hQ i) c
    choose d A b S Qt hQt0 hA0 hQt_eq hsplit using hsplit_all
    have hN_each : ∀ i : Fin k, ∃ N' : ℕ, ∀ u : K₀, vK u ≤ vK tK ^ N' →
        (Qt i).eval u ≠ 0 ∧ vK (u * ((S i).eval u / (Qt i).eval u)) < vK tK ^ (M_ball i) :=
      fun i => rat_tail_val_lt_tpow vK htK0 htK1 hgen (S i) (Qt i) (hQt0 i) (M_ball i)
    choose N_i hN_i using hN_each
    let N : ℕ := Finset.univ.sup N_i
    have hsmall : ∀ u : K₀, u ≠ 0 → vK u ≤ vK tK ^ N →
        ∃ i : Fin k, ∃ x : K₀, (L i).eval p x = (A i).eval u⁻¹ + b i + 0 := by
      intro u hu hu_le
      have hu_each : ∀ i : Fin k, vK u ≤ vK tK ^ (N_i i) := fun i =>
        hu_le.trans (by
          rw [← Valuation.map_pow, ← Valuation.map_pow, val_pow_t_eq_zpow vK htK0, val_pow_t_eq_zpow vK htK0]
          exact zpow_val_le_w9 vK htK0 htK1 (by exact_mod_cast Finset.le_sup (f := N_i) (Finset.mem_univ i)))
      have hQ_ne : ∀ i : Fin k, (Q i).eval (c + u) ≠ 0 := fun i => by
        have hcomp : (Q i).eval (c + u) = u ^ (d i) * (Qt i).eval u := by
          have h1 := congrArg (fun f : Polynomial K₀ => f.eval u) (hQt_eq i)
          simpa [Polynomial.eval_comp] using h1
        rw [hcomp]
        exact mul_ne_zero (pow_ne_zero _ hu) (hN_i i u (hu_each i)).1
      obtain ⟨i, x, hx⟩ := hK (c + u) hQ_ne
      have hsp := hsplit i (RingHom.id K₀) u hu (by simpa using (hN_i i u (hu_each i)).1)
      simp only [Polynomial.map_id, RingHom.id_apply] at hsp
      rw [hsp] at hx
      have hclose : vK (((A i).eval u⁻¹ + b i + u * ((S i).eval u / (Qt i).eval u)) -
          ((A i).eval u⁻¹ + b i)) < vK tK ^ (M_ball i) := by
        simpa using (hN_i i u (hu_each i)).2
      obtain ⟨x', hx'⟩ := (hM_ball i _ _ hclose).mp ⟨x, hx⟩
      exact ⟨i, x', by simpa using hx'⟩
    obtain ⟨i₀, ⟨Q₀, _, hAQ₀⟩, ⟨α₀, hα₀⟩⟩ :=
      additive_disj_polar_rigidity vK p htK0 htK1 hgen hcartier L A hA0 b (fun _ _ => 0) N
        (fun _ γ hγ => ⟨0, fun _ _ _ => by simpa using hγ⟩) hsmall
    obtain ⟨hQtε_ne, htail_mw⟩ := hrat_mw_tail (S i₀) (Qt i₀) (hQt0 i₀) ε hε1
    obtain ⟨u_tail, _, hu_tail⟩ := coarse_henselian_additive_maxIdeal_surj w p σ htriv (L i₀) htail_mw
    refine ⟨i₀, (Q₀.map σ).eval ε⁻¹ + σ α₀ + u_tail, ?_⟩
    rw [hsplit i₀ σ ε hε_ne hQtε_ne, ((L i₀).map σ).eval_add p, ((L i₀).map σ).eval_add p, hu_tail]
    have hQ_eval : ((L i₀).map σ).eval p ((Q₀.map σ).eval ε⁻¹) = ((A i₀).map σ).eval ε⁻¹ := by
      rw [hAQ₀, (L i₀).evalPoly_map σ p Q₀, ((L i₀).map σ).evalPoly_eval p]
    have hα_eval : ((L i₀).map σ).eval p (σ α₀) = σ (b i₀) := by
      have hLσ : ((L i₀).map σ).eval p (σ α₀) = σ ((L i₀).eval p α₀) := by
        unfold SeparableAdditiveOp.map SeparableAdditiveOp.eval
        rw [map_add, map_pow, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by rw [map_mul, map_pow]
      rw [hLσ, hα₀]
    rw [hQ_eval, hα_eval]
  · -- Case 3: Type II `y = ε⁻¹` (`0 < w ε < 1`) — local Laurent expansion at `∞`!
    have hε_ne : ε ≠ 0 := (Valuation.ne_zero_iff w).mp hε0
    have hsplit_all : ∀ i : Fin k, ∃ (A : Polynomial K₀) (b : K₀) (S Qt : Polynomial K₀),
        Qt.coeff 0 ≠ 0 ∧ A.coeff 0 = 0 ∧
        (∀ {M : Type u} [Field M] (τ : K₀ →+* M) (u : M),
          u ≠ 0 → (((Q i).map τ).eval u⁻¹ ≠ 0 ↔ (Qt.map τ).eval u ≠ 0)) ∧
        ∀ {M : Type u} [Field M] (τ : K₀ →+* M) (u : M),
          u ≠ 0 → (Qt.map τ).eval u ≠ 0 →
          ((P i).map τ).eval u⁻¹ / ((Q i).map τ).eval u⁻¹ =
            (A.map τ).eval u⁻¹ + τ b + u * ((S.map τ).eval u / (Qt.map τ).eval u) :=
      fun i => rat_local_laurent_split_at_infty (P i) (Q i) (hQ i)
    choose A b S Qt hQt0 hA0 hQ_iff hsplit using hsplit_all
    have hN_each : ∀ i : Fin k, ∃ N' : ℕ, ∀ u : K₀, vK u ≤ vK tK ^ N' →
        (Qt i).eval u ≠ 0 ∧ vK (u * ((S i).eval u / (Qt i).eval u)) < vK tK ^ (M_ball i) :=
      fun i => rat_tail_val_lt_tpow vK htK0 htK1 hgen (S i) (Qt i) (hQt0 i) (M_ball i)
    choose N_i hN_i using hN_each
    let N : ℕ := Finset.univ.sup N_i
    have hsmall : ∀ u : K₀, u ≠ 0 → vK u ≤ vK tK ^ N →
        ∃ i : Fin k, ∃ x : K₀, (L i).eval p x = (A i).eval u⁻¹ + b i + 0 := by
      intro u hu hu_le
      have hu_each : ∀ i : Fin k, vK u ≤ vK tK ^ (N_i i) := fun i =>
        hu_le.trans (by
          rw [← Valuation.map_pow, ← Valuation.map_pow, val_pow_t_eq_zpow vK htK0, val_pow_t_eq_zpow vK htK0]
          exact zpow_val_le_w9 vK htK0 htK1 (by exact_mod_cast Finset.le_sup (f := N_i) (Finset.mem_univ i)))
      have hQ_ne : ∀ i : Fin k, (Q i).eval u⁻¹ ≠ 0 := fun i => by
        have hiff := hQ_iff i (RingHom.id K₀) u hu
        simp only [Polynomial.map_id] at hiff
        exact hiff.mpr (hN_i i u (hu_each i)).1
      obtain ⟨i, x, hx⟩ := hK u⁻¹ hQ_ne
      have hsp := hsplit i (RingHom.id K₀) u hu (by simpa using (hN_i i u (hu_each i)).1)
      simp only [Polynomial.map_id, RingHom.id_apply] at hsp
      rw [hsp] at hx
      have hclose : vK (((A i).eval u⁻¹ + b i + u * ((S i).eval u / (Qt i).eval u)) -
          ((A i).eval u⁻¹ + b i)) < vK tK ^ (M_ball i) := by
        simpa using (hN_i i u (hu_each i)).2
      obtain ⟨x', hx'⟩ := (hM_ball i _ _ hclose).mp ⟨x, hx⟩
      exact ⟨i, x', by simpa using hx'⟩
    obtain ⟨i₀, ⟨Q₀, _, hAQ₀⟩, ⟨α₀, hα₀⟩⟩ :=
      additive_disj_polar_rigidity vK p htK0 htK1 hgen hcartier L A hA0 b (fun _ _ => 0) N
        (fun _ γ hγ => ⟨0, fun _ _ _ => by simpa using hγ⟩) hsmall
    obtain ⟨hQtε_ne, htail_mw⟩ := hrat_mw_tail (S i₀) (Qt i₀) (hQt0 i₀) ε hε1
    obtain ⟨u_tail, _, hu_tail⟩ := coarse_henselian_additive_maxIdeal_surj w p σ htriv (L i₀) htail_mw
    refine ⟨i₀, (Q₀.map σ).eval ε⁻¹ + σ α₀ + u_tail, ?_⟩
    rw [hsplit i₀ σ ε hε_ne hQtε_ne, ((L i₀).map σ).eval_add p, ((L i₀).map σ).eval_add p, hu_tail]
    have hQ_eval : ((L i₀).map σ).eval p ((Q₀.map σ).eval ε⁻¹) = ((A i₀).map σ).eval ε⁻¹ := by
      rw [hAQ₀, (L i₀).evalPoly_map σ p Q₀, ((L i₀).map σ).evalPoly_eval p]
    have hα_eval : ((L i₀).map σ).eval p (σ α₀) = σ (b i₀) := by
      have hLσ : ((L i₀).map σ).eval p (σ α₀) = σ ((L i₀).eval p α₀) := by
        unfold SeparableAdditiveOp.map SeparableAdditiveOp.eval
        rw [map_add, map_pow, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by rw [map_mul, map_pow]
      rw [hLσ, hα₀]
    rw [hQ_eval, hα_eval]

/-- **Artin–Schreier Specialization — General Rational-Function Multi-Branch Global Transfer:**
For ANY finite family of rational functions `P_i(y) / Q_i(y) ∈ K₀(y)` (`Q_i ≠ 0`),
`∀ y ∈ K₀, (∀ i, Q_i(y) ≠ 0) → ∃ i, ∃ x, x^p - x = P_i(y) / Q_i(y)` transfers unconditionally
to ALL of `H*`! -/
theorem artinSchreier_disj_general_rational_stdCoarsen_transfer
    {Hs : Type u} [Field Hs] {ΓHs : Type v} [LinearOrderedCommGroupWithZero ΓHs]
    (vK : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing vK)]
    (vHs : Valuation Hs ΓHs) [HenselianLocalRing (ValRing vHs)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP Hs p]
    {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ m : ValGroup Γ₀))
    (hcartier : ∀ a : K₀, ∃ c : Fin p → K₀, a = ∑ i : Fin p, c i ^ p * tK ^ (i : ℕ))
    {tHs : Hs} (htHs0 : vHs tHs ≠ 0) (htHs_lt : Units.mk0 (vHs tHs) htHs0 < 1)
    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    (σ : K₀ →+* Hs)
    (htriv : ∀ c : K₀, c ≠ 0 → stdCoarsen vHs htHs0 htHs_lt hγ_max (σ c) = 1)
    (hres : ∀ a : Hs, stdCoarsen vHs htHs0 htHs_lt hγ_max a ≤ 1 →
      ∃ c : K₀, stdCoarsen vHs htHs0 htHs_lt hγ_max (a - σ c) < 1)
    {k : ℕ} (P Q : Fin k → Polynomial K₀) (hQ : ∀ i, Q i ≠ 0)
    (hK : ∀ y : K₀, (∀ i : Fin k, (Q i).eval y ≠ 0) →
      ∃ i : Fin k, ∃ x : K₀, x ^ p - x = (P i).eval y / (Q i).eval y) :
    ∀ y : Hs, (∀ i : Fin k, ((Q i).map σ).eval y ≠ 0) →
      ∃ i : Fin k, ∃ x : Hs, x ^ p - x = ((P i).map σ).eval y / ((Q i).map σ).eval y := by
  intro y hyQ
  obtain ⟨i, x, hx⟩ := additive_disj_general_rational_stdCoarsen_transfer vK vHs p htK0 htK1
    hgen hcartier htHs0 htHs_lt hγ_max σ htriv hres (fun _ : Fin k => SeparableAdditiveOp.asOp K₀)
    P Q hQ (fun yK hyK => by
      obtain ⟨i, x, hx⟩ := hK yK hyK
      exact ⟨i, x, by rw [SeparableAdditiveOp.asOp_eval]; exact hx⟩) y hyQ
  have hmap_as : ((SeparableAdditiveOp.asOp K₀).map σ).eval p x = x ^ p - x := by
    unfold SeparableAdditiveOp.asOp SeparableAdditiveOp.map SeparableAdditiveOp.eval
    rw [Fin.sum_univ_one]; simp; ring
  rw [hmap_as] at hx
  exact ⟨i, x, hx⟩

/-- **Purely Inseparable General Rational-Function Rigidity & Universal Transfer (All Primes $p \ge 2$):**
If `∀ y : K₀, Q.eval y ≠ 0 → ∃ x : K₀, x^p = P.eval y / Q.eval y` (`Q ≠ 0`), then
`P * Q^(p - 1) = R^p` for some `R : Polynomial K₀`, transferring unconditionally to EVERY
field extension `σ : K₀ →+* M`! -/
theorem insep_rational_forall_implies_pth_pow
    (v : Valuation K₀ Γ₀) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, v c = ((Units.mk0 (v t) ht0) ^ m : ValGroup Γ₀))
    (hcoset : ∀ (i j : Fin p) (a b : K₀), a ≠ 0 → b ≠ 0 →
      v a ^ p * v t ^ (i : ℕ) = v b ^ p * v t ^ (j : ℕ) → i = j)
    (hcartier : ∀ a : K₀, ∃ c : Fin p → K₀, a = ∑ i : Fin p, c i ^ p * t ^ (i : ℕ))
    (P Q : Polynomial K₀) (hQ : Q ≠ 0)
    (hall : ∀ y : K₀, Q.eval y ≠ 0 → ∃ x : K₀, x ^ p = P.eval y / Q.eval y) :
    (∃ R : Polynomial K₀, P * Q ^ (p - 1) = R ^ p) ∧
    ∀ {M : Type*} [Field M] (σ : K₀ →+* M) (y : M),
      (Q.map σ).eval y ≠ 0 → ∃ x : M, x ^ p = (P.map σ).eval y / (Q.map σ).eval y := by
  -- Factor `Q = X^d * Qt` with `Qt.coeff 0 ≠ 0` so `Q(t^M) ≠ 0` for all large `M ≥ N`!
  obtain ⟨d, _, _, _, Qt, hQt0, _, hQt_eq, _⟩ :=
    rat_local_laurent_split_at_center (1 : Polynomial K₀) Q hQ 0
  have hQt_eq0 : Q = Polynomial.X ^ d * Qt := by simpa using hQt_eq
  obtain ⟨N, hN⟩ := rat_tail_val_lt_tpow v ht0 ht1 hgen 1 Qt hQt0 0
  have ht_ne : t ≠ 0 := (Valuation.ne_zero_iff v).mp ht0
  have hsmall : ∀ M : ℕ, N ≤ M → ∃ x : K₀, x ^ p = (P * Q ^ (p - 1)).eval (t ^ M) := by
    intro M hNM
    have hvtM : v (t ^ M) ≤ v t ^ N := by
      rw [← Valuation.map_pow, val_pow_t_eq_zpow v ht0, val_pow_t_eq_zpow v ht0]
      exact zpow_val_le_w9 v ht0 ht1 (by exact_mod_cast hNM)
    have hQ_ne : Q.eval (t ^ M) ≠ 0 := by
      rw [hQt_eq0, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
      exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero M ht_ne)) (hN (t ^ M) hvtM).1
    obtain ⟨x, hx⟩ := hall (t ^ M) hQ_ne
    refine ⟨x * Q.eval (t ^ M), ?_⟩
    rw [mul_pow, hx, Polynomial.eval_mul, Polynomial.eval_pow]
    have hQp : Q.eval (t ^ M) ^ p = Q.eval (t ^ M) * Q.eval (t ^ M) ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le]
    rw [hQp]
    field_simp [hQ_ne]
  obtain ⟨R, hR⟩ := insep_poly_forall_small_implies_pth_pow v p ht0 ht1 hgen hcoset hcartier
    (P * Q ^ (p - 1)) N hsmall
  refine ⟨⟨R, hR⟩, fun {M} _ σ y hQy => ?_⟩
  refine ⟨(R.map σ).eval y / (Q.map σ).eval y, ?_⟩
  rw [div_pow, ← Polynomial.eval_pow, ← Polynomial.map_pow, ← hR, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.eval_mul, Polynomial.eval_pow]
  have hQp : (Q.map σ).eval y ^ p = (Q.map σ).eval y * (Q.map σ).eval y ^ (p - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le]
  rw [hQp]
  field_simp [hQy]

/-- **Sharp Boundary for Rational `(W-Disj)` — Global Section Rigidity Fails at Degree 1
(All Primes $p \ge 2$, Complementing `additive_disj_general_rational_stdCoarsen_transfer`):**
Unlike polynomial `(W-Disj)` (Wave 8), global single-branch section rigidity FAILS already for
degree-1 rational functions! Over EVERY char-`p` Henselian valued field `(M, v)` with residue
field `𝔽_p`, element `t` with `0 < v t < 1`, and `∀ u : M, v u ^ p ≠ v t` (simultaneously `H`,
`K₀`, `K₀((ε))`, and `H*` — extending the `𝔽₂` Berkovich open-cover construction to ALL primes
`p ≥ 2`!):
1. The `(p + 1)`-branch Berkovich open-cover disjunction
   `(1/y ∈ ℘(M)) ∨ (y/(y - 1) ∈ ℘(M)) ∨ (∃ c : ZMod p, c ≠ 0 ∧ 1/y - (liftZMod M p c)⁻¹ ∈ ℘(M))`
   holds for **100% of `y ∈ M \ {0, 1}`**;
2. Yet **NONE** of the `p + 1` branches holds globally on `M \ {0, 1}` (`1/y` and every `c`-branch
   fail at `y = t`, while `y/(y - 1)` fails at `y = t⁻¹`).
This proves why **local polar rigidity at every center `c` plus `∞`** (formalized in
`additive_disj_general_rational_stdCoarsen_transfer`) is the exact sharp global transfer mechanism! -/
theorem rational_berkovich_cover_breaks_global_section_rigidity
    {M : Type*} [Field M] {ΓM : Type*} [LinearOrderedCommGroupWithZero ΓM]
    (v : Valuation M ΓM) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP M p]
    {t : M} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hres : ∀ x : M, v x ≤ 1 → ∃ r : ZMod p, v (x - liftZMod M p r) < 1)
    (ht_npow : ∀ u : M, v u ^ p ≠ v t) :
    (∀ y : M, y ≠ 0 → y ≠ 1 →
      (∃ x : M, x ^ p - x = y⁻¹) ∨
      (∃ x : M, x ^ p - x = y / (y - 1)) ∨
      (∃ c : ZMod p, c ≠ 0 ∧ ∃ x : M, x ^ p - x = y⁻¹ - (liftZMod M p c)⁻¹)) ∧
    (¬ ∀ y : M, y ≠ 0 → y ≠ 1 → ∃ x : M, x ^ p - x = y⁻¹) ∧
    (¬ ∀ y : M, y ≠ 0 → y ≠ 1 → ∃ x : M, x ^ p - x = y / (y - 1)) ∧
    (∀ c : ZMod p, c ≠ 0 →
      ¬ ∀ y : M, y ≠ 0 → y ≠ 1 → ∃ x : M, x ^ p - x = y⁻¹ - (liftZMod M p c)⁻¹) := by
  have hwp_of_lt1 : ∀ a : M, v a < 1 → ∃ x : M, x ^ p - x = a := fun a ha =>
    (henselian_artin_schreier_ball_invariance v p (show v (a - 0) < 1 by simpa)).mpr
      ⟨0, by simp [zero_pow hp.out.ne_zero]⟩
  have ht_ne : t ≠ 0 := (Valuation.ne_zero_iff v).mp ht0
  have ht_ne1 : t ≠ 1 := fun h1 => ht1.ne (by rw [h1, map_one])
  have hvt_inv_gt1 : 1 < v t⁻¹ := by
    rw [map_inv₀]
    exact one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr ht0, ht1⟩
  have ht_inv_npow : ∀ u : M, v u ^ p ≠ v t⁻¹ := by
    intro u hu
    apply ht_npow u⁻¹
    rw [map_inv₀, inv_pow, hu, map_inv₀, inv_inv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: 100% coverage of `M \ {0, 1}` by the `(p + 1)` Berkovich open balls!
    intro y hy0 hy1
    rcases lt_trichotomy (v y) 1 with hlt | heq | hgt
    · -- `v y < 1`: `v (y / (y - 1)) = v y < 1`
      right; left
      have hv_ym1 : v (y - 1) = 1 := by
        have h1 : v (-1 : M) = 1 := by rw [Valuation.map_neg, map_one]
        have hsp : y - 1 = (-1 : M) + y := by ring
        rw [hsp, v.map_add_of_distinct_val (by rw [h1]; exact hlt.ne'),
          max_eq_left (by rw [h1]; exact hlt.le), h1]
      refine hwp_of_lt1 _ ?_
      rw [map_div₀, hv_ym1, div_one]
      exact hlt
    · -- `v y = 1`: `y` lies in `B(liftZMod c, 1)` for a unique `c ∈ 𝔽_p^×`!
      right; right
      obtain ⟨c, hc⟩ := hres y heq.le
      have hc0 : c ≠ 0 := by
        intro h0; rw [h0, map_zero, sub_zero, heq] at hc; exact lt_irrefl 1 hc
      have hv_lc : v (liftZMod M p c) = 1 := by
        have hsp : liftZMod M p c = y + (-(y - liftZMod M p c)) := by ring
        have hneg : v (-(y - liftZMod M p c)) < v y := by
          rw [Valuation.map_neg, heq]; exact hc
        rw [hsp, v.map_add_of_distinct_val hneg.ne', max_eq_left hneg.le, heq]
      have hlc_ne : liftZMod M p c ≠ 0 := (Valuation.ne_zero_iff v).mp (by rw [hv_lc]; exact one_ne_zero)
      refine ⟨c, hc0, hwp_of_lt1 _ ?_⟩
      have hdiff : y⁻¹ - (liftZMod M p c)⁻¹ = -(y - liftZMod M p c) / (y * liftZMod M p c) := by
        field_simp [hy0, hlc_ne]; ring
      rw [hdiff, map_div₀, Valuation.map_neg, Valuation.map_mul, heq, hv_lc, mul_one, div_one]
      exact hc
    · -- `v y > 1`: `v y⁻¹ < 1`
      left
      refine hwp_of_lt1 _ ?_
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ hgt
  · -- Part 2: Branch `1/y` fails at `y = t`
    intro hall
    obtain ⟨x, hx⟩ := hall t ht_ne ht_ne1
    exact as_not_mem_wp_sound_canonical_witness v p hres
      ⟨0, by
        simp only [zero_pow hp.out.ne_zero, sub_self, sub_zero]
        exact Or.inr ⟨hvt_inv_gt1, ht_inv_npow⟩⟩ x hx
  · -- Part 3: Branch `y / (y - 1)` fails at `y = t⁻¹` (`v (t⁻¹ / (t⁻¹ - 1)) = 1`)
    intro hall
    have htinv_ne : t⁻¹ ≠ 0 := inv_ne_zero ht_ne
    have htinv_ne1 : t⁻¹ ≠ 1 := fun h1 => hvt_inv_gt1.ne' (by rw [h1, map_one])
    obtain ⟨x, hx⟩ := hall t⁻¹ htinv_ne htinv_ne1
    have hval1 : v (t⁻¹ / (t⁻¹ - 1)) = 1 := by
      have h1mt : 1 - t ≠ 0 := sub_ne_zero.mpr ht_ne1.symm
      have heq_rat : t⁻¹ / (t⁻¹ - 1) = (1 - t)⁻¹ := by
        have htm1 : t⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr htinv_ne1
        field_simp [ht_ne, h1mt, htm1]
      have hv_1mt : v (1 - t) = 1 := by
        have hsp : 1 - t = 1 + (-t) := by ring
        have hnt : v (-t) < v (1 : M) := by rw [Valuation.map_neg, map_one]; exact ht1
        rw [hsp, v.map_add_of_distinct_val hnt.ne', max_eq_left hnt.le, map_one]
      rw [heq_rat, map_inv₀, hv_1mt, inv_one]
    exact as_not_mem_wp_sound_canonical_witness v p hres
      ⟨0, by simpa [zero_pow hp.out.ne_zero] using Or.inl hval1⟩ x hx
  · -- Part 4: Every `c`-branch (`c ∈ 𝔽_p^×`) fails at `y = t` (`v (t⁻¹ - (lift c)⁻¹) = v t⁻¹`)
    intro c hc0 hall
    obtain ⟨x, hx⟩ := hall t ht_ne ht_ne1
    have hlc_ne : liftZMod M p c ≠ 0 := by
      intro h0
      exact hc0 ((RingHom.injective (liftZMod M p)) (h0.trans (map_zero _).symm))
    have hv_lc : v (liftZMod M p c) = 1 := by
      have hpow : (liftZMod M p c) ^ p = liftZMod M p c := by
        rw [← map_pow, ZMod.pow_card]
      have hvpow : v (liftZMod M p c) ^ p = v (liftZMod M p c) := by
        rw [← Valuation.map_pow, hpow]
      have hv0 : v (liftZMod M p c) ≠ 0 := (Valuation.ne_zero_iff v).mpr hlc_ne
      have hmul : v (liftZMod M p c) ^ (p - 1) * v (liftZMod M p c) = 1 * v (liftZMod M p c) := by
        rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le, one_mul, hvpow]
      have hpm1 : v (liftZMod M p c) ^ (p - 1) = 1 := mul_right_cancel₀ hv0 hmul
      rcases lt_trichotomy (v (liftZMod M p c)) 1 with hlt | heq | hgt
      · exfalso
        have hlt1 : v (liftZMod M p c) ^ (p - 1) < 1 := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by have := hp.out.two_le; omega : p - 1 ≠ 0)
          rw [hd, pow_succ']
          calc v (liftZMod M p c) * v (liftZMod M p c) ^ d
              ≤ v (liftZMod M p c) * 1 := mul_le_mul_of_nonneg_left (pow_le_one' hlt.le d) zero_le
            _ = v (liftZMod M p c) := mul_one _
            _ < 1 := hlt
        exact hlt1.ne hpm1
      · exact heq
      · exfalso
        have hgt1 : 1 < v (liftZMod M p c) ^ (p - 1) := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by have := hp.out.two_le; omega : p - 1 ≠ 0)
          rw [hd, pow_succ']
          have h1d : (1 : ΓM) ≤ v (liftZMod M p c) ^ d := by
            simpa only [one_pow] using pow_le_pow_left' hgt.le d
          calc (1 : ΓM) < v (liftZMod M p c) := hgt
            _ = v (liftZMod M p c) * 1 := (mul_one _).symm
            _ ≤ v (liftZMod M p c) * v (liftZMod M p c) ^ d := mul_le_mul_of_nonneg_left h1d zero_le
        exact hgt1.ne' hpm1
    have hval_diff : v (t⁻¹ - (liftZMod M p c)⁻¹) = v t⁻¹ := by
      have hsp : t⁻¹ - (liftZMod M p c)⁻¹ = t⁻¹ + (-(liftZMod M p c)⁻¹) := by ring
      have hlt : v (-(liftZMod M p c)⁻¹) < v t⁻¹ := by
        rw [Valuation.map_neg, map_inv₀, hv_lc, inv_one]; exact hvt_inv_gt1
      rw [hsp, v.map_add_of_distinct_val hlt.ne', max_eq_left hlt.le]
    exact as_not_mem_wp_sound_canonical_witness v p hres
      ⟨0, by
        simp only [zero_pow hp.out.ne_zero, sub_self, sub_zero, hval_diff]
        exact Or.inr ⟨hvt_inv_gt1, ht_inv_npow⟩⟩ x hx

end GeneralRationalWildDisjTransfer

/-! ## Section 4: Target 2B.3 — $\Sigma_3(m=1, d=2)$ Genus-$\ge 1$ Algebraic Curves:
Artin–Schreier Superelliptic Universal Solvability, Sharp `p ∣ m` & Bounded-$x_2$ Boundaries,
Normic Conic $K_0((\varepsilon))$ Obstruction vs. $H^*$ Transfer, and Smooth/Tame Curve Engine -/

section GenusGeOneCurvesSigma3D2

variable {K₀ : Type u} [Field K₀] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]

/-- Helper: positive Bezout identity for coprime `p, m`: `∃ u v : ℕ, v * p = 1 + u * m`. -/
private lemma exists_pos_bezout_mul {p m : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ m) :
    ∃ u v : ℕ, v * p = 1 + u * m := by
  have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hndvd
  have hbez : (1 : ℤ) = (p : ℤ) * Nat.gcdA p m + (m : ℤ) * Nat.gcdB p m := by
    have h := Nat.gcd_eq_gcd_ab p m
    rw [hcop.gcd_eq_one] at h
    exact_mod_cast h
  let k : ℕ := max (-Nat.gcdA p m).toNat (Nat.gcdB p m).toNat + 1
  let vZ : ℤ := Nat.gcdA p m + (m : ℤ) * (k : ℤ)
  let uZ : ℤ := -Nat.gcdB p m + (p : ℤ) * (k : ℤ)
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => hndvd (h0 ▸ dvd_zero p)
  have hv_nn : 0 ≤ vZ := by
    dsimp only [vZ, k]
    have h1 : -Nat.gcdA p m ≤ ((-Nat.gcdA p m).toNat : ℤ) := Int.self_le_toNat _
    have h2 : ((-Nat.gcdA p m).toNat : ℤ) ≤ (max (-Nat.gcdA p m).toNat (Nat.gcdB p m).toNat + 1 : ℕ) := by
      exact_mod_cast (le_max_left _ _).trans (Nat.le_succ _)
    nlinarith
  have hu_nn : 0 ≤ uZ := by
    dsimp only [uZ, k]
    have h1 : Nat.gcdB p m ≤ ((Nat.gcdB p m).toNat : ℤ) := Int.self_le_toNat _
    have h2 : ((Nat.gcdB p m).toNat : ℤ) ≤ (max (-Nat.gcdA p m).toNat (Nat.gcdB p m).toNat + 1 : ℕ) := by
      exact_mod_cast (le_max_right _ _).trans (Nat.le_succ _)
    have hp1 : (1 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.one_le
    nlinarith
  lift vZ to ℕ using hv_nn with v hv
  lift uZ to ℕ using hu_nn with u hu
  refine ⟨u, v, ?_⟩
  have hZ : (v : ℤ) * (p : ℤ) = 1 + (u : ℤ) * (m : ℤ) := by
    rw [hv, hu]
    dsimp only [vZ, uZ]
    linarith
  exact_mod_cast hZ

/-- **Master Target 2B.3 Theorem — All-Prime Genus-$g \ge 1$ Artin–Schreier Superelliptic Curve
Universal Solvability (All Primes $p \ge 2$, All $m \ge 2$ with $p \nmid m$, Arbitrary Rank!):**
Over **EVERY** char-`p` Henselian valued field `(M, v)` possessing ANY element `0 < v π₀ < 1`
(requiring ZERO discreteness, ZERO Archimedeanity, ZERO residue-field assumption — covering
`H = 𝔽_p(t)^h`, `K₀ = 𝔽_p((t))`, `K₀((ε))`, AND nonstandard `H*` simultaneously!):
For **EVERY** `m ≥ 2` with `¬ p ∣ m` (covering supersingular elliptic curves `x₁² + x₁ = A x₂³ + B`
in char 2, genus-1 curves `x₁³ - x₁ = A x₂² + B` in char 3, and arbitrary genus
`g = (p - 1)(m - 1)/2 ≥ 1`!), **EVERY** `A ≠ 0`, and **EVERY** `B ∈ M`:
$$\exists x_1, x_2 \in M,\qquad x_1^p - x_1 = A \cdot x_2^m + B!!$$ -/
theorem as_superelliptic_curve_universal_solvable
    {M : Type*} [Field M] {ΓM : Type*} [LinearOrderedCommGroupWithZero ΓM]
    (v : Valuation M ΓM) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP M p]
    {π₀ : M} (hπ₀0 : v π₀ ≠ 0) (hπ₀1 : v π₀ < 1)
    {m : ℕ} (hm2 : 2 ≤ m) (hndvd : ¬ p ∣ m)
    {A : M} (hA : A ≠ 0) (B : M) :
    ∃ x₁ x₂ : M, x₁ ^ p - x₁ = A * x₂ ^ m + B := by
  classical
  have hm_ne_M : (m : M) ≠ 0 := fun h0 => hndvd ((CharP.cast_eq_zero_iff M p m).mp h0)
  have hv_m : v (m : M) = 1 := val_natCast_eq_one_of_charP v p hndvd
  have hπ₀_ne : π₀ ≠ 0 := (Valuation.ne_zero_iff v).mp hπ₀0
  obtain ⟨u, vb, hbez⟩ := exists_pos_bezout_mul hp.out hndvd
  -- Char-2 exact j = 2 binomial constant correction `c_j2`
  let c_j2 : M := if p = 2 then (((m.choose 2) : ℕ) : M) else 0
  let B' : M := B + c_j2
  -- Construct `s ∈ M^\times` so small that `z₀ = A^vb * (s^m)⁻¹` satisfies `1 < v z₀` AND `v B' < v z₀`!
  let rA : M := if v A ≤ 1 then A else A⁻¹
  have hrA_ne : rA ≠ 0 := by
    dsimp only [rA]; split_ifs
    · exact hA
    · exact inv_ne_zero hA
  have hrA_le1 : v rA ≤ 1 := by
    dsimp only [rA]; split_ifs with h
    · exact h
    · rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ (lt_of_not_ge h)).le
  have hrA_leA : v rA ≤ v A := by
    dsimp only [rA]; split_ifs with h
    · exact le_rfl
    · have h1 : v A⁻¹ ≤ 1 := by
        rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ (lt_of_not_ge h)).le
      exact h1.trans (lt_of_not_ge h).le
  let rB : M := if B' = 0 then 1 else if v B' ≤ 1 then B' else B'⁻¹
  have hrB_ne : rB ≠ 0 := by
    dsimp only [rB]; split_ifs with h0 _
    · exact one_ne_zero
    · exact h0
    · exact inv_ne_zero h0
  have hrB_le1 : v rB ≤ 1 := by
    dsimp only [rB]; split_ifs with _ h1
    · simp
    · exact h1
    · rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ (lt_of_not_ge h1)).le
  have hB'_mul_rB : v B' * v rB ≤ 1 := by
    dsimp only [rB]; split_ifs with h0 h1
    · rw [h0, Valuation.map_zero, zero_mul]; exact zero_le
    · exact mul_le_one' h1 h1
    · rw [map_inv₀, mul_inv_cancel₀ ((Valuation.ne_zero_iff v).mpr h0)]
  let r_base : M := rA * rB * π₀
  have hr_ne : r_base ≠ 0 := mul_ne_zero (mul_ne_zero hrA_ne hrB_ne) hπ₀_ne
  have hr_lt1 : v r_base < 1 := by
    dsimp only [r_base]
    rw [Valuation.map_mul, Valuation.map_mul]
    calc v rA * v rB * v π₀ ≤ 1 * 1 * v π₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul hrA_le1 hrB_le1 zero_le zero_le) zero_le
      _ = v π₀ := by rw [one_mul, one_mul]
      _ < 1 := hπ₀1
  have hr_leA : v r_base ≤ v A := by
    dsimp only [r_base]
    rw [Valuation.map_mul, Valuation.map_mul]
    calc v rA * v rB * v π₀ ≤ v A * 1 * 1 :=
          mul_le_mul (mul_le_mul hrA_leA hrB_le1 zero_le zero_le) hπ₀1.le zero_le zero_le
      _ = v A := by rw [mul_one, mul_one]
  have hB'_mul_r : v B' * v r_base < 1 := by
    dsimp only [r_base]
    rw [Valuation.map_mul, Valuation.map_mul]
    calc v B' * (v rA * v rB * v π₀) = (v B' * v rB) * v rA * v π₀ := by ac_rfl
      _ ≤ 1 * 1 * v π₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul hB'_mul_rB hrA_le1 zero_le zero_le) zero_le
      _ = v π₀ := by rw [one_mul, one_mul]
      _ < 1 := hπ₀1
  -- Set `s = r_base ^ (vb + 2)`. Then `v s ^ m = v r_base ^ (m * (vb + 2))` with `m * (vb + 2) ≥ vb + 2`!
  let s : M := r_base ^ (vb + 2)
  have hs_ne : s ≠ 0 := pow_ne_zero _ hr_ne
  let z₀ : M := A ^ vb * (s ^ m)⁻¹
  have hz₀_ne : z₀ ≠ 0 := mul_ne_zero (pow_ne_zero vb hA) (inv_ne_zero (pow_ne_zero m hs_ne))
  have hvs_pow : v s ^ m = v r_base ^ vb * v r_base * v r_base ^ (m * (vb + 2) - (vb + 1)) := by
    dsimp only [s]
    rw [Valuation.map_pow, ← pow_mul, ← pow_succ, ← pow_add]
    congr 1
    have hmul : (vb + 2) * m = m * (vb + 2) := mul_comm _ _
    have hge : vb + 1 ≤ (vb + 2) * m := by nlinarith
    omega
  have hv_z0_inv_lt1 : v z₀⁻¹ < 1 := by
    dsimp only [z₀]
    rw [mul_inv, inv_inv, Valuation.map_mul, map_inv₀, Valuation.map_pow, Valuation.map_pow,
      hvs_pow]
    have h1 : v r_base ^ vb * (v A ^ vb)⁻¹ ≤ 1 := by
      rw [← mul_inv_cancel₀ (pow_ne_zero vb ((Valuation.ne_zero_iff v).mpr hA))]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left' hr_leA vb) zero_le
    calc (v A ^ vb)⁻¹ * (v r_base ^ vb * v r_base * v r_base ^ (m * (vb + 2) - (vb + 1)))
        = (v r_base ^ vb * (v A ^ vb)⁻¹) * v r_base ^ (m * (vb + 2) - (vb + 1)) * v r_base := by ac_rfl
      _ ≤ 1 * 1 * v r_base :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 (pow_le_one' hr_lt1.le _) zero_le zero_le) zero_le
      _ = v r_base := by rw [one_mul, one_mul]
      _ < 1 := hr_lt1
  have hv_B'_div_z0 : v B' * v z₀⁻¹ < 1 := by
    dsimp only [z₀]
    rw [mul_inv, inv_inv, Valuation.map_mul, map_inv₀, Valuation.map_pow, Valuation.map_pow,
      hvs_pow]
    have h1 : v r_base ^ vb * (v A ^ vb)⁻¹ ≤ 1 := by
      rw [← mul_inv_cancel₀ (pow_ne_zero vb ((Valuation.ne_zero_iff v).mpr hA))]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left' hr_leA vb) zero_le
    calc v B' * ((v A ^ vb)⁻¹ * (v r_base ^ vb * v r_base * v r_base ^ (m * (vb + 2) - (vb + 1))))
        = (v r_base ^ vb * (v A ^ vb)⁻¹) * v r_base ^ (m * (vb + 2) - (vb + 1)) * (v B' * v r_base) := by ac_rfl
      _ ≤ 1 * 1 * (v B' * v r_base) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 (pow_le_one' hr_lt1.le _) zero_le zero_le) zero_le
      _ = v B' * v r_base := by rw [one_mul, one_mul]
      _ < 1 := hB'_mul_r
  -- Explicit Bezout-shift witness `x₂ = lead + δ₁ + δ₂`!
  let lead : M := A ^ u * (s ^ p)⁻¹
  have hlead_ne : lead ≠ 0 := mul_ne_zero (pow_ne_zero u hA) (inv_ne_zero (pow_ne_zero p hs_ne))
  have hA_lead_m : A * lead ^ m = z₀ ^ p := by
    dsimp only [lead, z₀]
    rw [mul_pow, mul_pow, inv_pow, inv_pow, ← pow_mul A u m, ← pow_mul A vb p,
      ← pow_mul s p m, ← pow_mul s m p, ← mul_assoc, ← pow_succ',
      Nat.add_comm (u * m) 1, ← hbez, mul_comm p m]
  let q₁ : M := -((m : M)⁻¹ * (z₀ ^ (p - 1))⁻¹)
  let q₂ : M := -((m : M)⁻¹ * B' * (z₀ ^ p)⁻¹)
  let x₂ : M := lead * (1 + (q₁ + q₂))
  -- Compute `A * x₂^m + B - (z₀^p - z₀)` via the exact binomial expansion of `(1 + (q₁ + q₂))^m`!
  let q : M := q₁ + q₂
  have hbinom : A * x₂ ^ m + B - (z₀ ^ p - z₀) =
      (∑ j ∈ Finset.Ico 2 (m + 1), ((m.choose j : ℕ) : M) * z₀ ^ p * q ^ j) - c_j2 := by
    dsimp only [x₂]
    rw [mul_pow, ← mul_assoc, hA_lead_m]
    have hpow_clean : (1 + q) ^ m = 1 + (m : M) * q +
        ∑ j ∈ Finset.Ico 2 (m + 1), ((m.choose j : ℕ) : M) * q ^ j := by
      rw [add_comm (1 : M) q, add_pow]
      have h0 : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
      have h1 : 1 ∈ (Finset.range (m + 1)).erase 0 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1]
      have hset : ((Finset.range (m + 1)).erase 0).erase 1 = Finset.Ico 2 (m + 1) := by
        ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hset]
      have ht0 : q ^ 0 * (1 : M) ^ (m - 0) * (m.choose 0 : M) = 1 := by
        simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one]
      have ht1 : q ^ 1 * (1 : M) ^ (m - 1) * (m.choose 1 : M) = (m : M) * q := by
        simp only [pow_one, one_pow, mul_one, Nat.choose_one_right]; exact mul_comm _ _
      have hrest : ∑ x ∈ Finset.Ico 2 (m + 1), q ^ x * (1 : M) ^ (m - x) * (m.choose x : M) =
          ∑ j ∈ Finset.Ico 2 (m + 1), ((m.choose j : ℕ) : M) * q ^ j :=
        Finset.sum_congr rfl fun j _ => by rw [one_pow, mul_one, mul_comm]
      rw [ht0, ht1, hrest]; ring
    rw [hpow_clean, mul_add, mul_add, mul_one, Finset.mul_sum]
    have hlin : z₀ ^ p * ((m : M) * q) = -z₀ - B' := by
      dsimp only [q, q₁, q₂]
      have hzp_split : z₀ ^ p = z₀ ^ (p - 1) * z₀ := by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
      have hzp_ne : z₀ ^ p ≠ 0 := pow_ne_zero p hz₀_ne
      have hzpm1_ne : z₀ ^ (p - 1) ≠ 0 := pow_ne_zero (p - 1) hz₀_ne
      calc z₀ ^ p * ((m : M) * (-((m : M)⁻¹ * (z₀ ^ (p - 1))⁻¹) + -((m : M)⁻¹ * B' * (z₀ ^ p)⁻¹)))
          = -((m : M) * (m : M)⁻¹) * (z₀ ^ p * (z₀ ^ (p - 1))⁻¹) -
            ((m : M) * (m : M)⁻¹) * B' * (z₀ ^ p * (z₀ ^ p)⁻¹) := by ring
        _ = -1 * (z₀ ^ (p - 1) * z₀ * (z₀ ^ (p - 1))⁻¹) - 1 * B' * 1 := by
            rw [mul_inv_cancel₀ hm_ne_M, mul_inv_cancel₀ hzp_ne, ← hzp_split]
        _ = -1 * (z₀ ^ (p - 1) * (z₀ ^ (p - 1))⁻¹) * z₀ - B' := by ring
        _ = -z₀ - B' := by rw [mul_inv_cancel₀ hzpm1_ne]; ring
    have hsum_eq : ∑ j ∈ Finset.Ico 2 (m + 1), z₀ ^ p * (((m.choose j : ℕ) : M) * q ^ j) =
        ∑ j ∈ Finset.Ico 2 (m + 1), ((m.choose j : ℕ) : M) * z₀ ^ p * q ^ j :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hlin, hsum_eq]
    dsimp only [B']; ring
  -- Now prove `v (A * x₂^m + B - (z₀^p - z₀)) < 1`!
  -- First bound `v (z₀^p * q₁^(j - k) * q₂^k)` for every `j ≥ 2` and `1 ≤ k ≤ j`:
  have hval_q1 : v q₁ = v z₀⁻¹ ^ (p - 1) := by
    dsimp only [q₁]; rw [Valuation.map_neg, Valuation.map_mul, map_inv₀, hv_m, inv_one, one_mul,
      map_inv₀, Valuation.map_pow, map_inv₀, inv_pow]
  have hval_q2 : v q₂ = v B' * v z₀⁻¹ ^ p := by
    dsimp only [q₂]; rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_mul, map_inv₀, hv_m,
      inv_one, one_mul, map_inv₀, Valuation.map_pow, map_inv₀, inv_pow]
  have hterm_mixed_lt1 : ∀ (j k : ℕ), 2 ≤ j → 1 ≤ k → k ≤ j →
      v (z₀ ^ p * q₁ ^ (j - k) * q₂ ^ k) < 1 := by
    intro j k hj2 hk1 hkj
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, Valuation.map_pow,
      hval_q1, hval_q2, mul_pow, ← pow_mul, ← pow_mul]
    have hveq : v z₀ ^ p * v z₀⁻¹ ^ ((p - 1) * (j - k)) * (v B' ^ k * v z₀⁻¹ ^ (p * k)) =
        (v B' * v z₀⁻¹) ^ k * v z₀⁻¹ ^ (j * (p - 1) - p) := by
      have hexp : p + (j * (p - 1) - p) + k = (p - 1) * (j - k) + p * k := by
        have hp2 : 2 ≤ p := hp.out.two_le
        have hjp : p ≤ j * (p - 1) :=
          (show p ≤ 2 * (p - 1) by omega).trans (Nat.mul_le_mul_right (p - 1) hj2)
        have h1 : (p - 1) * (j - k) + (p - 1) * k = (p - 1) * j := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hkj]
        have h2 : p * k = (p - 1) * k + k := by
          have : p = p - 1 + 1 := (Nat.sub_add_cancel hp.out.one_le).symm
          calc p * k = (p - 1 + 1) * k := by rw [← this]
            _ = (p - 1) * k + k := by ring
        have h3 : (p - 1) * j = j * (p - 1) := mul_comm _ _
        omega
      have hcan : v z₀ ^ p * v z₀⁻¹ ^ p = 1 := by
        rw [← mul_pow, map_inv₀, mul_inv_cancel₀ ((Valuation.ne_zero_iff v).mpr hz₀_ne), one_pow]
      rw [mul_pow]
      calc v z₀ ^ p * v z₀⁻¹ ^ ((p - 1) * (j - k)) * (v B' ^ k * v z₀⁻¹ ^ (p * k))
          = v B' ^ k * (v z₀ ^ p * (v z₀⁻¹ ^ ((p - 1) * (j - k)) * v z₀⁻¹ ^ (p * k))) := by ac_rfl
        _ = v B' ^ k * (v z₀ ^ p * v z₀⁻¹ ^ ((p - 1) * (j - k) + p * k)) := by rw [← pow_add]
        _ = v B' ^ k * (v z₀ ^ p * v z₀⁻¹ ^ (p + (j * (p - 1) - p) + k)) := by rw [← hexp]
        _ = v B' ^ k * ((v z₀ ^ p * v z₀⁻¹ ^ p) * v z₀⁻¹ ^ (j * (p - 1) - p) * v z₀⁻¹ ^ k) := by
            rw [pow_add, pow_add]; ac_rfl
        _ = v B' ^ k * v z₀⁻¹ ^ k * v z₀⁻¹ ^ (j * (p - 1) - p) := by rw [hcan, one_mul]; ac_rfl
    rw [hveq]
    have hpow_B : (v B' * v z₀⁻¹) ^ k < 1 := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [pow_succ']
      calc (v B' * v z₀⁻¹) * (v B' * v z₀⁻¹) ^ k'
          ≤ (v B' * v z₀⁻¹) * 1 := mul_le_mul_of_nonneg_left (pow_le_one' hv_B'_div_z0.le k') zero_le
        _ = v B' * v z₀⁻¹ := mul_one _
        _ < 1 := hv_B'_div_z0
    calc (v B' * v z₀⁻¹) ^ k * v z₀⁻¹ ^ (j * (p - 1) - p)
        ≤ (v B' * v z₀⁻¹) ^ k * 1 := mul_le_mul_of_nonneg_left (pow_le_one' hv_z0_inv_lt1.le _) zero_le
      _ = (v B' * v z₀⁻¹) ^ k := mul_one _
      _ < 1 := hpow_B
  -- Bound `v (z₀^p * q₁^j)` whenever `p < j * (p - 1)` (i.e., ALL `j ≥ 2` for `p ≥ 3`, and `j ≥ 3` for `p = 2`!)
  have hterm_pure_lt1 : ∀ (j : ℕ), p < j * (p - 1) → v (z₀ ^ p * q₁ ^ j) < 1 := by
    intro j hlt
    rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hval_q1, ← pow_mul]
    have hcan : v z₀ ^ p * v z₀⁻¹ ^ p = 1 := by
      rw [← mul_pow, map_inv₀, mul_inv_cancel₀ ((Valuation.ne_zero_iff v).mpr hz₀_ne), one_pow]
    have hexp : (p - 1) * j = p + (j * (p - 1) - p) := by rw [mul_comm]; omega
    rw [hexp, pow_add, ← mul_assoc, hcan, one_mul]
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j * (p - 1) - p ≠ 0)
    rw [hd, pow_succ']
    calc v z₀⁻¹ * v z₀⁻¹ ^ d ≤ v z₀⁻¹ * 1 := mul_le_mul_of_nonneg_left (pow_le_one' hv_z0_inv_lt1.le d) zero_le
      _ = v z₀⁻¹ := mul_one _
      _ < 1 := hv_z0_inv_lt1
  -- Helper: any natural cast has `v (n : M) ≤ 1`
  have hnat_le1 : ∀ n : ℕ, v (n : M) ≤ 1 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ]; exact (v.map_add _ _).trans (max_le ih (by simp))
  -- Helper: for any `j ≥ 2`, `v (z₀^p * ((q₁ + q₂)^j - q₁^j)) < 1`!
  have hdiff_q_lt1 : ∀ j : ℕ, 2 ≤ j → v (z₀ ^ p * (q ^ j - q₁ ^ j)) < 1 := by
    intro j hj2
    have hsub_sum : z₀ ^ p * (q ^ j - q₁ ^ j) =
        ∑ k ∈ Finset.Ico 1 (j + 1), ((j.choose k : ℕ) : M) * (z₀ ^ p * q₁ ^ (j - k) * q₂ ^ k) := by
      dsimp only [q]
      rw [add_comm q₁ q₂, add_pow]
      have h0 : 0 ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ h0]
      have hset : (Finset.range (j + 1)).erase 0 = Finset.Ico 1 (j + 1) := by
        ext k; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hset]
      have ht0 : q₂ ^ 0 * q₁ ^ (j - 0) * (j.choose 0 : M) = q₁ ^ j := by simp
      rw [ht0, add_sub_cancel_left, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsub_sum]
    have hS : ∀ s : Finset ℕ, (∀ k ∈ s, 1 ≤ k ∧ k ≤ j) →
        v (∑ k ∈ s, ((j.choose k : ℕ) : M) * (z₀ ^ p * q₁ ^ (j - k) * q₂ ^ k)) < 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert k s hk ih =>
        intro hmem
        rw [Finset.sum_insert hk]
        refine (v.map_add _ _).trans_lt (max_lt ?_ (ih fun r hr => hmem r (Finset.mem_insert_of_mem hr)))
        obtain ⟨hk1, hkj⟩ := hmem k (Finset.mem_insert_self k s)
        rw [Valuation.map_mul]
        calc v ((j.choose k : ℕ) : M) * v (z₀ ^ p * q₁ ^ (j - k) * q₂ ^ k)
            ≤ 1 * v (z₀ ^ p * q₁ ^ (j - k) * q₂ ^ k) := mul_le_mul_of_nonneg_right (hnat_le1 _) zero_le
          _ = v (z₀ ^ p * q₁ ^ (j - k) * q₂ ^ k) := one_mul _
          _ < 1 := hterm_mixed_lt1 j k hj2 hk1 hkj
    exact hS _ fun k hk => by simp only [Finset.mem_Ico] at hk; omega
  -- Now prove `v (A * x₂^m + B - (z₀^p - z₀)) < 1` splitting `p = 2` vs `p ≥ 3`!
  have hrem_lt1 : v (A * x₂ ^ m + B - (z₀ ^ p - z₀)) < 1 := by
    rw [hbinom]
    have hsum_Ico : ∀ (a : ℕ), 2 ≤ a → (∀ j ∈ Finset.Ico a (m + 1), p < j * (p - 1)) →
        v (∑ j ∈ Finset.Ico a (m + 1), ((m.choose j : ℕ) : M) * z₀ ^ p * q ^ j) < 1 := by
      intro a ha2 hdom
      have hS : ∀ s : Finset ℕ, (∀ j ∈ s, 2 ≤ j ∧ p < j * (p - 1)) →
          v (∑ j ∈ s, ((m.choose j : ℕ) : M) * z₀ ^ p * q ^ j) < 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert j s hj ih =>
          intro hmem
          rw [Finset.sum_insert hj]
          refine (v.map_add _ _).trans_lt (max_lt ?_ (ih fun r hr => hmem r (Finset.mem_insert_of_mem hr)))
          obtain ⟨hj2, hjdom⟩ := hmem j (Finset.mem_insert_self j s)
          have hsp : ((m.choose j : ℕ) : M) * z₀ ^ p * q ^ j =
              ((m.choose j : ℕ) : M) * (z₀ ^ p * q₁ ^ j + z₀ ^ p * (q ^ j - q₁ ^ j)) := by ring
          rw [hsp, Valuation.map_mul]
          have hinner : v (z₀ ^ p * q₁ ^ j + z₀ ^ p * (q ^ j - q₁ ^ j)) < 1 :=
            (v.map_add _ _).trans_lt (max_lt (hterm_pure_lt1 j hjdom) (hdiff_q_lt1 j hj2))
          calc v ((m.choose j : ℕ) : M) * v (z₀ ^ p * q₁ ^ j + z₀ ^ p * (q ^ j - q₁ ^ j))
              ≤ 1 * v (z₀ ^ p * q₁ ^ j + z₀ ^ p * (q ^ j - q₁ ^ j)) :=
                mul_le_mul_of_nonneg_right (hnat_le1 _) zero_le
            _ = v (z₀ ^ p * q₁ ^ j + z₀ ^ p * (q ^ j - q₁ ^ j)) := one_mul _
            _ < 1 := hinner
      exact hS _ fun j hj => ⟨ha2.trans (Finset.mem_Ico.mp hj).1, hdom j hj⟩
    by_cases hp2 : p = 2
    · -- In char 2, peel off `j = 2`: `((m.choose 2) : M) * z₀^2 * q₁^2 = c_j2` cancels `- c_j2`!
      have h2_mem : 2 ∈ Finset.Ico 2 (m + 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      rw [← Finset.add_sum_erase _ _ h2_mem]
      have hset3 : (Finset.Ico 2 (m + 1)).erase 2 = Finset.Ico 3 (m + 1) := by
        ext j; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
      rw [hset3]
      have h2_eq : ((m.choose 2 : ℕ) : M) * z₀ ^ p * q₁ ^ 2 = c_j2 := by
        have hm1 : (m : M) = 1 := by
          have hmod : m % 2 = 1 := by
            have := Nat.mod_lt m (by omega : 0 < 2)
            have h0 : m % 2 ≠ 0 := fun h => hndvd (hp2 ▸ Nat.dvd_of_mod_eq_zero h)
            omega
          have hdiv : m = 2 * (m / 2) + 1 := by omega
          rw [hdiv, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
          have h2M : ((2 : ℕ) : M) = 0 := by rw [← hp2]; exact CharP.cast_eq_zero M p
          rw [h2M, zero_mul, zero_add]
        dsimp only [q₁, c_j2]
        simp only [hp2, ↓reduceIte, hm1, inv_one, one_mul, neg_sq, inv_pow]
        rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero 2 hz₀_ne), mul_one]
      have hsplit2 : ((m.choose 2 : ℕ) : M) * z₀ ^ p * q ^ 2 +
            (∑ j ∈ Finset.Ico 3 (m + 1), ((m.choose j : ℕ) : M) * z₀ ^ p * q ^ j) - c_j2 =
          ((m.choose 2 : ℕ) : M) * (z₀ ^ p * (q ^ 2 - q₁ ^ 2)) +
            ∑ j ∈ Finset.Ico 3 (m + 1), ((m.choose j : ℕ) : M) * z₀ ^ p * q ^ j := by
        rw [← h2_eq]; ring
      rw [hsplit2]
      refine (v.map_add _ _).trans_lt (max_lt ?_ (hsum_Ico 3 (by omega) fun j hj => by
        have hj3 := (Finset.mem_Ico.mp hj).1; rw [hp2]; omega))
      rw [Valuation.map_mul]
      calc v ((m.choose 2 : ℕ) : M) * v (z₀ ^ p * (q ^ 2 - q₁ ^ 2))
          ≤ 1 * v (z₀ ^ p * (q ^ 2 - q₁ ^ 2)) := mul_le_mul_of_nonneg_right (hnat_le1 _) zero_le
        _ = v (z₀ ^ p * (q ^ 2 - q₁ ^ 2)) := one_mul _
        _ < 1 := hdiff_q_lt1 2 le_rfl
    · -- Odd prime `p ≥ 3`: `c_j2 = 0` and `p < j * (p - 1)` for EVERY `j ≥ 2`!
      have hc0 : c_j2 = 0 := by dsimp only [c_j2]; simp [hp2]
      rw [hc0, sub_zero]
      refine hsum_Ico 2 le_rfl fun j hj => ?_
      have hj2 := (Finset.mem_Ico.mp hj).1
      have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
      exact lt_of_lt_of_le (by omega : p < 2 * (p - 1)) (Nat.mul_le_mul_right (p - 1) hj2)
  -- Lift `A * x₂^m + B` via `henselian_artin_schreier_ball_invariance`!
  have hclose : v ((A * x₂ ^ m + B) - (z₀ ^ p - z₀)) < 1 := hrem_lt1
  obtain ⟨x₁, hx₁⟩ := (henselian_artin_schreier_ball_invariance v p hclose).mpr ⟨z₀, rfl⟩
  exact ⟨x₁, x₂, hx₁⟩

/-- **Sharpness of `¬ p ∣ m` in `as_superelliptic_curve_universal_solvable`:**
When `m = p` (`p ∣ m`), the curve `x₁^p - x₁ = t * x₂^p + 1` has **ZERO** solutions in ANY
char-`p` valued field `(K₀, v, t)` with residue field `𝔽_p` and Cartier orthogonality! -/
theorem as_curve_p_dvd_m_no_solution
    (v : Valuation K₀ Γ₀) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {t : K₀} (hres : ∀ x : K₀, v x ≤ 1 → ∃ r : ZMod p, v (x - liftZMod K₀ p r) < 1)
    (hcoset : ∀ (i j : Fin p) (a b : K₀), a ≠ 0 → b ≠ 0 →
      v a ^ p * v t ^ (i : ℕ) = v b ^ p * v t ^ (j : ℕ) → i = j) :
    ∀ x₁ x₂ : K₀, x₁ ^ p - x₁ ≠ t * x₂ ^ p + 1 := by
  intro x₁ x₂ hx
  let c : Fin p → K₀ := fun i => if i.1 = 0 then 1 else if i.1 = 1 then x₂ else 0
  have hsum : ∑ i : Fin p, c i ^ p * t ^ (i : ℕ) = t * x₂ ^ p + 1 := by
    have h0 : (⟨0, hp.out.pos⟩ : Fin p) ∈ (Finset.univ : Finset (Fin p)) := Finset.mem_univ _
    have h1 : (⟨1, hp.out.one_lt⟩ : Fin p) ∈ (Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p)) :=
      Finset.mem_erase.mpr ⟨fun h => Nat.one_ne_zero (congrArg Fin.val h), Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1]
    have hrest : ∑ i ∈ (Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p)).erase (⟨1, hp.out.one_lt⟩ : Fin p),
        c i ^ p * t ^ (i : ℕ) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi1 : i.1 ≠ 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have hi0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
      dsimp only [c]; simp [hi0, hi1, zero_pow hp.out.ne_zero]
    rw [hrest, add_zero]
    simp [c]; ring
  have hv_ge1 : 1 ≤ v (t * x₂ ^ p + 1) := by
    have hle := val_cartier_orthogonality_le v p hcoset c ⟨0, hp.out.pos⟩
    rw [hsum] at hle
    simpa [c] using hle
  -- Use `as_not_mem_wp_sound_canonical_witness` with `z = 0`!
  refine as_not_mem_wp_sound_canonical_witness v p hres (c := t * x₂ ^ p + 1) ⟨0, ?_⟩ x₁ hx
  simp only [zero_pow hp.out.ne_zero, sub_self, sub_zero]
  rcases eq_or_lt_of_le hv_ge1 with h1 | hgt1
  · exact Or.inl h1.symm
  · refine Or.inr ⟨hgt1, fun u hu => ?_⟩
    obtain ⟨imax, himax⟩ := val_cartier_eq_exists_max v p hcoset c
    rw [hsum] at himax
    have hci_ne : c imax ≠ 0 := by
      intro h0
      rw [h0, Valuation.map_zero, zero_pow hp.out.ne_zero, zero_mul] at himax
      exact (zero_lt_one.trans hgt1).ne' himax
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [h0, Valuation.map_zero, zero_pow hp.out.ne_zero] at hu
      exact (zero_lt_one.trans hgt1).ne' hu.symm
    have himax0 : imax = ⟨0, hp.out.pos⟩ := by
      have hmul : v u ^ p * v t ^ ((⟨0, hp.out.pos⟩ : Fin p) : ℕ) =
          v (c imax) ^ p * v t ^ (imax : ℕ) := by simpa [himax] using hu
      exact (hcoset ⟨0, hp.out.pos⟩ imax u (c imax) hu_ne hci_ne hmul).symm
    rw [himax0] at himax
    simp [c] at himax
    exact hgt1.ne' himax

/-- **Bounded-$x_2$ Polar Rigidity Collapse on Superelliptic Artin–Schreier Curves:**
When `x₂` is restricted to `ValRing v` (`v x₂ ≤ 1`) in `x₁^p - x₁ = x₂^m + P(y⁻¹) + b`,
`x₂^m` cannot cancel high poles, so polar rigidity STILL forces `P ∈ ℘(K₀[U])`! -/
theorem as_superelliptic_bounded_x2_polar_rigidity
    (v : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ k : ℤ, v c = ((Units.mk0 (v t) ht0) ^ k : ValGroup Γ₀))
    (hcartier : ∀ a : K₀, ∃ c : Fin p → K₀, a = ∑ i : Fin p, c i ^ p * t ^ (i : ℕ))
    (m : ℕ) (P : Polynomial K₀) (hP0 : P.coeff 0 = 0) (b : K₀) (N : ℕ)
    (hall : ∀ y : K₀, y ≠ 0 → v y ≤ v t ^ N →
      ∃ x₁ x₂ : K₀, v x₂ ≤ 1 ∧ x₁ ^ p - x₁ = x₂ ^ m + P.eval y⁻¹ + b) :
    ∃ Q : Polynomial K₀, Q.coeff 0 = 0 ∧ P = Q ^ p - Q := by
  -- Notice: if `x₁^p - x₁ = x₂^m + P(y⁻¹) + b` with `v x₂ ≤ 1`, then multiplying by `1`:
  -- Wait: `x₂^m` has `v (x₂^m) ≤ 1`, so `t * x₂^m` has `v < 1`, whereas `x₂^m` itself has `v ≤ 1`!
  -- Wait: for `R = P - (Q^p - Q)` nonzero, at `u = t^(-M) + t^(-(M-s))` with huge `M`,
  -- `v (R.eval u) > 1` with `p ∤ ord`, so adding `x₂^m` (of valuation `≤ 1`) NEVER changes
  -- the leading valuation `v (R.eval u) > 1`!
  obtain ⟨Q, R, hQ0, hR0, _, hPeq, hRred⟩ :=
    polar_cartier_reduction_pub v p ht0 ht1 hgen hcartier P.natDegree P le_rfl hP0
  by_cases hR0_eq : R = 0
  · exact ⟨Q, hQ0, by rw [hPeq, hR0_eq, add_zero]⟩
  · exfalso
    -- Reduce `P` to `R ≠ 0` and pick `u = t^(-M) + t^(-(M-s))`? Even simpler:
    -- `hall` gives `v (x₂^m) ≤ 1`, so `v (t * x₂^m) < 1`, wait — we want to contradict `R ≠ 0` directly!
    -- Apply `not_mem_additive_of_neg_val_ndvd` on `asOp K₀` with `u = t^(-M) + t^(-(M-s))`!
    -- Even better: `t * x₂^m` doesn't help, JUST pick `u = t^(-M)` when `¬ p ∣ D` OR `u = t^(-M) + t^(-(M-s))`
    -- Wait: in `W8Sigma3WildDefect.additive_disj_polar_rigidity`, `g i y` only needed `v (g i y) < γ`?
    -- NO! Here `b` can be shifted to `0` by picking `M` huge so `v (R.eval u) > max (v b) 1`, and
    -- `R.eval u + (b + x₂^m)` STILL has the EXACT SAME valuation `v (R.eval u)` with non-`p`-divisible order!
    obtain ⟨e, hve, hndvd⟩ := hRred hR0_eq
    let D : ℕ := R.natDegree
    have hD_pos : 0 < D := Nat.pos_of_ne_zero fun h0 => by
      have hdeg0 : R.natDegree = 0 := h0
      have hRc : R = Polynomial.C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      exact hR0_eq (by rw [hRc, hR0, map_zero])
    -- Pick `M` huge (with `M ≥ N + 1` and `p ∣ M` if `p ∣ D`, or `M = p * K + 1` if `¬ p ∣ D`!):
    -- Wait: if `p ∣ D`, then `hndvd` gives `¬ p ∣ e`, so choosing `M = p * K` makes `D * M - e ≢ 0 mod p`!
    -- If `¬ p ∣ D`, choose `K` huge and `M = p * K + r` where `D * r - e ≢ 0 mod p`!
    -- Specifically, pick `r ∈ {0, 1}`: if `p ∣ e`, pick `r = 1` (then `p ∤ D * 1 - e` since `p ∤ D`!);
    -- if `¬ p ∣ e`, pick `r = 0` (then `p ∤ D * (p*K) - e` since `p ∤ e`!)!
    -- **OH! THAT USES PURE MONOMIAL `u = t^(-M)` (ZERO BINOMIAL SHIFT NEEDED!)!**
    let r : ℕ := if (p : ℤ) ∣ e then 1 else 0
    have hndvd_rem : ∀ K : ℕ, ¬ (p : ℤ) ∣ ((D : ℤ) * ((p * K + r : ℕ) : ℤ) - e) := by
      intro K ⟨q, hq⟩
      by_cases hpe : (p : ℤ) ∣ e
      · have hr1 : r = 1 := by simp only [r, hpe, ↓reduceIte]
        have hD_ndvd : ¬ p ∣ D := fun hD => hndvd hD hpe
        obtain ⟨qe, hqe⟩ := hpe
        rw [hr1] at hq
        have hdvdZ : (p : ℤ) ∣ (D : ℤ) :=
          ⟨q + qe - (D : ℤ) * (K : ℤ), by push_cast at hq; linarith⟩
        exact hD_ndvd (by exact_mod_cast hdvdZ)
      · have hr0 : r = 0 := by simp only [r, hpe, ↓reduceIte]
        rw [hr0] at hq
        exact hpe ⟨(D : ℤ) * (K : ℤ) - q, by push_cast at hq; linarith⟩
    obtain ⟨B, hB0, hB⟩ := exists_common_val_bound_w9 v ht0 ht1 hgen R.support R.coeff
    obtain ⟨Bb, hBb0, hBb⟩ := exists_common_val_bound_w9 v ht0 ht1 hgen ({0} : Finset ℕ) (fun _ => b)
    have hvb_le : v b ≤ (((Units.mk0 (v t) ht0) ^ Bb : ValGroup Γ₀) : Γ₀) := hBb 0 (Finset.mem_singleton_self 0)
    obtain ⟨M_L, hML0, hobs⟩ := not_mem_additive_of_neg_val_ndvd v p ht0 ht1 hgen (SeparableAdditiveOp.asOp K₀)
    let K : ℕ := N + e.toNat + (-B).toNat + (-Bb).toNat + M_L.toNat + 5
    let M : ℕ := p * K + r
    have hM_ge_N : N ≤ M := by dsimp only [M, K]; nlinarith [hp.out.two_le]
    have hM_big : (-B) + (-Bb) + e + M_L + 3 < (M : ℤ) := by
      have he : e ≤ (e.toNat : ℤ) := Int.self_le_toNat _
      have hB' : -B ≤ ((-B).toNat : ℤ) := Int.self_le_toNat _
      have hBb' : -Bb ≤ ((-Bb).toNat : ℤ) := Int.self_le_toNat _
      have hML : M_L ≤ (M_L.toNat : ℤ) := Int.self_le_toNat _
      have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.out.two_le
      dsimp only [M, K]; push_cast; nlinarith
    have ht_ne : t ≠ 0 := (Valuation.ne_zero_iff v).mp ht0
    let y : K₀ := t ^ M
    have hy_ne : y ≠ 0 := pow_ne_zero M ht_ne
    have hvy_le : v y ≤ v t ^ N := by
      dsimp only [y]
      rw [← Valuation.map_pow, val_pow_t_eq_zpow v ht0, val_pow_t_eq_zpow v ht0]
      exact zpow_val_le_w9 v ht0 ht1 (by exact_mod_cast hM_ge_N)
    obtain ⟨x₁, x₂, hx₂_le, hx⟩ := hall y hy_ne hvy_le
    -- Rewrite `(x₁ - Q(y⁻¹))^p - (x₁ - Q(y⁻¹)) = R(y⁻¹) + (x₂^m + b)`!
    have hR_eq : (SeparableAdditiveOp.asOp K₀).eval p (x₁ - Q.eval y⁻¹) = R.eval y⁻¹ + (x₂ ^ m + b) := by
      rw [SeparableAdditiveOp.asOp_eval, sub_pow_char]
      have hPe : P.eval y⁻¹ = Q.eval y⁻¹ ^ p - Q.eval y⁻¹ + R.eval y⁻¹ := by
        rw [hPeq, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow]
      linear_combination hx + hPe
    -- Show `v (R.eval y⁻¹ + (x₂^m + b)) = v t ^ (e - D * M)`!
    have hval_lead : v (R.coeff D * y⁻¹ ^ D) =
        (((Units.mk0 (v t) ht0) ^ (e - (D : ℤ) * (M : ℤ)) : ValGroup Γ₀) : Γ₀) := by
      rw [Valuation.map_mul, hve, Valuation.map_pow, map_inv₀, show y = t ^ M from rfl,
        val_pow_t_eq_zpow v ht0 M]
      have h1 : ((Units.mk0 (v t) ht0) ^ e : ValGroup Γ₀) *
          (((Units.mk0 (v t) ht0) ^ (M : ℤ))⁻¹) ^ D =
          (Units.mk0 (v t) ht0) ^ (e - (D : ℤ) * (M : ℤ)) := by
        rw [← zpow_neg, ← zpow_natCast, ← zpow_mul, ← zpow_add]; congr 1; ring
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h1
    have hval_rest_lt : v (∑ j ∈ R.support.erase D, R.coeff j * y⁻¹ ^ j) < v (R.coeff D * y⁻¹ ^ D) := by
      rw [hval_lead]
      have hpos : 0 < (((Units.mk0 (v t) ht0) ^ (e - (D : ℤ) * (M : ℤ)) : ValGroup Γ₀) : Γ₀) :=
        zero_lt_iff.mpr ((Units.mk0 (v t) ht0) ^ (e - (D : ℤ) * (M : ℤ))).ne_zero
      have hS : ∀ s : Finset ℕ, (∀ j ∈ s, j ∈ R.support ∧ j < D) →
          v (∑ j ∈ s, R.coeff j * y⁻¹ ^ j) <
            (((Units.mk0 (v t) ht0) ^ (e - (D : ℤ) * (M : ℤ)) : ValGroup Γ₀) : Γ₀) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simpa using hpos
        | insert j s hj ih =>
          intro hmem
          rw [Finset.sum_insert hj]
          refine (v.map_add _ _).trans_lt (max_lt ?_ (ih fun i hi => hmem i (Finset.mem_insert_of_mem hi)))
          obtain ⟨hj_supp, hjD⟩ := hmem j (Finset.mem_insert_self j s)
          rw [Valuation.map_mul, Valuation.map_pow, map_inv₀, show y = t ^ M from rfl,
            val_pow_t_eq_zpow v ht0 M]
          have hmul : v (R.coeff j) * ((((Units.mk0 (v t) ht0) ^ (M : ℤ) : ValGroup Γ₀) : Γ₀)⁻¹) ^ j ≤
              (((Units.mk0 (v t) ht0) ^ (B - (j : ℤ) * (M : ℤ)) : ValGroup Γ₀) : Γ₀) := by
            have h1 : ((Units.mk0 (v t) ht0) ^ B : ValGroup Γ₀) *
                (((Units.mk0 (v t) ht0) ^ (M : ℤ))⁻¹) ^ j =
                (Units.mk0 (v t) ht0) ^ (B - (j : ℤ) * (M : ℤ)) := by
              rw [← zpow_neg, ← zpow_natCast, ← zpow_mul, ← zpow_add]; congr 1; ring
            have h2 := mul_le_mul_of_nonneg_right (hB j hj_supp)
              (zero_le : (0 : Γ₀) ≤ ((((Units.mk0 (v t) ht0) ^ (M : ℤ) : ValGroup Γ₀) : Γ₀)⁻¹) ^ j)
            refine h2.trans_eq ?_
            simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h1
          refine hmul.trans_lt (zpow_val_lt_w9 v ht0 ht1 ?_)
          have hj_le : (j : ℤ) + 1 ≤ (D : ℤ) := by exact_mod_cast hjD
          nlinarith [hM_big, hB0, hBb0, hML0]
      exact hS _ fun j hj => ⟨Finset.mem_of_mem_erase hj,
        lt_of_le_of_ne (Polynomial.le_natDegree_of_mem_supp j (Finset.mem_of_mem_erase hj))
          (Finset.ne_of_mem_erase hj)⟩
    have hval_R : v (R.eval y⁻¹) =
        (((Units.mk0 (v t) ht0) ^ (e - (D : ℤ) * (M : ℤ)) : ValGroup Γ₀) : Γ₀) := by
      have hD_mem : D ∈ R.support := Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hR0_eq)
      have hsp : R.eval y⁻¹ = R.coeff D * y⁻¹ ^ D + ∑ j ∈ R.support.erase D, R.coeff j * y⁻¹ ^ j := by
        rw [Polynomial.eval_eq_sum, Polynomial.sum_def, ← Finset.add_sum_erase _ _ hD_mem]
      rw [hsp, v.map_add_of_distinct_val hval_rest_lt.ne', max_eq_left hval_rest_lt.le, hval_lead]
    have htail_lt : v (x₂ ^ m + b) < v (R.eval y⁻¹) := by
      rw [hval_R]
      refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
      · have h1 : v (x₂ ^ m) ≤ 1 := by rw [Valuation.map_pow]; exact pow_le_one' hx₂_le m
        refine h1.trans_lt ?_
        have hlt := zpow_val_lt_w9 v ht0 ht1 (show e - (D : ℤ) * (M : ℤ) < 0 by
          have hD1 : (1 : ℤ) ≤ (D : ℤ) := by exact_mod_cast hD_pos
          nlinarith [hM_big, hB0, hBb0, hML0])
        simpa using hlt
      · refine hvb_le.trans_lt (zpow_val_lt_w9 v ht0 ht1 ?_)
        have hD1 : (1 : ℤ) ≤ (D : ℤ) := by exact_mod_cast hD_pos
        nlinarith [hM_big, hB0, hBb0, hML0]
    have hval_tot : v (R.eval y⁻¹ + (x₂ ^ m + b)) =
        (((Units.mk0 (v t) ht0) ^ (-((D : ℤ) * (M : ℤ) - e)) : ValGroup Γ₀) : Γ₀) := by
      rw [v.map_add_of_distinct_val htail_lt.ne', max_eq_left htail_lt.le, hval_R]
      congr 2; ring
    have hbig : M_L < (D : ℤ) * (M : ℤ) - e := by
      have hD1 : (1 : ℤ) ≤ (D : ℤ) := by exact_mod_cast hD_pos
      nlinarith [hM_big, hB0, hBb0, hML0]
    have hndvd_exp : ¬ (p ^ (SeparableAdditiveOp.asOp K₀).rank : ℤ) ∣ ((D : ℤ) * (M : ℤ) - e) := by
      dsimp only [SeparableAdditiveOp.asOp, M]
      simpa only [pow_one] using hndvd_rem K
    exact hobs hbig hndvd_exp hval_tot (x₁ - Q.eval y⁻¹) hR_eq

/-- **Normic Conic $\Sigma_3(1, 2)$ Disjunction Holds on EVERY Odd-Prime Henselian $\mathbb{Z}$-Group
Field (Simultaneously `K₀ = 𝔽_p((t))` AND `H*`!):**
For every odd prime `p ≥ 3` and nonsquare `c : ZMod p`,
`∀ y : M, ∃ x₁ x₂ : M, x₁^2 - liftZMod M p c * x₂^2 = y ∨ x₁^2 - liftZMod M p c * x₂^2 = t * y`! -/
theorem normic_conic_disj_holds_on_zgroup
    {M : Type*} [Field M] {ΓM : Type*} [LinearOrderedCommGroupWithZero ΓM]
    (v : Valuation M ΓM) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP M p] (hp3 : 3 ≤ p)
    {t : M} (ht0 : v t ≠ 0)
    (hres : ∀ x : M, v x ≤ 1 → ∃ r : ZMod p, v (x - liftZMod M p r) < 1)
    (hz2 : ∀ x : M, x ≠ 0 → ∃ (r : Fin 2) (y : M), y ≠ 0 ∧ v x = v t ^ (r : ℕ) * v y ^ 2)
    (c : ZMod p) (hc_nsq : ∀ a : ZMod p, a ^ 2 ≠ c) (y : M) :
    ∃ x₁ x₂ : M,
      x₁ ^ 2 - liftZMod M p c * x₂ ^ 2 = y ∨
      x₁ ^ 2 - liftZMod M p c * x₂ ^ 2 = t * y := by
  by_cases hy0 : y = 0
  · exact ⟨0, 0, Or.inl (by simp [hy0])⟩
  · have h2_ndvd : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    obtain ⟨r, u, π, hu0, _, hy_eq⟩ :=
      exists_tame_root_decomp_of_zgroup v p ht0 hres (by omega : 0 < 2) h2_ndvd hz2 hy0
    -- By finite-field pigeonhole on `ZMod p`, `∃ a b : ZMod p, a^2 - c * b^2 = u`!
    have hex_ab : ∃ a b : ZMod p, a ^ 2 - c * b ^ 2 = u := by
      classical
      have hc0 : c ≠ 0 := fun h0 => hc_nsq 0 (by simp [h0])
      let S1 : Finset (ZMod p) := Finset.univ.image (fun a : ZMod p => a ^ 2)
      let S2 : Finset (ZMod p) := Finset.univ.image (fun b : ZMod p => u + c * b ^ 2)
      -- Each of `S1`, `S2` has cardinality `(p + 1) / 2`, so `2 * S1.card = p + 1 > p`!
      have hcard_S1 : p < 2 * S1.card := by
        have hfib : ∀ s ∈ S1, (Finset.univ.filter (fun a : ZMod p => a ^ 2 = s)).card ≤ 2 := by
          intro s _
          let f : Polynomial (ZMod p) := Polynomial.X ^ 2 - Polynomial.C s
          have hf_ne : f ≠ 0 := by
            intro h0
            have h1 := congrArg (fun q => q.coeff 2) h0
            simp [f] at h1
          have hsub : (Finset.univ.filter (fun a : ZMod p => a ^ 2 = s)).val ⊆ f.roots := by
            intro a ha
            rw [Finset.mem_val, Finset.mem_filter] at ha
            rw [Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def]
            simp [f, ha.2]
          have hle_m : (Finset.univ.filter (fun a : ZMod p => a ^ 2 = s)).val ≤ f.roots :=
            (Multiset.le_iff_subset (Finset.nodup _)).mpr hsub
          have hdeg : f.natDegree ≤ 2 :=
            (Polynomial.natDegree_sub_le _ _).trans
              (max_le (Polynomial.natDegree_X_pow_le 2) (Polynomial.natDegree_C s ▸ Nat.zero_le 2))
          exact (Multiset.card_le_card hle_m).trans ((Polynomial.card_roots' f).trans hdeg)
        have h0_mem : (0 : ZMod p) ∈ S1 := Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp⟩
        have hfib0 : (Finset.univ.filter (fun a : ZMod p => a ^ 2 = 0)).card = 1 := by
          have heq : Finset.univ.filter (fun a : ZMod p => a ^ 2 = 0) = {0} := by
            ext a; simp
          rw [heq, Finset.card_singleton]
        have hsum_card : (Finset.univ : Finset (ZMod p)).card =
            ∑ s ∈ S1, (Finset.univ.filter (fun a : ZMod p => a ^ 2 = s)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext a; simp [S1]
          · intro s₁ _ s₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro a ha₁ ha₂
            exact hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
        have hsum_le : ∑ s ∈ S1, (Finset.univ.filter (fun a : ZMod p => a ^ 2 = s)).card ≤
            1 + 2 * (S1.card - 1) := by
          rw [← Finset.add_sum_erase _ _ h0_mem, hfib0]
          have hrest : ∑ s ∈ S1.erase 0, (Finset.univ.filter (fun a : ZMod p => a ^ 2 = s)).card ≤
              ∑ _ ∈ S1.erase 0, 2 := Finset.sum_le_sum fun s hs => hfib s (Finset.mem_of_mem_erase hs)
          rw [Finset.sum_const, Finset.card_erase_of_mem h0_mem, smul_eq_mul, mul_comm] at hrest
          omega
        have hcard_univ : (Finset.univ : Finset (ZMod p)).card = p := by
          rw [Finset.card_univ, ZMod.card p]
        have hS1_pos : 1 ≤ S1.card := Finset.card_pos.mpr ⟨0, h0_mem⟩
        omega
      have hcard_S2 : S2.card = S1.card := by
        have hbij : S2 = S1.image (fun s => u + c * s) := by
          ext x; simp only [S1, S2, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨b, rfl⟩; exact ⟨b ^ 2, ⟨b, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨b, rfl⟩, rfl⟩; exact ⟨b, rfl⟩
        rw [hbij]
        exact Finset.card_image_of_injective S1 fun x₁ x₂ h =>
          mul_left_cancel₀ hc0 (add_left_cancel h)
      have hinter : (S1 ∩ S2).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hdisj : Disjoint S1 S2 := Finset.disjoint_iff_inter_eq_empty.mpr hempty
        have hle : (S1 ∪ S2).card ≤ (Finset.univ : Finset (ZMod p)).card :=
          Finset.card_le_univ _
        rw [Finset.card_union_of_disjoint hdisj, hcard_S2, Finset.card_univ, ZMod.card p] at hle
        omega
      obtain ⟨x, hx⟩ := hinter
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).1
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).2
      refine ⟨a, b, ?_⟩
      have heq : a ^ 2 = u + c * b ^ 2 := ha.trans hb.symm
      rw [heq]; ring
    obtain ⟨a, b, hab⟩ := hex_ab
    have hlift_ab : liftZMod M p a ^ 2 - liftZMod M p c * liftZMod M p b ^ 2 = liftZMod M p u := by
      have h := congrArg (liftZMod M p) hab
      simpa using h
    fin_cases r
    · -- `r = 0`: `y = liftZMod u * π^2`, solved by `(lift a * π, lift b * π)`!
      refine ⟨liftZMod M p a * π, liftZMod M p b * π, Or.inl ?_⟩
      simp only [pow_zero, mul_one] at hy_eq
      rw [hy_eq]; linear_combination π ^ 2 * hlift_ab
    · -- `r = 1`: `t * y = liftZMod u * (t * π)^2`, solved by `(lift a * t * π, lift b * t * π)`!
      refine ⟨liftZMod M p a * (t * π), liftZMod M p b * (t * π), Or.inr ?_⟩
      simp only [pow_one] at hy_eq
      rw [hy_eq]; linear_combination (t * π) ^ 2 * hlift_ab

/-- **Sharp Contrast — Normic Conic $\Sigma_3(1, 2)$ Curve FAILS in $K_0((\varepsilon))$ (`LaurentSeries K₀`)!**
Whereas `normic_conic_disj_holds_on_zgroup` proves the 2-branch conic disjunction holds on ALL of `K₀`
AND transfers unconditionally to ALL of `H*`, it **STRICTLY FAILS** in `K₀((ε))` at `y = ε`
(since `x₁² - c₀ x₂²` ALWAYS has even `ε`-order in `K₀((ε))`, while both `ε` and `t₀ ε` have odd
`ε`-order `1`!) — proving `K₀((ε))` is strictly too coarse for `Σ_3(1, 2)` curve transfer! -/
theorem normic_conic_disj_fails_in_iterated_laurent
    {K : Type*} [Field K] {c₀ t₀ : K}
    (hc_nsq : ∀ a : K, a ^ 2 ≠ c₀) (ht₀ : t₀ ≠ 0) :
    let ε : LaurentSeries K := HahnSeries.single 1 1
    ∀ x₁ x₂ : LaurentSeries K,
      x₁ ^ 2 - HahnSeries.C c₀ * x₂ ^ 2 ≠ ε ∧
      x₁ ^ 2 - HahnSeries.C c₀ * x₂ ^ 2 ≠ HahnSeries.C t₀ * ε := by
  intro ε x₁ x₂
  -- Helper: any nonzero element `z = x₁^2 - C c₀ * x₂^2` has EVEN order (`∃ k : ℤ, z.order = 2 * k`)!
  have heven_ord : ∀ y : LaurentSeries K, y ≠ 0 →
      (∀ k : ℤ, y.coeff (2 * k) = 0) → x₁ ^ 2 - HahnSeries.C c₀ * x₂ ^ 2 ≠ y := by
    intro y hy hy_even heq
    by_cases hboth : x₁ = 0 ∧ x₂ = 0
    · rw [hboth.1, hboth.2] at heq; simp at heq; exact hy heq.symm
    · -- Let `k : ℤ` be the minimum of the orders of nonzero `{x₁, x₂}`
      have hex_k : ∃ k : ℤ, (∀ n < k, x₁.coeff n = 0 ∧ x₂.coeff n = 0) ∧
          (x₁.coeff k ≠ 0 ∨ x₂.coeff k ≠ 0) := by
        have hord_ne : ∀ f : LaurentSeries K, f ≠ 0 → f.coeff f.order ≠ 0 := fun f hf => by
          rw [← HahnSeries.leadingCoeff_eq]
          exact HahnSeries.leadingCoeff_ne_zero.mpr hf
        by_cases hx1 : x₁ = 0
        · have hx2 : x₂ ≠ 0 := fun h2 => hboth ⟨hx1, h2⟩
          refine ⟨x₂.order, fun n hn => ⟨by simp [hx1], HahnSeries.coeff_eq_zero_of_lt_order hn⟩,
            Or.inr (hord_ne x₂ hx2)⟩
        · by_cases hx2 : x₂ = 0
          · refine ⟨x₁.order, fun n hn => ⟨HahnSeries.coeff_eq_zero_of_lt_order hn, by simp [hx2]⟩,
              Or.inl (hord_ne x₁ hx1)⟩
          · refine ⟨min x₁.order x₂.order, fun n hn =>
              ⟨HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn (min_le_left _ _)),
               HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn (min_le_right _ _))⟩, ?_⟩
            rcases le_total x₁.order x₂.order with hle | hle
            · rw [min_eq_left hle]; exact Or.inl (hord_ne x₁ hx1)
            · rw [min_eq_right hle]; exact Or.inr (hord_ne x₂ hx2)
      obtain ⟨k, hk_zero, hk_ne⟩ := hex_k
      -- Compute the `(2 * k)`-th coefficient of `x₁^2 - C c₀ * x₂^2` = `(x₁.coeff k)^2 - c₀ * (x₂.coeff k)^2`!
      have hcoeff_sq : ∀ (f : LaurentSeries K), (∀ n < k, f.coeff n = 0) →
          (f ^ 2).coeff (2 * k) = f.coeff k ^ 2 := by
        intro f hf
        rw [sq, HahnSeries.coeff_mul]
        rw [Finset.sum_eq_single (k, k)]
        · ring
        · intro ⟨i, j⟩ hij hne
          have hsum : i + j = 2 * k := (Finset.mem_antidiagonal.mp hij).2.2
          by_cases hik : i < k
          · rw [hf i hik, zero_mul]
          · have hjk : j < k := by
              by_contra hge
              have hi_eq : i = k := by omega
              have hj_eq : j = k := by omega
              exact hne (Prod.ext hi_eq hj_eq)
            rw [hf j hjk, mul_zero]
        · intro hmem
          by_cases hfk : f.coeff k = 0
          · simp [hfk]
          · exfalso; apply hmem
            exact Finset.mem_antidiagonal.mpr ⟨hfk, hfk, by ring⟩
      have h2k : (x₁ ^ 2 - HahnSeries.C c₀ * x₂ ^ 2).coeff (2 * k) =
          x₁.coeff k ^ 2 - c₀ * x₂.coeff k ^ 2 := by
        rw [HahnSeries.coeff_sub, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
          hcoeff_sq x₁ (fun n hn => (hk_zero n hn).1),
          hcoeff_sq x₂ (fun n hn => (hk_zero n hn).2)]
      have h2k_zero : x₁.coeff k ^ 2 - c₀ * x₂.coeff k ^ 2 = 0 := by
        rw [← h2k, heq, hy_even k]
      by_cases hx2k : x₂.coeff k = 0
      · rw [hx2k] at h2k_zero
        simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, sq_eq_zero_iff] at h2k_zero
        rcases hk_ne with h1 | h2
        · exact h1 h2k_zero
        · exact h2 hx2k
      · refine hc_nsq (x₁.coeff k / x₂.coeff k) ?_
        rw [div_pow, div_eq_iff (pow_ne_zero 2 hx2k)]
        exact sub_eq_zero.mp h2k_zero
  refine ⟨heven_ord ε (HahnSeries.single_ne_zero one_ne_zero) (fun k => ?_),
    heven_ord (HahnSeries.C t₀ * ε) ?_ (fun k => ?_)⟩
  · dsimp only [ε]; rw [HahnSeries.coeff_single_of_ne (by omega)]
  · exact mul_ne_zero (HahnSeries.C_ne_zero ht₀) (HahnSeries.single_ne_zero one_ne_zero)
  · dsimp only [ε]
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
      HahnSeries.coeff_single_of_ne (by omega), mul_zero]

/-- **2-Variable Smooth Curve $w$-Hensel Lifting (`Σ_3(m = 1, d = 2)`):**
For ANY affine curve family `F(y, x₁, x₂) = 0` (`F : MvPolynomial (Fin 3) K₀`) and finite list
`H_list` of nonvanishing constraints:
If at a center `c ∈ K₀` the fiber curve `C_c` has a **SMOOTH `K₀`-rational point** `(x₁₀, x₂₀)`
(i.e. `F(c, x₁₀, x₂₀) = 0`, `∀ H ∈ H_list, H(c, x₁₀, x₂₀) ≠ 0`, and
`∂_{x₁} F(c, x₁₀, x₂₀) ≠ 0 ∨ ∂_{x₂} F(c, x₁₀, x₂₀) ≠ 0`),
then for EVERY `y = σ c + ε` (`w ε < 1`), there exist `(x₁, x₂) ∈ Hs²` solving `F(y, x₁, x₂) = 0`
AND preserving the EXACT fine valuation `vHs (H(y, x₁, x₂)) = vHs (σ (H(c, x₁₀, x₂₀)))` for
every `H ∈ H_list`! -/
theorem coarse_hensel_lift_smooth_curve_point
    {Hs : Type u} [Field Hs] {ΓHs : Type v} [LinearOrderedCommGroupWithZero ΓHs]
    (vHs : Valuation Hs ΓHs) [HenselianLocalRing (ValRing vHs)]
    {tHs : Hs} (htHs0 : vHs tHs ≠ 0) (htHs_lt : Units.mk0 (vHs tHs) htHs0 < 1)
    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    (σ : K₀ →+* Hs)
    (htriv : ∀ c : K₀, c ≠ 0 → stdCoarsen vHs htHs0 htHs_lt hγ_max (σ c) = 1)
    {c x₁₀ x₂₀ : K₀} {y : Hs}
    (hy : stdCoarsen vHs htHs0 htHs_lt hγ_max (y - σ c) < 1)
    (F : MvPolynomial (Fin 3) K₀)
    (hF0 : MvPolynomial.eval ![c, x₁₀, x₂₀] F = 0)
    (hsmooth : MvPolynomial.eval ![c, x₁₀, x₂₀] (MvPolynomial.pderiv 1 F) ≠ 0 ∨
               MvPolynomial.eval ![c, x₁₀, x₂₀] (MvPolynomial.pderiv 2 F) ≠ 0)
    (H_list : List (MvPolynomial (Fin 3) K₀))
    (hH_ne : ∀ H ∈ H_list, MvPolynomial.eval ![c, x₁₀, x₂₀] H ≠ 0) :
    ∃ x₁ x₂ : Hs,
      stdCoarsen vHs htHs0 htHs_lt hγ_max (x₁ - σ x₁₀) < 1 ∧
      stdCoarsen vHs htHs0 htHs_lt hγ_max (x₂ - σ x₂₀) < 1 ∧
      MvPolynomial.eval₂ σ ![y, x₁, x₂] F = 0 ∧
      ∀ H ∈ H_list,
        vHs (MvPolynomial.eval₂ σ ![y, x₁, x₂] H) =
          vHs (σ (MvPolynomial.eval ![c, x₁₀, x₂₀] H)) := by
  let w := stdCoarsen vHs htHs0 htHs_lt hγ_max
  have : HenselianLocalRing (ValRing w) := henselianLocalRing_stdCoarsen vHs htHs0 htHs_lt hγ_max
  have hw_le_K : ∀ d : K₀, w (σ d) ≤ 1 := fun d => by
    by_cases hd : d = 0
    · subst hd; simp
    · exact (htriv d hd).le
  -- General 3-variable `w`-continuity: if `w(a_i - σ b_i) < 1`, then `w(Q(a) - σ(Q(b))) < 1`!
  have hmv_diff : ∀ (Q : MvPolynomial (Fin 3) K₀) (a : Fin 3 → Hs) (b : Fin 3 → K₀),
      (∀ i, w (a i - σ (b i)) < 1) →
      w (MvPolynomial.eval₂ σ a Q - σ (MvPolynomial.eval b Q)) < 1 := by
    intro Q a b hclose
    have ha_le : ∀ i, w (a i) ≤ 1 := fun i => by
      have h1 : a i = σ (b i) + (a i - σ (b i)) := by ring
      rw [h1]; exact (w.map_add _ _).trans (max_le (hw_le_K _) (hclose i).le)
    induction Q using MvPolynomial.induction_on with
    | C d => simp
    | add q₁ q₂ ih₁ ih₂ =>
      have hsp : MvPolynomial.eval₂ σ a (q₁ + q₂) - σ (MvPolynomial.eval b (q₁ + q₂)) =
          (MvPolynomial.eval₂ σ a q₁ - σ (MvPolynomial.eval b q₁)) +
          (MvPolynomial.eval₂ σ a q₂ - σ (MvPolynomial.eval b q₂)) := by
        rw [MvPolynomial.eval₂_add, map_add, map_add]; ring
      rw [hsp]; exact (w.map_add _ _).trans_lt (max_lt ih₁ ih₂)
    | mul_X q i ih =>
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, MvPolynomial.eval_X, map_mul]
      have hsp : MvPolynomial.eval₂ σ a q * a i - σ (MvPolynomial.eval b q) * σ (b i) =
          (MvPolynomial.eval₂ σ a q - σ (MvPolynomial.eval b q)) * a i +
          σ (MvPolynomial.eval b q) * (a i - σ (b i)) := by ring
      rw [hsp]
      refine (w.map_add _ _).trans_lt (max_lt ?_ ?_)
      · rw [Valuation.map_mul]
        calc w (MvPolynomial.eval₂ σ a q - σ (MvPolynomial.eval b q)) * w (a i)
            ≤ w (MvPolynomial.eval₂ σ a q - σ (MvPolynomial.eval b q)) * 1 :=
              mul_le_mul_of_nonneg_left (ha_le i) zero_le
          _ = w (MvPolynomial.eval₂ σ a q - σ (MvPolynomial.eval b q)) := mul_one _
          _ < 1 := ih
      · rw [Valuation.map_mul]
        calc w (σ (MvPolynomial.eval b q)) * w (a i - σ (b i))
            ≤ 1 * w (a i - σ (b i)) := mul_le_mul_of_nonneg_right (hw_le_K _) zero_le
          _ = w (a i - σ (b i)) := one_mul _
          _ < 1 := hclose i
  -- Helper: specialize `MvPolynomial (Fin 3) K₀` in variable `idx ∈ {1, 2}` over `ValRing w`
  -- given `a : Fin 3 → ValRing w` (with `idx` replaced by `Polynomial.X`)!
  let σO : K₀ →+* ValRing w :=
    { toFun := fun d => ⟨σ d, hw_le_K d⟩
      map_one' := Subtype.ext (map_one σ)
      map_mul' := fun x y => Subtype.ext (map_mul σ x y)
      map_zero' := Subtype.ext (map_zero σ)
      map_add' := fun x y => Subtype.ext (map_add σ x y) }
  let specPoly (idx : Fin 3) (a : Fin 3 → ValRing w) (Q : MvPolynomial (Fin 3) K₀) :
      Polynomial (ValRing w) :=
    MvPolynomial.eval₂ (Polynomial.C.comp σO)
      (fun i => if i = idx then Polynomial.X else Polynomial.C (a i)) Q
  have hspec_eval : ∀ (idx : Fin 3) (a : Fin 3 → ValRing w) (Q : MvPolynomial (Fin 3) K₀)
      (z : ValRing w),
      (((specPoly idx a Q).eval z : ValRing w) : Hs) =
        MvPolynomial.eval₂ σ (fun i => if i = idx then (z : Hs) else (a i : Hs)) Q := by
    intro idx a Q z
    change (ValRing w).subtype ((Polynomial.evalRingHom z) (specPoly idx a Q)) = _
    dsimp only [specPoly]
    rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
    congr 1
    · ext d; simp [σO]
    · funext i; split_ifs <;> simp
  have hspec_deriv : ∀ (idx : Fin 3) (a : Fin 3 → ValRing w) (Q : MvPolynomial (Fin 3) K₀),
      (specPoly idx a Q).derivative = specPoly idx a (MvPolynomial.pderiv idx Q) := by
    intro idx a Q
    induction Q using MvPolynomial.induction_on with
    | C d =>
      simp only [specPoly, MvPolynomial.eval₂_C, RingHom.comp_apply, Polynomial.derivative_C,
        MvPolynomial.pderiv_C, MvPolynomial.eval₂_zero]
    | add q₁ q₂ ih₁ ih₂ =>
      dsimp only [specPoly] at ih₁ ih₂ ⊢
      rw [MvPolynomial.eval₂_add, Polynomial.derivative_add, ih₁, ih₂, map_add, MvPolynomial.eval₂_add]
    | mul_X q i ih =>
      dsimp only [specPoly] at ih ⊢
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.derivative_mul, ih,
        MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
      by_cases hi : i = idx
      · subst hi
        simp only [↓reduceIte, Polynomial.derivative_X, mul_one, Pi.single_eq_same,
          MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
      · simp only [hi, ↓reduceIte, Polynomial.derivative_C, mul_zero, add_zero,
          Pi.single_eq_of_ne hi, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
  have hy_le : w y ≤ 1 := by
    have h1 : y = σ c + (y - σ c) := by ring
    rw [h1]; exact (w.map_add _ _).trans (max_le (hw_le_K c) hy.le)
  let yO : ValRing w := ⟨y, hy_le⟩
  let x1O : ValRing w := ⟨σ x₁₀, hw_le_K x₁₀⟩
  let x2O : ValRing w := ⟨σ x₂₀, hw_le_K x₂₀⟩
  let aO : Fin 3 → ValRing w := ![yO, x1O, x2O]
  have hH_val : ∀ (x₁ x₂ : Hs), w (x₁ - σ x₁₀) < 1 → w (x₂ - σ x₂₀) < 1 →
      ∀ H ∈ H_list, vHs (MvPolynomial.eval₂ σ ![y, x₁, x₂] H) =
        vHs (σ (MvPolynomial.eval ![c, x₁₀, x₂₀] H)) := by
    intro x₁ x₂ hx₁ hx₂ H hH
    have hclose : ∀ i : Fin 3, w ((![y, x₁, x₂] : Fin 3 → Hs) i - σ ((![c, x₁₀, x₂₀] : Fin 3 → K₀) i)) < 1 := by
      intro i; fin_cases i
      · exact hy
      · exact hx₁
      · exact hx₂
    have hdiff := hmv_diff H ![y, x₁, x₂] ![c, x₁₀, x₂₀] hclose
    have hunit : w (σ (MvPolynomial.eval ![c, x₁₀, x₂₀] H)) = 1 := htriv _ (hH_ne H hH)
    have hsp : MvPolynomial.eval₂ σ ![y, x₁, x₂] H =
        σ (MvPolynomial.eval ![c, x₁₀, x₂₀] H) +
          (MvPolynomial.eval₂ σ ![y, x₁, x₂] H - σ (MvPolynomial.eval ![c, x₁₀, x₂₀] H)) := by ring
    rw [hsp]
    exact val_add_eq_of_stdCoarsen_lt_one vHs htHs0 htHs_lt hγ_max hunit hdiff
  rcases hsmooth with hsm1 | hsm2
  · -- Smooth in `x₁`: fix `x₂ = σ x₂₀` and Hensel-lift `x₁`!
    let f : Polynomial (ValRing w) := specPoly 1 aO F
    have hvec1 : ∀ z : ValRing w,
        (fun i : Fin 3 => if i = 1 then (z : Hs) else (aO i : Hs)) = ![y, (z : Hs), σ x₂₀] := by
      intro z; ext i; fin_cases i <;> rfl
    have hclose0 : ∀ i : Fin 3, w ((![y, σ x₁₀, σ x₂₀] : Fin 3 → Hs) i - σ ((![c, x₁₀, x₂₀] : Fin 3 → K₀) i)) < 1 := by
      intro i; fin_cases i
      · exact hy
      · simp
      · simp
    have hf0 : w ((f.eval x1O : ValRing w) : Hs) < 1 := by
      rw [hspec_eval, hvec1]
      have h := hmv_diff F ![y, σ x₁₀, σ x₂₀] ![c, x₁₀, x₂₀] hclose0
      rwa [hF0, map_zero, sub_zero] at h
    have hf'0 : w ((f.derivative.eval x1O : ValRing w) : Hs) = 1 := by
      rw [hspec_deriv, hspec_eval, hvec1]
      have hdiff := hmv_diff (MvPolynomial.pderiv 1 F) ![y, σ x₁₀, σ x₂₀] ![c, x₁₀, x₂₀] hclose0
      have hunit : w (σ (MvPolynomial.eval ![c, x₁₀, x₂₀] (MvPolynomial.pderiv 1 F))) = 1 := htriv _ hsm1
      have hsp : MvPolynomial.eval₂ σ ![y, σ x₁₀, σ x₂₀] (MvPolynomial.pderiv 1 F) =
          σ (MvPolynomial.eval ![c, x₁₀, x₂₀] (MvPolynomial.pderiv 1 F)) +
            (MvPolynomial.eval₂ σ ![y, σ x₁₀, σ x₂₀] (MvPolynomial.pderiv 1 F) -
              σ (MvPolynomial.eval ![c, x₁₀, x₂₀] (MvPolynomial.pderiv 1 F))) := by ring
      rw [hsp, w.map_add_of_distinct_val (hdiff.trans_eq hunit.symm).ne',
        max_eq_left (hdiff.trans_eq hunit.symm).le, hunit]
    have hf'0_ne : f.derivative.eval x1O ≠ 0 := fun h0 => by
      have : w ((f.derivative.eval x1O : ValRing w) : Hs) = 0 := by rw [h0]; simp
      rw [hf'0] at this; exact one_ne_zero this
    have hlt_sq : w ((f.eval x1O : ValRing w) : Hs) < w ((f.derivative.eval x1O : ValRing w) : Hs) ^ 2 := by
      rw [hf'0, one_pow]; exact hf0
    obtain ⟨x1Sol, hx1_root, hx1_lt, _, _⟩ := newton_hensel_lift_with_val w f x1O hf'0_ne hlt_sq
    rw [hf'0] at hx1_lt
    refine ⟨x1Sol.1, σ x₂₀, hx1_lt, by simp, ?_, hH_val x1Sol.1 (σ x₂₀) hx1_lt (by simp)⟩
    have h0 : ((f.eval x1Sol : ValRing w) : Hs) = 0 := congrArg Subtype.val hx1_root
    rwa [hspec_eval, hvec1] at h0
  · -- Smooth in `x₂`: fix `x₁ = σ x₁₀` and Hensel-lift `x₂`!
    let f : Polynomial (ValRing w) := specPoly 2 aO F
    have hvec2 : ∀ z : ValRing w,
        (fun i : Fin 3 => if i = 2 then (z : Hs) else (aO i : Hs)) = ![y, σ x₁₀, (z : Hs)] := by
      intro z; ext i; fin_cases i <;> rfl
    have hclose0 : ∀ i : Fin 3, w ((![y, σ x₁₀, σ x₂₀] : Fin 3 → Hs) i - σ ((![c, x₁₀, x₂₀] : Fin 3 → K₀) i)) < 1 := by
      intro i; fin_cases i
      · exact hy
      · simp
      · simp
    have hf0 : w ((f.eval x2O : ValRing w) : Hs) < 1 := by
      rw [hspec_eval, hvec2]
      have h := hmv_diff F ![y, σ x₁₀, σ x₂₀] ![c, x₁₀, x₂₀] hclose0
      rwa [hF0, map_zero, sub_zero] at h
    have hf'0 : w ((f.derivative.eval x2O : ValRing w) : Hs) = 1 := by
      rw [hspec_deriv, hspec_eval, hvec2]
      have hdiff := hmv_diff (MvPolynomial.pderiv 2 F) ![y, σ x₁₀, σ x₂₀] ![c, x₁₀, x₂₀] hclose0
      have hunit : w (σ (MvPolynomial.eval ![c, x₁₀, x₂₀] (MvPolynomial.pderiv 2 F))) = 1 := htriv _ hsm2
      have hsp : MvPolynomial.eval₂ σ ![y, σ x₁₀, σ x₂₀] (MvPolynomial.pderiv 2 F) =
          σ (MvPolynomial.eval ![c, x₁₀, x₂₀] (MvPolynomial.pderiv 2 F)) +
            (MvPolynomial.eval₂ σ ![y, σ x₁₀, σ x₂₀] (MvPolynomial.pderiv 2 F) -
              σ (MvPolynomial.eval ![c, x₁₀, x₂₀] (MvPolynomial.pderiv 2 F))) := by ring
      rw [hsp, w.map_add_of_distinct_val (hdiff.trans_eq hunit.symm).ne',
        max_eq_left (hdiff.trans_eq hunit.symm).le, hunit]
    have hf'0_ne : f.derivative.eval x2O ≠ 0 := fun h0 => by
      have : w ((f.derivative.eval x2O : ValRing w) : Hs) = 0 := by rw [h0]; simp
      rw [hf'0] at this; exact one_ne_zero this
    have hlt_sq : w ((f.eval x2O : ValRing w) : Hs) < w ((f.derivative.eval x2O : ValRing w) : Hs) ^ 2 := by
      rw [hf'0, one_pow]; exact hf0
    obtain ⟨x2Sol, hx2_root, hx2_lt, _, _⟩ := newton_hensel_lift_with_val w f x2O hf'0_ne hlt_sq
    rw [hf'0] at hx2_lt
    refine ⟨σ x₁₀, x2Sol.1, by simp, hx2_lt, ?_, hH_val (σ x₁₀) x2Sol.1 (by simp) hx2_lt⟩
    have h0 : ((f.eval x2Sol : ValRing w) : Hs) = 0 := congrArg Subtype.val hx2_root
    rwa [hspec_eval, hvec2] at h0

/-- **Non-Compact Tame-Stratified $\Sigma_3(m = 1, d = 2)$ Curve Transfer Engine (All Primes $p \ge 2$):**
Directly extends Wave 7's `W7Sigma3Abhyankar.noncompact_tame_stratified_sigma3_transfer` from
`d = 1` to **`d = 2`** (`ValQFFormula (r + 1) 2`, covering algebraic curve families over `H*`!):
Whenever `K ⊨ ∀ y₁ ∃ (x₁, x₂) φ(a, y₁, x₁, x₂)` AND every finite center `c ∈ K` (Type I: smooth
fibers via `coarse_hensel_lift_smooth_curve_point`, or singular fibers via tame Puiseux cosets)
AND `∞` (Type II) admit tame-Puiseux witnesses over `ε = lift(u) * t^k * π^n` (`p ∤ n`),
`H* ⊨ ∀ y₁ ∃ (x₁, x₂) φ(σ(a), y₁, x₁, x₂)` and `H ⊨ ∃ z̄ ∀ y₁ ∃ (x₁, x₂) φ(z̄, y₁, x₁, x₂)`! -/
theorem noncompact_tame_stratified_sigma3_d2_transfer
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
    {r : ℕ} (φ : ValQFFormula (r + 1) 2) (a : Fin r → K)
    (hElem : (∃ z : Fin r → Hs, ∀ y : Fin 1 → Hs, ∃ x : Fin 2 → Hs, φ.eval vHs tHs (Fin.append z y) x) →
      (∃ z : Fin r → H, ∀ y : Fin 1 → H, ∃ x : Fin 2 → H, φ.eval vH tH (Fin.append z y) x))
    (hStd : ∀ y : Fin 1 → K, ∃ x : Fin 2 → K, φ.eval vK tK (Fin.append a y) x)
    (hTypeI : ∀ c : K, ∃ (n : ℕ), 0 < n ∧ ¬ p ∣ n ∧
      ∀ (k : Fin n) (u : ZMod p), u ≠ 0 →
        ∀ π : Hs, stdCoarsen vHs htHs0 htHs_lt hγ_max π ≠ 0 →
          stdCoarsen vHs htHs0 htHs_lt hγ_max π < 1 →
          ∃ x : Fin 2 → Hs,
            φ.eval vHs tHs
              (Fin.append (σ ∘ a) (fun _ => σ c + liftZMod Hs p u * tHs ^ (k : ℕ) * π ^ n)) x)
    (hTypeII : ∃ (n : ℕ), 0 < n ∧ ¬ p ∣ n ∧
      ∀ (k : Fin n) (u : ZMod p), u ≠ 0 →
        ∀ π : Hs, stdCoarsen vHs htHs0 htHs_lt hγ_max π ≠ 0 →
          stdCoarsen vHs htHs0 htHs_lt hγ_max π < 1 →
          ∃ x : Fin 2 → Hs,
            φ.eval vHs tHs
              (Fin.append (σ ∘ a) (fun _ => (liftZMod Hs p u * tHs ^ (k : ℕ) * π ^ n)⁻¹)) x) :
    (∀ y : Fin 1 → Hs, ∃ x : Fin 2 → Hs, φ.eval vHs tHs (Fin.append (σ ∘ a) y) x) ∧
    (∃ z : Fin r → H, ∀ y : Fin 1 → H, ∃ x : Fin 2 → H, φ.eval vH tH (Fin.append z y) x) := by
  let w := stdCoarsen vHs htHs0 htHs_lt hγ_max
  have hHs : ∀ y : Fin 1 → Hs, ∃ x : Fin 2 → Hs, φ.eval vHs tHs (Fin.append (σ ∘ a) y) x := by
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
      obtain ⟨hwπ0, hwπ1⟩ := tame_root_coarse_lt_one vHs p htHs0 htHs_lt hγ_max hu0 hπ0 hε_eq hε1
      rw [hy_fun, hyeq, hε_eq]
      exact hbranch k u hu0 π hwπ0 hwπ1
    · obtain ⟨n, hn_pos, hndvd, hbranch⟩ := hTypeII
      have hε_ne : ε ≠ 0 := (Valuation.ne_zero_iff w).mp hε0
      obtain ⟨k, u, π, hu0, hπ0, hε_eq⟩ :=
        exists_tame_root_decomp_of_zgroup vHs p htHs0 hHs_res_Fp hn_pos hndvd
          (hHs_zgrp n hn_pos hndvd) hε_ne
      obtain ⟨hwπ0, hwπ1⟩ := tame_root_coarse_lt_one vHs p htHs0 htHs_lt hγ_max hu0 hπ0 hε_eq hε1
      rw [hy_fun, hyeq, hε_eq]
      exact hbranch k u hu0 π hwπ0 hwπ1
  exact ⟨hHs, hElem ⟨σ ∘ a, hHs⟩⟩

end GenusGeOneCurvesSigma3D2

end MVLean.Research.LaurentDecidability.W9DefectCISeparator

