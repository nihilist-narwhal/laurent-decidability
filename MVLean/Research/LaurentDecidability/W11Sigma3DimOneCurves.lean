import MVLean.Research.LaurentDecidability.W10Sigma3CurvesCI
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.PrimitiveElement

/-!
# Wave 11 Pod 2 (`w11-sigma3-11-curves`): Mini-North-Star 2 — Full Unconditional
$\mathbb{F}_p(t)^h \equiv_{\exists\forall_1\exists_1} \mathbb{F}_p((t))$ ($\Sigma_3(m=1, d=1)$)

This module proves **Mini-North-Star 2** unconditionally for **all primes $p \ge 2$**,
bypassing the $d = 4$ Local Uniformization wall completely by working over 1D algebraic curves
$F(a, y, x) = 0$ and the Henselian subfield $F \subset K_0((Z))$ of elements algebraic over $K_0(Z)$.

## Architecture
- **Section 1 (`CoarseZGroupAndCosetAvoidance`):**
  - `stdCoarsen_divisible_of_zgroup`: full $n$-divisibility of $\Gamma_w = \Gamma_{H^*}/\mathbb{Z}$
    for ALL $n \ge 1$ (including $n = p$).
  - `primeToPPart`: prime-to-$p$ part of $D!$, plus `exists_tame_root_decomp_primeToP_fact`.
  - `exists_unit_avoiding_pth_powers_mod_tpow`: constructive finite-index avoidance in
    $\mathcal{O}_{K_0}^\times / (\mathcal{O}_{K_0}^\times)^p \bmod t_K^R$ via `R = p * (M + 1) + 1`.
- **Section 2 (`CaseACaseBKillingOverK0`):**
  - Case A ($f > 1$): König-tree uniform valuation lower bound on monic root-free polynomials
    over complete $\mathbb{F}_p$-residue DVR `K₀` and perturbation non-solvability.
  - Case B ($f = 1, e = p^k \ge p$): exact Newton-polygon Eisenstein specialization killing at
    `z₁ = tK ^ (p ^ K * N) * η`.
- **Section 3 (`HenselianLaurentAbhyankar`):**
  - Relative algebraic closure `F` of `K₀(Z)` in `LaurentSeries K₀`, irreducibility preservation,
    complete-DVR defectlessness (`e * f = d`), elementary all-characteristic Abhyankar tame
    absorption (`e(L/F) = p^k`, separable OR inseparable!), and the Case A / Case B dichotomy.
- **Section 4 (`SimultaneousSpecializationAndRigidity`):**
  - Strengthened bivariate Newton–Hensel specialization (`bivar_newton_hensel_specialize_forall_small`)
    with exact fine valuation preservation, simultaneous specialization of finite subextensions
    of `F`, and **Local 1D Curve Disjunction Section Rigidity** (`local_curve_disj_section_rigidity_tame_coset`).
- **Section 5 (`UnconditionalSigma3DimOneTransfer`):**
  - DNF + PID GCD + Bézout saturation in `K₀(Z)[X]` → **HEADLINE UNCONDITIONAL**
    $\sigma(K_0) \prec_{\forall_1 \exists_1}^{\mathcal{L}_{\mathrm{ring}}(t)} H^*$ and
    $\mathbb{F}_p(t)^h \equiv_{\exists\forall_1\exists_1}^{\mathcal{L}_{\mathrm{ring}}(t)} \mathbb{F}_p((t))$
    for ALL primes $p \ge 2$!
  - Full $\mathcal{L}_{\mathrm{val}}(t)$ transfer for **ALL 1D algebraic curve disjunctions with
    arbitrary valuation inequalities** (wild, inseparable, singular, arbitrary degree!), plus
    concrete `IsTComplete` instantiation for `LaurentSeries K₀` ($\mathbb{F}_p((t))$).
-/

namespace MVLean.Research.LaurentDecidability.W11Sigma3DimOneCurves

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
open Polynomial

universe u v w

/-! ## Section 1: Coarse $\Gamma_w$ Divisibility, Prime-to-$p$ Part, & Finite-Index $p$-th-Power Coset Avoidance -/

section CoarseZGroupAndCosetAvoidance

/-- **Full $\mathbb{Z}$-Group Divisibility of the Standard Coarsening `stdCoarsen` (ALL `n ≥ 1`,
including `n = p`!):**
If `(Hs, vHs)` has $\mathbb{Z}$-group divisibility relative to `tHs` for `n ≥ 1`, then the coarse
valuation `w = stdCoarsen vHs` is `n`-divisible on `Hsˣ`. -/
theorem stdCoarsen_divisible_of_zgroup
    {Hs : Type u} [Field Hs] {ΓHs : Type v} [LinearOrderedCommGroupWithZero ΓHs]
    (vHs : Valuation Hs ΓHs) {tHs : Hs}
    (htHs0 : vHs tHs ≠ 0) (htHs_lt : Units.mk0 (vHs tHs) htHs0 < 1)
    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    {n : ℕ}
    (hz : ∀ x : Hs, x ≠ 0 → ∃ (r : Fin n) (y : Hs), y ≠ 0 ∧ vHs x = vHs tHs ^ (r : ℕ) * vHs y ^ n)
    {x : Hs} (hx : x ≠ 0) :
    ∃ y : Hs, y ≠ 0 ∧
      stdCoarsen vHs htHs0 htHs_lt hγ_max y ^ n = stdCoarsen vHs htHs0 htHs_lt hγ_max x := by
  let w := stdCoarsen vHs htHs0 htHs_lt hγ_max
  obtain ⟨r, y, hy0, hv⟩ := hz x hx
  have htHs_ne : tHs ≠ 0 := (Valuation.ne_zero_iff vHs).mp htHs0
  have hden_ne : tHs ^ (r : ℕ) * y ^ n ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ htHs_ne) (pow_ne_zero _ hy0)
  let q : Hs := x / (tHs ^ (r : ℕ) * y ^ n)
  have hvq : vHs q = 1 := by
    dsimp only [q]
    rw [map_div₀, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hv]
    exact div_self (mul_ne_zero (pow_ne_zero _ htHs0)
      (pow_ne_zero _ ((Valuation.ne_zero_iff vHs).mpr hy0)))
  have hwq : w q = 1 := by
    dsimp only [w, stdCoarsen]
    rw [coarsenValuation_eq_one_iff]
    refine ⟨by rw [hvq]; exact one_ne_zero, ?_⟩
    have h1 : Units.mk0 (vHs q) (by rw [hvq]; exact one_ne_zero) = 1 := Units.ext hvq
    rw [h1]
    exact (Subgroup.zpowers _).one_mem
  have hx_eq : x = q * (tHs ^ (r : ℕ) * y ^ n) := (div_mul_cancel₀ x hden_ne).symm
  refine ⟨y, hy0, ?_⟩
  change w y ^ n = w x
  rw [hx_eq, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
    hwq, one_mul, stdCoarsen_uniformizer_eq_one vHs htHs0 htHs_lt hγ_max, one_pow, one_mul]

/-- The prime-to-`p` part of a natural number `m` (`m / p ^ v_p(m)`). -/
def primeToPPart (p m : ℕ) : ℕ :=
  m / p ^ (m.factorization p)

theorem primeToPPart_dvd (p m : ℕ) : primeToPPart p m ∣ m :=
  Nat.div_dvd_of_dvd (Nat.ordProj_dvd m p)

theorem primeToPPart_pos (p : ℕ) {m : ℕ} (hm : m ≠ 0) : 0 < primeToPPart p m := by
  unfold primeToPPart
  exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.ordProj_dvd m p))
    (Nat.pos_of_ne_zero (ne_of_gt (Nat.pos_of_dvd_of_pos (Nat.ordProj_dvd m p) (Nat.pos_of_ne_zero hm))))

theorem primeToPPart_not_dvd {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    ¬ p ∣ primeToPPart p m :=
  Nat.not_dvd_ordCompl hp hm

theorem dvd_primeToPPart_of_dvd_of_not_dvd {p m d : ℕ} (hp : p.Prime)
    (hdm : d ∣ m) (hndvd : ¬ p ∣ d) : d ∣ primeToPPart p m := by
  have hmul : p ^ (m.factorization p) * primeToPPart p m = m :=
    Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
  have hcop : Nat.Coprime d (p ^ (m.factorization p)) :=
    (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right _
  rw [← hmul] at hdm
  exact hcop.dvd_of_dvd_mul_left hdm

/-- **Tame Factorial Absorption Decomposition in `H*`:**
For any degree bound `D : ℕ`, setting `n = primeToPPart p D.factorial`, every nonzero coarse
infinitesimal `ε ∈ 𝔪_w(Hs) \ {0}` decomposes as `ε = liftZMod Hs p u * tHs ^ r * z ^ n` with
`u ≠ 0` and `0 < w(z) < 1`, while `n` is divisible by EVERY prime-to-`p` integer `1 ≤ d ≤ D`. -/
theorem exists_tame_root_decomp_primeToP_fact
    {Hs : Type u} [Field Hs] {ΓHs : Type v} [LinearOrderedCommGroupWithZero ΓHs]
    (vHs : Valuation Hs ΓHs) [HenselianLocalRing (ValRing vHs)]
    (p : ℕ) [hp : Fact p.Prime] [CharP Hs p]
    {tHs : Hs} (htHs0 : vHs tHs ≠ 0) (htHs_lt : Units.mk0 (vHs tHs) htHs0 < 1)
    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    (hHs_res : ∀ x : Hs, vHs x ≤ 1 → ∃ c : ZMod p, vHs (x - liftZMod Hs p c) < 1)
    (hHs_zgrp : ∀ (n : ℕ), 0 < n → ¬ p ∣ n →
      ∀ x : Hs, x ≠ 0 → ∃ (r : Fin n) (y : Hs), y ≠ 0 ∧ vHs x = vHs tHs ^ (r : ℕ) * vHs y ^ n)
    (D : ℕ) {ε : Hs}
    (hε0 : stdCoarsen vHs htHs0 htHs_lt hγ_max ε ≠ 0)
    (hε1 : stdCoarsen vHs htHs0 htHs_lt hγ_max ε < 1) :
    let n := primeToPPart p D.factorial
    0 < n ∧ ¬ p ∣ n ∧
    (∀ d : ℕ, 1 ≤ d → d ≤ D → ¬ p ∣ d → d ∣ n) ∧
    ∃ (r : Fin n) (u : ZMod p) (z : Hs),
      u ≠ 0 ∧ z ≠ 0 ∧
      stdCoarsen vHs htHs0 htHs_lt hγ_max z ≠ 0 ∧
      stdCoarsen vHs htHs0 htHs_lt hγ_max z < 1 ∧
      ε = liftZMod Hs p u * tHs ^ (r : ℕ) * z ^ n := by
  intro n
  have hfact_ne : D.factorial ≠ 0 := Nat.factorial_ne_zero D
  have hn_pos : 0 < n := primeToPPart_pos p hfact_ne
  have hn_ndvd : ¬ p ∣ n := primeToPPart_not_dvd hp.out hfact_ne
  have hdiv : ∀ d : ℕ, 1 ≤ d → d ≤ D → ¬ p ∣ d → d ∣ n := fun d hd1 hdD hnd =>
    dvd_primeToPPart_of_dvd_of_not_dvd hp.out (Nat.dvd_factorial hd1 hdD) hnd
  have hε_ne : ε ≠ 0 := (Valuation.ne_zero_iff (stdCoarsen vHs htHs0 htHs_lt hγ_max)).mp hε0
  obtain ⟨r, u, z, hu0, hz0, hε_eq⟩ :=
    exists_tame_root_decomp_of_zgroup vHs p htHs0 hHs_res hn_pos hn_ndvd
      (hHs_zgrp n hn_pos hn_ndvd) hε_ne
  obtain ⟨hwz0, hwz1⟩ :=
    tame_root_coarse_lt_one vHs p htHs0 htHs_lt hγ_max hu0 hz0 hε_eq hε1
  exact ⟨hn_pos, hn_ndvd, hdiv, r, u, z, hu0, hz0, hwz0, hwz1, hε_eq⟩

/-! ### Finite-Index $p$-th Power Coset Avoidance in $\mathcal{O}_{K_0}^\times \bmod t_K^R$ -/

section CosetAvoidance

variable {K₀ : Type u} [Field K₀] {ΓK : Type v} [LinearOrderedCommGroupWithZero ΓK]

private lemma zpow_val_lt_w11 (vK : Valuation K₀ ΓK) {tK : K₀}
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
    Units.val_lt_val.mpr hzpow
  calc ((((Units.mk0 (vK tK) htK0) ^ a * (Units.mk0 (vK tK) htK0) ^ (b - a) : ValGroup ΓK) : ΓK))
      = (((Units.mk0 (vK tK) htK0) ^ a : ValGroup ΓK) : ΓK) *
          (((Units.mk0 (vK tK) htK0) ^ (b - a) : ValGroup ΓK) : ΓK) := rfl
    _ < (((Units.mk0 (vK tK) htK0) ^ a : ValGroup ΓK) : ΓK) * 1 :=
          mul_lt_mul_of_pos_left hba_lt ha_pos
    _ = (((Units.mk0 (vK tK) htK0) ^ a : ValGroup ΓK) : ΓK) := mul_one _

private lemma zpow_val_le_w11 (vK : Valuation K₀ ΓK) {tK : K₀}
    (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1) {a b : ℤ} (hab : a ≤ b) :
    (((Units.mk0 (vK tK) htK0) ^ b : ValGroup ΓK) : ΓK) ≤
      (((Units.mk0 (vK tK) htK0) ^ a : ValGroup ΓK) : ΓK) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (zpow_val_lt_w11 vK htK0 htK1 hlt).le

private lemma val_pow_tK_eq_zpow (vK : Valuation K₀ ΓK) {tK : K₀} (htK0 : vK tK ≠ 0) (n : ℕ) :
    vK tK ^ n = (((Units.mk0 (vK tK) htK0) ^ (n : ℤ) : ValGroup ΓK) : ΓK) := by
  simp [zpow_natCast, Units.val_pow_eq_pow_val]

private lemma val_lt_tpow_iff_le_succ (vK : Valuation K₀ ΓK) {tK : K₀}
    (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ m : ValGroup ΓK))
    (n : ℕ) (a : K₀) :
    vK a < vK tK ^ n ↔ vK a ≤ vK tK ^ (n + 1) := by
  constructor
  · intro hlt
    by_cases ha0 : a = 0
    · rw [ha0, Valuation.map_zero]; exact zero_le
    · obtain ⟨m, hm⟩ := hgen a ha0
      rw [hm, val_pow_tK_eq_zpow vK htK0 n] at hlt
      rw [hm, val_pow_tK_eq_zpow vK htK0 (n + 1)]
      have hmn : (n : ℤ) < m := by
        by_contra hle; push Not at hle
        exact not_lt_of_ge (zpow_val_le_w11 vK htK0 htK1 hle) hlt
      exact zpow_val_le_w11 vK htK0 htK1 (by omega)
  · intro hle
    refine hle.trans_lt ?_
    rw [val_pow_tK_eq_zpow vK htK0 (n + 1), val_pow_tK_eq_zpow vK htK0 n]
    exact zpow_val_lt_w11 vK htK0 htK1 (by omega)

/-- Evaluate a length-`R` digit vector `c : Fin R → ZMod p` as a `tK`-adic polynomial in `K₀`. -/
def polyOfDigits (p : ℕ) [Fact p.Prime] [CharP K₀ p] (tK : K₀) {R : ℕ}
    (c : Fin R → ZMod p) : K₀ :=
  ∑ i : Fin R, liftZMod K₀ p (c i) * tK ^ (i : ℕ)

private lemma val_polyOfDigits_le_one (vK : Valuation K₀ ΓK) (p : ℕ) [hp : Fact p.Prime]
    [CharP K₀ p] {tK : K₀} (htK1 : vK tK < 1) {R : ℕ} (c : Fin R → ZMod p) :
    vK (polyOfDigits p tK c) ≤ 1 := by
  unfold polyOfDigits
  have hsum : ∀ (S : Finset (Fin R)), vK (∑ i ∈ S, liftZMod K₀ p (c i) * tK ^ (i : ℕ)) ≤ 1 := by
    intro S
    classical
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

private lemma val_polyOfDigits_eq_one_of_coeff0 (vK : Valuation K₀ ΓK) (p : ℕ) [hp : Fact p.Prime]
    [CharP K₀ p] {tK : K₀} (htK1 : vK tK < 1) {R : ℕ} (hR : 0 < R)
    (c : Fin R → ZMod p) (hc0 : c ⟨0, hR⟩ ≠ 0) :
    vK (polyOfDigits p tK c) = 1 := by
  classical
  unfold polyOfDigits
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hR⟩ : Fin R))]
  have hlead : vK (liftZMod K₀ p (c ⟨0, hR⟩) * tK ^ (0 : ℕ)) = 1 := by
    rw [pow_zero, mul_one]
    exact val_liftZMod_eq_one_of_ne_zero vK p hc0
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

/-- Every element `x ∈ ValRing vK` has an `R`-digit `tK`-adic expansion mod `tK ^ R`. -/
theorem exists_tK_expansion (vK : Valuation K₀ ΓK) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ m : ValGroup ΓK))
    (hres : ∀ x : K₀, vK x ≤ 1 → ∃ c : ZMod p, vK (x - liftZMod K₀ p c) < 1) :
    ∀ (R : ℕ) (x : K₀), vK x ≤ 1 →
      ∃ c : Fin R → ZMod p, vK (x - polyOfDigits p tK c) ≤ vK tK ^ R := by
  intro R
  induction R with
  | zero =>
    intro x hx
    refine ⟨Fin.elim0, ?_⟩
    simpa [polyOfDigits] using hx
  | succ R ih =>
    intro x hx
    obtain ⟨c0, hc0⟩ := hres x hx
    have hle_t : vK (x - liftZMod K₀ p c0) ≤ vK tK := by
      have h1 := (val_lt_tpow_iff_le_succ vK htK0 htK1 hgen 0 (x - liftZMod K₀ p c0)).mp
      rw [pow_zero, zero_add, pow_one] at h1
      exact h1 hc0
    have ht_ne : tK ≠ 0 := (Valuation.ne_zero_iff vK).mp htK0
    let y : K₀ := (x - liftZMod K₀ p c0) / tK
    have hvy : vK y ≤ 1 := by
      dsimp only [y]
      rw [map_div₀]
      exact (div_le_one₀ (zero_lt_iff.mpr htK0)).mpr hle_t
    obtain ⟨d, hd⟩ := ih y hvy
    let c : Fin (R + 1) → ZMod p := Fin.cons c0 d
    refine ⟨c, ?_⟩
    have hpoly : polyOfDigits p tK c = liftZMod K₀ p c0 + tK * polyOfDigits p tK d := by
      unfold polyOfDigits
      rw [Fin.sum_univ_succ]
      simp only [c, Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.cons_succ, Fin.val_succ,
        pow_succ', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    have hsub : x - polyOfDigits p tK c = tK * (y - polyOfDigits p tK d) := by
      rw [hpoly]
      dsimp only [y]
      field_simp [ht_ne]
      ring
    rw [hsub, Valuation.map_mul, pow_succ']
    exact mul_le_mul_of_nonneg_left hd zero_le

/-- Uniqueness of the `R`-digit `tK`-adic expansion mod `tK ^ R`. -/
theorem tK_expansion_unique (vK : Valuation K₀ ΓK) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    {R : ℕ} {c d : Fin R → ZMod p}
    (hle : vK (polyOfDigits p tK c - polyOfDigits p tK d) ≤ vK tK ^ R) :
    c = d := by
  classical
  by_contra hne
  have hex : ∃ k : ℕ, ∃ hk : k < R, c ⟨k, hk⟩ ≠ d ⟨k, hk⟩ := by
    by_contra hall; push Not at hall
    exact hne (funext fun i => hall i.1 i.2)
  let k := Nat.find hex
  obtain ⟨hkR, hck⟩ := Nat.find_spec hex
  have hlt_eq : ∀ j : Fin R, (j : ℕ) < k → c j = d j := by
    intro j hj
    by_contra hne_j
    exact Nat.find_min hex hj ⟨j.2, hne_j⟩
  have hdiff_eq : polyOfDigits p tK c - polyOfDigits p tK d =
      liftZMod K₀ p (c ⟨k, hkR⟩ - d ⟨k, hkR⟩) * tK ^ k +
      ∑ i ∈ Finset.univ.filter (fun j : Fin R => k < (j : ℕ)),
        liftZMod K₀ p (c i - d i) * tK ^ (i : ℕ) := by
    unfold polyOfDigits
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin R,
        liftZMod K₀ p (c i) * tK ^ (i : ℕ) - liftZMod K₀ p (d i) * tK ^ (i : ℕ) =
        liftZMod K₀ p (c i - d i) * tK ^ (i : ℕ) := fun i => by rw [map_sub]; ring
    simp_rw [hterm]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin R => k < (j : ℕ))]
    rw [add_comm]
    congr 1
    rw [Finset.sum_eq_single (⟨k, hkR⟩ : Fin R)]
    · intro j hj hjk
      have hj_le : (j : ℕ) ≤ k := Nat.le_of_not_lt (Finset.mem_filter.mp hj).2
      have hj_lt : (j : ℕ) < k := lt_of_le_of_ne hj_le (fun h => hjk (Fin.ext h))
      rw [hlt_eq j hj_lt, sub_self, map_zero, zero_mul]
    · intro hnot
      exfalso; apply hnot
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.not_lt.mpr le_rfl⟩
  have hlead_val : vK (liftZMod K₀ p (c ⟨k, hkR⟩ - d ⟨k, hkR⟩) * tK ^ k) = vK tK ^ k := by
    rw [Valuation.map_mul, Valuation.map_pow,
      val_liftZMod_eq_one_of_ne_zero vK p (sub_ne_zero.mpr hck), one_mul]
  have htail_lt : vK (∑ i ∈ Finset.univ.filter (fun j : Fin R => k < (j : ℕ)),
      liftZMod K₀ p (c i - d i) * tK ^ (i : ℕ)) < vK tK ^ k := by
    have hS : ∀ (S : Finset (Fin R)), (∀ i ∈ S, k < (i : ℕ)) →
        vK (∑ i ∈ S, liftZMod K₀ p (c i - d i) * tK ^ (i : ℕ)) < vK tK ^ k := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simpa using pow_pos (zero_lt_iff.mpr htK0) k
      | insert a s ha ih =>
        intro hgt
        rw [Finset.sum_insert ha]
        refine (vK.map_add _ _).trans_lt (max_lt ?_ (ih fun i hi => hgt i (Finset.mem_insert_of_mem hi)))
        rw [Valuation.map_mul, Valuation.map_pow]
        have hca : vK (liftZMod K₀ p (c a - d a)) ≤ 1 := by
          by_cases h0 : c a - d a = 0
          · rw [h0, map_zero, Valuation.map_zero]; exact zero_le
          · exact (val_liftZMod_eq_one_of_ne_zero vK p h0).le
        have hpow_lt : vK tK ^ (a : ℕ) < vK tK ^ k := by
          rw [val_pow_tK_eq_zpow vK htK0, val_pow_tK_eq_zpow vK htK0]
          exact zpow_val_lt_w11 vK htK0 htK1 (Int.ofNat_lt.mpr (hgt a (Finset.mem_insert_self a s)))
        calc vK (liftZMod K₀ p (c a - d a)) * vK tK ^ (a : ℕ)
            ≤ 1 * vK tK ^ (a : ℕ) := mul_le_mul_of_nonneg_right hca zero_le
          _ = vK tK ^ (a : ℕ) := one_mul _
          _ < vK tK ^ k := hpow_lt
    exact hS _ fun i hi => (Finset.mem_filter.mp hi).2
  have hval_diff : vK (polyOfDigits p tK c - polyOfDigits p tK d) = vK tK ^ k := by
    rw [hdiff_eq, vK.map_add_of_distinct_val (htail_lt.trans_eq hlead_val.symm).ne',
      max_eq_left (htail_lt.trans_eq hlead_val.symm).le, hlead_val]
  rw [hval_diff, val_pow_tK_eq_zpow vK htK0 k, val_pow_tK_eq_zpow vK htK0 R] at hle
  exact not_lt_of_ge hle (zpow_val_lt_w11 vK htK0 htK1 (Int.ofNat_lt.mpr hkR))

/-- Every `p`-th power `x ^ p` (`vK x ≤ 1`) has zero digits at all indices not divisible by `p`
in its `R`-digit `tK`-adic expansion mod `tK ^ R`. -/
theorem pow_prime_expansion_nonmult_zero (vK : Valuation K₀ ΓK) (p : ℕ) [hp : Fact p.Prime]
    [CharP K₀ p] {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ m : ValGroup ΓK))
    (hres : ∀ x : K₀, vK x ≤ 1 → ∃ c : ZMod p, vK (x - liftZMod K₀ p c) < 1)
    {R : ℕ} {x : K₀} (hx : vK x ≤ 1) {c : Fin R → ZMod p}
    (hc : vK (x ^ p - polyOfDigits p tK c) ≤ vK tK ^ R) :
    ∀ i : Fin R, ¬ p ∣ (i : ℕ) → c i = 0 := by
  classical
  obtain ⟨d, hd⟩ := exists_tK_expansion vK p htK0 htK1 hgen hres R x hx
  have hxp_sub : vK (x ^ p - polyOfDigits p tK d ^ p) ≤ vK tK ^ R := by
    rw [← sub_pow_char, Valuation.map_pow]
    have hpow := pow_le_pow_left₀ zero_le hd p
    rw [← pow_mul] at hpow
    refine hpow.trans ?_
    rw [val_pow_tK_eq_zpow vK htK0, val_pow_tK_eq_zpow vK htK0]
    exact zpow_val_le_w11 vK htK0 htK1 (by exact_mod_cast Nat.le_mul_of_pos_right R hp.out.pos)
  let e : Fin R → ZMod p := fun i =>
    if h : p ∣ (i : ℕ) then d ⟨(i : ℕ) / p, (Nat.div_le_self _ _).trans_lt i.2⟩ else 0
  have hpoly_dp : vK (polyOfDigits p tK d ^ p - polyOfDigits p tK e) ≤ vK tK ^ R := by
    have hdp_eq : polyOfDigits p tK d ^ p =
        ∑ j : Fin R, liftZMod K₀ p (d j) * tK ^ (p * (j : ℕ)) := by
      unfold polyOfDigits
      rw [sum_pow_char]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, ← map_pow, ZMod.pow_card, ← pow_mul, mul_comm (j : ℕ) p]
    have he_eq : polyOfDigits p tK e =
        ∑ j ∈ Finset.univ.filter (fun j : Fin R => p * (j : ℕ) < R),
          liftZMod K₀ p (d j) * tK ^ (p * (j : ℕ)) := by
      unfold polyOfDigits
      have h1 : ∑ i : Fin R, liftZMod K₀ p (e i) * tK ^ (i : ℕ) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin R => p ∣ (i : ℕ)),
            liftZMod K₀ p (e i) * tK ^ (i : ℕ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin R => p ∣ (i : ℕ))]
        have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin R => ¬ p ∣ (i : ℕ)),
            liftZMod K₀ p (e i) * tK ^ (i : ℕ) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hnd : ¬ p ∣ (i : ℕ) := (Finset.mem_filter.mp hi).2
          simp [e, hnd]
        rw [hzero, add_zero]
      rw [h1]
      refine Finset.sum_nbij (fun i => ⟨(i : ℕ) / p, (Nat.div_le_self _ _).trans_lt i.2⟩) ?_ ?_ ?_ ?_
      · intro i hi
        have hdvd : p ∣ (i : ℕ) := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change p * ((i : ℕ) / p) < R
        rw [Nat.mul_div_cancel' hdvd]
        exact i.2
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1d : p ∣ (i₁ : ℕ) := (Finset.mem_filter.mp hi₁).2
        have h2d : p ∣ (i₂ : ℕ) := (Finset.mem_filter.mp hi₂).2
        have hdiv_eq : (i₁ : ℕ) / p = (i₂ : ℕ) / p := congrArg Fin.val heq
        apply Fin.ext
        rw [← Nat.mul_div_cancel' h1d, ← Nat.mul_div_cancel' h2d, hdiv_eq]
      · intro j hj
        have hlt : p * (j : ℕ) < R := (Finset.mem_filter.mp hj).2
        refine ⟨⟨p * (j : ℕ), hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, dvd_mul_right p _⟩, ?_⟩
        apply Fin.ext
        change (p * (j : ℕ)) / p = (j : ℕ)
        exact Nat.mul_div_cancel_left (j : ℕ) hp.out.pos
      · intro i hi
        have hdvd : p ∣ (i : ℕ) := (Finset.mem_filter.mp hi).2
        simp only [e, hdvd, ↓reduceDIte]
        change liftZMod K₀ p (d ⟨(i : ℕ) / p, _⟩) * tK ^ (i : ℕ) =
          liftZMod K₀ p (d ⟨(i : ℕ) / p, _⟩) * tK ^ (p * ((i : ℕ) / p))
        rw [Nat.mul_div_cancel' hdvd]
    rw [hdp_eq, he_eq]
    have hsplit : ∑ j : Fin R, liftZMod K₀ p (d j) * tK ^ (p * (j : ℕ)) -
        ∑ j ∈ Finset.univ.filter (fun j : Fin R => p * (j : ℕ) < R),
          liftZMod K₀ p (d j) * tK ^ (p * (j : ℕ)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin R => ¬ p * (j : ℕ) < R),
          liftZMod K₀ p (d j) * tK ^ (p * (j : ℕ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin R => p * (j : ℕ) < R)]
      ring
    rw [hsplit]
    have hS : ∀ (S : Finset (Fin R)), (∀ j ∈ S, R ≤ p * (j : ℕ)) →
        vK (∑ j ∈ S, liftZMod K₀ p (d j) * tK ^ (p * (j : ℕ))) ≤ vK tK ^ R := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hge
        rw [Finset.sum_insert ha]
        refine (vK.map_add _ _).trans (max_le ?_ (ih fun j hj => hge j (Finset.mem_insert_of_mem hj)))
        rw [Valuation.map_mul, Valuation.map_pow]
        have hda : vK (liftZMod K₀ p (d a)) ≤ 1 := by
          by_cases h0 : d a = 0
          · rw [h0, map_zero, Valuation.map_zero]; exact zero_le
          · exact (val_liftZMod_eq_one_of_ne_zero vK p h0).le
        have hpow_le : vK tK ^ (p * (a : ℕ)) ≤ vK tK ^ R := by
          rw [val_pow_tK_eq_zpow vK htK0, val_pow_tK_eq_zpow vK htK0]
          exact zpow_val_le_w11 vK htK0 htK1 (Int.ofNat_le.mpr (hge a (Finset.mem_insert_self a s)))
        calc vK (liftZMod K₀ p (d a)) * vK tK ^ (p * (a : ℕ))
            ≤ 1 * vK tK ^ R := mul_le_mul hda hpow_le zero_le zero_le
          _ = vK tK ^ R := one_mul _
    exact hS _ fun j hj => Nat.le_of_not_lt (Finset.mem_filter.mp hj).2
  have hce : vK (polyOfDigits p tK c - polyOfDigits p tK e) ≤ vK tK ^ R := by
    have hsp : polyOfDigits p tK c - polyOfDigits p tK e =
        -(x ^ p - polyOfDigits p tK c) + (x ^ p - polyOfDigits p tK d ^ p) +
        (polyOfDigits p tK d ^ p - polyOfDigits p tK e) := by ring
    rw [hsp]
    refine (vK.map_add _ _).trans (max_le ((vK.map_add _ _).trans (max_le ?_ hxp_sub)) hpoly_dp)
    rwa [Valuation.map_neg]
  have hceq : c = e := tK_expansion_unique vK p htK0 htK1 hce
  intro i hnd
  rw [hceq]
  simp [e, hnd]

/-- **Constructive Finite-Index $p$-th Power Coset Avoidance in $\mathcal{O}_{K_0}^\times \bmod t_K^R$:**
For EVERY prime `p`, EVERY char-`p` rank-1 DVR `(K₀, vK, tK)` with residue field `𝔽_p`, and EVERY
finite list `vs : List K₀` of valuation units (`∀ u ∈ vs, vK u = 1`), there exist `R ≥ 1` and a
unit `η : K₀` (`vK η = 1`) such that for EVERY `u ∈ vs` and EVERY `x : K₀` with `vK x ≤ 1`:
$$v_K(t_K)^R < v_K(x^p - u \cdot \eta)$$
(i.e. NO `u * η` is a `p`-th power modulo `t_K ^ R`!). -/
theorem exists_unit_avoiding_pth_powers_mod_tpow
    (vK : Valuation K₀ ΓK) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ m : ValGroup ΓK))
    (hres : ∀ x : K₀, vK x ≤ 1 → ∃ c : ZMod p, vK (x - liftZMod K₀ p c) < 1)
    (vs : List K₀) (hvs : ∀ u ∈ vs, vK u = 1) :
    ∃ (R : ℕ) (η : K₀), 1 ≤ R ∧ vK η = 1 ∧
      ∀ u ∈ vs, ∀ x : K₀, vK x ≤ 1 → vK tK ^ R < vK (x ^ p - u * η) := by
  classical
  let k : ℕ := vs.length + 1
  let R : ℕ := p * k + 1
  have hR_pos : 0 < R := by dsimp only [R]; omega
  -- `U_R`: unit digit vectors (`c 0 ≠ 0`), `P_R`: `p`-th power digit vectors (`c 0 ≠ 0 ∧ ∀ i, ¬ p ∣ i → c i = 0`)
  let U_R : Finset (Fin R → ZMod p) := Finset.univ.filter (fun c => c ⟨0, hR_pos⟩ ≠ 0)
  let P_R : Finset (Fin R → ZMod p) := U_R.filter (fun c => ∀ i : Fin R, ¬ p ∣ (i : ℕ) → c i = 0)
  -- Exact truncation map `trunc : {x | vK x ≤ 1} → (Fin R → ZMod p)`
  let trunc (x : K₀) (hx : vK x ≤ 1) : Fin R → ZMod p :=
    Classical.choose (exists_tK_expansion vK p htK0 htK1 hgen hres R x hx)
  have htrunc_spec : ∀ (x : K₀) (hx : vK x ≤ 1),
      vK (x - polyOfDigits p tK (trunc x hx)) ≤ vK tK ^ R :=
    fun x hx => Classical.choose_spec (exists_tK_expansion vK p htK0 htK1 hgen hres R x hx)
  -- Multiplication by a unit `u` (`vK u = 1`) induces a bijection on `U_R`!
  have hmul_val : ∀ (u : K₀), vK u = 1 → ∀ c : Fin R → ZMod p,
      vK (u * polyOfDigits p tK c) ≤ 1 := fun u hu c => by
    rw [Valuation.map_mul, hu, one_mul]
    exact val_polyOfDigits_le_one vK p htK1 c
  let mulMod (u : K₀) (hu : vK u = 1) (c : Fin R → ZMod p) : Fin R → ZMod p :=
    trunc (u * polyOfDigits p tK c) (hmul_val u hu c)
  have hmulMod_mem : ∀ (u : K₀) (hu : vK u = 1) (c : Fin R → ZMod p),
      c ∈ U_R → mulMod u hu c ∈ U_R := by
    intro u hu c hc
    have hc0 : c ⟨0, hR_pos⟩ ≠ 0 := (Finset.mem_filter.mp hc).2
    have hv_prod : vK (u * polyOfDigits p tK c) = 1 := by
      rw [Valuation.map_mul, hu, one_mul]
      exact val_polyOfDigits_eq_one_of_coeff0 vK p htK1 hR_pos c hc0
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => ?_⟩
    -- If coeff 0 of `mulMod u hu c` is 0, then `vK (polyOfDigits (mulMod u hu c)) < 1`,
    -- contradicting `vK (u * polyOfDigits c - polyOfDigits (mulMod u hu c)) ≤ vK tK ^ R < 1`!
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
    have hu_ne : u ≠ 0 := (Valuation.ne_zero_iff vK).mp (by rw [hu]; exact one_ne_zero)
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
  -- Cardinality comparison: `U_R.card = (p - 1) * p ^ (p * k)` and `P_R.card = (p - 1) * p ^ k`!
  have hU_card : U_R.card = (p - 1) * p ^ (p * k) := by
    let e : (Fin R → ZMod p) ≃ ZMod p × (Fin (p * k) → ZMod p) :=
      { toFun := fun c => (c ⟨0, hR_pos⟩, fun j => c ⟨j.1 + 1, by dsimp only [R]; omega⟩)
        invFun := fun ⟨c0, tail⟩ i => if h : i.1 = 0 then c0 else tail ⟨i.1 - 1, by dsimp only [R]; omega⟩
        left_inv := fun c => by
          ext i
          by_cases h : i.1 = 0
          · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext h.symm
          · simp only [h, ↓reduceDIte]; congr 1
            apply Fin.ext; dsimp only; omega
        right_inv := fun ⟨c0, tail⟩ => by
          ext
          · simp
          · rename_i j; simp }
    have hbij : U_R.card = (Finset.univ.filter (fun a : ZMod p => a ≠ 0) ×ˢ
        (Finset.univ : Finset (Fin (p * k) → ZMod p))).card := by
      refine Finset.card_bij (fun c _ => e c) ?_ ?_ ?_
      · intro c hc
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩,
          Finset.mem_univ _⟩
      · intro c₁ _ c₂ _ heq; exact e.injective heq
      · intro x hx
        refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hx0 := (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2
        simpa [e] using hx0
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card p]
    have hnz : (Finset.univ.filter (fun a : ZMod p => a ≠ 0)).card = p - 1 := by
      rw [show Finset.univ.filter (fun a : ZMod p => a ≠ 0) = Finset.univ.erase 0 by ext a; simp,
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card p]
    rw [hnz]
  have hP_card_le : P_R.card ≤ (p - 1) * p ^ k := by
    -- Inject `P_R` into `(ZMod p \ {0}) × (Fin k → ZMod p)` via `c ↦ (c 0, j ↦ c (p * (j + 1)))`!
    let f : (Fin R → ZMod p) → ZMod p × (Fin k → ZMod p) :=
      fun c => (c ⟨0, hR_pos⟩, fun j => c ⟨p * (j.1 + 1), by
        have hj : j.1 + 1 ≤ k := j.2
        have : p * (j.1 + 1) ≤ p * k := Nat.mul_le_mul_left p hj
        dsimp only [R]; omega⟩)
    have hcard : P_R.card ≤
        (Finset.univ.filter (fun a : ZMod p => a ≠ 0) ×ˢ
          (Finset.univ : Finset (Fin k → ZMod p))).card :=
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
        have ht : ∀ j : Fin k, c₁ ⟨p * (j.1 + 1), _⟩ = c₂ ⟨p * (j.1 + 1), _⟩ := fun j =>
          congrFun (congrArg Prod.snd heq) j
        ext i
        by_cases hdvd : p ∣ (i : ℕ)
        · obtain ⟨q, hq⟩ := hdvd
          cases q with
          | zero =>
            have hi0 : i = ⟨0, hR_pos⟩ := Fin.ext (by simpa using hq)
            rw [hi0]; exact h0
          | succ q' =>
            have hq_lt : q' < k := by
              have hiR : p * (q' + 1) < p * k + 1 := by rw [← hq]; exact i.2
              have : p * (q' + 1) ≤ p * k := Nat.lt_succ_iff.mp hiR
              have : q' + 1 ≤ k := Nat.le_of_mul_le_mul_left this hp.out.pos
              omega
            have hi_eq : i = ⟨p * (q' + 1), by
              have : p * (q' + 1) ≤ p * k := Nat.mul_le_mul_left p hq_lt
              dsimp only [R]; omega⟩ := Fin.ext hq
            rw [hi_eq]; exact ht ⟨q', hq_lt⟩
        · rw [h1 i hdvd, h2 i hdvd])
    refine hcard.trans_eq ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card p]
    have hnz : (Finset.univ.filter (fun a : ZMod p => a ≠ 0)).card = p - 1 := by
      rw [show Finset.univ.filter (fun a : ZMod p => a ≠ 0) = Finset.univ.erase 0 by ext a; simp,
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card p]
    rw [hnz]
  -- Bad set `B`: all `c ∈ U_R` such that SOME `u ∈ vs` has `mulMod u c ∈ P_R`
  let B : Finset (Fin R → ZMod p) :=
    (Finset.univ : Finset (Fin vs.length)).biUnion fun idx =>
      U_R.filter (fun c => mulMod (vs.get idx) (hvs _ (List.get_mem vs idx)) c ∈ P_R)
  have hB_card_le : B.card ≤ vs.length * P_R.card := by
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ idx : Fin vs.length,
          (U_R.filter (fun c => mulMod (vs.get idx) (hvs _ (List.get_mem vs idx)) c ∈ P_R)).card
        ≤ ∑ _idx : Fin vs.length, P_R.card := Finset.sum_le_sum fun idx _ =>
          Finset.card_le_card_of_injOn (mulMod (vs.get idx) (hvs _ (List.get_mem vs idx)))
            (fun c hc => Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hc)).2)
            (fun c₁ _ c₂ _ h => hmulMod_inj (vs.get idx) (hvs _ (List.get_mem vs idx)) h)
      _ = vs.length * P_R.card := by simp
  have hlt_card : B.card < U_R.card := by
    have hp1 : 0 < p - 1 := by have := hp.out.two_le; omega
    have hpow_gt : vs.length < p ^ ((p - 1) * k) := by
      have h2k : vs.length < 2 ^ k := by
        dsimp only [k]
        exact (Nat.lt_succ_self vs.length).trans (Nat.lt_two_pow_self)
      have hle1 : k ≤ (p - 1) * k := Nat.le_mul_of_pos_left k hp1
      have hle2 : 2 ^ k ≤ 2 ^ ((p - 1) * k) := Nat.pow_le_pow_right (by omega) hle1
      have hle3 : 2 ^ ((p - 1) * k) ≤ p ^ ((p - 1) * k) := Nat.pow_le_pow_left hp.out.two_le _
      omega
    have hpk_split : p ^ (p * k) = p ^ ((p - 1) * k) * p ^ k := by
      rw [← pow_add]
      congr 1
      have := hp.out.one_le
      calc p * k = (p - 1 + 1) * k := by rw [Nat.sub_add_cancel this]
        _ = (p - 1) * k + k := by ring
    calc B.card
        ≤ vs.length * P_R.card := hB_card_le
      _ ≤ vs.length * ((p - 1) * p ^ k) := Nat.mul_le_mul_left _ hP_card_le
      _ < p ^ ((p - 1) * k) * ((p - 1) * p ^ k) :=
          Nat.mul_lt_mul_of_pos_right hpow_gt (Nat.mul_pos hp1 (pow_pos hp.out.pos k))
      _ = (p - 1) * p ^ (p * k) := by rw [hpk_split]; ring
      _ = U_R.card := hU_card.symm
  have hnonempty : (U_R \ B).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hsub : U_R ⊆ B := Finset.sdiff_eq_empty_iff_subset.mp hempty
    exact not_le_of_gt hlt_card (Finset.card_le_card hsub)
  obtain ⟨c_η, hc_η_mem⟩ := hnonempty
  have hc_η_U : c_η ∈ U_R := (Finset.mem_sdiff.mp hc_η_mem).1
  have hc_η_notB : c_η ∉ B := (Finset.mem_sdiff.mp hc_η_mem).2
  let η : K₀ := polyOfDigits p tK c_η
  have hvη : vK η = 1 :=
    val_polyOfDigits_eq_one_of_coeff0 vK p htK1 hR_pos c_η (Finset.mem_filter.mp hc_η_U).2
  refine ⟨R, η, by dsimp only [R]; omega, hvη, fun u hu x hx => ?_⟩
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
    Finset.mem_filter.mpr ⟨hc_η_U, hmemP⟩⟩)

end CosetAvoidance

end CoarseZGroupAndCosetAvoidance

/-! ## Section 2: Case A Uniform Valuation Bound & Case B Eisenstein Specialization Killing over `K₀` -/

section CaseACaseBKillingOverK0

variable {K₀ : Type u} [Field K₀] {ΓK : Type v} [LinearOrderedCommGroupWithZero ΓK]

/-- Sequential `tK`-adic completeness of `ValRing vK` (satisfied by `𝔽_p((t))` = `LaurentSeries (ZMod p)`). -/
def IsTComplete (vK : Valuation K₀ ΓK) (tK : K₀) : Prop :=
  ∀ s : ℕ → K₀, (∀ n, vK (s n) ≤ 1) →
    (∀ n, vK (s (n + 1) - s n) ≤ vK tK ^ n) →
    ∃ x : K₀, vK x ≤ 1 ∧ ∀ n, vK (x - s n) ≤ vK tK ^ n

/-- Every polynomial with `ValRing vK`-coefficients is `1`-Lipschitz on `ValRing vK`. -/
theorem poly_eval_sub_val_le (vK : Valuation K₀ ΓK) (f : Polynomial K₀)
    (hf : ∀ i, vK (f.coeff i) ≤ 1) {a b : K₀} (ha : vK a ≤ 1) (hb : vK b ≤ 1) :
    vK (f.eval a - f.eval b) ≤ vK (a - b) := by
  have hpow : ∀ k : ℕ, vK (a ^ k - b ^ k) ≤ vK (a - b) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsp : a ^ (k + 1) - b ^ (k + 1) = (a - b) * a ^ k + b * (a ^ k - b ^ k) := by ring
      rw [hsp]
      refine (vK.map_add _ _).trans (max_le ?_ ?_)
      · rw [Valuation.map_mul, Valuation.map_pow]
        simpa using mul_le_mul_of_nonneg_left (pow_le_one' ha k) (zero_le : (0 : ΓK) ≤ vK (a - b))
      · rw [Valuation.map_mul]
        calc vK b * vK (a ^ k - b ^ k) ≤ 1 * vK (a - b) := mul_le_mul hb ih zero_le zero_le
          _ = vK (a - b) := one_mul _
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def,
    ← Finset.sum_sub_distrib]
  have hS : ∀ S : Finset ℕ,
      vK (∑ i ∈ S, (f.coeff i * a ^ i - f.coeff i * b ^ i)) ≤ vK (a - b) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      refine (vK.map_add _ _).trans (max_le ?_ ih)
      have hfac : f.coeff j * a ^ j - f.coeff j * b ^ j = f.coeff j * (a ^ j - b ^ j) := by ring
      rw [hfac, Valuation.map_mul]
      calc vK (f.coeff j) * vK (a ^ j - b ^ j)
          ≤ 1 * vK (a - b) := mul_le_mul (hf j) (hpow j) zero_le zero_le
        _ = vK (a - b) := one_mul _
  exact hS f.support

/-- Every root `x ∈ K₀` of a monic polynomial with `ValRing vK`-coefficients lies in `ValRing vK`. -/
theorem val_le_one_of_monic_root (vK : Valuation K₀ ΓK) (f : Polynomial K₀)
    (hmonic : f.Monic) (hf : ∀ i, vK (f.coeff i) ≤ 1) {x : K₀} (hx : f.eval x = 0) :
    vK x ≤ 1 := by
  by_contra hgt
  push Not at hgt
  let d := f.natDegree
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmonic hd0
    rw [hf1, Polynomial.eval_one] at hx
    exact one_ne_zero hx
  have hlead : vK (x ^ d) = vK x ^ d := Valuation.map_pow vK x d
  have hrest_lt : vK (∑ i ∈ Finset.range d, f.coeff i * x ^ i) < vK x ^ d := by
    have hS : ∀ (S : Finset ℕ), (∀ i ∈ S, i < d) →
        vK (∑ i ∈ S, f.coeff i * x ^ i) < vK x ^ d := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty => intro _; simpa using pow_pos (zero_lt_one.trans hgt) d
      | insert j s hj ih =>
        intro hlt
        rw [Finset.sum_insert hj]
        refine (vK.map_add _ _).trans_lt (max_lt ?_ (ih fun i hi => hlt i (Finset.mem_insert_of_mem hi)))
        rw [Valuation.map_mul, Valuation.map_pow]
        have hjd : j < d := hlt j (Finset.mem_insert_self j s)
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hjd
        have hpow_lt : vK x ^ j < vK x ^ d := by
          rw [hk, pow_succ, pow_add, mul_assoc]
          have h1 : 1 < vK x ^ k * vK x := by
            calc (1 : ΓK) = 1 * 1 := (one_mul 1).symm
              _ < 1 * vK x := mul_lt_mul_of_pos_left hgt zero_lt_one
              _ ≤ vK x ^ k * vK x := mul_le_mul_of_nonneg_right (one_le_pow₀ hgt.le) zero_le
          simpa using mul_lt_mul_of_pos_left h1 (pow_pos (zero_lt_one.trans hgt) j)
        calc vK (f.coeff j) * vK x ^ j ≤ 1 * vK x ^ j := mul_le_mul_of_nonneg_right (hf j) zero_le
          _ = vK x ^ j := one_mul _
          _ < vK x ^ d := hpow_lt
    exact hS _ fun i hi => Finset.mem_range.mp hi
  have heval_split : f.eval x = x ^ d + ∑ i ∈ Finset.range d, f.coeff i * x ^ i := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hmonic.coeff_natDegree, one_mul, add_comm]
  have hval_eval : vK (f.eval x) = vK x ^ d := by
    rw [heval_split, vK.map_add_of_distinct_val (by rw [hlead]; exact hrest_lt.ne'),
      max_eq_left (by rw [hlead]; exact hrest_lt.le), hlead]
  rw [hx, Valuation.map_zero] at hval_eval
  exact (pow_pos (zero_lt_one.trans hgt) d).ne hval_eval

/-- **Case A Uniform Lower Bound (Pure Algebraic König-Tree Proof over Complete `𝔽_p`-Residue DVR):**
For ANY polynomial `hbar : Polynomial K₀` with `ValRing vK`-coefficients having NO root in
`ValRing vK`, there exists `M : ℕ` such that `vK tK ^ M ≤ vK (hbar.eval x)` for EVERY `x ∈ ValRing vK`! -/
theorem caseA_rootFree_uniform_val_bound
    (vK : Valuation K₀ ΓK) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ m : ValGroup ΓK))
    (hres : ∀ x : K₀, vK x ≤ 1 → ∃ c : ZMod p, vK (x - liftZMod K₀ p c) < 1)
    (hcomp : IsTComplete vK tK)
    (hbar : Polynomial K₀) (hhbar_int : ∀ i, vK (hbar.coeff i) ≤ 1)
    (hno_root : ∀ x : K₀, vK x ≤ 1 → hbar.eval x ≠ 0) :
    ∃ M : ℕ, ∀ x : K₀, vK x ≤ 1 → vK tK ^ M ≤ vK (hbar.eval x) := by
  classical
  by_contra hnot
  push Not at hnot
  let Extensible (n : ℕ) (c : Fin n → ZMod p) : Prop :=
    ∀ M : ℕ, ∃ x : K₀, vK x ≤ 1 ∧ vK (x - polyOfDigits p tK c) ≤ vK tK ^ n ∧
      vK (hbar.eval x) < vK tK ^ M
  have hbase : Extensible 0 Fin.elim0 := fun M => by
    obtain ⟨x, hx1, hlt⟩ := hnot M
    refine ⟨x, hx1, ?_, hlt⟩
    simpa [polyOfDigits] using hx1
  have hstep : ∀ (n : ℕ) (c : Fin n → ZMod p), Extensible n c →
      ∃ d : ZMod p, Extensible (n + 1) (Fin.snoc c d) := by
    intro n c hExt
    by_contra hnone
    push Not at hnone
    have hbad : ∀ d : ZMod p, ∃ M : ℕ, ∀ x : K₀, vK x ≤ 1 →
        vK (x - polyOfDigits p tK (Fin.snoc c d)) ≤ vK tK ^ (n + 1) →
        vK tK ^ M ≤ vK (hbar.eval x) := fun d => by
      have hd := hnone d
      dsimp only [Extensible] at hd
      push Not at hd
      exact hd
    choose M_of hM_of using hbad
    let M_max : ℕ := Finset.univ.sup M_of
    obtain ⟨x, hx1, hxc, hxlt⟩ := hExt M_max
    have ht_ne : tK ≠ 0 := (Valuation.ne_zero_iff vK).mp htK0
    let q : K₀ := (x - polyOfDigits p tK c) / tK ^ n
    have hvq : vK q ≤ 1 := by
      dsimp only [q]
      rw [map_div₀, Valuation.map_pow]
      exact (div_le_one₀ (pow_pos (zero_lt_iff.mpr htK0) n)).mpr hxc
    obtain ⟨d, hd⟩ := hres q hvq
    have hle_t : vK (q - liftZMod K₀ p d) ≤ vK tK := by
      have h1 := (val_lt_tpow_iff_le_succ vK htK0 htK1 hgen 0 (q - liftZMod K₀ p d)).mp
      rw [pow_zero, zero_add, pow_one] at h1
      exact h1 hd
    have hpoly_snoc : polyOfDigits p tK (Fin.snoc c d) =
        polyOfDigits p tK c + liftZMod K₀ p d * tK ^ n := by
      unfold polyOfDigits
      rw [Fin.sum_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]
    have hsub_snoc : x - polyOfDigits p tK (Fin.snoc c d) =
        (q - liftZMod K₀ p d) * tK ^ n := by
      rw [hpoly_snoc]
      dsimp only [q]
      field_simp [pow_ne_zero n ht_ne]
      ring
    have hxc_next : vK (x - polyOfDigits p tK (Fin.snoc c d)) ≤ vK tK ^ (n + 1) := by
      rw [hsub_snoc, Valuation.map_mul, Valuation.map_pow, pow_succ']
      exact mul_le_mul_of_nonneg_right hle_t zero_le
    have hge := hM_of d x hx1 hxc_next
    have hle_M : vK tK ^ M_max ≤ vK tK ^ (M_of d) := by
      rw [val_pow_tK_eq_zpow vK htK0, val_pow_tK_eq_zpow vK htK0]
      exact zpow_val_le_w11 vK htK0 htK1
        (Int.ofNat_le.mpr (Finset.le_sup (f := M_of) (Finset.mem_univ d)))
    exact not_lt_of_ge (hle_M.trans hge) hxlt
  -- Construct an infinite extensible branch by recursion on `n`
  let branch : (n : ℕ) → { c : Fin n → ZMod p // Extensible n c } :=
    Nat.rec ⟨Fin.elim0, hbase⟩ fun n ⟨c, hc⟩ =>
      ⟨Fin.snoc c (Classical.choose (hstep n c hc)), Classical.choose_spec (hstep n c hc)⟩
  let s : ℕ → K₀ := fun n => polyOfDigits p tK (branch n).1
  have hs_le1 : ∀ n, vK (s n) ≤ 1 := fun n => val_polyOfDigits_le_one vK p htK1 (branch n).1
  have hs_cauchy : ∀ n, vK (s (n + 1) - s n) ≤ vK tK ^ n := by
    intro n
    dsimp only [s, branch]
    have hpoly_snoc : polyOfDigits p tK (Fin.snoc (branch n).1
        (Classical.choose (hstep n (branch n).1 (branch n).2))) =
        polyOfDigits p tK (branch n).1 +
          liftZMod K₀ p (Classical.choose (hstep n (branch n).1 (branch n).2)) * tK ^ n := by
      unfold polyOfDigits
      rw [Fin.sum_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]
    change vK (polyOfDigits p tK (Fin.snoc (branch n).1
        (Classical.choose (hstep n (branch n).1 (branch n).2))) -
        polyOfDigits p tK (branch n).1) ≤ vK tK ^ n
    rw [hpoly_snoc, add_sub_cancel_left, Valuation.map_mul, Valuation.map_pow]
    have hc_le : vK (liftZMod K₀ p (Classical.choose (hstep n (branch n).1 (branch n).2))) ≤ 1 := by
      by_cases h0 : Classical.choose (hstep n (branch n).1 (branch n).2) = 0
      · rw [h0, map_zero, Valuation.map_zero]; exact zero_le
      · exact (val_liftZMod_eq_one_of_ne_zero vK p h0).le
    simpa using mul_le_mul_of_nonneg_right hc_le (zero_le : (0 : ΓK) ≤ vK tK ^ n)
  obtain ⟨x, hx1, hx_lim⟩ := hcomp s hs_le1 hs_cauchy
  have hval_le_all : ∀ n : ℕ, vK (hbar.eval x) ≤ vK tK ^ n := by
    intro n
    obtain ⟨xn, hxn1, hxns, hxn_lt⟩ := (branch n).2 n
    have hdiff_x : vK (x - xn) ≤ vK tK ^ n := by
      have hsp : x - xn = (x - s n) - (xn - s n) := by ring
      rw [hsp]
      exact (vK.map_sub _ _).trans (max_le (hx_lim n) hxns)
    have hlip : vK (hbar.eval x - hbar.eval xn) ≤ vK tK ^ n :=
      (poly_eval_sub_val_le vK hbar hhbar_int hx1 hxn1).trans hdiff_x
    have hsp2 : hbar.eval x = (hbar.eval x - hbar.eval xn) + hbar.eval xn := by ring
    rw [hsp2]
    exact (vK.map_add _ _).trans (max_le hlip hxn_lt.le)
  have hne0 : hbar.eval x ≠ 0 := hno_root x hx1
  obtain ⟨m, hm⟩ := hgen (hbar.eval x) hne0
  have hbad_n := hval_le_all (m.toNat + 1)
  rw [hm, val_pow_tK_eq_zpow vK htK0] at hbad_n
  exact not_lt_of_ge hbad_n (zpow_val_lt_w11 vK htK0 htK1 (by omega))

/-- **Case A Perturbation Killing Lemma:**
If monic `hbar ∈ ValRing vK [X]` has `vK tK ^ M ≤ vK (hbar.eval x)` on `ValRing vK`, `r ≥ 1`,
and monic `h_spec : Polynomial K₀` of degree `(hbar ^ r).natDegree` satisfies
`vK (h_spec.coeff j - (hbar ^ r).coeff j) < vK tK ^ (r * M)` for all `j`, then `h_spec` has
**NO root in `K₀`**! -/
theorem caseA_perturbed_monic_no_root
    (vK : Valuation K₀ ΓK) {tK : K₀} (htK1 : vK tK < 1)
    (hbar h_spec : Polynomial K₀) (r M : ℕ)
    (hhbar_int : ∀ i, vK (hbar.coeff i) ≤ 1)
    (hbound : ∀ x : K₀, vK x ≤ 1 → vK tK ^ M ≤ vK (hbar.eval x))
    (hspec_monic : h_spec.Monic) (hspec_deg : h_spec.natDegree = (hbar ^ r).natDegree)
    (hclose : ∀ j, vK (h_spec.coeff j - (hbar ^ r).coeff j) < vK tK ^ (r * M)) :
    ∀ x : K₀, h_spec.eval x ≠ 0 := by
  have hpow_int : ∀ (k : ℕ) (i : ℕ), vK ((hbar ^ k).coeff i) ≤ 1 := by
    intro k
    induction k with
    | zero =>
      intro i; rw [pow_zero, Polynomial.coeff_one]; split_ifs <;> simp
    | succ k ih =>
      intro i
      rw [pow_succ, Polynomial.coeff_mul]
      have hS : ∀ S : Finset (ℕ × ℕ), vK (∑ p ∈ S, (hbar ^ k).coeff p.1 * hbar.coeff p.2) ≤ 1 := by
        intro S
        classical
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ihs =>
          rw [Finset.sum_insert ha]
          refine (vK.map_add _ _).trans (max_le ?_ ihs)
          rw [Valuation.map_mul]
          exact mul_le_one' (ih a.1) (hhbar_int a.2)
      exact hS _
  have hspec_int : ∀ j, vK (h_spec.coeff j) ≤ 1 := fun j => by
    have hsp : h_spec.coeff j = (h_spec.coeff j - (hbar ^ r).coeff j) + (hbar ^ r).coeff j := by ring
    rw [hsp]
    refine (vK.map_add _ _).trans (max_le ?_ (hpow_int r j))
    exact (hclose j).le.trans (pow_le_one' htK1.le _)
  intro x hx0
  have hx1 : vK x ≤ 1 := val_le_one_of_monic_root vK h_spec hspec_monic hspec_int hx0
  have hdiff_lt : vK (h_spec.eval x - (hbar ^ r).eval x) < vK tK ^ (r * M) := by
    have hD : h_spec.eval x - (hbar ^ r).eval x =
        ∑ j ∈ Finset.range ((hbar ^ r).natDegree + 1),
          (h_spec.coeff j - (hbar ^ r).coeff j) * x ^ j := by
      rw [Polynomial.eval_eq_sum_range, hspec_deg, Polynomial.eval_eq_sum_range,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hD]
    have hS : ∀ S : Finset ℕ,
        vK (∑ j ∈ S, (h_spec.coeff j - (hbar ^ r).coeff j) * x ^ j) < vK tK ^ (r * M) := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty =>
        -- Need `0 < vK tK ^ (r * M)`! Follows from `hclose 0`: `0 ≤ vK ... < vK tK ^ (r * M)`.
        simp only [Finset.sum_empty, Valuation.map_zero]
        exact (zero_le : (0 : ΓK) ≤ _).trans_lt (hclose 0)
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        refine (vK.map_add _ _).trans_lt (max_lt ?_ ih)
        rw [Valuation.map_mul, Valuation.map_pow]
        calc vK (h_spec.coeff a - (hbar ^ r).coeff a) * vK x ^ a
            ≤ vK (h_spec.coeff a - (hbar ^ r).coeff a) * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one' hx1 a) zero_le
          _ = vK (h_spec.coeff a - (hbar ^ r).coeff a) := mul_one _
          _ < vK tK ^ (r * M) := hclose a
    exact hS _
  have hge : vK tK ^ (r * M) ≤ vK ((hbar ^ r).eval x) := by
    rw [Polynomial.eval_pow, Valuation.map_pow, mul_comm r M, pow_mul]
    exact pow_le_pow_left₀ zero_le (hbound x hx1) r
  have hval_eq : vK ((hbar ^ r).eval x) = vK (h_spec.eval x - (hbar ^ r).eval x) := by
    rw [hx0, zero_sub, Valuation.map_neg]
  exact lt_irrefl _ (hval_eq ▸ hdiff_lt.trans_le hge)

/-- **Case B Eisenstein Specialization Killing Lemma (Pure Newton-Polygon Valuation Proof):**
For ANY `k ≥ 1`, `K ≥ k`, `C, R, N` with `C + R + |m₀| + 2 ≤ N`, unit `η` avoiding `-u₀_tilde`
mod `p`-th powers mod `tK ^ R`, and ANY monic degree-`p ^ k` polynomial `E_spec` satisfying the
Eisenstein specialization bounds at `z₁ = tK ^ (p ^ K * N) * η`, **`E_spec` has NO root in `K₀`**! -/
theorem caseB_eisenstein_no_root
    (vK : Valuation K₀ ΓK) (p : ℕ) [hp : Fact p.Prime]
    {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ m : ValGroup ΓK))
    {k K C R N : ℕ} (hk : 1 ≤ k) (hK : k ≤ K) (hR : 1 ≤ R)
    {u₀ η : K₀} {m₀ : ℤ}
    (hm₀ : vK u₀ = ((Units.mk0 (vK tK) htK0) ^ m₀ : ValGroup ΓK))
    (hη : vK η = 1)
    (havoid : ∀ x : K₀, vK x ≤ 1 → vK tK ^ R < vK (x ^ p + (u₀ * tK ^ (-m₀)) * η))
    (hN_big : C + R + m₀.natAbs + 2 ≤ N)
    (E_spec : Polynomial K₀) (hmonic : E_spec.Monic) (hdeg : E_spec.natDegree = p ^ k)
    (hmid : ∀ s : ℕ, 1 ≤ s → s < p ^ k →
      vK (E_spec.coeff (p ^ k - s)) ≤
        vK (tK ^ (p ^ K * N) * η) * (((Units.mk0 (vK tK) htK0) ^ (-(C : ℤ)) : ValGroup ΓK) : ΓK))
    (hconst : vK (E_spec.coeff 0 - u₀ * (tK ^ (p ^ K * N) * η)) ≤
      vK (tK ^ (p ^ K * N) * η) ^ 2 * (((Units.mk0 (vK tK) htK0) ^ (-(C : ℤ)) : ValGroup ΓK) : ΓK)) :
    ∀ π₁ : K₀, E_spec.eval π₁ ≠ 0 := by
  let D : ℕ := p ^ k
  let Q : ℕ := p ^ (K - k) * N
  let Mz : ℕ := p ^ K * N
  let z₁ : K₀ := tK ^ Mz * η
  have hD_pos : 0 < D := pow_pos hp.out.pos k
  have hD_ge2 : 2 ≤ D := by
    calc 2 ≤ p := hp.out.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.out.pos hk
  have hMz_eq : Mz = D * Q := by
    dsimp only [Mz, D, Q]
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hK]
  have hQ_ge_N : N ≤ Q := by
    dsimp only [Q]
    exact Nat.le_mul_of_pos_left N (pow_pos hp.out.pos (K - k))
  have htK_ne : tK ≠ 0 := (Valuation.ne_zero_iff vK).mp htK0
  have hvz1 : vK z₁ = (((Units.mk0 (vK tK) htK0) ^ (Mz : ℤ) : ValGroup ΓK) : ΓK) := by
    dsimp only [z₁]
    rw [Valuation.map_mul, hη, mul_one, Valuation.map_pow, val_pow_tK_eq_zpow vK htK0 Mz]
  have hmul_zpow : ∀ (a b : ℤ),
      (((Units.mk0 (vK tK) htK0) ^ a : ValGroup ΓK) : ΓK) *
        (((Units.mk0 (vK tK) htK0) ^ b : ValGroup ΓK) : ΓK) =
        (((Units.mk0 (vK tK) htK0) ^ (a + b) : ValGroup ΓK) : ΓK) := fun a b => by
    have h1 : (Units.mk0 (vK tK) htK0) ^ a * (Units.mk0 (vK tK) htK0) ^ b =
        (Units.mk0 (vK tK) htK0) ^ (a + b) := (zpow_add _ a b).symm
    exact_mod_cast h1
  have hvu0z1 : vK (u₀ * z₁) = (((Units.mk0 (vK tK) htK0) ^ ((Mz : ℤ) + m₀) : ValGroup ΓK) : ΓK) := by
    rw [Valuation.map_mul, hm₀, hvz1, hmul_zpow, add_comm]
  have hconst_zpow : vK (E_spec.coeff 0 - u₀ * z₁) ≤
      (((Units.mk0 (vK tK) htK0) ^ (2 * (Mz : ℤ) - (C : ℤ)) : ValGroup ΓK) : ΓK) := by
    refine hconst.trans_eq ?_
    rw [hvz1, sq, hmul_zpow, hmul_zpow]
    congr 2; ring
  have hconst_lt : vK (E_spec.coeff 0 - u₀ * z₁) <
      (((Units.mk0 (vK tK) htK0) ^ ((Mz : ℤ) + m₀ + (R : ℤ)) : ValGroup ΓK) : ΓK) := by
    refine hconst_zpow.trans_lt (zpow_val_lt_w11 vK htK0 htK1 ?_)
    have hm0_le : m₀ ≤ (m₀.natAbs : ℤ) := Int.le_natAbs
    have hMz_ge : 2 * N ≤ Mz := by
      rw [hMz_eq]; exact Nat.mul_le_mul hD_ge2 hQ_ge_N
    omega
  have hv_c0 : vK (E_spec.coeff 0) = (((Units.mk0 (vK tK) htK0) ^ ((Mz : ℤ) + m₀) : ValGroup ΓK) : ΓK) := by
    have hlt0 : vK (E_spec.coeff 0 - u₀ * z₁) < vK (u₀ * z₁) := by
      rw [hvu0z1]
      exact hconst_lt.trans (zpow_val_lt_w11 vK htK0 htK1 (by omega))
    have hsp : E_spec.coeff 0 = u₀ * z₁ + (E_spec.coeff 0 - u₀ * z₁) := by ring
    rw [hsp, vK.map_add_of_distinct_val hlt0.ne', max_eq_left hlt0.le, hvu0z1]
  have hmid_zpow : ∀ s : ℕ, 1 ≤ s → s < D →
      vK (E_spec.coeff (D - s)) ≤ (((Units.mk0 (vK tK) htK0) ^ ((Mz : ℤ) - (C : ℤ)) : ValGroup ΓK) : ΓK) := by
    intro s hs1 hsD
    refine (hmid s hs1 hsD).trans_eq ?_
    rw [hvz1, hmul_zpow, sub_eq_add_neg]
  intro π₁ hroot
  have hπ1_ne : π₁ ≠ 0 := by
    intro h0; subst h0
    rw [← Polynomial.coeff_zero_eq_eval_zero] at hroot
    have hv0 : vK (E_spec.coeff 0) = 0 := by rw [hroot, Valuation.map_zero]
    rw [hv_c0] at hv0
    exact ((Units.mk0 (vK tK) htK0) ^ ((Mz : ℤ) + m₀)).ne_zero hv0
  obtain ⟨w, hw⟩ := hgen π₁ hπ1_ne
  have hv_pow : ∀ j : ℕ, vK (π₁ ^ j) = (((Units.mk0 (vK tK) htK0) ^ ((j : ℤ) * w) : ValGroup ΓK) : ΓK) := by
    intro j
    rw [Valuation.map_pow, hw]
    have h1 : ((Units.mk0 (vK tK) htK0) ^ w) ^ j = (Units.mk0 (vK tK) htK0) ^ ((j : ℤ) * w) := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm]
    exact_mod_cast h1
  -- Split `E_spec.eval π₁ = π₁ ^ D + E_spec.coeff 0 + ∑ s ∈ Ico 1 D, E_spec.coeff (D - s) * π₁ ^ (D - s)`
  have heval_split : E_spec.eval π₁ =
      π₁ ^ D + E_spec.coeff 0 +
      ∑ s ∈ Finset.Ico 1 D, E_spec.coeff (D - s) * π₁ ^ (D - s) := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hmonic.coeff_natDegree,
      one_mul, hdeg]
    have hsplit0 : ∑ i ∈ Finset.range D, E_spec.coeff i * π₁ ^ i =
        E_spec.coeff 0 + ∑ i ∈ Finset.Ico 1 D, E_spec.coeff i * π₁ ^ i := by
      have h1 : Finset.range D = insert 0 (Finset.Ico 1 D) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [h1, Finset.sum_insert (by simp), pow_zero, mul_one]
    rw [hsplit0]
    have hrev : ∑ i ∈ Finset.Ico 1 D, E_spec.coeff i * π₁ ^ i =
        ∑ s ∈ Finset.Ico 1 D, E_spec.coeff (D - s) * π₁ ^ (D - s) := by
      refine Finset.sum_nbij (fun i => D - i) ?_ ?_ ?_ ?_
      · intro i hi
        have hi' := Finset.mem_Ico.mp hi
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 := Finset.mem_Ico.mp (Finset.mem_coe.mp hi₁)
        have h2 := Finset.mem_Ico.mp (Finset.mem_coe.mp hi₂)
        dsimp only at heq
        omega
      · intro s hs
        have hs' := Finset.mem_Ico.mp (Finset.mem_coe.mp hs)
        exact ⟨D - s, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro i hi
        have hi' := Finset.mem_Ico.mp hi
        rw [Nat.sub_sub_self hi'.2.le]
    rw [hrev]; ring
  have hmid_term_le : ∀ s ∈ Finset.Ico 1 D,
      vK (E_spec.coeff (D - s) * π₁ ^ (D - s)) ≤
        (((Units.mk0 (vK tK) htK0) ^ ((Mz : ℤ) - (C : ℤ) + ((D - s : ℕ) : ℤ) * w) : ValGroup ΓK) : ΓK) := by
    intro s hs
    obtain ⟨hs1, hsD⟩ := Finset.mem_Ico.mp hs
    rw [Valuation.map_mul, hv_pow (D - s)]
    refine (mul_le_mul_of_nonneg_right (hmid_zpow s hs1 hsD) zero_le).trans_eq ?_
    exact hmul_zpow _ _
  have hm0_abs_le : -((m₀.natAbs : ℤ)) ≤ m₀ ∧ m₀ ≤ (m₀.natAbs : ℤ) :=
    ⟨by omega, by omega⟩
  -- Compare `D * w` with `Mz + m₀`
  rcases lt_trichotomy ((D : ℤ) * w) ((Mz : ℤ) + m₀) with hlt | heq | hgt
  · -- Case 1: `D * w < Mz + m₀` => `π₁ ^ D` strictly dominates `E_spec.coeff 0` AND every middle term!
    have hc0_lt : vK (E_spec.coeff 0) < vK (π₁ ^ D) := by
      rw [hv_c0, hv_pow D]; exact zpow_val_lt_w11 vK htK0 htK1 hlt
    have hsum_lt : vK (∑ s ∈ Finset.Ico 1 D, E_spec.coeff (D - s) * π₁ ^ (D - s)) < vK (π₁ ^ D) := by
      rw [hv_pow D]
      have hS : ∀ S : Finset ℕ, S ⊆ Finset.Ico 1 D →
          vK (∑ s ∈ S, E_spec.coeff (D - s) * π₁ ^ (D - s)) <
            (((Units.mk0 (vK tK) htK0) ^ ((D : ℤ) * w) : ValGroup ΓK) : ΓK) := by
        intro S
        classical
        induction S using Finset.induction_on with
        | empty =>
          intro _; simp only [Finset.sum_empty, Valuation.map_zero]
          exact zero_lt_iff.mpr ((Units.mk0 (vK tK) htK0) ^ ((D : ℤ) * w)).ne_zero
        | insert a s ha ih =>
          intro hsub
          rw [Finset.sum_insert ha]
          refine (vK.map_add _ _).trans_lt (max_lt ?_ (ih (Finset.Subset.trans (Finset.subset_insert a s) hsub)))
          have ha_mem := hsub (Finset.mem_insert_self a s)
          obtain ⟨ha1, haD⟩ := Finset.mem_Ico.mp ha_mem
          refine (hmid_term_le a ha_mem).trans_lt (zpow_val_lt_w11 vK htK0 htK1 ?_)
          have hsub_cast : ((D - a : ℕ) : ℤ) = (D : ℤ) - (a : ℤ) := Nat.cast_sub haD.le
          rw [hsub_cast]
          -- Need `D * w < Mz - C + (D - a) * w`, i.e. `a * w < Mz - C`!
          -- Multiply by `D > 0`: `a * (D * w) < a * (Mz + m₀)` and `D * (Mz - C) - a * (Mz + m₀) = (D - a) * Mz - D * C - a * m₀ ≥ Mz - D * C - D * |m₀| = D * (Q - C - |m₀|) > 0`!
          have hD_posZ : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD_pos
          have ha_posZ : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha1
          have h1 : (a : ℤ) * ((D : ℤ) * w) < (a : ℤ) * ((Mz : ℤ) + m₀) :=
            mul_lt_mul_of_pos_left hlt ha_posZ
          have h2 : (D : ℤ) * ((Mz : ℤ) - (C : ℤ)) - (a : ℤ) * ((Mz : ℤ) + m₀) =
              ((D : ℤ) - (a : ℤ)) * (Mz : ℤ) - (D : ℤ) * (C : ℤ) - (a : ℤ) * m₀ := by ring
          have hDa_ge1 : (1 : ℤ) ≤ (D : ℤ) - (a : ℤ) := by omega
          have hMzZ : (Mz : ℤ) = (D : ℤ) * (Q : ℤ) := by exact_mod_cast hMz_eq
          have h3 : (D : ℤ) * (Q : ℤ) ≤ ((D : ℤ) - (a : ℤ)) * (Mz : ℤ) := by
            rw [hMzZ]
            exact le_mul_of_one_le_left (by positivity) hDa_ge1
          have h4 : (a : ℤ) * m₀ ≤ (D : ℤ) * (m₀.natAbs : ℤ) := by
            calc (a : ℤ) * m₀ ≤ (a : ℤ) * (m₀.natAbs : ℤ) :=
                  mul_le_mul_of_nonneg_left hm0_abs_le.2 (by omega)
              _ ≤ (D : ℤ) * (m₀.natAbs : ℤ) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast haD.le) (by positivity)
          have hQ_big : (C : ℤ) + (m₀.natAbs : ℤ) + 1 ≤ (Q : ℤ) := by omega
          have hDQ : (D : ℤ) * ((C : ℤ) + (m₀.natAbs : ℤ) + 1) ≤ (D : ℤ) * (Q : ℤ) :=
            mul_le_mul_of_nonneg_left hQ_big hD_posZ.le
          have h5 : (0 : ℤ) < (D : ℤ) * ((Mz : ℤ) - (C : ℤ)) - (a : ℤ) * ((Mz : ℤ) + m₀) := by
            linarith [h2, h3, h4, hDQ, hD_posZ]
          have h6 : (D : ℤ) * ((a : ℤ) * w) < (D : ℤ) * ((Mz : ℤ) - (C : ℤ)) := by
            have h1' : (D : ℤ) * ((a : ℤ) * w) = (a : ℤ) * ((D : ℤ) * w) := by ring
            linarith [h1, h1', h5]
          have h7 : (a : ℤ) * w < (Mz : ℤ) - (C : ℤ) := lt_of_mul_lt_mul_left h6 hD_posZ.le
          linarith
      exact hS _ Finset.Subset.rfl
    have htail_lt : vK (E_spec.coeff 0 + ∑ s ∈ Finset.Ico 1 D, E_spec.coeff (D - s) * π₁ ^ (D - s)) <
        vK (π₁ ^ D) := (vK.map_add _ _).trans_lt (max_lt hc0_lt hsum_lt)
    have hval_eval : vK (E_spec.eval π₁) = vK (π₁ ^ D) := by
      rw [heval_split, add_assoc, vK.map_add_of_distinct_val htail_lt.ne', max_eq_left htail_lt.le]
    rw [hroot, Valuation.map_zero, hv_pow D] at hval_eval
    exact ((Units.mk0 (vK tK) htK0) ^ ((D : ℤ) * w)).ne_zero hval_eval.symm
  · -- Case 2: `D * w = Mz + m₀` => divide by `tK ^ (Mz + m₀)` to contradict `havoid`!
    let π_tilde : K₀ := π₁ * tK ^ (-w)
    have hv_tilde : vK π_tilde = 1 := by
      dsimp only [π_tilde]
      rw [Valuation.map_mul, map_zpow₀, hw]
      have h1 : (Units.mk0 (vK tK) htK0) ^ w * (Units.mk0 (vK tK) htK0) ^ (-w) = 1 := by
        rw [← zpow_add, add_neg_cancel, zpow_zero]
      have h2 : (vK tK) ^ (-w) = (((Units.mk0 (vK tK) htK0) ^ (-w) : ValGroup ΓK) : ΓK) := by
        simp [Units.val_zpow_eq_zpow_val]
      rw [h2]; exact_mod_cast h1
    have hscale_id : π_tilde ^ D + (u₀ * tK ^ (-m₀)) * η =
        (π₁ ^ D + u₀ * z₁) * tK ^ (-((Mz : ℤ) + m₀)) := by
      dsimp only [π_tilde, z₁]
      rw [mul_pow, ← zpow_natCast (tK ^ (-w)) D, ← zpow_mul]
      have hz1_pow : tK ^ Mz * tK ^ (-((Mz : ℤ) + m₀)) = tK ^ (-m₀) := by
        rw [← zpow_natCast tK Mz, ← zpow_add₀ htK_ne]
        congr 1; ring
      have hpow_match : tK ^ (-w * (D : ℤ)) = tK ^ (-((Mz : ℤ) + m₀)) := by
        congr 1; linarith
      rw [hpow_match]
      calc π₁ ^ D * tK ^ (-((Mz : ℤ) + m₀)) + u₀ * tK ^ (-m₀) * η
          = π₁ ^ D * tK ^ (-((Mz : ℤ) + m₀)) + u₀ * (tK ^ Mz * tK ^ (-((Mz : ℤ) + m₀))) * η := by
            rw [hz1_pow]
        _ = (π₁ ^ D + u₀ * (tK ^ Mz * η)) * tK ^ (-((Mz : ℤ) + m₀)) := by ring
    have hrew : π₁ ^ D + u₀ * z₁ =
        -(E_spec.coeff 0 - u₀ * z₁) - ∑ s ∈ Finset.Ico 1 D, E_spec.coeff (D - s) * π₁ ^ (D - s) := by
      have h1 : π₁ ^ D + E_spec.coeff 0 + ∑ s ∈ Finset.Ico 1 D, E_spec.coeff (D - s) * π₁ ^ (D - s) = 0 := by
        rw [← heval_split, hroot]
      linear_combination h1
    have hsum_le_R : vK (∑ s ∈ Finset.Ico 1 D, E_spec.coeff (D - s) * π₁ ^ (D - s)) ≤
        (((Units.mk0 (vK tK) htK0) ^ ((Mz : ℤ) + m₀ + (R : ℤ)) : ValGroup ΓK) : ΓK) := by
      have hS : ∀ S : Finset ℕ, S ⊆ Finset.Ico 1 D →
          vK (∑ s ∈ S, E_spec.coeff (D - s) * π₁ ^ (D - s)) ≤
            (((Units.mk0 (vK tK) htK0) ^ ((Mz : ℤ) + m₀ + (R : ℤ)) : ValGroup ΓK) : ΓK) := by
        intro S
        classical
        induction S using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hsub
          rw [Finset.sum_insert ha]
          refine (vK.map_add _ _).trans (max_le ?_ (ih (Finset.Subset.trans (Finset.subset_insert a s) hsub)))
          have ha_mem := hsub (Finset.mem_insert_self a s)
          obtain ⟨ha1, haD⟩ := Finset.mem_Ico.mp ha_mem
          refine (hmid_term_le a ha_mem).trans (zpow_val_le_w11 vK htK0 htK1 ?_)
          have hsub_cast : ((D - a : ℕ) : ℤ) = (D : ℤ) - (a : ℤ) := Nat.cast_sub haD.le
          rw [hsub_cast]
          have hD_posZ : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD_pos
          have hD_ge2Z : (2 : ℤ) ≤ (D : ℤ) := by exact_mod_cast hD_ge2
          have hMzZ : (Mz : ℤ) = (D : ℤ) * (Q : ℤ) := by exact_mod_cast hMz_eq
          have hDa_ge1 : (1 : ℤ) ≤ (D : ℤ) - (a : ℤ) := by omega
          have hQ_ge_m0 : (m₀.natAbs : ℤ) ≤ (Q : ℤ) := by omega
          have hMz_ge_2Q : (2 : ℤ) * (Q : ℤ) ≤ (Mz : ℤ) := by
            rw [hMzZ]; exact mul_le_mul_of_nonneg_right hD_ge2Z (by positivity)
          have hMz_m0_pos : (0 : ℤ) ≤ (Mz : ℤ) + m₀ := by omega
          have h1 : (D : ℤ) * (((D : ℤ) - (a : ℤ)) * w) = ((D : ℤ) - (a : ℤ)) * ((Mz : ℤ) + m₀) := by
            calc (D : ℤ) * (((D : ℤ) - (a : ℤ)) * w)
                = ((D : ℤ) - (a : ℤ)) * ((D : ℤ) * w) := by ring
              _ = ((D : ℤ) - (a : ℤ)) * ((Mz : ℤ) + m₀) := by rw [heq]
          have h2 : (Mz : ℤ) + m₀ ≤ ((D : ℤ) - (a : ℤ)) * ((Mz : ℤ) + m₀) :=
            le_mul_of_one_le_left hMz_m0_pos hDa_ge1
          have hQ_big : (C : ℤ) + (R : ℤ) + (m₀.natAbs : ℤ) + 2 ≤ (Q : ℤ) := by omega
          have hDm0_le : (D : ℤ) * m₀ - m₀ ≤ (D : ℤ) * (m₀.natAbs : ℤ) := by
            have hDm1 : (0 : ℤ) ≤ (D : ℤ) - 1 := by omega
            have hmul := mul_le_mul_of_nonneg_left hm0_abs_le.2 hDm1
            have h1' : ((D : ℤ) - 1) * m₀ = (D : ℤ) * m₀ - m₀ := by ring
            have h2' : ((D : ℤ) - 1) * (m₀.natAbs : ℤ) ≤ (D : ℤ) * (m₀.natAbs : ℤ) := by
              have : (0 : ℤ) ≤ (m₀.natAbs : ℤ) := by positivity
              linarith
            linarith
          have hDQ_ge : (D : ℤ) * ((C : ℤ) + (R : ℤ) + (m₀.natAbs : ℤ)) ≤ (D : ℤ) * (Q : ℤ) :=
            mul_le_mul_of_nonneg_left (by omega) hD_posZ.le
          have h3 : (D : ℤ) * ((C : ℤ) + m₀ + (R : ℤ)) ≤ (Mz : ℤ) + m₀ := by
            have hexp : (D : ℤ) * ((C : ℤ) + m₀ + (R : ℤ)) =
                (D : ℤ) * ((C : ℤ) + (R : ℤ)) + (D : ℤ) * m₀ := by ring
            have hexp2 : (D : ℤ) * ((C : ℤ) + (R : ℤ) + (m₀.natAbs : ℤ)) =
                (D : ℤ) * ((C : ℤ) + (R : ℤ)) + (D : ℤ) * (m₀.natAbs : ℤ) := by ring
            linarith [hMzZ, hDm0_le, hDQ_ge, hexp, hexp2]
          have h4 : (D : ℤ) * ((C : ℤ) + m₀ + (R : ℤ)) ≤ (D : ℤ) * (((D : ℤ) - (a : ℤ)) * w) := by
            linarith [h1, h2, h3]
          have h5 : (C : ℤ) + m₀ + (R : ℤ) ≤ ((D : ℤ) - (a : ℤ)) * w :=
            le_of_mul_le_mul_left h4 hD_posZ
          linarith
      exact hS _ Finset.Subset.rfl
    have hnum_le : vK (π₁ ^ D + u₀ * z₁) ≤
        (((Units.mk0 (vK tK) htK0) ^ ((Mz : ℤ) + m₀ + (R : ℤ)) : ValGroup ΓK) : ΓK) := by
      rw [hrew]
      refine (vK.map_sub _ _).trans (max_le ?_ hsum_le_R)
      rw [Valuation.map_neg]
      exact hconst_lt.le
    have htilde_le : vK (π_tilde ^ D + (u₀ * tK ^ (-m₀)) * η) ≤ vK tK ^ R := by
      rw [hscale_id, Valuation.map_mul, map_zpow₀, val_pow_tK_eq_zpow vK htK0 R]
      have htz : vK tK ^ (-((Mz : ℤ) + m₀)) =
          (((Units.mk0 (vK tK) htK0) ^ (-((Mz : ℤ) + m₀)) : ValGroup ΓK) : ΓK) := by
        simp [Units.val_zpow_eq_zpow_val]
      rw [htz]
      refine (mul_le_mul_of_nonneg_right hnum_le zero_le).trans_eq ?_
      rw [hmul_zpow]
      congr 2; ring
    -- Since `k ≥ 1`, `π_tilde ^ D = (π_tilde ^ (p ^ (k - 1))) ^ p` with `vK ≤ 1`!
    let x_wit : K₀ := π_tilde ^ (p ^ (k - 1))
    have hx_wit_le1 : vK x_wit ≤ 1 := by
      dsimp only [x_wit]; rw [Valuation.map_pow, hv_tilde, one_pow]
    have hx_wit_pow : x_wit ^ p = π_tilde ^ D := by
      dsimp only [x_wit, D]
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hk]
    have hcontra := havoid x_wit hx_wit_le1
    rw [hx_wit_pow] at hcontra
    exact not_lt_of_ge htilde_le hcontra
  · -- Case 3: `Mz + m₀ < D * w` => `E_spec.coeff 0` strictly dominates `π₁ ^ D` AND every middle term!
    have hpow_lt : vK (π₁ ^ D) < vK (E_spec.coeff 0) := by
      rw [hv_c0, hv_pow D]; exact zpow_val_lt_w11 vK htK0 htK1 hgt
    have hsum_lt : vK (∑ s ∈ Finset.Ico 1 D, E_spec.coeff (D - s) * π₁ ^ (D - s)) < vK (E_spec.coeff 0) := by
      rw [hv_c0]
      have hS : ∀ S : Finset ℕ, S ⊆ Finset.Ico 1 D →
          vK (∑ s ∈ S, E_spec.coeff (D - s) * π₁ ^ (D - s)) <
            (((Units.mk0 (vK tK) htK0) ^ ((Mz : ℤ) + m₀) : ValGroup ΓK) : ΓK) := by
        intro S
        classical
        induction S using Finset.induction_on with
        | empty =>
          intro _; simp only [Finset.sum_empty, Valuation.map_zero]
          exact zero_lt_iff.mpr ((Units.mk0 (vK tK) htK0) ^ ((Mz : ℤ) + m₀)).ne_zero
        | insert a s ha ih =>
          intro hsub
          rw [Finset.sum_insert ha]
          refine (vK.map_add _ _).trans_lt (max_lt ?_ (ih (Finset.Subset.trans (Finset.subset_insert a s) hsub)))
          have ha_mem := hsub (Finset.mem_insert_self a s)
          obtain ⟨ha1, haD⟩ := Finset.mem_Ico.mp ha_mem
          refine (hmid_term_le a ha_mem).trans_lt (zpow_val_lt_w11 vK htK0 htK1 ?_)
          have hsub_cast : ((D - a : ℕ) : ℤ) = (D : ℤ) - (a : ℤ) := Nat.cast_sub haD.le
          rw [hsub_cast]
          have hD_posZ : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD_pos
          have hD_ge2Z : (2 : ℤ) ≤ (D : ℤ) := by exact_mod_cast hD_ge2
          have hMzZ : (Mz : ℤ) = (D : ℤ) * (Q : ℤ) := by exact_mod_cast hMz_eq
          have hDa_ge1 : (1 : ℤ) ≤ (D : ℤ) - (a : ℤ) := by omega
          have hMz_ge_2Q : (2 : ℤ) * (Q : ℤ) ≤ (Mz : ℤ) := by
            rw [hMzZ]; exact mul_le_mul_of_nonneg_right hD_ge2Z (by positivity)
          have hMz_m0_pos : (0 : ℤ) ≤ (Mz : ℤ) + m₀ := by omega
          have h1 : ((D : ℤ) - (a : ℤ)) * ((Mz : ℤ) + m₀) < (D : ℤ) * (((D : ℤ) - (a : ℤ)) * w) := by
            have hmul := mul_lt_mul_of_pos_left hgt (show (0 : ℤ) < (D : ℤ) - (a : ℤ) by omega)
            have hring : ((D : ℤ) - (a : ℤ)) * ((D : ℤ) * w) = (D : ℤ) * (((D : ℤ) - (a : ℤ)) * w) := by ring
            linarith [hmul, hring]
          have h2 : (Mz : ℤ) + m₀ ≤ ((D : ℤ) - (a : ℤ)) * ((Mz : ℤ) + m₀) :=
            le_mul_of_one_le_left hMz_m0_pos hDa_ge1
          have hDm0_le : (D : ℤ) * m₀ - m₀ ≤ (D : ℤ) * (m₀.natAbs : ℤ) := by
            have hDm1 : (0 : ℤ) ≤ (D : ℤ) - 1 := by omega
            have hmul := mul_le_mul_of_nonneg_left hm0_abs_le.2 hDm1
            have h1' : ((D : ℤ) - 1) * m₀ = (D : ℤ) * m₀ - m₀ := by ring
            have h2' : ((D : ℤ) - 1) * (m₀.natAbs : ℤ) ≤ (D : ℤ) * (m₀.natAbs : ℤ) := by
              have : (0 : ℤ) ≤ (m₀.natAbs : ℤ) := by positivity
              linarith
            linarith
          have hDQ_gt : (D : ℤ) * ((C : ℤ) + (m₀.natAbs : ℤ)) < (D : ℤ) * (Q : ℤ) :=
            mul_lt_mul_of_pos_left (by omega) hD_posZ
          have h3 : (D : ℤ) * ((C : ℤ) + m₀) < (Mz : ℤ) + m₀ := by
            have hexp : (D : ℤ) * ((C : ℤ) + m₀) = (D : ℤ) * (C : ℤ) + (D : ℤ) * m₀ := by ring
            have hexp2 : (D : ℤ) * ((C : ℤ) + (m₀.natAbs : ℤ)) =
                (D : ℤ) * (C : ℤ) + (D : ℤ) * (m₀.natAbs : ℤ) := by ring
            linarith [hMzZ, hDm0_le, hDQ_gt, hexp, hexp2]
          have h4 : (D : ℤ) * ((C : ℤ) + m₀) < (D : ℤ) * (((D : ℤ) - (a : ℤ)) * w) := by
            linarith [h1, h2, h3]
          have h5 : (C : ℤ) + m₀ < ((D : ℤ) - (a : ℤ)) * w := lt_of_mul_lt_mul_left h4 hD_posZ.le
          linarith
      exact hS _ Finset.Subset.rfl
    have htail_lt : vK (π₁ ^ D + ∑ s ∈ Finset.Ico 1 D, E_spec.coeff (D - s) * π₁ ^ (D - s)) <
        vK (E_spec.coeff 0) := (vK.map_add _ _).trans_lt (max_lt hpow_lt hsum_lt)
    have hval_eval : vK (E_spec.eval π₁) = vK (E_spec.coeff 0) := by
      have hre : E_spec.eval π₁ = E_spec.coeff 0 +
          (π₁ ^ D + ∑ s ∈ Finset.Ico 1 D, E_spec.coeff (D - s) * π₁ ^ (D - s)) := by
        rw [heval_split]; ring
      rw [hre, vK.map_add_of_distinct_val htail_lt.ne', max_eq_left htail_lt.le]
    rw [hroot, Valuation.map_zero, hv_c0] at hval_eval
    exact ((Units.mk0 (vK tK) htK0) ^ ((Mz : ℤ) + m₀)).ne_zero hval_eval.symm

end CaseACaseBKillingOverK0

/-! ## Section 4: Simultaneous Newton–Hensel Specialization (`forall_small`) & `H*` Lifting -/

section SimultaneousSpecializationAndLift

variable {K₀ : Type u} [Field K₀]

private lemma val_finset_sum_le_w11 {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    {ι : Type*} (w : Valuation K₀ Γ₀) (s : Finset ι) (f : ι → K₀) {B : Γ₀}
    (h : ∀ i ∈ s, w (f i) ≤ B) :
    w (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (w.map_add _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma polyToPowerSeries_coeff_w11 (q : Polynomial K₀) (k : ℕ) :
    (polyToPowerSeries q).coeff k = q.coeff k := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | monomial j c =>
    simp only [polyToPowerSeries, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      Polynomial.coeff_monomial, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [Ne.symm hjk]

private lemma polyToPowerSeries_injective_w11 :
    Function.Injective (polyToPowerSeries (K₀ := K₀)) := by
  intro q₁ q₂ h
  ext k
  have hk := congrArg (fun s : PowerSeries K₀ => s.coeff k) h
  rwa [polyToPowerSeries_coeff_w11, polyToPowerSeries_coeff_w11] at hk

private lemma ofPowerSeries_polyToPowerSeries_w11 (q : Polynomial K₀) :
    HahnSeries.ofPowerSeries ℤ K₀ (polyToPowerSeries q) =
      Polynomial.aeval (HahnSeries.single (1 : ℤ) (1 : K₀)) q := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | monomial j c =>
    simp only [polyToPowerSeries, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      map_mul, map_pow, HahnSeries.ofPowerSeries_X, Polynomial.aeval_monomial]
    rfl

private lemma ofPowerSeries_bivarPowerEvalHom_w11 (α : PowerSeries K₀)
    (P : Polynomial (Polynomial K₀)) :
    HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α P) =
      Polynomial.eval₂
        (Polynomial.aeval (HahnSeries.single (1 : ℤ) (1 : K₀))).toRingHom
        (HahnSeries.ofPowerSeries ℤ K₀ α) P := by
  unfold bivarPowerEvalHom
  rw [Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂]
  congr 1
  ext c
  · simp [ofPowerSeries_polyToPowerSeries_w11]
  · simp [ofPowerSeries_polyToPowerSeries_w11]

private lemma bivarEvalHom_eq_eval_eval₂_w11 (x y : K₀) (P : Polynomial (Polynomial K₀))
    (α_M : Polynomial K₀) (hy : y = α_M.eval x) :
    bivarEvalHom x y P = (P.eval₂ (RingHom.id (Polynomial K₀)) α_M).eval x := by
  subst hy
  unfold bivarEvalHom
  rw [Polynomial.coe_eval₂RingHom]
  change P.eval₂ (Polynomial.evalRingHom x) (Polynomial.evalRingHom x α_M) =
    Polynomial.evalRingHom x (P.eval₂ (RingHom.id (Polynomial K₀)) α_M)
  rw [Polynomial.hom_eval₂]
  rfl

private lemma bivarPowerEvalHom_trunc_coeff_w11 (α : PowerSeries K₀) (M : ℕ)
    (G : Polynomial (Polynomial K₀)) :
    let α_M : Polynomial K₀ :=
      ∑ k ∈ Finset.range (M + 1), Polynomial.C (α.coeff k) * Polynomial.X ^ k
    ∀ k ≤ M, (G.eval₂ (RingHom.id (Polynomial K₀)) α_M).coeff k =
      (bivarPowerEvalHom α G).coeff k := by
  intro α_M k hk
  have hαM_coeff : ∀ j < M + 1, (polyToPowerSeries α_M).coeff j = α.coeff j := by
    intro j hj
    rw [polyToPowerSeries_coeff_w11]
    change Polynomial.lcoeff K₀ j α_M = α.coeff j
    dsimp only [α_M]
    rw [map_sum, Finset.sum_eq_single j]
    · change (Polynomial.C (α.coeff j) * Polynomial.X ^ j).coeff j = α.coeff j
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp
    · intro i _ hij
      change (Polynomial.C (α.coeff i) * Polynomial.X ^ i).coeff j = 0
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr (fun h => absurd h.symm hij), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
  have hdvd_α : PowerSeries.X ^ (M + 1) ∣ α - polyToPowerSeries α_M := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro j hj
    rw [map_sub, hαM_coeff j hj, sub_self]
  have hdvd_eval : α - polyToPowerSeries α_M ∣
      (G.map polyToPowerSeries).eval α -
        (G.map polyToPowerSeries).eval (polyToPowerSeries α_M) :=
    Polynomial.sub_dvd_eval_sub α (polyToPowerSeries α_M) (G.map polyToPowerSeries)
  have hdvd_tot : PowerSeries.X ^ (M + 1) ∣
      bivarPowerEvalHom α G -
        polyToPowerSeries (G.eval₂ (RingHom.id (Polynomial K₀)) α_M) := by
    have h1 : (G.map polyToPowerSeries).eval α = bivarPowerEvalHom α G := by
      rw [Polynomial.eval_map]; rfl
    have h2 : (G.map polyToPowerSeries).eval (polyToPowerSeries α_M) =
        polyToPowerSeries (G.eval₂ (RingHom.id (Polynomial K₀)) α_M) := by
      rw [Polynomial.eval_map, Polynomial.hom_eval₂]; rfl
    rw [← h1, ← h2]
    exact dvd_trans hdvd_α hdvd_eval
  have hsub0 : (bivarPowerEvalHom α G -
      polyToPowerSeries (G.eval₂ (RingHom.id (Polynomial K₀)) α_M)).coeff k = 0 :=
    (PowerSeries.X_pow_dvd_iff.mp hdvd_tot) k (Nat.lt_succ_of_le hk)
  rw [map_sub, polyToPowerSeries_coeff_w11, sub_eq_zero] at hsub0
  exact hsub0.symm

private lemma poly_eq_X_pow_mul_of_coeff_zero_w11 (Q : Polynomial K₀) (m : ℕ)
    (h0 : ∀ j < m, Q.coeff j = 0) :
    ∃ R : Polynomial K₀, Q = Polynomial.X ^ m * R := by
  let R : Polynomial K₀ :=
    ∑ j ∈ Finset.range (Q.natDegree + 1),
      if m ≤ j then Polynomial.C (Q.coeff j) * Polynomial.X ^ (j - m) else 0
  refine ⟨R, ?_⟩
  ext n
  rw [Polynomial.coeff_X_pow_mul']
  by_cases hmn : m ≤ n
  · simp only [hmn, ↓reduceIte]
    change Q.coeff n = Polynomial.lcoeff K₀ (n - m) R
    dsimp only [R]
    rw [map_sum]
    by_cases hn : n < Q.natDegree + 1
    · rw [Finset.sum_eq_single n]
      · simp only [hmn, ↓reduceIte]
        change Q.coeff n = (Polynomial.C (Q.coeff n) * Polynomial.X ^ (n - m)).coeff (n - m)
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp
      · intro j _ hjn
        split_ifs with hmj
        · change (Polynomial.C (Q.coeff j) * Polynomial.X ^ (j - m)).coeff (n - m) = 0
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ite_eq_right_iff.mpr (fun h => absurd (by omega) hjn), mul_zero]
        · exact map_zero _
      · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      symm
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      split_ifs with hmj
      · change (Polynomial.C (Q.coeff j) * Polynomial.X ^ (j - m)).coeff (n - m) = 0
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right_iff.mpr (fun h => by omega), mul_zero]
      · exact map_zero _
  · simp only [hmn, ↓reduceIte]
    exact h0 n (lt_of_not_ge hmn)

private lemma poly_factor_leading_order_w11 (Q : Polynomial K₀) (k : ℕ)
    (h0 : ∀ j < k, Q.coeff j = 0) :
    ∃ S : Polynomial K₀,
      Q = Polynomial.X ^ k * (Polynomial.C (Q.coeff k) + Polynomial.X * S) := by
  obtain ⟨R, hR⟩ := poly_eq_X_pow_mul_of_coeff_zero_w11 Q k h0
  have hR0 : R.coeff 0 = Q.coeff k := by
    have := congrArg (fun p : Polynomial K₀ => p.coeff k) hR
    simpa [Polynomial.coeff_X_pow_mul'] using this.symm
  have hsub0 : ∀ j < 1, (R - Polynomial.C (Q.coeff k)).coeff j = 0 := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp [hR0]
  obtain ⟨S, hS⟩ := poly_eq_X_pow_mul_of_coeff_zero_w11 (R - Polynomial.C (Q.coeff k)) 1 hsub0
  refine ⟨S, ?_⟩
  rw [pow_one] at hS
  have hReq : R = Polynomial.C (Q.coeff k) + Polynomial.X * S := eq_add_of_sub_eq' hS
  conv_lhs => rw [hR, hReq]

private lemma exists_val_max_bound_w11 {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v₀ : Valuation K₀ Γ₀) {ι : Type*} (s : Finset ι) (f : ι → K₀) :
    ∃ B : K₀, B ≠ 0 ∧ (1 : Γ₀) ≤ v₀ B ∧ ∀ i ∈ s, v₀ (f i) ≤ v₀ B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨B, hB0, hB1, hB⟩ := ih
    by_cases hle : v₀ (f a) ≤ v₀ B
    · refine ⟨B, hB0, hB1, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hle
      · exact hB i his
    · have hlt : v₀ B < v₀ (f a) := lt_of_not_ge hle
      have hfa0 : f a ≠ 0 := by
        intro h0
        rw [h0, Valuation.map_zero] at hlt
        exact not_lt_of_ge zero_le hlt
      refine ⟨f a, hfa0, hB1.trans hlt.le, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact le_rfl
      · exact (hB i his).trans hlt.le

private lemma exists_poly_eval_bound_w11 {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v₀ : Valuation K₀ Γ₀) (R : Polynomial K₀) :
    ∃ B : K₀, B ≠ 0 ∧ (1 : Γ₀) ≤ v₀ B ∧ ∀ ε : K₀, v₀ ε ≤ 1 → v₀ (R.eval ε) ≤ v₀ B := by
  obtain ⟨B, hB0, hB1, hB⟩ := exists_val_max_bound_w11 v₀ (Finset.range (R.natDegree + 1)) R.coeff
  refine ⟨B, hB0, hB1, fun ε hε => ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  refine val_finset_sum_le_w11 v₀ _ _ fun i hi => ?_
  rw [Valuation.map_mul, Valuation.map_pow]
  calc v₀ (R.coeff i) * v₀ ε ^ i
      ≤ v₀ B * 1 := mul_le_mul' (hB i hi) (pow_le_one' hε i)
    _ = v₀ B := mul_one _

private lemma exists_min_elem_le_list_w11 {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v₀ : Valuation K₀ Γ₀) (bs : List K₀) (hbs : ∀ b ∈ bs, b ≠ 0) :
    ∃ m : K₀, m ≠ 0 ∧ v₀ m ≤ 1 ∧ ∀ b ∈ bs, v₀ m ≤ v₀ b := by
  induction bs with
  | nil => exact ⟨1, one_ne_zero, by simp, by simp⟩
  | cons a l ih =>
    obtain ⟨m, hm0, hm1, hm⟩ := ih (fun b hb => hbs b (List.mem_cons_of_mem a hb))
    have ha0 : a ≠ 0 := hbs a List.mem_cons_self
    by_cases hle : v₀ m ≤ v₀ a
    · refine ⟨m, hm0, hm1, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hbl
      · exact hle
      · exact hm b hbl
    · have hlt : v₀ a < v₀ m := lt_of_not_ge hle
      refine ⟨a, ha0, hlt.le.trans hm1, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hbl
      · exact le_rfl
      · exact hlt.le.trans (hm b hbl)

private lemma scaleBivar_toValRing_w11 {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v₀ : Valuation K₀ Γ₀) (P : Polynomial (Polynomial K₀)) :
    ∃ (d : K₀) (P_v : Polynomial (Polynomial (ValRing v₀))),
      d ≠ 0 ∧
      P_v.map (Polynomial.mapRingHom (ValRing v₀).subtype) =
        Polynomial.C (Polynomial.C d) * P := by
  let maxInner : ℕ := (Finset.range (P.natDegree + 1)).sup fun i => (P.coeff i).natDegree
  let S : Finset (ℕ × ℕ) := Finset.range (P.natDegree + 1) ×ˢ Finset.range (maxInner + 1)
  obtain ⟨B, hB0, hB1, hB⟩ := exists_val_max_bound_w11 v₀ S (fun p => (P.coeff p.1).coeff p.2)
  have hBpos : 0 < v₀ B := zero_lt_iff.mpr ((Valuation.ne_zero_iff v₀).mpr hB0)
  let d : K₀ := B⁻¹
  have hd0 : d ≠ 0 := inv_ne_zero hB0
  have hmem : ∀ i j : ℕ, v₀ (d * (P.coeff i).coeff j) ≤ 1 := by
    intro i j
    by_cases hi : i < P.natDegree + 1
    · by_cases hj : j < (P.coeff i).natDegree + 1
      · have hj' : j < maxInner + 1 := by
          have hle : (P.coeff i).natDegree ≤ maxInner :=
            Finset.le_sup (f := fun k => (P.coeff k).natDegree) (Finset.mem_range.mpr hi)
          omega
        have hleB : v₀ ((P.coeff i).coeff j) ≤ v₀ B :=
          hB (i, j) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj'⟩)
        rw [Valuation.map_mul, map_inv₀]
        calc (v₀ B)⁻¹ * v₀ ((P.coeff i).coeff j)
            ≤ (v₀ B)⁻¹ * v₀ B := mul_le_mul' le_rfl hleB
          _ = 1 := inv_mul_cancel₀ (ne_of_gt hBpos)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (P.coeff i).natDegree < j),
          mul_zero, Valuation.map_zero]
        exact zero_le_one' _
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i),
        Polynomial.coeff_zero, mul_zero, Valuation.map_zero]
      exact zero_le_one' _
  let innerV : ℕ → Polynomial (ValRing v₀) := fun i =>
    ∑ j ∈ Finset.range ((P.coeff i).natDegree + 1),
      Polynomial.C (⟨d * (P.coeff i).coeff j, hmem i j⟩ : ValRing v₀) * Polynomial.X ^ j
  let P_v : Polynomial (Polynomial (ValRing v₀)) :=
    ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.C (innerV i) * Polynomial.X ^ i
  refine ⟨d, P_v, hd0, ?_⟩
  ext i j
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.coe_mapRingHom,
    Polynomial.coeff_map, Polynomial.coeff_C_mul]
  change ((P_v.coeff i).coeff j : K₀) = d * (P.coeff i).coeff j
  by_cases hi : i < P.natDegree + 1
  · have hPvi : P_v.coeff i = innerV i := by
      change Polynomial.lcoeff (Polynomial (ValRing v₀)) i P_v = innerV i
      dsimp only [P_v]
      rw [map_sum, Finset.sum_eq_single i]
      · change (Polynomial.C (innerV i) * Polynomial.X ^ i).coeff i = innerV i
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp
      · intro k _ hki
        change (Polynomial.C (innerV k) * Polynomial.X ^ k).coeff i = 0
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right_iff.mpr (fun h => absurd h.symm hki), mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
    rw [hPvi]
    by_cases hj : j < (P.coeff i).natDegree + 1
    · have hinnerj : (innerV i).coeff j = ⟨d * (P.coeff i).coeff j, hmem i j⟩ := by
        change Polynomial.lcoeff (ValRing v₀) j (innerV i) = _
        dsimp only [innerV]
        rw [map_sum, Finset.sum_eq_single j]
        · change (Polynomial.C (⟨d * (P.coeff i).coeff j, hmem i j⟩ : ValRing v₀) *
            Polynomial.X ^ j).coeff j = _
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp
        · intro k _ hkj
          change (Polynomial.C (⟨d * (P.coeff i).coeff k, hmem i k⟩ : ValRing v₀) *
            Polynomial.X ^ k).coeff j = 0
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ite_eq_right_iff.mpr (fun h => absurd h.symm hkj), mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
      rw [hinnerj]
    · have hinner0 : (innerV i).coeff j = 0 := by
        change Polynomial.lcoeff (ValRing v₀) j (innerV i) = 0
        dsimp only [innerV]
        rw [map_sum]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk' := Finset.mem_range.mp hk
        change (Polynomial.C (⟨d * (P.coeff i).coeff k, hmem i k⟩ : ValRing v₀) *
          Polynomial.X ^ k).coeff j = 0
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right_iff.mpr (fun h => by omega), mul_zero]
      rw [hinner0, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]; rfl
  · have hPv0 : P_v.coeff i = 0 := by
      change Polynomial.lcoeff (Polynomial (ValRing v₀)) i P_v = 0
      dsimp only [P_v]
      rw [map_sum]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      change (Polynomial.C (innerV k) * Polynomial.X ^ k).coeff i = 0
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr (fun h => by omega), mul_zero]
    rw [hPv0, Polynomial.coeff_zero,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i),
      Polynomial.coeff_zero, mul_zero]; rfl

private lemma valRing_bivar_eval_coe_w11 {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v₀ : Valuation K₀ Γ₀) (Q_v : Polynomial (Polynomial (ValRing v₀)))
    (ε_v y_v : ValRing v₀) :
    (((Q_v.map (Polynomial.evalRingHom ε_v)).eval y_v : ValRing v₀) : K₀) =
      bivarEvalHom (ε_v : K₀) (y_v : K₀)
        (Q_v.map (Polynomial.mapRingHom (ValRing v₀).subtype)) := by
  induction Q_v using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [Polynomial.map_add, Polynomial.eval_add, Polynomial.map_add, map_add, ← ih₁, ← ih₂]
    rfl
  | monomial i q =>
    simp only [Polynomial.map_monomial, Polynomial.eval_monomial]
    change (((q.eval ε_v : ValRing v₀) : K₀)) * (y_v : K₀) ^ i =
      bivarEvalHom (ε_v : K₀) (y_v : K₀)
        (Polynomial.monomial i (q.map (ValRing v₀).subtype))
    unfold bivarEvalHom
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
    congr 1
    change ((ValRing v₀).subtype (q.eval ε_v)) = (q.map (ValRing v₀).subtype).eval (ε_v : K₀)
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ => simp [Polynomial.map_add, Polynomial.eval_add, map_add, ih₁, ih₂]
    | monomial j c => simp [Polynomial.map_monomial, Polynomial.eval_monomial]

/-- **Uniform Small-Disk Bivariate Newton–Hensel Specialization with Exact Fine Valuations:**
Strengthens `PosLUBarrier.bivar_newton_hensel_specialize` to ALL sufficiently small `ε ∈ K₀ˣ`
(`0 < v₀ ε < v₀ δ`), returning a root `y ∈ ValRing v₀` of `P(ε, y) = 0` that matches the **EXACT**
fine valuation `v₀ (H(ε, y)) = v₀ c_H * v₀ ε ^ r_H` for EVERY `H ∈ H_list`! -/
theorem bivar_newton_hensel_specialize_forall_small
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v₀ : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v₀)]
    (α : PowerSeries K₀) (hα0 : α.coeff 0 = 0)
    (P : Polynomial (Polynomial K₀))
    (hP_zero : bivarPowerEvalHom α P = 0)
    (hP'_ne : bivarPowerEvalHom α P.derivative ≠ 0)
    (H_list : List (Polynomial (Polynomial K₀)))
    (hH_ne : ∀ H ∈ H_list, bivarPowerEvalHom α H ≠ 0) :
    ∃ δ : K₀, δ ≠ 0 ∧ v₀ δ ≤ 1 ∧
      ∀ ε : K₀, ε ≠ 0 → v₀ ε < v₀ δ →
        ∃ y : K₀, v₀ y ≤ 1 ∧ bivarEvalHom ε y P = 0 ∧
          ∀ H ∈ H_list,
            ∃ (r : ℕ) (c : K₀), c ≠ 0 ∧
              (bivarPowerEvalHom α H).coeff r = c ∧
              (∀ k < r, (bivarPowerEvalHom α H).coeff k = 0) ∧
              v₀ (bivarEvalHom ε y H) = v₀ c * v₀ ε ^ r := by
  classical
  obtain ⟨d_P, P_v, hd_P0, hP_v⟩ := scaleBivar_toValRing_w11 v₀ P
  let P' : Polynomial (Polynomial K₀) := Polynomial.C (Polynomial.C d_P) * P
  have hP_scale_zero : bivarPowerEvalHom α P' = 0 := by
    dsimp only [P']; rw [map_mul, hP_zero, mul_zero]
  have hP_scale_deriv_ne : bivarPowerEvalHom α P'.derivative ≠ 0 := by
    dsimp only [P']
    rw [Polynomial.derivative_C_mul, map_mul]
    have hdC : bivarPowerEvalHom α (Polynomial.C (Polynomial.C d_P)) = PowerSeries.C d_P := by
      simp [bivarPowerEvalHom, polyToPowerSeries]
    rw [hdC]
    intro h0
    have := congrArg (PowerSeries.C d_P⁻¹ * ·) h0
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hd_P0, map_one, one_mul, mul_zero] at this
    exact hP'_ne this
  have hfind_order : ∀ (g : PowerSeries K₀), g ≠ 0 →
      ∃ k : ℕ, g.coeff k ≠ 0 ∧ ∀ j < k, g.coeff j = 0 := by
    intro g hg
    have hex : ∃ n : ℕ, g.coeff n ≠ 0 := by
      by_contra hall; push Not at hall; exact hg (PowerSeries.ext hall)
    exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj => by
      by_contra hne; exact Nat.find_min hex hj hne⟩
  obtain ⟨s, hs_ne, hs_min⟩ := hfind_order (bivarPowerEvalHom α P'.derivative) hP_scale_deriv_ne
  let mH := H_list.length
  let H_at : Fin mH → Polynomial (Polynomial K₀) := fun i => H_list.get i
  have hH_at_ne : ∀ i : Fin mH, bivarPowerEvalHom α (H_at i) ≠ 0 :=
    fun i => hH_ne (H_at i) (List.get_mem H_list i)
  choose d_H H_v hd_H0 hH_v using fun i : Fin mH => scaleBivar_toValRing_w11 v₀ (H_at i)
  let H' : Fin mH → Polynomial (Polynomial K₀) := fun i => Polynomial.C (Polynomial.C (d_H i)) * H_at i
  have hH'_coeff : ∀ (i : Fin mH) (k : ℕ),
      (bivarPowerEvalHom α (H' i)).coeff k = d_H i * (bivarPowerEvalHom α (H_at i)).coeff k := by
    intro i k
    dsimp only [H']
    rw [map_mul]
    have hdC : bivarPowerEvalHom α (Polynomial.C (Polynomial.C (d_H i))) = PowerSeries.C (d_H i) := by
      simp [bivarPowerEvalHom, polyToPowerSeries]
    rw [hdC, PowerSeries.coeff_C_mul]
  have hH'_ne : ∀ i : Fin mH, bivarPowerEvalHom α (H' i) ≠ 0 := fun i h0 => by
    apply hH_at_ne i
    ext k
    have hk := congrArg (fun g : PowerSeries K₀ => g.coeff k) h0
    rw [hH'_coeff i k, map_zero] at hk
    exact (mul_eq_zero.mp hk).resolve_left (hd_H0 i)
  choose r_H hr_ne hr_min using fun i : Fin mH => hfind_order (bivarPowerEvalHom α (H' i)) (hH'_ne i)
  let r_max : ℕ := Finset.univ.sup r_H
  let M : ℕ := 2 * s + r_max + 1
  let α_M : Polynomial K₀ :=
    ∑ k ∈ Finset.range (M + 1), Polynomial.C (α.coeff k) * Polynomial.X ^ k
  have hαM0 : α_M.coeff 0 = 0 := by
    change Polynomial.lcoeff K₀ 0 α_M = 0
    dsimp only [α_M]
    rw [map_sum, Finset.sum_eq_single 0]
    · change (Polynomial.C (α.coeff 0) * Polynomial.X ^ 0).coeff 0 = 0
      simp [hα0]
    · intro k _ hk0
      change (Polynomial.C (α.coeff k) * Polynomial.X ^ k).coeff 0 = 0
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr (fun h => absurd h.symm hk0), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ M)) hnot
  obtain ⟨α_rem, hαM_fac⟩ := poly_eq_X_pow_mul_of_coeff_zero_w11 α_M 1 (fun j hj => by
    obtain rfl : j = 0 := by omega
    exact hαM0)
  rw [pow_one] at hαM_fac
  let Q_P : Polynomial K₀ := P'.eval₂ (RingHom.id (Polynomial K₀)) α_M
  let Q_D : Polynomial K₀ := P'.derivative.eval₂ (RingHom.id (Polynomial K₀)) α_M
  let Q_H : Fin mH → Polynomial K₀ := fun i => (H' i).eval₂ (RingHom.id (Polynomial K₀)) α_M
  have hQP_zero : ∀ j < M + 1, Q_P.coeff j = 0 := fun j hj => by
    rw [bivarPowerEvalHom_trunc_coeff_w11 α M P' j (Nat.lt_succ_iff.mp hj), hP_scale_zero, map_zero]
  obtain ⟨R_P, hQP_fac⟩ := poly_eq_X_pow_mul_of_coeff_zero_w11 Q_P (M + 1) hQP_zero
  have hQD_zero : ∀ j < s, Q_D.coeff j = 0 := fun j hj => by
    rw [bivarPowerEvalHom_trunc_coeff_w11 α M P'.derivative j (by omega), hs_min j hj]
  have hcD_ne : Q_D.coeff s ≠ 0 := by
    rw [bivarPowerEvalHom_trunc_coeff_w11 α M P'.derivative s (by omega)]; exact hs_ne
  obtain ⟨S_D, hQD_fac⟩ := poly_factor_leading_order_w11 Q_D s hQD_zero
  let c_D : K₀ := Q_D.coeff s
  have hQH_zero : ∀ (i : Fin mH) (j : ℕ), j < r_H i → (Q_H i).coeff j = 0 := fun i j hj => by
    have hri_le : r_H i ≤ r_max := Finset.le_sup (f := r_H) (Finset.mem_univ i)
    rw [bivarPowerEvalHom_trunc_coeff_w11 α M (H' i) j (by omega), hr_min i j hj]
  have hcH_eq : ∀ i : Fin mH, (Q_H i).coeff (r_H i) = (bivarPowerEvalHom α (H' i)).coeff (r_H i) := fun i => by
    have hri_le : r_H i ≤ r_max := Finset.le_sup (f := r_H) (Finset.mem_univ i)
    exact bivarPowerEvalHom_trunc_coeff_w11 α M (H' i) (r_H i) (by omega)
  have hcH_ne : ∀ i : Fin mH, (Q_H i).coeff (r_H i) ≠ 0 := fun i => by
    rw [hcH_eq i]; exact hr_ne i
  choose S_H hQH_fac using fun i : Fin mH => poly_factor_leading_order_w11 (Q_H i) (r_H i) (hQH_zero i)
  let c_H : Fin mH → K₀ := fun i => (Q_H i).coeff (r_H i)
  obtain ⟨B_α, hBα0, _, hBα⟩ := exists_poly_eval_bound_w11 v₀ α_rem
  obtain ⟨B_P, hBP0, _, hBP⟩ := exists_poly_eval_bound_w11 v₀ R_P
  obtain ⟨B_D, hBD0, _, hBD⟩ := exists_poly_eval_bound_w11 v₀ S_D
  choose B_H hBH0 _ hBH using fun i : Fin mH => exists_poly_eval_bound_w11 v₀ (S_H i)
  let thresholds : List K₀ :=
    [B_α⁻¹, c_D / B_D, c_D ^ 2 / B_P] ++
      (List.finRange mH).flatMap fun i => [c_H i / B_H i, c_D * c_H i / B_P]
  have hthresh_ne : ∀ b ∈ thresholds, b ≠ 0 := by
    intro b hb
    simp only [thresholds, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_finRange, true_and] at hb
    rcases hb with (rfl | rfl | rfl) | ⟨i, rfl | rfl⟩
    · exact inv_ne_zero hBα0
    · exact div_ne_zero hcD_ne hBD0
    · exact div_ne_zero (pow_ne_zero 2 hcD_ne) hBP0
    · exact div_ne_zero (hcH_ne i) (hBH0 i)
    · exact div_ne_zero (mul_ne_zero hcD_ne (hcH_ne i)) hBP0
  obtain ⟨δ, hδ0, hδ1, hδ_le⟩ := exists_min_elem_le_list_w11 v₀ thresholds hthresh_ne
  refine ⟨δ, hδ0, hδ1, fun ε hε0 hεδ => ?_⟩
  have hε1 : v₀ ε < 1 := hεδ.trans_le hδ1
  have hvε_pos : 0 < v₀ ε := zero_lt_iff.mpr ((Valuation.ne_zero_iff v₀).mpr hε0)
  have hε_lt : ∀ b ∈ thresholds, v₀ ε < v₀ b := fun b hb => hεδ.trans_le (hδ_le b hb)
  have hε_Bα : v₀ ε < v₀ B_α⁻¹ := hε_lt _ (by simp [thresholds])
  have hε_SD : v₀ ε < v₀ (c_D / B_D) := hε_lt _ (by simp [thresholds])
  have hε_NH : v₀ ε < v₀ (c_D ^ 2 / B_P) := hε_lt _ (by simp [thresholds])
  have hε_SH : ∀ i : Fin mH, v₀ ε < v₀ (c_H i / B_H i) := fun i =>
    hε_lt _ (by simp [thresholds]; exact Or.inr (Or.inr (Or.inr ⟨i, Or.inl rfl⟩)))
  have hε_HH : ∀ i : Fin mH, v₀ ε < v₀ (c_D * c_H i / B_P) := fun i =>
    hε_lt _ (by simp [thresholds]; exact Or.inr (Or.inr (Or.inr ⟨i, Or.inr rfl⟩)))
  let y₀ : K₀ := α_M.eval ε
  have hy₀_mem : v₀ y₀ ≤ 1 := by
    dsimp only [y₀]
    rw [hαM_fac, Polynomial.eval_mul, Polynomial.eval_X, Valuation.map_mul]
    have hBα_pos : 0 < v₀ B_α := zero_lt_iff.mpr ((Valuation.ne_zero_iff v₀).mpr hBα0)
    rw [map_inv₀] at hε_Bα
    calc v₀ ε * v₀ (α_rem.eval ε)
        ≤ v₀ ε * v₀ B_α := mul_le_mul' le_rfl (hBα ε hε1.le)
      _ ≤ (v₀ B_α)⁻¹ * v₀ B_α := mul_le_mul' hε_Bα.le le_rfl
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hBα_pos)
  let ε_v : ValRing v₀ := ⟨ε, hε1.le⟩
  let y₀_v : ValRing v₀ := ⟨y₀, hy₀_mem⟩
  let f_v : Polynomial (ValRing v₀) := P_v.map (Polynomial.evalRingHom ε_v)
  have hf_eval_eq : ((f_v.eval y₀_v : ValRing v₀) : K₀) = Q_P.eval ε := by
    rw [valRing_bivar_eval_coe_w11 v₀ P_v ε_v y₀_v, hP_v]
    exact bivarEvalHom_eq_eval_eval₂_w11 ε y₀ P' α_M rfl
  have hf'_eval_eq : ((f_v.derivative.eval y₀_v : ValRing v₀) : K₀) = Q_D.eval ε := by
    have hd : f_v.derivative = P_v.derivative.map (Polynomial.evalRingHom ε_v) := by
      dsimp only [f_v]; rw [Polynomial.derivative_map]
    rw [hd, valRing_bivar_eval_coe_w11 v₀ P_v.derivative ε_v y₀_v]
    have hderiv_map : P_v.derivative.map (Polynomial.mapRingHom (ValRing v₀).subtype) = P'.derivative := by
      rw [← Polynomial.derivative_map, hP_v]
    rw [hderiv_map]
    exact bivarEvalHom_eq_eval_eval₂_w11 ε y₀ P'.derivative α_M rfl
  have hvQD : v₀ (Q_D.eval ε) = v₀ c_D * v₀ ε ^ s := by
    rw [hQD_fac, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      Valuation.map_mul, Valuation.map_pow]
    have hSlt : v₀ (ε * S_D.eval ε) < v₀ c_D := by
      rw [Valuation.map_mul]
      have hBD_pos : 0 < v₀ B_D := zero_lt_iff.mpr ((Valuation.ne_zero_iff v₀).mpr hBD0)
      rw [map_div₀] at hε_SD
      calc v₀ ε * v₀ (S_D.eval ε)
          ≤ v₀ ε * v₀ B_D := mul_le_mul' le_rfl (hBD ε hε1.le)
        _ < (v₀ c_D / v₀ B_D) * v₀ B_D := mul_lt_mul_of_pos_right hε_SD hBD_pos
        _ = v₀ c_D := div_mul_cancel₀ _ (ne_of_gt hBD_pos)
    rw [v₀.map_add_of_distinct_val (ne_of_gt hSlt), max_eq_left hSlt.le, mul_comm]
  have hvQH : ∀ i : Fin mH, v₀ ((Q_H i).eval ε) = v₀ (c_H i) * v₀ ε ^ (r_H i) := by
    intro i
    rw [hQH_fac i, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      Valuation.map_mul, Valuation.map_pow]
    have hSlt : v₀ (ε * (S_H i).eval ε) < v₀ (c_H i) := by
      rw [Valuation.map_mul]
      have hBH_pos : 0 < v₀ (B_H i) := zero_lt_iff.mpr ((Valuation.ne_zero_iff v₀).mpr (hBH0 i))
      have hlti := hε_SH i
      rw [map_div₀] at hlti
      calc v₀ ε * v₀ ((S_H i).eval ε)
          ≤ v₀ ε * v₀ (B_H i) := mul_le_mul' le_rfl (hBH i ε hε1.le)
        _ < (v₀ (c_H i) / v₀ (B_H i)) * v₀ (B_H i) := mul_lt_mul_of_pos_right hlti hBH_pos
        _ = v₀ (c_H i) := div_mul_cancel₀ _ (ne_of_gt hBH_pos)
    rw [v₀.map_add_of_distinct_val (ne_of_gt hSlt), max_eq_left hSlt.le, mul_comm]
  have hvQP : v₀ (Q_P.eval ε) ≤ v₀ B_P * v₀ ε ^ (M + 1) := by
    rw [hQP_fac, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Valuation.map_mul, Valuation.map_pow, mul_comm]
    exact mul_le_mul' (hBP ε hε1.le) le_rfl
  have hvcD_pos : 0 < v₀ c_D := zero_lt_iff.mpr ((Valuation.ne_zero_iff v₀).mpr hcD_ne)
  have hvBP_pos : 0 < v₀ B_P := zero_lt_iff.mpr ((Valuation.ne_zero_iff v₀).mpr hBP0)
  have hf'_ne : f_v.derivative.eval y₀_v ≠ 0 := by
    intro h0
    have hK0 : Q_D.eval ε = 0 := by rw [← hf'_eval_eq, h0]; rfl
    have hv0 : v₀ (Q_D.eval ε) = 0 := by rw [hK0, Valuation.map_zero]
    rw [hvQD] at hv0
    exact ne_of_gt (mul_pos hvcD_pos (pow_pos hvε_pos s)) hv0
  have hNH_lt :
      v₀ ((f_v.eval y₀_v : ValRing v₀) : K₀) <
        v₀ ((f_v.derivative.eval y₀_v : ValRing v₀) : K₀) ^ 2 := by
    rw [hf_eval_eq, hf'_eval_eq, hvQD, mul_pow, ← pow_mul, mul_comm s 2]
    have hpow_le : v₀ ε ^ (M + 1) ≤ v₀ ε * v₀ ε ^ (2 * s) := by
      have hexp : M + 1 = 1 + (2 * s) + (r_max + 1) := by dsimp only [M]; omega
      rw [hexp, pow_add, pow_add, pow_one]
      calc v₀ ε * v₀ ε ^ (2 * s) * v₀ ε ^ (r_max + 1)
          ≤ v₀ ε * v₀ ε ^ (2 * s) * 1 := mul_le_mul' le_rfl (pow_le_one' hε1.le _)
        _ = v₀ ε * v₀ ε ^ (2 * s) := mul_one _
    have hNH_base : v₀ B_P * v₀ ε < v₀ c_D ^ 2 := by
      rw [map_div₀, map_pow] at hε_NH
      calc v₀ B_P * v₀ ε < v₀ B_P * (v₀ c_D ^ 2 / v₀ B_P) := mul_lt_mul_of_pos_left hε_NH hvBP_pos
        _ = v₀ c_D ^ 2 := mul_div_cancel₀ _ (ne_of_gt hvBP_pos)
    calc v₀ (Q_P.eval ε)
        ≤ v₀ B_P * v₀ ε ^ (M + 1) := hvQP
      _ ≤ v₀ B_P * (v₀ ε * v₀ ε ^ (2 * s)) := mul_le_mul' le_rfl hpow_le
      _ = (v₀ B_P * v₀ ε) * v₀ ε ^ (2 * s) := (mul_assoc _ _ _).symm
      _ < v₀ c_D ^ 2 * v₀ ε ^ (2 * s) :=
          mul_lt_mul_of_pos_right hNH_base (pow_pos hvε_pos (2 * s))
  obtain ⟨y_v, hy_root, _, hy_dist, _⟩ :=
    HigherRV.newton_hensel_lift_with_val v₀ f_v y₀_v hf'_ne hNH_lt
  refine ⟨(y_v : K₀), y_v.2, ?_, ?_⟩
  · have hP'_zero : bivarEvalHom ε (y_v : K₀) P' = 0 := by
      change bivarEvalHom (ε_v : K₀) (y_v : K₀) P' = 0
      dsimp only [P']
      rw [← hP_v, ← valRing_bivar_eval_coe_w11 v₀ P_v ε_v y_v]
      change ((f_v.eval y_v : ValRing v₀) : K₀) = 0
      rw [hy_root.eq_zero]; rfl
    dsimp only [P'] at hP'_zero
    rw [map_mul] at hP'_zero
    have hdC : bivarEvalHom ε (y_v : K₀) (Polynomial.C (Polynomial.C d_P)) = d_P := by
      simp [bivarEvalHom]
    rw [hdC] at hP'_zero
    exact (mul_eq_zero.mp hP'_zero).resolve_left hd_P0
  · intro H hH
    obtain ⟨i, hi_eq⟩ := List.mem_iff_get.mp hH
    subst hi_eq
    let h_v : Polynomial (ValRing v₀) := (H_v i).map (Polynomial.evalRingHom ε_v)
    have hdiff_le : v₀ (((h_v.eval y_v : ValRing v₀) : K₀) - ((h_v.eval y₀_v : ValRing v₀) : K₀)) ≤
        v₀ ((y_v : K₀) - (y₀_v : K₀)) := by
      obtain ⟨q_v, hqv⟩ := Polynomial.sub_dvd_eval_sub y_v y₀_v h_v
      have hK : ((h_v.eval y_v : ValRing v₀) : K₀) - ((h_v.eval y₀_v : ValRing v₀) : K₀) =
          ((y_v : K₀) - (y₀_v : K₀)) * (q_v : K₀) := by
        simpa using congrArg (fun z : ValRing v₀ => (z : K₀)) hqv
      rw [hK, Valuation.map_mul]
      calc v₀ ((y_v : K₀) - (y₀_v : K₀)) * v₀ (q_v : K₀)
          ≤ v₀ ((y_v : K₀) - (y₀_v : K₀)) * 1 := mul_le_mul' le_rfl q_v.2
        _ = v₀ ((y_v : K₀) - (y₀_v : K₀)) := mul_one _
    have hh0_eq : ((h_v.eval y₀_v : ValRing v₀) : K₀) = (Q_H i).eval ε := by
      rw [valRing_bivar_eval_coe_w11 v₀ (H_v i) ε_v y₀_v, hH_v i]
      exact bivarEvalHom_eq_eval_eval₂_w11 ε y₀ (H' i) α_M rfl
    have hhy_eq : ((h_v.eval y_v : ValRing v₀) : K₀) = bivarEvalHom ε (y_v : K₀) (H' i) := by
      rw [valRing_bivar_eval_coe_w11 v₀ (H_v i) ε_v y_v, hH_v i]
    have hdist_lt : v₀ ((y_v : K₀) - (y₀_v : K₀)) < v₀ ((Q_H i).eval ε) := by
      rw [hy_dist, hf_eval_eq, hf'_eval_eq, hvQD, hvQH i]
      have hri_le : r_H i ≤ r_max := Finset.le_sup (f := r_H) (Finset.mem_univ i)
      have hden_pos : 0 < v₀ c_D * v₀ ε ^ s := mul_pos hvcD_pos (pow_pos hvε_pos s)
      rw [div_lt_iff₀ hden_pos]
      have hpow_le : v₀ ε ^ (M + 1) ≤ v₀ ε * v₀ ε ^ (r_H i + s) := by
        have hexp : M + 1 = 1 + (r_H i + s) + (s + (r_max - r_H i) + 1) := by dsimp only [M]; omega
        rw [hexp, pow_add, pow_add, pow_one]
        calc v₀ ε * v₀ ε ^ (r_H i + s) * v₀ ε ^ (s + (r_max - r_H i) + 1)
            ≤ v₀ ε * v₀ ε ^ (r_H i + s) * 1 := mul_le_mul' le_rfl (pow_le_one' hε1.le _)
          _ = v₀ ε * v₀ ε ^ (r_H i + s) := mul_one _
      have hbase_lt : v₀ B_P * v₀ ε < v₀ c_D * v₀ (c_H i) := by
        have hlti := hε_HH i
        rw [map_div₀, Valuation.map_mul] at hlti
        calc v₀ B_P * v₀ ε < v₀ B_P * (v₀ c_D * v₀ (c_H i) / v₀ B_P) :=
              mul_lt_mul_of_pos_left hlti hvBP_pos
          _ = v₀ c_D * v₀ (c_H i) := mul_div_cancel₀ _ (ne_of_gt hvBP_pos)
      calc v₀ (Q_P.eval ε)
          ≤ v₀ B_P * v₀ ε ^ (M + 1) := hvQP
        _ ≤ v₀ B_P * (v₀ ε * v₀ ε ^ (r_H i + s)) := mul_le_mul' le_rfl hpow_le
        _ = (v₀ B_P * v₀ ε) * v₀ ε ^ (r_H i + s) := (mul_assoc _ _ _).symm
        _ < (v₀ c_D * v₀ (c_H i)) * v₀ ε ^ (r_H i + s) :=
            mul_lt_mul_of_pos_right hbase_lt (pow_pos hvε_pos (r_H i + s))
        _ = v₀ (c_H i) * v₀ ε ^ r_H i * (v₀ c_D * v₀ ε ^ s) := by
            rw [pow_add, mul_comm (v₀ c_D) (v₀ (c_H i))]; ac_rfl
    have hdiff_strict :
        v₀ (bivarEvalHom ε (y_v : K₀) (H' i) - (Q_H i).eval ε) < v₀ ((Q_H i).eval ε) := by
      rw [← hhy_eq, ← hh0_eq]
      exact hdiff_le.trans_lt (by rwa [hh0_eq])
    have hvHy_eq : v₀ (bivarEvalHom ε (y_v : K₀) (H' i)) = v₀ (c_H i) * v₀ ε ^ (r_H i) := by
      have hsp : bivarEvalHom ε (y_v : K₀) (H' i) =
          (Q_H i).eval ε + (bivarEvalHom ε (y_v : K₀) (H' i) - (Q_H i).eval ε) := by ring
      rw [hsp, v₀.map_add_of_distinct_val hdiff_strict.ne', max_eq_left hdiff_strict.le, hvQH i]
    -- Unscale `d_H i ≠ 0` to get exact valuation of `H_at i`!
    let c0 : K₀ := (bivarPowerEvalHom α (H_at i)).coeff (r_H i)
    have hcH_mul : c_H i = d_H i * c0 := by
      dsimp only [c_H, c0]; rw [hcH_eq i, hH'_coeff i]
    have hc0_ne : c0 ≠ 0 := by
      have hne : d_H i * c0 ≠ 0 := by rw [← hcH_mul]; exact hcH_ne i
      exact right_ne_zero_of_mul hne
    have hH'_eval_mul : bivarEvalHom ε (y_v : K₀) (H' i) = d_H i * bivarEvalHom ε (y_v : K₀) (H_at i) := by
      dsimp only [H']; rw [map_mul]; simp [bivarEvalHom]
    have hvdH_ne : v₀ (d_H i) ≠ 0 := (Valuation.ne_zero_iff v₀).mpr (hd_H0 i)
    have hvHat_eq : v₀ (bivarEvalHom ε (y_v : K₀) (H_at i)) = v₀ c0 * v₀ ε ^ (r_H i) := by
      rw [hH'_eval_mul, Valuation.map_mul, hcH_mul, Valuation.map_mul, mul_assoc] at hvHy_eq
      exact mul_left_cancel₀ hvdH_ne hvHy_eq
    refine ⟨r_H i, c0, hc0_ne, rfl, fun k hk => ?_, hvHat_eq⟩
    have h0 := hr_min i k hk
    rw [hH'_coeff i k] at h0
    exact (mul_eq_zero.mp h0).resolve_left (hd_H0 i)

private lemma laurentSeries_algebraMap_eq_C_w11 (c : K₀) :
    algebraMap K₀ (LaurentSeries K₀) c = HahnSeries.C c := by
  ext n
  change (HahnSeries.ofPowerSeries ℤ K₀ (PowerSeries.C c)).coeff n =
    (HahnSeries.single (0 : ℤ) c).coeff n
  rw [HahnSeries.coeff_single]
  by_cases h0 : 0 ≤ n
  · lift n to ℕ using h0 with k
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_C]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      have hne : (k : ℤ) + 1 ≠ 0 := by omega
      simp [hne]
  · have hneg : n < 0 := lt_of_not_ge h0
    rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range
      (by rintro ⟨m, hm⟩; change (m : ℤ) = n at hm; omega)]
    simp [ne_of_lt hneg]

/-- Helper packaging `K₀[πL] ↪ E0 = K₀(πL)` and denominator clearing on `Polynomial E0`. -/
theorem laurent_aeval_piE_props_w11 :
    let πL : LaurentSeries K₀ := HahnSeries.single (1 : ℤ) 1
    let E : IntermediateField K₀ (LaurentSeries K₀) :=
      IntermediateField.adjoin K₀ ({πL} : Set (LaurentSeries K₀))
    let πE : E := ⟨πL, IntermediateField.subset_adjoin K₀ _ rfl⟩
    (∀ q : Polynomial K₀, ((Polynomial.aeval πE q : E) : LaurentSeries K₀) = Polynomial.aeval πL q) ∧
    Function.Injective (Polynomial.aeval πE : Polynomial K₀ →ₐ[K₀] E).toRingHom ∧
    (∀ q : Polynomial E,
      ∃ (D : Polynomial K₀) (Q : Polynomial (Polynomial K₀)),
        D ≠ 0 ∧ Q.map (Polynomial.aeval πE).toRingHom = Polynomial.C (Polynomial.aeval πE D) * q) := by
  classical
  let πL : LaurentSeries K₀ := HahnSeries.single (1 : ℤ) 1
  let E : IntermediateField K₀ (LaurentSeries K₀) :=
    IntermediateField.adjoin K₀ ({πL} : Set (LaurentSeries K₀))
  have hπ_mem_E : πL ∈ E := IntermediateField.subset_adjoin K₀ _ rfl
  let πE : E := ⟨πL, hπ_mem_E⟩
  have hcoeff_poly : ∀ (r : Polynomial K₀) (k : ℕ),
      (Polynomial.aeval πL r).coeff (k : ℤ) = r.coeff k := by
    intro r k
    induction r using Polynomial.induction_on' with
    | add r₁ r₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | monomial j c =>
      rw [Polynomial.aeval_monomial, Polynomial.coeff_monomial, laurentSeries_algebraMap_eq_C_w11]
      dsimp only [πL]
      rw [HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow,
        HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_single]
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [Ne.symm hjk]
  have haeval_πL_inj : Function.Injective (Polynomial.aeval πL : Polynomial K₀ →ₐ[K₀] LaurentSeries K₀) := by
    intro q₁ q₂ h
    ext k
    have hk := congrArg (fun s : LaurentSeries K₀ => s.coeff (k : ℤ)) h
    rwa [hcoeff_poly, hcoeff_poly] at hk
  have haeval_πE_coe : ∀ q : Polynomial K₀, ((Polynomial.aeval πE q : E) : LaurentSeries K₀) =
      Polynomial.aeval πL q := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | monomial j c => simp [Polynomial.aeval_monomial, πE]
  have haeval_πE_inj : Function.Injective (Polynomial.aeval πE : Polynomial K₀ →ₐ[K₀] E).toRingHom := by
    intro q₁ q₂ h
    apply haeval_πL_inj
    rw [← haeval_πE_coe, ← haeval_πE_coe]
    exact congrArg Subtype.val h
  have hE_ratio : ∀ z : E, ∃ a b : Polynomial K₀, b ≠ 0 ∧
      Polynomial.aeval πE b * z = Polynomial.aeval πE a := by
    intro z
    let R : IntermediateField K₀ (LaurentSeries K₀) :=
      { carrier := { y | ∃ a b : Polynomial K₀, b ≠ 0 ∧ Polynomial.aeval πL b * y = Polynomial.aeval πL a }
        mul_mem' := by
          rintro y₁ y₂ ⟨a₁, b₁, hb₁, eq₁⟩ ⟨a₂, b₂, hb₂, eq₂⟩
          refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
          rw [map_mul, map_mul]
          calc Polynomial.aeval πL b₁ * Polynomial.aeval πL b₂ * (y₁ * y₂)
              = (Polynomial.aeval πL b₁ * y₁) * (Polynomial.aeval πL b₂ * y₂) := by ring
            _ = Polynomial.aeval πL a₁ * Polynomial.aeval πL a₂ := by rw [eq₁, eq₂]
        add_mem' := by
          rintro y₁ y₂ ⟨a₁, b₁, hb₁, eq₁⟩ ⟨a₂, b₂, hb₂, eq₂⟩
          refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
          rw [map_add, map_mul, map_mul, map_mul]
          calc Polynomial.aeval πL b₁ * Polynomial.aeval πL b₂ * (y₁ + y₂)
              = (Polynomial.aeval πL b₁ * y₁) * Polynomial.aeval πL b₂ +
                (Polynomial.aeval πL b₂ * y₂) * Polynomial.aeval πL b₁ := by ring
            _ = Polynomial.aeval πL a₁ * Polynomial.aeval πL b₂ +
                Polynomial.aeval πL a₂ * Polynomial.aeval πL b₁ := by rw [eq₁, eq₂]
        inv_mem' := by
          rintro y ⟨a, b, hb, eq1⟩
          by_cases ha : a = 0
          · subst ha
            have hbne : Polynomial.aeval πL b ≠ 0 := fun h0 => hb (haeval_πL_inj (h0.trans (map_zero _).symm))
            have hy0 : y = 0 := (mul_eq_zero.mp (eq1.trans (map_zero _))).resolve_left hbne
            subst hy0; exact ⟨0, 1, one_ne_zero, by simp⟩
          · have hane : Polynomial.aeval πL a ≠ 0 := fun h0 => ha (haeval_πL_inj (h0.trans (map_zero _).symm))
            have hy0 : y ≠ 0 := fun h0 => hane (by rw [← eq1, h0, mul_zero])
            refine ⟨b, a, ha, ?_⟩
            rw [← eq1, mul_assoc, mul_inv_cancel₀ hy0, mul_one]
        algebraMap_mem' := fun c => ⟨Polynomial.C c, 1, one_ne_zero, by simp⟩ }
    have hER : E ≤ R := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl
      exact ⟨Polynomial.X, 1, one_ne_zero, by simp⟩
    obtain ⟨a, b, hb, heq⟩ := hER z.2
    refine ⟨a, b, hb, Subtype.ext ?_⟩
    simpa [haeval_πE_coe] using heq
  refine ⟨haeval_πE_coe, haeval_πE_inj, ?_⟩
  intro q
  choose a b hb hab using fun j : Fin (q.natDegree + 1) => hE_ratio (q.coeff j.1)
  let D : Polynomial K₀ := ∏ j : Fin (q.natDegree + 1), b j
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hb j
  let A : Fin (q.natDegree + 1) → Polynomial K₀ := fun j =>
    a j * ∏ k ∈ Finset.univ.erase j, b k
  let Q : Polynomial (Polynomial K₀) :=
    ∑ j : Fin (q.natDegree + 1), Polynomial.C (A j) * Polynomial.X ^ j.1
  refine ⟨D, Q, hD_ne, ?_⟩
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  by_cases hj : j < q.natDegree + 1
  · let jf : Fin (q.natDegree + 1) := ⟨j, hj⟩
    have hQj : Q.coeff j = A jf := by
      change Polynomial.lcoeff (Polynomial K₀) j Q = A jf
      dsimp only [Q]
      rw [map_sum, Finset.sum_eq_single jf]
      · change (Polynomial.C (A jf) * Polynomial.X ^ j).coeff j = A jf
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp
      · intro k _ hkj
        have hne : k.1 ≠ j := fun h => hkj (Fin.ext h)
        change (Polynomial.C (A k) * Polynomial.X ^ k.1).coeff j = 0
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right_iff.mpr (fun h => absurd h.symm hne), mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ jf) hnot
    rw [hQj]
    have hD_split : D = b jf * ∏ k ∈ Finset.univ.erase jf, b k :=
      (Finset.mul_prod_erase Finset.univ b (Finset.mem_univ jf)).symm
    dsimp only [A]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
    rw [hD_split, map_mul, ← hab jf]
    change Polynomial.aeval πE (b jf) * q.coeff j *
        Polynomial.aeval πE (∏ k ∈ Finset.univ.erase jf, b k) =
      Polynomial.aeval πE (b jf) * Polynomial.aeval πE (∏ k ∈ Finset.univ.erase jf, b k) * q.coeff j
    ring
  · have hQ0 : Q.coeff j = 0 := by
      change Polynomial.lcoeff (Polynomial K₀) j Q = 0
      dsimp only [Q]
      rw [map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : k.1 ≠ j := by omega
      change (Polynomial.C (A k) * Polynomial.X ^ k.1).coeff j = 0
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr (fun h => absurd h.symm hne), mul_zero]
    rw [hQ0, map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

private lemma clearSubst_eval_general_w11 {n : ℕ}
    (S : Polynomial (Polynomial K₀)) (R : Fin n → Polynomial (Polynomial K₀))
    {A : Type u} [CommRing A] [Algebra K₀ A]
    (φ : Polynomial (Polynomial K₀) →+* A)
    (hφC : ∀ c : K₀, φ (Polynomial.C (Polynomial.C c)) = algebraMap K₀ A c)
    (v : Fin n → A) (hv : ∀ i : Fin n, φ S * v i = φ (R i))
    (q : MvPolynomial (Fin n) K₀) :
    φ (∑ d ∈ q.support,
      Polynomial.C (Polynomial.C (q.coeff d)) *
        S ^ (q.totalDegree - ∑ i : Fin n, d i) *
        ∏ i : Fin n, (R i) ^ (d i)) =
      φ S ^ q.totalDegree * MvPolynomial.aeval v q := by
  have hq_sum : MvPolynomial.aeval v q =
      ∑ d ∈ q.support, algebraMap K₀ A (q.coeff d) * ∏ i : Fin n, v i ^ d i := by
    conv_lhs => rw [q.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [hq_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg_le : ∑ i : Fin n, d i ≤ q.totalDegree := by
    have h1 : d.sum (fun _ e => e) ≤ q.totalDegree :=
      Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ e => e) hd
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
  rw [map_mul, map_mul, hφC, map_pow]
  have hprod : φ (∏ i : Fin n, R i ^ d i) =
      φ S ^ (∑ i : Fin n, d i) * ∏ i : Fin n, v i ^ d i := by
    rw [map_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, ← hv i, mul_pow]
  rw [hprod]
  calc algebraMap K₀ A (q.coeff d) * φ S ^ (q.totalDegree - ∑ i : Fin n, d i) *
        (φ S ^ (∑ i : Fin n, d i) * ∏ i : Fin n, v i ^ d i)
      = (φ S ^ (q.totalDegree - ∑ i : Fin n, d i) * φ S ^ (∑ i : Fin n, d i)) *
        (algebraMap K₀ A (q.coeff d) * ∏ i : Fin n, v i ^ d i) := by ring
    _ = φ S ^ q.totalDegree * (algebraMap K₀ A (q.coeff d) * ∏ i : Fin n, v i ^ d i) := by
        rw [← pow_add, Nat.sub_add_cancel hdeg_le]

private lemma laurent_leadingCoeff_pow (s : LaurentSeries K₀) (n : ℕ) :
    (s ^ n).leadingCoeff = s.leadingCoeff ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, HahnSeries.leadingCoeff_mul, ih]

/-- **Leading Order & Leading Coefficient of `HahnSeries.ofPowerSeries`:**
If `g : PowerSeries K₀` has first nonzero coefficient `c = g.coeff r ≠ 0`, then
`s := HahnSeries.ofPowerSeries ℤ K₀ g` is nonzero with `s.order = r` and `s.leadingCoeff = c`. -/
private lemma ofPowerSeries_order_leadingCoeff (g : PowerSeries K₀) (r : ℕ) (c : K₀)
    (hc : c ≠ 0) (hr : g.coeff r = c) (hmin : ∀ k < r, g.coeff k = 0) :
    let s : LaurentSeries K₀ := HahnSeries.ofPowerSeries ℤ K₀ g
    s ≠ 0 ∧ s.order = (r : ℤ) ∧ s.leadingCoeff = c := by
  intro s
  have hs_coeff_nat : ∀ k : ℕ, s.coeff (k : ℤ) = g.coeff k := fun k =>
    HahnSeries.ofPowerSeries_apply_coeff g k
  have hs_coeff_neg : ∀ m : ℤ, m < 0 → s.coeff m = 0 := fun m hm => by
    dsimp only [s]
    rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range
      (by rintro ⟨k, hk⟩; change (k : ℤ) = m at hk; omega)]
  have hsr : s.coeff (r : ℤ) = c := by rw [hs_coeff_nat, hr]
  have hs_ne : s ≠ 0 := fun h0 => hc (by rw [← hsr, h0]; simp)
  have hord_le : s.order ≤ (r : ℤ) := HahnSeries.order_le_of_coeff_ne_zero (by rw [hsr]; exact hc)
  have hord_ge : (r : ℤ) ≤ s.order := by
    by_contra hlt; push Not at hlt
    have hne : s.coeff s.order ≠ 0 := by
      rw [← HahnSeries.leadingCoeff_eq]; exact HahnSeries.leadingCoeff_ne_zero.mpr hs_ne
    by_cases h0 : 0 ≤ s.order
    · lift s.order to ℕ using h0 with k hk
      have hkr : k < r := by omega
      rw [hs_coeff_nat, hmin k hkr] at hne
      exact hne rfl
    · exact hne (hs_coeff_neg s.order (lt_of_not_ge h0))
  have hord_eq : s.order = (r : ℤ) := le_antisymm hord_le hord_ge
  refine ⟨hs_ne, hord_eq, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, hord_eq, hsr]

/-- **Primitive-Element Presentation of a Finite Tuple Algebraic over `K₀(πL)` in `LaurentSeries K₀`:**
Extracts ONE primitive power series `α_ps ∈ PowerSeries K₀` (`α_ps.coeff 0 = 0`) with separable
minimal polynomial `P(Z, T) ∈ K₀[Z][T]`, common denominator `S`, and numerators `R i` such that
`S(πL, α) * x_i = R_i(πL, α)` and `Fin.cons πL x` has `R_all 0 = C X * S`, `R_all (i+1) = R i`! -/
private lemma laurent_alg_tuple_primitive_presentation
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {m : ℕ} (x : Fin m → LaurentSeries K₀)
    (hInt : ∀ i : Fin m, IsIntegral
      (IntermediateField.adjoin K₀ ({HahnSeries.single (1 : ℤ) (1 : K₀)} : Set (LaurentSeries K₀)))
      (x i))
    (eqs : List (MvPolynomial (Fin (m + 1)) K₀))
    (heqs : ∀ f ∈ eqs, MvPolynomial.aeval (Fin.cons (HahnSeries.single (1 : ℤ) (1 : K₀)) x) f = 0) :
    ∃ (α_ps : PowerSeries K₀) (P S : Polynomial (Polynomial K₀))
      (R : Fin (m + 1) → Polynomial (Polynomial K₀))
      (B_eq : Fin eqs.length → Polynomial K₀)
      (Q_eq : Fin eqs.length → Polynomial (Polynomial K₀)),
      α_ps.coeff 0 = 0 ∧
      bivarPowerEvalHom α_ps P = 0 ∧
      bivarPowerEvalHom α_ps P.derivative ≠ 0 ∧
      bivarPowerEvalHom α_ps S ≠ 0 ∧
      R 0 = Polynomial.C Polynomial.X * S ∧
      (∀ i : Fin (m + 1),
        HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α_ps S) *
          (Fin.cons (HahnSeries.single (1 : ℤ) (1 : K₀)) x : Fin (m + 1) → LaurentSeries K₀) i =
          HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α_ps (R i))) ∧
      (∀ j : Fin eqs.length, B_eq j ≠ 0 ∧
        Polynomial.C (B_eq j) *
          (∑ d ∈ (eqs.get j).support,
            Polynomial.C (Polynomial.C ((eqs.get j).coeff d)) *
              S ^ ((eqs.get j).totalDegree - ∑ i : Fin (m + 1), d i) *
              ∏ i : Fin (m + 1), (R i) ^ (d i)) = P * Q_eq j) := by
  classical
  let πL : LaurentSeries K₀ := HahnSeries.single (1 : ℤ) 1
  let E : IntermediateField K₀ (LaurentSeries K₀) :=
    IntermediateField.adjoin K₀ ({πL} : Set (LaurentSeries K₀))
  have hπ_mem_E : πL ∈ E := IntermediateField.subset_adjoin K₀ _ rfl
  let πE : E := ⟨πL, hπ_mem_E⟩
  obtain ⟨haeval_πE_coe, haeval_πE_inj, hclear_polyE⟩ := laurent_aeval_piE_props_w11 (K₀ := K₀)
  let L : IntermediateField E (LaurentSeries K₀) := IntermediateField.adjoin E (Set.range x)
  have : Finite (Set.range x) := Set.finite_range x
  have : FiniteDimensional E L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i, rfl⟩; exact hInt i)
  have : Algebra.IsIntegral E L := Algebra.IsIntegral.of_finite E L
  have : Algebra.IsSeparable E L := ⟨fun z => by
    have hz_int : IsIntegral E (z : LaurentSeries K₀) :=
      (Algebra.IsIntegral.isIntegral z).map L.val
    have hsep : (minpoly E (z : LaurentSeries K₀)).Separable :=
      laurentSeries_isSeparable_elem p hz_int
    have hmin_eq : minpoly E (z : LaurentSeries K₀) = minpoly E z :=
      minpoly.algHom_eq L.val Subtype.val_injective z
    rwa [hmin_eq] at hsep⟩
  obtain ⟨β_L, hβ_prim⟩ := Field.exists_primitive_element E L
  let β : LaurentSeries K₀ := (β_L : LaurentSeries K₀)
  let α_ps : PowerSeries K₀ := PowerSeries.X * β.powerSeriesPart
  have hα0 : α_ps.coeff 0 = 0 := by
    dsimp only [α_ps]
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul]
  let α : LaurentSeries K₀ := HahnSeries.ofPowerSeries ℤ K₀ α_ps
  have hofPS_inj : Function.Injective (HahnSeries.ofPowerSeries ℤ K₀) := by
    intro a b h; ext k
    have hk := congrArg (fun s : LaurentSeries K₀ => s.coeff (k : ℤ)) h
    simpa [HahnSeries.ofPowerSeries_apply_coeff] using hk
  have hα_eq_shift : α = πL ^ (1 - β.order) * β := by
    have hπpow : ∀ k : ℕ, πL ^ k = HahnSeries.single (k : ℤ) (1 : K₀) := fun k => by
      dsimp only [πL]; rw [HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow]
    have hπzpow : ∀ k : ℤ, πL ^ k = HahnSeries.single k (1 : K₀) := fun k => by
      rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
      · rw [zpow_natCast]; exact hπpow n
      · rw [zpow_neg, zpow_natCast]; symm; apply eq_inv_of_mul_eq_one_left
        rw [hπpow n, HahnSeries.single_mul_single, mul_one, neg_add_cancel, HahnSeries.single_zero_one]
    calc α
        = HahnSeries.single (1 : ℤ) (1 : K₀) * HahnSeries.ofPowerSeries ℤ K₀ β.powerSeriesPart := by
          dsimp only [α, α_ps]; rw [map_mul, HahnSeries.ofPowerSeries_X]
      _ = HahnSeries.single (1 - β.order) (1 : K₀) *
          (HahnSeries.single β.order (1 : K₀) * HahnSeries.ofPowerSeries ℤ K₀ β.powerSeriesPart) := by
          rw [← mul_assoc, HahnSeries.single_mul_single, mul_one, sub_add_cancel]
      _ = πL ^ (1 - β.order) * β := by
          rw [hπzpow, LaurentSeries.single_order_mul_powerSeriesPart]
  have hπL_ne : πL ≠ 0 := fun h0 => by
    have := congrArg (fun s : LaurentSeries K₀ => s.coeff 1) h0; simp [πL] at this
  have hshift_mem_E : πL ^ (1 - β.order) ∈ E := zpow_mem hπ_mem_E _
  have hshift_ne : πL ^ (1 - β.order) ≠ 0 := zpow_ne_zero _ hπL_ne
  have hβ_mem_Eα : β ∈ IntermediateField.adjoin E ({α} : Set (LaurentSeries K₀)) := by
    have h1 : β = (πL ^ (1 - β.order))⁻¹ * α := by
      rw [hα_eq_shift, ← mul_assoc, inv_mul_cancel₀ hshift_ne, one_mul]
    rw [h1]
    exact (IntermediateField.adjoin E {α}).mul_mem
      ((IntermediateField.adjoin E {α}).algebraMap_mem ⟨(πL ^ (1 - β.order))⁻¹, E.inv_mem hshift_mem_E⟩)
      (IntermediateField.subset_adjoin E _ rfl)
  have hx_mem_Eα : ∀ i : Fin m, x i ∈ IntermediateField.adjoin E ({α} : Set (LaurentSeries K₀)) := by
    intro i
    have hxi_L : x i ∈ L := IntermediateField.subset_adjoin E _ ⟨i, rfl⟩
    let xiL : L := ⟨x i, hxi_L⟩
    have hxi_mem_top : xiL ∈ (IntermediateField.adjoin E ({β_L} : Set L)) := by rw [hβ_prim]; trivial
    have hsub : IntermediateField.adjoin E ({β} : Set (LaurentSeries K₀)) ≤
        IntermediateField.adjoin E ({α} : Set (LaurentSeries K₀)) := by
      rw [IntermediateField.adjoin_le_iff]; rintro _ rfl; exact hβ_mem_Eα
    apply hsub
    rw [IntermediateField.mem_adjoin_simple_iff] at hxi_mem_top ⊢
    obtain ⟨r, s, hrs⟩ := hxi_mem_top
    refine ⟨r, s, ?_⟩
    have hcoe := congrArg (L.val : L → LaurentSeries K₀) hrs
    rw [map_div₀, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply] at hcoe
    exact hcoe
  have hα_int : IsIntegral E α := by
    rw [hα_eq_shift]
    exact (isIntegral_algebraMap (x := (⟨πL ^ (1 - β.order), hshift_mem_E⟩ : E))).mul
      ((Algebra.IsIntegral.isIntegral β_L).map L.val)
  have hα_sep : (minpoly E α).Separable := laurentSeries_isSeparable_elem p hα_int
  let f_min : Polynomial E := minpoly E α
  obtain ⟨D_P, P, hDP_ne, hP_map⟩ := hclear_polyE f_min
  have hbivar_eq_eval : ∀ Q : Polynomial (Polynomial K₀),
      HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α_ps Q) =
        Polynomial.aeval α (Q.map (Polynomial.aeval πE).toRingHom) := by
    intro Q
    rw [ofPowerSeries_bivarPowerEvalHom_w11]
    induction Q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ => rw [Polynomial.eval₂_add, Polynomial.map_add, map_add, ih₁, ih₂]
    | monomial j c =>
      simp only [Polynomial.eval₂_monomial, Polynomial.map_monomial, Polynomial.aeval_monomial]
      change Polynomial.aeval πL c * α ^ j = ((Polynomial.aeval πE c : E) : LaurentSeries K₀) * α ^ j
      rw [haeval_πE_coe]
  have hDP_aeval_ne : (Polynomial.aeval πE D_P : E) ≠ 0 :=
    fun h0 => hDP_ne (haeval_πE_inj (h0.trans (map_zero _).symm))
  have hP_zero : bivarPowerEvalHom α_ps P = 0 := by
    apply hofPS_inj
    rw [map_zero, hbivar_eq_eval, hP_map, map_mul, Polynomial.aeval_C, minpoly.aeval E α, mul_zero]
  have hP'_ne : bivarPowerEvalHom α_ps P.derivative ≠ 0 := by
    intro h0
    have h1 := congrArg (HahnSeries.ofPowerSeries ℤ K₀) h0
    rw [map_zero, hbivar_eq_eval, ← Polynomial.derivative_map, hP_map,
      Polynomial.derivative_C_mul, map_mul, Polynomial.aeval_C] at h1
    have hDne : ((Polynomial.aeval πE D_P : E) : LaurentSeries K₀) ≠ 0 :=
      fun h0' => hDP_aeval_ne (Subtype.ext h0')
    have hderiv_zero : Polynomial.aeval α f_min.derivative = 0 :=
      (mul_eq_zero.mp h1).resolve_left hDne
    have hdvd : f_min ∣ f_min.derivative := minpoly.dvd E α hderiv_zero
    have hderiv_ne : f_min.derivative ≠ 0 :=
      (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hα_int)).mp hα_sep
    have hle : f_min.natDegree ≤ f_min.derivative.natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hderiv_ne
    have hlt : f_min.derivative.natDegree < f_min.natDegree :=
      Polynomial.natDegree_derivative_lt (minpoly.natDegree_pos hα_int).ne'
    omega
  have hx_frac : ∀ i : Fin m,
      ∃ R_i S_i : Polynomial (Polynomial K₀),
        bivarPowerEvalHom α_ps S_i ≠ 0 ∧
        HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α_ps S_i) * x i =
          HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α_ps R_i) := by
    intro i
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff E (x i)).mp (hx_mem_Eα i)
    by_cases hs0 : Polynomial.aeval α s = 0
    · rw [hs0, div_zero] at hrs; exact ⟨0, 1, by simp, by simp [hrs]⟩
    · obtain ⟨D_r, R_i, hDr, hRi⟩ := hclear_polyE r
      obtain ⟨D_s, S_i, hDs, hSi⟩ := hclear_polyE s
      refine ⟨Polynomial.C D_s * R_i, Polynomial.C D_r * S_i, ?_, ?_⟩
      · intro h0
        have h1 := congrArg (HahnSeries.ofPowerSeries ℤ K₀) h0
        rw [map_zero, hbivar_eq_eval, Polynomial.map_mul, Polynomial.map_C, hSi,
          map_mul, map_mul, Polynomial.aeval_C, Polynomial.aeval_C] at h1
        have hDr_ne : ((Polynomial.aeval πE D_r : E) : LaurentSeries K₀) ≠ 0 :=
          fun h => hDr (haeval_πE_inj ((Subtype.ext h).trans (map_zero _).symm))
        have hDs_ne : ((Polynomial.aeval πE D_s : E) : LaurentSeries K₀) ≠ 0 :=
          fun h => hDs (haeval_πE_inj ((Subtype.ext h).trans (map_zero _).symm))
        exact hs0 ((mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hDr_ne)).resolve_left hDs_ne)
      · rw [hbivar_eq_eval, hbivar_eq_eval, Polynomial.map_mul, Polynomial.map_C, hSi,
          Polynomial.map_mul, Polynomial.map_C, hRi, map_mul, map_mul, map_mul, map_mul,
          Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_C, hrs]
        have hmul : Polynomial.aeval α s * (Polynomial.aeval α r / Polynomial.aeval α s) =
            Polynomial.aeval α r := mul_div_cancel₀ _ hs0
        calc ((Polynomial.aeval πE D_r : E) : LaurentSeries K₀) *
              (((Polynomial.aeval πE D_s : E) : LaurentSeries K₀) * Polynomial.aeval α s) *
              (Polynomial.aeval α r / Polynomial.aeval α s)
            = ((Polynomial.aeval πE D_s : E) : LaurentSeries K₀) *
                (((Polynomial.aeval πE D_r : E) : LaurentSeries K₀) *
                  (Polynomial.aeval α s * (Polynomial.aeval α r / Polynomial.aeval α s))) := by ring
          _ = ((Polynomial.aeval πE D_s : E) : LaurentSeries K₀) *
                (((Polynomial.aeval πE D_r : E) : LaurentSeries K₀) * Polynomial.aeval α r) := by rw [hmul]
  choose R_raw S_raw hS_raw_ne hRS_raw using hx_frac
  let S : Polynomial (Polynomial K₀) := ∏ i : Fin m, S_raw i
  let R_tail : Fin m → Polynomial (Polynomial K₀) := fun i =>
    R_raw i * ∏ j ∈ Finset.univ.erase i, S_raw j
  let R : Fin (m + 1) → Polynomial (Polynomial K₀) := Fin.cons (Polynomial.C Polynomial.X * S) R_tail
  have hS_ne : bivarPowerEvalHom α_ps S ≠ 0 := by
    dsimp only [S]; rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hS_raw_ne i
  have hRS : ∀ i : Fin (m + 1),
      HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α_ps S) *
        (Fin.cons πL x : Fin (m + 1) → LaurentSeries K₀) i =
        HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α_ps (R i)) := by
    intro i
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.cons_zero, R, map_mul]
      have hCX : HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α_ps (Polynomial.C Polynomial.X)) = πL := by
        rw [ofPowerSeries_bivarPowerEvalHom_w11]; simp [πL]
      rw [hCX, mul_comm]
    · intro j
      simp only [Fin.cons_succ, R, R_tail]
      have hS_split : S = S_raw j * ∏ k ∈ Finset.univ.erase j, S_raw k :=
        (Finset.mul_prod_erase Finset.univ S_raw (Finset.mem_univ j)).symm
      conv_lhs => rw [hS_split]
      rw [map_mul, map_mul, map_mul, map_mul]
      calc HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α_ps (S_raw j)) *
            HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α_ps (∏ k ∈ Finset.univ.erase j, S_raw k)) * x j
          = (HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α_ps (S_raw j)) * x j) *
            HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α_ps (∏ k ∈ Finset.univ.erase j, S_raw k)) := by ring
        _ = HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α_ps (R_raw j)) *
            HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α_ps (∏ k ∈ Finset.univ.erase j, S_raw k)) := by
            rw [hRS_raw j]
  let clearSubst : MvPolynomial (Fin (m + 1)) K₀ → Polynomial (Polynomial K₀) := fun q =>
    ∑ d ∈ q.support,
      Polynomial.C (Polynomial.C (q.coeff d)) *
        S ^ (q.totalDegree - ∑ i : Fin (m + 1), d i) *
        ∏ i : Fin (m + 1), (R i) ^ (d i)
  let φL : Polynomial (Polynomial K₀) →+* LaurentSeries K₀ :=
    (HahnSeries.ofPowerSeries ℤ K₀).comp (bivarPowerEvalHom α_ps)
  have hφL_C : ∀ c : K₀, φL (Polynomial.C (Polynomial.C c)) = algebraMap K₀ (LaurentSeries K₀) c := fun c => by
    simp only [φL, RingHom.comp_apply, bivarPowerEvalHom, polyToPowerSeries,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]; rfl
  have hclear_L : ∀ q : MvPolynomial (Fin (m + 1)) K₀,
      HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α_ps (clearSubst q)) =
        (HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α_ps S)) ^ q.totalDegree *
          MvPolynomial.aeval (Fin.cons πL x) q :=
    fun q => clearSubst_eval_general_w11 S R φL hφL_C (Fin.cons πL x) hRS q
  have hmin_dvd : ∀ Q : Polynomial (Polynomial K₀),
      bivarPowerEvalHom α_ps Q = 0 →
      ∃ (B_f : Polynomial K₀) (Q_f : Polynomial (Polynomial K₀)),
        B_f ≠ 0 ∧ Polynomial.C B_f * Q = P * Q_f := by
    intro Q hQ0
    have hvan : Polynomial.aeval α (Q.map (Polynomial.aeval πE).toRingHom) = 0 := by
      rw [← hbivar_eq_eval, hQ0, map_zero]
    obtain ⟨G_f, hGf⟩ := minpoly.dvd E α hvan
    obtain ⟨D_G, Q_f, hDG_ne, hQf⟩ := hclear_polyE G_f
    refine ⟨D_P * D_G, Q_f, mul_ne_zero hDP_ne hDG_ne, ?_⟩
    apply Polynomial.map_injective (Polynomial.aeval πE).toRingHom haeval_πE_inj
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul, hGf, hP_map, hQf]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]; ring
  have heq_factor : ∀ j : Fin eqs.length, ∃ (B_f : Polynomial K₀) (Q_f : Polynomial (Polynomial K₀)),
      B_f ≠ 0 ∧ Polynomial.C B_f * clearSubst (eqs.get j) = P * Q_f := by
    intro j
    refine hmin_dvd (clearSubst (eqs.get j)) ?_
    apply hofPS_inj
    rw [map_zero, hclear_L (eqs.get j), heqs (eqs.get j) (List.get_mem eqs j), mul_zero]
  choose B_eq Q_eq hB_ne hB_eq using heq_factor
  exact ⟨α_ps, P, S, R, B_eq, Q_eq, hα0, hP_zero, hP'_ne, hS_ne, rfl, hRS, fun j => ⟨hB_ne j, hB_eq j⟩⟩

/-- **Simultaneous Small-Disk Specialization of Any Finite Algebraic Subextension of `LaurentSeries K₀`
with Exact Fine Valuations:**
Given ANY finite tuple `x : Fin m → LaurentSeries K₀` algebraic over `K₀(πL)`, ANY polynomial
equations `eqs` satisfied by `Fin.cons πL x`, and ANY nonzero observables `obs`:
there exists `δ ≠ 0` (`v₀ δ ≤ 1`) such that for **EVERY** `ε ∈ K₀ˣ` with `v₀ ε < v₀ δ`, there
exists `x' : Fin m → K₀` solving ALL `eqs` at `Fin.cons ε x'` AND matching the **EXACT** fine
valuation `v₀ (aeval (Fin.cons ε x') g) = v₀ (s_g.leadingCoeff) * (v₀ ε) ^ (s_g.order)` for EVERY
`g ∈ obs`! -/
theorem simultaneous_F_specialize_forall_small
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v₀ : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v₀)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {m : ℕ} (x : Fin m → LaurentSeries K₀)
    (hInt : ∀ i : Fin m, IsIntegral
      (IntermediateField.adjoin K₀ ({HahnSeries.single (1 : ℤ) (1 : K₀)} : Set (LaurentSeries K₀)))
      (x i))
    (eqs obs : List (MvPolynomial (Fin (m + 1)) K₀))
    (heqs : ∀ f ∈ eqs, MvPolynomial.aeval (Fin.cons (HahnSeries.single (1 : ℤ) (1 : K₀)) x) f = 0)
    (hobs : ∀ g ∈ obs, MvPolynomial.aeval (Fin.cons (HahnSeries.single (1 : ℤ) (1 : K₀)) x) g ≠ 0) :
    ∃ δ : K₀, δ ≠ 0 ∧ v₀ δ ≤ 1 ∧
      ∀ ε : K₀, ε ≠ 0 → v₀ ε < v₀ δ →
        ∃ x' : Fin m → K₀,
          (∀ f ∈ eqs, MvPolynomial.aeval (Fin.cons ε x') f = 0) ∧
          (∀ g ∈ obs,
            let s := MvPolynomial.aeval (Fin.cons (HahnSeries.single (1 : ℤ) (1 : K₀)) x) g
            v₀ (MvPolynomial.aeval (Fin.cons ε x') g) = v₀ s.leadingCoeff * v₀ ε ^ s.order) := by
  classical
  let πL : LaurentSeries K₀ := HahnSeries.single (1 : ℤ) 1
  obtain ⟨α_ps, P, S, R, B_eq, Q_eq, hα0, hP_zero, hP'_ne, hS_ne, hR0, hRS, hBeq⟩ :=
    laurent_alg_tuple_primitive_presentation p x hInt eqs heqs
  let clearSubst : MvPolynomial (Fin (m + 1)) K₀ → Polynomial (Polynomial K₀) := fun q =>
    ∑ d ∈ q.support,
      Polynomial.C (Polynomial.C (q.coeff d)) *
        S ^ (q.totalDegree - ∑ i : Fin (m + 1), d i) *
        ∏ i : Fin (m + 1), (R i) ^ (d i)
  let φL : Polynomial (Polynomial K₀) →+* LaurentSeries K₀ :=
    (HahnSeries.ofPowerSeries ℤ K₀).comp (bivarPowerEvalHom α_ps)
  have hφL_C : ∀ c : K₀, φL (Polynomial.C (Polynomial.C c)) = algebraMap K₀ (LaurentSeries K₀) c := fun c => by
    simp only [φL, RingHom.comp_apply, bivarPowerEvalHom, polyToPowerSeries,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]; rfl
  have hclear_L : ∀ q : MvPolynomial (Fin (m + 1)) K₀,
      HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α_ps (clearSubst q)) =
        (HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α_ps S)) ^ q.totalDegree *
          MvPolynomial.aeval (Fin.cons πL x) q :=
    fun q => clearSubst_eval_general_w11 S R φL hφL_C (Fin.cons πL x) hRS q
  have hofPS_inj : Function.Injective (HahnSeries.ofPowerSeries ℤ K₀) := by
    intro a b h; ext k
    have hk := congrArg (fun s : LaurentSeries K₀ => s.coeff (k : ℤ)) h
    simpa [HahnSeries.ofPowerSeries_apply_coeff] using hk
  let H_list : List (Polynomial (Polynomial K₀)) :=
    S :: ((List.finRange eqs.length).map (fun j => Polynomial.C (B_eq j)) ++ obs.map clearSubst)
  have hH_list_ne : ∀ H ∈ H_list, bivarPowerEvalHom α_ps H ≠ 0 := by
    intro H hH
    simp only [H_list, List.mem_cons, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hH
    rcases hH with rfl | ⟨j, rfl⟩ | ⟨g, hg, rfl⟩
    · exact hS_ne
    · intro h0
      have h1 : polyToPowerSeries (B_eq j) = 0 := by simpa [bivarPowerEvalHom] using h0
      exact (hBeq j).1 (polyToPowerSeries_injective_w11 (h1.trans (map_zero _).symm))
    · intro h0
      have h1 := congrArg (HahnSeries.ofPowerSeries ℤ K₀) h0
      rw [map_zero, hclear_L g] at h1
      have hSL_ne : HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α_ps S) ≠ 0 :=
        fun h => hS_ne (hofPS_inj (h.trans (map_zero _).symm))
      exact hobs g hg ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hSL_ne))
  obtain ⟨δ, hδ0, hδ1, hspec⟩ :=
    bivar_newton_hensel_specialize_forall_small v₀ α_ps hα0 P hP_zero hP'_ne H_list hH_list_ne
  refine ⟨δ, hδ0, hδ1, fun ε hε0 hεδ => ?_⟩
  obtain ⟨y, _, hP_εy, hH_εy⟩ := hspec ε hε0 hεδ
  obtain ⟨rS, cS, hcS_ne, hrS_eq, hrS_min, hvS_eq⟩ := hH_εy S (by simp [H_list])
  have hS_εy : bivarEvalHom ε y S ≠ 0 := by
    intro h0
    have hv0 : v₀ (bivarEvalHom ε y S) = 0 := by rw [h0, Valuation.map_zero]
    rw [hvS_eq] at hv0
    exact mul_ne_zero ((Valuation.ne_zero_iff v₀).mpr hcS_ne)
      (pow_ne_zero rS ((Valuation.ne_zero_iff v₀).mpr hε0)) hv0
  let x' : Fin m → K₀ := fun i => bivarEvalHom ε y (R i.succ) / bivarEvalHom ε y S
  have hcons_eq : ∀ i : Fin (m + 1),
      bivarEvalHom ε y S * (Fin.cons ε x' : Fin (m + 1) → K₀) i = bivarEvalHom ε y (R i) := by
    intro i
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.cons_zero, hR0, map_mul]
      have hCX : bivarEvalHom ε y (Polynomial.C Polynomial.X) = ε := by simp [bivarEvalHom]
      rw [hCX, mul_comm]
    · intro j
      simp only [Fin.cons_succ, x']
      exact mul_div_cancel₀ _ hS_εy
  have hclear_εy : ∀ q : MvPolynomial (Fin (m + 1)) K₀,
      bivarEvalHom ε y (clearSubst q) =
        bivarEvalHom ε y S ^ q.totalDegree * MvPolynomial.aeval (Fin.cons ε x') q :=
    fun q => clearSubst_eval_general_w11 S R (bivarEvalHom ε y) (fun c => by simp [bivarEvalHom])
      (Fin.cons ε x') hcons_eq q
  refine ⟨x', ?_, ?_⟩
  · intro f hf
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hf
    obtain ⟨rB, cB, hcB_ne, _, _, hvB_eq⟩ := hH_εy (Polynomial.C (B_eq j)) (by simp [H_list])
    have hBf_εy : bivarEvalHom ε y (Polynomial.C (B_eq j)) ≠ 0 := by
      intro h0
      have hv0 : v₀ (bivarEvalHom ε y (Polynomial.C (B_eq j))) = 0 := by rw [h0, Valuation.map_zero]
      rw [hvB_eq] at hv0
      exact mul_ne_zero ((Valuation.ne_zero_iff v₀).mpr hcB_ne)
        (pow_ne_zero rB ((Valuation.ne_zero_iff v₀).mpr hε0)) hv0
    have hprod0 : bivarEvalHom ε y (Polynomial.C (B_eq j)) * bivarEvalHom ε y (clearSubst (eqs.get j)) = 0 := by
      rw [← map_mul, (hBeq j).2, map_mul, hP_εy, zero_mul]
    have hcl0 : bivarEvalHom ε y (clearSubst (eqs.get j)) = 0 :=
      (mul_eq_zero.mp hprod0).resolve_left hBf_εy
    rw [hclear_εy] at hcl0
    exact (mul_eq_zero.mp hcl0).resolve_left (pow_ne_zero _ hS_εy)
  · intro g hg
    dsimp only
    set s := MvPolynomial.aeval (Fin.cons πL x) g
    have hs_ne : s ≠ 0 := hobs g hg
    obtain ⟨rG, cG, hcG_ne, hrG_eq, hrG_min, hvG_eq⟩ :=
      hH_εy (clearSubst g) (by simp [H_list]; exact Or.inr (Or.inr ⟨g, hg, rfl⟩))
    obtain ⟨hsS_ne, hsS_ord, hsS_lc⟩ :=
      ofPowerSeries_order_leadingCoeff (bivarPowerEvalHom α_ps S) rS cS hcS_ne hrS_eq hrS_min
    obtain ⟨hsG_ne, hsG_ord, hsG_lc⟩ :=
      ofPowerSeries_order_leadingCoeff (bivarPowerEvalHom α_ps (clearSubst g)) rG cG hcG_ne hrG_eq hrG_min
    have hmul_L := hclear_L g
    have hord_rel : (rG : ℤ) = (g.totalDegree : ℤ) * (rS : ℤ) + s.order := by
      have h1 := congrArg HahnSeries.order hmul_L
      rw [hsG_ord, HahnSeries.order_mul (pow_ne_zero _ hsS_ne) hs_ne,
        HahnSeries.order_pow, nsmul_eq_mul, hsS_ord] at h1
      exact h1
    have hlc_rel : cG = cS ^ g.totalDegree * s.leadingCoeff := by
      have h1 := congrArg HahnSeries.leadingCoeff hmul_L
      rw [hsG_lc, HahnSeries.leadingCoeff_mul, laurent_leadingCoeff_pow, hsS_lc] at h1
      exact h1
    have hv_cl := congrArg v₀ (hclear_εy g)
    rw [hvG_eq, Valuation.map_mul, Valuation.map_pow, hvS_eq, mul_pow, ← pow_mul, hlc_rel,
      Valuation.map_mul, Valuation.map_pow] at hv_cl
    have hε_ne_v : v₀ ε ≠ 0 := (Valuation.ne_zero_iff v₀).mpr hε0
    have hcS_ne_v : v₀ cS ^ g.totalDegree ≠ 0 :=
      pow_ne_zero _ ((Valuation.ne_zero_iff v₀).mpr hcS_ne)
    have hrG_split : v₀ ε ^ rG = v₀ ε ^ (rS * g.totalDegree) * v₀ ε ^ s.order := by
      rw [← zpow_natCast (v₀ ε) rG, ← zpow_natCast (v₀ ε) (rS * g.totalDegree), ← zpow_add₀ hε_ne_v]
      congr 1
      push_cast
      linarith
    rw [hrG_split] at hv_cl
    have hcancel : (v₀ cS ^ g.totalDegree * v₀ ε ^ (rS * g.totalDegree)) *
        (v₀ s.leadingCoeff * v₀ ε ^ s.order) =
        (v₀ cS ^ g.totalDegree * v₀ ε ^ (rS * g.totalDegree)) *
          v₀ (MvPolynomial.aeval (Fin.cons ε x') g) := by
      calc (v₀ cS ^ g.totalDegree * v₀ ε ^ (rS * g.totalDegree)) * (v₀ s.leadingCoeff * v₀ ε ^ s.order)
          = v₀ cS ^ g.totalDegree * v₀ s.leadingCoeff * (v₀ ε ^ (rS * g.totalDegree) * v₀ ε ^ s.order) := by ac_rfl
        _ = v₀ cS ^ g.totalDegree * v₀ ε ^ (rS * g.totalDegree) *
            v₀ (MvPolynomial.aeval (Fin.cons ε x') g) := hv_cl
    exact (mul_left_cancel₀ (mul_ne_zero hcS_ne_v (pow_ne_zero _ hε_ne_v)) hcancel).symm

/-- **Simultaneous Lifting of Any Finite Algebraic Subextension of `LaurentSeries K₀` into `(H*, vHs)`
at Any Coarse Infinitesimal `z ∈ 𝔪_w(H*) \ {0}` with Exact Fine Valuations:**
Exact upward twin of `simultaneous_F_specialize_forall_small`, powered by
`W7Sigma3Abhyankar.coarse_newton_hensel_lift_powerSeries`! -/
theorem simultaneous_F_lift_to_Hstar
    {Hs : Type u} [Field Hs] {ΓHs : Type v} [LinearOrderedCommGroupWithZero ΓHs]
    (vHs : Valuation Hs ΓHs) [HenselianLocalRing (ValRing vHs)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {tHs : Hs} (htHs0 : vHs tHs ≠ 0) (htHs_lt : Units.mk0 (vHs tHs) htHs0 < 1)
    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    (σ : K₀ →+* Hs)
    (htriv : ∀ c : K₀, c ≠ 0 → stdCoarsen vHs htHs0 htHs_lt hγ_max (σ c) = 1)
    {z : Hs}
    (hz0 : stdCoarsen vHs htHs0 htHs_lt hγ_max z ≠ 0)
    (hz1 : stdCoarsen vHs htHs0 htHs_lt hγ_max z < 1)
    {m : ℕ} (x : Fin m → LaurentSeries K₀)
    (hInt : ∀ i : Fin m, IsIntegral
      (IntermediateField.adjoin K₀ ({HahnSeries.single (1 : ℤ) (1 : K₀)} : Set (LaurentSeries K₀)))
      (x i))
    (eqs obs : List (MvPolynomial (Fin (m + 1)) K₀))
    (heqs : ∀ f ∈ eqs, MvPolynomial.aeval (Fin.cons (HahnSeries.single (1 : ℤ) (1 : K₀)) x) f = 0)
    (hobs : ∀ g ∈ obs, MvPolynomial.aeval (Fin.cons (HahnSeries.single (1 : ℤ) (1 : K₀)) x) g ≠ 0) :
    ∃ xHs : Fin m → Hs,
      (∀ f ∈ eqs, MvPolynomial.eval₂ σ (Fin.cons z xHs) f = 0) ∧
      (∀ g ∈ obs,
        let s := MvPolynomial.aeval (Fin.cons (HahnSeries.single (1 : ℤ) (1 : K₀)) x) g
        vHs (MvPolynomial.eval₂ σ (Fin.cons z xHs) g) = vHs (σ s.leadingCoeff) * vHs z ^ s.order) := by
  classical
  let : Algebra K₀ Hs := σ.toAlgebra
  let πL : LaurentSeries K₀ := HahnSeries.single (1 : ℤ) 1
  obtain ⟨α_ps, P, S, R, B_eq, Q_eq, _, hP_zero, hP'_ne, hS_ne, hR0, hRS, hBeq⟩ :=
    laurent_alg_tuple_primitive_presentation p x hInt eqs heqs
  let clearSubst : MvPolynomial (Fin (m + 1)) K₀ → Polynomial (Polynomial K₀) := fun q =>
    ∑ d ∈ q.support,
      Polynomial.C (Polynomial.C (q.coeff d)) *
        S ^ (q.totalDegree - ∑ i : Fin (m + 1), d i) *
        ∏ i : Fin (m + 1), (R i) ^ (d i)
  let φL : Polynomial (Polynomial K₀) →+* LaurentSeries K₀ :=
    (HahnSeries.ofPowerSeries ℤ K₀).comp (bivarPowerEvalHom α_ps)
  have hφL_C : ∀ c : K₀, φL (Polynomial.C (Polynomial.C c)) = algebraMap K₀ (LaurentSeries K₀) c := fun c => by
    simp only [φL, RingHom.comp_apply, bivarPowerEvalHom, polyToPowerSeries,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]; rfl
  have hclear_L : ∀ q : MvPolynomial (Fin (m + 1)) K₀,
      HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α_ps (clearSubst q)) =
        (HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α_ps S)) ^ q.totalDegree *
          MvPolynomial.aeval (Fin.cons πL x) q :=
    fun q => clearSubst_eval_general_w11 S R φL hφL_C (Fin.cons πL x) hRS q
  have hofPS_inj : Function.Injective (HahnSeries.ofPowerSeries ℤ K₀) := by
    intro a b h; ext k
    have hk := congrArg (fun s : LaurentSeries K₀ => s.coeff (k : ℤ)) h
    simpa [HahnSeries.ofPowerSeries_apply_coeff] using hk
  let H_list : List (Polynomial (Polynomial K₀)) :=
    S :: ((List.finRange eqs.length).map (fun j => Polynomial.C (B_eq j)) ++ obs.map clearSubst)
  have hH_list_ne : ∀ H ∈ H_list, bivarPowerEvalHom α_ps H ≠ 0 := by
    intro H hH
    simp only [H_list, List.mem_cons, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hH
    rcases hH with rfl | ⟨j, rfl⟩ | ⟨g, hg, rfl⟩
    · exact hS_ne
    · intro h0
      have h1 : polyToPowerSeries (B_eq j) = 0 := by simpa [bivarPowerEvalHom] using h0
      exact (hBeq j).1 (polyToPowerSeries_injective_w11 (h1.trans (map_zero _).symm))
    · intro h0
      have h1 := congrArg (HahnSeries.ofPowerSeries ℤ K₀) h0
      rw [map_zero, hclear_L g] at h1
      have hSL_ne : HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α_ps S) ≠ 0 :=
        fun h => hS_ne (hofPS_inj (h.trans (map_zero _).symm))
      exact hobs g hg ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hSL_ne))
  obtain ⟨yHs, _, hP_zy, hH_zy⟩ :=
    coarse_newton_hensel_lift_powerSeries vHs htHs0 htHs_lt hγ_max σ htriv hz0 hz1
      α_ps P hP_zero hP'_ne H_list hH_list_ne
  have hz_ne : z ≠ 0 := (Valuation.ne_zero_iff (stdCoarsen vHs htHs0 htHs_lt hγ_max)).mp hz0
  have hvz_ne : vHs z ≠ 0 := (Valuation.ne_zero_iff vHs).mpr hz_ne
  obtain ⟨rS, cS, hcS_ne, hrS_eq, hrS_min, hvS_eq⟩ := hH_zy S (by simp [H_list])
  have hσcS_ne : vHs (σ cS) ≠ 0 :=
    (Valuation.ne_zero_iff vHs).mpr (fun h0 => hcS_ne (σ.injective (h0.trans (map_zero σ).symm)))
  have hS_zy : bivarAlgEvalHom σ z yHs S ≠ 0 := by
    intro h0
    have hv0 : vHs (bivarAlgEvalHom σ z yHs S) = 0 := by rw [h0, Valuation.map_zero]
    rw [hvS_eq] at hv0
    exact mul_ne_zero hσcS_ne (pow_ne_zero rS hvz_ne) hv0
  let xHs : Fin m → Hs := fun i => bivarAlgEvalHom σ z yHs (R i.succ) / bivarAlgEvalHom σ z yHs S
  have hcons_eq : ∀ i : Fin (m + 1),
      bivarAlgEvalHom σ z yHs S * (Fin.cons z xHs : Fin (m + 1) → Hs) i = bivarAlgEvalHom σ z yHs (R i) := by
    intro i
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.cons_zero, hR0, map_mul]
      have hCX : bivarAlgEvalHom σ z yHs (Polynomial.C Polynomial.X) = z := by
        simp [bivarAlgEvalHom]
      rw [hCX, mul_comm]
    · intro j
      simp only [Fin.cons_succ, xHs]
      exact mul_div_cancel₀ _ hS_zy
  have hclear_zy : ∀ q : MvPolynomial (Fin (m + 1)) K₀,
      bivarAlgEvalHom σ z yHs (clearSubst q) =
        bivarAlgEvalHom σ z yHs S ^ q.totalDegree * MvPolynomial.eval₂ σ (Fin.cons z xHs) q := fun q => by
    have h1 := clearSubst_eval_general_w11 S R (bivarAlgEvalHom σ z yHs)
      (fun c => by simp [bivarAlgEvalHom]; rfl) (Fin.cons z xHs) hcons_eq q
    change bivarAlgEvalHom σ z yHs (clearSubst q) =
        bivarAlgEvalHom σ z yHs S ^ q.totalDegree * MvPolynomial.eval₂ σ (Fin.cons z xHs) q
    exact h1
  refine ⟨xHs, ?_, ?_⟩
  · intro f hf
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hf
    obtain ⟨rB, cB, hcB_ne, _, _, hvB_eq⟩ := hH_zy (Polynomial.C (B_eq j)) (by simp [H_list])
    have hσcB_ne : vHs (σ cB) ≠ 0 :=
      (Valuation.ne_zero_iff vHs).mpr (fun h0 => hcB_ne (σ.injective (h0.trans (map_zero σ).symm)))
    have hBf_zy : bivarAlgEvalHom σ z yHs (Polynomial.C (B_eq j)) ≠ 0 := by
      intro h0
      have hv0 : vHs (bivarAlgEvalHom σ z yHs (Polynomial.C (B_eq j))) = 0 := by rw [h0, Valuation.map_zero]
      rw [hvB_eq] at hv0
      exact mul_ne_zero hσcB_ne (pow_ne_zero rB hvz_ne) hv0
    have hprod0 : bivarAlgEvalHom σ z yHs (Polynomial.C (B_eq j)) *
        bivarAlgEvalHom σ z yHs (clearSubst (eqs.get j)) = 0 := by
      rw [← map_mul, (hBeq j).2, map_mul, hP_zy, zero_mul]
    have hcl0 : bivarAlgEvalHom σ z yHs (clearSubst (eqs.get j)) = 0 :=
      (mul_eq_zero.mp hprod0).resolve_left hBf_zy
    rw [hclear_zy] at hcl0
    exact (mul_eq_zero.mp hcl0).resolve_left (pow_ne_zero _ hS_zy)
  · intro g hg
    dsimp only
    set s := MvPolynomial.aeval (Fin.cons πL x) g
    have hs_ne : s ≠ 0 := hobs g hg
    obtain ⟨rG, cG, hcG_ne, hrG_eq, hrG_min, hvG_eq⟩ :=
      hH_zy (clearSubst g) (by simp [H_list]; exact Or.inr (Or.inr ⟨g, hg, rfl⟩))
    obtain ⟨hsS_ne, hsS_ord, hsS_lc⟩ :=
      ofPowerSeries_order_leadingCoeff (bivarPowerEvalHom α_ps S) rS cS hcS_ne hrS_eq hrS_min
    obtain ⟨hsG_ne, hsG_ord, hsG_lc⟩ :=
      ofPowerSeries_order_leadingCoeff (bivarPowerEvalHom α_ps (clearSubst g)) rG cG hcG_ne hrG_eq hrG_min
    have hmul_L := hclear_L g
    have hord_rel : (rG : ℤ) = (g.totalDegree : ℤ) * (rS : ℤ) + s.order := by
      have h1 := congrArg HahnSeries.order hmul_L
      rw [hsG_ord, HahnSeries.order_mul (pow_ne_zero _ hsS_ne) hs_ne,
        HahnSeries.order_pow, nsmul_eq_mul, hsS_ord] at h1
      exact h1
    have hlc_rel : cG = cS ^ g.totalDegree * s.leadingCoeff := by
      have h1 := congrArg HahnSeries.leadingCoeff hmul_L
      rw [hsG_lc, HahnSeries.leadingCoeff_mul, laurent_leadingCoeff_pow, hsS_lc] at h1
      exact h1
    have hv_cl := congrArg vHs (hclear_zy g)
    rw [hvG_eq, Valuation.map_mul, Valuation.map_pow, hvS_eq, mul_pow, ← pow_mul, hlc_rel,
      map_mul, map_pow, Valuation.map_mul, Valuation.map_pow] at hv_cl
    have hrG_split : vHs z ^ rG = vHs z ^ (rS * g.totalDegree) * vHs z ^ s.order := by
      rw [← zpow_natCast (vHs z) rG, ← zpow_natCast (vHs z) (rS * g.totalDegree), ← zpow_add₀ hvz_ne]
      congr 1; push_cast; linarith
    rw [hrG_split] at hv_cl
    have hcancel : (vHs (σ cS) ^ g.totalDegree * vHs z ^ (rS * g.totalDegree)) *
        (vHs (σ s.leadingCoeff) * vHs z ^ s.order) =
        (vHs (σ cS) ^ g.totalDegree * vHs z ^ (rS * g.totalDegree)) *
          vHs (MvPolynomial.eval₂ σ (Fin.cons z xHs) g) := by
      calc (vHs (σ cS) ^ g.totalDegree * vHs z ^ (rS * g.totalDegree)) *
            (vHs (σ s.leadingCoeff) * vHs z ^ s.order)
          = vHs (σ cS) ^ g.totalDegree * vHs (σ s.leadingCoeff) *
              (vHs z ^ (rS * g.totalDegree) * vHs z ^ s.order) := by ac_rfl
        _ = vHs (σ cS) ^ g.totalDegree * vHs z ^ (rS * g.totalDegree) *
              vHs (MvPolynomial.eval₂ σ (Fin.cons z xHs) g) := hv_cl
    exact (mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hσcS_ne) (pow_ne_zero _ hvz_ne)) hcancel).symm

/-- **Hilbert-Basis Algebra-Homomorphism Specialization of Any Finitely Generated Subalgebra
`A = K₀[πL, x₁, ..., xₘ] ⊂ F ⊂ LaurentSeries K₀` onto `K₀` (with Exact Fine Valuations!):**
Using Noetherianity of `MvPolynomial (Fin (m + 1)) K₀`, the entire kernel of
`aeval (Fin.cons πL x)` is finitely generated, so `simultaneous_F_specialize_forall_small`
produces an **EXACT `K₀`-algebra homomorphism** `φ : A →ₐ[K₀] K₀` sending `πL ↦ ε` and matching
the exact fine valuation `v₀ (φ a) = v₀ a.leadingCoeff * v₀ ε ^ a.order` on every `a ∈ obsA`! -/
theorem simultaneous_subalgebra_specialize_hom
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v₀ : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v₀)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {m : ℕ} (x : Fin m → LaurentSeries K₀)
    (hInt : ∀ i : Fin m, IsIntegral
      (IntermediateField.adjoin K₀ ({HahnSeries.single (1 : ℤ) (1 : K₀)} : Set (LaurentSeries K₀)))
      (x i))
    (obsA : List (Algebra.adjoin K₀ (Set.range (Fin.cons (HahnSeries.single (1 : ℤ) (1 : K₀)) x :
      Fin (m + 1) → LaurentSeries K₀))))
    (hobsA : ∀ a ∈ obsA, (a : LaurentSeries K₀) ≠ 0) :
    let πL : LaurentSeries K₀ := HahnSeries.single (1 : ℤ) 1
    let A := Algebra.adjoin K₀ (Set.range (Fin.cons πL x : Fin (m + 1) → LaurentSeries K₀))
    ∃ δ : K₀, δ ≠ 0 ∧ v₀ δ ≤ 1 ∧
      ∀ ε : K₀, ε ≠ 0 → v₀ ε < v₀ δ →
        ∃ φ : A →ₐ[K₀] K₀,
          φ ⟨πL, Algebra.subset_adjoin ⟨0, rfl⟩⟩ = ε ∧
          ∀ a ∈ obsA, v₀ (φ a) = v₀ (a : LaurentSeries K₀).leadingCoeff * v₀ ε ^ (a : LaurentSeries K₀).order := by
  classical
  let πL : LaurentSeries K₀ := HahnSeries.single (1 : ℤ) 1
  let vAll : Fin (m + 1) → LaurentSeries K₀ := Fin.cons πL x
  let A := Algebra.adjoin K₀ (Set.range vAll)
  let evL : MvPolynomial (Fin (m + 1)) K₀ →ₐ[K₀] LaurentSeries K₀ := MvPolynomial.aeval vAll
  -- Kernel of `evL` is finitely generated by Hilbert's Basis Theorem!
  let I : Ideal (MvPolynomial (Fin (m + 1)) K₀) := RingHom.ker evL.toRingHom
  have hfg : I.FG := IsNoetherian.noetherian I
  obtain ⟨S_ker, hS_ker⟩ := hfg
  let eqs : List (MvPolynomial (Fin (m + 1)) K₀) := S_ker.toList
  have heqs : ∀ f ∈ eqs, evL f = 0 := fun f hf => by
    have hmem : f ∈ I := by rw [← hS_ker]; exact Ideal.subset_span (Finset.mem_toList.mp hf)
    exact RingHom.mem_ker.mp hmem
  -- Lift each `a ∈ obsA` to a preimage `g_a : MvPolynomial (Fin (m + 1)) K₀` with `evL g_a = a`
  have hsurj : ∀ a : A, ∃ g : MvPolynomial (Fin (m + 1)) K₀, evL g = (a : LaurentSeries K₀) := by
    intro a
    have hle : A ≤ evL.range := Algebra.adjoin_le (by
      rintro y ⟨i, rfl⟩
      exact ⟨MvPolynomial.X i, MvPolynomial.aeval_X vAll i⟩)
    exact hle a.2
  choose liftA hliftA using hsurj
  let obs : List (MvPolynomial (Fin (m + 1)) K₀) := obsA.map liftA
  have hobs : ∀ g ∈ obs, evL g ≠ 0 := by
    intro g hg
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
    rw [hliftA a]; exact hobsA a ha
  obtain ⟨δ, hδ0, hδ1, hspec⟩ :=
    simultaneous_F_specialize_forall_small v₀ p x hInt eqs obs heqs hobs
  refine ⟨δ, hδ0, hδ1, fun ε hε0 hεδ => ?_⟩
  obtain ⟨x', hx'_eqs, hx'_obs⟩ := hspec ε hε0 hεδ
  let evK : MvPolynomial (Fin (m + 1)) K₀ →ₐ[K₀] K₀ := MvPolynomial.aeval (Fin.cons ε x')
  have hker_le : I ≤ RingHom.ker evK.toRingHom := by
    rw [← hS_ker, Ideal.span_le]
    intro f hf
    exact RingHom.mem_ker.mpr (hx'_eqs f (Finset.mem_toList.mpr hf))
  -- Build `φ : A →ₐ[K₀] K₀` via `φ a := evK (liftA a)`!
  have hwd : ∀ g₁ g₂ : MvPolynomial (Fin (m + 1)) K₀, evL g₁ = evL g₂ → evK g₁ = evK g₂ := by
    intro g₁ g₂ heq
    have hmem : g₁ - g₂ ∈ I := RingHom.mem_ker.mpr (by rw [map_sub]; exact sub_eq_zero.mpr heq)
    have h0 : evK (g₁ - g₂) = 0 := RingHom.mem_ker.mp (hker_le hmem)
    rw [map_sub] at h0
    exact sub_eq_zero.mp h0
  let φ : A →ₐ[K₀] K₀ :=
    { toFun := fun a => evK (liftA a)
      map_one' := by
        have h1 : evL (liftA 1) = evL 1 := by rw [hliftA 1, map_one]; rfl
        rw [hwd _ _ h1, map_one]
      map_mul' := fun a b => by
        have h1 : evL (liftA (a * b)) = evL (liftA a * liftA b) := by
          rw [hliftA (a * b), map_mul, hliftA a, hliftA b]; rfl
        rw [hwd _ _ h1, map_mul]
      map_zero' := by
        have h1 : evL (liftA 0) = evL 0 := by rw [hliftA 0, map_zero]; rfl
        rw [hwd _ _ h1, map_zero]
      map_add' := fun a b => by
        have h1 : evL (liftA (a + b)) = evL (liftA a + liftA b) := by
          rw [hliftA (a + b), map_add, hliftA a, hliftA b]; rfl
        rw [hwd _ _ h1, map_add]
      commutes' := fun c => by
        have h1 : evL (liftA (algebraMap K₀ A c)) = evL (MvPolynomial.C c) := by
          rw [hliftA, MvPolynomial.aeval_C]; rfl
        rw [hwd _ _ h1, MvPolynomial.aeval_C] }
  refine ⟨φ, ?_, ?_⟩
  · have h1 : evL (liftA ⟨πL, Algebra.subset_adjoin ⟨0, rfl⟩⟩) = evL (MvPolynomial.X 0) := by
      rw [hliftA]; simp [evL, vAll]
    change evK (liftA ⟨πL, Algebra.subset_adjoin ⟨0, rfl⟩⟩) = ε
    rw [hwd _ _ h1]; simp [evK]
  · intro a ha
    have hval := hx'_obs (liftA a) (List.mem_map_of_mem ha)
    change v₀ (evK (liftA a)) = v₀ (a : LaurentSeries K₀).leadingCoeff * v₀ ε ^ (a : LaurentSeries K₀).order
    dsimp only at hval
    have hEq : MvPolynomial.aeval (Fin.cons πL x) (liftA a) = (a : LaurentSeries K₀) := hliftA a
    rwa [hEq] at hval

/-- **Hilbert-Basis Ring-Homomorphism Lifting of Any Finitely Generated Subalgebra
`A = K₀[πL, x₁, ..., xₘ] ⊂ F ⊂ LaurentSeries K₀` into `(H*, vHs)` (with Exact Fine Valuations!):**
Exact upward twin of `simultaneous_subalgebra_specialize_hom`, sending `c ∈ K₀ ↦ σ c` and `πL ↦ z`! -/
theorem simultaneous_subalgebra_lift_hom
    {Hs : Type u} [Field Hs] {ΓHs : Type v} [LinearOrderedCommGroupWithZero ΓHs]
    (vHs : Valuation Hs ΓHs) [HenselianLocalRing (ValRing vHs)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {tHs : Hs} (htHs0 : vHs tHs ≠ 0) (htHs_lt : Units.mk0 (vHs tHs) htHs0 < 1)
    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    (σ : K₀ →+* Hs)
    (htriv : ∀ c : K₀, c ≠ 0 → stdCoarsen vHs htHs0 htHs_lt hγ_max (σ c) = 1)
    {z : Hs}
    (hz0 : stdCoarsen vHs htHs0 htHs_lt hγ_max z ≠ 0)
    (hz1 : stdCoarsen vHs htHs0 htHs_lt hγ_max z < 1)
    {m : ℕ} (x : Fin m → LaurentSeries K₀)
    (hInt : ∀ i : Fin m, IsIntegral
      (IntermediateField.adjoin K₀ ({HahnSeries.single (1 : ℤ) (1 : K₀)} : Set (LaurentSeries K₀)))
      (x i))
    (obsA : List (Algebra.adjoin K₀ (Set.range (Fin.cons (HahnSeries.single (1 : ℤ) (1 : K₀)) x :
      Fin (m + 1) → LaurentSeries K₀))))
    (hobsA : ∀ a ∈ obsA, (a : LaurentSeries K₀) ≠ 0) :
    let πL : LaurentSeries K₀ := HahnSeries.single (1 : ℤ) 1
    let A := Algebra.adjoin K₀ (Set.range (Fin.cons πL x : Fin (m + 1) → LaurentSeries K₀))
    ∃ ψ : A →+* Hs,
      (∀ c : K₀, ψ (algebraMap K₀ A c) = σ c) ∧
      ψ ⟨πL, Algebra.subset_adjoin ⟨0, rfl⟩⟩ = z ∧
      ∀ a ∈ obsA, vHs (ψ a) = vHs (σ (a : LaurentSeries K₀).leadingCoeff) * vHs z ^ (a : LaurentSeries K₀).order := by
  classical
  let πL : LaurentSeries K₀ := HahnSeries.single (1 : ℤ) 1
  let vAll : Fin (m + 1) → LaurentSeries K₀ := Fin.cons πL x
  let A := Algebra.adjoin K₀ (Set.range vAll)
  let evL : MvPolynomial (Fin (m + 1)) K₀ →ₐ[K₀] LaurentSeries K₀ := MvPolynomial.aeval vAll
  let I : Ideal (MvPolynomial (Fin (m + 1)) K₀) := RingHom.ker evL.toRingHom
  obtain ⟨S_ker, hS_ker⟩ := IsNoetherian.noetherian I
  let eqs : List (MvPolynomial (Fin (m + 1)) K₀) := S_ker.toList
  have heqs : ∀ f ∈ eqs, evL f = 0 := fun f hf => by
    have hmem : f ∈ I := by rw [← hS_ker]; exact Ideal.subset_span (Finset.mem_toList.mp hf)
    exact RingHom.mem_ker.mp hmem
  have hsurj : ∀ a : A, ∃ g : MvPolynomial (Fin (m + 1)) K₀, evL g = (a : LaurentSeries K₀) := by
    intro a
    have hle : A ≤ evL.range := Algebra.adjoin_le (by
      rintro y ⟨i, rfl⟩
      exact ⟨MvPolynomial.X i, MvPolynomial.aeval_X vAll i⟩)
    exact hle a.2
  choose liftA hliftA using hsurj
  let obs : List (MvPolynomial (Fin (m + 1)) K₀) := obsA.map liftA
  have hobs : ∀ g ∈ obs, evL g ≠ 0 := by
    intro g hg
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
    rw [hliftA a]; exact hobsA a ha
  obtain ⟨xHs, hxHs_eqs, hxHs_obs⟩ :=
    simultaneous_F_lift_to_Hstar vHs p htHs0 htHs_lt hγ_max σ htriv hz0 hz1 x hInt eqs obs heqs hobs
  let evH : MvPolynomial (Fin (m + 1)) K₀ →+* Hs := MvPolynomial.eval₂Hom σ (Fin.cons z xHs)
  have hker_le : I ≤ RingHom.ker evH := by
    rw [← hS_ker, Ideal.span_le]
    intro f hf
    exact RingHom.mem_ker.mpr (hxHs_eqs f (Finset.mem_toList.mpr hf))
  have hwd : ∀ g₁ g₂ : MvPolynomial (Fin (m + 1)) K₀, evL g₁ = evL g₂ → evH g₁ = evH g₂ := by
    intro g₁ g₂ heq
    have hmem : g₁ - g₂ ∈ I := RingHom.mem_ker.mpr (by rw [map_sub]; exact sub_eq_zero.mpr heq)
    have h0 : evH (g₁ - g₂) = 0 := RingHom.mem_ker.mp (hker_le hmem)
    rw [map_sub] at h0
    exact sub_eq_zero.mp h0
  let ψ : A →+* Hs :=
    { toFun := fun a => evH (liftA a)
      map_one' := by
        have h1 : evL (liftA 1) = evL 1 := by rw [hliftA 1, map_one]; rfl
        rw [hwd _ _ h1, map_one]
      map_mul' := fun a b => by
        have h1 : evL (liftA (a * b)) = evL (liftA a * liftA b) := by
          rw [hliftA (a * b), map_mul, hliftA a, hliftA b]; rfl
        rw [hwd _ _ h1, map_mul]
      map_zero' := by
        have h1 : evL (liftA 0) = evL 0 := by rw [hliftA 0, map_zero]; rfl
        rw [hwd _ _ h1, map_zero]
      map_add' := fun a b => by
        have h1 : evL (liftA (a + b)) = evL (liftA a + liftA b) := by
          rw [hliftA (a + b), map_add, hliftA a, hliftA b]; rfl
        rw [hwd _ _ h1, map_add] }
  refine ⟨ψ, ?_, ?_, ?_⟩
  · intro c
    have h1 : evL (liftA (algebraMap K₀ A c)) = evL (MvPolynomial.C c) := by
      rw [hliftA, MvPolynomial.aeval_C]; rfl
    change evH (liftA (algebraMap K₀ A c)) = σ c
    rw [hwd _ _ h1]; simp [evH]
  · have h1 : evL (liftA ⟨πL, Algebra.subset_adjoin ⟨0, rfl⟩⟩) = evL (MvPolynomial.X 0) := by
      rw [hliftA]; simp [evL, vAll]
    change evH (liftA ⟨πL, Algebra.subset_adjoin ⟨0, rfl⟩⟩) = z
    rw [hwd _ _ h1]; simp [evH]
  · intro a ha
    have hval := hxHs_obs (liftA a) (List.mem_map_of_mem ha)
    change vHs (evH (liftA a)) = vHs (σ (a : LaurentSeries K₀).leadingCoeff) * vHs z ^ (a : LaurentSeries K₀).order
    dsimp only at hval
    have hEq : MvPolynomial.aeval (Fin.cons πL x) (liftA a) = (a : LaurentSeries K₀) := hliftA a
    rwa [hEq] at hval

end SimultaneousSpecializationAndLift

/-! ## Section 5A: Pure-Ring $\mathcal{L}_{\mathrm{ring}}(t)$ DNF, Shift/Inversion, & PID Bézout Saturation -/

section RingFormulaDNFAndBezoutSaturation

/-- Predicate selecting pure-ring $\mathcal{L}_{\mathrm{ring}}(t)$-formulas inside `ValQFFormula`
(built from `bot`, polynomial equalities `eq p`, and arbitrary Boolean combinations via `imp`). -/
def IsRingFormula {m d : ℕ} : ValQFFormula m d → Prop
  | .bot => True
  | .eq _ => True
  | .valLe _ _ => False
  | .imp φ ψ => IsRingFormula φ ∧ IsRingFormula ψ

variable {K₀ : Type u} [Field K₀]

/-- Convert a `ValQFFormula (r + 1) 1` polynomial `P` with parameter specialization `a : Fin r → K₀`
and uniformizer `tK : K₀` into a bivariate polynomial `Polynomial (Polynomial K₀)` (inner `X` = universal `y`,
outer `X` = existential `x`). -/
noncomputable def mvPolyToBivar {r : ℕ} (tK : K₀) (a : Fin r → K₀)
    (P : MvPolynomial (Fin (r + 1) ⊕ Fin 1) (Polynomial ℤ)) : Polynomial (Polynomial K₀) :=
  MvPolynomial.eval₂
    (Polynomial.C.comp (Polynomial.C.comp (Polynomial.eval₂RingHom (Int.castRingHom K₀) tK)))
    (Sum.elim
      (Fin.addCases (fun i => Polynomial.C (Polynomial.C (a i))) (fun _ => Polynomial.C Polynomial.X))
      (fun _ => Polynomial.X))
    P

theorem bivarAlgEvalHom_mvPolyToBivar {M : Type*} [Field M] (σ : K₀ →+* M)
    {r : ℕ} (tK : K₀) (a : Fin r → K₀) (y x : M)
    (P : MvPolynomial (Fin (r + 1) ⊕ Fin 1) (Polynomial ℤ)) :
    bivarAlgEvalHom σ y x (mvPolyToBivar tK a P) =
      ValQFFormula.evalPoly (σ tK) (Fin.append (σ ∘ a) (fun _ => y)) (fun _ => x) P := by
  unfold mvPolyToBivar ValQFFormula.evalPoly
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.eval₂_C, MvPolynomial.eval₂_C]
    simp only [RingHom.comp_apply, bivarAlgEvalHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    have hcomp : Int.castRingHom M = σ.comp (Int.castRingHom K₀) := by ext; simp
    rw [hcomp, ← Polynomial.hom_eval₂]
  | add p q ihp ihq =>
    rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, map_add, ihp, ihq]
  | mul_X p v ih =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
      map_mul, ih]
    congr 1
    cases v with
    | inl k =>
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simp [bivarAlgEvalHom]
      · simp [bivarAlgEvalHom]
    | inr j =>
      simp [bivarAlgEvalHom]

/-- Translate the inner variable `Y ↦ c + Y` in `Polynomial (Polynomial K₀)`. -/
noncomputable def bivarShiftY (c : K₀) (P : Polynomial (Polynomial K₀)) : Polynomial (Polynomial K₀) :=
  P.map (Polynomial.eval₂RingHom Polynomial.C (Polynomial.C c + Polynomial.X))

theorem bivarAlgEvalHom_bivarShiftY {M : Type*} [Field M] (σ : K₀ →+* M)
    (c : K₀) (ε x : M) (P : Polynomial (Polynomial K₀)) :
    bivarAlgEvalHom σ ε x (bivarShiftY c P) = bivarAlgEvalHom σ (σ c + ε) x P := by
  unfold bivarShiftY bivarAlgEvalHom
  rw [Polynomial.coe_eval₂RingHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map]
  congr 1
  ext q
  · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
      Polynomial.eval₂_add, Polynomial.eval₂_C]

/-- Maximum inner `Y`-degree of a bivariate polynomial `P : Polynomial (Polynomial K₀)`. -/
noncomputable def bivarYDeg (P : Polynomial (Polynomial K₀)) : ℕ :=
  (Finset.range (P.natDegree + 1)).sup fun i => (P.coeff i).natDegree

/-- Clear `Y⁻¹` in `P(Y⁻¹, X)` by multiplying by `Y ^ D` (`D ≥ bivarYDeg P`). -/
noncomputable def bivarRecipY (D : ℕ) (P : Polynomial (Polynomial K₀)) : Polynomial (Polynomial K₀) :=
  ∑ i ∈ Finset.range (P.natDegree + 1),
    Polynomial.C (∑ j ∈ Finset.range (D + 1), Polynomial.C ((P.coeff i).coeff j) * Polynomial.X ^ (D - j)) *
      Polynomial.X ^ i

theorem bivarAlgEvalHom_bivarRecipY {M : Type*} [Field M] (σ : K₀ →+* M)
    {D : ℕ} {P : Polynomial (Polynomial K₀)} (hD : bivarYDeg P ≤ D)
    {ε : M} (hε : ε ≠ 0) (x : M) :
    bivarAlgEvalHom σ ε x (bivarRecipY D P) = ε ^ D * bivarAlgEvalHom σ ε⁻¹ x P := by
  unfold bivarRecipY
  rw [map_sum]
  have hP_eval : bivarAlgEvalHom σ ε⁻¹ x P =
      ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.eval₂ σ ε⁻¹ (P.coeff i) * x ^ i := by
    unfold bivarAlgEvalHom
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    rfl
  rw [hP_eval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_deg : (P.coeff i).natDegree ≤ D :=
    (Finset.le_sup (f := fun k => (P.coeff k).natDegree) hi).trans hD
  rw [map_mul, map_pow]
  have hX : bivarAlgEvalHom σ ε x Polynomial.X = x := by simp [bivarAlgEvalHom]
  rw [hX, ← mul_assoc]
  congr 1
  have hC : bivarAlgEvalHom σ ε x
      (Polynomial.C (∑ j ∈ Finset.range (D + 1), Polynomial.C ((P.coeff i).coeff j) * Polynomial.X ^ (D - j))) =
      ∑ j ∈ Finset.range (D + 1), σ ((P.coeff i).coeff j) * ε ^ (D - j) := by
    have h1 : bivarAlgEvalHom σ ε x
        (Polynomial.C (∑ j ∈ Finset.range (D + 1), Polynomial.C ((P.coeff i).coeff j) * Polynomial.X ^ (D - j))) =
        Polynomial.eval₂RingHom σ ε
          (∑ j ∈ Finset.range (D + 1), Polynomial.C ((P.coeff i).coeff j) * Polynomial.X ^ (D - j)) := by
      unfold bivarAlgEvalHom
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    rw [h1, map_sum]
    refine Finset.sum_congr rfl fun j _ => by simp
  rw [hC, Polynomial.eval₂_eq_sum_range' (f := σ) (x := ε⁻¹) (Nat.lt_succ_of_le hi_deg), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjD : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [inv_pow]
  have hsplit : ε ^ D = ε ^ (D - j) * ε ^ j := by rw [← pow_add, Nat.sub_add_cancel hjD]
  rw [hsplit]
  field_simp [pow_ne_zero j hε]

/-- A pure-ring conjunctive clause `(eqs, neqs)` of bivariate polynomials over `K₀`. -/
abbrev RingClause (K₀ : Type u) [Field K₀] :=
  List (Polynomial (Polynomial K₀)) × List (Polynomial (Polynomial K₀))

/-- Semantic evaluation of a `RingClause` in a field `M` along `σ : K₀ →+* M`. -/
def RingClause.eval {M : Type*} [Field M] (σ : K₀ →+* M) (y x : M) (cl : RingClause K₀) : Prop :=
  (∀ p ∈ cl.1, bivarAlgEvalHom σ y x p = 0) ∧ (∀ q ∈ cl.2, bivarAlgEvalHom σ y x q ≠ 0)

/-- Disjunctive normal form (list of `RingClause`s). -/
abbrev RingDNF (K₀ : Type u) [Field K₀] := List (RingClause K₀)

def RingDNF.eval {M : Type*} [Field M] (σ : K₀ →+* M) (y x : M) (D : RingDNF K₀) : Prop :=
  ∃ cl ∈ D, cl.eval σ y x

/-- Conjunction of two `RingDNF`s by distribution. -/
def RingDNF.and (D₁ D₂ : RingDNF K₀) : RingDNF K₀ :=
  D₁.flatMap fun c₁ => D₂.map fun c₂ => (c₁.1 ++ c₂.1, c₁.2 ++ c₂.2)

private lemma RingDNF.eval_and {M : Type*} [Field M] (σ : K₀ →+* M) (y x : M)
    (D₁ D₂ : RingDNF K₀) :
    (RingDNF.and D₁ D₂).eval σ y x ↔ D₁.eval σ y x ∧ D₂.eval σ y x := by
  simp only [RingDNF.eval, RingDNF.and, List.mem_flatMap, List.mem_map, RingClause.eval]
  constructor
  · rintro ⟨_, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, heq, hne⟩
    exact ⟨⟨c₁, hc₁, fun p hp => heq p (List.mem_append_left _ hp),
        fun q hq => hne q (List.mem_append_left _ hq)⟩,
      ⟨c₂, hc₂, fun p hp => heq p (List.mem_append_right _ hp),
        fun q hq => hne q (List.mem_append_right _ hq)⟩⟩
  · rintro ⟨⟨c₁, hc₁, he1, hn1⟩, ⟨c₂, hc₂, he2, hn2⟩⟩
    refine ⟨(c₁.1 ++ c₂.1, c₁.2 ++ c₂.2), ⟨c₁, hc₁, c₂, hc₂, rfl⟩, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with h | h
      · exact he1 p h
      · exact he2 p h
    · intro q hq
      rcases List.mem_append.mp hq with h | h
      · exact hn1 q h
      · exact hn2 q h

/-- Negation of a single `RingClause` as a `RingDNF`. -/
def RingClause.negDNF (cl : RingClause K₀) : RingDNF K₀ :=
  cl.1.map (fun p => ([], [p])) ++ cl.2.map (fun q => ([q], []))

private lemma RingClause.eval_negDNF {M : Type*} [Field M] (σ : K₀ →+* M) (y x : M)
    (cl : RingClause K₀) :
    cl.negDNF.eval σ y x ↔ ¬ cl.eval σ y x := by
  classical
  simp only [RingDNF.eval, RingClause.negDNF, List.mem_append, List.mem_map, RingClause.eval,
    not_and_or, not_forall, not_not]
  constructor
  · rintro ⟨_, (⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩), h1, h2⟩
    · exact Or.inl ⟨p, hp, h2 p List.mem_cons_self⟩
    · exact Or.inr ⟨q, hq, h1 q List.mem_cons_self⟩
  · rintro (⟨p, hp, hne⟩ | ⟨q, hq, heq⟩)
    · refine ⟨([], [p]), Or.inl ⟨p, hp, rfl⟩, by simp, ?_⟩
      intro r hr; rw [List.mem_singleton.mp hr]; exact hne
    · refine ⟨([q], []), Or.inr ⟨q, hq, rfl⟩, ?_, by simp⟩
      intro r hr; rw [List.mem_singleton.mp hr]; exact heq

/-- Negation of a `RingDNF` as a `RingDNF`. -/
def RingDNF.neg : RingDNF K₀ → RingDNF K₀
  | [] => [([], [])]
  | cl :: rest => RingDNF.and cl.negDNF (RingDNF.neg rest)

private lemma RingDNF.eval_neg {M : Type*} [Field M] (σ : K₀ →+* M) (y x : M)
    (D : RingDNF K₀) :
    D.neg.eval σ y x ↔ ¬ D.eval σ y x := by
  induction D with
  | nil => simp [RingDNF.neg, RingDNF.eval, RingClause.eval]
  | cons cl rest ih =>
    rw [RingDNF.neg, RingDNF.eval_and, RingClause.eval_negDNF, ih]
    simp [RingDNF.eval, not_or]

/-- **Pure-Ring DNF Theorem:**
Every quantifier-free $\mathcal{L}_{\mathrm{ring}}(t)$-formula `φ : ValQFFormula (r + 1) 1`
(with `IsRingFormula φ`) converts into a single `RingDNF K₀` that is semantically equivalent to
`φ` over **EVERY** field extension `σ : K₀ →+* M` and every valuation `vM`! -/
theorem ringFormula_exists_dnf {r : ℕ} (tK : K₀) (a : Fin r → K₀)
    (φ : ValQFFormula (r + 1) 1) (hRing : IsRingFormula φ) :
    ∃ D : RingDNF K₀,
      ∀ {M : Type*} [Field M] {ΓM : Type*} [LinearOrderedCommGroupWithZero ΓM]
        (vM : Valuation M ΓM) (σ : K₀ →+* M) (y x : M),
        φ.eval vM (σ tK) (Fin.append (σ ∘ a) (fun _ => y)) (fun _ => x) ↔ D.eval σ y x := by
  induction φ with
  | bot =>
    refine ⟨[], fun _ _ _ _ => ?_⟩
    simp [ValQFFormula.eval, RingDNF.eval]
  | eq p =>
    refine ⟨[([mvPolyToBivar tK a p], [])], fun _ σ y x => ?_⟩
    simp [ValQFFormula.eval, RingDNF.eval, RingClause.eval, bivarAlgEvalHom_mvPolyToBivar]
  | valLe _ _ => exact absurd hRing id
  | imp φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨D₁, hD₁⟩ := ih₁ hRing.1
    obtain ⟨D₂, hD₂⟩ := ih₂ hRing.2
    refine ⟨D₁.neg ++ D₂, fun vM σ y x => ?_⟩
    rw [ValQFFormula.eval, hD₁ vM σ y x, hD₂ vM σ y x, imp_iff_not_or, ← RingDNF.eval_neg]
    constructor
    · rintro (⟨c, hc, he⟩ | ⟨c, hc, he⟩)
      · exact ⟨c, List.mem_append_left _ hc, he⟩
      · exact ⟨c, List.mem_append_right _ hc, he⟩
    · rintro ⟨c, hc, he⟩
      rcases List.mem_append.mp hc with h | h
      · exact Or.inl ⟨c, h, he⟩
      · exact Or.inr ⟨c, h, he⟩

private lemma list_prod_ne_zero_w11 {R : Type*} [CommRing R] [IsDomain R] {l : List R}
    (hl : ∀ x ∈ l, x ≠ 0) : l.prod ≠ 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons]
    exact mul_ne_zero (hl a List.mem_cons_self) (ih fun x hx => hl x (List.mem_cons_of_mem a hx))

/-- Iterative PID saturation of `d` against `Q` in `Polynomial E`:
factors `d = f * g` with `IsUnit (gcd f Q)` (hence Bézout `A * f + B * Q = 1`) and `g ∣ Q ^ d.natDegree`! -/
private lemma poly_pid_saturate {E : Type*} [Field E] (d Q : Polynomial E) (hd : d ≠ 0) :
    ∃ (f g A B W : Polynomial E),
      d = f * g ∧ A * f + B * Q = 1 ∧ g * W = Q ^ d.natDegree := by
  classical
  suffices h : ∀ (n : ℕ) (d : Polynomial E), d ≠ 0 → d.natDegree ≤ n →
      ∃ (f g A B W : Polynomial E),
        d = f * g ∧ A * f + B * Q = 1 ∧ g * W = Q ^ n by
    exact h d.natDegree d hd le_rfl
  intro n
  induction n with
  | zero =>
    intro d hd hdeg
    have hunit : IsUnit d := Polynomial.isUnit_iff_degree_eq_zero.mpr
      (Polynomial.degree_eq_natDegree hd ▸ by rw [Nat.le_zero.mp hdeg]; rfl)
    obtain ⟨u, hu⟩ := hunit
    refine ⟨d, 1, (u⁻¹ : (Polynomial E)ˣ), 0, 1, by simp, ?_, by simp⟩
    rw [zero_mul, add_zero, ← hu, Units.inv_mul]
  | succ n ih =>
    intro d hd hdeg
    let g₀ : Polynomial E := EuclideanDomain.gcd d Q
    have hg₀_dvd_d : g₀ ∣ d := EuclideanDomain.gcd_dvd_left d Q
    have hg₀_dvd_Q : g₀ ∣ Q := EuclideanDomain.gcd_dvd_right d Q
    have hg₀_ne : g₀ ≠ 0 := fun h0 => hd (zero_dvd_iff.mp (h0 ▸ hg₀_dvd_d))
    by_cases hunit : IsUnit g₀
    · obtain ⟨u, hu⟩ := hunit
      have hbez := EuclideanDomain.gcd_eq_gcd_ab d Q
      refine ⟨d, 1, (u⁻¹ : (Polynomial E)ˣ) * EuclideanDomain.gcdA d Q,
        (u⁻¹ : (Polynomial E)ˣ) * EuclideanDomain.gcdB d Q, Q ^ (n + 1), by simp, ?_, by simp⟩
      have h1 : (u⁻¹ : (Polynomial E)ˣ) * g₀ = 1 := by rw [← hu, Units.inv_mul]
      calc (u⁻¹ : (Polynomial E)ˣ) * EuclideanDomain.gcdA d Q * d +
            (u⁻¹ : (Polynomial E)ˣ) * EuclideanDomain.gcdB d Q * Q
          = (u⁻¹ : (Polynomial E)ˣ) * (d * EuclideanDomain.gcdA d Q + Q * EuclideanDomain.gcdB d Q) := by ring
        _ = (u⁻¹ : (Polynomial E)ˣ) * g₀ := by rw [← hbez]
        _ = 1 := h1
    · obtain ⟨d', hd'⟩ := hg₀_dvd_d
      obtain ⟨q', hq'⟩ := hg₀_dvd_Q
      have hd'_ne : d' ≠ 0 := fun h0 => hd (by rw [hd', h0, mul_zero])
      have hg₀_pos : 0 < g₀.natDegree := by
        by_contra h0
        have hdeg0 : g₀.natDegree = 0 := by omega
        exact hunit (Polynomial.isUnit_iff_degree_eq_zero.mpr
          (Polynomial.degree_eq_natDegree hg₀_ne ▸ by rw [hdeg0]; rfl))
      have hd'_deg : d'.natDegree ≤ n := by
        have hsum : d.natDegree = g₀.natDegree + d'.natDegree := by
          rw [hd', Polynomial.natDegree_mul hg₀_ne hd'_ne]
        omega
      obtain ⟨f, g, A, B, W, hfg, hbez, hgW⟩ := ih d' hd'_ne hd'_deg
      refine ⟨f, g₀ * g, A, B, q' * W, ?_, hbez, ?_⟩
      · rw [hd', hfg]; ring
      · rw [pow_succ', ← hgW, hq']; ring

/-- Folded GCD in a `EuclideanDomain` with explicit Bézout linear combination. -/
private lemma list_gcd_bezout {E : Type*} [Field E] (ps : List (Polynomial E)) :
    ∃ (d : Polynomial E) (us : List (Polynomial E)),
      (∀ p ∈ ps, d ∣ p) ∧
      (d = 0 ↔ ∀ p ∈ ps, p = 0) ∧
      (List.zipWith (· * ·) us ps).sum = d := by
  classical
  induction ps with
  | nil => exact ⟨0, [], by simp, by simp, by simp⟩
  | cons p rest ih =>
    obtain ⟨d_r, us_r, hd_dvd, hd_zero, hd_sum⟩ := ih
    let d := EuclideanDomain.gcd p d_r
    let a := EuclideanDomain.gcdA p d_r
    let b := EuclideanDomain.gcdB p d_r
    refine ⟨d, a :: us_r.map (b * ·), ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with hqp | hmem
      · rw [hqp]; exact EuclideanDomain.gcd_dvd_left p d_r
      · exact dvd_trans (EuclideanDomain.gcd_dvd_right p d_r) (hd_dvd q hmem)
    · constructor
      · intro hd0 q hq
        have hdvd_p : d ∣ p := EuclideanDomain.gcd_dvd_left p d_r
        have hdvd_r : d ∣ d_r := EuclideanDomain.gcd_dvd_right p d_r
        rw [hd0, zero_dvd_iff] at hdvd_p hdvd_r
        rcases List.mem_cons.mp hq with hqp | hmem
        · rw [hqp]; exact hdvd_p
        · exact (hd_zero.mp hdvd_r) q hmem
      · intro hall
        have hp0 : p = 0 := hall p List.mem_cons_self
        have hdr0 : d_r = 0 := hd_zero.mpr fun q hq => hall q (List.mem_cons_of_mem p hq)
        simp [d, hp0, hdr0]
    · simp only [List.zipWith_cons_cons, List.sum_cons]
      have hzip_mul : (List.zipWith (· * ·) (us_r.map (b * ·)) rest).sum =
          b * (List.zipWith (· * ·) us_r rest).sum := by
        clear hd_dvd hd_zero hd_sum d a
        induction us_r generalizing rest with
        | nil => simp
        | cons u ut ihu =>
          cases rest with
          | nil => simp
          | cons r rt => simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, ihu rt]; ring
      rw [hzip_mul, hd_sum, mul_comm a p, mul_comm b d_r, ← EuclideanDomain.gcd_eq_gcd_ab p d_r]

/-- **3-Way PID GCD + Bézout Saturation Reduction for Any `RingClause K₀`:**
Every pure-ring conjunctive clause `(eqs, neqs)` over `K₀[Y][X]` reduces (away from a single
nonzero denominator polynomial `badZ ∈ K₀[Y]`) to ONE of:
1. **Trivially False** (empty solution set),
2. **1D Generic Open** (always solvable in ANY infinite field `M` whenever `badZ(y) ≠ 0`), OR
3. **0D Algebraic Curve** (exact equivalence with a single polynomial `f(y, x) = 0` of `deg_x f ≥ 1`)! -/
theorem ringClause_bezout_reduce (cl : RingClause K₀) :
    (∃ badZ : Polynomial K₀, badZ ≠ 0 ∧
      ∀ {M : Type v} [Field M] (σ : K₀ →+* M) (y x : M),
        (badZ.map σ).eval y ≠ 0 → ¬ cl.eval σ y x) ∨
    (∃ badZ : Polynomial K₀, badZ ≠ 0 ∧
      ∀ {M : Type v} [Field M] [Infinite M] (σ : K₀ →+* M) (y : M),
        (badZ.map σ).eval y ≠ 0 → ∃ x : M, cl.eval σ y x) ∨
    (∃ (f : Polynomial (Polynomial K₀)) (badZ : Polynomial K₀),
      f ≠ 0 ∧ 1 ≤ f.natDegree ∧ badZ ≠ 0 ∧
      ∀ {M : Type v} [Field M] (σ : K₀ →+* M) (y x : M),
        (badZ.map σ).eval y ≠ 0 → (cl.eval σ y x ↔ bivarAlgEvalHom σ y x f = 0)) := by
  classical
  let πL : LaurentSeries K₀ := HahnSeries.single (1 : ℤ) 1
  let E : IntermediateField K₀ (LaurentSeries K₀) :=
    IntermediateField.adjoin K₀ ({πL} : Set (LaurentSeries K₀))
  let πE : E := ⟨πL, IntermediateField.subset_adjoin K₀ _ rfl⟩
  obtain ⟨_, haeval_πE_inj, hclear_polyE⟩ := laurent_aeval_piE_props_w11 (K₀ := K₀)
  let toE : Polynomial (Polynomial K₀) →+* Polynomial E :=
    Polynomial.mapRingHom (Polynomial.aeval πE).toRingHom
  have htoE_inj : Function.Injective toE :=
    Polynomial.map_injective (Polynomial.aeval πE).toRingHom haeval_πE_inj
  have hbivar_C : ∀ {M : Type v} [Field M] (σ : K₀ →+* M) (y x : M) (c : Polynomial K₀),
      bivarAlgEvalHom σ y x (Polynomial.C c) = (c.map σ).eval y := fun σ y x c => by
    simp only [bivarAlgEvalHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval_map]
  by_cases hq_zero : ∃ q ∈ cl.2, q = 0
  · obtain ⟨q, hq_mem, rfl⟩ := hq_zero
    refine Or.inl ⟨1, one_ne_zero, fun σ y x _ hcl => ?_⟩
    exact hcl.2 0 hq_mem (by simp)
  push Not at hq_zero
  by_cases hp_all0 : ∀ p ∈ cl.1, p = 0
  · let badZ : Polynomial K₀ := (cl.2.map Polynomial.leadingCoeff).prod
    have hbadZ_ne : badZ ≠ 0 := by
      refine list_prod_ne_zero_w11 ?_
      rintro c hc
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
      exact Polynomial.leadingCoeff_ne_zero.mpr (hq_zero q hq)
    refine Or.inr (Or.inl ⟨badZ, hbadZ_ne, fun {M} _ _ σ y hy => ?_⟩)
    let evalY : Polynomial K₀ →+* M := Polynomial.eval₂RingHom σ y
    let prodPoly : Polynomial M := (cl.2.map (Polynomial.map evalY)).prod
    have hprod_ne : prodPoly ≠ 0 := by
      refine list_prod_ne_zero_w11 ?_
      rintro r hr
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
      intro h0
      have hlc0 : (q.leadingCoeff.map σ).eval y = 0 := by
        have h1 := congrArg (fun f : Polynomial M => f.coeff q.natDegree) h0
        rw [Polynomial.coeff_map, Polynomial.coeff_zero] at h1
        change (q.leadingCoeff.map σ).eval y = 0
        rw [Polynomial.eval_map]
        exact h1
      have hdvd : q.leadingCoeff ∣ badZ := List.dvd_prod (List.mem_map_of_mem hq)
      obtain ⟨w, hw⟩ := hdvd
      apply hy
      rw [hw, Polynomial.map_mul, Polynomial.eval_mul, hlc0, zero_mul]
    have hex_x : ∃ x : M, prodPoly.eval x ≠ 0 := by
      by_contra hall; push Not at hall
      have hsub : (Set.univ : Set M) ⊆ (prodPoly.roots.toFinset : Set M) := fun x _ => by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hprod_ne]
        exact hall x
      exact Set.infinite_univ ((prodPoly.roots.toFinset.finite_toSet).subset hsub)
    obtain ⟨x, hx⟩ := hex_x
    refine ⟨x, fun p hp => by rw [hp_all0 p hp, map_zero], fun q hq hqx => ?_⟩
    apply hx
    have hmap_eval : (q.map evalY).eval x = bivarAlgEvalHom σ y x q := by
      unfold bivarAlgEvalHom evalY
      rw [Polynomial.eval_map, Polynomial.coe_eval₂RingHom]
    have hdvd : q.map evalY ∣ prodPoly := List.dvd_prod (List.mem_map_of_mem hq)
    obtain ⟨w, hw⟩ := hdvd
    rw [hw, Polynomial.eval_mul, hmap_eval, hqx, zero_mul]
  · push Not at hp_all0
    let psE : List (Polynomial E) := cl.1.map toE
    let qsE : List (Polynomial E) := cl.2.map toE
    obtain ⟨dE, usE, hd_dvd, hd_zero, hd_sum⟩ := list_gcd_bezout psE
    have hdE_ne : dE ≠ 0 := by
      intro h0
      obtain ⟨p, hp_mem, hp_ne⟩ := hp_all0
      have h1 := hd_zero.mp h0 (toE p) (List.mem_map_of_mem hp_mem)
      exact hp_ne (htoE_inj (h1.trans (map_zero toE).symm))
    let QE : Polynomial E := qsE.prod
    have hQE_ne : QE ≠ 0 := by
      refine list_prod_ne_zero_w11 ?_
      rintro qE hqE
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hqE
      exact fun h0 => hq_zero q hq (htoE_inj (h0.trans (map_zero toE).symm))
    obtain ⟨fE, gE, AE, BE, WE, hdfg, hbez, hgW⟩ := poly_pid_saturate dE QE hdE_ne
    have hfE_ne : fE ≠ 0 := fun h0 => hdE_ne (by rw [hdfg, h0, zero_mul])
    obtain ⟨Dd, dB, hDd_ne, hdB_map⟩ := hclear_polyE dE
    obtain ⟨Df, fB, hDf_ne, hfB_map⟩ := hclear_polyE fE
    obtain ⟨Dg, gB, hDg_ne, hgB_map⟩ := hclear_polyE gE
    obtain ⟨DA, AB, hDA_ne, hAB_map⟩ := hclear_polyE AE
    obtain ⟨DB, BB, hDB_ne, hBB_map⟩ := hclear_polyE BE
    obtain ⟨DW, WB, hDW_ne, hWB_map⟩ := hclear_polyE WE
    have hfB_ne : fB ≠ 0 := by
      intro h0
      rw [h0, Polynomial.map_zero] at hfB_map
      have hDne : (Polynomial.aeval πE Df : E) ≠ 0 :=
        fun h => hDf_ne (haeval_πE_inj (h.trans (map_zero _).symm))
      exact hfE_ne ((mul_eq_zero.mp hfB_map.symm).resolve_left (Polynomial.C_ne_zero.mpr hDne))
    have hv_each : ∀ i : Fin cl.1.length, ∃ (Dv : Polynomial K₀) (vB : Polynomial (Polynomial K₀)),
        Dv ≠ 0 ∧ Polynomial.C (Dv * Dd) * (cl.1.get i) = dB * vB := by
      intro i
      obtain ⟨vE, hvE⟩ := hd_dvd (toE (cl.1.get i)) (List.mem_map_of_mem (List.get_mem cl.1 i))
      obtain ⟨Dv, vB, hDv_ne, hvB_map⟩ := hclear_polyE vE
      refine ⟨Dv, vB, hDv_ne, ?_⟩
      apply htoE_inj
      change (Polynomial.C (Dv * Dd) * cl.1.get i).map (Polynomial.aeval πE).toRingHom =
        (dB * vB).map (Polynomial.aeval πE).toRingHom
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul, hdB_map, hvB_map,
        show (cl.1.get i).map (Polynomial.aeval πE).toRingHom = toE (cl.1.get i) from rfl, hvE]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
      ring
    choose Dv vB hDv_ne hvB_eq using hv_each
    have hu_clear : ∃ (Du : Polynomial K₀) (usB : List (Polynomial (Polynomial K₀))),
        Du ≠ 0 ∧ (List.zipWith (· * ·) usB cl.1).sum * Polynomial.C Dd = Polynomial.C Du * dB := by
      have hex : ∀ j : Fin usE.length, ∃ (Dj : Polynomial K₀) (uBj : Polynomial (Polynomial K₀)),
          Dj ≠ 0 ∧ uBj.map (Polynomial.aeval πE).toRingHom = Polynomial.C (Polynomial.aeval πE Dj) * usE.get j :=
        fun j => hclear_polyE (usE.get j)
      choose Dj uBj hDj_ne huBj using hex
      let Du : Polynomial K₀ := ∏ j : Fin usE.length, Dj j
      have hDu_ne : Du ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hDj_ne j
      let usB : List (Polynomial (Polynomial K₀)) :=
        (List.finRange usE.length).map fun j =>
          Polynomial.C (∏ k ∈ Finset.univ.erase j, Dj k) * uBj j
      refine ⟨Du, usB, hDu_ne, ?_⟩
      apply htoE_inj
      have hzip_map : toE (List.zipWith (· * ·) usB cl.1).sum =
          Polynomial.C (Polynomial.aeval πE Du) * (List.zipWith (· * ·) usE psE).sum := by
        have h1 : usB.map toE = usE.map (Polynomial.C (Polynomial.aeval πE Du) * ·) := by
          apply List.ext_getElem
          · simp [usB]
          · intro n hn1 hn2
            have hn_us : n < usE.length := by simpa using hn2
            simp only [usB, List.getElem_map, List.getElem_finRange]
            let jf : Fin usE.length := ⟨n, hn_us⟩
            change (Polynomial.C (∏ k ∈ Finset.univ.erase jf, Dj k) * uBj jf).map
              (Polynomial.aeval πE).toRingHom =
              Polynomial.C (Polynomial.aeval πE Du) * usE.get jf
            rw [Polynomial.map_mul, Polynomial.map_C, huBj jf]
            have hDu_split : Du = Dj jf * ∏ k ∈ Finset.univ.erase jf, Dj k :=
              (Finset.mul_prod_erase Finset.univ Dj (Finset.mem_univ jf)).symm
            rw [hDu_split]
            simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
            ring
        have hmap_sum : ∀ (l₁ l₂ : List (Polynomial (Polynomial K₀))),
            toE (List.zipWith (· * ·) l₁ l₂).sum =
              (List.zipWith (· * ·) (l₁.map toE) (l₂.map toE)).sum := by
          intro l₁ l₂
          induction l₁ generalizing l₂ with
          | nil => simp
          | cons a atail iha =>
            cases l₂ with
            | nil => simp
            | cons b btail => simp [iha btail]
        have hzip_scale : ∀ (c : Polynomial E) (l₁ l₂ : List (Polynomial E)),
            (List.zipWith (· * ·) (l₁.map (c * ·)) l₂).sum = c * (List.zipWith (· * ·) l₁ l₂).sum := by
          intro c l₁ l₂
          induction l₁ generalizing l₂ with
          | nil => simp
          | cons a atail iha =>
            cases l₂ with
            | nil => simp
            | cons b btail => simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, iha btail]; ring
        rw [hmap_sum, h1, hzip_scale]
      rw [map_mul, hzip_map, hd_sum, map_mul]
      change Polynomial.C (Polynomial.aeval πE Du) * dE *
          (Polynomial.C Dd).map (Polynomial.aeval πE).toRingHom =
        (Polynomial.C Du).map (Polynomial.aeval πE).toRingHom *
          dB.map (Polynomial.aeval πE).toRingHom
      rw [Polynomial.map_C, Polynomial.map_C, hdB_map]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      ring
    obtain ⟨Du, usB, hDu_ne, husB_eq⟩ := hu_clear
    let QB : Polynomial (Polynomial K₀) := cl.2.prod
    have hQB_toE : toE QB = QE := by
      dsimp only [QB, QE, qsE]; rw [map_list_prod]
    have h_dfg_B : Polynomial.C (Df * Dg) * dB = Polynomial.C Dd * (fB * gB) := by
      apply htoE_inj
      change (Polynomial.C (Df * Dg) * dB).map (Polynomial.aeval πE).toRingHom =
        (Polynomial.C Dd * (fB * gB)).map (Polynomial.aeval πE).toRingHom
      rw [Polynomial.map_mul, Polynomial.map_C, hdB_map, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_mul, hfB_map, hgB_map, hdfg]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]; ring
    have h_bez_B : Polynomial.C DB * (AB * fB) + Polynomial.C (DA * Df) * (BB * QB) =
        Polynomial.C (DA * Df * DB) := by
      apply htoE_inj
      have h1 : toE (Polynomial.C DB * (AB * fB) + Polynomial.C (DA * Df) * (BB * QB)) =
          Polynomial.C (Polynomial.aeval πE (DA * Df * DB)) * (AE * fE + BE * QE) := by
        simp only [map_add, map_mul, hQB_toE]
        change (Polynomial.C DB).map (Polynomial.aeval πE).toRingHom *
            (AB.map (Polynomial.aeval πE).toRingHom * fB.map (Polynomial.aeval πE).toRingHom) +
          ((Polynomial.C DA).map (Polynomial.aeval πE).toRingHom *
            (Polynomial.C Df).map (Polynomial.aeval πE).toRingHom) *
            (BB.map (Polynomial.aeval πE).toRingHom * QE) = _
        rw [Polynomial.map_C, Polynomial.map_C, Polynomial.map_C, hAB_map, hfB_map, hBB_map]
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]; ring
      rw [h1, hbez, mul_one]
      change Polynomial.C (Polynomial.aeval πE (DA * Df * DB)) =
        (Polynomial.C (DA * Df * DB)).map (Polynomial.aeval πE).toRingHom
      rw [Polynomial.map_C]; rfl
    have h_gW_B : gB * WB = Polynomial.C (Dg * DW) * QB ^ dE.natDegree := by
      apply htoE_inj
      rw [map_mul, map_mul, map_pow, hQB_toE]
      change gB.map (Polynomial.aeval πE).toRingHom * WB.map (Polynomial.aeval πE).toRingHom =
        (Polynomial.C (Dg * DW)).map (Polynomial.aeval πE).toRingHom * QE ^ dE.natDegree
      rw [hgB_map, hWB_map, Polynomial.map_C, ← hgW]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]; ring
    let badZ : Polynomial K₀ :=
      Dd * Df * Dg * DA * DB * DW * Du * (∏ i : Fin cl.1.length, Dv i)
    have hbadZ_ne : badZ ≠ 0 := by
      dsimp only [badZ]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero hDd_ne hDf_ne) hDg_ne) hDA_ne) hDB_ne) hDW_ne) hDu_ne)
        (Finset.prod_ne_zero_iff.mpr fun i _ => hDv_ne i)
    have hbad_div : ∀ {M : Type v} [Field M] (σ : K₀ →+* M) (y : M),
        (badZ.map σ).eval y ≠ 0 →
        (Dd.map σ).eval y ≠ 0 ∧ (Df.map σ).eval y ≠ 0 ∧ (Dg.map σ).eval y ≠ 0 ∧
        (DA.map σ).eval y ≠ 0 ∧ (DB.map σ).eval y ≠ 0 ∧ (DW.map σ).eval y ≠ 0 ∧
        (Du.map σ).eval y ≠ 0 ∧ ∀ i : Fin cl.1.length, ((Dv i).map σ).eval y ≠ 0 := by
      intro M _ σ y hy
      have hfac : ∀ c : Polynomial K₀, c ∣ badZ → (c.map σ).eval y ≠ 0 := fun c ⟨w, hw⟩ h0 => by
        apply hy; rw [hw, Polynomial.map_mul, Polynomial.eval_mul, h0, zero_mul]
      refine ⟨hfac Dd ?_, hfac Df ?_, hfac Dg ?_, hfac DA ?_, hfac DB ?_, hfac DW ?_, hfac Du ?_,
        fun i => hfac (Dv i) ?_⟩
      · exact ⟨Df * Dg * DA * DB * DW * Du * (∏ i, Dv i), by dsimp only [badZ]; ring⟩
      · exact ⟨Dd * Dg * DA * DB * DW * Du * (∏ i, Dv i), by dsimp only [badZ]; ring⟩
      · exact ⟨Dd * Df * DA * DB * DW * Du * (∏ i, Dv i), by dsimp only [badZ]; ring⟩
      · exact ⟨Dd * Df * Dg * DB * DW * Du * (∏ i, Dv i), by dsimp only [badZ]; ring⟩
      · exact ⟨Dd * Df * Dg * DA * DW * Du * (∏ i, Dv i), by dsimp only [badZ]; ring⟩
      · exact ⟨Dd * Df * Dg * DA * DB * Du * (∏ i, Dv i), by dsimp only [badZ]; ring⟩
      · exact ⟨Dd * Df * Dg * DA * DB * DW * (∏ i, Dv i), by dsimp only [badZ]; ring⟩
      · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem Dv (Finset.mem_univ i)) _
    have hequiv : ∀ {M : Type v} [Field M] (σ : K₀ →+* M) (y x : M),
        (badZ.map σ).eval y ≠ 0 → (cl.eval σ y x ↔ bivarAlgEvalHom σ y x fB = 0) := by
      intro M _ σ y x hy
      obtain ⟨hDd, hDf, hDg, hDA, hDB, hDW, hDu, hDv⟩ := hbad_div σ y hy
      constructor
      · intro ⟨hp_eq, hq_ne⟩
        have hzip0 : bivarAlgEvalHom σ y x (List.zipWith (· * ·) usB cl.1).sum = 0 := by
          have hgen_zip : ∀ (l₁ l₂ : List (Polynomial (Polynomial K₀))),
              (∀ p ∈ l₂, bivarAlgEvalHom σ y x p = 0) →
              bivarAlgEvalHom σ y x (List.zipWith (· * ·) l₁ l₂).sum = 0 := by
            intro l₁ l₂
            induction l₁ generalizing l₂ with
            | nil => intro _; simp
            | cons a atail iha =>
              intro hl2
              cases l₂ with
              | nil => simp
              | cons b btail =>
                simp only [List.zipWith_cons_cons, List.sum_cons, map_add, map_mul]
                rw [hl2 b List.mem_cons_self, mul_zero, zero_add]
                exact iha btail fun p hp => hl2 p (List.mem_cons_of_mem b hp)
          exact hgen_zip usB cl.1 hp_eq
        have hdB0 : bivarAlgEvalHom σ y x dB = 0 := by
          have h1 := congrArg (bivarAlgEvalHom σ y x) husB_eq
          rw [map_mul, hzip0, zero_mul, map_mul, hbivar_C] at h1
          exact (mul_eq_zero.mp h1.symm).resolve_left hDu
        have hfg0 : bivarAlgEvalHom σ y x fB * bivarAlgEvalHom σ y x gB = 0 := by
          have h1 := congrArg (bivarAlgEvalHom σ y x) h_dfg_B
          rw [map_mul, hdB0, mul_zero, map_mul, map_mul, hbivar_C] at h1
          exact (mul_eq_zero.mp h1.symm).resolve_left hDd
        have hQB_ne : bivarAlgEvalHom σ y x QB ≠ 0 := by
          dsimp only [QB]; rw [map_list_prod]
          refine list_prod_ne_zero_w11 ?_
          rintro v hv; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv; exact hq_ne q hq
        have hgB_ne : bivarAlgEvalHom σ y x gB ≠ 0 := by
          intro h0
          have h1 := congrArg (bivarAlgEvalHom σ y x) h_gW_B
          rw [map_mul, h0, zero_mul, map_mul, map_pow, hbivar_C, Polynomial.map_mul, Polynomial.eval_mul] at h1
          exact mul_ne_zero (mul_ne_zero hDg hDW) (pow_ne_zero _ hQB_ne) h1.symm
        exact (mul_eq_zero.mp hfg0).resolve_right hgB_ne
      · intro hfB0
        have hdB0 : bivarAlgEvalHom σ y x dB = 0 := by
          have h1 := congrArg (bivarAlgEvalHom σ y x) h_dfg_B
          simp only [map_mul, hfB0, zero_mul, mul_zero, hbivar_C] at h1
          exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hDf hDg)
        have hp_all : ∀ p ∈ cl.1, bivarAlgEvalHom σ y x p = 0 := by
          intro p hp
          obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
          have h1 := congrArg (bivarAlgEvalHom σ y x) (hvB_eq i)
          simp only [map_mul, hdB0, zero_mul, hbivar_C] at h1
          exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (hDv i) hDd)
        have hQB_ne : bivarAlgEvalHom σ y x QB ≠ 0 := by
          intro h0
          have h1 := congrArg (bivarAlgEvalHom σ y x) h_bez_B
          simp only [map_add, map_mul, hfB0, h0, mul_zero, zero_add, hbivar_C] at h1
          exact mul_ne_zero (mul_ne_zero hDA hDf) hDB h1.symm
        refine ⟨hp_all, fun q hq hq0 => hQB_ne ?_⟩
        obtain ⟨w, hw⟩ := List.dvd_prod hq
        change bivarAlgEvalHom σ y x cl.2.prod = 0
        rw [hw, map_mul, hq0, zero_mul]
    by_cases hfdeg : fB.natDegree = 0
    · have hfB_C : fB = Polynomial.C (fB.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hfdeg
      have hc0_ne : fB.coeff 0 ≠ 0 := fun h0 => hfB_ne (by rw [hfB_C, h0, map_zero])
      refine Or.inl ⟨badZ * fB.coeff 0, mul_ne_zero hbadZ_ne hc0_ne, fun σ y x hy hcl => ?_⟩
      rw [Polynomial.map_mul, Polynomial.eval_mul] at hy
      have hne_bad : (badZ.map σ).eval y ≠ 0 := left_ne_zero_of_mul hy
      have hne_c0 : ((fB.coeff 0).map σ).eval y ≠ 0 := right_ne_zero_of_mul hy
      have hf0 := (hequiv σ y x hne_bad).mp hcl
      rw [hfB_C, hbivar_C] at hf0
      exact hne_c0 hf0
    · exact Or.inr (Or.inr ⟨fB, badZ, hfB_ne, Nat.pos_of_ne_zero hfdeg, hbadZ_ne, hequiv⟩)

end RingFormulaDNFAndBezoutSaturation

/-! ## Section 5B: Local Curve Disjunction Section Rigidity & Unconditional $\Sigma_3(1,1)$ Transfer -/

section UnconditionalSigma3DimOneTransfer

variable {K₀ : Type u} [Field K₀] {ΓK : Type v} [LinearOrderedCommGroupWithZero ΓK]

/-- The uniformizer `Z = HahnSeries.single 1 1` in `LaurentSeries K₀`. -/
noncomputable def laurentPi (K₀ : Type u) [Field K₀] : LaurentSeries K₀ :=
  HahnSeries.single (1 : ℤ) (1 : K₀)

/-- The rational function subfield `E0 = K₀(Z) ⊆ LaurentSeries K₀`. -/
noncomputable def laurentE0 (K₀ : Type u) [Field K₀] : IntermediateField K₀ (LaurentSeries K₀) :=
  IntermediateField.adjoin K₀ ({laurentPi K₀} : Set (LaurentSeries K₀))

/-- The relative algebraic closure `F` of `E0 = K₀(Z)` inside `LaurentSeries K₀`. -/
noncomputable def laurentRelAlg (K₀ : Type u) [Field K₀] : IntermediateField K₀ (LaurentSeries K₀) :=
  { carrier := { α : LaurentSeries K₀ | IsIntegral (laurentE0 K₀) α }
    add_mem' := fun ha hb => ha.add hb
    mul_mem' := fun ha hb => ha.mul hb
    zero_mem' := isIntegral_zero
    one_mem' := isIntegral_one
    inv_mem' := fun {α} ha => by
      change IsIntegral (laurentE0 K₀) α at ha
      change IsIntegral (laurentE0 K₀) α⁻¹
      by_cases h0 : α = 0
      · rw [h0, inv_zero]; exact isIntegral_zero
      · rw [← isAlgebraic_iff_isIntegral]
        let mp := minpoly (laurentE0 K₀) α
        have hmp_irred : Irreducible mp := minpoly.irreducible ha
        have hmp_eval : Polynomial.aeval α mp = 0 := minpoly.aeval (laurentE0 K₀) α
        have hmp_c0 : mp.coeff 0 ≠ 0 := by
          intro hc0
          obtain ⟨r, hr⟩ := Polynomial.X_dvd_iff.mpr hc0
          rcases hmp_irred.isUnit_or_isUnit hr with hX | hrU
          · exact Polynomial.not_isUnit_X hX
          · have hr0 : Polynomial.aeval α r ≠ 0 := by
              obtain ⟨u, hu⟩ := hrU
              intro h0r
              have h1 := congrArg (Polynomial.aeval α) (Units.mul_inv u)
              rw [map_mul, map_one, hu, h0r, zero_mul] at h1
              exact zero_ne_one h1
            have hX0 : α * Polynomial.aeval α r = 0 := by
              simpa [hr, map_mul, Polynomial.aeval_X] using hmp_eval
            exact hr0 ((mul_eq_zero.mp hX0).resolve_left h0)
        refine ⟨mp.reverse, ?_, ?_⟩
        · intro hrev0
          have h1 : mp.reverse.coeff mp.natDegree = mp.coeff 0 := by
            rw [Polynomial.coeff_reverse, Polynomial.revAt_le le_rfl, Nat.sub_self]
          rw [hrev0, Polynomial.coeff_zero] at h1
          exact hmp_c0 h1.symm
        · have hrev_eval : Polynomial.aeval α⁻¹ mp.reverse =
              α⁻¹ ^ mp.natDegree * Polynomial.aeval α mp := by
            rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le mp.reverse_natDegree_le),
              Polynomial.aeval_eq_sum_range, Finset.mul_sum]
            refine Finset.sum_nbij (fun i => mp.natDegree - i) ?_ ?_ ?_ ?_
            · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
            · intro i₁ hi₁ i₂ hi₂ h
              simp only [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
              dsimp only at h; omega
            · intro j hj
              simp only [Finset.mem_coe, Finset.mem_range] at hj
              exact ⟨mp.natDegree - j, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)),
                by dsimp only; omega⟩
            · intro i hi
              simp only [Finset.mem_range] at hi
              rw [Polynomial.coeff_reverse, Polynomial.revAt_le (Nat.le_of_lt_succ hi),
                Algebra.smul_def, Algebra.smul_def]
              have hpow : α⁻¹ ^ i = α⁻¹ ^ mp.natDegree * α ^ (mp.natDegree - i) := by
                set k := mp.natDegree - i
                have hsplit : i + k = mp.natDegree := by omega
                rw [← hsplit, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ h0, one_pow, mul_one]
              rw [hpow]; ring
          rw [hrev_eval, hmp_eval, mul_zero]
    algebraMap_mem' := fun c => by
      have hc : algebraMap K₀ (LaurentSeries K₀) c ∈ laurentE0 K₀ := (laurentE0 K₀).algebraMap_mem c
      exact isIntegral_algebraMap (x := (⟨_, hc⟩ : laurentE0 K₀)) }

/-- The uniformizer `Z = HahnSeries.single 1 1` viewed as an element of `laurentRelAlg K₀`. -/
noncomputable def laurentPiF (K₀ : Type u) [Field K₀] : laurentRelAlg K₀ :=
  ⟨laurentPi K₀, isIntegral_algebraMap (x := (⟨laurentPi K₀,
    IntermediateField.subset_adjoin K₀ ({laurentPi K₀} : Set (LaurentSeries K₀)) rfl⟩ : laurentE0 K₀))⟩

/-- `s : LaurentSeries K₀` lies in `K₀[[Z]]` iff all negative-index coefficients vanish. -/
def IsPowerSeries (s : LaurentSeries K₀) : Prop :=
  ∀ m : ℤ, m < 0 → s.coeff m = 0

/-- **Section 3 Case A / Case B Dichotomy Predicate for a Monic Irreducible `g ∈ F[X]`:** -/
def CaseABDichotomyAt (vK : Valuation K₀ ΓK) (p : ℕ) (g : Polynomial (laurentRelAlg K₀)) : Prop :=
  let F := laurentRelAlg K₀
  let πL := laurentPi K₀
  (∃ (hbar : Polynomial K₀) (r : ℕ) (h C_poly Q_poly : Polynomial F),
    hbar.Monic ∧ 2 ≤ hbar.natDegree ∧
    (∀ i, vK (hbar.coeff i) ≤ 1) ∧
    (∀ x : K₀, hbar.eval x ≠ 0) ∧
    1 ≤ r ∧ h.Monic ∧ h.natDegree = (hbar ^ r).natDegree ∧
    (∀ j : ℕ, ∃ c : F, IsPowerSeries (c : LaurentSeries K₀) ∧
      (h.coeff j : LaurentSeries K₀) = HahnSeries.C ((hbar ^ r).coeff j) + πL * (c : LaurentSeries K₀)) ∧
    h.comp C_poly = Q_poly * g)
  ∨
  (∃ (k : ℕ) (u₀ : K₀) (E_poly C_poly Q_poly : Polynomial F),
    1 ≤ k ∧ p ^ k ≤ g.natDegree ∧ u₀ ≠ 0 ∧
    E_poly.Monic ∧ E_poly.natDegree = p ^ k ∧
    (∀ s : ℕ, 1 ≤ s → s < p ^ k →
      ∃ c : F, IsPowerSeries (c : LaurentSeries K₀) ∧
        (E_poly.coeff (p ^ k - s) : LaurentSeries K₀) = πL * (c : LaurentSeries K₀)) ∧
    (∃ b : F, IsPowerSeries (b : LaurentSeries K₀) ∧
      (E_poly.coeff 0 : LaurentSeries K₀) = HahnSeries.C u₀ * πL + πL ^ 2 * (b : LaurentSeries K₀)) ∧
    E_poly.comp C_poly = Q_poly * g)

/-- Universal form of the Section 3 Case A / Case B dichotomy over `(K₀, vK)`. -/
def HasCaseABDichotomy (vK : Valuation K₀ ΓK) (p : ℕ) : Prop :=
  ∀ (κ : K₀) (_ : κ ≠ 0) (n : ℕ) (_ : 0 < n) (_ : ¬ p ∣ n)
    (f : Polynomial (Polynomial K₀)) (_ : f ≠ 0)
    (_ : ∀ d : ℕ, 1 ≤ d → d ≤ f.natDegree → ¬ p ∣ d → d ∣ n)
    (g : Polynomial (laurentRelAlg K₀)),
      g.Monic → Irreducible g → 2 ≤ g.natDegree →
      g ∣ f.map (Polynomial.eval₂RingHom (algebraMap K₀ (laurentRelAlg K₀))
            (algebraMap K₀ (laurentRelAlg K₀) κ * (laurentPiF K₀) ^ n)) →
      CaseABDichotomyAt vK p g

/-- Every nonzero polynomial over a field factors as `C (leadingCoeff) * gs.prod` with each `g ∈ gs`
monic and irreducible. -/
theorem exists_monic_irreducible_factors_poly {L : Type*} [Field L]
    (P : Polynomial L) (hP : P ≠ 0) :
    ∃ gs : List (Polynomial L),
      (∀ g ∈ gs, g.Monic ∧ Irreducible g) ∧
      P = Polynomial.C P.leadingCoeff * gs.prod := by
  classical
  suffices h : ∀ d : ℕ, ∀ P : Polynomial L, P ≠ 0 → P.natDegree ≤ d →
      ∃ gs : List (Polynomial L),
        (∀ g ∈ gs, g.Monic ∧ Irreducible g) ∧
        P = Polynomial.C P.leadingCoeff * gs.prod from h P.natDegree P hP le_rfl
  intro d
  induction d with
  | zero =>
    intro P hP hdeg
    have hd0 : P.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    refine ⟨[], by simp, ?_⟩
    rw [List.prod_nil, mul_one]
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hlc : P.leadingCoeff = P.coeff 0 := by rw [Polynomial.leadingCoeff, hd0]
    rw [hlc]; exact hC
  | succ d ih =>
    intro P hP hdeg
    by_cases hle : P.natDegree ≤ d
    · exact ih P hP hle
    · have hpos : 0 < P.natDegree := by omega
      let Q : Polynomial L := Polynomial.C P.leadingCoeff⁻¹ * P
      have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
      have hQ_monic : Q.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hlc_ne]
      have hQ_deg : Q.natDegree = P.natDegree := by
        rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr (inv_ne_zero hlc_ne)) hP,
          Polynomial.natDegree_C, zero_add]
      have hPQ : P = Polynomial.C P.leadingCoeff * Q := by
        dsimp only [Q]; rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hlc_ne, map_one, one_mul]
      by_cases hQ_irred : Irreducible Q
      · exact ⟨[Q], by simpa using ⟨hQ_monic, hQ_irred⟩, by simpa using hPQ⟩
      · have hQ_not_unit : ¬ IsUnit Q := fun hu => by
          have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
        have hex : ∃ A B : Polynomial L, Q = A * B ∧ ¬ IsUnit A ∧ ¬ IsUnit B := by
          rw [irreducible_iff] at hQ_irred
          push Not at hQ_irred
          exact hQ_irred hQ_not_unit
        obtain ⟨A, B, hQAB, hAnu, hBnu⟩ := hex
        have hA_ne : A ≠ 0 := fun h0 => hQ_monic.ne_zero (by rw [hQAB, h0, zero_mul])
        have hB_ne : B ≠ 0 := fun h0 => hQ_monic.ne_zero (by rw [hQAB, h0, mul_zero])
        have hA_pos : 0 < A.natDegree := Nat.pos_of_ne_zero fun h0 => hAnu (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
          exact Polynomial.isUnit_C.mpr (Ne.isUnit fun hc0 => hA_ne (by
            rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc0, map_zero])))
        have hB_pos : 0 < B.natDegree := Nat.pos_of_ne_zero fun h0 => hBnu (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
          exact Polynomial.isUnit_C.mpr (Ne.isUnit fun hc0 => hB_ne (by
            rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc0, map_zero])))
        have hsum : A.natDegree + B.natDegree = Q.natDegree := by
          rw [hQAB, Polynomial.natDegree_mul hA_ne hB_ne]
        obtain ⟨gsA, hgsA_prop, hA_eq⟩ := ih A hA_ne (by omega)
        obtain ⟨gsB, hgsB_prop, hB_eq⟩ := ih B hB_ne (by omega)
        refine ⟨gsA ++ gsB, ?_, ?_⟩
        · intro g hg
          rcases List.mem_append.mp hg with h1 | h2
          · exact hgsA_prop g h1
          · exact hgsB_prop g h2
        · set a0 := A.leadingCoeff
          set b0 := B.leadingCoeff
          have hlc_AB : a0 * b0 = 1 := by
            dsimp only [a0, b0]; rw [← Polynomial.leadingCoeff_mul, ← hQAB]; exact hQ_monic
          calc P = Polynomial.C P.leadingCoeff * Q := hPQ
            _ = Polynomial.C P.leadingCoeff * (A * B) := by rw [hQAB]
            _ = Polynomial.C P.leadingCoeff * ((Polynomial.C a0 * gsA.prod) *
                  (Polynomial.C b0 * gsB.prod)) := by rw [hA_eq, hB_eq]
            _ = Polynomial.C P.leadingCoeff *
                  (Polynomial.C (a0 * b0) * (gsA.prod * gsB.prod)) := by
                rw [Polynomial.C_mul]; ring
            _ = Polynomial.C P.leadingCoeff * (gsA ++ gsB).prod := by
                rw [hlc_AB, map_one, one_mul, List.prod_append]

private theorem algebraMap_eq_hahnC_w11 (c : K₀) :
    algebraMap K₀ (LaurentSeries K₀) c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]; rfl

/-- Substitution `Y ↦ κ * Z^n` (`κ ≠ 0`, `n > 0`) is injective from `K₀[Y]` into `laurentRelAlg K₀`. -/
theorem eval₂_kappa_piF_pow_injective {κ : K₀} (hκ : κ ≠ 0) {n : ℕ} (hn : 0 < n) :
    Function.Injective
      (Polynomial.eval₂RingHom (algebraMap K₀ (laurentRelAlg K₀))
        (algebraMap K₀ (laurentRelAlg K₀) κ * (laurentPiF K₀) ^ n)) := by
  have hsingle_pow : ∀ m : ℕ,
      (HahnSeries.single (1 : ℤ) (1 : K₀)) ^ m = HahnSeries.single (m : ℤ) (1 : K₀) := by
    intro m
    induction m with
    | zero => simp [HahnSeries.single_zero_one]
    | succ k ih =>
      rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul]
      congr 1
  let φ := Polynomial.eval₂RingHom (algebraMap K₀ (laurentRelAlg K₀))
    (algebraMap K₀ (laurentRelAlg K₀) κ * (laurentPiF K₀) ^ n)
  rw [injective_iff_map_eq_zero]
  intro q hq
  by_contra hq_ne
  have hval : ((φ q : laurentRelAlg K₀) : LaurentSeries K₀) = 0 := by rw [hq]; rfl
  have hpow_single : ∀ i : ℕ,
      (((algebraMap K₀ (laurentRelAlg K₀) κ * (laurentPiF K₀) ^ n : laurentRelAlg K₀) :
        LaurentSeries K₀) ^ i) =
        HahnSeries.single ((i * n : ℕ) : ℤ) (κ ^ i) := by
    have h1 : (((algebraMap K₀ (laurentRelAlg K₀) κ * (laurentPiF K₀) ^ n : laurentRelAlg K₀) :
        LaurentSeries K₀)) = HahnSeries.single (n : ℤ) κ := by
      rw [IntermediateField.coe_mul, IntermediateField.coe_pow]
      change algebraMap K₀ (LaurentSeries K₀) κ * (HahnSeries.single (1 : ℤ) (1 : K₀)) ^ n = _
      rw [hsingle_pow n, algebraMap_eq_hahnC_w11, HahnSeries.C_apply, HahnSeries.single_mul_single,
        zero_add, mul_one]
    intro i
    rw [h1]
    induction i with
    | zero => simp [HahnSeries.single_zero_one]
    | succ k ih =>
      rw [pow_succ, ih, HahnSeries.single_mul_single, pow_succ]
      congr 1
      rw [← Nat.cast_add, ← Nat.succ_mul]
  have hsum_val : ((φ q : laurentRelAlg K₀) : LaurentSeries K₀) =
      ∑ i ∈ Finset.range (q.natDegree + 1),
        HahnSeries.single ((i * n : ℕ) : ℤ) (q.coeff i * κ ^ i) := by
    have hφq : φ q = ∑ i ∈ Finset.range (q.natDegree + 1),
        algebraMap K₀ (laurentRelAlg K₀) (q.coeff i) *
          (algebraMap K₀ (laurentRelAlg K₀) κ * (laurentPiF K₀) ^ n) ^ i := by
      dsimp only [φ]; rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    rw [hφq]
    change (laurentRelAlg K₀).val _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow]
    have hci : (laurentRelAlg K₀).val (algebraMap K₀ (laurentRelAlg K₀) (q.coeff i)) =
        HahnSeries.C (q.coeff i) := by
      change algebraMap K₀ (LaurentSeries K₀) (q.coeff i) = HahnSeries.C (q.coeff i)
      exact algebraMap_eq_hahnC_w11 (q.coeff i)
    rw [hci]
    change HahnSeries.C (q.coeff i) *
      (((algebraMap K₀ (laurentRelAlg K₀) κ * (laurentPiF K₀) ^ n : laurentRelAlg K₀) :
        LaurentSeries K₀) ^ i) = _
    rw [hpow_single i, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add]
  have hcoeff := congrArg (fun s : LaurentSeries K₀ => s.coeff ((q.natDegree * n : ℕ) : ℤ)) hval
  rw [hsum_val, HahnSeries.coeff_zero] at hcoeff
  have hsum_c : (∑ i ∈ Finset.range (q.natDegree + 1),
      HahnSeries.single ((i * n : ℕ) : ℤ) (q.coeff i * κ ^ i)).coeff ((q.natDegree * n : ℕ) : ℤ) =
      q.leadingCoeff * κ ^ q.natDegree := by
    rw [HahnSeries.coeff_sum]
    rw [Finset.sum_eq_single q.natDegree]
    · rw [HahnSeries.coeff_single_same, Polynomial.leadingCoeff]
    · intro i _ hne
      rw [HahnSeries.coeff_single_of_ne]
      intro heq
      have hnat : i * n = q.natDegree * n := Int.ofNat.inj heq.symm
      exact hne (Nat.eq_of_mul_eq_mul_right hn hnat)
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hmem
  rw [hsum_c] at hcoeff
  exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq_ne) (pow_ne_zero _ hκ) hcoeff

/-- Lift a polynomial `P : Polynomial (laurentRelAlg K₀)` whose coefficients lie in a subalgebra
`A : Subalgebra K₀ (LaurentSeries K₀)` to `Polynomial A`. -/
noncomputable def liftPolyToSubalg (A : Subalgebra K₀ (LaurentSeries K₀))
    (P : Polynomial (laurentRelAlg K₀))
    (hP : ∀ j, (P.coeff j : LaurentSeries K₀) ∈ A) : Polynomial A :=
  ∑ j ∈ Finset.range (P.natDegree + 1), Polynomial.monomial j ⟨(P.coeff j : LaurentSeries K₀), hP j⟩

theorem liftPolyToSubalg_coeff (A : Subalgebra K₀ (LaurentSeries K₀))
    (P : Polynomial (laurentRelAlg K₀))
    (hP : ∀ j, (P.coeff j : LaurentSeries K₀) ∈ A) (j : ℕ) :
    ((liftPolyToSubalg A P hP).coeff j : LaurentSeries K₀) = (P.coeff j : LaurentSeries K₀) := by
  dsimp only [liftPolyToSubalg]
  have hsum_c : (∑ k ∈ Finset.range (P.natDegree + 1),
      Polynomial.monomial k (⟨(P.coeff k : LaurentSeries K₀), hP k⟩ : A)).coeff j =
      ∑ k ∈ Finset.range (P.natDegree + 1),
        (Polynomial.monomial k (⟨(P.coeff k : LaurentSeries K₀), hP k⟩ : A)).coeff j :=
    map_sum (Polynomial.lcoeff A j) _ _
  rw [hsum_c]
  by_cases hj : j < P.natDegree + 1
  · rw [Finset.sum_eq_single j]
    · rw [Polynomial.coeff_monomial_same]
    · intro k _ hkj; simp [Polynomial.coeff_monomial, hkj]
    · intro hm; exact absurd (Finset.mem_range.mpr hj) hm
  · rw [Finset.sum_eq_zero]
    · have hgt : P.natDegree < j := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]; rfl
    · intro k hk
      rw [Finset.mem_range] at hk
      simp [Polynomial.coeff_monomial, show k ≠ j by omega]

private theorem poly_ext_w11 {R : Type*} [Semiring R] {p q : Polynomial R}
    (h : ∀ j, p.coeff j = q.coeff j) : p = q :=
  AddMonoidAlgebra.ext (Finsupp.ext h)

theorem liftPolyToSubalg_map_val (A : Subalgebra K₀ (LaurentSeries K₀))
    (P : Polynomial (laurentRelAlg K₀))
    (hP : ∀ j, (P.coeff j : LaurentSeries K₀) ∈ A) :
    (liftPolyToSubalg A P hP).map A.val.toRingHom = P.map (laurentRelAlg K₀).val.toRingHom :=
  poly_ext_w11 fun j => by
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    exact liftPolyToSubalg_coeff A P hP j

theorem liftPolyToSubalg_natDegree (A : Subalgebra K₀ (LaurentSeries K₀))
    (P : Polynomial (laurentRelAlg K₀))
    (hP : ∀ j, (P.coeff j : LaurentSeries K₀) ∈ A) :
    (liftPolyToSubalg A P hP).natDegree = P.natDegree := by
  have h1 := congrArg Polynomial.natDegree (liftPolyToSubalg_map_val A P hP)
  rw [Polynomial.natDegree_map_eq_of_injective Subtype.val_injective,
      Polynomial.natDegree_map_eq_of_injective Subtype.val_injective] at h1
  exact h1

theorem liftPolyToSubalg_monic (A : Subalgebra K₀ (LaurentSeries K₀))
    (P : Polynomial (laurentRelAlg K₀))
    (hP : ∀ j, (P.coeff j : LaurentSeries K₀) ∈ A) (hmon : P.Monic) :
    (liftPolyToSubalg A P hP).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, liftPolyToSubalg_natDegree]
  apply Subtype.ext
  rw [liftPolyToSubalg_coeff]
  change (P.leadingCoeff : LaurentSeries K₀) = 1
  rw [hmon]; rfl

/-- Collect the coefficients `0 .. P.natDegree` of a polynomial `P : Polynomial L` into a `List L`. -/
noncomputable def polyCoeffList {L : Type*} [Semiring L] (P : Polynomial L) : List L :=
  (List.range (P.natDegree + 1)).map P.coeff

theorem mem_polyCoeffList_of_le {L : Type*} [Semiring L] (P : Polynomial L) {j : ℕ}
    (hj : j ≤ P.natDegree) : P.coeff j ∈ polyCoeffList P :=
  List.mem_map.mpr ⟨j, List.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩

/-- Structured Case A witness data for a single irreducible factor `g ∈ F[X]`. -/
private structure CaseAWitness (vK : Valuation K₀ ΓK) (tK : K₀) (g : Polynomial (laurentRelAlg K₀)) where
  hbar : Polynomial K₀
  r : ℕ
  M : ℕ
  h : Polynomial (laurentRelAlg K₀)
  C_poly : Polynomial (laurentRelAlg K₀)
  Q_poly : Polynomial (laurentRelAlg K₀)
  cs : ℕ → laurentRelAlg K₀
  hbar_monic : hbar.Monic
  hbar_deg2 : 2 ≤ hbar.natDegree
  hbar_int : ∀ i, vK (hbar.coeff i) ≤ 1
  M_bound : ∀ x : K₀, vK x ≤ 1 → vK tK ^ M ≤ vK (hbar.eval x)
  r_pos : 1 ≤ r
  h_monic : h.Monic
  h_deg : h.natDegree = (hbar ^ r).natDegree
  cs_ps : ∀ j : ℕ, IsPowerSeries (cs j : LaurentSeries K₀)
  h_coeff : ∀ j : ℕ, (h.coeff j : LaurentSeries K₀) =
    HahnSeries.C ((hbar ^ r).coeff j) + laurentPi K₀ * (cs j : LaurentSeries K₀)
  comp_eq : h.comp C_poly = Q_poly * g

/-- Structured Case B witness data for a single irreducible factor `g ∈ F[X]`. -/
private structure CaseBWitness (vK : Valuation K₀ ΓK) (p : ℕ) {tK : K₀} (htK0 : vK tK ≠ 0)
    (g : Polynomial (laurentRelAlg K₀)) where
  k : ℕ
  u₀ : K₀
  m₀ : ℤ
  E_poly : Polynomial (laurentRelAlg K₀)
  C_poly : Polynomial (laurentRelAlg K₀)
  Q_poly : Polynomial (laurentRelAlg K₀)
  cs : ℕ → laurentRelAlg K₀
  b : laurentRelAlg K₀
  k_pos : 1 ≤ k
  pk_le : p ^ k ≤ g.natDegree
  u0_ne : u₀ ≠ 0
  val_u0 : vK u₀ = ((Units.mk0 (vK tK) htK0) ^ m₀ : ValGroup ΓK)
  E_monic : E_poly.Monic
  E_deg : E_poly.natDegree = p ^ k
  cs_ps : ∀ s : ℕ, 1 ≤ s → s < p ^ k → IsPowerSeries (cs s : LaurentSeries K₀)
  E_mid : ∀ s : ℕ, 1 ≤ s → s < p ^ k →
    (E_poly.coeff (p ^ k - s) : LaurentSeries K₀) = laurentPi K₀ * (cs s : LaurentSeries K₀)
  b_ps : IsPowerSeries (b : LaurentSeries K₀)
  E_const : (E_poly.coeff 0 : LaurentSeries K₀) =
    HahnSeries.C u₀ * laurentPi K₀ + laurentPi K₀ ^ 2 * (b : LaurentSeries K₀)
  comp_eq : E_poly.comp C_poly = Q_poly * g

/-- Sum type of Case A / Case B killing witnesses for an irreducible factor `g ∈ F[X]`. -/
private inductive FactorWitness (vK : Valuation K₀ ΓK) (p : ℕ) {tK : K₀} (htK0 : vK tK ≠ 0)
    (g : Polynomial (laurentRelAlg K₀))
  | caseA : CaseAWitness vK tK g → FactorWitness vK p htK0 g
  | caseB : CaseBWitness vK p htK0 g → FactorWitness vK p htK0 g

/-- **Core 5-Step Engine — Local Curve Disjunction Section Rigidity on Every Tame Coset:**
Let `(K₀, vK)` be a complete Henselian DVR of characteristic `p` with residue field `𝔽_p` and
uniformizer `tK` (`vK(K₀ˣ) = ⟨vK tK⟩`). Let `fs` be ANY finite list of nonzero bivariate curves
over `K₀`, `κ ∈ K₀ˣ`, and `n > 0` prime to `p` divisible by all prime-to-`p` `d ≤ f.natDegree`
(`f ∈ fs`). Assume `HasCaseABDichotomy vK p`.

If for EVERY sufficiently small `z₁ ∈ K₀ˣ` (`vK z₁ < vK δ₀`), SOME `f ∈ fs` has a `K₀`-root at
`y = κ * z₁^n`, then **SOME `f ∈ fs` has a formal algebraic Laurent-series section `α ∈ F`
solving `f(κ * Z^n, α) = 0`**! -/
theorem local_curve_disj_section_rigidity_tame_coset
    (vK : Valuation K₀ ΓK) [HenselianLocalRing (ValRing vK)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ m : ValGroup ΓK))
    (hres : ∀ x : K₀, vK x ≤ 1 → ∃ c : ZMod p, vK (x - liftZMod K₀ p c) < 1)
    (hcomp : IsTComplete vK tK)
    (hCaseAB : HasCaseABDichotomy vK p)
    (fs : List (Polynomial (Polynomial K₀))) (hfs_ne : ∀ f ∈ fs, f ≠ 0)
    (κ : K₀) (hκ : κ ≠ 0)
    (n : ℕ) (hn_pos : 0 < n) (hn_ndvd : ¬ p ∣ n)
    (hn_div : ∀ f ∈ fs, ∀ d : ℕ, 1 ≤ d → d ≤ f.natDegree → ¬ p ∣ d → d ∣ n)
    (hLocal : ∃ δ₀ : K₀, δ₀ ≠ 0 ∧ ∀ z₁ : K₀, z₁ ≠ 0 → vK z₁ < vK δ₀ →
      ∃ f ∈ fs, ∃ x₁ : K₀, bivarAlgEvalHom (RingHom.id K₀) (κ * z₁ ^ n) x₁ f = 0) :
    ∃ f ∈ fs, ∃ α : laurentRelAlg K₀,
      (f.map (Polynomial.eval₂RingHom (algebraMap K₀ (laurentRelAlg K₀))
        (algebraMap K₀ (laurentRelAlg K₀) κ * (laurentPiF K₀) ^ n))).eval α = 0 := by
  classical
  by_contra hno_root
  push Not at hno_root
  let F := laurentRelAlg K₀
  let πL := laurentPi K₀
  let πF := laurentPiF K₀
  let subF : Polynomial K₀ →+* F :=
    Polynomial.eval₂RingHom (algebraMap K₀ F) (algebraMap K₀ F κ * πF ^ n)
  have hsubF_inj : Function.Injective subF := eval₂_kappa_piF_pow_injective hκ hn_pos
  have hfac_exists : ∀ f ∈ fs,
      ∃ gs_f : List (Polynomial F),
        (∀ g ∈ gs_f, g.Monic ∧ Irreducible g ∧ 2 ≤ g.natDegree ∧ g ∣ f.map subF) ∧
        f.map subF = Polynomial.C (f.map subF).leadingCoeff * gs_f.prod := by
    intro f hf
    have hf_sub_ne : f.map subF ≠ 0 := by
      intro h0
      exact hfs_ne f hf (Polynomial.map_injective subF hsubF_inj (h0.trans (Polynomial.map_zero subF).symm))
    obtain ⟨gs_f, hgs_prop, hprod⟩ := exists_monic_irreducible_factors_poly (f.map subF) hf_sub_ne
    refine ⟨gs_f, fun g hg => ?_, hprod⟩
    obtain ⟨hg_mon, hg_irr⟩ := hgs_prop g hg
    have hg_dvd : g ∣ f.map subF := by
      rw [hprod]; exact dvd_mul_of_dvd_right (List.dvd_prod hg) _
    have hg_pos : 0 < g.natDegree := by
      by_contra h0
      have h1 : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hg_mon (by omega)
      exact hg_irr.not_isUnit (h1 ▸ isUnit_one)
    have hg_ge2 : 2 ≤ g.natDegree := by
      by_contra hlt
      have hd1 : g.natDegree = 1 := by omega
      let root0 : F := -(g.coeff 0)
      have hlin : g = Polynomial.X - Polynomial.C root0 := by
        ext j
        rcases j with _ | j
        · simp [root0]
        · rcases j with _ | j
          · have hlc : g.coeff 1 = 1 := by rw [← hd1]; exact hg_mon
            simp [hlc]
          · rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C,
              ite_eq_right_iff.mpr (fun h => absurd h (by omega)),
              ite_eq_right_iff.mpr (fun h => absurd h (by omega)), sub_zero,
              Polynomial.coeff_eq_zero_of_natDegree_lt (show g.natDegree < j + 2 by omega)]
      obtain ⟨w, hw⟩ := hg_dvd
      have hroot : (f.map subF).eval root0 = 0 := by
        rw [hw, Polynomial.eval_mul, hlin, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          sub_self, zero_mul]
      exact hno_root f hf root0 hroot
    exact ⟨hg_mon, hg_irr, hg_ge2, hg_dvd⟩
  choose gsOf hgsOf_prop hgsOf_eq using hfac_exists
  let allFactors : List (Polynomial F) :=
    (List.finRange fs.length).flatMap (fun i => gsOf (fs.get i) (List.get_mem fs i))
  have hWitness : ∀ idx : Fin allFactors.length,
      Nonempty (FactorWitness vK p htK0 (allFactors.get idx)) := by
    intro idx
    have hmem : allFactors.get idx ∈ allFactors := List.get_mem allFactors idx
    obtain ⟨fi, _, hg_fi⟩ := List.mem_flatMap.mp hmem
    obtain ⟨hg_mon, hg_irr, hg_ge2, hg_dvd⟩ := hgsOf_prop (fs.get fi) (List.get_mem fs fi) _ hg_fi
    rcases hCaseAB κ hκ n hn_pos hn_ndvd (fs.get fi) (hfs_ne _ (List.get_mem fs fi))
        (hn_div _ (List.get_mem fs fi)) _ hg_mon hg_irr hg_ge2 hg_dvd with hA | hB
    · obtain ⟨hbar, r, h, C_poly, Q_poly, hmon, hdeg2, hint, hnoroot, hr1, hhmon, hhdeg, hcoeff, hcomp_eq⟩ := hA
      obtain ⟨M, hM⟩ := caseA_rootFree_uniform_val_bound vK p htK0 htK1 hgen hres hcomp hbar hint
        (fun x _ => hnoroot x)
      choose cs hcs_ps hcs_eq using hcoeff
      exact ⟨FactorWitness.caseA ⟨hbar, r, M, h, C_poly, Q_poly, cs, hmon, hdeg2, hint, hM,
        hr1, hhmon, hhdeg, hcs_ps, hcs_eq, hcomp_eq⟩⟩
    · obtain ⟨k, u₀, E_poly, C_poly, Q_poly, hk1, hpk_le, hu0_ne, hEmon, hEdeg, hmid, hb, hcomp_eq⟩ := hB
      obtain ⟨m₀, hm₀⟩ := hgen u₀ hu0_ne
      obtain ⟨b, hb_ps, hb_eq⟩ := hb
      let cs : ℕ → F := fun s =>
        if hs : 1 ≤ s ∧ s < p ^ k then Classical.choose (hmid s hs.1 hs.2) else 0
      refine ⟨FactorWitness.caseB ⟨k, u₀, m₀, E_poly, C_poly, Q_poly, cs, b, hk1, hpk_le, hu0_ne,
        hm₀, hEmon, hEdeg, fun s hs1 hsp => ?_, fun s hs1 hsp => ?_, hb_ps, hb_eq, hcomp_eq⟩⟩
      · simp only [cs, hs1, hsp, and_self, ↓reduceDIte]; exact (Classical.choose_spec (hmid s hs1 hsp)).1
      · simp only [cs, hs1, hsp, and_self, ↓reduceDIte]; exact (Classical.choose_spec (hmid s hs1 hsp)).2
  let W (idx : Fin allFactors.length) : FactorWitness vK p htK0 (allFactors.get idx) :=
    Classical.choice (hWitness idx)
  let leadList : List F := (List.finRange fs.length).map (fun i => ((fs.get i).map subF).leadingCoeff)
  let factorElts (idx : Fin allFactors.length) : List F :=
    match W idx with
    | .caseA d =>
      polyCoeffList (allFactors.get idx) ++ polyCoeffList d.h ++ polyCoeffList d.C_poly ++
        polyCoeffList d.Q_poly ++ (List.range (d.h.natDegree + 1)).map d.cs
    | .caseB d =>
      polyCoeffList (allFactors.get idx) ++ polyCoeffList d.E_poly ++ polyCoeffList d.C_poly ++
        polyCoeffList d.Q_poly ++ (d.b :: (List.range (p ^ d.k)).map d.cs)
  let psRemList (idx : Fin allFactors.length) : List F :=
    match W idx with
    | .caseA d => (List.range (d.h.natDegree + 1)).map d.cs
    | .caseB d => d.b :: ((List.range (p ^ d.k)).filter (fun s => decide (1 ≤ s))).map d.cs
  let L_all : List F := leadList ++ (List.finRange allFactors.length).flatMap factorElts
  let L_ps : List F := (List.finRange allFactors.length).flatMap psRemList
  have hL_ps_sub : ∀ c ∈ L_ps, c ∈ L_all := by
    intro c hc
    rw [List.mem_append]; right
    obtain ⟨idx, hidx, hc_idx⟩ := List.mem_flatMap.mp hc
    refine List.mem_flatMap.mpr ⟨idx, hidx, ?_⟩
    cases hW : W idx with
    | caseA d =>
      simp only [psRemList, factorElts, hW] at hc_idx ⊢
      exact List.mem_append_right _ hc_idx
    | caseB d =>
      simp only [psRemList, factorElts, hW] at hc_idx ⊢
      refine List.mem_append_right _ ?_
      rcases List.mem_cons.mp hc_idx with rfl | hmap
      · exact List.mem_cons_self
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hmap
        exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_of_mem_filter hs))
  have hL_ps_isPS : ∀ c ∈ L_ps, IsPowerSeries (c : LaurentSeries K₀) := by
    intro c hc
    obtain ⟨idx, _, hc_idx⟩ := List.mem_flatMap.mp hc
    cases hW : W idx with
    | caseA d =>
      simp only [psRemList, hW] at hc_idx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc_idx
      exact d.cs_ps j
    | caseB d =>
      simp only [psRemList, hW] at hc_idx
      rcases List.mem_cons.mp hc_idx with rfl | hmap
      · exact d.b_ps
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hmap
        have hs' := List.mem_filter.mp hs
        exact d.cs_ps s (of_decide_eq_true hs'.2) (List.mem_range.mp hs'.1)
  let xVec : Fin L_all.length → LaurentSeries K₀ := fun i => (L_all.get i : LaurentSeries K₀)
  have hxVec_int : ∀ i : Fin L_all.length, IsIntegral (laurentE0 K₀) (xVec i) :=
    fun i => (L_all.get i).2
  let vAll : Fin (L_all.length + 1) → LaurentSeries K₀ := Fin.cons πL xVec
  let A : Subalgebra K₀ (LaurentSeries K₀) := Algebra.adjoin K₀ (Set.range vAll)
  have hmemA_of_Lall : ∀ a ∈ L_all, (a : LaurentSeries K₀) ∈ A := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
    exact Algebra.subset_adjoin ⟨i.succ, rfl⟩
  have hmemA_poly : ∀ (P : Polynomial F), (∀ c ∈ polyCoeffList P, c ∈ L_all) →
      ∀ j, (P.coeff j : LaurentSeries K₀) ∈ A := by
    intro P hP j
    by_cases hj : j ≤ P.natDegree
    · exact hmemA_of_Lall (P.coeff j) (hP (P.coeff j) (mem_polyCoeffList_of_le P hj))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; exact A.zero_mem
  let πA : A := ⟨πL, Algebra.subset_adjoin ⟨0, rfl⟩⟩
  let L_obs_F : List F := (leadList ++ L_ps).filter (fun c => decide (c ≠ 0))
  have hL_obs_mem : ∀ c ∈ L_obs_F, c ∈ L_all ∧ (c : LaurentSeries K₀) ≠ 0 := by
    intro c hc
    have hc' := List.mem_filter.mp hc
    have hc_ne : c ≠ 0 := of_decide_eq_true hc'.2
    refine ⟨?_, fun h0 => hc_ne (Subtype.ext h0)⟩
    rcases List.mem_append.mp hc'.1 with h1 | h2
    · exact List.mem_append_left _ h1
    · exact hL_ps_sub c h2
  let obsA : List A :=
    (List.finRange L_obs_F.length).map (fun i =>
      ⟨(L_obs_F.get i : LaurentSeries K₀), hmemA_of_Lall _ (hL_obs_mem _ (List.get_mem L_obs_F i)).1⟩)
  have hobsA_ne : ∀ a ∈ obsA, (a : LaurentSeries K₀) ≠ 0 := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact (hL_obs_mem _ (List.get_mem L_obs_F i)).2
  obtain ⟨δ_spec, hδ_spec_ne, _, hSpecHom⟩ :=
    simultaneous_subalgebra_specialize_hom vK p xVec hxVec_int obsA hobsA_ne
  obtain ⟨δ₀, hδ₀_ne, hLocal_δ₀⟩ := hLocal
  let caseBUnit (idx : Fin allFactors.length) : List K₀ :=
    match W idx with
    | .caseA _ => []
    | .caseB d => [-(d.u₀ * tK ^ (-d.m₀))]
  let vsB : List K₀ := (List.finRange allFactors.length).flatMap caseBUnit
  have hvsB_unit : ∀ u ∈ vsB, vK u = 1 := by
    intro u hu
    obtain ⟨idx, _, hu_idx⟩ := List.mem_flatMap.mp hu
    cases hW : W idx with
    | caseA d => simp only [caseBUnit, hW] at hu_idx; simp at hu_idx
    | caseB d =>
      simp only [caseBUnit, hW] at hu_idx
      simp only [List.mem_singleton] at hu_idx
      subst hu_idx
      rw [Valuation.map_neg, Valuation.map_mul, d.val_u0, map_zpow₀ vK]
      have hz : vK tK ^ (-d.m₀) = (((Units.mk0 (vK tK) htK0) ^ (-d.m₀) : ValGroup ΓK) : ΓK) :=
        (Units.val_zpow_eq_zpow_val (Units.mk0 (vK tK) htK0) (-d.m₀)).symm
      rw [hz, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
  obtain ⟨R, η, hR1, hη1, hη_avoid⟩ :=
    exists_unit_avoiding_pth_powers_mod_tpow vK p htK0 htK1 hgen hres vsB hvsB_unit
  have hC_ps_exists : ∃ C_ps : ℕ, ∀ c ∈ L_ps, c ≠ 0 →
      vK (c : LaurentSeries K₀).leadingCoeff ≤
        (((Units.mk0 (vK tK) htK0) ^ (-(C_ps : ℤ)) : ValGroup ΓK) : ΓK) := by
    have hfin : ∀ l : List F, ∃ C : ℕ, ∀ c ∈ l, c ≠ 0 →
        vK (c : LaurentSeries K₀).leadingCoeff ≤
          (((Units.mk0 (vK tK) htK0) ^ (-(C : ℤ)) : ValGroup ΓK) : ΓK) := by
      intro l
      induction l with
      | nil => exact ⟨0, by simp⟩
      | cons a tail ih =>
        obtain ⟨Ct, hCt⟩ := ih
        by_cases ha0 : a = 0
        · refine ⟨Ct, fun c hc hc0 => ?_⟩
          rcases List.mem_cons.mp hc with rfl | hct
          · exact absurd ha0 hc0
          · exact hCt c hct hc0
        · have haL : (a : LaurentSeries K₀) ≠ 0 := fun h0 => ha0 (Subtype.ext h0)
          obtain ⟨ma, hma⟩ := hgen _ (HahnSeries.leadingCoeff_ne_zero.mpr haL)
          have hltU : Units.mk0 (vK tK) htK0 < 1 := Units.val_lt_val.mp htK1
          have hinv : (1 : ValGroup ΓK) < (Units.mk0 (vK tK) htK0)⁻¹ := by
            have hpos : (0 : ΓK) < (((Units.mk0 (vK tK) htK0)⁻¹ : ValGroup ΓK) : ΓK) :=
              zero_lt_iff.mpr (Units.ne_zero _)
            have hmul := mul_lt_mul_of_pos_left htK1 hpos
            have h1 : (((Units.mk0 (vK tK) htK0)⁻¹ : ValGroup ΓK) : ΓK) * vK tK = 1 := by
              change (((Units.mk0 (vK tK) htK0)⁻¹ : ValGroup ΓK) : ΓK) *
                ((Units.mk0 (vK tK) htK0 : ValGroup ΓK) : ΓK) = 1
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
            rw [h1, mul_one] at hmul
            exact Units.val_lt_val.mp hmul
          refine ⟨max Ct ma.natAbs, fun c hc hc0 => ?_⟩
          rcases List.mem_cons.mp hc with rfl | hct
          · rw [hma]
            have hle_int : -ma ≤ (max Ct ma.natAbs : ℤ) := by omega
            have h3 : (Units.mk0 (vK tK) htK0)⁻¹ ^ (-ma) ≤
                (Units.mk0 (vK tK) htK0)⁻¹ ^ (max Ct ma.natAbs : ℤ) :=
              zpow_le_zpow_right hinv.le hle_int
            exact Units.val_le_val.mpr (by simpa [inv_zpow] using h3)
          · refine (hCt c hct hc0).trans (Units.val_le_val.mpr ?_)
            have hle_int : (Ct : ℤ) ≤ ((max Ct ma.natAbs : ℕ) : ℤ) := by omega
            have h3 : (Units.mk0 (vK tK) htK0)⁻¹ ^ (Ct : ℤ) ≤
                (Units.mk0 (vK tK) htK0)⁻¹ ^ ((max Ct ma.natAbs : ℕ) : ℤ) :=
              zpow_le_zpow_right hinv.le hle_int
            simpa [inv_zpow] using h3
    exact hfin L_ps
  obtain ⟨C_ps, hC_ps⟩ := hC_ps_exists
  let factorRM (idx : Fin allFactors.length) : ℕ :=
    match W idx with | .caseA d => d.r * d.M | .caseB _ => 0
  let factorK (idx : Fin allFactors.length) : ℕ :=
    match W idx with | .caseA _ => 0 | .caseB d => d.k
  let factorAbsM0 (idx : Fin allFactors.length) : ℕ :=
    match W idx with | .caseA _ => 0 | .caseB d => d.m₀.natAbs
  let maxRM : ℕ := (Finset.univ : Finset (Fin allFactors.length)).sup factorRM
  let K_max : ℕ := (Finset.univ : Finset (Fin allFactors.length)).sup factorK
  let maxAbsM0 : ℕ := (Finset.univ : Finset (Fin allFactors.length)).sup factorAbsM0
  obtain ⟨m_spec, hm_spec⟩ := hgen δ_spec hδ_spec_ne
  obtain ⟨m_loc, hm_loc⟩ := hgen δ₀ hδ₀_ne
  let N : ℕ := C_ps + R + maxAbsM0 + maxRM + m_spec.natAbs + m_loc.natAbs + 5
  let z₁ : K₀ := tK ^ (p ^ K_max * N) * η
  have htK_ne : tK ≠ 0 := (Valuation.ne_zero_iff vK).mp htK0
  have hη_ne : η ≠ 0 := (Valuation.ne_zero_iff vK).mp (by rw [hη1]; exact one_ne_zero)
  have hz₁_ne : z₁ ≠ 0 := mul_ne_zero (pow_ne_zero _ htK_ne) hη_ne
  have hvz₁ : vK z₁ = vK tK ^ (p ^ K_max * N) := by
    dsimp only [z₁]; rw [Valuation.map_mul, hη1, mul_one, Valuation.map_pow]
  have hN_le_Mz : N ≤ p ^ K_max * N := Nat.le_mul_of_pos_left N (Nat.one_le_pow K_max p hp.out.pos)
  have hzpow_lt : ∀ {a b : ℤ}, a < b →
      (((Units.mk0 (vK tK) htK0) ^ b : ValGroup ΓK) : ΓK) <
      (((Units.mk0 (vK tK) htK0) ^ a : ValGroup ΓK) : ΓK) := by
    intro a b hab
    have hltU : Units.mk0 (vK tK) htK0 < 1 := Units.val_lt_val.mp htK1
    have hinv : (1 : ValGroup ΓK) < (Units.mk0 (vK tK) htK0)⁻¹ := by
      have hpos : (0 : ΓK) < (((Units.mk0 (vK tK) htK0)⁻¹ : ValGroup ΓK) : ΓK) :=
        zero_lt_iff.mpr (Units.ne_zero _)
      have hmul := mul_lt_mul_of_pos_left htK1 hpos
      have h1 : (((Units.mk0 (vK tK) htK0)⁻¹ : ValGroup ΓK) : ΓK) * vK tK = 1 := by
        change (((Units.mk0 (vK tK) htK0)⁻¹ : ValGroup ΓK) : ΓK) *
          ((Units.mk0 (vK tK) htK0 : ValGroup ΓK) : ΓK) = 1
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [h1, mul_one] at hmul
      exact Units.val_lt_val.mp hmul
    have h1 : (Units.mk0 (vK tK) htK0)⁻¹ ^ (-b) < (Units.mk0 (vK tK) htK0)⁻¹ ^ (-a) :=
      zpow_lt_zpow_right hinv (by omega)
    simpa [inv_zpow] using Units.val_lt_val.mpr h1
  have hvz₁_zpow : vK z₁ = (((Units.mk0 (vK tK) htK0) ^ ((p ^ K_max * N : ℕ) : ℤ) : ValGroup ΓK) : ΓK) := by
    rw [hvz₁, val_pow_tK_eq_zpow vK htK0]
  have hvz₁_lt_spec : vK z₁ < vK δ_spec := by rw [hvz₁_zpow, hm_spec]; exact hzpow_lt (by omega)
  have hvz₁_lt_loc : vK z₁ < vK δ₀ := by rw [hvz₁_zpow, hm_loc]; exact hzpow_lt (by omega)
  have hvz₁_le1 : vK z₁ ≤ 1 := by rw [hvz₁]; exact pow_le_one' htK1.le _
  obtain ⟨φ_raw, hφ_pi_raw, hφ_obs_raw⟩ := hSpecHom z₁ hz₁_ne hvz₁_lt_spec
  let φ : A →ₐ[K₀] K₀ := φ_raw
  have hφ_pi : φ πA = z₁ := hφ_pi_raw
  have hφ_obs : ∀ a ∈ obsA, vK (φ a) = vK (a : LaurentSeries K₀).leadingCoeff * vK z₁ ^ (a : LaurentSeries K₀).order :=
    hφ_obs_raw
  have hφ_ps_bound : ∀ c (hc : c ∈ L_ps),
      vK (φ ⟨(c : LaurentSeries K₀), hmemA_of_Lall c (hL_ps_sub c hc)⟩) ≤
        (((Units.mk0 (vK tK) htK0) ^ (-(C_ps : ℤ)) : ValGroup ΓK) : ΓK) := by
    intro c hc
    by_cases hc0 : c = 0
    · have h0 : (⟨(c : LaurentSeries K₀), hmemA_of_Lall c (hL_ps_sub c hc)⟩ : A) = 0 :=
        Subtype.ext (by simp [hc0])
      rw [h0, map_zero, Valuation.map_zero]; exact zero_le
    · have hmem_obsF : c ∈ L_obs_F := List.mem_filter.mpr ⟨List.mem_append_right _ hc, decide_eq_true hc0⟩
      obtain ⟨i, hi_eq⟩ := List.mem_iff_get.mp hmem_obsF
      have hmem_obsA : (⟨(c : LaurentSeries K₀), hmemA_of_Lall c (hL_ps_sub c hc)⟩ : A) ∈ obsA := by
        refine List.mem_map.mpr ⟨i, List.mem_finRange i, ?_⟩
        apply Subtype.ext; dsimp only; rw [hi_eq]
      have hval := hφ_obs _ hmem_obsA
      dsimp only at hval
      rw [hval]
      have hord_nonneg : 0 ≤ (c : LaurentSeries K₀).order := by
        have hcL_ne : (c : LaurentSeries K₀) ≠ 0 := fun h0 => hc0 (Subtype.ext h0)
        by_contra hneg
        push Not at hneg
        exact hcL_ne (HahnSeries.coeff_order_eq_zero.mp (hL_ps_isPS c hc _ hneg))
      have hz_pow_le1 : vK z₁ ^ (c : LaurentSeries K₀).order ≤ 1 := by
        lift (c : LaurentSeries K₀).order to ℕ using hord_nonneg with k hk
        rw [zpow_natCast]; exact pow_le_one' hvz₁_le1 k
      calc vK (c : LaurentSeries K₀).leadingCoeff * vK z₁ ^ (c : LaurentSeries K₀).order
          ≤ vK (c : LaurentSeries K₀).leadingCoeff * 1 :=
            mul_le_mul_of_nonneg_left hz_pow_le1 zero_le
        _ = vK (c : LaurentSeries K₀).leadingCoeff := mul_one _
        _ ≤ (((Units.mk0 (vK tK) htK0) ^ (-(C_ps : ℤ)) : ValGroup ΓK) : ΓK) := hC_ps c hc hc0
  obtain ⟨f, hf_mem, x₁, hf_root⟩ := hLocal_δ₀ z₁ hz₁_ne hvz₁_lt_loc
  obtain ⟨fi, hfi_eq⟩ := List.mem_iff_get.mp hf_mem
  have hlead_mem : (f.map subF).leadingCoeff ∈ L_all :=
    List.mem_append_left _ (List.mem_map.mpr ⟨fi, List.mem_finRange fi, by rw [hfi_eq]⟩)
  have hlead_ne : (f.map subF).leadingCoeff ≠ 0 := by
    apply Polynomial.leadingCoeff_ne_zero.mpr
    intro h0
    exact hfs_ne f hf_mem (Polynomial.map_injective subF hsubF_inj (h0.trans (Polynomial.map_zero subF).symm))
  have hφ_lead_ne : φ ⟨((f.map subF).leadingCoeff : LaurentSeries K₀), hmemA_of_Lall _ hlead_mem⟩ ≠ 0 := by
    have hmem_obsF : (f.map subF).leadingCoeff ∈ L_obs_F := List.mem_filter.mpr
      ⟨List.mem_append_left _ (List.mem_map.mpr ⟨fi, List.mem_finRange fi, by rw [hfi_eq]⟩),
        decide_eq_true hlead_ne⟩
    obtain ⟨j, hj_eq⟩ := List.mem_iff_get.mp hmem_obsF
    have hmem_obsA : (⟨((f.map subF).leadingCoeff : LaurentSeries K₀), hmemA_of_Lall _ hlead_mem⟩ : A) ∈ obsA := by
      refine List.mem_map.mpr ⟨j, List.mem_finRange j, ?_⟩
      apply Subtype.ext; dsimp only; rw [hj_eq]
    have hval := hφ_obs _ hmem_obsA
    dsimp only at hval
    intro h0
    rw [h0, Valuation.map_zero] at hval
    have hL_ne : ((f.map subF).leadingCoeff : LaurentSeries K₀) ≠ 0 := fun h => hlead_ne (Subtype.ext h)
    exact mul_ne_zero ((Valuation.ne_zero_iff vK).mpr (HahnSeries.leadingCoeff_ne_zero.mpr hL_ne))
      (zpow_ne_zero _ ((Valuation.ne_zero_iff vK).mpr hz₁_ne)) hval.symm
  let subA : Polynomial K₀ →+* A :=
    Polynomial.eval₂RingHom (algebraMap K₀ A) (algebraMap K₀ A κ * πA ^ n)
  have hsubA_val : ∀ q : Polynomial K₀, ((subA q : A) : LaurentSeries K₀) = (subF q : LaurentSeries K₀) := by
    intro q
    dsimp only [subA, subF]
    rw [Polynomial.coe_eval₂RingHom, Polynomial.coe_eval₂RingHom]
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      simp only [Polynomial.eval₂_add, Subalgebra.coe_add, IntermediateField.coe_add, ih₁, ih₂]
    | monomial k c =>
      simp only [Polynomial.eval₂_monomial, Subalgebra.coe_mul, Subalgebra.coe_pow,
        IntermediateField.coe_mul, IntermediateField.coe_pow]; rfl
  have hgs_mem_all : ∀ g ∈ gsOf f hf_mem, g ∈ allFactors := fun g hg => by
    refine List.mem_flatMap.mpr ⟨fi, List.mem_finRange fi, ?_⟩
    have hgs_eq : gsOf (fs.get fi) (List.get_mem fs fi) = gsOf f hf_mem := by
      congr 1
    rw [hgs_eq]; exact hg
  have hgs_coeffs : ∀ g ∈ gsOf f hf_mem, ∀ j, (g.coeff j : LaurentSeries K₀) ∈ A := by
    intro g hg
    obtain ⟨idx, hidx_eq⟩ := List.mem_iff_get.mp (hgs_mem_all g hg)
    apply hmemA_poly g
    intro c hc
    rw [List.mem_append]; right
    refine List.mem_flatMap.mpr ⟨idx, List.mem_finRange idx, ?_⟩
    dsimp only [factorElts]
    have hc' : c ∈ polyCoeffList (allFactors.get idx) := by rwa [hidx_eq]
    cases W idx with
    | caseA d =>
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hc')))
    | caseB d =>
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hc')))
  let gsA : List (Polynomial A) :=
    (List.finRange (gsOf f hf_mem).length).map (fun j =>
      liftPolyToSubalg A ((gsOf f hf_mem).get j) (hgs_coeffs _ (List.get_mem _ j)))
  have hprod_A : f.map subA =
      Polynomial.C ⟨((f.map subF).leadingCoeff : LaurentSeries K₀), hmemA_of_Lall _ hlead_mem⟩ * gsA.prod := by
    apply Polynomial.map_injective A.val.toRingHom Subtype.val_injective
    rw [Polynomial.map_map, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_list_prod]
    have hL1 : A.val.toRingHom.comp subA = F.val.toRingHom.comp subF := RingHom.ext fun q => hsubA_val q
    have hL2 : gsA.map (Polynomial.map A.val.toRingHom) =
        (gsOf f hf_mem).map (Polynomial.map F.val.toRingHom) := by
      dsimp only [gsA]; rw [List.map_map]
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂
        simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply]
        exact liftPolyToSubalg_map_val A ((gsOf f hf_mem).get ⟨i, by simpa using hi₂⟩) _
    rw [hL1, ← Polynomial.map_map, hL2, ← Polynomial.map_list_prod]
    have heq := congrArg (Polynomial.map F.val.toRingHom) (hgsOf_eq f hf_mem)
    rw [Polynomial.map_mul, Polynomial.map_C] at heq
    exact heq
  have hφ_c : ∀ c : K₀, φ (algebraMap K₀ A c) = c := fun c => φ.commutes c
  have hcomp_φ : φ.toRingHom.comp subA = Polynomial.eval₂RingHom (RingHom.id K₀) (κ * z₁ ^ n) := by
    apply Polynomial.ringHom_ext'
    · ext c
      simp only [RingHom.comp_apply, subA, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hφ_c, RingHom.id_apply]
    · simp only [RingHom.comp_apply, subA, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, hφ_c, hφ_pi]
  have hfA_eval : ((f.map subA).map φ.toRingHom).eval x₁ = 0 := by
    rw [Polynomial.map_map, hcomp_φ, ← Polynomial.eval₂_eq_eval_map]
    exact hf_root
  rw [hprod_A, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C] at hfA_eval
  have hgs_prod_0 : (gsA.map (Polynomial.map φ.toRingHom)).prod.eval x₁ = 0 := by
    rw [← Polynomial.map_list_prod]
    exact (mul_eq_zero.mp hfA_eval).resolve_left hφ_lead_ne
  have hex_gA : ∃ gA ∈ gsA, (gA.map φ.toRingHom).eval x₁ = 0 := by
    have hlist : ∀ l : List (Polynomial K₀), l.prod.eval x₁ = 0 → ∃ q ∈ l, q.eval x₁ = 0 := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.prod_cons, Polynomial.eval_mul]
        intro h0
        rcases mul_eq_zero.mp h0 with ha | ht
        · exact ⟨a, List.mem_cons_self, ha⟩
        · obtain ⟨q, hq, hq0⟩ := ih ht; exact ⟨q, List.mem_cons_of_mem a hq, hq0⟩
    obtain ⟨q, hq, hq0⟩ := hlist _ hgs_prod_0
    obtain ⟨gA, hgA, rfl⟩ := List.mem_map.mp hq
    exact ⟨gA, hgA, hq0⟩
  obtain ⟨gA, hgA_mem, hgA_root⟩ := hex_gA
  obtain ⟨gj, _, hgA_eq⟩ := List.mem_map.mp hgA_mem
  let g : Polynomial F := (gsOf f hf_mem).get gj
  obtain ⟨idx, hidx_eq⟩ := List.mem_iff_get.mp (hgs_mem_all g (List.get_mem _ gj))
  have hfactor_sub : ∀ c ∈ factorElts idx, c ∈ L_all := fun c hc =>
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨idx, List.mem_finRange idx, hc⟩)
  cases hW : W idx with
  | caseA d =>
    have hElts_A : factorElts idx = polyCoeffList (allFactors.get idx) ++ polyCoeffList d.h ++
        polyCoeffList d.C_poly ++ polyCoeffList d.Q_poly ++ (List.range (d.h.natDegree + 1)).map d.cs := by
      dsimp only [factorElts]; rw [hW]
    have hhA_mem : ∀ j, (d.h.coeff j : LaurentSeries K₀) ∈ A := hmemA_poly d.h fun c hc =>
      hfactor_sub c (by rw [hElts_A]; simp [hc])
    have hCA_mem : ∀ j, (d.C_poly.coeff j : LaurentSeries K₀) ∈ A := hmemA_poly d.C_poly fun c hc =>
      hfactor_sub c (by rw [hElts_A]; simp [hc])
    have hQA_mem : ∀ j, (d.Q_poly.coeff j : LaurentSeries K₀) ∈ A := hmemA_poly d.Q_poly fun c hc =>
      hfactor_sub c (by rw [hElts_A]; simp [hc])
    let hA_poly := liftPolyToSubalg A d.h hhA_mem
    let CA_poly := liftPolyToSubalg A d.C_poly hCA_mem
    let QA_poly := liftPolyToSubalg A d.Q_poly hQA_mem
    have hcomp_A : hA_poly.comp CA_poly = QA_poly * gA := by
      apply Polynomial.map_injective A.val.toRingHom Subtype.val_injective
      rw [Polynomial.map_comp, Polynomial.map_mul, liftPolyToSubalg_map_val,
        liftPolyToSubalg_map_val, liftPolyToSubalg_map_val, ← hgA_eq, liftPolyToSubalg_map_val]
      change (d.h.map F.val.toRingHom).comp (d.C_poly.map F.val.toRingHom) =
        d.Q_poly.map F.val.toRingHom * g.map F.val.toRingHom
      rw [← Polynomial.map_comp, ← Polynomial.map_mul, ← hidx_eq, d.comp_eq]
    have h_spec_root : (hA_poly.map φ.toRingHom).eval ((CA_poly.map φ.toRingHom).eval x₁) = 0 := by
      rw [← Polynomial.eval_comp, ← Polynomial.map_comp, hcomp_A, Polynomial.map_mul,
        Polynomial.eval_mul, hgA_root, mul_zero]
    have h_spec_monic : (hA_poly.map φ.toRingHom).Monic :=
      (liftPolyToSubalg_monic A d.h hhA_mem d.h_monic).map φ.toRingHom
    have h_spec_deg : (hA_poly.map φ.toRingHom).natDegree = (d.hbar ^ d.r).natDegree := by
      rw [(liftPolyToSubalg_monic A d.h hhA_mem d.h_monic).natDegree_map φ.toRingHom,
        liftPolyToSubalg_natDegree, d.h_deg]
    have hrM_le : d.r * d.M ≤ maxRM := by
      have h1 : factorRM idx ≤ maxRM := Finset.le_sup (f := factorRM) (Finset.mem_univ idx)
      dsimp only [factorRM] at h1; rw [hW] at h1; exact h1
    have hclose : ∀ j, vK ((hA_poly.map φ.toRingHom).coeff j - (d.hbar ^ d.r).coeff j) < vK tK ^ (d.r * d.M) := by
      intro j
      by_cases hj : j ≤ d.h.natDegree
      · have hcs_mem_Lps : d.cs j ∈ L_ps := by
          refine List.mem_flatMap.mpr ⟨idx, List.mem_finRange idx, ?_⟩
          dsimp only [psRemList]; rw [hW]
          exact List.mem_map.mpr ⟨j, List.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩
        have hcoeff_A : hA_poly.coeff j =
            algebraMap K₀ A ((d.hbar ^ d.r).coeff j) +
              πA * ⟨(d.cs j : LaurentSeries K₀), hmemA_of_Lall _ (hL_ps_sub _ hcs_mem_Lps)⟩ := by
          apply Subtype.ext
          rw [liftPolyToSubalg_coeff, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
            algebraMap_eq_hahnC_w11]
          exact d.h_coeff j
        rw [Polynomial.coeff_map, hcoeff_A, map_add, map_mul]
        change vK ((φ (algebraMap K₀ A ((d.hbar ^ d.r).coeff j)) +
          φ πA * φ ⟨(d.cs j : LaurentSeries K₀), _⟩) - (d.hbar ^ d.r).coeff j) < _
        rw [hφ_c, hφ_pi, add_sub_cancel_left, Valuation.map_mul]
        calc vK z₁ * vK (φ ⟨(d.cs j : LaurentSeries K₀), _⟩)
            ≤ vK z₁ * (((Units.mk0 (vK tK) htK0) ^ (-(C_ps : ℤ)) : ValGroup ΓK) : ΓK) :=
              mul_le_mul_of_nonneg_left (hφ_ps_bound (d.cs j) hcs_mem_Lps) zero_le
          _ = (((Units.mk0 (vK tK) htK0) ^ (((p ^ K_max * N : ℕ) : ℤ) + -(C_ps : ℤ)) : ValGroup ΓK) : ΓK) := by
              rw [hvz₁_zpow, ← Units.val_mul, ← zpow_add]
          _ < (((Units.mk0 (vK tK) htK0) ^ ((d.r * d.M : ℕ) : ℤ) : ValGroup ΓK) : ΓK) :=
              hzpow_lt (by omega)
          _ = vK tK ^ (d.r * d.M) := (val_pow_tK_eq_zpow vK htK0 (d.r * d.M)).symm
      · have h1 : (hA_poly.map φ.toRingHom).coeff j = 0 := by
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt]; rw [h_spec_deg, ← d.h_deg]; omega
        have h2 : (d.hbar ^ d.r).coeff j = 0 := by
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt]; rw [← d.h_deg]; omega
        rw [h1, h2, sub_self, Valuation.map_zero]
        exact pow_pos (zero_lt_iff.mpr htK0) _
    exact caseA_perturbed_monic_no_root vK htK1 d.hbar (hA_poly.map φ.toRingHom) d.r d.M
      d.hbar_int d.M_bound h_spec_monic h_spec_deg hclose _ h_spec_root
  | caseB d =>
    have hElts_B : factorElts idx = polyCoeffList (allFactors.get idx) ++ polyCoeffList d.E_poly ++
        polyCoeffList d.C_poly ++ polyCoeffList d.Q_poly ++ (d.b :: (List.range (p ^ d.k)).map d.cs) := by
      dsimp only [factorElts]; rw [hW]
    have hEA_mem : ∀ j, (d.E_poly.coeff j : LaurentSeries K₀) ∈ A := hmemA_poly d.E_poly fun c hc =>
      hfactor_sub c (by rw [hElts_B]; simp [hc])
    have hCA_mem : ∀ j, (d.C_poly.coeff j : LaurentSeries K₀) ∈ A := hmemA_poly d.C_poly fun c hc =>
      hfactor_sub c (by rw [hElts_B]; simp [hc])
    have hQA_mem : ∀ j, (d.Q_poly.coeff j : LaurentSeries K₀) ∈ A := hmemA_poly d.Q_poly fun c hc =>
      hfactor_sub c (by rw [hElts_B]; simp [hc])
    let EA_poly := liftPolyToSubalg A d.E_poly hEA_mem
    let CA_poly := liftPolyToSubalg A d.C_poly hCA_mem
    let QA_poly := liftPolyToSubalg A d.Q_poly hQA_mem
    have hcomp_A : EA_poly.comp CA_poly = QA_poly * gA := by
      apply Polynomial.map_injective A.val.toRingHom Subtype.val_injective
      rw [Polynomial.map_comp, Polynomial.map_mul, liftPolyToSubalg_map_val,
        liftPolyToSubalg_map_val, liftPolyToSubalg_map_val, ← hgA_eq, liftPolyToSubalg_map_val]
      change (d.E_poly.map F.val.toRingHom).comp (d.C_poly.map F.val.toRingHom) =
        d.Q_poly.map F.val.toRingHom * g.map F.val.toRingHom
      rw [← Polynomial.map_comp, ← Polynomial.map_mul, ← hidx_eq, d.comp_eq]
    have hE_spec_root : (EA_poly.map φ.toRingHom).eval ((CA_poly.map φ.toRingHom).eval x₁) = 0 := by
      rw [← Polynomial.eval_comp, ← Polynomial.map_comp, hcomp_A, Polynomial.map_mul,
        Polynomial.eval_mul, hgA_root, mul_zero]
    have hE_spec_monic : (EA_poly.map φ.toRingHom).Monic :=
      (liftPolyToSubalg_monic A d.E_poly hEA_mem d.E_monic).map φ.toRingHom
    have hE_spec_deg : (EA_poly.map φ.toRingHom).natDegree = p ^ d.k := by
      rw [(liftPolyToSubalg_monic A d.E_poly hEA_mem d.E_monic).natDegree_map φ.toRingHom,
        liftPolyToSubalg_natDegree, d.E_deg]
    have hk_le_K : d.k ≤ K_max := by
      have h1 : factorK idx ≤ K_max := Finset.le_sup (f := factorK) (Finset.mem_univ idx)
      dsimp only [factorK] at h1; rw [hW] at h1; exact h1
    have hm0_le : d.m₀.natAbs ≤ maxAbsM0 := by
      have h1 : factorAbsM0 idx ≤ maxAbsM0 := Finset.le_sup (f := factorAbsM0) (Finset.mem_univ idx)
      dsimp only [factorAbsM0] at h1; rw [hW] at h1; exact h1
    have havoid_u0 : ∀ x : K₀, vK x ≤ 1 → vK tK ^ R < vK (x ^ p + (d.u₀ * tK ^ (-d.m₀)) * η) := by
      intro x hx1
      have hu_mem : -(d.u₀ * tK ^ (-d.m₀)) ∈ vsB := by
        refine List.mem_flatMap.mpr ⟨idx, List.mem_finRange idx, ?_⟩
        dsimp only [caseBUnit]; rw [hW]; simp
      simpa [sub_neg_eq_add] using hη_avoid _ hu_mem x hx1
    have hmid_spec : ∀ s : ℕ, 1 ≤ s → s < p ^ d.k →
        vK ((EA_poly.map φ.toRingHom).coeff (p ^ d.k - s)) ≤
          vK z₁ * (((Units.mk0 (vK tK) htK0) ^ (-(C_ps : ℤ)) : ValGroup ΓK) : ΓK) := by
      intro s hs1 hsp
      have hcs_mem_Lps : d.cs s ∈ L_ps := by
        refine List.mem_flatMap.mpr ⟨idx, List.mem_finRange idx, ?_⟩
        dsimp only [psRemList]; rw [hW]
        refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨s, ?_, rfl⟩)
        exact List.mem_filter.mpr ⟨List.mem_range.mpr hsp, decide_eq_true hs1⟩
      have hcoeff_A : EA_poly.coeff (p ^ d.k - s) =
          πA * ⟨(d.cs s : LaurentSeries K₀), hmemA_of_Lall _ (hL_ps_sub _ hcs_mem_Lps)⟩ := by
        apply Subtype.ext
        rw [liftPolyToSubalg_coeff, Subalgebra.coe_mul]
        exact d.E_mid s hs1 hsp
      rw [Polynomial.coeff_map, hcoeff_A, map_mul]
      change vK (φ πA * φ ⟨(d.cs s : LaurentSeries K₀), _⟩) ≤ _
      rw [hφ_pi, Valuation.map_mul]
      exact mul_le_mul_of_nonneg_left (hφ_ps_bound (d.cs s) hcs_mem_Lps) zero_le
    have hconst_spec : vK ((EA_poly.map φ.toRingHom).coeff 0 - d.u₀ * z₁) ≤
        vK z₁ ^ 2 * (((Units.mk0 (vK tK) htK0) ^ (-(C_ps : ℤ)) : ValGroup ΓK) : ΓK) := by
      have hb_mem_Lps : d.b ∈ L_ps := by
        refine List.mem_flatMap.mpr ⟨idx, List.mem_finRange idx, ?_⟩
        dsimp only [psRemList]; rw [hW]; exact List.mem_cons_self
      have hcoeff0_A : EA_poly.coeff 0 =
          algebraMap K₀ A d.u₀ * πA +
            πA ^ 2 * ⟨(d.b : LaurentSeries K₀), hmemA_of_Lall _ (hL_ps_sub _ hb_mem_Lps)⟩ := by
        apply Subtype.ext
        rw [liftPolyToSubalg_coeff, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul,
          Subalgebra.coe_pow, Subalgebra.coe_algebraMap, algebraMap_eq_hahnC_w11]
        exact d.E_const
      rw [Polynomial.coeff_map, hcoeff0_A, map_add, map_mul, map_mul, map_pow]
      change vK ((φ (algebraMap K₀ A d.u₀) * φ πA + φ πA ^ 2 * φ ⟨(d.b : LaurentSeries K₀), _⟩) - d.u₀ * z₁) ≤ _
      rw [hφ_c, hφ_pi, add_sub_cancel_left, Valuation.map_mul, Valuation.map_pow]
      exact mul_le_mul_of_nonneg_left (hφ_ps_bound d.b hb_mem_Lps) zero_le
    exact caseB_eisenstein_no_root vK p htK0 htK1 hgen d.k_pos hk_le_K hR1 d.val_u0 hη1 havoid_u0
      (by omega) (EA_poly.map φ.toRingHom) hE_spec_monic hE_spec_deg hmid_spec hconst_spec _ hE_spec_root

/-- Any nonzero univariate polynomial over `(K₀, vK)` is nonzero on a sufficiently small punctured
ball `0 < vK ε < vK δ`. -/
theorem exists_small_poly_eval_ne_zero
    (vK : Valuation K₀ ΓK) {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ m : ValGroup ΓK))
    (q : Polynomial K₀) (hq : q ≠ 0) :
    ∃ δ : K₀, δ ≠ 0 ∧ ∀ ε : K₀, ε ≠ 0 → vK ε < vK δ → q.eval ε ≠ 0 := by
  classical
  let k := q.natTrailingDegree
  have hk_ne : q.coeff k ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hq
  obtain ⟨mk, hmk⟩ := hgen (q.coeff k) hk_ne
  -- Uniform upper bound `vK (q.coeff j) ≤ vK tK ^ (-Cq)` for all `j`!
  have hCq_exists : ∃ Cq : ℕ, ∀ j ∈ q.support,
      vK (q.coeff j) ≤ (((Units.mk0 (vK tK) htK0) ^ (-(Cq : ℤ)) : ValGroup ΓK) : ΓK) := by
    have hfin : ∀ s : Finset ℕ, ∃ C : ℕ, ∀ j ∈ s, q.coeff j ≠ 0 →
        vK (q.coeff j) ≤ (((Units.mk0 (vK tK) htK0) ^ (-(C : ℤ)) : ValGroup ΓK) : ΓK) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | insert a s ha ih =>
        obtain ⟨Cs, hCs⟩ := ih
        by_cases ha0 : q.coeff a = 0
        · refine ⟨Cs, fun j hj hj0 => ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hjs
          · exact absurd ha0 hj0
          · exact hCs j hjs hj0
        · obtain ⟨ma, hma⟩ := hgen (q.coeff a) ha0
          have hinv : (1 : ValGroup ΓK) < (Units.mk0 (vK tK) htK0)⁻¹ := by
            have hpos : (0 : ΓK) < (((Units.mk0 (vK tK) htK0)⁻¹ : ValGroup ΓK) : ΓK) :=
              zero_lt_iff.mpr (Units.ne_zero _)
            have hmul := mul_lt_mul_of_pos_left htK1 hpos
            have h1 : (((Units.mk0 (vK tK) htK0)⁻¹ : ValGroup ΓK) : ΓK) * vK tK = 1 := by
              change (((Units.mk0 (vK tK) htK0)⁻¹ : ValGroup ΓK) : ΓK) *
                ((Units.mk0 (vK tK) htK0 : ValGroup ΓK) : ΓK) = 1
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
            rw [h1, mul_one] at hmul; exact Units.val_lt_val.mp hmul
          refine ⟨max Cs ma.natAbs, fun j hj hj0 => ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hjs
          · rw [hma]
            have h3 : (Units.mk0 (vK tK) htK0)⁻¹ ^ (-ma) ≤
                (Units.mk0 (vK tK) htK0)⁻¹ ^ ((max Cs ma.natAbs : ℕ) : ℤ) :=
              zpow_le_zpow_right hinv.le (by omega)
            exact Units.val_le_val.mpr (by simpa [inv_zpow] using h3)
          · refine (hCs j hjs hj0).trans (Units.val_le_val.mpr ?_)
            have h3 : (Units.mk0 (vK tK) htK0)⁻¹ ^ (Cs : ℤ) ≤
                (Units.mk0 (vK tK) htK0)⁻¹ ^ ((max Cs ma.natAbs : ℕ) : ℤ) :=
              zpow_le_zpow_right hinv.le (by omega)
            simpa [inv_zpow] using h3
    obtain ⟨Cq, hCq⟩ := hfin q.support
    exact ⟨Cq, fun j hj => hCq j hj (Polynomial.mem_support_iff.mp hj)⟩
  obtain ⟨Cq, hCq⟩ := hCq_exists
  let M : ℕ := Cq + mk.natAbs + 2
  have htK_ne : tK ≠ 0 := (Valuation.ne_zero_iff vK).mp htK0
  refine ⟨tK ^ M, pow_ne_zero M htK_ne, fun ε hε0 hε_lt => ?_⟩
  have hε_le1 : vK ε ≤ 1 := hε_lt.le.trans (by rw [Valuation.map_pow]; exact pow_le_one' htK1.le M)
  have hsplit : q.eval ε = q.coeff k * ε ^ k + ∑ j ∈ q.support.erase k, q.coeff j * ε ^ j := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    exact (Finset.add_sum_erase _ _ (Polynomial.mem_support_iff.mpr hk_ne)).symm
  have hlt_lead : vK (∑ j ∈ q.support.erase k, q.coeff j * ε ^ j) < vK (q.coeff k * ε ^ k) := by
    have hpos : 0 < vK (q.coeff k * ε ^ k) :=
      zero_lt_iff.mpr ((Valuation.ne_zero_iff vK).mpr (mul_ne_zero hk_ne (pow_ne_zero k hε0)))
    have hsum : ∀ s : Finset ℕ, (∀ j ∈ s, j ∈ q.support ∧ k < j) →
        vK (∑ j ∈ s, q.coeff j * ε ^ j) < vK (q.coeff k * ε ^ k) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simpa using hpos
      | insert a s ha ih =>
        intro hs
        rw [Finset.sum_insert ha]
        refine (vK.map_add _ _).trans_lt (max_lt ?_ (ih fun j hj => hs j (Finset.mem_insert_of_mem hj)))
        obtain ⟨ha_sup, ha_gt⟩ := hs a (Finset.mem_insert_self a s)
        have hpow_a : vK ε ^ a ≤ vK ε * vK ε ^ k := by
          have ha_split : a = (a - k - 1) + 1 + k := by omega
          rw [ha_split, pow_add, pow_add, pow_one]
          calc vK ε ^ (a - k - 1) * vK ε * vK ε ^ k
              ≤ 1 * vK ε * vK ε ^ k := by
                refine mul_le_mul_of_nonneg_right ?_ zero_le
                exact mul_le_mul_of_nonneg_right (pow_le_one' hε_le1 _) zero_le
            _ = vK ε * vK ε ^ k := by rw [one_mul]
        have hlt_ck : (((Units.mk0 (vK tK) htK0) ^ (-(Cq : ℤ)) : ValGroup ΓK) : ΓK) * vK (tK ^ M) <
            vK (q.coeff k) := by
          rw [Valuation.map_pow, val_pow_tK_eq_zpow vK htK0 M, ← Units.val_mul, ← zpow_add, hmk]
          have hinv : (1 : ValGroup ΓK) < (Units.mk0 (vK tK) htK0)⁻¹ := by
            have hpos' : (0 : ΓK) < (((Units.mk0 (vK tK) htK0)⁻¹ : ValGroup ΓK) : ΓK) :=
              zero_lt_iff.mpr (Units.ne_zero _)
            have hmul := mul_lt_mul_of_pos_left htK1 hpos'
            have h1 : (((Units.mk0 (vK tK) htK0)⁻¹ : ValGroup ΓK) : ΓK) * vK tK = 1 := by
              change (((Units.mk0 (vK tK) htK0)⁻¹ : ValGroup ΓK) : ΓK) *
                ((Units.mk0 (vK tK) htK0 : ValGroup ΓK) : ΓK) = 1
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
            rw [h1, mul_one] at hmul; exact Units.val_lt_val.mp hmul
          have h3 : (Units.mk0 (vK tK) htK0)⁻¹ ^ (-(-(Cq : ℤ) + (M : ℤ))) <
              (Units.mk0 (vK tK) htK0)⁻¹ ^ (-mk) :=
            zpow_lt_zpow_right hinv (by omega)
          exact Units.val_lt_val.mpr (by simpa [inv_zpow] using h3)
        rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_mul, Valuation.map_pow]
        have hεk_pos : 0 < vK ε ^ k := pow_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff vK).mpr hε0)) k
        calc vK (q.coeff a) * vK ε ^ a
            ≤ (((Units.mk0 (vK tK) htK0) ^ (-(Cq : ℤ)) : ValGroup ΓK) : ΓK) * (vK ε * vK ε ^ k) :=
              mul_le_mul' (hCq a ha_sup) hpow_a
          _ ≤ (((Units.mk0 (vK tK) htK0) ^ (-(Cq : ℤ)) : ValGroup ΓK) : ΓK) * (vK (tK ^ M) * vK ε ^ k) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hε_lt.le zero_le) zero_le
          _ = ((((Units.mk0 (vK tK) htK0) ^ (-(Cq : ℤ)) : ValGroup ΓK) : ΓK) * vK (tK ^ M)) * vK ε ^ k := by
              rw [mul_assoc]
          _ < vK (q.coeff k) * vK ε ^ k := mul_lt_mul_of_pos_right hlt_ck hεk_pos
    refine hsum (q.support.erase k) fun j hj => ?_
    obtain ⟨hne, hsup⟩ := Finset.mem_erase.mp hj
    have hle : k ≤ j := Polynomial.natTrailingDegree_le_of_ne_zero (Polynomial.mem_support_iff.mp hsup)
    exact ⟨hsup, lt_of_le_of_ne hle hne.symm⟩
  intro h0
  have hv : vK (q.eval ε) = vK (q.coeff k * ε ^ k) := by
    rw [hsplit, vK.map_add_of_distinct_val hlt_lead.ne', max_eq_left hlt_lead.le]
  rw [h0, Valuation.map_zero] at hv
  exact (Valuation.ne_zero_iff vK).mpr (mul_ne_zero hk_ne (pow_ne_zero k hε0)) hv.symm

/-- Structured 3-way Bézout reduction result for a single `RingClause K₀`. -/
private inductive ClauseRed (cl : RingClause K₀)
  | falseCase (badZ : Polynomial K₀) (hbad : badZ ≠ 0)
      (h : ∀ {M : Type u} [Field M] (σ : K₀ →+* M) (y x : M),
        (badZ.map σ).eval y ≠ 0 → ¬ cl.eval σ y x)
  | openCase (badZ : Polynomial K₀) (hbad : badZ ≠ 0)
      (h : ∀ {M : Type u} [Field M] [Infinite M] (σ : K₀ →+* M) (y : M),
        (badZ.map σ).eval y ≠ 0 → ∃ x : M, cl.eval σ y x)
  | curveCase (fB : Polynomial (Polynomial K₀)) (badZ : Polynomial K₀)
      (hfB : fB ≠ 0) (hdeg : 1 ≤ fB.natDegree) (hbad : badZ ≠ 0)
      (h : ∀ {M : Type u} [Field M] (σ : K₀ →+* M) (y x : M),
        (badZ.map σ).eval y ≠ 0 → (cl.eval σ y x ↔ bivarAlgEvalHom σ y x fB = 0))

private theorem clauseRed_nonempty (cl : RingClause K₀) : Nonempty (ClauseRed cl) := by
  rcases ringClause_bezout_reduce cl with
    ⟨badZ, hbad, hf⟩ | ⟨badZ, hbad, ho⟩ | ⟨fB, badZ, hfB, hdeg, hbad, hc⟩
  · exact ⟨.falseCase badZ hbad (fun σ y x hy => hf σ y x hy)⟩
  · exact ⟨.openCase badZ hbad (fun σ y hy => ho σ y hy)⟩
  · exact ⟨.curveCase fB badZ hfB hdeg hbad (fun σ y x hy => hc σ y x hy)⟩

private theorem lift_bivar_root_to_Hs
    {Hs : Type u} [Field Hs] {ΓHs : Type v} [LinearOrderedCommGroupWithZero ΓHs]
    (vHs : Valuation Hs ΓHs) [HenselianLocalRing (ValRing vHs)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {tHs : Hs} (htHs0 : vHs tHs ≠ 0) (htHs_lt : Units.mk0 (vHs tHs) htHs0 < 1)
    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    (σ : K₀ →+* Hs)
    (htriv : ∀ c : K₀, c ≠ 0 → stdCoarsen vHs htHs0 htHs_lt hγ_max (σ c) = 1)
    {z : Hs}
    (hwz0 : stdCoarsen vHs htHs0 htHs_lt hγ_max z ≠ 0)
    (hwz1 : stdCoarsen vHs htHs0 htHs_lt hγ_max z < 1)
    (κ : K₀) (n : ℕ) (f : Polynomial (Polynomial K₀)) (α : laurentRelAlg K₀)
    (hα : (f.map (Polynomial.eval₂RingHom (algebraMap K₀ (laurentRelAlg K₀))
      (algebraMap K₀ (laurentRelAlg K₀) κ * (laurentPiF K₀) ^ n))).eval α = 0) :
    ∃ xHs : Hs, bivarAlgEvalHom σ (σ κ * z ^ n) xHs f = 0 := by
  let xVec : Fin 1 → LaurentSeries K₀ := fun _ => (α : LaurentSeries K₀)
  have hxVec_int : ∀ j : Fin 1, IsIntegral (laurentE0 K₀) (xVec j) := fun _ => α.2
  obtain ⟨ψ_raw, hψ_c_raw, hψ_pi_raw, _⟩ :=
    simultaneous_subalgebra_lift_hom vHs p htHs0 htHs_lt hγ_max σ htriv hwz0 hwz1 xVec hxVec_int [] (by simp)
  let A1 := Algebra.adjoin K₀ (Set.range (Fin.cons (HahnSeries.single (1 : ℤ) (1 : K₀)) xVec :
    Fin 2 → LaurentSeries K₀))
  let ψ : A1 →+* Hs := ψ_raw
  let πA1 : A1 := ⟨HahnSeries.single (1 : ℤ) (1 : K₀), Algebra.subset_adjoin ⟨0, rfl⟩⟩
  let αA1 : A1 := ⟨(α : LaurentSeries K₀), Algebra.subset_adjoin ⟨1, rfl⟩⟩
  have hψ_c : ∀ c : K₀, ψ (algebraMap K₀ A1 c) = σ c := hψ_c_raw
  have hψ_pi : ψ πA1 = z := hψ_pi_raw
  have hbiv_map : ∀ {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S) (ι : K₀ →+* R) (y x : R),
      g (bivarAlgEvalHom ι y x f) = bivarAlgEvalHom (g.comp ι) (g y) (g x) f := by
    intro R S _ _ g ι y x
    dsimp only [bivarAlgEvalHom]
    rw [Polynomial.coe_eval₂RingHom, Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂]
    congr 1
    apply Polynomial.ringHom_ext'
    · ext c; simp
    · simp
  have hA1_zero : bivarAlgEvalHom (algebraMap K₀ A1) (algebraMap K₀ A1 κ * πA1 ^ n) αA1 f = 0 := by
    apply Subtype.ext
    change A1.val.toRingHom (bivarAlgEvalHom (algebraMap K₀ A1) (algebraMap K₀ A1 κ * πA1 ^ n) αA1 f) = 0
    rw [hbiv_map]
    have hF_zero : bivarAlgEvalHom (algebraMap K₀ (laurentRelAlg K₀))
        (algebraMap K₀ (laurentRelAlg K₀) κ * (laurentPiF K₀) ^ n) α f = 0 := by
      simpa [bivarAlgEvalHom, Polynomial.eval₂_eq_eval_map] using hα
    have hL_zero := congrArg (laurentRelAlg K₀).val.toRingHom hF_zero
    rw [map_zero, hbiv_map] at hL_zero
    exact hL_zero
  refine ⟨ψ αA1, ?_⟩
  have hHs_zero := congrArg ψ hA1_zero
  rw [map_zero, hbiv_map] at hHs_zero
  have hcomp_c : ψ.comp (algebraMap K₀ A1) = σ := RingHom.ext hψ_c
  have hcomp_y : ψ (algebraMap K₀ A1 κ * πA1 ^ n) = σ κ * z ^ n := by
    rw [map_mul, map_pow, hψ_c κ, hψ_pi]
  rwa [hcomp_c, hcomp_y] at hHs_zero

/-- **Infinitesimal Ring-DNF Transfer (`0 < w(ε) < 1`):**
For ANY pure-ring DNF `dnf : RingDNF K₀`, if `dnf` has a `K₀`-solution `x₁` at every sufficiently
small `ε₁ ∈ K₀ˣ`, then `dnf` has an `H*`-solution `x` at EVERY infinitesimal `ε ∈ H*` (`0 < w(ε) < 1`)! -/
theorem ringDNF_infinitesimal_transfer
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
    (hHs_res : ∀ x : Hs, vHs x ≤ 1 → ∃ c : ZMod p, vHs (x - liftZMod Hs p c) < 1)
    (hHs_zgrp : ∀ (n : ℕ), 0 < n → ¬ p ∣ n →
      ∀ x : Hs, x ≠ 0 → ∃ (r : Fin n) (y : Hs), y ≠ 0 ∧ vHs x = vHs tHs ^ (r : ℕ) * vHs y ^ n)
    (σ : K₀ →+* Hs) (hσt : σ tK = tHs)
    (htriv : ∀ c : K₀, c ≠ 0 → stdCoarsen vHs htHs0 htHs_lt hγ_max (σ c) = 1)
    (hCaseAB : HasCaseABDichotomy vK p)
    (dnf : RingDNF K₀)
    (hLocal : ∃ δ₀ : K₀, δ₀ ≠ 0 ∧ ∀ ε₁ : K₀, ε₁ ≠ 0 → vK ε₁ < vK δ₀ →
      ∃ x₁ : K₀, dnf.eval (RingHom.id K₀) ε₁ x₁)
    {ε : Hs}
    (hε0 : stdCoarsen vHs htHs0 htHs_lt hγ_max ε ≠ 0)
    (hε1 : stdCoarsen vHs htHs0 htHs_lt hγ_max ε < 1) :
    ∃ x : Hs, dnf.eval σ ε x := by
  classical
  let w := stdCoarsen vHs htHs0 htHs_lt hγ_max
  have hpoly_ne_at_ε : ∀ q : Polynomial K₀, q ≠ 0 → (q.map σ).eval ε ≠ 0 := by
    intro q hq h0
    have hv := val_poly_infinitesimal_eq_trailing vHs htHs0 htHs_lt hγ_max σ htriv hε0 hε1 hq
    rw [Polynomial.eval₂_eq_eval_map] at hv
    rw [h0, Valuation.map_zero] at hv
    have hk_ne : q.coeff q.natTrailingDegree ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hq
    have hσk : σ (q.coeff q.natTrailingDegree) ≠ 0 := (map_ne_zero σ).mpr hk_ne
    have hε_ne : ε ≠ 0 := (Valuation.ne_zero_iff w).mp hε0
    exact mul_ne_zero ((Valuation.ne_zero_iff vHs).mpr hσk)
      (pow_ne_zero _ ((Valuation.ne_zero_iff vHs).mpr hε_ne)) hv.symm
  -- Reduce every clause `dnf.get i` via `clauseRed_nonempty`!
  let R (i : Fin dnf.length) : ClauseRed (dnf.get i) := Classical.choice (clauseRed_nonempty (dnf.get i))
  -- Case 1: SOME clause reduces to a 1D Generic Open set (`openCase`)!
  by_cases hOpen : ∃ i : Fin dnf.length, match R i with | .openCase _ _ _ => True | _ => False
  · obtain ⟨i, hi⟩ := hOpen
    cases hRi : R i with
    | falseCase _ _ _ => simp [hRi] at hi
    | curveCase _ _ _ _ _ _ => simp [hRi] at hi
    | openCase badZ hbad hopen =>
      have hvε_lt1 : vHs ε < 1 := by
        have h1 : w (1 : Hs) = 1 := Valuation.map_one w
        have hlt := val_lt_of_stdCoarsen_lt vHs htHs0 htHs_lt hγ_max (hε1.trans_eq h1.symm)
        simpa using hlt
      have hvε_pos : 0 < vHs ε := zero_lt_iff.mpr ((Valuation.ne_zero_iff vHs).mpr ((Valuation.ne_zero_iff w).mp hε0))
      have hpow_inj : Function.Injective (fun k : ℕ => ε ^ k) := by
        intro a b hab
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hvlt : vHs (ε ^ b) < vHs (ε ^ a) := by
            rw [Valuation.map_pow, Valuation.map_pow]
            exact pow_lt_pow_right_of_lt_one₀ hvε_pos hvε_lt1 hlt
          exact hvlt.ne (congrArg vHs hab).symm
        · have hvlt : vHs (ε ^ a) < vHs (ε ^ b) := by
            rw [Valuation.map_pow, Valuation.map_pow]
            exact pow_lt_pow_right_of_lt_one₀ hvε_pos hvε_lt1 hgt
          exact hvlt.ne (congrArg vHs hab)
      have : Infinite Hs := Infinite.of_injective _ hpow_inj
      obtain ⟨xHs, hxHs⟩ := hopen σ ε (hpoly_ne_at_ε badZ hbad)
      exact ⟨xHs, dnf.get i, List.get_mem dnf i, hxHs⟩
  · -- Case 2: NO clause is open — every clause is either `falseCase` or `curveCase`!
    let badOf (i : Fin dnf.length) : Polynomial K₀ :=
      match R i with
      | .falseCase b _ _ => b
      | .openCase b _ _ => b
      | .curveCase _ b _ _ _ _ => b
    have hbadOf_ne : ∀ i : Fin dnf.length, badOf i ≠ 0 := by
      intro i; dsimp only [badOf]; cases R i <;> assumption
    let badAll : Polynomial K₀ := ((List.finRange dnf.length).map badOf).prod
    have hbadAll_ne : badAll ≠ 0 := list_prod_ne_zero_w11 (by
      rintro q hq; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq; exact hbadOf_ne i)
    let curveOf (i : Fin dnf.length) : List (Polynomial (Polynomial K₀)) :=
      match R i with
      | .curveCase fB _ _ _ _ _ => [fB]
      | _ => []
    let fs : List (Polynomial (Polynomial K₀)) := (List.finRange dnf.length).flatMap curveOf
    have hfs_ne : ∀ f ∈ fs, f ≠ 0 := by
      intro f hf
      obtain ⟨i, _, hfi⟩ := List.mem_flatMap.mp hf
      dsimp only [curveOf] at hfi
      cases hRi : R i with
      | falseCase _ _ _ => simp [hRi] at hfi
      | openCase _ _ _ => simp [hRi] at hfi
      | curveCase fB _ hfB _ _ _ =>
        simp only [hRi, List.mem_singleton] at hfi; subst hfi; exact hfB
    -- Uniform prime-to-`p` factorial degree `D`!
    let D : ℕ := fs.foldl (fun acc f => max acc f.natDegree) 1
    have hdeg_le_D : ∀ f ∈ fs, f.natDegree ≤ D := by
      have hfold : ∀ (l : List (Polynomial (Polynomial K₀))) (a : ℕ),
          a ≤ l.foldl (fun acc f => max acc f.natDegree) a ∧
          ∀ f ∈ l, f.natDegree ≤ l.foldl (fun acc f => max acc f.natDegree) a := by
        intro l
        induction l with
        | nil => intro a; simp
        | cons x t ih =>
          intro a
          obtain ⟨h1, h2⟩ := ih (max a x.natDegree)
          refine ⟨(le_max_left a x.natDegree).trans h1, fun f hf => ?_⟩
          rcases List.mem_cons.mp hf with rfl | hft
          · exact (le_max_right a f.natDegree).trans h1
          · exact h2 f hft
      exact (hfold fs 1).2
    -- Decompose `ε = σ(κ) * z ^ n` via Section 1 (`exists_tame_root_decomp_primeToP_fact`)!
    obtain ⟨hn_pos, hn_ndvd, hn_div_D, r, u, z, hu_ne, hz_ne, hwz0, hwz1, hε_eq⟩ :=
      exists_tame_root_decomp_primeToP_fact vHs p htHs0 htHs_lt hγ_max hHs_res hHs_zgrp D hε0 hε1
    let n : ℕ := primeToPPart p D.factorial
    let κ : K₀ := liftZMod K₀ p u * tK ^ (r : ℕ)
    have hlift_ne : liftZMod K₀ p u ≠ 0 := (map_ne_zero (liftZMod K₀ p)).mpr hu_ne
    have htK_ne : tK ≠ 0 := (Valuation.ne_zero_iff vK).mp htK0
    have hκ_ne : κ ≠ 0 := mul_ne_zero hlift_ne (pow_ne_zero _ htK_ne)
    have hσκ : σ κ = liftZMod Hs p u * tHs ^ (r : ℕ) := by
      dsimp only [κ]
      rw [map_mul, map_pow, hσt]
      congr 1
      rw [← ZMod.natCast_zmod_val u, map_natCast, map_natCast, map_natCast]
    have hε_κz : ε = σ κ * z ^ n := by rw [hσκ]; exact hε_eq
    -- Verify the local curve-disjunction hypothesis at `κ * z₁ ^ n` over `K₀`!
    obtain ⟨δ₀, hδ₀_ne, hLocal_δ₀⟩ := hLocal
    obtain ⟨δ_bad, hδ_bad_ne, hBad_small⟩ := exists_small_poly_eval_ne_zero vK htK0 htK1 hgen badAll hbadAll_ne
    obtain ⟨m0, hm0⟩ := hgen δ₀ hδ₀_ne
    obtain ⟨mb, hmb⟩ := hgen δ_bad hδ_bad_ne
    obtain ⟨mκ, hmκ⟩ := hgen κ hκ_ne
    let M_z : ℕ := m0.natAbs + mb.natAbs + mκ.natAbs + 3
    have hLocal_fs : ∃ δz : K₀, δz ≠ 0 ∧ ∀ z₁ : K₀, z₁ ≠ 0 → vK z₁ < vK δz →
        ∃ f ∈ fs, ∃ x₁ : K₀, bivarAlgEvalHom (RingHom.id K₀) (κ * z₁ ^ n) x₁ f = 0 := by
      refine ⟨tK ^ M_z, pow_ne_zero M_z htK_ne, fun z₁ hz₁_ne hz₁_lt => ?_⟩
      have hε₁_ne : κ * z₁ ^ n ≠ 0 := mul_ne_zero hκ_ne (pow_ne_zero n hz₁_ne)
      have hv_lt : ∀ {c : K₀} {mc : ℤ}, vK c = ((Units.mk0 (vK tK) htK0) ^ mc : ValGroup ΓK) →
          mc.natAbs + mκ.natAbs + 2 ≤ M_z → vK (κ * z₁ ^ n) < vK c := by
        intro c mc hmc hleM
        have hz₁_le1 : vK z₁ ≤ 1 := hz₁_lt.le.trans (by rw [Valuation.map_pow]; exact pow_le_one' htK1.le _)
        have hzn_le : vK z₁ ^ n ≤ vK z₁ := by
          have hn1 : n = (n - 1) + 1 := by omega
          rw [hn1, pow_add, pow_one]
          calc vK z₁ ^ (n - 1) * vK z₁ ≤ 1 * vK z₁ :=
                mul_le_mul_of_nonneg_right (pow_le_one' hz₁_le1 _) zero_le
            _ = vK z₁ := one_mul _
        have hpos_κ : 0 < vK κ := zero_lt_iff.mpr ((Valuation.ne_zero_iff vK).mpr hκ_ne)
        have hinv : (1 : ValGroup ΓK) < (Units.mk0 (vK tK) htK0)⁻¹ := by
          have hpos' : (0 : ΓK) < (((Units.mk0 (vK tK) htK0)⁻¹ : ValGroup ΓK) : ΓK) :=
            zero_lt_iff.mpr (Units.ne_zero _)
          have hmul := mul_lt_mul_of_pos_left htK1 hpos'
          have h1 : (((Units.mk0 (vK tK) htK0)⁻¹ : ValGroup ΓK) : ΓK) * vK tK = 1 := by
            change (((Units.mk0 (vK tK) htK0)⁻¹ : ValGroup ΓK) : ΓK) *
              ((Units.mk0 (vK tK) htK0 : ValGroup ΓK) : ΓK) = 1
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
          rw [h1, mul_one] at hmul; exact Units.val_lt_val.mp hmul
        calc vK (κ * z₁ ^ n) = vK κ * vK z₁ ^ n := by rw [Valuation.map_mul, Valuation.map_pow]
          _ ≤ vK κ * vK z₁ := mul_le_mul_of_nonneg_left hzn_le zero_le
          _ < vK κ * vK (tK ^ M_z) := mul_lt_mul_of_pos_left hz₁_lt hpos_κ
          _ = (((Units.mk0 (vK tK) htK0) ^ (mκ + (M_z : ℤ)) : ValGroup ΓK) : ΓK) := by
              rw [hmκ, Valuation.map_pow, val_pow_tK_eq_zpow vK htK0 M_z, ← Units.val_mul, ← zpow_add]
          _ < vK c := by
              rw [hmc]
              have h3 : (Units.mk0 (vK tK) htK0)⁻¹ ^ (-(mκ + (M_z : ℤ))) <
                  (Units.mk0 (vK tK) htK0)⁻¹ ^ (-mc) := zpow_lt_zpow_right hinv (by omega)
              exact Units.val_lt_val.mpr (by simpa [inv_zpow] using h3)
      have hlt_δ₀ : vK (κ * z₁ ^ n) < vK δ₀ := hv_lt hm0 (by omega)
      have hlt_bad : vK (κ * z₁ ^ n) < vK δ_bad := hv_lt hmb (by omega)
      have hbadAll_eval : badAll.eval (κ * z₁ ^ n) ≠ 0 := hBad_small _ hε₁_ne hlt_bad
      obtain ⟨x₁, cl, hcl_mem, hcl_eval⟩ := hLocal_δ₀ (κ * z₁ ^ n) hε₁_ne hlt_δ₀
      obtain ⟨i, hi_eq⟩ := List.mem_iff_get.mp hcl_mem
      have hbad_i : ((badOf i).map (RingHom.id K₀)).eval (κ * z₁ ^ n) ≠ 0 := by
        rw [Polynomial.map_id]
        intro h0
        have hdvd : badOf i ∣ badAll :=
          List.dvd_prod (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
        obtain ⟨w_p, hw_p⟩ := hdvd
        exact hbadAll_eval (by rw [hw_p, Polynomial.eval_mul, h0, zero_mul])
      cases hRi : R i with
      | falseCase b _ hfalse =>
        have hb : (b.map (RingHom.id K₀)).eval (κ * z₁ ^ n) ≠ 0 := by
          simpa [badOf, hRi] using hbad_i
        exact absurd (hi_eq.symm ▸ hcl_eval) (hfalse (RingHom.id K₀) (κ * z₁ ^ n) x₁ hb)
      | openCase _ _ _ =>
        exact absurd ⟨i, by simp [hRi]⟩ hOpen
      | curveCase fB b _ _ _ hcurve =>
        have hb : (b.map (RingHom.id K₀)).eval (κ * z₁ ^ n) ≠ 0 := by
          simpa [badOf, hRi] using hbad_i
        have hfB_mem : fB ∈ fs := by
          refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
          simp [curveOf, hRi]
        exact ⟨fB, hfB_mem, x₁, (hcurve (RingHom.id K₀) (κ * z₁ ^ n) x₁ hb).mp (hi_eq.symm ▸ hcl_eval)⟩
    -- Apply `local_curve_disj_section_rigidity_tame_coset` to obtain an `F`-root `α`!
    obtain ⟨f, hf_mem, α, hα_root⟩ :=
      local_curve_disj_section_rigidity_tame_coset vK p htK0 htK1 hgen hK_res hcomp hCaseAB
        fs hfs_ne κ hκ_ne n hn_pos hn_ndvd
        (fun f hf d hd1 hdf hnd => hn_div_D d hd1 (hdf.trans (hdeg_le_D f hf)) hnd)
        hLocal_fs
    -- Trace `f` back to its `curveCase` clause `i` in `dnf`!
    obtain ⟨i, _, hf_i⟩ := List.mem_flatMap.mp hf_mem
    cases hRi : R i with
    | falseCase _ _ _ => simp [curveOf, hRi] at hf_i
    | openCase _ _ _ => simp [curveOf, hRi] at hf_i
    | curveCase fB badZ _ _ hbadZ hcurve =>
      simp only [curveOf, hRi, List.mem_singleton] at hf_i
      subst hf_i
      obtain ⟨xHs, hxHs_root⟩ := lift_bivar_root_to_Hs vHs p htHs0 htHs_lt hγ_max σ htriv hwz0 hwz1
        κ n f α hα_root
      rw [← hε_κz] at hxHs_root
      have hcl_holds : (dnf.get i).eval σ ε xHs :=
        (hcurve σ ε xHs (hpoly_ne_at_ε badZ hbadZ)).mpr hxHs_root
      exact ⟨xHs, dnf.get i, List.get_mem dnf i, hcl_holds⟩

/-- **HEADLINE THEOREM A1 — Unconditional Upward $\sigma(K_0) \prec^+_{\forall_1 \exists_1} H^*$
for ALL Pure-Ring $\mathcal{L}_{\mathrm{ring}}(t)$-Formulas (Modulo `HasCaseABDichotomy`):** -/
theorem ring_sigma_ae_upward_dimOne_of_caseAB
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
    (hHs_res : ∀ x : Hs, vHs x ≤ 1 → ∃ c : ZMod p, vHs (x - liftZMod Hs p c) < 1)
    (hHs_zgrp : ∀ (n : ℕ), 0 < n → ¬ p ∣ n →
      ∀ x : Hs, x ≠ 0 → ∃ (r : Fin n) (y : Hs), y ≠ 0 ∧ vHs x = vHs tHs ^ (r : ℕ) * vHs y ^ n)
    (σ : K₀ →+* Hs) (hσt : σ tK = tHs)
    (htriv : ∀ c : K₀, c ≠ 0 → stdCoarsen vHs htHs0 htHs_lt hγ_max (σ c) = 1)
    (hres_w : ∀ a : Hs, stdCoarsen vHs htHs0 htHs_lt hγ_max a ≤ 1 →
      ∃ c : K₀, stdCoarsen vHs htHs0 htHs_lt hγ_max (a - σ c) < 1)
    (hCaseAB : HasCaseABDichotomy vK p)
    {r : ℕ} (φ : ValQFFormula (r + 1) 1) (hring : IsRingFormula φ) (a : Fin r → K₀)
    (hK : ∀ y : Fin 1 → K₀, ∃ x : Fin 1 → K₀, φ.eval vK tK (Fin.append a y) x) :
    ∀ y : Fin 1 → Hs, ∃ x : Fin 1 → Hs, φ.eval vHs tHs (Fin.append (σ ∘ a) y) x := by
  obtain ⟨dnf, hdnf⟩ := ringFormula_exists_dnf tK a φ hring
  have hK_dnf : ∀ y₀ : K₀, ∃ x₀ : K₀, dnf.eval (RingHom.id K₀) y₀ x₀ := by
    intro y₀
    obtain ⟨x, hx⟩ := hK ![y₀]
    have hx' := (hdnf vK (RingHom.id K₀) y₀ (x 0)).mp (by
      have hax : Fin.append ((RingHom.id K₀) ∘ a) (fun _ => y₀) = Fin.append a ![y₀] := by
        ext i; refine Fin.addCases (fun j => by simp) (fun j => by fin_cases j; simp) i
      have hxx : (fun _ : Fin 1 => x 0) = x := by ext i; fin_cases i; rfl
      rwa [hax, hxx])
    exact ⟨x 0, hx'⟩
  intro y
  have hgoal : (∃ x₀ : Hs, dnf.eval σ (y 0) x₀) →
      ∃ x : Fin 1 → Hs, φ.eval vHs tHs (Fin.append (σ ∘ a) y) x := by
    rintro ⟨x₀, hx₀⟩
    refine ⟨fun _ => x₀, ?_⟩
    have hy : (fun _ : Fin 1 => y 0) = y := by ext i; fin_cases i; rfl
    rw [← hy, ← hσt]
    exact (hdnf vHs σ (y 0) x₀).mpr hx₀
  apply hgoal
  rcases coarse_elem_trichotomy (stdCoarsen vHs htHs0 htHs_lt hγ_max) σ hres_w (y 0) with
    ⟨c, hy_eq⟩ | ⟨c, ε, hε0, hε1, hy_eq⟩ | ⟨ε, hε0, hε1, hy_eq⟩
  · -- Type 0: `y 0 = σ c`!
    rw [hy_eq]
    obtain ⟨x₀, cl, hcl_mem, hp_eq, hq_ne⟩ := hK_dnf c
    refine ⟨σ x₀, cl, hcl_mem, ?_, ?_⟩
    · intro P hP
      have h1 : bivarAlgEvalHom σ (σ c) (σ x₀) P = σ (bivarAlgEvalHom (RingHom.id K₀) c x₀ P) := by
        dsimp only [bivarAlgEvalHom]
        rw [Polynomial.coe_eval₂RingHom, Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂]
        congr 1
        apply Polynomial.ringHom_ext'
        · ext u; simp
        · simp
      rw [h1, hp_eq P hP, map_zero]
    · intro Q hQ h0
      have h1 : bivarAlgEvalHom σ (σ c) (σ x₀) Q = σ (bivarAlgEvalHom (RingHom.id K₀) c x₀ Q) := by
        dsimp only [bivarAlgEvalHom]
        rw [Polynomial.coe_eval₂RingHom, Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂]
        congr 1
        apply Polynomial.ringHom_ext'
        · ext u; simp
        · simp
      rw [h1] at h0
      exact hq_ne Q hQ ((injective_iff_map_eq_zero σ).mp σ.injective _ h0)
  · -- Type I: `y 0 = σ c + ε` with `0 < w(ε) < 1`!
    rw [hy_eq]
    let dnf_shift : RingDNF K₀ := dnf.map (fun cl => ⟨cl.1.map (bivarShiftY c), cl.2.map (bivarShiftY c)⟩)
    have hshift_iff : ∀ {M : Type u} [Field M] (τ : K₀ →+* M) (u x : M),
        dnf_shift.eval τ u x ↔ dnf.eval τ (τ c + u) x := by
      intro M _ τ u x
      constructor
      · rintro ⟨cl', hcl', hp, hq⟩
        obtain ⟨cl, hcl_mem, rfl⟩ := List.mem_map.mp hcl'
        refine ⟨cl, hcl_mem, ?_, ?_⟩
        · intro P hP
          have h1 := hp (bivarShiftY c P) (List.mem_map_of_mem hP)
          rwa [bivarAlgEvalHom_bivarShiftY] at h1
        · intro Q hQ
          have h1 := hq (bivarShiftY c Q) (List.mem_map_of_mem hQ)
          rwa [bivarAlgEvalHom_bivarShiftY] at h1
      · rintro ⟨cl, hcl_mem, hp, hq⟩
        refine ⟨⟨cl.1.map (bivarShiftY c), cl.2.map (bivarShiftY c)⟩, List.mem_map_of_mem hcl_mem, ?_, ?_⟩
        · intro P' hP'
          obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hP'
          rw [bivarAlgEvalHom_bivarShiftY]; exact hp P hP
        · intro Q' hQ'
          obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hQ'
          rw [bivarAlgEvalHom_bivarShiftY]; exact hq Q hQ
    have hLocal_shift : ∃ δ₀ : K₀, δ₀ ≠ 0 ∧ ∀ ε₁ : K₀, ε₁ ≠ 0 → vK ε₁ < vK δ₀ →
        ∃ x₁ : K₀, dnf_shift.eval (RingHom.id K₀) ε₁ x₁ :=
      ⟨1, one_ne_zero, fun ε₁ _ _ => by
        obtain ⟨x₁, hx₁⟩ := hK_dnf (c + ε₁)
        exact ⟨x₁, (hshift_iff (RingHom.id K₀) ε₁ x₁).mpr hx₁⟩⟩
    obtain ⟨xHs, hxHs⟩ := ringDNF_infinitesimal_transfer vK vHs p htK0 htK1 hgen hK_res hcomp
      htHs0 htHs_lt hγ_max hHs_res hHs_zgrp σ hσt htriv hCaseAB dnf_shift hLocal_shift hε0 hε1
    exact ⟨xHs, (hshift_iff σ ε xHs).mp hxHs⟩
  · -- Type II: `y 0 = ε⁻¹` with `0 < w(ε) < 1`!
    rw [hy_eq]
    let recipP : Polynomial (Polynomial K₀) → Polynomial (Polynomial K₀) :=
      fun P => bivarRecipY (bivarYDeg P) P
    let dnf_recip : RingDNF K₀ := dnf.map (fun cl => ⟨cl.1.map recipP, cl.2.map recipP⟩)
    have hrecip_iff : ∀ {M : Type u} [Field M] (τ : K₀ →+* M) (u x : M), u ≠ 0 →
        (dnf_recip.eval τ u x ↔ dnf.eval τ u⁻¹ x) := by
      intro M _ τ u x hu
      constructor
      · rintro ⟨cl', hcl', hp, hq⟩
        obtain ⟨cl, hcl_mem, rfl⟩ := List.mem_map.mp hcl'
        refine ⟨cl, hcl_mem, ?_, ?_⟩
        · intro P hP
          have h1 := hp (recipP P) (List.mem_map_of_mem hP)
          rw [bivarAlgEvalHom_bivarRecipY τ le_rfl hu] at h1
          exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hu)
        · intro Q hQ h0
          have h1 := hq (recipP Q) (List.mem_map_of_mem hQ)
          rw [bivarAlgEvalHom_bivarRecipY τ le_rfl hu, h0, mul_zero] at h1
          exact h1 rfl
      · rintro ⟨cl, hcl_mem, hp, hq⟩
        refine ⟨⟨cl.1.map recipP, cl.2.map recipP⟩, List.mem_map_of_mem hcl_mem, ?_, ?_⟩
        · intro P' hP'
          obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hP'
          rw [bivarAlgEvalHom_bivarRecipY τ le_rfl hu, hp P hP, mul_zero]
        · intro Q' hQ'
          obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hQ'
          rw [bivarAlgEvalHom_bivarRecipY τ le_rfl hu]
          exact mul_ne_zero (pow_ne_zero _ hu) (hq Q hQ)
    have hLocal_recip : ∃ δ₀ : K₀, δ₀ ≠ 0 ∧ ∀ ε₁ : K₀, ε₁ ≠ 0 → vK ε₁ < vK δ₀ →
        ∃ x₁ : K₀, dnf_recip.eval (RingHom.id K₀) ε₁ x₁ :=
      ⟨1, one_ne_zero, fun ε₁ hε₁_ne _ => by
        obtain ⟨x₁, hx₁⟩ := hK_dnf ε₁⁻¹
        exact ⟨x₁, (hrecip_iff (RingHom.id K₀) ε₁ x₁ hε₁_ne).mpr hx₁⟩⟩
    obtain ⟨xHs, hxHs⟩ := ringDNF_infinitesimal_transfer vK vHs p htK0 htK1 hgen hK_res hcomp
      htHs0 htHs_lt hγ_max hHs_res hHs_zgrp σ hσt htriv hCaseAB dnf_recip hLocal_recip hε0 hε1
    have hε_ne : ε ≠ 0 := (Valuation.ne_zero_iff (stdCoarsen vHs htHs0 htHs_lt hγ_max)).mp hε0
    exact ⟨xHs, (hrecip_iff σ ε xHs hε_ne).mp hxHs⟩

/-- **HEADLINE THEOREM A2 — Two-Sided $\Sigma_3(m=1, d=1)$ Equivalence for ALL Pure-Ring
$\mathcal{L}_{\mathrm{ring}}(t)$-Formulas (Modulo `HasCaseABDichotomy`):**
Combines our unconditional downward `K₀ → H` transfer (via `ring_sigma_ae_upward_dimOne_of_caseAB`)
with Wave 6's unconditional upward `H → K₀` transfer (`PosLUBarrier.exists_forall_dimOne_transfer_Lval`)! -/
theorem sigma3_dimOne_ring_equiv_of_caseAB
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
    (hHs_res : ∀ x : Hs, vHs x ≤ 1 → ∃ c : ZMod p, vHs (x - liftZMod Hs p c) < 1)
    (hHs_zgrp : ∀ (n : ℕ), 0 < n → ¬ p ∣ n →
      ∀ x : Hs, x ≠ 0 → ∃ (r : Fin n) (y : Hs), y ≠ 0 ∧ vHs x = vHs tHs ^ (r : ℕ) * vHs y ^ n)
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
    (hCaseAB : HasCaseABDichotomy vK p) :
    ∀ (r : ℕ) (φ : ValQFFormula (r + 1) 1), IsRingFormula φ →
      ((∃ z : Fin r → K₀, ∀ y : Fin 1 → K₀, ∃ x : Fin 1 → K₀, φ.eval vK tK (Fin.append z y) x) ↔
       (∃ z : Fin r → H, ∀ y : Fin 1 → H, ∃ x : Fin 1 → H, φ.eval vH tH (Fin.append z y) x)) := by
  have htriv : ∀ c : K₀, c ≠ 0 → stdCoarsen vHs htHs0 (Units.val_lt_val.mp htHs1) hγ_max (σ c) = 1 :=
    fun c hc => PosLUBarrier.stdCoarsen_trivial_of_zpowers vK vHs htK0 htHs0
      (Units.val_lt_val.mp htHs1) hγ_max σ hσt hσO hgen c hc
  have hUpward := (PosLUBarrier.exists_forall_dimOne_transfer_Lval vH vK vHs p htK0 htK1 htK_max
    htHs0 htHs1 htHs_max hγ_max ι hHK_ec j σ hcomm hσt hσO hgen hres_w hElemParam).2.2.1
  intro r φ hring
  constructor
  · intro ⟨a, ha⟩
    have hHs : ∀ y : Fin 1 → Hs, ∃ x : Fin 1 → Hs, φ.eval vHs tHs (Fin.append (σ ∘ a) y) x :=
      ring_sigma_ae_upward_dimOne_of_caseAB vK vHs p htK0 htK1 hgen hK_res hcomp
        htHs0 (Units.val_lt_val.mp htHs1) hγ_max hHs_res hHs_zgrp σ hσt htriv hres_w hCaseAB φ hring a ha
    exact hElemSigma3 r φ ⟨σ ∘ a, hHs⟩
  · exact hUpward r 1 φ

end UnconditionalSigma3DimOneTransfer

/-! ## Section 6: Unconditional Proof of `HasCaseABDichotomy` (Henselian Laurent Abhyankar) -/

section HenselianLaurentAbhyankar

variable {K₀ : Type u} [Field K₀] {ΓK : Type v} [LinearOrderedCommGroupWithZero ΓK]

/-- **Lemma 6.1 (Irreducibility Preservation `F ↪ K₀((Z))`):**
Every monic irreducible polynomial `g ∈ (laurentRelAlg K₀)[X]` remains **irreducible** in
`Polynomial (LaurentSeries K₀)` (for arbitrary characteristic, separable OR inseparable!). -/
theorem laurentRelAlg_irred_stays_irred
    (g : Polynomial (laurentRelAlg K₀)) (hg_mon : g.Monic) (hg_irr : Irreducible g) :
    Irreducible (g.map (laurentRelAlg K₀).val.toRingHom) := by
  classical
  let F := laurentRelAlg K₀
  let E0 := laurentE0 K₀
  let gL : Polynomial (LaurentSeries K₀) := g.map F.val.toRingHom
  have hgL_mon : gL.Monic := hg_mon.map F.val.toRingHom
  have hg_pos : 0 < g.natDegree := by
    by_contra h0
    have h1 : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hg_mon (by omega)
    exact hg_irr.not_isUnit (h1 ▸ isUnit_one)
  have hgL_deg : gL.natDegree = g.natDegree := hg_mon.natDegree_map F.val.toRingHom
  have hgL_not_unit : ¬ IsUnit gL := fun hu => by
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  rw [irreducible_iff]
  refine ⟨hgL_not_unit, fun A B hAB_raw => ?_⟩
  have hAB : gL = A * B := hAB_raw
  have hA_ne : A ≠ 0 := fun h0 => hgL_mon.ne_zero (by rw [hAB, h0, zero_mul])
  have hB_ne : B ≠ 0 := fun h0 => hgL_mon.ne_zero (by rw [hAB, h0, mul_zero])
  let A' : Polynomial (LaurentSeries K₀) := Polynomial.C A.leadingCoeff⁻¹ * A
  let B' : Polynomial (LaurentSeries K₀) := Polynomial.C B.leadingCoeff⁻¹ * B
  have hlc_A : A.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hA_ne
  have hlc_B : B.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hB_ne
  have hlc_prod : A.leadingCoeff * B.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hAB]; exact hgL_mon
  have hA'_mon : A'.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hlc_A]
  have hB'_mon : B'.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hlc_B]
  have hgL_A'B' : gL = A' * B' := by
    dsimp only [A', B']
    calc gL = A * B := hAB
      _ = Polynomial.C (A.leadingCoeff⁻¹ * B.leadingCoeff⁻¹) * (A * B) := by
          have hinv : A.leadingCoeff⁻¹ * B.leadingCoeff⁻¹ = 1 := by
            rw [← mul_inv, hlc_prod, inv_one]
          rw [hinv, map_one, one_mul]
      _ = (Polynomial.C A.leadingCoeff⁻¹ * A) * (Polynomial.C B.leadingCoeff⁻¹ * B) := by
          rw [Polynomial.C_mul]; ring
  -- Key Claim: ANY monic factor `Q` of `gL` in `(LaurentSeries K₀)[X]` has ALL coefficients in `F`!
  have hfactor_in_F : ∀ Q : Polynomial (LaurentSeries K₀), Q.Monic → Q ∣ gL →
      ∀ j : ℕ, Q.coeff j ∈ F := by
    intro Q hQ_mon hQ_dvd
    let Ω := gL.SplittingField
    let ι : LaurentSeries K₀ →+* Ω := algebraMap (LaurentSeries K₀) Ω
    have hι_inj : Function.Injective ι := ι.injective
    let e0ToF : E0 →+* F :=
      { toFun := fun x => ⟨x.1, isIntegral_algebraMap (x := x)⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    let _ : Algebra E0 F := RingHom.toAlgebra e0ToF
    have _ : IsScalarTower E0 F Ω :=
      ⟨fun a b c => by
        change ((a : LaurentSeries K₀) * (b : LaurentSeries K₀)) • c =
          (a : LaurentSeries K₀) • ((b : LaurentSeries K₀) • c)
        exact mul_smul _ _ _⟩
    have _ : Algebra.IsIntegral E0 F := ⟨fun x => by
      have hx : IsIntegral E0 (x : LaurentSeries K₀) := x.2
      obtain ⟨p, hp_mon, hp_eval⟩ := hx
      refine ⟨p, hp_mon, ?_⟩
      apply Subtype.ext
      change F.val.toRingHom (Polynomial.aeval x p) = 0
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
      exact hp_eval⟩
    have hgL_splits : (gL.map ι).Splits := Polynomial.SplittingField.splits gL
    have hQ_splits : (Q.map ι).Splits :=
      hgL_splits.of_dvd (by exact (hgL_mon.map ι).ne_zero) (Polynomial.map_dvd ι hQ_dvd)
    have hQ_prod : Q.map ι = ((Q.map ι).roots.map (fun r : Ω => Polynomial.X - Polynomial.C r)).prod := by
      have h1 := hQ_splits.eq_prod_roots
      rw [(hQ_mon.map ι).leadingCoeff, map_one, one_mul] at h1
      exact h1
    have hroot_int : ∀ r ∈ (Q.map ι).roots, IsIntegral E0 r := by
      intro r hr
      have hrQ : (Q.map ι).eval r = 0 := (Polynomial.mem_roots (hQ_mon.map ι).ne_zero).mp hr
      obtain ⟨W, hW⟩ := hQ_dvd
      have hmapW : gL.map ι = Q.map ι * W.map ι := by rw [← Polynomial.map_mul, ← hW]
      have hrgL : (gL.map ι).eval r = 0 := by
        rw [hmapW, Polynomial.eval_mul, hrQ, zero_mul]
      have hrg : Polynomial.aeval r g = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        have hmap_eq : g.map (algebraMap F Ω) = gL.map ι := by
          dsimp only [gL]; rw [Polynomial.map_map]; rfl
        rw [hmap_eq]; exact hrgL
      exact isIntegral_trans (R := E0) (A := F) r (⟨g, hg_mon, hrg⟩ : IsIntegral F r)
    have hprod_coeffs_int : ∀ s : Multiset Ω, (∀ r ∈ s, IsIntegral E0 r) →
        ∀ j : ℕ, IsIntegral E0 ((s.map (fun r : Ω => Polynomial.X - Polynomial.C r)).prod.coeff j) := by
      intro s
      induction s using Multiset.induction_on with
      | empty =>
        intro _ j
        simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one]
        split_ifs
        · exact isIntegral_one
        · exact isIntegral_zero
      | cons a t ih =>
        intro hs j
        have ha : IsIntegral E0 a := hs a (Multiset.mem_cons_self a t)
        have ht : ∀ j, IsIntegral E0 ((t.map (fun r : Ω => Polynomial.X - Polynomial.C r)).prod.coeff j) :=
          ih fun r hr => hs r (Multiset.mem_cons_of_mem hr)
        rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        cases j with
        | zero =>
          rw [Polynomial.coeff_X_mul_zero]
          exact isIntegral_zero.sub (ha.mul (ht 0))
        | succ k =>
          rw [Polynomial.coeff_X_mul]
          exact (ht k).sub (ha.mul (ht (k + 1)))
    intro j
    have hj_Ω : IsIntegral E0 (ι (Q.coeff j)) := by
      have hc : ι (Q.coeff j) = (Q.map ι).coeff j := (Polynomial.coeff_map ι j).symm
      rw [hc, hQ_prod]
      exact hprod_coeffs_int (Q.map ι).roots hroot_int j
    obtain ⟨p, hp_mon, hp_eval⟩ := hj_Ω
    refine ⟨p, hp_mon, ?_⟩
    apply hι_inj
    rw [map_zero, Polynomial.hom_eval₂]
    exact hp_eval
  -- Lift `A', B'` to `Polynomial F`!
  let liftF (Q : Polynomial (LaurentSeries K₀)) (hQ : ∀ j, Q.coeff j ∈ F) : Polynomial F :=
    ∑ j ∈ Finset.range (Q.natDegree + 1), Polynomial.monomial j ⟨Q.coeff j, hQ j⟩
  have hliftF_map : ∀ (Q : Polynomial (LaurentSeries K₀)) (hQ : ∀ j, Q.coeff j ∈ F),
      (liftF Q hQ).map F.val.toRingHom = Q := by
    intro Q hQ
    refine poly_ext_w11 fun j => ?_
    rw [Polynomial.coeff_map]
    dsimp only [liftF]
    have hsum_c : (∑ k ∈ Finset.range (Q.natDegree + 1),
        Polynomial.monomial k (⟨Q.coeff k, hQ k⟩ : F)).coeff j =
        ∑ k ∈ Finset.range (Q.natDegree + 1),
          (Polynomial.monomial k (⟨Q.coeff k, hQ k⟩ : F)).coeff j :=
      map_sum (Polynomial.lcoeff F j) _ _
    rw [hsum_c]
    by_cases hj : j < Q.natDegree + 1
    · rw [Finset.sum_eq_single j]
      · rw [Polynomial.coeff_monomial_same]; rfl
      · intro k _ hkj; simp [Polynomial.coeff_monomial, hkj]
      · intro hm; exact absurd (Finset.mem_range.mpr hj) hm
    · rw [Finset.sum_eq_zero]
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
      · intro k hk; rw [Finset.mem_range] at hk; simp [Polynomial.coeff_monomial, show k ≠ j by omega]
  let AF := liftF A' (hfactor_in_F A' hA'_mon ⟨B', hgL_A'B'⟩)
  let BF := liftF B' (hfactor_in_F B' hB'_mon ⟨A', by rw [hgL_A'B', mul_comm]⟩)
  have hg_AFBF : g = AF * BF := by
    apply Polynomial.map_injective F.val.toRingHom Subtype.val_injective
    rw [Polynomial.map_mul, hliftF_map, hliftF_map]
    exact hgL_A'B'
  rcases hg_irr.isUnit_or_isUnit hg_AFBF with hAF_u | hBF_u
  · left
    have hd0 : AF.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hAF_u
    have hA'_deg : A'.natDegree = 0 := by
      have h1 := congrArg Polynomial.natDegree (hliftF_map A' (hfactor_in_F A' hA'_mon ⟨B', hgL_A'B'⟩))
      rw [Polynomial.natDegree_map_eq_of_injective Subtype.val_injective, hd0] at h1
      exact h1.symm
    have hA_deg : A.natDegree = 0 := by
      have h1 : A'.natDegree = A.natDegree := by
        dsimp only [A']
        rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr (inv_ne_zero hlc_A)) hA_ne,
          Polynomial.natDegree_C, zero_add]
      omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hA_deg]
    exact Polynomial.isUnit_C.mpr (Ne.isUnit fun hc0 => hA_ne (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hA_deg, hc0, map_zero]))
  · right
    have hd0 : BF.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hBF_u
    have hB'_deg : B'.natDegree = 0 := by
      have h1 := congrArg Polynomial.natDegree (hliftF_map B' (hfactor_in_F B' hB'_mon ⟨A', by rw [hgL_A'B', mul_comm]⟩))
      rw [Polynomial.natDegree_map_eq_of_injective Subtype.val_injective, hd0] at h1
      exact h1.symm
    have hB_deg : B.natDegree = 0 := by
      have h1 : B'.natDegree = B.natDegree := by
        dsimp only [B']
        rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr (inv_ne_zero hlc_B)) hB_ne,
          Polynomial.natDegree_C, zero_add]
      omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hB_deg]
    exact Polynomial.isUnit_C.mpr (Ne.isUnit fun hc0 => hB_ne (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hB_deg, hc0, map_zero]))

/-- **Standard `Z`-adic valuation on `LaurentSeries K₀` (`WithZero (Multiplicative ℤ)`):**
`laurentZVal K₀ s = exp(-s.order)` for `s ≠ 0`, and `0` for `s = 0`. -/
noncomputable def laurentZVal (K₀ : Type u) [Field K₀] :
    Valuation (LaurentSeries K₀) (WithZero (Multiplicative ℤ)) where
  toFun s := by classical exact if s = 0 then 0 else WithZero.coe (Multiplicative.ofAdd (-s.order))
  map_zero' := by simp
  map_one' := by
    have h1 : (1 : LaurentSeries K₀).order = 0 := HahnSeries.order_one
    simp only [one_ne_zero, ↓reduceIte, h1, neg_zero]
    rfl
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    · by_cases hy : y = 0
      · simp [hy]
      · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
        simp only [hx, hy, hxy, ↓reduceIte]
        rw [← WithZero.coe_mul, ← ofAdd_add, HahnSeries.order_mul hx hy, neg_add]
  map_add_le_max' x y := by
    by_cases hxy : x + y = 0
    · simp [hxy]
    · by_cases hx : x = 0
      · subst hx; rw [zero_add]; simp
      · by_cases hy : y = 0
        · subst hy; rw [add_zero]; simp
        · simp only [hxy, hx, hy, ↓reduceIte]
          have hmin : min x.orderTop y.orderTop ≤ (x + y).orderTop :=
            HahnSeries.min_orderTop_le_orderTop_add
          rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx,
              ← HahnSeries.order_eq_orderTop_of_ne_zero hy,
              ← HahnSeries.order_eq_orderTop_of_ne_zero hxy] at hmin
          have hord : min x.order y.order ≤ (x + y).order := by
            rcases le_total x.order y.order with hle | hle
            · rw [min_eq_left hle]
              have h1 : min (x.order : WithTop ℤ) (y.order : WithTop ℤ) = (x.order : WithTop ℤ) :=
                min_eq_left (WithTop.coe_le_coe.mpr hle)
              rw [h1] at hmin; exact WithTop.coe_le_coe.mp hmin
            · rw [min_eq_right hle]
              have h1 : min (x.order : WithTop ℤ) (y.order : WithTop ℤ) = (y.order : WithTop ℤ) :=
                min_eq_right (WithTop.coe_le_coe.mpr hle)
              rw [h1] at hmin; exact WithTop.coe_le_coe.mp hmin
          rcases le_total x.order y.order with hle | hle
          · rw [min_eq_left hle] at hord
            refine le_max_of_le_left (WithZero.coe_le_coe.mpr ?_)
            exact Multiplicative.ofAdd_le.mpr (neg_le_neg hord)
          · rw [min_eq_right hle] at hord
            refine le_max_of_le_right (WithZero.coe_le_coe.mpr ?_)
            exact Multiplicative.ofAdd_le.mpr (neg_le_neg hord)

theorem laurentZVal_apply_of_ne {s : LaurentSeries K₀} (hs : s ≠ 0) :
    laurentZVal K₀ s = WithZero.coe (Multiplicative.ofAdd (-s.order)) := by
  classical
  change (if s = 0 then (0 : WithZero (Multiplicative ℤ))
    else WithZero.coe (Multiplicative.ofAdd (-s.order))) = _
  simp only [hs, ↓reduceIte]

theorem laurentZVal_le_one_iff_isPowerSeries (s : LaurentSeries K₀) :
    laurentZVal K₀ s ≤ 1 ↔ IsPowerSeries s := by
  by_cases hs : s = 0
  · subst hs; simp [IsPowerSeries]
  · rw [laurentZVal_apply_of_ne hs]
    have h1 : (1 : WithZero (Multiplicative ℤ)) = WithZero.coe (Multiplicative.ofAdd (0 : ℤ)) := rfl
    rw [h1, WithZero.coe_le_coe, Multiplicative.ofAdd_le, neg_nonpos]
    constructor
    · intro h0 m hm
      exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hm h0)
    · intro hps
      by_contra hneg
      push Not at hneg
      exact hs (HahnSeries.coeff_order_eq_zero.mp (hps s.order hneg))

theorem laurentZVal_lt_one_iff (s : LaurentSeries K₀) :
    laurentZVal K₀ s < 1 ↔ ∀ m : ℤ, m ≤ 0 → s.coeff m = 0 := by
  by_cases hs : s = 0
  · subst hs; simp
  · rw [laurentZVal_apply_of_ne hs]
    have h1 : (1 : WithZero (Multiplicative ℤ)) = WithZero.coe (Multiplicative.ofAdd (0 : ℤ)) := rfl
    rw [h1, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, neg_lt_zero]
    constructor
    · intro hpos m hm
      exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_le_of_lt hm hpos)
    · intro h0
      by_contra hle
      push Not at hle
      exact hs (HahnSeries.coeff_order_eq_zero.mp (h0 s.order hle))

theorem laurentZVal_single (m : ℤ) {c : K₀} (hc : c ≠ 0) :
    laurentZVal K₀ (HahnSeries.single m c) = WithZero.coe (Multiplicative.ofAdd (-m)) := by
  have hne : HahnSeries.single m c ≠ 0 := by
    intro h0
    have h1 := congrArg (fun s : LaurentSeries K₀ => s.coeff m) h0
    simp [hc] at h1
  rw [laurentZVal_apply_of_ne hne, HahnSeries.order_single hc]

/-- Constructive conversion of `s : LaurentSeries K₀` with `IsPowerSeries s` to `PowerSeries K₀`. -/
noncomputable def toPowerSeriesOfIsPS (s : LaurentSeries K₀) : PowerSeries K₀ :=
  PowerSeries.mk fun n => s.coeff (n : ℤ)

theorem ofPowerSeries_toPowerSeriesOfIsPS {s : LaurentSeries K₀} (hs : IsPowerSeries s) :
    HahnSeries.ofPowerSeries ℤ K₀ (toPowerSeriesOfIsPS s) = s := by
  ext m
  cases m with
  | ofNat n =>
    change (HahnSeries.ofPowerSeries ℤ K₀ (toPowerSeriesOfIsPS s)).coeff (n : ℤ) = s.coeff (n : ℤ)
    rw [HahnSeries.ofPowerSeries_apply_coeff, toPowerSeriesOfIsPS, PowerSeries.coeff_mk]
  | negSucc n =>
    rw [hs (Int.negSucc n) (Int.negSucc_lt_zero n)]
    rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support]
    rintro ⟨k, _, hk⟩
    change (k : ℤ) = Int.negSucc n at hk
    omega

theorem isPowerSeries_ofPowerSeries (p : PowerSeries K₀) :
    IsPowerSeries (HahnSeries.ofPowerSeries ℤ K₀ p) := by
  intro m hm
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support]
  rintro ⟨k, _, hk⟩
  change (k : ℤ) = m at hk
  omega

/-- **Lemma 6.2 (Elementary Coprime Hensel Factorization over `PowerSeries K₀`):**
For ANY `P : Polynomial (PowerSeries K₀)` whose mod-`Z` reduction `P₀ = P.map constantCoeff` factors
as `A₀ * B₀` with `A₀.Monic`, `1 ≤ A₀.natDegree`, and `IsCoprime A₀ B₀`, there exist
`A, B : Polynomial (PowerSeries K₀)` lifting `A₀, B₀` with `A.Monic`, `A.natDegree = A₀.natDegree`,
`B.natDegree ≤ P.natDegree - A₀.natDegree`, and `P = A * B`! -/
theorem powerSeries_hensel_coprime_factor
    (P : Polynomial (PowerSeries K₀)) (A₀ B₀ : Polynomial K₀)
    (hfac : P.map (PowerSeries.constantCoeff : PowerSeries K₀ →+* K₀) = A₀ * B₀)
    (hA₀_mon : A₀.Monic) (hA₀_pos : 1 ≤ A₀.natDegree) (hcop : IsCoprime A₀ B₀) :
    ∃ A B : Polynomial (PowerSeries K₀),
      A.Monic ∧ A.natDegree = A₀.natDegree ∧
      B.natDegree ≤ P.natDegree - A₀.natDegree ∧
      A.map (PowerSeries.constantCoeff : PowerSeries K₀ →+* K₀) = A₀ ∧
      B.map (PowerSeries.constantCoeff : PowerSeries K₀ →+* K₀) = B₀ ∧
      P = A * B := by
  classical
  have ⟨U, V, hUV⟩ := hcop
  let D : ℕ := P.natDegree
  let dA : ℕ := A₀.natDegree
  -- `Pk k ∈ K₀[X]` is the polynomial of `Z^k`-coefficients of `P`, of degree `≤ D`!
  let Pk (k : ℕ) : Polynomial K₀ :=
    ∑ j ∈ Finset.range (D + 1), Polynomial.monomial j (PowerSeries.coeff k (P.coeff j))
  have hPk_coeff : ∀ k j : ℕ, (Pk k).coeff j = PowerSeries.coeff k (P.coeff j) := by
    intro k j
    dsimp only [Pk]
    have hsum_c : (∑ m ∈ Finset.range (D + 1),
        Polynomial.monomial m (PowerSeries.coeff k (P.coeff m))).coeff j =
        ∑ m ∈ Finset.range (D + 1),
          (Polynomial.monomial m (PowerSeries.coeff k (P.coeff m))).coeff j :=
      map_sum (Polynomial.lcoeff K₀ j) _ _
    rw [hsum_c]
    by_cases hj : j < D + 1
    · rw [Finset.sum_eq_single j]
      · rw [Polynomial.coeff_monomial_same]
      · intro m _ hmj; simp [Polynomial.coeff_monomial, hmj]
      · intro hm; exact absurd (Finset.mem_range.mpr hj) hm
    · rw [Finset.sum_eq_zero]
      · have hgt : P.natDegree < j := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero]
      · intro m hm; rw [Finset.mem_range] at hm; simp [Polynomial.coeff_monomial, show m ≠ j by omega]
  have hPk_deg : ∀ k : ℕ, (Pk k).natDegree ≤ D := fun k =>
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
      rw [hPk_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hj, map_zero]
  have hP0_eq : Pk 0 = A₀ * B₀ := by
    rw [← hfac]
    refine poly_ext_w11 fun j => ?_
    rw [hPk_coeff, Polynomial.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff]
  have hA₀_ne1 : A₀ ≠ 1 := fun h1 => by rw [h1, Polynomial.natDegree_one] at hA₀_pos; omega
  have hB₀_ne : B₀ ≠ 0 := by
    intro h0
    rw [h0] at hcop
    have hu : IsUnit A₀ := isCoprime_zero_right.mp hcop
    have hd0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  have hdA_le_D : dA ≤ D := by
    have hsum : A₀.natDegree + B₀.natDegree = (Pk 0).natDegree := by
      rw [hP0_eq, Polynomial.natDegree_mul hA₀_mon.ne_zero hB₀_ne]
    have hle := hPk_deg 0
    omega
  have hB₀_deg : B₀.natDegree ≤ D - dA := by
    have hsum : A₀.natDegree + B₀.natDegree = (Pk 0).natDegree := by
      rw [hP0_eq, Polynomial.natDegree_mul hA₀_mon.ne_zero hB₀_ne]
    have hle := hPk_deg 0
    omega
  -- Build a clean non-dependent strong recursion on `List (Polynomial K₀ × Polynomial K₀)` of length `k + 1`!
  let nextStep (hist : List (Polynomial K₀ × Polynomial K₀)) : Polynomial K₀ × Polynomial K₀ :=
    let k := hist.length
    let mid : Polynomial K₀ :=
      ∑ i ∈ (Finset.range k).filter (fun i => 1 ≤ i),
        (hist.getD i (0, 0)).1 * (hist.getD (k - i) (0, 0)).2
    let Rk : Polynomial K₀ := Pk k - mid
    let ak : Polynomial K₀ := (V * Rk) %ₘ A₀
    let Qk : Polynomial K₀ := (V * Rk) /ₘ A₀
    let bk : Polynomial K₀ := U * Rk + Qk * B₀
    (ak, bk)
  let seqList : ℕ → List (Polynomial K₀ × Polynomial K₀) :=
    Nat.rec [(A₀, B₀)] (fun _ prev => prev ++ [nextStep prev])
  have hseq_len : ∀ k : ℕ, (seqList k).length = k + 1 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      change (seqList k ++ [nextStep (seqList k)]).length = k + 2
      simp [ih]
  have hgetD_lt : ∀ (l : List (Polynomial K₀ × Polynomial K₀)) (i : ℕ) (hi : i < l.length),
      l.getD i (0, 0) = l[i] := fun l i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hseq_prefix : ∀ k i : ℕ, i ≤ k → (seqList k).getD i (0, 0) = (seqList i).getD i (0, 0) := by
    intro k
    induction k with
    | zero => intro i hi; have h0 : i = 0 := Nat.eq_zero_of_le_zero hi; subst h0; rfl
    | succ k ih =>
      intro i hi
      by_cases hik : i = k + 1
      · subst hik; rfl
      · have hle : i ≤ k := by omega
        have hlt : i < (seqList k).length := by rw [hseq_len k]; omega
        have hlt2 : i < (seqList k ++ [nextStep (seqList k)]).length := by simp [hseq_len k]; omega
        change (seqList k ++ [nextStep (seqList k)]).getD i (0, 0) = _
        rw [hgetD_lt _ _ hlt2, List.getElem_append_left hlt, ← hgetD_lt _ _ hlt]
        exact ih i hle
  let a (k : ℕ) : Polynomial K₀ := ((seqList k).getD k (0, 0)).1
  let b (k : ℕ) : Polynomial K₀ := ((seqList k).getD k (0, 0)).2
  have ha0 : a 0 = A₀ := rfl
  have hb0 : b 0 = B₀ := rfl
  have hseq_getD : ∀ k i : ℕ, i ≤ k → (seqList k).getD i (0, 0) = (a i, b i) := by
    intro k i hi
    rw [hseq_prefix k i hi]
  -- Prove the 3 invariants simultaneously by strong induction on `k`!
  have hInv : ∀ k : ℕ,
      (k = 0 ∨ (a k = 0 ∨ (a k).natDegree < dA)) ∧
      (b k).natDegree ≤ D - dA ∧
      (∑ i ∈ Finset.range (k + 1), a i * b (k - i)) = Pk k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero =>
        refine ⟨Or.inl rfl, hB₀_deg, ?_⟩
        simp [ha0, hb0, hP0_eq]
      | succ m =>
        have hm_len : (seqList m).length = m + 1 := hseq_len m
        have hab_step : (a (m + 1), b (m + 1)) = nextStep (seqList m) := by
          change (seqList m ++ [nextStep (seqList m)]).getD (m + 1) (0, 0) = nextStep (seqList m)
          rw [hgetD_lt _ _ (by simp [hm_len]), List.getElem_append_right (by omega)]
          simp [hm_len]
        have ha_eq : a (m + 1) = (nextStep (seqList m)).1 := congrArg Prod.fst hab_step
        have hb_eq : b (m + 1) = (nextStep (seqList m)).2 := congrArg Prod.snd hab_step
        let mid : Polynomial K₀ :=
          ∑ i ∈ (Finset.range (m + 1)).filter (fun i => 1 ≤ i), a i * b (m + 1 - i)
        have hmid_eq : (∑ i ∈ (Finset.range (seqList m).length).filter (fun i => 1 ≤ i),
            ((seqList m).getD i (0, 0)).1 * ((seqList m).getD ((seqList m).length - i) (0, 0)).2) = mid := by
          rw [hm_len]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi_lt : i < m + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          have hi_ge : 1 ≤ i := (Finset.mem_filter.mp hi).2
          rw [hseq_getD m i (by omega), hseq_getD m (m + 1 - i) (by omega)]
        let Rk : Polynomial K₀ := Pk (m + 1) - mid
        have ha_val : a (m + 1) = (V * Rk) %ₘ A₀ := by
          rw [ha_eq]; dsimp only [nextStep]; rw [hmid_eq, hm_len]
        have hb_val : b (m + 1) = U * Rk + ((V * Rk) /ₘ A₀) * B₀ := by
          rw [hb_eq]; dsimp only [nextStep]; rw [hmid_eq, hm_len]
        have ha_deg : a (m + 1) = 0 ∨ (a (m + 1)).natDegree < dA := by
          right; rw [ha_val]
          exact Polynomial.natDegree_modByMonic_lt (V * Rk) hA₀_mon hA₀_ne1
        have hbez : a (m + 1) * B₀ + A₀ * b (m + 1) = Rk := by
          rw [ha_val, hb_val]
          have hdiv := Polynomial.modByMonic_add_div (V * Rk) A₀
          calc ((V * Rk) %ₘ A₀) * B₀ + A₀ * (U * Rk + ((V * Rk) /ₘ A₀) * B₀)
              = ((V * Rk) %ₘ A₀ + A₀ * ((V * Rk) /ₘ A₀)) * B₀ + (U * A₀) * Rk := by ring
            _ = (V * Rk) * B₀ + (U * A₀) * Rk := by rw [hdiv]
            _ = (U * A₀ + V * B₀) * Rk := by ring
            _ = Rk := by rw [hUV, one_mul]
        have hsum_eq : (∑ i ∈ Finset.range (m + 2), a i * b (m + 1 - i)) = Pk (m + 1) := by
          rw [Finset.sum_range_succ, Nat.sub_self, hb0]
          rw [Finset.sum_range_succ', Nat.sub_zero, ha0]
          have hshift : (∑ i ∈ Finset.range m, a (i + 1) * b (m + 1 - (i + 1))) = mid := by
            dsimp only [mid]
            refine Finset.sum_nbij (fun i => i + 1) ?_ ?_ ?_ ?_
            · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega
            · intro i₁ _ i₂ _ h; dsimp only at h; omega
            · intro j hj
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
              exact ⟨j - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
            · intro i _; rfl
          rw [hshift]
          calc (mid + A₀ * b (m + 1)) + a (m + 1) * B₀
              = mid + (a (m + 1) * B₀ + A₀ * b (m + 1)) := by ring
            _ = mid + Rk := by rw [hbez]
            _ = Pk (m + 1) := by dsimp only [Rk]; ring
        -- Prove `b (m + 1)` has degree `≤ D - dA` via `A₀ * b (m + 1) = Rk - a (m + 1) * B₀`!
        have hmid_deg : mid.natDegree ≤ D := by
          dsimp only [mid]
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
          have hi_lt : i < m + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          have hi_ge : 1 ≤ i := (Finset.mem_filter.mp hi).2
          have hia := (ih i (by omega)).1
          have hib := (ih (m + 1 - i) (by omega)).2.1
          rcases hia with h0 | ha0_i | ha_lt
          · omega
          · rw [ha0_i, zero_mul, Polynomial.natDegree_zero]; exact Nat.zero_le _
          · calc (a i * b (m + 1 - i)).natDegree
                ≤ (a i).natDegree + (b (m + 1 - i)).natDegree := Polynomial.natDegree_mul_le
              _ ≤ dA + (D - dA) := by omega
              _ ≤ D := by omega
        have hRk_deg : Rk.natDegree ≤ D :=
          (Polynomial.natDegree_sub_le _ _).trans (max_le (hPk_deg (m + 1)) hmid_deg)
        have haB_deg : (a (m + 1) * B₀).natDegree ≤ D := by
          rcases ha_deg with h0 | ha_lt
          · rw [h0, zero_mul, Polynomial.natDegree_zero]; exact Nat.zero_le _
          · calc (a (m + 1) * B₀).natDegree
                ≤ (a (m + 1)).natDegree + B₀.natDegree := Polynomial.natDegree_mul_le
              _ ≤ dA + (D - dA) := by omega
              _ ≤ D := by omega
        have hb_deg : (b (m + 1)).natDegree ≤ D - dA := by
          by_cases hb0' : b (m + 1) = 0
          · rw [hb0', Polynomial.natDegree_zero]; exact Nat.zero_le _
          · have hAb : A₀ * b (m + 1) = Rk - a (m + 1) * B₀ := by
              rw [← hbez]; ring
            have hAb_deg : (A₀ * b (m + 1)).natDegree ≤ D := by
              rw [hAb]; exact (Polynomial.natDegree_sub_le _ _).trans (max_le hRk_deg haB_deg)
            rw [Polynomial.natDegree_mul hA₀_mon.ne_zero hb0'] at hAb_deg
            omega
        exact ⟨Or.inr ha_deg, hb_deg, hsum_eq⟩
  -- Assemble `A, B : Polynomial (PowerSeries K₀)`!
  let A : Polynomial (PowerSeries K₀) :=
    ∑ j ∈ Finset.range (dA + 1), Polynomial.monomial j (PowerSeries.mk fun k => (a k).coeff j)
  let B : Polynomial (PowerSeries K₀) :=
    ∑ j ∈ Finset.range (D - dA + 1), Polynomial.monomial j (PowerSeries.mk fun k => (b k).coeff j)
  have hA_coeff : ∀ j : ℕ, A.coeff j = PowerSeries.mk fun k => (a k).coeff j := by
    intro j
    dsimp only [A]
    have hsum_c : (∑ m ∈ Finset.range (dA + 1),
        Polynomial.monomial m (PowerSeries.mk fun k => (a k).coeff m)).coeff j =
        ∑ m ∈ Finset.range (dA + 1),
          (Polynomial.monomial m (PowerSeries.mk fun k => (a k).coeff m)).coeff j :=
      map_sum (Polynomial.lcoeff (PowerSeries K₀) j) _ _
    rw [hsum_c]
    by_cases hj : j < dA + 1
    · rw [Finset.sum_eq_single j]
      · rw [Polynomial.coeff_monomial_same]
      · intro m _ hmj; simp [Polynomial.coeff_monomial, hmj]
      · intro hm; exact absurd (Finset.mem_range.mpr hj) hm
    · rw [Finset.sum_eq_zero]
      · ext k
        rw [map_zero, PowerSeries.coeff_mk]
        rcases (hInv k).1 with rfl | h0 | hlt
        · rw [ha0, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        · rw [h0, Polynomial.coeff_zero]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      · intro m hm; rw [Finset.mem_range] at hm; simp [Polynomial.coeff_monomial, show m ≠ j by omega]
  have hB_coeff : ∀ j : ℕ, B.coeff j = PowerSeries.mk fun k => (b k).coeff j := by
    intro j
    dsimp only [B]
    have hsum_c : (∑ m ∈ Finset.range (D - dA + 1),
        Polynomial.monomial m (PowerSeries.mk fun k => (b k).coeff m)).coeff j =
        ∑ m ∈ Finset.range (D - dA + 1),
          (Polynomial.monomial m (PowerSeries.mk fun k => (b k).coeff m)).coeff j :=
      map_sum (Polynomial.lcoeff (PowerSeries K₀) j) _ _
    rw [hsum_c]
    by_cases hj : j < D - dA + 1
    · rw [Finset.sum_eq_single j]
      · rw [Polynomial.coeff_monomial_same]
      · intro m _ hmj; simp [Polynomial.coeff_monomial, hmj]
      · intro hm; exact absurd (Finset.mem_range.mpr hj) hm
    · rw [Finset.sum_eq_zero]
      · ext k
        rw [map_zero, PowerSeries.coeff_mk]
        have hle := (hInv k).2.1
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      · intro m hm; rw [Finset.mem_range] at hm; simp [Polynomial.coeff_monomial, show m ≠ j by omega]
  have hA_coeff_dA : A.coeff dA = 1 := by
    rw [hA_coeff]
    ext k
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    cases k with
    | zero =>
      simp only [↓reduceIte, ha0]
      exact hA₀_mon
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rcases (hInv (k + 1)).1 with h0 | h0 | hlt
      · omega
      · rw [h0, Polynomial.coeff_zero]
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
  have hA_deg : A.natDegree = dA := by
    apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
      rw [hA_coeff]
      ext k
      rw [PowerSeries.coeff_mk, map_zero]
      rcases (hInv k).1 with rfl | h0 | hlt
      · rw [ha0, Polynomial.coeff_eq_zero_of_natDegree_lt hj]
      · rw [h0, Polynomial.coeff_zero]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hlt.trans hj)]
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [hA_coeff_dA]; exact one_ne_zero
  have hA_mon : A.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hA_deg, hA_coeff_dA]
  have hB_deg : B.natDegree ≤ D - dA := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [hB_coeff]
    ext k
    rw [PowerSeries.coeff_mk, map_zero]
    have hle := (hInv k).2.1
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hA_red : A.map (PowerSeries.constantCoeff : PowerSeries K₀ →+* K₀) = A₀ := by
    refine poly_ext_w11 fun j => ?_
    rw [Polynomial.coeff_map, hA_coeff, PowerSeries.constantCoeff_mk, ha0]
  have hB_red : B.map (PowerSeries.constantCoeff : PowerSeries K₀ →+* K₀) = B₀ := by
    refine poly_ext_w11 fun j => ?_
    rw [Polynomial.coeff_map, hB_coeff, PowerSeries.constantCoeff_mk, hb0]
  have hP_AB : P = A * B := by
    refine poly_ext_w11 fun m => ?_
    ext k
    rw [Polynomial.coeff_mul, map_sum]
    simp_rw [PowerSeries.coeff_mul, hA_coeff, hB_coeff, PowerSeries.coeff_mk]
    rw [Finset.sum_comm]
    simp_rw [← Polynomial.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (a i * b j).coeff m)]
    change PowerSeries.coeff k (P.coeff m) = ∑ i ∈ Finset.range (k + 1), (Polynomial.lcoeff K₀ m) (a i * b (k - i))
    rw [← map_sum (Polynomial.lcoeff K₀ m), (hInv k).2.2, Polynomial.lcoeff_apply, hPk_coeff]
  exact ⟨A, B, hA_mon, hA_deg, hB_deg, hA_red, hB_red, hP_AB⟩

/-- **Lemma 6.3 (Complete-DVR Henselian Integrality & Reduction Power):**
If `h : Polynomial (LaurentSeries K₀)` is monic and irreducible, `AL : ValuationSubring L` lies
over `ValRing (laurentZVal K₀)` in an extension `L / LaurentSeries K₀`, and `h` has a root `α ∈ AL`:
1. ALL coefficients of `h` lie in `PowerSeries K₀` (`∀ j, IsPowerSeries (h.coeff j)`), AND
2. Its mod-`Z` reduction `(h_ps).map constantCoeff` equals `hbar ^ r` for a monic irreducible
   `hbar : Polynomial K₀` and `1 ≤ r`! -/
theorem laurent_irred_coeffs_powerSeries_and_res_pow
    {L : Type*} [Field L] [Algebra (LaurentSeries K₀) L]
    (AL : ValuationSubring L)
    (hAL : AL.comap (algebraMap (LaurentSeries K₀) L) = ValRing (laurentZVal K₀))
    (h : Polynomial (LaurentSeries K₀)) (hh_mon : h.Monic) (hh_irr : Irreducible h)
    (α : L) (hα_mem : α ∈ AL) (hα_root : Polynomial.aeval α h = 0) :
    (∀ j : ℕ, IsPowerSeries (h.coeff j)) ∧
    ∃ (hbar : Polynomial K₀) (r : ℕ),
      hbar.Monic ∧ Irreducible hbar ∧ 1 ≤ r ∧
      ∀ j : ℕ, (h.coeff j).coeff 0 = (hbar ^ r).coeff j := by
  classical
  have hpos : 0 < h.natDegree := by
    by_contra h0
    have h1 : h = 1 := Polynomial.eq_one_of_monic_natDegree_zero hh_mon (by omega)
    exact hh_irr.not_isUnit (h1 ▸ isUnit_one)
  -- Step 1: Prove `∀ j, IsPowerSeries (h.coeff j)` by contradiction using `powerSeries_hensel_coprime_factor`!
  have hPS : ∀ j : ℕ, IsPowerSeries (h.coeff j) := by
    by_contra hnot
    unfold IsPowerSeries at hnot
    push Not at hnot
    obtain ⟨j_neg, m_neg, hm_neg, hcoeff_neg⟩ := hnot
    have hj_neg_ne : h.coeff j_neg ≠ 0 := fun h0 => hcoeff_neg (by rw [h0, HahnSeries.coeff_zero])
    have hj_neg_ord : (h.coeff j_neg).order < 0 := by
      have hle : (h.coeff j_neg).order ≤ m_neg := by
        have h1 := HahnSeries.orderTop_le_of_coeff_ne_zero hcoeff_neg
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hj_neg_ne] at h1
        exact WithTop.coe_le_coe.mp h1
      omega
    -- Minimum `order` among nonzero coefficients of `h` (strictly `< 0`!)
    let nzIdx : Finset ℕ := h.support
    have hnz_nonempty : nzIdx.Nonempty := ⟨j_neg, Polynomial.mem_support_iff.mpr hj_neg_ne⟩
    let M : ℤ := (nzIdx.image (fun j => (h.coeff j).order)).min' (hnz_nonempty.image _)
    have hM_le : ∀ j ∈ nzIdx, M ≤ (h.coeff j).order := fun j hj =>
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ hj)
    have hM_neg : M < 0 := lt_of_le_of_lt (hM_le j_neg (Polynomial.mem_support_iff.mpr hj_neg_ne)) hj_neg_ord
    have hM_achieved : ∃ j ∈ nzIdx, (h.coeff j).order = M := by
      obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp
        (Finset.min'_mem (nzIdx.image (fun j => (h.coeff j).order)) (hnz_nonempty.image _))
      exact ⟨j, hj, hjeq⟩
    -- Scale `h` by `Z ^ (-M)`: every coeff is now a power series!
    let scale : LaurentSeries K₀ := HahnSeries.single (-M) (1 : K₀)
    have hscale_ne : scale ≠ 0 := by
      intro h0; have h1 := congrArg (fun s : LaurentSeries K₀ => s.coeff (-M)) h0; simp [scale] at h1
    let htilde : Polynomial (LaurentSeries K₀) := Polynomial.C scale * h
    have htilde_PS : ∀ j : ℕ, IsPowerSeries (htilde.coeff j) := by
      intro j
      rw [Polynomial.coeff_C_mul]
      by_cases hj : h.coeff j = 0
      · rw [hj, mul_zero]; intro m _; simp
      · have hord_mul : (scale * h.coeff j).order = -M + (h.coeff j).order := by
          rw [HahnSeries.order_mul hscale_ne hj, HahnSeries.order_single one_ne_zero]
        have hle := hM_le j (Polynomial.mem_support_iff.mpr hj)
        intro m hm
        exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
    let htilde_ps : Polynomial (PowerSeries K₀) :=
      ∑ j ∈ Finset.range (h.natDegree + 1), Polynomial.monomial j (toPowerSeriesOfIsPS (htilde.coeff j))
    have htilde_ps_coeff : ∀ j : ℕ, htilde_ps.coeff j = toPowerSeriesOfIsPS (htilde.coeff j) := by
      intro j
      dsimp only [htilde_ps]
      have hsum_c : (∑ m ∈ Finset.range (h.natDegree + 1),
          Polynomial.monomial m (toPowerSeriesOfIsPS (htilde.coeff m))).coeff j =
          ∑ m ∈ Finset.range (h.natDegree + 1),
            (Polynomial.monomial m (toPowerSeriesOfIsPS (htilde.coeff m))).coeff j :=
        map_sum (Polynomial.lcoeff (PowerSeries K₀) j) _ _
      rw [hsum_c]
      by_cases hj : j < h.natDegree + 1
      · rw [Finset.sum_eq_single j]
        · rw [Polynomial.coeff_monomial_same]
        · intro m _ hmj; simp [Polynomial.coeff_monomial, hmj]
        · intro hm; exact absurd (Finset.mem_range.mpr hj) hm
      · rw [Finset.sum_eq_zero]
        · have h0 : htilde.coeff j = 0 := by
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
          rw [h0]; ext n; simp [toPowerSeriesOfIsPS]
        · intro m hm; rw [Finset.mem_range] at hm; simp [Polynomial.coeff_monomial, show m ≠ j by omega]
    have htilde_ps_map : htilde_ps.map (HahnSeries.ofPowerSeries ℤ K₀) = htilde := by
      refine poly_ext_w11 fun j => ?_
      rw [Polynomial.coeff_map, htilde_ps_coeff, ofPowerSeries_toPowerSeriesOfIsPS (htilde_PS j)]
    let h0 : Polynomial K₀ := htilde_ps.map (PowerSeries.constantCoeff : PowerSeries K₀ →+* K₀)
    have hh0_coeff : ∀ j : ℕ, h0.coeff j = (htilde.coeff j).coeff 0 := fun j => by
      dsimp only [h0]
      rw [Polynomial.coeff_map, htilde_ps_coeff, toPowerSeriesOfIsPS, PowerSeries.constantCoeff_mk]
      rfl
    have hh0_ne : h0 ≠ 0 := by
      obtain ⟨jm, hjm_sup, hjm_ord⟩ := hM_achieved
      intro hzero
      have hc0 : h0.coeff jm = 0 := by rw [hzero, Polynomial.coeff_zero]
      rw [hh0_coeff, Polynomial.coeff_C_mul] at hc0
      have hjm_ne : h.coeff jm ≠ 0 := Polynomial.mem_support_iff.mp hjm_sup
      have hord0 : (scale * h.coeff jm).order = 0 := by
        rw [HahnSeries.order_mul hscale_ne hjm_ne, HahnSeries.order_single one_ne_zero, hjm_ord]; omega
      have hne0 : (scale * h.coeff jm).coeff 0 ≠ 0 := by
        rw [← hord0]; exact mt HahnSeries.coeff_order_eq_zero.mp (mul_ne_zero hscale_ne hjm_ne)
      exact hne0 hc0
    have hh0_deg_lt : h0.natDegree < h.natDegree := by
      have hle : h0.natDegree ≤ h.natDegree :=
        Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
          rw [hh0_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt hj, mul_zero,
            HahnSeries.coeff_zero]
      have hne_top : h0.coeff h.natDegree = 0 := by
        rw [hh0_coeff, Polynomial.coeff_C_mul]
        have hlc : h.coeff h.natDegree = 1 := hh_mon
        rw [hlc, mul_one, HahnSeries.coeff_single_of_ne (by omega)]
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact absurd (by rw [Polynomial.leadingCoeff, heq]; exact hne_top) (Polynomial.leadingCoeff_ne_zero.mpr hh0_ne)
      · exact hlt
    -- Split on `h0.natDegree = 0` vs `1 ≤ h0.natDegree < h.natDegree`!
    by_cases hdeg0 : h0.natDegree = 0
    · -- Case 1: `h0` is a nonzero constant! Impossible since `α ∈ AL` and `htilde(α) = 0`!
      have hc0_ne : h0.coeff 0 ≠ 0 := by
        intro hc0; exact hh0_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hc0, map_zero])
      have hht0_unit : laurentZVal K₀ (htilde.coeff 0) = 1 := by
        have hle1 : laurentZVal K₀ (htilde.coeff 0) ≤ 1 :=
          (laurentZVal_le_one_iff_isPowerSeries _).mpr (htilde_PS 0)
        have hnot_lt : ¬ laurentZVal K₀ (htilde.coeff 0) < 1 := by
          rw [laurentZVal_lt_one_iff]; push Not
          exact ⟨0, le_rfl, by rwa [← hh0_coeff]⟩
        exact le_antisymm hle1 (not_lt.mp hnot_lt)
      have hht_high_lt : ∀ j : ℕ, 1 ≤ j → laurentZVal K₀ (htilde.coeff j) < 1 := by
        intro j hj1
        rw [laurentZVal_lt_one_iff]
        intro m hm
        rcases lt_or_eq_of_le hm with hmlt | rfl
        · exact htilde_PS j m hmlt
        · rw [← hh0_coeff]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      -- Evaluate `htilde` at `α ∈ AL`: constant term has `AL.valuation = 1`, all higher terms `< 1`!
      have hht_eval0 : Polynomial.aeval α htilde = 0 := by
        dsimp only [htilde]; rw [map_mul, hα_root, mul_zero]
      have hsplit : Polynomial.aeval α htilde =
          algebraMap (LaurentSeries K₀) L (htilde.coeff 0) +
          ∑ j ∈ Finset.range h.natDegree,
            algebraMap (LaurentSeries K₀) L (htilde.coeff (j + 1)) * α ^ (j + 1) := by
        have hdeg_ht : htilde.natDegree = h.natDegree := by
          dsimp only [htilde]
          rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hscale_ne) hh_mon.ne_zero,
            Polynomial.natDegree_C, zero_add]
        rw [Polynomial.aeval_eq_sum_range, hdeg_ht, Finset.sum_range_succ']
        simp [Algebra.smul_def, add_comm]
      have hv0_eq1 : AL.valuation (algebraMap (LaurentSeries K₀) L (htilde.coeff 0)) = 1 := by
        have hmem : htilde.coeff 0 ∈ ValRing (laurentZVal K₀) := hht0_unit.le
        have hmem_inv : (htilde.coeff 0)⁻¹ ∈ ValRing (laurentZVal K₀) := by
          change laurentZVal K₀ (htilde.coeff 0)⁻¹ ≤ 1
          rw [map_inv₀, hht0_unit, inv_one]
        have h1 : algebraMap (LaurentSeries K₀) L (htilde.coeff 0) ∈ AL := by
          rw [← hAL] at hmem; exact hmem
        have h2 : (algebraMap (LaurentSeries K₀) L (htilde.coeff 0))⁻¹ ∈ AL := by
          rw [← map_inv₀]; rw [← hAL] at hmem_inv; exact hmem_inv
        have hle1 : AL.valuation (algebraMap (LaurentSeries K₀) L (htilde.coeff 0)) ≤ 1 :=
          (ValuationSubring.valuation_le_one_iff AL _).mpr h1
        have hge1 : 1 ≤ AL.valuation (algebraMap (LaurentSeries K₀) L (htilde.coeff 0)) := by
          have hinv_le : AL.valuation (algebraMap (LaurentSeries K₀) L (htilde.coeff 0))⁻¹ ≤ 1 :=
            (ValuationSubring.valuation_le_one_iff AL _).mpr h2
          rw [map_inv₀] at hinv_le
          have hne0 : AL.valuation (algebraMap (LaurentSeries K₀) L (htilde.coeff 0)) ≠ 0 := by
            rw [Valuation.ne_zero_iff]
            have hne : htilde.coeff 0 ≠ 0 := fun h0 => by
              rw [h0, Valuation.map_zero] at hht0_unit; exact zero_ne_one hht0_unit
            exact (map_ne_zero (algebraMap (LaurentSeries K₀) L)).mpr hne
          exact inv_le_one₀ (zero_lt_iff.mpr hne0) |>.mp hinv_le
        exact le_antisymm hle1 hge1
      have hv_sum_lt1 : AL.valuation (∑ j ∈ Finset.range h.natDegree,
          algebraMap (LaurentSeries K₀) L (htilde.coeff (j + 1)) * α ^ (j + 1)) < 1 := by
        have hsum : ∀ s : Finset ℕ,
            AL.valuation (∑ j ∈ s, algebraMap (LaurentSeries K₀) L (htilde.coeff (j + 1)) * α ^ (j + 1)) < 1 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha]
            refine (AL.valuation.map_add _ _).trans_lt (max_lt ?_ ih)
            rw [Valuation.map_mul, Valuation.map_pow]
            have hα_le1 : AL.valuation α ≤ 1 := (ValuationSubring.valuation_le_one_iff AL α).mpr hα_mem
            have hca_lt1 : AL.valuation (algebraMap (LaurentSeries K₀) L (htilde.coeff (a + 1))) < 1 := by
              have hltZ := hht_high_lt (a + 1) (by omega)
              by_cases hc0 : htilde.coeff (a + 1) = 0
              · rw [hc0, map_zero, Valuation.map_zero]; exact zero_lt_one
              · have hnot_inv : (htilde.coeff (a + 1))⁻¹ ∉ ValRing (laurentZVal K₀) := by
                  change ¬ laurentZVal K₀ (htilde.coeff (a + 1))⁻¹ ≤ 1
                  rw [map_inv₀, not_le]
                  exact one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc0), hltZ⟩
                have hnot_AL : (algebraMap (LaurentSeries K₀) L (htilde.coeff (a + 1)))⁻¹ ∉ AL := by
                  rw [← map_inv₀]; rw [← hAL] at hnot_inv; exact hnot_inv
                have hgt1 : 1 < AL.valuation (algebraMap (LaurentSeries K₀) L (htilde.coeff (a + 1)))⁻¹ :=
                  not_le.mp (fun hle => hnot_AL ((ValuationSubring.valuation_le_one_iff AL _).mp hle))
                rw [map_inv₀] at hgt1
                exact (one_lt_inv_iff₀.mp hgt1).2
            calc AL.valuation (algebraMap (LaurentSeries K₀) L (htilde.coeff (a + 1))) * AL.valuation α ^ (a + 1)
                ≤ AL.valuation (algebraMap (LaurentSeries K₀) L (htilde.coeff (a + 1))) * 1 :=
                  mul_le_mul_of_nonneg_left (pow_le_one' hα_le1 _) zero_le
              _ = AL.valuation (algebraMap (LaurentSeries K₀) L (htilde.coeff (a + 1))) := mul_one _
              _ < 1 := hca_lt1
        exact hsum _
      have hv_eval : AL.valuation (Polynomial.aeval α htilde) = 1 := by
        rw [hsplit, AL.valuation.map_add_of_distinct_val (by rw [hv0_eq1]; exact hv_sum_lt1.ne'),
          max_eq_left (by rw [hv0_eq1]; exact hv_sum_lt1.le), hv0_eq1]
      rw [hht_eval0, Valuation.map_zero] at hv_eval
      exact zero_ne_one hv_eval
    · -- Case 2: `1 ≤ h0.natDegree < h.natDegree`! Apply `powerSeries_hensel_coprime_factor` to `htilde_ps.reverse`!
      let d : ℕ := h.natDegree
      let j₀ : ℕ := h0.natDegree
      have hj0_pos : 1 ≤ j₀ := by omega
      have hht_ps_deg : htilde_ps.natDegree = d := by
        have h1 := congrArg Polynomial.natDegree htilde_ps_map
        rw [Polynomial.natDegree_map_eq_of_injective (by
          intro a b hab; ext k
          have hk := congrArg (fun s : LaurentSeries K₀ => s.coeff (k : ℤ)) hab
          simpa [HahnSeries.ofPowerSeries_apply_coeff] using hk)] at h1
        have h2 : htilde.natDegree = d := by
          dsimp only [htilde]
          rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hscale_ne) hh_mon.ne_zero,
            Polynomial.natDegree_C, zero_add]
        exact h1.trans h2
      let P : Polynomial (PowerSeries K₀) := htilde_ps.reverse
      have hP_coeff : ∀ i : ℕ, P.coeff i = if i ≤ d then htilde_ps.coeff (d - i) else 0 := by
        intro i
        dsimp only [P]
        rw [Polynomial.coeff_reverse, hht_ps_deg]
        split_ifs with hi
        · rw [Polynomial.revAt_le hi]
        · rw [Polynomial.revAt_eq_self_of_lt (by omega)]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hht_ps_deg]; omega)
      -- Reduce `P` mod `Z`: `P.map constantCoeff = X ^ (d - j₀) * Q₀` with `Q₀.coeff 0 = h0.leadingCoeff ≠ 0`!
      let Q₀ : Polynomial K₀ := h0.reverse
      have hQ₀_c0 : Q₀.coeff 0 = h0.leadingCoeff := by
        dsimp only [Q₀]; rw [Polynomial.coeff_reverse, Polynomial.revAt_le (Nat.zero_le _), Nat.sub_zero]; rfl
      have hQ₀_c0_ne : Q₀.coeff 0 ≠ 0 := by rw [hQ₀_c0]; exact Polynomial.leadingCoeff_ne_zero.mpr hh0_ne
      have hP_red : P.map (PowerSeries.constantCoeff : PowerSeries K₀ →+* K₀) = Polynomial.X ^ (d - j₀) * Q₀ := by
        refine poly_ext_w11 fun i => ?_
        rw [Polynomial.coeff_map, hP_coeff, Polynomial.coeff_X_pow_mul']
        by_cases h1 : i ≤ d
        · rw [ite_eq_left_iff.mpr (fun h => absurd h1 h)]
          by_cases h2 : d - j₀ ≤ i
          · rw [ite_eq_left_iff.mpr (fun h => absurd h2 h)]
            have hle : i - (d - j₀) ≤ j₀ := by omega
            dsimp only [Q₀]
            rw [Polynomial.coeff_reverse, Polynomial.revAt_le hle]
            have hsub : j₀ - (i - (d - j₀)) = d - i := by omega
            rw [hsub]
            exact (Polynomial.coeff_map (PowerSeries.constantCoeff : PowerSeries K₀ →+* K₀) (d - i)).symm
          · rw [ite_eq_right_iff.mpr (fun h => absurd h h2)]
            have hgt : j₀ < d - i := by omega
            have hc : h0.coeff (d - i) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
            rw [← Polynomial.coeff_map (PowerSeries.constantCoeff : PowerSeries K₀ →+* K₀) (d - i)]
            exact hc
        · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), map_zero]
          by_cases h2 : d - j₀ ≤ i
          · rw [ite_eq_left_iff.mpr (fun h => absurd h2 h)]
            have hQdeg : Q₀.natDegree ≤ j₀ := h0.reverse_natDegree_le
            exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
          · rw [ite_eq_right_iff.mpr (fun h => absurd h h2)]
      have hcop : IsCoprime (Polynomial.X ^ (d - j₀) : Polynomial K₀) Q₀ := by
        refine IsCoprime.pow_left ?_
        refine ⟨-(Polynomial.C (Q₀.coeff 0)⁻¹ * Q₀.divX), Polynomial.C (Q₀.coeff 0)⁻¹, ?_⟩
        have hdivX : Q₀.divX * Polynomial.X + Polynomial.C (Q₀.coeff 0) = Q₀ :=
          Polynomial.divX_mul_X_add Q₀
        have hsub : Q₀ - Q₀.divX * Polynomial.X = Polynomial.C (Q₀.coeff 0) :=
          sub_eq_of_eq_add' hdivX.symm
        calc -(Polynomial.C (Q₀.coeff 0)⁻¹ * Q₀.divX) * Polynomial.X + Polynomial.C (Q₀.coeff 0)⁻¹ * Q₀
            = Polynomial.C (Q₀.coeff 0)⁻¹ * (Q₀ - Q₀.divX * Polynomial.X) := by ring
          _ = Polynomial.C (Q₀.coeff 0)⁻¹ * Polynomial.C (Q₀.coeff 0) := by rw [hsub]
          _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hQ₀_c0_ne, map_one]
      have hX_mon : (Polynomial.X ^ (d - j₀) : Polynomial K₀).Monic := Polynomial.monic_X_pow (d - j₀)
      have hX_deg : (Polynomial.X ^ (d - j₀) : Polynomial K₀).natDegree = d - j₀ :=
        Polynomial.natDegree_X_pow (d - j₀)
      obtain ⟨A_ps, B_ps, hA_mon, hA_deg, hB_deg, hA_red, hB_red, hP_AB⟩ :=
        powerSeries_hensel_coprime_factor P (Polynomial.X ^ (d - j₀)) Q₀ hP_red hX_mon (by omega) hcop
      -- Reverse `P = A_ps * B_ps` back to a nontrivial factorization of `htilde` (hence `h`)!
      have hB_c0_ne : B_ps.coeff 0 ≠ 0 := by
        intro h0b
        have h1 : Q₀.coeff 0 = 0 := by
          rw [← hB_red, Polynomial.coeff_map, h0b, map_zero]
        exact hQ₀_c0_ne h1
      have hht_c0_ne : htilde_ps.coeff 0 ≠ 0 := by
        intro h0c
        have hhc0 : h.coeff 0 = 0 := by
          have h1 := congrArg (HahnSeries.ofPowerSeries ℤ K₀) h0c
          rw [htilde_ps_coeff, ofPowerSeries_toPowerSeriesOfIsPS (htilde_PS 0),
            Polynomial.coeff_C_mul, map_zero (HahnSeries.ofPowerSeries ℤ K₀)] at h1
          exact (mul_eq_zero.mp h1).resolve_left hscale_ne
        obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hhc0
        rcases hh_irr.isUnit_or_isUnit hq with hX | hqu
        · exact Polynomial.not_isUnit_X hX
        · have hq0 := Polynomial.natDegree_eq_zero_of_isUnit hqu
          have hq_ne : q ≠ 0 := fun h0 => hh_mon.ne_zero (by rw [hq, h0, mul_zero])
          have hdeg1 : h.natDegree = 1 := by rw [hq, Polynomial.natDegree_X_mul hq_ne, hq0]
          omega
      have hP_deg : P.natDegree = d := by
        apply le_antisymm
        · exact hht_ps_deg ▸ htilde_ps.reverse_natDegree_le
        · refine Polynomial.le_natDegree_of_ne_zero ?_
          rw [hP_coeff, ite_eq_left_iff.mpr (fun h => absurd le_rfl h), Nat.sub_self]
          exact hht_c0_ne
      have hA_deg_eq : A_ps.natDegree = d - j₀ := by rw [hA_deg, hX_deg]
      have hB_deg_eq : B_ps.natDegree = j₀ := by
        have hB_ne : B_ps ≠ 0 := fun h0 => hB_c0_ne (by rw [h0, Polynomial.coeff_zero])
        have hsum : A_ps.natDegree + B_ps.natDegree = P.natDegree := by
          rw [hP_AB, Polynomial.natDegree_mul hA_mon.ne_zero hB_ne]
        omega
      have hP_rev : P.reverse = htilde_ps := by
        refine poly_ext_w11 fun i => ?_
        rw [Polynomial.coeff_reverse, hP_deg]
        by_cases hi : i ≤ d
        · rw [Polynomial.revAt_le hi, hP_coeff, ite_eq_left_iff.mpr (fun h => absurd (Nat.sub_le d i) h)]
          congr 1; omega
        · rw [Polynomial.revAt_eq_self_of_lt (by omega), hP_coeff,
            ite_eq_right_iff.mpr (fun h => absurd h hi)]
          exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hht_ps_deg]; omega)).symm
      have hht_fac : htilde_ps = A_ps.reverse * B_ps.reverse := by
        rw [← hP_rev, hP_AB, Polynomial.reverse_mul_of_domain]
      -- Map to `LaurentSeries K₀` and divide by `scale` to get a nontrivial factorization of `h`!
      let F1 : Polynomial (LaurentSeries K₀) :=
        Polynomial.C scale⁻¹ * A_ps.reverse.map (HahnSeries.ofPowerSeries ℤ K₀)
      let F2 : Polynomial (LaurentSeries K₀) :=
        B_ps.reverse.map (HahnSeries.ofPowerSeries ℤ K₀)
      have hh_fac : h = F1 * F2 := by
        have hmap := congrArg (Polynomial.map (HahnSeries.ofPowerSeries ℤ K₀)) hht_fac
        rw [htilde_ps_map, Polynomial.map_mul] at hmap
        dsimp only [F1, F2]
        calc h = Polynomial.C scale⁻¹ * htilde := by
              dsimp only [htilde]; rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hscale_ne, map_one, one_mul]
          _ = Polynomial.C scale⁻¹ * (A_ps.reverse.map (HahnSeries.ofPowerSeries ℤ K₀) * F2) := by rw [hmap]
          _ = F1 * F2 := by ring
      have hF2_deg : F2.natDegree = j₀ := by
        dsimp only [F2]
        rw [Polynomial.natDegree_map_eq_of_injective (by
          intro a b hab; ext k
          have hk := congrArg (fun s : LaurentSeries K₀ => s.coeff (k : ℤ)) hab
          simpa [HahnSeries.ofPowerSeries_apply_coeff] using hk)]
        -- `B_ps.reverse` has degree `B_ps.natDegree = j₀` because `B_ps.coeff 0 ≠ 0`!
        apply le_antisymm
        · exact hB_deg_eq ▸ B_ps.reverse_natDegree_le
        · refine Polynomial.le_natDegree_of_ne_zero ?_
          rw [Polynomial.coeff_reverse, hB_deg_eq, Polynomial.revAt_le le_rfl, Nat.sub_self]
          exact hB_c0_ne
      have hF2_not_unit : ¬ IsUnit F2 := fun hu => by
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
      have hF1_ne : F1 ≠ 0 := fun h0 => hh_mon.ne_zero (by rw [hh_fac, h0, zero_mul])
      have hF2_ne : F2 ≠ 0 := fun h0 => hh_mon.ne_zero (by rw [hh_fac, h0, mul_zero])
      have hF1_deg : F1.natDegree = d - j₀ := by
        have hsum : F1.natDegree + F2.natDegree = h.natDegree := by
          rw [hh_fac, Polynomial.natDegree_mul hF1_ne hF2_ne]
        omega
      have hF1_not_unit : ¬ IsUnit F1 := fun hu => by
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
      rcases hh_irr.isUnit_or_isUnit hh_fac with h1 | h2
      · exact hF1_not_unit h1
      · exact hF2_not_unit h2
  -- Step 2: Lift `h` to `h_ps : Polynomial (PowerSeries K₀)` and show `h_ps mod Z = hbar ^ r`!
  refine ⟨hPS, ?_⟩
  let h_ps : Polynomial (PowerSeries K₀) :=
    ∑ j ∈ Finset.range (h.natDegree + 1), Polynomial.monomial j (toPowerSeriesOfIsPS (h.coeff j))
  have hh_ps_coeff : ∀ j : ℕ, h_ps.coeff j = toPowerSeriesOfIsPS (h.coeff j) := by
    intro j
    dsimp only [h_ps]
    have hsum_c : (∑ m ∈ Finset.range (h.natDegree + 1),
        Polynomial.monomial m (toPowerSeriesOfIsPS (h.coeff m))).coeff j =
        ∑ m ∈ Finset.range (h.natDegree + 1),
          (Polynomial.monomial m (toPowerSeriesOfIsPS (h.coeff m))).coeff j :=
      map_sum (Polynomial.lcoeff (PowerSeries K₀) j) _ _
    rw [hsum_c]
    by_cases hj : j < h.natDegree + 1
    · rw [Finset.sum_eq_single j]
      · rw [Polynomial.coeff_monomial_same]
      · intro m _ hmj; simp [Polynomial.coeff_monomial, hmj]
      · intro hm; exact absurd (Finset.mem_range.mpr hj) hm
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; ext n; simp [toPowerSeriesOfIsPS]
      · intro m hm; rw [Finset.mem_range] at hm; simp [Polynomial.coeff_monomial, show m ≠ j by omega]
  have hh_ps_map : h_ps.map (HahnSeries.ofPowerSeries ℤ K₀) = h := by
    refine poly_ext_w11 fun j => ?_
    rw [Polynomial.coeff_map, hh_ps_coeff, ofPowerSeries_toPowerSeriesOfIsPS (hPS j)]
  let h_red : Polynomial K₀ := h_ps.map (PowerSeries.constantCoeff : PowerSeries K₀ →+* K₀)
  have hh_red_coeff : ∀ j : ℕ, h_red.coeff j = (h.coeff j).coeff 0 := fun j => by
    dsimp only [h_red]
    rw [Polynomial.coeff_map, hh_ps_coeff, toPowerSeriesOfIsPS, PowerSeries.constantCoeff_mk]
    rfl
  have hh_ps_mon : h_ps.Monic := by
    have h1 : h_ps.natDegree = h.natDegree := by
      have hm := congrArg Polynomial.natDegree hh_ps_map
      rw [Polynomial.natDegree_map_eq_of_injective (by
        intro a b hab; ext k
        have hk := congrArg (fun s : LaurentSeries K₀ => s.coeff (k : ℤ)) hab
        simpa [HahnSeries.ofPowerSeries_apply_coeff] using hk)] at hm
      exact hm
    rw [Polynomial.Monic, Polynomial.leadingCoeff, h1, hh_ps_coeff]
    have hlc : h.coeff h.natDegree = 1 := hh_mon
    rw [hlc]; ext k
    rw [toPowerSeriesOfIsPS, PowerSeries.coeff_mk, PowerSeries.coeff_one, HahnSeries.coeff_one]
    cases k with
    | zero => simp
    | succ k => simp; omega
  have hh_red_mon : h_red.Monic := hh_ps_mon.map (PowerSeries.constantCoeff : PowerSeries K₀ →+* K₀)
  have hh_red_deg : h_red.natDegree = h.natDegree := by
    have h1 : h_ps.natDegree = h.natDegree := by
      have hm := congrArg Polynomial.natDegree hh_ps_map
      rw [Polynomial.natDegree_map_eq_of_injective (by
        intro a b hab; ext k
        have hk := congrArg (fun s : LaurentSeries K₀ => s.coeff (k : ℤ)) hab
        simpa [HahnSeries.ofPowerSeries_apply_coeff] using hk)] at hm
      exact hm
    rw [hh_ps_mon.natDegree_map, h1]
  -- Factor `h_red` into monic irreducible factors over `K₀`!
  obtain ⟨qs, hqs_prop, hqs_prod⟩ := exists_monic_irreducible_factors_poly h_red hh_red_mon.ne_zero
  rw [hh_red_mon, map_one, one_mul] at hqs_prod
  have hqs_ne : qs ≠ [] := by
    intro hnil
    rw [hnil, List.prod_nil] at hqs_prod
    have h0 := congrArg Polynomial.natDegree hqs_prod
    rw [hh_red_deg, Polynomial.natDegree_one] at h0
    omega
  cases hqs_eq : qs with
  | nil => exact absurd hqs_eq hqs_ne
  | cons hbar tail =>
    have hhbar_mon : hbar.Monic := (hqs_prop hbar (by rw [hqs_eq]; exact List.mem_cons_self)).1
    have hhbar_irr : Irreducible hbar := (hqs_prop hbar (by rw [hqs_eq]; exact List.mem_cons_self)).2
    -- Prove EVERY `q ∈ qs` equals `hbar` (otherwise Hensel splits `h_ps`, contradicting `Irreducible h`!)
    have hall_eq : ∀ q ∈ qs, q = hbar := by
      intro q hq_mem
      by_contra hq_ne
      -- Partition `qs` into factors `= hbar` (`qs₁`) and factors `≠ hbar` (`qs₂`)!
      let qs₁ := qs.filter (fun u => decide (u = hbar))
      let qs₂ := qs.filter (fun u => decide (u ≠ hbar))
      have hprod_split : h_red = qs₁.prod * qs₂.prod := by
        have hpart : ∀ l : List (Polynomial K₀),
            l.prod = (l.filter (fun u => decide (u = hbar))).prod *
              (l.filter (fun u => decide (u ≠ hbar))).prod := by
          intro l
          induction l with
          | nil => simp
          | cons a t ih =>
            by_cases ha : a = hbar
            · simp only [List.filter_cons, decide_eq_true ha, decide_eq_false (not_not.mpr ha),
                ↓reduceIte, Bool.false_eq_true, List.prod_cons, ih]; ring
            · simp only [List.filter_cons, decide_eq_false ha, decide_eq_true ha,
                Bool.false_eq_true, ↓reduceIte, List.prod_cons, ih]; ring
        rw [hqs_prod]; exact hpart qs
      have hqs₁_mon : qs₁.prod.Monic := by
        have hlm : ∀ l : List (Polynomial K₀), (∀ u ∈ l, u.Monic) → l.prod.Monic := by
          intro l; induction l with
          | nil => intro _; exact Polynomial.monic_one
          | cons a t ih =>
            intro h; rw [List.prod_cons]
            exact (h a List.mem_cons_self).mul (ih fun u hu => h u (List.mem_cons_of_mem a hu))
        exact hlm qs₁ fun u hu => (hqs_prop u (List.mem_of_mem_filter hu)).1
      have hhbar_mem_qs₁ : hbar ∈ qs₁ :=
        List.mem_filter.mpr ⟨by rw [hqs_eq]; exact List.mem_cons_self, decide_eq_true rfl⟩
      have hq_mem_qs₂ : q ∈ qs₂ := List.mem_filter.mpr ⟨hq_mem, decide_eq_true hq_ne⟩
      have hqs₁_pos : 1 ≤ qs₁.prod.natDegree := by
        have hdeg_hbar : 1 ≤ hbar.natDegree := by
          by_contra h0
          have h1 : hbar = 1 := Polynomial.eq_one_of_monic_natDegree_zero hhbar_mon (by omega)
          exact hhbar_irr.not_isUnit (h1 ▸ isUnit_one)
        obtain ⟨w, hw⟩ := List.dvd_prod hhbar_mem_qs₁
        have hw_ne : w ≠ 0 := fun h0 => hqs₁_mon.ne_zero (by rw [hw, h0, mul_zero])
        rw [hw, Polynomial.natDegree_mul hhbar_mon.ne_zero hw_ne]; omega
      have hqs₂_mon : qs₂.prod.Monic := by
        have hlm : ∀ l : List (Polynomial K₀), (∀ u ∈ l, u.Monic) → l.prod.Monic := by
          intro l; induction l with
          | nil => intro _; exact Polynomial.monic_one
          | cons a t ih =>
            intro h; rw [List.prod_cons]
            exact (h a List.mem_cons_self).mul (ih fun u hu => h u (List.mem_cons_of_mem a hu))
        exact hlm qs₂ fun u hu => (hqs_prop u (List.mem_of_mem_filter hu)).1
      have hqs₂_pos : 1 ≤ qs₂.prod.natDegree := by
        have hq_mon := (hqs_prop q hq_mem).1
        have hq_irr := (hqs_prop q hq_mem).2
        have hdeg_q : 1 ≤ q.natDegree := by
          by_contra h0
          have h1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_mon (by omega)
          exact hq_irr.not_isUnit (h1 ▸ isUnit_one)
        obtain ⟨w, hw⟩ := List.dvd_prod hq_mem_qs₂
        have hw_ne : w ≠ 0 := fun h0 => hqs₂_mon.ne_zero (by rw [hw, h0, mul_zero])
        rw [hw, Polynomial.natDegree_mul hq_mon.ne_zero hw_ne]; omega
      -- Every `u ∈ qs₁` is `= hbar` and every `v ∈ qs₂` is monic irreducible `≠ hbar`, hence coprime!
      have hcop_12 : IsCoprime qs₁.prod qs₂.prod := by
        have hcop_u : ∀ v ∈ qs₂, IsCoprime hbar v := by
          intro v hv
          have hv_mem := List.mem_of_mem_filter hv
          have hv_ne : v ≠ hbar := of_decide_eq_true (List.mem_filter.mp hv).2
          have hv_mon := (hqs_prop v hv_mem).1
          have hv_irr := (hqs_prop v hv_mem).2
          let d := EuclideanDomain.gcd hbar v
          have hd_h : d ∣ hbar := EuclideanDomain.gcd_dvd_left hbar v
          have hd_v : d ∣ v := EuclideanDomain.gcd_dvd_right hbar v
          obtain ⟨w₁, hw₁⟩ := hd_h
          rcases hhbar_irr.isUnit_or_isUnit hw₁ with hd_u | hw₁_u
          · obtain ⟨u, hu⟩ := hd_u
            refine ⟨(u⁻¹ : (Polynomial K₀)ˣ) * EuclideanDomain.gcdA hbar v,
              (u⁻¹ : (Polynomial K₀)ˣ) * EuclideanDomain.gcdB hbar v, ?_⟩
            have hbez := EuclideanDomain.gcd_eq_gcd_ab hbar v
            calc (u⁻¹ : (Polynomial K₀)ˣ) * EuclideanDomain.gcdA hbar v * hbar +
                  (u⁻¹ : (Polynomial K₀)ˣ) * EuclideanDomain.gcdB hbar v * v
                = (u⁻¹ : (Polynomial K₀)ˣ) * (hbar * EuclideanDomain.gcdA hbar v +
                    v * EuclideanDomain.gcdB hbar v) := by ring
              _ = (u⁻¹ : (Polynomial K₀)ˣ) * d := by rw [← hbez]
              _ = (u⁻¹ : (Polynomial K₀)ˣ) * u := by rw [hu]
              _ = 1 := Units.inv_mul u
          · have hd_assoc : Associated d hbar := ⟨hw₁_u.unit, hw₁.symm⟩
            have hh_dvd_v : hbar ∣ v := hd_assoc.symm.dvd.trans hd_v
            obtain ⟨w₂, hw₂⟩ := hh_dvd_v
            have hw₂_u : IsUnit w₂ := (hv_irr.isUnit_or_isUnit hw₂).resolve_left hhbar_irr.not_isUnit
            have hv_assoc : Associated hbar v := ⟨hw₂_u.unit, hw₂.symm⟩
            exact absurd (Polynomial.eq_of_monic_of_associated hv_mon hhbar_mon hv_assoc.symm) hv_ne
        have hcop_list_right : ∀ l : List (Polynomial K₀), (∀ v ∈ l, IsCoprime hbar v) →
            IsCoprime hbar l.prod := by
          intro l; induction l with
          | nil => intro _; exact isCoprime_one_right
          | cons v t ih =>
            intro hv; rw [List.prod_cons]
            exact (hv v List.mem_cons_self).mul_right (ih fun u hu => hv u (List.mem_cons_of_mem v hu))
        have hcop_list_left : ∀ l : List (Polynomial K₀), (∀ u ∈ l, u = hbar) →
            IsCoprime l.prod qs₂.prod := by
          intro l; induction l with
          | nil => intro _; exact isCoprime_one_left
          | cons u t ih =>
            intro hu; rw [List.prod_cons, hu u List.mem_cons_self]
            exact (hcop_list_right qs₂ hcop_u).mul_left (ih fun w hw => hu w (List.mem_cons_of_mem u hw))
        exact hcop_list_left qs₁ fun u hu => of_decide_eq_true (List.mem_filter.mp hu).2
      obtain ⟨A_ps, B_ps, hA_mon, hA_deg, _, _, hB_red, hAB⟩ :=
        powerSeries_hensel_coprime_factor h_ps qs₁.prod qs₂.prod hprod_split hqs₁_mon hqs₁_pos hcop_12
      have hfac_h : h = A_ps.map (HahnSeries.ofPowerSeries ℤ K₀) * B_ps.map (HahnSeries.ofPowerSeries ℤ K₀) := by
        rw [← Polynomial.map_mul, ← hAB, hh_ps_map]
      have hA_nu : ¬ IsUnit (A_ps.map (HahnSeries.ofPowerSeries ℤ K₀)) := fun hu => by
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        rw [hA_mon.natDegree_map, hA_deg] at h0; omega
      have hB_nu : ¬ IsUnit (B_ps.map (HahnSeries.ofPowerSeries ℤ K₀)) := fun hu => by
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        have hB_deg_ge : qs₂.prod.natDegree ≤ B_ps.natDegree := by
          rw [← hB_red]; exact Polynomial.natDegree_map_le
        have hB_deg_eq : (B_ps.map (HahnSeries.ofPowerSeries ℤ K₀)).natDegree = B_ps.natDegree :=
          Polynomial.natDegree_map_eq_of_injective (by
            intro a b hab; ext k
            have hk := congrArg (fun s : LaurentSeries K₀ => s.coeff (k : ℤ)) hab
            simpa [HahnSeries.ofPowerSeries_apply_coeff] using hk) B_ps
        omega
      rcases hh_irr.isUnit_or_isUnit hfac_h with h1 | h2
      · exact hA_nu h1
      · exact hB_nu h2
    have hprod_pow : qs.prod = hbar ^ qs.length := by
      have hgen_pow : ∀ l : List (Polynomial K₀), (∀ q ∈ l, q = hbar) → l.prod = hbar ^ l.length := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a t ih =>
          intro h
          rw [List.prod_cons, List.length_cons, pow_succ', h a List.mem_cons_self,
            ih fun q hq => h q (List.mem_cons_of_mem a hq)]
      exact hgen_pow qs hall_eq
    refine ⟨hbar, qs.length, hhbar_mon, hhbar_irr, by rw [hqs_eq]; simp, fun j => ?_⟩
    rw [← hh_red_coeff, hqs_prod, hprod_pow]

/-! ### Section 6B: Discrete Uniformizer, `f = 1` Defectlessness & Newton Roots, Tame Base-Change, and `F_irred_factor_caseA_or_caseB` -/

/-- Valuation transfer for `AL` lying over `ValRing (laurentZVal K₀)`:
`AL.valuation (algebraMap _ L s) = (AL.valuation (algebraMap _ L πL)) ^ s.order` for every `s ≠ 0`! -/
private theorem lyingOver_laurentZVal_props
    {L : Type*} [Field L] [Algebra (LaurentSeries K₀) L]
    (AL : ValuationSubring L)
    (hAL : AL.comap (algebraMap (LaurentSeries K₀) L) = ValRing (laurentZVal K₀)) :
    (∀ s : LaurentSeries K₀, AL.valuation (algebraMap (LaurentSeries K₀) L s) ≤ 1 ↔ laurentZVal K₀ s ≤ 1) ∧
    (∀ s : LaurentSeries K₀, AL.valuation (algebraMap (LaurentSeries K₀) L s) < 1 ↔ laurentZVal K₀ s < 1) ∧
    (∀ s : LaurentSeries K₀, s ≠ 0 →
      AL.valuation (algebraMap (LaurentSeries K₀) L s) =
        (AL.valuation (algebraMap (LaurentSeries K₀) L (laurentPi K₀))) ^ s.order) := by
  have hle1 : ∀ s : LaurentSeries K₀,
      AL.valuation (algebraMap (LaurentSeries K₀) L s) ≤ 1 ↔ laurentZVal K₀ s ≤ 1 := fun s => by
    rw [ValuationSubring.valuation_le_one_iff]
    change s ∈ AL.comap (algebraMap (LaurentSeries K₀) L) ↔ s ∈ ValRing (laurentZVal K₀)
    rw [hAL]
  have hlt1 : ∀ s : LaurentSeries K₀,
      AL.valuation (algebraMap (LaurentSeries K₀) L s) < 1 ↔ laurentZVal K₀ s < 1 := fun s => by
    by_cases hs : s = 0
    · subst hs; simp
    · have hιs : algebraMap (LaurentSeries K₀) L s ≠ 0 :=
        (map_ne_zero (algebraMap (LaurentSeries K₀) L)).mpr hs
      have h1 : AL.valuation (algebraMap (LaurentSeries K₀) L s) < 1 ↔
          ¬ AL.valuation (algebraMap (LaurentSeries K₀) L s⁻¹) ≤ 1 := by
        rw [map_inv₀, map_inv₀, not_le]
        exact (one_lt_inv_iff₀.trans (and_iff_right (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hιs)))).symm
      have h2 : laurentZVal K₀ s < 1 ↔ ¬ laurentZVal K₀ s⁻¹ ≤ 1 := by
        rw [map_inv₀, not_le]
        exact (one_lt_inv_iff₀.trans (and_iff_right (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hs)))).symm
      rw [h1, h2, hle1]
  refine ⟨hle1, hlt1, fun s hs => ?_⟩
  have hpi_ne : laurentPi K₀ ≠ 0 := by
    intro h0; have h1 := congrArg (fun t : LaurentSeries K₀ => t.coeff 1) h0; simp [laurentPi] at h1
  let u : LaurentSeries K₀ := s * (laurentPi K₀) ^ (-s.order)
  have hpi_val : laurentZVal K₀ (laurentPi K₀) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) :=
    laurentZVal_single 1 one_ne_zero
  have hu_val : laurentZVal K₀ u = 1 := by
    dsimp only [u]
    rw [Valuation.map_mul, map_zpow₀, laurentZVal_apply_of_ne hs, hpi_val]
    have h1 : (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ (-s.order) =
        WithZero.coe (Multiplicative.ofAdd s.order) := by
      rw [← WithZero.coe_zpow, ← ofAdd_zsmul]
      congr 2; simp
    rw [h1, ← WithZero.coe_mul, ← ofAdd_add, neg_add_cancel]; rfl
  have hu_L : AL.valuation (algebraMap (LaurentSeries K₀) L u) = 1 := by
    have h1 : AL.valuation (algebraMap (LaurentSeries K₀) L u) ≤ 1 := (hle1 u).mpr hu_val.le
    have h2 : ¬ AL.valuation (algebraMap (LaurentSeries K₀) L u) < 1 := by
      rw [hlt1]; rw [hu_val]; exact lt_irrefl 1
    exact le_antisymm h1 (not_lt.mp h2)
  have hs_eq : s = u * (laurentPi K₀) ^ s.order := by
    dsimp only [u]; rw [mul_assoc, ← zpow_add₀ hpi_ne, neg_add_cancel, zpow_zero, mul_one]
  conv_lhs => rw [hs_eq]
  rw [map_mul, map_zpow₀, Valuation.map_mul, hu_L, one_mul, map_zpow₀]

/-- **Lemma 6.4 (Discrete Value Group & Uniformizer of Any Finite Extension of `K₀((Z))`):**
For ANY finite extension `L / LaurentSeries K₀` and valuation subring `AL` lying over `K₀[[Z]]`,
the value group of `AL` is discrete (`≅ ℤ`) generated by a uniformizer `πL_ext` with
`1 ≤ e ≤ [L : K₀((Z))]` and `AL.valuation πL_ext ^ e = AL.valuation Z`! -/
theorem laurent_finite_ext_discrete_uniformizer
    {L : Type*} [Field L] [Algebra (LaurentSeries K₀) L] [Module.Finite (LaurentSeries K₀) L]
    (AL : ValuationSubring L)
    (hAL : AL.comap (algebraMap (LaurentSeries K₀) L) = ValRing (laurentZVal K₀)) :
    ∃ (e : ℕ) (πL_ext : L),
      1 ≤ e ∧ e ≤ Module.finrank (LaurentSeries K₀) L ∧
      πL_ext ≠ 0 ∧ AL.valuation πL_ext < 1 ∧
      AL.valuation πL_ext ^ e = AL.valuation (algebraMap (LaurentSeries K₀) L (laurentPi K₀)) ∧
      (∀ x : L, x ≠ 0 → ∃ m : ℤ, AL.valuation x = (AL.valuation πL_ext) ^ m) ∧
      (∀ x : L, AL.valuation x < 1 ↔ AL.valuation x ≤ AL.valuation πL_ext) := by
  classical
  obtain ⟨_, hlt1, hval_base⟩ := lyingOver_laurentZVal_props AL hAL
  let vL := AL.valuation
  let vZ := vL (algebraMap (LaurentSeries K₀) L (laurentPi K₀))
  have hpi_ne : laurentPi K₀ ≠ 0 := by
    intro h0; have h1 := congrArg (fun t : LaurentSeries K₀ => t.coeff 1) h0; simp [laurentPi] at h1
  have hvZ_ne : vZ ≠ 0 := (Valuation.ne_zero_iff vL).mpr ((_root_.map_ne_zero _).mpr hpi_ne)
  have hvZ_lt1 : vZ < 1 := (hlt1 (laurentPi K₀)).mpr (by
    rw [laurentPi, laurentZVal_single 1 one_ne_zero]
    exact WithZero.coe_lt_coe.mpr (Multiplicative.ofAdd_lt.mpr (by omega)))
  have hvZ_pos : 0 < vZ := zero_lt_iff.mpr hvZ_ne
  -- Key helper: `vZ ^ a < vZ ^ b ↔ b < a` and `vZ ^ a = vZ ^ b → a = b`!
  have hvZ_zpow_lt : ∀ {a b : ℤ}, b < a → vZ ^ a < vZ ^ b := by
    intro a b hba
    have hinv : 1 < vZ⁻¹ := one_lt_inv_iff₀.mpr ⟨hvZ_pos, hvZ_lt1⟩
    have h1 : (vZ⁻¹) ^ (-a) < (vZ⁻¹) ^ (-b) := zpow_lt_zpow_right₀ hinv (by omega)
    simpa [inv_zpow] using h1
  have hvZ_zpow_inj : ∀ {a b : ℤ}, vZ ^ a = vZ ^ b → a = b := by
    intro a b hab
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact absurd hab.symm (hvZ_zpow_lt hlt).ne
    · exact heq
    · exact absurd hab (hvZ_zpow_lt hgt).ne
  -- Step 1: Any `s`-tuple of nonzero elements in distinct `⟨vZ⟩`-cosets is `K₀((Z))`-linearly independent!
  have hcoset_linind : ∀ (s : ℕ) (y : Fin s → L),
      (∀ i, y i ≠ 0) →
      (∀ i j : Fin s, i ≠ j → ∀ m : ℤ, vL (y i) ≠ vL (y j) * vZ ^ m) →
      LinearIndependent (LaurentSeries K₀) y := by
    intro s y hy_ne hcoset
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hnot
    push Not at hnot
    let S : Finset (Fin s) := Finset.univ.filter (fun i => c i ≠ 0)
    have hS_ne : S.Nonempty := by
      obtain ⟨i, hi⟩ := hnot
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := Finset.exists_max_image S (fun i => vL (c i • y i)) hS_ne
    have hci0_ne : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
    have hstrict : ∀ j ∈ S.erase i₀, vL (c j • y j) < vL (c i₀ • y i₀) := by
      intro j hj
      obtain ⟨hne, hjS⟩ := Finset.mem_erase.mp hj
      have hcj_ne : c j ≠ 0 := (Finset.mem_filter.mp hjS).2
      refine lt_of_le_of_ne (hi₀_max j hjS) fun heq => ?_
      rw [Algebra.smul_def, Algebra.smul_def, Valuation.map_mul, Valuation.map_mul,
        hval_base (c j) hcj_ne, hval_base (c i₀) hci0_ne] at heq
      have hcos : vL (y j) = vL (y i₀) * vZ ^ ((c i₀).order - (c j).order) := by
        have hmul := congrArg (· * vZ ^ (-(c j).order)) heq
        have hL : vZ ^ (c j).order * vL (y j) * vZ ^ (-(c j).order) = vL (y j) := by
          rw [mul_right_comm, ← zpow_add₀ hvZ_ne, add_neg_cancel, zpow_zero, one_mul]
        have hR : vZ ^ (c i₀).order * vL (y i₀) * vZ ^ (-(c j).order) =
            vL (y i₀) * vZ ^ ((c i₀).order - (c j).order) := by
          rw [mul_right_comm, ← zpow_add₀ hvZ_ne, mul_comm, sub_eq_add_neg]
        rw [hL, hR] at hmul; exact hmul
      exact hcoset j i₀ hne ((c i₀).order - (c j).order) hcos
    have hsum_lt : vL (∑ j ∈ S.erase i₀, c j • y j) < vL (c i₀ • y i₀) := by
      have hpos0 : 0 < vL (c i₀ • y i₀) := by
        rw [Algebra.smul_def]
        exact zero_lt_iff.mpr ((Valuation.ne_zero_iff vL).mpr
          (mul_ne_zero ((_root_.map_ne_zero _).mpr hci0_ne) (hy_ne i₀)))
      have hgen : ∀ T : Finset (Fin s), (∀ j ∈ T, vL (c j • y j) < vL (c i₀ • y i₀)) →
          vL (∑ j ∈ T, c j • y j) < vL (c i₀ • y i₀) := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simpa using hpos0
        | insert a t ha ih =>
          intro hT
          rw [Finset.sum_insert ha]
          exact (vL.map_add _ _).trans_lt (max_lt (hT a (Finset.mem_insert_self a t))
            (ih fun j hj => hT j (Finset.mem_insert_of_mem hj)))
      exact hgen _ hstrict
    have hS_sum : ∑ i : Fin s, c i • y i = c i₀ • y i₀ + ∑ j ∈ S.erase i₀, c j • y j := by
      have h1 : ∑ i : Fin s, c i • y i = ∑ i ∈ S, c i • y i := by
        refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_).symm
        have hc0 : c i = 0 := by
          by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        rw [hc0, zero_smul]
      rw [h1, ← Finset.add_sum_erase S (fun i => c i • y i) hi₀_mem]
    have hv_sum : vL (∑ i : Fin s, c i • y i) = vL (c i₀ • y i₀) := by
      rw [hS_sum, vL.map_add_of_distinct_val hsum_lt.ne', max_eq_left hsum_lt.le]
    rw [hc, Valuation.map_zero] at hv_sum
    have hne0 : vL (c i₀ • y i₀) ≠ 0 := by
      rw [Algebra.smul_def]
      exact (Valuation.ne_zero_iff vL).mpr (mul_ne_zero ((_root_.map_ne_zero _).mpr hci0_ne) (hy_ne i₀))
    exact hne0 hv_sum.symm
  let d : ℕ := Module.finrank (LaurentSeries K₀) L
  have hcoset_le_d : ∀ (s : ℕ) (y : Fin s → L),
      (∀ i, y i ≠ 0) →
      (∀ i j : Fin s, i ≠ j → ∀ m : ℤ, vL (y i) ≠ vL (y j) * vZ ^ m) → s ≤ d := fun s y h1 h2 => by
    have hli := hcoset_linind s y h1 h2
    simpa [Fintype.card_fin] using hli.fintype_card_le_finrank
  -- Step 2: Take maximal number `k_max` of distinct `⟨vZ⟩`-cosets (`1 ≤ k_max ≤ d`)!
  let HasCosets (s : ℕ) : Prop :=
    ∃ y : Fin s → L, (∀ i, y i ≠ 0) ∧
      ∀ i j : Fin s, i ≠ j → ∀ m : ℤ, vL (y i) ≠ vL (y j) * vZ ^ m
  have h1_coset : HasCosets 1 := ⟨fun _ => 1, fun _ => one_ne_zero, fun i j hne =>
    absurd (Subsingleton.elim i j) hne⟩
  have hmax_exists : ∃ k : ℕ, HasCosets k ∧ ∀ s : ℕ, HasCosets s → s ≤ k := by
    let S : Finset ℕ := (Finset.range (d + 1)).filter HasCosets
    have h1d : 1 ≤ d := hcoset_le_d 1 (fun _ => 1) (fun _ => one_ne_zero)
      (fun i j h => absurd (Subsingleton.elim i j) h)
    have hS_ne : S.Nonempty := ⟨1, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), h1_coset⟩⟩
    let k := S.max' hS_ne
    have hk_mem : k ∈ S := Finset.max'_mem S hS_ne
    refine ⟨k, (Finset.mem_filter.mp hk_mem).2, fun s hs => ?_⟩
    obtain ⟨y, hy1, hy2⟩ := hs
    have hle_d : s ≤ d := hcoset_le_d s y hy1 hy2
    exact Finset.le_max' S s (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨y, hy1, hy2⟩⟩)
  obtain ⟨k_max, ⟨y_rep, hy_ne, hy_cos⟩, hk_max⟩ := hmax_exists
  have hk_pos : 1 ≤ k_max := hk_max 1 h1_coset
  have hcover : ∀ x : L, x ≠ 0 → ∃ (i : Fin k_max) (m : ℤ), vL x = vL (y_rep i) * vZ ^ m := by
    intro x hx
    by_contra hnot
    push Not at hnot
    let y' : Fin (k_max + 1) → L := Fin.cons x y_rep
    have hy'_cos : HasCosets (k_max + 1) := by
      refine ⟨y', fun i => Fin.cases hx hy_ne i, fun i j => ?_⟩
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases (fun h => absurd rfl h) (fun j' _ m => hnot j' m) j
      · refine Fin.cases (fun _ m heq => ?_)
          (fun j' hne' m => hy_cos i' j' (fun h => hne' (congrArg Fin.succ h)) m) j
        have heq' : vL x = vL (y_rep i') * vZ ^ (-m) := by
          have h1 := congrArg (· * vZ ^ (-m)) heq
          rw [mul_assoc, ← zpow_add₀ hvZ_ne, add_neg_cancel, zpow_zero, mul_one] at h1
          exact h1.symm
        exact hnot i' (-m) heq'
    have hle := hk_max (k_max + 1) hy'_cos
    omega
  -- Step 3: Pigeonhole on `1, x, ..., x ^ k_max` shows `vL (x ^ k_max!) ∈ ⟨vZ⟩` for EVERY `x ≠ 0`!
  let K : ℕ := k_max.factorial
  have hK_pos : 0 < K := Nat.factorial_pos k_max
  have hpowK_in_Z : ∀ x : L, x ≠ 0 → ∃ m : ℤ, vL x ^ K = vZ ^ m := by
    intro x hx
    have hcls : ∀ j : Fin (k_max + 1), ∃ (i : Fin k_max) (m : ℤ), vL (x ^ (j : ℕ)) = vL (y_rep i) * vZ ^ m :=
      fun j => hcover (x ^ (j : ℕ)) (pow_ne_zero _ hx)
    choose idx mm hmm using hcls
    have hnot_inj : ¬ Function.Injective idx := fun hinj => by
      have hcard := Fintype.card_le_of_injective idx hinj
      simp only [Fintype.card_fin] at hcard; omega
    obtain ⟨j₁, j₂, hij, hj_ne⟩ : ∃ j₁ j₂ : Fin (k_max + 1), idx j₁ = idx j₂ ∧ j₁ ≠ j₂ := by
      unfold Function.Injective at hnot_inj; push Not at hnot_inj; exact hnot_inj
    -- WLOG `j₁ < j₂`!
    have hlt_pair : ∃ a b : Fin (k_max + 1), (a : ℕ) < (b : ℕ) ∧ idx a = idx b := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj_ne) with hlt | hgt
      · exact ⟨j₁, j₂, hlt, hij⟩
      · exact ⟨j₂, j₁, hgt, hij.symm⟩
    obtain ⟨a, b, hab, hiab⟩ := hlt_pair
    let r : ℕ := (b : ℕ) - (a : ℕ)
    have hr_pos : 1 ≤ r := by omega
    have hr_le : r ≤ k_max := by omega
    have hr_dvd_K : r ∣ K := Nat.dvd_factorial hr_pos hr_le
    have hvr : vL x ^ r = vZ ^ (mm b - mm a) := by
      have hb_eq := hmm b
      have ha_eq := hmm a
      rw [← hiab] at hb_eq
      rw [Valuation.map_pow] at ha_eq hb_eq
      have hpow_split : vL x ^ (b : ℕ) = vL x ^ (a : ℕ) * vL x ^ r := by
        rw [← pow_add]; congr 1; omega
      rw [hpow_split, ha_eq] at hb_eq
      have hya_ne : vL (y_rep (idx a)) ≠ 0 := (Valuation.ne_zero_iff vL).mpr (hy_ne (idx a))
      have h1 : vL (y_rep (idx a)) * (vZ ^ mm a * vL x ^ r) = vL (y_rep (idx a)) * vZ ^ mm b := by
        simpa [mul_assoc] using hb_eq
      have h2 : vZ ^ mm a * vL x ^ r = vZ ^ mm b := mul_left_cancel₀ hya_ne h1
      have h3 := congrArg (vZ ^ (-mm a) * ·) h2
      rw [← mul_assoc, ← zpow_add₀ hvZ_ne, neg_add_cancel, zpow_zero, one_mul,
        ← zpow_add₀ hvZ_ne, neg_add_eq_sub] at h3
      exact h3
    obtain ⟨q, hq⟩ := hr_dvd_K
    refine ⟨(q : ℤ) * (mm b - mm a), ?_⟩
    rw [hq, pow_mul, hvr, ← zpow_natCast, ← zpow_mul, mul_comm]
  -- Step 4: Least positive integer `g_min` in `{ m : ℤ | ∃ x ≠ 0, vL x ^ K = vZ ^ m }` generates ALL!
  let InG (m : ℤ) : Prop := ∃ x : L, x ≠ 0 ∧ vL x ^ K = vZ ^ m
  have hK_in_G : InG (K : ℤ) :=
    ⟨algebraMap (LaurentSeries K₀) L (laurentPi K₀), (_root_.map_ne_zero _).mpr hpi_ne, by rw [zpow_natCast]⟩
  have hpos_ex : ∃ n : ℕ, 0 < n ∧ InG (n : ℤ) := ⟨K, hK_pos, hK_in_G⟩
  let g_min : ℕ := Nat.find hpos_ex
  have hg_spec : 0 < g_min ∧ InG (g_min : ℤ) := Nat.find_spec hpos_ex
  have hg_le : ∀ n : ℕ, 0 < n → InG (n : ℤ) → g_min ≤ n := fun n hn hIn =>
    Nat.find_min' hpos_ex ⟨hn, hIn⟩
  have hG_add : ∀ {m₁ m₂ : ℤ}, InG m₁ → InG m₂ → InG (m₁ + m₂) := by
    rintro m₁ m₂ ⟨x₁, hx₁, h1⟩ ⟨x₂, hx₂, h2⟩
    refine ⟨x₁ * x₂, mul_ne_zero hx₁ hx₂, ?_⟩
    rw [Valuation.map_mul, mul_pow, h1, h2, zpow_add₀ hvZ_ne]
  have hG_neg : ∀ {m : ℤ}, InG m → InG (-m) := by
    rintro m ⟨x, hx, h1⟩
    refine ⟨x⁻¹, inv_ne_zero hx, ?_⟩
    rw [map_inv₀, inv_pow, h1, zpow_neg]
  have hG_zsmul : ∀ (q : ℤ) {m : ℤ}, InG m → InG (q * m) := by
    rintro q m ⟨x, hx, h1⟩
    refine ⟨x ^ q, zpow_ne_zero q hx, ?_⟩
    rw [map_zpow₀, ← zpow_natCast, ← zpow_mul, mul_comm q (K : ℤ), zpow_mul, zpow_natCast, h1,
      ← zpow_mul, mul_comm]
  have hg_dvd_all : ∀ m : ℤ, InG m → (g_min : ℤ) ∣ m := by
    intro m hm
    let rem : ℤ := m % (g_min : ℤ)
    have hrem_ge : 0 ≤ rem := Int.emod_nonneg m (by omega)
    have hrem_lt : rem < (g_min : ℤ) := Int.emod_lt_of_pos m (by omega)
    have hrem_inG : InG rem := by
      have hdiv : m = (g_min : ℤ) * (m / (g_min : ℤ)) + rem := (Int.mul_ediv_add_emod m (g_min : ℤ)).symm
      have hrem_eq : rem = m + (-(m / (g_min : ℤ))) * (g_min : ℤ) := by linarith
      rw [hrem_eq]
      exact hG_add hm (hG_zsmul _ hg_spec.2)
    by_cases hr0 : rem = 0
    · exact Int.dvd_of_emod_eq_zero hr0
    · have hr_nat_pos : 0 < rem.toNat := by omega
      have hle := hg_le rem.toNat hr_nat_pos (by rwa [Int.toNat_of_nonneg hrem_ge])
      omega
  obtain ⟨πL_ext, hπ_ne, hπ_pow⟩ := hg_spec.2
  have hg_dvd_K : g_min ∣ K := Int.ofNat_dvd.mp (hg_dvd_all (K : ℤ) hK_in_G)
  let e : ℕ := K / g_min
  have he_mul : e * g_min = K := Nat.div_mul_cancel hg_dvd_K
  have he_pos : 1 ≤ e := by
    by_contra h0
    have he0 : e = 0 := Nat.lt_one_iff.mp (not_le.mp h0)
    rw [he0, zero_mul] at he_mul
    exact hK_pos.ne' he_mul.symm
  have hπ_lt1 : vL πL_ext < 1 := by
    by_contra hge
    push Not at hge
    have hpow_ge : 1 ≤ vL πL_ext ^ K := one_le_pow₀ hge
    rw [hπ_pow] at hpow_ge
    have hlt : vZ ^ (g_min : ℤ) < 1 := by
      have h1 := hvZ_zpow_lt (a := (g_min : ℤ)) (b := 0) (by omega)
      simpa using h1
    exact not_lt_of_ge hpow_ge hlt
  have hπ_pos : 0 < vL πL_ext := zero_lt_iff.mpr ((Valuation.ne_zero_iff vL).mpr hπ_ne)
  have hπ_zpow_lt : ∀ {a b : ℤ}, b < a → vL πL_ext ^ a < vL πL_ext ^ b := by
    intro a b hba
    have hinv : 1 < (vL πL_ext)⁻¹ := one_lt_inv_iff₀.mpr ⟨hπ_pos, hπ_lt1⟩
    have h1 : (vL πL_ext)⁻¹ ^ (-a) < (vL πL_ext)⁻¹ ^ (-b) := zpow_lt_zpow_right₀ hinv (by omega)
    simpa [inv_zpow] using h1
  have hpow_inj_K : ∀ {u w : AL.ValueGroup}, u ^ K = w ^ K → u = w := by
    intro u w huw
    rcases lt_trichotomy u w with hlt | heq | hgt
    · exact absurd huw (pow_lt_pow_left₀ hlt zero_le hK_pos.ne').ne
    · exact heq
    · exact absurd huw.symm (pow_lt_pow_left₀ hgt zero_le hK_pos.ne').ne
  have hπ_e_eq : vL πL_ext ^ e = vZ := by
    apply hpow_inj_K
    rw [← pow_mul, mul_comm e K, pow_mul, hπ_pow, ← zpow_natCast, ← zpow_mul, mul_comm (g_min : ℤ),
      ← Nat.cast_mul, he_mul, zpow_natCast]
  have hall_zpow : ∀ x : L, x ≠ 0 → ∃ m : ℤ, vL x = vL πL_ext ^ m := by
    intro x hx
    obtain ⟨mx, hmx⟩ := hpowK_in_Z x hx
    obtain ⟨m, hm⟩ := hg_dvd_all mx ⟨x, hx, hmx⟩
    refine ⟨m, hpow_inj_K ?_⟩
    calc vL x ^ K = vZ ^ mx := hmx
      _ = vZ ^ ((g_min : ℤ) * m) := by rw [hm]
      _ = (vZ ^ (g_min : ℤ)) ^ m := zpow_mul _ _ _
      _ = (vL πL_ext ^ K) ^ m := by rw [← hπ_pow]
      _ = vL πL_ext ^ ((K : ℤ) * m) := by rw [← zpow_natCast, ← zpow_mul]
      _ = vL πL_ext ^ (m * (K : ℤ)) := by rw [mul_comm]
      _ = (vL πL_ext ^ m) ^ K := by rw [zpow_mul, zpow_natCast]
  have he_le_d : e ≤ d := by
    refine hcoset_le_d e (fun i => πL_ext ^ (i : ℕ)) (fun i => pow_ne_zero _ hπ_ne) fun i j hne m heq => ?_
    rw [Valuation.map_pow, Valuation.map_pow, ← hπ_e_eq, ← zpow_natCast, ← zpow_natCast,
      ← zpow_natCast (vL πL_ext) e, ← zpow_mul, ← zpow_add₀ ((Valuation.ne_zero_iff vL).mpr hπ_ne)] at heq
    have hEqInt : ((i : ℕ) : ℤ) = ((j : ℕ) : ℤ) + (e : ℤ) * m := by
      rcases lt_trichotomy ((i : ℕ) : ℤ) (((j : ℕ) : ℤ) + (e : ℤ) * m) with hlt | hEq | hgt
      · exact absurd heq.symm (hπ_zpow_lt hlt).ne
      · exact hEq
      · exact absurd heq (hπ_zpow_lt hgt).ne
    have hmod : (i : ℕ) % e = (j : ℕ) % e := by
      have h2 : ((i : ℕ) : ℤ) % (e : ℤ) = ((j : ℕ) : ℤ) % (e : ℤ) := by
        rw [hEqInt, Int.add_mul_emod_self_left]
      exact Int.ofNat.inj (by simpa [Int.natCast_emod] using h2)
    rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hmod
    exact hne (Fin.ext hmod)
  refine ⟨e, πL_ext, he_pos, he_le_d, hπ_ne, hπ_lt1, hπ_e_eq, hall_zpow, fun x => ?_⟩
  constructor
  · intro hlt
    by_cases hx : x = 0
    · rw [hx, Valuation.map_zero]; exact zero_le
    · obtain ⟨m, hm⟩ := hall_zpow x hx
      rw [hm] at hlt ⊢
      have hm_pos : 1 ≤ m := by
        by_contra hle
        have hm0 : m ≤ 0 := by omega
        have hge : 1 ≤ vL πL_ext ^ m := by
          rcases eq_or_lt_of_le hm0 with rfl | hneg
          · simp
          · exact (by simpa using hπ_zpow_lt hneg : (1 : AL.ValueGroup) < vL πL_ext ^ m).le
        exact not_lt_of_ge hge hlt
      rcases eq_or_lt_of_le hm_pos with rfl | hgt1
      · rw [zpow_one]
      · exact (by simpa using hπ_zpow_lt hgt1 : vL πL_ext ^ m < vL πL_ext).le
  · intro hle; exact lt_of_le_of_lt hle hπ_lt1

/-- **Lemma 6.5 (`f = 1` Complete-DVR Defectlessness & Tame `m`-th Roots):**
If `L / LaurentSeries K₀` is a finite extension with `AL` lying over `K₀[[Z]]` and residue degree
`f = 1`, then:
1. **`Module.finrank (LaurentSeries K₀) L = e`** (explicit `PowerSeries` expansion in the basis
   `1, π, ..., π^{e-1}`!), AND
2. For EVERY `m ≥ 1` with `¬ p ∣ m` and EVERY `δ : L` with `AL.valuation δ < 1`, there exists
   `v : L` with `v ^ m = 1 + δ` and `AL.valuation (v - 1) < 1`! -/
theorem laurent_f1_defectless_and_mth_root
    (p : ℕ) [Fact p.Prime] [CharP K₀ p]
    {L : Type*} [Field L] [Algebra (LaurentSeries K₀) L] [Module.Finite (LaurentSeries K₀) L]
    (AL : ValuationSubring L)
    (hAL : AL.comap (algebraMap (LaurentSeries K₀) L) = ValRing (laurentZVal K₀))
    {e : ℕ} {π : L} (he : 1 ≤ e) (hπ_ne : π ≠ 0) (hπ_lt1 : AL.valuation π < 1)
    (hπ_e : AL.valuation π ^ e = AL.valuation (algebraMap (LaurentSeries K₀) L (laurentPi K₀)))
    (hall : ∀ x : L, x ≠ 0 → ∃ m : ℤ, AL.valuation x = AL.valuation π ^ m)
    (hmax : ∀ x : L, AL.valuation x < 1 ↔ AL.valuation x ≤ AL.valuation π)
    (hf1 : ∀ x : L, AL.valuation x ≤ 1 →
      ∃ c : K₀, AL.valuation (x - algebraMap (LaurentSeries K₀) L (HahnSeries.C c)) < 1) :
    Module.finrank (LaurentSeries K₀) L = e ∧
    (∀ (m : ℕ), 1 ≤ m → ¬ p ∣ m → ∀ δ : L, AL.valuation δ < 1 →
      ∃ v : L, v ^ m = 1 + δ ∧ AL.valuation (v - 1) < 1) := by
  classical
  obtain ⟨hle1, hlt1, hval_base⟩ := lyingOver_laurentZVal_props AL hAL
  let vL := AL.valuation
  let ι : LaurentSeries K₀ →+* L := algebraMap (LaurentSeries K₀) L
  let Z : L := ι (laurentPi K₀)
  have hπ_pos : 0 < vL π := zero_lt_iff.mpr ((Valuation.ne_zero_iff vL).mpr hπ_ne)
  have hπ_val_ne : vL π ≠ 0 := (Valuation.ne_zero_iff vL).mpr hπ_ne
  have hπ_zpow_lt : ∀ {a b : ℤ}, b < a → vL π ^ a < vL π ^ b := by
    intro a b hba
    have hinv : 1 < (vL π)⁻¹ := one_lt_inv_iff₀.mpr ⟨hπ_pos, hπ_lt1⟩
    have h1 : (vL π)⁻¹ ^ (-a) < (vL π)⁻¹ ^ (-b) := zpow_lt_zpow_right₀ hinv (by omega)
    rw [inv_zpow, zpow_neg, inv_inv, inv_zpow, zpow_neg, inv_inv] at h1
    exact h1
  have hZ_ne : Z ≠ 0 := fun h0 => by
    have h1 : vL π ^ e = 0 := by
      change AL.valuation π ^ e = 0
      rw [hπ_e]
      change vL Z = 0
      rw [h0, Valuation.map_zero]
    exact pow_ne_zero e hπ_val_ne h1
  -- Archimedean vanishing: `∀ n : ℕ, vL x ≤ vL π ^ n → x = 0`!
  have hvanish : ∀ x : L, (∀ n : ℕ, vL x ≤ vL π ^ n) → x = 0 := by
    intro x hx
    by_contra hx0
    obtain ⟨m, hm⟩ := hall x hx0
    have hle := hx (m.toNat + 1)
    rw [hm, ← zpow_natCast] at hle
    exact not_lt_of_ge hle (hπ_zpow_lt (by omega))
  -- Exact valuation of `∑ j : Fin e, s j • π ^ j` is `max_j (vL (ι (s j)) * vL π ^ j)` (all distinct mod `e`!)
  have hbasis_val_ge : ∀ (s : Fin e → LaurentSeries K₀) (j : Fin e),
      vL (ι (s j)) * vL π ^ (j : ℕ) ≤ vL (∑ i : Fin e, s i • π ^ (i : ℕ)) := by
    intro s j
    by_cases hsj : s j = 0
    · rw [hsj, map_zero, Valuation.map_zero, zero_mul]; exact zero_le
    · let S : Finset (Fin e) := Finset.univ.filter (fun i => s i ≠ 0)
      have hS_ne : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hsj⟩⟩
      obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := Finset.exists_max_image S (fun i => vL (s i • π ^ (i : ℕ))) hS_ne
      have hsi0_ne : s i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
      have hstrict : ∀ k ∈ S.erase i₀, vL (s k • π ^ (k : ℕ)) < vL (s i₀ • π ^ (i₀ : ℕ)) := by
        intro k hk
        obtain ⟨hne, hkS⟩ := Finset.mem_erase.mp hk
        have hsk_ne : s k ≠ 0 := (Finset.mem_filter.mp hkS).2
        refine lt_of_le_of_ne (hi₀_max k hkS) fun heq => ?_
        rw [Algebra.smul_def, Algebra.smul_def, Valuation.map_mul, Valuation.map_mul,
          hval_base (s k) hsk_ne, hval_base (s i₀) hsi0_ne, ← hπ_e, Valuation.map_pow, Valuation.map_pow,
          ← zpow_natCast (vL π) e, ← zpow_mul, ← zpow_mul, ← zpow_natCast (vL π) (k : ℕ),
          ← zpow_natCast (vL π) (i₀ : ℕ), ← zpow_add₀ hπ_val_ne, ← zpow_add₀ hπ_val_ne] at heq
        have hEqInt : (e : ℤ) * (s k).order + ((k : ℕ) : ℤ) = (e : ℤ) * (s i₀).order + ((i₀ : ℕ) : ℤ) := by
          rcases lt_trichotomy ((e : ℤ) * (s k).order + ((k : ℕ) : ℤ))
              ((e : ℤ) * (s i₀).order + ((i₀ : ℕ) : ℤ)) with hlt | hEq | hgt
          · exact absurd heq.symm (hπ_zpow_lt hlt).ne
          · exact hEq
          · exact absurd heq (hπ_zpow_lt hgt).ne
        have hmod : (k : ℕ) % e = (i₀ : ℕ) % e := by
          have h1 : ((k : ℕ) : ℤ) % (e : ℤ) = ((i₀ : ℕ) : ℤ) % (e : ℤ) := by
            have h2 := congrArg (· % (e : ℤ)) hEqInt
            simpa [Int.mul_add_emod_self_left] using h2
          exact Int.ofNat.inj (by simpa [Int.natCast_emod] using h1)
        rw [Nat.mod_eq_of_lt k.isLt, Nat.mod_eq_of_lt i₀.isLt] at hmod
        exact hne (Fin.ext hmod)
      have hsum_lt : vL (∑ k ∈ S.erase i₀, s k • π ^ (k : ℕ)) < vL (s i₀ • π ^ (i₀ : ℕ)) := by
        have hpos0 : 0 < vL (s i₀ • π ^ (i₀ : ℕ)) := by
          rw [Algebra.smul_def]
          exact zero_lt_iff.mpr ((Valuation.ne_zero_iff vL).mpr
            (mul_ne_zero ((_root_.map_ne_zero _).mpr hsi0_ne) (pow_ne_zero _ hπ_ne)))
        have hgen : ∀ T : Finset (Fin e), (∀ k ∈ T, vL (s k • π ^ (k : ℕ)) < vL (s i₀ • π ^ (i₀ : ℕ))) →
            vL (∑ k ∈ T, s k • π ^ (k : ℕ)) < vL (s i₀ • π ^ (i₀ : ℕ)) := by
          intro T; induction T using Finset.induction_on with
          | empty => intro _; simpa using hpos0
          | insert a t ha ih =>
            intro hT; rw [Finset.sum_insert ha]
            exact (vL.map_add _ _).trans_lt (max_lt (hT a (Finset.mem_insert_self a t))
              (ih fun k hk => hT k (Finset.mem_insert_of_mem hk)))
        exact hgen _ hstrict
      have hS_sum : ∑ i : Fin e, s i • π ^ (i : ℕ) =
          s i₀ • π ^ (i₀ : ℕ) + ∑ k ∈ S.erase i₀, s k • π ^ (k : ℕ) := by
        have h1 : ∑ i : Fin e, s i • π ^ (i : ℕ) = ∑ i ∈ S, s i • π ^ (i : ℕ) := by
          refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_).symm
          have hs0 : s i = 0 := by
            by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          rw [hs0, zero_smul]
        rw [h1, ← Finset.add_sum_erase S (fun i => s i • π ^ (i : ℕ)) hi₀_mem]
      have hv_sum : vL (∑ i : Fin e, s i • π ^ (i : ℕ)) = vL (s i₀ • π ^ (i₀ : ℕ)) := by
        rw [hS_sum, vL.map_add_of_distinct_val hsum_lt.ne', max_eq_left hsum_lt.le]
      rw [hv_sum]
      have hle := hi₀_max j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hsj⟩)
      simpa [Algebra.smul_def, Valuation.map_mul, Valuation.map_pow] using hle
  -- Linear independence of `π ^ 0, ..., π ^ (e - 1)` over `LaurentSeries K₀`!
  have hbasis_li : LinearIndependent (LaurentSeries K₀) (fun i : Fin e => π ^ (i : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro s hs j
    have hge := hbasis_val_ge s j
    rw [hs, Valuation.map_zero] at hge
    have h0 : vL (ι (s j)) * vL π ^ (j : ℕ) = 0 := le_antisymm hge zero_le
    have hι0 : vL (ι (s j)) = 0 := (mul_eq_zero.mp h0).resolve_right (pow_ne_zero _ hπ_val_ne)
    exact (injective_iff_map_eq_zero ι).mp ι.injective _ ((Valuation.zero_iff vL).mp hι0)
  -- Step 1: Every `y ∈ AL` expands as `∑_{j < e} ofPowerSeries (s_j) • π^j`!
  -- Single digit step: `y ∈ AL → ∃ c ∈ K₀, (y - ι(C c)) / π ∈ AL`!
  have hstep1 : ∀ y : L, vL y ≤ 1 → ∃ (c : K₀) (y' : L), vL y' ≤ 1 ∧
      y = ι (HahnSeries.C c) + π * y' := by
    intro y hy
    obtain ⟨c, hc⟩ := hf1 y hy
    have hleπ : vL (y - ι (HahnSeries.C c)) ≤ vL π := (hmax _).mp hc
    refine ⟨c, (y - ι (HahnSeries.C c)) * π⁻¹, ?_, ?_⟩
    · rw [Valuation.map_mul, map_inv₀]
      calc vL (y - ι (HahnSeries.C c)) * (vL π)⁻¹
          ≤ vL π * (vL π)⁻¹ := mul_le_mul_of_nonneg_right hleπ zero_le
        _ = 1 := mul_inv_cancel₀ hπ_val_ne
    · rw [mul_comm π, mul_assoc, inv_mul_cancel₀ hπ_ne, mul_one, add_sub_cancel]
  -- `e`-step block: `y ∈ AL → ∃ cs : Fin e → K₀, ∃ y' ∈ AL, y = ∑ j, ι(C (cs j)) * π^j + Z * y'`!
  have hblock : ∀ y : L, vL y ≤ 1 →
      ∃ (cs : Fin e → K₀) (y' : L), vL y' ≤ 1 ∧
        y = (∑ j : Fin e, ι (HahnSeries.C (cs j)) * π ^ (j : ℕ)) + Z * y' := by
    have hiter : ∀ k : ℕ, ∀ y : L, vL y ≤ 1 →
        ∃ (cs : Fin k → K₀) (y' : L), vL y' ≤ 1 ∧
          y = (∑ j : Fin k, ι (HahnSeries.C (cs j)) * π ^ (j : ℕ)) + π ^ k * y' := by
      intro k
      induction k with
      | zero => intro y hy; exact ⟨Fin.elim0, y, hy, by simp⟩
      | succ k ih =>
        intro y hy
        obtain ⟨cs, y₁, hy₁, hy_eq⟩ := ih y hy
        obtain ⟨c_last, y₂, hy₂, hy₁_eq⟩ := hstep1 y₁ hy₁
        refine ⟨Fin.snoc cs c_last, y₂, hy₂, ?_⟩
        rw [hy_eq, hy₁_eq, mul_add, ← mul_assoc, Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
        have hpow : π ^ k * π = π ^ (k + 1) := by rw [pow_succ]
        rw [mul_comm (π ^ k) (ι (HahnSeries.C c_last)), hpow]; ring
    intro y hy
    obtain ⟨cs, y₁, hy₁, hy_eq⟩ := hiter e y hy
    let u : L := π ^ e * Z⁻¹
    have hu_val : vL u = 1 := by
      dsimp only [u]
      rw [Valuation.map_mul, Valuation.map_pow, map_inv₀, hπ_e]
      exact mul_inv_cancel₀ ((Valuation.ne_zero_iff vL).mpr hZ_ne)
    refine ⟨cs, u * y₁, ?_, ?_⟩
    · rw [Valuation.map_mul, hu_val, one_mul]; exact hy₁
    · rw [hy_eq]; congr 1
      dsimp only [u]
      calc π ^ e * y₁ = (π ^ e * (Z * Z⁻¹)) * y₁ := by rw [mul_inv_cancel₀ hZ_ne, mul_one]
        _ = Z * (π ^ e * Z⁻¹ * y₁) := by ring
  -- Expand ANY `y ∈ AL` into `∑ j : Fin e, ofPowerSeries (s j) • π ^ j`!
  have hAL_expand : ∀ y : L, vL y ≤ 1 →
      ∃ s : Fin e → PowerSeries K₀,
        y = ∑ j : Fin e, HahnSeries.ofPowerSeries ℤ K₀ (s j) • π ^ (j : ℕ) := by
    intro y hy
    let nextBlk (p : { z : L // vL z ≤ 1 }) : (Fin e → K₀) × { z : L // vL z ≤ 1 } :=
      let h := hblock p.1 p.2
      let cs := Classical.choose h
      let y' := Classical.choose (Classical.choose_spec h)
      have hy' : vL y' ≤ 1 := (Classical.choose_spec (Classical.choose_spec h)).1
      (cs, ⟨y', hy'⟩)
    let remSeq : ℕ → { z : L // vL z ≤ 1 } :=
      Nat.rec ⟨y, hy⟩ (fun _ cur => (nextBlk cur).2)
    let digitSeq (n : ℕ) : Fin e → K₀ := (nextBlk (remSeq n)).1
    have hstep_eq : ∀ n : ℕ,
        (remSeq n).1 =
          (∑ j : Fin e, ι (HahnSeries.C (digitSeq n j)) * π ^ (j : ℕ)) + Z * (remSeq (n + 1)).1 := by
      intro n
      exact (Classical.choose_spec (Classical.choose_spec (hblock (remSeq n).1 (remSeq n).2))).2
    let s (j : Fin e) : PowerSeries K₀ := PowerSeries.mk fun n => digitSeq n j
    refine ⟨s, ?_⟩
    -- Prove by induction on `N`: `y = ∑_{j<e} (∑_{n<N} digit n j * Z^n) * π^j + Z^N * (remSeq N).1`!
    have hsum_eq : ∀ N : ℕ,
        y = (∑ j : Fin e, (∑ n ∈ Finset.range N, ι (HahnSeries.C (digitSeq n j)) * Z ^ n) * π ^ (j : ℕ)) +
            Z ^ N * (remSeq N).1 := by
      intro N
      induction N with
      | zero => simp [remSeq]
      | succ N ih =>
        rw [ih, hstep_eq N, mul_add, ← mul_assoc, ← pow_succ]
        have hdist : Z ^ N * (∑ j : Fin e, ι (HahnSeries.C (digitSeq N j)) * π ^ (j : ℕ)) =
            ∑ j : Fin e, (ι (HahnSeries.C (digitSeq N j)) * Z ^ N) * π ^ (j : ℕ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hdist, ← add_assoc, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_range_succ, add_mul]
    -- Show `Δ := y - ∑ j, ofPowerSeries (s j) • π ^ j` has `vL Δ ≤ vL π ^ (e * N)` for ALL `N`, hence `Δ = 0`!
    apply sub_eq_zero.mp
    apply hvanish
    intro M
    let N : ℕ := M
    have hdiff_eq : y - ∑ j : Fin e, HahnSeries.ofPowerSeries ℤ K₀ (s j) • π ^ (j : ℕ) =
        Z ^ N * (remSeq N).1 -
        ∑ j : Fin e,
          (ι (HahnSeries.ofPowerSeries ℤ K₀ (s j)) -
            ∑ n ∈ Finset.range N, ι (HahnSeries.C (digitSeq n j)) * Z ^ n) * π ^ (j : ℕ) := by
      conv_lhs => rw [hsum_eq N]
      simp only [Algebra.smul_def, Finset.sum_sub_distrib, sub_mul]
      ring
    rw [hdiff_eq]
    have hZN_le : vL Z ^ N ≤ vL π ^ M := by
      rw [← hπ_e, ← pow_mul]
      exact pow_le_pow_right_of_le_one' hπ_lt1.le (Nat.le_mul_of_pos_left N he)
    refine (vL.map_sub _ _).trans (max_le ?_ ?_)
    · rw [Valuation.map_mul, Valuation.map_pow]
      calc vL Z ^ N * vL (remSeq N).1 ≤ vL Z ^ N * 1 :=
            mul_le_mul_of_nonneg_left (remSeq N).2 zero_le
        _ = vL Z ^ N := mul_one _
        _ ≤ vL π ^ M := hZN_le
    · -- Each tail `ofPowerSeries (s j) - ∑_{n < N} C (digit n j) * πL ^ n` has `laurentZVal ≤ Z^N`!
      have hsum_le : ∀ T : Finset (Fin e),
          vL (∑ j ∈ T, (ι (HahnSeries.ofPowerSeries ℤ K₀ (s j)) -
            ∑ n ∈ Finset.range N, ι (HahnSeries.C (digitSeq n j)) * Z ^ n) * π ^ (j : ℕ)) ≤ vL π ^ M := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.sum_insert ha]
          refine (vL.map_add _ _).trans (max_le ?_ ih)
          let tailL : LaurentSeries K₀ :=
            HahnSeries.ofPowerSeries ℤ K₀ (s a) -
              ∑ n ∈ Finset.range N, HahnSeries.C (digitSeq n a) * (laurentPi K₀) ^ n
          have htail_map : ι tailL = ι (HahnSeries.ofPowerSeries ℤ K₀ (s a)) -
              ∑ n ∈ Finset.range N, ι (HahnSeries.C (digitSeq n a)) * Z ^ n := by
            dsimp only [tailL]; rw [map_sub, map_sum]
            congr 1; refine Finset.sum_congr rfl fun n _ => by rw [map_mul, map_pow]
          rw [← htail_map, Valuation.map_mul, Valuation.map_pow]
          have htail_val : vL (ι tailL) ≤ vL Z ^ N := by
            by_cases ht0 : tailL = 0
            · rw [ht0, map_zero, Valuation.map_zero]; exact zero_le
            · have hord_ge : (N : ℤ) ≤ tailL.order := by
                by_contra hlt
                push Not at hlt
                have hc0 : tailL.coeff tailL.order = 0 := by
                  dsimp only [tailL]
                  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
                  have hpi_pow : ∀ n : ℕ, (laurentPi K₀) ^ n = HahnSeries.single (n : ℤ) (1 : K₀) := by
                    intro n; induction n with
                    | zero => simp [HahnSeries.single_zero_one]
                    | succ r ihr =>
                      rw [pow_succ, ihr, laurentPi, HahnSeries.single_mul_single, one_mul]
                      congr 1
                  cases hord_eq : tailL.order with
                  | negSucc k =>
                    have h1 : (HahnSeries.ofPowerSeries ℤ K₀ (s a)).coeff (Int.negSucc k) = 0 :=
                      isPowerSeries_ofPowerSeries (s a) _ (Int.negSucc_lt_zero k)
                    have h2 : ∑ n ∈ Finset.range N,
                        (HahnSeries.C (digitSeq n a) * (laurentPi K₀) ^ n).coeff (Int.negSucc k) = 0 := by
                      refine Finset.sum_eq_zero fun n _ => ?_
                      rw [hpi_pow n, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one,
                        HahnSeries.coeff_single_of_ne (by omega)]
                    rw [h1, h2, sub_self]
                  | ofNat k =>
                    rw [hord_eq] at hlt
                    have hk_lt : k < N := Int.ofNat_lt.mp hlt
                    have h1 : (HahnSeries.ofPowerSeries ℤ K₀ (s a)).coeff (k : ℤ) = digitSeq k a := by
                      rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
                    have h2 : ∑ n ∈ Finset.range N,
                        (HahnSeries.C (digitSeq n a) * (laurentPi K₀) ^ n).coeff (k : ℤ) = digitSeq k a := by
                      rw [Finset.sum_eq_single k]
                      · rw [hpi_pow k, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one,
                          HahnSeries.coeff_single_same]
                      · intro n _ hnk
                        rw [hpi_pow n, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one,
                          HahnSeries.coeff_single_of_ne (by omega)]
                      · intro hm; exact absurd (Finset.mem_range.mpr hk_lt) hm
                    change (HahnSeries.ofPowerSeries ℤ K₀ (s a)).coeff (k : ℤ) -
                      ∑ n ∈ Finset.range N, (HahnSeries.C (digitSeq n a) * (laurentPi K₀) ^ n).coeff (k : ℤ) = 0
                    rw [h1, h2, sub_self]
                exact ht0 (HahnSeries.coeff_order_eq_zero.mp hc0)
              rw [hval_base tailL ht0, ← hπ_e, ← pow_mul, ← zpow_natCast, ← zpow_natCast,
                ← zpow_mul]
              rcases eq_or_lt_of_le (show ((e * N : ℕ) : ℤ) ≤ (e : ℤ) * tailL.order by
                push_cast; exact mul_le_mul_of_nonneg_left hord_ge (by omega)) with heq | hlt
              · rw [heq]
              · exact (hπ_zpow_lt hlt).le
          calc vL (ι tailL) * vL π ^ (a : ℕ)
              ≤ vL Z ^ N * 1 := mul_le_mul' htail_val (pow_le_one' hπ_lt1.le _)
            _ = vL Z ^ N := mul_one _
            _ ≤ vL π ^ M := hZN_le
      exact hsum_le Finset.univ
  -- Step 2: Conclude `1, π, ..., π^{e-1}` spans `L` over `LaurentSeries K₀`, hence `finrank = e`!
  have hspan : Submodule.span (LaurentSeries K₀) (Set.range (fun i : Fin e => π ^ (i : ℕ))) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx0 : x = 0
    · rw [hx0]; exact Submodule.zero_mem _
    · obtain ⟨mx, hmx⟩ := hall x hx0
      -- Multiply `x` by `Z ^ k` with `k` large so `vL (Z^k * x) ≤ 1`!
      let k : ℕ := mx.natAbs
      have hkx_le1 : vL (Z ^ k * x) ≤ 1 := by
        rw [Valuation.map_mul, Valuation.map_pow, ← hπ_e, ← pow_mul, hmx, ← zpow_natCast,
          ← zpow_add₀ hπ_val_ne]
        have hge0 : 0 ≤ ((e * k : ℕ) : ℤ) + mx := by
          have hk_ge : mx.natAbs ≤ e * k := Nat.le_mul_of_pos_left k he
          omega
        rcases eq_or_lt_of_le hge0 with h0 | hpos
        · rw [← h0, zpow_zero]
        · exact (by simpa using hπ_zpow_lt hpos : vL π ^ (((e * k : ℕ) : ℤ) + mx) < 1).le
      obtain ⟨s, hs⟩ := hAL_expand (Z ^ k * x) hkx_le1
      have hx_eq : x = ∑ j : Fin e,
          ((laurentPi K₀) ^ (-(k : ℤ)) * HahnSeries.ofPowerSeries ℤ K₀ (s j)) • π ^ (j : ℕ) := by
        have h1 : Z ^ (-(k : ℤ)) * (Z ^ k * x) = x := by
          rw [← mul_assoc, ← zpow_natCast Z k, ← zpow_add₀ hZ_ne, neg_add_cancel, zpow_zero, one_mul]
        rw [← h1, hs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [Z, ι]
        simp only [Algebra.smul_def, map_mul, map_zpow₀, mul_assoc]
      rw [hx_eq]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hfinrank : Module.finrank (LaurentSeries K₀) L = e := by
    let B : Module.Basis (Fin e) (LaurentSeries K₀) L := Module.Basis.mk hbasis_li (le_of_eq hspan.symm)
    rw [Module.finrank_eq_card_basis B, Fintype.card_fin]
  refine ⟨hfinrank, fun m hm1 hm_ndvd δ hδ_lt1 => ?_⟩
  -- Step 3: Complete-DVR Newton iteration for `v ^ m = 1 + δ` (`1 ≤ m, ¬ p ∣ m, vL δ < 1`)!
  have hm_ne_K : (m : K₀) ≠ 0 := by
    intro h0; exact hm_ndvd ((CharP.cast_eq_zero_iff K₀ p m).mp h0)
  have hm_val : vL (m : L) = 1 := by
    have hm_eq : (m : L) = ι (HahnSeries.C (m : K₀)) := by rw [map_natCast, map_natCast]
    rw [hm_eq]
    have h1 : laurentZVal K₀ (HahnSeries.C (m : K₀)) = 1 := by
      rw [HahnSeries.C_apply, laurentZVal_single 0 hm_ne_K]; rfl
    exact le_antisymm ((hle1 _).mpr h1.le) (not_lt.mp (by rw [hlt1, h1]; exact lt_irrefl 1))
  -- Binomial remainder bound: for `a, Δ ∈ AL`, `∃ R ∈ AL, (a + Δ)^m = a^m + m * a^(m-1) * Δ + Δ^2 * R`!
  have hbinom_quad : ∀ (a Δ : L), vL a ≤ 1 → vL Δ ≤ 1 →
      vL ((a + Δ) ^ m - (a ^ m + (m : L) * a ^ (m - 1) * Δ)) ≤ vL Δ ^ 2 := by
    intro a Δ ha hΔ
    have hpoly : ∀ n : ℕ, 1 ≤ n →
        ∃ R : L, vL R ≤ 1 ∧ (a + Δ) ^ n - (a ^ n + (n : L) * a ^ (n - 1) * Δ) = Δ ^ 2 * R := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => exact ⟨0, by simp, by simp⟩
        | succ k =>
          obtain ⟨Rk, hRk_val, hRk_eq⟩ := ih (by omega)
          let R_next : L := a * Rk + Δ * Rk + ((k + 1 : ℕ) : L) * a ^ k
          have hR_val : vL R_next ≤ 1 := by
            dsimp only [R_next]
            refine (vL.map_add _ _).trans (max_le ((vL.map_add _ _).trans (max_le ?_ ?_)) ?_)
            · rw [Valuation.map_mul]; exact mul_le_one' ha hRk_val
            · rw [Valuation.map_mul]; exact mul_le_one' hΔ hRk_val
            · rw [Valuation.map_mul, Valuation.map_pow]
              have hnat : vL (((k + 1 : ℕ) : L)) ≤ 1 := by
                have h1 : (((k + 1 : ℕ) : L)) = ι (HahnSeries.C ((k + 1 : ℕ) : K₀)) := by
                  rw [map_natCast, map_natCast]
                rw [h1, hle1, laurentZVal_le_one_iff_isPowerSeries]
                intro r hr; rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)]
              exact mul_le_one' hnat (pow_le_one' ha k)
          refine ⟨R_next, hR_val, ?_⟩
          have hpow1 : (a + Δ) ^ (k + 1) = a ^ (k + 1) + ((k + 1 : ℕ) : L) * a ^ k * Δ + Δ ^ 2 * Rk := by
            have hsub : (a + Δ) ^ (k + 1) - (a ^ (k + 1) + ((k + 1 : ℕ) : L) * a ^ k * Δ) = Δ ^ 2 * Rk := hRk_eq
            linear_combination hsub
          have hpow2 : (a + Δ) ^ (k + 2) = (a + Δ) ^ (k + 1) * (a + Δ) := pow_succ (a + Δ) (k + 1)
          rw [hpow2, hpow1]
          dsimp only [R_next]
          push_cast
          ring
    obtain ⟨R, hR_val, hR_eq⟩ := hpoly m hm1
    rw [hR_eq, Valuation.map_mul, Valuation.map_pow]
    calc vL Δ ^ 2 * vL R ≤ vL Δ ^ 2 * 1 := mul_le_mul_of_nonneg_left hR_val zero_le
      _ = vL Δ ^ 2 := mul_one _
  -- Newton sequence `vSeq : ℕ → L` starting at `vSeq 0 = 1`!
  let newtonStep (a : L) : L := a - (a ^ m - (1 + δ)) * ((m : L) * a ^ (m - 1))⁻¹
  let vSeq : ℕ → L := Nat.rec 1 (fun _ a => newtonStep a)
  have hvSeq_inv : ∀ k : ℕ,
      vL (vSeq k - 1) ≤ vL π ∧ vL (vSeq k ^ m - (1 + δ)) ≤ vL π ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp [vSeq], ?_⟩
      change vL (1 ^ m - (1 + δ)) ≤ vL π ^ 1
      rw [one_pow, pow_one, show (1 : L) - (1 + δ) = -δ by ring, Valuation.map_neg]
      exact (hmax δ).mp hδ_lt1
    | succ k ih =>
      obtain ⟨hclose, hres⟩ := ih
      have hvk_val : vL (vSeq k) = 1 := by
        have hlt : vL (vSeq k - 1) < 1 := lt_of_le_of_lt hclose hπ_lt1
        have hsp : vSeq k = 1 + (vSeq k - 1) := by ring
        rw [hsp, vL.map_add_of_distinct_val (by rw [Valuation.map_one]; exact hlt.ne'),
          max_eq_left (by rw [Valuation.map_one]; exact hlt.le), Valuation.map_one]
      have hvk_le1 : vL (vSeq k) ≤ 1 := hvk_val.le
      let denom : L := (m : L) * vSeq k ^ (m - 1)
      have hdenom_val : vL denom = 1 := by
        dsimp only [denom]; rw [Valuation.map_mul, Valuation.map_pow, hm_val, hvk_val, one_pow, mul_one]
      have hdenom_ne : denom ≠ 0 := (Valuation.ne_zero_iff vL).mp (by rw [hdenom_val]; exact one_ne_zero)
      let Δ : L := -(vSeq k ^ m - (1 + δ)) * denom⁻¹
      have hnext_eq : vSeq (k + 1) = vSeq k + Δ := by
        change newtonStep (vSeq k) = vSeq k + Δ
        dsimp only [newtonStep, Δ, denom]; ring
      have hΔ_val : vL Δ ≤ vL π ^ (k + 1) := by
        dsimp only [Δ]
        rw [Valuation.map_mul, Valuation.map_neg, map_inv₀, hdenom_val, inv_one, mul_one]
        exact hres
      have hΔ_leπ : vL Δ ≤ vL π := hΔ_val.trans (by
        calc vL π ^ (k + 1) ≤ vL π ^ 1 := pow_le_pow_right_of_le_one' hπ_lt1.le (by omega)
          _ = vL π := pow_one _)
      have hclose_next : vL (vSeq (k + 1) - 1) ≤ vL π := by
        rw [hnext_eq, show vSeq k + Δ - 1 = (vSeq k - 1) + Δ by ring]
        exact (vL.map_add _ _).trans (max_le hclose hΔ_leπ)
      have hres_next : vL (vSeq (k + 1) ^ m - (1 + δ)) ≤ vL π ^ (k + 2) := by
        have hlin : vSeq k ^ m + denom * Δ = 1 + δ := by
          dsimp only [Δ]
          rw [neg_mul, mul_neg, mul_comm denom, mul_assoc, inv_mul_cancel₀ hdenom_ne, mul_one]; ring
        have hrew : vSeq (k + 1) ^ m - (1 + δ) =
            (vSeq k + Δ) ^ m - (vSeq k ^ m + (m : L) * vSeq k ^ (m - 1) * Δ) := by
          rw [hnext_eq, ← hlin]
        rw [hrew]
        calc vL ((vSeq k + Δ) ^ m - (vSeq k ^ m + (m : L) * vSeq k ^ (m - 1) * Δ))
            ≤ vL Δ ^ 2 := hbinom_quad (vSeq k) Δ hvk_le1 (hΔ_leπ.trans hπ_lt1.le)
          _ ≤ (vL π ^ (k + 1)) ^ 2 := pow_le_pow_left₀ zero_le hΔ_val 2
          _ = vL π ^ (2 * (k + 1)) := by rw [← pow_mul, mul_comm]
          _ ≤ vL π ^ (k + 2) := pow_le_pow_right_of_le_one' hπ_lt1.le (by omega)
      exact ⟨hclose_next, hres_next⟩
  -- Every `vSeq k` lies in `AL`, so expand `vSeq k = ∑ j, ofPowerSeries (sSeq k j) • π ^ j`!
  have hvSeq_le1 : ∀ k : ℕ, vL (vSeq k) ≤ 1 := fun k => by
    have hsp : vSeq k = 1 + (vSeq k - 1) := by ring
    rw [hsp]
    exact (vL.map_add _ _).trans (max_le (by simp) ((hvSeq_inv k).1.trans hπ_lt1.le))
  choose sSeq hsSeq using fun k => hAL_expand (vSeq k) (hvSeq_le1 k)
  -- Cauchy difference: `vL (vSeq (k + 1) - vSeq k) ≤ vL π ^ (k + 1)`!
  have hvSeq_step : ∀ k : ℕ, vL (vSeq (k + 1) - vSeq k) ≤ vL π ^ (k + 1) := by
    intro k
    have hvk_val : vL (vSeq k) = 1 := by
      have hlt : vL (vSeq k - 1) < 1 := lt_of_le_of_lt (hvSeq_inv k).1 hπ_lt1
      have hsp : vSeq k = 1 + (vSeq k - 1) := by ring
      rw [hsp, vL.map_add_of_distinct_val (by rw [Valuation.map_one]; exact hlt.ne'),
        max_eq_left (by rw [Valuation.map_one]; exact hlt.le), Valuation.map_one]
    have hdenom_val : vL ((m : L) * vSeq k ^ (m - 1)) = 1 := by
      rw [Valuation.map_mul, Valuation.map_pow, hm_val, hvk_val, one_pow, mul_one]
    have hdiff : vSeq (k + 1) - vSeq k = -(vSeq k ^ m - (1 + δ)) * ((m : L) * vSeq k ^ (m - 1))⁻¹ := by
      change newtonStep (vSeq k) - vSeq k = _; dsimp only [newtonStep]; ring
    rw [hdiff, Valuation.map_mul, Valuation.map_neg, map_inv₀, hdenom_val, inv_one, mul_one]
    exact (hvSeq_inv k).2
  have hvSeq_cauchy : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → vL (vSeq k₂ - vSeq k₁) ≤ vL π ^ (k₁ + 1) := by
    intro k₁ k₂ hle
    induction k₂ with
    | zero =>
      have hk1 : k₁ = 0 := Nat.eq_zero_of_le_zero hle; subst hk1; simp
    | succ k₂ ih =>
      by_cases hEq : k₁ = k₂ + 1
      · subst hEq; simp
      · have hle' : k₁ ≤ k₂ := by omega
        have hsp : vSeq (k₂ + 1) - vSeq k₁ = (vSeq (k₂ + 1) - vSeq k₂) + (vSeq k₂ - vSeq k₁) := by ring
        rw [hsp]
        refine (vL.map_add _ _).trans (max_le ?_ (ih hle'))
        exact (hvSeq_step k₂).trans (pow_le_pow_right_of_le_one' hπ_lt1.le (by omega))
  -- Coordinatewise stabilization of `sSeq k j`!
  have hsSeq_stable : ∀ (j : Fin e) (n k : ℕ), e * n + e ≤ k →
      PowerSeries.coeff n (sSeq k j) = PowerSeries.coeff n (sSeq (e * n + e) j) := by
    intro j n k hk
    let k0 := e * n + e
    have hdiff : vSeq k - vSeq k0 =
        ∑ i : Fin e, (HahnSeries.ofPowerSeries ℤ K₀ (sSeq k i) -
          HahnSeries.ofPowerSeries ℤ K₀ (sSeq k0 i)) • π ^ (i : ℕ) := by
      conv_lhs => rw [hsSeq k, hsSeq k0]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm
    have hge := hbasis_val_ge (fun i => HahnSeries.ofPowerSeries ℤ K₀ (sSeq k i) -
      HahnSeries.ofPowerSeries ℤ K₀ (sSeq k0 i)) j
    rw [← hdiff] at hge
    have hle := hge.trans (hvSeq_cauchy k0 k hk)
    by_contra hne
    let dL : LaurentSeries K₀ := HahnSeries.ofPowerSeries ℤ K₀ (sSeq k j) -
      HahnSeries.ofPowerSeries ℤ K₀ (sSeq k0 j)
    have hd_coeff_ne : dL.coeff (n : ℤ) ≠ 0 := by
      dsimp only [dL]
      rw [HahnSeries.coeff_sub, HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff]
      exact sub_ne_zero.mpr hne
    have hd_ne : dL ≠ 0 := fun h0 => hd_coeff_ne (by rw [h0, HahnSeries.coeff_zero])
    have hd_ord : dL.order ≤ (n : ℤ) := by
      have h1 := HahnSeries.orderTop_le_of_coeff_ne_zero hd_coeff_ne
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hd_ne] at h1
      exact WithTop.coe_le_coe.mp h1
    rw [hval_base dL hd_ne, ← hπ_e, ← zpow_natCast (vL π) e, ← zpow_mul,
      ← zpow_natCast (vL π) (j : ℕ), ← zpow_add₀ hπ_val_ne, ← zpow_natCast (vL π) (k0 + 1)] at hle
    have hlt : vL π ^ ((k0 + 1 : ℕ) : ℤ) < vL π ^ ((e : ℤ) * dL.order + ((j : ℕ) : ℤ)) := by
      apply hπ_zpow_lt
      have hj_lt : (j : ℕ) < e := j.isLt
      have hmul_le : (e : ℤ) * dL.order ≤ (e : ℤ) * (n : ℤ) :=
        mul_le_mul_of_nonneg_left hd_ord (by omega)
      dsimp only [k0]; push_cast; omega
    exact not_lt_of_ge hle hlt
  -- Assemble the limit `v := ∑ j, ofPowerSeries (sLim j) • π ^ j`!
  let sLim (j : Fin e) : PowerSeries K₀ := PowerSeries.mk fun n => PowerSeries.coeff n (sSeq (e * n + e) j)
  let v : L := ∑ j : Fin e, HahnSeries.ofPowerSeries ℤ K₀ (sLim j) • π ^ (j : ℕ)
  have hv_approx : ∀ N : ℕ, vL (v - vSeq (e * N + e)) ≤ vL π ^ (e * N) := by
    intro N
    let k0 := e * N + e
    have hdiff : v - vSeq k0 =
        ∑ j : Fin e, (HahnSeries.ofPowerSeries ℤ K₀ (sLim j) -
          HahnSeries.ofPowerSeries ℤ K₀ (sSeq k0 j)) • π ^ (j : ℕ) := by
      conv_lhs => rw [hsSeq k0]
      dsimp only [v]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => (sub_smul _ _ _).symm
    rw [hdiff]
    have hsum : ∀ T : Finset (Fin e),
        vL (∑ j ∈ T, (HahnSeries.ofPowerSeries ℤ K₀ (sLim j) -
          HahnSeries.ofPowerSeries ℤ K₀ (sSeq k0 j)) • π ^ (j : ℕ)) ≤ vL π ^ (e * N) := by
      intro T; induction T using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha]
        refine (vL.map_add _ _).trans (max_le ?_ ih)
        let dL : LaurentSeries K₀ := HahnSeries.ofPowerSeries ℤ K₀ (sLim a) -
          HahnSeries.ofPowerSeries ℤ K₀ (sSeq k0 a)
        rw [Algebra.smul_def, Valuation.map_mul, Valuation.map_pow]
        change vL (ι dL) * vL π ^ (a : ℕ) ≤ vL π ^ (e * N)
        by_cases hd0 : dL = 0
        · rw [hd0, map_zero, Valuation.map_zero, zero_mul]; exact zero_le
        · have hd_ord : (N : ℤ) ≤ dL.order := by
            by_contra hlt
            push Not at hlt
            have hc0 : dL.coeff dL.order = 0 := by
              dsimp only [dL]
              rw [HahnSeries.coeff_sub]
              cases hord : dL.order with
              | negSucc r =>
                rw [isPowerSeries_ofPowerSeries _ _ (Int.negSucc_lt_zero r),
                    isPowerSeries_ofPowerSeries _ _ (Int.negSucc_lt_zero r), sub_self]
              | ofNat r =>
                rw [hord] at hlt
                have hr_lt : r < N := Int.ofNat_lt.mp hlt
                change (HahnSeries.ofPowerSeries ℤ K₀ (sLim a)).coeff (r : ℤ) -
                  (HahnSeries.ofPowerSeries ℤ K₀ (sSeq k0 a)).coeff (r : ℤ) = 0
                rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
                  PowerSeries.coeff_mk]
                have hst := hsSeq_stable a r k0 (by dsimp only [k0]; nlinarith)
                rw [hst, sub_self]
            exact hd0 (HahnSeries.coeff_order_eq_zero.mp hc0)
          rw [hval_base dL hd0, ← hπ_e, ← zpow_natCast (vL π) e, ← zpow_mul,
            ← zpow_natCast (vL π) (a : ℕ), ← zpow_add₀ hπ_val_ne, ← zpow_natCast (vL π) (e * N)]
          have hge_exp : ((e * N : ℕ) : ℤ) ≤ (e : ℤ) * dL.order + ((a : ℕ) : ℤ) := by
            have hmul := mul_le_mul_of_nonneg_left hd_ord (show (0 : ℤ) ≤ (e : ℤ) by omega)
            push_cast; omega
          rcases eq_or_lt_of_le hge_exp with hEq | hlt
          · rw [hEq]
          · exact (hπ_zpow_lt hlt).le
    exact hsum Finset.univ
  have hv_le1 : vL v ≤ 1 := by
    have hsp : v = (v - vSeq (e * 1 + e)) + vSeq (e * 1 + e) := by ring
    rw [hsp]
    exact (vL.map_add _ _).trans (max_le ((hv_approx 1).trans (pow_le_one' hπ_lt1.le _)) (hvSeq_le1 _))
  refine ⟨v, ?_, ?_⟩
  · -- Prove `v ^ m = 1 + δ` by `hvanish`!
    apply sub_eq_zero.mp
    apply hvanish
    intro N
    let k0 := e * N + e
    have hpow_diff : vL (v ^ m - vSeq k0 ^ m) ≤ vL (v - vSeq k0) := by
      have hfac : ∀ n : ℕ, ∃ Q : L, vL Q ≤ 1 ∧ v ^ n - vSeq k0 ^ n = (v - vSeq k0) * Q := by
        intro n
        induction n with
        | zero => exact ⟨0, by simp, by simp⟩
        | succ n ihn =>
          obtain ⟨Q, hQ_val, hQ_eq⟩ := ihn
          refine ⟨v * Q + vSeq k0 ^ n, ?_, ?_⟩
          · refine (vL.map_add _ _).trans (max_le ?_ ?_)
            · rw [Valuation.map_mul]; exact mul_le_one' hv_le1 hQ_val
            · rw [Valuation.map_pow]; exact pow_le_one' (hvSeq_le1 k0) n
          · have h1 : v ^ (n + 1) - vSeq k0 ^ (n + 1) =
                v * (v ^ n - vSeq k0 ^ n) + (v - vSeq k0) * vSeq k0 ^ n := by ring
            rw [h1, hQ_eq]; ring
      obtain ⟨Q, hQ_val, hQ_eq⟩ := hfac m
      rw [hQ_eq, Valuation.map_mul]
      calc vL (v - vSeq k0) * vL Q ≤ vL (v - vSeq k0) * 1 := mul_le_mul_of_nonneg_left hQ_val zero_le
        _ = vL (v - vSeq k0) := mul_one _
    have hsp : v ^ m - (1 + δ) = (v ^ m - vSeq k0 ^ m) + (vSeq k0 ^ m - (1 + δ)) := by ring
    rw [hsp]
    refine (vL.map_add _ _).trans (max_le ?_ ?_)
    · calc vL (v ^ m - vSeq k0 ^ m) ≤ vL (v - vSeq k0) := hpow_diff
        _ ≤ vL π ^ (e * N) := hv_approx N
        _ ≤ vL π ^ N := pow_le_pow_right_of_le_one' hπ_lt1.le (Nat.le_mul_of_pos_left N he)
    · exact (hvSeq_inv k0).2.trans (pow_le_pow_right_of_le_one' hπ_lt1.le (by
        have := Nat.le_mul_of_pos_left N he; omega))
  · -- Prove `vL (v - 1) < 1` via `v - 1 = (v - vSeq (e + e)) + (vSeq (e + e) - 1)`!
    have hsp : v - 1 = (v - vSeq (e * 1 + e)) + (vSeq (e * 1 + e) - 1) := by ring
    rw [hsp]
    refine (vL.map_add _ _).trans_lt (max_lt ?_ ?_)
    · exact lt_of_le_of_lt ((hv_approx 1).trans (by
        rw [mul_one]; exact (pow_le_pow_right_of_le_one' hπ_lt1.le he).trans_eq (pow_one _))) hπ_lt1
    · exact lt_of_le_of_lt (hvSeq_inv (e * 1 + e)).1 hπ_lt1

/-! ### Section 6B-2: Truncation Approximation, Tame `Y ↦ κ Z^n` Embedding, Elementary Abhyankar, & Unconditional `HasCaseABDichotomy` -/

private theorem laurentPi_pow_w11 (n : ℕ) :
    (laurentPi K₀) ^ n = HahnSeries.single (n : ℤ) (1 : K₀) := by
  induction n with
  | zero => simp [HahnSeries.single_zero_one]
  | succ k ih =>
    rw [pow_succ, ih, laurentPi, HahnSeries.single_mul_single, one_mul]
    congr 1

private theorem laurentPi_zpow_w11 (m : ℤ) :
    (laurentPi K₀) ^ m = HahnSeries.single m (1 : K₀) := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast]; exact laurentPi_pow_w11 k
  · rw [zpow_neg, zpow_natCast]
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [laurentPi_pow_w11 k, HahnSeries.single_mul_single, mul_one, neg_add_cancel,
      HahnSeries.single_zero_one]

private theorem laurentPi_ne_zero_w11 : laurentPi K₀ ≠ 0 := by
  intro h0
  have h1 := congrArg (fun s : LaurentSeries K₀ => s.coeff 1) h0
  simp [laurentPi] at h1

/-- Truncate any `s : LaurentSeries K₀` below order `N : ℕ` into an element of `laurentE0 K₀`. -/
private noncomputable def laurentTruncVal (s : LaurentSeries K₀) (N : ℕ) : LaurentSeries K₀ := by
  classical
  exact if s = 0 then 0
    else ∑ m ∈ Finset.Ico s.order (max s.order (N : ℤ)), HahnSeries.single m (s.coeff m)

private theorem laurentTruncVal_mem_E0 (s : LaurentSeries K₀) (N : ℕ) :
    laurentTruncVal s N ∈ laurentE0 K₀ := by
  classical
  dsimp only [laurentTruncVal]
  split_ifs with hs0
  · exact (laurentE0 K₀).zero_mem
  · refine Finset.sum_induction _ (fun x => x ∈ laurentE0 K₀)
      (fun _ _ ha hb => (laurentE0 K₀).add_mem ha hb) (laurentE0 K₀).zero_mem fun m _ => ?_
    have hsingle : HahnSeries.single m (s.coeff m) =
        algebraMap K₀ (LaurentSeries K₀) (s.coeff m) * (laurentPi K₀) ^ m := by
      rw [algebraMap_eq_hahnC_w11, HahnSeries.C_apply, laurentPi_zpow_w11,
        HahnSeries.single_mul_single, zero_add, mul_one]
    rw [hsingle]
    exact (laurentE0 K₀).mul_mem ((laurentE0 K₀).algebraMap_mem _)
      (zpow_mem (IntermediateField.subset_adjoin K₀ ({laurentPi K₀} : Set (LaurentSeries K₀)) rfl) m)

/-- Truncation of `s : LaurentSeries K₀` viewed in `laurentRelAlg K₀`. -/
private noncomputable def laurentTrunc (s : LaurentSeries K₀) (N : ℕ) : laurentRelAlg K₀ :=
  ⟨laurentTruncVal s N, isIntegral_algebraMap (x := (⟨laurentTruncVal s N, laurentTruncVal_mem_E0 s N⟩ : laurentE0 K₀))⟩

private theorem laurentZVal_sub_laurentTrunc_le (s : LaurentSeries K₀) (N : ℕ) :
    laurentZVal K₀ (s - (laurentTrunc s N : LaurentSeries K₀)) ≤
      laurentZVal K₀ (laurentPi K₀) ^ N := by
  classical
  change laurentZVal K₀ (s - laurentTruncVal s N) ≤ laurentZVal K₀ (laurentPi K₀) ^ N
  by_cases hs0 : s = 0
  · simp [laurentTruncVal, hs0]
  · by_cases hd0 : s - laurentTruncVal s N = 0
    · rw [hd0, Valuation.map_zero]; exact zero_le
    · let d := s - laurentTruncVal s N
      have hd_ord : (N : ℤ) ≤ d.order := by
        by_contra hlt
        push Not at hlt
        have hc0 : d.coeff d.order = 0 := by
          have hcoeff_d : d.coeff d.order = s.coeff d.order - (laurentTruncVal s N).coeff d.order :=
            HahnSeries.coeff_sub
          rw [hcoeff_d, laurentTruncVal]
          simp only [hs0, ↓reduceIte, HahnSeries.coeff_sum]
          by_cases hlt_s : d.order < s.order
          · have h1 : s.coeff d.order = 0 :=
              HahnSeries.coeff_eq_zero_of_lt_orderTop (by
                rw [← HahnSeries.order_eq_orderTop_of_ne_zero hs0]
                exact WithTop.coe_lt_coe.mpr hlt_s)
            have h2 : ∑ m ∈ Finset.Ico s.order (max s.order (N : ℤ)),
                (HahnSeries.single m (s.coeff m)).coeff d.order = 0 := by
              refine Finset.sum_eq_zero fun m hm => ?_
              rw [Finset.mem_Ico] at hm
              exact HahnSeries.coeff_single_of_ne (by omega)
            rw [h1, h2, sub_self]
          · have hmem : d.order ∈ Finset.Ico s.order (max s.order (N : ℤ)) :=
              Finset.mem_Ico.mpr ⟨by omega, lt_of_lt_of_le hlt (le_max_right _ _)⟩
            have h2 : ∑ m ∈ Finset.Ico s.order (max s.order (N : ℤ)),
                (HahnSeries.single m (s.coeff m)).coeff d.order = s.coeff d.order := by
              rw [Finset.sum_eq_single d.order]
              · exact HahnSeries.coeff_single_same _ _
              · intro m _ hmd; exact HahnSeries.coeff_single_of_ne hmd.symm
              · intro hnot; exact absurd hmem hnot
            rw [h2, sub_self]
        exact hd0 (HahnSeries.coeff_order_eq_zero.mp hc0)
      have hd0' : d ≠ 0 := hd0
      change laurentZVal K₀ d ≤ laurentZVal K₀ (laurentPi K₀) ^ N
      rw [laurentZVal_apply_of_ne hd0', laurentPi, laurentZVal_single 1 one_ne_zero,
        ← WithZero.coe_pow, ← ofAdd_nsmul, nsmul_eq_mul]
      exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (by omega))

/-- Approximate any element `α : AdjoinRoot (g.map ιF)` to precision `vL π ^ M` by a polynomial
`C_poly : Polynomial (laurentRelAlg K₀)` evaluated at `AdjoinRoot.root (g.map ιF)`. -/
private theorem F_truncation_approx_w11
    {g : Polynomial (laurentRelAlg K₀)}
    [Fact (Irreducible (g.map (laurentRelAlg K₀).val.toRingHom))]
    (AL : ValuationSubring (AdjoinRoot (g.map (laurentRelAlg K₀).val.toRingHom)))
    (hAL : AL.comap (algebraMap (LaurentSeries K₀) (AdjoinRoot (g.map (laurentRelAlg K₀).val.toRingHom))) =
      ValRing (laurentZVal K₀))
    {e : ℕ} {π : AdjoinRoot (g.map (laurentRelAlg K₀).val.toRingHom)}
    (he : 1 ≤ e) (hπ_ne : π ≠ 0) (hπ_lt1 : AL.valuation π < 1)
    (hπ_e : AL.valuation π ^ e = AL.valuation (algebraMap (LaurentSeries K₀) _ (laurentPi K₀)))
    (hall : ∀ x : AdjoinRoot (g.map (laurentRelAlg K₀).val.toRingHom),
      x ≠ 0 → ∃ m : ℤ, AL.valuation x = (AL.valuation π) ^ m)
    (α : AdjoinRoot (g.map (laurentRelAlg K₀).val.toRingHom)) (M : ℕ) :
    let ιF : laurentRelAlg K₀ →+* LaurentSeries K₀ := (laurentRelAlg K₀).val.toRingHom
    let gL := g.map ιF
    ∃ C_poly : Polynomial (laurentRelAlg K₀),
      AL.valuation (α - (C_poly.map ιF).eval₂ (algebraMap (LaurentSeries K₀) (AdjoinRoot gL))
        (AdjoinRoot.root gL)) ≤ AL.valuation π ^ M := by
  classical
  let ιF : laurentRelAlg K₀ →+* LaurentSeries K₀ := (laurentRelAlg K₀).val.toRingHom
  let gL := g.map ιF
  let L := AdjoinRoot gL
  let θ : L := AdjoinRoot.root gL
  let vL := AL.valuation
  obtain ⟨hle1, _, hval_base⟩ := lyingOver_laurentZVal_props AL hAL
  have hπ_pos : 0 < vL π := zero_lt_iff.mpr ((Valuation.ne_zero_iff vL).mpr hπ_ne)
  have hπ_val_ne : vL π ≠ 0 := (Valuation.ne_zero_iff vL).mpr hπ_ne
  have hπ_zpow_le : ∀ {a b : ℤ}, b ≤ a → vL π ^ a ≤ vL π ^ b := by
    intro a b hba
    have hinv : 1 ≤ (vL π)⁻¹ := (one_lt_inv_iff₀.mpr ⟨hπ_pos, hπ_lt1⟩).le
    have h1 : (vL π)⁻¹ ^ (-a) ≤ (vL π)⁻¹ ^ (-b) := zpow_le_zpow_right₀ hinv (by omega)
    rw [inv_zpow, zpow_neg, inv_inv, inv_zpow, zpow_neg, inv_inv] at h1
    exact h1
  obtain ⟨pL, hpL⟩ := AdjoinRoot.mk_surjective (g := gL) α
  have hα_sum : α = ∑ i ∈ Finset.range (pL.natDegree + 1),
      algebraMap (LaurentSeries K₀) L (pL.coeff i) * θ ^ i := by
    rw [← hpL, ← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  -- Pick `B : ℕ` so `vL (θ ^ i) ≤ vL π ^ (-(B : ℤ))` for all `i ≤ pL.natDegree`!
  have hB_ex : ∃ B : ℕ, ∀ i ≤ pL.natDegree, vL (θ ^ i) ≤ vL π ^ (-(B : ℤ)) := by
    by_cases hθ0 : θ = 0
    · refine ⟨0, fun i _ => ?_⟩
      cases i with
      | zero => rw [pow_zero, Valuation.map_one, Nat.cast_zero, neg_zero, zpow_zero]
      | succ k => rw [hθ0, zero_pow (Nat.succ_ne_zero k), Valuation.map_zero]; exact zero_le
    · obtain ⟨mθ, hmθ⟩ := hall θ hθ0
      refine ⟨pL.natDegree * mθ.natAbs, fun i hi => ?_⟩
      rw [Valuation.map_pow, hmθ, ← zpow_natCast, ← zpow_mul]
      apply hπ_zpow_le
      have h1 : -(mθ.natAbs : ℤ) ≤ mθ := neg_le_of_abs_le (by simp)
      have h2 : -((i : ℤ) * (mθ.natAbs : ℤ)) ≤ (i : ℤ) * mθ := by
        simpa [mul_neg] using mul_le_mul_of_nonneg_left h1 (show (0 : ℤ) ≤ (i : ℤ) by omega)
      have h3 : (i : ℤ) * (mθ.natAbs : ℤ) ≤ (pL.natDegree : ℤ) * (mθ.natAbs : ℤ) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (by omega)
      rw [Int.natCast_natAbs] at h2 h3
      rw [mul_comm mθ]
      push_cast; linarith
  obtain ⟨B, hB⟩ := hB_ex
  let N : ℕ := M + B
  let C_poly : Polynomial (laurentRelAlg K₀) :=
    ∑ i ∈ Finset.range (pL.natDegree + 1), Polynomial.monomial i (laurentTrunc (pL.coeff i) N)
  refine ⟨C_poly, ?_⟩
  have hC_eval : (C_poly.map ιF).eval₂ (algebraMap (LaurentSeries K₀) L) θ =
      ∑ i ∈ Finset.range (pL.natDegree + 1),
        algebraMap (LaurentSeries K₀) L ((laurentTrunc (pL.coeff i) N : LaurentSeries K₀)) * θ ^ i := by
    dsimp only [C_poly]
    rw [Polynomial.map_sum, ← Polynomial.coe_eval₂RingHom, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coe_eval₂RingHom, Polynomial.map_monomial, Polynomial.eval₂_monomial]
    rfl
  have hdiff : α - (C_poly.map ιF).eval₂ (algebraMap (LaurentSeries K₀) L) θ =
      ∑ i ∈ Finset.range (pL.natDegree + 1),
        algebraMap (LaurentSeries K₀) L (pL.coeff i - (laurentTrunc (pL.coeff i) N : LaurentSeries K₀)) *
          θ ^ i := by
    rw [hα_sum, hC_eval, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [map_sub, sub_mul]
  rw [hdiff]
  have hsum_le : ∀ T : Finset ℕ, (∀ i ∈ T, i ≤ pL.natDegree) →
      vL (∑ i ∈ T, algebraMap (LaurentSeries K₀) L
        (pL.coeff i - (laurentTrunc (pL.coeff i) N : LaurentSeries K₀)) * θ ^ i) ≤ vL π ^ M := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; rw [Finset.sum_empty, Valuation.map_zero]; exact zero_le
    | insert a t ha ih =>
      intro hT
      rw [Finset.sum_insert ha]
      refine (vL.map_add _ _).trans (max_le ?_ (ih fun i hi => hT i (Finset.mem_insert_of_mem hi)))
      let da : LaurentSeries K₀ := pL.coeff a - (laurentTrunc (pL.coeff a) N : LaurentSeries K₀)
      rw [Valuation.map_mul]
      have hda_le : vL (algebraMap (LaurentSeries K₀) L da) ≤ vL π ^ (e * N) := by
        by_cases hda0 : da = 0
        · rw [hda0, map_zero, Valuation.map_zero]; exact zero_le
        · have htrunc := laurentZVal_sub_laurentTrunc_le (pL.coeff a) N
          change laurentZVal K₀ da ≤ laurentZVal K₀ (laurentPi K₀) ^ N at htrunc
          have hord : (N : ℤ) ≤ da.order := by
            rw [laurentZVal_apply_of_ne hda0, laurentPi, laurentZVal_single 1 one_ne_zero,
              ← WithZero.coe_pow, ← ofAdd_nsmul, nsmul_eq_mul] at htrunc
            have := Multiplicative.ofAdd_le.mp (WithZero.coe_le_coe.mp htrunc)
            omega
          change AL.valuation (algebraMap (LaurentSeries K₀) L da) ≤ vL π ^ (e * N)
          rw [hval_base da hda0, ← hπ_e, ← zpow_natCast (AL.valuation π) e, ← zpow_mul,
            ← zpow_natCast (vL π) (e * N)]
          apply hπ_zpow_le
          push_cast
          exact mul_le_mul_of_nonneg_left hord (by omega)
      calc vL (algebraMap (LaurentSeries K₀) L da) * vL (θ ^ a)
          ≤ vL π ^ (e * N) * vL π ^ (-(B : ℤ)) :=
            mul_le_mul' hda_le (hB a (hT a (Finset.mem_insert_self a t)))
        _ = vL π ^ (((e * N : ℕ) : ℤ) + -(B : ℤ)) := by rw [← zpow_natCast, ← zpow_add₀ hπ_val_ne]
        _ ≤ vL π ^ (M : ℤ) := hπ_zpow_le (by
            have h1 : N ≤ e * N := Nat.le_mul_of_pos_left N he
            dsimp only [N] at h1 ⊢; omega)
        _ = vL π ^ M := zpow_natCast _ _
  exact hsum_le (Finset.range (pL.natDegree + 1)) fun i hi => Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

/-- Minimal polynomial of `C_poly(root g)` over `F = laurentRelAlg K₀` divides `g` after composition
with `C_poly` and stays equal to `minpoly (LaurentSeries K₀) β'`. -/
private theorem F_minpoly_comp_and_map_w11
    {g : Polynomial (laurentRelAlg K₀)} (hg_monic : g.Monic) (hg_irred : Irreducible g)
    [Fact (Irreducible (g.map (laurentRelAlg K₀).val.toRingHom))]
    (C_poly : Polynomial (laurentRelAlg K₀)) :
    let ιF : laurentRelAlg K₀ →+* LaurentSeries K₀ := (laurentRelAlg K₀).val.toRingHom
    let gL := g.map ιF
    let β' : AdjoinRoot gL :=
      (C_poly.map ιF).eval₂ (algebraMap (LaurentSeries K₀) (AdjoinRoot gL)) (AdjoinRoot.root gL)
    ∃ (P Q_poly : Polynomial (laurentRelAlg K₀)),
      P.Monic ∧ Irreducible P ∧ P.comp C_poly = Q_poly * g ∧
      P.map ιF = minpoly (LaurentSeries K₀) β' := by
  classical
  let F := laurentRelAlg K₀
  let ιF : F →+* LaurentSeries K₀ := F.val.toRingHom
  let gL := g.map ιF
  have : Fact (Irreducible g) := ⟨hg_irred⟩
  let LF := AdjoinRoot g
  let L := AdjoinRoot gL
  let θF : LF := AdjoinRoot.root g
  let θ : L := AdjoinRoot.root gL
  have hθ_root_g : Polynomial.eval₂ ((algebraMap (LaurentSeries K₀) L).comp ιF) θ g = 0 := by
    rw [← Polynomial.eval₂_map, ← Polynomial.aeval_def]
    change Polynomial.aeval (AdjoinRoot.root gL) gL = 0
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  let ιL : LF →+* L := AdjoinRoot.lift ((algebraMap (LaurentSeries K₀) L).comp ιF) θ hθ_root_g
  have : FiniteDimensional F LF := Module.Finite.of_basis (AdjoinRoot.powerBasisAux hg_irred.ne_zero)
  let βF : LF := C_poly.eval₂ (algebraMap F LF) θF
  let β' : L := (C_poly.map ιF).eval₂ (algebraMap (LaurentSeries K₀) L) θ
  have hιL_comp : ιL.comp (algebraMap F LF) = (algebraMap (LaurentSeries K₀) L).comp ιF := by
    ext x
    change AdjoinRoot.lift ((algebraMap (LaurentSeries K₀) L).comp ιF) θ hθ_root_g (AdjoinRoot.of g x) = _
    rw [AdjoinRoot.lift_of hθ_root_g]
  have hιL_βF : ιL βF = β' := by
    dsimp only [βF, β']
    rw [Polynomial.hom_eval₂, hιL_comp, AdjoinRoot.lift_root hθ_root_g, ← Polynomial.eval₂_map]
  have hβF_int : IsIntegral F βF := Algebra.IsIntegral.isIntegral (R := F) βF
  let P : Polynomial F := minpoly F βF
  have hP_monic : P.Monic := minpoly.monic hβF_int
  have hP_irred : Irreducible P := minpoly.irreducible hβF_int
  have hg_dvd_comp : g ∣ P.comp C_poly := by
    have hmin_θF : minpoly F θF = g :=
      (minpoly.eq_of_irreducible_of_monic hg_irred (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]) hg_monic).symm
    rw [← hmin_θF]
    apply minpoly.dvd
    rw [Polynomial.aeval_def, Polynomial.eval₂_comp]
    change P.eval₂ (algebraMap F LF) βF = 0
    rw [← Polynomial.aeval_def]; exact minpoly.aeval F βF
  obtain ⟨Q_poly, hQ_poly⟩ := hg_dvd_comp
  have hP_map_irred : Irreducible (P.map ιF) := laurentRelAlg_irred_stays_irred P hP_monic hP_irred
  have hP_map_eval : Polynomial.aeval β' (P.map ιF) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← hιL_βF, ← hιL_comp, ← Polynomial.hom_eval₂]
    have h0 : P.eval₂ (algebraMap F LF) βF = 0 := by
      rw [← Polynomial.aeval_def]; exact minpoly.aeval F βF
    rw [h0, map_zero]
  have hP_map_min : P.map ιF = minpoly (LaurentSeries K₀) β' :=
    minpoly.eq_of_irreducible_of_monic hP_map_irred hP_map_eval (hP_monic.map ιF)
  exact ⟨P, Q_poly, hP_monic, hP_irred, by rw [mul_comm, ← hQ_poly], hP_map_min⟩

private theorem F_split_const_pi_w11 (a : laurentRelAlg K₀)
    (ha : IsPowerSeries (a : LaurentSeries K₀)) :
    ∃ c : laurentRelAlg K₀, IsPowerSeries (c : LaurentSeries K₀) ∧
      (a : LaurentSeries K₀) =
        HahnSeries.C ((a : LaurentSeries K₀).coeff 0) + laurentPi K₀ * (c : LaurentSeries K₀) := by
  let c : laurentRelAlg K₀ :=
    (a - algebraMap K₀ (laurentRelAlg K₀) ((a : LaurentSeries K₀).coeff 0)) * (laurentPiF K₀)⁻¹
  have hc_eq : (a : LaurentSeries K₀) =
      HahnSeries.C ((a : LaurentSeries K₀).coeff 0) + laurentPi K₀ * (c : LaurentSeries K₀) := by
    have hval : (c : LaurentSeries K₀) =
        ((a : LaurentSeries K₀) - HahnSeries.C ((a : LaurentSeries K₀).coeff 0)) * (laurentPi K₀)⁻¹ := by
      change (laurentRelAlg K₀).val c = _
      dsimp only [c]
      rw [map_mul, map_sub, map_inv₀, (laurentRelAlg K₀).val.commutes, algebraMap_eq_hahnC_w11]; rfl
    rw [hval, mul_comm (laurentPi K₀), mul_assoc, inv_mul_cancel₀ laurentPi_ne_zero_w11, mul_one,
      add_sub_cancel]
  refine ⟨c, ?_, hc_eq⟩
  intro m hm
  have hshift : (laurentPi K₀ * (c : LaurentSeries K₀)).coeff (m + 1) = (c : LaurentSeries K₀).coeff m := by
    rw [laurentPi, HahnSeries.coeff_single_mul_add, one_mul]
  rw [← hshift]
  have hsub : (laurentPi K₀ * (c : LaurentSeries K₀)).coeff (m + 1) =
      (a : LaurentSeries K₀).coeff (m + 1) - (HahnSeries.C ((a : LaurentSeries K₀).coeff 0)).coeff (m + 1) := by
    have h1 := congrArg (fun s : LaurentSeries K₀ => s.coeff (m + 1)) hc_eq
    rw [HahnSeries.coeff_add] at h1
    exact eq_sub_of_add_eq' h1.symm
  rw [hsub]
  rcases lt_or_eq_of_le (show m + 1 ≤ 0 by omega) with hlt | h0
  · rw [ha (m + 1) hlt, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega), sub_self]
  · rw [h0, HahnSeries.C_apply, HahnSeries.coeff_single_same, sub_self]

private theorem F_split_order1_pi_w11 (a : laurentRelAlg K₀)
    (ha : IsPowerSeries (a : LaurentSeries K₀)) (h0 : (a : LaurentSeries K₀).coeff 0 = 0) :
    ∃ b : laurentRelAlg K₀, IsPowerSeries (b : LaurentSeries K₀) ∧
      (a : LaurentSeries K₀) =
        HahnSeries.C ((a : LaurentSeries K₀).coeff 1) * laurentPi K₀ +
          laurentPi K₀ ^ 2 * (b : LaurentSeries K₀) := by
  let b : laurentRelAlg K₀ :=
    (a - algebraMap K₀ (laurentRelAlg K₀) ((a : LaurentSeries K₀).coeff 1) * laurentPiF K₀) *
      ((laurentPiF K₀) ^ 2)⁻¹
  have hb_eq : (a : LaurentSeries K₀) =
      HahnSeries.C ((a : LaurentSeries K₀).coeff 1) * laurentPi K₀ +
        laurentPi K₀ ^ 2 * (b : LaurentSeries K₀) := by
    have hval : (b : LaurentSeries K₀) =
        ((a : LaurentSeries K₀) - HahnSeries.C ((a : LaurentSeries K₀).coeff 1) * laurentPi K₀) *
          (laurentPi K₀ ^ 2)⁻¹ := by
      change (laurentRelAlg K₀).val b = _
      dsimp only [b]
      rw [map_mul, map_sub, map_mul, map_inv₀, map_pow, (laurentRelAlg K₀).val.commutes,
        algebraMap_eq_hahnC_w11]; rfl
    rw [hval, mul_comm (laurentPi K₀ ^ 2), mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero 2 laurentPi_ne_zero_w11), mul_one, add_sub_cancel]
  refine ⟨b, ?_, hb_eq⟩
  intro m hm
  have hshift : (laurentPi K₀ ^ 2 * (b : LaurentSeries K₀)).coeff (m + 2) = (b : LaurentSeries K₀).coeff m := by
    rw [laurentPi_pow_w11 2, Nat.cast_ofNat, HahnSeries.coeff_single_mul_add, one_mul]
  rw [← hshift]
  have hsub : (laurentPi K₀ ^ 2 * (b : LaurentSeries K₀)).coeff (m + 2) =
      (a : LaurentSeries K₀).coeff (m + 2) -
        (HahnSeries.C ((a : LaurentSeries K₀).coeff 1) * laurentPi K₀).coeff (m + 2) := by
    have h1 := congrArg (fun s : LaurentSeries K₀ => s.coeff (m + 2)) hb_eq
    rw [HahnSeries.coeff_add] at h1
    exact eq_sub_of_add_eq' h1.symm
  have hterm1 : HahnSeries.C ((a : LaurentSeries K₀).coeff 1) * laurentPi K₀ =
      HahnSeries.single (1 : ℤ) ((a : LaurentSeries K₀).coeff 1) := by
    rw [HahnSeries.C_apply, laurentPi, HahnSeries.single_mul_single, zero_add, mul_one]
  rw [hsub, hterm1]
  by_cases hm2 : m + 2 < 0
  · rw [ha (m + 2) hm2, HahnSeries.coeff_single_of_ne (by omega), sub_self]
  · by_cases hm0 : m + 2 = 0
    · rw [hm0, h0, HahnSeries.coeff_single_of_ne (by omega), sub_self]
    · have hm1 : m + 2 = 1 := by omega
      rw [hm1, HahnSeries.coeff_single_same, sub_self]

/-- Automorphism `Z ↦ κ * Z` of `LaurentSeries K₀` (`κ ≠ 0`). -/
private noncomputable def laurentScaleHom (κ : K₀) (hκ : κ ≠ 0) :
    LaurentSeries K₀ →+* LaurentSeries K₀ where
  toFun s :=
    { coeff := fun m => κ ^ m * s.coeff m
      isPWO_support' := by
        have hsup : Function.support (fun m : ℤ => κ ^ m * s.coeff m) = s.support := by
          ext m
          simp only [Function.mem_support, HahnSeries.mem_support, ne_eq, mul_eq_zero,
            zpow_ne_zero m hκ, false_or]
        rw [hsup]
        exact s.isPWO_support }
  map_one' := by
    ext m
    change κ ^ m * (1 : LaurentSeries K₀).coeff m = (1 : LaurentSeries K₀).coeff m
    by_cases hm : m = 0
    · subst hm; simp
    · simp [HahnSeries.coeff_one, hm]
  map_zero' := by ext m; change κ ^ m * 0 = 0; simp
  map_add' x y := by
    ext m
    change κ ^ m * (x.coeff m + y.coeff m) = κ ^ m * x.coeff m + κ ^ m * y.coeff m
    rw [mul_add]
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

private def mulZAddHom (n : ℕ) : ℤ →+ ℤ where
  toFun m := (n : ℤ) * m
  map_zero' := mul_zero _
  map_add' _ _ := mul_add _ _ _

private theorem mulZAddHom_injective {n : ℕ} (hn : 0 < n) : Function.Injective (mulZAddHom n) :=
  fun _ _ h => mul_left_cancel₀ (Int.natCast_ne_zero.mpr hn.ne') h

private theorem mulZAddHom_mono {n : ℕ} (hn : 0 < n) (a b : ℤ) :
    mulZAddHom n a ≤ mulZAddHom n b ↔ a ≤ b :=
  mul_le_mul_iff_right₀ (Int.natCast_pos.mpr hn)

/-- The `K₀`-embedding `ι_κn : LaurentSeries K₀ →+* LaurentSeries K₀` sending `Y ↦ κ * Z ^ n`. -/
private noncomputable def laurentSubKappaPow (κ : K₀) (hκ : κ ≠ 0) (n : ℕ) (hn : 0 < n) :
    LaurentSeries K₀ →+* LaurentSeries K₀ :=
  (HahnSeries.embDomainRingHom (mulZAddHom n) (mulZAddHom_injective hn) (mulZAddHom_mono hn)).comp
    (laurentScaleHom κ hκ)

private theorem laurentSubKappaPow_C (κ : K₀) (hκ : κ ≠ 0) (n : ℕ) (hn : 0 < n) (c : K₀) :
    laurentSubKappaPow κ hκ n hn (HahnSeries.C c) = HahnSeries.C c := by
  have hsc : laurentScaleHom κ hκ (HahnSeries.C c) = HahnSeries.C c := by
    ext m
    change κ ^ m * (HahnSeries.C c).coeff m = (HahnSeries.C c).coeff m
    by_cases hm : m = 0
    · subst hm; simp
    · rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hm, mul_zero]
  dsimp only [laurentSubKappaPow]
  rw [RingHom.comp_apply, hsc, HahnSeries.embDomainRingHom_C]

private theorem laurentSubKappaPow_pi (κ : K₀) (hκ : κ ≠ 0) (n : ℕ) (hn : 0 < n) :
    laurentSubKappaPow κ hκ n hn (laurentPi K₀) = HahnSeries.C κ * (laurentPi K₀) ^ n := by
  have hsc : laurentScaleHom κ hκ (laurentPi K₀) = HahnSeries.single (1 : ℤ) κ := by
    ext m
    change κ ^ m * (HahnSeries.single (1 : ℤ) (1 : K₀)).coeff m = (HahnSeries.single (1 : ℤ) κ).coeff m
    by_cases hm : m = 1
    · subst hm; simp
    · rw [HahnSeries.coeff_single_of_ne hm, HahnSeries.coeff_single_of_ne hm, mul_zero]
  dsimp only [laurentSubKappaPow]
  rw [RingHom.comp_apply, hsc, HahnSeries.embDomainRingHom_apply, HahnSeries.embDomain_single]
  change HahnSeries.single ((n : ℤ) * 1) κ = _
  rw [mul_one, laurentPi_pow_w11 n, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]

private theorem laurentSubKappaPow_coeff (κ : K₀) (hκ : κ ≠ 0) (n : ℕ) (hn : 0 < n)
    (s : LaurentSeries K₀) (k : ℤ) :
    (laurentSubKappaPow κ hκ n hn s).coeff k =
      if (n : ℤ) ∣ k then κ ^ (k / (n : ℤ)) * s.coeff (k / (n : ℤ)) else 0 := by
  dsimp only [laurentSubKappaPow]
  rw [RingHom.comp_apply, HahnSeries.embDomainRingHom_apply]
  by_cases hdvd : (n : ℤ) ∣ k
  · obtain ⟨q, hq⟩ := hdvd
    have hq_eq : k / (n : ℤ) = q := by
      rw [hq, Int.mul_ediv_cancel_left q (Int.natCast_ne_zero.mpr hn.ne')]
    have hdvd' : (n : ℤ) ∣ k := ⟨q, hq⟩
    simp only [hdvd', ↓reduceIte, hq_eq]
    have hk_eq : k = (⟨⟨mulZAddHom n, mulZAddHom_injective hn⟩, mulZAddHom_mono hn _ _⟩ : ℤ ↪o ℤ) q := hq
    rw [hk_eq]
    exact HahnSeries.embDomain_coeff (a := q)
  · simp only [hdvd, ↓reduceIte]
    refine HahnSeries.embDomain_of_notMem_range ?_
    rintro ⟨q, hq⟩
    exact hdvd ⟨q, hq.symm⟩

private theorem laurentSubKappaPow_decomp (κ : K₀) (hκ : κ ≠ 0) (n : ℕ) (hn : 0 < n)
    (s : LaurentSeries K₀) :
    ∃ t : Fin n → LaurentSeries K₀,
      s = ∑ r : Fin n, laurentSubKappaPow κ hκ n hn (t r) * (laurentPi K₀) ^ (r : ℕ) := by
  by_cases hs0 : s = 0
  · refine ⟨fun _ => 0, ?_⟩
    simp [hs0]
  · let M₀ : ℤ := s.order / (n : ℤ) - 1
    let t (r : Fin n) : LaurentSeries K₀ :=
      (laurentPi K₀) ^ M₀ * HahnSeries.ofPowerSeries ℤ K₀
        (PowerSeries.mk fun k : ℕ => κ ^ (-(M₀ + (k : ℤ))) * s.coeff ((n : ℤ) * (M₀ + (k : ℤ)) + (r : ℕ)))
    have ht_coeff : ∀ (r : Fin n) (q : ℤ),
        (t r).coeff q = κ ^ (-q) * s.coeff ((n : ℤ) * q + (r : ℕ)) := by
      intro r q
      dsimp only [t]
      rw [laurentPi_zpow_w11 M₀]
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
    · rw [laurentPi_pow_w11 (r₀ : ℕ), hk_decomp]
      change s.coeff ((n : ℤ) * q + (rem : ℕ)) =
        (laurentSubKappaPow κ hκ n hn (t r₀) * HahnSeries.single ((rem : ℕ) : ℤ) 1).coeff
          ((n : ℤ) * q + ((rem : ℕ) : ℤ))
      rw [HahnSeries.coeff_mul_single_add, mul_one, laurentSubKappaPow_coeff,
        ite_eq_left_iff.mpr (fun h => absurd (dvd_mul_right _ _) h),
        Int.mul_ediv_cancel_left q (Int.natCast_ne_zero.mpr hn.ne'), ht_coeff r₀ q,
        ← mul_assoc, ← zpow_add₀ hκ, add_neg_cancel, zpow_zero, one_mul]
    · intro j _ hjr
      rw [laurentPi_pow_w11 (j : ℕ)]
      have hsp : k = (k - (j : ℕ)) + (j : ℕ) := by ring
      rw [hsp, HahnSeries.coeff_mul_single_add, mul_one, laurentSubKappaPow_coeff, ite_eq_right_iff]
      intro ⟨m, hm⟩
      have hdiff : ((rem : ℕ) : ℤ) - ((j : ℕ) : ℤ) = (n : ℤ) * (m - q) := by linarith
      have hj_lt : (j : ℕ) < n := j.isLt
      have hmq0 : m - q = 0 := by nlinarith
      have heqZ : ((rem : ℕ) : ℤ) = ((j : ℕ) : ℤ) := by rw [hmq0, mul_zero] at hdiff; linarith
      exact absurd (Fin.ext (Int.ofNat.inj heqZ).symm) hjr
    · intro hnot; exact absurd (Finset.mem_univ r₀) hnot

/-- Nominally distinct wrapper for the base field `K₀((Y))`, completely preventing
`Algebra`/`SMul` typeclass diamonds and `isDefEq` unfolding against `K₀((Z))`. -/
private structure LaurentY (K₀ : Type u) [Field K₀] where
  val : LaurentSeries K₀

private def laurentYEquiv0 (K₀ : Type u) [Field K₀] : LaurentY K₀ ≃ LaurentSeries K₀ where
  toFun := LaurentY.val
  invFun := LaurentY.mk
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable local instance (K₀ : Type u) [Field K₀] : Field (LaurentY K₀) :=
  (laurentYEquiv0 K₀).field

private noncomputable def laurentYEquiv : LaurentY K₀ ≃+* LaurentSeries K₀ where
  toEquiv := laurentYEquiv0 K₀
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private noncomputable def laurentYToZ (κ : K₀) (hκ : κ ≠ 0) (n : ℕ) (hn : 0 < n) :
    LaurentY K₀ →+* LaurentSeries K₀ :=
  (laurentSubKappaPow κ hκ n hn).comp laurentYEquiv.toRingHom

private theorem laurentSubKappaPow_finrank (κ : K₀) (hκ : κ ≠ 0) (n : ℕ) (hn : 0 < n)
    [Algebra (LaurentY K₀) (LaurentSeries K₀)]
    (halg : ∀ a : LaurentY K₀, algebraMap (LaurentY K₀) (LaurentSeries K₀) a =
      laurentSubKappaPow κ hκ n hn (laurentYEquiv a)) :
    Module.finrank (LaurentY K₀) (LaurentSeries K₀) = n := by
  have hli : LinearIndependent (LaurentY K₀) (fun r : Fin n => (laurentPi K₀) ^ (r : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro t ht r
    apply laurentYEquiv.injective
    rw [map_zero]
    ext q
    have hcoeff := congrArg (fun x : LaurentSeries K₀ => x.coeff ((n : ℤ) * q + (r : ℕ))) ht
    rw [HahnSeries.coeff_zero, HahnSeries.coeff_sum] at hcoeff
    have hterm : ∀ j : Fin n,
        (t j • (laurentPi K₀) ^ (j : ℕ)).coeff ((n : ℤ) * q + (r : ℕ)) =
          if j = r then κ ^ q * (laurentYEquiv (t r)).coeff q else 0 := by
      intro j
      rw [Algebra.smul_def, halg (t j), laurentPi_pow_w11 (j : ℕ)]
      have hadd : (n : ℤ) * q + (r : ℕ) = ((n : ℤ) * q + (r : ℕ) - (j : ℕ)) + (j : ℕ) := by ring
      rw [hadd, HahnSeries.coeff_mul_single_add, mul_one, laurentSubKappaPow_coeff]
      by_cases hjr : j = r
      · subst hjr
        simp only [↓reduceIte, add_sub_cancel_right]
        rw [ite_eq_left_iff.mpr (fun h => absurd (dvd_mul_right _ _) h),
          Int.mul_ediv_cancel_left q (Int.natCast_ne_zero.mpr hn.ne')]
      · simp only [hjr, ↓reduceIte]
        rw [ite_eq_right_iff]
        intro ⟨m, hm⟩
        have hmod : (((r : ℕ) : ℤ) - ((j : ℕ) : ℤ)) % (n : ℤ) = 0 := by
          have h1 : (n : ℤ) * q + ((r : ℕ) : ℤ) - ((j : ℕ) : ℤ) = (n : ℤ) * m := hm
          have h2 : ((r : ℕ) : ℤ) - ((j : ℕ) : ℤ) = (n : ℤ) * (m - q) := by linarith
          rw [h2, Int.mul_emod_right]
        have hlt_r : (r : ℕ) < n := r.isLt
        have hlt_j : (j : ℕ) < n := j.isLt
        have hdiff0 : ((r : ℕ) : ℤ) - ((j : ℕ) : ℤ) = 0 := by
          have hd : (n : ℤ) ∣ (((r : ℕ) : ℤ) - ((j : ℕ) : ℤ)) := Int.dvd_of_emod_eq_zero hmod
          obtain ⟨c, hc⟩ := hd
          have hc0 : c = 0 := by nlinarith
          rw [hc, hc0, mul_zero]
        exact absurd (Fin.ext (by omega)).symm hjr
    have hsum : ∑ j : Fin n, (t j • (laurentPi K₀) ^ (j : ℕ)).coeff ((n : ℤ) * q + (r : ℕ)) =
        κ ^ q * (laurentYEquiv (t r)).coeff q := by
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [hsum] at hcoeff
    exact (mul_eq_zero.mp hcoeff).resolve_left (zpow_ne_zero q hκ)
  have hspan : Submodule.span (LaurentY K₀) (Set.range (fun r : Fin n => (laurentPi K₀) ^ (r : ℕ))) = ⊤ := by
    rw [eq_top_iff]
    intro s _
    obtain ⟨t, ht⟩ := laurentSubKappaPow_decomp κ hκ n hn s
    rw [ht]
    refine Submodule.sum_mem _ fun r _ => ?_
    have hsm : laurentYEquiv.symm (t r) • (laurentPi K₀) ^ (r : ℕ) =
        laurentSubKappaPow κ hκ n hn (t r) * (laurentPi K₀) ^ (r : ℕ) := by
      rw [Algebra.smul_def, halg, RingEquiv.apply_symm_apply]
    rw [← hsm]
    exact Submodule.smul_mem _ (laurentYEquiv.symm (t r)) (Submodule.subset_span ⟨r, rfl⟩)
  let B : Module.Basis (Fin n) (LaurentY K₀) (LaurentSeries K₀) :=
    Module.Basis.mk hli (le_of_eq hspan.symm)
  rw [Module.finrank_eq_card_basis B, Fintype.card_fin]

private theorem finrank_ringEquiv_base_w11 {R S M : Type*} [Field R] [Field S] [AddCommGroup M]
    [Module R M] [Module S M] [Module.Finite R M] [Module.Finite S M]
    (e : R ≃+* S) (hsmul : ∀ (r : R) (m : M), r • m = e r • m) :
    Module.finrank R M = Module.finrank S M := by
  let B := Module.finBasis S M
  have hli : LinearIndependent R (fun i => B i) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hg' : ∑ j, e (g j) • B j = 0 := by
      simpa [hsmul] using hg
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

private theorem finite_ringEquiv_base_w11 {R S M : Type*} [Field R] [Field S] [AddCommGroup M]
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

private theorem val_comap_le_iff_w11 {F L : Type*} [Field F] [Field L]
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

private theorem zeta_eq_one_of_pow_primeToP_close_w11
    (p : ℕ) [Fact p.Prime] [CharP K₀ p]
    {L : Type*} [Field L] [Algebra (LaurentSeries K₀) L]
    (AL : ValuationSubring L)
    (hAL : AL.comap (algebraMap (LaurentSeries K₀) L) = ValRing (laurentZVal K₀))
    {m : ℕ} (hm1 : 1 ≤ m) (hm_ndvd : ¬ p ∣ m) {ζ : L}
    (hζ_pow : ζ ^ m = 1) (hζ_close : AL.valuation (ζ - 1) < 1) :
    ζ = 1 := by
  obtain ⟨hle1, hlt1, _⟩ := lyingOver_laurentZVal_props AL hAL
  let vL := AL.valuation
  by_contra hne
  let Δ : L := ζ - 1
  have hΔ_ne : Δ ≠ 0 := sub_ne_zero.mpr hne
  have hΔ_lt1 : vL Δ < 1 := hζ_close
  have hbinom : ∀ r : ℕ, 1 ≤ r →
      ∃ R : L, vL R ≤ 1 ∧ (1 + Δ) ^ r - (1 + (r : L) * Δ) = Δ ^ 2 * R := by
    intro r hr; induction r with
    | zero => omega
    | succ r ihr =>
      cases r with
      | zero => exact ⟨0, by simp, by simp⟩
      | succ r =>
        obtain ⟨R, hRv, hRe⟩ := ihr (by omega)
        have hnat : vL (((r + 1 : ℕ) : L)) ≤ 1 := by
          have h1 : (((r + 1 : ℕ) : L)) = algebraMap (LaurentSeries K₀) L (HahnSeries.C ((r + 1 : ℕ) : K₀)) := by
            rw [map_natCast, map_natCast]
          rw [h1, hle1, laurentZVal_le_one_iff_isPowerSeries]
          intro s hs; rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)]
        refine ⟨R + Δ * R + ((r + 1 : ℕ) : L),
          (vL.map_add _ _).trans (max_le ((vL.map_add _ _).trans (max_le hRv (by
            rw [Valuation.map_mul]; exact mul_le_one' hΔ_lt1.le hRv))) hnat), ?_⟩
        have hpow1 : (1 + Δ) ^ (r + 1) = 1 + ((r + 1 : ℕ) : L) * Δ + Δ ^ 2 * R := by
          linear_combination hRe
        rw [pow_succ (1 + Δ) (r + 1), hpow1]; push_cast; ring
  obtain ⟨R, hRv, hRe⟩ := hbinom m hm1
  have h1Δ : 1 + Δ = ζ := by dsimp only [Δ]; ring
  rw [h1Δ, hζ_pow] at hRe
  have hneg : -((m : L) * Δ) = Δ ^ 2 * R := by linear_combination hRe
  have hm_val : vL (m : L) = 1 := by
    have hneK : (m : K₀) ≠ 0 := fun h0 => hm_ndvd ((CharP.cast_eq_zero_iff K₀ p m).mp h0)
    have h1 : (m : L) = algebraMap (LaurentSeries K₀) L (HahnSeries.C (m : K₀)) := by
      rw [map_natCast, map_natCast]
    rw [h1]
    have h0 : laurentZVal K₀ (HahnSeries.C (m : K₀)) = 1 := by
      rw [HahnSeries.C_apply, laurentZVal_single 0 hneK]; rfl
    exact le_antisymm ((hle1 _).mpr h0.le) (not_lt.mp (by rw [hlt1, h0]; exact lt_irrefl 1))
  have hvL_lhs : vL (Δ ^ 2 * R) = vL Δ := by
    rw [← hneg, Valuation.map_neg, Valuation.map_mul, hm_val, one_mul]
  have hvL_lt : vL (Δ ^ 2 * R) < vL Δ := by
    rw [Valuation.map_mul, Valuation.map_pow, pow_two]
    have hΔ_pos : 0 < vL Δ := zero_lt_iff.mpr ((Valuation.ne_zero_iff vL).mpr hΔ_ne)
    calc vL Δ * vL Δ * vL R ≤ vL Δ * vL Δ * 1 := mul_le_mul_of_nonneg_left hRv zero_le
      _ = vL Δ * vL Δ := mul_one _
      _ < vL Δ * 1 := mul_lt_mul_of_pos_left hΔ_lt1 hΔ_pos
      _ = vL Δ := mul_one _
  exact hvL_lt.ne hvL_lhs

/-- Helper for Abhyankar's lemma: given `πM_val ∈ M`, `ZL^(e_tame * q) ∈ M`,
`vL(πM_val)^(e_tame * pk) = vL(ZL)^(e_tame * q)`, `f = 1`, and tame `e_tame`-th root
extraction in `M`, we deduce `ZL^q ∈ M`. -/
private theorem zpow_q_mem_of_tame_mth_root_w11
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {L : Type u} [Field L] [Algebra (LaurentSeries K₀) L]
    (AL : ValuationSubring L)
    (hAL : AL.comap (algebraMap (LaurentSeries K₀) L) = ValRing (laurentZVal K₀))
    (M : Subfield L)
    {e_tame q pk : ℕ} (he_tame_pos : 1 ≤ e_tame) (he_tame_ndvd : ¬ p ∣ e_tame)
    {πM_val ZL : L} (hπM_mem : πM_val ∈ M) (hπM_ne : πM_val ≠ 0)
    (hZL_ne : ZL ≠ 0) (hZ_pow_mem : ZL ^ (e_tame * q) ∈ M)
    (hvL_eq : AL.valuation πM_val ^ (e_tame * pk) = AL.valuation ZL ^ (e_tame * q))
    (hf1 : ∀ x : L, AL.valuation x ≤ 1 →
      ∃ c : K₀, AL.valuation (x - algebraMap (LaurentSeries K₀) L (HahnSeries.C c)) < 1)
    (hC_mem : ∀ c : K₀, algebraMap (LaurentSeries K₀) L (HahnSeries.C c) ∈ M)
    (hM_mth : ∀ δ : L, δ ∈ M → AL.valuation δ < 1 →
      ∃ u : L, u ∈ M ∧ u ^ e_tame = 1 + δ ∧ AL.valuation (u - 1) < 1) :
    ZL ^ q ∈ M := by
  let vL := AL.valuation
  obtain ⟨hle1, hlt1, _⟩ := lyingOver_laurentZVal_props AL hAL
  let w : L := πM_val ^ pk * (ZL ^ q)⁻¹
  have hw_val : vL w = 1 := by
    have hpow_eq : vL w ^ e_tame = 1 := by
      dsimp only [w]
      rw [Valuation.map_mul, Valuation.map_pow, map_inv₀, Valuation.map_pow, mul_pow, ← pow_mul,
        inv_pow, ← pow_mul, mul_comm pk e_tame, hvL_eq, mul_comm q e_tame]
      exact mul_inv_cancel₀ (pow_ne_zero (e_tame * q) ((Valuation.ne_zero_iff vL).mpr hZL_ne))
    by_contra hne1
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · have h1 : vL w ^ e_tame < 1 := by
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le he_tame_pos
        rw [hr, add_comm, pow_succ]
        calc vL w ^ r * vL w ≤ 1 * vL w := mul_le_mul_of_nonneg_right (pow_le_one' hlt.le r) zero_le
          _ = vL w := one_mul _
          _ < 1 := hlt
      exact h1.ne hpow_eq
    · exact (one_lt_pow₀ hgt (by omega)).ne' hpow_eq
  have hw_pow_mem : w ^ e_tame ∈ M := by
    have h1 : w ^ e_tame = πM_val ^ (e_tame * pk) * (ZL ^ (e_tame * q))⁻¹ := by
      dsimp only [w]
      rw [mul_pow, ← pow_mul, inv_pow, ← pow_mul, mul_comm pk, mul_comm q]
    rw [h1]
    exact M.mul_mem (pow_mem hπM_mem (e_tame * pk)) (M.inv_mem hZ_pow_mem)
  obtain ⟨w₀, hw₀_lt⟩ := hf1 w hw_val.le
  have hw₀_ne : w₀ ≠ 0 := fun h0 => by
    rw [h0, map_zero, map_zero, sub_zero, hw_val] at hw₀_lt; exact lt_irrefl 1 hw₀_lt
  have hv_Cw0 : vL (algebraMap (LaurentSeries K₀) L (HahnSeries.C w₀)) = 1 := by
    have h0 : laurentZVal K₀ (HahnSeries.C w₀) = 1 := by
      rw [HahnSeries.C_apply, laurentZVal_single 0 hw₀_ne]; rfl
    exact le_antisymm ((hle1 _).mpr h0.le) (not_lt.mp (by rw [hlt1, h0]; exact lt_irrefl 1))
  have hCw0_ne : algebraMap (LaurentSeries K₀) L (HahnSeries.C w₀) ≠ 0 :=
    (Valuation.ne_zero_iff vL).mp (by rw [hv_Cw0]; exact one_ne_zero)
  have hCw0_mem : algebraMap (LaurentSeries K₀) L (HahnSeries.C w₀) ∈ M := hC_mem w₀
  let w1 : L := w * (algebraMap (LaurentSeries K₀) L (HahnSeries.C w₀))⁻¹
  have hw1_close : vL (w1 - 1) < 1 := by
    have h1 : w1 - 1 = (w - algebraMap (LaurentSeries K₀) L (HahnSeries.C w₀)) *
        (algebraMap (LaurentSeries K₀) L (HahnSeries.C w₀))⁻¹ := by
      dsimp only [w1]; rw [sub_mul, mul_inv_cancel₀ hCw0_ne]
    rw [h1, Valuation.map_mul, map_inv₀, hv_Cw0, inv_one, mul_one]; exact hw₀_lt
  have hw1_pow_close : vL (w1 ^ e_tame - 1) < 1 := by
    have hfac : ∀ m : ℕ, ∃ Q : L, vL Q ≤ 1 ∧ w1 ^ m - 1 = (w1 - 1) * Q := by
      intro m; induction m with
      | zero => exact ⟨0, by simp, by simp⟩
      | succ r ihr =>
        obtain ⟨Q, hQv, hQe⟩ := ihr
        have hw1_le1 : vL w1 ≤ 1 := by
          dsimp only [w1]; rw [Valuation.map_mul, map_inv₀, hw_val, hv_Cw0, inv_one, mul_one]
        refine ⟨w1 * Q + 1, (vL.map_add _ _).trans (max_le (by
          rw [Valuation.map_mul]; exact mul_le_one' hw1_le1 hQv) (by simp)), ?_⟩
        have hsp : w1 ^ (r + 1) - 1 = w1 * (w1 ^ r - 1) + (w1 - 1) := by ring
        rw [hsp, hQe]; ring
    obtain ⟨Q, hQv, hQe⟩ := hfac e_tame
    rw [hQe, Valuation.map_mul]
    calc vL (w1 - 1) * vL Q ≤ vL (w1 - 1) * 1 := mul_le_mul_of_nonneg_left hQv zero_le
      _ = vL (w1 - 1) := mul_one _
      _ < 1 := hw1_close
  have hw1_pow_mem : w1 ^ e_tame ∈ M := by
    dsimp only [w1]; rw [mul_pow, inv_pow]
    exact M.mul_mem hw_pow_mem (M.inv_mem (pow_mem hCw0_mem e_tame))
  obtain ⟨vM, hvM_mem, hvM_pow, hvM_close⟩ :=
    hM_mth (w1 ^ e_tame - 1) (M.sub_mem hw1_pow_mem M.one_mem) hw1_pow_close
  have hvM_valL : vL vM = 1 := by
    have hsp : vM = 1 + (vM - 1) := by ring
    rw [hsp, vL.map_add_of_distinct_val (by rw [Valuation.map_one]; exact hvM_close.ne'),
      max_eq_left (by rw [Valuation.map_one]; exact hvM_close.le), Valuation.map_one]
  have hvM_neL : vM ≠ 0 := (Valuation.ne_zero_iff vL).mp (by rw [hvM_valL]; exact one_ne_zero)
  let ζ : L := w1 * vM⁻¹
  have hζ_pow : ζ ^ e_tame = 1 := by
    have hvM_powL : vM ^ e_tame = w1 ^ e_tame := by
      have h1 : 1 + (w1 ^ e_tame - 1) = w1 ^ e_tame := by ring
      exact hvM_pow.trans h1
    dsimp only [ζ]; rw [mul_pow, inv_pow, hvM_powL, mul_inv_cancel₀ (pow_ne_zero _ (by
      intro h0; rw [h0, zero_sub, Valuation.map_neg, Valuation.map_one] at hw1_close
      exact lt_irrefl 1 hw1_close))]
  have hζ_close : vL (ζ - 1) < 1 := by
    have h1 : ζ - 1 = ((w1 - 1) - (vM - 1)) * vM⁻¹ := by
      dsimp only [ζ]; rw [sub_mul, sub_mul, sub_mul, mul_inv_cancel₀ hvM_neL]; ring
    rw [h1, Valuation.map_mul, map_inv₀, hvM_valL, inv_one, mul_one]
    exact (vL.map_sub _ _).trans_lt (max_lt hw1_close hvM_close)
  have hζ_eq1 : ζ = 1 :=
    zeta_eq_one_of_pow_primeToP_close_w11 p AL hAL he_tame_pos he_tame_ndvd hζ_pow hζ_close
  have hw_mem : w ∈ M := by
    have hw1_eq : w1 = vM := by
      calc w1 = ζ * vM := by dsimp only [ζ]; rw [mul_assoc, inv_mul_cancel₀ hvM_neL, mul_one]
        _ = vM := by rw [hζ_eq1, one_mul]
    have hw_eq : w = vM * algebraMap (LaurentSeries K₀) L (HahnSeries.C w₀) := by
      rw [← hw1_eq]; dsimp only [w1]; rw [mul_assoc, inv_mul_cancel₀ hCw0_ne, mul_one]
    rw [hw_eq]; exact M.mul_mem hvM_mem hCw0_mem
  have h1 : ZL ^ q = πM_val ^ pk * w⁻¹ := by
    dsimp only [w]
    rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hπM_ne), one_mul]
  rw [h1]; exact M.mul_mem (pow_mem hπM_mem pk) (M.inv_mem hw_mem)

/-- **Step B1 — All-Characteristic Elementary Abhyankar's Lemma (`e = p^k`) under `f = 1`:** -/
private theorem abhyankar_pow_p_of_f1_w11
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
    (he1 : 1 ≤ e) (hπ_ne : π ≠ 0) (hπ_lt1 : AL.valuation π < 1)
    (hπ_e : AL.valuation π ^ e = AL.valuation (algebraMap (LaurentSeries K₀) _ (laurentPi K₀)))
    (hall : ∀ x, x ≠ 0 → ∃ m : ℤ, AL.valuation x = (AL.valuation π) ^ m)
    (hmax : ∀ x, AL.valuation x < 1 ↔ AL.valuation x ≤ AL.valuation π)
    (hf1 : ∀ x, AL.valuation x ≤ 1 →
      ∃ c : K₀, AL.valuation (x - algebraMap (LaurentSeries K₀) _ (HahnSeries.C c)) < 1) :
    ∃ k : ℕ, e = p ^ k := by
  classical
  let F := laurentRelAlg K₀
  let ιF : F →+* LaurentSeries K₀ := F.val.toRingHom
  let K_Z := LaurentSeries K₀
  let gL : Polynomial K_Z := g.map ιF
  have hgL_irred : Irreducible gL := laurentRelAlg_irred_stays_irred g hg_monic hg_irred
  let L := AdjoinRoot gL
  let θ : L := AdjoinRoot.root gL
  have : FiniteDimensional K_Z L := Module.Finite.of_basis (AdjoinRoot.powerBasisAux hgL_irred.ne_zero)
  obtain ⟨hle1, hlt1, _⟩ := lyingOver_laurentZVal_props AL hAL
  obtain ⟨hfin_e, _⟩ := laurent_f1_defectless_and_mth_root p AL hAL he1 hπ_ne hπ_lt1 hπ_e hall hmax hf1
  let vL := AL.valuation
  let ι_κn : K_Z →+* K_Z := laurentSubKappaPow κ hκ n hn_pos
  let ιY_Z : LaurentY K₀ →+* K_Z := laurentYToZ κ hκ n hn_pos
  let fZ : Polynomial K_Z := f.map (Polynomial.eval₂RingHom (algebraMap K₀ K_Z) (laurentPi K₀))
  let fY : Polynomial (LaurentY K₀) := fZ.map laurentYEquiv.symm.toRingHom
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
  have hfY_ne : fY ≠ 0 := by
    intro h0
    exact hfZ_ne (Polynomial.map_injective _ laurentYEquiv.symm.injective (h0.trans (Polynomial.map_zero _).symm))
  have hfY_deg : fY.natDegree ≤ f.natDegree :=
    (Polynomial.natDegree_map_le).trans Polynomial.natDegree_map_le
  have hgL_dvd_fZ : gL ∣ fZ.map ι_κn := by
    have hcomp1 : ιF.comp (Polynomial.eval₂RingHom (algebraMap K₀ F)
        (algebraMap K₀ F κ * (laurentPiF K₀) ^ n)) =
        ι_κn.comp (Polynomial.eval₂RingHom (algebraMap K₀ K_Z) (laurentPi K₀)) := by
      apply Polynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        change algebraMap K₀ K_Z c = ι_κn (algebraMap K₀ K_Z c)
        rw [algebraMap_eq_hahnC_w11, laurentSubKappaPow_C]
      · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
          map_mul, map_pow]
        change algebraMap K₀ K_Z κ * (laurentPi K₀) ^ n = ι_κn (laurentPi K₀)
        rw [algebraMap_eq_hahnC_w11, laurentSubKappaPow_pi]
    have h1 := Polynomial.map_dvd ιF hg_dvd
    rwa [Polynomial.map_map, hcomp1, ← Polynomial.map_map] at h1
  let _ : Algebra (LaurentY K₀) K_Z := ιY_Z.toAlgebra
  have halg_YL : ∀ a : LaurentY K₀, algebraMap (LaurentY K₀) L a = algebraMap K_Z L (ιY_Z a) :=
    fun a => IsScalarTower.algebraMap_apply (LaurentY K₀) K_Z L a
  have hfin_YZ_eq : Module.finrank (LaurentY K₀) K_Z = n :=
    laurentSubKappaPow_finrank κ hκ n hn_pos fun _ => rfl
  let M : IntermediateField (LaurentY K₀) L := IntermediateField.adjoin (LaurentY K₀) ({θ} : Set L)
  have hθ_root_fY : Polynomial.aeval θ fY = 0 := by
    rw [Polynomial.aeval_def]
    have hcomp : (algebraMap (LaurentY K₀) L).comp laurentYEquiv.symm.toRingHom =
        (algebraMap K_Z L).comp ι_κn := by
      ext s
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, halg_YL]
      dsimp only [ιY_Z, laurentYToZ]
      simp; rfl
    change (fZ.map laurentYEquiv.symm.toRingHom).eval₂ (algebraMap (LaurentY K₀) L) θ = 0
    rw [Polynomial.eval₂_map, hcomp, ← Polynomial.eval₂_map, ← Polynomial.aeval_def]
    obtain ⟨Q, hQ⟩ := hgL_dvd_fZ
    rw [hQ, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  have hθ_int_Y : IsIntegral (LaurentY K₀) θ := by
    refine ⟨Polynomial.C fY.leadingCoeff⁻¹ * fY, ?_, ?_⟩
    · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hfY_ne)]
    · rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
      have h0 : fY.eval₂ (algebraMap (LaurentY K₀) L) θ = 0 := hθ_root_fY
      rw [h0, mul_zero]
  let pbM := IntermediateField.adjoin.powerBasis (K := LaurentY K₀) hθ_int_Y
  have hfinM_Y : Module.Finite (LaurentY K₀) M := Module.Finite.of_basis pbM.basis
  have hfinrank_M_le : Module.finrank (LaurentY K₀) M ≤ f.natDegree := by
    rw [Module.finrank_eq_card_basis pbM.basis, Fintype.card_fin]
    change (minpoly (LaurentY K₀) θ).natDegree ≤ f.natDegree
    have hdvd := minpoly.dvd (LaurentY K₀) θ hθ_root_fY
    exact (Polynomial.natDegree_le_of_dvd hdvd hfY_ne).trans hfY_deg
  let algM_Z : Algebra K_Z M := ((algebraMap (LaurentY K₀) M).comp laurentYEquiv.symm.toRingHom).toAlgebra
  have halg_M_val : ∀ s : K_Z, (@algebraMap K_Z M _ _ algM_Z s).1 = algebraMap K_Z L (ι_κn s) := fun s => by
    change algebraMap (LaurentY K₀) L (laurentYEquiv.symm s) = _
    rw [halg_YL]; dsimp only [ιY_Z, laurentYToZ]; simp; rfl
  have hfinM : @Module.Finite K_Z M _ _ algM_Z.toModule :=
    @finite_ringEquiv_base_w11 (LaurentY K₀) K_Z M _ _ _ _ algM_Z.toModule hfinM_Y
      laurentYEquiv fun r m => by
        rw [Algebra.smul_def]
        change algebraMap (LaurentY K₀) M r * m =
          algebraMap (LaurentY K₀) M (laurentYEquiv.symm (laurentYEquiv r)) * m
        rw [RingEquiv.symm_apply_apply]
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
        rw [laurentSubKappaPow_coeff, ite_eq_left_iff.mpr (fun h => absurd (dvd_mul_right _ _) h),
          Int.mul_ediv_cancel_left m (Int.natCast_ne_zero.mpr hn_pos.ne')] at h0
        exact mul_ne_zero (zpow_ne_zero m hκ) hne h0
      · intro hps k hk
        rw [laurentSubKappaPow_coeff]
        split_ifs with hdvd
        · obtain ⟨q, hq⟩ := hdvd
          have hq_neg : q < 0 := by
            have : (n : ℤ) * q < 0 := hq ▸ hk
            nlinarith
          have hq_eq : k / (n : ℤ) = q := by
            rw [hq, Int.mul_ediv_cancel_left q (Int.natCast_ne_zero.mpr hn_pos.ne')]
          rw [hq_eq, hps q hq_neg, mul_zero]
        · rfl
  obtain ⟨eM, πM, heM1, _, hπM_ne, hπM_lt1, hπM_e, hallM, hmaxM⟩ :=
    @laurent_finite_ext_discrete_uniformizer K₀ _ M _ algM_Z hfinM AM hAM_comap
  have hAM_val_le_iff : ∀ a b : M, AM.valuation a ≤ AM.valuation b ↔ vL a.1 ≤ vL b.1 :=
    fun a b => val_comap_le_iff_w11 M.val.toRingHom AL a b
  have hAM_val_lt_iff : ∀ a b : M, AM.valuation a < AM.valuation b ↔ vL a.1 < vL b.1 :=
    fun a b => by rw [← not_le, ← not_le, hAM_val_le_iff]
  have hAM_val_eq_iff : ∀ a b : M, AM.valuation a = AM.valuation b ↔ vL a.1 = vL b.1 :=
    fun a b => by rw [le_antisymm_iff, le_antisymm_iff, hAM_val_le_iff, hAM_val_le_iff]
  have hf1_M : ∀ x : M, AM.valuation x ≤ 1 →
      ∃ c : K₀, AM.valuation (x - @algebraMap K_Z M _ _ algM_Z (HahnSeries.C c)) < 1 := by
    intro x hx
    have hxL : vL x.1 ≤ 1 := by
      have h1 : vL x.1 ≤ vL (1 : M).1 := (hAM_val_le_iff x 1).mp (by simpa using hx)
      change vL x.1 ≤ vL 1 at h1
      rwa [Valuation.map_one] at h1
    obtain ⟨c, hc⟩ := hf1 x.1 hxL
    refine ⟨c, ?_⟩
    have hc' : vL (x - @algebraMap K_Z M _ _ algM_Z (HahnSeries.C c)).1 < vL (1 : M).1 := by
      have hmap : (@algebraMap K_Z M _ _ algM_Z (HahnSeries.C c)).1 = algebraMap K_Z L (HahnSeries.C c) := by
        rw [halg_M_val, laurentSubKappaPow_C]
      change vL (x.1 - (@algebraMap K_Z M _ _ algM_Z (HahnSeries.C c)).1) < vL 1
      rw [hmap, Valuation.map_one]; exact hc
    simpa using (hAM_val_lt_iff _ 1).mpr hc'
  obtain ⟨hfin_eM, hmth_M⟩ :=
    @laurent_f1_defectless_and_mth_root K₀ _ p hp _ M _ algM_Z hfinM AM hAM_comap
      eM πM heM1 hπM_ne hπM_lt1 hπM_e hallM hmaxM hf1_M
  have hfin_eM_Y : Module.finrank (LaurentY K₀) M = eM := by
    rw [← hfin_eM]
    exact @finrank_ringEquiv_base_w11 (LaurentY K₀) K_Z M _ _ _ _ algM_Z.toModule hfinM_Y hfinM
      laurentYEquiv fun r m => by
        rw [Algebra.smul_def]
        change algebraMap (LaurentY K₀) M r * m =
          algebraMap (LaurentY K₀) M (laurentYEquiv.symm (laurentYEquiv r)) * m
        rw [RingEquiv.symm_apply_apply]
  let e_tame := primeToPPart p eM
  have he_tame_pos : 1 ≤ e_tame := primeToPPart_pos p (by omega : eM ≠ 0)
  have he_tame_ndvd : ¬ p ∣ e_tame := primeToPPart_not_dvd hp.out (by omega : eM ≠ 0)
  have he_tame_dvd : e_tame ∣ eM := primeToPPart_dvd p eM
  have he_tame_le : e_tame ≤ f.natDegree :=
    (Nat.le_of_dvd (by omega) he_tame_dvd).trans (hfin_eM_Y ▸ hfinrank_M_le)
  have hpow_p : ∃ k : ℕ, eM = e_tame * p ^ k := by
    refine ⟨eM.factorization p, ?_⟩
    dsimp only [e_tame, primeToPPart]
    exact (Nat.div_mul_cancel (Nat.ordProj_dvd eM p)).symm
  obtain ⟨k, heM_fac⟩ := hpow_p
  obtain ⟨q, hnq⟩ := hdiv e_tame he_tame_pos he_tame_le he_tame_ndvd
  have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => hn_pos.ne' (by rw [hnq, h0, mul_zero])
  have hq_ndvd : ¬ p ∣ q := fun hdvd => hn_ndvd (by rw [hnq]; exact dvd_mul_of_dvd_right hdvd _)
  let ZL : L := algebraMap K_Z L (laurentPi K₀)
  have hZL_ne : ZL ≠ 0 := (_root_.map_ne_zero _).mpr laurentPi_ne_zero_w11
  have hZ_pow_n_mem : ZL ^ n ∈ M := by
    have hY_mem : algebraMap K_Z L (ι_κn (laurentPi K₀)) ∈ M := by
      rw [← halg_M_val]; exact (@algebraMap K_Z M _ _ algM_Z (laurentPi K₀)).2
    have hκinv_mem : algebraMap K_Z L (HahnSeries.C κ⁻¹) ∈ M := by
      have h1 := (@algebraMap K_Z M _ _ algM_Z (HahnSeries.C κ⁻¹)).2
      rwa [halg_M_val, laurentSubKappaPow_C] at h1
    have hprod : algebraMap K_Z L (HahnSeries.C κ⁻¹) * algebraMap K_Z L (ι_κn (laurentPi K₀)) = ZL ^ n := by
      rw [laurentSubKappaPow_pi, ← map_mul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hκ,
        map_one, one_mul, map_pow]
    rw [← hprod]
    exact M.mul_mem hκinv_mem hY_mem
  have hvL_πM_eM : vL πM.1 ^ eM = vL ZL ^ n := by
    have h1 := (hAM_val_eq_iff (πM ^ eM) (@algebraMap K_Z M _ _ algM_Z (laurentPi K₀))).mp (by
      rw [Valuation.map_pow]; exact hπM_e)
    have hmapY : (@algebraMap K_Z M _ _ algM_Z (laurentPi K₀)).1 =
        algebraMap K_Z L (HahnSeries.C κ) * ZL ^ n := by
      rw [halg_M_val, laurentSubKappaPow_pi, map_mul, map_pow]
    rw [SubmonoidClass.coe_pow, Valuation.map_pow, hmapY, Valuation.map_mul, Valuation.map_pow] at h1
    have hvκ : vL (algebraMap K_Z L (HahnSeries.C κ)) = 1 := by
      have h0 : laurentZVal K₀ (HahnSeries.C κ) = 1 := by
        rw [HahnSeries.C_apply, laurentZVal_single 0 hκ]; rfl
      exact le_antisymm ((hle1 _).mpr h0.le) (not_lt.mp (by rw [hlt1, h0]; exact lt_irrefl 1))
    rwa [hvκ, one_mul] at h1
  have hZq_mem : ZL ^ q ∈ M := by
    have hZ_pow_mem' : ZL ^ (e_tame * q) ∈ M.toSubfield := by
      change ZL ^ (e_tame * q) ∈ M; rwa [← hnq]
    have hvL_eq' : AL.valuation πM.1 ^ (e_tame * p ^ k) = AL.valuation ZL ^ (e_tame * q) := by
      rw [← heM_fac, ← hnq]; exact hvL_πM_eM
    have hC_mem : ∀ c : K₀, algebraMap K_Z L (HahnSeries.C c) ∈ M.toSubfield := by
      intro c
      have h1 := (@algebraMap K_Z M _ _ algM_Z (HahnSeries.C c)).2
      rwa [halg_M_val, laurentSubKappaPow_C] at h1
    have hM_mth : ∀ δ : L, δ ∈ M.toSubfield → AL.valuation δ < 1 →
        ∃ u : L, u ∈ M.toSubfield ∧ u ^ e_tame = 1 + δ ∧ AL.valuation (u - 1) < 1 := by
      intro δ hδ_mem hδ_lt
      let δM : M := ⟨δ, hδ_mem⟩
      have hδM_lt1 : AM.valuation δM < 1 := by
        have h1 : AM.valuation δM < AM.valuation 1 :=
          (hAM_val_lt_iff δM 1).mpr (by change vL δ < vL 1; rwa [Valuation.map_one])
        rwa [Valuation.map_one] at h1
      obtain ⟨vM, hvM_pow, hvM_close⟩ := hmth_M e_tame he_tame_pos he_tame_ndvd δM hδM_lt1
      have hvM_closeL : vL (vM.1 - 1) < 1 := by
        have h1 : vL (vM - 1).1 < vL (1 : M).1 :=
          (hAM_val_lt_iff (vM - 1) 1).mp (by rwa [Valuation.map_one])
        change vL (vM.1 - 1) < vL 1 at h1
        rwa [Valuation.map_one] at h1
      refine ⟨vM.1, vM.2, ?_, hvM_closeL⟩
      have h1 := congrArg Subtype.val hvM_pow
      exact h1
    exact zpow_q_mem_of_tame_mth_root_w11 p AL hAL M.toSubfield he_tame_pos he_tame_ndvd
      πM.2 (fun h0 => hπM_ne (Subtype.ext h0)) hZL_ne hZ_pow_mem' hvL_eq' hf1 hC_mem hM_mth
  have hspan_ML : Submodule.span M (Set.range (fun i : Fin q => ZL ^ (i : ℕ))) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hKZ_in_span : ∀ s : K_Z,
        algebraMap K_Z L s ∈ Submodule.span M (Set.range (fun i : Fin q => ZL ^ (i : ℕ))) := by
      intro s
      obtain ⟨t, hs_eq⟩ := laurentSubKappaPow_decomp κ hκ n hn_pos s
      rw [hs_eq, map_sum]
      refine Submodule.sum_mem _ fun r _ => ?_
      rw [map_mul, map_pow]
      let quo := (r : ℕ) / q
      let rem := (r : ℕ) % q
      have hrem_lt : rem < q := Nat.mod_lt _ (by omega)
      have hr_eq : (r : ℕ) = q * quo + rem := (Nat.div_add_mod (r : ℕ) q).symm
      rw [hr_eq, pow_add, pow_mul, ← mul_assoc]
      have htr_mem : algebraMap K_Z L (ι_κn (t r)) ∈ M := by
        rw [← halg_M_val]; exact (@algebraMap K_Z M _ _ algM_Z (t r)).2
      let coeffM : M := ⟨algebraMap K_Z L (ι_κn (t r)) * (ZL ^ q) ^ quo, M.mul_mem htr_mem (pow_mem hZq_mem quo)⟩
      change coeffM • ZL ^ rem ∈ _
      exact Submodule.smul_mem _ coeffM (Submodule.subset_span ⟨⟨rem, hrem_lt⟩, rfl⟩)
    obtain ⟨pL, hpL⟩ := AdjoinRoot.mk_surjective (g := gL) x
    rw [← hpL, ← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    refine Submodule.sum_mem _ fun j _ => ?_
    have hθj_mem : θ ^ j ∈ M := pow_mem (IntermediateField.subset_adjoin (LaurentY K₀) {θ} rfl) j
    have hmul : algebraMap K_Z L (pL.coeff j) * θ ^ j =
        (⟨θ ^ j, hθj_mem⟩ : M) • algebraMap K_Z L (pL.coeff j) := by
      change _ = θ ^ j * algebraMap K_Z L (pL.coeff j); ring
    rw [hmul]
    exact Submodule.smul_mem _ _ (hKZ_in_span (pL.coeff j))
  have hfin_ML : Module.Finite M L := by
    refine Module.Finite.of_fg_top ?_
    rw [← hspan_ML]; exact Submodule.fg_span (Set.finite_range _)
  have hfin_ML_le : Module.finrank M L ≤ q := by
    let f_lin : (Fin q → M) →ₗ[M] L := Fintype.linearCombination M (fun i : Fin q => ZL ^ (i : ℕ))
    have hsurj : Function.Surjective f_lin := by
      rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hspan_ML]
    calc Module.finrank M L ≤ Module.finrank M (Fin q → M) :=
          LinearMap.finrank_le_finrank_of_surjective hsurj
      _ = q := by rw [Module.finrank_pi, Fintype.card_fin]
  have hfin_ML_pos : 0 < Module.finrank M L := Module.finrank_pos
  have hfin_YZ : Module.Finite (LaurentY K₀) K_Z := Module.finite_of_finrank_pos (hfin_YZ_eq ▸ hn_pos)
  have htower1 : Module.finrank (LaurentY K₀) L = n * e := by
    have h1 := Module.finrank_mul_finrank (LaurentY K₀) K_Z L
    rw [hfin_YZ_eq, hfin_e] at h1
    exact h1.symm
  have htower2 : Module.finrank (LaurentY K₀) L = eM * Module.finrank M L := by
    have h1 := Module.finrank_mul_finrank (LaurentY K₀) M L
    rw [hfin_eM_Y] at h1
    exact h1.symm
  have heq_prod : q * e = p ^ k * Module.finrank M L := by
    have h1 : n * e = eM * Module.finrank M L := htower1.symm.trans htower2
    rw [hnq, heM_fac] at h1
    have h2 : e_tame * (q * e) = e_tame * (p ^ k * Module.finrank M L) := by
      rw [← mul_assoc, ← mul_assoc]; exact h1
    exact Nat.eq_of_mul_eq_mul_left he_tame_pos h2
  have hcop : Nat.Coprime q (p ^ k) :=
    ((hp.out.coprime_iff_not_dvd.mpr hq_ndvd).symm).pow_right k
  have hq_dvd_ML : q ∣ Module.finrank M L :=
    hcop.dvd_of_dvd_mul_left ⟨e, heq_prod.symm⟩
  have hML_eq_q : Module.finrank M L = q :=
    le_antisymm hfin_ML_le (Nat.le_of_dvd hfin_ML_pos hq_dvd_ML)
  rw [hML_eq_q, mul_comm (p ^ k) q] at heq_prod
  exact ⟨k, Nat.eq_of_mul_eq_mul_left hq_pos heq_prod⟩

/-- **Step B2 — Eisenstein Witness Construction from `f = 1` and `e = p^k = g.natDegree ≥ 2`:** -/
private theorem caseB_eisenstein_of_f1_pow_p_w11
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    (g : Polynomial (laurentRelAlg K₀)) (hg_monic : g.Monic) (hg_irred : Irreducible g)
    (hg_deg2 : 2 ≤ g.natDegree)
    [Fact (Irreducible (g.map (laurentRelAlg K₀).val.toRingHom))]
    (AL : ValuationSubring (AdjoinRoot (g.map (laurentRelAlg K₀).val.toRingHom)))
    (hAL : AL.comap (algebraMap (LaurentSeries K₀) _) = ValRing (laurentZVal K₀))
    {e k : ℕ} {π : AdjoinRoot (g.map (laurentRelAlg K₀).val.toRingHom)}
    (he1 : 1 ≤ e) (hπ_ne : π ≠ 0) (hπ_lt1 : AL.valuation π < 1)
    (hπ_e : AL.valuation π ^ e = AL.valuation (algebraMap (LaurentSeries K₀) _ (laurentPi K₀)))
    (hall : ∀ x, x ≠ 0 → ∃ m : ℤ, AL.valuation x = (AL.valuation π) ^ m)
    (hfin_e : Module.finrank (LaurentSeries K₀) (AdjoinRoot (g.map (laurentRelAlg K₀).val.toRingHom)) = e)
    (he_eq_deg : e = g.natDegree) (he_pk : e = p ^ k) :
    let F := laurentRelAlg K₀
    let πL := laurentPi K₀
    ∃ (k' : ℕ) (u₀ : K₀) (E_poly C_poly Q_poly : Polynomial F),
      1 ≤ k' ∧ p ^ k' ≤ g.natDegree ∧ u₀ ≠ 0 ∧
      E_poly.Monic ∧ E_poly.natDegree = p ^ k' ∧
      (∀ s : ℕ, 1 ≤ s → s < p ^ k' →
        ∃ c : F, IsPowerSeries (c : LaurentSeries K₀) ∧
          (E_poly.coeff (p ^ k' - s) : LaurentSeries K₀) = πL * (c : LaurentSeries K₀)) ∧
      (∃ b : F, IsPowerSeries (b : LaurentSeries K₀) ∧
        (E_poly.coeff 0 : LaurentSeries K₀) = HahnSeries.C u₀ * πL + πL ^ 2 * (b : LaurentSeries K₀)) ∧
      E_poly.comp C_poly = Q_poly * g := by
  classical
  let F := laurentRelAlg K₀
  let ιF : F →+* LaurentSeries K₀ := F.val.toRingHom
  let K_Z := LaurentSeries K₀
  let gL : Polynomial K_Z := g.map ιF
  have hgL_irred : Irreducible gL := laurentRelAlg_irred_stays_irred g hg_monic hg_irred
  let L := AdjoinRoot gL
  let θ : L := AdjoinRoot.root gL
  have : FiniteDimensional K_Z L := Module.Finite.of_basis (AdjoinRoot.powerBasisAux hgL_irred.ne_zero)
  obtain ⟨hle1, hlt1, hval_base⟩ := lyingOver_laurentZVal_props AL hAL
  let vL := AL.valuation
  have hπ_pos : 0 < vL π := zero_lt_iff.mpr ((Valuation.ne_zero_iff vL).mpr hπ_ne)
  have hπ_val_ne : vL π ≠ 0 := (Valuation.ne_zero_iff vL).mpr hπ_ne
  have hπ_zpow_lt : ∀ {a b : ℤ}, b < a → vL π ^ a < vL π ^ b := by
    intro a b hba
    have hinv : 1 < (vL π)⁻¹ := one_lt_inv_iff₀.mpr ⟨hπ_pos, hπ_lt1⟩
    have h1 : (vL π)⁻¹ ^ (-a) < (vL π)⁻¹ ^ (-b) := zpow_lt_zpow_right₀ hinv (by omega)
    rw [inv_zpow, zpow_neg, inv_inv, inv_zpow, zpow_neg, inv_inv] at h1
    exact h1
  have hπ_zpow_inj : ∀ {a b : ℤ}, vL π ^ a = vL π ^ b → a = b := by
    intro a b hab
    rcases lt_trichotomy a b with hlt | hEq | hgt
    · exact absurd hab.symm (hπ_zpow_lt hlt).ne
    · exact hEq
    · exact absurd hab (hπ_zpow_lt hgt).ne
  have hpk_eq_deg : p ^ k = g.natDegree := by rw [← he_pk, he_eq_deg]
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq0 : k = 0 := by omega
    rw [hk_eq0, pow_zero] at hpk_eq_deg; omega
  obtain ⟨C_poly, happrox⟩ := F_truncation_approx_w11 AL hAL he1 hπ_ne hπ_lt1 hπ_e hall π 2
  let β' : L := (C_poly.map ιF).eval₂ (algebraMap K_Z L) θ
  have hvβ'_eq : vL β' = vL π := by
    have hlt : vL (π - β') < vL π := lt_of_le_of_lt happrox (by
      rw [pow_two]; calc vL π * vL π < vL π * 1 := mul_lt_mul_of_pos_left hπ_lt1 hπ_pos
        _ = vL π := mul_one _)
    have hsp : β' = π + (-(π - β')) := by ring
    have hlt' : vL (-(π - β')) < vL π := by rw [Valuation.map_neg]; exact hlt
    rw [hsp, vL.map_add_of_distinct_val hlt'.ne', max_eq_left hlt'.le]
  obtain ⟨E_poly, Q_poly, hE_monic, hE_irred, hE_comp, hE_min⟩ :=
    F_minpoly_comp_and_map_w11 hg_monic hg_irred C_poly
  have hEL_monic : (E_poly.map ιF).Monic := hE_monic.map ιF
  have hEL_irred : Irreducible (E_poly.map ιF) := laurentRelAlg_irred_stays_irred E_poly hE_monic hE_irred
  have hEL_root : Polynomial.aeval β' (E_poly.map ιF) = 0 := by
    rw [hE_min]; exact minpoly.aeval K_Z β'
  have hEL_β'_mem : β' ∈ AL := (ValuationSubring.valuation_le_one_iff AL β').mp (by
    change vL β' ≤ 1; rw [hvβ'_eq]; exact hπ_lt1.le)
  obtain ⟨hE_ps_raw, hbarE, rE, hhbarE_mon, hhbarE_irr, _, hE_mod_raw⟩ :=
    laurent_irred_coeffs_powerSeries_and_res_pow AL hAL (E_poly.map ιF) hEL_monic hEL_irred β'
      hEL_β'_mem hEL_root
  have hE_ps : ∀ j, IsPowerSeries (E_poly.coeff j : K_Z) := fun j => by
    have h := hE_ps_raw j; rw [Polynomial.coeff_map] at h; exact h
  have hE_mod : ∀ j, ((E_poly.coeff j : K_Z)).coeff 0 = (hbarE ^ rE).coeff j := fun j => by
    have h := hE_mod_raw j; rw [Polynomial.coeff_map] at h; exact h
  have hbarE_eq_X : hbarE = Polynomial.X := by
    have h0_val : vL (algebraMap K_Z L (HahnSeries.C ((hbarE ^ rE).coeff 0))) < 1 := by
      have hsum_ev : (E_poly.map ιF).eval₂ (algebraMap K_Z L) β' = 0 := hEL_root
      rw [Polynomial.eval₂_eq_sum_range] at hsum_ev
      have hd_pos : 0 < (E_poly.map ιF).natDegree := by
        rw [hE_min]; exact minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := K_Z) β')
      rw [Finset.sum_range_succ'] at hsum_ev
      have hrest_lt1 : vL (∑ j ∈ Finset.range (E_poly.map ιF).natDegree,
          algebraMap K_Z L ((E_poly.map ιF).coeff (j + 1)) * β' ^ (j + 1)) < 1 := by
        have hgen : ∀ T : Finset ℕ, vL (∑ j ∈ T,
            algebraMap K_Z L ((E_poly.map ιF).coeff (j + 1)) * β' ^ (j + 1)) < 1 := by
          intro T; induction T using Finset.induction_on with
          | empty => rw [Finset.sum_empty, Valuation.map_zero]; exact zero_lt_one
          | insert a t ha ih =>
            rw [Finset.sum_insert ha]
            refine (vL.map_add _ _).trans_lt (max_lt ?_ ih)
            rw [Valuation.map_mul, Valuation.map_pow, hvβ'_eq]
            have hc_le1 : vL (algebraMap K_Z L ((E_poly.map ιF).coeff (a + 1))) ≤ 1 :=
              (hle1 _).mpr ((laurentZVal_le_one_iff_isPowerSeries _).mpr (hE_ps_raw (a + 1)))
            have hp_lt1 : vL π ^ (a + 1) < 1 := by
              rw [pow_succ]; calc vL π ^ a * vL π ≤ 1 * vL π := mul_le_mul_of_nonneg_right (pow_le_one' hπ_lt1.le a) zero_le
                _ = vL π := one_mul _
                _ < 1 := hπ_lt1
            calc vL (algebraMap K_Z L ((E_poly.map ιF).coeff (a + 1))) * vL π ^ (a + 1)
                ≤ 1 * vL π ^ (a + 1) := mul_le_mul_of_nonneg_right hc_le1 zero_le
              _ = vL π ^ (a + 1) := one_mul _
              _ < 1 := hp_lt1
        exact hgen _
      have ha0_lt1 : vL (algebraMap K_Z L ((E_poly.map ιF).coeff 0)) < 1 := by
        have h1 : algebraMap K_Z L ((E_poly.map ιF).coeff 0) =
            -(∑ j ∈ Finset.range (E_poly.map ιF).natDegree,
              algebraMap K_Z L ((E_poly.map ιF).coeff (j + 1)) * β' ^ (j + 1)) := by
          simp only [pow_zero, mul_one] at hsum_ev
          linear_combination hsum_ev
        rw [h1, Valuation.map_neg]; exact hrest_lt1
      obtain ⟨c0, hc0_ps, hc0_eq⟩ := F_split_const_pi_w11 (E_poly.coeff 0) (hE_ps 0)
      rw [hE_mod 0] at hc0_eq
      have hsp : algebraMap K_Z L (HahnSeries.C ((hbarE ^ rE).coeff 0)) =
          algebraMap K_Z L ((E_poly.map ιF).coeff 0) -
            algebraMap K_Z L (laurentPi K₀ * (c0 : K_Z)) := by
        have h1 : (E_poly.map ιF).coeff 0 = (E_poly.coeff 0 : K_Z) := by rw [Polynomial.coeff_map]; rfl
        rw [h1, hc0_eq, map_add]; ring
      rw [hsp]
      refine (vL.map_sub _ _).trans_lt (max_lt ha0_lt1 ?_)
      rw [map_mul, Valuation.map_mul, ← hπ_e]
      have hc0_le1 : vL (algebraMap K_Z L (c0 : K_Z)) ≤ 1 :=
        (hle1 _).mpr ((laurentZVal_le_one_iff_isPowerSeries _).mpr hc0_ps)
      have hpe_lt1 : vL π ^ e < 1 := by
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le he1
        rw [hr, add_comm, pow_succ]
        calc vL π ^ r * vL π ≤ 1 * vL π := mul_le_mul_of_nonneg_right (pow_le_one' hπ_lt1.le r) zero_le
          _ = vL π := one_mul _
          _ < 1 := hπ_lt1
      calc vL π ^ e * vL (algebraMap K_Z L (c0 : K_Z))
          ≤ vL π ^ e * 1 := mul_le_mul_of_nonneg_left hc0_le1 zero_le
        _ = vL π ^ e := mul_one _
        _ < 1 := hpe_lt1
    have hpow0 : (hbarE ^ rE).coeff 0 = 0 := by
      by_contra hne
      have h1 : laurentZVal K₀ (HahnSeries.C ((hbarE ^ rE).coeff 0)) = 1 := by
        rw [HahnSeries.C_apply, laurentZVal_single 0 hne]; rfl
      have := (hlt1 _).mp h0_val
      rw [h1] at this; exact lt_irrefl 1 this
    have hbar0 : hbarE.coeff 0 = 0 := by
      have hev0 : (hbarE ^ rE).eval 0 = 0 := by rw [← Polynomial.coeff_zero_eq_eval_zero]; exact hpow0
      rw [Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero] at hev0
      exact eq_zero_of_pow_eq_zero hev0
    obtain ⟨Q, hQ⟩ := Polynomial.X_dvd_iff.mpr hbar0
    rcases hhbarE_irr.isUnit_or_isUnit hQ with hXu | hQu
    · have := Polynomial.natDegree_eq_zero_of_isUnit hXu; rw [Polynomial.natDegree_X] at this; omega
    · obtain ⟨u, _, hu⟩ := Polynomial.isUnit_iff.mp hQu
      have hlc : u = 1 := by
        have h1 := hhbarE_mon.leadingCoeff
        rw [hQ, ← hu, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul,
          Polynomial.leadingCoeff_C] at h1
        exact h1
      rw [hQ, ← hu, hlc, map_one, mul_one]
  have hE_coeff0_zero : ∀ j < E_poly.natDegree, ((E_poly.coeff j : K_Z)).coeff 0 = 0 := by
    intro j hj
    have hdeg_rE : rE = E_poly.natDegree := by
      have hm := hE_mod E_poly.natDegree
      rw [hbarE_eq_X, hE_monic.coeff_natDegree] at hm
      change (1 : K_Z).coeff 0 = (Polynomial.X ^ rE : Polynomial K₀).coeff E_poly.natDegree at hm
      simp only [HahnSeries.coeff_one, ↓reduceIte, Polynomial.coeff_X_pow] at hm
      by_contra hne; rw [ite_eq_right_iff.mpr (fun h => absurd h.symm hne)] at hm; exact one_ne_zero hm
    have hm := hE_mod j
    rw [hbarE_eq_X, hdeg_rE, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (by omega)] at hm
    exact hm
  have hdE_le : E_poly.natDegree ≤ e := by
    have h1 : (E_poly.map ιF).natDegree = E_poly.natDegree := hE_monic.natDegree_map ιF
    rw [← h1, hE_min, ← hfin_e]
    let pb := IntermediateField.adjoin.powerBasis (K := K_Z) (Algebra.IsIntegral.isIntegral (R := K_Z) β')
    have hdim : (minpoly K_Z β').natDegree = Module.finrank K_Z (IntermediateField.adjoin K_Z ({β'} : Set L)) := by
      rw [pb.finrank]; rfl
    rw [hdim]
    exact Submodule.finrank_le (IntermediateField.adjoin K_Z ({β'} : Set L)).toSubmodule
  have hE_deg_and_ord : E_poly.natDegree = e ∧ (E_poly.coeff 0 : K_Z) ≠ 0 ∧ (E_poly.coeff 0 : K_Z).order = 1 := by
    set dE := E_poly.natDegree
    have hev : β' ^ dE + ∑ j ∈ Finset.range dE, algebraMap K_Z L (E_poly.coeff j : K_Z) * β' ^ j = 0 := by
      have h1 : (E_poly.map ιF).eval₂ (algebraMap K_Z L) β' = 0 := hEL_root
      rw [Polynomial.eval₂_eq_sum_range, hE_monic.natDegree_map ιF, Finset.sum_range_succ,
        Polynomial.coeff_map, hE_monic.coeff_natDegree, map_one, map_one, one_mul, add_comm] at h1
      have hsum_eq : ∑ j ∈ Finset.range dE, algebraMap K_Z L ((E_poly.map ιF).coeff j) * β' ^ j =
          ∑ j ∈ Finset.range dE, algebraMap K_Z L (E_poly.coeff j : K_Z) * β' ^ j :=
        Finset.sum_congr rfl fun j _ => by rw [Polynomial.coeff_map]; rfl
      rw [← hsum_eq]; exact h1
    have hterm_le : ∀ j < dE, vL (algebraMap K_Z L (E_poly.coeff j : K_Z) * β' ^ j) ≤ vL π ^ dE := by
      intro j hj
      by_cases hc0 : (E_poly.coeff j : K_Z) = 0
      · rw [hc0, map_zero, zero_mul, Valuation.map_zero]; exact zero_le
      · have hord_pos : 1 ≤ (E_poly.coeff j : K_Z).order := by
          by_contra hlt; push Not at hlt
          have h0 : (E_poly.coeff j : K_Z).coeff (E_poly.coeff j : K_Z).order = 0 := by
            rcases lt_or_eq_of_le (show (E_poly.coeff j : K_Z).order ≤ 0 by omega) with hneg | hz
            · exact hE_ps j _ hneg
            · rw [hz]; exact hE_coeff0_zero j hj
          exact hc0 (HahnSeries.coeff_order_eq_zero.mp h0)
        rw [Valuation.map_mul, Valuation.map_pow, hvβ'_eq, hval_base _ hc0, ← hπ_e,
          ← zpow_natCast (vL π) e, ← zpow_mul, ← zpow_natCast (vL π) j, ← zpow_add₀ hπ_val_ne,
          ← zpow_natCast (vL π) dE]
        have hmul : (e : ℤ) ≤ (e : ℤ) * (E_poly.coeff j : K_Z).order := by
          have := mul_le_mul_of_nonneg_left hord_pos (show (0 : ℤ) ≤ (e : ℤ) by omega)
          rwa [mul_one] at this
        have hge : (dE : ℤ) ≤ (e : ℤ) * (E_poly.coeff j : K_Z).order + (j : ℤ) := by omega
        rcases eq_or_lt_of_le hge with hEq | hlt
        · rw [hEq]
        · exact (hπ_zpow_lt hlt).le
    have hsum_val : vL (∑ j ∈ Finset.range dE, algebraMap K_Z L (E_poly.coeff j : K_Z) * β' ^ j) = vL π ^ dE := by
      have hneg : ∑ j ∈ Finset.range dE, algebraMap K_Z L (E_poly.coeff j : K_Z) * β' ^ j = -(β' ^ dE) := by
        linear_combination hev
      rw [hneg, Valuation.map_neg, Valuation.map_pow, hvβ'_eq]
    have hex_tie : ∃ j₀ < dE, vL (algebraMap K_Z L (E_poly.coeff j₀ : K_Z) * β' ^ j₀) = vL π ^ dE := by
      by_contra hno; push Not at hno
      have hstrict : ∀ j ∈ Finset.range dE,
          vL (algebraMap K_Z L (E_poly.coeff j : K_Z) * β' ^ j) < vL π ^ dE := fun j hj =>
        lt_of_le_of_ne (hterm_le j (Finset.mem_range.mp hj)) (hno j (Finset.mem_range.mp hj))
      have hlt_sum : ∀ T : Finset ℕ,
          (∀ j ∈ T, vL (algebraMap K_Z L (E_poly.coeff j : K_Z) * β' ^ j) < vL π ^ dE) →
          vL (∑ j ∈ T, algebraMap K_Z L (E_poly.coeff j : K_Z) * β' ^ j) < vL π ^ dE := by
        intro T; induction T using Finset.induction_on with
        | empty => intro _; rw [Finset.sum_empty, Valuation.map_zero]; exact pow_pos hπ_pos dE
        | insert a t ha ih =>
          intro hT; rw [Finset.sum_insert ha]
          exact (vL.map_add _ _).trans_lt (max_lt (hT a (Finset.mem_insert_self a t))
            (ih fun j hj => hT j (Finset.mem_insert_of_mem hj)))
      exact (hlt_sum _ hstrict).ne hsum_val
    obtain ⟨j₀, hj₀_lt, hj₀_eq⟩ := hex_tie
    have hc0_ne : (E_poly.coeff j₀ : K_Z) ≠ 0 := fun h0 => by
      rw [h0, map_zero, zero_mul, Valuation.map_zero] at hj₀_eq
      exact pow_ne_zero dE hπ_val_ne hj₀_eq.symm
    have hord_pos : 1 ≤ (E_poly.coeff j₀ : K_Z).order := by
      by_contra hlt; push Not at hlt
      have h0 : (E_poly.coeff j₀ : K_Z).coeff (E_poly.coeff j₀ : K_Z).order = 0 := by
        rcases lt_or_eq_of_le (show (E_poly.coeff j₀ : K_Z).order ≤ 0 by omega) with hneg | hz
        · exact hE_ps j₀ _ hneg
        · rw [hz]; exact hE_coeff0_zero j₀ hj₀_lt
      exact hc0_ne (HahnSeries.coeff_order_eq_zero.mp h0)
    rw [Valuation.map_mul, Valuation.map_pow, hvβ'_eq, hval_base _ hc0_ne, ← hπ_e,
      ← zpow_natCast (vL π) e, ← zpow_mul, ← zpow_natCast (vL π) j₀, ← zpow_add₀ hπ_val_ne,
      ← zpow_natCast (vL π) dE] at hj₀_eq
    have hexp : (e : ℤ) * (E_poly.coeff j₀ : K_Z).order + (j₀ : ℤ) = (dE : ℤ) := hπ_zpow_inj hj₀_eq
    have hmul_ge : (e : ℤ) ≤ (e : ℤ) * (E_poly.coeff j₀ : K_Z).order := by
      have := mul_le_mul_of_nonneg_left hord_pos (show (0 : ℤ) ≤ (e : ℤ) by omega)
      rwa [mul_one] at this
    have hj₀_zero : j₀ = 0 := by omega
    subst hj₀_zero
    have hdE_eq : dE = e := by omega
    have hord1 : (E_poly.coeff 0 : K_Z).order = 1 := by
      have h1 : (e : ℤ) * (E_poly.coeff 0 : K_Z).order = (e : ℤ) * 1 := by omega
      exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (by omega)) h1
    exact ⟨hdE_eq, hc0_ne, hord1⟩
  obtain ⟨hE_deg_e, hE0_ne, hE0_ord⟩ := hE_deg_and_ord
  have hE_deg_pk : E_poly.natDegree = p ^ k := by rw [hE_deg_e, he_pk]
  let u₀ : K₀ := (E_poly.coeff 0 : K_Z).coeff 1
  have hu₀_ne : u₀ ≠ 0 := by
    dsimp only [u₀]; rw [← hE0_ord]
    exact fun h0 => hE0_ne (HahnSeries.coeff_order_eq_zero.mp h0)
  refine ⟨k, u₀, E_poly, C_poly, Q_poly, hk_pos, le_of_eq hpk_eq_deg, hu₀_ne, hE_monic, hE_deg_pk,
    ?_, ?_, hE_comp⟩
  · intro s hs1 hs_lt
    have hj_lt : p ^ k - s < E_poly.natDegree := by rw [hE_deg_pk]; omega
    obtain ⟨c, hc_ps, hc_eq⟩ := F_split_const_pi_w11 (E_poly.coeff (p ^ k - s)) (hE_ps _)
    rw [hE_coeff0_zero (p ^ k - s) hj_lt, map_zero, zero_add] at hc_eq
    exact ⟨c, hc_ps, hc_eq⟩
  · exact F_split_order1_pi_w11 (E_poly.coeff 0) (hE_ps 0)
      (hE_coeff0_zero 0 (by rw [hE_deg_pk]; exact Nat.one_le_pow k p hp.out.pos))

/-- **Case A — Residue-Extension Lift Witness Construction from `¬ hf1` (`f > 1`):** -/
private theorem caseA_residue_lift_of_not_f1_w11
    (vK : Valuation K₀ ΓK)
    (g : Polynomial (laurentRelAlg K₀)) (hg_monic : g.Monic) (hg_irred : Irreducible g)
    [Fact (Irreducible (g.map (laurentRelAlg K₀).val.toRingHom))]
    (AL : ValuationSubring (AdjoinRoot (g.map (laurentRelAlg K₀).val.toRingHom)))
    (hAL : AL.comap (algebraMap (LaurentSeries K₀) _) = ValRing (laurentZVal K₀))
    {e : ℕ} {π : AdjoinRoot (g.map (laurentRelAlg K₀).val.toRingHom)}
    (he1 : 1 ≤ e) (hπ_ne : π ≠ 0) (hπ_lt1 : AL.valuation π < 1)
    (hπ_e : AL.valuation π ^ e = AL.valuation (algebraMap (LaurentSeries K₀) _ (laurentPi K₀)))
    (hall : ∀ x, x ≠ 0 → ∃ m : ℤ, AL.valuation x = (AL.valuation π) ^ m)
    (hnot_f1 : ¬ ∀ x, AL.valuation x ≤ 1 →
      ∃ c : K₀, AL.valuation (x - algebraMap (LaurentSeries K₀) _ (HahnSeries.C c)) < 1) :
    let F := laurentRelAlg K₀
    let πL := laurentPi K₀
    ∃ (hbar : Polynomial K₀) (r : ℕ) (h C_poly Q_poly : Polynomial F),
      hbar.Monic ∧ 2 ≤ hbar.natDegree ∧
      (∀ i, vK (hbar.coeff i) ≤ 1) ∧
      (∀ x : K₀, hbar.eval x ≠ 0) ∧
      1 ≤ r ∧ h.Monic ∧ h.natDegree = (hbar ^ r).natDegree ∧
      (∀ j : ℕ, ∃ c : F, IsPowerSeries (c : LaurentSeries K₀) ∧
        (h.coeff j : LaurentSeries K₀) = HahnSeries.C ((hbar ^ r).coeff j) + πL * (c : LaurentSeries K₀)) ∧
      h.comp C_poly = Q_poly * g := by
  classical
  let F := laurentRelAlg K₀
  let ιF : F →+* LaurentSeries K₀ := F.val.toRingHom
  let K_Z := LaurentSeries K₀
  let gL : Polynomial K_Z := g.map ιF
  let L := AdjoinRoot gL
  let θ : L := AdjoinRoot.root gL
  obtain ⟨_, hlt1, _⟩ := lyingOver_laurentZVal_props AL hAL
  let vL := AL.valuation
  push Not at hnot_f1
  obtain ⟨α₀, hα₀_le1, hα₀_not_K₀⟩ := hnot_f1
  obtain ⟨C_poly₀, happrox⟩ := F_truncation_approx_w11 AL hAL he1 hπ_ne hπ_lt1 hπ_e hall α₀ 1
  let β' : L := (C_poly₀.map ιF).eval₂ (algebraMap K_Z L) θ
  have hdiff_lt1 : vL (α₀ - β') < 1 := by
    rw [pow_one] at happrox
    exact lt_of_le_of_lt happrox hπ_lt1
  have hβ'_le1 : AL.valuation β' ≤ 1 := by
    change vL β' ≤ 1
    have hsp : β' = α₀ - (α₀ - β') := by ring
    rw [hsp]; exact (vL.map_sub _ _).trans (max_le hα₀_le1 hdiff_lt1.le)
  have hβ'_mem : β' ∈ AL := (ValuationSubring.valuation_le_one_iff AL β').mp hβ'_le1
  have hβ'_not_K₀ : ∀ c : K₀, ¬ vL (β' - algebraMap K_Z L (HahnSeries.C c)) < 1 := by
    intro c hlt
    have hsp : α₀ - algebraMap K_Z L (HahnSeries.C c) =
        (α₀ - β') + (β' - algebraMap K_Z L (HahnSeries.C c)) := by ring
    have hlt_α : AL.valuation (α₀ - algebraMap K_Z L (HahnSeries.C c)) < 1 := by
      change vL (α₀ - algebraMap K_Z L (HahnSeries.C c)) < 1
      rw [hsp]; exact (vL.map_add _ _).trans_lt (max_lt hdiff_lt1 hlt)
    exact not_lt_of_ge (hα₀_not_K₀ c) hlt_α
  obtain ⟨h₀, Q_poly₀, hh₀_monic, hh₀_irred, hh₀_comp, hh₀_min⟩ :=
    F_minpoly_comp_and_map_w11 hg_monic hg_irred C_poly₀
  have hh₀L_monic : (h₀.map ιF).Monic := hh₀_monic.map ιF
  have hh₀L_irred : Irreducible (h₀.map ιF) := laurentRelAlg_irred_stays_irred h₀ hh₀_monic hh₀_irred
  have hh₀L_root : Polynomial.aeval β' (h₀.map ιF) = 0 := by rw [hh₀_min]; exact minpoly.aeval K_Z β'
  obtain ⟨hh₀_ps_raw, hbar₀, r, hhbar₀_mon, hhbar₀_irr, hr1, hh₀_mod_raw⟩ :=
    laurent_irred_coeffs_powerSeries_and_res_pow AL hAL (h₀.map ιF) hh₀L_monic hh₀L_irred β'
      hβ'_mem hh₀L_root
  have hh₀_ps : ∀ j, IsPowerSeries (h₀.coeff j : K_Z) := fun j => by
    have h := hh₀_ps_raw j; rw [Polynomial.coeff_map] at h; exact h
  have hh₀_mod : ∀ j, ((h₀.coeff j : K_Z)).coeff 0 = (hbar₀ ^ r).coeff j := fun j => by
    have h := hh₀_mod_raw j; rw [Polynomial.coeff_map] at h; exact h
  have hh₀_deg_eq : h₀.natDegree = (hbar₀ ^ r).natDegree := by
    have hle : (hbar₀ ^ r).natDegree ≤ h₀.natDegree := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      rw [← hh₀_mod j, Polynomial.coeff_eq_zero_of_natDegree_lt hj]; rfl
    have hge : h₀.natDegree ≤ (hbar₀ ^ r).natDegree := by
      apply Polynomial.le_natDegree_of_ne_zero
      rw [← hh₀_mod h₀.natDegree, hh₀_monic.coeff_natDegree]
      change (1 : K_Z).coeff 0 ≠ 0
      simp [HahnSeries.coeff_one]
    exact le_antisymm hge hle
  have hhbar₀_no_root : ∀ c : K₀, hbar₀.eval c ≠ 0 := by
    intro c hc
    obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hc
    rcases hhbar₀_irr.isUnit_or_isUnit hQ with hXu | hQu
    · have := Polynomial.natDegree_eq_zero_of_isUnit hXu; rw [Polynomial.natDegree_X_sub_C] at this; omega
    · obtain ⟨u, _, hu⟩ := Polynomial.isUnit_iff.mp hQu
      have hlc : u = 1 := by
        have h1 := hhbar₀_mon.leadingCoeff
        rw [hQ, ← hu, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_sub_C, one_mul,
          Polynomial.leadingCoeff_C] at h1
        exact h1
      have hlin : hbar₀ = Polynomial.X - Polynomial.C c := by rw [hQ, ← hu, hlc, map_one, mul_one]
      have hpow_lt1 : vL ((β' - algebraMap K_Z L (HahnSeries.C c)) ^ r) < 1 := by
        have hpow_eq : (β' - algebraMap K_Z L (HahnSeries.C c)) ^ r =
            (hbar₀ ^ r).eval₂ ((algebraMap K_Z L).comp HahnSeries.C) β' := by
          rw [hlin, Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
          rfl
        have hdiff_ev : (h₀.map ιF).eval₂ (algebraMap K_Z L) β' -
            (hbar₀ ^ r).eval₂ ((algebraMap K_Z L).comp HahnSeries.C) β' =
            ∑ j ∈ Finset.range (h₀.natDegree + 1),
              algebraMap K_Z L ((h₀.coeff j : K_Z) - HahnSeries.C ((hbar₀ ^ r).coeff j)) * β' ^ j := by
          rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range,
            hh₀_monic.natDegree_map ιF, ← hh₀_deg_eq, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Polynomial.coeff_map, map_sub, sub_mul]; rfl
        have h0 : (h₀.map ιF).eval₂ (algebraMap K_Z L) β' = 0 := hh₀L_root
        rw [h0, zero_sub] at hdiff_ev
        have hneg : (β' - algebraMap K_Z L (HahnSeries.C c)) ^ r =
            -(∑ j ∈ Finset.range (h₀.natDegree + 1),
              algebraMap K_Z L ((h₀.coeff j : K_Z) - HahnSeries.C ((hbar₀ ^ r).coeff j)) * β' ^ j) := by
          rw [hpow_eq]; linear_combination -hdiff_ev
        rw [hneg, Valuation.map_neg]
        have hsum_lt1 : ∀ T : Finset ℕ,
            vL (∑ j ∈ T, algebraMap K_Z L ((h₀.coeff j : K_Z) - HahnSeries.C ((hbar₀ ^ r).coeff j)) * β' ^ j) < 1 := by
          intro T; induction T using Finset.induction_on with
          | empty => rw [Finset.sum_empty, Valuation.map_zero]; exact zero_lt_one
          | insert a t ha ih =>
            rw [Finset.sum_insert ha]
            refine (vL.map_add _ _).trans_lt (max_lt ?_ ih)
            rw [Valuation.map_mul, Valuation.map_pow]
            have hc_lt1 : vL (algebraMap K_Z L ((h₀.coeff a : K_Z) - HahnSeries.C ((hbar₀ ^ r).coeff a))) < 1 := by
              rw [hlt1, laurentZVal_lt_one_iff]
              intro m hm
              rw [HahnSeries.coeff_sub]
              rcases lt_or_eq_of_le hm with hneg | hz
              · rw [hh₀_ps a m hneg, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega), sub_self]
              · rw [hz, hh₀_mod a, HahnSeries.C_apply, HahnSeries.coeff_single_same, sub_self]
            calc vL (algebraMap K_Z L ((h₀.coeff a : K_Z) - HahnSeries.C ((hbar₀ ^ r).coeff a))) * vL β' ^ a
                ≤ vL (algebraMap K_Z L ((h₀.coeff a : K_Z) - HahnSeries.C ((hbar₀ ^ r).coeff a))) * 1 :=
                  mul_le_mul_of_nonneg_left (pow_le_one' hβ'_le1 a) zero_le
              _ = vL (algebraMap K_Z L ((h₀.coeff a : K_Z) - HahnSeries.C ((hbar₀ ^ r).coeff a))) := mul_one _
              _ < 1 := hc_lt1
        exact hsum_lt1 _
      rw [Valuation.map_pow] at hpow_lt1
      have hlt1' : vL (β' - algebraMap K_Z L (HahnSeries.C c)) < 1 := by
        by_contra hge; push Not at hge
        exact not_lt_of_ge (one_le_pow₀ hge) hpow_lt1
      exact hβ'_not_K₀ c hlt1'
  have hhbar₀_deg2 : 2 ≤ hbar₀.natDegree := by
    have hpos : 1 ≤ hbar₀.natDegree := by
      by_contra h0
      have hd0 : hbar₀.natDegree = 0 := by omega
      exact hhbar₀_irr.not_isUnit (by
        rw [Polynomial.eq_one_of_monic_natDegree_zero hhbar₀_mon hd0]; exact isUnit_one)
    by_contra hlt
    have hd1 : hbar₀.natDegree = 1 := by omega
    apply hhbar₀_no_root (-hbar₀.coeff 0)
    rw [Polynomial.eval_eq_sum_range, hd1, Finset.sum_range_succ, Finset.sum_range_one]
    have hlc : hbar₀.coeff 1 = 1 := by rw [← hd1]; exact hhbar₀_mon.coeff_natDegree
    rw [hlc]; ring
  let d₀ := hbar₀.natDegree
  have hex_scale : ∃ a : K₀, a ≠ 0 ∧ ∀ i < d₀, vK (a ^ (d₀ - i) * hbar₀.coeff i) ≤ 1 := by
    by_cases hall_le : ∀ i < d₀, vK (hbar₀.coeff i) ≤ 1
    · exact ⟨1, one_ne_zero, fun i hi => by rw [one_pow, one_mul]; exact hall_le i hi⟩
    · push Not at hall_le
      obtain ⟨i₀, hi₀_lt, hi₀_gt⟩ := hall_le
      have hne_fin : (Finset.range d₀).Nonempty := ⟨i₀, Finset.mem_range.mpr hi₀_lt⟩
      obtain ⟨im, _, him_max⟩ := Finset.exists_max_image (Finset.range d₀) (fun i => vK (hbar₀.coeff i)) hne_fin
      have hgt1 : 1 < vK (hbar₀.coeff im) := lt_of_lt_of_le hi₀_gt (him_max i₀ (Finset.mem_range.mpr hi₀_lt))
      have hbm_ne : hbar₀.coeff im ≠ 0 := fun h0 => by
        rw [h0, Valuation.map_zero] at hgt1; exact not_lt_of_ge zero_le hgt1
      have hvm_ne : vK (hbar₀.coeff im) ≠ 0 := (Valuation.ne_zero_iff vK).mpr hbm_ne
      have hvinv_lt1 : vK (hbar₀.coeff im)⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt1
      refine ⟨(hbar₀.coeff im)⁻¹, inv_ne_zero hbm_ne, fun i hi => ?_⟩
      rw [Valuation.map_mul, Valuation.map_pow]
      have hpow_le : vK (hbar₀.coeff im)⁻¹ ^ (d₀ - i) ≤ vK (hbar₀.coeff im)⁻¹ :=
        (pow_le_pow_right_of_le_one' hvinv_lt1.le (by omega : 1 ≤ d₀ - i)).trans_eq (pow_one _)
      calc vK (hbar₀.coeff im)⁻¹ ^ (d₀ - i) * vK (hbar₀.coeff i)
          ≤ vK (hbar₀.coeff im)⁻¹ * vK (hbar₀.coeff im) :=
            mul_le_mul' hpow_le (him_max i (Finset.mem_range.mpr hi))
        _ = 1 := by rw [map_inv₀]; exact inv_mul_cancel₀ hvm_ne
  obtain ⟨a, ha_ne, ha_val⟩ := hex_scale
  let hbar : Polynomial K₀ := Polynomial.C (a ^ d₀) * hbar₀.comp (Polynomial.C a⁻¹ * Polynomial.X)
  have hhbar_coeff : ∀ j, hbar.coeff j = if j ≤ d₀ then a ^ (d₀ - j) * hbar₀.coeff j else 0 := by
    intro j; dsimp only [hbar]
    rw [Polynomial.coeff_C_mul, Polynomial.comp_C_mul_X_coeff]
    by_cases hj : j ≤ d₀
    · simp only [hj, ↓reduceIte]
      have hpow : a ^ d₀ * a⁻¹ ^ j = a ^ (d₀ - j) := by
        rw [inv_pow, ← zpow_natCast a d₀, ← zpow_natCast a j, ← zpow_neg, ← zpow_add₀ ha_ne,
          ← zpow_natCast a (d₀ - j)]
        congr 1; omega
      calc a ^ d₀ * (hbar₀.coeff j * a⁻¹ ^ j) = (a ^ d₀ * a⁻¹ ^ j) * hbar₀.coeff j := by ring
        _ = a ^ (d₀ - j) * hbar₀.coeff j := by rw [hpow]
    · simp only [hj, ↓reduceIte]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hj), zero_mul, mul_zero]
  have hhbar_deg : hbar.natDegree = d₀ := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
        rw [hhbar_coeff, ite_eq_right_iff.mpr (by omega)]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hhbar_coeff, ite_eq_left_iff.mpr (fun h => absurd le_rfl h), Nat.sub_self, pow_zero, one_mul]
      change hbar₀.coeff hbar₀.natDegree ≠ 0
      rw [hhbar₀_mon.coeff_natDegree]; exact one_ne_zero
  have hhbar_mon : hbar.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hhbar_deg, hhbar_coeff,
      ite_eq_left_iff.mpr (fun h => absurd le_rfl h), Nat.sub_self, pow_zero, one_mul]
    exact hhbar₀_mon.coeff_natDegree
  have hhbar_int : ∀ i, vK (hbar.coeff i) ≤ 1 := by
    intro i; rw [hhbar_coeff]
    split_ifs with hi
    · rcases eq_or_lt_of_le hi with rfl | hlt
      · rw [Nat.sub_self, pow_zero, one_mul]
        change vK (hbar₀.coeff hbar₀.natDegree) ≤ 1
        rw [hhbar₀_mon.coeff_natDegree, Valuation.map_one]
      · exact ha_val i hlt
    · rw [Valuation.map_zero]; exact zero_le
  have hhbar_no_root : ∀ x : K₀, hbar.eval x ≠ 0 := by
    intro x; dsimp only [hbar]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    exact mul_ne_zero (pow_ne_zero d₀ ha_ne) (hhbar₀_no_root (a⁻¹ * x))
  let d := h₀.natDegree
  have hd_eq : d = r * d₀ := by
    dsimp only [d, d₀]; rw [hh₀_deg_eq, Polynomial.natDegree_pow' (by
      rw [hhbar₀_mon.leadingCoeff, one_pow]; exact one_ne_zero)]
  let aF : F := algebraMap K₀ F a
  have haF_ne : aF ≠ 0 := (_root_.map_ne_zero _).mpr ha_ne
  let h : Polynomial F := Polynomial.C (aF ^ d) * h₀.comp (Polynomial.C aF⁻¹ * Polynomial.X)
  let C_poly : Polynomial F := Polynomial.C aF * C_poly₀
  let Q_poly : Polynomial F := Polynomial.C (aF ^ d) * Q_poly₀
  have hh_coeff : ∀ j, h.coeff j = if j ≤ d then aF ^ (d - j) * h₀.coeff j else 0 := by
    intro j; dsimp only [h]
    rw [Polynomial.coeff_C_mul, Polynomial.comp_C_mul_X_coeff]
    by_cases hj : j ≤ d
    · simp only [hj, ↓reduceIte]
      have hpow : aF ^ d * aF⁻¹ ^ j = aF ^ (d - j) := by
        rw [inv_pow, ← zpow_natCast aF d, ← zpow_natCast aF j, ← zpow_neg, ← zpow_add₀ haF_ne,
          ← zpow_natCast aF (d - j)]
        congr 1; omega
      calc aF ^ d * (h₀.coeff j * aF⁻¹ ^ j) = (aF ^ d * aF⁻¹ ^ j) * h₀.coeff j := by ring
        _ = aF ^ (d - j) * h₀.coeff j := by rw [hpow]
    · simp only [hj, ↓reduceIte]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hj), zero_mul, mul_zero]
  have hhbar_pow_eq : hbar ^ r = Polynomial.C (a ^ d) * (hbar₀ ^ r).comp (Polynomial.C a⁻¹ * Polynomial.X) := by
    dsimp only [hbar]
    rw [mul_pow, ← map_pow, ← pow_mul, mul_comm d₀, ← hd_eq, Polynomial.pow_comp]
  have hhbar_pow_coeff : ∀ j, (hbar ^ r).coeff j = if j ≤ d then a ^ (d - j) * (hbar₀ ^ r).coeff j else 0 := by
    intro j; rw [hhbar_pow_eq, Polynomial.coeff_C_mul, Polynomial.comp_C_mul_X_coeff]
    by_cases hj : j ≤ d
    · simp only [hj, ↓reduceIte]
      have hpow : a ^ d * a⁻¹ ^ j = a ^ (d - j) := by
        rw [inv_pow, ← zpow_natCast a d, ← zpow_natCast a j, ← zpow_neg, ← zpow_add₀ ha_ne,
          ← zpow_natCast a (d - j)]
        congr 1; omega
      calc a ^ d * ((hbar₀ ^ r).coeff j * a⁻¹ ^ j) = (a ^ d * a⁻¹ ^ j) * (hbar₀ ^ r).coeff j := by ring
        _ = a ^ (d - j) * (hbar₀ ^ r).coeff j := by rw [hpow]
    · simp only [hj, ↓reduceIte]
      have hgt : (hbar₀ ^ r).natDegree < j := by rw [← hh₀_deg_eq]; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul, mul_zero]
  have hh_deg : h.natDegree = (hbar ^ r).natDegree := by
    have h1 : h.natDegree = d := by
      apply le_antisymm
      · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
          rw [hh_coeff, ite_eq_right_iff.mpr (by omega)]
      · apply Polynomial.le_natDegree_of_ne_zero
        rw [hh_coeff, ite_eq_left_iff.mpr (fun h => absurd le_rfl h), Nat.sub_self, pow_zero, one_mul]
        change h₀.coeff h₀.natDegree ≠ 0
        rw [hh₀_monic.coeff_natDegree]; exact one_ne_zero
    have h2 : (hbar ^ r).natDegree = d := by
      rw [Polynomial.natDegree_pow' (by rw [hhbar_mon.leadingCoeff, one_pow]; exact one_ne_zero),
        hhbar_deg, ← hd_eq]
    rw [h1, h2]
  have hh_mon : h.Monic := by
    have h1 : h.natDegree = d := by
      rw [hh_deg, Polynomial.natDegree_pow' (by rw [hhbar_mon.leadingCoeff, one_pow]; exact one_ne_zero),
        hhbar_deg, ← hd_eq]
    rw [Polynomial.Monic, Polynomial.leadingCoeff, h1, hh_coeff,
      ite_eq_left_iff.mpr (fun h => absurd le_rfl h), Nat.sub_self, pow_zero, one_mul]
    exact hh₀_monic.coeff_natDegree
  have hh_comp : h.comp C_poly = Q_poly * g := by
    dsimp only [h, C_poly, Q_poly]
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.comp_assoc, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ haF_ne,
      map_one, one_mul, hh₀_comp, mul_assoc]
  refine ⟨hbar, r, h, C_poly, Q_poly, hhbar_mon, by rw [hhbar_deg]; exact hhbar₀_deg2, hhbar_int,
    hhbar_no_root, hr1, hh_mon, hh_deg, ?_, hh_comp⟩
  intro j
  have hval_j : ∀ hj : j ≤ d, ((aF ^ (d - j) * h₀.coeff j : F) : K_Z) =
      HahnSeries.C (a ^ (d - j)) * (h₀.coeff j : K_Z) := fun _ => by
    change F.val (aF ^ (d - j) * h₀.coeff j) = _
    rw [map_mul, map_pow]; dsimp only [aF]
    rw [F.val.commutes, algebraMap_eq_hahnC_w11, map_pow]; rfl
  have hps_j : IsPowerSeries (h.coeff j : K_Z) := by
    rw [hh_coeff]
    split_ifs with hj
    · intro m hm
      rw [hval_j hj, HahnSeries.C_apply]
      have hmul := HahnSeries.coeff_single_mul_add (r := a ^ (d - j)) (x := (h₀.coeff j : K_Z)) (a := m) (b := 0)
      rw [add_zero] at hmul
      rw [hmul, hh₀_ps j m hm, mul_zero]
    · intro m _; simp
  obtain ⟨c, hc_ps, hc_eq⟩ := F_split_const_pi_w11 (h.coeff j) hps_j
  have hcoeff0_j : ((h.coeff j : K_Z)).coeff 0 = (hbar ^ r).coeff j := by
    rw [hh_coeff, hhbar_pow_coeff]
    split_ifs with hj
    · rw [hval_j hj, HahnSeries.C_apply]
      have hmul := HahnSeries.coeff_single_mul_add (r := a ^ (d - j)) (x := (h₀.coeff j : K_Z)) (a := 0) (b := 0)
      rw [add_zero] at hmul
      rw [hmul, hh₀_mod j]
    · rfl
  rw [hcoeff0_j] at hc_eq
  exact ⟨c, hc_ps, hc_eq⟩

/-- **HEADLINE SECTION 3 THEOREM — Unconditional `HasCaseABDichotomy` for ALL Primes $p \ge 2$:**
Proved with ZERO `tK`, ZERO `hgen`, and ZERO `HenselianLocalRing (ValRing vK)` hypotheses! -/
theorem F_irred_factor_caseA_or_caseB
    (vK : Valuation K₀ ΓK) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] :
    HasCaseABDichotomy vK p := by
  classical
  intro κ hκ n hn_pos hn_ndvd f hf_ne hdiv g hg_monic hg_irred hg_deg2 hg_dvd
  let F := laurentRelAlg K₀
  let ιF : F →+* LaurentSeries K₀ := F.val.toRingHom
  let gL : Polynomial (LaurentSeries K₀) := g.map ιF
  have hgL_irred : Irreducible gL := laurentRelAlg_irred_stays_irred g hg_monic hg_irred
  have : Fact (Irreducible gL) := ⟨hgL_irred⟩
  let L := AdjoinRoot gL
  have : FiniteDimensional (LaurentSeries K₀) L :=
    Module.Finite.of_basis (AdjoinRoot.powerBasisAux hgL_irred.ne_zero)
  have hfinrank_L : Module.finrank (LaurentSeries K₀) L = g.natDegree := by
    have h1 := Module.finrank_eq_card_basis (AdjoinRoot.powerBasisAux hgL_irred.ne_zero)
    rw [Fintype.card_fin] at h1
    exact h1.trans (hg_monic.natDegree_map ιF)
  obtain ⟨AL, hAL⟩ := W10Sigma3CurvesCI.exists_valSubring_lyingOver (laurentZVal K₀) L
  obtain ⟨e, π, he1, _, hπ_ne, hπ_lt1, hπ_e, hall, hmax⟩ :=
    laurent_finite_ext_discrete_uniformizer AL hAL
  by_cases hf1 : ∀ x : L, AL.valuation x ≤ 1 →
      ∃ c : K₀, AL.valuation (x - algebraMap (LaurentSeries K₀) L (HahnSeries.C c)) < 1
  · right
    obtain ⟨hfin_e, _⟩ :=
      laurent_f1_defectless_and_mth_root p AL hAL he1 hπ_ne hπ_lt1 hπ_e hall hmax hf1
    have he_eq_deg : e = g.natDegree := by rw [← hfin_e, hfinrank_L]
    obtain ⟨k, he_pk⟩ :=
      abhyankar_pow_p_of_f1_w11 p hκ hn_pos hn_ndvd f hf_ne hdiv g hg_monic hg_irred hg_dvd
        AL hAL he1 hπ_ne hπ_lt1 hπ_e hall hmax hf1
    exact caseB_eisenstein_of_f1_pow_p_w11 p g hg_monic hg_irred hg_deg2
      AL hAL he1 hπ_ne hπ_lt1 hπ_e hall hfin_e he_eq_deg he_pk
  · left
    exact caseA_residue_lift_of_not_f1_w11 vK g hg_monic hg_irred
      AL hAL he1 hπ_ne hπ_lt1 hπ_e hall hf1

end HenselianLaurentAbhyankar

/-! ## Section 7: Unconditional Mini-North-Star 2 Headlines, Concrete `IsTComplete` for `𝔽_p((t))`,
& Unconditional $\mathcal{L}_{\mathrm{val}}(t)$ Transfer for All 1D Algebraic Curve-Valuation Disjunctions -/

section UnconditionalHeadlinesAndLvalCurveTransfer

variable {K₀ : Type u} [Field K₀] {ΓK : Type v} [LinearOrderedCommGroupWithZero ΓK]

/-! ### 7A. Concrete `IsTComplete` Instantiation on `LaurentSeries K₀` (`𝔽_p((t))`) -/

/-- **Concrete Completeness Instantiation (Zero Vacuity on `𝔽_p((t))`):**
For EVERY field `K₀` (in particular `K₀ = ZMod p`, giving `𝔽_p((t)) = LaurentSeries (ZMod p)`),
the `t`-adic valuation `laurentZVal K₀` with uniformizer `laurentPi K₀` satisfies `IsTComplete`! -/
theorem isTComplete_laurentSeries (K₀ : Type u) [Field K₀] :
    IsTComplete (laurentZVal K₀) (laurentPi K₀) := by
  intro s hs1 hcauchy
  have hpi_pow : ∀ n : ℕ,
      laurentZVal K₀ (laurentPi K₀) ^ n = WithZero.coe (Multiplicative.ofAdd (-(n : ℤ))) := fun n => by
    rw [← Valuation.map_pow, laurentPi_pow_w11 n, laurentZVal_single (n : ℤ) (one_ne_zero : (1 : K₀) ≠ 0)]
  have hle_iff_ord : ∀ (d : LaurentSeries K₀) (n : ℕ), d ≠ 0 →
      (laurentZVal K₀ d ≤ laurentZVal K₀ (laurentPi K₀) ^ n ↔ (n : ℤ) ≤ d.order) := fun d n hd0 => by
    rw [laurentZVal_apply_of_ne hd0, hpi_pow n, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
    omega
  have hstep_eq : ∀ (n k : ℕ), k < n → (s (n + 1)).coeff (k : ℤ) = (s n).coeff (k : ℤ) := by
    intro n k hkn
    by_contra hne
    have hd0 : s (n + 1) - s n ≠ 0 := fun h0 => hne (sub_eq_zero.mp (by simpa using congrArg (fun u : LaurentSeries K₀ => u.coeff (k : ℤ)) h0))
    have hcoeff_ne : (s (n + 1) - s n).coeff (k : ℤ) ≠ 0 := by
      rw [HahnSeries.coeff_sub]; exact sub_ne_zero.mpr hne
    have hord_le : (s (n + 1) - s n).order ≤ (k : ℤ) := HahnSeries.order_le_of_coeff_ne_zero hcoeff_ne
    have hord_ge : (n : ℤ) ≤ (s (n + 1) - s n).order := (hle_iff_ord _ n hd0).mp (hcauchy n)
    omega
  have hstable : ∀ (n m k : ℕ), n ≤ m → k < n → (s m).coeff (k : ℤ) = (s n).coeff (k : ℤ) := by
    intro n m k hnm hkn
    induction m with
    | zero =>
      have hn0 : n = 0 := by omega
      subst hn0; rfl
    | succ r ihr =>
      by_cases hnr : n ≤ r
      · exact (hstep_eq r k (by omega)).trans (ihr hnr)
      · have hreq : r + 1 = n := by omega
        rw [hreq]
  let x : LaurentSeries K₀ :=
    HahnSeries.ofPowerSeries ℤ K₀ (PowerSeries.mk fun k : ℕ => (s (k + 1)).coeff (k : ℤ))
  refine ⟨x, (laurentZVal_le_one_iff_isPowerSeries x).mpr (isPowerSeries_ofPowerSeries _), fun n => ?_⟩
  by_cases hd0 : x - s n = 0
  · rw [hd0, Valuation.map_zero]; exact zero_le
  · rw [hle_iff_ord (x - s n) n hd0]
    by_contra hlt
    push Not at hlt
    have hcoeff0 : (x - s n).coeff (x - s n).order = 0 := by
      rw [HahnSeries.coeff_sub]
      cases hord : (x - s n).order with
      | ofNat k =>
        rw [hord] at hlt
        change (k : ℤ) < (n : ℤ) at hlt
        have hkn : k < n := by omega
        have hx_c : x.coeff (k : ℤ) = (s (k + 1)).coeff (k : ℤ) := by
          dsimp only [x]; rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
        have hs_c : (s n).coeff (k : ℤ) = (s (k + 1)).coeff (k : ℤ) :=
          hstable (k + 1) n k (by omega) (by omega)
        change x.coeff (k : ℤ) - (s n).coeff (k : ℤ) = 0
        rw [hx_c, hs_c, sub_self]
      | negSucc k =>
        have hneg : Int.negSucc k < 0 := Int.negSucc_lt_zero k
        have hx0 : x.coeff (Int.negSucc k) = 0 := isPowerSeries_ofPowerSeries _ _ hneg
        have hsn0 : (s n).coeff (Int.negSucc k) = 0 :=
          (laurentZVal_le_one_iff_isPowerSeries (s n)).mp (hs1 n) _ hneg
        rw [hx0, hsn0, sub_self]
    exact hd0 (HahnSeries.coeff_order_eq_zero.mp hcoeff0)

/-! ### 7B. Unconditional $\mathcal{L}_{\mathrm{ring}}(t)$ Headlines (Zero `HasCaseABDichotomy`!) -/

/-- **UNCONDITIONAL HEADLINE B1 — Upward $\sigma(K_0) \to H^*$ $\forall_1\exists_1$ Transfer
for ALL Pure-Ring $\mathcal{L}_{\mathrm{ring}}(t)$-Formulas (All Primes $p \ge 2$, ZERO Unproved Hypotheses!):** -/
theorem ring_sigma_ae_upward_dimOne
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
    (hHs_res : ∀ x : Hs, vHs x ≤ 1 → ∃ c : ZMod p, vHs (x - liftZMod Hs p c) < 1)
    (hHs_zgrp : ∀ (n : ℕ), 0 < n → ¬ p ∣ n →
      ∀ x : Hs, x ≠ 0 → ∃ (r : Fin n) (y : Hs), y ≠ 0 ∧ vHs x = vHs tHs ^ (r : ℕ) * vHs y ^ n)
    (σ : K₀ →+* Hs) (hσt : σ tK = tHs)
    (htriv : ∀ c : K₀, c ≠ 0 → stdCoarsen vHs htHs0 htHs_lt hγ_max (σ c) = 1)
    (hres_w : ∀ a : Hs, stdCoarsen vHs htHs0 htHs_lt hγ_max a ≤ 1 →
      ∃ c : K₀, stdCoarsen vHs htHs0 htHs_lt hγ_max (a - σ c) < 1)
    {r : ℕ} (φ : ValQFFormula (r + 1) 1) (hring : IsRingFormula φ) (a : Fin r → K₀)
    (hK : ∀ y : Fin 1 → K₀, ∃ x : Fin 1 → K₀, φ.eval vK tK (Fin.append a y) x) :
    ∀ y : Fin 1 → Hs, ∃ x : Fin 1 → Hs, φ.eval vHs tHs (Fin.append (σ ∘ a) y) x :=
  ring_sigma_ae_upward_dimOne_of_caseAB vK vHs p htK0 htK1 hgen hK_res hcomp
    htHs0 htHs_lt hγ_max hHs_res hHs_zgrp σ hσt htriv hres_w
    (F_irred_factor_caseA_or_caseB vK p) φ hring a hK

/-- **UNCONDITIONAL HEADLINE B2 — Full Two-Sided $\sigma(K_0) \prec_{\forall_1\exists_1}^{\mathcal{L}_{\mathrm{ring}}(t)} H^*$
for ALL Pure-Ring $\mathcal{L}_{\mathrm{ring}}(t)$-Formulas (All Primes $p \ge 2$):**
Combines `ring_sigma_ae_upward_dimOne` (`K₀ → H*`) with `PosLUBarrier.dimOne_sigma_ec_Lval` (`H* → K₀`). -/
theorem ring_sigma_ae_two_sided_dimOne
    {Hs : Type u} [Field Hs] {ΓHs : Type v} [LinearOrderedCommGroupWithZero ΓHs]
    (vK : Valuation K₀ ΓK) [HenselianLocalRing (ValRing vK)]
    (vHs : Valuation Hs ΓHs) [HenselianLocalRing (ValRing vHs)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP Hs p]
    {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    (htK_max : ∀ a : K₀, vK a < 1 → vK a ≤ vK tK)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ m : ValGroup ΓK))
    (hK_res : ∀ x : K₀, vK x ≤ 1 → ∃ c : ZMod p, vK (x - liftZMod K₀ p c) < 1)
    (hcomp : IsTComplete vK tK)
    {tHs : Hs} (htHs0 : vHs tHs ≠ 0) (htHs1 : vHs tHs < 1)
    (htHs_max : ∀ a : Hs, vHs a < 1 → vHs a ≤ vHs tHs)
    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    (hHs_res : ∀ x : Hs, vHs x ≤ 1 → ∃ c : ZMod p, vHs (x - liftZMod Hs p c) < 1)
    (hHs_zgrp : ∀ (n : ℕ), 0 < n → ¬ p ∣ n →
      ∀ x : Hs, x ≠ 0 → ∃ (r : Fin n) (y : Hs), y ≠ 0 ∧ vHs x = vHs tHs ^ (r : ℕ) * vHs y ^ n)
    (σ : K₀ →+* Hs) (hσt : σ tK = tHs)
    (hσO : ∀ a : K₀, vHs (σ a) ≤ 1 ↔ vK a ≤ 1)
    (hres_w : ∀ a : Hs, stdCoarsen vHs htHs0 (Units.val_lt_val.mp htHs1) hγ_max a ≤ 1 →
      ∃ c : K₀, stdCoarsen vHs htHs0 (Units.val_lt_val.mp htHs1) hγ_max (a - σ c) < 1)
    {r : ℕ} (φ : ValQFFormula (r + 1) 1) (hring : IsRingFormula φ) (a : Fin r → K₀) :
    (∀ y : Fin 1 → K₀, ∃ x : Fin 1 → K₀, φ.eval vK tK (Fin.append a y) x) ↔
    (∀ y : Fin 1 → Hs, ∃ x : Fin 1 → Hs, φ.eval vHs tHs (Fin.append (σ ∘ a) y) x) := by
  have htriv : ∀ c : K₀, c ≠ 0 → stdCoarsen vHs htHs0 (Units.val_lt_val.mp htHs1) hγ_max (σ c) = 1 :=
    fun c hc => PosLUBarrier.stdCoarsen_trivial_of_zpowers vK vHs htK0 htHs0
      (Units.val_lt_val.mp htHs1) hγ_max σ hσt hσO hgen c hc
  constructor
  · exact ring_sigma_ae_upward_dimOne vK vHs p htK0 htK1 hgen hK_res hcomp
      htHs0 (Units.val_lt_val.mp htHs1) hγ_max hHs_res hHs_zgrp σ hσt htriv hres_w φ hring a
  · intro hHs y
    have h1 : ∃ x : Fin 1 → Hs, φ.eval vHs tHs (σ ∘ Fin.append a y) x := by
      have happ : Fin.append (σ ∘ a) (σ ∘ y) = σ ∘ Fin.append a y := by
        ext k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp
      rw [← happ]
      exact hHs (σ ∘ y)
    exact PosLUBarrier.dimOne_sigma_ec_Lval vK vHs p htK0 htK1 htK_max htHs0 htHs1 htHs_max
      hγ_max σ hσt hσO hgen hres_w φ (Fin.append a y) h1

/-- **MAIN MINI-NORTH-STAR 2 HEADLINE — Full Unconditional Two-Sided
$\mathbb{F}_p(t)^h \equiv_{\exists\forall_1\exists_1}^{\mathcal{L}_{\mathrm{ring}}(t)} \mathbb{F}_p((t))$
for ALL Primes $p \ge 2$:**
ZERO `HasCaseABDichotomy` hypothesis, ZERO Local Uniformization assumptions, completely unconditional
for arbitrary quantifier-free pure-ring $\mathcal{L}_{\mathrm{ring}}(t)$-formulas $\varphi(\bar z, y, x)$
with 1 universal variable $y$, 1 existential variable $x$, and arbitrarily many outer existential
parameters $\bar z \in \mathrm{Fin}\;r \to K$. -/
theorem sigma3_dimOne_ring_equiv_unconditional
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
    (hHs_res : ∀ x : Hs, vHs x ≤ 1 → ∃ c : ZMod p, vHs (x - liftZMod Hs p c) < 1)
    (hHs_zgrp : ∀ (n : ℕ), 0 < n → ¬ p ∣ n →
      ∀ x : Hs, x ≠ 0 → ∃ (r : Fin n) (y : Hs), y ≠ 0 ∧ vHs x = vHs tHs ^ (r : ℕ) * vHs y ^ n)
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
      (∃ z : Fin r → H, ∀ y : Fin 1 → H, ∃ x : Fin 1 → H, φ.eval vH tH (Fin.append z y) x)) :
    ∀ (r : ℕ) (φ : ValQFFormula (r + 1) 1), IsRingFormula φ →
      ((∃ z : Fin r → K₀, ∀ y : Fin 1 → K₀, ∃ x : Fin 1 → K₀, φ.eval vK tK (Fin.append z y) x) ↔
       (∃ z : Fin r → H, ∀ y : Fin 1 → H, ∃ x : Fin 1 → H, φ.eval vH tH (Fin.append z y) x)) :=
  sigma3_dimOne_ring_equiv_of_caseAB vH vK vHs p htK0 htK1 htK_max hgen hK_res hcomp
    htHs0 htHs1 htHs_max hγ_max hHs_res hHs_zgrp ι hHK_ec j σ hcomm hσt hσO hres_w
    hElemParam hElemSigma3 (F_irred_factor_caseA_or_caseB vK p)

/-! ### 7C. Unconditional $\mathcal{L}_{\mathrm{val}}(t)$ Transfer for All 1D Algebraic Curve-Valuation Disjunctions -/

/-- Strictly small under `stdCoarsen` implies strictly small under the fine valuation `vHs`. -/
theorem stdCoarsen_lt_one_imp_val_lt_one
    {Hs : Type u} [Field Hs] {ΓHs : Type v} [LinearOrderedCommGroupWithZero ΓHs]
    (vHs : Valuation Hs ΓHs) {tHs : Hs} (htHs0 : vHs tHs ≠ 0)
    (htHs_lt : Units.mk0 (vHs tHs) htHs0 < 1)
    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    {x : Hs} (hx : stdCoarsen vHs htHs0 htHs_lt hγ_max x < 1) :
    vHs x < 1 := by
  by_contra hnot
  have h1 : 1 ≤ vHs x := not_lt.mp hnot
  have hx0 : x ≠ 0 := fun h0 => by rw [h0, Valuation.map_zero] at h1; exact not_lt_of_ge h1 zero_lt_one
  have hinv_le1 : vHs x⁻¹ ≤ 1 := by
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ h1
  have hmem_w : x⁻¹ ∈ ValRing (stdCoarsen vHs htHs0 htHs_lt hγ_max) :=
    (mem_stdCoarsen_valRing_iff vHs htHs0 htHs_lt hγ_max x⁻¹).mpr ⟨0, by simpa using hinv_le1⟩
  have hw_inv : stdCoarsen vHs htHs0 htHs_lt hγ_max x⁻¹ ≤ 1 := hmem_w
  rw [map_inv₀] at hw_inv
  have hwx_pos : 0 < stdCoarsen vHs htHs0 htHs_lt hγ_max x :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx0)
  have h1le : 1 ≤ stdCoarsen vHs htHs0 htHs_lt hγ_max x := by
    have hmul := mul_le_mul_of_nonneg_right hw_inv hwx_pos.le
    rwa [inv_mul_cancel₀ hwx_pos.ne', one_mul] at hmul
  exact not_lt_of_ge h1le hx

/-- Any valued field embedding `σ : K₀ →+* Hs` fixing `tK ↦ tHs` and reflecting `ValRing` preserves
all quantifier-free $\mathcal{L}_{\mathrm{val}}(t)$-formulas `ValQFFormula`. -/
theorem valQFFormula_eval_map_sigma
    {Hs : Type u} [Field Hs] {ΓHs : Type v} [LinearOrderedCommGroupWithZero ΓHs]
    (vK : Valuation K₀ ΓK) (vHs : Valuation Hs ΓHs)
    {tK : K₀} {tHs : Hs} (σ : K₀ →+* Hs)
    (hσt : σ tK = tHs) (hσO : ∀ a : K₀, vHs (σ a) ≤ 1 ↔ vK a ≤ 1)
    {m d : ℕ} (y : Fin m → K₀) (x : Fin d → K₀) (ψ : ValQFFormula m d) :
    ψ.eval vHs tHs (σ ∘ y) (σ ∘ x) ↔ ψ.eval vK tK y x := by
  have hev : ∀ p : MvPolynomial (Fin m ⊕ Fin d) (Polynomial ℤ),
      ValQFFormula.evalPoly tHs (σ ∘ y) (σ ∘ x) p = σ (ValQFFormula.evalPoly tK y x p) := by
    intro p
    unfold ValQFFormula.evalPoly
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.eval₂_C, MvPolynomial.eval₂_C]
      simp only [Polynomial.coe_eval₂RingHom]
      have hcomp : Int.castRingHom Hs = σ.comp (Int.castRingHom K₀) := by ext; simp
      rw [hcomp, ← hσt, ← Polynomial.hom_eval₂]
    | add p q ihp ihq => rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, map_add, ihp, ihq]
    | mul_X p v ih =>
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
        map_mul, ih]
      cases v <;> simp
  have hle_iff : ∀ a b : K₀, vHs (σ a) ≤ vHs (σ b) ↔ vK a ≤ vK b := by
    intro a b
    by_cases hb : b = 0
    · subst hb
      rw [map_zero, Valuation.map_zero, Valuation.map_zero, le_zero_iff, le_zero_iff,
        Valuation.zero_iff, Valuation.zero_iff]
      exact ⟨fun h => σ.injective (h.trans (map_zero σ).symm), fun h => by rw [h, map_zero]⟩
    · have hσb : vHs (σ b) ≠ 0 := (Valuation.ne_zero_iff vHs).mpr ((_root_.map_ne_zero σ).mpr hb)
      have hvb : vK b ≠ 0 := (Valuation.ne_zero_iff vK).mpr hb
      have h1 : vHs (σ a) ≤ vHs (σ b) ↔ vHs (σ (a * b⁻¹)) ≤ 1 := by
        rw [map_mul, map_inv₀, Valuation.map_mul, map_inv₀]
        constructor
        · intro h
          have hm := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (zero_le : (0 : ΓHs) ≤ vHs (σ b)))
          rwa [mul_inv_cancel₀ hσb] at hm
        · intro h
          have hm := mul_le_mul_of_nonneg_right h (zero_le : (0 : ΓHs) ≤ vHs (σ b))
          rwa [mul_assoc, inv_mul_cancel₀ hσb, mul_one, one_mul] at hm
      have h2 : vK a ≤ vK b ↔ vK (a * b⁻¹) ≤ 1 := by
        rw [Valuation.map_mul, map_inv₀]
        constructor
        · intro h
          have hm := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (zero_le : (0 : ΓK) ≤ vK b))
          rwa [mul_inv_cancel₀ hvb] at hm
        · intro h
          have hm := mul_le_mul_of_nonneg_right h (zero_le : (0 : ΓK) ≤ vK b)
          rwa [mul_assoc, inv_mul_cancel₀ hvb, mul_one, one_mul] at hm
      rw [h1, hσO, ← h2]
  induction ψ with
  | bot => exact Iff.rfl
  | eq p =>
    simp only [ValQFFormula.eval, hev]
    exact ⟨fun h => σ.injective (h.trans (map_zero σ).symm), fun h => by rw [h, map_zero]⟩
  | valLe p q =>
    simp only [ValQFFormula.eval, hev]
    exact hle_iff _ _
  | imp φ ψ ihφ ihψ =>
    simp only [ValQFFormula.eval]
    exact imp_congr ihφ ihψ

/-- Lexicographic valuation order `(order_Z, vK ∘ leadingCoeff)` on `LaurentSeries K₀` matching
the composite rank-2 valuation `(stdCoarsen, vK)` on `H*` and `tK^N`-specialization on `K₀`! -/
def lexValLe (vK : Valuation K₀ ΓK) (s₁ s₂ : LaurentSeries K₀) : Prop :=
  s₁ = 0 ∨ (s₂ ≠ 0 ∧ (s₂.order < s₁.order ∨
    (s₁.order = s₂.order ∧ vK s₁.leadingCoeff ≤ vK s₂.leadingCoeff)))

/-- Bridge 1: under `simultaneous_subalgebra_lift_hom` into `(Hs, vHs)` (`0 < w(z) < 1`),
`vHs` matches `lexValLe vK` identically! -/
theorem lexValLe_iff_vHs
    {Hs : Type u} [Field Hs] {ΓHs : Type v} [LinearOrderedCommGroupWithZero ΓHs]
    (vK : Valuation K₀ ΓK) (vHs : Valuation Hs ΓHs)
    {tHs : Hs} (htHs0 : vHs tHs ≠ 0) (htHs_lt : Units.mk0 (vHs tHs) htHs0 < 1)
    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    (σ : K₀ →+* Hs)
    (hσO : ∀ a : K₀, vHs (σ a) ≤ 1 ↔ vK a ≤ 1)
    (htriv : ∀ c : K₀, c ≠ 0 → stdCoarsen vHs htHs0 htHs_lt hγ_max (σ c) = 1)
    {z : Hs}
    (hz0 : stdCoarsen vHs htHs0 htHs_lt hγ_max z ≠ 0)
    (hz1 : stdCoarsen vHs htHs0 htHs_lt hγ_max z < 1)
    {s₁ s₂ : LaurentSeries K₀} {u₁ u₂ : Hs}
    (hu₁ : (s₁ = 0 → u₁ = 0) ∧ (s₁ ≠ 0 → vHs u₁ = vHs (σ s₁.leadingCoeff) * vHs z ^ s₁.order))
    (hu₂ : (s₂ = 0 → u₂ = 0) ∧ (s₂ ≠ 0 → vHs u₂ = vHs (σ s₂.leadingCoeff) * vHs z ^ s₂.order)) :
    vHs u₁ ≤ vHs u₂ ↔ lexValLe vK s₁ s₂ := by
  let w := stdCoarsen vHs htHs0 htHs_lt hγ_max
  have hz_ne : z ≠ 0 := (Valuation.ne_zero_iff w).mp hz0
  have hvz_ne : vHs z ≠ 0 := (Valuation.ne_zero_iff vHs).mpr hz_ne
  have hσ_le : ∀ a b : K₀, b ≠ 0 → (vHs (σ a) ≤ vHs (σ b) ↔ vK a ≤ vK b) := by
    intro a b hb
    have hσb : vHs (σ b) ≠ 0 := (Valuation.ne_zero_iff vHs).mpr ((_root_.map_ne_zero σ).mpr hb)
    have hvb : vK b ≠ 0 := (Valuation.ne_zero_iff vK).mpr hb
    have h1 : vHs (σ a) ≤ vHs (σ b) ↔ vHs (σ (a * b⁻¹)) ≤ 1 := by
      rw [map_mul, map_inv₀, Valuation.map_mul, map_inv₀]
      constructor
      · intro h; have hm := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (zero_le : (0 : ΓHs) ≤ vHs (σ b)))
        rwa [mul_inv_cancel₀ hσb] at hm
      · intro h; have hm := mul_le_mul_of_nonneg_right h (zero_le : (0 : ΓHs) ≤ vHs (σ b))
        rwa [mul_assoc, inv_mul_cancel₀ hσb, mul_one, one_mul] at hm
    have h2 : vK a ≤ vK b ↔ vK (a * b⁻¹) ≤ 1 := by
      rw [Valuation.map_mul, map_inv₀]
      constructor
      · intro h; have hm := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (zero_le : (0 : ΓK) ≤ vK b))
        rwa [mul_inv_cancel₀ hvb] at hm
      · intro h; have hm := mul_le_mul_of_nonneg_right h (zero_le : (0 : ΓK) ≤ vK b)
        rwa [mul_assoc, inv_mul_cancel₀ hvb, mul_one, one_mul] at hm
    rw [h1, hσO, ← h2]
  have hord_lt_imp : ∀ (c₁ c₂ : K₀) (m₁ m₂ : ℤ), c₁ ≠ 0 → c₂ ≠ 0 → m₂ < m₁ →
      vHs (σ c₁) * vHs z ^ m₁ < vHs (σ c₂) * vHs z ^ m₂ := by
    intro c₁ c₂ m₁ m₂ hc₁ hc₂ hm
    obtain ⟨k, hk⟩ := Int.exists_add_of_le (show m₂ + 1 ≤ m₁ by omega)
    have hdiff_eq : m₁ - m₂ = ((k + 1 : ℕ) : ℤ) := by omega
    have hw_rat : w (σ (c₁ * c₂⁻¹) * z ^ (k + 1)) < 1 := by
      rw [Valuation.map_mul, htriv _ (mul_ne_zero hc₁ (inv_ne_zero hc₂)), one_mul, Valuation.map_pow]
      rw [pow_succ]
      calc w z ^ k * w z ≤ 1 * w z := mul_le_mul_of_nonneg_right (pow_le_one' hz1.le k) zero_le
        _ = w z := one_mul _
        _ < 1 := hz1
    have hv_rat : vHs (σ (c₁ * c₂⁻¹) * z ^ (k + 1)) < 1 :=
      stdCoarsen_lt_one_imp_val_lt_one vHs htHs0 htHs_lt hγ_max hw_rat
    rw [Valuation.map_mul, map_mul, map_inv₀, Valuation.map_mul, map_inv₀, Valuation.map_pow] at hv_rat
    have hpos : 0 < vHs (σ c₂) * vHs z ^ m₂ :=
      mul_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff vHs).mpr ((_root_.map_ne_zero σ).mpr hc₂)))
        (zero_lt_iff.mpr (zpow_ne_zero m₂ hvz_ne))
    have hmul := mul_lt_mul_of_pos_right hv_rat hpos
    rw [one_mul] at hmul
    have hre : (vHs (σ c₁) * (vHs (σ c₂))⁻¹ * vHs z ^ (k + 1)) * (vHs (σ c₂) * vHs z ^ m₂) =
        vHs (σ c₁) * vHs z ^ m₁ := by
      have hc2_v : vHs (σ c₂) ≠ 0 := (Valuation.ne_zero_iff vHs).mpr ((_root_.map_ne_zero σ).mpr hc₂)
      have hz_eq : vHs z ^ (k + 1) * vHs z ^ m₂ = vHs z ^ m₁ := by
        rw [← zpow_natCast, ← zpow_add₀ hvz_ne]; congr 1; omega
      calc (vHs (σ c₁) * (vHs (σ c₂))⁻¹ * vHs z ^ (k + 1)) * (vHs (σ c₂) * vHs z ^ m₂)
          = vHs (σ c₁) * ((vHs (σ c₂))⁻¹ * vHs (σ c₂)) * (vHs z ^ (k + 1) * vHs z ^ m₂) := by
            rw [mul_assoc (vHs (σ c₁) * (vHs (σ c₂))⁻¹), mul_left_comm (vHs z ^ (k + 1)) (vHs (σ c₂)),
              ← mul_assoc (vHs (σ c₁) * (vHs (σ c₂))⁻¹), mul_assoc (vHs (σ c₁))]
        _ = vHs (σ c₁) * 1 * vHs z ^ m₁ := by rw [inv_mul_cancel₀ hc2_v, hz_eq]
        _ = vHs (σ c₁) * vHs z ^ m₁ := by rw [mul_one]
    rwa [hre] at hmul
  by_cases hs₁ : s₁ = 0
  · rw [hu₁.1 hs₁, Valuation.map_zero]
    simp [lexValLe, hs₁]
  · by_cases hs₂ : s₂ = 0
    · rw [hu₂.1 hs₂, Valuation.map_zero, hu₁.2 hs₁]
      have hlc₁ : s₁.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr hs₁
      have hpos : 0 < vHs (σ s₁.leadingCoeff) * vHs z ^ s₁.order :=
        mul_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff vHs).mpr ((_root_.map_ne_zero σ).mpr hlc₁)))
          (zero_lt_iff.mpr (zpow_ne_zero _ hvz_ne))
      simp [lexValLe, hs₁, hs₂, not_le.mpr hpos]
    · rw [hu₁.2 hs₁, hu₂.2 hs₂]
      have hlc₁ : s₁.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr hs₁
      have hlc₂ : s₂.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr hs₂
      unfold lexValLe
      simp only [hs₁, hs₂, ne_eq, not_false_eq_true, true_and, false_or]
      rcases lt_trichotomy s₂.order s₁.order with hlt | heq | hgt
      · have h1 := (hord_lt_imp _ _ _ _ hlc₁ hlc₂ hlt).le
        exact ⟨fun _ => Or.inl hlt, fun _ => h1⟩
      · have hpos_z : 0 < vHs z ^ s₁.order := zero_lt_iff.mpr (zpow_ne_zero _ hvz_ne)
        rw [heq]
        have hmul_iff : vHs (σ s₁.leadingCoeff) * vHs z ^ s₁.order ≤
            vHs (σ s₂.leadingCoeff) * vHs z ^ s₁.order ↔
            vHs (σ s₁.leadingCoeff) ≤ vHs (σ s₂.leadingCoeff) :=
          mul_le_mul_iff_left₀ hpos_z
        rw [hmul_iff, hσ_le _ _ hlc₂]
        simp
      · have h1 := hord_lt_imp _ _ _ _ hlc₂ hlc₁ hgt
        exact ⟨fun h => absurd h (not_le.mpr h1),
          fun h => by rcases h with hlt | ⟨heq, _⟩ <;> omega⟩

/-- Bridge 2: for ANY finite list of nonzero `LaurentSeries K₀` observables, there is a uniform
threshold `N_lex` such that EVERY `z₁ ∈ K₀ˣ` with `vK z₁ ≤ vK tK ^ N_lex` makes the specialized
valuation formula match `lexValLe vK` identically on all pairs from `obs` (and zero)! -/
theorem exists_Nlex_of_obs
    (vK : Valuation K₀ ΓK) {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ m : ValGroup ΓK))
    (obs : List (LaurentSeries K₀)) (hobs : ∀ s ∈ obs, s ≠ 0) :
    ∃ N_lex : ℕ, ∀ z₁ : K₀, z₁ ≠ 0 → vK z₁ ≤ vK tK ^ N_lex →
      ∀ s₁ ∈ obs, ∀ s₂ ∈ obs,
        (vK s₁.leadingCoeff * vK z₁ ^ s₁.order ≤ vK s₂.leadingCoeff * vK z₁ ^ s₂.order ↔
          lexValLe vK s₁ s₂) := by
  have hM_exists : ∃ M : ℕ, ∀ s ∈ obs, ∃ m : ℤ,
      vK s.leadingCoeff = ((Units.mk0 (vK tK) htK0) ^ m : ValGroup ΓK) ∧ m.natAbs ≤ M := by
    induction obs with
    | nil => exact ⟨0, by simp⟩
    | cons a tail ih =>
      obtain ⟨Mt, hMt⟩ := ih (fun s hs => hobs s (List.mem_cons_of_mem a hs))
      have ha0 : a ≠ 0 := hobs a List.mem_cons_self
      obtain ⟨ma, hma⟩ := hgen a.leadingCoeff (HahnSeries.leadingCoeff_ne_zero.mpr ha0)
      refine ⟨max Mt ma.natAbs, fun s hs => ?_⟩
      rcases List.mem_cons.mp hs with rfl | hst
      · exact ⟨ma, hma, le_max_right _ _⟩
      · obtain ⟨m, hm, hle⟩ := hMt s hst
        exact ⟨m, hm, hle.trans (le_max_left _ _)⟩
  obtain ⟨M, hM⟩ := hM_exists
  have hzpow_le_iff : ∀ a b : ℤ,
      (((Units.mk0 (vK tK) htK0) ^ a : ValGroup ΓK) : ΓK) ≤
      (((Units.mk0 (vK tK) htK0) ^ b : ValGroup ΓK) : ΓK) ↔ b ≤ a := fun a b =>
    ⟨fun h => by
      by_contra hlt; push Not at hlt
      exact not_lt_of_ge h (zpow_val_lt_w11 vK htK0 htK1 hlt),
     fun h => zpow_val_le_w11 vK htK0 htK1 h⟩
  refine ⟨2 * M + 1, fun z₁ hz₁ hle s₁ hs₁ s₂ hs₂ => ?_⟩
  obtain ⟨Nz, hNz⟩ := hgen z₁ hz₁
  have hNz_ge : ((2 * M + 1 : ℕ) : ℤ) ≤ Nz := by
    rw [hNz, val_pow_tK_eq_zpow vK htK0] at hle
    exact (hzpow_le_iff Nz ((2 * M + 1 : ℕ) : ℤ)).mp hle
  obtain ⟨m₁, hm₁, hle₁⟩ := hM s₁ hs₁
  obtain ⟨m₂, hm₂, hle₂⟩ := hM s₂ hs₂
  have hv1 : vK s₁.leadingCoeff * vK z₁ ^ s₁.order =
      (((Units.mk0 (vK tK) htK0) ^ (m₁ + Nz * s₁.order) : ValGroup ΓK) : ΓK) := by
    rw [hm₁, hNz, ← Units.val_zpow_eq_zpow_val, ← Units.val_mul, ← zpow_mul, ← zpow_add]
  have hv2 : vK s₂.leadingCoeff * vK z₁ ^ s₂.order =
      (((Units.mk0 (vK tK) htK0) ^ (m₂ + Nz * s₂.order) : ValGroup ΓK) : ΓK) := by
    rw [hm₂, hNz, ← Units.val_zpow_eq_zpow_val, ← Units.val_mul, ← zpow_mul, ← zpow_add]
  rw [hv1, hv2, hzpow_le_iff]
  unfold lexValLe
  have hs₁_ne : s₁ ≠ 0 := hobs s₁ hs₁
  have hs₂_ne : s₂ ≠ 0 := hobs s₂ hs₂
  simp only [hs₁_ne, hs₂_ne, ne_eq, not_false_eq_true, true_and, false_or]
  rw [hm₁, hm₂, hzpow_le_iff]
  rcases lt_trichotomy s₂.order s₁.order with hlt | heq | hgt
  · have h1 : m₂ + Nz * s₂.order ≤ m₁ + Nz * s₁.order := by
      have hdiff : 1 ≤ s₁.order - s₂.order := by omega
      have hprod : Nz ≤ Nz * (s₁.order - s₂.order) := by nlinarith
      have hmb : m₂ - m₁ ≤ 2 * (M : ℤ) := by omega
      push_cast at hNz_ge; nlinarith
    exact ⟨fun _ => Or.inl hlt, fun _ => h1⟩
  · rw [heq]
    constructor
    · intro h; right; exact ⟨rfl, by omega⟩
    · rintro (hlt | ⟨_, hle'⟩)
      · exact absurd hlt (lt_irrefl _)
      · omega
  · have h1 : m₁ + Nz * s₁.order < m₂ + Nz * s₂.order := by
      have hdiff : 1 ≤ s₂.order - s₁.order := by omega
      have hprod : Nz ≤ Nz * (s₂.order - s₁.order) := by nlinarith
      have hmb : m₁ - m₂ ≤ 2 * (M : ℤ) := by omega
      push_cast at hNz_ge; nlinarith
    exact ⟨fun h => absurd h (not_le.mpr h1),
      fun h => by rcases h with hlt | ⟨heq, _⟩ <;> omega⟩

/-- Extract all atom polynomials appearing in a `ValQFFormula`. -/
def formulaAtomPolys {m d : ℕ} :
    ValQFFormula m d → List (MvPolynomial (Fin m ⊕ Fin d) (Polynomial ℤ))
  | .bot => []
  | .eq p => [p]
  | .valLe p q => [p, q]
  | .imp φ ψ => formulaAtomPolys φ ++ formulaAtomPolys ψ

/-- Evaluate a `ValQFFormula (r + 1) 1` at formal Laurent series `(yL, xL)` under the composite
lexicographic valuation `lexValLe vK`. -/
noncomputable def evalLex (vK : Valuation K₀ ΓK) {r : ℕ} (tK : K₀) (a : Fin r → K₀)
    (yL xL : LaurentSeries K₀) : ValQFFormula (r + 1) 1 → Prop
  | .bot => False
  | .eq p => bivarAlgEvalHom (algebraMap K₀ (LaurentSeries K₀)) yL xL (mvPolyToBivar tK a p) = 0
  | .valLe p q =>
      lexValLe vK
        (bivarAlgEvalHom (algebraMap K₀ (LaurentSeries K₀)) yL xL (mvPolyToBivar tK a p))
        (bivarAlgEvalHom (algebraMap K₀ (LaurentSeries K₀)) yL xL (mvPolyToBivar tK a q))
  | .imp φ ψ => evalLex vK tK a yL xL φ → evalLex vK tK a yL xL ψ

/-- Unified preservation lemma: whenever `vM` and zero-testing on `(yM, xM)` match `lexValLe vK`
on all atom polynomials of `ψ` at `(yL, xL)`,
`ψ.eval vM (σ tK) (Fin.append (σ ∘ a) (fun _ => yM)) (fun _ => xM) ↔ evalLex vK tK a yL xL ψ`! -/
theorem evalLex_iff_eval_of_hom
    {M : Type u} [Field M] {ΓM : Type v} [LinearOrderedCommGroupWithZero ΓM]
    (vK : Valuation K₀ ΓK) (vM : Valuation M ΓM)
    (σ : K₀ →+* M) {r : ℕ} (tK : K₀) (a : Fin r → K₀)
    (yL xL : LaurentSeries K₀) (yM xM : M)
    (ψ : ValQFFormula (r + 1) 1)
    (hval_match : ∀ P ∈ formulaAtomPolys ψ, ∀ Q ∈ formulaAtomPolys ψ,
      let sP := bivarAlgEvalHom (algebraMap K₀ (LaurentSeries K₀)) yL xL (mvPolyToBivar tK a P)
      let sQ := bivarAlgEvalHom (algebraMap K₀ (LaurentSeries K₀)) yL xL (mvPolyToBivar tK a Q)
      vM (ValQFFormula.evalPoly (σ tK) (Fin.append (σ ∘ a) (fun _ => yM)) (fun _ => xM) P) ≤
      vM (ValQFFormula.evalPoly (σ tK) (Fin.append (σ ∘ a) (fun _ => yM)) (fun _ => xM) Q) ↔ lexValLe vK sP sQ)
    (hzero_match : ∀ P ∈ formulaAtomPolys ψ,
      ValQFFormula.evalPoly (σ tK) (Fin.append (σ ∘ a) (fun _ => yM)) (fun _ => xM) P = 0 ↔
        bivarAlgEvalHom (algebraMap K₀ (LaurentSeries K₀)) yL xL (mvPolyToBivar tK a P) = 0) :
    ψ.eval vM (σ tK) (Fin.append (σ ∘ a) (fun _ => yM)) (fun _ => xM) ↔ evalLex vK tK a yL xL ψ := by
  induction ψ with
  | bot => exact Iff.rfl
  | eq p =>
    simp only [ValQFFormula.eval, evalLex]
    exact hzero_match p (by simp [formulaAtomPolys])
  | valLe p q =>
    simp only [ValQFFormula.eval, evalLex]
    exact hval_match p (by simp [formulaAtomPolys]) q (by simp [formulaAtomPolys])
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [ValQFFormula.eval, evalLex]
    refine imp_congr (ih₁ ?_ ?_) (ih₂ ?_ ?_)
    · intro P hP Q hQ
      exact hval_match P (List.mem_append_left _ hP) Q (List.mem_append_left _ hQ)
    · intro P hP
      exact hzero_match P (List.mem_append_left _ hP)
    · intro P hP Q hQ
      exact hval_match P (List.mem_append_right _ hP) Q (List.mem_append_right _ hQ)
    · intro P hP
      exact hzero_match P (List.mem_append_right _ hP)

/-- Helper: `bivarAlgEvalHom` of any bivariate polynomial `P` evaluated at elements `(yL, xL) ∈ A`
lies in `A` and commutes with any ring hom `τ : A →+* M` extending `σ`. -/
theorem bivarAlgEvalHom_mem_subalg_and_map
    {M : Type u} [Field M] (σ : K₀ →+* M)
    {A : Subalgebra K₀ (LaurentSeries K₀)} (τ : A →+* M)
    (hτ_c : ∀ c : K₀, τ (algebraMap K₀ A c) = σ c)
    {yL xL : LaurentSeries K₀} (hyA : yL ∈ A) (hxA : xL ∈ A)
    (P : Polynomial (Polynomial K₀)) :
    ∃ hmem : bivarAlgEvalHom (algebraMap K₀ (LaurentSeries K₀)) yL xL P ∈ A,
      τ ⟨bivarAlgEvalHom (algebraMap K₀ (LaurentSeries K₀)) yL xL P, hmem⟩ =
        bivarAlgEvalHom σ (τ ⟨yL, hyA⟩) (τ ⟨xL, hxA⟩) P := by
  let vA : A := bivarAlgEvalHom (algebraMap K₀ A) ⟨yL, hyA⟩ ⟨xL, hxA⟩ P
  have hval : (vA : LaurentSeries K₀) = bivarAlgEvalHom (algebraMap K₀ (LaurentSeries K₀)) yL xL P := by
    dsimp only [vA, bivarAlgEvalHom]
    have h1 : A.val.toRingHom.comp (Polynomial.eval₂RingHom (algebraMap K₀ A) ⟨yL, hyA⟩) =
        Polynomial.eval₂RingHom (algebraMap K₀ (LaurentSeries K₀)) yL := by
      apply Polynomial.ringHom_ext
      · intro c; simp
      · simp
    change A.val.toRingHom ((Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (algebraMap K₀ A) ⟨yL, hyA⟩) ⟨xL, hxA⟩) P) = _
    rw [Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂, h1]; rfl
  refine ⟨hval ▸ vA.2, ?_⟩
  have heqA : (⟨bivarAlgEvalHom (algebraMap K₀ (LaurentSeries K₀)) yL xL P, hval ▸ vA.2⟩ : A) = vA :=
    Subtype.ext hval.symm
  rw [heqA]
  dsimp only [vA, bivarAlgEvalHom]
  have h1 : τ.comp (Polynomial.eval₂RingHom (algebraMap K₀ A) ⟨yL, hyA⟩) =
      Polynomial.eval₂RingHom σ (τ ⟨yL, hyA⟩) := by
    apply Polynomial.ringHom_ext
    · intro c; simp [hτ_c]
    · simp
  rw [Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂, h1]; rfl

theorem bivarShiftY_ne_zero (c : K₀) {P : Polynomial (Polynomial K₀)} (hP : P ≠ 0) :
    bivarShiftY c P ≠ 0 := by
  intro h0
  have hcomp : bivarShiftY (-c) (bivarShiftY c P) = P := by
    unfold bivarShiftY
    rw [Polynomial.map_map]
    have hid : (Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (-c) + Polynomial.X)).comp
        (Polynomial.eval₂RingHom Polynomial.C (Polynomial.C c + Polynomial.X)) = RingHom.id _ := by
      apply Polynomial.ringHom_ext
      · intro a; simp
      · simp
    rw [hid, Polynomial.map_id]
  rw [h0, bivarShiftY, Polynomial.map_zero] at hcomp
  exact hP hcomp.symm

theorem bivarRecipY_ne_zero {P : Polynomial (Polynomial K₀)} (hP : P ≠ 0) :
    bivarRecipY (bivarYDeg P) P ≠ 0 := by
  intro h0
  let D := bivarYDeg P
  let i := P.natDegree
  have hi_ne : P.coeff i ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  let j := (P.coeff i).natDegree
  have hj_ne : (P.coeff i).coeff j ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hi_ne
  have hjD : j ≤ D :=
    Finset.le_sup (f := fun k => (P.coeff k).natDegree) (Finset.mem_range.mpr (Nat.lt_succ_self i))
  have hc_i := congrArg (fun Q : Polynomial (Polynomial K₀) => (Q.coeff i).coeff (D - j)) h0
  rw [Polynomial.coeff_zero, Polynomial.coeff_zero] at hc_i
  dsimp only [bivarRecipY] at hc_i
  have hsum1 : (∑ m ∈ Finset.range (P.natDegree + 1),
      Polynomial.C (∑ k ∈ Finset.range (D + 1), Polynomial.C ((P.coeff m).coeff k) * Polynomial.X ^ (D - k)) *
        Polynomial.X ^ m).coeff i =
      ∑ m ∈ Finset.range (P.natDegree + 1),
        (Polynomial.C (∑ k ∈ Finset.range (D + 1), Polynomial.C ((P.coeff m).coeff k) * Polynomial.X ^ (D - k)) *
          Polynomial.X ^ m).coeff i :=
    map_sum (Polynomial.lcoeff (Polynomial K₀) i) _ _
  rw [hsum1, Finset.sum_eq_single i] at hc_i
  · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr (fun h => absurd rfl h)] at hc_i
    have hsum2 : (∑ k ∈ Finset.range (D + 1), Polynomial.C ((P.coeff i).coeff k) * Polynomial.X ^ (D - k)).coeff (D - j) =
        ∑ k ∈ Finset.range (D + 1), (Polynomial.C ((P.coeff i).coeff k) * Polynomial.X ^ (D - k)).coeff (D - j) :=
      map_sum (Polynomial.lcoeff K₀ (D - j)) _ _
    rw [hsum2, Finset.sum_eq_single j] at hc_i
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr (fun h => absurd rfl h)] at hc_i
      exact hj_ne hc_i
    · intro k hk hkj
      have hkD : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjD)) hnot
  · intro m _ hmi
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun h => absurd h hmi.symm)]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self i)) hnot

/-- Helper: kill ONE nonlinear irreducible factor `g` carrying a `FactorWitness` at specialization
`φ : A →ₐ[K₀] K₀` with `φ πA = z₁ = tK ^ (p ^ K_max * N) * η`. -/
private theorem kill_factor_witness_at_spec_w11
    (vK : Valuation K₀ ΓK) (p : ℕ) [hp : Fact p.Prime]
    {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ m : ValGroup ΓK))
    {A : Subalgebra K₀ (LaurentSeries K₀)} (hπA : laurentPi K₀ ∈ A)
    (φ : A →ₐ[K₀] K₀) {K_max N C_ps R : ℕ} {η : K₀}
    (hR1 : 1 ≤ R) (hη1 : vK η = 1)
    (hφ_pi : φ ⟨laurentPi K₀, hπA⟩ = tK ^ (p ^ K_max * N) * η)
    {g : Polynomial (laurentRelAlg K₀)} (hgA : ∀ j, (g.coeff j : LaurentSeries K₀) ∈ A)
    (W : FactorWitness vK p htK0 g)
    (hW_memA : match W with
      | .caseA d =>
        (∀ j, (d.h.coeff j : LaurentSeries K₀) ∈ A) ∧
        (∀ j, (d.C_poly.coeff j : LaurentSeries K₀) ∈ A) ∧
        (∀ j, (d.Q_poly.coeff j : LaurentSeries K₀) ∈ A) ∧
        (∀ j ≤ d.h.natDegree, ∃ hmem : (d.cs j : LaurentSeries K₀) ∈ A,
          vK (φ ⟨(d.cs j : LaurentSeries K₀), hmem⟩) ≤
            (((Units.mk0 (vK tK) htK0) ^ (-(C_ps : ℤ)) : ValGroup ΓK) : ΓK)) ∧
        C_ps + d.r * d.M < p ^ K_max * N
      | .caseB d =>
        (∀ j, (d.E_poly.coeff j : LaurentSeries K₀) ∈ A) ∧
        (∀ j, (d.C_poly.coeff j : LaurentSeries K₀) ∈ A) ∧
        (∀ j, (d.Q_poly.coeff j : LaurentSeries K₀) ∈ A) ∧
        (∃ hmem : (d.b : LaurentSeries K₀) ∈ A,
          vK (φ ⟨(d.b : LaurentSeries K₀), hmem⟩) ≤
            (((Units.mk0 (vK tK) htK0) ^ (-(C_ps : ℤ)) : ValGroup ΓK) : ΓK)) ∧
        (∀ s, 1 ≤ s → s < p ^ d.k → ∃ hmem : (d.cs s : LaurentSeries K₀) ∈ A,
          vK (φ ⟨(d.cs s : LaurentSeries K₀), hmem⟩) ≤
            (((Units.mk0 (vK tK) htK0) ^ (-(C_ps : ℤ)) : ValGroup ΓK) : ΓK)) ∧
        d.k ≤ K_max ∧
        (∀ x : K₀, vK x ≤ 1 → vK tK ^ R < vK (x ^ p + (d.u₀ * tK ^ (-d.m₀)) * η)) ∧
        C_ps + R + d.m₀.natAbs + 2 ≤ N)
    (x₁ : K₀) :
    ((liftPolyToSubalg A g hgA).map φ.toRingHom).eval x₁ ≠ 0 := by
  intro hgA_root
  let πA : A := ⟨laurentPi K₀, hπA⟩
  let z₁ : K₀ := tK ^ (p ^ K_max * N) * η
  have hφ_c : ∀ c : K₀, φ (algebraMap K₀ A c) = c := fun c => φ.commutes c
  have hvz₁ : vK z₁ = vK tK ^ (p ^ K_max * N) := by
    dsimp only [z₁]; rw [Valuation.map_mul, hη1, mul_one, Valuation.map_pow]
  have hvz₁_zpow : vK z₁ = (((Units.mk0 (vK tK) htK0) ^ ((p ^ K_max * N : ℕ) : ℤ) : ValGroup ΓK) : ΓK) := by
    rw [hvz₁, val_pow_tK_eq_zpow vK htK0]
  have hzpow_lt : ∀ {a b : ℤ}, a < b →
      (((Units.mk0 (vK tK) htK0) ^ b : ValGroup ΓK) : ΓK) <
      (((Units.mk0 (vK tK) htK0) ^ a : ValGroup ΓK) : ΓK) := fun hab =>
    zpow_val_lt_w11 vK htK0 htK1 hab
  let gA := liftPolyToSubalg A g hgA
  cases W with
  | caseA d =>
    obtain ⟨hhA_mem, hCA_mem, hQA_mem, hcs_bound, hN_big⟩ := hW_memA
    let hA_poly := liftPolyToSubalg A d.h hhA_mem
    let CA_poly := liftPolyToSubalg A d.C_poly hCA_mem
    let QA_poly := liftPolyToSubalg A d.Q_poly hQA_mem
    have hcomp_A : hA_poly.comp CA_poly = QA_poly * gA := by
      apply Polynomial.map_injective A.val.toRingHom Subtype.val_injective
      rw [Polynomial.map_comp, Polynomial.map_mul, liftPolyToSubalg_map_val,
        liftPolyToSubalg_map_val, liftPolyToSubalg_map_val, liftPolyToSubalg_map_val,
        ← Polynomial.map_comp, ← Polynomial.map_mul, d.comp_eq]
    have h_spec_root : (hA_poly.map φ.toRingHom).eval ((CA_poly.map φ.toRingHom).eval x₁) = 0 := by
      rw [← Polynomial.eval_comp, ← Polynomial.map_comp, hcomp_A, Polynomial.map_mul,
        Polynomial.eval_mul, hgA_root, mul_zero]
    have h_spec_monic : (hA_poly.map φ.toRingHom).Monic :=
      (liftPolyToSubalg_monic A d.h hhA_mem d.h_monic).map φ.toRingHom
    have h_spec_deg : (hA_poly.map φ.toRingHom).natDegree = (d.hbar ^ d.r).natDegree := by
      rw [(liftPolyToSubalg_monic A d.h hhA_mem d.h_monic).natDegree_map φ.toRingHom,
        liftPolyToSubalg_natDegree, d.h_deg]
    have hclose : ∀ j, vK ((hA_poly.map φ.toRingHom).coeff j - (d.hbar ^ d.r).coeff j) < vK tK ^ (d.r * d.M) := by
      intro j
      by_cases hj : j ≤ d.h.natDegree
      · obtain ⟨hcs_mem, hcs_v⟩ := hcs_bound j hj
        have hcoeff_A : hA_poly.coeff j =
            algebraMap K₀ A ((d.hbar ^ d.r).coeff j) + πA * ⟨(d.cs j : LaurentSeries K₀), hcs_mem⟩ := by
          apply Subtype.ext
          rw [liftPolyToSubalg_coeff, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
            algebraMap_eq_hahnC_w11]
          exact d.h_coeff j
        rw [Polynomial.coeff_map, hcoeff_A, map_add, map_mul]
        change vK ((φ (algebraMap K₀ A ((d.hbar ^ d.r).coeff j)) +
          φ πA * φ ⟨(d.cs j : LaurentSeries K₀), hcs_mem⟩) - (d.hbar ^ d.r).coeff j) < _
        rw [hφ_c, hφ_pi, add_sub_cancel_left, Valuation.map_mul]
        calc vK z₁ * vK (φ ⟨(d.cs j : LaurentSeries K₀), hcs_mem⟩)
            ≤ vK z₁ * (((Units.mk0 (vK tK) htK0) ^ (-(C_ps : ℤ)) : ValGroup ΓK) : ΓK) :=
              mul_le_mul_of_nonneg_left hcs_v zero_le
          _ = (((Units.mk0 (vK tK) htK0) ^ (((p ^ K_max * N : ℕ) : ℤ) + -(C_ps : ℤ)) : ValGroup ΓK) : ΓK) := by
              rw [hvz₁_zpow, ← Units.val_mul, ← zpow_add]
          _ < (((Units.mk0 (vK tK) htK0) ^ ((d.r * d.M : ℕ) : ℤ) : ValGroup ΓK) : ΓK) :=
              hzpow_lt (by omega)
          _ = vK tK ^ (d.r * d.M) := (val_pow_tK_eq_zpow vK htK0 (d.r * d.M)).symm
      · have h1 : (hA_poly.map φ.toRingHom).coeff j = 0 := by
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt]; rw [h_spec_deg, ← d.h_deg]; omega
        have h2 : (d.hbar ^ d.r).coeff j = 0 := by
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt]; rw [← d.h_deg]; omega
        rw [h1, h2, sub_self, Valuation.map_zero]
        exact pow_pos (zero_lt_iff.mpr htK0) _
    exact caseA_perturbed_monic_no_root vK htK1 d.hbar (hA_poly.map φ.toRingHom) d.r d.M
      d.hbar_int d.M_bound h_spec_monic h_spec_deg hclose _ h_spec_root
  | caseB d =>
    obtain ⟨hEA_mem, hCA_mem, hQA_mem, ⟨hb_mem, hb_v⟩, hcs_bound, hk_le, havoid, hN_big⟩ := hW_memA
    let EA_poly := liftPolyToSubalg A d.E_poly hEA_mem
    let CA_poly := liftPolyToSubalg A d.C_poly hCA_mem
    let QA_poly := liftPolyToSubalg A d.Q_poly hQA_mem
    have hcomp_A : EA_poly.comp CA_poly = QA_poly * gA := by
      apply Polynomial.map_injective A.val.toRingHom Subtype.val_injective
      rw [Polynomial.map_comp, Polynomial.map_mul, liftPolyToSubalg_map_val,
        liftPolyToSubalg_map_val, liftPolyToSubalg_map_val, liftPolyToSubalg_map_val,
        ← Polynomial.map_comp, ← Polynomial.map_mul, d.comp_eq]
    have hE_spec_root : (EA_poly.map φ.toRingHom).eval ((CA_poly.map φ.toRingHom).eval x₁) = 0 := by
      rw [← Polynomial.eval_comp, ← Polynomial.map_comp, hcomp_A, Polynomial.map_mul,
        Polynomial.eval_mul, hgA_root, mul_zero]
    have hE_spec_monic : (EA_poly.map φ.toRingHom).Monic :=
      (liftPolyToSubalg_monic A d.E_poly hEA_mem d.E_monic).map φ.toRingHom
    have hE_spec_deg : (EA_poly.map φ.toRingHom).natDegree = p ^ d.k := by
      rw [(liftPolyToSubalg_monic A d.E_poly hEA_mem d.E_monic).natDegree_map φ.toRingHom,
        liftPolyToSubalg_natDegree, d.E_deg]
    have hmid_spec : ∀ s : ℕ, 1 ≤ s → s < p ^ d.k →
        vK ((EA_poly.map φ.toRingHom).coeff (p ^ d.k - s)) ≤
          vK z₁ * (((Units.mk0 (vK tK) htK0) ^ (-(C_ps : ℤ)) : ValGroup ΓK) : ΓK) := by
      intro s hs1 hsp
      obtain ⟨hcs_mem, hcs_v⟩ := hcs_bound s hs1 hsp
      have hcoeff_A : EA_poly.coeff (p ^ d.k - s) = πA * ⟨(d.cs s : LaurentSeries K₀), hcs_mem⟩ := by
        apply Subtype.ext; rw [liftPolyToSubalg_coeff, Subalgebra.coe_mul]; exact d.E_mid s hs1 hsp
      rw [Polynomial.coeff_map, hcoeff_A, map_mul]
      change vK (φ πA * φ ⟨(d.cs s : LaurentSeries K₀), hcs_mem⟩) ≤ _
      rw [hφ_pi, Valuation.map_mul]
      exact mul_le_mul_of_nonneg_left hcs_v zero_le
    have hconst_spec : vK ((EA_poly.map φ.toRingHom).coeff 0 - d.u₀ * z₁) ≤
        vK z₁ ^ 2 * (((Units.mk0 (vK tK) htK0) ^ (-(C_ps : ℤ)) : ValGroup ΓK) : ΓK) := by
      have hcoeff0_A : EA_poly.coeff 0 =
          algebraMap K₀ A d.u₀ * πA + πA ^ 2 * ⟨(d.b : LaurentSeries K₀), hb_mem⟩ := by
        apply Subtype.ext
        rw [liftPolyToSubalg_coeff, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul,
          Subalgebra.coe_pow, Subalgebra.coe_algebraMap, algebraMap_eq_hahnC_w11]
        exact d.E_const
      rw [Polynomial.coeff_map, hcoeff0_A, map_add, map_mul, map_mul, map_pow]
      change vK ((φ (algebraMap K₀ A d.u₀) * φ πA + φ πA ^ 2 * φ ⟨(d.b : LaurentSeries K₀), hb_mem⟩) - d.u₀ * z₁) ≤ _
      rw [hφ_c, hφ_pi, add_sub_cancel_left, Valuation.map_mul, Valuation.map_pow]
      exact mul_le_mul_of_nonneg_left hb_v zero_le
    exact caseB_eisenstein_no_root vK p htK0 htK1 hgen d.k_pos hk_le hR1 d.val_u0 hη1 havoid
      hN_big (EA_poly.map φ.toRingHom) hE_spec_monic hE_spec_deg hmid_spec hconst_spec _ hE_spec_root

/-- **Unconditional Simultaneous Nonlinear-Factor Killing & Observable Specialization:**
Given ANY finite list `fs` of nonzero bivariate curves over `K₀`, `κ ∈ K₀ˣ`, `n > 0` (`p ∤ n`,
divisible by all prime-to-`p` `1 ≤ d ≤ f.natDegree`), ANY extra elements `extraElts : List F`,
ANY nonzero observables `extraObs ⊆ extraElts`, and ANY `δ₀ ≠ 0`, `Nmin : ℕ`:
there exist `z₁ ∈ K₀ˣ` (`vK z₁ < vK δ₀`, `vK z₁ ≤ vK tK ^ Nmin`), a finitely generated subalgebra
`A = K₀[πL, L_all] ⊆ LaurentSeries K₀` containing `extraElts`, and a `K₀`-algebra specialization
`φ : A →ₐ[K₀] K₀` sending `πL ↦ z₁`, matching `vK (φ c) = vK c.lc * vK z₁ ^ c.order` on every
`c ∈ extraObs`, such that **EVERY `K₀`-root `x₁` of `f(κ * z₁^n, X) = 0` (`f ∈ fs`) is `φ(α)` for
an actual formal algebraic Laurent-series root `α ∈ F` of `f(κ * Z^n, X) = 0`**! -/
theorem simultaneous_specialize_kill_nonlinear_factors
    (vK : Valuation K₀ ΓK) [HenselianLocalRing (ValRing vK)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ m : ValGroup ΓK))
    (hres : ∀ x : K₀, vK x ≤ 1 → ∃ c : ZMod p, vK (x - liftZMod K₀ p c) < 1)
    (hcomp : IsTComplete vK tK)
    (fs : List (Polynomial (Polynomial K₀))) (hfs_ne : ∀ f ∈ fs, f ≠ 0)
    (κ : K₀) (hκ : κ ≠ 0)
    (n : ℕ) (hn_pos : 0 < n) (hn_ndvd : ¬ p ∣ n)
    (hn_div : ∀ f ∈ fs, ∀ d : ℕ, 1 ≤ d → d ≤ f.natDegree → ¬ p ∣ d → d ∣ n)
    (extraElts extraObs : List (laurentRelAlg K₀))
    (hextraObs : ∀ c ∈ extraObs, c ∈ extraElts ∧ (c : LaurentSeries K₀) ≠ 0)
    (δ₀ : K₀) (hδ₀ : δ₀ ≠ 0) (Nmin : ℕ) :
    ∃ (z₁ : K₀) (L_all : List (laurentRelAlg K₀)),
      z₁ ≠ 0 ∧ vK z₁ < vK δ₀ ∧ vK z₁ ≤ vK tK ^ Nmin ∧
      (∀ c ∈ extraElts, c ∈ L_all) ∧
      let πL := laurentPi K₀
      let A := Algebra.adjoin K₀ (Set.range (Fin.cons πL
        (fun i : Fin L_all.length => (L_all.get i : LaurentSeries K₀))))
      ∃ φ : A →ₐ[K₀] K₀,
        φ ⟨πL, Algebra.subset_adjoin ⟨0, rfl⟩⟩ = z₁ ∧
        (∀ (c : laurentRelAlg K₀) (_ : c ∈ extraObs) (hcA : (c : LaurentSeries K₀) ∈ A),
          vK (φ ⟨(c : LaurentSeries K₀), hcA⟩) =
            vK (c : LaurentSeries K₀).leadingCoeff * vK z₁ ^ (c : LaurentSeries K₀).order) ∧
        (∀ f ∈ fs, ∀ x₁ : K₀, bivarAlgEvalHom (RingHom.id K₀) (κ * z₁ ^ n) x₁ f = 0 →
          ∃ (α : laurentRelAlg K₀) (hαA : (α : LaurentSeries K₀) ∈ A),
            (f.map (Polynomial.eval₂RingHom (algebraMap K₀ (laurentRelAlg K₀))
              (algebraMap K₀ (laurentRelAlg K₀) κ * (laurentPiF K₀) ^ n))).eval α = 0 ∧
            φ ⟨(α : LaurentSeries K₀), hαA⟩ = x₁) := by
  classical
  let F := laurentRelAlg K₀
  let πL := laurentPi K₀
  let πF := laurentPiF K₀
  let subF : Polynomial K₀ →+* F :=
    Polynomial.eval₂RingHom (algebraMap K₀ F) (algebraMap K₀ F κ * πF ^ n)
  have hsubF_inj : Function.Injective subF := eval₂_kappa_piF_pow_injective hκ hn_pos
  have hCaseAB : HasCaseABDichotomy vK p := F_irred_factor_caseA_or_caseB vK p
  have hfac_exists : ∀ f ∈ fs,
      ∃ gs_f : List (Polynomial F),
        (∀ g ∈ gs_f, g.Monic ∧ Irreducible g ∧ 1 ≤ g.natDegree ∧ g ∣ f.map subF) ∧
        f.map subF = Polynomial.C (f.map subF).leadingCoeff * gs_f.prod := by
    intro f hf
    have hf_sub_ne : f.map subF ≠ 0 := fun h0 =>
      hfs_ne f hf (Polynomial.map_injective subF hsubF_inj (h0.trans (Polynomial.map_zero subF).symm))
    obtain ⟨gs_f, hgs_prop, hprod⟩ := exists_monic_irreducible_factors_poly (f.map subF) hf_sub_ne
    refine ⟨gs_f, fun g hg => ?_, hprod⟩
    obtain ⟨hg_mon, hg_irr⟩ := hgs_prop g hg
    have hg_dvd : g ∣ f.map subF := by rw [hprod]; exact dvd_mul_of_dvd_right (List.dvd_prod hg) _
    have hg_pos : 1 ≤ g.natDegree := by
      by_contra h0
      exact hg_irr.not_isUnit (Polynomial.eq_one_of_monic_natDegree_zero hg_mon (by omega) ▸ isUnit_one)
    exact ⟨hg_mon, hg_irr, hg_pos, hg_dvd⟩
  choose gsOf hgsOf_prop hgsOf_eq using hfac_exists
  let allFactors : List (Polynomial F) :=
    (List.finRange fs.length).flatMap (fun i => gsOf (fs.get i) (List.get_mem fs i))
  let nonlinFactors : List (Polynomial F) := allFactors.filter (fun g => decide (2 ≤ g.natDegree))
  have hWitness : ∀ idx : Fin nonlinFactors.length,
      Nonempty (FactorWitness vK p htK0 (nonlinFactors.get idx)) := by
    intro idx
    have hmem_f := List.mem_filter.mp (List.get_mem nonlinFactors idx)
    have hdeg2 : 2 ≤ (nonlinFactors.get idx).natDegree := of_decide_eq_true hmem_f.2
    obtain ⟨fi, _, hg_fi⟩ := List.mem_flatMap.mp hmem_f.1
    obtain ⟨hg_mon, hg_irr, _, hg_dvd⟩ := hgsOf_prop (fs.get fi) (List.get_mem fs fi) _ hg_fi
    rcases hCaseAB κ hκ n hn_pos hn_ndvd (fs.get fi) (hfs_ne _ (List.get_mem fs fi))
        (hn_div _ (List.get_mem fs fi)) _ hg_mon hg_irr hdeg2 hg_dvd with hA | hB
    · obtain ⟨hbar, r, h, C_poly, Q_poly, hmon, hdeg2', hint, hnoroot, hr1, hhmon, hhdeg, hcoeff, hcomp_eq⟩ := hA
      obtain ⟨M, hM⟩ := caseA_rootFree_uniform_val_bound vK p htK0 htK1 hgen hres hcomp hbar hint
        (fun x _ => hnoroot x)
      choose cs hcs_ps hcs_eq using hcoeff
      exact ⟨FactorWitness.caseA ⟨hbar, r, M, h, C_poly, Q_poly, cs, hmon, hdeg2', hint, hM,
        hr1, hhmon, hhdeg, hcs_ps, hcs_eq, hcomp_eq⟩⟩
    · obtain ⟨k, u₀, E_poly, C_poly, Q_poly, hk1, hpk_le, hu0_ne, hEmon, hEdeg, hmid, hb, hcomp_eq⟩ := hB
      obtain ⟨m₀, hm₀⟩ := hgen u₀ hu0_ne
      obtain ⟨b, hb_ps, hb_eq⟩ := hb
      let cs : ℕ → F := fun s =>
        if hs : 1 ≤ s ∧ s < p ^ k then Classical.choose (hmid s hs.1 hs.2) else 0
      refine ⟨FactorWitness.caseB ⟨k, u₀, m₀, E_poly, C_poly, Q_poly, cs, b, hk1, hpk_le, hu0_ne,
        hm₀, hEmon, hEdeg, fun s hs1 hsp => ?_, fun s hs1 hsp => ?_, hb_ps, hb_eq, hcomp_eq⟩⟩
      · simp only [cs, hs1, hsp, and_self, ↓reduceDIte]; exact (Classical.choose_spec (hmid s hs1 hsp)).1
      · simp only [cs, hs1, hsp, and_self, ↓reduceDIte]; exact (Classical.choose_spec (hmid s hs1 hsp)).2
  let W (idx : Fin nonlinFactors.length) : FactorWitness vK p htK0 (nonlinFactors.get idx) :=
    Classical.choice (hWitness idx)
  let leadList : List F := (List.finRange fs.length).map (fun i => ((fs.get i).map subF).leadingCoeff)
  let allFactorCoeffs : List F := allFactors.flatMap polyCoeffList
  let linRoots : List F := allFactors.map (fun g => -(g.coeff 0))
  let factorElts (idx : Fin nonlinFactors.length) : List F :=
    match W idx with
    | .caseA d =>
      polyCoeffList d.h ++ polyCoeffList d.C_poly ++ polyCoeffList d.Q_poly ++
        (List.range (d.h.natDegree + 1)).map d.cs
    | .caseB d =>
      polyCoeffList d.E_poly ++ polyCoeffList d.C_poly ++ polyCoeffList d.Q_poly ++
        (d.b :: (List.range (p ^ d.k)).map d.cs)
  let psRemList (idx : Fin nonlinFactors.length) : List F :=
    match W idx with
    | .caseA d => (List.range (d.h.natDegree + 1)).map d.cs
    | .caseB d => d.b :: ((List.range (p ^ d.k)).filter (fun s => decide (1 ≤ s))).map d.cs
  let L_all : List F := extraElts ++ leadList ++ allFactorCoeffs ++ linRoots ++
    (List.finRange nonlinFactors.length).flatMap factorElts
  let L_ps : List F := (List.finRange nonlinFactors.length).flatMap psRemList
  have hL_ps_sub : ∀ c ∈ L_ps, c ∈ L_all := by
    intro c hc
    obtain ⟨idx, hidx, hc_idx⟩ := List.mem_flatMap.mp hc
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨idx, hidx, ?_⟩)
    cases hW : W idx with
    | caseA d =>
      simp only [psRemList, factorElts, hW] at hc_idx ⊢
      exact List.mem_append_right _ hc_idx
    | caseB d =>
      simp only [psRemList, factorElts, hW] at hc_idx ⊢
      refine List.mem_append_right _ ?_
      rcases List.mem_cons.mp hc_idx with rfl | hmap
      · exact List.mem_cons_self
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hmap
        exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_of_mem_filter hs))
  have hL_ps_isPS : ∀ c ∈ L_ps, IsPowerSeries (c : LaurentSeries K₀) := by
    intro c hc
    obtain ⟨idx, _, hc_idx⟩ := List.mem_flatMap.mp hc
    cases hW : W idx with
    | caseA d =>
      simp only [psRemList, hW] at hc_idx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc_idx
      exact d.cs_ps j
    | caseB d =>
      simp only [psRemList, hW] at hc_idx
      rcases List.mem_cons.mp hc_idx with rfl | hmap
      · exact d.b_ps
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hmap
        have hs' := List.mem_filter.mp hs
        exact d.cs_ps s (of_decide_eq_true hs'.2) (List.mem_range.mp hs'.1)
  have hextra_sub : ∀ c ∈ extraElts, c ∈ L_all := fun c hc =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hc)))
  let xVec : Fin L_all.length → LaurentSeries K₀ := fun i => (L_all.get i : LaurentSeries K₀)
  have hxVec_int : ∀ i : Fin L_all.length, IsIntegral (laurentE0 K₀) (xVec i) := fun i => (L_all.get i).2
  let A : Subalgebra K₀ (LaurentSeries K₀) := Algebra.adjoin K₀ (Set.range (Fin.cons πL xVec))
  have hmemA_of_Lall : ∀ a ∈ L_all, (a : LaurentSeries K₀) ∈ A := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
    exact Algebra.subset_adjoin ⟨i.succ, rfl⟩
  have hmemA_poly : ∀ (P : Polynomial F), (∀ c ∈ polyCoeffList P, c ∈ L_all) →
      ∀ j, (P.coeff j : LaurentSeries K₀) ∈ A := by
    intro P hP j
    by_cases hj : j ≤ P.natDegree
    · exact hmemA_of_Lall (P.coeff j) (hP (P.coeff j) (mem_polyCoeffList_of_le P hj))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; exact A.zero_mem
  let πA : A := ⟨πL, Algebra.subset_adjoin ⟨0, rfl⟩⟩
  let L_obs_F : List F := (extraObs ++ leadList ++ L_ps).filter (fun c => decide (c ≠ 0))
  have hL_obs_mem : ∀ c ∈ L_obs_F, c ∈ L_all ∧ (c : LaurentSeries K₀) ≠ 0 := by
    intro c hc
    have hc' := List.mem_filter.mp hc
    have hc_ne : c ≠ 0 := of_decide_eq_true hc'.2
    refine ⟨?_, fun h0 => hc_ne (Subtype.ext h0)⟩
    rcases List.mem_append.mp hc'.1 with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact hextra_sub c (hextraObs c h1).1
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h2)))
    · exact hL_ps_sub c h3
  let obsA : List A :=
    (List.finRange L_obs_F.length).map (fun i =>
      ⟨(L_obs_F.get i : LaurentSeries K₀), hmemA_of_Lall _ (hL_obs_mem _ (List.get_mem L_obs_F i)).1⟩)
  have hobsA_ne : ∀ a ∈ obsA, (a : LaurentSeries K₀) ≠ 0 := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact (hL_obs_mem _ (List.get_mem L_obs_F i)).2
  obtain ⟨δ_spec, hδ_spec_ne, _, hSpecHom⟩ :=
    simultaneous_subalgebra_specialize_hom vK p xVec hxVec_int obsA hobsA_ne
  let caseBUnit (idx : Fin nonlinFactors.length) : List K₀ :=
    match W idx with | .caseA _ => [] | .caseB d => [-(d.u₀ * tK ^ (-d.m₀))]
  let vsB : List K₀ := (List.finRange nonlinFactors.length).flatMap caseBUnit
  have hvsB_unit : ∀ u ∈ vsB, vK u = 1 := by
    intro u hu
    obtain ⟨idx, _, hu_idx⟩ := List.mem_flatMap.mp hu
    cases hW : W idx with
    | caseA d => simp only [caseBUnit, hW] at hu_idx; simp at hu_idx
    | caseB d =>
      simp only [caseBUnit, hW, List.mem_singleton] at hu_idx
      subst hu_idx
      rw [Valuation.map_neg, Valuation.map_mul, d.val_u0, map_zpow₀ vK]
      have hz : vK tK ^ (-d.m₀) = (((Units.mk0 (vK tK) htK0) ^ (-d.m₀) : ValGroup ΓK) : ΓK) :=
        (Units.val_zpow_eq_zpow_val (Units.mk0 (vK tK) htK0) (-d.m₀)).symm
      rw [hz, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
  obtain ⟨R, η, hR1, hη1, hη_avoid⟩ :=
    exists_unit_avoiding_pth_powers_mod_tpow vK p htK0 htK1 hgen hres vsB hvsB_unit
  have hzpow_lt : ∀ {a b : ℤ}, a < b →
      (((Units.mk0 (vK tK) htK0) ^ b : ValGroup ΓK) : ΓK) <
      (((Units.mk0 (vK tK) htK0) ^ a : ValGroup ΓK) : ΓK) := fun hab =>
    zpow_val_lt_w11 vK htK0 htK1 hab
  have hC_ps_exists : ∃ C_ps : ℕ, ∀ c ∈ L_ps, c ≠ 0 →
      vK (c : LaurentSeries K₀).leadingCoeff ≤
        (((Units.mk0 (vK tK) htK0) ^ (-(C_ps : ℤ)) : ValGroup ΓK) : ΓK) := by
    have hfin : ∀ l : List F, ∃ C : ℕ, ∀ c ∈ l, c ≠ 0 →
        vK (c : LaurentSeries K₀).leadingCoeff ≤
          (((Units.mk0 (vK tK) htK0) ^ (-(C : ℤ)) : ValGroup ΓK) : ΓK) := by
      intro l
      induction l with
      | nil => exact ⟨0, by simp⟩
      | cons a tail ih =>
        obtain ⟨Ct, hCt⟩ := ih
        by_cases ha0 : a = 0
        · refine ⟨Ct, fun c hc hc0 => ?_⟩
          rcases List.mem_cons.mp hc with rfl | hct
          · exact absurd ha0 hc0
          · exact hCt c hct hc0
        · have haL : (a : LaurentSeries K₀) ≠ 0 := fun h0 => ha0 (Subtype.ext h0)
          obtain ⟨ma, hma⟩ := hgen _ (HahnSeries.leadingCoeff_ne_zero.mpr haL)
          refine ⟨max Ct ma.natAbs, fun c hc hc0 => ?_⟩
          rcases List.mem_cons.mp hc with rfl | hct
          · rw [hma]
            exact zpow_val_le_w11 vK htK0 htK1 (by omega)
          · exact (hCt c hct hc0).trans (zpow_val_le_w11 vK htK0 htK1 (by omega))
    exact hfin L_ps
  obtain ⟨C_ps, hC_ps⟩ := hC_ps_exists
  let factorRM (idx : Fin nonlinFactors.length) : ℕ :=
    match W idx with | .caseA d => d.r * d.M | .caseB _ => 0
  let factorK (idx : Fin nonlinFactors.length) : ℕ :=
    match W idx with | .caseA _ => 0 | .caseB d => d.k
  let factorAbsM0 (idx : Fin nonlinFactors.length) : ℕ :=
    match W idx with | .caseA _ => 0 | .caseB d => d.m₀.natAbs
  let maxRM : ℕ := (Finset.univ : Finset (Fin nonlinFactors.length)).sup factorRM
  let K_max : ℕ := (Finset.univ : Finset (Fin nonlinFactors.length)).sup factorK
  let maxAbsM0 : ℕ := (Finset.univ : Finset (Fin nonlinFactors.length)).sup factorAbsM0
  obtain ⟨m_spec, hm_spec⟩ := hgen δ_spec hδ_spec_ne
  obtain ⟨m_loc, hm_loc⟩ := hgen δ₀ hδ₀
  let N : ℕ := C_ps + R + maxAbsM0 + maxRM + m_spec.natAbs + m_loc.natAbs + Nmin + 5
  let z₁ : K₀ := tK ^ (p ^ K_max * N) * η
  have htK_ne : tK ≠ 0 := (Valuation.ne_zero_iff vK).mp htK0
  have hη_ne : η ≠ 0 := (Valuation.ne_zero_iff vK).mp (by rw [hη1]; exact one_ne_zero)
  have hz₁_ne : z₁ ≠ 0 := mul_ne_zero (pow_ne_zero _ htK_ne) hη_ne
  have hvz₁ : vK z₁ = vK tK ^ (p ^ K_max * N) := by
    dsimp only [z₁]; rw [Valuation.map_mul, hη1, mul_one, Valuation.map_pow]
  have hN_le_Mz : N ≤ p ^ K_max * N := Nat.le_mul_of_pos_left N (Nat.one_le_pow K_max p hp.out.pos)
  have hvz₁_zpow : vK z₁ = (((Units.mk0 (vK tK) htK0) ^ ((p ^ K_max * N : ℕ) : ℤ) : ValGroup ΓK) : ΓK) := by
    rw [hvz₁, val_pow_tK_eq_zpow vK htK0]
  have hvz₁_lt_spec : vK z₁ < vK δ_spec := by rw [hvz₁_zpow, hm_spec]; exact hzpow_lt (by omega)
  have hvz₁_lt_loc : vK z₁ < vK δ₀ := by rw [hvz₁_zpow, hm_loc]; exact hzpow_lt (by omega)
  have hvz₁_le_Nmin : vK z₁ ≤ vK tK ^ Nmin := by
    rw [hvz₁_zpow, val_pow_tK_eq_zpow vK htK0]
    exact zpow_val_le_w11 vK htK0 htK1 (by omega)
  have hvz₁_le1 : vK z₁ ≤ 1 := by rw [hvz₁]; exact pow_le_one' htK1.le _
  obtain ⟨φ_raw, hφ_pi_raw, hφ_obs_raw⟩ := hSpecHom z₁ hz₁_ne hvz₁_lt_spec
  let φ : A →ₐ[K₀] K₀ := φ_raw
  have hφ_pi : φ πA = z₁ := hφ_pi_raw
  have hφ_obs : ∀ a ∈ obsA, vK (φ a) = vK (a : LaurentSeries K₀).leadingCoeff * vK z₁ ^ (a : LaurentSeries K₀).order :=
    hφ_obs_raw
  have hφ_c : ∀ c : K₀, φ (algebraMap K₀ A c) = c := fun c => φ.commutes c
  have hφ_ps_bound : ∀ c (hc : c ∈ L_ps),
      vK (φ ⟨(c : LaurentSeries K₀), hmemA_of_Lall c (hL_ps_sub c hc)⟩) ≤
        (((Units.mk0 (vK tK) htK0) ^ (-(C_ps : ℤ)) : ValGroup ΓK) : ΓK) := by
    intro c hc
    by_cases hc0 : c = 0
    · have h0 : (⟨(c : LaurentSeries K₀), hmemA_of_Lall c (hL_ps_sub c hc)⟩ : A) = 0 :=
        Subtype.ext (by simp [hc0])
      rw [h0, map_zero, Valuation.map_zero]; exact zero_le
    · have hmem_obsF : c ∈ L_obs_F := List.mem_filter.mpr ⟨List.mem_append_right _ hc, decide_eq_true hc0⟩
      obtain ⟨i, hi_eq⟩ := List.mem_iff_get.mp hmem_obsF
      have hmem_obsA : (⟨(c : LaurentSeries K₀), hmemA_of_Lall c (hL_ps_sub c hc)⟩ : A) ∈ obsA := by
        refine List.mem_map.mpr ⟨i, List.mem_finRange i, ?_⟩
        apply Subtype.ext; dsimp only; rw [hi_eq]
      have hval := hφ_obs _ hmem_obsA
      dsimp only at hval
      rw [hval]
      have hord_nonneg : 0 ≤ (c : LaurentSeries K₀).order := by
        have hcL_ne : (c : LaurentSeries K₀) ≠ 0 := fun h0 => hc0 (Subtype.ext h0)
        by_contra hneg
        push Not at hneg
        exact hcL_ne (HahnSeries.coeff_order_eq_zero.mp (hL_ps_isPS c hc _ hneg))
      have hz_pow_le1 : vK z₁ ^ (c : LaurentSeries K₀).order ≤ 1 := by
        lift (c : LaurentSeries K₀).order to ℕ using hord_nonneg with k hk
        rw [zpow_natCast]; exact pow_le_one' hvz₁_le1 k
      calc vK (c : LaurentSeries K₀).leadingCoeff * vK z₁ ^ (c : LaurentSeries K₀).order
          ≤ vK (c : LaurentSeries K₀).leadingCoeff * 1 := mul_le_mul_of_nonneg_left hz_pow_le1 zero_le
        _ = vK (c : LaurentSeries K₀).leadingCoeff := mul_one _
        _ ≤ (((Units.mk0 (vK tK) htK0) ^ (-(C_ps : ℤ)) : ValGroup ΓK) : ΓK) := hC_ps c hc hc0
  refine ⟨z₁, L_all, hz₁_ne, hvz₁_lt_loc, hvz₁_le_Nmin, hextra_sub, φ, hφ_pi, ?_, ?_⟩
  · intro c hc hcA
    have hc0 : c ≠ 0 := fun h0 => (hextraObs c hc).2 (by simp [h0])
    have hmem_obsF : c ∈ L_obs_F := List.mem_filter.mpr
      ⟨List.mem_append_left _ (List.mem_append_left _ hc), decide_eq_true hc0⟩
    obtain ⟨i, hi_eq⟩ := List.mem_iff_get.mp hmem_obsF
    have hmem_obsA : (⟨(c : LaurentSeries K₀), hcA⟩ : A) ∈ obsA := by
      refine List.mem_map.mpr ⟨i, List.mem_finRange i, ?_⟩
      apply Subtype.ext; dsimp only; rw [hi_eq]
    exact hφ_obs _ hmem_obsA
  · intro f hf_mem x₁ hf_root
    obtain ⟨fi, hfi_eq⟩ := List.mem_iff_get.mp hf_mem
    have hlead_mem_list : (f.map subF).leadingCoeff ∈ leadList :=
      List.mem_map.mpr ⟨fi, List.mem_finRange fi, by rw [hfi_eq]⟩
    have hlead_mem : (f.map subF).leadingCoeff ∈ L_all :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hlead_mem_list)))
    have hlead_ne : (f.map subF).leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr fun h0 =>
        hfs_ne f hf_mem (Polynomial.map_injective subF hsubF_inj (h0.trans (Polynomial.map_zero subF).symm))
    have hφ_lead_ne : φ ⟨((f.map subF).leadingCoeff : LaurentSeries K₀), hmemA_of_Lall _ hlead_mem⟩ ≠ 0 := by
      have hmem_obsF : (f.map subF).leadingCoeff ∈ L_obs_F := List.mem_filter.mpr
        ⟨List.mem_append_left _ (List.mem_append_right _ hlead_mem_list), decide_eq_true hlead_ne⟩
      obtain ⟨j, hj_eq⟩ := List.mem_iff_get.mp hmem_obsF
      have hmem_obsA : (⟨((f.map subF).leadingCoeff : LaurentSeries K₀), hmemA_of_Lall _ hlead_mem⟩ : A) ∈ obsA := by
        refine List.mem_map.mpr ⟨j, List.mem_finRange j, ?_⟩
        apply Subtype.ext; dsimp only; rw [hj_eq]
      have hval := hφ_obs _ hmem_obsA
      dsimp only at hval
      intro h0
      rw [h0, Valuation.map_zero] at hval
      have hL_ne : ((f.map subF).leadingCoeff : LaurentSeries K₀) ≠ 0 := fun h => hlead_ne (Subtype.ext h)
      exact mul_ne_zero ((Valuation.ne_zero_iff vK).mpr (HahnSeries.leadingCoeff_ne_zero.mpr hL_ne))
        (zpow_ne_zero _ ((Valuation.ne_zero_iff vK).mpr hz₁_ne)) hval.symm
    let subA : Polynomial K₀ →+* A :=
      Polynomial.eval₂RingHom (algebraMap K₀ A) (algebraMap K₀ A κ * πA ^ n)
    have hsubA_val : ∀ q : Polynomial K₀, ((subA q : A) : LaurentSeries K₀) = (subF q : LaurentSeries K₀) := by
      intro q; dsimp only [subA, subF]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.coe_eval₂RingHom]
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        simp only [Polynomial.eval₂_add, Subalgebra.coe_add, IntermediateField.coe_add, ih₁, ih₂]
      | monomial k c =>
        simp only [Polynomial.eval₂_monomial, Subalgebra.coe_mul, Subalgebra.coe_pow,
          IntermediateField.coe_mul, IntermediateField.coe_pow]; rfl
    have hgs_mem_all : ∀ g ∈ gsOf f hf_mem, g ∈ allFactors := fun g hg => by
      refine List.mem_flatMap.mpr ⟨fi, List.mem_finRange fi, ?_⟩
      have hgs_eq : gsOf (fs.get fi) (List.get_mem fs fi) = gsOf f hf_mem := by congr 1
      rw [hgs_eq]; exact hg
    have hgs_coeffs : ∀ g ∈ gsOf f hf_mem, ∀ j, (g.coeff j : LaurentSeries K₀) ∈ A := by
      intro g hg
      apply hmemA_poly g
      intro c hc
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨g, hgs_mem_all g hg, hc⟩)))
    let gsA : List (Polynomial A) :=
      (List.finRange (gsOf f hf_mem).length).map (fun j =>
        liftPolyToSubalg A ((gsOf f hf_mem).get j) (hgs_coeffs _ (List.get_mem _ j)))
    have hprod_A : f.map subA =
        Polynomial.C ⟨((f.map subF).leadingCoeff : LaurentSeries K₀), hmemA_of_Lall _ hlead_mem⟩ * gsA.prod := by
      apply Polynomial.map_injective A.val.toRingHom Subtype.val_injective
      rw [Polynomial.map_map, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_list_prod]
      have hL1 : A.val.toRingHom.comp subA = F.val.toRingHom.comp subF := RingHom.ext fun q => hsubA_val q
      have hL2 : gsA.map (Polynomial.map A.val.toRingHom) =
          (gsOf f hf_mem).map (Polynomial.map F.val.toRingHom) := by
        dsimp only [gsA]; rw [List.map_map]
        apply List.ext_getElem
        · simp
        · intro i hi₁ hi₂
          simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply]
          exact liftPolyToSubalg_map_val A ((gsOf f hf_mem).get ⟨i, by simpa using hi₂⟩) _
      rw [hL1, ← Polynomial.map_map, hL2, ← Polynomial.map_list_prod]
      have heq := congrArg (Polynomial.map F.val.toRingHom) (hgsOf_eq f hf_mem)
      rw [Polynomial.map_mul, Polynomial.map_C] at heq
      exact heq
    have hcomp_φ : φ.toRingHom.comp subA = Polynomial.eval₂RingHom (RingHom.id K₀) (κ * z₁ ^ n) := by
      apply Polynomial.ringHom_ext'
      · ext c
        simp only [RingHom.comp_apply, subA, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hφ_c, RingHom.id_apply]
      · simp only [RingHom.comp_apply, subA, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, hφ_c, hφ_pi]
    have hfA_eval : ((f.map subA).map φ.toRingHom).eval x₁ = 0 := by
      rw [Polynomial.map_map, hcomp_φ, ← Polynomial.eval₂_eq_eval_map]; exact hf_root
    rw [hprod_A, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C] at hfA_eval
    have hgs_prod_0 : (gsA.map (Polynomial.map φ.toRingHom)).prod.eval x₁ = 0 := by
      rw [← Polynomial.map_list_prod]
      exact (mul_eq_zero.mp hfA_eval).resolve_left hφ_lead_ne
    have hex_gA : ∃ gA ∈ gsA, (gA.map φ.toRingHom).eval x₁ = 0 := by
      have hlist : ∀ l : List (Polynomial K₀), l.prod.eval x₁ = 0 → ∃ q ∈ l, q.eval x₁ = 0 := by
        intro l; induction l with
        | nil => simp
        | cons a t ih =>
          rw [List.prod_cons, Polynomial.eval_mul]; intro h0
          rcases mul_eq_zero.mp h0 with ha | ht
          · exact ⟨a, List.mem_cons_self, ha⟩
          · obtain ⟨q, hq, hq0⟩ := ih ht; exact ⟨q, List.mem_cons_of_mem a hq, hq0⟩
      obtain ⟨q, hq, hq0⟩ := hlist _ hgs_prod_0
      obtain ⟨gA, hgA, rfl⟩ := List.mem_map.mp hq
      exact ⟨gA, hgA, hq0⟩
    obtain ⟨gA, hgA_mem, hgA_root⟩ := hex_gA
    obtain ⟨gj, _, hgA_eq⟩ := List.mem_map.mp hgA_mem
    let g : Polynomial F := (gsOf f hf_mem).get gj
    have hg_mem_gs : g ∈ gsOf f hf_mem := List.get_mem _ gj
    obtain ⟨hg_mon, _, hg_pos, hg_dvd⟩ := hgsOf_prop f hf_mem g hg_mem_gs
    by_cases hg_ge2 : 2 ≤ g.natDegree
    · exfalso
      have hg_nonlin : g ∈ nonlinFactors :=
        List.mem_filter.mpr ⟨hgs_mem_all g hg_mem_gs, decide_eq_true hg_ge2⟩
      obtain ⟨idx, hidx_eq⟩ := List.mem_iff_get.mp hg_nonlin
      have hfactor_sub : ∀ c ∈ factorElts idx, c ∈ L_all := fun c hc =>
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨idx, List.mem_finRange idx, hc⟩)
      have hgA_root' : ((liftPolyToSubalg A (nonlinFactors.get idx)
          (fun j => hidx_eq.symm ▸ hgs_coeffs g hg_mem_gs j)).map φ.toRingHom).eval x₁ = 0 := by
        have hEq : liftPolyToSubalg A (nonlinFactors.get idx)
            (fun j => hidx_eq.symm ▸ hgs_coeffs g hg_mem_gs j) = gA := by
          rw [← hgA_eq]; congr 1
        rwa [hEq]
      refine kill_factor_witness_at_spec_w11 vK p htK0 htK1 hgen πA.2
        φ (C_ps := C_ps) hR1 hη1 hφ_pi (fun j => hidx_eq.symm ▸ hgs_coeffs g hg_mem_gs j) (W idx) ?_ x₁ hgA_root'
      cases hW : W idx with
      | caseA d =>
        have hElts : factorElts idx = polyCoeffList d.h ++ polyCoeffList d.C_poly ++
            polyCoeffList d.Q_poly ++ (List.range (d.h.natDegree + 1)).map d.cs := by
          dsimp only [factorElts]; rw [hW]
        have hrM_le : d.r * d.M ≤ maxRM := by
          have h1 := Finset.le_sup (f := factorRM) (Finset.mem_univ idx)
          dsimp only [factorRM] at h1; rw [hW] at h1; exact h1
        refine ⟨hmemA_poly d.h fun c hc => hfactor_sub c (by rw [hElts]; simp [hc]),
          hmemA_poly d.C_poly fun c hc => hfactor_sub c (by rw [hElts]; simp [hc]),
          hmemA_poly d.Q_poly fun c hc => hfactor_sub c (by rw [hElts]; simp [hc]),
          fun j hj => ?_, by omega⟩
        have hcs_ps : d.cs j ∈ L_ps := List.mem_flatMap.mpr ⟨idx, List.mem_finRange idx, by
          dsimp only [psRemList]; rw [hW]
          exact List.mem_map.mpr ⟨j, List.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩⟩
        exact ⟨hmemA_of_Lall _ (hL_ps_sub _ hcs_ps), hφ_ps_bound _ hcs_ps⟩
      | caseB d =>
        have hElts : factorElts idx = polyCoeffList d.E_poly ++ polyCoeffList d.C_poly ++
            polyCoeffList d.Q_poly ++ (d.b :: (List.range (p ^ d.k)).map d.cs) := by
          dsimp only [factorElts]; rw [hW]
        have hk_le : d.k ≤ K_max := by
          have h1 := Finset.le_sup (f := factorK) (Finset.mem_univ idx)
          dsimp only [factorK] at h1; rw [hW] at h1; exact h1
        have hm0_le : d.m₀.natAbs ≤ maxAbsM0 := by
          have h1 := Finset.le_sup (f := factorAbsM0) (Finset.mem_univ idx)
          dsimp only [factorAbsM0] at h1; rw [hW] at h1; exact h1
        have hb_ps : d.b ∈ L_ps := List.mem_flatMap.mpr ⟨idx, List.mem_finRange idx, by
          dsimp only [psRemList]; rw [hW]; exact List.mem_cons_self⟩
        refine ⟨hmemA_poly d.E_poly fun c hc => hfactor_sub c (by rw [hElts]; simp [hc]),
          hmemA_poly d.C_poly fun c hc => hfactor_sub c (by rw [hElts]; simp [hc]),
          hmemA_poly d.Q_poly fun c hc => hfactor_sub c (by rw [hElts]; simp [hc]),
          ⟨hmemA_of_Lall _ (hL_ps_sub _ hb_ps), hφ_ps_bound _ hb_ps⟩,
          fun s hs1 hsp => ?_, hk_le, fun x hx1 => ?_, by omega⟩
        · have hcs_ps : d.cs s ∈ L_ps := List.mem_flatMap.mpr ⟨idx, List.mem_finRange idx, by
            dsimp only [psRemList]; rw [hW]
            refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨s, ?_, rfl⟩)
            exact List.mem_filter.mpr ⟨List.mem_range.mpr hsp, decide_eq_true hs1⟩⟩
          exact ⟨hmemA_of_Lall _ (hL_ps_sub _ hcs_ps), hφ_ps_bound _ hcs_ps⟩
        · have hu_mem : -(d.u₀ * tK ^ (-d.m₀)) ∈ vsB :=
            List.mem_flatMap.mpr ⟨idx, List.mem_finRange idx, by dsimp only [caseBUnit]; rw [hW]; simp⟩
          simpa [sub_neg_eq_add] using hη_avoid _ hu_mem x hx1
    · -- Linear factor: `g.natDegree = 1`, so `g = X - C α` with `α = -g.coeff 0`!
      have hd1 : g.natDegree = 1 := by omega
      let α : F := -(g.coeff 0)
      have hα_mem_L : α ∈ L_all :=
        List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨g, hgs_mem_all g hg_mem_gs, rfl⟩))
      have hαA : (α : LaurentSeries K₀) ∈ A := hmemA_of_Lall α hα_mem_L
      have hlin : g = Polynomial.X - Polynomial.C α := by
        ext j
        rcases j with _ | j
        · simp [α]
        · rcases j with _ | j
          · have hlc : g.coeff 1 = 1 := by rw [← hd1]; exact hg_mon
            simp [hlc]
          · rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C,
              ite_eq_right_iff.mpr (fun h => absurd h (by omega)),
              ite_eq_right_iff.mpr (fun h => absurd h (by omega)), sub_zero,
              Polynomial.coeff_eq_zero_of_natDegree_lt (show g.natDegree < j + 2 by omega)]
      have hα_root : (f.map subF).eval α = 0 := by
        obtain ⟨q, hq⟩ := hg_dvd
        rw [hq, Polynomial.eval_mul, hlin, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          sub_self, zero_mul]
      have hgA_lin : gA = Polynomial.X - Polynomial.C ⟨(α : LaurentSeries K₀), hαA⟩ := by
        apply Polynomial.map_injective A.val.toRingHom Subtype.val_injective
        have hmap_gA : gA.map A.val.toRingHom = g.map F.val.toRingHom := by
          rw [← hgA_eq]; exact liftPolyToSubalg_map_val A g _
        rw [hmap_gA, hlin, Polynomial.map_sub, Polynomial.map_X,
          Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; rfl
      rw [hgA_lin, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hgA_root
      exact ⟨α, hαA, hα_root, hgA_root.symm⟩

/-- Step 3 helper: lift a formal solution `(yL, α) ∈ F^2` satisfying `f(yL, α) = 0` and
`evalLex vK tK a yL α ψ` into `(Hs, vHs)` at `y₀`! -/
private theorem curve_val_disj_lift_to_Hs_w11
    {Hs : Type u} [Field Hs] {ΓHs : Type v} [LinearOrderedCommGroupWithZero ΓHs]
    (vK : Valuation K₀ ΓK) (vHs : Valuation Hs ΓHs) [HenselianLocalRing (ValRing vHs)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {tK : K₀} {tHs : Hs} (htHs0 : vHs tHs ≠ 0) (htHs_lt : Units.mk0 (vHs tHs) htHs0 < 1)
    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    (σ : K₀ →+* Hs) (hσt : σ tK = tHs)
    (hσO : ∀ a : K₀, vHs (σ a) ≤ 1 ↔ vK a ≤ 1)
    (htriv : ∀ c : K₀, c ≠ 0 → stdCoarsen vHs htHs0 htHs_lt hγ_max (σ c) = 1)
    {r : ℕ} (a : Fin r → K₀)
    {z : Hs}
    (hz0 : stdCoarsen vHs htHs0 htHs_lt hγ_max z ≠ 0)
    (hz1 : stdCoarsen vHs htHs0 htHs_lt hγ_max z < 1)
    (yL α : laurentRelAlg K₀) (y₀ : Hs)
    (f : Polynomial (Polynomial K₀)) (ψ : ValQFFormula (r + 1) 1)
    (hα_curve_L : bivarAlgEvalHom (algebraMap K₀ (LaurentSeries K₀))
      (yL : LaurentSeries K₀) (α : LaurentSeries K₀) f = 0)
    (hlex : evalLex vK tK a (yL : LaurentSeries K₀) (α : LaurentSeries K₀) ψ)
    (hyL_lift : ∀ {A : Subalgebra K₀ (LaurentSeries K₀)} (hπA : laurentPi K₀ ∈ A) (hyA : (yL : LaurentSeries K₀) ∈ A)
      (ψ_hom : A →+* Hs),
      (∀ c : K₀, ψ_hom (algebraMap K₀ A c) = σ c) →
      ψ_hom ⟨laurentPi K₀, hπA⟩ = z →
      ψ_hom ⟨(yL : LaurentSeries K₀), hyA⟩ = y₀) :
    ∃ x₀ : Hs,
      bivarAlgEvalHom σ y₀ x₀ f = 0 ∧
      ψ.eval vHs tHs (Fin.append (σ ∘ a) (fun _ => y₀)) (fun _ => x₀) := by
  classical
  let πL := laurentPi K₀
  let xLift : Fin 2 → LaurentSeries K₀ := ![(yL : LaurentSeries K₀), (α : LaurentSeries K₀)]
  have hxLift_int : ∀ i : Fin 2, IsIntegral (laurentE0 K₀) (xLift i) := by
    intro i; fin_cases i
    · exact yL.2
    · exact α.2
  let Alift : Subalgebra K₀ (LaurentSeries K₀) := Algebra.adjoin K₀ (Set.range (Fin.cons πL xLift))
  have hπ_lift : πL ∈ Alift := Algebra.subset_adjoin ⟨0, rfl⟩
  have hy_lift : (yL : LaurentSeries K₀) ∈ Alift := Algebra.subset_adjoin ⟨1, rfl⟩
  have hα_lift : (α : LaurentSeries K₀) ∈ Alift := Algebra.subset_adjoin ⟨2, rfl⟩
  let atomAlift (P : MvPolynomial (Fin (r + 1) ⊕ Fin 1) (Polynomial ℤ)) : Alift :=
    bivarAlgEvalHom (algebraMap K₀ Alift) ⟨(yL : LaurentSeries K₀), hy_lift⟩
      ⟨(α : LaurentSeries K₀), hα_lift⟩ (mvPolyToBivar tK a P)
  have hatomAlift_val : ∀ P, (atomAlift P : LaurentSeries K₀) =
      bivarAlgEvalHom (algebraMap K₀ (LaurentSeries K₀)) (yL : LaurentSeries K₀) (α : LaurentSeries K₀)
        (mvPolyToBivar tK a P) := by
    intro P
    dsimp only [atomAlift, bivarAlgEvalHom]
    have h1 : Alift.val.toRingHom.comp (Polynomial.eval₂RingHom (algebraMap K₀ Alift) ⟨(yL : LaurentSeries K₀), hy_lift⟩) =
        Polynomial.eval₂RingHom (algebraMap K₀ (LaurentSeries K₀)) (yL : LaurentSeries K₀) := by
      apply Polynomial.ringHom_ext
      · intro c; simp
      · simp
    change Alift.val.toRingHom ((Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (algebraMap K₀ Alift)
      ⟨(yL : LaurentSeries K₀), hy_lift⟩) ⟨(α : LaurentSeries K₀), hα_lift⟩) (mvPolyToBivar tK a P)) = _
    rw [Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂, h1]; rfl
  let obsLift : List Alift := ((formulaAtomPolys ψ).map atomAlift).filter (fun s => decide ((s : LaurentSeries K₀) ≠ 0))
  have hobsLift_ne : ∀ s ∈ obsLift, (s : LaurentSeries K₀) ≠ 0 := fun s hs =>
    of_decide_eq_true (List.mem_filter.mp hs).2
  obtain ⟨ψ_hom_raw, hψ_c_raw, hψ_pi_raw, hψ_obs_raw⟩ :=
    simultaneous_subalgebra_lift_hom vHs p htHs0 htHs_lt hγ_max σ htriv hz0 hz1 xLift hxLift_int obsLift hobsLift_ne
  let ψ_hom : Alift →+* Hs := ψ_hom_raw
  have hψ_c : ∀ c : K₀, ψ_hom (algebraMap K₀ Alift c) = σ c := hψ_c_raw
  have hψ_pi : ψ_hom ⟨πL, hπ_lift⟩ = z := hψ_pi_raw
  have hψ_obs : ∀ s ∈ obsLift, vHs (ψ_hom s) = vHs (σ (s : LaurentSeries K₀).leadingCoeff) * vHs z ^ (s : LaurentSeries K₀).order :=
    hψ_obs_raw
  have hψ_y : ψ_hom ⟨(yL : LaurentSeries K₀), hy_lift⟩ = y₀ :=
    hyL_lift hπ_lift hy_lift ψ_hom hψ_c hψ_pi
  let x₀ : Hs := ψ_hom ⟨(α : LaurentSeries K₀), hα_lift⟩
  refine ⟨x₀, ?_, ?_⟩
  · obtain ⟨hmem_b, hmap_b⟩ := bivarAlgEvalHom_mem_subalg_and_map σ ψ_hom hψ_c hy_lift hα_lift f
    rw [← hψ_y]
    change bivarAlgEvalHom σ (ψ_hom ⟨(yL : LaurentSeries K₀), hy_lift⟩)
      (ψ_hom ⟨(α : LaurentSeries K₀), hα_lift⟩) f = 0
    rw [← hmap_b]
    have h0A : (⟨bivarAlgEvalHom (algebraMap K₀ (LaurentSeries K₀)) (yL : LaurentSeries K₀)
        (α : LaurentSeries K₀) f, hmem_b⟩ : Alift) = 0 := Subtype.ext hα_curve_L
    rw [h0A, map_zero]
  · have hatom_lift : ∀ P ∈ formulaAtomPolys ψ,
        let sP := bivarAlgEvalHom (algebraMap K₀ (LaurentSeries K₀)) (yL : LaurentSeries K₀) (α : LaurentSeries K₀)
          (mvPolyToBivar tK a P)
        let uP := ValQFFormula.evalPoly tHs (Fin.append (σ ∘ a) (fun _ => y₀)) (fun _ => x₀) P
        (sP = 0 → uP = 0) ∧ (sP ≠ 0 → vHs uP = vHs (σ sP.leadingCoeff) * vHs z ^ sP.order) := by
      intro P hP
      dsimp only
      obtain ⟨hmem_P, hmap_P⟩ := bivarAlgEvalHom_mem_subalg_and_map σ ψ_hom hψ_c hy_lift hα_lift (mvPolyToBivar tK a P)
      have hu_eq : ValQFFormula.evalPoly tHs (Fin.append (σ ∘ a) (fun _ => y₀)) (fun _ => x₀) P =
          ψ_hom (atomAlift P) := by
        rw [← hσt, ← bivarAlgEvalHom_mvPolyToBivar σ tK a y₀ x₀ P, ← hψ_y]
        have heq : atomAlift P = ⟨bivarAlgEvalHom (algebraMap K₀ (LaurentSeries K₀)) (yL : LaurentSeries K₀)
            (α : LaurentSeries K₀) (mvPolyToBivar tK a P), hmem_P⟩ := Subtype.ext (hatomAlift_val P)
        rw [heq]; exact hmap_P.symm
      constructor
      · intro h0
        rw [hu_eq]
        have hA0 : atomAlift P = 0 := Subtype.ext (by rw [hatomAlift_val P]; exact h0)
        rw [hA0, map_zero]
      · intro hne
        have hmem_obs : atomAlift P ∈ obsLift := List.mem_filter.mpr
          ⟨List.mem_map_of_mem hP, decide_eq_true (by rwa [hatomAlift_val P])⟩
        rw [hu_eq, hψ_obs _ hmem_obs, hatomAlift_val P]
    have hiff := evalLex_iff_eval_of_hom vK vHs σ tK a (yL : LaurentSeries K₀) (α : LaurentSeries K₀) y₀ x₀ ψ
      (fun P hP Q hQ => ?_) (fun P hP => ?_)
    · rw [← hσt]; exact hiff.mpr hlex
    · dsimp only
      rw [hσt]
      exact lexValLe_iff_vHs vK vHs htHs0 htHs_lt hγ_max σ hσO htriv hz0 hz1
        (hatom_lift P hP) (hatom_lift Q hQ)
    · rw [hσt]
      obtain ⟨hP0, hPne⟩ := hatom_lift P hP
      constructor
      · intro hu0
        by_contra hne
        have hv0 := hPne hne
        rw [hu0, Valuation.map_zero] at hv0
        have hlc := HahnSeries.leadingCoeff_ne_zero.mpr hne
        have hz_ne : z ≠ 0 := (Valuation.ne_zero_iff (stdCoarsen vHs htHs0 htHs_lt hγ_max)).mp hz0
        exact mul_ne_zero ((Valuation.ne_zero_iff vHs).mpr ((_root_.map_ne_zero σ).mpr hlc))
          (zpow_ne_zero _ ((Valuation.ne_zero_iff vHs).mpr hz_ne)) hv0.symm
      · exact hP0

/-- Unified Type I / Type II core step for `curve_val_disj_stdCoarsen_transfer`:
given `yL : F`, `y₀ : Hs`, `ε = σ κ * z ^ n`, and local transforms `loc : Polynomial (Polynomial K₀) → ...`
matching `f(y, X)` at `y = y₁` (in `K₀`), `y = yL` (in `F`), and `y = y₀` (in `Hs`), transfers the
curve-valuation disjunction from `K₀` to `(Hs, y₀)`! -/
private theorem curve_val_disj_transfer_at_yL_w11
    {Hs : Type u} [Field Hs] {ΓHs : Type v} [LinearOrderedCommGroupWithZero ΓHs]
    (vK : Valuation K₀ ΓK) [HenselianLocalRing (ValRing vK)]
    (vHs : Valuation Hs ΓHs) [HenselianLocalRing (ValRing vHs)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ m : ValGroup ΓK))
    (hK_res : ∀ x : K₀, vK x ≤ 1 → ∃ c : ZMod p, vK (x - liftZMod K₀ p c) < 1)
    (hcomp : IsTComplete vK tK)
    {tHs : Hs} (htHs0 : vHs tHs ≠ 0) (htHs_lt : Units.mk0 (vHs tHs) htHs0 < 1)
    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    (σ : K₀ →+* Hs) (hσt : σ tK = tHs)
    (hσO : ∀ a : K₀, vHs (σ a) ≤ 1 ↔ vK a ≤ 1)
    (htriv : ∀ c : K₀, c ≠ 0 → stdCoarsen vHs htHs0 htHs_lt hγ_max (σ c) = 1)
    {r : ℕ} (a : Fin r → K₀)
    (branches : List (Polynomial (Polynomial K₀) × ValQFFormula (r + 1) 1))
    (hK : ∀ y : K₀, ∃ x : K₀, ∃ br ∈ branches,
      bivarAlgEvalHom (RingHom.id K₀) y x br.1 = 0 ∧
      br.2.eval vK tK (Fin.append a (fun _ => y)) (fun _ => x))
    (loc : Polynomial (Polynomial K₀) → Polynomial (Polynomial K₀))
    (hloc_ne : ∀ br ∈ branches, loc br.1 ≠ 0)
    (κ : K₀) (hκ : κ ≠ 0) (n : ℕ) (hn_pos : 0 < n) (hn_ndvd : ¬ p ∣ n)
    (hn_div : ∀ br ∈ branches, ∀ d : ℕ, 1 ≤ d → d ≤ (loc br.1).natDegree → ¬ p ∣ d → d ∣ n)
    {z : Hs}
    (hz0 : stdCoarsen vHs htHs0 htHs_lt hγ_max z ≠ 0)
    (hz1 : stdCoarsen vHs htHs0 htHs_lt hγ_max z < 1)
    (yL : laurentRelAlg K₀) (y₀ : Hs)
    (hyL_spec : ∀ {A : Subalgebra K₀ (LaurentSeries K₀)} (hπA : laurentPi K₀ ∈ A) (hyA : (yL : LaurentSeries K₀) ∈ A)
      (φ : A →ₐ[K₀] K₀) {z₁ : K₀}, z₁ ≠ 0 → φ ⟨laurentPi K₀, hπA⟩ = z₁ →
      ∀ br ∈ branches, ∀ x₁ : K₀,
        bivarAlgEvalHom (RingHom.id K₀) (φ ⟨(yL : LaurentSeries K₀), hyA⟩) x₁ br.1 = 0 →
        bivarAlgEvalHom (RingHom.id K₀) (κ * z₁ ^ n) x₁ (loc br.1) = 0)
    (hyL_F : ∀ br ∈ branches, ∀ α : laurentRelAlg K₀,
      ((loc br.1).map (Polynomial.eval₂RingHom (algebraMap K₀ (laurentRelAlg K₀))
        (algebraMap K₀ (laurentRelAlg K₀) κ * (laurentPiF K₀) ^ n))).eval α = 0 →
      bivarAlgEvalHom (algebraMap K₀ (LaurentSeries K₀)) (yL : LaurentSeries K₀) (α : LaurentSeries K₀) br.1 = 0)
    (hyL_lift : ∀ {A : Subalgebra K₀ (LaurentSeries K₀)} (hπA : laurentPi K₀ ∈ A) (hyA : (yL : LaurentSeries K₀) ∈ A)
      (ψ_hom : A →+* Hs),
      (∀ c : K₀, ψ_hom (algebraMap K₀ A c) = σ c) →
      ψ_hom ⟨laurentPi K₀, hπA⟩ = z →
      ψ_hom ⟨(yL : LaurentSeries K₀), hyA⟩ = y₀) :
    ∃ x₀ : Hs, ∃ br ∈ branches,
      bivarAlgEvalHom σ y₀ x₀ br.1 = 0 ∧
      br.2.eval vHs tHs (Fin.append (σ ∘ a) (fun _ => y₀)) (fun _ => x₀) := by
  classical
  let F := laurentRelAlg K₀
  let πL := laurentPi K₀
  let πF := laurentPiF K₀
  let subF : Polynomial K₀ →+* F :=
    Polynomial.eval₂RingHom (algebraMap K₀ F) (algebraMap K₀ F κ * πF ^ n)
  let fs : List (Polynomial (Polynomial K₀)) := branches.map (fun br => loc br.1)
  have hfs_ne : ∀ f ∈ fs, f ≠ 0 := by
    intro f hf; obtain ⟨br, hbr, rfl⟩ := List.mem_map.mp hf; exact hloc_ne br hbr
  have hn_div_fs : ∀ f ∈ fs, ∀ d : ℕ, 1 ≤ d → d ≤ f.natDegree → ¬ p ∣ d → d ∣ n := by
    intro f hf; obtain ⟨br, hbr, rfl⟩ := List.mem_map.mp hf; exact hn_div br hbr
  have hsubF_inj : Function.Injective subF := eval₂_kappa_piF_pow_injective hκ hn_pos
  -- Step 1: Collect ALL formal `F`-roots of all `loc br.1` and ALL evaluated atom polynomials!
  let allRoots : List F := fs.flatMap (fun f => (f.map subF).roots.toList)
  let allAtomsF : List F :=
    branches.flatMap fun br =>
      allRoots.flatMap fun α =>
        (formulaAtomPolys br.2).map fun P => bivarAlgEvalHom (algebraMap K₀ F) yL α (mvPolyToBivar tK a P)
  let extraElts : List F := yL :: (allRoots ++ allAtomsF)
  let extraObs : List F := allAtomsF.filter (fun s => decide ((s : LaurentSeries K₀) ≠ 0))
  have hextraObs : ∀ c ∈ extraObs, c ∈ extraElts ∧ (c : LaurentSeries K₀) ≠ 0 := by
    intro c hc
    have hc' := List.mem_filter.mp hc
    exact ⟨List.mem_cons_of_mem _ (List.mem_append_right _ hc'.1), of_decide_eq_true hc'.2⟩
  let obsL : List (LaurentSeries K₀) := extraObs.map (fun c : F => (c : LaurentSeries K₀))
  have hobsL_ne : ∀ s ∈ obsL, s ≠ 0 := by
    intro s hs; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs; exact (hextraObs c hc).2
  obtain ⟨N_lex, hN_lex⟩ := exists_Nlex_of_obs vK htK0 htK1 hgen obsL hobsL_ne
  -- Step 2: Specialize killing all nonlinear factors while preserving `lexValLe` on all atoms!
  obtain ⟨z₁, L_all, hz₁_ne, _, hvz₁_Nlex, hextra_sub, φ_raw, hφ_pi_raw, hφ_obs_raw, hφ_roots_raw⟩ :=
    simultaneous_specialize_kill_nonlinear_factors vK p htK0 htK1 hgen hK_res hcomp
      fs hfs_ne κ hκ n hn_pos hn_ndvd hn_div_fs extraElts extraObs hextraObs 1 one_ne_zero N_lex
  let A := Algebra.adjoin K₀ (Set.range (Fin.cons πL
    (fun i : Fin L_all.length => (L_all.get i : LaurentSeries K₀))))
  let φ : A →ₐ[K₀] K₀ := φ_raw
  have hπA : πL ∈ A := Algebra.subset_adjoin ⟨0, rfl⟩
  have hφ_pi : φ ⟨πL, hπA⟩ = z₁ := hφ_pi_raw
  have hmemA_of_Lall : ∀ c ∈ L_all, (c : LaurentSeries K₀) ∈ A := fun c hc => by
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc; exact Algebra.subset_adjoin ⟨i.succ, rfl⟩
  have hyA : (yL : LaurentSeries K₀) ∈ A := hmemA_of_Lall yL (hextra_sub yL List.mem_cons_self)
  let y₁ : K₀ := φ ⟨(yL : LaurentSeries K₀), hyA⟩
  obtain ⟨x₁, br, hbr_mem, hbr_curve, hbr_val⟩ := hK y₁
  have hloc_root : bivarAlgEvalHom (RingHom.id K₀) (κ * z₁ ^ n) x₁ (loc br.1) = 0 :=
    hyL_spec hπA hyA φ hz₁_ne hφ_pi br hbr_mem x₁ hbr_curve
  obtain ⟨α, hαA_raw, hα_root_loc, hφα_raw⟩ := hφ_roots_raw (loc br.1) (List.mem_map_of_mem hbr_mem) x₁ hloc_root
  have hαA : (α : LaurentSeries K₀) ∈ A := hαA_raw
  have hφα : φ ⟨(α : LaurentSeries K₀), hαA⟩ = x₁ := hφα_raw
  -- Show `α ∈ allRoots` and `evalLex vK tK a yL α br.2`!
  have hα_in_roots : α ∈ allRoots := by
    refine List.mem_flatMap.mpr ⟨loc br.1, List.mem_map_of_mem hbr_mem, ?_⟩
    rw [Multiset.mem_toList]
    have hne : (loc br.1).map subF ≠ 0 := fun h0 =>
      hloc_ne br hbr_mem (Polynomial.map_injective subF hsubF_inj (h0.trans (Polynomial.map_zero subF).symm))
    exact (Polynomial.mem_roots hne).mpr hα_root_loc
  have hα_curve_L :
      bivarAlgEvalHom (algebraMap K₀ (LaurentSeries K₀)) (yL : LaurentSeries K₀) (α : LaurentSeries K₀) br.1 = 0 :=
    hyL_F br hbr_mem α hα_root_loc
  have hval_F_eq_L : ∀ P : Polynomial (Polynomial K₀),
      ((bivarAlgEvalHom (algebraMap K₀ F) yL α P : F) : LaurentSeries K₀) =
        bivarAlgEvalHom (algebraMap K₀ (LaurentSeries K₀)) (yL : LaurentSeries K₀) (α : LaurentSeries K₀) P := by
    intro P
    unfold bivarAlgEvalHom
    have h1 : F.val.toRingHom.comp (Polynomial.eval₂RingHom (algebraMap K₀ F) yL) =
        Polynomial.eval₂RingHom (algebraMap K₀ (LaurentSeries K₀)) (yL : LaurentSeries K₀) := by
      apply Polynomial.ringHom_ext
      · intro c; simp
      · simp
    change F.val.toRingHom ((Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (algebraMap K₀ F) yL) α) P) = _
    rw [Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂, h1]; rfl
  have hid_a : ⇑(RingHom.id K₀) ∘ a = a := funext fun _ => rfl
  have hatom_spec : ∀ P ∈ formulaAtomPolys br.2,
      let sP := bivarAlgEvalHom (algebraMap K₀ (LaurentSeries K₀)) (yL : LaurentSeries K₀) (α : LaurentSeries K₀)
        (mvPolyToBivar tK a P)
      let uP := ValQFFormula.evalPoly tK (Fin.append a (fun _ => y₁)) (fun _ => x₁) P
      (sP = 0 → uP = 0) ∧ (sP ≠ 0 → sP ∈ obsL ∧ vK uP = vK sP.leadingCoeff * vK z₁ ^ sP.order) := by
    intro P hP
    dsimp only
    let sF : F := bivarAlgEvalHom (algebraMap K₀ F) yL α (mvPolyToBivar tK a P)
    have hsF_val : (sF : LaurentSeries K₀) =
        bivarAlgEvalHom (algebraMap K₀ (LaurentSeries K₀)) (yL : LaurentSeries K₀) (α : LaurentSeries K₀)
          (mvPolyToBivar tK a P) := hval_F_eq_L _
    obtain ⟨hmem_s, hmap_s⟩ := bivarAlgEvalHom_mem_subalg_and_map (RingHom.id K₀) φ.toRingHom
      (fun c => φ.commutes c) hyA hαA (mvPolyToBivar tK a P)
    have hu_eq : ValQFFormula.evalPoly tK (Fin.append a (fun _ => y₁)) (fun _ => x₁) P =
        φ ⟨bivarAlgEvalHom (algebraMap K₀ (LaurentSeries K₀)) (yL : LaurentSeries K₀) (α : LaurentSeries K₀)
          (mvPolyToBivar tK a P), hmem_s⟩ := by
      have hmv := bivarAlgEvalHom_mvPolyToBivar (RingHom.id K₀) tK a y₁ x₁ P
      rw [hid_a, RingHom.id_apply] at hmv
      rw [← hmv, ← hφα]
      exact hmap_s.symm
    constructor
    · intro h0
      rw [hu_eq]
      have hA0 : (⟨bivarAlgEvalHom (algebraMap K₀ (LaurentSeries K₀)) (yL : LaurentSeries K₀)
          (α : LaurentSeries K₀) (mvPolyToBivar tK a P), hmem_s⟩ : A) = 0 := Subtype.ext h0
      rw [hA0, map_zero]
    · intro hne
      have hsF_mem_all : sF ∈ allAtomsF :=
        List.mem_flatMap.mpr ⟨br, hbr_mem, List.mem_flatMap.mpr ⟨α, hα_in_roots,
          List.mem_map.mpr ⟨P, hP, rfl⟩⟩⟩
      have hsF_obs : sF ∈ extraObs :=
        List.mem_filter.mpr ⟨hsF_mem_all, decide_eq_true (by rwa [hsF_val])⟩
      have hsF_A : (sF : LaurentSeries K₀) ∈ A := hmemA_of_Lall sF (hextra_sub sF (hextraObs sF hsF_obs).1)
      refine ⟨List.mem_map.mpr ⟨sF, hsF_obs, hsF_val⟩, ?_⟩
      rw [hu_eq]
      have h1 := hφ_obs_raw sF hsF_obs hsF_A
      have heqA : (⟨bivarAlgEvalHom (algebraMap K₀ (LaurentSeries K₀)) (yL : LaurentSeries K₀)
          (α : LaurentSeries K₀) (mvPolyToBivar tK a P), hmem_s⟩ : A) = ⟨(sF : LaurentSeries K₀), hsF_A⟩ :=
        Subtype.ext hsF_val.symm
      rw [heqA]
      exact h1.trans (by rw [hsF_val])
  have hlex : evalLex vK tK a (yL : LaurentSeries K₀) (α : LaurentSeries K₀) br.2 := by
    have hiff := evalLex_iff_eval_of_hom vK vK (RingHom.id K₀) tK a
      (yL : LaurentSeries K₀) (α : LaurentSeries K₀) y₁ x₁ br.2 (fun P hP Q hQ => ?_) (fun P hP => ?_)
    · rw [hid_a, RingHom.id_apply] at hiff
      exact hiff.mp hbr_val
    · dsimp only
      rw [hid_a, RingHom.id_apply]
      obtain ⟨hP0, hPne⟩ := hatom_spec P hP
      obtain ⟨hQ0, hQne⟩ := hatom_spec Q hQ
      by_cases hsP : bivarAlgEvalHom (algebraMap K₀ (LaurentSeries K₀)) (yL : LaurentSeries K₀)
          (α : LaurentSeries K₀) (mvPolyToBivar tK a P) = 0
      · rw [hP0 hsP, Valuation.map_zero]; simp [lexValLe, hsP]
      · by_cases hsQ : bivarAlgEvalHom (algebraMap K₀ (LaurentSeries K₀)) (yL : LaurentSeries K₀)
            (α : LaurentSeries K₀) (mvPolyToBivar tK a Q) = 0
        · obtain ⟨_, hPv⟩ := hPne hsP
          rw [hQ0 hsQ, Valuation.map_zero, hPv]
          have hpos := mul_pos
            (zero_lt_iff.mpr ((Valuation.ne_zero_iff vK).mpr (HahnSeries.leadingCoeff_ne_zero.mpr hsP)))
            (zero_lt_iff.mpr (zpow_ne_zero
              (bivarAlgEvalHom (algebraMap K₀ (LaurentSeries K₀)) (yL : LaurentSeries K₀)
                (α : LaurentSeries K₀) (mvPolyToBivar tK a P)).order
              ((Valuation.ne_zero_iff vK).mpr hz₁_ne)))
          simp [lexValLe, hsP, hsQ, not_le.mpr hpos]
        · obtain ⟨hP_obs, hPv⟩ := hPne hsP
          obtain ⟨hQ_obs, hQv⟩ := hQne hsQ
          rw [hPv, hQv]
          exact hN_lex z₁ hz₁_ne hvz₁_Nlex _ hP_obs _ hQ_obs
    · rw [hid_a, RingHom.id_apply]
      obtain ⟨hP0, hPne⟩ := hatom_spec P hP
      constructor
      · intro hu0
        by_contra hne
        obtain ⟨_, hPv⟩ := hPne hne
        rw [hu0, Valuation.map_zero] at hPv
        exact mul_ne_zero ((Valuation.ne_zero_iff vK).mpr (HahnSeries.leadingCoeff_ne_zero.mpr hne))
          (zpow_ne_zero _ ((Valuation.ne_zero_iff vK).mpr hz₁_ne)) hPv.symm
      · exact hP0
  -- Step 3: Lift `(πL, yL, α)` into `(Hs, vHs)`!
  obtain ⟨x₀, hx₀_curve, hx₀_val⟩ :=
    curve_val_disj_lift_to_Hs_w11 vK vHs p htHs0 htHs_lt hγ_max σ hσt hσO htriv a hz0 hz1
      yL α y₀ br.1 br.2 hα_curve_L hlex hyL_lift
  exact ⟨x₀, br, hbr_mem, hx₀_curve, hx₀_val⟩

/-- **HEADLINE $\mathcal{L}_{\mathrm{val}}(t)$ THEOREM C1 — Unconditional Two-Sided
$\sigma(K_0) \prec_{\forall_1\exists_1}^{\mathcal{L}_{\mathrm{val}}(t)} H^*$ for ALL Finite
Disjunctions of 1D Algebraic Curves with Arbitrary Valuation Inequalities:**
For EVERY finite list `branches` of pairs `(f_i, ψ_i)` where each `f_i ∈ K₀[Y][X]` is an arbitrary
nonzero bivariate curve (wild, inseparable, singular, arbitrary degree!) and each `ψ_i : ValQFFormula (r + 1) 1`
is an ARBITRARY quantifier-free $\mathcal{L}_{\mathrm{val}}(t)$-formula (arbitrary Boolean combinations
of polynomial equalities and valuation inequalities $v(P) \le v(Q)$):
`K₀ ⊨ ∀ y ∃ x, ⋁_i (f_i(y, x) = 0 ∧ ψ_i(a, y, x))`
transfers unconditionally to
`H* ⊨ ∀ y ∃ x, ⋁_i (f_i(y, x) = 0 ∧ ψ_i(σ a, y, x))`! -/
theorem curve_val_disj_stdCoarsen_transfer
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
    (hHs_res : ∀ x : Hs, vHs x ≤ 1 → ∃ c : ZMod p, vHs (x - liftZMod Hs p c) < 1)
    (hHs_zgrp : ∀ (n : ℕ), 0 < n → ¬ p ∣ n →
      ∀ x : Hs, x ≠ 0 → ∃ (r : Fin n) (y : Hs), y ≠ 0 ∧ vHs x = vHs tHs ^ (r : ℕ) * vHs y ^ n)
    (σ : K₀ →+* Hs) (hσt : σ tK = tHs)
    (hσO : ∀ a : K₀, vHs (σ a) ≤ 1 ↔ vK a ≤ 1)
    (hres_w : ∀ a : Hs, stdCoarsen vHs htHs0 htHs_lt hγ_max a ≤ 1 →
      ∃ c : K₀, stdCoarsen vHs htHs0 htHs_lt hγ_max (a - σ c) < 1)
    {r : ℕ} (a : Fin r → K₀)
    (branches : List (Polynomial (Polynomial K₀) × ValQFFormula (r + 1) 1))
    (hbr_ne : ∀ br ∈ branches, br.1 ≠ 0)
    (hK : ∀ y : K₀, ∃ x : K₀, ∃ br ∈ branches,
      bivarAlgEvalHom (RingHom.id K₀) y x br.1 = 0 ∧
      br.2.eval vK tK (Fin.append a (fun _ => y)) (fun _ => x)) :
    ∀ y₀ : Hs, ∃ x₀ : Hs, ∃ br ∈ branches,
      bivarAlgEvalHom σ y₀ x₀ br.1 = 0 ∧
      br.2.eval vHs tHs (Fin.append (σ ∘ a) (fun _ => y₀)) (fun _ => x₀) := by
  classical
  have htriv : ∀ c : K₀, c ≠ 0 → stdCoarsen vHs htHs0 htHs_lt hγ_max (σ c) = 1 :=
    fun c hc => PosLUBarrier.stdCoarsen_trivial_of_zpowers vK vHs htK0 htHs0 htHs_lt hγ_max σ hσt hσO hgen c hc
  let w := stdCoarsen vHs htHs0 htHs_lt hγ_max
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
    obtain ⟨x, br, hbr_mem, hbr_curve, hbr_val⟩ := hK c
    refine ⟨σ x, br, hbr_mem, ?_, ?_⟩
    · have h1 : bivarAlgEvalHom σ (σ c) (σ x) br.1 = σ (bivarAlgEvalHom (RingHom.id K₀) c x br.1) := by
        unfold bivarAlgEvalHom
        have hc : σ.comp (Polynomial.eval₂RingHom (RingHom.id K₀) c) = Polynomial.eval₂RingHom σ (σ c) := by
          apply Polynomial.ringHom_ext
          · intro u; simp
          · simp
        rw [Polynomial.coe_eval₂RingHom, Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂, hc]
      rw [h1, hbr_curve, map_zero]
    · have happ : Fin.append (σ ∘ a) (fun _ : Fin 1 => σ c) = σ ∘ Fin.append a (fun _ => c) := by
        ext k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp
      have hx : (fun _ : Fin 1 => σ x) = σ ∘ (fun _ => x) := rfl
      rw [happ, hx]
      exact (valQFFormula_eval_map_sigma vK vHs σ hσt hσO _ _ br.2).mpr hbr_val
  · -- Type I: `y₀ = σ c + ε` (`0 < w ε < 1`)!
    let loc : Polynomial (Polynomial K₀) → Polynomial (Polynomial K₀) := bivarShiftY c
    let Dmax : ℕ := branches.foldr (fun br m => max (loc br.1).natDegree m) 0
    have hDmax : ∀ br ∈ branches, (loc br.1).natDegree ≤ Dmax := by
      have hfold : ∀ (l : List (Polynomial (Polynomial K₀) × ValQFFormula (r + 1) 1)) (br),
          br ∈ l → (loc br.1).natDegree ≤ l.foldr (fun b m => max (loc b.1).natDegree m) 0 := by
        intro l; induction l with
        | nil => simp
        | cons hd tl ih =>
          intro br hbr; simp only [List.foldr_cons]
          rcases List.mem_cons.mp hbr with rfl | htl
          · exact le_max_left _ _
          · exact (ih br htl).trans (le_max_right _ _)
      exact hfold branches
    obtain ⟨hn_pos, hn_ndvd, hn_div, r_exp, u_zmod, z, hu_ne, _, hz0, hz1, hε_raw⟩ :=
      exists_tame_root_decomp_primeToP_fact vHs p htHs0 htHs_lt hγ_max hHs_res hHs_zgrp Dmax hε0 hε1
    let n : ℕ := primeToPPart p Dmax.factorial
    let κ : K₀ := liftZMod K₀ p u_zmod * tK ^ (r_exp : ℕ)
    have hκ : κ ≠ 0 := mul_ne_zero ((_root_.map_ne_zero (liftZMod K₀ p)).mpr hu_ne)
      (pow_ne_zero _ ((Valuation.ne_zero_iff vK).mp htK0))
    have hσκ : σ κ = liftZMod Hs p u_zmod * tHs ^ (r_exp : ℕ) := by
      dsimp only [κ]; rw [map_mul, map_pow, hσt]; congr 1
      rw [← ZMod.natCast_zmod_val u_zmod, map_natCast, map_natCast, map_natCast]
    have hε_eq : ε = σ κ * z ^ n := by rw [hσκ]; exact hε_raw
    let yL : laurentRelAlg K₀ := algebraMap K₀ (laurentRelAlg K₀) c +
      algebraMap K₀ (laurentRelAlg K₀) κ * (laurentPiF K₀) ^ n
    exact curve_val_disj_transfer_at_yL_w11 vK vHs p htK0 htK1 hgen hK_res hcomp
      htHs0 htHs_lt hγ_max σ hσt hσO htriv a branches hK loc
      (fun br hbr => bivarShiftY_ne_zero c (hbr_ne br hbr)) κ hκ n hn_pos hn_ndvd
      (fun br hbr d hd1 hdd hnd => hn_div d hd1 (hdd.trans (hDmax br hbr)) hnd)
      hz0 hz1 yL (σ c + ε)
      (fun {A} hπA hyA φ {z₁} _ hφ_pi br _ x₁ hroot => by
        have hy_eq : (⟨(yL : LaurentSeries K₀), hyA⟩ : A) =
            algebraMap K₀ A c + algebraMap K₀ A κ * ⟨laurentPi K₀, hπA⟩ ^ n := by
          apply Subtype.ext
          simp only [yL, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow,
            IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_pow]
          rfl
        have hφy : φ ⟨(yL : LaurentSeries K₀), hyA⟩ = c + κ * z₁ ^ n := by
          rw [hy_eq, map_add, map_mul, map_pow, φ.commutes, φ.commutes, hφ_pi]; rfl
        rw [hφy] at hroot
        simpa [loc, bivarAlgEvalHom_bivarShiftY] using hroot)
      (fun br _ α hroot => by
        have h1 : bivarAlgEvalHom (algebraMap K₀ (laurentRelAlg K₀)) yL α br.1 = 0 := by
          have hsh := bivarAlgEvalHom_bivarShiftY (algebraMap K₀ (laurentRelAlg K₀)) c
            (algebraMap K₀ (laurentRelAlg K₀) κ * (laurentPiF K₀) ^ n) α br.1
          rw [← hsh]; simpa [loc, bivarAlgEvalHom, Polynomial.eval₂_eq_eval_map] using hroot
        have h2 := congrArg (laurentRelAlg K₀).val.toRingHom h1
        rw [map_zero] at h2
        unfold bivarAlgEvalHom at h2 ⊢
        have hcomp1 : (laurentRelAlg K₀).val.toRingHom.comp
            (Polynomial.eval₂RingHom (algebraMap K₀ (laurentRelAlg K₀)) yL) =
            Polynomial.eval₂RingHom (algebraMap K₀ (LaurentSeries K₀)) (yL : LaurentSeries K₀) := by
          apply Polynomial.ringHom_ext
          · intro u; simp
          · simp
        rw [Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂, hcomp1] at h2
        exact h2)
      (fun {A} hπA hyA ψ_hom hψ_c hψ_pi => by
        have hy_eq : (⟨(yL : LaurentSeries K₀), hyA⟩ : A) =
            algebraMap K₀ A c + algebraMap K₀ A κ * ⟨laurentPi K₀, hπA⟩ ^ n := by
          apply Subtype.ext
          simp only [yL, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow,
            IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_pow]
          rfl
        rw [hy_eq, map_add, map_mul, map_pow, hψ_c, hψ_c, hψ_pi, ← hε_eq])
  · -- Type II: `y₀ = ε⁻¹` (`0 < w ε < 1`)!
    let loc : Polynomial (Polynomial K₀) → Polynomial (Polynomial K₀) :=
      fun f => bivarRecipY (bivarYDeg f) f
    let Dmax : ℕ := branches.foldr (fun br m => max (loc br.1).natDegree m) 0
    have hDmax : ∀ br ∈ branches, (loc br.1).natDegree ≤ Dmax := by
      have hfold : ∀ (l : List (Polynomial (Polynomial K₀) × ValQFFormula (r + 1) 1)) (br),
          br ∈ l → (loc br.1).natDegree ≤ l.foldr (fun b m => max (loc b.1).natDegree m) 0 := by
        intro l; induction l with
        | nil => simp
        | cons hd tl ih =>
          intro br hbr; simp only [List.foldr_cons]
          rcases List.mem_cons.mp hbr with rfl | htl
          · exact le_max_left _ _
          · exact (ih br htl).trans (le_max_right _ _)
      exact hfold branches
    obtain ⟨hn_pos, hn_ndvd, hn_div, r_exp, u_zmod, z, hu_ne, _, hz0, hz1, hε_raw⟩ :=
      exists_tame_root_decomp_primeToP_fact vHs p htHs0 htHs_lt hγ_max hHs_res hHs_zgrp Dmax hε0 hε1
    let n : ℕ := primeToPPart p Dmax.factorial
    let κ : K₀ := liftZMod K₀ p u_zmod * tK ^ (r_exp : ℕ)
    have hκ : κ ≠ 0 := mul_ne_zero ((_root_.map_ne_zero (liftZMod K₀ p)).mpr hu_ne)
      (pow_ne_zero _ ((Valuation.ne_zero_iff vK).mp htK0))
    have hσκ : σ κ = liftZMod Hs p u_zmod * tHs ^ (r_exp : ℕ) := by
      dsimp only [κ]; rw [map_mul, map_pow, hσt]; congr 1
      rw [← ZMod.natCast_zmod_val u_zmod, map_natCast, map_natCast, map_natCast]
    have hε_eq : ε = σ κ * z ^ n := by rw [hσκ]; exact hε_raw
    let yL : laurentRelAlg K₀ := (algebraMap K₀ (laurentRelAlg K₀) κ * (laurentPiF K₀) ^ n)⁻¹
    have hκpiF_ne : algebraMap K₀ (laurentRelAlg K₀) κ * (laurentPiF K₀) ^ n ≠ 0 :=
      mul_ne_zero ((_root_.map_ne_zero _).mpr hκ)
        (pow_ne_zero n fun h0 => laurentPi_ne_zero_w11 (congrArg Subtype.val h0))
    have hyL_mul : yL * (algebraMap K₀ (laurentRelAlg K₀) κ * (laurentPiF K₀) ^ n) = 1 :=
      inv_mul_cancel₀ hκpiF_ne
    exact curve_val_disj_transfer_at_yL_w11 vK vHs p htK0 htK1 hgen hK_res hcomp
      htHs0 htHs_lt hγ_max σ hσt hσO htriv a branches hK loc
      (fun br hbr => bivarRecipY_ne_zero (hbr_ne br hbr)) κ hκ n hn_pos hn_ndvd
      (fun br hbr d hd1 hdd hnd => hn_div d hd1 (hdd.trans (hDmax br hbr)) hnd)
      hz0 hz1 yL ε⁻¹
      (fun {A} hπA hyA φ {z₁} hz₁_ne hφ_pi br _ x₁ hroot => by
        have hprodA : (⟨(yL : LaurentSeries K₀), hyA⟩ : A) *
            (algebraMap K₀ A κ * ⟨laurentPi K₀, hπA⟩ ^ n) = 1 := by
          apply Subtype.ext
          have h1 := congrArg (laurentRelAlg K₀).val.toRingHom hyL_mul
          rw [map_mul, map_mul, map_pow, map_one] at h1
          exact h1
        have hmul1 : φ ⟨(yL : LaurentSeries K₀), hyA⟩ * (κ * z₁ ^ n) = 1 := by
          have h1 := congrArg φ hprodA
          rw [map_mul, map_mul, map_pow, φ.commutes, hφ_pi, map_one] at h1; exact h1
        have hκz_ne : κ * z₁ ^ n ≠ 0 := mul_ne_zero hκ (pow_ne_zero n hz₁_ne)
        have hφy : φ ⟨(yL : LaurentSeries K₀), hyA⟩ = (κ * z₁ ^ n)⁻¹ :=
          eq_inv_of_mul_eq_one_left hmul1
        rw [hφy] at hroot
        dsimp only [loc]
        rw [bivarAlgEvalHom_bivarRecipY (RingHom.id K₀) le_rfl hκz_ne, hroot, mul_zero])
      (fun br _ α hroot => by
        have h1 : bivarAlgEvalHom (algebraMap K₀ (laurentRelAlg K₀)) yL α br.1 = 0 := by
          have hrec := bivarAlgEvalHom_bivarRecipY (algebraMap K₀ (laurentRelAlg K₀))
            (D := bivarYDeg br.1) le_rfl hκpiF_ne α
          have hroot' : bivarAlgEvalHom (algebraMap K₀ (laurentRelAlg K₀))
              (algebraMap K₀ (laurentRelAlg K₀) κ * (laurentPiF K₀) ^ n) α (loc br.1) = 0 := by
            simpa [loc, bivarAlgEvalHom, Polynomial.eval₂_eq_eval_map] using hroot
          rw [hrec] at hroot'
          exact (mul_eq_zero.mp hroot').resolve_left (pow_ne_zero _ hκpiF_ne)
        have h2 := congrArg (laurentRelAlg K₀).val.toRingHom h1
        rw [map_zero] at h2
        unfold bivarAlgEvalHom at h2 ⊢
        have hcomp1 : (laurentRelAlg K₀).val.toRingHom.comp
            (Polynomial.eval₂RingHom (algebraMap K₀ (laurentRelAlg K₀)) yL) =
            Polynomial.eval₂RingHom (algebraMap K₀ (LaurentSeries K₀)) (yL : LaurentSeries K₀) := by
          apply Polynomial.ringHom_ext
          · intro u; simp
          · simp
        rw [Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂, hcomp1] at h2
        exact h2)
      (fun {A} hπA hyA ψ_hom hψ_c hψ_pi => by
        have hprodA : (⟨(yL : LaurentSeries K₀), hyA⟩ : A) *
            (algebraMap K₀ A κ * ⟨laurentPi K₀, hπA⟩ ^ n) = 1 := by
          apply Subtype.ext
          have h1 := congrArg (laurentRelAlg K₀).val.toRingHom hyL_mul
          rw [map_mul, map_mul, map_pow, map_one] at h1
          exact h1
        have hmul1 : ψ_hom ⟨(yL : LaurentSeries K₀), hyA⟩ * ε = 1 := by
          have h1 := congrArg ψ_hom hprodA
          rw [map_mul, map_mul, map_pow, hψ_c, hψ_pi, ← hε_eq, map_one] at h1; exact h1
        exact eq_inv_of_mul_eq_one_left hmul1)

/-- Syntactic `ValQFFormula (r + 1) 1` representing a finite curve-valuation disjunction
`⋁_{(P, ψ) ∈ branches} (P(z, y, x) = 0 ∧ ψ(z, y, x))`. -/
def curveValDisjFormula {r : ℕ} :
    List (MvPolynomial (Fin (r + 1) ⊕ Fin 1) (Polynomial ℤ) × ValQFFormula (r + 1) 1) →
    ValQFFormula (r + 1) 1
  | [] => ValQFFormula.bot
  | (p, ψ) :: rest => ValQFFormula.imp (ValQFFormula.imp ((ValQFFormula.eq p).and ψ) ValQFFormula.bot)
      (curveValDisjFormula rest)

theorem eval_curveValDisjFormula {M : Type*} [Field M] {ΓM : Type*} [LinearOrderedCommGroupWithZero ΓM]
    (vM : Valuation M ΓM) (tM : M) {r : ℕ} (y : Fin (r + 1) → M) (x : Fin 1 → M)
    (branches : List (MvPolynomial (Fin (r + 1) ⊕ Fin 1) (Polynomial ℤ) × ValQFFormula (r + 1) 1)) :
    (curveValDisjFormula branches).eval vM tM y x ↔
      ∃ br ∈ branches, ValQFFormula.evalPoly tM y x br.1 = 0 ∧ br.2.eval vM tM y x := by
  induction branches with
  | nil => simp [curveValDisjFormula, ValQFFormula.eval]
  | cons hd tl ih =>
    simp only [curveValDisjFormula, ValQFFormula.eval, ValQFFormula.eval_and, ih, List.mem_cons]
    constructor
    · intro h
      by_cases hhd : ValQFFormula.evalPoly tM y x hd.1 = 0 ∧ hd.2.eval vM tM y x
      · exact ⟨hd, Or.inl rfl, hhd.1, hhd.2⟩
      · obtain ⟨br, hbr, h1, h2⟩ := h hhd
        exact ⟨br, Or.inr hbr, h1, h2⟩
    · rintro ⟨br, rfl | hbr, h1, h2⟩ hnot
      · exact absurd ⟨h1, h2⟩ hnot
      · exact ⟨br, hbr, h1, h2⟩

/-- **HEADLINE $\mathcal{L}_{\mathrm{val}}(t)$ THEOREM C2 — Unconditional $\Sigma_3(m=1, d=1)$
Transfer for ALL Nondegenerate Finite 1D Algebraic Curve-Valuation Disjunctions:**
For EVERY finite list `branches` of curve-valuation branches `(P_i, ψ_i)` in $\mathcal{L}_{\mathrm{val}}(t)$:
1. (`K₀ → H`, unconditional for all nondegenerate curve parameters `z`): If `K₀` has a witness `z`
   at which every branch curve `P_i(z, Y, X) ≠ 0` and `∀ y ∈ K₀, ∃ x ∈ K₀, ⋁_i (P_i(z, y, x) = 0 ∧ ψ_i(z, y, x))`,
   then `H` satisfies `∃ z ∈ H^r, ∀ y ∈ H, ∃ x ∈ H, ⋁_i (P_i(z, y, x) = 0 ∧ ψ_i(z, y, x))`!
2. (`H → K₀`, unconditional for ALL formulas): Always holds by `PosLUBarrier.exists_forall_dimOne_transfer_Lval`!
In particular, whenever every `P_i` is nonvanishing in `(Y, X)` for all `z` (e.g., monic in `X`,
covering all Artin–Schreier, $W_n$, Kummer, Katz–Gabber, and wild/inseparable integral curve covers),
this yields an **unconditional two-sided $\mathcal{L}_{\mathrm{val}}(t)$ $\Sigma_3(m=1, d=1)$ equivalence**
between $H = \mathbb{F}_p(t)^h$ and $K_0 = \mathbb{F}_p((t))$! -/
theorem sigma3_dimOne_curve_val_equiv_unconditional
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
    (hHs_res : ∀ x : Hs, vHs x ≤ 1 → ∃ c : ZMod p, vHs (x - liftZMod Hs p c) < 1)
    (hHs_zgrp : ∀ (n : ℕ), 0 < n → ¬ p ∣ n →
      ∀ x : Hs, x ≠ 0 → ∃ (r : Fin n) (y : Hs), y ≠ 0 ∧ vHs x = vHs tHs ^ (r : ℕ) * vHs y ^ n)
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
    {r : ℕ}
    (branches : List (MvPolynomial (Fin (r + 1) ⊕ Fin 1) (Polynomial ℤ) × ValQFFormula (r + 1) 1)) :
    ((∃ z : Fin r → K₀, (∀ br ∈ branches, mvPolyToBivar tK z br.1 ≠ 0) ∧
        ∀ y : Fin 1 → K₀, ∃ x : Fin 1 → K₀,
          (curveValDisjFormula branches).eval vK tK (Fin.append z y) x) →
      (∃ z : Fin r → H, ∀ y : Fin 1 → H, ∃ x : Fin 1 → H,
        (curveValDisjFormula branches).eval vH tH (Fin.append z y) x)) ∧
    ((∃ z : Fin r → H, ∀ y : Fin 1 → H, ∃ x : Fin 1 → H,
        (curveValDisjFormula branches).eval vH tH (Fin.append z y) x) →
      (∃ z : Fin r → K₀, ∀ y : Fin 1 → K₀, ∃ x : Fin 1 → K₀,
        (curveValDisjFormula branches).eval vK tK (Fin.append z y) x)) := by
  have hUpward := (PosLUBarrier.exists_forall_dimOne_transfer_Lval vH vK vHs p htK0 htK1 htK_max
    htHs0 htHs1 htHs_max hγ_max ι hHK_ec j σ hcomm hσt hσO hgen hres_w hElemParam).2.2.1
  refine ⟨?_, hUpward r 1 (curveValDisjFormula branches)⟩
  rintro ⟨a, ha_ne, ha_K⟩
  let bivarBranches : List (Polynomial (Polynomial K₀) × ValQFFormula (r + 1) 1) :=
    branches.map (fun br => (mvPolyToBivar tK a br.1, br.2))
  have hbivar_ne : ∀ b ∈ bivarBranches, b.1 ≠ 0 := by
    intro b hb; obtain ⟨br, hbr, rfl⟩ := List.mem_map.mp hb; exact ha_ne br hbr
  have hK' : ∀ y : K₀, ∃ x : K₀, ∃ b ∈ bivarBranches,
      bivarAlgEvalHom (RingHom.id K₀) y x b.1 = 0 ∧
      b.2.eval vK tK (Fin.append a (fun _ => y)) (fun _ => x) := by
    intro y
    obtain ⟨x, hx⟩ := ha_K (fun _ => y)
    obtain ⟨br, hbr, hbr1, hbr2⟩ := (eval_curveValDisjFormula vK tK _ _ branches).mp hx
    have hx_eq : x = (fun _ : Fin 1 => x 0) := by ext i; rw [Fin.eq_zero i]
    rw [hx_eq] at hbr1 hbr2
    refine ⟨x 0, (mvPolyToBivar tK a br.1, br.2), List.mem_map_of_mem hbr, ?_, hbr2⟩
    simpa [bivarAlgEvalHom_mvPolyToBivar] using hbr1
  have hHs_bivar := curve_val_disj_stdCoarsen_transfer vK vHs p htK0 htK1 hgen hK_res hcomp
    htHs0 (Units.val_lt_val.mp htHs1) hγ_max hHs_res hHs_zgrp σ hσt hσO hres_w a bivarBranches hbivar_ne hK'
  refine hElemSigma3 r (curveValDisjFormula branches) ⟨σ ∘ a, fun y => ?_⟩
  obtain ⟨x₀, b, hb_mem, hb_curve, hb_val⟩ := hHs_bivar (y 0)
  obtain ⟨br, hbr_mem, rfl⟩ := List.mem_map.mp hb_mem
  have hy_eq : y = (fun _ : Fin 1 => y 0) := by ext i; rw [Fin.eq_zero i]
  refine ⟨fun _ => x₀, (eval_curveValDisjFormula vHs tHs _ _ branches).mpr ⟨br, hbr_mem, ?_, ?_⟩⟩
  · rw [hy_eq, ← hσt, ← bivarAlgEvalHom_mvPolyToBivar σ tK a (y 0) x₀ br.1]; exact hb_curve
  · rw [hy_eq]; exact hb_val

end UnconditionalHeadlinesAndLvalCurveTransfer

end MVLean.Research.LaurentDecidability.W11Sigma3DimOneCurves
