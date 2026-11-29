import MVLean.Research.LaurentDecidability.W9NonBirationalUnwind
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Wave 10 Pod 2 (`w10-hstar-abs-unwind`): Absolute $K_0$-Unwinding of Multi-Step Coupled Kuhlmann Towers, Ferocious Defect, Generalized Cartier–Weil Selective $p$-Basis Systems, & Popescu Regular-Base Boundary

This module formalizes Targets 2A and 2B of Wave 10 on Frontier C Positive, building directly on
`W9NonBirationalUnwind.lean`, `W8PopescuSmoothInd.lean`, `W8Dim4WallReduction.lean`, and
`FerociousAKE.lean`.

## Contents
- **Section 1 (`MultiStepCoupledKuhlmannUnwinding` — Target 2A Part 1):**
  1. `kuhlmann_as_pow_pN_of_perturbed`: exact char-$p$ $p^N$-th power cascade identity
     `u = w₁^(p^N) - ∑_{k<N} δ^(p^k)` for perturbed Artin–Schreier equations.
  2. `kuhlmann_multistep_pure_smooth_1d`, `single_param_dvr_local_ps_embed`, &
     `kuhlmann_infinite_coupled_tower_Lval_transfer`: complete 1D smooth unwinding of arbitrary-depth
     pure $m$-step coupled Kuhlmann AS defect towers `K₀(π_N, z_1, ..., z_m) = K₀(v_m)` and
     unconditional `L_{val}(t)`-existential transfer for infinite-depth / infinite-stage towers.
  3. `matrix_det_sub_one_lt_one_of_diag_offdiag` & `kuhlmann_multistep_perturbed_etale_jacobian`:
     simultaneous $m \times m$ unit-Jacobian (`J ≡ I_m mod m_w`, `det J ≡ 1 mod m_w`) standard-étale
     unwinding for arbitrary-depth perturbed coupled Kuhlmann towers with integral perturbations
     `w (δ_j) ≤ 1`.
  4. `mvPowerSeries_contraction_fixedPoint` & `mvPowerSeries_coupled_kuhlmann_lift`: constructive
     multivariate Banach contraction fixed-point engine in `MvPowerSeries (Fin s) K₀` solving the
     coupled $m$-step perturbed Kuhlmann system uniquely in `K₀[[v_m, X_1, ..., X_m]]`.
  5. `kuhlmann_multistep_polar_perturbation_overtake`: sharp boundary proving any polar perturbation
     `w (δ_0) > 1` overtakes Layer 2's base pole `v_1⁻¹` at sufficiently high stage `N`.
- **Section 2 (`FerociousAbsoluteUnwinding` — Target 2A Part 2):**
  Unified Bézout standard-étale unwinding for higher-order polar & supercritical ferocious defect,
  ferocious Kuhlmann finite-stage telescoping, and the sharp non-polar ferocious trichotomy over `K₀`.
- **Section 3 (`CartierWeilSelectivePBasisUnwinding` — Target 2B Part 1):**
  Frobenius-Cartier algebra `K₀[θ] = AdjoinRoot (X^p - t₀)`, multi-equation Cartier polynomial lift,
  exact Cartier–Weil rank (`rank_{K₀} = p · rank_{K₀[θ]}`) and determinant (`det_{K₀} = (det_{K₀[θ]})^p`)
  theorems, and generalized selective $p$-basis smoothness + valuation preservation inside `(H*, w)`.
- **Section 4 (`PopescuRegularBaseAndStubbornCIs` — Target 2B Part 2):**
  One-step unimodular cone resolution (all ranks), cross-coupled `rat.rk = 2` (`d ≥ 4`) Kuhlmann
  unwinding, Popescu regular-base escape contrast against `popescu_relative_indSmooth_refutation`,
  and formalized stubborn multi-layer defect CIs (S1: mixed AS+Cartier sharp threshold +
  collision-ray dichotomy; S2: nonlinearly coupled Kuhlmann cross-term pole obstruction; S3:
  exact Layer-2-only wall via `wp_p`-coboundary perturbation) shared with Pod 3 (`w10-sig3-curves-and-ci`)
  and incorporating `dreamer-bee-w9` `#119`.
-/

namespace MVLean.Research.LaurentDecidability.W10HStarAbsUnwind

open MVLean.Algebra.ValuedFields
open MVLean.Research.MixedCharEI
open MVLean.Research.MixedCharEI.HigherRV
open MVLean.Research.LaurentDecidability.PerfectoidCoarsening
open MVLean.Research.LaurentDecidability.FerociousAKE
open MVLean.Research.LaurentDecidability.PosLUBarrier
open MVLean.Research.LaurentDecidability.W7Sigma3Abhyankar
open MVLean.Research.LaurentDecidability.W8Dim4WallReduction
open MVLean.Research.LaurentDecidability.W8PopescuSmoothInd
open MVLean.Research.LaurentDecidability.W9NonBirationalUnwind

universe u v w

/-! ## Section 1: Multi-Step Coupled Kuhlmann AS Defect Towers & Perturbations -/

section MultiStepCoupledKuhlmannUnwinding

private lemma sum_range_pow_p {R : Type*} [CommRing R] (p : ℕ) [hp : Fact p.Prime] [CharP R p]
    (f : ℕ → R) :
    ∀ n : ℕ, (∑ k ∈ Finset.range n, f k) ^ p = ∑ k ∈ Finset.range n, f k ^ p
  | 0 => by simp [zero_pow hp.out.ne_zero]
  | n + 1 => by
    rw [Finset.sum_range_succ, add_pow_char, sum_range_pow_p p f n, Finset.sum_range_succ]

private lemma pow_p_pow_sub_eq_sum_wp {R : Type*} [CommRing R] (p : ℕ) [hp : Fact p.Prime]
    [CharP R p] (x : R) :
    ∀ N : ℕ, x ^ (p ^ N) - x = ∑ k ∈ Finset.range N, (x ^ p - x) ^ (p ^ k)
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, ← pow_p_pow_sub_eq_sum_wp p x N, sub_pow_char_pow]
    have h1 : (x ^ p) ^ (p ^ N) = x ^ (p ^ (N + 1)) := by
      rw [← pow_mul, ← pow_succ']
    rw [h1]
    ring

/-- **Exact Char-$p$ $p^N$-th Power Cascade Identity for Perturbed Kuhlmann Artin–Schreier Equations:**
For ANY prime $p$, ANY stage $N \in \mathbb{N}$, ANY $\pi_N \neq 0$, and ANY $u, \delta \in F$
satisfying $u^p - u = \pi_N^{-p^N} + \delta$:
setting $e_N := \sum_{k < N} \pi_N^{-p^k}$ and $w_1 := u - e_N$, we have:
1. $w_1^p - w_1 = \pi_N^{-1} + \delta$, AND
2. **$u = w_1^{p^N} - \sum_{k < N} \delta^{p^k}$**!
In particular, when $\delta = 0$, $u = w_1^{p^N}$ is an EXACT $p^N$-th power in $K_0(\pi_N, u)$,
causing arbitrary-depth pure coupled Kuhlmann towers to self-replicate identically at every layer! -/
theorem kuhlmann_as_pow_pN_of_perturbed
    {F : Type*} [Field F] (p : ℕ) [hp : Fact p.Prime] [CharP F p]
    {π_N u δ : F} (N : ℕ)
    (hu : u ^ p - u = (π_N ^ (p ^ N))⁻¹ + δ) :
    let e_N : F := ∑ k ∈ Finset.range N, (π_N ^ (p ^ k))⁻¹
    let w₁ : F := u - e_N
    w₁ ^ p - w₁ = π_N⁻¹ + δ ∧
      u = w₁ ^ (p ^ N) - ∑ k ∈ Finset.range N, δ ^ (p ^ k) := by
  intro e_N w₁
  have hw₁_as : w₁ ^ p - w₁ = π_N⁻¹ + δ := by
    dsimp only [w₁, e_N]
    rw [sub_pow_char]
    have htel := kuhlmann_finiteStage_telescope p π_N N
    calc u ^ p - (∑ k ∈ Finset.range N, (π_N ^ (p ^ k))⁻¹) ^ p -
          (u - ∑ k ∈ Finset.range N, (π_N ^ (p ^ k))⁻¹)
        = (u ^ p - u) -
          ((∑ k ∈ Finset.range N, (π_N ^ (p ^ k))⁻¹) ^ p -
            ∑ k ∈ Finset.range N, (π_N ^ (p ^ k))⁻¹) := by ring
      _ = ((π_N ^ (p ^ N))⁻¹ + δ) - ((π_N ^ (p ^ N))⁻¹ - π_N⁻¹) := by rw [hu, htel]
      _ = π_N⁻¹ + δ := by ring
  refine ⟨hw₁_as, ?_⟩
  have hpow := pow_p_pow_sub_eq_sum_wp p w₁ N
  rw [hw₁_as] at hpow
  have hsplit : ∑ k ∈ Finset.range N, (π_N⁻¹ + δ) ^ (p ^ k) =
      e_N + ∑ k ∈ Finset.range N, δ ^ (p ^ k) := by
    dsimp only [e_N]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [add_pow_char_pow, inv_pow]
  rw [hsplit] at hpow
  dsimp only [w₁] at hpow
  calc u = (u - e_N) + e_N := by ring
    _ = w₁ ^ (p ^ N) - ∑ k ∈ Finset.range N, δ ^ (p ^ k) := by
        dsimp only [w₁]
        have h1 : (u - e_N) ^ (p ^ N) - (u - e_N) = e_N + ∑ k ∈ Finset.range N, δ ^ (p ^ k) := hpow
        calc (u - e_N) + e_N
            = (u - e_N) + ((u - e_N) ^ (p ^ N) - (u - e_N) - ∑ k ∈ Finset.range N, δ ^ (p ^ k)) := by
              rw [h1]; ring
          _ = (u - e_N) ^ (p ^ N) - ∑ k ∈ Finset.range N, δ ^ (p ^ k) := by ring

/-- Recursive smooth-parameter sequence `v_0, v_1, ..., v_m` for an `m`-step coupled Kuhlmann
Artin–Schreier tower `z_0^p - z_0 = ε⁻¹, z_{j+1}^p - z_{j+1} = z_j` at stage `π_N^{p^N} = ε`:
`v 0 = π_N`, `v (j + 1) = (z j - ∑_{k < N} (v j)^(-p^k))⁻¹`. -/
noncomputable def kuhlmannChainV {F : Type*} [Field F] (p N : ℕ) (π_N : F) :
    ∀ {m : ℕ} (_z : Fin m → F), Fin (m + 1) → F
  | 0, _, _ => π_N
  | m + 1, z, idx =>
    let v_prev : Fin (m + 1) → F := kuhlmannChainV p N π_N (fun j : Fin m => z j.castSucc)
    Fin.lastCases
      (z (Fin.last m) - ∑ k ∈ Finset.range N, (v_prev (Fin.last m) ^ (p ^ k))⁻¹)⁻¹
      v_prev
      idx

private lemma kuhlmannChainV_zero {F : Type*} [Field F] (p N : ℕ) (π_N : F) :
    ∀ {m : ℕ} (z : Fin m → F), kuhlmannChainV p N π_N z 0 = π_N
  | 0, _ => rfl
  | m + 1, z => by
    have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
    rw [h0, kuhlmannChainV, Fin.lastCases_castSucc]
    exact kuhlmannChainV_zero p N π_N (fun j : Fin m => z j.castSucc)

private lemma kuhlmannChainV_castSucc {F : Type*} [Field F] (p N : ℕ) (π_N : F)
    {m : ℕ} (z : Fin (m + 1) → F) (j : Fin (m + 1)) :
    kuhlmannChainV p N π_N z j.castSucc =
      kuhlmannChainV p N π_N (fun i : Fin m => z i.castSucc) j := by
  simp [kuhlmannChainV]

private lemma kuhlmannChainV_succ {F : Type*} [Field F] (p N : ℕ) (π_N : F) :
    ∀ {m : ℕ} (z : Fin m → F) (j : Fin m),
      kuhlmannChainV p N π_N z j.succ =
        (z j - ∑ k ∈ Finset.range N, (kuhlmannChainV p N π_N z j.castSucc ^ (p ^ k))⁻¹)⁻¹
  | 0, _, j => Fin.elim0 j
  | m + 1, z, j => by
    refine Fin.lastCases ?_ ?_ j
    · rw [Fin.succ_last, kuhlmannChainV, Fin.lastCases_last, kuhlmannChainV_castSucc]
    · intro i
      have hs : i.castSucc.succ = i.succ.castSucc := rfl
      rw [hs, kuhlmannChainV_castSucc, kuhlmannChainV_castSucc]
      exact kuhlmannChainV_succ p N π_N (fun r : Fin m => z r.castSucc) i

/-- **Arbitrary-Depth Pure Multi-Step Coupled Kuhlmann 1D Smooth Unwinding (ALL `p ≥ 2`, ALL `m ≥ 1`, ALL `N : ℕ`):**
For ANY $m$-step coupled Kuhlmann AS defect tower
$z_0^p - z_0 = \varepsilon^{-1},\; z_1^p - z_1 = z_0,\; \dots,\; z_{m-1}^p - z_{m-1} = z_{m-2}$
at finite stage $\pi_N^{p^N} = \varepsilon$ ($w(\pi_N) < 1$), the recursive parameter chain
`v := kuhlmannChainV p N π_N z : Fin (m + 1) → F` satisfies:
1. `v 0 = π_N` and `∀ j : Fin (m + 1), w (v j) < 1 ∧ v j ≠ 0`,
2. `∀ j : Fin m, w (1 - v j.succ ^ (p - 1)) = 1 ∧ v j.castSucc = v j.succ ^ p / (1 - v j.succ ^ (p - 1))`,
3. **Exact $p^N$-th power tower identity:** `∀ j : Fin m, z j = (v j.succ ^ (p ^ N))⁻¹` (so `z j⁻¹ = v j.succ ^ (p ^ N)`),
4. **Complete 1D smooth containment:** every `v j` (hence `π_N`, `ε`, and every `z j`) lies in the
   1-dimensional rational function field `K₀(v_m)`! -/
theorem kuhlmann_multistep_pure_smooth_1d
    {K₀ F : Type*} [Field K₀] [Field F] [Algebra K₀ F]
    {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation F Γw) (p : ℕ) [hp : Fact p.Prime] [CharP F p]
    {ε π_N : F} {N m : ℕ}
    (hπ_ne : π_N ≠ 0) (hπ_lt : w π_N < 1) (hπ_pow : π_N ^ (p ^ N) = ε)
    (z : Fin m → F)
    (hz0 : ∀ hm : 0 < m, z ⟨0, hm⟩ ^ p - z ⟨0, hm⟩ = ε⁻¹)
    (hz_step : ∀ (j : ℕ) (hj : j + 1 < m), z ⟨j + 1, hj⟩ ^ p - z ⟨j + 1, hj⟩ = z ⟨j, by omega⟩) :
    let v : Fin (m + 1) → F := kuhlmannChainV p N π_N z
    v 0 = π_N ∧
    (∀ j : Fin (m + 1), w (v j) < 1 ∧ v j ≠ 0) ∧
    (∀ j : Fin m, w (1 - v j.succ ^ (p - 1)) = 1 ∧
      v j.castSucc = v j.succ ^ p / (1 - v j.succ ^ (p - 1))) ∧
    (∀ j : Fin m, z j = (v j.succ ^ (p ^ N))⁻¹) ∧
    (∀ j : Fin (m + 1), v j ∈ IntermediateField.adjoin K₀ ({v (Fin.last m)} : Set F)) ∧
    (∀ j : Fin m, z j ∈ IntermediateField.adjoin K₀ ({v (Fin.last m)} : Set F)) := by
  intro v
  have hv0 : v 0 = π_N := kuhlmannChainV_zero p N π_N z
  -- Prove parts (1)-(3) simultaneously by induction on the index `r ≤ m`.
  have hstep_single : ∀ {a x : F}, a ≠ 0 → w a < 1 → x ^ p - x = (a ^ (p ^ N))⁻¹ →
      let v_next : F := (x - ∑ k ∈ Finset.range N, (a ^ (p ^ k))⁻¹)⁻¹
      w v_next < 1 ∧ v_next ≠ 0 ∧ w (1 - v_next ^ (p - 1)) = 1 ∧
        a = v_next ^ p / (1 - v_next ^ (p - 1)) ∧ x = (v_next ^ (p ^ N))⁻¹ := by
    intro a x ha_ne ha_lt hx v_next
    have hsp := kuhlmann_finiteStage_z_smooth_param w p ha_ne ha_lt (rfl : a ^ (p ^ N) = a ^ (p ^ N)) hx
    obtain ⟨hv_lt, hden_unit, ha_eq, _⟩ := hsp
    have hpow := kuhlmann_as_pow_pN_of_perturbed (F := F) p N (δ := (0 : F)) (by simpa using hx)
    have hzero_sum : ∑ k ∈ Finset.range N, (0 : F) ^ (p ^ k) = 0 :=
      Finset.sum_eq_zero fun k _ => zero_pow (pow_ne_zero k hp.out.ne_zero)
    have hx_eq_pow : x = (x - ∑ k ∈ Finset.range N, (a ^ (p ^ k))⁻¹) ^ (p ^ N) := by
      simpa [hzero_sum] using hpow.2
    have hne_sub : x - ∑ k ∈ Finset.range N, (a ^ (p ^ k))⁻¹ ≠ 0 := by
      intro h0
      have hv0' : v_next = 0 := by simp [v_next, h0]
      change a = v_next ^ p / (1 - v_next ^ (p - 1)) at ha_eq
      rw [hv0', zero_pow hp.out.ne_zero, zero_div] at ha_eq
      exact ha_ne ha_eq
    have hv_ne : v_next ≠ 0 := inv_ne_zero hne_sub
    have hx_inv : x = (v_next ^ (p ^ N))⁻¹ := by
      rw [hx_eq_pow, ← inv_pow]
      dsimp only [v_next]
      rw [inv_inv]
    exact ⟨hv_lt, hv_ne, hden_unit, ha_eq, hx_inv⟩
  -- Build all properties up to index `r` by induction on `r`.
  have hall : ∀ (r : ℕ) (hr : r ≤ m),
      (w (v ⟨r, by omega⟩) < 1 ∧ v ⟨r, by omega⟩ ≠ 0) ∧
      (∀ (j : ℕ) (hj : j < r),
        w (1 - v ⟨j + 1, by omega⟩ ^ (p - 1)) = 1 ∧
        v ⟨j, by omega⟩ = v ⟨j + 1, by omega⟩ ^ p / (1 - v ⟨j + 1, by omega⟩ ^ (p - 1)) ∧
        z ⟨j, by omega⟩ = (v ⟨j + 1, by omega⟩ ^ (p ^ N))⁻¹) := by
    intro r
    induction r with
    | zero =>
      intro hr
      refine ⟨?_, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
      have h0 : (⟨0, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
      rw [h0, hv0]
      exact ⟨hπ_lt, hπ_ne⟩
    | succ r ih =>
      intro hr
      obtain ⟨⟨hvr_lt, hvr_ne⟩, hprev⟩ := ih (by omega)
      have hz_eq : z ⟨r, by omega⟩ ^ p - z ⟨r, by omega⟩ = (v ⟨r, by omega⟩ ^ (p ^ N))⁻¹ := by
        cases r with
        | zero =>
          have h0 : (⟨0, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
          rw [h0, hv0, hπ_pow]
          exact hz0 (by omega)
        | succ r' =>
          rw [hz_step r' (by omega), (hprev r' (Nat.lt_succ_self r')).2.2]
      have hv_next_eq : v ⟨r + 1, by omega⟩ =
          (z ⟨r, by omega⟩ - ∑ k ∈ Finset.range N, (v ⟨r, by omega⟩ ^ (p ^ k))⁻¹)⁻¹ :=
        kuhlmannChainV_succ p N π_N z ⟨r, by omega⟩
      have hst := hstep_single hvr_ne hvr_lt hz_eq
      rw [← hv_next_eq] at hst
      obtain ⟨hv1_lt, hv1_ne, hden, hrec, hz_inv⟩ := hst
      refine ⟨⟨hv1_lt, hv1_ne⟩, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hprev j hlt
      · exact ⟨hden, hrec, hz_inv⟩
  have hv_all : ∀ j : Fin (m + 1), w (v j) < 1 ∧ v j ≠ 0 := fun j =>
    (hall j.1 (Nat.le_of_lt_succ j.2)).1
  have hrec_all : ∀ j : Fin m,
      w (1 - v j.succ ^ (p - 1)) = 1 ∧
      v j.castSucc = v j.succ ^ p / (1 - v j.succ ^ (p - 1)) := fun j => by
    have h := (hall m le_rfl).2 j.1 j.2
    exact ⟨h.1, h.2.1⟩
  have hz_all : ∀ j : Fin m, z j = (v j.succ ^ (p ^ N))⁻¹ := fun j =>
    ((hall m le_rfl).2 j.1 j.2).2.2
  -- Show by downward induction from `m` that every `v j ∈ K₀(v_m)`.
  let M : IntermediateField K₀ F := IntermediateField.adjoin K₀ ({v (Fin.last m)} : Set F)
  have hv_mem : ∀ (d : ℕ) (hd : d ≤ m), v ⟨m - d, by omega⟩ ∈ M := by
    intro d
    induction d with
    | zero =>
      intro _
      have hlast : (⟨m - 0, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp)
      rw [hlast]
      exact IntermediateField.subset_adjoin K₀ _ rfl
    | succ d ih =>
      intro hd
      have hprev_mem : v ⟨m - d, by omega⟩ ∈ M := ih (by omega)
      have hj_eq : (⟨m - (d + 1), by omega⟩ : Fin m).succ = ⟨m - d, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hrec := (hrec_all ⟨m - (d + 1), by omega⟩).2
      rw [hj_eq] at hrec
      change v ⟨m - (d + 1), by omega⟩ = _ at hrec
      rw [hrec]
      exact M.div_mem (pow_mem hprev_mem p) (M.sub_mem M.one_mem (pow_mem hprev_mem (p - 1)))
  have hv_mem_all : ∀ j : Fin (m + 1), v j ∈ M := by
    intro j
    have hidx : (⟨m - (m - j.1), by omega⟩ : Fin (m + 1)) = j := Fin.ext (by dsimp; omega)
    rw [← hidx]
    exact hv_mem (m - j.1) (by omega)
  have hz_mem_all : ∀ j : Fin m, z j ∈ M := by
    intro j
    rw [hz_all j]
    exact M.inv_mem (pow_mem (hv_mem_all j.succ) (p ^ N))
  exact ⟨hv0, hv_all, hrec_all, hz_all, hv_mem_all, hz_mem_all⟩

/-- **1D Single-Parameter DVR Local Power-Series Embedding (`K₀(v) ∩ O_w ↪ K₀[[T]]`):**
For ANY valued field `(F, w)` over `K₀` with `w` trivial on `K₀` and ANY element `v : F` with
`0 < w v < 1`, the valuation ring of the 1-dimensional subfield `M := K₀(v)` admits a **LOCAL
INJECTIVE `K₀`-ALGEBRA EMBEDDING** into `MvPowerSeries (Fin 1) K₀` (sending `v ↦ T₀`)! -/
theorem single_param_dvr_local_ps_embed
    {K₀ F : Type u} [Field K₀] [Field F] [Algebra K₀ F]
    {Γw : Type v} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation F Γw)
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1)
    {v : F} (hv_ne : v ≠ 0) (hv_lt : w v < 1) :
    let M : IntermediateField K₀ F := IntermediateField.adjoin K₀ ({v} : Set F)
    let wM : Valuation M Γw := w.comap M.val.toRingHom
    letI : Algebra K₀ (ValRing wM) :=
      RingHom.toAlgebra
        { toFun := fun c => ⟨algebraMap K₀ M c, by
            by_cases hc : c = 0
            · rw [hc, map_zero]; exact (ValRing wM).zero_mem
            · change w (M.val (algebraMap K₀ M c)) ≤ 1
              rw [AlgHom.commutes]; exact (htriv c hc).le⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun a b => Subtype.ext (map_mul _ a b)
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun a b => Subtype.ext (map_add _ a b) }
    ∃ ι : ValRing wM →ₐ[K₀] MvPowerSeries (Fin 1) K₀,
      Function.Injective ι ∧
      (∀ a : ValRing wM, wM a.1 < 1 ↔ MvPowerSeries.constantCoeff (ι a) = 0) := by
  classical
  intro M wM
  let _ : Algebra K₀ (ValRing wM) :=
    RingHom.toAlgebra
      { toFun := fun c => ⟨algebraMap K₀ M c, by
          by_cases hc : c = 0
          · rw [hc, map_zero]; exact (ValRing wM).zero_mem
          · change w (M.val (algebraMap K₀ M c)) ≤ 1
            rw [AlgHom.commutes]; exact (htriv c hc).le⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun a b => Subtype.ext (map_mul _ a b)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun a b => Subtype.ext (map_add _ a b) }
  -- Step 1: Valuation of `aeval v P` equals `w v ^ P.natTrailingDegree` for every nonzero `P : Polynomial K₀`!
  have hw_poly : ∀ P : Polynomial K₀, P ≠ 0 →
      w (Polynomial.aeval v P) = w v ^ P.natTrailingDegree := by
    intro P hP
    -- Write `P = X ^ d * Q` with `d = P.natTrailingDegree` and `Q.coeff 0 ≠ 0`.
    let d := P.natTrailingDegree
    have hcoeff_d : P.coeff d ≠ 0 := Polynomial.trailingCoeff_ne_zero.mpr hP
    have hcoeff_lt : ∀ k < d, P.coeff k = 0 := fun k hk =>
      Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hk
    let Q : Polynomial K₀ :=
      ∑ j ∈ Finset.range (P.natDegree + 1), Polynomial.monomial j (P.coeff (d + j))
    have hP_eq : P = Polynomial.X ^ d * Q := by
      ext k
      rw [Polynomial.coeff_X_pow_mul']
      by_cases hdk : d ≤ k
      · simp only [hdk, ↓reduceIte]
        change P.coeff k = (Polynomial.lcoeff K₀ (k - d)) Q
        rw [map_sum]
        by_cases hdeg : k - d < P.natDegree + 1
        · rw [Finset.sum_eq_single (k - d)]
          · simp [Nat.add_sub_of_le hdk]
          · intro j _ hj; exact Polynomial.coeff_monomial_of_ne _ hj.symm
          · intro h; exact absurd (Finset.mem_range.mpr hdeg) h
        · rw [Finset.sum_eq_zero]
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          · intro j hj
            have hne : k - d ≠ j := fun h => hdeg (h ▸ Finset.mem_range.mp hj)
            exact Polynomial.coeff_monomial_of_ne _ hne
      · simp only [hdk, ↓reduceIte]
        exact hcoeff_lt k (not_le.mp hdk)
    have hQ0 : Q.coeff 0 = P.coeff d := by
      change (Polynomial.lcoeff K₀ 0) Q = P.coeff d
      rw [map_sum, Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; exact Polynomial.coeff_monomial_of_ne _ hj.symm
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h
    -- Split `Q = C (P.coeff d) + X * R` so `w (aeval v Q) = 1`!
    let R : Polynomial K₀ :=
      ∑ j ∈ Finset.range P.natDegree, Polynomial.monomial j (Q.coeff (j + 1))
    have hQ_split : Q = Polynomial.C (P.coeff d) + Polynomial.X * R := by
      ext k
      cases k with
      | zero => simp [hQ0]
      | succ k =>
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_X_mul]
        change Q.coeff (k + 1) = (Polynomial.lcoeff K₀ k) R
        rw [map_sum]
        by_cases hk : k < P.natDegree
        · rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hj; exact Polynomial.coeff_monomial_of_ne _ hj.symm
          · intro h; exact absurd (Finset.mem_range.mpr hk) h
        · rw [Finset.sum_eq_zero]
          · change (Polynomial.lcoeff K₀ (k + 1)) Q = 0
            rw [map_sum]
            refine Finset.sum_eq_zero fun j _ => ?_
            by_cases hj : j = k + 1
            · subst hj
              rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_same]
              exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            · exact Polynomial.coeff_monomial_of_ne _ (Ne.symm hj)
          · intro j hj
            have hne : k ≠ j := fun h => hk (h ▸ Finset.mem_range.mp hj)
            exact Polynomial.coeff_monomial_of_ne _ hne
    have hR_le : w (Polynomial.aeval v R) ≤ 1 := by
      induction R using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        rw [map_add]; exact (w.map_add _ _).trans (max_le ih₁ ih₂)
      | monomial n c =>
        rw [Polynomial.aeval_monomial, Valuation.map_mul, Valuation.map_pow]
        have hc_le : w (algebraMap K₀ F c) ≤ 1 := by
          by_cases hc : c = 0
          · rw [hc, map_zero, Valuation.map_zero]; exact zero_le
          · exact (htriv c hc).le
        exact (mul_le_mul' hc_le (pow_le_one' hv_lt.le n)).trans (by simp)
    have hvR_lt : w (v * Polynomial.aeval v R) < 1 := by
      rw [Valuation.map_mul]
      exact (mul_le_mul_of_nonneg_left hR_le zero_le).trans_lt (by simpa using hv_lt)
    have hwQ : w (Polynomial.aeval v Q) = 1 := by
      rw [hQ_split, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      have hc1 : w (algebraMap K₀ F (P.coeff d)) = 1 := htriv _ hcoeff_d
      rw [w.map_add_of_distinct_val (by rw [hc1]; exact hvR_lt.ne'), hc1, max_eq_left hvR_lt.le]
    conv_lhs => rw [hP_eq]
    rw [map_mul, map_pow, Polynomial.aeval_X, Valuation.map_mul, Valuation.map_pow, hwQ, mul_one]
  -- Step 2: `aeval v : Polynomial K₀ →ₐ[K₀] F` is injective!
  have haeval_inj : Function.Injective (Polynomial.aeval v : Polynomial K₀ →ₐ[K₀] F) := by
    refine (injective_iff_map_eq_zero _).mpr fun P hP0 => ?_
    by_contra hPne
    have hval := hw_poly P hPne
    rw [hP0, Valuation.map_zero] at hval
    exact pow_ne_zero P.natTrailingDegree ((Valuation.ne_zero_iff w).mpr hv_ne) hval.symm
  -- Step 3: Every element of `M = K₀(v)` is a quotient `aeval v P / aeval v Q` (`Q ≠ 0`)!
  have hM_quot : ∀ x : M, ∃ P Q : Polynomial K₀, Q ≠ 0 ∧
      x.1 = Polynomial.aeval v P / Polynomial.aeval v Q := by
    intro ⟨x, hx⟩
    let S0 : Subfield F :=
      { carrier := { y | ∃ P Q : Polynomial K₀, Q ≠ 0 ∧ y = Polynomial.aeval v P / Polynomial.aeval v Q }
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        add_mem' := by
          rintro _ _ ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
          refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, ?_⟩
          have h1 : Polynomial.aeval v Q₁ ≠ 0 := fun h => hQ₁ (haeval_inj (h.trans (map_zero _).symm))
          have h2 : Polynomial.aeval v Q₂ ≠ 0 := fun h => hQ₂ (haeval_inj (h.trans (map_zero _).symm))
          simp only [map_add, map_mul]
          field_simp [h1, h2]
        neg_mem' := by
          rintro _ ⟨P, Q, hQ, rfl⟩
          exact ⟨-P, Q, hQ, by rw [map_neg, neg_div]⟩
        mul_mem' := by
          rintro _ _ ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
          refine ⟨P₁ * P₂, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, ?_⟩
          simp only [map_mul]; ring
        inv_mem' := by
          rintro _ ⟨P, Q, hQ, rfl⟩
          by_cases hP : P = 0
          · subst hP; exact ⟨0, 1, one_ne_zero, by simp⟩
          · refine ⟨Q, P, hP, ?_⟩
            rw [inv_div] }
    let S : IntermediateField K₀ F :=
      { S0 with algebraMap_mem' := fun c => ⟨Polynomial.C c, 1, one_ne_zero, by simp⟩ }
    have hle : M ≤ S := by
      rw [IntermediateField.adjoin_le_iff]
      rintro y rfl
      exact ⟨Polynomial.X, 1, one_ne_zero, by simp⟩
    exact hle hx
  -- Step 4: Every element of `ValRing wM` is `aeval v P / aeval v Q` with `Q.coeff 0 ≠ 0`!
  have hVal_quot : ∀ x : ValRing wM, ∃ P Q : Polynomial K₀, Q.coeff 0 ≠ 0 ∧
      x.1.1 = Polynomial.aeval v P / Polynomial.aeval v Q := by
    intro x
    obtain ⟨P₀, Q₀, hQ₀, hx_eq⟩ := hM_quot x.1
    by_cases hP₀ : P₀ = 0
    · subst hP₀
      refine ⟨0, 1, by simp, ?_⟩
      simpa using hx_eq
    · -- Compare `natTrailingDegree` of `P₀` and `Q₀`: `w x ≤ 1 ↔ Q₀.natTrailingDegree ≤ P₀.natTrailingDegree`!
      have hw_le : w v ^ P₀.natTrailingDegree ≤ w v ^ Q₀.natTrailingDegree := by
        have hxle : w x.1.1 ≤ 1 := x.2
        rw [hx_eq, map_div₀, hw_poly P₀ hP₀, hw_poly Q₀ hQ₀] at hxle
        have hq_pos : 0 < w v ^ Q₀.natTrailingDegree :=
          pow_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hv_ne)) _
        rwa [div_le_one₀ hq_pos] at hxle
      have hdeg_le : Q₀.natTrailingDegree ≤ P₀.natTrailingDegree := by
        by_contra hlt
        push Not at hlt
        have hstrict : w v ^ Q₀.natTrailingDegree < w v ^ P₀.natTrailingDegree := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
          rw [hk, add_assoc, pow_add]
          have hpos : 0 < w v ^ P₀.natTrailingDegree :=
            pow_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hv_ne)) _
          have hk_lt : w v ^ (k + 1) < 1 := pow_lt_one₀ zero_le hv_lt (Nat.succ_ne_zero k)
          calc w v ^ P₀.natTrailingDegree * w v ^ (k + 1)
              < w v ^ P₀.natTrailingDegree * 1 := mul_lt_mul_of_pos_left hk_lt hpos
            _ = w v ^ P₀.natTrailingDegree := mul_one _
        exact not_lt_of_ge hw_le hstrict
      let d := Q₀.natTrailingDegree
      let P : Polynomial K₀ :=
        ∑ j ∈ Finset.range (P₀.natDegree + 1), Polynomial.monomial j (P₀.coeff (d + j))
      let Q : Polynomial K₀ :=
        ∑ j ∈ Finset.range (Q₀.natDegree + 1), Polynomial.monomial j (Q₀.coeff (d + j))
      have hfactor : ∀ (R₀ : Polynomial K₀), d ≤ R₀.natTrailingDegree →
          R₀ = Polynomial.X ^ d *
            ∑ j ∈ Finset.range (R₀.natDegree + 1), Polynomial.monomial j (R₀.coeff (d + j)) := by
        intro R₀ hd
        ext k
        rw [Polynomial.coeff_X_pow_mul']
        by_cases hdk : d ≤ k
        · simp only [hdk, ↓reduceIte]
          change R₀.coeff k = (Polynomial.lcoeff K₀ (k - d)) _
          rw [map_sum]
          by_cases hdeg : k - d < R₀.natDegree + 1
          · rw [Finset.sum_eq_single (k - d)]
            · simp [Nat.add_sub_of_le hdk]
            · intro j _ hj; exact Polynomial.coeff_monomial_of_ne _ hj.symm
            · intro h; exact absurd (Finset.mem_range.mpr hdeg) h
          · rw [Finset.sum_eq_zero]
            · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            · intro j hj
              have hne : k - d ≠ j := fun h => hdeg (h ▸ Finset.mem_range.mp hj)
              exact Polynomial.coeff_monomial_of_ne _ hne
        · simp only [hdk, ↓reduceIte]
          exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le (not_le.mp hdk) hd)
      have hP₀_eq : P₀ = Polynomial.X ^ d * P := hfactor P₀ hdeg_le
      have hQ₀_eq : Q₀ = Polynomial.X ^ d * Q := hfactor Q₀ le_rfl
      have hQ_c0 : Q.coeff 0 ≠ 0 := by
        have h0 : Q.coeff 0 = Q₀.coeff d := by
          change (Polynomial.lcoeff K₀ 0) Q = Q₀.coeff d
          rw [map_sum, Finset.sum_eq_single 0]
          · simp
          · intro j _ hj; exact Polynomial.coeff_monomial_of_ne _ hj.symm
          · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h
        rw [h0]
        exact Polynomial.trailingCoeff_ne_zero.mpr hQ₀
      refine ⟨P, Q, hQ_c0, ?_⟩
      rw [hx_eq, hP₀_eq, hQ₀_eq, map_mul, map_mul, map_pow, Polynomial.aeval_X]
      exact mul_div_mul_left _ _ (pow_ne_zero d hv_ne)
  -- Step 5: Embed `Polynomial K₀ →ₐ[K₀] MvPowerSeries (Fin 1) K₀` sending `X ↦ X 0`!
  let T : MvPowerSeries (Fin 1) K₀ := MvPowerSeries.X 0
  let embP : Polynomial K₀ →ₐ[K₀] MvPowerSeries (Fin 1) K₀ := Polynomial.aeval T
  have hembP_c0 : ∀ P : Polynomial K₀, MvPowerSeries.constantCoeff (embP P) = P.coeff 0 := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | monomial n c =>
      simp only [embP, Polynomial.aeval_monomial, map_mul, map_pow,
        Algebra.algebraMap_eq_smul_one, Polynomial.coeff_monomial]
      cases n with
      | zero => simp
      | succ n =>
        simp [T, MvPowerSeries.constantCoeff_X, zero_pow (Nat.succ_ne_zero n)]
  have hTpow : ∀ n : ℕ, T ^ n = MvPowerSeries.monomial (Finsupp.single (0 : Fin 1) n) (1 : K₀) := by
    intro n
    induction n with
    | zero =>
      ext e
      simp only [pow_zero, Finsupp.single_zero, MvPowerSeries.coeff_one,
        MvPowerSeries.coeff_monomial]
    | succ n ihn =>
      rw [pow_succ, ihn]
      ext e
      rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_monomial]
      have hterm : ∀ ab : (Fin 1 →₀ ℕ) × (Fin 1 →₀ ℕ),
          MvPowerSeries.coeff ab.1 (MvPowerSeries.monomial (Finsupp.single (0 : Fin 1) n) (1 : K₀)) *
          MvPowerSeries.coeff ab.2 T =
          if ab = (Finsupp.single (0 : Fin 1) n, Finsupp.single (0 : Fin 1) 1) then 1 else 0 := by
        intro ab
        rw [MvPowerSeries.coeff_monomial]
        have hTcoeff : MvPowerSeries.coeff ab.2 T = if ab.2 = Finsupp.single (0 : Fin 1) 1 then 1 else 0 := by
          change MvPowerSeries.coeff ab.2 (MvPowerSeries.monomial (Finsupp.single (0 : Fin 1) 1) (1 : K₀)) = _
          rw [MvPowerSeries.coeff_monomial]
        rw [hTcoeff]
        by_cases h1 : ab.1 = Finsupp.single (0 : Fin 1) n
        · by_cases h2 : ab.2 = Finsupp.single (0 : Fin 1) 1
          · have hab_eq : ab = (Finsupp.single (0 : Fin 1) n, Finsupp.single (0 : Fin 1) 1) :=
              Prod.ext h1 h2
            rw [h1, h2, hab_eq]; simp
          · have hab_ne : ab ≠ (Finsupp.single (0 : Fin 1) n, Finsupp.single (0 : Fin 1) 1) :=
              fun h => h2 (congrArg Prod.snd h)
            simp only [h1, h2, hab_ne, ↓reduceIte, mul_zero]
        · have hab_ne : ab ≠ (Finsupp.single (0 : Fin 1) n, Finsupp.single (0 : Fin 1) 1) :=
            fun h => h1 (congrArg Prod.fst h)
          simp only [h1, hab_ne, ↓reduceIte, zero_mul]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      have hmem : (Finsupp.single (0 : Fin 1) n, Finsupp.single (0 : Fin 1) 1) ∈
          Finset.HasAntidiagonal.antidiagonal e ↔ e = Finsupp.single (0 : Fin 1) (n + 1) := by
        rw [Finset.HasAntidiagonal.mem_antidiagonal, ← Finsupp.single_add, eq_comm]
      by_cases he : e = Finsupp.single (0 : Fin 1) (n + 1)
      · rw [he]
        have hmem' : (Finsupp.single (0 : Fin 1) n, Finsupp.single (0 : Fin 1) 1) ∈
            Finset.HasAntidiagonal.antidiagonal (Finsupp.single (0 : Fin 1) (n + 1)) := by
          rw [Finset.HasAntidiagonal.mem_antidiagonal, ← Finsupp.single_add]
        simp only [hmem', ↓reduceIte]
      · have hnot : (Finsupp.single (0 : Fin 1) n, Finsupp.single (0 : Fin 1) 1) ∉
            Finset.HasAntidiagonal.antidiagonal e := fun h => he (hmem.mp h)
        simp only [hnot, he, ↓reduceIte]
  have hembP_coeff : ∀ (P : Polynomial K₀) (k : ℕ),
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) k) (embP P) = P.coeff k := by
    intro P k
    induction P using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | monomial n c =>
      simp only [embP, Polynomial.aeval_monomial, MvPowerSeries.algebraMap_apply,
        Polynomial.coeff_monomial, hTpow n, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial]
      have hiff : Finsupp.single (0 : Fin 1) k = Finsupp.single (0 : Fin 1) n ↔ n = k := by
        constructor
        · intro h; have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) h; simpa using this.symm
        · intro h; subst h; rfl
      by_cases hnk : n = k
      · subst hnk; simp
      · have hne : Finsupp.single (0 : Fin 1) k ≠ Finsupp.single (0 : Fin 1) n := fun h => hnk (hiff.mp h)
        simp [hne, Finsupp.single_eq_of_ne (Ne.symm hnk)]
  have hembP_inj : Function.Injective embP := by
    refine (injective_iff_map_eq_zero _).mpr fun P hP0 => ?_
    ext k
    rw [Polynomial.coeff_zero, ← hembP_coeff P k, hP0, map_zero]
  have hembP_unit : ∀ Q : Polynomial K₀, Q.coeff 0 ≠ 0 → IsUnit (embP Q) := fun Q hQ => by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, hembP_c0]
    exact isUnit_iff_ne_zero.mpr hQ
  -- Step 6: Build `ι : ValRing wM →ₐ[K₀] MvPowerSeries (Fin 1) K₀` via `embP P * (embP Q)⁻¹`!
  let invPS : ∀ Q : Polynomial K₀, Q.coeff 0 ≠ 0 → MvPowerSeries (Fin 1) K₀ :=
    fun Q hQ => ↑(hembP_unit Q hQ).unit⁻¹
  have hinvPS_mul : ∀ (Q : Polynomial K₀) (hQ : Q.coeff 0 ≠ 0),
      embP Q * invPS Q hQ = 1 := fun Q hQ => (hembP_unit Q hQ).mul_val_inv
  have hwd : ∀ (P₁ Q₁ P₂ Q₂ : Polynomial K₀) (hQ₁ : Q₁.coeff 0 ≠ 0) (hQ₂ : Q₂.coeff 0 ≠ 0),
      Polynomial.aeval v P₁ / Polynomial.aeval v Q₁ =
        Polynomial.aeval v P₂ / Polynomial.aeval v Q₂ →
      embP P₁ * invPS Q₁ hQ₁ = embP P₂ * invPS Q₂ hQ₂ := by
    intro P₁ Q₁ P₂ Q₂ hQ₁ hQ₂ heq
    have hQ₁_ne : Q₁ ≠ 0 := fun h => hQ₁ (by simp [h])
    have hQ₂_ne : Q₂ ≠ 0 := fun h => hQ₂ (by simp [h])
    have hq1 : Polynomial.aeval v Q₁ ≠ 0 := fun h => hQ₁_ne (haeval_inj (h.trans (map_zero _).symm))
    have hq2 : Polynomial.aeval v Q₂ ≠ 0 := fun h => hQ₂_ne (haeval_inj (h.trans (map_zero _).symm))
    have hcross : Polynomial.aeval v (P₁ * Q₂) = Polynomial.aeval v (P₂ * Q₁) := by
      simp only [map_mul]; exact (div_eq_div_iff hq1 hq2).mp heq
    have hpoly : P₁ * Q₂ = P₂ * Q₁ := haeval_inj hcross
    have hps : embP P₁ * embP Q₂ = embP P₂ * embP Q₁ := by
      rw [← map_mul, ← map_mul, hpoly]
    calc embP P₁ * invPS Q₁ hQ₁
        = embP P₁ * invPS Q₁ hQ₁ * (embP Q₂ * invPS Q₂ hQ₂) := by rw [hinvPS_mul Q₂ hQ₂, mul_one]
      _ = (embP P₁ * embP Q₂) * (invPS Q₁ hQ₁ * invPS Q₂ hQ₂) := by ring
      _ = (embP P₂ * embP Q₁) * (invPS Q₁ hQ₁ * invPS Q₂ hQ₂) := by rw [hps]
      _ = embP P₂ * (embP Q₁ * invPS Q₁ hQ₁) * invPS Q₂ hQ₂ := by ring
      _ = embP P₂ * invPS Q₂ hQ₂ := by rw [hinvPS_mul Q₁ hQ₁, mul_one]
  let toFun : ValRing wM → MvPowerSeries (Fin 1) K₀ := fun x =>
    let P := Classical.choose (hVal_quot x)
    let Q := Classical.choose (Classical.choose_spec (hVal_quot x))
    let hQ := (Classical.choose_spec (Classical.choose_spec (hVal_quot x))).1
    embP P * invPS Q hQ
  have htoFun_eq : ∀ (x : ValRing wM) (P Q : Polynomial K₀) (hQ : Q.coeff 0 ≠ 0),
      x.1.1 = Polynomial.aeval v P / Polynomial.aeval v Q →
      toFun x = embP P * invPS Q hQ := by
    intro x P Q hQ hx
    exact hwd _ _ P Q (Classical.choose_spec (Classical.choose_spec (hVal_quot x))).1 hQ
      ((Classical.choose_spec (Classical.choose_spec (hVal_quot x))).2.symm.trans hx)
  have hcomm : ∀ c : K₀, toFun (algebraMap K₀ (ValRing wM) c) =
      algebraMap K₀ (MvPowerSeries (Fin 1) K₀) c := by
    intro c
    have hc : (algebraMap K₀ (ValRing wM) c).1.1 =
        Polynomial.aeval (R := K₀) v (Polynomial.C c) / Polynomial.aeval (R := K₀) v 1 := by
      change M.val (algebraMap K₀ M c) = _
      rw [AlgHom.commutes]; simp
    have h1 : invPS 1 (by simp) = 1 := by simpa using hinvPS_mul 1 (by simp)
    have h2 : toFun (algebraMap K₀ (ValRing wM) c) =
        embP (Polynomial.C c) * invPS 1 (by simp) :=
      htoFun_eq (algebraMap K₀ (ValRing wM) c) (Polynomial.C c) 1 (by simp) hc
    rw [h2, h1, mul_one]
    exact Polynomial.aeval_C T c
  let ι : ValRing wM →ₐ[K₀] MvPowerSeries (Fin 1) K₀ :=
    { toFun := toFun
      map_one' := by
        rw [htoFun_eq 1 1 1 (by simp) (by simp)]
        have h1 : invPS 1 (by simp) = 1 := by
          have := hinvPS_mul 1 (by simp)
          simpa using this
        rw [map_one, h1, mul_one]
      map_zero' := by
        rw [htoFun_eq 0 0 1 (by simp) (by simp)]
        simp
      map_add' := fun x₁ x₂ => by
        obtain ⟨P₁, Q₁, hQ₁, hx₁⟩ := hVal_quot x₁
        obtain ⟨P₂, Q₂, hQ₂, hx₂⟩ := hVal_quot x₂
        have hQ₁₂ : (Q₁ * Q₂).coeff 0 ≠ 0 := by
          rw [Polynomial.mul_coeff_zero]; exact mul_ne_zero hQ₁ hQ₂
        have hq1 : Polynomial.aeval v Q₁ ≠ 0 := fun h => hQ₁ (by
          have := haeval_inj (h.trans (map_zero _).symm); simp [this])
        have hq2 : Polynomial.aeval v Q₂ ≠ 0 := fun h => hQ₂ (by
          have := haeval_inj (h.trans (map_zero _).symm); simp [this])
        have hxadd : (x₁ + x₂).1.1 =
            Polynomial.aeval v (P₁ * Q₂ + P₂ * Q₁) / Polynomial.aeval v (Q₁ * Q₂) := by
          change x₁.1.1 + x₂.1.1 = _
          rw [hx₁, hx₂]
          simp only [map_add, map_mul]
          field_simp [hq1, hq2]
        rw [htoFun_eq (x₁ + x₂) _ _ hQ₁₂ hxadd, htoFun_eq x₁ P₁ Q₁ hQ₁ hx₁, htoFun_eq x₂ P₂ Q₂ hQ₂ hx₂]
        have hinv12 : invPS (Q₁ * Q₂) hQ₁₂ = invPS Q₁ hQ₁ * invPS Q₂ hQ₂ := by
          have hmul : embP (Q₁ * Q₂) * (invPS Q₁ hQ₁ * invPS Q₂ hQ₂) = 1 := by
            rw [map_mul]
            calc embP Q₁ * embP Q₂ * (invPS Q₁ hQ₁ * invPS Q₂ hQ₂)
                = (embP Q₁ * invPS Q₁ hQ₁) * (embP Q₂ * invPS Q₂ hQ₂) := by ring
              _ = 1 * 1 := by rw [hinvPS_mul Q₁ hQ₁, hinvPS_mul Q₂ hQ₂]
              _ = 1 := mul_one 1
          have hmul2 := hinvPS_mul (Q₁ * Q₂) hQ₁₂
          calc invPS (Q₁ * Q₂) hQ₁₂
              = invPS (Q₁ * Q₂) hQ₁₂ * (embP (Q₁ * Q₂) * (invPS Q₁ hQ₁ * invPS Q₂ hQ₂)) := by
                rw [hmul, mul_one]
            _ = (embP (Q₁ * Q₂) * invPS (Q₁ * Q₂) hQ₁₂) * (invPS Q₁ hQ₁ * invPS Q₂ hQ₂) := by ring
            _ = invPS Q₁ hQ₁ * invPS Q₂ hQ₂ := by rw [hmul2, one_mul]
        rw [hinv12, map_add, map_mul, map_mul]
        calc (embP P₁ * embP Q₂ + embP P₂ * embP Q₁) * (invPS Q₁ hQ₁ * invPS Q₂ hQ₂)
            = embP P₁ * invPS Q₁ hQ₁ * (embP Q₂ * invPS Q₂ hQ₂) +
              embP P₂ * invPS Q₂ hQ₂ * (embP Q₁ * invPS Q₁ hQ₁) := by ring
          _ = embP P₁ * invPS Q₁ hQ₁ + embP P₂ * invPS Q₂ hQ₂ := by
              rw [hinvPS_mul Q₂ hQ₂, hinvPS_mul Q₁ hQ₁, mul_one, mul_one]
      map_mul' := fun x₁ x₂ => by
        obtain ⟨P₁, Q₁, hQ₁, hx₁⟩ := hVal_quot x₁
        obtain ⟨P₂, Q₂, hQ₂, hx₂⟩ := hVal_quot x₂
        have hQ₁₂ : (Q₁ * Q₂).coeff 0 ≠ 0 := by
          rw [Polynomial.mul_coeff_zero]; exact mul_ne_zero hQ₁ hQ₂
        have hxmul : (x₁ * x₂).1.1 =
            Polynomial.aeval v (P₁ * P₂) / Polynomial.aeval v (Q₁ * Q₂) := by
          change x₁.1.1 * x₂.1.1 = _
          rw [hx₁, hx₂]; simp only [map_mul]; ring
        rw [htoFun_eq (x₁ * x₂) _ _ hQ₁₂ hxmul, htoFun_eq x₁ P₁ Q₁ hQ₁ hx₁, htoFun_eq x₂ P₂ Q₂ hQ₂ hx₂]
        have hinv12 : invPS (Q₁ * Q₂) hQ₁₂ = invPS Q₁ hQ₁ * invPS Q₂ hQ₂ := by
          have hmul : embP (Q₁ * Q₂) * (invPS Q₁ hQ₁ * invPS Q₂ hQ₂) = 1 := by
            rw [map_mul]
            calc embP Q₁ * embP Q₂ * (invPS Q₁ hQ₁ * invPS Q₂ hQ₂)
                = (embP Q₁ * invPS Q₁ hQ₁) * (embP Q₂ * invPS Q₂ hQ₂) := by ring
              _ = 1 * 1 := by rw [hinvPS_mul Q₁ hQ₁, hinvPS_mul Q₂ hQ₂]
              _ = 1 := mul_one 1
          have hmul2 := hinvPS_mul (Q₁ * Q₂) hQ₁₂
          calc invPS (Q₁ * Q₂) hQ₁₂
              = invPS (Q₁ * Q₂) hQ₁₂ * (embP (Q₁ * Q₂) * (invPS Q₁ hQ₁ * invPS Q₂ hQ₂)) := by
                rw [hmul, mul_one]
            _ = (embP (Q₁ * Q₂) * invPS (Q₁ * Q₂) hQ₁₂) * (invPS Q₁ hQ₁ * invPS Q₂ hQ₂) := by ring
            _ = invPS Q₁ hQ₁ * invPS Q₂ hQ₂ := by rw [hmul2, one_mul]
        rw [hinv12, map_mul]; ring
      commutes' := hcomm }
  -- Step 7: Prove injectivity & locality (`wM a < 1 ↔ constantCoeff (ι a) = 0`)!
  refine ⟨ι, ?_, ?_⟩
  · refine (injective_iff_map_eq_zero ι).mpr fun a ha0 => ?_
    obtain ⟨P, Q, hQ, ha_eq⟩ := hVal_quot a
    have hιa : embP P * invPS Q hQ = 0 := by
      simpa [ι, htoFun_eq a P Q hQ ha_eq] using ha0
    have hembP0 : embP P = 0 := by
      have hmul := congrArg (· * embP Q) hιa
      simp only [zero_mul] at hmul
      calc embP P = embP P * (embP Q * invPS Q hQ) := by rw [hinvPS_mul Q hQ, mul_one]
        _ = embP P * invPS Q hQ * embP Q := by ring
        _ = 0 := hmul
    have hP0 : P = 0 := hembP_inj (hembP0.trans (map_zero embP).symm)
    subst hP0
    apply Subtype.ext; apply Subtype.ext
    simpa using ha_eq
  · intro a
    obtain ⟨P, Q, hQ, ha_eq⟩ := hVal_quot a
    have hιa : ι a = embP P * invPS Q hQ := htoFun_eq a P Q hQ ha_eq
    have hQ_ne : Q ≠ 0 := fun h => hQ (by simp [h])
    have hQ_tr : Q.natTrailingDegree = 0 := by
      by_contra hne
      exact hQ (Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (Nat.pos_of_ne_zero hne))
    have hwQ : w (Polynomial.aeval v Q) = 1 := by rw [hw_poly Q hQ_ne, hQ_tr, pow_zero]
    have hinv_c0_ne : MvPowerSeries.constantCoeff (invPS Q hQ) ≠ 0 := by
      intro h0
      have h1 := congrArg MvPowerSeries.constantCoeff (hinvPS_mul Q hQ)
      rw [map_mul, h0, mul_zero, map_one] at h1
      exact zero_ne_one h1
    rw [hιa, map_mul, mul_eq_zero, or_iff_left hinv_c0_ne, hembP_c0]
    change w a.1.1 < 1 ↔ P.coeff 0 = 0
    rw [ha_eq, map_div₀, hwQ, div_one]
    by_cases hP : P = 0
    · subst hP; simp [zero_lt_one]
    · rw [hw_poly P hP]
      constructor
      · intro hlt
        have hd_pos : 0 < P.natTrailingDegree := by
          by_contra h0
          have hd0 : P.natTrailingDegree = 0 := by omega
          rw [hd0, pow_zero] at hlt
          exact lt_irrefl 1 hlt
        exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd_pos
      · intro hc0
        have hd_pos : 0 < P.natTrailingDegree := by
          by_contra h0
          have hd0 : P.natTrailingDegree = 0 := by omega
          have hne := Polynomial.trailingCoeff_ne_zero.mpr hP
          rw [Polynomial.trailingCoeff, hd0] at hne
          exact hne hc0
        exact pow_lt_one₀ zero_le hv_lt hd_pos.ne'

/-- **End-to-End Unconditional $\mathcal{L}_{\mathrm{val}}(t)$-Transfer for Infinite-Depth / Infinite-Stage
Pure Coupled Kuhlmann AS Defect Towers (ALL `p ≥ 2`, ALL `d ≥ 1`, ZERO Custom Axioms!):**
If a witness tuple `x : Fin d → H` lies inside an overfield `M : IntermediateField K₀ H` in which
every finite subset lands in SOME finite stage `K₀(π_N, z_1, ..., z_m)` of a pure coupled Kuhlmann
tower (`kuhlmann_multistep_pure_smooth_1d`), then `M` satisfies `HasLocalPowerSeriesApprox` (hence
`HasIndSmoothCohenApprox`), and EVERY quantifier-free `L_{val}(t)`-formula realized by `x` transfers
unconditionally to `(K₀, v₀, t₀)`! -/
theorem kuhlmann_infinite_coupled_tower_Lval_transfer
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
    (hStages : ∀ (n : ℕ) (b : Fin n → M),
      ∃ (N depth : ℕ) (ε π_N : M) (z : Fin depth → M),
        π_N ≠ 0 ∧ w π_N.1 < 1 ∧ π_N ^ (p ^ N) = ε ∧
        (∀ h0 : 0 < depth, z ⟨0, h0⟩ ^ p - z ⟨0, h0⟩ = ε⁻¹) ∧
        (∀ (j : ℕ) (hj : j + 1 < depth), z ⟨j + 1, hj⟩ ^ p - z ⟨j + 1, hj⟩ = z ⟨j, by omega⟩) ∧
        ∀ i : Fin n, b i ∈ IntermediateField.adjoin K₀ ({π_N} ∪ Set.range z)) :
    ∃ x' : Fin d → K₀, φ.eval v₀ t₀ y x' := by
  classical
  have : CharP M p := ⟨fun n => by
    constructor
    · intro h
      have hH : (n : H) = 0 := by simpa using congrArg Subtype.val h
      exact (CharP.cast_eq_zero_iff H p n).mp hH
    · intro hdvd; apply Subtype.ext
      simpa using (CharP.cast_eq_zero_iff H p n).mpr hdvd⟩
  let wM : Valuation M Γw := w.comap M.val.toRingHom
  have htrivM : ∀ c : K₀, c ≠ 0 → wM (algebraMap K₀ M c) = 1 := fun c hc => by
    change w (M.val (algebraMap K₀ M c)) = 1; rw [AlgHom.commutes]; exact htriv c hc
  have hLocPS : HasLocalPowerSeriesApprox wM htrivM := by
    intro n b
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
    obtain ⟨N, depth, ε, π_N, z, hπ_ne, hπ_lt, hπ_pow, hz0, hz_step, hb_mem⟩ :=
      hStages n (fun j => (b j).1)
    have hsmooth := kuhlmann_multistep_pure_smooth_1d (K₀ := K₀) wM p hπ_ne hπ_lt hπ_pow z hz0 hz_step
    let v_top : M := kuhlmannChainV p N π_N z (Fin.last depth)
    have hv_top_lt : wM v_top < 1 := (hsmooth.2.1 (Fin.last depth)).1
    have hv_top_ne : v_top ≠ 0 := (hsmooth.2.1 (Fin.last depth)).2
    let S : IntermediateField K₀ M := IntermediateField.adjoin K₀ ({v_top} : Set M)
    have hle_S : IntermediateField.adjoin K₀ ({π_N} ∪ Set.range z) ≤ S := by
      rw [IntermediateField.adjoin_le_iff]
      rintro y (rfl | ⟨j, rfl⟩)
      · rw [← hsmooth.1]; exact hsmooth.2.2.2.2.1 0
      · exact hsmooth.2.2.2.2.2 j
    let wS : Valuation S Γw := wM.comap S.val.toRingHom
    let _ : Algebra K₀ (ValRing wS) :=
      RingHom.toAlgebra
        { toFun := fun c => ⟨algebraMap K₀ S c, by
            by_cases hc : c = 0
            · rw [hc, map_zero]; exact (ValRing wS).zero_mem
            · change wM (S.val (algebraMap K₀ S c)) ≤ 1
              rw [AlgHom.commutes]; exact (htrivM c hc).le⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun a₁ a₂ => Subtype.ext (map_mul _ a₁ a₂)
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun a₁ a₂ => Subtype.ext (map_add _ a₁ a₂) }
    obtain ⟨ιS, hιS_inj, hιS_loc⟩ := single_param_dvr_local_ps_embed wM htrivM hv_top_ne hv_top_lt
    let A : Subalgebra K₀ (ValRing wM) :=
      { carrier := { a : ValRing wM | a.1 ∈ S }
        mul_mem' := fun hx hy => S.mul_mem hx hy
        one_mem' := S.one_mem
        add_mem' := fun hx hy => S.add_mem hx hy
        zero_mem' := S.zero_mem
        algebraMap_mem' := fun c => S.algebraMap_mem c }
    let toVS : A →ₐ[K₀] ValRing wS :=
      { toFun := fun a => ⟨⟨a.1.1, a.2⟩, a.1.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    have htoVS_inj : Function.Injective toVS := fun a₁ a₂ h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : ValRing wS => z.1.1) h))
    refine ⟨A, 1, ιS.comp toVS, hιS_inj.comp htoVS_inj, fun a => hιS_loc (toVS a),
      fun j => hle_S (hb_mem j)⟩
  exact nonbirational_overfield_indSmooth_Lval_transfer v₀ vH w htriv p
    ht₀_ne ht₀_lt ht₀_max htH_ne htH_lt htH_max hLargeK₀ hLargeLaurent y x φ hφ
    M hM_x hM_wit hLocPS.toHasIndSmoothCohenApprox

/-- **General Valued-Field Matrix Determinant Unit Criterion (`J ≡ I_m mod m_w ⇒ det J ≡ 1 mod m_w`):**
For ANY valued field `(F, w)` and ANY `m × m` matrix `J : Matrix (Fin m) (Fin m) F` whose
diagonal entries satisfy `w (J i i - 1) < 1` and off-diagonal entries satisfy `w (J i j) < 1`:
`w (J.det - 1) < 1` and `w J.det = 1`! -/
theorem matrix_det_sub_one_lt_one_of_diag_offdiag
    {F : Type*} [Field F] {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation F Γw) {m : ℕ} (J : Matrix (Fin m) (Fin m) F)
    (hdiag : ∀ i : Fin m, w (J i i - 1) < 1)
    (hoff : ∀ i j : Fin m, i ≠ j → w (J i j) < 1) :
    w (J.det - 1) < 1 ∧ w J.det = 1 := by
  classical
  have hdiag_le : ∀ i : Fin m, w (J i i) ≤ 1 := fun i => by
    have hadd : J i i = 1 + (J i i - 1) := by ring
    rw [hadd]
    exact (w.map_add _ _).trans (max_le (by rw [Valuation.map_one]) (hdiag i).le)
  have hall_le : ∀ i j : Fin m, w (J i j) ≤ 1 := fun i j => by
    by_cases hij : i = j
    · subst hij; exact hdiag_le i
    · exact (hoff i j hij).le
  -- Write `J.det = ∏ i, J i i + ∑ σ ≠ 1, sign σ • ∏ i, J (σ i) i`.
  rw [Matrix.det_apply]
  have hsplit : ∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ i : Fin m, J (σ i) i =
      (∏ i : Fin m, J i i) +
      ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))).erase 1,
        Equiv.Perm.sign σ • ∏ i : Fin m, J (σ i) i := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Equiv.Perm (Fin m)))]
    simp
  have hprod_le_one : ∀ (s : Finset (Fin m)) (f : Fin m → Γw),
      (∀ i ∈ s, f i ≤ 1) → ∏ i ∈ s, f i ≤ 1 := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact (mul_le_mul' (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))).trans (by simp)
  have hprod_sub : w ((∏ i : Fin m, J i i) - 1) < 1 := by
    have haux : ∀ s : Finset (Fin m), w ((∏ i ∈ s, J i i) - 1) < 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [zero_lt_one]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have hrew : J a a * (∏ i ∈ s, J i i) - 1 =
            (J a a - 1) * (∏ i ∈ s, J i i) + ((∏ i ∈ s, J i i) - 1) := by ring
        rw [hrew]
        refine (w.map_add _ _).trans_lt (max_lt ?_ ih)
        rw [Valuation.map_mul, map_prod]
        have hp_le : ∏ i ∈ s, w (J i i) ≤ 1 := hprod_le_one s _ fun i _ => hdiag_le i
        exact (mul_le_mul_of_nonneg_left hp_le zero_le).trans_lt (by simpa using hdiag a)
    exact haux Finset.univ
  have hnonid_lt : ∀ σ : Equiv.Perm (Fin m), σ ≠ 1 →
      w (Equiv.Perm.sign σ • ∏ i : Fin m, J (σ i) i) < 1 := by
    intro σ hσ
    have hex : ∃ i₀ : Fin m, σ i₀ ≠ i₀ := by
      by_contra hall
      push Not at hall
      exact hσ (Equiv.ext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hsign_val : w (Equiv.Perm.sign σ • ∏ i : Fin m, J (σ i) i) =
        w (∏ i : Fin m, J (σ i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hneg
      · rw [h1]; simp
      · rw [hneg]; simp
    rw [hsign_val, map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hrest_le : ∏ i ∈ Finset.univ.erase i₀, w (J (σ i) i) ≤ 1 :=
      hprod_le_one _ _ fun i _ => hall_le (σ i) i
    exact (mul_le_mul_of_nonneg_left hrest_le zero_le).trans_lt (by simpa using hoff (σ i₀) i₀ hi₀)
  have hsum_lt : ∀ s : Finset (Equiv.Perm (Fin m)), (1 : Equiv.Perm (Fin m)) ∉ s →
      w (∑ σ ∈ s, Equiv.Perm.sign σ • ∏ i : Fin m, J (σ i) i) < 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp [zero_lt_one]
    | insert σ s hσs ih =>
      intro h1not
      rw [Finset.sum_insert hσs]
      have hσ1 : σ ≠ 1 := fun h => h1not (h ▸ Finset.mem_insert_self σ s)
      have h1s : (1 : Equiv.Perm (Fin m)) ∉ s := fun h => h1not (Finset.mem_insert_of_mem h)
      exact (w.map_add _ _).trans_lt (max_lt (hnonid_lt σ hσ1) (ih h1s))
  have hdet_sub : w ((∑ σ : Equiv.Perm (Fin m),
      Equiv.Perm.sign σ • ∏ i : Fin m, J (σ i) i) - 1) < 1 := by
    rw [hsplit]
    have hrew : (∏ i : Fin m, J i i) +
        (∑ σ ∈ Finset.univ.erase 1, Equiv.Perm.sign σ • ∏ i : Fin m, J (σ i) i) - 1 =
        ((∏ i : Fin m, J i i) - 1) +
        (∑ σ ∈ Finset.univ.erase 1, Equiv.Perm.sign σ • ∏ i : Fin m, J (σ i) i) := by ring
    rw [hrew]
    exact (w.map_add _ _).trans_lt (max_lt hprod_sub (hsum_lt _ (Finset.notMem_erase 1 _)))
  refine ⟨hdet_sub, ?_⟩
  have hrew : (∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ i : Fin m, J (σ i) i) =
      1 + ((∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ i : Fin m, J (σ i) i) - 1) := by
    ring
  conv_lhs => rw [hrew]
  rw [w.map_add_of_distinct_val (by rw [Valuation.map_one]; exact hdet_sub.ne'),
    Valuation.map_one, max_eq_left hdet_sub.le]

/-- Recursive accumulated perturbation sequence `δt : Fin m → F` for an `m`-step perturbed coupled
Kuhlmann tower at stage `N`:
`δt 0 = δ 0`, `δt (j + 1) = δ (j + 1) - ∑_{k < N} (δt j)^{p^k}`. -/
def kuhlmannAccPert {F : Type*} [Ring F] (p N : ℕ) :
    ∀ {m : ℕ} (_δ : Fin m → F), Fin m → F
  | 0, _, i => Fin.elim0 i
  | 1, δ, _ => δ 0
  | m + 2, δ, i =>
    let prev : Fin (m + 1) → F := kuhlmannAccPert p N (fun j : Fin (m + 1) => δ j.castSucc)
    Fin.lastCases (δ (Fin.last (m + 1)) - ∑ k ∈ Finset.range N, (prev (Fin.last m)) ^ (p ^ k)) prev i

private lemma kuhlmannAccPert_zero {F : Type*} [Ring F] (p N : ℕ) :
    ∀ {m : ℕ} (hm : 0 < m) (δ : Fin m → F), kuhlmannAccPert p N δ ⟨0, hm⟩ = δ ⟨0, hm⟩
  | 0, hm, _ => absurd hm (Nat.lt_irrefl 0)
  | 1, _, _ => rfl
  | m + 2, _, δ => by
    have h0 : (⟨0, Nat.zero_lt_succ (m + 1)⟩ : Fin (m + 2)) =
        (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)).castSucc := rfl
    rw [h0, kuhlmannAccPert, Fin.lastCases_castSucc]
    exact kuhlmannAccPert_zero p N (Nat.zero_lt_succ m) (fun j : Fin (m + 1) => δ j.castSucc)

private lemma kuhlmannAccPert_castSucc {F : Type*} [Ring F] (p N : ℕ) :
    ∀ {m : ℕ} (δ : Fin (m + 2) → F) (j : Fin (m + 1)),
      kuhlmannAccPert p N δ j.castSucc =
        kuhlmannAccPert p N (fun i : Fin (m + 1) => δ i.castSucc) j
  | _, δ, j => by simp [kuhlmannAccPert]

private lemma kuhlmannAccPert_succ {F : Type*} [Ring F] (p N : ℕ) :
    ∀ {m : ℕ} (δ : Fin (m + 1) → F) (j : Fin m),
      kuhlmannAccPert p N δ j.succ =
        δ j.succ - ∑ k ∈ Finset.range N, (kuhlmannAccPert p N δ j.castSucc) ^ (p ^ k)
  | 0, _, j => Fin.elim0 j
  | m + 1, δ, j => by
    refine Fin.lastCases ?_ ?_ j
    · rw [Fin.succ_last, kuhlmannAccPert, Fin.lastCases_last, kuhlmannAccPert_castSucc]
    · intro i
      have hs : i.castSucc.succ = i.succ.castSucc := rfl
      rw [hs, kuhlmannAccPert_castSucc, kuhlmannAccPert_castSucc]
      exact kuhlmannAccPert_succ p N (fun r : Fin (m + 1) => δ r.castSucc) i

/-- **Arbitrary-Depth Perturbed Multi-Step Coupled Kuhlmann Standard-Étale Unwinding & $m \times m$
Unit-Jacobian Theorem (ALL `p ≥ 2`, ALL `m ≥ 1`, ALL `N ≥ 1`):**
Let `u : Fin m → F` be ANY `m`-step coupled Kuhlmann tower with integral perturbations `δ : Fin m → F`
(`w (δ j) ≤ 1`, covering BOTH `m_w`-perturbations AND unit perturbations in `ValRing w`!):
- `u 0 ^ p - u 0 = ε⁻¹ + δ 0` (at stage `π_N^{p^N} = ε`, `w π_N < 1`),
- `u (j + 1) ^ p - u (j + 1) = u j + δ (j + 1)`.
Then for `v := kuhlmannChainV p N π_N u` and `δt := kuhlmannAccPert p N δ`:
1. Every accumulated perturbation stays integral (`∀ j, w (δt j) ≤ 1`),
2. Every coordinate satisfies `w (v j) < 1` and `v j ≠ 0`,
3. Every denominator `1 - v j.succ ^ (p - 1) - v j.succ ^ p * δt j` is a **UNIT** in `ValRing w`,
4. Every layer satisfies `v j.castSucc * (1 - v j.succ ^ (p - 1) - v j.succ ^ p * δt j) - v j.succ ^ p = 0`,
5. **Simultaneous $m \times m$ Unit-Jacobian Criterion:** for ANY polynomial realization
   `Δ : Fin m → MvPolynomial (Fin m) (ValRing w)` of `δt` evaluated at `(v 0, ..., v (m - 1))`,
   the $m$-equation coupled polynomial system
   `H_j(V_0, ..., V_{m-1}) := V_j * (1 - V_{j+1}^{p-1} - V_{j+1}^p * Δ_j(V)) - V_{j+1}^p`
   (with `V_m := v_m` the free smooth parameter!) satisfies:
   - `aeval v_head (H j) = 0`,
   - **`J ≡ I_m (mod m_w)`** (`∀ i, w (J i i - 1) < 1` and `∀ i j, i ≠ j → w (J i j) < 1`), AND
   - **`w (J.det - 1) < 1 ∧ w J.det = 1`** (full unit Jacobian determinant for ALL `p ≥ 2`, ALL `m ≥ 1`)! -/
theorem kuhlmann_multistep_perturbed_etale_jacobian
    {F : Type*} [Field F] {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation F Γw) (p : ℕ) [hp : Fact p.Prime] [CharP F p]
    {ε π_N : F} {N m : ℕ}
    (hπ_ne : π_N ≠ 0) (hπ_lt : w π_N < 1) (hπ_pow : π_N ^ (p ^ N) = ε)
    (δ u : Fin m → F)
    (hδ_le : ∀ j : Fin m, w (δ j) ≤ 1)
    (hu0 : ∀ hm : 0 < m, u ⟨0, hm⟩ ^ p - u ⟨0, hm⟩ = ε⁻¹ + δ ⟨0, hm⟩)
    (hu_step : ∀ (j : ℕ) (hj : j + 1 < m),
      u ⟨j + 1, hj⟩ ^ p - u ⟨j + 1, hj⟩ = u ⟨j, by omega⟩ + δ ⟨j + 1, hj⟩) :
    let v : Fin (m + 1) → F := kuhlmannChainV p N π_N u
    let δt : Fin m → F := kuhlmannAccPert p N δ
    (∀ j : Fin m, w (δt j) ≤ 1) ∧
    (∀ j : Fin (m + 1), w (v j) < 1 ∧ v j ≠ 0) ∧
    (∀ j : Fin m, w (1 - v j.succ ^ (p - 1) - v j.succ ^ p * δt j) = 1 ∧
      v j.castSucc * (1 - v j.succ ^ (p - 1) - v j.succ ^ p * δt j) - v j.succ ^ p = 0) ∧
    (∀ (Δ : Fin m → MvPolynomial (Fin m) (ValRing w)),
      let v_head : Fin m → F := fun j => v j.castSucc
      let liftV : MvPolynomial (Fin m) (ValRing w) →+* MvPolynomial (Fin m) F :=
        MvPolynomial.map (ValRing w).subtype
      let V_next : Fin m → MvPolynomial (Fin m) F := fun j =>
        if h : j.1 + 1 < m then MvPolynomial.X ⟨j.1 + 1, h⟩ else MvPolynomial.C (v (Fin.last m))
      let H : Fin m → MvPolynomial (Fin m) F := fun j =>
        MvPolynomial.X j *
          (1 - V_next j ^ (p - 1) - V_next j ^ p * liftV (Δ j)) - V_next j ^ p
      let J : Matrix (Fin m) (Fin m) F := fun i j =>
        MvPolynomial.aeval v_head (MvPolynomial.pderiv j (H i))
      (∀ j : Fin m, MvPolynomial.aeval v_head (liftV (Δ j)) = δt j) →
      (∀ i : Fin m, MvPolynomial.aeval v_head (H i) = 0) ∧
      (∀ i : Fin m, w (J i i - 1) < 1) ∧
      (∀ i j : Fin m, i ≠ j → w (J i j) < 1) ∧
      w (J.det - 1) < 1 ∧ w J.det = 1) := by
  intro v δt
  have hv0 : v 0 = π_N := kuhlmannChainV_zero p N π_N u
  have hsum_le_one : ∀ x : F, w x ≤ 1 → w (∑ k ∈ Finset.range N, x ^ (p ^ k)) ≤ 1 := by
    intro x hx
    have haux : ∀ n : ℕ, w (∑ k ∈ Finset.range n, x ^ (p ^ k)) ≤ 1 := by
      intro n
      induction n with
      | zero => simp [zero_le]
      | succ n ih =>
        rw [Finset.sum_range_succ]
        refine (w.map_add _ _).trans (max_le ih ?_)
        rw [Valuation.map_pow]; exact pow_le_one' hx _
    exact haux N
  -- Step 1: Every `δt j` has `w (δt j) ≤ 1`.
  have hδt_le : ∀ j : Fin m, w (δt j) ≤ 1 := by
    intro ⟨r, hr⟩
    induction r with
    | zero =>
      dsimp only [δt]
      rw [kuhlmannAccPert_zero p N hr δ]
      exact hδ_le ⟨0, hr⟩
    | succ r ih =>
      have hprev := ih (by omega)
      cases m with
      | zero => omega
      | succ m' =>
        have hstep := kuhlmannAccPert_succ p N δ ⟨r, by omega⟩
        change δt ⟨r + 1, hr⟩ = δ ⟨r + 1, hr⟩ - ∑ k ∈ Finset.range N, (δt ⟨r, by omega⟩) ^ (p ^ k) at hstep
        rw [hstep]
        exact (w.map_sub _ _).trans (max_le (hδ_le ⟨r + 1, hr⟩) (hsum_le_one _ hprev))
  -- Step 2: Single-step perturbed Kuhlmann transition lemma.
  have hstep_pert : ∀ {a x d : F}, a ≠ 0 → w a < 1 → w d ≤ 1 →
      x ^ p - x = (a ^ (p ^ N))⁻¹ + d →
      let v_next : F := (x - ∑ k ∈ Finset.range N, (a ^ (p ^ k))⁻¹)⁻¹
      w v_next < 1 ∧ v_next ≠ 0 ∧
        w (1 - v_next ^ (p - 1) - v_next ^ p * d) = 1 ∧
        a * (1 - v_next ^ (p - 1) - v_next ^ p * d) - v_next ^ p = 0 ∧
        x = (v_next ^ (p ^ N))⁻¹ - ∑ k ∈ Finset.range N, d ^ (p ^ k) := by
    intro a x d ha_ne ha_lt hd_le hx v_next
    obtain ⟨hw1_as, hx_pow⟩ := kuhlmann_as_pow_pN_of_perturbed p N hx
    have hainv_gt : 1 < w a⁻¹ := by
      rw [map_inv₀]
      exact (one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr ha_ne))).mpr ha_lt
    have hrhs_gt : 1 < w (a⁻¹ + d) := by
      have hlt : w d < w a⁻¹ := lt_of_le_of_lt hd_le hainv_gt
      rw [w.map_add_of_distinct_val hlt.ne', max_eq_left hlt.le]
      exact hainv_gt
    have ⟨hgt, _, hv_lt⟩ := artinSchreier_pole_forces_val_gt_one w p hw1_as hrhs_gt
    have hsub_ne : x - ∑ k ∈ Finset.range N, (a ^ (p ^ k))⁻¹ ≠ 0 := by
      intro h0; rw [h0, Valuation.map_zero] at hgt; exact not_lt_of_ge zero_le hgt
    have hv_ne : v_next ≠ 0 := inv_ne_zero hsub_ne
    have hp1_ne : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.out.one_lt
    have hvpm1_lt : w (v_next ^ (p - 1)) < 1 := by
      rw [Valuation.map_pow]; exact pow_lt_one₀ zero_le hv_lt hp1_ne
    have hvp_lt : w (v_next ^ p) < 1 := by
      rw [Valuation.map_pow]; exact pow_lt_one₀ zero_le hv_lt hp.out.ne_zero
    have hvpd_lt : w (v_next ^ p * d) < 1 := by
      rw [Valuation.map_mul]
      exact (mul_le_mul_of_nonneg_left hd_le zero_le).trans_lt (by simpa using hvp_lt)
    have hsmall_lt : w (v_next ^ (p - 1) + v_next ^ p * d) < 1 :=
      (w.map_add _ _).trans_lt (max_lt hvpm1_lt hvpd_lt)
    have hden_unit : w (1 - v_next ^ (p - 1) - v_next ^ p * d) = 1 := by
      have hrew : 1 - v_next ^ (p - 1) - v_next ^ p * d = 1 + -(v_next ^ (p - 1) + v_next ^ p * d) := by ring
      rw [hrew, w.map_add_of_distinct_val (by rw [Valuation.map_one, Valuation.map_neg]; exact hsmall_lt.ne'),
        Valuation.map_one, Valuation.map_neg, max_eq_left hsmall_lt.le]
    have hmul_eq : a * (1 - v_next ^ (p - 1) - v_next ^ p * d) - v_next ^ p = 0 := by
      have h1 : (v_next⁻¹) ^ p - v_next⁻¹ = a⁻¹ + d := by simpa [v_next] using hw1_as
      have hvp : v_next ^ p = v_next ^ (p - 1) * v_next := by
        rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
      have hsub : 1 - v_next ^ (p - 1) = v_next ^ p * ((v_next⁻¹) ^ p - v_next⁻¹) := by
        rw [mul_sub, ← mul_pow, mul_inv_cancel₀ hv_ne, one_pow, hvp, mul_assoc,
          mul_inv_cancel₀ hv_ne, mul_one]
      have h2 : 1 - v_next ^ (p - 1) - v_next ^ p * d = v_next ^ p * a⁻¹ := by
        rw [hsub, h1]; ring
      rw [h2]
      calc a * (v_next ^ p * a⁻¹) - v_next ^ p
          = (a * a⁻¹) * v_next ^ p - v_next ^ p := by ring
        _ = 1 * v_next ^ p - v_next ^ p := by rw [mul_inv_cancel₀ ha_ne]
        _ = 0 := by ring
    have hx_inv : x = (v_next ^ (p ^ N))⁻¹ - ∑ k ∈ Finset.range N, d ^ (p ^ k) := by
      rw [hx_pow, ← inv_pow]
      dsimp only [v_next]; rw [inv_inv]
    exact ⟨hv_lt, hv_ne, hden_unit, hmul_eq, hx_inv⟩
  -- Step 3: Induction on `r ≤ m` establishing all coordinate valuations & relations!
  have hall : ∀ (r : ℕ) (hr : r ≤ m),
      (w (v ⟨r, by omega⟩) < 1 ∧ v ⟨r, by omega⟩ ≠ 0) ∧
      (∀ (j : ℕ) (hj : j < r),
        w (1 - v ⟨j + 1, by omega⟩ ^ (p - 1) - v ⟨j + 1, by omega⟩ ^ p * δt ⟨j, by omega⟩) = 1 ∧
        v ⟨j, by omega⟩ * (1 - v ⟨j + 1, by omega⟩ ^ (p - 1) -
          v ⟨j + 1, by omega⟩ ^ p * δt ⟨j, by omega⟩) - v ⟨j + 1, by omega⟩ ^ p = 0 ∧
        u ⟨j, by omega⟩ = (v ⟨j + 1, by omega⟩ ^ (p ^ N))⁻¹ -
          ∑ k ∈ Finset.range N, (δt ⟨j, by omega⟩) ^ (p ^ k)) := by
    intro r
    induction r with
    | zero =>
      intro hr
      refine ⟨?_, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
      have h0 : (⟨0, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
      rw [h0, hv0]
      exact ⟨hπ_lt, hπ_ne⟩
    | succ r ih =>
      intro hr
      obtain ⟨⟨hvr_lt, hvr_ne⟩, hprev⟩ := ih (by omega)
      have hu_eq : u ⟨r, by omega⟩ ^ p - u ⟨r, by omega⟩ =
          (v ⟨r, by omega⟩ ^ (p ^ N))⁻¹ + δt ⟨r, by omega⟩ := by
        cases r with
        | zero =>
          have h0 : (⟨0, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
          rw [h0, hv0, hπ_pow]
          dsimp only [δt]
          rw [kuhlmannAccPert_zero p N (by omega) δ]
          exact hu0 (by omega)
        | succ r' =>
          cases m with
          | zero => omega
          | succ m' =>
            have hstep_δ := kuhlmannAccPert_succ p N δ ⟨r', by omega⟩
            change δt ⟨r' + 1, by omega⟩ = δ ⟨r' + 1, by omega⟩ -
              ∑ k ∈ Finset.range N, (δt ⟨r', by omega⟩) ^ (p ^ k) at hstep_δ
            rw [hu_step r' (by omega), (hprev r' (Nat.lt_succ_self r')).2.2, hstep_δ]
            ring
      have hv_next_eq : v ⟨r + 1, by omega⟩ =
          (u ⟨r, by omega⟩ - ∑ k ∈ Finset.range N, (v ⟨r, by omega⟩ ^ (p ^ k))⁻¹)⁻¹ :=
        kuhlmannChainV_succ p N π_N u ⟨r, by omega⟩
      have hst := hstep_pert hvr_ne hvr_lt (hδt_le ⟨r, by omega⟩) hu_eq
      rw [← hv_next_eq] at hst
      obtain ⟨hv1_lt, hv1_ne, hden, hmul_eq, hu_inv⟩ := hst
      refine ⟨⟨hv1_lt, hv1_ne⟩, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hprev j hlt
      · exact ⟨hden, hmul_eq, hu_inv⟩
  have hv_all : ∀ j : Fin (m + 1), w (v j) < 1 ∧ v j ≠ 0 := fun j =>
    (hall j.1 (Nat.le_of_lt_succ j.2)).1
  have hrel_all : ∀ j : Fin m,
      w (1 - v j.succ ^ (p - 1) - v j.succ ^ p * δt j) = 1 ∧
      v j.castSucc * (1 - v j.succ ^ (p - 1) - v j.succ ^ p * δt j) - v j.succ ^ p = 0 := fun j => by
    have h := (hall m le_rfl).2 j.1 j.2
    exact ⟨h.1, h.2.1⟩
  refine ⟨hδt_le, hv_all, hrel_all, ?_⟩
  -- Step 4: Verify `H i = 0`, `J ≡ I_m (mod m_w)`, and `det J ≡ 1 (mod m_w)`!
  intro Δ v_head liftV V_next H J hΔ_eval
  have hV_next_eval : ∀ i : Fin m, MvPolynomial.aeval v_head (V_next i) = v i.succ := by
    intro i
    dsimp only [V_next]
    by_cases h : i.1 + 1 < m
    · simp only [h, ↓reduceDIte, MvPolynomial.aeval_X, v_head]
      rfl
    · simp only [h, ↓reduceDIte, MvPolynomial.aeval_C]
      have hlast : i.succ = Fin.last m := Fin.ext (by dsimp; omega)
      rw [hlast]; rfl
  have hH_eval : ∀ i : Fin m, MvPolynomial.aeval v_head (H i) = 0 := by
    intro i
    dsimp only [H]
    simp only [map_sub, map_mul, map_one, map_pow, MvPolynomial.aeval_X, hV_next_eval i, hΔ_eval i]
    exact (hrel_all i).2
  -- Key valuation bound: `aeval v_head (liftV Q) ∈ ValRing w` for EVERY `Q : MvPolynomial (Fin m) (ValRing w)`!
  have haeval_lift_le : ∀ Q : MvPolynomial (Fin m) (ValRing w),
      w (MvPolynomial.aeval v_head (liftV Q)) ≤ 1 := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c =>
      simp only [liftV, MvPolynomial.map_C, MvPolynomial.aeval_C]
      exact c.2
    | add q₁ q₂ ih₁ ih₂ =>
      simp only [map_add]
      exact (w.map_add _ _).trans (max_le ih₁ ih₂)
    | mul_X q r ih =>
      simp only [liftV, map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X]
      exact (mul_le_mul' ih (hv_all r.castSucc).1.le).trans (by simp)
  -- Commutativity of `pderiv` with `MvPolynomial.map` (`liftV`)!
  have hpderiv_lift : ∀ (j : Fin m) (Q : MvPolynomial (Fin m) (ValRing w)),
      MvPolynomial.pderiv j (liftV Q) = liftV (MvPolynomial.pderiv j Q) := by
    intro j Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp [liftV]
    | add q₁ q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | mul_X q r ih =>
      simp only [liftV, map_mul, MvPolynomial.map_X, Derivation.leibniz, MvPolynomial.pderiv_X,
        smul_eq_mul, ih, map_add]
      by_cases hrj : r = j
      · subst hrj; simp [Pi.single_eq_same]
      · simp [Pi.single_eq_of_ne hrj]
  -- Evaluate `pderiv j (V_next i ^ p) = 0` in `CharP F p`!
  have hpderiv_pow_p : ∀ (j : Fin m) (P : MvPolynomial (Fin m) F),
      MvPolynomial.pderiv j (P ^ p) = 0 := by
    intro j P
    have hpow := Derivation.leibniz_pow (MvPolynomial.pderiv (R := F) j) P p
    rw [hpow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  -- Evaluate `J i j` explicitly!
  have hpderiv_V_next : ∀ (i j : Fin m),
      MvPolynomial.aeval v_head (MvPolynomial.pderiv j (V_next i)) =
        if j.1 = i.1 + 1 then 1 else 0 := by
    intro i j
    dsimp only [V_next]
    by_cases h : i.1 + 1 < m
    · simp only [h, ↓reduceDIte, MvPolynomial.pderiv_X]
      by_cases hji : (⟨i.1 + 1, h⟩ : Fin m) = j
      · have hval : j.1 = i.1 + 1 := (congrArg Fin.val hji).symm
        rw [hji, Pi.single_eq_same, map_one]; simp [hval]
      · have hval : j.1 ≠ i.1 + 1 := fun heq => hji (Fin.ext heq.symm)
        rw [Pi.single_eq_of_ne hji, map_zero]; simp [hval]
    · simp only [h, ↓reduceDIte, MvPolynomial.pderiv_C, map_zero]
      have hne : j.1 ≠ i.1 + 1 := by omega
      simp [hne]
  have hJ_formula : ∀ i j : Fin m,
      J i j =
        (if i = j then 1 - v i.succ ^ (p - 1) - v i.succ ^ p * δt i else 0) +
        v i.castSucc * (-(if j.1 = i.1 + 1 then ((p - 1 : ℕ) : F) * v i.succ ^ (p - 2) else 0) -
          v i.succ ^ p * MvPolynomial.aeval v_head (liftV (MvPolynomial.pderiv j (Δ i)))) := by
    intro i j
    dsimp only [J, H]
    rw [map_sub, hpderiv_pow_p j (V_next i), sub_zero, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [MvPolynomial.pderiv_X, map_add, map_mul, map_mul]
    have hXij : MvPolynomial.aeval v_head (Pi.single (M := fun _ => MvPolynomial (Fin m) F) j 1 i) =
        if i = j then 1 else 0 := by
      by_cases hij : i = j
      · subst hij; rw [Pi.single_eq_same, map_one]; simp
      · rw [Pi.single_eq_of_ne hij, map_zero]; simp [hij]
    have hbr_eval : MvPolynomial.aeval v_head
        (1 - V_next i ^ (p - 1) - V_next i ^ p * liftV (Δ i)) =
        1 - v i.succ ^ (p - 1) - v i.succ ^ p * δt i := by
      simp only [map_sub, map_one, map_pow, map_mul, hV_next_eval i, hΔ_eval i]
    have hbr_deriv : MvPolynomial.aeval v_head
        (MvPolynomial.pderiv j (1 - V_next i ^ (p - 1) - V_next i ^ p * liftV (Δ i))) =
        -(if j.1 = i.1 + 1 then ((p - 1 : ℕ) : F) * v i.succ ^ (p - 2) else 0) -
          v i.succ ^ p * MvPolynomial.aeval v_head (liftV (MvPolynomial.pderiv j (Δ i))) := by
      have hp1 : MvPolynomial.pderiv j (1 - V_next i ^ (p - 1) - V_next i ^ p * liftV (Δ i)) =
          -((p - 1) • (V_next i ^ (p - 2) * MvPolynomial.pderiv j (V_next i))) -
          V_next i ^ p * liftV (MvPolynomial.pderiv j (Δ i)) := by
        rw [map_sub, map_sub, Derivation.map_one_eq_zero, zero_sub, Derivation.leibniz_pow,
          smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hpderiv_pow_p j (V_next i),
          mul_zero, add_zero, hpderiv_lift j (Δ i)]
        rfl
      rw [hp1]
      simp only [map_sub, map_neg, map_mul, map_pow, map_natCast, hV_next_eval i, hpderiv_V_next i j,
        nsmul_eq_mul]
      by_cases hji : j.1 = i.1 + 1
      · simp only [hji, ↓reduceIte, mul_one]
      · simp [hji]
    rw [hXij, hbr_eval, hbr_deriv, MvPolynomial.aeval_X]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]; ring
    · simp only [hij, ↓reduceIte, zero_add]; ring
  have hsecond_lt : ∀ i j : Fin m,
      w (v i.castSucc * (-(if j.1 = i.1 + 1 then ((p - 1 : ℕ) : F) * v i.succ ^ (p - 2) else 0) -
        v i.succ ^ p * MvPolynomial.aeval v_head (liftV (MvPolynomial.pderiv j (Δ i))))) < 1 := by
    intro i j
    rw [Valuation.map_mul]
    have hterm1_le : w (-(if j.1 = i.1 + 1 then ((p - 1 : ℕ) : F) * v i.succ ^ (p - 2) else 0)) ≤ 1 := by
      rw [Valuation.map_neg]
      by_cases hji : j.1 = i.1 + 1
      · simp only [hji, ↓reduceIte, Valuation.map_mul, Valuation.map_pow]
        have hnat_le : w ((p - 1 : ℕ) : F) ≤ 1 := by
          have h1 : ∀ k : ℕ, w (k : F) ≤ 1 := fun k => by
            induction k with
            | zero => simp [zero_le]
            | succ k ihk => rw [Nat.cast_succ]; exact (w.map_add _ _).trans (max_le ihk (by rw [Valuation.map_one]))
          exact h1 (p - 1)
        exact (mul_le_mul' hnat_le (pow_le_one' (hv_all i.succ).1.le _)).trans (by simp)
      · simp [hji, zero_le]
    have hterm2_le : w (v i.succ ^ p * MvPolynomial.aeval v_head (liftV (MvPolynomial.pderiv j (Δ i)))) ≤ 1 := by
      rw [Valuation.map_mul, Valuation.map_pow]
      exact (mul_le_mul' (pow_le_one' (hv_all i.succ).1.le p) (haeval_lift_le _)).trans (by simp)
    have hbr_le : w (-(if j.1 = i.1 + 1 then ((p - 1 : ℕ) : F) * v i.succ ^ (p - 2) else 0) -
        v i.succ ^ p * MvPolynomial.aeval v_head (liftV (MvPolynomial.pderiv j (Δ i)))) ≤ 1 :=
      (w.map_sub _ _).trans (max_le hterm1_le hterm2_le)
    exact (mul_le_mul_of_nonneg_left hbr_le zero_le).trans_lt (by simpa using (hv_all i.castSucc).1)
  have hJ_diag : ∀ i : Fin m, w (J i i - 1) < 1 := by
    intro i
    rw [hJ_formula i i]
    simp only [↓reduceIte]
    have hrew : 1 - v i.succ ^ (p - 1) - v i.succ ^ p * δt i +
        v i.castSucc * (-(if i.1 = i.1 + 1 then ((p - 1 : ℕ) : F) * v i.succ ^ (p - 2) else 0) -
          v i.succ ^ p * MvPolynomial.aeval v_head (liftV (MvPolynomial.pderiv i (Δ i)))) - 1 =
        -(v i.succ ^ (p - 1) + v i.succ ^ p * δt i) +
        v i.castSucc * (-(if i.1 = i.1 + 1 then ((p - 1 : ℕ) : F) * v i.succ ^ (p - 2) else 0) -
          v i.succ ^ p * MvPolynomial.aeval v_head (liftV (MvPolynomial.pderiv i (Δ i)))) := by ring
    rw [hrew]
    refine (w.map_add _ _).trans_lt (max_lt ?_ (hsecond_lt i i))
    rw [Valuation.map_neg]
    refine (w.map_add _ _).trans_lt (max_lt ?_ ?_)
    · rw [Valuation.map_pow]
      exact pow_lt_one₀ zero_le (hv_all i.succ).1 (Nat.sub_ne_zero_of_lt hp.out.one_lt)
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact (mul_le_mul_of_nonneg_left (hδt_le i) zero_le).trans_lt
        (by simpa using pow_lt_one₀ zero_le (hv_all i.succ).1 hp.out.ne_zero)
  have hJ_off : ∀ i j : Fin m, i ≠ j → w (J i j) < 1 := by
    intro i j hij
    rw [hJ_formula i j]
    simp only [hij, ↓reduceIte, zero_add]
    exact hsecond_lt i j
  have ⟨hdet_sub, hdet_eq⟩ := matrix_det_sub_one_lt_one_of_diag_offdiag w J hJ_diag hJ_off
  exact ⟨hH_eval, hJ_diag, hJ_off, hdet_sub, hdet_eq⟩

/-- Total degree of a multivariate exponent `e : Fin s →₀ ℕ`. -/
def mvTotalDeg {s : ℕ} (e : Fin s →₀ ℕ) : ℕ := ∑ i : Fin s, e i

private lemma mvTotalDeg_add {s : ℕ} (a b : Fin s →₀ ℕ) :
    mvTotalDeg (a + b) = mvTotalDeg a + mvTotalDeg b := by
  simp [mvTotalDeg, Finset.sum_add_distrib]

private lemma eq_zero_of_mvTotalDeg_eq_zero {s : ℕ} {e : Fin s →₀ ℕ} (h : mvTotalDeg e = 0) :
    e = 0 := by
  ext i; exact (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)

/-- **Constructive Multivariate Banach Contraction Fixed-Point Theorem in `MvPowerSeries (Fin s) K₀`:**
For ANY commutative ring `K₀`, ANY dimensions `m, s : ℕ`, and ANY operator
`G : (Fin m → MvPowerSeries (Fin s) K₀) → (Fin m → MvPowerSeries (Fin s) K₀)` that preserves zero
constant terms (`hzero`) and strictly increases total-degree agreement by at least `+1` on every step
(`hstep`), iterating `G^[n] 0` converges coefficientwise to a **UNIQUE** fixed point
`v : Fin m → MvPowerSeries (Fin s) K₀` with `∀ i, constantCoeff (v i) = 0` and `G v = v`! -/
theorem mvPowerSeries_contraction_fixedPoint
    {K₀ : Type u} [CommRing K₀] {m s : ℕ}
    (G : (Fin m → MvPowerSeries (Fin s) K₀) → (Fin m → MvPowerSeries (Fin s) K₀))
    (hzero : ∀ a : Fin m → MvPowerSeries (Fin s) K₀,
      (∀ i, MvPowerSeries.constantCoeff (a i) = 0) →
      ∀ i, MvPowerSeries.constantCoeff (G a i) = 0)
    (hstep : ∀ (d : ℕ) (a b : Fin m → MvPowerSeries (Fin s) K₀),
      (∀ i, MvPowerSeries.constantCoeff (a i) = 0) →
      (∀ i, MvPowerSeries.constantCoeff (b i) = 0) →
      (∀ i e, mvTotalDeg e < d → MvPowerSeries.coeff e (a i) = MvPowerSeries.coeff e (b i)) →
      ∀ i e, mvTotalDeg e < d + 1 → MvPowerSeries.coeff e (G a i) = MvPowerSeries.coeff e (G b i)) :
    ∃! v : Fin m → MvPowerSeries (Fin s) K₀,
      (∀ i, MvPowerSeries.constantCoeff (v i) = 0) ∧ G v = v := by
  have hiter_c0 : ∀ (n : ℕ) (i : Fin m), MvPowerSeries.constantCoeff (G^[n] 0 i) = 0 := by
    intro n
    induction n with
    | zero => intro i; simp
    | succ n ih =>
      intro i
      rw [Function.iterate_succ_apply']
      exact hzero _ ih i
  have hiter_stab : ∀ (d n₁ n₂ : ℕ), d ≤ n₁ → d ≤ n₂ →
      ∀ (i : Fin m) (e : Fin s →₀ ℕ), mvTotalDeg e < d →
        MvPowerSeries.coeff e (G^[n₁] 0 i) = MvPowerSeries.coeff e (G^[n₂] 0 i) := by
    intro d
    induction d with
    | zero => intro _ _ _ _ _ _ h; exact absurd h (Nat.not_lt_zero _)
    | succ d ih =>
      intro n₁ n₂ hn₁ hn₂ i e he
      obtain ⟨k₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n₁ ≠ 0)
      obtain ⟨k₂, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n₂ ≠ 0)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hstep d _ _ (hiter_c0 k₁) (hiter_c0 k₂) (ih k₁ k₂ (by omega) (by omega)) i e he
  let v : Fin m → MvPowerSeries (Fin s) K₀ := fun i e =>
    MvPowerSeries.coeff e (G^[mvTotalDeg e + 1] 0 i)
  have hv_c0 : ∀ i, MvPowerSeries.constantCoeff (v i) = 0 := by
    intro i
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    change MvPowerSeries.coeff (0 : Fin s →₀ ℕ) (G^[mvTotalDeg (0 : Fin s →₀ ℕ) + 1] 0 i) = 0
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hiter_c0 _ i
  have hv_agree : ∀ (d n : ℕ), d ≤ n →
      ∀ (i : Fin m) (e : Fin s →₀ ℕ), mvTotalDeg e < d →
        MvPowerSeries.coeff e (v i) = MvPowerSeries.coeff e (G^[n] 0 i) := by
    intro d n hdn i e he
    change MvPowerSeries.coeff e (G^[mvTotalDeg e + 1] 0 i) = MvPowerSeries.coeff e (G^[n] 0 i)
    exact hiter_stab (mvTotalDeg e + 1) (mvTotalDeg e + 1) n le_rfl (by omega) i e (Nat.lt_succ_self _)
  have hGv : G v = v := by
    funext i; ext e
    let d := mvTotalDeg e
    have h1 := hstep d v (G^[d] 0) hv_c0 (hiter_c0 d) (hv_agree d d le_rfl) i e (Nat.lt_succ_self d)
    rw [h1, ← Function.iterate_succ_apply' G d 0]
    rfl
  refine ⟨v, ⟨hv_c0, hGv⟩, ?_⟩
  intro w ⟨hw_c0, hGw⟩
  have huniq : ∀ (d : ℕ) (i : Fin m) (e : Fin s →₀ ℕ), mvTotalDeg e < d →
      MvPowerSeries.coeff e (w i) = MvPowerSeries.coeff e (v i) := by
    intro d
    induction d with
    | zero => intro _ _ h; exact absurd h (Nat.not_lt_zero _)
    | succ d ih =>
      intro i e he
      rw [← hGw, ← hGv]
      exact hstep d w v hw_c0 hv_c0 ih i e he
  funext i; ext e
  exact huniq (mvTotalDeg e + 1) i e (Nat.lt_succ_self _)

private lemma mvPS_mul_agree_step {K₀ : Type u} [CommRing K₀] {s : ℕ}
    {d : ℕ} {x₁ x₂ y₁ y₂ : MvPowerSeries (Fin s) K₀}
    (hx₁ : MvPowerSeries.constantCoeff x₁ = 0) (hx₂ : MvPowerSeries.constantCoeff x₂ = 0)
    (hy₁ : MvPowerSeries.constantCoeff y₁ = 0) (hy₂ : MvPowerSeries.constantCoeff y₂ = 0)
    (hx : ∀ e, mvTotalDeg e < d → MvPowerSeries.coeff e x₁ = MvPowerSeries.coeff e x₂)
    (hy : ∀ e, mvTotalDeg e < d → MvPowerSeries.coeff e y₁ = MvPowerSeries.coeff e y₂) :
    ∀ e, mvTotalDeg e < d + 1 → MvPowerSeries.coeff e (x₁ * y₁) = MvPowerSeries.coeff e (x₂ * y₂) := by
  intro e he
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ab hab => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  by_cases ha : ab.1 = 0
  · simp only [ha, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hx₁, hx₂, zero_mul]
  · by_cases hb : ab.2 = 0
    · simp only [hb, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hy₁, hy₂, mul_zero]
    · have ha_pos : 0 < mvTotalDeg ab.1 :=
        Nat.pos_of_ne_zero fun h0 => ha (eq_zero_of_mvTotalDeg_eq_zero h0)
      have hb_pos : 0 < mvTotalDeg ab.2 :=
        Nat.pos_of_ne_zero fun h0 => hb (eq_zero_of_mvTotalDeg_eq_zero h0)
      have hsum : mvTotalDeg ab.1 + mvTotalDeg ab.2 = mvTotalDeg e := by rw [← mvTotalDeg_add, hab]
      rw [hx ab.1 (by omega), hy ab.2 (by omega)]

private lemma mvPS_mul_agree_right_m {K₀ : Type u} [CommRing K₀] {s : ℕ}
    {d : ℕ} {x₁ x₂ y₁ y₂ : MvPowerSeries (Fin s) K₀}
    (hy₁ : MvPowerSeries.constantCoeff y₁ = 0) (hy₂ : MvPowerSeries.constantCoeff y₂ = 0)
    (hx : ∀ e, mvTotalDeg e < d → MvPowerSeries.coeff e x₁ = MvPowerSeries.coeff e x₂)
    (hy : ∀ e, mvTotalDeg e < d + 1 → MvPowerSeries.coeff e y₁ = MvPowerSeries.coeff e y₂) :
    ∀ e, mvTotalDeg e < d + 1 → MvPowerSeries.coeff e (x₁ * y₁) = MvPowerSeries.coeff e (x₂ * y₂) := by
  intro e he
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ab hab => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  by_cases hb : ab.2 = 0
  · simp only [hb, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hy₁, hy₂, mul_zero]
  · have hb_pos : 0 < mvTotalDeg ab.2 :=
      Nat.pos_of_ne_zero fun h0 => hb (eq_zero_of_mvTotalDeg_eq_zero h0)
    have hsum : mvTotalDeg ab.1 + mvTotalDeg ab.2 = mvTotalDeg e := by rw [← mvTotalDeg_add, hab]
    rw [hx ab.1 (by omega), hy ab.2 (by omega)]

private lemma mvPS_pow_agree_step {K₀ : Type u} [CommRing K₀] {s : ℕ}
    {d : ℕ} {x₁ x₂ : MvPowerSeries (Fin s) K₀}
    (hx₁ : MvPowerSeries.constantCoeff x₁ = 0) (hx₂ : MvPowerSeries.constantCoeff x₂ = 0)
    (hx : ∀ e, mvTotalDeg e < d → MvPowerSeries.coeff e x₁ = MvPowerSeries.coeff e x₂) :
    ∀ k : ℕ, 2 ≤ k → ∀ e, mvTotalDeg e < d + 1 →
      MvPowerSeries.coeff e (x₁ ^ k) = MvPowerSeries.coeff e (x₂ ^ k)
  | 0, hk, _, _ => absurd hk (by omega)
  | 1, hk, _, _ => absurd hk (by omega)
  | 2, _, e, he => by
    rw [pow_two, pow_two]
    exact mvPS_mul_agree_step hx₁ hx₂ hx₁ hx₂ hx hx e he
  | k + 3, _, e, he => by
    rw [pow_succ, pow_succ]
    have hpow_c0 : ∀ y : MvPowerSeries (Fin s) K₀, MvPowerSeries.constantCoeff y = 0 →
        MvPowerSeries.constantCoeff (y ^ (k + 2)) = 0 := fun y hy => by
      rw [map_pow, hy, zero_pow (by omega)]
    exact mvPS_mul_agree_step (hpow_c0 x₁ hx₁) (hpow_c0 x₂ hx₂) hx₁ hx₂
      (fun e' he' => mvPS_pow_agree_step hx₁ hx₂ hx (k + 2) (by omega) e' (Nat.lt_succ_of_lt he'))
      hx e he

private lemma mvPS_pow_agree_same {K₀ : Type u} [CommRing K₀] {s : ℕ}
    {d : ℕ} {x₁ x₂ : MvPowerSeries (Fin s) K₀}
    (hx : ∀ e, mvTotalDeg e < d → MvPowerSeries.coeff e x₁ = MvPowerSeries.coeff e x₂) :
    ∀ k : ℕ, ∀ e, mvTotalDeg e < d → MvPowerSeries.coeff e (x₁ ^ k) = MvPowerSeries.coeff e (x₂ ^ k)
  | 0, e, _ => by simp
  | k + 1, e, he => by
    rw [pow_succ, pow_succ, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have hsum : mvTotalDeg ab.1 + mvTotalDeg ab.2 = mvTotalDeg e := by rw [← mvTotalDeg_add, hab]
    rw [mvPS_pow_agree_same hx k ab.1 (by omega), hx ab.2 (by omega)]

/-- **Constructive Multivariate Power-Series Solution of the $m$-Step Perturbed Coupled Kuhlmann System
(ALL Primes `p ≥ 2`, ALL Depths `m ≥ 1`, ALL Stages `N : ℕ`):**
Inside `MvPowerSeries (Fin (m + 1)) K₀` (with `T₀` representing the free smooth coordinate `v_m`
and `T₁, ..., T_m` representing the independent perturbation coordinates `X_1, ..., X_m`, where layer
`j` has perturbation `δ_j = d_j * X_j` with `d_j` an arbitrary fixed power series, e.g. `d_j = 1` or
`d_j = v_0^{p^N}`), the $m$-equation coupled Kuhlmann system
`v_j * (1 - v_{j+1}^{p-1} - v_{j+1}^p * δt_j(v, X)) - v_{j+1}^p = 0` (`j : Fin m`, `v_m = T₀`)
admits a **CONSTRUCTIVE UNIQUE SOLUTION** `v : Fin m → MvPowerSeries (Fin (m + 1)) K₀` with zero
constant terms (`∀ j, constantCoeff (v j) = 0`)! -/
theorem mvPowerSeries_coupled_kuhlmann_lift
    {K₀ : Type u} [CommRing K₀] (p : ℕ) [hp : Fact p.Prime] (m N : ℕ)
    (δ_op : (Fin m → MvPowerSeries (Fin (m + 1)) K₀) → Fin m → MvPowerSeries (Fin (m + 1)) K₀)
    (hδ_agree : ∀ (d : ℕ) (a b : Fin m → MvPowerSeries (Fin (m + 1)) K₀),
      (∀ i, MvPowerSeries.constantCoeff (a i) = 0) →
      (∀ i, MvPowerSeries.constantCoeff (b i) = 0) →
      (∀ i e, mvTotalDeg e < d → MvPowerSeries.coeff e (a i) = MvPowerSeries.coeff e (b i)) →
      ∀ i e, mvTotalDeg e < d → MvPowerSeries.coeff e (δ_op a i) = MvPowerSeries.coeff e (δ_op b i)) :
    let v_next : (Fin m → MvPowerSeries (Fin (m + 1)) K₀) → Fin m → MvPowerSeries (Fin (m + 1)) K₀ :=
      fun a j => if h : j.1 + 1 < m then a ⟨j.1 + 1, h⟩ else MvPowerSeries.X 0
    ∃! v : Fin m → MvPowerSeries (Fin (m + 1)) K₀,
      (∀ j : Fin m, MvPowerSeries.constantCoeff (v j) = 0) ∧
      ∀ j : Fin m,
        v j * (1 - v_next v j ^ (p - 1) -
          v_next v j ^ p * kuhlmannAccPert p N (δ_op v) j) - v_next v j ^ p = 0 := by
  intro v_next
  let G : (Fin m → MvPowerSeries (Fin (m + 1)) K₀) → Fin m → MvPowerSeries (Fin (m + 1)) K₀ :=
    fun a j =>
      v_next a j ^ p + a j * (v_next a j ^ (p - 1) +
        v_next a j ^ p * kuhlmannAccPert p N (δ_op a) j)
  have hvn_c0 : ∀ (a : Fin m → MvPowerSeries (Fin (m + 1)) K₀),
      (∀ i, MvPowerSeries.constantCoeff (a i) = 0) →
      ∀ j : Fin m, MvPowerSeries.constantCoeff (v_next a j) = 0 := by
    intro a ha j
    dsimp only [v_next]
    split_ifs with h
    · exact ha ⟨j.1 + 1, h⟩
    · exact MvPowerSeries.constantCoeff_X 0
  have hG_zero : ∀ (a : Fin m → MvPowerSeries (Fin (m + 1)) K₀),
      (∀ i, MvPowerSeries.constantCoeff (a i) = 0) →
      ∀ j : Fin m, MvPowerSeries.constantCoeff (G a j) = 0 := by
    intro a ha j
    dsimp only [G]
    rw [map_add, map_pow, hvn_c0 a ha j, zero_pow hp.out.ne_zero, zero_add, map_mul, ha j, zero_mul]
  -- Accumulated perturbation `kuhlmannAccPert p N (δ_op a)` preserves degree `< d` agreement!
  have hacc_agree : ∀ (d : ℕ) (a b : Fin m → MvPowerSeries (Fin (m + 1)) K₀),
      (∀ i, MvPowerSeries.constantCoeff (a i) = 0) →
      (∀ i, MvPowerSeries.constantCoeff (b i) = 0) →
      (∀ i e, mvTotalDeg e < d → MvPowerSeries.coeff e (a i) = MvPowerSeries.coeff e (b i)) →
      ∀ i e, mvTotalDeg e < d →
        MvPowerSeries.coeff e (kuhlmannAccPert p N (δ_op a) i) =
        MvPowerSeries.coeff e (kuhlmannAccPert p N (δ_op b) i) := by
    intro d a b ha hb hab ⟨r, hr⟩
    induction r with
    | zero =>
      intro e he
      rw [kuhlmannAccPert_zero p N hr (δ_op a), kuhlmannAccPert_zero p N hr (δ_op b)]
      exact hδ_agree d a b ha hb hab ⟨0, hr⟩ e he
    | succ r ih =>
      intro e he
      cases m with
      | zero => omega
      | succ m' =>
        have h1 := kuhlmannAccPert_succ p N (δ_op a) ⟨r, by omega⟩
        have h2 := kuhlmannAccPert_succ p N (δ_op b) ⟨r, by omega⟩
        change kuhlmannAccPert p N (δ_op a) ⟨r + 1, hr⟩ = _ at h1
        change kuhlmannAccPert p N (δ_op b) ⟨r + 1, hr⟩ = _ at h2
        rw [h1, h2, map_sub, map_sub, map_sum, map_sum]
        congr 1
        · exact hδ_agree d a b ha hb hab ⟨r + 1, hr⟩ e he
        · refine Finset.sum_congr rfl fun k _ => ?_
          exact mvPS_pow_agree_same (ih (by omega)) (p ^ k) e he
  have hG_step : ∀ (d : ℕ) (a b : Fin m → MvPowerSeries (Fin (m + 1)) K₀),
      (∀ i, MvPowerSeries.constantCoeff (a i) = 0) →
      (∀ i, MvPowerSeries.constantCoeff (b i) = 0) →
      (∀ i e, mvTotalDeg e < d → MvPowerSeries.coeff e (a i) = MvPowerSeries.coeff e (b i)) →
      ∀ j e, mvTotalDeg e < d + 1 → MvPowerSeries.coeff e (G a j) = MvPowerSeries.coeff e (G b j) := by
    intro d a b ha hb hab j e he
    have hvn_agree : ∀ e', mvTotalDeg e' < d →
        MvPowerSeries.coeff e' (v_next a j) = MvPowerSeries.coeff e' (v_next b j) := by
      intro e' he'
      dsimp only [v_next]
      split_ifs with h
      · exact hab ⟨j.1 + 1, h⟩ e' he'
      · rfl
    have hvn_p_agree : ∀ e', mvTotalDeg e' < d + 1 →
        MvPowerSeries.coeff e' (v_next a j ^ p) = MvPowerSeries.coeff e' (v_next b j ^ p) :=
      mvPS_pow_agree_step (hvn_c0 a ha j) (hvn_c0 b hb j) hvn_agree p hp.out.two_le
    have hvn_pm1_c0 : ∀ c : Fin m → MvPowerSeries (Fin (m + 1)) K₀,
        (∀ i, MvPowerSeries.constantCoeff (c i) = 0) →
        MvPowerSeries.constantCoeff (v_next c j ^ (p - 1)) = 0 := fun c hc => by
      rw [map_pow, hvn_c0 c hc j, zero_pow (Nat.sub_ne_zero_of_lt hp.out.one_lt)]
    have hvn_p_c0 : ∀ c : Fin m → MvPowerSeries (Fin (m + 1)) K₀,
        (∀ i, MvPowerSeries.constantCoeff (c i) = 0) →
        MvPowerSeries.constantCoeff (v_next c j ^ p) = 0 := fun c hc => by
      rw [map_pow, hvn_c0 c hc j, zero_pow hp.out.ne_zero]
    dsimp only [G]
    rw [map_add, map_add, hvn_p_agree e he]
    congr 1
    rw [mul_add, mul_add, map_add, map_add]
    congr 1
    · exact mvPS_mul_agree_step (ha j) (hb j) (hvn_pm1_c0 a ha) (hvn_pm1_c0 b hb)
        (hab j) (mvPS_pow_agree_same hvn_agree (p - 1)) e he
    · have hprod_c0 : ∀ c : Fin m → MvPowerSeries (Fin (m + 1)) K₀,
          (∀ i, MvPowerSeries.constantCoeff (c i) = 0) →
          MvPowerSeries.constantCoeff (v_next c j ^ p * kuhlmannAccPert p N (δ_op c) j) = 0 := fun c hc => by
        rw [map_mul, hvn_p_c0 c hc, zero_mul]
      have hprod_agree : ∀ e', mvTotalDeg e' < d →
          MvPowerSeries.coeff e' (v_next a j ^ p * kuhlmannAccPert p N (δ_op a) j) =
          MvPowerSeries.coeff e' (v_next b j ^ p * kuhlmannAccPert p N (δ_op b) j) := by
        intro e' he'
        rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun ab' hab' => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab'
        have hsum : mvTotalDeg ab'.1 + mvTotalDeg ab'.2 = mvTotalDeg e' := by rw [← mvTotalDeg_add, hab']
        rw [hvn_p_agree ab'.1 (by omega), hacc_agree d a b ha hb hab j ab'.2 (by omega)]
      exact mvPS_mul_agree_step (ha j) (hb j) (hprod_c0 a ha) (hprod_c0 b hb) (hab j) hprod_agree e he
  obtain ⟨v, ⟨hv_c0, hGv⟩, hv_uniq⟩ := mvPowerSeries_contraction_fixedPoint G hG_zero hG_step
  have hiff : ∀ w : Fin m → MvPowerSeries (Fin (m + 1)) K₀,
      G w = w ↔ ∀ j : Fin m,
        w j * (1 - v_next w j ^ (p - 1) -
          v_next w j ^ p * kuhlmannAccPert p N (δ_op w) j) - v_next w j ^ p = 0 := by
    intro w
    constructor
    · intro h j
      have hj := congrFun h j
      dsimp only [G] at hj
      calc w j * (1 - v_next w j ^ (p - 1) -
            v_next w j ^ p * kuhlmannAccPert p N (δ_op w) j) - v_next w j ^ p
          = w j - (v_next w j ^ p + w j * (v_next w j ^ (p - 1) +
            v_next w j ^ p * kuhlmannAccPert p N (δ_op w) j)) := by ring
        _ = w j - w j := by rw [hj]
        _ = 0 := sub_self _
    · intro h
      funext j
      have hj := h j
      dsimp only [G]
      calc v_next w j ^ p + w j * (v_next w j ^ (p - 1) +
            v_next w j ^ p * kuhlmannAccPert p N (δ_op w) j)
          = w j - (w j * (1 - v_next w j ^ (p - 1) -
            v_next w j ^ p * kuhlmannAccPert p N (δ_op w) j) - v_next w j ^ p) := by ring
        _ = w j - 0 := by rw [hj]
        _ = w j := sub_zero _
  refine ⟨v, ⟨hv_c0, (hiff v).mp hGv⟩, fun w ⟨hw_c0, hw_eq⟩ => hv_uniq w ⟨hw_c0, (hiff w).mpr hw_eq⟩⟩

/-- **Sharp Polar-Perturbation Overtake Boundary for Multi-Step Coupled Kuhlmann Towers (Stubborn S3):**
In a 2-step perturbed coupled Kuhlmann tower `u_0^p - u_0 = π_N^{-p^N} + δ_0`,
`u_1^p - u_1 = u_0 + δ_1`:
whereas `w (δ_0) ≤ 1` guarantees integral accumulated perturbations `w (δt_j) ≤ 1` at ALL stages `N`,
as soon as `w (δ_0) > 1` (even an arbitrarily tiny pole!), for every stage `N ≥ 1` where
`w (π_N)⁻¹ < w (δ_0) ^ (p ^ N)` and `w (δ_1) < w (δ_0) ^ (p ^ (N - 1))`, the accumulated Layer-2
perturbation `δt_1 := δ_1 - ∑_{k < N} δ_0^{p^k}` has exact valuation `w (δt_1) = w (δ_0)^{p^{N-1}}`
and **STRICTLY OVERTAKES** Layer 2's base pole `v_1⁻¹` (`w v_1⁻¹ < w δt_1`)! -/
theorem kuhlmann_multistep_polar_perturbation_overtake
    {F : Type*} [Field F] {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation F Γw) (p : ℕ) [hp : Fact p.Prime] [CharP F p]
    {π_N u₀ δ₀ δ₁ : F} {N : ℕ} (hN : 1 ≤ N)
    (hπ_ne : π_N ≠ 0) (hπ_lt : w π_N < 1)
    (hδ₀_gt : 1 < w δ₀)
    (hδ₀_lt_pi : w δ₀ < w π_N⁻¹)
    (hδ₁_lt : w δ₁ < w δ₀ ^ (p ^ (N - 1)))
    (hover : w π_N⁻¹ < w δ₀ ^ (p ^ N))
    (hu₀ : u₀ ^ p - u₀ = (π_N ^ (p ^ N))⁻¹ + δ₀) :
    let e_N : F := ∑ k ∈ Finset.range N, (π_N ^ (p ^ k))⁻¹
    let v₁ : F := (u₀ - e_N)⁻¹
    let δt₁ : F := δ₁ - ∑ k ∈ Finset.range N, δ₀ ^ (p ^ k)
    w v₁ < 1 ∧ w δt₁ = w δ₀ ^ (p ^ (N - 1)) ∧ w v₁⁻¹ < w δt₁ := by
  intro e_N v₁ δt₁
  obtain ⟨hw₁_as, _⟩ := kuhlmann_as_pow_pN_of_perturbed p N hu₀
  have hπinv_gt : 1 < w π_N⁻¹ := by
    rw [map_inv₀]
    exact (one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hπ_ne))).mpr hπ_lt
  have hrhs_val : w (π_N⁻¹ + δ₀) = w π_N⁻¹ := by
    rw [w.map_add_of_distinct_val hδ₀_lt_pi.ne', max_eq_left hδ₀_lt_pi.le]
  have ⟨hgt, hvpow, hv₁_lt⟩ := artinSchreier_pole_forces_val_gt_one w p hw₁_as (hrhs_val ▸ hπinv_gt)
  rw [hrhs_val] at hvpow
  -- Valuation of `∑_{k < N} δ₀^{p^k}` equals its top term `w δ₀ ^ (p ^ (N - 1))`!
  have hsum_val : w (∑ k ∈ Finset.range N, δ₀ ^ (p ^ k)) = w δ₀ ^ (p ^ (N - 1)) := by
    have hpow_strict : ∀ a b : ℕ, a < b → w δ₀ ^ (p ^ a) < w δ₀ ^ (p ^ b) := by
      intro a b hab
      have hlt_exp : p ^ a < p ^ b := Nat.pow_lt_pow_right hp.out.one_lt hab
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hlt_exp
      rw [hr, add_assoc, pow_add]
      have h1lt : (1 : Γw) < w δ₀ ^ (r + 1) := one_lt_pow₀ hδ₀_gt (Nat.succ_ne_zero r)
      have hpos : 0 < w δ₀ ^ (p ^ a) := pow_pos (zero_lt_one.trans hδ₀_gt) _
      calc w δ₀ ^ (p ^ a) = w δ₀ ^ (p ^ a) * 1 := (mul_one _).symm
        _ < w δ₀ ^ (p ^ a) * w δ₀ ^ (r + 1) := mul_lt_mul_of_pos_left h1lt hpos
    have hN_eq : N = (N - 1) + 1 := (Nat.sub_add_cancel hN).symm
    conv_lhs => rw [hN_eq]
    rw [Finset.sum_range_succ]
    have hrest_lt : ∀ m : ℕ, m ≤ N - 1 →
        w (∑ k ∈ Finset.range m, δ₀ ^ (p ^ k)) < w δ₀ ^ (p ^ (N - 1)) := by
      intro m
      induction m with
      | zero => intro _; simp [pow_pos (zero_lt_one.trans hδ₀_gt)]
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ]
        refine (w.map_add _ _).trans_lt (max_lt (ih (by omega)) ?_)
        rw [Valuation.map_pow]
        exact hpow_strict m (N - 1) (by omega)
    have hlt := hrest_lt (N - 1) le_rfl
    rw [w.map_add_of_distinct_val (by rw [Valuation.map_pow]; exact hlt.ne),
      Valuation.map_pow, max_eq_right hlt.le]
  have hδt₁_val : w δt₁ = w δ₀ ^ (p ^ (N - 1)) := by
    dsimp only [δt₁]
    rw [sub_eq_add_neg, w.map_add_of_distinct_val
        (by rw [Valuation.map_neg, hsum_val]; exact hδ₁_lt.ne),
      Valuation.map_neg, hsum_val, max_eq_right hδ₁_lt.le]
  refine ⟨hv₁_lt, hδt₁_val, ?_⟩
  -- Since `w (v₁⁻¹)^p = w π_N⁻¹ < w δ₀^{p^N} = (w δ₀^{p^{N-1}})^p = (w δt₁)^p`, we get `w v₁⁻¹ < w δt₁`!
  rw [hδt₁_val]
  have hv₁inv_pow : w v₁⁻¹ ^ p = w π_N⁻¹ := by simpa [v₁, inv_inv] using hvpow
  by_contra hge
  push Not at hge
  have hpow_ge : (w δ₀ ^ (p ^ (N - 1))) ^ p ≤ w v₁⁻¹ ^ p := pow_le_pow_left' hge p
  rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hN, hv₁inv_pow] at hpow_ge
  exact not_lt_of_ge hpow_ge hover

end MultiStepCoupledKuhlmannUnwinding

/-! ## Section 2: Ferocious Defect Absolute $K_0$-Unwinding & Sharp Non-Polar Trichotomy -/

section FerociousAbsoluteUnwinding

private lemma natCast_val_le_one {F : Type*} [Field F] {Γw : Type*}
    [LinearOrderedCommGroupWithZero Γw] (w : Valuation F Γw) :
    ∀ k : ℕ, w (k : F) ≤ 1
  | 0 => by simp [zero_le]
  | k + 1 => by
    rw [Nat.cast_succ]
    exact (w.map_add _ _).trans (max_le (natCast_val_le_one w k) (by rw [Valuation.map_one]))

private lemma natCast_val_eq_one_of_not_dvd {F : Type*} [Field F] {Γw : Type*}
    [LinearOrderedCommGroupWithZero Γw] (w : Valuation F Γw) (p : ℕ) [hp : Fact p.Prime]
    [CharP F p] {k : ℕ} (hndvd : ¬ p ∣ k) : w (k : F) = 1 := by
  have hk_ne : (k : F) ≠ 0 := fun h0 => hndvd ((CharP.cast_eq_zero_iff F p k).mp h0)
  have hcast : ∀ n : ℕ, ((n : F) ^ p) = (n : F) := by
    intro n; induction n with
    | zero => simp [zero_pow hp.out.ne_zero]
    | succ n ih => rw [Nat.cast_succ, add_pow_char, one_pow, ih]
  have hw_pow : w (k : F) ^ p = w (k : F) := by rw [← Valuation.map_pow, hcast k]
  have hw0 : w (k : F) ≠ 0 := (Valuation.ne_zero_iff w).mpr hk_ne
  have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.out.one_lt
  have h1eq : w (k : F) ^ (p - 1) = 1 := mul_right_cancel₀ hw0 (by
    rw [← pow_succ, Nat.sub_add_cancel hp.out.pos, one_mul]; exact hw_pow)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (pow_lt_one₀ zero_le hlt hp1).ne h1eq
  · exact (one_lt_pow₀ hgt hp1).ne' h1eq

private lemma val_pow_sub_one_lt_one {F : Type*} [Field F] {Γw : Type*}
    [LinearOrderedCommGroupWithZero Γw] (w : Valuation F Γw) {U : F} (hU : w (U - 1) < 1) :
    ∀ n : ℕ, w (U ^ n - 1) < 1
  | 0 => by simp [zero_lt_one]
  | n + 1 => by
    have hU_le : w U ≤ 1 := by
      have h1 : U = 1 + (U - 1) := by ring
      rw [h1]; exact (w.map_add _ _).trans (max_le (by rw [Valuation.map_one]) hU.le)
    have hrew : U ^ (n + 1) - 1 = U * (U ^ n - 1) + (U - 1) := by rw [pow_succ']; ring
    rw [hrew]
    refine (w.map_add _ _).trans_lt (max_lt ?_ hU)
    rw [Valuation.map_mul]
    exact (mul_le_mul_of_nonneg_right hU_le zero_le).trans_lt (by simpa using val_pow_sub_one_lt_one w hU n)

private lemma val_sum_lt_one_fin {F : Type*} [Field F] {Γw : Type*}
    [LinearOrderedCommGroupWithZero Γw] (w : Valuation F Γw) {k : ℕ} (f : Fin k → F)
    (hf : ∀ i : Fin k, w (f i) < 1) : w (∑ i : Fin k, f i) < 1 := by
  have haux : ∀ s : Finset (Fin k), w (∑ i ∈ s, f i) < 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [zero_lt_one]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (w.map_add _ _).trans_lt (max_lt (hf a) ih)
  exact haux Finset.univ

private lemma val_sum_lt_of_forall_fin {F : Type*} [Field F] {Γw : Type*}
    [LinearOrderedCommGroupWithZero Γw] (w : Valuation F Γw) {k : ℕ} (f : Fin k → F)
    {γ : Γw} (hγ : 0 < γ) (hf : ∀ i : Fin k, w (f i) < γ) : w (∑ i : Fin k, f i) < γ := by
  have haux : ∀ s : Finset (Fin k), w (∑ i ∈ s, f i) < γ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hγ
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (w.map_add _ _).trans_lt (max_lt (hf a) ih)
  exact haux Finset.univ

/-- **Positive Bézout Witness (`a * m = b * p + 1` with `1 ≤ a`):**
For every prime `p` and `m : ℕ` with `¬ p ∣ m`, there exist `a, b : ℕ` with `1 ≤ a` and
`a * m = b * p + 1`. -/
theorem exists_bezout_pos (p : ℕ) [hp : Fact p.Prime] {m : ℕ} (hndvd : ¬ p ∣ m) :
    ∃ a b : ℕ, 1 ≤ a ∧ a * m = b * p + 1 := by
  have hmZ : (m : ZMod p) ≠ 0 := fun h0 => hndvd ((ZMod.natCast_eq_zero_iff m p).mp h0)
  have hinv_ne : (m : ZMod p)⁻¹ ≠ 0 := inv_ne_zero hmZ
  let a : ℕ := ((m : ZMod p)⁻¹).val
  have ha_pos : 1 ≤ a := by
    have ha0 : a ≠ 0 := fun h0 => hinv_ne (by
      have := ZMod.natCast_zmod_val ((m : ZMod p)⁻¹)
      rw [show ((m : ZMod p)⁻¹).val = 0 from h0, Nat.cast_zero] at this
      exact this.symm)
    omega
  have hamZ : ((a * m : ℕ) : ZMod p) = 1 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ hmZ]
  have hmod : (a * m) % p = 1 := by
    have h1 := congrArg ZMod.val hamZ
    rw [ZMod.val_natCast, ZMod.val_one] at h1
    exact h1
  refine ⟨a, (a * m) / p, ha_pos, ?_⟩
  have hdiv := Nat.div_add_mod (a * m) p
  rw [hmod] at hdiv
  linarith

/-- **Unified Bézout Standard-Étale Unwinding Master Theorem (ALL `p ≥ 2`, ALL `m ≥ 1` with `p ∤ m`):**
Suppose `π, v ∈ m_w \ {0}` and `U ∈ 1 + m_w` satisfy `v^p = π^m * U`, and let `a ≥ 1, b ≥ 0`
be a Bézout pair `a * m = b * p + 1`. Setting the single Bézout uniformizer `s := v^a / π^b`:
1. `w s < 1`, `s ≠ 0`, `w s ^ p = w π`, and `w s ^ m = w v`;
2. Exact monomial parameterization `π = s^p * U^(-a)` and `v = s^m * U^(-b)`;
3. For **ANY** finite unit-perturbation equation `U = 1 + ∑_{i < k} α_i * s^{e_i} * U^{-q_i}`
   (`w (α_i) ≤ 1`, `e_i ≥ 1`, `q_i : ℤ`, handling BOTH positive AND negative `q_i`!) and ANY
   `Q : ℕ` with `∀ i, q_i ≤ Q`: the explicit polynomial
   `G(T) := T^{Q+1} - T^Q - ∑_{i < k} (α_i * s^{e_i}) * T^{(Q - q_i).toNat}` satisfies
   - `G.eval U = 0`, AND
   - **UNCONDITIONAL UNIT JACOBIAN `w (G.derivative.eval U - 1) < 1` AND `w (G.derivative.eval U) = 1`**
     for ALL primes `p ≥ 2` and ALL `Q : ℕ` (because `(Q + 1) - Q = 1` identically in every char `p`!)! -/
theorem ferocious_bezout_standard_etale_master
    {F : Type*} [Field F] {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation F Γw) (p : ℕ)
    {m a b : ℕ} (hm : 1 ≤ m) (ha : 1 ≤ a) (hbez : a * m = b * p + 1)
    {π v U : F} (hπ_ne : π ≠ 0) (hπ_lt : w π < 1)
    (hv_ne : v ≠ 0)
    (hU_sub : w (U - 1) < 1)
    (hrel : v ^ p = π ^ m * U) :
    let s : F := v ^ a / π ^ b
    w U = 1 ∧ U ≠ 0 ∧
    w s < 1 ∧ s ≠ 0 ∧ w s ^ p = w π ∧ w s ^ m = w v ∧
    π = s ^ p * U ^ (-(a : ℤ)) ∧ v = s ^ m * U ^ (-(b : ℤ)) ∧
    ∀ {k : ℕ} (α : Fin k → F) (e : Fin k → ℕ) (q : Fin k → ℤ) (Q : ℕ),
      (∀ i : Fin k, w (α i) ≤ 1) →
      (∀ i : Fin k, 1 ≤ e i) →
      (∀ i : Fin k, q i ≤ (Q : ℤ)) →
      U = 1 + ∑ i : Fin k, α i * s ^ (e i) * U ^ (-q i) →
      let G : Polynomial F :=
        Polynomial.X ^ (Q + 1) - Polynomial.X ^ Q -
          ∑ i : Fin k, Polynomial.C (α i * s ^ (e i)) * Polynomial.X ^ ((Q : ℤ) - q i).toNat
      G.eval U = 0 ∧ w (G.derivative.eval U - 1) < 1 ∧ w (G.derivative.eval U) = 1 := by
  intro s
  have hU_val : w U = 1 := by
    have h1 : U = 1 + (U - 1) := by ring
    rw [h1, w.map_add_of_distinct_val (by rw [Valuation.map_one]; exact hU_sub.ne'),
      Valuation.map_one, max_eq_left hU_sub.le]
  have hU_ne : U ≠ 0 := fun h0 => by rw [h0, Valuation.map_zero] at hU_val; exact zero_ne_one hU_val
  have hs_ne : s ≠ 0 := div_ne_zero (pow_ne_zero a hv_ne) (pow_ne_zero b hπ_ne)
  have hsp : s ^ p = π * U ^ a := by
    dsimp only [s]
    rw [div_pow, ← pow_mul, mul_comm a p, pow_mul, hrel, mul_pow, ← pow_mul, mul_comm m a, hbez,
      pow_add, pow_one, ← pow_mul]
    have hπb : π ^ (b * p) ≠ 0 := pow_ne_zero _ hπ_ne
    calc π ^ (b * p) * π * U ^ a / π ^ (b * p)
        = (π ^ (b * p) * (π * U ^ a)) / π ^ (b * p) := by ring
      _ = π * U ^ a := mul_div_cancel_left₀ _ hπb
  have hsm : s ^ m = v * U ^ b := by
    dsimp only [s]
    rw [div_pow, ← pow_mul, hbez, pow_add, pow_one, ← pow_mul]
    have hπbm : π ^ (b * m) = v ^ (b * p) * (U ^ b)⁻¹ := by
      have h1 : (v ^ p) ^ b = (π ^ m * U) ^ b := congrArg (· ^ b) hrel
      rw [← pow_mul, mul_pow, ← pow_mul, mul_comm p b, mul_comm m b] at h1
      have hUb : U ^ b ≠ 0 := pow_ne_zero b hU_ne
      calc π ^ (b * m) = (π ^ (b * m) * U ^ b) * (U ^ b)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hUb, mul_one]
        _ = v ^ (b * p) * (U ^ b)⁻¹ := by rw [← h1]
    rw [hπbm]
    have hvbp : v ^ (b * p) ≠ 0 := pow_ne_zero _ hv_ne
    have hUb : U ^ b ≠ 0 := pow_ne_zero b hU_ne
    field_simp [hvbp, hUb]
  have hwsp : w s ^ p = w π := by
    rw [← Valuation.map_pow, hsp, Valuation.map_mul, Valuation.map_pow, hU_val, one_pow, mul_one]
  have hwsm : w s ^ m = w v := by
    rw [← Valuation.map_pow, hsm, Valuation.map_mul, Valuation.map_pow, hU_val, one_pow, mul_one]
  have hs_lt : w s < 1 := by
    by_contra hge; push Not at hge
    have : 1 ≤ w π := by rw [← hwsp]; exact one_le_pow₀ hge
    exact not_lt_of_ge this hπ_lt
  have hπ_param : π = s ^ p * U ^ (-(a : ℤ)) := by
    rw [hsp, zpow_neg, zpow_natCast, mul_assoc, mul_inv_cancel₀ (pow_ne_zero a hU_ne), mul_one]
  have hv_param : v = s ^ m * U ^ (-(b : ℤ)) := by
    rw [hsm, zpow_neg, zpow_natCast, mul_assoc, mul_inv_cancel₀ (pow_ne_zero b hU_ne), mul_one]
  refine ⟨hU_val, hU_ne, hs_lt, hs_ne, hwsp, hwsm, hπ_param, hv_param, ?_⟩
  intro k α e q Q hα_le he_pos hq_le hU_eq G
  have hG_eval : G.eval U = 0 := by
    dsimp only [G]
    rw [Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_pow,
      Polynomial.eval_X, ← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom]
    have hsum_eq : ∑ i : Fin k,
        (Polynomial.C (α i * s ^ (e i)) * Polynomial.X ^ ((Q : ℤ) - q i).toNat).eval U =
        U ^ Q * ∑ i : Fin k, α i * s ^ (e i) * U ^ (-q i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have hnn : 0 ≤ (Q : ℤ) - q i := sub_nonneg.mpr (hq_le i)
      have hzpow : U ^ ((Q : ℤ) - q i).toNat = U ^ Q * U ^ (-q i) := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hnn, sub_eq_add_neg, zpow_add₀ hU_ne, zpow_natCast]
      rw [hzpow]; ring
    rw [hsum_eq, pow_succ]
    calc U ^ Q * U - U ^ Q - U ^ Q * ∑ i : Fin k, α i * s ^ (e i) * U ^ (-q i)
        = U ^ Q * (U - (1 + ∑ i : Fin k, α i * s ^ (e i) * U ^ (-q i))) := by ring
      _ = U ^ Q * (U - U) := by rw [← hU_eq]
      _ = 0 := by rw [sub_self, mul_zero]
  -- Compute `G.derivative.eval U - 1` and bound every term strictly below `1`!
  have hG_deriv : G.derivative.eval U =
      (((Q + 1 : ℕ) : F) * U ^ Q - (Q : F) * U ^ (Q - 1)) -
      ∑ i : Fin k, α i * s ^ (e i) *
        ((((Q : ℤ) - q i).toNat : F) * U ^ (((Q : ℤ) - q i).toNat - 1)) := by
    dsimp only [G]
    rw [Polynomial.derivative_sub, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_X_pow, map_sum, Polynomial.eval_sub, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_X, Nat.add_sub_cancel,
      ← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have hmain_sub : w (((((Q + 1 : ℕ) : F) * U ^ Q - (Q : F) * U ^ (Q - 1))) - 1) < 1 := by
    cases Q with
    | zero =>
      simp [zero_lt_one]
    | succ Q' =>
      simp only [Nat.add_sub_cancel]
      have hrew : ((Q' + 1 + 1 : ℕ) : F) * U ^ (Q' + 1) - ((Q' + 1 : ℕ) : F) * U ^ Q' - 1 =
          U ^ Q' * ((Q' + 1 + 1 : ℕ) : F) * (U - 1) + (U ^ Q' - 1) := by
        rw [pow_succ]; push_cast; ring
      rw [hrew]
      refine (w.map_add _ _).trans_lt (max_lt ?_ (val_pow_sub_one_lt_one w hU_sub Q'))
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, hU_val, one_pow, one_mul]
      exact (mul_le_mul_of_nonneg_right (natCast_val_le_one w _) zero_le).trans_lt (by simpa using hU_sub)
  have hpert_lt : w (∑ i : Fin k, α i * s ^ (e i) *
      ((((Q : ℤ) - q i).toNat : F) * U ^ (((Q : ℤ) - q i).toNat - 1))) < 1 := by
    refine val_sum_lt_one_fin w _ fun i => ?_
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
      hU_val, one_pow, mul_one]
    have hse_lt : w s ^ (e i) < 1 := pow_lt_one₀ zero_le hs_lt (by have := he_pos i; omega)
    have h1 : w (α i) * w s ^ (e i) < 1 :=
      (mul_le_mul_of_nonneg_right (hα_le i) zero_le).trans_lt (by simpa using hse_lt)
    exact (mul_le_mul_of_nonneg_left (natCast_val_le_one w _) zero_le).trans_lt (by simpa using h1)
  have hderiv_sub : w (G.derivative.eval U - 1) < 1 := by
    rw [hG_deriv]
    have hrew : ((((Q + 1 : ℕ) : F) * U ^ Q - (Q : F) * U ^ (Q - 1)) -
        ∑ i : Fin k, α i * s ^ (e i) *
          ((((Q : ℤ) - q i).toNat : F) * U ^ (((Q : ℤ) - q i).toNat - 1))) - 1 =
        ((((Q + 1 : ℕ) : F) * U ^ Q - (Q : F) * U ^ (Q - 1)) - 1) -
        ∑ i : Fin k, α i * s ^ (e i) *
          ((((Q : ℤ) - q i).toNat : F) * U ^ (((Q : ℤ) - q i).toNat - 1)) := by ring
    rw [hrew]
    exact (w.map_sub _ _).trans_lt (max_lt hmain_sub hpert_lt)
  have hderiv_unit : w (G.derivative.eval U) = 1 := by
    have hrew : G.derivative.eval U = 1 + (G.derivative.eval U - 1) := by ring
    rw [hrew, w.map_add_of_distinct_val (by rw [Valuation.map_one]; exact hderiv_sub.ne'),
      Valuation.map_one, max_eq_left hderiv_sub.le]
  have _ := hm
  have _ := ha
  exact ⟨hG_eval, hderiv_sub, hderiv_unit⟩

/-- **Corollary A — Higher-Order Polar Ferocious Absolute $K_0$-Unwinding (ALL `p ≥ 2`, ALL `p ∤ m`):**
For ANY higher-order polar ferocious equation with transcendental perturbation `X₁ ∈ ValRing w`:
`z^p + ∑_{j=1}^{p-1} c_j * π^{r_j} * z^j = π^{-m} + π^M * X₁` (`1 ≤ m`, `¬ p ∣ m`, `w π < 1`,
`w (c_j) ≤ 1`, `w X₁ ≤ 1`):
setting `v := z⁻¹ ∈ m_w`, `U := v^p / π^m`, and Bézout uniformizer `s := v^a / π^b` (`a*m = b*p + 1`),
yields an explicit standard-étale polynomial `G(U) = 0` with **unit Jacobian `w (G'(U) - 1) < 1`**! -/
theorem ferocious_polar_higher_order_etale_unwind
    {F : Type*} [Field F] {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation F Γw) (p : ℕ) [hp : Fact p.Prime]
    {m M : ℕ} (hm : 1 ≤ m) (hndvd : ¬ p ∣ m)
    (r : Fin (p - 1) → ℕ) (c : Fin (p - 1) → F)
    {π z X₁ : F} (hπ_ne : π ≠ 0) (hπ_lt : w π < 1)
    (hc_le : ∀ j : Fin (p - 1), w (c j) ≤ 1)
    (hX₁_le : w X₁ ≤ 1)
    (hferoc : z ^ p + ∑ j : Fin (p - 1), c j * π ^ (r j) * z ^ (j.1 + 1) = (π ^ m)⁻¹ + π ^ M * X₁) :
    ∃ (a b : ℕ) (s U : F) (G : Polynomial F),
      1 ≤ a ∧ a * m = b * p + 1 ∧
      w z⁻¹ < 1 ∧ w s < 1 ∧ w (U - 1) < 1 ∧
      π = s ^ p * U ^ (-(a : ℤ)) ∧ z⁻¹ = s ^ m * U ^ (-(b : ℤ)) ∧
      G.eval U = 0 ∧ w (G.derivative.eval U - 1) < 1 ∧ w (G.derivative.eval U) = 1 := by
  obtain ⟨a, b, ha, hbez⟩ := exists_bezout_pos p hndvd
  have hπm_lt : w (π ^ m) < 1 := by
    rw [Valuation.map_pow]; exact pow_lt_one₀ zero_le hπ_lt (by omega)
  have hπminv_gt : 1 < w (π ^ m)⁻¹ := by
    rw [map_inv₀]
    exact (one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (pow_ne_zero m hπ_ne)))).mpr hπm_lt
  have hπMX_le : w (π ^ M * X₁) ≤ 1 := by
    rw [Valuation.map_mul, Valuation.map_pow]
    exact (mul_le_mul' (pow_le_one' hπ_lt.le M) hX₁_le).trans (by simp)
  have hrhs_val : w ((π ^ m)⁻¹ + π ^ M * X₁) = w (π ^ m)⁻¹ := by
    have hlt : w (π ^ M * X₁) < w (π ^ m)⁻¹ := lt_of_le_of_lt hπMX_le hπminv_gt
    rw [w.map_add_of_distinct_val hlt.ne', max_eq_left hlt.le]
  have hz_gt : 1 < w z := by
    by_contra hle; push Not at hle
    have hzp_le : w (z ^ p) ≤ 1 := by rw [Valuation.map_pow]; exact pow_le_one' hle p
    have hsum_le : w (∑ j : Fin (p - 1), c j * π ^ (r j) * z ^ (j.1 + 1)) ≤ 1 := by
      have haux : ∀ t : Finset (Fin (p - 1)),
          w (∑ j ∈ t, c j * π ^ (r j) * z ^ (j.1 + 1)) ≤ 1 := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp [zero_le]
        | insert j t hj ih =>
          rw [Finset.sum_insert hj]
          refine (w.map_add _ _).trans (max_le ?_ ih)
          rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
          exact (mul_le_mul' (mul_le_mul' (hc_le j) (pow_le_one' hπ_lt.le _))
            (pow_le_one' hle _)).trans (by simp)
      exact haux Finset.univ
    have hlhs_le : w ((π ^ m)⁻¹ + π ^ M * X₁) ≤ 1 := by
      rw [← hferoc]; exact (w.map_add _ _).trans (max_le hzp_le hsum_le)
    rw [hrhs_val] at hlhs_le
    exact not_lt_of_ge hlhs_le hπminv_gt
  have hz_ne : z ≠ 0 := fun h0 => by rw [h0, Valuation.map_zero] at hz_gt; exact not_lt_of_ge zero_le hz_gt
  let v : F := z⁻¹
  have hv_ne : v ≠ 0 := inv_ne_zero hz_ne
  have hv_lt : w v < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hz_gt
  let U : F := 1 + ∑ j : Fin (p - 1), c j * π ^ (r j) * v ^ (p - (j.1 + 1)) -
    π ^ M * v ^ p * X₁
  have hU_sub : w (U - 1) < 1 := by
    have hrew : U - 1 =
        (∑ j : Fin (p - 1), c j * π ^ (r j) * v ^ (p - (j.1 + 1))) - π ^ M * v ^ p * X₁ := by
      dsimp only [U]; ring
    rw [hrew]
    refine (w.map_sub _ _).trans_lt (max_lt ?_ ?_)
    · refine val_sum_lt_one_fin w _ fun j => ?_
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
      have hvpj : w v ^ (p - (j.1 + 1)) < 1 := pow_lt_one₀ zero_le hv_lt (by have := j.2; omega)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul' (hc_le j) (pow_le_one' hπ_lt.le _)) zero_le).trans_lt
        (by simpa using hvpj)
    · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
      have hvp_lt : w v ^ p < 1 := pow_lt_one₀ zero_le hv_lt hp.out.ne_zero
      have h1 : w π ^ M * w v ^ p < 1 :=
        (mul_le_mul_of_nonneg_right (pow_le_one' hπ_lt.le _) zero_le).trans_lt (by simpa using hvp_lt)
      exact (mul_le_mul_of_nonneg_left hX₁_le zero_le).trans_lt (by simpa using h1)
  have hrel : v ^ p = π ^ m * U := by
    have hmul := congrArg (fun x => π ^ m * v ^ p * x) hferoc
    have h1 : π ^ m * v ^ p * (z ^ p + ∑ j : Fin (p - 1), c j * π ^ (r j) * z ^ (j.1 + 1)) =
        π ^ m * (1 + ∑ j : Fin (p - 1), c j * π ^ (r j) * v ^ (p - (j.1 + 1))) := by
      rw [mul_add, mul_assoc (π ^ m), ← mul_pow, inv_mul_cancel₀ hz_ne, one_pow, mul_one,
        Finset.mul_sum, mul_add, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj_le : j.1 + 1 ≤ p := by have := j.2; omega
      have hv_split : v ^ p = v ^ (p - (j.1 + 1)) * v ^ (j.1 + 1) := by
        rw [← pow_add, Nat.sub_add_cancel hj_le]
      calc π ^ m * v ^ p * (c j * π ^ (r j) * z ^ (j.1 + 1))
          = π ^ m * (c j * π ^ (r j) * v ^ (p - (j.1 + 1))) * (v ^ (j.1 + 1) * z ^ (j.1 + 1)) := by
            rw [hv_split]; ring
        _ = π ^ m * (c j * π ^ (r j) * v ^ (p - (j.1 + 1))) * 1 := by
            rw [← mul_pow, inv_mul_cancel₀ hz_ne, one_pow]
        _ = π ^ m * (c j * π ^ (r j) * v ^ (p - (j.1 + 1))) := mul_one _
    have h2 : π ^ m * v ^ p * ((π ^ m)⁻¹ + π ^ M * X₁) =
        v ^ p + π ^ m * (π ^ M * v ^ p * X₁) := by
      have hπm_ne : π ^ m ≠ 0 := pow_ne_zero m hπ_ne
      rw [mul_add, mul_comm (π ^ m) (v ^ p), mul_assoc (v ^ p), mul_inv_cancel₀ hπm_ne, mul_one]
      ring
    rw [h1, h2] at hmul
    dsimp only [U]
    calc v ^ p = (v ^ p + π ^ m * (π ^ M * v ^ p * X₁)) - π ^ m * (π ^ M * v ^ p * X₁) := by ring
      _ = π ^ m * (1 + ∑ j : Fin (p - 1), c j * π ^ (r j) * v ^ (p - (j.1 + 1))) -
          π ^ m * (π ^ M * v ^ p * X₁) := by rw [← hmul]
      _ = π ^ m * (1 + ∑ j : Fin (p - 1), c j * π ^ (r j) * v ^ (p - (j.1 + 1)) -
          π ^ M * v ^ p * X₁) := by ring
  obtain ⟨_, hU_ne, hs_lt, _, _, _, hπ_param, hv_param, hmaster⟩ :=
    ferocious_bezout_standard_etale_master w p hm ha hbez hπ_ne hπ_lt hv_ne hU_sub hrel
  generalize hs_def : v ^ a / π ^ b = s at hs_lt hπ_param hv_param hmaster
  -- Package the `(p - 1) + 1 = p` terms for `hmaster`!
  let k : ℕ := p - 1 + 1
  let α : Fin k → F := Fin.lastCases (-X₁) c
  let e : Fin k → ℕ := Fin.lastCases (p * M + m * p) (fun j => p * r j + m * (p - (j.1 + 1)))
  let q : Fin k → ℤ := Fin.lastCases ((a * M + b * p : ℕ) : ℤ)
    (fun j => ((a * r j + b * (p - (j.1 + 1)) : ℕ) : ℤ))
  let Q : ℕ := (Finset.univ : Finset (Fin k)).sup (fun i => (q i).toNat)
  have hα_le : ∀ i : Fin k, w (α i) ≤ 1 := fun i =>
    Fin.lastCases (by simpa [α] using hX₁_le) (fun j => by simpa [α] using hc_le j) i
  have he_pos : ∀ i : Fin k, 1 ≤ e i := fun i => by
    refine Fin.lastCases ?_ ?_ i
    · simp only [e, Fin.lastCases_last]; have := hp.out.two_le; nlinarith
    · intro j; simp only [e, Fin.lastCases_castSucc]
      have hpj : 1 ≤ p - (j.1 + 1) := by have := j.2; omega
      nlinarith
  have hq_le : ∀ i : Fin k, q i ≤ (Q : ℤ) := fun i => by
    have hnn : 0 ≤ q i := by
      refine Fin.lastCases ?_ ?_ i
      · simp only [q, Fin.lastCases_last]; exact Nat.cast_nonneg _
      · intro j; simp only [q, Fin.lastCases_castSucc]; exact Nat.cast_nonneg _
    have hle_nat : (q i).toNat ≤ Q := Finset.le_sup (f := fun i : Fin k => (q i).toNat) (Finset.mem_univ i)
    calc q i = ((q i).toNat : ℤ) := (Int.toNat_of_nonneg hnn).symm
      _ ≤ (Q : ℤ) := by exact_mod_cast hle_nat
  have hU_eq : U = 1 + ∑ i : Fin k, α i * s ^ (e i) * U ^ (-q i) := by
    rw [Fin.sum_univ_castSucc]
    simp only [α, e, q, Fin.lastCases_last, Fin.lastCases_castSucc]
    have hzp : ∀ (z : ℤ) (n : ℕ), (U ^ z) ^ n = U ^ (z * n) := fun z n => by
      rw [← zpow_natCast, ← zpow_mul]
    have hterm_j : ∀ j : Fin (p - 1),
        c j * π ^ (r j) * v ^ (p - (j.1 + 1)) =
        c j * s ^ (p * r j + m * (p - (j.1 + 1))) *
          U ^ (-((a * r j + b * (p - (j.1 + 1)) : ℕ) : ℤ)) := by
      intro j
      conv_lhs => rw [hπ_param, hv_param]
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, hzp, hzp]
      have hzu : U ^ (-(a : ℤ) * (r j : ℤ)) * U ^ (-(b : ℤ) * ((p - (j.1 + 1) : ℕ) : ℤ)) =
          U ^ (-((a * r j + b * (p - (j.1 + 1)) : ℕ) : ℤ)) := by
        rw [← zpow_add₀ hU_ne]; congr 1; push_cast; ring
      rw [pow_add]
      calc c j * (s ^ (p * r j) * U ^ (-(a : ℤ) * (r j : ℤ))) *
            (s ^ (m * (p - (j.1 + 1))) * U ^ (-(b : ℤ) * ((p - (j.1 + 1) : ℕ) : ℤ)))
          = c j * (s ^ (p * r j) * s ^ (m * (p - (j.1 + 1)))) *
            (U ^ (-(a : ℤ) * (r j : ℤ)) * U ^ (-(b : ℤ) * ((p - (j.1 + 1) : ℕ) : ℤ))) := by ring
        _ = c j * (s ^ (p * r j) * s ^ (m * (p - (j.1 + 1)))) *
            U ^ (-((a * r j + b * (p - (j.1 + 1)) : ℕ) : ℤ)) := by rw [hzu]
    have hterm_last : -(π ^ M * v ^ p * X₁) =
        -X₁ * s ^ (p * M + m * p) * U ^ (-((a * M + b * p : ℕ) : ℤ)) := by
      conv_lhs => rw [hπ_param, hv_param]
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, hzp, hzp]
      have hzu : U ^ (-(a : ℤ) * (M : ℤ)) * U ^ (-(b : ℤ) * (p : ℤ)) =
          U ^ (-((a * M + b * p : ℕ) : ℤ)) := by
        rw [← zpow_add₀ hU_ne]; congr 1; push_cast; ring
      rw [pow_add]
      calc -(s ^ (p * M) * U ^ (-(a : ℤ) * (M : ℤ)) *
            (s ^ (m * p) * U ^ (-(b : ℤ) * (p : ℤ))) * X₁)
          = -X₁ * (s ^ (p * M) * s ^ (m * p)) *
            (U ^ (-(a : ℤ) * (M : ℤ)) * U ^ (-(b : ℤ) * (p : ℤ))) := by ring
        _ = -X₁ * (s ^ (p * M) * s ^ (m * p)) *
            U ^ (-((a * M + b * p : ℕ) : ℤ)) := by rw [hzu]
    have hsum_eq : ∑ j : Fin (p - 1), c j * π ^ (r j) * v ^ (p - (j.1 + 1)) =
        ∑ j : Fin (p - 1), c j * s ^ (p * r j + m * (p - (j.1 + 1))) *
          U ^ (-((a * r j + b * (p - (j.1 + 1)) : ℕ) : ℤ)) :=
      Finset.sum_congr rfl fun j _ => hterm_j j
    rw [← hsum_eq, ← hterm_last]
    dsimp only [U]; ring
  obtain ⟨hGe, hGd_sub, hGd_unit⟩ := hmaster α e q Q hα_le he_pos hq_le hU_eq
  exact ⟨a, b, s, U, _, ha, hbez, hv_lt, hs_lt, hU_sub, hπ_param, hv_param, hGe, hGd_sub, hGd_unit⟩

/-- **Corollary B — Higher-Order Supercritical Non-Polar Ferocious Absolute $K_0$-Unwinding
(ALL `p ≥ 2`, ALL `p ∤ m`, ALL Supercritical Exponents `p * r_j > (p - j) * m`):**
For ANY supercritical non-polar ferocious equation
`v^p + ∑_{j=1}^{p-1} c_j * π^{r_j} * v^j = π^m * (1 + π^M * X₁)` (`1 ≤ m`, `¬ p ∣ m`, `1 ≤ M`,
`∀ j, (p - (j+1)) * m < p * r j`, `w π < 1`, `w (c_j) ≤ 1`, `w X₁ ≤ 1`):
1. Automatically `w v < 1`, `v ≠ 0`, and `w v ^ p = w π ^ m`,
2. Setting `U := v^p / π^m` and Bézout uniformizer `s := v^a / π^b` (`a * m = b * p + 1`),
   yields an explicit standard-étale polynomial `G(U) = 0` with **unit Jacobian
   `w (G'(U) - 1) < 1`** (cleanly handling both `q_j ≥ 0` and `q_j < 0`!)! -/
theorem ferocious_supercritical_nonpolar_etale_unwind
    {F : Type*} [Field F] {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation F Γw) (p : ℕ) [hp : Fact p.Prime]
    {m M : ℕ} (hm : 1 ≤ m) (hndvd : ¬ p ∣ m) (hM : 1 ≤ M)
    (r : Fin (p - 1) → ℕ) (c : Fin (p - 1) → F)
    (hsuper : ∀ j : Fin (p - 1), (p - (j.1 + 1)) * m < p * r j)
    {π v X₁ : F} (hπ_ne : π ≠ 0) (hπ_lt : w π < 1)
    (hc_le : ∀ j : Fin (p - 1), w (c j) ≤ 1)
    (hX₁_le : w X₁ ≤ 1)
    (hferoc : v ^ p + ∑ j : Fin (p - 1), c j * π ^ (r j) * v ^ (j.1 + 1) =
      π ^ m * (1 + π ^ M * X₁)) :
    ∃ (a b : ℕ) (s U : F) (G : Polynomial F),
      1 ≤ a ∧ a * m = b * p + 1 ∧
      w v < 1 ∧ w s < 1 ∧ w (U - 1) < 1 ∧
      π = s ^ p * U ^ (-(a : ℤ)) ∧ v = s ^ m * U ^ (-(b : ℤ)) ∧
      G.eval U = 0 ∧ w (G.derivative.eval U - 1) < 1 ∧ w (G.derivative.eval U) = 1 := by
  obtain ⟨a, b, ha, hbez⟩ := exists_bezout_pos p hndvd
  have hπ_pos : 0 < w π := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hπ_ne)
  have hπM_lt : w (π ^ M * X₁) < 1 := by
    rw [Valuation.map_mul, Valuation.map_pow]
    exact (mul_le_mul_of_nonneg_left hX₁_le zero_le).trans_lt
      (by simpa using pow_lt_one₀ zero_le hπ_lt (by omega))
  have hrhs_unit : w (1 + π ^ M * X₁) = 1 := by
    rw [w.map_add_of_distinct_val (by rw [Valuation.map_one]; exact hπM_lt.ne'),
      Valuation.map_one, max_eq_left hπM_lt.le]
  have hrhs_val : w (π ^ m * (1 + π ^ M * X₁)) = w π ^ m := by
    rw [Valuation.map_mul, Valuation.map_pow, hrhs_unit, mul_one]
  -- Prove `w v ^ p = w π ^ m` by showing EVERY lower term `c_j π^{r_j} v^{j+1}` has strictly smaller valuation!
  have hpow_lt_of_gt : ∀ {x : Γw} {n₁ n₂ : ℕ}, 0 < x → x < 1 → n₁ < n₂ → x ^ n₂ < x ^ n₁ := by
    intro x n₁ n₂ hx0 hx1 hlt
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
    rw [hd, add_assoc, pow_add]
    exact (mul_lt_mul_of_pos_left (pow_lt_one₀ hx0.le hx1 (Nat.succ_ne_zero d)) (pow_pos hx0 n₁)).trans_eq
      (mul_one _)
  have hv_pow_eq : w v ^ p = w π ^ m := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- If `w v ^ p < w π ^ m`, EVERY term on the LHS has valuation `< w π ^ m`, contradiction!
      have hterm_lt : ∀ j : Fin (p - 1), w (c j * π ^ (r j) * v ^ (j.1 + 1)) < w π ^ m := by
        intro j
        have hpow_p : w (c j * π ^ (r j) * v ^ (j.1 + 1)) ^ p < (w π ^ m) ^ p := by
          rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
            mul_pow, mul_pow, ← pow_mul (w π), ← pow_mul (w v), mul_comm (j.1 + 1) p, pow_mul (w v) p]
          have hc1 : w (c j) ^ p ≤ 1 := pow_le_one' (hc_le j) p
          have hv1 : (w v ^ p) ^ (j.1 + 1) ≤ (w π ^ m) ^ (j.1 + 1) := pow_le_pow_left' hlt.le _
          have h1 : w (c j) ^ p * w π ^ (r j * p) * (w v ^ p) ^ (j.1 + 1) ≤
              w π ^ (r j * p + m * (j.1 + 1)) := by
            calc w (c j) ^ p * w π ^ (r j * p) * (w v ^ p) ^ (j.1 + 1)
                ≤ 1 * w π ^ (r j * p) * (w π ^ m) ^ (j.1 + 1) :=
                  mul_le_mul' (mul_le_mul_of_nonneg_right hc1 zero_le) hv1
              _ = w π ^ (r j * p) * w π ^ (m * (j.1 + 1)) := by rw [one_mul, ← pow_mul]
              _ = w π ^ (r j * p + m * (j.1 + 1)) := (pow_add _ _ _).symm
          refine h1.trans_lt ?_
          rw [← pow_mul]
          refine hpow_lt_of_gt hπ_pos hπ_lt ?_
          have hsup := hsuper j
          have hj_le : j.1 + 1 ≤ p := by have := j.2; omega
          have hadd : (p - (j.1 + 1)) * m + m * (j.1 + 1) = m * p := by
            rw [mul_comm m (j.1 + 1), ← add_mul, Nat.sub_add_cancel hj_le, mul_comm]
          linarith
        by_contra hge; push Not at hge
        exact not_lt_of_ge (pow_le_pow_left' hge p) hpow_p
      have hsum_lt : w (∑ j : Fin (p - 1), c j * π ^ (r j) * v ^ (j.1 + 1)) < w π ^ m :=
        val_sum_lt_of_forall_fin w _ (pow_pos hπ_pos m) hterm_lt
      have hlhs_lt : w (v ^ p + ∑ j : Fin (p - 1), c j * π ^ (r j) * v ^ (j.1 + 1)) < w π ^ m :=
        (w.map_add _ _).trans_lt (max_lt (by rwa [Valuation.map_pow]) hsum_lt)
      rw [hferoc, hrhs_val] at hlhs_lt
      exact lt_irrefl _ hlhs_lt
    · -- If `w π ^ m < w v ^ p`, then `v^p` strictly dominates all lower terms, so `w(LHS) = w v ^ p > w π ^ m`!
      have hv_pos : 0 < w v ^ p := (pow_pos hπ_pos m).trans hgt
      have hterm_lt : ∀ j : Fin (p - 1), w (c j * π ^ (r j) * v ^ (j.1 + 1)) < w v ^ p := by
        intro j
        have hpow_p : w (c j * π ^ (r j) * v ^ (j.1 + 1)) ^ p < (w v ^ p) ^ p := by
          rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
            mul_pow, mul_pow, ← pow_mul (w π), ← pow_mul (w v), mul_comm (j.1 + 1) p, pow_mul (w v) p]
          have hc1 : w (c j) ^ p ≤ 1 := pow_le_one' (hc_le j) p
          have hπ_lt_v : w π ^ (r j * p) < (w v ^ p) ^ (p - (j.1 + 1)) := by
            have h1 : w π ^ (r j * p) < w π ^ (m * (p - (j.1 + 1))) :=
              hpow_lt_of_gt hπ_pos hπ_lt (by linarith [hsuper j])
            rw [pow_mul (w π) m] at h1
            exact h1.trans_le (pow_le_pow_left' hgt.le _)
          have hv_pos_j : 0 < (w v ^ p) ^ (j.1 + 1) := pow_pos hv_pos _
          have hmul_lt := mul_lt_mul_of_pos_right hπ_lt_v hv_pos_j
          rw [← pow_add, Nat.sub_add_cancel (by have := j.2; omega)] at hmul_lt
          calc w (c j) ^ p * w π ^ (r j * p) * (w v ^ p) ^ (j.1 + 1)
              ≤ 1 * w π ^ (r j * p) * (w v ^ p) ^ (j.1 + 1) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 zero_le) zero_le
            _ = w π ^ (r j * p) * (w v ^ p) ^ (j.1 + 1) := by rw [one_mul]
            _ < (w v ^ p) ^ p := hmul_lt
        by_contra hge; push Not at hge
        exact not_lt_of_ge (pow_le_pow_left' hge p) hpow_p
      have hsum_lt : w (∑ j : Fin (p - 1), c j * π ^ (r j) * v ^ (j.1 + 1)) < w (v ^ p) := by
        rw [Valuation.map_pow]; exact val_sum_lt_of_forall_fin w _ hv_pos hterm_lt
      have hlhs_val : w (v ^ p + ∑ j : Fin (p - 1), c j * π ^ (r j) * v ^ (j.1 + 1)) = w v ^ p := by
        rw [w.map_add_of_distinct_val hsum_lt.ne', max_eq_left hsum_lt.le, Valuation.map_pow]
      rw [hferoc, hrhs_val] at hlhs_val
      exact hgt.ne hlhs_val
  have hv_lt : w v < 1 := by
    by_contra hge; push Not at hge
    have h1 : 1 ≤ w π ^ m := by rw [← hv_pow_eq]; exact one_le_pow₀ hge
    exact not_lt_of_ge h1 (pow_lt_one₀ zero_le hπ_lt (by omega))
  have hv_ne : v ≠ 0 := fun h0 => by
    rw [h0, Valuation.map_zero, zero_pow hp.out.ne_zero] at hv_pow_eq
    exact (pow_ne_zero m ((Valuation.ne_zero_iff w).mpr hπ_ne)) hv_pow_eq.symm
  let U : F := 1 + π ^ M * X₁ - ∑ j : Fin (p - 1), c j * π ^ (r j) * (π ^ m)⁻¹ * v ^ (j.1 + 1)
  have hterm_lt_one : ∀ j : Fin (p - 1), w (c j * π ^ (r j) * (π ^ m)⁻¹ * v ^ (j.1 + 1)) < 1 := by
    intro j
    have hpow_p : w (c j * π ^ (r j) * (π ^ m)⁻¹ * v ^ (j.1 + 1)) ^ p < 1 := by
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow,
        map_inv₀, Valuation.map_pow, Valuation.map_pow, mul_pow, mul_pow, mul_pow,
        ← pow_mul (w π) (r j), inv_pow, ← pow_mul (w π) m, ← pow_mul (w v),
        mul_comm (j.1 + 1) p, pow_mul (w v) p, hv_pow_eq]
      have hπmp_ne : w π ^ (m * p) ≠ 0 := pow_ne_zero _ hπ_pos.ne'
      have hsuper_j := hsuper j
      have hj_le : j.1 + 1 ≤ p := by have := j.2; omega
      have hadd : (p - (j.1 + 1)) * m + m * (j.1 + 1) = m * p := by
        rw [mul_comm m (j.1 + 1), ← add_mul, Nat.sub_add_cancel hj_le, mul_comm]
      have hlt_exp : m * p < r j * p + m * (j.1 + 1) := by linarith
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt_exp
      have hsimp : w π ^ (r j * p) * (w π ^ (m * p))⁻¹ * w π ^ (m * (j.1 + 1)) = w π ^ (d + 1) := by
        calc w π ^ (r j * p) * (w π ^ (m * p))⁻¹ * w π ^ (m * (j.1 + 1))
            = (w π ^ (r j * p) * w π ^ (m * (j.1 + 1))) * (w π ^ (m * p))⁻¹ := mul_right_comm _ _ _
          _ = w π ^ (r j * p + m * (j.1 + 1)) * (w π ^ (m * p))⁻¹ := by rw [← pow_add]
          _ = (w π ^ (m * p) * w π ^ (d + 1)) * (w π ^ (m * p))⁻¹ := by rw [hd, add_assoc, pow_add]
          _ = w π ^ (d + 1) * (w π ^ (m * p) * (w π ^ (m * p))⁻¹) := by
              rw [mul_comm (w π ^ (m * p)), mul_assoc]
          _ = w π ^ (d + 1) := by rw [mul_inv_cancel₀ hπmp_ne, mul_one]
      have hc1 : w (c j) ^ p ≤ 1 := pow_le_one' (hc_le j) p
      calc w (c j) ^ p * w π ^ (r j * p) * (w π ^ (m * p))⁻¹ * (w π ^ m) ^ (j.1 + 1)
          = w (c j) ^ p * (w π ^ (r j * p) * (w π ^ (m * p))⁻¹ * w π ^ (m * (j.1 + 1))) := by
            rw [← pow_mul, mul_assoc, mul_assoc, mul_assoc]
        _ = w (c j) ^ p * w π ^ (d + 1) := by rw [hsimp]
        _ ≤ 1 * w π ^ (d + 1) := mul_le_mul_of_nonneg_right hc1 zero_le
        _ = w π ^ (d + 1) := one_mul _
        _ < 1 := pow_lt_one₀ zero_le hπ_lt (Nat.succ_ne_zero d)
    by_contra hge; push Not at hge
    exact not_lt_of_ge (one_le_pow₀ hge) hpow_p
  have hU_sub : w (U - 1) < 1 := by
    have hrew : U - 1 =
        π ^ M * X₁ - ∑ j : Fin (p - 1), c j * π ^ (r j) * (π ^ m)⁻¹ * v ^ (j.1 + 1) := by
      dsimp only [U]; ring
    rw [hrew]
    exact (w.map_sub _ _).trans_lt (max_lt hπM_lt (val_sum_lt_one_fin w _ hterm_lt_one))
  have hrel : v ^ p = π ^ m * U := by
    have hπm_ne : π ^ m ≠ 0 := pow_ne_zero m hπ_ne
    dsimp only [U]
    rw [mul_sub, Finset.mul_sum]
    have hsum : ∑ j : Fin (p - 1), π ^ m * (c j * π ^ (r j) * (π ^ m)⁻¹ * v ^ (j.1 + 1)) =
        ∑ j : Fin (p - 1), c j * π ^ (r j) * v ^ (j.1 + 1) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      calc π ^ m * (c j * π ^ (r j) * (π ^ m)⁻¹ * v ^ (j.1 + 1))
          = (π ^ m * (π ^ m)⁻¹) * (c j * π ^ (r j) * v ^ (j.1 + 1)) := by ring
        _ = c j * π ^ (r j) * v ^ (j.1 + 1) := by rw [mul_inv_cancel₀ hπm_ne, one_mul]
    rw [hsum, ← hferoc]; ring
  obtain ⟨_, hU_ne, hs_lt, hs_ne, _, _, hπ_param, hv_param, hmaster⟩ :=
    ferocious_bezout_standard_etale_master w p hm ha hbez hπ_ne hπ_lt hv_ne hU_sub hrel
  generalize hs_def : v ^ a / π ^ b = s at hs_lt hs_ne hπ_param hv_param hmaster
  let k : ℕ := p - 1 + 1
  let α : Fin k → F := Fin.lastCases X₁ (fun j => -c j)
  let e : Fin k → ℕ := Fin.lastCases (p * M) (fun j => p * r j - (p - (j.1 + 1)) * m)
  let q : Fin k → ℤ := Fin.lastCases ((a * M : ℕ) : ℤ)
    (fun j => (a : ℤ) * ((r j : ℤ) - (m : ℤ)) + (b : ℤ) * ((j.1 + 1 : ℕ) : ℤ))
  let Q : ℕ := (Finset.univ : Finset (Fin k)).sup (fun i => (q i).toNat)
  have hα_le : ∀ i : Fin k, w (α i) ≤ 1 := fun i =>
    Fin.lastCases (by simpa [α] using hX₁_le) (fun j => by simpa [α] using hc_le j) i
  have he_pos : ∀ i : Fin k, 1 ≤ e i := fun i => by
    refine Fin.lastCases ?_ ?_ i
    · simp only [e, Fin.lastCases_last]; have := hp.out.two_le; nlinarith
    · intro j; simp only [e, Fin.lastCases_castSucc]; have := hsuper j; omega
  have hq_le : ∀ i : Fin k, q i ≤ (Q : ℤ) := fun i => by
    have hle_nat : (q i).toNat ≤ Q := Finset.le_sup (f := fun i : Fin k => (q i).toNat) (Finset.mem_univ i)
    calc q i ≤ ((q i).toNat : ℤ) := Int.self_le_toNat (q i)
      _ ≤ (Q : ℤ) := by exact_mod_cast hle_nat
  have hU_eq : U = 1 + ∑ i : Fin k, α i * s ^ (e i) * U ^ (-q i) := by
    rw [Fin.sum_univ_castSucc]
    simp only [α, e, q, Fin.lastCases_last, Fin.lastCases_castSucc]
    have hzp : ∀ (z : ℤ) (n : ℕ), (U ^ z) ^ n = U ^ (z * n) := fun z n => by
      rw [← zpow_natCast, ← zpow_mul]
    have hterm_j : ∀ j : Fin (p - 1),
        -(c j * π ^ (r j) * (π ^ m)⁻¹ * v ^ (j.1 + 1)) =
        -c j * s ^ (p * r j - (p - (j.1 + 1)) * m) *
          U ^ (-((a : ℤ) * ((r j : ℤ) - (m : ℤ)) + (b : ℤ) * ((j.1 + 1 : ℕ) : ℤ))) := by
      intro j
      conv_lhs => rw [hπ_param, hv_param]
      rw [mul_pow, mul_pow, mul_pow, mul_inv, ← pow_mul, ← pow_mul, ← pow_mul, hzp, hzp, hzp]
      have hs_exp : s ^ (p * r j) * (s ^ (p * m))⁻¹ * s ^ (m * (j.1 + 1)) =
          s ^ (p * r j - (p - (j.1 + 1)) * m) := by
        have h1 : (p * r j - (p - (j.1 + 1)) * m) + p * m = p * r j + m * (j.1 + 1) := by
          have hsup := hsuper j
          have hj_le : j.1 + 1 ≤ p := by have := j.2; omega
          have hadd : (p - (j.1 + 1)) * m + m * (j.1 + 1) = p * m := by
            rw [mul_comm m (j.1 + 1), ← add_mul, Nat.sub_add_cancel hj_le]
          omega
        have hspm_ne : s ^ (p * m) ≠ 0 := pow_ne_zero _ hs_ne
        calc s ^ (p * r j) * (s ^ (p * m))⁻¹ * s ^ (m * (j.1 + 1))
            = (s ^ (p * r j) * s ^ (m * (j.1 + 1))) * (s ^ (p * m))⁻¹ := by ring
          _ = s ^ (p * r j + m * (j.1 + 1)) * (s ^ (p * m))⁻¹ := by rw [← pow_add]
          _ = (s ^ (p * r j - (p - (j.1 + 1)) * m) * s ^ (p * m)) * (s ^ (p * m))⁻¹ := by
              rw [← h1, pow_add]
          _ = s ^ (p * r j - (p - (j.1 + 1)) * m) := by
              rw [mul_assoc, mul_inv_cancel₀ hspm_ne, mul_one]
      have hU_exp : U ^ (-(a : ℤ) * (r j : ℤ)) * (U ^ (-(a : ℤ) * (m : ℤ)))⁻¹ *
          U ^ (-(b : ℤ) * ((j.1 + 1 : ℕ) : ℤ)) =
          U ^ (-((a : ℤ) * ((r j : ℤ) - (m : ℤ)) + (b : ℤ) * ((j.1 + 1 : ℕ) : ℤ))) := by
        rw [← zpow_neg, ← zpow_add₀ hU_ne, ← zpow_add₀ hU_ne]
        congr 1; ring
      calc -(c j * (s ^ (p * r j) * U ^ (-(a : ℤ) * (r j : ℤ))) *
            ((s ^ (p * m))⁻¹ * (U ^ (-(a : ℤ) * (m : ℤ)))⁻¹) *
            (s ^ (m * (j.1 + 1)) * U ^ (-(b : ℤ) * ((j.1 + 1 : ℕ) : ℤ))))
          = -c j * (s ^ (p * r j) * (s ^ (p * m))⁻¹ * s ^ (m * (j.1 + 1))) *
            (U ^ (-(a : ℤ) * (r j : ℤ)) * (U ^ (-(a : ℤ) * (m : ℤ)))⁻¹ *
              U ^ (-(b : ℤ) * ((j.1 + 1 : ℕ) : ℤ))) := by ring
        _ = -c j * s ^ (p * r j - (p - (j.1 + 1)) * m) *
            U ^ (-((a : ℤ) * ((r j : ℤ) - (m : ℤ)) + (b : ℤ) * ((j.1 + 1 : ℕ) : ℤ))) := by
            rw [hs_exp, hU_exp]
    have hterm_last : π ^ M * X₁ = X₁ * s ^ (p * M) * U ^ (-((a * M : ℕ) : ℤ)) := by
      conv_lhs => rw [hπ_param]
      rw [mul_pow, ← pow_mul, hzp]
      have hzu : U ^ (-(a : ℤ) * (M : ℤ)) = U ^ (-((a * M : ℕ) : ℤ)) := by
        congr 1; push_cast; ring
      rw [hzu]; ring
    have hsum_eq : -(∑ j : Fin (p - 1), c j * π ^ (r j) * (π ^ m)⁻¹ * v ^ (j.1 + 1)) =
        ∑ j : Fin (p - 1), -c j * s ^ (p * r j - (p - (j.1 + 1)) * m) *
          U ^ (-((a : ℤ) * ((r j : ℤ) - (m : ℤ)) + (b : ℤ) * ((j.1 + 1 : ℕ) : ℤ))) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => hterm_j j
    rw [← hterm_last, ← hsum_eq]
    dsimp only [U]; ring
  obtain ⟨hGe, hGd_sub, hGd_unit⟩ := hmaster α e q Q hα_le he_pos hq_le hU_eq
  exact ⟨a, b, s, U, _, ha, hbez, hv_lt, hs_lt, hU_sub, hπ_param, hv_param, hGe, hGd_sub, hGd_unit⟩

/-- **Ferocious Kuhlmann Finite-Stage Telescoping Step (`z^p - π^r z = π^{-p E'} + δ`):**
Shifting `z₁ := z - π^{-E'}` drops the pole exponent `p * E' ↦ E' - r` (if `r ≤ E'`, feeding
directly into `ferocious_polar_higher_order_etale_unwind` as soon as `p ∤ (E' - r)`!) or clears
the pole completely into `π^{r - E'} + δ ∈ ValRing w` (if `E' ≤ r`, feeding directly into the
non-polar ferocious trichotomy!). -/
theorem ferocious_kuhlmann_telescope_step
    {F : Type*} [Field F] (p : ℕ) [hp : Fact p.Prime] [CharP F p]
    {π z δ : F} (hπ_ne : π ≠ 0) (r E' : ℕ)
    (hz : z ^ p - π ^ r * z = (π ^ (p * E'))⁻¹ + δ) :
    let z₁ : F := z - (π ^ E')⁻¹
    (r ≤ E' → z₁ ^ p - π ^ r * z₁ = (π ^ (E' - r))⁻¹ + δ) ∧
    (E' ≤ r → z₁ ^ p - π ^ r * z₁ = π ^ (r - E') + δ) := by
  intro z₁
  have hshift : z₁ ^ p - π ^ r * z₁ = π ^ r * (π ^ E')⁻¹ + δ := by
    dsimp only [z₁]
    rw [sub_pow_char, inv_pow, ← pow_mul, mul_comm E' p]
    calc z ^ p - (π ^ (p * E'))⁻¹ - π ^ r * (z - (π ^ E')⁻¹)
        = (z ^ p - π ^ r * z) - (π ^ (p * E'))⁻¹ + π ^ r * (π ^ E')⁻¹ := by ring
      _ = ((π ^ (p * E'))⁻¹ + δ) - (π ^ (p * E'))⁻¹ + π ^ r * (π ^ E')⁻¹ := by rw [hz]
      _ = π ^ r * (π ^ E')⁻¹ + δ := by ring
  constructor
  · intro hrE
    rw [hshift]
    have hcancel : π ^ r * (π ^ E')⁻¹ = (π ^ (E' - r))⁻¹ := by
      have hsplit : π ^ E' = π ^ r * π ^ (E' - r) := by rw [← pow_add, Nat.add_sub_of_le hrE]
      rw [hsplit, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero r hπ_ne), one_mul]
    rw [hcancel]
  · intro hEr
    rw [hshift]
    have hcancel : π ^ r * (π ^ E')⁻¹ = π ^ (r - E') := by
      have hsplit : π ^ r = π ^ (r - E') * π ^ E' := by rw [← pow_add, Nat.sub_add_cancel hEr]
      rw [hsplit, mul_assoc, mul_inv_cancel₀ (pow_ne_zero E' hπ_ne), mul_one]
    rw [hcancel]

/-- **Sharp Non-Polar Ferocious Trichotomy Over $K_0$ (Sharpening Wave 8's
`ferocious_perturbation_residue_preserved_iff`):**
For ANY higher-order non-polar ferocious equation
`Y^p + ∑_{j=1}^{p-1} a_j * Y^j = d` (`Y ≠ 0`) with strictly dominant perturbation term
`j₀ ∈ {1, ..., p - 1}` (`m₀ := j₀ + 1`, `∀ j ≠ j₀, w (a_j Y^j) < w (a_{j₀} Y^{m₀})`):
1. **Subcritical (`w Y ^ p < w (a_{j₀} Y^{m₀})`):** rescaling `W := Y / σ` (`w σ = w Y`) yields a
   polynomial `P_sub(W) = 0` with **unit derivative `w (P_sub'(W)) = 1`**, necessity
   `(∃ w₀ : K₀, w (W - w₀) < 1) → (∃ w₀ : K₀, w₀^{m₀} = γ₀)`, exact `m₀ = 1` residue preservation
   `w (W - γ₀) < 1`, and over any Henselian `(ValRing w)` a simple Hensel lift `P_sub(W₁) = 0`
   for EVERY `w₀ ∈ K₀ˣ` with `w₀^{m₀} = γ₀`!
2. **Critical (`w Y ^ p = w (a_{j₀} Y^{m₀})`):** writing `a_{j₀} = α₀ * σ^{p - m₀}` (`α₀ ∈ K₀ˣ`,
   guaranteed in `(H*, w)` by `divisible_coarse_tame_root_decomp` since `p ∤ (p - m₀)`!) and
   `W := Y / σ` yields `P_crit(W) = 0` with **unit derivative `w (P_crit'(W)) = 1`**, necessity
   `(∃ w₀ : K₀, w (W - w₀) < 1) → (∃ w₀ ∈ K₀ˣ, w₀^p + α₀ * w₀^{m₀} = γ₀)`, and over any Henselian
   `(ValRing w)` a simple Hensel lift `P_crit(W₁) = 0` for EVERY `w₀ ∈ K₀ˣ` solving
   `w₀^p + α₀ * w₀^{m₀} = γ₀`!
3. **Supercritical (`w (a_{j₀} Y^{m₀}) < w Y ^ p`):** `w Y ^ p = w d`, and for any `τ ≠ 0` with
   `w τ ^ p = w d` and `w (d / τ^p - c₁) < 1`, `W := Y / τ` satisfies a ferocious equation with
   all lower coefficients in `m_w` and has residue in `K₀` **IFF** `c₁ ∈ K₀^p`! -/
theorem ferocious_nonpolar_trichotomy_over_K0
    {K₀ F : Type*} [Field K₀] [Field F] [Algebra K₀ F]
    {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation F Γw) (p : ℕ) [hp : Fact p.Prime] [CharP F p]
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1)
    (a : Fin (p - 1) → F)
    {Y d : F} (hY_ne : Y ≠ 0)
    (hferoc : Y ^ p + ∑ j : Fin (p - 1), a j * Y ^ (j.1 + 1) = d)
    (j₀ : Fin (p - 1)) (haj₀_ne : a j₀ ≠ 0)
    (hdom : ∀ j : Fin (p - 1), j ≠ j₀ → w (a j * Y ^ (j.1 + 1)) < w (a j₀ * Y ^ (j₀.1 + 1))) :
    let m₀ : ℕ := j₀.1 + 1
    -- Case 1: Subcritical (`w Y ^ p < w (a j₀ * Y ^ m₀)`)
    (w Y ^ p < w (a j₀ * Y ^ m₀) →
      ∀ (σ : F) (γ₀ : K₀), σ ≠ 0 → w σ = w Y →
        w (d / (a j₀ * σ ^ m₀) - algebraMap K₀ F γ₀) < 1 →
        let W : F := Y / σ
        let P_sub : Polynomial F :=
          Polynomial.C (σ ^ p / (a j₀ * σ ^ m₀)) * Polynomial.X ^ p +
          ∑ j : Fin (p - 1), Polynomial.C (a j * σ ^ (j.1 + 1) / (a j₀ * σ ^ m₀)) *
            Polynomial.X ^ (j.1 + 1) -
          Polynomial.C (d / (a j₀ * σ ^ m₀))
        w W = 1 ∧ P_sub.eval W = 0 ∧ w (P_sub.derivative.eval W) = 1 ∧
        ((∃ w₀ : K₀, w (W - algebraMap K₀ F w₀) < 1) → (∃ w₀ : K₀, w₀ ^ m₀ = γ₀)) ∧
        (m₀ = 1 → w (W - algebraMap K₀ F γ₀) < 1) ∧
        (HenselianLocalRing (ValRing w) → ∀ w₀ : K₀, w₀ ≠ 0 → w₀ ^ m₀ = γ₀ →
          ∃ W₁ : F, w (W₁ - algebraMap K₀ F w₀) < 1 ∧ P_sub.eval W₁ = 0)) ∧
    -- Case 2: Critical (`w Y ^ p = w (a j₀ * Y ^ m₀)`)
    (w Y ^ p = w (a j₀ * Y ^ m₀) →
      ∀ (α₀ γ₀ : K₀) (σ : F), α₀ ≠ 0 → σ ≠ 0 →
        a j₀ = algebraMap K₀ F α₀ * σ ^ (p - m₀) →
        w (d / σ ^ p - algebraMap K₀ F γ₀) < 1 →
        let W : F := Y / σ
        let P_crit : Polynomial F :=
          Polynomial.X ^ p +
          ∑ j : Fin (p - 1), Polynomial.C (a j / σ ^ (p - (j.1 + 1))) * Polynomial.X ^ (j.1 + 1) -
          Polynomial.C (d / σ ^ p)
        w W = 1 ∧ P_crit.eval W = 0 ∧ w (P_crit.derivative.eval W) = 1 ∧
        ((∃ w₀ : K₀, w (W - algebraMap K₀ F w₀) < 1) →
          (∃ w₀ : K₀, w₀ ≠ 0 ∧ w₀ ^ p + α₀ * w₀ ^ m₀ = γ₀)) ∧
        (HenselianLocalRing (ValRing w) → ∀ w₀ : K₀, w₀ ≠ 0 → w₀ ^ p + α₀ * w₀ ^ m₀ = γ₀ →
          ∃ W₁ : F, w (W₁ - algebraMap K₀ F w₀) < 1 ∧ P_crit.eval W₁ = 0)) ∧
    -- Case 3: Supercritical (`w (a j₀ * Y ^ m₀) < w Y ^ p`)
    (w (a j₀ * Y ^ m₀) < w Y ^ p →
      w Y ^ p = w d ∧
      ∀ (τ : F) (c₁ : K₀), τ ≠ 0 → w τ ^ p = w d →
        w (d / τ ^ p - algebraMap K₀ F c₁) < 1 →
        let W : F := Y / τ
        w W = 1 ∧
        ((∃ b : K₀, w (W - algebraMap K₀ F b) < 1) ↔ (∃ b : K₀, b ^ p = c₁))) := by
  intro m₀
  have hm₀_pos : 1 ≤ m₀ := Nat.succ_pos j₀.1
  have hm₀_lt : m₀ < p := by dsimp only [m₀]; have := j₀.2; omega
  have hm₀_ndvd : ¬ p ∣ m₀ := Nat.not_dvd_of_pos_of_lt hm₀_pos hm₀_lt
  have hw_m₀ : w (m₀ : F) = 1 := natCast_val_eq_one_of_not_dvd w p hm₀_ndvd
  have hY_pos : 0 < w Y := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hY_ne)
  have haj₀Y_pos : 0 < w (a j₀ * Y ^ m₀) := by
    rw [Valuation.map_mul, Valuation.map_pow]
    exact mul_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr haj₀_ne)) (pow_pos hY_pos m₀)
  -- Helper: `w (∑_{j ≠ j₀} c_j) < 1` when each term has `w < 1`.
  have hsum_erase_lt : ∀ (g : Fin (p - 1) → F),
      (∀ j : Fin (p - 1), j ≠ j₀ → w (g j) < 1) →
      w (∑ j ∈ Finset.univ.erase j₀, g j) < 1 := by
    intro g hg
    have haux : ∀ s : Finset (Fin (p - 1)), j₀ ∉ s → w (∑ j ∈ s, g j) < 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp [zero_lt_one]
      | insert j s hjs ih =>
        intro hj₀not
        rw [Finset.sum_insert hjs]
        have hjj₀ : j ≠ j₀ := fun h => hj₀not (h ▸ Finset.mem_insert_self j s)
        exact (w.map_add _ _).trans_lt (max_lt (hg j hjj₀) (ih fun h => hj₀not (Finset.mem_insert_of_mem h)))
    exact haux _ (Finset.notMem_erase j₀ _)
  -- Helper: derivative of `Polynomial.C r * X^p` is `0` in `CharP F p`.
  have hderiv_Cp : ∀ r : F, Polynomial.derivative (Polynomial.C r * Polynomial.X ^ p) = 0 := fun r => by
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X_pow, CharP.cast_eq_zero, map_zero, zero_mul, mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · -- Case 1: Subcritical
    intro hsub σ γ₀ hσ_ne hσ_val hγ_res W P_sub
    have hW_val : w W = 1 := by
      dsimp only [W]; rw [map_div₀, hσ_val, div_self hY_pos.ne']
    have hden_ne : a j₀ * σ ^ m₀ ≠ 0 := mul_ne_zero haj₀_ne (pow_ne_zero m₀ hσ_ne)
    have hden_val : w (a j₀ * σ ^ m₀) = w (a j₀ * Y ^ m₀) := by
      rw [Valuation.map_mul, Valuation.map_pow, hσ_val, Valuation.map_mul, Valuation.map_pow]
    have hP_eval : P_sub.eval W = 0 := by
      dsimp only [P_sub, W]
      rw [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, ← Polynomial.coe_evalRingHom, map_sum,
        Polynomial.coe_evalRingHom, Polynomial.eval_C]
      have h1 : σ ^ p / (a j₀ * σ ^ m₀) * (Y / σ) ^ p = Y ^ p / (a j₀ * σ ^ m₀) := by
        rw [div_pow]; field_simp [hσ_ne, hden_ne]
      have h2 : ∑ j : Fin (p - 1),
          (Polynomial.C (a j * σ ^ (j.1 + 1) / (a j₀ * σ ^ m₀)) * Polynomial.X ^ (j.1 + 1)).eval (Y / σ) =
          (∑ j : Fin (p - 1), a j * Y ^ (j.1 + 1)) / (a j₀ * σ ^ m₀) := by
        conv_rhs => rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, div_pow]
        have hσj : σ ^ (j.1 + 1) ≠ 0 := pow_ne_zero _ hσ_ne
        field_simp [hσj, hden_ne]
      rw [h1, h2, ← add_div, hferoc, sub_self]
    have hP_deriv_val : w (P_sub.derivative.eval W) = 1 := by
      have hd_eq : P_sub.derivative.eval W =
          (m₀ : F) * W ^ (m₀ - 1) +
          ∑ j ∈ Finset.univ.erase j₀,
            (a j * σ ^ (j.1 + 1) / (a j₀ * σ ^ m₀)) * ((j.1 + 1 : ℕ) : F) * W ^ j.1 := by
        dsimp only [P_sub]
        rw [Polynomial.derivative_sub, Polynomial.derivative_add, hderiv_Cp, zero_add,
          Polynomial.derivative_C, sub_zero, map_sum, ← Polynomial.coe_evalRingHom, map_sum,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
        simp only [Polynomial.coe_evalRingHom]
        congr 1
        · rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
            Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            div_self hden_ne, one_mul]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
            Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            Nat.add_sub_cancel]
          ring
      rw [hd_eq]
      have hlead : w ((m₀ : F) * W ^ (m₀ - 1)) = 1 := by
        rw [Valuation.map_mul, Valuation.map_pow, hw_m₀, hW_val, one_pow, mul_one]
      have hrest : w (∑ j ∈ Finset.univ.erase j₀,
          (a j * σ ^ (j.1 + 1) / (a j₀ * σ ^ m₀)) * ((j.1 + 1 : ℕ) : F) * W ^ j.1) < 1 := by
        refine hsum_erase_lt _ fun j hj => ?_
        rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, hW_val, one_pow, mul_one,
          map_div₀, Valuation.map_mul, Valuation.map_pow, hσ_val, hden_val]
        have hlt_j : w (a j) * w Y ^ (j.1 + 1) / w (a j₀ * Y ^ m₀) < 1 := by
          rw [div_lt_one₀ haj₀Y_pos, ← Valuation.map_pow, ← Valuation.map_mul]
          exact hdom j hj
        exact (mul_le_mul_of_nonneg_left (natCast_val_le_one w _) zero_le).trans_lt (by simpa using hlt_j)
      rw [w.map_add_of_distinct_val (by rw [hlead]; exact hrest.ne'), hlead, max_eq_left hrest.le]
    -- Show `w (W ^ m₀ - γ₀) < 1` so residue preservation ↔ `∃ w₀, w₀^m₀ = γ₀`!
    have hWm₀_res : w (W ^ m₀ - algebraMap K₀ F γ₀) < 1 := by
      have hsplit : W ^ m₀ - algebraMap K₀ F γ₀ =
          (d / (a j₀ * σ ^ m₀) - algebraMap K₀ F γ₀) -
          (σ ^ p / (a j₀ * σ ^ m₀) * W ^ p +
            ∑ j ∈ Finset.univ.erase j₀, (a j * σ ^ (j.1 + 1) / (a j₀ * σ ^ m₀)) * W ^ (j.1 + 1)) := by
        have h0 := hP_eval
        dsimp only [P_sub] at h0
        rw [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, ← Polynomial.coe_evalRingHom, map_sum,
          Polynomial.coe_evalRingHom, Polynomial.eval_C,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)] at h0
        have hj₀_ev : (Polynomial.C (a j₀ * σ ^ m₀ / (a j₀ * σ ^ m₀)) * Polynomial.X ^ m₀).eval W =
            W ^ m₀ := by
          simp [div_self hden_ne]
        have hrest_ev : ∑ j ∈ Finset.univ.erase j₀,
            (Polynomial.C (a j * σ ^ (j.1 + 1) / (a j₀ * σ ^ m₀)) * Polynomial.X ^ (j.1 + 1)).eval W =
            ∑ j ∈ Finset.univ.erase j₀, (a j * σ ^ (j.1 + 1) / (a j₀ * σ ^ m₀)) * W ^ (j.1 + 1) :=
          Finset.sum_congr rfl fun j _ => by simp
        rw [hj₀_ev, hrest_ev] at h0
        calc W ^ m₀ - algebraMap K₀ F γ₀
            = (d / (a j₀ * σ ^ m₀) - algebraMap K₀ F γ₀) -
              (σ ^ p / (a j₀ * σ ^ m₀) * W ^ p +
                ∑ j ∈ Finset.univ.erase j₀, (a j * σ ^ (j.1 + 1) / (a j₀ * σ ^ m₀)) * W ^ (j.1 + 1)) +
              (σ ^ p / (a j₀ * σ ^ m₀) * W ^ p + (W ^ m₀ +
                ∑ j ∈ Finset.univ.erase j₀, (a j * σ ^ (j.1 + 1) / (a j₀ * σ ^ m₀)) * W ^ (j.1 + 1)) -
                d / (a j₀ * σ ^ m₀)) := by ring
          _ = (d / (a j₀ * σ ^ m₀) - algebraMap K₀ F γ₀) -
              (σ ^ p / (a j₀ * σ ^ m₀) * W ^ p +
                ∑ j ∈ Finset.univ.erase j₀, (a j * σ ^ (j.1 + 1) / (a j₀ * σ ^ m₀)) * W ^ (j.1 + 1)) := by
              rw [h0, add_zero]
      rw [hsplit]
      refine (w.map_sub _ _).trans_lt (max_lt hγ_res ?_)
      refine (w.map_add _ _).trans_lt (max_lt ?_ ?_)
      · rw [Valuation.map_mul, map_div₀, Valuation.map_pow, Valuation.map_pow, hσ_val, hW_val,
          one_pow, mul_one, hden_val, div_lt_one₀ haj₀Y_pos]
        exact hsub
      · refine hsum_erase_lt _ fun j hj => ?_
        rw [Valuation.map_mul, map_div₀, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
          hσ_val, hW_val, one_pow, mul_one, hden_val, div_lt_one₀ haj₀Y_pos,
          ← Valuation.map_pow, ← Valuation.map_mul]
        exact hdom j hj
    refine ⟨hW_val, hP_eval, hP_deriv_val, ?_, ?_, ?_⟩
    · rintro ⟨w₀, hw₀⟩
      refine ⟨w₀, ?_⟩
      by_contra hne
      have hpow_sub : w (W ^ m₀ - algebraMap K₀ F (w₀ ^ m₀)) < 1 := by
        rw [map_pow]
        have hw₀_le : w (algebraMap K₀ F w₀) ≤ 1 := by
          by_cases hc : w₀ = 0
          · rw [hc, map_zero, Valuation.map_zero]; exact zero_le
          · exact (htriv w₀ hc).le
        have hfac : ∀ n : ℕ, w (W ^ n - algebraMap K₀ F w₀ ^ n) < 1 := by
          intro n
          induction n with
          | zero => simp [zero_lt_one]
          | succ n ihn =>
            have hr : W ^ (n + 1) - algebraMap K₀ F w₀ ^ (n + 1) =
                W * (W ^ n - algebraMap K₀ F w₀ ^ n) + (W - algebraMap K₀ F w₀) * algebraMap K₀ F w₀ ^ n := by
              rw [pow_succ', pow_succ']; ring
            rw [hr]
            refine (w.map_add _ _).trans_lt (max_lt ?_ ?_)
            · rw [Valuation.map_mul, hW_val, one_mul]; exact ihn
            · rw [Valuation.map_mul, Valuation.map_pow]
              exact (mul_le_mul_of_nonneg_left (pow_le_one' hw₀_le n) zero_le).trans_lt (by simpa using hw₀)
        exact hfac m₀
      have hdiff : algebraMap K₀ F (γ₀ - w₀ ^ m₀) =
          (W ^ m₀ - algebraMap K₀ F (w₀ ^ m₀)) - (W ^ m₀ - algebraMap K₀ F γ₀) := by rw [map_sub]; ring
      have hlt1 : w (algebraMap K₀ F (γ₀ - w₀ ^ m₀)) < 1 := by
        rw [hdiff]; exact (w.map_sub _ _).trans_lt (max_lt hpow_sub hWm₀_res)
      rw [htriv _ (sub_ne_zero.mpr (Ne.symm hne))] at hlt1
      exact lt_irrefl 1 hlt1
    · intro hm1
      simpa [hm1] using hWm₀_res
    · intro hHens w₀ hw₀_ne hw₀_pow
      -- Lift `w₀⁻¹` on the **MONIC** reciprocal polynomial `Q(T) := T^p - C c₀⁻¹ * (∑ C c_j T^{p-(j+1)} + C c_p)`!
      let c₀ : F := d / (a j₀ * σ ^ m₀)
      let cp : F := σ ^ p / (a j₀ * σ ^ m₀)
      let cj : Fin (p - 1) → F := fun j => a j * σ ^ (j.1 + 1) / (a j₀ * σ ^ m₀)
      have hγ₀_ne : γ₀ ≠ 0 := by rw [← hw₀_pow]; exact pow_ne_zero m₀ hw₀_ne
      have hγ₀_val : w (algebraMap K₀ F γ₀) = 1 := htriv γ₀ hγ₀_ne
      have hc₀_val : w c₀ = 1 := by
        have hadd : c₀ = algebraMap K₀ F γ₀ + (c₀ - algebraMap K₀ F γ₀) := by ring
        rw [hadd, w.map_add_of_distinct_val (by rw [hγ₀_val]; exact hγ_res.ne'),
          hγ₀_val, max_eq_left hγ_res.le]
      have hc₀_ne : c₀ ≠ 0 := fun h0 => by rw [h0, Valuation.map_zero] at hc₀_val; exact zero_ne_one hc₀_val
      have hc₀_inv_val : w c₀⁻¹ = 1 := by rw [map_inv₀, hc₀_val, inv_one]
      have hcp_lt : w cp < 1 := by
        dsimp only [cp]; rw [map_div₀, Valuation.map_pow, hσ_val, hden_val, div_lt_one₀ haj₀Y_pos]; exact hsub
      have hcj_lt : ∀ j : Fin (p - 1), j ≠ j₀ → w (cj j) < 1 := fun j hj => by
        dsimp only [cj]; rw [map_div₀, Valuation.map_mul, Valuation.map_pow, hσ_val, hden_val,
          div_lt_one₀ haj₀Y_pos, ← Valuation.map_pow, ← Valuation.map_mul]; exact hdom j hj
      have hcj_le : ∀ j : Fin (p - 1), w (c₀⁻¹ * cj j) ≤ 1 := fun j => by
        rw [Valuation.map_mul, hc₀_inv_val, one_mul]
        by_cases hjj₀ : j = j₀
        · subst hjj₀; dsimp only [cj]; rw [div_self hden_ne, Valuation.map_one]
        · exact (hcj_lt j hjj₀).le
      have hcp_le : w (c₀⁻¹ * cp) ≤ 1 := by rw [Valuation.map_mul, hc₀_inv_val, one_mul]; exact hcp_lt.le
      let QV : Polynomial (ValRing w) :=
        Polynomial.X ^ p -
        (∑ j : Fin (p - 1), Polynomial.C ⟨c₀⁻¹ * cj j, hcj_le j⟩ * Polynomial.X ^ (p - (j.1 + 1)) +
          Polynomial.C ⟨c₀⁻¹ * cp, hcp_le⟩)
      have hQV_monic : QV.Monic := by
        refine (Polynomial.monic_X_pow p).sub_of_left ?_
        rw [Polynomial.degree_X_pow]
        refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_
          (Polynomial.degree_C_le.trans_lt (by exact_mod_cast hp.out.pos)))
        refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        refine (Finset.sup_lt_iff (show (⊥ : WithBot ℕ) < (p : WithBot ℕ) from WithBot.bot_lt_coe p)).mpr ?_
        intro j _
        refine (Polynomial.degree_mul_le _ _).trans_lt ?_
        have h1 : (Polynomial.C (⟨c₀⁻¹ * cj j, hcj_le j⟩ : ValRing w)).degree ≤ 0 := Polynomial.degree_C_le
        have h2 : (Polynomial.X ^ (p - (j.1 + 1)) : Polynomial (ValRing w)).degree =
            ((p - (j.1 + 1) : ℕ) : WithBot ℕ) := Polynomial.degree_X_pow _
        rw [h2]
        calc (Polynomial.C (⟨c₀⁻¹ * cj j, hcj_le j⟩ : ValRing w)).degree + ((p - (j.1 + 1) : ℕ) : WithBot ℕ)
            ≤ 0 + ((p - (j.1 + 1) : ℕ) : WithBot ℕ) := add_le_add h1 le_rfl
          _ = ((p - (j.1 + 1) : ℕ) : WithBot ℕ) := zero_add _
          _ < (p : WithBot ℕ) := by exact_mod_cast (show p - (j.1 + 1) < p by omega)
      let t₀K : K₀ := w₀⁻¹
      have ht₀K_ne : t₀K ≠ 0 := inv_ne_zero hw₀_ne
      let t₀V : ValRing w := ⟨algebraMap K₀ F t₀K, (htriv t₀K ht₀K_ne).le⟩
      have ht₀_val : w t₀V.1 = 1 := htriv t₀K ht₀K_ne
      have hQV_eval_eq : ∀ z : ValRing w, (QV.eval z).1 =
          z.1 ^ p - (∑ j : Fin (p - 1), c₀⁻¹ * cj j * z.1 ^ (p - (j.1 + 1))) - c₀⁻¹ * cp := by
        intro z
        have hmap : (ValRing w).subtype (QV.eval z) =
            (QV.map (ValRing w).subtype).eval ((ValRing w).subtype z) := by
          rw [Polynomial.eval_map]; exact Polynomial.hom_eval₂ QV _ _ z
        change (ValRing w).subtype (QV.eval z) = _
        rw [hmap]
        dsimp only [QV]
        simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_sub,
          Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
          ← Polynomial.coe_evalRingHom, map_sum]
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        change z.1 ^ p - ((∑ j : Fin (p - 1), c₀⁻¹ * cj j * z.1 ^ (p - (j.1 + 1))) + c₀⁻¹ * cp) = _
        ring
      have hQV_eval_lt : w (QV.eval t₀V).1 < 1 := by
        rw [hQV_eval_eq t₀V, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
        have hj₀_c : cj j₀ = 1 := div_self hden_ne
        have ht₀_pow : t₀V.1 ^ p - c₀⁻¹ * 1 * t₀V.1 ^ (p - m₀) =
            t₀V.1 ^ (p - m₀) * c₀⁻¹ * (c₀ - algebraMap K₀ F γ₀) * t₀V.1 ^ m₀ := by
          have htp : t₀V.1 ^ p = t₀V.1 ^ (p - m₀) * t₀V.1 ^ m₀ := by
            rw [← pow_add, Nat.sub_add_cancel hm₀_lt.le]
          have hγt : algebraMap K₀ F γ₀ * t₀V.1 ^ m₀ = 1 := by
            dsimp only [t₀V, t₀K]
            rw [← map_pow, ← map_mul, ← hw₀_pow, inv_pow, mul_inv_cancel₀ (pow_ne_zero m₀ hw₀_ne), map_one]
          rw [htp]
          calc t₀V.1 ^ (p - m₀) * t₀V.1 ^ m₀ - c₀⁻¹ * 1 * t₀V.1 ^ (p - m₀)
              = t₀V.1 ^ (p - m₀) * c₀⁻¹ * (c₀ * t₀V.1 ^ m₀ - 1) := by
                field_simp [hc₀_ne]
            _ = t₀V.1 ^ (p - m₀) * c₀⁻¹ * (c₀ * t₀V.1 ^ m₀ - algebraMap K₀ F γ₀ * t₀V.1 ^ m₀) := by
                rw [hγt]
            _ = t₀V.1 ^ (p - m₀) * c₀⁻¹ * (c₀ - algebraMap K₀ F γ₀) * t₀V.1 ^ m₀ := by ring
        have hrew : t₀V.1 ^ p -
            (c₀⁻¹ * cj j₀ * t₀V.1 ^ (p - m₀) +
              ∑ j ∈ Finset.univ.erase j₀, c₀⁻¹ * cj j * t₀V.1 ^ (p - (j.1 + 1))) - c₀⁻¹ * cp =
            (t₀V.1 ^ p - c₀⁻¹ * 1 * t₀V.1 ^ (p - m₀)) -
            (∑ j ∈ Finset.univ.erase j₀, c₀⁻¹ * cj j * t₀V.1 ^ (p - (j.1 + 1))) - c₀⁻¹ * cp := by
          rw [hj₀_c]; ring
        rw [hrew, ht₀_pow]
        refine (w.map_sub _ _).trans_lt (max_lt ((w.map_sub _ _).trans_lt (max_lt ?_ ?_)) ?_)
        · simp only [Valuation.map_mul, Valuation.map_pow, ht₀_val, hc₀_inv_val, one_pow, one_mul, mul_one]
          exact hγ_res
        · refine hsum_erase_lt _ fun j hj => ?_
          rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, hc₀_inv_val, ht₀_val,
            one_pow, one_mul, mul_one]
          exact hcj_lt j hj
        · rw [Valuation.map_mul, hc₀_inv_val, one_mul]; exact hcp_lt
      have hQV_deriv_eq : w (QV.derivative.eval t₀V).1 = 1 := by
        have hmap : (ValRing w).subtype (QV.derivative.eval t₀V) =
            ((QV.map (ValRing w).subtype).derivative).eval ((ValRing w).subtype t₀V) := by
          rw [Polynomial.derivative_map, Polynomial.eval_map]; exact Polynomial.hom_eval₂ QV.derivative _ _ t₀V
        change w ((ValRing w).subtype (QV.derivative.eval t₀V)) = 1
        rw [hmap]
        have hXp : Polynomial.derivative (Polynomial.X ^ p : Polynomial F) = 0 := by
          rw [Polynomial.derivative_X_pow, CharP.cast_eq_zero, map_zero, zero_mul]
        have hderiv : ((QV.map (ValRing w).subtype).derivative).eval t₀V.1 =
            -(c₀⁻¹ * ((p - m₀ : ℕ) : F) * t₀V.1 ^ (p - m₀ - 1)) -
            ∑ j ∈ Finset.univ.erase j₀, c₀⁻¹ * cj j * ((p - (j.1 + 1) : ℕ) : F) * t₀V.1 ^ (p - (j.1 + 1) - 1) := by
          dsimp only [QV]
          simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
            Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]
          rw [Polynomial.derivative_sub, Polynomial.derivative_add, hXp, zero_sub,
            Polynomial.derivative_C, add_zero, map_sum, Polynomial.eval_neg,
            ← Polynomial.coe_evalRingHom, map_sum,
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
          simp only [Polynomial.coe_evalRingHom, Polynomial.derivative_mul, Polynomial.derivative_C,
            zero_mul, zero_add, Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X]
          have hj₀_c : cj j₀ = 1 := div_self hden_ne
          change -(c₀⁻¹ * cj j₀ * (((p - m₀ : ℕ) : F) * t₀V.1 ^ (p - m₀ - 1)) +
              ∑ j ∈ Finset.univ.erase j₀,
                c₀⁻¹ * cj j * (((p - (j.1 + 1) : ℕ) : F) * t₀V.1 ^ (p - (j.1 + 1) - 1))) = _
          rw [hj₀_c, mul_one]
          have hsum_rew : ∑ j ∈ Finset.univ.erase j₀,
              c₀⁻¹ * cj j * (((p - (j.1 + 1) : ℕ) : F) * t₀V.1 ^ (p - (j.1 + 1) - 1)) =
              ∑ j ∈ Finset.univ.erase j₀,
                c₀⁻¹ * cj j * ((p - (j.1 + 1) : ℕ) : F) * t₀V.1 ^ (p - (j.1 + 1) - 1) :=
            Finset.sum_congr rfl fun j _ => by ring
          rw [hsum_rew]; ring
        change w (((QV.map (ValRing w).subtype).derivative).eval t₀V.1) = 1
        rw [hderiv]
        have hpm₀_ndvd : ¬ p ∣ (p - m₀) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
        have hlead : w (-(c₀⁻¹ * ((p - m₀ : ℕ) : F) * t₀V.1 ^ (p - m₀ - 1))) = 1 := by
          rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow,
            hc₀_inv_val, natCast_val_eq_one_of_not_dvd w p hpm₀_ndvd, ht₀_val, one_pow, one_mul, mul_one]
        have hrest : w (∑ j ∈ Finset.univ.erase j₀,
            c₀⁻¹ * cj j * ((p - (j.1 + 1) : ℕ) : F) * t₀V.1 ^ (p - (j.1 + 1) - 1)) < 1 := by
          refine hsum_erase_lt _ fun j hj => ?_
          rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow,
            hc₀_inv_val, ht₀_val, one_pow, one_mul, mul_one]
          exact (mul_le_mul_of_nonneg_left (natCast_val_le_one w _) zero_le).trans_lt (by simpa using hcj_lt j hj)
        rw [sub_eq_add_neg, w.map_add_of_distinct_val (by rw [hlead, Valuation.map_neg]; exact hrest.ne'),
          hlead, Valuation.map_neg, max_eq_left hrest.le]
      obtain ⟨t₁V, ⟨ht₁_root, ht₁_close⟩, _⟩ :=
        hensel_lift_simple_root w QV hQV_monic t₀V hQV_eval_lt hQV_deriv_eq
      have ht₁_val : w t₁V.1 = 1 := by
        have hadd : t₁V.1 = t₀V.1 + (t₁V.1 - t₀V.1) := by ring
        have hcl : w (t₁V.1 - t₀V.1) < 1 := ht₁_close
        rw [hadd, w.map_add_of_distinct_val (by rw [ht₀_val]; exact hcl.ne'), ht₀_val, max_eq_left hcl.le]
      have ht₁_ne : t₁V.1 ≠ 0 := fun h0 => by rw [h0, Valuation.map_zero] at ht₁_val; exact zero_ne_one ht₁_val
      refine ⟨t₁V.1⁻¹, ?_, ?_⟩
      · have hrew : t₁V.1⁻¹ - algebraMap K₀ F w₀ = -(t₁V.1⁻¹ * algebraMap K₀ F w₀ * (t₁V.1 - t₀V.1)) := by
          dsimp only [t₀V, t₀K]
          have hw0F : algebraMap K₀ F w₀ ≠ 0 := (map_ne_zero_iff _ (algebraMap K₀ F).injective).mpr hw₀_ne
          rw [map_inv₀]; field_simp [ht₁_ne, hw0F]; ring
        rw [hrew, Valuation.map_neg, Valuation.map_mul, Valuation.map_mul, map_inv₀, ht₁_val, inv_one,
          one_mul, htriv w₀ hw₀_ne, one_mul]
        exact ht₁_close
      · have hq0 : (QV.eval t₁V).1 = 0 := by rw [ht₁_root]; rfl
        rw [hQV_eval_eq t₁V] at hq0
        have hmul := congrArg (fun x => -c₀ * (t₁V.1⁻¹) ^ p * x) hq0
        simp only [mul_zero] at hmul
        dsimp only [P_sub]
        rw [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, ← Polynomial.coe_evalRingHom, map_sum,
          Polynomial.coe_evalRingHom, Polynomial.eval_C]
        simp only [Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        change cp * (t₁V.1⁻¹) ^ p + (∑ j : Fin (p - 1), cj j * (t₁V.1⁻¹) ^ (j.1 + 1)) - c₀ = 0
        rw [← hmul, mul_sub, mul_sub, Finset.mul_sum]
        have h1 : -c₀ * (t₁V.1⁻¹) ^ p * t₁V.1 ^ p = -c₀ := by
          rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ ht₁_ne, one_pow, mul_one]
        have h2 : -c₀ * (t₁V.1⁻¹) ^ p * (c₀⁻¹ * cp) = -(cp * (t₁V.1⁻¹) ^ p) := by
          field_simp [hc₀_ne]
        have h3 : ∑ j : Fin (p - 1), -c₀ * (t₁V.1⁻¹) ^ p * (c₀⁻¹ * cj j * t₁V.1 ^ (p - (j.1 + 1))) =
            -(∑ j : Fin (p - 1), cj j * (t₁V.1⁻¹) ^ (j.1 + 1)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj_le : j.1 + 1 ≤ p := by have := j.2; omega
          have hsplit : (t₁V.1⁻¹) ^ p = (t₁V.1⁻¹) ^ (p - (j.1 + 1)) * (t₁V.1⁻¹) ^ (j.1 + 1) := by
            rw [← pow_add, Nat.sub_add_cancel hj_le]
          rw [hsplit]
          calc -c₀ * ((t₁V.1⁻¹) ^ (p - (j.1 + 1)) * (t₁V.1⁻¹) ^ (j.1 + 1)) *
                (c₀⁻¹ * cj j * t₁V.1 ^ (p - (j.1 + 1)))
              = -(c₀ * c₀⁻¹) * (((t₁V.1⁻¹) ^ (p - (j.1 + 1)) * t₁V.1 ^ (p - (j.1 + 1))) *
                (cj j * (t₁V.1⁻¹) ^ (j.1 + 1))) := by ring
            _ = -1 * (1 * (cj j * (t₁V.1⁻¹) ^ (j.1 + 1))) := by
                rw [mul_inv_cancel₀ hc₀_ne, ← mul_pow, inv_mul_cancel₀ ht₁_ne, one_pow]
            _ = -(cj j * (t₁V.1⁻¹) ^ (j.1 + 1)) := by ring
        rw [h1, h2, h3]; ring
  · -- Case 2: Critical (`w Y ^ p = w (a j₀ * Y ^ m₀)`)
    intro hcrit α₀ γ₀ σ hα₀_ne hσ_ne haj₀_eq hγ_res W P_crit
    have hα₀_val : w (algebraMap K₀ F α₀) = 1 := htriv α₀ hα₀_ne
    have hσ_val : w σ = w Y := by
      have h1 : w Y ^ (p - m₀) = w σ ^ (p - m₀) := by
        have hmul : w Y ^ (p - m₀) * w Y ^ m₀ = w σ ^ (p - m₀) * w Y ^ m₀ := by
          rw [← pow_add, Nat.sub_add_cancel hm₀_lt.le, hcrit, haj₀_eq, Valuation.map_mul,
            Valuation.map_mul, hα₀_val, one_mul, Valuation.map_pow, Valuation.map_pow]
        exact mul_right_cancel₀ (pow_ne_zero m₀ hY_pos.ne') hmul
      have hne0 : p - m₀ ≠ 0 := by omega
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h2 : w σ ^ (p - m₀) < w Y ^ (p - m₀) := pow_lt_pow_left₀ hlt zero_le hne0
        exact h2.ne' h1
      · have h2 : w Y ^ (p - m₀) < w σ ^ (p - m₀) := pow_lt_pow_left₀ hgt zero_le hne0
        exact h2.ne h1
    have hW_val : w W = 1 := by
      dsimp only [W]; rw [map_div₀, hσ_val, div_self hY_pos.ne']
    have hσp_pos : 0 < w σ ^ p := pow_pos (hσ_val.symm ▸ hY_pos) p
    have hcj_lt : ∀ j : Fin (p - 1), j ≠ j₀ → w (a j / σ ^ (p - (j.1 + 1))) < 1 := by
      intro j hj
      rw [map_div₀, Valuation.map_pow, hσ_val]
      have hpos : 0 < w Y ^ (p - (j.1 + 1)) := pow_pos hY_pos _
      rw [div_lt_one₀ hpos]
      have hmul_lt : w (a j) * w Y ^ (j.1 + 1) < w Y ^ (p - (j.1 + 1)) * w Y ^ (j.1 + 1) := by
        rw [← pow_add, Nat.sub_add_cancel (by have := j.2; omega), ← Valuation.map_pow,
          ← Valuation.map_mul, hcrit]
        exact hdom j hj
      exact lt_of_mul_lt_mul_right hmul_lt zero_le
    have hcj₀_eq : a j₀ / σ ^ (p - m₀) = algebraMap K₀ F α₀ := by
      rw [haj₀_eq, mul_div_cancel_right₀ _ (pow_ne_zero _ hσ_ne)]
    have hP_eval : P_crit.eval W = 0 := by
      dsimp only [P_crit, W]
      rw [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        ← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_C, div_pow]
      have h2 : ∑ j : Fin (p - 1),
          (Polynomial.C (a j / σ ^ (p - (j.1 + 1))) * Polynomial.X ^ (j.1 + 1)).eval (Y / σ) =
          (∑ j : Fin (p - 1), a j * Y ^ (j.1 + 1)) / σ ^ p := by
        conv_rhs => rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, div_pow]
        have hσp : σ ^ p = σ ^ (p - (j.1 + 1)) * σ ^ (j.1 + 1) := by
          rw [← pow_add, Nat.sub_add_cancel (by have := j.2; omega)]
        rw [hσp]
        have h1 : σ ^ (p - (j.1 + 1)) ≠ 0 := pow_ne_zero _ hσ_ne
        have h2 : σ ^ (j.1 + 1) ≠ 0 := pow_ne_zero _ hσ_ne
        field_simp [h1, h2]
      rw [h2, ← add_div, hferoc, sub_self]
    have hderiv_val_at : ∀ z : F, w z = 1 → w (P_crit.derivative.eval z) = 1 := by
      intro z hz_val
      have hd_eq : P_crit.derivative.eval z =
          algebraMap K₀ F α₀ * (m₀ : F) * z ^ (m₀ - 1) +
          ∑ j ∈ Finset.univ.erase j₀,
            (a j / σ ^ (p - (j.1 + 1))) * ((j.1 + 1 : ℕ) : F) * z ^ j.1 := by
        dsimp only [P_crit]
        have hXp : Polynomial.derivative (Polynomial.X ^ p : Polynomial F) = 0 := by
          rw [Polynomial.derivative_X_pow, CharP.cast_eq_zero, map_zero, zero_mul]
        rw [Polynomial.derivative_sub, Polynomial.derivative_add, hXp, zero_add,
          Polynomial.derivative_C, sub_zero, map_sum, ← Polynomial.coe_evalRingHom, map_sum,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
        simp only [Polynomial.coe_evalRingHom]
        congr 1
        · rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
            Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            hcj₀_eq]; ring
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
            Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            Nat.add_sub_cancel]; ring
      rw [hd_eq]
      have hlead : w (algebraMap K₀ F α₀ * (m₀ : F) * z ^ (m₀ - 1)) = 1 := by
        rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, hα₀_val, hw_m₀, hz_val,
          one_pow, one_mul, mul_one]
      have hrest : w (∑ j ∈ Finset.univ.erase j₀,
          (a j / σ ^ (p - (j.1 + 1))) * ((j.1 + 1 : ℕ) : F) * z ^ j.1) < 1 := by
        refine hsum_erase_lt _ fun j hj => ?_
        rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, hz_val, one_pow, mul_one]
        exact (mul_le_mul_of_nonneg_left (natCast_val_le_one w _) zero_le).trans_lt (by simpa using hcj_lt j hj)
      rw [w.map_add_of_distinct_val (by rw [hlead]; exact hrest.ne'), hlead, max_eq_left hrest.le]
    have hP_deriv_val : w (P_crit.derivative.eval W) = 1 := hderiv_val_at W hW_val
    refine ⟨hW_val, hP_eval, hP_deriv_val, ?_, ?_⟩
    · rintro ⟨w₀, hw₀⟩
      have hw₀_ne : w₀ ≠ 0 := by
        intro h0; rw [h0, map_zero, sub_zero, hW_val] at hw₀; exact lt_irrefl 1 hw₀
      refine ⟨w₀, hw₀_ne, ?_⟩
      by_contra hne
      have hw₀_val : w (algebraMap K₀ F w₀) = 1 := htriv w₀ hw₀_ne
      have hfac : ∀ n : ℕ, w (W ^ n - algebraMap K₀ F w₀ ^ n) < 1 := by
        intro n
        induction n with
        | zero => simp [zero_lt_one]
        | succ n ihn =>
          have hr : W ^ (n + 1) - algebraMap K₀ F w₀ ^ (n + 1) =
              W * (W ^ n - algebraMap K₀ F w₀ ^ n) + (W - algebraMap K₀ F w₀) * algebraMap K₀ F w₀ ^ n := by
            rw [pow_succ', pow_succ']; ring
          rw [hr]
          refine (w.map_add _ _).trans_lt (max_lt ?_ ?_)
          · rw [Valuation.map_mul, hW_val, one_mul]; exact ihn
          · rw [Valuation.map_mul, Valuation.map_pow, hw₀_val, one_pow, mul_one]; exact hw₀
      have hcrit_res : w (W ^ p + algebraMap K₀ F α₀ * W ^ m₀ - algebraMap K₀ F γ₀) < 1 := by
        have hsplit : W ^ p + algebraMap K₀ F α₀ * W ^ m₀ - algebraMap K₀ F γ₀ =
            (d / σ ^ p - algebraMap K₀ F γ₀) -
            ∑ j ∈ Finset.univ.erase j₀, (a j / σ ^ (p - (j.1 + 1))) * W ^ (j.1 + 1) := by
          have h0 := hP_eval
          dsimp only [P_crit] at h0
          rw [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
            ← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_C,
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)] at h0
          have hj₀_ev : (Polynomial.C (a j₀ / σ ^ (p - m₀)) * Polynomial.X ^ m₀).eval W =
              algebraMap K₀ F α₀ * W ^ m₀ := by
            simp [hcj₀_eq]
          have hrest_ev : ∑ j ∈ Finset.univ.erase j₀,
              (Polynomial.C (a j / σ ^ (p - (j.1 + 1))) * Polynomial.X ^ (j.1 + 1)).eval W =
              ∑ j ∈ Finset.univ.erase j₀, (a j / σ ^ (p - (j.1 + 1))) * W ^ (j.1 + 1) :=
            Finset.sum_congr rfl fun j _ => by simp
          rw [hj₀_ev, hrest_ev] at h0
          calc W ^ p + algebraMap K₀ F α₀ * W ^ m₀ - algebraMap K₀ F γ₀
              = (d / σ ^ p - algebraMap K₀ F γ₀) -
                (∑ j ∈ Finset.univ.erase j₀, (a j / σ ^ (p - (j.1 + 1))) * W ^ (j.1 + 1)) +
                (W ^ p + (algebraMap K₀ F α₀ * W ^ m₀ +
                  ∑ j ∈ Finset.univ.erase j₀, (a j / σ ^ (p - (j.1 + 1))) * W ^ (j.1 + 1)) -
                  d / σ ^ p) := by ring
            _ = (d / σ ^ p - algebraMap K₀ F γ₀) -
                ∑ j ∈ Finset.univ.erase j₀, (a j / σ ^ (p - (j.1 + 1))) * W ^ (j.1 + 1) := by
                rw [h0, add_zero]
        rw [hsplit]
        refine (w.map_sub _ _).trans_lt (max_lt hγ_res (hsum_erase_lt _ fun j hj => ?_))
        rw [Valuation.map_mul, Valuation.map_pow, hW_val, one_pow, mul_one]
        exact hcj_lt j hj
      have hdiff : algebraMap K₀ F (γ₀ - (w₀ ^ p + α₀ * w₀ ^ m₀)) =
          (W ^ p - algebraMap K₀ F w₀ ^ p) +
          algebraMap K₀ F α₀ * (W ^ m₀ - algebraMap K₀ F w₀ ^ m₀) -
          (W ^ p + algebraMap K₀ F α₀ * W ^ m₀ - algebraMap K₀ F γ₀) := by
        simp only [map_sub, map_add, map_mul, map_pow]; ring
      have hlt1 : w (algebraMap K₀ F (γ₀ - (w₀ ^ p + α₀ * w₀ ^ m₀))) < 1 := by
        rw [hdiff]
        refine (w.map_sub _ _).trans_lt (max_lt ((w.map_add _ _).trans_lt (max_lt (hfac p) ?_)) hcrit_res)
        rw [Valuation.map_mul, hα₀_val, one_mul]; exact hfac m₀
      rw [htriv _ (sub_ne_zero.mpr (Ne.symm hne))] at hlt1
      exact lt_irrefl 1 hlt1
    · intro hHens w₀ hw₀_ne hw₀_eq
      have hcj_le : ∀ j : Fin (p - 1), w (a j / σ ^ (p - (j.1 + 1))) ≤ 1 := fun j => by
        by_cases hjj₀ : j = j₀
        · subst hjj₀; rw [hcj₀_eq, hα₀_val]
        · exact (hcj_lt j hjj₀).le
      have hd_le : w (d / σ ^ p) ≤ 1 := by
        have hγ_le : w (algebraMap K₀ F γ₀) ≤ 1 := by
          by_cases h0 : γ₀ = 0
          · rw [h0, map_zero, Valuation.map_zero]; exact zero_le
          · exact (htriv γ₀ h0).le
        have hadd : d / σ ^ p = (d / σ ^ p - algebraMap K₀ F γ₀) + algebraMap K₀ F γ₀ := by ring
        rw [hadd]; exact (w.map_add _ _).trans (max_le hγ_res.le hγ_le)
      let PV : Polynomial (ValRing w) :=
        Polynomial.X ^ p +
        ∑ j : Fin (p - 1), Polynomial.C ⟨a j / σ ^ (p - (j.1 + 1)), hcj_le j⟩ *
          Polynomial.X ^ (j.1 + 1) -
        Polynomial.C ⟨d / σ ^ p, hd_le⟩
      have hPV_monic : PV.Monic := by
        have hsum_lt : (∑ j : Fin (p - 1), Polynomial.C (⟨a j / σ ^ (p - (j.1 + 1)), hcj_le j⟩ : ValRing w) *
            Polynomial.X ^ (j.1 + 1)).degree < (Polynomial.X ^ p : Polynomial (ValRing w)).degree := by
          rw [Polynomial.degree_X_pow]
          refine (Polynomial.degree_sum_le _ _).trans_lt ?_
          refine (Finset.sup_lt_iff (show (⊥ : WithBot ℕ) < (p : WithBot ℕ) from WithBot.bot_lt_coe p)).mpr ?_
          intro j _
          refine (Polynomial.degree_mul_le _ _).trans_lt ?_
          have h1 : (Polynomial.C (⟨a j / σ ^ (p - (j.1 + 1)), hcj_le j⟩ : ValRing w)).degree ≤ 0 :=
            Polynomial.degree_C_le
          rw [Polynomial.degree_X_pow]
          calc (Polynomial.C (⟨a j / σ ^ (p - (j.1 + 1)), hcj_le j⟩ : ValRing w)).degree +
                ((j.1 + 1 : ℕ) : WithBot ℕ)
              ≤ 0 + ((j.1 + 1 : ℕ) : WithBot ℕ) := add_le_add h1 le_rfl
            _ = ((j.1 + 1 : ℕ) : WithBot ℕ) := zero_add _
            _ < (p : WithBot ℕ) := by exact_mod_cast (show j.1 + 1 < p by have := j.2; omega)
        have hm1 : (Polynomial.X ^ p + ∑ j : Fin (p - 1),
            Polynomial.C (⟨a j / σ ^ (p - (j.1 + 1)), hcj_le j⟩ : ValRing w) *
              Polynomial.X ^ (j.1 + 1)).Monic :=
          (Polynomial.monic_X_pow p).add_of_left hsum_lt
        refine hm1.sub_of_left ?_
        rw [Polynomial.degree_add_eq_left_of_degree_lt hsum_lt, Polynomial.degree_X_pow]
        exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast hp.out.pos)
      have hPV_map : PV.map (ValRing w).subtype = P_crit := by
        dsimp only [PV, P_crit]
        simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]
        rfl
      let aV : ValRing w := ⟨algebraMap K₀ F w₀, (htriv w₀ hw₀_ne).le⟩
      have haV_val : w aV.1 = 1 := htriv w₀ hw₀_ne
      have hPV_eval_lt : w (PV.eval aV).1 < 1 := by
        have hev : (PV.eval aV).1 = P_crit.eval aV.1 := by
          change (ValRing w).subtype (PV.eval aV) = _
          rw [← hPV_map, Polynomial.eval_map]; exact Polynomial.hom_eval₂ PV _ _ aV
        rw [hev]
        have hsplit : P_crit.eval aV.1 =
            (∑ j ∈ Finset.univ.erase j₀, (a j / σ ^ (p - (j.1 + 1))) * aV.1 ^ (j.1 + 1)) -
            (d / σ ^ p - algebraMap K₀ F γ₀) := by
          dsimp only [P_crit]
          rw [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
            ← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_C,
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
          have hj₀_ev : (Polynomial.C (a j₀ / σ ^ (p - m₀)) * Polynomial.X ^ m₀).eval aV.1 =
              algebraMap K₀ F α₀ * aV.1 ^ m₀ := by simp [hcj₀_eq]
          have hrest_ev : ∑ j ∈ Finset.univ.erase j₀,
              (Polynomial.C (a j / σ ^ (p - (j.1 + 1))) * Polynomial.X ^ (j.1 + 1)).eval aV.1 =
              ∑ j ∈ Finset.univ.erase j₀, (a j / σ ^ (p - (j.1 + 1))) * aV.1 ^ (j.1 + 1) :=
            Finset.sum_congr rfl fun j _ => by simp
          rw [hj₀_ev, hrest_ev]
          have hsum0 : aV.1 ^ p + algebraMap K₀ F α₀ * aV.1 ^ m₀ = algebraMap K₀ F γ₀ := by
            dsimp only [aV]; rw [← map_pow, ← map_pow, ← map_mul, ← map_add, hw₀_eq]
          calc aV.1 ^ p + (algebraMap K₀ F α₀ * aV.1 ^ m₀ +
                ∑ j ∈ Finset.univ.erase j₀, (a j / σ ^ (p - (j.1 + 1))) * aV.1 ^ (j.1 + 1)) - d / σ ^ p
              = (aV.1 ^ p + algebraMap K₀ F α₀ * aV.1 ^ m₀) +
                (∑ j ∈ Finset.univ.erase j₀, (a j / σ ^ (p - (j.1 + 1))) * aV.1 ^ (j.1 + 1)) - d / σ ^ p := by
                ring
            _ = algebraMap K₀ F γ₀ +
                (∑ j ∈ Finset.univ.erase j₀, (a j / σ ^ (p - (j.1 + 1))) * aV.1 ^ (j.1 + 1)) - d / σ ^ p := by
                rw [hsum0]
            _ = (∑ j ∈ Finset.univ.erase j₀, (a j / σ ^ (p - (j.1 + 1))) * aV.1 ^ (j.1 + 1)) -
                (d / σ ^ p - algebraMap K₀ F γ₀) := by ring
        rw [hsplit]
        refine (w.map_sub _ _).trans_lt (max_lt (hsum_erase_lt _ fun j hj => ?_) hγ_res)
        rw [Valuation.map_mul, Valuation.map_pow, haV_val, one_pow, mul_one]
        exact hcj_lt j hj
      have hPV_deriv_eq : w (PV.derivative.eval aV).1 = 1 := by
        have hdv : (PV.derivative.eval aV).1 = P_crit.derivative.eval aV.1 := by
          change (ValRing w).subtype (PV.derivative.eval aV) = _
          rw [← hPV_map, Polynomial.derivative_map, Polynomial.eval_map]
          exact Polynomial.hom_eval₂ PV.derivative _ _ aV
        rw [hdv, hderiv_val_at aV.1 haV_val]
      obtain ⟨bV, ⟨hbV_root, hbV_close⟩, _⟩ :=
        hensel_lift_simple_root w PV hPV_monic aV hPV_eval_lt hPV_deriv_eq
      refine ⟨bV.1, hbV_close, ?_⟩
      have h0 : (PV.eval bV).1 = 0 := by rw [hbV_root]; rfl
      rw [← hPV_map, Polynomial.eval_map]
      exact (Polynomial.hom_eval₂ PV (RingHom.id _) (ValRing w).subtype bV).symm.trans h0
  · -- Case 3: Supercritical (`w (a j₀ * Y ^ m₀) < w Y ^ p`)
    intro hsup
    have hsum_lt : w (∑ j : Fin (p - 1), a j * Y ^ (j.1 + 1)) < w (Y ^ p) := by
      rw [Valuation.map_pow]
      refine val_sum_lt_of_forall_fin w _ (pow_pos hY_pos p) fun j => ?_
      by_cases hjj₀ : j = j₀
      · subst hjj₀; exact hsup
      · exact (hdom j hjj₀).trans hsup
    have hYp_eq_d : w Y ^ p = w d := by
      rw [← hferoc, w.map_add_of_distinct_val hsum_lt.ne', max_eq_left hsum_lt.le, Valuation.map_pow]
    refine ⟨hYp_eq_d, ?_⟩
    intro τ c₁ hτ_ne hτ_pow hc₁_res W
    have hτ_val : w τ = w Y := by
      have heq : w τ ^ p = w Y ^ p := hτ_pow.trans hYp_eq_d.symm
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (pow_lt_pow_left₀ hlt zero_le hp.out.ne_zero).ne heq
      · exact (pow_lt_pow_left₀ hgt zero_le hp.out.ne_zero).ne' heq
    have hW_val : w W = 1 := by
      dsimp only [W]; rw [map_div₀, hτ_val, div_self hY_pos.ne']
    -- Rescale `hferoc` by `τ^p` and invoke Wave 8's `ferocious_perturbation_residue_preserved_iff`!
    let a_sc : Fin p → F := fun k =>
      if hk : k.1 = 0 then 0 else a ⟨k.1 - 1, by have := k.2; omega⟩ / τ ^ (p - k.1)
    have ha_sc0 : a_sc ⟨0, hp.out.pos⟩ = 0 := by simp [a_sc]
    have ha_sc_lt : ∀ k : Fin p, w (a_sc k) < 1 := by
      intro k
      dsimp only [a_sc]
      split_ifs with hk
      · simp [zero_lt_one]
      · let j : Fin (p - 1) := ⟨k.1 - 1, by have := k.2; omega⟩
        have hjk : j.1 + 1 = k.1 := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)
        rw [map_div₀, Valuation.map_pow, hτ_val, div_lt_one₀ (pow_pos hY_pos _)]
        have hmul_lt : w (a j) * w Y ^ k.1 < w Y ^ (p - k.1) * w Y ^ k.1 := by
          rw [← pow_add, Nat.sub_add_cancel k.2.le, ← hjk, ← Valuation.map_pow, ← Valuation.map_mul]
          by_cases hjj₀ : j = j₀
          · rw [hjj₀]; exact hsup
          · exact (hdom j hjj₀).trans hsup
        exact lt_of_mul_lt_mul_right hmul_lt zero_le
    have hferoc_W : W ^ p + ∑ k : Fin p, a_sc k * W ^ (k : ℕ) = d / τ ^ p := by
      have hsum_eq : ∑ k : Fin p, a_sc k * W ^ (k : ℕ) =
          (∑ j : Fin (p - 1), a j * Y ^ (j.1 + 1)) / τ ^ p := by
        conv_rhs => rw [div_eq_mul_inv, Finset.sum_mul]
        have hp_eq : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.out.pos).symm
        let e_fin : Fin ((p - 1) + 1) ≃ Fin p := finCongr hp_eq.symm
        rw [← Equiv.sum_comp e_fin, Fin.sum_univ_succ]
        have h0_zero : a_sc (e_fin 0) * W ^ (e_fin 0 : ℕ) = 0 := by
          have hv0 : (e_fin 0).1 = 0 := rfl
          dsimp only [a_sc]; simp only [hv0, ↓reduceDIte, zero_mul]
        rw [h0_zero, zero_add]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hjsucc : (e_fin j.succ).1 = j.1 + 1 := rfl
        dsimp only [a_sc]
        split_ifs with h0
        · exact absurd h0 (by rw [hjsucc]; exact Nat.succ_ne_zero j.1)
        · have hj_eq : (⟨(e_fin j.succ).1 - 1, by have := (e_fin j.succ).2; omega⟩ : Fin (p - 1)) = j :=
            Fin.ext (by dsimp; rw [hjsucc]; omega)
          rw [hj_eq, hjsucc]
          dsimp only [W]
          rw [div_pow]
          have hτp : τ ^ p = τ ^ (p - (j.1 + 1)) * τ ^ (j.1 + 1) := by
            rw [← pow_add, Nat.sub_add_cancel (by have := j.2; omega)]
          rw [hτp]
          have h1 : τ ^ (p - (j.1 + 1)) ≠ 0 := pow_ne_zero _ hτ_ne
          have h2 : τ ^ (j.1 + 1) ≠ 0 := pow_ne_zero _ hτ_ne
          field_simp [h1, h2]
      rw [hsum_eq]
      dsimp only [W]
      rw [div_pow, ← add_div, hferoc]
    have hiff := (ferocious_perturbation_residue_preserved_iff w p htriv a_sc ha_sc0 ha_sc_lt
      hferoc_W hc₁_res).2
    exact ⟨hW_val, hiff⟩

end FerociousAbsoluteUnwinding

/-! ## Section 3: Generalized Cartier–Weil Selective $p$-Basis Unwinding (Target 2B Part 1) -/

section CartierWeilSelectivePBasisUnwinding

/-- The pure-inseparable degree-`p` polynomial `X^p - t₀` over `E`. -/
noncomputable abbrev CartierPoly (E : Type*) [Field E] (p : ℕ) (t₀ : E) : Polynomial E :=
  Polynomial.X ^ p - Polynomial.C t₀

/-- The Cartier–Weil algebra `E[θ] = E[X]/(X^p - t₀)` over a char-`p` field `E` with `t₀ ∉ E^p`. -/
noncomputable abbrev CartierAlg (E : Type*) [Field E] (p : ℕ) (t₀ : E) : Type _ :=
  AdjoinRoot (CartierPoly E p t₀)

/-- The canonical generator `θ = t₀^{1/p}` in `CartierAlg E p t₀`. -/
noncomputable def cartierTheta (E : Type*) [Field E] (p : ℕ) (t₀ : E) : CartierAlg E p t₀ :=
  AdjoinRoot.root (CartierPoly E p t₀)

/-- `CartierPoly E p t₀` is nonzero for any prime `p`. -/
theorem cartierPoly_ne_zero (E : Type*) [Field E] (p : ℕ) [hp : Fact p.Prime] (t₀ : E) :
    CartierPoly E p t₀ ≠ 0 :=
  (Polynomial.monic_X_pow_sub_C t₀ hp.out.ne_zero).ne_zero

/-- `θ^p = t₀` inside `CartierAlg E p t₀`. -/
theorem cartierTheta_pow_p (E : Type*) [Field E] (p : ℕ) (t₀ : E) :
    cartierTheta E p t₀ ^ p = algebraMap E (CartierAlg E p t₀) t₀ := by
  have hroot : Polynomial.aeval (cartierTheta E p t₀) (CartierPoly E p t₀) = 0 :=
    AdjoinRoot.aeval_eq (CartierPoly E p t₀) ▸ by
      change AdjoinRoot.mk (CartierPoly E p t₀) (CartierPoly E p t₀) = 0
      exact AdjoinRoot.mk_self
  simp only [CartierPoly, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    sub_eq_zero] at hroot
  exact hroot

/-- The explicit `E`-basis `{1, θ, ..., θ^{p-1}}` of `CartierAlg E p t₀` indexed by `Fin p`. -/
noncomputable def cartierBasis (E : Type*) [Field E] (p : ℕ) [hp : Fact p.Prime] (t₀ : E) :
    Module.Basis (Fin p) E (CartierAlg E p t₀) :=
  (AdjoinRoot.powerBasis (cartierPoly_ne_zero E p t₀)).basis.reindex
    (finCongr (Polynomial.natDegree_X_pow_sub_C (R := E) t₀))

/-- Evaluating the `k`-th basis element of `cartierBasis` gives `θ^k`. -/
theorem cartierBasis_apply (E : Type*) [Field E] (p : ℕ) [hp : Fact p.Prime] (t₀ : E) (k : Fin p) :
    cartierBasis E p t₀ k = cartierTheta E p t₀ ^ (k : ℕ) := by
  simp only [cartierBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
    AdjoinRoot.powerBasis_gen, cartierTheta]
  rfl

/-- `Module.finrank E (CartierAlg E p t₀) = p`. -/
theorem cartierAlg_finrank (E : Type*) [Field E] (p : ℕ) [hp : Fact p.Prime] (t₀ : E) :
    Module.finrank E (CartierAlg E p t₀) = p := by
  rw [Module.finrank_eq_card_basis (cartierBasis E p t₀), Fintype.card_fin]

/-- The Frobenius–Cartier ring homomorphism `cartierFrobHom : E[θ] →+* E`, sending
`∑_{k<p} u_k θ^k ↦ ∑_{k<p} u_k^p t₀^k`. -/
noncomputable def cartierFrobHom (E : Type*) [Field E] (p : ℕ) [hp : Fact p.Prime] [CharP E p]
    (t₀ : E) : CartierAlg E p t₀ →+* E :=
  AdjoinRoot.lift (frobenius E p) t₀ (by
    simp only [CartierPoly, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
      frobenius_def, sub_self])

theorem cartierFrobHom_algebraMap (E : Type*) [Field E] (p : ℕ) [hp : Fact p.Prime] [CharP E p]
    (t₀ c : E) :
    cartierFrobHom E p t₀ (algebraMap E (CartierAlg E p t₀) c) = c ^ p := by
  change AdjoinRoot.lift (frobenius E p) t₀ _ (AdjoinRoot.of _ c) = c ^ p
  rw [AdjoinRoot.lift_of, frobenius_def]

theorem cartierFrobHom_theta (E : Type*) [Field E] (p : ℕ) [hp : Fact p.Prime] [CharP E p]
    (t₀ : E) :
    cartierFrobHom E p t₀ (cartierTheta E p t₀) = t₀ := by
  exact AdjoinRoot.lift_root _

/-- Fundamental identity: `algebraMap E (CartierAlg E p t₀) (cartierFrobHom a) = a ^ p`
for every `a ∈ E[θ]`. -/
theorem algebraMap_cartierFrobHom (E : Type*) [Field E] (p : ℕ) [hp : Fact p.Prime] [CharP E p]
    (t₀ : E) (a : CartierAlg E p t₀) :
    algebraMap E (CartierAlg E p t₀) (cartierFrobHom E p t₀ a) = a ^ p := by
  have _ : Nontrivial (CartierAlg E p t₀) :=
    ⟨⟨cartierBasis E p t₀ ⟨0, hp.out.pos⟩, 0, (cartierBasis E p t₀).ne_zero _⟩⟩
  have _ : CharP (CartierAlg E p t₀) p :=
    charP_of_injective_algebraMap (algebraMap E (CartierAlg E p t₀)).injective p
  induction a using AdjoinRoot.induction_on with
  | ih g =>
    change algebraMap E (CartierAlg E p t₀)
        (AdjoinRoot.lift (frobenius E p) t₀ _ (AdjoinRoot.mk _ g)) =
      (AdjoinRoot.mk (CartierPoly E p t₀) g) ^ p
    rw [AdjoinRoot.lift_mk]
    induction g using Polynomial.induction_on' with
    | add f₁ f₂ ih₁ ih₂ =>
      rw [Polynomial.eval₂_add, map_add, map_add, add_pow_char, ih₁, ih₂]
    | monomial n c =>
      rw [Polynomial.eval₂_monomial, frobenius_def, map_mul, map_pow, map_pow,
        ← cartierTheta_pow_p E p t₀, ← pow_mul, mul_comm p n, pow_mul, ← mul_pow]
      congr 1
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      rfl

/-- Explicit Cartier expansion formula: `cartierFrobHom (∑ u_k θ^k) = ∑ u_k^p t₀^k`. -/
theorem cartierFrobHom_sum_basis (E : Type*) [Field E] (p : ℕ) [hp : Fact p.Prime] [CharP E p]
    (t₀ : E) (u : Fin p → E) :
    cartierFrobHom E p t₀ (∑ k : Fin p, algebraMap E (CartierAlg E p t₀) (u k) *
        cartierTheta E p t₀ ^ (k : ℕ)) =
      ∑ k : Fin p, u k ^ p * t₀ ^ (k : ℕ) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, cartierFrobHom_algebraMap, cartierFrobHom_theta]

/-- When `t₀ ∉ E^p`, `cartierFrobHom : E[θ] →+* E` is injective (and bijective whenever
`[E : E^p] = p`, i.e., every `y ∈ E` has a Cartier expansion `∑ u_k^p t₀^k`)! -/
theorem cartierFrobHom_injective_and_bijective_of_pBasis
    (E : Type*) [Field E] (p : ℕ) [hp : Fact p.Prime] [CharP E p]
    {t₀ : E} (ht₀ : ∀ x : E, x ^ p ≠ t₀) :
    Function.Injective (cartierFrobHom E p t₀) ∧
    ((∀ y : E, ∃ u : Fin p → E, y = ∑ k : Fin p, u k ^ p * t₀ ^ (k : ℕ)) →
      Function.Bijective (cartierFrobHom E p t₀)) := by
  have _ : Fact (Irreducible (CartierPoly E p t₀)) := ⟨irreducible_X_pow_prime_sub_C p ht₀⟩
  have hinj : Function.Injective (cartierFrobHom E p t₀) := (cartierFrobHom E p t₀).injective
  refine ⟨hinj, fun hsurj => ⟨hinj, fun y => ?_⟩⟩
  obtain ⟨u, rfl⟩ := hsurj y
  exact ⟨∑ k : Fin p, algebraMap E (CartierAlg E p t₀) (u k) * cartierTheta E p t₀ ^ (k : ℕ),
    cartierFrobHom_sum_basis E p t₀ u⟩

/-- **Exact Norm–Frobenius Identity (`Norm_{E[θ]/E}(α) = cartierFrobHom α`):**
For every `α ∈ E[θ]`, the field norm `Algebra.norm E α` equals `cartierFrobHom α` (proved via the
Frobenius power identity `(lmul α)^p = (cartierFrobHom α) • id` in `CharP E p`)! -/
theorem cartier_norm_eq_frob
    (E : Type*) [Field E] (p : ℕ) [hp : Fact p.Prime] [CharP E p]
    {t₀ : E} (α : CartierAlg E p t₀) :
    Algebra.norm E α = cartierFrobHom E p t₀ α := by
  let A := CartierAlg E p t₀
  let f : Module.End E A := Algebra.lmul E A α
  have hpow : f ^ p = (cartierFrobHom E p t₀ α) • (LinearMap.id : Module.End E A) := by
    have h1 : f ^ p = Algebra.lmul E A (α ^ p) := (map_pow (Algebra.lmul E A) α p).symm
    rw [h1, ← algebraMap_cartierFrobHom E p t₀ α]
    ext x
    simp [Algebra.smul_def]
    rfl
  have hdet_pow : (Algebra.norm E α) ^ p = (cartierFrobHom E p t₀ α) ^ p := by
    rw [Algebra.norm_apply E α]
    change (LinearMap.det f) ^ p = _
    rw [← map_pow LinearMap.det f p, hpow, LinearMap.det_smul, LinearMap.det_id, mul_one,
      cartierAlg_finrank E p t₀]
  have hsub0 : (Algebra.norm E α - cartierFrobHom E p t₀ α) ^ p = 0 := by
    rw [sub_pow_char, hdet_pow, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub0)

/-- **Exact Cartier–Weil Determinant Theorem (`det_E(Weil(M)) = cartierFrobHom(det_{E[θ]}(M))`):**
For ANY `r × r` matrix `M` over `E[θ]`, the determinant of its `E`-linear Weil restriction on
`(Fin r → E[θ]) ≅ E^{pr}` equals `cartierFrobHom (M.det)` — hence the Weil-restricted `pr × pr`
linear map is invertible over `E` **IFF** `M.det ≠ 0` over `E[θ]`! -/
theorem cartier_weil_det_eq_frob_det
    (E : Type*) [Field E] (p : ℕ) [hp : Fact p.Prime] [CharP E p]
    {t₀ : E} (ht₀ : ∀ x : E, x ^ p ≠ t₀)
    {r : ℕ} (M : Matrix (Fin r) (Fin r) (CartierAlg E p t₀)) :
    LinearMap.det ((Matrix.toLin' M).restrictScalars E) = cartierFrobHom E p t₀ M.det ∧
    (LinearMap.det ((Matrix.toLin' M).restrictScalars E) ≠ 0 ↔ M.det ≠ 0) := by
  have _ : Fact (Irreducible (CartierPoly E p t₀)) := ⟨irreducible_X_pow_prime_sub_C p ht₀⟩
  have hdet : LinearMap.det ((Matrix.toLin' M).restrictScalars E) = cartierFrobHom E p t₀ M.det := by
    rw [LinearMap.det_restrictScalars, LinearMap.det_toLin', cartier_norm_eq_frob E p M.det]
  refine ⟨hdet, ?_⟩
  rw [hdet]
  exact map_ne_zero_iff (cartierFrobHom E p t₀) (cartierFrobHom E p t₀).injective

/-- **Exact Cartier–Weil Rank Formula (`rank_E(Weil(M)) = p · rank_{E[θ]}(M)`):**
For ANY `r × n` matrix `M` over `E[θ]`, the `E`-rank of its Weil restriction equals `p` times its
`E[θ]`-rank! -/
theorem cartier_weil_rank_eq_p_mul
    (E : Type*) [Field E] (p : ℕ) [hp : Fact p.Prime] [CharP E p]
    {t₀ : E} (ht₀ : ∀ x : E, x ^ p ≠ t₀)
    {r n : ℕ} (M : Matrix (Fin r) (Fin n) (CartierAlg E p t₀)) :
    Module.finrank E (LinearMap.range ((Matrix.toLin' M).restrictScalars E)) =
      p * Module.finrank (CartierAlg E p t₀) (LinearMap.range (Matrix.toLin' M)) := by
  have _ : Fact (Irreducible (CartierPoly E p t₀)) := ⟨irreducible_X_pow_prime_sub_C p ht₀⟩
  let A := CartierAlg E p t₀
  let R : Submodule A (Fin r → A) := LinearMap.range (Matrix.toLin' M)
  have hrange : Module.finrank E (LinearMap.range ((Matrix.toLin' M).restrictScalars E)) =
      Module.finrank E ↥R := rfl
  rw [hrange, ← Module.finrank_mul_finrank E A R, cartierAlg_finrank E p t₀]

/-- The `A`-algebra expansion map sending variable `X j` (`j : Fin n`) to the Cartier polynomial
`∑_{k<p} θ^k · X_{(j, k)}` inside `MvPolynomial (Fin n × Fin p) A`. -/
noncomputable def cartierExpandAlgHom
    (E : Type*) [Field E] (p : ℕ) (t₀ : E) (n : ℕ) :
    MvPolynomial (Fin n) (CartierAlg E p t₀) →ₐ[CartierAlg E p t₀]
      MvPolynomial (Fin n × Fin p) (CartierAlg E p t₀) :=
  MvPolynomial.aeval (fun j : Fin n =>
    ∑ k : Fin p, MvPolynomial.C (cartierTheta E p t₀ ^ (k : ℕ)) * MvPolynomial.X (j, k))

/-- Extracting the `l`-th `E`-basis coordinate of every coefficient of `Q ∈ A[X_σ]` gives a
genuine multivariate polynomial `cartierCoordPoly l Q ∈ E[X_σ]`! -/
noncomputable def cartierCoordPoly
    (E : Type*) [Field E] (p : ℕ) [hp : Fact p.Prime] (t₀ : E) {σ : Type*}
    (l : Fin p) (Q : MvPolynomial σ (CartierAlg E p t₀)) : MvPolynomial σ E :=
  ∑ d ∈ Q.support, MvPolynomial.monomial d ((cartierBasis E p t₀).coord l (Q.coeff d))

theorem cartierCoordPoly_coeff
    (E : Type*) [Field E] (p : ℕ) [hp : Fact p.Prime] (t₀ : E) {σ : Type*}
    (l : Fin p) (Q : MvPolynomial σ (CartierAlg E p t₀)) (d : σ →₀ ℕ) :
    (cartierCoordPoly E p t₀ l Q).coeff d =
      (cartierBasis E p t₀).repr (Q.coeff d) l := by
  classical
  dsimp only [cartierCoordPoly]
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hd : d ∈ Q.support
  · rw [Finset.sum_eq_single d]
    · simp [Module.Basis.coord_apply]
    · intro d' _ hd'; simp [hd']
    · intro hnot; exact absurd hd hnot
  · have h0 : Q.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
    rw [h0, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    refine Finset.sum_eq_zero fun d' hd' => ?_
    have hne : d' ≠ d := fun heq => hd (heq ▸ hd')
    simp [hne]

/-- Evaluating `cartierCoordPoly l Q` at an `E`-point `u : σ → E` equals the `l`-th `E`-basis
coordinate of `Q.eval (algebraMap E A ∘ u)`! -/
theorem cartierCoordPoly_eval
    (E : Type*) [Field E] (p : ℕ) [hp : Fact p.Prime] (t₀ : E) {σ : Type*}
    (l : Fin p) (Q : MvPolynomial σ (CartierAlg E p t₀)) (u : σ → E) :
    MvPolynomial.eval u (cartierCoordPoly E p t₀ l Q) =
      (cartierBasis E p t₀).repr (MvPolynomial.eval (fun i => algebraMap E _ (u i)) Q) l := by
  dsimp only [cartierCoordPoly]
  have hQ : Q = ∑ d ∈ Q.support, MvPolynomial.monomial d (Q.coeff d) := MvPolynomial.as_sum Q
  conv_rhs => rw [hQ]
  rw [map_sum, map_sum]
  change ∑ d ∈ Q.support, MvPolynomial.eval u (MvPolynomial.monomial d ((cartierBasis E p t₀).coord l (Q.coeff d))) =
    (cartierBasis E p t₀).coord l
      (∑ d ∈ Q.support, MvPolynomial.eval (fun i => algebraMap E (CartierAlg E p t₀) (u i))
        (MvPolynomial.monomial d (Q.coeff d)))
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  have hprod : ∏ i ∈ d.support, (algebraMap E (CartierAlg E p t₀) (u i)) ^ d i =
      algebraMap E (CartierAlg E p t₀) (∏ i ∈ d.support, u i ^ d i) := by
    rw [map_prod]; refine Finset.prod_congr rfl fun i _ => (map_pow _ _ _).symm
  change (cartierBasis E p t₀).coord l (Q.coeff d) * (∏ i ∈ d.support, u i ^ d i) =
    (cartierBasis E p t₀).coord l (Q.coeff d * ∏ i ∈ d.support, (algebraMap E (CartierAlg E p t₀) (u i)) ^ d i)
  rw [hprod, mul_comm (Q.coeff d), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- Partial differentiation commutes with `cartierCoordPoly l`! -/
theorem cartierCoordPoly_pderiv
    (E : Type*) [Field E] (p : ℕ) [hp : Fact p.Prime] (t₀ : E) {σ : Type*} [DecidableEq σ]
    (l : Fin p) (i : σ) (Q : MvPolynomial σ (CartierAlg E p t₀)) :
    MvPolynomial.pderiv i (cartierCoordPoly E p t₀ l Q) =
      cartierCoordPoly E p t₀ l (MvPolynomial.pderiv i Q) := by
  ext d
  rw [MvPolynomial.coeff_pderiv, cartierCoordPoly_coeff, cartierCoordPoly_coeff,
    MvPolynomial.coeff_pderiv]
  change (cartierBasis E p t₀).coord l (Q.coeff (d + Finsupp.single i 1)) * ((d i : E) + 1) =
    (cartierBasis E p t₀).coord l (Q.coeff (d + Finsupp.single i 1) * ((d i : CartierAlg E p t₀) + 1))
  have hcast : ((d i : CartierAlg E p t₀) + 1) = algebraMap E (CartierAlg E p t₀) ((d i : E) + 1) := by
    simp [map_add, map_natCast, map_one]
  rw [hcast, mul_comm (Q.coeff _), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- **Multivariate Cartier Chain Rule:**
`∂/∂u_{j,k} (cartierExpandAlgHom P) = C (θ^k) * cartierExpandAlgHom (∂P/∂α_j)`
for EVERY multivariate polynomial `P ∈ A[α_1, ..., α_n]`! -/
theorem pderiv_cartierExpandAlgHom
    (E : Type*) [Field E] (p : ℕ) (t₀ : E) {n : ℕ}
    (P : MvPolynomial (Fin n) (CartierAlg E p t₀)) (j : Fin n) (k : Fin p) :
    MvPolynomial.pderiv (j, k) (cartierExpandAlgHom E p t₀ n P) =
      MvPolynomial.C (cartierTheta E p t₀ ^ (k : ℕ)) *
        cartierExpandAlgHom E p t₀ n (MvPolynomial.pderiv j P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [cartierExpandAlgHom]
  | add P₁ P₂ ih₁ ih₂ =>
    rw [map_add, map_add, map_add, map_add, ih₁, ih₂, mul_add]
  | mul_X P₁ i ih =>
    rw [map_mul, Derivation.leibniz, ih, Derivation.leibniz]
    simp only [smul_eq_mul]
    rw [map_add, map_mul, map_mul]
    have hXi : MvPolynomial.pderiv (j, k) (cartierExpandAlgHom E p t₀ n (MvPolynomial.X i)) =
        MvPolynomial.C (cartierTheta E p t₀ ^ (k : ℕ)) *
          cartierExpandAlgHom E p t₀ n (MvPolynomial.pderiv j (MvPolynomial.X i)) := by
      simp only [cartierExpandAlgHom, MvPolynomial.aeval_X, map_sum, MvPolynomial.pderiv_X]
      have hterm : ∀ k' : Fin p,
          MvPolynomial.pderiv (j, k)
            (MvPolynomial.C (cartierTheta E p t₀ ^ (k' : ℕ)) * MvPolynomial.X (i, k')) =
          if (i, k') = (j, k) then MvPolynomial.C (cartierTheta E p t₀ ^ (k' : ℕ)) else 0 := by
        intro k'
        rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, MvPolynomial.pderiv_X,
          smul_eq_mul, Pi.single_apply]
        by_cases h : (i, k') = (j, k)
        · simp only [h, ↓reduceIte, mul_one]
        · simp only [h, ↓reduceIte, mul_zero]
      simp_rw [hterm]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single k]
        · simp
        · intro k' _ hk'
          have hne : (i, k') ≠ (i, k) := fun heq => hk' (Prod.mk.inj heq).2
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ k) hmem
      · have h0 : ∀ k' : Fin p, (i, k') ≠ (j, k) := fun k' heq => hij (Prod.mk.inj heq).1
        simp [h0, hij]
    rw [hXi]
    ring

/-- **Main Theorem 2B.1 — Generalized Multi-Equation Cartier–Weil Selective $p$-Basis Unwinding,
Exact Rank, & Exact Determinant Criterion:**
Let `E` be ANY char-`p` field with `t₀ ∉ E^p` and `A := CartierAlg E p t₀ = E[θ]`.
Let `F : Fin r → MvPolynomial (Fin n) E` be ANY `r`-equation polynomial system whose coefficients
lift under `cartierFrobHom` to `F_lift : Fin r → MvPolynomial (Fin n) A` (i.e. `F a = (F_lift a).map cartierFrobHom`,
automatic for EVERY polynomial over `E` whenever `[E : E^p] = p`!).
For any `u : Fin n × Fin p → E`, let `α j := ∑_{k<p} u (j, k) * θ^k ∈ A` and
`U j := ∑_{k<p} u (j, k)^p * t₀^k = cartierFrobHom (α j) ∈ E`, and let
`G a l := cartierCoordPoly l (cartierExpandAlgHom (F_lift a)) ∈ E[u]` (`a : Fin r, l : Fin p`) be the
explicit `p * r` Weil-expanded equations in `p * n` variables over `E`.
Then:
1. **Exact Solution Equivalence:**
   `(∀ a, (F a).eval U = 0) ↔ (∀ a, (F_lift a).eval α = 0) ↔ (∀ a l, (G a l).eval u = 0)`!
2. **Exact Partial-Derivative / Weil-Jacobian Matrix Identity:**
   For every `(a, l) : Fin r × Fin p` and `(j, k) : Fin n × Fin p`,
   `((MvPolynomial.pderiv (j, k) (G a l)).eval u) = (cartierBasis.repr (((MvPolynomial.pderiv j (F_lift a)).eval α) * θ^k)) l`!
   That is, the `(pr × pn)` Jacobian matrix `J_G(u)` of the expanded `E`-system IS literally the
   Weil restriction of the `(r × n)` Jacobian matrix `J_{F_lift}(α)` over `E[θ]`!
3. **Exact Cartier–Weil Jacobian Rank & Square Determinant Laws:**
   - `rank_E(Weil(J_{F_lift}(α))) = p * rank_{E[θ]}(J_{F_lift}(α))`, and
   - when `r = n`, `det_E(Weil(J_{F_lift}(α))) = cartierFrobHom (J_{F_lift}(α).det)` (via
     `cartier_weil_det_eq_frob_det`), so the expanded `pr × pr` system over `E` is **étale
     (unit Jacobian)** at `u` **IFF** `J_{F_lift}(α).det ≠ 0` over `E[θ]`! -/
theorem cartier_weil_multiEq_jacobian_master
    (E : Type*) [Field E] (p : ℕ) [hp : Fact p.Prime] [CharP E p]
    {t₀ : E} (ht₀ : ∀ x : E, x ^ p ≠ t₀)
    {r n : ℕ}
    (F : Fin r → MvPolynomial (Fin n) E)
    (F_lift : Fin r → MvPolynomial (Fin n) (CartierAlg E p t₀))
    (hF_lift : ∀ a : Fin r, F a = MvPolynomial.map (cartierFrobHom E p t₀) (F_lift a))
    (u : Fin n × Fin p → E) :
    let α : Fin n → CartierAlg E p t₀ := fun j =>
      ∑ k : Fin p, algebraMap E (CartierAlg E p t₀) (u (j, k)) * cartierTheta E p t₀ ^ (k : ℕ)
    let U : Fin n → E := fun j => ∑ k : Fin p, u (j, k) ^ p * t₀ ^ (k : ℕ)
    let G : Fin r → Fin p → MvPolynomial (Fin n × Fin p) E := fun a l =>
      cartierCoordPoly E p t₀ l (cartierExpandAlgHom E p t₀ n (F_lift a))
    let JF : Matrix (Fin r) (Fin n) (CartierAlg E p t₀) :=
      Matrix.of fun a j => MvPolynomial.eval α (MvPolynomial.pderiv j (F_lift a))
    ((∀ a : Fin r, MvPolynomial.eval U (F a) = 0) ↔ (∀ a : Fin r, MvPolynomial.eval α (F_lift a) = 0)) ∧
    ((∀ a : Fin r, MvPolynomial.eval α (F_lift a) = 0) ↔ (∀ a : Fin r, ∀ l : Fin p, MvPolynomial.eval u (G a l) = 0)) ∧
    (∀ (a : Fin r) (l : Fin p) (j : Fin n) (k : Fin p),
      MvPolynomial.eval u (MvPolynomial.pderiv (j, k) (G a l)) =
        (cartierBasis E p t₀).repr (JF a j * cartierTheta E p t₀ ^ (k : ℕ)) l) ∧
    Module.finrank E (LinearMap.range ((Matrix.toLin' JF).restrictScalars E)) =
      p * Module.finrank (CartierAlg E p t₀) (LinearMap.range (Matrix.toLin' JF)) := by
  intro α U G JF
  have hinj : Function.Injective (cartierFrobHom E p t₀) :=
    (cartierFrobHom_injective_and_bijective_of_pBasis E p ht₀).1
  have hU_eq : ∀ j : Fin n, U j = cartierFrobHom E p t₀ (α j) := fun j =>
    (cartierFrobHom_sum_basis E p t₀ (fun k => u (j, k))).symm
  have heval_F : ∀ a : Fin r, MvPolynomial.eval U (F a) = cartierFrobHom E p t₀ (MvPolynomial.eval α (F_lift a)) := by
    intro a
    rw [hF_lift a, MvPolynomial.eval_map]
    have hfun : U = (cartierFrobHom E p t₀) ∘ α := funext hU_eq
    rw [hfun]
    exact (MvPolynomial.hom_eval₂ (F_lift a) (RingHom.id _) (cartierFrobHom E p t₀) α).symm
  have heval_expand : ∀ P : MvPolynomial (Fin n) (CartierAlg E p t₀),
      MvPolynomial.eval (fun i => algebraMap E (CartierAlg E p t₀) (u i))
        (cartierExpandAlgHom E p t₀ n P) = MvPolynomial.eval α P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => simp [cartierExpandAlgHom]
    | add P₁ P₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
    | mul_X P₁ j ih =>
      rw [map_mul, map_mul, map_mul, ih, MvPolynomial.eval_X]
      congr 1
      dsimp only [cartierExpandAlgHom]
      rw [MvPolynomial.aeval_X, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, mul_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro h a
      have h0 : cartierFrobHom E p t₀ (MvPolynomial.eval α (F_lift a)) = 0 := by rw [← heval_F a]; exact h a
      exact hinj (h0.trans (map_zero _).symm)
    · intro h a
      rw [heval_F a, h a, map_zero]
  · constructor
    · intro h a l
      dsimp only [G]
      rw [cartierCoordPoly_eval, heval_expand, h a, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    · intro h a
      apply (cartierBasis E p t₀).repr.injective
      ext l
      rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
      have hl := h a l
      dsimp only [G] at hl
      rw [cartierCoordPoly_eval, heval_expand] at hl
      exact hl
  · intro a l j k
    dsimp only [G, JF]
    rw [cartierCoordPoly_pderiv, pderiv_cartierExpandAlgHom, cartierCoordPoly_eval,
      MvPolynomial.eval_mul, MvPolynomial.eval_C, heval_expand, Matrix.of_apply, mul_comm]
  · exact cartier_weil_rank_eq_p_mul E p ht₀ JF

/-- **Corollary — Generalized Multi-Equation Selective $p$-Basis Smooth Polynomial Graph Unwinding
(Generalizing Wave 9's `selective_pBasis_unwind_bilinear_ci` to Arbitrary `r` Equations & Arbitrary
Degree Multivariate Polynomials `Q_a(U_1, ..., U_m)`):**
Over ANY char-`p` field `E` with `t₀ ∉ E^p`, for ANY `r` lifted multivariate polynomials
`Q_lift a ∈ (CartierAlg E p t₀)[α_1, ..., α_m]` with `Q a = (Q_lift a).map cartierFrobHom ∈ E[U_1, ..., U_m]`
(automatic for EVERY `Q a ∈ E[U_1, ..., U_m]` when `[E : E^p] = p`!):
the singular pure-inseparable complete-intersection system
`∑_{k<p} X_{a,k}^p t₀^k + Q_a(U_1, ..., U_m) = 0` (`a : Fin r`, `U_j = ∑_{k<p} u_{j,k}^p t₀^k`)
**UNWINDS COMPLETELY** into the explicit free smooth polynomial graph
`X_{a,k} = -(cartierCoordPoly k (cartierExpandAlgHom (Q_lift a))).eval u`! -/
theorem selective_pBasis_multiEq_graph_smooth
    (E : Type*) [Field E] (p : ℕ) [hp : Fact p.Prime] [CharP E p]
    {t₀ : E} (ht₀ : ∀ x : E, x ^ p ≠ t₀)
    {r m : ℕ}
    (Q : Fin r → MvPolynomial (Fin m) E)
    (Q_lift : Fin r → MvPolynomial (Fin m) (CartierAlg E p t₀))
    (hQ_lift : ∀ a : Fin r, Q a = MvPolynomial.map (cartierFrobHom E p t₀) (Q_lift a))
    (u : Fin m × Fin p → E) (X : Fin r → Fin p → E) :
    let U : Fin m → E := fun j => ∑ k : Fin p, u (j, k) ^ p * t₀ ^ (k : ℕ)
    let P : Fin r → Fin p → MvPolynomial (Fin m × Fin p) E := fun a k =>
      cartierCoordPoly E p t₀ k (cartierExpandAlgHom E p t₀ m (Q_lift a))
    (∀ a : Fin r, (∑ k : Fin p, X a k ^ p * t₀ ^ (k : ℕ)) + MvPolynomial.eval U (Q a) = 0) ↔
      (∀ (a : Fin r) (k : Fin p), X a k = -MvPolynomial.eval u (P a k)) := by
  intro U P
  have hinj : Function.Injective (cartierFrobHom E p t₀) :=
    (cartierFrobHom_injective_and_bijective_of_pBasis E p ht₀).1
  let α : Fin m → CartierAlg E p t₀ := fun j =>
    ∑ k : Fin p, algebraMap E (CartierAlg E p t₀) (u (j, k)) * cartierTheta E p t₀ ^ (k : ℕ)
  let ξ : Fin r → CartierAlg E p t₀ := fun a =>
    ∑ k : Fin p, algebraMap E (CartierAlg E p t₀) (X a k) * cartierTheta E p t₀ ^ (k : ℕ)
  have hU_eq : ∀ j : Fin m, U j = cartierFrobHom E p t₀ (α j) := fun j =>
    (cartierFrobHom_sum_basis E p t₀ (fun k => u (j, k))).symm
  have heval_Q : ∀ a : Fin r, MvPolynomial.eval U (Q a) = cartierFrobHom E p t₀ (MvPolynomial.eval α (Q_lift a)) := by
    intro a
    rw [hQ_lift a, MvPolynomial.eval_map]
    have hfun : U = (cartierFrobHom E p t₀) ∘ α := funext hU_eq
    rw [hfun]
    exact (MvPolynomial.hom_eval₂ (Q_lift a) (RingHom.id _) (cartierFrobHom E p t₀) α).symm
  have heval_P : ∀ (a : Fin r) (k : Fin p),
      MvPolynomial.eval u (P a k) = (cartierBasis E p t₀).repr (MvPolynomial.eval α (Q_lift a)) k := by
    intro a k
    dsimp only [P]
    rw [cartierCoordPoly_eval]
    refine congrArg (fun x => (cartierBasis E p t₀).repr x k) ?_
    induction (Q_lift a) using MvPolynomial.induction_on with
    | C c => simp [cartierExpandAlgHom]
    | add P₁ P₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
    | mul_X P₁ j ih =>
      rw [map_mul, map_mul, map_mul, ih, MvPolynomial.eval_X]
      congr 1
      dsimp only [cartierExpandAlgHom]
      rw [MvPolynomial.aeval_X, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, mul_comm]
  have hrepr_ξ : ∀ (a : Fin r) (k : Fin p), (cartierBasis E p t₀).repr (ξ a) k = X a k := by
    intro a k
    have hξ_sum : ξ a = ∑ l : Fin p, X a l • cartierBasis E p t₀ l := by
      dsimp only [ξ]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [cartierBasis_apply, Algebra.smul_def]
    rw [hξ_sum]
    have haux : ∀ s : Finset (Fin p),
        (cartierBasis E p t₀).repr (∑ l ∈ s, X a l • cartierBasis E p t₀ l) k =
          if k ∈ s then X a k else 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert l s hls ih =>
        rw [Finset.sum_insert hls, map_add, Finsupp.add_apply, map_smul, Module.Basis.repr_self,
          Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, ih]
        by_cases hkl : k = l
        · subst hkl; simp [hls]
        · have hlk : l ≠ k := Ne.symm hkl
          simp [hkl, hlk]
    simpa using haux Finset.univ
  constructor
  · intro h a k
    have hsum : cartierFrobHom E p t₀ (ξ a + MvPolynomial.eval α (Q_lift a)) = 0 := by
      rw [map_add, cartierFrobHom_sum_basis, ← heval_Q a]; exact h a
    have h0 : ξ a + MvPolynomial.eval α (Q_lift a) = 0 := hinj (hsum.trans (map_zero _).symm)
    have hrepr0 : (cartierBasis E p t₀).repr (ξ a + MvPolynomial.eval α (Q_lift a)) k = 0 := by
      rw [h0, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    rw [map_add, Finsupp.coe_add, Pi.add_apply, hrepr_ξ a k, ← heval_P a k] at hrepr0
    exact eq_neg_of_add_eq_zero_left hrepr0
  · intro h a
    have h0 : ξ a + MvPolynomial.eval α (Q_lift a) = 0 := by
      apply (cartierBasis E p t₀).repr.injective
      ext k
      rw [map_add, Finsupp.coe_add, Pi.add_apply, hrepr_ξ a k, ← heval_P a k, h a k,
        neg_add_cancel, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    have h1 := congrArg (cartierFrobHom E p t₀) h0
    rw [map_add, cartierFrobHom_sum_basis, ← heval_Q a, map_zero] at h1
    exact h1

/-- **Valuation Preservation of Selective $p$-Basis Cartier Coordinates Inside `(H*, w₁)`:**
Under Wave 8's Cartier orthogonality (`coarsening_cartier_exists_max`) on any coarsening `w₁` of
`stdCoarsen vM`, expanding `U = ∑_{i<p} u_i^p t₀^i` preserves BOTH the valuation ring and its
maximal ideal:
1. `w₁ U ≤ 1 ↔ ∀ i : Fin p, w₁ (u i) ≤ 1`, AND
2. `w₁ U < 1 ↔ ∀ i : Fin p, w₁ (u i) < 1`!
Hence selective $p$-basis unwinding of integral/maximal-ideal parameters NEVER introduces poles! -/
theorem selective_pBasis_cartier_valRing_preserv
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
    (u : Fin p → M) :
    let U : M := ∑ i : Fin p, u i ^ p * (algebraMap K₀ M t₀) ^ (i : ℕ)
    (w₁ U ≤ 1 ↔ ∀ i : Fin p, w₁ (u i) ≤ 1) ∧
    (w₁ U < 1 ↔ ∀ i : Fin p, w₁ (u i) < 1) := by
  intro U
  have hmax : ∀ i : Fin p, w₁ (u i) ^ p ≤ w₁ U :=
    coarsening_cartier_exists_max vM p htM_ne htM_lt hM_max_grp hcoset w₁ hcoarsen u
  have hwt₁ : w₁ (algebraMap K₀ M t₀) = 1 := by
    let wstd := stdCoarsen vM htM_ne (Units.val_lt_val.mp htM_lt) hM_max_grp
    have hstd1 : wstd (algebraMap K₀ M t₀) = 1 :=
      stdCoarsen_uniformizer_eq_one vM htM_ne (Units.val_lt_val.mp htM_lt) hM_max_grp
    have hge1 : 1 ≤ w₁ (algebraMap K₀ M t₀) := by
      by_contra hlt; push Not at hlt
      have hstd_lt : wstd (algebraMap K₀ M t₀) < 1 := hcoarsen _ hlt
      rw [hstd1] at hstd_lt; exact lt_irrefl 1 hstd_lt
    have hle1 : w₁ (algebraMap K₀ M t₀) ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hinv_lt : w₁ (algebraMap K₀ M t₀)⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
      have hstd_inv : wstd (algebraMap K₀ M t₀)⁻¹ < 1 := hcoarsen _ hinv_lt
      rw [map_inv₀, hstd1, inv_one] at hstd_inv; exact lt_irrefl 1 hstd_inv
    exact le_antisymm hle1 hge1
  constructor
  · constructor
    · intro hU i
      by_contra hgt; push Not at hgt
      have hpow : 1 < w₁ (u i) ^ p := one_lt_pow₀ hgt hp.out.ne_zero
      exact not_lt_of_ge ((hmax i).trans hU) hpow
    · intro hu
      have haux : ∀ s : Finset (Fin p), w₁ (∑ i ∈ s, u i ^ p * (algebraMap K₀ M t₀) ^ (i : ℕ)) ≤ 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [zero_le]
        | insert i s his ih =>
          rw [Finset.sum_insert his]
          refine (w₁.map_add _ _).trans (max_le ?_ ih)
          rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hwt₁, one_pow, mul_one]
          exact pow_le_one' (hu i) p
      exact haux Finset.univ
  · constructor
    · intro hU i
      by_contra hge; push Not at hge
      have hpow : 1 ≤ w₁ (u i) ^ p := one_le_pow₀ hge
      exact not_lt_of_ge hpow ((hmax i).trans_lt hU)
    · intro hu
      refine val_sum_lt_one_fin w₁ _ fun i => ?_
      rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hwt₁, one_pow, mul_one]
      exact pow_lt_one₀ zero_le (hu i) hp.out.ne_zero

end CartierWeilSelectivePBasisUnwinding

/-! ## Section 4: Popescu Regular-Base Boundary, `d ≥ 4` / `rat.rk = 2` Unwinding, & Stubborn Defect CIs (Target 2B Part 2) -/

section PopescuRegularBaseAndStubbornCIs

/-- **One-Step All-Rank Unimodular Cone Resolution (`w(v₃)^p < w(v₂)`):**
In **ANY** valued field `(F, w)` (NO rank-1 or Archimedean hypothesis required!), for ANY `p ≥ 2`
and ANY nonzero `v₂, v₃ ∈ m_w` satisfying `w v₃ ^ p < w v₂`, the monomial ratio `τ := v₃^p / v₂ ∈ m_w`
resolves in **ONE** step into either:
1. a collinear unit relation `v₂ = u * v₃^k` (`1 ≤ k < p`, `w u = 1`, `τ = u⁻¹ * v₃^(p - k)`), OR
2. a **unimodular 2-generator blow-up** `(s₁, s₂) ∈ m_w^2` (`a₁ * b₂ = a₂ * b₁ + 1`) with
   `v₂ = s₁^a₁ * s₂^a₂`, `v₃ = s₁^b₁ * s₂^b₂`, and `τ = s₁^(p*b₁ - a₁) * s₂^(p*b₂ - a₂)`
   (`a₁ ≤ p * b₁`, `a₂ < p * b₂`)! -/
theorem unimodular_cone_resolve_oneStep
    {F : Type*} [Field F] {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation F Γw) {p : ℕ} (hp : 2 ≤ p)
    {v₂ v₃ : F} (hv₂_ne : v₂ ≠ 0) (hv₃_ne : v₃ ≠ 0)
    (hv₂_lt : w v₂ < 1)
    (hcone : w v₃ ^ p < w v₂) :
    (∃ (k : ℕ) (u : F), 1 ≤ k ∧ k < p ∧ w u = 1 ∧
      v₂ = u * v₃ ^ k ∧ v₃ ^ p / v₂ = u⁻¹ * v₃ ^ (p - k)) ∨
    (∃ (a₁ a₂ b₁ b₂ : ℕ) (s₁ s₂ : F),
      a₁ * b₂ = a₂ * b₁ + 1 ∧ w s₁ < 1 ∧ w s₂ < 1 ∧
      v₂ = s₁ ^ a₁ * s₂ ^ a₂ ∧ v₃ = s₁ ^ b₁ * s₂ ^ b₂ ∧
      a₁ ≤ p * b₁ ∧ a₂ < p * b₂ ∧
      v₃ ^ p / v₂ = s₁ ^ (p * b₁ - a₁) * s₂ ^ (p * b₂ - a₂)) := by
  have hv₂_pos : 0 < w v₂ := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hv₂_ne)
  have hv₃_pos : 0 < w v₃ := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hv₃_ne)
  by_cases hlt : w v₃ < w v₂
  · -- Case 1: `w v₃ < w v₂` ⇒ `s₁ := v₂`, `s₂ := v₃ / v₂` (`a₁=1, a₂=0, b₁=1, b₂=1`).
    right
    let s₁ : F := v₂
    let s₂ : F := v₃ / v₂
    have hs₂_lt : w s₂ < 1 := by
      dsimp only [s₂]; rw [map_div₀, div_lt_one₀ hv₂_pos]; exact hlt
    have hv₃_eq : v₃ = s₁ ^ 1 * s₂ ^ 1 := by
      dsimp only [s₁, s₂]; rw [pow_one, pow_one, mul_div_cancel₀ _ hv₂_ne]
    refine ⟨1, 0, 1, 1, s₁, s₂, by omega, hv₂_lt, hs₂_lt, by simp [s₁], hv₃_eq,
      by omega, by omega, ?_⟩
    simp only [mul_one, Nat.sub_zero]
    dsimp only [s₁, s₂]
    have hsplit : v₂ ^ p = v₂ ^ (p - 1) * v₂ := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [div_pow]
    field_simp [hv₂_ne]
    rw [hsplit, mul_comm]
  · -- Case 2: `w v₂ ≤ w v₃` ⇒ pick maximal `k ∈ [1, p - 1]` with `w v₂ ≤ w v₃ ^ k`.
    push Not at hlt
    let S : Finset ℕ := (Finset.Icc 1 (p - 1)).filter (fun k => w v₂ ≤ w v₃ ^ k)
    have h1S : 1 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_Icc, pow_one]
      exact ⟨⟨le_rfl, by omega⟩, hlt⟩
    let k : ℕ := S.max' ⟨1, h1S⟩
    have hkS : k ∈ S := Finset.max'_mem S ⟨1, h1S⟩
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hkS
    obtain ⟨⟨hk1, hkp1⟩, hv₂_le⟩ := hkS
    have hk_lt : k < p := by omega
    have hv₃_succ_lt : w v₃ ^ (k + 1) < w v₂ := by
      by_cases hkeq : k = p - 1
      · have hkp : k + 1 = p := by omega
        rw [hkp]; exact hcone
      · by_contra hge; push Not at hge
        have hmem : k + 1 ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, by omega⟩, hge⟩
        have hle : k + 1 ≤ k := Finset.le_max' S (k + 1) hmem
        omega
    rcases eq_or_lt_of_le hv₂_le with heq | hstrict
    · -- Subcase 2a: `w v₂ = w v₃ ^ k` ⇒ collinear unit `u := v₂ / v₃ ^ k`.
      left
      let u : F := v₂ / v₃ ^ k
      have hu_val : w u = 1 := by
        dsimp only [u]; rw [map_div₀, Valuation.map_pow, heq, div_self (pow_ne_zero k hv₃_pos.ne')]
      have hv₃k_ne : v₃ ^ k ≠ 0 := pow_ne_zero k hv₃_ne
      refine ⟨k, u, hk1, hk_lt, hu_val, ?_, ?_⟩
      · dsimp only [u]; rw [div_mul_cancel₀ _ hv₃k_ne]
      · dsimp only [u]
        have hsplit : v₃ ^ p = v₃ ^ (p - k) * v₃ ^ k := by rw [← pow_add, Nat.sub_add_cancel hk_lt.le]
        rw [hsplit]
        field_simp [hv₂_ne, hv₃k_ne]
    · -- Subcase 2b: `w v₃ ^ (k + 1) < w v₂ < w v₃ ^ k` ⇒ unimodular blow-up `s₁ = v₂/v₃^k, s₂ = v₃^(k+1)/v₂`!
      right
      let s₁ : F := v₂ / v₃ ^ k
      let s₂ : F := v₃ ^ (k + 1) / v₂
      have hv₃k_ne : v₃ ^ k ≠ 0 := pow_ne_zero k hv₃_ne
      have hs₁_lt : w s₁ < 1 := by
        dsimp only [s₁]; rw [map_div₀, Valuation.map_pow, div_lt_one₀ (pow_pos hv₃_pos k)]; exact hstrict
      have hs₂_lt : w s₂ < 1 := by
        dsimp only [s₂]; rw [map_div₀, Valuation.map_pow, div_lt_one₀ hv₂_pos]; exact hv₃_succ_lt
      have hs₁_ne : s₁ ≠ 0 := div_ne_zero hv₂_ne hv₃k_ne
      have hs₂_ne : s₂ ≠ 0 := div_ne_zero (pow_ne_zero _ hv₃_ne) hv₂_ne
      have hv₃_eq : v₃ = s₁ ^ 1 * s₂ ^ 1 := by
        dsimp only [s₁, s₂]; rw [pow_one, pow_one, pow_succ]
        field_simp [hv₂_ne, hv₃k_ne]
      have hv₂_eq : v₂ = s₁ ^ (k + 1) * s₂ ^ k := by
        have hmul : s₁ ^ (k + 1) * s₂ ^ k = s₁ * (s₁ * s₂) ^ k := by rw [pow_succ', mul_pow]; ring
        have hs12 : s₁ * s₂ = v₃ := by simpa [pow_one] using hv₃_eq.symm
        rw [hmul, hs12]; dsimp only [s₁]; rw [div_mul_cancel₀ _ hv₃k_ne]
      refine ⟨k + 1, k, 1, 1, s₁, s₂, by omega, hs₁_lt, hs₂_lt, hv₂_eq, hv₃_eq,
        by omega, by omega, ?_⟩
      simp only [mul_one]
      have hp1 : p = (p - (k + 1)) + (k + 1) := (Nat.sub_add_cancel (by omega)).symm
      have hp2 : p = (p - k) + k := (Nat.sub_add_cancel hk_lt.le).symm
      have hnum : v₃ ^ p = (s₁ ^ (p - (k + 1)) * s₂ ^ (p - k)) * v₂ := by
        conv_lhs => rw [hv₃_eq, pow_one, pow_one, mul_pow]
        rw [hv₂_eq]
        calc s₁ ^ p * s₂ ^ p
            = (s₁ ^ (p - (k + 1)) * s₁ ^ (k + 1)) * (s₂ ^ (p - k) * s₂ ^ k) := by
                rw [← pow_add, ← hp1, ← pow_add, ← hp2]
          _ = (s₁ ^ (p - (k + 1)) * s₂ ^ (p - k)) * (s₁ ^ (k + 1) * s₂ ^ k) := by ring
      rw [hnum, mul_div_cancel_right₀ _ hv₂_ne]

/-- **Main Theorem 2B.2 — Absolute $K_0$-Unwinding of Cross-Coupled `rat.rk = 2` (`d ≥ 4`)
Non-Abhyankar Perturbed Kuhlmann Towers (All Primes `p ≥ 2`, All Stages `N ≥ 0`, All Ranks):**
Consider the 3-layer cross-coupled perturbed Kuhlmann Artin–Schreier tower at stage `N`:
- `u₁^p - u₁ = π₁^{-p^N} + δ₁`,
- `u₂^p - u₂ = π₂^{-p^N} + δ₂` (`w π₁ < w π₂ < 1`, allowing `ℚ`-linearly independent `w π₁, w π₂`
  of rational rank 2 and total transcendence/defect dimension `d ≥ 4`!),
- `u₃^p - u₃ = u₁ + u₂ + δ₃` (with integral perturbations `w δ₁ ≤ 1, w δ₂ ≤ 1, w δ₃ ≤ 1`).
Then shifting each layer to `v₁, v₂, v₃ ∈ m_w` and setting `τ := v₃^p / v₂ ∈ m_w` yields:
1. **Unit denominators** `D := 1 - v₃^(p-1) - v₃^p * δt₃ - τ`, `D₁ := 1 - v₁^(p-1) - v₁^p * δ₁`,
   `D₂ := 1 - v₂^(p-1) - v₂^p * δ₂` satisfying `w (D - 1) < 1`, `w (D₁ - 1) < 1`, `w (D₂ - 1) < 1`,
2. **Exact smooth rational localization** expressing `v₁ = v₂ * (τ / D)`, `π₁ = v₁^p / D₁`,
   `π₂ = v₂^p / D₂`, and `u₁, u₂, u₃` explicitly in terms of `(v₂, v₃, δ₁, δ₂, δ₃)`, AND
3. **One-step unimodular cone resolution** of `(v₂, v₃, τ)` via `unimodular_cone_resolve_oneStep`! -/
theorem cross_coupled_ratRk2_kuhlmann_etale_unwind
    {F : Type*} [Field F] {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation F Γw) (p : ℕ) [hp : Fact p.Prime] [CharP F p] (N : ℕ)
    {π₁ π₂ u₁ u₂ u₃ δ₁ δ₂ δ₃ : F}
    (hπ₁_ne : π₁ ≠ 0) (hπ₂_ne : π₂ ≠ 0)
    (hπ₁_lt : w π₁ < 1) (hπ₂_lt : w π₂ < 1) (hπ₁₂ : w π₁ < w π₂)
    (hδ₁ : w δ₁ ≤ 1) (hδ₂ : w δ₂ ≤ 1) (hδ₃ : w δ₃ ≤ 1)
    (hu₁ : u₁ ^ p - u₁ = (π₁ ^ (p ^ N))⁻¹ + δ₁)
    (hu₂ : u₂ ^ p - u₂ = (π₂ ^ (p ^ N))⁻¹ + δ₂)
    (hu₃ : u₃ ^ p - u₃ = u₁ + u₂ + δ₃) :
    let δt₃ : F := δ₃ - (∑ k ∈ Finset.range N, δ₁ ^ (p ^ k)) - (∑ k ∈ Finset.range N, δ₂ ^ (p ^ k))
    ∃ (v₁ v₂ v₃ : F),
      v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ v₃ ≠ 0 ∧
      w v₁ < 1 ∧ w v₂ < 1 ∧ w v₃ < 1 ∧
      w v₁ ^ p = w π₁ ∧ w v₂ ^ p = w π₂ ∧ w v₃ ^ p = w v₁ ∧ w v₃ ^ p < w v₂ ∧
      let τ : F := v₃ ^ p / v₂
      let D : F := 1 - v₃ ^ (p - 1) - v₃ ^ p * δt₃ - τ
      let D₁ : F := 1 - v₁ ^ (p - 1) - v₁ ^ p * δ₁
      let D₂ : F := 1 - v₂ ^ (p - 1) - v₂ ^ p * δ₂
      w τ < 1 ∧ w (D - 1) < 1 ∧ w (D₁ - 1) < 1 ∧ w (D₂ - 1) < 1 ∧
      v₁ = v₂ * (τ / D) ∧ π₁ = v₁ ^ p / D₁ ∧ π₂ = v₂ ^ p / D₂ ∧
      u₁ = (v₁ ^ (p ^ N))⁻¹ - ∑ k ∈ Finset.range N, δ₁ ^ (p ^ k) ∧
      u₂ = (v₂ ^ (p ^ N))⁻¹ - ∑ k ∈ Finset.range N, δ₂ ^ (p ^ k) ∧
      u₃ = (v₃ ^ (p ^ N))⁻¹ - ∑ k ∈ Finset.range N, δt₃ ^ (p ^ k) ∧
      ((∃ (k : ℕ) (u : F), 1 ≤ k ∧ k < p ∧ w u = 1 ∧
          v₂ = u * v₃ ^ k ∧ τ = u⁻¹ * v₃ ^ (p - k)) ∨
        (∃ (a₁ a₂ b₁ b₂ : ℕ) (s₁ s₂ : F),
          a₁ * b₂ = a₂ * b₁ + 1 ∧ w s₁ < 1 ∧ w s₂ < 1 ∧
          v₂ = s₁ ^ a₁ * s₂ ^ a₂ ∧ v₃ = s₁ ^ b₁ * s₂ ^ b₂ ∧
          a₁ ≤ p * b₁ ∧ a₂ < p * b₂ ∧ τ = s₁ ^ (p * b₁ - a₁) * s₂ ^ (p * b₂ - a₂))) := by
  intro δt₃
  -- Helper: from `W^p - W = π⁻¹ + δ` (`w π < 1`, `w δ ≤ 1`), get `v := W⁻¹` with `w v^p = w π` and `π = v^p / D`.
  have hAS_inv : ∀ {π W δ : F}, π ≠ 0 → w π < 1 → w δ ≤ 1 → W ^ p - W = π⁻¹ + δ →
      W ≠ 0 ∧ w W⁻¹ < 1 ∧ w W⁻¹ ^ p = w π ∧
      w (1 - W⁻¹ ^ (p - 1) - W⁻¹ ^ p * δ - 1) < 1 ∧
      π = W⁻¹ ^ p / (1 - W⁻¹ ^ (p - 1) - W⁻¹ ^ p * δ) := by
    intro π W δ hπ0 hπlt hδle hW
    have hπinv_gt : 1 < w π⁻¹ := by
      rw [map_inv₀]
      exact (one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hπ0))).mpr hπlt
    have hrhs_val : w (π⁻¹ + δ) = w π⁻¹ := by
      have hlt : w δ < w π⁻¹ := lt_of_le_of_lt hδle hπinv_gt
      rw [w.map_add_of_distinct_val hlt.ne', max_eq_left hlt.le]
    have hW_gt : 1 < w W := by
      by_contra hle; push Not at hle
      have h1 : w (W ^ p - W) ≤ 1 :=
        (w.map_sub _ _).trans (max_le (by rw [Valuation.map_pow]; exact pow_le_one' hle p) hle)
      rw [hW, hrhs_val] at h1
      exact not_lt_of_ge h1 hπinv_gt
    have hW_ne : W ≠ 0 := fun h0 => by rw [h0, Valuation.map_zero] at hW_gt; exact not_lt_of_ge zero_le hW_gt
    have hWp_gt : w W < w (W ^ p) := by
      rw [Valuation.map_pow]
      have h2 := hp.out.two_le
      have hpos : 0 < w W := zero_lt_one.trans hW_gt
      have h1 : w W ^ 1 < w W ^ p := pow_lt_pow_right₀ hW_gt (by omega)
      simpa using h1
    have hlhs_val : w (W ^ p - W) = w W ^ p := by
      rw [sub_eq_add_neg, w.map_add_of_distinct_val (by rw [Valuation.map_neg]; exact hWp_gt.ne'),
        Valuation.map_neg, max_eq_left hWp_gt.le, Valuation.map_pow]
    have hv_lt : w W⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hW_gt
    have hv_pow : w W⁻¹ ^ p = w π := by
      rw [map_inv₀, inv_pow, ← hlhs_val, hW, hrhs_val, map_inv₀, inv_inv]
    have hD_sub : w (1 - W⁻¹ ^ (p - 1) - W⁻¹ ^ p * δ - 1) < 1 := by
      have hrew : 1 - W⁻¹ ^ (p - 1) - W⁻¹ ^ p * δ - 1 = -(W⁻¹ ^ (p - 1) + W⁻¹ ^ p * δ) := by ring
      rw [hrew, Valuation.map_neg]
      refine (w.map_add _ _).trans_lt (max_lt ?_ ?_)
      · rw [Valuation.map_pow]; exact pow_lt_one₀ zero_le hv_lt (by have := hp.out.two_le; omega)
      · rw [Valuation.map_mul, Valuation.map_pow]
        exact (mul_le_mul_of_nonneg_left hδle zero_le).trans_lt
          (by simpa using pow_lt_one₀ zero_le hv_lt hp.out.ne_zero)
    have hD_val : w (1 - W⁻¹ ^ (p - 1) - W⁻¹ ^ p * δ) = 1 := by
      have hrew : 1 - W⁻¹ ^ (p - 1) - W⁻¹ ^ p * δ = 1 + (1 - W⁻¹ ^ (p - 1) - W⁻¹ ^ p * δ - 1) := by ring
      rw [hrew, w.map_add_of_distinct_val (by rw [Valuation.map_one]; exact hD_sub.ne'),
        Valuation.map_one, max_eq_left hD_sub.le]
    have hD_ne : 1 - W⁻¹ ^ (p - 1) - W⁻¹ ^ p * δ ≠ 0 := fun h0 => by
      rw [h0, Valuation.map_zero] at hD_val; exact zero_ne_one hD_val
    have hπ_eq : π = W⁻¹ ^ p / (1 - W⁻¹ ^ (p - 1) - W⁻¹ ^ p * δ) := by
      have hmul := congrArg (fun x => π * W⁻¹ ^ p * x) hW
      have hl : π * W⁻¹ ^ p * (W ^ p - W) = π * (1 - W⁻¹ ^ (p - 1)) := by
        have hsplit : W⁻¹ ^ p = W⁻¹ ^ (p - 1) * W⁻¹ := by
          rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
        rw [mul_sub, mul_assoc π, ← mul_pow, inv_mul_cancel₀ hW_ne, one_pow, mul_one,
          mul_assoc π, hsplit, mul_assoc (W⁻¹ ^ (p - 1)), inv_mul_cancel₀ hW_ne, mul_one]
        ring
      have hr : π * W⁻¹ ^ p * (π⁻¹ + δ) = W⁻¹ ^ p + π * (W⁻¹ ^ p * δ) := by
        rw [mul_add, mul_comm π (W⁻¹ ^ p), mul_assoc (W⁻¹ ^ p), mul_inv_cancel₀ hπ0, mul_one]; ring
      rw [hl, hr] at hmul
      have hlin : π * (1 - W⁻¹ ^ (p - 1) - W⁻¹ ^ p * δ) = W⁻¹ ^ p := by
        calc π * (1 - W⁻¹ ^ (p - 1) - W⁻¹ ^ p * δ)
            = π * (1 - W⁻¹ ^ (p - 1)) - π * (W⁻¹ ^ p * δ) := by ring
          _ = (W⁻¹ ^ p + π * (W⁻¹ ^ p * δ)) - π * (W⁻¹ ^ p * δ) := by rw [hmul]
          _ = W⁻¹ ^ p := by ring
      exact eq_div_of_mul_eq hD_ne hlin
    exact ⟨hW_ne, hv_lt, hv_pow, hD_sub, hπ_eq⟩
  -- Helper: `w (∑_{k<M} δ^(p^k)) ≤ 1` when `w δ ≤ 1`.
  have hsum_δ_le : ∀ (M : ℕ) {δ : F}, w δ ≤ 1 → w (∑ k ∈ Finset.range M, δ ^ (p ^ k)) ≤ 1 := by
    intro M δ hδ
    induction M with
    | zero => simp [zero_le]
    | succ M ih =>
      rw [Finset.sum_range_succ]
      exact (w.map_add _ _).trans (max_le ih (by rw [Valuation.map_pow]; exact pow_le_one' hδ _))
  -- Apply `kuhlmann_as_pow_pN_of_perturbed` to Layers 1a and 1b!
  obtain ⟨hw₁_as, hu₁_eq⟩ := kuhlmann_as_pow_pN_of_perturbed p N hu₁
  obtain ⟨hw₂_as, hu₂_eq⟩ := kuhlmann_as_pow_pN_of_perturbed p N hu₂
  let w₁ : F := u₁ - ∑ k ∈ Finset.range N, (π₁ ^ (p ^ k))⁻¹
  let w₂ : F := u₂ - ∑ k ∈ Finset.range N, (π₂ ^ (p ^ k))⁻¹
  obtain ⟨hw₁_ne, hv₁_lt, hv₁_pow, hD₁_sub, hπ₁_eq⟩ := hAS_inv hπ₁_ne hπ₁_lt hδ₁ hw₁_as
  obtain ⟨hw₂_ne, hv₂_lt, hv₂_pow, hD₂_sub, hπ₂_eq⟩ := hAS_inv hπ₂_ne hπ₂_lt hδ₂ hw₂_as
  let v₁ : F := w₁⁻¹
  let v₂ : F := w₂⁻¹
  have hv₁_ne : v₁ ≠ 0 := inv_ne_zero hw₁_ne
  have hv₂_ne : v₂ ≠ 0 := inv_ne_zero hw₂_ne
  have hv₁₂ : w v₁ < w v₂ := by
    by_contra hge; push Not at hge
    have hpow : w v₂ ^ p ≤ w v₁ ^ p := pow_le_pow_left' hge p
    rw [hv₁_pow, hv₂_pow] at hpow
    exact not_lt_of_ge hpow hπ₁₂
  have hw₂₁ : w w₂ < w w₁ := by
    have hv₁_pos : 0 < w v₁ := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hv₁_ne)
    have h1 : (w v₂)⁻¹ < (w v₁)⁻¹ := inv_strictAnti₀ hv₁_pos hv₁₂
    rw [← map_inv₀, ← map_inv₀] at h1
    simpa [v₁, v₂] using h1
  have hw12_val : w (w₁ + w₂) = w w₁ := by
    rw [w.map_add_of_distinct_val hw₂₁.ne', max_eq_left hw₂₁.le]
  have hw12_ne : w₁ + w₂ ≠ 0 := fun h0 => by
    rw [h0, Valuation.map_zero] at hw12_val
    exact ((Valuation.ne_zero_iff w).mpr hw₁_ne) hw12_val.symm
  let ε₃ : F := (w₁ + w₂)⁻¹
  have hε₃_ne : ε₃ ≠ 0 := inv_ne_zero hw12_ne
  have hε₃_val : w ε₃ = w v₁ := by
    dsimp only [ε₃, v₁]; rw [map_inv₀, map_inv₀, hw12_val]
  have hε₃_lt : w ε₃ < 1 := hε₃_val ▸ hv₁_lt
  have hδt₃_le : w δt₃ ≤ 1 := by
    dsimp only [δt₃]
    exact (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans (max_le hδ₃ (hsum_δ_le N hδ₁))) (hsum_δ_le N hδ₂))
  have hu₃_rew : u₃ ^ p - u₃ = (ε₃ ^ (p ^ N))⁻¹ + δt₃ := by
    have hadd_pN : (w₁ + w₂) ^ (p ^ N) = w₁ ^ (p ^ N) + w₂ ^ (p ^ N) := add_pow_char_pow _ _ _ _
    have hε_inv : (ε₃ ^ (p ^ N))⁻¹ = w₁ ^ (p ^ N) + w₂ ^ (p ^ N) := by
      dsimp only [ε₃]; rw [inv_pow, inv_inv, hadd_pN]
    rw [hε_inv, hu₃, hu₁_eq, hu₂_eq]
    dsimp only [w₁, w₂, δt₃]; ring
  obtain ⟨hw₃_as, hu₃_eq⟩ := kuhlmann_as_pow_pN_of_perturbed p N hu₃_rew
  let w₃ : F := u₃ - ∑ k ∈ Finset.range N, (ε₃ ^ (p ^ k))⁻¹
  obtain ⟨hw₃_ne, hv₃_lt, hv₃_pow_ε, hD₃_sub, _⟩ := hAS_inv hε₃_ne hε₃_lt hδt₃_le hw₃_as
  let v₃ : F := w₃⁻¹
  have hv₃_ne : v₃ ≠ 0 := inv_ne_zero hw₃_ne
  have hv₃_pow : w v₃ ^ p = w v₁ := hv₃_pow_ε.trans hε₃_val
  have hcone : w v₃ ^ p < w v₂ := hv₃_pow ▸ hv₁₂
  let τ : F := v₃ ^ p / v₂
  let D : F := 1 - v₃ ^ (p - 1) - v₃ ^ p * δt₃ - τ
  have hτ_lt : w τ < 1 := by
    dsimp only [τ]
    rw [map_div₀, Valuation.map_pow, div_lt_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hv₂_ne))]
    exact hcone
  have hD_sub : w (D - 1) < 1 := by
    have hrew : D - 1 = (1 - v₃ ^ (p - 1) - v₃ ^ p * δt₃ - 1) - τ := by dsimp only [D]; ring
    rw [hrew]
    exact (w.map_sub _ _).trans_lt (max_lt hD₃_sub hτ_lt)
  have hD_val : w D = 1 := by
    have hrew : D = 1 + (D - 1) := by ring
    rw [hrew, w.map_add_of_distinct_val (by rw [Valuation.map_one]; exact hD_sub.ne'),
      Valuation.map_one, max_eq_left hD_sub.le]
  have hD_ne : D ≠ 0 := fun h0 => by rw [h0, Valuation.map_zero] at hD_val; exact zero_ne_one hD_val
  have hv₁_rat : v₁ = v₂ * (τ / D) := by
    have hw₃_eq : v₃⁻¹ ^ p - v₃⁻¹ = v₁⁻¹ + v₂⁻¹ + δt₃ := by
      dsimp only [v₁, v₂, v₃]
      rw [inv_inv, inv_inv, inv_inv]
      simpa [ε₃, w₃] using hw₃_as
    have hmul := congrArg (fun x => v₁ * v₃ ^ p * x) hw₃_eq
    have hl : v₁ * v₃ ^ p * (v₃⁻¹ ^ p - v₃⁻¹) = v₁ * (1 - v₃ ^ (p - 1)) := by
      have hsplit : v₃ ^ p = v₃ ^ (p - 1) * v₃ := by rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
      rw [mul_sub, mul_assoc v₁, ← mul_pow, mul_inv_cancel₀ hv₃_ne, one_pow, mul_one,
        mul_assoc v₁, hsplit, mul_assoc (v₃ ^ (p - 1)), mul_inv_cancel₀ hv₃_ne, mul_one]
      ring
    have hr : v₁ * v₃ ^ p * (v₁⁻¹ + v₂⁻¹ + δt₃) = v₂ * τ + v₁ * τ + v₁ * (v₃ ^ p * δt₃) := by
      dsimp only [τ]
      field_simp [hv₁_ne, hv₂_ne]
    rw [hl, hr] at hmul
    have hlin : v₁ * D = v₂ * τ := by
      dsimp only [D]
      calc v₁ * (1 - v₃ ^ (p - 1) - v₃ ^ p * δt₃ - τ)
          = v₁ * (1 - v₃ ^ (p - 1)) - v₁ * τ - v₁ * (v₃ ^ p * δt₃) := by ring
        _ = (v₂ * τ + v₁ * τ + v₁ * (v₃ ^ p * δt₃)) - v₁ * τ - v₁ * (v₃ ^ p * δt₃) := by rw [hmul]
        _ = v₂ * τ := by ring
    rw [mul_div_assoc', eq_div_of_mul_eq hD_ne hlin]
  have hu₁_v : u₁ = (v₁ ^ (p ^ N))⁻¹ - ∑ k ∈ Finset.range N, δ₁ ^ (p ^ k) := by
    dsimp only [v₁]; rw [inv_pow, inv_inv]; exact hu₁_eq
  have hu₂_v : u₂ = (v₂ ^ (p ^ N))⁻¹ - ∑ k ∈ Finset.range N, δ₂ ^ (p ^ k) := by
    dsimp only [v₂]; rw [inv_pow, inv_inv]; exact hu₂_eq
  have hu₃_v : u₃ = (v₃ ^ (p ^ N))⁻¹ - ∑ k ∈ Finset.range N, δt₃ ^ (p ^ k) := by
    dsimp only [v₃]; rw [inv_pow, inv_inv]; exact hu₃_eq
  have hcone_res := unimodular_cone_resolve_oneStep w hp.out.two_le hv₂_ne hv₃_ne hv₂_lt hcone
  exact ⟨v₁, v₂, v₃, hv₁_ne, hv₂_ne, hv₃_ne, hv₁_lt, hv₂_lt, hv₃_lt, hv₁_pow, hv₂_pow, hv₃_pow,
    hcone, hτ_lt, hD_sub, hD₁_sub, hD₂_sub, hv₁_rat, hπ₁_eq, hπ₂_eq, hu₁_v, hu₂_v, hu₃_v, hcone_res⟩

/-- **Popescu Regular-Base Escape vs. Non-Defectless Relative Refutation:**
Directly contrasts Wave 9's landmark `popescu_relative_indSmooth_refutation` (over the non-defectless
base valuation ring `V_K` of `kuhlmannBase K₀ p`, NO `V_K`-algebra homomorphism lifts into ANY
valuation-dense Henselian overfield!) against Wave 10's absolute-$K_0$ unwinding over the **regular
field base `K₀`**: for EVERY depth `m ≥ 1` and EVERY stage `N ≥ 0`, the coupled perturbed Kuhlmann
tower admits a unique formal power-series solution in `MvPowerSeries (Fin (m + 1)) K₀`! -/
theorem popescu_regular_base_escapes_relative_refutation
    (K₀ : Type*) [Field K₀] (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] :
    (let wK := (hahnZInvPVal K₀ p).comap (kuhlmannBase K₀ p).val.toRingHom
     let wT := (hahnZInvPVal K₀ p).comap (popescuTransField K₀ p).val.toRingHom
     let cK : kuhlmannBase K₀ p := ⟨epsRootHahn K₀ p 1, IntermediateField.subset_adjoin K₀ _ ⟨1, rfl⟩⟩
     have hcK_lt : wK cK < 1 := by
       classical
       change (if epsRootHahn K₀ p 1 = 0 then 0
         else WithZero.coe (Multiplicative.ofAdd (OrderDual.toDual (epsRootHahn K₀ p 1).order))) < 1
       simp only [epsRootHahn, HahnSeries.single_ne_zero one_ne_zero, ↓reduceIte,
         HahnSeries.order_single one_ne_zero]
       exact WithZero.coe_lt_coe.mpr (show (0 : ℚ) < (1 : ℚ) / (p : ℚ) ^ 1 from
         div_pos one_pos (pow_pos (by exact_mod_cast hp.out.pos) 1))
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
             (∀ v : ValRing wK, (ψ (algebraMap (ValRing wK) A v) : L) = ι v.1) → False) ∧
    (∀ (m N : ℕ),
      let δ_const : (Fin m → MvPowerSeries (Fin (m + 1)) K₀) → Fin m → MvPowerSeries (Fin (m + 1)) K₀ :=
        fun _ j => MvPowerSeries.X j.succ
      let v_next : (Fin m → MvPowerSeries (Fin (m + 1)) K₀) → Fin m → MvPowerSeries (Fin (m + 1)) K₀ :=
        fun a j => if h : j.1 + 1 < m then a ⟨j.1 + 1, h⟩ else MvPowerSeries.X 0
      ∃! v : Fin m → MvPowerSeries (Fin (m + 1)) K₀,
        (∀ j : Fin m, MvPowerSeries.constantCoeff (v j) = 0) ∧
        ∀ j : Fin m,
          v j * (1 - v_next v j ^ (p - 1) -
            v_next v j ^ p * kuhlmannAccPert p N (δ_const v) j) - v_next v j ^ p = 0) :=
  ⟨popescu_relative_indSmooth_refutation K₀ p, fun m N =>
    mvPowerSeries_coupled_kuhlmann_lift (K₀ := K₀) p m N
      (fun _ j => MvPowerSeries.X j.succ) (fun _ _ _ _ _ _ _ _ _ => rfl)⟩

/-- **Stubborn Multi-Layer Defect CI S1 — Mixed Artin–Schreier + Cartier Sharp Threshold &
Collision-Ray Dichotomy (`z^p - z = (U^p + t₀ V^p)^{-1}`, incorporating `dreamer-bee-w9` `#119`):**
Over any char-`p` valued `K₀`-algebra `(F, w)` with `t₀ ∈ K₀ \ K₀^p` and trivially valued `K₀`:
for `z^p - z = (U^p + t₀ V^p)^{-1}` (`0 < w U < 1`, `w V < w U`) and shift `z₁ := z - U⁻¹`:
1. **Unwinding Regime (`w V ≤ w U ^ 2`):** `z₁^p - z₁ = U⁻¹ + δ` with **integral perturbation
   `w δ ≤ 1`** (feeding directly into standard-étale unwinding over `K₀`!).
2. **Unconditional Obstruction Regime (`w U ^ (2 * p - 1) < w V ^ p`):** setting `W := z₁ * (U^2 / V)`,
   `W` has **NO residue in `K₀`** (`∀ c : K₀, ¬ w (W - algebraMap K₀ F c) < 1`) for EVERY prime
   `p ≥ 2` and EVERY choice of `U, V` in this open interval!
3. **Exact Collision-Ray Dichotomy (`w V ^ p = w U ^ (2 * p - 1)`, crediting `dreamer-bee-w9` `#119`):**
   - **(3a) Obstructed Ray:** whenever `w (U^(2*p-1) / V^p - c^p) < 1` for some `c : K₀` (e.g.
     `U = s^p, V = s^(2p-1)` with `c = 1`), `W := z₁ * (U^2 / V)` STILL has **NO residue in `K₀`**!
   - **(3b) Exact Collision-Ray Cancellation Identity (`dreamer-bee-w9` `#119`):** when
     `U = t₀⁻¹ * s^p` and `V = t₀⁻² * s^(2*p - 1)` (`0 < w s < 1`), the leading poles cancel
     **IDENTICALLY** (`U^(2*p - 1) = t₀ * V^p`), reducing `z₁^p - z₁ = U^(p - 2) / (1 + t₀ * (V / U)^p)`
     which is **INTEGRAL** (`≤ 1` for all `p ≥ 2`, and strictly `< 1` in `m_w` for all odd primes `p ≥ 3`)! -/
theorem mixed_as_cartier_ci_sharp_threshold
    {K₀ F : Type*} [Field K₀] [Field F] [Algebra K₀ F]
    {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation F Γw) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP F p]
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1)
    {t₀ : K₀} (ht₀ : ∀ x : K₀, x ^ p ≠ t₀)
    {U V z : F} (hU_ne : U ≠ 0) (hU_lt : w U < 1) (hVU_lt : w V < w U)
    (hAS : z ^ p - z = (U ^ p + algebraMap K₀ F t₀ * V ^ p)⁻¹) :
    let z₁ : F := z - U⁻¹
    let δ : F := -(algebraMap K₀ F t₀ * V ^ p / (U ^ p * (U ^ p + algebraMap K₀ F t₀ * V ^ p)))
    -- Common shifted identity:
    (U ^ p + algebraMap K₀ F t₀ * V ^ p ≠ 0 ∧ z₁ ^ p - z₁ = U⁻¹ + δ) ∧
    -- Part 1: Unwinding regime (`w V ≤ w U ^ 2`) ⇒ integral perturbation `w δ ≤ 1`!
    (w V ≤ w U ^ 2 → w δ ≤ 1) ∧
    -- Part 2: Unconditional obstruction regime (`w U ^ (2*p - 1) < w V ^ p`) ⇒ NO residue in `K₀`!
    (V ≠ 0 → w U ^ (2 * p - 1) < w V ^ p →
      ∀ c : K₀, ¬ w (z₁ * (U ^ 2 / V) - algebraMap K₀ F c) < 1) ∧
    -- Part 3a: Obstructed collision ray (`w (U^(2*p-1) / V^p - c₀^p) < 1`) ⇒ STILL NO residue in `K₀`!
    (V ≠ 0 → w U ^ 2 < w V →
      ∀ c₀ : K₀, w (U ^ (2 * p - 1) / V ^ p - algebraMap K₀ F (c₀ ^ p)) < 1 →
        ∀ c : K₀, ¬ w (z₁ * (U ^ 2 / V) - algebraMap K₀ F c) < 1) ∧
    -- Part 3b: Exact collision-ray cancellation identity (`dreamer-bee-w9` #119)!
    (∀ s : F, s ≠ 0 → w s < 1 →
      U = (algebraMap K₀ F t₀)⁻¹ * s ^ p →
      V = ((algebraMap K₀ F t₀) ^ 2)⁻¹ * s ^ (2 * p - 1) →
      z₁ ^ p - z₁ = U ^ (p - 2) / (1 + algebraMap K₀ F t₀ * (V / U) ^ p) ∧
      w (z₁ ^ p - z₁) ≤ 1 ∧ (3 ≤ p → w (z₁ ^ p - z₁) < 1)) := by
  intro z₁ δ
  have ht₀_ne : t₀ ≠ 0 := fun h0 => ht₀ 0 (by rw [zero_pow hp.out.ne_zero, h0])
  have ht₀F_val : w (algebraMap K₀ F t₀) = 1 := htriv t₀ ht₀_ne
  have ht₀F_ne : algebraMap K₀ F t₀ ≠ 0 := fun h0 => by
    rw [h0, Valuation.map_zero] at ht₀F_val; exact zero_ne_one ht₀F_val
  have hU_pos : 0 < w U := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hU_ne)
  have hUp_ne : U ^ p ≠ 0 := pow_ne_zero p hU_ne
  have htVp_lt : w (algebraMap K₀ F t₀ * V ^ p) < w (U ^ p) := by
    rw [Valuation.map_mul, ht₀F_val, one_mul, Valuation.map_pow, Valuation.map_pow]
    exact pow_lt_pow_left₀ hVU_lt zero_le hp.out.ne_zero
  have hden_val : w (U ^ p + algebraMap K₀ F t₀ * V ^ p) = w U ^ p := by
    rw [w.map_add_of_distinct_val htVp_lt.ne', max_eq_left htVp_lt.le, Valuation.map_pow]
  have hden_ne : U ^ p + algebraMap K₀ F t₀ * V ^ p ≠ 0 := fun h0 => by
    rw [h0, Valuation.map_zero] at hden_val
    exact (pow_ne_zero p hU_pos.ne') hden_val.symm
  have hshift : z₁ ^ p - z₁ = U⁻¹ + δ := by
    dsimp only [z₁, δ]
    rw [sub_pow_char, inv_pow]
    have hdiff : (U ^ p + algebraMap K₀ F t₀ * V ^ p)⁻¹ - (U ^ p)⁻¹ =
        -(algebraMap K₀ F t₀ * V ^ p / (U ^ p * (U ^ p + algebraMap K₀ F t₀ * V ^ p))) := by
      field_simp [hUp_ne, hden_ne]; ring
    calc z ^ p - (U ^ p)⁻¹ - (z - U⁻¹)
        = (z ^ p - z) - (U ^ p)⁻¹ + U⁻¹ := by ring
      _ = (U ^ p + algebraMap K₀ F t₀ * V ^ p)⁻¹ - (U ^ p)⁻¹ + U⁻¹ := by rw [hAS]
      _ = U⁻¹ + -(algebraMap K₀ F t₀ * V ^ p / (U ^ p * (U ^ p + algebraMap K₀ F t₀ * V ^ p))) := by
          rw [hdiff]; ring
  -- Helper: `-t₀` is never a `p`-th power in `K₀` (for `p=2`: `-1 = 1`; for odd `p`: `(-x)^p = -x^p`)!
  have hneg_t₀ : ∀ x : K₀, x ^ p ≠ -t₀ := by
    intro x hx
    rcases hp.out.eq_two_or_odd with rfl | hodd
    · have hneg1 : (-1 : K₀) = 1 := by
        have h2 : (2 : K₀) = 0 := CharP.cast_eq_zero K₀ 2
        calc (-1 : K₀) = (-1 : K₀) + (2 : K₀) := by rw [h2, add_zero]
          _ = 1 := by ring
      have ht : -t₀ = t₀ := by calc -t₀ = (-1 : K₀) * t₀ := by ring
        _ = 1 * t₀ := by rw [hneg1]
        _ = t₀ := one_mul t₀
      exact ht₀ x (hx.trans ht)
    · have hodd_p : Odd p := Nat.odd_iff.mpr hodd
      have hnegx : (-x) ^ p = t₀ := by rw [hodd_p.neg_pow, hx, neg_neg]
      exact ht₀ (-x) hnegx
  -- Helper for Parts 2 & 3a: if `w (W^p - (c₀^p - t₀)) < 1` (with `w (U^2/V) < 1`), then `W` has NO residue in `K₀`!
  have hobstruct : ∀ (hV_ne : V ≠ 0) (hU2_lt : w U ^ 2 < w V) (c₀ : K₀),
      w (U ^ (2 * p - 1) / V ^ p - algebraMap K₀ F (c₀ ^ p)) < 1 →
      ∀ c : K₀, ¬ w (z₁ * (U ^ 2 / V) - algebraMap K₀ F c) < 1 := by
    intro hV_ne hU2_lt c₀ hray c hc_res
    let W : F := z₁ * (U ^ 2 / V)
    have hV_pos : 0 < w V := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hV_ne)
    have hU2V_lt : w (U ^ 2 / V) < 1 := by
      rw [map_div₀, Valuation.map_pow, div_lt_one₀ hV_pos]; exact hU2_lt
    have hVU_p_lt : w (algebraMap K₀ F t₀ * (V / U) ^ p) < 1 := by
      rw [Valuation.map_mul, ht₀F_val, one_mul, Valuation.map_pow, map_div₀]
      exact pow_lt_one₀ zero_le (by rw [div_lt_one₀ hU_pos]; exact hVU_lt) hp.out.ne_zero
    have h1plus_val : w (1 + algebraMap K₀ F t₀ * (V / U) ^ p) = 1 := by
      rw [w.map_add_of_distinct_val (by rw [Valuation.map_one]; exact hVU_p_lt.ne'),
        Valuation.map_one, max_eq_left hVU_p_lt.le]
    have h1plus_ne : 1 + algebraMap K₀ F t₀ * (V / U) ^ p ≠ 0 := fun h0 => by
      rw [h0, Valuation.map_zero] at h1plus_val; exact zero_ne_one h1plus_val
    have hW_eq : W ^ p - (U ^ 2 / V) ^ (p - 1) * W =
        U ^ (2 * p - 1) / V ^ p - algebraMap K₀ F t₀ / (1 + algebraMap K₀ F t₀ * (V / U) ^ p) := by
      have hmul := congrArg (fun x => (U ^ 2 / V) ^ p * x) hshift
      have hl : (U ^ 2 / V) ^ p * (z₁ ^ p - z₁) = W ^ p - (U ^ 2 / V) ^ (p - 1) * W := by
        have hsplit : (U ^ 2 / V) ^ p = (U ^ 2 / V) ^ (p - 1) * (U ^ 2 / V) := by
          rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
        dsimp only [W]; rw [mul_sub, ← mul_pow, mul_comm z₁]
        congr 1; rw [hsplit]; ring
      have hr1 : (U ^ 2 / V) ^ p * U⁻¹ = U ^ (2 * p - 1) / V ^ p := by
        have h2p : 2 * p = (2 * p - 1) + 1 := (Nat.sub_add_cancel (by have := hp.out.two_le; omega)).symm
        rw [div_pow, ← pow_mul]
        conv_lhs => rw [h2p, pow_succ]
        field_simp [hU_ne, hV_ne]
      have hr2 : (U ^ 2 / V) ^ p * δ = -(algebraMap K₀ F t₀ / (1 + algebraMap K₀ F t₀ * (V / U) ^ p)) := by
        dsimp only [δ]
        have hden_fac : U ^ p + algebraMap K₀ F t₀ * V ^ p =
            U ^ p * (1 + algebraMap K₀ F t₀ * (V / U) ^ p) := by
          rw [div_pow]; field_simp [hUp_ne]
        rw [hden_fac, div_pow, ← pow_mul]
        have hU2p : U ^ (2 * p) = U ^ p * U ^ p := by rw [← pow_add]; congr 1; omega
        rw [hU2p]
        have hVp_ne : V ^ p ≠ 0 := pow_ne_zero p hV_ne
        field_simp [hUp_ne, hVp_ne, h1plus_ne]
      rw [hl, mul_add, hr1, hr2, ← sub_eq_add_neg] at hmul
      exact hmul
    have hfrac_sub : w (algebraMap K₀ F t₀ / (1 + algebraMap K₀ F t₀ * (V / U) ^ p) -
        algebraMap K₀ F t₀) < 1 := by
      have hrew : algebraMap K₀ F t₀ / (1 + algebraMap K₀ F t₀ * (V / U) ^ p) - algebraMap K₀ F t₀ =
          -(algebraMap K₀ F t₀ * (algebraMap K₀ F t₀ * (V / U) ^ p) /
            (1 + algebraMap K₀ F t₀ * (V / U) ^ p)) := by
        field_simp [h1plus_ne]; ring
      rw [hrew, Valuation.map_neg, map_div₀, h1plus_val, div_one, Valuation.map_mul, ht₀F_val, one_mul]
      exact hVU_p_lt
    -- Show `w W ≤ 1` from `w (W - c) < 1`:
    have hc_le : w (algebraMap K₀ F c) ≤ 1 := by
      by_cases h0 : c = 0
      · rw [h0, map_zero, Valuation.map_zero]; exact zero_le
      · exact (htriv c h0).le
    have hW_le : w W ≤ 1 := by
      have hadd : W = (W - algebraMap K₀ F c) + algebraMap K₀ F c := by ring
      rw [hadd]; exact (w.map_add _ _).trans (max_le hc_res.le hc_le)
    have hWp_sub : w (W ^ p - algebraMap K₀ F (c ^ p)) < 1 := by
      rw [map_pow, ← sub_pow_char, Valuation.map_pow]
      exact pow_lt_one₀ zero_le hc_res hp.out.ne_zero
    have hlin_lt : w ((U ^ 2 / V) ^ (p - 1) * W) < 1 := by
      rw [Valuation.map_mul, Valuation.map_pow]
      have hp1 : w (U ^ 2 / V) ^ (p - 1) < 1 := pow_lt_one₀ zero_le hU2V_lt (by have := hp.out.two_le; omega)
      exact (mul_le_mul_of_nonneg_left hW_le zero_le).trans_lt (by simpa using hp1)
    -- Combine to get `w (algebraMap K₀ F ((c - c₀)^p - (-t₀))) < 1`!
    have hdiff_eq : algebraMap K₀ F ((c - c₀) ^ p - (-t₀)) =
        (U ^ (2 * p - 1) / V ^ p - algebraMap K₀ F (c₀ ^ p)) -
        (algebraMap K₀ F t₀ / (1 + algebraMap K₀ F t₀ * (V / U) ^ p) - algebraMap K₀ F t₀) -
        (W ^ p - algebraMap K₀ F (c ^ p)) + (U ^ 2 / V) ^ (p - 1) * W := by
      rw [sub_pow_char, map_sub, map_sub, map_neg, map_pow, map_pow]
      calc algebraMap K₀ F c ^ p - algebraMap K₀ F c₀ ^ p - -algebraMap K₀ F t₀
          = (U ^ (2 * p - 1) / V ^ p - algebraMap K₀ F c₀ ^ p) -
            (algebraMap K₀ F t₀ / (1 + algebraMap K₀ F t₀ * (V / U) ^ p) - algebraMap K₀ F t₀) -
            (W ^ p - algebraMap K₀ F c ^ p) + (U ^ 2 / V) ^ (p - 1) * W +
            ((W ^ p - (U ^ 2 / V) ^ (p - 1) * W) -
              (U ^ (2 * p - 1) / V ^ p - algebraMap K₀ F t₀ / (1 + algebraMap K₀ F t₀ * (V / U) ^ p))) := by
            ring
        _ = _ := by rw [hW_eq, sub_self, add_zero]
    have hlt1 : w (algebraMap K₀ F ((c - c₀) ^ p - (-t₀))) < 1 := by
      rw [hdiff_eq]
      exact (w.map_add _ _).trans_lt (max_lt
        ((w.map_sub _ _).trans_lt (max_lt
          ((w.map_sub _ _).trans_lt (max_lt hray hfrac_sub)) hWp_sub)) hlin_lt)
    rw [htriv _ (sub_ne_zero.mpr (hneg_t₀ (c - c₀)))] at hlt1
    exact lt_irrefl 1 hlt1
  refine ⟨⟨hden_ne, hshift⟩, ?_, ?_, ?_, ?_⟩
  · -- Part 1: `w V ≤ w U ^ 2 ⇒ w δ ≤ 1`.
    intro hVU2
    dsimp only [δ]
    rw [Valuation.map_neg, map_div₀, Valuation.map_mul, Valuation.map_mul, ht₀F_val, one_mul,
      Valuation.map_pow, Valuation.map_pow, hden_val, ← pow_add]
    have hden_pos : 0 < w U ^ (p + p) := pow_pos hU_pos _
    rw [div_le_one₀ hden_pos]
    have h2p : p + p = 2 * p := by omega
    rw [h2p, pow_mul]
    exact pow_le_pow_left' hVU2 p
  · -- Part 2: `w U ^ (2*p - 1) < w V ^ p ⇒` apply `hobstruct` with `c₀ = 0`!
    intro hV_ne hopen
    have hV_pos : 0 < w V := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hV_ne)
    have hU2_lt : w U ^ 2 < w V := by
      by_contra hle; push Not at hle
      have h1 : w V ^ p ≤ w U ^ (2 * p) := by rw [pow_mul]; exact pow_le_pow_left' hle p
      have h2 : w U ^ (2 * p) < w U ^ (2 * p - 1) := by
        have h2p : 2 * p = (2 * p - 1) + 1 := (Nat.sub_add_cancel (by have := hp.out.two_le; omega)).symm
        rw [h2p, pow_succ]
        exact (mul_lt_mul_of_pos_left hU_lt (pow_pos hU_pos _)).trans_eq (mul_one _)
      exact not_lt_of_ge (h1.trans h2.le) hopen
    refine hobstruct hV_ne hU2_lt 0 ?_
    rw [zero_pow hp.out.ne_zero, map_zero, sub_zero, map_div₀, Valuation.map_pow, Valuation.map_pow,
      div_lt_one₀ (pow_pos hV_pos p)]
    exact hopen
  · -- Part 3a: Obstructed collision ray!
    exact hobstruct
  · -- Part 3b: Exact `dreamer-bee-w9` #119 collision-ray cancellation identity!
    intro s hs_ne hs_lt hUs hVs
    have hcancel_num : U ^ (2 * p - 1) = algebraMap K₀ F t₀ * V ^ p := by
      rw [hUs, hVs, mul_pow, mul_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      have hmul_eq : p * (2 * p - 1) = (2 * p - 1) * p := mul_comm _ _
      rw [hmul_eq]
      have ht_pow : ((algebraMap K₀ F t₀) ^ (2 * p - 1))⁻¹ =
          algebraMap K₀ F t₀ * ((algebraMap K₀ F t₀) ^ (2 * p))⁻¹ := by
        have h2p : 2 * p = (2 * p - 1) + 1 := (Nat.sub_add_cancel (by have := hp.out.two_le; omega)).symm
        conv_rhs => rw [h2p, pow_succ, mul_inv]
        field_simp [ht₀F_ne]
      rw [ht_pow]; ring
    have hVU_p_lt : w (algebraMap K₀ F t₀ * (V / U) ^ p) < 1 := by
      rw [Valuation.map_mul, ht₀F_val, one_mul, Valuation.map_pow, map_div₀]
      exact pow_lt_one₀ zero_le (by rw [div_lt_one₀ hU_pos]; exact hVU_lt) hp.out.ne_zero
    have h1plus_val : w (1 + algebraMap K₀ F t₀ * (V / U) ^ p) = 1 := by
      rw [w.map_add_of_distinct_val (by rw [Valuation.map_one]; exact hVU_p_lt.ne'),
        Valuation.map_one, max_eq_left hVU_p_lt.le]
    have h1plus_ne : 1 + algebraMap K₀ F t₀ * (V / U) ^ p ≠ 0 := fun h0 => by
      rw [h0, Valuation.map_zero] at h1plus_val; exact zero_ne_one h1plus_val
    have hident : z₁ ^ p - z₁ = U ^ (p - 2) / (1 + algebraMap K₀ F t₀ * (V / U) ^ p) := by
      rw [hshift]
      dsimp only [δ]
      have hden_fac : U ^ p + algebraMap K₀ F t₀ * V ^ p =
          U ^ p * (1 + algebraMap K₀ F t₀ * (V / U) ^ p) := by
        rw [div_pow]; field_simp [hUp_ne]
      have hU2p1 : U ^ (2 * p - 1) = U ^ (p - 1) * U ^ p := by
        rw [← pow_add]; congr 1; have := hp.out.two_le; omega
      have hUp2 : U ^ p = U ^ (p - 2) * U ^ 2 := by
        rw [← pow_add]; congr 1; have := hp.out.two_le; omega
      have hUp1 : U ^ p = U ^ (p - 1) * U := by
        rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
      have hU_cancel : U ^ (p - 1) * (U ^ p + algebraMap K₀ F t₀ * V ^ p) - algebraMap K₀ F t₀ * V ^ p =
          U ^ (p - 1) * algebraMap K₀ F t₀ * V ^ p := by
        calc U ^ (p - 1) * (U ^ p + algebraMap K₀ F t₀ * V ^ p) - algebraMap K₀ F t₀ * V ^ p
            = (U ^ (p - 1) * U ^ p - algebraMap K₀ F t₀ * V ^ p) + U ^ (p - 1) * algebraMap K₀ F t₀ * V ^ p := by
              ring
          _ = (U ^ (2 * p - 1) - algebraMap K₀ F t₀ * V ^ p) + U ^ (p - 1) * algebraMap K₀ F t₀ * V ^ p := by
              rw [hU2p1]
          _ = U ^ (p - 1) * algebraMap K₀ F t₀ * V ^ p := by rw [hcancel_num, sub_self, zero_add]
      have hstep1 : U⁻¹ + -(algebraMap K₀ F t₀ * V ^ p / (U ^ p * (U ^ p + algebraMap K₀ F t₀ * V ^ p))) =
          (U ^ (p - 1) * (U ^ p + algebraMap K₀ F t₀ * V ^ p) - algebraMap K₀ F t₀ * V ^ p) /
            (U ^ p * (U ^ p + algebraMap K₀ F t₀ * V ^ p)) := by
        have hUp1' : U ^ p = U * U ^ (p - 1) := by rw [mul_comm, ← hUp1]
        field_simp [hU_ne, hUp_ne, hden_ne]
        rw [hUp1']; ring
      rw [hstep1, hU_cancel, hden_fac, mul_assoc (U ^ (p - 1)), ← hcancel_num]
      have hU_exp : U ^ (p - 1) * U ^ (2 * p - 1) = U ^ (p - 2) * (U ^ p * U ^ p) := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; have := hp.out.two_le; omega
      rw [hU_exp]
      field_simp [hUp_ne, h1plus_ne]
    refine ⟨hident, ?_, ?_⟩
    · rw [hident, map_div₀, h1plus_val, div_one, Valuation.map_pow]
      exact pow_le_one' hU_lt.le _
    · intro hp3
      rw [hident, map_div₀, h1plus_val, div_one, Valuation.map_pow]
      exact pow_lt_one₀ zero_le hU_lt (by omega)

/-- **Stubborn Multi-Layer Defect CI S2 — Nonlinearly Coupled Kuhlmann Cross-Term Pole Obstruction
(All Primes `p ≥ 2`, All Non-Divisible Exponents `m ≥ 2` with `¬ p ∣ m`):**
Consider the nonlinearly coupled 2-layer Kuhlmann tower:
- Layer 1: `u₁^p - u₁ = π^{-p} + X₁` with unit perturbation `w (X₁ - c₁) < 1` (`c₁ ∈ K₀`),
- Layer 2: `u₂^p - u₂ = u₁^m` (`2 ≤ m`, `¬ p ∣ m`).
Even though Layer 1 has an **integral** perturbation `w X₁ ≤ 1` (so Layer 1 unwinds cleanly over `K₀`!),
expanding `u₁^m = (v₁^{-p} - X₁)^m` produces the binomial cross-term `-m v₁^{-(m-1)p} X₁` which
strictly dominates EVERY other term (`(m - 1) * p > m` unconditionally whenever `2 ≤ m` and `¬ p ∣ m`!).
Setting `W := (u₂ - v₁^{-m}) * v₁^{m - 1}`, we prove the **EXACT IFF**:
`(∃ b : K₀, w (W - algebraMap K₀ F b) < 1) ↔ (∃ b : K₀, b ^ p = c₁)`!
In particular, for EVERY `c₁ ∈ K₀ \ K₀^p`, Layer 2 forces an unconditional residue-field jump! -/
theorem nonlinear_coupled_kuhlmann_crossTerm_obstruction
    {K₀ F : Type*} [Field K₀] [Field F] [Algebra K₀ F]
    {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation F Γw) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP F p]
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1)
    {m : ℕ} (hm : 2 ≤ m) (hndvd : ¬ p ∣ m)
    {π u₁ u₂ X₁ : F} {c₁ : K₀}
    (hπ_ne : π ≠ 0) (hπ_lt : w π < 1)
    (hc₁_res : w (X₁ - algebraMap K₀ F c₁) < 1)
    (hu₁ : u₁ ^ p - u₁ = (π ^ p)⁻¹ + X₁)
    (hu₂ : u₂ ^ p - u₂ = u₁ ^ m) :
    let v₁ : F := (u₁ - π⁻¹)⁻¹
    let W : F := (u₂ - (v₁ ^ m)⁻¹) * v₁ ^ (m - 1)
    w v₁ < 1 ∧
    ((∃ b : K₀, w (W - algebraMap K₀ F b) < 1) ↔ (∃ b : K₀, b ^ p = c₁)) := by
  intro v₁ W
  have hX₁_le : w X₁ ≤ 1 := by
    have hc₁_le : w (algebraMap K₀ F c₁) ≤ 1 := by
      by_cases h0 : c₁ = 0
      · rw [h0, map_zero, Valuation.map_zero]; exact zero_le
      · exact (htriv c₁ h0).le
    have hadd : X₁ = (X₁ - algebraMap K₀ F c₁) + algebraMap K₀ F c₁ := by ring
    rw [hadd]; exact (w.map_add _ _).trans (max_le hc₁_res.le hc₁_le)
  have hw₁_as : (u₁ - π⁻¹) ^ p - (u₁ - π⁻¹) = π⁻¹ + X₁ := by
    rw [sub_pow_char, inv_pow]
    calc u₁ ^ p - (π ^ p)⁻¹ - (u₁ - π⁻¹)
        = (u₁ ^ p - u₁) - (π ^ p)⁻¹ + π⁻¹ := by ring
      _ = ((π ^ p)⁻¹ + X₁) - (π ^ p)⁻¹ + π⁻¹ := by rw [hu₁]
      _ = π⁻¹ + X₁ := by ring
  have hπinv_gt : 1 < w π⁻¹ := by
    rw [map_inv₀]
    exact (one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hπ_ne))).mpr hπ_lt
  have hw₁_gt : 1 < w (u₁ - π⁻¹) := by
    by_contra hle; push Not at hle
    have h1 : w ((u₁ - π⁻¹) ^ p - (u₁ - π⁻¹)) ≤ 1 :=
      (w.map_sub _ _).trans (max_le (by rw [Valuation.map_pow]; exact pow_le_one' hle p) hle)
    rw [hw₁_as] at h1
    have hrhs : w (π⁻¹ + X₁) = w π⁻¹ := by
      have hlt : w X₁ < w π⁻¹ := lt_of_le_of_lt hX₁_le hπinv_gt
      rw [w.map_add_of_distinct_val hlt.ne', max_eq_left hlt.le]
    rw [hrhs] at h1
    exact not_lt_of_ge h1 hπinv_gt
  have hw₁_ne : u₁ - π⁻¹ ≠ 0 := fun h0 => by
    rw [h0, Valuation.map_zero] at hw₁_gt; exact not_lt_of_ge zero_le hw₁_gt
  have hv₁_ne : v₁ ≠ 0 := inv_ne_zero hw₁_ne
  have hv₁_lt : w v₁ < 1 := by dsimp only [v₁]; rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hw₁_gt
  have hu₁_eq : u₁ = (v₁ ^ p)⁻¹ - X₁ := by
    dsimp only [v₁]; rw [inv_pow, inv_inv]
    calc u₁ = (u₁ - π⁻¹) + π⁻¹ := by ring
      _ = ((u₁ - π⁻¹) ^ p - X₁) := by
          have h := hw₁_as
          calc (u₁ - π⁻¹) + π⁻¹ = (u₁ - π⁻¹) ^ p - ((u₁ - π⁻¹) ^ p - (u₁ - π⁻¹) - π⁻¹) := by ring
            _ = (u₁ - π⁻¹) ^ p - X₁ := by rw [h]; ring
  -- Key arithmetic inequality: `(m - 1) * p > m` for ALL `p.Prime`, `2 ≤ m`, `¬ p ∣ m`!
  have hmp_gt : m < (m - 1) * p := by
    rcases hp.out.eq_two_or_odd with rfl | hodd
    · have hm3 : 3 ≤ m := by
        by_contra hlt; have hm2 : m = 2 := by omega
        exact hndvd (by rw [hm2])
      omega
    · have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
      have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
      nlinarith
  -- Expand `u₁ ^ m = ((v₁^p)⁻¹ + (-X₁))^m` via `add_pow` and isolate `j = m` and `j = m - 1`!
  let u₂_t : F := u₂ - (v₁ ^ m)⁻¹
  have hu₂_t_as : u₂_t ^ p - u₂_t =
      (v₁ ^ m)⁻¹ - (m : F) * ((v₁ ^ p)⁻¹) ^ (m - 1) * X₁ +
      ∑ j ∈ Finset.range (m - 1), ((v₁ ^ p)⁻¹) ^ j * (-X₁) ^ (m - j) * (m.choose j : F) := by
    have hbinom : u₁ ^ m =
        ((v₁ ^ p)⁻¹) ^ m - (m : F) * ((v₁ ^ p)⁻¹) ^ (m - 1) * X₁ +
        ∑ j ∈ Finset.range (m - 1), ((v₁ ^ p)⁻¹) ^ j * (-X₁) ^ (m - j) * (m.choose j : F) := by
      have h1 : u₁ ^ m = ((v₁ ^ p)⁻¹ + (-X₁)) ^ m := by rw [hu₁_eq, sub_eq_add_neg]
      rw [h1, add_pow, Finset.sum_range_succ]
      have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
      conv_lhs => rw [hm_eq, Finset.sum_range_succ, ← hm_eq]
      have hlast : ((v₁ ^ p)⁻¹) ^ m * (-X₁) ^ (m - m) * (m.choose m : F) = ((v₁ ^ p)⁻¹) ^ m := by
        simp [Nat.choose_self]
      have hpen : ((v₁ ^ p)⁻¹) ^ (m - 1) * (-X₁) ^ (m - (m - 1)) * (m.choose (m - 1) : F) =
          -((m : F) * ((v₁ ^ p)⁻¹) ^ (m - 1) * X₁) := by
        have hsub1 : m - (m - 1) = 1 := by omega
        have hch : m.choose (m - 1) = m := by
          rw [← Nat.choose_symm (by omega), hsub1, Nat.choose_one_right]
        rw [hsub1, pow_one, hch]; ring
      rw [hlast, hpen]; ring
    dsimp only [u₂_t]
    rw [sub_pow_char, inv_pow, ← pow_mul, mul_comm m p]
    have hinv_eq : ((v₁ ^ p)⁻¹) ^ m = (v₁ ^ (p * m))⁻¹ := by rw [inv_pow, ← pow_mul]
    calc u₂ ^ p - (v₁ ^ (p * m))⁻¹ - (u₂ - (v₁ ^ m)⁻¹)
        = (u₂ ^ p - u₂) - ((v₁ ^ p)⁻¹) ^ m + (v₁ ^ m)⁻¹ := by rw [hinv_eq]; ring
      _ = u₁ ^ m - ((v₁ ^ p)⁻¹) ^ m + (v₁ ^ m)⁻¹ := by rw [hu₂]
      _ = _ := by rw [hbinom]; ring
  -- Multiply by `v₁ ^ ((m - 1) * p)` to obtain `W ^ p - v₁ ^ ((m - 1) * (p - 1)) * W = -m * X₁ + R` with `w R < 1`!
  have hW_as : W ^ p - v₁ ^ ((m - 1) * (p - 1)) * W =
      -((m : F) * X₁) + v₁ ^ ((m - 1) * p - m) +
      ∑ j ∈ Finset.range (m - 1), v₁ ^ ((m - 1 - j) * p) * (-X₁) ^ (m - j) * (m.choose j : F) := by
    have hmul := congrArg (fun x => v₁ ^ ((m - 1) * p) * x) hu₂_t_as
    have hl : v₁ ^ ((m - 1) * p) * (u₂_t ^ p - u₂_t) = W ^ p - v₁ ^ ((m - 1) * (p - 1)) * W := by
      dsimp only [W]
      rw [mul_sub, mul_pow, ← pow_mul, mul_comm (u₂_t ^ p)]
      congr 1
      have hexp : (m - 1) * p = (m - 1) * (p - 1) + (m - 1) := by
        have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.out.pos).symm
        conv_lhs => rw [hp1, mul_add, mul_one]
      rw [hexp, pow_add]; ring
    have hr1 : v₁ ^ ((m - 1) * p) * (v₁ ^ m)⁻¹ = v₁ ^ ((m - 1) * p - m) := by
      have hsplit : v₁ ^ ((m - 1) * p) = v₁ ^ ((m - 1) * p - m) * v₁ ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hmp_gt.le]
      rw [hsplit, mul_assoc, mul_inv_cancel₀ (pow_ne_zero m hv₁_ne), mul_one]
    have hr2 : v₁ ^ ((m - 1) * p) * ((m : F) * ((v₁ ^ p)⁻¹) ^ (m - 1) * X₁) = (m : F) * X₁ := by
      have hpow_inv : ((v₁ ^ p)⁻¹) ^ (m - 1) = (v₁ ^ ((m - 1) * p))⁻¹ := by
        rw [inv_pow, ← pow_mul, mul_comm p (m - 1)]
      rw [hpow_inv]
      calc v₁ ^ ((m - 1) * p) * ((m : F) * (v₁ ^ ((m - 1) * p))⁻¹ * X₁)
          = (v₁ ^ ((m - 1) * p) * (v₁ ^ ((m - 1) * p))⁻¹) * ((m : F) * X₁) := by ring
        _ = (m : F) * X₁ := by rw [mul_inv_cancel₀ (pow_ne_zero _ hv₁_ne), one_mul]
    have hr3 : v₁ ^ ((m - 1) * p) *
        (∑ j ∈ Finset.range (m - 1), ((v₁ ^ p)⁻¹) ^ j * (-X₁) ^ (m - j) * (m.choose j : F)) =
        ∑ j ∈ Finset.range (m - 1), v₁ ^ ((m - 1 - j) * p) * (-X₁) ^ (m - j) * (m.choose j : F) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < m - 1 := Finset.mem_range.mp hj
      have hsplit : v₁ ^ ((m - 1) * p) = v₁ ^ ((m - 1 - j) * p) * v₁ ^ (p * j) := by
        rw [← pow_add, mul_comm p j, ← add_mul, Nat.sub_add_cancel hj_lt.le]
      have hpow_inv : ((v₁ ^ p)⁻¹) ^ j = (v₁ ^ (p * j))⁻¹ := by rw [inv_pow, ← pow_mul]
      rw [hpow_inv, hsplit]
      calc v₁ ^ ((m - 1 - j) * p) * v₁ ^ (p * j) * ((v₁ ^ (p * j))⁻¹ * (-X₁) ^ (m - j) * (m.choose j : F))
          = v₁ ^ ((m - 1 - j) * p) * (v₁ ^ (p * j) * (v₁ ^ (p * j))⁻¹) * ((-X₁) ^ (m - j) * (m.choose j : F)) := by
            ring
        _ = v₁ ^ ((m - 1 - j) * p) * (-X₁) ^ (m - j) * (m.choose j : F) := by
            rw [mul_inv_cancel₀ (pow_ne_zero _ hv₁_ne), mul_one]; ring
    rw [hl, mul_add, mul_sub, hr1, hr2, hr3] at hmul
    rw [hmul]; ring
  -- Bound the RHS perturbation `R` strictly `< 1` and invoke `ferocious_perturbation_residue_preserved_iff`!
  let a_sc : Fin p → F := fun k => if k.1 = 1 then -(v₁ ^ ((m - 1) * (p - 1))) else 0
  have ha_sc0 : a_sc ⟨0, hp.out.pos⟩ = 0 := by simp [a_sc]
  have ha_sc_lt : ∀ k : Fin p, w (a_sc k) < 1 := fun k => by
    dsimp only [a_sc]
    split_ifs
    · rw [Valuation.map_neg, Valuation.map_pow]
      exact pow_lt_one₀ zero_le hv₁_lt (Nat.mul_ne_zero (by omega) (by have := hp.out.two_le; omega))
    · simp [zero_lt_one]
  let d_sc : F := -((m : F) * X₁) + v₁ ^ ((m - 1) * p - m) +
    ∑ j ∈ Finset.range (m - 1), v₁ ^ ((m - 1 - j) * p) * (-X₁) ^ (m - j) * (m.choose j : F)
  have hferoc_W : W ^ p + ∑ k : Fin p, a_sc k * W ^ (k : ℕ) = d_sc := by
    have h1lt : 1 < p := hp.out.one_lt
    have hsum : ∑ k : Fin p, a_sc k * W ^ (k : ℕ) = -(v₁ ^ ((m - 1) * (p - 1)) * W) := by
      rw [Finset.sum_eq_single ⟨1, h1lt⟩]
      · simp [a_sc]
      · intro k _ hk
        have hne1 : k.1 ≠ 1 := fun heq => hk (Fin.ext heq)
        simp [a_sc, hne1]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsum, ← sub_eq_add_neg]; exact hW_as
  have hd_res : w (d_sc - algebraMap K₀ F (-((m : K₀) * c₁))) < 1 := by
    have hrew : d_sc - algebraMap K₀ F (-((m : K₀) * c₁)) =
        -((m : F) * (X₁ - algebraMap K₀ F c₁)) + v₁ ^ ((m - 1) * p - m) +
        ∑ j ∈ Finset.range (m - 1), v₁ ^ ((m - 1 - j) * p) * (-X₁) ^ (m - j) * (m.choose j : F) := by
      dsimp only [d_sc]; simp only [map_neg, map_mul, map_natCast]; ring
    rw [hrew]
    refine (w.map_add _ _).trans_lt (max_lt ((w.map_add _ _).trans_lt (max_lt ?_ ?_)) ?_)
    · rw [Valuation.map_neg, Valuation.map_mul]
      exact (mul_le_mul_of_nonneg_right (natCast_val_le_one w m) zero_le).trans_lt (by simpa using hc₁_res)
    · rw [Valuation.map_pow]; exact pow_lt_one₀ zero_le hv₁_lt (by omega)
    · have haux : ∀ s : Finset ℕ, (∀ j ∈ s, j < m - 1) →
          w (∑ j ∈ s, v₁ ^ ((m - 1 - j) * p) * (-X₁) ^ (m - j) * (m.choose j : F)) < 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp [zero_lt_one]
        | insert j s hjs ih =>
          intro hlt
          rw [Finset.sum_insert hjs]
          refine (w.map_add _ _).trans_lt (max_lt ?_ (ih fun j' hj' => hlt j' (Finset.mem_insert_of_mem hj')))
          have hj_lt : j < m - 1 := hlt j (Finset.mem_insert_self j s)
          rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, Valuation.map_neg]
          have hv_lt1 : w v₁ ^ ((m - 1 - j) * p) < 1 :=
            pow_lt_one₀ zero_le hv₁_lt (Nat.mul_ne_zero (by omega) hp.out.ne_zero)
          have h1 : w v₁ ^ ((m - 1 - j) * p) * w X₁ ^ (m - j) < 1 :=
            (mul_le_mul_of_nonneg_left (pow_le_one' hX₁_le _) zero_le).trans_lt (by simpa using hv_lt1)
          exact (mul_le_mul_of_nonneg_left (natCast_val_le_one w _) zero_le).trans_lt (by simpa using h1)
      exact haux (Finset.range (m - 1)) (fun j hj => Finset.mem_range.mp hj)
  have hiff1 := (ferocious_perturbation_residue_preserved_iff w p htriv a_sc ha_sc0 ha_sc_lt
    hferoc_W hd_res).2
  -- Show `(∃ b : K₀, b ^ p = -((m : K₀) * c₁)) ↔ (∃ b : K₀, b ^ p = c₁)` since `-m ∈ 𝔽_pˣ ⊆ (K₀^p)ˣ`!
  have hm_ne : (m : K₀) ≠ 0 := by
    intro h0; exact hndvd ((CharP.cast_eq_zero_iff K₀ p m).mp h0)
  have hnegm_pow : (-(m : K₀)) ^ p = -(m : K₀) := by
    have hnat_pow : ∀ n : ℕ, (n : K₀) ^ p = (n : K₀) := fun n => by
      induction n with
      | zero => simp [zero_pow hp.out.ne_zero]
      | succ k ihk => rw [Nat.cast_succ, add_pow_char, one_pow, ihk]
    have hm_pow : (m : K₀) ^ p = (m : K₀) := hnat_pow m
    rcases hp.out.eq_two_or_odd with rfl | hodd
    · have h2 : (2 : K₀) = 0 := CharP.cast_eq_zero K₀ 2
      have hneg : -(m : K₀) = (m : K₀) := by
        calc -(m : K₀) = -(m : K₀) + (2 : K₀) * (m : K₀) := by rw [h2, zero_mul, add_zero]
          _ = (m : K₀) := by ring
      rw [hneg, hm_pow]
    · rw [(Nat.odd_iff.mpr hodd).neg_pow, hm_pow]
  have hnegm_ne : -(m : K₀) ≠ 0 := neg_ne_zero.mpr hm_ne
  refine ⟨hv₁_lt, hiff1.trans ?_⟩
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b / (-(m : K₀)), ?_⟩
    rw [div_pow, hb, hnegm_pow]
    calc -((m : K₀) * c₁) / -(m : K₀) = (-(m : K₀) * c₁) / -(m : K₀) := by ring
      _ = c₁ := mul_div_cancel_left₀ c₁ hnegm_ne
  · rintro ⟨b, hb⟩
    refine ⟨-(m : K₀) * b, ?_⟩
    rw [mul_pow, hnegm_pow, hb]; ring

/-- **Stubborn Multi-Layer Defect CI S3 — Exact True Layer-2-Only Wall via $\wp_p$-Coboundary
Perturbation (`dreamer-bee-w9` `#119`, All Primes `p ≥ 2`):**
For ANY prime `p ≥ 2`, ANY `t₀ ∈ K₀ \ K₀^p`, and ANY uniformizer `σ ∈ m_w \ {0}`:
set the Artin–Schreier coboundary perturbation `δ₁ := (t₀ * σ^{-p})^p - (t₀ * σ^{-p})`.
Then:
1. **Layer 1 (`u₁^p - u₁ = σ^{-p} + δ₁`) splits CLEANLY without any residue jump** via
   `u₁ := z₁ + t₀ * σ^{-p}` where `z₁^p - z₁ = σ^{-p}` is a pure 1D-smooth Kuhlmann element!
2. **Layer 2 (`u₂^p - u₂ = u₁`) has an UNCONDITIONAL RESIDUE-FIELD JUMP:**
   setting `W := u₂ * σ`, we have `W^p - σ^{p-1} W = z₁ * σ^p + t₀ ≡ t₀ (mod m_w)`, so
   `∀ b : K₀, ¬ w (u₂ * σ - algebraMap K₀ F b) < 1`! -/
theorem layer2_only_kuhlmann_wp_perturbation_obstruction
    {K₀ F : Type*} [Field K₀] [Field F] [Algebra K₀ F]
    {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation F Γw) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP F p]
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1)
    {t₀ : K₀} (ht₀ : ∀ x : K₀, x ^ p ≠ t₀)
    {σ z₁ u₂ : F} (hσ_ne : σ ≠ 0) (hσ_lt : w σ < 1)
    (hz₁ : z₁ ^ p - z₁ = (σ ^ p)⁻¹)
    (hu₂ : u₂ ^ p - u₂ = z₁ + algebraMap K₀ F t₀ * (σ ^ p)⁻¹) :
    let δ₁ : F := (algebraMap K₀ F t₀ * (σ ^ p)⁻¹) ^ p - algebraMap K₀ F t₀ * (σ ^ p)⁻¹
    let u₁ : F := z₁ + algebraMap K₀ F t₀ * (σ ^ p)⁻¹
    u₁ ^ p - u₁ = (σ ^ p)⁻¹ + δ₁ ∧
    ∀ b : K₀, ¬ w (u₂ * σ - algebraMap K₀ F b) < 1 := by
  intro δ₁ u₁
  have hu₁_eq : u₁ ^ p - u₁ = (σ ^ p)⁻¹ + δ₁ := by
    dsimp only [u₁, δ₁]
    rw [add_pow_char]
    calc z₁ ^ p + (algebraMap K₀ F t₀ * (σ ^ p)⁻¹) ^ p - (z₁ + algebraMap K₀ F t₀ * (σ ^ p)⁻¹)
        = (z₁ ^ p - z₁) + ((algebraMap K₀ F t₀ * (σ ^ p)⁻¹) ^ p - algebraMap K₀ F t₀ * (σ ^ p)⁻¹) := by
          ring
      _ = (σ ^ p)⁻¹ + _ := by rw [hz₁]
  refine ⟨hu₁_eq, ?_⟩
  -- Compute `w z₁ ^ p = w σ ^ (-p)`, hence `w (z₁ * σ^p) ^ p = w σ ^ (p^2 - p) < 1`, so `w (z₁ * σ^p) < 1`!
  have hσp_lt : w (σ ^ p) < 1 := by rw [Valuation.map_pow]; exact pow_lt_one₀ zero_le hσ_lt hp.out.ne_zero
  have hσpinv_gt : 1 < w (σ ^ p)⁻¹ := by
    rw [map_inv₀]
    exact (one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (pow_ne_zero p hσ_ne)))).mpr hσp_lt
  have hz₁_gt : 1 < w z₁ := by
    by_contra hle; push Not at hle
    have h1 : w (z₁ ^ p - z₁) ≤ 1 :=
      (w.map_sub _ _).trans (max_le (by rw [Valuation.map_pow]; exact pow_le_one' hle p) hle)
    rw [hz₁] at h1
    exact not_lt_of_ge h1 hσpinv_gt
  have hz₁_pow : w z₁ ^ p = (w σ ^ p)⁻¹ := by
    have hlt : w z₁ < w (z₁ ^ p) := by
      rw [Valuation.map_pow]
      have h1 : w z₁ ^ 1 < w z₁ ^ p := pow_lt_pow_right₀ hz₁_gt hp.out.one_lt
      simpa using h1
    have hlhs : w (z₁ ^ p - z₁) = w z₁ ^ p := by
      rw [sub_eq_add_neg, w.map_add_of_distinct_val (by rw [Valuation.map_neg]; exact hlt.ne'),
        Valuation.map_neg, max_eq_left hlt.le, Valuation.map_pow]
    rw [← hlhs, hz₁, map_inv₀, Valuation.map_pow]
  have hz₁σp_lt : w (z₁ * σ ^ p) < 1 := by
    have hpow : w (z₁ * σ ^ p) ^ p < 1 := by
      rw [Valuation.map_mul, Valuation.map_pow, mul_pow, hz₁_pow, ← pow_mul]
      have hsplit : p * p = p + (p * p - p) := by
        have hle : p ≤ p * p := Nat.le_mul_self p
        omega
      have hσp_ne : w σ ^ p ≠ 0 := pow_ne_zero p ((Valuation.ne_zero_iff w).mpr hσ_ne)
      rw [hsplit, pow_add, ← mul_assoc, inv_mul_cancel₀ hσp_ne, one_mul]
      exact pow_lt_one₀ zero_le hσ_lt (by have := hp.out.two_le; nlinarith)
    by_contra hge; push Not at hge
    exact not_lt_of_ge (one_le_pow₀ hge) hpow
  -- Rescale `hu₂` by `σ^p` to get `(u₂ * σ)^p - σ^(p-1) * (u₂ * σ) = z₁ * σ^p + t₀`!
  let W : F := u₂ * σ
  have hW_as : W ^ p - σ ^ (p - 1) * W = z₁ * σ ^ p + algebraMap K₀ F t₀ := by
    have hmul := congrArg (fun x => σ ^ p * x) hu₂
    have hl : σ ^ p * (u₂ ^ p - u₂) = W ^ p - σ ^ (p - 1) * W := by
      dsimp only [W]
      have hsplit : σ ^ p = σ ^ (p - 1) * σ := by rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
      rw [mul_sub, mul_pow, mul_comm (u₂ ^ p)]
      congr 1; rw [hsplit]; ring
    have hr : σ ^ p * (z₁ + algebraMap K₀ F t₀ * (σ ^ p)⁻¹) = z₁ * σ ^ p + algebraMap K₀ F t₀ := by
      rw [mul_add]
      have h2 : σ ^ p * (algebraMap K₀ F t₀ * (σ ^ p)⁻¹) = algebraMap K₀ F t₀ := by
        calc σ ^ p * (algebraMap K₀ F t₀ * (σ ^ p)⁻¹)
            = (σ ^ p * (σ ^ p)⁻¹) * algebraMap K₀ F t₀ := by ring
          _ = algebraMap K₀ F t₀ := by rw [mul_inv_cancel₀ (pow_ne_zero p hσ_ne), one_mul]
      rw [h2, mul_comm (σ ^ p) z₁]
    rw [hl, hr] at hmul; exact hmul
  let a_sc : Fin p → F := fun k => if k.1 = 1 then -(σ ^ (p - 1)) else 0
  have ha_sc0 : a_sc ⟨0, hp.out.pos⟩ = 0 := by simp [a_sc]
  have ha_sc_lt : ∀ k : Fin p, w (a_sc k) < 1 := fun k => by
    dsimp only [a_sc]
    split_ifs
    · rw [Valuation.map_neg, Valuation.map_pow]
      exact pow_lt_one₀ zero_le hσ_lt (by have := hp.out.two_le; omega)
    · simp [zero_lt_one]
  have hferoc_W : W ^ p + ∑ k : Fin p, a_sc k * W ^ (k : ℕ) = z₁ * σ ^ p + algebraMap K₀ F t₀ := by
    have hsum : ∑ k : Fin p, a_sc k * W ^ (k : ℕ) = -(σ ^ (p - 1) * W) := by
      rw [Finset.sum_eq_single ⟨1, hp.out.one_lt⟩]
      · simp [a_sc]
      · intro k _ hk
        have hne1 : k.1 ≠ 1 := fun heq => hk (Fin.ext heq)
        simp [a_sc, hne1]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsum, ← sub_eq_add_neg]; exact hW_as
  have hd_res : w ((z₁ * σ ^ p + algebraMap K₀ F t₀) - algebraMap K₀ F t₀) < 1 := by
    simpa [add_sub_cancel_right] using hz₁σp_lt
  have hiff := (ferocious_perturbation_residue_preserved_iff w p htriv a_sc ha_sc0 ha_sc_lt
    hferoc_W hd_res).2
  intro b hb
  obtain ⟨x, hx⟩ := hiff.mp ⟨b, hb⟩
  exact ht₀ x hx

end PopescuRegularBaseAndStubbornCIs

end MVLean.Research.LaurentDecidability.W10HStarAbsUnwind
