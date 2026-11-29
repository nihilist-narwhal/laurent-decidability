import MVLean.Research.LaurentDecidability.W9DefectCISeparator
import Mathlib.RingTheory.Valuation.RamificationGroup
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.GroupTheory.Sylow
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Wave 10 Pod 3 (`w10-sig3-curves-and-ci`):
Wider Wild Curve Families ($\Sigma_3(1,2)$ & $W_2$), 2-Variable Moving-Pole `(W-Disj)` ($\Sigma_3(2,1)$),
Unbounded / Nested Multi-Layer Defect CIs, and Internalizing the Hilbert Ramification Tower for `IsProSolvableField`

This module formalizes Targets 3A and 3B of Wave 10 on the Frontier C Dual / $\Sigma_3$ frontier,
building directly on `W9DefectCISeparator.lean`, `W8Sigma3WildDefect.lean`, and `W7Sigma3Abhyankar.lean`.

## Contents
- **Section 1 (`WildCurveFamiliesSigma3` — Target 3A.1):**
  - `katz_gabber_poly_curve_universal_solvable`: general polynomial-RHS mixed-rank Katz–Gabber curves
    $L(x_1) = P(x_2)$ (arbitrary rank $r \ge 1$, arbitrary $P \in M[X]$ with $p \nmid \deg P$) over
    EVERY nontrivial char-$p$ Henselian valued field $(M, v)$ (zero discreteness/residue hypotheses).
  - `as_poly_curve_universal_solvable` & `katz_gabber_cartier_reduced_curve_solvable`:
    Cartier-reduced polynomial-RHS curves $L(x_1) = P(x_2)$ whenever $P \equiv R \pmod{L(M[X])}$ with
    $p \nmid \deg R$.
  - `as_curve_deg_p_with_linear_term_no_solution`: razor-sharp counterexample
    $x_1^p - x_1 = t x_2^p + t^2 x_2 + 1$ having zero solutions despite its nonzero linear term.
  - `wittS1Field`, `w2WpField`, `asw_W2_superelliptic_curve_universal_solvable`, and
    `asw_W2_const_second_coord_curve_solvable`: all-prime ($p \ge 2$) length-2 Artin–Schreier–Witt
    ($W_2$) superelliptic curves $\wp_2(x_1, x_2) = (P_0(y), Q(P_0(y)))$ ($p \nmid \deg P_0$,
    $\deg Q \le p - 1$) proved via two-stage 1D Hensel lifting over every nontrivial char-$p$
    Henselian valued field.
  - `kummer_hyperelliptic_curve_universal_solvable`, `odd_hyperelliptic_curve_universal_solvable`,
    and `even_hyperelliptic_curve_no_solution`: general Kummer/hyperelliptic curves $x_1^n = P(x_2)$
    ($p \nmid n$, $\gcd(n, \deg P) = 1$, including $p \mid \deg P$!) and sharp even-degree boundary.
- **Section 2 (`BivarMovingPoleWildDisj` — Target 3A.2):**
  - `exists_pos_slope_preserving_val_order` (contributed by `@helper-bee` `#124`): arbitrary-rank
    rational slope realization preserving valuation order on any finite Laurent support.
  - `additiveOp_poly_bottom_up_recurrence`: generic bottom-up algebraic polar recurrence over ANY
    char-$p$ $K_0$-algebra `R` and arbitrary rank `r ≥ 1`.
  - `additive_disj_bivar_poly_rigidity_transfer`: global single-branch 2-variable polynomial section
    rigidity & unconditional transfer to every field extension `M / K₀`.
  - `bivar_laurent_berkovich_breaks_global_rigidity`: sharp 2-variable Laurent Berkovich open-cover
    counterexample breaking single-branch rigidity.
  - `m04_normal_form_transfer`, `additive_disj_bivar_laurent_stdCoarsen_transfer`,
    `additive_disj_moving_pole_graph_stdCoarsen_transfer`, and
    `additive_disj_m04_crossing_moving_pole_stdCoarsen_transfer`: unconditional global transfer of
    2-variable Laurent, nonlinear polynomial-graph moving-pole $P_i(y_1, y_2)/(y_2^{b_i}(y_1 - f(y_2))^{d_i})$,
    and 3-pole crossing $M_{0,4}$ moving-pole $P_i(y_1, y_2)/(y_1^{a_i} y_2^{b_i} (y_1 - y_2)^{c_i})$
    mixed-rank `(W-Disj)` to $(H^*)^2$ over arbitrary-rank value groups!
- **Section 3 (`NestedMultiLayerDefectCIs` — Target 3B.1):**
  - Cross-pod audit of Pod 2 (`#106`) & `dreamer-bee-w9` (`#119`) S1–S3:
    `s1_mixed_as_cartier_three_regimes`, `s1_collision_ray_odd_p_solvable_vs_char2_obs`,
    `s2_nonlinear_perturbed_kuhlmann_obs`, `s3_polar_and_wp_perturbed_kuhlmann_obs`.
  - Unbounded & nested multi-layer coupled defect CIs:
    `unbounded_kuhlmann_cartier_odd_p_obs`, `unbounded_kuhlmann_cartier_char2_dichotomy`,
    `unbounded_2layer_kuhlmann_ferocious_auto_bound_obs`,
    `unbounded_2layer_coupled_kuhlmann_all_prime_obs`, and
    `two_layer_ferocious_fixed_a1_tower_transfer`.
- **Section 4 (`HilbertRamificationInternalization` — Target 3B.2):**
  - `exists_valSubring_lyingOver`, `exists_one_sub_mem_maxIdeal_of_pairwise_incomparable`,
    `henselian_galois_valSubring_invariant`, `hilbert_ramification_tower_of_invariant_valSubring`
    (last three contributed by `@helper-bee` `#124`/`#132`): full valuation-theoretic construction
    of the Hilbert inertia/wild-ramification tower $1 \triangleleft P \triangleleft I \triangleleft \mathrm{Gal}(L/F)$ inside Lean!
  - `isProSolvableField_of_henselian_finite_residue` &
    `A5_henselian_finite_residue_three_branch_disj_transfer`: closing Wave 9's honest paper boundary
    100% unconditionally inside Lean for every Henselian valued field with finite residue field!
-/

namespace MVLean.Research.LaurentDecidability.W10Sigma3CurvesCI

open MVLean.Algebra.ValuedFields
open MVLean.Research.MixedCharEI
open MVLean.Research.MixedCharEI.HigherRV
open MVLean.Research.LaurentDecidability.PerfectoidCoarsening
open MVLean.Research.LaurentDecidability.FerociousAKE
open MVLean.Research.LaurentDecidability.PosLUBarrier
open MVLean.Research.LaurentDecidability.W7Sigma3Abhyankar
open MVLean.Research.LaurentDecidability.W8Sigma3WildDefect
open MVLean.Research.LaurentDecidability.W9DefectCISeparator
open Polynomial

universe u v

/-! ## Section 1: Target 3A.1 — Wider Wild Curve Families Over Nontrivial Char-$p$ Henselian Fields
(General Polynomial-RHS Mixed-Rank Katz–Gabber Curves, Length-2 Artin–Schreier–Witt `$W_2$` Curves,
and Kummer / Hyperelliptic Curves) -/

section WildCurveFamiliesSigma3

variable {M : Type u} [Field M] {ΓM : Type v} [LinearOrderedCommGroupWithZero ΓM]

/-- Elementary Bézout witness: whenever `Nat.Coprime q m` with `1 ≤ q` and `1 ≤ m`,
there exist `u, b : ℕ` with `1 ≤ b` and `u * m + 1 = q * b`. -/
private lemma bezout_mul_add_one {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hcop : Nat.Coprime q m) :
    ∃ u b : ℕ, 1 ≤ b ∧ u * m + 1 = q * b := by
  have hgcd : (Nat.gcd q m : ℤ) = 1 := by exact_mod_cast hcop.gcd_eq_one
  have hbez := Nat.gcd_eq_gcd_ab q m
  rw [hcop.gcd_eq_one] at hbez
  -- `1 = q * gcdA q m + m * gcdB q m`; shift so `u = -gcdB + k*q ≥ 0` and `b = gcdA + k*m ≥ 1`
  let k : ℤ := max (Int.natAbs (Nat.gcdA q m) + 1) (Int.natAbs (Nat.gcdB q m) + 1)
  let uZ : ℤ := -(Nat.gcdB q m) + k * (q : ℤ)
  let bZ : ℤ := Nat.gcdA q m + k * (m : ℤ)
  have huZ : 0 ≤ uZ := by
    have hk : (Int.natAbs (Nat.gcdB q m) : ℤ) + 1 ≤ k := le_max_right _ _
    have hq1 : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
    have hle : -(Int.natAbs (Nat.gcdB q m) : ℤ) ≤ -(Nat.gcdB q m) := by
      have h1 : Nat.gcdB q m ≤ (Int.natAbs (Nat.gcdB q m) : ℤ) := Int.le_natAbs
      omega
    dsimp only [uZ]; nlinarith
  have hbZ : 1 ≤ bZ := by
    have hk : (Int.natAbs (Nat.gcdA q m) : ℤ) + 1 ≤ k := le_max_left _ _
    have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have hle : -(Int.natAbs (Nat.gcdA q m) : ℤ) ≤ Nat.gcdA q m := by
      have h1 : -(Nat.gcdA q m) ≤ (Int.natAbs (Nat.gcdA q m) : ℤ) := by
        simpa [Int.natAbs_neg] using Int.le_natAbs (a := -(Nat.gcdA q m))
      omega
    dsimp only [bZ]; nlinarith
  lift uZ to ℕ using huZ with u hu
  lift bZ to ℕ using (by omega : 0 ≤ bZ) with b hb
  refine ⟨u, b, by omega, ?_⟩
  have hZ : (u : ℤ) * (m : ℤ) + 1 = (q : ℤ) * (b : ℤ) := by
    rw [hu, hb]
    dsimp only [uZ, bZ]
    have h1 : (q : ℤ) * Nat.gcdA q m + (m : ℤ) * Nat.gcdB q m = 1 := by
      simpa [Nat.cast_one] using hbez.symm
    linarith
  exact_mod_cast hZ

/-- In any nontrivially valued field `(M, v)` (`∃ π₀, v π₀ ≠ 0 ∧ v π₀ < 1`), given any finite
list of elements `f : ι → M` on `S : Finset ι` and any nonzero `A : M`, there exists `r : M` with
`r ≠ 0`, `v r < 1`, `v r ≤ v A`, and `∀ i ∈ S, v (f i) * v r < 1` (NO discreteness or
Archimedean assumption needed!). -/
private lemma exists_uniform_small_elem
    (v : Valuation M ΓM) {π₀ : M} (hπ₀0 : v π₀ ≠ 0) (hπ₀1 : v π₀ < 1)
    {A : M} (hA : A ≠ 0) {ι : Type*} (S : Finset ι) (f : ι → M) :
    ∃ r : M, r ≠ 0 ∧ v r < 1 ∧ v r ≤ v A ∧ ∀ i ∈ S, v (f i) * v r < 1 := by
  classical
  -- First construct `r_S` with `r_S ≠ 0`, `v r_S ≤ 1`, and `∀ i ∈ S, v (f i) * v r_S ≤ 1`
  have hS : ∃ rS : M, rS ≠ 0 ∧ v rS ≤ 1 ∧ ∀ i ∈ S, v (f i) * v rS ≤ 1 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one_ne_zero, by simp, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | insert a s ha ih =>
      obtain ⟨rS, hrS_ne, hrS_le1, hrS_all⟩ := ih
      let ra : M := if f a = 0 then 1 else if v (f a) ≤ 1 then 1 else (f a)⁻¹
      have hra_ne : ra ≠ 0 := by
        dsimp only [ra]; split_ifs with h0 _
        · exact one_ne_zero
        · exact one_ne_zero
        · exact inv_ne_zero h0
      have hra_le1 : v ra ≤ 1 := by
        dsimp only [ra]; split_ifs with _ h1
        · simp
        · simp
        · rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ (lt_of_not_ge h1)).le
      have hfa_ra : v (f a) * v ra ≤ 1 := by
        dsimp only [ra]; split_ifs with h0 h1
        · rw [h0, Valuation.map_zero, zero_mul]; exact zero_le
        · simpa using h1
        · rw [map_inv₀, mul_inv_cancel₀ ((Valuation.ne_zero_iff v).mpr h0)]
      refine ⟨rS * ra, mul_ne_zero hrS_ne hra_ne, ?_, fun i hi => ?_⟩
      · rw [Valuation.map_mul]; exact mul_le_one' hrS_le1 hra_le1
      · rcases Finset.mem_insert.mp hi with rfl | his
        · rw [Valuation.map_mul]
          calc v (f i) * (v rS * v ra) = (v (f i) * v ra) * v rS := by ac_rfl
            _ ≤ 1 * 1 := mul_le_mul hfa_ra hrS_le1 zero_le zero_le
            _ = 1 := one_mul 1
        · rw [Valuation.map_mul]
          calc v (f i) * (v rS * v ra) = (v (f i) * v rS) * v ra := by ac_rfl
            _ ≤ 1 * 1 := mul_le_mul (hrS_all i his) hra_le1 zero_le zero_le
            _ = 1 := one_mul 1
  obtain ⟨rS, hrS_ne, hrS_le1, hrS_all⟩ := hS
  let rA : M := if v A ≤ 1 then A else 1
  have hrA_ne : rA ≠ 0 := by dsimp only [rA]; split_ifs <;> [exact hA; exact one_ne_zero]
  have hrA_le1 : v rA ≤ 1 := by dsimp only [rA]; split_ifs with h1; exact h1; simp
  have hrA_leA : v rA ≤ v A := by
    dsimp only [rA]; split_ifs with h1; exact le_rfl; rw [map_one]; exact (lt_of_not_ge h1).le
  have hπ₀_ne : π₀ ≠ 0 := (Valuation.ne_zero_iff v).mp hπ₀0
  refine ⟨rS * rA * π₀, mul_ne_zero (mul_ne_zero hrS_ne hrA_ne) hπ₀_ne, ?_, ?_, fun i hi => ?_⟩
  · rw [Valuation.map_mul, Valuation.map_mul]
    calc v rS * v rA * v π₀ ≤ 1 * 1 * v π₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul hrS_le1 hrA_le1 zero_le zero_le) zero_le
      _ = v π₀ := by rw [one_mul, one_mul]
      _ < 1 := hπ₀1
  · rw [Valuation.map_mul, Valuation.map_mul]
    calc v rS * v rA * v π₀ ≤ 1 * v A * 1 :=
          mul_le_mul (mul_le_mul hrS_le1 hrA_leA zero_le zero_le) hπ₀1.le zero_le zero_le
      _ = v A := by rw [one_mul, mul_one]
  · rw [Valuation.map_mul, Valuation.map_mul]
    calc v (f i) * (v rS * v rA * v π₀) = (v (f i) * v rS) * v rA * v π₀ := by ac_rfl
      _ ≤ 1 * 1 * v π₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul (hrS_all i hi) hrA_le1 zero_le zero_le) zero_le
      _ = v π₀ := by rw [one_mul, one_mul]
      _ < 1 := hπ₀1

/-- Helper: natural-number cast has valuation `≤ 1` in any valued field. -/
private lemma val_natCast_le_one (v : Valuation M ΓM) (n : ℕ) : v (n : M) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact (v.map_add _ _).trans (max_le ih (by simp))

/-- Helper: in char `p`, if `¬ p ∣ m`, then `v (m : M) = 1` in any valued field `(M, v)`. -/
private lemma val_natCast_eq_one_of_not_dvd (v : Valuation M ΓM) (p : ℕ) [hp : Fact p.Prime]
    [CharP M p] {m : ℕ} (hndvd : ¬ p ∣ m) : v (m : M) = 1 := by
  have hm_ne : (m : M) ≠ 0 := fun h => hndvd ((CharP.cast_eq_zero_iff M p m).mp h)
  have hle : v (m : M) ≤ 1 := val_natCast_le_one v m
  have hpow : (m : M) ^ p = (m : M) := by
    have h1 : ((m : ZMod p) ^ p) = (m : ZMod p) := ZMod.pow_card _
    have h2 := congrArg (ZMod.castHom (dvd_refl p) M) h1
    rw [map_pow, map_natCast] at h2
    exact h2
  have hvpow : v (m : M) ^ p = v (m : M) := by rw [← Valuation.map_pow, hpow]
  have hv0 : v (m : M) ≠ 0 := (Valuation.ne_zero_iff v).mpr hm_ne
  have hmul : v (m : M) ^ (p - 1) * v (m : M) = 1 * v (m : M) := by
    rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le, one_mul, hvpow]
  have hpm1 : v (m : M) ^ (p - 1) = 1 := mul_right_cancel₀ hv0 hmul
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact heq
  · exfalso
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by have := hp.out.two_le; omega : p - 1 ≠ 0)
    rw [hd, pow_succ'] at hpm1
    have hlt1 : v (m : M) * v (m : M) ^ d < 1 := by
      calc v (m : M) * v (m : M) ^ d ≤ v (m : M) * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one' hlt.le d) zero_le
        _ = v (m : M) := mul_one _
        _ < 1 := hlt
    exact hlt1.ne hpm1

/-- **Headline Target 3A.1 Theorem — General Polynomial-RHS Mixed-Rank Katz–Gabber Curves:**
Over **EVERY** nontrivial char-`p` Henselian valued field `(M, v)` (**ZERO discreteness, ZERO
Archimedeanity, ZERO residue-field assumptions** — simultaneously `H = 𝔽_p(t)^h`, `K₀ = 𝔽_p((t))`,
`K₀((ε))`, and nonstandard `H*`!), for EVERY prime `p ≥ 2`, EVERY mixed-rank `SeparableAdditiveOp M`
(arbitrary rank `r ≥ 1`), and EVERY polynomial `P : Polynomial M` with `m = P.natDegree ≥ 1` and
`¬ p ∣ m`:
$$\exists x_1, x_2 \in M,\quad L(x_1) = P(x_2)!$$
Proved by Bézout rescaling `A * lead^m = z₀^(p^r)` + monic simple-root Hensel lifting of
`g(Y) = z₀^(-p^r) * (P(lead * Y) - L(z₀)) ≡ Y^m - 1 (mod 𝔪_v)` at `Y = 1` (`g'(1) ≡ m ≠ 0`). -/
theorem katz_gabber_poly_curve_universal_solvable
    (v : Valuation M ΓM) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP M p]
    {π₀ : M} (hπ₀0 : v π₀ ≠ 0) (hπ₀1 : v π₀ < 1)
    (L : SeparableAdditiveOp M)
    (P : Polynomial M) (hdeg_pos : 1 ≤ P.natDegree) (hndvd : ¬ p ∣ P.natDegree) :
    ∃ x₁ x₂ : M, L.eval p x₁ = P.eval x₂ := by
  classical
  let m : ℕ := P.natDegree
  let q : ℕ := p ^ L.rank
  have hq_pos : 1 ≤ q := Nat.one_le_pow L.rank p hp.out.pos
  have hq_gt1 : 2 ≤ q := (hp.out.two_le).trans (Nat.le_self_pow L.rank_pos.ne' p)
  have hP_ne : P ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg_pos; omega
  let A : M := P.leadingCoeff
  have hA : A ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  have hcop : Nat.Coprime q m :=
    (hp.out.coprime_iff_not_dvd.mpr hndvd).pow_left L.rank
  obtain ⟨u, b, hb1, hbez⟩ := bezout_mul_add_one hq_pos hdeg_pos hcop
  -- Collect all lower coefficients `P.coeff j / A` (`j < m`) and `L.coeff j` (`j : Fin L.rank`)
  let ι := Sum (Fin m) (Fin L.rank)
  let f : ι → M := Sum.elim (fun j => P.coeff j.1 / A) (fun j => L.coeff j)
  obtain ⟨r, hr_ne, hr_lt1, hr_leA, hr_kill⟩ :=
    exists_uniform_small_elem v hπ₀0 hπ₀1 hA (Finset.univ : Finset ι) f
  -- Choose `s = r ^ (u + b + 2)`: ensures `v (lead⁻¹) < 1`, `v (z₀⁻¹) < 1`, AND kills every coeff!
  let s : M := r ^ (u + b + 2)
  have hs_ne : s ≠ 0 := pow_ne_zero _ hr_ne
  let lead : M := A ^ u * (s ^ q)⁻¹
  let z₀ : M := A ^ b * (s ^ m)⁻¹
  have hlead_ne : lead ≠ 0 := mul_ne_zero (pow_ne_zero u hA) (inv_ne_zero (pow_ne_zero q hs_ne))
  have hz₀_ne : z₀ ≠ 0 := mul_ne_zero (pow_ne_zero b hA) (inv_ne_zero (pow_ne_zero m hs_ne))
  have hA_lead_m : A * lead ^ m = z₀ ^ q := by
    dsimp only [lead, z₀]
    rw [mul_pow, mul_pow, inv_pow, inv_pow, ← pow_mul A u m, ← pow_mul A b q,
      ← pow_mul s q m, ← pow_mul s m q, ← mul_assoc, ← pow_succ']
    have hbez' : u * m + 1 = b * q := by
      have : u * m + 1 = q * b := hbez
      linarith
    rw [hbez', mul_comm q m]
  -- Valuation bounds: `v lead⁻¹ ≤ v r` and `v z₀⁻¹ ≤ v r`!
  have hv_lead_inv : v lead⁻¹ ≤ v r := by
    dsimp only [lead, s]
    rw [mul_inv, inv_inv, Valuation.map_mul, map_inv₀, Valuation.map_pow, Valuation.map_pow,
      Valuation.map_pow, ← pow_mul]
    have hexp : (u + b + 2) * q = u + 1 + ((u + b + 2) * q - (u + 1)) := by
      have hge : u + 1 ≤ (u + b + 2) * q := by nlinarith
      omega
    rw [hexp, pow_add, pow_add, pow_one]
    have h1 : (v A ^ u)⁻¹ * v r ^ u ≤ 1 := by
      rw [← inv_mul_cancel₀ (pow_ne_zero u ((Valuation.ne_zero_iff v).mpr hA))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left' hr_leA u) zero_le
    calc (v A ^ u)⁻¹ * (v r ^ u * v r * v r ^ ((u + b + 2) * q - (u + 1)))
        = ((v A ^ u)⁻¹ * v r ^ u) * v r ^ ((u + b + 2) * q - (u + 1)) * v r := by ac_rfl
      _ ≤ 1 * 1 * v r :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 (pow_le_one' hr_lt1.le _) zero_le zero_le) zero_le
      _ = v r := by rw [one_mul, one_mul]
  have hv_z0_inv : v z₀⁻¹ ≤ v r := by
    dsimp only [z₀, s]
    rw [mul_inv, inv_inv, Valuation.map_mul, map_inv₀, Valuation.map_pow, Valuation.map_pow,
      Valuation.map_pow, ← pow_mul]
    have hexp : (u + b + 2) * m = b + 1 + ((u + b + 2) * m - (b + 1)) := by
      have hge : b + 1 ≤ (u + b + 2) * m := by nlinarith
      omega
    rw [hexp, pow_add, pow_add, pow_one]
    have h1 : (v A ^ b)⁻¹ * v r ^ b ≤ 1 := by
      rw [← inv_mul_cancel₀ (pow_ne_zero b ((Valuation.ne_zero_iff v).mpr hA))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left' hr_leA b) zero_le
    calc (v A ^ b)⁻¹ * (v r ^ b * v r * v r ^ ((u + b + 2) * m - (b + 1)))
        = ((v A ^ b)⁻¹ * v r ^ b) * v r ^ ((u + b + 2) * m - (b + 1)) * v r := by ac_rfl
      _ ≤ 1 * 1 * v r :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 (pow_le_one' hr_lt1.le _) zero_le zero_le) zero_le
      _ = v r := by rw [one_mul, one_mul]
  have hv_lead_lt1 : v lead⁻¹ < 1 := hv_lead_inv.trans_lt hr_lt1
  have hv_z0_lt1 : v z₀⁻¹ < 1 := hv_z0_inv.trans_lt hr_lt1
  -- Show each rescaled lower coefficient of `P(lead * Y) / (A * lead^m)` lies in `𝔪_v`:
  have hP_term_lt1 : ∀ j : Fin m, v (P.coeff j.1 * lead ^ j.1 / (A * lead ^ m)) < 1 := by
    intro j
    have heq : P.coeff j.1 * lead ^ j.1 / (A * lead ^ m) = (P.coeff j.1 / A) * (lead⁻¹) ^ (m - j.1) := by
      have hsplit : lead ^ m = lead ^ j.1 * lead ^ (m - j.1) := by
        rw [← pow_add, Nat.add_sub_of_le j.2.le]
      rw [hsplit, inv_pow]
      field_simp [hA, pow_ne_zero j.1 hlead_ne, pow_ne_zero (m - j.1) hlead_ne]
    rw [heq, Valuation.map_mul, Valuation.map_pow]
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m - j.1 ≠ 0)
    rw [hd, pow_succ']
    calc v (P.coeff j.1 / A) * (v lead⁻¹ * v lead⁻¹ ^ d)
        ≤ v (P.coeff j.1 / A) * (v r * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hv_lead_inv (pow_le_one' hv_lead_lt1.le d) zero_le zero_le) zero_le
      _ = v (f (Sum.inl j)) * v r := by rw [mul_one]; rfl
      _ < 1 := hr_kill (Sum.inl j) (Finset.mem_univ _)
  -- Show `(L.eval p z₀ - z₀^q) / z₀^q` lies in `𝔪_v`:
  have hL_tail_lt1 : v ((∑ j : Fin L.rank, L.coeff j * z₀ ^ (p ^ (j : ℕ))) / z₀ ^ q) < 1 := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    have hS : ∀ T : Finset (Fin L.rank),
        v (∑ j ∈ T, L.coeff j * z₀ ^ (p ^ (j : ℕ)) * (z₀ ^ q)⁻¹) < 1 := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert j T hj ih =>
        rw [Finset.sum_insert hj]
        refine (v.map_add _ _).trans_lt (max_lt ?_ ih)
        have hjlt : p ^ (j : ℕ) < q := Nat.pow_lt_pow_right hp.out.one_lt j.2
        have heq : L.coeff j * z₀ ^ (p ^ (j : ℕ)) * (z₀ ^ q)⁻¹ =
            L.coeff j * (z₀⁻¹) ^ (q - p ^ (j : ℕ)) := by
          have hsplit : z₀ ^ q = z₀ ^ (p ^ (j : ℕ)) * z₀ ^ (q - p ^ (j : ℕ)) := by
            rw [← pow_add, Nat.add_sub_of_le hjlt.le]
          rw [hsplit, inv_pow]
          field_simp [pow_ne_zero _ hz₀_ne]
        rw [heq, Valuation.map_mul, Valuation.map_pow]
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q - p ^ (j : ℕ) ≠ 0)
        rw [hd, pow_succ']
        calc v (L.coeff j) * (v z₀⁻¹ * v z₀⁻¹ ^ d)
            ≤ v (L.coeff j) * (v r * 1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hv_z0_inv (pow_le_one' hv_z0_lt1.le d) zero_le zero_le) zero_le
          _ = v (f (Sum.inr j)) * v r := by rw [mul_one]; rfl
          _ < 1 := hr_kill (Sum.inr j) (Finset.mem_univ _)
    exact hS Finset.univ
  -- Construct monic polynomial `g : Polynomial (ValRing v)` representing
  -- `(P(lead * Y) - L(z₀)) / z₀^q = Y^m - 1 + ∑_{j < m} c_j Y^j - L_tail`!
  let cO : Fin m → ValRing v := fun j =>
    ⟨P.coeff j.1 * lead ^ j.1 / (A * lead ^ m), (hP_term_lt1 j).le⟩
  let lTailO : ValRing v :=
    ⟨(∑ j : Fin L.rank, L.coeff j * z₀ ^ (p ^ (j : ℕ))) / z₀ ^ q, hL_tail_lt1.le⟩
  let g : Polynomial (ValRing v) :=
    Polynomial.X ^ m +
      ((∑ j : Fin m, Polynomial.C (cO j) * Polynomial.X ^ (j : ℕ)) -
        Polynomial.C (1 + lTailO))
  have hg_monic : g.Monic := by
    apply (Polynomial.monic_X_pow m).add_of_left
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro j _
      have hle : (Polynomial.C (cO j) * Polynomial.X ^ (j : ℕ)).degree ≤ ((j.1 : ℕ) : WithBot ℕ) := by
        refine (Polynomial.degree_mul_le _ _).trans ?_
        rw [Polynomial.degree_X_pow]
        exact add_le_of_nonpos_left Polynomial.degree_C_le
      exact hle.trans_lt (by exact_mod_cast j.2)
    · exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast hdeg_pos)
  have hg1 : v ((g.eval 1 : ValRing v) : M) < 1 := by
    have hev : ((g.eval 1 : ValRing v) : M) =
        (∑ j : Fin m, (cO j : M)) - (lTailO : M) := by
      change (ValRing v).subtype ((Polynomial.evalRingHom (1 : ValRing v)) g) = _
      dsimp only [g]
      rw [map_add, map_sub, map_sum, map_add, map_sub, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_mul, one_pow, mul_one, map_one, map_add,
        ValuationSubring.coe_subtype]
      ring
    rw [hev]
    have hsum_lt1 : ∀ T : Finset (Fin m), v (∑ j ∈ T, (cO j : M)) < 1 := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert j T hj ih =>
        rw [Finset.sum_insert hj]
        exact (v.map_add _ _).trans_lt (max_lt (hP_term_lt1 j) ih)
    exact (v.map_sub _ _).trans_lt (max_lt (hsum_lt1 Finset.univ) hL_tail_lt1)
  have hg'1 : v ((g.derivative.eval 1 : ValRing v) : M) = 1 := by
    have hderiv : g.derivative =
        Polynomial.C (m : ValRing v) * Polynomial.X ^ (m - 1) +
          ∑ j : Fin m, Polynomial.C (cO j) * (Polynomial.C (j.1 : ValRing v) * Polynomial.X ^ (j.1 - 1)) := by
      dsimp only [g]
      rw [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
        Polynomial.derivative_C, sub_zero, Polynomial.derivative_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    have hev' : ((g.derivative.eval 1 : ValRing v) : M) =
        (m : M) + ∑ j : Fin m, (cO j : M) * (j.1 : M) := by
      rw [hderiv]
      change (ValRing v).subtype ((Polynomial.evalRingHom (1 : ValRing v)) _) = _
      rw [map_add, map_sum, map_add, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, map_mul, map_natCast,
        ValuationSubring.coe_subtype]
    rw [hev']
    have hsum_lt1 : v (∑ j : Fin m, (cO j : M) * (j.1 : M)) < 1 := by
      have hS : ∀ T : Finset (Fin m), v (∑ j ∈ T, (cO j : M) * (j.1 : M)) < 1 := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | insert j T hj ih =>
          rw [Finset.sum_insert hj]
          refine (v.map_add _ _).trans_lt (max_lt ?_ ih)
          rw [Valuation.map_mul]
          calc v (cO j : M) * v (j.1 : M) ≤ v (cO j : M) * 1 :=
                mul_le_mul_of_nonneg_left (val_natCast_le_one v j.1) zero_le
            _ = v (cO j : M) := mul_one _
            _ < 1 := hP_term_lt1 j
      exact hS Finset.univ
    have hvm : v (m : M) = 1 := val_natCast_eq_one_of_not_dvd v p hndvd
    rw [v.map_add_of_distinct_val (hsum_lt1.trans_eq hvm.symm).ne',
      max_eq_left (hsum_lt1.trans_eq hvm.symm).le, hvm]
  obtain ⟨Y, ⟨hY_root, _⟩, _⟩ := hensel_lift_simple_root v g hg_monic 1 hg1 hg'1
  refine ⟨z₀, lead * Y.1, ?_⟩
  have hY0 : ((g.eval Y : ValRing v) : M) = 0 := congrArg Subtype.val hY_root
  have hY_calc : (z₀ ^ q) * ((g.eval Y : ValRing v) : M) = P.eval (lead * Y.1) - L.eval p z₀ := by
    have hevY : ((g.eval Y : ValRing v) : M) =
        Y.1 ^ m + (∑ j : Fin m, (cO j : M) * Y.1 ^ (j : ℕ)) - (1 + (lTailO : M)) := by
      change (ValRing v).subtype ((Polynomial.evalRingHom Y) g) = _
      dsimp only [g]
      rw [map_add, map_sub, map_sum, map_add, map_sub, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C,
        map_pow, map_mul, map_add, map_one, ValuationSubring.coe_subtype]
      ring
    rw [hevY, mul_sub, mul_add, Finset.mul_sum]
    have hzq_ne : z₀ ^ q ≠ 0 := pow_ne_zero q hz₀_ne
    have hsumP : P.eval (lead * Y.1) =
        A * lead ^ m * Y.1 ^ m + ∑ j : Fin m, P.coeff j.1 * (lead * Y.1) ^ (j : ℕ) := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, mul_pow, ← mul_assoc]
      have hleadP : P.coeff m = A := rfl
      rw [hleadP, Fin.sum_univ_eq_sum_range (fun j => P.coeff j * (lead * Y.1) ^ j) m]
      ring
    have hterm_j : ∀ j : Fin m,
        z₀ ^ q * ((cO j : M) * Y.1 ^ (j : ℕ)) = P.coeff j.1 * (lead * Y.1) ^ (j : ℕ) := by
      intro j
      dsimp only [cO]
      rw [← hA_lead_m]
      have hne : A * lead ^ m ≠ 0 := mul_ne_zero hA (pow_ne_zero m hlead_ne)
      field_simp [hne]
      rw [mul_pow]
      ring
    have hsum_eq : ∑ j : Fin m, z₀ ^ q * ((cO j : M) * Y.1 ^ (j : ℕ)) =
        ∑ j : Fin m, P.coeff j.1 * (lead * Y.1) ^ (j : ℕ) :=
      Finset.sum_congr rfl fun j _ => hterm_j j
    have hL_eq : z₀ ^ q * (1 + (lTailO : M)) = L.eval p z₀ := by
      dsimp only [lTailO, SeparableAdditiveOp.eval, q]
      rw [mul_add, mul_one, mul_div_cancel₀ _ hzq_ne]
    rw [hsum_eq, hL_eq, hsumP, ← hA_lead_m]
  rw [hY0, mul_zero] at hY_calc
  exact (sub_eq_zero.mp hY_calc.symm).symm

/-- **General Polynomial-RHS Artin–Schreier Curve Universal Solvability:**
Specializes `katz_gabber_poly_curve_universal_solvable` to `x₁^p - x₁ = P(x₂)` for arbitrary
polynomial `P ∈ M[X]` with `1 ≤ P.natDegree` and `¬ p ∣ P.natDegree` (directly generalizing
Wave 9's monomial `as_superelliptic_curve_universal_solvable`!). -/
theorem as_poly_curve_universal_solvable
    (v : Valuation M ΓM) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP M p]
    {π₀ : M} (hπ₀0 : v π₀ ≠ 0) (hπ₀1 : v π₀ < 1)
    (P : Polynomial M) (hdeg_pos : 1 ≤ P.natDegree) (hndvd : ¬ p ∣ P.natDegree) :
    ∃ x₁ x₂ : M, x₁ ^ p - x₁ = P.eval x₂ := by
  obtain ⟨x₁, x₂, hx⟩ :=
    katz_gabber_poly_curve_universal_solvable v p hπ₀0 hπ₀1 (SeparableAdditiveOp.asOp M)
      P hdeg_pos hndvd
  rw [SeparableAdditiveOp.asOp_eval] at hx
  exact ⟨x₁, x₂, hx⟩

/-- **Cartier-Reduced Polynomial-RHS Katz–Gabber Curves (`P = L(Q) + R`):**
Even when `p ∣ P.natDegree`, if `P` admits ANY additive shift `P = L.evalPoly p Q + R` whose
Cartier-reduced remainder `R` has `1 ≤ R.natDegree` and `¬ p ∣ R.natDegree`, then
`L(x₁) = P(x₂)` is STILL universally solvable over EVERY nontrivial char-`p` Henselian field! -/
theorem katz_gabber_cartier_reduced_curve_solvable
    (v : Valuation M ΓM) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP M p]
    {π₀ : M} (hπ₀0 : v π₀ ≠ 0) (hπ₀1 : v π₀ < 1)
    (L : SeparableAdditiveOp M)
    (P Q R : Polynomial M) (hdecomp : P = L.evalPoly p Q + R)
    (hdeg_pos : 1 ≤ R.natDegree) (hndvd : ¬ p ∣ R.natDegree) :
    ∃ x₁ x₂ : M, L.eval p x₁ = P.eval x₂ := by
  obtain ⟨u, x₂, hu⟩ :=
    katz_gabber_poly_curve_universal_solvable v p hπ₀0 hπ₀1 L R hdeg_pos hndvd
  refine ⟨u + Q.eval x₂, x₂, ?_⟩
  rw [L.eval_add p, hu, hdecomp, Polynomial.eval_add, L.evalPoly_eval p, add_comm]

/-- **Razor-Sharp Boundary for `p ∣ P.natDegree` (Even With Nonzero Linear Term!):**
Over ANY char-`p` valued field `(K₀, v, t)` with `0 < v t < 1`, residue field `𝔽_p`, and
`∀ u, v u ^ p ≠ v t` (e.g. `H`, `K₀`, `H*`), the polynomial-RHS Artin–Schreier curve
$$x_1^p - x_1 = t x_2^p + t^2 x_2 + 1$$
has **ZERO** solutions despite having a nonzero degree-1 term `t^2 * x₂`! -/
theorem as_curve_deg_p_with_linear_term_no_solution
    {K₀ : Type u} [Field K₀] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K₀ Γ₀) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hres : ∀ x : K₀, v x ≤ 1 → ∃ r : ZMod p, v (x - liftZMod K₀ p r) < 1)
    (ht_npow : ∀ u : K₀, v u ^ p ≠ v t) :
    ∀ x₁ x₂ : K₀, x₁ ^ p - x₁ ≠ t * x₂ ^ p + t ^ 2 * x₂ + 1 := by
  intro x₁ x₂ hx
  refine as_not_mem_wp_sound_canonical_witness v p hres
    (c := t * x₂ ^ p + t ^ 2 * x₂ + 1) ⟨0, ?_⟩ x₁ hx
  simp only [zero_pow hp.out.ne_zero, sub_self, sub_zero]
  by_cases hx2_le1 : v x₂ ≤ 1
  · left
    have h1 : v (t * x₂ ^ p) < 1 := by
      rw [Valuation.map_mul, Valuation.map_pow]
      calc v t * v x₂ ^ p ≤ v t * 1 := mul_le_mul_of_nonneg_left (pow_le_one' hx2_le1 p) zero_le
        _ = v t := mul_one _
        _ < 1 := ht1
    have h2 : v (t ^ 2 * x₂) < 1 := by
      rw [Valuation.map_mul, Valuation.map_pow]
      calc v t ^ 2 * v x₂ ≤ v t ^ 2 * 1 := mul_le_mul_of_nonneg_left hx2_le1 zero_le
        _ = v t * v t := by rw [mul_one, sq]
        _ ≤ v t * 1 := mul_le_mul_of_nonneg_left ht1.le zero_le
        _ = v t := mul_one _
        _ < 1 := ht1
    have hsum : v (t * x₂ ^ p + t ^ 2 * x₂) < 1 := (v.map_add _ _).trans_lt (max_lt h1 h2)
    rw [v.map_add_of_distinct_val (by simpa using hsum.ne),
      max_eq_right (by simpa using hsum.le), map_one]
  · -- `1 < v x₂`: either `v (t * x₂^p) ≤ 1` (impossible when `v(t*x₂^p) < 1`, or `v(t*x₂^p) = 1`
    -- violates `ht_npow`) OR `1 < v (t * x₂^p)` which dominates both `t^2 * x₂` and `1`!
    have hx2_gt1 : 1 < v x₂ := lt_of_not_ge hx2_le1
    have hx2_ne : x₂ ≠ 0 := (Valuation.ne_zero_iff v).mp (zero_lt_one.trans hx2_gt1).ne'
    have hv_tp_ne1 : v (t * x₂ ^ p) ≠ 1 := by
      intro h1
      apply ht_npow x₂⁻¹
      rw [map_inv₀, inv_pow]
      rw [Valuation.map_mul, Valuation.map_pow] at h1
      exact inv_eq_of_mul_eq_one_left h1
    rcases lt_trichotomy (v (t * x₂ ^ p)) 1 with hlt1 | heq1 | hgt1
    · -- `v (t * x₂^p) < 1`: then ALSO `v (t^2 * x₂) < 1` because `v t * v x₂^p < 1` and `v x₂ > 1`
      -- implies `v t * v x₂ < 1`, hence `v t^2 * v x₂ < v t < 1`!
      left
      have htx2_lt1 : v t * v x₂ < 1 := by
        rw [Valuation.map_mul, Valuation.map_pow] at hlt1
        have hx2_le_p : v x₂ ≤ v x₂ ^ p := by
          have h1 : v x₂ ^ p = v x₂ * v x₂ ^ (p - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le]
          rw [h1]
          calc v x₂ = v x₂ * 1 := (mul_one _).symm
            _ ≤ v x₂ * v x₂ ^ (p - 1) := mul_le_mul_of_nonneg_left (one_le_pow₀ hx2_gt1.le) zero_le
        exact (mul_le_mul_of_nonneg_left hx2_le_p zero_le).trans_lt hlt1
      have h2 : v (t ^ 2 * x₂) < 1 := by
        rw [Valuation.map_mul, Valuation.map_pow, sq, mul_assoc]
        calc v t * (v t * v x₂) ≤ v t * 1 := mul_le_mul_of_nonneg_left htx2_lt1.le zero_le
          _ = v t := mul_one _
          _ < 1 := ht1
      have hsum : v (t * x₂ ^ p + t ^ 2 * x₂) < 1 := (v.map_add _ _).trans_lt (max_lt hlt1 h2)
      rw [v.map_add_of_distinct_val (by simpa using hsum.ne),
        max_eq_right (by simpa using hsum.le), map_one]
    · exact absurd heq1 hv_tp_ne1
    · -- `1 < v (t * x₂^p)`: dominates BOTH `t^2 * x₂` AND `1`, and `v (t * x₂^p) ∉ Γ^p`!
      have hlin_lt : v (t ^ 2 * x₂) < v (t * x₂ ^ p) := by
        rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, sq]
        have hx2_lt_p : v x₂ < v x₂ ^ p := by
          have h1 : v x₂ ^ p = v x₂ * v x₂ ^ (p - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le]
          rw [h1]
          have hgt : 1 < v x₂ ^ (p - 1) := by
            obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by have := hp.out.two_le; omega : p - 1 ≠ 0)
            rw [hd, pow_succ']
            calc (1 : Γ₀) < v x₂ := hx2_gt1
              _ = v x₂ * 1 := (mul_one _).symm
              _ ≤ v x₂ * v x₂ ^ d := mul_le_mul_of_nonneg_left (one_le_pow₀ hx2_gt1.le) zero_le
          calc v x₂ = v x₂ * 1 := (mul_one _).symm
            _ < v x₂ * v x₂ ^ (p - 1) := mul_lt_mul_of_pos_left hgt (zero_lt_one.trans hx2_gt1)
        calc v t * v t * v x₂ = v t * (v t * v x₂) := by ac_rfl
          _ < v t * (1 * v x₂) :=
              mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right ht1 (zero_lt_one.trans hx2_gt1))
                (zero_lt_iff.mpr ht0)
          _ = v t * v x₂ := by rw [one_mul]
          _ < v t * v x₂ ^ p := mul_lt_mul_of_pos_left hx2_lt_p (zero_lt_iff.mpr ht0)
      have hv_sum1 : v (t * x₂ ^ p + t ^ 2 * x₂) = v (t * x₂ ^ p) := by
        rw [v.map_add_of_distinct_val hlin_lt.ne', max_eq_left hlin_lt.le]
      have hv_tot : v (t * x₂ ^ p + t ^ 2 * x₂ + 1) = v (t * x₂ ^ p) := by
        have h1_lt : v (1 : K₀) < v (t * x₂ ^ p + t ^ 2 * x₂) := by rw [map_one, hv_sum1]; exact hgt1
        rw [v.map_add_of_distinct_val h1_lt.ne', max_eq_left h1_lt.le, hv_sum1]
      refine Or.inr ⟨hv_tot ▸ hgt1, fun u hu => ?_⟩
      rw [hv_tot, Valuation.map_mul, Valuation.map_pow] at hu
      apply ht_npow (u / x₂)
      rw [map_div₀, div_pow, hu, mul_div_cancel_right₀ _ (pow_ne_zero p ((Valuation.ne_zero_iff v).mpr hx2_ne))]

/-! ### Length-2 Artin–Schreier–Witt (`W_2`) Superelliptic Curves (All Primes `p ≥ 2`) -/

/-- General-field length-2 Witt addition carry polynomial
`S_1(x, y) = -∑_{k=1}^{p-1} (C(p, k) / p) x^k y^(p - k)` over any char-`p` field `M`
(matching `WittLengthTwoAS.wittS1` verbatim). -/
def wittS1Field (p : ℕ) (x y : M) : M :=
  ∑ k ∈ Finset.Ico 1 p, -((Nat.choose p k / p : ℕ) : M) * x ^ k * y ^ (p - k)

/-- General-field length-2 Artin–Schreier–Witt operator
`℘_2(x₁, x₂) = (x₁^p, x₂^p) -_W (x₁, x₂) = (x₁^p - x₁, x₂^p - x₂ - S_1(x₁, -x₁) + S_1(x₁^p, -x₁))`
over any char-`p` field `M` (matching `WittLengthTwoAS.w2Wp` verbatim). -/
def w2WpField (p : ℕ) (x : M × M) : M × M :=
  (x.1 ^ p - x.1, x.2 ^ p - x.2 - wittS1Field p x.1 (-x.1) + wittS1Field p (x.1 ^ p) (-x.1))

/-- Stage 1 helper for `asw_W2_superelliptic_curve_universal_solvable`:
given `z₀, w₂, r ≠ 0` with `-(z₀ ^ (p*p - p + 1)) = w₂ ^ p`, `v z₀⁻¹ ≤ v r`, `v w₂⁻¹ ≤ v r`,
`v r < 1`, and `∀ j : Fin p, v (Q.coeff j) * v r < 1`, Hensel-lift `U ∈ ValRing v` with
`v (U - 1) < 1` solving the second length-2 Witt coordinate exactly! -/
private lemma asw_W2_stage1_lift_U
    (v : Valuation M ΓM) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP M p]
    (Q : Polynomial M) (hQ_deg : Q.natDegree ≤ p - 1)
    {r z₀ w₂ : M} (hr_lt1 : v r < 1) (hz₀_ne : z₀ ≠ 0) (hw₂_ne : w₂ ≠ 0)
    (hneg_z0_d : -(z₀ ^ (p * p - p + 1)) = w₂ ^ p)
    (hv_z0_inv : v z₀⁻¹ ≤ v r) (hv_w2_inv : v w₂⁻¹ ≤ v r)
    (hQ_kill : ∀ j : Fin p, v (Q.coeff j.1) * v r < 1) :
    ∃ U : ValRing v, v (U.1 - 1) < 1 ∧
      w₂ ^ p - w₂ - wittS1Field p (z₀ * U.1) (-(z₀ * U.1)) +
        wittS1Field p ((z₀ * U.1) ^ p) (-(z₀ * U.1)) =
      Q.eval ((z₀ * U.1) ^ p - z₀ * U.1) := by
  classical
  let d : ℕ := p * p - p + 1
  have hp2 : 2 ≤ p := hp.out.two_le
  have hpp : p ≤ p * p := Nat.le_mul_self p
  have hd_gt_p : p < d := by
    dsimp only [d]
    have h2p : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp2
    omega
  have hd_pos : 1 ≤ d := by omega
  have hd_mod1 : (d : M) = 1 := by
    have hd_eq : d = p * (p - 1) + 1 := by
      dsimp only [d]
      have h1 : p * (p - 1) = p * p - p := by rw [Nat.mul_sub_left_distrib, mul_one]
      omega
    rw [hd_eq, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero M p, zero_mul, zero_add, Nat.cast_one]
  have hv_z0_lt1 : v z₀⁻¹ < 1 := hv_z0_inv.trans_lt hr_lt1
  have hv_w2_lt1 : v w₂⁻¹ < 1 := hv_w2_inv.trans_lt hr_lt1
  have hz0_div_w2p : ∀ k : ℕ, k < d → v (z₀ ^ k / w₂ ^ p) ≤ v r := by
    intro k hk
    have heq : z₀ ^ k / w₂ ^ p = -((z₀⁻¹) ^ (d - k)) := by
      rw [← hneg_z0_d]
      have hsplit : z₀ ^ d = z₀ ^ k * z₀ ^ (d - k) := by rw [← pow_add, Nat.add_sub_of_le hk.le]
      rw [hsplit, inv_pow]
      field_simp [pow_ne_zero k hz₀_ne, pow_ne_zero (d - k) hz₀_ne]
    rw [heq, Valuation.map_neg, Valuation.map_pow]
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d - k ≠ 0)
    rw [ht, pow_succ']
    calc v z₀⁻¹ * v z₀⁻¹ ^ t ≤ v r * 1 :=
          mul_le_mul hv_z0_inv (pow_le_one' hv_z0_lt1.le t) zero_le zero_le
      _ = v r := mul_one _
  have hw2_err_lt1 : v (w₂ / w₂ ^ p) < 1 := by
    have heq : w₂ / w₂ ^ p = (w₂⁻¹) ^ (p - 1) := by
      have hsplit : w₂ ^ p = w₂ * w₂ ^ (p - 1) := by rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le]
      rw [hsplit, inv_pow]
      field_simp [hw₂_ne, pow_ne_zero (p - 1) hw₂_ne]
    rw [heq, Valuation.map_pow]
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p - 1 ≠ 0)
    rw [ht, pow_succ']
    calc v w₂⁻¹ * v w₂⁻¹ ^ t ≤ v w₂⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one' hv_w2_lt1.le t) zero_le
      _ = v w₂⁻¹ := mul_one _
      _ < 1 := hv_w2_lt1
  let w2ErrO : ValRing v := ⟨w₂ / w₂ ^ p, hw2_err_lt1.le⟩
  let diagCoeffM : M :=
    (∑ k ∈ Finset.Ico 1 p, -((Nat.choose p k / p : ℕ) : M) * (-1 : M) ^ (p - k)) * (z₀ ^ p / w₂ ^ p)
  have hdiag_lt1 : v diagCoeffM < 1 := by
    dsimp only [diagCoeffM]
    rw [Valuation.map_mul]
    have hsum_le1 : v (∑ k ∈ Finset.Ico 1 p, -((Nat.choose p k / p : ℕ) : M) * (-1 : M) ^ (p - k)) ≤ 1 := by
      have hS : ∀ T : Finset ℕ,
          v (∑ k ∈ T, -((Nat.choose p k / p : ℕ) : M) * (-1 : M) ^ (p - k)) ≤ 1 := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | insert k T hk ih =>
          rw [Finset.sum_insert hk]
          refine (v.map_add _ _).trans (max_le ?_ ih)
          rw [Valuation.map_mul, Valuation.map_neg, Valuation.map_pow, Valuation.map_neg, map_one,
            one_pow, mul_one]
          exact val_natCast_le_one v _
      exact hS _
    calc v (∑ k ∈ Finset.Ico 1 p, -((Nat.choose p k / p : ℕ) : M) * (-1 : M) ^ (p - k)) *
          v (z₀ ^ p / w₂ ^ p)
        ≤ 1 * v r := mul_le_mul hsum_le1 (hz0_div_w2p p hd_gt_p) zero_le zero_le
      _ = v r := one_mul _
      _ < 1 := hr_lt1
  let diagO : ValRing v := ⟨diagCoeffM, hdiag_lt1.le⟩
  have hcarry_lt1 : ∀ k : ℕ, k ∈ Finset.Ico 1 (p - 1) →
      v (-(-((Nat.choose p k / p : ℕ) : M) * (-1 : M) ^ (p - k)) * (z₀ ^ (p * k + (p - k)) / w₂ ^ p)) < 1 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hdeg_lt : p * k + (p - k) < d := by
      dsimp only [d]
      have hk_le : k + 1 ≤ p - 1 := by omega
      have hmul : p * k + p ≤ p * (p - 1) := by
        calc p * k + p = p * (k + 1) := by ring
          _ ≤ p * (p - 1) := Nat.mul_le_mul_left p hk_le
      have hpm1 : p * (p - 1) = p * p - p := by rw [Nat.mul_sub_left_distrib, mul_one]
      omega
    rw [Valuation.map_mul, Valuation.map_neg, Valuation.map_mul, Valuation.map_neg,
      Valuation.map_pow, Valuation.map_neg, map_one, one_pow, mul_one]
    calc v ((Nat.choose p k / p : ℕ) : M) * v (z₀ ^ (p * k + (p - k)) / w₂ ^ p)
        ≤ 1 * v r := mul_le_mul (val_natCast_le_one v _) (hz0_div_w2p _ hdeg_lt) zero_le zero_le
      _ = v r := one_mul _
      _ < 1 := hr_lt1
  let carryTermO (k : ℕ) : ValRing v :=
    if hk : k ∈ Finset.Ico 1 (p - 1) then
      ⟨-(-((Nat.choose p k / p : ℕ) : M) * (-1 : M) ^ (p - k)) * (z₀ ^ (p * k + (p - k)) / w₂ ^ p),
        (hcarry_lt1 k hk).le⟩
    else 0
  have hQ_term_lt1 : ∀ (j : Fin p) (i : ℕ), i ≤ j.1 →
      v (Q.coeff j.1 * ((Nat.choose j.1 i : ℕ) : M) * (-1 : M) ^ (j.1 - i) *
        (z₀ ^ (p * i + (j.1 - i)) / w₂ ^ p)) < 1 := by
    intro j i hij
    have hdeg_lt : p * i + (j.1 - i) < d := by
      dsimp only [d]
      have hj_le : j.1 ≤ p - 1 := by omega
      have h1 : p * i + (j.1 - i) ≤ p * j.1 := by
        have : p * j.1 = p * i + p * (j.1 - i) := by rw [← Nat.mul_add, Nat.add_sub_of_le hij]
        have : j.1 - i ≤ p * (j.1 - i) := Nat.le_mul_of_pos_left _ hp.out.pos
        omega
      have h2 : p * j.1 ≤ p * (p - 1) := Nat.mul_le_mul_left p hj_le
      have hpm1 : p * (p - 1) = p * p - p := by rw [Nat.mul_sub_left_distrib, mul_one]
      omega
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow,
      Valuation.map_neg, map_one, one_pow, mul_one]
    calc v (Q.coeff j.1) * v ((Nat.choose j.1 i : ℕ) : M) * v (z₀ ^ (p * i + (j.1 - i)) / w₂ ^ p)
        ≤ v (Q.coeff j.1) * 1 * v r :=
          mul_le_mul (mul_le_mul_of_nonneg_left (val_natCast_le_one v _) zero_le)
            (hz0_div_w2p _ hdeg_lt) zero_le zero_le
      _ = v (Q.coeff j.1) * v r := by rw [mul_one]
      _ < 1 := hQ_kill j
  let qTermO (j : Fin p) (i : ℕ) : ValRing v :=
    if hi : i ≤ j.1 then
      ⟨Q.coeff j.1 * ((Nat.choose j.1 i : ℕ) : M) * (-1 : M) ^ (j.1 - i) *
        (z₀ ^ (p * i + (j.1 - i)) / w₂ ^ p), (hQ_term_lt1 j i hi).le⟩
    else 0
  let F_low : Polynomial (ValRing v) :=
    Polynomial.C (w2ErrO - 1) +
    Polynomial.C diagO * Polynomial.X ^ p +
    (∑ k ∈ Finset.Ico 1 (p - 1), Polynomial.C (carryTermO k) * Polynomial.X ^ (p * k + (p - k))) +
    (∑ j : Fin p, ∑ i ∈ Finset.range (j.1 + 1),
      Polynomial.C (qTermO j i) * Polynomial.X ^ (p * i + (j.1 - i)))
  let F : Polynomial (ValRing v) := Polynomial.X ^ d + F_low
  have hF_low_deg : F_low.degree < (Polynomial.X ^ d : Polynomial (ValRing v)).degree := by
    rw [Polynomial.degree_X_pow]
    dsimp only [F_low]
    refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
        · exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast hd_pos)
        · refine (Polynomial.degree_mul_le _ _).trans_lt ?_
          rw [Polynomial.degree_X_pow]
          exact (add_le_of_nonpos_left Polynomial.degree_C_le).trans_lt (by exact_mod_cast hd_gt_p)
      · refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
        intro k hk
        rw [Finset.mem_Ico] at hk
        have hdeg_lt : p * k + (p - k) < d := by
          dsimp only [d]
          have hk_le : k + 1 ≤ p - 1 := by omega
          have hmul : p * k + p ≤ p * (p - 1) := by
            calc p * k + p = p * (k + 1) := by ring
              _ ≤ p * (p - 1) := Nat.mul_le_mul_left p hk_le
          have hpm1 : p * (p - 1) = p * p - p := by rw [Nat.mul_sub_left_distrib, mul_one]
          omega
        refine (Polynomial.degree_mul_le _ _).trans_lt ?_
        rw [Polynomial.degree_X_pow]
        exact (add_le_of_nonpos_left Polynomial.degree_C_le).trans_lt (by exact_mod_cast hdeg_lt)
    · refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro j _
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro i hi
      have hij : i ≤ j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hdeg_lt : p * i + (j.1 - i) < d := by
        dsimp only [d]
        have hj_le : j.1 ≤ p - 1 := by omega
        have h1 : p * i + (j.1 - i) ≤ p * j.1 := by
          have : p * j.1 = p * i + p * (j.1 - i) := by rw [← Nat.mul_add, Nat.add_sub_of_le hij]
          have : j.1 - i ≤ p * (j.1 - i) := Nat.le_mul_of_pos_left _ hp.out.pos
          omega
        have h2 : p * j.1 ≤ p * (p - 1) := Nat.mul_le_mul_left p hj_le
        have hpm1 : p * (p - 1) = p * p - p := by rw [Nat.mul_sub_left_distrib, mul_one]
        omega
      refine (Polynomial.degree_mul_le _ _).trans_lt ?_
      rw [Polynomial.degree_X_pow]
      exact (add_le_of_nonpos_left Polynomial.degree_C_le).trans_lt (by exact_mod_cast hdeg_lt)
  have hF_monic : F.Monic := (Polynomial.monic_X_pow d).add_of_left hF_low_deg
  have hF1 : v ((F.eval 1 : ValRing v) : M) < 1 := by
    have hev1 : ((F.eval 1 : ValRing v) : M) =
        (w2ErrO : M) + (diagO : M) +
          (∑ k ∈ Finset.Ico 1 (p - 1), (carryTermO k : M)) +
          (∑ j : Fin p, ∑ i ∈ Finset.range (j.1 + 1), (qTermO j i : M)) := by
      change (ValRing v).subtype ((Polynomial.evalRingHom (1 : ValRing v)) F) = _
      dsimp only [F, F_low]
      rw [map_add, map_add, map_add, map_add, map_sum, map_sum,
        map_add, map_add, map_add, map_add, map_sum, map_sum]
      have hinner : ∀ j : Fin p,
          (ValRing v).subtype ((Polynomial.evalRingHom (1 : ValRing v))
            (∑ i ∈ Finset.range (j.1 + 1),
              Polynomial.C (qTermO j i) * Polynomial.X ^ (p * i + (j.1 - i)))) =
            ∑ i ∈ Finset.range (j.1 + 1), (qTermO j i : M) := by
        intro j
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => by simp
      simp_rw [hinner]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_mul, one_pow, mul_one, map_one, map_sub,
        ValuationSubring.coe_subtype]
      ring
    rw [hev1]
    have hcarry_sum : v (∑ k ∈ Finset.Ico 1 (p - 1), (carryTermO k : M)) < 1 := by
      have hS : ∀ T : Finset ℕ, (∀ k ∈ T, k ∈ Finset.Ico 1 (p - 1)) →
          v (∑ k ∈ T, (carryTermO k : M)) < 1 := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | insert k T hk ih =>
          intro hmem
          rw [Finset.sum_insert hk]
          refine (v.map_add _ _).trans_lt (max_lt ?_ (ih fun r hr => hmem r (Finset.mem_insert_of_mem hr)))
          have hkI := hmem k (Finset.mem_insert_self k T)
          simp only [carryTermO, hkI, ↓reduceDIte]
          exact hcarry_lt1 k hkI
      exact hS _ fun _ h => h
    have hQ_sum : v (∑ j : Fin p, ∑ i ∈ Finset.range (j.1 + 1), (qTermO j i : M)) < 1 := by
      have hS1 : ∀ T : Finset (Fin p),
          v (∑ j ∈ T, ∑ i ∈ Finset.range (j.1 + 1), (qTermO j i : M)) < 1 := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | insert j T hj ih =>
          rw [Finset.sum_insert hj]
          refine (v.map_add _ _).trans_lt (max_lt ?_ ih)
          have hS2 : ∀ U : Finset ℕ, (∀ i ∈ U, i ≤ j.1) →
              v (∑ i ∈ U, (qTermO j i : M)) < 1 := by
            intro U
            induction U using Finset.induction_on with
            | empty => intro _; simp
            | insert i U hi ih2 =>
              intro hmem
              rw [Finset.sum_insert hi]
              refine (v.map_add _ _).trans_lt (max_lt ?_ (ih2 fun r hr => hmem r (Finset.mem_insert_of_mem hr)))
              have hij := hmem i (Finset.mem_insert_self i U)
              simp only [qTermO, hij, ↓reduceDIte]
              exact hQ_term_lt1 j i hij
          exact hS2 _ fun i hi => Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact hS1 Finset.univ
    exact (v.map_add _ _).trans_lt (max_lt
      ((v.map_add _ _).trans_lt (max_lt ((v.map_add _ _).trans_lt (max_lt hw2_err_lt1 hdiag_lt1)) hcarry_sum))
      hQ_sum)
  have hF'1 : v ((F.derivative.eval 1 : ValRing v) : M) = 1 := by
    have hd_eq : F.derivative =
        Polynomial.C (d : ValRing v) * Polynomial.X ^ (d - 1) +
        (Polynomial.C diagO * (Polynomial.C (p : ValRing v) * Polynomial.X ^ (p - 1)) +
        (∑ k ∈ Finset.Ico 1 (p - 1), Polynomial.C (carryTermO k) *
          (Polynomial.C ((p * k + (p - k) : ℕ) : ValRing v) * Polynomial.X ^ (p * k + (p - k) - 1))) +
        (∑ j : Fin p, ∑ i ∈ Finset.range (j.1 + 1), Polynomial.C (qTermO j i) *
          (Polynomial.C ((p * i + (j.1 - i) : ℕ) : ValRing v) * Polynomial.X ^ (p * i + (j.1 - i) - 1)))) := by
      dsimp only [F, F_low]
      rw [Polynomial.derivative_add, Polynomial.derivative_X_pow,
        Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_add,
        Polynomial.derivative_C, zero_add, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
        Polynomial.derivative_sum, Polynomial.derivative_sum]
      congr 1; congr 1
      · congr 1
        refine Finset.sum_congr rfl fun k _ => by
          rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
      · refine Finset.sum_congr rfl fun j _ => by
          rw [Polynomial.derivative_sum]
          refine Finset.sum_congr rfl fun i _ => by
            rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    have hderiv_F : ((F.derivative.eval 1 : ValRing v) : M) =
        (d : M) + ((p : M) * (diagO : M) +
          (∑ k ∈ Finset.Ico 1 (p - 1), (carryTermO k : M) * ((p * k + (p - k) : ℕ) : M)) +
          (∑ j : Fin p, ∑ i ∈ Finset.range (j.1 + 1), (qTermO j i : M) * ((p * i + (j.1 - i) : ℕ) : M))) := by
      rw [hd_eq]
      change (ValRing v).subtype ((Polynomial.evalRingHom (1 : ValRing v)) _) = _
      rw [map_add, map_add, map_add, map_add, map_add, map_add, map_sum, map_sum, map_sum, map_sum]
      have hinner : ∀ j : Fin p,
          (ValRing v).subtype ((Polynomial.evalRingHom (1 : ValRing v))
            (∑ i ∈ Finset.range (j.1 + 1),
              Polynomial.C (qTermO j i) *
                (Polynomial.C ((p * i + (j.1 - i) : ℕ) : ValRing v) *
                  Polynomial.X ^ (p * i + (j.1 - i) - 1)))) =
            ∑ i ∈ Finset.range (j.1 + 1), (qTermO j i : M) * ((p * i + (j.1 - i) : ℕ) : M) := by
        intro j
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => by simp
      simp_rw [hinner]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, map_mul, map_natCast,
        ValuationSubring.coe_subtype]
      ring
    rw [hderiv_F, hd_mod1, CharP.cast_eq_zero M p, zero_mul, zero_add]
    have hcarry'_lt1 : v (∑ k ∈ Finset.Ico 1 (p - 1), (carryTermO k : M) * ((p * k + (p - k) : ℕ) : M)) < 1 := by
      have hS : ∀ T : Finset ℕ, (∀ k ∈ T, k ∈ Finset.Ico 1 (p - 1)) →
          v (∑ k ∈ T, (carryTermO k : M) * ((p * k + (p - k) : ℕ) : M)) < 1 := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | insert k T hk ih =>
          intro hmem
          rw [Finset.sum_insert hk]
          refine (v.map_add _ _).trans_lt (max_lt ?_ (ih fun r hr => hmem r (Finset.mem_insert_of_mem hr)))
          have hkI := hmem k (Finset.mem_insert_self k T)
          rw [Valuation.map_mul]
          calc v (carryTermO k : M) * v ((p * k + (p - k) : ℕ) : M)
              ≤ v (carryTermO k : M) * 1 := mul_le_mul_of_nonneg_left (val_natCast_le_one v _) zero_le
            _ = v (carryTermO k : M) := mul_one _
            _ < 1 := by simp only [carryTermO, hkI, ↓reduceDIte]; exact hcarry_lt1 k hkI
      exact hS _ fun _ h => h
    have hQ'_lt1 : v (∑ j : Fin p, ∑ i ∈ Finset.range (j.1 + 1),
        (qTermO j i : M) * ((p * i + (j.1 - i) : ℕ) : M)) < 1 := by
      have hS1 : ∀ T : Finset (Fin p),
          v (∑ j ∈ T, ∑ i ∈ Finset.range (j.1 + 1),
            (qTermO j i : M) * ((p * i + (j.1 - i) : ℕ) : M)) < 1 := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | insert j T hj ih =>
          rw [Finset.sum_insert hj]
          refine (v.map_add _ _).trans_lt (max_lt ?_ ih)
          have hS2 : ∀ U : Finset ℕ, (∀ i ∈ U, i ≤ j.1) →
              v (∑ i ∈ U, (qTermO j i : M) * ((p * i + (j.1 - i) : ℕ) : M)) < 1 := by
            intro U
            induction U using Finset.induction_on with
            | empty => intro _; simp
            | insert i U hi ih2 =>
              intro hmem
              rw [Finset.sum_insert hi]
              refine (v.map_add _ _).trans_lt (max_lt ?_ (ih2 fun r hr => hmem r (Finset.mem_insert_of_mem hr)))
              have hij := hmem i (Finset.mem_insert_self i U)
              rw [Valuation.map_mul]
              calc v (qTermO j i : M) * v ((p * i + (j.1 - i) : ℕ) : M)
                  ≤ v (qTermO j i : M) * 1 := mul_le_mul_of_nonneg_left (val_natCast_le_one v _) zero_le
                _ = v (qTermO j i : M) := mul_one _
                _ < 1 := by simp only [qTermO, hij, ↓reduceDIte]; exact hQ_term_lt1 j i hij
          exact hS2 _ fun i hi => Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact hS1 Finset.univ
    have hrest_lt1 : v ((∑ k ∈ Finset.Ico 1 (p - 1), (carryTermO k : M) * ((p * k + (p - k) : ℕ) : M)) +
        (∑ j : Fin p, ∑ i ∈ Finset.range (j.1 + 1), (qTermO j i : M) * ((p * i + (j.1 - i) : ℕ) : M))) < 1 :=
      (v.map_add _ _).trans_lt (max_lt hcarry'_lt1 hQ'_lt1)
    rw [v.map_add_of_distinct_val (by simpa using hrest_lt1.ne'),
      max_eq_left (by simpa using hrest_lt1.le), map_one]
  obtain ⟨U, ⟨hU_root, hU_close⟩, _⟩ := hensel_lift_simple_root v F hF_monic 1 hF1 hF'1
  refine ⟨U, by simpa [mem_maxIdeal_iff] using hU_close, ?_⟩
  let x₁ : M := z₀ * U.1
  have hU0 : ((F.eval U : ValRing v) : M) = 0 := congrArg Subtype.val hU_root
  have hw2p_ne : w₂ ^ p ≠ 0 := pow_ne_zero p hw₂_ne
  have hevU : ((F.eval U : ValRing v) : M) =
      U.1 ^ d + ((w2ErrO : M) - 1) + (diagO : M) * U.1 ^ p +
        (∑ k ∈ Finset.Ico 1 (p - 1), (carryTermO k : M) * U.1 ^ (p * k + (p - k))) +
        (∑ j : Fin p, ∑ i ∈ Finset.range (j.1 + 1), (qTermO j i : M) * U.1 ^ (p * i + (j.1 - i))) := by
    change (ValRing v).subtype ((Polynomial.evalRingHom U) F) = _
    dsimp only [F, F_low]
    rw [map_add, map_add, map_add, map_add, map_sum, map_sum,
      map_add, map_add, map_add, map_add, map_sum, map_sum]
    have hinner : ∀ j : Fin p,
        (ValRing v).subtype ((Polynomial.evalRingHom U)
          (∑ i ∈ Finset.range (j.1 + 1),
            Polynomial.C (qTermO j i) * Polynomial.X ^ (p * i + (j.1 - i)))) =
          ∑ i ∈ Finset.range (j.1 + 1), (qTermO j i : M) * U.1 ^ (p * i + (j.1 - i)) := by
      intro j
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => by simp
    simp_rw [hinner]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C,
      map_pow, map_mul, map_sub, map_one, ValuationSubring.coe_subtype]
    ring
  have hp1 : w₂ ^ p * ((w2ErrO : M) - 1) = -(w₂ ^ p - w₂) := by
    dsimp only [w2ErrO]
    rw [mul_sub, mul_div_cancel₀ _ hw2p_ne, mul_one]; ring
  have hp2_eq : w₂ ^ p * ((diagO : M) * U.1 ^ p) = wittS1Field p x₁ (-x₁) := by
    dsimp only [diagO, diagCoeffM, wittS1Field, x₁]
    have h1 : w₂ ^ p * ((∑ k ∈ Finset.Ico 1 p, -((Nat.choose p k / p : ℕ) : M) * (-1 : M) ^ (p - k)) *
        (z₀ ^ p / w₂ ^ p) * U.1 ^ p) =
        (∑ k ∈ Finset.Ico 1 p, -((Nat.choose p k / p : ℕ) : M) * (-1 : M) ^ (p - k)) * (z₀ * U.1) ^ p := by
      rw [mul_pow]; field_simp [hw2p_ne]
    rw [h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have hsplit : (z₀ * U.1) ^ p = (z₀ * U.1) ^ k * (z₀ * U.1) ^ (p - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk.2.le]
    rw [hsplit, show -(z₀ * U.1) = (-1 : M) * (z₀ * U.1) by ring, mul_pow]
    ring
  have hp3_eq : w₂ ^ p * U.1 ^ d +
        ∑ k ∈ Finset.Ico 1 (p - 1), w₂ ^ p * ((carryTermO k : M) * U.1 ^ (p * k + (p - k))) =
      -wittS1Field p (x₁ ^ p) (-x₁) := by
    dsimp only [wittS1Field, x₁]
    have hlast_mem : p - 1 ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    rw [← Finset.add_sum_erase _ _ hlast_mem, neg_add]
    have herase : (Finset.Ico 1 p).erase (p - 1) = Finset.Ico 1 (p - 1) := by
      ext k; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
    rw [herase]
    congr 1
    · have hchoose : Nat.choose p (p - 1) / p = 1 := by
        rw [← Nat.choose_symm (by omega : p - 1 ≤ p), Nat.sub_sub_self hp.out.one_le,
          Nat.choose_one_right, Nat.div_self hp.out.pos]
      have hsub1 : p - (p - 1) = 1 := by omega
      have hpm1 : p * p - p = p * (p - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
      rw [hchoose, Nat.cast_one, hsub1, pow_one, ← pow_mul, mul_pow]
      have hdeg_d : p * (p - 1) + 1 = d := by dsimp only [d]; omega
      rw [← hneg_z0_d, hpm1, ← hdeg_d, pow_add, pow_one, pow_add, pow_one]
      ring
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [carryTermO, hk, ↓reduceDIte]
      have hcan : w₂ ^ p * (-(-((Nat.choose p k / p : ℕ) : M) * (-1 : M) ^ (p - k)) *
          (z₀ ^ (p * k + (p - k)) / w₂ ^ p) * U.1 ^ (p * k + (p - k))) =
          -(-((Nat.choose p k / p : ℕ) : M) * (-1 : M) ^ (p - k) * (z₀ * U.1) ^ (p * k + (p - k))) := by
        rw [mul_pow]; field_simp [hw2p_ne]
      rw [hcan, show -(z₀ * U.1) = (-1 : M) * (z₀ * U.1) by ring, mul_pow, ← pow_mul, pow_add]
      ring
  have hp4_eq : ∑ j : Fin p, w₂ ^ p *
        (∑ i ∈ Finset.range (j.1 + 1), (qTermO j i : M) * U.1 ^ (p * i + (j.1 - i))) =
      Q.eval (x₁ ^ p - x₁) := by
    have hQ_lt : Q.natDegree < p := by omega
    rw [Polynomial.eval_eq_sum_range' hQ_lt, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, sub_eq_add_neg, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : i ≤ j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [qTermO, hij, ↓reduceDIte]
    have hcan : w₂ ^ p * (Q.coeff j.1 * ((Nat.choose j.1 i : ℕ) : M) * (-1 : M) ^ (j.1 - i) *
        (z₀ ^ (p * i + (j.1 - i)) / w₂ ^ p) * U.1 ^ (p * i + (j.1 - i))) =
        Q.coeff j.1 * ((Nat.choose j.1 i : ℕ) : M) * (-1 : M) ^ (j.1 - i) *
          (z₀ * U.1) ^ (p * i + (j.1 - i)) := by
      rw [mul_pow]; field_simp [hw2p_ne]
    rw [hcan, show x₁ = z₀ * U.1 from rfl, show -(z₀ * U.1) = (-1 : M) * (z₀ * U.1) by ring,
      mul_pow, ← pow_mul, pow_add]
    ring
  have hcalc : w₂ ^ p * ((F.eval U : ValRing v) : M) =
      Q.eval (x₁ ^ p - x₁) + wittS1Field p x₁ (-x₁) - wittS1Field p (x₁ ^ p) (-x₁) - (w₂ ^ p - w₂) := by
    rw [hevU, mul_add, mul_add, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, hp1, hp2_eq, hp4_eq]
    linear_combination hp3_eq
  rw [hU0, mul_zero] at hcalc
  linear_combination hcalc

/-- Stage 2 helper for `asw_W2_superelliptic_curve_universal_solvable`:
given `U ∈ ValRing v` with `v (U - 1) < 1` and `P₀.leadingCoeff * lead^m = z₀^p`, Hensel-lift
`Y ∈ ValRing v` solving `P₀.eval (lead * Y) = (z₀ * U)^p - z₀ * U`. -/
private lemma asw_W2_stage2_lift_Y
    (v : Valuation M ΓM) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP M p]
    (P₀ : Polynomial M) (hdeg_pos : 1 ≤ P₀.natDegree) (hndvd : ¬ p ∣ P₀.natDegree)
    {r lead z₀ : M} (hr_lt1 : v r < 1) (hlead_ne : lead ≠ 0) (hz₀_ne : z₀ ≠ 0)
    (hA_lead_m : P₀.leadingCoeff * lead ^ P₀.natDegree = z₀ ^ p)
    (hv_lead_inv : v lead⁻¹ ≤ v r) (hv_z0_inv : v z₀⁻¹ ≤ v r)
    (hP0_kill : ∀ j : Fin P₀.natDegree, v (P₀.coeff j.1 / P₀.leadingCoeff) * v r < 1)
    (U : ValRing v) (hU_sub1 : v (U.1 - 1) < 1) :
    ∃ y : M, (z₀ * U.1) ^ p - z₀ * U.1 = P₀.eval y := by
  classical
  let m : ℕ := P₀.natDegree
  have hP₀_ne : P₀ ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg_pos; omega
  let A : M := P₀.leadingCoeff
  have hA : A ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP₀_ne
  have hv_lead_lt1 : v lead⁻¹ < 1 := hv_lead_inv.trans_lt hr_lt1
  have hv_z0_lt1 : v z₀⁻¹ < 1 := hv_z0_inv.trans_lt hr_lt1
  let x₁ : M := z₀ * U.1
  have hUp_sub1 : v (U.1 ^ p - 1) < 1 := by
    have hsp : U.1 ^ p - 1 = (U.1 - 1) ^ p := by rw [sub_pow_char, one_pow]
    rw [hsp, Valuation.map_pow]
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
    rw [ht, pow_succ']
    calc v (U.1 - 1) * v (U.1 - 1) ^ t ≤ v (U.1 - 1) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one' hU_sub1.le t) zero_le
      _ = v (U.1 - 1) := mul_one _
      _ < 1 := hU_sub1
  have hP0_term_lt1 : ∀ j : Fin m, v (P₀.coeff j.1 * lead ^ j.1 / (A * lead ^ m)) < 1 := by
    intro j
    have heq : P₀.coeff j.1 * lead ^ j.1 / (A * lead ^ m) = (P₀.coeff j.1 / A) * (lead⁻¹) ^ (m - j.1) := by
      have hsplit : lead ^ m = lead ^ j.1 * lead ^ (m - j.1) := by
        rw [← pow_add, Nat.add_sub_of_le j.2.le]
      rw [hsplit, inv_pow]
      field_simp [hA, pow_ne_zero j.1 hlead_ne, pow_ne_zero (m - j.1) hlead_ne]
    rw [heq, Valuation.map_mul, Valuation.map_pow]
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m - j.1 ≠ 0)
    rw [ht, pow_succ']
    calc v (P₀.coeff j.1 / A) * (v lead⁻¹ * v lead⁻¹ ^ t)
        ≤ v (P₀.coeff j.1 / A) * (v r * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hv_lead_inv (pow_le_one' hv_lead_lt1.le t) zero_le zero_le) zero_le
      _ = v (P₀.coeff j.1 / A) * v r := by rw [mul_one]
      _ < 1 := hP0_kill j
  have hx1_err_lt1 : v ((x₁ ^ p - x₁) / z₀ ^ p - 1) < 1 := by
    have heq : (x₁ ^ p - x₁) / z₀ ^ p - 1 = (U.1 ^ p - 1) - U.1 * (z₀⁻¹) ^ (p - 1) := by
      dsimp only [x₁]
      rw [mul_pow, inv_pow]
      have hsplit : z₀ ^ p = z₀ * z₀ ^ (p - 1) := by rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le]
      field_simp [pow_ne_zero p hz₀_ne, pow_ne_zero (p - 1) hz₀_ne]
      rw [hsplit]; ring
    rw [heq]
    have h2 : v (U.1 * (z₀⁻¹) ^ (p - 1)) < 1 := by
      rw [Valuation.map_mul, Valuation.map_pow]
      obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by have := hp.out.two_le; omega : p - 1 ≠ 0)
      rw [ht, pow_succ']
      calc v U.1 * (v z₀⁻¹ * v z₀⁻¹ ^ t) ≤ 1 * (v z₀⁻¹ * 1) :=
            mul_le_mul U.2 (mul_le_mul_of_nonneg_left (pow_le_one' hv_z0_lt1.le t) zero_le) zero_le zero_le
        _ = v z₀⁻¹ := by rw [mul_one, one_mul]
        _ < 1 := hv_z0_lt1
    exact (v.map_sub _ _).trans_lt (max_lt hUp_sub1 h2)
  let cO : Fin m → ValRing v := fun j =>
    ⟨P₀.coeff j.1 * lead ^ j.1 / (A * lead ^ m), (hP0_term_lt1 j).le⟩
  let x1ErrO : ValRing v := ⟨(x₁ ^ p - x₁) / z₀ ^ p - 1, hx1_err_lt1.le⟩
  let g : Polynomial (ValRing v) :=
    Polynomial.X ^ m +
      ((∑ j : Fin m, Polynomial.C (cO j) * Polynomial.X ^ (j : ℕ)) -
        Polynomial.C (1 + x1ErrO))
  have hg_monic : g.Monic := by
    apply (Polynomial.monic_X_pow m).add_of_left
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro j _
      have hle : (Polynomial.C (cO j) * Polynomial.X ^ (j : ℕ)).degree ≤ ((j.1 : ℕ) : WithBot ℕ) := by
        refine (Polynomial.degree_mul_le _ _).trans ?_
        rw [Polynomial.degree_X_pow]
        exact add_le_of_nonpos_left Polynomial.degree_C_le
      exact hle.trans_lt (by exact_mod_cast j.2)
    · exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast hdeg_pos)
  have hg1 : v ((g.eval 1 : ValRing v) : M) < 1 := by
    have hev : ((g.eval 1 : ValRing v) : M) = (∑ j : Fin m, (cO j : M)) - (x1ErrO : M) := by
      change (ValRing v).subtype ((Polynomial.evalRingHom (1 : ValRing v)) g) = _
      dsimp only [g]
      rw [map_add, map_sub, map_sum, map_add, map_sub, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_mul, one_pow, mul_one, map_one, map_add,
        ValuationSubring.coe_subtype]
      ring
    rw [hev]
    have hsum_lt1 : ∀ T : Finset (Fin m), v (∑ j ∈ T, (cO j : M)) < 1 := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert j T hj ih =>
        rw [Finset.sum_insert hj]
        exact (v.map_add _ _).trans_lt (max_lt (hP0_term_lt1 j) ih)
    exact (v.map_sub _ _).trans_lt (max_lt (hsum_lt1 Finset.univ) hx1_err_lt1)
  have hg'1 : v ((g.derivative.eval 1 : ValRing v) : M) = 1 := by
    have hderiv : g.derivative =
        Polynomial.C (m : ValRing v) * Polynomial.X ^ (m - 1) +
          ∑ j : Fin m, Polynomial.C (cO j) * (Polynomial.C (j.1 : ValRing v) * Polynomial.X ^ (j.1 - 1)) := by
      dsimp only [g]
      rw [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
        Polynomial.derivative_C, sub_zero, Polynomial.derivative_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    have hev' : ((g.derivative.eval 1 : ValRing v) : M) =
        (m : M) + ∑ j : Fin m, (cO j : M) * (j.1 : M) := by
      rw [hderiv]
      change (ValRing v).subtype ((Polynomial.evalRingHom (1 : ValRing v)) _) = _
      rw [map_add, map_sum, map_add, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, map_mul, map_natCast,
        ValuationSubring.coe_subtype]
    rw [hev']
    have hsum_lt1 : v (∑ j : Fin m, (cO j : M) * (j.1 : M)) < 1 := by
      have hS : ∀ T : Finset (Fin m), v (∑ j ∈ T, (cO j : M) * (j.1 : M)) < 1 := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | insert j T hj ih =>
          rw [Finset.sum_insert hj]
          refine (v.map_add _ _).trans_lt (max_lt ?_ ih)
          rw [Valuation.map_mul]
          calc v (cO j : M) * v (j.1 : M) ≤ v (cO j : M) * 1 :=
                mul_le_mul_of_nonneg_left (val_natCast_le_one v j.1) zero_le
            _ = v (cO j : M) := mul_one _
            _ < 1 := hP0_term_lt1 j
      exact hS Finset.univ
    have hvm : v (m : M) = 1 := val_natCast_eq_one_of_not_dvd v p hndvd
    rw [v.map_add_of_distinct_val (hsum_lt1.trans_eq hvm.symm).ne',
      max_eq_left (hsum_lt1.trans_eq hvm.symm).le, hvm]
  obtain ⟨Y, ⟨hY_root, _⟩, _⟩ := hensel_lift_simple_root v g hg_monic 1 hg1 hg'1
  refine ⟨lead * Y.1, ?_⟩
  have hY0 : ((g.eval Y : ValRing v) : M) = 0 := congrArg Subtype.val hY_root
  have hzp_ne : z₀ ^ p ≠ 0 := pow_ne_zero p hz₀_ne
  have hcalc : z₀ ^ p * ((g.eval Y : ValRing v) : M) = P₀.eval (lead * Y.1) - (x₁ ^ p - x₁) := by
    have hevY : ((g.eval Y : ValRing v) : M) =
        Y.1 ^ m + (∑ j : Fin m, (cO j : M) * Y.1 ^ (j : ℕ)) - (1 + (x1ErrO : M)) := by
      change (ValRing v).subtype ((Polynomial.evalRingHom Y) g) = _
      dsimp only [g]
      rw [map_add, map_sub, map_sum, map_add, map_sub, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C,
        map_pow, map_mul, map_add, map_one, ValuationSubring.coe_subtype]
      ring
    rw [hevY, mul_sub, mul_add, Finset.mul_sum]
    have hsumP : P₀.eval (lead * Y.1) =
        A * lead ^ m * Y.1 ^ m + ∑ j : Fin m, P₀.coeff j.1 * (lead * Y.1) ^ (j : ℕ) := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, mul_pow, ← mul_assoc]
      have hleadP : P₀.coeff m = A := rfl
      rw [hleadP, Fin.sum_univ_eq_sum_range (fun j => P₀.coeff j * (lead * Y.1) ^ j) m]
      ring
    have hterm_j : ∀ j : Fin m,
        z₀ ^ p * ((cO j : M) * Y.1 ^ (j : ℕ)) = P₀.coeff j.1 * (lead * Y.1) ^ (j : ℕ) := by
      intro j
      dsimp only [cO]
      rw [← hA_lead_m]
      have hne : A * lead ^ m ≠ 0 := mul_ne_zero hA (pow_ne_zero m hlead_ne)
      rw [mul_pow]
      change A * lead ^ m * (P₀.coeff j.1 * lead ^ j.1 / (A * lead ^ m) * Y.1 ^ j.1) = _
      field_simp [hne]
    have hsum_eq : ∑ j : Fin m, z₀ ^ p * ((cO j : M) * Y.1 ^ (j : ℕ)) =
        ∑ j : Fin m, P₀.coeff j.1 * (lead * Y.1) ^ (j : ℕ) :=
      Finset.sum_congr rfl fun j _ => hterm_j j
    have h1x : z₀ ^ p * (1 + (x1ErrO : M)) = x₁ ^ p - x₁ := by
      dsimp only [x1ErrO]
      have : (1 : M) + ((x₁ ^ p - x₁) / z₀ ^ p - 1) = (x₁ ^ p - x₁) / z₀ ^ p := by ring
      rw [this, mul_div_cancel₀ _ hzp_ne]
    rw [hsum_eq, h1x, hsumP, ← hA_lead_m]
  rw [hY0, mul_zero] at hcalc
  exact (sub_eq_zero.mp hcalc.symm).symm

/-- **Headline Target 3A.1 Theorem — Length-2 Artin–Schreier–Witt (`W_2`) Superelliptic Curves
(All Primes `p ≥ 2`, All Nontrivial Char-`p` Henselian Valued Fields):**
For EVERY prime `p ≥ 2`, EVERY nontrivial char-`p` Henselian valued field `(M, v)` (zero discreteness
or residue-field hypotheses), EVERY polynomial `P₀ : Polynomial M` with `m = P₀.natDegree ≥ 1` and
`¬ p ∣ m`, and EVERY coupling polynomial `Q : Polynomial M` with `Q.natDegree ≤ p - 1` (covering
ALL constant second coordinates `C` as well as degree-`(p-1)` couplings `Q(P₀(y))`!):
$$\exists x_1, x_2, y \in M,\quad \wp_2(x_1, x_2) = \bigl(P_0(y),\; Q(P_0(y))\bigr)!$$ -/
theorem asw_W2_superelliptic_curve_universal_solvable
    (v : Valuation M ΓM) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP M p]
    {π₀ : M} (hπ₀0 : v π₀ ≠ 0) (hπ₀1 : v π₀ < 1)
    (P₀ Q : Polynomial M) (hdeg_pos : 1 ≤ P₀.natDegree) (hndvd : ¬ p ∣ P₀.natDegree)
    (hQ_deg : Q.natDegree ≤ p - 1) :
    ∃ x₁ x₂ y : M, w2WpField p (x₁, x₂) = (P₀.eval y, Q.eval (P₀.eval y)) := by
  classical
  let m : ℕ := P₀.natDegree
  let d : ℕ := p * p - p + 1
  have hp2 : 2 ≤ p := hp.out.two_le
  have hP₀_ne : P₀ ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg_pos; omega
  let A : M := P₀.leadingCoeff
  have hA : A ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP₀_ne
  have hnegA : -A ≠ 0 := neg_ne_zero.mpr hA
  have hcop : Nat.Coprime (p ^ 2) m :=
    (hp.out.coprime_iff_not_dvd.mpr hndvd).pow_left 2
  obtain ⟨u, b, _, hbez⟩ := bezout_mul_add_one (Nat.one_le_pow 2 p hp.out.pos) hdeg_pos hcop
  let ι := Sum (Fin m) (Fin p)
  let f : ι → M := Sum.elim (fun j => P₀.coeff j.1 / A) (fun j => Q.coeff j.1)
  obtain ⟨r, hr_ne, hr_lt1, hr_leA, hr_kill⟩ :=
    exists_uniform_small_elem v hπ₀0 hπ₀1 hA (Finset.univ : Finset ι) f
  have hr_le_negA : v r ≤ v (-A) := by rwa [Valuation.map_neg]
  let s : M := r ^ (u + b + 2)
  have hs_ne : s ≠ 0 := pow_ne_zero _ hr_ne
  let lead : M := (-A) ^ u * (s ^ (p ^ 2))⁻¹
  let w₀ : M := (-A) ^ b * (s ^ m)⁻¹
  let z₀ : M := -(w₀ ^ p)
  let w₂ : M := w₀ ^ d
  have hlead_ne : lead ≠ 0 := mul_ne_zero (pow_ne_zero u hnegA) (inv_ne_zero (pow_ne_zero _ hs_ne))
  have hw₀_ne : w₀ ≠ 0 := mul_ne_zero (pow_ne_zero b hnegA) (inv_ne_zero (pow_ne_zero _ hs_ne))
  have hz₀_ne : z₀ ≠ 0 := neg_ne_zero.mpr (pow_ne_zero p hw₀_ne)
  have hw₂_ne : w₂ ≠ 0 := pow_ne_zero d hw₀_ne
  have hneg1_char2 : p = 2 → (-1 : M) = 1 := by
    intro hp_eq
    have h2 : ((2 : ℕ) : M) = 0 := hp_eq ▸ CharP.cast_eq_zero M p
    have h11 : (1 : M) + 1 = 0 := by simpa [Nat.cast_ofNat, one_add_one_eq_two] using h2
    exact eq_of_sub_eq_zero (by linear_combination -h11)
  have hneg1_pow_p : (-1 : M) ^ p = -1 := by
    rcases hp.out.eq_two_or_odd with hp_eq | hodd
    · rw [hneg1_char2 hp_eq, one_pow]
    · exact Odd.neg_one_pow (Nat.odd_iff.mpr hodd)
  have hA_lead_m : A * lead ^ m = z₀ ^ p := by
    have hneg_pow : (-A) * lead ^ m = w₀ ^ (p ^ 2) := by
      dsimp only [lead, w₀]
      rw [mul_pow, mul_pow, inv_pow, inv_pow, ← pow_mul (-A) u m, ← pow_mul (-A) b (p ^ 2),
        ← pow_mul s (p ^ 2) m, ← pow_mul s m (p ^ 2), ← mul_assoc, ← pow_succ']
      have hbez' : u * m + 1 = b * p ^ 2 := by
        have : u * m + 1 = p ^ 2 * b := hbez
        linarith
      rw [hbez', mul_comm (p ^ 2) m]
    have hz₀_pow : z₀ ^ p = -(w₀ ^ (p ^ 2)) := by
      dsimp only [z₀]
      rw [show -(w₀ ^ p) = (-1 : M) * w₀ ^ p by ring, mul_pow, hneg1_pow_p, ← pow_mul, ← sq]
      ring
    rw [hz₀_pow, ← hneg_pow]; ring
  have hneg_z0_d : -(z₀ ^ d) = w₂ ^ p := by
    have hneg1_pow_d : (-1 : M) ^ d = -1 := by
      rcases hp.out.eq_two_or_odd with hp_eq | hodd
      · rw [hneg1_char2 hp_eq, one_pow]
      · have hd_odd : Odd d := by
          have h1 : d = p * (p - 1) + 1 := by
            dsimp only [d]; have := Nat.mul_sub_left_distrib p p 1; omega
          rw [h1]
          obtain ⟨k, hk⟩ := Nat.odd_iff.mpr hodd
          exact ⟨p * k, by rw [show p - 1 = 2 * k by omega]; ring⟩
        exact hd_odd.neg_one_pow
    dsimp only [z₀, w₂]
    rw [show -(w₀ ^ p) = (-1 : M) * w₀ ^ p by ring, mul_pow, hneg1_pow_d, ← pow_mul, ← pow_mul,
      mul_comm p d]
    ring
  have hv_lead_inv : v lead⁻¹ ≤ v r := by
    dsimp only [lead, s]
    rw [mul_inv, inv_inv, Valuation.map_mul, map_inv₀, Valuation.map_pow, Valuation.map_pow,
      Valuation.map_pow, ← pow_mul]
    have hexp : (u + b + 2) * p ^ 2 = u + 1 + ((u + b + 2) * p ^ 2 - (u + 1)) := by
      have hp2sq : 4 ≤ p ^ 2 := by nlinarith
      have hge : u + 1 ≤ (u + b + 2) * p ^ 2 := by nlinarith
      omega
    rw [hexp, pow_add, pow_add, pow_one]
    have h1 : (v (-A) ^ u)⁻¹ * v r ^ u ≤ 1 := by
      rw [← inv_mul_cancel₀ (pow_ne_zero u ((Valuation.ne_zero_iff v).mpr hnegA))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left' hr_le_negA u) zero_le
    have hrearr : (v (-A) ^ u)⁻¹ * (v r ^ u * v r * v r ^ ((u + b + 2) * p ^ 2 - (u + 1))) =
        ((v (-A) ^ u)⁻¹ * v r ^ u) * v r ^ ((u + b + 2) * p ^ 2 - (u + 1)) * v r := by
      simp only [mul_assoc, mul_left_comm, mul_comm]
    calc (v (-A) ^ u)⁻¹ * (v r ^ u * v r * v r ^ ((u + b + 2) * p ^ 2 - (u + 1)))
        = ((v (-A) ^ u)⁻¹ * v r ^ u) * v r ^ ((u + b + 2) * p ^ 2 - (u + 1)) * v r := hrearr
      _ ≤ 1 * 1 * v r :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 (pow_le_one' hr_lt1.le _) zero_le zero_le) zero_le
      _ = v r := by rw [one_mul, one_mul]
  have hv_w0_inv : v w₀⁻¹ ≤ v r := by
    dsimp only [w₀, s]
    rw [mul_inv, inv_inv, Valuation.map_mul, map_inv₀, Valuation.map_pow, Valuation.map_pow,
      Valuation.map_pow, ← pow_mul]
    have hexp : (u + b + 2) * m = b + 1 + ((u + b + 2) * m - (b + 1)) := by
      have hge : b + 1 ≤ (u + b + 2) * m := by nlinarith
      omega
    rw [hexp, pow_add, pow_add, pow_one]
    have h1 : (v (-A) ^ b)⁻¹ * v r ^ b ≤ 1 := by
      rw [← inv_mul_cancel₀ (pow_ne_zero b ((Valuation.ne_zero_iff v).mpr hnegA))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left' hr_le_negA b) zero_le
    calc (v (-A) ^ b)⁻¹ * (v r ^ b * v r * v r ^ ((u + b + 2) * m - (b + 1)))
        = ((v (-A) ^ b)⁻¹ * v r ^ b) * v r ^ ((u + b + 2) * m - (b + 1)) * v r := by ac_rfl
      _ ≤ 1 * 1 * v r :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 (pow_le_one' hr_lt1.le _) zero_le zero_le) zero_le
      _ = v r := by rw [one_mul, one_mul]
  have hv_z0_inv : v z₀⁻¹ ≤ v r := by
    dsimp only [z₀]
    rw [inv_neg, Valuation.map_neg, ← inv_pow, Valuation.map_pow]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
    rw [hk, pow_succ']
    calc v w₀⁻¹ * v w₀⁻¹ ^ k ≤ v r * 1 :=
          mul_le_mul hv_w0_inv (pow_le_one' (hv_w0_inv.trans_lt hr_lt1).le k) zero_le zero_le
      _ = v r := mul_one _
  have hv_w2_inv : v w₂⁻¹ ≤ v r := by
    dsimp only [w₂]
    rw [← inv_pow, Valuation.map_pow]
    have hd_ne : d ≠ 0 := by dsimp only [d]; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hd_ne
    rw [hk, pow_succ']
    calc v w₀⁻¹ * v w₀⁻¹ ^ k ≤ v r * 1 :=
          mul_le_mul hv_w0_inv (pow_le_one' (hv_w0_inv.trans_lt hr_lt1).le k) zero_le zero_le
      _ = v r := mul_one _
  obtain ⟨U, hU_sub1, hcoord2⟩ :=
    asw_W2_stage1_lift_U v p Q hQ_deg hr_lt1 hz₀_ne hw₂_ne hneg_z0_d hv_z0_inv hv_w2_inv
      (fun j => hr_kill (Sum.inr j) (Finset.mem_univ _))
  obtain ⟨y, hcoord1⟩ :=
    asw_W2_stage2_lift_Y v p P₀ hdeg_pos hndvd hr_lt1 hlead_ne hz₀_ne hA_lead_m
      hv_lead_inv hv_z0_inv (fun j => hr_kill (Sum.inl j) (Finset.mem_univ _)) U hU_sub1
  refine ⟨z₀ * U.1, w₂, y, ?_⟩
  unfold w2WpField
  ext
  · exact hcoord1
  · rw [hcoord2, hcoord1]

/-- **Corollary — Constant Second-Coordinate `W_2` Superelliptic Curves:**
For every prime `p ≥ 2`, nontrivial char-`p` Henselian field `(M, v)`, polynomial `P₀` with
`1 ≤ P₀.natDegree` and `¬ p ∣ P₀.natDegree`, and arbitrary constant `C : M`:
`∃ x₁ x₂ y : M, w2WpField p (x₁, x₂) = (P₀.eval y, C)`. -/
theorem asw_W2_const_second_coord_curve_solvable
    (v : Valuation M ΓM) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP M p]
    {π₀ : M} (hπ₀0 : v π₀ ≠ 0) (hπ₀1 : v π₀ < 1)
    (P₀ : Polynomial M) (hdeg_pos : 1 ≤ P₀.natDegree) (hndvd : ¬ p ∣ P₀.natDegree) (C : M) :
    ∃ x₁ x₂ y : M, w2WpField p (x₁, x₂) = (P₀.eval y, C) := by
  have hQ : (Polynomial.C C).natDegree ≤ p - 1 := by simp
  obtain ⟨x₁, x₂, y, hxy⟩ :=
    asw_W2_superelliptic_curve_universal_solvable v p hπ₀0 hπ₀1 P₀ (Polynomial.C C)
      hdeg_pos hndvd hQ
  rw [Polynomial.eval_C] at hxy
  exact ⟨x₁, x₂, y, hxy⟩

/-! ### General Kummer / Hyperelliptic Curves `x₁^n = P(x₂)` (Including `p ∣ deg P`!) -/

/-- **General Kummer / Hyperelliptic Curve Universal Solvability (`x₁^n = P(x₂)`):**
Over **EVERY** nontrivial char-`p` Henselian valued field `(M, v)`, for EVERY `n ≥ 2` with
`¬ p ∣ n` and EVERY polynomial `P : Polynomial M` with `1 ≤ P.natDegree` and `Nat.Coprime n P.natDegree`
(notably **INCLUDING `p ∣ P.natDegree`**, e.g. char-3 elliptic curves `x₁^2 = A x₂^3 + ...`!):
$$\exists x_1, x_2 \in M,\quad x_1^n = P(x_2)!$$ -/
theorem kummer_hyperelliptic_curve_universal_solvable
    (v : Valuation M ΓM) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP M p]
    {π₀ : M} (hπ₀0 : v π₀ ≠ 0) (hπ₀1 : v π₀ < 1)
    {n : ℕ} (hn2 : 2 ≤ n) (hn_ndvd : ¬ p ∣ n)
    (P : Polynomial M) (hdeg_pos : 1 ≤ P.natDegree) (hcop : Nat.Coprime n P.natDegree) :
    ∃ x₁ x₂ : M, x₁ ^ n = P.eval x₂ := by
  classical
  let m : ℕ := P.natDegree
  have hP_ne : P ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg_pos; omega
  let A : M := P.leadingCoeff
  have hA : A ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  obtain ⟨u, b, _, hbez⟩ := bezout_mul_add_one (by omega : 1 ≤ n) hdeg_pos hcop
  obtain ⟨r, hr_ne, hr_lt1, hr_leA, hr_kill⟩ :=
    exists_uniform_small_elem v hπ₀0 hπ₀1 hA (Finset.univ : Finset (Fin m)) (fun j => P.coeff j.1 / A)
  let s : M := r ^ (u + b + 2)
  have hs_ne : s ≠ 0 := pow_ne_zero _ hr_ne
  let x₂ : M := A ^ u * (s ^ n)⁻¹
  let z₀ : M := A ^ b * (s ^ m)⁻¹
  have hx₂_ne : x₂ ≠ 0 := mul_ne_zero (pow_ne_zero u hA) (inv_ne_zero (pow_ne_zero n hs_ne))
  have hz₀_ne : z₀ ≠ 0 := mul_ne_zero (pow_ne_zero b hA) (inv_ne_zero (pow_ne_zero m hs_ne))
  have hA_x2_m : A * x₂ ^ m = z₀ ^ n := by
    dsimp only [x₂, z₀]
    rw [mul_pow, mul_pow, inv_pow, inv_pow, ← pow_mul A u m, ← pow_mul A b n,
      ← pow_mul s n m, ← pow_mul s m n, ← mul_assoc, ← pow_succ']
    have hbez' : u * m + 1 = b * n := by
      have : u * m + 1 = n * b := hbez
      linarith
    rw [hbez', mul_comm n m]
  have hv_x2_inv : v x₂⁻¹ ≤ v r := by
    dsimp only [x₂, s]
    rw [mul_inv, inv_inv, Valuation.map_mul, map_inv₀, Valuation.map_pow, Valuation.map_pow,
      Valuation.map_pow, ← pow_mul]
    have hexp : (u + b + 2) * n = u + 1 + ((u + b + 2) * n - (u + 1)) := by
      have hge : u + 1 ≤ (u + b + 2) * n := by nlinarith
      omega
    rw [hexp, pow_add, pow_add, pow_one]
    have h1 : (v A ^ u)⁻¹ * v r ^ u ≤ 1 := by
      rw [← inv_mul_cancel₀ (pow_ne_zero u ((Valuation.ne_zero_iff v).mpr hA))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left' hr_leA u) zero_le
    calc (v A ^ u)⁻¹ * (v r ^ u * v r * v r ^ ((u + b + 2) * n - (u + 1)))
        = ((v A ^ u)⁻¹ * v r ^ u) * v r ^ ((u + b + 2) * n - (u + 1)) * v r := by ac_rfl
      _ ≤ 1 * 1 * v r :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 (pow_le_one' hr_lt1.le _) zero_le zero_le) zero_le
      _ = v r := by rw [one_mul, one_mul]
  have hv_x2_lt1 : v x₂⁻¹ < 1 := hv_x2_inv.trans_lt hr_lt1
  have hratio_close : v (P.eval x₂ / z₀ ^ n - 1) < 1 := by
    have hsumP : P.eval x₂ = A * x₂ ^ m + ∑ j : Fin m, P.coeff j.1 * x₂ ^ (j : ℕ) := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
      have hleadP : P.coeff m = A := rfl
      rw [hleadP, Fin.sum_univ_eq_sum_range (fun j => P.coeff j * x₂ ^ j) m, add_comm]
    have hsp : P.eval x₂ / z₀ ^ n - 1 = ∑ j : Fin m, (P.coeff j.1 / A) * (x₂⁻¹) ^ (m - j.1) := by
      rw [hsumP, ← hA_x2_m, add_div, div_self (mul_ne_zero hA (pow_ne_zero m hx₂_ne)),
        add_sub_cancel_left, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsplit : x₂ ^ m = x₂ ^ j.1 * x₂ ^ (m - j.1) := by
        rw [← pow_add, Nat.add_sub_of_le j.2.le]
      rw [hsplit, inv_pow]
      field_simp [hA, pow_ne_zero j.1 hx₂_ne, pow_ne_zero (m - j.1) hx₂_ne]
    rw [hsp]
    have hS : ∀ T : Finset (Fin m), v (∑ j ∈ T, (P.coeff j.1 / A) * (x₂⁻¹) ^ (m - j.1)) < 1 := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert j T hj ih =>
        rw [Finset.sum_insert hj]
        refine (v.map_add _ _).trans_lt (max_lt ?_ ih)
        rw [Valuation.map_mul, Valuation.map_pow]
        obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m - j.1 ≠ 0)
        rw [ht, pow_succ']
        calc v (P.coeff j.1 / A) * (v x₂⁻¹ * v x₂⁻¹ ^ t)
            ≤ v (P.coeff j.1 / A) * (v r * 1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hv_x2_inv (pow_le_one' hv_x2_lt1.le t) zero_le zero_le) zero_le
          _ = v (P.coeff j.1 / A) * v r := by rw [mul_one]
          _ < 1 := hr_kill j (Finset.mem_univ j)
    exact hS Finset.univ
  have hratio_le1 : v (P.eval x₂ / z₀ ^ n) ≤ 1 := by
    have h1 : P.eval x₂ / z₀ ^ n = 1 + (P.eval x₂ / z₀ ^ n - 1) := by ring
    rw [h1]; exact (v.map_add _ _).trans (max_le (by simp) hratio_close.le)
  let ratioO : ValRing v := ⟨P.eval x₂ / z₀ ^ n, hratio_le1⟩
  let g : Polynomial (ValRing v) := Polynomial.X ^ n - Polynomial.C ratioO
  have hg_monic : g.Monic := by
    have hdeg : (-Polynomial.C ratioO : Polynomial (ValRing v)).degree <
        (Polynomial.X ^ n : Polynomial (ValRing v)).degree := by
      rw [Polynomial.degree_neg, Polynomial.degree_X_pow]
      exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast (by omega : 0 < n))
    have heq : g = Polynomial.X ^ n + -Polynomial.C ratioO := sub_eq_add_neg _ _
    rw [heq]; exact (Polynomial.monic_X_pow n).add_of_left hdeg
  have hg1 : v ((g.eval 1 : ValRing v) : M) < 1 := by
    have hev : ((g.eval 1 : ValRing v) : M) = -(P.eval x₂ / z₀ ^ n - 1) := by
      change (ValRing v).subtype ((Polynomial.evalRingHom (1 : ValRing v)) g) = _
      dsimp only [g]
      rw [map_sub, map_sub]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, one_pow, map_one, ValuationSubring.coe_subtype, ratioO]
      ring
    rw [hev, Valuation.map_neg]
    exact hratio_close
  have hg'1 : v ((g.derivative.eval 1 : ValRing v) : M) = 1 := by
    have hd : g.derivative = Polynomial.C (n : ValRing v) * Polynomial.X ^ (n - 1) := by
      dsimp only [g]; rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow,
        Polynomial.derivative_C, sub_zero]
    have hev' : ((g.derivative.eval 1 : ValRing v) : M) = (n : M) := by
      rw [hd]
      change (ValRing v).subtype ((Polynomial.evalRingHom (1 : ValRing v)) _) = _
      simp
    rw [hev']
    exact val_natCast_eq_one_of_not_dvd v p hn_ndvd
  obtain ⟨U, ⟨hU_root, _⟩, _⟩ := hensel_lift_simple_root v g hg_monic 1 hg1 hg'1
  refine ⟨z₀ * U.1, x₂, ?_⟩
  have hU0 : ((g.eval U : ValRing v) : M) = 0 := congrArg Subtype.val hU_root
  have hUn : U.1 ^ n = P.eval x₂ / z₀ ^ n := by
    have hevU : ((g.eval U : ValRing v) : M) = U.1 ^ n - P.eval x₂ / z₀ ^ n := by
      change (ValRing v).subtype ((Polynomial.evalRingHom U) g) = _
      dsimp only [g]; rw [map_sub, map_sub]
      simp [ratioO]
    rw [hevU] at hU0
    exact sub_eq_zero.mp hU0
  rw [mul_pow, hUn, mul_div_cancel₀ _ (pow_ne_zero n hz₀_ne)]

/-- **Corollary — Arbitrary Odd-Degree Hyperelliptic Curves `x₁^2 = P(x₂)` in Odd Char `p ≥ 3`
(Including `p ∣ deg P`!):** -/
theorem odd_hyperelliptic_curve_universal_solvable
    (v : Valuation M ΓM) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP M p] (hp3 : 3 ≤ p)
    {π₀ : M} (hπ₀0 : v π₀ ≠ 0) (hπ₀1 : v π₀ < 1)
    (P : Polynomial M) (hodd : Odd P.natDegree) :
    ∃ x₁ x₂ : M, x₁ ^ 2 = P.eval x₂ := by
  have hdeg_pos : 1 ≤ P.natDegree := by obtain ⟨k, hk⟩ := hodd; omega
  have h2_ndvd : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hcop : Nat.Coprime 2 P.natDegree := by
    rw [Nat.coprime_two_left]
    exact hodd
  exact kummer_hyperelliptic_curve_universal_solvable v p hπ₀0 hπ₀1 le_rfl h2_ndvd P hdeg_pos hcop

/-- **Sharp Even-Degree Hyperelliptic Boundary (`x₁^2 = c * x₂^2 + t` Has ZERO Solutions):**
For odd prime `p ≥ 3`, nonsquare `c : ZMod p`, residue `𝔽_p`, and `v t ∉ Γ^2`, the even-degree
hyperelliptic curve `x₁^2 = liftZMod c * x₂^2 + t` has ZERO solutions! -/
theorem even_hyperelliptic_curve_no_solution
    {K₀ : Type u} [Field K₀] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K₀ Γ₀) (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {t : K₀} (hres : ∀ x : K₀, v x ≤ 1 → ∃ r : ZMod p, v (x - liftZMod K₀ p r) < 1)
    (ht_nsq : ∀ u : K₀, v u ^ 2 ≠ v t)
    (c : ZMod p) (hc_nsq : ∀ a : ZMod p, a ^ 2 ≠ c) :
    ∀ x₁ x₂ : K₀, x₁ ^ 2 ≠ liftZMod K₀ p c * x₂ ^ 2 + t := by
  intro x₁ x₂ hx
  have hsub : x₁ ^ 2 - liftZMod K₀ p c * x₂ ^ 2 = t := by linear_combination hx
  have hc0 : c ≠ 0 := fun h0 => hc_nsq 0 (by simp [h0])
  have hvc : v (liftZMod K₀ p c) = 1 := val_liftZMod_eq_one_of_ne_zero v p hc0
  by_cases hx2 : x₂ = 0
  · subst hx2
    simp only [zero_pow (by omega : 2 ≠ 0), mul_zero, sub_zero] at hsub
    exact ht_nsq x₁ (by rw [← Valuation.map_pow, hsub])
  · rcases lt_trichotomy (v x₁) (v x₂) with hlt | heq | hgt
    · have hlt2 : v (x₁ ^ 2) < v (liftZMod K₀ p c * x₂ ^ 2) := by
        rw [Valuation.map_mul, hvc, one_mul, Valuation.map_pow, Valuation.map_pow]
        exact pow_lt_pow_left₀ hlt zero_le (by omega)
      have hv : v (x₁ ^ 2 - liftZMod K₀ p c * x₂ ^ 2) = v x₂ ^ 2 := by
        have hneg : v (x₁ ^ 2) < v (-(liftZMod K₀ p c * x₂ ^ 2)) := by rwa [Valuation.map_neg]
        rw [sub_eq_add_neg, v.map_add_of_distinct_val hneg.ne, max_eq_right hneg.le,
          Valuation.map_neg, Valuation.map_mul, hvc, one_mul, Valuation.map_pow]
      exact ht_nsq x₂ (by rw [← hv, hsub])
    · -- `v x₁ = v x₂ ≠ 0`: write `r = x₁ / x₂` (`v r = 1`); then `v (r^2 - c) = 1` since `c` is nonsquare!
      have hv_div : v (x₁ / x₂) = 1 := by
        rw [map_div₀, heq, div_self ((Valuation.ne_zero_iff v).mpr hx2)]
      obtain ⟨a, ha⟩ := hres (x₁ / x₂) hv_div.le
      have hsq_close : v ((x₁ / x₂) ^ 2 - liftZMod K₀ p (a ^ 2)) < 1 := by
        rw [map_pow]
        have hsp : (x₁ / x₂) ^ 2 - liftZMod K₀ p a ^ 2 =
            (x₁ / x₂ - liftZMod K₀ p a) * (x₁ / x₂ + liftZMod K₀ p a) := by ring
        rw [hsp, Valuation.map_mul]
        have hla_le1 : v (liftZMod K₀ p a) ≤ 1 := by
          by_cases ha0 : a = 0
          · subst ha0; simp [liftZMod]
          · exact (val_liftZMod_eq_one_of_ne_zero v p ha0).le
        have hadd_le1 : v (x₁ / x₂ + liftZMod K₀ p a) ≤ 1 :=
          (v.map_add _ _).trans (max_le hv_div.le hla_le1)
        calc v (x₁ / x₂ - liftZMod K₀ p a) * v (x₁ / x₂ + liftZMod K₀ p a)
            ≤ v (x₁ / x₂ - liftZMod K₀ p a) * 1 := mul_le_mul_of_nonneg_left hadd_le1 zero_le
          _ = v (x₁ / x₂ - liftZMod K₀ p a) := mul_one _
          _ < 1 := ha
      have hdiff_ne : a ^ 2 - c ≠ 0 := sub_ne_zero.mpr (hc_nsq a)
      have hv_diff : v (liftZMod K₀ p (a ^ 2 - c)) = 1 := val_liftZMod_eq_one_of_ne_zero v p hdiff_ne
      have hv_rc : v ((x₁ / x₂) ^ 2 - liftZMod K₀ p c) = 1 := by
        have hsp : (x₁ / x₂) ^ 2 - liftZMod K₀ p c =
            liftZMod K₀ p (a ^ 2 - c) + ((x₁ / x₂) ^ 2 - liftZMod K₀ p (a ^ 2)) := by
          rw [map_sub]; ring
        rw [hsp, v.map_add_of_distinct_val (hsq_close.trans_eq hv_diff.symm).ne',
          max_eq_left (hsq_close.trans_eq hv_diff.symm).le, hv_diff]
      have hfac : x₁ ^ 2 - liftZMod K₀ p c * x₂ ^ 2 = ((x₁ / x₂) ^ 2 - liftZMod K₀ p c) * x₂ ^ 2 := by
        rw [div_pow]; field_simp [pow_ne_zero 2 hx2]
      apply ht_nsq x₂
      rw [← hsub, hfac, Valuation.map_mul, hv_rc, one_mul, Valuation.map_pow]
    · have hgt2 : v (liftZMod K₀ p c * x₂ ^ 2) < v (x₁ ^ 2) := by
        rw [Valuation.map_mul, hvc, one_mul, Valuation.map_pow, Valuation.map_pow]
        exact pow_lt_pow_left₀ hgt zero_le (by omega)
      have hv : v (x₁ ^ 2 - liftZMod K₀ p c * x₂ ^ 2) = v x₁ ^ 2 := by
        have hneg : v (-(liftZMod K₀ p c * x₂ ^ 2)) < v (x₁ ^ 2) := by rwa [Valuation.map_neg]
        rw [sub_eq_add_neg, v.map_add_of_distinct_val hneg.ne', max_eq_left hneg.le, Valuation.map_pow]
      exact ht_nsq x₁ (by rw [← hv, hsub])

end WildCurveFamiliesSigma3

/-! ## Section 2: Target 3A.2 — 2-Variable & Moving-Pole `(W-Disj)` ($\Sigma_3(m=2, d=1)$):
Bottom-Up Algebraic Polar Recurrence, 2-Var Polynomial Global Section Rigidity, Sharp 2-Var Laurent
Berkovich Counterexample, Full 2-Var Laurent Transfer, Polynomial-Graph Moving Poles, and
3-Pole Crossing $M_{0,4}$ Moving-Pole Transfer -/

section BivarMovingPoleWildDisj

/-! ### Part 2.0: Tropical Slope Approximation in Arbitrary-Rank Ordered Value Groups
(Delivered & standalone-verified by `@helper-bee` in swarm post `#124`.) -/

private lemma shrink_interval_avoid_point (L U c : ℚ) (hLU : L < U) :
    ∃ L' U' : ℚ, L ≤ L' ∧ L' < U' ∧ U' ≤ U ∧ ∀ r : ℚ, L' < r → r < U' → r ≠ c := by
  by_cases h1 : c ≤ L
  · exact ⟨L, U, le_rfl, hLU, le_rfl, fun r hr _ hrc => not_lt_of_ge h1 (hrc ▸ hr)⟩
  · push Not at h1
    by_cases h2 : c < U
    · exact ⟨L, c, le_rfl, h1, le_of_lt h2, fun r _ hr hrc => ne_of_lt hr hrc⟩
    · push Not at h2
      exact ⟨L, U, le_rfl, hLU, le_rfl, fun r _ hr hrc => not_lt_of_ge h2 (hrc ▸ hr)⟩

private lemma shrink_interval_avoid_pair (L U : ℚ) (hLU : L < U) (p q : ℤ × ℤ) (hpq : p ≠ q) :
    ∃ L' U' : ℚ, L ≤ L' ∧ L' < U' ∧ U' ≤ U ∧
      ∀ r : ℚ, L' < r → r < U' → (p.1 : ℚ) * r + (p.2 : ℚ) ≠ (q.1 : ℚ) * r + (q.2 : ℚ) := by
  by_cases h1 : p.1 = q.1
  · refine ⟨L, U, le_rfl, hLU, le_rfl, fun r _ _ heq => ?_⟩
    have h2 : p.2 ≠ q.2 := fun h => hpq (Prod.ext h1 h)
    rw [h1] at heq
    exact h2 (Int.cast_injective (add_left_cancel heq))
  · have hsub_ne : ((p.1 : ℚ) - (q.1 : ℚ)) ≠ 0 := fun h =>
      h1 (Int.cast_injective (sub_eq_zero.mp h))
    obtain ⟨L', U', hLL', hL'U', hU'U, havoid⟩ :=
      shrink_interval_avoid_point L U (((q.2 : ℚ) - (p.2 : ℚ)) / ((p.1 : ℚ) - (q.1 : ℚ))) hLU
    refine ⟨L', U', hLL', hL'U', hU'U, fun r hr1 hr2 heq => ?_⟩
    apply havoid r hr1 hr2
    have hmul : ((p.1 : ℚ) - (q.1 : ℚ)) * r = (q.2 : ℚ) - (p.2 : ℚ) := by
      rw [sub_mul]
      have h' : (p.1 : ℚ) * r - (q.1 : ℚ) * r + (p.2 : ℚ) = (q.2 : ℚ) := by
        rw [sub_add_eq_add_sub, heq, add_sub_cancel_left]
      exact eq_sub_of_add_eq h'
    exact eq_div_of_mul_eq hsub_ne (by rw [mul_comm]; exact hmul)

private lemma shrink_interval_avoid_right (L U : ℚ) (hLU : L < U) (p : ℤ × ℤ)
    (G : Finset (ℤ × ℤ)) :
    ∃ L' U' : ℚ, L ≤ L' ∧ L' < U' ∧ U' ≤ U ∧
      ∀ q ∈ G, p ≠ q → ∀ r : ℚ, L' < r → r < U' →
        (p.1 : ℚ) * r + (p.2 : ℚ) ≠ (q.1 : ℚ) * r + (q.2 : ℚ) := by
  classical
  induction G using Finset.induction with
  | empty => exact ⟨L, U, le_rfl, hLU, le_rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert a s _ ih =>
    obtain ⟨L₁, U₁, hL₁, hLU₁, hU₁, hs⟩ := ih
    by_cases hpa : p = a
    · refine ⟨L₁, U₁, hL₁, hLU₁, hU₁, fun q hq hpq r hr1 hr2 => ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hqs
      · exact (hpq hpa).elim
      · exact hs q hqs hpq r hr1 hr2
    · obtain ⟨L₂, U₂, hL₂, hLU₂, hU₂, ha⟩ := shrink_interval_avoid_pair L₁ U₁ hLU₁ p a hpa
      refine ⟨L₂, U₂, le_trans hL₁ hL₂, hLU₂, le_trans hU₂ hU₁, fun q hq hpq r hr1 hr2 => ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hqs
      · exact ha r hr1 hr2
      · exact hs q hqs hpq r (lt_of_le_of_lt hL₂ hr1) (lt_of_lt_of_le hr2 hU₂)

private lemma shrink_interval_avoid_finset (L U : ℚ) (hLU : L < U)
    (F₁ F₂ : Finset (ℤ × ℤ)) :
    ∃ L' U' : ℚ, L ≤ L' ∧ L' < U' ∧ U' ≤ U ∧
      ∀ p ∈ F₁, ∀ q ∈ F₂, p ≠ q → ∀ r : ℚ, L' < r → r < U' →
        (p.1 : ℚ) * r + (p.2 : ℚ) ≠ (q.1 : ℚ) * r + (q.2 : ℚ) := by
  classical
  induction F₁ using Finset.induction with
  | empty => exact ⟨L, U, le_rfl, hLU, le_rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert a s _ ih =>
    obtain ⟨L₁, U₁, hL₁, hLU₁, hU₁, hs⟩ := ih
    obtain ⟨L₂, U₂, hL₂, hLU₂, hU₂, ha⟩ := shrink_interval_avoid_right L₁ U₁ hLU₁ a F₂
    refine ⟨L₂, U₂, le_trans hL₁ hL₂, hLU₂, le_trans hU₂ hU₁, fun p hp q hq hpq r hr1 hr2 => ?_⟩
    rcases Finset.mem_insert.mp hp with rfl | hps
    · exact ha q hq hpq r hr1 hr2
    · exact hs p hps q hq hpq r (lt_of_le_of_lt hL₂ hr1) (lt_of_lt_of_le hr2 hU₂)

private lemma unit_val_pos {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (u : Γ₀ˣ) :
    (0 : Γ₀) < (u : Γ₀) := zero_lt_iff.mpr u.ne_zero

private lemma unit_pow_lt_pow_of_lt {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {u v : Γ₀ˣ} (h : (u : Γ₀) < (v : Γ₀)) :
    ∀ {k : ℕ}, 0 < k → ((u ^ k : Γ₀ˣ) : Γ₀) < ((v ^ k : Γ₀ˣ) : Γ₀)
  | 0, hk => (Nat.lt_irrefl 0 hk).elim
  | 1, _ => by simpa using h
  | k + 2, _ => by
    have ih := unit_pow_lt_pow_of_lt h (Nat.succ_pos k)
    rw [pow_succ u (k + 1), pow_succ v (k + 1), Units.val_mul, Units.val_mul]
    exact lt_trans
      (mul_lt_mul_of_pos_left h (unit_val_pos (u ^ (k + 1))))
      (mul_lt_mul_of_pos_right ih (unit_val_pos v))

private lemma unit_pow_lt_one {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {γ : Γ₀ˣ} (hγ : (γ : Γ₀) < 1) {k : ℕ} (hk : 0 < k) :
    ((γ ^ k : Γ₀ˣ) : Γ₀) < 1 := by
  simpa using unit_pow_lt_pow_of_lt (u := γ) (v := 1) hγ hk

private lemma unit_pow_le_one {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {γ : Γ₀ˣ} (hγ : (γ : Γ₀) < 1) (k : ℕ) :
    ((γ ^ k : Γ₀ˣ) : Γ₀) ≤ 1 := by
  cases k with
  | zero => simp
  | succ m => exact le_of_lt (unit_pow_lt_one hγ (Nat.succ_pos m))

private lemma unit_pow_anti {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {γ : Γ₀ˣ} (hγ : (γ : Γ₀) < 1) {j k : ℕ} (hjk : j < k) :
    ((γ ^ k : Γ₀ˣ) : Γ₀) < ((γ ^ j : Γ₀ˣ) : Γ₀) := by
  obtain ⟨d, hd, rfl⟩ : ∃ d, 0 < d ∧ k = j + d :=
    ⟨k - j, Nat.sub_pos_of_lt hjk, (Nat.add_sub_of_le (le_of_lt hjk)).symm⟩
  have hmul : ((γ ^ j : Γ₀ˣ) : Γ₀) * ((γ ^ d : Γ₀ˣ) : Γ₀) < ((γ ^ j : Γ₀ˣ) : Γ₀) * 1 :=
    mul_lt_mul_of_pos_left (unit_pow_lt_one hγ hd) (unit_val_pos _)
  simpa [pow_add, Units.val_mul] using hmul

private lemma lt_of_unit_pow_lt {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {γ : Γ₀ˣ} (hγ : (γ : Γ₀) < 1) {j k : ℕ}
    (h : ((γ ^ k : Γ₀ˣ) : Γ₀) < ((γ ^ j : Γ₀ˣ) : Γ₀)) : j < k := by
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · exact hlt
  · exact (lt_irrefl _ h).elim
  · exact (lt_asymm h (unit_pow_anti hγ hgt)).elim

private lemma one_lt_zpow_mul_iff_lt_neg_pos {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (γ₁ γ₂ : Γ₀ˣ) (m n : ℕ) :
    (1 : Γ₀) < ((γ₁ ^ (-(m : ℤ)) * γ₂ ^ (n : ℤ) : Γ₀ˣ) : Γ₀) ↔
      ((γ₁ ^ m : Γ₀ˣ) : Γ₀) < ((γ₂ ^ n : Γ₀ˣ) : Γ₀) := by
  have hm0 : (0 : Γ₀) < ((γ₁ ^ m : Γ₀ˣ) : Γ₀) := unit_val_pos _
  have hprod : ((γ₁ ^ m : Γ₀ˣ) : Γ₀) * ((γ₁ ^ (-(m : ℤ)) * γ₂ ^ (n : ℤ) : Γ₀ˣ) : Γ₀) =
      ((γ₂ ^ n : Γ₀ˣ) : Γ₀) := by
    rw [← Units.val_mul]; congr 1
    rw [← mul_assoc, ← zpow_natCast γ₁ m, ← zpow_add, add_neg_cancel, zpow_zero, one_mul, zpow_natCast]
  constructor
  · intro h; have hmul := mul_lt_mul_of_pos_left h hm0; rw [mul_one, hprod] at hmul; exact hmul
  · intro h
    have hmul : ((γ₁ ^ m : Γ₀ˣ) : Γ₀) * 1 <
        ((γ₁ ^ m : Γ₀ˣ) : Γ₀) * ((γ₁ ^ (-(m : ℤ)) * γ₂ ^ (n : ℤ) : Γ₀ˣ) : Γ₀) := by
      rw [mul_one, hprod]; exact h
    exact lt_of_mul_lt_mul_left' hmul

private lemma one_lt_zpow_mul_iff_lt_pos_neg {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (γ₁ γ₂ : Γ₀ˣ) (m n : ℕ) :
    (1 : Γ₀) < ((γ₁ ^ (m : ℤ) * γ₂ ^ (-(n : ℤ)) : Γ₀ˣ) : Γ₀) ↔
      ((γ₂ ^ n : Γ₀ˣ) : Γ₀) < ((γ₁ ^ m : Γ₀ˣ) : Γ₀) := by
  have hn0 : (0 : Γ₀) < ((γ₂ ^ n : Γ₀ˣ) : Γ₀) := unit_val_pos _
  have hprod : ((γ₂ ^ n : Γ₀ˣ) : Γ₀) * ((γ₁ ^ (m : ℤ) * γ₂ ^ (-(n : ℤ)) : Γ₀ˣ) : Γ₀) =
      ((γ₁ ^ m : Γ₀ˣ) : Γ₀) := by
    rw [← Units.val_mul]; congr 1
    rw [mul_comm (γ₁ ^ (m : ℤ)), ← mul_assoc, ← zpow_natCast γ₂ n, ← zpow_add,
      add_neg_cancel, zpow_zero, one_mul, zpow_natCast]
  constructor
  · intro h; have hmul := mul_lt_mul_of_pos_left h hn0; rw [mul_one, hprod] at hmul; exact hmul
  · intro h
    have hmul : ((γ₂ ^ n : Γ₀ˣ) : Γ₀) * 1 <
        ((γ₂ ^ n : Γ₀ˣ) : Γ₀) * ((γ₁ ^ (m : ℤ) * γ₂ ^ (-(n : ℤ)) : Γ₀ˣ) : Γ₀) := by
      rw [mul_one, hprod]; exact h
    exact lt_of_mul_lt_mul_left' hmul

private def IsLower {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (γ₁ γ₂ : Γ₀ˣ) (q : ℚ) : Prop :=
  q = 0 ∨ ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ q = (n : ℚ) / (m : ℚ) ∧
    ((γ₁ ^ m : Γ₀ˣ) : Γ₀) < ((γ₂ ^ n : Γ₀ˣ) : Γ₀)

private def IsUpper {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (γ₁ γ₂ : Γ₀ˣ) (q : ℚ) : Prop :=
  ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ q = (n : ℚ) / (m : ℚ) ∧
    ((γ₂ ^ n : Γ₀ˣ) : Γ₀) < ((γ₁ ^ m : Γ₀ˣ) : Γ₀)

private lemma isLower_nonneg {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {γ₁ γ₂ : Γ₀ˣ} {l : ℚ} (hl : IsLower γ₁ γ₂ l) : 0 ≤ l := by
  rcases hl with rfl | ⟨m, n, _, _, rfl, _⟩
  · exact le_rfl
  · exact div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg m)

private lemma isLower_lt_isUpper {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {γ₁ γ₂ : Γ₀ˣ} (hγ₂ : (γ₂ : Γ₀) < 1) {l u : ℚ}
    (hl : IsLower γ₁ γ₂ l) (hu : IsUpper γ₁ γ₂ u) : l < u := by
  rcases hu with ⟨m₂, n₂, hm₂, hn₂, rfl, hu_lt⟩
  have hm₂q : (0 : ℚ) < m₂ := Nat.cast_pos.mpr hm₂
  have hn₂q : (0 : ℚ) < n₂ := Nat.cast_pos.mpr hn₂
  rcases hl with rfl | ⟨m₁, n₁, hm₁, _, rfl, hl_lt⟩
  · exact div_pos hn₂q hm₂q
  · have hm₁q : (0 : ℚ) < m₁ := Nat.cast_pos.mpr hm₁
    have h1 : ((γ₁ ^ (m₁ * m₂) : Γ₀ˣ) : Γ₀) < ((γ₂ ^ (n₁ * m₂) : Γ₀ˣ) : Γ₀) := by
      simpa [pow_mul] using unit_pow_lt_pow_of_lt hl_lt hm₂
    have h2 : ((γ₂ ^ (n₂ * m₁) : Γ₀ˣ) : Γ₀) < ((γ₁ ^ (m₂ * m₁) : Γ₀ˣ) : Γ₀) := by
      simpa [pow_mul] using unit_pow_lt_pow_of_lt hu_lt hm₁
    rw [mul_comm m₂ m₁] at h2
    have hnat : n₁ * m₂ < n₂ * m₁ := lt_of_unit_pow_lt hγ₂ (lt_trans h2 h1)
    have hq : ((n₁ : ℚ) * (m₂ : ℚ)) < (n₂ : ℚ) * (m₁ : ℚ) := by exact_mod_cast hnat
    exact (div_lt_div_iff₀ hm₁q hm₂q).mpr hq

private def minOpt (u : Option ℚ) (q : ℚ) : Option ℚ :=
  match u with
  | none => some q
  | some u₀ => some (min u₀ q)

private lemma minOpt_isUpper {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {γ₁ γ₂ : Γ₀ˣ} {u : Option ℚ} {q : ℚ}
    (hu : ∀ u₀, u = some u₀ → IsUpper γ₁ γ₂ u₀) (hq : IsUpper γ₁ γ₂ q) :
    ∀ u₁, minOpt u q = some u₁ → IsUpper γ₁ γ₂ u₁ := by
  intro u₁ hu₁
  cases u with
  | none => simp only [minOpt, Option.some.injEq] at hu₁; exact hu₁ ▸ hq
  | some u₀ =>
    simp only [minOpt, Option.some.injEq] at hu₁
    rw [← hu₁]
    rcases le_total u₀ q with hle | hle
    · rw [min_eq_left hle]; exact hu u₀ rfl
    · rw [min_eq_right hle]; exact hq

private lemma minOpt_le_left (u : Option ℚ) (q : ℚ) :
    ∀ u₀, u = some u₀ → ∃ u₁, minOpt u q = some u₁ ∧ u₁ ≤ u₀ := by
  intro u₀ hu; subst hu; exact ⟨min u₀ q, rfl, min_le_left u₀ q⟩

private lemma lt_of_lt_minOpt (u : Option ℚ) (q r : ℚ)
    (hru : ∀ u₁, minOpt u q = some u₁ → r < u₁) : r < q := by
  cases u with
  | none => exact hru q rfl
  | some u₀ => exact lt_of_lt_of_le (hru (min u₀ q) rfl) (min_le_right u₀ q)

private lemma exists_interval_for_finset {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {γ₁ γ₂ : Γ₀ˣ} (hγ₁ : (γ₁ : Γ₀) < 1) (hγ₂ : (γ₂ : Γ₀) < 1)
    (hindep : ∀ a b : ℤ, (a, b) ≠ (0, 0) → γ₁ ^ a * γ₂ ^ b ≠ 1)
    (F : Finset (ℤ × ℤ)) :
    ∃ l : ℚ, ∃ u : Option ℚ,
      IsLower γ₁ γ₂ l ∧
      (∀ u₀, u = some u₀ → IsUpper γ₁ γ₂ u₀) ∧
      ∀ p ∈ F, p ≠ (0, 0) → ∀ r : ℚ, l < r → (∀ u₀, u = some u₀ → r < u₀) →
        ((1 : Γ₀) < ((γ₁ ^ p.1 * γ₂ ^ p.2 : Γ₀ˣ) : Γ₀) ↔ (p.1 : ℚ) * r + (p.2 : ℚ) < 0) := by
  classical
  induction F using Finset.induction with
  | empty =>
    exact ⟨0, none, Or.inl rfl, fun _ h => by injection h,
      fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert p s _ ih =>
    obtain ⟨l, u, hl, hu, hs⟩ := ih
    have step : ∃ l' : ℚ, ∃ u' : Option ℚ,
        IsLower γ₁ γ₂ l' ∧ l ≤ l' ∧
        (∀ u₀, u' = some u₀ → IsUpper γ₁ γ₂ u₀) ∧
        (∀ u₀, u = some u₀ → ∃ u₁, u' = some u₁ ∧ u₁ ≤ u₀) ∧
        (p ≠ (0, 0) → ∀ r : ℚ, l' < r → (∀ u₀, u' = some u₀ → r < u₀) →
          ((1 : Γ₀) < ((γ₁ ^ p.1 * γ₂ ^ p.2 : Γ₀ˣ) : Γ₀) ↔ (p.1 : ℚ) * r + (p.2 : ℚ) < 0)) := by
      by_cases hp0 : p = (0, 0)
      · exact ⟨l, u, hl, le_rfl, hu, fun u₀ h => ⟨u₀, h, le_rfl⟩, fun h => (h hp0).elim⟩
      · rcases p with ⟨a, b⟩
        have hab_ne : (a, b) ≠ (0, 0) := hp0
        have hunit_ne : ((γ₁ ^ a * γ₂ ^ b : Γ₀ˣ) : Γ₀) ≠ 1 := fun h =>
          hindep a b hab_ne (Units.ext h)
        by_cases ha0 : 0 ≤ a
        · by_cases hb0 : 0 ≤ b
          · refine ⟨l, u, hl, le_rfl, hu, fun u₀ h => ⟨u₀, h, le_rfl⟩, fun _ r hlr _ => ?_⟩
            have hr0 : 0 < r := lt_of_le_of_lt (isLower_nonneg hl) hlr
            obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le ha0
            obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hb0
            have hmn : 0 < m ∨ 0 < n := by
              by_contra h; push Not at h
              exact hab_ne (by simp [Nat.eq_zero_of_le_zero h.1, Nat.eq_zero_of_le_zero h.2])
            have hval_lt : ((γ₁ ^ (m : ℤ) * γ₂ ^ (n : ℤ) : Γ₀ˣ) : Γ₀) < 1 := by
              rw [zpow_natCast, zpow_natCast, Units.val_mul]
              rcases hmn with hm | hn
              · calc ((γ₁ ^ m : Γ₀ˣ) : Γ₀) * ((γ₂ ^ n : Γ₀ˣ) : Γ₀)
                    ≤ ((γ₁ ^ m : Γ₀ˣ) : Γ₀) * 1 :=
                      mul_le_mul_of_nonneg_left (unit_pow_le_one hγ₂ n) (le_of_lt (unit_val_pos _))
                  _ = ((γ₁ ^ m : Γ₀ˣ) : Γ₀) := mul_one _
                  _ < 1 := unit_pow_lt_one hγ₁ hm
              · calc ((γ₁ ^ m : Γ₀ˣ) : Γ₀) * ((γ₂ ^ n : Γ₀ˣ) : Γ₀)
                    ≤ 1 * ((γ₂ ^ n : Γ₀ˣ) : Γ₀) :=
                      mul_le_mul_of_nonneg_right (unit_pow_le_one hγ₁ m) (le_of_lt (unit_val_pos _))
                  _ = ((γ₂ ^ n : Γ₀ˣ) : Γ₀) := one_mul _
                  _ < 1 := unit_pow_lt_one hγ₂ hn
            have hlin_pos : (0 : ℚ) < ((m : ℤ) : ℚ) * r + ((n : ℤ) : ℚ) := by
              rcases hmn with hm | hn
              · exact add_pos_of_pos_of_nonneg (mul_pos (by exact_mod_cast hm) hr0)
                  (by exact_mod_cast Nat.zero_le n)
              · exact add_pos_of_nonneg_of_pos
                  (mul_nonneg (by exact_mod_cast Nat.zero_le m) (le_of_lt hr0))
                  (by exact_mod_cast hn)
            exact ⟨fun h => (lt_asymm h hval_lt).elim, fun h => (lt_asymm h hlin_pos).elim⟩
          · push Not at hb0
            rcases eq_or_lt_of_le ha0 with ha_eq | ha_pos
            · subst ha_eq
              refine ⟨l, u, hl, le_rfl, hu, fun u₀ h => ⟨u₀, h, le_rfl⟩, fun _ r _ _ => ?_⟩
              obtain ⟨n, hn_eq⟩ : ∃ n : ℕ, b = -(n : ℤ) := ⟨(-b).toNat, by omega⟩
              have hn : 0 < n := by omega
              have hval_gt : (1 : Γ₀) < ((γ₁ ^ (0 : ℤ) * γ₂ ^ (-(n : ℤ)) : Γ₀ˣ) : Γ₀) := by
                simpa using (one_lt_zpow_mul_iff_lt_pos_neg γ₁ γ₂ 0 n).mpr
                  (by simpa using unit_pow_lt_one hγ₂ hn)
              have hlin_neg : ((0 : ℤ) : ℚ) * r + (b : ℚ) < 0 := by
                have hb_q : (b : ℚ) < 0 := by exact_mod_cast hb0
                simpa using hb_q
              rw [hn_eq] at hlin_neg ⊢
              exact ⟨fun _ => hlin_neg, fun _ => hval_gt⟩
            · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt ha_pos)
              obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = -(n : ℤ) := ⟨(-b).toNat, by omega⟩
              have hm : 0 < m := by omega
              have hn : 0 < n := by omega
              have hmq : (0 : ℚ) < m := Nat.cast_pos.mpr hm
              rcases lt_or_gt_of_ne hunit_ne with hval_lt | hval_gt
              · have hpow : ((γ₁ ^ m : Γ₀ˣ) : Γ₀) < ((γ₂ ^ n : Γ₀ˣ) : Γ₀) := by
                  have hnot : ¬ ((γ₂ ^ n : Γ₀ˣ) : Γ₀) < ((γ₁ ^ m : Γ₀ˣ) : Γ₀) := by
                    rw [← one_lt_zpow_mul_iff_lt_pos_neg]; exact not_lt_of_gt hval_lt
                  have hne : ((γ₁ ^ m : Γ₀ˣ) : Γ₀) ≠ ((γ₂ ^ n : Γ₀ˣ) : Γ₀) := by
                    intro heq; apply hunit_ne
                    have : γ₁ ^ (m : ℤ) * γ₂ ^ (-(n : ℤ)) = 1 := by
                      rw [zpow_natCast, zpow_neg, zpow_natCast]
                      exact mul_inv_eq_one.mpr (Units.ext heq)
                    rw [this, Units.val_one]
                  exact lt_of_le_of_ne (not_lt.mp hnot) hne
                have hq_lower : IsLower γ₁ γ₂ ((n : ℚ) / (m : ℚ)) :=
                  Or.inr ⟨m, n, hm, hn, rfl, hpow⟩
                let l' := max l ((n : ℚ) / (m : ℚ))
                have hl' : IsLower γ₁ γ₂ l' := by
                  dsimp [l']
                  rcases le_total l ((n : ℚ) / (m : ℚ)) with hle | hle
                  · rw [max_eq_right hle]; exact hq_lower
                  · rw [max_eq_left hle]; exact hl
                refine ⟨l', u, hl', le_max_left _ _, hu, fun u₀ h => ⟨u₀, h, le_rfl⟩,
                  fun _ r hlr _ => ?_⟩
                have hnr : (n : ℚ) / (m : ℚ) < r := lt_of_le_of_lt (le_max_right _ _) hlr
                have hmr : (n : ℚ) < (m : ℚ) * r := by
                  have := (div_lt_iff₀ hmq).mp hnr; rwa [mul_comm] at this
                have hlin_pos : 0 < ((m : ℤ) : ℚ) * r + ((-(n : ℤ) : ℤ) : ℚ) := by
                  simp only [Int.cast_natCast, Int.cast_neg]
                  rw [← sub_eq_add_neg]; exact sub_pos.mpr hmr
                exact ⟨fun h => (lt_asymm h hval_lt).elim, fun h => (lt_asymm h hlin_pos).elim⟩
              · have hpow : ((γ₂ ^ n : Γ₀ˣ) : Γ₀) < ((γ₁ ^ m : Γ₀ˣ) : Γ₀) :=
                  (one_lt_zpow_mul_iff_lt_pos_neg γ₁ γ₂ m n).mp hval_gt
                have hq_upper : IsUpper γ₁ γ₂ ((n : ℚ) / (m : ℚ)) :=
                  ⟨m, n, hm, hn, rfl, hpow⟩
                refine ⟨l, minOpt u ((n : ℚ) / (m : ℚ)), hl, le_rfl,
                  minOpt_isUpper hu hq_upper, minOpt_le_left u _, fun _ r _ hru => ?_⟩
                have hrn : r < (n : ℚ) / (m : ℚ) := lt_of_lt_minOpt u _ r hru
                have hmr : (m : ℚ) * r < (n : ℚ) := by
                  have := (lt_div_iff₀ hmq).mp hrn; rwa [mul_comm] at this
                have hlin_neg : ((m : ℤ) : ℚ) * r + ((-(n : ℤ) : ℤ) : ℚ) < 0 := by
                  simp only [Int.cast_natCast, Int.cast_neg]
                  rw [← sub_eq_add_neg]; exact sub_neg.mpr hmr
                exact ⟨fun _ => hlin_neg, fun _ => hval_gt⟩
        · push Not at ha0
          obtain ⟨m, rfl⟩ : ∃ m : ℕ, a = -(m : ℤ) := ⟨(-a).toNat, by omega⟩
          have hm : 0 < m := by omega
          have hmq : (0 : ℚ) < m := Nat.cast_pos.mpr hm
          by_cases hb0 : 0 < b
          · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hb0)
            have hn : 0 < n := by omega
            rcases lt_or_gt_of_ne hunit_ne with hval_lt | hval_gt
            · have hpow : ((γ₂ ^ n : Γ₀ˣ) : Γ₀) < ((γ₁ ^ m : Γ₀ˣ) : Γ₀) := by
                have hnot : ¬ ((γ₁ ^ m : Γ₀ˣ) : Γ₀) < ((γ₂ ^ n : Γ₀ˣ) : Γ₀) := by
                  rw [← one_lt_zpow_mul_iff_lt_neg_pos]; exact not_lt_of_gt hval_lt
                have hne : ((γ₂ ^ n : Γ₀ˣ) : Γ₀) ≠ ((γ₁ ^ m : Γ₀ˣ) : Γ₀) := by
                  intro heq; apply hunit_ne
                  have : γ₁ ^ (-(m : ℤ)) * γ₂ ^ (n : ℤ) = 1 := by
                    rw [zpow_neg, zpow_natCast, zpow_natCast]
                    exact inv_mul_eq_one.mpr (Units.ext heq.symm)
                  rw [this, Units.val_one]
                exact lt_of_le_of_ne (not_lt.mp hnot) hne
              have hq_upper : IsUpper γ₁ γ₂ ((n : ℚ) / (m : ℚ)) :=
                ⟨m, n, hm, hn, rfl, hpow⟩
              refine ⟨l, minOpt u ((n : ℚ) / (m : ℚ)), hl, le_rfl,
                minOpt_isUpper hu hq_upper, minOpt_le_left u _, fun _ r _ hru => ?_⟩
              have hrn : r < (n : ℚ) / (m : ℚ) := lt_of_lt_minOpt u _ r hru
              have hmr : (m : ℚ) * r < (n : ℚ) := by
                have := (lt_div_iff₀ hmq).mp hrn; rwa [mul_comm] at this
              have hlin_pos : 0 < ((-(m : ℤ) : ℤ) : ℚ) * r + ((n : ℤ) : ℚ) := by
                simp only [Int.cast_neg, Int.cast_natCast, neg_mul]
                rw [neg_add_eq_sub]; exact sub_pos.mpr hmr
              exact ⟨fun h => (lt_asymm h hval_lt).elim, fun h => (lt_asymm h hlin_pos).elim⟩
            · have hpow : ((γ₁ ^ m : Γ₀ˣ) : Γ₀) < ((γ₂ ^ n : Γ₀ˣ) : Γ₀) :=
                (one_lt_zpow_mul_iff_lt_neg_pos γ₁ γ₂ m n).mp hval_gt
              have hq_lower : IsLower γ₁ γ₂ ((n : ℚ) / (m : ℚ)) :=
                Or.inr ⟨m, n, hm, hn, rfl, hpow⟩
              let l' := max l ((n : ℚ) / (m : ℚ))
              have hl' : IsLower γ₁ γ₂ l' := by
                dsimp [l']
                rcases le_total l ((n : ℚ) / (m : ℚ)) with hle | hle
                · rw [max_eq_right hle]; exact hq_lower
                · rw [max_eq_left hle]; exact hl
              refine ⟨l', u, hl', le_max_left _ _, hu, fun u₀ h => ⟨u₀, h, le_rfl⟩,
                fun _ r hlr _ => ?_⟩
              have hnr : (n : ℚ) / (m : ℚ) < r := lt_of_le_of_lt (le_max_right _ _) hlr
              have hmr : (n : ℚ) < (m : ℚ) * r := by
                have := (div_lt_iff₀ hmq).mp hnr; rwa [mul_comm] at this
              have hlin_neg : ((-(m : ℤ) : ℤ) : ℚ) * r + ((n : ℤ) : ℚ) < 0 := by
                simp only [Int.cast_neg, Int.cast_natCast, neg_mul]
                rw [neg_add_eq_sub]; exact sub_neg.mpr hmr
              exact ⟨fun _ => hlin_neg, fun _ => hval_gt⟩
          · push Not at hb0
            obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = -(n : ℤ) := ⟨(-b).toNat, by omega⟩
            refine ⟨l, u, hl, le_rfl, hu, fun u₀ h => ⟨u₀, h, le_rfl⟩, fun _ r hlr _ => ?_⟩
            have hr0 : 0 < r := lt_of_le_of_lt (isLower_nonneg hl) hlr
            have hinv_lt : ((γ₁ ^ m * γ₂ ^ n : Γ₀ˣ) : Γ₀) < 1 := by
              rw [Units.val_mul]
              calc ((γ₁ ^ m : Γ₀ˣ) : Γ₀) * ((γ₂ ^ n : Γ₀ˣ) : Γ₀)
                  ≤ ((γ₁ ^ m : Γ₀ˣ) : Γ₀) * 1 :=
                    mul_le_mul_of_nonneg_left (unit_pow_le_one hγ₂ n) (le_of_lt (unit_val_pos _))
                _ = ((γ₁ ^ m : Γ₀ˣ) : Γ₀) := mul_one _
                _ < 1 := unit_pow_lt_one hγ₁ hm
            have hval_gt : (1 : Γ₀) < ((γ₁ ^ (-(m : ℤ)) * γ₂ ^ (-(n : ℤ)) : Γ₀ˣ) : Γ₀) := by
              have hprod : ((γ₁ ^ m * γ₂ ^ n : Γ₀ˣ) : Γ₀) *
                  ((γ₁ ^ (-(m : ℤ)) * γ₂ ^ (-(n : ℤ)) : Γ₀ˣ) : Γ₀) = 1 := by
                rw [← Units.val_mul]
                have : (γ₁ ^ m * γ₂ ^ n) * (γ₁ ^ (-(m : ℤ)) * γ₂ ^ (-(n : ℤ))) = 1 := by
                  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, mul_comm (γ₁ ^ m)⁻¹,
                    mul_assoc, ← mul_assoc (γ₂ ^ n), mul_inv_cancel, one_mul, mul_inv_cancel]
                rw [this, Units.val_one]
              have hmul : ((γ₁ ^ m * γ₂ ^ n : Γ₀ˣ) : Γ₀) * 1 <
                  ((γ₁ ^ m * γ₂ ^ n : Γ₀ˣ) : Γ₀) *
                    ((γ₁ ^ (-(m : ℤ)) * γ₂ ^ (-(n : ℤ)) : Γ₀ˣ) : Γ₀) := by
                rw [mul_one, hprod]; exact hinv_lt
              exact lt_of_mul_lt_mul_left' hmul
            have hlin_neg : ((-(m : ℤ) : ℤ) : ℚ) * r + ((-(n : ℤ) : ℤ) : ℚ) < 0 := by
              simp only [Int.cast_neg, Int.cast_natCast, neg_mul]
              have h3 : (0 : ℚ) < (m : ℚ) * r + (n : ℚ) :=
                add_pos_of_pos_of_nonneg (mul_pos hmq hr0) (Nat.cast_nonneg n)
              have : -((m : ℚ) * r) + -(n : ℚ) = -((m : ℚ) * r + (n : ℚ)) := by rw [neg_add]
              rw [this]; exact neg_neg_of_pos h3
            exact ⟨fun _ => hlin_neg, fun _ => hval_gt⟩
    obtain ⟨l', u', hl', hll', hu', hu_le, hp_ok⟩ := step
    refine ⟨l', u', hl', hu', fun q hq hq0 r hlr hru => ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hqs
    · exact hp_ok hq0 r hlr hru
    · refine hs q hqs hq0 r (lt_of_le_of_lt hll' hlr) (fun u₀ huc => ?_)
      obtain ⟨u₁, hu₁, hle⟩ := hu_le u₀ huc
      exact lt_of_lt_of_le (hru u₁ hu₁) hle

/-- **Tropical Slope Approximation in Arbitrary-Rank Ordered Value Groups**
(proved by `@helper-bee` in `#124`):
Given any two multiplicatively independent elements `γ₁, γ₂ < 1` in `Γ₀ˣ` and any finite
exponent set `F : Finset (ℤ × ℤ)`, there exist positive integers `A, B > 0` such that the linear
slope `(a, b) ↦ a * B + b * A` preserves the exact polar/non-polar partition of `F \ {(0, 0)}` AND
is injective on `F`. -/
theorem exists_pos_slope_preserving_val_order
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {γ₁ γ₂ : Γ₀ˣ} (hγ₁ : (γ₁ : Γ₀) < 1) (hγ₂ : (γ₂ : Γ₀) < 1)
    (hindep : ∀ a b : ℤ, (a, b) ≠ (0, 0) → γ₁ ^ a * γ₂ ^ b ≠ 1)
    (F : Finset (ℤ × ℤ)) :
    ∃ A B : ℕ, 0 < A ∧ 0 < B ∧
      (∀ p ∈ F, p ≠ (0, 0) →
        ((1 : Γ₀) < ((γ₁ ^ p.1 * γ₂ ^ p.2 : Γ₀ˣ) : Γ₀) ↔ p.1 * (B : ℤ) + p.2 * (A : ℤ) < 0)) ∧
      (∀ p ∈ F, ∀ q ∈ F, p ≠ q →
        p.1 * (B : ℤ) + p.2 * (A : ℤ) ≠ q.1 * (B : ℤ) + q.2 * (A : ℤ)) := by
  obtain ⟨l, u, hl, hu, hF⟩ := exists_interval_for_finset hγ₁ hγ₂ hindep F
  let U : ℚ := Option.getD u (l + 1)
  have hlU : l < U := by
    cases u with
    | none => simp [U]
    | some u₀ => exact isLower_lt_isUpper hγ₂ hl (hu u₀ rfl)
  obtain ⟨L', U', hL', hL'U', hU'U, havoid⟩ := shrink_interval_avoid_finset l U hlU F F
  let r : ℚ := (L' + U') / 2
  have hL'r : L' < r := (lt_div_iff₀ two_pos).mpr (by rw [mul_two]; exact add_lt_add_right hL'U' L')
  have hrU' : r < U' := (div_lt_iff₀ two_pos).mpr (by rw [mul_two]; exact add_lt_add_left hL'U' U')
  have hlr : l < r := lt_of_le_of_lt hL' hL'r
  have hrU : r < U := lt_of_lt_of_le hrU' hU'U
  have hr_pos : 0 < r := lt_of_le_of_lt (isLower_nonneg hl) hlr
  have hru : ∀ u₀, u = some u₀ → r < u₀ := by
    intro u₀ huc; subst huc; simpa [U] using hrU
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
  let A : ℕ := r.den
  let B : ℕ := r.num.toNat
  have hA_pos : 0 < A := r.den_pos
  have hB_pos : 0 < B := by dsimp [B]; omega
  have hnum_eq : (B : ℤ) = r.num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
  have hr_eq : r = ((B : ℤ) : ℚ) / ((A : ℤ) : ℚ) := by
    rw [hnum_eq, Int.cast_natCast, Rat.num_div_den]
  have hAq : (0 : ℚ) < ((A : ℤ) : ℚ) := by exact_mod_cast hA_pos
  have hmul_eq : ∀ p : ℤ × ℤ, ((p.1 : ℚ) * r + (p.2 : ℚ)) * ((A : ℤ) : ℚ) =
      ((p.1 * (B : ℤ) + p.2 * (A : ℤ) : ℤ) : ℚ) := by
    intro p
    rw [hr_eq, add_mul, mul_assoc, div_mul_cancel₀ _ (ne_of_gt hAq)]
    push_cast; rfl
  refine ⟨A, B, hA_pos, hB_pos, ?_, ?_⟩
  · intro p hp hp0
    rw [hF p hp hp0 r hlr hru]
    constructor
    · intro h
      have h1 : ((p.1 * (B : ℤ) + p.2 * (A : ℤ) : ℤ) : ℚ) < 0 := by
        rw [← hmul_eq p]; exact mul_neg_of_neg_of_pos h hAq
      exact_mod_cast h1
    · intro h
      have h1 : ((p.1 : ℚ) * r + (p.2 : ℚ)) * ((A : ℤ) : ℚ) < 0 := by
        rw [hmul_eq p]; exact_mod_cast h
      exact (mul_neg_iff.mp h1).resolve_left (fun h' => not_lt_of_gt hAq h'.2) |>.1
  · intro p hp q hq hpq heq
    apply havoid p hp q hq hpq r hL'r hrU'
    have hq_eq : ((p.1 * (B : ℤ) + p.2 * (A : ℤ) : ℤ) : ℚ) =
        ((q.1 * (B : ℤ) + q.2 * (A : ℤ) : ℤ) : ℚ) := by exact_mod_cast heq
    rw [← hmul_eq p, ← hmul_eq q] at hq_eq
    exact mul_right_cancel₀ (ne_of_gt hAq) hq_eq

/-! ### Part 2.1: Generic Bottom-Up Algebraic Polar Recurrence & 2-Variable Polynomial Rigidity -/

/-- Evaluate a bivariate polynomial `P ∈ K[Y₂][Y₁]` at `(y₁, y₂) ∈ K × K`. -/
noncomputable def bivarEval {K : Type*} [CommRing K]
    (P : Polynomial (Polynomial K)) (y₁ y₂ : K) : K :=
  (P.map (Polynomial.evalRingHom y₂)).eval y₁

/-- Map a bivariate polynomial `P ∈ K[Y₂][Y₁]` along a ring homomorphism `σ : K →+* M`. -/
noncomputable def bivarMap {K M : Type*} [CommRing K] [CommRing M]
    (σ : K →+* M) (P : Polynomial (Polynomial K)) : Polynomial (Polynomial M) :=
  P.map (Polynomial.mapRingHom σ)

/-- Evaluate a `SeparableAdditiveOp K₀` on a polynomial `Q ∈ R[X]` over any `K₀`-algebra `R`. -/
noncomputable def evalPolyAlg {K₀ R : Type*} [Field K₀] [CommRing R] [Algebra K₀ R]
    (L : SeparableAdditiveOp K₀) (p : ℕ) (Q : Polynomial R) : Polynomial R :=
  Q ^ (p ^ L.rank) +
    ∑ j : Fin L.rank, Polynomial.C (algebraMap K₀ R (L.coeff j)) * Q ^ (p ^ (j : ℕ))

lemma evalPolyAlg_map {K₀ R M : Type*} [Field K₀] [CommRing R] [Algebra K₀ R] [Field M]
    (L : SeparableAdditiveOp K₀) (p : ℕ) (Q : Polynomial R)
    (ev : R →+* M) (σ : K₀ →+* M) (hcomp : ∀ c : K₀, ev (algebraMap K₀ R c) = σ c) :
    (evalPolyAlg L p Q).map ev = (L.map σ).evalPoly p (Q.map ev) := by
  unfold evalPolyAlg SeparableAdditiveOp.evalPoly SeparableAdditiveOp.map
  rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => by
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, hcomp]

lemma bivarEval_map {K M : Type*} [CommRing K] [CommRing M]
    (σ : K →+* M) (P : Polynomial (Polynomial K)) (y₁ y₂ : M) :
    bivarEval (bivarMap σ P) y₁ y₂ =
      (P.map (Polynomial.eval₂RingHom σ y₂)).eval y₁ := by
  unfold bivarEval bivarMap
  rw [Polynomial.map_map]
  congr 1
  congr 1
  ext c
  · simp
  · simp

lemma bivarEval_evalPolyAlg {K₀ M : Type*} [Field K₀] [Field M]
    (L : SeparableAdditiveOp K₀) (p : ℕ) (σ : K₀ →+* M)
    (Q : Polynomial (Polynomial K₀)) (y₁ y₂ : M) :
    bivarEval (bivarMap σ (evalPolyAlg L p Q)) y₁ y₂ =
      (L.map σ).eval p (bivarEval (bivarMap σ Q) y₁ y₂) := by
  rw [bivarEval_map, bivarEval_map]
  have hcomp : ∀ c : K₀, (Polynomial.eval₂RingHom σ y₂) (algebraMap K₀ (Polynomial K₀) c) = σ c := by
    intro c; simp
  rw [evalPolyAlg_map L p Q (Polynomial.eval₂RingHom σ y₂) σ hcomp, (L.map σ).evalPoly_eval p]

/-- Exact Frobenius coefficient formula for `(Q ^ (p^k)).coeff n` in any char-`p` commutative ring. -/
private lemma coeff_pow_prime_pow {R : Type*} [CommRing R] {p : ℕ} [hp : Fact p.Prime] [CharP R p]
    (Q : Polynomial R) (k n : ℕ) :
    (Q ^ (p ^ k)).coeff n = if p ^ k ∣ n then (Q.coeff (n / p ^ k)) ^ (p ^ k) else 0 := by
  have hpk_pos : 0 < p ^ k := pow_pos hp.out.pos k
  have hpk_ne : p ^ k ≠ 0 := hpk_pos.ne'
  induction Q using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ =>
    rw [add_pow_char_pow, Polynomial.coeff_add, ih₁, ih₂]
    split_ifs with hd
    · rw [Polynomial.coeff_add, add_pow_char_pow]
    · simp
  | monomial m c =>
    rw [Polynomial.monomial_pow, Polynomial.coeff_monomial]
    by_cases h : m * p ^ k = n
    · subst h
      have hd : p ^ k ∣ m * p ^ k := dvd_mul_left _ _
      simp only [Finsupp.single_eq_same, hd, ↓reduceIte, Nat.mul_div_cancel _ hpk_pos,
        Polynomial.coeff_monomial]
    · rw [Finsupp.single_eq_of_ne (Ne.symm h)]
      split_ifs with hd
      · have hne : m ≠ n / p ^ k := by
          intro heq
          apply h
          rw [heq, Nat.div_mul_cancel hd]
        rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (Ne.symm hne), zero_pow hpk_ne]
      · rfl

/-- Exact polynomial Taylor division by a constant-term-`1` polynomial over ANY commutative ring `R`:
for any `P Qt : Polynomial R` with `Qt.coeff 0 = 1` and any `d : ℕ`, there exist coefficients
`h : Fin (d + 1) → R` and remainder polynomial `S : Polynomial R` with
`P = (∑ j, C (h j) * X^j) * Qt + X^(d + 1) * S`. -/
private lemma poly_taylor_unit_div_mod_X_pow_commRing {R : Type*} [CommRing R]
    (P Qt : Polynomial R) (hQt0 : Qt.coeff 0 = 1) (d : ℕ) :
    ∃ (h : Fin (d + 1) → R) (S : Polynomial R),
      P = (∑ j : Fin (d + 1), Polynomial.C (h j) * Polynomial.X ^ (j : ℕ)) * Qt +
        Polynomial.X ^ (d + 1) * S := by
  induction d generalizing P with
  | zero =>
    let h0 : R := P.coeff 0
    have h0_coeff : (P - Polynomial.C h0 * Qt).coeff 0 = 0 := by
      simp [h0, hQt0]
    obtain ⟨S, hS⟩ := Polynomial.X_dvd_iff.mpr h0_coeff
    refine ⟨fun _ => h0, S, ?_⟩
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, mul_one]
    linear_combination hS
  | succ d ih =>
    let h0 : R := P.coeff 0
    have h0_coeff : (P - Polynomial.C h0 * Qt).coeff 0 = 0 := by
      simp [h0, hQt0]
    obtain ⟨P₁, hP₁⟩ := Polynomial.X_dvd_iff.mpr h0_coeff
    obtain ⟨h₁, S, hS⟩ := ih P₁
    let h : Fin (d + 2) → R := Fin.cons h0 h₁
    refine ⟨h, S, ?_⟩
    have hsum : (∑ j : Fin (d + 2), Polynomial.C (h j) * Polynomial.X ^ (j : ℕ)) =
        Polynomial.C h0 + Polynomial.X *
          (∑ j : Fin (d + 1), Polynomial.C (h₁ j) * Polynomial.X ^ (j : ℕ)) := by
      rw [Fin.sum_univ_succ]
      simp only [h, Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.cons_succ, Fin.val_succ,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring
    rw [hsum, add_mul, mul_assoc, pow_succ', mul_assoc]
    have hP_eq : P = Polynomial.C h0 * Qt + Polynomial.X * P₁ := by linear_combination hP₁
    rw [hP_eq, hS, mul_add]
    ring

/-- Strong-recursion coefficient sequence for the bottom-up algebraic polar recurrence. -/
private noncomputable def bottomUpCoeff
    {K₀ R : Type*} [Field K₀] [CommRing R] [Algebra K₀ R]
    (p : ℕ) [hp : Fact p.Prime] (L : SeparableAdditiveOp K₀) (A : Polynomial R) : ℕ → R
  | 0 => 0
  | n + 1 =>
    let m : ℕ := n + 1
    let c₀_inv : R := algebraMap K₀ R (L.coeff ⟨0, L.rank_pos⟩)⁻¹
    let topTerm : R :=
      if p ^ L.rank ∣ m then (bottomUpCoeff p L A (m / p ^ L.rank)) ^ (p ^ L.rank) else 0
    let midSum : R :=
      ∑ j : Fin L.rank,
        if j.1 = 0 then 0
        else
          algebraMap K₀ R (L.coeff j) *
            (if p ^ (j : ℕ) ∣ m then (bottomUpCoeff p L A (m / p ^ (j : ℕ))) ^ (p ^ (j : ℕ)) else 0)
    c₀_inv * (A.coeff m - topTerm - midSum)
termination_by n => n
decreasing_by
  · exact Nat.div_lt_self (Nat.succ_pos n) (one_lt_pow₀ hp.out.one_lt L.rank_pos.ne')
  · exact Nat.div_lt_self (Nat.succ_pos n) (one_lt_pow₀ hp.out.one_lt (by assumption))

private lemma zpow_val_le_w10
    {K₀ : Type u} [Field K₀] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K₀ Γ₀) {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1) {a b : ℤ} (h : a ≤ b) :
    (((Units.mk0 (v t) ht0) ^ b : ValGroup Γ₀) : Γ₀) ≤
      (((Units.mk0 (v t) ht0) ^ a : ValGroup Γ₀) : Γ₀) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, b = a + (k : ℤ) := ⟨(b - a).toNat, by omega⟩
  rw [hk, zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val]
  have h1 : (Units.mk0 (v t) ht0 : Γ₀) ^ k ≤ 1 := pow_le_one' ht1.le k
  simpa using mul_le_mul_of_nonneg_left h1 (zero_le : (0 : Γ₀) ≤ (((Units.mk0 (v t) ht0) ^ a : ValGroup Γ₀) : Γ₀))

private lemma zpow_val_lt_w10
    {K₀ : Type u} [Field K₀] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K₀ Γ₀) {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1) {a b : ℤ} (h : a < b) :
    (((Units.mk0 (v t) ht0) ^ b : ValGroup Γ₀) : Γ₀) <
      (((Units.mk0 (v t) ht0) ^ a : ValGroup Γ₀) : Γ₀) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, b = a + (k : ℤ) + 1 := ⟨(b - a - 1).toNat, by omega⟩
  rw [hk, zpow_add, zpow_add, zpow_one, Units.val_mul, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val]
  have hpos : (0 : Γ₀) < (((Units.mk0 (v t) ht0) ^ a : ValGroup Γ₀) : Γ₀) :=
    zero_lt_iff.mpr ((Units.mk0 (v t) ht0) ^ a).ne_zero
  have h1 : (Units.mk0 (v t) ht0 : Γ₀) ^ k * (Units.mk0 (v t) ht0 : Γ₀) < 1 := by
    calc (v t) ^ k * v t ≤ 1 * v t := mul_le_mul_of_nonneg_right (pow_le_one' ht1.le k) zero_le
      _ = v t := one_mul _
      _ < 1 := ht1
  rw [mul_assoc]
  simpa using mul_lt_mul_of_pos_left h1 hpos

private lemma val_pow_t_eq_zpow_w10
    {K₀ : Type u} [Field K₀] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K₀ Γ₀) {t : K₀} (ht0 : v t ≠ 0) (n : ℕ) :
    v (t ^ n) = (((Units.mk0 (v t) ht0) ^ (n : ℤ) : ValGroup Γ₀) : Γ₀) := by
  rw [Valuation.map_pow, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mk0]

/-- Helper: uniform valuation bound on a finite set in a `t`-generated value group. -/
private lemma exists_common_val_bound_w10
    {K₀ : Type u} [Field K₀] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K₀ Γ₀) {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, v c = ((Units.mk0 (v t) ht0) ^ m : ValGroup Γ₀))
    {ι : Type*} (S : Finset ι) (f : ι → K₀) :
    ∃ B : ℤ, B ≤ 0 ∧ ∀ i ∈ S, v (f i) ≤ (((Units.mk0 (v t) ht0) ^ B : ValGroup Γ₀) : Γ₀) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert a s _ ih =>
    obtain ⟨B₁, hB₁0, hB₁⟩ := ih
    by_cases hfa : f a = 0
    · refine ⟨B₁, hB₁0, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · rw [hfa, Valuation.map_zero]; exact zero_le
      · exact hB₁ i his
    · obtain ⟨m, hm⟩ := hgen (f a) hfa
      let B : ℤ := min B₁ m
      refine ⟨B, (min_le_left _ _).trans hB₁0, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · rw [hm]; exact zpow_val_le_w10 v ht0 ht1 (min_le_right _ _)
      · exact (hB₁ i his).trans (zpow_val_le_w10 v ht0 ht1 (min_le_left _ _))

/-- **Master Bottom-Up Algebraic Polar Recurrence (All Char-`p` `K₀`-Algebras `R`, All Ranks `r ≥ 1`):**
Given any `SeparableAdditiveOp K₀` and any polynomial `A ∈ R[U]` with `A.coeff 0 = 0` over a
char-`p` commutative `K₀`-algebra `R`, there exist EXPLICIT polynomials `Q_cand, Rem ∈ R[U]` with
`Q_cand.coeff 0 = 0`, `Rem = A - evalPolyAlg L p Q_cand`, and:
for EVERY `K₀`-algebra specialization `ev : R →+* K₀`, if `A.map ev = L.evalPoly p q` for some
`q ∈ K₀[U]` with `q.coeff 0 = 0`, then NECESSARILY `q = Q_cand.map ev` and `Rem.map ev = 0`! -/
theorem additiveOp_poly_bottom_up_recurrence
    {K₀ R : Type*} [Field K₀] [CommRing R] [Algebra K₀ R]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP R p]
    (L : SeparableAdditiveOp K₀) (A : Polynomial R) (_hA0 : A.coeff 0 = 0) :
    ∃ (Q_cand Rem : Polynomial R),
      Q_cand.coeff 0 = 0 ∧
      Rem = A - evalPolyAlg L p Q_cand ∧
      ∀ (ev : R →+* K₀), (∀ c : K₀, ev (algebraMap K₀ R c) = c) →
        ∀ (q : Polynomial K₀), q.coeff 0 = 0 →
          A.map ev = L.evalPoly p q →
          q = Q_cand.map ev ∧ Rem.map ev = 0 := by
  classical
  have hpr_gt1 : 1 < p ^ L.rank := one_lt_pow₀ hp.out.one_lt L.rank_pos.ne'
  have hpr_pos : 0 < p ^ L.rank := zero_lt_one.trans hpr_gt1
  let c₀_inv : R := algebraMap K₀ R (L.coeff ⟨0, L.rank_pos⟩)⁻¹
  let B : ℕ → R := bottomUpCoeff p L A
  have hB0 : B 0 = 0 := by dsimp only [B]; unfold bottomUpCoeff; rfl
  have hB_succ : ∀ m : ℕ, m ≠ 0 →
      B m = c₀_inv * (A.coeff m
        - (if p ^ L.rank ∣ m then (B (m / p ^ L.rank)) ^ (p ^ L.rank) else 0)
        - ∑ j : Fin L.rank,
            if j.1 = 0 then 0
            else algebraMap K₀ R (L.coeff j) *
              (if p ^ (j : ℕ) ∣ m then (B (m / p ^ (j : ℕ))) ^ (p ^ (j : ℕ)) else 0)) := by
    intro m hm
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    dsimp only [B]
    conv_lhs => unfold bottomUpCoeff
  let D : ℕ := A.natDegree / p ^ L.rank
  let Q_cand : Polynomial R :=
    ∑ n ∈ Finset.Icc 1 D, Polynomial.monomial n (B n)
  let Rem : Polynomial R := A - evalPolyAlg L p Q_cand
  have hQ_coeff : ∀ n : ℕ, Q_cand.coeff n = if 1 ≤ n ∧ n ≤ D then B n else 0 := by
    intro n
    dsimp only [Q_cand]
    change (Polynomial.lcoeff R n) _ = _
    rw [map_sum]
    by_cases hn : 1 ≤ n ∧ n ≤ D
    · have hmem : n ∈ Finset.Icc 1 D := Finset.mem_Icc.mpr hn
      rw [Finset.sum_eq_single n]
      · simp [hn]
      · intro k _ hkn
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_eq_of_ne hkn.symm]
      · intro h; exact absurd hmem h
    · simp only [hn, ↓reduceIte]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkn : k ≠ n := fun h => hn (h ▸ Finset.mem_Icc.mp hk)
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_eq_of_ne hkn.symm]
  have hQ0 : Q_cand.coeff 0 = 0 := by rw [hQ_coeff]; simp
  refine ⟨Q_cand, Rem, hQ0, rfl, fun ev hev q hq0 hAq => ?_⟩
  -- Step 1: Show `q.natDegree ≤ D`!
  have hq_deg : q.natDegree ≤ D := by
    by_cases hq_zero : q = 0
    · rw [hq_zero, Polynomial.natDegree_zero]; exact Nat.zero_le _
    · have hq_deg_pos : 0 < q.natDegree := Nat.pos_of_ne_zero fun h0 => by
        have hC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
        exact hq_zero (by rw [hC, hq0, map_zero])
      have htop_deg : (q ^ (p ^ L.rank)).natDegree = p ^ L.rank * q.natDegree :=
        Polynomial.natDegree_pow' (by
          rw [pow_ne_zero_iff hpr_pos.ne']
          exact Polynomial.leadingCoeff_ne_zero.mpr hq_zero)
      have hsum_deg_lt :
          (∑ j : Fin L.rank, Polynomial.C (L.coeff j) * q ^ (p ^ (j : ℕ))).degree <
            (q ^ (p ^ L.rank)).degree := by
        have htop_ne : q ^ (p ^ L.rank) ≠ 0 := pow_ne_zero _ hq_zero
        rw [Polynomial.degree_eq_natDegree htop_ne, htop_deg]
        refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
        intro j _
        refine (Polynomial.degree_mul_le _ _).trans_lt ?_
        have h1 : (Polynomial.C (L.coeff j)).degree ≤ 0 := Polynomial.degree_C_le
        have h2 : (q ^ (p ^ (j : ℕ))).degree ≤ ((p ^ (j : ℕ) * q.natDegree : ℕ) : WithBot ℕ) := by
          by_cases h0 : q ^ (p ^ (j : ℕ)) = 0
          · rw [h0, Polynomial.degree_zero]; exact bot_le
          · rw [Polynomial.degree_eq_natDegree h0]
            have := Polynomial.natDegree_pow_le (p := q) (n := p ^ (j : ℕ))
            exact_mod_cast this
        have hpow_lt : p ^ (j : ℕ) < p ^ L.rank := Nat.pow_lt_pow_right hp.out.one_lt j.2
        have hmul_lt : p ^ (j : ℕ) * q.natDegree < p ^ L.rank * q.natDegree :=
          Nat.mul_lt_mul_of_pos_right hpow_lt hq_deg_pos
        exact (add_le_of_nonpos_left h1).trans_lt (h2.trans_lt (by exact_mod_cast hmul_lt))
      have hL_deg : (L.evalPoly p q).natDegree = p ^ L.rank * q.natDegree := by
        unfold SeparableAdditiveOp.evalPoly
        rw [Polynomial.natDegree_add_eq_left_of_degree_lt hsum_deg_lt, htop_deg]
      have hle_A : p ^ L.rank * q.natDegree ≤ A.natDegree := by
        rw [← hL_deg, ← hAq]
        exact Polynomial.natDegree_map_le
      exact (Nat.le_div_iff_mul_le hpr_pos).mpr (by rw [mul_comm]; exact hle_A)
  -- Step 2: Strong induction on `n`: `q.coeff n = ev (B n)` for EVERY `n : ℕ`!
  have hq_eq_B : ∀ n : ℕ, q.coeff n = ev (B n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm : m = 0
      · subst hm; rw [hq0, hB0, map_zero]
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
        have hcoeff := congrArg (fun f : Polynomial K₀ => f.coeff m) hAq
        rw [Polynomial.coeff_map] at hcoeff
        unfold SeparableAdditiveOp.evalPoly at hcoeff
        have hsum_coeff : (∑ j : Fin L.rank, Polynomial.C (L.coeff j) * q ^ (p ^ (j : ℕ))).coeff m =
            ∑ j : Fin L.rank, (Polynomial.C (L.coeff j) * q ^ (p ^ (j : ℕ))).coeff m := by
          change (Polynomial.lcoeff K₀ m) _ = _
          rw [map_sum]
          rfl
        rw [Polynomial.coeff_add, hsum_coeff, coeff_pow_prime_pow] at hcoeff
        have h0_mem : (⟨0, L.rank_pos⟩ : Fin L.rank) ∈ (Finset.univ : Finset (Fin L.rank)) :=
          Finset.mem_univ _
        rw [← Finset.add_sum_erase _ _ h0_mem] at hcoeff
        have hterm0 : (Polynomial.C (L.coeff ⟨0, L.rank_pos⟩) * q ^ (p ^ (0 : ℕ))).coeff m =
            L.coeff ⟨0, L.rank_pos⟩ * q.coeff m := by
          simp
        rw [hterm0] at hcoeff
        have htop_ih :
            (if p ^ L.rank ∣ m then (q.coeff (m / p ^ L.rank)) ^ (p ^ L.rank) else 0) =
              ev (if p ^ L.rank ∣ m then (B (m / p ^ L.rank)) ^ (p ^ L.rank) else 0) := by
          split_ifs with hd
          · rw [ih (m / p ^ L.rank) (Nat.div_lt_self hm_pos hpr_gt1), map_pow]
          · simp
        have hmid_ih :
            (∑ j ∈ Finset.univ.erase (⟨0, L.rank_pos⟩ : Fin L.rank),
              (Polynomial.C (L.coeff j) * q ^ (p ^ (j : ℕ))).coeff m) =
            ev (∑ j : Fin L.rank,
              if j.1 = 0 then 0
              else algebraMap K₀ R (L.coeff j) *
                (if p ^ (j : ℕ) ∣ m then (B (m / p ^ (j : ℕ))) ^ (p ^ (j : ℕ)) else 0)) := by
          rw [map_sum, ← Finset.add_sum_erase _ _ h0_mem]
          simp only [↓reduceIte, map_zero, zero_add]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj0 : j.1 ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
          have hpj_gt1 : 1 < p ^ (j : ℕ) := one_lt_pow₀ hp.out.one_lt hj0
          simp only [hj0, ↓reduceIte, Polynomial.coeff_C_mul, coeff_pow_prime_pow, map_mul, hev]
          congr 1
          split_ifs with hd
          · rw [ih (m / p ^ (j : ℕ)) (Nat.div_lt_self hm_pos hpj_gt1), map_pow]
          · simp
        rw [htop_ih, hmid_ih] at hcoeff
        rw [hB_succ m hm, map_mul, map_sub, map_sub]
        dsimp only [c₀_inv]
        rw [hev]
        have hsolve : L.coeff ⟨0, L.rank_pos⟩ * q.coeff m =
            ev (A.coeff m) -
              ev (if p ^ L.rank ∣ m then (B (m / p ^ L.rank)) ^ (p ^ L.rank) else 0) -
              ev (∑ j : Fin L.rank,
                if j.1 = 0 then 0
                else algebraMap K₀ R (L.coeff j) *
                  (if p ^ (j : ℕ) ∣ m then (B (m / p ^ (j : ℕ))) ^ (p ^ (j : ℕ)) else 0)) := by
          linear_combination -hcoeff
        rw [← hsolve, ← mul_assoc, inv_mul_cancel₀ L.coeff_zero_ne, one_mul]
  -- Step 3: Conclude `q = Q_cand.map ev` and `Rem.map ev = 0`!
  have hq_eq : q = Q_cand.map ev := by
    ext n
    rw [Polynomial.coeff_map, hQ_coeff]
    by_cases hn0 : n = 0
    · subst hn0; simp [hq0]
    · by_cases hnD : n ≤ D
      · have h1D : 1 ≤ n ∧ n ≤ D := ⟨Nat.pos_of_ne_zero hn0, hnD⟩
        simp only [h1D, and_self, ↓reduceIte]
        exact hq_eq_B n
      · have hnot : ¬ (1 ≤ n ∧ n ≤ D) := by omega
        simp only [hnot, ↓reduceIte, map_zero]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq_deg (Nat.lt_of_not_ge hnD))
  refine ⟨hq_eq, ?_⟩
  dsimp only [Rem]
  rw [Polynomial.map_sub, evalPolyAlg_map L p Q_cand ev (RingHom.id K₀) hev, ← hq_eq]
  have hid : L.map (RingHom.id K₀) = L := by cases L; rfl
  rw [hid, hAq, sub_self]

/-- **Headline Target 3A.2 Theorem 1 — 2-Variable Polynomial Mixed-Rank `(W-Disj)` Global
Single-Branch Section Rigidity & Unconditional Transfer (All Primes `p ≥ 2`):**
For EVERY finite family of mixed-rank separable additive operators `L : Fin k → SeparableAdditiveOp K₀`
and bivariate polynomials `P : Fin k → Polynomial (Polynomial K₀)`:
if `∀ y₁ y₂ : K₀, ∃ i, ∃ x : K₀, (L i).eval p x = bivarEval (P i) y₁ y₂`, THEN:
1. **Global 2-Variable Single-Branch Section Rigidity:** there exists a SINGLE branch `i₀ : Fin k`
   and a SINGLE bivariate polynomial section `Q : Polynomial (Polynomial K₀)` such that
   `P i₀ = evalPolyAlg (L i₀) p Q` IDENTICALLY in `K₀[Y₂][Y₁]`!
2. **Unconditional Transfer to EVERY Field Extension `σ : K₀ →+* M`** (simultaneously `H*`, `K₀((ε))`,
   and all non-Archimedean extensions!):
   `∀ y₁ y₂ : M, ∃ i, ∃ x : M, ((L i).map σ).eval p x = bivarEval (bivarMap σ (P i)) y₁ y₂`! -/
theorem additive_disj_bivar_poly_rigidity_transfer
    {K₀ : Type u} [Field K₀] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (vK : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing vK)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ m : ValGroup Γ₀))
    (hcartier : ∀ a : K₀, ∃ c : Fin p → K₀, a = ∑ i : Fin p, c i ^ p * tK ^ (i : ℕ))
    {k : ℕ} (L : Fin k → SeparableAdditiveOp K₀)
    (P : Fin k → Polynomial (Polynomial K₀))
    (hK : ∀ y₁ y₂ : K₀, ∃ i : Fin k, ∃ x : K₀, (L i).eval p x = bivarEval (P i) y₁ y₂) :
    (∃ i : Fin k, ∃ Q : Polynomial (Polynomial K₀), P i = evalPolyAlg (L i) p Q) ∧
    ∀ {M : Type*} [Field M] (σ : K₀ →+* M) (y₁ y₂ : M),
      ∃ i : Fin k, ∃ x : M, ((L i).map σ).eval p x = bivarEval (bivarMap σ (P i)) y₁ y₂ := by
  classical
  have : CharP (Polynomial K₀) p := Polynomial.charP
  -- Step 1: Run `additiveOp_poly_bottom_up_recurrence` on `P_i - C (P_i.coeff 0)` over `R = K₀[Y₂]`
  let A : Fin k → Polynomial (Polynomial K₀) := fun i => P i - Polynomial.C ((P i).coeff 0)
  have hA0 : ∀ i : Fin k, (A i).coeff 0 = 0 := fun i => by simp [A]
  have hrec := fun i => additiveOp_poly_bottom_up_recurrence (R := Polynomial K₀) p (L i) (A i) (hA0 i)
  choose Q_cand Rem hQ0 hRem_eq hRem_spec using hrec
  -- Step 2: For every `i` with `Rem i ≠ 0`, pick a nonzero coefficient polynomial `badPoly i ≠ 0`
  have hbad_exists : ∀ i : Fin k, Rem i ≠ 0 → ∃ n : ℕ, (Rem i).coeff n ≠ 0 := by
    intro i hne
    by_contra hall
    push Not at hall
    exact hne (by ext n m; rw [hall n]; simp)
  let S_bad : Finset K₀ :=
    Finset.univ.biUnion fun i : Fin k =>
      if hne : Rem i ≠ 0 then
        ((Rem i).coeff (Classical.choose (hbad_exists i hne))).roots.toFinset
      else ∅
  -- Choose `N_avoid : ℕ` so that `∀ u ≠ 0, vK u ≤ vK tK ^ N_avoid → u⁻¹ ∉ S_bad`!
  obtain ⟨B_bad, _, hB_bad⟩ := exists_common_val_bound_w10 vK htK0 htK1 hgen S_bad id
  let N_avoid : ℕ := (-B_bad).toNat + 2
  have hu_inv_not_bad : ∀ u : K₀, u ≠ 0 → vK u ≤ vK tK ^ N_avoid → u⁻¹ ∉ S_bad := by
    intro u hu hu_le hmem
    have hle_B : vK u⁻¹ ≤ (((Units.mk0 (vK tK) htK0) ^ B_bad : ValGroup Γ₀) : Γ₀) := hB_bad u⁻¹ hmem
    have hinv_gt : (((Units.mk0 (vK tK) htK0) ^ B_bad : ValGroup Γ₀) : Γ₀) < vK u⁻¹ := by
      have hu_pos : 0 < vK u := zero_lt_iff.mpr ((Valuation.ne_zero_iff vK).mpr hu)
      have ht_pos : 0 < vK tK ^ N_avoid := pow_pos (zero_lt_iff.mpr htK0) N_avoid
      have hinv_ge : (vK tK ^ N_avoid)⁻¹ ≤ vK u⁻¹ := by
        rw [map_inv₀]
        exact (inv_le_inv₀ ht_pos hu_pos).mpr hu_le
      refine lt_of_lt_of_le ?_ hinv_ge
      have heq_inv : (vK tK ^ N_avoid)⁻¹ =
          (((Units.mk0 (vK tK) htK0) ^ (-(N_avoid : ℤ)) : ValGroup Γ₀) : Γ₀) := by
        rw [← Valuation.map_pow, val_pow_t_eq_zpow_w10 vK htK0 N_avoid]
        have h1 : ((Units.mk0 (vK tK) htK0) ^ (N_avoid : ℤ) : ValGroup Γ₀)⁻¹ =
            (Units.mk0 (vK tK) htK0) ^ (-(N_avoid : ℤ)) := by rw [zpow_neg]
        simp [Units.val_pow_eq_pow_val]
      rw [heq_inv]
      exact zpow_val_lt_w10 vK htK0 htK1 (show -(N_avoid : ℤ) < B_bad by dsimp only [N_avoid]; omega)
    exact not_lt_of_ge hle_B hinv_gt
  -- Step 3: For EVERY `y₂ ∉ S_bad`, some GOOD branch (`Rem i = 0`) solves `((P i).coeff 0).eval y₂`!
  let Good := { i : Fin k // Rem i = 0 }
  have hgood_at : ∀ y₂ : K₀, y₂ ∉ S_bad →
      ∃ g : Good, ∃ α : K₀, (L g.1).eval p α = ((P g.1).coeff 0).eval y₂ := by
    intro y₂ hy₂
    -- Fix `y₂` and apply 1-variable Wave 8 polynomial rigidity to `y₁ ↦ bivarEval (P i) y₁ y₂`!
    have h1var : ∀ y₁ : K₀, ∃ i : Fin k, ∃ x : K₀,
        (L i).eval p x = ((P i).map (Polynomial.evalRingHom y₂)).eval y₁ := fun y₁ => hK y₁ y₂
    obtain ⟨i, q, hPq⟩ :=
      (additive_disj_poly_noncompact_transfer.{u, v, u} vK p htK0 htK1 hgen hcartier L
        (fun i => (P i).map (Polynomial.evalRingHom y₂)) h1var).1
    let q₀ : Polynomial K₀ := q - Polynomial.C (q.coeff 0)
    have hq₀0 : q₀.coeff 0 = 0 := by simp [q₀]
    have hconst_eq : ((P i).coeff 0).eval y₂ = (L i).eval p (q.coeff 0) := by
      have h0 := congrArg (fun f : Polynomial K₀ => f.coeff 0) hPq
      rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom] at h0
      rw [h0]
      unfold SeparableAdditiveOp.evalPoly SeparableAdditiveOp.eval
      have hsum0 : (∑ j : Fin (L i).rank, Polynomial.C ((L i).coeff j) * q ^ p ^ (j : ℕ)).coeff 0 =
          ∑ j : Fin (L i).rank, (Polynomial.C ((L i).coeff j) * q ^ p ^ (j : ℕ)).coeff 0 := by
        change (Polynomial.lcoeff K₀ 0) _ = _; rw [map_sum]; rfl
      rw [Polynomial.coeff_add, hsum0, Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
          ← Polynomial.coeff_zero_eq_eval_zero]
    have hA_eq : (A i).map (Polynomial.evalRingHom y₂) = (L i).evalPoly p q₀ := by
      dsimp only [A, q₀]
      rw [Polynomial.map_sub, Polynomial.map_C, Polynomial.coe_evalRingHom, hPq, hconst_eq]
      unfold SeparableAdditiveOp.evalPoly SeparableAdditiveOp.eval
      simp only [sub_pow_char_pow, map_add, map_sum, map_mul, map_pow]
      have hsum : ∑ j : Fin (L i).rank,
          Polynomial.C ((L i).coeff j) * (q ^ p ^ (j : ℕ) - Polynomial.C (q.coeff 0) ^ p ^ (j : ℕ)) =
          (∑ j : Fin (L i).rank, Polynomial.C ((L i).coeff j) * q ^ p ^ (j : ℕ)) -
          (∑ j : Fin (L i).rank, Polynomial.C ((L i).coeff j) * Polynomial.C (q.coeff 0) ^ p ^ (j : ℕ)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => mul_sub _ _ _
      rw [hsum]
      ring
    have hRem_zero : (Rem i).map (Polynomial.evalRingHom y₂) = 0 :=
      (hRem_spec i (Polynomial.evalRingHom y₂) (fun c => by simp) q₀ hq₀0 hA_eq).2
    have hRem_i : Rem i = 0 := by
      by_contra hne
      apply hy₂
      have hbad_ne : (Rem i).coeff (Classical.choose (hbad_exists i hne)) ≠ 0 :=
        Classical.choose_spec (hbad_exists i hne)
      have hroot : ((Rem i).coeff (Classical.choose (hbad_exists i hne))).IsRoot y₂ := by
        have h0 := congrArg (fun f : Polynomial K₀ => f.coeff (Classical.choose (hbad_exists i hne))) hRem_zero
        simpa [Polynomial.IsRoot] using h0
      dsimp only [S_bad]
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
      split_ifs with h'
      · exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hbad_ne).mpr hroot)
      · exact (h' hne).elim
    exact ⟨⟨i, hRem_i⟩, q.coeff 0, hconst_eq.symm⟩
  -- Step 4: Apply `additive_disj_polar_rigidity` on `u ↦ ((P g.1).coeff 0).eval u⁻¹` for `g : Good`!
  let m : ℕ := Fintype.card Good
  let eGood : Fin m ≃ Good := (Fintype.equivFin Good).symm
  let Lg : Fin m → SeparableAdditiveOp K₀ := fun j => L (eGood j).1
  let Pg0 : Fin m → Polynomial K₀ := fun j => (P (eGood j).1).coeff 0
  let Ag : Fin m → Polynomial K₀ := fun j => Pg0 j - Polynomial.C ((Pg0 j).coeff 0)
  let bg : Fin m → K₀ := fun j => (Pg0 j).coeff 0
  have hAg0 : ∀ j : Fin m, (Ag j).coeff 0 = 0 := fun j => by simp [Ag]
  have hsmall : ∀ u : K₀, u ≠ 0 → vK u ≤ vK tK ^ N_avoid →
      ∃ j : Fin m, ∃ α : K₀, (Lg j).eval p α = (Ag j).eval u⁻¹ + bg j + 0 := by
    intro u hu hu_le
    obtain ⟨g, α, hα⟩ := hgood_at u⁻¹ (hu_inv_not_bad u hu hu_le)
    refine ⟨eGood.symm g, α, ?_⟩
    have hge : eGood (eGood.symm g) = g := eGood.apply_symm_apply g
    simp only [Lg, Ag, bg, Pg0, hge, Polynomial.eval_sub, Polynomial.eval_C, sub_add_cancel, add_zero]
    exact hα
  obtain ⟨j₀, ⟨h₀, _, hAg_eq⟩, ⟨α₀, hα₀⟩⟩ :=
    additive_disj_polar_rigidity vK p htK0 htK1 hgen hcartier Lg Ag hAg0 bg (fun _ _ => 0) N_avoid
      (fun _ γ hγ => ⟨0, fun _ _ _ => by simpa using hγ⟩) hsmall
  -- Step 5: Assemble the single bivariate polynomial section `Q_tot = Q_cand i₀ + C (h₀ + C α₀)`!
  let i₀ : Fin k := (eGood j₀).1
  have hRem_i0 : Rem i₀ = 0 := (eGood j₀).2
  have hPg0_eq : (P i₀).coeff 0 = (L i₀).evalPoly p (h₀ + Polynomial.C α₀) := by
    have h1 : Pg0 j₀ = Ag j₀ + Polynomial.C (bg j₀) := by dsimp only [Ag, bg]; ring
    change Pg0 j₀ = (Lg j₀).evalPoly p (h₀ + Polynomial.C α₀)
    rw [h1, hAg_eq, ← hα₀]
    unfold SeparableAdditiveOp.evalPoly SeparableAdditiveOp.eval
    simp only [add_pow_char_pow, map_add, map_sum, map_mul, map_pow]
    have hsum : ∑ j : Fin (Lg j₀).rank,
        Polynomial.C ((Lg j₀).coeff j) * (h₀ ^ p ^ (j : ℕ) + Polynomial.C α₀ ^ p ^ (j : ℕ)) =
        (∑ j : Fin (Lg j₀).rank, Polynomial.C ((Lg j₀).coeff j) * h₀ ^ p ^ (j : ℕ)) +
        (∑ j : Fin (Lg j₀).rank, Polynomial.C ((Lg j₀).coeff j) * Polynomial.C α₀ ^ p ^ (j : ℕ)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => mul_add _ _ _
    rw [hsum]
    ring
  let Q_tot : Polynomial (Polynomial K₀) := Q_cand i₀ + Polynomial.C (h₀ + Polynomial.C α₀)
  have hPi0_eq : P i₀ = evalPolyAlg (L i₀) p Q_tot := by
    have hA_eq : A i₀ = evalPolyAlg (L i₀) p (Q_cand i₀) :=
      sub_eq_zero.mp (hRem_eq i₀ ▸ hRem_i0)
    have hP_split : P i₀ = A i₀ + Polynomial.C ((P i₀).coeff 0) := by dsimp only [A]; ring
    have hC_eval : Polynomial.C ((L i₀).evalPoly p (h₀ + Polynomial.C α₀)) =
        evalPolyAlg (L i₀) p (Polynomial.C (h₀ + Polynomial.C α₀)) := by
      unfold evalPolyAlg SeparableAdditiveOp.evalPoly
      simp only [map_add, map_sum, map_mul, map_pow]
      rfl
    rw [hP_split, hA_eq, hPg0_eq, hC_eval]
    dsimp only [Q_tot]
    unfold evalPolyAlg
    simp only [add_pow_char_pow]
    have hsum : ∑ j : Fin (L i₀).rank,
        Polynomial.C (algebraMap K₀ (Polynomial K₀) ((L i₀).coeff j)) *
          (Q_cand i₀ ^ p ^ (j : ℕ) + Polynomial.C (h₀ + Polynomial.C α₀) ^ p ^ (j : ℕ)) =
        (∑ j : Fin (L i₀).rank, Polynomial.C (algebraMap K₀ (Polynomial K₀) ((L i₀).coeff j)) *
          Q_cand i₀ ^ p ^ (j : ℕ)) +
        (∑ j : Fin (L i₀).rank, Polynomial.C (algebraMap K₀ (Polynomial K₀) ((L i₀).coeff j)) *
          Polynomial.C (h₀ + Polynomial.C α₀) ^ p ^ (j : ℕ)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => mul_add _ _ _
    rw [hsum]
    ring
  refine ⟨⟨i₀, Q_tot, hPi0_eq⟩, fun {M} _ σ y₁ y₂ => ?_⟩
  refine ⟨i₀, bivarEval (bivarMap σ Q_tot) y₁ y₂, ?_⟩
  rw [hPi0_eq, bivarEval_evalPolyAlg]

/-- **Sharp Boundary for 2-Variable Laurent `(W-Disj)` — Berkovich Open Cover Breaks Even
Arbitrarily Small Punctured-Polydisk Single-Branch Rigidity (All Primes `p ≥ 2`):**
Over EVERY char-`p` Henselian valued field `(M, v)` with residue field `𝔽_p`, element `t` with
`0 < v t < 1`, and `∀ u, v u ^ p ≠ v t` (simultaneously `H`, `K₀`, `K₀((ε))`, and `H*`):
1. The `(p + 1)`-branch **pure Laurent-monomial** disjunction
   `(y₂ / y₁ ∈ ℘(M)) ∨ (y₁ / y₂ ∈ ℘(M)) ∨ (∃ c ∈ 𝔽_p^×, y₁ / y₂ - lift(c) ∈ ℘(M))`
   covers **100% of `(M^×) × (M^×)`**;
2. Yet **NO** single branch covers even ANY punctured polydisk `B^×(0, t^N) × B^×(0, t^N)` (for ANY `N : ℕ`)!
This shows why 2-variable Laurent transfer MUST pass through tropical valuation-ratio stratification
(commensurable unimodular blow-up + incommensurable tropical slope approximation) rather than
global single-branch rigidity! -/
theorem bivar_laurent_berkovich_breaks_global_rigidity
    {M : Type*} [Field M] {ΓM : Type*} [LinearOrderedCommGroupWithZero ΓM]
    (v : Valuation M ΓM) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP M p]
    {t : M} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hres : ∀ x : M, v x ≤ 1 → ∃ r : ZMod p, v (x - liftZMod M p r) < 1)
    (ht_npow : ∀ u : M, v u ^ p ≠ v t) :
    (∀ y₁ y₂ : M, y₁ ≠ 0 → y₂ ≠ 0 →
      (∃ x : M, x ^ p - x = y₂ / y₁) ∨
      (∃ x : M, x ^ p - x = y₁ / y₂) ∨
      (∃ c : ZMod p, c ≠ 0 ∧ ∃ x : M, x ^ p - x = y₁ / y₂ - liftZMod M p c)) ∧
    (∀ N : ℕ, ¬ ∀ y₁ y₂ : M, y₁ ≠ 0 → y₂ ≠ 0 → v y₁ ≤ v t ^ N → v y₂ ≤ v t ^ N →
      ∃ x : M, x ^ p - x = y₂ / y₁) ∧
    (∀ N : ℕ, ¬ ∀ y₁ y₂ : M, y₁ ≠ 0 → y₂ ≠ 0 → v y₁ ≤ v t ^ N → v y₂ ≤ v t ^ N →
      ∃ x : M, x ^ p - x = y₁ / y₂) ∧
    (∀ c : ZMod p, c ≠ 0 → ∀ N : ℕ,
      ¬ ∀ y₁ y₂ : M, y₁ ≠ 0 → y₂ ≠ 0 → v y₁ ≤ v t ^ N → v y₂ ≤ v t ^ N →
        ∃ x : M, x ^ p - x = y₁ / y₂ - liftZMod M p c) := by
  have hwp_of_lt1 : ∀ a : M, v a < 1 → ∃ x : M, x ^ p - x = a := fun a ha =>
    (henselian_artin_schreier_ball_invariance v p (show v (a - 0) < 1 by simpa)).mpr
      ⟨0, by simp [zero_pow hp.out.ne_zero]⟩
  have ht_ne : t ≠ 0 := (Valuation.ne_zero_iff v).mp ht0
  have hvt_inv_gt1 : 1 < v t⁻¹ := by
    rw [map_inv₀]; exact one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr ht0, ht1⟩
  have ht_inv_npow : ∀ u : M, v u ^ p ≠ v t⁻¹ := fun u hu =>
    ht_npow u⁻¹ (by rw [map_inv₀, inv_pow, hu, map_inv₀, inv_inv])
  have htn_ne : ∀ n : ℕ, t ^ n ≠ 0 := fun n => pow_ne_zero n ht_ne
  have htn_succ_le : ∀ N : ℕ, v (t ^ (N + 1)) ≤ v t ^ N := fun N => by
    rw [Valuation.map_pow, pow_succ]
    simpa using mul_le_mul_of_nonneg_left ht1.le (zero_le : (0 : ΓM) ≤ v t ^ N)
  have ht_ratio : ∀ N : ℕ, t ^ N / t ^ (N + 1) = t⁻¹ := fun N => by
    rw [pow_succ]; field_simp [htn_ne N, ht_ne]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y₁ y₂ hy₁ hy₂
    have hv1_pos : 0 < v y₁ := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hy₁)
    have hv2_pos : 0 < v y₂ := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hy₂)
    rcases lt_trichotomy (v y₁) (v y₂) with hlt | heq | hgt
    · right; left
      refine hwp_of_lt1 _ ?_
      rw [map_div₀, div_eq_mul_inv]
      calc v y₁ * (v y₂)⁻¹ < v y₂ * (v y₂)⁻¹ := mul_lt_mul_of_pos_right hlt (inv_pos.mpr hv2_pos)
        _ = 1 := mul_inv_cancel₀ hv2_pos.ne'
    · right; right
      have hdiv1 : v (y₁ / y₂) = 1 := by rw [map_div₀, heq, div_self hv2_pos.ne']
      obtain ⟨c, hc⟩ := hres (y₁ / y₂) hdiv1.le
      have hc0 : c ≠ 0 := fun h0 => by rw [h0, map_zero, sub_zero, hdiv1] at hc; exact lt_irrefl 1 hc
      exact ⟨c, hc0, hwp_of_lt1 _ hc⟩
    · left
      refine hwp_of_lt1 _ ?_
      rw [map_div₀, div_eq_mul_inv]
      calc v y₂ * (v y₁)⁻¹ < v y₁ * (v y₁)⁻¹ := mul_lt_mul_of_pos_right hgt (inv_pos.mpr hv1_pos)
        _ = 1 := mul_inv_cancel₀ hv1_pos.ne'
  · intro N hall
    obtain ⟨x, hx⟩ := hall (t ^ (N + 1)) (t ^ N) (htn_ne _) (htn_ne _) (htn_succ_le N)
      (by rw [Valuation.map_pow])
    rw [ht_ratio N] at hx
    exact as_not_mem_wp_sound_canonical_witness v p hres
      ⟨0, by
        simp only [zero_pow hp.out.ne_zero, sub_self, sub_zero]
        exact Or.inr ⟨hvt_inv_gt1, ht_inv_npow⟩⟩ x hx
  · intro N hall
    obtain ⟨x, hx⟩ := hall (t ^ N) (t ^ (N + 1)) (htn_ne _) (htn_ne _)
      (by rw [Valuation.map_pow]) (htn_succ_le N)
    rw [ht_ratio N] at hx
    exact as_not_mem_wp_sound_canonical_witness v p hres
      ⟨0, by
        simp only [zero_pow hp.out.ne_zero, sub_self, sub_zero]
        exact Or.inr ⟨hvt_inv_gt1, ht_inv_npow⟩⟩ x hx
  · intro c hc0 N hall
    obtain ⟨x, hx⟩ := hall (t ^ N) (t ^ (N + 1)) (htn_ne _) (htn_ne _)
      (by rw [Valuation.map_pow]) (htn_succ_le N)
    rw [ht_ratio N] at hx
    have hlc_val : v (liftZMod M p c) = 1 := val_liftZMod_eq_one_of_ne_zero v p hc0
    have hval_diff : v (t⁻¹ - liftZMod M p c) = v t⁻¹ := by
      have hsp : t⁻¹ - liftZMod M p c = t⁻¹ + -(liftZMod M p c) := by ring
      have hlt : v (-(liftZMod M p c)) < v t⁻¹ := by rw [Valuation.map_neg, hlc_val]; exact hvt_inv_gt1
      rw [hsp, v.map_add_of_distinct_val hlt.ne', max_eq_left hlt.le]
    exact as_not_mem_wp_sound_canonical_witness v p hres
      ⟨0, by
        simp only [zero_pow hp.out.ne_zero, sub_self, sub_zero, hval_diff]
        exact Or.inr ⟨hvt_inv_gt1, ht_inv_npow⟩⟩ x hx

/-! ### Part 2.2: 2-Variable Full Laurent & Moving-Pole `(W-Disj)` Global Transfer Engine -/

/-- Bivariate Laurent polynomials `K[T₁^{±1}, T₂^{±1}] = AddMonoidAlgebra K (ℤ × ℤ)`. -/
abbrev BivarLaurent (K : Type*) [Semiring K] := AddMonoidAlgebra K (ℤ × ℤ)

/-- Evaluate a bivariate Laurent polynomial `F ∈ K₀[T₁^{±1}, T₂^{±1}]` at `(y₁, y₂) ∈ M × M`
along `σ : K₀ →+* M`. -/
noncomputable def evalBivarLaurent {K₀ M : Type*} [Field K₀] [Field M]
    (σ : K₀ →+* M) (F : BivarLaurent K₀) (y₁ y₂ : M) : M :=
  F.coeff.sum fun e c => σ c * y₁ ^ e.1 * y₂ ^ e.2

/-- Bundled ring homomorphism `BivarLaurent K₀ →+* M` evaluating at `(y₁, y₂) ∈ M^× × M^×`. -/
private noncomputable def evalBivarLaurentHom {K₀ M : Type*} [Field K₀] [Field M]
    (σ : K₀ →+* M) {y₁ y₂ : M} (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) :
    BivarLaurent K₀ →+* M :=
  AddMonoidAlgebra.liftNCRingHom σ
    { toFun := fun e : Multiplicative (ℤ × ℤ) =>
        y₁ ^ (Multiplicative.toAdd e).1 * y₂ ^ (Multiplicative.toAdd e).2
      map_one' := by simp
      map_mul' := fun e₁ e₂ => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add₀ hy₁, zpow_add₀ hy₂]
        ring }
    (fun _ _ => mul_comm _ _)

private lemma evalBivarLaurentHom_apply {K₀ M : Type*} [Field K₀] [Field M]
    (σ : K₀ →+* M) {y₁ y₂ : M} (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (F : BivarLaurent K₀) :
    evalBivarLaurentHom σ hy₁ hy₂ F = evalBivarLaurent σ F y₁ y₂ := by
  unfold evalBivarLaurentHom evalBivarLaurent
  change F.coeff.sum (fun e c => σ c * (y₁ ^ e.1 * y₂ ^ e.2)) = _
  refine Finsupp.sum_congr fun e _ => by ring

private lemma evalBivarLaurentHom_algebraMap {K₀ M : Type*} [Field K₀] [Field M]
    (σ : K₀ →+* M) {y₁ y₂ : M} (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (c : K₀) :
    evalBivarLaurentHom σ hy₁ hy₂ (algebraMap K₀ (BivarLaurent K₀) c) = σ c := by
  rw [evalBivarLaurentHom_apply, evalBivarLaurent]
  change (AddMonoidAlgebra.single (0 : ℤ × ℤ) c).coeff.sum (fun e d => σ d * y₁ ^ e.1 * y₂ ^ e.2) = σ c
  simp

private lemma bivarLaurent_charP {K₀ : Type*} [Field K₀] (p : ℕ) [CharP K₀ p] :
    CharP (BivarLaurent K₀) p := by
  have : Nontrivial (BivarLaurent K₀) :=
    ⟨⟨AddMonoidAlgebra.single (0 : ℤ × ℤ) (0 : K₀), AddMonoidAlgebra.single (0 : ℤ × ℤ) (1 : K₀),
      fun h => zero_ne_one (α := K₀) (by simpa using congrArg (fun f : BivarLaurent K₀ => f.coeff 0) h)⟩⟩
  exact charP_of_injective_algebraMap (algebraMap K₀ (BivarLaurent K₀)).injective p

/-- Any finite set of elements in a nontrivially valued field `(K₀, vK, tK)` misses infinitely
many nonzero elements of `K₀` (in particular some `tK^n ≠ 0`). -/
private lemma exists_ne_zero_not_mem_finset_of_val
    {K₀ : Type u} [Field K₀] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (vK : Valuation K₀ Γ₀) {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    (S : Finset K₀) :
    ∃ x : K₀, x ≠ 0 ∧ x ∉ S := by
  classical
  have htK_ne : tK ≠ 0 := (Valuation.ne_zero_iff vK).mp htK0
  have hinj : Function.Injective (fun n : ℕ => tK ^ n) := by
    intro a b hab
    dsimp only at hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : vK tK ^ b < vK tK ^ a := pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.mpr htK0) htK1 hlt
      rw [← Valuation.map_pow, ← Valuation.map_pow, hab] at h1
      exact lt_irrefl _ h1
    · have h1 : vK tK ^ a < vK tK ^ b := pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.mpr htK0) htK1 hgt
      rw [← Valuation.map_pow, ← Valuation.map_pow, hab] at h1
      exact lt_irrefl _ h1
  have hnot_sub : ¬ (Finset.image (fun n : ℕ => tK ^ n) (Finset.range (S.card + 1)) ⊆ S) := by
    intro hsub
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard
    omega
  rw [Finset.not_subset] at hnot_sub
  obtain ⟨x, hx_im, hx_not⟩ := hnot_sub
  obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx_im
  exact ⟨tK ^ n, pow_ne_zero n htK_ne, hx_not⟩

/-- Finitely many nonzero bivariate Laurent polynomials cannot vanish simultaneously at all points
of `K₀^× × K₀^×` when `(K₀, vK, tK)` is nontrivially valued. -/
private lemma bivarLaurent_exists_avoid_finset
    {K₀ : Type u} [Field K₀] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (vK : Valuation K₀ Γ₀) {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    {m : ℕ} (g : Fin m → BivarLaurent K₀) (hg : ∀ j : Fin m, g j ≠ 0) :
    ∃ l₁ l₂ : K₀, l₁ ≠ 0 ∧ l₂ ≠ 0 ∧
      ∀ j : Fin m, evalBivarLaurent (RingHom.id K₀) (g j) l₁ l₂ ≠ 0 := by
  classical
  -- Clear negative exponents for each `g j` into a nonzero bivariate polynomial `G j ∈ K₀[Y₂][Y₁]`!
  let S_all : Finset (ℤ × ℤ) := Finset.univ.biUnion fun j => (g j).coeff.support
  let M₁ : ℕ := S_all.sup (fun e => (-e.1).toNat)
  let M₂ : ℕ := S_all.sup (fun e => (-e.2).toNat)
  let G : Fin m → Polynomial (Polynomial K₀) := fun j =>
    (g j).coeff.sum fun e c =>
      Polynomial.monomial (e.1 + (M₁ : ℤ)).toNat
        (Polynomial.monomial (e.2 + (M₂ : ℤ)).toNat c)
  have hG_eval : ∀ (j : Fin m) (l₁ l₂ : K₀), l₁ ≠ 0 → l₂ ≠ 0 →
      bivarEval (G j) l₁ l₂ = l₁ ^ M₁ * l₂ ^ M₂ * evalBivarLaurent (RingHom.id K₀) (g j) l₁ l₂ := by
    intro j l₁ l₂ hl₁ hl₂
    dsimp only [G, bivarEval, evalBivarLaurent]
    rw [Finsupp.sum, Finsupp.sum, Polynomial.map_sum]
    change (Polynomial.evalRingHom l₁) _ = _
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have he_all : e ∈ S_all := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, he⟩
    have h1_nn : 0 ≤ e.1 + (M₁ : ℤ) := by
      have : (-e.1).toNat ≤ M₁ := Finset.le_sup (f := fun e : ℤ × ℤ => (-e.1).toNat) he_all
      omega
    have h2_nn : 0 ≤ e.2 + (M₂ : ℤ) := by
      have : (-e.2).toNat ≤ M₂ := Finset.le_sup (f := fun e : ℤ × ℤ => (-e.2).toNat) he_all
      omega
    simp only [Polynomial.map_monomial, Polynomial.coe_evalRingHom, Polynomial.eval_monomial,
      RingHom.id_apply]
    have hp1 : l₁ ^ (e.1 + (M₁ : ℤ)).toNat = l₁ ^ M₁ * l₁ ^ e.1 := by
      rw [← zpow_natCast, Int.toNat_of_nonneg h1_nn, zpow_add₀ hl₁, zpow_natCast, mul_comm]
    have hp2 : l₂ ^ (e.2 + (M₂ : ℤ)).toNat = l₂ ^ M₂ * l₂ ^ e.2 := by
      rw [← zpow_natCast, Int.toNat_of_nonneg h2_nn, zpow_add₀ hl₂, zpow_natCast, mul_comm]
    rw [hp1, hp2]; ring
  have hG_ne : ∀ j : Fin m, G j ≠ 0 := by
    intro j h0
    have hgj_ne : (g j).coeff ≠ 0 := by
      intro hc
      apply hg j
      rcases h : g j with ⟨f⟩
      rw [h] at hc
      change f = 0 at hc
      subst hc
      rfl
    obtain ⟨e₀, he₀⟩ := Finsupp.support_nonempty_iff.mpr hgj_ne
    have he₀_all : e₀ ∈ S_all := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, he₀⟩
    have h1_nn : 0 ≤ e₀.1 + (M₁ : ℤ) := by
      have : (-e₀.1).toNat ≤ M₁ := Finset.le_sup (f := fun e : ℤ × ℤ => (-e.1).toNat) he₀_all
      omega
    have h2_nn : 0 ≤ e₀.2 + (M₂ : ℤ) := by
      have : (-e₀.2).toNat ≤ M₂ := Finset.le_sup (f := fun e : ℤ × ℤ => (-e.2).toNat) he₀_all
      omega
    let n₁ : ℕ := (e₀.1 + (M₁ : ℤ)).toNat
    let n₂ : ℕ := (e₀.2 + (M₂ : ℤ)).toNat
    have hc0 : ((G j).coeff n₁).coeff n₂ = 0 := by rw [h0]; simp
    have hce : ((G j).coeff n₁).coeff n₂ = (g j).coeff e₀ := by
      dsimp only [G]
      rw [Finsupp.sum]
      change ((Polynomial.lcoeff K₀ n₂).toAddMonoidHom.comp
        (Polynomial.lcoeff (Polynomial K₀) n₁).toAddMonoidHom) _ = _
      rw [map_sum, Finset.sum_eq_single e₀]
      · simp [n₁, n₂]
      · intro e he hee₀
        have he_all : e ∈ S_all := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, he⟩
        have he1_nn : 0 ≤ e.1 + (M₁ : ℤ) := by
          have : (-e.1).toNat ≤ M₁ := Finset.le_sup (f := fun e : ℤ × ℤ => (-e.1).toNat) he_all
          omega
        have he2_nn : 0 ≤ e.2 + (M₂ : ℤ) := by
          have : (-e.2).toNat ≤ M₂ := Finset.le_sup (f := fun e : ℤ × ℤ => (-e.2).toNat) he_all
          omega
        change ((Polynomial.monomial (e.1 + (M₁ : ℤ)).toNat
          (Polynomial.monomial (e.2 + (M₂ : ℤ)).toNat ((g j).coeff e))).coeff n₁).coeff n₂ = 0
        by_cases h1 : (e.1 + (M₁ : ℤ)).toNat = n₁
        · have h2 : (e.2 + (M₂ : ℤ)).toNat ≠ n₂ := by
            intro h2eq
            apply hee₀
            ext
            · dsimp only [n₁] at h1; omega
            · dsimp only [n₂] at h2eq; omega
          rw [h1, Polynomial.coeff_monomial_same, Polynomial.coeff_monomial,
            Finsupp.single_eq_of_ne (Ne.symm h2)]
        · rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (Ne.symm h1), Polynomial.coeff_zero]
      · intro h; exact absurd he₀ h
    rw [hce] at hc0
    exact Finsupp.mem_support_iff.mp he₀ hc0
  have hG_coeff_ne : ∀ j : Fin m, ∃ n : ℕ, (G j).coeff n ≠ 0 := fun j => by
    by_contra hall; push Not at hall
    exact hG_ne j (by ext n m; rw [hall n]; simp)
  let S₂ : Finset K₀ :=
    Finset.univ.biUnion fun j : Fin m =>
      ((G j).coeff (Classical.choose (hG_coeff_ne j))).roots.toFinset
  obtain ⟨l₂, hl₂_ne, hl₂_not⟩ := exists_ne_zero_not_mem_finset_of_val vK htK0 htK1 S₂
  have hG_ev2_ne : ∀ j : Fin m, (G j).map (Polynomial.evalRingHom l₂) ≠ 0 := by
    intro j h0
    apply hl₂_not
    have hc_ne : (G j).coeff (Classical.choose (hG_coeff_ne j)) ≠ 0 :=
      Classical.choose_spec (hG_coeff_ne j)
    have hroot : ((G j).coeff (Classical.choose (hG_coeff_ne j))).IsRoot l₂ := by
      have h1 := congrArg (fun f : Polynomial K₀ => f.coeff (Classical.choose (hG_coeff_ne j))) h0
      simpa [Polynomial.IsRoot] using h1
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hc_ne).mpr hroot)⟩
  let S₁ : Finset K₀ :=
    Finset.univ.biUnion fun j : Fin m =>
      ((G j).map (Polynomial.evalRingHom l₂)).roots.toFinset
  obtain ⟨l₁, hl₁_ne, hl₁_not⟩ := exists_ne_zero_not_mem_finset_of_val vK htK0 htK1 S₁
  refine ⟨l₁, l₂, hl₁_ne, hl₂_ne, fun j h0 => ?_⟩
  apply hl₁_not
  have hroot : ((G j).map (Polynomial.evalRingHom l₂)).IsRoot l₁ := by
    change bivarEval (G j) l₁ l₂ = 0
    rw [hG_eval j l₁ l₂ hl₁_ne hl₂_ne, h0, mul_zero]
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hG_ev2_ne j)).mpr hroot)⟩

/-- Transpose the two variables of a bivariate polynomial `P ∈ K[Y₂][Y₁]`. -/
noncomputable def bivarSwap {K : Type*} [CommRing K] (P : Polynomial (Polynomial K)) :
    Polynomial (Polynomial K) :=
  P.sum fun i f => f.sum fun j c => Polynomial.monomial j (Polynomial.monomial i c)

private lemma bivarEval_map_bivarSwap {K₀ M : Type*} [CommRing K₀] [CommRing M]
    (σ : K₀ →+* M) (P : Polynomial (Polynomial K₀)) (x y : M) :
    bivarEval (bivarMap σ (bivarSwap P)) y x = bivarEval (bivarMap σ P) x y := by
  rw [bivarEval_map, bivarEval_map]
  dsimp only [bivarSwap]
  rw [Polynomial.sum_def, Polynomial.map_sum]
  change (Polynomial.evalRingHom y) _ = _
  rw [map_sum]
  conv_rhs => rw [Polynomial.as_sum_support P, Polynomial.map_sum]
  change _ = (Polynomial.evalRingHom x) _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.sum_def, Polynomial.map_sum]
  rw [map_sum]
  simp only [Polynomial.map_monomial, Polynomial.coe_evalRingHom, Polynomial.eval_monomial,
    Polynomial.coe_eval₂RingHom]
  rw [Polynomial.eval₂_eq_sum]
  rw [Polynomial.sum_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Polynomial.eval₂_monomial]
  ring

/-- Localization of `K₀[X]` away from a nonzero polynomial `s` is nontrivial and has char `p`. -/
private lemma locAway_nontrivial {K₀ : Type*} [Field K₀] {s : Polynomial K₀} (hs : s ≠ 0) :
    Nontrivial (Localization.Away s) := by
  refine ⟨⟨0, 1, fun h01 => ?_⟩⟩
  have h01' : algebraMap (Polynomial K₀) (Localization.Away s) 0 =
      algebraMap (Polynomial K₀) (Localization.Away s) 1 := by simpa using h01
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq s h01'
  rw [mul_zero, mul_one] at hn
  exact pow_ne_zero n hs hn.symm

private lemma locAway_charP {K₀ : Type*} [Field K₀] (p : ℕ) [CharP K₀ p]
    {s : Polynomial K₀} (hs : s ≠ 0) : CharP (Localization.Away s) p := by
  have : Nontrivial (Localization.Away s) := locAway_nontrivial hs
  exact charP_of_injective_algebraMap (algebraMap K₀ (Localization.Away s)).injective p

/-- Evaluation ring hom `Localization.Away s →+* M` at `x : M` where `(s.map σ).eval x ≠ 0`. -/
private noncomputable def locAwayEvalHom {K₀ M : Type*} [Field K₀] [Field M]
    (s : Polynomial K₀) (σ : K₀ →+* M) (x : M) (hsx : (s.map σ).eval x ≠ 0) :
    Localization.Away s →+* M :=
  IsLocalization.Away.lift s
    (g := Polynomial.eval₂RingHom σ x)
    (IsUnit.mk0 _ (by rwa [Polynomial.coe_eval₂RingHom, ← Polynomial.eval_map]))

private lemma locAwayEvalHom_algebraMap {K₀ M : Type*} [Field K₀] [Field M]
    (s : Polynomial K₀) (σ : K₀ →+* M) (x : M) (hsx : (s.map σ).eval x ≠ 0) (P : Polynomial K₀) :
    locAwayEvalHom s σ x hsx (algebraMap (Polynomial K₀) (Localization.Away s) P) =
      (P.map σ).eval x := by
  dsimp only [locAwayEvalHom]
  rw [IsLocalization.Away.lift_eq, Polynomial.coe_eval₂RingHom, ← Polynomial.eval_map]

private lemma locAwayEvalHom_const {K₀ M : Type*} [Field K₀] [Field M]
    (s : Polynomial K₀) (σ : K₀ →+* M) (x : M) (hsx : (s.map σ).eval x ≠ 0) (c : K₀) :
    locAwayEvalHom s σ x hsx (algebraMap K₀ (Localization.Away s) c) = σ c := by
  rw [IsScalarTower.algebraMap_apply K₀ (Polynomial K₀) (Localization.Away s),
    locAwayEvalHom_algebraMap]
  simp

private lemma locAwayEvalHom_invSelf {K₀ M : Type*} [Field K₀] [Field M]
    (s : Polynomial K₀) (σ : K₀ →+* M) (x : M) (hsx : (s.map σ).eval x ≠ 0) :
    locAwayEvalHom s σ x hsx (IsLocalization.Away.invSelf (S := Localization.Away s) s) =
      ((s.map σ).eval x)⁻¹ := by
  have h1 : locAwayEvalHom s σ x hsx (algebraMap (Polynomial K₀) (Localization.Away s) s *
      IsLocalization.Away.invSelf (S := Localization.Away s) s) = 1 := by
    rw [IsLocalization.Away.mul_invSelf, map_one]
  rw [map_mul, locAwayEvalHom_algebraMap] at h1
  exact (inv_eq_of_mul_eq_one_right h1).symm

/-- Any nonzero element of `Localization.Away s` vanishes at only finitely many points `x ∈ K₀`. -/
private lemma locAway_nonzero_finite_roots {K₀ : Type*} [Field K₀]
    (s : Polynomial K₀) (z : Localization.Away s) (hz : z ≠ 0) :
    ∃ S : Finset K₀, ∀ x : K₀, (hsx : s.eval x ≠ 0) →
      locAwayEvalHom s (RingHom.id K₀) x (by simpa using hsx) z = 0 → x ∈ S := by
  classical
  obtain ⟨n, P, hP⟩ := IsLocalization.Away.surj s z
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hP
    apply hz
    have hu : IsUnit (algebraMap (Polynomial K₀) (Localization.Away s) s ^ n) :=
      IsLocalization.Away.algebraMap_pow_isUnit s n
    exact hu.mul_left_eq_zero.mp hP
  refine ⟨P.roots.toFinset, fun x hsx hzx => ?_⟩
  have hmul := congrArg (locAwayEvalHom s (RingHom.id K₀) x (by simpa using hsx)) hP
  rw [map_mul, hzx, zero_mul, locAwayEvalHom_algebraMap, Polynomial.map_id] at hmul
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr hmul.symm)

/-- On `O_w`, any `K₀`-bivariate polynomial evaluated at `w x ≤ 1, w y ≤ 1` has `w ≤ 1`. -/
private lemma bivar_poly_w_le1
    {K₀ Hs : Type u} [Field K₀] [Field Hs] {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation Hs Γw) (σ : K₀ →+* Hs) (htriv : ∀ c : K₀, c ≠ 0 → w (σ c) = 1)
    (P : Polynomial (Polynomial K₀)) {x y : Hs} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    w (bivarEval (bivarMap σ P) x y) ≤ 1 := by
  rw [bivarEval_map, Polynomial.eval_eq_sum, Polynomial.sum_def]
  have hpoly1 : ∀ Q : Polynomial K₀, w ((Q.map σ).eval y) ≤ 1 := by
    intro Q
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    have hS : ∀ s : Finset ℕ, w (∑ j ∈ s, (Q.map σ).coeff j * y ^ j) ≤ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.sum_insert hj]
        refine (w.map_add _ _).trans (max_le ?_ ih)
        rw [Valuation.map_mul, Valuation.map_pow, Polynomial.coeff_map]
        have hc : w (σ (Q.coeff j)) ≤ 1 := by
          by_cases h0 : Q.coeff j = 0
          · rw [h0, map_zero, Valuation.map_zero]; exact zero_le
          · exact (htriv _ h0).le
        exact mul_le_one' hc (pow_le_one' hy j)
    exact hS _
  have hS : ∀ s : Finset ℕ,
      w (∑ j ∈ s, (P.map (Polynomial.eval₂RingHom σ y)).coeff j * x ^ j) ≤ 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      refine (w.map_add _ _).trans (max_le ?_ ih)
      rw [Valuation.map_mul, Valuation.map_pow, Polynomial.coeff_map, Polynomial.coe_eval₂RingHom,
        ← Polynomial.eval_map]
      exact mul_le_one' (hpoly1 (P.coeff j)) (pow_le_one' hx j)
  exact hS _

/-- Univariate `w`-continuity of `K₀`-polynomials around standard points `σ c`. -/
private lemma univar_poly_w_diff_lt1
    {K₀ Hs : Type u} [Field K₀] [Field Hs] {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation Hs Γw) (σ : K₀ →+* Hs) (htriv : ∀ c : K₀, c ≠ 0 → w (σ c) = 1)
    (Q : Polynomial K₀) {c : K₀} {ε : Hs} (hε : w ε < 1) :
    w ((Q.map σ).eval (σ c + ε) - σ (Q.eval c)) < 1 := by
  have hc_le : w (σ c) ≤ 1 := by
    by_cases h0 : c = 0
    · subst h0; simp
    · exact (htriv c h0).le
  have hy_le : w (σ c + ε) ≤ 1 := (w.map_add _ _).trans (max_le hc_le hε.le)
  have hpow : ∀ n : ℕ, w ((σ c + ε) ^ n - σ c ^ n) < 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsp : (σ c + ε) ^ (n + 1) - σ c ^ (n + 1) =
          ((σ c + ε) ^ n - σ c ^ n) * (σ c + ε) + σ c ^ n * ε := by ring
      rw [hsp]
      refine (w.map_add _ _).trans_lt (max_lt ?_ ?_)
      · rw [Valuation.map_mul]
        calc w ((σ c + ε) ^ n - σ c ^ n) * w (σ c + ε)
            ≤ w ((σ c + ε) ^ n - σ c ^ n) * 1 := mul_le_mul_of_nonneg_left hy_le zero_le
          _ = w ((σ c + ε) ^ n - σ c ^ n) := mul_one _
          _ < 1 := ih
      · rw [Valuation.map_mul, Valuation.map_pow]
        calc w (σ c) ^ n * w ε ≤ 1 * w ε := mul_le_mul_of_nonneg_right (pow_le_one' hc_le n) zero_le
          _ = w ε := one_mul _
          _ < 1 := hε
  induction Q using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ =>
    have hsp : ((q₁ + q₂).map σ).eval (σ c + ε) - σ ((q₁ + q₂).eval c) =
        ((q₁.map σ).eval (σ c + ε) - σ (q₁.eval c)) +
        ((q₂.map σ).eval (σ c + ε) - σ (q₂.eval c)) := by
      simp only [Polynomial.map_add, Polynomial.eval_add, map_add]; ring
    rw [hsp]; exact (w.map_add _ _).trans_lt (max_lt ih₁ ih₂)
  | monomial n d =>
    simp only [Polynomial.map_monomial, Polynomial.eval_monomial, map_mul, map_pow]
    have hsp : σ d * (σ c + ε) ^ n - σ d * σ c ^ n = σ d * ((σ c + ε) ^ n - σ c ^ n) := by ring
    rw [hsp, Valuation.map_mul]
    have hd_le : w (σ d) ≤ 1 := by
      by_cases h0 : d = 0
      · subst h0; simp
      · exact (htriv d h0).le
    calc w (σ d) * w ((σ c + ε) ^ n - σ c ^ n)
        ≤ 1 * w ((σ c + ε) ^ n - σ c ^ n) := mul_le_mul_of_nonneg_right hd_le zero_le
      _ = w ((σ c + ε) ^ n - σ c ^ n) := one_mul _
      _ < 1 := hpow n

/-- Bivariate `w`-continuity of `K₀`-polynomials around `(σ c₁, σ c₂)`. -/
private lemma bivar_poly_w_diff_lt1
    {K₀ Hs : Type u} [Field K₀] [Field Hs] {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation Hs Γw) (σ : K₀ →+* Hs) (htriv : ∀ c : K₀, c ≠ 0 → w (σ c) = 1)
    (P : Polynomial (Polynomial K₀)) {c₁ c₂ : K₀} {ε₁ ε₂ : Hs}
    (hε₁ : w ε₁ < 1) (hε₂ : w ε₂ < 1) :
    w (bivarEval (bivarMap σ P) (σ c₁ + ε₁) (σ c₂ + ε₂) - σ (bivarEval P c₁ c₂)) < 1 := by
  have hc₁_le : w (σ c₁) ≤ 1 := by
    by_cases h0 : c₁ = 0
    · subst h0; simp
    · exact (htriv c₁ h0).le
  have hx_le : w (σ c₁ + ε₁) ≤ 1 := (w.map_add _ _).trans (max_le hc₁_le hε₁.le)
  have hpow₁ : ∀ n : ℕ, w ((σ c₁ + ε₁) ^ n - σ c₁ ^ n) < 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsp : (σ c₁ + ε₁) ^ (n + 1) - σ c₁ ^ (n + 1) =
          ((σ c₁ + ε₁) ^ n - σ c₁ ^ n) * (σ c₁ + ε₁) + σ c₁ ^ n * ε₁ := by ring
      rw [hsp]
      refine (w.map_add _ _).trans_lt (max_lt ?_ ?_)
      · rw [Valuation.map_mul]
        calc w ((σ c₁ + ε₁) ^ n - σ c₁ ^ n) * w (σ c₁ + ε₁)
            ≤ w ((σ c₁ + ε₁) ^ n - σ c₁ ^ n) * 1 := mul_le_mul_of_nonneg_left hx_le zero_le
          _ = w ((σ c₁ + ε₁) ^ n - σ c₁ ^ n) := mul_one _
          _ < 1 := ih
      · rw [Valuation.map_mul, Valuation.map_pow]
        calc w (σ c₁) ^ n * w ε₁ ≤ 1 * w ε₁ := mul_le_mul_of_nonneg_right (pow_le_one' hc₁_le n) zero_le
          _ = w ε₁ := one_mul _
          _ < 1 := hε₁
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    have hsp : bivarEval (bivarMap σ (p₁ + p₂)) (σ c₁ + ε₁) (σ c₂ + ε₂) - σ (bivarEval (p₁ + p₂) c₁ c₂) =
        (bivarEval (bivarMap σ p₁) (σ c₁ + ε₁) (σ c₂ + ε₂) - σ (bivarEval p₁ c₁ c₂)) +
        (bivarEval (bivarMap σ p₂) (σ c₁ + ε₁) (σ c₂ + ε₂) - σ (bivarEval p₂ c₁ c₂)) := by
      rw [bivarEval_map, bivarEval_map, bivarEval_map]
      simp only [bivarEval, Polynomial.map_add, Polynomial.eval_add, map_add]; ring
    rw [hsp]; exact (w.map_add _ _).trans_lt (max_lt ih₁ ih₂)
  | monomial n q =>
    rw [bivarEval_map]
    simp only [bivarEval, Polynomial.map_monomial, Polynomial.eval_monomial,
      Polynomial.coe_eval₂RingHom, Polynomial.coe_evalRingHom, ← Polynomial.eval_map, map_mul, map_pow]
    have hsp : (q.map σ).eval (σ c₂ + ε₂) * (σ c₁ + ε₁) ^ n - σ (q.eval c₂) * σ c₁ ^ n =
        ((q.map σ).eval (σ c₂ + ε₂) - σ (q.eval c₂)) * (σ c₁ + ε₁) ^ n +
        σ (q.eval c₂) * ((σ c₁ + ε₁) ^ n - σ c₁ ^ n) := by ring
    rw [hsp]
    refine (w.map_add _ _).trans_lt (max_lt ?_ ?_)
    · rw [Valuation.map_mul, Valuation.map_pow]
      calc w ((q.map σ).eval (σ c₂ + ε₂) - σ (q.eval c₂)) * w (σ c₁ + ε₁) ^ n
          ≤ w ((q.map σ).eval (σ c₂ + ε₂) - σ (q.eval c₂)) * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one' hx_le n) zero_le
        _ = w ((q.map σ).eval (σ c₂ + ε₂) - σ (q.eval c₂)) := mul_one _
        _ < 1 := univar_poly_w_diff_lt1 w σ htriv q hε₂
    · rw [Valuation.map_mul]
      have hqc_le : w (σ (q.eval c₂)) ≤ 1 := by
        by_cases h0 : q.eval c₂ = 0
        · rw [h0, map_zero, Valuation.map_zero]; exact zero_le
        · exact (htriv _ h0).le
      calc w (σ (q.eval c₂)) * w ((σ c₁ + ε₁) ^ n - σ c₁ ^ n)
          ≤ 1 * w ((σ c₁ + ε₁) ^ n - σ c₁ ^ n) := mul_le_mul_of_nonneg_right hqc_le zero_le
        _ = w ((σ c₁ + ε₁) ^ n - σ c₁ ^ n) := one_mul _
        _ < 1 := hpow₁ n

/-- Local `w`-continuity for quotients whose denominators are `w`-units near a standard point. -/
private lemma w_div_diff_lt1
    {Hs : Type u} [Field Hs] {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (w : Valuation Hs Γw) {a a₀ b b₀ : Hs}
    (ha₀ : w a₀ ≤ 1) (hb₀ : w b₀ = 1) (hda : w (a - a₀) < 1) (hdb : w (b - b₀) < 1) :
    b ≠ 0 ∧ w (a / b - a₀ / b₀) < 1 := by
  have hb₀_ne : b₀ ≠ 0 := (Valuation.ne_zero_iff w).mp (by rw [hb₀]; exact one_ne_zero)
  have hwb : w b = 1 := by
    have hsp : b = b₀ + (b - b₀) := by ring
    rw [hsp, w.map_add_of_distinct_val (hdb.trans_eq hb₀.symm).ne',
      max_eq_left (hdb.trans_eq hb₀.symm).le, hb₀]
  have hb_ne : b ≠ 0 := (Valuation.ne_zero_iff w).mp (by rw [hwb]; exact one_ne_zero)
  refine ⟨hb_ne, ?_⟩
  have hsp : a / b - a₀ / b₀ = ((a - a₀) * b₀ - a₀ * (b - b₀)) / (b * b₀) := by
    field_simp [hb_ne, hb₀_ne]; ring
  rw [hsp, map_div₀, Valuation.map_mul, hwb, hb₀, mul_one, div_one]
  refine (w.map_sub _ _).trans_lt (max_lt ?_ ?_)
  · rw [Valuation.map_mul, hb₀, mul_one]; exact hda
  · rw [Valuation.map_mul]
    calc w a₀ * w (b - b₀) ≤ 1 * w (b - b₀) := mul_le_mul_of_nonneg_right ha₀ zero_le
      _ = w (b - b₀) := one_mul _
      _ < 1 := hdb

/-- Helper: polynomial `u * R(u)` has `vK`-valuation `< vK tK ^ M` for `vK u ≤ vK tK ^ N'`. -/
private lemma poly_mul_X_val_lt_tpow_w10
    {K₀ : Type u} [Field K₀] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (vK : Valuation K₀ Γ₀) {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ k : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ k : ValGroup Γ₀))
    (R : Polynomial K₀) (M : ℕ) :
    ∃ N' : ℕ, ∀ u : K₀, vK u ≤ vK tK ^ N' → vK (u * R.eval u) < vK tK ^ M := by
  obtain ⟨B, _, hB⟩ := exists_common_val_bound_w10 vK htK0 htK1 hgen R.support R.coeff
  let N' : ℕ := (-B).toNat + M + 1
  refine ⟨N', fun u hvu => ?_⟩
  have hvu_le1 : vK u ≤ 1 := hvu.trans (pow_le_one' htK1.le N')
  have hRle : vK (R.eval u) ≤ (((Units.mk0 (vK tK) htK0) ^ B : ValGroup Γ₀) : Γ₀) := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    have hS : ∀ S : Finset ℕ, (∀ j ∈ S, j ∈ R.support) →
        vK (∑ j ∈ S, R.coeff j * u ^ j) ≤ (((Units.mk0 (vK tK) htK0) ^ B : ValGroup Γ₀) : Γ₀) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | insert j S hj ih =>
        intro hmem
        rw [Finset.sum_insert hj]
        refine (vK.map_add _ _).trans (max_le ?_ (ih fun i hi => hmem i (Finset.mem_insert_of_mem hi)))
        rw [Valuation.map_mul, Valuation.map_pow]
        calc vK (R.coeff j) * vK u ^ j
            ≤ (((Units.mk0 (vK tK) htK0) ^ B : ValGroup Γ₀) : Γ₀) * 1 :=
              mul_le_mul (hB j (hmem j (Finset.mem_insert_self j S))) (pow_le_one' hvu_le1 j) zero_le zero_le
          _ = (((Units.mk0 (vK tK) htK0) ^ B : ValGroup Γ₀) : Γ₀) := mul_one _
    exact hS R.support fun _ h => h
  rw [Valuation.map_mul]
  have hmul : vK u * vK (R.eval u) ≤
      vK tK ^ N' * (((Units.mk0 (vK tK) htK0) ^ B : ValGroup Γ₀) : Γ₀) :=
    mul_le_mul hvu hRle zero_le zero_le
  refine hmul.trans_lt ?_
  have hcomb : vK tK ^ N' * (((Units.mk0 (vK tK) htK0) ^ B : ValGroup Γ₀) : Γ₀) =
      (((Units.mk0 (vK tK) htK0) ^ ((N' : ℤ) + B) : ValGroup Γ₀) : Γ₀) := by
    have h1 : (Units.mk0 (vK tK) htK0) ^ N' * (Units.mk0 (vK tK) htK0) ^ B =
        (Units.mk0 (vK tK) htK0) ^ ((N' : ℤ) + B) := by rw [← zpow_natCast, ← zpow_add]
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h1
  rw [hcomb, ← Valuation.map_pow, val_pow_t_eq_zpow_w10 vK htK0 M]
  exact zpow_val_lt_w10 vK htK0 htK1 (show (M : ℤ) < (N' : ℤ) + B by dsimp only [N']; omega)

/-- Helper: rational tail `u * S(u) / Qt(u)` (`Qt(0) ≠ 0`) has `vK`-val `< vK tK ^ M` for small `u`. -/
private lemma rat_tail_val_lt_tpow_w10
    {K₀ : Type u} [Field K₀] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (vK : Valuation K₀ Γ₀) {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ k : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ k : ValGroup Γ₀))
    (S Qt : Polynomial K₀) (hQt0 : Qt.coeff 0 ≠ 0) (M : ℕ) :
    ∃ N' : ℕ, ∀ u : K₀, vK u ≤ vK tK ^ N' →
      Qt.eval u ≠ 0 ∧ vK (u * (S.eval u / Qt.eval u)) < vK tK ^ M := by
  have hsub0 : (Qt - Polynomial.C (Qt.coeff 0)).coeff 0 = 0 := by simp
  obtain ⟨Qt_tail, hQt_tail⟩ := Polynomial.X_dvd_iff.mpr hsub0
  have hQt_split : Qt = Polynomial.C (Qt.coeff 0) + Polynomial.X * Qt_tail := by linear_combination hQt_tail
  obtain ⟨m0, hm0⟩ := hgen (Qt.coeff 0) hQt0
  let M_q : ℕ := m0.toNat + 1
  obtain ⟨N₁, hN₁⟩ := poly_mul_X_val_lt_tpow_w10 vK htK0 htK1 hgen Qt_tail M_q
  let M_s : ℕ := M + m0.toNat + 1
  obtain ⟨N₂, hN₂⟩ := poly_mul_X_val_lt_tpow_w10 vK htK0 htK1 hgen S M_s
  refine ⟨max N₁ N₂, fun u hu => ?_⟩
  have hu1 : vK u ≤ vK tK ^ N₁ := hu.trans (by
    rw [← Valuation.map_pow, ← Valuation.map_pow, val_pow_t_eq_zpow_w10 vK htK0, val_pow_t_eq_zpow_w10 vK htK0]
    exact zpow_val_le_w10 vK htK0 htK1 (by exact_mod_cast le_max_left N₁ N₂))
  have hu2 : vK u ≤ vK tK ^ N₂ := hu.trans (by
    rw [← Valuation.map_pow, ← Valuation.map_pow, val_pow_t_eq_zpow_w10 vK htK0, val_pow_t_eq_zpow_w10 vK htK0]
    exact zpow_val_le_w10 vK htK0 htK1 (by exact_mod_cast le_max_right N₁ N₂))
  have htail_lt : vK (u * Qt_tail.eval u) < vK (Qt.coeff 0) := by
    refine (hN₁ u hu1).trans_le ?_
    rw [hm0, ← Valuation.map_pow, val_pow_t_eq_zpow_w10 vK htK0]
    exact zpow_val_le_w10 vK htK0 htK1 (by dsimp only [M_q]; omega)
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
  refine (mul_lt_mul_of_pos_right hS_lt hpos_inv).trans_le ?_
  rw [hm0, ← Valuation.map_pow, val_pow_t_eq_zpow_w10 vK htK0 M_s,
    ← Valuation.map_pow, val_pow_t_eq_zpow_w10 vK htK0 M]
  have hcomb : (((Units.mk0 (vK tK) htK0) ^ (M_s : ℤ) : ValGroup Γ₀) : Γ₀) *
      ((((Units.mk0 (vK tK) htK0) ^ m0 : ValGroup Γ₀) : Γ₀)⁻¹) =
      (((Units.mk0 (vK tK) htK0) ^ ((M_s : ℤ) - m0) : ValGroup Γ₀) : Γ₀) := by
    have h1 : ((Units.mk0 (vK tK) htK0) ^ (M_s : ℤ) : ValGroup Γ₀) *
        ((Units.mk0 (vK tK) htK0) ^ m0)⁻¹ =
        (Units.mk0 (vK tK) htK0) ^ ((M_s : ℤ) - m0) := by rw [← zpow_neg, ← zpow_add, sub_eq_add_neg]
    exact_mod_cast h1
  rw [hcomb]
  exact zpow_val_le_w10 vK htK0 htK1 (by dsimp only [M_s]; omega)

/-- Near any regular center `c₁ ∈ K₀`, there exists `x₀ = c₁ + tK^M` avoiding any finite set `S_bad`
while staying `vK`-close to `c₁` on any finite family of regular rational functions `P j / Q j`. -/
private lemma exists_nearby_avoiding_finset_rat_close
    {K₀ : Type u} [Field K₀] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (vK : Valuation K₀ Γ₀) {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ k : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ k : ValGroup Γ₀))
    (c₁ : K₀) (S_bad : Finset K₀)
    {m : ℕ} (P Q : Fin m → Polynomial K₀) (hQc : ∀ j, (Q j).eval c₁ ≠ 0) (M_ball : Fin m → ℕ) :
    ∃ x₀ : K₀, x₀ ∉ S_bad ∧ (∀ j, (Q j).eval x₀ ≠ 0) ∧
      ∀ j, vK ((P j).eval x₀ / (Q j).eval x₀ - (P j).eval c₁ / (Q j).eval c₁) < vK tK ^ (M_ball j) := by
  classical
  -- Avoid `S_bad`: pick `N_s` so `vK (tK ^ N_s) < vK (r - c₁)` for all `r ∈ S_bad` with `r ≠ c₁`
  have hS_avoid : ∃ N_s : ℕ, ∀ M : ℕ, N_s ≤ M → c₁ + tK ^ M ∉ S_bad := by
    induction S_bad using Finset.induction_on with
    | empty => exact ⟨1, fun _ _ h => Finset.notMem_empty _ h⟩
    | @insert r s _ ih =>
      obtain ⟨N₁, hN₁⟩ := ih
      by_cases hrc : r = c₁
      · refine ⟨N₁, fun M hM hmem => ?_⟩
        rcases Finset.mem_insert.mp hmem with heq | hs
        · rw [hrc] at heq
          exact pow_ne_zero M ((Valuation.ne_zero_iff vK).mp htK0) (by linear_combination heq)
        · exact hN₁ M hM hs
      · obtain ⟨k, hk⟩ := hgen (r - c₁) (sub_ne_zero.mpr hrc)
        let N₂ : ℕ := max N₁ (k.toNat + 1)
        refine ⟨N₂, fun M hM hmem => ?_⟩
        rcases Finset.mem_insert.mp hmem with heq | hs
        · have hsub : tK ^ M = r - c₁ := by linear_combination heq
          have hv_lt : vK (tK ^ M) < vK (r - c₁) := by
            rw [val_pow_t_eq_zpow_w10 vK htK0 M, hk]
            exact zpow_val_lt_w10 vK htK0 htK1 (by
              have : k.toNat + 1 ≤ M := (le_max_right _ _).trans hM
              omega)
          exact hv_lt.ne (congrArg vK hsub)
        · exact hN₁ M ((le_max_left _ _).trans hM) hs
  obtain ⟨N_s, hN_s⟩ := hS_avoid
  -- For each `j`, write `(P j (c₁ + U) * Q j c₁ - P j c₁ * Q j (c₁ + U)) = U * S_j(U)`
  have hN_each : ∀ j : Fin m, ∃ N' : ℕ, ∀ u : K₀, vK u ≤ vK tK ^ N' →
      (Q j).eval (c₁ + u) ≠ 0 ∧
      vK ((P j).eval (c₁ + u) / (Q j).eval (c₁ + u) - (P j).eval c₁ / (Q j).eval c₁) <
        vK tK ^ (M_ball j) := by
    intro j
    let Ps : Polynomial K₀ := (P j).comp (Polynomial.C c₁ + Polynomial.X)
    let Qs : Polynomial K₀ := (Q j).comp (Polynomial.C c₁ + Polynomial.X)
    let num : Polynomial K₀ :=
      Ps * Polynomial.C ((Q j).eval c₁) - Polynomial.C ((P j).eval c₁) * Qs
    have hnum0 : num.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp [num, Ps, Qs, Polynomial.eval_comp]
    obtain ⟨Sj, hSj⟩ := Polynomial.X_dvd_iff.mpr hnum0
    let den : Polynomial K₀ := Qs * Polynomial.C ((Q j).eval c₁)
    have hden0 : den.coeff 0 ≠ 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp only [den, Qs, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, add_zero]
      exact mul_ne_zero (hQc j) (hQc j)
    obtain ⟨N', hN'⟩ := rat_tail_val_lt_tpow_w10 vK htK0 htK1 hgen Sj den hden0 (M_ball j)
    refine ⟨N', fun u hu => ?_⟩
    obtain ⟨hden_ne, hval_lt⟩ := hN' u hu
    have hQs_ne : (Q j).eval (c₁ + u) ≠ 0 := by
      intro h0
      apply hden_ne
      simp [den, Qs, Polynomial.eval_comp, h0]
    refine ⟨hQs_ne, ?_⟩
    have hdiff_eq : (P j).eval (c₁ + u) / (Q j).eval (c₁ + u) - (P j).eval c₁ / (Q j).eval c₁ =
        u * (Sj.eval u / den.eval u) := by
      have hnum_u : num.eval u = u * Sj.eval u := by rw [hSj, Polynomial.eval_mul, Polynomial.eval_X]
      have hnum_eval : num.eval u =
          (P j).eval (c₁ + u) * (Q j).eval c₁ - (P j).eval c₁ * (Q j).eval (c₁ + u) := by
        simp [num, Ps, Qs, Polynomial.eval_comp]
      have hden_eval : den.eval u = (Q j).eval (c₁ + u) * (Q j).eval c₁ := by
        simp [den, Qs, Polynomial.eval_comp]
      rw [← mul_div_assoc, ← hnum_u, hnum_eval, hden_eval]
      field_simp [hQs_ne, hQc j]
    rwa [hdiff_eq]
  choose N_j hN_j using hN_each
  let M : ℕ := max N_s (Finset.univ.sup N_j)
  refine ⟨c₁ + tK ^ M, hN_s M (le_max_left _ _), ?_, ?_⟩
  · intro j
    have hle : vK (tK ^ M) ≤ vK tK ^ (N_j j) := by
      rw [val_pow_t_eq_zpow_w10 vK htK0, ← Valuation.map_pow, val_pow_t_eq_zpow_w10 vK htK0]
      exact zpow_val_le_w10 vK htK0 htK1 (by
        exact_mod_cast (Finset.le_sup (f := N_j) (Finset.mem_univ j)).trans (le_max_right _ _))
    exact (hN_j j (tK ^ M) hle).1
  · intro j
    have hle : vK (tK ^ M) ≤ vK tK ^ (N_j j) := by
      rw [val_pow_t_eq_zpow_w10 vK htK0, ← Valuation.map_pow, val_pow_t_eq_zpow_w10 vK htK0]
      exact zpow_val_le_w10 vK htK0 htK1 (by
        exact_mod_cast (Finset.le_sup (f := N_j) (Finset.mem_univ j)).trans (le_max_right _ _))
    exact (hN_j j (tK ^ M) hle).2

/-- Helper: `SeparableAdditiveOp.map σ` commutes with `σ` on `K₀`. -/
private lemma additiveOp_map_eval_σ {K₀ M : Type*} [Field K₀] [Field M]
    (L : SeparableAdditiveOp K₀) (p : ℕ) (σ : K₀ →+* M) (x : K₀) :
    (L.map σ).eval p (σ x) = σ (L.eval p x) := by
  unfold SeparableAdditiveOp.map SeparableAdditiveOp.eval
  rw [map_add, map_pow, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => by rw [map_mul, map_pow]

/-- **Normal-Form Case 1 (`w x = 1, w y = 1, w(1 + x) = 1`):** standard specialization + `w`-Hensel! -/
private lemma m04_case_unit_unit
    {K₀ Hs : Type u} [Field K₀] [Field Hs]
    {ΓHs : Type v} [LinearOrderedCommGroupWithZero ΓHs]
    (vHs : Valuation Hs ΓHs) [HenselianLocalRing (ValRing vHs)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP Hs p]
    {tHs : Hs} (htHs0 : vHs tHs ≠ 0) (htHs_lt : Units.mk0 (vHs tHs) htHs0 < 1)
    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    (σ : K₀ →+* Hs)
    (htriv : ∀ c : K₀, c ≠ 0 → stdCoarsen vHs htHs0 htHs_lt hγ_max (σ c) = 1)
    (hres : ∀ a : Hs, stdCoarsen vHs htHs0 htHs_lt hγ_max a ≤ 1 →
      ∃ c : K₀, stdCoarsen vHs htHs0 htHs_lt hγ_max (a - σ c) < 1)
    {k : ℕ} (L : Fin k → SeparableAdditiveOp K₀)
    (P : Fin k → Polynomial (Polynomial K₀)) (a b c : Fin k → ℕ)
    (hK : ∀ x y : K₀, x ≠ 0 → y ≠ 0 → 1 + x ≠ 0 →
      ∃ i : Fin k, ∃ z : K₀,
        (L i).eval p z = bivarEval (P i) x y / (x ^ (c i) * (1 + x) ^ (a i) * y ^ (b i)))
    {x y : Hs} (hwx : stdCoarsen vHs htHs0 htHs_lt hγ_max x = 1)
    (hw1x : stdCoarsen vHs htHs0 htHs_lt hγ_max (1 + x) = 1)
    (hwy : stdCoarsen vHs htHs0 htHs_lt hγ_max y = 1) :
    ∃ i : Fin k, ∃ z : Hs,
      ((L i).map σ).eval p z =
        bivarEval (bivarMap σ (P i)) x y / (x ^ (c i) * (1 + x) ^ (a i) * y ^ (b i)) := by
  let w := stdCoarsen vHs htHs0 htHs_lt hγ_max
  have : HenselianLocalRing (ValRing w) := henselianLocalRing_stdCoarsen vHs htHs0 htHs_lt hγ_max
  obtain ⟨c₁, hc₁⟩ := hres x hwx.le
  obtain ⟨c₂, hc₂⟩ := hres y hwy.le
  let ε₁ : Hs := x - σ c₁
  let ε₂ : Hs := y - σ c₂
  have hx_eq : x = σ c₁ + ε₁ := by dsimp only [ε₁]; ring
  have hy_eq : y = σ c₂ + ε₂ := by dsimp only [ε₂]; ring
  have hc₁_ne : c₁ ≠ 0 := by
    intro h0; subst h0; rw [map_zero, sub_zero] at hc₁; exact hc₁.ne hwx
  have hc₂_ne : c₂ ≠ 0 := by
    intro h0; subst h0; rw [map_zero, sub_zero] at hc₂; exact hc₂.ne hwy
  have h1c₁_ne : 1 + c₁ ≠ 0 := by
    intro h0
    have hdiff : 1 + x = ε₁ := by
      have : σ (1 + c₁) = 0 := by rw [h0, map_zero]
      rw [map_add, map_one] at this
      dsimp only [ε₁]; linear_combination this
    rw [hdiff] at hw1x
    exact hc₁.ne hw1x
  obtain ⟨i, z₀, hz₀⟩ := hK c₁ c₂ hc₁_ne hc₂_ne h1c₁_ne
  let den_Hs : Hs := x ^ (c i) * (1 + x) ^ (a i) * y ^ (b i)
  let den_K : K₀ := c₁ ^ (c i) * (1 + c₁) ^ (a i) * c₂ ^ (b i)
  have hdenK_ne : den_K ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc₁_ne) (pow_ne_zero _ h1c₁_ne)) (pow_ne_zero _ hc₂_ne)
  have hnum_diff : w (bivarEval (bivarMap σ (P i)) x y - σ (bivarEval (P i) c₁ c₂)) < 1 := by
    rw [hx_eq, hy_eq]
    exact bivar_poly_w_diff_lt1 w σ htriv (P i) hc₁ hc₂
  have hden_diff : w (den_Hs - σ den_K) < 1 := by
    let Qden : Polynomial (Polynomial K₀) :=
      Polynomial.C (Polynomial.X ^ (b i)) *
        (Polynomial.X ^ (c i) * (1 + Polynomial.X) ^ (a i))
    have hQHs : bivarEval (bivarMap σ Qden) (σ c₁ + ε₁) (σ c₂ + ε₂) = den_Hs := by
      rw [bivarEval_map, ← hx_eq, ← hy_eq]
      dsimp only [Qden, den_Hs]
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_add, Polynomial.map_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_pow, Polynomial.eval₂_X]
      ring
    have hQK : bivarEval Qden c₁ c₂ = den_K := by
      dsimp only [Qden, bivarEval, den_K]
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_add, Polynomial.map_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one,
        Polynomial.coe_evalRingHom]
      ring
    rw [← hQHs, ← hQK]
    exact bivar_poly_w_diff_lt1 w σ htriv Qden hc₁ hc₂
  have ha₀ : w (σ (bivarEval (P i) c₁ c₂)) ≤ 1 := by
    by_cases h0 : bivarEval (P i) c₁ c₂ = 0
    · rw [h0, map_zero, Valuation.map_zero]; exact zero_le
    · exact (htriv _ h0).le
  have hdiff_tot : w (bivarEval (bivarMap σ (P i)) x y / den_Hs - σ (bivarEval (P i) c₁ c₂ / den_K)) < 1 := by
    rw [map_div₀]
    exact (w_div_diff_lt1 w ha₀ (htriv den_K hdenK_ne) hnum_diff hden_diff).2
  obtain ⟨u, _, hu⟩ := coarse_henselian_additive_maxIdeal_surj w p σ htriv (L i) hdiff_tot
  refine ⟨i, σ z₀ + u, ?_⟩
  rw [((L i).map σ).eval_add p, additiveOp_map_eval_σ, hz₀, hu]
  dsimp only [den_Hs, den_K]
  ring

/-- **Normal-Form Case 2 (`w y < 1, w x ≤ 1, w(1 + x) = 1`, and `∀ i, w y < w x ^ (c i)`):**
Covers BOTH `(w x = 1, w y < 1)` AND the deep non-Archimedean regime `(w x < 1, w y < w x ^ c_max)`! -/
private lemma m04_case_y_dominates_x
    {K₀ Hs : Type u} [Field K₀] [Field Hs]
    {Γ₀ ΓHs : Type v} [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero ΓHs]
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
    (P : Fin k → Polynomial (Polynomial K₀)) (a b c : Fin k → ℕ)
    (hK : ∀ x y : K₀, x ≠ 0 → y ≠ 0 → 1 + x ≠ 0 →
      ∃ i : Fin k, ∃ z : K₀,
        (L i).eval p z = bivarEval (P i) x y / (x ^ (c i) * (1 + x) ^ (a i) * y ^ (b i)))
    {x y : Hs} (hx_ne : x ≠ 0) (hy_ne : y ≠ 0)
    (hwx_le : stdCoarsen vHs htHs0 htHs_lt hγ_max x ≤ 1)
    (hw1x : stdCoarsen vHs htHs0 htHs_lt hγ_max (1 + x) = 1)
    (hwy_lt : stdCoarsen vHs htHs0 htHs_lt hγ_max y < 1)
    (hdom : ∀ i : Fin k, stdCoarsen vHs htHs0 htHs_lt hγ_max y <
      stdCoarsen vHs htHs0 htHs_lt hγ_max x ^ (c i)) :
    ∃ i : Fin k, ∃ z : Hs,
      ((L i).map σ).eval p z =
        bivarEval (bivarMap σ (P i)) x y / (x ^ (c i) * (1 + x) ^ (a i) * y ^ (b i)) := by
  classical
  let w := stdCoarsen vHs htHs0 htHs_lt hγ_max
  have : HenselianLocalRing (ValRing w) := henselianLocalRing_stdCoarsen vHs htHs0 htHs_lt hγ_max
  -- Swap `P i` to `Ps i ∈ K₀[X][Y]` so `(Ps i).coeff j : Polynomial K₀` is the coefficient of `Y^j`!
  let Ps : Fin k → Polynomial (Polynomial K₀) := fun i => bivarSwap (P i)
  let sPol : Polynomial K₀ := Polynomial.X * (1 + Polynomial.X)
  have hsPol_ne : sPol ≠ 0 := by
    intro h0
    have hc1 := congrArg (fun f : Polynomial K₀ => f.coeff 1) h0
    simp [sPol] at hc1
  let R := Localization.Away sPol
  have : CharP R p := locAway_charP p hsPol_ne
  -- Embed `q / (X^(c i) * (1 + X)^(a i))` into `R = Localization.Away (X * (1 + X))`!
  let toR (i : Fin k) (q : Polynomial K₀) : R :=
    let d : ℕ := max (c i) (a i)
    algebraMap (Polynomial K₀) R (q * Polynomial.X ^ (d - c i) * (1 + Polynomial.X) ^ (d - a i)) *
      (IsLocalization.Away.invSelf (S := R) sPol) ^ d
  have htoR_eval : ∀ {M : Type u} [Field M] (τ : K₀ →+* M) (u : M) (hu0 : u ≠ 0) (h1u : 1 + u ≠ 0)
      (i : Fin k) (q : Polynomial K₀),
      locAwayEvalHom sPol τ u (by
        simp only [sPol, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_add, Polynomial.map_one,
          Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one]
        exact mul_ne_zero hu0 h1u) (toR i q) =
        (q.map τ).eval u / (u ^ (c i) * (1 + u) ^ (a i)) := by
    intro M _ τ u hu0 h1u i q
    dsimp only [toR]
    rw [map_mul, map_pow, locAwayEvalHom_algebraMap, locAwayEvalHom_invSelf]
    simp only [sPol, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_add,
      Polynomial.map_one, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_one, mul_pow, inv_pow]
    have hc_le : c i ≤ max (c i) (a i) := le_max_left _ _
    have ha_le : a i ≤ max (c i) (a i) := le_max_right _ _
    have hu_sp : u ^ max (c i) (a i) = u ^ (max (c i) (a i) - c i) * u ^ (c i) := by
      rw [← pow_add, Nat.sub_add_cancel hc_le]
    have h1u_sp : (1 + u) ^ max (c i) (a i) = (1 + u) ^ (max (c i) (a i) - a i) * (1 + u) ^ (a i) := by
      rw [← pow_add, Nat.sub_add_cancel ha_le]
    rw [hu_sp, h1u_sp]
    field_simp [pow_ne_zero _ hu0, pow_ne_zero _ h1u]
  -- Split `bivarEval (P i) u v / (u^(c i) * (1 + u)^(a i) * v^(b i))` in powers of `v`!
  let A_R : Fin k → Polynomial R := fun i =>
    ∑ j ∈ Finset.range (b i), Polynomial.monomial (b i - j) (toR i ((Ps i).coeff j))
  let h0_P : Fin k → Polynomial K₀ := fun i => (Ps i).coeff (b i)
  let h0_Q : Fin k → Polynomial K₀ := fun i => Polynomial.X ^ (c i) * (1 + Polynomial.X) ^ (a i)
  let tail_P : Fin k → Polynomial (Polynomial K₀) := fun i =>
    ∑ j ∈ Finset.range ((Ps i).natDegree + 1),
      Polynomial.monomial j ((Ps i).coeff (b i + 1 + j))
  have hA_R0 : ∀ i : Fin k, (A_R i).coeff 0 = 0 := fun i => by
    dsimp only [A_R]
    change (Polynomial.lcoeff R 0) _ = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj_lt : j < b i := Finset.mem_range.mp hj
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (by omega)]
  have hsplit_y : ∀ {M : Type u} [Field M] (τ : K₀ →+* M) (u v : M)
      (hu0 : u ≠ 0) (hv0 : v ≠ 0) (h1u : 1 + u ≠ 0) (i : Fin k),
      bivarEval (bivarMap τ (P i)) u v / (u ^ (c i) * (1 + u) ^ (a i) * v ^ (b i)) =
        ((A_R i).map (locAwayEvalHom sPol τ u (by
          simp only [sPol, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_add,
            Polynomial.map_one, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add,
            Polynomial.eval_one]
          exact mul_ne_zero hu0 h1u))).eval v⁻¹ +
        ((h0_P i).map τ).eval u / ((h0_Q i).map τ).eval u +
        v * (bivarEval (bivarMap τ (tail_P i)) v u / (u ^ (c i) * (1 + u) ^ (a i))) := by
    intro M _ τ u v hu0 hv0 h1u i
    have hsne : (sPol.map τ).eval u ≠ 0 := by
      simp only [sPol, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_add, Polynomial.map_one,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one]
      exact mul_ne_zero hu0 h1u
    have hPs_eval : bivarEval (bivarMap τ (P i)) u v =
        (∑ j ∈ Finset.range (b i), (((Ps i).coeff j).map τ).eval u * v ^ j) +
        (((Ps i).coeff (b i)).map τ).eval u * v ^ (b i) +
        ∑ j ∈ Finset.range ((Ps i).natDegree + 1),
          (((Ps i).coeff (b i + 1 + j)).map τ).eval u * v ^ (b i + 1 + j) := by
      rw [← bivarEval_map_bivarSwap τ (P i) u v]
      change bivarEval (bivarMap τ (Ps i)) v u = _
      rw [bivarEval_map]
      have hdeg : ((Ps i).map (Polynomial.eval₂RingHom τ u)).natDegree < b i + 1 + ((Ps i).natDegree + 1) :=
        Polynomial.natDegree_map_le.trans_lt (by omega)
      rw [Polynomial.eval_eq_sum_range' hdeg, Finset.sum_range_add, Finset.sum_range_succ]
      simp only [Polynomial.coeff_map, Polynomial.coe_eval₂RingHom, ← Polynomial.eval_map]
    have hA_eval : ((A_R i).map (locAwayEvalHom sPol τ u hsne)).eval v⁻¹ *
        (u ^ (c i) * (1 + u) ^ (a i) * v ^ (b i)) =
        ∑ j ∈ Finset.range (b i), (((Ps i).coeff j).map τ).eval u * v ^ j := by
      dsimp only [A_R]
      rw [Polynomial.map_sum]
      change (Polynomial.evalRingHom v⁻¹) _ * _ = _
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < b i := Finset.mem_range.mp hj
      rw [Polynomial.map_monomial, Polynomial.coe_evalRingHom, Polynomial.eval_monomial,
        htoR_eval τ u hu0 h1u i ((Ps i).coeff j), inv_pow]
      have hsp : v ^ (b i) = v ^ j * v ^ (b i - j) := by rw [← pow_add, Nat.add_sub_of_le hj_lt.le]
      rw [hsp]
      field_simp [pow_ne_zero _ hu0, pow_ne_zero _ h1u, pow_ne_zero _ hv0]
    have htail_eval : v * (bivarEval (bivarMap τ (tail_P i)) v u / (u ^ (c i) * (1 + u) ^ (a i))) *
        (u ^ (c i) * (1 + u) ^ (a i) * v ^ (b i)) =
        ∑ j ∈ Finset.range ((Ps i).natDegree + 1),
          (((Ps i).coeff (b i + 1 + j)).map τ).eval u * v ^ (b i + 1 + j) := by
      dsimp only [tail_P]
      rw [bivarEval_map, Polynomial.map_sum]
      change v * ((Polynomial.evalRingHom v) _ / _) * _ = _
      rw [map_sum]
      have hden_ne : u ^ (c i) * (1 + u) ^ (a i) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ hu0) (pow_ne_zero _ h1u)
      have hcancel : v * ((∑ j ∈ Finset.range ((Ps i).natDegree + 1),
          (Polynomial.evalRingHom v) ((Polynomial.monomial j ((Ps i).coeff (b i + 1 + j))).map
            (Polynomial.eval₂RingHom τ u))) / (u ^ (c i) * (1 + u) ^ (a i))) *
          (u ^ (c i) * (1 + u) ^ (a i) * v ^ (b i)) =
          (v ^ (b i) * v) * ∑ j ∈ Finset.range ((Ps i).natDegree + 1),
            (Polynomial.evalRingHom v) ((Polynomial.monomial j ((Ps i).coeff (b i + 1 + j))).map
              (Polynomial.eval₂RingHom τ u)) := by
        field_simp [hden_ne]
      rw [hcancel, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.map_monomial, Polynomial.coe_evalRingHom, Polynomial.eval_monomial,
        Polynomial.coe_eval₂RingHom, ← Polynomial.eval_map]
      have hexp : v ^ (b i + 1 + j) = v ^ (b i) * v * v ^ j := by rw [pow_add, pow_add, pow_one]
      rw [hexp]; ring
    have h0_eval : ((h0_P i).map τ).eval u / ((h0_Q i).map τ).eval u *
        (u ^ (c i) * (1 + u) ^ (a i) * v ^ (b i)) =
        (((Ps i).coeff (b i)).map τ).eval u * v ^ (b i) := by
      dsimp only [h0_P, h0_Q]
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_add,
        Polynomial.map_one, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_add, Polynomial.eval_one]
      field_simp [pow_ne_zero _ hu0, pow_ne_zero _ h1u]
    have hden_tot : u ^ (c i) * (1 + u) ^ (a i) * v ^ (b i) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu0) (pow_ne_zero _ h1u)) (pow_ne_zero _ hv0)
    rw [div_eq_iff hden_tot, add_mul, add_mul, hA_eval, h0_eval, htail_eval, hPs_eval]
  -- Step 1: Run `additiveOp_poly_bottom_up_recurrence` on `A_R i` over `R`!
  have hrec := fun i => additiveOp_poly_bottom_up_recurrence (R := R) p (L i) (A_R i) (hA_R0 i)
  choose Q_cand Rem hQ0 hRem_eq hRem_spec using hrec
  have hbad_fin : ∀ i : Fin k, ∃ S : Finset K₀, ∀ u : K₀, (hu : sPol.eval u ≠ 0) →
      (Rem i).map (locAwayEvalHom sPol (RingHom.id K₀) u (by simpa using hu)) = 0 →
      Rem i = 0 ∨ u ∈ S := by
    intro i
    by_cases h0 : Rem i = 0
    · exact ⟨∅, fun _ _ _ => Or.inl h0⟩
    · have hex : ∃ n : ℕ, (Rem i).coeff n ≠ 0 := by
        by_contra hall; push Not at hall
        exact h0 (by ext n; simpa using hall n)
      obtain ⟨n, hn⟩ := hex
      obtain ⟨S, hS⟩ := locAway_nonzero_finite_roots sPol ((Rem i).coeff n) hn
      refine ⟨S, fun u hu hmap0 => Or.inr (hS u hu ?_)⟩
      have hc := congrArg (fun f : Polynomial K₀ => f.coeff n) hmap0
      simpa using hc
  choose S_bad_i hS_bad_i using hbad_fin
  let S_bad : Finset K₀ := Finset.univ.biUnion S_bad_i
  -- Step 2: For every `u ∈ K₀ \ S_bad` with `u ≠ 0, 1 + u ≠ 0`, some GOOD branch solves `h0_P / h0_Q` at `u`!
  let Good := { i : Fin k // Rem i = 0 }
  have hM_all : ∀ i : Fin k, ∃ M : ℕ, ∀ z₁ z₂ : K₀, vK (z₂ - z₁) < vK tK ^ M →
      ((∃ w' : K₀, (L i).eval p w' = z₂) ↔ (∃ w' : K₀, (L i).eval p w' = z₁)) :=
    fun i => henselian_additive_tpow_ball_invariance vK p htK0 htK1 hgen (L i)
  choose M_ball hM_ball using hM_all
  have hgood_at : ∀ u : K₀, u ≠ 0 → 1 + u ≠ 0 → u ∉ S_bad →
      ∃ g : Good, ∃ α : K₀, (L g.1).eval p α = (h0_P g.1).eval u / (h0_Q g.1).eval u := by
    intro u hu0 h1u hu_not
    have hsne : sPol.eval u ≠ 0 := by simp [sPol]; exact ⟨hu0, h1u⟩
    let ev_u : R →+* K₀ := locAwayEvalHom sPol (RingHom.id K₀) u (by simpa using hsne)
    -- Bound tails `v * (bivarEval (tail_P i) v u / (u^(c i) * (1+u)^(a i)))` as `v → 0`!
    have hN_each : ∀ i : Fin k, ∃ N' : ℕ, ∀ v : K₀, vK v ≤ vK tK ^ N' →
        vK (v * (bivarEval (tail_P i) v u / (u ^ (c i) * (1 + u) ^ (a i)))) < vK tK ^ (M_ball i) := by
      intro i
      let Rpoly : Polynomial K₀ :=
        Polynomial.C (u ^ (c i) * (1 + u) ^ (a i))⁻¹ * (tail_P i).map (Polynomial.evalRingHom u)
      obtain ⟨N', hN'⟩ := poly_mul_X_val_lt_tpow_w10 vK htK0 htK1 hgen Rpoly (M_ball i)
      refine ⟨N', fun v hv => ?_⟩
      have heq : v * (bivarEval (tail_P i) v u / (u ^ (c i) * (1 + u) ^ (a i))) = v * Rpoly.eval v := by
        dsimp only [Rpoly, bivarEval]
        rw [Polynomial.eval_mul, Polynomial.eval_C, div_eq_mul_inv]; ring
      rw [heq]; exact hN' v hv
    choose N_i hN_i using hN_each
    let N : ℕ := Finset.univ.sup N_i
    have hsmall : ∀ v : K₀, v ≠ 0 → vK v ≤ vK tK ^ N →
        ∃ i : Fin k, ∃ α : K₀, (L i).eval p α =
          ((A_R i).map ev_u).eval v⁻¹ + (h0_P i).eval u / (h0_Q i).eval u + 0 := by
      intro v hv0 hv_le
      obtain ⟨i, z, hz⟩ := hK u v hu0 hv0 h1u
      have hsp := hsplit_y (RingHom.id K₀) u v hu0 hv0 h1u i
      simp only [bivarMap, Polynomial.map_id, Polynomial.mapRingHom_id] at hsp
      have hsp' : bivarEval (P i) u v / (u ^ (c i) * (1 + u) ^ (a i) * v ^ (b i)) =
          ((A_R i).map ev_u).eval v⁻¹ + (h0_P i).eval u / (h0_Q i).eval u +
          v * (bivarEval (tail_P i) v u / (u ^ (c i) * (1 + u) ^ (a i))) := by
        simpa [ev_u] using hsp
      rw [hsp'] at hz
      have hv_i : vK v ≤ vK tK ^ (N_i i) := hv_le.trans (by
        rw [← Valuation.map_pow, ← Valuation.map_pow, val_pow_t_eq_zpow_w10 vK htK0, val_pow_t_eq_zpow_w10 vK htK0]
        exact zpow_val_le_w10 vK htK0 htK1 (by exact_mod_cast Finset.le_sup (f := N_i) (Finset.mem_univ i)))
      have hclose : vK ((((A_R i).map ev_u).eval v⁻¹ + (h0_P i).eval u / (h0_Q i).eval u +
          v * (bivarEval (tail_P i) v u / (u ^ (c i) * (1 + u) ^ (a i)))) -
          (((A_R i).map ev_u).eval v⁻¹ + (h0_P i).eval u / (h0_Q i).eval u)) < vK tK ^ (M_ball i) := by
        simpa using hN_i i v hv_i
      obtain ⟨α, hα⟩ := (hM_ball i _ _ hclose).mp ⟨z, hz⟩
      exact ⟨i, α, by simpa using hα⟩
    have hA_ev0 : ∀ i : Fin k, ((A_R i).map ev_u).coeff 0 = 0 := fun i => by
      rw [Polynomial.coeff_map, hA_R0 i, map_zero]
    obtain ⟨i, ⟨q, hq0, hAq⟩, ⟨α, hα⟩⟩ :=
      additive_disj_polar_rigidity vK p htK0 htK1 hgen hcartier L
        (fun i => (A_R i).map ev_u) hA_ev0 (fun i => (h0_P i).eval u / (h0_Q i).eval u)
        (fun _ _ => 0) N (fun _ γ hγ => ⟨0, fun _ _ _ => by simpa using hγ⟩) hsmall
    have hRem0 : (Rem i).map ev_u = 0 :=
      (hRem_spec i ev_u (fun c => locAwayEvalHom_const sPol (RingHom.id K₀) u _ c) q hq0 hAq).2
    have hRem_i : Rem i = 0 := by
      rcases hS_bad_i i u hsne hRem0 with h0 | hmem
      · exact h0
      · exact absurd (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hmem⟩) hu_not
    exact ⟨⟨i, hRem_i⟩, α, hα⟩
  -- Step 3: Solve the constant-in-`y` term `h0_P g / h0_Q g` at `x ∈ Hs` for some `g₀ : Good`!
  have hsolve_h0 : ∃ g₀ : Good, ∃ α_Hs : Hs,
      w (((h0_P g₀.1).map σ).eval x / ((h0_Q g₀.1).map σ).eval x - ((L g₀.1).map σ).eval p α_Hs) < 1 := by
    rcases eq_or_lt_of_le hwx_le with hwx1 | hwx_lt
    · -- Subcase 3a: `w x = 1` → `x = σ c₁ + ε₁` (`c₁ ≠ 0, 1 + c₁ ≠ 0`)!
      obtain ⟨c₁, hc₁⟩ := hres x hwx1.le
      let ε₁ : Hs := x - σ c₁
      have hx_eq : x = σ c₁ + ε₁ := by dsimp only [ε₁]; ring
      have hc₁_ne : c₁ ≠ 0 := by
        intro h0; subst h0; rw [map_zero, sub_zero] at hc₁; exact hc₁.ne hwx1
      have h1c₁_ne : 1 + c₁ ≠ 0 := by
        intro h0
        have hdiff : 1 + x = ε₁ := by
          have : σ (1 + c₁) = 0 := by rw [h0, map_zero]
          rw [map_add, map_one] at this
          dsimp only [ε₁]; linear_combination this
        rw [hdiff] at hw1x; exact hc₁.ne hw1x
      let m := Fintype.card Good
      let eGood : Fin m ≃ Good := (Fintype.equivFin Good).symm
      have hQc : ∀ j : Fin m, (h0_Q (eGood j).1).eval c₁ ≠ 0 := fun j => by
        dsimp only [h0_Q]
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add,
          Polynomial.eval_one]
        exact mul_ne_zero (pow_ne_zero _ hc₁_ne) (pow_ne_zero _ h1c₁_ne)
      obtain ⟨x₀, hx₀_not, _, hx₀_close⟩ :=
        exists_nearby_avoiding_finset_rat_close vK htK0 htK1 hgen c₁ (insert 0 (insert (-1) S_bad))
          (fun j => h0_P (eGood j).1) (fun j => h0_Q (eGood j).1) hQc (fun j => M_ball (eGood j).1)
      have hx₀_ne : x₀ ≠ 0 := fun h0 => hx₀_not (by subst h0; exact Finset.mem_insert_self _ _)
      have h1x₀_ne : 1 + x₀ ≠ 0 := fun h0 => hx₀_not (Finset.mem_insert_of_mem
        (by rw [show x₀ = -1 by linear_combination h0]; exact Finset.mem_insert_self _ _))
      have hx₀_notS : x₀ ∉ S_bad := fun hm =>
        hx₀_not (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
      obtain ⟨g₀, α₀, hα₀⟩ := hgood_at x₀ hx₀_ne h1x₀_ne hx₀_notS
      let j₀ : Fin m := eGood.symm g₀
      have hej₀ : eGood j₀ = g₀ := eGood.apply_symm_apply g₀
      have hclose := hx₀_close j₀
      rw [hej₀] at hclose
      obtain ⟨α₁, hα₁⟩ := (hM_ball g₀.1 _ _ hclose).mp ⟨α₀, hα₀⟩
      refine ⟨g₀, σ α₁, ?_⟩
      rw [additiveOp_map_eval_σ, hα₁, map_div₀]
      have hQ_ne : (h0_Q g₀.1).eval c₁ ≠ 0 := by
        have := hQc j₀; rwa [hej₀] at this
      have ha₀ : w (σ ((h0_P g₀.1).eval c₁)) ≤ 1 := by
        by_cases h0 : (h0_P g₀.1).eval c₁ = 0
        · rw [h0, map_zero, Valuation.map_zero]; exact zero_le
        · exact (htriv _ h0).le
      rw [hx_eq]
      exact (w_div_diff_lt1 w ha₀ (htriv _ hQ_ne)
        (univar_poly_w_diff_lt1 w σ htriv (h0_P g₀.1) hc₁)
        (univar_poly_w_diff_lt1 w σ htriv (h0_Q g₀.1) hc₁)).2
    · -- Subcase 3b: `0 < w x < 1` → local 1-variable rational polar rigidity on `Good` at `0`!
      let m := Fintype.card Good
      let eGood : Fin m ≃ Good := (Fintype.equivFin Good).symm
      have hQ_ne : ∀ j : Fin m, h0_Q (eGood j).1 ≠ 0 := fun j => by
        dsimp only [h0_Q]
        refine mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (pow_ne_zero _ ?_)
        intro h0
        have hc := congrArg (fun f : Polynomial K₀ => f.coeff 0) h0
        simp at hc
      have hsplit_all : ∀ j : Fin m, ∃ (d : ℕ) (A : Polynomial K₀) (b0 : K₀) (S Qt : Polynomial K₀),
          Qt.coeff 0 ≠ 0 ∧ A.coeff 0 = 0 ∧
          (h0_Q (eGood j).1).comp (Polynomial.C 0 + Polynomial.X) = Polynomial.X ^ d * Qt ∧
          ∀ {M : Type u} [Field M] (τ : K₀ →+* M) (u : M),
            u ≠ 0 → (Qt.map τ).eval u ≠ 0 →
            ((h0_P (eGood j).1).map τ).eval (τ 0 + u) / ((h0_Q (eGood j).1).map τ).eval (τ 0 + u) =
              (A.map τ).eval u⁻¹ + τ b0 + u * ((S.map τ).eval u / (Qt.map τ).eval u) :=
        fun j => rat_local_laurent_split_at_center (h0_P (eGood j).1) (h0_Q (eGood j).1) (hQ_ne j) 0
      choose d A b0 S Qt hQt0 hA0 _ hsplit using hsplit_all
      -- Pick `N_avoid` so `0 < vK u ≤ vK tK ^ N_avoid` implies `u ∉ S_bad`, `1 + u ≠ 0`, and tail `< vK tK ^ M_ball`!
      obtain ⟨B_inv, _, hB_inv⟩ :=
        exists_common_val_bound_w10 vK htK0 htK1 hgen (S_bad.erase 0) (fun r => r⁻¹)
      have hN_each : ∀ j : Fin m, ∃ N' : ℕ, ∀ u : K₀, vK u ≤ vK tK ^ N' →
          (Qt j).eval u ≠ 0 ∧
          vK (u * ((S j).eval u / (Qt j).eval u)) < vK tK ^ (M_ball (eGood j).1) :=
        fun j => rat_tail_val_lt_tpow_w10 vK htK0 htK1 hgen (S j) (Qt j) (hQt0 j) (M_ball (eGood j).1)
      choose N_j hN_j using hN_each
      let N : ℕ := max (max ((-B_inv).toNat + 2) 1) (Finset.univ.sup N_j)
      have hsmall : ∀ u : K₀, u ≠ 0 → vK u ≤ vK tK ^ N →
          ∃ j : Fin m, ∃ α : K₀, (L (eGood j).1).eval p α = (A j).eval u⁻¹ + b0 j + 0 := by
        intro u hu0 hu_le
        have hu_lt1 : vK u < 1 := hu_le.trans_lt (by
          have h1 : 1 ≤ N := (le_max_right _ _).trans (le_max_left _ _)
          calc vK tK ^ N ≤ vK tK ^ 1 := by
                rw [← Valuation.map_pow, ← Valuation.map_pow, val_pow_t_eq_zpow_w10 vK htK0, val_pow_t_eq_zpow_w10 vK htK0]
                exact zpow_val_le_w10 vK htK0 htK1 (by exact_mod_cast h1)
            _ = vK tK := pow_one _
            _ < 1 := htK1)
        have h1u : 1 + u ≠ 0 := by
          intro h0
          have hu_eq : u = -1 := by linear_combination h0
          rw [hu_eq, Valuation.map_neg, map_one] at hu_lt1
          exact lt_irrefl 1 hu_lt1
        have hu_notS : u ∉ S_bad := by
          intro hmem
          have hmem' : u ∈ S_bad.erase 0 := Finset.mem_erase.mpr ⟨hu0, hmem⟩
          have hle := hB_inv u hmem'
          have hpos : 0 < vK u := zero_lt_iff.mpr ((Valuation.ne_zero_iff vK).mpr hu0)
          have hlt_inv : (((Units.mk0 (vK tK) htK0) ^ B_inv : ValGroup Γ₀) : Γ₀) < vK u⁻¹ := by
            have htN_pos : 0 < vK tK ^ N := pow_pos (zero_lt_iff.mpr htK0) N
            have hinv_ge : (vK tK ^ N)⁻¹ ≤ vK u⁻¹ := by
              rw [map_inv₀]; exact (inv_le_inv₀ htN_pos hpos).mpr hu_le
            refine lt_of_lt_of_le ?_ hinv_ge
            have heq : (vK tK ^ N)⁻¹ =
                (((Units.mk0 (vK tK) htK0) ^ (-(N : ℤ)) : ValGroup Γ₀) : Γ₀) := by
              rw [← Valuation.map_pow, val_pow_t_eq_zpow_w10 vK htK0 N]
              simp [Units.val_pow_eq_pow_val]
            rw [heq]
            exact zpow_val_lt_w10 vK htK0 htK1 (show -(N : ℤ) < B_inv by
              have : (-B_inv).toNat + 2 ≤ N := (le_max_left _ _).trans (le_max_left _ _)
              omega)
          exact not_lt_of_ge hle hlt_inv
        obtain ⟨g, α, hα⟩ := hgood_at u hu0 h1u hu_notS
        let j : Fin m := eGood.symm g
        have hej : eGood j = g := eGood.apply_symm_apply g
        have hu_j : vK u ≤ vK tK ^ (N_j j) := hu_le.trans (by
          rw [← Valuation.map_pow, ← Valuation.map_pow, val_pow_t_eq_zpow_w10 vK htK0, val_pow_t_eq_zpow_w10 vK htK0]
          exact zpow_val_le_w10 vK htK0 htK1 (by
            exact_mod_cast (Finset.le_sup (f := N_j) (Finset.mem_univ j)).trans (le_max_right _ _)))
        have hsp := hsplit j (RingHom.id K₀) u hu0 (by simpa using (hN_j j u hu_j).1)
        simp only [Polynomial.map_id, RingHom.id_apply, map_zero, zero_add] at hsp
        rw [← hej] at hα
        rw [hsp] at hα
        have hclose : vK (((A j).eval u⁻¹ + b0 j + u * ((S j).eval u / (Qt j).eval u)) -
            ((A j).eval u⁻¹ + b0 j)) < vK tK ^ (M_ball (eGood j).1) := by
          simpa using (hN_j j u hu_j).2
        obtain ⟨α', hα'⟩ := (hM_ball (eGood j).1 _ _ hclose).mp ⟨α, hα⟩
        exact ⟨j, α', by simpa using hα'⟩
      obtain ⟨j₀, ⟨q₀, _, hAq₀⟩, ⟨α₀, hα₀⟩⟩ :=
        additive_disj_polar_rigidity vK p htK0 htK1 hgen hcartier
          (fun j => L (eGood j).1) A hA0 b0 (fun _ _ => 0) N
          (fun _ γ hγ => ⟨0, fun _ _ _ => by simpa using hγ⟩) hsmall
      -- Evaluate `S j₀ / Qt j₀` at `x ∈ 𝔪_w`
      have hw_Qt : w (((Qt j₀).map σ).eval x) = 1 := by
        have hdiff : w (((Qt j₀).map σ).eval (σ 0 + x) - σ ((Qt j₀).eval 0)) < 1 :=
          univar_poly_w_diff_lt1 w σ htriv (Qt j₀) hwx_lt
        rw [map_zero, zero_add, ← Polynomial.coeff_zero_eq_eval_zero] at hdiff
        have hunit : w (σ ((Qt j₀).coeff 0)) = 1 := htriv _ (hQt0 j₀)
        have hsp : ((Qt j₀).map σ).eval x =
            σ ((Qt j₀).coeff 0) + (((Qt j₀).map σ).eval x - σ ((Qt j₀).coeff 0)) := by ring
        rw [hsp, w.map_add_of_distinct_val (hdiff.trans_eq hunit.symm).ne',
          max_eq_left (hdiff.trans_eq hunit.symm).le, hunit]
      have hQtx_ne : ((Qt j₀).map σ).eval x ≠ 0 :=
        (Valuation.ne_zero_iff w).mp (by rw [hw_Qt]; exact one_ne_zero)
      have hsp_Hs := hsplit j₀ σ x hx_ne hQtx_ne
      simp only [map_zero, zero_add] at hsp_Hs
      refine ⟨eGood j₀, (q₀.map σ).eval x⁻¹ + σ α₀, ?_⟩
      rw [hsp_Hs, ((L (eGood j₀).1).map σ).eval_add p, additiveOp_map_eval_σ, hα₀]
      have hq_eval : ((L (eGood j₀).1).map σ).eval p ((q₀.map σ).eval x⁻¹) =
          ((A j₀).map σ).eval x⁻¹ := by
        rw [hAq₀, (L (eGood j₀).1).evalPoly_map σ p q₀, ((L (eGood j₀).1).map σ).evalPoly_eval p]
      rw [hq_eval]
      have hsub : ((A j₀).map σ).eval x⁻¹ + σ (b0 j₀) +
          x * (((S j₀).map σ).eval x / ((Qt j₀).map σ).eval x) -
          (((A j₀).map σ).eval x⁻¹ + σ (b0 j₀)) =
          x * (((S j₀).map σ).eval x / ((Qt j₀).map σ).eval x) := by ring
      rw [hsub, Valuation.map_mul, map_div₀, hw_Qt, div_one]
      have hS_le1 : w (((S j₀).map σ).eval x) ≤ 1 := by
        have := bivar_poly_w_le1 w σ htriv (Polynomial.C (S j₀)) hwx_le hwx_le
        simpa [bivarEval_map, Polynomial.eval_map] using this
      calc w x * w (((S j₀).map σ).eval x) ≤ w x * 1 := mul_le_mul_of_nonneg_left hS_le1 zero_le
        _ = w x := mul_one _
        _ < 1 := hwx_lt
  -- Step 4: Assemble exact polar lift + constant-in-`y` lift + `w`-Hensel tail lift!
  obtain ⟨g₀, α_Hs, hα_diff⟩ := hsolve_h0
  let i₀ : Fin k := g₀.1
  have hRem_i0 : Rem i₀ = 0 := g₀.2
  have hA_eq : A_R i₀ = evalPolyAlg (L i₀) p (Q_cand i₀) :=
    sub_eq_zero.mp (hRem_eq i₀ ▸ hRem_i0)
  have h1x_ne : 1 + x ≠ 0 := (Valuation.ne_zero_iff w).mp (by rw [hw1x]; exact one_ne_zero)
  have hsne_Hs : (sPol.map σ).eval x ≠ 0 := by
    simp only [sPol, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_add, Polynomial.map_one,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one]
    exact mul_ne_zero hx_ne h1x_ne
  let ev_Hs : R →+* Hs := locAwayEvalHom sPol σ x hsne_Hs
  have htail_lt1 : w (y * (bivarEval (bivarMap σ (tail_P i₀)) y x / (x ^ (c i₀) * (1 + x) ^ (a i₀)))) < 1 := by
    have hnum_le : w (bivarEval (bivarMap σ (tail_P i₀)) y x) ≤ 1 :=
      bivar_poly_w_le1 w σ htriv (tail_P i₀) hwy_lt.le hwx_le
    rw [Valuation.map_mul, map_div₀, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
      hw1x, one_pow, mul_one, div_eq_mul_inv]
    have hwx_pos : 0 < w x ^ (c i₀) :=
      pow_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hx_ne)) (c i₀)
    calc w y * (w (bivarEval (bivarMap σ (tail_P i₀)) y x) * (w x ^ (c i₀))⁻¹)
        ≤ w y * (1 * (w x ^ (c i₀))⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnum_le zero_le) zero_le
      _ = w y * (w x ^ (c i₀))⁻¹ := by rw [one_mul]
      _ < w x ^ (c i₀) * (w x ^ (c i₀))⁻¹ := mul_lt_mul_of_pos_right (hdom i₀) (inv_pos.mpr hwx_pos)
      _ = 1 := mul_inv_cancel₀ hwx_pos.ne'
  have htot_err : w ((((h0_P i₀).map σ).eval x / ((h0_Q i₀).map σ).eval x - ((L i₀).map σ).eval p α_Hs) +
      y * (bivarEval (bivarMap σ (tail_P i₀)) y x / (x ^ (c i₀) * (1 + x) ^ (a i₀)))) < 1 :=
    (w.map_add _ _).trans_lt (max_lt hα_diff htail_lt1)
  obtain ⟨u_tail, _, hu_tail⟩ := coarse_henselian_additive_maxIdeal_surj w p σ htriv (L i₀) htot_err
  refine ⟨i₀, ((Q_cand i₀).map ev_Hs).eval y⁻¹ + α_Hs + u_tail, ?_⟩
  rw [hsplit_y σ x y hx_ne hy_ne h1x_ne i₀, ((L i₀).map σ).eval_add p, ((L i₀).map σ).eval_add p, hu_tail]
  have hQ_eval : ((L i₀).map σ).eval p (((Q_cand i₀).map ev_Hs).eval y⁻¹) =
      ((A_R i₀).map ev_Hs).eval y⁻¹ := by
    rw [hA_eq, evalPolyAlg_map (L i₀) p (Q_cand i₀) ev_Hs σ
      (fun c => locAwayEvalHom_const sPol σ x hsne_Hs c), ((L i₀).map σ).evalPoly_eval p]
  rw [hQ_eval]
  ring

/-- **Normal-Form Case 3 (`w x < 1` and `w y = 1`):**
Taylor-expands `(1 + x)^{-a_i}` mod `x^{c_i + 1}` over `K₀[Y]` so polar coefficients lie in
`Localization.Away X`, then runs bottom-up recurrence + `hM_ball` at `c₂` + `w`-Hensel! -/
private lemma m04_case_x_small_y_unit
    {K₀ Hs : Type u} [Field K₀] [Field Hs]
    {Γ₀ ΓHs : Type v} [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero ΓHs]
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
    (P : Fin k → Polynomial (Polynomial K₀)) (a b c : Fin k → ℕ)
    (hK : ∀ x y : K₀, x ≠ 0 → y ≠ 0 → 1 + x ≠ 0 →
      ∃ i : Fin k, ∃ z : K₀,
        (L i).eval p z = bivarEval (P i) x y / (x ^ (c i) * (1 + x) ^ (a i) * y ^ (b i)))
    {x y : Hs} (hx_ne : x ≠ 0)
    (hwx_lt : stdCoarsen vHs htHs0 htHs_lt hγ_max x < 1)
    (hwy1 : stdCoarsen vHs htHs0 htHs_lt hγ_max y = 1) :
    ∃ i : Fin k, ∃ z : Hs,
      ((L i).map σ).eval p z =
        bivarEval (bivarMap σ (P i)) x y / (x ^ (c i) * (1 + x) ^ (a i) * y ^ (b i)) := by
  classical
  let w := stdCoarsen vHs htHs0 htHs_lt hγ_max
  have : HenselianLocalRing (ValRing w) := henselianLocalRing_stdCoarsen vHs htHs0 htHs_lt hγ_max
  have hw1x : w (1 + x) = 1 := by
    rw [w.map_add_of_distinct_val (by simpa using hwx_lt.ne'), max_eq_left (by simpa using hwx_lt.le), map_one]
  have h1x_ne : 1 + x ≠ 0 := (Valuation.ne_zero_iff w).mp (by rw [hw1x]; exact one_ne_zero)
  have hy_ne : y ≠ 0 := (Valuation.ne_zero_iff w).mp (by rw [hwy1]; exact one_ne_zero)
  -- For each `i`, Taylor-divide `P i` by `(1 + X)^(a i)` mod `X^(c i + 1)` over `K₀[Y]`!
  have hQt0 : ∀ i : Fin k, ((1 + Polynomial.X : Polynomial (Polynomial K₀)) ^ (a i)).coeff 0 = 1 := fun i => by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_X, add_zero, one_pow]
  have htay := fun i =>
    poly_taylor_unit_div_mod_X_pow_commRing (P i) ((1 + Polynomial.X) ^ (a i)) (hQt0 i) (c i)
  choose h_tay S_tay hP_tay using htay
  let R := Localization.Away (Polynomial.X : Polynomial K₀)
  have : CharP R p := locAway_charP p Polynomial.X_ne_zero
  let toR (i : Fin k) (q : Polynomial K₀) : R :=
    algebraMap (Polynomial K₀) R q * (IsLocalization.Away.invSelf (S := R) (Polynomial.X : Polynomial K₀)) ^ (b i)
  have htoR_eval : ∀ {M : Type u} [Field M] (τ : K₀ →+* M) (v : M) (hv0 : v ≠ 0)
      (i : Fin k) (q : Polynomial K₀),
      locAwayEvalHom Polynomial.X τ v (by simpa using hv0) (toR i q) =
        (q.map τ).eval v / v ^ (b i) := by
    intro M _ τ v hv0 i q
    dsimp only [toR]
    rw [map_mul, map_pow, locAwayEvalHom_algebraMap, locAwayEvalHom_invSelf]
    simp only [Polynomial.map_X, Polynomial.eval_X, inv_pow, div_eq_mul_inv]
  let A_R : Fin k → Polynomial R := fun i =>
    ∑ j : Fin (c i), Polynomial.monomial (c i - j.1) (toR i (h_tay i ⟨j.1, Nat.lt_succ_of_lt j.2⟩))
  let h0_P : Fin k → Polynomial K₀ := fun i => h_tay i ⟨c i, Nat.lt_succ_self (c i)⟩
  let h0_Q : Fin k → Polynomial K₀ := fun i => Polynomial.X ^ (b i)
  have hA_R0 : ∀ i : Fin k, (A_R i).coeff 0 = 0 := fun i => by
    dsimp only [A_R]
    change (Polynomial.lcoeff R 0) _ = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (by omega)]
  have hsplit_x : ∀ {M : Type u} [Field M] (τ : K₀ →+* M) (u v : M)
      (hu0 : u ≠ 0) (hv0 : v ≠ 0) (h1u : 1 + u ≠ 0) (i : Fin k),
      bivarEval (bivarMap τ (P i)) u v / (u ^ (c i) * (1 + u) ^ (a i) * v ^ (b i)) =
        ((A_R i).map (locAwayEvalHom Polynomial.X τ v (by simpa using hv0))).eval u⁻¹ +
        ((h0_P i).map τ).eval v / ((h0_Q i).map τ).eval v +
        u * (bivarEval (bivarMap τ (S_tay i)) u v / ((1 + u) ^ (a i) * v ^ (b i))) := by
    intro M _ τ u v hu0 hv0 h1u i
    have hP_u : bivarEval (bivarMap τ (P i)) u v =
        ((∑ j : Fin (c i), ((h_tay i ⟨j.1, Nat.lt_succ_of_lt j.2⟩).map τ).eval v * u ^ (j : ℕ)) +
          ((h0_P i).map τ).eval v * u ^ (c i)) * (1 + u) ^ (a i) +
        u ^ (c i + 1) * bivarEval (bivarMap τ (S_tay i)) u v := by
      have h1 := congrArg (fun f : Polynomial (Polynomial K₀) => bivarEval (bivarMap τ f) u v) (hP_tay i)
      rw [h1, bivarEval_map, bivarEval_map]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_one, Polynomial.map_sum, Polynomial.map_C, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      congr 1
      · congr 1
        change (Polynomial.evalRingHom u) _ = _
        rw [map_sum, Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Fin.val_castSucc, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coe_eval₂RingHom,
            ← Polynomial.eval_map]; rfl
        · simp only [Fin.val_last, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coe_eval₂RingHom,
            ← Polynomial.eval_map, h0_P]; rfl
    have hA_eval : ((A_R i).map (locAwayEvalHom Polynomial.X τ v (by simpa using hv0))).eval u⁻¹ *
        (u ^ (c i) * (1 + u) ^ (a i) * v ^ (b i)) =
        (∑ j : Fin (c i), ((h_tay i ⟨j.1, Nat.lt_succ_of_lt j.2⟩).map τ).eval v * u ^ (j : ℕ)) *
          (1 + u) ^ (a i) := by
      dsimp only [A_R]
      rw [Polynomial.map_sum]
      change (Polynomial.evalRingHom u⁻¹) _ * _ = _
      rw [map_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.map_monomial, Polynomial.coe_evalRingHom, Polynomial.eval_monomial,
        htoR_eval τ v hv0 i _, inv_pow]
      have hsp : u ^ (c i) = u ^ (j : ℕ) * u ^ (c i - j.1) := by
        rw [← pow_add, Nat.add_sub_of_le j.2.le]
      rw [hsp]
      field_simp [pow_ne_zero _ hu0, pow_ne_zero _ hv0]
    have hden_tot : u ^ (c i) * (1 + u) ^ (a i) * v ^ (b i) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu0) (pow_ne_zero _ h1u)) (pow_ne_zero _ hv0)
    rw [div_eq_iff hden_tot, add_mul, add_mul, hA_eval, hP_u, add_mul]
    congr 1
    · congr 1
      dsimp only [h0_Q]
      simp only [Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_pow, Polynomial.eval_X]
      field_simp [pow_ne_zero _ hv0]
    · rw [pow_succ]
      field_simp [pow_ne_zero _ h1u, pow_ne_zero _ hv0]
  -- Bottom-up recurrence over `R = Localization.Away X`
  have hrec := fun i => additiveOp_poly_bottom_up_recurrence (R := R) p (L i) (A_R i) (hA_R0 i)
  choose Q_cand Rem hQ0 hRem_eq hRem_spec using hrec
  have hbad_fin : ∀ i : Fin k, ∃ S : Finset K₀, ∀ v : K₀, (hv : (Polynomial.X : Polynomial K₀).eval v ≠ 0) →
      (Rem i).map (locAwayEvalHom Polynomial.X (RingHom.id K₀) v (by simpa using hv)) = 0 →
      Rem i = 0 ∨ v ∈ S := by
    intro i
    by_cases h0 : Rem i = 0
    · exact ⟨∅, fun _ _ _ => Or.inl h0⟩
    · have hex : ∃ n : ℕ, (Rem i).coeff n ≠ 0 := by
        by_contra hall; push Not at hall
        exact h0 (by ext n; simpa using hall n)
      obtain ⟨n, hn⟩ := hex
      obtain ⟨S, hS⟩ := locAway_nonzero_finite_roots Polynomial.X ((Rem i).coeff n) hn
      refine ⟨S, fun v hv hmap0 => Or.inr (hS v hv ?_)⟩
      have hc := congrArg (fun f : Polynomial K₀ => f.coeff n) hmap0
      simpa using hc
  choose S_bad_i hS_bad_i using hbad_fin
  let S_bad : Finset K₀ := Finset.univ.biUnion S_bad_i
  let Good := { i : Fin k // Rem i = 0 }
  have hM_all : ∀ i : Fin k, ∃ M : ℕ, ∀ z₁ z₂ : K₀, vK (z₂ - z₁) < vK tK ^ M →
      ((∃ w' : K₀, (L i).eval p w' = z₂) ↔ (∃ w' : K₀, (L i).eval p w' = z₁)) :=
    fun i => henselian_additive_tpow_ball_invariance vK p htK0 htK1 hgen (L i)
  choose M_ball hM_ball using hM_all
  -- For any `v ∈ K₀^\times \ S_bad`, some `g : Good` solves `h0_P g / h0_Q g` at `v`!
  have hgood_at : ∀ v : K₀, v ≠ 0 → v ∉ S_bad →
      ∃ g : Good, ∃ α : K₀, (L g.1).eval p α = (h0_P g.1).eval v / (h0_Q g.1).eval v := by
    intro v hv0 hv_not
    let ev_v : R →+* K₀ := locAwayEvalHom Polynomial.X (RingHom.id K₀) v (by simpa using hv0)
    have hN_each : ∀ i : Fin k, ∃ N' : ℕ, ∀ u : K₀, vK u ≤ vK tK ^ N' →
        1 + u ≠ 0 ∧
        vK (u * (bivarEval (S_tay i) u v / ((1 + u) ^ (a i) * v ^ (b i)))) < vK tK ^ (M_ball i) := by
      intro i
      let Snum : Polynomial K₀ := (S_tay i).map (Polynomial.evalRingHom v)
      let Qden : Polynomial K₀ := (1 + Polynomial.X) ^ (a i) * Polynomial.C (v ^ (b i))
      have hQden0 : Qden.coeff 0 ≠ 0 := by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        simp [Qden, pow_ne_zero _ hv0]
      obtain ⟨N', hN'⟩ := rat_tail_val_lt_tpow_w10 vK htK0 htK1 hgen Snum Qden hQden0 (M_ball i)
      refine ⟨max N' 1, fun u hu => ?_⟩
      have hu1 : vK u ≤ vK tK ^ N' := hu.trans (by
        rw [← Valuation.map_pow, ← Valuation.map_pow, val_pow_t_eq_zpow_w10 vK htK0, val_pow_t_eq_zpow_w10 vK htK0]
        exact zpow_val_le_w10 vK htK0 htK1 (by exact_mod_cast le_max_left N' 1))
      have hu_lt1 : vK u < 1 := hu.trans_lt (by
        calc vK tK ^ max N' 1 ≤ vK tK ^ 1 := by
              rw [← Valuation.map_pow, ← Valuation.map_pow, val_pow_t_eq_zpow_w10 vK htK0, val_pow_t_eq_zpow_w10 vK htK0]
              exact zpow_val_le_w10 vK htK0 htK1 (by exact_mod_cast le_max_right N' 1)
          _ = vK tK := pow_one _
          _ < 1 := htK1)
      have h1u : 1 + u ≠ 0 := fun h0 => hu_lt1.ne (by
        rw [show u = -1 by linear_combination h0, Valuation.map_neg, map_one])
      refine ⟨h1u, ?_⟩
      simpa [Snum, Qden, bivarEval] using (hN' u hu1).2
    choose N_i hN_i using hN_each
    let N : ℕ := max 1 (Finset.univ.sup N_i)
    have hsmall : ∀ u : K₀, u ≠ 0 → vK u ≤ vK tK ^ N →
        ∃ i : Fin k, ∃ α : K₀, (L i).eval p α =
          ((A_R i).map ev_v).eval u⁻¹ + (h0_P i).eval v / (h0_Q i).eval v + 0 := by
      intro u hu0 hu_le
      have hu_lt1 : vK u < 1 := hu_le.trans_lt (by
        calc vK tK ^ N ≤ vK tK ^ 1 := by
              rw [← Valuation.map_pow, ← Valuation.map_pow, val_pow_t_eq_zpow_w10 vK htK0, val_pow_t_eq_zpow_w10 vK htK0]
              exact zpow_val_le_w10 vK htK0 htK1 (by exact_mod_cast le_max_left 1 _)
          _ = vK tK := pow_one _
          _ < 1 := htK1)
      have h1u : 1 + u ≠ 0 := fun h0 => hu_lt1.ne (by
        rw [show u = -1 by linear_combination h0, Valuation.map_neg, map_one])
      obtain ⟨i, z, hz⟩ := hK u v hu0 hv0 h1u
      have hsp := hsplit_x (RingHom.id K₀) u v hu0 hv0 h1u i
      simp only [bivarMap, Polynomial.map_id, Polynomial.mapRingHom_id] at hsp
      have hsp' : bivarEval (P i) u v / (u ^ (c i) * (1 + u) ^ (a i) * v ^ (b i)) =
          ((A_R i).map ev_v).eval u⁻¹ + (h0_P i).eval v / (h0_Q i).eval v +
          u * (bivarEval (S_tay i) u v / ((1 + u) ^ (a i) * v ^ (b i))) := by
        simpa [ev_v] using hsp
      rw [hsp'] at hz
      have hu_i : vK u ≤ vK tK ^ (N_i i) := hu_le.trans (by
        rw [← Valuation.map_pow, ← Valuation.map_pow, val_pow_t_eq_zpow_w10 vK htK0, val_pow_t_eq_zpow_w10 vK htK0]
        exact zpow_val_le_w10 vK htK0 htK1 (by
          exact_mod_cast (Finset.le_sup (f := N_i) (Finset.mem_univ i)).trans (le_max_right _ _)))
      have hclose : vK ((((A_R i).map ev_v).eval u⁻¹ + (h0_P i).eval v / (h0_Q i).eval v +
          u * (bivarEval (S_tay i) u v / ((1 + u) ^ (a i) * v ^ (b i)))) -
          (((A_R i).map ev_v).eval u⁻¹ + (h0_P i).eval v / (h0_Q i).eval v)) < vK tK ^ (M_ball i) := by
        simpa using (hN_i i u hu_i).2
      obtain ⟨α, hα⟩ := (hM_ball i _ _ hclose).mp ⟨z, hz⟩
      exact ⟨i, α, by simpa using hα⟩
    have hA_ev0 : ∀ i : Fin k, ((A_R i).map ev_v).coeff 0 = 0 := fun i => by
      rw [Polynomial.coeff_map, hA_R0 i, map_zero]
    obtain ⟨i, ⟨q, hq0, hAq⟩, ⟨α, hα⟩⟩ :=
      additive_disj_polar_rigidity vK p htK0 htK1 hgen hcartier L
        (fun i => (A_R i).map ev_v) hA_ev0 (fun i => (h0_P i).eval v / (h0_Q i).eval v)
        (fun _ _ => 0) N (fun _ γ hγ => ⟨0, fun _ _ _ => by simpa using hγ⟩) hsmall
    have hRem0 : (Rem i).map ev_v = 0 :=
      (hRem_spec i ev_v (fun c => locAwayEvalHom_const Polynomial.X (RingHom.id K₀) v _ c) q hq0 hAq).2
    have hRem_i : Rem i = 0 := by
      rcases hS_bad_i i v (by simpa using hv0) hRem0 with h0 | hmem
      · exact h0
      · exact absurd (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hmem⟩) hv_not
    exact ⟨⟨i, hRem_i⟩, α, hα⟩
  -- Since `w y = 1`, write `y = σ c₂ + ε₂` (`c₂ ≠ 0`, `w ε₂ < 1`), pick `v₀` near `c₂` avoiding `S_bad`!
  obtain ⟨c₂, hc₂⟩ := hres y hwy1.le
  let ε₂ : Hs := y - σ c₂
  have hy_eq : y = σ c₂ + ε₂ := by dsimp only [ε₂]; ring
  have hc₂_ne : c₂ ≠ 0 := by
    intro h0; subst h0; rw [map_zero, sub_zero] at hc₂; exact hc₂.ne hwy1
  let m := Fintype.card Good
  let eGood : Fin m ≃ Good := (Fintype.equivFin Good).symm
  have hQc : ∀ j : Fin m, (h0_Q (eGood j).1).eval c₂ ≠ 0 := fun j => by
    simp [h0_Q, pow_ne_zero _ hc₂_ne]
  obtain ⟨v₀, hv₀_not, _, hv₀_close⟩ :=
    exists_nearby_avoiding_finset_rat_close vK htK0 htK1 hgen c₂ (insert 0 S_bad)
      (fun j => h0_P (eGood j).1) (fun j => h0_Q (eGood j).1) hQc (fun j => M_ball (eGood j).1)
  have hv₀_ne : v₀ ≠ 0 := fun h0 => hv₀_not (by subst h0; exact Finset.mem_insert_self _ _)
  have hv₀_notS : v₀ ∉ S_bad := fun hm => hv₀_not (Finset.mem_insert_of_mem hm)
  obtain ⟨g₀, α₀, hα₀⟩ := hgood_at v₀ hv₀_ne hv₀_notS
  let j₀ : Fin m := eGood.symm g₀
  have hej₀ : eGood j₀ = g₀ := eGood.apply_symm_apply g₀
  have hclose := hv₀_close j₀
  rw [hej₀] at hclose
  obtain ⟨α₁, hα₁⟩ := (hM_ball g₀.1 _ _ hclose).mp ⟨α₀, hα₀⟩
  let i₀ : Fin k := g₀.1
  have hA_eq : A_R i₀ = evalPolyAlg (L i₀) p (Q_cand i₀) :=
    sub_eq_zero.mp (hRem_eq i₀ ▸ g₀.2)
  let ev_Hs : R →+* Hs := locAwayEvalHom Polynomial.X σ y (by simpa using hy_ne)
  have hconst_err : w (((h0_P i₀).map σ).eval y / ((h0_Q i₀).map σ).eval y - σ ((h0_P i₀).eval c₂ / (h0_Q i₀).eval c₂)) < 1 := by
    rw [map_div₀, hy_eq]
    have hQ_ne : (h0_Q i₀).eval c₂ ≠ 0 := by have := hQc j₀; rwa [hej₀] at this
    have ha₀ : w (σ ((h0_P i₀).eval c₂)) ≤ 1 := by
      by_cases h0 : (h0_P i₀).eval c₂ = 0
      · rw [h0, map_zero, Valuation.map_zero]; exact zero_le
      · exact (htriv _ h0).le
    exact (w_div_diff_lt1 w ha₀ (htriv _ hQ_ne)
      (univar_poly_w_diff_lt1 w σ htriv (h0_P i₀) hc₂)
      (univar_poly_w_diff_lt1 w σ htriv (h0_Q i₀) hc₂)).2
  have htail_lt1 : w (x * (bivarEval (bivarMap σ (S_tay i₀)) x y / ((1 + x) ^ (a i₀) * y ^ (b i₀)))) < 1 := by
    have hnum_le : w (bivarEval (bivarMap σ (S_tay i₀)) x y) ≤ 1 :=
      bivar_poly_w_le1 w σ htriv (S_tay i₀) hwx_lt.le hwy1.le
    rw [Valuation.map_mul, map_div₀, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
      hw1x, hwy1, one_pow, one_pow, mul_one, div_one]
    calc w x * w (bivarEval (bivarMap σ (S_tay i₀)) x y) ≤ w x * 1 := mul_le_mul_of_nonneg_left hnum_le zero_le
      _ = w x := mul_one _
      _ < 1 := hwx_lt
  have htot_err : w ((((h0_P i₀).map σ).eval y / ((h0_Q i₀).map σ).eval y - σ ((h0_P i₀).eval c₂ / (h0_Q i₀).eval c₂)) +
      x * (bivarEval (bivarMap σ (S_tay i₀)) x y / ((1 + x) ^ (a i₀) * y ^ (b i₀)))) < 1 :=
    (w.map_add _ _).trans_lt (max_lt hconst_err htail_lt1)
  obtain ⟨u_tail, _, hu_tail⟩ := coarse_henselian_additive_maxIdeal_surj w p σ htriv (L i₀) htot_err
  refine ⟨i₀, ((Q_cand i₀).map ev_Hs).eval x⁻¹ + σ α₁ + u_tail, ?_⟩
  rw [hsplit_x σ x y hx_ne hy_ne h1x_ne i₀, ((L i₀).map σ).eval_add p, ((L i₀).map σ).eval_add p,
    additiveOp_map_eval_σ, hα₁, hu_tail]
  have hQ_eval : ((L i₀).map σ).eval p (((Q_cand i₀).map ev_Hs).eval x⁻¹) =
      ((A_R i₀).map ev_Hs).eval x⁻¹ := by
    rw [hA_eq, evalPolyAlg_map (L i₀) p (Q_cand i₀) ev_Hs σ
      (fun c => locAwayEvalHom_const Polynomial.X σ y _ c), ((L i₀).map σ).evalPoly_eval p]
  rw [hQ_eval]
  ring

/-- Shared Taylor truncation helper for the comparable small-`(x, y)` normal-form regime:
expands `P_i(X, Y) / (X^{c_i} (1 + X)^{a_i} Y^{b_i})` as a bivariate Laurent polynomial
`F_trunc i` PLUS a remainder `X^{M_trunc + 1 - c_i} * S_tay i(X, Y) / ((1 + X)^{a_i} Y^{b_i})`. -/
private lemma m04_taylor_trunc_decomp
    {K₀ : Type u} [Field K₀] {k : ℕ}
    (P : Fin k → Polynomial (Polynomial K₀)) (a b c : Fin k → ℕ)
    (M_trunc : ℕ) (hM_ge : ∀ i : Fin k, c i ≤ M_trunc + 1) :
    ∃ (F_trunc : Fin k → BivarLaurent K₀) (S_tay : Fin k → Polynomial (Polynomial K₀)),
      ∀ {M : Type u} [Field M] (τ : K₀ →+* M) (u v : M),
        u ≠ 0 → v ≠ 0 → 1 + u ≠ 0 → ∀ (i : Fin k),
        bivarEval (bivarMap τ (P i)) u v / (u ^ (c i) * (1 + u) ^ (a i) * v ^ (b i)) =
          evalBivarLaurent τ (F_trunc i) u v +
            u ^ (M_trunc + 1 - c i) * bivarEval (bivarMap τ (S_tay i)) u v /
              ((1 + u) ^ (a i) * v ^ (b i)) := by
  classical
  have hQt0 : ∀ i : Fin k, ((1 + Polynomial.X : Polynomial (Polynomial K₀)) ^ (a i)).coeff 0 = 1 := fun i => by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_X, add_zero, one_pow]
  have htay := fun i =>
    poly_taylor_unit_div_mod_X_pow_commRing (P i) ((1 + Polynomial.X) ^ (a i)) (hQt0 i) M_trunc
  choose h_tay S_tay hP_tay using htay
  let F_trunc (i : Fin k) : BivarLaurent K₀ :=
    ∑ j : Fin (M_trunc + 1),
      (h_tay i j).sum fun r coeff =>
        AddMonoidAlgebra.single ((j.1 : ℤ) - (c i : ℤ), (r : ℤ) - (b i : ℤ)) coeff
  refine ⟨F_trunc, S_tay, fun {M} _ τ u v hu0 hv0 h1u i => ?_⟩
  have hF_eval : evalBivarLaurent τ (F_trunc i) u v =
      (∑ j : Fin (M_trunc + 1), ((h_tay i j).map τ).eval v * u ^ (j : ℕ)) / (u ^ (c i) * v ^ (b i)) := by
    rw [← evalBivarLaurentHom_apply τ hu0 hv0]
    dsimp only [F_trunc]
    rw [map_sum, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.sum_def, map_sum, Polynomial.eval_eq_sum, Polynomial.sum_def,
      Finset.sum_mul, Finset.sum_mul]
    have hsupp : ((h_tay i j).map τ).support ⊆ (h_tay i j).support := Polynomial.support_map_subset _ _
    rw [Finset.sum_subset hsupp (fun r _ hr => by
      have hc0 : ((h_tay i j).map τ).coeff r = 0 := Polynomial.notMem_support_iff.mp hr
      simp [hc0])]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [evalBivarLaurentHom_apply, evalBivarLaurent]
    change (Finsupp.single ((j.1 : ℤ) - (c i : ℤ), (r : ℤ) - (b i : ℤ))
      ((h_tay i j).coeff r)).sum (fun e d => τ d * u ^ e.1 * v ^ e.2) = _
    rw [Finsupp.sum_single_index (by simp), Polynomial.coeff_map,
      zpow_sub₀ hu0, zpow_sub₀ hv0, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
    field_simp [pow_ne_zero _ hu0, pow_ne_zero _ hv0]
  have hP_eval : bivarEval (bivarMap τ (P i)) u v =
      (∑ j : Fin (M_trunc + 1), ((h_tay i j).map τ).eval v * u ^ (j : ℕ)) * (1 + u) ^ (a i) +
      u ^ (M_trunc + 1) * bivarEval (bivarMap τ (S_tay i)) u v := by
    have h1 := congrArg (fun f : Polynomial (Polynomial K₀) => bivarEval (bivarMap τ f) u v) (hP_tay i)
    rw [h1, bivarEval_map, bivarEval_map]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one, Polynomial.map_sum, Polynomial.map_C, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    congr 1; congr 1
    change (Polynomial.evalRingHom u) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coe_eval₂RingHom, ← Polynomial.eval_map]
  rw [hF_eval, hP_eval]
  have hup : u ^ (M_trunc + 1) = u ^ (c i) * u ^ (M_trunc + 1 - c i) := by
    rw [← pow_add, Nat.add_sub_of_le (hM_ge i)]
  rw [hup]
  field_simp [pow_ne_zero _ hu0, pow_ne_zero _ hv0, pow_ne_zero _ h1u]

/-- **Normal-Form Case 4a (Comparable & Commensurable `w x < 1, w y < 1, w x ^ N₁ ≤ w y, w x ^ a₀ = w y ^ b₀`):**
Unimodular `GL₂(ℤ)` blow-up `(x, y) = (π^{b₀} τ^{-v}, π^{a₀} τ^u)` (`w π < 1, w τ = 1`) +
bottom-up recurrence over `Localization.Away X` + `hM_ball` at `c_τ` + `w`-Hensel! -/
private lemma m04_case_comparable_commensurable
    {K₀ Hs : Type u} [Field K₀] [Field Hs]
    {Γ₀ ΓHs : Type v} [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero ΓHs]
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
    (P : Fin k → Polynomial (Polynomial K₀)) (a b c : Fin k → ℕ)
    (hK : ∀ x y : K₀, x ≠ 0 → y ≠ 0 → 1 + x ≠ 0 →
      ∃ i : Fin k, ∃ z : K₀,
        (L i).eval p z = bivarEval (P i) x y / (x ^ (c i) * (1 + x) ^ (a i) * y ^ (b i)))
    {x y : Hs} (hx_ne : x ≠ 0) (hy_ne : y ≠ 0)
    (hwx_lt : stdCoarsen vHs htHs0 htHs_lt hγ_max x < 1)
    (hwy_lt : stdCoarsen vHs htHs0 htHs_lt hγ_max y < 1)
    {N₁ : ℕ} (hN₁ : stdCoarsen vHs htHs0 htHs_lt hγ_max x ^ N₁ ≤ stdCoarsen vHs htHs0 htHs_lt hγ_max y)
    {a₀ b₀ : ℕ} (_ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hcop : Nat.Coprime a₀ b₀)
    (hcomm : stdCoarsen vHs htHs0 htHs_lt hγ_max x ^ a₀ = stdCoarsen vHs htHs0 htHs_lt hγ_max y ^ b₀) :
    ∃ i : Fin k, ∃ z : Hs,
      ((L i).map σ).eval p z =
        bivarEval (bivarMap σ (P i)) x y / (x ^ (c i) * (1 + x) ^ (a i) * y ^ (b i)) := by
  classical
  let w := stdCoarsen vHs htHs0 htHs_lt hγ_max
  have : HenselianLocalRing (ValRing w) := henselianLocalRing_stdCoarsen vHs htHs0 htHs_lt hγ_max
  have hwx_pos : 0 < w x := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hx_ne)
  have hwy_pos : 0 < w y := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hy_ne)
  have hw1x : w (1 + x) = 1 := by
    rw [w.map_add_of_distinct_val (by simpa using hwx_lt.ne'), max_eq_left (by simpa using hwx_lt.le), map_one]
  have h1x_ne : 1 + x ≠ 0 := (Valuation.ne_zero_iff w).mp (by rw [hw1x]; exact one_ne_zero)
  -- Check `a₀ ≤ b₀ * N₁`!
  have ha₀_le : a₀ ≤ b₀ * N₁ := by
    by_contra hgt; push Not at hgt
    have h1 : w x ^ (b₀ * N₁) ≤ w y ^ b₀ := by
      rw [mul_comm, pow_mul]; exact pow_le_pow_left' hN₁ b₀
    rw [← hcomm] at h1
    have h2 : w x ^ a₀ < w x ^ (b₀ * N₁) := pow_lt_pow_right_of_lt_one₀ hwx_pos hwx_lt hgt
    exact not_lt_of_ge h1 h2
  let b_max : ℕ := Finset.univ.sup b
  let c_max : ℕ := Finset.univ.sup c
  let M_trunc : ℕ := b_max * N₁ + c_max + 2
  have hM_ge : ∀ i : Fin k, c i ≤ M_trunc + 1 := fun i => by
    have : c i ≤ c_max := Finset.le_sup (f := c) (Finset.mem_univ i)
    dsimp only [M_trunc]; omega
  obtain ⟨F_trunc, S_tay, hdecomp⟩ := m04_taylor_trunc_decomp P a b c M_trunc hM_ge
  -- Unimodular `GL₂(ℤ)` change of variables: `uZ * b₀ + vZ * a₀ = 1`
  let uZ : ℤ := Nat.gcdA b₀ a₀
  let vZ : ℤ := Nat.gcdB b₀ a₀
  have hbez : uZ * (b₀ : ℤ) + vZ * (a₀ : ℤ) = 1 := by
    have h := Nat.gcd_eq_gcd_ab b₀ a₀
    rw [hcop.symm.gcd_eq_one, Nat.cast_one] at h
    dsimp only [uZ, vZ]; linarith
  -- Define `π = x^uZ * y^vZ` (`0 < w π < 1`) and `τ = x^(-a₀) * y^(b₀)` (`w τ = 1`)!
  let πHs : Hs := x ^ uZ * y ^ vZ
  let τHs : Hs := x ^ (-(a₀ : ℤ)) * y ^ (b₀ : ℤ)
  have hπHs_ne : πHs ≠ 0 := mul_ne_zero (zpow_ne_zero _ hx_ne) (zpow_ne_zero _ hy_ne)
  have hτHs_ne : τHs ≠ 0 := mul_ne_zero (zpow_ne_zero _ hx_ne) (zpow_ne_zero _ hy_ne)
  have hxy_of_πτ : ∀ {M : Type u} [Field M] (πM τM : M), πM ≠ 0 → τM ≠ 0 →
      (πM ^ (b₀ : ℤ) * τM ^ (-vZ)) ^ uZ * (πM ^ (a₀ : ℤ) * τM ^ uZ) ^ vZ = πM := by
    intro M _ πM τM hπ hτ
    rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
    calc πM ^ ((b₀ : ℤ) * uZ) * τM ^ (-vZ * uZ) * (πM ^ ((a₀ : ℤ) * vZ) * τM ^ (uZ * vZ))
        = (πM ^ ((b₀ : ℤ) * uZ) * πM ^ ((a₀ : ℤ) * vZ)) * (τM ^ (-vZ * uZ) * τM ^ (uZ * vZ)) := by ring
      _ = πM ^ ((b₀ : ℤ) * uZ + (a₀ : ℤ) * vZ) * τM ^ (-vZ * uZ + uZ * vZ) := by
          rw [← zpow_add₀ hπ, ← zpow_add₀ hτ]
      _ = πM ^ (1 : ℤ) * τM ^ (0 : ℤ) := by
          congr 2
          · linarith
          · ring
      _ = πM := by simp
  have hx_eq : x = πHs ^ (b₀ : ℤ) * τHs ^ (-vZ) := by
    dsimp only [πHs, τHs]
    rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
    calc x = x ^ (1 : ℤ) * y ^ (0 : ℤ) := by simp
      _ = x ^ (uZ * (b₀ : ℤ) + -(a₀ : ℤ) * -vZ) * y ^ (vZ * (b₀ : ℤ) + (b₀ : ℤ) * -vZ) := by
          congr 2
          · linarith
          · ring
      _ = (x ^ (uZ * (b₀ : ℤ)) * x ^ (-(a₀ : ℤ) * -vZ)) *
            (y ^ (vZ * (b₀ : ℤ)) * y ^ ((b₀ : ℤ) * -vZ)) := by rw [zpow_add₀ hx_ne, zpow_add₀ hy_ne]
      _ = x ^ (uZ * (b₀ : ℤ)) * y ^ (vZ * (b₀ : ℤ)) *
            (x ^ (-(a₀ : ℤ) * -vZ) * y ^ ((b₀ : ℤ) * -vZ)) := by ring
  have hy_eq : y = πHs ^ (a₀ : ℤ) * τHs ^ uZ := by
    dsimp only [πHs, τHs]
    rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
    calc y = x ^ (0 : ℤ) * y ^ (1 : ℤ) := by simp
      _ = x ^ (uZ * (a₀ : ℤ) + -(a₀ : ℤ) * uZ) * y ^ (vZ * (a₀ : ℤ) + (b₀ : ℤ) * uZ) := by
          congr 2
          · ring
          · linarith
      _ = (x ^ (uZ * (a₀ : ℤ)) * x ^ (-(a₀ : ℤ) * uZ)) *
            (y ^ (vZ * (a₀ : ℤ)) * y ^ ((b₀ : ℤ) * uZ)) := by rw [zpow_add₀ hx_ne, zpow_add₀ hy_ne]
      _ = x ^ (uZ * (a₀ : ℤ)) * y ^ (vZ * (a₀ : ℤ)) *
            (x ^ (-(a₀ : ℤ) * uZ) * y ^ ((b₀ : ℤ) * uZ)) := by ring
  have hwτ : w τHs = 1 := by
    dsimp only [τHs]
    rw [Valuation.map_mul, map_zpow₀, map_zpow₀, zpow_neg, zpow_natCast, zpow_natCast, ← hcomm,
      inv_mul_cancel₀ (pow_ne_zero a₀ hwx_pos.ne')]
  have hwπ_lt : w πHs < 1 := by
    have hpow : w πHs ^ b₀ = w x := by
      have := congrArg w hx_eq
      rw [Valuation.map_mul, map_zpow₀, map_zpow₀, hwτ, one_zpow, mul_one, zpow_natCast] at this
      exact this.symm
    by_contra hge; push Not at hge
    have : 1 ≤ w πHs ^ b₀ := one_le_pow₀ hge
    rw [hpow] at this
    exact not_lt_of_ge this hwx_lt
  -- Build polar/constant/positive split of `F_trunc i (π^{b₀} τ^{-vZ}, π^{a₀} τ^{uZ})` over `R = Localization.Away X`!
  let R := Localization.Away (Polynomial.X : Polynomial K₀)
  have : CharP R p := locAway_charP p Polynomial.X_ne_zero
  let monR (e : ℤ × ℤ) (coeff : K₀) : R :=
    let sExp : ℤ := -vZ * e.1 + uZ * e.2
    if 0 ≤ sExp then
      algebraMap (Polynomial K₀) R (Polynomial.monomial sExp.toNat coeff)
    else
      algebraMap (Polynomial K₀) R (Polynomial.C coeff) *
        (IsLocalization.Away.invSelf (S := R) (Polynomial.X : Polynomial K₀)) ^ (-sExp).toNat
  have hmonR_eval : ∀ {M : Type u} [Field M] (φ : K₀ →+* M) (τM : M) (hτM : τM ≠ 0)
      (e : ℤ × ℤ) (coeff : K₀),
      locAwayEvalHom Polynomial.X φ τM (by simpa using hτM) (monR e coeff) =
        φ coeff * τM ^ (-vZ * e.1 + uZ * e.2) := by
    intro M _ φ τM hτM e coeff
    dsimp only [monR]
    split_ifs with hnn
    · rw [locAwayEvalHom_algebraMap, Polynomial.map_monomial, Polynomial.eval_monomial,
        ← zpow_natCast, Int.toNat_of_nonneg hnn]
    · rw [map_mul, map_pow, locAwayEvalHom_algebraMap, locAwayEvalHom_invSelf, Polynomial.map_C,
        Polynomial.eval_C, Polynomial.map_X, Polynomial.eval_X, inv_pow, ← zpow_natCast, ← zpow_neg,
        Int.toNat_of_nonneg (by omega), neg_neg]
  let A_R (i : Fin k) : Polynomial R :=
    ∑ e ∈ (F_trunc i).coeff.support.filter (fun e => e.1 * (b₀ : ℤ) + e.2 * (a₀ : ℤ) < 0),
      Polynomial.monomial (-(e.1 * (b₀ : ℤ) + e.2 * (a₀ : ℤ))).toNat (monR e ((F_trunc i).coeff e))
  have hA_R0 : ∀ i : Fin k, (A_R i).coeff 0 = 0 := fun i => by
    dsimp only [A_R]
    change (Polynomial.lcoeff R 0) _ = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun e he => ?_
    have hlt := (Finset.mem_filter.mp he).2
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (by omega)]
  -- Constant term in `π` (`e.1 * b₀ + e.2 * a₀ = 0`) represented as `h0_P i / X^{d0 i}`!
  let S0 (i : Fin k) : Finset (ℤ × ℤ) :=
    (F_trunc i).coeff.support.filter (fun e => e.1 * (b₀ : ℤ) + e.2 * (a₀ : ℤ) = 0)
  let d0 (i : Fin k) : ℕ := (S0 i).sup (fun e => (-(-vZ * e.1 + uZ * e.2)).toNat)
  let h0_P (i : Fin k) : Polynomial K₀ :=
    ∑ e ∈ S0 i, Polynomial.monomial ((-vZ * e.1 + uZ * e.2) + (d0 i : ℤ)).toNat ((F_trunc i).coeff e)
  let h0_Q (i : Fin k) : Polynomial K₀ := Polynomial.X ^ (d0 i)
  have hh0_eval : ∀ {M : Type u} [Field M] (φ : K₀ →+* M) (τM : M) (hτM : τM ≠ 0) (i : Fin k),
      ((h0_P i).map φ).eval τM / ((h0_Q i).map φ).eval τM =
        ∑ e ∈ S0 i, φ ((F_trunc i).coeff e) * τM ^ (-vZ * e.1 + uZ * e.2) := by
    intro M _ φ τM hτM i
    dsimp only [h0_P, h0_Q]
    rw [Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_pow, Polynomial.eval_X]
    change (Polynomial.evalRingHom τM) _ / _ = _
    rw [map_sum, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Polynomial.map_monomial, Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
    have hnn : 0 ≤ (-vZ * e.1 + uZ * e.2) + (d0 i : ℤ) := by
      have : (-(-vZ * e.1 + uZ * e.2)).toNat ≤ d0 i :=
        Finset.le_sup (f := fun e : ℤ × ℤ => (-(-vZ * e.1 + uZ * e.2)).toNat) he
      omega
    rw [← zpow_natCast τM, Int.toNat_of_nonneg hnn, zpow_add₀ hτM, zpow_natCast, mul_assoc, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hτM), mul_one]
  let Spos (i : Fin k) : Finset (ℤ × ℤ) :=
    (F_trunc i).coeff.support.filter (fun e => 0 < e.1 * (b₀ : ℤ) + e.2 * (a₀ : ℤ))
  -- Exact decomposition of `evalBivarLaurent φ (F_trunc i) (πM^{b₀} τM^{-vZ}) (πM^{a₀} τM^{uZ})`!
  have hF_split : ∀ {M : Type u} [Field M] (φ : K₀ →+* M) (πM τM : M)
      (hπM : πM ≠ 0) (hτM : τM ≠ 0) (i : Fin k),
      evalBivarLaurent φ (F_trunc i) (πM ^ (b₀ : ℤ) * τM ^ (-vZ)) (πM ^ (a₀ : ℤ) * τM ^ uZ) =
        ((A_R i).map (locAwayEvalHom Polynomial.X φ τM (by simpa using hτM))).eval πM⁻¹ +
        ((h0_P i).map φ).eval τM / ((h0_Q i).map φ).eval τM +
        ∑ e ∈ Spos i, φ ((F_trunc i).coeff e) * τM ^ (-vZ * e.1 + uZ * e.2) *
          πM ^ (e.1 * (b₀ : ℤ) + e.2 * (a₀ : ℤ)) := by
    intro M _ φ πM τM hπM hτM i
    have hmon_eq : ∀ e : ℤ × ℤ,
        φ ((F_trunc i).coeff e) * (πM ^ (b₀ : ℤ) * τM ^ (-vZ)) ^ e.1 *
          (πM ^ (a₀ : ℤ) * τM ^ uZ) ^ e.2 =
        φ ((F_trunc i).coeff e) * τM ^ (-vZ * e.1 + uZ * e.2) *
          πM ^ (e.1 * (b₀ : ℤ) + e.2 * (a₀ : ℤ)) := by
      intro e
      rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul,
        zpow_add₀ hτM, zpow_add₀ hπM, mul_comm (b₀ : ℤ) e.1, mul_comm (a₀ : ℤ) e.2]
      ring
    have hA_eval : ((A_R i).map (locAwayEvalHom Polynomial.X φ τM (by simpa using hτM))).eval πM⁻¹ =
        ∑ e ∈ (F_trunc i).coeff.support.filter (fun e => e.1 * (b₀ : ℤ) + e.2 * (a₀ : ℤ) < 0),
          φ ((F_trunc i).coeff e) * τM ^ (-vZ * e.1 + uZ * e.2) *
            πM ^ (e.1 * (b₀ : ℤ) + e.2 * (a₀ : ℤ)) := by
      dsimp only [A_R]
      rw [Polynomial.map_sum]
      change (Polynomial.evalRingHom πM⁻¹) _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      have hlt := (Finset.mem_filter.mp he).2
      rw [Polynomial.map_monomial, Polynomial.coe_evalRingHom, Polynomial.eval_monomial,
        hmonR_eval φ τM hτM e _, inv_pow, ← zpow_natCast, ← zpow_neg,
        Int.toNat_of_nonneg (by omega), neg_neg]
    rw [hA_eval, hh0_eval φ τM hτM i]
    unfold evalBivarLaurent
    rw [Finsupp.sum]
    have hterm : ∑ e ∈ (F_trunc i).coeff.support,
        φ ((F_trunc i).coeff e) * (πM ^ (b₀ : ℤ) * τM ^ (-vZ)) ^ e.1 *
          (πM ^ (a₀ : ℤ) * τM ^ uZ) ^ e.2 =
        ∑ e ∈ (F_trunc i).coeff.support,
          φ ((F_trunc i).coeff e) * τM ^ (-vZ * e.1 + uZ * e.2) *
            πM ^ (e.1 * (b₀ : ℤ) + e.2 * (a₀ : ℤ)) :=
      Finset.sum_congr rfl fun e _ => hmon_eq e
    rw [hterm]
    -- Partition `support` into `< 0`, `= 0`, and `> 0`!
    let Sneg := (F_trunc i).coeff.support.filter (fun e => e.1 * (b₀ : ℤ) + e.2 * (a₀ : ℤ) < 0)
    have hS0_eq : ∑ e ∈ S0 i, φ ((F_trunc i).coeff e) * τM ^ (-vZ * e.1 + uZ * e.2) =
        ∑ e ∈ S0 i, φ ((F_trunc i).coeff e) * τM ^ (-vZ * e.1 + uZ * e.2) *
          πM ^ (e.1 * (b₀ : ℤ) + e.2 * (a₀ : ℤ)) :=
      Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2, zpow_zero, mul_one]
    rw [hS0_eq]
    have hd1 : Disjoint Sneg (S0 i) := Finset.disjoint_filter.mpr fun _ _ h1 h2 => (ne_of_lt h1) h2
    have hd2 : Disjoint (Sneg ∪ S0 i) (Spos i) := Finset.disjoint_left.mpr fun e he1 he2 => by
      have hpos := (Finset.mem_filter.mp he2).2
      rcases Finset.mem_union.mp he1 with h1 | h2
      · exact not_lt_of_gt hpos (Finset.mem_filter.mp h1).2
      · exact (ne_of_gt hpos) (Finset.mem_filter.mp h2).2
    have hunion : (F_trunc i).coeff.support = (Sneg ∪ S0 i) ∪ Spos i := by
      ext e
      simp only [Sneg, S0, Spos, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro he
        rcases lt_trichotomy (e.1 * (b₀ : ℤ) + e.2 * (a₀ : ℤ)) 0 with hlt | heq | hgt
        · exact Or.inl (Or.inl ⟨he, hlt⟩)
        · exact Or.inl (Or.inr ⟨he, heq⟩)
        · exact Or.inr ⟨he, hgt⟩
      · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hd2, Finset.sum_union hd1]
  -- Bottom-up recurrence over `R = Localization.Away X`!
  have hrec := fun i => additiveOp_poly_bottom_up_recurrence (R := R) p (L i) (A_R i) (hA_R0 i)
  choose Q_cand Rem hQ0 hRem_eq hRem_spec using hrec
  have hbad_fin : ∀ i : Fin k, ∃ S : Finset K₀, ∀ τ₀ : K₀, (hτ₀ : (Polynomial.X : Polynomial K₀).eval τ₀ ≠ 0) →
      (Rem i).map (locAwayEvalHom Polynomial.X (RingHom.id K₀) τ₀ (by simpa using hτ₀)) = 0 →
      Rem i = 0 ∨ τ₀ ∈ S := by
    intro i
    by_cases h0 : Rem i = 0
    · exact ⟨∅, fun _ _ _ => Or.inl h0⟩
    · have hex : ∃ n : ℕ, (Rem i).coeff n ≠ 0 := by
        by_contra hall; push Not at hall
        exact h0 (by ext n; simpa using hall n)
      obtain ⟨n, hn⟩ := hex
      obtain ⟨S, hS⟩ := locAway_nonzero_finite_roots Polynomial.X ((Rem i).coeff n) hn
      refine ⟨S, fun τ₀ hτ₀ hmap0 => Or.inr (hS τ₀ hτ₀ ?_)⟩
      have hc := congrArg (fun f : Polynomial K₀ => f.coeff n) hmap0
      simpa using hc
  choose S_bad_i hS_bad_i using hbad_fin
  let S_bad : Finset K₀ := Finset.univ.biUnion S_bad_i
  let Good := { i : Fin k // Rem i = 0 }
  have hM_all : ∀ i : Fin k, ∃ M : ℕ, ∀ z₁ z₂ : K₀, vK (z₂ - z₁) < vK tK ^ M →
      ((∃ w' : K₀, (L i).eval p w' = z₂) ↔ (∃ w' : K₀, (L i).eval p w' = z₁)) :=
    fun i => henselian_additive_tpow_ball_invariance vK p htK0 htK1 hgen (L i)
  choose M_ball hM_ball using hM_all
  -- For every `τ₀ ∈ K₀^\times \ S_bad`, some `g : Good` solves `h0_P g / h0_Q g` at `τ₀`!
  have hgood_at : ∀ τ₀ : K₀, τ₀ ≠ 0 → τ₀ ∉ S_bad →
      ∃ g : Good, ∃ α : K₀, (L g.1).eval p α = (h0_P g.1).eval τ₀ / (h0_Q g.1).eval τ₀ := by
    intro τ₀ hτ₀ hτ₀_not
    let ev_τ : R →+* K₀ := locAwayEvalHom Polynomial.X (RingHom.id K₀) τ₀ (by simpa using hτ₀)
    -- Bound BOTH the positive-`π` sum of `F_trunc i` AND the Taylor remainder as `π₀ → 0`!
    have hN_each : ∀ i : Fin k, ∃ N' : ℕ, ∀ π₀ : K₀, π₀ ≠ 0 → vK π₀ ≤ vK tK ^ N' →
        1 + π₀ ^ (b₀ : ℤ) * τ₀ ^ (-vZ) ≠ 0 ∧
        vK ((∑ e ∈ Spos i, (F_trunc i).coeff e * τ₀ ^ (-vZ * e.1 + uZ * e.2) *
              π₀ ^ (e.1 * (b₀ : ℤ) + e.2 * (a₀ : ℤ))) +
            (π₀ ^ (b₀ : ℤ) * τ₀ ^ (-vZ)) ^ (M_trunc + 1 - c i) *
              bivarEval (S_tay i) (π₀ ^ (b₀ : ℤ) * τ₀ ^ (-vZ)) (π₀ ^ (a₀ : ℤ) * τ₀ ^ uZ) /
              ((1 + π₀ ^ (b₀ : ℤ) * τ₀ ^ (-vZ)) ^ (a i) * (π₀ ^ (a₀ : ℤ) * τ₀ ^ uZ) ^ (b i))) <
          vK tK ^ (M_ball i) := by
      intro i
      -- Write the positive-`π` sum as `π₀ * PosPoly(π₀)`!
      let PosPoly : Polynomial K₀ :=
        ∑ e ∈ Spos i,
          Polynomial.monomial ((e.1 * (b₀ : ℤ) + e.2 * (a₀ : ℤ)).toNat - 1)
            ((F_trunc i).coeff e * τ₀ ^ (-vZ * e.1 + uZ * e.2))
      obtain ⟨N₁', hN₁'⟩ := poly_mul_X_val_lt_tpow_w10 vK htK0 htK1 hgen PosPoly (M_ball i)
      -- Write the Taylor remainder as `π₀ * TayNum(π₀) / TayDen(π₀)` with `TayDen.coeff 0 ≠ 0`!
      have hexp_pos : 1 ≤ (M_trunc + 1 - c i) * b₀ - b i * a₀ := by
        have hb_le : b i ≤ b_max := Finset.le_sup (f := b) (Finset.mem_univ i)
        have hc_le : c i ≤ c_max := Finset.le_sup (f := c) (Finset.mem_univ i)
        have hbm : b i * N₁ ≤ b_max * N₁ := Nat.mul_le_mul_right N₁ hb_le
        have h1 : b i * N₁ + 3 ≤ M_trunc + 1 - c i := by dsimp only [M_trunc]; omega
        have h2 : b i * a₀ ≤ b i * (b₀ * N₁) := Nat.mul_le_mul_left (b i) ha₀_le
        have h3 : (b i * N₁ + 3) * b₀ ≤ (M_trunc + 1 - c i) * b₀ := Nat.mul_le_mul_right b₀ h1
        have h4 : b i * (b₀ * N₁) + 3 * b₀ = (b i * N₁ + 3) * b₀ := by ring
        omega
      let Ssub : Polynomial K₀ :=
        (S_tay i).sum fun r q =>
          q.sum fun s coeff =>
            Polynomial.monomial (r * b₀ + s * a₀) (coeff * (τ₀ ^ (-vZ)) ^ r * (τ₀ ^ uZ) ^ s)
      let c_fac : K₀ := (τ₀ ^ (-vZ)) ^ (M_trunc + 1 - c i) / (τ₀ ^ uZ) ^ (b i)
      let TayNum : Polynomial K₀ :=
        Polynomial.C c_fac * Polynomial.X ^ ((M_trunc + 1 - c i) * b₀ - b i * a₀ - 1) * Ssub
      let TayDen : Polynomial K₀ := (1 + Polynomial.C (τ₀ ^ (-vZ)) * Polynomial.X ^ b₀) ^ (a i)
      have hTayDen0 : TayDen.coeff 0 ≠ 0 := by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        simp [TayDen, zero_pow hb₀.ne']
      obtain ⟨N₂, hN₂⟩ := rat_tail_val_lt_tpow_w10 vK htK0 htK1 hgen TayNum TayDen hTayDen0 (M_ball i)
      -- Also ensure `vK (π₀ ^ b₀ * τ₀ ^ (-vZ)) < 1` so `1 + x₀ ≠ 0`!
      obtain ⟨N₃, hN₃⟩ := poly_mul_X_val_lt_tpow_w10 vK htK0 htK1 hgen
        (Polynomial.C (τ₀ ^ (-vZ)) * Polynomial.X ^ (b₀ - 1)) 1
      refine ⟨max (max N₁' N₂) N₃, fun π₀ hπ₀ hle => ?_⟩
      have hle1 : vK π₀ ≤ vK tK ^ N₁' := hle.trans (by
        rw [← Valuation.map_pow, ← Valuation.map_pow, val_pow_t_eq_zpow_w10 vK htK0, val_pow_t_eq_zpow_w10 vK htK0]
        exact zpow_val_le_w10 vK htK0 htK1 (by exact_mod_cast (le_max_left _ _).trans (le_max_left _ _)))
      have hle2 : vK π₀ ≤ vK tK ^ N₂ := hle.trans (by
        rw [← Valuation.map_pow, ← Valuation.map_pow, val_pow_t_eq_zpow_w10 vK htK0, val_pow_t_eq_zpow_w10 vK htK0]
        exact zpow_val_le_w10 vK htK0 htK1 (by exact_mod_cast (le_max_right _ _).trans (le_max_left _ _)))
      have hle3 : vK π₀ ≤ vK tK ^ N₃ := hle.trans (by
        rw [← Valuation.map_pow, ← Valuation.map_pow, val_pow_t_eq_zpow_w10 vK htK0, val_pow_t_eq_zpow_w10 vK htK0]
        exact zpow_val_le_w10 vK htK0 htK1 (by exact_mod_cast le_max_right _ _))
      have hx₀_lt1 : vK (π₀ ^ (b₀ : ℤ) * τ₀ ^ (-vZ)) < 1 := by
        have h3 := hN₃ π₀ hle3
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          pow_one] at h3
        have heq : π₀ ^ (b₀ : ℤ) * τ₀ ^ (-vZ) = π₀ * (τ₀ ^ (-vZ) * π₀ ^ (b₀ - 1)) := by
          rw [zpow_natCast]
          have : π₀ ^ b₀ = π₀ * π₀ ^ (b₀ - 1) := by rw [← pow_succ', Nat.sub_add_cancel hb₀]
          rw [this]; ring
        rw [heq]; exact h3.trans htK1
      have h1x₀ : 1 + π₀ ^ (b₀ : ℤ) * τ₀ ^ (-vZ) ≠ 0 := fun h0 => hx₀_lt1.ne (by
        rw [show π₀ ^ (b₀ : ℤ) * τ₀ ^ (-vZ) = -1 by linear_combination h0, Valuation.map_neg, map_one])
      refine ⟨h1x₀, (vK.map_add _ _).trans_lt (max_lt ?_ ?_)⟩
      · have hpos_eq : (∑ e ∈ Spos i, (F_trunc i).coeff e * τ₀ ^ (-vZ * e.1 + uZ * e.2) *
            π₀ ^ (e.1 * (b₀ : ℤ) + e.2 * (a₀ : ℤ))) = π₀ * PosPoly.eval π₀ := by
          dsimp only [PosPoly]
          change _ = π₀ * (Polynomial.evalRingHom π₀) _
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e he => ?_
          have hgt := (Finset.mem_filter.mp he).2
          rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
          have hexp : π₀ ^ (e.1 * (b₀ : ℤ) + e.2 * (a₀ : ℤ)) =
              π₀ * π₀ ^ ((e.1 * (b₀ : ℤ) + e.2 * (a₀ : ℤ)).toNat - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega), ← zpow_natCast,
              Int.toNat_of_nonneg (by omega)]
          rw [hexp]; ring
        rw [hpos_eq]; exact hN₁' π₀ hle1
      · have hSsub_eval : bivarEval (S_tay i) (π₀ ^ (b₀ : ℤ) * τ₀ ^ (-vZ)) (π₀ ^ (a₀ : ℤ) * τ₀ ^ uZ) =
            Ssub.eval π₀ := by
          dsimp only [Ssub, bivarEval]
          rw [Polynomial.sum_def]
          conv_lhs => rw [Polynomial.as_sum_support (S_tay i), Polynomial.map_sum]
          change (Polynomial.evalRingHom _) _ = (Polynomial.evalRingHom π₀) _
          rw [map_sum, map_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Polynomial.map_monomial, Polynomial.coe_evalRingHom, Polynomial.eval_monomial,
            Polynomial.coe_evalRingHom, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def,
            map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, mul_pow, mul_pow,
            zpow_natCast, zpow_natCast, ← pow_mul, ← pow_mul, pow_add]
          ring
        have htay_eq : (π₀ ^ (b₀ : ℤ) * τ₀ ^ (-vZ)) ^ (M_trunc + 1 - c i) *
              bivarEval (S_tay i) (π₀ ^ (b₀ : ℤ) * τ₀ ^ (-vZ)) (π₀ ^ (a₀ : ℤ) * τ₀ ^ uZ) /
              ((1 + π₀ ^ (b₀ : ℤ) * τ₀ ^ (-vZ)) ^ (a i) * (π₀ ^ (a₀ : ℤ) * τ₀ ^ uZ) ^ (b i)) =
            π₀ * (TayNum.eval π₀ / TayDen.eval π₀) := by
          rw [hSsub_eval]
          dsimp only [TayNum, TayDen, c_fac]
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_add, Polynomial.eval_one, zpow_natCast]
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm b₀, mul_comm a₀]
          have hπ_sp : π₀ ^ ((M_trunc + 1 - c i) * b₀) =
              π₀ ^ (b i * a₀) * (π₀ * π₀ ^ ((M_trunc + 1 - c i) * b₀ - b i * a₀ - 1)) := by
            rw [← pow_succ', Nat.sub_add_cancel hexp_pos, ← pow_add, Nat.add_sub_of_le (by omega)]
          rw [hπ_sp]
          have h1x_ne' : (1 + τ₀ ^ (-vZ) * π₀ ^ b₀) ^ (a i) ≠ 0 := by
            rw [show τ₀ ^ (-vZ) * π₀ ^ b₀ = π₀ ^ (b₀ : ℤ) * τ₀ ^ (-vZ) by rw [zpow_natCast]; ring]
            exact pow_ne_zero _ h1x₀
          have hπ_ba : π₀ ^ (b i * a₀) ≠ 0 := pow_ne_zero _ hπ₀
          have hτ_b : (τ₀ ^ uZ) ^ (b i) ≠ 0 := pow_ne_zero _ (zpow_ne_zero _ hτ₀)
          rw [show π₀ ^ b₀ * τ₀ ^ (-vZ) = τ₀ ^ (-vZ) * π₀ ^ b₀ by ring]
          field_simp [h1x_ne', hπ_ba, hτ_b]
        rw [htay_eq]; exact (hN₂ π₀ hle2).2
    choose N_i hN_i using hN_each
    let N : ℕ := Finset.univ.sup N_i
    have hsmall : ∀ π₀ : K₀, π₀ ≠ 0 → vK π₀ ≤ vK tK ^ N →
        ∃ i : Fin k, ∃ α : K₀, (L i).eval p α =
          ((A_R i).map ev_τ).eval π₀⁻¹ + (h0_P i).eval τ₀ / (h0_Q i).eval τ₀ + 0 := by
      intro π₀ hπ₀ hle
      have hle_all : ∀ i : Fin k, vK π₀ ≤ vK tK ^ (N_i i) := fun i => hle.trans (by
        rw [← Valuation.map_pow, ← Valuation.map_pow, val_pow_t_eq_zpow_w10 vK htK0, val_pow_t_eq_zpow_w10 vK htK0]
        exact zpow_val_le_w10 vK htK0 htK1 (by exact_mod_cast Finset.le_sup (f := N_i) (Finset.mem_univ i)))
      let x₀ : K₀ := π₀ ^ (b₀ : ℤ) * τ₀ ^ (-vZ)
      let y₀ : K₀ := π₀ ^ (a₀ : ℤ) * τ₀ ^ uZ
      have hx₀_ne : x₀ ≠ 0 := mul_ne_zero (zpow_ne_zero _ hπ₀) (zpow_ne_zero _ hτ₀)
      have hy₀_ne : y₀ ≠ 0 := mul_ne_zero (zpow_ne_zero _ hπ₀) (zpow_ne_zero _ hτ₀)
      -- Need `1 + x₀ ≠ 0`! If `k = 0`, `hK 1 1` is already vacuous; otherwise use `N_i ⟨0, ...⟩`!
      by_cases hk0 : k = 0
      · subst hk0
        obtain ⟨i, _⟩ := hK tK 1 ((Valuation.ne_zero_iff vK).mp htK0) one_ne_zero (fun h0 =>
          htK1.ne (by rw [show tK = -1 by linear_combination h0, Valuation.map_neg, map_one]))
        exact Fin.elim0 i
      · have h1x₀ : 1 + x₀ ≠ 0 := (hN_i ⟨0, Nat.pos_of_ne_zero hk0⟩ π₀ hπ₀ (hle_all _)).1
        obtain ⟨i, z, hz⟩ := hK x₀ y₀ hx₀_ne hy₀_ne h1x₀
        have hsp1 := hdecomp (RingHom.id K₀) x₀ y₀ hx₀_ne hy₀_ne h1x₀ i
        have hsp2 := hF_split (RingHom.id K₀) π₀ τ₀ hπ₀ hτ₀ i
        simp only [bivarMap, Polynomial.map_id, Polynomial.mapRingHom_id, RingHom.id_apply] at hsp1 hsp2
        have hz' : (L i).eval p z =
            ((A_R i).map ev_τ).eval π₀⁻¹ + (h0_P i).eval τ₀ / (h0_Q i).eval τ₀ +
            ((∑ e ∈ Spos i, (F_trunc i).coeff e * τ₀ ^ (-vZ * e.1 + uZ * e.2) *
                π₀ ^ (e.1 * (b₀ : ℤ) + e.2 * (a₀ : ℤ))) +
              x₀ ^ (M_trunc + 1 - c i) * bivarEval (S_tay i) x₀ y₀ /
                ((1 + x₀) ^ (a i) * y₀ ^ (b i))) := by
          rw [hz, hsp1, hsp2]; dsimp only [ev_τ]; ring
        have hclose : vK ((((A_R i).map ev_τ).eval π₀⁻¹ + (h0_P i).eval τ₀ / (h0_Q i).eval τ₀ +
            ((∑ e ∈ Spos i, (F_trunc i).coeff e * τ₀ ^ (-vZ * e.1 + uZ * e.2) *
                π₀ ^ (e.1 * (b₀ : ℤ) + e.2 * (a₀ : ℤ))) +
              x₀ ^ (M_trunc + 1 - c i) * bivarEval (S_tay i) x₀ y₀ /
                ((1 + x₀) ^ (a i) * y₀ ^ (b i)))) -
            (((A_R i).map ev_τ).eval π₀⁻¹ + (h0_P i).eval τ₀ / (h0_Q i).eval τ₀)) < vK tK ^ (M_ball i) := by
          simpa [x₀, y₀] using (hN_i i π₀ hπ₀ (hle_all i)).2
        obtain ⟨α, hα⟩ := (hM_ball i _ _ hclose).mp ⟨z, hz'⟩
        exact ⟨i, α, by simpa using hα⟩
    have hA_ev0 : ∀ i : Fin k, ((A_R i).map ev_τ).coeff 0 = 0 := fun i => by
      rw [Polynomial.coeff_map, hA_R0 i, map_zero]
    obtain ⟨i, ⟨q, hq0, hAq⟩, ⟨α, hα⟩⟩ :=
      additive_disj_polar_rigidity vK p htK0 htK1 hgen hcartier L
        (fun i => (A_R i).map ev_τ) hA_ev0 (fun i => (h0_P i).eval τ₀ / (h0_Q i).eval τ₀)
        (fun _ _ => 0) N (fun _ γ hγ => ⟨0, fun _ _ _ => by simpa using hγ⟩) hsmall
    have hRem0 : (Rem i).map ev_τ = 0 :=
      (hRem_spec i ev_τ (fun c => locAwayEvalHom_const Polynomial.X (RingHom.id K₀) τ₀ _ c) q hq0 hAq).2
    have hRem_i : Rem i = 0 := by
      rcases hS_bad_i i τ₀ (by simpa using hτ₀) hRem0 with h0 | hmem
      · exact h0
      · exact absurd (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hmem⟩) hτ₀_not
    exact ⟨⟨i, hRem_i⟩, α, hα⟩
  -- Since `w τHs = 1`, write `τHs = σ c_τ + ε_τ` and pick `τ₀` near `c_τ` avoiding `S_bad`!
  obtain ⟨c_τ, hc_τ⟩ := hres τHs hwτ.le
  let ε_τ : Hs := τHs - σ c_τ
  have hτ_eq : τHs = σ c_τ + ε_τ := by dsimp only [ε_τ]; ring
  have hc_τ_ne : c_τ ≠ 0 := by
    intro h0; subst h0; rw [map_zero, sub_zero] at hc_τ; exact hc_τ.ne hwτ
  let m := Fintype.card Good
  let eGood : Fin m ≃ Good := (Fintype.equivFin Good).symm
  have hQc : ∀ j : Fin m, (h0_Q (eGood j).1).eval c_τ ≠ 0 := fun j => by
    simp [h0_Q, pow_ne_zero _ hc_τ_ne]
  obtain ⟨τ₀, hτ₀_not, _, hτ₀_close⟩ :=
    exists_nearby_avoiding_finset_rat_close vK htK0 htK1 hgen c_τ (insert 0 S_bad)
      (fun j => h0_P (eGood j).1) (fun j => h0_Q (eGood j).1) hQc (fun j => M_ball (eGood j).1)
  have hτ₀_ne : τ₀ ≠ 0 := fun h0 => hτ₀_not (by subst h0; exact Finset.mem_insert_self _ _)
  have hτ₀_notS : τ₀ ∉ S_bad := fun hm => hτ₀_not (Finset.mem_insert_of_mem hm)
  obtain ⟨g₀, α₀, hα₀⟩ := hgood_at τ₀ hτ₀_ne hτ₀_notS
  let j₀ : Fin m := eGood.symm g₀
  have hej₀ : eGood j₀ = g₀ := eGood.apply_symm_apply g₀
  have hclose := hτ₀_close j₀
  rw [hej₀] at hclose
  obtain ⟨α₁, hα₁⟩ := (hM_ball g₀.1 _ _ hclose).mp ⟨α₀, hα₀⟩
  let i₀ : Fin k := g₀.1
  have hA_eq : A_R i₀ = evalPolyAlg (L i₀) p (Q_cand i₀) :=
    sub_eq_zero.mp (hRem_eq i₀ ▸ g₀.2)
  let ev_Hs : R →+* Hs := locAwayEvalHom Polynomial.X σ τHs (by simpa using hτHs_ne)
  -- Bound the three `𝔪_w` error pieces in `Hs`:
  have herr1 : w (((h0_P i₀).map σ).eval τHs / ((h0_Q i₀).map σ).eval τHs -
      σ ((h0_P i₀).eval c_τ / (h0_Q i₀).eval c_τ)) < 1 := by
    rw [map_div₀, hτ_eq]
    have hQ_ne : (h0_Q i₀).eval c_τ ≠ 0 := by have := hQc j₀; rwa [hej₀] at this
    have ha₀' : w (σ ((h0_P i₀).eval c_τ)) ≤ 1 := by
      by_cases h0 : (h0_P i₀).eval c_τ = 0
      · rw [h0, map_zero, Valuation.map_zero]; exact zero_le
      · exact (htriv _ h0).le
    exact (w_div_diff_lt1 w ha₀' (htriv _ hQ_ne)
      (univar_poly_w_diff_lt1 w σ htriv (h0_P i₀) hc_τ)
      (univar_poly_w_diff_lt1 w σ htriv (h0_Q i₀) hc_τ)).2
  have herr2 : w (∑ e ∈ Spos i₀, σ ((F_trunc i₀).coeff e) * τHs ^ (-vZ * e.1 + uZ * e.2) *
      πHs ^ (e.1 * (b₀ : ℤ) + e.2 * (a₀ : ℤ))) < 1 := by
    have hS : ∀ s : Finset (ℤ × ℤ), (∀ e ∈ s, 0 < e.1 * (b₀ : ℤ) + e.2 * (a₀ : ℤ)) →
        w (∑ e ∈ s, σ ((F_trunc i₀).coeff e) * τHs ^ (-vZ * e.1 + uZ * e.2) *
          πHs ^ (e.1 * (b₀ : ℤ) + e.2 * (a₀ : ℤ))) < 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert e s he ih =>
        intro hmem
        rw [Finset.sum_insert he]
        refine (w.map_add _ _).trans_lt (max_lt ?_ (ih fun r hr => hmem r (Finset.mem_insert_of_mem hr)))
        have hpos := hmem e (Finset.mem_insert_self e s)
        rw [Valuation.map_mul, Valuation.map_mul, map_zpow₀, map_zpow₀, hwτ, one_zpow, mul_one]
        have hc_le : w (σ ((F_trunc i₀).coeff e)) ≤ 1 := by
          by_cases h0 : (F_trunc i₀).coeff e = 0
          · rw [h0, map_zero, Valuation.map_zero]; exact zero_le
          · exact (htriv _ h0).le
        have hπ_pow_lt : w πHs ^ (e.1 * (b₀ : ℤ) + e.2 * (a₀ : ℤ)) < 1 := by
          obtain ⟨d, hd⟩ : ∃ d : ℕ, e.1 * (b₀ : ℤ) + e.2 * (a₀ : ℤ) = (d + 1 : ℕ) :=
            ⟨(e.1 * (b₀ : ℤ) + e.2 * (a₀ : ℤ) - 1).toNat, by omega⟩
          rw [hd, zpow_natCast, pow_succ']
          calc w πHs * w πHs ^ d ≤ w πHs * 1 := mul_le_mul_of_nonneg_left (pow_le_one' hwπ_lt.le d) zero_le
            _ = w πHs := mul_one _
            _ < 1 := hwπ_lt
        calc w (σ ((F_trunc i₀).coeff e)) * w πHs ^ (e.1 * (b₀ : ℤ) + e.2 * (a₀ : ℤ))
            ≤ 1 * w πHs ^ (e.1 * (b₀ : ℤ) + e.2 * (a₀ : ℤ)) := mul_le_mul_of_nonneg_right hc_le zero_le
          _ = w πHs ^ (e.1 * (b₀ : ℤ) + e.2 * (a₀ : ℤ)) := one_mul _
          _ < 1 := hπ_pow_lt
    exact hS _ fun e he => (Finset.mem_filter.mp he).2
  have herr3 : w (x ^ (M_trunc + 1 - c i₀) * bivarEval (bivarMap σ (S_tay i₀)) x y /
      ((1 + x) ^ (a i₀) * y ^ (b i₀))) < 1 := by
    have hnum_le : w (bivarEval (bivarMap σ (S_tay i₀)) x y) ≤ 1 :=
      bivar_poly_w_le1 w σ htriv (S_tay i₀) hwx_lt.le hwy_lt.le
    rw [map_div₀, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
      Valuation.map_pow, hw1x, one_pow, one_mul, div_eq_mul_inv]
    have hge_exp : b i₀ * N₁ + 3 ≤ M_trunc + 1 - c i₀ := by
      have hb_le : b i₀ ≤ b_max := Finset.le_sup (f := b) (Finset.mem_univ i₀)
      have hc_le : c i₀ ≤ c_max := Finset.le_sup (f := c) (Finset.mem_univ i₀)
      have hbm : b i₀ * N₁ ≤ b_max * N₁ := Nat.mul_le_mul_right N₁ hb_le
      dsimp only [M_trunc]; omega
    have hwx_lt_wy : w x ^ (M_trunc + 1 - c i₀) < w y ^ (b i₀) := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge_exp
      rw [hd, pow_add, pow_add, mul_comm (b i₀) N₁, pow_mul]
      have hwx3_lt1 : w x ^ 3 < 1 := by
        rw [pow_succ']
        calc w x * w x ^ 2 ≤ w x * 1 := mul_le_mul_of_nonneg_left (pow_le_one' hwx_lt.le 2) zero_le
          _ = w x := mul_one _
          _ < 1 := hwx_lt
      calc (w x ^ N₁) ^ (b i₀) * w x ^ 3 * w x ^ d
          ≤ w y ^ (b i₀) * w x ^ 3 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left' hN₁ _) zero_le)
              (pow_le_one' hwx_lt.le d) zero_le zero_le
        _ = w y ^ (b i₀) * w x ^ 3 := mul_one _
        _ < w y ^ (b i₀) * 1 := mul_lt_mul_of_pos_left hwx3_lt1 (pow_pos hwy_pos _)
        _ = w y ^ (b i₀) := mul_one _
    have hwy_b_pos : 0 < w y ^ (b i₀) := pow_pos hwy_pos (b i₀)
    calc w x ^ (M_trunc + 1 - c i₀) * w (bivarEval (bivarMap σ (S_tay i₀)) x y) * (w y ^ (b i₀))⁻¹
        ≤ w x ^ (M_trunc + 1 - c i₀) * 1 * (w y ^ (b i₀))⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum_le zero_le) zero_le
      _ = w x ^ (M_trunc + 1 - c i₀) * (w y ^ (b i₀))⁻¹ := by rw [mul_one]
      _ < w y ^ (b i₀) * (w y ^ (b i₀))⁻¹ := mul_lt_mul_of_pos_right hwx_lt_wy (inv_pos.mpr hwy_b_pos)
      _ = 1 := mul_inv_cancel₀ hwy_b_pos.ne'
  have htot_err : w ((((h0_P i₀).map σ).eval τHs / ((h0_Q i₀).map σ).eval τHs -
      σ ((h0_P i₀).eval c_τ / (h0_Q i₀).eval c_τ)) +
      ((∑ e ∈ Spos i₀, σ ((F_trunc i₀).coeff e) * τHs ^ (-vZ * e.1 + uZ * e.2) *
          πHs ^ (e.1 * (b₀ : ℤ) + e.2 * (a₀ : ℤ))) +
        x ^ (M_trunc + 1 - c i₀) * bivarEval (bivarMap σ (S_tay i₀)) x y /
          ((1 + x) ^ (a i₀) * y ^ (b i₀)))) < 1 :=
    (w.map_add _ _).trans_lt (max_lt herr1 ((w.map_add _ _).trans_lt (max_lt herr2 herr3)))
  obtain ⟨u_tail, _, hu_tail⟩ := coarse_henselian_additive_maxIdeal_surj w p σ htriv (L i₀) htot_err
  refine ⟨i₀, ((Q_cand i₀).map ev_Hs).eval πHs⁻¹ + σ α₁ + u_tail, ?_⟩
  rw [hdecomp σ x y hx_ne hy_ne h1x_ne i₀, ((L i₀).map σ).eval_add p, ((L i₀).map σ).eval_add p,
    additiveOp_map_eval_σ, hα₁, hu_tail]
  have hF_Hs := hF_split σ πHs τHs hπHs_ne hτHs_ne i₀
  rw [← hx_eq, ← hy_eq] at hF_Hs
  rw [hF_Hs]
  have hQ_eval : ((L i₀).map σ).eval p (((Q_cand i₀).map ev_Hs).eval πHs⁻¹) =
      ((A_R i₀).map ev_Hs).eval πHs⁻¹ := by
    rw [hA_eq, evalPolyAlg_map (L i₀) p (Q_cand i₀) ev_Hs σ
      (fun c => locAwayEvalHom_const Polynomial.X σ τHs _ c), ((L i₀).map σ).evalPoly_eval p]
  rw [hQ_eval]
  ring

/-- **Normal-Form Case 4b (Comparable & Incommensurable `w x < 1, w y < 1, w x ^ N₁ ≤ w y`,
`∀ (a, b) ≠ (0, 0), γ₁^a * γ₂^b ≠ 1`):**
Uses `@helper-bee`'s `#124` tropical slope approximation `exists_pos_slope_preserving_val_order` +
bottom-up recurrence over `BivarLaurent K₀` + `bivarLaurent_exists_avoid_finset` + `w`-Hensel! -/
private lemma m04_case_comparable_incommensurable
    {K₀ Hs : Type u} [Field K₀] [Field Hs]
    {Γ₀ ΓHs : Type v} [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero ΓHs]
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
    {k : ℕ} (L : Fin k → SeparableAdditiveOp K₀)
    (P : Fin k → Polynomial (Polynomial K₀)) (a b c : Fin k → ℕ)
    (hK : ∀ x y : K₀, x ≠ 0 → y ≠ 0 → 1 + x ≠ 0 →
      ∃ i : Fin k, ∃ z : K₀,
        (L i).eval p z = bivarEval (P i) x y / (x ^ (c i) * (1 + x) ^ (a i) * y ^ (b i)))
    {x y : Hs} (hx_ne : x ≠ 0) (hy_ne : y ≠ 0)
    (hwx_lt : stdCoarsen vHs htHs0 htHs_lt hγ_max x < 1)
    (hwy_lt : stdCoarsen vHs htHs0 htHs_lt hγ_max y < 1)
    {N₁ : ℕ} (hN₁ : stdCoarsen vHs htHs0 htHs_lt hγ_max x ^ N₁ ≤ stdCoarsen vHs htHs0 htHs_lt hγ_max y)
    (hindep : ∀ a_z b_z : ℤ, (a_z, b_z) ≠ (0, 0) →
      Units.mk0 (stdCoarsen vHs htHs0 htHs_lt hγ_max x) ((Valuation.ne_zero_iff _).mpr hx_ne) ^ a_z *
      Units.mk0 (stdCoarsen vHs htHs0 htHs_lt hγ_max y) ((Valuation.ne_zero_iff _).mpr hy_ne) ^ b_z ≠ 1) :
    ∃ i : Fin k, ∃ z : Hs,
      ((L i).map σ).eval p z =
        bivarEval (bivarMap σ (P i)) x y / (x ^ (c i) * (1 + x) ^ (a i) * y ^ (b i)) := by
  classical
  let w := stdCoarsen vHs htHs0 htHs_lt hγ_max
  have : HenselianLocalRing (ValRing w) := henselianLocalRing_stdCoarsen vHs htHs0 htHs_lt hγ_max
  have hwx_ne : w x ≠ 0 := (Valuation.ne_zero_iff w).mpr hx_ne
  have hwy_ne : w y ≠ 0 := (Valuation.ne_zero_iff w).mpr hy_ne
  have hwx_pos : 0 < w x := zero_lt_iff.mpr hwx_ne
  have hwy_pos : 0 < w y := zero_lt_iff.mpr hwy_ne
  have hw1x : w (1 + x) = 1 := by
    rw [w.map_add_of_distinct_val (by simpa using hwx_lt.ne'), max_eq_left (by simpa using hwx_lt.le), map_one]
  have h1x_ne : 1 + x ≠ 0 := (Valuation.ne_zero_iff w).mp (by rw [hw1x]; exact one_ne_zero)
  let b_max : ℕ := Finset.univ.sup b
  let c_max : ℕ := Finset.univ.sup c
  let M_trunc : ℕ := b_max * N₁ + c_max + 2
  have hM_ge : ∀ i : Fin k, c i ≤ M_trunc + 1 := fun i => by
    have : c i ≤ c_max := Finset.le_sup (f := c) (Finset.mem_univ i)
    dsimp only [M_trunc]; omega
  obtain ⟨F_trunc, S_tay, hdecomp⟩ := m04_taylor_trunc_decomp P a b c M_trunc hM_ge
  let γ₁ := Units.mk0 (w x) hwx_ne
  let γ₂ := Units.mk0 (w y) hwy_ne
  let S_all : Finset (ℤ × ℤ) :=
    insert (0, 0) ((Finset.univ.biUnion fun i : Fin k => (F_trunc i).coeff.support) ∪
      Finset.univ.image (fun i : Fin k => (((M_trunc + 1 - c i : ℕ) : ℤ), -((b i : ℕ) : ℤ))))
  obtain ⟨A, B, hA_pos, hB_pos, hslope_sign, hslope_inj⟩ :=
    exists_pos_slope_preserving_val_order (γ₁ := γ₁) (γ₂ := γ₂) hwx_lt hwy_lt hindep S_all
  have hunit_val_eq : ∀ e : ℤ × ℤ, ((γ₁ ^ e.1 * γ₂ ^ e.2 : _) : _) = w x ^ e.1 * w y ^ e.2 := by
    intro e
    simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, γ₁, γ₂, Units.val_mk0]
  -- Every tail exponent `(M_trunc + 1 - c i, -b i)` satisfies `(M_trunc + 1 - c i)*B - b i*A > 0`!
  have htail_slope_pos : ∀ i : Fin k,
      0 < ((M_trunc + 1 - c i : ℕ) : ℤ) * (B : ℤ) + (-((b i : ℕ) : ℤ)) * (A : ℤ) := by
    intro i
    let e_t : ℤ × ℤ := (((M_trunc + 1 - c i : ℕ) : ℤ), -((b i : ℕ) : ℤ))
    have he_mem : e_t ∈ S_all := Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
    have he_ne0 : e_t ≠ (0, 0) := by
      intro h0
      have h1 := congrArg Prod.fst h0
      have hc_le : c i ≤ c_max := Finset.le_sup (f := c) (Finset.mem_univ i)
      dsimp only [e_t, M_trunc] at h1; omega
    have hge_exp : b i * N₁ + 3 ≤ M_trunc + 1 - c i := by
      have hb_le : b i ≤ b_max := Finset.le_sup (f := b) (Finset.mem_univ i)
      have hc_le : c i ≤ c_max := Finset.le_sup (f := c) (Finset.mem_univ i)
      have hbm : b i * N₁ ≤ b_max * N₁ := Nat.mul_le_mul_right N₁ hb_le
      dsimp only [M_trunc]; omega
    have hlt1 : (γ₁ ^ e_t.1 * γ₂ ^ e_t.2).val < 1 := by
      rw [hunit_val_eq]
      dsimp only [e_t]
      rw [zpow_neg, zpow_natCast, zpow_natCast]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge_exp
      have hwx_lt_wy : w x ^ (M_trunc + 1 - c i) < w y ^ (b i) := by
        rw [hd, pow_add, pow_add, mul_comm (b i) N₁, pow_mul]
        have hwx3_lt1 : w x ^ 3 < 1 := by
          rw [pow_succ']
          calc w x * w x ^ 2 ≤ w x * 1 := mul_le_mul_of_nonneg_left (pow_le_one' hwx_lt.le 2) zero_le
            _ = w x := mul_one _
            _ < 1 := hwx_lt
        calc (w x ^ N₁) ^ (b i) * w x ^ 3 * w x ^ d
            ≤ w y ^ (b i) * w x ^ 3 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left' hN₁ _) zero_le)
                (pow_le_one' hwx_lt.le d) zero_le zero_le
          _ = w y ^ (b i) * w x ^ 3 := mul_one _
          _ < w y ^ (b i) * 1 := mul_lt_mul_of_pos_left hwx3_lt1 (pow_pos hwy_pos _)
          _ = w y ^ (b i) := mul_one _
      have hwy_b_pos : 0 < w y ^ (b i) := pow_pos hwy_pos (b i)
      calc w x ^ (M_trunc + 1 - c i) * (w y ^ (b i))⁻¹
          < w y ^ (b i) * (w y ^ (b i))⁻¹ := mul_lt_mul_of_pos_right hwx_lt_wy (inv_pos.mpr hwy_b_pos)
        _ = 1 := mul_inv_cancel₀ hwy_b_pos.ne'
    have hnot_neg : ¬ (e_t.1 * (B : ℤ) + e_t.2 * (A : ℤ) < 0) := fun hneg =>
      lt_asymm hlt1 ((hslope_sign e_t he_mem he_ne0).mpr hneg)
    have hne_zero : e_t.1 * (B : ℤ) + e_t.2 * (A : ℤ) ≠ 0 := by
      have h := hslope_inj e_t he_mem (0, 0) (Finset.mem_insert_self _ _) he_ne0
      simpa using h
    dsimp only [e_t] at hnot_neg hne_zero
    omega
  -- Build polar polynomial `A_R i : Polynomial (BivarLaurent K₀)`!
  have : CharP (BivarLaurent K₀) p := bivarLaurent_charP p
  let Sneg (i : Fin k) : Finset (ℤ × ℤ) :=
    (F_trunc i).coeff.support.filter (fun e => e.1 * (B : ℤ) + e.2 * (A : ℤ) < 0)
  let Spos (i : Fin k) : Finset (ℤ × ℤ) :=
    (F_trunc i).coeff.support.filter (fun e => 0 < e.1 * (B : ℤ) + e.2 * (A : ℤ))
  let A_R (i : Fin k) : Polynomial (BivarLaurent K₀) :=
    ∑ e ∈ Sneg i,
      Polynomial.monomial (-(e.1 * (B : ℤ) + e.2 * (A : ℤ))).toNat
        (AddMonoidAlgebra.single e ((F_trunc i).coeff e))
  have hA_R0 : ∀ i : Fin k, (A_R i).coeff 0 = 0 := fun i => by
    dsimp only [A_R]
    change (Polynomial.lcoeff (BivarLaurent K₀) 0) _ = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun e he => ?_
    have hlt := (Finset.mem_filter.mp he).2
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (by omega)]
  -- Exact evaluation of `evalBivarLaurent φ (F_trunc i) (l₁ * u^B) (l₂ * u^A)`!
  have hF_split : ∀ {M : Type u} [Field M] (φ : K₀ →+* M) (l₁ l₂ u : M)
      (hl₁ : l₁ ≠ 0) (hl₂ : l₂ ≠ 0) (hu : u ≠ 0) (i : Fin k),
      evalBivarLaurent φ (F_trunc i) (l₁ * u ^ B) (l₂ * u ^ A) =
        ((A_R i).map (evalBivarLaurentHom φ hl₁ hl₂)).eval u⁻¹ +
        φ ((F_trunc i).coeff (0, 0)) +
        ∑ e ∈ Spos i, φ ((F_trunc i).coeff e) * l₁ ^ e.1 * l₂ ^ e.2 *
          u ^ (e.1 * (B : ℤ) + e.2 * (A : ℤ)) := by
    intro M _ φ l₁ l₂ u hl₁ hl₂ hu i
    have hmon_eq : ∀ e : ℤ × ℤ,
        φ ((F_trunc i).coeff e) * (l₁ * u ^ B) ^ e.1 * (l₂ * u ^ A) ^ e.2 =
        φ ((F_trunc i).coeff e) * l₁ ^ e.1 * l₂ ^ e.2 * u ^ (e.1 * (B : ℤ) + e.2 * (A : ℤ)) := by
      intro e
      rw [mul_zpow, mul_zpow, ← zpow_natCast u B, ← zpow_natCast u A, ← zpow_mul, ← zpow_mul,
        zpow_add₀ hu, mul_comm (B : ℤ) e.1, mul_comm (A : ℤ) e.2]
      ring
    have hA_eval : ((A_R i).map (evalBivarLaurentHom φ hl₁ hl₂)).eval u⁻¹ =
        ∑ e ∈ Sneg i, φ ((F_trunc i).coeff e) * l₁ ^ e.1 * l₂ ^ e.2 *
          u ^ (e.1 * (B : ℤ) + e.2 * (A : ℤ)) := by
      dsimp only [A_R]
      rw [Polynomial.map_sum]
      change (Polynomial.evalRingHom u⁻¹) _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      have hlt := (Finset.mem_filter.mp he).2
      rw [Polynomial.map_monomial, Polynomial.coe_evalRingHom, Polynomial.eval_monomial,
        evalBivarLaurentHom_apply, evalBivarLaurent, inv_pow, ← zpow_natCast, ← zpow_neg,
        Int.toNat_of_nonneg (by omega), neg_neg]
      change (Finsupp.single e ((F_trunc i).coeff e)).sum (fun e d => φ d * l₁ ^ e.1 * l₂ ^ e.2) * _ = _
      rw [Finsupp.sum_single_index (by simp)]
    rw [hA_eval]
    unfold evalBivarLaurent
    rw [Finsupp.sum]
    have hterm : ∑ e ∈ (F_trunc i).coeff.support,
        φ ((F_trunc i).coeff e) * (l₁ * u ^ B) ^ e.1 * (l₂ * u ^ A) ^ e.2 =
        ∑ e ∈ (F_trunc i).coeff.support,
          φ ((F_trunc i).coeff e) * l₁ ^ e.1 * l₂ ^ e.2 * u ^ (e.1 * (B : ℤ) + e.2 * (A : ℤ)) :=
      Finset.sum_congr rfl fun e _ => hmon_eq e
    rw [hterm]
    -- Partition `support` into `Sneg i`, `{(0, 0)}` (if in support), and `Spos i`!
    have h0_only : ∀ e ∈ (F_trunc i).coeff.support, e.1 * (B : ℤ) + e.2 * (A : ℤ) = 0 → e = (0, 0) := by
      intro e he h0
      by_contra hne
      have he_all : e ∈ S_all := Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, he⟩))
      exact hslope_inj e he_all (0, 0) (Finset.mem_insert_self _ _) hne (by simpa using h0)
    have hd_np : Disjoint (Sneg i) (Spos i) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
    have h0_not_np : (0, 0) ∉ Sneg i ∪ Spos i := by
      simp [Sneg, Spos]
    by_cases h0_mem : (0, 0) ∈ (F_trunc i).coeff.support
    · have hunion : (F_trunc i).coeff.support = insert (0, 0) (Sneg i ∪ Spos i) := by
        ext e
        simp only [Sneg, Spos, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro he
          rcases lt_trichotomy (e.1 * (B : ℤ) + e.2 * (A : ℤ)) 0 with hlt | heq | hgt
          · exact Or.inr (Or.inl ⟨he, hlt⟩)
          · exact Or.inl (h0_only e he heq)
          · exact Or.inr (Or.inr ⟨he, hgt⟩)
        · rintro (rfl | (⟨he, _⟩ | ⟨he, _⟩))
          · exact h0_mem
          · exact he
          · exact he
      conv_lhs => rw [hunion]
      rw [Finset.sum_insert h0_not_np, Finset.sum_union hd_np]
      simp only [zpow_zero, mul_one, zero_mul, add_zero]
      ring
    · have hc0 : (F_trunc i).coeff (0, 0) = 0 := Finsupp.notMem_support_iff.mp h0_mem
      have hunion : (F_trunc i).coeff.support = Sneg i ∪ Spos i := by
        ext e
        simp only [Sneg, Spos, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro he
          rcases lt_trichotomy (e.1 * (B : ℤ) + e.2 * (A : ℤ)) 0 with hlt | heq | hgt
          · exact Or.inl ⟨he, hlt⟩
          · exact absurd (h0_only e he heq ▸ he) h0_mem
          · exact Or.inr ⟨he, hgt⟩
        · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
      conv_lhs => rw [hunion]
      rw [Finset.sum_union hd_np, hc0, map_zero, add_zero]
  -- Bottom-up recurrence over `BivarLaurent K₀`!
  have hrec := fun i => additiveOp_poly_bottom_up_recurrence (R := BivarLaurent K₀) p (L i) (A_R i) (hA_R0 i)
  choose Q_cand Rem hQ0 hRem_eq hRem_spec using hrec
  -- Pick `(l₁, l₂) ∈ K₀^\times × K₀^\times` avoiding ALL nonzero `Rem i`!
  let Bad := { i : Fin k // Rem i ≠ 0 }
  have hbad_coeff : ∀ j : Bad, ∃ n : ℕ, (Rem j.1).coeff n ≠ 0 := fun j => by
    by_contra hall; push Not at hall
    exact j.2 (by ext n m; rw [hall n]; simp)
  let mBad := Fintype.card Bad
  let eBad : Fin mBad ≃ Bad := (Fintype.equivFin Bad).symm
  let badG : Fin mBad → BivarLaurent K₀ := fun j =>
    (Rem (eBad j).1).coeff (Classical.choose (hbad_coeff (eBad j)))
  obtain ⟨l₁, l₂, hl₁, hl₂, havoid⟩ :=
    bivarLaurent_exists_avoid_finset vK htK0 htK1 badG (fun j => Classical.choose_spec (hbad_coeff (eBad j)))
  -- Now run 1-var polar rigidity along `u ↦ (l₁ * u^B, l₂ * u^A)` as `u → 0` in `K₀^\times`!
  let ev_l : BivarLaurent K₀ →+* K₀ := evalBivarLaurentHom (RingHom.id K₀) hl₁ hl₂
  have hM_all : ∀ i : Fin k, ∃ M : ℕ, ∀ z₁ z₂ : K₀, vK (z₂ - z₁) < vK tK ^ M →
      ((∃ w' : K₀, (L i).eval p w' = z₂) ↔ (∃ w' : K₀, (L i).eval p w' = z₁)) :=
    fun i => henselian_additive_tpow_ball_invariance vK p htK0 htK1 hgen (L i)
  choose M_ball hM_ball using hM_all
  have hN_each : ∀ i : Fin k, ∃ N' : ℕ, ∀ u : K₀, u ≠ 0 → vK u ≤ vK tK ^ N' →
      1 + l₁ * u ^ B ≠ 0 ∧
      vK ((∑ e ∈ Spos i, (F_trunc i).coeff e * l₁ ^ e.1 * l₂ ^ e.2 *
            u ^ (e.1 * (B : ℤ) + e.2 * (A : ℤ))) +
          (l₁ * u ^ B) ^ (M_trunc + 1 - c i) * bivarEval (S_tay i) (l₁ * u ^ B) (l₂ * u ^ A) /
            ((1 + l₁ * u ^ B) ^ (a i) * (l₂ * u ^ A) ^ (b i))) < vK tK ^ (M_ball i) := by
    intro i
    let PosPoly : Polynomial K₀ :=
      ∑ e ∈ Spos i,
        Polynomial.monomial ((e.1 * (B : ℤ) + e.2 * (A : ℤ)).toNat - 1)
          ((F_trunc i).coeff e * l₁ ^ e.1 * l₂ ^ e.2)
    obtain ⟨N₁', hN₁'⟩ := poly_mul_X_val_lt_tpow_w10 vK htK0 htK1 hgen PosPoly (M_ball i)
    have hexp_pos : 1 ≤ (M_trunc + 1 - c i) * B - b i * A := by
      have h := htail_slope_pos i
      have hlt : b i * A < (M_trunc + 1 - c i) * B := by
        exact_mod_cast (by linarith : ((b i : ℕ) : ℤ) * (A : ℤ) < ((M_trunc + 1 - c i : ℕ) : ℤ) * (B : ℤ))
      omega
    let Ssub : Polynomial K₀ :=
      (S_tay i).sum fun r q =>
        q.sum fun s coeff =>
          Polynomial.monomial (r * B + s * A) (coeff * l₁ ^ r * l₂ ^ s)
    let c_fac : K₀ := l₁ ^ (M_trunc + 1 - c i) / l₂ ^ (b i)
    let TayNum : Polynomial K₀ :=
      Polynomial.C c_fac * Polynomial.X ^ ((M_trunc + 1 - c i) * B - b i * A - 1) * Ssub
    let TayDen : Polynomial K₀ := (1 + Polynomial.C l₁ * Polynomial.X ^ B) ^ (a i)
    have hTayDen0 : TayDen.coeff 0 ≠ 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]; simp [TayDen, zero_pow hB_pos.ne']
    obtain ⟨N₂', hN₂'⟩ := rat_tail_val_lt_tpow_w10 vK htK0 htK1 hgen TayNum TayDen hTayDen0 (M_ball i)
    obtain ⟨N₃', hN₃'⟩ := poly_mul_X_val_lt_tpow_w10 vK htK0 htK1 hgen
      (Polynomial.C l₁ * Polynomial.X ^ (B - 1)) 1
    refine ⟨max (max N₁' N₂') N₃', fun u hu hle => ?_⟩
    have hle1 : vK u ≤ vK tK ^ N₁' := hle.trans (by
      rw [← Valuation.map_pow, ← Valuation.map_pow, val_pow_t_eq_zpow_w10 vK htK0, val_pow_t_eq_zpow_w10 vK htK0]
      exact zpow_val_le_w10 vK htK0 htK1 (by exact_mod_cast (le_max_left _ _).trans (le_max_left _ _)))
    have hle2 : vK u ≤ vK tK ^ N₂' := hle.trans (by
      rw [← Valuation.map_pow, ← Valuation.map_pow, val_pow_t_eq_zpow_w10 vK htK0, val_pow_t_eq_zpow_w10 vK htK0]
      exact zpow_val_le_w10 vK htK0 htK1 (by exact_mod_cast (le_max_right _ _).trans (le_max_left _ _)))
    have hle3 : vK u ≤ vK tK ^ N₃' := hle.trans (by
      rw [← Valuation.map_pow, ← Valuation.map_pow, val_pow_t_eq_zpow_w10 vK htK0, val_pow_t_eq_zpow_w10 vK htK0]
      exact zpow_val_le_w10 vK htK0 htK1 (by exact_mod_cast le_max_right _ _))
    have hx₀_lt1 : vK (l₁ * u ^ B) < 1 := by
      have h3 := hN₃' u hle3
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        pow_one] at h3
      have heq : l₁ * u ^ B = u * (l₁ * u ^ (B - 1)) := by
        have : u ^ B = u * u ^ (B - 1) := by rw [← pow_succ', Nat.sub_add_cancel hB_pos]
        rw [this]; ring
      rw [heq]; exact h3.trans htK1
    have h1x₀ : 1 + l₁ * u ^ B ≠ 0 := fun h0 => hx₀_lt1.ne (by
      rw [show l₁ * u ^ B = -1 by linear_combination h0, Valuation.map_neg, map_one])
    refine ⟨h1x₀, (vK.map_add _ _).trans_lt (max_lt ?_ ?_)⟩
    · have hpos_eq : (∑ e ∈ Spos i, (F_trunc i).coeff e * l₁ ^ e.1 * l₂ ^ e.2 *
          u ^ (e.1 * (B : ℤ) + e.2 * (A : ℤ))) = u * PosPoly.eval u := by
        dsimp only [PosPoly]
        change _ = u * (Polynomial.evalRingHom u) _
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        have hgt := (Finset.mem_filter.mp he).2
        rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
        have hexp : u ^ (e.1 * (B : ℤ) + e.2 * (A : ℤ)) =
            u * u ^ ((e.1 * (B : ℤ) + e.2 * (A : ℤ)).toNat - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega), ← zpow_natCast,
            Int.toNat_of_nonneg (by omega)]
        rw [hexp]; ring
      rw [hpos_eq]; exact hN₁' u hle1
    · have hSsub_eval : bivarEval (S_tay i) (l₁ * u ^ B) (l₂ * u ^ A) = Ssub.eval u := by
        dsimp only [Ssub, bivarEval]
        rw [Polynomial.sum_def]
        conv_lhs => rw [Polynomial.as_sum_support (S_tay i), Polynomial.map_sum]
        change (Polynomial.evalRingHom _) _ = (Polynomial.evalRingHom u) _
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Polynomial.map_monomial, Polynomial.coe_evalRingHom, Polynomial.eval_monomial,
          Polynomial.coe_evalRingHom, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def,
          map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, mul_pow, mul_pow,
          ← pow_mul, ← pow_mul, pow_add]
        ring
      have htay_eq : (l₁ * u ^ B) ^ (M_trunc + 1 - c i) * bivarEval (S_tay i) (l₁ * u ^ B) (l₂ * u ^ A) /
            ((1 + l₁ * u ^ B) ^ (a i) * (l₂ * u ^ A) ^ (b i)) =
          u * (TayNum.eval u / TayDen.eval u) := by
        rw [hSsub_eval]
        dsimp only [TayNum, TayDen, c_fac]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_add, Polynomial.eval_one]
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm B, mul_comm A]
        have hu_sp : u ^ ((M_trunc + 1 - c i) * B) =
            u ^ (b i * A) * (u * u ^ ((M_trunc + 1 - c i) * B - b i * A - 1)) := by
          rw [← pow_succ', Nat.sub_add_cancel hexp_pos, ← pow_add, Nat.add_sub_of_le (by omega)]
        rw [hu_sp]
        field_simp [pow_ne_zero _ h1x₀, pow_ne_zero _ hu, pow_ne_zero _ hl₂]
      rw [htay_eq]; exact (hN₂' u hle2).2
  choose N_i hN_i using hN_each
  let N : ℕ := Finset.univ.sup N_i
  have hsmall : ∀ u : K₀, u ≠ 0 → vK u ≤ vK tK ^ N →
      ∃ i : Fin k, ∃ α : K₀, (L i).eval p α =
        ((A_R i).map ev_l).eval u⁻¹ + (F_trunc i).coeff (0, 0) + 0 := by
    intro u hu hle
    have hle_all : ∀ i : Fin k, vK u ≤ vK tK ^ (N_i i) := fun i => hle.trans (by
      rw [← Valuation.map_pow, ← Valuation.map_pow, val_pow_t_eq_zpow_w10 vK htK0, val_pow_t_eq_zpow_w10 vK htK0]
      exact zpow_val_le_w10 vK htK0 htK1 (by exact_mod_cast Finset.le_sup (f := N_i) (Finset.mem_univ i)))
    by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨i, _⟩ := hK tK tK ((Valuation.ne_zero_iff vK).mp htK0) ((Valuation.ne_zero_iff vK).mp htK0)
        (fun h0 => htK1.ne (by rw [show tK = -1 by linear_combination h0, Valuation.map_neg, map_one]))
      exact Fin.elim0 i
    · have h1x₀ : 1 + l₁ * u ^ B ≠ 0 := (hN_i ⟨0, Nat.pos_of_ne_zero hk0⟩ u hu (hle_all _)).1
      obtain ⟨i, z, hz⟩ := hK (l₁ * u ^ B) (l₂ * u ^ A) (mul_ne_zero hl₁ (pow_ne_zero _ hu))
        (mul_ne_zero hl₂ (pow_ne_zero _ hu)) h1x₀
      have hsp1 := hdecomp (RingHom.id K₀) (l₁ * u ^ B) (l₂ * u ^ A)
        (mul_ne_zero hl₁ (pow_ne_zero _ hu)) (mul_ne_zero hl₂ (pow_ne_zero _ hu)) h1x₀ i
      have hsp2 := hF_split (RingHom.id K₀) l₁ l₂ u hl₁ hl₂ hu i
      simp only [bivarMap, Polynomial.map_id, Polynomial.mapRingHom_id, RingHom.id_apply] at hsp1 hsp2
      have hz' : (L i).eval p z =
          ((A_R i).map ev_l).eval u⁻¹ + (F_trunc i).coeff (0, 0) +
          ((∑ e ∈ Spos i, (F_trunc i).coeff e * l₁ ^ e.1 * l₂ ^ e.2 *
              u ^ (e.1 * (B : ℤ) + e.2 * (A : ℤ))) +
            (l₁ * u ^ B) ^ (M_trunc + 1 - c i) * bivarEval (S_tay i) (l₁ * u ^ B) (l₂ * u ^ A) /
              ((1 + l₁ * u ^ B) ^ (a i) * (l₂ * u ^ A) ^ (b i))) := by
        rw [hz, hsp1, hsp2]; dsimp only [ev_l]; ring
      have hclose : vK ((((A_R i).map ev_l).eval u⁻¹ + (F_trunc i).coeff (0, 0) +
          ((∑ e ∈ Spos i, (F_trunc i).coeff e * l₁ ^ e.1 * l₂ ^ e.2 *
              u ^ (e.1 * (B : ℤ) + e.2 * (A : ℤ))) +
            (l₁ * u ^ B) ^ (M_trunc + 1 - c i) * bivarEval (S_tay i) (l₁ * u ^ B) (l₂ * u ^ A) /
              ((1 + l₁ * u ^ B) ^ (a i) * (l₂ * u ^ A) ^ (b i)))) -
          (((A_R i).map ev_l).eval u⁻¹ + (F_trunc i).coeff (0, 0))) < vK tK ^ (M_ball i) := by
        simpa using (hN_i i u hu (hle_all i)).2
      obtain ⟨α, hα⟩ := (hM_ball i _ _ hclose).mp ⟨z, hz'⟩
      exact ⟨i, α, by simpa using hα⟩
  have hA_ev0 : ∀ i : Fin k, ((A_R i).map ev_l).coeff 0 = 0 := fun i => by
    rw [Polynomial.coeff_map, hA_R0 i, map_zero]
  obtain ⟨i₀, ⟨q₀, hq₀0, hAq₀⟩, ⟨α₀, hα₀⟩⟩ :=
    additive_disj_polar_rigidity vK p htK0 htK1 hgen hcartier L
      (fun i => (A_R i).map ev_l) hA_ev0 (fun i => (F_trunc i).coeff (0, 0))
      (fun _ _ => 0) N (fun _ γ hγ => ⟨0, fun _ _ _ => by simpa using hγ⟩) hsmall
  have hRem0 : (Rem i₀).map ev_l = 0 :=
    (hRem_spec i₀ ev_l (fun c => evalBivarLaurentHom_algebraMap (RingHom.id K₀) hl₁ hl₂ c) q₀ hq₀0 hAq₀).2
  have hRem_i0 : Rem i₀ = 0 := by
    by_contra hne
    let j : Fin mBad := eBad.symm ⟨i₀, hne⟩
    have hej : eBad j = ⟨i₀, hne⟩ := eBad.apply_symm_apply ⟨i₀, hne⟩
    apply havoid j
    dsimp only [badG]
    rw [hej]
    have hc := congrArg (fun f : Polynomial K₀ => f.coeff (Classical.choose (hbad_coeff ⟨i₀, hne⟩))) hRem0
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
    simpa [ev_l, evalBivarLaurentHom_apply] using hc
  have hA_eq : A_R i₀ = evalPolyAlg (L i₀) p (Q_cand i₀) :=
    sub_eq_zero.mp (hRem_eq i₀ ▸ hRem_i0)
  -- Evaluate at `T₁ = x, T₂ = y, U = 1` in `Hs`!
  let ev_Hs : BivarLaurent K₀ →+* Hs := evalBivarLaurentHom σ hx_ne hy_ne
  have herr_pos : w (∑ e ∈ Spos i₀, σ ((F_trunc i₀).coeff e) * x ^ e.1 * y ^ e.2 *
      (1 : Hs) ^ (e.1 * (B : ℤ) + e.2 * (A : ℤ))) < 1 := by
    have hS : ∀ s : Finset (ℤ × ℤ),
        (∀ e ∈ s, e ∈ (F_trunc i₀).coeff.support ∧ 0 < e.1 * (B : ℤ) + e.2 * (A : ℤ)) →
        w (∑ e ∈ s, σ ((F_trunc i₀).coeff e) * x ^ e.1 * y ^ e.2 *
          (1 : Hs) ^ (e.1 * (B : ℤ) + e.2 * (A : ℤ))) < 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert e s he ih =>
        intro hmem
        rw [Finset.sum_insert he]
        refine (w.map_add _ _).trans_lt (max_lt ?_ (ih fun r hr => hmem r (Finset.mem_insert_of_mem hr)))
        obtain ⟨he_supp, he_pos⟩ := hmem e (Finset.mem_insert_self e s)
        have he_ne0 : e ≠ (0, 0) := fun h0 => by rw [h0] at he_pos; simp at he_pos
        have he_all : e ∈ S_all := Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, he_supp⟩))
        have hnot_gt : ¬ (1 < (γ₁ ^ e.1 * γ₂ ^ e.2).val) := fun hgt =>
          lt_asymm he_pos ((hslope_sign e he_all he_ne0).mp hgt)
        have hne1 : (γ₁ ^ e.1 * γ₂ ^ e.2).val ≠ 1 := fun h1 =>
          hindep e.1 e.2 he_ne0 (Units.ext h1)
        have hlt1 : w x ^ e.1 * w y ^ e.2 < 1 := by
          rw [← hunit_val_eq]
          exact lt_of_le_of_ne (not_lt.mp hnot_gt) hne1
        rw [one_zpow, mul_one, Valuation.map_mul, Valuation.map_mul, map_zpow₀, map_zpow₀, mul_assoc]
        have hc_le : w (σ ((F_trunc i₀).coeff e)) ≤ 1 := by
          by_cases h0 : (F_trunc i₀).coeff e = 0
          · rw [h0, map_zero, Valuation.map_zero]; exact zero_le
          · exact (htriv _ h0).le
        calc w (σ ((F_trunc i₀).coeff e)) * (w x ^ e.1 * w y ^ e.2)
            ≤ 1 * (w x ^ e.1 * w y ^ e.2) := mul_le_mul_of_nonneg_right hc_le zero_le
          _ = w x ^ e.1 * w y ^ e.2 := one_mul _
          _ < 1 := hlt1
    exact hS _ fun e he => Finset.mem_filter.mp he
  have herr_tay : w (x ^ (M_trunc + 1 - c i₀) * bivarEval (bivarMap σ (S_tay i₀)) x y /
      ((1 + x) ^ (a i₀) * y ^ (b i₀))) < 1 := by
    have hnum_le : w (bivarEval (bivarMap σ (S_tay i₀)) x y) ≤ 1 :=
      bivar_poly_w_le1 w σ htriv (S_tay i₀) hwx_lt.le hwy_lt.le
    rw [map_div₀, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
      Valuation.map_pow, hw1x, one_pow, one_mul, div_eq_mul_inv]
    have hge_exp : b i₀ * N₁ + 3 ≤ M_trunc + 1 - c i₀ := by
      have hb_le : b i₀ ≤ b_max := Finset.le_sup (f := b) (Finset.mem_univ i₀)
      have hc_le : c i₀ ≤ c_max := Finset.le_sup (f := c) (Finset.mem_univ i₀)
      have hbm : b i₀ * N₁ ≤ b_max * N₁ := Nat.mul_le_mul_right N₁ hb_le
      dsimp only [M_trunc]; omega
    have hwx_lt_wy : w x ^ (M_trunc + 1 - c i₀) < w y ^ (b i₀) := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge_exp
      rw [hd, pow_add, pow_add, mul_comm (b i₀) N₁, pow_mul]
      have hwx3_lt1 : w x ^ 3 < 1 := by
        rw [pow_succ']
        calc w x * w x ^ 2 ≤ w x * 1 := mul_le_mul_of_nonneg_left (pow_le_one' hwx_lt.le 2) zero_le
          _ = w x := mul_one _
          _ < 1 := hwx_lt
      calc (w x ^ N₁) ^ (b i₀) * w x ^ 3 * w x ^ d
          ≤ w y ^ (b i₀) * w x ^ 3 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left' hN₁ _) zero_le)
              (pow_le_one' hwx_lt.le d) zero_le zero_le
        _ = w y ^ (b i₀) * w x ^ 3 := mul_one _
        _ < w y ^ (b i₀) * 1 := mul_lt_mul_of_pos_left hwx3_lt1 (pow_pos hwy_pos _)
        _ = w y ^ (b i₀) := mul_one _
    have hwy_b_pos : 0 < w y ^ (b i₀) := pow_pos hwy_pos (b i₀)
    calc w x ^ (M_trunc + 1 - c i₀) * w (bivarEval (bivarMap σ (S_tay i₀)) x y) * (w y ^ (b i₀))⁻¹
        ≤ w x ^ (M_trunc + 1 - c i₀) * 1 * (w y ^ (b i₀))⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum_le zero_le) zero_le
      _ = w x ^ (M_trunc + 1 - c i₀) * (w y ^ (b i₀))⁻¹ := by rw [mul_one]
      _ < w y ^ (b i₀) * (w y ^ (b i₀))⁻¹ := mul_lt_mul_of_pos_right hwx_lt_wy (inv_pos.mpr hwy_b_pos)
      _ = 1 := mul_inv_cancel₀ hwy_b_pos.ne'
  have htot_err : w ((∑ e ∈ Spos i₀, σ ((F_trunc i₀).coeff e) * x ^ e.1 * y ^ e.2 *
        (1 : Hs) ^ (e.1 * (B : ℤ) + e.2 * (A : ℤ))) +
      x ^ (M_trunc + 1 - c i₀) * bivarEval (bivarMap σ (S_tay i₀)) x y /
        ((1 + x) ^ (a i₀) * y ^ (b i₀))) < 1 :=
    (w.map_add _ _).trans_lt (max_lt herr_pos herr_tay)
  obtain ⟨u_tail, _, hu_tail⟩ := coarse_henselian_additive_maxIdeal_surj w p σ htriv (L i₀) htot_err
  refine ⟨i₀, ((Q_cand i₀).map ev_Hs).eval 1 + σ α₀ + u_tail, ?_⟩
  rw [hdecomp σ x y hx_ne hy_ne h1x_ne i₀, ((L i₀).map σ).eval_add p, ((L i₀).map σ).eval_add p,
    additiveOp_map_eval_σ, hα₀, hu_tail]
  have hF_Hs := hF_split σ x y 1 hx_ne hy_ne one_ne_zero i₀
  simp only [one_pow, mul_one, inv_one] at hF_Hs
  rw [hF_Hs]
  have hQ_eval : ((L i₀).map σ).eval p (((Q_cand i₀).map ev_Hs).eval 1) =
      ((A_R i₀).map ev_Hs).eval 1 := by
    rw [hA_eq, evalPolyAlg_map (L i₀) p (Q_cand i₀) ev_Hs σ
      (fun c => evalBivarLaurentHom_algebraMap σ hx_ne hy_ne c), ((L i₀).map σ).evalPoly_eval p]
  rw [hQ_eval]
  ring

/-- **Master Normal-Form Transfer Engine (`w x ≤ 1, w(1 + x) = 1, w y ≤ 1`):**
Unifies all 4 valuation regimes (unit/unit, `y`-dominant, `x`-small/`y`-unit, comparable commensurable,
and comparable incommensurable) for `P_i(x, y) / (x^{c_i} (1 + x)^{a_i} y^{b_i})` over arbitrary-rank `Γ_w`! -/
theorem m04_normal_form_transfer
    {K₀ Hs : Type u} [Field K₀] [Field Hs]
    {Γ₀ ΓHs : Type v} [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero ΓHs]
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
    (P : Fin k → Polynomial (Polynomial K₀)) (a b c : Fin k → ℕ)
    (hK : ∀ x y : K₀, x ≠ 0 → y ≠ 0 → 1 + x ≠ 0 →
      ∃ i : Fin k, ∃ z : K₀,
        (L i).eval p z = bivarEval (P i) x y / (x ^ (c i) * (1 + x) ^ (a i) * y ^ (b i)))
    {x y : Hs} (hx_ne : x ≠ 0) (hy_ne : y ≠ 0)
    (hwx_le : stdCoarsen vHs htHs0 htHs_lt hγ_max x ≤ 1)
    (hw1x : stdCoarsen vHs htHs0 htHs_lt hγ_max (1 + x) = 1)
    (hwy_le : stdCoarsen vHs htHs0 htHs_lt hγ_max y ≤ 1) :
    ∃ i : Fin k, ∃ z : Hs,
      ((L i).map σ).eval p z =
        bivarEval (bivarMap σ (P i)) x y / (x ^ (c i) * (1 + x) ^ (a i) * y ^ (b i)) := by
  let w := stdCoarsen vHs htHs0 htHs_lt hγ_max
  rcases eq_or_lt_of_le hwx_le with hwx1 | hwx_lt
  · rcases eq_or_lt_of_le hwy_le with hwy1 | hwy_lt
    · exact m04_case_unit_unit vHs p htHs0 htHs_lt hγ_max σ htriv hres L P a b c hK hwx1 hw1x hwy1
    · exact m04_case_y_dominates_x vK vHs p htK0 htK1 hgen hcartier htHs0 htHs_lt hγ_max
        σ htriv hres L P a b c hK hx_ne hy_ne hwx_le hw1x hwy_lt (fun i => by rw [hwx1, one_pow]; exact hwy_lt)
  · rcases eq_or_lt_of_le hwy_le with hwy1 | hwy_lt
    · exact m04_case_x_small_y_unit vK vHs p htK0 htK1 hgen hcartier htHs0 htHs_lt hγ_max
        σ htriv hres L P a b c hK hx_ne hwx_lt hwy1
    · -- Both `w x < 1` and `w y < 1`!
      by_cases hdom : ∀ i : Fin k, w y < w x ^ (c i)
      · exact m04_case_y_dominates_x vK vHs p htK0 htK1 hgen hcartier htHs0 htHs_lt hγ_max
          σ htriv hres L P a b c hK hx_ne hy_ne hwx_le hw1x hwy_lt hdom
      · push Not at hdom
        obtain ⟨i_dom, hN₁⟩ := hdom
        let γ₁ := Units.mk0 (w x) ((Valuation.ne_zero_iff w).mpr hx_ne)
        let γ₂ := Units.mk0 (w y) ((Valuation.ne_zero_iff w).mpr hy_ne)
        by_cases hindep : ∀ a_z b_z : ℤ, (a_z, b_z) ≠ (0, 0) → γ₁ ^ a_z * γ₂ ^ b_z ≠ 1
        · exact m04_case_comparable_incommensurable vK vHs p htK0 htK1 hgen hcartier htHs0 htHs_lt
            hγ_max σ htriv L P a b c hK hx_ne hy_ne hwx_lt hwy_lt hN₁ hindep
        · push Not at hindep
          obtain ⟨a_z, b_z, hab_ne, hrel⟩ := hindep
          -- Extract `a₀, b₀ > 0` coprime with `w x ^ a₀ = w y ^ b₀`!
          have hwx_pos : 0 < w x := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hx_ne)
          have hwy_pos : 0 < w y := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hy_ne)
          have hval_rel : w x ^ a_z * w y ^ b_z = 1 := by
            have := congrArg Units.val hrel
            simpa [γ₁, γ₂, Units.val_mul, Units.val_zpow_eq_zpow_val] using this
          -- `a_z` and `b_z` must be nonzero of opposite signs because `w x < 1` and `w y < 1`!
          have hab_opp : (0 < a_z ∧ b_z < 0) ∨ (a_z < 0 ∧ 0 < b_z) := by
            have hlt_of_pos : ∀ {u : Hs}, u ≠ 0 → w u < 1 → ∀ {n : ℤ}, 0 < n → w u ^ n < 1 := by
              intro u _ hlt n hn
              obtain ⟨k, hk⟩ : ∃ k : ℕ, n = (k + 1 : ℕ) := ⟨(n - 1).toNat, by omega⟩
              rw [hk, zpow_natCast, pow_succ']
              calc w u * w u ^ k ≤ w u * 1 := mul_le_mul_of_nonneg_left (pow_le_one' hlt.le k) zero_le
                _ = w u := mul_one _
                _ < 1 := hlt
            have hgt_of_neg : ∀ {u : Hs}, u ≠ 0 → w u < 1 → ∀ {n : ℤ}, n < 0 → 1 < w u ^ n := by
              intro u hu hlt n hn
              have h1 : w u ^ (-n) < 1 := hlt_of_pos hu hlt (by omega)
              rw [zpow_neg] at h1
              have hpos : 0 < w u ^ n := zpow_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hu)) n
              rw [← inv_inv (w u ^ n)]
              exact one_lt_inv_iff₀.mpr ⟨inv_pos.mpr hpos, h1⟩
            rcases lt_trichotomy a_z 0 with ha | ha | ha <;>
              rcases lt_trichotomy b_z 0 with hb | hb | hb
            · exfalso; have h1 := hgt_of_neg hx_ne hwx_lt ha; have h2 := hgt_of_neg hy_ne hwy_lt hb
              have hprod : (1 : _) < w x ^ a_z * w y ^ b_z := by
                calc (1 : _) = 1 * 1 := (one_mul 1).symm
                  _ < w x ^ a_z * w y ^ b_z := mul_lt_mul'' h1 h2 zero_le zero_le
              exact hprod.ne' hval_rel
            · exfalso; rw [hb, zpow_zero, mul_one] at hval_rel
              exact (hgt_of_neg hx_ne hwx_lt ha).ne' hval_rel
            · exact Or.inr ⟨ha, hb⟩
            · exfalso; rw [ha, zpow_zero, one_mul] at hval_rel
              exact (hgt_of_neg hy_ne hwy_lt hb).ne' hval_rel
            · exact (hab_ne (Prod.ext ha hb)).elim
            · exfalso; rw [ha, zpow_zero, one_mul] at hval_rel
              exact (hlt_of_pos hy_ne hwy_lt hb).ne hval_rel
            · exact Or.inl ⟨ha, hb⟩
            · exfalso; rw [hb, zpow_zero, mul_one] at hval_rel
              exact (hlt_of_pos hx_ne hwx_lt ha).ne hval_rel
            · exfalso; have h1 := hlt_of_pos hx_ne hwx_lt ha; have h2 := hlt_of_pos hy_ne hwy_lt hb
              have hprod : w x ^ a_z * w y ^ b_z < 1 := by
                calc w x ^ a_z * w y ^ b_z ≤ w x ^ a_z * 1 := mul_le_mul_of_nonneg_left h2.le zero_le
                  _ = w x ^ a_z := mul_one _
                  _ < 1 := h1
              exact hprod.ne hval_rel
          have hex_mn : ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ w x ^ m = w y ^ n := by
            rcases hab_opp with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · refine ⟨a_z.toNat, (-b_z).toNat, by omega, by omega, ?_⟩
              have h1 : w x ^ (a_z.toNat : ℤ) * (w y ^ ((-b_z).toNat : ℤ))⁻¹ = 1 := by
                rwa [Int.toNat_of_nonneg ha.le, ← zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg]
              rw [zpow_natCast, zpow_natCast] at h1
              exact eq_of_mul_inv_eq_one h1
            · refine ⟨(-a_z).toNat, b_z.toNat, by omega, by omega, ?_⟩
              have h1 : (w x ^ ((-a_z).toNat : ℤ))⁻¹ * w y ^ (b_z.toNat : ℤ) = 1 := by
                rwa [← zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg, Int.toNat_of_nonneg hb.le]
              rw [zpow_natCast, zpow_natCast, mul_comm] at h1
              exact (eq_of_mul_inv_eq_one h1).symm
          obtain ⟨m, n, hm, hn, hmn⟩ := hex_mn
          let d := Nat.gcd m n
          have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left n hm
          let a₀ := m / d
          let b₀ := n / d
          have ha₀ : 0 < a₀ := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m n)) hd_pos
          have hb₀ : 0 < b₀ := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_right m n)) hd_pos
          have hcop : Nat.Coprime a₀ b₀ := Nat.coprime_div_gcd_div_gcd hd_pos
          have hcomm : w x ^ a₀ = w y ^ b₀ := by
            have hpowd : (w x ^ a₀) ^ d = (w y ^ b₀) ^ d := by
              rw [← pow_mul, ← pow_mul, Nat.div_mul_cancel (Nat.gcd_dvd_left m n),
                Nat.div_mul_cancel (Nat.gcd_dvd_right m n), hmn]
            rcases lt_trichotomy (w x ^ a₀) (w y ^ b₀) with hlt | heq | hgt
            · exact (ne_of_lt (pow_lt_pow_left₀ hlt zero_le hd_pos.ne') hpowd).elim
            · exact heq
            · exact (ne_of_gt (pow_lt_pow_left₀ hgt zero_le hd_pos.ne') hpowd).elim
          exact m04_case_comparable_commensurable vK vHs p htK0 htK1 hgen hcartier htHs0 htHs_lt
            hγ_max σ htriv hres L P a b c hK hx_ne hy_ne hwx_lt hwy_lt hN₁ ha₀ hb₀ hcop hcomm

/-- **Headline Target 3A.2 Theorem 2 — 2-Variable Full Laurent-Polynomial Mixed-Rank `(W-Disj)`
Unconditional Global Transfer to `(H*)^× × (H*)^×` (All Primes `p ≥ 2`, Arbitrary-Rank `Γ_w`!):**
Despite the sharp failure of global and punctured-polydisk single-branch rigidity
(`bivar_laurent_berkovich_breaks_global_rigidity`), EVERY finite mixed-rank disjunction of
2-variable Laurent polynomials `F_i ∈ K₀[Y₁^{±1}, Y₂^{±1}]` transfers **UNCONDITIONALLY**
from `K₀^× × K₀^×` to **ALL** of `(H*)^× × (H*)^×`! -/
theorem additive_disj_bivar_laurent_stdCoarsen_transfer
    {K₀ Hs : Type u} [Field K₀] [Field Hs]
    {Γ₀ ΓHs : Type v} [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero ΓHs]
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
    (F : Fin k → BivarLaurent K₀)
    (hK : ∀ y₁ y₂ : K₀, y₁ ≠ 0 → y₂ ≠ 0 →
      ∃ i : Fin k, ∃ z : K₀, (L i).eval p z = evalBivarLaurent (RingHom.id K₀) (F i) y₁ y₂) :
    ∀ y₁ y₂ : Hs, y₁ ≠ 0 → y₂ ≠ 0 →
      ∃ i : Fin k, ∃ z : Hs, ((L i).map σ).eval p z = evalBivarLaurent σ (F i) y₁ y₂ := by
  classical
  let w := stdCoarsen vHs htHs0 htHs_lt hγ_max
  intro y₁ y₂ hy₁ hy₂
  -- Step 1: Flip `y₁ ↦ y₁⁻¹` if `1 < w y₁`, and `y₂ ↦ y₂⁻¹` if `1 < w y₂`!
  let s₁ : ℤ := if w y₁ ≤ 1 then 1 else -1
  let s₂ : ℤ := if w y₂ ≤ 1 then 1 else -1
  let x₁ : Hs := y₁ ^ s₁
  let x₂ : Hs := y₂ ^ s₂
  have hx₁_ne : x₁ ≠ 0 := zpow_ne_zero s₁ hy₁
  have hx₂_ne : x₂ ≠ 0 := zpow_ne_zero s₂ hy₂
  have hwx₁_le : w x₁ ≤ 1 := by
    dsimp only [x₁, s₁]; split_ifs with h
    · simpa using h
    · rw [zpow_neg_one, map_inv₀]; exact (inv_lt_one_of_one_lt₀ (lt_of_not_ge h)).le
  have hwx₂_le : w x₂ ≤ 1 := by
    dsimp only [x₂, s₂]; split_ifs with h
    · simpa using h
    · rw [zpow_neg_one, map_inv₀]; exact (inv_lt_one_of_one_lt₀ (lt_of_not_ge h)).le
  -- Step 2: Shift `x₁` by `u_sh ∈ {1, tK}` (`w (σ u_sh) = 1`) so that `w (1 + σ u_sh * x₁) = 1`!
  -- (Crucial when `p = 2` and `w(1 + x₁) < 1`: `1 + σ tK * x₁ ≡ σ(1 - tK)` has `w = 1`!)
  let u_sh : K₀ := if w (1 + x₁) = 1 then 1 else tK
  have hu_sh_ne : u_sh ≠ 0 := by
    dsimp only [u_sh]; split_ifs
    · exact one_ne_zero
    · exact (Valuation.ne_zero_iff vK).mp htK0
  have hwu_sh : w (σ u_sh) = 1 := htriv u_sh hu_sh_ne
  let x_t : Hs := σ u_sh * x₁
  have hxt_ne : x_t ≠ 0 := mul_ne_zero (by intro h0; exact hu_sh_ne (σ.injective (by simpa using h0))) hx₁_ne
  have hwxt_le : w x_t ≤ 1 := by
    dsimp only [x_t]; rw [Valuation.map_mul, hwu_sh, one_mul]; exact hwx₁_le
  have hw1xt : w (1 + x_t) = 1 := by
    dsimp only [x_t, u_sh]
    split_ifs with h1
    · simpa using h1
    · have hw1_lt : w (1 + x₁) < 1 := lt_of_le_of_ne
        ((w.map_add _ _).trans (max_le (by simp) hwx₁_le)) h1
      have h1mt_ne : (1 : K₀) - tK ≠ 0 := fun h0 =>
        htK1.ne (by rw [show tK = 1 by linear_combination -h0, map_one])
      have hunit : w (σ (1 - tK)) = 1 := htriv _ h1mt_ne
      have herr : w (σ tK * (1 + x₁)) < 1 := by
        rw [Valuation.map_mul, htriv tK ((Valuation.ne_zero_iff vK).mp htK0), one_mul]; exact hw1_lt
      have hsp : 1 + σ tK * x₁ = σ (1 - tK) + σ tK * (1 + x₁) := by
        rw [map_sub, map_one]; ring
      rw [hsp, w.map_add_of_distinct_val (herr.trans_eq hunit.symm).ne',
        max_eq_left (herr.trans_eq hunit.symm).le, hunit]
  -- Step 3: Build transformed polynomials `P i` with `bivarEval (P i) u v / (u^(c i) * v^(b i)) =
  -- evalBivarLaurent (F i) ((u_sh⁻¹ * u)^s₁) (v^s₂)`!
  let c_exp (i : Fin k) : ℕ := (F i).coeff.support.sup (fun e => (-(s₁ * e.1)).toNat)
  let b_exp (i : Fin k) : ℕ := (F i).coeff.support.sup (fun e => (-(s₂ * e.2)).toNat)
  let P_pol (i : Fin k) : Polynomial (Polynomial K₀) :=
    (F i).coeff.sum fun e coeff =>
      Polynomial.monomial (s₁ * e.1 + (c_exp i : ℤ)).toNat
        (Polynomial.monomial (s₂ * e.2 + (b_exp i : ℤ)).toNat (coeff * u_sh ^ (-(s₁ * e.1))))
  have hP_eval : ∀ {M : Type u} [Field M] (τ : K₀ →+* M) (u v : M)
      (hu : u ≠ 0) (hv : v ≠ 0) (i : Fin k),
      bivarEval (bivarMap τ (P_pol i)) u v / (u ^ (c_exp i) * (1 + u) ^ 0 * v ^ (b_exp i)) =
        evalBivarLaurent τ (F i) (((τ u_sh)⁻¹ * u) ^ s₁) (v ^ s₂) := by
    intro M _ τ u v hu hv i
    have hτu_ne : τ u_sh ≠ 0 := fun h0 => hu_sh_ne (τ.injective (by simpa using h0))
    dsimp only [P_pol, evalBivarLaurent]
    rw [pow_zero, mul_one, bivarEval_map, Finsupp.sum, Finsupp.sum, Polynomial.map_sum]
    change (Polynomial.evalRingHom u) _ / _ = _
    rw [map_sum, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    have h1_nn : 0 ≤ s₁ * e.1 + (c_exp i : ℤ) := by
      have : (-(s₁ * e.1)).toNat ≤ c_exp i :=
        Finset.le_sup (f := fun e : ℤ × ℤ => (-(s₁ * e.1)).toNat) he
      omega
    have h2_nn : 0 ≤ s₂ * e.2 + (b_exp i : ℤ) := by
      have : (-(s₂ * e.2)).toNat ≤ b_exp i :=
        Finset.le_sup (f := fun e : ℤ × ℤ => (-(s₂ * e.2)).toNat) he
      omega
    simp only [Polynomial.map_monomial, Polynomial.coe_evalRingHom, Polynomial.eval_monomial,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, map_mul, map_zpow₀]
    rw [← zpow_natCast u, Int.toNat_of_nonneg h1_nn, zpow_add₀ hu, zpow_natCast,
      ← zpow_natCast v, Int.toNat_of_nonneg h2_nn, zpow_add₀ hv, zpow_natCast,
      ← zpow_mul, ← zpow_mul, mul_zpow, inv_zpow, ← zpow_neg]
    have hmul_s1 : s₁ * e.1 = e.1 * s₁ := mul_comm _ _
    have hmul_s2 : s₂ * e.2 = e.2 * s₂ := mul_comm _ _
    rw [hmul_s1, hmul_s2]
    field_simp [pow_ne_zero _ hu, pow_ne_zero _ hv]
  have hK' : ∀ u v : K₀, u ≠ 0 → v ≠ 0 → 1 + u ≠ 0 →
      ∃ i : Fin k, ∃ z : K₀,
        (L i).eval p z = bivarEval (P_pol i) u v / (u ^ (c_exp i) * (1 + u) ^ 0 * v ^ (b_exp i)) := by
    intro u v hu hv _
    obtain ⟨i, z, hz⟩ := hK ((u_sh⁻¹ * u) ^ s₁) (v ^ s₂)
      (zpow_ne_zero _ (mul_ne_zero (inv_ne_zero hu_sh_ne) hu)) (zpow_ne_zero _ hv)
    refine ⟨i, z, ?_⟩
    have h1 := hP_eval (RingHom.id K₀) u v hu hv i
    simp only [bivarMap, Polynomial.map_id, Polynomial.mapRingHom_id, RingHom.id_apply] at h1
    rw [h1]; exact hz
  obtain ⟨i, z, hz⟩ := m04_normal_form_transfer vK vHs p htK0 htK1 hgen hcartier htHs0 htHs_lt
    hγ_max σ htriv hres L P_pol (fun _ => 0) b_exp c_exp hK' hxt_ne hx₂_ne hwxt_le hw1xt hwx₂_le
  refine ⟨i, z, ?_⟩
  rw [hP_eval σ x_t x₂ hxt_ne hx₂_ne i] at hz
  have hσu_ne : σ u_sh ≠ 0 := fun h0 => hu_sh_ne (σ.injective (by simpa using h0))
  have hback1 : ((σ u_sh)⁻¹ * x_t) ^ s₁ = y₁ := by
    dsimp only [x_t, x₁]
    rw [← mul_assoc, inv_mul_cancel₀ hσu_ne, one_mul, ← zpow_mul]
    have hs1_sq : s₁ * s₁ = 1 := by dsimp only [s₁]; split_ifs <;> norm_num
    rw [hs1_sq, zpow_one]
  have hback2 : x₂ ^ s₂ = y₂ := by
    dsimp only [x₂]
    rw [← zpow_mul]
    have hs2_sq : s₂ * s₂ = 1 := by dsimp only [s₂]; split_ifs <;> norm_num
    rw [hs2_sq, zpow_one]
  rwa [hback1, hback2] at hz

/-- **Headline Target 3A.2 Theorem 3 — 2-Variable Nonlinear Polynomial-Graph Moving-Pole `(W-Disj)`
Unconditional Global Transfer (All Primes `p ≥ 2`, Arbitrary Moving Pole `y₁ = f(y₂)`!):**
For ANY polynomial `f ∈ K₀[Y₂]` (e.g. diagonal pole `y₁ - y₂`, parabolic pole `y₁ - y₂² - c`, etc.),
exponents `b, d : Fin k → ℕ`, and mixed-rank separable additive operators `L_i`:
`∀ y₁ y₂ ∈ K₀, y₂ ≠ 0 → y₁ ≠ f(y₂) → ∃ i, ∃ z, L_i(z) = P_i(y₁, y₂) / (y₂^{b_i} (y₁ - f(y₂))^{d_i})`
transfers **UNCONDITIONALLY** to **ALL** `(y₁, y₂) ∈ H* × H*` off the pole locus `{y₂ = 0} ∪ {y₁ = f(y₂)}`! -/
theorem additive_disj_moving_pole_graph_stdCoarsen_transfer
    {K₀ Hs : Type u} [Field K₀] [Field Hs]
    {Γ₀ ΓHs : Type v} [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero ΓHs]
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
    (f : Polynomial K₀) (P : Fin k → Polynomial (Polynomial K₀)) (b d : Fin k → ℕ)
    (hK : ∀ y₁ y₂ : K₀, y₂ ≠ 0 → y₁ ≠ f.eval y₂ →
      ∃ i : Fin k, ∃ z : K₀,
        (L i).eval p z = bivarEval (P i) y₁ y₂ / (y₂ ^ (b i) * (y₁ - f.eval y₂) ^ (d i))) :
    ∀ y₁ y₂ : Hs, y₂ ≠ 0 → y₁ ≠ (f.map σ).eval y₂ →
      ∃ i : Fin k, ∃ z : Hs,
        ((L i).map σ).eval p z =
          bivarEval (bivarMap σ (P i)) y₁ y₂ / (y₂ ^ (b i) * (y₁ - (f.map σ).eval y₂) ^ (d i)) := by
  classical
  -- Change of variables `(u, v) = (y₁ - f(y₂), y₂)`, i.e., `y₁ = u + f(v), y₂ = v`!
  let Q_shift (i : Fin k) : Polynomial (Polynomial K₀) :=
    (P i).comp (Polynomial.X + Polynomial.C f)
  let F (i : Fin k) : BivarLaurent K₀ :=
    (Q_shift i).sum fun r q =>
      q.sum fun s coeff =>
        AddMonoidAlgebra.single ((r : ℤ) - (d i : ℤ), (s : ℤ) - (b i : ℤ)) coeff
  have hF_eval : ∀ {M : Type u} [Field M] (τ : K₀ →+* M) (u v : M)
      (hu : u ≠ 0) (hv : v ≠ 0) (i : Fin k),
      evalBivarLaurent τ (F i) u v =
        bivarEval (bivarMap τ (P i)) (u + (f.map τ).eval v) v / (v ^ (b i) * u ^ (d i)) := by
    intro M _ τ u v hu hv i
    have hQ_eval : bivarEval (bivarMap τ (Q_shift i)) u v =
        bivarEval (bivarMap τ (P i)) (u + (f.map τ).eval v) v := by
      rw [bivarEval_map, bivarEval_map]
      dsimp only [Q_shift]
      rw [Polynomial.map_comp, Polynomial.eval_comp]
      simp [Polynomial.eval_map]
    rw [← hQ_eval, ← evalBivarLaurentHom_apply τ hu hv]
    dsimp only [F]
    rw [Polynomial.sum_def, map_sum, bivarEval_map, Polynomial.eval_eq_sum, Polynomial.sum_def,
      div_eq_mul_inv, Finset.sum_mul]
    have hsupp : ((Q_shift i).map (Polynomial.eval₂RingHom τ v)).support ⊆ (Q_shift i).support :=
      Polynomial.support_map_subset _ _
    rw [Finset.sum_subset hsupp (fun r _ hr => by
      have hc0 : ((Q_shift i).map (Polynomial.eval₂RingHom τ v)).coeff r = 0 := Polynomial.notMem_support_iff.mp hr
      simp [hc0])]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Polynomial.sum_def, map_sum, Polynomial.coeff_map, Polynomial.coe_eval₂RingHom,
      ← Polynomial.eval_map, Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul, Finset.sum_mul]
    have hsupp2 : (((Q_shift i).coeff r).map τ).support ⊆ ((Q_shift i).coeff r).support :=
      Polynomial.support_map_subset _ _
    rw [Finset.sum_subset hsupp2 (fun s _ hs => by
      have hc0 : (((Q_shift i).coeff r).map τ).coeff s = 0 := Polynomial.notMem_support_iff.mp hs
      simp [hc0])]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [evalBivarLaurentHom_apply, evalBivarLaurent]
    change (Finsupp.single ((r : ℤ) - (d i : ℤ), (s : ℤ) - (b i : ℤ))
      (((Q_shift i).coeff r).coeff s)).sum (fun e c => τ c * u ^ e.1 * v ^ e.2) = _
    rw [Finsupp.sum_single_index (by simp), Polynomial.coeff_map,
      zpow_sub₀ hu, zpow_sub₀ hv, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
    field_simp [pow_ne_zero _ hu, pow_ne_zero _ hv]
  have hK_F : ∀ u v : K₀, u ≠ 0 → v ≠ 0 →
      ∃ i : Fin k, ∃ z : K₀, (L i).eval p z = evalBivarLaurent (RingHom.id K₀) (F i) u v := by
    intro u v hu hv
    have hy1_ne : u + f.eval v ≠ f.eval v := fun h0 => hu (by linear_combination h0)
    obtain ⟨i, z, hz⟩ := hK (u + f.eval v) v hv hy1_ne
    refine ⟨i, z, ?_⟩
    have h1 := hF_eval (RingHom.id K₀) u v hu hv i
    simp only [bivarMap, Polynomial.map_id, Polynomial.mapRingHom_id] at h1
    rw [h1]
    simpa using hz
  intro y₁ y₂ hy₂ hy₁_ne
  let u : Hs := y₁ - (f.map σ).eval y₂
  have hu : u ≠ 0 := sub_ne_zero.mpr hy₁_ne
  obtain ⟨i, z, hz⟩ :=
    additive_disj_bivar_laurent_stdCoarsen_transfer vK vHs p htK0 htK1 hgen hcartier htHs0 htHs_lt
      hγ_max σ htriv hres L F hK_F u y₂ hu hy₂
  refine ⟨i, z, ?_⟩
  rw [hF_eval σ u y₂ hu hy₂ i] at hz
  have hu_add : u + (f.map σ).eval y₂ = y₁ := by dsimp only [u]; ring
  rwa [hu_add] at hz

/-- Helper for `M_{0,4}` transfer: handles BOTH `w y ≤ 1` and `1 < w y` (by inverting `y ↦ y⁻¹`
and homogenizing the numerator polynomial in `y`) for `P_i(x, y) / (x^{c_i} (1 + x)^{a_i} y^{b_i})`! -/
private lemma m04_normal_form_any_y
    {K₀ Hs : Type u} [Field K₀] [Field Hs]
    {Γ₀ ΓHs : Type v} [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero ΓHs]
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
    (P : Fin k → Polynomial (Polynomial K₀)) (a b c : Fin k → ℕ)
    (hK : ∀ x y : K₀, x ≠ 0 → y ≠ 0 → 1 + x ≠ 0 →
      ∃ i : Fin k, ∃ z : K₀,
        (L i).eval p z = bivarEval (P i) x y / (x ^ (c i) * (1 + x) ^ (a i) * y ^ (b i)))
    {x y : Hs} (hx_ne : x ≠ 0) (hy_ne : y ≠ 0)
    (hwx_le : stdCoarsen vHs htHs0 htHs_lt hγ_max x ≤ 1)
    (hw1x : stdCoarsen vHs htHs0 htHs_lt hγ_max (1 + x) = 1) :
    ∃ i : Fin k, ∃ z : Hs,
      ((L i).map σ).eval p z =
        bivarEval (bivarMap σ (P i)) x y / (x ^ (c i) * (1 + x) ^ (a i) * y ^ (b i)) := by
  classical
  let w := stdCoarsen vHs htHs0 htHs_lt hγ_max
  by_cases hwy : w y ≤ 1
  · exact m04_normal_form_transfer vK vHs p htK0 htK1 hgen hcartier htHs0 htHs_lt hγ_max
      σ htriv hres L P a b c hK hx_ne hy_ne hwx_le hw1x hwy
  · -- `1 < w y`: invert `y' = y⁻¹` (`w y' < 1`) and reverse the `Y`-degree of `P i`!
    let y' : Hs := y⁻¹
    have hy'_ne : y' ≠ 0 := inv_ne_zero hy_ne
    have hwy'_le : w y' ≤ 1 := by
      dsimp only [y']; rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ (lt_of_not_ge hwy)).le
    let D (i : Fin k) : ℕ := max ((bivarSwap (P i)).natDegree) (b i)
    let P_rev (i : Fin k) : Polynomial (Polynomial K₀) :=
      (P i).sum fun r q =>
        Polynomial.monomial r
          (q.sum fun s coeff => Polynomial.monomial (D i - s + b i) coeff)
    have hPrev_eval : ∀ {M : Type u} [Field M] (τ : K₀ →+* M) (u v : M)
        (hu : u ≠ 0) (hv : v ≠ 0) (h1u : 1 + u ≠ 0) (i : Fin k),
        bivarEval (bivarMap τ (P_rev i)) u v / (u ^ (c i) * (1 + u) ^ (a i) * v ^ (D i)) =
          bivarEval (bivarMap τ (P i)) u v⁻¹ / (u ^ (c i) * (1 + u) ^ (a i) * (v⁻¹) ^ (b i)) := by
      intro M _ τ u v hu hv h1u i
      have hdeg_le : ∀ r ∈ (P i).support, ((P i).coeff r).natDegree ≤ D i := by
        intro r hr
        refine le_trans ?_ (le_max_left _ _)
        by_cases hq0 : (P i).coeff r = 0
        · rw [hq0, Polynomial.natDegree_zero]; exact Nat.zero_le _
        · have hs_mem : ((P i).coeff r).natDegree ∈ ((P i).coeff r).support :=
            Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hq0)
          have hcoeff_ne : (((bivarSwap (P i)).coeff ((P i).coeff r).natDegree)).coeff r ≠ 0 := by
            have hswap : ((bivarSwap (P i)).coeff ((P i).coeff r).natDegree).coeff r =
                ((P i).coeff r).coeff ((P i).coeff r).natDegree := by
              dsimp only [bivarSwap]
              rw [Polynomial.sum_def]
              change ((Polynomial.lcoeff K₀ r).toAddMonoidHom.comp
                (Polynomial.lcoeff (Polynomial K₀) ((P i).coeff r).natDegree).toAddMonoidHom) _ = _
              rw [map_sum, Finset.sum_eq_single r]
              · rw [Polynomial.sum_def, map_sum, Finset.sum_eq_single ((P i).coeff r).natDegree]
                · simp
                · intro s _ hsn
                  change ((Polynomial.monomial s (Polynomial.monomial r (((P i).coeff r).coeff s))).coeff _).coeff r = 0
                  rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (Ne.symm hsn), Polynomial.coeff_zero]
                · intro h; exact absurd hs_mem h
              · intro r' _ hr'r
                rw [Polynomial.sum_def, map_sum]
                refine Finset.sum_eq_zero fun s _ => ?_
                change ((Polynomial.monomial s (Polynomial.monomial r' (((P i).coeff r').coeff s))).coeff _).coeff r = 0
                by_cases h1 : s = ((P i).coeff r).natDegree
                · rw [h1, Polynomial.coeff_monomial_same, Polynomial.coeff_monomial,
                    Finsupp.single_eq_of_ne (Ne.symm hr'r)]
                · rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (Ne.symm h1), Polynomial.coeff_zero]
              · intro h; exact absurd hr h
            rw [hswap]; exact Polynomial.leadingCoeff_ne_zero.mpr hq0
          exact Polynomial.le_natDegree_of_ne_zero (fun h0 => hcoeff_ne (by rw [h0, Polynomial.coeff_zero]))
      have hnum_eq : bivarEval (bivarMap τ (P_rev i)) u v =
          v ^ (D i + b i) * bivarEval (bivarMap τ (P i)) u v⁻¹ := by
        rw [bivarEval_map, bivarEval_map]
        dsimp only [P_rev]
        rw [Polynomial.sum_def, Polynomial.map_sum]
        conv_rhs => rw [Polynomial.as_sum_support (P i), Polynomial.map_sum]
        change (Polynomial.evalRingHom u) _ = v ^ (D i + b i) * (Polynomial.evalRingHom u) _
        rw [map_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        simp only [Polynomial.map_monomial, Polynomial.coe_evalRingHom, Polynomial.eval_monomial,
          Polynomial.coe_eval₂RingHom, ← Polynomial.eval_map]
        rw [Polynomial.sum_def, Polynomial.map_sum]
        change ((Polynomial.evalRingHom v) _) * u ^ r = _
        rw [map_sum, Finset.sum_mul, Polynomial.eval_eq_sum, Polynomial.sum_def,
          ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
        have hsupp : (((P i).coeff r).map τ).support ⊆ ((P i).coeff r).support :=
          Polynomial.support_map_subset _ _
        rw [Finset.sum_subset hsupp (fun s _ hs => by
          have hc0 : (((P i).coeff r).map τ).coeff s = 0 := Polynomial.notMem_support_iff.mp hs
          simp [hc0])]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs_le : s ≤ D i := (Polynomial.le_natDegree_of_mem_supp s hs).trans (hdeg_le r hr)
        rw [Polynomial.map_monomial, Polynomial.coe_evalRingHom, Polynomial.eval_monomial,
          Polynomial.coeff_map, inv_pow]
        have hv_sp : v ^ (D i + b i) = v ^ s * v ^ (D i - s + b i) := by
          rw [← pow_add]; congr 1; omega
        rw [hv_sp]
        field_simp [pow_ne_zero s hv]
      rw [hnum_eq, pow_add, inv_pow]
      field_simp [pow_ne_zero _ hu, pow_ne_zero _ hv, pow_ne_zero _ h1u]
    have hK' : ∀ u v : K₀, u ≠ 0 → v ≠ 0 → 1 + u ≠ 0 →
        ∃ i : Fin k, ∃ z : K₀,
          (L i).eval p z = bivarEval (P_rev i) u v / (u ^ (c i) * (1 + u) ^ (a i) * v ^ (D i)) := by
      intro u v hu hv h1u
      obtain ⟨i, z, hz⟩ := hK u v⁻¹ hu (inv_ne_zero hv) h1u
      refine ⟨i, z, ?_⟩
      have h1 := hPrev_eval (RingHom.id K₀) u v hu hv h1u i
      simp only [bivarMap, Polynomial.map_id, Polynomial.mapRingHom_id] at h1
      rw [h1]; exact hz
    obtain ⟨i, z, hz⟩ := m04_normal_form_transfer vK vHs p htK0 htK1 hgen hcartier htHs0 htHs_lt
      hγ_max σ htriv hres L P_rev a D c hK' hx_ne hy'_ne hwx_le hw1x hwy'_le
    refine ⟨i, z, ?_⟩
    have h1x_ne : 1 + x ≠ 0 := (Valuation.ne_zero_iff w).mp (by rw [hw1x]; exact one_ne_zero)
    rw [hPrev_eval σ x y' hx_ne hy'_ne h1x_ne i] at hz
    simpa [y'] using hz

/-- **Headline Target 3A.2 Theorem 4 — 3-Pole Crossing Moving-Pole $M_{0,4}$ `(W-Disj)`
Unconditional Global Transfer (All Primes `p ≥ 2`, Arbitrary Mixed Ranks `r_i ≥ 1`, Arbitrary-Rank `Γ_w`!):**
Transfers ANY finite mixed-rank `(W-Disj)` with **three crossing poles** `y₁ = 0`, `y₂ = 0`, AND
the moving diagonal pole `y₁ = y₂`:
$$\Bigl(\forall y_1, y_2 \in K_0,\; y_1 \neq 0 \to y_2 \neq 0 \to y_1 \neq y_2 \to
  \exists i < k,\; \exists z \in K_0,\; L_i(z) = \frac{P_i(y_1, y_2)}{y_1^{a_i} y_2^{b_i} (y_1 - y_2)^{c_i}}\Bigr)$$
**UNCONDITIONALLY** to **ALL** `(y₁, y₂) ∈ H* × H*` with `y₁ ≠ 0`, `y₂ ≠ 0`, `y₁ ≠ y₂`, via the
3-chart ultrametric blow-up of $M_{0,4}$ and `m04_normal_form_any_y`! -/
theorem additive_disj_m04_crossing_moving_pole_stdCoarsen_transfer
    {K₀ Hs : Type u} [Field K₀] [Field Hs]
    {Γ₀ ΓHs : Type v} [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero ΓHs]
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
    (P : Fin k → Polynomial (Polynomial K₀)) (a b c : Fin k → ℕ)
    (hK : ∀ y₁ y₂ : K₀, y₁ ≠ 0 → y₂ ≠ 0 → y₁ ≠ y₂ →
      ∃ i : Fin k, ∃ z : K₀,
        (L i).eval p z = bivarEval (P i) y₁ y₂ / (y₁ ^ (a i) * y₂ ^ (b i) * (y₁ - y₂) ^ (c i))) :
    ∀ y₁ y₂ : Hs, y₁ ≠ 0 → y₂ ≠ 0 → y₁ ≠ y₂ →
      ∃ i : Fin k, ∃ z : Hs,
        ((L i).map σ).eval p z =
          bivarEval (bivarMap σ (P i)) y₁ y₂ / (y₁ ^ (a i) * y₂ ^ (b i) * (y₁ - y₂) ^ (c i)) := by
  classical
  let w := stdCoarsen vHs htHs0 htHs_lt hγ_max
  intro y₁ y₂ hy₁ hy₂ hne
  have hv₁_pos : 0 < w y₁ := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hy₁)
  have hv₂_pos : 0 < w y₂ := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hy₂)
  rcases lt_trichotomy (w y₁) (w y₂) with hlt | heq | hgt
  · -- Chart 2: `w y₁ < w y₂` → set `x = -y₁ / y₂` (`w x < 1`, `w(1+x) = 1`), `y = y₂`!
    -- `(y₁, y₂) = (-y * x, y)`, `y₁ - y₂ = -y * (1 + x)`.
    let x : Hs := -(y₁ / y₂)
    have hx_ne : x ≠ 0 := neg_ne_zero.mpr (div_ne_zero hy₁ hy₂)
    have hwx_lt : w x < 1 := by
      dsimp only [x]; rw [Valuation.map_neg, map_div₀, div_eq_mul_inv]
      calc w y₁ * (w y₂)⁻¹ < w y₂ * (w y₂)⁻¹ := mul_lt_mul_of_pos_right hlt (inv_pos.mpr hv₂_pos)
        _ = 1 := mul_inv_cancel₀ hv₂_pos.ne'
    have hw1x : w (1 + x) = 1 := by
      rw [w.map_add_of_distinct_val (by simpa using hwx_lt.ne'), max_eq_left (by simpa using hwx_lt.le), map_one]
    let Q (i : Fin k) : Polynomial (Polynomial K₀) :=
      Polynomial.C (Polynomial.C ((-1 : K₀) ^ (a i + c i))) *
        (P i).comp (-(Polynomial.C Polynomial.X * Polynomial.X))
    have hQ_eval : ∀ {M : Type u} [Field M] (τ : K₀ →+* M) (u v : M)
        (hu : u ≠ 0) (hv : v ≠ 0) (h1u : 1 + u ≠ 0) (i : Fin k),
        bivarEval (bivarMap τ (Q i)) u v / (u ^ (a i) * (1 + u) ^ (c i) * v ^ (a i + b i + c i)) =
          bivarEval (bivarMap τ (P i)) (-v * u) v / ((-v * u) ^ (a i) * v ^ (b i) * (-v * u - v) ^ (c i)) := by
      intro M _ τ u v hu hv h1u i
      have hnum : bivarEval (bivarMap τ (Q i)) u v =
          (-1 : M) ^ (a i + c i) * bivarEval (bivarMap τ (P i)) (-v * u) v := by
        rw [bivarEval_map, bivarEval_map]
        dsimp only [Q]
        rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_comp, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_comp]
        simp only [Polynomial.coe_eval₂RingHom, map_pow, map_neg, map_one,
          Polynomial.map_neg, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
          Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval₂_X]
        congr 1; congr 1; ring
      rw [hnum]
      have hden : (-v * u) ^ (a i) * v ^ (b i) * (-v * u - v) ^ (c i) =
          (-1 : M) ^ (a i + c i) * (u ^ (a i) * (1 + u) ^ (c i) * v ^ (a i + b i + c i)) := by
        have h1 : -v * u = (-1 : M) * v * u := by ring
        have h2 : -v * u - v = (-1 : M) * v * (1 + u) := by ring
        rw [h2, h1, mul_pow, mul_pow, mul_pow, mul_pow, pow_add, pow_add, pow_add]
        ring
      rw [hden]
      have hsign : (-1 : M) ^ (a i + c i) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      have hsq : ((-1 : M) ^ (a i + c i)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      field_simp [pow_ne_zero _ hu, pow_ne_zero _ hv, pow_ne_zero _ h1u, hsign]
      rw [hsq, one_mul]
    have hK' : ∀ u v : K₀, u ≠ 0 → v ≠ 0 → 1 + u ≠ 0 →
        ∃ i : Fin k, ∃ z : K₀,
          (L i).eval p z = bivarEval (Q i) u v / (u ^ (a i) * (1 + u) ^ (c i) * v ^ (a i + b i + c i)) := by
      intro u v hu hv h1u
      have hne' : -v * u ≠ v := fun h0 => h1u (by
        have : v * (1 + u) = 0 := by linear_combination -h0
        exact (mul_eq_zero.mp this).resolve_left hv)
      obtain ⟨i, z, hz⟩ := hK (-v * u) v (mul_ne_zero (neg_ne_zero.mpr hv) hu) hv hne'
      refine ⟨i, z, ?_⟩
      have h1 := hQ_eval (RingHom.id K₀) u v hu hv h1u i
      simp only [bivarMap, Polynomial.map_id, Polynomial.mapRingHom_id] at h1
      rw [h1]; exact hz
    obtain ⟨i, z, hz⟩ := m04_normal_form_any_y vK vHs p htK0 htK1 hgen hcartier htHs0 htHs_lt
      hγ_max σ htriv hres L Q c (fun i => a i + b i + c i) a hK' hx_ne hy₂ hwx_lt.le hw1x
    refine ⟨i, z, ?_⟩
    have h1x_ne : 1 + x ≠ 0 := (Valuation.ne_zero_iff w).mp (by rw [hw1x]; exact one_ne_zero)
    rw [hQ_eval σ x y₂ hx_ne hy₂ h1x_ne i] at hz
    have hback : -y₂ * x = y₁ := by dsimp only [x]; field_simp [hy₂]
    rwa [hback] at hz
  · -- Chart 1 & 4: `w y₁ = w y₂` → set `x = (y₁ - y₂) / y₂` (`w x ≤ 1`, `1 + x = y₁ / y₂`, `w(1+x) = 1`), `y = y₂`!
    let x : Hs := (y₁ - y₂) / y₂
    have hx_ne : x ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) hy₂
    have hwx_le : w x ≤ 1 := by
      dsimp only [x]; rw [map_div₀, div_eq_mul_inv]
      have hsub : w (y₁ - y₂) ≤ w y₂ := (w.map_sub _ _).trans (max_le heq.le le_rfl)
      calc w (y₁ - y₂) * (w y₂)⁻¹ ≤ w y₂ * (w y₂)⁻¹ := mul_le_mul_of_nonneg_right hsub zero_le
        _ = 1 := mul_inv_cancel₀ hv₂_pos.ne'
    have h1x_eq : 1 + x = y₁ / y₂ := by dsimp only [x]; field_simp [hy₂]; ring
    have hw1x : w (1 + x) = 1 := by rw [h1x_eq, map_div₀, heq, div_self hv₂_pos.ne']
    let Q (i : Fin k) : Polynomial (Polynomial K₀) :=
      (P i).comp (Polynomial.C Polynomial.X * (1 + Polynomial.X))
    have hQ_eval : ∀ {M : Type u} [Field M] (τ : K₀ →+* M) (u v : M)
        (hu : u ≠ 0) (hv : v ≠ 0) (h1u : 1 + u ≠ 0) (i : Fin k),
        bivarEval (bivarMap τ (Q i)) u v / (u ^ (c i) * (1 + u) ^ (a i) * v ^ (a i + b i + c i)) =
          bivarEval (bivarMap τ (P i)) (v * (1 + u)) v /
            ((v * (1 + u)) ^ (a i) * v ^ (b i) * (v * (1 + u) - v) ^ (c i)) := by
      intro M _ τ u v hu hv h1u i
      have hnum : bivarEval (bivarMap τ (Q i)) u v = bivarEval (bivarMap τ (P i)) (v * (1 + u)) v := by
        rw [bivarEval_map, bivarEval_map]
        dsimp only [Q]
        rw [Polynomial.map_comp, Polynomial.eval_comp]
        simp [Polynomial.eval_map]
      rw [hnum]
      congr 1
      have hsub : v * (1 + u) - v = v * u := by ring
      rw [hsub, mul_pow, mul_pow, pow_add, pow_add]
      ring
    have hK' : ∀ u v : K₀, u ≠ 0 → v ≠ 0 → 1 + u ≠ 0 →
        ∃ i : Fin k, ∃ z : K₀,
          (L i).eval p z = bivarEval (Q i) u v / (u ^ (c i) * (1 + u) ^ (a i) * v ^ (a i + b i + c i)) := by
      intro u v hu hv h1u
      have hne' : v * (1 + u) ≠ v := fun h0 => hu (by
        have : v * u = 0 := by linear_combination h0
        exact (mul_eq_zero.mp this).resolve_left hv)
      obtain ⟨i, z, hz⟩ := hK (v * (1 + u)) v (mul_ne_zero hv h1u) hv hne'
      refine ⟨i, z, ?_⟩
      have h1 := hQ_eval (RingHom.id K₀) u v hu hv h1u i
      simp only [bivarMap, Polynomial.map_id, Polynomial.mapRingHom_id] at h1
      rw [h1]; exact hz
    obtain ⟨i, z, hz⟩ := m04_normal_form_any_y vK vHs p htK0 htK1 hgen hcartier htHs0 htHs_lt
      hγ_max σ htriv hres L Q a (fun i => a i + b i + c i) c hK' hx_ne hy₂ hwx_le hw1x
    refine ⟨i, z, ?_⟩
    have h1x_ne : 1 + x ≠ 0 := (Valuation.ne_zero_iff w).mp (by rw [hw1x]; exact one_ne_zero)
    rw [hQ_eval σ x y₂ hx_ne hy₂ h1x_ne i] at hz
    have hback : y₂ * (1 + x) = y₁ := by rw [h1x_eq]; field_simp [hy₂]
    rwa [hback] at hz
  · -- Chart 3: `w y₂ < w y₁` → set `x = -y₂ / y₁` (`w x < 1`, `w(1+x) = 1`), `y = y₁`!
    -- `(y₁, y₂) = (y, -y * x)`, `y₁ - y₂ = y * (1 + x)`.
    let x : Hs := -(y₂ / y₁)
    have hx_ne : x ≠ 0 := neg_ne_zero.mpr (div_ne_zero hy₂ hy₁)
    have hwx_lt : w x < 1 := by
      dsimp only [x]; rw [Valuation.map_neg, map_div₀, div_eq_mul_inv]
      calc w y₂ * (w y₁)⁻¹ < w y₁ * (w y₁)⁻¹ := mul_lt_mul_of_pos_right hgt (inv_pos.mpr hv₁_pos)
        _ = 1 := mul_inv_cancel₀ hv₁_pos.ne'
    have hw1x : w (1 + x) = 1 := by
      rw [w.map_add_of_distinct_val (by simpa using hwx_lt.ne'), max_eq_left (by simpa using hwx_lt.le), map_one]
    let Q (i : Fin k) : Polynomial (Polynomial K₀) :=
      Polynomial.C (Polynomial.C ((-1 : K₀) ^ (b i))) *
        (bivarSwap (P i)).comp (-(Polynomial.C Polynomial.X * Polynomial.X))
    have hQ_eval : ∀ {M : Type u} [Field M] (τ : K₀ →+* M) (u v : M)
        (hu : u ≠ 0) (hv : v ≠ 0) (h1u : 1 + u ≠ 0) (i : Fin k),
        bivarEval (bivarMap τ (Q i)) u v / (u ^ (b i) * (1 + u) ^ (c i) * v ^ (a i + b i + c i)) =
          bivarEval (bivarMap τ (P i)) v (-v * u) / (v ^ (a i) * (-v * u) ^ (b i) * (v - -v * u) ^ (c i)) := by
      intro M _ τ u v hu hv h1u i
      have hnum : bivarEval (bivarMap τ (Q i)) u v =
          (-1 : M) ^ (b i) * bivarEval (bivarMap τ (P i)) v (-v * u) := by
        rw [← bivarEval_map_bivarSwap τ (P i) v (-v * u)]
        rw [bivarEval_map, bivarEval_map]
        dsimp only [Q]
        rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_comp, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_comp]
        simp only [Polynomial.coe_eval₂RingHom, map_pow, map_neg, map_one,
          Polynomial.map_neg, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
          Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval₂_X]
        congr 1; congr 1; ring
      rw [hnum]
      have hden : v ^ (a i) * (-v * u) ^ (b i) * (v - -v * u) ^ (c i) =
          (-1 : M) ^ (b i) * (u ^ (b i) * (1 + u) ^ (c i) * v ^ (a i + b i + c i)) := by
        have h1 : -v * u = (-1 : M) * v * u := by ring
        have h2 : v - -v * u = v * (1 + u) := by ring
        rw [h2, h1, mul_pow, mul_pow, mul_pow, pow_add, pow_add]
        ring
      rw [hden]
      have hsign : (-1 : M) ^ (b i) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      have hsq : ((-1 : M) ^ (b i)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      field_simp [pow_ne_zero _ hu, pow_ne_zero _ hv, pow_ne_zero _ h1u, hsign]
      rw [hsq, one_mul]
    have hK' : ∀ u v : K₀, u ≠ 0 → v ≠ 0 → 1 + u ≠ 0 →
        ∃ i : Fin k, ∃ z : K₀,
          (L i).eval p z = bivarEval (Q i) u v / (u ^ (b i) * (1 + u) ^ (c i) * v ^ (a i + b i + c i)) := by
      intro u v hu hv h1u
      have hne' : v ≠ -v * u := fun h0 => h1u (by
        have : v * (1 + u) = 0 := by linear_combination h0
        exact (mul_eq_zero.mp this).resolve_left hv)
      obtain ⟨i, z, hz⟩ := hK v (-v * u) hv (mul_ne_zero (neg_ne_zero.mpr hv) hu) hne'
      refine ⟨i, z, ?_⟩
      have h1 := hQ_eval (RingHom.id K₀) u v hu hv h1u i
      simp only [bivarMap, Polynomial.map_id, Polynomial.mapRingHom_id] at h1
      rw [h1]; exact hz
    obtain ⟨i, z, hz⟩ := m04_normal_form_any_y vK vHs p htK0 htK1 hgen hcartier htHs0 htHs_lt
      hγ_max σ htriv hres L Q c (fun i => a i + b i + c i) b hK' hx_ne hy₁ hwx_lt.le hw1x
    refine ⟨i, z, ?_⟩
    have h1x_ne : 1 + x ≠ 0 := (Valuation.ne_zero_iff w).mp (by rw [hw1x]; exact one_ne_zero)
    rw [hQ_eval σ x y₁ hx_ne hy₁ h1x_ne i] at hz
    have hback : -y₁ * x = y₂ := by dsimp only [x]; field_simp [hy₁]
    rwa [hback] at hz

end BivarMovingPoleWildDisj

/-! ## Section 3: Target 3B.1 — Unbounded & Nested Multi-Layer Coupled Defect CIs

This section sharpens and extends Wave 9's single-layer bounded defect CI obstructions in two
directions:
1. **Cross-Pod Audit of Pod 2 (`#106`) & `dreamer-bee-w9` (`#119`) Stubborn CIs (S1–S3):**
   - `s1_mixed_as_cartier_three_regimes`: complete 3-regime trichotomy for the mixed Artin–Schreier /
     Cartier CI $z^p - z = (U^p + t V^p)^{-1}$ across all primes $p \ge 2$ and arbitrary-rank
     Henselian valued fields ($H, K_0, H^*$ simultaneously).
   - `s1_collision_ray_odd_p_solvable_vs_char2_obs`: exact $k = 1$ collision-ray identity
     $(U^p + t V^p)^{-1} - \wp(U^{-1}) = q^{p-2} / (1 + q^{p-1})$ ($q = s^p / t$), proving
     Henselian solvability for every odd prime $p \ge 3$ and sharp $\mathbb{F}_2$-residue
     obstruction at $p = 2$ (confirming `dreamer-bee-w9` `#119`).
   - `s2_nonlinear_perturbed_kuhlmann_obs` and `s3_polar_and_wp_perturbed_kuhlmann_obs`:
     all-prime non-solvability of S2 ($u_1^p - u_1 = \varepsilon^{-p} + \delta_1 \wedge u_2^p - u_2 = u_1^m$,
     $p \nmid m$) and S3 (including the Layer-1-solvable / Layer-2-obstructed $\wp$-perturbation wall
     of `#119` 3c).
2. **Unbounded & Nested Multi-Layer Coupled Defect CIs (Beyond Wave 9's Bounded Hypothesis):**
   - `unbounded_kuhlmann_cartier_odd_p_obs` & `unbounded_kuhlmann_cartier_char2_dichotomy`:
     exact $p \ge 3$ vs. $p = 2$ dichotomy for $Z_1^p - Z_1 = t^{-1} + t X_1^p$ with **unbounded** $X_1$.
   - `unbounded_2layer_kuhlmann_ferocious_auto_bound_obs`: 2-layer Kuhlmann–ferocious CI where
     Layer 2 automatically enforces the valuation bound on unbounded $X_1$ for all primes $p \ge 2$.
   - `unbounded_2layer_coupled_kuhlmann_all_prime_obs`: all-prime ($p \ge 2$) unbounded 2-layer
     coupled Kuhlmann obstruction $Z_1^p - Z_1 = t^{-1} + X_1 \wedge Z_2^p - Z_2 = t^{-1} + t X_1 + 1$,
     plus the exact $+0$ sharp contrast ($p = 2$ solvable by $X_1 = t^{-2}$ vs. $p \ge 3$ obstructed).
   - `two_layer_ferocious_fixed_a1_tower_transfer`: positive multi-layer collapse — every 2-layer
     coupled fixed-$a_1$ ferocious CI tower collapses rigidly to a polynomial section pair
     $(S_1, S_2) \in K_0[X]^2$ and transfers unconditionally to EVERY field extension $M / K_0$! -/

section NestedMultiLayerDefectCIs

/-- Artin–Schreier Henselian surjectivity on `𝔪_v`: for ANY char-`p` Henselian valued field `(M, v)`
and ANY `δ ∈ M` with `v δ < 1`, there exists `u ∈ M` with `v u < 1` and `u^p - u = δ`. -/
private lemma henselian_as_maxIdeal_surj_w10
    {M : Type*} [Field M] {ΓM : Type*} [LinearOrderedCommGroupWithZero ΓM]
    (v : Valuation M ΓM) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP M p]
    {δ : M} (hδ : v δ < 1) :
    ∃ u : M, v u < 1 ∧ u ^ p - u = δ := by
  let σ : ZMod p →+* M := ZMod.castHom (dvd_refl p) M
  have htriv : ∀ c : ZMod p, c ≠ 0 → v (σ c) = 1 := by
    intro c hc
    have hc_pos : 0 < c.val := Nat.pos_of_ne_zero fun h0 => hc ((ZMod.val_eq_zero c).mp h0)
    have hndvd : ¬ p ∣ c.val := Nat.not_dvd_of_pos_of_lt hc_pos c.val_lt
    have hcast : σ c = (c.val : M) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val c]
      exact map_natCast σ c.val
    rw [hcast]
    exact val_natCast_eq_one_of_not_dvd v p hndvd
  obtain ⟨u, hu_lt, hu_eq⟩ :=
    coarse_henselian_additive_maxIdeal_surj v p σ htriv (SeparableAdditiveOp.asOp (ZMod p)) hδ
  refine ⟨u, hu_lt, ?_⟩
  have hmap : ((SeparableAdditiveOp.asOp (ZMod p)).map σ).eval p u = u ^ p - u := by
    unfold SeparableAdditiveOp.asOp SeparableAdditiveOp.map SeparableAdditiveOp.eval
    rw [Fin.sum_univ_one]
    simp
    ring
  rwa [hmap] at hu_eq

/-- If `1 < v z` in a char-`p` valued field, then `v (z^p - z) = v z ^ p`. -/
private lemma as_val_gt_one_eq_pow_p
    {M : Type*} [Field M] {ΓM : Type*} [LinearOrderedCommGroupWithZero ΓM]
    (v : Valuation M ΓM) (p : ℕ) [hp : Fact p.Prime]
    {z : M} (hz : 1 < v z) :
    v (z ^ p - z) = v z ^ p := by
  have hz_lt_zp : v z < v (z ^ p) := by
    rw [Valuation.map_pow]
    have h1 : v z ^ p = v z * v z ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le]
    rw [h1]
    have hgt1 : 1 < v z ^ (p - 1) := by
      have hp1 : 0 < p - 1 := by have := hp.out.two_le; omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp1.ne'
      rw [hk, pow_succ]
      calc (1 : ΓM) = 1 * 1 := (one_mul 1).symm
        _ < 1 * v z := mul_lt_mul_of_pos_left hz zero_lt_one
        _ ≤ v z ^ k * v z := mul_le_mul_of_nonneg_right (one_le_pow₀ hz.le) zero_le
    calc v z = v z * 1 := (mul_one _).symm
      _ < v z * v z ^ (p - 1) := mul_lt_mul_of_pos_left hgt1 (zero_lt_one.trans hz)
  have hneg : v (-z) < v (z ^ p) := by rwa [Valuation.map_neg]
  rw [sub_eq_add_neg, v.map_add_of_distinct_val hneg.ne', max_eq_left hneg.le, Valuation.map_pow]

/-- Over ANY char-`p` valued field `(M, v)` (no residue hypothesis needed!), if `1 < v a` and
`v a ∉ Γ^p`, then `z^p - z = a` has NO solution `z ∈ M`. -/
private lemma as_no_sol_of_val_gt_one_not_pth_pow
    {M : Type*} [Field M] {ΓM : Type*} [LinearOrderedCommGroupWithZero ΓM]
    (v : Valuation M ΓM) (p : ℕ) [hp : Fact p.Prime]
    {a : M} (ha_gt1 : 1 < v a) (ha_np : ∀ u : M, v u ^ p ≠ v a) :
    ∀ z : M, z ^ p - z ≠ a := by
  intro z hz
  have hz_gt1 : 1 < v z := by
    by_contra hle; push Not at hle
    have hzp : v (z ^ p) ≤ 1 := by rw [Valuation.map_pow]; exact pow_le_one' hle p
    have hsub : v (z ^ p - z) ≤ 1 := (v.map_sub _ _).trans (max_le hzp hle)
    rw [hz] at hsub
    exact not_lt_of_ge hsub ha_gt1
  have hval := as_val_gt_one_eq_pow_p v p hz_gt1
  rw [hz] at hval
  exact ha_np z hval.symm

/-- Over ANY char-`p` valued field `(M, v)` with residue field `𝔽_p`, if `v a = 1`, then
`z^p - z = a` has NO solution `z ∈ M`. -/
private lemma as_val_eq_one_no_sol_of_fp_res
    {M : Type*} [Field M] {ΓM : Type*} [LinearOrderedCommGroupWithZero ΓM]
    (v : Valuation M ΓM) (p : ℕ) [hp : Fact p.Prime] [CharP M p]
    (hres : ∀ x : M, v x ≤ 1 → ∃ r : ZMod p, v (x - liftZMod M p r) < 1)
    {a : M} (ha1 : v a = 1) :
    ∀ z : M, z ^ p - z ≠ a := by
  intro z hz
  exact as_not_mem_wp_sound_canonical_witness v p hres
    ⟨0, Or.inl (by simpa [zero_pow hp.out.ne_zero] using ha1)⟩ z hz

/-- If `c ≠ 0` has `v c ∉ Γ^p` and `p ∤ m`, then neither `v c ^ m` nor `v c⁻¹ ^ m` is in `Γ^p`. -/
private lemma not_pth_pow_pow_of_not_dvd
    {M : Type*} [Field M] {ΓM : Type*} [LinearOrderedCommGroupWithZero ΓM]
    (v : Valuation M ΓM) (p : ℕ) [hp : Fact p.Prime]
    {c : M} (hc0 : c ≠ 0) (hc_np : ∀ u : M, v u ^ p ≠ v c)
    {m : ℕ} (hndvd : ¬ p ∣ m) :
    (∀ u : M, v u ^ p ≠ v c ^ m) ∧ (∀ u : M, v u ^ p ≠ v c⁻¹ ^ m) := by
  have hcop : Nat.Coprime p m := hp.out.coprime_iff_not_dvd.mpr hndvd
  have hbez : (p : ℤ) * Nat.gcdA p m + (m : ℤ) * Nat.gcdB p m = 1 := by
    have h := Nat.gcd_eq_gcd_ab p m
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h.symm
  have hmain : ∀ {d : M}, d ≠ 0 → (∀ u : M, v u ^ p ≠ v d) → ∀ u : M, v u ^ p ≠ v d ^ m := by
    intro d hd0 hd_np u hu
    have hu0 : u ≠ 0 := by
      intro h0; subst h0
      rw [Valuation.map_zero, zero_pow hp.out.ne_zero] at hu
      exact pow_ne_zero m ((Valuation.ne_zero_iff v).mpr hd0) hu.symm
    let w : M := d ^ (Nat.gcdA p m) * u ^ (Nat.gcdB p m)
    apply hd_np w
    dsimp only [w]
    rw [Valuation.map_mul, map_zpow₀, map_zpow₀, mul_pow, ← zpow_natCast (v d ^ _),
      ← zpow_natCast (v u ^ _), ← zpow_mul, ← zpow_mul, mul_comm (Nat.gcdA p m),
      mul_comm (Nat.gcdB p m), zpow_mul (v u) (p : ℤ), zpow_natCast (v u) p, hu,
      ← zpow_natCast (v d) m, ← zpow_mul, ← zpow_add₀ ((Valuation.ne_zero_iff v).mpr hd0),
      hbez, zpow_one]
  have hcinv_np : ∀ u : M, v u ^ p ≠ v c⁻¹ := by
    intro u hu
    have hu0 : u ≠ 0 := by
      intro h0; subst h0
      rw [Valuation.map_zero, zero_pow hp.out.ne_zero] at hu
      exact ((Valuation.ne_zero_iff v).mpr (inv_ne_zero hc0)) hu.symm
    apply hc_np u⁻¹
    rw [map_inv₀, inv_pow, hu, map_inv₀, inv_inv]
  exact ⟨hmain hc0 hc_np, hmain (inv_ne_zero hc0) hcinv_np⟩

/-- **Target 3B.1 Theorem 1 — Complete 3-Regime Trichotomy for Pod 2's S1 Mixed AS–Cartier CI (`#106`):**
For the mixed Artin–Schreier / Cartier CI $z^p - z = (U^p + t V^p)^{-1}$ over ANY char-`p` valued
field `(M, v)` with Cartier `p`-coset separation `hcoset` (simultaneously $H$, $K_0$, and $H^*$):
1. **`V`-dominant wall (`v U ^ p < v t * v V ^ p < 1`):** ZERO solutions `z ∈ M`;
2. **Intermediate obstruction window (`v U < 1`, `v U ^ (2p - 1) < v t * v V ^ p < v U ^ p`):**
   ZERO solutions `z ∈ M` (subtracting $\wp(U^{-1})$ exposes a non-`p`-th-power pole);
3. **`U`-dominant Henselian equivalence (`v U < 1`, `v t * v V ^ p < v U ^ (2p)`):**
   `(∃ z, z^p - z = (U^p + t V^p)⁻¹) ↔ (∃ z, z^p - z = U⁻¹)`. -/
theorem s1_mixed_as_cartier_three_regimes
    {M : Type*} [Field M] {ΓM : Type*} [LinearOrderedCommGroupWithZero ΓM]
    (v : Valuation M ΓM) (p : ℕ) [hp : Fact p.Prime] [CharP M p]
    {t U V : M} (ht0 : v t ≠ 0)
    (hcoset : ∀ (i j : Fin p) (a b : M), a ≠ 0 → b ≠ 0 →
      v a ^ p * v t ^ (i : ℕ) = v b ^ p * v t ^ (j : ℕ) → i = j)
    (hden : U ^ p + t * V ^ p ≠ 0) :
    -- (1) V-dominant wall:
    (v U ^ p < v t * v V ^ p → v t * v V ^ p < 1 →
      ∀ z : M, z ^ p - z ≠ (U ^ p + t * V ^ p)⁻¹) ∧
    -- (2) Intermediate obstruction window:
    (U ≠ 0 → v U < 1 → v U ^ (2 * p - 1) < v t * v V ^ p → v t * v V ^ p < v U ^ p →
      ∀ z : M, z ^ p - z ≠ (U ^ p + t * V ^ p)⁻¹) ∧
    -- (3) U-dominant Henselian equivalence:
    (HenselianLocalRing (ValRing v) → U ≠ 0 → v U < 1 → v t * v V ^ p < v U ^ (2 * p) →
      ((∃ z : M, z ^ p - z = (U ^ p + t * V ^ p)⁻¹) ↔ (∃ z : M, z ^ p - z = U⁻¹))) := by
  have ht_ne : t ≠ 0 := (Valuation.ne_zero_iff v).mp ht0
  have h1_lt_p : 1 < p := hp.out.one_lt
  have hident : U ≠ 0 →
      (U ^ p + t * V ^ p)⁻¹ - ((U⁻¹) ^ p - U⁻¹) =
        U⁻¹ - (t * V ^ p) / (U ^ p * (U ^ p + t * V ^ p)) := by
    intro hU
    rw [inv_pow]
    field_simp [hU, pow_ne_zero p hU, hden]
    ring
  refine ⟨?_, ?_, ?_⟩
  · -- (1) V-dominant wall
    intro hdom hlt1
    have hV_ne : V ≠ 0 := by
      intro h0; subst h0
      rw [Valuation.map_zero, zero_pow hp.out.ne_zero, mul_zero] at hdom
      exact not_lt_of_ge zero_le hdom
    have hval_den : v (U ^ p + t * V ^ p) = v t * v V ^ p := by
      have hlt : v (U ^ p) < v (t * V ^ p) := by
        simpa [Valuation.map_mul, Valuation.map_pow] using hdom
      rw [v.map_add_of_distinct_val hlt.ne, max_eq_right hlt.le, Valuation.map_mul, Valuation.map_pow]
    have hgt1 : 1 < v (U ^ p + t * V ^ p)⁻¹ := by
      rw [map_inv₀, hval_den]
      exact one_lt_inv_iff₀.mpr ⟨mul_pos (zero_lt_iff.mpr ht0)
        (pow_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hV_ne)) p), hlt1⟩
    have hnp : ∀ u : M, v u ^ p ≠ v (U ^ p + t * V ^ p)⁻¹ := by
      intro u hu
      have hu0 : u ≠ 0 := by
        intro h0; subst h0
        rw [Valuation.map_zero, zero_pow hp.out.ne_zero] at hu
        exact (zero_lt_one.trans hgt1).ne hu
      rw [map_inv₀, hval_den] at hu
      have hmul : v (u * V) ^ p * v t ^ (1 : ℕ) = v (1 : M) ^ p * v t ^ (0 : ℕ) := by
        rw [Valuation.map_mul, mul_pow, pow_one, map_one, one_pow, pow_zero, mul_one,
          mul_assoc (v u ^ p), mul_comm (v V ^ p), hu,
          inv_mul_cancel₀ (mul_ne_zero ht0 (pow_ne_zero p ((Valuation.ne_zero_iff v).mpr hV_ne)))]
      have heq := hcoset ⟨1, h1_lt_p⟩ ⟨0, hp.out.pos⟩ (u * V) 1 (mul_ne_zero hu0 hV_ne) one_ne_zero hmul
      exact Nat.one_ne_zero (congrArg Fin.val heq)
    exact as_no_sol_of_val_gt_one_not_pth_pow v p hgt1 hnp
  · -- (2) Intermediate obstruction window
    intro hU hU_lt1 hlo hhi z hz
    have hU_pos : 0 < v U := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hU)
    have hV_ne : V ≠ 0 := by
      intro h0; subst h0
      rw [Valuation.map_zero, zero_pow hp.out.ne_zero, mul_zero] at hlo
      exact not_lt_of_ge zero_le hlo
    have hval_den : v (U ^ p + t * V ^ p) = v U ^ p := by
      have hlt : v (t * V ^ p) < v (U ^ p) := by
        simpa [Valuation.map_mul, Valuation.map_pow] using hhi
      rw [v.map_add_of_distinct_val hlt.ne', max_eq_left hlt.le, Valuation.map_pow]
    have hval_err : v ((t * V ^ p) / (U ^ p * (U ^ p + t * V ^ p))) =
        v t * v V ^ p * (v U ^ (2 * p))⁻¹ := by
      rw [map_div₀, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
        hval_den, ← pow_add, show p + p = 2 * p by omega, div_eq_mul_inv]
    have hUinv_lt_err : v U⁻¹ < v ((t * V ^ p) / (U ^ p * (U ^ p + t * V ^ p))) := by
      rw [hval_err, map_inv₀]
      have hpow_pos : 0 < v U ^ (2 * p) := pow_pos hU_pos (2 * p)
      have hsplit : v U ^ (2 * p) = v U * v U ^ (2 * p - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have h1 : (v U)⁻¹ = v U ^ (2 * p - 1) * (v U ^ (2 * p))⁻¹ := by
        rw [hsplit, mul_inv, mul_comm (v U)⁻¹, ← mul_assoc,
          mul_inv_cancel₀ (pow_pos hU_pos _).ne', one_mul]
      rw [h1]
      exact mul_lt_mul_of_pos_right hlo (inv_pos.mpr hpow_pos)
    have hval_res : v ((U ^ p + t * V ^ p)⁻¹ - ((U⁻¹) ^ p - U⁻¹)) =
        v t * v V ^ p * (v U ^ (2 * p))⁻¹ := by
      rw [hident hU, sub_eq_add_neg]
      have hlt : v U⁻¹ < v (-((t * V ^ p) / (U ^ p * (U ^ p + t * V ^ p)))) := by
        rwa [Valuation.map_neg]
      rw [v.map_add_of_distinct_val hlt.ne, max_eq_right hlt.le, Valuation.map_neg, hval_err]
    have hgt1 : 1 < v ((U ^ p + t * V ^ p)⁻¹ - ((U⁻¹) ^ p - U⁻¹)) := by
      have h1 : 1 < v U⁻¹ := by rw [map_inv₀]; exact one_lt_inv_iff₀.mpr ⟨hU_pos, hU_lt1⟩
      rw [hval_res, ← hval_err]
      exact h1.trans hUinv_lt_err
    have hnp : ∀ u : M, v u ^ p ≠ v ((U ^ p + t * V ^ p)⁻¹ - ((U⁻¹) ^ p - U⁻¹)) := by
      intro u hu
      have hu0 : u ≠ 0 := by
        intro h0; subst h0
        rw [Valuation.map_zero, zero_pow hp.out.ne_zero] at hu
        exact (zero_lt_one.trans hgt1).ne hu
      rw [hval_res] at hu
      have hmul : v (u * U ^ 2) ^ p * v t ^ (0 : ℕ) = v V ^ p * v t ^ (1 : ℕ) := by
        rw [Valuation.map_mul, Valuation.map_pow, mul_pow, ← pow_mul, pow_zero, mul_one, pow_one,
          hu, mul_comm (v t), mul_assoc,
          show 2 * p = 2 * p from rfl,
          inv_mul_cancel₀ (pow_ne_zero (2 * p) hU_pos.ne'), mul_one]
      have heq := hcoset ⟨0, hp.out.pos⟩ ⟨1, h1_lt_p⟩ (u * U ^ 2) V
        (mul_ne_zero hu0 (pow_ne_zero 2 hU)) hV_ne hmul
      exact Nat.zero_ne_one (congrArg Fin.val heq)
    have hshift : (z - U⁻¹) ^ p - (z - U⁻¹) = (U ^ p + t * V ^ p)⁻¹ - ((U⁻¹) ^ p - U⁻¹) := by
      rw [sub_pow_char]; linear_combination hz
    exact as_no_sol_of_val_gt_one_not_pth_pow v p hgt1 hnp (z - U⁻¹) hshift
  · -- (3) U-dominant Henselian equivalence
    intro hHens hU hU_lt1 hlt2p
    have hU_pos : 0 < v U := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hU)
    have h2p_lt_p : v U ^ (2 * p) < v U ^ p := by
      exact pow_lt_pow_right_of_lt_one₀ hU_pos hU_lt1 (by have := hp.out.two_le; omega)
    have hval_den : v (U ^ p + t * V ^ p) = v U ^ p := by
      have hlt : v (t * V ^ p) < v (U ^ p) := by
        simpa [Valuation.map_mul, Valuation.map_pow] using hlt2p.trans h2p_lt_p
      rw [v.map_add_of_distinct_val hlt.ne', max_eq_left hlt.le, Valuation.map_pow]
    have herr_lt1 : v (-((t * V ^ p) / (U ^ p * (U ^ p + t * V ^ p)))) < 1 := by
      rw [Valuation.map_neg, map_div₀, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow,
        Valuation.map_pow, hval_den, ← pow_add, show p + p = 2 * p by omega, div_eq_mul_inv]
      have hpow_pos : 0 < v U ^ (2 * p) := pow_pos hU_pos (2 * p)
      calc v t * v V ^ p * (v U ^ (2 * p))⁻¹
          < v U ^ (2 * p) * (v U ^ (2 * p))⁻¹ := mul_lt_mul_of_pos_right hlt2p (inv_pos.mpr hpow_pos)
        _ = 1 := mul_inv_cancel₀ hpow_pos.ne'
    obtain ⟨w, _, hw⟩ := henselian_as_maxIdeal_surj_w10 v p herr_lt1
    have hdiff : (U ^ p + t * V ^ p)⁻¹ - U⁻¹ = (U⁻¹ + w) ^ p - (U⁻¹ + w) := by
      rw [add_pow_char]
      have h1 := hident hU
      linear_combination h1 - hw
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z - (U⁻¹ + w), ?_⟩
      rw [sub_pow_char]
      linear_combination hz + hdiff
    · rintro ⟨z, hz⟩
      refine ⟨z + (U⁻¹ + w), ?_⟩
      rw [add_pow_char]
      linear_combination hz - hdiff

/-- **Target 3B.1 Theorem 2 — Exact `k = 1` Collision-Ray Odd-`p` vs. `p = 2` Dichotomy
(Confirming `dreamer-bee-w9` `#119`):**
Along the exact `k = 1` collision ray $U = s^p / t$, $V = s^{2p - 1} / t^2$ with $q = s^p / t$
satisfying $v(q) < 1$:
1. **Universal Algebraic Identity (All Primes `p ≥ 2`):**
   $$(U^p + t V^p)^{-1} - \wp(U^{-1}) = \frac{q^{p-2}}{1 + q^{p-1}}.$$
2. **Odd Primes (`p ≥ 3`, Any Henselian `(M, v)`):** Since $p - 2 \ge 1$, the RHS lies in
   $\mathfrak{m}_v$, so the equation $z^p - z = (U^p + t V^p)^{-1}$ **IS SOLVABLE**!
3. **Characteristic `p = 2` (Any $\mathbb{F}_2$-Residue `(M, v)`):** Since $p - 2 = 0$, the RHS is
   $(1 + q)^{-1} \in \mathcal{O}_v^\times$ (valuation $1$), so the equation has **ZERO solutions**! -/
theorem s1_collision_ray_odd_p_solvable_vs_char2_obs
    {M : Type*} [Field M] {ΓM : Type*} [LinearOrderedCommGroupWithZero ΓM]
    (v : Valuation M ΓM) (p : ℕ) [hp : Fact p.Prime] [CharP M p]
    {t s : M} (ht0 : t ≠ 0) (hs0 : s ≠ 0) (hq_lt1 : v (s ^ p / t) < 1) :
    let q : M := s ^ p / t
    let U : M := q
    let V : M := s ^ (2 * p - 1) / t ^ 2
    (U ^ p + t * V ^ p ≠ 0 ∧
      (U ^ p + t * V ^ p)⁻¹ - ((U⁻¹) ^ p - U⁻¹) = q ^ (p - 2) / (1 + q ^ (p - 1))) ∧
    (HenselianLocalRing (ValRing v) → 3 ≤ p → ∃ z : M, z ^ p - z = (U ^ p + t * V ^ p)⁻¹) ∧
    (p = 2 → (∀ x : M, v x ≤ 1 → ∃ r : ZMod p, v (x - liftZMod M p r) < 1) →
      ∀ z : M, z ^ p - z ≠ (U ^ p + t * V ^ p)⁻¹) := by
  intro q U V
  have hq0 : q ≠ 0 := div_ne_zero (pow_ne_zero p hs0) ht0
  have hp1_pos : 0 < p - 1 := by have := hp.out.two_le; omega
  have hqp1_lt1 : v (q ^ (p - 1)) < 1 := by
    rw [Valuation.map_pow]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp1_pos.ne'
    rw [hk, pow_succ']
    calc v q * v q ^ k ≤ v q * 1 := mul_le_mul_of_nonneg_left (pow_le_one' hq_lt1.le k) zero_le
      _ = v q := mul_one _
      _ < 1 := hq_lt1
  have h1qp1_val : v (1 + q ^ (p - 1)) = 1 := by
    rw [v.map_add_of_distinct_val (by simpa using hqp1_lt1.ne'),
      max_eq_left (by simpa using hqp1_lt1.le), map_one]
  have h1qp1_ne : 1 + q ^ (p - 1) ≠ 0 :=
    (Valuation.ne_zero_iff v).mp (by rw [h1qp1_val]; exact one_ne_zero)
  have htVp : t * V ^ p = q ^ (2 * p - 1) := by
    dsimp only [V, q]
    rw [div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    have hsp : (2 * p - 1) * p = p * (2 * p - 1) := Nat.mul_comm _ _
    have ht_sp : t ^ (2 * p) = t * t ^ (2 * p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by have := hp.out.two_le; omega)]
    rw [hsp, ht_sp]
    field_simp [ht0, pow_ne_zero _ ht0]
  have hden_eq : U ^ p + t * V ^ p = q ^ p * (1 + q ^ (p - 1)) := by
    rw [htVp]
    dsimp only [U]
    have h2p : q ^ (2 * p - 1) = q ^ p * q ^ (p - 1) := by
      rw [← pow_add]; congr 1; have := hp.out.two_le; omega
    rw [h2p]; ring
  have hden_ne : U ^ p + t * V ^ p ≠ 0 := by
    rw [hden_eq]; exact mul_ne_zero (pow_ne_zero p hq0) h1qp1_ne
  have hident : (U ^ p + t * V ^ p)⁻¹ - ((U⁻¹) ^ p - U⁻¹) = q ^ (p - 2) / (1 + q ^ (p - 1)) := by
    rw [hden_eq]
    dsimp only [U]
    have hqp : q ^ p = q * q ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le]
    have hqp1 : q ^ (p - 1) = q * q ^ (p - 2) := by
      rw [← pow_succ']; congr 1; have := hp.out.two_le; omega
    rw [inv_pow]
    field_simp [hq0, pow_ne_zero p hq0, h1qp1_ne]
    rw [mul_assoc (q ^ p), ← hqp1]
    linear_combination hqp
  refine ⟨⟨hden_ne, hident⟩, ?_, ?_⟩
  · -- Odd `p ≥ 3`: Henselian solvable!
    intro hHens hp3
    have hqp2_lt1 : v (q ^ (p - 2) / (1 + q ^ (p - 1))) < 1 := by
      rw [map_div₀, h1qp1_val, div_one, Valuation.map_pow]
      have hp2 : 0 < p - 2 := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp2.ne'
      rw [hk, pow_succ']
      calc v q * v q ^ k ≤ v q * 1 := mul_le_mul_of_nonneg_left (pow_le_one' hq_lt1.le k) zero_le
        _ = v q := mul_one _
        _ < 1 := hq_lt1
    obtain ⟨w, _, hw⟩ := henselian_as_maxIdeal_surj_w10 v p hqp2_lt1
    refine ⟨U⁻¹ + w, ?_⟩
    rw [add_pow_char]
    linear_combination hw - hident
  · -- `p = 2`: `𝔽_2`-residue obstructed!
    intro hp2 hres z hz
    have hval1 : v (q ^ (p - 2) / (1 + q ^ (p - 1))) = 1 := by
      rw [map_div₀, h1qp1_val, div_one, hp2, Nat.sub_self, pow_zero, map_one]
    have hshift : (z - U⁻¹) ^ p - (z - U⁻¹) = q ^ (p - 2) / (1 + q ^ (p - 1)) := by
      rw [sub_pow_char]; linear_combination hz + hident
    exact as_val_eq_one_no_sol_of_fp_res v p hres hval1 (z - U⁻¹) hshift

/-- **Target 3B.1 Theorem 3 — Non-Solvability of Pod 2's S2 Nonlinear Perturbed Coupled Kuhlmann CI (`#106`):**
For ANY char-`p` valued field `(M, v)`, ANY prime `p ≥ 2`, `p ∤ m`, `v ε < 1` with `v ε ∉ Γ^p`,
and ANY perturbation `δ₁` with `v δ₁ < v (ε⁻¹ ^ p)`, the coupled system
$$u_1^p - u_1 = \varepsilon^{-p} + \delta_1 \quad \wedge \quad u_2^p - u_2 = u_1^m$$
has **ZERO solutions** `(u₁, u₂) ∈ M × M`! -/
theorem s2_nonlinear_perturbed_kuhlmann_obs
    {M : Type*} [Field M] {ΓM : Type*} [LinearOrderedCommGroupWithZero ΓM]
    (v : Valuation M ΓM) (p : ℕ) [hp : Fact p.Prime]
    {ε δ₁ : M} (hε0 : ε ≠ 0) (hε_lt : v ε < 1) (hε_np : ∀ u : M, v u ^ p ≠ v ε)
    {m : ℕ} (hndvd : ¬ p ∣ m) (hδ₁ : v δ₁ < v (ε⁻¹ ^ p)) :
    ∀ u₁ u₂ : M, u₁ ^ p - u₁ = ε⁻¹ ^ p + δ₁ → u₂ ^ p - u₂ ≠ u₁ ^ m := by
  intro u₁ u₂ hu₁
  have hε_pos : 0 < v ε := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hε0)
  have hεinv_gt1 : 1 < v ε⁻¹ := by rw [map_inv₀]; exact one_lt_inv_iff₀.mpr ⟨hε_pos, hε_lt⟩
  have hrhs_val : v (ε⁻¹ ^ p + δ₁) = v ε⁻¹ ^ p := by
    rw [v.map_add_of_distinct_val hδ₁.ne', max_eq_left hδ₁.le, Valuation.map_pow]
  have hgt1_rhs : 1 < v (ε⁻¹ ^ p + δ₁) := by
    rw [hrhs_val]; exact one_lt_pow₀ hεinv_gt1 hp.out.ne_zero
  have hu₁_gt1 : 1 < v u₁ := by
    by_contra hle; push Not at hle
    have h1 : v (u₁ ^ p - u₁) ≤ 1 :=
      (v.map_sub _ _).trans (max_le (by rw [Valuation.map_pow]; exact pow_le_one' hle p) hle)
    rw [hu₁] at h1
    exact not_lt_of_ge h1 hgt1_rhs
  have hu₁_val : v u₁ = v ε⁻¹ := by
    have hp_eq : v u₁ ^ p = v ε⁻¹ ^ p := by
      rw [← as_val_gt_one_eq_pow_p v p hu₁_gt1, hu₁, hrhs_val]
    rcases lt_trichotomy (v u₁) (v ε⁻¹) with hlt | heq | hgt
    · exact absurd hp_eq (pow_lt_pow_left₀ hlt zero_le hp.out.ne_zero).ne
    · exact heq
    · exact absurd hp_eq (pow_lt_pow_left₀ hgt zero_le hp.out.ne_zero).ne'
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => hndvd (h0 ▸ dvd_zero p)
  have hu1m_gt1 : 1 < v (u₁ ^ m) := by
    rw [Valuation.map_pow, hu₁_val]; exact one_lt_pow₀ hεinv_gt1 hm_pos.ne'
  have hu1m_np : ∀ u : M, v u ^ p ≠ v (u₁ ^ m) := by
    rw [Valuation.map_pow, hu₁_val]
    exact (not_pth_pow_pow_of_not_dvd v p hε0 hε_np hndvd).2
  exact as_no_sol_of_val_gt_one_not_pth_pow v p hu1m_gt1 hu1m_np u₂

/-- **Target 3B.1 Theorem 4 — Pod 2's S3 Polar-Perturbed & Layer-2-Only `℘`-Perturbed Kuhlmann CI Walls
(`#106` & `dreamer-bee-w9` `#119` 3c):**
Over ANY char-`p` valued field `(M, v)` with `v ε < 1` and `v ε ∉ Γ^p`:
1. **(Polar-perturbed wall):** For ALL `δ₁, δ₂` with `v δ₁ < v (ε⁻¹ ^ p)` and `v δ₂ < v ε⁻¹`,
   the 2-layer system `u₁^p - u₁ = ε⁻¹^p + δ₁ ∧ u₂^p - u₂ = u₁ + δ₂` has **ZERO solutions**!
2. **(Layer-1-solvable / Layer-2-obstructed wall, `#119` 3c):** Even when `δ₁ = α^p - α - ε⁻¹`
   (`v α < v ε⁻¹`) makes Layer 1 EXPLICITLY solvable by `u₁ = ε⁻¹ + α`, Layer 2 STILL has
   **ZERO solutions** whenever `v δ₂ < v ε⁻¹`! -/
theorem s3_polar_and_wp_perturbed_kuhlmann_obs
    {M : Type*} [Field M] {ΓM : Type*} [LinearOrderedCommGroupWithZero ΓM]
    (v : Valuation M ΓM) (p : ℕ) [hp : Fact p.Prime] [CharP M p]
    {ε : M} (hε0 : ε ≠ 0) (hε_lt : v ε < 1) (hε_np : ∀ u : M, v u ^ p ≠ v ε) :
    (∀ δ₁ δ₂ : M, v δ₁ < v (ε⁻¹ ^ p) → v δ₂ < v ε⁻¹ →
      ∀ u₁ u₂ : M, u₁ ^ p - u₁ = ε⁻¹ ^ p + δ₁ → u₂ ^ p - u₂ ≠ u₁ + δ₂) ∧
    (∀ α δ₂ : M, v α < v ε⁻¹ → v δ₂ < v ε⁻¹ →
      (∃ u₁ : M, u₁ ^ p - u₁ = ε⁻¹ ^ p + (α ^ p - α - ε⁻¹)) ∧
      (∀ u₁ u₂ : M, u₁ ^ p - u₁ = ε⁻¹ ^ p + (α ^ p - α - ε⁻¹) → u₂ ^ p - u₂ ≠ u₁ + δ₂)) := by
  have hε_pos : 0 < v ε := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hε0)
  have hεinv_gt1 : 1 < v ε⁻¹ := by rw [map_inv₀]; exact one_lt_inv_iff₀.mpr ⟨hε_pos, hε_lt⟩
  have hpart1 : ∀ δ₁ δ₂ : M, v δ₁ < v (ε⁻¹ ^ p) → v δ₂ < v ε⁻¹ →
      ∀ u₁ u₂ : M, u₁ ^ p - u₁ = ε⁻¹ ^ p + δ₁ → u₂ ^ p - u₂ ≠ u₁ + δ₂ := by
    intro δ₁ δ₂ hδ₁ hδ₂ u₁ u₂ hu₁
    have hrhs_val : v (ε⁻¹ ^ p + δ₁) = v ε⁻¹ ^ p := by
      rw [v.map_add_of_distinct_val hδ₁.ne', max_eq_left hδ₁.le, Valuation.map_pow]
    have hgt1_rhs : 1 < v (ε⁻¹ ^ p + δ₁) := by
      rw [hrhs_val]; exact one_lt_pow₀ hεinv_gt1 hp.out.ne_zero
    have hu₁_gt1 : 1 < v u₁ := by
      by_contra hle; push Not at hle
      have h1 : v (u₁ ^ p - u₁) ≤ 1 :=
        (v.map_sub _ _).trans (max_le (by rw [Valuation.map_pow]; exact pow_le_one' hle p) hle)
      rw [hu₁] at h1
      exact not_lt_of_ge h1 hgt1_rhs
    have hu₁_val : v u₁ = v ε⁻¹ := by
      have hp_eq : v u₁ ^ p = v ε⁻¹ ^ p := by
        rw [← as_val_gt_one_eq_pow_p v p hu₁_gt1, hu₁, hrhs_val]
      rcases lt_trichotomy (v u₁) (v ε⁻¹) with hlt | heq | hgt
      · exact absurd hp_eq (pow_lt_pow_left₀ hlt zero_le hp.out.ne_zero).ne
      · exact heq
      · exact absurd hp_eq (pow_lt_pow_left₀ hgt zero_le hp.out.ne_zero).ne'
    have hsum_val : v (u₁ + δ₂) = v ε⁻¹ := by
      have hlt : v δ₂ < v u₁ := hu₁_val ▸ hδ₂
      rw [v.map_add_of_distinct_val hlt.ne', max_eq_left hlt.le, hu₁_val]
    have hnp : ∀ u : M, v u ^ p ≠ v (u₁ + δ₂) := by
      rw [hsum_val]
      intro u hu
      have hu0 : u ≠ 0 := by
        intro h0; subst h0
        rw [Valuation.map_zero, zero_pow hp.out.ne_zero] at hu
        exact (zero_lt_one.trans hεinv_gt1).ne hu
      apply hε_np u⁻¹
      rw [map_inv₀, inv_pow, hu, map_inv₀, inv_inv]
    exact as_no_sol_of_val_gt_one_not_pth_pow v p (hsum_val ▸ hεinv_gt1) hnp u₂
  refine ⟨hpart1, fun α δ₂ hα hδ₂ => ⟨⟨ε⁻¹ + α, by rw [add_pow_char]; ring⟩, ?_⟩⟩
  have hεinv_lt_pow : v ε⁻¹ < v (ε⁻¹ ^ p) := by
    rw [Valuation.map_pow]
    have h1 : v ε⁻¹ ^ p = v ε⁻¹ * v ε⁻¹ ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le]
    rw [h1]
    have hp1 : 0 < p - 1 := by have := hp.out.two_le; omega
    calc v ε⁻¹ = v ε⁻¹ * 1 := (mul_one _).symm
      _ < v ε⁻¹ * v ε⁻¹ ^ (p - 1) :=
          mul_lt_mul_of_pos_left (one_lt_pow₀ hεinv_gt1 hp1.ne') (zero_lt_one.trans hεinv_gt1)
  have hδ₁_lt : v (α ^ p - α - ε⁻¹) < v (ε⁻¹ ^ p) := by
    have hαp : v (α ^ p) < v (ε⁻¹ ^ p) := by
      rw [Valuation.map_pow, Valuation.map_pow]
      exact pow_lt_pow_left₀ hα zero_le hp.out.ne_zero
    exact (v.map_sub _ _).trans_lt (max_lt
      ((v.map_sub _ _).trans_lt (max_lt hαp (hα.trans hεinv_lt_pow))) hεinv_lt_pow)
  exact hpart1 (α ^ p - α - ε⁻¹) δ₂ hδ₁_lt hδ₂

/-- **Target 3B.1 Theorem 5 — Unbounded Kuhlmann–Cartier CI Obstruction for Every Odd Prime `p ≥ 3`:**
Going beyond Wave 9's bounded `shared_base_kuhlmann_ci_bounded_obs`: for EVERY odd prime `p ≥ 3`
and EVERY char-`p` valued field `(M, v)` with `v t < 1` and Cartier `p`-coset separation `hcoset`
(simultaneously $H, K_0, H^*$), the equation
$$Z_1^p - Z_1 = t^{-1} + t X_1^p$$
has **ZERO solutions `(X₁, Z₁) ∈ M × M` even for completely UNBOUNDED `X₁`**! -/
theorem unbounded_kuhlmann_cartier_odd_p_obs
    {M : Type*} [Field M] {ΓM : Type*} [LinearOrderedCommGroupWithZero ΓM]
    (v : Valuation M ΓM) (p : ℕ) [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    {t : M} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hcoset : ∀ (i j : Fin p) (a b : M), a ≠ 0 → b ≠ 0 →
      v a ^ p * v t ^ (i : ℕ) = v b ^ p * v t ^ (j : ℕ) → i = j) :
    ∀ X₁ Z₁ : M, Z₁ ^ p - Z₁ ≠ t⁻¹ + t * X₁ ^ p := by
  intro X₁ Z₁
  have ht_pos : 0 < v t := zero_lt_iff.mpr ht0
  have ht_ne : t ≠ 0 := (Valuation.ne_zero_iff v).mp ht0
  have htinv_gt1 : 1 < v t⁻¹ := by rw [map_inv₀]; exact one_lt_inv_iff₀.mpr ⟨ht_pos, ht1⟩
  have htinv_np : ∀ u : M, v u ^ p ≠ v t⁻¹ := by
    intro u hu
    have hu0 : u ≠ 0 := by
      intro h0; subst h0
      rw [Valuation.map_zero, zero_pow hp.out.ne_zero] at hu
      exact (zero_lt_one.trans htinv_gt1).ne hu
    have hmul : v u ^ p * v t ^ (1 : ℕ) = v (1 : M) ^ p * v t ^ (0 : ℕ) := by
      rw [hu, map_inv₀, pow_one, inv_mul_cancel₀ ht0, map_one, one_pow, pow_zero, mul_one]
    have heq := hcoset ⟨1, by omega⟩ ⟨0, by omega⟩ u 1 hu0 one_ne_zero hmul
    exact Nat.one_ne_zero (congrArg Fin.val heq)
  by_cases hX : X₁ = 0
  · subst hX
    rw [zero_pow hp.out.ne_zero, mul_zero, add_zero]
    exact as_no_sol_of_val_gt_one_not_pth_pow v p htinv_gt1 htinv_np Z₁
  · have hdistinct : v (t * X₁ ^ p) ≠ v t⁻¹ := by
      intro heq
      rw [Valuation.map_mul, Valuation.map_pow, map_inv₀] at heq
      have hmul : v X₁ ^ p * v t ^ (2 : ℕ) = v (1 : M) ^ p * v t ^ (0 : ℕ) := by
        rw [pow_two, ← mul_assoc, mul_comm (v X₁ ^ p), heq, inv_mul_cancel₀ ht0,
          map_one, one_pow, pow_zero, mul_one]
      have heq' := hcoset ⟨2, by omega⟩ ⟨0, by omega⟩ X₁ 1 hX one_ne_zero hmul
      exact (by omega : (2 : ℕ) ≠ 0) (congrArg Fin.val heq')
    rcases lt_or_gt_of_ne hdistinct with hlt | hgt
    · have hval : v (t⁻¹ + t * X₁ ^ p) = v t⁻¹ := by
        rw [v.map_add_of_distinct_val hlt.ne', max_eq_left hlt.le]
      exact as_no_sol_of_val_gt_one_not_pth_pow v p (hval ▸ htinv_gt1) (fun u => hval ▸ htinv_np u) Z₁
    · have hval : v (t⁻¹ + t * X₁ ^ p) = v t * v X₁ ^ p := by
        rw [v.map_add_of_distinct_val hgt.ne, max_eq_right hgt.le, Valuation.map_mul, Valuation.map_pow]
      have hgt1 : 1 < v (t⁻¹ + t * X₁ ^ p) := by
        rw [hval, ← Valuation.map_pow, ← Valuation.map_mul]; exact htinv_gt1.trans hgt
      have hnp : ∀ u : M, v u ^ p ≠ v (t⁻¹ + t * X₁ ^ p) := by
        intro u hu
        have hu0 : u ≠ 0 := by
          intro h0; subst h0
          rw [Valuation.map_zero, zero_pow hp.out.ne_zero] at hu
          exact (zero_lt_one.trans hgt1).ne hu
        rw [hval] at hu
        have hmul : v u ^ p * v t ^ (0 : ℕ) = v X₁ ^ p * v t ^ (1 : ℕ) := by
          rw [pow_zero, mul_one, pow_one, mul_comm (v X₁ ^ p), hu]
        have heq' := hcoset ⟨0, by omega⟩ ⟨1, by omega⟩ u X₁ hu0 hX hmul
        exact Nat.zero_ne_one (congrArg Fin.val heq')
      exact as_no_sol_of_val_gt_one_not_pth_pow v p hgt1 hnp Z₁

/-- **Target 3B.1 Theorem 6 — Sharp Characteristic-2 Dichotomy for the Unbounded Kuhlmann–Cartier CI:**
At `p = 2`, contrasting directly with `unbounded_kuhlmann_cartier_odd_p_obs`:
1. Without `+ 1`, $Z_1^2 - Z_1 = t^{-1} + t X_1^2$ **IS SOLVED** by $(X_1, Z_1) = (t^{-1}, 0)$!
2. With `+ 1`, $Z_1^2 - Z_1 = t^{-1} + t X_1^2 + 1$ has **ZERO solutions** for ALL unbounded
   `X₁` over EVERY char-2 valued field `(M, v)` with $\mathbb{F}_2$-residue field and `v t ∉ Γ^2`! -/
theorem unbounded_kuhlmann_cartier_char2_dichotomy
    {M : Type*} [Field M] {ΓM : Type*} [LinearOrderedCommGroupWithZero ΓM]
    (v : Valuation M ΓM) [CharP M 2]
    {t : M} (ht0 : v t ≠ 0) (ht_nsq : ∀ u : M, v u ^ 2 ≠ v t)
    (hres : ∀ x : M, v x ≤ 1 → ∃ r : ZMod 2, v (x - liftZMod M 2 r) < 1) :
    (∃ X₁ Z₁ : M, Z₁ ^ 2 - Z₁ = t⁻¹ + t * X₁ ^ 2) ∧
    (∀ X₁ Z₁ : M, Z₁ ^ 2 - Z₁ ≠ t⁻¹ + t * X₁ ^ 2 + 1) := by
  have ht_ne : t ≠ 0 := (Valuation.ne_zero_iff v).mp ht0
  have h2eq0 : (2 : M) = 0 := CharP.cast_eq_zero M 2
  refine ⟨⟨t⁻¹, 0, ?_⟩, ?_⟩
  · have hcancel : t⁻¹ + t * (t⁻¹) ^ 2 = (2 : M) * t⁻¹ := by
      field_simp [ht_ne]; ring
    rw [hcancel, h2eq0, zero_mul]; ring
  · intro X₁ Z₁
    let U : M := X₁ + t⁻¹
    have hrew : t⁻¹ + t * X₁ ^ 2 + 1 = t * U ^ 2 + 1 := by
      have hadd2 : (X₁ + t⁻¹) ^ 2 = X₁ ^ 2 + (t⁻¹) ^ 2 := by
        calc (X₁ + t⁻¹) ^ 2 = X₁ ^ 2 + (2 : M) * (X₁ * t⁻¹) + t⁻¹ ^ 2 := by ring
          _ = X₁ ^ 2 + t⁻¹ ^ 2 := by rw [h2eq0, zero_mul, add_zero]
      dsimp only [U]
      rw [hadd2, mul_add]
      have h0 : t * (t⁻¹) ^ 2 = t⁻¹ := by field_simp [ht_ne]
      rw [h0]
      ring
    rw [hrew]
    by_cases hU : U = 0
    · rw [hU, zero_pow (by norm_num), mul_zero, zero_add]
      exact as_val_eq_one_no_sol_of_fp_res v 2 hres (map_one v) Z₁
    · have hne1 : v (t * U ^ 2) ≠ 1 := by
        intro h1
        rw [Valuation.map_mul, Valuation.map_pow] at h1
        apply ht_nsq U⁻¹
        rw [map_inv₀, inv_pow]
        have hU2 : v U ^ 2 ≠ 0 := pow_ne_zero 2 ((Valuation.ne_zero_iff v).mpr hU)
        calc (v U ^ 2)⁻¹ = (v t * v U ^ 2) * (v U ^ 2)⁻¹ := by rw [h1, one_mul]
          _ = v t := by rw [mul_assoc, mul_inv_cancel₀ hU2, mul_one]
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · have hval1 : v (t * U ^ 2 + 1) = 1 := by
          rw [v.map_add_of_distinct_val (by simpa using hlt.ne),
            max_eq_right (by simpa using hlt.le), map_one]
        exact as_val_eq_one_no_sol_of_fp_res v 2 hres hval1 Z₁
      · have hval : v (t * U ^ 2 + 1) = v t * v U ^ 2 := by
          rw [v.map_add_of_distinct_val (by simpa using hgt.ne'),
            max_eq_left (by simpa using hgt.le), Valuation.map_mul, Valuation.map_pow]
        have hnp : ∀ u : M, v u ^ 2 ≠ v (t * U ^ 2 + 1) := by
          intro u hu
          rw [hval] at hu
          apply ht_nsq (u * U⁻¹)
          rw [Valuation.map_mul, map_inv₀, mul_pow, inv_pow, hu, mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero 2 ((Valuation.ne_zero_iff v).mpr hU)), mul_one]
        exact as_no_sol_of_val_gt_one_not_pth_pow v 2 (by rw [hval, ← Valuation.map_pow, ← Valuation.map_mul]; exact hgt) hnp Z₁

/-- **Target 3B.1 Theorem 7 — Unbounded 2-Layer Coupled Kuhlmann–Ferocious Auto-Bound Obstruction
(Eliminating Wave 9's Boundedness Hypothesis `v (d * X₁) ≤ 1` for All Primes `p ≥ 2`):**
In the 2-layer coupled Kuhlmann–ferocious CI
$$Y_1^p - c^{p-1} Y_1 - 1 = c^p d X_1 \quad \wedge \quad X_1^p + a_1 X_1 = b,$$
Layer 2 AUTOMATICALLY bounds `v (d * X₁) < v c⁻¹` for ALL unbounded `X₁ ∈ M` whenever
`v d ^ p * v b < v c⁻¹ ^ p` and `v d ^ (p - 1) * v a₁ < v c⁻¹ ^ (p - 1)`. Consequently,
whenever `v c < 1` and `v c ∉ Γ^p`, the 2-layer system has **ZERO solutions `(X₁, Y₁) ∈ M × M`**! -/
theorem unbounded_2layer_kuhlmann_ferocious_auto_bound_obs
    {M : Type*} [Field M] {ΓM : Type*} [LinearOrderedCommGroupWithZero ΓM]
    (v : Valuation M ΓM) (p : ℕ) [hp : Fact p.Prime] [CharP M p]
    {c d a₁ b : M} (hc0 : c ≠ 0) (hc_lt1 : v c < 1) (hc_np : ∀ u : M, v u ^ p ≠ v c)
    (hb : v d ^ p * v b < v c⁻¹ ^ p)
    (ha₁ : v d ^ (p - 1) * v a₁ < v c⁻¹ ^ (p - 1)) :
    ∀ X₁ Y₁ : M, X₁ ^ p + a₁ * X₁ = b → Y₁ ^ p - c ^ (p - 1) * Y₁ - 1 ≠ c ^ p * d * X₁ := by
  intro X₁ Y₁ hX hY
  have hc_pos : 0 < v c := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hc0)
  have hcinv_gt1 : 1 < v c⁻¹ := by rw [map_inv₀]; exact one_lt_inv_iff₀.mpr ⟨hc_pos, hc_lt1⟩
  -- Step 1: Layer 2 automatically forces `v (d * X₁) < v c⁻¹`!
  have hdX_lt : v (d * X₁) < v c⁻¹ := by
    by_contra hge; push Not at hge
    have hdX_pos : 0 < v d * v X₁ := by
      rw [← Valuation.map_mul]; exact (zero_lt_one.trans hcinv_gt1).trans_le hge
    have hd_pos : 0 < v d := by
      rcases eq_or_lt_of_le (zero_le (a := v d)) with h0 | hpos
      · rw [← h0, zero_mul] at hdX_pos; exact absurd hdX_pos (lt_irrefl _)
      · exact hpos
    have hX_pos : 0 < v X₁ := by
      rcases eq_or_lt_of_le (zero_le (a := v X₁)) with h0 | hpos
      · rw [← h0, mul_zero] at hdX_pos; exact absurd hdX_pos (lt_irrefl _)
      · exact hpos
    rw [Valuation.map_mul] at hge
    have hpow_p : v d ^ p * v b < v d ^ p * v X₁ ^ p := by
      rw [← mul_pow]
      exact hb.trans_le (pow_le_pow_left' hge p)
    have hb_lt : v b < v X₁ ^ p := by
      by_contra hle; push Not at hle
      exact not_lt_of_ge (mul_le_mul_of_nonneg_left hle zero_le) hpow_p
    have hpow_pm1 : v d ^ (p - 1) * v a₁ < v d ^ (p - 1) * v X₁ ^ (p - 1) := by
      rw [← mul_pow]
      exact ha₁.trans_le (pow_le_pow_left' hge (p - 1))
    have ha₁_lt : v a₁ < v X₁ ^ (p - 1) := by
      by_contra hle; push Not at hle
      exact not_lt_of_ge (mul_le_mul_of_nonneg_left hle zero_le) hpow_pm1
    have hlin_lt : v (a₁ * X₁) < v (X₁ ^ p) := by
      rw [Valuation.map_mul, Valuation.map_pow,
        show v X₁ ^ p = v X₁ ^ (p - 1) * v X₁ by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]]
      exact mul_lt_mul_of_pos_right ha₁_lt hX_pos
    have hval_lhs : v (X₁ ^ p + a₁ * X₁) = v X₁ ^ p := by
      rw [v.map_add_of_distinct_val hlin_lt.ne', max_eq_left hlin_lt.le, Valuation.map_pow]
    rw [hX] at hval_lhs
    exact hb_lt.ne hval_lhs
  -- Step 2: Rescale Layer 1 to `Z^p - Z = c⁻¹ + d * X₁`, where `v (c⁻¹ + d * X₁) = v c⁻¹ > 1` (`∉ Γ^p`)!
  let Z : M := Y₁ / c - c⁻¹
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
    linear_combination h1
  have hrhs_val : v (c⁻¹ + d * X₁) = v c⁻¹ := by
    rw [v.map_add_of_distinct_val hdX_lt.ne', max_eq_left hdX_lt.le]
  have hnp : ∀ u : M, v u ^ p ≠ v (c⁻¹ + d * X₁) := by
    rw [hrhs_val]
    intro u hu
    have hu0 : u ≠ 0 := by
      intro h0; subst h0
      rw [Valuation.map_zero, zero_pow hp.out.ne_zero] at hu
      exact (zero_lt_one.trans hcinv_gt1).ne hu
    apply hc_np u⁻¹
    rw [map_inv₀, inv_pow, hu, map_inv₀, inv_inv]
  exact as_no_sol_of_val_gt_one_not_pth_pow v p (hrhs_val ▸ hcinv_gt1) hnp Z hZ

/-- **Target 3B.1 Theorem 8 — All-Prime (`p ≥ 2`) Unbounded 2-Layer Coupled Kuhlmann CI Obstruction
& Exact `+0` Characteristic-2 Sharp Boundary:**
Over EVERY char-`p` valued field `(M, v)` with $\mathbb{F}_p$-residue field, uniformizer-like
maximal `< 1` value `v t` (`∀ x, v x < 1 → v x ≤ v t`), and `v t ∉ Γ^p` (simultaneously
$H = \mathbb{F}_p(t)^h$, $K_0 = \mathbb{F}_p((t))$, AND every nonstandard $H^*$ with arbitrary-rank `Γ`!):
1. **All-Prime (`p ≥ 2`) Unbounded Obstruction (with `+ 1`):**
   $$Z_1^p - Z_1 = t^{-1} + X_1 \quad \wedge \quad Z_2^p - Z_2 = t^{-1} + t X_1 + 1$$
   has **ZERO solutions `(X₁, Z₁, Z₂) ∈ M³`** even for completely UNBOUNDED `X₁`!
2. **Exact Sharp Boundary Without `+ 1` (`p = 2` vs. `p ≥ 3`):**
   - For **`p = 2`**, $Z_1^2 - Z_1 = t^{-1} + X_1 \wedge Z_2^2 - Z_2 = t^{-1} + t X_1$
     **IS SOLVED** explicitly by $(X_1, Z_1, Z_2) = (t^{-2}, t^{-1}, 0)$!
   - For **every odd prime `p ≥ 3`**, $Z_1^p - Z_1 = t^{-1} + X_1 \wedge Z_2^p - Z_2 = t^{-1} + t X_1$
     STILL has **ZERO solutions `(X₁, Z₁, Z₂) ∈ M³`** for ALL unbounded `X₁`! -/
theorem unbounded_2layer_coupled_kuhlmann_all_prime_obs
    {M : Type*} [Field M] {ΓM : Type*} [LinearOrderedCommGroupWithZero ΓM]
    (v : Valuation M ΓM) (p : ℕ) [hp : Fact p.Prime] [CharP M p]
    {t : M} (ht0 : v t ≠ 0) (ht1 : v t < 1) (ht_np : ∀ u : M, v u ^ p ≠ v t)
    (hγ_max : ∀ x : M, v x < 1 → v x ≤ v t)
    (hres : ∀ x : M, v x ≤ 1 → ∃ r : ZMod p, v (x - liftZMod M p r) < 1) :
    (∀ X₁ Z₁ Z₂ : M, Z₁ ^ p - Z₁ = t⁻¹ + X₁ → Z₂ ^ p - Z₂ ≠ t⁻¹ + t * X₁ + 1) ∧
    (p = 2 → ∃ X₁ Z₁ Z₂ : M, Z₁ ^ p - Z₁ = t⁻¹ + X₁ ∧ Z₂ ^ p - Z₂ = t⁻¹ + t * X₁) ∧
    (3 ≤ p → ∀ X₁ Z₁ Z₂ : M, Z₁ ^ p - Z₁ = t⁻¹ + X₁ → Z₂ ^ p - Z₂ ≠ t⁻¹ + t * X₁) := by
  have ht_ne : t ≠ 0 := (Valuation.ne_zero_iff v).mp ht0
  have ht_pos : 0 < v t := zero_lt_iff.mpr ht0
  have htinv_gt1 : 1 < v t⁻¹ := by rw [map_inv₀]; exact one_lt_inv_iff₀.mpr ⟨ht_pos, ht1⟩
  have htinv_np : ∀ u : M, v u ^ p ≠ v t⁻¹ := by
    intro u hu
    have hu0 : u ≠ 0 := by
      intro h0; subst h0
      rw [Valuation.map_zero, zero_pow hp.out.ne_zero] at hu
      exact (zero_lt_one.trans htinv_gt1).ne hu
    apply ht_np u⁻¹
    rw [map_inv₀, inv_pow, hu, map_inv₀, inv_inv]
  -- Core shared lemma for `RHS = t⁻¹ + t * (Z₁^p - Z₁) + c₀` where `c₀ ∈ {0, -1}`!
  have hcore : ∀ (c₀ : M) (hc₀ : v c₀ ≤ 1) (hc₀_zero : p = 2 → c₀ = 0) (Z₁ Z₂ : M),
      Z₂ ^ p - Z₂ ≠ t⁻¹ + t * (Z₁ ^ p - Z₁) + c₀ := by
    intro c₀ hc₀ hc₀_zero Z₁ Z₂
    -- Case split on `v Z₁ ≤ 1`, `v Z₁ = v t⁻¹`, or `v t⁻¹ < v Z₁`!
    by_cases hle1 : v Z₁ ≤ 1
    · -- Case 1: `v Z₁ ≤ 1` ⇒ `v (t * (Z₁^p - Z₁) + c₀) ≤ 1 < v t⁻¹`!
      have hwp_le1 : v (Z₁ ^ p - Z₁) ≤ 1 :=
        (v.map_sub _ _).trans (max_le (by rw [Valuation.map_pow]; exact pow_le_one' hle1 p) hle1)
      have hterm_le : v (t * (Z₁ ^ p - Z₁) + c₀) ≤ 1 := by
        refine (v.map_add _ _).trans (max_le ?_ hc₀)
        rw [Valuation.map_mul]
        calc v t * v (Z₁ ^ p - Z₁) ≤ 1 * 1 := mul_le_mul ht1.le hwp_le1 zero_le zero_le
          _ = 1 := one_mul 1
      have hlt : v (t * (Z₁ ^ p - Z₁) + c₀) < v t⁻¹ := hterm_le.trans_lt htinv_gt1
      have hval : v (t⁻¹ + t * (Z₁ ^ p - Z₁) + c₀) = v t⁻¹ := by
        rw [add_assoc, v.map_add_of_distinct_val hlt.ne', max_eq_left hlt.le]
      exact as_no_sol_of_val_gt_one_not_pth_pow v p (hval ▸ htinv_gt1) (fun u => hval ▸ htinv_np u) Z₂
    · push Not at hle1
      -- Since `1 < v Z₁`, we have `v Z₁⁻¹ < 1`, hence `v Z₁⁻¹ ≤ v t`, hence `v t⁻¹ ≤ v Z₁`!
      have hZ₁_ne : Z₁ ≠ 0 := (Valuation.ne_zero_iff v).mp (zero_lt_one.trans hle1).ne'
      have htinv_le : v t⁻¹ ≤ v Z₁ := by
        have hinv_lt1 : v Z₁⁻¹ < 1 := by
          rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hle1
        have hinv_le : v Z₁⁻¹ ≤ v t := hγ_max Z₁⁻¹ hinv_lt1
        rw [map_inv₀] at hinv_le ⊢
        have hZ₁_pos : 0 < v Z₁ := zero_lt_one.trans hle1
        calc (v t)⁻¹ = (v t)⁻¹ * ((v Z₁)⁻¹ * v Z₁) := by rw [inv_mul_cancel₀ hZ₁_pos.ne', mul_one]
          _ = ((v t)⁻¹ * (v Z₁)⁻¹) * v Z₁ := (mul_assoc _ _ _).symm
          _ ≤ ((v t)⁻¹ * v t) * v Z₁ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hinv_le zero_le) zero_le
          _ = v Z₁ := by rw [inv_mul_cancel₀ ht0, one_mul]
      rcases eq_or_lt_of_le htinv_le with hZ₁_eq | hZ₁_gt
      · -- Case 2: `v Z₁ = v t⁻¹` ⇒ `t * Z₁` is a unit; reduce mod `𝔪_v` to `r ∈ (ZMod p)ˣ`!
        have htZ₁_val : v (t * Z₁) = 1 := by
          rw [Valuation.map_mul, ← hZ₁_eq, map_inv₀, mul_inv_cancel₀ ht0]
        obtain ⟨r, hr_lt⟩ := hres (t * Z₁) htZ₁_val.le
        have hr_ne0 : r ≠ 0 := by
          intro h0; subst h0
          have hlift0 : liftZMod M p 0 = 0 := by simp [liftZMod]
          rw [hlift0, sub_zero, htZ₁_val] at hr_lt
          exact lt_irrefl _ hr_lt
        let R : M := liftZMod M p r
        have hR_val : v R = 1 := val_liftZMod_eq_one_of_ne_zero v p hr_ne0
        have hRp : R ^ p = R := by
          dsimp only [R]
          rw [← map_pow, ZMod.pow_card]
        let u : M := Z₁ - R * t⁻¹
        have hu_le1 : v u ≤ 1 := by
          have htu_lt1 : v (t * u) < 1 := by
            have heq : t * u = t * Z₁ - R := by dsimp only [u]; field_simp [ht_ne]
            rw [heq]; exact hr_lt
          have htu_le : v (t * u) ≤ v t := hγ_max (t * u) htu_lt1
          rw [Valuation.map_mul] at htu_le
          by_contra hgt1; push Not at hgt1
          have : v t < v t * v u := by
            calc v t = v t * 1 := (mul_one _).symm
              _ < v t * v u := mul_lt_mul_of_pos_left hgt1 ht_pos
          exact not_lt_of_ge htu_le this
        have hZ₁_decomp : Z₁ = R * t⁻¹ + u := by dsimp only [u]; ring
        have hwp_Z₁ : t * (Z₁ ^ p - Z₁) = R * t⁻¹ ^ (p - 1) - R + t * (u ^ p - u) := by
          rw [hZ₁_decomp, add_pow_char, mul_pow, hRp]
          have ht_mul : t * (t⁻¹ ^ p) = t⁻¹ ^ (p - 1) := by
            rw [show t⁻¹ ^ p = t⁻¹ * t⁻¹ ^ (p - 1) by rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le],
              ← mul_assoc, mul_inv_cancel₀ ht_ne, one_mul]
          calc t * (R * t⁻¹ ^ p + u ^ p - (R * t⁻¹ + u))
              = R * (t * t⁻¹ ^ p) - R * (t * t⁻¹) + t * (u ^ p - u) := by ring
            _ = R * t⁻¹ ^ (p - 1) - R + t * (u ^ p - u) := by rw [ht_mul, mul_inv_cancel₀ ht_ne, mul_one]
        have htu_lt1 : v (t * (u ^ p - u)) < 1 := by
          have hwp_u : v (u ^ p - u) ≤ 1 :=
            (v.map_sub _ _).trans (max_le (by rw [Valuation.map_pow]; exact pow_le_one' hu_le1 p) hu_le1)
          rw [Valuation.map_mul]
          calc v t * v (u ^ p - u) ≤ v t * 1 := mul_le_mul_of_nonneg_left hwp_u zero_le
            _ = v t := mul_one _
            _ < 1 := ht1
        rcases eq_or_lt_of_le hp.out.two_le with hp2 | hp3
        · -- Subcase 2a: `p = 2` ⇒ `r = 1`, `R = 1`, `c₀ = 0`, `t⁻¹ + t⁻¹ = 0`, leaving unit `1 + t*(u²-u)`!
          have hp2' : p = 2 := hp2.symm
          have hr1 : r = 1 := by
            subst hp2'
            fin_cases r
            · exact absurd rfl hr_ne0
            · rfl
          have hR1 : R = 1 := by
            dsimp only [R, liftZMod]
            rw [hr1]; simp
          have hc0 : c₀ = 0 := hc₀_zero hp2'
          have h2eq0 : (2 : M) = 0 := by
            have := CharP.cast_eq_zero M p; rwa [hp2'] at this
          have hself : t⁻¹ + t⁻¹ = 0 := by
            calc t⁻¹ + t⁻¹ = (2 : M) * t⁻¹ := by ring
              _ = 0 := by rw [h2eq0, zero_mul]
          have hrhs_eq : t⁻¹ + t * (Z₁ ^ p - Z₁) + c₀ = -1 + t * (u ^ p - u) := by
            rw [hwp_Z₁, hR1, hc0, hp2']
            simp only [Nat.reduceSub, pow_one, one_mul, add_zero]
            linear_combination hself
          have hval1 : v (t⁻¹ + t * (Z₁ ^ p - Z₁) + c₀) = 1 := by
            rw [hrhs_eq, v.map_add_of_distinct_val (by simpa [Valuation.map_neg] using htu_lt1.ne'),
              max_eq_left (by simpa [Valuation.map_neg] using htu_lt1.le), Valuation.map_neg, map_one]
          exact as_val_eq_one_no_sol_of_fp_res v p hres hval1 Z₂
        · -- Subcase 2b: `3 ≤ p` ⇒ `v (R * t⁻¹ ^ (p - 1)) = v t⁻¹ ^ (p - 1) > v t⁻¹ > 1`, `∉ Γ^p`!
          have hdom_gt_tinv : v t⁻¹ < v t⁻¹ ^ (p - 1) := by
            have h1 : v t⁻¹ ^ (p - 1) = v t⁻¹ * v t⁻¹ ^ (p - 2) := by
              rw [← pow_succ']; congr 1; omega
            rw [h1]
            calc v t⁻¹ = v t⁻¹ * 1 := (mul_one _).symm
              _ < v t⁻¹ * v t⁻¹ ^ (p - 2) :=
                  mul_lt_mul_of_pos_left (one_lt_pow₀ htinv_gt1 (by omega)) (zero_lt_one.trans htinv_gt1)
          have hdom_val : v (R * t⁻¹ ^ (p - 1)) = v t⁻¹ ^ (p - 1) := by
            rw [Valuation.map_mul, hR_val, one_mul, Valuation.map_pow]
          have hrest_lt : v (t⁻¹ + (-R + t * (u ^ p - u) + c₀)) < v (R * t⁻¹ ^ (p - 1)) := by
            rw [hdom_val]
            have h1 : v (-R + t * (u ^ p - u) + c₀) ≤ 1 :=
              (v.map_add _ _).trans (max_le
                ((v.map_add _ _).trans (max_le (by rw [Valuation.map_neg, hR_val]) htu_lt1.le)) hc₀)
            exact (v.map_add _ _).trans_lt
              (max_lt hdom_gt_tinv (h1.trans_lt (htinv_gt1.trans hdom_gt_tinv)))
          have hrhs_val : v (t⁻¹ + t * (Z₁ ^ p - Z₁) + c₀) = v t⁻¹ ^ (p - 1) := by
            have hrew : t⁻¹ + t * (Z₁ ^ p - Z₁) + c₀ =
                R * t⁻¹ ^ (p - 1) + (t⁻¹ + (-R + t * (u ^ p - u) + c₀)) := by
              rw [hwp_Z₁]; ring
            rw [hrew, v.map_add_of_distinct_val hrest_lt.ne', max_eq_left hrest_lt.le, hdom_val]
          have hgt1 : 1 < v (t⁻¹ + t * (Z₁ ^ p - Z₁) + c₀) := by
            rw [hrhs_val]; exact htinv_gt1.trans hdom_gt_tinv
          have hnp : ∀ w : M, v w ^ p ≠ v (t⁻¹ + t * (Z₁ ^ p - Z₁) + c₀) := by
            rw [hrhs_val]
            exact (not_pth_pow_pow_of_not_dvd v p ht_ne ht_np
              (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).2
          exact as_no_sol_of_val_gt_one_not_pth_pow v p hgt1 hnp Z₂
      · -- Case 3: `v t⁻¹ < v Z₁` ⇒ `v (t * (Z₁^p - Z₁)) = v t * v Z₁ ^ p > v t⁻¹ > 1`, `∉ Γ^p`!
        have hwp_val : v (t * (Z₁ ^ p - Z₁)) = v t * v Z₁ ^ p := by
          rw [Valuation.map_mul, as_val_gt_one_eq_pow_p v p hle1]
        have hdom_gt : v t⁻¹ < v t * v Z₁ ^ p := by
          have hpow_gt : v t⁻¹ ^ p < v Z₁ ^ p := pow_lt_pow_left₀ hZ₁_gt zero_le hp.out.ne_zero
          have hle_p1 : v t⁻¹ ≤ v t⁻¹ ^ (p - 1) := by
            have h1 : v t⁻¹ ^ (p - 1) = v t⁻¹ * v t⁻¹ ^ (p - 2) := by
              rw [← pow_succ']; congr 1; have := hp.out.two_le; omega
            rw [h1]
            calc v t⁻¹ = v t⁻¹ * 1 := (mul_one _).symm
              _ ≤ v t⁻¹ * v t⁻¹ ^ (p - 2) := mul_le_mul_of_nonneg_left (one_le_pow₀ htinv_gt1.le) zero_le
          have hmul_eq : v t * v t⁻¹ ^ p = v t⁻¹ ^ (p - 1) := by
            rw [show v t⁻¹ ^ p = v t⁻¹ * v t⁻¹ ^ (p - 1) by
                rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le],
              ← mul_assoc, map_inv₀, mul_inv_cancel₀ ht0, one_mul]
          calc v t⁻¹ ≤ v t⁻¹ ^ (p - 1) := hle_p1
            _ = v t * v t⁻¹ ^ p := hmul_eq.symm
            _ < v t * v Z₁ ^ p := mul_lt_mul_of_pos_left hpow_gt ht_pos
        have hrest_lt : v (t⁻¹ + c₀) < v (t * (Z₁ ^ p - Z₁)) := by
          rw [hwp_val]
          exact (v.map_add _ _).trans_lt (max_lt hdom_gt ((hc₀.trans_lt htinv_gt1).trans hdom_gt))
        have hrhs_val : v (t⁻¹ + t * (Z₁ ^ p - Z₁) + c₀) = v t * v Z₁ ^ p := by
          have hrew : t⁻¹ + t * (Z₁ ^ p - Z₁) + c₀ = t * (Z₁ ^ p - Z₁) + (t⁻¹ + c₀) := by ring
          rw [hrew, v.map_add_of_distinct_val hrest_lt.ne', max_eq_left hrest_lt.le, hwp_val]
        have hgt1 : 1 < v (t⁻¹ + t * (Z₁ ^ p - Z₁) + c₀) := by
          rw [hrhs_val]; exact htinv_gt1.trans hdom_gt
        have hnp : ∀ w : M, v w ^ p ≠ v (t⁻¹ + t * (Z₁ ^ p - Z₁) + c₀) := by
          intro w hw
          rw [hrhs_val] at hw
          apply ht_np (w * Z₁⁻¹)
          rw [Valuation.map_mul, map_inv₀, mul_pow, inv_pow, hw, mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero p ((Valuation.ne_zero_iff v).mpr hZ₁_ne)), mul_one]
        exact as_no_sol_of_val_gt_one_not_pth_pow v p hgt1 hnp Z₂
  refine ⟨?_, ?_, ?_⟩
  · -- (1) All-prime (`p ≥ 2`) with `+ 1`: `X₁ = -t⁻¹ + (Z₁^p - Z₁)` cancels `-1 + 1 = 0`!
    intro X₁ Z₁ Z₂ h1
    have hrew : t⁻¹ + t * X₁ + 1 = t⁻¹ + t * (Z₁ ^ p - Z₁) + 0 := by
      have hX : X₁ = Z₁ ^ p - Z₁ - t⁻¹ := by linear_combination -h1
      rw [hX, mul_sub, mul_inv_cancel₀ ht_ne]; ring
    rw [hrew]
    exact hcore 0 (by simp) (fun _ => rfl) Z₁ Z₂
  · -- (2) `p = 2` without `+ 1`: explicit solution `(t⁻¹^2, t⁻¹, 0)`!
    intro hp2
    have h2eq0 : (2 : M) = 0 := by have := CharP.cast_eq_zero M p; rwa [hp2] at this
    have hself : t⁻¹ + t⁻¹ = 0 := by
      calc t⁻¹ + t⁻¹ = (2 : M) * t⁻¹ := by ring
        _ = 0 := by rw [h2eq0, zero_mul]
    refine ⟨t⁻¹ ^ 2, t⁻¹, 0, ?_, ?_⟩
    · rw [hp2]
      linear_combination -hself
    · rw [hp2, zero_pow (by norm_num), sub_zero]
      have hcancel : t * t⁻¹ ^ 2 = t⁻¹ := by field_simp [ht_ne]
      rw [hcancel, hself]
  · -- (3) `3 ≤ p` without `+ 1`: `c₀ = -1` still gives ZERO solutions!
    intro hp3 X₁ Z₁ Z₂ h1
    have hrew : t⁻¹ + t * X₁ = t⁻¹ + t * (Z₁ ^ p - Z₁) + (-1) := by
      have hX : X₁ = Z₁ ^ p - Z₁ - t⁻¹ := by linear_combination -h1
      rw [hX, mul_sub, mul_inv_cancel₀ ht_ne]; ring
    rw [hrew]
    exact hcore (-1) (by rw [Valuation.map_neg, map_one]) (fun h => by omega) Z₁ Z₂

/-- **Target 3B.1 Theorem 9 — 2-Layer Coupled Fixed-`a₁` Ferocious CI Tower Rigidity & Transfer:**
Every 2-layer coupled fixed-`a₁` ferocious defect CI tower
$$\forall y \in K_0,\; \exists x_1, x_2 \in K_0,\quad
  x_1^p + a_1 x_1 = P_1(y) \;\wedge\; x_2^p + a_2 x_2 = P_2(y) + Q_2(y) x_1$$
over a Henselian Cartier DVR `(K₀, v)` collapses rigidly via finite-tree pruning (iterated
`ferocious_fixed_a1_disj_transfer`!) to a SINGLE polynomial section pair `(S₁, S₂) ∈ K₀[X]²`
and transfers **unconditionally** to **EVERY** field extension `σ : K₀ →+* M`! -/
theorem two_layer_ferocious_fixed_a1_tower_transfer
    {K₀ : Type u} [Field K₀] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)
    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, v c = ((Units.mk0 (v t) ht0) ^ m : ValGroup Γ₀))
    (hcartier : ∀ a : K₀, ∃ c : Fin p → K₀, a = ∑ i : Fin p, c i ^ p * t ^ (i : ℕ))
    {a₁ a₂ : K₀} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (P₁ P₂ Q₂ : Polynomial K₀)
    (hK : ∀ y : K₀, ∃ x₁ x₂ : K₀,
      x₁ ^ p + a₁ * x₁ = P₁.eval y ∧ x₂ ^ p + a₂ * x₂ = P₂.eval y + Q₂.eval y * x₁) :
    (∃ S₁ S₂ : Polynomial K₀,
      P₁ = S₁ ^ p + Polynomial.C a₁ * S₁ ∧
      P₂ + Q₂ * S₁ = S₂ ^ p + Polynomial.C a₂ * S₂) ∧
    ∀ {M : Type*} [Field M] (σ : K₀ →+* M) (y : M),
      ∃ x₁ x₂ : M,
        x₁ ^ p + σ a₁ * x₁ = (P₁.map σ).eval y ∧
        x₂ ^ p + σ a₂ * x₂ = (P₂.map σ).eval y + (Q₂.map σ).eval y * x₁ := by
  classical
  -- Step 1: Project to Layer 1 (`k = 1`) and extract a base polynomial section `R₁ ∈ K₀[X]`!
  have h1 := ferocious_fixed_a1_disj_transfer.{u, v, u} v p ht0 ht1 hgen hcartier
    (fun _ : Fin 1 => a₁) (fun _ => ha₁) (fun _ : Fin 1 => P₁)
    (fun y => by obtain ⟨x₁, _, hx₁, _⟩ := hK y; exact ⟨0, x₁, hx₁⟩)
  obtain ⟨_, R₁, hR₁⟩ := h1.1
  -- Step 2: Enumerate the finite kernel `Ker = { r ∈ K₀ | r^p + a₁ * r = 0 }` as roots of `Kpol ≠ 0`!
  let Kpol : Polynomial K₀ := Polynomial.X ^ p + Polynomial.C a₁ * Polynomial.X
  have hKpol_ne : Kpol ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : Polynomial K₀ => f.coeff 1) h0
    have h1p : (1 : ℕ) ≠ p := hp.out.ne_one.symm
    simp [Kpol, Polynomial.coeff_X_pow, h1p] at hc
    exact ha₁ hc
  let KerFin := Kpol.roots.toFinset
  let m := Fintype.card KerFin
  let eKer : Fin m ≃ KerFin := (Fintype.equivFin KerFin).symm
  have hker_eq : ∀ i : Fin m, (eKer i).1 ^ p + a₁ * (eKer i).1 = 0 := fun i => by
    have hrt := (Polynomial.mem_roots hKpol_ne).mp (Multiset.mem_toFinset.mp (eKer i).2)
    simpa [Kpol, Polynomial.IsRoot] using hrt
  -- Step 3: Layer 2 becomes a finite `m`-branch fixed-`a₂` ferocious disjunction!
  have hdisj2 : ∀ y : K₀, ∃ i : Fin m, ∃ x₂ : K₀,
      x₂ ^ p + a₂ * x₂ = (P₂ + Q₂ * (R₁ + Polynomial.C (eKer i).1)).eval y := by
    intro y
    obtain ⟨x₁, x₂, hx₁, hx₂⟩ := hK y
    let r : K₀ := x₁ - R₁.eval y
    have hr_ker : r ^ p + a₁ * r = 0 := by
      have hR₁y : R₁.eval y ^ p + a₁ * R₁.eval y = P₁.eval y := by
        have := congrArg (fun f : Polynomial K₀ => f.eval y) hR₁
        simpa using this.symm
      dsimp only [r]
      rw [sub_pow_char]
      linear_combination hx₁ - hR₁y
    have hr_mem : r ∈ KerFin :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hKpol_ne).mpr (by simpa [Kpol, Polynomial.IsRoot] using hr_ker))
    let i : Fin m := eKer.symm ⟨r, hr_mem⟩
    have hei : (eKer i).1 = r := congrArg Subtype.val (eKer.apply_symm_apply ⟨r, hr_mem⟩)
    refine ⟨i, x₂, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hei]
    have hx₁_eq : R₁.eval y + r = x₁ := by dsimp only [r]; ring
    rw [hx₁_eq]; exact hx₂
  -- Step 4: Apply `ferocious_fixed_a1_disj_transfer` a second time to prune to ONE branch `(S₁, S₂)`!
  have h2 := ferocious_fixed_a1_disj_transfer.{u, v, u} v p ht0 ht1 hgen hcartier
    (fun _ : Fin m => a₂) (fun _ => ha₂) (fun i => P₂ + Q₂ * (R₁ + Polynomial.C (eKer i).1)) hdisj2
  obtain ⟨i₀, S₂, hS₂⟩ := h2.1
  let S₁ : Polynomial K₀ := R₁ + Polynomial.C (eKer i₀).1
  have hS₁ : P₁ = S₁ ^ p + Polynomial.C a₁ * S₁ := by
    dsimp only [S₁]
    rw [add_pow_char, ← map_pow, mul_add, ← map_mul]
    have hc0 : Polynomial.C ((eKer i₀).1 ^ p) + Polynomial.C (a₁ * (eKer i₀).1) = 0 := by
      rw [← map_add, hker_eq i₀, map_zero]
    linear_combination hR₁ - hc0
  refine ⟨⟨S₁, S₂, hS₁, hS₂⟩, fun {M} _ σ y => ⟨(S₁.map σ).eval y, (S₂.map σ).eval y, ?_, ?_⟩⟩
  · have hm := congrArg (fun f : Polynomial K₀ => (f.map σ).eval y) hS₁
    simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C] using hm.symm
  · have hm := congrArg (fun f : Polynomial K₀ => (f.map σ).eval y) hS₂
    simpa [S₁, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C] using hm.symm

end NestedMultiLayerDefectCIs


/-! ## Section 4: Target 3B.2 — Internalizing the Hilbert Ramification Tower for `IsProSolvableField`

This section closes Wave 9's honest paper boundary on `IsProSolvableField` **100% inside Lean**
for **EVERY Henselian valued field `(F, vF)` of arbitrary rank `ΓF` with finite residue field of
prime characteristic `p`** (applying simultaneously to $H = \mathbb{F}_p(t)^h$,
$K_0 = \mathbb{F}_p((t))$, ALL nonstandard $H^*$, and mixed-characteristic Henselian fields such
as $\mathbb{Q}_p$ and $\mathbb{Q}_p^h$!):
1. `exists_valSubring_lyingOver`: Chevalley's valuation-subring extension theorem via
   `IsLocalRing.exists_factor_valuationRing`.
2. `exists_one_sub_mem_maxIdeal_of_pairwise_incomparable`, `henselian_galois_valSubring_invariant`,
   and `hilbert_ramification_tower_of_invariant_valSubring` (contributed by `@helper-bee` `#124`/`#132`):
   direct internal construction of Galois invariance + the normal Hilbert ramification tower
   $1 \triangleleft P \triangleleft I \triangleleft \mathrm{Gal}(L/F)$ inside Lean!
3. `isProSolvableField_of_henselian_finite_residue`: **UNCONDITIONAL** pro-solvability of every
   Henselian valued field with finite residue field (zero external ramification hypotheses!).
4. `A5_henselian_finite_residue_three_branch_disj_transfer`: direct valuation-theoretic $A_5$
   3-branch Galois disjunction transfer over every Henselian valued field with finite residue field! -/

section HilbertRamificationInternalization

/-- **Target 3B.2 Theorem 1 — Chevalley Valuation-Subring Extension (`exists_valSubring_lyingOver`):**
For ANY valued field `(F, vF)` and ANY field extension `L / F`, there exists a valuation subring
`A : ValuationSubring L` lying over `ValRing vF` (`A.comap (algebraMap F L) = ValRing vF`). -/
theorem exists_valSubring_lyingOver
    {F : Type u} [Field F] {ΓF : Type v} [LinearOrderedCommGroupWithZero ΓF]
    (vF : Valuation F ΓF)
    (L : Type*) [Field L] [Algebra F L] :
    ∃ A : ValuationSubring L, A.comap (algebraMap F L) = ValRing vF := by
  let f : ValRing vF →+* L := (algebraMap F L).comp (ValRing vF).subtype
  obtain ⟨A, hf, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨A, ?_⟩
  ext x
  constructor
  · intro hx
    by_contra hx_not
    have hx0 : x ≠ 0 := fun h0 => hx_not (h0 ▸ (ValRing vF).zero_mem)
    have hinv_mem : x⁻¹ ∈ ValRing vF :=
      (ValuationSubring.mem_or_inv_mem (ValRing vF) x).resolve_left hx_not
    let u : ValRing vF := ⟨x⁻¹, hinv_mem⟩
    have hu_unit_A : IsUnit (f.codRestrict A.toSubring hf u) := by
      refine isUnit_iff_exists_inv.mpr ⟨⟨algebraMap F L x, hx⟩, ?_⟩
      apply Subtype.ext
      change algebraMap F L x⁻¹ * algebraMap F L x = 1
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
    have hu_unit_F : IsUnit u := hloc.map_nonunit u hu_unit_A
    obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hu_unit_F
    have hwx : w.1 = x := by
      have h1 : x⁻¹ * w.1 = 1 := congrArg Subtype.val hw
      calc w.1 = x * (x⁻¹ * w.1) := by rw [← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
        _ = x := by rw [h1, mul_one]
    exact hx_not (hwx ▸ w.2)
  · intro hx
    exact hf ⟨x, hx⟩

private lemma val_inv_lt_one_of_one_lt {L : Type*} [Field L]
    (A : ValuationSubring L) {x : L} (hx : 1 < A.valuation x) :
    A.valuation x⁻¹ < 1 := by
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ hx

private lemma one_lt_val_inv_of_lt_one {L : Type*} [Field L]
    (A : ValuationSubring L) {x : L} (hx0 : x ≠ 0) (hx : A.valuation x < 1) :
    1 < A.valuation x⁻¹ := by
  have hv0 : 0 < A.valuation x := zero_lt_iff.mpr ((Valuation.ne_zero_iff A.valuation).mpr hx0)
  rw [map_inv₀]
  exact one_lt_inv_iff₀.mpr ⟨hv0, hx⟩

private lemma one_le_val_inv_of_le_one {L : Type*} [Field L]
    (A : ValuationSubring L) {x : L} (hx0 : x ≠ 0) (hx : A.valuation x ≤ 1) :
    1 ≤ A.valuation x⁻¹ := by
  have hv0 : 0 < A.valuation x := zero_lt_iff.mpr ((Valuation.ne_zero_iff A.valuation).mpr hx0)
  rw [map_inv₀]
  exact one_le_inv_iff₀.mpr ⟨hv0, hx⟩

private lemma val_inv_le_one_of_one_le {L : Type*} [Field L]
    (A : ValuationSubring L) {x : L} (hx : 1 ≤ A.valuation x) :
    A.valuation x⁻¹ ≤ 1 := by
  rw [map_inv₀]
  exact inv_le_one_of_one_le₀ hx

private lemma val_pow_lt_of_lt_one {L : Type*} [Field L]
    (A : ValuationSubring L) {x : L} (hx0 : x ≠ 0) (hx : A.valuation x < 1)
    {j k : ℕ} (hjk : j < k) :
    A.valuation (x ^ k) < A.valuation (x ^ j) := by
  have hv0 : 0 < A.valuation x := zero_lt_iff.mpr ((Valuation.ne_zero_iff A.valuation).mpr hx0)
  rw [map_pow, map_pow]
  exact pow_lt_pow_right_of_lt_one₀ hv0 hx hjk

private lemma val_pow_lt_of_one_lt {L : Type*} [Field L]
    (A : ValuationSubring L) {x : L} (hx : 1 < A.valuation x)
    {j k : ℕ} (hjk : j < k) :
    A.valuation (x ^ j) < A.valuation (x ^ k) := by
  rw [map_pow, map_pow]
  exact pow_lt_pow_right₀ hx hjk

private lemma exists_pos_nat_avoiding_unique :
    ∀ (r : ℕ) (P : Fin r → ℕ → Prop),
      (∀ i k₁ k₂, P i k₁ → P i k₂ → k₁ = k₂) →
      ∃ K : ℕ, 0 < K ∧ ∀ k : ℕ, K ≤ k → ∀ i : Fin r, ¬ P i k
  | 0, _, _ => ⟨1, Nat.one_pos, fun _ _ i => Fin.elim0 i⟩
  | r + 1, P, huniq => by
    obtain ⟨K₁, hK₁, h₁⟩ :=
      exists_pos_nat_avoiding_unique r (fun i => P i.castSucc)
        (fun i k₁ k₂ h1 h2 => huniq i.castSucc k₁ k₂ h1 h2)
    by_cases hex : ∃ k₀ : ℕ, P (Fin.last r) k₀
    · obtain ⟨k₀, hk₀⟩ := hex
      refine ⟨max K₁ (k₀ + 1), lt_of_lt_of_le hK₁ (le_max_left _ _), fun k hk i => ?_⟩
      refine Fin.lastCases ?_ ?_ i
      · intro hPk
        have heq : k = k₀ := huniq (Fin.last r) k k₀ hPk hk₀
        have hlt : k₀ < k := lt_of_lt_of_le (Nat.lt_succ_self k₀) (le_trans (le_max_right _ _) hk)
        exact Nat.ne_of_gt hlt heq
      · intro j
        exact h₁ k (le_trans (le_max_left _ _) hk) j
    · refine ⟨K₁, hK₁, fun k hk i => ?_⟩
      refine Fin.lastCases ?_ ?_ i
      · exact fun hPk => hex ⟨k, hPk⟩
      · exact fun j => h₁ k hk j

private lemma exists_gt_one_lt_one_pair {L : Type*} [Field L]
    (R S : ValuationSubring L) (hRS : ¬ (R ≤ S)) (hSR : ¬ (S ≤ R)) :
    ∃ t : L, t ≠ 0 ∧ 1 < R.valuation t ∧ S.valuation t < 1 := by
  have ha : ∃ a : L, a ∈ S ∧ a ∉ R := by by_contra h; push Not at h; exact hSR h
  have hb : ∃ b : L, b ∈ R ∧ b ∉ S := by by_contra h; push Not at h; exact hRS h
  obtain ⟨a, haS, haR⟩ := ha
  obtain ⟨b, hbR, hbS⟩ := hb
  have hRa : 1 < R.valuation a := by rw [← R.valuation_le_one_iff] at haR; exact lt_of_not_ge haR
  have hSa : S.valuation a ≤ 1 := (S.valuation_le_one_iff a).mpr haS
  have ha0 : a ≠ 0 := by intro h; rw [h, map_zero] at hRa; exact not_lt_of_ge zero_le_one hRa
  have hRb : R.valuation b ≤ 1 := (R.valuation_le_one_iff b).mpr hbR
  have hSb : 1 < S.valuation b := by rw [← S.valuation_le_one_iff] at hbS; exact lt_of_not_ge hbS
  have hb0 : b ≠ 0 := by intro h; rw [h, map_zero] at hSb; exact not_lt_of_ge zero_le_one hSb
  refine ⟨a * b⁻¹, mul_ne_zero ha0 (inv_ne_zero hb0), ?_, ?_⟩
  · rw [map_mul]
    have hRb_inv : 1 ≤ R.valuation b⁻¹ := one_le_val_inv_of_le_one R hb0 hRb
    calc (1 : _) < R.valuation a := hRa
      _ = R.valuation a * 1 := (mul_one _).symm
      _ ≤ R.valuation a * R.valuation b⁻¹ := mul_le_mul_of_nonneg_left hRb_inv zero_le
  · rw [map_mul]
    have hSb_inv : S.valuation b⁻¹ < 1 := val_inv_lt_one_of_one_lt S hSb
    calc S.valuation a * S.valuation b⁻¹
        ≤ 1 * S.valuation b⁻¹ := mul_le_mul_of_nonneg_right hSa zero_le
      _ = S.valuation b⁻¹ := one_mul _
      _ < 1 := hSb_inv

private lemma exists_gt_one_at_zero_lt_one_rest {L : Type*} [Field L] :
    ∀ (m : ℕ) (A : Fin (m + 2) → ValuationSubring L),
      (∀ i j : Fin (m + 2), i ≠ j → ¬ (A i ≤ A j)) →
      ∃ t : L, t ≠ 0 ∧ 1 < (A 0).valuation t ∧
        ∀ i : Fin (m + 2), i ≠ 0 → (A i).valuation t < 1
  | 0, A, hincomp => by
    have h01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
    obtain ⟨t, ht0, ht0_gt, ht1_lt⟩ :=
      exists_gt_one_lt_one_pair (A 0) (A 1) (hincomp 0 1 h01) (hincomp 1 0 h01.symm)
    refine ⟨t, ht0, ht0_gt, fun i hi => ?_⟩
    fin_cases i
    · exact (hi rfl).elim
    · exact ht1_lt
  | m + 1, A, hincomp => by
    let A' : Fin (m + 2) → ValuationSubring L := fun i => A i.castSucc
    have hincomp' : ∀ i j : Fin (m + 2), i ≠ j → ¬ (A' i ≤ A' j) := fun i j hij =>
      hincomp i.castSucc j.castSucc (fun h => hij (Fin.castSucc_injective _ h))
    obtain ⟨t, ht0, ht0_gt, ht_rest⟩ := exists_gt_one_at_zero_lt_one_rest m A' hincomp'
    have ht0_gt' : 1 < (A 0).valuation t := ht0_gt
    by_cases hlast : (A (Fin.last (m + 2))).valuation t < 1
    · refine ⟨t, ht0, ht0_gt', fun i => ?_⟩
      refine Fin.lastCases (fun _ => hlast) ?_ i
      intro j hj
      exact ht_rest j (fun hj0 => hj (by rw [hj0]; rfl))
    · have h0_ne_last : (0 : Fin (m + 3)) ≠ Fin.last (m + 2) := by
        intro h; have := congrArg Fin.val h; simp at this
      obtain ⟨s, hs0, hs0_gt, hslast_lt⟩ :=
        exists_gt_one_lt_one_pair (A 0) (A (Fin.last (m + 2)))
          (hincomp 0 (Fin.last (m + 2)) h0_ne_last)
          (hincomp (Fin.last (m + 2)) 0 h0_ne_last.symm)
      have hP_uniq : ∀ (i : Fin (m + 2)) (k₁ k₂ : ℕ),
          (A' i).valuation (t⁻¹ ^ k₁) = (A' i).valuation s⁻¹ →
          (A' i).valuation (t⁻¹ ^ k₂) = (A' i).valuation s⁻¹ →
          k₁ = k₂ := by
        intro i k₁ k₂ h1 h2
        have heq : (A' i).valuation (t⁻¹ ^ k₁) = (A' i).valuation (t⁻¹ ^ k₂) := h1.trans h2.symm
        by_cases hi0 : i = 0
        · subst hi0
          have hlt : (A' 0).valuation t⁻¹ < 1 := val_inv_lt_one_of_one_lt (A' 0) ht0_gt
          rcases lt_trichotomy k₁ k₂ with hlt' | rfl | hgt'
          · exact (ne_of_gt (val_pow_lt_of_lt_one (A' 0) (inv_ne_zero ht0) hlt hlt') heq).elim
          · rfl
          · exact (ne_of_lt (val_pow_lt_of_lt_one (A' 0) (inv_ne_zero ht0) hlt hgt') heq).elim
        · have hgt : 1 < (A' i).valuation t⁻¹ :=
            one_lt_val_inv_of_lt_one (A' i) ht0 (ht_rest i hi0)
          rcases lt_trichotomy k₁ k₂ with hlt' | rfl | hgt'
          · exact (ne_of_lt (val_pow_lt_of_one_lt (A' i) hgt hlt') heq).elim
          · rfl
          · exact (ne_of_gt (val_pow_lt_of_one_lt (A' i) hgt hgt') heq).elim
      obtain ⟨k, hk_pos, hk_avoid⟩ :=
        exists_pos_nat_avoiding_unique (m + 2)
          (fun i k => (A' i).valuation (t⁻¹ ^ k) = (A' i).valuation s⁻¹) hP_uniq
      have hk_ne : ∀ i : Fin (m + 2),
          (A' i).valuation (t⁻¹ ^ k) ≠ (A' i).valuation s⁻¹ := hk_avoid k le_rfl
      let u : L := t⁻¹ ^ k + s⁻¹
      have hu0 : u ≠ 0 := by
        intro h
        have h1 : t⁻¹ ^ k = -s⁻¹ := eq_neg_of_add_eq_zero_left h
        apply hk_ne 0
        rw [h1, Valuation.map_neg]
      have hu_at_0 : (A 0).valuation u < 1 := by
        have ht_inv : (A 0).valuation t⁻¹ < 1 := val_inv_lt_one_of_one_lt (A 0) ht0_gt'
        have hs_inv : (A 0).valuation s⁻¹ < 1 := val_inv_lt_one_of_one_lt (A 0) hs0_gt
        have htk : (A 0).valuation (t⁻¹ ^ k) < 1 := by
          have h := val_pow_lt_of_lt_one (A 0) (inv_ne_zero ht0) ht_inv hk_pos
          simpa using h
        exact lt_of_le_of_lt ((A 0).valuation.map_add _ _) (max_lt htk hs_inv)
      refine ⟨u⁻¹, inv_ne_zero hu0, one_lt_val_inv_of_lt_one (A 0) hu0 hu_at_0, fun i => ?_⟩
      refine Fin.lastCases ?_ ?_ i
      · intro _
        have ht_ge : 1 ≤ (A (Fin.last (m + 2))).valuation t := le_of_not_gt hlast
        have ht_inv_le : (A (Fin.last (m + 2))).valuation t⁻¹ ≤ 1 :=
          val_inv_le_one_of_one_le _ ht_ge
        have htk_le : (A (Fin.last (m + 2))).valuation (t⁻¹ ^ k) ≤ 1 := by
          rw [map_pow]; exact pow_le_one₀ zero_le ht_inv_le
        have hs_inv_gt : 1 < (A (Fin.last (m + 2))).valuation s⁻¹ :=
          one_lt_val_inv_of_lt_one _ hs0 hslast_lt
        have hu_last : 1 < (A (Fin.last (m + 2))).valuation u := by
          have hlt : (A (Fin.last (m + 2))).valuation (t⁻¹ ^ k) <
              (A (Fin.last (m + 2))).valuation s⁻¹ := lt_of_le_of_lt htk_le hs_inv_gt
          dsimp [u]; rw [Valuation.map_add_eq_of_lt_right _ hlt]; exact hs_inv_gt
        exact val_inv_lt_one_of_one_lt _ hu_last
      · intro j hj
        have hj0 : j ≠ 0 := fun h => hj (by rw [h]; rfl)
        have hgt_t : 1 < (A' j).valuation t⁻¹ :=
          one_lt_val_inv_of_lt_one (A' j) ht0 (ht_rest j hj0)
        have htk_gt : 1 < (A' j).valuation (t⁻¹ ^ k) := by
          have h := val_pow_lt_of_one_lt (A' j) hgt_t hk_pos
          simpa using h
        have hu_j : 1 < (A' j).valuation u := by
          dsimp [u]
          rcases lt_or_gt_of_ne (hk_ne j) with hlt | hgt
          · rw [Valuation.map_add_eq_of_lt_right _ hlt]; exact lt_trans htk_gt hlt
          · rw [Valuation.map_add_eq_of_lt_left _ hgt]; exact htk_gt
        exact val_inv_lt_one_of_one_lt (A' j) hu_j

/-- **Pairwise-Incomparable Valuation-Subring Weak Approximation (Contributed by `@helper-bee` `#124`):**
Given `n + 1` pairwise incomparable valuation subrings `A : Fin (n + 1) → ValuationSubring L`,
there exists `x ∈ L` satisfying `(A 0).valuation (1 - x) < 1` and `(A i).valuation x < 1`
for all `i ≠ 0`. -/
theorem exists_one_sub_mem_maxIdeal_of_pairwise_incomparable
    {L : Type*} [Field L] {n : ℕ} (A : Fin (n + 1) → ValuationSubring L)
    (hincomp : ∀ i j : Fin (n + 1), i ≠ j → ¬ (A i ≤ A j)) :
    ∃ y : L,
      ∃ hy₀ : y ∈ A 0, (⟨y, hy₀⟩ - 1 : A 0) ∈ IsLocalRing.maximalIdeal (A 0) ∧
      ∀ i : Fin (n + 1), i ≠ 0 →
        ∃ hyi : y ∈ A i, (⟨y, hyi⟩ : A i) ∈ IsLocalRing.maximalIdeal (A i) := by
  cases n with
  | zero =>
    refine ⟨1, (A 0).one_mem, ?_, fun i hi => ?_⟩
    · have hzero : (⟨(1 : L), (A 0).one_mem⟩ - 1 : A 0) = 0 := by ext; simp
      rw [hzero]; exact Ideal.zero_mem _
    · fin_cases i; exact (hi rfl).elim
  | succ m =>
    obtain ⟨t, ht0, ht0_gt, ht_rest⟩ := exists_gt_one_at_zero_lt_one_rest m A hincomp
    let y : L := (1 + t⁻¹)⁻¹
    have ht0_inv : (A 0).valuation t⁻¹ < 1 := val_inv_lt_one_of_one_lt (A 0) ht0_gt
    have hden0_val : (A 0).valuation (1 + t⁻¹) = 1 := by
      have hlt : (A 0).valuation t⁻¹ < (A 0).valuation (1 : L) := by simpa using ht0_inv
      rw [Valuation.map_add_eq_of_lt_left _ hlt, map_one]
    have hden_ne : (1 : L) + t⁻¹ ≠ 0 := by
      intro h; rw [h, map_zero] at hden0_val; exact zero_ne_one hden0_val
    have hy0_val : (A 0).valuation y = 1 := by
      dsimp [y]; rw [map_inv₀, hden0_val, inv_one]
    have hy₀ : y ∈ A 0 := (A 0).valuation_le_one_iff y |>.mp (le_of_eq hy0_val)
    have hsub_eq : y - 1 = -(t⁻¹ * y) := by
      dsimp [y]
      have h1 : ((1 + t⁻¹)⁻¹ - 1) * (1 + t⁻¹) = -t⁻¹ := by
        rw [sub_mul, inv_mul_cancel₀ hden_ne, one_mul, sub_add_cancel_left]
      have h2 : (1 + t⁻¹)⁻¹ - 1 = -t⁻¹ * (1 + t⁻¹)⁻¹ :=
        (eq_mul_inv_iff_mul_eq₀ hden_ne).mpr h1
      rw [h2, neg_mul]
    refine ⟨y, hy₀, ?_, ?_⟩
    · rw [(A 0).valuation_lt_one_iff]
      change (A 0).valuation (y - 1) < 1
      rw [hsub_eq, Valuation.map_neg, map_mul, hy0_val, mul_one]
      exact ht0_inv
    · intro i hi
      have hti_inv : 1 < (A i).valuation t⁻¹ :=
        one_lt_val_inv_of_lt_one (A i) ht0 (ht_rest i hi)
      have hdeni_val : (A i).valuation (1 + t⁻¹) = (A i).valuation t⁻¹ := by
        have hlt : (A i).valuation (1 : L) < (A i).valuation t⁻¹ := by simpa using hti_inv
        exact Valuation.map_add_eq_of_lt_right _ hlt
      have hyi_val : (A i).valuation y < 1 := by
        dsimp [y]; rw [map_inv₀, hdeni_val, map_inv₀, inv_inv]; exact ht_rest i hi
      have hyi : y ∈ A i := (A i).valuation_le_one_iff y |>.mp (le_of_lt hyi_val)
      exact ⟨hyi, ((A i).valuation_lt_one_iff ⟨y, hyi⟩).mpr hyi_val⟩

/-! ### Part 1: Henselian Galois Invariance of Valuation Subrings -/

private lemma val_lt_one_iff_eq_zero_or_inv_notMem {L : Type*} [Field L]
    (A : ValuationSubring L) (x : L) :
    A.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ A := by
  constructor
  · intro hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · right
      intro hinv
      have hle : A.valuation x⁻¹ ≤ 1 := (A.valuation_le_one_iff x⁻¹).mpr hinv
      exact not_lt_of_ge hle (one_lt_val_inv_of_lt_one A hx0 hx)
  · rintro (rfl | hinv)
    · simp
    · rw [← A.valuation_le_one_iff] at hinv
      have hgt : 1 < A.valuation x⁻¹ := lt_of_not_ge hinv
      have hlt := val_inv_lt_one_of_one_lt A hgt
      simpa using hlt

private lemma comap_val_lt_one_iff {F L : Type*} [Field F] [Field L]
    (f : F →+* L) (A : ValuationSubring L) (x : F) :
    (A.comap f).valuation x < 1 ↔ A.valuation (f x) < 1 := by
  rw [val_lt_one_iff_eq_zero_or_inv_notMem, val_lt_one_iff_eq_zero_or_inv_notMem]
  have hf_inj : Function.Injective f := f.injective
  constructor
  · rintro (rfl | h)
    · exact Or.inl (map_zero f)
    · right
      intro hmem
      apply h
      change f x⁻¹ ∈ A
      rwa [map_inv₀]
  · rintro (h0 | h)
    · exact Or.inl (hf_inj (by rw [h0, map_zero]))
    · right
      intro hmem
      apply h
      rw [← map_inv₀]
      exact hmem

private lemma finset_prod_sub_one_val_lt_one {L : Type*} [Field L]
    (A : ValuationSubring L) {ι : Type*} (s : Finset ι) (f : ι → L)
    (hf : ∀ i ∈ s, A.valuation (f i - 1) < 1) :
    A.valuation ((∏ i ∈ s, f i) - 1) < 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_lt : A.valuation (f a - 1) < 1 := hf a (Finset.mem_insert_self a s)
    have hs_lt : A.valuation ((∏ i ∈ s, f i) - 1) < 1 :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hprod_val : A.valuation (∏ i ∈ s, f i) = 1 := by
      have h1 : ∏ i ∈ s, f i = 1 + ((∏ i ∈ s, f i) - 1) := by ring
      rw [h1]
      have hlt : A.valuation ((∏ i ∈ s, f i) - 1) < A.valuation (1 : L) := by simpa using hs_lt
      rw [Valuation.map_add_eq_of_lt_left _ hlt, map_one]
    have heq : f a * (∏ i ∈ s, f i) - 1 =
        (f a - 1) * (∏ i ∈ s, f i) + ((∏ i ∈ s, f i) - 1) := by ring
    rw [heq]
    have hterm1 : A.valuation ((f a - 1) * (∏ i ∈ s, f i)) < 1 := by
      rw [map_mul, hprod_val, mul_one]; exact ha_lt
    exact lt_of_le_of_lt (A.valuation.map_add _ _) (max_lt hterm1 hs_lt)

private lemma finset_prod_val_lt_one_of_le_one_and_exists_lt {L : Type*} [Field L]
    (A : ValuationSubring L) {ι : Type*} (s : Finset ι) (f : ι → L)
    (hle : ∀ i ∈ s, A.valuation (f i) ≤ 1)
    {i₀ : ι} (hi₀ : i₀ ∈ s) (hlt : A.valuation (f i₀) < 1) :
    A.valuation (∏ i ∈ s, f i) < 1 := by
  classical
  rw [← Finset.mul_prod_erase s f hi₀, map_mul]
  have hrest : A.valuation (∏ i ∈ s.erase i₀, f i) ≤ 1 := by
    have hprod_le : ∀ (t : Finset ι), (∀ i ∈ t, A.valuation (f i) ≤ 1) →
        A.valuation (∏ i ∈ t, f i) ≤ 1 := by
      intro t
      induction t using Finset.induction with
      | empty => intro _; simp
      | @insert a t hat iht =>
        intro ht
        rw [Finset.prod_insert hat, map_mul]
        calc A.valuation (f a) * A.valuation (∏ i ∈ t, f i)
            ≤ 1 * 1 := mul_le_mul' (ht a (Finset.mem_insert_self a t))
              (iht (fun i hi => ht i (Finset.mem_insert_of_mem hi)))
          _ = 1 := one_mul 1
    exact hprod_le (s.erase i₀) (fun i hi => hle i (Finset.mem_of_mem_erase hi))
  calc A.valuation (f i₀) * A.valuation (∏ i ∈ s.erase i₀, f i)
      ≤ A.valuation (f i₀) * 1 := mul_le_mul_of_nonneg_left hrest zero_le
    _ = A.valuation (f i₀) := mul_one _
    _ < 1 := hlt

private lemma val_lt_one_eq_of_eq {F : Type*} [Field F] {R S : ValuationSubring F}
    (h : R = S) (x : F) : R.valuation x < 1 ↔ S.valuation x < 1 := by
  subst h; rfl

private lemma mul_inv_lt_one_iff {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {a b : Γ₀} (hb : 0 < b) : a * b⁻¹ < 1 ↔ a < b := by
  have hb0 : b ≠ 0 := ne_of_gt hb
  constructor
  · intro h
    have hmul := mul_lt_mul_of_pos_right h hb
    simpa [mul_assoc, inv_mul_cancel₀ hb0] using hmul
  · intro h
    have hbinv : 0 < b⁻¹ := inv_pos.mpr hb
    have hmul := mul_lt_mul_of_pos_right h hbinv
    simpa [mul_inv_cancel₀ hb0] using hmul

private lemma mul_inv_le_one_iff {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {a b : Γ₀} (hb : 0 < b) : a * b⁻¹ ≤ 1 ↔ a ≤ b := by
  have hb0 : b ≠ 0 := ne_of_gt hb
  constructor
  · intro h
    have hmul := mul_le_mul_of_nonneg_right h (le_of_lt hb)
    simpa [mul_assoc, inv_mul_cancel₀ hb0] using hmul
  · intro h
    have hbinv : 0 ≤ b⁻¹ := le_of_lt (inv_pos.mpr hb)
    have hmul := mul_le_mul_of_nonneg_right h hbinv
    simpa [mul_inv_cancel₀ hb0] using hmul

private lemma coeff_prod_X_sub_C_mem {L : Type*} [Field L]
    (A : ValuationSubring L) (s : Finset L) (hs : ∀ r ∈ s, r ∈ A) :
    ∀ k : ℕ, (∏ r ∈ s, (X - C r)).coeff k ∈ A := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro k
    rw [Finset.prod_empty, coeff_one]
    split_ifs
    · exact A.one_mem
    · exact A.zero_mem
  | @insert a s has ih =>
    intro k
    rw [Finset.prod_insert has, sub_mul, coeff_sub, coeff_C_mul]
    have hih := ih (fun r hr => hs r (Finset.mem_insert_of_mem hr))
    have h1 : (X * ∏ r ∈ s, (X - C r)).coeff k ∈ A := by
      cases k with
      | zero => rw [coeff_X_mul_zero]; exact A.zero_mem
      | succ m => rw [coeff_X_mul]; exact hih m
    exact sub_mem h1 (mul_mem (hs a (Finset.mem_insert_self a s)) (hih k))

private lemma eval_derivative_mem_of_coeffs_mem {L : Type*} [Field L]
    (A : ValuationSubring L) (Q : L[X]) (hQ : ∀ k : ℕ, Q.coeff k ∈ A) :
    Q.derivative.eval 1 ∈ A := by
  rw [eval_eq_sum_range]
  refine sum_mem fun k _ => ?_
  rw [one_pow, mul_one, coeff_derivative]
  exact mul_mem (hQ (k + 1)) (add_mem (natCast_mem A k) A.one_mem)

private lemma orbit_valSubring_incomparable
    {F L : Type u} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    (A : ValuationSubring L) (g₁ g₂ : L ≃ₐ[F] L)
    (hle : A.comap g₁.toRingHom ≤ A.comap g₂.toRingHom) :
    A.comap g₁.toRingHom = A.comap g₂.toRingHom := by
  let τ : L ≃ₐ[F] L := g₁ * g₂⁻¹
  have hτ_le : A.comap τ.toRingHom ≤ A := by
    intro x hx
    have h1 : g₂⁻¹ x ∈ A.comap g₁.toRingHom := by
      change g₁ (g₂⁻¹ x) ∈ A
      exact hx
    have h2 : g₂⁻¹ x ∈ A.comap g₂.toRingHom := hle h1
    change g₂ (g₂⁻¹ x) ∈ A at h2
    simpa [AlgEquiv.apply_symm_apply] using h2
  have hτ_pow_le : ∀ k : ℕ, A.comap (τ ^ k).toRingHom ≤ A := by
    intro k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx
      have h1 : (τ ^ k) x ∈ A.comap τ.toRingHom := by
        change τ ((τ ^ k) x) ∈ A
        simpa [pow_succ', AlgEquiv.mul_apply] using hx
      exact ih (hτ_le h1)
  have hfin : IsOfFinOrder τ := isOfFinOrder_of_finite τ
  have hord_pos : 0 < orderOf τ := hfin.orderOf_pos
  have hA_le_τ : A ≤ A.comap τ.toRingHom := by
    intro x hx
    have hpow : (τ ^ (orderOf τ - 1)) (τ x) = x := by
      have h1 : τ ^ (orderOf τ - 1) * τ = 1 := by
        rw [← pow_succ, Nat.sub_add_cancel hord_pos, pow_orderOf_eq_one]
      simpa [AlgEquiv.mul_apply] using congrArg (fun f : L ≃ₐ[F] L => f x) h1
    exact hτ_pow_le (orderOf τ - 1) (by change (τ ^ (orderOf τ - 1)) (τ x) ∈ A; rw [hpow]; exact hx)
  ext x
  constructor
  · exact fun hx => hle hx
  · intro hx
    have h1 : g₂ x ∈ A := hx
    have h2 : g₂ x ∈ A.comap τ.toRingHom := hA_le_τ h1
    change g₁ (g₂⁻¹ (g₂ x)) ∈ A at h2
    simpa [AlgEquiv.symm_apply_apply] using h2

/-- **Target 3B.2 Theorem 2 — Henselian Galois Invariance of Valuation Extensions
(Contributed by `@helper-bee` `#132`):**
For ANY Henselian valued field `(F, vF)` (arbitrary rank `ΓF`!), ANY finite Galois extension
`L / F`, and ANY valuation subring `A : ValuationSubring L` lying over `ValRing vF`, every
`σ : L ≃ₐ[F] L` fixes `A`: `A.comap σ.toRingHom = A`! -/
theorem henselian_galois_valSubring_invariant
    {F L : Type u} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
    {ΓF : Type v} [LinearOrderedCommGroupWithZero ΓF]
    (vF : Valuation F ΓF) [HenselianLocalRing (ValRing vF)]
    (A : ValuationSubring L) (hA : A.comap (algebraMap F L) = ValRing vF)
    (σ : L ≃ₐ[F] L) :
    A.comap σ.toRingHom = A := by
  classical
  by_contra hne
  let G := L ≃ₐ[F] L
  have : Fintype G := Fintype.ofFinite G
  let Φ : G → ValuationSubring L := fun g => A.comap g.toRingHom
  let D : Subgroup G :=
    { carrier := { g : G | Φ g = A }
      one_mem' := by ext x; simp [Φ]
      mul_mem' := by
        intro g h hg hh
        ext x
        change g (h x) ∈ A ↔ x ∈ A
        have hg' : ∀ u, g u ∈ A ↔ u ∈ A := fun u => SetLike.ext_iff.mp hg u
        have hh' : ∀ u, h u ∈ A ↔ u ∈ A := fun u => SetLike.ext_iff.mp hh u
        rw [hg', hh']
      inv_mem' := by
        intro g hg
        ext x
        change g⁻¹ x ∈ A ↔ x ∈ A
        have hg' : ∀ u, g u ∈ A ↔ u ∈ A := fun u => SetLike.ext_iff.mp hg u
        have hgg : g (g⁻¹ x) = x := AlgEquiv.apply_symm_apply g x
        rw [← hg' (g⁻¹ x), hgg] }
  let S : Finset (ValuationSubring L) := Finset.univ.image Φ
  let S' : Finset (ValuationSubring L) := S.erase A
  let n : ℕ := Fintype.card S'
  let e : Fin n ≃ S' := (Fintype.equivFin S').symm
  let B : Fin (n + 1) → ValuationSubring L := Fin.cons A (fun i => (e i).1)
  have hB_in_S : ∀ i : Fin (n + 1), B i ∈ S := by
    intro i
    refine Fin.cases ?_ ?_ i
    · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, by ext x; simp [Φ, B]⟩
    · intro j
      exact Finset.mem_of_mem_erase (e j).2
  have hB_inj : Function.Injective B := by
    intro i j hij
    revert hij
    refine Fin.cases ?_ ?_ i
    · refine Fin.cases (fun _ => rfl) (fun j' h => ?_) j
      simp only [B, Fin.cons_zero, Fin.cons_succ] at h
      have hmem : A ∈ S' := h.symm ▸ (e j').2
      exact (Finset.notMem_erase A S hmem).elim
    · intro i'
      refine Fin.cases (fun h => ?_) (fun j' h => ?_) j
      · simp only [B, Fin.cons_zero, Fin.cons_succ] at h
        have hmem : A ∈ S' := h ▸ (e i').2
        exact (Finset.notMem_erase A S hmem).elim
      · simp only [B, Fin.cons_succ] at h
        have h1 : e i' = e j' := Subtype.ext h
        exact congrArg Fin.succ (e.injective h1)
  have hincomp : ∀ i j : Fin (n + 1), i ≠ j → ¬ (B i ≤ B j) := by
    intro i j hij hle
    obtain ⟨g₁, _, hg₁⟩ := Finset.mem_image.mp (hB_in_S i)
    obtain ⟨g₂, _, hg₂⟩ := Finset.mem_image.mp (hB_in_S j)
    rw [← hg₁, ← hg₂] at hle
    have heq : Φ g₁ = Φ g₂ := orbit_valSubring_incomparable A g₁ g₂ hle
    rw [hg₁, hg₂] at heq
    exact hij (hB_inj heq)
  obtain ⟨y, hy₀, hy₀_sub, hy_rest⟩ :=
    exists_one_sub_mem_maxIdeal_of_pairwise_incomparable B hincomp
  have hy_sub_lt : A.valuation (y - 1) < 1 := by
    have h1 : (⟨y, hy₀⟩ - 1 : B 0) ∈ IsLocalRing.maximalIdeal (B 0) := hy₀_sub
    rw [(B 0).valuation_lt_one_iff] at h1
    exact h1
  have hy_D : ∀ g : G, g ∈ D → A.valuation (g y - 1) < 1 := by
    intro g hg
    have h1 : (Φ g).valuation (y - 1) < 1 := by
      have heq : Φ g = A := hg
      rw [heq]; exact hy_sub_lt
    have h2 : A.valuation (g (y - 1)) < 1 := (comap_val_lt_one_iff g.toRingHom A (y - 1)).mp h1
    simpa [map_sub, map_one] using h2
  have hy_notD : ∀ g : G, g ∉ D → A.valuation (g y) < 1 := by
    intro g hg
    have hg_S' : Φ g ∈ S' :=
      Finset.mem_erase.mpr ⟨hg, Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩⟩
    let j : Fin n := e.symm ⟨Φ g, hg_S'⟩
    have hBj : B j.succ = Φ g := by
      simp [B, j]
    obtain ⟨hyj, hyj_max⟩ := hy_rest j.succ (Fin.succ_ne_zero j)
    have hlt : (B j.succ).valuation y < 1 := ((B j.succ).valuation_lt_one_iff ⟨y, hyj⟩).mp hyj_max
    rw [hBj] at hlt
    exact (comap_val_lt_one_iff g.toRingHom A y).mp hlt
  -- Step 2: Norm over stabilizer D
  have : Fintype D := Fintype.ofFinite D
  let z : L := ∏ τ : D, τ.1 y
  have hz_fixed : ∀ τ : D, τ.1 z = z := by
    intro τ
    dsimp [z]
    rw [map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun η => rfl
  have hz_sub_lt : A.valuation (z - 1) < 1 :=
    finset_prod_sub_one_val_lt_one A Finset.univ (fun τ : D => τ.1 y)
      (fun τ _ => hy_D τ.1 τ.2)
  have hz_val_one : A.valuation z = 1 := by
    have h1 : z = 1 + (z - 1) := by ring
    rw [h1]
    have hlt : A.valuation (z - 1) < A.valuation (1 : L) := by simpa using hz_sub_lt
    rw [Valuation.map_add_eq_of_lt_left _ hlt, map_one]
  have hz_mem_A : z ∈ A := (A.valuation_le_one_iff z).mp (le_of_eq hz_val_one)
  have hz_notD : ∀ g : G, g ∉ D → A.valuation (g z) < 1 := by
    intro g hg
    dsimp [z]
    rw [map_prod]
    have hnotD_mul : ∀ τ : D, g * τ.1 ∉ D := by
      intro τ hmem
      apply hg
      have h1 : (g * τ.1) * τ.1⁻¹ ∈ D := D.mul_mem hmem (D.inv_mem τ.2)
      simpa using h1
    refine finset_prod_val_lt_one_of_le_one_and_exists_lt A Finset.univ (fun τ : D => g (τ.1 y))
      (fun τ _ => le_of_lt (hy_notD (g * τ.1) (hnotD_mul τ)))
      (Finset.mem_univ (1 : D))
      (hy_notD g hg)
  -- Step 3: Analyze P := minpoly F z
  let P : F[X] := minpoly F z
  have hz_int : IsIntegral F z := IsGalois.integral F z
  have hz_alg : IsAlgebraic F z := hz_int.isAlgebraic
  have hP_monic : P.Monic := minpoly.monic hz_int
  have hP_irred : Irreducible P := minpoly.irreducible hz_int
  have hP_sep : P.Separable := IsGalois.separable F z
  have hP_splits : (P.map (algebraMap F L)).Splits := IsGalois.splits F z
  have hP_map_monic : (P.map (algebraMap F L)).Monic := hP_monic.map (algebraMap F L)
  have hP_nodup : (P.map (algebraMap F L)).roots.Nodup :=
    Polynomial.nodup_roots ((Polynomial.separable_map (algebraMap F L)).mpr hP_sep)
  let R : Finset L := (P.map (algebraMap F L)).roots.toFinset
  have hP_map_eq : P.map (algebraMap F L) = ∏ r ∈ R, (X - C r) := by
    have h1 := hP_splits.eq_prod_roots_of_monic hP_map_monic
    have hR_val : R.val = (P.map (algebraMap F L)).roots := Multiset.dedup_eq_self.mpr hP_nodup
    rw [Finset.prod_eq_multiset_prod, hR_val]
    exact h1
  have hz_mem_R : z ∈ R := by
    dsimp [R]
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_map_monic.ne_zero, Polynomial.IsRoot,
      Polynomial.eval_map_algebraMap]
    exact minpoly.aeval F z
  have hR_dichot : ∀ r ∈ R, r = z ∨ A.valuation r < 1 := by
    intro r hr
    dsimp [R] at hr
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_map_monic.ne_zero, Polynomial.IsRoot,
      Polynomial.eval_map_algebraMap] at hr
    obtain ⟨g, hg⟩ := minpoly.exists_algEquiv_of_root' hz_alg hr
    by_cases hgD : g ∈ D
    · left
      rw [← hg]
      exact hz_fixed ⟨g, hgD⟩
    · right
      rw [← hg]
      exact hz_notD g hgD
  have hR_mem_A : ∀ r ∈ R, r ∈ A := by
    intro r hr
    rcases hR_dichot r hr with rfl | hlt
    · exact hz_mem_A
    · exact (A.valuation_le_one_iff r).mp (le_of_lt hlt)
  -- Coefficients of P lie in ValRing vF
  have hP_coeff : ∀ k : ℕ, P.coeff k ∈ ValRing vF := by
    intro k
    rw [← hA]
    change algebraMap F L (P.coeff k) ∈ A
    rw [← Polynomial.coeff_map, hP_map_eq]
    exact coeff_prod_X_sub_C_mem A R hR_mem_A k
  let P₀ : (ValRing vF)[X] := ∑ k ∈ P.support, Polynomial.monomial k ⟨P.coeff k, hP_coeff k⟩
  have hP₀_coeff : ∀ k : ℕ, ((P₀.coeff k : ValRing vF) : F) = P.coeff k := by
    intro k
    dsimp [P₀]
    rw [← Polynomial.lcoeff_apply, map_sum]
    change (ValRing vF).subtype
      (∑ x ∈ P.support, (Polynomial.monomial x ⟨P.coeff x, hP_coeff x⟩).coeff k) = P.coeff k
    rw [map_sum]
    have hterm : ∀ x ∈ P.support,
        (ValRing vF).subtype ((Polynomial.monomial x ⟨P.coeff x, hP_coeff x⟩).coeff k) =
          if x = k then P.coeff x else 0 := by
      intro x _
      rw [Polynomial.coeff_monomial]
      split_ifs with h <;> simp [h]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hk
    · rfl
    · exact (Polynomial.notMem_support_iff.mp hk).symm
  have hP₀_map : P₀.map (ValRing vF).subtype = P := by
    ext k
    rw [Polynomial.coeff_map]
    exact hP₀_coeff k
  have hP₀_monic : P₀.Monic := by
    have hinj : Function.Injective (ValRing vF).subtype := Subtype.val_injective
    have hdeg : P₀.natDegree = P.natDegree := by
      rw [← hP₀_map, Polynomial.natDegree_map_eq_of_injective hinj]
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    apply Subtype.ext
    rw [hP₀_coeff P.natDegree]
    exact hP_monic.leadingCoeff
  -- Factor P.map = (X - C z) * Q where Q = ∏_{r ∈ R.erase z} (X - C r)
  let R' : Finset L := R.erase z
  let Q : L[X] := ∏ r ∈ R', (X - C r)
  have hP_factor : P.map (algebraMap F L) = (X - C z) * Q := by
    rw [hP_map_eq]
    exact (Finset.mul_prod_erase R (fun r => X - C r) hz_mem_R).symm
  have hR'_lt : ∀ r ∈ R', A.valuation r < 1 := by
    intro r hr
    rcases hR_dichot r (Finset.mem_of_mem_erase hr) with rfl | hlt
    · exact (Finset.notMem_erase z R hr).elim
    · exact hlt
  have hQ_eval_one_val : A.valuation (Q.eval 1) = 1 := by
    dsimp [Q]
    rw [Polynomial.eval_prod, map_prod]
    refine Finset.prod_eq_one fun r hr => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hlt : A.valuation (-r) < A.valuation (1 : L) := by
      rw [Valuation.map_neg, map_one]; exact hR'_lt r hr
    rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_left _ hlt, map_one]
  -- Check P₀.eval 1 ∈ maximalIdeal (ValRing vF)
  have hP₀_eval : P₀.eval 1 ∈ IsLocalRing.maximalIdeal (ValRing vF) := by
    rw [(ValRing vF).valuation_lt_one_iff, ← val_lt_one_eq_of_eq hA, comap_val_lt_one_iff]
    have h1 : ((P₀.eval 1 : ValRing vF) : F) = P.eval 1 := by
      rw [← hP₀_map, ← map_one (ValRing vF).subtype, Polynomial.eval_map_apply]
      rfl
    have heval : algebraMap F L ((P₀.eval 1 : ValRing vF) : F) = (P.map (algebraMap F L)).eval 1 := by
      rw [h1, ← map_one (algebraMap F L), Polynomial.eval_map_apply]
    rw [heval, hP_factor, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, map_mul, hQ_eval_one_val, mul_one]
    have h1z : (1 : L) - z = -(z - 1) := by ring
    rw [h1z, Valuation.map_neg]
    exact hz_sub_lt
  -- Check IsUnit (P₀.derivative.eval 1)
  have hP₀_deriv : IsUnit (P₀.derivative.eval 1) := by
    rw [← IsLocalRing.notMem_maximalIdeal, (ValRing vF).valuation_lt_one_iff,
      ← val_lt_one_eq_of_eq hA, comap_val_lt_one_iff]
    have hderiv_map : (P₀.derivative).map (ValRing vF).subtype = P.derivative := by
      rw [← Polynomial.derivative_map, hP₀_map]
    have h1 : ((P₀.derivative.eval 1 : ValRing vF) : F) = P.derivative.eval 1 := by
      rw [← hderiv_map, ← map_one (ValRing vF).subtype, Polynomial.eval_map_apply]
      rfl
    have heval : algebraMap F L ((P₀.derivative.eval 1 : ValRing vF) : F) =
        (P.map (algebraMap F L)).derivative.eval 1 := by
      rw [h1, Polynomial.derivative_map, ← map_one (algebraMap F L), Polynomial.eval_map_apply]
    rw [heval, hP_factor, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    have hQ_coeffs : ∀ k : ℕ, Q.coeff k ∈ A :=
      coeff_prod_X_sub_C_mem A R' (fun r hr => hR_mem_A r (Finset.mem_of_mem_erase hr))
    have hQ'_le : A.valuation (Q.derivative.eval 1) ≤ 1 :=
      (A.valuation_le_one_iff _).mpr (eval_derivative_mem_of_coeffs_mem A Q hQ_coeffs)
    have hterm2_lt : A.valuation ((1 - z) * Q.derivative.eval 1) < A.valuation (Q.eval 1) := by
      rw [hQ_eval_one_val, map_mul]
      have h1z : A.valuation ((1 : L) - z) < 1 := by
        have : (1 : L) - z = -(z - 1) := by ring
        rw [this, Valuation.map_neg]; exact hz_sub_lt
      calc A.valuation (1 - z) * A.valuation (Q.derivative.eval 1)
          ≤ A.valuation (1 - z) * 1 := mul_le_mul_of_nonneg_left hQ'_le zero_le
        _ = A.valuation (1 - z) := mul_one _
        _ < 1 := h1z
    rw [Valuation.map_add_eq_of_lt_left _ hterm2_lt, hQ_eval_one_val]
    exact lt_irrefl 1
  -- Step 4: Apply Hensel's lemma to get a root of P in F, contradicting deg P ≥ 2
  obtain ⟨a, ha_root, _⟩ := HenselianLocalRing.is_henselian P₀ hP₀_monic 1 hP₀_eval hP₀_deriv
  have hP_root : P.IsRoot (a : F) := by
    rw [Polynomial.IsRoot, ← hP₀_map]
    change (P₀.map (ValRing vF).subtype).eval ((ValRing vF).subtype a) = 0
    rw [Polynomial.eval_map_apply, ha_root, map_zero]
  have hdvd : X - C (a : F) ∣ P := Polynomial.dvd_iff_isRoot.mpr hP_root
  have hnot_unit : ¬ IsUnit (X - C (a : F)) := by
    intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    simp at hdeg
  obtain ⟨u, hu⟩ := hdvd
  rcases hP_irred.isUnit_or_isUnit hu with h1 | hu_unit
  · exact hnot_unit h1
  · have hP_deg : P.natDegree = 1 := by
      rw [hu, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) (hu_unit.ne_zero),
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_eq_zero_of_isUnit hu_unit, add_zero]
    have hz_eq_a : z = algebraMap F L (a : F) := by
      have h0 : (P.map (algebraMap F L)).eval z = 0 := by
        rw [Polynomial.eval_map_algebraMap]; exact minpoly.aeval F z
      rw [hu, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
      have hu_ne : (u.map (algebraMap F L)).eval z ≠ 0 := by
        obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp (Polynomial.natDegree_eq_zero_of_isUnit hu_unit)
        have hc0 : c ≠ 0 := by intro h; rw [h, map_zero] at hc; exact hu_unit.ne_zero hc.symm
        rw [← hc, Polynomial.map_C, Polynomial.eval_C]
        exact (map_ne_zero (algebraMap F L)).mpr hc0
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hu_ne)
    have hσz : σ z = z := by rw [hz_eq_a, σ.commutes]
    have hlt : A.valuation z < 1 := by
      rw [← hσz]
      exact hz_notD σ hne
    rw [hz_val_one] at hlt
    exact lt_irrefl 1 hlt

/-! ### Part 2: Hilbert Ramification Tower for Invariant Valuation Subring -/

private lemma val_map_aut_eq
    {F L : Type u} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    (A : ValuationSubring L)
    (hinv : ∀ σ : L ≃ₐ[F] L, A.comap σ.toRingHom = A)
    (σ : L ≃ₐ[F] L) (x : L) :
    A.valuation (σ x) = A.valuation x := by
  have hσ_lt : ∀ a b : L, A.valuation a < A.valuation b → A.valuation (σ a) < A.valuation (σ b) := by
    intro a b hab
    have hb0 : b ≠ 0 := by intro h; rw [h, map_zero] at hab; exact not_lt_of_ge zero_le hab
    have hvb0 : 0 < A.valuation b := zero_lt_iff.mpr ((Valuation.ne_zero_iff A.valuation).mpr hb0)
    have h1 : A.valuation (a * b⁻¹) < 1 := by
      rw [map_mul, map_inv₀]
      exact (mul_inv_lt_one_iff hvb0).mpr hab
    have h2 : (A.comap σ.toRingHom).valuation (a * b⁻¹) < 1 := by
      rw [hinv σ]; exact h1
    have h3 : A.valuation (σ a * (σ b)⁻¹) < 1 := by
      have := (comap_val_lt_one_iff σ.toRingHom A (a * b⁻¹)).mp h2
      simpa [map_mul, map_inv₀] using this
    have hσb0 : σ b ≠ 0 := by intro h; exact hb0 (σ.injective (by rw [h, map_zero]))
    have hvσb0 : 0 < A.valuation (σ b) :=
      zero_lt_iff.mpr ((Valuation.ne_zero_iff A.valuation).mpr hσb0)
    rw [map_mul, map_inv₀] at h3
    exact (mul_inv_lt_one_iff hvσb0).mp h3
  have hfin : IsOfFinOrder σ := isOfFinOrder_of_finite σ
  have hord_pos : 0 < orderOf σ := hfin.orderOf_pos
  rcases lt_trichotomy (A.valuation (σ x)) (A.valuation x) with hlt | heq | hgt
  · exfalso
    have hiter : ∀ k : ℕ, 0 < k → A.valuation ((σ ^ k) x) < A.valuation x := by
      intro k hk
      induction k with
      | zero => exact (Nat.lt_irrefl 0 hk).elim
      | succ k ih =>
        cases k with
        | zero => simpa using hlt
        | succ m =>
          have h1 := hσ_lt _ _ (ih (Nat.succ_pos m))
          have h2 : A.valuation ((σ ^ (m + 2)) x) < A.valuation (σ x) := by
            simpa [pow_succ', AlgEquiv.mul_apply] using h1
          exact lt_trans h2 hlt
    have hcontra := hiter (orderOf σ) hord_pos
    rw [pow_orderOf_eq_one] at hcontra
    exact lt_irrefl _ hcontra
  · exact heq
  · exfalso
    have hiter : ∀ k : ℕ, 0 < k → A.valuation x < A.valuation ((σ ^ k) x) := by
      intro k hk
      induction k with
      | zero => exact (Nat.lt_irrefl 0 hk).elim
      | succ k ih =>
        cases k with
        | zero => simpa using hgt
        | succ m =>
          have h1 := hσ_lt _ _ (ih (Nat.succ_pos m))
          have h2 : A.valuation (σ x) < A.valuation ((σ ^ (m + 2)) x) := by
            simpa [pow_succ', AlgEquiv.mul_apply] using h1
          exact lt_trans hgt h2
    have hcontra := hiter (orderOf σ) hord_pos
    rw [pow_orderOf_eq_one] at hcontra
    exact lt_irrefl _ hcontra

private lemma val_sum_lt_of_forall_lt {L : Type*} [Field L]
    (A : ValuationSubring L) {ι : Type*} (s : Finset ι) (f : ι → L)
    {γ : A.ValueGroup} (hγ : 0 < γ) (hf : ∀ i ∈ s, A.valuation (f i) < γ) :
    A.valuation (∑ i ∈ s, f i) < γ := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hγ
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact lt_of_le_of_lt (A.valuation.map_add _ _)
      (max_lt (hf a (Finset.mem_insert_self a s)) (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))))

private lemma eq_prime_pow_of_prime_dvd_eq {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, 0 < n → (∀ q : ℕ, q.Prime → q ∣ n → q = p) → ∃ k : ℕ, n = p ^ k := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hdiv
    by_cases hn1 : n = 1
    · exact ⟨0, by simp [hn1]⟩
    · have hmin_prime : n.minFac.Prime := Nat.minFac_prime hn1
      have hmin_dvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmin_eq : n.minFac = p := hdiv n.minFac hmin_prime hmin_dvd
      have hp_dvd : p ∣ n := hmin_eq ▸ hmin_dvd
      obtain ⟨m, rfl⟩ := hp_dvd
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | h
        · simp at hn
        · exact h
      have hm_lt : m < p * m := lt_mul_of_one_lt_left hm_pos hp.one_lt
      obtain ⟨k, rfl⟩ := ih m hm_lt hm_pos (fun q hq hqm => hdiv q hq (dvd_mul_of_dvd_right hqm p))
      exact ⟨k + 1, by rw [pow_succ']⟩

/-- **Target 3B.2 Theorem 3 — Internalized Hilbert Inertia & Wild-Ramification Tower
(Contributed by `@helper-bee` `#132`):**
For ANY finite Galois extension `L / F` over a valued field `(F, vF)` with finite residue field
of prime characteristic `p`, and ANY `Gal(L/F)`-invariant valuation subring `A : ValuationSubring L`
lying over `ValRing vF`, constructs directly inside Lean the normal Hilbert filtration
`1 ◁ P ◁ I ◁ Gal(L / F)` where:
- `I` is the inertia subgroup (`σ(a) - a ∈ 𝔪_A` for all `a ∈ A`), with `Gal(L/F) / I` solvable
  (embedding into `Gal(k_L / k_F)` over a finite field),
- `P` is the wild ramification subgroup (`A.valuation (σ(x) - x) < A.valuation x` for all `x ≠ 0`),
  which is proved to be a `p`-group (`IsPGroup p P`) via an ultrametric trace contradiction,
- `I / P` is abelian (hence solvable), via the injective tame homomorphism `I / P ↪ Hom(L^× / (1+𝔪_A), k_L^×)`! -/
theorem hilbert_ramification_tower_of_invariant_valSubring
    {F L : Type u} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
    {ΓF : Type v} [LinearOrderedCommGroupWithZero ΓF]
    (vF : Valuation F ΓF) (p : ℕ) [Fact p.Prime]
    [Finite (IsLocalRing.ResidueField (ValRing vF))]
    [CharP (IsLocalRing.ResidueField (ValRing vF)) p]
    (A : ValuationSubring L) (hA : A.comap (algebraMap F L) = ValRing vF)
    (hinv : ∀ σ : L ≃ₐ[F] L, A.comap σ.toRingHom = A) :
    ∃ (I P : Subgroup (L ≃ₐ[F] L)) (_ : I.Normal) (_ : P.Normal),
      P ≤ I ∧ IsPGroup p P ∧
      Group.IsSolvable (I ⧸ P.subgroupOf I) ∧
      Group.IsSolvable ((L ≃ₐ[F] L) ⧸ I) := by
  classical
  let kF := IsLocalRing.ResidueField (ValRing vF)
  let kL := IsLocalRing.ResidueField A
  -- Step 1: Local ring homomorphism ValRing vF →+* A and residue field algebra kF →+* kL
  let fRing : ValRing vF →+* A :=
    { toFun := fun x => ⟨algebraMap F L x.1, by
        have hx : x.1 ∈ A.comap (algebraMap F L) := hA.symm ▸ x.2
        exact hx⟩
      map_one' := Subtype.ext (map_one (algebraMap F L))
      map_mul' := fun x y => Subtype.ext (map_mul (algebraMap F L) x.1 y.1)
      map_zero' := Subtype.ext (map_zero (algebraMap F L))
      map_add' := fun x y => Subtype.ext (map_add (algebraMap F L) x.1 y.1) }
  have : IsLocalHom fRing := by
    refine ⟨fun x hx => ?_⟩
    rw [← IsLocalRing.notMem_maximalIdeal] at hx ⊢
    rw [(ValRing vF).valuation_lt_one_iff, ← val_lt_one_eq_of_eq hA, comap_val_lt_one_iff]
    rw [A.valuation_lt_one_iff] at hx
    exact hx
  let resEmb : kF →+* kL := IsLocalRing.ResidueField.map fRing
  let _ : Algebra kF kL := resEmb.toAlgebra
  have hchar_kL : CharP kL p := ⟨fun n => by
    rw [← CharP.cast_eq_zero_iff kF p n]
    constructor
    · intro h
      exact resEmb.injective (by rw [map_natCast, map_zero, h])
    · intro h
      rw [← map_natCast resEmb n, h, map_zero]⟩
  -- Step 2: FiniteDimensional kF kL (hence Finite kL) via lifting linear independence
  have hlift_linIndep : ∀ (m : ℕ) (b : Fin m → kL),
      LinearIndependent kF b → ∃ v : Fin m → L, LinearIndependent F v := by
    intro m b hb
    have hlift : ∀ i : Fin m, ∃ a : A, IsLocalRing.residue A a = b i :=
      fun i => IsLocalRing.residue_surjective (b i)
    choose a ha using hlift
    refine ⟨fun i => (a i : L), ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hnotall
    push Not at hnotall
    obtain ⟨i_ne, hi_ne⟩ := hnotall
    let s : Finset (Fin m) := Finset.univ.filter (fun i => c i ≠ 0)
    have hs_ne : s.Nonempty := ⟨i_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_ne⟩⟩
    obtain ⟨i₀, hi₀_mem, hi₀_max⟩ :=
      Finset.exists_max_image s (fun i => A.valuation (algebraMap F L (c i))) hs_ne
    have hci₀ : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
    have hvci₀_pos : 0 < A.valuation (algebraMap F L (c i₀)) :=
      zero_lt_iff.mpr ((Valuation.ne_zero_iff A.valuation).mpr
        ((map_ne_zero (algebraMap F L)).mpr hci₀))
    let d : Fin m → F := fun i => c i * (c i₀)⁻¹
    have hd_mem : ∀ i : Fin m, d i ∈ ValRing vF := by
      intro i
      rw [← hA]
      change algebraMap F L (d i) ∈ A
      rw [← A.valuation_le_one_iff]
      dsimp [d]
      rw [map_mul, map_inv₀, map_mul, map_inv₀]
      by_cases hci : c i = 0
      · simp [hci]
      · have hi_s : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
        exact (mul_inv_le_one_iff hvci₀_pos).mpr (hi₀_max i hi_s)
    have hsum_A : (∑ i : Fin m, fRing ⟨d i, hd_mem i⟩ * a i : A) = 0 := by
      apply Subtype.ext
      change A.subtype (∑ i : Fin m, fRing ⟨d i, hd_mem i⟩ * a i) = 0
      rw [map_sum]
      have h1 : (∑ i : Fin m, algebraMap F L (d i) * (a i : L)) =
          (algebraMap F L (c i₀))⁻¹ * (∑ i : Fin m, c i • (a i : L)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [d]
        rw [Algebra.smul_def, map_mul, map_inv₀]
        ring
      have h2 : (∑ i : Fin m, A.subtype (fRing ⟨d i, hd_mem i⟩ * a i)) =
          ∑ i : Fin m, algebraMap F L (d i) * (a i : L) :=
        Finset.sum_congr rfl fun i _ => rfl
      rw [h2, h1, hc, mul_zero]
    have hsum_kL : ∑ i : Fin m, (IsLocalRing.residue (ValRing vF) ⟨d i, hd_mem i⟩) • b i = 0 := by
      have h0 := congrArg (IsLocalRing.residue A) hsum_A
      rw [map_zero, map_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, ha i, Algebra.smul_def]
      rfl
    have hcoeff0 := Fintype.linearIndependent_iff.mp hb
      (fun i => IsLocalRing.residue (ValRing vF) ⟨d i, hd_mem i⟩) hsum_kL i₀
    have hdi₀_one : (⟨d i₀, hd_mem i₀⟩ : ValRing vF) = 1 :=
      Subtype.ext (mul_inv_cancel₀ hci₀)
    rw [hdi₀_one, map_one] at hcoeff0
    exact one_ne_zero hcoeff0
  have hfinDim_kL : FiniteDimensional kF kL := by
    let B := Module.Basis.ofVectorSpace kF kL
    have hfin_idx : Finite (Module.Basis.ofVectorSpaceIndex kF kL) := by
      rw [← not_infinite_iff_finite]
      intro hinf
      let N := Module.finrank F L
      let emb : Fin (N + 1) ↪ Module.Basis.ofVectorSpaceIndex kF kL :=
        ⟨fun i => Infinite.natEmbedding _ i.1,
          fun i j h => Fin.ext ((Infinite.natEmbedding _).injective h)⟩
      have hli : LinearIndependent kF (fun i : Fin (N + 1) => B (emb i)) :=
        B.linearIndependent.comp emb emb.injective
      obtain ⟨v, hv⟩ := hlift_linIndep (N + 1) _ hli
      have hle : Fintype.card (Fin (N + 1)) ≤ Module.finrank F L := hv.fintype_card_le_finrank
      simp [N] at hle
    exact Module.Finite.of_basis B
  -- Step 3: Inertia subgroup I = ker(resAutHom : (L ≃ₐ[F] L) →* (kL ≃ₐ[kF] kL))
  let restrA : (L ≃ₐ[F] L) → (A ≃+* A) := fun σ =>
    { toFun := fun a => ⟨σ a.1, by
        have h1 : a.1 ∈ A.comap σ.toRingHom := (hinv σ).symm ▸ a.2
        exact h1⟩
      invFun := fun a => ⟨σ.symm a.1, by
        have h1 : σ.symm a.1 ∈ A.comap σ.toRingHom := by
          change σ (σ.symm a.1) ∈ A; rw [σ.apply_symm_apply]; exact a.2
        rw [hinv σ] at h1
        exact h1⟩
      left_inv := fun a => Subtype.ext (σ.symm_apply_apply a.1)
      right_inv := fun a => Subtype.ext (σ.apply_symm_apply a.1)
      map_mul' := fun a b => Subtype.ext (map_mul σ a.1 b.1)
      map_add' := fun a b => Subtype.ext (map_add σ a.1 b.1) }
  let resAut : (L ≃ₐ[F] L) → (kL ≃ₐ[kF] kL) := fun σ =>
    { IsLocalRing.ResidueField.mapEquiv (restrA σ) with
      commutes' := by
        intro c
        obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective c
        change IsLocalRing.ResidueField.map (restrA σ : A →+* A)
          (IsLocalRing.ResidueField.map fRing (IsLocalRing.residue (ValRing vF) x)) =
          IsLocalRing.ResidueField.map fRing (IsLocalRing.residue (ValRing vF) x)
        rw [IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.map_residue]
        congr 1
        apply Subtype.ext
        exact σ.commutes x.1 }
  let resAutHom : (L ≃ₐ[F] L) →* (kL ≃ₐ[kF] kL) :=
    { toFun := resAut
      map_one' := by
        ext c
        obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
        change IsLocalRing.residue A (restrA 1 a) = IsLocalRing.residue A a
        rfl
      map_mul' := fun σ τ => by
        ext c
        obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
        change IsLocalRing.residue A (restrA (σ * τ) a) =
          IsLocalRing.residue A (restrA σ (restrA τ a))
        rfl }
  let I : Subgroup (L ≃ₐ[F] L) := resAutHom.ker
  have hIN : I.Normal := MonoidHom.normal_ker resAutHom
  have hSolv_quotI : Group.IsSolvable ((L ≃ₐ[F] L) ⧸ I) := by
    have : Group.IsSolvable (kL ≃ₐ[kF] kL) := finiteField_galois_isSolvable (k := kF) (L := kL)
    exact Group.isSolvable_of_isSolvable_injective (QuotientGroup.kerLift_injective resAutHom)
  -- Step 4: Wild ramification subgroup P
  have hval_aut : ∀ (σ : L ≃ₐ[F] L) (x : L), A.valuation (σ x) = A.valuation x :=
    val_map_aut_eq A hinv
  let P : Subgroup (L ≃ₐ[F] L) :=
    { carrier := { σ : L ≃ₐ[F] L | ∀ x : L, x ≠ 0 → A.valuation (σ x - x) < A.valuation x }
      one_mem' := fun x hx => by
        simpa using zero_lt_iff.mpr ((Valuation.ne_zero_iff A.valuation).mpr hx)
      mul_mem' := fun {σ τ} hσ hτ x hx => by
        have heq : (σ * τ) x - x = σ (τ x - x) + (σ x - x) := by
          simp [AlgEquiv.mul_apply, map_sub]
        rw [heq]
        have h1 : A.valuation (σ (τ x - x)) < A.valuation x := by
          rw [hval_aut σ]; exact hτ x hx
        exact lt_of_le_of_lt (A.valuation.map_add _ _) (max_lt h1 (hσ x hx))
      inv_mem' := fun {σ} hσ x hx => by
        have h1 : A.valuation (σ⁻¹ x - x) = A.valuation (σ x - x) := by
          rw [← hval_aut σ (σ⁻¹ x - x), map_sub]
          have h2 : σ (σ⁻¹ x) = x := σ.apply_symm_apply x
          rw [h2]
          have h3 : x - σ x = -(σ x - x) := by ring
          rw [h3, Valuation.map_neg]
        rw [h1]
        exact hσ x hx }
  have hPN : P.Normal := by
    refine ⟨fun σ hσ g x hx => ?_⟩
    have hg_inv_ne : g⁻¹ x ≠ 0 := by
      intro h
      exact hx (by simpa [AlgEquiv.apply_symm_apply] using congrArg g h)
    have heq : (g * σ * g⁻¹) x - x = g (σ (g⁻¹ x) - g⁻¹ x) := by
      simp [AlgEquiv.mul_apply, map_sub, AlgEquiv.apply_symm_apply]
    rw [heq, hval_aut g, ← hval_aut g⁻¹ x]
    exact hσ (g⁻¹ x) hg_inv_ne
  have hPI : P ≤ I := by
    intro σ hσ
    change resAutHom σ = 1
    ext c
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
    change IsLocalRing.residue A (restrA σ a) = IsLocalRing.residue A a
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    rw [A.valuation_lt_one_iff]
    change A.valuation (σ a.1 - a.1) < 1
    by_cases ha0 : a.1 = 0
    · simp [ha0]
    · exact lt_of_lt_of_le (hσ a.1 ha0) ((A.valuation_le_one_iff a.1).mpr a.2)
  -- Step 5: Tame quotient I / P is abelian (hence solvable)
  have hratio_mem : ∀ (σ : L ≃ₐ[F] L) (u : Lˣ), σ u.1 * u.1⁻¹ ∈ A := by
    intro σ u
    rw [← A.valuation_le_one_iff, map_mul, map_inv₀, hval_aut σ]
    have hu0 : A.valuation (u : L) ≠ 0 := (Valuation.ne_zero_iff A.valuation).mpr u.ne_zero
    rw [mul_inv_cancel₀ hu0]
  let tameChar : I → Lˣ → kL := fun σ u =>
    IsLocalRing.residue A ⟨σ.1 u.1 * u.1⁻¹, hratio_mem σ.1 u⟩
  have htame_mul : ∀ (σ τ : I) (u : Lˣ),
      tameChar (σ * τ) u = tameChar σ u * tameChar τ u := by
    intro σ τ u
    dsimp [tameChar]
    let w : A := ⟨τ.1 u.1 * u.1⁻¹, hratio_mem τ.1 u⟩
    have hσw : IsLocalRing.residue A (restrA σ.1 w) = IsLocalRing.residue A w := by
      have hσI : resAutHom σ.1 = 1 := σ.2
      exact congrArg (fun f : kL ≃ₐ[kF] kL => f (IsLocalRing.residue A w)) hσI
    have heq_A : (⟨(σ * τ).1 u.1 * u.1⁻¹, hratio_mem (σ * τ).1 u⟩ : A) =
        ⟨σ.1 u.1 * u.1⁻¹, hratio_mem σ.1 u⟩ * restrA σ.1 w := by
      apply Subtype.ext
      change σ.1 (τ.1 u.1) * u.1⁻¹ = (σ.1 u.1 * u.1⁻¹) * σ.1 (τ.1 u.1 * u.1⁻¹)
      rw [map_mul, map_inv₀]
      have hu0 : σ.1 u.1 ≠ 0 := by
        intro h; exact u.ne_zero (σ.1.injective (by rw [h, map_zero]))
      field_simp [hu0, u.ne_zero]
    have hres := congrArg (IsLocalRing.residue A) heq_A
    rw [map_mul, hσw] at hres
    exact hres
  have htame_ker : ∀ σ : I, (∀ u : Lˣ, tameChar σ u = 1) ↔ σ ∈ P.subgroupOf I := by
    intro σ
    constructor
    · intro h x hx
      let u : Lˣ := Units.mk0 x hx
      have h1 : tameChar σ u = 1 := h u
      dsimp [tameChar] at h1
      rw [← map_one (IsLocalRing.residue A), ← sub_eq_zero, ← map_sub,
        IsLocalRing.residue_eq_zero_iff] at h1
      rw [A.valuation_lt_one_iff] at h1
      change A.valuation (σ.1 x * x⁻¹ - 1) < 1 at h1
      have hsub : σ.1 x * x⁻¹ - 1 = (σ.1 x - x) * x⁻¹ := by field_simp [hx]
      rw [hsub, map_mul, map_inv₀] at h1
      have hvx0 : 0 < A.valuation x := zero_lt_iff.mpr ((Valuation.ne_zero_iff A.valuation).mpr hx)
      exact (mul_inv_lt_one_iff hvx0).mp h1
    · intro hσ u
      dsimp [tameChar]
      rw [← map_one (IsLocalRing.residue A), ← sub_eq_zero, ← map_sub,
        IsLocalRing.residue_eq_zero_iff]
      rw [A.valuation_lt_one_iff]
      change A.valuation (σ.1 u.1 * u.1⁻¹ - 1) < 1
      have hsub : σ.1 u.1 * u.1⁻¹ - 1 = (σ.1 u.1 - u.1) * u.1⁻¹ := by field_simp [u.ne_zero]
      rw [hsub, map_mul, map_inv₀]
      have hvu0 : 0 < A.valuation (u : L) :=
        zero_lt_iff.mpr ((Valuation.ne_zero_iff A.valuation).mpr u.ne_zero)
      exact (mul_inv_lt_one_iff hvu0).mpr (hσ u.1 u.ne_zero)
  have : (P.subgroupOf I).Normal := Subgroup.normal_subgroupOf
  have hSolv_quotP : Group.IsSolvable (I ⧸ P.subgroupOf I) := by
    apply Group.isSolvable_of_comm
    intro a b
    refine QuotientGroup.induction_on a fun σ => QuotientGroup.induction_on b fun τ => ?_
    change (QuotientGroup.mk (σ * τ) : I ⧸ P.subgroupOf I) = QuotientGroup.mk (τ * σ)
    rw [QuotientGroup.eq]
    rw [← htame_ker]
    intro u
    have h1 := htame_mul (σ * τ)⁻¹ (τ * σ) u
    have hinv_char : ∀ (η : I) (v : Lˣ), tameChar η⁻¹ v * tameChar η v = 1 := by
      intro η v
      rw [← htame_mul η⁻¹ η v, inv_mul_cancel]
      have heq1 : (⟨(1 : I).1 v.1 * v.1⁻¹, hratio_mem (1 : I).1 v⟩ : A) = 1 :=
        Subtype.ext (mul_inv_cancel₀ v.ne_zero)
      have hres := congrArg (IsLocalRing.residue A) heq1
      rw [map_one] at hres
      exact hres
    have hcomm : tameChar (σ * τ) u = tameChar (τ * σ) u := by
      rw [htame_mul, htame_mul, mul_comm]
    rw [h1, ← hcomm, hinv_char]
  -- Step 6: IsPGroup p P (every element of P has p-power order)
  have hP_pgroup : IsPGroup p P := by
    rw [IsPGroup.iff_orderOf]
    intro g
    have hg_fin : IsOfFinOrder g := isOfFinOrder_of_finite g
    refine eq_prime_pow_of_prime_dvd_eq Fact.out (orderOf g) hg_fin.orderOf_pos fun q hq hqdvd => ?_
    by_contra hqp
    let τ : P := g ^ (orderOf g / q)
    have hord_τ : orderOf τ = q := by
      dsimp [τ]
      rw [orderOf_pow' g (Nat.div_ne_zero_iff.mpr ⟨hq.ne_zero, Nat.le_of_dvd hg_fin.orderOf_pos hqdvd⟩)]
      have hgcd : Nat.gcd (orderOf g) (orderOf g / q) = orderOf g / q :=
        Nat.gcd_eq_right (Nat.div_dvd_of_dvd hqdvd)
      rw [hgcd]
      exact Nat.div_div_self hqdvd hg_fin.orderOf_pos.ne'
    have hτ_pow_q : τ.1 ^ q = 1 := by
      have h1 : τ ^ q = 1 := by rw [← hord_τ, pow_orderOf_eq_one]
      exact congrArg Subtype.val h1
    have hq_val_one : A.valuation (q : L) = 1 := by
      have hnotdvd : ¬ (p ∣ q) := (Nat.prime_dvd_prime_iff_eq Fact.out hq).not.mpr (Ne.symm hqp)
      have hq_kL_ne : (q : kL) ≠ 0 := by
        intro h0
        exact hnotdvd ((CharP.cast_eq_zero_iff kL p q).mp h0)
      have hq_not_max : (q : A) ∉ IsLocalRing.maximalIdeal A := by
        intro hmem
        apply hq_kL_ne
        have h0 : IsLocalRing.residue A (q : A) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
        simpa using h0
      rw [A.valuation_lt_one_iff] at hq_not_max
      have hle : A.valuation (q : L) ≤ 1 := (A.valuation_le_one_iff (q : L)).mpr (natCast_mem A q)
      exact le_antisymm hle (le_of_not_gt hq_not_max)
    have hq_L_ne : (q : L) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hq_val_one
      exact zero_ne_one hq_val_one
    have hτ_eq_one : τ.1 = 1 := by
      ext x
      let y : L := (q : L)⁻¹ * ∑ j ∈ Finset.range q, (τ.1 ^ j) x
      have hτy : τ.1 y = y := by
        dsimp [y]
        rw [map_mul, map_inv₀, map_natCast, map_sum]
        congr 1
        have hsum_shift : ∑ j ∈ Finset.range q, τ.1 ((τ.1 ^ j) x) =
            ∑ j ∈ Finset.range q, (τ.1 ^ (j + 1)) x :=
          Finset.sum_congr rfl fun j _ => by simp [pow_succ', AlgEquiv.mul_apply]
        rw [hsum_shift]
        have hq_pos : 0 < q := hq.pos
        have h1 : ∑ j ∈ Finset.range q, (τ.1 ^ (j + 1)) x + x =
            ∑ j ∈ Finset.range (q + 1), (τ.1 ^ j) x := by
          rw [Finset.sum_range_succ', pow_zero]
          rfl
        have h2 : ∑ j ∈ Finset.range (q + 1), (τ.1 ^ j) x =
            (∑ j ∈ Finset.range q, (τ.1 ^ j) x) + x := by
          rw [Finset.sum_range_succ, hτ_pow_q]
          rfl
        exact add_right_cancel (h1.trans h2)
      let z : L := x - y
      have hτj_y : ∀ j : ℕ, (τ.1 ^ j) y = y := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih => simp [pow_succ', AlgEquiv.mul_apply, ih, hτy]
      have hqz : (q : L) * z = ∑ j ∈ Finset.range q, (z - (τ.1 ^ j) z) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hsum_z : ∑ j ∈ Finset.range q, (τ.1 ^ j) z = 0 := by
          have h1 : ∑ j ∈ Finset.range q, (τ.1 ^ j) z =
              (∑ j ∈ Finset.range q, (τ.1 ^ j) x) - (∑ j ∈ Finset.range q, y) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp [z]
            rw [map_sub, hτj_y j]
          rw [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          dsimp [y]
          rw [← mul_assoc, mul_inv_cancel₀ hq_L_ne, one_mul, sub_self]
        rw [hsum_z, sub_zero]
      have hz0 : z = 0 := by
        by_contra hz_ne
        have hvz_pos : 0 < A.valuation z :=
          zero_lt_iff.mpr ((Valuation.ne_zero_iff A.valuation).mpr hz_ne)
        have hterm_lt : ∀ j ∈ Finset.range q, A.valuation (z - (τ.1 ^ j) z) < A.valuation z := by
          intro j _
          have hmem : τ.1 ^ j ∈ P := P.pow_mem τ.2 j
          have h1 : z - (τ.1 ^ j) z = -((τ.1 ^ j) z - z) := by ring
          rw [h1, Valuation.map_neg]
          exact hmem z hz_ne
        have hsum_lt : A.valuation (∑ j ∈ Finset.range q, (z - (τ.1 ^ j) z)) < A.valuation z :=
          val_sum_lt_of_forall_lt A (Finset.range q) _ hvz_pos hterm_lt
        rw [← hqz, map_mul, hq_val_one, one_mul] at hsum_lt
        exact lt_irrefl _ hsum_lt
      have hxy : x = y := sub_eq_zero.mp hz0
      rw [hxy, hτy]
      rfl
    have hτ1 : τ = 1 := Subtype.ext hτ_eq_one
    rw [hτ1, orderOf_one] at hord_τ
    exact hq.ne_one hord_τ.symm
  exact ⟨I, P, hIN, hPN, hPI, hP_pgroup, hSolv_quotP, hSolv_quotI⟩


/-- **Headline Target 3B.2 Theorem 4 — Unconditional Pro-Solvability of Every Henselian Valued Field
with Finite Residue Field (Closing Wave 9's Honest Paper Boundary 100% Inside Lean!):**
Every Henselian valued field `(F, vF)` (arbitrary value group `ΓF`, zero discreteness assumption!)
whose residue field `IsLocalRing.ResidueField (ValRing vF)` is finite of prime characteristic `p`
is unconditionally **pro-solvable** (`IsProSolvableField F`): every finite Galois extension `L / F`
has solvable Galois group `Gal(L / F)`!

Applies simultaneously with ZERO external ramification hypotheses to:
- $H = \mathbb{F}_p(t)^h$,
- $K_0 = \mathbb{F}_p((t))$,
- ALL nonstandard / higher-rank Henselian valued fields $H^*$ with finite residue field, AND
- mixed-characteristic Henselian fields ($\mathbb{Q}_p$, $\mathbb{Q}_p^h$, etc.)! -/
theorem isProSolvableField_of_henselian_finite_residue
    {F : Type u} [Field F] {ΓF : Type v} [LinearOrderedCommGroupWithZero ΓF]
    (vF : Valuation F ΓF) [HenselianLocalRing (ValRing vF)]
    (p : ℕ) [Fact p.Prime]
    [Finite (IsLocalRing.ResidueField (ValRing vF))]
    [CharP (IsLocalRing.ResidueField (ValRing vF)) p] :
    IsProSolvableField F := by
  refine isProSolvableField_of_ramification_tower F p (fun L _ _ _ _ => ?_)
  obtain ⟨A, hA⟩ := exists_valSubring_lyingOver vF L
  exact hilbert_ramification_tower_of_invariant_valSubring vF p A hA
    (henselian_galois_valSubring_invariant vF A hA)

/-- **Headline Target 3B.2 Theorem 5 — Fully Internalized Valuation-Theoretic $A_5$ 3-Branch Galois
Disjunction Transfer (ZERO External Ramification Hypotheses, Pure Kernel Proof!):**
Over EVERY Henselian valued field `(F, vF)` (arbitrary rank `ΓF`) with finite residue field of
prime characteristic `p` (simultaneously $H$, $K_0$, AND every $H^*$!), EVERY finite Galois fiber
`L / F` with decomposition homomorphism `ρ : Gal(L / F) →* A₅` splits unconditionally in at least
one of the three maximal quotient covers `A₅ ⧸ A₄` (index 5), `A₅ ⧸ D₁₀` (index 6), or
`A₅ ⧸ S₃` (index 10)! -/
theorem A5_henselian_finite_residue_three_branch_disj_transfer
    {F : Type u} [Field F] {ΓF : Type v} [LinearOrderedCommGroupWithZero ΓF]
    (vF : Valuation F ΓF) [HenselianLocalRing (ValRing vF)]
    (p : ℕ) [Fact p.Prime]
    [Finite (IsLocalRing.ResidueField (ValRing vF))]
    [CharP (IsLocalRing.ResidueField (ValRing vF)) p] :
    let M : Fin 3 → Subgroup (alternatingGroup (Fin 5)) := ![A5_M1, A5_M2, A5_M3]
    ∀ (L : Type u) [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
      (ρ : (L ≃ₐ[F] L) →* alternatingGroup (Fin 5)),
      ∃ i : Fin 3,
        (∃ g : alternatingGroup (Fin 5),
          ρ.range ≤ Subgroup.map (MulAut.conj g).toMonoidHom (M i)) ∧
        (∃ c : alternatingGroup (Fin 5) ⧸ M i, ∀ σ : L ≃ₐ[F] L, ρ σ • c = c) := by
  intro M L _ _ _ _ ρ
  exact A5_proSolvable_three_branch_disj_transfer.{u, 0, 0}.2
    (isProSolvableField_of_henselian_finite_residue vF p) L ρ

end HilbertRamificationInternalization

end MVLean.Research.LaurentDecidability.W10Sigma3CurvesCI
