import MVLean.Research.LaurentDecidability.W10RCritEFGame

/-!
# Dreamer Wave 10 Deep EF & Wild-Predicate Scratch Theorems (`DreamerW10EFDeep.lean`)

Standalone, completely proved (standard axioms only, default heartbeats) Lean 4 formalization of the Wave 10
Dreamer follow-up discoveries attacking the open Frontier A EF back-and-forth gap
flagged in `Wave10/rcrit_ef_game/REPORT.md`:

1. **All-Prime Pure-Ring Universal `E_n`-Invariance Under `T_p` (`EnRel_prime_Tp_iff`,
   `EnRel_critStep2_iff`, `EnRel_critStep2_iter_iff`):**
   In ANY char-`p` commutative ring `R`, for `s ^ p = b`, `b ^ p = 0`, `a * (1 - s ^ (p - 1)) = b`,
   and EVERY `n ≥ 2`:
     `(∃ U : R, U ^ (p ^ n) = a * (1 + U)) ↔ (∃ U₀ : R, U₀ ^ (p ^ n) = b * (1 + U₀))`.
   Proof: 3-line pure ring shift `U = U₀ - s ^ (p - 1) * (1 + U₀)` (using `(s ^ (p - 1)) ^ (p ^ n) = 0`).

2. **Closing the Open `(T-depth = ∞, EnRel 2)` Mixed-Type Gap (`RCritUltra_R1Ultra_Zchain_EnRel2_match`):**
   BOTH `R1Ultra 2` AND `RCritUltra 2` realize:
   - Full `ℤ`-indexed `CritStep2Rel`-chains with `EnRel 2` TRUE at EVERY node (and in fact every `n ≥ 2`
     realized at depth 0!);
   - Every finite `ExactCritDepth2 _ d` paired with `EnRel 2` TRUE!

3. **Infinite Vertical `2^N`-Root Tower EF Matching (`RCritUltra_R1Ultra_vertical_tower_match`):**
   Upgrades `RCritUltra_matches_R1Ultra_IInf_2tuple_type` from a 2-tuple `(u₁, t₁)` to the ENTIRE
   infinite vertical `2^N`-root tower `(aN, bN, dN)` (`N ≥ 1`) inside `RCritUltra 2` matching
   `(uN, tN, δN)` (`N ≥ 1`) inside `R1Ultra 2` with the exact simultaneous denominator-free ring laws:
   - `aN N * (dN N + bN N) = bN N * dN N` for ALL `N ≥ 1`;
   - `(aN (N + 1)) ^ 2 = aN N`, `(bN (N + 1)) ^ 2 = bN N`, `(dN (N + 1)) ^ 2 = dN N` for ALL `N ≥ 1`;
   - `aN 1` on a full `ℤ`-chain, `bN 1` non-split `IsInvPElem 2`, `aN 1 - bN 1 ∈ IInf \ {0}`, both `¬ EnRel 2`;
   - `aN 2` splits layer-1 `z₀ ^ 2 + aN 2 * z₀ = 1` in BOTH ultrapowers!

4. **Pure-Ring `T²` Law for `E_{2,3}` & Exact `E_{n, m}` Divisibility Sharpness (`critStep2_sq_E23_pureRing`,
   `two_pow_sub_one_dvd_iff_top_odd`, `E35_explicit_witness_R1Quot`):**
   - For `r ^ 2 = s`, `s ^ 2 = b`, `b ^ 2 = 0` in char 2, `T(T(b)) = b * (1 + r ^ 3)` and
     `r ^ 4 = T(T(b)) * (1 + r ^ 3)` (`E_{2,3}` holds automatically at `CritStep2Rel`-depth `≥ 2`).
   - For odd `1 ≤ m ≤ 2 ^ n - 1`, `(2 ^ n - 1) ∣ (2 ^ n + m - 1) ↔ m = 2 ^ n - 1` (the exact arithmetic
     reason `E_{n, m}` reflects under `asExtEmbed 2` for all odd `m < 2 ^ n - 1`, breaking only at
     pure iterated `wp_{2^n}` `m = 2 ^ n - 1`).
   - Explicit witness `b = t^{1/2} + t^{13/16}` solving `E_{3,5}` in `R1Quot 2` with `U = t^{1/16}`.
-/

noncomputable section

namespace MVLean.Research.Wave10.Dreamer.EFDeep

open MVLean.Research.LaurentDecidability.BoundedASOverR1
open MVLean.Research.LaurentDecidability.HeisenbergPerfectR1
open MVLean.Research.LaurentDecidability.R1UnitFilterDepth3
open MVLean.Research.LaurentDecidability.R1AntiHahn
open MVLean.Research.LaurentDecidability.W7R1Completeness
open MVLean.Research.LaurentDecidability.W8R1NonAPF
open MVLean.Research.LaurentDecidability.W9RCritAcidTest
open MVLean.Research.LaurentDecidability.W10RCritEFGame

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : CharP (R1Quot 2) 2 := R1Quot_charP 2

/-! ## Section 1: All-Prime Pure-Ring Universal `E_n`-Invariance Under `T_p` -/

/-- Helper: for any prime `p` and `n ≥ 2`, `p ≤ (p - 1) * p ^ (n - 1)`. -/
private theorem prime_le_pred_mul_pow_pred {p n : ℕ} (hp : Nat.Prime p) (hn : 2 ≤ n) :
    p ≤ (p - 1) * p ^ (n - 1) := by
  have hp2 : 2 ≤ p := hp.two_le
  have h1 : 1 ≤ p - 1 := by omega
  have h2 : p ≤ p ^ (n - 1) := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (n - 1) := Nat.pow_le_pow_right hp.pos (by omega)
  calc p = 1 * p := (one_mul p).symm
    _ ≤ (p - 1) * p ^ (n - 1) := Nat.mul_le_mul h1 h2

/-- Helper: in any commutative ring `R`, if `s ^ p = b` and `b ^ p = 0`, then
`(s ^ (p - 1)) ^ (p ^ n) = 0` for every prime `p` and `n ≥ 2`. -/
theorem nilpotent_pred_pow_prime_pow {R : Type*} [CommRing R] {p n : ℕ}
    (hp : Nat.Prime p) (hn : 2 ≤ n) {b s : R} (hs : s ^ p = b) (hb : b ^ p = 0) :
    (s ^ (p - 1)) ^ (p ^ n) = 0 := by
  have hexp : (p - 1) * p ^ n = p * ((p - 1) * p ^ (n - 1)) := by
    have hsplit : p ^ n = p * p ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
    rw [hsplit]; ring
  rw [← pow_mul, hexp, pow_mul, hs]
  have hle := prime_le_pred_mul_pow_pred hp hn
  rw [show (p - 1) * p ^ (n - 1) = p + ((p - 1) * p ^ (n - 1) - p) by omega,
      pow_add, hb, zero_mul]

/-- Helper: in any commutative ring `R`, if `s ^ p = b` and `b ^ p = 0`, then `1 - s ^ (p - 1)` is a unit
(since `(s ^ (p - 1)) ^ (p ^ 2) = 0`, in fact `s ^ (p ^ 2) = 0`). -/
theorem isUnit_one_sub_pow_pred {R : Type*} [CommRing R] {p : ℕ}
    (hp : Nat.Prime p) {b s : R} (hs : s ^ p = b) (hb : b ^ p = 0) :
    IsUnit (1 - s ^ (p - 1)) := by
  have hnil : IsNilpotent (s ^ (p - 1)) :=
    ⟨p ^ 2, nilpotent_pred_pow_prime_pow hp le_rfl hs hb⟩
  have hnil' : IsNilpotent (-s ^ (p - 1)) := hnil.neg
  simpa [sub_eq_add_neg] using hnil'.isUnit_one_add

/-- **THEOREM 1A (All-Prime Pure-Ring Universal `E_n`-Invariance Under `T_p`):**
In ANY characteristic-`p` commutative ring `R` (`p` prime), if `s ^ p = b`, `b ^ p = 0`, and
`a * (1 - s ^ (p - 1)) = b` (i.e. `a = T_p(b)`), then for EVERY `n ≥ 2`:
`(∃ U : R, U ^ (p ^ n) = a * (1 + U)) ↔ (∃ U₀ : R, U₀ ^ (p ^ n) = b * (1 + U₀))`! -/
theorem EnRel_prime_Tp_iff {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    {n : ℕ} (hn : 2 ≤ n) {b s a : R} (hs : s ^ p = b) (hb : b ^ p = 0)
    (ha : a * (1 - s ^ (p - 1)) = b) :
    (∃ U : R, U ^ (p ^ n) = a * (1 + U)) ↔ (∃ U₀ : R, U₀ ^ (p ^ n) = b * (1 + U₀)) := by
  have hp : Nat.Prime p := Fact.out
  have hnil : (s ^ (p - 1)) ^ (p ^ n) = 0 := nilpotent_pred_pow_prime_pow hp hn hs hb
  obtain ⟨u, hu⟩ := isUnit_one_sub_pow_pred hp hs hb
  constructor
  · rintro ⟨U, hU⟩
    -- Set `U₀ := U + u⁻¹ * s^(p-1) * (1 + U)` so `1 + U₀ = u⁻¹ * (1 + U)`, i.e. `(1 - s^(p-1)) * (1 + U₀) = 1 + U`!
    refine ⟨U + (↑u⁻¹ : R) * s ^ (p - 1) * (1 + U), ?_⟩
    have hpow : (U + (↑u⁻¹ : R) * s ^ (p - 1) * (1 + U)) ^ (p ^ n) = U ^ (p ^ n) := by
      rw [add_pow_char_pow (R := R) (p := p), mul_pow, mul_pow, hnil, mul_zero, zero_mul, add_zero]
    rw [hpow, hU]
    have h1 : (1 - s ^ (p - 1)) * (1 + (U + (↑u⁻¹ : R) * s ^ (p - 1) * (1 + U))) = 1 + U := by
      have hu1 : (1 - s ^ (p - 1)) * (↑u⁻¹ : R) = 1 := by rw [← hu]; exact Units.mul_inv u
      calc (1 - s ^ (p - 1)) * (1 + (U + (↑u⁻¹ : R) * s ^ (p - 1) * (1 + U)))
          = (1 - s ^ (p - 1)) * (1 + U) + ((1 - s ^ (p - 1)) * (↑u⁻¹ : R)) * s ^ (p - 1) * (1 + U) := by ring
        _ = (1 - s ^ (p - 1)) * (1 + U) + 1 * s ^ (p - 1) * (1 + U) := by rw [hu1]
        _ = 1 + U := by ring
    calc a * (1 + U)
        = a * ((1 - s ^ (p - 1)) * (1 + (U + (↑u⁻¹ : R) * s ^ (p - 1) * (1 + U)))) := by rw [h1]
      _ = (a * (1 - s ^ (p - 1))) * (1 + (U + (↑u⁻¹ : R) * s ^ (p - 1) * (1 + U))) := by ring
      _ = b * (1 + (U + (↑u⁻¹ : R) * s ^ (p - 1) * (1 + U))) := by rw [ha]
  · rintro ⟨U₀, hU₀⟩
    -- Set `U := U₀ - s^(p-1) * (1 + U₀)` so `1 + U = (1 - s^(p-1)) * (1 + U₀)`!
    refine ⟨U₀ - s ^ (p - 1) * (1 + U₀), ?_⟩
    have hpow : (U₀ - s ^ (p - 1) * (1 + U₀)) ^ (p ^ n) = U₀ ^ (p ^ n) := by
      rw [sub_pow_char_pow (R := R) (p := p), mul_pow, hnil, zero_mul, sub_zero]
    rw [hpow, hU₀]
    have h1 : 1 + (U₀ - s ^ (p - 1) * (1 + U₀)) = (1 - s ^ (p - 1)) * (1 + U₀) := by ring
    rw [h1, ← mul_assoc, ha]

/-- **COROLLARY 1B (Char-2 `CritStep2Rel` Universal `EnRel`-Invariance):**
In ANY char-2 commutative ring `R`, if `b ^ 2 = 0` and `CritStep2Rel R b a`, then
`EnRel n R a ↔ EnRel n R b` for EVERY `n ≥ 2`! -/
theorem EnRel_critStep2_iff {R : Type*} [CommRing R] [CharP R 2]
    {n : ℕ} (hn : 2 ≤ n) {b a : R} (hb : b ^ 2 = 0) (hT : CritStep2Rel R b a) :
    EnRel n R a ↔ EnRel n R b := by
  obtain ⟨s, hs, rfl⟩ := hT
  have hchar2 : ∀ x : R, x + x = 0 := fun x => by
    have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
    linear_combination x * h2
  have hsub : ∀ x y : R, x - y = x + y := fun x y => by
    have := hchar2 y; linear_combination -this
  have ha : b * (1 + s) * (1 - s ^ (2 - 1)) = b := by
    simp only [Nat.reduceSub, pow_one, hsub]
    calc b * (1 + s) * (1 + s)
        = b * (1 + (s + s) + s ^ 2) := by ring
      _ = b * (1 + 0 + b) := by rw [hchar2 s, hs]
      _ = b + b ^ 2 := by ring
      _ = b := by rw [hb, add_zero]
  exact EnRel_prime_Tp_iff hn hs hb ha

/-- **COROLLARY 1C (`critStep2` Iteration Preserves & Reflects `EnRel n` on `R1Quot 2`):**
For every `n ≥ 2`, `d : ℕ`, and `b ∈ IsInvPElem 2 (R1Quot 2)`:
`EnRel n (R1Quot 2) ((critStep2)^[d] b) ↔ EnRel n (R1Quot 2) b`! -/
theorem EnRel_critStep2_iter_iff {n : ℕ} (hn : 2 ≤ n) {b : R1Quot 2}
    (hb : IsInvPElem 2 (R1Quot 2) b) (d : ℕ) :
    EnRel n (R1Quot 2) ((critStep2)^[d] b) ↔ EnRel n (R1Quot 2) b := by
  have hiter_inv : ∀ k, IsInvPElem 2 (R1Quot 2) ((critStep2)^[k] b) := by
    intro k; induction k with
    | zero => exact hb
    | succ k ih => rw [Function.iterate_succ_apply']; exact critStep2_isInv2 ih
  induction d with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hT : CritStep2Rel (R1Quot 2) ((critStep2)^[k] b) (critStep2 ((critStep2)^[k] b)) :=
      (critStep2_iff_rel (hiter_inv k)).mpr rfl
    exact (EnRel_critStep2_iff hn (hiter_inv k).2.1 hT).trans ih

/-! ## Section 2: Closing the Open `(T-depth = ∞, EnRel 2)` Mixed-Type Gap -/

private theorem monomR1_isZInvP_inv_pow (p n : ℕ) :
    IsZInvP p (1 / (p : ℚ) ^ n) :=
  ⟨1, n, by simp⟩

private theorem isInvPElem2_mul_unit {R : Type*} [CommRing R] {a u : R}
    (ha : IsInvPElem 2 R a) (hu : IsUnit u) : IsInvPElem 2 R (a * u) := by
  obtain ⟨v, rfl⟩ := hu
  refine ⟨fun h0 => ha.1 (by
      have h1 : a * (↑v : R) * (↑v⁻¹ : R) = 0 := by rw [h0, zero_mul]
      simpa [mul_assoc] using h1),
    by rw [mul_pow, ha.2.1, zero_mul], fun y hy => ?_⟩
  obtain ⟨q, hq⟩ := ha.2.2 y hy
  exact ⟨(↑v⁻¹ : R) * q, by rw [hq]; calc a * q = a * ((↑v : R) * (↑v⁻¹ : R)) * q := by simp
    _ = a * (↑v : R) * ((↑v⁻¹ : R) * q) := by ring⟩

private theorem invOneAddMonom_mul_two_local (M : ℕ) :
    invOneAddMonom 2 M *
      (1 + monomR1 2 (1 / (2 : ℚ) ^ M) (by positivity) (monomR1_isZInvP_inv_pow 2 M)) = 1 := by
  have h := invOneAddMonom_mul 2 M
  have hm : monomR1 2 (1 / ((2 : ℕ) : ℚ) ^ M) (by positivity) (monomR1_isZInvP_inv_pow 2 M) =
      monomR1 2 (1 / (2 : ℚ) ^ M) (by positivity) (monomR1_isZInvP_inv_pow 2 M) := by
    unfold monomR1; rw [mkR1_eq_iff]; simp only [Nat.cast_ofNat]; exact truncEq_refl _
  simpa only [hm] using h

private theorem isInvPElem_R1Ultra_of_coord (f : ℕ → R1Quot 2)
    (hf : ∀ k, IsInvPElem 2 (R1Quot 2) (f k)) :
    IsInvPElem 2 (R1Ultra 2) (f : R1Ultra 2) := by
  refine ⟨fun h0 => ?_, Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun k => (hf k).2.1), ?_⟩
  · obtain ⟨k, hk⟩ := (Filter.Germ.coe_eq.mp h0).exists; exact (hf k).1 hk
  · intro y hy
    obtain ⟨fy, rfl⟩ := Quotient.exists_rep y
    have hev := Filter.Germ.coe_eq.mp hy
    have hdiv : ∀ k, (fy k) ^ 2 = 0 → ∃ q, fy k = f k * q := fun k h => (hf k).2.2 (fy k) h
    classical
    let qSeq : ℕ → R1Quot 2 := fun k => if h : (fy k) ^ 2 = 0 then Classical.choose (hdiv k h) else 0
    refine ⟨(qSeq : R1Ultra 2), Filter.Germ.coe_eq.mpr (hev.mono fun k hk => ?_)⟩
    have hk' : (fy k) ^ 2 = 0 := hk
    dsimp only [qSeq]; rw [dite_eq_left hk']; exact Classical.choose_spec (hdiv k hk')

private theorem isInvPElem_RCritUltra_of_coord (f : ℕ → RCrit 2)
    (hf : ∀ k, IsInvPElem 2 (RCrit 2) (f k)) :
    IsInvPElem 2 (RCritUltra 2) (f : RCritUltra 2) := by
  refine ⟨fun h0 => ?_, Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun k => (hf k).2.1), ?_⟩
  · obtain ⟨k, hk⟩ := (Filter.Germ.coe_eq.mp h0).exists; exact (hf k).1 hk
  · intro y hy
    obtain ⟨fy, rfl⟩ := Quotient.exists_rep y
    have hev := Filter.Germ.coe_eq.mp hy
    have hdiv : ∀ k, (fy k) ^ 2 = 0 → ∃ q, fy k = f k * q := fun k h => (hf k).2.2 (fy k) h
    classical
    let qSeq : ℕ → RCrit 2 := fun k => if h : (fy k) ^ 2 = 0 then Classical.choose (hdiv k h) else 0
    refine ⟨(qSeq : RCritUltra 2), Filter.Germ.coe_eq.mpr (hev.mono fun k hk => ?_)⟩
    have hk' : (fy k) ^ 2 = 0 := hk
    dsimp only [qSeq]; rw [dite_eq_left hk']; exact Classical.choose_spec (hdiv k hk')

private theorem toRCrit0_isInvPElem {u : R1Quot 2} (hu : IsInvPElem 2 (R1Quot 2) u) :
    IsInvPElem 2 (RCrit 2) (toRCrit 2 0 u) := by
  refine ⟨fun h0 => hu.1 (toRCrit_injective 2 0 (by rw [map_zero]; exact h0)),
    by rw [← map_pow, hu.2.1, map_zero], fun y hy => ?_⟩
  obtain ⟨m, v, rfl⟩ := exists_toRCrit 2 y
  have h1 : toRCrit 2 0 u = toRCrit 2 m (asExtIter 2 m u) := by
    change mkRCrit 2 0 _ = mkRCrit 2 m _; rw [mkRCrit_eq_iff]
    exact ⟨m, Nat.zero_le m, le_rfl, by simp [asExtIter_zero]⟩
  rw [h1, toRCrit_preserves_dvd]
  have hv0 : v ^ 2 = 0 := toRCrit_injective 2 m (by rw [map_pow, hy, map_zero])
  have hinvK : IsInvPElem 2 (R1Quot 2) (asExtIter 2 m u) := by
    clear hy hv0 h1; induction m with
    | zero => exact hu
    | succ k ih => rw [asExtIter_succ]; exact asExtEmbed_preserves_isInv2 ih
  exact hinvK.2.2 v hv0

/-- **HEADLINE THEOREM 2 (Closing the Open `(T-depth = ∞, EnRel 2)` Mixed-Type Gap!):**
Directly closes the open mixed-type question flagged in `Wave10/rcrit_ef_game/REPORT.md` (Section 3):
BOTH `R1Ultra 2` AND `RCritUltra 2` realize:
1. Full `ℤ`-indexed `CritStep2Rel`-chains whose EVERY node satisfies `IsInvPElem 2` AND **`EnRel 2`**!
2. Every finite `ExactCritDepth2 _ d x` paired with **`EnRel 2 _ x`**! -/
theorem RCritUltra_R1Ultra_Zchain_EnRel2_match :
    -- (1) Full ℤ-indexed CritStep2Rel-chain with EnRel 2 TRUE at EVERY node in BOTH ultrapowers:
    ((∃ ch : ℤ → R1Ultra 2,
        (∀ m, IsInvPElem 2 (R1Ultra 2) (ch m)) ∧
        (∀ m, CritStep2Rel (R1Ultra 2) (ch m) (ch (m + 1))) ∧
        (∀ m, EnRel 2 (R1Ultra 2) (ch m))) ∧
     (∃ ch : ℤ → RCritUltra 2,
        (∀ m, IsInvPElem 2 (RCritUltra 2) (ch m)) ∧
        (∀ m, CritStep2Rel (RCritUltra 2) (ch m) (ch (m + 1))) ∧
        (∀ m, EnRel 2 (RCritUltra 2) (ch m)))) ∧
    -- (2) Every finite T-depth d ∈ ℕ paired with EnRel 2 TRUE in BOTH ultrapowers:
    (∀ d : ℕ,
      (∃ x : R1Ultra 2, ExactCritDepth2 (R1Ultra 2) d x ∧ EnRel 2 (R1Ultra 2) x) ∧
      (∃ x : RCritUltra 2, ExactCritDepth2 (RCritUltra 2) d x ∧ EnRel 2 (RCritUltra 2) x)) := by
  set α0 : R1Quot 2 := alpha0R1 2
  set t12 : R1Quot 2 := monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (monomR1_isZInvP_inv_pow 2 1)
  set t18 : R1Quot 2 := monomR1 2 (1 / (2 : ℚ) ^ 3) (by positivity) (monomR1_isZInvP_inv_pow 2 3)
  have hα0_eq : α0 = t12 * invOneAddMonom 2 3 := by
    dsimp only [α0, t12]; unfold alpha0R1 phiNWitnessR1; congr 1
  have ht12_inv : IsInvPElem 2 (R1Quot 2) t12 := by
    have h := dyadicFixedPt_isInv2 ∅ (fun _ hm => (Finset.notMem_empty _ hm).elim)
    have heq : dyadicFixedPt ∅ (fun _ hm => (Finset.notMem_empty _ hm).elim) = t12 := by
      unfold dyadicFixedPt dyadicW; simp [t12]
    rwa [heq] at h
  have hα0_inv : IsInvPElem 2 (R1Quot 2) α0 :=
    hα0_eq ▸ isInvPElem2_mul_unit ht12_inv (isUnit_iff_exists_inv.mpr ⟨1 + t18, invOneAddMonom_mul_two_local 3⟩)
  have hα0_En : EnRel 2 (R1Quot 2) α0 := by
    refine ⟨t18, ?_⟩
    rw [show (2 : ℕ) ^ 2 = 4 by rfl]
    have ht18_4 : t18 ^ 4 = t12 := by
      dsimp only [t18, t12]; unfold monomR1
      rw [← mkR1_pow, mkR1_eq_iff]; intro q _; unfold tQ
      rw [HahnSeries.single_pow, one_pow]; norm_num
    rw [ht18_4, hα0_eq, mul_assoc, invOneAddMonom_mul_two_local 3, mul_one]
  have hα0_ns_rcrit : ¬ SplitIsInv2 (RCrit 2) (toRCrit 2 0 α0) := by
    rintro ⟨_, z, hz⟩; exact RCrit_alpha0_not_split 2 ⟨z, by simpa [pow_one] using hz⟩
  have hα0_ns_r1 : ¬ SplitIsInv2 (R1Quot 2) α0 := by
    rintro ⟨_, z, hz⟩
    exact hα0_ns_rcrit ⟨toRCrit0_isInvPElem hα0_inv, toRCrit 2 0 z,
      by rw [← map_pow, ← map_mul, ← map_sub, hz, map_one]⟩
  have hiter_inv : ∀ k, IsInvPElem 2 (R1Quot 2) ((critStep2)^[k] α0) := by
    intro k; induction k with
    | zero => exact hα0_inv
    | succ k ih => rw [Function.iterate_succ_apply']; exact critStep2_isInv2 ih
  have hiter_step : ∀ k, CritStep2Rel (R1Quot 2) ((critStep2)^[k] α0) ((critStep2)^[k + 1] α0) := by
    intro k; rw [Function.iterate_succ_apply']; exact (critStep2_iff_rel (hiter_inv k)).mpr rfl
  have hiter_En : ∀ k, EnRel 2 (R1Quot 2) ((critStep2)^[k] α0) :=
    fun k => (EnRel_critStep2_iter_iff le_rfl hα0_inv k).mpr hα0_En
  -- Define shifted diagonal sequence `seqR m k := (critStep2)^[(m + k).toNat] α0` (for `0 ≤ m + k`)!
  let idx (m : ℤ) (k : ℕ) : ℕ := (m + (k : ℤ)).toNat
  let seqR (m : ℤ) (k : ℕ) : R1Quot 2 := (critStep2)^[idx m k] α0
  let chR (m : ℤ) : R1Ultra 2 := (seqR m : R1Ultra 2)
  let chC (m : ℤ) : RCritUltra 2 := ((fun k => toRCrit 2 0 (seqR m k)) : RCritUltra 2)
  constructor
  · constructor
    · refine ⟨chR, fun m => isInvPElem_R1Ultra_of_coord _ fun k => hiter_inv (idx m k), ?_, ?_⟩
      · intro m
        classical
        let sSeq : ℕ → R1Quot 2 := fun k => Classical.choose (hiter_step (idx m k))
        refine ⟨(sSeq : R1Ultra 2), ?_, ?_⟩
        · apply Filter.Germ.coe_eq.mpr
          filter_upwards [Filter.Eventually.of_forall fun _ : ℕ => trivial] with k _
          exact (Classical.choose_spec (hiter_step (idx m k))).1
        · apply Filter.Germ.coe_eq.mpr
          filter_upwards [eventually_ge_omegaUltra m.natAbs] with k hk
          have hidx : idx (m + 1) k = idx m k + 1 := by dsimp only [idx]; omega
          dsimp only [seqR]; rw [hidx]
          exact (Classical.choose_spec (hiter_step (idx m k))).2
      · intro m
        classical
        let uSeq : ℕ → R1Quot 2 := fun k => Classical.choose (hiter_En (idx m k))
        refine ⟨(uSeq : R1Ultra 2), Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun k => ?_)⟩
        exact Classical.choose_spec (hiter_En (idx m k))
    · refine ⟨chC, fun m => isInvPElem_RCritUltra_of_coord _ fun k => toRCrit0_isInvPElem (hiter_inv (idx m k)), ?_, ?_⟩
      · intro m
        classical
        let sSeq : ℕ → RCrit 2 := fun k => toRCrit 2 0 (Classical.choose (hiter_step (idx m k)))
        refine ⟨(sSeq : RCritUltra 2), ?_, ?_⟩
        · apply Filter.Germ.coe_eq.mpr
          filter_upwards [Filter.Eventually.of_forall fun _ : ℕ => trivial] with k _
          change (toRCrit 2 0 (Classical.choose (hiter_step (idx m k)))) ^ 2 = toRCrit 2 0 (seqR m k)
          rw [← map_pow]
          exact congrArg (toRCrit 2 0) (Classical.choose_spec (hiter_step (idx m k))).1
        · apply Filter.Germ.coe_eq.mpr
          filter_upwards [eventually_ge_omegaUltra m.natAbs] with k hk
          have hidx : idx (m + 1) k = idx m k + 1 := by dsimp only [idx]; omega
          change toRCrit 2 0 (seqR (m + 1) k) =
            toRCrit 2 0 (seqR m k) * (1 + toRCrit 2 0 (Classical.choose (hiter_step (idx m k))))
          dsimp only [seqR]; rw [hidx, ← map_one (toRCrit 2 0), ← map_add, ← map_mul]
          exact congrArg (toRCrit 2 0) (Classical.choose_spec (hiter_step (idx m k))).2
      · intro m
        classical
        let uSeq : ℕ → RCrit 2 := fun k => toRCrit 2 0 (Classical.choose (hiter_En (idx m k)))
        refine ⟨(uSeq : RCritUltra 2), Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun k => ?_)⟩
        change (toRCrit 2 0 (Classical.choose (hiter_En (idx m k)))) ^ (2 ^ 2) =
          toRCrit 2 0 (seqR m k) * (1 + toRCrit 2 0 (Classical.choose (hiter_En (idx m k))))
        rw [← map_pow, Classical.choose_spec (hiter_En (idx m k))]
        simp only [map_mul, map_add, map_one]; rfl
  · intro d
    have hα0_ns_r1U : ¬ SplitIsInv2 (R1Ultra 2) (diagUltra 2 α0) := by
      rintro ⟨_, z, hz⟩; obtain ⟨fz, rfl⟩ := Quotient.exists_rep z
      obtain ⟨k, hk⟩ := (Filter.Germ.coe_eq.mp hz).exists; exact hα0_ns_r1 ⟨hα0_inv, fz k, hk⟩
    have hα0_ns_rcU : ¬ SplitIsInv2 (RCritUltra 2) (diagRCritUltra 2 (toRCrit 2 0 α0)) := by
      rintro ⟨_, z, hz⟩; obtain ⟨fz, rfl⟩ := Quotient.exists_rep z
      obtain ⟨k, hk⟩ := (Filter.Germ.coe_eq.mp hz).exists
      exact hα0_ns_rcrit ⟨toRCrit0_isInvPElem hα0_inv, fz k, hk⟩
    constructor
    · refine ⟨diagUltra 2 ((critStep2)^[d] α0),
        ⟨fun i => diagUltra 2 ((critStep2)^[i.1] α0), rfl, hα0_ns_r1U,
          fun i => isInvPElem_R1Ultra_of_coord _ fun _ => hiter_inv i.1, fun i _ => ?_⟩, ?_⟩
      · obtain ⟨s, hs, hT⟩ := hiter_step i
        exact ⟨diagUltra 2 s, by dsimp only; rw [← map_pow, hs],
          by dsimp only; rw [← map_one (diagUltra 2), ← map_add, ← map_mul, hT]⟩
      · obtain ⟨U, hU⟩ := hiter_En d
        exact ⟨diagUltra 2 U, by rw [← map_pow, hU, map_mul, map_add, map_one]⟩
    · refine ⟨diagRCritUltra 2 (toRCrit 2 0 ((critStep2)^[d] α0)),
        ⟨fun i => diagRCritUltra 2 (toRCrit 2 0 ((critStep2)^[i.1] α0)), rfl, hα0_ns_rcU,
          fun i => isInvPElem_RCritUltra_of_coord _ fun _ => toRCrit0_isInvPElem (hiter_inv i.1), fun i _ => ?_⟩, ?_⟩
      · obtain ⟨s, hs, hT⟩ := hiter_step i
        exact ⟨diagRCritUltra 2 (toRCrit 2 0 s),
          by dsimp only; rw [← map_pow, ← map_pow, hs],
          by dsimp only; rw [← map_one (diagRCritUltra 2), ← map_add, ← map_mul,
              ← map_one (toRCrit 2 0), ← map_add, ← map_mul, hT]⟩
      · obtain ⟨U, hU⟩ := hiter_En d
        exact ⟨diagRCritUltra 2 (toRCrit 2 0 U),
          by rw [← map_pow, ← map_pow, hU]; simp only [map_mul, map_add, map_one]⟩

/-! ## Section 3: Infinite Vertical `2^N`-Root Tower EF Matching (`RCritUltra 2` vs `R1Ultra 2`) -/

private theorem monomR1_two_sq (q : ℚ) (hq : 0 ≤ q) (hz : IsZInvP 2 q) :
    (monomR1 2 q hq hz) ^ 2 = monomR1 2 (2 * q) (by linarith) (by
      obtain ⟨m, k, hm⟩ := hz
      exact ⟨2 * m, k, by push_cast; rw [hm]; ring⟩) := by
  unfold monomR1
  rw [← mkR1_pow, mkR1_eq_iff]; intro r _; unfold tQ
  rw [HahnSeries.single_pow, one_pow, two_mul, two_nsmul]

private theorem isZInvP_vertical_e (N m : ℕ) :
    IsZInvP 2 (1 / (2 : ℚ) ^ N - 3 / (2 : ℚ) ^ (N + m + 3)) := by
  refine ⟨(2 ^ (m + 3) : ℤ) - 3, N + m + 3, ?_⟩
  push_cast
  have hpow : (2 : ℚ) ^ (N + m + 3) = (2 : ℚ) ^ N * (2 : ℚ) ^ (m + 3) := by
    rw [show N + m + 3 = N + (m + 3) by omega, pow_add]
  rw [hpow]; field_simp

private theorem vertical_e_nonneg (N m : ℕ) :
    0 ≤ 1 / (2 : ℚ) ^ N - 3 / (2 : ℚ) ^ (N + m + 3) := by
  have hpow : (2 : ℚ) ^ (N + m + 3) = (2 : ℚ) ^ N * (2 : ℚ) ^ (m + 3) := by
    rw [show N + m + 3 = N + (m + 3) by omega, pow_add]
  have h8 : (8 : ℚ) ≤ (2 : ℚ) ^ (m + 3) := by
    calc (8 : ℚ) = (2 : ℚ) ^ 3 := by norm_num
      _ ≤ (2 : ℚ) ^ (m + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpos : (0 : ℚ) < (2 : ℚ) ^ N := by positivity
  rw [sub_nonneg, hpow, div_le_div_iff₀ (by positivity) hpos]
  nlinarith

private theorem isZInvP_vertical_d (N m : ℕ) :
    IsZInvP 2 (3 / (2 : ℚ) ^ (N + m + 3)) :=
  ⟨3, N + m + 3, by simp⟩

/-- **HEADLINE THEOREM 3 (Infinite Vertical `2^N`-Root Tower EF Matching):**
Upgrades `RCritUltra_matches_R1Ultra_IInf_2tuple_type` from the 2-tuple `(u₁, t₁)` to the ENTIRE
infinite vertical `2^N`-root tower `(aN, bN, dN)` (`N ≥ 1`) in `RCritUltra 2` matching
`(uN, tN, δN)` (`N ≥ 1`) in `R1Ultra 2` simultaneously:
1. Exact denominator-free ring identity `aN N * (dN N + bN N) = bN N * dN N` for ALL `N ≥ 1`;
2. Exact vertical square-root chains `(aN (N + 1)) ^ 2 = aN N`, `(bN (N + 1)) ^ 2 = bN N`,
   `(dN (N + 1)) ^ 2 = dN N` for ALL `N ≥ 1`;
3. Exact `N = 1` 2-tuple type (`aN 1` on `ℤ`-chain, `bN 1` non-split `IsInvPElem 2`,
   `aN 1 - bN 1 ∈ IInf \ {0}`, both `¬ EnRel 2`);
4. Exact `N = 2` layer-1 splitting (`∃ z₀, z₀ ^ 2 + aN 2 * z₀ = 1`) in BOTH ultrapowers! -/
theorem RCritUltra_R1Ultra_vertical_tower_match :
    -- (A) R1Ultra 2 infinite vertical tower `(uN, tN, δN)`:
    (∃ (uN tN δN : ℕ → R1Ultra 2),
      (∀ N, 1 ≤ N → uN N * (δN N + tN N) = tN N * δN N) ∧
      (∀ N, 1 ≤ N → (uN (N + 1)) ^ 2 = uN N ∧ (tN (N + 1)) ^ 2 = tN N ∧ (δN (N + 1)) ^ 2 = δN N) ∧
      (IsInvPElem 2 (R1Ultra 2) (uN 1) ∧ IsInvPElem 2 (R1Ultra 2) (tN 1) ∧
       (∃ ch : ℤ → R1Ultra 2, ch 0 = uN 1 ∧
         (∀ m, IsInvPElem 2 (R1Ultra 2) (ch m)) ∧
         (∀ m, CritStep2Rel (R1Ultra 2) (ch m) (ch (m + 1)))) ∧
       ¬ SplitIsInv2 (R1Ultra 2) (tN 1) ∧
       uN 1 - tN 1 ∈ IInfUltra 2 ∧ uN 1 ≠ tN 1 ∧
       ¬ EnRel 2 (R1Ultra 2) (uN 1) ∧ ¬ EnRel 2 (R1Ultra 2) (tN 1)) ∧
      (∃ z₀ : R1Ultra 2, z₀ ^ 2 + uN 2 * z₀ = 1)) ∧
    -- (B) RCritUltra 2 exact matching infinite vertical tower `(aN, bN, dN)`:
    (∃ (aN bN dN : ℕ → RCritUltra 2),
      (∀ N, 1 ≤ N → aN N * (dN N + bN N) = bN N * dN N) ∧
      (∀ N, 1 ≤ N → (aN (N + 1)) ^ 2 = aN N ∧ (bN (N + 1)) ^ 2 = bN N ∧ (dN (N + 1)) ^ 2 = dN N) ∧
      (IsInvPElem 2 (RCritUltra 2) (aN 1) ∧ IsInvPElem 2 (RCritUltra 2) (bN 1) ∧
       (∃ ch : ℤ → RCritUltra 2, ch 0 = aN 1 ∧
         (∀ m, IsInvPElem 2 (RCritUltra 2) (ch m)) ∧
         (∀ m, CritStep2Rel (RCritUltra 2) (ch m) (ch (m + 1)))) ∧
       ¬ SplitIsInv2 (RCritUltra 2) (bN 1) ∧
       aN 1 - bN 1 ∈ IInfRCritUltra 2 ∧ aN 1 ≠ bN 1 ∧
       ¬ EnRel 2 (RCritUltra 2) (aN 1) ∧ ¬ EnRel 2 (RCritUltra 2) (bN 1)) ∧
      (∃ z₀ : RCritUltra 2, z₀ ^ 2 + aN 2 * z₀ = 1)) := by
  have htN_sq : ∀ N : ℕ,
      (monomR1 2 (1 / (2 : ℚ) ^ (N + 1)) (by positivity) (monomR1_isZInvP_inv_pow 2 (N + 1))) ^ 2 =
       monomR1 2 (1 / (2 : ℚ) ^ N) (by positivity) (monomR1_isZInvP_inv_pow 2 N) := by
    intro N
    rw [monomR1_two_sq]
    unfold monomR1; rw [mkR1_eq_iff]; intro q _; unfold tQ
    have hq : 2 * (1 / (2 : ℚ) ^ (N + 1)) = 1 / (2 : ℚ) ^ N := by rw [pow_succ]; field_simp
    rw [hq]
  have h2tuple := RCritUltra_matches_R1Ultra_IInf_2tuple_type
  have hchar2_r1 : ∀ x : R1Quot 2, x + x = 0 := fun x => by
    have h2 : (2 : R1Quot 2) = 0 := CharP.cast_eq_zero (R1Quot 2) 2
    linear_combination x * h2
  -- Extract layer-1 splitting witness for `toRCrit 2 0 (t^{1/4})`:
  have ht14_split_rcrit : ∃ z₀ : RCrit 2,
      z₀ ^ 2 + toRCrit 2 0 (monomR1 2 (1 / (2 : ℚ) ^ 2) (by positivity) (monomR1_isZInvP_inv_pow 2 2)) * z₀ = 1 :=
    RCrit_t14_splits_first_layer
  constructor
  · -- Part (A): R1Ultra 2
    let tR (N : ℕ) : R1Quot 2 := monomR1 2 (1 / (2 : ℚ) ^ N) (by positivity) (monomR1_isZInvP_inv_pow 2 N)
    let uN (N : ℕ) : R1Ultra 2 := rcritToUltraPow2 (toRCrit 2 0 (tR N))
    let tN (N : ℕ) : R1Ultra 2 := diagUltra 2 (tR N)
    let δN (N : ℕ) : R1Ultra 2 := (fun m : ℕ =>
      monomR1 2 (1 / (2 : ℚ) ^ (N + 2 ^ m)) (by positivity) (monomR1_isZInvP_inv_pow 2 (N + 2 ^ m)) : R1Ultra 2)
    refine ⟨uN, tN, δN, ?_, ?_, h2tuple.1, ?_⟩
    · intro N _
      exact rcritToUltraPow2_u0_ring_formula N
    · intro N _
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [uN, tR]; rw [← map_pow, ← map_pow, htN_sq N]
      · dsimp only [tN, tR]; rw [← map_pow, htN_sq N]
      · dsimp only [δN]
        apply Filter.Germ.coe_eq.mpr
        filter_upwards [Filter.Eventually.of_forall fun _ : ℕ => trivial] with m _
        change (monomR1 2 (1 / (2 : ℚ) ^ (N + 1 + 2 ^ m)) (by positivity)
            (monomR1_isZInvP_inv_pow 2 (N + 1 + 2 ^ m))) ^ 2 =
          monomR1 2 (1 / (2 : ℚ) ^ (N + 2 ^ m)) (by positivity) (monomR1_isZInvP_inv_pow 2 (N + 2 ^ m))
        have hidx : N + 1 + 2 ^ m = N + 2 ^ m + 1 := by omega
        rw [monomR1_two_sq]; unfold monomR1; rw [mkR1_eq_iff]; intro q _; unfold tQ
        have hq : 2 * (1 / (2 : ℚ) ^ (N + 1 + 2 ^ m)) = 1 / (2 : ℚ) ^ (N + 2 ^ m) := by
          rw [hidx, pow_succ]; field_simp
        rw [hq]
    · obtain ⟨z₀, hz₀⟩ := ht14_split_rcrit
      refine ⟨rcritToUltraPow2 z₀, ?_⟩
      dsimp only [uN, tR]
      rw [← map_pow, ← map_mul, ← map_add, hz₀, map_one]
  · -- Part (B): RCritUltra 2
    let tR (N : ℕ) : R1Quot 2 := monomR1 2 (1 / (2 : ℚ) ^ N) (by positivity) (monomR1_isZInvP_inv_pow 2 N)
    let eR (N m : ℕ) : R1Quot 2 :=
      monomR1 2 (1 / (2 : ℚ) ^ N - 3 / (2 : ℚ) ^ (N + m + 3)) (vertical_e_nonneg N m) (isZInvP_vertical_e N m)
    let dR (N m : ℕ) : R1Quot 2 :=
      monomR1 2 (3 / (2 : ℚ) ^ (N + m + 3)) (by positivity) (isZInvP_vertical_d N m) * (1 + eR N m)
    let bR (N m : ℕ) : R1Quot 2 := tR N * (1 + eR N m)
    let aN (N : ℕ) : RCritUltra 2 := diagRCritUltra 2 (toRCrit 2 0 (tR N))
    let bN (N : ℕ) : RCritUltra 2 := ((fun m : ℕ => toRCrit 2 0 (bR N m)) : RCritUltra 2)
    let dN (N : ℕ) : RCritUltra 2 := ((fun m : ℕ => toRCrit 2 0 (dR N m)) : RCritUltra 2)
    have hb1_eq : bN 1 = ((fun m : ℕ => pullbackSeqRCrit (m + 2)) : RCritUltra 2) := by
      apply Filter.Germ.coe_eq.mpr
      filter_upwards [Filter.Eventually.of_forall fun _ : ℕ => trivial] with m _
      dsimp only [bR, tR, eR]; unfold pullbackSeqRCrit pullbackSeqR1
      congr 1
      rw [mul_add, mul_one]; congr 1
      unfold monomR1; rw [← mkR1_mul, mkR1_eq_iff]; intro q _; unfold tQ
      rw [HahnSeries.single_mul_single, one_mul]
      have hq : 1 / (2 : ℚ) ^ 1 + (1 / (2 : ℚ) ^ 1 - 3 / (2 : ℚ) ^ (1 + m + 3)) =
          1 - 3 / (2 : ℚ) ^ (m + 2 + 2) := by
        rw [show 1 + m + 3 = m + 2 + 2 by omega]; ring
      rw [hq]
    have heR_sq : ∀ N m : ℕ, (eR (N + 1) m) ^ 2 = eR N m := by
      intro N m; dsimp only [eR]; rw [monomR1_two_sq]; unfold monomR1; rw [mkR1_eq_iff]; intro q _; unfold tQ
      have hq : 2 * (1 / (2 : ℚ) ^ (N + 1) - 3 / (2 : ℚ) ^ (N + 1 + m + 3)) =
          1 / (2 : ℚ) ^ N - 3 / (2 : ℚ) ^ (N + m + 3) := by
        rw [show N + 1 + m + 3 = (N + m + 3) + 1 by omega, pow_succ, pow_succ]; field_simp
      rw [hq]
    have hmD_sq : ∀ N m : ℕ,
        (monomR1 2 (3 / (2 : ℚ) ^ (N + 1 + m + 3)) (by positivity) (isZInvP_vertical_d (N + 1) m)) ^ 2 =
         monomR1 2 (3 / (2 : ℚ) ^ (N + m + 3)) (by positivity) (isZInvP_vertical_d N m) := by
      intro N m; rw [monomR1_two_sq]; unfold monomR1; rw [mkR1_eq_iff]; intro q _; unfold tQ
      have hq : 2 * (3 / (2 : ℚ) ^ (N + 1 + m + 3)) = 3 / (2 : ℚ) ^ (N + m + 3) := by
        rw [show N + 1 + m + 3 = (N + m + 3) + 1 by omega, pow_succ]; field_simp
      rw [hq]
    have hsq_one_add : ∀ x : R1Quot 2, (1 + x) ^ 2 = 1 + x ^ 2 := fun x => by
      have hx := hchar2_r1 x; linear_combination hx
    refine ⟨aN, bN, dN, ?_, ?_, ?_, ?_⟩
    · intro N _
      apply Filter.Germ.coe_eq.mpr
      filter_upwards [Filter.Eventually.of_forall fun _ : ℕ => trivial] with m _
      rw [← map_add, ← map_mul, ← map_mul]
      congr 1
      -- Coordinatewise ring identity in `R1Quot 2`: `tR N * (dR N m + bR N m) = bR N m * dR N m`!
      set mD := monomR1 2 (3 / (2 : ℚ) ^ (N + m + 3)) (by positivity) (isZInvP_vertical_d N m)
      have hmul_de : mD * eR N m = tR N := by
        dsimp only [mD, eR, tR]; unfold monomR1; rw [← mkR1_mul, mkR1_eq_iff]; intro q _; unfold tQ
        rw [HahnSeries.single_mul_single, one_mul]
        have hq : 3 / (2 : ℚ) ^ (N + m + 3) + (1 / (2 : ℚ) ^ N - 3 / (2 : ℚ) ^ (N + m + 3)) =
            1 / (2 : ℚ) ^ N := by ring
        rw [hq]
      dsimp only [dR, bR]
      have h2t : tR N ^ 2 + tR N ^ 2 = 0 := hchar2_r1 (tR N ^ 2)
      have hsq1 : (1 + eR N m) ^ 2 = 1 + (eR N m) ^ 2 := hsq_one_add (eR N m)
      calc tR N * (mD * (1 + eR N m) + tR N * (1 + eR N m))
          = tR N * mD + tR N * (mD * eR N m) + tR N ^ 2 + tR N ^ 2 * eR N m := by ring
        _ = tR N * mD + (tR N ^ 2 + tR N ^ 2) + tR N * (mD * eR N m) * eR N m := by
            rw [hmul_de]; ring
        _ = tR N * mD * (1 + (eR N m) ^ 2) := by rw [h2t]; ring
        _ = tR N * mD * (1 + eR N m) ^ 2 := by rw [← hsq1]
        _ = tR N * (1 + eR N m) * (mD * (1 + eR N m)) := by ring
    · intro N _
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [aN, tR]; rw [← map_pow, ← map_pow, htN_sq N]
      · dsimp only [bN]
        apply Filter.Germ.coe_eq.mpr
        filter_upwards [Filter.Eventually.of_forall fun _ : ℕ => trivial] with m _
        change (toRCrit 2 0 (bR (N + 1) m)) ^ 2 = toRCrit 2 0 (bR N m)
        rw [← map_pow]; congr 1
        dsimp only [bR]; rw [mul_pow, htN_sq N, hsq_one_add, heR_sq N m]
      · dsimp only [dN]
        apply Filter.Germ.coe_eq.mpr
        filter_upwards [Filter.Eventually.of_forall fun _ : ℕ => trivial] with m _
        change (toRCrit 2 0 (dR (N + 1) m)) ^ 2 = toRCrit 2 0 (dR N m)
        rw [← map_pow]; congr 1
        dsimp only [dR]; rw [mul_pow, hmD_sq N m, hsq_one_add, heR_sq N m]
    · rw [hb1_eq]; exact h2tuple.2
    · obtain ⟨z₀, hz₀⟩ := ht14_split_rcrit
      refine ⟨diagRCritUltra 2 z₀, ?_⟩
      dsimp only [aN, tR]
      rw [← map_pow, ← map_mul, ← map_add, hz₀, map_one]

/-! ## Section 4: Pure-Ring `T²` Law for `E_{2,3}` & Exact `E_{n, m}` Divisibility Sharpness -/

/-- Generalized tame-wild predicate `E_{n, m}(R, a) := ∃ U : R, U ^ (2 ^ n) = a * (1 + U ^ m)`. -/
def EnmRel (n m : ℕ) (R : Type*) [CommRing R] (a : R) : Prop :=
  ∃ U : R, U ^ (2 ^ n) = a * (1 + U ^ m)

/-- **THEOREM 4A (Pure-Ring `T²` Law for `E_{2,3}`):**
In ANY char-2 commutative ring `R`, if `r ^ 2 = s`, `s ^ 2 = b`, `b ^ 2 = 0`, and
`a₁ = b * (1 + s)`, `a₂ = a₁ * (1 + s * (1 + r))` (i.e. `a₂ = T(T(b))`), then:
1. `a₂ = b * (1 + r ^ 3)`;
2. `r ^ 4 = a₂ * (1 + r ^ 3)` (hence `EnmRel 2 3 R a₂` holds automatically!). -/
theorem critStep2_sq_E23_pureRing {R : Type*} [CommRing R] [CharP R 2]
    {r s b : R} (hr : r ^ 2 = s) (hs : s ^ 2 = b) (hb : b ^ 2 = 0) :
    let a₁ := b * (1 + s)
    let a₂ := a₁ * (1 + s * (1 + r))
    a₂ = b * (1 + r ^ 3) ∧ r ^ 4 = a₂ * (1 + r ^ 3) ∧ EnmRel 2 3 R a₂ := by
  dsimp only
  have hchar2 : ∀ x : R, x + x = 0 := fun x => by
    have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
    linear_combination x * h2
  have hr4 : r ^ 4 = b := by
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = s ^ 2 := by rw [hr]
      _ = b := hs
  have hr3 : r ^ 3 = s * r := by
    calc r ^ 3 = r ^ 2 * r := by ring
      _ = s * r := by rw [hr]
  have ha2 : b * (1 + s) * (1 + s * (1 + r)) = b * (1 + r ^ 3) := by
    calc b * (1 + s) * (1 + s * (1 + r))
        = b + b * (s + s) + b * s ^ 2 + b * (s * r) + b * s ^ 2 * r := by ring
      _ = b + b * 0 + b * b + b * r ^ 3 + b * b * r := by rw [hchar2 s, hs, ← hr3]
      _ = b + b ^ 2 + b * r ^ 3 + b ^ 2 * r := by ring
      _ = b * (1 + r ^ 3) := by rw [hb]; ring
  have hE23 : r ^ 4 = b * (1 + s) * (1 + s * (1 + r)) * (1 + r ^ 3) := by
    rw [ha2, hr4]
    have hr6 : b * r ^ 6 = 0 := by
      calc b * r ^ 6 = b * r ^ 4 * r ^ 2 := by ring
        _ = b ^ 2 * r ^ 2 := by rw [hr4]; ring
        _ = 0 := by rw [hb, zero_mul]
    calc b = b + b * (r ^ 3 + r ^ 3) + b * r ^ 6 := by rw [hchar2 (r ^ 3), hr6]; ring
      _ = b * (1 + r ^ 3) * (1 + r ^ 3) := by ring
  exact ⟨ha2, hE23, ⟨r, by simpa only [show (2 : ℕ) ^ 2 = 4 by rfl] using hE23⟩⟩

/-- **THEOREM 4B (Exact Divisibility Criterion Controlling `E_{n, m}` Reflection Under `asExtEmbed 2`):**
For any `n ≥ 1` and `1 ≤ m ≤ 2 ^ n - 1`:
`(2 ^ n - 1) ∣ (2 ^ n + m - 1) ↔ m = 2 ^ n - 1`.
(Explains why the field-level Galois valuation obstruction `v(D) = (2^n + m - 1) / (2^{n+1} * (2^n - 1)) ∉ ℤ[1/2]`
blocks `E_{n, m}` splitting in `L₁ / L` for EVERY odd `1 ≤ m < 2 ^ n - 1`, leaving ONLY the pure
iterated Artin–Schreier case `m = 2 ^ n - 1` to split under `asExtEmbed 2`!) -/
theorem two_pow_sub_one_dvd_iff_top {n m : ℕ} (hn : 1 ≤ n) (hm1 : 1 ≤ m) (hm2 : m ≤ 2 ^ n - 1) :
    (2 ^ n - 1) ∣ (2 ^ n + m - 1) ↔ m = 2 ^ n - 1 := by
  have h2n : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hsum : 2 ^ n + m - 1 = (2 ^ n - 1) + m := by omega
  rw [hsum, Nat.dvd_add_right dvd_rfl]
  constructor
  · intro hdvd
    exact le_antisymm hm2 (Nat.le_of_dvd (by omega) hdvd)
  · rintro rfl; exact dvd_rfl

/-- **THEOREM 4C (Explicit `E_{3,5}` Witness in `R1Quot 2`):**
`b = t^{1/2} + t^{13/16} ∈ R1Quot 2` satisfies `EnmRel 3 5 (R1Quot 2) b` with explicit witness `U = t^{1/16}`!
(Paired with `exp05`/`exp06`: `E_{3,5}` flips under `T` (`b` True → `T(b)` False), has period 2 under `T²`,
yet STILL reflects under `asExtEmbed 2` by Theorem 4B since `7 ∤ 5`!) -/
theorem E35_explicit_witness_R1Quot :
    let t12 : R1Quot 2 := monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (monomR1_isZInvP_inv_pow 2 1)
    let t1316 : R1Quot 2 := monomR1 2 (13 / (2 : ℚ) ^ 4) (by positivity) ⟨13, 4, by simp⟩
    EnmRel 3 5 (R1Quot 2) (t12 + t1316) := by
  dsimp only
  let t116 : R1Quot 2 := monomR1 2 (1 / (2 : ℚ) ^ 4) (by positivity) (monomR1_isZInvP_inv_pow 2 4)
  refine ⟨t116, ?_⟩
  have hU8 : t116 ^ (2 ^ 3) = monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (monomR1_isZInvP_inv_pow 2 1) := by
    dsimp only [t116]; unfold monomR1; rw [← mkR1_pow, mkR1_eq_iff]; intro q _; unfold tQ
    rw [HahnSeries.single_pow, one_pow]; norm_num
  have hU5 : t116 ^ 5 = monomR1 2 (5 / (2 : ℚ) ^ 4) (by positivity) ⟨5, 4, by simp⟩ := by
    dsimp only [t116]; unfold monomR1; rw [← mkR1_pow, mkR1_eq_iff]; intro q _; unfold tQ
    rw [HahnSeries.single_pow, one_pow]; norm_num
  have hprod1 : monomR1 2 (1 / (2 : ℚ) ^ 1) (by positivity) (monomR1_isZInvP_inv_pow 2 1) *
      monomR1 2 (5 / (2 : ℚ) ^ 4) (by positivity) ⟨5, 4, by simp⟩ =
      monomR1 2 (13 / (2 : ℚ) ^ 4) (by positivity) ⟨13, 4, by simp⟩ := by
    unfold monomR1; rw [← mkR1_mul, mkR1_eq_iff]; intro q _; unfold tQ
    rw [HahnSeries.single_mul_single, one_mul]; norm_num
  have hprod2 : monomR1 2 (13 / (2 : ℚ) ^ 4) (by positivity) ⟨13, 4, by simp⟩ *
      monomR1 2 (5 / (2 : ℚ) ^ 4) (by positivity) ⟨5, 4, by simp⟩ = 0 := by
    unfold monomR1; rw [← mkR1_mul]
    change mkR1 2 _ _ = mkR1 2 0 (inR1_zero 2)
    rw [mkR1_eq_iff]; intro q hq; unfold tQ
    rw [HahnSeries.single_mul_single, one_mul, HahnSeries.coeff_single_of_ne]
    · simp
    · norm_num at *; linarith
  have hchar2 : ∀ x : R1Quot 2, x + x = 0 := fun x => by
    have h2 : (2 : R1Quot 2) = 0 := CharP.cast_eq_zero (R1Quot 2) 2
    linear_combination x * h2
  rw [hU8, hU5, mul_add, mul_one, add_mul, hprod1, hprod2, add_zero]
  have hx := hchar2 (monomR1 2 (13 / (2 : ℚ) ^ 4) (by positivity) ⟨13, 4, by simp⟩)
  linear_combination -hx

end MVLean.Research.Wave10.Dreamer.EFDeep

