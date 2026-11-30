import MVLean.Research.LaurentDecidability.W10RCritEFGame

/-!
# Wave 11 Dreamer Cross-Frontier Lean 4 Bridge (`DreamerW11Bridge.lean`)

Standalone, completely proved (standard axioms only, default heartbeats) Lean 4 formalization
of our verified Wave 11 sideways algebraic & model-theoretic engines across all 3 Mini-North-Stars:

1. **Section 1 — Mini-North-Star 3 (`RCrit p ≡? R1Quot p`, `#162` Square-Zero Extension & `p = 3` Bilinear Kernel):**
   - `r1_telescoping_as_mod_topEnd`: For EVERY prime `p ≥ 2` and EVERY `m ≥ 1`, letting
     `z_m := ∑ j ∈ Finset.range m, t^{1/p - 1/p^{j+1}} ∈ R1Quot p`, we have the exact identity
     `z_m ^ p - t^{1 - 1/p} * z_m = 1 - topEndR1 p m`.
   - `R1Ultra_t1p_splits_mod_IInf` & `RCritUltra_t1p_splits_mod_IInf`: In BOTH `R1Ultra p / IInfUltra p`
     and `RCritUltra p / IInfRCritUltra p` (ALL primes `p ≥ 2`!), the canonical non-split obstruction
     `1 ∉ H_{t^{1/p}}` vanishes identically (`∃ z, (z ^ p - diag(t^{1 - 1/p}) * z) - 1 ∈ IInf`)!
   - `ker_asOp_contains_principal_ideal`: In ANY char-`p` commutative ring `R`, if `α ^ p = 0`,
     then EVERY `η = α * y ∈ (α)` lies in `ker(z ↦ z ^ p - α ^ (p - 1) * z)` (driving the `p = 3`
     bilinear-wild collapse where `I_1 = (t^{1/3})` has `I_1^2 ≠ 0` yet sits wholly inside `ker(H_α)`!).
   - `prime_pow_sub_one_dvd_iff_top`: All-prime divisibility sharpness `(p ^ n - 1) ∣ (p ^ n + m - 1) ↔ m = p ^ n - 1`
     for all primes `p ≥ 2`, `n ≥ 1`, `1 ≤ m ≤ p ^ n - 1` (generalizing `E_{n, m}^{(p)}` reflection).

2. **Section 2 — Mini-North-Star 1 (Frontier B, No-Root AS Defect-Ball `W_n` Linearization Core):**
   - `as_defect_ball_exact_shift`: In ANY char-`p` commutative ring `L`, for `G(Y) = Y ^ p - g_1 ^ (p - 1) * Y + g_2`
     and `Y = Y_0 + g_1 * δ`, `G(Y_0 + g_1 * δ) = G(Y_0) + g_1 ^ p * (δ ^ p - δ)`.
   - `as_defect_ball_exact_reciprocal_error`: In ANY char-`p` field `L`, with `g_0 = G(Y_0) ≠ 0`, `g_1 ≠ 0`,
     `u = δ ^ p - δ`, `v = -(g_1 ^ p / g_0 ^ 2) * u`, and `g_0 + g_1 ^ p * u ≠ 0`:
     `1 / G(Y_0 + g_1 * δ) - (1 / g_0 + v) = (g_0 * v ^ 2) / (1 - g_0 * v)` — `g_1` cancels COMPLETELY
     from the error term!

3. **Section 3 — Mini-North-Star 2 (Frontier C, `p ∣ m` Ferocious Peeling & `S1` Accumulation Wall):**
   - `ferocious_p_div_m_peel_step`: In ANY char-`p` commutative ring `R`,
     `(u + π ^ a * w) ^ p + c * π ^ (p * a) * (u + π ^ a * w) - U = π ^ (p * a) * (w ^ p + c * π ^ a * w + c * u) + (u ^ p - U)`
     (the exact 1-step `p`-adic peeling recurrence `r_{j+1} = r_j / p`, `R_{j+1} = -c * u`).
   - `S1_accum_wall_exact_identity`: In ANY char-`p` field `F`, for `U ≠ 0`, `U⁻¹ = y ^ p - y`, `V = a * U ^ 2`,
     and `1 + t_0 * a ^ p * U ^ p ≠ 0`:
     `(U ^ p + t_0 * V ^ p)⁻¹ - ((y ^ p) ^ p - y ^ p - t_0 * a ^ p) = (t_0 ^ 2 * a ^ (2 * p) * U ^ p) / (1 + t_0 * a ^ p * U ^ p)`.
-/

noncomputable section

namespace MVLean.Research.Wave11.Dreamer.Bridge

open MVLean.Research.LaurentDecidability.BoundedASOverR1
open MVLean.Research.LaurentDecidability.HeisenbergPerfectR1
open MVLean.Research.LaurentDecidability.R1UnitFilterDepth3
open MVLean.Research.LaurentDecidability.R1AntiHahn
open MVLean.Research.LaurentDecidability.W7R1Completeness
open MVLean.Research.LaurentDecidability.W8R1NonAPF
open MVLean.Research.LaurentDecidability.W9RCritAcidTest
open MVLean.Research.LaurentDecidability.W10RCritEFGame

/-! ## Section 1: All-Prime Square-Zero Quotient `R* / I_inf`, Telescoping, & Bilinear Kernel -/

private theorem isZInvP_tele_exp (p j : ℕ) [Fact p.Prime] :
    IsZInvP p (1 / (p : ℚ) - 1 / (p : ℚ) ^ (j + 1)) := by
  refine ⟨(p : ℤ) ^ j - 1, j + 1, ?_⟩
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  push_cast
  rw [pow_succ (p : ℚ) j]; field_simp

private theorem tele_exp_nonneg (p j : ℕ) [Fact p.Prime] :
    0 ≤ 1 / (p : ℚ) - 1 / (p : ℚ) ^ (j + 1) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rw [sub_nonneg]
  exact one_div_le_one_div_of_le hp_pos (by
    calc (p : ℚ) = (p : ℚ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℚ) ^ (j + 1) := pow_le_pow_right₀ hp1 (Nat.succ_pos j))

private theorem isZInvP_beta_exp (p : ℕ) [Fact p.Prime] :
    IsZInvP p (1 - 1 / (p : ℚ)) := by
  refine ⟨(p : ℤ) - 1, 1, ?_⟩
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  push_cast; rw [pow_one]; field_simp

private theorem beta_exp_nonneg (p : ℕ) [Fact p.Prime] :
    0 ≤ 1 - 1 / (p : ℚ) := by
  have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rw [sub_nonneg, div_le_one (by linarith)]; exact hp1

private theorem r1_sum_pow_prime (p : ℕ) [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → R1Quot p) :
    (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, (f i) ^ p := by
  classical
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  induction s using Finset.induction with
  | empty => simp [(Fact.out : p.Prime).ne_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char (R := R1Quot p) (p := p), ih]

/-- Explicit `m`-term telescoping finite sum `z_m = ∑_{j=0}^{m-1} t^{1/p - 1/p^{j+1}}` in `R1Quot p`. -/
def teleSumR1 (p m : ℕ) [Fact p.Prime] : R1Quot p :=
  ∑ j ∈ Finset.range m, monomR1 p (1 / (p : ℚ) - 1 / (p : ℚ) ^ (j + 1))
    (tele_exp_nonneg p j) (isZInvP_tele_exp p j)

/-- **THEOREM 1A (All-Prime Exact Telescoping Identity in `R1Quot p`):**
For EVERY prime `p ≥ 2` and EVERY `m : ℕ`:
`(teleSumR1 p m) ^ p - t^{1 - 1/p} * (teleSumR1 p m) = 1 - topEndR1 p m`! -/
theorem r1_telescoping_as_mod_topEnd (p : ℕ) [Fact p.Prime] (m : ℕ) :
    let β : R1Quot p := monomR1 p (1 - 1 / (p : ℚ)) (beta_exp_nonneg p) (isZInvP_beta_exp p)
    (teleSumR1 p m) ^ p - β * (teleSumR1 p m) = 1 - topEndR1 p m := by
  dsimp only
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  set β : R1Quot p := monomR1 p (1 - 1 / (p : ℚ)) (beta_exp_nonneg p) (isZInvP_beta_exp p)
  -- Helper: `monomR1(1/p - 1/p^{j+1})^p = topEndR1 p j` (where `topEndR1 p 0 = 1`)!
  have hterm_pow : ∀ j : ℕ,
      (monomR1 p (1 / (p : ℚ) - 1 / (p : ℚ) ^ (j + 1)) (tele_exp_nonneg p j) (isZInvP_tele_exp p j)) ^ p =
      topEndR1 p j := by
    intro j
    unfold monomR1 topEndR1; rw [← mkR1_pow, mkR1_eq_iff]; intro q _; unfold tQ
    rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul]
    have hexp : (p : ℚ) * (1 / (p : ℚ) - 1 / (p : ℚ) ^ (j + 1)) = 1 - 1 / (p : ℚ) ^ j := by
      rw [pow_succ (p : ℚ) j]; field_simp
    rw [hexp]
  -- Helper: `β * monomR1(1/p - 1/p^{j+1}) = topEndR1 p (j + 1)`!
  have hterm_mul : ∀ j : ℕ,
      β * monomR1 p (1 / (p : ℚ) - 1 / (p : ℚ) ^ (j + 1)) (tele_exp_nonneg p j) (isZInvP_tele_exp p j) =
      topEndR1 p (j + 1) := by
    intro j
    dsimp only [β]; unfold monomR1 topEndR1; rw [← mkR1_mul, mkR1_eq_iff]; intro q _; unfold tQ
    rw [HahnSeries.single_mul_single, one_mul]
    have hexp : (1 - 1 / (p : ℚ)) + (1 / (p : ℚ) - 1 / (p : ℚ) ^ (j + 1)) = 1 - 1 / (p : ℚ) ^ (j + 1) := by ring
    rw [hexp]
  -- Helper: `topEndR1 p 0 = 1`!
  have htop0 : topEndR1 p 0 = 1 := by
    unfold topEndR1
    change mkR1 p (tQ p (1 - 1 / (p : ℚ) ^ 0)) _ = mkR1 p 1 (inR1_one p)
    rw [mkR1_eq_iff]; intro q _; unfold tQ
    have h0 : (1 : ℚ) - 1 / (p : ℚ) ^ 0 = 0 := by simp
    rw [h0]; rfl
  -- Combine via `Finset.sum_range_sub'`!
  unfold teleSumR1
  rw [r1_sum_pow_prime, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun j _ => hterm_pow j)]
  rw [Finset.sum_congr rfl (fun j _ => hterm_mul j)]
  rw [← Finset.sum_sub_distrib, Finset.sum_range_sub' (f := fun j => topEndR1 p j) m, htop0]

private theorem topEndR1_dvd_of_le (p : ℕ) [Fact p.Prime] {a b : ℕ} (hab : a ≤ b) :
    topEndR1 p a ∣ topEndR1 p b := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hle : (1 : ℚ) / (p : ℚ) ^ b ≤ 1 / (p : ℚ) ^ a :=
    one_div_le_one_div_of_le (pow_pos hp_pos a) (pow_le_pow_right₀ hp1 hab)
  have hz : IsZInvP p (1 / (p : ℚ) ^ a - 1 / (p : ℚ) ^ b) := by
    refine ⟨(p : ℤ) ^ (b - a) - 1, b, ?_⟩
    have hpow : (p : ℚ) ^ b = (p : ℚ) ^ a * (p : ℚ) ^ (b - a) := by
      rw [← pow_add, Nat.add_sub_of_le hab]
    push_cast; rw [hpow]; field_simp
  refine ⟨monomR1 p (1 / (p : ℚ) ^ a - 1 / (p : ℚ) ^ b) (sub_nonneg.mpr hle) hz, ?_⟩
  unfold topEndR1 monomR1; rw [← mkR1_mul, mkR1_eq_iff]; intro q _; unfold tQ
  rw [HahnSeries.single_mul_single, one_mul]
  have hexp : (1 - 1 / (p : ℚ) ^ a) + (1 / (p : ℚ) ^ a - 1 / (p : ℚ) ^ b) = 1 - 1 / (p : ℚ) ^ b := by ring
  rw [hexp]

/-- **THEOREM 1B (All-Prime Splitting Modulo `IInfUltra p` in `R1Ultra p`):**
For EVERY prime `p ≥ 2`, the canonical non-split obstruction `1 ∉ H_{t^{1/p}}` vanishes
completely inside the quotient `Q_p = R1Ultra p / IInfUltra p`! -/
theorem R1Ultra_t1p_splits_mod_IInf (p : ℕ) [Fact p.Prime] :
    let β : R1Quot p := monomR1 p (1 - 1 / (p : ℚ)) (beta_exp_nonneg p) (isZInvP_beta_exp p)
    ∃ z : R1Ultra p, (z ^ p - diagUltra p β * z) - 1 ∈ IInfUltra p := by
  dsimp only
  set β : R1Quot p := monomR1 p (1 - 1 / (p : ℚ)) (beta_exp_nonneg p) (isZInvP_beta_exp p)
  refine ⟨((fun m : ℕ => teleSumR1 p (m + 1)) : R1Ultra p), ?_⟩
  intro n
  have hdiv : ∀ m : ℕ, n ≤ m → topEndR1 p (n + 1) ∣ -(topEndR1 p (m + 1)) := fun m hm =>
    dvd_neg.mpr (topEndR1_dvd_of_le p (by omega))
  classical
  let qSeq : ℕ → R1Quot p := fun m => if h : n ≤ m then Classical.choose (hdiv m h) else 0
  refine ⟨(qSeq : R1Ultra p), Filter.Germ.coe_eq.mpr ((eventually_ge_omegaUltra n).mono fun m hm => ?_)⟩
  change ((teleSumR1 p (m + 1)) ^ p - β * teleSumR1 p (m + 1)) - 1 = topEndR1 p (n + 1) * qSeq m
  rw [r1_telescoping_as_mod_topEnd p (m + 1)]
  have hlhs : (1 : R1Quot p) - topEndR1 p (m + 1) - 1 = -topEndR1 p (m + 1) := by ring
  rw [hlhs]; dsimp only [qSeq]; rw [dite_eq_left hm]; exact Classical.choose_spec (hdiv m hm)

/-- **THEOREM 1C (All-Prime Splitting Modulo `IInfRCritUltra p` in `RCritUltra p`):**
Same exact cancellation in `RCritUltra p / IInfRCritUltra p` for ALL primes `p ≥ 2`! -/
theorem RCritUltra_t1p_splits_mod_IInf (p : ℕ) [Fact p.Prime] :
    let β : R1Quot p := monomR1 p (1 - 1 / (p : ℚ)) (beta_exp_nonneg p) (isZInvP_beta_exp p)
    ∃ z : RCritUltra p, (z ^ p - diagRCritUltra p (toRCrit p 0 β) * z) - 1 ∈ IInfRCritUltra p := by
  dsimp only
  set β : R1Quot p := monomR1 p (1 - 1 / (p : ℚ)) (beta_exp_nonneg p) (isZInvP_beta_exp p)
  refine ⟨((fun m : ℕ => toRCrit p 0 (teleSumR1 p (m + 1))) : RCritUltra p), ?_⟩
  intro n
  have hdiv : ∀ m : ℕ, n ≤ m → topEndR1 p (n + 1) ∣ -(topEndR1 p (m + 1)) := fun m hm =>
    dvd_neg.mpr (topEndR1_dvd_of_le p (by omega))
  classical
  let qSeq : ℕ → RCrit p := fun m => if h : n ≤ m then toRCrit p 0 (Classical.choose (hdiv m h)) else 0
  refine ⟨(qSeq : RCritUltra p), Filter.Germ.coe_eq.mpr ((eventually_ge_omegaUltra n).mono fun m hm => ?_)⟩
  change ((toRCrit p 0 (teleSumR1 p (m + 1))) ^ p - toRCrit p 0 β * toRCrit p 0 (teleSumR1 p (m + 1))) - 1 =
    topEndRCrit p (n + 1) * qSeq m
  dsimp only [qSeq]; rw [dite_eq_left hm]; unfold topEndRCrit
  rw [← map_pow, ← map_mul, ← map_sub, ← map_one (toRCrit p 0), ← map_sub, ← map_mul]
  congr 1
  rw [r1_telescoping_as_mod_topEnd p (m + 1)]
  have hlhs : (1 : R1Quot p) - topEndR1 p (m + 1) - 1 = -topEndR1 p (m + 1) := by ring
  rw [hlhs]; exact Classical.choose_spec (hdiv m hm)

/-- **THEOREM 1D (`IInfRCritUltra p` is Square-Zero for ALL Primes `p ≥ 2`):**
Companion to `IInfUltra_sq_zero`, establishing that `0 → IInfRCritUltra p → RCritUltra p → Q_C → 0`
is a square-zero extension for EVERY prime `p ≥ 2`! -/
theorem IInfRCritUltra_sq_zero (p : ℕ) [Fact p.Prime] {x y : RCritUltra p}
    (hx : x ∈ IInfRCritUltra p) (hy : y ∈ IInfRCritUltra p) : x * y = 0 := by
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  obtain ⟨a, ha⟩ := hx 0
  obtain ⟨b, hb⟩ := hy 0
  rw [ha, hb]
  have hsq0 : topEndR1 p 1 * topEndR1 p 1 = 0 := by
    unfold topEndR1; rw [← mkR1_mul, ← mkR1_zero, mkR1_eq_iff, tQ, HahnSeries.single_mul_single, one_mul]
    intro q hq
    rw [HahnSeries.coeff_single, HahnSeries.coeff_zero]; apply ite_eq_right
    have h1p : (1 : ℚ) / (p : ℚ) ^ 1 ≤ 1 / 2 := by
      rw [pow_one]; exact one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have h0 : diagRCritUltra p (topEndRCrit p 1) * diagRCritUltra p (topEndRCrit p 1) = 0 := by
    unfold topEndRCrit; rw [← map_mul, ← map_mul, hsq0, map_zero, map_zero]
  calc diagRCritUltra p (topEndRCrit p 1) * a * (diagRCritUltra p (topEndRCrit p 1) * b)
      = (diagRCritUltra p (topEndRCrit p 1) * diagRCritUltra p (topEndRCrit p 1)) * (a * b) := by ring
    _ = 0 := by rw [h0, zero_mul]

/-- **THEOREM 1E (All-Prime Pure-Ring Kernel Containment `I_1 ⊆ ker(H_α)`):**
In ANY commutative ring `R`, if `α ^ p = 0` (`p ≥ 1`), then EVERY multiple `η = α * y` satisfies
`η ^ p - α ^ (p - 1) * η = 0` (the exact reason `ker(H_α) ⊇ I_1 = (t^{1/p})` even at `p ≥ 3`
where `I_1^2 ≠ 0`, driving the structural collapse of `p = 3` bilinear-wild products!). -/
theorem ker_asOp_contains_principal_ideal {R : Type*} [CommRing R] {p : ℕ} (hp : 1 ≤ p)
    {α y : R} (hα : α ^ p = 0) :
    (α * y) ^ p - α ^ (p - 1) * (α * y) = 0 := by
  have hpow : α ^ (p - 1) * α = α ^ p := by
    conv_rhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
  rw [mul_pow, hα, zero_mul, ← mul_assoc, hpow, hα, zero_mul, sub_zero]

/-- **THEOREM 1F (All-Prime Generalized `E_{n, m}^{(p)}` Divisibility Sharpness):**
For EVERY prime `p ≥ 2`, `n ≥ 1`, and `1 ≤ m ≤ p ^ n - 1`:
`(p ^ n - 1) ∣ (p ^ n + m - 1) ↔ m = p ^ n - 1`!
(Explains why `E_{n, m}^{(p)}(a) := ∃ U, U^(p^n) = a * (1 + U^m)` reflects under `asExtEmbed p`
for ALL `1 ≤ m < p ^ n - 1` (`p ∤ m`), leaving ONLY the pure iterated `wp_{p^n}` case `m = p ^ n - 1`.) -/
theorem prime_pow_sub_one_dvd_iff_top {p n m : ℕ} (hp : Nat.Prime p) (hn : 1 ≤ n)
    (hm1 : 1 ≤ m) (hm2 : m ≤ p ^ n - 1) :
    (p ^ n - 1) ∣ (p ^ n + m - 1) ↔ m = p ^ n - 1 := by
  have hpn : 2 ≤ p ^ n := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn
  have hsum : p ^ n + m - 1 = (p ^ n - 1) + m := by omega
  rw [hsum, Nat.dvd_add_right dvd_rfl]
  constructor
  · intro hdvd; exact le_antisymm hm2 (Nat.le_of_dvd (by omega) hdvd)
  · rintro rfl; exact dvd_rfl

/-! ## Section 2: Mini-North-Star 1 — Algebraic Core of No-Root AS Defect-Ball `W_n` Linearization -/

/-- **THEOREM 2A (Exact AS Defect-Ball Shift Identity — All Primes `p ≥ 2`):**
In ANY char-`p` commutative ring `L`, for `G(Y) = Y ^ p - g_1 ^ (p - 1) * Y + g_2` and `Y = Y_0 + g_1 * δ`:
`G(Y_0 + g_1 * δ) = G(Y_0) + g_1 ^ p * (δ ^ p - δ)`! -/
theorem as_defect_ball_exact_shift {L : Type*} [CommRing L] {p : ℕ} [Fact p.Prime] [CharP L p]
    (g₁ g₂ Y₀ δ : L) :
    ((Y₀ + g₁ * δ) ^ p - g₁ ^ (p - 1) * (Y₀ + g₁ * δ) + g₂) =
      (Y₀ ^ p - g₁ ^ (p - 1) * Y₀ + g₂) + g₁ ^ p * (δ ^ p - δ) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hpow : g₁ ^ (p - 1) * g₁ = g₁ ^ p := by
    conv_rhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
  rw [add_pow_char (R := L) (p := p), mul_pow, mul_add, ← mul_assoc, hpow]
  ring

/-- **THEOREM 2B (Exact Reciprocal Error Cancellation — `g_1` Drops Out Completely!):**
In ANY char-`p` field `L`, letting `g_0 = Y_0 ^ p - g_1 ^ (p - 1) * Y_0 + g_2 ≠ 0`, `u = δ ^ p - δ`,
and `v = -(g_1 ^ p / g_0 ^ 2) * u` (the linearized shift of `1 / G`), assuming `g_0 + g_1 ^ p * u ≠ 0`:
`1 / G(Y_0 + g_1 * δ) - (1 / g_0 + v) = (g_0 * v ^ 2) / (1 - g_0 * v)`!
Notice `g_1` cancels completely from the right-hand error term: ONLY `v(g_0) > v(f)` is needed for
full `W_n` surjectivity on an irreducible Artin–Schreier defect ball! -/
theorem as_defect_ball_exact_reciprocal_error {L : Type*} [Field L] {p : ℕ} [Fact p.Prime] [CharP L p]
    (g₁ g₂ Y₀ δ : L)
    (hg₀ : Y₀ ^ p - g₁ ^ (p - 1) * Y₀ + g₂ ≠ 0)
    (hG : (Y₀ + g₁ * δ) ^ p - g₁ ^ (p - 1) * (Y₀ + g₁ * δ) + g₂ ≠ 0) :
    let g₀ := Y₀ ^ p - g₁ ^ (p - 1) * Y₀ + g₂
    let v := -(g₁ ^ p / g₀ ^ 2) * (δ ^ p - δ)
    1 / ((Y₀ + g₁ * δ) ^ p - g₁ ^ (p - 1) * (Y₀ + g₁ * δ) + g₂) - (1 / g₀ + v) =
      (g₀ * v ^ 2) / (1 - g₀ * v) := by
  dsimp only
  set g₀ := Y₀ ^ p - g₁ ^ (p - 1) * Y₀ + g₂
  set u := δ ^ p - δ
  set v := -(g₁ ^ p / g₀ ^ 2) * u
  have hshift : (Y₀ + g₁ * δ) ^ p - g₁ ^ (p - 1) * (Y₀ + g₁ * δ) + g₂ = g₀ + g₁ ^ p * u :=
    as_defect_ball_exact_shift g₁ g₂ Y₀ δ
  rw [hshift] at hG ⊢
  have hden : g₀ + g₁ ^ p * u = g₀ * (1 - g₀ * v) := by
    dsimp only [v]; field_simp; ring
  have h1gv : 1 - g₀ * v ≠ 0 := by
    intro h0; apply hG; rw [hden, h0, mul_zero]
  rw [hden]; field_simp; ring

/-! ## Section 3: Mini-North-Star 2 — Exact `p ∣ m` Ferocious Peeling & `S1` Accumulation Wall -/

/-- **THEOREM 3A (Exact All-Prime 1-Step `p`-Adic Ferocious Peeling Recurrence):**
In ANY char-`p` commutative ring `R`, substituting `w_j = u + π ^ a * w` into
`w_j ^ p + c * π ^ (p * a) * w_j - U` yields:
`(u + π ^ a * w) ^ p + c * π ^ (p * a) * (u + π ^ a * w) - U = π ^ (p * a) * (w ^ p + c * π ^ a * w + c * u) + (u ^ p - U)`!
When `u ^ p = U`, dividing by `π ^ (p * a)` gives the exact recurrence `r_{j+1} = r_j / p`, `R_{j+1} = -c * u`. -/
theorem ferocious_p_div_m_peel_step {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    (π c u w U : R) (a : ℕ) :
    (u + π ^ a * w) ^ p + c * π ^ (p * a) * (u + π ^ a * w) - U =
      π ^ (p * a) * (w ^ p + c * π ^ a * w + c * u) + (u ^ p - U) := by
  rw [add_pow_char (R := R) (p := p), mul_pow, ← pow_mul, mul_comm a p]
  ring

/-- **THEOREM 3B (Exact All-Prime `S1` Accumulation Wall `v_w(V) = 2 * v_w(U)` Identity):**
In ANY char-`p` field `F`, for `U ≠ 0` with `U⁻¹ = y ^ p - y`, `V = a * U ^ 2`, and
`1 + t₀ * a ^ p * U ^ p ≠ 0`:
`(U ^ p + t₀ * V ^ p)⁻¹ - ((y ^ p) ^ p - y ^ p - t₀ * a ^ p) = (t₀ ^ 2 * a ^ (2 * p) * U ^ p) / (1 + t₀ * a ^ p * U ^ p)`!
Shows cleanly that along the `k → ∞` accumulation wall `V = a * U ^ 2`, `S1` (`z^p - z = (U^p + t₀ V^p)⁻¹`)
unwinds into a smooth étale chart over `K₀` iff `-t₀ * a ^ p ∈ wp_p(K₀)`! -/
theorem S1_accum_wall_exact_identity {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]
    (U y a t₀ : F) (hU : U ≠ 0) (hy : U⁻¹ = y ^ p - y)
    (hden : 1 + t₀ * a ^ p * U ^ p ≠ 0) :
    (U ^ p + t₀ * (a * U ^ 2) ^ p)⁻¹ - ((y ^ p) ^ p - y ^ p - t₀ * a ^ p) =
      (t₀ ^ 2 * a ^ (2 * p) * U ^ p) / (1 + t₀ * a ^ p * U ^ p) := by
  have hUp : U ^ p ≠ 0 := pow_ne_zero p hU
  have hwp : (y ^ p) ^ p - y ^ p = (U ^ p)⁻¹ := by
    rw [← inv_pow, hy, sub_pow_char (R := F) (p := p)]
  have hfac : U ^ p + t₀ * (a * U ^ 2) ^ p = U ^ p * (1 + t₀ * a ^ p * U ^ p) := by
    rw [mul_pow, ← pow_mul, mul_comm 2 p, pow_mul, sq]; ring
  have h2p : a ^ (2 * p) = (a ^ p) ^ 2 := by rw [mul_comm 2 p, pow_mul]
  rw [hwp, hfac, mul_inv, h2p]
  rw [eq_div_iff hden]
  have h1 : (U ^ p)⁻¹ * (1 + t₀ * a ^ p * U ^ p)⁻¹ * (1 + t₀ * a ^ p * U ^ p) = (U ^ p)⁻¹ := by
    rw [mul_assoc, inv_mul_cancel₀ hden, mul_one]
  calc ((U ^ p)⁻¹ * (1 + t₀ * a ^ p * U ^ p)⁻¹ - ((U ^ p)⁻¹ - t₀ * a ^ p)) * (1 + t₀ * a ^ p * U ^ p)
      = (U ^ p)⁻¹ * (1 + t₀ * a ^ p * U ^ p)⁻¹ * (1 + t₀ * a ^ p * U ^ p) -
          ((U ^ p)⁻¹ - t₀ * a ^ p) * (1 + t₀ * a ^ p * U ^ p) := by ring
    _ = (U ^ p)⁻¹ - ((U ^ p)⁻¹ - t₀ * a ^ p) * (1 + t₀ * a ^ p * U ^ p) := by rw [h1]
    _ = (U ^ p)⁻¹ - (U ^ p)⁻¹ - t₀ * a ^ p * ((U ^ p)⁻¹ * U ^ p) +
          t₀ * a ^ p + t₀ ^ 2 * (a ^ p) ^ 2 * U ^ p := by ring
    _ = t₀ ^ 2 * (a ^ p) ^ 2 * U ^ p := by rw [inv_mul_cancel₀ hUp]; ring

end MVLean.Research.Wave11.Dreamer.Bridge
