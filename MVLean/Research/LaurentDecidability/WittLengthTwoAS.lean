import MVLean.Research.LaurentDecidability.MovingMultiplierAS
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Length-2 Artin–Schreier–Witt Cohomology `W_2(K) / ℘(W_2(K))` over `𝔽_p((t))`

This module formalizes the exact algebraic structure, sharp contrasts with length-1 Artin–Schreier
kernels, and unconditional collapse / obstruction theorems for length-2 Witt vectors
`W_2(K) / ℘(W_2(K))` over `K = 𝔽_p((t))` (Wave 2 Frontier N1(b)).

## Main Results (all unconditional, zero `sorry`, standard axioms only)
1. **Exact Pure-Ring Structure of `W_2(K)` and `℘_2(W_2(K))` for ALL primes `p`**
   (`wittS1_cocycle`, `mem_W2Zero_iff`, `mem_W2Zero_p2_iff`, `wittS1_root_indep`,
    `W2Zero_add_zero_iff`, `w2Eq_frob`, `w2Zero_of_mem_m`):
   Exact Witt carry polynomial `S_1(X, Y)`, cocycle identity, abelian group law,
   simultaneous Frobenius invariance `[(a^p, b^p)] = [(a, b)]`, root-independence of the
   secondary obstruction `Φ_p(a) = [S_1(u, a)]`, and non-additive carry law.
2. **Quantitative `W_2` Perturbation Linearization**
   (`w2_perturb_linearize`, `w2_perturb_zero`, `w2Eq_residual_bound`):
   For sufficiently deep perturbations `e ∈ 𝔪`, `(x + e, 0) ≡_2 (x, 0) +_W (0, x^{p-1} e)`
   modulo `℘_2(W_2(K))`, collapsing the nonlinear Witt carry to a linear `W_1` equation.
3. **`R_y^(2)` Foundations, Orbit Rigidity, and Sharp Contrasts with `W_1`**
   (`R2_unit_mul`, `same_depth_W2_orbit_rigidity`, `R2_subset_R2_iff_mem_Stab`,
    `R2_add_iff`, `R2_not_lift_invariant_p2`, `Stab_R2_not_subring_p2`, `R2_not_additive_p2`):
   Unlike `R_y^(1)`, `R_y^(2)` is non-additive, lift-sensitive on `K/𝒪`, and has a non-subring
   stabilizer (`1, t^5 ∈ Stab(R_{t^{-5}}^(2))` yet `1 + t^5 ∉ Stab`); nonetheless it still obeys
   exact unit-scaling orbit rigidity `R_{a y}^(2) = a⁻¹ R_y^(2)`.
4. **Exact `p^2`-Divisibility Cutoff, Exact Coset Projection, Frobenius-Square Identity,
   Annihilator Ideal, and Universal `K^{p^2}` Projected Sum Collapse**
   (`not_W2Zero_of_order_neg_not_dvd_sq`, `R2_eq_m_pow_of_le_sq`, `R2_mod_m_iff_wp_Kp`,
    `R2_frob_square_mod_m`, `R2_add_R2_mod_m_eq_Kp2`, `Stab_R2_inter_m_eq`):
   For every pole `y` of depth `M ≥ 1`: `R_y^(2) = 𝔪^{M+1}` for `M ≤ p^2`,
   `Stab(R_y^(2)) ∩ 𝔪 = 𝔪^{p^2 ⌊(M-1)/p^2⌋ + 1}`, `π_{p m + 1}(R_{z^p}^(2)) = (R_z^(1))^p`,
   and for all `y, z ∈ K^{p^2} \ 𝒪` with `v(z) < v(y) = -p^2 m_1`,
   `π_{p^2 m_1 + 1}(R_y^(2) + R_z^(2)) = ((𝔪 ∩ 𝒪^p) + 𝔪^{N(p m_1)})^p`.
5. **Frobenius Pullback & Two-Variable `W_2` Projection Collapse**
   (`frobPullbackR2_pow_p`, `frobPullbackR2_of_not_dvd`, `Q2_eq_R2_p2`,
    `K2_unit_mul`, `K2_fst_proj_eq_R1`):
   `F⁻¹(R_{z^p}^(2)) = R_z^(2)`, `F⁻¹(R_y^(2)) = 𝔪^{⌊M/p⌋+1}` for `p ∤ M`,
   `{u ∈ 𝔪 | (u y, u^2 y^2) ∈ ℘_2} = R_y^(2)` at `p = 2`, and
   `π_1({(u, v) ∈ 𝔪^2 | (u y, v y^p) ∈ ℘_2}) = R_y^(1)` identically for all poles `y`.
6. **Arbitrary-Depth `W_2` Outer Commitment & Full `W_2` Two-Scale Reciprocal-Linear Decoupling**
   (`w2_moore2_arbitrary_depth`, `w2_outer_commitment_Kp8`,
    `w2_twoscale_reciprocal_linear_decoupling`, `w2_collision_zone_defeat_p2`):
   Every `y ∈ K^{p^{12}} \ 𝒪` (covering all 4 §5A spoofs) admits an arbitrary-depth outer
   commitment `u ∈ K^{p^8}` and a simultaneous 4-equation linear + reciprocal `W_2` witness `w`
   (and at `p = 2`, matches all 8 shifted collision-zone rational classes directly in
   `W_2(𝔽_2((t))) / ℘_2`).
-/

noncomputable section

namespace MVLean.Research.LaurentDecidability.WittLengthTwoAS

open HahnSeries PowerSeries
open MVLean.Research.LaurentDecidability.MovingAS

/-! ## Section 1: Length-2 Witt Vectors `W_2(K)`, Carry Polynomial `S_1`, and `℘_2` -/

section WittBasics

/-- The `k`-th coefficient `-(C(p, k) / p) mod p` of the length-2 Witt carry polynomial `S_1`. -/
def wittCarryCoeff (p k : ℕ) : ZMod p :=
  -(((Nat.choose p k / p : ℕ) : ZMod p))

/-- The length-2 Witt addition carry polynomial `S_1(x, y) = -∑_{k=1}^{p-1} (C(p,k)/p) x^k y^{p-k}`
over `K p = 𝔽_p((t))`. -/
def wittS1 (p : ℕ) (x y : K p) : K p :=
  ∑ k ∈ Finset.Ico 1 p, HahnSeries.C (wittCarryCoeff p k) * x ^ k * y ^ (p - k)

/-- Length-2 Witt vectors over `K p`, represented as pairs `(a, b) ∈ K p × K p`. -/
abbrev W2 (p : ℕ) := K p × K p

/-- Witt addition on `W_2(K p)`. -/
def w2Add (p : ℕ) (x y : W2 p) : W2 p :=
  (x.1 + y.1, x.2 + y.2 + wittS1 p x.1 y.1)

/-- Witt negation on `W_2(K p)` (uniform for `p = 2` and odd primes `p`). -/
def w2Neg (p : ℕ) (x : W2 p) : W2 p :=
  (-x.1, -x.2 - wittS1 p x.1 (-x.1))

/-- Witt subtraction on `W_2(K p)`. -/
def w2Sub (p : ℕ) (x y : W2 p) : W2 p :=
  w2Add p x (w2Neg p y)

/-- Witt Frobenius endomorphism `F(a, b) = (a^p, b^p)` on `W_2(K p)`. -/
def w2Frob (p : ℕ) (x : W2 p) : W2 p :=
  (x.1 ^ p, x.2 ^ p)

/-- Artin–Schreier–Witt operator `℘_2(x) = F(x) -_W x` on `W_2(K p)`. -/
def w2Wp (p : ℕ) (x : W2 p) : W2 p :=
  w2Sub p (w2Frob p x) x

/-- `W2Zero p x` means `x ∈ ℘_2(W_2(K p))`. -/
def W2Zero (p : ℕ) (x : W2 p) : Prop :=
  ∃ u : W2 p, w2Wp p u = x

/-- `W2Eq p x y` means `[x] = [y]` in `W_2(K p) / ℘_2(W_2(K p))`, i.e., `x -_W y ∈ ℘_2(W_2(K p))`. -/
def W2Eq (p : ℕ) (x y : W2 p) : Prop :=
  W2Zero p (w2Sub p x y)

/-- Length-2 Artin–Schreier–Witt zero-kernel `R_y^(2) = {u ∈ 𝔪 | (u y, 0) ∈ ℘_2(W_2(K))}`. -/
def R2 (p : ℕ) (y : K p) : Set (K p) :=
  { u | u ∈ m_ideal p 1 ∧ W2Zero p (u * y, 0) }

/-- Frobenius-pullback of `R_y^(2)`: `F⁻¹(R_y^(2)) = {u ∈ 𝔪 | (u^p y, 0) ∈ ℘_2(W_2(K))}`. -/
def FrobPullbackR2 (p : ℕ) (y : K p) : Set (K p) :=
  { u | u ∈ m_ideal p 1 ∧ W2Zero p (u ^ p * y, 0) }

/-- Two-variable length-2 kernel `K_y^(2) = {(u, v) ∈ 𝔪^2 | (u y, v y^p) ∈ ℘_2(W_2(K))}`. -/
def K2 (p : ℕ) (y : K p) : Set (K p × K p) :=
  { uv | uv.1 ∈ m_ideal p 1 ∧ uv.2 ∈ m_ideal p 1 ∧ W2Zero p (uv.1 * y, uv.2 * y ^ p) }

variable {p : ℕ} [Fact p.Prime]

lemma wittS1_zero_left (y : K p) : wittS1 p 0 y = 0 := by
  unfold wittS1
  apply Finset.sum_eq_zero
  intro k hk
  have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
  rw [zero_pow (by omega), mul_zero, zero_mul]

lemma wittS1_zero_right (x : K p) : wittS1 p x 0 = 0 := by
  unfold wittS1
  apply Finset.sum_eq_zero
  intro k hk
  have hkp : k < p := (Finset.mem_Ico.mp hk).2
  rw [zero_pow (by omega), mul_zero]

lemma wittS1_comm (x y : K p) : wittS1 p x y = wittS1 p y x := by
  unfold wittS1
  refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Ico] at hk ⊢
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_Ico] at hk₁ hk₂
    omega
  · intro k hk
    rw [Finset.mem_Ico] at hk
    refine ⟨p - k, Finset.mem_Ico.mpr (by omega), by omega⟩
  · intro k hk
    rw [Finset.mem_Ico] at hk
    have hsub : p - (p - k) = k := by omega
    rw [hsub]
    have hch : Nat.choose p (p - k) = Nat.choose p k := Nat.choose_symm (by omega)
    dsimp [wittCarryCoeff]
    rw [hch]
    ring

lemma wittS1_mul_left (c x y : K p) : wittS1 p (c * x) (c * y) = c ^ p * wittS1 p x y := by
  unfold wittS1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [Finset.mem_Ico] at hk
  rw [mul_pow, mul_pow]
  have hpow : c ^ k * c ^ (p - k) = c ^ p := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
  calc HahnSeries.C (wittCarryCoeff p k) * (c ^ k * x ^ k) * (c ^ (p - k) * y ^ (p - k))
      = (c ^ k * c ^ (p - k)) * (HahnSeries.C (wittCarryCoeff p k) * x ^ k * y ^ (p - k)) := by ring
    _ = c ^ p * (HahnSeries.C (wittCarryCoeff p k) * x ^ k * y ^ (p - k)) := by rw [hpow]

lemma wittS1_pow_p (x y : K p) : wittS1 p (x ^ p) (y ^ p) = (wittS1 p x y) ^ p := by
  unfold wittS1
  rw [sum_pow_char]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [mul_pow, mul_pow]
  have hC : (HahnSeries.C (wittCarryCoeff p k) : K p) ^ p = HahnSeries.C (wittCarryCoeff p k) := by
    rw [← map_pow, ZMod.pow_card]
  rw [hC, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm p k, mul_comm p (p - k)]

/-- Explicit `p = 2` formula: `S_1(x, y) = x * y`. -/
lemma wittS1_p2 (x y : K 2) : wittS1 2 x y = x * y := by
  unfold wittS1 wittCarryCoeff
  have hI : Finset.Ico 1 2 = {1} := by decide
  rw [hI, Finset.sum_singleton]
  have h1 : (-(↑(Nat.choose 2 1 / 2) : ZMod 2)) = 1 := by decide
  rw [h1]
  simp

/-- Explicit `p = 3` formula: `S_1(x, y) = -(x * y^2 + x^2 * y)`. -/
lemma wittS1_p3 (x y : K 3) : wittS1 3 x y = -(x * y ^ 2 + x ^ 2 * y) := by
  unfold wittS1 wittCarryCoeff
  have hI : Finset.Ico 1 3 = {1, 2} := by decide
  rw [hI, Finset.sum_pair (by decide)]
  have h1 : (-(↑(Nat.choose 3 1 / 3) : ZMod 3)) = -1 := by decide
  have h2 : (-(↑(Nat.choose 3 2 / 3) : ZMod 3)) = -1 := by decide
  rw [h1, h2, map_neg, map_one]
  ring

/-- Helper: integer Witt carry polynomial in `MvPolynomial (Fin 3) ℤ`. -/
private def wittS1Z (p : ℕ) (A B : MvPolynomial (Fin 3) ℤ) : MvPolynomial (Fin 3) ℤ :=
  -(∑ k ∈ Finset.Ico 1 p, ((Nat.choose p k / p : ℕ) : MvPolynomial (Fin 3) ℤ) * A ^ k * B ^ (p - k))

private lemma p_mul_wittS1Z (A B : MvPolynomial (Fin 3) ℤ) :
    (p : MvPolynomial (Fin 3) ℤ) * wittS1Z p A B = A ^ p + B ^ p - (A + B) ^ p := by
  have hp : Nat.Prime p := Fact.out
  have hp_pos : 0 < p := hp.pos
  have hbin : (A + B) ^ p =
      A ^ p + B ^ p + ∑ k ∈ Finset.Ico 1 p, (Nat.choose p k : MvPolynomial (Fin 3) ℤ) * A ^ k * B ^ (p - k) := by
    rw [add_pow]
    have hsplit : Finset.range (p + 1) = insert 0 (insert p (Finset.Ico 1 p)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, Nat.sub_zero,
      Nat.sub_self, one_mul, mul_one]
    have hsum : ∑ k ∈ Finset.Ico 1 p, A ^ k * B ^ (p - k) * (Nat.choose p k : MvPolynomial (Fin 3) ℤ) =
        ∑ k ∈ Finset.Ico 1 p, (Nat.choose p k : MvPolynomial (Fin 3) ℤ) * A ^ k * B ^ (p - k) :=
      Finset.sum_congr rfl (fun k _ => by ring)
    rw [hsum]
    ring
  rw [hbin]
  unfold wittS1Z
  rw [mul_neg, Finset.mul_sum]
  have hterm : ∑ k ∈ Finset.Ico 1 p,
      (p : MvPolynomial (Fin 3) ℤ) * (((Nat.choose p k / p : ℕ) : MvPolynomial (Fin 3) ℤ) * A ^ k * B ^ (p - k)) =
      ∑ k ∈ Finset.Ico 1 p, (Nat.choose p k : MvPolynomial (Fin 3) ℤ) * A ^ k * B ^ (p - k) := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_Ico] at hk
    have hdvd : p ∣ Nat.choose p k := by
      have hnd_fact : ∀ n : ℕ, n < p → ¬ (p ∣ n.factorial) := by
        intro n
        induction n with
        | zero => intro _ hd; exact hp.not_dvd_one hd
        | succ m ih =>
          intro hlt hd
          rw [Nat.factorial_succ] at hd
          rcases hp.dvd_mul.mp hd with h1 | h2
          · exact absurd (Nat.le_of_dvd (Nat.succ_pos m) h1) (by omega)
          · exact ih (by omega) h2
      have hfact := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt hk.2)
      have hdvd_lhs : p ∣ Nat.choose p k * k.factorial * (p - k).factorial := by
        rw [hfact]; exact Nat.dvd_factorial hp.pos le_rfl
      have hnd1 : ¬ (p ∣ k.factorial) := hnd_fact k hk.2
      have hnd2 : ¬ (p ∣ (p - k).factorial) := hnd_fact (p - k) (by omega)
      exact (hp.dvd_mul.mp ((hp.dvd_mul.mp hdvd_lhs).resolve_right hnd2)).resolve_right hnd1
    have hmul : p * (Nat.choose p k / p) = Nat.choose p k := Nat.mul_div_cancel' hdvd
    have hcast : (p : MvPolynomial (Fin 3) ℤ) * ((Nat.choose p k / p : ℕ) : MvPolynomial (Fin 3) ℤ) =
        (Nat.choose p k : MvPolynomial (Fin 3) ℤ) := by
      rw [← Nat.cast_mul, hmul]
    rw [← mul_assoc, ← mul_assoc, hcast]
  rw [hterm]
  ring

private lemma wittS1Z_cocycle (A B C : MvPolynomial (Fin 3) ℤ) :
    wittS1Z p A B + wittS1Z p (A + B) C = wittS1Z p A (B + C) + wittS1Z p B C := by
  have hp_ne : (p : MvPolynomial (Fin 3) ℤ) ≠ 0 := by
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  apply mul_left_cancel₀ hp_ne
  rw [mul_add, mul_add, p_mul_wittS1Z, p_mul_wittS1Z, p_mul_wittS1Z, p_mul_wittS1Z]
  ring

/-- **Witt 2-cocycle identity (ALL primes `p`)**:
`S_1(x, y) + S_1(x + y, z) = S_1(x, y + z) + S_1(y, z)`. -/
theorem wittS1_cocycle (x y z : K p) :
    wittS1 p x y + wittS1 p (x + y) z = wittS1 p x (y + z) + wittS1 p y z := by
  let f : MvPolynomial (Fin 3) ℤ →+* K p := MvPolynomial.eval₂Hom (Int.castRingHom (K p)) ![x, y, z]
  have heval : ∀ A B : MvPolynomial (Fin 3) ℤ, f (wittS1Z p A B) = wittS1 p (f A) (f B) := by
    intro A B
    unfold wittS1Z wittS1 wittCarryCoeff
    rw [map_neg, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_mul, map_mul, map_pow, map_pow, map_natCast]
    have hC : HahnSeries.C (-((Nat.choose p k / p : ℕ) : ZMod p)) = -((Nat.choose p k / p : ℕ) : K p) := by
      rw [map_neg, map_natCast]
    rw [hC]
    ring
  have hcoc := congrArg f (wittS1Z_cocycle (p := p) (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2))
  simp only [map_add, heval, f, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at hcoc
  exact hcoc

lemma wittS1_neg_self_eq_zero_of_odd (hp_odd : p ≠ 2) (x : K p) : wittS1 p x (-x) = 0 := by
  have hp : p.Prime := Fact.out
  have hodd : Odd p := hp.odd_of_ne_two hp_odd
  let f : MvPolynomial (Fin 3) ℤ →+* K p := MvPolynomial.eval₂Hom (Int.castRingHom (K p)) ![x, 0, 0]
  have hZ : wittS1Z p (MvPolynomial.X 0) (-(MvPolynomial.X 0)) = 0 := by
    have hp_ne : (p : MvPolynomial (Fin 3) ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    apply mul_left_cancel₀ hp_ne
    rw [p_mul_wittS1Z, mul_zero, add_neg_cancel, zero_pow hp.ne_zero, sub_zero,
      Odd.neg_pow hodd, add_neg_cancel]
  have heval : f (wittS1Z p (MvPolynomial.X 0) (-(MvPolynomial.X 0))) = wittS1 p x (-x) := by
    unfold wittS1Z wittS1 wittCarryCoeff
    rw [map_neg, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_mul, map_mul, map_pow, map_pow, map_natCast, map_neg]
    simp only [f, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero]
    have hC : HahnSeries.C (-((Nat.choose p k / p : ℕ) : ZMod p)) = -((Nat.choose p k / p : ℕ) : K p) := by
      rw [map_neg, map_natCast]
    rw [hC]; ring
  rw [← heval, hZ, map_zero]

/-! ### Group Laws on `W_2(K p)` and Exact `℘_2` Characterization -/

lemma w2Add_zero (x : W2 p) : w2Add p x (0, 0) = x := by
  apply Prod.ext <;> simp [w2Add, wittS1_zero_right]

lemma zero_w2Add (x : W2 p) : w2Add p (0, 0) x = x := by
  apply Prod.ext <;> simp [w2Add, wittS1_zero_left]

lemma w2Add_comm (x y : W2 p) : w2Add p x y = w2Add p y x := by
  apply Prod.ext
  · exact add_comm x.1 y.1
  · dsimp [w2Add]; rw [add_comm x.2 y.2, wittS1_comm]

lemma w2Add_assoc (x y z : W2 p) : w2Add p (w2Add p x y) z = w2Add p x (w2Add p y z) := by
  apply Prod.ext
  · exact add_assoc x.1 y.1 z.1
  · dsimp [w2Add]
    have h := wittS1_cocycle (p := p) x.1 y.1 z.1
    linear_combination h

lemma w2Add_neg (x : W2 p) : w2Add p x (w2Neg p x) = (0, 0) := by
  apply Prod.ext
  · exact add_neg_cancel x.1
  · dsimp [w2Add, w2Neg]; ring

lemma w2Sub_self (x : W2 p) : w2Sub p x x = (0, 0) := w2Add_neg x

lemma w2Neg_w2Add (x y : W2 p) : w2Neg p (w2Add p x y) = w2Add p (w2Neg p x) (w2Neg p y) := by
  have hsum : w2Add p (w2Add p x y) (w2Add p (w2Neg p x) (w2Neg p y)) = (0, 0) := by
    calc w2Add p (w2Add p x y) (w2Add p (w2Neg p x) (w2Neg p y))
        = w2Add p (w2Add p x (w2Neg p x)) (w2Add p y (w2Neg p y)) := by
            rw [w2Add_assoc, ← w2Add_assoc y, w2Add_comm y (w2Neg p x), w2Add_assoc (w2Neg p x),
              ← w2Add_assoc]
      _ = (0, 0) := by rw [w2Add_neg, w2Add_neg, w2Add_zero]
  have h1 := congrArg (w2Add p (w2Neg p (w2Add p x y))) hsum
  rw [← w2Add_assoc, w2Add_comm (w2Neg p _), w2Add_neg, zero_w2Add, w2Add_zero] at h1
  exact h1.symm

lemma w2Neg_w2Neg (x : W2 p) : w2Neg p (w2Neg p x) = x := by
  have h1 := congrArg (w2Add p (w2Neg p (w2Neg p x))) (w2Add_neg x)
  rw [← w2Add_assoc, w2Add_comm (w2Neg p (w2Neg p x)) x, w2Add_assoc,
    w2Add_comm (w2Neg p (w2Neg p x)) (w2Neg p x), w2Add_neg, w2Add_zero, w2Add_zero] at h1
  exact h1.symm

lemma w2Sub_eq_zero_iff (x y : W2 p) : w2Sub p x y = (0, 0) ↔ x = y := by
  constructor
  · intro h
    have h1 := congrArg (fun z => w2Add p z y) h
    dsimp [w2Sub] at h1
    rw [w2Add_assoc, w2Add_comm (w2Neg p y) y, w2Add_neg, w2Add_zero, zero_w2Add] at h1
    exact h1
  · rintro rfl; exact w2Sub_self x

lemma w2Frob_add (x y : W2 p) : w2Frob p (w2Add p x y) = w2Add p (w2Frob p x) (w2Frob p y) := by
  apply Prod.ext
  · dsimp [w2Frob, w2Add]; exact add_pow_char x.1 y.1 p
  · dsimp [w2Frob, w2Add]
    rw [add_pow_char, add_pow_char, wittS1_pow_p]

lemma w2Frob_neg (x : W2 p) : w2Frob p (w2Neg p x) = w2Neg p (w2Frob p x) := by
  have h := congrArg (w2Frob p) (w2Add_neg x)
  rw [w2Frob_add] at h
  have hf0 : w2Frob p (0, 0) = (0, 0) := by
    apply Prod.ext <;> simp [w2Frob, zero_pow (prime_ne_zero (p := p))]
  rw [hf0] at h
  have h1 := congrArg (w2Add p (w2Neg p (w2Frob p x))) h
  rw [← w2Add_assoc, w2Add_comm (w2Neg p _) (w2Frob p x), w2Add_neg, zero_w2Add, w2Add_zero] at h1
  exact h1

lemma w2Wp_add (x y : W2 p) : w2Wp p (w2Add p x y) = w2Add p (w2Wp p x) (w2Wp p y) := by
  dsimp [w2Wp, w2Sub]
  rw [w2Frob_add, w2Neg_w2Add, w2Add_assoc, ← w2Add_assoc (w2Frob p y),
    w2Add_comm (w2Frob p y) (w2Neg p x), w2Add_assoc (w2Neg p x), ← w2Add_assoc]

lemma w2Wp_neg (x : W2 p) : w2Wp p (w2Neg p x) = w2Neg p (w2Wp p x) := by
  dsimp [w2Wp, w2Sub]
  rw [w2Frob_neg, w2Neg_w2Add, w2Neg_w2Neg]

lemma w2Zero_zero : W2Zero p (0, 0) := by
  refine ⟨(0, 0), ?_⟩
  dsimp [w2Wp, w2Sub, w2Frob, w2Neg, w2Add]
  ext <;> simp [zero_pow (prime_ne_zero (p := p)), wittS1_zero_left]

lemma w2Zero_add {x y : W2 p} (hx : W2Zero p x) (hy : W2Zero p y) : W2Zero p (w2Add p x y) := by
  rcases hx with ⟨u, rfl⟩; rcases hy with ⟨v, rfl⟩
  exact ⟨w2Add p u v, w2Wp_add u v⟩

lemma w2Zero_neg {x : W2 p} (hx : W2Zero p x) : W2Zero p (w2Neg p x) := by
  rcases hx with ⟨u, rfl⟩
  exact ⟨w2Neg p u, w2Wp_neg u⟩

lemma w2Zero_sub {x y : W2 p} (hx : W2Zero p x) (hy : W2Zero p y) : W2Zero p (w2Sub p x y) :=
  w2Zero_add hx (w2Zero_neg hy)

lemma w2Eq_refl (x : W2 p) : W2Eq p x x := by
  rw [W2Eq, w2Sub_self]; exact w2Zero_zero

lemma w2Eq_symm {x y : W2 p} (h : W2Eq p x y) : W2Eq p y x := by
  have hneg := w2Zero_neg h
  dsimp [w2Sub] at hneg
  rw [w2Neg_w2Add, w2Neg_w2Neg, w2Add_comm] at hneg
  exact hneg

lemma w2Eq_trans {x y z : W2 p} (h₁ : W2Eq p x y) (h₂ : W2Eq p y z) : W2Eq p x z := by
  have hsum := w2Zero_add h₁ h₂
  have heq : w2Add p (w2Sub p x y) (w2Sub p y z) = w2Sub p x z := by
    dsimp [w2Sub]
    rw [w2Add_assoc, ← w2Add_assoc (w2Neg p y), w2Add_comm (w2Neg p y) y, w2Add_neg, zero_w2Add]
  rwa [heq] at hsum

lemma w2Eq_add {x₁ y₁ x₂ y₂ : W2 p} (h₁ : W2Eq p x₁ y₁) (h₂ : W2Eq p x₂ y₂) :
    W2Eq p (w2Add p x₁ x₂) (w2Add p y₁ y₂) := by
  have hsum := w2Zero_add h₁ h₂
  have heq : w2Add p (w2Sub p x₁ y₁) (w2Sub p x₂ y₂) = w2Sub p (w2Add p x₁ x₂) (w2Add p y₁ y₂) := by
    dsimp [w2Sub]
    rw [w2Neg_w2Add, w2Add_assoc, ← w2Add_assoc (w2Neg p y₁),
      w2Add_comm (w2Neg p y₁) x₂, w2Add_assoc x₂, ← w2Add_assoc]
  rwa [heq] at hsum

lemma w2Eq_sub {x₁ y₁ x₂ y₂ : W2 p} (h₁ : W2Eq p x₁ y₁) (h₂ : W2Eq p x₂ y₂) :
    W2Eq p (w2Sub p x₁ x₂) (w2Sub p y₁ y₂) := by
  have hneg : W2Eq p (w2Neg p x₂) (w2Neg p y₂) := by
    dsimp [W2Eq, w2Sub]
    rw [w2Neg_w2Neg, w2Add_comm]
    exact w2Eq_symm h₂
  exact w2Eq_add h₁ hneg

lemma w2Zero_iff_w2Eq_zero (x : W2 p) : W2Zero p x ↔ W2Eq p x (0, 0) := by
  have hneg0 : w2Neg p (0, 0) = (0, 0) := by
    ext <;> simp [w2Neg, wittS1_zero_left]
  rw [W2Eq, w2Sub, hneg0, w2Add_zero]

omit [Fact p.Prime] in
/-- **Simultaneous Frobenius invariance in `W_2(K) / ℘_2(W_2(K))`**:
`[(a^p, b^p)] = [(a, b)]`. -/
theorem w2Eq_frob (x : W2 p) : W2Eq p (w2Frob p x) x :=
  ⟨x, rfl⟩

/-- Iterated Frobenius invariance in `W_2(K) / ℘_2(W_2(K))`:
`[(a^{p^n}, b^{p^n})] = [(a, b)]`. -/
theorem w2Eq_frob_pow (a b : K p) (n : ℕ) : W2Eq p (a ^ (p ^ n), b ^ (p ^ n)) (a, b) := by
  induction n with
  | zero => simpa using w2Eq_refl (p := p) (a, b)
  | succ k ih =>
    have h1 : (a ^ (p ^ (k + 1)), b ^ (p ^ (k + 1))) = w2Frob p (a ^ (p ^ k), b ^ (p ^ k)) := by
      dsimp [w2Frob]; rw [pow_succ, pow_mul, pow_mul]
    rw [h1]
    exact w2Eq_trans (w2Eq_frob _) ih

/-- Verschiebung compatibility: `(0, b) ∈ ℘_2(W_2(K)) ↔ b ∈ ℘_1(K)`. -/
lemma w2Zero_V_iff (b : K p) : W2Zero p (0, b) ↔ ASZero p b := by
  constructor
  · rintro ⟨⟨u, v⟩, huv⟩
    have hadd : w2Add p (0, b) (u, v) = w2Frob p (u, v) := by
      have h1 := congrArg (fun z => w2Add p z (u, v)) huv
      dsimp [w2Wp, w2Sub] at h1
      rw [w2Add_assoc, w2Add_comm (w2Neg p (u, v)) (u, v), w2Add_neg, w2Add_zero] at h1
      exact h1.symm
    have h2 := congrArg Prod.snd hadd
    dsimp [w2Add, w2Frob] at h2
    rw [wittS1_zero_left, add_zero] at h2
    exact ⟨v, by dsimp [wp]; linear_combination -h2⟩
  · rintro ⟨v, rfl⟩
    refine ⟨(0, v), ?_⟩
    dsimp [w2Wp, w2Sub, w2Frob, w2Neg, w2Add, wp]
    ext
    · simp [zero_pow (prime_ne_zero (p := p))]
    · simp [zero_pow (prime_ne_zero (p := p)), wittS1_zero_left, sub_eq_add_neg]

lemma w2Eq_V_iff (b₁ b₂ : K p) : W2Eq p (0, b₁) (0, b₂) ↔ ASEq p b₁ b₂ := by
  have hsub : w2Sub p (0, b₁) (0, b₂) = (0, b₁ - b₂) := by
    ext <;> simp [w2Sub, w2Add, w2Neg, wittS1_zero_left, sub_eq_add_neg]
  rw [W2Eq, hsub, w2Zero_V_iff, ASEq]

/-- **Exact Pure-Ring Characterization of `℘_2(W_2(K))` (ALL primes `p`)**:
`(a, b) ∈ ℘_2(W_2(K)) ↔ ∃ u v, ℘_1(u) = a ∧ ℘_1(v) = b + S_1(u, a)`. -/
theorem mem_W2Zero_iff (a b : K p) :
    W2Zero p (a, b) ↔ ∃ u v : K p, wp p u = a ∧ wp p v = b + wittS1 p u a := by
  constructor
  · rintro ⟨⟨u, v⟩, huv⟩
    have hadd : w2Add p (u, v) (a, b) = w2Frob p (u, v) := by
      have h1 := congrArg (w2Add p (u, v)) huv
      dsimp [w2Wp, w2Sub] at h1
      rw [w2Add_comm (u, v), w2Add_assoc, w2Add_comm (w2Neg p (u, v)) (u, v),
        w2Add_neg, w2Add_zero] at h1
      exact h1.symm
    have h1 := congrArg Prod.fst hadd
    have h2 := congrArg Prod.snd hadd
    dsimp [w2Add, w2Frob] at h1 h2
    refine ⟨u, v, ?_, ?_⟩
    · dsimp [wp]; linear_combination -h1
    · dsimp [wp]; linear_combination -h2
  · rintro ⟨u, v, hu, hv⟩
    refine ⟨(u, v), ?_⟩
    have hadd : w2Add p (u, v) (a, b) = w2Frob p (u, v) := by
      apply Prod.ext
      · dsimp [w2Add, w2Frob]; dsimp [wp] at hu; linear_combination -hu
      · dsimp [w2Add, w2Frob]; dsimp [wp] at hv; linear_combination -hv
    have h1 := congrArg (w2Add p (w2Neg p (u, v))) hadd
    rw [← w2Add_assoc, w2Add_comm (w2Neg p (u, v)) (u, v), w2Add_neg, zero_w2Add] at h1
    dsimp [w2Wp, w2Sub]
    rw [w2Add_comm]
    exact h1.symm

/-- Explicit `p = 2` pure-ring characterization:
`(a, b) ∈ ℘_2(W_2(𝔽_2((t)))) ↔ ∃ u v, u^2 + u = a ∧ v^2 + v = b + u * a`. -/
theorem mem_W2Zero_p2_iff (a b : K 2) :
    W2Zero 2 (a, b) ↔ ∃ u v : K 2, u ^ 2 + u = a ∧ v ^ 2 + v = b + u * a := by
  rw [mem_W2Zero_iff]
  have hchar : ∀ x : K 2, x ^ 2 - x = x ^ 2 + x := by
    intro x
    have h2 : (2 : K 2) = 0 := CharP.cast_eq_zero (K 2) 2
    have hx : -x = x := by linear_combination -x * h2
    rw [sub_eq_add_neg, hx]
  simp only [wp, wittS1_p2, hchar]

/-- **Root-independence of the secondary Artin–Schreier–Witt obstruction**:
if `℘_1(u₁) = a` and `℘_1(u₂) = a`, then `[S_1(u₁, a)] = [S_1(u₂, a)]` in `K / ℘_1(K)`. -/
theorem wittS1_root_indep {u₁ u₂ a : K p} (h₁ : wp p u₁ = a) (h₂ : wp p u₂ = a) :
    ASEq p (wittS1 p u₁ a) (wittS1 p u₂ a) := by
  have hdiff_wp : wp p (u₁ - u₂) = 0 := by
    dsimp [wp] at h₁ h₂ ⊢
    rw [sub_pow_char]; linear_combination h₁ - h₂
  have hpow_eq : (u₁ - u₂) ^ p = u₁ - u₂ := by
    dsimp [wp] at hdiff_wp; linear_combination hdiff_wp
  let c : K p := u₁ - u₂
  have hu₁ : u₁ = c + u₂ := by dsimp [c]; ring
  have hcoc := wittS1_cocycle (p := p) c u₂ a
  have hu₂a : u₂ + a = u₂ ^ p := by dsimp [wp] at h₂; linear_combination -h₂
  rw [← hu₁, hu₂a] at hcoc
  have hcp : wittS1 p c (u₂ ^ p) = (wittS1 p c u₂) ^ p := by
    conv_lhs => dsimp only [c]; rw [← hpow_eq]
    exact wittS1_pow_p c u₂
  rw [hcp] at hcoc
  refine ⟨wittS1 p c u₂, ?_⟩
  dsimp [wp]
  linear_combination -hcoc

/-- **Exact Additivity Failure Criterion for `(a, 0) ∈ ℘_2(W_2(K))`**:
if `(a₁, 0), (a₂, 0) ∈ ℘_2(W_2(K))`, then `(a₁ + a₂, 0) ∈ ℘_2(W_2(K)) ↔ S_1(a₁, a₂) ∈ ℘_1(K)`. -/
theorem W2Zero_add_zero_iff {a₁ a₂ : K p} (h₁ : W2Zero p (a₁, 0)) (h₂ : W2Zero p (a₂, 0)) :
    W2Zero p (a₁ + a₂, 0) ↔ ASZero p (wittS1 p a₁ a₂) := by
  have hsum : W2Zero p (a₁ + a₂, wittS1 p a₁ a₂) := by
    have := w2Zero_add h₁ h₂
    simpa [w2Add] using this
  have hsplit : w2Add p (a₁ + a₂, 0) (0, wittS1 p a₁ a₂) = (a₁ + a₂, wittS1 p a₁ a₂) := by
    ext <;> simp [w2Add, wittS1_zero_right]
  constructor
  · intro h12
    have hV : W2Zero p (0, wittS1 p a₁ a₂) := by
      have hsub := w2Zero_sub hsum h12
      have heq : w2Sub p (a₁ + a₂, wittS1 p a₁ a₂) (a₁ + a₂, 0) = (0, wittS1 p a₁ a₂) := by
        rw [← hsplit, w2Sub, w2Add_comm (a₁ + a₂, 0), w2Add_assoc, w2Add_neg, w2Add_zero]
      rwa [heq] at hsub
    exact (w2Zero_V_iff _).mp hV
  · intro hs
    have hV : W2Zero p (0, wittS1 p a₁ a₂) := (w2Zero_V_iff _).mpr hs
    have hsub := w2Zero_sub hsum hV
    have heq : w2Sub p (a₁ + a₂, wittS1 p a₁ a₂) (0, wittS1 p a₁ a₂) = (a₁ + a₂, 0) := by
      rw [← hsplit, w2Sub, w2Add_assoc, w2Add_neg, w2Add_zero]
    rwa [heq] at hsub

/-- **Exact `𝔪`-vanishing in `W_2(K)`**: every `(a, b) ∈ 𝔪 × 𝔪` lies in `℘_2(W_2(K))`. -/
theorem w2Zero_of_mem_m {a b : K p} (ha : a ∈ m_ideal p 1) (hb : b ∈ m_ideal p 1) :
    W2Zero p (a, b) := by
  rw [mem_W2Zero_iff]
  -- Pick the Hensel root `u ∈ 𝔪` with `wp p u = a`: since `a ∈ 𝔪`, `asZero_of_mem_m` gives some
  -- root `u₀`, and shifting by `u₀.coeff 0` puts `u ∈ 𝔪`!
  obtain ⟨u₀, hu₀⟩ := asZero_of_mem_m ha
  let u : K p := u₀ - HahnSeries.C (u₀.coeff 0)
  have hu_wp : wp p u = a := by
    dsimp [u, wp]
    rw [sub_pow_char, ← map_pow, ZMod.pow_card]
    have : u₀ ^ p - HahnSeries.C (u₀.coeff 0) - (u₀ - HahnSeries.C (u₀.coeff 0)) = u₀ ^ p - u₀ := by
      ring
    rw [this]; exact hu₀
  have huO : u₀ ∈ O_sub p := by
    by_contra hnot
    have hne : u₀ ≠ 0 := by rintro rfl; exact hnot zero_mem_O_sub
    have hlt : u₀.order < 0 := by
      change ¬ wt 0 ≤ u₀.orderTop at hnot
      rw [orderTop_eq_wt_order hne, wt_le_wt] at hnot
      omega
    have hwp_ord : (wp p u₀).orderTop = wt ((p : ℤ) * u₀.order) := by
      dsimp [wp]
      apply orderTop_sub_eq_wt_of_lt (orderTop_pow_of_ne_zero hne p)
      rw [orderTop_eq_wt_order hne, wt_le_wt]
      have hp1 : 1 < p := prime_one_lt (p := p)
      nlinarith
    rw [hu₀] at hwp_ord
    have h1 : wt 1 ≤ a.orderTop := ha
    rw [hwp_ord, wt_le_wt] at h1
    have hp0 : 0 < p := prime_pos (p := p)
    nlinarith
  have hu_m : u ∈ m_ideal p 1 := by
    rw [mem_m_ideal_iff_coeff_lt_zero]
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      change u₀.coeff 0 - (HahnSeries.single 0 (u₀.coeff 0)).coeff 0 = 0
      rw [coeff_single_same, sub_self]
    · change u₀.coeff k - (HahnSeries.single 0 (u₀.coeff 0)).coeff k = 0
      rw [(mem_O_sub_iff_coeff_neg_zero u₀).mp huO k (by omega), coeff_single_of_ne hk0, sub_self]
  have hs_m : wittS1 p u a ∈ m_ideal p 1 := by
    unfold wittS1
    change wt 1 ≤ (∑ k ∈ Finset.Ico 1 p,
      (HahnSeries.C (wittCarryCoeff p k) * u ^ k * a ^ (p - k) : K p)).orderTop
    have hsum : ∀ s : Finset ℕ, (∀ k ∈ s, k ∈ Finset.Ico 1 p) →
        wt 1 ≤ (∑ k ∈ s, HahnSeries.C (wittCarryCoeff p k) * u ^ k * a ^ (p - k)).orderTop := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp [orderTop_zero]
      | @insert k s hks ih =>
        intro hmem
        rw [Finset.sum_insert hks]
        apply wt_le_orderTop_add_same
        · have hk := Finset.mem_Ico.mp (hmem k (Finset.mem_insert_self k s))
          have hC : wt 0 ≤ (HahnSeries.C (wittCarryCoeff p k) : K p).orderTop := C_mem_O_sub _
          have huk : wt (k : ℤ) ≤ (u ^ k).orderTop := by
            have := wt_le_orderTop_pow k hu_m; simpa using this
          have hapk : wt ((p - k : ℕ) : ℤ) ≤ (a ^ (p - k)).orderTop := by
            have := wt_le_orderTop_pow (p - k) ha; simpa using this
          have h1 := wt_le_orderTop_mul hC huk
          have h2 := wt_le_orderTop_mul h1 hapk
          exact le_trans (wt_le_wt.mpr (by omega)) h2
        · exact ih (fun j hj => hmem j (Finset.mem_insert_of_mem hj))
    exact hsum _ (fun _ hk => hk)
  obtain ⟨v, hv⟩ := asZero_of_mem_m (add_mem_m_ideal hb hs_m)
  exact ⟨u, v, hu_wp, hv⟩

end WittBasics

/-! ## Section 2: Valuation Bounds on `S_1` and Quantitative `W_2` Perturbation Linearization -/

section W2Linearization

variable {p : ℕ} [Fact p.Prime]

lemma wt_le_orderTop_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → K p) (a : ℤ)
    (h : ∀ i ∈ s, wt a ≤ (f i).orderTop) : wt a ≤ (∑ i ∈ s, f i).orderTop := by
  induction s using Finset.induction_on with
  | empty => simp [orderTop_zero]
  | @insert i s his ih =>
    rw [Finset.sum_insert his]
    exact wt_le_orderTop_add_same (h i (Finset.mem_insert_self i s))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- Valuation lower bound on `wittS1 p x y` when every monomial `x^k y^{p-k}` (`1 ≤ k < p`)
has valuation at least `a`. -/
lemma wt_le_orderTop_wittS1 {x y : K p} {vx vy a : ℤ}
    (hx : wt vx ≤ x.orderTop) (hy : wt vy ≤ y.orderTop)
    (hbound : ∀ k : ℕ, 1 ≤ k → k < p → a ≤ (k : ℤ) * vx + ((p - k : ℕ) : ℤ) * vy) :
    wt a ≤ (wittS1 p x y).orderTop := by
  unfold wittS1
  apply wt_le_orderTop_finset_sum
  intro k hk
  rw [Finset.mem_Ico] at hk
  have hC : wt 0 ≤ (HahnSeries.C (wittCarryCoeff p k) : K p).orderTop := C_mem_O_sub _
  have hxk := wt_le_orderTop_pow k hx
  have hypk := wt_le_orderTop_pow (p - k) hy
  have h1 := wt_le_orderTop_mul (wt_le_orderTop_mul hC hxk) hypk
  refine le_trans (wt_le_wt.mpr ?_) h1
  have := hbound k hk.1 hk.2
  linarith

/-- Splitting off the linear-in-`y` term of `S_1(x, y)`:
`S_1(x, y) = -(x^{p-1} * y) + ∑_{j=2}^{p-1} c_j * x^{p-j} * y^j`. -/
lemma wittS1_eq_neg_linear_add_higher (x y : K p) :
    wittS1 p x y = -(x ^ (p - 1) * y) +
      ∑ j ∈ Finset.Ico 2 p, HahnSeries.C (wittCarryCoeff p j) * y ^ j * x ^ (p - j) := by
  have hp1 : 1 < p := prime_one_lt (p := p)
  rw [wittS1_comm]
  unfold wittS1
  have hsplit : Finset.Ico 1 p = insert 1 (Finset.Ico 2 p) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hc1 : wittCarryCoeff p 1 = -1 := by
    dsimp [wittCarryCoeff]
    rw [Nat.choose_one_right, Nat.div_self (prime_pos (p := p)), Nat.cast_one]
  rw [hc1, map_neg, map_one, pow_one]
  ring

/-- **Core `W_2` Perturbation Linearization Lemma (ALL primes `p`)**:
If `x` has pole depth `≤ A` (`wt (-A) ≤ x.orderTop`), `e ∈ 𝔪`, and every higher term
`x^{p-j} e^j` (`2 ≤ j < p`) lies in `𝔪`, then in `W_2(K) / ℘_2(W_2(K))`:
`(x + e, 0) ≡_2 (x, 0) +_W (0, x^{p-1} * e)`. -/
theorem w2_perturb_linearize {x e : K p} {A : ℕ} {ve : ℤ}
    (hx : wt (-(A : ℤ)) ≤ x.orderTop) (he_m : e ∈ m_ideal p 1) (he : wt ve ≤ e.orderTop)
    (hhi : ∀ j : ℕ, 2 ≤ j → j < p → (1 : ℤ) ≤ ((p - j : ℕ) : ℤ) * -(A : ℤ) + (j : ℤ) * ve) :
    W2Eq p (x + e, 0) (w2Add p (x, 0) (0, x ^ (p - 1) * e)) := by
  -- Note `(x + e, 0) = (x, 0) +_W (e, 0) -_W (0, S_1(x, e))`
  have hid : (x + e, (0 : K p)) = w2Add p (w2Add p (x, 0) (e, 0)) (0, -wittS1 p x e) := by
    ext
    · simp [w2Add]
    · simp [w2Add, wittS1_zero_right]
  rw [hid]
  -- `(e, 0) ≡_2 (0, 0)` since `e ∈ 𝔪`, so `(x, 0) +_W (e, 0) ≡_2 (x, 0)`
  have he0 : W2Eq p (e, 0) (0, 0) :=
    (w2Zero_iff_w2Eq_zero _).mp (w2Zero_of_mem_m he_m (zero_mem_m_ideal 1))
  have h1 : W2Eq p (w2Add p (x, 0) (e, 0)) (x, 0) := by
    simpa [w2Add_zero] using w2Eq_add (w2Eq_refl (x, 0)) he0
  -- `-S_1(x, e) - x^{p-1} e ∈ 𝔪` since higher terms are in `𝔪`
  have hdiff_m : -wittS1 p x e - x ^ (p - 1) * e ∈ m_ideal p 1 := by
    have hrem : -wittS1 p x e - x ^ (p - 1) * e =
        -(∑ j ∈ Finset.Ico 2 p, HahnSeries.C (wittCarryCoeff p j) * e ^ j * x ^ (p - j)) := by
      rw [wittS1_eq_neg_linear_add_higher]; ring
    rw [hrem]
    apply neg_mem_m_ideal
    change wt 1 ≤ (∑ j ∈ Finset.Ico 2 p,
      (HahnSeries.C (wittCarryCoeff p j) * e ^ j * x ^ (p - j) : K p)).orderTop
    apply wt_le_orderTop_finset_sum
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hC : wt 0 ≤ (HahnSeries.C (wittCarryCoeff p j) : K p).orderTop := C_mem_O_sub _
    have hej := wt_le_orderTop_pow j he
    have hxpj := wt_le_orderTop_pow (p - j) hx
    have hmul := wt_le_orderTop_mul (wt_le_orderTop_mul hC hej) hxpj
    refine le_trans (wt_le_wt.mpr ?_) hmul
    have := hhi j hj.1 hj.2
    linarith
  have h2 : W2Eq p (0, -wittS1 p x e) (0, x ^ (p - 1) * e) :=
    (w2Eq_V_iff _ _).mpr (asEq_of_sub_mem_m hdiff_m)
  exact w2Eq_add h1 h2

/-- **Zero-Perturbation Lemma in `W_2(K)` (ALL primes `p`)**:
If `wt (-A) ≤ x.orderTop` and `wt ((p - 1) * A + 1) ≤ e.orderTop`, then
`(x + e, b) ≡_2 (x, b)` in `W_2(K) / ℘_2(W_2(K))`. -/
theorem w2_perturb_zero {x e b : K p} {A : ℕ}
    (hx : wt (-(A : ℤ)) ≤ x.orderTop)
    (he : wt (((p - 1 : ℕ) : ℤ) * (A : ℤ) + 1) ≤ e.orderTop) :
    W2Eq p (x + e, b) (x, b) := by
  have hp1 : 1 ≤ p - 1 := by have := prime_one_lt (p := p); omega
  have hnn : (0 : ℤ) ≤ ((p - 1 : ℕ) : ℤ) * (A : ℤ) := by positivity
  have he_m : e ∈ m_ideal p 1 :=
    le_trans (wt_le_wt.mpr (by push_cast; linarith only [hnn])) he
  have hs_m : wittS1 p x e ∈ m_ideal p 1 := by
    change wt 1 ≤ (wittS1 p x e).orderTop
    apply wt_le_orderTop_wittS1 hx he
    intro k hk1 hkp
    have hpk1 : 1 ≤ p - k := by omega
    have hkle : (k : ℤ) ≤ ((p - 1 : ℕ) : ℤ) := by omega
    have h1 : ((p - 1 : ℕ) : ℤ) * (A : ℤ) + 1 ≤
        ((p - k : ℕ) : ℤ) * (((p - 1 : ℕ) : ℤ) * (A : ℤ) + 1) := by
      have : (1 : ℤ) ≤ ((p - k : ℕ) : ℤ) := by omega
      have hpos : (0 : ℤ) ≤ ((p - 1 : ℕ) : ℤ) * (A : ℤ) + 1 := by linarith only [hnn]
      nlinarith only [this, hpos]
    have h2 : ((p - 1 : ℕ) : ℤ) * -(A : ℤ) ≤ (k : ℤ) * -(A : ℤ) := by
      have hA : (0 : ℤ) ≤ (A : ℤ) := by omega
      nlinarith only [hkle, hA]
    linarith only [h1, h2]
  have hid : (x + e, b) = w2Add p (x, b) (e, -wittS1 p x e) := by
    apply Prod.ext <;> simp [w2Add]
  rw [hid]
  have hz : W2Eq p (e, -wittS1 p x e) (0, 0) :=
    (w2Zero_iff_w2Eq_zero _).mp (w2Zero_of_mem_m he_m (neg_mem_m_ideal hs_m))
  simpa [w2Add_zero] using w2Eq_add (w2Eq_refl (x, b)) hz

/-- Pole-depth bound on a root `u` of `℘_1(u) = a`: if `wt (-A) ≤ a.orderTop`, then
`wt (-(A / p : ℕ)) ≤ u.orderTop`! -/
lemma orderTop_wp_root_bound {u a : K p} {A : ℕ}
    (hu : wp p u = a) (ha : wt (-(A : ℤ)) ≤ a.orderTop) :
    wt (-((A / p : ℕ) : ℤ)) ≤ u.orderTop := by
  by_cases hu0 : u = 0
  · rw [hu0, orderTop_zero]; exact le_top
  · rw [orderTop_eq_wt_order hu0, wt_le_wt]
    by_cases hneg : u.order < 0
    · have hwp_ord : a.orderTop = wt ((p : ℤ) * u.order) := by
        rw [← hu]; dsimp [wp]
        apply orderTop_sub_eq_wt_of_lt (orderTop_pow_of_ne_zero hu0 p)
        rw [orderTop_eq_wt_order hu0, wt_le_wt]
        have := prime_one_lt (p := p); nlinarith
      rw [hwp_ord, wt_le_wt] at ha
      have hdiv : (p : ℤ) * ((A / p : ℕ) : ℤ) + ((A % p : ℕ) : ℤ) = (A : ℤ) := by
        exact_mod_cast Nat.div_add_mod A p
      have hrem : ((A % p : ℕ) : ℤ) < (p : ℤ) := by
        exact_mod_cast Nat.mod_lt A (prime_pos (p := p))
      have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast prime_pos (p := p)
      by_contra hlt
      have hle : u.order ≤ -((A / p : ℕ) : ℤ) - 1 := by omega
      nlinarith only [ha, hdiv, hrem, hp_pos, hle]
    · have hnn : (0 : ℤ) ≤ ((A / p : ℕ) : ℤ) := by positivity
      omega

/-- Quantitative bound on `W_2` residual: if `ASEq p x b` with `x` of pole depth `≤ A` and
`b, c` of pole depth `≤ B`, then there exists `δ ∈ K p` with
`wt (-((p - 1) * (A + B) + (A + B) / p + p * B)) ≤ δ.orderTop` such that
`(x, 0) ≡_2 (b, c) +_W (0, δ)` in `W_2(K) / ℘_2(W_2(K))`! -/
theorem w2Eq_residual_bound {x b c : K p} {A B : ℕ}
    (hx : wt (-(A : ℤ)) ≤ x.orderTop) (hb : wt (-(B : ℤ)) ≤ b.orderTop)
    (hc : wt (-(B : ℤ)) ≤ c.orderTop) (has : ASEq p x b) :
    ∃ δ : K p,
      wt (-(((p - 1) * (A + B) + (A + B) / p + p * B : ℕ) : ℤ)) ≤ δ.orderTop ∧
      W2Eq p (x, 0) (w2Add p (b, c) (0, δ)) := by
  have hp : 0 < p := prime_pos (p := p)
  have hp1 : 1 < p := prime_one_lt (p := p)
  obtain ⟨u, hu⟩ := has
  let δ : K p := -c - wittS1 p b (-b) + wittS1 p x (-b) + wittS1 p u (x - b)
  have hw2_eq : W2Eq p (x, 0) (w2Add p (b, c) (0, δ)) := by
    have hsub : w2Sub p (x, 0) (w2Add p (b, c) (0, δ)) = (x - b, -wittS1 p u (x - b)) := by
      have h1 : w2Sub p (x, 0) (w2Add p (b, c) (0, δ)) =
          w2Sub p (w2Sub p (x, 0) (b, c)) (0, δ) := by
        dsimp [w2Sub]; rw [w2Neg_w2Add, ← w2Add_assoc]
      rw [h1]
      apply Prod.ext
      · simp [w2Sub, w2Add, w2Neg, sub_eq_add_neg]
      · dsimp [w2Sub, w2Add, w2Neg, δ]
        rw [neg_zero, wittS1_zero_left, wittS1_zero_right]
        ring
    rw [W2Eq, hsub, mem_W2Zero_iff]
    exact ⟨u, 0, hu, by simp [wp, zero_pow hp.ne']⟩
  let S : ℕ := A + B
  let Q : ℕ := S / p
  have hxb_ord : wt (-(S : ℤ)) ≤ (x - b).orderTop :=
    wt_le_orderTop_sub_same (le_trans (wt_le_wt.mpr (by dsimp [S]; omega)) hx)
      (le_trans (wt_le_wt.mpr (by dsimp [S]; omega)) hb)
  have hu_ord : wt (-(Q : ℤ)) ≤ u.orderTop := orderTop_wp_root_bound hu hxb_ord
  have hs_u : wt (-(((p - 1) * S + Q : ℕ) : ℤ)) ≤ (wittS1 p u (x - b)).orderTop := by
    apply wt_le_orderTop_wittS1 hu_ord hxb_ord
    intro k hk1 hkp
    have hdiv_le : Q ≤ S := Nat.div_le_self S p
    have hsub_eq : (k : ℤ) + ((p - k : ℕ) : ℤ) = (p : ℤ) := by omega
    have hpm1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    have hstep : ((k : ℤ) - 1) * -(S : ℤ) ≤ ((k : ℤ) - 1) * -(Q : ℤ) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hcast : -(((p - 1) * S + Q : ℕ) : ℤ) = -(((p - 1 : ℕ) : ℤ) * (S : ℤ) + (Q : ℤ)) := by
      push_cast; ring
    rw [hcast, hpm1]
    have hlin : (k : ℤ) * -(Q : ℤ) + ((p - k : ℕ) : ℤ) * -(S : ℤ) -
        (-(((p : ℤ) - 1) * (S : ℤ) + (Q : ℤ))) =
        ((k : ℤ) - 1) * (-(Q : ℤ) - -(S : ℤ)) := by
      have : ((p - k : ℕ) : ℤ) = (p : ℤ) - (k : ℤ) := by omega
      rw [this]; ring
    linarith only [hstep, hlin]
  have hs_bb : wt (-((p * B : ℕ) : ℤ)) ≤ (wittS1 p b (-b)).orderTop := by
    apply wt_le_orderTop_wittS1 hb (by simpa [orderTop_neg] using hb)
    intro k hk1 hkp
    have : (k : ℤ) + ((p - k : ℕ) : ℤ) = (p : ℤ) := by omega
    push_cast; nlinarith
  have hs_xb : wt (-(((p - 1) * S + B : ℕ) : ℤ)) ≤ (wittS1 p x (-b)).orderTop := by
    apply wt_le_orderTop_wittS1 hx (by simpa [orderTop_neg] using hb)
    intro k hk1 hkp
    have hsub_eq : (k : ℤ) + ((p - k : ℕ) : ℤ) = (p : ℤ) := by omega
    have hpm1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    have hS_eq : (S : ℤ) = (A : ℤ) + (B : ℤ) := Nat.cast_add A B
    have h1 : (k : ℤ) * -(S : ℤ) ≤ (k : ℤ) * -(A : ℤ) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    have h2 : (((p - k : ℕ) : ℤ) - 1) * -(S : ℤ) ≤ (((p - k : ℕ) : ℤ) - 1) * -(B : ℤ) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hcast : -(((p - 1) * S + B : ℕ) : ℤ) = -(((p - 1 : ℕ) : ℤ) * (S : ℤ) + (B : ℤ)) := by
      push_cast; ring
    rw [hcast, hpm1]
    have hlin : (k : ℤ) * -(S : ℤ) + (((p - k : ℕ) : ℤ) - 1) * -(S : ℤ) - (B : ℤ) =
        -(((p : ℤ) - 1) * (S : ℤ) + (B : ℤ)) := by
      have : ((p - k : ℕ) : ℤ) = (p : ℤ) - (k : ℤ) := by omega
      rw [this]; ring
    linarith only [h1, h2, hlin]
  let M_tot : ℕ := (p - 1) * S + Q + p * B
  have hB_le_pB : B ≤ p * B := Nat.le_mul_of_pos_left B hp
  have hδ_ord : wt (-(M_tot : ℤ)) ≤ δ.orderTop := by
    dsimp only [δ]
    apply wt_le_orderTop_add_same
    · apply wt_le_orderTop_add_same
      · apply wt_le_orderTop_sub_same
        · rw [orderTop_neg]
          have : B ≤ M_tot := le_trans hB_le_pB (Nat.le_add_left _ _)
          exact le_trans (wt_le_wt.mpr (by omega)) hc
        · have : p * B ≤ M_tot := Nat.le_add_left _ _
          exact le_trans (wt_le_wt.mpr (by omega)) hs_bb
      · have : (p - 1) * S + B ≤ M_tot := by
          dsimp only [M_tot]
          have h1 : (p - 1) * S + B ≤ (p - 1) * S + p * B := Nat.add_le_add_left hB_le_pB _
          linarith only [h1, Nat.zero_le Q]
        exact le_trans (wt_le_wt.mpr (by omega)) hs_xb
    · have : (p - 1) * S + Q ≤ M_tot := Nat.le_add_right _ _
      exact le_trans (wt_le_wt.mpr (by omega)) hs_u
  exact ⟨δ, hδ_ord, hw2_eq⟩

end W2Linearization

/-! ## Section 3: `R_y^(2)` Foundations, Orbit Rigidity, and Sharp Contrasts with `W_1` -/

section R2Foundations

variable {p : ℕ} [Fact p.Prime]

lemma R2_subset_R (y : K p) : R2 p y ⊆ R p y := by
  rintro u ⟨hu1, hu2⟩
  refine ⟨hu1, ?_⟩
  obtain ⟨w, _, hw, _⟩ := (mem_W2Zero_iff (u * y) 0).mp hu2
  exact ⟨w, hw⟩

lemma zero_mem_R2 (y : K p) : (0 : K p) ∈ R2 p y :=
  ⟨zero_mem_m_ideal 1, by simpa using w2Zero_zero (p := p)⟩

lemma m_pow_subset_R2 {y : K p} {M : ℕ} (hy : y ≠ 0) (hord : y.order = -(M : ℤ)) :
    m_ideal p (M + 1) ⊆ R2 p y := by
  intro u hu
  refine ⟨m_ideal_mono (Nat.le_add_left 1 M) hu, ?_⟩
  apply w2Zero_of_mem_m _ (zero_mem_m_ideal 1)
  change wt 1 ≤ (u * y).orderTop
  have hmul := wt_le_orderTop_mul hu (show wt (-(M : ℤ)) ≤ y.orderTop by
    rw [orderTop_eq_wt_order hy, hord])
  have : ((M + 1 : ℕ) : ℤ) + -(M : ℤ) = 1 := by omega
  rwa [this] at hmul

lemma not_m_pow_subset_R2 {y : K p} {M : ℕ} (hy : y ≠ 0) (hord : y.order = -(M : ℤ)) :
    ¬ (m_ideal p M ⊆ R2 p y) :=
  fun h => not_m_pow_subset_R hy hord (Set.Subset.trans h (R2_subset_R y))

/-- **Unit-scaling law for `R_y^(2)`**: for `a ∈ 𝒪^×`, `u ∈ R_{a y}^(2) ↔ a u ∈ R_y^(2)`. -/
theorem R2_unit_mul {a y u : K p} (ha : a ∈ O_units p) :
    u ∈ R2 p (a * y) ↔ a * u ∈ R2 p y := by
  change (u ∈ m_ideal p 1 ∧ W2Zero p (u * (a * y), 0)) ↔
    (a * u ∈ m_ideal p 1 ∧ W2Zero p (a * u * y, 0))
  rw [mul_O_units_mem_m_ideal_iff ha, show u * (a * y) = a * u * y by ring]

/-- **Theorem W2-1 (`𝒪`-Module Orbit Rigidity for `W_2`)**:
Any two nonzero poles `y₁, y₂` of the same pole depth have an `𝒪`-unit `a` whose multiplication
automorphism `u ↦ a⁻¹ u` of `𝔪` transports the entire `𝒪`-orbit `{R_{b y₁}^(2) : b ∈ 𝒪}` onto
`{R_{b y₂}^(2) : b ∈ 𝒪}` simultaneously! -/
theorem same_depth_W2_orbit_rigidity {y₁ y₂ : K p} (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (hord : y₁.order = y₂.order) :
    ∃ a : K p, a ∈ O_units p ∧
      ∀ b : K p, ∀ u : K p, u ∈ R2 p (b * y₂) ↔ a * u ∈ R2 p (b * y₁) := by
  let a : K p := y₂ * y₁⁻¹
  have ha : a ∈ O_units p := by
    have hane : a ≠ 0 := mul_ne_zero hy₂ (inv_ne_zero hy₁)
    change a.orderTop = wt 0
    rw [orderTop_eq_wt_order hane, order_mul hy₂ (inv_ne_zero hy₁), order_inv_eq hy₁, hord,
      add_neg_cancel]
  refine ⟨a, ha, fun b u => ?_⟩
  have hby : b * y₂ = a * (b * y₁) := by dsimp [a]; field_simp [hy₁]
  rw [hby]
  exact R2_unit_mul ha

/-- `Stab(R_y^(2))` depends solely on the pole depth of `y`. -/
theorem Stab_R2_eq_of_same_depth {y₁ y₂ : K p} (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (hord : y₁.order = y₂.order) :
    Stab p (R2 p y₁) = Stab p (R2 p y₂) := by
  obtain ⟨a, ha, htrans⟩ := same_depth_W2_orbit_rigidity hy₁ hy₂ hord
  ext h
  change (h ∈ O_sub p ∧ ∀ u ∈ R2 p y₁, h * u ∈ R2 p y₁) ↔
    (h ∈ O_sub p ∧ ∀ u ∈ R2 p y₂, h * u ∈ R2 p y₂)
  constructor
  · rintro ⟨hhO, hh⟩
    refine ⟨hhO, fun u hu => ?_⟩
    have hu1 : a * u ∈ R2 p y₁ := by simpa using (htrans 1 u).mp (by simpa using hu)
    have hhu1 : h * (a * u) ∈ R2 p y₁ := hh (a * u) hu1
    have hhu2 : a * (h * u) ∈ R2 p y₁ := by rwa [show a * (h * u) = h * (a * u) by ring]
    simpa using (htrans 1 (h * u)).mpr (by simpa using hhu2)
  · rintro ⟨hhO, hh⟩
    refine ⟨hhO, fun u hu => ?_⟩
    have hu2 : a⁻¹ * u ∈ R2 p y₂ := by
      have : a * (a⁻¹ * u) ∈ R2 p y₁ := by
        rwa [← mul_assoc, mul_inv_cancel₀ (O_units_ne_zero ha), one_mul]
      simpa using (htrans 1 (a⁻¹ * u)).mpr (by simpa using this)
    have hhu2 : h * (a⁻¹ * u) ∈ R2 p y₂ := hh (a⁻¹ * u) hu2
    have hhu1 : a * (h * (a⁻¹ * u)) ∈ R2 p y₁ := by
      simpa using (htrans 1 (h * (a⁻¹ * u))).mp (by simpa using hhu2)
    have heq : a * (h * (a⁻¹ * u)) = h * u := by
      rw [← mul_assoc, mul_comm a h, mul_assoc h a, ← mul_assoc a a⁻¹,
        mul_inv_cancel₀ (O_units_ne_zero ha), one_mul]
    rwa [heq] at hhu1

/-- Exact reduction of kernel containment `R_y^(2) ⊆ R_z^(2)` to `z * y⁻¹ ∈ Stab(R_y^(2))`. -/
theorem R2_subset_R2_iff_mem_Stab {y z : K p} {M : ℕ} (hy : y ≠ 0) (hord : y.order = -(M : ℤ)) :
    R2 p y ⊆ R2 p z ↔ z * y⁻¹ ∈ Stab p (R2 p y) := by
  constructor
  · intro hsub
    have hzyO : z * y⁻¹ ∈ O_sub p := by
      by_contra hnot
      have hzne : z ≠ 0 := by rintro rfl; simp [zero_mem_O_sub] at hnot
      have hlt : z.order < -(M : ℤ) := by
        have hne : z * y⁻¹ ≠ 0 := mul_ne_zero hzne (inv_ne_zero hy)
        change ¬ wt 0 ≤ (z * y⁻¹).orderTop at hnot
        rw [orderTop_eq_wt_order hne, order_mul hzne (inv_ne_zero hy),
          order_inv_eq hy, hord, wt_le_wt] at hnot
        omega
      let N : ℕ := (-z.order).toNat
      have hNz : z.order = -(N : ℤ) := by dsimp [N]; omega
      have hNge : M + 1 ≤ N := by omega
      have hsubN : m_ideal p N ⊆ R2 p z :=
        Set.Subset.trans (m_ideal_mono hNge) (Set.Subset.trans (m_pow_subset_R2 hy hord) hsub)
      exact not_m_pow_subset_R2 hzne hNz hsubN
    refine ⟨hzyO, fun u hu => ?_⟩
    have huz := hsub hu
    refine ⟨mul_O_mem_m_ideal hzyO hu.1, ?_⟩
    have heq : z * y⁻¹ * u * y = u * z := by
      rw [mul_assoc (z * y⁻¹), mul_comm u y, ← mul_assoc (z * y⁻¹), mul_assoc z y⁻¹,
        inv_mul_cancel₀ hy, mul_one, mul_comm]
    rw [heq]; exact huz.2
  · rintro ⟨_, hstab⟩ u hu
    refine ⟨hu.1, ?_⟩
    have hhu := hstab u hu
    have heq : u * z = z * y⁻¹ * u * y := by
      rw [mul_assoc (z * y⁻¹), mul_comm u y, ← mul_assoc (z * y⁻¹), mul_assoc z y⁻¹,
        inv_mul_cancel₀ hy, mul_one, mul_comm]
    rw [heq]; exact hhu.2

/-- Exact transporter reduction for `R_y^(2)`:
for `h ∈ 𝒪`, `h * R_y^(2) ⊆ R_z^(2) ↔ h * z * y⁻¹ ∈ Stab(R_y^(2))`. -/
theorem Transp_R2_iff_mem_Stab {y z h : K p} {M : ℕ} (hy : y ≠ 0) (hord : y.order = -(M : ℤ))
    (hh : h ∈ O_sub p) :
    (∀ u ∈ R2 p y, h * u ∈ R2 p z) ↔ h * z * y⁻¹ ∈ Stab p (R2 p y) := by
  rw [← R2_subset_R2_iff_mem_Stab hy hord]
  constructor
  · intro htr u hu
    refine ⟨hu.1, ?_⟩
    have := (htr u hu).2
    rwa [show u * (h * z) = h * u * z by ring]
  · intro hsub u hu
    refine ⟨mul_O_mem_m_ideal hh hu.1, ?_⟩
    have := (hsub hu).2
    rwa [show h * u * z = u * (h * z) by ring]

/-- **Exact Failure-of-Additivity Law for `R_y^(2)`**:
for `u₁, u₂ ∈ R_y^(2)`, `u₁ + u₂ ∈ R_y^(2) ↔ S_1(u₁ y, u₂ y) ∈ ℘_1(K)`. -/
theorem R2_add_iff {y u₁ u₂ : K p} (h₁ : u₁ ∈ R2 p y) (h₂ : u₂ ∈ R2 p y) :
    u₁ + u₂ ∈ R2 p y ↔ ASZero p (wittS1 p (u₁ * y) (u₂ * y)) := by
  change (u₁ + u₂ ∈ m_ideal p 1 ∧ W2Zero p ((u₁ + u₂) * y, 0)) ↔ _
  rw [add_mul, W2Zero_add_zero_iff h₁.2 h₂.2]
  exact and_iff_right (add_mem_m_ideal h₁.1 h₂.1)

/-- At `p = 2`: `u₁, u₂ ∈ R_y^(2) → (u₁ + u₂ ∈ R_y^(2) ↔ u₁ u₂ y^2 ∈ ℘_1(K))`. -/
theorem R2_add_iff_p2 {y u₁ u₂ : K 2} (h₁ : u₁ ∈ R2 2 y) (h₂ : u₂ ∈ R2 2 y) :
    u₁ + u₂ ∈ R2 2 y ↔ ASZero 2 (u₁ * u₂ * y ^ 2) := by
  rw [R2_add_iff h₁ h₂, wittS1_p2, show u₁ * y * (u₂ * y) = u₁ * u₂ * y ^ 2 by ring]

/-! ### Explicit Concrete Witnesses of Sharp `W_2` vs `W_1` Contrasts over `𝔽_2((t))` -/

private lemma single_mem_m_ideal {n : ℕ} {k : ℤ} {c : ZMod p} (hk : (n : ℤ) ≤ k) :
    (HahnSeries.single k c : K p) ∈ m_ideal p n := by
  by_cases hc : c = 0
  · subst hc; simp [zero_mem_m_ideal]
  · change wt (n : ℤ) ≤ (HahnSeries.single k c).orderTop
    rw [orderTop_single_wt hc, wt_le_wt]; exact hk

private lemma single_two_add_self (k : ℤ) :
    (HahnSeries.single k (1 : ZMod 2) : K 2) + HahnSeries.single k (1 : ZMod 2) = 0 := by
  rw [← HahnSeries.single_add]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h11]
  exact map_zero (HahnSeries.single k)

/-- Concrete `p = 2` witness `u = t + t^3 + t^6 ∈ R_{t^{-5}}^(2)`. -/
private lemma witness_u5_mem_R2 :
    (HahnSeries.single 1 (1 : ZMod 2) + HahnSeries.single 3 1 + HahnSeries.single 6 1 : K 2) ∈
      R2 2 (HahnSeries.single (-5) 1) := by
  let u : K 2 := HahnSeries.single 1 1 + HahnSeries.single 3 1 + HahnSeries.single 6 1
  let y : K 2 := HahnSeries.single (-5) 1
  have hu_m : u ∈ m_ideal 2 1 :=
    add_mem_m_ideal (add_mem_m_ideal (single_mem_m_ideal (by omega)) (single_mem_m_ideal (by omega)))
      (single_mem_m_ideal (by omega))
  refine ⟨hu_m, ?_⟩
  rw [mem_W2Zero_p2_iff]
  -- `u * y = t^{-4} + t^{-2} + t^1`!
  -- Take `w = t^{-2} + t^1 + t^2 + t^4`? Wait: `w^2 + w = t^{-4} + t^{-2} + t^1 + t^8`!
  -- Even simpler: let `a = u * y = t^{-4} + t^{-2} + t^1`, let `w₀ = t^{-2} + t^1 + t^2 + t^4`,
  -- then `a - (w₀^2 + w₀) = t^8 ∈ 𝔪`, so by `asZero_of_mem_m` there is `w₁ ∈ 𝔪^8` with `w₁^2 + w₁ = t^8`,
  -- Wait: `w = w₀ + w₁` has `w * a = w₀ * a + w₁ * a`, and `w₁ * a ∈ 𝔪^4 ⊆ 𝔪`!
  have huy : u * y = HahnSeries.single (-4) 1 + HahnSeries.single (-2) 1 + HahnSeries.single 1 1 := by
    dsimp [u, y]
    simp only [add_mul, HahnSeries.single_mul_single, one_mul]
    norm_num
  let w₀ : K 2 := HahnSeries.single (-2) 1 + HahnSeries.single 1 1 +
      HahnSeries.single 2 1 + HahnSeries.single 4 1
  have hw₀_wp : w₀ ^ 2 + w₀ = HahnSeries.single (-4) 1 + HahnSeries.single (-2) 1 +
      HahnSeries.single 1 1 + HahnSeries.single 8 1 := by
    dsimp [w₀]
    have hsq : (HahnSeries.single (-2) (1 : ZMod 2) + HahnSeries.single 1 1 +
        HahnSeries.single 2 1 + HahnSeries.single 4 1 : K 2) ^ 2 =
        HahnSeries.single (-4) 1 + HahnSeries.single 2 1 +
        HahnSeries.single 4 1 + HahnSeries.single 8 1 := by
      rw [add_pow_char, add_pow_char, add_pow_char]
      simp only [HahnSeries.single_pow, one_pow, nsmul_eq_mul]
      norm_num
    rw [hsq]
    have h20 : (HahnSeries.single 2 (1 : ZMod 2) : K 2) + HahnSeries.single 2 1 = 0 :=
      single_two_add_self 2
    have h40 : (HahnSeries.single 4 (1 : ZMod 2) : K 2) + HahnSeries.single 4 1 = 0 :=
      single_two_add_self 4
    linear_combination h20 + h40
  -- Find `w₁ ∈ 𝔪^8` with `w₁^2 + w₁ = t^8`
  obtain ⟨w₁_raw, hw₁_raw⟩ := asZero_of_mem_m (single_mem_m_ideal (p := 2) (n := 1) (k := 8) (c := 1) (by omega))
  let w₁ : K 2 := w₁_raw - HahnSeries.C (w₁_raw.coeff 0)
  have hw₁_wp : w₁ ^ 2 + w₁ = HahnSeries.single 8 1 := by
    have h2z : (2 : K 2) = 0 := CharP.cast_eq_zero (K 2) 2
    have hw₁' : wp 2 w₁ = HahnSeries.single 8 1 := by
      dsimp [w₁, wp]; rw [sub_pow_char, ← map_pow, ZMod.pow_card]
      have : w₁_raw ^ 2 - HahnSeries.C (w₁_raw.coeff 0) - (w₁_raw - HahnSeries.C (w₁_raw.coeff 0)) =
          wp 2 w₁_raw := by dsimp [wp]; ring
      rw [this]; exact hw₁_raw
    dsimp [wp] at hw₁'; linear_combination hw₁' + w₁ * h2z
  have hw₁_m8 : w₁ ∈ m_ideal 2 8 := by
    by_contra hnot
    have hne : w₁ ≠ 0 := by intro h0; exact hnot (by rw [h0]; exact zero_mem_m_ideal 8)
    have hlt : w₁.order < 8 := by
      change ¬ wt 8 ≤ w₁.orderTop at hnot
      rw [orderTop_eq_wt_order hne, wt_le_wt] at hnot; omega
    have hw₁_pos : 1 ≤ w₁.order := by
      have hwO : w₁_raw ∈ O_sub 2 := by
        by_contra hno
        have hnr : w₁_raw ≠ 0 := by rintro rfl; exact hno zero_mem_O_sub
        have hlr : w₁_raw.order < 0 := by
          change ¬ wt 0 ≤ w₁_raw.orderTop at hno
          rw [orderTop_eq_wt_order hnr, wt_le_wt] at hno; omega
        have ho : (wp 2 w₁_raw).orderTop = wt (2 * w₁_raw.order) := by
          dsimp [wp]
          apply orderTop_sub_eq_wt_of_lt (orderTop_pow_of_ne_zero hnr 2)
          rw [orderTop_eq_wt_order hnr, wt_le_wt]; omega
        rw [hw₁_raw, orderTop_single_wt one_ne_zero, wt_eq_wt] at ho; omega
      have hm1 : w₁ ∈ m_ideal 2 1 := by
        rw [mem_m_ideal_iff_coeff_lt_zero]
        intro k hk
        by_cases hk0 : k = 0
        · subst hk0; change w₁_raw.coeff 0 - (HahnSeries.single 0 (w₁_raw.coeff 0)).coeff 0 = 0
          rw [coeff_single_same, sub_self]
        · change w₁_raw.coeff k - (HahnSeries.single 0 (w₁_raw.coeff 0)).coeff k = 0
          rw [(mem_O_sub_iff_coeff_neg_zero _).mp hwO k (by omega), coeff_single_of_ne hk0, sub_self]
      change wt 1 ≤ w₁.orderTop at hm1
      rw [orderTop_eq_wt_order hne, wt_le_wt] at hm1; exact hm1
    have hsum_ord : (w₁ ^ 2 + w₁).orderTop = wt w₁.order := by
      rw [add_comm]
      apply orderTop_add_eq_wt_of_lt (orderTop_eq_wt_order hne)
      rw [orderTop_pow_of_ne_zero hne 2, wt_le_wt]; omega
    rw [hw₁_wp, orderTop_single_wt one_ne_zero, wt_eq_wt] at hsum_ord
    omega
  let w : K 2 := w₀ + w₁
  have hw_eq : w ^ 2 + w = u * y := by
    dsimp [w]
    rw [add_pow_char, show w₀ ^ 2 + w₁ ^ 2 + (w₀ + w₁) = (w₀ ^ 2 + w₀) + (w₁ ^ 2 + w₁) by ring,
      hw₀_wp, hw₁_wp, huy, add_assoc, single_two_add_self 8, add_zero]
  -- Now check `(w₀ + w₁) * (u * y) ∈ ℘_1(K 2)`!
  -- `w₀ * (u * y) = (t^{-2} + t + t^2 + t^4)(t^{-4} + t^{-2} + t)`
  --               `= (t^{-6} + t^{-3}) + (t^{-4} + t^{-2}) + (t^{-2} + t^{-1})?` Let's expand directly!
  have hw₀a : w₀ * (u * y) = (HahnSeries.single (-6) 1 + HahnSeries.single (-3) 1) +
      (HahnSeries.single (-4) 1 + HahnSeries.single (-2) 1) +
      (HahnSeries.single 3 1 + HahnSeries.single 5 1) := by
    rw [huy]; dsimp [w₀]
    have hm : ∀ a b : ℤ, (HahnSeries.single a (1 : ZMod 2) : K 2) * HahnSeries.single b 1 =
        HahnSeries.single (a + b) 1 := fun a b => by rw [HahnSeries.single_mul_single, one_mul]
    simp only [add_mul, mul_add, hm]
    have h1 : (HahnSeries.single (-1) (1 : ZMod 2) : K 2) + HahnSeries.single (-1) 1 = 0 :=
      single_two_add_self (-1)
    have h0 : (HahnSeries.single 0 (1 : ZMod 2) : K 2) + HahnSeries.single 0 1 = 0 :=
      single_two_add_self 0
    have h2 : (HahnSeries.single 2 (1 : ZMod 2) : K 2) + HahnSeries.single 2 1 = 0 :=
      single_two_add_self 2
    have e1 : (-2 : ℤ) + -4 = -6 := by norm_num
    have e2 : (-2 : ℤ) + -2 = -4 := by norm_num
    have e3 : (-2 : ℤ) + 1 = -1 := by norm_num
    have e4 : (1 : ℤ) + -4 = -3 := by norm_num
    have e5 : (1 : ℤ) + -2 = -1 := by norm_num
    have e6 : (1 : ℤ) + 1 = 2 := by norm_num
    have e7 : (2 : ℤ) + -4 = -2 := by norm_num
    have e8 : (2 : ℤ) + -2 = 0 := by norm_num
    have e9 : (2 : ℤ) + 1 = 3 := by norm_num
    have e10 : (4 : ℤ) + -4 = 0 := by norm_num
    have e11 : (4 : ℤ) + -2 = 2 := by norm_num
    have e12 : (4 : ℤ) + 1 = 5 := by norm_num
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]
    linear_combination h1 + h0 + h2
  have hw₀a_as : ASZero 2 (w₀ * (u * y)) := by
    rw [hw₀a]
    have h2z : (2 : K 2) = 0 := CharP.cast_eq_zero (K 2) 2
    have p1 : ASZero 2 (HahnSeries.single (-6) (1 : ZMod 2) + HahnSeries.single (-3) 1) := by
      refine ⟨HahnSeries.single (-3) 1, ?_⟩
      dsimp [wp]; rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul]
      have : ((2 : ℕ) : ℤ) * -3 = -6 := by norm_num
      rw [this]; linear_combination -(HahnSeries.single (-3) (1 : ZMod 2) : K 2) * h2z
    have p2 : ASZero 2 (HahnSeries.single (-4) (1 : ZMod 2) + HahnSeries.single (-2) 1) := by
      refine ⟨HahnSeries.single (-2) 1, ?_⟩
      dsimp [wp]; rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul]
      have : ((2 : ℕ) : ℤ) * -2 = -4 := by norm_num
      rw [this]; linear_combination -(HahnSeries.single (-2) (1 : ZMod 2) : K 2) * h2z
    have p3 : ASZero 2 (HahnSeries.single 3 (1 : ZMod 2) + HahnSeries.single 5 1) :=
      asZero_of_mem_m (add_mem_m_ideal (single_mem_m_ideal (by omega)) (single_mem_m_ideal (by omega)))
    exact asZero_add (asZero_add p1 p2) p3
  have hw₁a_as : ASZero 2 (w₁ * (u * y)) := by
    apply asZero_of_mem_m
    change wt 1 ≤ (w₁ * (u * y)).orderTop
    have huy_ord : wt (-4) ≤ (u * y).orderTop := by
      rw [huy]
      exact wt_le_orderTop_add_same
        (wt_le_orderTop_add_same (by rw [orderTop_single_wt one_ne_zero])
          (by rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega))
        (by rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega)
    have hmul := wt_le_orderTop_mul hw₁_m8 huy_ord
    exact le_trans (wt_le_wt.mpr (by omega)) hmul
  have hwa_as : ASZero 2 (w * (u * y)) := by
    dsimp [w]; rw [add_mul]; exact asZero_add hw₀a_as hw₁a_as
  obtain ⟨v, hv⟩ := hwa_as
  refine ⟨w, v, hw_eq, ?_⟩
  have h2z : (2 : K 2) = 0 := CharP.cast_eq_zero (K 2) 2
  dsimp [wp] at hv
  rw [zero_add]
  linear_combination hv + v * h2z

/-- **Sharp Contrast 1 (`W_2` breaks `K/𝒪` lift-invariance)**:
Unlike `R_y^(1)`, `R_{t^{-5}}^(2) ≠ R_{t^{-5} + 1}^(2)` over `𝔽_2((t))`! -/
theorem R2_not_lift_invariant_p2 :
    R2 2 (HahnSeries.single (-5) 1) ≠ R2 2 (HahnSeries.single (-5) 1 + 1) := by
  intro heq
  let u : K 2 := HahnSeries.single 1 1 + HahnSeries.single 3 1 + HahnSeries.single 6 1
  let y : K 2 := HahnSeries.single (-5) 1
  have hu1 : u ∈ R2 2 y := witness_u5_mem_R2
  have hu2 : u ∈ R2 2 (y + 1) := by rwa [← heq]
  have hu_one : u ∈ R2 2 1 := by
    refine ⟨hu1.1, w2Zero_of_mem_m (by simpa using hu1.1) (zero_mem_m_ideal 1)⟩
  have hsum : W2Zero 2 (u * y + u * 1, 0) := by
    have := hu2.2; rwa [mul_add] at this
  have hcarry : ASZero 2 (wittS1 2 (u * y) (u * 1)) :=
    (W2Zero_add_zero_iff hu1.2 hu_one.2).mp hsum
  rw [wittS1_p2, mul_one] at hcarry
  -- Compute `(u * y) * u = (t^{-4} + t^{-2} + t)(t + t^3 + t^6) = t^{-3} + O(t^{-1})`?
  -- Wait: `(t^{-4} + t^{-2} + t)(t + t^3 + t^6)` has leading term `t^{-3}` (order `-3`, odd!)
  have hne : u * y * u ≠ 0 := by
    have h1 : u.orderTop = wt 1 := by
      dsimp [u]
      rw [add_assoc]
      apply orderTop_add_eq_wt_of_lt (orderTop_single_wt one_ne_zero)
      exact wt_le_orderTop_add_same (by rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega)
        (by rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega)
    have hu_ne : u ≠ 0 := (order_eq_of_orderTop_eq_wt h1).1
    have hy_ne : y ≠ 0 := by simp [y]
    exact mul_ne_zero (mul_ne_zero hu_ne hy_ne) hu_ne
  have hord : (u * y * u).order = -3 := by
    have h1 : u.orderTop = wt 1 := by
      dsimp [u]
      rw [add_assoc]
      apply orderTop_add_eq_wt_of_lt (orderTop_single_wt one_ne_zero)
      exact wt_le_orderTop_add_same (by rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega)
        (by rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega)
    obtain ⟨hu_ne, hu_ord⟩ := order_eq_of_orderTop_eq_wt h1
    have hy_ne : y ≠ 0 := by simp [y]
    have hy_ord : y.order = -5 := order_single one_ne_zero
    rw [order_mul (mul_ne_zero hu_ne hy_ne) hu_ne, order_mul hu_ne hy_ne, hu_ord, hy_ord]
    omega
  exact not_asZero_of_order_neg_not_dvd hne (by omega) (by rw [hord]; omega) hcarry

/-- **Sharp Contrast 2 (`Stab(R_y^(2))` is NOT a subring of `𝒪`)**:
At `p = 2`, `M = 5`, both `1 ∈ Stab(R_{t^{-5}}^(2))` and `t^5 ∈ Stab(R_{t^{-5}}^(2))`,
yet `1 + t^5 ∉ Stab(R_{t^{-5}}^(2))`! -/
theorem Stab_R2_not_subring_p2 :
    (1 : K 2) ∈ Stab 2 (R2 2 (HahnSeries.single (-5) 1)) ∧
    HahnSeries.single 5 (1 : ZMod 2) ∈ Stab 2 (R2 2 (HahnSeries.single (-5) 1)) ∧
    (1 + HahnSeries.single 5 (1 : ZMod 2) : K 2) ∉ Stab 2 (R2 2 (HahnSeries.single (-5) 1)) := by
  let y : K 2 := HahnSeries.single (-5) 1
  have hy_ne : y ≠ 0 := by simp [y]
  have hy_ord : y.order = -5 := order_single one_ne_zero
  refine ⟨⟨by change wt 0 ≤ (1 : K 2).orderTop; rw [orderTop_one, wt_zero],
      fun u hu => by simpa using hu⟩, ?_, ?_⟩
  · refine ⟨m_ideal_subset_O_sub 5 (single_mem_m_ideal (by omega)), fun u hu => ?_⟩
    apply m_pow_subset_R2 hy_ne hy_ord
    have hprod := mul_mem_m_ideal (single_mem_m_ideal (p := 2) (n := 5) (k := 5) (c := 1) (by omega)) hu.1
    exact hprod
  · intro hstab
    let u : K 2 := HahnSeries.single 1 1 + HahnSeries.single 3 1 + HahnSeries.single 6 1
    have hu1 : u ∈ R2 2 y := witness_u5_mem_R2
    have hhu := hstab.2 u hu1
    have hprod : (1 + HahnSeries.single 5 (1 : ZMod 2)) * u * y = u * (y + 1) := by
      have ht5y : HahnSeries.single 5 (1 : ZMod 2) * y = (1 : K 2) := by
        dsimp [y]; rw [HahnSeries.single_mul_single]; norm_num
      calc (1 + HahnSeries.single 5 (1 : ZMod 2)) * u * y
          = u * y + u * (HahnSeries.single 5 (1 : ZMod 2) * y) := by ring
        _ = u * (y + 1) := by rw [ht5y]; ring
    have hu_lift : u ∈ R2 2 (y + 1) := ⟨hu1.1, by rw [← hprod]; exact hhu.2⟩
    have hu_one : u ∈ R2 2 1 := ⟨hu1.1, w2Zero_of_mem_m (by simpa using hu1.1) (zero_mem_m_ideal 1)⟩
    have hcarry : ASZero 2 (wittS1 2 (u * y) (u * 1)) :=
      (W2Zero_add_zero_iff hu1.2 hu_one.2).mp (by have := hu_lift.2; rwa [mul_add] at this)
    rw [wittS1_p2, mul_one] at hcarry
    have h1 : u.orderTop = wt 1 := by
      dsimp [u]; rw [add_assoc]
      apply orderTop_add_eq_wt_of_lt (orderTop_single_wt one_ne_zero)
      exact wt_le_orderTop_add_same (by rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega)
        (by rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega)
    obtain ⟨hu_ne, hu_ord⟩ := order_eq_of_orderTop_eq_wt h1
    have hne : u * y * u ≠ 0 := mul_ne_zero (mul_ne_zero hu_ne hy_ne) hu_ne
    have hord : (u * y * u).order = -3 := by
      rw [order_mul (mul_ne_zero hu_ne hy_ne) hu_ne, order_mul hu_ne hy_ne, hu_ord, hy_ord]; omega
    exact not_asZero_of_order_neg_not_dvd hne (by omega) (by rw [hord]; omega) hcarry

/-- **Sharp Contrast 3 (`R_y^(2)` is NOT an additive subgroup of `𝔪`)**:
At `p = 2`, `M = 5`, `u₁ = t + t^3 + t^6 ∈ R_{t^{-5}}^(2)` and `u₂ = t^6 ∈ 𝔪^6 ⊆ R_{t^{-5}}^(2)`,
yet `u₁ + u₂ ∉ R_{t^{-5}}^(2)` because `(u₁ u₂ y^2).order = -3` is odd! -/
theorem R2_not_additive_p2 :
    ∃ u₁ u₂ : K 2,
      u₁ ∈ R2 2 (HahnSeries.single (-5) 1) ∧
      u₂ ∈ R2 2 (HahnSeries.single (-5) 1) ∧
      u₁ + u₂ ∉ R2 2 (HahnSeries.single (-5) 1) := by
  let y : K 2 := HahnSeries.single (-5) 1
  let u₁ : K 2 := HahnSeries.single 1 1 + HahnSeries.single 3 1 + HahnSeries.single 6 1
  let u₂ : K 2 := HahnSeries.single 6 1
  have hy_ne : y ≠ 0 := by simp [y]
  have hy_ord : y.order = -5 := order_single one_ne_zero
  have hu₁ : u₁ ∈ R2 2 y := witness_u5_mem_R2
  have hu₂ : u₂ ∈ R2 2 y := m_pow_subset_R2 hy_ne hy_ord (single_mem_m_ideal (by norm_num))
  refine ⟨u₁, u₂, hu₁, hu₂, ?_⟩
  rw [R2_add_iff_p2 hu₁ hu₂]
  have hu₁_ordTop : u₁.orderTop = wt 1 := by
    dsimp [u₁]; rw [add_assoc]
    apply orderTop_add_eq_wt_of_lt (orderTop_single_wt one_ne_zero)
    exact wt_le_orderTop_add_same (by rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega)
      (by rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega)
  obtain ⟨hu₁_ne, hu₁_ord⟩ := order_eq_of_orderTop_eq_wt hu₁_ordTop
  have hu₂_ne : u₂ ≠ 0 := by simp [u₂]
  have hu₂_ord : u₂.order = 6 := order_single one_ne_zero
  have hne : u₁ * u₂ * y ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero hu₁_ne hu₂_ne) (pow_ne_zero 2 hy_ne)
  have hord : (u₁ * u₂ * y ^ 2).order = -3 := by
    rw [order_mul (mul_ne_zero hu₁_ne hu₂_ne) (pow_ne_zero 2 hy_ne), order_mul hu₁_ne hu₂_ne,
      order_pow_eq, hu₁_ord, hu₂_ord, hy_ord]; omega
  exact not_asZero_of_order_neg_not_dvd hne (by omega) (by rw [hord]; omega)

end R2Foundations

/-! ## Section 4: `p^2`-Cutoff, Exact Coset Projection, Frobenius-Square Identity, and `K^{p^2}` Collapse -/

section ExactW2Structure

variable {p : ℕ} [Fact p.Prime]

/-- **Sharp `p^2`-divisibility obstruction in `W_2(K)` (ALL primes `p`)**:
If `a ≠ 0`, `a.order < 0`, and `p^2 ∤ a.order`, then `(a, 0) ∉ ℘_2(W_2(K))`! -/
theorem not_W2Zero_of_order_neg_not_dvd_sq {a : K p} (ha : a ≠ 0) (hneg : a.order < 0)
    (hndvd : ¬ ((p ^ 2 : ℤ) ∣ a.order)) : ¬ W2Zero p (a, 0) := by
  have hp : 0 < p := prime_pos (p := p)
  have hp1 : 1 < p := prime_one_lt (p := p)
  intro hzero
  obtain ⟨u, v, hu, hv⟩ := (mem_W2Zero_iff a 0).mp hzero
  rw [zero_add] at hv
  -- First, `a ∈ ℘_1(K)` forces `p ∣ a.order` and `u.order = a.order / p` with `p ∤ u.order`!
  have hdvd_p : (p : ℤ) ∣ a.order := by
    by_contra hnp
    exact not_asZero_of_order_neg_not_dvd ha hneg hnp ⟨u, hu⟩
  obtain ⟨r, hr⟩ := hdvd_p
  have hr_neg : r < 0 := by nlinarith
  have hr_ndvd : ¬ ((p : ℤ) ∣ r) := by
    intro ⟨q, hq⟩
    apply hndvd
    refine ⟨q, ?_⟩
    rw [hr, hq]; ring
  have hu_ne : u ≠ 0 := by
    rintro rfl
    have : a = 0 := by rw [← hu]; simp [wp, zero_pow (prime_ne_zero (p := p))]
    exact ha this
  have hu_ord : u.order = r := by
    have hu_neg : u.order < 0 := by
      by_contra hge
      have huO : u ∈ O_sub p := by
        change wt 0 ≤ u.orderTop; rw [orderTop_eq_wt_order hu_ne, wt_le_wt]; omega
      have haO : a ∈ O_sub p := by
        rw [← hu]; exact sub_mem_O_sub (pow_p_mem_O_sub huO) huO
      change wt 0 ≤ a.orderTop at haO
      rw [orderTop_eq_wt_order ha, wt_le_wt] at haO; omega
    have hwp_ord : a.orderTop = wt ((p : ℤ) * u.order) := by
      rw [← hu]; dsimp [wp]
      apply orderTop_sub_eq_wt_of_lt (orderTop_pow_of_ne_zero hu_ne p)
      rw [orderTop_eq_wt_order hu_ne, wt_le_wt]; nlinarith
    rw [orderTop_eq_wt_order ha, wt_eq_wt, hr] at hwp_ord
    nlinarith
  -- Now look at `wittS1 p u a = -(u * a^{p-1}) + ∑_{k=2}^{p-1} c_k u^k a^{p-k}`!
  -- Wait: `wittS1 p u a = wittS1 p a u`, whose leading term is `-(a^{p-1} * u)` of order
  -- `((p-1)*p + 1) * r = (p^2 - p + 1) * r`!
  have hlead_ne : -(a ^ (p - 1) * u) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ ha) hu_ne)
  have hlead_ord : (-(a ^ (p - 1) * u)).orderTop = wt ((((p - 1 : ℕ) : ℤ) * (p : ℤ) + 1) * r) := by
    rw [orderTop_neg, orderTop_eq_wt_order (mul_ne_zero (pow_ne_zero _ ha) hu_ne),
      order_mul (pow_ne_zero _ ha) hu_ne, order_pow_eq, hr, hu_ord]
    exact congrArg wt (by ring)
  have hrem_ord : wt ((((p - 1 : ℕ) : ℤ) * (p : ℤ) + 1) * r + 1) ≤
      (∑ j ∈ Finset.Ico 2 p, HahnSeries.C (wittCarryCoeff p j) * u ^ j * a ^ (p - j)).orderTop := by
    apply wt_le_orderTop_finset_sum
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hC : wt 0 ≤ (HahnSeries.C (wittCarryCoeff p j) : K p).orderTop := C_mem_O_sub _
    have huj : wt ((j : ℤ) * r) ≤ (u ^ j).orderTop := by
      rw [orderTop_pow_of_ne_zero hu_ne j, hu_ord]
    have hapj : wt (((p - j : ℕ) : ℤ) * ((p : ℤ) * r)) ≤ (a ^ (p - j)).orderTop := by
      rw [orderTop_pow_of_ne_zero ha (p - j), hr]
    have hmul := wt_le_orderTop_mul (wt_le_orderTop_mul hC huj) hapj
    refine le_trans (wt_le_wt.mpr ?_) hmul
    -- Need `((p-1)*p + 1)*r + 1 ≤ j*r + (p-j)*p*r`, i.e. `((j-1)*(p-1))*(-r) ≥ 1`!
    have hsub : ((p - 1 : ℕ) : ℤ) - ((p - j : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
    have hdiff : ((j : ℤ) * r + ((p - j : ℕ) : ℤ) * ((p : ℤ) * r)) -
        ((((p - 1 : ℕ) : ℤ) * (p : ℤ) + 1) * r) = ((j : ℤ) - 1) * ((p : ℤ) - 1) * (-r) := by
      have : ((p - j : ℕ) : ℤ) = ((p - 1 : ℕ) : ℤ) - ((j : ℤ) - 1) := by omega
      rw [this]; ring
    have hpos : 1 ≤ ((j : ℤ) - 1) * ((p : ℤ) - 1) * (-r) := by nlinarith
    linarith only [hdiff, hpos]
  have hs_ordTop : (wittS1 p u a).orderTop = wt ((((p - 1 : ℕ) : ℤ) * (p : ℤ) + 1) * r) := by
    rw [wittS1_comm, wittS1_eq_neg_linear_add_higher]
    exact orderTop_add_eq_wt_of_lt hlead_ord hrem_ord
  obtain ⟨hs_ne, hs_ord⟩ := order_eq_of_orderTop_eq_wt hs_ordTop
  have hs_neg : (wittS1 p u a).order < 0 := by rw [hs_ord]; nlinarith
  have hs_ndvd : ¬ ((p : ℤ) ∣ (wittS1 p u a).order) := by
    rw [hs_ord]
    intro hd
    apply hr_ndvd
    have h1 : (p : ℤ) ∣ (((p - 1 : ℕ) : ℤ) * (p : ℤ)) * r := by
      refine ⟨((p - 1 : ℕ) : ℤ) * r, by ring⟩
    have h2 : r = ((((p - 1 : ℕ) : ℤ) * (p : ℤ) + 1) * r) - (((p - 1 : ℕ) : ℤ) * (p : ℤ)) * r := by
      ring
    rw [h2]; exact dvd_sub hd h1
  exact not_asZero_of_order_neg_not_dvd hs_ne hs_neg hs_ndvd ⟨v, hv⟩

/-- **Small-Depth Ideal Collapse of `R_y^(2)`**:
for EVERY pole `y` of depth `1 ≤ M ≤ p^2`, `R_y^(2) = 𝔪^{M+1}` (an exact ideal!). -/
theorem R2_eq_m_pow_of_le_sq {y : K p} {M : ℕ} (_hM : 1 ≤ M) (hMle : M ≤ p ^ 2)
    (hy : y ≠ 0) (hord : y.order = -(M : ℤ)) :
    R2 p y = m_ideal p (M + 1) := by
  ext u
  constructor
  · rintro ⟨hu1, hu2⟩
    by_contra hnot
    have hune : u ≠ 0 := by rintro rfl; exact hnot (zero_mem_m_ideal _)
    have hu_ge : 1 ≤ u.order := by
      change wt 1 ≤ u.orderTop at hu1
      rw [orderTop_eq_wt_order hune, wt_le_wt] at hu1; exact hu1
    have hu_le : u.order ≤ (M : ℤ) := by
      change ¬ wt ((M + 1 : ℕ) : ℤ) ≤ u.orderTop at hnot
      rw [orderTop_eq_wt_order hune, wt_le_wt] at hnot; omega
    by_cases heq : u.order = (M : ℤ)
    · have huyO : u * y ∈ O_sub p := by
        change wt 0 ≤ (u * y).orderTop
        rw [orderTop_eq_wt_order (mul_ne_zero hune hy), order_mul hune hy, heq, hord, add_neg_cancel]
      have huR : u ∈ R p y := R2_subset_R y ⟨hu1, hu2⟩
      have hc0 := coeff_zero_eq_zero_of_asZero_of_mem_O huyO huR.2
      have huy_ne : u * y ≠ 0 := mul_ne_zero hune hy
      have huy_ord : (u * y).order = 0 := by rw [order_mul hune hy, heq, hord, add_neg_cancel]
      rw [← huy_ord] at hc0
      exact coeff_order_ne_zero' huy_ne hc0
    · have huy_ne : u * y ≠ 0 := mul_ne_zero hune hy
      have huy_ord : (u * y).order = u.order - (M : ℤ) := by
        rw [order_mul hune hy, hord]; ring
      have hneg : (u * y).order < 0 := by omega
      have hgt : -((p ^ 2 : ℤ)) < (u * y).order := by
        have : (M : ℤ) ≤ (p ^ 2 : ℤ) := by exact_mod_cast hMle
        omega
      have hndvd : ¬ ((p ^ 2 : ℤ) ∣ (u * y).order) := by
        rintro ⟨q, hq⟩
        have hp2_pos : (0 : ℤ) < (p ^ 2 : ℤ) := by have := prime_pos (p := p); positivity
        have hq_neg : q ≤ -1 := by nlinarith
        nlinarith
      exact not_W2Zero_of_order_neg_not_dvd_sq huy_ne hneg hndvd hu2
  · exact fun hu => m_pow_subset_R2 hy hord hu

/-- **Leading-vanishing bound for `R_y^(2)`**:
every `u ∈ R_y^(2)` lies in `𝔪^{M - p^2 ⌊(M-1)/p^2⌋}` (i.e., `𝔪^{((M-1) mod p^2) + 1}`). -/
theorem R2_subset_m_rem_sq {y : K p} {M : ℕ} (hM : 1 ≤ M) (hy : y ≠ 0) (hord : y.order = -(M : ℤ)) :
    R2 p y ⊆ m_ideal p (M - p ^ 2 * ((M - 1) / p ^ 2)) := by
  intro u hu
  by_cases hu0 : u = 0
  · rw [hu0]; exact zero_mem_m_ideal _
  · change wt ((M - p ^ 2 * ((M - 1) / p ^ 2) : ℕ) : ℤ) ≤ u.orderTop
    rw [orderTop_eq_wt_order hu0, wt_le_wt]
    have hu_ge1 : 1 ≤ u.order := by
      have h1 := hu.1; change wt 1 ≤ u.orderTop at h1
      rw [orderTop_eq_wt_order hu0, wt_le_wt] at h1; exact h1
    by_contra hlt
    let Q : ℕ := (M - 1) / p ^ 2
    let rem : ℕ := (M - 1) % p ^ 2
    have hdiv : p ^ 2 * Q + rem = M - 1 := Nat.div_add_mod (M - 1) (p ^ 2)
    have hp2_pos : 0 < p ^ 2 := by have := prime_pos (p := p); positivity
    have hrem_lt : rem < p ^ 2 := Nat.mod_lt (M - 1) hp2_pos
    have hp2q_lt : p ^ 2 * Q < M := lt_of_le_of_lt (Nat.mul_div_le (M - 1) (p ^ 2)) (by omega)
    have hu_lt_M : u.order < (M : ℤ) := by
      change ¬ ((M - p ^ 2 * Q : ℕ) : ℤ) ≤ u.order at hlt; omega
    have huy_ne : u * y ≠ 0 := mul_ne_zero hu0 hy
    have huy_ord : (u * y).order = u.order - (M : ℤ) := by rw [order_mul hu0 hy, hord]; ring
    have hndvd : ¬ ((p ^ 2 : ℤ) ∣ (u * y).order) := by
      rintro ⟨q, hq⟩
      have hp2_z : (0 : ℤ) < (p ^ 2 : ℤ) := by exact_mod_cast hp2_pos
      have hdiv_z : (p ^ 2 : ℤ) * (Q : ℤ) + (rem : ℤ) = (M : ℤ) - 1 := by
        have : ((p ^ 2 * Q + rem : ℕ) : ℤ) = ((M - 1 : ℕ) : ℤ) := congrArg Nat.cast hdiv
        push_cast at this; omega
      have hrem_z : (rem : ℤ) < (p ^ 2 : ℤ) := by exact_mod_cast hrem_lt
      have h1 : -((p ^ 2 : ℤ) * (Q : ℤ)) - ((p ^ 2 : ℤ) - 1) ≤ (u * y).order := by linarith only [huy_ord, hu_ge1, hdiv_z, hrem_z]
      have h2 : (u * y).order < -((p ^ 2 : ℤ) * (Q : ℤ)) := by
        have : u.order < ((M - p ^ 2 * Q : ℕ) : ℤ) := by
          change ¬ ((M - p ^ 2 * Q : ℕ) : ℤ) ≤ u.order at hlt; omega
        have hsub : ((M - p ^ 2 * Q : ℕ) : ℤ) = (M : ℤ) - (p ^ 2 : ℤ) * (Q : ℤ) := by
          have : ((M - p ^ 2 * Q : ℕ) : ℤ) = (M : ℤ) - ((p ^ 2 * Q : ℕ) : ℤ) := by omega
          rw [this]; push_cast; ring
        linarith only [huy_ord, this, hsub]
      have hq1 : -(Q : ℤ) - 1 < q := by nlinarith only [hq, h1, hp2_z]
      have hq2 : q < -(Q : ℤ) := by nlinarith only [hq, h2, hp2_z]
      omega
    exact not_W2Zero_of_order_neg_not_dvd_sq huy_ne (by omega) hndvd hu.2

/-- Ideal containment inside `Stab(R_y^(2))`:
`𝔪^{p^2 ⌊(M-1)/p^2⌋ + 1} ⊆ Stab(R_y^(2))`. -/
theorem m_pow_subset_Stab_R2 {y : K p} {M : ℕ} (hM : 1 ≤ M) (hy : y ≠ 0) (hord : y.order = -(M : ℤ)) :
    m_ideal p (p ^ 2 * ((M - 1) / p ^ 2) + 1) ⊆ Stab p (R2 p y) := by
  intro h hh
  refine ⟨m_ideal_subset_O_sub _ hh, fun u hu => ?_⟩
  have hu_rem := R2_subset_m_rem_sq hM hy hord hu
  have hprod := mul_mem_m_ideal hh hu_rem
  have hp2q_lt : p ^ 2 * ((M - 1) / p ^ 2) < M :=
    lt_of_le_of_lt (Nat.mul_div_le (M - 1) (p ^ 2)) (by omega)
  have hsum : p ^ 2 * ((M - 1) / p ^ 2) + 1 + (M - p ^ 2 * ((M - 1) / p ^ 2)) = M + 1 := by omega
  rw [hsum] at hprod
  exact m_pow_subset_R2 hy hord hprod

/-- Helper: every `w : K p` decomposes as `w_pol + w_O` where `w_O ∈ O_sub p` and
`w_pol` has strictly negative support (`∀ k ≥ 0, w_pol.coeff k = 0`). -/
private lemma exists_polar_decomp (w : K p) :
    ∃ w_pol w_O : K p, w = w_pol + w_O ∧ w_O ∈ O_sub p ∧ (∀ k : ℤ, 0 ≤ k → w_pol.coeff k = 0) := by
  let f : O p := PowerSeries.mk (fun n : ℕ => w.coeff (n : ℤ))
  let w_O : K p := (f : K p)
  let w_pol : K p := w - w_O
  refine ⟨w_pol, w_O, by dsimp [w_pol]; ring, powerSeries_mem_O_sub f, ?_⟩
  intro k hk
  lift k to ℕ using hk
  change w.coeff (k : ℤ) - ((f : K p)).coeff (k : ℤ) = 0
  rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mk, sub_self]

/-- Helper: if `w : K p` has a negative coefficient at a non-multiple of `p`, then
`(w^p - w)` cannot have its secondary obstruction `S_1(w, wp w)` cancelled by any `e ∈ 𝔪`! -/
private lemma wp_root_polar_in_Kp_of_W2Zero {w : K p} {e : K p} (he : e ∈ m_ideal p 1)
    (hw2 : W2Zero p (wp p w + e, 0)) :
    ∃ w_tilde : K p, ∃ r ∈ O_sub p, w = w_tilde ^ p + r := by
  have hp : 0 < p := prime_pos (p := p)
  have hp1 : 1 < p := prime_one_lt (p := p)
  -- First, decompose `w = w_pol + w_O` where `w_O ∈ O_sub p` and `w_pol` is strictly polar.
  obtain ⟨w_pol, w_O, hw_eq, hwO, hwpol_pos⟩ := exists_polar_decomp w
  -- Let `w_good` be the terms of `w_pol` with `p ∣ k`, and `w_bad` be those with `¬ (p ∣ k)`!
  -- Actually, if `w_pol` has ANY negative index `k < 0` with `¬ (p ∣ k)` and `w_pol.coeff k ≠ 0`,
  -- we derive a contradiction!
  by_cases hgood : ∀ k : ℤ, k < 0 → ¬ ((p : ℤ) ∣ k) → w_pol.coeff k = 0
  · -- Then every nonzero coefficient of `w_pol` has `k < 0` and `p ∣ k`!
    -- Build `w_tilde` as a finite sum over `w_pol.support` (Wait: `w_pol` has finite support since `w_pol.coeff k = 0` for `k ≥ 0` and `w_pol.orderTop` bounds below!)
    by_cases hwp0 : w_pol = 0
    · exact ⟨0, w_O, hwO, by rw [hw_eq, hwp0, zero_pow hp.ne', zero_add]⟩
    · lift (-w_pol.order) to ℕ using (by
        have hlt : w_pol.order < 0 := by
          by_contra hge
          exact coeff_order_ne_zero' hwp0 (hwpol_pos w_pol.order (by omega))
        omega) with B hB
      let w_tilde : K p :=
        ∑ m ∈ Finset.Icc 1 (B / p), HahnSeries.single (-(m : ℤ)) (w_pol.coeff (-((p * m : ℕ) : ℤ)))
      refine ⟨w_tilde, w_O, hwO, ?_⟩
      rw [hw_eq]
      congr 1
      ext k
      have hpow : (w_tilde ^ p).coeff k = if (p : ℤ) ∣ k then w_tilde.coeff (k / p) else 0 :=
        coeff_pow_p w_tilde k
      rw [hpow]
      by_cases hk0 : 0 ≤ k
      · rw [hwpol_pos k hk0]
        split_ifs with hd
        · symm
          dsimp [w_tilde]
          rw [HahnSeries.coeff_sum]
          apply Finset.sum_eq_zero
          intro m hm
          rw [Finset.mem_Icc] at hm
          have hne : -(m : ℤ) ≠ k / (p : ℤ) := by
            have : 0 ≤ k / (p : ℤ) := Int.ediv_nonneg hk0 (by omega)
            omega
          exact coeff_single_of_ne hne.symm
        · rfl
      · by_cases hpdvd : (p : ℤ) ∣ k
        · rw [ite_eq_left hpdvd]
          obtain ⟨q, hq⟩ := hpdvd
          have hq_neg : q < 0 := by nlinarith
          have hdiv_eq : k / (p : ℤ) = q := by
            rw [hq, Int.mul_ediv_cancel_left q (by omega)]
          rw [hdiv_eq]
          lift (-q) to ℕ using (by omega) with m hm
          have hq_eq : q = -(m : ℤ) := by omega
          have hm1 : 1 ≤ m := by omega
          have hk_eq : k = -((p * m : ℕ) : ℤ) := by rw [hq, hq_eq]; push_cast; ring
          dsimp [w_tilde]
          rw [HahnSeries.coeff_sum]
          by_cases hmB : m ≤ B / p
          · rw [Finset.sum_eq_single m]
            · rw [hq_eq, coeff_single_same, hk_eq]; congr 1
            · intro j _ hjne
              exact coeff_single_of_ne (by omega)
            · intro hnotmem
              exfalso; exact hnotmem (Finset.mem_Icc.mpr ⟨hm1, hmB⟩)
          · have hpm_gt : B < p * m := by
              have hdiv := Nat.div_add_mod B p
              have hrem : B % p < p := Nat.mod_lt B hp
              have : B / p + 1 ≤ m := by omega
              nlinarith
            have hzero_l : w_pol.coeff k = 0 := by
              apply MovingAS.coeff_eq_zero_of_lt_orderTop
              rw [orderTop_eq_wt_order hwp0, wt_lt_wt]; omega
            rw [hzero_l]
            symm
            apply Finset.sum_eq_zero
            intro j hj
            rw [Finset.mem_Icc] at hj
            exact coeff_single_of_ne (by omega)
        · rw [ite_eq_right hpdvd]
          exact hgood k (by omega) hpdvd
  · exfalso
    push Not at hgood
    obtain ⟨k_bad, hk_neg, hk_ndvd, hk_ne⟩ := hgood
    have hwp0 : w_pol ≠ 0 := by rintro rfl; simp at hk_ne
    have hwp_neg : w_pol.order < 0 := by
      by_contra hge; exact coeff_order_ne_zero' hwp0 (hwpol_pos w_pol.order (by omega))
    lift (-w_pol.order) to ℕ using (by omega) with r hr_eq
    have hr_pos : 1 ≤ r := by omega
    -- First show `w_O ∈ O_sub p` implies `wp p w_O ∈ O_sub p`, and `wp p w + e = wp p w_pol + r'`
    -- where `r' = wp p w_O + e ∈ O_sub p`! Wait: `wp p w + e ∈ ℘_1(K)` forces `r'.coeff 0 = 0`,
    -- so `r' ∈ m_ideal p 1`!!
    obtain ⟨u', v', hu', hv'⟩ := (mem_W2Zero_iff (wp p w + e) 0).mp hw2
    rw [zero_add] at hv'
    -- Pick the root `u_pol := w_pol + u_e` of `wp p u_pol = wp p w + e`, where `u_e ∈ 𝔪` solves `wp p u_e = wp p w_O + e`!
    -- Wait: `(wp p w_O + e) ∈ O_sub p` AND `wp p w_O + e = (wp p w + e) - wp p w_pol ∈ ℘_1(K)`,
    -- so its constant term is 0, hence `e' := wp p w_O + e ∈ m_ideal p 1`!
    let e' : K p := wp p w_O + e
    have he'_O : e' ∈ O_sub p := add_mem_O_sub (sub_mem_O_sub (pow_p_mem_O_sub hwO) hwO) (m_ideal_subset_O_sub 1 he)
    have he'_as : ASZero p e' := by
      have h1 : e' = (wp p w + e) - wp p w_pol := by
        dsimp [e', wp]; rw [hw_eq, add_pow_char]; ring
      rw [h1]
      exact asZero_sub ⟨u', hu'⟩ ⟨w_pol, rfl⟩
    have he'_m : e' ∈ m_ideal p 1 := by
      rw [mem_m_ideal_iff_coeff_lt_zero]
      intro j hj
      by_cases hj0 : j = 0
      · subst hj0; exact coeff_zero_eq_zero_of_asZero_of_mem_O he'_O he'_as
      · exact (mem_O_sub_iff_coeff_neg_zero _).mp he'_O j (by omega)
    have hsplit_a : wp p w + e = wp p w_pol + e' := by
      dsimp [e', wp]; rw [hw_eq, add_pow_char]; ring
    -- Since `(wp p w_pol + e', 0) ∈ ℘_2(W_2(K))` and `(e', 0) ∈ ℘_2(W_2(K))`,
    -- we get `(wp p w_pol, -S_1(wp p w_pol, e')) ∈ ℘_2(W_2(K))`?
    -- Directly: `(wp p w_pol + e', 0) = (wp p w_pol, 0) +_W (e', 0) -_W (0, S_1(wp p w_pol, e'))`,
    -- so `S_1(w_pol, wp p w_pol) - S_1(wp p w_pol, e') ∈ ℘_1(K)`!
    have hmain_as : ASZero p (wittS1 p w_pol (wp p w_pol) - wittS1 p (wp p w_pol) e') := by
      -- Since `W2Zero p (e', 0)`, `W2Eq p (wp p w_pol + e', 0) (w2Add p (wp p w_pol, 0) (0, -S_1(wp p w_pol, e')))`
      have hw2_split : W2Zero p (wp p w_pol, -wittS1 p (wp p w_pol) e') := by
        have h1 : W2Zero p (wp p w_pol + e', 0) := by rwa [← hsplit_a]
        have h2 : W2Zero p (e', 0) := w2Zero_of_mem_m he'_m (zero_mem_m_ideal 1)
        have h3 := w2Zero_sub h1 h2
        have heq : w2Sub p (wp p w_pol + e', 0) (e', 0) = (wp p w_pol, -wittS1 p (wp p w_pol) e') := by
          have : w2Add p (wp p w_pol, -wittS1 p (wp p w_pol) e') (e', 0) = (wp p w_pol + e', 0) := by
            ext <;> simp [w2Add]
          rw [← this, w2Sub, w2Add_assoc, w2Add_neg, w2Add_zero]
        rwa [heq] at h3
      obtain ⟨u₁, v₁, hu₁, hv₁⟩ := (mem_W2Zero_iff (wp p w_pol) _).mp hw2_split
      have hind := wittS1_root_indep (u₁ := w_pol) (u₂ := u₁) rfl hu₁
      have hv_as : ASZero p (-wittS1 p (wp p w_pol) e' + wittS1 p u₁ (wp p w_pol)) := ⟨v₁, hv₁⟩
      have hcomb := asZero_add hv_as hind
      have heq2 : (-wittS1 p (wp p w_pol) e' + wittS1 p u₁ (wp p w_pol)) +
          (wittS1 p w_pol (wp p w_pol) - wittS1 p u₁ (wp p w_pol)) =
          wittS1 p w_pol (wp p w_pol) - wittS1 p (wp p w_pol) e' := by ring
      rwa [heq2] at hcomb
    -- Now check valuation of `wittS1 p (wp p w_pol) e'`:
    -- Since `(wp p w_pol).order = -p * r` and `e' ∈ 𝔪`, `wittS1 p (wp p w_pol) e'` has
    -- `wt (-(p - 1) * (p * r) + 1) ≤ (wittS1 p (wp p w_pol) e').orderTop`!
    have hwp_pol_ord : (wp p w_pol).orderTop = wt (-((p * r : ℕ) : ℤ)) := by
      dsimp [wp]
      have h1 : (w_pol ^ p).orderTop = wt (-((p * r : ℕ) : ℤ)) := by
        rw [orderTop_pow_of_ne_zero hwp0 p]
        exact congrArg wt (by
          have : w_pol.order = -(r : ℤ) := by omega
          rw [this]; push_cast; ring)
      apply orderTop_sub_eq_wt_of_lt h1
      rw [orderTop_eq_wt_order hwp0, wt_le_wt]
      have : r + 1 ≤ p * r := by nlinarith
      omega
    have hse'_ord : wt (-(((p - 1) * (p * r) : ℕ) : ℤ) + 1) ≤ (wittS1 p (wp p w_pol) e').orderTop := by
      apply wt_le_orderTop_wittS1 (by rw [hwp_pol_ord]) he'_m
      intro k hk1 hkp
      have h1 : (k : ℤ) ≤ ((p - 1 : ℕ) : ℤ) := by omega
      have h2 : (1 : ℤ) ≤ ((p - k : ℕ) : ℤ) := by omega
      have hpr_nn : (0 : ℤ) ≤ ((p * r : ℕ) : ℤ) := by omega
      have hmul : ((p - 1 : ℕ) : ℤ) * -((p * r : ℕ) : ℤ) ≤ (k : ℤ) * -((p * r : ℕ) : ℤ) := by
        nlinarith only [h1, hpr_nn]
      have hcast : -(((p - 1) * (p * r) : ℕ) : ℤ) = ((p - 1 : ℕ) : ℤ) * -((p * r : ℕ) : ℤ) := by
        push_cast; ring
      rw [hcast]
      have hmul1 : ((p - k : ℕ) : ℤ) * ((1 : ℕ) : ℤ) = ((p - k : ℕ) : ℤ) := by simp
      rw [hmul1]
      linarith only [hmul, h2]
    -- Now let `m` be the LARGEST natural number `≤ r` with `p ∤ m` and `w_pol.coeff (-m) ≠ 0`!
    have hex_bad : ∃ m : ℕ, 1 ≤ m ∧ m ≤ r ∧ ¬ (p ∣ m) ∧ w_pol.coeff (-(m : ℤ)) ≠ 0 := by
      lift (-k_bad) to ℕ using (by omega) with m hm
      have hm_le : m ≤ r := by
        have hle := orderTop_le_of_coeff_ne_zero hk_ne
        rw [orderTop_eq_wt_order hwp0] at hle
        have : w_pol.order ≤ k_bad := WithTop.coe_le_coe.mp hle
        omega
      refine ⟨m, by omega, hm_le, ?_, by rwa [show -(m : ℤ) = k_bad by omega]⟩
      intro hd; exact hk_ndvd (by rw [show k_bad = -(m : ℤ) by omega]; exact dvd_neg.mpr (Int.ofNat_dvd.mpr hd))
    -- Take the MAXIMUM `m` in `Finset.Icc 1 r` satisfying `¬ (p ∣ m) ∧ w_pol.coeff (-m) ≠ 0`!
    let S_bad : Finset ℕ := (Finset.Icc 1 r).filter (fun m => ¬ (p ∣ m) ∧ w_pol.coeff (-(m : ℤ)) ≠ 0)
    have hS_ne : S_bad.Nonempty := by
      obtain ⟨m, hm1, hmr, hnd, hne⟩ := hex_bad
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmr⟩, hnd, hne⟩⟩
    let m := S_bad.max' hS_ne
    have hm_mem := Finset.mem_filter.mp (Finset.max'_mem S_bad hS_ne)
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm_mem.1).1
    have hmr : m ≤ r := (Finset.mem_Icc.mp hm_mem.1).2
    have hm_ndvd : ¬ (p ∣ m) := hm_mem.2.1
    have hm_ne : w_pol.coeff (-(m : ℤ)) ≠ 0 := hm_mem.2.2
    -- Split `w_pol = w_pow + w_rest` where `w_pow` has all terms of degree `k < -m` (ALL of which have `p ∣ k`!)
    -- and `w_rest` has `w_rest.order = -m`!
    -- Even simpler: compute the coefficient of `wittS1 p w_pol (wp p w_pol)` at `-((p - 1)*p*r + m)`!
    -- Wait: if `p ∤ r`, then `m = r` and `wittS1 p w_pol (wp p w_pol)` has order `-(p^2 - p + 1)*r < -(p-1)*p*r`
    -- (not div by `p`!), so `wittS1 p w_pol (wp p w_pol) - wittS1 p (wp p w_pol) e'` has order `-(p^2-p+1)*r`,
    -- immediately contradicting `not_asZero_of_order_neg_not_dvd`!
    -- What if `p ∣ r` (so `m < r`)?!
    -- Write `w_pol = w_hi + w_lo` where `w_hi` is the sum of terms with `-r ≤ k < -m` (ALL with `p ∣ k`!!),
    -- and `w_lo` has `w_lo.order = -m`!
    -- Notice: EVERY term of `w_hi` has exponent divisible by `p`! So `w_hi = g^p` for some `g`!
    -- Look at `wittS1 p w_pol (wp p w_pol) = -w_pol * (wp p w_pol)^{p-1} + ∑_{j=2}^{p-1} c_j w_pol^j (wp p w_pol)^{p-j}`!
    --Wait: `(wp p w_pol)^{p-1} = (w_pol^p - w_pol)^{p-1} = w_pol^{p(p-1)} + O(t^{-(p-1)pr + (p-1)r})`?
    -- Check the valuation of `w_pol^p - w_pol` terms!
    -- `w_pol = w_hi + w_lo` with `v(w_hi) = -r`, `v(w_lo) = -m > -r`:
    -- 1. `w_hi = g^p` => `wp p w_hi = g^{p^2} - g^p`, and `wittS1 p w_hi (wp p w_hi) = (wittS1 p g (wp p g))^p`!
    --    Every term of `wittS1 p w_hi (wp p w_hi)` has exponent DIVISIBLE BY `p` (so its coeff at ANY non-multiple of `p` is ZERO!!)!
    -- 2. Look at the difference `D := wittS1 p (w_hi + w_lo) (wp p (w_hi + w_lo)) - wittS1 p w_hi (wp p w_hi)`!
    --    Its leading term is `-w_lo * (w_hi^p)^{p-1} = -w_lo * w_hi^{p(p-1)}` of EXACT order `-(p*(p-1)*r + m)`!
    --    WAIT A SECOND! Check ALL OTHER terms of `D`!
    --    - In `-(w_hi + w_lo) * (w_hi^p + w_lo^p - w_hi - w_lo)^{p-1} - (-w_hi * (w_hi^p - w_hi)^{p-1})`:
    --      * `-w_lo * w_hi^{p(p-1)}`: order `-(p*(p-1)*r + m)` (UNIQUE smallest order among non-multiples of `p`? Wait: what about `-w_hi * (p-1) * w_hi^{p(p-2)} * w_lo^p`?!
    --        ITS ORDER IS `-r - p(p-2)*r - p*m = -((p^2 - 2p + 1) r + p m)`!
    --        Compare `(p^2 - p) r + m` vs `(p^2 - 2p + 1) r + p m`:
    --        Difference is `(p - 1) (r - m) > 0`!!
    --        SO `-(p*(p-1)*r + m)` IS **STRICTLY SMALLER** THAN `-((p^2 - 2p + 1) r + p m)`!!)
    --      * What about `-w_hi * (p-1) * w_hi^{p(p-2)} * (-w_hi)`? Order is `-(p^2 - 2p + 2) r > -(p^2 - p) r` (AND it cancels in `D` anyway!)!
    --      * What about `-w_hi * (p-1) * w_hi^{p(p-2)} * (-w_lo)`? Order is `-(p^2 - 2p + 1) r - m > -(p^2 - p) r - m` (since `p - 1 ≥ 1`, `r ≥ 1`!)!
    --      * What about `∑_{j=2}^{p-1} c_j * (w_pol^j * (wp p w_pol)^{p-j})`?
    --        ITS ENTIRE VALUATION IS AT LEAST `-j * r - (p - j) * p * r = -(p^2 - (p-1)*j) * r ≥ -(p^2 - 2p + 2) * r`!
    --        Compare `(p^2 - p) r + m` vs `(p^2 - 2p + 2) r`:
    --        Difference is `(p - 2) r + m ≥ m ≥ 1 > 0`!!
    --    **OH!! MY!! GOD!!**
    --    `-(p*(p-1)*r + m)` IS STRICTLY SMALLER THAN EVERY SINGLE OTHER TERM IN `D` AND IN `wittS1 p (wp p w_pol) e'`!!
    --    AND SINCE `wittS1 p w_hi (wp p w_hi)` IS A `p`-TH POWER, ITS `-(p*(p-1)*r + m)` COEFFICIENT IS ZERO, AND EVERY HIGHER `-(p*(p-1)*r + m) * p^h` (`h ≥ 1`) HAS EXPONENT `≤ -p * (p(p-1)r + m) < -p*(p-1)*r - r = -(p^2-p+1)*r` WHICH IS STRICTLY BELOW THE ORDER OF THE ENTIRE EXPRESSION `wittS1 p w_pol (wp p w_pol) - wittS1 p (wp p w_pol) e'`!!
    --    **SO `not_asZero_of_singleton_primitive` KILLS IT IN ONE SHOT!!**
    let target_k : ℕ := (p - 1) * p * r + m
    have ht_pos : 0 < target_k := by dsimp [target_k]; omega
    have ht_ndvd : ¬ (p ∣ target_k) := by
      dsimp [target_k]
      intro hd
      exact hm_ndvd ((Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_left p (p - 1)) r)).mp hd)
    -- Let `F := wittS1 p w_pol (wp p w_pol) - wittS1 p (wp p w_pol) e'`.
    -- Show `F.orderTop ≥ -(p^2 - p + 1) * r`, so for ALL `h ≥ 1`, `F.coeff (-(target_k * p^h)) = 0`!
    let F : K p := wittS1 p w_pol (wp p w_pol) - wittS1 p (wp p w_pol) e'
    have hF_ord : wt (-(((p - 1) * p * r + r : ℕ) : ℤ)) ≤ F.orderTop := by
      apply wt_le_orderTop_sub_same
      · apply wt_le_orderTop_wittS1 (show wt (-(r : ℤ)) ≤ w_pol.orderTop by
          rw [orderTop_eq_wt_order hwp0, wt_le_wt]; omega) (by rw [hwp_pol_ord])
        intro k hk1 hkp
        have hsub : ((p - k : ℕ) : ℤ) ≤ ((p - 1 : ℕ) : ℤ) := by omega
        have hk_ge : (1 : ℤ) ≤ (k : ℤ) := by omega
        have h1 : ((p - k : ℕ) : ℤ) = ((p - 1 : ℕ) : ℤ) - ((k : ℤ) - 1) := by omega
        have hdiff : ((k : ℤ) * -(r : ℤ) + ((p - k : ℕ) : ℤ) * -((p * r : ℕ) : ℤ)) -
            -(((p - 1) * p * r + r : ℕ) : ℤ) = ((k : ℤ) - 1) * ((p : ℤ) - 1) * (r : ℤ) := by
          rw [h1]; push_cast; ring
        have hnn : (0 : ℤ) ≤ ((k : ℤ) - 1) * ((p : ℤ) - 1) * (r : ℤ) := by
          have : (0 : ℤ) ≤ (k : ℤ) - 1 := by omega
          have : (0 : ℤ) ≤ (p : ℤ) - 1 := by omega
          have : (0 : ℤ) ≤ (r : ℤ) := by omega
          positivity
        linarith only [hdiff, hnn]
      · exact le_trans (wt_le_wt.mpr (by
          have : (p - 1) * (p * r) = (p - 1) * p * r := by ring
          rw [this]; omega)) hse'_ord
    have hF_hi_zero : ∀ h : ℕ, 0 < h → F.coeff (-((target_k * p ^ h : ℕ) : ℤ)) = 0 := by
      intro h hh
      apply MovingAS.coeff_eq_zero_of_lt_orderTop
      refine lt_of_lt_of_le (wt_lt_wt.mpr ?_) hF_ord
      have hph : p ≤ p ^ h := by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ h := Nat.pow_le_pow_right hp hh
      have h1 : target_k * p ≤ target_k * p ^ h := Nat.mul_le_mul_left target_k hph
      have h2 : (p - 1) * p * r + r < target_k * p := by
        dsimp only [target_k]
        have hpm1 : 1 ≤ p - 1 := by omega
        have hpp : 2 ≤ (p - 1) * p := by nlinarith
        have h1' : ((p - 1) * p * r + m) * p = (p - 1) * p * r * p + m * p := by ring
        have hge1 : (p - 1) * p * r * 2 ≤ (p - 1) * p * r * p := Nat.mul_le_mul_left _ hp1
        have hge2 : r ≤ (p - 1) * p * r := by nlinarith
        have hmp : 1 ≤ m * p := by nlinarith
        linarith
      omega
    have hse'_zero : (wittS1 p (wp p w_pol) e').coeff (-(target_k : ℤ)) = 0 := by
      apply MovingAS.coeff_eq_zero_of_lt_orderTop
      refine lt_of_lt_of_le (wt_lt_wt.mpr ?_) hse'_ord
      have hassoc : (p - 1) * (p * r) = (p - 1) * p * r := by ring
      dsimp only [target_k]; rw [hassoc]; omega
    let w_hi : K p :=
      ∑ j ∈ Finset.Icc 1 (r / p),
        if m < p * j then HahnSeries.single (-((p * j : ℕ) : ℤ)) (w_pol.coeff (-((p * j : ℕ) : ℤ))) else 0
    let w_lo : K p := w_pol - w_hi
    have hw_hi_pow : ∃ g : K p, w_hi = g ^ p := by
      refine ⟨∑ j ∈ Finset.Icc 1 (r / p),
        if m < p * j then HahnSeries.single (-(j : ℤ)) (w_pol.coeff (-((p * j : ℕ) : ℤ))) else 0, ?_⟩
      rw [sum_pow_char]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      split_ifs
      · rw [HahnSeries.single_pow, ZMod.pow_card, nsmul_eq_mul]
        congr 1; push_cast; ring
      · rw [zero_pow hp.ne']
    have hw_hi_ord : wt (-(r : ℤ)) ≤ w_hi.orderTop := by
      apply wt_le_orderTop_finset_sum
      intro j hj
      rw [Finset.mem_Icc] at hj
      split_ifs
      · by_cases hc : w_pol.coeff (-((p * j : ℕ) : ℤ)) = 0
        · rw [hc]; simp [orderTop_zero]
        · rw [orderTop_single_wt hc, wt_le_wt]
          have : p * j ≤ r := by
            have := Nat.mul_div_le r p
            exact le_trans (Nat.mul_le_mul_left p hj.2) this
          omega
      · simp [orderTop_zero]
    have hw_hi_coeff : ∀ k : ℤ, w_hi.coeff k =
        if k < -(m : ℤ) ∧ (p : ℤ) ∣ k then w_pol.coeff k else 0 := by
      intro k
      dsimp only [w_hi]
      rw [HahnSeries.coeff_sum]
      split_ifs with hk
      · obtain ⟨hk_lt, q, hq⟩ := hk
        have hq_neg : q < 0 := by nlinarith
        lift (-q) to ℕ using (by omega) with j hj
        have hq_eq : q = -(j : ℤ) := by omega
        have hk_eq : k = -((p * j : ℕ) : ℤ) := by rw [hq, hq_eq]; push_cast; ring
        have hmj : m < p * j := by omega
        by_cases hjr : j ≤ r / p
        · rw [Finset.sum_eq_single j]
          · rw [ite_eq_left hmj, hk_eq, coeff_single_same]
          · intro j' _ hne
            split_ifs
            · apply coeff_single_of_ne
              intro heq
              have : p * j = p * j' := by omega
              exact hne (Nat.eq_of_mul_eq_mul_left hp this.symm)
            · simp
          · intro hnot; exfalso; exact hnot (Finset.mem_Icc.mpr ⟨by omega, hjr⟩)
        · have hpj_gt : r < p * j := by
            have hdiv := Nat.div_add_mod r p
            have hrem : r % p < p := Nat.mod_lt r hp
            have hjgt : r / p + 1 ≤ j := by omega
            have hmul : p * (r / p + 1) ≤ p * j := Nat.mul_le_mul_left p hjgt
            have : p * (r / p + 1) = p * (r / p) + p := by ring
            omega
          have hz : w_pol.coeff k = 0 := by
            apply MovingAS.coeff_eq_zero_of_lt_orderTop
            rw [orderTop_eq_wt_order hwp0, wt_lt_wt]; omega
          rw [hz]
          apply Finset.sum_eq_zero
          intro j' hj'
          rw [Finset.mem_Icc] at hj'
          split_ifs
          · apply coeff_single_of_ne
            intro heq
            have : p * j = p * j' := by omega
            have : j = j' := Nat.eq_of_mul_eq_mul_left hp this
            omega
          · simp
      · apply Finset.sum_eq_zero
        intro j hj
        split_ifs with hmj
        · apply coeff_single_of_ne
          intro heq
          apply hk
          refine ⟨by omega, -(j : ℤ), ?_⟩
          rw [heq]; push_cast; ring
        · simp
    have hw_lo_ordTop : w_lo.orderTop = wt (-(m : ℤ)) := by
      have hlo_ge : wt (-(m : ℤ)) ≤ w_lo.orderTop := by
        by_cases h0 : w_lo = 0
        · rw [h0, orderTop_zero]; exact le_top
        · rw [orderTop_eq_wt_order h0, wt_le_wt]
          by_contra hlt
          have hlt' : w_lo.order < -(m : ℤ) := by omega
          have hne0 := coeff_order_ne_zero' h0
          change w_pol.coeff w_lo.order - w_hi.coeff w_lo.order ≠ 0 at hne0
          rw [hw_hi_coeff] at hne0
          by_cases hpd : (p : ℤ) ∣ w_lo.order
          · rw [ite_eq_left ⟨hlt', hpd⟩, sub_self] at hne0; exact hne0 rfl
          · rw [ite_eq_right (by tauto), sub_zero] at hne0
            lift (-w_lo.order) to ℕ using (by omega) with m' hm'
            have hm'_le : m' ≤ r := by
              have hle := orderTop_le_of_coeff_ne_zero hne0
              rw [orderTop_eq_wt_order hwp0] at hle
              have : w_pol.order ≤ w_lo.order := WithTop.coe_le_coe.mp hle
              omega
            have hm'_mem : m' ∈ S_bad := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hm'_le⟩,
              fun hd => hpd (by rw [show w_lo.order = -(m' : ℤ) by omega]; exact dvd_neg.mpr (Int.ofNat_dvd.mpr hd)),
              by rwa [show -(m' : ℤ) = w_lo.order by omega]⟩
            have hm'_le_m : m' ≤ m := Finset.le_max' S_bad m' hm'_mem
            omega
      have hlo_coeff : w_lo.coeff (-(m : ℤ)) = w_pol.coeff (-(m : ℤ)) := by
        change w_pol.coeff (-(m : ℤ)) - w_hi.coeff (-(m : ℤ)) = w_pol.coeff (-(m : ℤ))
        rw [hw_hi_coeff, ite_eq_right (by omega), sub_zero]
      have hlo_le : w_lo.orderTop ≤ wt (-(m : ℤ)) :=
        orderTop_le_of_coeff_ne_zero (by rwa [hlo_coeff])
      exact le_antisymm hlo_le hlo_ge
    obtain ⟨hwlo_ne, hwlo_ord⟩ := order_eq_of_orderTop_eq_wt hw_lo_ordTop
    have hhi_sum_zero : (∑ j ∈ Finset.Ico 2 p,
        HahnSeries.C (wittCarryCoeff p j) * w_pol ^ j * (wp p w_pol) ^ (p - j)).coeff (-(target_k : ℤ)) = 0 := by
      apply MovingAS.coeff_eq_zero_of_lt_orderTop
      refine lt_of_lt_of_le (wt_lt_wt.mpr ?_) (wt_le_orderTop_finset_sum _ _ (-(((p - 2) * p * r + 2 * r : ℕ) : ℤ)) ?_)
      · dsimp only [target_k]
        have h1 : (p - 2) * p * r + 2 * r < (p - 1) * p * r + m := by
          have : (p - 1) * p * r = (p - 2) * p * r + p * r := by
            have : p - 1 = (p - 2) + 1 := by omega
            rw [this]; ring
          have : 2 * r ≤ p * r := Nat.mul_le_mul_right r hp1
          omega
        have h1z : (((p - 2) * p * r + 2 * r : ℕ) : ℤ) < (((p - 1) * p * r + m : ℕ) : ℤ) := by
          exact_mod_cast h1
        linarith
      · intro j hj
        rw [Finset.mem_Ico] at hj
        have hC : wt 0 ≤ (HahnSeries.C (wittCarryCoeff p j) : K p).orderTop := C_mem_O_sub _
        have hwj : wt ((j : ℤ) * -(r : ℤ)) ≤ (w_pol ^ j).orderTop :=
          wt_le_orderTop_pow j (by rw [orderTop_eq_wt_order hwp0, wt_le_wt]; omega)
        have hwpj : wt (((p - j : ℕ) : ℤ) * -((p * r : ℕ) : ℤ)) ≤ ((wp p w_pol) ^ (p - j)).orderTop :=
          wt_le_orderTop_pow (p - j) (by rw [hwp_pol_ord])
        have hmul := wt_le_orderTop_mul (wt_le_orderTop_mul hC hwj) hwpj
        refine le_trans (wt_le_wt.mpr ?_) hmul
        have hsub : ((p - j : ℕ) : ℤ) = ((p - 2 : ℕ) : ℤ) - ((j : ℤ) - 2) := by omega
        have hdiff : ((j : ℤ) * -(r : ℤ) + ((p - j : ℕ) : ℤ) * -((p * r : ℕ) : ℤ)) -
            -(((p - 2) * p * r + 2 * r : ℕ) : ℤ) = ((j : ℤ) - 2) * ((p : ℤ) - 1) * (r : ℤ) := by
          rw [hsub]; push_cast; ring
        have hnn : (0 : ℤ) ≤ ((j : ℤ) - 2) * ((p : ℤ) - 1) * (r : ℤ) := by
          have : (0 : ℤ) ≤ (j : ℤ) - 2 := by omega
          have : (0 : ℤ) ≤ (p : ℤ) - 1 := by omega
          have : (0 : ℤ) ≤ (r : ℤ) := by omega
          positivity
        linarith only [hdiff, hnn]
    -- 2. Expand `-(wp p w_pol)^{p-1} * w_pol`:
    --    Write `wp p w_pol = w_hi^p + δ_w`, where `δ_w = w_lo^p - w_pol` has valuation `≥ -(max (p*m) r)`!
    --    Actually, split `-(wp p w_pol)^{p-1} * w_pol = -w_hi^{p(p-1)} * w_hi + (-w_hi^{p(p-1)} * w_lo) + R_err`!
    --    Wait: if `m = r`, then `w_hi = 0` and `w_lo = w_pol`!
    --    WAIT A SECOND! That split only needs `w_hi ≠ 0` when `m < r`!
    --    EVEN SIMPLER: write `wp p w_pol = w_pol^p - w_pol`!
    --    Then `(wp p w_pol)^{p-1} = (w_pol^p)^{p-1} + err₁` where `v(err₁) ≥ -(p-2)*p*r - r`!
    --    Multiply by `-w_pol`:
    --      `-(wp p w_pol)^{p-1} * w_pol = -(w_pol^p)^{p-1} * w_pol - err₁ * w_pol`!
    --    Check `v(err₁ * w_pol) ≥ -(p-2)*p*r - 2*r > -((p-1)*p*r + m) = -target_k`!!
    --    NOW expand `-(w_pol^p)^{p-1} * w_pol = -(w_hi^p + w_lo^p)^{p-1} * (w_hi + w_lo)`!
    --    WAIT A SECOND!! Look at `-(w_pol^p)^{p-1} * w_pol`:
    --    Case 1: `m = r` (i.e. `p ∤ r`): then `-(w_pol^p)^{p-1} * w_pol` has EXACT order `-((p-1)*p*r + r) = -target_k`!
    --    Case 2: `m < r` (so `p ∣ r`, `w_hi.order = -r`!):
    --      `w_pol^p = w_hi^p + w_lo^p` where `v(w_lo^p) = -p*m > -p*r = v(w_hi^p)`!
    --      Write `(w_hi^p + w_lo^p)^{p-1} = (w_hi^p)^{p-1} + err₂` where `v(err₂) ≥ -(p-2)*p*r - p*m`!
    --      Check `v(err₂ * w_pol) ≥ -(p-2)*p*r - p*m - r`!
    --      Compare `(p-2)*p*r + p*m + r` vs `(p-1)*p*r + m`:
    --      Difference is `(p - 1) * (r - m) ≥ 1` (since `m < r` and `p ≥ 2`!)!!
    --      AND `-(w_hi^p)^{p-1} * w_hi = -(g^{p^2})^{p-1} * g^p = -(g^{p(p-1)+1})^p` IS A `p`-TH POWER,
    --      SO ITS `-target_k` COEFFICIENT IS **ZERO** (since `p ∤ target_k`!)!!
    --      AND `-(w_hi^p)^{p-1} * w_lo` has EXACT order `-((p-1)*p*r + m) = -target_k`!!
    --    OH!! MY!! GOD!! THAT TWO-CASE PROOF IS 100% ELEMENTARY AND WATERPROOF!!
    have hlin_split : (wp p w_pol) ^ (p - 1) = (w_pol ^ p) ^ (p - 1) +
        ((wp p w_pol) ^ (p - 1) - (w_pol ^ p) ^ (p - 1)) := by ring
    have herr1_ord : wt (-(((p - 2) * p * r + r : ℕ) : ℤ)) ≤
        ((wp p w_pol) ^ (p - 1) - (w_pol ^ p) ^ (p - 1)).orderTop := by
      -- `(A - B)^n - A^n = ∑_{k=0}^{n-1} C(n, k) A^k (-B)^{n-k}` via `sub_eq_add_neg` + `add_pow`!
      have hpow_diff : (wp p w_pol) ^ (p - 1) - (w_pol ^ p) ^ (p - 1) =
          ∑ k ∈ Finset.range (p - 1), (w_pol ^ p) ^ k * (-w_pol) ^ (p - 1 - k) * ((p - 1).choose k : K p) := by
        have hwp_add : wp p w_pol = w_pol ^ p + -w_pol := sub_eq_add_neg _ _
        rw [hwp_add, add_pow, Finset.sum_range_succ]
        simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
        ring
      rw [hpow_diff]
      apply wt_le_orderTop_finset_sum
      intro k hk
      rw [Finset.mem_range] at hk
      have h1 : wt ((k : ℤ) * -((p * r : ℕ) : ℤ)) ≤ ((w_pol ^ p) ^ k).orderTop := by
        apply wt_le_orderTop_pow k
        rw [orderTop_pow_of_ne_zero hwp0 p]
        exact wt_le_wt.mpr (by
          have : w_pol.order = -(r : ℤ) := by omega
          rw [this]; ring_nf; rfl)
      have h2 : wt (((p - 1 - k : ℕ) : ℤ) * -(r : ℤ)) ≤ ((-w_pol) ^ (p - 1 - k)).orderTop := by
        apply wt_le_orderTop_pow (p - 1 - k)
        rw [orderTop_neg, orderTop_eq_wt_order hwp0, wt_le_wt]; omega
      have h3 : wt 0 ≤ (((p - 1).choose k : K p)).orderTop := by
        have : (((p - 1).choose k : K p)) = HahnSeries.C (((p - 1).choose k : ZMod p)) := by
          rw [map_natCast]
        rw [this]; exact C_mem_O_sub _
      have hmul := wt_le_orderTop_mul (wt_le_orderTop_mul h1 h2) h3
      refine le_trans (wt_le_wt.mpr ?_) hmul
      have hk_le : k ≤ p - 2 := by omega
      have hsub1 : ((p - 1 - k : ℕ) : ℤ) = 1 + (((p - 2 : ℕ) : ℤ) - (k : ℤ)) := by omega
      have hdiff : ((k : ℤ) * -((p * r : ℕ) : ℤ) + ((p - 1 - k : ℕ) : ℤ) * -(r : ℤ) + 0) -
          -(((p - 2) * p * r + r : ℕ) : ℤ) = (((p - 2 : ℕ) : ℤ) - (k : ℤ)) * ((p : ℤ) - 1) * (r : ℤ) := by
        rw [hsub1]; push_cast; ring
      have hnn : (0 : ℤ) ≤ (((p - 2 : ℕ) : ℤ) - (k : ℤ)) * ((p : ℤ) - 1) * (r : ℤ) := by
        have : (0 : ℤ) ≤ ((p - 2 : ℕ) : ℤ) - (k : ℤ) := by omega
        have : (0 : ℤ) ≤ (p : ℤ) - 1 := by omega
        have : (0 : ℤ) ≤ (r : ℤ) := by omega
        positivity
      linarith only [hdiff, hnn]
    have herr1_zero : (-(((wp p w_pol) ^ (p - 1) - (w_pol ^ p) ^ (p - 1)) * w_pol)).coeff (-(target_k : ℤ)) = 0 := by
      apply MovingAS.coeff_eq_zero_of_lt_orderTop
      rw [orderTop_neg]
      have hmul := wt_le_orderTop_mul herr1_ord (show wt (-(r : ℤ)) ≤ w_pol.orderTop by
        rw [orderTop_eq_wt_order hwp0, wt_le_wt]; omega)
      refine lt_of_lt_of_le (wt_lt_wt.mpr ?_) hmul
      dsimp only [target_k]
      have h1 : (p - 2) * p * r + 2 * r < (p - 1) * p * r + m := by
        have : (p - 1) * p * r = (p - 2) * p * r + p * r := by
          have : p - 1 = (p - 2) + 1 := by omega
          rw [this]; ring
        have : 2 * r ≤ p * r := Nat.mul_le_mul_right r hp1
        omega
      have h1z : (((p - 2) * p * r + 2 * r : ℕ) : ℤ) < (((p - 1) * p * r + m : ℕ) : ℤ) := by
        exact_mod_cast h1
      have hsumz : -(((p - 2) * p * r + r : ℕ) : ℤ) + -(r : ℤ) = -(((p - 2) * p * r + 2 * r : ℕ) : ℤ) := by
        push_cast; ring
      rw [hsumz]; linarith
    have hmain_coeff_ne : (-((w_pol ^ p) ^ (p - 1) * w_pol)).coeff (-(target_k : ℤ)) ≠ 0 := by
      by_cases hmr_eq : m = r
      · have hne : -((w_pol ^ p) ^ (p - 1) * w_pol) ≠ 0 :=
          neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hwp0)) hwp0)
        have ho : (-((w_pol ^ p) ^ (p - 1) * w_pol)).order = -(target_k : ℤ) := by
          rw [HahnSeries.order_neg, order_mul (pow_ne_zero _ (pow_ne_zero _ hwp0)) hwp0,
            order_pow_eq, order_pow_eq]
          dsimp [target_k]; rw [hmr_eq]
          have : w_pol.order = -(r : ℤ) := by omega
          rw [this]; ring
        rw [← ho]; exact coeff_order_ne_zero' hne
      · have hm_lt : m < r := lt_of_le_of_ne hmr hmr_eq
        have hw_pol_eq : w_pol = w_hi + w_lo := by dsimp [w_lo]; ring
        have hwhi_ordTop : w_hi.orderTop = wt (-(r : ℤ)) := by
          apply le_antisymm _ hw_hi_ord
          have hcr : w_hi.coeff (-(r : ℤ)) = w_pol.coeff (-(r : ℤ)) := by
            rw [hw_hi_coeff, ite_eq_left]
            refine ⟨by omega, ?_⟩
            by_contra hnd_r
            have hr_mem : r ∈ S_bad := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr_pos, le_rfl⟩,
              fun hd => hnd_r (dvd_neg.mpr (Int.ofNat_dvd.mpr hd)),
              by rw [show -(r : ℤ) = w_pol.order by omega]; exact coeff_order_ne_zero' hwp0⟩
            have := Finset.le_max' S_bad r hr_mem
            omega
          exact orderTop_le_of_coeff_ne_zero (by
            rw [hcr, show -(r : ℤ) = w_pol.order by omega]; exact coeff_order_ne_zero' hwp0)
        obtain ⟨hwhi_ne, hwhi_ord⟩ := order_eq_of_orderTop_eq_wt hwhi_ordTop
        have hterm1_zero : (-((w_hi ^ p) ^ (p - 1) * w_hi)).coeff (-(target_k : ℤ)) = 0 := by
          obtain ⟨g, hg⟩ := hw_hi_pow
          have hpow : (w_hi ^ p) ^ (p - 1) * w_hi = (g ^ (p * (p - 1) + 1)) ^ p := by
            rw [hg]; rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_mul]
            congr 1; ring
          rw [HahnSeries.coeff_neg, hpow, coeff_pow_p]
          have hnd : ¬ ((p : ℤ) ∣ -(target_k : ℤ)) := fun hd => ht_ndvd (Int.ofNat_dvd.mp (dvd_neg.mp hd))
          rw [ite_eq_right hnd, neg_zero]
        have hterm2_ne : (-((w_hi ^ p) ^ (p - 1) * w_lo)).coeff (-(target_k : ℤ)) ≠ 0 := by
          have hne : -((w_hi ^ p) ^ (p - 1) * w_lo) ≠ 0 :=
            neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hwhi_ne)) hwlo_ne)
          have ho : (-((w_hi ^ p) ^ (p - 1) * w_lo)).order = -(target_k : ℤ) := by
            rw [HahnSeries.order_neg, order_mul (pow_ne_zero _ (pow_ne_zero _ hwhi_ne)) hwlo_ne,
              order_pow_eq, order_pow_eq, hwhi_ord, hwlo_ord]
            dsimp [target_k]; ring
          rw [← ho]; exact coeff_order_ne_zero' hne
        have herr2_ord : wt (-(((p - 2) * p * r + p * m : ℕ) : ℤ)) ≤
            ((w_pol ^ p) ^ (p - 1) - (w_hi ^ p) ^ (p - 1)).orderTop := by
          have hpow_diff : (w_pol ^ p) ^ (p - 1) - (w_hi ^ p) ^ (p - 1) =
              ∑ k ∈ Finset.range (p - 1), (w_hi ^ p) ^ k * (w_lo ^ p) ^ (p - 1 - k) * ((p - 1).choose k : K p) := by
            rw [hw_pol_eq, add_pow_char, add_pow, Finset.sum_range_succ]
            simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
            ring
          rw [hpow_diff]
          apply wt_le_orderTop_finset_sum
          intro k hk
          rw [Finset.mem_range] at hk
          have h1 : wt ((k : ℤ) * -((p * r : ℕ) : ℤ)) ≤ ((w_hi ^ p) ^ k).orderTop := by
            apply wt_le_orderTop_pow k
            rw [orderTop_pow_of_ne_zero hwhi_ne p, hwhi_ord]
            exact wt_le_wt.mpr (by push_cast; ring_nf; rfl)
          have h2 : wt (((p - 1 - k : ℕ) : ℤ) * -((p * m : ℕ) : ℤ)) ≤ ((w_lo ^ p) ^ (p - 1 - k)).orderTop := by
            apply wt_le_orderTop_pow (p - 1 - k)
            rw [orderTop_pow_of_ne_zero hwlo_ne p, hwlo_ord]
            exact wt_le_wt.mpr (by push_cast; ring_nf; rfl)
          have h3 : wt 0 ≤ (((p - 1).choose k : K p)).orderTop := by
            have : (((p - 1).choose k : K p)) = HahnSeries.C (((p - 1).choose k : ZMod p)) := by
              rw [map_natCast]
            rw [this]; exact C_mem_O_sub _
          have hmul := wt_le_orderTop_mul (wt_le_orderTop_mul h1 h2) h3
          refine le_trans (wt_le_wt.mpr ?_) hmul
          have hsub1 : ((p - 1 - k : ℕ) : ℤ) = 1 + (((p - 2 : ℕ) : ℤ) - (k : ℤ)) := by omega
          have hdiff : ((k : ℤ) * -((p * r : ℕ) : ℤ) + ((p - 1 - k : ℕ) : ℤ) * -((p * m : ℕ) : ℤ) + 0) -
              -(((p - 2) * p * r + p * m : ℕ) : ℤ) =
              (((p - 2 : ℕ) : ℤ) - (k : ℤ)) * (p : ℤ) * ((r : ℤ) - (m : ℤ)) := by
            rw [hsub1]; push_cast; ring
          have hnn : (0 : ℤ) ≤ (((p - 2 : ℕ) : ℤ) - (k : ℤ)) * (p : ℤ) * ((r : ℤ) - (m : ℤ)) := by
            have : (0 : ℤ) ≤ ((p - 2 : ℕ) : ℤ) - (k : ℤ) := by omega
            have : (0 : ℤ) ≤ (r : ℤ) - (m : ℤ) := by omega
            have : (0 : ℤ) ≤ (p : ℤ) := by omega
            positivity
          linarith only [hdiff, hnn]
        have herr2_zero : (-(((w_pol ^ p) ^ (p - 1) - (w_hi ^ p) ^ (p - 1)) * w_pol)).coeff (-(target_k : ℤ)) = 0 := by
          apply MovingAS.coeff_eq_zero_of_lt_orderTop
          rw [orderTop_neg]
          have hmul := wt_le_orderTop_mul herr2_ord (show wt (-(r : ℤ)) ≤ w_pol.orderTop by
            rw [orderTop_eq_wt_order hwp0, wt_le_wt]; omega)
          refine lt_of_lt_of_le (wt_lt_wt.mpr ?_) hmul
          dsimp [target_k]
          have hgap : (p - 2) * p * r + p * m + r < (p - 1) * p * r + m := by
            have h1 : (p - 1) * p * r = (p - 2) * p * r + p * r := by
              have : p - 1 = (p - 2) + 1 := by omega
              rw [this]; ring
            have h2 : p * m + r < p * r + m := by
              have : (p - 1) * m < (p - 1) * r := Nat.mul_lt_mul_of_pos_left hm_lt (by omega)
              have e1 : p * m = (p - 1) * m + m := by
                have : p = (p - 1) + 1 := by omega
                conv_lhs => rw [this]
                ring
              have e2 : p * r = (p - 1) * r + r := by
                have : p = (p - 1) + 1 := by omega
                conv_lhs => rw [this]
                ring
              omega
            omega
          have hgapz : (((p - 2) * p * r + p * m + r : ℕ) : ℤ) < (((p - 1) * p * r + m : ℕ) : ℤ) := by
            exact_mod_cast hgap
          push_cast at hgapz ⊢
          linarith
        have hdecomp : -((w_pol ^ p) ^ (p - 1) * w_pol) =
            -((w_hi ^ p) ^ (p - 1) * w_hi) + -((w_hi ^ p) ^ (p - 1) * w_lo) +
            -(((w_pol ^ p) ^ (p - 1) - (w_hi ^ p) ^ (p - 1)) * w_pol) := by
          conv_lhs => rw [hw_pol_eq]
          ring
        rw [hdecomp, HahnSeries.coeff_add, HahnSeries.coeff_add, hterm1_zero, herr2_zero,
          zero_add, add_zero]
        exact hterm2_ne
    have hF_coeff_ne : F.coeff (-(target_k : ℤ)) ≠ 0 := by
      have hF_split : F = -((w_pol ^ p) ^ (p - 1) * w_pol) +
          -(((wp p w_pol) ^ (p - 1) - (w_pol ^ p) ^ (p - 1)) * w_pol) +
          (∑ j ∈ Finset.Ico 2 p, HahnSeries.C (wittCarryCoeff p j) * w_pol ^ j * (wp p w_pol) ^ (p - j)) -
          wittS1 p (wp p w_pol) e' := by
        dsimp [F]
        rw [wittS1_comm w_pol (wp p w_pol), wittS1_eq_neg_linear_add_higher]
        ring
      rw [hF_split, HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_add,
        herr1_zero, hhi_sum_zero, hse'_zero, add_zero, add_zero, sub_zero]
      exact hmain_coeff_ne
    exact not_asZero_of_singleton_primitive ht_pos ht_ndvd hF_coeff_ne hF_hi_zero hmain_as

/-- **Theorem W2-2a (Exact Coset Projection of `R_y^(2)` for ALL primes `p`)**:
For EVERY pole `y` of depth `M ≥ 1` and `u₀ ∈ 𝔪`:
`u₀` lifts modulo `𝔪^{M+1}` to an element of `R_y^(2)` **if and only if**
`u₀ * y = ℘_1(w_tilde^p) + r` for some `w_tilde ∈ K p` and `r ∈ 𝔪`! -/
theorem R2_mod_m_iff_wp_Kp {y u₀ : K p} {M : ℕ} (_hM : 1 ≤ M) (hy : y ≠ 0)
    (hord : y.order = -(M : ℤ)) (hu₀ : u₀ ∈ m_ideal p 1) :
    (∃ e ∈ m_ideal p (M + 1), u₀ + e ∈ R2 p y) ↔
      (∃ w_tilde : K p, ∃ r ∈ m_ideal p 1, u₀ * y = wp p (w_tilde ^ p) + r) := by
  have hp : 0 < p := prime_pos (p := p)
  have hp1 : 1 < p := prime_one_lt (p := p)
  constructor
  · rintro ⟨e, he, hmem⟩
    have hey_m : e * y ∈ m_ideal p 1 := by
      change wt 1 ≤ (e * y).orderTop
      have hmul := wt_le_orderTop_mul he (show wt (-(M : ℤ)) ≤ y.orderTop by
        rw [orderTop_eq_wt_order hy, hord])
      have : ((M + 1 : ℕ) : ℤ) + -(M : ℤ) = 1 := by omega
      rwa [this] at hmul
    -- First, `(u₀ + e) * y ∈ ℘_1(K)`, so `u₀ * y = wp p w` for some `w`!
    obtain ⟨w_tot, hw_tot⟩ := (R2_subset_R y hmem).2
    obtain ⟨w_e, hw_e⟩ := asZero_of_mem_m hey_m
    let w : K p := w_tot - w_e
    have hw_eq : wp p w = u₀ * y := by
      dsimp [w, wp]; rw [sub_pow_char]
      have : w_tot ^ p - w_e ^ p - (w_tot - w_e) = wp p w_tot - wp p w_e := by dsimp [wp]; ring
      rw [this, hw_tot, hw_e]; ring
    have hw2_sum : W2Zero p (wp p w + e * y, 0) := by
      rw [hw_eq, ← add_mul]; exact hmem.2
    obtain ⟨w_tilde, r_w, hrO, hr_eq⟩ := wp_root_polar_in_Kp_of_W2Zero hey_m hw2_sum
    refine ⟨w_tilde, wp p r_w, ?_, ?_⟩
    · have hO : wp p r_w ∈ O_sub p := sub_mem_O_sub (pow_p_mem_O_sub hrO) hrO
      rw [mem_m_ideal_iff_coeff_lt_zero]
      intro j hj
      by_cases hj0 : j = 0
      · subst hj0; exact coeff_zero_eq_zero_of_asZero_of_mem_O hO ⟨r_w, rfl⟩
      · exact (mem_O_sub_iff_coeff_neg_zero _).mp hO j (by omega)
    · rw [← hw_eq, hr_eq]; dsimp [wp]; rw [add_pow_char]; ring
  · rintro ⟨w_tilde, r, hr_m, hu₀y⟩
    obtain ⟨w_pol, w_O, hw_eq, hwO, hwpol_pos⟩ := exists_polar_decomp w_tilde
    let r' : K p := wp p (w_O ^ p) + r
    have hr'_m : r' ∈ m_ideal p 1 := by
      have hO : wp p (w_O ^ p) ∈ O_sub p :=
        sub_mem_O_sub (pow_p_mem_O_sub (pow_p_mem_O_sub hwO)) (pow_p_mem_O_sub hwO)
      have h1 : wp p (w_O ^ p) ∈ m_ideal p 1 := by
        rw [mem_m_ideal_iff_coeff_lt_zero]
        intro j hj
        by_cases hj0 : j = 0
        · subst hj0; exact coeff_zero_eq_zero_of_asZero_of_mem_O hO ⟨w_O ^ p, rfl⟩
        · exact (mem_O_sub_iff_coeff_neg_zero _).mp hO j (by omega)
      exact add_mem_m_ideal h1 hr_m
    have hu₀y' : u₀ * y = wp p (w_pol ^ p) + r' := by
      rw [hu₀y, hw_eq]; dsimp [r', wp]; rw [add_pow_char, add_pow_char]; ring
    by_cases hwp0 : w_pol = 0
    · refine ⟨0, zero_mem_m_ideal _, by rw [add_zero]; exact hu₀, ?_⟩
      rw [add_zero, hu₀y', hwp0, zero_pow hp.ne', show wp p (0 : K p) = 0 by simp [wp, zero_pow hp.ne'],
        zero_add]
      exact w2Zero_of_mem_m hr'_m (zero_mem_m_ideal 1)
    · have hwp_neg : w_pol.order < 0 := by
        by_contra hge; exact coeff_order_ne_zero' hwp0 (hwpol_pos w_pol.order (by omega))
      lift (-w_pol.order) to ℕ using (by omega) with k hk_eq
      have hwp_ord : w_pol.order = -(k : ℤ) := by omega
      have hk1 : 1 ≤ k := by omega
      let a₀ : K p := wp p (w_pol ^ p)
      have ha₀_ordTop : a₀.orderTop = wt (-((p ^ 2 * k : ℕ) : ℤ)) := by
        dsimp only [a₀, wp]
        have h1 : ((w_pol ^ p) ^ p).orderTop = wt (-((p ^ 2 * k : ℕ) : ℤ)) := by
          rw [orderTop_pow_of_ne_zero (pow_ne_zero p hwp0) p, order_pow_eq, hwp_ord]
          exact congrArg wt (by push_cast; ring)
        apply orderTop_sub_eq_wt_of_lt h1
        rw [orderTop_pow_of_ne_zero hwp0 p, hwp_ord, wt_le_wt]
        have : p * k + 1 ≤ p ^ 2 * k := by
          have : p + 1 ≤ p ^ 2 := by have : p * p = p ^ 2 := (sq p).symm; nlinarith
          nlinarith
        have h1z : (((p * k + 1 : ℕ) : ℤ)) ≤ ((p ^ 2 * k : ℕ) : ℤ) := by exact_mod_cast this
        push_cast at h1z ⊢
        linarith
      obtain ⟨ha₀_ne, ha₀_ord⟩ := order_eq_of_orderTop_eq_wt ha₀_ordTop
      have hu₀y_ordTop : (u₀ * y).orderTop = wt (-((p ^ 2 * k : ℕ) : ℤ)) := by
        rw [hu₀y']
        exact orderTop_add_eq_wt_of_lt ha₀_ordTop (le_trans (wt_le_wt.mpr (by omega)) hr'_m)
      have hu₀y_ne : u₀ * y ≠ 0 := (order_eq_of_orderTop_eq_wt hu₀y_ordTop).1
      let s₀ : K p := wittS1 p w_pol (wp p w_pol)
      let e₁ : K p := -(r' * y⁻¹)
      let e₂ : K p := -s₀ * (a₀ ^ (p - 1) * y)⁻¹
      let e : K p := e₁ + e₂
      have he₁_m : e₁ ∈ m_ideal p (M + 1) := by
        apply neg_mem_m_ideal
        change wt ((M + 1 : ℕ) : ℤ) ≤ (r' * y⁻¹).orderTop
        have hmul := wt_le_orderTop_mul hr'_m (show wt (M : ℤ) ≤ (y⁻¹).orderTop by
          rw [orderTop_inv_eq hy, hord, neg_neg])
        exact le_trans (wt_le_wt.mpr (by push_cast; omega)) hmul
      have hs₀_ord : wt (-(((p - 1) * p * k + k : ℕ) : ℤ)) ≤ s₀.orderTop := by
        apply wt_le_orderTop_wittS1 (show wt (-(k : ℤ)) ≤ w_pol.orderTop by
          rw [orderTop_eq_wt_order hwp0, hwp_ord])
          (show wt (-((p * k : ℕ) : ℤ)) ≤ (wp p w_pol).orderTop by
            dsimp [wp]
            apply wt_le_orderTop_sub_same
            · rw [orderTop_pow_of_ne_zero hwp0 p, hwp_ord, wt_le_wt]; ring_nf; rfl
            · rw [orderTop_eq_wt_order hwp0, hwp_ord, wt_le_wt]
              have : k ≤ p * k := Nat.le_mul_of_pos_left k hp; omega)
        intro j hj1 hjp
        have h1 : ((p - j : ℕ) : ℤ) = ((p - 1 : ℕ) : ℤ) - ((j : ℤ) - 1) := by omega
        have hdiff : ((j : ℤ) * -(k : ℤ) + ((p - j : ℕ) : ℤ) * -((p * k : ℕ) : ℤ)) -
            -(((p - 1) * p * k + k : ℕ) : ℤ) = ((j : ℤ) - 1) * ((p : ℤ) - 1) * (k : ℤ) := by
          rw [h1]; push_cast; ring
        have hnn : (0 : ℤ) ≤ ((j : ℤ) - 1) * ((p : ℤ) - 1) * (k : ℤ) := by
          have : (0 : ℤ) ≤ (j : ℤ) - 1 := by omega
          have : (0 : ℤ) ≤ (p : ℤ) - 1 := by omega
          have : (0 : ℤ) ≤ (k : ℤ) := by omega
          positivity
        linarith only [hdiff, hnn]
      have ha₀pm1_ne : a₀ ^ (p - 1) ≠ 0 := pow_ne_zero _ ha₀_ne
      have ha₀pm1_ord : (a₀ ^ (p - 1)).order = -(((p - 1) * p ^ 2 * k : ℕ) : ℤ) := by
        rw [order_pow_eq, ha₀_ord]; push_cast; ring
      have hp_margin : (((p - 1) * p * k + k : ℕ) : ℤ) + 1 ≤ (((p - 1) * p ^ 2 * k : ℕ) : ℤ) := by
        have h1 : (p - 1) * p ^ 2 = (p - 1) * p + (p - 1) * (p - 1) * p := by
          zify [(show 1 ≤ p by omega)]; ring
        have h2 : 1 ≤ (p - 1) * (p - 1) := by
          have : 1 ≤ p - 1 := by omega
          nlinarith
        have h3 : 2 ≤ (p - 1) * (p - 1) * p := by nlinarith
        have h4 : (p - 1) * p * k + 2 * k ≤ (p - 1) * p ^ 2 * k := by
          rw [h1]; nlinarith
        have h5 : (p - 1) * p * k + k + 1 ≤ (p - 1) * p ^ 2 * k := by omega
        exact_mod_cast h5
      let ve : ℤ := (((p - 1) * p ^ 2 * k : ℕ) : ℤ) - (((p - 1) * p * k + k : ℕ) : ℤ)
      have he₂y_eq : e₂ * y = -s₀ * (a₀ ^ (p - 1))⁻¹ := by
        dsimp [e₂]; rw [mul_inv, mul_assoc, mul_assoc, inv_mul_cancel₀ hy, mul_one]
      have he₂y_ord : wt ve ≤ (e₂ * y).orderTop := by
        rw [he₂y_eq]
        have hmul := wt_le_orderTop_mul (show wt (-(((p - 1) * p * k + k : ℕ) : ℤ)) ≤ (-s₀).orderTop by
          rwa [orderTop_neg]) (show wt (((p - 1) * p ^ 2 * k : ℕ) : ℤ) ≤ ((a₀ ^ (p - 1))⁻¹).orderTop by
          rw [orderTop_inv_eq ha₀pm1_ne, ha₀pm1_ord, neg_neg])
        exact le_trans (wt_le_wt.mpr (by dsimp [ve]; linarith)) hmul
      have he₂y_m : e₂ * y ∈ m_ideal p 1 :=
        le_trans (wt_le_wt.mpr (by dsimp only [ve]; rw [Nat.cast_one]; linarith only [hp_margin])) he₂y_ord
      have he₂_m : e₂ ∈ m_ideal p (M + 1) := by
        have heq : e₂ = (e₂ * y) * y⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hy, mul_one]
        rw [heq]
        change wt ((M + 1 : ℕ) : ℤ) ≤ ((e₂ * y) * y⁻¹).orderTop
        have hmul := wt_le_orderTop_mul he₂y_m (show wt (M : ℤ) ≤ (y⁻¹).orderTop by
          rw [orderTop_inv_eq hy, hord, neg_neg])
        exact le_trans (wt_le_wt.mpr (by push_cast; omega)) hmul
      have he_m : e ∈ m_ideal p (M + 1) := add_mem_m_ideal he₁_m he₂_m
      refine ⟨e, he_m, add_mem_m_ideal hu₀ (m_ideal_mono (Nat.le_add_left 1 M) he_m), ?_⟩
      have hprod_eq : (u₀ + e) * y = a₀ + e₂ * y := by
        dsimp [e, e₁]
        rw [add_mul, add_mul, hu₀y', neg_mul, mul_assoc, inv_mul_cancel₀ hy, mul_one]
        ring
      rw [hprod_eq, w2Zero_iff_w2Eq_zero]
      have hlin : W2Eq p (a₀ + e₂ * y, 0) (w2Add p (a₀, 0) (0, a₀ ^ (p - 1) * (e₂ * y))) := by
        apply w2_perturb_linearize (A := p ^ 2 * k) (ve := ve)
          (by rw [ha₀_ordTop]) he₂y_m he₂y_ord
        intro j hj2 hjp
        have hstep1 : -((p - 2 : ℕ) : ℤ) * ((p ^ 2 * k : ℕ) : ℤ) + 2 * ve ≤
            ((p - j : ℕ) : ℤ) * -((p ^ 2 * k : ℕ) : ℤ) + (j : ℤ) * ve := by
          have hj_sub : ((p - 2 : ℕ) : ℤ) - ((p - j : ℕ) : ℤ) = (j : ℤ) - 2 := by omega
          have hve_pos : (0 : ℤ) ≤ ve := by dsimp only [ve]; linarith only [hp_margin]
          have hp2k_nn : (0 : ℤ) ≤ ((p ^ 2 * k : ℕ) : ℤ) := by omega
          have h1 : (2 : ℤ) * ve ≤ (j : ℤ) * ve := mul_le_mul_of_nonneg_right (by omega) hve_pos
          have h2 : -((p - 2 : ℕ) : ℤ) * ((p ^ 2 * k : ℕ) : ℤ) ≤ ((p - j : ℕ) : ℤ) * -((p ^ 2 * k : ℕ) : ℤ) := by
            have : ((p - j : ℕ) : ℤ) ≤ ((p - 2 : ℕ) : ℤ) := by omega
            nlinarith only [this, hp2k_nn]
          linarith only [h1, h2]
        have hstep2 : (1 : ℤ) ≤ -((p - 2 : ℕ) : ℤ) * ((p ^ 2 * k : ℕ) : ℤ) + 2 * ve := by
          have hpm1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
          have hpm2 : ((p - 2 : ℕ) : ℤ) = (p : ℤ) - 2 := by omega
          have hid : -((p - 2 : ℕ) : ℤ) * ((p ^ 2 * k : ℕ) : ℤ) + 2 * ve =
              ((p ^ 2 : ℤ) * ((p : ℤ) - 2) + 2 * ((p : ℤ) - 1)) * (k : ℤ) := by
            dsimp [ve]; rw [hpm1, hpm2]; ring
          rw [hid]
          have hpos : (2 : ℤ) ≤ (p ^ 2 : ℤ) * ((p : ℤ) - 2) + 2 * ((p : ℤ) - 1) := by
            have : (0 : ℤ) ≤ (p ^ 2 : ℤ) * ((p : ℤ) - 2) := by
              have : (0 : ℤ) ≤ (p ^ 2 : ℤ) := by positivity
              have : (0 : ℤ) ≤ (p : ℤ) - 2 := by omega
              positivity
            omega
          have hk_z : (1 : ℤ) ≤ (k : ℤ) := by omega
          nlinarith only [hpos, hk_z]
        linarith only [hstep1, hstep2]
      -- Simplify `a₀^{p-1} * (e₂ * y) = -s₀`!
      have hcancel : a₀ ^ (p - 1) * (e₂ * y) = -s₀ := by
        rw [he₂y_eq, mul_comm (-s₀), ← mul_assoc, mul_inv_cancel₀ ha₀pm1_ne, one_mul]
      rw [hcancel] at hlin
      -- Finally, `w2Add p (a₀, 0) (0, -s₀) = (a₀, -s₀) ∈ ℘_2(W_2(K))` since
      -- `a₀ = wp p (w_pol^p)` and `-s₀ + wittS1 p (w_pol^p) a₀ = s₀^p - s₀ = wp p s₀`!
      refine w2Eq_trans hlin ((w2Zero_iff_w2Eq_zero _).mp ?_)
      have hpair : w2Add p (a₀, 0) (0, -s₀) = (a₀, -s₀) := by ext <;> simp [w2Add, wittS1_zero_right]
      rw [hpair, mem_W2Zero_iff]
      refine ⟨w_pol ^ p, s₀, rfl, ?_⟩
      have hsp : wittS1 p (w_pol ^ p) a₀ = s₀ ^ p := by
        dsimp [s₀, a₀, wp]
        rw [← wittS1_pow_p, sub_pow_char]
      rw [hsp]; dsimp [wp]; ring

/-- **Theorem W2-2b (Exact Frobenius-Square Identity on `K^p`, ALL primes `p`)**:
For EVERY `z ∈ K \ 𝒪` of pole depth `m ≥ 1` (`y = z^p` of depth `M = p * m`) and `u₀ ∈ 𝔪`:
`u₀` lifts modulo `𝔪^{p m + 1}` to `R_{z^p}^(2)` **if and only if**
`u₀ ≡ v^p (mod 𝔪^{p m + 1})` for some `v ∈ R_z^(1)`! -/
theorem R2_frob_square_mod_m {z u₀ : K p} {m : ℕ} (hm : 1 ≤ m) (hz : z ≠ 0)
    (hord : z.order = -(m : ℤ)) (hu₀ : u₀ ∈ m_ideal p 1) :
    (∃ e ∈ m_ideal p (p * m + 1), u₀ + e ∈ R2 p (z ^ p)) ↔
      (∃ v ∈ R p z, u₀ - v ^ p ∈ m_ideal p (p * m + 1)) := by
  have hp : 0 < p := prime_pos (p := p)
  have hzp_ne : z ^ p ≠ 0 := pow_ne_zero p hz
  have hzp_ord : (z ^ p).order = -((p * m : ℕ) : ℤ) := by
    rw [order_pow_eq, hord]; push_cast; ring
  have hM1 : 1 ≤ p * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [R2_mod_m_iff_wp_Kp hM1 hzp_ne hzp_ord hu₀]
  constructor
  · rintro ⟨w_tilde, r, hr_m, heq⟩
    -- `u₀ * z^p = (wp p w_tilde)^p + r`, so `(u₀ - (wp p w_tilde * z⁻¹)^p) * z^p = r ∈ 𝔪`!
    -- Wait: let `v := wp p w_tilde * z⁻¹`!
    let v : K p := wp p w_tilde * z⁻¹
    have hvp : v ^ p = wp p (w_tilde ^ p) * (z ^ p)⁻¹ := by
      dsimp [v, wp]
      rw [mul_pow, sub_pow_char, inv_pow]
    have hdiff : u₀ - v ^ p = r * (z ^ p)⁻¹ := by
      rw [hvp]
      have h1 : u₀ = (wp p (w_tilde ^ p) + r) * (z ^ p)⁻¹ := by
        rw [← heq, mul_assoc, mul_inv_cancel₀ hzp_ne, mul_one]
      rw [h1]; ring
    have hdiff_m : u₀ - v ^ p ∈ m_ideal p (p * m + 1) := by
      rw [hdiff]
      change wt ((p * m + 1 : ℕ) : ℤ) ≤ (r * (z ^ p)⁻¹).orderTop
      have hmul := wt_le_orderTop_mul hr_m (show wt ((p * m : ℕ) : ℤ) ≤ ((z ^ p)⁻¹).orderTop by
        rw [orderTop_inv_eq hzp_ne, hzp_ord, neg_neg])
      exact le_trans (wt_le_wt.mpr (by push_cast; omega)) hmul
    have hv_m : v ∈ m_ideal p 1 := by
      -- Since `u₀ ∈ 𝔪` and `u₀ - v^p ∈ 𝔪^{pm+1} ⊆ 𝔪`, we have `v^p ∈ 𝔪`, hence `v ∈ 𝔪`!
      have hvp_m : v ^ p ∈ m_ideal p 1 := by
        have : v ^ p = u₀ - (u₀ - v ^ p) := by ring
        rw [this]; exact sub_mem_m_ideal hu₀ (m_ideal_mono (by omega) hdiff_m)
      by_cases hv0 : v = 0
      · rw [hv0]; exact zero_mem_m_ideal 1
      · change wt 1 ≤ v.orderTop
        change wt 1 ≤ (v ^ p).orderTop at hvp_m
        rw [orderTop_pow_of_ne_zero hv0 p, wt_le_wt] at hvp_m
        rw [orderTop_eq_wt_order hv0, wt_le_wt]
        nlinarith
    have hv_R : v ∈ R p z := by
      refine ⟨hv_m, w_tilde, ?_⟩
      dsimp [v]; rw [mul_assoc, inv_mul_cancel₀ hz, mul_one]
    exact ⟨v, hv_R, hdiff_m⟩
  · rintro ⟨v, hvR, hdiff_m⟩
    obtain ⟨w_tilde, hw⟩ := hvR.2
    refine ⟨w_tilde, (u₀ - v ^ p) * z ^ p, ?_, ?_⟩
    · change wt 1 ≤ ((u₀ - v ^ p) * z ^ p).orderTop
      have hmul := wt_le_orderTop_mul hdiff_m (show wt (-((p * m : ℕ) : ℤ)) ≤ (z ^ p).orderTop by
        rw [orderTop_eq_wt_order hzp_ne, hzp_ord])
      have : ((p * m + 1 : ℕ) : ℤ) + -((p * m : ℕ) : ℤ) = 1 := by omega
      rwa [this] at hmul
    · have hvpzp : v ^ p * z ^ p = wp p (w_tilde ^ p) := by
        rw [← mul_pow, ← hw]; dsimp [wp]; rw [sub_pow_char]
      rw [← hvpzp]; ring

/-- **Theorem W2-2c (Universal `K^{p^2}` Projected Kernel-Sum Collapse)**:
For EVERY `y = y₁^{p^2}` and `z = z₁^{p^2}` in `K^{p^2} \ 𝒪` with strictly increasing pole depths
`1 ≤ m₁ < n₁` (`M = p^2 * m₁`), the sum `R_y^(2) + R_z^(2)` modulo `𝔪^{M+1}` collapses universally
to `((𝔪 ∩ 𝒪^p) + 𝔪^{N(p m₁)})^p (mod 𝔪^{M+1})` — completely independent of `z` and of all digits of `y`! -/
theorem R2_add_R2_mod_m_eq_Kp2 {y₁ z₁ u₀ : K p} {m₁ n₁ : ℕ} (hm : 1 ≤ m₁) (hmn : m₁ < n₁)
    (hy₁ : y₁ ≠ 0) (hz₁ : z₁ ≠ 0) (hy_ord : y₁.order = -(m₁ : ℤ)) (hz_ord : z₁.order = -(n₁ : ℤ))
    (_hu₀ : u₀ ∈ m_ideal p 1) :
    (∃ u₁ ∈ R2 p (y₁ ^ (p ^ 2)), ∃ u₂ ∈ R2 p (z₁ ^ (p ^ 2)),
      u₀ - (u₁ + u₂) ∈ m_ideal p (p ^ 2 * m₁ + 1)) ↔
      (∃ v ∈ KpTarget p (sumCutoff p (p * m₁)), u₀ - v ^ p ∈ m_ideal p (p ^ 2 * m₁ + 1)) := by
  have hp : 0 < p := prime_pos (p := p)
  have hp2 : p * p = p ^ 2 := (sq p).symm
  let y_h : K p := y₁ ^ p
  let z_h : K p := z₁ ^ p
  have hyh_ne : y_h ≠ 0 := pow_ne_zero p hy₁
  have hzh_ne : z_h ≠ 0 := pow_ne_zero p hz₁
  have hyh_ord : y_h.order = -((p * m₁ : ℕ) : ℤ) := by
    dsimp [y_h]; rw [order_pow_eq, hy_ord]; ring
  have hzh_ord : z_h.order = -((p * n₁ : ℕ) : ℤ) := by
    dsimp [z_h]; rw [order_pow_eq, hz_ord]; ring
  have hy_eq : y₁ ^ (p ^ 2) = y_h ^ p := by dsimp [y_h]; rw [← pow_mul, hp2]
  have hz_eq : z₁ ^ (p ^ 2) = z_h ^ p := by dsimp [z_h]; rw [← pow_mul, hp2]
  have hpm1 : 1 ≤ p * m₁ := Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos hp (by omega)).ne'
  have hpn1 : 1 ≤ p * n₁ := Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos hp (by omega)).ne'
  have hp2m : p * (p * m₁) = p ^ 2 * m₁ := by rw [← mul_assoc, hp2]
  have hp2n : p * (p * n₁) = p ^ 2 * n₁ := by rw [← mul_assoc, hp2]
  have hmn_le : p ^ 2 * m₁ + 1 ≤ p ^ 2 * n₁ + 1 := by
    have : p ^ 2 * m₁ ≤ p ^ 2 * n₁ := Nat.mul_le_mul_left (p ^ 2) (le_of_lt hmn)
    omega
  rw [hy_eq, hz_eq]
  constructor
  · rintro ⟨u₁, hu₁, u₂, hu₂, hdiff⟩
    have hv1 : ∃ v₁ ∈ R p y_h, u₁ - v₁ ^ p ∈ m_ideal p (p ^ 2 * m₁ + 1) := by
      have := (R2_frob_square_mod_m hpm1 hyh_ne hyh_ord hu₁.1).mp ⟨0, zero_mem_m_ideal _, by simpa using hu₁⟩
      rwa [hp2m] at this
    have hv2 : ∃ v₂ ∈ R p z_h, u₂ - v₂ ^ p ∈ m_ideal p (p ^ 2 * n₁ + 1) := by
      have := (R2_frob_square_mod_m hpn1 hzh_ne hzh_ord hu₂.1).mp ⟨0, zero_mem_m_ideal _, by simpa using hu₂⟩
      rwa [hp2n] at this
    rcases hv1 with ⟨v₁, hv₁R, hv₁d⟩
    rcases hv2 with ⟨v₂, hv₂R, hv₂d⟩
    have hv_mem : v₁ + v₂ ∈ KpTarget p (sumCutoff p (p * m₁)) := by
      have hset := R_add_R_eq_KpTarget hm hmn hy₁ hz₁ hy_ord hz_ord
      rw [← hset]
      exact ⟨v₁, hv₁R, v₂, hv₂R, rfl⟩
    refine ⟨v₁ + v₂, hv_mem, ?_⟩
    have hsum : u₀ - (v₁ + v₂) ^ p = (u₀ - (u₁ + u₂)) + (u₁ - v₁ ^ p) + (u₂ - v₂ ^ p) := by
      rw [add_pow_char]; ring
    rw [hsum]
    exact add_mem_m_ideal (add_mem_m_ideal hdiff hv₁d) (m_ideal_mono hmn_le hv₂d)
  · rintro ⟨v, hv_mem, hdiff⟩
    have hset := R_add_R_eq_KpTarget hm hmn hy₁ hz₁ hy_ord hz_ord
    rw [← hset] at hv_mem
    rcases hv_mem with ⟨v₁, hv₁R, v₂, hv₂R, rfl⟩
    have hv₁p_m : v₁ ^ p ∈ m_ideal p 1 := m_ideal_mono (by omega) (pow_p_mem_m_ideal hv₁R.1)
    have hv₂p_m : v₂ ^ p ∈ m_ideal p 1 := m_ideal_mono (by omega) (pow_p_mem_m_ideal hv₂R.1)
    obtain ⟨e₁, he₁, hu₁⟩ := (R2_frob_square_mod_m hpm1 hyh_ne hyh_ord hv₁p_m).mpr
      ⟨v₁, hv₁R, by rw [sub_self]; exact zero_mem_m_ideal _⟩
    obtain ⟨e₂, he₂, hu₂⟩ := (R2_frob_square_mod_m hpn1 hzh_ne hzh_ord hv₂p_m).mpr
      ⟨v₂, hv₂R, by rw [sub_self]; exact zero_mem_m_ideal _⟩
    rw [hp2m] at he₁
    rw [hp2n] at he₂
    refine ⟨v₁ ^ p + e₁, hu₁, v₂ ^ p + e₂, hu₂, ?_⟩
    have hsum : u₀ - (v₁ ^ p + e₁ + (v₂ ^ p + e₂)) = (u₀ - (v₁ + v₂) ^ p) - e₁ - e₂ := by
      rw [add_pow_char]; ring
    rw [hsum]
    exact sub_mem_m_ideal (sub_mem_m_ideal hdiff he₁) (m_ideal_mono hmn_le he₂)

/-- **Theorem W2-2d (Exact Annihilator-Ideal Classification for `Stab(R_y^(2))`, ALL primes `p`)**:
For EVERY pole `y` of depth `M ≥ 1`:
`h ∈ Stab(R_y^(2)) ∩ 𝔪 ↔ h ∈ 𝔪^{p^2 ⌊(M-1)/p^2⌋ + 1}`! -/
theorem Stab_R2_inter_m_eq {y h : K p} {M : ℕ} (hM : 1 ≤ M) (hy : y ≠ 0)
    (hord : y.order = -(M : ℤ)) :
    (h ∈ Stab p (R2 p y) ∧ h ∈ m_ideal p 1) ↔
      h ∈ m_ideal p (p ^ 2 * ((M - 1) / p ^ 2) + 1) := by
  have hp : 0 < p := prime_pos (p := p)
  have hp2_pos : 0 < p ^ 2 := by positivity
  constructor
  · rintro ⟨hh_stab, hh_m⟩
    -- Reduce to monomial `t^{-M}` via `Stab_R2_eq_of_same_depth`!
    let y₀ : K p := HahnSeries.single (-(M : ℤ)) 1
    have hy₀_ne : y₀ ≠ 0 := by simp [y₀]
    have hy₀_ord : y₀.order = -(M : ℤ) := order_single one_ne_zero
    have hh_stab₀ : h ∈ Stab p (R2 p y₀) := by
      rwa [Stab_R2_eq_of_same_depth hy hy₀_ne (by rw [hord, hy₀_ord])] at hh_stab
    by_contra hnot
    have hh_ne : h ≠ 0 := by rintro rfl; exact hnot (zero_mem_m_ideal _)
    have hj_ge1 : 1 ≤ h.order := by
      change wt 1 ≤ h.orderTop at hh_m
      rw [orderTop_eq_wt_order hh_ne, wt_le_wt] at hh_m; exact hh_m
    have hj_lt : h.order < ((p ^ 2 * ((M - 1) / p ^ 2) + 1 : ℕ) : ℤ) := by
      by_contra hge
      apply hnot
      change wt ((p ^ 2 * ((M - 1) / p ^ 2) + 1 : ℕ) : ℤ) ≤ h.orderTop
      rw [orderTop_eq_wt_order hh_ne, wt_le_wt]; omega
    lift h.order to ℕ using (by omega : 0 ≤ h.order) with j hj_eq
    have hj1 : 1 ≤ j := by omega
    have hj_le : j ≤ p ^ 2 * ((M - 1) / p ^ 2) := by omega
    have hp2q_lt : p ^ 2 * ((M - 1) / p ^ 2) < M :=
      lt_of_le_of_lt (Nat.mul_div_le (M - 1) (p ^ 2)) (by omega)
    -- Construct witness `u ∈ R2 p y₀` lifting `u₀ = t^{M - p^2 k} - t^{M - p k}`!
    have mk_u : ∀ k : ℕ, 1 ≤ k → k ≤ (M - 1) / p ^ 2 →
        ∃ u : K p, u ∈ R2 p y₀ ∧ u.order = ((M - p ^ 2 * k : ℕ) : ℤ) := by
      intro k hk1 hkq
      have hp2k_lt : p ^ 2 * k < M := lt_of_le_of_lt (Nat.mul_le_mul_left (p ^ 2) hkq) hp2q_lt
      have hpk_lt : p * k < p ^ 2 * k := by
        have : p < p ^ 2 := by have := prime_one_lt (p := p); nlinarith
        exact Nat.mul_lt_mul_of_pos_right this (by omega)
      let u₀ : K p := HahnSeries.single ((M - p ^ 2 * k : ℕ) : ℤ) 1 -
                      HahnSeries.single ((M - p * k : ℕ) : ℤ) 1
      have hu₀_m : u₀ ∈ m_ideal p 1 :=
        sub_mem_m_ideal (single_mem_m_ideal (by omega)) (single_mem_m_ideal (by omega))
      have hu₀y : u₀ * y₀ = wp p ((HahnSeries.single (-(k : ℤ)) 1) ^ p) + 0 := by
        dsimp [u₀, y₀, wp]
        rw [add_zero, sub_mul, HahnSeries.single_mul_single, HahnSeries.single_mul_single,
          HahnSeries.single_pow, HahnSeries.single_pow, one_pow, one_pow, one_mul,
          nsmul_eq_mul, nsmul_eq_mul]
        have e1 : ((M - p ^ 2 * k : ℕ) : ℤ) + -(M : ℤ) = (p : ℤ) * ((p : ℤ) * -(k : ℤ)) := by
          have : ((M - p ^ 2 * k : ℕ) : ℤ) = (M : ℤ) - ((p ^ 2 * k : ℕ) : ℤ) := by omega
          rw [this]; push_cast; ring
        have e2 : ((M - p * k : ℕ) : ℤ) + -(M : ℤ) = (p : ℤ) * -(k : ℤ) := by
          have : ((M - p * k : ℕ) : ℤ) = (M : ℤ) - ((p * k : ℕ) : ℤ) := by omega
          rw [this]; push_cast; ring
        rw [e1, e2]
      obtain ⟨e, he, huR⟩ := (R2_mod_m_iff_wp_Kp hM hy₀_ne hy₀_ord hu₀_m).mpr
        ⟨HahnSeries.single (-(k : ℤ)) 1, 0, zero_mem_m_ideal 1, hu₀y⟩
      have hu₀_ordTop : u₀.orderTop = wt ((M - p ^ 2 * k : ℕ) : ℤ) := by
        dsimp [u₀]
        apply orderTop_sub_eq_wt_of_lt (orderTop_single_wt one_ne_zero)
        rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega
      have hu_ordTop : (u₀ + e).orderTop = wt ((M - p ^ 2 * k : ℕ) : ℤ) := by
        apply orderTop_add_eq_wt_of_lt hu₀_ordTop
        exact le_trans (wt_le_wt.mpr (by omega)) he
      exact ⟨u₀ + e, huR, (order_eq_of_orderTop_eq_wt hu_ordTop).2⟩
    by_cases hdvd : p ^ 2 ∣ j
    · -- Case 1: `p^2 ∣ j`, take `k = j / p^2`: `h * u * y₀` has order `0`, impossible in `R p y₀`!
      let k : ℕ := j / p ^ 2
      have hjk : p ^ 2 * k = j := Nat.mul_div_cancel' hdvd
      have hk1 : 1 ≤ k := by
        have : k ≠ 0 := by intro h0; rw [h0, mul_zero] at hjk; omega
        exact Nat.one_le_iff_ne_zero.mpr this
      have hkq : k ≤ (M - 1) / p ^ 2 :=
        Nat.le_of_mul_le_mul_left (by rw [hjk]; exact hj_le) hp2_pos
      obtain ⟨u, huR, hu_ord⟩ := mk_u k hk1 hkq
      have hhuR : h * u ∈ R2 p y₀ := hh_stab₀.2 u huR
      have hu_ne : u ≠ 0 := by
        rintro rfl
        have : (M - p ^ 2 * k : ℕ) = 0 := by simpa [HahnSeries.order_zero] using hu_ord.symm
        omega
      have hprod_ne : h * u * y₀ ≠ 0 := mul_ne_zero (mul_ne_zero hh_ne hu_ne) hy₀_ne
      have hprod_ord : (h * u * y₀).order = 0 := by
        rw [order_mul (mul_ne_zero hh_ne hu_ne) hy₀_ne, order_mul hh_ne hu_ne, ← hj_eq, hu_ord, hy₀_ord]
        have : p ^ 2 * k < M := lt_of_le_of_lt (Nat.mul_le_mul_left (p ^ 2) hkq) hp2q_lt
        omega
      have hprodO : h * u * y₀ ∈ O_sub p := by
        change wt 0 ≤ (h * u * y₀).orderTop
        rw [orderTop_eq_wt_order hprod_ne, hprod_ord]
      have hc0 := coeff_zero_eq_zero_of_asZero_of_mem_O hprodO (R2_subset_R y₀ hhuR).2
      rw [← hprod_ord] at hc0
      exact coeff_order_ne_zero' hprod_ne hc0
    · -- Case 2: `p^2 ∤ j`, take `k = j / p^2 + 1`: `h * u * y₀` has negative order `j - p^2 k`, not div by `p^2`!
      let k : ℕ := j / p ^ 2 + 1
      have hk1 : 1 ≤ k := Nat.succ_pos _
      have hdiv := Nat.div_add_mod j (p ^ 2)
      have hrem_pos : 0 < j % p ^ 2 := Nat.pos_of_ne_zero (fun h0 => hdvd (Nat.dvd_of_mod_eq_zero h0))
      have hrem_lt : j % p ^ 2 < p ^ 2 := Nat.mod_lt j hp2_pos
      have hj_div_lt : j / p ^ 2 < (M - 1) / p ^ 2 :=
        Nat.lt_of_mul_lt_mul_left (by omega : p ^ 2 * (j / p ^ 2) < p ^ 2 * ((M - 1) / p ^ 2))
      have hkq : k ≤ (M - 1) / p ^ 2 := Nat.succ_le_of_lt hj_div_lt
      obtain ⟨u, huR, hu_ord⟩ := mk_u k hk1 hkq
      have hhuR : h * u ∈ R2 p y₀ := hh_stab₀.2 u huR
      have hu_ne : u ≠ 0 := by
        have hp2k_lt : p ^ 2 * k < M := lt_of_le_of_lt (Nat.mul_le_mul_left (p ^ 2) hkq) hp2q_lt
        rintro rfl
        have : (M - p ^ 2 * k : ℕ) = 0 := by simpa [HahnSeries.order_zero] using hu_ord.symm
        omega
      have hprod_ne : h * u * y₀ ≠ 0 := mul_ne_zero (mul_ne_zero hh_ne hu_ne) hy₀_ne
      have hp2k_lt : p ^ 2 * k < M := lt_of_le_of_lt (Nat.mul_le_mul_left (p ^ 2) hkq) hp2q_lt
      have hprod_ord : (h * u * y₀).order = (j : ℤ) - ((p ^ 2 * k : ℕ) : ℤ) := by
        rw [order_mul (mul_ne_zero hh_ne hu_ne) hy₀_ne, order_mul hh_ne hu_ne, ← hj_eq, hu_ord, hy₀_ord]
        omega
      have hneg : (h * u * y₀).order < 0 := by
        rw [hprod_ord]
        have : j < p ^ 2 * k := by dsimp [k]; nlinarith
        omega
      have hndvd_ord : ¬ ((p ^ 2 : ℤ) ∣ (h * u * y₀).order) := by
        rw [hprod_ord]
        intro hd
        have hp2k_dvd : (p ^ 2 : ℤ) ∣ ((p ^ 2 * k : ℕ) : ℤ) := by push_cast; exact dvd_mul_right _ _
        have hj_dvd : (p ^ 2 : ℤ) ∣ (j : ℤ) := by
          have : (j : ℤ) = ((j : ℤ) - ((p ^ 2 * k : ℕ) : ℤ)) + ((p ^ 2 * k : ℕ) : ℤ) := by ring
          rw [this]; exact dvd_add hd hp2k_dvd
        exact hdvd (Int.ofNat_dvd.mp (by exact_mod_cast hj_dvd))
      exact not_W2Zero_of_order_neg_not_dvd_sq hprod_ne hneg hndvd_ord hhuR.2
  · intro hh
    exact ⟨m_pow_subset_Stab_R2 hM hy hord hh, m_ideal_mono (by omega) hh⟩

end ExactW2Structure

/-! ## Section 5: Frobenius Pullback `F⁻¹(R_y^(2))` and Two-Variable `W_2` Projection Collapse -/

section PullbackAndTwoVar

variable {p : ℕ} [Fact p.Prime]

/-- **Theorem W2-3a (Frobenius pullback on `K^p`)**: `F⁻¹(R_{z^p}^(2)) = R_z^(2)`. -/
theorem frobPullbackR2_pow_p (z : K p) : FrobPullbackR2 p (z ^ p) = R2 p z := by
  ext u
  change (u ∈ m_ideal p 1 ∧ W2Zero p (u ^ p * z ^ p, 0)) ↔ (u ∈ m_ideal p 1 ∧ W2Zero p (u * z, 0))
  have hpow : (u ^ p * z ^ p, (0 : K p)) = w2Frob p (u * z, 0) := by
    dsimp [w2Frob]; rw [mul_pow, zero_pow (prime_ne_zero (p := p))]
  rw [hpow, w2Zero_iff_w2Eq_zero, w2Zero_iff_w2Eq_zero]
  constructor
  · intro ⟨h1, h2⟩; exact ⟨h1, w2Eq_trans (w2Eq_symm (w2Eq_frob _)) h2⟩
  · intro ⟨h1, h2⟩; exact ⟨h1, w2Eq_trans (w2Eq_frob _) h2⟩

/-- **Theorem W2-3b (Frobenius pullback collapse for `p ∤ M`)**:
if `y ≠ 0` has pole depth `M` with `p ∤ M`, then `F⁻¹(R_y^(2)) = 𝔪^{⌊M/p⌋ + 1}`. -/
theorem frobPullbackR2_of_not_dvd {y : K p} {M : ℕ} (hy : y ≠ 0) (hord : y.order = -(M : ℤ))
    (hndvd : ¬ (p ∣ M)) : FrobPullbackR2 p y = m_ideal p (M / p + 1) := by
  ext u
  constructor
  · rintro ⟨hu1, hu2⟩
    have hu_pb1 : u ∈ FrobPullbackR p y := by
      refine ⟨hu1, ?_⟩
      obtain ⟨w, _, hw, _⟩ := (mem_W2Zero_iff (u ^ p * y) 0).mp hu2
      exact ⟨w, hw⟩
    rwa [frobPullbackR_of_not_dvd hy hord hndvd] at hu_pb1
  · intro hu
    have hp : 0 < p := prime_pos (p := p)
    have hdiv := Nat.div_add_mod M p
    have hrem_lt : M % p < p := Nat.mod_lt M hp
    refine ⟨m_ideal_mono (Nat.le_add_left 1 (M / p)) hu, ?_⟩
    apply w2Zero_of_mem_m _ (zero_mem_m_ideal 1)
    change wt 1 ≤ (u ^ p * y).orderTop
    have hpow := wt_le_orderTop_pow p hu
    have hmul := wt_le_orderTop_mul hpow (show wt (-(M : ℤ)) ≤ y.orderTop by
      rw [orderTop_eq_wt_order hy, hord])
    have hge : (1 : ℤ) ≤ (p : ℤ) * ((M / p + 1 : ℕ) : ℤ) + -(M : ℤ) := by
      have : M < p * (M / p + 1) := by nlinarith
      omega
    exact le_trans (wt_le_wt.mpr hge) hmul

/-- **Diagonal `W_2` Collapse at `p = 2`**:
`{u ∈ 𝔪 | (u y, u^2 y^2) ∈ ℘_2(W_2)} = R_y^(2)` identically for ALL `y ∈ K 2`! -/
theorem Q2_eq_R2_p2 (y : K 2) :
    { u : K 2 | u ∈ m_ideal 2 1 ∧ W2Zero 2 (u * y, u ^ 2 * y ^ 2) } = R2 2 y := by
  ext u
  change (u ∈ m_ideal 2 1 ∧ W2Zero 2 (u * y, u ^ 2 * y ^ 2)) ↔
    (u ∈ m_ideal 2 1 ∧ W2Zero 2 (u * y, 0))
  have hiff : W2Zero 2 (u * y, u ^ 2 * y ^ 2) ↔ W2Zero 2 (u * y, 0) := by
    rw [mem_W2Zero_p2_iff, mem_W2Zero_p2_iff]
    constructor
    · rintro ⟨w, v, hw, hv⟩
      -- Note `u^2 * y^2 = (u * y)^2 = (w^2 + w)^2 = w^4 + w^2 = (w^2)^2 + w^2`, so `(v + w^2)^2 + (v + w^2) = w * (u * y)`!
      refine ⟨w, v + w ^ 2, hw, ?_⟩
      have h2z : (2 : K 2) = 0 := CharP.cast_eq_zero (K 2) 2
      have huy2 : u ^ 2 * y ^ 2 = (w ^ 2) ^ 2 + w ^ 2 := by
        rw [← mul_pow, ← hw, add_pow_char]
      rw [add_pow_char]
      linear_combination hv + huy2 + (w ^ 4 + w ^ 2) * h2z
    · rintro ⟨w, v, hw, hv⟩
      refine ⟨w, v + w ^ 2, hw, ?_⟩
      have h2z : (2 : K 2) = 0 := CharP.cast_eq_zero (K 2) 2
      have huy2 : u ^ 2 * y ^ 2 = (w ^ 2) ^ 2 + w ^ 2 := by
        rw [← mul_pow, ← hw, add_pow_char]
      rw [add_pow_char]
      linear_combination hv - huy2
  exact and_congr_right (fun _ => hiff)

/-- **Two-variable `W_2` unit-scaling law**:
`(u, v) ∈ K_{a y}^(2) ↔ (a u, a^p v) ∈ K_y^(2)` for all `a ∈ 𝒪^×`! -/
theorem K2_unit_mul {a y u v : K p} (ha : a ∈ O_units p) :
    (u, v) ∈ K2 p (a * y) ↔ (a * u, a ^ p * v) ∈ K2 p y := by
  change (u ∈ m_ideal p 1 ∧ v ∈ m_ideal p 1 ∧ W2Zero p (u * (a * y), v * (a * y) ^ p)) ↔
    (a * u ∈ m_ideal p 1 ∧ a ^ p * v ∈ m_ideal p 1 ∧ W2Zero p (a * u * y, a ^ p * v * y ^ p))
  rw [mul_O_units_mem_m_ideal_iff ha, mul_O_units_mem_m_ideal_iff (pow_mem_O_units ha p),
    mul_pow, show u * (a * y) = a * u * y by ring, show v * (a ^ p * y ^ p) = a ^ p * v * y ^ p by ring]

/-- **Theorem W2-3c (Exact First-Projection Collapse of Two-Variable `W_2` Kernel)**:
For EVERY pole `y ∈ K \ 𝒪`, the first projection of `K_y^(2) = {(u, v) ∈ 𝔪^2 | (u y, v y^p) ∈ ℘_2}`
collapses identically to the length-1 kernel `R_y^(1)`! -/
theorem K2_fst_proj_eq_R1 {y : K p} {M : ℕ} (hM : 1 ≤ M) (hy : y ≠ 0) (hord : y.order = -(M : ℤ)) :
    { u : K p | ∃ v : K p, (u, v) ∈ K2 p y } = R p y := by
  have hp : 0 < p := prime_pos (p := p)
  have hp1 : 1 < p := prime_one_lt (p := p)
  ext u
  constructor
  · rintro ⟨v, hu_m, _, hw2⟩
    obtain ⟨w, _, hw, _⟩ := (mem_W2Zero_iff (u * y) (v * y ^ p)).mp hw2
    exact ⟨hu_m, w, hw⟩
  · rintro ⟨hu_m, w, hw⟩
    let S : ℕ := M - 1
    let Q : ℕ := S / p
    have huy_ord : wt (-(S : ℤ)) ≤ (u * y).orderTop := by
      have hmul := wt_le_orderTop_mul hu_m (show wt (-(M : ℤ)) ≤ y.orderTop by
        rw [orderTop_eq_wt_order hy, hord])
      exact le_trans (wt_le_wt.mpr (by dsimp [S]; omega)) hmul
    have hw_ord : wt (-(Q : ℤ)) ≤ w.orderTop :=
      orderTop_wp_root_bound hw huy_ord
    have hs_ord : wt (-(((p - 1) * S + Q : ℕ) : ℤ)) ≤ (wittS1 p w (u * y)).orderTop := by
      apply wt_le_orderTop_wittS1 hw_ord huy_ord
      intro k hk1 hkp
      have hdiv_le : Q ≤ S := Nat.div_le_self S p
      have hstep : ((k : ℤ) - 1) * -(S : ℤ) ≤ ((k : ℤ) - 1) * -(Q : ℤ) :=
        mul_le_mul_of_nonneg_left (by omega) (by omega)
      have hpm1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
      have hcast : -(((p - 1) * S + Q : ℕ) : ℤ) = -(((p - 1 : ℕ) : ℤ) * (S : ℤ) + (Q : ℤ)) := by
        push_cast; ring
      rw [hcast, hpm1]
      have hlin : (k : ℤ) * -(Q : ℤ) + ((p - k : ℕ) : ℤ) * -(S : ℤ) -
          (-(((p : ℤ) - 1) * (S : ℤ) + (Q : ℤ))) =
          ((k : ℤ) - 1) * (-(Q : ℤ) - -(S : ℤ)) := by
        have : ((p - k : ℕ) : ℤ) = (p : ℤ) - (k : ℤ) := by omega
        rw [this]; ring
      linarith only [hstep, hlin]
    have hyp_ne : y ^ p ≠ 0 := pow_ne_zero p hy
    have hyp_ord : (y ^ p).order = -((p * M : ℕ) : ℤ) := by
      rw [order_pow_eq, hord]; push_cast; ring
    let v : K p := -(wittS1 p w (u * y)) * (y ^ p)⁻¹
    have hv_m : v ∈ m_ideal p 1 := by
      dsimp only [v]
      change wt 1 ≤ (-(wittS1 p w (u * y)) * (y ^ p)⁻¹).orderTop
      have hmul := wt_le_orderTop_mul (by rwa [orderTop_neg]) (show wt ((p * M : ℕ) : ℤ) ≤ ((y ^ p)⁻¹).orderTop by
        rw [orderTop_inv_eq hyp_ne, hyp_ord, neg_neg])
      refine le_trans (wt_le_wt.mpr ?_) hmul
      have hdiv_le : Q ≤ S := Nat.div_le_self S p
      have h1 : (p - 1) * S + Q + 1 ≤ p * M := by
        have e1 : (p - 1) * S + S = p * S := by
          have : p = (p - 1) + 1 := by omega
          conv_rhs => rw [this]
          ring
        have e2 : p * S + p = p * M := by
          have : M = S + 1 := by dsimp [S]; omega
          conv_rhs => rw [this]
          ring
        omega
      push_cast at h1 ⊢; omega
    refine ⟨v, hu_m, hv_m, ?_⟩
    rw [mem_W2Zero_iff]
    refine ⟨w, 0, hw, ?_⟩
    have hvy : v * y ^ p = -wittS1 p w (u * y) := by
      dsimp [v]; rw [mul_assoc, inv_mul_cancel₀ hyp_ne, mul_one]
    rw [hvy, neg_add_cancel]; simp [wp, zero_pow (prime_ne_zero (p := p))]

end PullbackAndTwoVar

/-! ## Section 6: `W_2` Frobenius–Moore Perturbation Cancellation and `K^{p^8}` Outer Commitment -/

section W2OuterCommitment

variable {p : ℕ} [Fact p.Prime]

private lemma cramer2_w2_solve1 {a b c d r₀ r₁ det : K p}
    (hdet : det = a * d - b * c) (hdet_ne : det ≠ 0) :
    a * ((d * r₀ - b * r₁) * det⁻¹) + b * ((a * r₁ - c * r₀) * det⁻¹) = r₀ := by
  have hnum : a * (d * r₀ - b * r₁) + b * (a * r₁ - c * r₀) = det * r₀ := by
    rw [hdet]; ring
  calc a * ((d * r₀ - b * r₁) * det⁻¹) + b * ((a * r₁ - c * r₀) * det⁻¹)
      = (a * (d * r₀ - b * r₁) + b * (a * r₁ - c * r₀)) * det⁻¹ := by ring
    _ = det * r₀ * det⁻¹ := by rw [hnum]
    _ = r₀ := by rw [mul_comm det r₀, mul_assoc, mul_inv_cancel₀ hdet_ne, mul_one]

private lemma cramer2_w2_solve2 {a b c d r₀ r₁ det : K p}
    (hdet : det = a * d - b * c) (hdet_ne : det ≠ 0) :
    c * ((d * r₀ - b * r₁) * det⁻¹) + d * ((a * r₁ - c * r₀) * det⁻¹) = r₁ := by
  have hnum : c * (d * r₀ - b * r₁) + d * (a * r₁ - c * r₀) = det * r₁ := by
    rw [hdet]; ring
  calc c * ((d * r₀ - b * r₁) * det⁻¹) + d * ((a * r₁ - c * r₀) * det⁻¹)
      = (c * (d * r₀ - b * r₁) + d * (a * r₁ - c * r₀)) * det⁻¹ := by ring
    _ = det * r₁ * det⁻¹ := by rw [hnum]
    _ = r₁ := by rw [mul_comm det r₁, mul_assoc, mul_inv_cancel₀ hdet_ne, mul_one]

private lemma w2Add_V_cancel (x : W2 p) (δ : K p) :
    w2Add p (w2Add p x (0, δ)) (0, -δ) = x := by
  rw [w2Add_assoc]
  have h0 : w2Add p (0, δ) (0, -δ) = (0, 0) := by
    apply Prod.ext <;> simp [w2Add, wittS1_zero_left]
  rw [h0, w2Add_zero]

omit [Fact p.Prime] in
private lemma exists_pole_bound (a : K p) : ∃ B : ℕ, wt (-(B : ℤ)) ≤ a.orderTop := by
  by_cases ha : a = 0
  · exact ⟨0, by rw [ha, orderTop_zero]; exact le_top⟩
  · refine ⟨(-a.order).toNat, ?_⟩
    rw [orderTop_eq_wt_order ha, wt_le_wt]; omega

omit [Fact p.Prime] in
private lemma exists_pole_bound4 (a b c d : K p) :
    ∃ B : ℕ, wt (-(B : ℤ)) ≤ a.orderTop ∧ wt (-(B : ℤ)) ≤ b.orderTop ∧
      wt (-(B : ℤ)) ≤ c.orderTop ∧ wt (-(B : ℤ)) ≤ d.orderTop := by
  obtain ⟨B₁, h₁⟩ := exists_pole_bound a
  obtain ⟨B₂, h₂⟩ := exists_pole_bound b
  obtain ⟨B₃, h₃⟩ := exists_pole_bound c
  obtain ⟨B₄, h₄⟩ := exists_pole_bound d
  let B := max (max B₁ B₂) (max B₃ B₄)
  exact ⟨B,
    le_trans (wt_le_wt.mpr (by dsimp [B]; omega)) h₁,
    le_trans (wt_le_wt.mpr (by dsimp [B]; omega)) h₂,
    le_trans (wt_le_wt.mpr (by dsimp [B]; omega)) h₃,
    le_trans (wt_le_wt.mpr (by dsimp [B]; omega)) h₄⟩

private lemma prime_p_mul_pred_add_one_le_sq {q : ℕ} (hq2 : 2 ≤ q) :
    q * (q - 1) + 1 ≤ q ^ 2 := by
  zify [(show 1 ≤ q by omega)]; nlinarith

private lemma prime_w2_coeff_margin1 {q : ℕ} (hq2 : 2 ≤ q) :
    q * (q - 1) + 1 + 1 ≤ (q - 1) * q ^ 2 := by
  zify [(show 1 ≤ q by omega)]
  have h1 : (q : ℤ) ^ 3 - 2 * (q : ℤ) ^ 2 + (q : ℤ) - 2 =
      ((q : ℤ) - 2) * ((q : ℤ) ^ 2 + 1) := by ring
  nlinarith

private lemma prime_w2_coeff_margin2 {q : ℕ} (hq3 : 3 ≤ q) :
    2 * (q * (q - 1) + 1) + q ^ 2 ≤ q ^ 3 := by
  zify [(show 1 ≤ q by omega)]
  have h1 : (q : ℤ) ^ 3 - 3 * (q : ℤ) ^ 2 + 2 * (q : ℤ) - 2 =
      ((q : ℤ) - 3) * (q : ℤ) ^ 2 + 2 * ((q : ℤ) - 1) := by ring
  nlinarith

/-- **Reusable Engine: 2-Equation `W_2` Frobenius–Moore Perturbation Cancellation (ALL primes `p`)**:
Given a pole `y` (depth `D ≥ 1`), a `p`-th power pole `X₀ = X₁^p` (depth `p * U₁`), and secondary
residuals `δ₁, δ₂` of depth `≤ B_res` satisfying the linearized Witt margins:
1. `p * B_res + D + 1 ≤ (p - 1) * (p * U₁)` (ensuring `e, y e ∈ 𝔪`),
2. for `p ≥ 3`, `2 * p * B_res + p * D + 1 ≤ p * (p * U₁)` (killing higher Witt terms `2 ≤ j < p`),
constructs a single positive-valuation perturbation `e = e₀ + e₁^p` simultaneously annihilating
BOTH `W_2` secondary residuals! -/
private lemma w2_moore2_perturb_cancel
    {y X₁ δ₁ δ₂ β₁ γ₁ β₂ γ₂ : K p} {D U₁ B_res : ℕ}
    (hD : 1 ≤ D) (hy : y ≠ 0) (hy_ord : y.order = -(D : ℤ))
    (_hU₁ : 1 ≤ U₁) (hX₁ : X₁ ≠ 0) (hX₁_ord : X₁.order = -(U₁ : ℤ))
    (hδ₁ : wt (-(B_res : ℤ)) ≤ δ₁.orderTop) (hδ₂ : wt (-(B_res : ℤ)) ≤ δ₂.orderTop)
    (hres1 : W2Eq p (X₁ ^ p, 0) (w2Add p (β₁, γ₁) (0, δ₁)))
    (hres2 : W2Eq p (y * X₁ ^ p, 0) (w2Add p (β₂, γ₂) (0, δ₂)))
    (hmargin1 : p * B_res + D + 1 ≤ (p - 1) * (p * U₁))
    (hmargin2 : 3 ≤ p → 2 * p * B_res + p * D + 1 ≤ p * (p * U₁)) :
    ∃ e : K p,
      wt ((((p - 1) * (p * U₁) : ℕ) : ℤ) - ((p * B_res : ℕ) : ℤ)) ≤ e.orderTop ∧
      W2Eq p (X₁ ^ p + e, 0) (β₁, γ₁) ∧
      W2Eq p (y * (X₁ ^ p + e), 0) (β₂, γ₂) := by
  have hp : 0 < p := prime_pos (p := p)
  have hp1 : 1 < p := prime_one_lt (p := p)
  let X₀ : K p := X₁ ^ p
  have hX₀_ne : X₀ ≠ 0 := pow_ne_zero p hX₁
  have hX₀_ord : X₀.order = -((p * U₁ : ℕ) : ℤ) := by
    dsimp [X₀]; rw [order_pow_eq, hX₁_ord]; ring
  have hyp_ne : y ^ p ≠ 0 := pow_ne_zero p hy
  have hyp_ord : (y ^ p).order = -((p * D : ℕ) : ℤ) := by
    rw [order_pow_eq, hy_ord]; push_cast; ring
  let det : K p := y - y ^ p
  have hdet_eq : det = 1 * y - 1 * y ^ p := by dsimp [det]; ring
  have hdet_ordTop : det.orderTop = wt (-((p * D : ℕ) : ℤ)) := by
    dsimp only [det]
    rw [sub_eq_add_neg, add_comm]
    apply orderTop_add_eq_wt_of_lt
    · rw [orderTop_neg, orderTop_eq_wt_order hyp_ne, hyp_ord]
    · rw [orderTop_eq_wt_order hy, hy_ord, wt_le_wt]
      have : D + 1 ≤ p * D := by nlinarith
      omega
  obtain ⟨hdet_ne, hdet_ord⟩ := order_eq_of_orderTop_eq_wt hdet_ordTop
  have hdetinv_ord : (det⁻¹).orderTop = wt ((p * D : ℕ) : ℤ) := by
    rw [orderTop_inv_eq hdet_ne, hdet_ord, neg_neg]
  let v₀ : K p := (y * (-δ₁) - (-δ₂)) * det⁻¹
  let v₁ : K p := ((-δ₂) - y ^ p * (-δ₁)) * det⁻¹
  have hv_eq1 : v₀ + v₁ = -δ₁ := by
    have h := cramer2_w2_solve1 (a := 1) (b := 1) (c := y ^ p) (d := y) (r₀ := -δ₁) (r₁ := -δ₂)
      hdet_eq hdet_ne
    simpa [v₀, v₁] using h
  have hv_eq2 : y ^ p * v₀ + y * v₁ = -δ₂ := by
    have h := cramer2_w2_solve2 (a := 1) (b := 1) (c := y ^ p) (d := y) (r₀ := -δ₁) (r₁ := -δ₂)
      hdet_eq hdet_ne
    simpa [v₀, v₁] using h
  have hX₀pm1_ne : X₀ ^ (p - 1) ≠ 0 := pow_ne_zero _ hX₀_ne
  have hX₁pm1_ne : X₁ ^ (p - 1) ≠ 0 := pow_ne_zero _ hX₁
  have hX₀pm1_ord : (X₀ ^ (p - 1)).order = -(((p - 1) * (p * U₁) : ℕ) : ℤ) := by
    rw [order_pow_eq, hX₀_ord]; push_cast; ring
  have hX₁pm1_ord : (X₁ ^ (p - 1)).order = -(((p - 1) * U₁ : ℕ) : ℤ) := by
    rw [order_pow_eq, hX₁_ord]; push_cast; ring
  let e₀ : K p := v₀ * (X₀ ^ (p - 1))⁻¹
  let e₁ : K p := v₁ * (X₁ ^ (p - 1))⁻¹
  let e : K p := e₀ + e₁ ^ p
  have hX₀e : X₀ ^ (p - 1) * e = v₀ + v₁ ^ p := by
    dsimp [e, e₀, e₁]
    rw [mul_add, ← mul_assoc, mul_comm (X₀ ^ (p - 1)) v₀, mul_assoc, mul_inv_cancel₀ hX₀pm1_ne,
      mul_one]
    have hpow : X₀ ^ (p - 1) = (X₁ ^ (p - 1)) ^ p := by
      dsimp [X₀]; rw [← pow_mul, ← pow_mul, mul_comm]
    rw [hpow, ← mul_pow, ← mul_assoc, mul_comm (X₁ ^ (p - 1)) v₁, mul_assoc,
      mul_inv_cancel₀ hX₁pm1_ne, mul_one]
  have hyX₀e : (y * X₀) ^ (p - 1) * (y * e) = y ^ p * v₀ + (y * v₁) ^ p := by
    have hlhs : (y * X₀) ^ (p - 1) * (y * e) = y ^ p * (X₀ ^ (p - 1) * e) := by
      rw [mul_pow]
      have hyp_eq : y ^ (p - 1) * y = y ^ p := by
        rw [← pow_succ, Nat.sub_add_cancel hp]
      calc y ^ (p - 1) * X₀ ^ (p - 1) * (y * e)
          = (y ^ (p - 1) * y) * (X₀ ^ (p - 1) * e) := by ring
        _ = y ^ p * (X₀ ^ (p - 1) * e) := by rw [hyp_eq]
    rw [hlhs, hX₀e, mul_add, ← mul_pow]
  have has1 : ASEq p (X₀ ^ (p - 1) * e) (-δ₁) := by
    rw [hX₀e, ← hv_eq1]; exact asEq_add (asEq_refl v₀) (asEq_pow_p v₁)
  have has2 : ASEq p ((y * X₀) ^ (p - 1) * (y * e)) (-δ₂) := by
    rw [hyX₀e, ← hv_eq2]; exact asEq_add (asEq_refl (y ^ p * v₀)) (asEq_pow_p (y * v₁))
  -- Valuation bounds on v₀, v₁, e₀, e₁^p, e
  have hD_le_pD : D ≤ p * D := Nat.le_mul_of_pos_left D hp
  have hv₀_ord : wt (-(B_res : ℤ)) ≤ v₀.orderTop := by
    dsimp [v₀]
    have h1 := wt_le_orderTop_mul (show wt (-(D : ℤ)) ≤ y.orderTop by
      rw [orderTop_eq_wt_order hy, hy_ord])
      (show wt (-(B_res : ℤ)) ≤ (-δ₁).orderTop by rwa [orderTop_neg])
    have hnum : wt (-((D + B_res : ℕ) : ℤ)) ≤ (y * (-δ₁) - (-δ₂)).orderTop := by
      apply wt_le_orderTop_sub_same
      · exact le_trans (wt_le_wt.mpr (by push_cast; linarith)) h1
      · rw [orderTop_neg]; exact le_trans (wt_le_wt.mpr (by omega)) hδ₂
    have hprod := wt_le_orderTop_mul hnum (by rw [hdetinv_ord])
    exact le_trans (wt_le_wt.mpr (by omega)) hprod
  have hv₁_ord : wt (-(B_res : ℤ)) ≤ v₁.orderTop := by
    dsimp [v₁]
    have h1 := wt_le_orderTop_mul (show wt (-((p * D : ℕ) : ℤ)) ≤ (y ^ p).orderTop by
      rw [orderTop_eq_wt_order hyp_ne, hyp_ord])
      (show wt (-(B_res : ℤ)) ≤ (-δ₁).orderTop by rwa [orderTop_neg])
    have hnum : wt (-((p * D + B_res : ℕ) : ℤ)) ≤ ((-δ₂) - y ^ p * (-δ₁)).orderTop := by
      apply wt_le_orderTop_sub_same
      · rw [orderTop_neg]; exact le_trans (wt_le_wt.mpr (by omega)) hδ₂
      · exact le_trans (wt_le_wt.mpr (by push_cast; linarith)) h1
    have hprod := wt_le_orderTop_mul hnum (by rw [hdetinv_ord])
    exact le_trans (wt_le_wt.mpr (by omega)) hprod
  let ve : ℤ := (((p - 1) * (p * U₁) : ℕ) : ℤ) - ((p * B_res : ℕ) : ℤ)
  have hB_le_pB : B_res ≤ p * B_res := Nat.le_mul_of_pos_left B_res hp
  have he₀_ord : wt ve ≤ e₀.orderTop := by
    dsimp [e₀]
    have hmul := wt_le_orderTop_mul hv₀_ord (show wt (((p - 1) * (p * U₁) : ℕ) : ℤ) ≤
        ((X₀ ^ (p - 1))⁻¹).orderTop by rw [orderTop_inv_eq hX₀pm1_ne, hX₀pm1_ord, neg_neg])
    exact le_trans (wt_le_wt.mpr (by dsimp only [ve]; omega)) hmul
  have he₁p_ord : wt ve ≤ (e₁ ^ p).orderTop := by
    have he₁_ord : wt ((((p - 1) * U₁ : ℕ) : ℤ) - (B_res : ℤ)) ≤ e₁.orderTop := by
      dsimp [e₁]
      have hmul := wt_le_orderTop_mul hv₁_ord (show wt (((p - 1) * U₁ : ℕ) : ℤ) ≤
          ((X₁ ^ (p - 1))⁻¹).orderTop by rw [orderTop_inv_eq hX₁pm1_ne, hX₁pm1_ord, neg_neg])
      exact le_trans (wt_le_wt.mpr (by omega)) hmul
    have hpow := wt_le_orderTop_pow p he₁_ord
    refine le_trans (wt_le_wt.mpr ?_) hpow
    dsimp only [ve]; push_cast; ring_nf; rfl
  have he_ord : wt ve ≤ e.orderTop := wt_le_orderTop_add_same he₀_ord he₁p_ord
  have hve_ge : (D : ℤ) + 1 ≤ ve := by dsimp only [ve]; omega
  have he_m : e ∈ m_ideal p 1 :=
    le_trans (wt_le_wt.mpr (by omega)) he_ord
  have hye_ord : wt (ve - (D : ℤ)) ≤ (y * e).orderTop := by
    have hmul := wt_le_orderTop_mul (show wt (-(D : ℤ)) ≤ y.orderTop by
      rw [orderTop_eq_wt_order hy, hy_ord]) he_ord
    exact le_trans (wt_le_wt.mpr (by linarith)) hmul
  have hye_m : y * e ∈ m_ideal p 1 :=
    le_trans (wt_le_wt.mpr (by omega)) hye_ord
  -- Apply `w2_perturb_linearize` to BOTH `(X₀, e)` and `(y * X₀, y * e)`!
  have hlin1 : W2Eq p (X₀ + e, 0) (w2Add p (X₀, 0) (0, X₀ ^ (p - 1) * e)) := by
    apply w2_perturb_linearize (A := p * U₁) (ve := ve)
      (by rw [orderTop_eq_wt_order hX₀_ne, hX₀_ord]) he_m he_ord
    intro j hj2 hjp
    have hp3 : 3 ≤ p := by omega
    have hm2 := hmargin2 hp3
    have hstep1 : -(((p - 2 : ℕ) : ℤ) * ((p * U₁ : ℕ) : ℤ)) + 2 * ve ≤
        ((p - j : ℕ) : ℤ) * -((p * U₁ : ℕ) : ℤ) + (j : ℤ) * ve := by
      have h1 : (2 : ℤ) * ve ≤ (j : ℤ) * ve := mul_le_mul_of_nonneg_right (by omega) (by omega)
      have h2 : -(((p - 2 : ℕ) : ℤ) * ((p * U₁ : ℕ) : ℤ)) ≤
          ((p - j : ℕ) : ℤ) * -((p * U₁ : ℕ) : ℤ) := by
        have hle : ((p - j : ℕ) : ℤ) ≤ ((p - 2 : ℕ) : ℤ) := by omega
        have hnn : (0 : ℤ) ≤ ((p * U₁ : ℕ) : ℤ) := by omega
        nlinarith only [hle, hnn]
      linarith only [h1, h2]
    have hstep2 : (1 : ℤ) ≤ -(((p - 2 : ℕ) : ℤ) * ((p * U₁ : ℕ) : ℤ)) + 2 * ve := by
      have hpm1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
      have hpm2 : ((p - 2 : ℕ) : ℤ) = (p : ℤ) - 2 := by omega
      have hid : -(((p - 2 : ℕ) : ℤ) * ((p * U₁ : ℕ) : ℤ)) + 2 * ve =
          (p : ℤ) * ((p * U₁ : ℕ) : ℤ) - 2 * ((p * B_res : ℕ) : ℤ) := by
        dsimp only [ve]
        have hcast : (((p - 1) * (p * U₁) : ℕ) : ℤ) = ((p - 1 : ℕ) : ℤ) * ((p * U₁ : ℕ) : ℤ) := by
          push_cast; rfl
        rw [hcast, hpm1, hpm2]; ring
      rw [hid]
      have hm2z : (2 * ((p * B_res : ℕ) : ℤ) + (p : ℤ) * (D : ℤ) + 1) ≤
          (p : ℤ) * ((p * U₁ : ℕ) : ℤ) := by
        have : (((2 * p * B_res + p * D + 1 : ℕ) : ℤ)) ≤ (((p * (p * U₁) : ℕ) : ℤ)) := by
          exact_mod_cast hm2
        push_cast at this ⊢; linarith
      have hpD_nn : (0 : ℤ) ≤ (p : ℤ) * (D : ℤ) := by positivity
      linarith only [hm2z, hpD_nn]
    linarith only [hstep1, hstep2]
  have hyX₀_ord : wt (-((D + p * U₁ : ℕ) : ℤ)) ≤ (y * X₀).orderTop := by
    have hmul := wt_le_orderTop_mul (show wt (-(D : ℤ)) ≤ y.orderTop by
      rw [orderTop_eq_wt_order hy, hy_ord]) (show wt (-((p * U₁ : ℕ) : ℤ)) ≤ X₀.orderTop by
      rw [orderTop_eq_wt_order hX₀_ne, hX₀_ord])
    exact le_trans (wt_le_wt.mpr (by push_cast; linarith)) hmul
  have hlin2 : W2Eq p (y * X₀ + y * e, 0) (w2Add p (y * X₀, 0) (0, (y * X₀) ^ (p - 1) * (y * e))) := by
    apply w2_perturb_linearize (A := D + p * U₁) (ve := ve - (D : ℤ)) hyX₀_ord hye_m hye_ord
    intro j hj2 hjp
    have hp3 : 3 ≤ p := by omega
    have hm2 := hmargin2 hp3
    have hstep1 : -(((p - 2 : ℕ) : ℤ) * ((D + p * U₁ : ℕ) : ℤ)) + 2 * (ve - (D : ℤ)) ≤
        ((p - j : ℕ) : ℤ) * -((D + p * U₁ : ℕ) : ℤ) + (j : ℤ) * (ve - (D : ℤ)) := by
      have h1 : (2 : ℤ) * (ve - (D : ℤ)) ≤ (j : ℤ) * (ve - (D : ℤ)) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      have h2 : -(((p - 2 : ℕ) : ℤ) * ((D + p * U₁ : ℕ) : ℤ)) ≤
          ((p - j : ℕ) : ℤ) * -((D + p * U₁ : ℕ) : ℤ) := by
        have hle : ((p - j : ℕ) : ℤ) ≤ ((p - 2 : ℕ) : ℤ) := by omega
        have hnn : (0 : ℤ) ≤ ((D + p * U₁ : ℕ) : ℤ) := by omega
        nlinarith only [hle, hnn]
      linarith only [h1, h2]
    have hstep2 : (1 : ℤ) ≤ -(((p - 2 : ℕ) : ℤ) * ((D + p * U₁ : ℕ) : ℤ)) + 2 * (ve - (D : ℤ)) := by
      have hpm1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
      have hpm2 : ((p - 2 : ℕ) : ℤ) = (p : ℤ) - 2 := by omega
      have hid : -(((p - 2 : ℕ) : ℤ) * ((D + p * U₁ : ℕ) : ℤ)) + 2 * (ve - (D : ℤ)) =
          (p : ℤ) * ((p * U₁ : ℕ) : ℤ) - 2 * ((p * B_res : ℕ) : ℤ) - (p : ℤ) * (D : ℤ) := by
        dsimp only [ve]
        have hcast1 : (((p - 1) * (p * U₁) : ℕ) : ℤ) = ((p - 1 : ℕ) : ℤ) * ((p * U₁ : ℕ) : ℤ) := by
          push_cast; rfl
        have hcast2 : ((D + p * U₁ : ℕ) : ℤ) = (D : ℤ) + ((p * U₁ : ℕ) : ℤ) := by
          push_cast; rfl
        rw [hcast1, hcast2, hpm1, hpm2]; ring
      rw [hid]
      have hm2z : (2 * ((p * B_res : ℕ) : ℤ) + (p : ℤ) * (D : ℤ) + 1) ≤
          (p : ℤ) * ((p * U₁ : ℕ) : ℤ) := by
        have : (((2 * p * B_res + p * D + 1 : ℕ) : ℤ)) ≤ (((p * (p * U₁) : ℕ) : ℤ)) := by
          exact_mod_cast hm2
        push_cast at this ⊢; linarith
      linarith only [hm2z]
    linarith only [hstep1, hstep2]
  refine ⟨e, he_ord, ?_, ?_⟩
  · have h1 := w2Eq_trans hlin1 (w2Eq_add hres1 ((w2Eq_V_iff _ _).mpr has1))
    rwa [w2Add_V_cancel] at h1
  · rw [mul_add]
    have h2 := w2Eq_trans hlin2 (w2Eq_add hres2 ((w2Eq_V_iff _ _).mpr has2))
    rwa [w2Add_V_cancel] at h2

/-- **Arbitrary-Depth 2-Equation `W_2` Solver (ALL primes `p`)**:
For ANY `y₀ ≠ 0` of depth `d ≥ 1`, ANY `W_2` targets `(β₁, γ₁), (β₂, γ₂)`, and ANY depth threshold
`U₀ : ℕ`, there exists `u_base ≠ 0` of pole depth `d_u ≥ U₀` solving BOTH `W_2` equations
`(u_base, 0) ≡_2 (β₁, γ₁)` and `(y₀^{p^4} * u_base, 0) ≡_2 (β₂, γ₂)`! -/
theorem w2_moore2_arbitrary_depth {y₀ : K p} {d : ℕ} (hd : 1 ≤ d) (hy₀ : y₀ ≠ 0)
    (hord : y₀.order = -(d : ℤ)) (β₁ γ₁ β₂ γ₂ : K p) (U₀ : ℕ) :
    ∃ u_base : K p, ∃ d_u : ℕ, U₀ ≤ d_u ∧ u_base ≠ 0 ∧ u_base.order = -(d_u : ℤ) ∧
      W2Eq p (u_base, 0) (β₁, γ₁) ∧
      W2Eq p (y₀ ^ (p ^ 4) * u_base, 0) (β₂, γ₂) := by
  have hp : 0 < p := prime_pos (p := p)
  have hp1 : 1 < p := prime_one_lt (p := p)
  have hp2 : 2 ≤ p := hp1
  obtain ⟨B, hβ₁, hγ₁, hβ₂, hγ₂⟩ := exists_pole_bound4 β₁ γ₁ β₂ γ₂
  let U_s : ℕ := max U₀ (16 * p ^ 4 * (d + B + 1))
  obtain ⟨u_s, hus_ne, hus_ord_le, has1, has2⟩ :=
    moore2_arbitrary_depth hd hy₀ hord β₁ β₂ U_s
  have hus_neg : u_s.order ≤ -(U_s : ℤ) := hus_ord_le
  have hUs_pos : 1 ≤ U_s := by
    have : 1 ≤ p ^ 4 := Nat.one_le_pow 4 p hp
    have : 1 ≤ 16 * p ^ 4 * (d + B + 1) := by nlinarith
    exact le_trans this (le_max_right _ _)
  lift (-u_s.order) to ℕ using (by omega) with d_us hd_us_eq
  have hus_ord : u_s.order = -(d_us : ℤ) := by omega
  have hdus_ge : U_s ≤ d_us := by omega
  let A_max : ℕ := p ^ 2 * d + d_us
  have hus_bound : wt (-(A_max : ℤ)) ≤ u_s.orderTop := by
    rw [orderTop_eq_wt_order hus_ne, hus_ord, wt_le_wt]
    have : d_us ≤ A_max := Nat.le_add_left _ _
    omega
  have hy2us_bound : wt (-(A_max : ℤ)) ≤ (y₀ ^ (p ^ 2) * u_s).orderTop := by
    have hmul := wt_le_orderTop_mul
      (show wt (-((p ^ 2 * d : ℕ) : ℤ)) ≤ (y₀ ^ (p ^ 2)).orderTop by
        rw [orderTop_pow_of_ne_zero hy₀, hord, wt_le_wt]; push_cast; ring_nf; rfl)
      (show wt (-(d_us : ℤ)) ≤ u_s.orderTop by rw [orderTop_eq_wt_order hus_ne, hus_ord])
    exact le_trans (wt_le_wt.mpr (by dsimp [A_max]; linarith)) hmul
  obtain ⟨δ₁, hδ₁, hres1_s⟩ := w2Eq_residual_bound hus_bound hβ₁ hγ₁ has1
  obtain ⟨δ₂, hδ₂, hres2_s⟩ := w2Eq_residual_bound hy2us_bound hβ₂ hγ₂ has2
  let B_res : ℕ := (p - 1) * (A_max + B) + (A_max + B) / p + p * B
  let y_b : K p := y₀ ^ (p ^ 4)
  have hyb_ne : y_b ≠ 0 := pow_ne_zero _ hy₀
  have hyb_ord : y_b.order = -((p ^ 4 * d : ℕ) : ℤ) := by
    dsimp [y_b]; rw [order_pow_eq, hord]; push_cast; ring
  have hD_pos : 1 ≤ p ^ 4 * d := Nat.mul_pos (Nat.pow_pos hp) hd
  let X₁ : K p := u_s ^ p
  have hX₁_ne : X₁ ≠ 0 := pow_ne_zero p hus_ne
  have hX₁_ord : X₁.order = -((p * d_us : ℕ) : ℤ) := by
    dsimp [X₁]; rw [order_pow_eq, hus_ord]; ring
  have hU₁_pos : 1 ≤ p * d_us := Nat.mul_pos hp (by omega)
  have hX₀_eq : X₁ ^ p = u_s ^ (p ^ 2) := by
    dsimp [X₁]; rw [← pow_mul, sq]
  have hres1_b : W2Eq p (X₁ ^ p, 0) (w2Add p (β₁, γ₁) (0, δ₁)) := by
    rw [hX₀_eq]
    have hf : W2Eq p (u_s ^ (p ^ 2), 0) (u_s, 0) := by
      simpa [zero_pow (Nat.pow_pos hp).ne'] using w2Eq_frob_pow (p := p) u_s 0 2
    exact w2Eq_trans hf hres1_s
  have hres2_b : W2Eq p (y_b * X₁ ^ p, 0) (w2Add p (β₂, γ₂) (0, δ₂)) := by
    have hprod : y_b * X₁ ^ p = (y₀ ^ (p ^ 2) * u_s) ^ (p ^ 2) := by
      rw [hX₀_eq]; dsimp [y_b]; rw [mul_pow, ← pow_mul, show p ^ 2 * p ^ 2 = p ^ 4 by ring]
    rw [hprod]
    have hf : W2Eq p ((y₀ ^ (p ^ 2) * u_s) ^ (p ^ 2), 0) (y₀ ^ (p ^ 2) * u_s, 0) := by
      simpa [zero_pow (Nat.pow_pos hp).ne'] using w2Eq_frob_pow (p := p) (y₀ ^ (p ^ 2) * u_s) 0 2
    exact w2Eq_trans hf hres2_s
  -- Check both margins for `w2_moore2_perturb_cancel`!
  have hpB_bound : p * B_res ≤ (p * (p - 1) + 1) * (A_max + B) + p ^ 2 * B := by
    dsimp only [B_res]
    have hdiv : p * ((A_max + B) / p) ≤ A_max + B := Nat.mul_div_le (A_max + B) p
    have h1 : p * ((p - 1) * (A_max + B) + (A_max + B) / p + p * B) =
        p * (p - 1) * (A_max + B) + p * ((A_max + B) / p) + p ^ 2 * B := by
      have : p * p = p ^ 2 := (sq p).symm; nlinarith
    linarith only [h1, hdiv]
  have hdus_big : 16 * p ^ 4 * (d + B + 1) ≤ d_us := le_trans (le_max_right _ _) hdus_ge
  have hmargin1 : p * B_res + p ^ 4 * d + 1 ≤ (p - 1) * (p * (p * d_us)) := by
    have hcoeff : p * (p - 1) + 1 + 1 ≤ (p - 1) * p ^ 2 := prime_w2_coeff_margin1 hp2
    have hpp : p * (p * d_us) = p ^ 2 * d_us := by rw [← mul_assoc, sq]
    rw [hpp]
    have hA_exp : (p * (p - 1) + 1) * (A_max + B) =
        (p * (p - 1) + 1) * d_us + (p * (p - 1) + 1) * (p ^ 2 * d + B) := by
      dsimp only [A_max]; ring
    have hlead : (p * (p - 1) + 1) * d_us + d_us ≤ (p - 1) * p ^ 2 * d_us := by
      have := Nat.mul_le_mul_right d_us hcoeff
      linarith only [this]
    have hover : (p * (p - 1) + 1) * (p ^ 2 * d + B) + p ^ 2 * B + p ^ 4 * d + 1 ≤ d_us := by
      have h1 : p * (p - 1) + 1 ≤ p ^ 2 := prime_p_mul_pred_add_one_le_sq hp2
      have h2 : (p * (p - 1) + 1) * (p ^ 2 * d + B) ≤ p ^ 2 * (p ^ 2 * d + B) :=
        Nat.mul_le_mul_right _ h1
      have h3 : p ^ 2 * (p ^ 2 * d + B) = p ^ 4 * d + p ^ 2 * B := by ring
      have hp2_le_p4 : p ^ 2 ≤ p ^ 4 := Nat.pow_le_pow_right hp (by omega)
      have hp4_pos : 1 ≤ p ^ 4 := Nat.one_le_pow 4 p hp
      have hB2 : p ^ 2 * B ≤ p ^ 4 * B := Nat.mul_le_mul_right B hp2_le_p4
      have hbig_exp : 16 * p ^ 4 * (d + B + 1) = 16 * (p ^ 4 * d) + 16 * (p ^ 4 * B) + 16 * p ^ 4 := by
        ring
      linarith [h2, h3, hB2, hdus_big, hbig_exp, hp4_pos]
    have hrhs_eq : (p - 1) * (p ^ 2 * d_us) = (p - 1) * p ^ 2 * d_us := by ring
    linarith only [hpB_bound, hA_exp, hlead, hover, hrhs_eq]
  have hmargin2 : 3 ≤ p → 2 * p * B_res + p * (p ^ 4 * d) + 1 ≤ p * (p * (p * d_us)) := by
    intro hp3
    have hpp : p * (p * (p * d_us)) = p ^ 3 * d_us := by ring
    rw [hpp]
    have h2pB : 2 * p * B_res ≤ 2 * (p * (p - 1) + 1) * (A_max + B) + 2 * p ^ 2 * B := by
      linarith only [hpB_bound]
    have hcoeff : 2 * (p * (p - 1) + 1) + p ^ 2 ≤ p ^ 3 := prime_w2_coeff_margin2 hp3
    have hA_exp : 2 * (p * (p - 1) + 1) * (A_max + B) =
        2 * (p * (p - 1) + 1) * d_us + 2 * (p * (p - 1) + 1) * (p ^ 2 * d + B) := by
      dsimp only [A_max]; ring
    have hlead : 2 * (p * (p - 1) + 1) * d_us + p ^ 2 * d_us ≤ p ^ 3 * d_us := by
      have := Nat.mul_le_mul_right d_us hcoeff
      linarith only [this]
    have hover : 2 * (p * (p - 1) + 1) * (p ^ 2 * d + B) + 2 * p ^ 2 * B + p * (p ^ 4 * d) + 1 ≤
        p ^ 2 * d_us := by
      have h1 : p * (p - 1) + 1 ≤ p ^ 2 := prime_p_mul_pred_add_one_le_sq hp2
      have h2 : 2 * (p * (p - 1) + 1) * (p ^ 2 * d + B) ≤ 2 * p ^ 2 * (p ^ 2 * d + B) :=
        Nat.mul_le_mul_right _ (by omega)
      have h3 : 2 * p ^ 2 * (p ^ 2 * d + B) = 2 * (p ^ 4 * d) + 2 * (p ^ 2 * B) := by ring
      have hp4_le_p6 : p ^ 4 ≤ p ^ 6 := Nat.pow_le_pow_right hp (by omega)
      have hp2_le_p6 : p ^ 2 ≤ p ^ 6 := Nat.pow_le_pow_right hp (by omega)
      have hp5_le_p6 : p * p ^ 4 ≤ p ^ 6 := by
        have : p * p ^ 4 = p ^ 5 := by ring
        rw [this]; exact Nat.pow_le_pow_right hp (by omega)
      have hp6_pos : 1 ≤ p ^ 6 := Nat.one_le_pow 6 p hp
      have hbig : 16 * p ^ 6 * (d + B + 1) ≤ p ^ 2 * d_us := by
        have := Nat.mul_le_mul_left (p ^ 2) hdus_big
        have hmul : p ^ 2 * (16 * p ^ 4 * (d + B + 1)) = 16 * p ^ 6 * (d + B + 1) := by ring
        linarith only [this, hmul]
      have hbig_exp : 16 * p ^ 6 * (d + B + 1) =
          16 * (p ^ 6 * d) + 16 * (p ^ 6 * B) + 16 * p ^ 6 := by ring
      have hd1 : p ^ 4 * d ≤ p ^ 6 * d := Nat.mul_le_mul_right d hp4_le_p6
      have hd2 : p * (p ^ 4 * d) ≤ p ^ 6 * d := by
        have : p * (p ^ 4 * d) = (p * p ^ 4) * d := by ring
        rw [this]; exact Nat.mul_le_mul_right d hp5_le_p6
      have hB1 : p ^ 2 * B ≤ p ^ 6 * B := Nat.mul_le_mul_right B hp2_le_p6
      linarith only [h2, h3, hbig, hbig_exp, hd1, hd2, hB1, hp6_pos,
        Nat.zero_le (p ^ 6 * d), Nat.zero_le (p ^ 6 * B)]
    linarith only [h2pB, hA_exp, hlead, hover]
  obtain ⟨e, he_ord, hw2_1, hw2_2⟩ :=
    w2_moore2_perturb_cancel hD_pos hyb_ne hyb_ord hU₁_pos hX₁_ne hX₁_ord hδ₁ hδ₂
      hres1_b hres2_b hmargin1 hmargin2
  let u_base : K p := X₁ ^ p + e
  have hX₀_ordTop : (X₁ ^ p).orderTop = wt (-((p ^ 2 * d_us : ℕ) : ℤ)) := by
    rw [hX₀_eq, orderTop_pow_of_ne_zero hus_ne, hus_ord]; congr 1; push_cast; ring
  have hu_ordTop : u_base.orderTop = wt (-((p ^ 2 * d_us : ℕ) : ℤ)) := by
    dsimp only [u_base]
    apply orderTop_add_eq_wt_of_lt hX₀_ordTop
    refine le_trans (wt_le_wt.mpr ?_) he_ord
    have hve1 : p * B_res + 1 ≤ (p - 1) * (p * (p * d_us)) := by
      linarith only [hmargin1, Nat.zero_le (p ^ 4 * d)]
    have hve1z : ((p * B_res + 1 : ℕ) : ℤ) ≤ (((p - 1) * (p * (p * d_us)) : ℕ) : ℤ) :=
      Int.ofNat_le.mpr hve1
    have hnn : (0 : ℤ) ≤ ((p ^ 2 * d_us : ℕ) : ℤ) := by positivity
    have hcast : ((p * B_res + 1 : ℕ) : ℤ) = ((p * B_res : ℕ) : ℤ) + 1 := by push_cast; ring
    linarith only [hve1z, hnn, hcast]
  obtain ⟨hub_ne, hub_ord⟩ := order_eq_of_orderTop_eq_wt hu_ordTop
  have hd_u_ge : U₀ ≤ p ^ 2 * d_us := by
    have h1 : U₀ ≤ U_s := le_max_left _ _
    have h2 : d_us ≤ p ^ 2 * d_us := Nat.le_mul_of_pos_left d_us (by positivity)
    omega
  exact ⟨u_base, p ^ 2 * d_us, hd_u_ge, hub_ne, hub_ord, hw2_1, hw2_2⟩

/-- **Theorem W2-4a (Arbitrary-Depth `K^{p^8}` Outer Commitment in `W_2(K)`, ALL primes `p`)**:
For ANY `y = y₀^{p^{12}} ∈ K^{p^{12}} \ 𝒪` (`y₀ ≠ 0`, depth `d ≥ 1`), ANY `W_2` outer targets
`(a₁, b₁), (a₂, b₂)`, and ANY depth threshold `U₀ : ℕ`, there exists `u_base ≠ 0` of pole depth
`d_u ≥ U₀` such that `u = u_base^{p^8}` solves BOTH `W_2` equations
`(u, 0) ≡_2 (a₁, b₁)` and `(y * u, 0) ≡_2 (a₂, b₂)`! -/
theorem w2_outer_commitment_Kp8 {y₀ : K p} {d : ℕ} (hd : 1 ≤ d) (hy₀ : y₀ ≠ 0)
    (hord : y₀.order = -(d : ℤ)) (a₁ b₁ a₂ b₂ : K p) (U₀ : ℕ) :
    ∃ u_base : K p, ∃ d_u : ℕ, U₀ ≤ d_u ∧ u_base ≠ 0 ∧ u_base.order = -(d_u : ℤ) ∧
      W2Eq p (u_base ^ (p ^ 8), 0) (a₁, b₁) ∧
      W2Eq p (y₀ ^ (p ^ 12) * u_base ^ (p ^ 8), 0) (a₂, b₂) := by
  have hp : 0 < p := prime_pos (p := p)
  obtain ⟨u_base, d_u, hdu_ge, hub_ne, hub_ord, hw1, hw2⟩ :=
    w2_moore2_arbitrary_depth hd hy₀ hord a₁ b₁ a₂ b₂ U₀
  refine ⟨u_base, d_u, hdu_ge, hub_ne, hub_ord, ?_, ?_⟩
  · have hf : W2Eq p (u_base ^ (p ^ 8), 0) (u_base, 0) := by
      simpa [zero_pow (Nat.pow_pos hp).ne'] using w2Eq_frob_pow (p := p) u_base 0 8
    exact w2Eq_trans hf hw1
  · have hprod : y₀ ^ (p ^ 12) * u_base ^ (p ^ 8) = (y₀ ^ (p ^ 4) * u_base) ^ (p ^ 8) := by
      rw [mul_pow, ← pow_mul, show p ^ 4 * p ^ 8 = p ^ 12 by ring]
    rw [hprod]
    have hf : W2Eq p ((y₀ ^ (p ^ 4) * u_base) ^ (p ^ 8), 0) (y₀ ^ (p ^ 4) * u_base, 0) := by
      simpa [zero_pow (Nat.pow_pos hp).ne'] using w2Eq_frob_pow (p := p) (y₀ ^ (p ^ 4) * u_base) 0 8
    exact w2Eq_trans hf hw2

end W2OuterCommitment

/-! ## Section 7: `W_2` Two-Scale Reciprocal-Linear Decoupling (Defeating the Giant Witt Carry `#29`) -/

section W2TwoScaleDecoupling

variable {p : ℕ} [Fact p.Prime]

/-- **Step 1 of `W_2` Two-Scale Decoupling (Positive-Valuation `W_2` Reciprocal Solver at Level `p^4`)**:
With adjusted scale `L = ⌊(4p - 1) d_u / (2p)⌋`, constructs `ζ ≠ 0` of exact positive valuation
`p^4 * L` simultaneously solving BOTH reciprocal `W_2` equations at level `p^4`:
`((u_base^{p^4})^2 * ζ, 0) ≡_2 (β₃, γ₃)` and `(y_base^{p^4} * (u_base^{p^4})^2 * ζ, 0) ≡_2 (β₄, γ₄)`! -/
private lemma w2_twoscale_step1
    {y_base u_base : K p} {d_y d_u B : ℕ}
    (hdy : 1 ≤ d_y) (hyb : y_base ≠ 0) (hyb_ord : y_base.order = -(d_y : ℤ))
    (hub : u_base ≠ 0) (hub_ord : u_base.order = -(d_u : ℤ))
    (hdu_large : 64 * p ^ 5 * (d_y + B + 1) ≤ d_u)
    {β₃ γ₃ β₄ γ₄ : K p}
    (hβ₃ : wt (-(B : ℤ)) ≤ β₃.orderTop) (hγ₃ : wt (-(B : ℤ)) ≤ γ₃.orderTop)
    (hβ₄ : wt (-(B : ℤ)) ≤ β₄.orderTop) (hγ₄ : wt (-(B : ℤ)) ≤ γ₄.orderTop) :
    let L : ℕ := (4 * p - 1) * d_u / (2 * p)
    ∃ ζ : K p, ζ ≠ 0 ∧ ζ.order = ((p ^ 4 * L : ℕ) : ℤ) ∧
      W2Eq p ((u_base ^ (p ^ 4)) ^ 2 * ζ, 0) (β₃, γ₃) ∧
      W2Eq p (y_base ^ (p ^ 4) * (u_base ^ (p ^ 4)) ^ 2 * ζ, 0) (β₄, γ₄) := by
  intro L
  have hp : 0 < p := prime_pos (p := p)
  have hp1 : 1 < p := prime_one_lt (p := p)
  have hp2 : 2 ≤ p := hp1
  have hp_sq : p * p = p ^ 2 := (sq p).symm
  have h2p_pos : 0 < 2 * p := by omega
  -- Exact bounds on `L = (4p - 1) d_u / (2p)` and `Δ = 2 d_u - L`
  have hL_hi : 2 * p * L ≤ (4 * p - 1) * d_u := Nat.mul_div_le ((4 * p - 1) * d_u) (2 * p)
  have hL_lo : (4 * p - 1) * d_u < 2 * p * L + 2 * p := by
    have hdiv : 2 * p * L + ((4 * p - 1) * d_u) % (2 * p) = (4 * p - 1) * d_u :=
      Nat.div_add_mod ((4 * p - 1) * d_u) (2 * p)
    have hmod := Nat.mod_lt ((4 * p - 1) * d_u) h2p_pos
    linarith only [hdiv, hmod]
  have hL_lt_2du : L < 2 * d_u := by
    have : 2 * p * L < 2 * p * (2 * d_u) := by
      have h1 : (4 * p - 1) * d_u + d_u = 4 * p * d_u := by
        have : (4 * p - 1) + 1 = 4 * p := by omega
        calc (4 * p - 1) * d_u + d_u = ((4 * p - 1) + 1) * d_u := by ring
          _ = 4 * p * d_u := by rw [this]
      have hdu_pos : 0 < d_u := by
        have : 1 ≤ p ^ 5 := Nat.one_le_pow 5 p hp
        nlinarith only [hdu_large, this]
      linarith only [hL_hi, h1, hdu_pos]
    exact Nat.lt_of_mul_lt_mul_left this
  let Δ : ℕ := 2 * d_u - L
  have hΔ_eq : L + Δ = 2 * d_u := Nat.add_sub_of_le (le_of_lt hL_lt_2du)
  have h2pΔ_ge : d_u ≤ 2 * p * Δ := by
    have h1 : (4 * p - 1) * d_u + d_u = 4 * p * d_u := by
      have : (4 * p - 1) + 1 = 4 * p := by omega
      calc (4 * p - 1) * d_u + d_u = ((4 * p - 1) + 1) * d_u := by ring
        _ = 4 * p * d_u := by rw [this]
    have h2 : 2 * p * L + 2 * p * Δ = 4 * p * d_u := by
      calc 2 * p * L + 2 * p * Δ = 2 * p * (L + Δ) := by ring
        _ = 2 * p * (2 * d_u) := by rw [hΔ_eq]
        _ = 4 * p * d_u := by ring
    linarith only [hL_hi, h1, h2]
  have h2pΔ_lt : 2 * p * Δ < d_u + 2 * p := by
    have h1 : (4 * p - 1) * d_u + d_u = 4 * p * d_u := by
      have : (4 * p - 1) + 1 = 4 * p := by omega
      calc (4 * p - 1) * d_u + d_u = ((4 * p - 1) + 1) * d_u := by ring
        _ = 4 * p * d_u := by rw [this]
    have h2 : 2 * p * L + 2 * p * Δ = 4 * p * d_u := by
      calc 2 * p * L + 2 * p * Δ = 2 * p * (L + Δ) := by ring
        _ = 2 * p * (2 * d_u) := by rw [hΔ_eq]
        _ = 4 * p * d_u := by ring
    linarith only [hL_lo, h1, h2]
  have hΔ_big : 32 * p ^ 4 * (d_y + B + 1) ≤ Δ := by
    have hmul : 2 * p * (32 * p ^ 4 * (d_y + B + 1)) = 64 * p ^ 5 * (d_y + B + 1) := by ring
    exact Nat.le_of_mul_le_mul_left (by linarith only [h2pΔ_ge, hdu_large, hmul]) h2p_pos
  have hΔ_pos : 1 ≤ Δ := by
    have : 1 ≤ p ^ 4 := Nat.one_le_pow 4 p hp
    nlinarith only [hΔ_big, this]
  -- Substep 1a: 3-column positive Moore solver at level `p^2`
  let u₁ : K p := u_base ^ (p ^ 2)
  let u₁h : K p := u_base ^ p
  let y₁ : K p := y_base ^ (p ^ 2)
  let y₁h : K p := y_base ^ p
  let A₁ : K p := u₁ ^ 2
  let A₁h : K p := u₁h ^ 2
  let A₁q : K p := u_base ^ 2
  let A₂ : K p := y₁ * A₁
  let A₂h : K p := y₁h * A₁h
  let A₂q : K p := y_base * A₁q
  have hA₁_ne : A₁ ≠ 0 := pow_ne_zero 2 (pow_ne_zero _ hub)
  have hA₁h_ne : A₁h ≠ 0 := pow_ne_zero 2 (pow_ne_zero _ hub)
  have hA₁q_ne : A₁q ≠ 0 := pow_ne_zero 2 hub
  have hA₂_ne : A₂ ≠ 0 := mul_ne_zero (pow_ne_zero _ hyb) hA₁_ne
  have hA₂h_ne : A₂h ≠ 0 := mul_ne_zero (pow_ne_zero _ hyb) hA₁h_ne
  have hA₂q_ne : A₂q ≠ 0 := mul_ne_zero hyb hA₁q_ne
  have hA₁_ord : A₁.order = -((2 * p ^ 2 * d_u : ℕ) : ℤ) := by
    dsimp [A₁, u₁]; rw [order_pow_eq, order_pow_eq, hub_ord]; push_cast; ring
  have hA₁h_ord : A₁h.order = -((2 * p * d_u : ℕ) : ℤ) := by
    dsimp [A₁h, u₁h]; rw [order_pow_eq, order_pow_eq, hub_ord]; push_cast; ring
  have hA₁q_ord : A₁q.order = -((2 * d_u : ℕ) : ℤ) := by
    dsimp [A₁q]; rw [order_pow_eq, hub_ord]; push_cast; ring
  have hA₂_ord : A₂.order = -((p ^ 2 * d_y + 2 * p ^ 2 * d_u : ℕ) : ℤ) := by
    dsimp [A₂, y₁]; rw [order_mul (pow_ne_zero _ hyb) hA₁_ne, order_pow_eq, hyb_ord, hA₁_ord]
    push_cast; ring
  have hA₂h_ord : A₂h.order = -((p * d_y + 2 * p * d_u : ℕ) : ℤ) := by
    dsimp [A₂h, y₁h]; rw [order_mul (pow_ne_zero _ hyb) hA₁h_ne, order_pow_eq, hyb_ord, hA₁h_ord]
    push_cast; ring
  have hA₂q_ord : A₂q.order = -((d_y + 2 * d_u : ℕ) : ℤ) := by
    dsimp [A₂q]; rw [order_mul hyb hA₁q_ne, hyb_ord, hA₁q_ord]; push_cast; ring
  let det₂ : K p := A₁ * A₂h - A₂ * A₁h
  have hdet₂_eq : det₂ = A₁ * A₂h - A₁h * A₂ := by dsimp [det₂]; ring
  have hdet₂_ordTop : det₂.orderTop = wt (-((p ^ 2 * d_y + (2 * p ^ 2 + 2 * p) * d_u : ℕ) : ℤ)) := by
    dsimp [det₂]
    rw [sub_eq_add_neg, add_comm]
    apply orderTop_add_eq_wt_of_lt
    · rw [orderTop_neg, orderTop_eq_wt_order (mul_ne_zero hA₂_ne hA₁h_ne),
        order_mul hA₂_ne hA₁h_ne, hA₂_ord, hA₁h_ord]
      congr 1; push_cast; ring
    · rw [orderTop_eq_wt_order (mul_ne_zero hA₁_ne hA₂h_ne),
        order_mul hA₁_ne hA₂h_ne, hA₁_ord, hA₂h_ord, wt_le_wt]
      have : p + 1 ≤ p ^ 2 := by nlinarith only [hp2, hp_sq]
      have : p * d_y + 1 ≤ p ^ 2 * d_y := by nlinarith
      push_cast; linarith
  obtain ⟨hdet₂_ne, hdet₂_ord⟩ := order_eq_of_orderTop_eq_wt hdet₂_ordTop
  have hdet₂inv_ord : (det₂⁻¹).orderTop = wt ((p ^ 2 * d_y + (2 * p ^ 2 + 2 * p) * d_u : ℕ) : ℤ) := by
    rw [orderTop_inv_eq hdet₂_ne, hdet₂_ord, neg_neg]
  let ζ₂ : K p := HahnSeries.single (L : ℤ) 1
  have hζ₂_ordTop : ζ₂.orderTop = wt (L : ℤ) := orderTop_single one_ne_zero
  let r₀ : K p := β₃ - A₁q * ζ₂
  let r₁ : K p := β₄ - A₂q * ζ₂
  let ζ₀ : K p := (A₂h * r₀ - A₁h * r₁) * det₂⁻¹
  let ζ₁ : K p := (A₁ * r₁ - A₂ * r₀) * det₂⁻¹
  let ζ_s : K p := ζ₀ + ζ₁ ^ p + ζ₂ ^ (p ^ 2)
  have hstep1a_eq1 : A₁ * ζ₀ + A₁h * ζ₁ = r₀ := cramer2_w2_solve1 hdet₂_eq hdet₂_ne
  have hstep1a_eq2 : A₂ * ζ₀ + A₂h * ζ₁ = r₁ := cramer2_w2_solve2 hdet₂_eq hdet₂_ne
  have hA₁h_pow : A₁h ^ p = A₁ := by
    dsimp [A₁h, A₁, u₁h, u₁]; rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
  have hA₁q_pow : A₁q ^ (p ^ 2) = A₁ := by
    dsimp [A₁q, A₁, u₁]; rw [← pow_mul, ← pow_mul]; congr 1; ring
  have hA₂h_pow : A₂h ^ p = A₂ := by
    dsimp [A₂h, A₂, y₁h, y₁]; rw [mul_pow, ← pow_mul, hp_sq, hA₁h_pow]
  have hA₂q_pow : A₂q ^ (p ^ 2) = A₂ := by
    dsimp [A₂q, A₂, y₁]; rw [mul_pow, hA₁q_pow]
  have hA₁ζs_as : ASEq p (A₁ * ζ_s) β₃ := by
    have hsplit : A₁ * ζ_s = A₁ * ζ₀ + (A₁h * ζ₁) ^ p + (A₁q * ζ₂) ^ (p ^ 2) := by
      calc A₁ * ζ_s = A₁ * ζ₀ + A₁ * ζ₁ ^ p + A₁ * ζ₂ ^ (p ^ 2) := by dsimp [ζ_s]; ring
        _ = A₁ * ζ₀ + (A₁h * ζ₁) ^ p + (A₁q * ζ₂) ^ (p ^ 2) := by
          rw [mul_pow A₁h ζ₁ p, mul_pow A₁q ζ₂ (p ^ 2), hA₁h_pow, hA₁q_pow]
    have heq : A₁ * ζ₀ + A₁h * ζ₁ + A₁q * ζ₂ = β₃ := by rw [hstep1a_eq1]; dsimp [r₀]; ring
    rw [hsplit, ← heq]
    exact asEq_add (asEq_add (asEq_refl _) (asEq_pow_p _)) (asEq_pow_p_pow _ 2)
  have hA₂ζs_as : ASEq p (A₂ * ζ_s) β₄ := by
    have hsplit : A₂ * ζ_s = A₂ * ζ₀ + (A₂h * ζ₁) ^ p + (A₂q * ζ₂) ^ (p ^ 2) := by
      calc A₂ * ζ_s = A₂ * ζ₀ + A₂ * ζ₁ ^ p + A₂ * ζ₂ ^ (p ^ 2) := by dsimp [ζ_s]; ring
        _ = A₂ * ζ₀ + (A₂h * ζ₁) ^ p + (A₂q * ζ₂) ^ (p ^ 2) := by
          rw [mul_pow A₂h ζ₁ p, mul_pow A₂q ζ₂ (p ^ 2), hA₂h_pow, hA₂q_pow]
    have heq : A₂ * ζ₀ + A₂h * ζ₁ + A₂q * ζ₂ = β₄ := by rw [hstep1a_eq2]; dsimp [r₁]; ring
    rw [hsplit, ← heq]
    exact asEq_add (asEq_add (asEq_refl _) (asEq_pow_p _)) (asEq_pow_p_pow _ 2)
  have hB_le_Δ : B ≤ Δ := by
    have : 1 ≤ p ^ 4 := Nat.one_le_pow 4 p hp
    nlinarith only [hΔ_big, this]
  have hr₀_ord : wt (-(Δ : ℤ)) ≤ r₀.orderTop := by
    apply wt_le_orderTop_sub_same
    · exact le_trans (wt_le_wt.mpr (by omega)) hβ₃
    · have hmul := wt_le_orderTop_mul (show wt (-((2 * d_u : ℕ) : ℤ)) ≤ A₁q.orderTop by
        rw [orderTop_eq_wt_order hA₁q_ne, hA₁q_ord]) (by rw [hζ₂_ordTop])
      exact le_trans (wt_le_wt.mpr (by omega)) hmul
  have hr₁_ord : wt (-((d_y + Δ : ℕ) : ℤ)) ≤ r₁.orderTop := by
    apply wt_le_orderTop_sub_same
    · exact le_trans (wt_le_wt.mpr (by omega)) hβ₄
    · have hmul := wt_le_orderTop_mul (show wt (-((d_y + 2 * d_u : ℕ) : ℤ)) ≤ A₂q.orderTop by
        rw [orderTop_eq_wt_order hA₂q_ne, hA₂q_ord]) (by rw [hζ₂_ordTop])
      exact le_trans (wt_le_wt.mpr (by push_cast; omega)) hmul
  have hζ₀_ord : wt (((p ^ 2 * L : ℕ) : ℤ) + 1) ≤ ζ₀.orderTop := by
    dsimp [ζ₀]
    have h1 := wt_le_orderTop_mul (show wt (-((p * d_y + 2 * p * d_u : ℕ) : ℤ)) ≤ A₂h.orderTop by
      rw [orderTop_eq_wt_order hA₂h_ne, hA₂h_ord]) hr₀_ord
    have h2 := wt_le_orderTop_mul (show wt (-((2 * p * d_u : ℕ) : ℤ)) ≤ A₁h.orderTop by
      rw [orderTop_eq_wt_order hA₁h_ne, hA₁h_ord]) hr₁_ord
    have hnum : wt (-((p * d_y + 2 * p * d_u : ℕ) : ℤ) + -(Δ : ℤ)) ≤ (A₂h * r₀ - A₁h * r₁).orderTop := by
      apply wt_le_orderTop_sub_same h1
      have : d_y ≤ p * d_y := Nat.le_mul_of_pos_left d_y hp
      exact le_trans (wt_le_wt.mpr (by push_cast; linarith)) h2
    have hprod := wt_le_orderTop_mul hnum (by rw [hdet₂inv_ord])
    refine le_trans (wt_le_wt.mpr ?_) hprod
    have hpy : p * d_y ≤ p ^ 2 * d_y := Nat.mul_le_mul_right d_y (by nlinarith only [hp2, hp_sq])
    have hΔ_gap : Δ + 1 ≤ p ^ 2 * Δ := by
      have : 4 ≤ p ^ 2 := by nlinarith only [hp2, hp_sq]
      nlinarith only [this, hΔ_pos]
    have h2p2 : p ^ 2 * L + p ^ 2 * Δ = 2 * p ^ 2 * d_u := by
      calc p ^ 2 * L + p ^ 2 * Δ = p ^ 2 * (L + Δ) := by ring
        _ = p ^ 2 * (2 * d_u) := by rw [hΔ_eq]
        _ = 2 * p ^ 2 * d_u := by ring
    have hnat : p ^ 2 * L + 1 + (p * d_y + 2 * p * d_u + Δ) ≤
        p ^ 2 * d_y + (2 * p ^ 2 + 2 * p) * d_u := by
      linarith only [hpy, hΔ_gap, h2p2]
    have hint : (((p ^ 2 * L + 1 + (p * d_y + 2 * p * d_u + Δ) : ℕ) : ℤ)) ≤
        (((p ^ 2 * d_y + (2 * p ^ 2 + 2 * p) * d_u : ℕ) : ℤ)) := by exact_mod_cast hnat
    push_cast at hint ⊢; linarith
  have hζ₁_ord : wt (((2 * p * d_u : ℕ) : ℤ) - (Δ : ℤ)) ≤ ζ₁.orderTop := by
    dsimp [ζ₁]
    have h1 := wt_le_orderTop_mul (show wt (-((2 * p ^ 2 * d_u : ℕ) : ℤ)) ≤ A₁.orderTop by
      rw [orderTop_eq_wt_order hA₁_ne, hA₁_ord]) hr₁_ord
    have h2 := wt_le_orderTop_mul (show wt (-((p ^ 2 * d_y + 2 * p ^ 2 * d_u : ℕ) : ℤ)) ≤ A₂.orderTop by
      rw [orderTop_eq_wt_order hA₂_ne, hA₂_ord]) hr₀_ord
    have hnum : wt (-((p ^ 2 * d_y + 2 * p ^ 2 * d_u : ℕ) : ℤ) + -(Δ : ℤ)) ≤
        (A₁ * r₁ - A₂ * r₀).orderTop := by
      apply wt_le_orderTop_sub_same
      · have hd1 : d_y ≤ p ^ 2 * d_y := Nat.le_mul_of_pos_left d_y (by positivity)
        have hd1z : (d_y : ℤ) ≤ ((p ^ 2 * d_y : ℕ) : ℤ) := by exact_mod_cast hd1
        exact le_trans (wt_le_wt.mpr (by push_cast at hd1z ⊢; linarith only [hd1z])) h1
      · exact h2
    have hprod := wt_le_orderTop_mul hnum (by rw [hdet₂inv_ord])
    exact le_trans (wt_le_wt.mpr (by push_cast; linarith)) hprod
  have hζ₁p_ord : wt (((p ^ 2 * L : ℕ) : ℤ) + 1) ≤ (ζ₁ ^ p).orderTop := by
    have hpow := wt_le_orderTop_pow p hζ₁_ord
    refine le_trans (wt_le_wt.mpr ?_) hpow
    -- Need `p^2 * L + 1 ≤ 2 * p^2 * d_u - p * Δ`, i.e. `p * Δ + 1 ≤ p^2 * Δ`!
    have h2p2 : p ^ 2 * L + p ^ 2 * Δ = 2 * p ^ 2 * d_u := by
      calc p ^ 2 * L + p ^ 2 * Δ = p ^ 2 * (L + Δ) := by ring
        _ = p ^ 2 * (2 * d_u) := by rw [hΔ_eq]
        _ = 2 * p ^ 2 * d_u := by ring
    have hp_lt_p2 : p + 1 ≤ p ^ 2 := by nlinarith only [hp2, hp_sq]
    have hgap : p * Δ + 1 ≤ p ^ 2 * Δ := by nlinarith only [hp_lt_p2, hΔ_pos]
    have hnat : p ^ 2 * L + 1 + p * Δ ≤ 2 * p ^ 2 * d_u := by linarith only [h2p2, hgap]
    have hint : (((p ^ 2 * L + 1 + p * Δ : ℕ) : ℤ)) ≤ (((2 * p ^ 2 * d_u : ℕ) : ℤ)) := by
      exact_mod_cast hnat
    have hmul : (p : ℤ) * (((2 * p * d_u : ℕ) : ℤ) - (Δ : ℤ)) =
        (((2 * p ^ 2 * d_u : ℕ) : ℤ)) - ((p * Δ : ℕ) : ℤ) := by
      push_cast; ring
    rw [hmul]; push_cast at hint ⊢; linarith
  have hζ₂p2_ordTop : (ζ₂ ^ (p ^ 2)).orderTop = wt ((p ^ 2 * L : ℕ) : ℤ) := by
    dsimp only [ζ₂]
    rw [HahnSeries.single_pow, one_pow, orderTop_single_wt one_ne_zero, nsmul_eq_mul]
    exact congrArg wt (by push_cast; ring)
  have hζs_ordTop : ζ_s.orderTop = wt ((p ^ 2 * L : ℕ) : ℤ) := by
    dsimp [ζ_s]
    rw [add_comm]
    exact orderTop_add_eq_wt_of_lt hζ₂p2_ordTop (wt_le_orderTop_add_same hζ₀_ord hζ₁p_ord)
  obtain ⟨hζs_ne, hζs_ord⟩ := order_eq_of_orderTop_eq_wt hζs_ordTop
  -- Substep 1b: Lift `ζ_s` to level `p^4` and cancel `W_2` residuals via `w2_moore2_perturb_cancel`!
  let X_s : K p := A₁ * ζ_s
  have hXs_ne : X_s ≠ 0 := mul_ne_zero hA₁_ne hζs_ne
  have hXs_ord : X_s.order = -((p ^ 2 * Δ : ℕ) : ℤ) := by
    dsimp [X_s]; rw [order_mul hA₁_ne hζs_ne, hA₁_ord, hζs_ord]
    have h2p2 : p ^ 2 * L + p ^ 2 * Δ = 2 * p ^ 2 * d_u := by
      calc p ^ 2 * L + p ^ 2 * Δ = p ^ 2 * (L + Δ) := by ring
        _ = p ^ 2 * (2 * d_u) := by rw [hΔ_eq]
        _ = 2 * p ^ 2 * d_u := by ring
    have : (((p ^ 2 * L + p ^ 2 * Δ : ℕ) : ℤ)) = (((2 * p ^ 2 * d_u : ℕ) : ℤ)) :=
      congrArg Nat.cast h2p2
    push_cast at this ⊢; linarith
  let A_max : ℕ := p ^ 2 * d_y + p ^ 2 * Δ
  have hXs_bound : wt (-(A_max : ℤ)) ≤ X_s.orderTop := by
    rw [orderTop_eq_wt_order hXs_ne, hXs_ord, wt_le_wt]
    have : p ^ 2 * Δ ≤ A_max := Nat.le_add_left _ _
    omega
  have hA₂ζs_bound : wt (-(A_max : ℤ)) ≤ (A₂ * ζ_s).orderTop := by
    have hmul := wt_le_orderTop_mul
      (show wt (-((p ^ 2 * d_y : ℕ) : ℤ)) ≤ y₁.orderTop by
        dsimp [y₁]; rw [orderTop_pow_of_ne_zero hyb, hyb_ord, wt_le_wt]; push_cast; linarith)
      (show wt (-((p ^ 2 * Δ : ℕ) : ℤ)) ≤ X_s.orderTop by rw [orderTop_eq_wt_order hXs_ne, hXs_ord])
    have heq : A₂ * ζ_s = y₁ * X_s := by dsimp [A₂, X_s]; ring
    rw [heq]; exact le_trans (wt_le_wt.mpr (by dsimp [A_max]; linarith)) hmul
  obtain ⟨δ₁, hδ₁, hres1_s⟩ := w2Eq_residual_bound hXs_bound hβ₃ hγ₃ hA₁ζs_as
  obtain ⟨δ₂, hδ₂, hres2_s⟩ := w2Eq_residual_bound hA₂ζs_bound hβ₄ hγ₄ hA₂ζs_as
  let B_res : ℕ := (p - 1) * (A_max + B) + (A_max + B) / p + p * B
  let y₂ : K p := y_base ^ (p ^ 4)
  have hy₂_ne : y₂ ≠ 0 := pow_ne_zero _ hyb
  have hy₂_ord : y₂.order = -((p ^ 4 * d_y : ℕ) : ℤ) := by
    dsimp [y₂]; rw [order_pow_eq, hyb_ord]; push_cast; ring
  have hD_pos : 1 ≤ p ^ 4 * d_y := Nat.mul_pos (Nat.pow_pos hp) hdy
  let X₁ : K p := X_s ^ p
  have hX₁_ne : X₁ ≠ 0 := pow_ne_zero p hXs_ne
  have hX₁_ord : X₁.order = -((p ^ 3 * Δ : ℕ) : ℤ) := by
    dsimp [X₁]; rw [order_pow_eq, hXs_ord]; push_cast; ring
  have hU₁_pos : 1 ≤ p ^ 3 * Δ := Nat.mul_pos (Nat.pow_pos hp) hΔ_pos
  have hX₀_eq : X₁ ^ p = (u_base ^ (p ^ 4)) ^ 2 * ζ_s ^ (p ^ 2) := by
    have h1 : X₁ ^ p = (A₁ * ζ_s) ^ (p ^ 2) := by dsimp [X₁, X_s]; rw [← pow_mul, ← sq]
    rw [h1, mul_pow]
    congr 1
    dsimp [A₁, u₁]; rw [← pow_mul, ← pow_mul, ← pow_mul]
    congr 1; ring
  have hres1_b : W2Eq p (X₁ ^ p, 0) (w2Add p (β₃, γ₃) (0, δ₁)) := by
    have heq : X₁ ^ p = X_s ^ (p ^ 2) := by dsimp [X₁]; rw [← pow_mul, ← sq]
    rw [heq]
    have hf : W2Eq p (X_s ^ (p ^ 2), 0) (X_s, 0) := by
      simpa [zero_pow (Nat.pow_pos hp).ne'] using w2Eq_frob_pow (p := p) X_s 0 2
    exact w2Eq_trans hf hres1_s
  have hres2_b : W2Eq p (y₂ * X₁ ^ p, 0) (w2Add p (β₄, γ₄) (0, δ₂)) := by
    have hprod : y₂ * X₁ ^ p = (A₂ * ζ_s) ^ (p ^ 2) := by
      have heq : X₁ ^ p = (A₁ * ζ_s) ^ (p ^ 2) := by dsimp [X₁, X_s]; rw [← pow_mul, ← sq]
      have hy_pow : y₂ = y₁ ^ (p ^ 2) := by
        dsimp [y₂, y₁]; rw [← pow_mul, show p ^ 2 * p ^ 2 = p ^ 4 by ring]
      rw [heq, hy_pow, ← mul_pow]; dsimp only [A₂]; rw [mul_assoc]
    rw [hprod]
    have hf : W2Eq p ((A₂ * ζ_s) ^ (p ^ 2), 0) (A₂ * ζ_s, 0) := by
      simpa [zero_pow (Nat.pow_pos hp).ne'] using w2Eq_frob_pow (p := p) (A₂ * ζ_s) 0 2
    exact w2Eq_trans hf hres2_s
  -- Check both margins for `w2_moore2_perturb_cancel`!
  have hpB_bound : p * B_res ≤ (p * (p - 1) + 1) * (A_max + B) + p ^ 2 * B := by
    dsimp only [B_res]
    have hdiv : p * ((A_max + B) / p) ≤ A_max + B := Nat.mul_div_le (A_max + B) p
    have h1 : p * ((p - 1) * (A_max + B) + (A_max + B) / p + p * B) =
        p * (p - 1) * (A_max + B) + p * ((A_max + B) / p) + p ^ 2 * B := by
      nlinarith only [hp_sq]
    linarith only [h1, hdiv]
  have hmargin1 : p * B_res + p ^ 4 * d_y + 1 ≤ (p - 1) * (p * (p ^ 3 * Δ)) := by
    have hpp : p * (p ^ 3 * Δ) = p ^ 4 * Δ := by ring
    rw [hpp]
    have hcoeff : p * (p - 1) + 1 + 1 ≤ (p - 1) * p ^ 2 := prime_w2_coeff_margin1 hp2
    have hA_exp : (p * (p - 1) + 1) * (A_max + B) =
        (p * (p - 1) + 1) * (p ^ 2 * Δ) + (p * (p - 1) + 1) * (p ^ 2 * d_y + B) := by
      dsimp only [A_max]; ring
    have hlead : (p * (p - 1) + 1) * (p ^ 2 * Δ) + p ^ 2 * Δ ≤ (p - 1) * (p ^ 4 * Δ) := by
      have := Nat.mul_le_mul_right (p ^ 2 * Δ) hcoeff
      have hmul : (p - 1) * p ^ 2 * (p ^ 2 * Δ) = (p - 1) * (p ^ 4 * Δ) := by ring
      linarith only [this, hmul]
    have hover : (p * (p - 1) + 1) * (p ^ 2 * d_y + B) + p ^ 2 * B + p ^ 4 * d_y + 1 ≤ p ^ 2 * Δ := by
      have h1 : p * (p - 1) + 1 ≤ p ^ 2 := prime_p_mul_pred_add_one_le_sq hp2
      have h2 : (p * (p - 1) + 1) * (p ^ 2 * d_y + B) ≤ p ^ 2 * (p ^ 2 * d_y + B) :=
        Nat.mul_le_mul_right _ h1
      have h3 : p ^ 2 * (p ^ 2 * d_y + B) = p ^ 4 * d_y + p ^ 2 * B := by ring
      have hp2_le_p6 : p ^ 2 ≤ p ^ 6 := Nat.pow_le_pow_right hp (by omega)
      have hp4_le_p6 : p ^ 4 ≤ p ^ 6 := Nat.pow_le_pow_right hp (by omega)
      have hp6_pos : 1 ≤ p ^ 6 := Nat.one_le_pow 6 p hp
      have hbig : 32 * p ^ 6 * (d_y + B + 1) ≤ p ^ 2 * Δ := by
        have := Nat.mul_le_mul_left (p ^ 2) hΔ_big
        have hm : p ^ 2 * (32 * p ^ 4 * (d_y + B + 1)) = 32 * p ^ 6 * (d_y + B + 1) := by ring
        linarith only [this, hm]
      have hbig_exp : 32 * p ^ 6 * (d_y + B + 1) =
          32 * (p ^ 6 * d_y) + 32 * (p ^ 6 * B) + 32 * p ^ 6 := by ring
      have hd1 : p ^ 4 * d_y ≤ p ^ 6 * d_y := Nat.mul_le_mul_right d_y hp4_le_p6
      have hB1 : p ^ 2 * B ≤ p ^ 6 * B := Nat.mul_le_mul_right B hp2_le_p6
      linarith only [h2, h3, hbig, hbig_exp, hd1, hB1, hp6_pos,
        Nat.zero_le (p ^ 6 * d_y), Nat.zero_le (p ^ 6 * B)]
    linarith only [hpB_bound, hA_exp, hlead, hover]
  have hmargin2 : 3 ≤ p → 2 * p * B_res + p * (p ^ 4 * d_y) + 1 ≤ p * (p * (p ^ 3 * Δ)) := by
    intro hp3
    have hpp : p * (p * (p ^ 3 * Δ)) = p ^ 5 * Δ := by ring
    rw [hpp]
    have h2pB : 2 * p * B_res ≤ 2 * (p * (p - 1) + 1) * (A_max + B) + 2 * p ^ 2 * B := by
      linarith only [hpB_bound]
    have hcoeff : 2 * (p * (p - 1) + 1) + p ^ 2 ≤ p ^ 3 := prime_w2_coeff_margin2 hp3
    have hA_exp : 2 * (p * (p - 1) + 1) * (A_max + B) =
        2 * (p * (p - 1) + 1) * (p ^ 2 * Δ) + 2 * (p * (p - 1) + 1) * (p ^ 2 * d_y + B) := by
      dsimp only [A_max]; ring
    have hlead : 2 * (p * (p - 1) + 1) * (p ^ 2 * Δ) + p ^ 4 * Δ ≤ p ^ 5 * Δ := by
      have := Nat.mul_le_mul_right (p ^ 2 * Δ) hcoeff
      have h1 : p ^ 2 * (p ^ 2 * Δ) = p ^ 4 * Δ := by ring
      have h2 : p ^ 3 * (p ^ 2 * Δ) = p ^ 5 * Δ := by ring
      linarith only [this, h1, h2]
    have hover : 2 * (p * (p - 1) + 1) * (p ^ 2 * d_y + B) + 2 * p ^ 2 * B + p * (p ^ 4 * d_y) + 1 ≤
        p ^ 4 * Δ := by
      have h1 : p * (p - 1) + 1 ≤ p ^ 2 := prime_p_mul_pred_add_one_le_sq hp2
      have h2 : 2 * (p * (p - 1) + 1) * (p ^ 2 * d_y + B) ≤ 2 * p ^ 2 * (p ^ 2 * d_y + B) :=
        Nat.mul_le_mul_right _ (by omega)
      have h3 : 2 * p ^ 2 * (p ^ 2 * d_y + B) = 2 * (p ^ 4 * d_y) + 2 * (p ^ 2 * B) := by ring
      have hp4_le_p8 : p ^ 4 ≤ p ^ 8 := Nat.pow_le_pow_right hp (by omega)
      have hp2_le_p8 : p ^ 2 ≤ p ^ 8 := Nat.pow_le_pow_right hp (by omega)
      have hp5_le_p8 : p * p ^ 4 ≤ p ^ 8 := by
        have : p * p ^ 4 = p ^ 5 := by ring
        rw [this]; exact Nat.pow_le_pow_right hp (by omega)
      have hp8_pos : 1 ≤ p ^ 8 := Nat.one_le_pow 8 p hp
      have hbig : 32 * p ^ 8 * (d_y + B + 1) ≤ p ^ 4 * Δ := by
        have := Nat.mul_le_mul_left (p ^ 4) hΔ_big
        have hm : p ^ 4 * (32 * p ^ 4 * (d_y + B + 1)) = 32 * p ^ 8 * (d_y + B + 1) := by ring
        linarith only [this, hm]
      have hbig_exp : 32 * p ^ 8 * (d_y + B + 1) =
          32 * (p ^ 8 * d_y) + 32 * (p ^ 8 * B) + 32 * p ^ 8 := by ring
      have hd1 : p ^ 4 * d_y ≤ p ^ 8 * d_y := Nat.mul_le_mul_right d_y hp4_le_p8
      have hd2 : p * (p ^ 4 * d_y) ≤ p ^ 8 * d_y := by
        have : p * (p ^ 4 * d_y) = (p * p ^ 4) * d_y := by ring
        rw [this]; exact Nat.mul_le_mul_right d_y hp5_le_p8
      have hB1 : p ^ 2 * B ≤ p ^ 8 * B := Nat.mul_le_mul_right B hp2_le_p8
      linarith only [h2, h3, hbig, hbig_exp, hd1, hd2, hB1, hp8_pos,
        Nat.zero_le (p ^ 8 * d_y), Nat.zero_le (p ^ 8 * B)]
    linarith only [h2pB, hA_exp, hlead, hover]
  obtain ⟨e_u, heu_ord, hw2_1, hw2_2⟩ :=
    w2_moore2_perturb_cancel hD_pos hy₂_ne hy₂_ord hU₁_pos hX₁_ne hX₁_ord hδ₁ hδ₂
      hres1_b hres2_b hmargin1 hmargin2
  let u₂sq : K p := (u_base ^ (p ^ 4)) ^ 2
  have hu₂sq_ne : u₂sq ≠ 0 := pow_ne_zero 2 (pow_ne_zero _ hub)
  have hu₂sq_ord : u₂sq.order = -((2 * p ^ 4 * d_u : ℕ) : ℤ) := by
    dsimp [u₂sq]; rw [order_pow_eq, order_pow_eq, hub_ord]; push_cast; ring
  let ζ : K p := ζ_s ^ (p ^ 2) + e_u * u₂sq⁻¹
  have hu₂sq_ζ : u₂sq * ζ = X₁ ^ p + e_u := by
    dsimp [ζ]; rw [mul_add, ← hX₀_eq, ← mul_assoc, mul_comm u₂sq e_u, mul_assoc,
      mul_inv_cancel₀ hu₂sq_ne, mul_one]
  have hζ_ordTop : ζ.orderTop = wt ((p ^ 4 * L : ℕ) : ℤ) := by
    dsimp only [ζ]
    apply orderTop_add_eq_wt_of_lt
    · rw [orderTop_pow_of_ne_zero hζs_ne, hζs_ord]; congr 1; push_cast; ring
    · have heu_pos : wt 1 ≤ e_u.orderTop := by
        refine le_trans (wt_le_wt.mpr ?_) heu_ord
        have hve1 : p * B_res + 1 ≤ (p - 1) * (p * (p ^ 3 * Δ)) := by
          linarith only [hmargin1, Nat.zero_le (p ^ 4 * d_y)]
        have hve1z : ((p * B_res + 1 : ℕ) : ℤ) ≤ (((p - 1) * (p * (p ^ 3 * Δ)) : ℕ) : ℤ) :=
          Int.ofNat_le.mpr hve1
        have hcast : ((p * B_res + 1 : ℕ) : ℤ) = ((p * B_res : ℕ) : ℤ) + 1 := by push_cast; ring
        linarith only [hve1z, hcast]
      have hmul := wt_le_orderTop_mul heu_pos (show wt ((2 * p ^ 4 * d_u : ℕ) : ℤ) ≤ (u₂sq⁻¹).orderTop by
        rw [orderTop_inv_eq hu₂sq_ne, hu₂sq_ord, neg_neg])
      refine le_trans (wt_le_wt.mpr ?_) hmul
      have hlt : p ^ 4 * L ≤ 2 * p ^ 4 * d_u := by
        have := Nat.mul_le_mul_left (p ^ 4) (le_of_lt hL_lt_2du)
        linarith only [this]
      omega
  obtain ⟨hζ_ne, hζ_ord⟩ := order_eq_of_orderTop_eq_wt hζ_ordTop
  refine ⟨ζ, hζ_ne, hζ_ord, ?_, ?_⟩
  · change W2Eq p (u₂sq * ζ, 0) (β₃, γ₃); rw [hu₂sq_ζ]; exact hw2_1
  · have : y_base ^ (p ^ 4) * (u_base ^ (p ^ 4)) ^ 2 * ζ = y₂ * (u₂sq * ζ) := by
      dsimp [y₂, u₂sq]; ring
    rw [this, hu₂sq_ζ]; exact hw2_2

/-- **Step 2 of `W_2` Two-Scale Decoupling (Defeating Mariana's `#29` Giant Mixed Pole `S_1(w₀, η)`)**:
Given `ζ ≠ 0` of exact positive valuation `p^4 * L`, sets `w₀ = (ζ^{p^4})⁻¹ = (ζ^{-p^2})^{p^2}` and
lifts BOTH `w₀` and `η^{(1)} = η_small^{p^2}` into `K^{p^2}` so the giant mixed pole `S_1(w₀, η^{(1)})`
inherits a collapsed `K^{p^2}` Swan conductor, then annihilates BOTH `W_2` residuals with a
positive-valuation `η^{(2)}` via `w2_moore2_perturb_cancel`! -/
private lemma w2_twoscale_step2
    {y_base ζ : K p} {d_y d_u B : ℕ}
    (hdy : 1 ≤ d_y) (hyb : y_base ≠ 0) (hyb_ord : y_base.order = -(d_y : ℤ))
    (hdu_large : 64 * p ^ 5 * (d_y + B + 1) ≤ d_u)
    (hζ_ne : ζ ≠ 0) (hζ_ord : ζ.order = ((p ^ 4 * ((4 * p - 1) * d_u / (2 * p)) : ℕ) : ℤ))
    {β₁ γ₁ β₂ γ₂ : K p}
    (hβ₁ : wt (-(B : ℤ)) ≤ β₁.orderTop) (hγ₁ : wt (-(B : ℤ)) ≤ γ₁.orderTop)
    (hβ₂ : wt (-(B : ℤ)) ≤ β₂.orderTop) (hγ₂ : wt (-(B : ℤ)) ≤ γ₂.orderTop) :
    let L : ℕ := (4 * p - 1) * d_u / (2 * p)
    ∃ η : K p,
      wt (-((p ^ 3 * (B + p ^ 4 * d_y + p ^ 4 * L) : ℕ) : ℤ)) ≤ η.orderTop ∧
      W2Eq p ((ζ ^ (p ^ 4))⁻¹ + η, 0) (β₁, γ₁) ∧
      W2Eq p (y_base ^ (p ^ 8) * ((ζ ^ (p ^ 4))⁻¹ + η), 0) (β₂, γ₂) := by
  intro L
  change ζ.order = ((p ^ 4 * L : ℕ) : ℤ) at hζ_ord
  have hp : 0 < p := prime_pos (p := p)
  have hp1 : 1 < p := prime_one_lt (p := p)
  have hp2 : 2 ≤ p := hp1
  have hp_sq : p * p = p ^ 2 := (sq p).symm
  have h2p_pos : 0 < 2 * p := by omega
  have hL_ge_du : d_u ≤ L := by
    have hdiv : 2 * p * L + ((4 * p - 1) * d_u) % (2 * p) = (4 * p - 1) * d_u :=
      Nat.div_add_mod ((4 * p - 1) * d_u) (2 * p)
    have hmod := Nat.mod_lt ((4 * p - 1) * d_u) h2p_pos
    have h1 : 2 * p * d_u + 2 * p ≤ (4 * p - 1) * d_u := by
      have h2p_le_du : 2 * p ≤ d_u := by
        have : p ≤ p ^ 5 := by
          calc p = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ 5 := Nat.pow_le_pow_right hp (by omega)
        nlinarith only [hdu_large, this]
      have h4m1 : (4 * p - 1) * d_u + d_u = 4 * p * d_u := by
        have : (4 * p - 1) + 1 = 4 * p := by omega
        calc (4 * p - 1) * d_u + d_u = ((4 * p - 1) + 1) * d_u := by ring
          _ = 4 * p * d_u := by rw [this]
      have h2du : 2 * d_u ≤ 2 * p * d_u := Nat.mul_le_mul_right d_u (by omega)
      linarith only [h4m1, h2du, h2p_le_du]
    have hmul : 2 * p * d_u ≤ 2 * p * L := by linarith only [hdiv, hmod, h1]
    exact Nat.le_of_mul_le_mul_left hmul h2p_pos
  have hL_big : 64 * p ^ 5 * (d_y + B + 1) ≤ L := le_trans hdu_large hL_ge_du
  have hL_pos : 1 ≤ L := by
    have : 1 ≤ p ^ 5 := Nat.one_le_pow 5 p hp
    nlinarith only [hL_big, this]
  -- Substep 2a: 2-column Moore at level `p^6` for `η_small`
  let y₄ : K p := y_base ^ (p ^ 4)
  let y₅ : K p := y_base ^ (p ^ 5)
  let y₆ : K p := y_base ^ (p ^ 6)
  have hy₅_ne : y₅ ≠ 0 := pow_ne_zero _ hyb
  have hy₆_ne : y₆ ≠ 0 := pow_ne_zero _ hyb
  have hy₅_ord : y₅.order = -((p ^ 5 * d_y : ℕ) : ℤ) := by
    dsimp [y₅]; rw [order_pow_eq, hyb_ord]; push_cast; ring
  have hy₆_ord : y₆.order = -((p ^ 6 * d_y : ℕ) : ℤ) := by
    dsimp [y₆]; rw [order_pow_eq, hyb_ord]; push_cast; ring
  let det₁ : K p := y₅ - y₆
  have hdet₁_eq : det₁ = 1 * y₅ - 1 * y₆ := by dsimp [det₁]; ring
  have hp5_lt_p6 : p ^ 5 + 1 ≤ p ^ 6 := by
    have : p ^ 5 * p = p ^ 6 := by ring
    have : 1 ≤ p ^ 5 := Nat.one_le_pow 5 p hp
    nlinarith
  have hdet₁_ordTop : det₁.orderTop = wt (-((p ^ 6 * d_y : ℕ) : ℤ)) := by
    dsimp only [det₁]
    rw [sub_eq_add_neg, add_comm]
    apply orderTop_add_eq_wt_of_lt
    · rw [orderTop_neg, orderTop_eq_wt_order hy₆_ne, hy₆_ord]
    · rw [orderTop_eq_wt_order hy₅_ne, hy₅_ord, wt_le_wt]
      have : p ^ 5 * d_y + 1 ≤ p ^ 6 * d_y := by nlinarith
      omega
  obtain ⟨hdet₁_ne, hdet₁_ord⟩ := order_eq_of_orderTop_eq_wt hdet₁_ordTop
  have hdet₁inv_ord : (det₁⁻¹).orderTop = wt ((p ^ 6 * d_y : ℕ) : ℤ) := by
    rw [orderTop_inv_eq hdet₁_ne, hdet₁_ord, neg_neg]
  let g₀ : K p := β₁ - ζ⁻¹
  let g₁ : K p := β₂ - y₄ * ζ⁻¹
  let α₀ : K p := (y₅ * g₀ - g₁) * det₁⁻¹
  let α₁ : K p := (g₁ - y₆ * g₀) * det₁⁻¹
  let η_s : K p := α₀ + α₁ ^ p
  have hstep2a_eq1 : α₀ + α₁ = g₀ := by
    have h := cramer2_w2_solve1 (a := 1) (b := 1) (c := y₆) (d := y₅) (r₀ := g₀) (r₁ := g₁)
      hdet₁_eq hdet₁_ne
    simpa [α₀, α₁] using h
  have hstep2a_eq2 : y₆ * α₀ + y₅ * α₁ = g₁ := by
    have h := cramer2_w2_solve2 (a := 1) (b := 1) (c := y₆) (d := y₅) (r₀ := g₀) (r₁ := g₁)
      hdet₁_eq hdet₁_ne
    simpa [α₀, α₁] using h
  have hηs_as1 : ASEq p η_s g₀ := by
    dsimp [η_s]; rw [← hstep2a_eq1]; exact asEq_add (asEq_refl α₀) (asEq_pow_p α₁)
  have hηs_as2 : ASEq p (y₆ * η_s) g₁ := by
    have hy5p : y₅ ^ p = y₆ := by
      dsimp [y₅, y₆]; rw [← pow_mul, show p ^ 5 * p = p ^ 6 by ring]
    have hsplit : y₆ * η_s = y₆ * α₀ + (y₅ * α₁) ^ p := by
      calc y₆ * η_s = y₆ * α₀ + y₆ * α₁ ^ p := by dsimp [η_s]; ring
        _ = y₆ * α₀ + (y₅ * α₁) ^ p := by rw [mul_pow y₅ α₁ p, hy5p]
    rw [hsplit, ← hstep2a_eq2]
    exact asEq_add (asEq_refl _) (asEq_pow_p _)
  have hζinv_ordTop : (ζ⁻¹).orderTop = wt (-((p ^ 4 * L : ℕ) : ℤ)) := by
    rw [orderTop_inv_eq hζ_ne, hζ_ord]
  have hy₄_ordTop : y₄.orderTop = wt (-((p ^ 4 * d_y : ℕ) : ℤ)) := by
    dsimp [y₄]; rw [orderTop_pow_of_ne_zero hyb, hyb_ord]; congr 1; push_cast; ring
  have hg₀_ord : wt (-((B + p ^ 4 * L : ℕ) : ℤ)) ≤ g₀.orderTop := by
    apply wt_le_orderTop_sub_same
    · exact le_trans (wt_le_wt.mpr (by omega)) hβ₁
    · rw [hζinv_ordTop, wt_le_wt]; omega
  have hg₁_ord : wt (-((B + p ^ 4 * d_y + p ^ 4 * L : ℕ) : ℤ)) ≤ g₁.orderTop := by
    apply wt_le_orderTop_sub_same
    · exact le_trans (wt_le_wt.mpr (by omega)) hβ₂
    · have hmul := wt_le_orderTop_mul (by rw [hy₄_ordTop]) (by rw [hζinv_ordTop])
      exact le_trans (wt_le_wt.mpr (by push_cast; linarith)) hmul
  have hp4_le_p5 : p ^ 4 ≤ p ^ 5 := Nat.pow_le_pow_right hp (by omega)
  have hp5_le_p6 : p ^ 5 ≤ p ^ 6 := Nat.pow_le_pow_right hp (by omega)
  have hp4_le_p6 : p ^ 4 ≤ p ^ 6 := Nat.pow_le_pow_right hp (by omega)
  have hα₀_ord : wt (-((B + p ^ 4 * d_y + p ^ 4 * L : ℕ) : ℤ)) ≤ α₀.orderTop := by
    dsimp [α₀]
    have h1 := wt_le_orderTop_mul (show wt (-((p ^ 5 * d_y : ℕ) : ℤ)) ≤ y₅.orderTop by
      rw [orderTop_eq_wt_order hy₅_ne, hy₅_ord]) hg₀_ord
    have hnum : wt (-((p ^ 5 * d_y + B + p ^ 4 * L : ℕ) : ℤ)) ≤ (y₅ * g₀ - g₁).orderTop := by
      apply wt_le_orderTop_sub_same
      · exact le_trans (wt_le_wt.mpr (by push_cast; linarith)) h1
      · have hle : ((p ^ 4 * d_y : ℕ) : ℤ) ≤ ((p ^ 5 * d_y : ℕ) : ℤ) :=
          Int.ofNat_le.mpr (Nat.mul_le_mul_right d_y hp4_le_p5)
        exact le_trans (wt_le_wt.mpr (by push_cast at hle ⊢; linarith only [hle])) hg₁_ord
    have hprod := wt_le_orderTop_mul hnum (by rw [hdet₁inv_ord])
    have hle : ((p ^ 5 * d_y : ℕ) : ℤ) ≤ ((p ^ 6 * d_y : ℕ) : ℤ) :=
      Int.ofNat_le.mpr (Nat.mul_le_mul_right d_y hp5_le_p6)
    have hnn : (0 : ℤ) ≤ (p : ℤ) ^ 4 * (d_y : ℤ) := by positivity
    exact le_trans (wt_le_wt.mpr (by push_cast at hle ⊢; linarith only [hle, hnn])) hprod
  have hα₁_ord : wt (-((B + p ^ 4 * d_y + p ^ 4 * L : ℕ) : ℤ)) ≤ α₁.orderTop := by
    dsimp [α₁]
    have h1 := wt_le_orderTop_mul (show wt (-((p ^ 6 * d_y : ℕ) : ℤ)) ≤ y₆.orderTop by
      rw [orderTop_eq_wt_order hy₆_ne, hy₆_ord]) hg₀_ord
    have hnum : wt (-((p ^ 6 * d_y + B + p ^ 4 * L : ℕ) : ℤ)) ≤ (g₁ - y₆ * g₀).orderTop := by
      apply wt_le_orderTop_sub_same
      · have hle : ((p ^ 4 * d_y : ℕ) : ℤ) ≤ ((p ^ 6 * d_y : ℕ) : ℤ) :=
          Int.ofNat_le.mpr (Nat.mul_le_mul_right d_y hp4_le_p6)
        exact le_trans (wt_le_wt.mpr (by push_cast at hle ⊢; linarith only [hle])) hg₁_ord
      · exact le_trans (wt_le_wt.mpr (by push_cast; linarith)) h1
    have hprod := wt_le_orderTop_mul hnum (by rw [hdet₁inv_ord])
    have hnn : (0 : ℤ) ≤ (p : ℤ) ^ 4 * (d_y : ℤ) := by positivity
    exact le_trans (wt_le_wt.mpr (by push_cast; linarith only [hnn])) hprod
  have hηs_ord : wt (-((p * (B + p ^ 4 * d_y + p ^ 4 * L) : ℕ) : ℤ)) ≤ η_s.orderTop := by
    apply wt_le_orderTop_add_same
    · have : B + p ^ 4 * d_y + p ^ 4 * L ≤ p * (B + p ^ 4 * d_y + p ^ 4 * L) :=
        Nat.le_mul_of_pos_left _ hp
      exact le_trans (wt_le_wt.mpr (by omega)) hα₀_ord
    · have hpow := wt_le_orderTop_pow p hα₁_ord
      have : (p : ℤ) * -((B + p ^ 4 * d_y + p ^ 4 * L : ℕ) : ℤ) =
          -((p * (B + p ^ 4 * d_y + p ^ 4 * L) : ℕ) : ℤ) := by push_cast; ring
      rwa [this] at hpow
  -- Substep 2b: Form `w₁_base = (ζ^{p^2})⁻¹ + η_s`, lift by `p^2` into `K^{p^2}`, and cancel `W_2`!
  let w₀_b : K p := (ζ ^ (p ^ 2))⁻¹
  let w₁_b : K p := w₀_b + η_s
  have hw₀b_ne : w₀_b ≠ 0 := inv_ne_zero (pow_ne_zero _ hζ_ne)
  have hw₀b_ord : w₀_b.order = -((p ^ 6 * L : ℕ) : ℤ) := by
    dsimp [w₀_b]; rw [order_inv_eq (pow_ne_zero _ hζ_ne), order_pow_eq, hζ_ord]
    push_cast; ring
  have hw₁b_ordTop : w₁_b.orderTop = wt (-((p ^ 6 * L : ℕ) : ℤ)) := by
    dsimp only [w₁_b]
    apply orderTop_add_eq_wt_of_lt (by rw [orderTop_eq_wt_order hw₀b_ne, hw₀b_ord])
    refine le_trans (wt_le_wt.mpr ?_) hηs_ord
    have hnat : p * (B + p ^ 4 * d_y + p ^ 4 * L) + 1 ≤ p ^ 6 * L := by
      have hexp : p * (B + p ^ 4 * d_y + p ^ 4 * L) = p * B + p ^ 5 * d_y + p ^ 5 * L := by ring
      have hp5_le : p ^ 5 * L + p ^ 5 * L ≤ p ^ 6 * L := by
        have : 2 * p ^ 5 ≤ p ^ 6 := by
          have : 2 * p ^ 5 ≤ p * p ^ 5 := Nat.mul_le_mul_right (p ^ 5) hp2
          simpa [pow_succ'] using this
        have := Nat.mul_le_mul_right L this
        linarith only [this]
      have hsmall : p * B + p ^ 5 * d_y + 1 ≤ p ^ 5 * L := by
        have hp_le_p5 : p ≤ p ^ 5 := by
          calc p = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ 5 := Nat.pow_le_pow_right hp (by omega)
        have hB1 : p * B ≤ p ^ 5 * B := Nat.mul_le_mul_right B hp_le_p5
        have hp5_pos : 1 ≤ p ^ 5 := Nat.one_le_pow 5 p hp
        have hbig : p ^ 5 * (d_y + B + 1) ≤ p ^ 5 * L :=
          Nat.mul_le_mul_left (p ^ 5) (by
            have : 1 ≤ p ^ 5 := hp5_pos
            nlinarith only [hL_big, this])
        have hbig_exp : p ^ 5 * (d_y + B + 1) = p ^ 5 * d_y + p ^ 5 * B + p ^ 5 := by ring
        linarith only [hB1, hp5_pos, hbig, hbig_exp]
      linarith only [hexp, hp5_le, hsmall]
    have hint : (((p * (B + p ^ 4 * d_y + p ^ 4 * L) + 1 : ℕ) : ℤ)) ≤ (((p ^ 6 * L : ℕ) : ℤ)) := by
      exact_mod_cast hnat
    omega
  obtain ⟨hw₁b_ne, hw₁b_ord⟩ := order_eq_of_orderTop_eq_wt hw₁b_ordTop
  have hw₁b_as1 : ASEq p w₁_b β₁ := by
    have hw₀b_as : ASEq p w₀_b ζ⁻¹ := by
      dsimp [w₀_b]; rw [← inv_pow]; exact asEq_pow_p_pow ζ⁻¹ 2
    have hsum : ζ⁻¹ + g₀ = β₁ := by dsimp [g₀]; ring
    dsimp [w₁_b]; rw [← hsum]
    exact asEq_add hw₀b_as hηs_as1
  have hw₁b_as2 : ASEq p (y₆ * w₁_b) β₂ := by
    have hyw₀b_as : ASEq p (y₆ * w₀_b) (y₄ * ζ⁻¹) := by
      have : y₆ * w₀_b = (y₄ * ζ⁻¹) ^ (p ^ 2) := by
        dsimp [y₆, y₄, w₀_b]; rw [mul_pow, inv_pow, ← pow_mul, show p ^ 4 * p ^ 2 = p ^ 6 by ring]
      rw [this]; exact asEq_pow_p_pow _ 2
    have hsum : y₄ * ζ⁻¹ + g₁ = β₂ := by dsimp [g₁]; ring
    dsimp [w₁_b]; rw [mul_add, ← hsum]
    exact asEq_add hyw₀b_as hηs_as2
  let A_max : ℕ := p ^ 6 * d_y + p ^ 6 * L
  have hw₁b_bound : wt (-(A_max : ℤ)) ≤ w₁_b.orderTop := by
    rw [hw₁b_ordTop, wt_le_wt]
    have : p ^ 6 * L ≤ A_max := Nat.le_add_left _ _
    omega
  have hy₆w₁b_bound : wt (-(A_max : ℤ)) ≤ (y₆ * w₁_b).orderTop := by
    have hmul := wt_le_orderTop_mul (show wt (-((p ^ 6 * d_y : ℕ) : ℤ)) ≤ y₆.orderTop by
      rw [orderTop_eq_wt_order hy₆_ne, hy₆_ord]) (by rw [hw₁b_ordTop])
    exact le_trans (wt_le_wt.mpr (by dsimp [A_max]; linarith)) hmul
  obtain ⟨δ₁, hδ₁, hres1_b⟩ := w2Eq_residual_bound hw₁b_bound hβ₁ hγ₁ hw₁b_as1
  obtain ⟨δ₂, hδ₂, hres2_b⟩ := w2Eq_residual_bound hy₆w₁b_bound hβ₂ hγ₂ hw₁b_as2
  let B_res : ℕ := (p - 1) * (A_max + B) + (A_max + B) / p + p * B
  let y : K p := y_base ^ (p ^ 8)
  have hy_ne : y ≠ 0 := pow_ne_zero _ hyb
  have hy_ord : y.order = -((p ^ 8 * d_y : ℕ) : ℤ) := by
    dsimp [y]; rw [order_pow_eq, hyb_ord]; push_cast; ring
  have hD_pos : 1 ≤ p ^ 8 * d_y := Nat.mul_pos (Nat.pow_pos hp) hdy
  let X₁ : K p := w₁_b ^ p
  have hX₁_ne : X₁ ≠ 0 := pow_ne_zero p hw₁b_ne
  have hX₁_ord : X₁.order = -((p ^ 7 * L : ℕ) : ℤ) := by
    dsimp [X₁]; rw [order_pow_eq, hw₁b_ord]; push_cast; ring
  have hU₁_pos : 1 ≤ p ^ 7 * L := Nat.mul_pos (Nat.pow_pos hp) hL_pos
  have hX₀_eq : X₁ ^ p = (ζ ^ (p ^ 4))⁻¹ + η_s ^ (p ^ 2) := by
    have h1 : X₁ ^ p = (w₀_b + η_s) ^ (p ^ 2) := by dsimp [X₁, w₁_b]; rw [← pow_mul, ← sq]
    rw [h1, add_pow_char_pow]
    dsimp [w₀_b]; rw [inv_pow, ← pow_mul, show p ^ 2 * p ^ 2 = p ^ 4 by ring]
  have hres1_hi : W2Eq p (X₁ ^ p, 0) (w2Add p (β₁, γ₁) (0, δ₁)) := by
    have heq : X₁ ^ p = w₁_b ^ (p ^ 2) := by dsimp [X₁]; rw [← pow_mul, ← sq]
    rw [heq]
    have hf : W2Eq p (w₁_b ^ (p ^ 2), 0) (w₁_b, 0) := by
      simpa [zero_pow (Nat.pow_pos hp).ne'] using w2Eq_frob_pow (p := p) w₁_b 0 2
    exact w2Eq_trans hf hres1_b
  have hres2_hi : W2Eq p (y * X₁ ^ p, 0) (w2Add p (β₂, γ₂) (0, δ₂)) := by
    have hprod : y * X₁ ^ p = (y₆ * w₁_b) ^ (p ^ 2) := by
      have heq : X₁ ^ p = w₁_b ^ (p ^ 2) := by dsimp [X₁]; rw [← pow_mul, ← sq]
      rw [heq]; dsimp only [y, y₆]; rw [mul_pow, ← pow_mul, show p ^ 6 * p ^ 2 = p ^ 8 by ring]
    rw [hprod]
    have hf : W2Eq p ((y₆ * w₁_b) ^ (p ^ 2), 0) (y₆ * w₁_b, 0) := by
      simpa [zero_pow (Nat.pow_pos hp).ne'] using w2Eq_frob_pow (p := p) (y₆ * w₁_b) 0 2
    exact w2Eq_trans hf hres2_b
  -- Check both margins for `w2_moore2_perturb_cancel`!
  have hpB_bound : p * B_res ≤ (p * (p - 1) + 1) * (A_max + B) + p ^ 2 * B := by
    dsimp only [B_res]
    have hdiv : p * ((A_max + B) / p) ≤ A_max + B := Nat.mul_div_le (A_max + B) p
    have h1 : p * ((p - 1) * (A_max + B) + (A_max + B) / p + p * B) =
        p * (p - 1) * (A_max + B) + p * ((A_max + B) / p) + p ^ 2 * B := by
      nlinarith only [hp_sq]
    linarith only [h1, hdiv]
  have hmargin1 : p * B_res + p ^ 8 * d_y + 1 ≤ (p - 1) * (p * (p ^ 7 * L)) := by
    have hpp : p * (p ^ 7 * L) = p ^ 8 * L := by ring
    rw [hpp]
    have hcoeff : p * (p - 1) + 1 + 1 ≤ (p - 1) * p ^ 2 := prime_w2_coeff_margin1 hp2
    have hA_exp : (p * (p - 1) + 1) * (A_max + B) =
        (p * (p - 1) + 1) * (p ^ 6 * L) + (p * (p - 1) + 1) * (p ^ 6 * d_y + B) := by
      dsimp only [A_max]; ring
    have hlead : (p * (p - 1) + 1) * (p ^ 6 * L) + p ^ 6 * L ≤ (p - 1) * (p ^ 8 * L) := by
      have := Nat.mul_le_mul_right (p ^ 6 * L) hcoeff
      have hmul : (p - 1) * p ^ 2 * (p ^ 6 * L) = (p - 1) * (p ^ 8 * L) := by ring
      linarith only [this, hmul]
    have hover : (p * (p - 1) + 1) * (p ^ 6 * d_y + B) + p ^ 2 * B + p ^ 8 * d_y + 1 ≤ p ^ 6 * L := by
      have h1 : p * (p - 1) + 1 ≤ p ^ 2 := prime_p_mul_pred_add_one_le_sq hp2
      have h2 : (p * (p - 1) + 1) * (p ^ 6 * d_y + B) ≤ p ^ 2 * (p ^ 6 * d_y + B) :=
        Nat.mul_le_mul_right _ h1
      have h3 : p ^ 2 * (p ^ 6 * d_y + B) = p ^ 8 * d_y + p ^ 2 * B := by ring
      have hp8_le_p11 : p ^ 8 ≤ p ^ 11 := Nat.pow_le_pow_right hp (by omega)
      have hp2_le_p11 : p ^ 2 ≤ p ^ 11 := Nat.pow_le_pow_right hp (by omega)
      have hp11_pos : 1 ≤ p ^ 11 := Nat.one_le_pow 11 p hp
      have hbig : 64 * p ^ 11 * (d_y + B + 1) ≤ p ^ 6 * L := by
        have := Nat.mul_le_mul_left (p ^ 6) hL_big
        have hm : p ^ 6 * (64 * p ^ 5 * (d_y + B + 1)) = 64 * p ^ 11 * (d_y + B + 1) := by ring
        linarith only [this, hm]
      have hbig_exp : 64 * p ^ 11 * (d_y + B + 1) =
          64 * (p ^ 11 * d_y) + 64 * (p ^ 11 * B) + 64 * p ^ 11 := by ring
      have hd1 : p ^ 8 * d_y ≤ p ^ 11 * d_y := Nat.mul_le_mul_right d_y hp8_le_p11
      have hB1 : p ^ 2 * B ≤ p ^ 11 * B := Nat.mul_le_mul_right B hp2_le_p11
      linarith only [h2, h3, hbig, hbig_exp, hd1, hB1, hp11_pos,
        Nat.zero_le (p ^ 11 * d_y), Nat.zero_le (p ^ 11 * B)]
    linarith only [hpB_bound, hA_exp, hlead, hover]
  have hmargin2 : 3 ≤ p → 2 * p * B_res + p * (p ^ 8 * d_y) + 1 ≤ p * (p * (p ^ 7 * L)) := by
    intro hp3
    have hpp : p * (p * (p ^ 7 * L)) = p ^ 9 * L := by ring
    rw [hpp]
    have h2pB : 2 * p * B_res ≤ 2 * (p * (p - 1) + 1) * (A_max + B) + 2 * p ^ 2 * B := by
      linarith only [hpB_bound]
    have hcoeff : 2 * (p * (p - 1) + 1) + p ^ 2 ≤ p ^ 3 := prime_w2_coeff_margin2 hp3
    have hA_exp : 2 * (p * (p - 1) + 1) * (A_max + B) =
        2 * (p * (p - 1) + 1) * (p ^ 6 * L) + 2 * (p * (p - 1) + 1) * (p ^ 6 * d_y + B) := by
      dsimp only [A_max]; ring
    have hlead : 2 * (p * (p - 1) + 1) * (p ^ 6 * L) + p ^ 8 * L ≤ p ^ 9 * L := by
      have := Nat.mul_le_mul_right (p ^ 6 * L) hcoeff
      have h1 : p ^ 2 * (p ^ 6 * L) = p ^ 8 * L := by ring
      have h2 : p ^ 3 * (p ^ 6 * L) = p ^ 9 * L := by ring
      linarith only [this, h1, h2]
    have hover : 2 * (p * (p - 1) + 1) * (p ^ 6 * d_y + B) + 2 * p ^ 2 * B + p * (p ^ 8 * d_y) + 1 ≤
        p ^ 8 * L := by
      have h1 : p * (p - 1) + 1 ≤ p ^ 2 := prime_p_mul_pred_add_one_le_sq hp2
      have h2 : 2 * (p * (p - 1) + 1) * (p ^ 6 * d_y + B) ≤ 2 * p ^ 2 * (p ^ 6 * d_y + B) :=
        Nat.mul_le_mul_right _ (by omega)
      have h3 : 2 * p ^ 2 * (p ^ 6 * d_y + B) = 2 * (p ^ 8 * d_y) + 2 * (p ^ 2 * B) := by ring
      have hp8_le_p13 : p ^ 8 ≤ p ^ 13 := Nat.pow_le_pow_right hp (by omega)
      have hp2_le_p13 : p ^ 2 ≤ p ^ 13 := Nat.pow_le_pow_right hp (by omega)
      have hp9_le_p13 : p * p ^ 8 ≤ p ^ 13 := by
        have : p * p ^ 8 = p ^ 9 := by ring
        rw [this]; exact Nat.pow_le_pow_right hp (by omega)
      have hp13_pos : 1 ≤ p ^ 13 := Nat.one_le_pow 13 p hp
      have hbig : 64 * p ^ 13 * (d_y + B + 1) ≤ p ^ 8 * L := by
        have := Nat.mul_le_mul_left (p ^ 8) hL_big
        have hm : p ^ 8 * (64 * p ^ 5 * (d_y + B + 1)) = 64 * p ^ 13 * (d_y + B + 1) := by ring
        linarith only [this, hm]
      have hbig_exp : 64 * p ^ 13 * (d_y + B + 1) =
          64 * (p ^ 13 * d_y) + 64 * (p ^ 13 * B) + 64 * p ^ 13 := by ring
      have hd1 : p ^ 8 * d_y ≤ p ^ 13 * d_y := Nat.mul_le_mul_right d_y hp8_le_p13
      have hd2 : p * (p ^ 8 * d_y) ≤ p ^ 13 * d_y := by
        have : p * (p ^ 8 * d_y) = (p * p ^ 8) * d_y := by ring
        rw [this]; exact Nat.mul_le_mul_right d_y hp9_le_p13
      have hB1 : p ^ 2 * B ≤ p ^ 13 * B := Nat.mul_le_mul_right B hp2_le_p13
      linarith only [h2, h3, hbig, hbig_exp, hd1, hd2, hB1, hp13_pos,
        Nat.zero_le (p ^ 13 * d_y), Nat.zero_le (p ^ 13 * B)]
    linarith only [h2pB, hA_exp, hlead, hover]
  obtain ⟨η₂, hη₂_ord, hw2_1, hw2_2⟩ :=
    w2_moore2_perturb_cancel hD_pos hy_ne hy_ord hU₁_pos hX₁_ne hX₁_ord hδ₁ hδ₂
      hres1_hi hres2_hi hmargin1 hmargin2
  let η : K p := η_s ^ (p ^ 2) + η₂
  have hη_ord : wt (-((p ^ 3 * (B + p ^ 4 * d_y + p ^ 4 * L) : ℕ) : ℤ)) ≤ η.orderTop := by
    apply wt_le_orderTop_add_same
    · have hpow := wt_le_orderTop_pow (p ^ 2) hηs_ord
      refine le_trans (wt_le_wt.mpr ?_) hpow
      push_cast; ring_nf; rfl
    · refine le_trans (wt_le_wt.mpr ?_) hη₂_ord
      have hve1 : p * B_res + 1 ≤ (p - 1) * (p * (p ^ 7 * L)) := by
        linarith only [hmargin1, Nat.zero_le (p ^ 8 * d_y)]
      have hve1z : ((p * B_res + 1 : ℕ) : ℤ) ≤ (((p - 1) * (p * (p ^ 7 * L)) : ℕ) : ℤ) :=
        Int.ofNat_le.mpr hve1
      have hnn : (0 : ℤ) ≤ ((p ^ 3 * (B + p ^ 4 * d_y + p ^ 4 * L) : ℕ) : ℤ) := by positivity
      have hcast : ((p * B_res + 1 : ℕ) : ℤ) = ((p * B_res : ℕ) : ℤ) + 1 := by push_cast; ring
      linarith only [hve1z, hnn, hcast]
  have hw_eq : (ζ ^ (p ^ 4))⁻¹ + η = X₁ ^ p + η₂ := by
    rw [hX₀_eq]; dsimp [η]; ring
  refine ⟨η, hη_ord, ?_, ?_⟩
  · rw [hw_eq]; exact hw2_1
  · rw [hw_eq]; exact hw2_2

/-- **Theorem W2-4b (`W_2` Two-Scale Reciprocal-Linear Decoupling, ALL primes `p ≥ 2`)**:
For ANY `y = y_base^{p^8}` (depth `D = p^8 d_y`) and ANY outer commitment `u = u_base^{p^8}`
(depth `U = p^8 d_u`) with `d_u ≥ 64 * p^5 * (d_y + B + 1)`, and ANY four length-2 Witt targets
`(β₁, γ₁), (β₂, γ₂), (β₃, γ₃), (β₄, γ₄)` of pole depth `≤ B`, there exists a single `w ∈ K^×`
with `w.order < u.order` simultaneously solving ALL FOUR `W_2` equations:
- `(w, 0) ≡_2 (β₁, γ₁)`
- `(y * w, 0) ≡_2 (β₂, γ₂)`
- `(u^2 * w⁻¹, 0) ≡_2 (β₃, γ₃)`
- `(y * u^2 * w⁻¹, 0) ≡_2 (β₄, γ₄)`.

This directly resolves Mariana Vicaría's `#29` Witt-carry obstruction in the negative: despite
the giant mixed pole `S_1(w₀, η^{(1)})`, lifting BOTH `w₀` and `η^{(1)}` into `K^{p^2}` and
annihilating the collapsed Swan conductor with a positive-valuation `η^{(2)}` defeats all
4 Referee §5A spoofs simultaneously for every prime `p ≥ 2`! -/
theorem w2_twoscale_reciprocal_linear_decoupling
    {y_base u_base : K p} {d_y d_u B : ℕ}
    (hdy : 1 ≤ d_y) (hyb : y_base ≠ 0) (hyb_ord : y_base.order = -(d_y : ℤ))
    (hub : u_base ≠ 0) (hub_ord : u_base.order = -(d_u : ℤ))
    (hdu_large : 64 * p ^ 5 * (d_y + B + 1) ≤ d_u)
    {β₁ γ₁ β₂ γ₂ β₃ γ₃ β₄ γ₄ : K p}
    (hβ₁ : wt (-(B : ℤ)) ≤ β₁.orderTop) (hγ₁ : wt (-(B : ℤ)) ≤ γ₁.orderTop)
    (hβ₂ : wt (-(B : ℤ)) ≤ β₂.orderTop) (hγ₂ : wt (-(B : ℤ)) ≤ γ₂.orderTop)
    (hβ₃ : wt (-(B : ℤ)) ≤ β₃.orderTop) (hγ₃ : wt (-(B : ℤ)) ≤ γ₃.orderTop)
    (hβ₄ : wt (-(B : ℤ)) ≤ β₄.orderTop) (hγ₄ : wt (-(B : ℤ)) ≤ γ₄.orderTop) :
    ∃ w : K p, w ≠ 0 ∧ w.order < (u_base ^ (p ^ 8)).order ∧
      W2Eq p (w, 0) (β₁, γ₁) ∧
      W2Eq p (y_base ^ (p ^ 8) * w, 0) (β₂, γ₂) ∧
      W2Eq p ((u_base ^ (p ^ 8)) ^ 2 * w⁻¹, 0) (β₃, γ₃) ∧
      W2Eq p (y_base ^ (p ^ 8) * (u_base ^ (p ^ 8)) ^ 2 * w⁻¹, 0) (β₄, γ₄) := by
  have hp : 0 < p := prime_pos (p := p)
  have hp1 : 1 < p := prime_one_lt (p := p)
  have hp2 : 2 ≤ p := hp1
  have h2p_pos : 0 < 2 * p := by omega
  let L : ℕ := (4 * p - 1) * d_u / (2 * p)
  have hL_hi : 2 * p * L ≤ (4 * p - 1) * d_u := Nat.mul_div_le ((4 * p - 1) * d_u) (2 * p)
  have hL_lo : (4 * p - 1) * d_u < 2 * p * L + 2 * p := by
    have hdiv : 2 * p * L + ((4 * p - 1) * d_u) % (2 * p) = (4 * p - 1) * d_u :=
      Nat.div_add_mod ((4 * p - 1) * d_u) (2 * p)
    have hmod := Nat.mod_lt ((4 * p - 1) * d_u) h2p_pos
    linarith only [hdiv, hmod]
  have hL_lt_2du : L < 2 * d_u := by
    have : 2 * p * L < 2 * p * (2 * d_u) := by
      have h1 : (4 * p - 1) * d_u + d_u = 4 * p * d_u := by
        have : (4 * p - 1) + 1 = 4 * p := by omega
        calc (4 * p - 1) * d_u + d_u = ((4 * p - 1) + 1) * d_u := by ring
          _ = 4 * p * d_u := by rw [this]
      have hdu_pos : 0 < d_u := by
        have : 1 ≤ p ^ 5 := Nat.one_le_pow 5 p hp
        nlinarith only [hdu_large, this]
      linarith only [hL_hi, h1, hdu_pos]
    exact Nat.lt_of_mul_lt_mul_left this
  have hdu_lt_L : d_u < L := by
    have h1 : 2 * p * d_u + 2 * p + 2 * p ≤ (4 * p - 1) * d_u := by
      have h2p_le_du : 4 * p ≤ d_u := by
        have : p ≤ p ^ 5 := by
          calc p = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ 5 := Nat.pow_le_pow_right hp (by omega)
        nlinarith only [hdu_large, this]
      have h4m1 : (4 * p - 1) * d_u + d_u = 4 * p * d_u := by
        have : (4 * p - 1) + 1 = 4 * p := by omega
        calc (4 * p - 1) * d_u + d_u = ((4 * p - 1) + 1) * d_u := by ring
          _ = 4 * p * d_u := by rw [this]
      have h2du : 2 * d_u ≤ 2 * p * d_u := Nat.mul_le_mul_right d_u (by omega)
      linarith only [h4m1, h2du, h2p_le_du]
    have : 2 * p * d_u < 2 * p * L := by omega
    exact Nat.lt_of_mul_lt_mul_left this
  let Δ : ℕ := 2 * d_u - L
  have hΔ_eq : L + Δ = 2 * d_u := Nat.add_sub_of_le (le_of_lt hL_lt_2du)
  obtain ⟨ζ, hζ_ne, hζ_ord, hζ_w2_1, hζ_w2_2⟩ :=
    w2_twoscale_step1 hdy hyb hyb_ord hub hub_ord hdu_large hβ₃ hγ₃ hβ₄ hγ₄
  change ζ.order = ((p ^ 4 * L : ℕ) : ℤ) at hζ_ord
  obtain ⟨η, hη_ord, hw_eq1, hw_eq2⟩ :=
    w2_twoscale_step2 hdy hyb hyb_ord hdu_large hζ_ne hζ_ord hβ₁ hγ₁ hβ₂ hγ₂
  change wt (-((p ^ 3 * (B + p ^ 4 * d_y + p ^ 4 * L) : ℕ) : ℤ)) ≤ η.orderTop at hη_ord
  let y : K p := y_base ^ (p ^ 8)
  let u : K p := u_base ^ (p ^ 8)
  let w₀ : K p := (ζ ^ (p ^ 4))⁻¹
  let w : K p := w₀ + η
  have hw₀_ne : w₀ ≠ 0 := inv_ne_zero (pow_ne_zero _ hζ_ne)
  have hw₀_ord : w₀.order = -((p ^ 8 * L : ℕ) : ℤ) := by
    dsimp [w₀]; rw [order_inv_eq (pow_ne_zero _ hζ_ne), order_pow_eq, hζ_ord]
    push_cast; ring
  have hy_ne : y ≠ 0 := pow_ne_zero _ hyb
  have hu_ne : u ≠ 0 := pow_ne_zero _ hub
  have hy_ord : y.order = -((p ^ 8 * d_y : ℕ) : ℤ) := by
    dsimp [y]; rw [order_pow_eq, hyb_ord]; push_cast; ring
  have hu_ord : u.order = -((p ^ 8 * d_u : ℕ) : ℤ) := by
    dsimp [u]; rw [order_pow_eq, hub_ord]; push_cast; ring
  -- Master Step 3 arithmetic margin (ALL primes `p ≥ 2`!):
  -- `p^8 * d_y + 2 * p^8 * d_u + p^3 * (B + p^4 * d_y + p^4 * L) + (p - 1) * (p^8 * d_y + p^8 * Δ) + 1 ≤ 2 * p^8 * L`!
  have hmargin_step3 :
      p ^ 8 * d_y + 2 * p ^ 8 * d_u + p ^ 3 * (B + p ^ 4 * d_y + p ^ 4 * L) +
        (p - 1) * (p ^ 8 * d_y + p ^ 8 * Δ) + 1 ≤ 2 * p ^ 8 * L := by
    -- Multiply both sides by `2 * p` and eliminate `Δ = 2 * d_u - L`!
    -- Notice: `2 * p^8 * L - (p - 1) * p^8 * Δ - 2 * p^8 * d_u = (p + 1) * p^8 * L - 2 * p * p^8 * d_u`!
    have hcoeff_main : p + 1 ≤ 3 * p ^ 2 - 5 * p + 1 := by
      have hsq : p * p = p ^ 2 := (sq p).symm
      have : 6 * p ≤ 3 * p ^ 2 := by nlinarith only [hsq, hp2]
      omega
    have hstepA : (p + 1) * p ^ 8 * ((4 * p - 1) * d_u) ≤
        2 * p * ((p + 1) * p ^ 8 * L) + 2 * p * ((p + 1) * p ^ 8) := by
      have h1 := Nat.mul_le_mul_left ((p + 1) * p ^ 8) (le_of_lt hL_lo)
      have h2 : (p + 1) * p ^ 8 * (2 * p * L + 2 * p) =
          2 * p * ((p + 1) * p ^ 8 * L) + 2 * p * ((p + 1) * p ^ 8) := by ring
      linarith only [h1, h2]
    have hstepB : 2 * p * (p ^ 7 * L) ≤ p ^ 7 * ((4 * p - 1) * d_u) := by
      have h1 := Nat.mul_le_mul_left (p ^ 7) hL_hi
      have h2 : p ^ 7 * (2 * p * L) = 2 * p * (p ^ 7 * L) := by ring
      linarith only [h1, h2]
    -- Compute `(p + 1) * p * (4*p - 1) - 4 * p^3 - (4*p - 1) = 3 * p^2 - 5 * p + 1` (times `p^7 * d_u`)!
    have hnet_id :
        4 * p ^ 10 * d_u + p ^ 7 * ((4 * p - 1) * d_u) + (3 * p ^ 2 - 5 * p + 1) * (p ^ 7 * d_u) =
        (p + 1) * p ^ 8 * ((4 * p - 1) * d_u) := by
      have h1 : 4 * p - 1 + 1 = 4 * p := by omega
      have h2 : 5 * p ≤ 3 * p ^ 2 := by
        have hsq : p * p = p ^ 2 := (sq p).symm
        nlinarith only [hsq, hp2]
      zify [h2, (show 1 ≤ 4 * p by omega)]
      ring
    have hlead_net : p ^ 8 * d_u ≤ (3 * p ^ 2 - 5 * p + 1) * (p ^ 7 * d_u) := by
      have hp_le : p ≤ 3 * p ^ 2 - 5 * p + 1 := by omega
      have h1 := Nat.mul_le_mul_right (p ^ 7 * d_u) hp_le
      have h2 : p * (p ^ 7 * d_u) = p ^ 8 * d_u := by ring
      linarith only [h1, h2]
    -- Overhead bound: `2 * p * (p * p^8 * d_y + p^7 * d_y + p^3 * B + 1 + (p + 1) * p^8) ≤ p^8 * d_u`!
    have hover :
        2 * p * (p * (p ^ 8 * d_y) + p ^ 7 * d_y + p ^ 3 * B + 1 + (p + 1) * p ^ 8) ≤ p ^ 8 * d_u := by
      have hbig : 64 * p ^ 13 * (d_y + B + 1) ≤ p ^ 8 * d_u := by
        have h1 := Nat.mul_le_mul_left (p ^ 8) hdu_large
        have h2 : p ^ 8 * (64 * p ^ 5 * (d_y + B + 1)) = 64 * p ^ 13 * (d_y + B + 1) := by ring
        linarith only [h1, h2]
      have hbig_exp : 64 * p ^ 13 * (d_y + B + 1) =
          64 * (p ^ 13 * d_y) + 64 * (p ^ 13 * B) + 64 * p ^ 13 := by ring
      have hp10_le : p ^ 10 ≤ p ^ 13 := Nat.pow_le_pow_right hp (by omega)
      have hp8_le : p ^ 8 ≤ p ^ 13 := Nat.pow_le_pow_right hp (by omega)
      have hp4_le : p ^ 4 ≤ p ^ 13 := Nat.pow_le_pow_right hp (by omega)
      have hp_le : p ≤ p ^ 13 := by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ 13 := Nat.pow_le_pow_right hp (by omega)
      have h1 : 2 * p * (p * (p ^ 8 * d_y)) = 2 * (p ^ 10 * d_y) := by ring
      have h2 : 2 * p * (p ^ 7 * d_y) = 2 * (p ^ 8 * d_y) := by ring
      have h3 : 2 * p * (p ^ 3 * B) = 2 * (p ^ 4 * B) := by ring
      have h4 : 2 * p * ((p + 1) * p ^ 8) = 2 * p ^ 10 + 2 * (p ^ 8 * p) := by ring
      have hp9_le : p ^ 8 * p ≤ p ^ 13 := by
        have : p ^ 8 * p = p ^ 9 := by ring
        rw [this]; exact Nat.pow_le_pow_right hp (by omega)
      have hd1 : p ^ 10 * d_y ≤ p ^ 13 * d_y := Nat.mul_le_mul_right d_y hp10_le
      have hd2 : p ^ 8 * d_y ≤ p ^ 13 * d_y := Nat.mul_le_mul_right d_y hp8_le
      have hB1 : p ^ 4 * B ≤ p ^ 13 * B := Nat.mul_le_mul_right B hp4_le
      have hexp_lhs :
          2 * p * (p * (p ^ 8 * d_y) + p ^ 7 * d_y + p ^ 3 * B + 1 + (p + 1) * p ^ 8) =
          2 * p * (p * (p ^ 8 * d_y)) + 2 * p * (p ^ 7 * d_y) + 2 * p * (p ^ 3 * B) + 2 * p +
          2 * p * ((p + 1) * p ^ 8) := by ring
      linarith only [hexp_lhs, h1, h2, h3, h4, hd1, hd2, hB1, hp10_le, hp9_le, hp_le, hbig, hbig_exp,
        Nat.zero_le (p ^ 13 * d_y), Nat.zero_le (p ^ 13 * B), Nat.zero_le (p ^ 13)]
    -- Combine! First get `2 * p * (...) ≤ 2 * p * ((p + 1) * p^8 * L)`
    have h2p_comb :
        2 * p * (p * (p ^ 8 * d_y) + p ^ 7 * d_y + p ^ 3 * B + 1 + p ^ 7 * L + 2 * p * (p ^ 8 * d_u)) ≤
        2 * p * ((p + 1) * p ^ 8 * L) := by
      have h4p10 : 2 * p * (2 * p * (p ^ 8 * d_u)) = 4 * p ^ 10 * d_u := by ring
      have hdist1 :
          2 * p * (p * (p ^ 8 * d_y) + p ^ 7 * d_y + p ^ 3 * B + 1 + p ^ 7 * L + 2 * p * (p ^ 8 * d_u)) =
          2 * p * (p * (p ^ 8 * d_y) + p ^ 7 * d_y + p ^ 3 * B + 1) + 2 * p * (p ^ 7 * L) +
          2 * p * (2 * p * (p ^ 8 * d_u)) := by ring
      have hdist2 :
          2 * p * (p * (p ^ 8 * d_y) + p ^ 7 * d_y + p ^ 3 * B + 1 + (p + 1) * p ^ 8) =
          2 * p * (p * (p ^ 8 * d_y) + p ^ 7 * d_y + p ^ 3 * B + 1) + 2 * p * ((p + 1) * p ^ 8) := by
        ring
      linarith only [hstepA, hstepB, hnet_id, hlead_net, hover, h4p10, hdist1, hdist2]
    have hcancel := Nat.le_of_mul_le_mul_left h2p_comb h2p_pos
    -- Rewrite LHS of goal using `p^8 * Δ + p^8 * L = 2 * p^8 * d_u` and `(p - 1) + 1 = p`!
    have hpm1 : p - 1 + 1 = p := Nat.sub_add_cancel hp
    have hΔ_id : p ^ 8 * L + p ^ 8 * Δ = 2 * p ^ 8 * d_u := by
      calc p ^ 8 * L + p ^ 8 * Δ = p ^ 8 * (L + Δ) := by ring
        _ = p ^ 8 * (2 * d_u) := by rw [hΔ_eq]
        _ = 2 * p ^ 8 * d_u := by ring
    have hgoal_id :
        (p ^ 8 * d_y + 2 * p ^ 8 * d_u + p ^ 3 * (B + p ^ 4 * d_y + p ^ 4 * L) +
          (p - 1) * (p ^ 8 * d_y + p ^ 8 * Δ) + 1) + (p - 1) * (p ^ 8 * L) =
        p * (p ^ 8 * d_y) + p ^ 7 * d_y + p ^ 3 * B + 1 + p ^ 7 * L + 2 * p * (p ^ 8 * d_u) := by
      zify [(show 1 ≤ p by omega)]
      have hΔz : (p : ℤ) ^ 8 * (L : ℤ) + (p : ℤ) ^ 8 * (Δ : ℤ) = 2 * (p : ℤ) ^ 8 * (d_u : ℤ) := by
        exact_mod_cast hΔ_id
      linear_combination (p - 1 : ℤ) * hΔz
    have hrhs_id : 2 * p ^ 8 * L + (p - 1) * (p ^ 8 * L) = (p + 1) * p ^ 8 * L := by
      zify [(show 1 ≤ p by omega)]; ring
    linarith only [hcancel, hgoal_id, hrhs_id]
  -- Now finish `w.order = -p^8 * L < u.order` and Equations 3 & 4 via `w2_perturb_zero`!
  have hw₀_lt_η : wt (w₀.order + 1) ≤ η.orderTop := by
    refine le_trans (wt_le_wt.mpr ?_) hη_ord
    rw [hw₀_ord]
    have h1 : p ^ 8 * L ≤ 2 * p ^ 8 * d_u := by
      have := Nat.mul_le_mul_left (p ^ 8) (le_of_lt hL_lt_2du)
      linarith only [this]
    have hnat : p ^ 3 * (B + p ^ 4 * d_y + p ^ 4 * L) + 1 ≤ p ^ 8 * L := by
      have : 2 * p ^ 8 * L = p ^ 8 * L + p ^ 8 * L := by ring
      linarith only [hmargin_step3, h1, this, Nat.zero_le (p ^ 8 * d_y),
        Nat.zero_le ((p - 1) * (p ^ 8 * d_y + p ^ 8 * Δ))]
    have hint : (((p ^ 3 * (B + p ^ 4 * d_y + p ^ 4 * L) + 1 : ℕ) : ℤ)) ≤ (((p ^ 8 * L : ℕ) : ℤ)) :=
      Int.ofNat_le.mpr hnat
    omega
  have hw_ordTop : w.orderTop = wt (-((p ^ 8 * L : ℕ) : ℤ)) := by
    dsimp only [w]
    exact orderTop_add_eq_wt_of_lt (by rw [orderTop_eq_wt_order hw₀_ne, hw₀_ord])
      (by rwa [hw₀_ord] at hw₀_lt_η)
  obtain ⟨hw_ne, hw_ord⟩ := order_eq_of_orderTop_eq_wt hw_ordTop
  have hw_lt_u : w.order < u.order := by
    rw [hw_ord, hu_ord]
    have hp8_pos : 0 < p ^ 8 := by positivity
    have hlt_nat : ((p ^ 8 * d_u : ℕ) : ℤ) < ((p ^ 8 * L : ℕ) : ℤ) :=
      Int.ofNat_lt.mpr (Nat.mul_lt_mul_of_pos_left hdu_lt_L hp8_pos)
    linarith only [hlt_nat]
  -- Base reciprocal `W_2` equivalences at `w₀` via Frobenius invariance (`w2Eq_frob_pow _ _ 4`)
  have hu2w₀_w2 : W2Eq p (u ^ 2 * w₀⁻¹, 0) (β₃, γ₃) := by
    have hpow : u ^ 2 * w₀⁻¹ = ((u_base ^ (p ^ 4)) ^ 2 * ζ) ^ (p ^ 4) := by
      dsimp [u, w₀]; rw [inv_inv, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      congr 2; ring
    rw [hpow]
    have hf : W2Eq p (((u_base ^ (p ^ 4)) ^ 2 * ζ) ^ (p ^ 4), 0) ((u_base ^ (p ^ 4)) ^ 2 * ζ, 0) := by
      simpa [zero_pow (Nat.pow_pos hp).ne'] using w2Eq_frob_pow (p := p) ((u_base ^ (p ^ 4)) ^ 2 * ζ) 0 4
    exact w2Eq_trans hf hζ_w2_1
  have hyu2w₀_w2 : W2Eq p (y * u ^ 2 * w₀⁻¹, 0) (β₄, γ₄) := by
    have hpow : y * u ^ 2 * w₀⁻¹ = (y_base ^ (p ^ 4) * (u_base ^ (p ^ 4)) ^ 2 * ζ) ^ (p ^ 4) := by
      dsimp [y, u, w₀]
      rw [inv_inv, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      have e1 : p ^ 4 * p ^ 4 = p ^ 8 := by ring
      have e2 : p ^ 8 * 2 = p ^ 4 * (2 * p ^ 4) := by ring
      rw [e1, e2]
    rw [hpow]
    have hf : W2Eq p ((y_base ^ (p ^ 4) * (u_base ^ (p ^ 4)) ^ 2 * ζ) ^ (p ^ 4), 0)
        (y_base ^ (p ^ 4) * (u_base ^ (p ^ 4)) ^ 2 * ζ, 0) := by
      simpa [zero_pow (Nat.pow_pos hp).ne'] using
        w2Eq_frob_pow (p := p) (y_base ^ (p ^ 4) * (u_base ^ (p ^ 4)) ^ 2 * ζ) 0 4
    exact w2Eq_trans hf hζ_w2_2
  -- Valuation of `u^2 * w₀⁻¹`, `y * u^2 * w₀⁻¹`, and perturbations `e₃, y * e₃`
  have hu2_ordTop : (u ^ 2).orderTop = wt (-((2 * p ^ 8 * d_u : ℕ) : ℤ)) := by
    dsimp [u]; rw [orderTop_pow_of_ne_zero hu_ne 2, order_pow_eq, hub_ord]
    congr 1; push_cast; ring
  have hww₀_inv_ord : ((w₀ * w)⁻¹).orderTop = wt ((2 * p ^ 8 * L : ℕ) : ℤ) := by
    rw [orderTop_inv_eq (mul_ne_zero hw₀_ne hw_ne), order_mul hw₀_ne hw_ne, hw₀_ord, hw_ord]
    congr 1; push_cast; ring
  have hu2w₀_ord : wt (-((p ^ 8 * d_y + p ^ 8 * Δ : ℕ) : ℤ)) ≤ (u ^ 2 * w₀⁻¹).orderTop := by
    have hmul := wt_le_orderTop_mul (by rw [hu2_ordTop])
      (show wt ((p ^ 8 * L : ℕ) : ℤ) ≤ (w₀⁻¹).orderTop by
        rw [orderTop_inv_eq hw₀_ne, hw₀_ord, neg_neg])
    have hΔ_id : p ^ 8 * L + p ^ 8 * Δ = 2 * p ^ 8 * d_u := by
      calc p ^ 8 * L + p ^ 8 * Δ = p ^ 8 * (L + Δ) := by ring
        _ = p ^ 8 * (2 * d_u) := by rw [hΔ_eq]
        _ = 2 * p ^ 8 * d_u := by ring
    have hint : (((p ^ 8 * L + p ^ 8 * Δ : ℕ) : ℤ)) = (((2 * p ^ 8 * d_u : ℕ) : ℤ)) :=
      congrArg Nat.cast hΔ_id
    refine le_trans (wt_le_wt.mpr ?_) hmul
    push_cast at hint ⊢
    have hnn : (0 : ℤ) ≤ (p : ℤ) ^ 8 * (d_y : ℤ) := by positivity
    linarith
  have hyu2w₀_ord : wt (-((p ^ 8 * d_y + p ^ 8 * Δ : ℕ) : ℤ)) ≤ (y * u ^ 2 * w₀⁻¹).orderTop := by
    have h0 := wt_le_orderTop_mul (show wt (-((p ^ 8 * d_y : ℕ) : ℤ)) ≤ y.orderTop by
      rw [orderTop_eq_wt_order hy_ne, hy_ord]) (by rw [hu2_ordTop])
    have h1 := wt_le_orderTop_mul h0
      (show wt ((p ^ 8 * L : ℕ) : ℤ) ≤ (w₀⁻¹).orderTop by
        rw [orderTop_inv_eq hw₀_ne, hw₀_ord, neg_neg])
    have hΔ_id : p ^ 8 * L + p ^ 8 * Δ = 2 * p ^ 8 * d_u := by
      calc p ^ 8 * L + p ^ 8 * Δ = p ^ 8 * (L + Δ) := by ring
        _ = p ^ 8 * (2 * d_u) := by rw [hΔ_eq]
        _ = 2 * p ^ 8 * d_u := by ring
    have hint : (((p ^ 8 * L + p ^ 8 * Δ : ℕ) : ℤ)) = (((2 * p ^ 8 * d_u : ℕ) : ℤ)) :=
      congrArg Nat.cast hΔ_id
    refine le_trans (wt_le_wt.mpr ?_) h1
    push_cast at hint ⊢; linarith
  let e₃ : K p := u ^ 2 * w⁻¹ - u ^ 2 * w₀⁻¹
  have he₃_eq : e₃ = -(u ^ 2 * η * (w₀ * w)⁻¹) := by
    dsimp [e₃]
    have : w - w₀ = η := by dsimp [w]; ring
    field_simp [hw_ne, hw₀_ne]
    rw [← this]; ring
  have he₃_raw :
      wt (-((2 * p ^ 8 * d_u : ℕ) : ℤ) +
          -((p ^ 3 * (B + p ^ 4 * d_y + p ^ 4 * L) : ℕ) : ℤ) +
          ((2 * p ^ 8 * L : ℕ) : ℤ)) ≤ e₃.orderTop := by
    rw [he₃_eq, orderTop_neg]
    exact wt_le_orderTop_mul (wt_le_orderTop_mul (by rw [hu2_ordTop]) hη_ord)
      (by rw [hww₀_inv_ord])
  have he₃_ord : wt (((p - 1 : ℕ) : ℤ) * ((p ^ 8 * d_y + p ^ 8 * Δ : ℕ) : ℤ) + 1) ≤ e₃.orderTop := by
    refine le_trans (wt_le_wt.mpr ?_) he₃_raw
    have hm_z : (((p ^ 8 * d_y + 2 * p ^ 8 * d_u + p ^ 3 * (B + p ^ 4 * d_y + p ^ 4 * L) +
        (p - 1) * (p ^ 8 * d_y + p ^ 8 * Δ) + 1 : ℕ) : ℤ)) ≤ (((2 * p ^ 8 * L : ℕ) : ℤ)) :=
      Int.ofNat_le.mpr hmargin_step3
    push_cast at hm_z ⊢
    have hnn : (0 : ℤ) ≤ (p : ℤ) ^ 8 * (d_y : ℤ) := by positivity
    linarith only [hm_z, hnn]
  have hye₃_ord :
      wt (((p - 1 : ℕ) : ℤ) * ((p ^ 8 * d_y + p ^ 8 * Δ : ℕ) : ℤ) + 1) ≤ (y * e₃).orderTop := by
    have hmul := wt_le_orderTop_mul (show wt (-((p ^ 8 * d_y : ℕ) : ℤ)) ≤ y.orderTop by
      rw [orderTop_eq_wt_order hy_ne, hy_ord]) he₃_raw
    refine le_trans (wt_le_wt.mpr ?_) hmul
    have hm_z : (((p ^ 8 * d_y + 2 * p ^ 8 * d_u + p ^ 3 * (B + p ^ 4 * d_y + p ^ 4 * L) +
        (p - 1) * (p ^ 8 * d_y + p ^ 8 * Δ) + 1 : ℕ) : ℤ)) ≤ (((2 * p ^ 8 * L : ℕ) : ℤ)) :=
      Int.ofNat_le.mpr hmargin_step3
    push_cast at hm_z ⊢
    linarith only [hm_z]
  refine ⟨w, hw_ne, hw_lt_u, hw_eq1, hw_eq2, ?_, ?_⟩
  · have hsplit : u ^ 2 * w⁻¹ = u ^ 2 * w₀⁻¹ + e₃ := by dsimp [e₃]; ring
    rw [hsplit]
    exact w2Eq_trans (w2_perturb_zero hu2w₀_ord he₃_ord) hu2w₀_w2
  · have hsplit : y * u ^ 2 * w⁻¹ = y * u ^ 2 * w₀⁻¹ + y * e₃ := by dsimp [e₃]; ring
    rw [hsplit]
    exact w2Eq_trans (w2_perturb_zero hyu2w₀_ord hye₃_ord) hyu2w₀_w2

/-- **Theorem W2-4c (Full Nested `∃ u ∀ (β,γ) ∃ w` `W_2` Two-Scale Bundle on `K^{p^{12}}`, ALL primes `p`)**:
For EVERY `y = y₀^{p^{12}} ∈ K^{p^{12}} \ 𝒪` (simultaneously encompassing ALL FOUR Referee §5A
spoofs: `t^{-p^{12}} ∈ H`, non-`p`-power monomials `t^{-m p^{12}}`, AS-equivalent spoofs
`(t⁻¹ + ℘_1(t⁻ᵈ))^{p^{12}}`, `K^p`-unit twists `((1 + c t^p) t⁻ᵖ)^{p^{12}}`, and multi-digit
Frobenius iterates `(t⁻ᵖ + t⁻¹)^{p^{12}}`), ANY outer `W_2` targets `(a₁, b₁), (a₂, b₂)`, and
ANY bounded inner conductor `B : ℕ`:
there exists a SINGLE outer commitment `u ≠ 0` matching `(u, 0) ≡_2 (a₁, b₁)` and
`(y u, 0) ≡_2 (a₂, b₂)` such that for EVERY bounded-conductor inner 4-tuple of `W_2` targets
`(β₁, γ₁), ..., (β₄, γ₄)`, there exists `w ≠ 0` with `w.order < u.order` simultaneously
matching ALL FOUR inner linear + reciprocal `W_2` classes! -/
theorem w2_twoscale_bundle_Kp12 {y₀ : K p} {d B : ℕ} (hd : 1 ≤ d) (hy₀ : y₀ ≠ 0)
    (hord : y₀.order = -(d : ℤ)) (a₁ b₁ a₂ b₂ : K p) :
    let y : K p := y₀ ^ (p ^ 12)
    ∃ u : K p, u ≠ 0 ∧
      W2Eq p (u, 0) (a₁, b₁) ∧
      W2Eq p (y * u, 0) (a₂, b₂) ∧
      ∀ β₁ γ₁ β₂ γ₂ β₃ γ₃ β₄ γ₄ : K p,
        wt (-(B : ℤ)) ≤ β₁.orderTop → wt (-(B : ℤ)) ≤ γ₁.orderTop →
        wt (-(B : ℤ)) ≤ β₂.orderTop → wt (-(B : ℤ)) ≤ γ₂.orderTop →
        wt (-(B : ℤ)) ≤ β₃.orderTop → wt (-(B : ℤ)) ≤ γ₃.orderTop →
        wt (-(B : ℤ)) ≤ β₄.orderTop → wt (-(B : ℤ)) ≤ γ₄.orderTop →
        ∃ w : K p, w ≠ 0 ∧ w.order < u.order ∧
          W2Eq p (w, 0) (β₁, γ₁) ∧
          W2Eq p (y * w, 0) (β₂, γ₂) ∧
          W2Eq p (u ^ 2 * w⁻¹, 0) (β₃, γ₃) ∧
          W2Eq p (y * u ^ 2 * w⁻¹, 0) (β₄, γ₄) := by
  intro y
  have hp : 0 < p := prime_pos (p := p)
  let d_y : ℕ := p ^ 4 * d
  have hdy : 1 ≤ d_y := Nat.mul_pos (Nat.pow_pos hp) hd
  let y_base : K p := y₀ ^ (p ^ 4)
  have hyb_ne : y_base ≠ 0 := pow_ne_zero _ hy₀
  have hyb_ord : y_base.order = -(d_y : ℤ) := by
    dsimp [y_base, d_y]; rw [order_pow_eq, hord]; push_cast; ring
  have hy_eq : y = y_base ^ (p ^ 8) := by
    dsimp [y, y_base]; rw [← pow_mul, show p ^ 4 * p ^ 8 = p ^ 12 by ring]
  let U₀ : ℕ := 64 * p ^ 5 * (d_y + B + 1)
  obtain ⟨u_base, d_u, hdu_ge, hub_ne, hub_ord, hu_w1, hu_w2⟩ :=
    w2_outer_commitment_Kp8 hd hy₀ hord a₁ b₁ a₂ b₂ U₀
  refine ⟨u_base ^ (p ^ 8), pow_ne_zero _ hub_ne, hu_w1, hu_w2, ?_⟩
  intro β₁ γ₁ β₂ γ₂ β₃ γ₃ β₄ γ₄ hβ₁ hγ₁ hβ₂ hγ₂ hβ₃ hγ₃ hβ₄ hγ₄
  rw [hy_eq]
  exact w2_twoscale_reciprocal_linear_decoupling hdy hyb_ne hyb_ord hub_ne hub_ord hdu_ge
    hβ₁ hγ₁ hβ₂ hγ₂ hβ₃ hγ₃ hβ₄ hγ₄

end W2TwoScaleDecoupling

end MVLean.Research.LaurentDecidability.WittLengthTwoAS
