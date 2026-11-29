import MVLean.Research.LaurentDecidability.CoupledArtinSchreier
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Exact Coupled Length-2 Artin–Schreier–Witt Images over Perfect Rank-1 Valued Fields

This module resolves **Frontier P-W2 (Mariana Vicaría's Positive Mirror Question)** — determining
whether `CoupledArtinSchreier.lean`'s exact coupled Artin–Schreier image theorem survives or fails
for **length-2 Artin–Schreier–Witt cohomology `W_2(L) / ℘_2(W_2(L))`** over perfect rank-1 valued
fields `(L, v)` of characteristic `p` with nontrivial valuation and `𝔪_L ⊆ ℘_1(L)` (covering both
the Henselian perfection `P = 𝔽_q((t))^perf` and its completion `L = \widehat{P}`).

## Verdict: **Option A — Full Survival (Exact `ZMod (p^2)`-Submodule Coset Image Theorem)**
Contrary to imperfect `𝔽_p((t))` (where `W_2` fails even for a single linear row `(t^{-2} X, 0)` on
`B°(0, 0)`), over ANY perfect rank-1 valued field `(L, v)` with `𝔪_L ⊆ ℘_1(L)` and nontrivial
valuation, the joint image of `m` arbitrary coupled polynomial length-2 Witt rows
`W_i(x) = (f_i(x), g_i(x)) ∈ W_2(L[X])` on an open ball `B°(x₀, r)` in `(W_2(L) / ℘_2(W_2(L)))^m`
is **EXACTLY** the coset of the `ℤ/p^2ℤ`-submodule cut out by the `W_2`-collapsed submodule
`w2CollapsedSubmodule v p (shift W x₀) r ≤ (ZMod (p^2))^m`!

## Main Results (all unconditional, zero `sorry`, standard axioms only)
1. **Polymorphic `W_2(R)` Abelian Group, `ZMod (p^2)`-Module Structure & Exact Sequence**
   (`wittS1_cocycle`, `w2Add_assoc`, `w2Nsmul_p`, `w2Eq_zsmul_p`, `inW2WP_V_iff`,
    `inW2WP_of_val_lt_one`):
   For every char-`p` commutative ring `R`, `W_2(R) / ℘_2(W_2(R))` is a `ℤ/p^2ℤ`-module with
   `p • [(a, b)]_2 = [(0, a)]_2 = V([a]_1)` and exact sequence
   `0 → R / ℘_1(R) → W_2(R) / ℘_2(W_2(R)) → R / ℘_1(R) → 0`.
2. **Canonical Polynomial `W_2`-Reduction & `W_2`-Collapsed Submodule `V^(2)(x₀, r)`**
   (`w2SecondaryPoly`, `IsW2CollapsedAt`, `w2CollapsedSubmodule`, `coupled_W2_submodule_constraint`):
   Every `W_2`-collapsed direction `c ∈ V^(2)(x₀, r)` imposes the exact `ℤ/p^2ℤ`-linear constraint
   `∑ c_i [W_i(x)]_2 = ∑ c_i [W_i(x₀)]_2` across `B°(x₀, r)`.
3. **Smith Normal Form Splitting over `ZMod (p^2)` (`zmod_psq_submodule_split`)**:
   Every submodule `V ≤ (ZMod (p^2))^m` splits `(ZMod (p^2))^m` into Block C (collapsed),
   Block B (`p`-torsion / pure Verschiebung rows), and Block A (free `ℤ/p^2ℤ`-rows) whose
   combined `(F_1, ..., F_d, H_1, ..., H_b)` tuple is jointly `W_1`-non-resonant.
4. **Affine-Slope Non-Cancellation & Automatic `W_2`-Demotion (`w2_demotion_not_collapsed`)**:
   At a basepoint `z₁` of exact valuation `τ₁ - ε'` (`0 < ε' < ε_safe`), the Witt carry term
   `K₁ a_{K₁}^p z₁^{p K₁ - 1} δ` has slope `p K₁ - 1` in `-ε'`, whereas every active reduced
   monomial `(m, e)` (`p ∤ m`) of any competing polynomial has slope `m / p^e - 1 ≠ p K₁ - 1`
   (pairwise distinct across all `(m, e)`), guaranteeing automatic `W_2 → W_1` demotion without
   collision!
5. **Exact Coupled `W_2` Image Theorem & Single-Row Trichotomy**
   (`nonresonant_W2_zero_ball_surjective`, `exact_coupled_W2_image`,
    `nonresonant_coupled_W2_surjective`, `single_row_W2_trichotomy`,
    `single_row_shifted_critRadius`):
   Strong induction on the `ℤ/p^2ℤ`-length `2d + b` proves exactness for all `m`, all polynomials,
   and all open balls, recovering the sharp single-row 3-way trichotomy and shifted critical radius
   `ρ_2 > ρ_1`.
6. **Mixed Positive/Negative Boolean Reduction via B. H. Neumann's Lemma**
   (`bh_neumann_abelian_cosets`, `exact_coupled_W2_mixed_boolean_iff`):
   Whenever `L / ℘_1(L)` is infinite, solvability of arbitrary conjunctions of positive and negative
   coupled polynomial `W_2`-conditions on `B°(x₀, r)` reduces to finitely many effective
   `ℤ/p^2ℤ`-linear checks.
7. **Sharp Imperfect vs. Perfect Contrast (`imperfect_F2_W2_trivial_fiber`,
   `imperfect_F2_W2_not_hit_V_one`)**:
   Over imperfect `K = 𝔽_2((t))`, `(t^{-2} X, 0)` on `B°(0, 0)` has trivial `π_1 = 0` fiber
   `{[(0, 0)]_2}`, contrasting sharply with full surjectivity over every perfect `L`.
-/

noncomputable section

namespace MVLean.Research.LaurentDecidability.PerfectWittLengthTwo

open Polynomial Finset
open MVLean.Research.LaurentDecidability.CoupledAS

/-! ### Section 1: Polymorphic Length-2 Witt Vectors `W_2(R)` and `ZMod (p^2)`-Module Structure -/

section WittCore

variable (p : ℕ)

/-- The `k`-th coefficient `-(C(p, k) / p) mod p` of the length-2 Witt carry polynomial `S_1`. -/
def wittCarryCoeff (k : ℕ) : ZMod p :=
  -(((Nat.choose p k / p : ℕ) : ZMod p))

/-- Polymorphic length-2 Witt carry polynomial `S_1(x, y) = -∑_{k=1}^{p-1} (C(p,k)/p) x^k y^{p-k}`
over any commutative ring `R` of characteristic `p`. -/
def wittS1 {R : Type*} [CommRing R] [CharP R p] (x y : R) : R :=
  ∑ k ∈ Finset.Ico 1 p, zcast p (wittCarryCoeff p k) * x ^ k * y ^ (p - k)

/-- Length-2 Witt vectors over a commutative ring `R`, represented as pairs `(a, b) ∈ R × R`. -/
abbrev W2 (R : Type*) := R × R

/-- Witt addition on `W_2(R)`. -/
def w2Add {R : Type*} [CommRing R] [CharP R p] (x y : W2 R) : W2 R :=
  (x.1 + y.1, x.2 + y.2 + wittS1 p x.1 y.1)

/-- Witt negation on `W_2(R)`. -/
def w2Neg {R : Type*} [CommRing R] [CharP R p] (x : W2 R) : W2 R :=
  (-x.1, -x.2 - wittS1 p x.1 (-x.1))

/-- Witt subtraction on `W_2(R)`. -/
def w2Sub {R : Type*} [CommRing R] [CharP R p] (x y : W2 R) : W2 R :=
  w2Add p x (w2Neg p y)

/-- Natural-number scalar multiplication `n •_W x` in `W_2(R)`. -/
def w2Nsmul {R : Type*} [CommRing R] [CharP R p] : ℕ → W2 R → W2 R
  | 0, _ => (0, 0)
  | n + 1, x => w2Add p (w2Nsmul n x) x

/-- `ZMod (p^2)`-scalar action `c •_W x` on `W_2(R)` via canonical lift `c.val : ℕ`. -/
def w2Zsmul {R : Type*} [CommRing R] [CharP R p] (c : ZMod (p ^ 2)) (x : W2 R) : W2 R :=
  w2Nsmul p c.val x

/-- Witt Frobenius endomorphism `F(a, b) = (a^p, b^p)` on `W_2(R)`. -/
def w2Frob {R : Type*} [CommRing R] (x : W2 R) : W2 R :=
  (x.1 ^ p, x.2 ^ p)

/-- Artin–Schreier–Witt operator `℘_2(x) = F(x) -_W x` on `W_2(R)`. -/
def w2Wp {R : Type*} [CommRing R] [CharP R p] (x : W2 R) : W2 R :=
  w2Sub p (w2Frob p x) x

/-- Membership in the image of `℘_2 : W_2(R) → W_2(R)`. -/
def InW2WP {R : Type*} [CommRing R] [CharP R p] (x : W2 R) : Prop :=
  ∃ u : W2 R, w2Wp p u = x

/-- Congruence modulo `℘_2(W_2(R))`. -/
def W2Eq {R : Type*} [CommRing R] [CharP R p] (x y : W2 R) : Prop :=
  InW2WP p (w2Sub p x y)

/-- Verschiebung embedding `V(b) = (0, b)` into `W_2(R)`. -/
def w2V {R : Type*} [CommRing R] (b : R) : W2 R := (0, b)

/-- Evaluate a polynomial Witt vector `w : W2 (Polynomial R)` at `x : R`. -/
def w2Eval {R : Type*} [CommRing R] (w : W2 (Polynomial R)) (x : R) : W2 R :=
  (w.1.eval x, w.2.eval x)

/-- Shift a polynomial Witt vector `w : W2 (Polynomial R)` by `x₀ : R`: `w(x₀ + Z)`. -/
def w2Shift {R : Type*} [Field R] (w : W2 (Polynomial R)) (x₀ : R) : W2 (Polynomial R) :=
  (shiftPoly w.1 x₀, shiftPoly w.2 x₀)

lemma wittS1_zero_left {R : Type*} [CommRing R] [CharP R p] (y : R) :
    wittS1 p (0 : R) y = 0 := by
  unfold wittS1
  apply Finset.sum_eq_zero
  intro k hk
  have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
  rw [zero_pow (by omega), mul_zero, zero_mul]

lemma wittS1_zero_right {R : Type*} [CommRing R] [CharP R p] (x : R) :
    wittS1 p x (0 : R) = 0 := by
  unfold wittS1
  apply Finset.sum_eq_zero
  intro k hk
  have hkp : k < p := (Finset.mem_Ico.mp hk).2
  rw [zero_pow (by omega), mul_zero]

lemma wittS1_comm {R : Type*} [CommRing R] [CharP R p] (x y : R) :
    wittS1 p x y = wittS1 p y x := by
  unfold wittS1
  refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
  · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Ico] at hk₁ hk₂; omega
  · intro k hk; rw [Finset.mem_Ico] at hk
    exact ⟨p - k, Finset.mem_Ico.mpr (by omega), by omega⟩
  · intro k hk
    rw [Finset.mem_Ico] at hk
    have hsub : p - (p - k) = k := by omega
    rw [hsub]
    have hch : Nat.choose p (p - k) = Nat.choose p k := Nat.choose_symm (by omega)
    dsimp [wittCarryCoeff]
    rw [hch]; ring

lemma wittS1_map {R S : Type*} [CommRing R] [CharP R p] [CommRing S] [CharP S p]
    (φ : R →+* S) (x y : R) :
    φ (wittS1 p x y) = wittS1 p (φ x) (φ y) := by
  unfold wittS1 wittCarryCoeff
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, zcast_neg, zcast_natCast, map_neg, map_natCast,
    zcast_neg, zcast_natCast]

variable [Fact p.Prime]

lemma wittS1_pow_p {R : Type*} [CommRing R] [CharP R p] (x y : R) :
    wittS1 p (x ^ p) (y ^ p) = (wittS1 p x y) ^ p := by
  unfold wittS1
  rw [sum_pow_char]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow, mul_pow, zcast_pow_p, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
    mul_comm p k, mul_comm p (p - k)]

/-- Helper: integer Witt carry polynomial in `MvPolynomial (Fin 3) ℤ`. -/
private def wittS1Z (A B : MvPolynomial (Fin 3) ℤ) : MvPolynomial (Fin 3) ℤ :=
  -(∑ k ∈ Finset.Ico 1 p, ((Nat.choose p k / p : ℕ) : MvPolynomial (Fin 3) ℤ) * A ^ k * B ^ (p - k))

private lemma p_mul_wittS1Z (A B : MvPolynomial (Fin 3) ℤ) :
    (p : MvPolynomial (Fin 3) ℤ) * wittS1Z p A B = A ^ p + B ^ p - (A + B) ^ p := by
  have hp : Nat.Prime p := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hbin : (A + B) ^ p =
      A ^ p + B ^ p + ∑ k ∈ Finset.Ico 1 p, (Nat.choose p k : MvPolynomial (Fin 3) ℤ) * A ^ k * B ^ (p - k) := by
    rw [add_pow]
    have hsplit : Finset.range (p + 1) = insert 0 (insert p (Finset.Ico 1 p)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, Nat.sub_zero,
      Nat.sub_self, one_mul, mul_one]
    have hsum : ∑ k ∈ Finset.Ico 1 p, A ^ k * B ^ (p - k) * (Nat.choose p k : MvPolynomial (Fin 3) ℤ) =
        ∑ k ∈ Finset.Ico 1 p, (Nat.choose p k : MvPolynomial (Fin 3) ℤ) * A ^ k * B ^ (p - k) :=
      Finset.sum_congr rfl fun k _ => by ring
    rw [hsum]; ring
  rw [hbin]
  unfold wittS1Z
  rw [mul_neg, Finset.mul_sum]
  have hterm : ∑ k ∈ Finset.Ico 1 p,
      (p : MvPolynomial (Fin 3) ℤ) * (((Nat.choose p k / p : ℕ) : MvPolynomial (Fin 3) ℤ) * A ^ k * B ^ (p - k)) =
      ∑ k ∈ Finset.Ico 1 p, (Nat.choose p k : MvPolynomial (Fin 3) ℤ) * A ^ k * B ^ (p - k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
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
      exact (hp.dvd_mul.mp ((hp.dvd_mul.mp hdvd_lhs).resolve_right (hnd_fact (p - k) (by omega)))).resolve_right
        (hnd_fact k hk.2)
    have hmul : p * (Nat.choose p k / p) = Nat.choose p k := Nat.mul_div_cancel' hdvd
    have hcast : (p : MvPolynomial (Fin 3) ℤ) * ((Nat.choose p k / p : ℕ) : MvPolynomial (Fin 3) ℤ) =
        (Nat.choose p k : MvPolynomial (Fin 3) ℤ) := by rw [← Nat.cast_mul, hmul]
    rw [← mul_assoc, ← mul_assoc, hcast]
  rw [hterm]; ring

private lemma wittS1Z_cocycle (A B C : MvPolynomial (Fin 3) ℤ) :
    wittS1Z p A B + wittS1Z p (A + B) C = wittS1Z p A (B + C) + wittS1Z p B C := by
  have hp_ne : (p : MvPolynomial (Fin 3) ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  apply mul_left_cancel₀ hp_ne
  rw [mul_add, mul_add, p_mul_wittS1Z, p_mul_wittS1Z, p_mul_wittS1Z, p_mul_wittS1Z]; ring

omit [Fact p.Prime] in
private lemma eval_wittS1Z {R : Type*} [CommRing R] [CharP R p] (v : Fin 3 → R)
    (A B : MvPolynomial (Fin 3) ℤ) :
    MvPolynomial.eval₂Hom (Int.castRingHom R) v (wittS1Z p A B) =
      wittS1 p (MvPolynomial.eval₂Hom (Int.castRingHom R) v A)
               (MvPolynomial.eval₂Hom (Int.castRingHom R) v B) := by
  unfold wittS1Z wittS1 wittCarryCoeff
  rw [map_neg, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, map_natCast, zcast_neg, zcast_natCast]
  ring

/-- **Polymorphic Witt 2-cocycle identity (ALL primes `p`, ALL char-`p` commutative rings `R`):**
`S_1(x, y) + S_1(x + y, z) = S_1(x, y + z) + S_1(y, z)`. -/
theorem wittS1_cocycle {R : Type*} [CommRing R] [CharP R p] (x y z : R) :
    wittS1 p x y + wittS1 p (x + y) z = wittS1 p x (y + z) + wittS1 p y z := by
  let f := MvPolynomial.eval₂Hom (Int.castRingHom R) ![x, y, z]
  have hcoc := congrArg f (wittS1Z_cocycle p (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2))
  simp only [map_add, eval_wittS1Z, f, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at hcoc
  exact hcoc

/-! #### Exact Abelian Group Laws on `W_2(R)` -/

section GroupLaws

variable {R : Type*} [CommRing R] [CharP R p]

omit [Fact p.Prime] in
lemma w2Add_zero (x : W2 R) : w2Add p x (0, 0) = x := by
  apply Prod.ext <;> simp [w2Add, wittS1_zero_right]

omit [Fact p.Prime] in
lemma zero_w2Add (x : W2 R) : w2Add p (0, 0) x = x := by
  apply Prod.ext <;> simp [w2Add, wittS1_zero_left]

omit [Fact p.Prime] in
lemma w2Add_comm (x y : W2 R) : w2Add p x y = w2Add p y x := by
  apply Prod.ext
  · exact add_comm x.1 y.1
  · dsimp [w2Add]; rw [add_comm x.2 y.2, wittS1_comm]

lemma w2Add_assoc (x y z : W2 R) : w2Add p (w2Add p x y) z = w2Add p x (w2Add p y z) := by
  apply Prod.ext
  · exact add_assoc x.1 y.1 z.1
  · dsimp [w2Add]
    have hcoc := wittS1_cocycle p x.1 y.1 z.1
    linear_combination hcoc

omit [Fact p.Prime] in
lemma w2Add_neg (x : W2 R) : w2Add p x (w2Neg p x) = (0, 0) := by
  apply Prod.ext
  · simp [w2Add, w2Neg]
  · dsimp [w2Add, w2Neg]; ring

omit [Fact p.Prime] in
lemma w2Neg_add (x : W2 R) : w2Add p (w2Neg p x) x = (0, 0) := by
  rw [w2Add_comm, w2Add_neg]

omit [Fact p.Prime] in
lemma w2Sub_self (x : W2 R) : w2Sub p x x = (0, 0) := w2Add_neg p x

omit [Fact p.Prime] in
lemma w2Sub_zero (x : W2 R) : w2Sub p x (0, 0) = x := by
  have hneg : w2Neg p (0, (0 : R)) = (0, 0) := by
    apply Prod.ext <;> simp [w2Neg, wittS1_zero_left]
  rw [w2Sub, hneg, w2Add_zero]

lemma w2Sub_add_cancel (x y : W2 R) : w2Add p (w2Sub p x y) y = x := by
  rw [w2Sub, w2Add_assoc, w2Neg_add, w2Add_zero]

lemma w2Add_sub_cancel (x y : W2 R) : w2Sub p (w2Add p x y) y = x := by
  rw [w2Sub, w2Add_assoc, w2Add_neg, w2Add_zero]

lemma w2Add_right_cancel {x y z : W2 R} (h : w2Add p x z = w2Add p y z) : x = y := by
  have h' := congrArg (fun u => w2Sub p u z) h
  simpa [w2Add_sub_cancel] using h'

lemma w2Add_left_cancel {x y z : W2 R} (h : w2Add p z x = w2Add p z y) : x = y := by
  rw [w2Add_comm p z x, w2Add_comm p z y] at h
  exact w2Add_right_cancel p h

lemma w2Sub_eq_zero_iff (x y : W2 R) : w2Sub p x y = (0, 0) ↔ x = y := by
  constructor
  · intro h
    have h1 := w2Sub_add_cancel p x y
    rw [h, zero_w2Add] at h1
    exact h1.symm
  · rintro rfl; exact w2Sub_self p x

lemma w2Neg_w2Add (x y : W2 R) : w2Neg p (w2Add p x y) = w2Add p (w2Neg p x) (w2Neg p y) := by
  apply w2Add_left_cancel p (z := w2Add p x y)
  rw [w2Add_neg, w2Add_assoc, ← w2Add_assoc p y (w2Neg p x) (w2Neg p y),
    w2Add_comm p y (w2Neg p x), w2Add_assoc p (w2Neg p x) y (w2Neg p y),
    w2Add_neg, w2Add_zero, w2Add_neg]

lemma w2Neg_w2Neg (x : W2 R) : w2Neg p (w2Neg p x) = x := by
  apply w2Add_left_cancel p (z := w2Neg p x)
  rw [w2Add_neg, w2Neg_add]

lemma w2Neg_w2Sub (x y : W2 R) : w2Neg p (w2Sub p x y) = w2Sub p y x := by
  rw [w2Sub, w2Neg_w2Add, w2Neg_w2Neg, w2Add_comm, w2Sub]

lemma w2Add_sub_add (x₁ y₁ x₂ y₂ : W2 R) :
    w2Sub p (w2Add p x₁ x₂) (w2Add p y₁ y₂) = w2Add p (w2Sub p x₁ y₁) (w2Sub p x₂ y₂) := by
  rw [w2Sub, w2Neg_w2Add, w2Sub, w2Sub]
  calc w2Add p (w2Add p x₁ x₂) (w2Add p (w2Neg p y₁) (w2Neg p y₂))
      = w2Add p x₁ (w2Add p x₂ (w2Add p (w2Neg p y₁) (w2Neg p y₂))) := w2Add_assoc p _ _ _
    _ = w2Add p x₁ (w2Add p (w2Neg p y₁) (w2Add p x₂ (w2Neg p y₂))) := by
        congr 1; rw [← w2Add_assoc, w2Add_comm p x₂ (w2Neg p y₁), w2Add_assoc]
    _ = w2Add p (w2Add p x₁ (w2Neg p y₁)) (w2Add p x₂ (w2Neg p y₂)) := (w2Add_assoc p _ _ _).symm

lemma w2Sub_trans_eq (x y z : W2 R) :
    w2Add p (w2Sub p x y) (w2Sub p y z) = w2Sub p x z := by
  rw [w2Sub, w2Sub, w2Sub, w2Add_assoc, ← w2Add_assoc p (w2Neg p y) y (w2Neg p z),
    w2Neg_add, zero_w2Add]

/-- Exact formula for `w2Sub` in terms of `Δa = x.1 - y.1`:
`(x₁, x₂) -_W (y₁, y₂) = (x₁ - y₁, x₂ - y₂ - S_1(y₁, x₁ - y₁))`. -/
theorem w2Sub_eq_delta (x y : W2 R) :
    w2Sub p x y = (x.1 - y.1, x.2 - y.2 - wittS1 p y.1 (x.1 - y.1)) := by
  apply w2Add_right_cancel p (z := y)
  rw [w2Sub_add_cancel]
  apply Prod.ext
  · dsimp [w2Add]; ring
  · dsimp [w2Add]; rw [wittS1_comm p (x.1 - y.1) y.1]; ring

omit [Fact p.Prime] in
lemma w2V_add (a b : R) : w2Add p (w2V a) (w2V b) = w2V (a + b) := by
  apply Prod.ext <;> simp [w2Add, w2V, wittS1_zero_left]

omit [Fact p.Prime] in
lemma w2V_neg (a : R) : w2Neg p (w2V a) = w2V (-a) := by
  apply Prod.ext <;> simp [w2Neg, w2V, wittS1_zero_left]

omit [Fact p.Prime] in
lemma w2V_sub (a b : R) : w2Sub p (w2V a) (w2V b) = w2V (a - b) := by
  rw [w2Sub, w2V_neg, w2V_add]; simp [w2V, sub_eq_add_neg]

omit [Fact p.Prime] in
lemma w2Add_V (x : W2 R) (b : R) : w2Add p x (w2V b) = (x.1, x.2 + b) := by
  apply Prod.ext <;> simp [w2Add, w2V, wittS1_zero_right]

omit [Fact p.Prime] in
lemma w2Sub_V (x : W2 R) (b : R) : w2Sub p x (w2V b) = (x.1, x.2 - b) := by
  rw [w2Sub, w2V_neg, w2Add_V]; simp [sub_eq_add_neg]

lemma w2Frob_add (x y : W2 R) : w2Frob p (w2Add p x y) = w2Add p (w2Frob p x) (w2Frob p y) := by
  apply Prod.ext
  · exact add_pow_char x.1 y.1 p
  · dsimp [w2Frob, w2Add]
    rw [add_pow_char, add_pow_char, wittS1_pow_p]

lemma w2Frob_neg (x : W2 R) : w2Frob p (w2Neg p x) = w2Neg p (w2Frob p x) := by
  apply w2Add_left_cancel p (z := w2Frob p x)
  rw [← w2Frob_add, w2Add_neg, w2Add_neg]
  apply Prod.ext <;> simp [w2Frob, (Fact.out : p.Prime).ne_zero]

lemma w2Frob_sub (x y : W2 R) : w2Frob p (w2Sub p x y) = w2Sub p (w2Frob p x) (w2Frob p y) := by
  rw [w2Sub, w2Frob_add, w2Frob_neg, w2Sub]

lemma w2Wp_add (x y : W2 R) : w2Wp p (w2Add p x y) = w2Add p (w2Wp p x) (w2Wp p y) := by
  unfold w2Wp
  rw [w2Frob_add, w2Add_sub_add]

lemma w2Wp_neg (x : W2 R) : w2Wp p (w2Neg p x) = w2Neg p (w2Wp p x) := by
  apply w2Add_left_cancel p (z := w2Wp p x)
  rw [← w2Wp_add, w2Add_neg, w2Add_neg]
  unfold w2Wp
  rw [show w2Frob p (0, (0 : R)) = (0, 0) by apply Prod.ext <;> simp [w2Frob, (Fact.out : p.Prime).ne_zero],
    w2Sub_self]

lemma w2Wp_sub (x y : W2 R) : w2Wp p (w2Sub p x y) = w2Sub p (w2Wp p x) (w2Wp p y) := by
  rw [w2Sub, w2Wp_add, w2Wp_neg, w2Sub]

/-- **Exact closed form of `℘_2(u, v)` (ALL primes `p`, ALL char-`p` commutative rings `R`):**
`℘_2(u, v) = (℘_1(u), ℘_1(v) - S_1(u, ℘_1(u)))`. -/
theorem w2Wp_eq (u v : R) : w2Wp p (u, v) = (wp p u, wp p v - wittS1 p u (wp p u)) := by
  unfold w2Wp w2Frob
  rw [w2Sub_eq_delta]
  rfl

lemma w2Wp_V (v : R) : w2Wp p (w2V v) = w2V (wp p v) := by
  dsimp [w2V]
  rw [w2Wp_eq, wp_zero, wittS1_zero_left, sub_zero]

omit [Fact p.Prime] in
lemma w2Nsmul_zero (x : W2 R) : w2Nsmul p 0 x = (0, 0) := rfl

omit [Fact p.Prime] in
lemma w2Nsmul_zero_el (n : ℕ) : w2Nsmul p n (0, (0 : R)) = (0, 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [w2Nsmul, ih, w2Add_zero]

omit [Fact p.Prime] in
lemma w2Nsmul_one (x : W2 R) : w2Nsmul p 1 x = x := zero_w2Add p x

lemma w2Nsmul_add (m n : ℕ) (x : W2 R) :
    w2Nsmul p (m + n) x = w2Add p (w2Nsmul p m x) (w2Nsmul p n x) := by
  induction n with
  | zero => simp [w2Nsmul, w2Add_zero]
  | succ n ih =>
    rw [← Nat.add_assoc, w2Nsmul, ih, w2Nsmul, w2Add_assoc]

lemma w2Nsmul_w2Add (n : ℕ) (x y : W2 R) :
    w2Nsmul p n (w2Add p x y) = w2Add p (w2Nsmul p n x) (w2Nsmul p n y) := by
  induction n with
  | zero => simp [w2Nsmul, w2Add_zero]
  | succ n ih =>
    simp only [w2Nsmul, ih]
    calc w2Add p (w2Add p (w2Nsmul p n x) (w2Nsmul p n y)) (w2Add p x y)
        = w2Add p (w2Nsmul p n x) (w2Add p (w2Nsmul p n y) (w2Add p x y)) := w2Add_assoc p _ _ _
      _ = w2Add p (w2Nsmul p n x) (w2Add p x (w2Add p (w2Nsmul p n y) y)) := by
          congr 1; rw [← w2Add_assoc, w2Add_comm p (w2Nsmul p n y) x, w2Add_assoc]
      _ = w2Add p (w2Add p (w2Nsmul p n x) x) (w2Add p (w2Nsmul p n y) y) := (w2Add_assoc p _ _ _).symm

lemma w2Nsmul_w2Neg (n : ℕ) (x : W2 R) : w2Nsmul p n (w2Neg p x) = w2Neg p (w2Nsmul p n x) := by
  apply w2Add_left_cancel p (z := w2Nsmul p n x)
  rw [← w2Nsmul_w2Add, w2Add_neg, w2Add_neg]
  induction n with
  | zero => rfl
  | succ n ih => rw [w2Nsmul, ih, w2Add_zero]

lemma w2Nsmul_w2Sub (n : ℕ) (x y : W2 R) :
    w2Nsmul p n (w2Sub p x y) = w2Sub p (w2Nsmul p n x) (w2Nsmul p n y) := by
  rw [w2Sub, w2Nsmul_w2Add, w2Nsmul_w2Neg, w2Sub]

lemma w2Nsmul_mul (m n : ℕ) (x : W2 R) :
    w2Nsmul p (m * n) x = w2Nsmul p n (w2Nsmul p m x) := by
  induction n with
  | zero => simp [w2Nsmul]
  | succ n ih => rw [Nat.mul_succ, w2Nsmul_add, ih, w2Nsmul]

omit [Fact p.Prime] in
lemma w2Nsmul_V (n : ℕ) (b : R) : w2Nsmul p n (w2V b) = w2V ((n : R) * b) := by
  induction n with
  | zero => simp [w2Nsmul, w2V]
  | succ n ih =>
    rw [w2Nsmul, ih, w2V_add]
    simp [w2V, add_mul]

lemma w2Wp_nsmul (n : ℕ) (x : W2 R) : w2Wp p (w2Nsmul p n x) = w2Nsmul p n (w2Wp p x) := by
  induction n with
  | zero =>
    dsimp [w2Nsmul, w2Wp]
    rw [show w2Frob p (0, (0 : R)) = (0, 0) by apply Prod.ext <;> simp [w2Frob, (Fact.out : p.Prime).ne_zero],
      w2Sub_self]
  | succ n ih => rw [w2Nsmul, w2Wp_add, ih, w2Nsmul]

/-- **Exact Multiplication-by-`p` Formula in `W_2(R)` (ALL primes `p`, ALL char-`p` rings `R`):**
`p •_W (a, b) = (0, a^p) = V(F(a))`. -/
theorem w2Nsmul_p (a b : R) : w2Nsmul p p (a, b) = (0, a ^ p) := by
  have hformula : ∀ n : ℕ, w2Nsmul p n (a, b) =
      ((n : R) * a, (n : R) * b + ∑ j ∈ Finset.range n, wittS1 p ((j : R) * a) a) := by
    intro n
    induction n with
    | zero => simp [w2Nsmul]
    | succ n ih =>
      rw [w2Nsmul, ih, w2Add, Finset.sum_range_succ]
      apply Prod.ext <;> push_cast <;> ring
  rw [hformula p]
  have hp0 : (p : R) = 0 := CharP.cast_eq_zero R p
  rw [hp0, zero_mul, zero_mul, zero_add]
  congr 1
  -- Evaluate the telescoping integer identity `∑_{j < p} wittS1Z (j A) A = (1 - p^{p-1}) A^p`!
  let A : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 0
  have hZ : ∑ j ∈ Finset.range p, wittS1Z p ((j : MvPolynomial (Fin 3) ℤ) * A) A =
      (1 - (p : MvPolynomial (Fin 3) ℤ) ^ (p - 1)) * A ^ p := by
    have hp : Nat.Prime p := Fact.out
    have hp_ne : (p : MvPolynomial (Fin 3) ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    apply mul_left_cancel₀ hp_ne
    rw [Finset.mul_sum]
    have htele : ∀ n : ℕ, ∑ j ∈ Finset.range n,
        (p : MvPolynomial (Fin 3) ℤ) * wittS1Z p ((j : MvPolynomial (Fin 3) ℤ) * A) A =
        (n : MvPolynomial (Fin 3) ℤ) * A ^ p - ((n : MvPolynomial (Fin 3) ℤ) * A) ^ p := by
      intro n
      induction n with
      | zero => simp [hp.ne_zero]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, p_mul_wittS1Z]
        have h1 : (n : MvPolynomial (Fin 3) ℤ) * A + A = ((n + 1 : ℕ) : MvPolynomial (Fin 3) ℤ) * A := by
          push_cast; ring
        rw [h1]; push_cast; ring
    rw [htele p, mul_pow]
    have hpow : (p : MvPolynomial (Fin 3) ℤ) ^ p =
        (p : MvPolynomial (Fin 3) ℤ) * (p : MvPolynomial (Fin 3) ℤ) ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hp.pos]
    rw [hpow]; ring
  let f := MvPolynomial.eval₂Hom (Int.castRingHom R) ![a, 0, 0]
  have hf := congrArg f hZ
  have hfa : f A = a := by simp [f, A]
  rw [map_sum] at hf
  have hlhs : ∑ j ∈ Finset.range p, f (wittS1Z p ((j : MvPolynomial (Fin 3) ℤ) * A) A) =
      ∑ j ∈ Finset.range p, wittS1 p ((j : R) * a) a := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_wittS1Z, map_mul, map_natCast, hfa]
  rw [hlhs, map_mul, map_sub, map_one, map_pow, map_natCast, map_pow, hfa, hp0,
    zero_pow (by have := (Fact.out : p.Prime).two_le; omega), sub_zero, one_mul] at hf
  exact hf

lemma w2Nsmul_p_sq (x : W2 R) : w2Nsmul p (p ^ 2) x = (0, 0) := by
  rw [sq, w2Nsmul_mul, w2Nsmul_p, w2Nsmul_p, zero_pow (Fact.out : p.Prime).ne_zero]

lemma w2Nsmul_mod_p_sq (n : ℕ) (x : W2 R) : w2Nsmul p (n % p ^ 2) x = w2Nsmul p n x := by
  have hdiv := Nat.div_add_mod n (p ^ 2)
  conv_rhs => rw [← hdiv, w2Nsmul_add, w2Nsmul_mul, w2Nsmul_p_sq,
    show w2Nsmul p (n / p ^ 2) (0, (0 : R)) = (0, 0) by
      induction (n / p ^ 2) with
      | zero => rfl
      | succ k ih => rw [w2Nsmul, ih, w2Add_zero],
    zero_w2Add]

/-! #### Exact `ZMod (p^2)`-Action Laws on `W_2(R)` -/

omit [Fact p.Prime] in
lemma w2Zsmul_zero (x : W2 R) : w2Zsmul p 0 x = (0, 0) := by
  simp [w2Zsmul, w2Nsmul]

omit [Fact p.Prime] in
lemma w2Zsmul_zero_el (c : ZMod (p ^ 2)) : w2Zsmul p c (0, (0 : R)) = (0, 0) :=
  w2Nsmul_zero_el p c.val

lemma w2Zsmul_one (x : W2 R) : w2Zsmul p 1 x = x := by
  have h1 : (1 : ZMod (p ^ 2)).val = 1 := by
    have : Fact (1 < p ^ 2) := ⟨by have := (Fact.out : p.Prime).two_le; nlinarith⟩
    exact ZMod.val_one (p ^ 2)
  rw [w2Zsmul, h1, w2Nsmul_one]

lemma w2Zsmul_natCast (n : ℕ) (x : W2 R) : w2Zsmul p (n : ZMod (p ^ 2)) x = w2Nsmul p n x := by
  rw [w2Zsmul, ZMod.val_natCast, w2Nsmul_mod_p_sq]

lemma w2Zsmul_add (c d : ZMod (p ^ 2)) (x : W2 R) :
    w2Zsmul p (c + d) x = w2Add p (w2Zsmul p c x) (w2Zsmul p d x) := by
  rw [w2Zsmul, ZMod.val_add, w2Nsmul_mod_p_sq, w2Nsmul_add, w2Zsmul, w2Zsmul]

lemma w2Zsmul_w2Add (c : ZMod (p ^ 2)) (x y : W2 R) :
    w2Zsmul p c (w2Add p x y) = w2Add p (w2Zsmul p c x) (w2Zsmul p c y) :=
  w2Nsmul_w2Add p c.val x y

lemma w2Zsmul_w2Neg (c : ZMod (p ^ 2)) (x : W2 R) :
    w2Zsmul p c (w2Neg p x) = w2Neg p (w2Zsmul p c x) :=
  w2Nsmul_w2Neg p c.val x

lemma w2Zsmul_w2Sub (c : ZMod (p ^ 2)) (x y : W2 R) :
    w2Zsmul p c (w2Sub p x y) = w2Sub p (w2Zsmul p c x) (w2Zsmul p c y) :=
  w2Nsmul_w2Sub p c.val x y

lemma w2Zsmul_neg (c : ZMod (p ^ 2)) (x : W2 R) :
    w2Zsmul p (-c) x = w2Neg p (w2Zsmul p c x) := by
  apply w2Add_left_cancel p (z := w2Zsmul p c x)
  rw [← w2Zsmul_add, add_neg_cancel, w2Zsmul_zero, w2Add_neg]

lemma w2Zsmul_mul (c d : ZMod (p ^ 2)) (x : W2 R) :
    w2Zsmul p (c * d) x = w2Zsmul p c (w2Zsmul p d x) := by
  rw [w2Zsmul, ZMod.val_mul, w2Nsmul_mod_p_sq, mul_comm, w2Nsmul_mul, w2Zsmul, w2Zsmul]

lemma w2Zsmul_p (a b : R) : w2Zsmul p (p : ZMod (p ^ 2)) (a, b) = (0, a ^ p) := by
  rw [w2Zsmul_natCast, w2Nsmul_p]

lemma w2Zsmul_V (c : ZMod (p ^ 2)) (b : R) :
    w2Zsmul p c (w2V b) = w2V (zcast p (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) c) * b) := by
  rw [w2Zsmul, w2Nsmul_V]
  congr 1
  have h1 : (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) c) = (c.val : ZMod p) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val c]
    rw [map_natCast]
  rw [h1, zcast_natCast]

lemma w2Zsmul_fst (c : ZMod (p ^ 2)) (x : W2 R) :
    (w2Zsmul p c x).1 = zcast p (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) c) * x.1 := by
  have h1 : ∀ n : ℕ, (w2Nsmul p n x).1 = (n : R) * x.1 := by
    intro n; induction n with
    | zero => simp [w2Nsmul]
    | succ n ih => simp [w2Nsmul, w2Add, ih, add_mul]
  rw [w2Zsmul, h1]
  have h2 : (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) c) = (c.val : ZMod p) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val c]
    rw [map_natCast]
  rw [h2, zcast_natCast]

/-! #### Exact `W2Eq` Equivalence & Congruence Laws and Exact Sequence -/

lemma inW2WP_zero : InW2WP p (0, (0 : R)) :=
  ⟨(0, 0), by
    rw [w2Wp_eq, wp_zero, wittS1_zero_left, sub_zero]⟩

lemma inW2WP_add {x y : W2 R} (hx : InW2WP p x) (hy : InW2WP p y) : InW2WP p (w2Add p x y) := by
  obtain ⟨u, rfl⟩ := hx; obtain ⟨v, rfl⟩ := hy
  exact ⟨w2Add p u v, w2Wp_add p u v⟩

lemma inW2WP_neg {x : W2 R} (hx : InW2WP p x) : InW2WP p (w2Neg p x) := by
  obtain ⟨u, rfl⟩ := hx
  exact ⟨w2Neg p u, w2Wp_neg p u⟩

lemma inW2WP_sub {x y : W2 R} (hx : InW2WP p x) (hy : InW2WP p y) : InW2WP p (w2Sub p x y) := by
  obtain ⟨u, rfl⟩ := hx; obtain ⟨v, rfl⟩ := hy
  exact ⟨w2Sub p u v, w2Wp_sub p u v⟩

lemma inW2WP_nsmul (n : ℕ) {x : W2 R} (hx : InW2WP p x) : InW2WP p (w2Nsmul p n x) := by
  obtain ⟨u, rfl⟩ := hx
  exact ⟨w2Nsmul p n u, w2Wp_nsmul p n u⟩

lemma inW2WP_zsmul (c : ZMod (p ^ 2)) {x : W2 R} (hx : InW2WP p x) : InW2WP p (w2Zsmul p c x) :=
  inW2WP_nsmul p c.val hx

theorem w2Eq_refl (x : W2 R) : W2Eq p x x := by
  rw [W2Eq, w2Sub_self]; exact inW2WP_zero p

theorem w2Eq_symm {x y : W2 R} (h : W2Eq p x y) : W2Eq p y x := by
  rw [W2Eq, ← w2Neg_w2Sub]; exact inW2WP_neg p h

theorem w2Eq_trans {x y z : W2 R} (h1 : W2Eq p x y) (h2 : W2Eq p y z) : W2Eq p x z := by
  rw [W2Eq, ← w2Sub_trans_eq p x y z]; exact inW2WP_add p h1 h2

theorem w2Eq_add {x₁ y₁ x₂ y₂ : W2 R} (h1 : W2Eq p x₁ y₁) (h2 : W2Eq p x₂ y₂) :
    W2Eq p (w2Add p x₁ x₂) (w2Add p y₁ y₂) := by
  rw [W2Eq, w2Add_sub_add]; exact inW2WP_add p h1 h2

theorem w2Eq_neg {x y : W2 R} (h : W2Eq p x y) : W2Eq p (w2Neg p x) (w2Neg p y) := by
  have heq : w2Sub p (w2Neg p x) (w2Neg p y) = w2Neg p (w2Sub p x y) := by
    rw [w2Sub, w2Neg_w2Neg, w2Neg_w2Sub, w2Sub, w2Add_comm]
  rw [W2Eq, heq]; exact inW2WP_neg p h

theorem w2Eq_sub {x₁ y₁ x₂ y₂ : W2 R} (h1 : W2Eq p x₁ y₁) (h2 : W2Eq p x₂ y₂) :
    W2Eq p (w2Sub p x₁ x₂) (w2Sub p y₁ y₂) :=
  w2Eq_add p h1 (w2Eq_neg p h2)

theorem w2Eq_zsmul (c : ZMod (p ^ 2)) {x y : W2 R} (h : W2Eq p x y) :
    W2Eq p (w2Zsmul p c x) (w2Zsmul p c y) := by
  rw [W2Eq, ← w2Zsmul_w2Sub]; exact inW2WP_zsmul p c h

omit [Fact p.Prime] in
theorem w2Eq_frob (x : W2 R) : W2Eq p (w2Frob p x) x := ⟨x, rfl⟩

/-- `p • [(a, b)]_2 = [(0, a)]_2 = V([a]_1)` in `W_2(R) / ℘_2(W_2(R))`! -/
theorem w2Eq_zsmul_p (a b : R) : W2Eq p (w2Zsmul p (p : ZMod (p ^ 2)) (a, b)) (w2V a) := by
  rw [w2Zsmul_p]
  change W2Eq p (w2V (a ^ p)) (w2V a)
  rw [W2Eq, w2V_sub]
  exact ⟨w2V a, w2Wp_V p a⟩

/-- **Exact Sequence (Right Projection):** `(a, b) ∈ ℘_2(W_2(R)) → a ∈ ℘_1(R)`. -/
theorem inW2WP_fst {x : W2 R} (h : InW2WP p x) : InWP p x.1 := by
  obtain ⟨⟨u, v⟩, huv⟩ := h
  rw [w2Wp_eq] at huv
  exact ⟨u, congrArg Prod.fst huv⟩

theorem w2Eq_fst {x y : W2 R} (h : W2Eq p x y) : ASEq p x.1 y.1 := by
  have hf := inW2WP_fst p h
  rw [w2Sub_eq_delta] at hf
  exact hf

/-- **Exact Sequence (Left Injection):** `V(b) = (0, b) ∈ ℘_2(W_2(R)) ↔ b ∈ ℘_1(R)`! -/
theorem inW2WP_V_iff (b : R) : InW2WP p (w2V b) ↔ InWP p b := by
  constructor
  · rintro ⟨⟨u, v⟩, huv⟩
    rw [w2Wp_eq] at huv
    have hu : wp p u = 0 := congrArg Prod.fst huv
    have hv : wp p v - wittS1 p u (wp p u) = b := congrArg Prod.snd huv
    rw [hu, wittS1_zero_right, sub_zero] at hv
    exact ⟨v, hv⟩
  · rintro ⟨v, rfl⟩
    exact ⟨w2V v, w2Wp_V p v⟩

theorem w2Eq_V_iff (a b : R) : W2Eq p (w2V a) (w2V b) ↔ ASEq p a b := by
  rw [W2Eq, w2V_sub, inW2WP_V_iff, ASEq]

/-- Ring homomorphisms commute with `w2Add`, `w2Neg`, `w2Sub`, `w2Zsmul`, `w2Wp`! -/
def w2Map {S : Type*} [CommRing S] (φ : R →+* S) (x : W2 R) : W2 S := (φ x.1, φ x.2)

omit [Fact p.Prime] in
lemma w2Map_add {S : Type*} [CommRing S] [CharP S p] (φ : R →+* S) (x y : W2 R) :
    w2Map φ (w2Add p x y) = w2Add p (w2Map φ x) (w2Map φ y) := by
  apply Prod.ext <;> simp [w2Map, w2Add, wittS1_map]

omit [Fact p.Prime] in
lemma w2Map_neg {S : Type*} [CommRing S] [CharP S p] (φ : R →+* S) (x : W2 R) :
    w2Map φ (w2Neg p x) = w2Neg p (w2Map φ x) := by
  apply Prod.ext <;> simp [w2Map, w2Neg, wittS1_map]

omit [Fact p.Prime] in
lemma w2Map_sub {S : Type*} [CommRing S] [CharP S p] (φ : R →+* S) (x y : W2 R) :
    w2Map φ (w2Sub p x y) = w2Sub p (w2Map φ x) (w2Map φ y) := by
  rw [w2Sub, w2Map_add, w2Map_neg, w2Sub]

omit [Fact p.Prime] in
lemma w2Map_nsmul {S : Type*} [CommRing S] [CharP S p] (φ : R →+* S) (n : ℕ) (x : W2 R) :
    w2Map φ (w2Nsmul p n x) = w2Nsmul p n (w2Map φ x) := by
  induction n with
  | zero => simp [w2Nsmul, w2Map]
  | succ n ih => rw [w2Nsmul, w2Map_add, ih, w2Nsmul]

omit [Fact p.Prime] in
lemma w2Map_zsmul {S : Type*} [CommRing S] [CharP S p] (φ : R →+* S) (c : ZMod (p ^ 2)) (x : W2 R) :
    w2Map φ (w2Zsmul p c x) = w2Zsmul p c (w2Map φ x) :=
  w2Map_nsmul p φ c.val x

omit [Fact p.Prime] in
lemma w2Map_wp {S : Type*} [CommRing S] [CharP S p] (φ : R →+* S) (x : W2 R) :
    w2Map φ (w2Wp p x) = w2Wp p (w2Map φ x) := by
  rw [w2Wp, w2Map_sub, w2Wp]
  congr 1
  apply Prod.ext <;> simp [w2Map, w2Frob]

omit [Fact p.Prime] in
lemma inW2WP_map {S : Type*} [CommRing S] [CharP S p] (φ : R →+* S) {x : W2 R}
    (hx : InW2WP p x) : InW2WP p (w2Map φ x) := by
  obtain ⟨u, rfl⟩ := hx
  exact ⟨w2Map φ u, (w2Map_wp p φ u).symm⟩

omit [Fact p.Prime] in
lemma w2Eq_map {S : Type*} [CommRing S] [CharP S p] (φ : R →+* S) {x y : W2 R}
    (h : W2Eq p x y) : W2Eq p (w2Map φ x) (w2Map φ y) := by
  rw [W2Eq, ← w2Map_sub]
  exact inW2WP_map p φ h

/-! #### Finite Witt Sums `w2FinSum` over `Fin m` -/

/-- Ordered Witt sum `∑_{i : Fin m}^{W_2} f i` in `W_2(R)` (associative & commutative!). -/
def w2FinSum : ∀ {m : ℕ}, (Fin m → W2 R) → W2 R
  | 0, _ => (0, 0)
  | _ + 1, f => w2Add p (f 0) (w2FinSum (fun i => f i.succ))

omit [Fact p.Prime] in
lemma w2FinSum_zero {m : ℕ} : w2FinSum p (fun _ : Fin m => (0, (0 : R))) = (0, 0) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [w2FinSum, ih, w2Add_zero]

lemma w2FinSum_add {m : ℕ} (f g : Fin m → W2 R) :
    w2FinSum p (fun i => w2Add p (f i) (g i)) = w2Add p (w2FinSum p f) (w2FinSum p g) := by
  induction m with
  | zero => simp [w2FinSum, w2Add_zero]
  | succ m ih =>
    simp only [w2FinSum, ih]
    calc w2Add p (w2Add p (f 0) (g 0)) (w2Add p (w2FinSum p (fun i => f i.succ)) (w2FinSum p (fun i => g i.succ)))
        = w2Add p (f 0) (w2Add p (g 0) (w2Add p (w2FinSum p (fun i => f i.succ)) (w2FinSum p (fun i => g i.succ)))) :=
            w2Add_assoc p _ _ _
      _ = w2Add p (f 0) (w2Add p (w2FinSum p (fun i => f i.succ)) (w2Add p (g 0) (w2FinSum p (fun i => g i.succ)))) := by
            congr 1; rw [← w2Add_assoc, w2Add_comm p (g 0), w2Add_assoc]
      _ = w2Add p (w2Add p (f 0) (w2FinSum p (fun i => f i.succ))) (w2Add p (g 0) (w2FinSum p (fun i => g i.succ))) :=
            (w2Add_assoc p _ _ _).symm

lemma w2FinSum_neg {m : ℕ} (f : Fin m → W2 R) :
    w2FinSum p (fun i => w2Neg p (f i)) = w2Neg p (w2FinSum p f) := by
  induction m with
  | zero =>
    dsimp [w2FinSum]
    apply Prod.ext <;> simp [w2Neg, wittS1_zero_left]
  | succ m ih =>
    simp only [w2FinSum, ih, w2Neg_w2Add]

lemma w2FinSum_sub {m : ℕ} (f g : Fin m → W2 R) :
    w2FinSum p (fun i => w2Sub p (f i) (g i)) = w2Sub p (w2FinSum p f) (w2FinSum p g) := by
  simp only [w2Sub, w2FinSum_add, w2FinSum_neg]

lemma w2FinSum_zsmul {m : ℕ} (c : ZMod (p ^ 2)) (f : Fin m → W2 R) :
    w2FinSum p (fun i => w2Zsmul p c (f i)) = w2Zsmul p c (w2FinSum p f) := by
  induction m with
  | zero => simp [w2FinSum, w2Zsmul_zero_el]
  | succ m ih =>
    simp only [w2FinSum, ih, w2Zsmul_w2Add]

omit [Fact p.Prime] in
lemma w2FinSum_congr {m : ℕ} {f g : Fin m → W2 R} (h : ∀ i, f i = g i) :
    w2FinSum p f = w2FinSum p g := by
  congr 1; exact funext h

lemma w2FinSum_comm {m n : ℕ} (f : Fin m → Fin n → W2 R) :
    w2FinSum p (fun i => w2FinSum p (fun j => f i j)) =
      w2FinSum p (fun j => w2FinSum p (fun i => f i j)) := by
  induction m with
  | zero => simp [w2FinSum, w2FinSum_zero]
  | succ m ih =>
    simp only [w2FinSum, ih, ← w2FinSum_add]

omit [Fact p.Prime] in
lemma w2FinSum_single {m : ℕ} (k : Fin m) (x : W2 R) :
    w2FinSum p (fun i : Fin m => if i = k then x else (0, 0)) = x := by
  induction m with
  | zero => exact k.elim0
  | succ m ih =>
    rw [w2FinSum]
    refine Fin.cases ?_ ?_ k
    · simp only [↓reduceIte]
      have htail : (fun i : Fin m => if i.succ = (0 : Fin (m + 1)) then x else (0, (0 : R))) =
          fun _ => (0, 0) := funext fun i => by simp [Fin.succ_ne_zero]
      rw [htail, w2FinSum_zero, w2Add_zero]
    · intro k'
      have hne0 : (0 : Fin (m + 1)) ≠ k'.succ := (Fin.succ_ne_zero k').symm
      simp only [hne0, ↓reduceIte, zero_w2Add]
      have htail : (fun i : Fin m => if i.succ = k'.succ then x else (0, (0 : R))) =
          fun i => if i = k' then x else (0, 0) := funext fun i => by simp [Fin.succ_inj]
      rw [htail, ih k']

omit [Fact p.Prime] in
lemma w2FinSum_fst {m : ℕ} (f : Fin m → W2 R) :
    (w2FinSum p f).1 = ∑ i : Fin m, (f i).1 := by
  induction m with
  | zero => simp [w2FinSum]
  | succ m ih => rw [w2FinSum, Fin.sum_univ_succ, ← ih]; rfl

omit [Fact p.Prime] in
lemma w2FinSum_V {m : ℕ} (f : Fin m → R) :
    w2FinSum p (fun i => w2V (f i)) = w2V (∑ i : Fin m, f i) := by
  induction m with
  | zero => simp [w2FinSum, w2V]
  | succ m ih => rw [w2FinSum, ih, w2V_add, Fin.sum_univ_succ]

omit [Fact p.Prime] in
lemma w2FinSum_map {S : Type*} [CommRing S] [CharP S p] (φ : R →+* S) {m : ℕ} (f : Fin m → W2 R) :
    w2Map φ (w2FinSum p f) = w2FinSum p (fun i => w2Map φ (f i)) := by
  induction m with
  | zero => simp [w2FinSum, w2Map]
  | succ m ih => rw [w2FinSum, w2Map_add, ih, w2FinSum]

lemma w2Eq_finSum {m : ℕ} {f g : Fin m → W2 R} (h : ∀ i, W2Eq p (f i) (g i)) :
    W2Eq p (w2FinSum p f) (w2FinSum p g) := by
  induction m with
  | zero => exact w2Eq_refl p _
  | succ m ih => exact w2Eq_add p (h 0) (ih fun i => h i.succ)

/-- `ZMod (p^2)`-linear combination of `m` Witt vectors in `W_2(R)`. -/
def w2LinComb {m : ℕ} (W : Fin m → W2 R) (c : Fin m → ZMod (p ^ 2)) : W2 R :=
  w2FinSum p (fun i => w2Zsmul p (c i) (W i))

omit [Fact p.Prime] in
lemma w2LinComb_zero {m : ℕ} (W : Fin m → W2 R) : w2LinComb p W 0 = (0, 0) := by
  unfold w2LinComb
  have h : (fun i : Fin m => w2Zsmul p ((0 : Fin m → ZMod (p ^ 2)) i) (W i)) = fun _ => (0, 0) :=
    funext fun i => w2Zsmul_zero p (W i)
  rw [h, w2FinSum_zero]

lemma w2LinComb_add {m : ℕ} (W : Fin m → W2 R) (c d : Fin m → ZMod (p ^ 2)) :
    w2LinComb p W (c + d) = w2Add p (w2LinComb p W c) (w2LinComb p W d) := by
  unfold w2LinComb
  simp only [Pi.add_apply, w2Zsmul_add, w2FinSum_add]

lemma w2LinComb_smul {m : ℕ} (W : Fin m → W2 R) (a : ZMod (p ^ 2)) (c : Fin m → ZMod (p ^ 2)) :
    w2LinComb p W (a • c) = w2Zsmul p a (w2LinComb p W c) := by
  unfold w2LinComb
  simp only [Pi.smul_apply, smul_eq_mul, w2Zsmul_mul, w2FinSum_zsmul]

omit [Fact p.Prime] in
lemma w2LinComb_map {S : Type*} [CommRing S] [CharP S p] (φ : R →+* S) {m : ℕ}
    (W : Fin m → W2 R) (c : Fin m → ZMod (p ^ 2)) :
    w2Map φ (w2LinComb p W c) = w2LinComb p (fun i => w2Map φ (W i)) c := by
  unfold w2LinComb
  rw [w2FinSum_map]
  exact w2FinSum_congr p fun i => w2Map_zsmul p φ (c i) (W i)

lemma w2LinComb_fst {m : ℕ} (W : Fin m → W2 R) (c : Fin m → ZMod (p ^ 2)) :
    (w2LinComb p W c).1 =
      ∑ i : Fin m, zcast p (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (c i)) * (W i).1 := by
  unfold w2LinComb
  rw [w2FinSum_fst]
  refine Finset.sum_congr rfl fun i _ => w2Zsmul_fst p (c i) (W i)

end GroupLaws

/-! #### Henselian Maximal Ideal Lemma for `W_2(L)` -/

section HenselianW2

variable {L : Type*} [Field L] [CharP L p]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))

/-- From `hHensel : ∀ u, v u < 1 → InWP p u`, every `a ∈ 𝔪_L` has a root `u ∈ 𝔪_L` of `u^p - u = a`! -/
theorem exists_wp_val_lt_one (hHensel : ∀ u : L, v u < 1 → InWP p u)
    {a : L} (ha : v a < 1) : ∃ u : L, wp p u = a ∧ v u < 1 := by
  obtain ⟨u₀, hu₀⟩ := hHensel a ha
  -- `∏_{c : ZMod p} (u₀ - zcast p c) = u₀^p - u₀ = a`, so at least one factor has `v < 1`!
  have hprod : ∏ c : ZMod p, (u₀ - zcast p c) = a := by
    have h := prod_sub_zcast_mul p u₀ (1 : L)
    simp only [mul_one, one_pow, one_mul] at h
    exact h.trans hu₀
  have hex : ∃ c : ZMod p, v (u₀ - zcast p c) < 1 := by
    by_contra! hall
    have hge1 : 1 ≤ ∏ c : ZMod p, v (u₀ - zcast p c) :=
      Finset.one_le_prod fun c _ => hall c
    rw [← map_prod, hprod] at hge1
    exact not_lt_of_ge hge1 ha
  obtain ⟨c, hc⟩ := hex
  refine ⟨u₀ - zcast p c, ?_, hc⟩
  rw [wp_sub, show wp p (zcast p c : L) = 0 by unfold wp; rw [zcast_pow_p, sub_self], sub_zero, hu₀]

lemma val_wittS1_lt_one {a b : L} (ha : v a < 1) (hb : v b < 1) : v (wittS1 p a b) < 1 := by
  rw [val_lt_one_iff_hasValGt_zero] at ha hb ⊢
  unfold wittS1
  apply hasValGt_sum
  intro k hk
  have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
  have hkp : k < p := (Finset.mem_Ico.mp hk).2
  have hzc := hasValGe_zcast v p (wittCarryCoeff p k)
  have hpow1 := hasValGt_pow v ha hk1
  have hpow2 := hasValGt_pow v hb (show 1 ≤ p - k by omega)
  have h1 := hasValGt_mul_of_ge_gt v hzc hpow1
  have h2 := hasValGt_mul_of_ge_gt v (h1.imp_right le_of_lt) hpow2
  simpa using h2

/-- Over any valued field `(L, v)` of char `p` with `𝔪_L ⊆ ℘_1(L)`, `W_2(𝔪_L) ⊆ ℘_2(W_2(L))`! -/
theorem inW2WP_of_val_lt_one (hHensel : ∀ u : L, v u < 1 → InWP p u)
    {a b : L} (ha : v a < 1) (hb : v b < 1) : InW2WP p (a, b) := by
  obtain ⟨u, hu, huv⟩ := exists_wp_val_lt_one p v hHensel ha
  have hcarry : v (b + wittS1 p u a) < 1 :=
    lt_of_le_of_lt (v.map_add b (wittS1 p u a)) (max_lt hb (val_wittS1_lt_one p v huv ha))
  obtain ⟨w, hw⟩ := hHensel _ hcarry
  refine ⟨(u, w), ?_⟩
  rw [w2Wp_eq, hu, hw]
  simp

/-- If `a ∈ 𝔪_L`, then `(a, b) ≡_2 (0, b) (mod ℘_2(W_2(L)))` for EVERY `b ∈ L`! -/
theorem w2Eq_V_of_fst_val_lt_one (hHensel : ∀ u : L, v u < 1 → InWP p u)
    {a b : L} (ha : v a < 1) : W2Eq p (a, b) (w2V b) := by
  rw [W2Eq, w2Sub_V]
  simpa [sub_self] using inW2WP_of_val_lt_one p v hHensel ha (by rw [map_zero]; exact zero_lt_one)

end HenselianW2

end WittCore

/-! ### Section 2: Canonical Polynomial `W_2`-Reduction & `W_2`-Collapsed Submodule `V^(2)(x₀, r)` -/

section W2PolyCollapse

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]

/-- Explicit witness polynomial `U = asReduceU p f ∈ X L[X]` satisfying `f = asReduce p f + ℘_1(U)`! -/
def asReduceU (f : Polynomial L) : Polynomial L :=
  ∑ n ∈ f.support,
    ∑ s ∈ Finset.range (splitP p n).1,
      Polynomial.monomial (p ^ s * (splitP p n).2)
        (frobInv p ((splitP p n).1 - s) (f.coeff n))

theorem asReduceU_coeff_zero (f : Polynomial L) : (asReduceU p f).coeff 0 = 0 := by
  unfold asReduceU
  rw [coeff_finset_sum]
  apply Finset.sum_eq_zero
  intro n _
  rw [coeff_finset_sum]
  apply Finset.sum_eq_zero
  intro s hs
  have he : 0 < (splitP p n).1 := Nat.pos_of_ne_zero (by
    have hlt := Finset.mem_range.mp hs; omega)
  have hn0 : n ≠ 0 := by
    intro h0; subst h0; rw [splitP_zero] at he; omega
  have hk_pos : 0 < (splitP p n).2 := splitP_snd_pos p hn0
  have hpos : 0 < p ^ s * (splitP p n).2 :=
    Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos s) hk_pos
  rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right_iff]
  intro h; omega

theorem asReduceU_eval_zero (f : Polynomial L) : (asReduceU p f).eval 0 = 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, asReduceU_coeff_zero]

/-- Exact polynomial identity `wp p (asReduceU p f) = f - asReduce p f`! -/
theorem wp_asReduceU (f : Polynomial L) : wp p (asReduceU p f) = f - asReduce p f := by
  unfold asReduceU
  rw [wp_sum]
  have hdiff : f - asReduce p f =
      ∑ n ∈ f.support, (Polynomial.monomial n (f.coeff n) -
        Polynomial.monomial (splitP p n).2 (frobInv p (splitP p n).1 (f.coeff n))) := by
    rw [Finset.sum_sub_distrib]; congr 1; exact f.as_sum_support
  rw [hdiff]
  apply Finset.sum_congr rfl
  intro n _
  set e := (splitP p n).1
  set k := (splitP p n).2
  have hn : n = p ^ e * k := (splitP_spec p n).1
  rw [wp_sum]
  -- Telescope: `∑_{s < e} (M_{s+1} - M_s) = M_e - M_0` where `M_s = monomial (p^s k) (frobInv (e - s) c)`!
  have htele : ∀ t : ℕ, t ≤ e →
      ∑ s ∈ Finset.range t,
        wp p (Polynomial.monomial (p ^ s * k) (frobInv p (e - s) (f.coeff n))) =
      Polynomial.monomial (p ^ t * k) (frobInv p (e - t) (f.coeff n)) -
        Polynomial.monomial k (frobInv p e (f.coeff n)) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      rw [Finset.sum_range_succ, ih (by omega)]
      have hterm : wp p (Polynomial.monomial (p ^ t * k) (frobInv p (e - t) (f.coeff n))) =
          Polynomial.monomial (p ^ (t + 1) * k) (frobInv p (e - (t + 1)) (f.coeff n)) -
            Polynomial.monomial (p ^ t * k) (frobInv p (e - t) (f.coeff n)) := by
        simp only [wp, Polynomial.monomial_pow]
        congr 1
        have hdeg : p ^ t * k * p = p ^ (t + 1) * k := by rw [pow_succ]; ring
        have hsub : e - t = (e - (t + 1)) + 1 := by omega
        have hfrob : (frobInv p (e - t) (f.coeff n)) ^ p = frobInv p (e - (t + 1)) (f.coeff n) := by
          rw [hsub, frobInv_succ, frobeniusEquiv_symm_pow_p]
        rw [hdeg, hfrob]
      rw [hterm]; ring
  rw [htele e le_rfl, Nat.sub_self, frobInv_zero, ← hn]

/-- Exact `W_2(L[X])` reduction of the first coordinate to `asReduce p w.1` modulo `℘_2(W_2(L[X]))`! -/
def w2ReduceFst (w : W2 (Polynomial L)) : W2 (Polynomial L) :=
  let rF := asReduce p w.1
  let U := asReduceU p w.1
  let wpU := wp p U
  (rF, w.2 + wittS1 p U wpU - wittS1 p rF wpU)

theorem w2ReduceFst_sub_mem_wp_poly (w : W2 (Polynomial L)) :
    InW2WP p (w2Sub p w (w2ReduceFst p w)) := by
  refine ⟨(asReduceU p w.1, 0), ?_⟩
  apply w2Add_right_cancel p (z := w2ReduceFst p w)
  rw [w2Sub_add_cancel]
  rw [w2Wp_eq, wp_zero, zero_sub]
  dsimp only [w2ReduceFst, w2Add]
  apply Prod.ext
  · rw [wp_asReduceU]; ring
  · rw [wittS1_comm p (wp p (asReduceU p w.1)) (asReduce p w.1)]; ring

theorem w2ReduceFst_eq_eval (w : W2 (Polynomial L)) (x : L) :
    W2Eq p (w2Eval w x) (w2Eval (w2ReduceFst p w) x) := by
  have h := w2Eq_map p (Polynomial.evalRingHom x) (w2ReduceFst_sub_mem_wp_poly p w)
  simpa [w2Map, w2Eval] using h

/-- Canonical secondary polynomial `H = w2SecondaryPoly p w ∈ X L[X]` from reducing
`w(Z) -_W w(0)` modulo `℘_2(W_2(L[Z]))`! -/
def w2SecondaryPoly (w : W2 (Polynomial L)) : Polynomial L :=
  let Δw := w2Sub p w (Polynomial.C (w.1.eval 0), Polynomial.C (w.2.eval 0))
  (w2ReduceFst p Δw).2

theorem w2SecondaryPoly_eval_zero (w : W2 (Polynomial L)) :
    (w2SecondaryPoly p w).eval 0 = 0 := by
  unfold w2SecondaryPoly w2ReduceFst
  dsimp only
  set Δw := w2Sub p w (Polynomial.C (w.1.eval 0), Polynomial.C (w.2.eval 0))
  have hΔ0 : w2Eval Δw 0 = (0, 0) := by
    have h1 : w2Eval Δw 0 = w2Sub p (w2Eval w 0) (w2Eval w 0) := by
      have hm := w2Map_sub p (Polynomial.evalRingHom (0 : L)) w
        (Polynomial.C (w.1.eval 0), Polynomial.C (w.2.eval 0))
      simpa [w2Map, w2Eval, Δw] using hm
    rw [h1, w2Sub_self]
  have hΔ1 : Δw.1.eval 0 = 0 := congrArg Prod.fst hΔ0
  have hΔ2 : Δw.2.eval 0 = 0 := congrArg Prod.snd hΔ0
  have hU0 : (asReduceU p Δw.1).eval 0 = 0 := asReduceU_eval_zero p Δw.1
  have hwp0 : (wp p (asReduceU p Δw.1)).eval 0 = 0 := by
    simp [wp, Polynomial.eval_sub, Polynomial.eval_pow, hU0, (Fact.out : p.Prime).ne_zero]
  have hmap1 := wittS1_map p (Polynomial.evalRingHom (0 : L)) (asReduceU p Δw.1) (wp p (asReduceU p Δw.1))
  have hmap2 := wittS1_map p (Polynomial.evalRingHom (0 : L)) (asReduce p Δw.1) (wp p (asReduceU p Δw.1))
  simp only [Polynomial.eval_sub, Polynomial.eval_add, hΔ2]
  change (0 + Polynomial.evalRingHom (0 : L) (wittS1 p (asReduceU p Δw.1) (wp p (asReduceU p Δw.1)))) -
      Polynomial.evalRingHom (0 : L) (wittS1 p (asReduce p Δw.1) (wp p (asReduceU p Δw.1))) = 0
  rw [hmap1, hmap2]
  change (0 + wittS1 p ((asReduceU p Δw.1).eval 0) ((wp p (asReduceU p Δw.1)).eval 0)) -
      wittS1 p ((asReduce p Δw.1).eval 0) ((wp p (asReduceU p Δw.1)).eval 0) = 0
  rw [hwp0, wittS1_zero_right, wittS1_zero_right]; ring

/-- Key decomposition identity: for EVERY `w : W2 (Polynomial L)` and EVERY `z : L`,
`w(z) -_W w(0) ≡_2 ((asReduce p ΔF).eval z, (w2SecondaryPoly p w).eval z)`! -/
theorem w2Sub_zero_eq_secondary_eval (w : W2 (Polynomial L)) (z : L) :
    W2Eq p (w2Sub p (w2Eval w z) (w2Eval w 0))
      ((asReduce p (w.1 - Polynomial.C (w.1.eval 0))).eval z, (w2SecondaryPoly p w).eval z) := by
  set Δw := w2Sub p w (Polynomial.C (w.1.eval 0), Polynomial.C (w.2.eval 0))
  have hΔz : w2Eval Δw z = w2Sub p (w2Eval w z) (w2Eval w 0) := by
    have hm := w2Map_sub p (Polynomial.evalRingHom z) w
      (Polynomial.C (w.1.eval 0), Polynomial.C (w.2.eval 0))
    simpa [w2Map, w2Eval, Δw] using hm
  have hΔ1 : Δw.1 = w.1 - Polynomial.C (w.1.eval 0) := by
    dsimp [Δw]; rw [w2Sub_eq_delta]
  have hred := w2ReduceFst_eq_eval p Δw z
  rw [hΔz] at hred
  have hrhs : w2Eval (w2ReduceFst p Δw) z =
      ((asReduce p (w.1 - Polynomial.C (w.1.eval 0))).eval z, (w2SecondaryPoly p w).eval z) := by
    apply Prod.ext
    · dsimp [w2Eval, w2ReduceFst]; rw [hΔ1]
    · rfl
  rwa [hrhs] at hred

/-- When `w.1` is `W_1`-collapsed at `r`, `(asReduce p (w.1 - C (w.1.eval 0))).eval z ∈ 𝔪_L`
for every `z` with `HasValGt v z r`, hence `w(z) -_W w(0) ≡_2 V((w2SecondaryPoly p w).eval z)`! -/
theorem w2Sub_zero_eq_V_secondary (hHensel : ∀ u : L, v u < 1 → InWP p u)
    {w : W2 (Polynomial L)} {r : ℝ} (hcol : IsCollapsedAt v p w.1 r)
    {z : L} (hz : HasValGt v z r) :
    W2Eq p (w2Sub p (w2Eval w z) (w2Eval w 0)) (w2V ((w2SecondaryPoly p w).eval z)) := by
  have h1 := w2Sub_zero_eq_secondary_eval p w z
  apply w2Eq_trans p h1
  apply w2Eq_V_of_fst_val_lt_one p v hHensel
  rw [val_lt_one_iff_hasValGt_zero]
  set rF := asReduce p (w.1 - Polynomial.C (w.1.eval 0))
  have hrF0 : rF.coeff 0 = 0 := by
    dsimp [rF]; rw [asReduce_coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
      Polynomial.coeff_zero_eq_eval_zero, sub_self]
  rw [Polynomial.eval_eq_sum]
  unfold Polynomial.sum
  apply hasValGt_sum
  intro j _
  dsimp only
  by_cases hj0 : j = 0
  · subst hj0; rw [hrF0, zero_mul]; exact hasValGt_zero v 0
  · by_cases hd : p ∣ j
    · rw [asReduce_coeff_dvd p _ hj0 hd, zero_mul]; exact hasValGt_zero v 0
    · have hcoeff : rF.coeff j = (asReduce p w.1).coeff j := by
        dsimp [rF]; rw [asReduce_sub, Polynomial.coeff_sub]
        have hC : asReduce p (Polynomial.C (w.1.eval 0)) = Polynomial.C (w.1.eval 0) := by
          rw [← Polynomial.monomial_zero_left, asReduce_monomial, splitP_zero, frobInv_zero]
        rw [hC, Polynomial.coeff_C, ite_eq_right_iff.mpr fun h => absurd h hj0, sub_zero]
      rw [hcoeff]
      have hge := hcol j (Nat.pos_of_ne_zero hj0) hd
      have hpow := hasValGt_pow v hz (Nat.pos_of_ne_zero hj0)
      have hmul := hasValGt_mul_of_ge_gt v hge hpow
      simpa using hmul

/-- **Algebraic `W_2`-Collapse Predicate at radius `r`:**
`w = (F, G) ∈ W_2(L[Z])` is `W_2`-collapsed at `r` iff `F` is `W_1`-collapsed at `r` AND
its canonical secondary polynomial `H = w2SecondaryPoly p w` is `W_1`-collapsed at `r`. -/
def IsW2CollapsedAt (w : W2 (Polynomial L)) (r : ℝ) : Prop :=
  IsCollapsedAt v p w.1 r ∧ IsCollapsedAt v p (w2SecondaryPoly p w) r

/-- Every `W_2`-collapsed polynomial Witt vector is constant modulo `℘_2(W_2(L))` on `B°(0, r)`! -/
theorem isW2CollapsedAt_eval_w2Eq (hHensel : ∀ u : L, v u < 1 → InWP p u)
    {w : W2 (Polynomial L)} {r : ℝ} (hcol : IsW2CollapsedAt v p w r)
    {z : L} (hz : HasValGt v z r) :
    W2Eq p (w2Eval w z) (w2Eval w 0) := by
  have h1 := w2Sub_zero_eq_V_secondary v p hHensel hcol.1 hz
  have h2 := isCollapsedAt_eval_asEq v p hHensel hcol.2 hz
  rw [w2SecondaryPoly_eval_zero] at h2
  have h3 : W2Eq p (w2V ((w2SecondaryPoly p w).eval z)) (0, 0) := by
    change W2Eq p (w2V ((w2SecondaryPoly p w).eval z)) (w2V 0)
    rw [w2Eq_V_iff]; exact h2
  have h4 := w2Eq_trans p h1 h3
  rw [W2Eq, w2Sub_zero] at h4
  exact h4

/-! #### Algebraic Closure of `IsW2CollapsedAt` under `W_2`-Group Operations (Purely Polynomial!) -/

/-- Helper: if two polynomials `f, g` have every positive-degree coeff `j ≥ 1` satisfying
`HasValGe v (coeff j) (-j * r)` and constant term `0`, then their product `f * g` also does! -/
theorem hasValGe_mul_poly_coeff {f g : Polynomial L} {r : ℝ}
    (hf : ∀ j : ℕ, HasValGe v (f.coeff j) (-(j : ℝ) * r))
    (hg : ∀ j : ℕ, HasValGe v (g.coeff j) (-(j : ℝ) * r)) (n : ℕ) :
    HasValGe v ((f * g).coeff n) (-(n : ℝ) * r) := by
  rw [Polynomial.coeff_mul]
  apply hasValGe_sum
  intro ij hij
  have hsum : ij.1 + ij.2 = n := by simpa using hij
  have hmul := hasValGe_mul v (hf ij.1) (hg ij.2)
  apply hasValGe_mono v _ hmul
  have hcast : (n : ℝ) = (ij.1 : ℝ) + (ij.2 : ℝ) := by exact_mod_cast hsum.symm
  rw [hcast]; ring_nf; exact le_rfl

theorem hasValGe_pow_poly_coeff {f : Polynomial L} {r : ℝ}
    (hf : ∀ j : ℕ, HasValGe v (f.coeff j) (-(j : ℝ) * r)) (k n : ℕ) :
    HasValGe v ((f ^ k).coeff n) (-(n : ℝ) * r) := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs with h0
    · subst h0; simp only [Nat.cast_zero, neg_zero, zero_mul]; exact Or.inr (by rw [addVal_one])
    · exact hasValGe_zero v _
  | succ k ih =>
    rw [pow_succ]
    exact hasValGe_mul_poly_coeff v ih hf n

/-- Polynomial Witt carry of two collapsed zero-constant polynomials is `W_1`-collapsed at `r`! -/
theorem isCollapsedAt_wittS1_of_all_ge {f g : Polynomial L} {r : ℝ}
    (hf : ∀ j : ℕ, HasValGe v (f.coeff j) (-(j : ℝ) * r))
    (hg : ∀ j : ℕ, HasValGe v (g.coeff j) (-(j : ℝ) * r)) :
    IsCollapsedAt v p (wittS1 p f g) r := by
  apply isCollapsedAt_of_all_coeffs v p
  intro n _
  unfold wittS1
  rw [coeff_finset_sum]
  apply hasValGe_sum
  intro k _
  have hC : (zcast p (wittCarryCoeff p k) : Polynomial L) = Polynomial.C (zcast p (wittCarryCoeff p k) : L) := by
    have h1 : ∀ c : ZMod p, (zcast p c : Polynomial L) = Polynomial.C (zcast p c : L) := by
      intro c
      rw [← ZMod.natCast_zmod_val c, zcast_natCast, zcast_natCast, map_natCast]
    exact h1 _
  rw [hC, mul_assoc, Polynomial.coeff_C_mul]
  have hmul := hasValGe_mul v (hasValGe_zcast v p (wittCarryCoeff p k))
    (hasValGe_mul_poly_coeff v (hasValGe_pow_poly_coeff v hf k) (hasValGe_pow_poly_coeff v hg (p - k)) n)
  simpa using hmul

theorem asReduce_all_ge_of_collapsed {f : Polynomial L} {r : ℝ} (h0 : f.coeff 0 = 0)
    (hcol : IsCollapsedAt v p f r) (j : ℕ) :
    HasValGe v ((asReduce p f).coeff j) (-(j : ℝ) * r) := by
  by_cases hj0 : j = 0
  · subst hj0; rw [asReduce_coeff_zero, h0]; exact hasValGe_zero v _
  · by_cases hd : p ∣ j
    · rw [asReduce_coeff_dvd p f hj0 hd]; exact hasValGe_zero v _
    · exact hcol j (Nat.pos_of_ne_zero hj0) hd

omit [CharP L p] [PerfectRing L p] in
/-- Exact polynomial injectivity of `℘_1` on `X L[X]` (`u(0) = 0 → wp p u = 0 → u = 0`). -/
theorem wp_poly_eq_zero_iff {u : Polynomial L} (hu0 : u.coeff 0 = 0) : wp p u = 0 ↔ u = 0 := by
  constructor
  · intro h
    by_contra hne
    have hpos : 0 < u.natDegree := by
      by_contra! hle
      have hd0 : u.natDegree = 0 := by omega
      have huC : u = Polynomial.C (u.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
      rw [hu0, map_zero] at huC
      exact hne huC
    have heq : u ^ p = u := sub_eq_zero.mp h
    have hdeg := congrArg Polynomial.natDegree heq
    rw [Polynomial.natDegree_pow] at hdeg
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    nlinarith
  · rintro rfl; exact wp_zero p

/-- Helper: comparing two polynomial representations `(rF, H₁) ≡_2 (rF, H₂) mod ℘_2(W_2(L[Z]))`
with `rF(0) = 0` forces `H₁ - H₂ ∈ ℘_1(L[Z])` (so `IsCollapsedAt H₁ r ↔ IsCollapsedAt H₂ r`)! -/
theorem isCollapsedAt_of_w2Eq_poly_same_fst {rF H₁ H₂ : Polynomial L} {r : ℝ}
    (h : W2Eq p (rF, H₁) (rF, H₂)) :
    IsCollapsedAt v p H₁ r ↔ IsCollapsedAt v p H₂ r := by
  have hsub : w2Sub p (rF, H₁) (rF, H₂) = w2V (H₁ - H₂) := by
    rw [w2Sub_eq_delta]; simp [w2V, wittS1_zero_right]
  rw [W2Eq, hsub, inW2WP_V_iff] at h
  constructor
  · exact isCollapsedAt_of_asEq_poly v p (by
      have heq : H₂ - H₁ = -(H₁ - H₂) := by ring
      rw [heq]; exact inWP_neg p h)
  · exact isCollapsedAt_of_asEq_poly v p h

theorem isW2CollapsedAt_zero (r : ℝ) : IsW2CollapsedAt v p (0, (0 : Polynomial L)) r := by
  refine ⟨isCollapsedAt_zero v p r, ?_⟩
  unfold w2SecondaryPoly w2ReduceFst
  have h0 : w2Sub p ((0 : Polynomial L), (0 : Polynomial L)) (Polynomial.C 0, Polynomial.C 0) = (0, 0) := by
    simp [w2Sub_self]
  simp only [Polynomial.eval_zero, h0, asReduce_zero, asReduceU, Polynomial.support_zero,
    Finset.sum_empty, wp_zero, wittS1_zero_left, add_zero, sub_zero]
  exact isCollapsedAt_zero v p r

/-- **Key Polynomial Closure Theorem:** `IsW2CollapsedAt v p w r` is closed under `w2Add`! -/
theorem isW2CollapsedAt_add {w₁ w₂ : W2 (Polynomial L)} {r : ℝ}
    (h1 : IsW2CollapsedAt v p w₁ r) (h2 : IsW2CollapsedAt v p w₂ r) :
    IsW2CollapsedAt v p (w2Add p w₁ w₂) r := by
  -- 1. First coordinate `(w₁ +_W w₂).1 = w₁.1 + w₂.1` is `W_1`-collapsed!
  have hfst : IsCollapsedAt v p (w2Add p w₁ w₂).1 r := isCollapsedAt_add v p h1.1 h2.1
  refine ⟨hfst, ?_⟩
  -- 2. Compare `w2ReduceFst Δ(w₁ + w₂)` against `w2Add (w2ReduceFst Δw₁) (w2ReduceFst Δw₂)`!
  let c₁ : W2 (Polynomial L) := (Polynomial.C (w₁.1.eval 0), Polynomial.C (w₁.2.eval 0))
  let c₂ : W2 (Polynomial L) := (Polynomial.C (w₂.1.eval 0), Polynomial.C (w₂.2.eval 0))
  let Δ₁ := w2Sub p w₁ c₁
  let Δ₂ := w2Sub p w₂ c₂
  have hc_add : (Polynomial.C ((w2Add p w₁ w₂).1.eval 0), Polynomial.C ((w2Add p w₁ w₂).2.eval 0)) =
      w2Add p c₁ c₂ := by
    have hm1 := w2Map_add p (Polynomial.evalRingHom (0 : L)) w₁ w₂
    have hm2 := w2Map_add p (Polynomial.C : L →+* Polynomial L) (w2Eval w₁ 0) (w2Eval w₂ 0)
    simpa [w2Map, w2Eval, c₁, c₂] using (congrArg (w2Map Polynomial.C) hm1).trans hm2
  let Δ₁₂ := w2Sub p (w2Add p w₁ w₂) (Polynomial.C ((w2Add p w₁ w₂).1.eval 0), Polynomial.C ((w2Add p w₁ w₂).2.eval 0))
  have hΔ₁₂_eq : Δ₁₂ = w2Add p Δ₁ Δ₂ := by
    dsimp [Δ₁₂, Δ₁, Δ₂]; rw [hc_add, w2Add_sub_add]
  -- Both `w2ReduceFst Δ₁₂` and `w2Add (w2ReduceFst Δ₁) (w2ReduceFst Δ₂)` are `W2Eq` to `Δ₁₂`
  -- AND have the SAME first coordinate `asReduce p Δ₁.1 + asReduce p Δ₂.1`!
  have heq_poly : W2Eq p (w2ReduceFst p Δ₁₂) (w2Add p (w2ReduceFst p Δ₁) (w2ReduceFst p Δ₂)) := by
    have ha : W2Eq p Δ₁₂ (w2ReduceFst p Δ₁₂) := w2ReduceFst_sub_mem_wp_poly p Δ₁₂
    have hb : W2Eq p Δ₁₂ (w2Add p (w2ReduceFst p Δ₁) (w2ReduceFst p Δ₂)) := by
      rw [hΔ₁₂_eq]
      exact w2Eq_add p (w2ReduceFst_sub_mem_wp_poly p Δ₁) (w2ReduceFst_sub_mem_wp_poly p Δ₂)
    exact w2Eq_trans p (w2Eq_symm p ha) hb
  have hfst_eq : (w2ReduceFst p Δ₁₂).1 = (w2Add p (w2ReduceFst p Δ₁) (w2ReduceFst p Δ₂)).1 := by
    dsimp [w2ReduceFst, w2Add]
    rw [hΔ₁₂_eq]
    exact asReduce_add p Δ₁.1 Δ₂.1
  have hiff : IsCollapsedAt v p (w2ReduceFst p Δ₁₂).2 r ↔
      IsCollapsedAt v p (w2Add p (w2ReduceFst p Δ₁) (w2ReduceFst p Δ₂)).2 r := by
    apply isCollapsedAt_of_w2Eq_poly_same_fst v p (rF := (w2ReduceFst p Δ₁₂).1)
    have hp1 : ((w2ReduceFst p Δ₁₂).1, (w2ReduceFst p Δ₁₂).2) = w2ReduceFst p Δ₁₂ := rfl
    have hp2 : ((w2ReduceFst p Δ₁₂).1, (w2Add p (w2ReduceFst p Δ₁) (w2ReduceFst p Δ₂)).2) =
        w2Add p (w2ReduceFst p Δ₁) (w2ReduceFst p Δ₂) := by
      rw [hfst_eq]
    rw [hp1, hp2]
    exact heq_poly
  change IsCollapsedAt v p (w2ReduceFst p Δ₁₂).2 r
  rw [hiff]
  dsimp [w2Add]
  -- `(w2ReduceFst Δ₁).2 + (w2ReduceFst Δ₂).2 + S_1(asReduce Δ₁.1, asReduce Δ₂.1)`!
  apply isCollapsedAt_add v p (isCollapsedAt_add v p h1.2 h2.2)
  have hΔ₁_col : IsCollapsedAt v p Δ₁.1 r := by
    have h1eq : Δ₁.1 = w₁.1 - Polynomial.C (w₁.1.eval 0) := by dsimp [Δ₁, c₁]; rw [w2Sub_eq_delta]
    rw [h1eq]
    intro j hj1 hnd
    have hj0 : j ≠ 0 := by omega
    rw [asReduce_sub, Polynomial.coeff_sub,
      show asReduce p (Polynomial.C (w₁.1.eval 0)) = Polynomial.C (w₁.1.eval 0) by
        rw [← Polynomial.monomial_zero_left, asReduce_monomial, splitP_zero, frobInv_zero],
      Polynomial.coeff_C, ite_eq_right_iff.mpr fun h => absurd h hj0, sub_zero]
    exact h1.1 j hj1 hnd
  have hΔ₂_col : IsCollapsedAt v p Δ₂.1 r := by
    have h2eq : Δ₂.1 = w₂.1 - Polynomial.C (w₂.1.eval 0) := by dsimp [Δ₂, c₂]; rw [w2Sub_eq_delta]
    rw [h2eq]
    intro j hj1 hnd
    have hj0 : j ≠ 0 := by omega
    rw [asReduce_sub, Polynomial.coeff_sub,
      show asReduce p (Polynomial.C (w₂.1.eval 0)) = Polynomial.C (w₂.1.eval 0) by
        rw [← Polynomial.monomial_zero_left, asReduce_monomial, splitP_zero, frobInv_zero],
      Polynomial.coeff_C, ite_eq_right_iff.mpr fun h => absurd h hj0, sub_zero]
    exact h2.1 j hj1 hnd
  have hΔ₁_0 : Δ₁.1.coeff 0 = 0 := by
    have h1eq : Δ₁.1 = w₁.1 - Polynomial.C (w₁.1.eval 0) := by dsimp [Δ₁, c₁]; rw [w2Sub_eq_delta]
    rw [h1eq, Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_zero_eq_eval_zero, sub_self]
  have hΔ₂_0 : Δ₂.1.coeff 0 = 0 := by
    have h2eq : Δ₂.1 = w₂.1 - Polynomial.C (w₂.1.eval 0) := by dsimp [Δ₂, c₂]; rw [w2Sub_eq_delta]
    rw [h2eq, Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_zero_eq_eval_zero, sub_self]
  exact isCollapsedAt_wittS1_of_all_ge v p
    (asReduce_all_ge_of_collapsed v p hΔ₁_0 hΔ₁_col)
    (asReduce_all_ge_of_collapsed v p hΔ₂_0 hΔ₂_col)

theorem isW2CollapsedAt_nsmul (n : ℕ) {w : W2 (Polynomial L)} {r : ℝ}
    (hw : IsW2CollapsedAt v p w r) : IsW2CollapsedAt v p (w2Nsmul p n w) r := by
  induction n with
  | zero => exact isW2CollapsedAt_zero v p r
  | succ n ih => exact isW2CollapsedAt_add v p ih hw

theorem isW2CollapsedAt_zsmul (c : ZMod (p ^ 2)) {w : W2 (Polynomial L)} {r : ℝ}
    (hw : IsW2CollapsedAt v p w r) : IsW2CollapsedAt v p (w2Zsmul p c w) r :=
  isW2CollapsedAt_nsmul v p c.val hw

/-- **The `ZMod (p^2)`-Submodule of `W_2`-Collapsed Directions `V^(2)(W, r)`:**
`c ∈ w2CollapsedSubmodule v p W r` iff `w2LinComb p W c` is `W_2`-collapsed at `r`! -/
def w2CollapsedSubmodule {m : ℕ} (W : Fin m → W2 (Polynomial L)) (r : ℝ) :
    Submodule (ZMod (p ^ 2)) (Fin m → ZMod (p ^ 2)) where
  carrier := { c | IsW2CollapsedAt v p (w2LinComb p W c) r }
  zero_mem' := by
    change IsW2CollapsedAt v p (w2LinComb p W 0) r
    rw [w2LinComb_zero]
    exact isW2CollapsedAt_zero v p r
  add_mem' := by
    intro a b ha hb
    change IsW2CollapsedAt v p (w2LinComb p W (a + b)) r
    rw [w2LinComb_add]
    exact isW2CollapsedAt_add v p ha hb
  smul_mem' := by
    intro a c hc
    change IsW2CollapsedAt v p (w2LinComb p W (a • c)) r
    rw [w2LinComb_smul]
    exact isW2CollapsedAt_zsmul v p a hc

/-- **Necessary Direction (`coupled_W2_submodule_constraint`):**
Every `x ∈ B°(x₀, r)` automatically satisfies all `ZMod (p^2)`-linear constraints in
`w2CollapsedSubmodule v p (fun i => w2Shift (W i) x₀) r`! -/
theorem coupled_W2_submodule_constraint (hHensel : ∀ u : L, v u < 1 → InWP p u)
    {m : ℕ} (W : Fin m → W2 (Polynomial L)) (x₀ : L) (r : ℝ) {x : L}
    (hx : HasValGt v (x - x₀) r) {c : Fin m → ZMod (p ^ 2)}
    (hc : c ∈ w2CollapsedSubmodule v p (fun i => w2Shift (W i) x₀) r) :
    W2Eq p (w2LinComb p (fun i => w2Eval (W i) x) c)
           (w2LinComb p (fun i => w2Eval (W i) x₀) c) := by
  have hev := isW2CollapsedAt_eval_w2Eq v p hHensel hc hx
  have hmap_x := w2LinComb_map p (Polynomial.evalRingHom (x - x₀)) (fun i => w2Shift (W i) x₀) c
  have hmap_0 := w2LinComb_map p (Polynomial.evalRingHom (0 : L)) (fun i => w2Shift (W i) x₀) c
  have hsh_x (i : Fin m) : w2Map (Polynomial.evalRingHom (x - x₀)) (w2Shift (W i) x₀) = w2Eval (W i) x := by
    apply Prod.ext <;> simp [w2Map, w2Shift, w2Eval, shiftPoly_eval]
  have hsh_0 (i : Fin m) : w2Map (Polynomial.evalRingHom (0 : L)) (w2Shift (W i) x₀) = w2Eval (W i) x₀ := by
    apply Prod.ext <;> simp [w2Map, w2Shift, w2Eval, shiftPoly_eval]
  have h1 : w2Eval (w2LinComb p (fun i => w2Shift (W i) x₀) c) (x - x₀) =
      w2LinComb p (fun i => w2Eval (W i) x) c := by
    change w2Map (Polynomial.evalRingHom (x - x₀)) _ = _
    rw [hmap_x]; simp_rw [hsh_x]
  have h0 : w2Eval (w2LinComb p (fun i => w2Shift (W i) x₀) c) 0 =
      w2LinComb p (fun i => w2Eval (W i) x₀) c := by
    change w2Map (Polynomial.evalRingHom (0 : L)) _ = _
    rw [hmap_0]; simp_rw [hsh_0]
  rw [← h1, ← h0]
  exact hev

/-- Helper: `w2SecondaryPoly` of a pure Verschiebung polynomial `(0, H)` is just `H - C (H.eval 0)`. -/
theorem w2SecondaryPoly_V (H : Polynomial L) :
    w2SecondaryPoly p (0, H) = H - Polynomial.C (H.eval 0) := by
  unfold w2SecondaryPoly w2ReduceFst
  have hΔ : w2Sub p ((0 : Polynomial L), H) (Polynomial.C ((0 : Polynomial L).eval 0), Polynomial.C (H.eval 0)) =
      (0, H - Polynomial.C (H.eval 0)) := by
    rw [w2Sub_eq_delta]; simp [wittS1_zero_left]
  rw [hΔ]
  simp only [asReduce_zero, asReduceU, Polynomial.support_zero, Finset.sum_empty, wp_zero,
    wittS1_zero_left, add_zero, sub_zero]

/-- Helper: `IsW2CollapsedAt` of `(0, H)` is simply `IsCollapsedAt v p H r`! -/
theorem isW2CollapsedAt_V_iff (H : Polynomial L) (r : ℝ) :
    IsW2CollapsedAt v p (0, H) r ↔ IsCollapsedAt v p H r := by
  unfold IsW2CollapsedAt
  rw [w2SecondaryPoly_V]
  simp only [isCollapsedAt_zero, true_and]
  constructor <;> intro h j hj1 hnd
  · have hj0 : j ≠ 0 := by omega
    have := h j hj1 hnd
    rw [asReduce_sub, Polynomial.coeff_sub,
      show asReduce p (Polynomial.C (H.eval 0)) = Polynomial.C (H.eval 0) by
        rw [← Polynomial.monomial_zero_left, asReduce_monomial, splitP_zero, frobInv_zero],
      Polynomial.coeff_C, ite_eq_right_iff.mpr fun h0 => absurd h0 hj0, sub_zero] at this
    exact this
  · have hj0 : j ≠ 0 := by omega
    rw [asReduce_sub, Polynomial.coeff_sub,
      show asReduce p (Polynomial.C (H.eval 0)) = Polynomial.C (H.eval 0) by
        rw [← Polynomial.monomial_zero_left, asReduce_monomial, splitP_zero, frobInv_zero],
      Polynomial.coeff_C, ite_eq_right_iff.mpr fun h0 => absurd h0 hj0, sub_zero]
    exact h j hj1 hnd

/-- Helper: `IsW2CollapsedAt` of `p •_W (F, G)` is simply `IsCollapsedAt v p F r`! -/
theorem isW2CollapsedAt_p_smul_iff (w : W2 (Polynomial L)) (r : ℝ) :
    IsW2CollapsedAt v p (w2Zsmul p (p : ZMod (p ^ 2)) w) r ↔ IsCollapsedAt v p w.1 r := by
  rw [w2Zsmul_p, isW2CollapsedAt_V_iff]
  have hwp : InWP p (w.1 ^ p - w.1) := ⟨w.1, rfl⟩
  constructor
  · exact isCollapsedAt_of_asEq_poly v p (by
      have heq : w.1 - w.1 ^ p = -(w.1 ^ p - w.1) := by ring
      rw [heq]; exact inWP_neg p hwp)
  · exact isCollapsedAt_of_asEq_poly v p hwp

end W2PolyCollapse

/-! ### Section 3: Smith Normal Form Splitting for Submodules of `(ZMod (p^2))^m` -/

section ZModPSqSNF

variable (p : ℕ) [Fact p.Prime]

/-- Canonical projection `ZMod (p^2) →+* ZMod p`. -/
abbrev modP : ZMod (p ^ 2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)

/-- Canonical section `ZMod p → ZMod (p^2)` via `c ↦ (c.val : ZMod (p^2))`. -/
def liftP (c : ZMod p) : ZMod (p ^ 2) := (c.val : ZMod (p ^ 2))

lemma modP_liftP (c : ZMod p) : modP p (liftP p c) = c := by
  unfold liftP modP
  rw [map_natCast, ZMod.natCast_zmod_val]

lemma modP_eq_zero_iff (a : ZMod (p ^ 2)) :
    modP p a = 0 ↔ ∃ b : ZMod p, a = (p : ZMod (p ^ 2)) * liftP p b := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  constructor
  · intro h
    have hdvd : p ∣ a.val := by
      have h1 : (a.val : ZMod p) = 0 := by
        have := modP p a
        rw [← ZMod.natCast_zmod_val a, map_natCast] at h
        exact h
      exact (ZMod.natCast_eq_zero_iff a.val p).mp h1
    have hq_lt : a.val / p < p := by
      have ha_lt : a.val < p * p := by simpa [sq] using a.val_lt
      exact Nat.div_lt_of_lt_mul ha_lt
    refine ⟨(a.val / p : ℕ), ?_⟩
    unfold liftP
    have hval : ((a.val / p : ℕ) : ZMod p).val = a.val / p :=
      ZMod.val_natCast_of_lt hq_lt
    rw [hval, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val]
  · rintro ⟨b, rfl⟩
    rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]

lemma p_mul_eq_p_mul_of_modP_eq {a b : ZMod (p ^ 2)} (h : modP p a = modP p b) :
    (p : ZMod (p ^ 2)) * a = (p : ZMod (p ^ 2)) * b := by
  have hsub : modP p (a - b) = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨c, hc⟩ := (modP_eq_zero_iff p (a - b)).mp hsub
  have hmul : (p : ZMod (p ^ 2)) * (a - b) = 0 := by
    rw [hc, ← mul_assoc, ← sq, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  exact sub_eq_zero.mp (by rw [← mul_sub]; exact hmul)

lemma p_mul_liftP_add (a b : ZMod p) :
    (p : ZMod (p ^ 2)) * liftP p (a + b) =
      (p : ZMod (p ^ 2)) * liftP p a + (p : ZMod (p ^ 2)) * liftP p b := by
  rw [← mul_add]
  apply p_mul_eq_p_mul_of_modP_eq
  rw [map_add, modP_liftP, modP_liftP, modP_liftP]

lemma p_mul_liftP_mul (a b : ZMod p) :
    (p : ZMod (p ^ 2)) * liftP p (a * b) = liftP p a * ((p : ZMod (p ^ 2)) * liftP p b) := by
  rw [mul_left_comm]
  apply p_mul_eq_p_mul_of_modP_eq
  rw [map_mul, modP_liftP, modP_liftP, modP_liftP]

/-- **Smith Normal Form Splitting over `ZMod (p^2)`:**
Every submodule `V ≤ (Fin m → ZMod (p^2))` admits a `ZMod (p^2)`-basis
`(eC : Fin a → _, eB : Fin b → _, eA : Fin d → _)` (`a + b + d = m`) such that:
1. `∀ i, eC i ∈ V` (Block C: fully inside `V`),
2. `∀ j, (p : ZMod (p^2)) • eB j ∈ V` (Block B: `p`-torsion modulo `V`),
3. Every `x : Fin m → ZMod (p^2)` decomposes as `∑ cC • eC + ∑ cB • eB + ∑ cA • eA`, AND
4. `∑ cB • eB + ∑ cA • eA ∈ V ↔ (∀ j, modP p (cB j) = 0) ∧ (∀ k, cA k = 0)`! -/
theorem zmod_psq_submodule_split {m : ℕ}
    (V : Submodule (ZMod (p ^ 2)) (Fin m → ZMod (p ^ 2))) :
    ∃ (a b d : ℕ)
      (eC : Fin a → (Fin m → ZMod (p ^ 2)))
      (eB : Fin b → (Fin m → ZMod (p ^ 2)))
      (eA : Fin d → (Fin m → ZMod (p ^ 2))),
      a + b + d = m ∧
      (∀ i : Fin a, eC i ∈ V) ∧
      (∀ j : Fin b, (p : ZMod (p ^ 2)) • eB j ∈ V) ∧
      (∀ x : Fin m → ZMod (p ^ 2),
        ∃ (cC : Fin a → ZMod (p ^ 2)) (cB : Fin b → ZMod (p ^ 2)) (cA : Fin d → ZMod (p ^ 2)),
          x = ∑ i : Fin a, cC i • eC i + ∑ j : Fin b, cB j • eB j + ∑ k : Fin d, cA k • eA k) ∧
      (∀ (cB : Fin b → ZMod (p ^ 2)) (cA : Fin d → ZMod (p ^ 2)),
        (∑ j : Fin b, cB j • eB j + ∑ k : Fin d, cA k • eA k) ∈ V ↔
          (∀ j : Fin b, modP p (cB j) = 0) ∧ (∀ k : Fin d, cA k = 0)) := by
  classical
  -- Projection `π : (Fin m → ZMod (p^2)) → (Fin m → ZMod p)`
  let π : (Fin m → ZMod (p ^ 2)) → (Fin m → ZMod p) := fun x i => modP p (x i)
  have hπ_add (x y : Fin m → ZMod (p ^ 2)) : π (x + y) = π x + π y := by
    ext i; exact map_add (modP p) (x i) (y i)
  have hπ_smul (c : ZMod (p ^ 2)) (x : Fin m → ZMod (p ^ 2)) : π (c • x) = (modP p c) • π x := by
    ext i; exact map_mul (modP p) c (x i)
  have hπ_sum : ∀ {n : ℕ} (f : Fin n → (Fin m → ZMod (p ^ 2))),
      π (∑ i : Fin n, f i) = ∑ i : Fin n, π (f i) := by
    intro n f; ext k
    dsimp only [π]
    rw [Finset.sum_apply, Finset.sum_apply, map_sum]
  -- Define `U₁ = π(V)` and `U₂ = {u ∈ 𝔽_p^m | p • liftP(u) ∈ V}`!
  let U₁ : Submodule (ZMod p) (Fin m → ZMod p) :=
    { carrier := { u | ∃ v ∈ V, π v = u }
      zero_mem' := ⟨0, V.zero_mem, by ext i; exact map_zero (modP p)⟩
      add_mem' := by
        rintro _ _ ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, rfl⟩
        exact ⟨v₁ + v₂, V.add_mem hv₁ hv₂, hπ_add v₁ v₂⟩
      smul_mem' := by
        rintro c _ ⟨v, hv, rfl⟩
        refine ⟨liftP p c • v, V.smul_mem _ hv, ?_⟩
        rw [hπ_smul, modP_liftP] }
  let liftVec : (Fin m → ZMod p) → (Fin m → ZMod (p ^ 2)) := fun u i => liftP p (u i)
  let U₂ : Submodule (ZMod p) (Fin m → ZMod p) :=
    { carrier := { u | (p : ZMod (p ^ 2)) • liftVec u ∈ V }
      zero_mem' := by
        have h0 : liftVec 0 = 0 := by ext i; simp [liftVec, liftP]
        change (p : ZMod (p ^ 2)) • liftVec 0 ∈ V
        rw [h0, smul_zero]; exact V.zero_mem
      add_mem' := by
        intro u₁ u₂ hu₁ hu₂
        change (p : ZMod (p ^ 2)) • liftVec (u₁ + u₂) ∈ V
        have heq : (p : ZMod (p ^ 2)) • liftVec (u₁ + u₂) =
            (p : ZMod (p ^ 2)) • liftVec u₁ + (p : ZMod (p ^ 2)) • liftVec u₂ := by
          ext i; exact p_mul_liftP_add p (u₁ i) (u₂ i)
        rw [heq]; exact V.add_mem hu₁ hu₂
      smul_mem' := by
        intro c u hu
        change (p : ZMod (p ^ 2)) • liftVec (c • u) ∈ V
        have heq : (p : ZMod (p ^ 2)) • liftVec (c • u) =
            liftP p c • ((p : ZMod (p ^ 2)) • liftVec u) := by
          ext i; exact p_mul_liftP_mul p c (u i)
        rw [heq]; exact V.smul_mem _ hu }
  have hU₁₂ : U₁ ≤ U₂ := by
    rintro u ⟨v, hv, rfl⟩
    change (p : ZMod (p ^ 2)) • liftVec (π v) ∈ V
    have heq : (p : ZMod (p ^ 2)) • liftVec (π v) = (p : ZMod (p ^ 2)) • v := by
      ext i; exact p_mul_eq_p_mul_of_modP_eq p (modP_liftP p (modP p (v i)))
    rw [heq]; exact V.smul_mem _ hv
  -- Step 1: Split `𝔽_p^m = U₂ ⊕ W_A` (`dim U₂ = n₂`, `dim W_A = d`)
  obtain ⟨n₂, d, b₂, uA, hn₂d, hb₂_mem, hb₂_ind, huA_out, hspan₂, _⟩ :=
    submodule_finBasis_split p U₂
  -- Step 2: Pull back `U₁ ≤ U₂` into `Fin n₂ → ZMod p` and split `𝔽_p^{n₂} = U₁' ⊕ W_B`!
  let U₁' : Submodule (ZMod p) (Fin n₂ → ZMod p) :=
    { carrier := { c | (∑ r : Fin n₂, c r • b₂ r) ∈ U₁ }
      zero_mem' := by simp [U₁.zero_mem]
      add_mem' := by
        intro c₁ c₂ hc₁ hc₂
        change (∑ r : Fin n₂, (c₁ + c₂) r • b₂ r) ∈ U₁
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        exact U₁.add_mem hc₁ hc₂
      smul_mem' := by
        intro t c hc
        change (∑ r : Fin n₂, (t • c) r • b₂ r) ∈ U₁
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
        exact U₁.smul_mem t hc }
  obtain ⟨a, b, qC, qB, hab, hqC_mem, hqC_ind, hqB_out, hspan₁', _⟩ :=
    submodule_finBasis_split p U₁'
  let uC : Fin a → (Fin m → ZMod p) := fun i => ∑ r : Fin n₂, qC i r • b₂ r
  let uB : Fin b → (Fin m → ZMod p) := fun j => ∑ r : Fin n₂, qB j r • b₂ r
  have huC_mem (i : Fin a) : uC i ∈ U₁ := hqC_mem i
  have huB_mem (j : Fin b) : uB j ∈ U₂ := U₂.sum_mem fun r _ => U₂.smul_mem _ (hb₂_mem r)
  -- Spanning of `(uC, uB, uA)` in `𝔽_p^m`!
  have hspan_fp : ∀ u : Fin m → ZMod p,
      ∃ (α : Fin a → ZMod p) (β : Fin b → ZMod p) (γ : Fin d → ZMod p),
        u = ∑ i : Fin a, α i • uC i + ∑ j : Fin b, β j • uB j + ∑ k : Fin d, γ k • uA k := by
    intro u
    obtain ⟨c₂, γ, hu⟩ := hspan₂ u
    obtain ⟨α, β, hc₂⟩ := hspan₁' c₂
    refine ⟨α, β, γ, ?_⟩
    rw [hu, hc₂]
    congr 1
    have hsplit : ∑ r : Fin n₂, (∑ i : Fin a, α i • qC i + ∑ j : Fin b, β j • qB j) r • b₂ r =
        (∑ i : Fin a, α i • uC i) + (∑ j : Fin b, β j • uB j) := by
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      congr 1
      · simp only [uC, Finset.smul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_apply, Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]
      · simp only [uB, Finset.smul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_apply, Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]
    exact hsplit
  -- Linear independence of `(uB, uA)` mod `U₁`:
  have hind_BA_mod_U₁ : ∀ (β : Fin b → ZMod p) (γ : Fin d → ZMod p),
      (∑ j : Fin b, β j • uB j + ∑ k : Fin d, γ k • uA k) ∈ U₁ → β = 0 ∧ γ = 0 := by
    intro β γ hmem
    have hmem₂ : (∑ j : Fin b, β j • uB j + ∑ k : Fin d, γ k • uA k) ∈ U₂ := hU₁₂ hmem
    have hB_in : (∑ j : Fin b, β j • uB j) ∈ U₂ := U₂.sum_mem fun j _ => U₂.smul_mem _ (huB_mem j)
    have hA_in : (∑ k : Fin d, γ k • uA k) ∈ U₂ := by
      have := U₂.sub_mem hmem₂ hB_in
      simpa using this
    have hγ : γ = 0 := by
      by_contra hne; exact huA_out γ hne hA_in
    subst hγ
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at hmem
    have hrew : ∑ j : Fin b, β j • uB j = ∑ r : Fin n₂, (∑ j : Fin b, β j • qB j) r • b₂ r := by
      simp only [uB, Finset.smul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]
    rw [hrew] at hmem
    have hβ : β = 0 := by
      by_contra hne; exact hqB_out β hne hmem
    exact ⟨hβ, rfl⟩
  -- Step 3: Lift `(uC, uB, uA)` to `(eC, eB, eA)` in `Fin m → ZMod (p^2)`!
  choose eC heC_V heC_π using huC_mem
  let eB : Fin b → (Fin m → ZMod (p ^ 2)) := fun j => liftVec (uB j)
  let eA : Fin d → (Fin m → ZMod (p ^ 2)) := fun k => liftVec (uA k)
  have heB_π (j : Fin b) : π (eB j) = uB j := by ext r; exact modP_liftP p (uB j r)
  have heA_π (k : Fin d) : π (eA k) = uA k := by ext r; exact modP_liftP p (uA k r)
  refine ⟨a, b, d, eC, eB, eA, by omega, heC_V, huB_mem, ?_, ?_⟩
  · -- Spanning in `Fin m → ZMod (p^2)`!
    intro x
    obtain ⟨α, β, γ, hπx⟩ := hspan_fp (π x)
    let x₁ := ∑ i : Fin a, liftP p (α i) • eC i +
      ∑ j : Fin b, liftP p (β j) • eB j + ∑ k : Fin d, liftP p (γ k) • eA k
    have hπx₁ : π x₁ = π x := by
      dsimp only [x₁]
      rw [hπ_add, hπ_add, hπ_sum, hπ_sum, hπ_sum, hπx]
      congr 1; congr 1
      · refine Finset.sum_congr rfl fun i _ => by rw [hπ_smul, modP_liftP, heC_π]
      · refine Finset.sum_congr rfl fun j _ => by rw [hπ_smul, modP_liftP, heB_π]
      · refine Finset.sum_congr rfl fun k _ => by rw [hπ_smul, modP_liftP, heA_π]
    have hdiff_mod : ∀ r : Fin m, modP p ((x - x₁) r) = 0 := by
      intro r
      have := congrFun hπx₁ r
      change modP p (x r - x₁ r) = 0
      rw [map_sub]; exact sub_eq_zero.mpr this.symm
    choose y hy using fun r => (modP_eq_zero_iff p ((x - x₁) r)).mp (hdiff_mod r)
    obtain ⟨α', β', γ', hy_eq⟩ := hspan_fp y
    let x₂ := ∑ i : Fin a, ((p : ZMod (p ^ 2)) * liftP p (α' i)) • eC i +
      ∑ j : Fin b, ((p : ZMod (p ^ 2)) * liftP p (β' j)) • eB j +
      ∑ k : Fin d, ((p : ZMod (p ^ 2)) * liftP p (γ' k)) • eA k
    have hx₂_eq : x - x₁ = x₂ := by
      ext r
      rw [hy r]
      have h1 : (p : ZMod (p ^ 2)) * liftP p (y r) =
          (p : ZMod (p ^ 2)) * (∑ i : Fin a, liftP p (α' i) * eC i r +
            ∑ j : Fin b, liftP p (β' j) * eB j r + ∑ k : Fin d, liftP p (γ' k) * eA k r) := by
        apply p_mul_eq_p_mul_of_modP_eq
        rw [modP_liftP, map_add, map_add, map_sum, map_sum, map_sum]
        have hyr := congrFun hy_eq r
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hyr
        rw [hyr]
        congr 1; congr 1
        · refine Finset.sum_congr rfl fun i _ => by
            rw [map_mul, modP_liftP]; exact congrArg (α' i * ·) (congrFun (heC_π i) r).symm
        · refine Finset.sum_congr rfl fun j _ => by
            rw [map_mul, modP_liftP]; exact congrArg (β' j * ·) (congrFun (heB_π j) r).symm
        · refine Finset.sum_congr rfl fun k _ => by
            rw [map_mul, modP_liftP]; exact congrArg (γ' k * ·) (congrFun (heA_π k) r).symm
      rw [h1]
      dsimp only [x₂]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.mul_sum, mul_assoc]
    refine ⟨fun i => liftP p (α i) + (p : ZMod (p ^ 2)) * liftP p (α' i),
      fun j => liftP p (β j) + (p : ZMod (p ^ 2)) * liftP p (β' j),
      fun k => liftP p (γ k) + (p : ZMod (p ^ 2)) * liftP p (γ' k), ?_⟩
    have hx_eq : x = x₁ + x₂ := eq_add_of_sub_eq' (hx₂_eq.trans (by rfl)) |> fun _ => by
      have := congrArg (· + x₁) hx₂_eq; simpa [add_comm] using this
    rw [hx_eq]
    dsimp only [x₁, x₂]
    simp only [add_smul, Finset.sum_add_distrib]
    abel
  · -- Exact `V`-membership criterion on `Block B + Block A`!
    intro cB cA
    constructor
    · intro hmem
      have hπ_in : π (∑ j : Fin b, cB j • eB j + ∑ k : Fin d, cA k • eA k) ∈ U₁ :=
        ⟨_, hmem, rfl⟩
      rw [hπ_add, hπ_sum, hπ_sum] at hπ_in
      have hπB : ∑ j : Fin b, π (cB j • eB j) = ∑ j : Fin b, (modP p (cB j)) • uB j :=
        Finset.sum_congr rfl fun j _ => by rw [hπ_smul, heB_π]
      have hπA : ∑ k : Fin d, π (cA k • eA k) = ∑ k : Fin d, (modP p (cA k)) • uA k :=
        Finset.sum_congr rfl fun k _ => by rw [hπ_smul, heA_π]
      rw [hπB, hπA] at hπ_in
      obtain ⟨hcB0, hcA0⟩ := hind_BA_mod_U₁ (fun j => modP p (cB j)) (fun k => modP p (cA k)) hπ_in
      have hcB_mod (j : Fin b) : modP p (cB j) = 0 := congrFun hcB0 j
      have hcA_mod (k : Fin d) : modP p (cA k) = 0 := congrFun hcA0 k
      refine ⟨hcB_mod, fun k => ?_⟩
      -- Write `cB j = p * liftP (β j)` and `cA k = p * liftP (γ k)`!
      choose β hβ using fun j => (modP_eq_zero_iff p (cB j)).mp (hcB_mod j)
      choose γ hγ using fun k => (modP_eq_zero_iff p (cA k)).mp (hcA_mod k)
      have hB_in : (∑ j : Fin b, cB j • eB j) ∈ V := by
        apply V.sum_mem; intro j _
        rw [hβ j, mul_comm, mul_smul]
        exact V.smul_mem _ (huB_mem j)
      have hA_in : (∑ k : Fin d, cA k • eA k) ∈ V := by
        have := V.sub_mem hmem hB_in
        simpa using this
      -- Show `∑ k, γ k • uA k ∈ U₂`, hence `γ = 0`, hence `cA k = 0`!
      have hγ_U₂ : (∑ k : Fin d, γ k • uA k) ∈ U₂ := by
        change (p : ZMod (p ^ 2)) • liftVec (∑ k : Fin d, γ k • uA k) ∈ V
        have heq : (p : ZMod (p ^ 2)) • liftVec (∑ k : Fin d, γ k • uA k) =
            ∑ k : Fin d, cA k • eA k := by
          ext r
          simp only [Pi.smul_apply, smul_eq_mul, liftVec, Finset.sum_apply, hγ, eA]
          have h1 : (p : ZMod (p ^ 2)) * liftP p (∑ k : Fin d, γ k * uA k r) =
              (p : ZMod (p ^ 2)) * ∑ k : Fin d, liftP p (γ k) * liftP p (uA k r) := by
            apply p_mul_eq_p_mul_of_modP_eq
            rw [modP_liftP, map_sum]
            refine Finset.sum_congr rfl fun k _ => by rw [map_mul, modP_liftP, modP_liftP]
          rw [h1, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [heq]; exact hA_in
      have hγ0 : γ = 0 := by
        by_contra hne; exact huA_out γ hne hγ_U₂
      rw [hγ k, congrFun hγ0 k]
      simp [liftP]
    · rintro ⟨hcB, hcA⟩
      have hA0 : ∑ k : Fin d, cA k • eA k = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [hcA k, zero_smul]
      rw [hA0, add_zero]
      apply V.sum_mem; intro j _
      obtain ⟨β, hβ⟩ := (modP_eq_zero_iff p (cB j)).mp (hcB j)
      rw [hβ, mul_comm, mul_smul]
      exact V.smul_mem _ (huB_mem j)

end ZModPSqSNF

/-! ### Section 4: Affine-Slope Non-Cancellation & Automatic `W_2`-Demotion -/

section W2Demotion

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]

/-- **Distinct-Valuation Non-Cancellation Lemma:**
If `main ≠ 0`, `f i ≠ 0` on `s`, all `addVal v` in `{main} ∪ f(s)` are pairwise distinct, and
`HasValGt v rem (addVal v main)`, then `main + ∑ i ∈ s, f i + rem ≠ 0` with `addVal ≤ addVal v main`! -/
theorem addVal_add_sum_distinct_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → L)
    {main rem : L} (hmain : main ≠ 0)
    (hf_ne : ∀ i ∈ s, f i ≠ 0)
    (hf_ne_main : ∀ i ∈ s, addVal v (f i) ≠ addVal v main)
    (hf_inj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → addVal v (f i) ≠ addVal v (f j))
    (hrem : HasValGt v rem (addVal v main)) :
    (main + ∑ i ∈ s, f i + rem) ≠ 0 ∧ addVal v (main + ∑ i ∈ s, f i + rem) ≤ addVal v main := by
  by_cases hs : s.Nonempty
  · obtain ⟨m₀, hm₀_mem, hm₀_min⟩ := Finset.exists_min_image s (fun i => addVal v (f i)) hs
    have hrest_gt : ∀ i ∈ s.erase m₀, HasValGt v (f i) (addVal v (f m₀)) := by
      intro i hi
      have himem := (Finset.mem_erase.mp hi).2
      have hine := (Finset.mem_erase.mp hi).1
      exact Or.inr (lt_of_le_of_ne (hm₀_min i himem) (hf_inj m₀ hm₀_mem i himem hine.symm))
    rcases lt_or_gt_of_ne (hf_ne_main m₀ hm₀_mem) with hlt | hgt
    · -- `f m₀` is the unique global minimum!
      have hsplit : main + ∑ i ∈ s, f i + rem =
          f m₀ + (main + (∑ i ∈ s.erase m₀, f i) + rem) := by
        rw [← Finset.add_sum_erase _ _ hm₀_mem]; ring
      have htail : HasValGt v (main + (∑ i ∈ s.erase m₀, f i) + rem) (addVal v (f m₀)) :=
        hasValGt_add v (hasValGt_add v (Or.inr hlt) (hasValGt_sum v _ _ _ hrest_gt))
          (hasValGt_mono v hlt.le hrem)
      obtain ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v (hf_ne m₀ hm₀_mem) htail
      rw [← hsplit] at hne hval
      exact ⟨hne, by linarith⟩
    · -- `main` is the unique global minimum!
      have hsplit : main + ∑ i ∈ s, f i + rem = main + ((∑ i ∈ s, f i) + rem) := by ring
      have hs_gt : HasValGt v (∑ i ∈ s, f i) (addVal v main) := by
        apply hasValGt_sum
        intro i hi
        exact Or.inr (lt_of_lt_of_le hgt (hm₀_min i hi))
      obtain ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hmain (hasValGt_add v hs_gt hrem)
      rw [← hsplit] at hne hval
      exact ⟨hne, hval.le⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    subst hs
    simp only [Finset.sum_empty, add_zero]
    obtain ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hmain hrem
    exact ⟨hne, hval.le⟩

/-- **Finite Affine-Line Crossing Avoidance:**
Given a finite family of lines `x ↦ a x - b x * ε` with pairwise distinct slopes on `L_set`,
there exists `ε_safe > 0` such that for EVERY `ε ∈ (0, ε_safe)`, all line values are pairwise
distinct! -/
theorem exists_eps_safe_affine_lines {α : Type*} [DecidableEq α]
    (L_set : Finset α) (a b : α → ℝ)
    (hslope : ∀ x ∈ L_set, ∀ y ∈ L_set, x ≠ y → b x ≠ b y) :
    ∃ ε_safe : ℝ, 0 < ε_safe ∧
      ∀ ε : ℝ, 0 < ε → ε < ε_safe →
        ∀ x ∈ L_set, ∀ y ∈ L_set, x ≠ y → a x - b x * ε ≠ a y - b y * ε := by
  classical
  let pairs := (L_set ×ˢ L_set).filter (fun xy => xy.1 ≠ xy.2 ∧ 0 < (a xy.1 - a xy.2) / (b xy.1 - b xy.2))
  by_cases hp : pairs.Nonempty
  · let ε₀ := pairs.inf' hp (fun xy => (a xy.1 - a xy.2) / (b xy.1 - b xy.2))
    have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff hp).mpr fun xy hxy => (Finset.mem_filter.mp hxy).2.2
    refine ⟨ε₀, hε₀_pos, fun ε hε_pos hε_lt x hx y hy hxy heq => ?_⟩
    have hbne : b x - b y ≠ 0 := sub_ne_zero.mpr (hslope x hx y hy hxy)
    have hmul : (b x - b y) * ε = a x - a y := by linarith
    have hq : (a x - a y) / (b x - b y) = ε := by rw [div_eq_iff hbne]; linarith
    have hmem : (x, y) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy, hq.symm ▸ hε_pos⟩
    have hle := Finset.inf'_le (fun xy => (a xy.1 - a xy.2) / (b xy.1 - b xy.2)) hmem
    linarith
  · refine ⟨1, zero_lt_one, fun ε hε_pos _ x hx y hy hxy heq => ?_⟩
    have hbne : b x - b y ≠ 0 := sub_ne_zero.mpr (hslope x hx y hy hxy)
    have hmul : (b x - b y) * ε = a x - a y := by linarith
    have hq : (a x - a y) / (b x - b y) = ε := by rw [div_eq_iff hbne]; linarith
    exact hp ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy, hq.symm ▸ hε_pos⟩⟩

/-- Active `(m, e)` pairs contributing to `(asReduce p (shiftPoly P z₁ - C (P.eval z₁))).coeff 1`
when `P = asReduce p Q` has no positive `p`-divisible exponents! -/
def shiftCoeff1Pairs (P : Polynomial L) : Finset (ℕ × ℕ) := by
  classical
  exact ((P.support.erase 0) ×ˢ Finset.range (P.natDegree + 1)).filter
    (fun me => p ^ me.2 ≤ me.1 ∧ ((Nat.choose me.1 (p ^ me.2) : ℕ) : L) ≠ 0)

/-- Exact decomposition of `(asReduce p (shiftPoly P z₁ - C (P.eval z₁))).coeff 1` into
`(m, e) ∈ shiftCoeff1Pairs p P` terms! -/
theorem coeff1_asReduce_shiftPoly_sub_C (P : Polynomial L) (z₁ : L) :
    (asReduce p (shiftPoly P z₁ - Polynomial.C (P.eval z₁))).coeff 1 =
      ∑ me ∈ shiftCoeff1Pairs p P,
        frobInv p me.2 (((Nat.choose me.1 (p ^ me.2) : ℕ) : L) * P.coeff me.1 * z₁ ^ (me.1 - p ^ me.2)) := by
  classical
  set q := shiftPoly P z₁ - Polynomial.C (P.eval z₁)
  have hq_deg : q.natDegree ≤ P.natDegree := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (shiftPoly_natDegree_le P z₁) ?_)
    simp
  have hq_coeff (n : ℕ) (hn : 1 ≤ n) : q.coeff n = (shiftPoly P z₁).coeff n := by
    dsimp only [q]; rw [Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right_iff.mpr (by omega), sub_zero]
  -- Expand `(asReduce p q).coeff 1` over `n ∈ q.support`, then reindex onto `e ∈ range (P.natDegree + 1)`!
  have hasr : (asReduce p q).coeff 1 =
      ∑ e ∈ Finset.range (P.natDegree + 1), frobInv p e (q.coeff (p ^ e)) := by
    unfold asReduce
    rw [coeff_finset_sum]
    simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    -- Map `e ↦ p^e` onto `q.support.filter (fun n => (splitP p n).2 = 1)`
    have hfilt : (∑ n ∈ q.support, if (splitP p n).2 = 1 then frobInv p (splitP p n).1 (q.coeff n) else 0) =
        ∑ n ∈ q.support.filter (fun n => (splitP p n).2 = 1), frobInv p (splitP p n).1 (q.coeff n) := by
      rw [Finset.sum_filter]
    rw [hfilt]
    symm
    have hfilt_e : (∑ e ∈ Finset.range (P.natDegree + 1), frobInv p e (q.coeff (p ^ e))) =
        ∑ e ∈ (Finset.range (P.natDegree + 1)).filter (fun e => p ^ e ∈ q.support),
          frobInv p e (q.coeff (p ^ e)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs with hmem
      · rfl
      · have h0 : q.coeff (p ^ e) = 0 := by simpa [Polynomial.mem_support_iff] using hmem
        rw [h0, map_zero]
    rw [hfilt_e]
    refine Finset.sum_bij (fun e _ => p ^ e) ?_ ?_ ?_ ?_
    · intro e he
      have hmem := (Finset.mem_filter.mp he).2
      refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
      have hsp := splitP_unique p (pow_ne_zero e (Fact.out : p.Prime).ne_zero)
        (Fact.out : p.Prime).not_dvd_one (by ring : p ^ e = p ^ e * 1)
      rw [hsp]
    · intro e₁ _ e₂ _ heq
      exact Nat.pow_right_injective (Fact.out : p.Prime).two_le heq
    · intro n hn
      have hn_supp := (Finset.mem_filter.mp hn).1
      have hn_snd := (Finset.mem_filter.mp hn).2
      have hn_eq : n = p ^ (splitP p n).1 := by
        have h1 := (splitP_spec p n).1; rw [hn_snd, mul_one] at h1; exact h1
      have he_lt : (splitP p n).1 < P.natDegree + 1 := by
        have hle1 : (splitP p n).1 < p ^ (splitP p n).1 :=
          lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _)
        have hle2 : n ≤ P.natDegree := (Polynomial.le_natDegree_of_mem_supp n hn_supp).trans hq_deg
        omega
      refine ⟨(splitP p n).1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr he_lt, hn_eq ▸ hn_supp⟩, hn_eq.symm⟩
    · intro e _
      have hsp := splitP_unique p (pow_ne_zero e (Fact.out : p.Prime).ne_zero)
        (Fact.out : p.Prime).not_dvd_one (by ring : p ^ e = p ^ e * 1)
      rw [hsp]
  rw [hasr]
  have hstep : ∀ e ∈ Finset.range (P.natDegree + 1),
      frobInv p e (q.coeff (p ^ e)) =
        ∑ m ∈ P.support.erase 0,
          if p ^ e ≤ m ∧ ((Nat.choose m (p ^ e) : ℕ) : L) ≠ 0 then
            frobInv p e (((Nat.choose m (p ^ e) : ℕ) : L) * P.coeff m * z₁ ^ (m - p ^ e))
          else 0 := by
    intro e _
    have hpe1 : 1 ≤ p ^ e := Nat.one_le_pow e p (Fact.out : p.Prime).pos
    rw [hq_coeff (p ^ e) hpe1, coeff_shiftPoly, map_sum]
    have h0_out : (∑ k ∈ P.support, frobInv p e (if p ^ e ≤ k then
        ((Nat.choose k (p ^ e) : ℕ) : L) * P.coeff k * z₁ ^ (k - p ^ e) else 0)) =
        ∑ k ∈ P.support.erase 0, frobInv p e (if p ^ e ≤ k then
          ((Nat.choose k (p ^ e) : ℕ) : L) * P.coeff k * z₁ ^ (k - p ^ e) else 0) := by
      by_cases h0 : (0 : ℕ) ∈ P.support
      · rw [← Finset.add_sum_erase _ _ h0]
        have hnot : ¬ p ^ e ≤ 0 := by omega
        simp [hnot]
      · rw [Finset.erase_eq_of_notMem h0]
    rw [h0_out]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hle : p ^ e ≤ m
    · by_cases hch : ((Nat.choose m (p ^ e) : ℕ) : L) ≠ 0
      · simp [hle, hch]
      · push Not at hch; simp [hle, hch]
    · simp [hle]
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  unfold shiftCoeff1Pairs
  rw [Finset.sum_filter, Finset.sum_product]

/-- Slopes `(m / p^e) - 1` of distinct pairs `(m, e)` with `p ∤ m` are pairwise distinct AND
never equal to `p * K₁ - 1`! -/
theorem shiftCoeff1_slopes_distinct {m₁ e₁ m₂ e₂ : ℕ}
    (hnd₁ : ¬ p ∣ m₁) (hnd₂ : ¬ p ∣ m₂) (hne : (m₁, e₁) ≠ (m₂, e₂)) :
    (m₁ : ℝ) / (p : ℝ) ^ e₁ - 1 ≠ (m₂ : ℝ) / (p : ℝ) ^ e₂ - 1 := by
  intro heq
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hdiv : (m₁ : ℝ) / (p : ℝ) ^ e₁ = (m₂ : ℝ) / (p : ℝ) ^ e₂ := by linarith
  have hmulR : (m₁ : ℝ) * (p : ℝ) ^ e₂ = (m₂ : ℝ) * (p : ℝ) ^ e₁ := by
    have h1 := (div_eq_div_iff (pow_pos hp_pos e₁).ne' (pow_pos hp_pos e₂).ne').mp hdiv
    exact h1
  have hmulN : m₁ * p ^ e₂ = m₂ * p ^ e₁ := by exact_mod_cast hmulR
  have he : e₁ = e₂ := by
    by_contra hne_e
    rcases lt_or_gt_of_ne hne_e with hlt | hgt
    · have hpow : p ^ e₂ = p ^ e₁ * p ^ (e₂ - e₁) := by rw [← pow_add, Nat.add_sub_cancel' hlt.le]
      rw [hpow, ← mul_assoc] at hmulN
      have hcancel := Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos e₁)
        (by linarith : m₁ * p ^ (e₂ - e₁) * p ^ e₁ = m₂ * p ^ e₁)
      exact hnd₂ (hcancel ▸ dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m₁)
    · have hpow : p ^ e₁ = p ^ e₂ * p ^ (e₁ - e₂) := by rw [← pow_add, Nat.add_sub_cancel' hgt.le]
      rw [hpow, ← mul_assoc] at hmulN
      have hcancel := Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos e₂)
        (by linarith : m₁ * p ^ e₂ = m₂ * p ^ (e₁ - e₂) * p ^ e₂)
      exact hnd₁ (hcancel.symm ▸ dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m₂)
  subst he
  have hm : m₁ = m₂ := Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos e₁) hmulN
  exact hne (Prod.ext hm rfl)

theorem shiftCoeff1_slope_ne_wittCarry {m e K₁ : ℕ} (hnd : ¬ p ∣ m) :
    (m : ℝ) / (p : ℝ) ^ e - 1 ≠ (p : ℝ) * (K₁ : ℝ) - 1 := by
  intro heq
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hdiv : (m : ℝ) / (p : ℝ) ^ e = (p : ℝ) * (K₁ : ℝ) := by linarith
  have hmulR : (m : ℝ) = (p : ℝ) * (K₁ : ℝ) * (p : ℝ) ^ e := (div_eq_iff (pow_pos hp_pos e).ne').mp hdiv
  have hmulN : m = p * K₁ * p ^ e := by exact_mod_cast hmulR
  exact hnd (hmulN ▸ ⟨K₁ * p ^ e, by ring⟩)

/-- Helper: `(a + r)^n - a^n` has `HasValGt v _ (n * addVal v a)` whenever `HasValGt v r (addVal v a)`. -/
theorem pow_add_sub_pow_hasValGt {a r : L} (_ha : a ≠ 0) (hr : HasValGt v r (addVal v a)) (n : ℕ) :
    HasValGt v ((a + r) ^ n - a ^ n) ((n : ℝ) * addVal v a) := by
  induction n with
  | zero => simp [hasValGt_zero]
  | succ n ih =>
    have hsplit : (a + r) ^ (n + 1) - a ^ (n + 1) =
        ((a + r) ^ n - a ^ n) * a + (a + r) ^ n * r := by ring
    rw [hsplit]
    have har_ge : HasValGe v (a + r) (addVal v a) :=
      hasValGe_add v (Or.inr le_rfl) (hr.imp_right le_of_lt)
    have hpow_ge : HasValGe v ((a + r) ^ n) ((n : ℝ) * addVal v a) :=
      hasValGe_pow v har_ge n
    have h1 := hasValGt_mul_of_ge_gt v (Or.inr le_rfl : HasValGe v a (addVal v a)) ih
    have h2 := hasValGt_mul_of_ge_gt v hpow_ge hr
    have h1' : HasValGt v (((a + r) ^ n - a ^ n) * a) (((n + 1 : ℕ) : ℝ) * addVal v a) := by
      rw [mul_comm]; apply hasValGt_mono v _ h1; push_cast; ring_nf; exact le_rfl
    have h2' : HasValGt v ((a + r) ^ n * r) (((n + 1 : ℕ) : ℝ) * addVal v a) := by
      apply hasValGt_mono v _ h2; push_cast; ring_nf; exact le_rfl
    exact hasValGt_add v h1' h2'

/-- Uniform lower bound on coefficients of `A * B` when `A(0) = B(0) = 0` and every `j ≥ 1` has
`HasValGe (-j * τ - M)`. -/
theorem hasValGe_mul_zero_const_coeff {A B : Polynomial L} {τ M₁ M₂ : ℝ}
    (hA0 : A.coeff 0 = 0) (hB0 : B.coeff 0 = 0)
    (hA : ∀ j : ℕ, 1 ≤ j → HasValGe v (A.coeff j) (-(j : ℝ) * τ - M₁))
    (hB : ∀ j : ℕ, 1 ≤ j → HasValGe v (B.coeff j) (-(j : ℝ) * τ - M₂))
    (n : ℕ) :
    HasValGe v ((A * B).coeff n) (-(n : ℝ) * τ - (M₁ + M₂)) := by
  rw [Polynomial.coeff_mul]
  apply hasValGe_sum
  intro ij hij
  have hsum : ij.1 + ij.2 = n := by simpa using hij
  by_cases h1 : ij.1 = 0
  · rw [h1, hA0, zero_mul]; exact hasValGe_zero v _
  · by_cases h2 : ij.2 = 0
    · rw [h2, hB0, mul_zero]; exact hasValGe_zero v _
    · have hmul := hasValGe_mul v (hA ij.1 (Nat.pos_of_ne_zero h1)) (hB ij.2 (Nat.pos_of_ne_zero h2))
      apply hasValGe_mono v _ hmul
      have hcast : (n : ℝ) = (ij.1 : ℝ) + (ij.2 : ℝ) := by exact_mod_cast hsum.symm
      rw [hcast]; ring_nf; exact le_rfl

theorem hasValGe_pow_zero_const_coeff {A : Polynomial L} {τ M : ℝ}
    (hA0 : A.coeff 0 = 0)
    (hA : ∀ j : ℕ, 1 ≤ j → HasValGe v (A.coeff j) (-(j : ℝ) * τ - M))
    {k : ℕ} (hk : 1 ≤ k) :
    (A ^ k).coeff 0 = 0 ∧
    ∀ n : ℕ, HasValGe v ((A ^ k).coeff n) (-(n : ℝ) * τ - (k : ℝ) * M) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · refine ⟨by simpa using hA0, fun n => ?_⟩
      by_cases hn0 : n = 0
      · subst hn0; simpa [hA0] using hasValGe_zero v _
      · simpa using hA n (Nat.pos_of_ne_zero hn0)
    · obtain ⟨h0k, hgek⟩ := ih (Nat.pos_of_ne_zero hk0)
      refine ⟨by rw [pow_succ, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul,
          ← Polynomial.coeff_zero_eq_eval_zero, h0k, zero_mul], fun n => ?_⟩
      rw [pow_succ]
      have hmul := hasValGe_mul_zero_const_coeff v h0k hA0 (fun j _ => hgek j) hA n
      apply hasValGe_mono v _ hmul
      push_cast; ring_nf; exact le_rfl

theorem coeff_zero_and_one_of_mul_zero_const {A B : Polynomial L}
    (hA0 : A.coeff 0 = 0) (hB0 : B.coeff 0 = 0) :
    (A * B).coeff 0 = 0 ∧ (A * B).coeff 1 = 0 := by
  refine ⟨by rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul,
      ← Polynomial.coeff_zero_eq_eval_zero, hA0, zero_mul], ?_⟩
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  have hsum : ij.1 + ij.2 = 1 := by simpa using hij
  by_cases h1 : ij.1 = 0
  · rw [h1, hA0, zero_mul]
  · have h2 : ij.2 = 0 := by omega
    rw [h2, hB0, mul_zero]

/-- **KEY THEOREM — Automatic `W_2`-Demotion Non-Collapse (`w2_demotion_not_collapsed`):**
Let `F, G, Q ∈ L[Z]` with `asReduce p F = F`, `F(0) = 0`, `F.natDegree ≤ D`, critical invariants
`(τ₁, K₁)`, and high-term margin `η₀ > 0`. Let `P := asReduce p (G + Q)`!
Then for ANY `z₁ ≠ 0` with `addVal v z₁ = τ₁ - ε'` (`0 < ε'`, `D * ε' < η₀`) such that `ε'` avoids
the finitely many crossings among `{WittCarryLine} ∪ activeLines(P)`, the combined demoted polynomial
`w2SecondaryPoly p (w2Shift (F, G) z₁) + (shiftPoly Q z₁ - C (Q.eval z₁))` is **NOT** `W_1`-collapsed
at `σ₁ = τ₁ + (K₁ - 3 / 4) * ε'`! -/
theorem w2_demotion_not_collapsed
    {F G Q : Polynomial L} {D K₁ : ℕ} {τ₁ ε' η₀ : ℝ}
    (hF_red : asReduce p F = F) (hF0 : F.eval 0 = 0) (hdeg : F.natDegree ≤ D)
    (hne : (activeExps p F).Nonempty)
    (hrho : critRadius v p F hne = τ₁) (hKeq : topCritDeg v p F hne = K₁)
    (hhigh : ∀ k : ℕ, K₁ < k → ¬ p ∣ k → HasValGe v (F.coeff k) (-(k : ℝ) * τ₁ + η₀))
    (hε : 0 < ε') (hη : (D : ℝ) * ε' < η₀)
    {z₁ : L} (hz₁_ne : z₁ ≠ 0) (hz₁ : addVal v z₁ = τ₁ - ε')
    (havoid_main : ∀ me ∈ shiftCoeff1Pairs p (asReduce p (G + Q)),
      (addVal v ((asReduce p (G + Q)).coeff me.1) + ((me.1 - p ^ me.2 : ℕ) : ℝ) * τ₁) / (p : ℝ) ^ me.2 -
        ((me.1 : ℝ) / (p : ℝ) ^ me.2 - 1) * ε' ≠
      -τ₁ - ((p : ℝ) * (K₁ : ℝ) - 1) * ε')
    (havoid_pair : ∀ me₁ ∈ shiftCoeff1Pairs p (asReduce p (G + Q)),
      ∀ me₂ ∈ shiftCoeff1Pairs p (asReduce p (G + Q)), me₁ ≠ me₂ →
      (addVal v ((asReduce p (G + Q)).coeff me₁.1) + ((me₁.1 - p ^ me₁.2 : ℕ) : ℝ) * τ₁) / (p : ℝ) ^ me₁.2 -
        ((me₁.1 : ℝ) / (p : ℝ) ^ me₁.2 - 1) * ε' ≠
      (addVal v ((asReduce p (G + Q)).coeff me₂.1) + ((me₂.1 - p ^ me₂.2 : ℕ) : ℝ) * τ₁) / (p : ℝ) ^ me₂.2 -
        ((me₂.1 : ℝ) / (p : ℝ) ^ me₂.2 - 1) * ε') :
    ¬ IsCollapsedAt v p
      (w2SecondaryPoly p (w2Shift (F, G) z₁) + (shiftPoly Q z₁ - Polynomial.C (Q.eval z₁)))
      (τ₁ + ((K₁ : ℝ) - 3 / 4) * ε') := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hsp := topCritDeg_spec v p F hne
  rw [hrho, hKeq, hF_red] at hsp
  obtain ⟨hK1, hKnd, hFK_ne, hFK_val, hF_col_raw, _⟩ := hsp
  have hF_col : ∀ j : ℕ, 1 ≤ j → ¬ p ∣ j → HasValGe v (F.coeff j) (-(j : ℝ) * τ₁) := by
    intro j hj hnd; simpa [hF_red] using hF_col_raw j hj hnd
  have hF_dvd : ∀ j : ℕ, j ≠ 0 → p ∣ j → F.coeff j = 0 := by
    intro j hj hd; rw [← hF_red]; exact asReduce_coeff_dvd p F hj hd
  have hF0_coeff : F.coeff 0 = 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
  -- Introduce abbreviations for the 4 pieces!
  let ΔF := shiftPoly F z₁ - Polynomial.C (F.eval z₁)
  let ΔG := shiftPoly G z₁ - Polynomial.C (G.eval z₁)
  let ΔQ := shiftPoly Q z₁ - Polynomial.C (Q.eval z₁)
  let rF := asReduce p ΔF
  let U := asReduceU p ΔF
  let wpU := wp p U
  let P := asReduce p (G + Q)
  -- Express `w2SecondaryPoly p (w2Shift (F, G) z₁) + ΔQ` cleanly!
  have hsec_eq : w2SecondaryPoly p (w2Shift (F, G) z₁) + ΔQ =
      (ΔG + ΔQ) + (-wittS1 p (Polynomial.C (F.eval z₁)) ΔF) +
      (wittS1 p U wpU - wittS1 p rF wpU) := by
    unfold w2SecondaryPoly w2ReduceFst
    dsimp only [w2Shift]
    have h01 : (shiftPoly F z₁).eval 0 = F.eval z₁ := by rw [shiftPoly_eval, add_zero]
    have h02 : (shiftPoly G z₁).eval 0 = G.eval z₁ := by rw [shiftPoly_eval, add_zero]
    rw [h01, h02, w2Sub_eq_delta]
    dsimp only [ΔF, ΔG, ΔQ, rF, U, wpU]
    ring
  -- Show `(asReduce p (ΔG + ΔQ)).coeff 1 = (asReduce p (shiftPoly P z₁ - C (P.eval z₁))).coeff 1`!
  have hGQ_eq : (asReduce p (ΔG + ΔQ)).coeff 1 =
      (asReduce p (shiftPoly P z₁ - Polynomial.C (P.eval z₁))).coeff 1 := by
    have hwp_GQ : InWP p (shiftPoly (G + Q) z₁ - shiftPoly P z₁) :=
      shiftPoly_asReduce_sub_wp p (G + Q) z₁
    obtain ⟨w, hw⟩ := hwp_GQ
    have hdiff : (ΔG + ΔQ) - (shiftPoly P z₁ - Polynomial.C (P.eval z₁)) =
        wp p (w - Polynomial.C (w.coeff 0)) +
        Polynomial.C (wp p (w.coeff 0) - ((G + Q).eval z₁ - P.eval z₁)) := by
      have hadd : shiftPoly (G + Q) z₁ = shiftPoly G z₁ + shiftPoly Q z₁ := by
        unfold shiftPoly; simp [Polynomial.add_comp]
      have hev : (G + Q).eval z₁ = G.eval z₁ + Q.eval z₁ := Polynomial.eval_add
      have hC_wp : wp p (Polynomial.C (w.coeff 0)) = Polynomial.C (wp p (w.coeff 0)) := by
        simp [wp]
      rw [wp_sub, hC_wp, hw, hadd, hev]
      dsimp only [ΔG, ΔQ]; simp only [map_sub, map_add]; ring
    have h1 := congrArg (fun f => (asReduce p f).coeff 1) hdiff
    rw [asReduce_sub, Polynomial.coeff_sub] at h1
    have hrhs0 : (asReduce p (wp p (w - Polynomial.C (w.coeff 0)) +
        Polynomial.C (wp p (w.coeff 0) - ((G + Q).eval z₁ - P.eval z₁)))).coeff 1 = 0 := by
      rw [asReduce_add, Polynomial.coeff_add,
        asReduce_wp_eq_zero_of_coeff_zero p _ (by simp), Polynomial.coeff_zero, zero_add,
        show asReduce p (Polynomial.C _) = Polynomial.C _ by
          rw [← Polynomial.monomial_zero_left, asReduce_monomial, splitP_zero, frobInv_zero],
        Polynomial.coeff_C, ite_eq_right_iff.mpr fun h => absurd h (by decide)]
    rw [hrhs0] at h1
    exact sub_eq_zero.mp h1
  -- Main Witt carry term `T_main = K₁ * (F_K₁)^p * z₁^(p*K₁ - 1)`!
  let T_main : L := (K₁ : L) * (F.coeff K₁) ^ p * z₁ ^ (p * K₁ - 1)
  have hKL_ne : (K₁ : L) ≠ 0 := by
    intro hz
    rw [← zcast_natCast p K₁] at hz
    have h0 : (K₁ : ZMod p) = 0 := (ZMod.castHom (dvd_refl p) L).injective (by simpa [zcast] using hz)
    exact hKnd ((ZMod.natCast_eq_zero_iff K₁ p).mp h0)
  have hT_ne : T_main ≠ 0 :=
    mul_ne_zero (mul_ne_zero hKL_ne (pow_ne_zero p hFK_ne)) (pow_ne_zero _ hz₁_ne)
  have hT_val : addVal v T_main = -τ₁ - ((p : ℝ) * (K₁ : ℝ) - 1) * ε' := by
    dsimp only [T_main]
    have h1 : 1 ≤ p * K₁ := Nat.mul_pos (Fact.out : p.Prime).pos hK1
    rw [addVal_mul v (mul_ne_zero hKL_ne (pow_ne_zero p hFK_ne)) (pow_ne_zero _ hz₁_ne),
      addVal_mul v hKL_ne (pow_ne_zero p hFK_ne),
      addVal_natCast_of_not_dvd v p hKnd, addVal_pow v hFK_ne p, hFK_val,
      addVal_pow v hz₁_ne (p * K₁ - 1), hz₁, Nat.cast_sub h1]
    push_cast; ring
  -- Part 1: Exact valuation of `F.eval z₁ = F.coeff K₁ * z₁^K₁ + R₀`!
  let leadF : L := F.coeff K₁ * z₁ ^ K₁
  have hleadF_ne : leadF ≠ 0 := mul_ne_zero hFK_ne (pow_ne_zero K₁ hz₁_ne)
  have hleadF_val : addVal v leadF = -(K₁ : ℝ) * ε' := by
    dsimp only [leadF]
    rw [addVal_mul v hFK_ne (pow_ne_zero K₁ hz₁_ne), hFK_val, addVal_pow v hz₁_ne K₁, hz₁]; ring
  have hR₀_gt : HasValGt v (F.eval z₁ - leadF) (-(K₁ : ℝ) * ε') := by
    have hexp : F.eval z₁ - leadF = ∑ j ∈ F.support.erase K₁, F.coeff j * z₁ ^ j := by
      rw [Polynomial.eval_eq_sum]; unfold Polynomial.sum
      have hKmem : K₁ ∈ F.support := Polynomial.mem_support_iff.mpr hFK_ne
      rw [← Finset.add_sum_erase _ _ hKmem]; dsimp [leadF]; ring
    rw [hexp]; apply hasValGt_sum; intro j hj
    have hj_ne : j ≠ K₁ := (Finset.mem_erase.mp hj).1
    have hj_mem : j ∈ F.support := (Finset.mem_erase.mp hj).2
    by_cases hj0 : j = 0
    · subst hj0; rw [hF0_coeff, zero_mul]; exact hasValGt_zero v _
    · by_cases hd : p ∣ j
      · rw [hF_dvd j hj0 hd, zero_mul]; exact hasValGt_zero v _
      · have hz_pow : HasValGe v (z₁ ^ j) ((j : ℝ) * (τ₁ - ε')) :=
          hasValGe_pow v (Or.inr hz₁.ge) j
        by_cases hjK : K₁ < j
        · have hjD : j ≤ D := (Polynomial.le_natDegree_of_mem_supp j hj_mem).trans hdeg
          have hmul := hasValGe_mul v (hhigh j hjK hd) hz_pow
          apply hasValGe_imp_hasValGt v _ hmul
          have hjDr : (j : ℝ) ≤ (D : ℝ) := by exact_mod_cast hjD
          have hK1r : (1 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK1
          nlinarith
        · have hjlt : j < K₁ := lt_of_le_of_ne (Nat.le_of_not_lt hjK) hj_ne
          have hmul := hasValGe_mul v (hF_col j (Nat.pos_of_ne_zero hj0) hd) hz_pow
          apply hasValGe_imp_hasValGt v _ hmul
          have hjr : (j : ℝ) < (K₁ : ℝ) := by exact_mod_cast hjlt
          nlinarith
  have hFz₁_ge : HasValGe v (F.eval z₁) (-(K₁ : ℝ) * ε') := by
    have : F.eval z₁ = leadF + (F.eval z₁ - leadF) := by ring
    rw [this]; exact hasValGe_add v (Or.inr hleadF_val.ge) (hR₀_gt.imp_right le_of_lt)
  -- Part 2: Exact linear coeff of `ΔF`: `ΔF.coeff 1 = leadDF + R₂`!
  let leadDF : L := (K₁ : L) * F.coeff K₁ * z₁ ^ (K₁ - 1)
  have hleadDF_ne : leadDF ≠ 0 := mul_ne_zero (mul_ne_zero hKL_ne hFK_ne) (pow_ne_zero _ hz₁_ne)
  have hleadDF_val : addVal v leadDF = -τ₁ - ((K₁ : ℝ) - 1) * ε' := by
    dsimp only [leadDF]
    rw [addVal_mul v (mul_ne_zero hKL_ne hFK_ne) (pow_ne_zero _ hz₁_ne),
      addVal_mul v hKL_ne hFK_ne, addVal_natCast_of_not_dvd v p hKnd, hFK_val,
      addVal_pow v hz₁_ne (K₁ - 1), hz₁, Nat.cast_sub hK1]; push_cast; ring
  have hR₂_gt : HasValGt v (ΔF.coeff 1 - leadDF) (-τ₁ - ((K₁ : ℝ) - 1) * ε') := by
    have h1 : ΔF.coeff 1 - leadDF =
        ∑ k ∈ F.support.erase K₁,
          if 1 ≤ k then ((Nat.choose k 1 : ℕ) : L) * F.coeff k * z₁ ^ (k - 1) else 0 := by
      dsimp only [ΔF, leadDF]
      rw [Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right_iff.mpr fun h => absurd h (by decide), sub_zero, coeff_shiftPoly]
      have hKmem : K₁ ∈ F.support := Polynomial.mem_support_iff.mpr hFK_ne
      rw [← Finset.add_sum_erase _ _ hKmem, ite_eq_left_iff.mpr fun h => absurd hK1 h, Nat.choose_one_right]; ring
    rw [h1]; apply hasValGt_sum; intro k hk
    have hk_ne := (Finset.mem_erase.mp hk).1
    have hk_mem := (Finset.mem_erase.mp hk).2
    split_ifs with h1k
    · by_cases hd : p ∣ k
      · rw [hF_dvd k (by omega) hd, mul_zero, zero_mul]; exact hasValGt_zero v _
      · have hch := hasValGe_natCast v p (Nat.choose k 1)
        have hz_pow : HasValGe v (z₁ ^ (k - 1)) (((k - 1 : ℕ) : ℝ) * (τ₁ - ε')) :=
          hasValGe_pow v (Or.inr hz₁.ge) (k - 1)
        have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub h1k
        by_cases hkK : K₁ < k
        · have hkD : k ≤ D := (Polynomial.le_natDegree_of_mem_supp k hk_mem).trans hdeg
          have hmul := hasValGe_mul v (hasValGe_mul v hch (hhigh k hkK hd)) hz_pow
          apply hasValGe_imp_hasValGt v _ hmul
          rw [zero_add, hsub]
          have hkDr : (k : ℝ) ≤ (D : ℝ) := by exact_mod_cast hkD
          have hK1r : (1 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK1
          nlinarith
        · have hklt : k < K₁ := lt_of_le_of_ne (Nat.le_of_not_lt hkK) hk_ne
          have hmul := hasValGe_mul v (hasValGe_mul v hch (hF_col k h1k hd)) hz_pow
          apply hasValGe_imp_hasValGt v _ hmul
          rw [zero_add, hsub]
          have hkr : (k : ℝ) < (K₁ : ℝ) := by exact_mod_cast hklt
          nlinarith
    · exact hasValGt_zero v _
  -- Uniform lower bound on ALL positive coeffs of `ΔF`!
  have hΔF0 : ΔF.coeff 0 = 0 := by
    dsimp only [ΔF]; rw [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_zero_eq_eval_zero,
      shiftPoly_eval, add_zero, sub_self]
  have hΔF_ge : ∀ j : ℕ, 1 ≤ j → HasValGe v (ΔF.coeff j) (-(j : ℝ) * τ₁ - ((K₁ : ℝ) - 1) * ε') := by
    intro j hj1
    dsimp only [ΔF]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right_iff.mpr fun h => absurd h (by omega), sub_zero, coeff_shiftPoly]
    apply hasValGe_sum; intro k hk
    split_ifs with hjk
    · have hk1 : 1 ≤ k := le_trans hj1 hjk
      by_cases hd : p ∣ k
      · rw [hF_dvd k (by omega) hd, mul_zero, zero_mul]; exact hasValGe_zero v _
      · have hch := hasValGe_natCast v p (Nat.choose k j)
        have hz_pow : HasValGe v (z₁ ^ (k - j)) (((k - j : ℕ) : ℝ) * (τ₁ - ε')) :=
          hasValGe_pow v (Or.inr hz₁.ge) (k - j)
        have hsub : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := Nat.cast_sub hjk
        by_cases hkK : K₁ < k
        · have hkD : k ≤ D := (Polynomial.le_natDegree_of_mem_supp k hk).trans hdeg
          have hmul := hasValGe_mul v (hasValGe_mul v hch (hhigh k hkK hd)) hz_pow
          apply hasValGe_mono v _ hmul
          rw [zero_add, hsub]
          have hkDr : (k : ℝ) ≤ (D : ℝ) := by exact_mod_cast hkD
          have hj1r : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
          have hK1r : (1 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK1
          nlinarith
        · have hmul := hasValGe_mul v (hasValGe_mul v hch (hF_col k hk1 hd)) hz_pow
          apply hasValGe_mono v _ hmul
          rw [zero_add, hsub]
          have hkr : (k : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast (Nat.le_of_not_lt hkK)
          have hj1r : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
          nlinarith
    · exact hasValGe_zero v _
  -- Part 3: Bound `rem_S1 := (asReduce p (-wittS1 p (C (F.eval z₁)) ΔF)).coeff 1 - T_main`!
  set S_F := -wittS1 p (Polynomial.C (F.eval z₁)) ΔF
  have hSF_coeff1 : S_F.coeff 1 = (F.eval z₁) ^ (p - 1) * ΔF.coeff 1 := by
    dsimp only [S_F]; unfold wittS1
    rw [Polynomial.coeff_neg, coeff_finset_sum]
    have hpm1 : p - 1 ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hpm1]
    have hrest0 : ∑ k ∈ (Finset.Ico 1 p).erase (p - 1),
        (zcast p (wittCarryCoeff p k) * Polynomial.C (F.eval z₁) ^ k * ΔF ^ (p - k)).coeff 1 = 0 := by
      apply Finset.sum_eq_zero; intro k hk
      have hk_ne : k ≠ p - 1 := (Finset.mem_erase.mp hk).1
      have hk_mem := Finset.mem_Ico.mp (Finset.mem_erase.mp hk).2
      have hge2 : 2 ≤ p - k := by omega
      have hC_eq : (zcast p (wittCarryCoeff p k) : Polynomial L) * Polynomial.C (F.eval z₁) ^ k =
          Polynomial.C ((zcast p (wittCarryCoeff p k) : L) * (F.eval z₁) ^ k) := by
        have hzc : (zcast p (wittCarryCoeff p k) : Polynomial L) = Polynomial.C (zcast p (wittCarryCoeff p k) : L) := by
          rw [← ZMod.natCast_zmod_val (wittCarryCoeff p k), zcast_natCast, zcast_natCast, map_natCast]
        rw [hzc, ← map_pow, ← map_mul]
      rw [hC_eq, Polynomial.coeff_C_mul]
      have hpow0 : (ΔF ^ (p - k)).coeff 1 = 0 := by
        have hsplit : p - k = (p - k - 1) + 1 := by omega
        rw [hsplit, pow_succ]
        have h1 : (ΔF ^ (p - k - 1)).coeff 0 = 0 :=
          (hasValGe_pow_zero_const_coeff v hΔF0 hΔF_ge (show 1 ≤ p - k - 1 by omega)).1
        exact (coeff_zero_and_one_of_mul_zero_const h1 hΔF0).2
      rw [hpow0, mul_zero]
    rw [hrest0, add_zero]
    have hcoeff_pm1 : wittCarryCoeff p (p - 1) = (-1 : ZMod p) := by
      unfold wittCarryCoeff
      have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
      have hch : Nat.choose p (p - 1) = p := by
        rw [Nat.choose_symm (by omega), Nat.choose_one_right]
      rw [hch, Nat.div_self hp1]; simp
    rw [hcoeff_pm1, zcast_neg, zcast_one, show p - (p - 1) = 1 by omega, pow_one,
      neg_one_mul, neg_mul, Polynomial.coeff_neg, neg_neg, ← map_pow, Polynomial.coeff_C_mul]
  have hSF_main_rem : HasValGt v (S_F.coeff 1 - T_main) (addVal v T_main) := by
    rw [hSF_coeff1, hT_val]
    have hprod_eq : leadF ^ (p - 1) * leadDF = T_main := by
      dsimp only [leadF, leadDF, T_main]
      have hpow1 : (F.coeff K₁) ^ (p - 1) * F.coeff K₁ = (F.coeff K₁) ^ p := by
        rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).pos]
      have hpow2 : (z₁ ^ K₁) ^ (p - 1) * z₁ ^ (K₁ - 1) = z₁ ^ (p * K₁ - 1) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        have h1 : K₁ * (p - 1) + (K₁ - 1) = p * K₁ - 1 := by
          have : K₁ * (p - 1) + K₁ = p * K₁ := by
            rw [Nat.mul_comm K₁ (p - 1), ← Nat.succ_mul, show (p - 1).succ = p by omega]
          omega
        exact h1
      calc (F.coeff K₁ * z₁ ^ K₁) ^ (p - 1) * ((K₁ : L) * F.coeff K₁ * z₁ ^ (K₁ - 1))
          = (K₁ : L) * ((F.coeff K₁) ^ (p - 1) * F.coeff K₁) * ((z₁ ^ K₁) ^ (p - 1) * z₁ ^ (K₁ - 1)) := by
              rw [mul_pow]; ring
        _ = (K₁ : L) * (F.coeff K₁) ^ p * z₁ ^ (p * K₁ - 1) := by rw [hpow1, hpow2]
    have hdecomp : (F.eval z₁) ^ (p - 1) * ΔF.coeff 1 - T_main =
        ((F.eval z₁) ^ (p - 1) - leadF ^ (p - 1)) * ΔF.coeff 1 +
        leadF ^ (p - 1) * (ΔF.coeff 1 - leadDF) := by rw [← hprod_eq]; ring
    rw [hdecomp]
    have hpow_gt : HasValGt v ((F.eval z₁) ^ (p - 1) - leadF ^ (p - 1))
        (((p - 1 : ℕ) : ℝ) * (-(K₁ : ℝ) * ε')) := by
      have hrew : F.eval z₁ = leadF + (F.eval z₁ - leadF) := by ring
      rw [hrew, ← hleadF_val]
      exact pow_add_sub_pow_hasValGt v hleadF_ne (hleadF_val.symm ▸ hR₀_gt) (p - 1)
    have hDF1_ge : HasValGe v (ΔF.coeff 1) (-τ₁ - ((K₁ : ℝ) - 1) * ε') := by
      simpa using hΔF_ge 1 le_rfl
    have h1 := hasValGt_mul_of_ge_gt v hDF1_ge hpow_gt
    rw [mul_comm] at h1
    have h2 := hasValGt_mul_of_ge_gt v
      (hasValGe_pow v (Or.inr hleadF_val.ge : HasValGe v leadF (-(K₁ : ℝ) * ε')) (p - 1)) hR₂_gt
    have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := Nat.cast_sub (Fact.out : p.Prime).pos
    refine hasValGt_add v (hasValGt_mono v ?_ h1) (hasValGt_mono v ?_ h2) <;> (rw [hp1]; ring_nf; exact le_rfl)
  have hSF_peeled_gt : HasValGt v ((asReduce p S_F).coeff 1 - S_F.coeff 1) (addVal v T_main) := by
    have hexp : (asReduce p S_F).coeff 1 - S_F.coeff 1 =
        ∑ n ∈ S_F.support.erase 1, if (splitP p n).2 = 1 then frobInv p (splitP p n).1 (S_F.coeff n) else 0 := by
      unfold asReduce; rw [coeff_finset_sum]
      simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
      by_cases h1 : (1 : ℕ) ∈ S_F.support
      · rw [← Finset.add_sum_erase _ _ h1, splitP_of_not_dvd p (Fact.out : p.Prime).not_dvd_one,
          ite_eq_left_iff.mpr fun h => absurd rfl h, frobInv_zero]; ring
      · have h0 : S_F.coeff 1 = 0 := by simpa [Polynomial.mem_support_iff] using h1
        rw [h0, sub_zero, Finset.erase_eq_of_notMem h1]
    rw [hexp, hT_val]; apply hasValGt_sum; intro n hn
    have hn_ne1 := (Finset.mem_erase.mp hn).1
    split_ifs with hsp
    · set e := (splitP p n).1
      have hn_eq : n = p ^ e := by have h := (splitP_spec p n).1; rw [hsp, mul_one] at h; exact h
      have he1 : 1 ≤ e := by
        by_contra! h0
        have hez : e = 0 := Nat.lt_one_iff.mp h0
        rw [hez, pow_zero] at hn_eq; exact hn_ne1 hn_eq
      have hpe_ge : (p : ℝ) ≤ (p : ℝ) ^ e := by
        exact_mod_cast (by simpa [pow_one] using Nat.pow_le_pow_right (Fact.out : p.Prime).pos he1 : p ≤ p ^ e)
      have hSFn_ge : HasValGe v (S_F.coeff n) (-(n : ℝ) * τ₁ - ((p : ℝ) * (K₁ : ℝ) - 1) * ε') := by
        dsimp only [S_F]; unfold wittS1
        rw [Polynomial.coeff_neg]
        apply hasValGe_neg
        rw [coeff_finset_sum]
        apply hasValGe_sum; intro k hk
        have hk_mem := Finset.mem_Ico.mp hk
        have hC_eq : (zcast p (wittCarryCoeff p k) : Polynomial L) * Polynomial.C (F.eval z₁) ^ k =
            Polynomial.C ((zcast p (wittCarryCoeff p k) : L) * (F.eval z₁) ^ k) := by
          have hzc : (zcast p (wittCarryCoeff p k) : Polynomial L) = Polynomial.C (zcast p (wittCarryCoeff p k) : L) := by
            rw [← ZMod.natCast_zmod_val (wittCarryCoeff p k), zcast_natCast, zcast_natCast, map_natCast]
          rw [hzc, ← map_pow, ← map_mul]
        rw [hC_eq, Polynomial.coeff_C_mul]
        have h1 := hasValGe_mul v (hasValGe_zcast v p (wittCarryCoeff p k))
          (hasValGe_pow v hFz₁_ge k)
        have h2 := (hasValGe_pow_zero_const_coeff v hΔF0 hΔF_ge (show 1 ≤ p - k by omega)).2 n
        have hmul := hasValGe_mul v h1 h2
        apply hasValGe_mono v _ hmul
        have hsub : ((p - k : ℕ) : ℝ) = (p : ℝ) - (k : ℝ) := Nat.cast_sub hk_mem.2.le
        have hpk1 : (1 : ℝ) ≤ (p : ℝ) - (k : ℝ) := by
          have : 1 ≤ p - k := by omega
          rw [← hsub]; exact_mod_cast this
        rw [zero_add, hsub]; nlinarith
      have hfrob := hasValGe_frobInv v p e hSFn_ge
      apply hasValGe_imp_hasValGt v _ hfrob
      have hpe_pos : (0 : ℝ) < (p : ℝ) ^ e := by linarith
      rw [lt_div_iff₀ hpe_pos]
      have hnr : (n : ℝ) = (p : ℝ) ^ e := by exact_mod_cast hn_eq
      rw [hnr]
      have hK1r : (1 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK1
      have hp2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      have hpos : (0 : ℝ) < ((p : ℝ) ^ e - 1) * ((p : ℝ) * (K₁ : ℝ) - 1) * ε' :=
        mul_pos (mul_pos (by linarith) (by nlinarith)) hε
      linarith
    · exact hasValGt_zero v _
  -- Part 4: Bound `rem_U := (asReduce p (wittS1 p U wpU - wittS1 p rF wpU)).coeff 1`!
  have hU0 : U.coeff 0 = 0 := asReduceU_coeff_zero p ΔF
  have hrF0 : rF.coeff 0 = 0 := by dsimp [rF]; rw [asReduce_coeff_zero, hΔF0]
  have hwpU0 : wpU.coeff 0 = 0 := by
    dsimp [wpU]; rw [wp_asReduceU, Polynomial.coeff_sub, hΔF0, hrF0, sub_self]
  have hU_ge : ∀ j : ℕ, 1 ≤ j → HasValGe v (U.coeff j) (-(j : ℝ) * τ₁ - ((K₁ : ℝ) - 1) * ε') := by
    intro j _
    dsimp only [U]; unfold asReduceU
    rw [coeff_finset_sum]
    apply hasValGe_sum; intro n _
    rw [coeff_finset_sum]
    apply hasValGe_sum; intro s hs
    rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    split_ifs with heq
    · have hs_lt := Finset.mem_range.mp hs
      have hn_pos : 1 ≤ n := by
        by_contra! h0
        have hnz : n = 0 := Nat.lt_one_iff.mp h0
        subst hnz; rw [splitP_zero] at hs_lt; omega
      have hfrob := hasValGe_frobInv v p ((splitP p n).1 - s) (hΔF_ge n hn_pos)
      apply hasValGe_mono v _ hfrob
      have hne_mul : n = p ^ ((splitP p n).1 - s) * j := by
        have h1 := (splitP_spec p n).1
        rw [← heq, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hs_lt.le]; exact h1
      have hnr : (n : ℝ) = (p : ℝ) ^ ((splitP p n).1 - s) * (j : ℝ) := by exact_mod_cast hne_mul
      have hpr_pos : (0 : ℝ) < (p : ℝ) ^ ((splitP p n).1 - s) := pow_pos hp_pos _
      have hpr_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ ((splitP p n).1 - s) := by
        exact_mod_cast Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
      rw [le_div_iff₀ hpr_pos, hnr]
      have hK1r : (1 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK1
      have hnn : (0 : ℝ) ≤ ((p : ℝ) ^ ((splitP p n).1 - s) - 1) * ((K₁ : ℝ) - 1) * ε' :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) hε.le
      linarith
    · exact hasValGe_zero v _
  have hrF_ge : ∀ j : ℕ, 1 ≤ j → HasValGe v (rF.coeff j) (-(j : ℝ) * τ₁ - ((K₁ : ℝ) - 1) * ε') := by
    intro j _
    dsimp only [rF]; unfold asReduce
    rw [coeff_finset_sum]
    apply hasValGe_sum; intro n _
    rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    split_ifs with heq
    · by_cases hn0 : n = 0
      · subst hn0; rw [hΔF0, map_zero]; exact hasValGe_zero v _
      · have hfrob := hasValGe_frobInv v p (splitP p n).1 (hΔF_ge n (Nat.pos_of_ne_zero hn0))
        apply hasValGe_mono v _ hfrob
        have hne_mul : n = p ^ (splitP p n).1 * j := by rw [← heq]; exact (splitP_spec p n).1
        have hnr : (n : ℝ) = (p : ℝ) ^ (splitP p n).1 * (j : ℝ) := by exact_mod_cast hne_mul
        have hpr_pos : (0 : ℝ) < (p : ℝ) ^ (splitP p n).1 := pow_pos hp_pos _
        have hpr_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ (splitP p n).1 := by
          exact_mod_cast Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
        rw [le_div_iff₀ hpr_pos, hnr]
        have hK1r : (1 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK1
        have hnn : (0 : ℝ) ≤ ((p : ℝ) ^ (splitP p n).1 - 1) * ((K₁ : ℝ) - 1) * ε' :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) hε.le
        linarith
    · exact hasValGe_zero v _
  have hwpU_ge : ∀ j : ℕ, 1 ≤ j → HasValGe v (wpU.coeff j) (-(j : ℝ) * τ₁ - ((K₁ : ℝ) - 1) * ε') := by
    intro j hj
    dsimp only [wpU]; rw [wp_asReduceU, Polynomial.coeff_sub]
    exact hasValGe_sub v (hΔF_ge j hj) (hrF_ge j hj)
  have hwitt_ab_gt : ∀ (A B : Polynomial L), A.coeff 0 = 0 → B.coeff 0 = 0 →
      (∀ j : ℕ, 1 ≤ j → HasValGe v (A.coeff j) (-(j : ℝ) * τ₁ - ((K₁ : ℝ) - 1) * ε')) →
      (∀ j : ℕ, 1 ≤ j → HasValGe v (B.coeff j) (-(j : ℝ) * τ₁ - ((K₁ : ℝ) - 1) * ε')) →
      HasValGt v ((asReduce p (wittS1 p A B)).coeff 1) (addVal v T_main) := by
    intro A B hA0 hB0 hAge hBge
    rw [hT_val]; unfold asReduce; rw [coeff_finset_sum]
    simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    apply hasValGt_sum; intro n _
    split_ifs with hsp
    · set e := (splitP p n).1
      have hn_eq : n = p ^ e := by have h := (splitP_spec p n).1; rw [hsp, mul_one] at h; exact h
      rcases eq_or_ne e 0 with he0 | hene
      · -- `n = 1`: `(wittS1 p A B).coeff 1 = 0`!
        have hn1 : n = 1 := by rw [hn_eq, he0, pow_zero]
        rw [hn1]
        have hzero : (wittS1 p A B).coeff 1 = 0 := by
          unfold wittS1; rw [coeff_finset_sum]
          apply Finset.sum_eq_zero; intro k hk
          have hk_mem := Finset.mem_Ico.mp hk
          have hC_eq : (zcast p (wittCarryCoeff p k) : Polynomial L) = Polynomial.C (zcast p (wittCarryCoeff p k) : L) := by
            rw [← ZMod.natCast_zmod_val (wittCarryCoeff p k), zcast_natCast, zcast_natCast, map_natCast]
          rw [hC_eq, mul_assoc, Polynomial.coeff_C_mul]
          have hAk0 := (hasValGe_pow_zero_const_coeff v hA0 hAge hk_mem.1).1
          have hBk0 := (hasValGe_pow_zero_const_coeff v hB0 hBge (show 1 ≤ p - k by omega)).1
          rw [(coeff_zero_and_one_of_mul_zero_const hAk0 hBk0).2, mul_zero]
        rw [hzero, map_zero]; exact hasValGt_zero v _
      · have he1 : 1 ≤ e := Nat.pos_of_ne_zero hene
        have hpe_ge : (p : ℝ) ≤ (p : ℝ) ^ e := by
          exact_mod_cast (by simpa [pow_one] using Nat.pow_le_pow_right (Fact.out : p.Prime).pos he1 : p ≤ p ^ e)
        have hABn : HasValGe v ((wittS1 p A B).coeff n) (-(n : ℝ) * τ₁ - (p : ℝ) * (((K₁ : ℝ) - 1) * ε')) := by
          unfold wittS1; rw [coeff_finset_sum]
          apply hasValGe_sum; intro k hk
          have hk_mem := Finset.mem_Ico.mp hk
          have hC_eq : (zcast p (wittCarryCoeff p k) : Polynomial L) = Polynomial.C (zcast p (wittCarryCoeff p k) : L) := by
            rw [← ZMod.natCast_zmod_val (wittCarryCoeff p k), zcast_natCast, zcast_natCast, map_natCast]
          rw [hC_eq, mul_assoc, Polynomial.coeff_C_mul]
          have hAk := hasValGe_pow_zero_const_coeff v hA0 hAge hk_mem.1
          have hBk := hasValGe_pow_zero_const_coeff v hB0 hBge (show 1 ≤ p - k by omega)
          have hmul := hasValGe_mul v (hasValGe_zcast v p (wittCarryCoeff p k))
            (hasValGe_mul_zero_const_coeff v hAk.1 hBk.1 (fun j _ => hAk.2 j) (fun j _ => hBk.2 j) n)
          apply hasValGe_mono v _ hmul
          have hsub : ((p - k : ℕ) : ℝ) = (p : ℝ) - (k : ℝ) := Nat.cast_sub hk_mem.2.le
          rw [zero_add, hsub]; ring_nf; exact le_rfl
        have hfrob := hasValGe_frobInv v p e hABn
        apply hasValGe_imp_hasValGt v _ hfrob
        have hpe_pos : (0 : ℝ) < (p : ℝ) ^ e := by linarith
        rw [lt_div_iff₀ hpe_pos]
        have hnr : (n : ℝ) = (p : ℝ) ^ e := by exact_mod_cast hn_eq
        rw [hnr]
        have hK1r : (1 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK1
        have hp2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
        have hnn1 : (0 : ℝ) ≤ ((p : ℝ) ^ e - (p : ℝ)) * ((p : ℝ) * (K₁ : ℝ) - 1) * ε' :=
          mul_nonneg (mul_nonneg (by linarith) (by nlinarith)) hε.le
        have hpos2 : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) * (K₁ : ℝ) * ε' :=
          mul_pos (mul_pos (mul_pos hp_pos (by linarith)) (by linarith)) hε
        linarith
    · exact hasValGt_zero v _
  -- Combine all 4 pieces via `addVal_add_sum_distinct_le`!
  intro hcol_all
  have hge1 := hcol_all 1 le_rfl (Fact.out : p.Prime).not_dvd_one
  let term : ℕ × ℕ → L := fun me =>
    frobInv p me.2 (((Nat.choose me.1 (p ^ me.2) : ℕ) : L) * P.coeff me.1 * z₁ ^ (me.1 - p ^ me.2))
  let rem : L := (S_F.coeff 1 - T_main) + ((asReduce p S_F).coeff 1 - S_F.coeff 1) +
    ((asReduce p (wittS1 p U wpU)).coeff 1 - (asReduce p (wittS1 p rF wpU)).coeff 1)
  have htotal_eq :
      (asReduce p (w2SecondaryPoly p (w2Shift (F, G) z₁) + ΔQ)).coeff 1 =
        T_main + (∑ me ∈ shiftCoeff1Pairs p P, term me) + rem := by
    rw [hsec_eq, asReduce_add, asReduce_add, asReduce_sub,
      Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_sub,
      hGQ_eq, coeff1_asReduce_shiftPoly_sub_C p P z₁]
    dsimp only [S_F, rem, term]; ring
  have hterm_spec (me : ℕ × ℕ) (hme : me ∈ shiftCoeff1Pairs p P) :
      term me ≠ 0 ∧
      addVal v (term me) =
        (addVal v (P.coeff me.1) + ((me.1 - p ^ me.2 : ℕ) : ℝ) * τ₁) / (p : ℝ) ^ me.2 -
          ((me.1 : ℝ) / (p : ℝ) ^ me.2 - 1) * ε' := by
    have hf := Finset.mem_filter.mp hme
    have hmem_m := Finset.mem_erase.mp (Finset.mem_product.mp hf.1).1
    have hm0 : me.1 ≠ 0 := hmem_m.1
    have hPm_ne : P.coeff me.1 ≠ 0 := Polynomial.mem_support_iff.mp hmem_m.2
    have hle : p ^ me.2 ≤ me.1 := hf.2.1
    have hch_ne : ((Nat.choose me.1 (p ^ me.2) : ℕ) : L) ≠ 0 := hf.2.2
    have hch_nd : ¬ p ∣ Nat.choose me.1 (p ^ me.2) := by
      intro hd; apply hch_ne
      rw [← zcast_natCast p (Nat.choose me.1 (p ^ me.2))]
      rw [(ZMod.natCast_eq_zero_iff _ p).mpr hd, zcast_zero]
    have hprod_ne : ((Nat.choose me.1 (p ^ me.2) : ℕ) : L) * P.coeff me.1 * z₁ ^ (me.1 - p ^ me.2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hch_ne hPm_ne) (pow_ne_zero _ hz₁_ne)
    have ht_ne : term me ≠ 0 := by
      intro hz
      have h1 := frobInv_pow_p_iter p me.2 (((Nat.choose me.1 (p ^ me.2) : ℕ) : L) * P.coeff me.1 * z₁ ^ (me.1 - p ^ me.2))
      change (term me) ^ (p ^ me.2) = _ at h1
      rw [hz, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] at h1
      exact hprod_ne h1.symm
    refine ⟨ht_ne, ?_⟩
    dsimp only [term]
    rw [addVal_frobInv v p me.2 hprod_ne,
      addVal_mul v (mul_ne_zero hch_ne hPm_ne) (pow_ne_zero _ hz₁_ne),
      addVal_mul v hch_ne hPm_ne, addVal_natCast_of_not_dvd v p hch_nd,
      addVal_pow v hz₁_ne (me.1 - p ^ me.2), hz₁, zero_add]
    have hpe_pos : (0 : ℝ) < (p : ℝ) ^ me.2 := pow_pos hp_pos _
    have hsub : ((me.1 - p ^ me.2 : ℕ) : ℝ) = (me.1 : ℝ) - (p : ℝ) ^ me.2 := by
      rw [Nat.cast_sub hle]; push_cast; rfl
    field_simp [hpe_pos.ne']
    rw [hsub]; ring
  have hrem_gt : HasValGt v rem (addVal v T_main) :=
    hasValGt_add v (hasValGt_add v hSF_main_rem hSF_peeled_gt)
      (hasValGt_sub v (hwitt_ab_gt U wpU hU0 hwpU0 hU_ge hwpU_ge)
        (hwitt_ab_gt rF wpU hrF0 hwpU0 hrF_ge hwpU_ge))
  obtain ⟨htot_ne, htot_le⟩ := addVal_add_sum_distinct_le v (shiftCoeff1Pairs p P) term hT_ne
    (fun me hme => (hterm_spec me hme).1)
    (fun me hme => by rw [(hterm_spec me hme).2, hT_val]; exact havoid_main me hme)
    (fun me₁ hme₁ me₂ hme₂ hne => by
      rw [(hterm_spec me₁ hme₁).2, (hterm_spec me₂ hme₂).2]
      exact havoid_pair me₁ hme₁ me₂ hme₂ hne)
    hrem_gt
  rw [← htotal_eq] at htot_ne htot_le
  have hval := hge1.resolve_left htot_ne
  rw [hT_val] at htot_le
  dsimp only [ΔQ] at htot_le
  simp only [Nat.cast_one, neg_mul, one_mul] at hval
  have hK1r : (1 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK1
  have hp2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hpk_ge1 : (1 : ℝ) ≤ ((p : ℝ) - 1) * (K₁ : ℝ) := by nlinarith
  have hgap_ge : ε' ≤ ((p : ℝ) - 1) * (K₁ : ℝ) * ε' := by nlinarith
  have hgap_eq : (-τ₁ - ((p : ℝ) * (K₁ : ℝ) - 1) * ε') - (-(τ₁ + ((K₁ : ℝ) - 3 / 4) * ε')) =
      (1 / 4) * ε' - ((p : ℝ) - 1) * (K₁ : ℝ) * ε' := by ring
  linarith

/-- **Pure-Polynomial Secondary Linearization Compatibility:**
If every `A i` (`i : Fin d₁`) has `W_1`-collapsed first coordinate at `σ₁`, then for ANY `c : Fin d₁ → ZMod p`
and ANY polynomial `R`, `linComb (w2SecondaryPoly ∘ A) c + R` is `W_1`-collapsed at `σ₁` **iff**
`w2SecondaryPoly (w2LinComb A (liftP ∘ c)) + R` is `W_1`-collapsed at `σ₁`! -/
theorem isCollapsedAt_w2SecondaryPoly_linComb_iff {d₁ : ℕ}
    (A : Fin d₁ → W2 (Polynomial L)) {σ₁ : ℝ}
    (hcolA : ∀ i : Fin d₁, IsCollapsedAt v p (A i).1 σ₁)
    (c : Fin d₁ → ZMod p) (R : Polynomial L) :
    IsCollapsedAt v p (linComb p (fun i => w2SecondaryPoly p (A i)) c + R) σ₁ ↔
      IsCollapsedAt v p (w2SecondaryPoly p (w2LinComb p A (fun i => liftP p (c i))) + R) σ₁ := by
  -- Helper: `w2LinComb` of `W2 (Polynomial L)` tuples `(r_i, H_i)` where each `r_i` vanishes at 0
  -- and is `W_1`-collapsed at `σ₁` has second coordinate = `linComb H c + collapsed(σ₁)`!
  have hcarry_finSum : ∀ {k : ℕ} (f : Fin k → W2 (Polynomial L)),
      (∀ i, (f i).1.coeff 0 = 0) →
      (∀ i, ∀ j : ℕ, HasValGe v ((f i).1.coeff j) (-(j : ℝ) * σ₁)) →
      IsCollapsedAt v p ((w2FinSum p f).2 - ∑ i : Fin k, (f i).2) σ₁ := by
    intro k
    induction k with
    | zero =>
      intro f _ _
      simp [w2FinSum, isCollapsedAt_zero]
    | succ k ih =>
      intro f h0 hge
      rw [w2FinSum, Fin.sum_univ_succ]
      dsimp only [w2Add]
      have hsplit : (f 0).2 + (w2FinSum p fun i => f i.succ).2 +
          wittS1 p (f 0).1 (w2FinSum p fun i => f i.succ).1 - ((f 0).2 + ∑ i : Fin k, (f i.succ).2) =
          ((w2FinSum p fun i => f i.succ).2 - ∑ i : Fin k, (f i.succ).2) +
          wittS1 p (f 0).1 (w2FinSum p fun i => f i.succ).1 := by ring
      rw [hsplit]
      apply isCollapsedAt_add v p (ih (fun i => f i.succ) (fun i => h0 i.succ) (fun i => hge i.succ))
      apply isCollapsedAt_wittS1_of_all_ge v p (hge 0)
      intro j
      rw [w2FinSum_fst, coeff_finset_sum]
      exact hasValGe_sum v _ _ _ fun i _ => hge i.succ j
  have hcarry_nsmul : ∀ (n : ℕ) (x : W2 (Polynomial L)),
      (∀ j : ℕ, HasValGe v (x.1.coeff j) (-(j : ℝ) * σ₁)) →
      IsCollapsedAt v p ((w2Nsmul p n x).2 - (n : Polynomial L) * x.2) σ₁ := by
    intro n x hge
    induction n with
    | zero => simp [w2Nsmul, isCollapsedAt_zero]
    | succ n ih =>
      rw [w2Nsmul]
      dsimp only [w2Add]
      have hsplit : (w2Nsmul p n x).2 + x.2 + wittS1 p (w2Nsmul p n x).1 x.1 -
          ((n + 1 : ℕ) : Polynomial L) * x.2 =
          ((w2Nsmul p n x).2 - (n : Polynomial L) * x.2) + wittS1 p (w2Nsmul p n x).1 x.1 := by
        push_cast; ring
      rw [hsplit]
      apply isCollapsedAt_add v p ih
      apply isCollapsedAt_wittS1_of_all_ge v p _ hge
      intro j
      have hfst : (w2Nsmul p n x).1 = (n : Polynomial L) * x.1 := by
        clear ih hsplit; induction n with
        | zero => simp [w2Nsmul]
        | succ m ihm => simp [w2Nsmul, w2Add, ihm, add_mul]
      rw [hfst, ← map_natCast Polynomial.C, Polynomial.coeff_C_mul]
      simpa using hasValGe_mul v (hasValGe_natCast v p n) (hge j)
  -- Compare `w2ReduceFst (Δ(w2LinComb))` and `w2LinComb (fun i => w2ReduceFst (Δ(A i)))`!
  let c_vec : Fin d₁ → ZMod (p ^ 2) := fun i => liftP p (c i)
  let cA : Fin d₁ → W2 (Polynomial L) := fun i => (Polynomial.C ((A i).1.eval 0), Polynomial.C ((A i).2.eval 0))
  let ΔA : Fin d₁ → W2 (Polynomial L) := fun i => w2Sub p (A i) (cA i)
  let redA : Fin d₁ → W2 (Polynomial L) := fun i => w2ReduceFst p (ΔA i)
  let Wc := w2LinComb p A c_vec
  let cWc : W2 (Polynomial L) := (Polynomial.C (Wc.1.eval 0), Polynomial.C (Wc.2.eval 0))
  let ΔWc := w2Sub p Wc cWc
  have hcWc_eq : cWc = w2LinComb p cA c_vec := by
    have hm1 := w2LinComb_map p (Polynomial.evalRingHom (0 : L)) A c_vec
    have hm2 := w2LinComb_map p (Polynomial.C : L →+* Polynomial L) (fun i => w2Eval (A i) 0) c_vec
    simpa [w2Map, w2Eval, cWc, Wc, cA] using (congrArg (w2Map Polynomial.C) hm1).trans hm2
  have hΔWc_eq : ΔWc = w2LinComb p ΔA c_vec := by
    dsimp only [ΔWc, ΔA, Wc]; rw [hcWc_eq]; unfold w2LinComb
    rw [← w2FinSum_sub]
    exact w2FinSum_congr p fun i => (w2Zsmul_w2Sub p (c_vec i) (A i) (cA i)).symm
  -- Both `w2ReduceFst ΔWc` and `w2LinComb redA c_vec` are `W2Eq` to `ΔWc` AND share the SAME fst!
  have hW2Eq : W2Eq p (w2ReduceFst p ΔWc) (w2LinComb p redA c_vec) := by
    have h1 : W2Eq p ΔWc (w2ReduceFst p ΔWc) := w2ReduceFst_sub_mem_wp_poly p ΔWc
    have h2 : W2Eq p ΔWc (w2LinComb p redA c_vec) := by
      rw [hΔWc_eq]; unfold w2LinComb
      exact w2Eq_finSum p fun i => w2Eq_zsmul p (c_vec i) (w2ReduceFst_sub_mem_wp_poly p (ΔA i))
    exact w2Eq_trans p (w2Eq_symm p h1) h2
  have hfst_eq : (w2ReduceFst p ΔWc).1 = (w2LinComb p redA c_vec).1 := by
    dsimp only [w2ReduceFst]
    rw [hΔWc_eq, w2LinComb_fst, w2LinComb_fst, asReduce_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hzc : (zcast p (modP p (c_vec i)) : Polynomial L) = Polynomial.C (zcast p (c i) : L) := by
      dsimp only [c_vec]; rw [modP_liftP]
      rw [← ZMod.natCast_zmod_val (c i), zcast_natCast, zcast_natCast, map_natCast]
    rw [hzc, asReduce_zcast_smul]; rfl
  -- Hence `((w2ReduceFst ΔWc).2 + R)` collapsed ↔ `((w2LinComb redA c_vec).2 + R)` collapsed!
  have hiff1 : IsCollapsedAt v p ((w2ReduceFst p ΔWc).2 + R) σ₁ ↔
      IsCollapsedAt v p ((w2LinComb p redA c_vec).2 + R) σ₁ := by
    apply isCollapsedAt_of_w2Eq_poly_same_fst v p (rF := (w2ReduceFst p ΔWc).1)
    have haddR := w2Eq_add p hW2Eq (w2Eq_refl p (w2V R))
    rw [w2Add_V, w2Add_V] at haddR
    have hp2 : ((w2ReduceFst p ΔWc).1, (w2LinComb p redA c_vec).2 + R) =
        ((w2LinComb p redA c_vec).1, (w2LinComb p redA c_vec).2 + R) := by rw [hfst_eq]
    rw [hp2]; exact haddR
  -- Now show `(w2LinComb redA c_vec).2 - linComb (w2SecondaryPoly ∘ A) c` is `W_1`-collapsed at `σ₁`!
  have hred_all (i : Fin d₁) : (redA i).1.coeff 0 = 0 ∧
      ∀ j : ℕ, HasValGe v ((redA i).1.coeff j) (-(j : ℝ) * σ₁) := by
    have hΔ1 : (ΔA i).1 = (A i).1 - Polynomial.C ((A i).1.eval 0) := by
      dsimp only [ΔA, cA]; rw [w2Sub_eq_delta]
    have hΔ0 : (ΔA i).1.coeff 0 = 0 := by
      rw [hΔ1, Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_zero_eq_eval_zero, sub_self]
    have hΔcol : IsCollapsedAt v p (ΔA i).1 σ₁ := by
      rw [hΔ1]; intro j hj1 hnd
      have hj0 : j ≠ 0 := by omega
      rw [asReduce_sub, Polynomial.coeff_sub,
        show asReduce p (Polynomial.C ((A i).1.eval 0)) = Polynomial.C ((A i).1.eval 0) by
          rw [← Polynomial.monomial_zero_left, asReduce_monomial, splitP_zero, frobInv_zero],
        Polynomial.coeff_C, ite_eq_right_iff.mpr fun h => absurd h hj0, sub_zero]
      exact hcolA i j hj1 hnd
    exact ⟨by dsimp [redA, w2ReduceFst]; rw [asReduce_coeff_zero, hΔ0],
      asReduce_all_ge_of_collapsed v p hΔ0 hΔcol⟩
  have hdiff_col : IsCollapsedAt v p
      ((w2LinComb p redA c_vec).2 - linComb p (fun i => w2SecondaryPoly p (A i)) c) σ₁ := by
    have h1 := hcarry_finSum (fun i => w2Zsmul p (c_vec i) (redA i))
      (fun i => by
        rw [w2Zsmul_fst]
        have hzc : (zcast p (modP p (c_vec i)) : Polynomial L) = Polynomial.C (zcast p (c i) : L) := by
          dsimp only [c_vec]; rw [modP_liftP]
          rw [← ZMod.natCast_zmod_val (c i), zcast_natCast, zcast_natCast, map_natCast]
        rw [hzc, Polynomial.coeff_C_mul, (hred_all i).1, mul_zero])
      (fun i j => by
        rw [w2Zsmul_fst]
        have hzc : (zcast p (modP p (c_vec i)) : Polynomial L) = Polynomial.C (zcast p (c i) : L) := by
          dsimp only [c_vec]; rw [modP_liftP]
          rw [← ZMod.natCast_zmod_val (c i), zcast_natCast, zcast_natCast, map_natCast]
        rw [hzc, Polynomial.coeff_C_mul]
        simpa using hasValGe_mul v (hasValGe_zcast v p (c i)) ((hred_all i).2 j))
    have h2 : IsCollapsedAt v p
        (∑ i : Fin d₁, ((w2Zsmul p (c_vec i) (redA i)).2 - Polynomial.C (zcast p (c i) : L) * (redA i).2)) σ₁ := by
      -- Sum of collapsed terms is collapsed!
      have hsum_col : ∀ {s : Finset (Fin d₁)} {g : Fin d₁ → Polynomial L},
          (∀ i ∈ s, IsCollapsedAt v p (g i) σ₁) → IsCollapsedAt v p (∑ i ∈ s, g i) σ₁ := by
        intro s g hg
        induction s using Finset.induction_on with
        | empty => simpa using isCollapsedAt_zero v p σ₁
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact isCollapsedAt_add v p (hg a (Finset.mem_insert_self a s))
            (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
      apply hsum_col; intro i _
      have hval_eq : (c_vec i).val = (c i).val := by
        dsimp only [c_vec, liftP]
        have hlt : (c i).val < p ^ 2 := lt_of_lt_of_le (c i).val_lt (by
          have := (Fact.out : p.Prime).two_le; nlinarith)
        exact ZMod.val_natCast_of_lt hlt
      have hC_eq : Polynomial.C (zcast p (c i) : L) = ((c_vec i).val : Polynomial L) := by
        rw [hval_eq, ← map_natCast Polynomial.C, ← zcast_natCast p (c i).val, ZMod.natCast_zmod_val]
      rw [hC_eq]
      exact hcarry_nsmul (c_vec i).val (redA i) (hred_all i).2
    have hsplit : (w2LinComb p redA c_vec).2 - linComb p (fun i => w2SecondaryPoly p (A i)) c =
        ((w2FinSum p fun i => w2Zsmul p (c_vec i) (redA i)).2 - ∑ i : Fin d₁, (w2Zsmul p (c_vec i) (redA i)).2) +
        ∑ i : Fin d₁, ((w2Zsmul p (c_vec i) (redA i)).2 - Polynomial.C (zcast p (c i) : L) * (redA i).2) := by
      rw [Finset.sum_sub_distrib]
      unfold w2LinComb linComb
      dsimp only [w2SecondaryPoly, redA, ΔA, cA]
      ring
    rw [hsplit]
    exact isCollapsedAt_add v p h1 h2
  -- Combine `hiff1` and `hdiff_col`!
  change IsCollapsedAt v p (linComb p (fun i => w2SecondaryPoly p (A i)) c + R) σ₁ ↔
    IsCollapsedAt v p ((w2ReduceFst p ΔWc).2 + R) σ₁
  rw [hiff1]
  constructor
  · intro h
    have hadd : (w2LinComb p redA c_vec).2 + R =
        (linComb p (fun i => w2SecondaryPoly p (A i)) c + R) +
        ((w2LinComb p redA c_vec).2 - linComb p (fun i => w2SecondaryPoly p (A i)) c) := by ring
    rw [hadd]; exact isCollapsedAt_add v p h hdiff_col
  · intro h
    have hsub : linComb p (fun i => w2SecondaryPoly p (A i)) c + R =
        ((w2LinComb p redA c_vec).2 + R) +
        Polynomial.C (zcast p (-1 : ZMod p) : L) *
          ((w2LinComb p redA c_vec).2 - linComb p (fun i => w2SecondaryPoly p (A i)) c) := by
      rw [zcast_neg, zcast_one, map_neg, map_one]; ring
    rw [hsub]
    exact isCollapsedAt_add v p h (isCollapsedAt_zcast_smul v p (-1) hdiff_col)

end W2Demotion

/-! ### Section 5: Unified Non-Resonant `(d, b)` `W_2`-Surjectivity by Induction on Length `2d + b` -/

section W2MultiRowSurjective

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]

/-- Associativity of nested `w2LinComb` over any char-`p` commutative ring `R`. -/
lemma w2LinComb_comp_sum {R : Type*} [CommRing R] [CharP R p] {m k : ℕ}
    (W : Fin m → W2 R) (b : Fin k → (Fin m → ZMod (p ^ 2))) (c : Fin k → ZMod (p ^ 2)) :
    w2LinComb p (fun i => w2LinComb p W (b i)) c =
      w2LinComb p W (∑ i : Fin k, c i • b i) := by
  unfold w2LinComb
  have h1 : (fun i : Fin k => w2Zsmul p (c i) (w2FinSum p fun r => w2Zsmul p (b i r) (W r))) =
      fun i => w2FinSum p fun r => w2Zsmul p (c i) (w2Zsmul p (b i r) (W r)) :=
    funext fun i => (w2FinSum_zsmul p (c i) _).symm
  rw [h1, w2FinSum_comm]
  apply w2FinSum_congr
  intro r
  have hscalar : ∀ {n : ℕ} (α β : Fin n → ZMod (p ^ 2)) (x : W2 R),
      w2FinSum p (fun i => w2Zsmul p (α i) (w2Zsmul p (β i) x)) =
        w2Zsmul p (∑ i : Fin n, α i * β i) x := by
    intro n
    induction n with
    | zero => intro _ _ x; simp [w2FinSum, w2Zsmul_zero]
    | succ n ih =>
      intro α β x
      rw [w2FinSum, Fin.sum_univ_succ, w2Zsmul_add, w2Zsmul_mul, ih]
  rw [hscalar]
  congr 1
  simp [Finset.sum_apply]

/-- Lifting any spanning `𝔽_p`-split `(a₁, a₂)` of `𝔽_p^d` via `liftP` spans `(ZMod (p^2))^d`! -/
lemma zmod_psq_span_from_fp_split {d d₁ d₂ : ℕ}
    (a₁ : Fin d₁ → (Fin d → ZMod p)) (a₂ : Fin d₂ → (Fin d → ZMod p))
    (hspan : ∀ u : Fin d → ZMod p, ∃ (α : Fin d₁ → ZMod p) (β : Fin d₂ → ZMod p),
      u = ∑ i : Fin d₁, α i • a₁ i + ∑ j : Fin d₂, β j • a₂ j)
    (x : Fin d → ZMod (p ^ 2)) :
    ∃ (c₁ : Fin d₁ → ZMod (p ^ 2)) (c₂ : Fin d₂ → ZMod (p ^ 2)),
      x = ∑ i : Fin d₁, c₁ i • (fun k => liftP p (a₁ i k)) +
          ∑ j : Fin d₂, c₂ j • (fun k => liftP p (a₂ j k)) := by
  classical
  let e₁ : Fin d₁ → (Fin d → ZMod (p ^ 2)) := fun i k => liftP p (a₁ i k)
  let e₂ : Fin d₂ → (Fin d → ZMod (p ^ 2)) := fun j k => liftP p (a₂ j k)
  let π : (Fin d → ZMod (p ^ 2)) → (Fin d → ZMod p) := fun z k => modP p (z k)
  obtain ⟨α, β, hπx⟩ := hspan (π x)
  let x₁ := ∑ i : Fin d₁, liftP p (α i) • e₁ i + ∑ j : Fin d₂, liftP p (β j) • e₂ j
  have hdiff_mod : ∀ k : Fin d, modP p ((x - x₁) k) = 0 := by
    intro k
    have hk := congrFun hπx k
    change modP p (x k - x₁ k) = 0
    rw [map_sub]
    apply sub_eq_zero.mpr
    dsimp only [π, x₁, e₁, e₂] at hk ⊢
    rw [Pi.add_apply, map_add, Finset.sum_apply, Finset.sum_apply, map_sum, map_sum]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
    rw [hk]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by rw [map_mul, modP_liftP, modP_liftP]
    · refine Finset.sum_congr rfl fun j _ => by rw [map_mul, modP_liftP, modP_liftP]
  choose y hy using fun k => (modP_eq_zero_iff p ((x - x₁) k)).mp (hdiff_mod k)
  obtain ⟨α', β', hy_eq⟩ := hspan y
  let x₂ := ∑ i : Fin d₁, ((p : ZMod (p ^ 2)) * liftP p (α' i)) • e₁ i +
    ∑ j : Fin d₂, ((p : ZMod (p ^ 2)) * liftP p (β' j)) • e₂ j
  have hx₂_eq : x - x₁ = x₂ := by
    ext k; rw [hy k]
    have h1 : (p : ZMod (p ^ 2)) * liftP p (y k) =
        (p : ZMod (p ^ 2)) * (∑ i : Fin d₁, liftP p (α' i) * e₁ i k +
          ∑ j : Fin d₂, liftP p (β' j) * e₂ j k) := by
      apply p_mul_eq_p_mul_of_modP_eq
      rw [modP_liftP, map_add, map_sum, map_sum]
      have hyk := congrFun hy_eq k
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hyk
      rw [hyk]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by rw [map_mul, modP_liftP, modP_liftP]
      · refine Finset.sum_congr rfl fun j _ => by rw [map_mul, modP_liftP, modP_liftP]
    rw [h1]; dsimp only [x₂]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.mul_sum, mul_assoc]
  refine ⟨fun i => liftP p (α i) + (p : ZMod (p ^ 2)) * liftP p (α' i),
    fun j => liftP p (β j) + (p : ZMod (p ^ 2)) * liftP p (β' j), ?_⟩
  have hx_eq : x = x₁ + x₂ := by
    have := congrArg (· + x₁) hx₂_eq; simpa [add_comm] using this
  rw [hx_eq]; dsimp only [x₁, x₂]
  simp only [add_smul, Finset.sum_add_distrib]
  abel

omit [PerfectRing L p] in
/-- Helper: given `ASEq p x.1 y.1`, `w2Sub p y x` is `W2Eq` to some pure `w2V β`! -/
lemma exists_w2V_eq_of_asEq_fst {x y : W2 L} (h : ASEq p x.1 y.1) :
    ∃ β : L, W2Eq p (w2Sub p y x) (w2V β) := by
  have hsub : InWP p (y.1 - x.1) := asEq_symm p h
  obtain ⟨u, hu⟩ := hsub
  refine ⟨(w2Sub p y x).2 + wittS1 p u (wp p u), ?_⟩
  rw [W2Eq]
  refine ⟨(u, 0), ?_⟩
  rw [w2Wp_eq, wp_zero, zero_sub, w2Sub_V]
  apply Prod.ext
  · dsimp only; rw [w2Sub_eq_delta]; exact hu
  · dsimp only; ring

/-- Reusable Block-1 exact-valuation solver (extracted from `CoupledArtinSchreier.lean`):
solves a homogeneous block `g₁ : Fin k → Polynomial L` of critical invariants `(τ₁, K₁)` at
some `z₁ ≠ 0` with `τ₁ - ε ≤ addVal v z₁ < τ₁`! -/
private theorem solve_hom_block1
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {k D K₁ : ℕ} {τ₁ ε η₀ : ℝ}
    (g₁ : Fin k → Polynomial L) (β₁ : Fin k → L)
    (hg₁_0 : ∀ i : Fin k, (g₁ i).eval 0 = 0)
    (hdeg : ∀ i : Fin k, (g₁ i).natDegree ≤ D)
    (hK₁_ge1 : 1 ≤ K₁) (hK₁_nd : ¬ p ∣ K₁)
    (hcol : ∀ i : Fin k, IsCollapsedAt v p (g₁ i) τ₁)
    (hhigh : ∀ i : Fin k, ∀ j : ℕ, K₁ < j → ¬ p ∣ j →
      HasValGe v ((asReduce p (g₁ i)).coeff j) (-(j : ℝ) * τ₁ + η₀))
    (ha_hom : ∀ c : Fin k → ZMod p, c ≠ 0 →
      (∑ i : Fin k, zcast p (c i) * (asReduce p (g₁ i)).coeff K₁) ≠ 0 ∧
      addVal v (∑ i : Fin k, zcast p (c i) * (asReduce p (g₁ i)).coeff K₁) = -(K₁ : ℝ) * τ₁)
    {z_base : L} (hz_base_ne : z_base ≠ 0) (hz_base_hi : addVal v z_base < τ₁)
    (hε_eq : ε = τ₁ - addVal v z_base) (hε_η : (D : ℝ) * ε < η₀ / 2) :
    ∃ z₁ : L, z₁ ≠ 0 ∧ τ₁ - ε ≤ addVal v z₁ ∧ addVal v z₁ < τ₁ ∧
      ∀ i : Fin k, ASEq p ((g₁ i).eval z₁) (β₁ i) := by
  classical
  have hε_pos : 0 < ε := by rw [hε_eq]; exact sub_pos.mpr hz_base_hi
  let a_top : Fin k → L := fun i => (asReduce p (g₁ i)).coeff K₁
  by_cases hK1_eq : K₁ = 1
  · -- Subcase K₁ = 1: solve linear `a_top i * Z₀ == β₁ i` on `addVal > τ₁ - ε/2`,
    -- then add kernel element `w` with exact `addVal v w = τ₁ - ε/2` (or keep `Z₀`)!
    have hind_top : ∀ c : Fin k → ZMod p, c ≠ 0 →
        ¬ HasValGe v (∑ i : Fin k, zcast p (c i) * a_top i) (-(τ₁ - ε / 2)) := by
      intro c hc hge
      obtain ⟨hne_c, hval_c⟩ := ha_hom c hc
      have hval := hge.resolve_left hne_c
      rw [hval_c, hK1_eq] at hval; simp at hval; linarith
    obtain ⟨Z₀, hZ₀_gt, hZ₀_eq⟩ :=
      linear_open_ball_surjective v p hNontriv a_top (τ₁ - ε / 2) hind_top β₁
    have hha_hom1 : ∀ c : Fin k → ZMod p, c ≠ 0 →
        (∑ i : Fin k, zcast p (c i) * a_top i) ≠ 0 ∧
        addVal v (∑ i : Fin k, zcast p (c i) * a_top i) = -τ₁ := by
      intro c hc; obtain ⟨h1, h2⟩ := ha_hom c hc
      dsimp only [a_top]; rw [hK1_eq] at h1 h2 ⊢; exact ⟨h1, by simpa using h2⟩
    have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k :=
      pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) k
    obtain ⟨u_ker, hu_ne, hu_lo, hu_hi⟩ :=
      exists_addVal_between v p hNontriv
        (show τ₁ - ε / (2 * (p : ℝ) ^ k) < τ₁ by
          have : 0 < ε / (2 * (p : ℝ) ^ k) := div_pos hε_pos (by linarith)
          linarith)
    obtain ⟨w, hw_ne, hw_val, hw_ann⟩ :=
      kernel_perturbation_exact_val v p a_top τ₁ hha_hom1 hu_ne hu_hi
    have hw_lo : τ₁ - ε / 2 < addVal v w := by
      have h1 : (p : ℝ) ^ k * (τ₁ - addVal v u_ker) < ε / 2 := by
        have hlt : τ₁ - addVal v u_ker < ε / (2 * (p : ℝ) ^ k) := by linarith
        have hmul := (lt_div_iff₀ (show (0 : ℝ) < 2 * (p : ℝ) ^ k by linarith)).mp hlt
        linarith
      linarith
    have hw_hi : addVal v w < τ₁ := by
      have hpos : 0 < (p : ℝ) ^ k * (τ₁ - addVal v u_ker) := mul_pos hpk_pos (sub_pos.mpr hu_hi)
      linarith
    -- Pick `z₁ = w + Z₀` or `z₁ = Z₀` so `τ₁ - ε ≤ addVal v z₁ < τ₁`!
    have hex_z1 : ∃ z₁ : L, z₁ ≠ 0 ∧ τ₁ - ε ≤ addVal v z₁ ∧ addVal v z₁ < τ₁ ∧
        ∀ i : Fin k, ASEq p (a_top i * z₁) (β₁ i) := by
      by_cases hZ0_ok : Z₀ ≠ 0 ∧ addVal v Z₀ < τ₁
      · refine ⟨Z₀, hZ0_ok.1, ?_, hZ0_ok.2, hZ₀_eq⟩
        have := hZ₀_gt.resolve_left hZ0_ok.1; linarith
      · have hZ0_gt_w : HasValGt v Z₀ (addVal v w) := by
          by_cases hZ0_ne : Z₀ = 0
          · exact Or.inl hZ0_ne
          · right
            have hge : τ₁ ≤ addVal v Z₀ := by
              by_contra! hlt; exact hZ0_ok ⟨hZ0_ne, hlt⟩
            linarith
        obtain ⟨hz1_ne, hz1_val⟩ := addVal_add_eq_of_hasValGt v hw_ne hZ0_gt_w
        refine ⟨w + Z₀, hz1_ne, by linarith, by linarith, fun i => ?_⟩
        rw [mul_add]
        have hw_as : ASEq p (a_top i * w) 0 := by simpa [ASEq] using hw_ann i
        simpa using asEq_add p hw_as (hZ₀_eq i)
    obtain ⟨z₁, hz₁_ne, hz₁_lo, hz₁_hi, hz₁_lin⟩ := hex_z1
    refine ⟨z₁, hz₁_ne, hz₁_lo, hz₁_hi, fun i => ?_⟩
    apply asEq_trans p (asReduce_eval_asEq p (g₁ i) z₁)
    set ri := asReduce p (g₁ i)
    have hri0 : ri.coeff 0 = 0 := by
      dsimp only [ri]; rw [asReduce_coeff_zero, Polynomial.coeff_zero_eq_eval_zero, hg₁_0 i]
    have hlin_part : ASEq p (ri.eval z₁) (a_top i * z₁) := by
      have hdiff : ri.eval z₁ - a_top i * z₁ =
          ∑ e ∈ ri.support.filter (fun e => 2 ≤ e), ri.coeff e * z₁ ^ e := by
        rw [Polynomial.eval_eq_sum]; unfold Polynomial.sum
        have hsplit : ri.support = (ri.support.filter (fun e => e < 2)) ∪
            (ri.support.filter (fun e => 2 ≤ e)) := by
          ext e; simp only [Finset.mem_union, Finset.mem_filter]; constructor
          · intro he; by_cases h2 : e < 2 <;> [exact Or.inl ⟨he, h2⟩; exact Or.inr ⟨he, by omega⟩]
          · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
        have hdisj : Disjoint (ri.support.filter (fun e => e < 2)) (ri.support.filter (fun e => 2 ≤ e)) := by
          rw [Finset.disjoint_filter]; intro n _ h1 h2; omega
        conv_lhs => rw [hsplit, Finset.sum_union hdisj]
        have hsmall : ∑ e ∈ ri.support.filter (fun e => e < 2), ri.coeff e * z₁ ^ e =
            ri.coeff 0 + ri.coeff 1 * z₁ := by
          have hsub : ri.support.filter (fun e => e < 2) ⊆ {0, 1} := by
            intro n hn; have := (Finset.mem_filter.mp hn).2; simp; omega
          rw [Finset.sum_subset hsub]
          · simp
          · intro n _ hnot
            have hc : ri.coeff n = 0 := by
              by_contra hne; apply hnot
              refine Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hne, ?_⟩
              simp at *; omega
            simp [hc]
        rw [hsmall, hri0, zero_add]
        have ha1 : ri.coeff 1 = a_top i := by dsimp only [a_top, ri]; rw [← hK1_eq]
        rw [ha1]; ring
      rw [ASEq, hdiff]; apply hHensel; rw [val_lt_one_iff_hasValGt_zero]
      apply hasValGt_sum; intro e he
      have he_mem := (Finset.mem_filter.mp he).1
      have he2 : 2 ≤ e := (Finset.mem_filter.mp he).2
      by_cases hd : p ∣ e
      · rw [asReduce_coeff_dvd p (g₁ i) (by omega) hd, zero_mul]; exact hasValGt_zero v _
      · have hge := hhigh i e (by omega) hd
        have hpow := hasValGe_pow v (Or.inr hz₁_lo : HasValGe v z₁ (τ₁ - ε)) e
        apply hasValGe_imp_hasValGt v _ (hasValGe_mul v hge hpow)
        have heD : e ≤ D := (Polynomial.le_natDegree_of_mem_supp e he_mem).trans
          ((asReduce_natDegree_le p _).trans (hdeg i))
        have heDr : (e : ℝ) ≤ (D : ℝ) := by exact_mod_cast heD
        nlinarith
    exact asEq_trans p hlin_part (hz₁_lin i)
  · -- Subcase K₁ ≥ 2: linearize around `z_base` on `σ_lin = τ₁ + (K₁ - 3/2) ε`!
    have hK1_ge2 : 2 ≤ K₁ := by omega
    let σ_lin : ℝ := τ₁ + ((K₁ : ℝ) - 3 / 2) * ε
    let a_lin : Fin k → L := fun i => (K₁ : L) * a_top i * z_base ^ (K₁ - 1)
    have hK₁L_ne : (K₁ : L) ≠ 0 := by
      intro hz; rw [← zcast_natCast p K₁] at hz
      have h0 : (K₁ : ZMod p) = 0 := (ZMod.castHom (dvd_refl p) L).injective (by simpa [zcast] using hz)
      exact hK₁_nd ((ZMod.natCast_eq_zero_iff K₁ p).mp h0)
    have hind_lin : ∀ c : Fin k → ZMod p, c ≠ 0 →
        ¬ HasValGe v (∑ i : Fin k, zcast p (c i) * a_lin i) (-σ_lin) := by
      intro c hc hge
      have hfac : ∑ i : Fin k, zcast p (c i) * a_lin i =
          (K₁ : L) * (∑ i : Fin k, zcast p (c i) * a_top i) * z_base ^ (K₁ - 1) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by dsimp only [a_lin]; ring
      rw [hfac] at hge
      obtain ⟨hne_c, hval_c⟩ := ha_hom c hc
      have hprod_ne := mul_ne_zero (mul_ne_zero hK₁L_ne hne_c) (pow_ne_zero (K₁ - 1) hz_base_ne)
      have hval := hge.resolve_left hprod_ne
      rw [addVal_mul v (mul_ne_zero hK₁L_ne hne_c) (pow_ne_zero _ hz_base_ne),
        addVal_mul v hK₁L_ne hne_c, addVal_natCast_of_not_dvd v p hK₁_nd, hval_c,
        addVal_pow v hz_base_ne (K₁ - 1), Nat.cast_sub hK₁_ge1] at hval
      dsimp only [σ_lin] at hval; push_cast at hval
      rw [show addVal v z_base = τ₁ - ε by linarith] at hval; nlinarith
    let adj : Fin k → L := fun i => β₁ i - (g₁ i).eval z_base
    obtain ⟨δ₁, hδ₁_gt, hδ₁_eq⟩ :=
      linear_open_ball_surjective v p hNontriv a_lin σ_lin hind_lin adj
    have hσ_gt_zb : addVal v z_base < σ_lin := by
      have hK2r : (2 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK1_ge2
      dsimp only [σ_lin]; nlinarith
    obtain ⟨hz₁_ne, hz₁_val⟩ :=
      addVal_add_eq_of_hasValGt v hz_base_ne (hasValGt_mono v hσ_gt_zb.le hδ₁_gt)
    refine ⟨z_base + δ₁, hz₁_ne, by rw [hz₁_val]; linarith, by rw [hz₁_val]; exact hz_base_hi, fun i => ?_⟩
    have hD_nn : (0 : ℝ) ≤ (D : ℝ) * ε := mul_nonneg (Nat.cast_nonneg D) hε_pos.le
    have hlin := eval_shift_linearize_asEq v p hHensel (hdeg i) hK1_ge2 hε_pos
      (by linarith) (hcol i) (hhigh i) hz_base_ne (by linarith) hδ₁_gt
    apply asEq_trans p hlin
    have h2 := asEq_add p (asEq_refl p ((g₁ i).eval z_base)) (hδ₁_eq i)
    simpa [adj, a_lin, a_top] using h2

omit [Fact p.Prime] [PerfectRing L p] in
private lemma w2Eval_w2LinComb {m : ℕ} (W : Fin m → W2 (Polynomial L))
    (c : Fin m → ZMod (p ^ 2)) (z : L) :
    w2Eval (w2LinComb p W c) z = w2LinComb p (fun r => w2Eval (W r) z) c :=
  w2LinComb_map p (Polynomial.evalRingHom z) W c

omit [PerfectRing L p] in
private lemma reconstruct_w2_from_fp_split {d d₁ d₂ : ℕ}
    (a₁ : Fin d₁ → Fin d → ZMod p) (a₂ : Fin d₂ → Fin d → ZMod p)
    (hspan_A : ∀ x : Fin d → ZMod p, ∃ c₁ : Fin d₁ → ZMod p, ∃ c₂ : Fin d₂ → ZMod p,
      x = ∑ i, c₁ i • a₁ i + ∑ j, c₂ j • a₂ j)
    (W' : Fin d → W2 (Polynomial L)) (ξ : Fin d → W2 L) (z : L)
    (h1 : ∀ i : Fin d₁, W2Eq p (w2Eval (w2LinComb p W' (fun k => liftP p (a₁ i k))) z)
      (w2LinComb p ξ (fun k => liftP p (a₁ i k))))
    (h2 : ∀ j : Fin d₂, W2Eq p (w2Eval (w2LinComb p W' (fun k => liftP p (a₂ j k))) z)
      (w2LinComb p ξ (fun k => liftP p (a₂ j k)))) :
    ∀ k : Fin d, W2Eq p (w2Eval (W' k) z) (ξ k) := by
  intro k
  let ek : Fin d → ZMod (p ^ 2) := fun r => if r = k then 1 else 0
  obtain ⟨c₁, c₂, hek⟩ := zmod_psq_span_from_fp_split p a₁ a₂ hspan_A ek
  have hlin_eval (Y : Fin d → W2 L) : w2LinComb p Y ek = Y k := by
    unfold w2LinComb
    have hfn : (fun r : Fin d => w2Zsmul p (ek r) (Y r)) = fun r => if r = k then Y k else (0, 0) :=
      funext fun r => by
        dsimp only [ek]; by_cases hr : r = k
        · subst hr; simp [w2Zsmul_one]
        · simp [hr, w2Zsmul_zero]
    rw [hfn, w2FinSum_single]
  rw [← hlin_eval (fun r => w2Eval (W' r) z), ← hlin_eval ξ, hek,
    w2LinComb_add, w2LinComb_add, ← w2LinComb_comp_sum, ← w2LinComb_comp_sum,
    ← w2LinComb_comp_sum, ← w2LinComb_comp_sum]
  apply w2Eq_add
  · apply w2Eq_finSum; intro i; apply w2Eq_zsmul
    dsimp only; rw [← w2Eval_w2LinComb p W' _ z]; exact h1 i
  · apply w2Eq_finSum; intro j; apply w2Eq_zsmul
    dsimp only; rw [← w2Eval_w2LinComb p W' _ z]; exact h2 j

omit [PerfectRing L p] in
private lemma reconstruct_as_from_split {b b₁ b₂ : ℕ}
    (v₁ : Fin b₁ → Fin b → ZMod p) (v₂ : Fin b₂ → Fin b → ZMod p)
    (hspan_B : ∀ x : Fin b → ZMod p, ∃ c₁ : Fin b₁ → ZMod p, ∃ c₂ : Fin b₂ → ZMod p,
      x = ∑ i, c₁ i • v₁ i + ∑ j, c₂ j • v₂ j)
    (H : Fin b → Polynomial L) (γ : Fin b → L) (z : L)
    (h1 : ∀ j : Fin b₁, ASEq p ((linComb p H (v₁ j)).eval z) (∑ s : Fin b, zcast p (v₁ j s) * γ s))
    (h2 : ∀ l : Fin b₂, ASEq p ((linComb p H (v₂ l)).eval z) (∑ s : Fin b, zcast p (v₂ l s) * γ s)) :
    ∀ r : Fin b, ASEq p ((H r).eval z) (γ r) := by
  intro r
  let er : Fin b → ZMod p := fun s => if s = r then 1 else 0
  obtain ⟨lam₁, lam₂, her⟩ := hspan_B er
  have heval_er : (linComb p H er).eval z = (H r).eval z := by
    rw [linComb_eval]
    have hf : ∀ s : Fin b, zcast p (er s) * (H s).eval z = if s = r then (H r).eval z else 0 := by
      intro s; dsimp [er]; split_ifs with h <;> [subst h; skip] <;> simp
    simp_rw [hf]; simp
  have hγ_er : ∑ s : Fin b, zcast p (er s) * γ s = γ r := by
    have hf : ∀ s : Fin b, zcast p (er s) * γ s = if s = r then γ r else 0 := by
      intro s; dsimp [er]; split_ifs with h <;> [subst h; skip] <;> simp
    simp_rw [hf]; simp
  rw [← heval_er, ← hγ_er, her, linComb_add, Polynomial.eval_add]
  have hlin1 : (linComb p H (∑ j : Fin b₁, lam₁ j • v₁ j)).eval z =
      ∑ j : Fin b₁, zcast p (lam₁ j) * (linComb p H (v₁ j)).eval z := by
    rw [linComb_eval]; simp_rw [linComb_eval, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_apply, zcast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul, zcast_mul, mul_assoc]
  have hlin2 : (linComb p H (∑ l : Fin b₂, lam₂ l • v₂ l)).eval z =
      ∑ l : Fin b₂, zcast p (lam₂ l) * (linComb p H (v₂ l)).eval z := by
    rw [linComb_eval]; simp_rw [linComb_eval, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_apply, zcast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => by rw [Pi.smul_apply, smul_eq_mul, zcast_mul, mul_assoc]
  have hγ_split : ∑ s : Fin b, zcast p ((∑ j : Fin b₁, lam₁ j • v₁ j + ∑ l : Fin b₂, lam₂ l • v₂ l) s) * γ s =
      (∑ j : Fin b₁, zcast p (lam₁ j) * ∑ s : Fin b, zcast p (v₁ j s) * γ s) +
      (∑ l : Fin b₂, zcast p (lam₂ l) * ∑ s : Fin b, zcast p (v₂ l s) * γ s) := by
    simp only [Pi.add_apply, zcast_add, add_mul, Finset.sum_add_distrib]
    congr 1
    · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_apply, zcast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul, zcast_mul, mul_assoc]
    · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_apply, zcast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => by rw [Pi.smul_apply, smul_eq_mul, zcast_mul, mul_assoc]
  rw [hlin1, hlin2, hγ_split]
  exact asEq_add p
    (asEq_sum p Finset.univ _ _ fun j _ => asEq_zcast_mul p (lam₁ j) (h1 j))
    (asEq_sum p Finset.univ _ _ fun l _ => asEq_zcast_mul p (lam₂ l) (h2 l))

omit [PerfectRing L p] in
private lemma linComb_comp_sum {m k : ℕ} (F : Fin m → Polynomial L)
    (A : Fin k → Fin m → ZMod p) (c : Fin k → ZMod p) :
    linComb p (fun i => linComb p F (A i)) c = linComb p F (∑ i : Fin k, c i • A i) := by
  unfold linComb; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_apply, zcast_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => by
    rw [Pi.smul_apply, smul_eq_mul, zcast_mul, map_mul, mul_assoc]

omit [Fact p.Prime] [PerfectRing L p] in
private lemma w2Shift_w2LinComb {m : ℕ} (W : Fin m → W2 (Polynomial L))
    (c : Fin m → ZMod (p ^ 2)) (z₁ : L) :
    w2Shift (w2LinComb p W c) z₁ = w2LinComb p (fun i => w2Shift (W i) z₁) c := by
  let φ : Polynomial L →+* Polynomial L := Polynomial.compRingHom (Polynomial.C z₁ + Polynomial.X)
  have h : ∀ x : W2 (Polynomial L), w2Shift x z₁ = w2Map φ x := fun _ => rfl
  rw [h]; simp_rw [h]; exact w2LinComb_map p φ W c

private lemma exists_eps_safe_for_reduced_family {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : ι → Polynomial L) (hred : ∀ t : ι, asReduce p (P t) = P t)
    (τ₁ : ℝ) (K₁ : ℕ) :
    ∃ ε_safe : ℝ, 0 < ε_safe ∧
      ∀ t : ι, ∀ ε' : ℝ, 0 < ε' → ε' < ε_safe →
        (∀ me ∈ shiftCoeff1Pairs p (P t),
          (addVal v ((P t).coeff me.1) + ((me.1 - p ^ me.2 : ℕ) : ℝ) * τ₁) / (p : ℝ) ^ me.2 -
            ((me.1 : ℝ) / (p : ℝ) ^ me.2 - 1) * ε' ≠ -τ₁ - ((p : ℝ) * (K₁ : ℝ) - 1) * ε') ∧
        (∀ me₁ ∈ shiftCoeff1Pairs p (P t), ∀ me₂ ∈ shiftCoeff1Pairs p (P t), me₁ ≠ me₂ →
          (addVal v ((P t).coeff me₁.1) + ((me₁.1 - p ^ me₁.2 : ℕ) : ℝ) * τ₁) / (p : ℝ) ^ me₁.2 -
            ((me₁.1 : ℝ) / (p : ℝ) ^ me₁.2 - 1) * ε' ≠
          (addVal v ((P t).coeff me₂.1) + ((me₂.1 - p ^ me₂.2 : ℕ) : ℝ) * τ₁) / (p : ℝ) ^ me₂.2 -
            ((me₂.1 : ℝ) / (p : ℝ) ^ me₂.2 - 1) * ε') := by
  classical
  have hsingle : ∀ t : ι, ∃ ε_t : ℝ, 0 < ε_t ∧
      ∀ ε' : ℝ, 0 < ε' → ε' < ε_t →
        (∀ me ∈ shiftCoeff1Pairs p (P t),
          (addVal v ((P t).coeff me.1) + ((me.1 - p ^ me.2 : ℕ) : ℝ) * τ₁) / (p : ℝ) ^ me.2 -
            ((me.1 : ℝ) / (p : ℝ) ^ me.2 - 1) * ε' ≠ -τ₁ - ((p : ℝ) * (K₁ : ℝ) - 1) * ε') ∧
        (∀ me₁ ∈ shiftCoeff1Pairs p (P t), ∀ me₂ ∈ shiftCoeff1Pairs p (P t), me₁ ≠ me₂ →
          (addVal v ((P t).coeff me₁.1) + ((me₁.1 - p ^ me₁.2 : ℕ) : ℝ) * τ₁) / (p : ℝ) ^ me₁.2 -
            ((me₁.1 : ℝ) / (p : ℝ) ^ me₁.2 - 1) * ε' ≠
          (addVal v ((P t).coeff me₂.1) + ((me₂.1 - p ^ me₂.2 : ℕ) : ℝ) * τ₁) / (p : ℝ) ^ me₂.2 -
            ((me₂.1 : ℝ) / (p : ℝ) ^ me₂.2 - 1) * ε') := by
    intro t
    let L_set : Finset (Option (ℕ × ℕ)) := insert none ((shiftCoeff1Pairs p (P t)).image some)
    let a_line : Option (ℕ × ℕ) → ℝ
      | none => -τ₁
      | some me => (addVal v ((P t).coeff me.1) + ((me.1 - p ^ me.2 : ℕ) : ℝ) * τ₁) / (p : ℝ) ^ me.2
    let b_line : Option (ℕ × ℕ) → ℝ
      | none => (p : ℝ) * (K₁ : ℝ) - 1
      | some me => (me.1 : ℝ) / (p : ℝ) ^ me.2 - 1
    have hnd_of (me : ℕ × ℕ) (hme : me ∈ shiftCoeff1Pairs p (P t)) : ¬ p ∣ me.1 := by
      have hf := Finset.mem_filter.mp hme
      have hm := Finset.mem_erase.mp (Finset.mem_product.mp hf.1).1
      intro hd
      have h0 : (P t).coeff me.1 = 0 := by rw [← hred t]; exact asReduce_coeff_dvd p _ hm.1 hd
      exact Polynomial.mem_support_iff.mp hm.2 h0
    have hslope : ∀ x ∈ L_set, ∀ y ∈ L_set, x ≠ y → b_line x ≠ b_line y := by
      intro x hx y hy hxy
      cases x with
      | none =>
        cases y with
        | none => exact absurd rfl hxy
        | some me₂ =>
          have hme₂ : me₂ ∈ shiftCoeff1Pairs p (P t) := by
            rcases Finset.mem_insert.mp hy with h | h
            · exact absurd h (by simp)
            · rcases Finset.mem_image.mp h with ⟨z, hz, hzeq⟩; cases hzeq; exact hz
          exact (shiftCoeff1_slope_ne_wittCarry p (hnd_of me₂ hme₂)).symm
      | some me₁ =>
        have hme₁ : me₁ ∈ shiftCoeff1Pairs p (P t) := by
          rcases Finset.mem_insert.mp hx with h | h
          · exact absurd h (by simp)
          · rcases Finset.mem_image.mp h with ⟨z, hz, hzeq⟩; cases hzeq; exact hz
        cases y with
        | none => exact shiftCoeff1_slope_ne_wittCarry p (hnd_of me₁ hme₁)
        | some me₂ =>
          have hme₂ : me₂ ∈ shiftCoeff1Pairs p (P t) := by
            rcases Finset.mem_insert.mp hy with h | h
            · exact absurd h (by simp)
            · rcases Finset.mem_image.mp h with ⟨z, hz, hzeq⟩; cases hzeq; exact hz
          exact shiftCoeff1_slopes_distinct p (hnd_of me₁ hme₁) (hnd_of me₂ hme₂)
            (fun heq => hxy (congrArg some heq))
    obtain ⟨ε_t, hεt_pos, hεt⟩ := exists_eps_safe_affine_lines L_set a_line b_line hslope
    refine ⟨ε_t, hεt_pos, fun ε' hε' hlt => ⟨fun me hme => ?_, fun me₁ hme₁ me₂ hme₂ hne => ?_⟩⟩
    · exact hεt ε' hε' hlt (some me) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hme))
        none (Finset.mem_insert_self none _) (by simp)
    · exact hεt ε' hε' hlt (some me₁) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hme₁))
        (some me₂) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hme₂)) (by simp [hne])
  choose ε_fn hε_pos hε_prop using hsingle
  let T_all : Finset ι := Finset.univ
  have hTne : T_all.Nonempty := ⟨Classical.arbitrary ι, Finset.mem_univ _⟩
  refine ⟨T_all.inf' hTne ε_fn, (Finset.lt_inf'_iff hTne).mpr fun t _ => hε_pos t,
    fun t ε' hε' hlt => hε_prop t ε' hε' (hlt.trans_le (Finset.inf'_le ε_fn (Finset.mem_univ t)))⟩

private lemma exists_bottom_block_data {n : ℕ} (hn : 0 < n)
    (allF : Fin n → Polynomial L) (σ : ℝ)
    (hbot : collapsedSubspace v p allF σ = ⊥) :
    let hact : ∀ c : Fin n → ZMod p, c ≠ 0 → (activeExps p (linComb p allF c)).Nonempty :=
      fun c hc => activeExps_nonempty_of_not_collapsed v p (fun hcol => by
        have hmem : c ∈ collapsedSubspace v p allF σ := hcol
        rw [hbot, Submodule.mem_bot] at hmem; exact hc hmem)
    ∃ (τ₁ : ℝ) (K₁ D : ℕ) (V₁ : Submodule (ZMod p) (Fin n → ZMod p)) (η₀ δτ : ℝ),
      σ < τ₁ ∧ 1 ≤ K₁ ∧ ¬ p ∣ K₁ ∧ 1 ≤ D ∧ V₁ ≠ ⊥ ∧ 0 < η₀ ∧ 0 < δτ ∧
      (∀ c : Fin n → ZMod p, (linComb p allF c).natDegree ≤ D) ∧
      (∀ c : Fin n → ZMod p, (hc : c ≠ 0) → τ₁ ≤ critRadius v p (linComb p allF c) (hact c hc)) ∧
      (∀ c ∈ V₁, IsCollapsedAt v p (linComb p allF c) τ₁ ∧
        ∀ j : ℕ, K₁ < j → ¬ p ∣ j → HasValGt v ((asReduce p (linComb p allF c)).coeff j) (-(j : ℝ) * τ₁)) ∧
      (∀ c ∈ V₁, (hc : c ≠ 0) →
        critRadius v p (linComb p allF c) (hact c hc) = τ₁ ∧
        topCritDeg v p (linComb p allF c) (hact c hc) = K₁ ∧
        (asReduce p (linComb p allF c)).coeff K₁ ≠ 0 ∧
        addVal v ((asReduce p (linComb p allF c)).coeff K₁) = -(K₁ : ℝ) * τ₁) ∧
      (∀ c : Fin n → ZMod p, (hc : c ≠ 0) →
        critRadius v p (linComb p allF c) (hact c hc) = τ₁ →
        ∀ k : ℕ, topCritDeg v p (linComb p allF c) (hact c hc) < k → ¬ p ∣ k →
          HasValGe v ((asReduce p (linComb p allF c)).coeff k) (-(k : ℝ) * τ₁ + η₀)) ∧
      (∀ c : Fin n → ZMod p, (hc : c ≠ 0) →
        τ₁ < critRadius v p (linComb p allF c) (hact c hc) →
        τ₁ + δτ ≤ critRadius v p (linComb p allF c) (hact c hc)) ∧
      (∀ c : Fin n → ZMod p, (hc : c ≠ 0) → c ∉ V₁ →
        critRadius v p (linComb p allF c) (hact c hc) = τ₁ →
        K₁ < topCritDeg v p (linComb p allF c) (hact c hc)) := by
  classical
  have hnc (c : Fin n → ZMod p) (hc : c ≠ 0) : ¬ IsCollapsedAt v p (linComb p allF c) σ := by
    intro hcol
    have hmem : c ∈ collapsedSubspace v p allF σ := hcol
    rw [hbot, Submodule.mem_bot] at hmem; exact hc hmem
  have hact (c : Fin n → ZMod p) (hc : c ≠ 0) : (activeExps p (linComb p allF c)).Nonempty :=
    activeExps_nonempty_of_not_collapsed v p (hnc c hc)
  let S : Finset (Fin n → ZMod p) := Finset.univ.erase 0
  have hSne : S.Nonempty := by
    let e0 : Fin n → ZMod p := fun k => if k = ⟨0, hn⟩ then 1 else 0
    refine ⟨e0, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    intro hz; have := congrFun hz ⟨0, hn⟩; simp [e0] at this
  let ρ : (Fin n → ZMod p) → ℝ := fun c =>
    if hc : c ≠ 0 then critRadius v p (linComb p allF c) (hact c hc) else σ
  let κ : (Fin n → ZMod p) → ℕ := fun c =>
    if hc : c ≠ 0 then topCritDeg v p (linComb p allF c) (hact c hc) else 0
  have hρ_eq (c : Fin n → ZMod p) (hc : c ≠ 0) :
      ρ c = critRadius v p (linComb p allF c) (hact c hc) := by dsimp only [ρ]; split_ifs; rfl
  have hκ_eq (c : Fin n → ZMod p) (hc : c ≠ 0) :
      κ c = topCritDeg v p (linComb p allF c) (hact c hc) := by dsimp only [κ]; split_ifs; rfl
  let τ₁ : ℝ := S.inf' hSne ρ
  have hστ₁ : σ < τ₁ := by
    rw [Finset.lt_inf'_iff hSne]; intro c hc
    have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
    rw [hρ_eq c hc0]; by_contra! hle
    exact hnc c hc0 ((isCollapsedAt_iff_critRadius_le v p (hact c hc0) σ).mpr hle)
  have hτ₁_le (c : Fin n → ZMod p) (hc : c ≠ 0) : τ₁ ≤ ρ c :=
    Finset.inf'_le ρ (Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩)
  let S₁ : Finset (Fin n → ZMod p) := S.filter (fun c => ρ c = τ₁)
  have hS₁ne : S₁.Nonempty := by
    obtain ⟨c, hc, heq⟩ := Finset.exists_mem_eq_inf' hSne ρ
    exact ⟨c, Finset.mem_filter.mpr ⟨hc, heq.symm⟩⟩
  let K₁ : ℕ := S₁.inf' hS₁ne κ
  obtain ⟨c₀, hc₀_mem, hc₀_K⟩ := Finset.exists_mem_eq_inf' hS₁ne κ
  have hc₀_ne : c₀ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hc₀_mem).1).1
  have hc₀_ρ : ρ c₀ = τ₁ := (Finset.mem_filter.mp hc₀_mem).2
  have hK₁_spec := topCritDeg_spec v p (linComb p allF c₀) (hact c₀ hc₀_ne)
  have hK₁_eq : K₁ = topCritDeg v p (linComb p allF c₀) (hact c₀ hc₀_ne) := by
    dsimp only [K₁]; rw [hc₀_K, hκ_eq c₀ hc₀_ne]
  have hK₁_ge1 : 1 ≤ K₁ := hK₁_eq ▸ hK₁_spec.1
  have hK₁_nd : ¬ p ∣ K₁ := hK₁_eq ▸ hK₁_spec.2.1
  let V₁ : Submodule (ZMod p) (Fin n → ZMod p) :=
    { carrier := { c | IsCollapsedAt v p (linComb p allF c) τ₁ ∧
          ∀ j : ℕ, K₁ < j → ¬ p ∣ j → HasValGt v ((asReduce p (linComb p allF c)).coeff j) (-(j : ℝ) * τ₁) }
      zero_mem' := by
        have hz : linComb p allF 0 = 0 := by simp [linComb]
        refine ⟨by rw [hz]; exact isCollapsedAt_zero v p τ₁, fun j _ _ => ?_⟩
        rw [hz, asReduce_zero, Polynomial.coeff_zero]; exact hasValGt_zero v _
      add_mem' := by
        rintro a b' ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
        refine ⟨by rw [linComb_add]; exact isCollapsedAt_add v p ha1 hb1, fun j hj hnd => ?_⟩
        rw [linComb_add, asReduce_add, Polynomial.coeff_add]
        exact hasValGt_add v (ha2 j hj hnd) (hb2 j hj hnd)
      smul_mem' := by
        rintro a c ⟨hc1, hc2⟩
        refine ⟨by rw [linComb_smul]; exact isCollapsedAt_zcast_smul v p a hc1, fun j hj hnd => ?_⟩
        rw [linComb_smul, asReduce_zcast_smul, Polynomial.coeff_C_mul]
        simpa using hasValGt_mul_of_ge_gt v (hasValGe_zcast v p a) (hc2 j hj hnd) }
  have hV₁_ne : V₁ ≠ ⊥ := by
    intro hVbot
    have hc₀_in : c₀ ∈ V₁ := by
      have hsp := topCritDeg_spec v p (linComb p allF c₀) (hact c₀ hc₀_ne)
      have hρ0 : critRadius v p (linComb p allF c₀) (hact c₀ hc₀_ne) = τ₁ := (hρ_eq c₀ hc₀_ne).symm.trans hc₀_ρ
      rw [hρ0, ← hK₁_eq] at hsp
      exact ⟨hsp.2.2.2.2.1, hsp.2.2.2.2.2⟩
    rw [hVbot, Submodule.mem_bot] at hc₀_in; exact hc₀_ne hc₀_in
  let D : ℕ := max 1 (Finset.univ.sup (fun k : Fin n => (allF k).natDegree))
  have hD1 : 1 ≤ D := le_max_left _ _
  have hdeg_comb (c : Fin n → ZMod p) : (linComb p allF c).natDegree ≤ D := by
    unfold linComb; refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]; refine ⟨Nat.zero_le _, fun k _ => ?_⟩
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Finset.le_sup (f := fun r : Fin n => (allF r).natDegree) (Finset.mem_univ k)).trans (le_max_right _ _))
  have hV₁_props : ∀ c ∈ V₁, (hc : c ≠ 0) →
      critRadius v p (linComb p allF c) (hact c hc) = τ₁ ∧
      topCritDeg v p (linComb p allF c) (hact c hc) = K₁ ∧
      (asReduce p (linComb p allF c)).coeff K₁ ≠ 0 ∧
      addVal v ((asReduce p (linComb p allF c)).coeff K₁) = -(K₁ : ℝ) * τ₁ := by
    intro c hcV hc0
    have hρle : critRadius v p (linComb p allF c) (hact c hc0) ≤ τ₁ :=
      (isCollapsedAt_iff_critRadius_le v p (hact c hc0) τ₁).mp hcV.1
    have hρge : τ₁ ≤ critRadius v p (linComb p allF c) (hact c hc0) := by
      rw [← hρ_eq c hc0]; exact hτ₁_le c hc0
    have hρeq : critRadius v p (linComb p allF c) (hact c hc0) = τ₁ := le_antisymm hρle hρge
    have hcS₁ : c ∈ S₁ := Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hc0, Finset.mem_univ c⟩, (hρ_eq c hc0).trans hρeq⟩
    have hKle : K₁ ≤ topCritDeg v p (linComb p allF c) (hact c hc0) := by
      rw [← hκ_eq c hc0]; exact Finset.inf'_le κ hcS₁
    have hsp := topCritDeg_spec v p (linComb p allF c) (hact c hc0)
    have hKge : topCritDeg v p (linComb p allF c) (hact c hc0) ≤ K₁ := by
      by_contra! hgt
      have hv := (hcV.2 _ hgt hsp.2.1).resolve_left hsp.2.2.1
      rw [hsp.2.2.2.1, hρeq] at hv; exact lt_irrefl _ hv
    have hKeq : topCritDeg v p (linComb p allF c) (hact c hc0) = K₁ := le_antisymm hKge hKle
    rw [hKeq, hρeq] at hsp
    exact ⟨hρeq, hKeq, hsp.2.2.1, hsp.2.2.2.1⟩
  have hex_η₀ : ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ c ∈ S₁, ∀ k : ℕ, κ c < k → ¬ p ∣ k →
      HasValGe v ((asReduce p (linComb p allF c)).coeff k) (-(k : ℝ) * τ₁ + η₀) := by
    let pairs : Finset ((Fin n → ZMod p) × ℕ) := S₁ ×ˢ Finset.range (D + 1)
    have hpne : pairs.Nonempty := ⟨(c₀, 0), Finset.mem_product.mpr ⟨hc₀_mem, Finset.mem_range.mpr (by omega)⟩⟩
    let gap : (Fin n → ZMod p) × ℕ → ℝ := fun ck =>
      if _hcond : κ ck.1 < ck.2 ∧ ¬ p ∣ ck.2 ∧ (asReduce p (linComb p allF ck.1)).coeff ck.2 ≠ 0 then
        addVal v ((asReduce p (linComb p allF ck.1)).coeff ck.2) + (ck.2 : ℝ) * τ₁
      else 1
    let η₀ := pairs.inf' hpne gap
    have hη_pos : 0 < η₀ := by
      rw [Finset.lt_inf'_iff hpne]; intro ck hck; dsimp only [gap]; split_ifs with hcond
      · have hcS₁ := (Finset.mem_product.mp hck).1
        have hc0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hcS₁).1).1
        have hρeq : critRadius v p (linComb p allF ck.1) (hact ck.1 hc0) = τ₁ :=
          (hρ_eq ck.1 hc0).symm.trans (Finset.mem_filter.mp hcS₁).2
        have hsp := topCritDeg_spec v p (linComb p allF ck.1) (hact ck.1 hc0)
        have hv := (hsp.2.2.2.2.2 ck.2 (by rw [← hκ_eq ck.1 hc0]; exact hcond.1) hcond.2.1).resolve_left hcond.2.2
        rw [hρeq] at hv; linarith
      · norm_num
    refine ⟨η₀, hη_pos, fun c hc k hk hnd => ?_⟩
    by_cases hck : (asReduce p (linComb p allF c)).coeff k = 0
    · exact Or.inl hck
    · right
      have hkD : k ≤ D := (Polynomial.le_natDegree_of_mem_supp k (Polynomial.mem_support_iff.mpr hck)).trans
        ((asReduce_natDegree_le p _).trans (hdeg_comb c))
      have hle : η₀ ≤ gap (c, k) :=
        Finset.inf'_le gap (Finset.mem_product.mpr ⟨hc, Finset.mem_range.mpr (Nat.lt_succ_of_le hkD)⟩)
      have hcond : κ c < k ∧ ¬ p ∣ k ∧ (asReduce p (linComb p allF c)).coeff k ≠ 0 := ⟨hk, hnd, hck⟩
      have hgeq : gap (c, k) = addVal v ((asReduce p (linComb p allF c)).coeff k) + (k : ℝ) * τ₁ := by
        dsimp only [gap]; exact dite_eq_left_iff.mpr fun h0 => absurd hcond h0
      rw [hgeq] at hle; linarith
  obtain ⟨η₀, hη₀_pos, hη₀_bound⟩ := hex_η₀
  have hex_δτ : ∃ δτ : ℝ, 0 < δτ ∧ ∀ c : Fin n → ZMod p, c ≠ 0 → τ₁ < ρ c → τ₁ + δτ ≤ ρ c := by
    let S₂ := S.filter (fun c => τ₁ < ρ c)
    by_cases hS₂ : S₂.Nonempty
    · let τ₂ := S₂.inf' hS₂ ρ
      have hlt : τ₁ < τ₂ := (Finset.lt_inf'_iff hS₂).mpr fun c hc => (Finset.mem_filter.mp hc).2
      refine ⟨τ₂ - τ₁, sub_pos.mpr hlt, fun c hc hgt => ?_⟩
      have hcS₂ : c ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩, hgt⟩
      linarith [Finset.inf'_le ρ hcS₂]
    · refine ⟨1, zero_lt_one, fun c hc hgt => ?_⟩
      exfalso; exact hS₂ ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩, hgt⟩⟩
  obtain ⟨δτ, hδτ_pos, hδτ_bound⟩ := hex_δτ
  refine ⟨τ₁, K₁, D, V₁, η₀, δτ, hστ₁, hK₁_ge1, hK₁_nd, hD1, hV₁_ne, hη₀_pos, hδτ_pos,
    hdeg_comb, fun c hc => by rw [← hρ_eq c hc]; exact hτ₁_le c hc, fun c hcV => hcV, hV₁_props,
    fun c hc hρ k hk hnd => ?_, fun c hc hgt => ?_, fun c hc hout hρ => ?_⟩
  · have hcS₁ : c ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩, (hρ_eq c hc).trans hρ⟩
    exact hη₀_bound c hcS₁ k (by rwa [hκ_eq c hc]) hnd
  · rw [← hρ_eq c hc] at hgt ⊢; exact hδτ_bound c hc hgt
  · by_contra! hKle
    have hsp := topCritDeg_spec v p (linComb p allF c) (hact c hc)
    rw [hρ] at hsp
    exact hout ⟨hsp.2.2.2.2.1, fun j hj hnd => hsp.2.2.2.2.2 j (lt_of_le_of_lt hKle hj) hnd⟩

/-- **UNIFIED NON-RESONANT `(d, b)` `W_2`-SURJECTIVITY (Strong Induction on Length `2d + b`):**
If `W : Fin d → W2 (Polynomial L)` and `H : Fin b → Polynomial L` all vanish at `0`, and the combined
`(d + b)`-tuple `(W_1.1, ..., W_d.1, H_1, ..., H_b)` is jointly `W_1`-non-resonant at `σ`, then for
EVERY target `(ξ : Fin d → W2 L, γ : Fin b → L)`, there exists ONE shared witness `Z` with
`HasValGt v Z σ` solving `W_i(Z) ≡_2 ξ_i` for ALL `i` AND `H_j(Z) ≡_1 γ_j` for ALL `j`! -/
theorem nonresonant_W2_zero_ball_surjective
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1) :
    ∀ (N : ℕ) (d b : ℕ), 2 * d + b = N →
      ∀ (W : Fin d → W2 (Polynomial L)) (H : Fin b → Polynomial L) (σ : ℝ),
        (∀ i : Fin d, w2Eval (W i) 0 = (0, 0)) →
        (∀ j : Fin b, (H j).eval 0 = 0) →
        collapsedSubspace v p (Fin.append (fun i => (W i).1) H) σ = ⊥ →
        ∀ (ξ : Fin d → W2 L) (γ : Fin b → L),
          ∃ Z : L, HasValGt v Z σ ∧
            (∀ i : Fin d, W2Eq p (w2Eval (W i) Z) (ξ i)) ∧
            (∀ j : Fin b, ASEq p ((H j).eval Z) (γ j)) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro d b hlen W H σ hW0 hH0 hbot ξ γ
    classical
    -- Base case `d = 0`: pure `W_1` Block B!
    rcases eq_or_ne d 0 with rfl | hd0
    · have hbot_H : collapsedSubspace v p H σ = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro c hc
        let c' : Fin (0 + b) → ZMod p := fun k => c (k.cast (Nat.zero_add b))
        have hc' : c' ∈ collapsedSubspace v p (Fin.append (fun i : Fin 0 => (W i).1) H) σ := by
          change IsCollapsedAt v p (linComb p (Fin.append (fun i : Fin 0 => (W i).1) H) c') σ
          have hcomb : linComb p (Fin.append (fun i : Fin 0 => (W i).1) H) c' = linComb p H c := by
            unfold linComb
            refine Finset.sum_bij (fun k _ => k.cast (Nat.zero_add b))
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun j _ => ⟨j.cast (Nat.zero_add b).symm, Finset.mem_univ _, Fin.ext rfl⟩) (fun k _ => ?_)
            dsimp only [c']
            congr 1
            have hk : k = Fin.natAdd 0 (k.cast (Nat.zero_add b)) := Fin.ext (by simp)
            conv_lhs => rw [hk, Fin.append_right]
          rw [hcomb]; exact hc
        rw [hbot, Submodule.mem_bot] at hc'
        ext j
        have := congrFun hc' (j.cast (Nat.zero_add b).symm)
        simpa [c'] using this
      obtain ⟨Z, hZ, hZ_H⟩ := nonresonant_zero_ball_surjective v p hHensel hNontriv b H σ hH0 hbot_H γ
      exact ⟨Z, hZ, fun i => i.elim0, hZ_H⟩
    -- Inductive step: `d ≥ 1`! First pre-reduce first coordinates of `W` via `w2ReduceFst`!
    let W' : Fin d → W2 (Polynomial L) := fun i => w2ReduceFst p (W i)
    have hW'_red (i : Fin d) : asReduce p (W' i).1 = (W' i).1 := asReduce_idempotent p (W i).1
    have hW'_0 (i : Fin d) : w2Eval (W' i) 0 = (0, 0) := by
      have h1 : (W i).1.eval 0 = 0 := congrArg Prod.fst (hW0 i)
      have h2 : (W i).2.eval 0 = 0 := congrArg Prod.snd (hW0 i)
      apply Prod.ext
      · dsimp only [w2Eval, W', w2ReduceFst]
        rw [← Polynomial.coeff_zero_eq_eval_zero, asReduce_coeff_zero, Polynomial.coeff_zero_eq_eval_zero, h1]
      · dsimp only [w2Eval, W', w2ReduceFst]
        have hU0 : (asReduceU p (W i).1).eval 0 = 0 := asReduceU_eval_zero p (W i).1
        have hwp0 : (wp p (asReduceU p (W i).1)).eval 0 = 0 := by
          simp [wp, Polynomial.eval_sub, Polynomial.eval_pow, hU0, (Fact.out : p.Prime).ne_zero]
        have hm1 := wittS1_map p (Polynomial.evalRingHom (0 : L)) (asReduceU p (W i).1) (wp p (asReduceU p (W i).1))
        have hm2 := wittS1_map p (Polynomial.evalRingHom (0 : L)) (asReduce p (W i).1) (wp p (asReduceU p (W i).1))
        simp only [Polynomial.eval_sub, Polynomial.eval_add, h2]
        change (0 + Polynomial.evalRingHom (0 : L) (wittS1 p _ _)) - Polynomial.evalRingHom (0 : L) (wittS1 p _ _) = 0
        rw [hm1, hm2]
        change (0 + wittS1 p ((asReduceU p (W i).1).eval 0) ((wp p (asReduceU p (W i).1)).eval 0)) -
          wittS1 p ((asReduce p (W i).1).eval 0) ((wp p (asReduceU p (W i).1)).eval 0) = 0
        rw [hwp0, wittS1_zero_right, wittS1_zero_right]; ring
    -- Combined `(d + b)` first-coordinate + Block-B tuple `allF`
    let allF : Fin (d + b) → Polynomial L := Fin.append (fun i => (W' i).1) H
    have hallF_0 (k : Fin (d + b)) : (allF k).eval 0 = 0 := by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simp only [allF, Fin.append_left]; exact congrArg Prod.fst (hW'_0 i)
      · simp only [allF, Fin.append_right]; exact hH0 j
    have hallF_bot : collapsedSubspace v p allF σ = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro c hc
      have hc_orig : c ∈ collapsedSubspace v p (Fin.append (fun i => (W i).1) H) σ := by
        change IsCollapsedAt v p (linComb p (Fin.append (fun i => (W i).1) H) c) σ
        have hwp : InWP p (linComb p (Fin.append (fun i => (W i).1) H) c - linComb p allF c) := by
          unfold linComb; rw [← Finset.sum_sub_distrib]
          apply inWP_sum; intro k _
          rw [← mul_sub]
          have hzc : Polynomial.C (zcast p (c k) : L) = (zcast p (c k) : Polynomial L) := by
            rw [← ZMod.natCast_zmod_val (c k), zcast_natCast, zcast_natCast, map_natCast]
          rw [hzc]; apply inWP_zcast_mul
          refine Fin.addCases (fun i => ?_) (fun j => ?_) k
          · simp only [allF, Fin.append_left, W', w2ReduceFst]
            exact asReduce_sub_mem_wp_poly p (W i).1
          · simp only [allF, Fin.append_right, sub_self]; exact inWP_zero p
        exact isCollapsedAt_of_asEq_poly v p hwp hc
      rw [hbot, Submodule.mem_bot] at hc_orig; exact hc_orig
    -- Find lexicographically minimal `(τ₁, K₁)`, bottom subspace `V₁ ≤ 𝔽_p^{d+b}`, and uniform gaps!
    have hact (c : Fin (d + b) → ZMod p) (hc : c ≠ 0) : (activeExps p (linComb p allF c)).Nonempty :=
      activeExps_nonempty_of_not_collapsed v p (fun hcol => by
        have hmem : c ∈ collapsedSubspace v p allF σ := hcol
        rw [hallF_bot, Submodule.mem_bot] at hmem; exact hc hmem)
    obtain ⟨τ₁, K₁, D, V₁, η₀, δτ, hστ₁, hK₁_ge1, hK₁_nd, hD1, hV₁_ne, hη₀_pos, hδτ_pos,
        hdeg_comb, hτ₁_le, hV₁_mem, hV₁_props, hη₀_bound, hδτ_bound, hV₁_out_Kgt⟩ :=
      exists_bottom_block_data v p (show 0 < d + b by omega) allF σ hallF_bot
    -- Shear decomposition `V₁ → (V₁^A, U_B)`!
    let U_B : Submodule (ZMod p) (Fin b → ZMod p) :=
      { carrier := { wB | ∃ wA : Fin d → ZMod p, Fin.append wA wB ∈ V₁ }
        zero_mem' := ⟨0, by
          have h0 : Fin.append (0 : Fin d → ZMod p) (0 : Fin b → ZMod p) = 0 := by
            ext k; refine Fin.addCases (fun _ => by simp) (fun _ => by simp) k
          rw [h0]; exact V₁.zero_mem⟩
        add_mem' := by
          rintro x y ⟨ux, hux⟩ ⟨uy, huy⟩
          refine ⟨ux + uy, ?_⟩
          have heq : Fin.append (ux + uy) (x + y) = Fin.append ux x + Fin.append uy y := by
            ext k; refine Fin.addCases (fun _ => by simp) (fun _ => by simp) k
          rw [heq]; exact V₁.add_mem hux huy
        smul_mem' := by
          rintro a x ⟨ux, hux⟩
          refine ⟨a • ux, ?_⟩
          have heq : Fin.append (a • ux) (a • x) = a • Fin.append ux x := by
            ext k; refine Fin.addCases (fun _ => by simp) (fun _ => by simp) k
          rw [heq]; exact V₁.smul_mem a hux }
    let V₁A : Submodule (ZMod p) (Fin d → ZMod p) :=
      { carrier := { wA | Fin.append wA (0 : Fin b → ZMod p) ∈ V₁ }
        zero_mem' := by
          have h0 : Fin.append (0 : Fin d → ZMod p) (0 : Fin b → ZMod p) = 0 := by
            ext k; refine Fin.addCases (fun _ => by simp) (fun _ => by simp) k
          change Fin.append 0 0 ∈ V₁; rw [h0]; exact V₁.zero_mem
        add_mem' := by
          intro x y hx hy
          have heq : Fin.append (x + y) (0 : Fin b → ZMod p) =
              Fin.append x (0 : Fin b → ZMod p) + Fin.append y (0 : Fin b → ZMod p) := by
            ext k; refine Fin.addCases (fun _ => by simp) (fun _ => by simp) k
          change Fin.append (x + y) 0 ∈ V₁; rw [heq]; exact V₁.add_mem hx hy
        smul_mem' := by
          intro a x hx
          have heq : Fin.append (a • x) (0 : Fin b → ZMod p) = a • Fin.append x (0 : Fin b → ZMod p) := by
            ext k; refine Fin.addCases (fun _ => by simp) (fun _ => by simp) k
          change Fin.append (a • x) 0 ∈ V₁; rw [heq]; exact V₁.smul_mem a hx }
    obtain ⟨b₁, b₂, v₁, v₂, hb_dim, hv₁_mem, hv₁_ind, hv₂_out, hspan_B, hb₁_pos⟩ :=
      submodule_finBasis_split p U_B
    obtain ⟨d₁, d₂, a₁, a₂, hd_dim, ha₁_mem, ha₁_ind, ha₂_out, hspan_A, hd₁_pos⟩ :=
      submodule_finBasis_split p V₁A
    choose u₁ hu₁_V₁ using hv₁_mem
    have hdb_pos : 0 < d₁ + b₁ := by
      have hex : ∃ w : Fin (d + b) → ZMod p, w ∈ V₁ ∧ w ≠ 0 := by
        by_contra! hall; apply hV₁_ne; rw [Submodule.eq_bot_iff]; intro w hw
        by_contra hne; exact hne (hall w hw)
      obtain ⟨w, hwV, hw0⟩ := hex
      let wA : Fin d → ZMod p := fun i => w (Fin.castAdd b i)
      let wB : Fin b → ZMod p := fun j => w (Fin.natAdd d j)
      have hw_app : Fin.append wA wB = w := by
        ext k; refine Fin.addCases (fun i => by simp [wA]) (fun j => by simp [wB]) k
      by_cases hwB0 : wB = 0
      · have hwA0 : wA ≠ 0 := by
          intro h; apply hw0; rw [← hw_app, h, hwB0]
          ext k; refine Fin.addCases (fun _ => by simp) (fun _ => by simp) k
        have hV₁A_ne : V₁A ≠ ⊥ := by
          intro hbot'; have : wA ∈ V₁A := by change Fin.append wA 0 ∈ V₁; rw [← hwB0, hw_app]; exact hwV
          rw [hbot', Submodule.mem_bot] at this; exact hwA0 this
        have := hd₁_pos hV₁A_ne; omega
      · have hUB_ne : U_B ≠ ⊥ := by
          intro hbot'; have : wB ∈ U_B := ⟨wA, hw_app.symm ▸ hwV⟩
          rw [hbot', Submodule.mem_bot] at this; exact hwB0 this
        have := hb₁_pos hUB_ne; omega
    -- Form sheared blocks `W₁, W₂, H₁, H₂` and corresponding targets!
    let eA₁ : Fin d₁ → (Fin d → ZMod (p ^ 2)) := fun i k => liftP p (a₁ i k)
    let eA₂ : Fin d₂ → (Fin d → ZMod (p ^ 2)) := fun j k => liftP p (a₂ j k)
    let W₁ : Fin d₁ → W2 (Polynomial L) := fun i => w2LinComb p W' (eA₁ i)
    let W₂ : Fin d₂ → W2 (Polynomial L) := fun j => w2LinComb p W' (eA₂ j)
    let ξ₁ : Fin d₁ → W2 L := fun i => w2LinComb p ξ (eA₁ i)
    let ξ₂ : Fin d₂ → W2 L := fun j => w2LinComb p ξ (eA₂ j)
    let H₁ : Fin b₁ → Polynomial L := fun j => linComb p (fun i => (W' i).1) (u₁ j) + linComb p H (v₁ j)
    let H₂ : Fin b₂ → Polynomial L := fun l => linComb p H (v₂ l)
    let γ₁ : Fin b₁ → L := fun j =>
      (∑ i : Fin d, zcast p (u₁ j i) * (ξ i).1) + (∑ r : Fin b, zcast p (v₁ j r) * γ r)
    let γ₂ : Fin b₂ → L := fun l => ∑ r : Fin b, zcast p (v₂ l r) * γ r
    -- Helper: `linComb p allF (Fin.append u v) = linComb p W'.1 u + linComb p H v`!
    have hlin_app (u : Fin d → ZMod p) (w : Fin b → ZMod p) :
        linComb p allF (Fin.append u w) = linComb p (fun i => (W' i).1) u + linComb p H w := by
      unfold linComb; rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by simp [allF]
      · refine Finset.sum_congr rfl fun j _ => by simp [allF]
    have hW₁_fst (i : Fin d₁) : (W₁ i).1 = linComb p allF (Fin.append (a₁ i) 0) := by
      rw [hlin_app, show linComb p H 0 = 0 by simp [linComb], add_zero]
      dsimp only [W₁]; rw [w2LinComb_fst]; unfold linComb
      refine Finset.sum_congr rfl fun k _ => by
        dsimp only [eA₁]; rw [modP_liftP]
        have hzc : (zcast p (a₁ i k) : Polynomial L) = Polynomial.C (zcast p (a₁ i k) : L) := by
          rw [← ZMod.natCast_zmod_val (a₁ i k), zcast_natCast, zcast_natCast, map_natCast]
        rw [hzc]
    have hW₂_fst (j : Fin d₂) : (W₂ j).1 = linComb p allF (Fin.append (a₂ j) 0) := by
      rw [hlin_app, show linComb p H 0 = 0 by simp [linComb], add_zero]
      dsimp only [W₂]; rw [w2LinComb_fst]; unfold linComb
      refine Finset.sum_congr rfl fun k _ => by
        dsimp only [eA₂]; rw [modP_liftP]
        have hzc : (zcast p (a₂ j k) : Polynomial L) = Polynomial.C (zcast p (a₂ j k) : L) := by
          rw [← ZMod.natCast_zmod_val (a₂ j k), zcast_natCast, zcast_natCast, map_natCast]
        rw [hzc]
    have hH₁_eq (j : Fin b₁) : H₁ j = linComb p allF (Fin.append (u₁ j) (v₁ j)) := (hlin_app (u₁ j) (v₁ j)).symm
    have hH₂_eq (l : Fin b₂) : H₂ l = linComb p allF (Fin.append 0 (v₂ l)) := by
      rw [hlin_app, show linComb p (fun i => (W' i).1) 0 = 0 by simp [linComb], zero_add]
    -- Compute uniform `ε_safe > 0` avoiding ALL affine-line crossings across ALL `(c, cA, cB)`!
    let Triples := (Fin d₁ → ZMod p) × (Fin d₂ → ZMod p) × (Fin b₂ → ZMod p)
    let P_of : Triples → Polynomial L := fun t =>
      asReduce p ((w2LinComb p W₁ (fun i => liftP p (t.1 i))).2 +
        (linComb p (fun j => (W₂ j).1) t.2.1 + linComb p H₂ t.2.2))
    obtain ⟨ε_safe, hε_safe_pos, hε_safe⟩ :=
      exists_eps_safe_for_reduced_family v p P_of (fun t => asReduce_idempotent p _) τ₁ K₁
    -- Choose `ε_ub > 0` and `z_base`!
    let fac : ℝ := ((K₁ : ℝ) - 3 / 4) + ((D : ℝ) - 1) * ((K₁ : ℝ) + 1 / 4) + 1
    have hfac_pos : 0 < fac := by
      have hK1r : (1 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK₁_ge1
      have hD1r : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
      dsimp only [fac]; nlinarith
    let ε_ub : ℝ := min (τ₁ - σ) (min (η₀ / (2 * (D : ℝ))) (min (δτ / fac) ε_safe))
    have hε_ub_pos : 0 < ε_ub := by
      have hD1r : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
      exact lt_min (sub_pos.mpr hστ₁)
        (lt_min (div_pos hη₀_pos (by linarith)) (lt_min (div_pos hδτ_pos hfac_pos) hε_safe_pos))
    obtain ⟨z_base, hz_base_ne, hz_base_lo, hz_base_hi⟩ :=
      exists_addVal_between v p hNontriv (show τ₁ - ε_ub < τ₁ by linarith)
    let ε : ℝ := τ₁ - addVal v z_base
    have hε_lt : ε < ε_ub := by dsimp only [ε]; linarith
    -- Build Block-1 `W_1`-rows `g₁ : Fin (d₁ + b₁) → Polynomial L` and targets `β₁`!
    let b₁_vec : Fin (d₁ + b₁) → (Fin (d + b) → ZMod p) :=
      Fin.append (fun i => Fin.append (a₁ i) 0) (fun j => Fin.append (u₁ j) (v₁ j))
    have hb₁_mem (r : Fin (d₁ + b₁)) : b₁_vec r ∈ V₁ := by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) r
      · simp only [b₁_vec, Fin.append_left]; exact ha₁_mem i
      · simp only [b₁_vec, Fin.append_right]; exact hu₁_V₁ j
    have hb₁_ind : ∀ c : Fin (d₁ + b₁) → ZMod p, (∑ r : Fin (d₁ + b₁), c r • b₁_vec r = 0) → c = 0 := by
      intro c hc
      let cA : Fin d₁ → ZMod p := fun i => c (Fin.castAdd b₁ i)
      let cB : Fin b₁ → ZMod p := fun j => c (Fin.natAdd d₁ j)
      have hcB0 : ∑ j : Fin b₁, cB j • v₁ j = 0 := by
        ext k
        have hk := congrFun hc (Fin.natAdd d k)
        rw [Finset.sum_apply, Fin.sum_univ_add] at hk
        simp only [Pi.smul_apply, smul_eq_mul, b₁_vec, Fin.append_left, Fin.append_right,
          Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at hk
        simpa [Finset.sum_apply, cB] using hk
      have hcB : cB = 0 := hv₁_ind cB hcB0
      have hcA0 : ∑ i : Fin d₁, cA i • a₁ i = 0 := by
        ext k
        have hk := congrFun hc (Fin.castAdd b k)
        rw [Finset.sum_apply, Fin.sum_univ_add] at hk
        simp only [Pi.smul_apply, smul_eq_mul, b₁_vec, Fin.append_left, Fin.append_right,
          Pi.zero_apply] at hk
        have hzeroB : ∑ j : Fin b₁, c (Fin.natAdd d₁ j) * u₁ j k = 0 :=
          Finset.sum_eq_zero fun j _ => by
            have := congrFun hcB j; simp only [cB, Pi.zero_apply] at this; rw [this, zero_mul]
        rw [hzeroB, add_zero] at hk
        simpa [Finset.sum_apply, cA] using hk
      have hcA : cA = 0 := ha₁_ind cA hcA0
      ext r; refine Fin.addCases (fun i => congrFun hcA i) (fun j => congrFun hcB j) r
    have hb₁_ne (r : Fin (d₁ + b₁)) : b₁_vec r ≠ 0 := by
      intro hz; let er : Fin (d₁ + b₁) → ZMod p := fun s => if s = r then 1 else 0
      have h0 : ∑ s, er s • b₁_vec s = 0 := by
        have h1 : ∀ s, er s • b₁_vec s = if s = r then b₁_vec r else 0 := fun s => by
          dsimp [er]; split_ifs with h <;> [subst h; skip] <;> simp
        simp_rw [h1]; simp [hz]
      have := congrFun (hb₁_ind er h0) r; simp [er] at this
    let g₁ : Fin (d₁ + b₁) → Polynomial L := fun r => linComb p allF (b₁_vec r)
    let β₁ : Fin (d₁ + b₁) → L := Fin.append (fun i => (ξ₁ i).1) γ₁
    -- Solve Block 1 via `solve_hom_block1`!
    have hε_η : (D : ℝ) * ε < η₀ / 2 := by
      have h1 : ε < η₀ / (2 * (D : ℝ)) := hε_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hD1r : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
      have h2 := (lt_div_iff₀ (show (0 : ℝ) < 2 * (D : ℝ) by linarith)).mp h1
      linarith
    obtain ⟨z₁, hz₁_ne, hz₁_lo, hz₁_hi, hz₁_sol⟩ := solve_hom_block1 v p hHensel hNontriv g₁ β₁
      (fun r => by dsimp [g₁]; rw [linComb_eval]; simp [hallF_0])
      (fun r => hdeg_comb (b₁_vec r)) hK₁_ge1 hK₁_nd
      (fun r => (hV₁_mem _ (hb₁_mem r)).1)
      (fun r k hk hnd => by
        obtain ⟨hrρ, hrK, _, _⟩ := hV₁_props (b₁_vec r) (hb₁_mem r) (hb₁_ne r)
        exact hη₀_bound (b₁_vec r) (hb₁_ne r) hrρ k (by rwa [hrK]) hnd)
      (fun c hc => by
        let w := ∑ r : Fin (d₁ + b₁), c r • b₁_vec r
        have hwV : w ∈ V₁ := V₁.sum_mem fun r _ => V₁.smul_mem (c r) (hb₁_mem r)
        have hw0 : w ≠ 0 := fun hz => hc (hb₁_ind c hz)
        obtain ⟨_, _, hne, hval⟩ := hV₁_props w hwV hw0
        have hsum_eq : ∑ r : Fin (d₁ + b₁), zcast p (c r) * (asReduce p (g₁ r)).coeff K₁ =
            (asReduce p (linComb p allF w)).coeff K₁ := by
          rw [← linComb_comp_sum p allF b₁_vec c]; unfold linComb
          rw [asReduce_sum, coeff_finset_sum]
          refine Finset.sum_congr rfl fun r _ => by rw [asReduce_zcast_smul, Polynomial.coeff_C_mul]; rfl
        rw [hsum_eq]; exact ⟨hne, hval⟩)
      hz_base_ne hz_base_hi rfl hε_η
    -- Shift to `σ₁ = τ₁ + (K₁ - 3/4) ε'`!
    let ε' : ℝ := τ₁ - addVal v z₁
    have hε'_pos : 0 < ε' := sub_pos.mpr hz₁_hi
    have hε'_le : ε' ≤ ε := by dsimp only [ε']; linarith
    let σ₁ : ℝ := τ₁ + ((K₁ : ℝ) - 3 / 4) * ε'
    -- Verify EVERY `r : Fin (d₁ + b₁)` has `shiftPoly (g₁ r) z₁` collapsed at `σ₁`!
    have hg₁_frozen (r : Fin (d₁ + b₁)) : IsCollapsedAt v p (shiftPoly (g₁ r) z₁) σ₁ := by
      obtain ⟨hrρ, hrK, _, _⟩ := hV₁_props (b₁_vec r) (hb₁_mem r) (hb₁_ne r)
      exact block1_shift_collapsed v p (hdeg_comb (b₁_vec r)) hK₁_ge1 hε'_pos
        (by have hDnn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D; nlinarith)
        (hV₁_mem _ (hb₁_mem r)).1 (fun k hk hnd => hη₀_bound (b₁_vec r) (hb₁_ne r) hrρ k (by rwa [hrK]) hnd)
        (by dsimp only [ε']; ring)
    -- Build demoted recursive system `(W₂_sh, H_new)` of dimension `(d₂, b₂ + d₁)`!
    let W₂_sh : Fin d₂ → W2 (Polynomial L) := fun j =>
      w2Sub p (w2Shift (W₂ j) z₁) (Polynomial.C ((W₂ j).1.eval z₁), Polynomial.C ((W₂ j).2.eval z₁))
    let H₂_sh : Fin b₂ → Polynomial L := fun l => shiftPoly (H₂ l) z₁ - Polynomial.C ((H₂ l).eval z₁)
    let H_dem : Fin d₁ → Polynomial L := fun i => w2SecondaryPoly p (w2Shift (W₁ i) z₁)
    let H_new : Fin (b₂ + d₁) → Polynomial L := Fin.append H₂_sh H_dem
    have hW₂_sh_0 (j : Fin d₂) : w2Eval (W₂_sh j) 0 = (0, 0) := by
      have hm := w2Map_sub p (Polynomial.evalRingHom (0 : L)) (w2Shift (W₂ j) z₁)
        (Polynomial.C ((W₂ j).1.eval z₁), Polynomial.C ((W₂ j).2.eval z₁))
      have hev0 : w2Map (Polynomial.evalRingHom (0 : L)) (w2Shift (W₂ j) z₁) = w2Eval (W₂ j) z₁ := by
        apply Prod.ext <;> simp [w2Map, w2Shift, w2Eval, shiftPoly_eval]
      have hC0 : w2Map (Polynomial.evalRingHom (0 : L))
          (Polynomial.C ((W₂ j).1.eval z₁), Polynomial.C ((W₂ j).2.eval z₁)) = w2Eval (W₂ j) z₁ := by
        apply Prod.ext <;> simp [w2Map, w2Eval]
      change w2Map (Polynomial.evalRingHom (0 : L)) (W₂_sh j) = (0, 0)
      dsimp only [W₂_sh]; rw [hm, hev0, hC0, w2Sub_self]
    have hH_new_0 (r : Fin (b₂ + d₁)) : (H_new r).eval 0 = 0 := by
      refine Fin.addCases (fun l => ?_) (fun i => ?_) r
      · simp [H_new, H₂_sh, shiftPoly_eval]
      · simp only [H_new, Fin.append_right, H_dem]; exact w2SecondaryPoly_eval_zero p _
    -- Prove `collapsedSubspace v p (Fin.append (fun j => (W₂_sh j).1) H_new) σ₁ = ⊥`!!
    have hnew_bot : collapsedSubspace v p (Fin.append (fun j => (W₂_sh j).1) H_new) σ₁ = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro c_all hc_all; by_contra hc_ne
      let cA : Fin d₂ → ZMod p := fun j => c_all (Fin.castAdd (b₂ + d₁) j)
      let cB : Fin b₂ → ZMod p := fun l => c_all (Fin.natAdd d₂ (Fin.castAdd d₁ l))
      let cD : Fin d₁ → ZMod p := fun i => c_all (Fin.natAdd d₂ (Fin.natAdd b₂ i))
      -- Decompose `linComb p (Fin.append W₂_sh.1 H_new) c_all`!
      let Q_comb : Polynomial L := linComb p (fun j => (W₂ j).1) cA + linComb p H₂ cB
      have hcomb_eq : linComb p (Fin.append (fun j => (W₂_sh j).1) H_new) c_all =
          linComb p H_dem cD + (shiftPoly Q_comb z₁ - Polynomial.C (Q_comb.eval z₁)) := by
        have hW2_1 (j : Fin d₂) : (W₂_sh j).1 = shiftPoly (W₂ j).1 z₁ - Polynomial.C ((W₂ j).1.eval z₁) := by
          dsimp only [W₂_sh]; rw [w2Sub_eq_delta]; rfl
        have hsh_Q : shiftPoly Q_comb z₁ - Polynomial.C (Q_comb.eval z₁) =
            linComb p (fun j => (W₂_sh j).1) cA + linComb p H₂_sh cB := by
          dsimp only [Q_comb]
          have hadd_sh : shiftPoly (linComb p (fun j => (W₂ j).1) cA + linComb p H₂ cB) z₁ =
              shiftPoly (linComb p (fun j => (W₂ j).1) cA) z₁ + shiftPoly (linComb p H₂ cB) z₁ := by
            unfold shiftPoly; simp [Polynomial.add_comp]
          rw [hadd_sh, Polynomial.eval_add, map_add, shiftPoly_linComb, shiftPoly_linComb,
            linComb_eval, linComb_eval]
          have h1 : shiftPoly (linComb p (fun j => (W₂ j).1) cA) z₁ -
              Polynomial.C (∑ j : Fin d₂, zcast p (cA j) * (W₂ j).1.eval z₁) =
              linComb p (fun j => (W₂_sh j).1) cA := by
            rw [shiftPoly_linComb]; unfold linComb
            simp only [hW2_1, mul_sub, Finset.sum_sub_distrib, ← map_mul, ← map_sum]
          have h2 : shiftPoly (linComb p H₂ cB) z₁ -
              Polynomial.C (∑ l : Fin b₂, zcast p (cB l) * (H₂ l).eval z₁) =
              linComb p H₂_sh cB := by
            rw [shiftPoly_linComb]; unfold linComb
            simp only [H₂_sh, mul_sub, Finset.sum_sub_distrib, ← map_mul, ← map_sum]
          rw [← h1, ← h2, shiftPoly_linComb, shiftPoly_linComb]; ring
        rw [hsh_Q]; unfold linComb; rw [Fin.sum_univ_add, Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right, H_new, cA, cB, cD]
        ring
      have hcol_comb : IsCollapsedAt v p
          (linComb p H_dem cD + (shiftPoly Q_comb z₁ - Polynomial.C (Q_comb.eval z₁))) σ₁ := by
        rw [← hcomb_eq]; exact hc_all
      by_cases hcD : cD = 0
      · -- Case `cD = 0`: `(cA, cB) ≠ 0`, so `Q_comb = linComb p allF w` with `w ∉ V₁`!
        have hcAB_ne : cA ≠ 0 ∨ cB ≠ 0 := by
          by_contra! hboth; apply hc_ne; ext k
          refine Fin.addCases (fun j => congrFun hboth.1 j) (fun r =>
            Fin.addCases (fun l => congrFun hboth.2 l) (fun i => congrFun hcD i) r) k
        let w : Fin (d + b) → ZMod p :=
          Fin.append (∑ j : Fin d₂, cA j • a₂ j) (∑ l : Fin b₂, cB l • v₂ l)
        have hw_out : w ∉ V₁ := by
          intro hwV
          have hB_in : (∑ l : Fin b₂, cB l • v₂ l) ∈ U_B := ⟨∑ j : Fin d₂, cA j • a₂ j, hwV⟩
          have hcB0 : cB = 0 := by by_contra hne; exact hv₂_out cB hne hB_in
          have hA_in : (∑ j : Fin d₂, cA j • a₂ j) ∈ V₁A := by
            change Fin.append (∑ j : Fin d₂, cA j • a₂ j) 0 ∈ V₁
            have h0 : ∑ l : Fin b₂, cB l • v₂ l = 0 := by rw [hcB0]; simp
            rwa [← h0]
          have hcA0 : cA = 0 := by by_contra hne; exact ha₂_out cA hne hA_in
          rcases hcAB_ne with h | h <;> [exact h hcA0; exact h hcB0]
        have hw0 : w ≠ 0 := fun hz => hw_out (hz ▸ V₁.zero_mem)
        have hQ_eq : Q_comb = linComb p allF w := by
          dsimp only [Q_comb, w]; rw [hlin_app]
          congr 1
          · have h1 : (fun j : Fin d₂ => (W₂ j).1) = fun j => linComb p (fun k => (W' k).1) (a₂ j) :=
              funext fun j => by rw [hW₂_fst, hlin_app, show linComb p H 0 = 0 by simp [linComb], add_zero]
            rw [h1, linComb_comp_sum]
          · exact linComb_comp_sum p H v₂ cB
        have hcol_w : IsCollapsedAt v p (shiftPoly (linComb p allF w) z₁) σ₁ := by
          rw [hcD, show linComb p H_dem 0 = 0 by simp [linComb], zero_add, hQ_eq] at hcol_comb
          intro j hj1 hnd
          have hj0 : j ≠ 0 := by omega
          have heq := hcol_comb j hj1 hnd
          rw [asReduce_sub, Polynomial.coeff_sub,
            show asReduce p (Polynomial.C ((linComb p allF w).eval z₁)) = Polynomial.C ((linComb p allF w).eval z₁) by
              rw [← Polynomial.monomial_zero_left, asReduce_monomial, splitP_zero, frobInv_zero],
            Polynomial.coeff_C, ite_eq_right_iff.mpr fun h => absurd h hj0, sub_zero] at heq
          exact heq
        rcases lt_or_eq_of_le (hτ₁_le w hw0) with hρgt | hρeq_symm
        · have hσ₁_ge : addVal v z₁ ≤ σ₁ := by
            have hK1r : (1 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK₁_ge1
            dsimp only [σ₁, ε']; nlinarith
          have hcol_orig := isCollapsedAt_of_shift_bound v p hD1 (hdeg_comb w) (Or.inr le_rfl) hσ₁_ge hcol_w
          have hρle := (isCollapsedAt_iff_critRadius_le v p (hact w hw0) _).mp hcol_orig
          have hρ_ge := hδτ_bound w hw0 hρgt
          have hε_δτ : ε < δτ / fac :=
            hε_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
          have hmul_lt := (lt_div_iff₀ hfac_pos).mp hε_δτ
          have hK1r : (1 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK₁_ge1
          have hD1r : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
          have hdiff_eq : σ₁ - addVal v z₁ = ((K₁ : ℝ) + 1 / 4) * ε' := by dsimp only [σ₁, ε']; ring
          rw [hdiff_eq] at hρle; dsimp only [σ₁, fac] at hρle hmul_lt; nlinarith
        · have hρw : critRadius v p (linComb p allF w) (hact w hw0) = τ₁ := hρeq_symm.symm
          have hKgt : K₁ < topCritDeg v p (linComb p allF w) (hact w hw0) := hV₁_out_Kgt w hw0 hw_out hρw
          exact complement_shift_not_collapsed v p (hdeg_comb w) hK₁_ge1 hε'_pos
            (by have hDnn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D; nlinarith)
            (hact w hw0) hρw hKgt (hη₀_bound w hw0 hρw)
            hz₁_ne (by dsimp only [ε']; ring) hcol_w
      · -- Case `cD ≠ 0`: Automatic `W_2`-Demotion via `w2_demotion_not_collapsed`!!
        have hcol_W₁_sh (i : Fin d₁) : IsCollapsedAt v p (w2Shift (W₁ i) z₁).1 σ₁ := by
          have heq : (w2Shift (W₁ i) z₁).1 = shiftPoly (g₁ (Fin.castAdd b₁ i)) z₁ := by
            dsimp only [w2Shift, g₁, b₁_vec]; rw [Fin.append_left, hW₁_fst]
          rw [heq]; exact hg₁_frozen (Fin.castAdd b₁ i)
        rw [isCollapsedAt_w2SecondaryPoly_linComb_iff v p (fun i => w2Shift (W₁ i) z₁) hcol_W₁_sh cD _] at hcol_comb
        let W_c := w2LinComb p W₁ (fun i => liftP p (cD i))
        rw [← w2Shift_w2LinComb p W₁ (fun i => liftP p (cD i)) z₁] at hcol_comb
        let wD : Fin (d + b) → ZMod p := Fin.append (∑ i : Fin d₁, cD i • a₁ i) 0
        have hwD_V₁ : wD ∈ V₁ := V₁A.sum_mem fun i _ => V₁A.smul_mem _ (ha₁_mem i)
        have hwD_ne : wD ≠ 0 := by
          intro hz; apply hcD; apply ha₁_ind
          ext k; have := congrFun hz (Fin.castAdd b k); simpa [wD] using this
        have hWc_fst : W_c.1 = linComb p allF wD := by
          dsimp only [W_c, wD]; rw [w2LinComb_fst, hlin_app, show linComb p H 0 = 0 by simp [linComb], add_zero]
          rw [← linComb_comp_sum p (fun k => (W' k).1) a₁ cD]; unfold linComb
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [modP_liftP, hW₁_fst, hlin_app, show linComb p H 0 = 0 by simp [linComb], add_zero]
          have hzc : (zcast p (cD i) : Polynomial L) = Polynomial.C (zcast p (cD i) : L) := by
            rw [← ZMod.natCast_zmod_val (cD i), zcast_natCast, zcast_natCast, map_natCast]
          rw [hzc]; rfl
        have hWc_red : asReduce p W_c.1 = W_c.1 := by
          rw [hWc_fst]; dsimp only [wD]; rw [hlin_app, show linComb p H 0 = 0 by simp [linComb], add_zero]
          unfold linComb; rw [asReduce_sum]
          refine Finset.sum_congr rfl fun k _ => by rw [asReduce_zcast_smul, hW'_red k]
        have hWc_0 : W_c.1.eval 0 = 0 := by rw [hWc_fst, linComb_eval]; simp [hallF_0]
        obtain ⟨hwDρ, hwDK, _, _⟩ := hV₁_props wD hwD_V₁ hwD_ne
        have hρ_eq_wD : critRadius v p W_c.1 (hWc_fst ▸ hact wD hwD_ne) = τ₁ := by simpa [hWc_fst] using hwDρ
        have hK_eq_wD : topCritDeg v p W_c.1 (hWc_fst ▸ hact wD hwD_ne) = K₁ := by simpa [hWc_fst] using hwDK
        have hε'_safe : ε' < ε_safe :=
          hε'_le.trans_lt (hε_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
        obtain ⟨hav1, hav2⟩ := hε_safe (cD, cA, cB) ε' hε'_pos hε'_safe
        exact w2_demotion_not_collapsed v p hWc_red hWc_0 (hWc_fst ▸ hdeg_comb wD)
          (hWc_fst ▸ hact wD hwD_ne) hρ_eq_wD hK_eq_wD
          (fun k hk hnd => by
            have h1 := hη₀_bound wD hwD_ne hwDρ k (by rwa [hwDK]) hnd
            rwa [← hWc_fst, hWc_red] at h1)
          hε'_pos (by have hDnn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D; nlinarith)
          hz₁_ne (by dsimp only [ε']; ring) hav1 hav2 hcol_comb
    -- Prepare adjusted targets for recursive call on `(d₂, b₂ + d₁)`!
    have hW₁_z1_fst (i : Fin d₁) : ASEq p ((W₁ i).1.eval z₁) (ξ₁ i).1 := by
      have hsol := hz₁_sol (Fin.castAdd b₁ i)
      dsimp only [g₁, β₁, b₁_vec] at hsol
      rw [Fin.append_left, Fin.append_left, ← hW₁_fst i] at hsol
      exact hsol
    choose β_dem hβ_dem using fun i : Fin d₁ =>
      exists_w2V_eq_of_asEq_fst p (x := w2Eval (W₁ i) z₁) (y := ξ₁ i) (hW₁_z1_fst i)
    let ξ₂_rem : Fin d₂ → W2 L := fun j => w2Sub p (ξ₂ j) (w2Eval (W₂ j) z₁)
    let γ_new : Fin (b₂ + d₁) → L :=
      Fin.append (fun l => γ₂ l - (H₂ l).eval z₁) β_dem
    -- Invoke strong IH on `2 * d₂ + (b₂ + d₁) < N`!
    have hlen_lt : 2 * d₂ + (b₂ + d₁) < N := by omega
    obtain ⟨δ₂, hδ₂_gt, hδ₂_W₂, hδ₂_Hnew⟩ :=
      ih (2 * d₂ + (b₂ + d₁)) hlen_lt d₂ (b₂ + d₁) rfl W₂_sh H_new σ₁ hW₂_sh_0 hH_new_0 hnew_bot ξ₂_rem γ_new
    -- Combine `Z := z₁ + δ₂`!
    have hσ₁_gt_z₁ : addVal v z₁ < σ₁ := by
      have hK1r : (1 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK₁_ge1
      dsimp only [σ₁, ε']; nlinarith
    obtain ⟨hZ_ne, hZ_val⟩ := addVal_add_eq_of_hasValGt v hz₁_ne (hasValGt_mono v hσ₁_gt_z₁.le hδ₂_gt)
    have hZ_gt : HasValGt v (z₁ + δ₂) σ := by
      right; rw [hZ_val]
      have h1 : ε < τ₁ - σ := hε_lt.trans_le (min_le_left _ _)
      linarith
    -- Verify `(W₁, W₂)` at `z₁ + δ₂`!
    have hW₁_sol (i : Fin d₁) : W2Eq p (w2Eval (W₁ i) (z₁ + δ₂)) (ξ₁ i) := by
      have hcol_sh : IsCollapsedAt v p (w2Shift (W₁ i) z₁).1 σ₁ := by
        have heq : (w2Shift (W₁ i) z₁).1 = shiftPoly (g₁ (Fin.castAdd b₁ i)) z₁ := by
          dsimp only [w2Shift, g₁, b₁_vec]; rw [Fin.append_left, hW₁_fst]
        rw [heq]; exact hg₁_frozen (Fin.castAdd b₁ i)
      have hsec := w2Sub_zero_eq_V_secondary v p hHensel hcol_sh hδ₂_gt
      have hev_z : w2Eval (w2Shift (W₁ i) z₁) δ₂ = w2Eval (W₁ i) (z₁ + δ₂) := by
        apply Prod.ext <;> simp [w2Eval, w2Shift, shiftPoly_eval]
      have hev_0 : w2Eval (w2Shift (W₁ i) z₁) 0 = w2Eval (W₁ i) z₁ := by
        apply Prod.ext <;> simp [w2Eval, w2Shift, shiftPoly_eval]
      rw [hev_z, hev_0] at hsec
      have hdem := hδ₂_Hnew (Fin.natAdd b₂ i)
      simp only [H_new, γ_new, Fin.append_right, H_dem] at hdem
      have hVeq : W2Eq p (w2V ((w2SecondaryPoly p (w2Shift (W₁ i) z₁)).eval δ₂)) (w2V (β_dem i)) := by
        rw [w2Eq_V_iff]; exact hdem
      have hdiff_eq := w2Eq_trans p (w2Eq_trans p hsec hVeq) (w2Eq_symm p (hβ_dem i))
      have hadd := w2Eq_add p hdiff_eq (w2Eq_refl p (w2Eval (W₁ i) z₁))
      simpa [w2Sub_add_cancel] using hadd
    have hW₂_sol (j : Fin d₂) : W2Eq p (w2Eval (W₂ j) (z₁ + δ₂)) (ξ₂ j) := by
      have hj := hδ₂_W₂ j
      have hev : w2Eval (W₂_sh j) δ₂ = w2Sub p (w2Eval (W₂ j) (z₁ + δ₂)) (w2Eval (W₂ j) z₁) := by
        have hm := w2Map_sub p (Polynomial.evalRingHom δ₂) (w2Shift (W₂ j) z₁)
          (Polynomial.C ((W₂ j).1.eval z₁), Polynomial.C ((W₂ j).2.eval z₁))
        have h1 : w2Map (Polynomial.evalRingHom δ₂) (w2Shift (W₂ j) z₁) = w2Eval (W₂ j) (z₁ + δ₂) := by
          apply Prod.ext <;> simp [w2Map, w2Shift, w2Eval, shiftPoly_eval]
        have h2 : w2Map (Polynomial.evalRingHom δ₂)
            (Polynomial.C ((W₂ j).1.eval z₁), Polynomial.C ((W₂ j).2.eval z₁)) = w2Eval (W₂ j) z₁ := by
          apply Prod.ext <;> simp [w2Map, w2Eval]
        change w2Map (Polynomial.evalRingHom δ₂) (W₂_sh j) = _
        dsimp only [W₂_sh]; rw [hm, h1, h2]
      rw [hev] at hj
      have hadd := w2Eq_add p hj (w2Eq_refl p (w2Eval (W₂ j) z₁))
      simpa [ξ₂_rem, w2Sub_add_cancel] using hadd
    -- Reconstruct `W'` (hence `W`) from `(W₁, W₂)`!
    have hW'_sol : ∀ k : Fin d, W2Eq p (w2Eval (W' k) (z₁ + δ₂)) (ξ k) :=
      reconstruct_w2_from_fp_split p a₁ a₂ hspan_A W' ξ (z₁ + δ₂) hW₁_sol hW₂_sol
    -- Reconstruct `H` from `(H₁, H₂)` AND `W'.1`!
    have hH₁_sol (j : Fin b₁) : ASEq p ((H₁ j).eval (z₁ + δ₂)) (γ₁ j) := by
      have hfr := isCollapsedAt_eval_asEq v p hHensel (hg₁_frozen (Fin.natAdd d₁ j)) hδ₂_gt
      simp only [shiftPoly_eval, add_zero, g₁, b₁_vec, Fin.append_right, ← hH₁_eq] at hfr
      have hsol := hz₁_sol (Fin.natAdd d₁ j)
      simp only [g₁, β₁, b₁_vec, Fin.append_right, ← hH₁_eq] at hsol
      exact asEq_trans p hfr hsol
    have hH₂_sol (l : Fin b₂) : ASEq p ((H₂ l).eval (z₁ + δ₂)) (γ₂ l) := by
      have hl := hδ₂_Hnew (Fin.castAdd d₁ l)
      simp only [H_new, γ_new, Fin.append_left, H₂_sh, Polynomial.eval_sub, Polynomial.eval_C,
        shiftPoly_eval] at hl
      have hadd := asEq_add p hl (asEq_refl p ((H₂ l).eval z₁))
      simpa using hadd
    have hH₁_v (j : Fin b₁) : ASEq p ((linComb p H (v₁ j)).eval (z₁ + δ₂))
        (∑ s : Fin b, zcast p (v₁ j s) * γ s) := by
      have hsum_F : ASEq p ((linComb p (fun i => (W' i).1) (u₁ j)).eval (z₁ + δ₂))
          (∑ i : Fin d, zcast p (u₁ j i) * (ξ i).1) := by
        rw [linComb_eval]
        exact asEq_sum p Finset.univ _ _ fun i _ => asEq_zcast_mul p (u₁ j i) (w2Eq_fst p (hW'_sol i))
      have hj := hH₁_sol j
      dsimp only [H₁, γ₁] at hj
      rw [Polynomial.eval_add] at hj
      have hsub := asEq_sub p hj hsum_F
      simpa using hsub
    have hH_sol : ∀ r : Fin b, ASEq p ((H r).eval (z₁ + δ₂)) (γ r) :=
      reconstruct_as_from_split p v₁ v₂ hspan_B H γ (z₁ + δ₂) hH₁_v hH₂_sol
    exact ⟨z₁ + δ₂, hZ_gt, fun i => w2Eq_trans p (w2ReduceFst_eq_eval p (W i) (z₁ + δ₂)) (hW'_sol i), hH_sol⟩

end W2MultiRowSurjective

/-! ### Section 6: Main Theorems — Exact Coupled `W_2` Image Theorem & Single-Row Trichotomy -/

section MainTheorems

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]

/-- **MAIN THEOREM (OPTION A — Full Survival of Coupled `W_2` Coset Image over Perfect `L`):**
Over ANY perfect rank-1 valued field `(L, v)` of characteristic `p` with `𝔪_L ⊆ ℘_1(L)` and
nontrivial valuation (covering both `𝔽_q((t))^perf` and `\widehat{𝔽_q((t))^perf}`), the joint image
of `m` arbitrary coupled polynomial length-2 Witt rows `W_1(x), ..., W_m(x) ∈ W_2(L[X])` on an open
ball `B°(x₀, r)` in `(W_2(L) / ℘_2(W_2(L)))^m` is **EXACTLY** the `ℤ/p^2ℤ`-submodule coset cut out by
`w2CollapsedSubmodule v p (fun i => w2Shift (W i) x₀) r`! -/
theorem exact_coupled_W2_image
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {m : ℕ} (W : Fin m → W2 (Polynomial L)) (x₀ : L) (r : ℝ) (ξ : Fin m → W2 L) :
    (∃ x : L, HasValGt v (x - x₀) r ∧ ∀ i : Fin m, W2Eq p (w2Eval (W i) x) (ξ i)) ↔
    (∀ c ∈ w2CollapsedSubmodule v p (fun i => w2Shift (W i) x₀) r,
      W2Eq p (w2LinComb p (fun i => w2Eval (W i) x₀) c) (w2LinComb p ξ c)) := by
  classical
  constructor
  · rintro ⟨x, hx, hsol⟩ c hc
    have hcon := coupled_W2_submodule_constraint v p hHensel W x₀ r hx hc
    have hξ : W2Eq p (w2LinComb p (fun i => w2Eval (W i) x) c) (w2LinComb p ξ c) := by
      unfold w2LinComb
      exact w2Eq_finSum p fun i => w2Eq_zsmul p (c i) (hsol i)
    exact w2Eq_trans p (w2Eq_symm p hcon) hξ
  · intro haff
    let W_sh : Fin m → W2 (Polynomial L) := fun i => w2Shift (W i) x₀
    let V := w2CollapsedSubmodule v p W_sh r
    obtain ⟨a, b, d, eC, eB, eA, _, heC_V, heB_pV, hspan, hmem_iff⟩ :=
      zmod_psq_submodule_split p V
    -- Define Block A (`d` free rows vanishing at 0) and Block B (`b` pure `V`-rows vanishing at 0)!
    let rawA : Fin d → W2 (Polynomial L) := fun k => w2LinComb p W_sh (eA k)
    let rawB : Fin b → W2 (Polynomial L) := fun j => w2LinComb p W_sh (eB j)
    let W_A : Fin d → W2 (Polynomial L) := fun k =>
      w2Sub p (rawA k) (Polynomial.C ((rawA k).1.eval 0), Polynomial.C ((rawA k).2.eval 0))
    let H_B : Fin b → Polynomial L := fun j => w2SecondaryPoly p (rawB j)
    have hWA_0 (k : Fin d) : w2Eval (W_A k) 0 = (0, 0) := by
      have hm := w2Map_sub p (Polynomial.evalRingHom (0 : L)) (rawA k)
        (Polynomial.C ((rawA k).1.eval 0), Polynomial.C ((rawA k).2.eval 0))
      change w2Map (Polynomial.evalRingHom (0 : L)) (W_A k) = (0, 0)
      dsimp only [W_A]; rw [hm]
      have hC : w2Map (Polynomial.evalRingHom (0 : L))
          (Polynomial.C ((rawA k).1.eval 0), Polynomial.C ((rawA k).2.eval 0)) = w2Eval (rawA k) 0 := by
        apply Prod.ext <;> simp [w2Map, w2Eval]
      rw [hC]; exact w2Sub_self p _
    have hHB_0 (j : Fin b) : (H_B j).eval 0 = 0 := w2SecondaryPoly_eval_zero p (rawB j)
    have hrawB_col (j : Fin b) : IsCollapsedAt v p (rawB j).1 r := by
      have hpV : (p : ZMod (p ^ 2)) • eB j ∈ V := heB_pV j
      change IsW2CollapsedAt v p (w2LinComb p W_sh ((p : ZMod (p ^ 2)) • eB j)) r at hpV
      rw [w2LinComb_smul, isW2CollapsedAt_p_smul_iff] at hpV
      exact hpV
    -- Verify `(W_A.1, H_B)` is jointly `W_1`-non-resonant at `r`!
    have hbot : collapsedSubspace v p (Fin.append (fun k => (W_A k).1) H_B) r = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro c hc
      let μ : Fin d → ZMod p := fun k => c (Fin.castAdd b k)
      let lam : Fin b → ZMod p := fun j => c (Fin.natAdd d j)
      have hcol_split : IsCollapsedAt v p (linComb p H_B lam + linComb p (fun k => (W_A k).1) μ) r := by
        have hcomb : linComb p (Fin.append (fun k => (W_A k).1) H_B) c =
            linComb p H_B lam + linComb p (fun k => (W_A k).1) μ := by
          unfold linComb; rw [Fin.sum_univ_add, add_comm]
          congr 1
          · refine Finset.sum_congr rfl fun j _ => by simp [lam]
          · refine Finset.sum_congr rfl fun k _ => by simp [μ]
        rw [← hcomb]; exact hc
      -- Rewrite via `isCollapsedAt_w2SecondaryPoly_linComb_iff`!
      rw [isCollapsedAt_w2SecondaryPoly_linComb_iff v p rawB hrawB_col lam _] at hcol_split
      -- Build `v_comb := ∑ j, liftP (lam j) • eB j + ∑ k, (p * liftP (μ k)) • eA k` and prove `v_comb ∈ V`!
      let cB : Fin b → ZMod (p ^ 2) := fun j => liftP p (lam j)
      let cA : Fin d → ZMod (p ^ 2) := fun k => (p : ZMod (p ^ 2)) * liftP p (μ k)
      have hv_in : (∑ j : Fin b, cB j • eB j + ∑ k : Fin d, cA k • eA k) ∈ V := by
        change IsW2CollapsedAt v p (w2LinComb p W_sh (∑ j : Fin b, cB j • eB j + ∑ k : Fin d, cA k • eA k)) r
        rw [w2LinComb_add, ← w2LinComb_comp_sum, ← w2LinComb_comp_sum]
        set B_comb := w2LinComb p rawB cB
        set A_comb := w2LinComb p rawA cA
        -- Note `A_comb = w2V (∑ k, zcast (μ k) * (rawA k).1 ^ p)`!
        have hA_comb_V : A_comb = w2V (∑ k : Fin d, (zcast p (μ k) : Polynomial L) * (rawA k).1 ^ p) := by
          dsimp only [A_comb, cA]; unfold w2LinComb
          have hterm (k : Fin d) : w2Zsmul p ((p : ZMod (p ^ 2)) * liftP p (μ k)) (rawA k) =
              w2V ((zcast p (μ k) : Polynomial L) * (rawA k).1 ^ p) := by
            rw [mul_comm, w2Zsmul_mul, w2Zsmul_p]
            change w2Zsmul p (liftP p (μ k)) (w2V ((rawA k).1 ^ p)) = _
            rw [w2Zsmul_V, modP_liftP]
          simp_rw [hterm, w2FinSum_V]
        have hB_fst_col : IsCollapsedAt v p B_comb.1 r := by
          dsimp only [B_comb]; rw [w2LinComb_fst]
          have hrew : (∑ j : Fin b, (zcast p (modP p (cB j)) : Polynomial L) * (rawB j).1) =
              linComb p (fun j => (rawB j).1) lam := by
            unfold linComb; refine Finset.sum_congr rfl fun j _ => by
              dsimp only [cB]; rw [modP_liftP]
              have hzc : (zcast p (lam j) : Polynomial L) = Polynomial.C (zcast p (lam j) : L) := by
                rw [← ZMod.natCast_zmod_val (lam j), zcast_natCast, zcast_natCast, map_natCast]
              rw [hzc]
          rw [hrew]
          have hsum_col : ∀ {s : Finset (Fin b)} {g : Fin b → Polynomial L},
              (∀ j ∈ s, IsCollapsedAt v p (g j) r) → IsCollapsedAt v p (∑ j ∈ s, g j) r := by
            intro s g hg; induction s using Finset.induction_on with
            | empty => simpa using isCollapsedAt_zero v p r
            | insert x s hx ih =>
              rw [Finset.sum_insert hx]
              exact isCollapsedAt_add v p (hg x (Finset.mem_insert_self x s))
                (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))
          unfold linComb; apply hsum_col; intro j _
          exact isCollapsedAt_zcast_smul v p (lam j) (hrawB_col j)
        rw [hA_comb_V, w2Add_V]
        refine ⟨hB_fst_col, ?_⟩
        -- Secondary poly of `(B_comb.1, B_comb.2 + S)` equals `w2SecondaryPoly B_comb + (S - C (S.eval 0))`!
        set S_poly : Polynomial L := ∑ k : Fin d, (zcast p (μ k) : Polynomial L) * (rawA k).1 ^ p
        have hsec_add : w2SecondaryPoly p (B_comb.1, B_comb.2 + S_poly) =
            w2SecondaryPoly p B_comb + (S_poly - Polynomial.C (S_poly.eval 0)) := by
          unfold w2SecondaryPoly w2ReduceFst
          dsimp only
          rw [w2Sub_eq_delta, w2Sub_eq_delta]
          simp only [Polynomial.eval_add, map_add]; ring
        rw [hsec_add]
        -- Show `(S_poly - C (S_poly.eval 0)) - linComb W_A.1 μ ∈ InWP p`!
        have hwp_S : InWP p (S_poly - Polynomial.C (S_poly.eval 0) - linComb p (fun k => (W_A k).1) μ) := by
          have hW_A1 (k : Fin d) : (W_A k).1 = (rawA k).1 - Polynomial.C ((rawA k).1.eval 0) := by
            dsimp only [W_A]; rw [w2Sub_eq_delta]
          have heq : S_poly - Polynomial.C (S_poly.eval 0) - linComb p (fun k => (W_A k).1) μ =
              ∑ k : Fin d, (zcast p (μ k) : Polynomial L) *
                wp p ((rawA k).1 - Polynomial.C ((rawA k).1.eval 0)) := by
            dsimp only [S_poly]; unfold linComb
            have heval_sum : (∑ x : Fin d, (zcast p (μ x) : Polynomial L) * (rawA x).1 ^ p).eval 0 =
                ∑ x : Fin d, ((zcast p (μ x) : Polynomial L) * (rawA x).1 ^ p).eval 0 :=
              map_sum (Polynomial.evalRingHom (0 : L)) _ _
            rw [heval_sum, map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hzc : (zcast p (μ k) : Polynomial L) = Polynomial.C (zcast p (μ k) : L) := by
              rw [← ZMod.natCast_zmod_val (μ k), zcast_natCast, zcast_natCast, map_natCast]
            dsimp only
            rw [hW_A1 k, hzc, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
              map_mul, map_pow, wp, sub_pow_char, ← map_pow]; ring
          rw [heq]; apply inWP_sum; intro k _
          exact inWP_zcast_mul p (μ k) ⟨_, rfl⟩
        exact isCollapsedAt_of_asEq_poly v p (by
          have heq : (w2SecondaryPoly p B_comb + (S_poly - Polynomial.C (S_poly.eval 0))) -
              (w2SecondaryPoly p B_comb + linComb p (fun k => (W_A k).1) μ) =
              S_poly - Polynomial.C (S_poly.eval 0) - linComb p (fun k => (W_A k).1) μ := by ring
          rw [heq]; exact hwp_S) hcol_split
      obtain ⟨hB0, hA0⟩ := (hmem_iff cB cA).mp hv_in
      have hlam0 : lam = 0 := funext fun j => by
        have hj := hB0 j; dsimp only [cB] at hj; rwa [modP_liftP] at hj
      have hμ0 : μ = 0 := funext fun k => by
        have hk := hA0 k; dsimp only [cA, liftP] at hk
        have hdvd : p ^ 2 ∣ p * (μ k).val := by
          rw [← Nat.cast_mul] at hk
          exact (ZMod.natCast_eq_zero_iff (p * (μ k).val) (p ^ 2)).mp hk
        have hdvd_p : p ∣ (μ k).val := by
          rw [sq] at hdvd; exact (Nat.mul_dvd_mul_iff_left (Fact.out : p.Prime).pos).mp hdvd
        have hlt : (μ k).val < p := (μ k).val_lt
        have h0 : (μ k).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_p hlt
        rw [← ZMod.natCast_zmod_val (μ k), h0, Nat.cast_zero]; rfl
      ext r; refine Fin.addCases (fun k => congrFun hμ0 k) (fun j => congrFun hlam0 j) r
    -- Prepare targets for `(W_A, H_B)`!
    have hraw_eval0 (c : Fin m → ZMod (p ^ 2)) :
        w2Eval (w2LinComb p W_sh c) 0 = w2LinComb p (fun i => w2Eval (W i) x₀) c := by
      have hm := w2LinComb_map p (Polynomial.evalRingHom (0 : L)) W_sh c
      have hsh0 (i : Fin m) : w2Map (Polynomial.evalRingHom (0 : L)) (W_sh i) = w2Eval (W i) x₀ := by
        apply Prod.ext <;> simp [w2Map, W_sh, w2Shift, w2Eval, shiftPoly_eval]
      change w2Map (Polynomial.evalRingHom (0 : L)) _ = _; rw [hm]; simp_rw [hsh0]
    let ξ_A : Fin d → W2 L := fun k => w2Sub p (w2LinComb p ξ (eA k)) (w2Eval (rawA k) 0)
    have hB_fst_eq (j : Fin b) : ASEq p (w2Eval (rawB j) 0).1 (w2LinComb p ξ (eB j)).1 := by
      have hp_aff := haff ((p : ZMod (p ^ 2)) • eB j) (heB_pV j)
      rw [w2LinComb_smul, w2LinComb_smul] at hp_aff
      have h1 := w2Eq_trans p (w2Eq_symm p (w2Eq_zsmul_p p _ _))
        (w2Eq_trans p hp_aff (w2Eq_zsmul_p p _ _))
      rw [w2Eq_V_iff] at h1
      change ASEq p (w2Eval (w2LinComb p W_sh (eB j)) 0).1 (w2LinComb p ξ (eB j)).1
      rw [hraw_eval0]
      exact h1
    choose γ_B hγ_B using fun j : Fin b => exists_w2V_eq_of_asEq_fst p (hB_fst_eq j)
    -- Apply `nonresonant_W2_zero_ball_surjective`!
    obtain ⟨z, hz_gt, hz_A, hz_B⟩ :=
      nonresonant_W2_zero_ball_surjective v p hHensel hNontriv (2 * d + b) d b rfl W_A H_B r hWA_0 hHB_0 hbot ξ_A γ_B
    refine ⟨x₀ + z, by simpa using hz_gt, fun k => ?_⟩
    -- Reconstruct `W k` at `x₀ + z` from `(eC, eB, eA)`!
    have hraw_eval_z (c : Fin m → ZMod (p ^ 2)) :
        w2Eval (w2LinComb p W_sh c) z = w2LinComb p (fun i => w2Eval (W i) (x₀ + z)) c := by
      have hm := w2LinComb_map p (Polynomial.evalRingHom z) W_sh c
      have hshz (i : Fin m) : w2Map (Polynomial.evalRingHom z) (W_sh i) = w2Eval (W i) (x₀ + z) := by
        apply Prod.ext <;> simp [w2Map, W_sh, w2Shift, w2Eval, shiftPoly_eval]
      change w2Map (Polynomial.evalRingHom z) _ = _; rw [hm]; simp_rw [hshz]
    have hC_sol (i : Fin a) :
        W2Eq p (w2LinComb p (fun r => w2Eval (W r) (x₀ + z)) (eC i)) (w2LinComb p ξ (eC i)) := by
      have hcon := coupled_W2_submodule_constraint v p hHensel W x₀ r (x := x₀ + z) (by simpa using hz_gt) (heC_V i)
      exact w2Eq_trans p hcon (haff (eC i) (heC_V i))
    have hB_sol (j : Fin b) :
        W2Eq p (w2LinComb p (fun r => w2Eval (W r) (x₀ + z)) (eB j)) (w2LinComb p ξ (eB j)) := by
      have hsec := w2Sub_zero_eq_V_secondary v p hHensel (hrawB_col j) hz_gt
      have hVeq : W2Eq p (w2V ((H_B j).eval z)) (w2V (γ_B j)) := by rw [w2Eq_V_iff]; exact hz_B j
      have hdiff := w2Eq_trans p (w2Eq_trans p hsec hVeq) (w2Eq_symm p (hγ_B j))
      have hadd := w2Eq_add p hdiff (w2Eq_refl p (w2Eval (rawB j) 0))
      rw [w2Sub_add_cancel, w2Sub_add_cancel] at hadd
      simpa [rawB, hraw_eval_z] using hadd
    have hA_sol (k' : Fin d) :
        W2Eq p (w2LinComb p (fun r => w2Eval (W r) (x₀ + z)) (eA k')) (w2LinComb p ξ (eA k')) := by
      have hk' := hz_A k'
      have hev : w2Eval (W_A k') z = w2Sub p (w2Eval (rawA k') z) (w2Eval (rawA k') 0) := by
        have hm := w2Map_sub p (Polynomial.evalRingHom z) (rawA k')
          (Polynomial.C ((rawA k').1.eval 0), Polynomial.C ((rawA k').2.eval 0))
        have hC : w2Map (Polynomial.evalRingHom z)
            (Polynomial.C ((rawA k').1.eval 0), Polynomial.C ((rawA k').2.eval 0)) = w2Eval (rawA k') 0 := by
          apply Prod.ext <;> simp [w2Map, w2Eval]
        change w2Map (Polynomial.evalRingHom z) (W_A k') = _; dsimp only [W_A]; rw [hm, hC]; rfl
      rw [hev] at hk'
      have hadd := w2Eq_add p hk' (w2Eq_refl p (w2Eval (rawA k') 0))
      rw [w2Sub_add_cancel] at hadd
      simpa [ξ_A, rawA, hraw_eval_z, w2Sub_add_cancel] using hadd
    let ek : Fin m → ZMod (p ^ 2) := fun r => if r = k then 1 else 0
    obtain ⟨cC, cB, cA, hek⟩ := hspan ek
    have hlin_eval (Y : Fin m → W2 L) : w2LinComb p Y ek = Y k := by
      unfold w2LinComb
      have h1 : (fun r : Fin m => w2Zsmul p (ek r) (Y r)) = fun r => if r = k then Y k else (0, 0) :=
        funext fun r => by
          dsimp only [ek]; by_cases hr : r = k
          · subst hr; simp [w2Zsmul_one]
          · simp [hr, w2Zsmul_zero]
      rw [h1, w2FinSum_single]
    rw [← hlin_eval (fun r => w2Eval (W r) (x₀ + z)), ← hlin_eval ξ, hek,
      w2LinComb_add, w2LinComb_add, w2LinComb_add, w2LinComb_add,
      ← w2LinComb_comp_sum, ← w2LinComb_comp_sum, ← w2LinComb_comp_sum,
      ← w2LinComb_comp_sum, ← w2LinComb_comp_sum, ← w2LinComb_comp_sum]
    exact w2Eq_add p
      (w2Eq_add p
        (w2Eq_finSum p fun i => w2Eq_zsmul p (cC i) (hC_sol i))
        (w2Eq_finSum p fun j => w2Eq_zsmul p (cB j) (hB_sol j)))
      (w2Eq_finSum p fun k' => w2Eq_zsmul p (cA k') (hA_sol k'))

/-- **Corollary 1 (Non-Resonant Simultaneous `W_2` Surjectivity):**
Whenever `w2CollapsedSubmodule v p (fun i => w2Shift (W i) x₀) r = ⊥`, EVERY target tuple
`ξ : Fin m → W2 L` is simultaneously realized modulo `℘_2(W_2(L))` by ONE shared witness
`x ∈ B°(x₀, r)`! -/
theorem nonresonant_coupled_W2_surjective
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {m : ℕ} (W : Fin m → W2 (Polynomial L)) (x₀ : L) (r : ℝ)
    (hnonres : w2CollapsedSubmodule v p (fun i => w2Shift (W i) x₀) r = ⊥)
    (ξ : Fin m → W2 L) :
    ∃ x : L, HasValGt v (x - x₀) r ∧ ∀ i : Fin m, W2Eq p (w2Eval (W i) x) (ξ i) := by
  rw [exact_coupled_W2_image v p hHensel hNontriv]
  intro c hc
  rw [hnonres, Submodule.mem_bot] at hc
  subst hc
  rw [w2LinComb_zero, w2LinComb_zero]
  exact w2Eq_refl p _

/-- **Corollary 2 (Exact Single-Row `W_2` Trichotomy at `m = 1`):**
For ANY single polynomial Witt vector `w = (f, g) ∈ W_2(L[X])` on `B°(x₀, r)`:
1. If `¬ IsCollapsedAt v p (shiftPoly f x₀) r`: **FULL SURJECTIVITY** onto `W_2(L) / ℘_2(W_2(L))`!
2. If `IsCollapsedAt v p (shiftPoly f x₀) r` and `¬ IsCollapsedAt v p (w2SecondaryPoly p (w2Shift w x₀)) r`:
   **EXACT `V`-COSET** — `ξ` is attained iff `ASEq p (f.eval x₀) ξ.1`!
3. If `IsW2CollapsedAt v p (w2Shift w x₀) r`: **SINGLETON** — `ξ` is attained iff
   `W2Eq p (w2Eval w x₀) ξ`! -/
theorem single_row_W2_trichotomy
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (w : W2 (Polynomial L)) (x₀ : L) (r : ℝ) (ξ : W2 L) :
    (∃ x : L, HasValGt v (x - x₀) r ∧ W2Eq p (w2Eval w x) ξ) ↔
    (¬ IsCollapsedAt v p (shiftPoly w.1 x₀) r ∨
      (¬ IsCollapsedAt v p (w2SecondaryPoly p (w2Shift w x₀)) r ∧ ASEq p (w.1.eval x₀) ξ.1) ∨
      W2Eq p (w2Eval w x₀) ξ) := by
  have h1 := exact_coupled_W2_image v p hHensel hNontriv (m := 1) (fun _ => w) x₀ r (fun _ => ξ)
  simp only [Fin.forall_fin_one] at h1
  rw [h1]
  have hlin1 (Y : W2 L) (c : Fin 1 → ZMod (p ^ 2)) :
      w2LinComb p (fun _ : Fin 1 => Y) c = w2Zsmul p (c 0) Y := by
    unfold w2LinComb; rw [w2FinSum, w2FinSum, w2Add_zero]
  have hlin1_poly (c : Fin 1 → ZMod (p ^ 2)) :
      w2LinComb p (fun _ : Fin 1 => w2Shift w x₀) c = w2Zsmul p (c 0) (w2Shift w x₀) := by
    unfold w2LinComb; rw [w2FinSum, w2FinSum, w2Add_zero]
  by_cases hfst : IsCollapsedAt v p (shiftPoly w.1 x₀) r
  · by_cases hsnd : IsCollapsedAt v p (w2SecondaryPoly p (w2Shift w x₀)) r
    · -- Case 3: Singleton!
      simp only [hfst, hsnd, not_true_eq_false, false_and, false_or]
      constructor
      · intro hall
        have h1mem : (fun _ : Fin 1 => (1 : ZMod (p ^ 2))) ∈
            w2CollapsedSubmodule v p (fun _ : Fin 1 => w2Shift w x₀) r := by
          change IsW2CollapsedAt v p (w2LinComb p (fun _ : Fin 1 => w2Shift w x₀) (fun _ => 1)) r
          rw [hlin1_poly, w2Zsmul_one]; exact ⟨hfst, hsnd⟩
        have h := hall (fun _ => 1) h1mem
        rwa [hlin1, hlin1, w2Zsmul_one, w2Zsmul_one] at h
      · intro heq c _
        rw [hlin1, hlin1]; exact w2Eq_zsmul p (c 0) heq
    · -- Case 2: Exact V-coset (`ASEq p (w.1.eval x₀) ξ.1`)!
      simp only [hfst, hsnd, not_true_eq_false, not_false_eq_true, true_and, false_or]
      constructor
      · intro hall
        left
        have hpmem : (fun _ : Fin 1 => (p : ZMod (p ^ 2))) ∈
            w2CollapsedSubmodule v p (fun _ : Fin 1 => w2Shift w x₀) r := by
          change IsW2CollapsedAt v p (w2LinComb p (fun _ : Fin 1 => w2Shift w x₀) (fun _ => p)) r
          rw [hlin1_poly, isW2CollapsedAt_p_smul_iff]; exact hfst
        have hp_eq := hall (fun _ => p) hpmem
        rw [hlin1, hlin1] at hp_eq
        have hV := w2Eq_trans p (w2Eq_symm p (w2Eq_zsmul_p p _ _))
          (w2Eq_trans p hp_eq (w2Eq_zsmul_p p _ _))
        rw [w2Eq_V_iff] at hV; exact hV
      · rintro (hfas | hw2eq)
        · intro c hc
          change IsW2CollapsedAt v p (w2LinComb p (fun _ : Fin 1 => w2Shift w x₀) c) r at hc
          rw [hlin1_poly] at hc
          have hmod0 : modP p (c 0) = 0 := by
            by_contra hne
            -- Then `c 0` is a unit in `ZMod (p^2)`! Multiply by `inv` to get `w2Shift w x₀` collapsed!
            let u_inv : ZMod (p ^ 2) := liftP p (modP p (c 0))⁻¹
            have hmod_prod : modP p (u_inv * c 0) = 1 := by
              rw [map_mul, modP_liftP, inv_mul_cancel₀ hne]
            -- Write `u_inv * c 0 = 1 + p * liftP b` so `(1 - p * liftP b) * (u_inv * c 0) = 1`!
            obtain ⟨b, hb⟩ := (modP_eq_zero_iff p (u_inv * c 0 - 1)).mp (by rw [map_sub, hmod_prod, map_one, sub_self])
            let inv_c : ZMod (p ^ 2) := (1 - (p : ZMod (p ^ 2)) * liftP p b) * u_inv
            have hinv_mul : inv_c * c 0 = 1 := by
              have h1 : u_inv * c 0 = 1 + (p : ZMod (p ^ 2)) * liftP p b := by linear_combination hb
              dsimp only [inv_c]; rw [mul_assoc, h1]
              have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
                rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
              calc (1 - (p : ZMod (p ^ 2)) * liftP p b) * (1 + (p : ZMod (p ^ 2)) * liftP p b)
                  = 1 - ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * (liftP p b * liftP p b) := by ring
                _ = 1 := by rw [hp2, zero_mul, sub_zero]
            have hcol1 := isW2CollapsedAt_zsmul v p inv_c hc
            rw [← w2Zsmul_mul, hinv_mul, w2Zsmul_one] at hcol1
            exact hsnd hcol1.2
          obtain ⟨b, hb⟩ := (modP_eq_zero_iff p (c 0)).mp hmod0
          rw [hlin1, hlin1, hb, mul_comm, w2Zsmul_mul, w2Zsmul_mul]
          apply w2Eq_zsmul
          exact w2Eq_trans p (w2Eq_zsmul_p p _ _)
            (w2Eq_trans p ((w2Eq_V_iff p _ _).mpr hfas) (w2Eq_symm p (w2Eq_zsmul_p p _ _)))
        · intro c _; rw [hlin1, hlin1]; exact w2Eq_zsmul p (c 0) hw2eq
  · -- Case 1: Full surjectivity!
    simp only [hfst, not_false_eq_true, true_or, iff_true]
    intro c hc
    change IsW2CollapsedAt v p (w2LinComb p (fun _ : Fin 1 => w2Shift w x₀) c) r at hc
    rw [hlin1_poly] at hc
    -- First show `modP p (c 0) = 0`, else `c 0` is a unit, contradicting `¬ hfst`!
    have hmod0 : modP p (c 0) = 0 := by
      by_contra hne
      let u_inv : ZMod (p ^ 2) := liftP p (modP p (c 0))⁻¹
      have hmod_prod : modP p (u_inv * c 0) = 1 := by rw [map_mul, modP_liftP, inv_mul_cancel₀ hne]
      obtain ⟨b, hb⟩ := (modP_eq_zero_iff p (u_inv * c 0 - 1)).mp (by rw [map_sub, hmod_prod, map_one, sub_self])
      let inv_c : ZMod (p ^ 2) := (1 - (p : ZMod (p ^ 2)) * liftP p b) * u_inv
      have hinv_mul : inv_c * c 0 = 1 := by
        have h1 : u_inv * c 0 = 1 + (p : ZMod (p ^ 2)) * liftP p b := by linear_combination hb
        dsimp only [inv_c]; rw [mul_assoc, h1]
        have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
          rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
        calc (1 - (p : ZMod (p ^ 2)) * liftP p b) * (1 + (p : ZMod (p ^ 2)) * liftP p b)
            = 1 - ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * (liftP p b * liftP p b) := by ring
          _ = 1 := by rw [hp2, zero_mul, sub_zero]
      have hcol1 := isW2CollapsedAt_zsmul v p inv_c hc
      rw [← w2Zsmul_mul, hinv_mul, w2Zsmul_one] at hcol1
      exact hfst hcol1.1
    obtain ⟨b, hb⟩ := (modP_eq_zero_iff p (c 0)).mp hmod0
    have hb0 : b = 0 := by
      by_contra hne
      have hcol1 := isW2CollapsedAt_zsmul v p (liftP p b⁻¹) hc
      rw [← w2Zsmul_mul, hb, ← mul_assoc, mul_comm (liftP p b⁻¹) (p : ZMod (p ^ 2)), mul_assoc] at hcol1
      have hmul1 : (p : ZMod (p ^ 2)) * (liftP p b⁻¹ * liftP p b) = (p : ZMod (p ^ 2)) := by
        have h1 := p_mul_eq_p_mul_of_modP_eq p (a := liftP p b⁻¹ * liftP p b) (b := 1)
          (by rw [map_mul, modP_liftP, modP_liftP, inv_mul_cancel₀ hne, map_one])
        simpa using h1
      rw [hmul1, isW2CollapsedAt_p_smul_iff] at hcol1
      exact hfst hcol1
    have hc0 : c 0 = 0 := by rw [hb, hb0]; simp [liftP]
    rw [hlin1, hlin1, hc0, w2Zsmul_zero, w2Zsmul_zero]
    exact w2Eq_refl p _

/-- **Explicit Shifted Critical Radius `ρ_2 > ρ_1` for `(a₀ + a₁ X, 0)`:**
When `v_add(a₀) < 0` and `a₁ ≠ 0`, the single-row first critical radius is `ρ₁ = -v_add(a₁)`,
while the secondary critical radius on `r ≥ ρ₁` is strictly larger:
`ρ₂ = -v_add(a₁) + (p - 1) * (-v_add(a₀)) > ρ₁`!
For `ρ₁ ≤ r < ρ₂`, `(a₀ + a₁ X, 0)` on `B°(0, r)` has image EQUAL to the exact `V`-coset
`[(a₀, 0)]_2 +_W V(L / ℘_1(L))`; for `r ≥ ρ₂`, it collapses to `{[(a₀, 0)]_2}`! -/
theorem single_row_shifted_critRadius
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {a₀ a₁ : L} (ha₀_ne : a₀ ≠ 0) (ha₀_neg : addVal v a₀ < 0) (ha₁_ne : a₁ ≠ 0)
    {r : ℝ} (hr_lo : -addVal v a₁ ≤ r) (ξ : W2 L) :
    let w : W2 (Polynomial L) := (Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X, 0)
    (r < -addVal v a₁ + ((p : ℝ) - 1) * (-addVal v a₀) →
      ((∃ x : L, HasValGt v x r ∧ W2Eq p (w2Eval w x) ξ) ↔ ASEq p a₀ ξ.1)) ∧
    (-addVal v a₁ + ((p : ℝ) - 1) * (-addVal v a₀) ≤ r →
      ((∃ x : L, HasValGt v x r ∧ W2Eq p (w2Eval w x) ξ) ↔ W2Eq p (a₀, 0) ξ)) := by
  intro w
  have hsh0 : w2Shift w 0 = w := by
    apply Prod.ext <;> (dsimp [w2Shift, shiftPoly]; simp)
  have hfst_col : IsCollapsedAt v p (shiftPoly w.1 0) r := by
    have hsh1 : shiftPoly w.1 0 = w.1 := by dsimp [shiftPoly]; simp
    rw [hsh1]
    apply isCollapsedAt_of_all_coeffs v p; intro j hj
    dsimp only [w]
    rw [Polynomial.coeff_add, Polynomial.coeff_C, ite_eq_right_iff.mpr (fun h => by omega), zero_add,
      Polynomial.coeff_C_mul, Polynomial.coeff_X]
    split_ifs with h1
    · subst h1; right; simp; linarith
    · rw [mul_zero]; exact hasValGe_zero v _
  -- Compute `w2SecondaryPoly p w = -wittS1 p (C a₀) (C a₁ * X)`!
  have hsec : w2SecondaryPoly p (w2Shift w 0) =
      -wittS1 p (Polynomial.C a₀) (Polynomial.C a₁ * Polynomial.X) := by
    rw [hsh0]; unfold w2SecondaryPoly w2ReduceFst
    have hw0 : (w.1.eval 0, w.2.eval 0) = (a₀, 0) := by simp [w]
    have hΔ : w2Sub p w (Polynomial.C (w.1.eval 0), Polynomial.C (w.2.eval 0)) =
        (Polynomial.C a₁ * Polynomial.X, -wittS1 p (Polynomial.C a₀) (Polynomial.C a₁ * Polynomial.X)) := by
      rw [w2Sub_eq_delta]
      have h1 : w.1 - Polynomial.C (w.1.eval 0) = Polynomial.C a₁ * Polynomial.X := by simp [w]
      have h2 : w.2 - Polynomial.C (w.2.eval 0) = 0 := by simp [w]
      have h3 : Polynomial.C (w.1.eval 0) = Polynomial.C a₀ := by simp [w]
      rw [h1, h2, h3, zero_sub]
    rw [hΔ]
    have hU0 : asReduceU p (Polynomial.C a₁ * Polynomial.X) = 0 := by
      have hmon : Polynomial.C a₁ * Polynomial.X = Polynomial.monomial 1 a₁ := by
        ext n; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_monomial, Finsupp.single_apply]
      rw [hmon]
      unfold asReduceU
      rw [Polynomial.support_monomial 1 ha₁_ne, Finset.sum_singleton,
        splitP_of_not_dvd p (Fact.out : p.Prime).not_dvd_one]
      simp
    dsimp only
    rw [hU0, wp_zero, wittS1_zero_right, wittS1_zero_right, add_zero, sub_zero]
  -- Exact collapse threshold of `H := -wittS1 p (C a₀) (C a₁ * X)`:
  have hH_col_iff : IsCollapsedAt v p (w2SecondaryPoly p (w2Shift w 0)) r ↔
      -addVal v a₁ + ((p : ℝ) - 1) * (-addVal v a₀) ≤ r := by
    rw [hsec]
    have hcoeff_m (m : ℕ) (hm1 : 1 ≤ m) (hmp : m < p) :
        (-wittS1 p (Polynomial.C a₀) (Polynomial.C a₁ * Polynomial.X)).coeff m =
          -(zcast p (wittCarryCoeff p (p - m)) * a₀ ^ (p - m) * a₁ ^ m) := by
      unfold wittS1; rw [Polynomial.coeff_neg, coeff_finset_sum]
      congr 1
      have hmem : p - m ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr (by omega)
      rw [Finset.sum_eq_single (p - m)]
      · have hzc : (zcast p (wittCarryCoeff p (p - m)) : Polynomial L) =
            Polynomial.C (zcast p (wittCarryCoeff p (p - m)) : L) := by
          rw [← ZMod.natCast_zmod_val (wittCarryCoeff p (p - m)), zcast_natCast, zcast_natCast, map_natCast]
        rw [hzc, show p - (p - m) = m by omega, mul_pow, ← mul_assoc, ← map_pow, ← map_pow, ← map_mul, ← map_mul,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left_iff.mpr fun h => absurd rfl h,
          mul_one]
      · intro k hk hne
        have hk_mem := Finset.mem_Ico.mp hk
        have hzc : (zcast p (wittCarryCoeff p k) : Polynomial L) =
            Polynomial.C (zcast p (wittCarryCoeff p k) : L) := by
          rw [← ZMod.natCast_zmod_val (wittCarryCoeff p k), zcast_natCast, zcast_natCast, map_natCast]
        rw [hzc, mul_pow, ← mul_assoc, ← map_pow, ← map_pow, ← map_mul, ← map_mul,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right_iff.mpr (fun h => by omega), mul_zero]
      · intro hnot; exact absurd hmem hnot
    have hdeg_lt : (-wittS1 p (Polynomial.C a₀) (Polynomial.C a₁ * Polynomial.X)).natDegree < p := by
      rw [Polynomial.natDegree_neg]; unfold wittS1
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨(Fact.out : p.Prime).pos, fun k hk => ?_⟩
      have hk_mem := Finset.mem_Ico.mp hk
      dsimp only [Function.comp_apply]
      have h1 : (zcast p (wittCarryCoeff p k) * Polynomial.C a₀ ^ k * (Polynomial.C a₁ * Polynomial.X) ^ (p - k)).natDegree ≤ p - k := by
        rw [mul_pow, ← mul_assoc]
        refine (Polynomial.natDegree_mul_le).trans ?_
        have hCdeg : (zcast p (wittCarryCoeff p k) * Polynomial.C a₀ ^ k * Polynomial.C a₁ ^ (p - k)).natDegree = 0 := by
          have hzc : (zcast p (wittCarryCoeff p k) : Polynomial L) = Polynomial.C (zcast p (wittCarryCoeff p k) : L) := by
            rw [← ZMod.natCast_zmod_val (wittCarryCoeff p k), zcast_natCast, zcast_natCast, map_natCast]
          rw [hzc, ← map_pow, ← map_pow, ← map_mul, ← map_mul, Polynomial.natDegree_C]
        rw [hCdeg, zero_add]; exact Polynomial.natDegree_X_pow_le (p - k)
      omega
    have hasr_id : asReduce p (-wittS1 p (Polynomial.C a₀) (Polynomial.C a₁ * Polynomial.X)) =
        -wittS1 p (Polynomial.C a₀) (Polynomial.C a₁ * Polynomial.X) := by
      set H := -wittS1 p (Polynomial.C a₀) (Polynomial.C a₁ * Polynomial.X)
      unfold asReduce
      conv_rhs => rw [H.as_sum_support]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn_lt : n < p := (Polynomial.le_natDegree_of_mem_supp n hn).trans_lt hdeg_lt
      by_cases hn0 : n = 0
      · subst hn0; simp [splitP_zero, frobInv_zero]
      · have hnd : ¬ p ∣ n := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn0) hn_lt
        rw [splitP_of_not_dvd p hnd, frobInv_zero]
    constructor
    · intro hcol
      have hge1 := hcol 1 le_rfl (Fact.out : p.Prime).not_dvd_one
      rw [hasr_id, hcoeff_m 1 le_rfl (Fact.out : p.Prime).one_lt] at hge1
      have hpm1 : wittCarryCoeff p (p - 1) = (-1 : ZMod p) := by
        unfold wittCarryCoeff
        have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
        rw [Nat.choose_symm (by omega), Nat.choose_one_right, Nat.div_self hp1]; simp
      rw [hpm1, zcast_neg, zcast_one, neg_one_mul, neg_mul, neg_neg, pow_one] at hge1
      have hne := mul_ne_zero (pow_ne_zero (p - 1) ha₀_ne) ha₁_ne
      have hval := hge1.resolve_left hne
      rw [addVal_mul v (pow_ne_zero (p - 1) ha₀_ne) ha₁_ne, addVal_pow v ha₀_ne (p - 1),
        Nat.cast_sub (Fact.out : p.Prime).pos] at hval
      simp only [Nat.cast_one, neg_mul, one_mul] at hval
      linarith
    · intro hr_ge j hj1 hnd
      rw [hasr_id]
      by_cases hjp : j < p
      · rw [hcoeff_m j hj1 hjp]
        apply hasValGe_neg
        have h1 := hasValGe_mul v (hasValGe_zcast v p (wittCarryCoeff p (p - j)))
          (hasValGe_pow v (Or.inr le_rfl : HasValGe v a₀ (addVal v a₀)) (p - j))
        have h2 := hasValGe_mul v h1 (hasValGe_pow v (Or.inr le_rfl : HasValGe v a₁ (addVal v a₁)) j)
        apply hasValGe_mono v _ h2
        rw [zero_add, Nat.cast_sub hjp.le]
        have hj1r : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        have hp2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
        have hneg_ge : (0 : ℝ) ≤ ((j : ℝ) - 1) * ((p : ℝ) - 1) * (-addVal v a₀) + ((j : ℝ) - 1) * (-addVal v a₀) := by
          have h1' : (0 : ℝ) ≤ (j : ℝ) - 1 := by linarith
          have h2' : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
          have h3' : (0 : ℝ) ≤ -addVal v a₀ := by linarith
          positivity
        nlinarith
      · have hgt : (-wittS1 p (Polynomial.C a₀) (Polynomial.C a₁ * Polynomial.X)).natDegree < j := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]; exact hasValGe_zero v _
  have htri := single_row_W2_trichotomy v p hHensel hNontriv w 0 r ξ
  have hw0 : w2Eval w 0 = (a₀, 0) := by apply Prod.ext <;> simp [w2Eval, w]
  have hw10 : w.1.eval 0 = a₀ := by simp [w]
  simp only [sub_zero, hw0, hw10, hfst_col, not_true_eq_false, false_or] at htri
  constructor
  · intro hr_lt
    have hnot : ¬ IsCollapsedAt v p (w2SecondaryPoly p (w2Shift w 0)) r := by
      rw [hH_col_iff]; linarith
    rw [htri]
    simp only [hnot, not_false_eq_true, true_and]
    exact ⟨fun h => h.elim id (fun hw2 => w2Eq_fst p hw2), Or.inl⟩
  · intro hr_ge
    have hcol : IsCollapsedAt v p (w2SecondaryPoly p (w2Shift w 0)) r := hH_col_iff.mpr hr_ge
    rw [htri]
    simp [hcol]

end MainTheorems

/-! ### Section 7: B. H. Neumann's Lemma & Mixed Positive/Negative Boolean `W_2`-Reduction -/

section MixedBooleanReduction

/-- **B. H. Neumann's Lemma (Abelian Group Case, 1954):**
No abelian group `A` is covered by finitely many cosets of infinite-index subgroups `H_1, ..., H_n`. -/
theorem bh_neumann_abelian_cosets {A : Type*} [AddCommGroup A] :
    ∀ (n : ℕ) (H : Fin n → AddSubgroup A),
      (∀ i : Fin n, ∀ s : Finset A, ∃ a : A, ∀ x ∈ s, a - x ∉ H i) →
      ∀ (C : Finset (A × Fin n)),
        ∃ a : A, ∀ q ∈ C, a - q.1 ∉ H q.2 := by
  intro n
  induction n with
  | zero =>
    intro H _ C
    exact ⟨0, fun q _ => q.2.elim0⟩
  | succ n ih =>
    intro H hinf C
    classical
    by_contra! hcov
    let C₀ : Finset (A × Fin (n + 1)) := C.filter (fun q => q.2 = 0)
    let C_rest : Finset (A × Fin n) :=
      C.biUnion fun q => Fin.cases ∅ (fun i => {(q.1, i)}) q.2
    have hmem_rest (g : A) (i : Fin n) : (g, i) ∈ C_rest ↔ (g, i.succ) ∈ C := by
      simp only [C_rest, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨g', j⟩, hqC, hmem⟩
        induction j using Fin.cases with
        | zero => simp at hmem
        | succ j' =>
          simp only [Fin.cases_succ, Finset.mem_singleton, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩
          exact hqC
      · intro hC
        exact ⟨(g, i.succ), hC, by simp⟩
    -- Pick `x₀ : A` outside all cosets in `C₀`!
    obtain ⟨x₀, hx₀⟩ := hinf 0 (C₀.image Prod.fst)
    -- Every `x₀ + h` (`h ∈ H 0`) must be covered by `C_rest`!
    have hshift_cov : ∀ h ∈ H 0, ∃ q ∈ C_rest, (x₀ + h) - q.1 ∈ H q.2.succ := by
      intro h hh
      obtain ⟨⟨g, j⟩, hjC, hjcov⟩ := hcov (x₀ + h)
      refine Fin.cases ?_ ?_ j hjC hjcov
      · intro h0C h0cov
        exfalso
        have hg_in : g ∈ C₀.image Prod.fst :=
          Finset.mem_image.mpr ⟨(g, 0), Finset.mem_filter.mpr ⟨h0C, rfl⟩, rfl⟩
        have hsub : x₀ - g = ((x₀ + h) - g) - h := by abel
        exact hx₀ g hg_in (hsub ▸ (H 0).sub_mem h0cov hh)
      · intro i hiC hicov
        exact ⟨(g, i), (hmem_rest g i).mpr hiC, hicov⟩
    -- Translate `C_rest` by `g₀ - x₀` for every `(g₀, 0) ∈ C₀` to cover ALL of `A` using only `H ∘ Fin.succ`!
    let C_new : Finset (A × Fin n) :=
      C_rest ∪ (C₀ ×ˢ C_rest).image (fun qq => (qq.1.1 - x₀ + qq.2.1, qq.2.2))
    obtain ⟨a, ha⟩ := ih (fun i => H i.succ) (fun i => hinf i.succ) C_new
    obtain ⟨⟨g, j⟩, hjC, hjcov⟩ := hcov a
    refine Fin.cases ?_ ?_ j hjC hjcov
    · intro h0C h0cov
      obtain ⟨⟨g', i⟩, hgi_rest, hgi_cov⟩ := hshift_cov (a - g) h0cov
      have hmem_new : (g - x₀ + g', i) ∈ C_new :=
        Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨((g, 0), (g', i)), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h0C, rfl⟩, hgi_rest⟩, rfl⟩)
      have heq : a - (g - x₀ + g') = (x₀ + (a - g)) - g' := by abel
      exact ha (g - x₀ + g', i) hmem_new (heq ▸ hgi_cov)
    · intro i hiC hicov
      exact ha (g, i) (Finset.mem_union_left _ ((hmem_rest g i).mpr hiC)) hicov

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]

/-- Setoid of `W2Eq p` on `W2 L`, giving the quotient abelian group `W2Q p L = W_2(L) / ℘_2(W_2(L))`. -/
def w2Setoid : Setoid (W2 L) where
  r := W2Eq p
  iseqv := ⟨w2Eq_refl p, fun h => w2Eq_symm p h, fun h1 h2 => w2Eq_trans p h1 h2⟩

/-- The quotient abelian group `W_2(L) / ℘_2(W_2(L))`. -/
abbrev W2Q (L : Type*) [Field L] (p : ℕ) [Fact p.Prime] [CharP L p] :=
  Quotient (w2Setoid p (L := L))

omit [PerfectRing L p] in
private def w2Q_add (x y : W2Q L p) : W2Q L p :=
  Quotient.liftOn₂ x y (fun a b => ⟦w2Add p a b⟧) fun _ _ _ _ h1 h2 =>
    Quotient.sound (w2Eq_add p h1 h2)

omit [PerfectRing L p] in
private def w2Q_neg (x : W2Q L p) : W2Q L p :=
  Quotient.liftOn x (fun a => ⟦w2Neg p a⟧) fun _ _ h =>
    Quotient.sound (w2Eq_neg p h)

omit [PerfectRing L p] in
private def w2Q_zsmul (c : ZMod (p ^ 2)) (x : W2Q L p) : W2Q L p :=
  Quotient.liftOn x (fun a => ⟦w2Zsmul p c a⟧) fun _ _ h =>
    Quotient.sound (w2Eq_zsmul p c h)

instance w2Q_zero : Zero (W2Q L p) := ⟨⟦(0, 0)⟧⟩
instance w2Q_addInst : Add (W2Q L p) := ⟨w2Q_add p⟩
instance w2Q_negInst : Neg (W2Q L p) := ⟨w2Q_neg p⟩
instance w2Q_subInst : Sub (W2Q L p) := ⟨fun x y => w2Q_add p x (w2Q_neg p y)⟩

instance w2Q_addCommGroup : AddCommGroup (W2Q L p) where
  add := w2Q_add p
  zero := ⟦(0, 0)⟧
  neg := w2Q_neg p
  sub := fun x y => w2Q_add p x (w2Q_neg p y)
  sub_eq_add_neg := fun _ _ => rfl
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z fun a b c =>
    Quotient.sound (by rw [w2Add_assoc])
  zero_add := fun x => Quotient.inductionOn x fun a =>
    Quotient.sound (by rw [zero_w2Add])
  add_zero := fun x => Quotient.inductionOn x fun a =>
    Quotient.sound (by rw [w2Add_zero])
  add_comm := fun x y => Quotient.inductionOn₂ x y fun a b =>
    Quotient.sound (by rw [w2Add_comm])
  neg_add_cancel := fun x => Quotient.inductionOn x fun a =>
    Quotient.sound (by rw [w2Neg_add])
  nsmul := nsmulRec
  zsmul := zsmulRec

omit [PerfectRing L p] in
private lemma w2Q_mk_add (a b : W2 L) : (⟦a⟧ : W2Q L p) + ⟦b⟧ = ⟦w2Add p a b⟧ := rfl

omit [PerfectRing L p] in
private lemma w2Q_mk_neg (a : W2 L) : -(⟦a⟧ : W2Q L p) = ⟦w2Neg p a⟧ := rfl

omit [PerfectRing L p] in
private lemma w2Q_mk_sub (a b : W2 L) : (⟦a⟧ : W2Q L p) - ⟦b⟧ = ⟦w2Sub p a b⟧ := rfl

omit [PerfectRing L p] in
private lemma w2Q_mk_eq_iff (a b : W2 L) : (⟦a⟧ : W2Q L p) = ⟦b⟧ ↔ W2Eq p a b :=
  Quotient.eq (r := w2Setoid p)

omit [PerfectRing L p] in
private lemma w2Q_zsmul_add (c : ZMod (p ^ 2)) (x y : W2Q L p) :
    w2Q_zsmul p c (x + y) = w2Q_zsmul p c x + w2Q_zsmul p c y :=
  Quotient.inductionOn₂ x y fun a b => Quotient.sound (by rw [w2Zsmul_w2Add])

omit [PerfectRing L p] in
private lemma w2Q_zsmul_zero_el (c : ZMod (p ^ 2)) :
    w2Q_zsmul p c (0 : W2Q L p) = 0 :=
  Quotient.sound (by rw [w2Zsmul_zero_el])

omit [PerfectRing L p] in
private lemma w2Q_zsmul_zero_scalar (x : W2Q L p) :
    w2Q_zsmul p 0 x = 0 :=
  Quotient.inductionOn x fun a => Quotient.sound (by rw [w2Zsmul_zero])

omit [PerfectRing L p] in
private lemma w2Q_zsmul_neg (c : ZMod (p ^ 2)) (x : W2Q L p) :
    w2Q_zsmul p c (-x) = -w2Q_zsmul p c x :=
  Quotient.inductionOn x fun a => Quotient.sound (by rw [w2Zsmul_w2Neg])

omit [PerfectRing L p] in
private lemma w2Q_mk_finSum {m : ℕ} (f : Fin m → W2 L) :
    (∑ i : Fin m, (⟦f i⟧ : W2Q L p)) = ⟦w2FinSum p f⟧ := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Fin.sum_univ_succ, ih, w2FinSum, w2Q_mk_add]

omit [PerfectRing L p] in
private lemma w2Q_mk_linComb {m : ℕ} (f : Fin m → W2 L) (c : Fin m → ZMod (p ^ 2)) :
    (∑ i : Fin m, w2Q_zsmul p (c i) ⟦f i⟧) = ⟦w2LinComb p f c⟧ := by
  have h : (fun i : Fin m => w2Q_zsmul p (c i) ⟦f i⟧) = fun i => ⟦w2Zsmul p (c i) (f i)⟧ := rfl
  rw [h, w2Q_mk_finSum]; rfl

/-- **Mixed Positive + Negative Coupled `W_2` Boolean Reduction (Decidability Corollary):**
Over ANY perfect rank-1 valued field `(L, v)` of char `p` with `𝔪_L ⊆ ℘_1(L)`, nontrivial valuation,
and infinite `L / ℘_1(L)` (covering both `𝔽_q((t))^perf` and `\widehat{𝔽_q((t))^perf}`), a finite
conjunction of `m` positive polynomial `W_2`-equations and `k` negative polynomial `W_2`-inequalities
on `B°(x₀, r)` is simultaneously solvable **iff** the positive system is solvable AND each single
negative row `j` is individually consistent with the positive system! -/
theorem exact_coupled_W2_mixed_boolean_iff
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hInf : ∀ s : Finset L, ∃ a : L, ∀ x ∈ s, ¬ ASEq p a x)
    {m k : ℕ} (W : Fin m → W2 (Polynomial L)) (ξ : Fin m → W2 L)
    (U : Fin k → W2 (Polynomial L)) (η : Fin k → W2 L)
    (x₀ : L) (r : ℝ) :
    (∃ x : L, HasValGt v (x - x₀) r ∧
      (∀ i : Fin m, W2Eq p (w2Eval (W i) x) (ξ i)) ∧
      (∀ j : Fin k, ¬ W2Eq p (w2Eval (U j) x) (η j))) ↔
    ((∃ x : L, HasValGt v (x - x₀) r ∧ ∀ i : Fin m, W2Eq p (w2Eval (W i) x) (ξ i)) ∧
     (∀ j : Fin k, ∃ x : L, HasValGt v (x - x₀) r ∧
      (∀ i : Fin m, W2Eq p (w2Eval (W i) x) (ξ i)) ∧ ¬ W2Eq p (w2Eval (U j) x) (η j))) := by
  classical
  constructor
  · rintro ⟨x, hx, hpos, hneg⟩
    exact ⟨⟨x, hx, hpos⟩, fun j => ⟨x, hx, hpos, hneg j⟩⟩
  · rintro ⟨⟨x_pos, hx_pos, hpos_sol⟩, hneg_each⟩
    -- Consider the combined `(m + k)`-row system `WU = Fin.append W U` and its collapsed submodule `V_all`!
    let WU : Fin (m + k) → W2 (Polynomial L) := Fin.append W U
    let V_all := w2CollapsedSubmodule v p (fun t => w2Shift (WU t) x₀) r
    -- Projection `V_proj ≤ (ZMod (p^2))^k` of `V_all` onto the last `k` coordinates!
    let V_proj : Submodule (ZMod (p ^ 2)) (Fin k → ZMod (p ^ 2)) :=
      { carrier := { c₂ | ∃ c₁ : Fin m → ZMod (p ^ 2), Fin.append c₁ c₂ ∈ V_all }
        zero_mem' := ⟨0, by
          have h0 : Fin.append (0 : Fin m → ZMod (p ^ 2)) (0 : Fin k → ZMod (p ^ 2)) = 0 := by
            ext t; refine Fin.addCases (fun _ => by simp) (fun _ => by simp) t
          rw [h0]; exact V_all.zero_mem⟩
        add_mem' := by
          rintro x y ⟨cx, hcx⟩ ⟨cy, hcy⟩
          refine ⟨cx + cy, ?_⟩
          have heq : Fin.append (cx + cy) (x + y) = Fin.append cx x + Fin.append cy y := by
            ext t; refine Fin.addCases (fun _ => by simp) (fun _ => by simp) t
          rw [heq]; exact V_all.add_mem hcx hcy
        smul_mem' := by
          rintro a x ⟨cx, hcx⟩
          refine ⟨a • cx, ?_⟩
          have heq : Fin.append (a • cx) (a • x) = a • Fin.append cx x := by
            ext t; refine Fin.addCases (fun _ => by simp) (fun _ => by simp) t
          rw [heq]; exact V_all.smul_mem a hcx }
    -- Define the `AddSubgroup A ≤ (Fin k → W2Q L p)` of fiber shifts!
    let A : AddSubgroup (Fin k → W2Q L p) :=
      { carrier := { δ | ∀ c ∈ V_proj, ∑ j : Fin k, w2Q_zsmul p (c j) (δ j) = 0 }
        zero_mem' := fun c _ => Finset.sum_eq_zero fun j _ => w2Q_zsmul_zero_el p (c j)
        add_mem' := fun {x y} hx hy c hc => by
          simp only [Pi.add_apply, w2Q_zsmul_add, Finset.sum_add_distrib, hx c hc, hy c hc, add_zero]
        neg_mem' := fun {x} hx c hc => by
          simp only [Pi.neg_apply, w2Q_zsmul_neg, Finset.sum_neg_distrib, hx c hc, neg_zero] }
    -- Any `δ ∈ A` lifts via `exact_coupled_W2_image` to a witness `x ∈ B°(x₀, r)`!
    let y_pos : Fin k → W2Q L p := fun j => ⟦w2Eval (U j) x_pos⟧
    have hrealize : ∀ δ : A, ∃ x : L, HasValGt v (x - x₀) r ∧
        (∀ i : Fin m, W2Eq p (w2Eval (W i) x) (ξ i)) ∧
        (∀ j : Fin k, (⟦w2Eval (U j) x⟧ : W2Q L p) = y_pos j + δ.1 j) := by
      intro δ
      choose rawδ hrawδ using fun j : Fin k => Quotient.exists_rep (y_pos j + δ.1 j)
      let targ : Fin (m + k) → W2 L := Fin.append ξ rawδ
      have htarg_ok : ∀ c ∈ V_all, W2Eq p (w2LinComb p (fun t => w2Eval (WU t) x₀) c) (w2LinComb p targ c) := by
        intro c hc
        rw [← w2Q_mk_eq_iff, ← w2Q_mk_linComb, ← w2Q_mk_linComb]
        -- First compare `x₀` to `x_pos` via `coupled_W2_submodule_constraint`!
        have hxpos_eq := coupled_W2_submodule_constraint v p hHensel WU x₀ r hx_pos hc
        rw [← w2Q_mk_eq_iff, ← w2Q_mk_linComb, ← w2Q_mk_linComb] at hxpos_eq
        rw [← hxpos_eq, Fin.sum_univ_add, Fin.sum_univ_add]
        have hpos_sum : (∑ i : Fin m, w2Q_zsmul p (c (Fin.castAdd k i)) ⟦w2Eval (WU (Fin.castAdd k i)) x_pos⟧) =
            ∑ i : Fin m, w2Q_zsmul p (c (Fin.castAdd k i)) ⟦targ (Fin.castAdd k i)⟧ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [WU, targ, Fin.append_left]
          rw [(w2Q_mk_eq_iff p _ _).mpr (hpos_sol i)]
        rw [hpos_sum]
        congr 1
        have hneg_sum : (∑ j : Fin k, w2Q_zsmul p (c (Fin.natAdd m j)) ⟦targ (Fin.natAdd m j)⟧) =
            (∑ j : Fin k, w2Q_zsmul p (c (Fin.natAdd m j)) ⟦w2Eval (WU (Fin.natAdd m j)) x_pos⟧) +
            ∑ j : Fin k, w2Q_zsmul p (c (Fin.natAdd m j)) (δ.1 j) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [WU, targ, Fin.append_right]
          rw [hrawδ j, w2Q_zsmul_add]
        have hc2_mem : (fun j : Fin k => c (Fin.natAdd m j)) ∈ V_proj := by
          refine ⟨fun i => c (Fin.castAdd k i), ?_⟩
          have heq : Fin.append (fun i => c (Fin.castAdd k i)) (fun j => c (Fin.natAdd m j)) = c := by
            ext t; refine Fin.addCases (fun _ => by simp) (fun _ => by simp) t
          rwa [heq]
        rw [hneg_sum, δ.2 _ hc2_mem, add_zero]
      obtain ⟨x, hx, hsol⟩ := (exact_coupled_W2_image v p hHensel hNontriv WU x₀ r targ).mpr htarg_ok
      refine ⟨x, hx, fun i => by simpa [WU, targ] using hsol (Fin.castAdd k i), fun j => ?_⟩
      have hj := (w2Q_mk_eq_iff p _ _).mpr (hsol (Fin.natAdd m j))
      simpa [WU, targ, hrawδ j] using hj
    -- Apply `zmod_psq_submodule_split` to `V_proj` to prove every non-trivial coordinate projection has INFINITE index!
    obtain ⟨a, b, d, eC, eB, eA, _, heC_V, heB_pV, hspan_proj, hmem_proj⟩ :=
      zmod_psq_submodule_split p V_proj
    have hcoord_dichot : ∀ j : Fin k,
        (∀ δ : A, δ.1 j = 0) ∨
        (∀ s : Finset A, ∃ δ : A, ∀ x ∈ s, (δ - x).1 j ≠ 0) := by
      intro j
      by_cases hall0 : ∀ δ : A, δ.1 j = 0
      · exact Or.inl hall0
      · right
        -- Show that for EVERY `u : L`, there exists `δ_u : A` with `δ_u.1 j = ⟦w2V u⟧`!
        let ej : Fin k → ZMod (p ^ 2) := fun l => if l = j then 1 else 0
        obtain ⟨cC, cB, cA, hej⟩ := hspan_proj ej
        -- Must have either some `r` with `modP (cB r) ≠ 0`, or some `s` with `cA s ≠ 0`!
        have hex_live : (∃ r : Fin b, modP p (cB r) ≠ 0) ∨ (∃ s : Fin d, cA s ≠ 0) := by
          by_contra! hdead
          have hej_V : ej ∈ V_proj := by
            rw [hej]
            have hC_in : (∑ i : Fin a, cC i • eC i) ∈ V_proj :=
              V_proj.sum_mem fun i _ => V_proj.smul_mem _ (heC_V i)
            have hBA_in : (∑ r : Fin b, cB r • eB r + ∑ s : Fin d, cA s • eA s) ∈ V_proj :=
              (hmem_proj cB cA).mpr hdead
            rw [add_assoc]; exact V_proj.add_mem hC_in hBA_in
          apply hall0; intro δ
          have h0 := δ.2 ej hej_V
          have hsingle : (∑ l : Fin k, w2Q_zsmul p (ej l) (δ.1 l)) = δ.1 j := by
            rw [Finset.sum_eq_single j]
            · simp only [ej, ite_eq_left_iff.mpr fun h => absurd rfl h]
              exact Quotient.inductionOn (δ.1 j) fun y => Quotient.sound (by rw [w2Zsmul_one])
            · intro l _ hlj; simp only [ej, ite_eq_right_iff.mpr fun h => absurd h hlj]; exact w2Q_zsmul_zero_scalar p _
            · intro h; exact absurd (Finset.mem_univ j) h
          rwa [← hsingle]
        -- Helper: for ANY `y_B : Fin b → L` and `y_A : Fin d → W2 L`, there exists `δ : A` whose
        -- evaluation against `(eC, eB, eA)` is `(0, ⟦w2V y_B⟧, ⟦y_A⟧)`!
        have hex_V_hit : ∀ u : L, ∃ δ : A, δ.1 j = ⟦w2V u⟧ := by
          intro u
          have hfunc : ∀ (yB : Fin b → L) (yA : Fin d → W2 L),
              ∃ δ : A, ∀ (x : Fin k → ZMod (p ^ 2))
                (cC' : Fin a → ZMod (p ^ 2)) (cB' : Fin b → ZMod (p ^ 2)) (cA' : Fin d → ZMod (p ^ 2)),
                x = ∑ i : Fin a, cC' i • eC i + ∑ r : Fin b, cB' r • eB r + ∑ s : Fin d, cA' s • eA s →
                (∑ l : Fin k, w2Q_zsmul p (x l) (δ.1 l)) =
                  (∑ r : Fin b, w2Q_zsmul p (cB' r) ⟦w2V (yB r)⟧) +
                  ∑ s : Fin d, w2Q_zsmul p (cA' s) ⟦yA s⟧ := by
            intro yB yA
            have hwelldef : ∀ (cC₁ cC₂ : Fin a → ZMod (p ^ 2)) (cB₁ cB₂ : Fin b → ZMod (p ^ 2))
                (cA₁ cA₂ : Fin d → ZMod (p ^ 2)),
                (∑ i, cC₁ i • eC i + ∑ r, cB₁ r • eB r + ∑ s, cA₁ s • eA s) =
                (∑ i, cC₂ i • eC i + ∑ r, cB₂ r • eB r + ∑ s, cA₂ s • eA s) →
                (∑ r : Fin b, w2Q_zsmul p (cB₁ r) ⟦w2V (yB r)⟧) + ∑ s : Fin d, w2Q_zsmul p (cA₁ s) ⟦yA s⟧ =
                (∑ r : Fin b, w2Q_zsmul p (cB₂ r) ⟦w2V (yB r)⟧) + ∑ s : Fin d, w2Q_zsmul p (cA₂ s) ⟦yA s⟧ := by
              intro cC₁ cC₂ cB₁ cB₂ cA₁ cA₂ heq
              have hdiff_V : (∑ r, (cB₁ r - cB₂ r) • eB r + ∑ s, (cA₁ s - cA₂ s) • eA s) ∈ V_proj := by
                have hrew : ∑ r, (cB₁ r - cB₂ r) • eB r + ∑ s, (cA₁ s - cA₂ s) • eA s =
                    ∑ i, (cC₂ i - cC₁ i) • eC i := by
                  simp only [sub_smul, Finset.sum_sub_distrib]
                  have hsub := congrArg (fun z => z - (∑ i, cC₁ i • eC i + ∑ r, cB₂ r • eB r + ∑ s, cA₂ s • eA s)) heq
                  simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hsub
                rw [hrew]; exact V_proj.sum_mem fun i _ => V_proj.smul_mem _ (heC_V i)
              obtain ⟨hBmod, hAeq⟩ := (hmem_proj _ _).mp hdiff_V
              congr 1
              · refine Finset.sum_congr rfl fun r _ => ?_
                have hmr : modP p (cB₁ r) = modP p (cB₂ r) := sub_eq_zero.mp (by rw [← map_sub]; exact hBmod r)
                exact Quotient.sound (by rw [w2Zsmul_V, w2Zsmul_V, hmr])
              · refine Finset.sum_congr rfl fun s _ => ?_
                rw [sub_eq_zero.mp (hAeq s)]
            let el : Fin k → (Fin k → ZMod (p ^ 2)) := fun l t => if t = l then 1 else 0
            choose fC fB fA hf_eq using fun l : Fin k => hspan_proj (el l)
            let δ_raw : Fin k → W2Q L p := fun l =>
              (∑ r : Fin b, w2Q_zsmul p (fB l r) ⟦w2V (yB r)⟧) + ∑ s : Fin d, w2Q_zsmul p (fA l s) ⟦yA s⟧
            have hlin : ∀ (x : Fin k → ZMod (p ^ 2))
                (cC' : Fin a → ZMod (p ^ 2)) (cB' : Fin b → ZMod (p ^ 2)) (cA' : Fin d → ZMod (p ^ 2)),
                x = ∑ i : Fin a, cC' i • eC i + ∑ r : Fin b, cB' r • eB r + ∑ s : Fin d, cA' s • eA s →
                (∑ l : Fin k, w2Q_zsmul p (x l) (δ_raw l)) =
                  (∑ r : Fin b, w2Q_zsmul p (cB' r) ⟦w2V (yB r)⟧) +
                  ∑ s : Fin d, w2Q_zsmul p (cA' s) ⟦yA s⟧ := by
              intro x cC' cB' cA' hx
              have hx_el : x = ∑ l : Fin k, x l • el l := by
                ext t; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, el]
                rw [Finset.sum_eq_single t]
                · simp
                · intro b _ hbt; simp [Ne.symm hbt]
                · intro h; exact absurd (Finset.mem_univ t) h
              have hdecomp2 : x =
                  ∑ i : Fin a, (∑ l : Fin k, x l * fC l i) • eC i +
                  ∑ r : Fin b, (∑ l : Fin k, x l * fB l r) • eB r +
                  ∑ s : Fin d, (∑ l : Fin k, x l * fA l s) • eA s := by
                conv_lhs => rw [hx_el]
                simp_rw [hf_eq, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
                congr 1; congr 1
                · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => by
                    rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun l _ => by rw [mul_smul]
                · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => by
                    rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun l _ => by rw [mul_smul]
                · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => by
                    rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun l _ => by rw [mul_smul]
              have hsum_eq : (∑ l : Fin k, w2Q_zsmul p (x l) (δ_raw l)) =
                  (∑ r : Fin b, w2Q_zsmul p (∑ l : Fin k, x l * fB l r) ⟦w2V (yB r)⟧) +
                  ∑ s : Fin d, w2Q_zsmul p (∑ l : Fin k, x l * fA l s) ⟦yA s⟧ := by
                dsimp only [δ_raw]
                simp_rw [w2Q_zsmul_add, Finset.sum_add_distrib]
                have hpush : ∀ {n : ℕ} (c : ZMod (p ^ 2)) (g : Fin n → W2Q L p),
                    w2Q_zsmul p c (∑ t : Fin n, g t) = ∑ t : Fin n, w2Q_zsmul p c (g t) := by
                  intro n c g; induction n with
                  | zero => simp [w2Q_zsmul_zero_el]
                  | succ n ih => rw [Fin.sum_univ_succ, Fin.sum_univ_succ, w2Q_zsmul_add, ih]
                have hpush_sum : ∀ {n : ℕ} (c : Fin n → ZMod (p ^ 2)) (z : W2Q L p),
                    w2Q_zsmul p (∑ t : Fin n, c t) z = ∑ t : Fin n, w2Q_zsmul p (c t) z := by
                  intro n c z; refine Quotient.inductionOn z fun w => ?_
                  induction n with
                  | zero => exact Quotient.sound (by rw [Fin.sum_univ_zero, w2Zsmul_zero])
                  | succ n ih =>
                    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← ih]
                    exact Quotient.sound (by rw [w2Zsmul_add])
                have hmul_q (a b' : ZMod (p ^ 2)) (z : W2Q L p) :
                    w2Q_zsmul p a (w2Q_zsmul p b' z) = w2Q_zsmul p (a * b') z :=
                  Quotient.inductionOn z fun w => Quotient.sound (by rw [w2Zsmul_mul])
                congr 1
                · simp_rw [hpush, hmul_q]; rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun r _ => (hpush_sum _ _).symm
                · simp_rw [hpush, hmul_q]; rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun s _ => (hpush_sum _ _).symm
              rw [hsum_eq]
              exact hwelldef _ cC' _ cB' _ cA' (hdecomp2.symm.trans hx)
            refine ⟨⟨δ_raw, fun c hc => ?_⟩, hlin⟩
            obtain ⟨cC', cB', cA', hc_eq⟩ := hspan_proj c
            rw [hlin c cC' cB' cA' hc_eq]
            have hC_in : (∑ i : Fin a, cC' i • eC i) ∈ V_proj :=
              V_proj.sum_mem fun i _ => V_proj.smul_mem _ (heC_V i)
            have hBA_in : (∑ r : Fin b, cB' r • eB r + ∑ s : Fin d, cA' s • eA s) ∈ V_proj := by
              have hsub := V_proj.sub_mem hc hC_in
              have hrew : c - ∑ i : Fin a, cC' i • eC i =
                  ∑ r : Fin b, cB' r • eB r + ∑ s : Fin d, cA' s • eA s := by
                rw [hc_eq]; abel
              rwa [← hrew]
            obtain ⟨hB0, hA0⟩ := (hmem_proj cB' cA').mp hBA_in
            have h1 : (∑ r : Fin b, w2Q_zsmul p (cB' r) ⟦w2V (yB r)⟧) = 0 :=
              Finset.sum_eq_zero fun r _ => Quotient.sound (by
                rw [w2Zsmul_V, hB0 r, zcast_zero, zero_mul, w2V])
            have h2 : (∑ s : Fin d, w2Q_zsmul p (cA' s) ⟦yA s⟧) = 0 :=
              Finset.sum_eq_zero fun s _ => by rw [hA0 s]; exact w2Q_zsmul_zero_scalar p _
            rw [h1, h2, add_zero]
          rcases hex_live with ⟨r₀, hr₀⟩ | ⟨s₀, hs₀⟩
          · -- Vary `yB r₀ = zcast (modP (cB r₀))⁻¹ * u`, all others `0`!
            obtain ⟨δ, hδ⟩ := hfunc (fun r => if r = r₀ then zcast p (modP p (cB r₀))⁻¹ * u else 0) (fun _ => (0, 0))
            refine ⟨δ, ?_⟩
            have h1 := hδ ej cC cB cA hej
            have hlhs : (∑ l : Fin k, w2Q_zsmul p (ej l) (δ.1 l)) = δ.1 j := by
              rw [Finset.sum_eq_single j]
              · simp only [ej, ↓reduceIte]
                exact Quotient.inductionOn (δ.1 j) fun y => Quotient.sound (by rw [w2Zsmul_one])
              · intro l _ hlj; simp only [ej, ite_eq_right_iff.mpr fun h => absurd h hlj]; exact w2Q_zsmul_zero_scalar p _
              · intro h; exact absurd (Finset.mem_univ j) h
            rw [hlhs] at h1; rw [h1]
            have hA0 : (∑ s : Fin d, w2Q_zsmul p (cA s) ⟦(0, (0 : L))⟧) = 0 :=
              Finset.sum_eq_zero fun s _ => w2Q_zsmul_zero_el p (cA s)
            rw [hA0, add_zero, Finset.sum_eq_single r₀]
            · simp only [↓reduceIte]
              exact Quotient.sound (by
                rw [w2Zsmul_V, ← mul_assoc, ← zcast_mul, mul_inv_cancel₀ hr₀, zcast_one, one_mul])
            · intro r _ hrr; simp only [ite_eq_right_iff.mpr fun h => absurd h hrr]
              exact w2Q_zsmul_zero_el p _
            · intro h; exact absurd (Finset.mem_univ r₀) h
          · -- `cA s₀ ≠ 0`! Split on `modP (cA s₀) = 0` vs `≠ 0`!
            by_cases hmod : modP p (cA s₀) = 0
            · obtain ⟨b₀, hb₀⟩ := (modP_eq_zero_iff p (cA s₀)).mp hmod
              have hb₀_ne : b₀ ≠ 0 := by intro hz; apply hs₀; rw [hb₀, hz]; simp [liftP]
              obtain ⟨δ, hδ⟩ := hfunc (fun _ => 0) (fun s => if s = s₀ then (zcast p b₀⁻¹ * u, 0) else (0, 0))
              refine ⟨δ, ?_⟩
              have h1 := hδ ej cC cB cA hej
              have hlhs : (∑ l : Fin k, w2Q_zsmul p (ej l) (δ.1 l)) = δ.1 j := by
                rw [Finset.sum_eq_single j]
                · simp only [ej, ↓reduceIte]
                  exact Quotient.inductionOn (δ.1 j) fun y => Quotient.sound (by rw [w2Zsmul_one])
                · intro l _ hlj; simp only [ej, ite_eq_right_iff.mpr fun h => absurd h hlj]; exact w2Q_zsmul_zero_scalar p _
                · intro h; exact absurd (Finset.mem_univ j) h
              rw [hlhs] at h1; rw [h1]
              have hB0 : (∑ r : Fin b, w2Q_zsmul p (cB r) ⟦w2V (0 : L)⟧) = 0 :=
                Finset.sum_eq_zero fun r _ => w2Q_zsmul_zero_el p (cB r)
              rw [hB0, zero_add, Finset.sum_eq_single s₀]
              · simp only [↓reduceIte]
                exact Quotient.sound (by
                  rw [hb₀, mul_comm, w2Zsmul_mul]
                  have hstep := w2Eq_zsmul p (liftP p b₀) (w2Eq_zsmul_p p (zcast p b₀⁻¹ * u) 0)
                  rw [w2Zsmul_V, modP_liftP, ← mul_assoc, ← zcast_mul, mul_inv_cancel₀ hb₀_ne, zcast_one, one_mul] at hstep
                  exact hstep)
              · intro s _ hss; simp only [ite_eq_right_iff.mpr fun h => absurd h hss]
                exact w2Q_zsmul_zero_el p _
              · intro h; exact absurd (Finset.mem_univ s₀) h
            · obtain ⟨δ, hδ⟩ := hfunc (fun _ => 0) (fun s => if s = s₀ then w2V (zcast p (modP p (cA s₀))⁻¹ * u) else (0, 0))
              refine ⟨δ, ?_⟩
              have h1 := hδ ej cC cB cA hej
              have hlhs : (∑ l : Fin k, w2Q_zsmul p (ej l) (δ.1 l)) = δ.1 j := by
                rw [Finset.sum_eq_single j]
                · simp only [ej, ↓reduceIte]
                  exact Quotient.inductionOn (δ.1 j) fun y => Quotient.sound (by rw [w2Zsmul_one])
                · intro l _ hlj; simp only [ej, ite_eq_right_iff.mpr fun h => absurd h hlj]; exact w2Q_zsmul_zero_scalar p _
                · intro h; exact absurd (Finset.mem_univ j) h
              rw [hlhs] at h1; rw [h1]
              have hB0 : (∑ r : Fin b, w2Q_zsmul p (cB r) ⟦w2V (0 : L)⟧) = 0 :=
                Finset.sum_eq_zero fun r _ => w2Q_zsmul_zero_el p (cB r)
              rw [hB0, zero_add, Finset.sum_eq_single s₀]
              · simp only [↓reduceIte]
                exact Quotient.sound (by
                  rw [w2Zsmul_V, ← mul_assoc, ← zcast_mul, mul_inv_cancel₀ hmod, zcast_one, one_mul])
              · intro s _ hss; simp only [ite_eq_right_iff.mpr fun h => absurd h hss]
                exact w2Q_zsmul_zero_el p _
              · intro h; exact absurd (Finset.mem_univ s₀) h
        -- From `hex_V_hit` + `hInf`, prove infinite index of `ker (δ ↦ δ.1 j)`!
        intro s
        -- Collect `b_x : L` for each `x ∈ s` whenever `x.1 j = ⟦w2V b_x⟧`!
        let f_opt : A → Option L := fun x =>
          if h : ∃ b : L, x.1 j = ⟦w2V b⟧ then some (Classical.choose h) else none
        let sL : Finset L := s.biUnion fun x => match f_opt x with | none => ∅ | some b => {b}
        obtain ⟨u, hu⟩ := hInf sL
        obtain ⟨δ, hδ⟩ := hex_V_hit u
        refine ⟨δ, fun x hx heq0 => ?_⟩
        have hxj : x.1 j = ⟦w2V u⟧ := by
          have hsub : δ.1 j - x.1 j = 0 := heq0
          rw [sub_eq_zero.mp hsub] at hδ; exact hδ
        have hex_b : ∃ b : L, x.1 j = ⟦w2V b⟧ := ⟨u, hxj⟩
        have hb_mem : Classical.choose hex_b ∈ sL := by
          refine Finset.mem_biUnion.mpr ⟨x, hx, ?_⟩
          dsimp only [f_opt]
          split_ifs
          exact Finset.mem_singleton_self _
        have hb_eq : (⟦w2V u⟧ : W2Q L p) = ⟦w2V (Classical.choose hex_b)⟧ :=
          hxj.symm.trans (Classical.choose_spec hex_b)
        rw [w2Q_mk_eq_iff, w2Eq_V_iff] at hb_eq
        exact hu _ hb_mem hb_eq
    -- Split indices `j : Fin k` into live (infinite-index kernel) vs pinned (already ≠ η j)!
    let live_idx : Finset (Fin k) := Finset.univ.filter fun j => ¬ (∀ δ : A, δ.1 j = 0)
    -- Map `live_idx` to `Fin n` and apply `bh_neumann_abelian_cosets`!
    let e_live := live_idx.equivFin
    let n := live_idx.card
    let H_sub : Fin n → AddSubgroup A := fun r =>
      { carrier := { δ : A | δ.1 (e_live.symm r).1 = 0 }
        zero_mem' := rfl
        add_mem' := fun {a b} ha hb => show a.1 (e_live.symm r).1 + b.1 (e_live.symm r).1 = 0 by
          change a.1 (e_live.symm r).1 = 0 at ha
          change b.1 (e_live.symm r).1 = 0 at hb
          rw [ha, hb, add_zero]
        neg_mem' := fun {a} ha => show -(a.1 (e_live.symm r).1) = 0 by
          change a.1 (e_live.symm r).1 = 0 at ha
          rw [ha, neg_zero] }
    have hH_inf (r : Fin n) : ∀ s : Finset A, ∃ δ : A, ∀ x ∈ s, δ - x ∉ H_sub r := by
      have hnot0 : ¬ (∀ δ : A, δ.1 (e_live.symm r).1 = 0) := (Finset.mem_filter.mp (e_live.symm r).2).2
      exact (hcoord_dichot (e_live.symm r).1).resolve_left hnot0
    -- For each `r : Fin n`, if there exists `g_r : A` with `y_pos j + g_r.1 j = ⟦η j⟧`, add `(g_r, r)` to `C`!
    let C : Finset (A × Fin n) := Finset.univ.biUnion fun r : Fin n =>
      if h : ∃ g : A, y_pos (e_live.symm r).1 + g.1 (e_live.symm r).1 = ⟦η (e_live.symm r).1⟧ then
        {(Classical.choose h, r)}
      else ∅
    obtain ⟨δ_win, hδ_win⟩ := bh_neumann_abelian_cosets n H_sub hH_inf C
    obtain ⟨x_win, hx_win, hwin_pos, hwin_neg⟩ := hrealize δ_win
    refine ⟨x_win, hx_win, hwin_pos, fun j heq => ?_⟩
    have hq_eq : (⟦w2Eval (U j) x_win⟧ : W2Q L p) = ⟦η j⟧ := (w2Q_mk_eq_iff p _ _).mpr heq
    rw [hwin_neg j] at hq_eq
    by_cases hpin : ∀ δ : A, δ.1 j = 0
    · -- Pinned coordinate: contradicts `hneg_each j`!
      obtain ⟨x_j, hx_j, hxj_pos, hxj_neg⟩ := hneg_each j
      let δ_j_raw : Fin k → W2Q L p := fun l => ⟦w2Eval (U l) x_j⟧ - y_pos l
      have hδ_j_in : δ_j_raw ∈ A := by
        intro c₂ ⟨c₁, hc_all⟩
        have hcon1 := coupled_W2_submodule_constraint v p hHensel WU x₀ r hx_pos hc_all
        have hcon2 := coupled_W2_submodule_constraint v p hHensel WU x₀ r hx_j hc_all
        have heq_both := w2Eq_trans p hcon2 (w2Eq_symm p hcon1)
        rw [← w2Q_mk_eq_iff, ← w2Q_mk_linComb, ← w2Q_mk_linComb, Fin.sum_univ_add, Fin.sum_univ_add] at heq_both
        have hpos_same : (∑ i : Fin m, w2Q_zsmul p (Fin.append c₁ c₂ (Fin.castAdd k i)) ⟦w2Eval (WU (Fin.castAdd k i)) x_j⟧) =
            ∑ i : Fin m, w2Q_zsmul p (Fin.append c₁ c₂ (Fin.castAdd k i)) ⟦w2Eval (WU (Fin.castAdd k i)) x_pos⟧ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [WU, Fin.append_left]
          rw [(w2Q_mk_eq_iff p _ _).mpr (w2Eq_trans p (hxj_pos i) (w2Eq_symm p (hpos_sol i)))]
        rw [hpos_same] at heq_both
        have hneg_same := add_left_cancel heq_both
        have hsub0 : (∑ l : Fin k, w2Q_zsmul p (c₂ l) (δ_j_raw l)) = 0 := by
          have hrew : (∑ l : Fin k, w2Q_zsmul p (c₂ l) (δ_j_raw l)) =
              (∑ l : Fin k, w2Q_zsmul p (c₂ l) ⟦w2Eval (U l) x_j⟧) -
              ∑ l : Fin k, w2Q_zsmul p (c₂ l) (y_pos l) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun l _ => by
              dsimp only [δ_j_raw]; rw [sub_eq_add_neg, w2Q_zsmul_add, w2Q_zsmul_neg, ← sub_eq_add_neg]
          rw [hrew, sub_eq_zero]
          simpa [WU, y_pos] using hneg_same
        exact hsub0
      have h0j : δ_j_raw j = 0 := hpin ⟨δ_j_raw, hδ_j_in⟩
      have hwin0 : δ_win.1 j = 0 := hpin δ_win
      rw [hwin0, add_zero] at hq_eq
      have hxj_eq : (⟦w2Eval (U j) x_j⟧ : W2Q L p) = ⟦η j⟧ := by
        rw [← hq_eq]; exact sub_eq_zero.mp h0j
      exact hxj_neg ((w2Q_mk_eq_iff p _ _).mp hxj_eq)
    · -- Live coordinate: contradicts `hδ_win`!
      have hj_live : j ∈ live_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpin⟩
      let r := e_live ⟨j, hj_live⟩
      have hr_symm : (e_live.symm r).1 = j := congrArg Subtype.val (e_live.symm_apply_apply ⟨j, hj_live⟩)
      have hex_g : ∃ g : A, y_pos (e_live.symm r).1 + g.1 (e_live.symm r).1 = ⟦η (e_live.symm r).1⟧ := by
        rw [hr_symm]; exact ⟨δ_win, hq_eq⟩
      have hmemC : (Classical.choose hex_g, r) ∈ C := by
        refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, ?_⟩
        split_ifs
        exact Finset.mem_singleton_self _
      apply hδ_win (Classical.choose hex_g, r) hmemC
      change δ_win.1 (e_live.symm r).1 - (Classical.choose hex_g).1 (e_live.symm r).1 = 0
      have hg_spec : y_pos (e_live.symm r).1 + (Classical.choose hex_g).1 (e_live.symm r).1 =
          ⟦η (e_live.symm r).1⟧ := Classical.choose_spec hex_g
      have hq_r : y_pos (e_live.symm r).1 + δ_win.1 (e_live.symm r).1 = ⟦η (e_live.symm r).1⟧ := by
        rw [hr_symm]; exact hq_eq
      exact sub_eq_zero.mpr (add_left_cancel (hq_r.trans hg_spec.symm))

end MixedBooleanReduction

/-! ### Section 8: Sharp Imperfect vs. Perfect Contrast Over `LaurentSeries (ZMod 2)` -/

section ImperfectW2Contrast

local instance instCharPLaurentZMod2 : CharP (LaurentSeries (ZMod 2)) 2 :=
  charP_of_injective_ringHom (algebraMap (ZMod 2) (LaurentSeries (ZMod 2))).injective 2

/-- Helper: nonzero `LaurentSeries (ZMod 2)` has nonzero coefficient at its `order`. -/
private theorem laurent_coeff_order_ne_zero_F2 {f : LaurentSeries (ZMod 2)} (hf : f ≠ 0) :
    f.coeff f.order ≠ 0 := by
  have h := HahnSeries.leadingCoeff_ne_zero.mpr hf
  rw [HahnSeries.leadingCoeff, HahnSeries.orderTop] at h
  rw [HahnSeries.order]; simp only [hf, ↓reduceDIte] at h ⊢; exact h

/-- **Sharp Imperfect vs. Perfect `W_2` Contrast (`imperfect_F2_W2_trivial_fiber`):**
Over imperfect `K = LaurentSeries (ZMod 2)`, consider the single linear row `(t^{-2} X, 0)` on the
open ball `B°(0, 0) = {x ∈ K | x = 0 ∨ 1 ≤ x.order}` (where `t^{-2} X` is NOT `W_1`-collapsed at `0`!):
- For EVERY `x ∈ B°(0, 0)` and EVERY `b ∈ K`, if `(t^{-2} x, 0) ≡_2 (0, b) (mod ℘_2(W_2(K)))`, then
  ALL Artin–Schreier invariants of `b` vanish (`b.coeff 0 = 0` and `∀ k < 0, 2 ∤ k → asRayInv 2 k b = 0`)!
- In particular, `[(0, 1)]_2` is NOT in the image of `(t^{-2} X, 0)` on `B°(0, 0)` over imperfect
  `𝔽_2((t))`, whereas by `single_row_W2_trichotomy`, `(t^{-2} X, 0)` on `B°(0, 0)` SURJECTS onto
  ALL of `W_2(L) / ℘_2(W_2(L))` over EVERY perfect rank-1 valued field `(L, v)` with `v_add(t) = 1`! -/
theorem imperfect_F2_W2_trivial_fiber
    {x b : LaurentSeries (ZMod 2)} (hx : x = 0 ∨ (1 : ℤ) ≤ x.order)
    (h : W2Eq 2 (HahnSeries.single (-2) (1 : ZMod 2) * x, 0) (w2V b)) :
    b.coeff 0 = 0 ∧ ∀ k : ℤ, k < 0 → ¬ ((2 : ℕ) : ℤ) ∣ k → asRayInv 2 k b = 0 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  set y : LaurentSeries (ZMod 2) := HahnSeries.single (-2) (1 : ZMod 2) * x
  -- Extract `(u, v)` with `w2Wp 2 (u, v) = (y, -b)`!
  rw [W2Eq, w2Sub_V, zero_sub] at h
  obtain ⟨⟨u, v_w⟩, huv⟩ := h
  rw [w2Wp_eq] at huv
  have hu : wp 2 u = y := congrArg Prod.fst huv
  have hv : wp 2 v_w - wittS1 2 u (wp 2 u) = -b := congrArg Prod.snd huv
  -- Bound `y.coeff i = 0` for all `i < -1`!
  have hy_lt : ∀ i : ℤ, i < -1 → y.coeff i = 0 := by
    intro i hi
    rcases hx with rfl | hx_ord
    · simp [y]
    · by_cases hx0 : x = 0
      · simp [y, hx0]
      · apply HahnSeries.coeff_eq_zero_of_lt_order
        have ht_ne : (HahnSeries.single (-2) (1 : ZMod 2) : LaurentSeries (ZMod 2)) ≠ 0 := by
          intro hz
          have := congrArg (fun f : LaurentSeries (ZMod 2) => f.coeff (-2)) hz
          simp at this
        have ht_ord : (HahnSeries.single (-2) (1 : ZMod 2) : LaurentSeries (ZMod 2)).order = -2 := by
          rw [HahnSeries.order_single (one_ne_zero : (1 : ZMod 2) ≠ 0)]
        rw [show y = HahnSeries.single (-2) (1 : ZMod 2) * x from rfl,
          HahnSeries.order_mul ht_ne hx0, ht_ord]
        omega
  -- Deduce `u = 0 ∨ 0 ≤ u.order`!
  have hu_ge0 : u = 0 ∨ (0 : ℤ) ≤ u.order := by
    by_contra! hneg
    obtain ⟨hu_ne, hu_lt⟩ := hneg
    have h2ord : 2 * u.order < -1 := by omega
    have hy0 : y.coeff (2 * u.order) = 0 := hy_lt _ h2ord
    rw [← hu, laurent_coeff_wp] at hy0
    have hdvd : ((2 : ℕ) : ℤ) ∣ 2 * u.order := ⟨u.order, by ring⟩
    have hdiv : 2 * u.order / ((2 : ℕ) : ℤ) = u.order := by
      change (2 : ℤ) * u.order / 2 = u.order; omega
    have hlt_u : 2 * u.order < u.order := by omega
    have huc0 : u.coeff (2 * u.order) = 0 := HahnSeries.coeff_eq_zero_of_lt_order hlt_u
    rw [ite_eq_left_iff.mpr fun h => absurd hdvd h, hdiv, huc0, sub_zero] at hy0
    exact laurent_coeff_order_ne_zero_F2 hu_ne hy0
  -- Deduce `y.coeff i = 0` for ALL `i ≤ 0`!
  have hy_le0 : ∀ i : ℤ, i ≤ 0 → y.coeff i = 0 := by
    intro i hi
    rcases hu_ge0 with rfl | hu_ord
    · rw [← hu, wp_zero, HahnSeries.coeff_zero]
    · rw [← hu, laurent_coeff_wp]
      by_cases hi0 : i = 0
      · subst hi0
        simp only [dvd_zero, ↓reduceIte, Int.zero_ediv, sub_self]
      · have hilt : i < 0 := by omega
        have hc1 : u.coeff i = 0 := HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hilt hu_ord)
        have hc2 : (if ((2 : ℕ) : ℤ) ∣ i then u.coeff (i / ((2 : ℕ) : ℤ)) else 0) = 0 := by
          split_ifs with hd
          · have hdiv_lt : i / ((2 : ℕ) : ℤ) < 0 := by change i / 2 < 0; omega
            exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hdiv_lt hu_ord)
          · rfl
        rw [hc1, hc2, sub_zero]
  -- Evaluate `wittS1 2 u y = u * y`, which has `coeff i = 0` for all `i ≤ 0`!
  have hneg_z2 : ∀ z : ZMod 2, -z = z := fun z => by fin_cases z <;> rfl
  have hS1_eq : wittS1 2 u y = u * y := by
    unfold wittS1 wittCarryCoeff
    have hI : Finset.Ico 1 2 = {1} := by decide
    rw [hI, Finset.sum_singleton]
    have h1 : (-(↑(Nat.choose 2 1 / 2) : ZMod 2)) = 1 := by
      have hc : Nat.choose 2 1 / 2 = 1 := by decide
      rw [hc, Nat.cast_one]
      exact hneg_z2 1
    rw [h1, zcast_one]; simp
  have huy_le0 : ∀ i : ℤ, i ≤ 0 → (u * y).coeff i = 0 := by
    intro i hi
    rcases hu_ge0 with rfl | hu_ord
    · simp
    · by_cases hy0 : y = 0
      · simp [hy0]
      · by_cases hu0 : u = 0
        · simp [hu0]
        · have hy_ord : (1 : ℤ) ≤ y.order := by
            by_contra! hlt
            exact laurent_coeff_order_ne_zero_F2 hy0 (hy_le0 y.order (by omega))
          apply HahnSeries.coeff_eq_zero_of_lt_order
          rw [HahnSeries.order_mul hu0 hy0]; omega
  -- Finally `ASEq 2 b (u * y)` gives all invariants of `b` equal to `0`!
  have haseq : ASEq 2 b (u * y) := by
    rw [ASEq]
    refine ⟨-v_w, ?_⟩
    rw [wp_neg]
    rw [hu, hS1_eq] at hv
    -- In char 2, `-x = x`!
    have hchar2 : ∀ a : LaurentSeries (ZMod 2), -a = a := by
      intro a; ext i; rw [HahnSeries.coeff_neg]; exact hneg_z2 _
    rw [hchar2] at hv ⊢
    rw [show b - u * y = b + u * y by rw [sub_eq_add_neg, hchar2]]
    linear_combination hv
  refine ⟨?_, fun k hk hnd => ?_⟩
  · rw [laurent_coeff_zero_eq_of_asEq 2 haseq, huy_le0 0 le_rfl]
  · rw [asRayInv_eq_of_asEq 2 hk hnd haseq]
    unfold asRayInv
    apply Finset.sum_eq_zero; intro e _
    have hneg : ((2 : ℕ) : ℤ) ^ e * k ≤ 0 := by
      have hp : (0 : ℤ) ≤ ((2 : ℕ) : ℤ) ^ e := by positivity
      nlinarith
    exact huy_le0 _ hneg

/-- Immediate impossibility corollary over imperfect `𝔽_2((t))`: `[(0, 1)]_2` is NEVER hit by
`(t^{-2} X, 0)` on `B°(0, 0)`, in direct contrast with `single_row_W2_trichotomy` over perfect `L`! -/
theorem imperfect_F2_W2_not_hit_V_one :
    ¬ ∃ x : LaurentSeries (ZMod 2),
      (x = 0 ∨ (1 : ℤ) ≤ x.order) ∧
      W2Eq 2 (HahnSeries.single (-2) (1 : ZMod 2) * x, 0) (w2V (1 : LaurentSeries (ZMod 2))) := by
  rintro ⟨x, hx, h⟩
  have h0 := (imperfect_F2_W2_trivial_fiber hx h).1
  simp at h0

end ImperfectW2Contrast

end MVLean.Research.LaurentDecidability.PerfectWittLengthTwo
