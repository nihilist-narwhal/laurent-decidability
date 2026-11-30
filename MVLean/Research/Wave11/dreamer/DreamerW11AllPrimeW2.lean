/-
Copyright (c) 2026 Lean-rs / MVLean Wave 11 Weird Ideas Lab (`dreamer-bee-w9`).
All rights reserved.

Standalone Lean 4.36.0 Proof of the **All-Prime Length-2 Witt (`W_2 / C_{p^2}`) Non-Splitting
Theorem for `RCrit p`** (`p` ANY prime `≥ 2`, `K` ANY stage `≥ 1`, `c₁` ANY stage-0 twist).

In stage `K ≥ 1` of the perfected critical tower `RCrit p` (`L_K = F_p((t_K))^{perf}`),
writing `X := t_K^{-1 / p^K}` places `t_0^{-1}` and its Artin-Schreier root `w_0` inside
the polynomial ring `(ZMod p)[X]`:
  * `t0InvPoly p K = ∑_{r=0}^K C((-1)^r * C(K, r)) * X^{p^{K - r}}`
  * `w0Poly p K    = ∑_{r=0}^{K-1} C((-1)^r * C(K - 1, r)) * X^{p^{K - 1 - r}}`
  * `w0Poly^p - w0Poly = t0InvPoly` (exact Artin-Schreier splitting at stage `K ≥ 1`).

The length-2 Witt (`W_2 / C_{p^2}`) carry of `F(w_0, w_1) - (w_0, w_1)` is
  `witt2CarryPoly p w_0 = ∑_{j=1}^{p-1} C((-1)^{j+1} * (C(p, j) / p)) * w_0^{p(p - j) + j}`.

Main Theorem (`all_prime_W2_carry_never_splits_in_RCrit`):
  For EVERY prime `p`, EVERY stage `K ≥ 1`, EVERY finite `F_p`-linear combination
  `c₁ = ∑_{m ∈ S} C (c m) * (t0InvPoly p K)^m` of reduced stage-0 poles (`∀ m ∈ S, ¬ p ∣ m`),
  EVERY `g : (ZMod p)[X]`, and EVERY constant `d : ZMod p`:
    `c₁ + witt2CarryPoly p (w0Poly p K) ≠ g^p - g + C d`.
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith

namespace MVLean.Research.Wave11.Dreamer.AllPrimeW2

open Polynomial BigOperators

section CharPPowerCoeff

/-- In `(ZMod p)[X]` (`p` prime), the `n`-th coefficient of `f ^ p` is `f.coeff (n / p)` if `p ∣ n`
and `0` otherwise. -/
theorem coeff_pow_prime_zmod {p : ℕ} [hp : Fact p.Prime] (f : Polynomial (ZMod p)) (n : ℕ) :
    (f ^ p).coeff n = if p ∣ n then f.coeff (n / p) else 0 := by
  induction f using Polynomial.induction_on' generalizing n with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [add_pow_char, coeff_add, ih₁, ih₂, coeff_add]
    split_ifs <;> simp
  | monomial k a =>
    rw [monomial_pow, ZMod.pow_card, coeff_monomial, coeff_monomial]
    simp only [Finsupp.single_apply]
    by_cases h1 : k * p = n
    · subst h1
      have hdvd : p ∣ k * p := ⟨k, mul_comm k p⟩
      have hdiv : k * p / p = k := Nat.mul_div_cancel k hp.out.pos
      simp [hdvd, hdiv]
    · by_cases h2 : p ∣ n
      · rcases h2 with ⟨m, rfl⟩
        have hne : k ≠ m := fun h => h1 (by rw [h, mul_comm])
        have hdiv : p * m / p = m := Nat.mul_div_cancel_left m hp.out.pos
        simp [h1, hdiv, hne]
      · simp [h1, h2]

private lemma coeff_finset_sum {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (F : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, F i).coeff n = ∑ i ∈ s, (F i).coeff n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]

end CharPPowerCoeff

section ASRayFunctional

/-- The Artin-Schreier ray projection `asRay p N f := ∑_{j=0}^{deg f} f.coeff (N * p^j)` in `ZMod p`. -/
def asRay (p N : ℕ) (f : Polynomial (ZMod p)) : ZMod p :=
  ∑ j ∈ Finset.range (f.natDegree + 1), f.coeff (N * p ^ j)

private lemma lt_mul_pow_of_le {p N j : ℕ} (hp : 2 ≤ p) (hN : 1 ≤ N) :
    j < N * p ^ j := by
  have h1 : j < p ^ j := Nat.lt_pow_self (by omega : 1 < p)
  calc j < p ^ j := h1
    _ = 1 * p ^ j := (one_mul _).symm
    _ ≤ N * p ^ j := Nat.mul_le_mul_right _ hN

theorem asRay_eq_sum_range {p N : ℕ} (M : ℕ) [hp : Fact p.Prime] (hN : 1 ≤ N)
    (f : Polynomial (ZMod p)) (hM : f.natDegree + 1 ≤ M) :
    asRay p N f = ∑ j ∈ Finset.range M, f.coeff (N * p ^ j) := by
  unfold asRay
  refine Finset.sum_subset (Finset.range_mono hM) ?_
  intro j _ hj
  rw [Finset.mem_range, not_lt] at hj
  apply coeff_eq_zero_of_natDegree_lt
  have hlt := lt_mul_pow_of_le hp.out.two_le hN (j := j)
  omega

theorem asRay_add {p N : ℕ} [hp : Fact p.Prime] (hN : 1 ≤ N)
    (f g : Polynomial (ZMod p)) :
    asRay p N (f + g) = asRay p N f + asRay p N g := by
  set M := max f.natDegree g.natDegree + 1
  have hfg : (f + g).natDegree + 1 ≤ M := by
    have := natDegree_add_le f g
    omega
  rw [asRay_eq_sum_range M hN (f + g) hfg,
      asRay_eq_sum_range M hN f (by omega),
      asRay_eq_sum_range M hN g (by omega),
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [coeff_add]

theorem asRay_C_mul {p N : ℕ} [hp : Fact p.Prime] (hN : 1 ≤ N)
    (c : ZMod p) (f : Polynomial (ZMod p)) :
    asRay p N (Polynomial.C c * f) = c * asRay p N f := by
  set M := f.natDegree + 1
  have hcf : (Polynomial.C c * f).natDegree + 1 ≤ M := by
    have := natDegree_C_mul_le c f
    omega
  rw [asRay_eq_sum_range M hN (Polynomial.C c * f) hcf,
      asRay_eq_sum_range M hN f le_rfl,
      Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [coeff_C_mul]

theorem asRay_zero {p N : ℕ} : asRay p N (0 : Polynomial (ZMod p)) = 0 := by
  simp [asRay]

theorem asRay_sum {p N : ℕ} [hp : Fact p.Prime] (hN : 1 ≤ N)
    {ι : Type*} (s : Finset ι) (F : ι → Polynomial (ZMod p)) :
    asRay p N (∑ i ∈ s, F i) = ∑ i ∈ s, asRay p N (F i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [asRay_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, asRay_add hN, ih]

theorem asRay_C {p N : ℕ} [hp : Fact p.Prime] (hN : 1 ≤ N) (d : ZMod p) :
    asRay p N (Polynomial.C d) = 0 := by
  rw [asRay_eq_sum_range 1 hN (Polynomial.C d) (by simp)]
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, coeff_C]
  have hN0 : N ≠ 0 := by omega
  simp [hN0]

/-- **Core Artin-Schreier Invariance:** For every prime-to-`p` ray `N`, `asRay p N` kills `g^p - g`. -/
theorem asRay_wp_eq_zero {p N : ℕ} [hp : Fact p.Prime] (hN : ¬ p ∣ N)
    (g : Polynomial (ZMod p)) :
    asRay p N (g ^ p - g) = 0 := by
  have hNpos : 1 ≤ N := by
    by_contra h
    have h0 : N = 0 := by omega
    subst h0
    exact hN (dvd_zero p)
  set M := max (g ^ p).natDegree g.natDegree + 1
  have hsub_deg : (g ^ p - g).natDegree + 1 ≤ M + 1 := by
    have h1 := natDegree_sub_le (g ^ p) g
    omega
  rw [asRay_eq_sum_range (M + 1) hNpos (g ^ p - g) hsub_deg]
  have hsplit :
      (∑ j ∈ Finset.range (M + 1), (g ^ p - g).coeff (N * p ^ j))
      = (∑ j ∈ Finset.range (M + 1), (g ^ p).coeff (N * p ^ j))
        - (∑ j ∈ Finset.range (M + 1), g.coeff (N * p ^ j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [coeff_sub]
  rw [hsplit]
  have hpow_sum :
      (∑ j ∈ Finset.range (M + 1), (g ^ p).coeff (N * p ^ j))
      = ∑ j ∈ Finset.range M, g.coeff (N * p ^ j) := by
    rw [Finset.sum_range_succ']
    have h0 : (g ^ p).coeff (N * p ^ 0) = 0 := by
      rw [pow_zero, mul_one, coeff_pow_prime_zmod]
      simp [hN]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [coeff_pow_prime_zmod]
    have hdvd : p ∣ N * p ^ (j + 1) := ⟨N * p ^ j, by rw [pow_succ]; ring⟩
    simp only [hdvd, ↓reduceIte]
    have hdiv : N * p ^ (j + 1) / p = N * p ^ j := by
      rw [pow_succ, ← mul_assoc, Nat.mul_div_cancel _ hp.out.pos]
    rw [hdiv]
  have hg_sum :
      (∑ j ∈ Finset.range (M + 1), g.coeff (N * p ^ j))
      = ∑ j ∈ Finset.range M, g.coeff (N * p ^ j) := by
    rw [Finset.sum_range_succ]
    have hlast : g.coeff (N * p ^ M) = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      have hlt := lt_mul_pow_of_le hp.out.two_le hNpos (j := M)
      omega
    rw [hlast, add_zero]
  rw [hpow_sum, hg_sum, sub_self]

theorem asRay_eq_zero_of_natDegree_lt {p N : ℕ} [hp : Fact p.Prime]
    (f : Polynomial (ZMod p)) (hdeg : f.natDegree < N) :
    asRay p N f = 0 := by
  unfold asRay
  refine Finset.sum_eq_zero ?_
  intro j _
  apply coeff_eq_zero_of_natDegree_lt
  have h1 : 1 ≤ p ^ j := Nat.one_le_pow j p hp.out.pos
  have h2 : N ≤ N * p ^ j := Nat.le_mul_of_pos_right N (by omega)
  omega

theorem asRay_eq_coeff_of_natDegree_lt_mul {p N : ℕ} [hp : Fact p.Prime] (hN : 1 ≤ N)
    (f : Polynomial (ZMod p)) (hdeg : f.natDegree < N * p) :
    asRay p N f = f.coeff N := by
  rw [asRay_eq_sum_range (f.natDegree + 2) hN f (by omega)]
  rw [Finset.sum_range_succ', pow_zero, mul_one]
  have hrest : (∑ j ∈ Finset.range (f.natDegree + 1), f.coeff (N * p ^ (j + 1))) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro j _
    apply coeff_eq_zero_of_natDegree_lt
    have h1 : p ≤ p ^ (j + 1) := by
      rw [pow_succ]
      exact Nat.le_mul_of_pos_left p (Nat.one_le_pow j p hp.out.pos)
    have h2 : N * p ≤ N * p ^ (j + 1) := Nat.mul_le_mul_left N h1
    omega
  rw [hrest, zero_add]

end ASRayFunctional

section CriticalTowerPolys

/-- Stage-`K` polynomial representation of `t_0^{-1}` in `L_K = F_p((t_K))^{perf}` (`X = t_K^{-1/p^K}`). -/
noncomputable def t0InvPoly (p K : ℕ) : Polynomial (ZMod p) :=
  ∑ r ∈ Finset.range (K + 1),
    Polynomial.C (((-1 : ZMod p) ^ r) * (Nat.choose K r : ZMod p)) * Polynomial.X ^ (p ^ (K - r))

/-- Stage-`K` Artin-Schreier root `w_0` of `w_0^p - w_0 = t_0^{-1}` in `(ZMod p)[X]` (`K ≥ 1`). -/
noncomputable def w0Poly (p K : ℕ) : Polynomial (ZMod p) :=
  ∑ r ∈ Finset.range K,
    Polynomial.C (((-1 : ZMod p) ^ r) * (Nat.choose (K - 1) r : ZMod p)) *
      Polynomial.X ^ (p ^ (K - 1 - r))

/-- Length-2 Witt (`W_2 / C_{p^2}`) carry `S_1(w^p, -w)` in characteristic `p`. -/
noncomputable def witt2CarryPoly (p : ℕ) (w : Polynomial (ZMod p)) : Polynomial (ZMod p) :=
  ∑ j ∈ Finset.Ico 1 p,
    Polynomial.C (((-1 : ZMod p) ^ (j + 1)) * ((Nat.choose p j / p : ℕ) : ZMod p)) *
      w ^ (p * (p - j) + j)

private lemma sum_pow_prime_zmod {p : ℕ} [hp : Fact p.Prime] {ι : Type*} (s : Finset ι)
    (F : ι → Polynomial (ZMod p)) :
    (∑ i ∈ s, F i) ^ p = ∑ i ∈ s, (F i) ^ p := by
  classical
  induction s using Finset.induction with
  | empty => simp [hp.out.ne_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih]

/-- **Theorem 1 (Exact Artin-Schreier Splitting at Stage `K ≥ 1`):**
`(w0Poly p K)^p - w0Poly p K = t0InvPoly p K` in `(ZMod p)[X]`. -/
theorem w0Poly_as_eq_t0InvPoly (p K : ℕ) [hp : Fact p.Prime] (hK : 1 ≤ K) :
    (w0Poly p K) ^ p - w0Poly p K = t0InvPoly p K := by
  cases K with
  | zero => omega
  | succ K' =>
    unfold w0Poly t0InvPoly
    simp only [Nat.add_sub_cancel]
    rw [sum_pow_prime_zmod]
    have hpow_term : ∀ r ∈ Finset.range (K' + 1),
        ((Polynomial.C (((-1 : ZMod p) ^ r * (Nat.choose K' r : ZMod p))) *
          Polynomial.X ^ (p ^ (K' - r))) ^ p)
        = (Polynomial.C (((-1 : ZMod p) ^ r * (Nat.choose K' r : ZMod p))) *
            Polynomial.X ^ (p ^ (K' + 1 - r))) := by
      intro r hr
      rw [Finset.mem_range] at hr
      rw [mul_pow, ← C_pow, ZMod.pow_card, ← pow_mul]
      have hexp : p ^ (K' - r) * p = p ^ (K' + 1 - r) := by
        rw [← pow_succ]
        congr 1
        omega
      rw [hexp]
    rw [Finset.sum_congr rfl hpow_term]
    rw [Finset.sum_range_succ' (fun r =>
        Polynomial.C (((-1 : ZMod p) ^ r * (Nat.choose K' r : ZMod p))) *
          Polynomial.X ^ (p ^ (K' + 1 - r))) K']
    rw [Finset.sum_range_succ (fun r =>
        Polynomial.C (((-1 : ZMod p) ^ r * (Nat.choose K' r : ZMod p))) *
          Polynomial.X ^ (p ^ (K' - r))) K']
    rw [Finset.sum_range_succ' (fun r =>
        Polynomial.C (((-1 : ZMod p) ^ r * (Nat.choose (K' + 1) r : ZMod p))) *
          Polynomial.X ^ (p ^ (K' + 1 - r))) (K' + 1)]
    rw [Finset.sum_range_succ (fun r =>
        Polynomial.C (((-1 : ZMod p) ^ (r + 1) * (Nat.choose (K' + 1) (r + 1) : ZMod p))) *
          Polynomial.X ^ (p ^ (K' + 1 - (r + 1)))) K']
    have hmid :
        (∑ r ∈ Finset.range K',
            Polynomial.C (((-1 : ZMod p) ^ (r + 1) * (Nat.choose K' (r + 1) : ZMod p))) *
              Polynomial.X ^ (p ^ (K' + 1 - (r + 1))))
        - (∑ r ∈ Finset.range K',
            Polynomial.C (((-1 : ZMod p) ^ r * (Nat.choose K' r : ZMod p))) *
              Polynomial.X ^ (p ^ (K' - r)))
        = ∑ r ∈ Finset.range K',
            Polynomial.C (((-1 : ZMod p) ^ (r + 1) * (Nat.choose (K' + 1) (r + 1) : ZMod p))) *
              Polynomial.X ^ (p ^ (K' + 1 - (r + 1))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro r _
      have hexp : K' + 1 - (r + 1) = K' - r := by omega
      rw [hexp, ← sub_mul, ← map_sub]
      congr 2
      rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring
    have h0 : ((-1 : ZMod p) ^ 0 * (Nat.choose K' 0 : ZMod p)) =
              ((-1 : ZMod p) ^ 0 * (Nat.choose (K' + 1) 0 : ZMod p)) := by simp
    have hlast : -(Polynomial.C (((-1 : ZMod p) ^ K' * (Nat.choose K' K' : ZMod p))) *
                    Polynomial.X ^ (p ^ (K' - K')))
                 = Polynomial.C (((-1 : ZMod p) ^ (K' + 1) *
                    (Nat.choose (K' + 1) (K' + 1) : ZMod p))) *
                    Polynomial.X ^ (p ^ (K' + 1 - (K' + 1))) := by
      simp only [Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self, pow_zero, pow_one,
        ← neg_mul, ← map_neg]
      congr 2
      rw [pow_succ]; ring
    rw [← hmid, h0]
    calc
      (∑ x ∈ Finset.range K',
            Polynomial.C (((-1 : ZMod p) ^ (x + 1) * (Nat.choose K' (x + 1) : ZMod p))) *
              Polynomial.X ^ (p ^ (K' + 1 - (x + 1)))) +
          Polynomial.C (((-1 : ZMod p) ^ 0 * (Nat.choose (K' + 1) 0 : ZMod p))) *
            Polynomial.X ^ (p ^ (K' + 1 - 0)) -
        ((∑ x ∈ Finset.range K',
            Polynomial.C (((-1 : ZMod p) ^ x * (Nat.choose K' x : ZMod p))) *
              Polynomial.X ^ (p ^ (K' - x))) +
          Polynomial.C (((-1 : ZMod p) ^ K' * (Nat.choose K' K' : ZMod p))) *
            Polynomial.X ^ (p ^ (K' - K')))
        = ((∑ x ∈ Finset.range K',
              Polynomial.C (((-1 : ZMod p) ^ (x + 1) * (Nat.choose K' (x + 1) : ZMod p))) *
                Polynomial.X ^ (p ^ (K' + 1 - (x + 1)))) -
            (∑ x ∈ Finset.range K',
              Polynomial.C (((-1 : ZMod p) ^ x * (Nat.choose K' x : ZMod p))) *
                Polynomial.X ^ (p ^ (K' - x)))) +
          -(Polynomial.C (((-1 : ZMod p) ^ K' * (Nat.choose K' K' : ZMod p))) *
              Polynomial.X ^ (p ^ (K' - K'))) +
          Polynomial.C (((-1 : ZMod p) ^ 0 * (Nat.choose (K' + 1) 0 : ZMod p))) *
            Polynomial.X ^ (p ^ (K' + 1 - 0)) := by abel
      _ = _ := by rw [hlast]

/-- Tail polynomial `tailPoly p M`: all terms `r = 1..M` of `t0InvPoly p M`, so
`t0InvPoly p M = X^{p^M} + tailPoly p M`. -/
private noncomputable def tailPoly (p M : ℕ) : Polynomial (ZMod p) :=
  ∑ r ∈ Finset.Ico 1 (M + 1),
    Polynomial.C (((-1 : ZMod p) ^ r) * (Nat.choose M r : ZMod p)) *
      Polynomial.X ^ (p ^ (M - r))

private lemma t0InvPoly_eq_X_pow_add_tail (p M : ℕ) :
    t0InvPoly p M = Polynomial.X ^ (p ^ M) + tailPoly p M := by
  unfold t0InvPoly tailPoly
  have hsplit : Finset.range (M + 1) = insert 0 (Finset.Ico 1 (M + 1)) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp

private lemma w0Poly_eq_t0InvPoly_pred (p K : ℕ) (hK : 1 ≤ K) :
    w0Poly p K = t0InvPoly p (K - 1) := by
  cases K with
  | zero => omega
  | succ K' =>
    unfold w0Poly t0InvPoly
    simp

private lemma natDegree_tailPoly_le (p M : ℕ) [hp : Fact p.Prime] (hM : 1 ≤ M) :
    (tailPoly p M).natDegree ≤ p ^ (M - 1) := by
  unfold tailPoly
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, ?_⟩
  intro r hr
  rw [Finset.mem_Ico] at hr
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  exact Nat.pow_le_pow_right hp.out.pos (by omega)

private lemma natDegree_t0InvPoly_le (p M : ℕ) [hp : Fact p.Prime] :
    (t0InvPoly p M).natDegree ≤ p ^ M := by
  unfold t0InvPoly
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, ?_⟩
  intro r _
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  exact Nat.pow_le_pow_right hp.out.pos (Nat.sub_le M r)

private lemma coeff_one_tailPoly (p M : ℕ) [hp : Fact p.Prime] (hM : 1 ≤ M) :
    (tailPoly p M).coeff 1 = (-1 : ZMod p) ^ M := by
  unfold tailPoly
  rw [coeff_finset_sum]
  have hmem : M ∈ Finset.Ico 1 (M + 1) := by simp [hM]
  rw [Finset.sum_eq_single M]
  · rw [Nat.sub_self, pow_zero, pow_one, coeff_C_mul, coeff_X_one, mul_one,
        Nat.choose_self, Nat.cast_one, mul_one]
  · intro r hr hne
    rw [Finset.mem_Ico] at hr
    rw [coeff_C_mul, coeff_X_pow]
    have hgt : 1 < p ^ (M - r) := by
      have hpos : 1 ≤ M - r := by omega
      have h1 : p ^ 1 ≤ p ^ (M - r) := Nat.pow_le_pow_right hp.out.pos hpos
      rw [pow_one] at h1
      have hp2 := hp.out.two_le
      omega
    have hneq : 1 ≠ p ^ (M - r) := by omega
    simp [hneq]
  · intro h; exact absurd hmem h

private lemma witt_exp_le_top (p j : ℕ) (hj1 : 1 ≤ j) (hjp : j < p) :
    p * (p - j) + j ≤ p * (p - 1) + 1 := by
  have h1 : p * (p - j) + p * j = p * p := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hjp.le]
  have h2 : p * (p - 1) + p * 1 = p * p := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have h3 : (p - 1) * 1 ≤ (p - 1) * j := Nat.mul_le_mul_left (p - 1) hj1
  have h4 : (p - 1) * j + j = p * j := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left j (by omega : 0 < p))]
  omega

private lemma witt_exp_le_non_top (p j : ℕ) (hj2 : 2 ≤ j) (hjp : j < p) :
    p * (p - j) + j ≤ p * (p - 1) := by
  have h1 : p * (p - j) + p * j = p * p := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hjp.le]
  have h2 : p * (p - 1) + p = p * p := by
    have : p * (p - 1) + p * 1 = p * p := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : 1 ≤ p)]
    omega
  have h3 : (p - 1) * 2 ≤ (p - 1) * j := Nat.mul_le_mul_left (p - 1) hj2
  have h4 : (p - 1) * j + j = p * j := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left j (by omega : 0 < p))]
  omega

/-- **General Binomial Top-Ray Coefficient Lemma:**
For `M ≥ 1` and `m ≥ 1`, `((t0InvPoly p M) ^ m).coeff ((m - 1) * p^M + 1) = (m : ZMod p) * (-1)^M`. -/
theorem coeff_t0InvPoly_pow_topRay (p M m : ℕ) [hp : Fact p.Prime] (hM : 1 ≤ M) (hm : 1 ≤ m) :
    ((t0InvPoly p M) ^ m).coeff ((m - 1) * p ^ M + 1) = (m : ZMod p) * (-1 : ZMod p) ^ M := by
  rw [t0InvPoly_eq_X_pow_add_tail, add_pow, coeff_finset_sum]
  set N := (m - 1) * p ^ M + 1
  have hmem : m - 1 ∈ Finset.range (m + 1) := by rw [Finset.mem_range]; omega
  rw [Finset.sum_eq_single (m - 1)]
  · have hsub : m - (m - 1) = 1 := by omega
    rw [hsub, pow_one, ← pow_mul, mul_comm (p ^ M) (m - 1)]
    have hch : Nat.choose m (m - 1) = m := by
      cases m with
      | zero => omega
      | succ m' => simp [Nat.choose_succ_self_right]
    rw [hch]
    rw [mul_comm _ (↑m : Polynomial (ZMod p)), ← mul_assoc]
    have hcast : (↑m : Polynomial (ZMod p)) = Polynomial.C (m : ZMod p) := by simp
    rw [hcast, mul_assoc, coeff_C_mul, mul_comm (Polynomial.X ^ ((m - 1) * p ^ M)) (tailPoly p M)]
    have hN_eq : N = 1 + (m - 1) * p ^ M := by omega
    rw [hN_eq, coeff_mul_X_pow, coeff_one_tailPoly p M hM]
  · intro s hs hne
    rw [Finset.mem_range] at hs
    by_cases hsm : s = m
    · rw [hsm]
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, ← pow_mul]
      rw [coeff_X_pow]
      have hpM : 2 ≤ p ^ M := by
        have h1 : p ^ 1 ≤ p ^ M := Nat.pow_le_pow_right hp.out.pos hM
        rw [pow_one] at h1
        have := hp.out.two_le
        omega
      have hlt : N < p ^ M * m := by
        have h1 : (m - 1) * p ^ M + p ^ M = m * p ^ M := by
          cases m with
          | zero => omega
          | succ m' => simp; ring
        have h2 : p ^ M * m = m * p ^ M := mul_comm _ _
        omega
      have hneN : N ≠ p ^ M * m := by omega
      simp [hneN]
    · apply coeff_eq_zero_of_natDegree_lt
      have hdeg1 : ((Polynomial.X ^ (p ^ M)) ^ s * (tailPoly p M) ^ (m - s) *
          (Nat.choose m s : Polynomial (ZMod p))).natDegree
          ≤ s * p ^ M + (m - s) * p ^ (M - 1) := by
        calc
          ((Polynomial.X ^ (p ^ M)) ^ s * (tailPoly p M) ^ (m - s) *
              (Nat.choose m s : Polynomial (ZMod p))).natDegree
            ≤ ((Polynomial.X ^ (p ^ M)) ^ s * (tailPoly p M) ^ (m - s)).natDegree +
              (Nat.choose m s : Polynomial (ZMod p)).natDegree := natDegree_mul_le
          _ = ((Polynomial.X ^ (p ^ M)) ^ s * (tailPoly p M) ^ (m - s)).natDegree := by
              have hC : (Nat.choose m s : Polynomial (ZMod p)) =
                  Polynomial.C (Nat.choose m s : ZMod p) := by simp
              rw [hC, natDegree_C, add_zero]
          _ ≤ ((Polynomial.X ^ (p ^ M)) ^ s).natDegree +
              ((tailPoly p M) ^ (m - s)).natDegree := natDegree_mul_le
          _ ≤ s * p ^ M + (m - s) * p ^ (M - 1) := by
              apply Nat.add_le_add
              · rw [← pow_mul, natDegree_X_pow, mul_comm]
              · exact (natDegree_pow_le).trans
                  (Nat.mul_le_mul_left (m - s) (natDegree_tailPoly_le p M hM))
      have hpM_eq : p ^ M = p * p ^ (M - 1) := by
        cases M with
        | zero => omega
        | succ M' => simp [pow_succ, mul_comm]
      have hcomp : s * p ^ M + (m - s) * p ^ (M - 1) ≤ (m - 1) * p ^ M := by
        have hstep1 : m - s ≤ (m - 1 - s) * p := by
          have hp2 := hp.out.two_le
          have : (m - 1 - s) * 2 ≤ (m - 1 - s) * p := Nat.mul_le_mul_left _ hp2
          omega
        have hstep2 : (m - s) * p ^ (M - 1) ≤ (m - 1 - s) * p ^ M := by
          rw [hpM_eq, ← mul_assoc]
          exact Nat.mul_le_mul_right _ hstep1
        have hstep3 : s * p ^ M + (m - 1 - s) * p ^ M = (m - 1) * p ^ M := by
          rw [← add_mul]
          congr 1
          omega
        omega
      omega
  · intro h; exact absurd hmem h

private lemma natDegree_witt2CarryPoly_le (p K : ℕ) [hp : Fact p.Prime] (hK : 1 ≤ K) :
    (witt2CarryPoly p (w0Poly p K)).natDegree ≤ (p * (p - 1) + 1) * p ^ (K - 1) := by
  have hw0_deg : (w0Poly p K).natDegree ≤ p ^ (K - 1) := by
    rw [w0Poly_eq_t0InvPoly_pred p K hK]
    exact natDegree_t0InvPoly_le p (K - 1)
  unfold witt2CarryPoly
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, ?_⟩
  intro j hj
  rw [Finset.mem_Ico] at hj
  refine (natDegree_C_mul_le _ _).trans ((natDegree_pow_le).trans ?_)
  exact (Nat.mul_le_mul_left _ hw0_deg).trans
    (Nat.mul_le_mul_right _ (witt_exp_le_top p j hj.1 hj.2))

/-- **Theorem 2 (All-Prime `W_2 / C_{p^2}` Carry Top-Ray Theorem):**
For EVERY prime `p` and EVERY stage `K ≥ 1`, let `N_carry := (p - 1) * p^K + 1`:
  `asRay p N_carry (witt2CarryPoly p (w0Poly p K)) = (-1)^{K - 1} ≠ 0`! -/
theorem asRay_witt2CarryPoly_eq (p K : ℕ) [hp : Fact p.Prime] (hK : 1 ≤ K) :
    asRay p ((p - 1) * p ^ K + 1) (witt2CarryPoly p (w0Poly p K)) = (-1 : ZMod p) ^ (K - 1) := by
  set N := (p - 1) * p ^ K + 1
  have hNpos : 1 ≤ N := by omega
  have hp2 : 2 ≤ p := hp.out.two_le
  have hw0_deg : (w0Poly p K).natDegree ≤ p ^ (K - 1) := by
    rw [w0Poly_eq_t0InvPoly_pred p K hK]
    exact natDegree_t0InvPoly_le p (K - 1)
  have hcarry_deg := natDegree_witt2CarryPoly_le p K hK
  have hpK_eq : p ^ K = p * p ^ (K - 1) := by
    cases K with
    | zero => omega
    | succ K' => simp [pow_succ, mul_comm]
  have hdeg_lt_Np : (witt2CarryPoly p (w0Poly p K)).natDegree < N * p := by
    have h1 : p * (p - 1) + 1 ≤ (p - 1) * p * p := by
      have hm1 : 1 ≤ p - 1 := by omega
      have h2 : p * (p - 1) * 2 ≤ p * (p - 1) * p := Nat.mul_le_mul_left _ hp2
      have h3 : 1 ≤ p * (p - 1) := Nat.mul_pos (by omega) hm1
      have h4 : p * (p - 1) * p = (p - 1) * p * p := by ring
      omega
    have hmul : (p * (p - 1) + 1) * p ^ (K - 1) ≤ ((p - 1) * p * p) * p ^ (K - 1) :=
      Nat.mul_le_mul_right _ h1
    have hNp : N * p = ((p - 1) * p * p) * p ^ (K - 1) + p := by
      change ((p - 1) * p ^ K + 1) * p = _
      rw [hpK_eq]; ring
    have hppos : 0 < p := hp.out.pos
    omega
  rw [asRay_eq_coeff_of_natDegree_lt_mul hNpos _ hdeg_lt_Np]
  unfold witt2CarryPoly
  rw [coeff_finset_sum]
  have h1mem : 1 ∈ Finset.Ico 1 p := by simp [hp.out.one_lt]
  rw [Finset.sum_eq_single 1]
  · simp only [Nat.choose_one_right, Nat.div_self hp.out.pos, Nat.cast_one, mul_one,
      show (1 + 1 : ℕ) = 2 by rfl, neg_one_sq, map_one, one_mul]
    by_cases hK1 : K = 1
    · subst hK1
      have hw0_1 : w0Poly p 1 = Polynomial.X := by
        unfold w0Poly
        simp
      rw [hw0_1, coeff_X_pow]
      have hN1 : N = p * (p - 1) + 1 := by
        change (p - 1) * p ^ 1 + 1 = p * (p - 1) + 1
        ring
      simp [hN1]
    · have hM : 1 ≤ K - 1 := by omega
      have hm : 1 ≤ p * (p - 1) + 1 := by omega
      rw [w0Poly_eq_t0InvPoly_pred p K hK]
      have hN_rewrite : N = (p * (p - 1) + 1 - 1) * p ^ (K - 1) + 1 := by
        change (p - 1) * p ^ K + 1 = (p * (p - 1)) * p ^ (K - 1) + 1
        rw [hpK_eq]; ring
      rw [hN_rewrite, coeff_t0InvPoly_pow_topRay p (K - 1) (p * (p - 1) + 1) hM hm]
      have hcast : ((p * (p - 1) + 1 : ℕ) : ZMod p) = 1 := by
        push_cast
        simp
      rw [hcast, one_mul]
  · intro j hj hne
    rw [Finset.mem_Ico] at hj
    have hj2 : 2 ≤ j := by omega
    apply coeff_eq_zero_of_natDegree_lt
    have hdeg_j : (Polynomial.C (((-1 : ZMod p) ^ (j + 1) *
        ((Nat.choose p j / p : ℕ) : ZMod p))) *
        (w0Poly p K) ^ (p * (p - j) + j)).natDegree
        ≤ (p * (p - j) + j) * p ^ (K - 1) :=
      (natDegree_C_mul_le _ _).trans ((natDegree_pow_le).trans (Nat.mul_le_mul_left _ hw0_deg))
    have h1 : (p * (p - j) + j) * p ^ (K - 1) ≤ (p * (p - 1)) * p ^ (K - 1) :=
      Nat.mul_le_mul_right _ (witt_exp_le_non_top p j hj2 hj.2)
    have h2 : (p * (p - 1)) * p ^ (K - 1) = (p - 1) * p ^ K := by
      rw [hpK_eq]; ring
    omega
  · intro h; exact absurd h1mem h

/-- **Theorem 3 (Stage-0 Pole Top-Ray Theorem):**
For EVERY prime `p`, EVERY stage `K ≥ 1`, and EVERY `m ≥ 2` with `¬ p ∣ m`:
  `asRay p ((m - 1) * p^K + 1) ((t0InvPoly p K)^m) = (m : ZMod p) * (-1)^K ≠ 0`! -/
theorem asRay_t0InvPoly_pow_eq (p K m : ℕ) [hp : Fact p.Prime] (hK : 1 ≤ K)
    (hm : 2 ≤ m) (hndvd : ¬ p ∣ m) :
    asRay p ((m - 1) * p ^ K + 1) ((t0InvPoly p K) ^ m) = (m : ZMod p) * (-1 : ZMod p) ^ K := by
  set N := (m - 1) * p ^ K + 1
  have hNpos : 1 ≤ N := by omega
  have hdeg_le : ((t0InvPoly p K) ^ m).natDegree ≤ m * p ^ K :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left m (natDegree_t0InvPoly_le p K))
  have hdeg_lt_Np : ((t0InvPoly p K) ^ m).natDegree < N * p := by
    have hcoeff_lt : m ≤ (m - 1) * p := by
      by_cases hp2 : p = 2
      · subst hp2
        have hm3 : 3 ≤ m := by
          by_contra h
          have : m = 2 := by omega
          subst this; exact hndvd (dvd_refl 2)
        omega
      · have hp3 : 3 ≤ p := by
          have := hp.out.two_le; omega
        have h1 : (m - 1) * 3 ≤ (m - 1) * p := Nat.mul_le_mul_left (m - 1) hp3
        omega
    have hmul : m * p ^ K ≤ (m - 1) * p ^ K * p := by
      calc m * p ^ K ≤ ((m - 1) * p) * p ^ K := Nat.mul_le_mul_right _ hcoeff_lt
        _ = (m - 1) * p ^ K * p := by ring
    have hppos : 0 < p := hp.out.pos
    have hNp : N * p = (m - 1) * p ^ K * p + p := by
      change ((m - 1) * p ^ K + 1) * p = _; ring
    omega
  rw [asRay_eq_coeff_of_natDegree_lt_mul hNpos _ hdeg_lt_Np]
  exact coeff_t0InvPoly_pow_topRay p K m hK (by omega)

/-- **MAIN THEOREM (All-Prime Length-2 Witt `W_2 / C_{p^2}` Non-Splitting in `RCrit p`):**
For EVERY prime `p`, EVERY stage `K ≥ 1`, EVERY finite set `S` of prime-to-`p` pole orders,
EVERY `c : ℕ → ZMod p`, EVERY `g : (ZMod p)[X]`, and EVERY `d : ZMod p`:
  `∑_{m ∈ S} C (c m) * (t0InvPoly p K)^m + witt2CarryPoly p (w0Poly p K) ≠ g^p - g + C d`. -/
theorem all_prime_W2_carry_never_splits_in_RCrit
    (p K : ℕ) [hp : Fact p.Prime] (hK : 1 ≤ K)
    (S : Finset ℕ) (hS : ∀ m ∈ S, ¬ p ∣ m) (c : ℕ → ZMod p)
    (g : Polynomial (ZMod p)) (d : ZMod p) :
    (∑ m ∈ S, Polynomial.C (c m) * (t0InvPoly p K) ^ m) + witt2CarryPoly p (w0Poly p K)
      ≠ g ^ p - g + Polynomial.C d := by
  intro heq
  have hp2 : 2 ≤ p := hp.out.two_le
  have hneg1_ne : ∀ n : ℕ, ((-1 : ZMod p) ^ n) ≠ 0 := by
    intro n
    exact pow_ne_zero n (by intro h; have := neg_eq_zero.mp h; exact one_ne_zero this)
  have hRHS_zero : ∀ N : ℕ, ¬ p ∣ N → asRay p N (g ^ p - g + Polynomial.C d) = 0 := by
    intro N hN
    have hNpos : 1 ≤ N := by
      by_contra h
      have h0 : N = 0 := by omega
      subst h0
      exact hN (dvd_zero p)
    rw [asRay_add hNpos, asRay_wp_eq_zero hN g, asRay_C hNpos d, add_zero]
  classical
  let Sbig := S.filter (fun m => p < m ∧ c m ≠ 0)
  by_cases hbig : Sbig.Nonempty
  · set mmax := Sbig.max' hbig
    have hmmax_mem : mmax ∈ Sbig := Finset.max'_mem Sbig hbig
    have hmmax_S : mmax ∈ S := (Finset.mem_filter.mp hmmax_mem).1
    have hmmax_gt_p : p < mmax := (Finset.mem_filter.mp hmmax_mem).2.1
    have hcmax_ne : c mmax ≠ 0 := (Finset.mem_filter.mp hmmax_mem).2.2
    have hmmax_ndvd : ¬ p ∣ mmax := hS mmax hmmax_S
    set N := (mmax - 1) * p ^ K + 1
    have hNpos : 1 ≤ N := by omega
    have hN_ndvd : ¬ p ∣ N := by
      intro hdvd
      have hd1 : p ∣ (mmax - 1) * p ^ K := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
      have hd2 : p ∣ 1 := (Nat.dvd_add_right hd1).mp hdvd
      exact hp.out.not_dvd_one hd2
    have hray := congrArg (asRay p N) heq
    rw [hRHS_zero N hN_ndvd, asRay_add hNpos, asRay_sum hNpos] at hray
    have hcarry_zero : asRay p N (witt2CarryPoly p (w0Poly p K)) = 0 := by
      apply asRay_eq_zero_of_natDegree_lt
      have hcarry_deg := natDegree_witt2CarryPoly_le p K hK
      have hpK_eq : p ^ K = p * p ^ (K - 1) := by
        cases K with
        | zero => omega
        | succ K' => simp [pow_succ, mul_comm]
      have h1 : p * (p - 1) + 1 ≤ p * p := by
        have : p * (p - 1) + p = p * p := by
          have : p * (p - 1) + p * 1 = p * p := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : 1 ≤ p)]
          omega
        omega
      have h2 : (p * (p - 1) + 1) * p ^ (K - 1) ≤ p * p ^ K := by
        rw [hpK_eq]
        calc (p * (p - 1) + 1) * p ^ (K - 1)
            ≤ (p * p) * p ^ (K - 1) := Nat.mul_le_mul_right _ h1
          _ = p * (p * p ^ (K - 1)) := by ring
      have h3 : p * p ^ K ≤ (mmax - 1) * p ^ K := Nat.mul_le_mul_right _ (by omega)
      omega
    have hsum_eq : (∑ m ∈ S, asRay p N (Polynomial.C (c m) * (t0InvPoly p K) ^ m))
        = c mmax * ((mmax : ZMod p) * (-1 : ZMod p) ^ K) := by
      rw [Finset.sum_eq_single mmax]
      · rw [asRay_C_mul hNpos, asRay_t0InvPoly_pow_eq p K mmax hK (by omega) hmmax_ndvd]
      · intro m hm hne
        rw [asRay_C_mul hNpos]
        by_cases hcm : c m = 0
        · rw [hcm, zero_mul]
        · have hm_lt : m < mmax := by
            by_cases hmp : p < m
            · have hm_big : m ∈ Sbig := Finset.mem_filter.mpr ⟨hm, hmp, hcm⟩
              have hle : m ≤ mmax := Finset.le_max' Sbig m hm_big
              omega
            · omega
          have hdeg_lt : ((t0InvPoly p K) ^ m).natDegree < N := by
            have h1 : ((t0InvPoly p K) ^ m).natDegree ≤ m * p ^ K :=
              natDegree_pow_le.trans (Nat.mul_le_mul_left m (natDegree_t0InvPoly_le p K))
            have h2 : m * p ^ K ≤ (mmax - 1) * p ^ K := Nat.mul_le_mul_right _ (by omega)
            omega
          rw [asRay_eq_zero_of_natDegree_lt _ hdeg_lt, mul_zero]
      · intro h; exact absurd hmmax_S h
    rw [hsum_eq, hcarry_zero, add_zero] at hray
    have hmmax_cast_ne : (mmax : ZMod p) ≠ 0 := by
      intro h0
      exact hmmax_ndvd ((ZMod.natCast_eq_zero_iff mmax p).mp h0)
    have hprod_ne : c mmax * ((mmax : ZMod p) * (-1 : ZMod p) ^ K) ≠ 0 :=
      mul_ne_zero hcmax_ne (mul_ne_zero hmmax_cast_ne (hneg1_ne K))
    exact hprod_ne hray
  · set N := (p - 1) * p ^ K + 1
    have hNpos : 1 ≤ N := by omega
    have hN_ndvd : ¬ p ∣ N := by
      intro hdvd
      have hd1 : p ∣ (p - 1) * p ^ K := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
      have hd2 : p ∣ 1 := (Nat.dvd_add_right hd1).mp hdvd
      exact hp.out.not_dvd_one hd2
    have hray := congrArg (asRay p N) heq
    rw [hRHS_zero N hN_ndvd, asRay_add hNpos, asRay_sum hNpos,
        asRay_witt2CarryPoly_eq p K hK] at hray
    have hsum_zero : (∑ m ∈ S, asRay p N (Polynomial.C (c m) * (t0InvPoly p K) ^ m)) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro m hm
      rw [asRay_C_mul hNpos]
      by_cases hcm : c m = 0
      · rw [hcm, zero_mul]
      · have hm_le_p : m ≤ p := by
          by_contra hgt
          push Not at hgt
          exact hbig ⟨m, Finset.mem_filter.mpr ⟨hm, hgt, hcm⟩⟩
        have hm_lt_p : m < p := by
          have hne : m ≠ p := fun h => hS m hm (h ▸ dvd_refl p)
          omega
        have hdeg_lt : ((t0InvPoly p K) ^ m).natDegree < N := by
          have h1 : ((t0InvPoly p K) ^ m).natDegree ≤ m * p ^ K :=
            natDegree_pow_le.trans (Nat.mul_le_mul_left m (natDegree_t0InvPoly_le p K))
          have h2 : m * p ^ K ≤ (p - 1) * p ^ K := Nat.mul_le_mul_right _ (by omega)
          omega
        rw [asRay_eq_zero_of_natDegree_lt _ hdeg_lt, mul_zero]
    rw [hsum_zero, zero_add] at hray
    exact hneg1_ne (K - 1) hray

end CriticalTowerPolys

end MVLean.Research.Wave11.Dreamer.AllPrimeW2
