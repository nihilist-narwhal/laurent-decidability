import MVLean.Algebra.ValuedFields.Henselian
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Split-Multiplicative Tate Curves and Variable Divisibility Barriers

This module formalizes the algebraic, valuation-theoretic, characteristic-$p$, and
definability-barrier foundations for **Referee Recommendation B** on the Negative
(Undecidability) Track of the $\mathbb{F}_p((t))$ decidability problem: attacking variable
divisibility via the universal split-multiplicative Tate curve family
$$E_a : y^2 + x y = x^3 + a \qquad (a \in \mathfrak{m} \setminus \{0\}).$$

## Main Results

1. **Universal Minimal Integral Tate Family (All Characteristics, Including $p = 2, 3$ and Mixed Char):**
   * `tateCurve a`: the Weierstrass curve $y^2 + x y = x^3 + a$ with exact invariants
     `tateCurve_c₄` ($c_4 = 1$) and `tateCurve_Δ` ($\Delta = -a(1 + 432 a)$).
   * `val_tateCurve_Δ`, `tateCurve_Δ_ne_zero`, `tateCurve_isElliptic`: for ANY valued field
     $(K, v)$ of ANY characteristic and any $a \in K^\times$ with $v(a) < 1$,
     $v(\Delta(E_a)) = v(a)$ and $E_a$ is an elliptic curve (`IsElliptic`).
   * `tateCurveInt_map_res`, `tateCurveZero_singular_iff`, `tateCurveZero_tangent_cone`:
     reduction modulo $\mathfrak{m}$ is the nodal cubic $y^2 + x y = x^3$ with unique singular
     point $(0, 0)$ and split tangent cone $y(y + x) = 0$ in EVERY characteristic.

2. **Exact Valuation Trichotomy and Subgroup Theorems (No Henselian / DVR / Char Hypothesis):**
   * `tateCurve_val_one_lt_iff`, `tateCurve_val_eq_one_iff`, `tateCurve_val_lt_one_iff`:
     every affine point $(x, y) \in E_a(K)$ falls into one of three sharply characterized strata
     determined by $v(x)$ alone:
     - formal group ($1 < v(x) \iff 1 < v(y)$, with $v(y)^2 = v(x)^3$),
     - unit nonsingular locus ($v(x) = 1 \iff v(y) = 1$, with $v(y + x) = 1$),
     - singular tube ($v(x) < 1 \iff v(y) < 1$).
   * `formalGroupSubgroup` and `nonsingularSubgroup`: both $E_a^1(K)$ and $E_a^0(K)$ are genuine
     `AddSubgroup`s of Mathlib's `WeierstrassCurve.Affine.Point` group $E_a(K)$ over ANY valued
     field of ANY characteristic, proved purely algebraically via exact chord/tangent Vieta
     identities (hence holding verbatim in $\mathbb{Q}_p$ as well as $\mathbb{F}_p((t))$!).

3. **Exact Ring-Definable Node Chart Bijection (Any Henselian Valued Field, All Characteristics):**
   * `nodeChartEquiv`: canonical bijection between the singular tube $E_a(K) \setminus E_a^0(K)$
     and the open hyperbola $\{(U, V) \in \mathfrak{m}^2 \mid U V = a\}$, via Hensel lifting of
     $h(h+1) = x$ and $h(h+1)(1+2h) = V - U$ (derivative $1 \pmod{\mathfrak{m}}$ in all char).
   * `nodeChartEquiv_neg`: elliptic negation $-(x, y) = (x, -y - x)$ intertwines with
     $(U, V) \mapsto (-V, -U)$.
   * `nodeChart_val_bounds` and `nodeChart_val_surj`: $v(a) < v(U) < 1$ with $v(U) v(V) = v(a)$,
     realizing every intermediate valuation $\gamma \in (v(a), 1)$.

4. **Characteristic-$p$ Frobenius and Exact Closed-Form Verschiebung ($p = 2, 3$):**
   * `frobeniusHom`: in characteristic $p$, $F_p(x, y) = (x^p, y^p)$ is a group homomorphism
     $E_a(K) \to+ E_{a^p}(K)$ preserving $E_a^0(K)$ and acting on the node chart by
     $(U, V) \mapsto (U^p, V^p)$ (`frobenius_nodeChart`).
   * `charTwo_twoTorsion_iff`: in characteristic $2$, $E_a(K)$ has a nonzero $2$-torsion point
     iff $a$ is a square in $K$.
   * `verschiebungCharTwo_equation` and `verschiebungCharTwo_comp_frobenius`: exact closed-form
     Verschiebung $V_2 : E_{a^2}(K) \to E_a(K)$ satisfying $V_2(F_2(P)) = P + P$.
   * `charThree_threeTorsion_of_cube` and `verschiebungCharThree_equation`: exact $K$-rational
     $3$-torsion $(-a, 0) \in E_{a^3}(K)$ and exact closed-form Verschiebung
     $V_3 : E_{a^3}(K) \to E_a(K)$.

5. **Positive Divisibility Reductions and Sharp Definability / Cancellation Barriers:**
   * `grothendieck_annihilator_eq_iff`, `divisibility_via_grothendieck_annihilator`, and
     `mul_from_divisibility_lcm`: the zero locus of the Grothendieck component pairing
     $n \mid i j$ on $[0, n)$ recovers variable divisibility $i \mid n$ and multiplication on $\mathbb{N}$.
   * `bounded_periodic_barrier`: for any uniform period bound $P \ge 1$ and bend/transition bound
     $B$, there exist a prime $q > P$ and $n = q(B + 3)$ such that the subgroup $q\mathbb{Z}/n\mathbb{Z}$
     exhibits strictly more than $B$ periodicity failures at shift $P$ — obstructing all uniformly
     bounded-complexity tropical/Kummer/one-row-Artin–Schreier/finite-curve-image probes.
   * `principalUnits_torsionFree_charP` and `charP_kummer_spoof`: in characteristic $p$, $1 + \mathfrak{m}$
     is unconditionally torsion-free; for ANY $N \ge 1$ (including $p \mid N$!), $s' = q^n w^N$
     shares exact valuation and Kummer class in $K^\times / (K^\times)^N$ (and arbitrarily close
     relative precision) with $s = q^n$, yet is never commensurable with $q$ (not isogenous).
   * `bounded_period_character_vanishes`: every character $\chi : \mathbb{Z}/n\mathbb{Z} \to A$
     of exponent dividing $B$ vanishes identically whenever $\gcd(n, B) = 1$.
-/

namespace MVLean.Research.LaurentDecidability.TateDiv

open Polynomial WeierstrassCurve WeierstrassCurve.Affine MVLean.Algebra.ValuedFields

universe u v

/-! ## Section 1: The Universal Split-Multiplicative Tate Family $E_a$ -/

section UniversalModel

/-- The universal minimal integral split-multiplicative Tate curve $E_a : y^2 + x y = x^3 + a$
over any commutative ring $R$. -/
def tateCurve {R : Type u} [CommRing R] (a : R) : WeierstrassCurve R :=
  ⟨1, 0, 0, 0, a⟩

variable {R : Type u} [CommRing R] (a : R)

@[simp] lemma tateCurve_a₁ : (tateCurve a).a₁ = 1 := rfl
@[simp] lemma tateCurve_a₂ : (tateCurve a).a₂ = 0 := rfl
@[simp] lemma tateCurve_a₃ : (tateCurve a).a₃ = 0 := rfl
@[simp] lemma tateCurve_a₄ : (tateCurve a).a₄ = 0 := rfl
@[simp] lemma tateCurve_a₆ : (tateCurve a).a₆ = a := rfl

@[simp] lemma tateCurve_b₂ : (tateCurve a).b₂ = 1 := by
  simp [WeierstrassCurve.b₂, tateCurve]

@[simp] lemma tateCurve_b₄ : (tateCurve a).b₄ = 0 := by
  simp [WeierstrassCurve.b₄, tateCurve]

@[simp] lemma tateCurve_b₆ : (tateCurve a).b₆ = 4 * a := by
  simp [WeierstrassCurve.b₆, tateCurve]

@[simp] lemma tateCurve_b₈ : (tateCurve a).b₈ = a := by
  simp [WeierstrassCurve.b₈, tateCurve]

@[simp] theorem tateCurve_c₄ : (tateCurve a).c₄ = 1 := by
  simp [WeierstrassCurve.c₄]

theorem tateCurve_c₆ : (tateCurve a).c₆ = -1 - 864 * a := by
  simp only [WeierstrassCurve.c₆, tateCurve_b₂, tateCurve_b₄, tateCurve_b₆]
  ring

theorem tateCurve_Δ : (tateCurve a).Δ = -a * (1 + 432 * a) := by
  simp only [WeierstrassCurve.Δ, tateCurve_b₂, tateCurve_b₄, tateCurve_b₆, tateCurve_b₈]
  ring

lemma tateCurve_equation_iff (x y : R) :
    (tateCurve a).toAffine.Equation x y ↔ y ^ 2 + x * y = x ^ 3 + a := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [tateCurve]

@[simp] lemma tateCurve_negY (x y : R) :
    (tateCurve a).toAffine.negY x y = -y - x := by
  simp [WeierstrassCurve.Affine.negY, tateCurve]

lemma tateCurve_map {S : Type v} [CommRing S] (f : R →+* S) :
    (tateCurve a).map f = tateCurve (f a) := by
  ext <;> simp [tateCurve]

/-- Over ANY field $k$ (including characteristics $2$ and $3$), the reduced nodal cubic
$E_0 : y^2 + x y = x^3$ has $(0, 0)$ as its UNIQUE affine singular point. -/
theorem tateCurveZero_singular_iff {k : Type u} [Field k] (x y : k) :
    ((tateCurve (0 : k)).toAffine.Equation x y ∧
      ¬ (tateCurve (0 : k)).toAffine.Nonsingular x y) ↔ x = 0 ∧ y = 0 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', tateCurve_equation_iff]
  simp only [tateCurve_a₁, tateCurve_a₂, tateCurve_a₃, tateCurve_a₄, one_mul, mul_zero,
    zero_mul, add_zero]
  constructor
  · rintro ⟨heq, hsing⟩
    have hboth : (y - 3 * x ^ 2 = 0) ∧ (2 * y + x = 0) := by
      by_contra h
      apply hsing
      refine ⟨by linear_combination heq, ?_⟩
      push Not at h
      by_cases h1 : y - 3 * x ^ 2 = 0
      · exact Or.inr (h h1)
      · exact Or.inl h1
    rcases hboth with ⟨h1, h2⟩
    have hy_eq : y = 3 * x ^ 2 := sub_eq_zero.mp h1
    have h6 : x * (6 * x + 1) = 0 := by linear_combination h2 - 2 * h1
    have hcub : x ^ 3 * (9 * x + 2) = 0 := by
      have := heq
      rw [hy_eq] at this
      linear_combination this
    have hx0 : x = 0 := by
      by_contra hx
      have h6' : 6 * x + 1 = 0 := (mul_eq_zero.mp h6).resolve_left hx
      have h9' : 9 * x + 2 = 0 := (mul_eq_zero.mp hcub).resolve_left (pow_ne_zero 3 hx)
      have h10 : (1 : k) = 0 := by linear_combination 2 * h9' - 3 * h6'
      exact one_ne_zero h10
    exact ⟨hx0, by rw [hy_eq, hx0]; ring⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨by ring, ?_⟩
    rintro ⟨_, h | h⟩ <;> simp at h

/-- Split tangent cone identity for the nodal cubic $E_0$: $y^2 + x y = y (y + x)$ in every ring. -/
theorem tateCurveZero_tangent_cone (x y : R) :
    y ^ 2 + x * y = y * (y + x) := by
  ring

end UniversalModel

section ValuedFieldInvariants

variable {K : Type u} [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀)

private lemma mul_le_mul_left_val {x y z : Γ₀} (h : y ≤ z) : x * y ≤ x * z :=
  mul_le_mul' le_rfl h

private lemma mul_le_mul_right_val {x y z : Γ₀} (h : x ≤ y) : x * z ≤ y * z :=
  mul_le_mul' h le_rfl

private lemma mul_lt_one_val {x y : Γ₀} (hx : x < 1) (hy : y < 1) : x * y < 1 := by
  calc x * y ≤ x * 1 := mul_le_mul_left_val hy.le
    _ = x := mul_one x
    _ < 1 := hx

/-- Every natural number cast has valuation $\le 1$ in any valued field (both equicharacteristic
and mixed characteristic). -/
lemma val_natCast_le_one (n : ℕ) : v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (v.map_add _ _).trans (max_le ih (by simp))

/-- Every integer cast has valuation $\le 1$ in any valued field. -/
lemma val_intCast_le_one (z : ℤ) : v (z : K) ≤ 1 := by
  cases z with
  | ofNat n => simpa using val_natCast_le_one v n
  | negSucc n =>
    rw [Int.cast_negSucc, v.map_neg]
    exact val_natCast_le_one v (n + 1)

/-- For any $a \in K$ with $v(a) < 1$ (in ANY characteristic, including $p = 2, 3$ and mixed
characteristic $(0, p)$), $v(1 + 432 a) = 1$. -/
theorem val_one_add_432_mul {a : K} (ha : v a < 1) :
    v (1 + 432 * a) = 1 := by
  have h432 : v ((432 : ℕ) : K) ≤ 1 := val_natCast_le_one v 432
  have hlt : v (432 * a) < 1 := by
    rw [v.map_mul]
    calc v (432 : K) * v a ≤ 1 * v a := mul_le_mul_right_val h432
      _ = v a := one_mul _
      _ < 1 := ha
  have hsub : v ((1 + 432 * a) - 1) < v (1 : K) := by
    simpa [add_sub_cancel_left] using hlt
  simpa using val_eq_of_val_sub_lt v hsub

/-- **Exact Discriminant Valuation Theorem (All Characteristics):**
For any valued field $(K, v)$ and any $a \in K$ with $v(a) < 1$, $v(\Delta(E_a)) = v(a)$. -/
theorem val_tateCurve_Δ {a : K} (ha : v a < 1) :
    v (tateCurve a).Δ = v a := by
  rw [tateCurve_Δ, v.map_mul, v.map_neg, val_one_add_432_mul v ha, mul_one]

/-- For any $a \in K^\times$ with $v(a) < 1$, $\Delta(E_a) \ne 0$, so $E_a$ is a genuine elliptic
curve over $K$ in EVERY characteristic (including $p = 2, 3$ and mixed char $(0, p)$). -/
theorem tateCurve_Δ_ne_zero {a : K} (ha0 : a ≠ 0) (ha : v a < 1) :
    (tateCurve a).Δ ≠ 0 := by
  intro h0
  have hv0 : v (tateCurve a).Δ = 0 := by rw [h0, v.map_zero]
  rw [val_tateCurve_Δ v ha] at hv0
  exact ha0 (v.zero_iff.mp hv0)

/-- The `IsElliptic` witness for $E_a$ whenever $a \ne 0$ and $v(a) < 1$. -/
theorem tateCurve_isElliptic {a : K} (ha0 : a ≠ 0) (ha : v a < 1) :
    (tateCurve a).IsElliptic :=
  ⟨Units.mk0 (tateCurve a).Δ (tateCurve_Δ_ne_zero v ha0 ha), rfl⟩

/-- The integral model of $E_a$ over `ValRing v` when $v(a) \le 1$. -/
def tateCurveInt {a : K} (ha : v a ≤ 1) : WeierstrassCurve (ValRing v) :=
  tateCurve ⟨a, ha⟩

/-- Reduction of the integral model $E_a$ modulo $\mathfrak{m}$ is the nodal cubic $E_0$ over
`ResField v` whenever $v(a) < 1$. -/
theorem tateCurveInt_map_res {a : K} (ha : v a < 1) :
    (tateCurveInt v ha.le).map (resMap v) = tateCurve (0 : ResField v) := by
  rw [tateCurveInt, tateCurve_map]
  have h0 : resMap v ⟨a, ha.le⟩ = 0 := (resMap_eq_zero_iff v ⟨a, ha.le⟩).mpr ha
  rw [h0]

end ValuedFieldInvariants

/-! ## Section 2: Valuation Trichotomy and Unconditional Subgroup Theorems -/

section ValuationTrichotomyAndSubgroups

variable {K : Type u} [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀)

/-- Helper: if $v(x) > 1$ on $E_a$, then $v(y) > v(x) > 1$ and $v(y)^2 = v(x)^3$. -/
theorem tateCurve_val_formalGroup_of_one_lt_x {a x y : K} (ha : v a < 1)
    (heq : (tateCurve a).toAffine.Equation x y) (hx : 1 < v x) :
    1 < v y ∧ v x < v y ∧ v y ^ 2 = v x ^ 3 ∧ v (y + x) = v y := by
  rw [tateCurve_equation_iff] at heq
  have hx3_gt_a : v a < v (x ^ 3) := by
    rw [map_pow]
    have h1 : (1 : Γ₀) < v x ^ 3 := one_lt_pow₀ hx (by decide)
    exact ha.trans h1
  have hrhs : v (x ^ 3 + a) = v x ^ 3 := by
    rw [add_comm, v.map_add_of_distinct_val hx3_gt_a.ne, max_eq_right hx3_gt_a.le, map_pow]
  have hlhs : v (y ^ 2 + x * y) = v x ^ 3 := by rw [heq, hrhs]
  have hxy_lt : v x < v y := by
    by_contra hle
    push Not at hle
    have h1 : v (y ^ 2) ≤ v x ^ 2 := by
      rw [map_pow, sq, sq]; exact mul_le_mul' hle hle
    have h2 : v (x * y) ≤ v x ^ 2 := by
      rw [v.map_mul, sq]; exact mul_le_mul_left_val hle
    have hsum : v (y ^ 2 + x * y) ≤ v x ^ 2 := (v.map_add _ _).trans (max_le h1 h2)
    rw [hlhs] at hsum
    have hlt3 : v x ^ 2 < v x ^ 3 := by
      have hpos : 0 < v x ^ 2 := pow_pos (zero_lt_one.trans hx) 2
      simpa [pow_succ] using mul_lt_mul_of_pos_left hx hpos
    exact not_lt_of_ge hsum hlt3
  have hy_gt1 : 1 < v y := hx.trans hxy_lt
  have hxy_dom : v (x * y) < v (y ^ 2) := by
    rw [v.map_mul, map_pow, sq]
    exact mul_lt_mul_of_pos_right hxy_lt (zero_lt_one.trans hy_gt1)
  have hysq : v y ^ 2 = v x ^ 3 := by
    have hadd : v (y ^ 2 + x * y) = v y ^ 2 := by
      rw [add_comm, v.map_add_of_distinct_val hxy_dom.ne, max_eq_right hxy_dom.le, map_pow]
    rw [← hadd, hlhs]
  have hyx : v (y + x) = v y := by
    rw [add_comm, v.map_add_of_distinct_val hxy_lt.ne, max_eq_right hxy_lt.le]
  exact ⟨hy_gt1, hxy_lt, hysq, hyx⟩

/-- Helper: if $v(x) \le 1$ on $E_a$, then $v(y) \le 1$. -/
lemma tateCurve_val_y_le_one_of_x_le_one {a x y : K} (ha : v a < 1)
    (heq : (tateCurve a).toAffine.Equation x y) (hx : v x ≤ 1) : v y ≤ 1 := by
  rw [tateCurve_equation_iff] at heq
  by_contra hy
  push Not at hy
  have hxy_lt : v (x * y) < v (y ^ 2) := by
    rw [v.map_mul, map_pow, sq]
    exact mul_lt_mul_of_pos_right (hx.trans_lt hy) (zero_lt_one.trans hy)
  have hlhs : v (y ^ 2 + x * y) = v y ^ 2 := by
    rw [add_comm, v.map_add_of_distinct_val hxy_lt.ne, max_eq_right hxy_lt.le, map_pow]
  have hrhs : v (x ^ 3 + a) ≤ 1 := by
    refine (v.map_add _ _).trans (max_le ?_ ha.le)
    rw [map_pow]
    exact pow_le_one₀ zero_le hx
  rw [← heq, hlhs] at hrhs
  exact not_lt_of_ge hrhs (one_lt_pow₀ hy (by decide))

/-- **Exact 3-Stratum Valuation Trichotomy on $E_a$ (All Characteristics):**
For any affine point $(x, y) \in E_a(K)$ with $v(a) < 1$: $1 < v(x) \iff 1 < v(y)$. -/
theorem tateCurve_val_one_lt_iff {a x y : K} (ha : v a < 1)
    (heq : (tateCurve a).toAffine.Equation x y) :
    1 < v x ↔ 1 < v y := by
  constructor
  · exact fun hx => (tateCurve_val_formalGroup_of_one_lt_x v ha heq hx).1
  · intro hy
    by_contra hx
    push Not at hx
    exact not_le_of_gt hy (tateCurve_val_y_le_one_of_x_le_one v ha heq hx)

/-- On $E_a$ with $v(a) < 1$, $v(x) < 1 \iff v(y) < 1$. -/
theorem tateCurve_val_lt_one_iff {a x y : K} (ha : v a < 1)
    (heq : (tateCurve a).toAffine.Equation x y) :
    v x < 1 ↔ v y < 1 := by
  have heq' := (tateCurve_equation_iff a x y).mp heq
  constructor
  · intro hx
    have hy_le : v y ≤ 1 := tateCurve_val_y_le_one_of_x_le_one v ha heq hx.le
    rcases lt_or_eq_of_le hy_le with hlt | h1
    · exact hlt
    · exfalso
      have hxy_lt : v (x * y) < v (y ^ 2) := by
        rw [v.map_mul, map_pow, h1]; simpa using hx
      have hlhs : v (y ^ 2 + x * y) = 1 := by
        rw [add_comm, v.map_add_of_distinct_val hxy_lt.ne, max_eq_right hxy_lt.le, map_pow, h1]
        simp
      have hrhs : v (x ^ 3 + a) < 1 := by
        refine (v.map_add _ _).trans_lt (max_lt ?_ ha)
        rw [map_pow]
        exact pow_lt_one₀ zero_le hx (by decide)
      rw [← heq', hlhs] at hrhs
      exact lt_irrefl 1 hrhs
  · intro hy
    have hx_le : v x ≤ 1 := by
      by_contra hx
      push Not at hx
      exact not_lt_of_gt hy ((tateCurve_val_one_lt_iff v ha heq).mp hx)
    rcases lt_or_eq_of_le hx_le with hlt | h1
    · exact hlt
    · exfalso
      have hrhs : v (x ^ 3 + a) = 1 := by
        have hlt : v a < v (x ^ 3) := by rw [map_pow, h1]; simpa using ha
        rw [add_comm, v.map_add_of_distinct_val hlt.ne, max_eq_right hlt.le, map_pow, h1]
        simp
      have hlhs : v (y ^ 2 + x * y) < 1 := by
        refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
        · rw [map_pow]; exact pow_lt_one₀ zero_le hy (by decide)
        · rw [v.map_mul, h1, one_mul]; exact hy
      rw [heq', hrhs] at hlhs
      exact lt_irrefl 1 hlhs

/-- On $E_a$ with $v(a) < 1$, $v(x) = 1 \iff v(y) = 1$. -/
theorem tateCurve_val_eq_one_iff {a x y : K} (ha : v a < 1)
    (heq : (tateCurve a).toAffine.Equation x y) :
    v x = 1 ↔ v y = 1 := by
  have h1 := tateCurve_val_one_lt_iff v ha heq
  have h2 := tateCurve_val_lt_one_iff v ha heq
  constructor
  · intro hx
    rcases lt_trichotomy (v y) 1 with hlt | heq1 | hgt
    · exact absurd (h2.mpr hlt) (by rw [hx]; exact lt_irrefl 1)
    · exact heq1
    · exact absurd (h1.mpr hgt) (by rw [hx]; exact lt_irrefl 1)
  · intro hy
    rcases lt_trichotomy (v x) 1 with hlt | heq1 | hgt
    · exact absurd (h2.mp hlt) (by rw [hy]; exact lt_irrefl 1)
    · exact heq1
    · exact absurd (h1.mp hgt) (by rw [hy]; exact lt_irrefl 1)

theorem tateCurve_val_yx_eq_one_of_eq_one {a x y : K} (ha : v a < 1)
    (heq : (tateCurve a).toAffine.Equation x y) (hx : v x = 1) :
    v (y + x) = 1 := by
  have hy : v y = 1 := (tateCurve_val_eq_one_iff v ha heq).mp hx
  have heq' := (tateCurve_equation_iff a x y).mp heq
  have hfac : y * (y + x) = x ^ 3 + a := by linear_combination heq'
  have hrhs : v (x ^ 3 + a) = 1 := by
    have hlt : v a < v (x ^ 3) := by rw [map_pow, hx]; simpa using ha
    rw [add_comm, v.map_add_of_distinct_val hlt.ne, max_eq_right hlt.le, map_pow, hx]
    simp
  have hmul : v y * v (y + x) = 1 := by rw [← v.map_mul, hfac, hrhs]
  simpa [hy] using hmul

/-- On the singular tube $v(x) < 1$ of $E_a$, $v(a) \le \max(v(y), v(y + x))^2$ holds
unconditionally (without Henselian!). -/
theorem tateCurve_val_a_le_max_sq_of_singular {a x y : K} (ha : v a < 1)
    (heq : (tateCurve a).toAffine.Equation x y) (hx : v x < 1) :
    v a ≤ max (v y) (v (y + x)) ^ 2 := by
  have hy : v y < 1 := (tateCurve_val_lt_one_iff v ha heq).mp hx
  have hyx : v (y + x) < 1 := (v.map_add y x).trans_lt (max_lt hy hx)
  set M := max (v y) (v (y + x))
  have hM_lt : M < 1 := max_lt hy hyx
  have hx_le_M : v x ≤ M := by
    have hxsplit : x = (y + x) + (-y) := by ring
    rw [hxsplit]
    exact (v.map_add _ _).trans (max_le (le_max_right _ _) (by rw [v.map_neg]; exact le_max_left _ _))
  have heq' := (tateCurve_equation_iff a x y).mp heq
  have hfac : y * (y + x) = x ^ 3 + a := by linear_combination heq'
  by_cases hcmp : v (x ^ 3) < v a
  · have hrhs : v (x ^ 3 + a) = v a := by
      rw [v.map_add_of_distinct_val hcmp.ne, max_eq_right hcmp.le]
    calc v a = v (y * (y + x)) := by rw [hfac, hrhs]
      _ = v y * v (y + x) := v.map_mul _ _
      _ ≤ M * M := mul_le_mul' (le_max_left _ _) (le_max_right _ _)
      _ = M ^ 2 := (sq M).symm
  · push Not at hcmp
    have hM3 : v (x ^ 3) ≤ M ^ 3 := by
      rw [map_pow]
      exact pow_le_pow_left' hx_le_M 3
    have hM3_le_M2 : M ^ 3 ≤ M ^ 2 := by
      calc M ^ 3 = M ^ 2 * M := pow_succ M 2
        _ ≤ M ^ 2 * 1 := mul_le_mul_left_val hM_lt.le
        _ = M ^ 2 := mul_one _
    exact hcmp.trans (hM3.trans hM3_le_M2)

/-! ### Exact Chord/Tangent Vieta Identities on $E_a$ -/

section VietaIdentities

/-- Unified chord/tangent slope and Vieta identities on $E_a$: for any two affine points
$(x_1, y_1)$ and $(x_2, y_2)$ on $E_a$ that are not negatives of each other, the third point
$(x_3, y_3)$ satisfies `Equation x₃ y₃` together with the four exact Vieta identities. -/
lemma tateCurve_chord_identities {a x₁ y₁ x₂ y₂ : K} [DecidableEq K]
    (h₁ : (tateCurve a).toAffine.Equation x₁ y₁)
    (h₂ : (tateCurve a).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (tateCurve a).toAffine.negY x₂ y₂)) :
    let ℓ := (tateCurve a).toAffine.slope x₁ x₂ y₁ y₂
    let x₃ := (tateCurve a).toAffine.addX x₁ x₂ ℓ
    let y₃ := (tateCurve a).toAffine.addY x₁ x₂ y₁ ℓ
    let ν := y₁ - ℓ * x₁
    (tateCurve a).toAffine.Equation x₃ y₃ ∧
    x₁ + x₂ + x₃ = ℓ * (ℓ + 1) ∧
    y₁ = ℓ * x₁ + ν ∧
    y₂ = ℓ * x₂ + ν ∧
    -(y₃ + x₃) = ℓ * x₃ + ν ∧
    x₁ * x₂ * x₃ = ν ^ 2 - a ∧
    y₁ * y₂ * (y₃ + x₃) = a * ℓ ^ 3 - ν ^ 3 ∧
    (y₁ + x₁) * (y₂ + x₂) * y₃ = a * (ℓ + 1) ^ 3 - ν ^ 3 := by
  intro ℓ x₃ y₃ ν
  have he₁ : y₁ ^ 2 + x₁ * y₁ = x₁ ^ 3 + a := (tateCurve_equation_iff a x₁ y₁).mp h₁
  have he₂ : y₂ ^ 2 + x₂ * y₂ = x₂ ^ 3 + a := (tateCurve_equation_iff a x₂ y₂).mp h₂
  have hsum : x₁ + x₂ + x₃ = ℓ * (ℓ + 1) := by
    simp only [x₃, WeierstrassCurve.Affine.addX, tateCurve_a₁, tateCurve_a₂]
    ring
  have hy₁_line : y₁ = ℓ * x₁ + ν := by simp only [ν]; ring
  have hy₃_line : -(y₃ + x₃) = ℓ * x₃ + ν := by
    simp only [y₃, ν, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, tateCurve_a₁, tateCurve_a₃]
    ring
  have hline2_and_vieta :
      y₂ = ℓ * x₂ + ν ∧
      x₁ * x₂ + x₂ * x₃ + x₃ * x₁ = -(2 * ℓ + 1) * ν ∧
      x₁ * x₂ * x₃ = ν ^ 2 - a := by
    by_cases hx : x₁ = x₂
    · subst hx
      have hne : y₁ ≠ -y₂ - x₁ := by
        intro hy; apply hxy; exact ⟨rfl, by simpa [tateCurve_negY] using hy⟩
      have hy12 : y₁ = y₂ :=
        WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁ h₂ rfl (by simpa [tateCurve_negY] using hne)
      subst hy12
      have hden : 2 * y₁ + x₁ ≠ 0 := by intro h0; apply hne; linear_combination h0
      have hℓ : ℓ = (3 * x₁ ^ 2 - y₁) / (2 * y₁ + x₁) := by
        have h' := WeierstrassCurve.Affine.slope_of_Y_ne (W := (tateCurve a).toAffine)
          rfl (by simpa [tateCurve_negY] using hne)
        have hden_eq : y₁ - (tateCurve a).toAffine.negY x₁ y₁ = 2 * y₁ + x₁ := by
          simp only [tateCurve_negY]; ring
        simpa only [tateCurve_a₁, tateCurve_a₂, tateCurve_a₄, hden_eq, ℓ, mul_zero, zero_mul,
          add_zero, one_mul] using h'
      have hℓ_mul : ℓ * (2 * y₁ + x₁) = 3 * x₁ ^ 2 - y₁ := by
        rw [hℓ, div_mul_cancel₀ _ hden]
      have hx3eq : x₃ = ℓ ^ 2 + ℓ - x₁ - x₁ := by
        simp only [x₃, WeierstrassCurve.Affine.addX, tateCurve_a₁, tateCurve_a₂]; ring
      refine ⟨by simp only [ν]; ring, ?_, ?_⟩
      · rw [hx3eq]; simp only [ν]; linear_combination hℓ_mul
      · rw [hx3eq]; simp only [ν]
        linear_combination -he₁ + x₁ * hℓ_mul
    · have hden : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
      have hℓ : ℓ = (y₁ - y₂) / (x₁ - x₂) :=
        WeierstrassCurve.Affine.slope_of_X_ne (W := (tateCurve a).toAffine) hx
      have hℓ_mul : ℓ * (x₁ - x₂) = y₁ - y₂ := by rw [hℓ, div_mul_cancel₀ _ hden]
      have hy₂_line : y₂ = ℓ * x₂ + ν := by
        simp only [ν]; linear_combination hℓ_mul
      have hf₁ : x₁ ^ 3 - ℓ * (ℓ + 1) * x₁ ^ 2 - (2 * ℓ + 1) * ν * x₁ + (a - ν ^ 2) = 0 := by
        have : (ℓ * x₁ + ν) ^ 2 + x₁ * (ℓ * x₁ + ν) - (x₁ ^ 3 + a) = 0 := by
          rw [← hy₁_line]; exact sub_eq_zero.mpr he₁
        linear_combination -this
      have hf₂ : x₂ ^ 3 - ℓ * (ℓ + 1) * x₂ ^ 2 - (2 * ℓ + 1) * ν * x₂ + (a - ν ^ 2) = 0 := by
        have : (ℓ * x₂ + ν) ^ 2 + x₂ * (ℓ * x₂ + ν) - (x₂ ^ 3 + a) = 0 := by
          rw [← hy₂_line]; exact sub_eq_zero.mpr he₂
        linear_combination -this
      have hx3eq : x₃ = ℓ ^ 2 + ℓ - x₁ - x₂ := by
        simp only [x₃, WeierstrassCurve.Affine.addX, tateCurve_a₁, tateCurve_a₂]; ring
      have hv2 : x₁ * x₂ + x₂ * x₃ + x₃ * x₁ = -(2 * ℓ + 1) * ν := by
        have hkey : (x₁ - x₂) * (x₁ * x₂ + x₂ * x₃ + x₃ * x₁ + (2 * ℓ + 1) * ν) =
            -((x₁ ^ 3 - ℓ * (ℓ + 1) * x₁ ^ 2 - (2 * ℓ + 1) * ν * x₁ + (a - ν ^ 2))
            - (x₂ ^ 3 - ℓ * (ℓ + 1) * x₂ ^ 2 - (2 * ℓ + 1) * ν * x₂ + (a - ν ^ 2))) := by
          rw [hx3eq]; ring
        rw [hf₁, hf₂, sub_zero, neg_zero] at hkey
        have h0 := (mul_eq_zero.mp hkey).resolve_left hden
        linear_combination h0
      have hv3 : x₁ * x₂ * x₃ = ν ^ 2 - a := by
        have hkey : (x₁ - x₂) * (x₁ * x₂ * x₃ - (ν ^ 2 - a)) =
            -(x₂ * (x₁ ^ 3 - ℓ * (ℓ + 1) * x₁ ^ 2 - (2 * ℓ + 1) * ν * x₁ + (a - ν ^ 2))
            - x₁ * (x₂ ^ 3 - ℓ * (ℓ + 1) * x₂ ^ 2 - (2 * ℓ + 1) * ν * x₂ + (a - ν ^ 2))) := by
          rw [hx3eq]; ring
        rw [hf₁, hf₂, mul_zero, mul_zero, sub_zero, neg_zero] at hkey
        exact sub_eq_zero.mp ((mul_eq_zero.mp hkey).resolve_left hden)
      exact ⟨hy₂_line, hv2, hv3⟩
  rcases hline2_and_vieta with ⟨hy₂_line, hvieta2, hprod_x⟩
  have he₃ : (tateCurve a).toAffine.Equation x₃ y₃ := by
    rw [tateCurve_equation_iff]
    have hy₃' : y₃ = -((ℓ + 1) * x₃ + ν) := by linear_combination -hy₃_line
    rw [hy₃']
    linear_combination -x₃ ^ 2 * hsum + x₃ * hvieta2 - hprod_x
  have hprod_y : y₁ * y₂ * (y₃ + x₃) = a * ℓ ^ 3 - ν ^ 3 := by
    have hy₃' : y₃ + x₃ = -(ℓ * x₃ + ν) := by linear_combination -hy₃_line
    rw [hy₁_line, hy₂_line, hy₃']
    linear_combination -ℓ ^ 3 * hprod_x - ℓ ^ 2 * ν * hvieta2 - ℓ * ν ^ 2 * hsum
  have hprod_yx : (y₁ + x₁) * (y₂ + x₂) * y₃ = a * (ℓ + 1) ^ 3 - ν ^ 3 := by
    have hy₃'' : y₃ = -((ℓ + 1) * x₃ + ν) := by linear_combination -hy₃_line
    have hy₁' : y₁ + x₁ = (ℓ + 1) * x₁ + ν := by linear_combination hy₁_line
    have hy₂' : y₂ + x₂ = (ℓ + 1) * x₂ + ν := by linear_combination hy₂_line
    rw [hy₁', hy₂', hy₃'']
    linear_combination -(ℓ + 1) ^ 3 * hprod_x - (ℓ + 1) ^ 2 * ν * hvieta2 - (ℓ + 1) * ν ^ 2 * hsum
  exact ⟨he₃, hsum, hy₁_line, hy₂_line, hy₃_line, hprod_x, hprod_y, hprod_yx⟩

/-- Exact characteristic-free cross identity for `addX` when $x_1 \ne x_2$:
$$(x_1 - x_2)^2 x_3 = x_1^2 x_2 + x_1 x_2^2 + 2 a - 2 y_1 y_2 - x_2 y_1 - x_1 y_2.$$ -/
lemma tateCurve_addX_cross_identity {a x₁ y₁ x₂ y₂ : K} [DecidableEq K]
    (h₁ : (tateCurve a).toAffine.Equation x₁ y₁)
    (h₂ : (tateCurve a).toAffine.Equation x₂ y₂)
    (hx : x₁ ≠ x₂) :
    let ℓ := (tateCurve a).toAffine.slope x₁ x₂ y₁ y₂
    let x₃ := (tateCurve a).toAffine.addX x₁ x₂ ℓ
    (x₁ - x₂) ^ 2 * x₃ = x₁ ^ 2 * x₂ + x₁ * x₂ ^ 2 + 2 * a - 2 * y₁ * y₂ - x₂ * y₁ - x₁ * y₂ := by
  intro ℓ x₃
  have he₁ : y₁ ^ 2 + x₁ * y₁ = x₁ ^ 3 + a := (tateCurve_equation_iff a x₁ y₁).mp h₁
  have he₂ : y₂ ^ 2 + x₂ * y₂ = x₂ ^ 3 + a := (tateCurve_equation_iff a x₂ y₂).mp h₂
  have hℓ : ℓ = (y₁ - y₂) / (x₁ - x₂) :=
    WeierstrassCurve.Affine.slope_of_X_ne (W := (tateCurve a).toAffine) hx
  have hden : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have hx3eq : x₃ = ℓ ^ 2 + ℓ - x₁ - x₂ := by
    simp only [x₃, WeierstrassCurve.Affine.addX, tateCurve_a₁, tateCurve_a₂]; ring
  rw [hx3eq, hℓ]
  field_simp [hden]
  linear_combination he₁ + he₂

end VietaIdentities

/-! ### Unconditional Subgroup Closure for $E_a^1(K)$ and $E_a^0(K)$ -/

/-- Helper: if $v(x_1) > v(x_2)$ and $v(x_2) \ge 1$, then $v(x_3) = v(x_2)$. -/
lemma tateCurve_val_addX_of_gt_ge_one {a x₁ y₁ x₂ y₂ : K} [DecidableEq K]
    (ha : v a < 1)
    (h₁ : (tateCurve a).toAffine.Equation x₁ y₁)
    (h₂ : (tateCurve a).toAffine.Equation x₂ y₂)
    (hx₂ : 1 ≤ v x₂) (hgt : v x₂ < v x₁) :
    v ((tateCurve a).toAffine.addX x₁ x₂ ((tateCurve a).toAffine.slope x₁ x₂ y₁ y₂)) = v x₂ := by
  have hx₁ : 1 < v x₁ := hx₂.trans_lt hgt
  have hxne : x₁ ≠ x₂ := fun h => by rw [h] at hgt; exact lt_irrefl _ hgt
  have hcross := tateCurve_addX_cross_identity h₁ h₂ hxne
  set x₃ := (tateCurve a).toAffine.addX x₁ x₂ ((tateCurve a).toAffine.slope x₁ x₂ y₁ y₂)
  have hf₁ := tateCurve_val_formalGroup_of_one_lt_x v ha h₁ hx₁
  have hv_y₂_sq : v y₂ ^ 2 ≤ v x₂ ^ 3 := by
    rcases eq_or_lt_of_le hx₂ with h1 | h1
    · have hy2 : v y₂ = 1 := (tateCurve_val_eq_one_iff v ha h₂).mp h1.symm
      rw [← h1, hy2]; simp
    · exact (tateCurve_val_formalGroup_of_one_lt_x v ha h₂ h1).2.2.1.le
  set D := v x₁ ^ 2 * v x₂
  have hD_sq : D ^ 2 = v x₁ ^ 4 * v x₂ ^ 2 := by
    dsimp only [D]; rw [mul_pow, ← pow_mul]
  have ht1 : v (x₁ * x₂ ^ 2) < D := by
    rw [v.map_mul, map_pow]
    dsimp only [D]
    rw [sq (v x₂), sq (v x₁), mul_assoc]
    have h1 : v x₂ * v x₂ < v x₁ * v x₂ :=
      mul_lt_mul_of_pos_right hgt (zero_lt_one.trans_le hx₂)
    exact mul_lt_mul_of_pos_left h1 (zero_lt_one.trans hx₁)
  have ht2 : v (2 * a) < D := by
    have h2 : v (2 : K) ≤ 1 := by simpa using val_natCast_le_one v 2
    have h2a : v (2 * a) < 1 := by
      rw [v.map_mul]
      calc v (2 : K) * v a ≤ 1 * v a := mul_le_mul_right_val h2
        _ = v a := one_mul _
        _ < 1 := ha
    have h1D : (1 : Γ₀) < D := by
      have hsq : (1 : Γ₀) < v x₁ ^ 2 := one_lt_pow₀ hx₁ (by decide)
      calc (1 : Γ₀) < v x₁ ^ 2 := hsq
        _ = v x₁ ^ 2 * 1 := (mul_one _).symm
        _ ≤ v x₁ ^ 2 * v x₂ := mul_le_mul_left_val hx₂
    exact h2a.trans h1D
  have ht3 : v (2 * y₁ * y₂) < D := by
    have h2 : v (2 : K) ≤ 1 := by simpa using val_natCast_le_one v 2
    have hmul : v (2 * y₁ * y₂) ≤ v y₁ * v y₂ := by
      rw [v.map_mul, v.map_mul]
      calc v (2 : K) * v y₁ * v y₂ ≤ 1 * v y₁ * v y₂ :=
            mul_le_mul_right_val (mul_le_mul_right_val h2)
        _ = v y₁ * v y₂ := by rw [one_mul]
    have hsq : (v y₁ * v y₂) ^ 2 < D ^ 2 := by
      rw [mul_pow, hf₁.2.2.1, hD_sq]
      calc v x₁ ^ 3 * v y₂ ^ 2 ≤ v x₁ ^ 3 * v x₂ ^ 3 :=
            mul_le_mul_left_val hv_y₂_sq
        _ = (v x₁ ^ 3 * v x₂ ^ 2) * v x₂ := by rw [pow_succ (v x₂) 2, mul_assoc]
        _ < (v x₁ ^ 3 * v x₂ ^ 2) * v x₁ :=
            mul_lt_mul_of_pos_left hgt (mul_pos (pow_pos (zero_lt_one.trans hx₁) 3)
              (pow_pos (zero_lt_one.trans_le hx₂) 2))
        _ = v x₁ ^ 4 * v x₂ ^ 2 := by
            rw [mul_right_comm, ← pow_succ (v x₁) 3]
    have hlt : v y₁ * v y₂ < D := by
      by_contra h
      push Not at h
      exact not_lt_of_ge (pow_le_pow_left' h 2) hsq
    exact hmul.trans_lt hlt
  have ht4 : v (x₂ * y₁) < D := by
    have hsq : (v (x₂ * y₁)) ^ 2 < D ^ 2 := by
      rw [v.map_mul, mul_pow, hf₁.2.2.1, hD_sq]
      have hpos : 0 < v x₁ ^ 3 * v x₂ ^ 2 :=
        mul_pos (pow_pos (zero_lt_one.trans hx₁) 3) (pow_pos (zero_lt_one.trans_le hx₂) 2)
      have hlt : v x₁ ^ 3 * v x₂ ^ 2 < (v x₁ ^ 3 * v x₂ ^ 2) * v x₁ := by
        simpa [mul_one] using mul_lt_mul_of_pos_left hx₁ hpos
      calc v x₂ ^ 2 * v x₁ ^ 3 = v x₁ ^ 3 * v x₂ ^ 2 := mul_comm _ _
        _ < (v x₁ ^ 3 * v x₂ ^ 2) * v x₁ := hlt
        _ = v x₁ ^ 4 * v x₂ ^ 2 := by rw [mul_right_comm, ← pow_succ (v x₁) 3]
    by_contra h
    push Not at h
    exact not_lt_of_ge (pow_le_pow_left' h 2) hsq
  have ht5 : v (x₁ * y₂) < D := by
    have hsq : (v (x₁ * y₂)) ^ 2 < D ^ 2 := by
      rw [v.map_mul, mul_pow, hD_sq]
      have hpos1 : 0 < v x₁ ^ 2 * v x₂ ^ 2 :=
        mul_pos (pow_pos (zero_lt_one.trans hx₁) 2) (pow_pos (zero_lt_one.trans_le hx₂) 2)
      have hpos2 : 0 < (v x₁ ^ 2 * v x₂ ^ 2) * v x₁ := mul_pos hpos1 (zero_lt_one.trans hx₁)
      calc v x₁ ^ 2 * v y₂ ^ 2 ≤ v x₁ ^ 2 * v x₂ ^ 3 := mul_le_mul_left_val hv_y₂_sq
        _ = (v x₁ ^ 2 * v x₂ ^ 2) * v x₂ := by rw [pow_succ (v x₂) 2, mul_assoc]
        _ < (v x₁ ^ 2 * v x₂ ^ 2) * v x₁ := mul_lt_mul_of_pos_left hgt hpos1
        _ < ((v x₁ ^ 2 * v x₂ ^ 2) * v x₁) * v x₁ := by
            simpa [mul_one] using mul_lt_mul_of_pos_left hx₁ hpos2
        _ = v x₁ ^ 4 * v x₂ ^ 2 := by
            rw [mul_assoc, ← sq (v x₁), mul_right_comm, ← pow_add]
    by_contra h
    push Not at h
    exact not_lt_of_ge (pow_le_pow_left' h 2) hsq
  have hrest : v (x₁ * x₂ ^ 2 + 2 * a - 2 * y₁ * y₂ - x₂ * y₁ - x₁ * y₂) < D := by
    have hsub1 : v (x₁ * x₂ ^ 2 + 2 * a) < D := (v.map_add _ _).trans_lt (max_lt ht1 ht2)
    have hsub2 : v (x₁ * x₂ ^ 2 + 2 * a - 2 * y₁ * y₂) < D := by
      rw [sub_eq_add_neg]; exact (v.map_add _ _).trans_lt (max_lt hsub1 (by rwa [v.map_neg]))
    have hsub3 : v (x₁ * x₂ ^ 2 + 2 * a - 2 * y₁ * y₂ - x₂ * y₁) < D := by
      rw [sub_eq_add_neg]; exact (v.map_add _ _).trans_lt (max_lt hsub2 (by rwa [v.map_neg]))
    rw [sub_eq_add_neg]; exact (v.map_add _ _).trans_lt (max_lt hsub3 (by rwa [v.map_neg]))
  have hrhs_eq : x₁ ^ 2 * x₂ + x₁ * x₂ ^ 2 + 2 * a - 2 * y₁ * y₂ - x₂ * y₁ - x₁ * y₂ =
      x₁ ^ 2 * x₂ + (x₁ * x₂ ^ 2 + 2 * a - 2 * y₁ * y₂ - x₂ * y₁ - x₁ * y₂) := by ring
  have hv_dom : v (x₁ ^ 2 * x₂) = D := by rw [v.map_mul, map_pow]
  have hv_rhs : v ((x₁ - x₂) ^ 2 * x₃) = D := by
    rw [hcross, hrhs_eq, v.map_add_of_distinct_val (by rw [hv_dom]; exact hrest.ne'),
      max_eq_left (by rw [hv_dom]; exact hrest.le), hv_dom]
  have hv_den : v ((x₁ - x₂) ^ 2) = v x₁ ^ 2 := by
    rw [map_pow, sub_eq_add_neg, v.map_add_of_distinct_val (by rw [v.map_neg]; exact hgt.ne'),
      max_eq_left (by rw [v.map_neg]; exact hgt.le)]
  rw [v.map_mul, hv_den] at hv_rhs
  have hv1_ne : v x₁ ^ 2 ≠ 0 := (pow_pos (zero_lt_one.trans hx₁) 2).ne'
  exact mul_left_cancel₀ hv1_ne hv_rhs

/-- Helper: if $v(\ell(\ell + 1)) \le \gamma$ with $1 \le \gamma$, then $v(\ell)^2 \le \gamma$ and
$v(\ell + 1)^2 \le \gamma$. -/
lemma val_sq_le_of_mul_add_one_le {ℓ : K} {γ : Γ₀} (hγ : 1 ≤ γ)
    (h : v (ℓ * (ℓ + 1)) ≤ γ) : v ℓ ^ 2 ≤ γ ∧ v (ℓ + 1) ^ 2 ≤ γ := by
  by_cases hℓ : 1 < v ℓ
  · have hℓ1 : v (ℓ + 1) = v ℓ := by
      rw [v.map_add_of_distinct_val (by simpa using hℓ.ne'), max_eq_left (by simpa using hℓ.le)]
    rw [v.map_mul, hℓ1, ← sq] at h
    exact ⟨h, by rwa [hℓ1]⟩
  · push Not at hℓ
    have hℓ1 : v (ℓ + 1) ≤ 1 := (v.map_add ℓ 1).trans (max_le hℓ (by simp))
    exact ⟨(pow_le_one₀ zero_le hℓ).trans hγ, (pow_le_one₀ zero_le hℓ1).trans hγ⟩

/-- Core lemma for $E_a^1(K)$: when $v(x_1) = v(x_2) > 1$, the sum $P_1 + P_2$ still has $1 < v(x_3)$. -/
lemma tateCurve_val_addX_gt_one_of_eq {a x₁ y₁ x₂ y₂ : K} [DecidableEq K]
    (ha : v a < 1)
    (h₁ : (tateCurve a).toAffine.Equation x₁ y₁)
    (h₂ : (tateCurve a).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (tateCurve a).toAffine.negY x₂ y₂))
    (hx₁ : 1 < v x₁) (heqx : v x₁ = v x₂) :
    1 < v ((tateCurve a).toAffine.addX x₁ x₂ ((tateCurve a).toAffine.slope x₁ x₂ y₁ y₂)) := by
  set ℓ := (tateCurve a).toAffine.slope x₁ x₂ y₁ y₂
  set x₃ := (tateCurve a).toAffine.addX x₁ x₂ ℓ
  set y₃ := (tateCurve a).toAffine.addY x₁ x₂ y₁ ℓ
  set ν := y₁ - ℓ * x₁
  set γ := v x₁
  have hγ : 1 < γ := hx₁
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hvid := tateCurve_chord_identities h₁ h₂ hxy
  rcases hvid with ⟨h₃, hsum, hy₁_line, hy₂_line, hy₃_line, hprod_x, hprod_y, hprod_yx⟩
  have hf₁ := tateCurve_val_formalGroup_of_one_lt_x v ha h₁ hx₁
  have hf₂ := tateCurve_val_formalGroup_of_one_lt_x v ha h₂ (heqx ▸ hx₁)
  by_contra hle
  push Not at hle
  have hℓ_mul : v (ℓ * (ℓ + 1)) ≤ γ := by
    rw [← hsum]
    exact (v.map_add _ _).trans (max_le ((v.map_add _ _).trans (max_le le_rfl heqx.ge)) (hle.trans hγ.le))
  have ⟨hℓsq, hℓ1sq⟩ := val_sq_le_of_mul_add_one_le v hγ.le hℓ_mul
  have hy₃_le : v y₃ ≤ 1 := tateCurve_val_y_le_one_of_x_le_one v ha h₃ hle
  have hyx₃_le : v (y₃ + x₃) ≤ 1 := (v.map_add _ _).trans (max_le hy₃_le hle)
  set M := max (v y₃) (v (y₃ + x₃))
  have hM_le : M ≤ 1 := max_le hy₃_le hyx₃_le
  have hx₃_le_M : v x₃ ≤ M := by
    have hxsplit : x₃ = (y₃ + x₃) + (-y₃) := by ring
    rw [hxsplit]
    exact (v.map_add _ _).trans (max_le (le_max_right _ _) (by rw [v.map_neg]; exact le_max_left _ _))
  have hν_sq : v ν ^ 2 ≤ γ * M ^ 2 := by
    have hν_eq : ν = -(y₃ + x₃) + (-(ℓ * x₃)) := by linear_combination -hy₃_line
    have hν_le : v ν ≤ max M (v ℓ * M) := by
      rw [hν_eq]
      refine (v.map_add _ _).trans (max_le ?_ ?_)
      · rw [v.map_neg]; exact (le_max_right (v y₃) (v (y₃ + x₃))).trans (le_max_left M (v ℓ * M))
      · rw [v.map_neg, v.map_mul]; exact (mul_le_mul_left_val (x := v ℓ) hx₃_le_M).trans (le_max_right M (v ℓ * M))
    rcases le_total (v ℓ) (1 : Γ₀) with hℓle | hℓge
    · have hmax : max M (v ℓ * M) = M :=
        max_eq_left (by simpa [one_mul] using mul_le_mul_right_val (z := M) hℓle)
      rw [hmax] at hν_le
      calc v ν ^ 2 ≤ M ^ 2 := pow_le_pow_left' hν_le 2
        _ = 1 * M ^ 2 := (one_mul _).symm
        _ ≤ γ * M ^ 2 := mul_le_mul_right_val hγ.le
    · have hmax : max M (v ℓ * M) = v ℓ * M :=
        max_eq_right (by simpa [one_mul] using mul_le_mul_right_val (z := M) hℓge)
      rw [hmax] at hν_le
      calc v ν ^ 2 ≤ (v ℓ * M) ^ 2 := pow_le_pow_left' hν_le 2
        _ = v ℓ ^ 2 * M ^ 2 := mul_pow _ _ 2
        _ ≤ γ * M ^ 2 := mul_le_mul_right_val hℓsq
  rcases eq_or_lt_of_le hle with hx₃_eq1 | hx₃_lt1
  · have hprod_val : v (x₁ * x₂ * x₃) = γ ^ 2 := by
      rw [v.map_mul, v.map_mul, ← heqx, hx₃_eq1, mul_one, sq]
    have hrhs_le : v (ν ^ 2 - a) ≤ γ := by
      rw [sub_eq_add_neg]
      refine (v.map_add _ _).trans (max_le ?_ ?_)
      · rw [map_pow]
        calc v ν ^ 2 ≤ γ * M ^ 2 := hν_sq
          _ ≤ γ * 1 ^ 2 := mul_le_mul_left_val (pow_le_pow_left' hM_le 2)
          _ = γ := by simp
      · rw [v.map_neg]; exact ha.le.trans hγ.le
    rw [hprod_x] at hprod_val
    rw [hprod_val] at hrhs_le
    have hγ2 : γ < γ ^ 2 := by simpa [sq] using mul_lt_mul_of_pos_left hγ hγ_pos
    exact not_lt_of_ge hrhs_le hγ2
  · have hy₃_lt : v y₃ < 1 := (tateCurve_val_lt_one_iff v ha h₃).mp hx₃_lt1
    have hyx₃_lt : v (y₃ + x₃) < 1 := (v.map_add _ _).trans_lt (max_lt hy₃_lt hx₃_lt1)
    have hM_lt : M < 1 := max_lt hy₃_lt hyx₃_lt
    have ha_le_M2 : v a ≤ M ^ 2 := tateCurve_val_a_le_max_sq_of_singular v ha h₃ hx₃_lt1
    have hv1 : v y₁ ^ 2 = γ ^ 3 := hf₁.2.2.1
    have hv2 : v y₂ ^ 2 = γ ^ 3 := by rw [hf₂.2.2.1, ← heqx]
    have hv1' : v (y₁ + x₁) ^ 2 = γ ^ 3 := by rw [hf₁.2.2.2, hv1]
    have hv2' : v (y₂ + x₂) ^ 2 = γ ^ 3 := by rw [hf₂.2.2.2, hv2]
    have hpow32 : ∀ z : Γ₀, (z ^ 3) ^ 2 = (z ^ 2) ^ 3 := fun z => by rw [← pow_mul, ← pow_mul]
    have hbound_y : γ ^ 6 * v (y₃ + x₃) ^ 2 ≤ max (v a ^ 2 * γ ^ 3) (γ ^ 3 * M ^ 6) := by
      have hsq : v (y₁ * y₂ * (y₃ + x₃)) ^ 2 = γ ^ 6 * v (y₃ + x₃) ^ 2 := by
        rw [v.map_mul, v.map_mul, mul_pow, mul_pow, hv1, hv2, ← pow_add]
      rw [← hsq, hprod_y, sub_eq_add_neg]
      have hadd := v.map_add (a * ℓ ^ 3) (-(ν ^ 3))
      have hpow := pow_le_pow_left' hadd 2
      have hmax_sq : (max (v (a * ℓ ^ 3)) (v (-(ν ^ 3)))) ^ 2 =
          max (v (a * ℓ ^ 3) ^ 2) (v (-(ν ^ 3)) ^ 2) := by
        rcases le_total (v (a * ℓ ^ 3)) (v (-(ν ^ 3))) with h | h
        · rw [max_eq_right h, max_eq_right (pow_le_pow_left' h 2)]
        · rw [max_eq_left h, max_eq_left (pow_le_pow_left' h 2)]
      rw [hmax_sq] at hpow
      refine hpow.trans (max_le_max ?_ ?_)
      · rw [v.map_mul, map_pow, mul_pow, hpow32]
        exact mul_le_mul_left_val (pow_le_pow_left' hℓsq 3)
      · rw [v.map_neg, map_pow, hpow32]
        calc (v ν ^ 2) ^ 3 ≤ (γ * M ^ 2) ^ 3 := pow_le_pow_left' hν_sq 3
          _ = γ ^ 3 * (M ^ 2) ^ 3 := mul_pow _ _ 3
          _ = γ ^ 3 * M ^ 6 := by rw [← pow_mul]
    have hbound_yx : γ ^ 6 * v y₃ ^ 2 ≤ max (v a ^ 2 * γ ^ 3) (γ ^ 3 * M ^ 6) := by
      have hsq : v ((y₁ + x₁) * (y₂ + x₂) * y₃) ^ 2 = γ ^ 6 * v y₃ ^ 2 := by
        rw [v.map_mul, v.map_mul, mul_pow, mul_pow, hv1', hv2', ← pow_add]
      rw [← hsq, hprod_yx, sub_eq_add_neg]
      have hadd := v.map_add (a * (ℓ + 1) ^ 3) (-(ν ^ 3))
      have hpow := pow_le_pow_left' hadd 2
      have hmax_sq : (max (v (a * (ℓ + 1) ^ 3)) (v (-(ν ^ 3)))) ^ 2 =
          max (v (a * (ℓ + 1) ^ 3) ^ 2) (v (-(ν ^ 3)) ^ 2) := by
        rcases le_total (v (a * (ℓ + 1) ^ 3)) (v (-(ν ^ 3))) with h | h
        · rw [max_eq_right h, max_eq_right (pow_le_pow_left' h 2)]
        · rw [max_eq_left h, max_eq_left (pow_le_pow_left' h 2)]
      rw [hmax_sq] at hpow
      refine hpow.trans (max_le_max ?_ ?_)
      · rw [v.map_mul, map_pow, mul_pow, hpow32]
        exact mul_le_mul_left_val (pow_le_pow_left' hℓ1sq 3)
      · rw [v.map_neg, map_pow, hpow32]
        calc (v ν ^ 2) ^ 3 ≤ (γ * M ^ 2) ^ 3 := pow_le_pow_left' hν_sq 3
          _ = γ ^ 3 * (M ^ 2) ^ 3 := mul_pow _ _ 3
          _ = γ ^ 3 * M ^ 6 := by rw [← pow_mul]
    have hM_bound : γ ^ 6 * M ^ 2 ≤ max (v a ^ 2 * γ ^ 3) (γ ^ 3 * M ^ 6) := by
      rcases le_total (v y₃) (v (y₃ + x₃)) with h | h
      · simpa [M, max_eq_right h] using hbound_y
      · simpa [M, max_eq_left h] using hbound_yx
    have hbranch1 : v a ^ 2 * γ ^ 3 ≤ γ ^ 3 * M ^ 4 := by
      rw [mul_comm (v a ^ 2)]
      exact mul_le_mul_left_val (by simpa [← pow_mul] using pow_le_pow_left' ha_le_M2 2)
    have hbranch2 : γ ^ 3 * M ^ 6 ≤ γ ^ 3 * M ^ 4 := by
      have hM6 : M ^ 6 ≤ M ^ 4 := by
        calc M ^ 6 = M ^ 4 * M ^ 2 := by rw [← pow_add]
          _ ≤ M ^ 4 * 1 := mul_le_mul_left_val (pow_le_one₀ zero_le hM_lt.le)
          _ = M ^ 4 := mul_one _
      exact mul_le_mul_left_val hM6
    have hfinal : γ ^ 6 * M ^ 2 ≤ γ ^ 3 * M ^ 4 :=
      hM_bound.trans (max_le hbranch1 hbranch2)
    by_cases hM0 : M = 0
    · have hy₃0 : y₃ = 0 := v.zero_iff.mp (le_zero_iff.mp (hM0 ▸ le_max_left _ _))
      have hyx₃0 : y₃ + x₃ = 0 := v.zero_iff.mp (le_zero_iff.mp (hM0 ▸ le_max_right _ _))
      have hx₃0 : x₃ = 0 := by linear_combination hyx₃0 - hy₃0
      have ha0 : a = 0 := v.zero_iff.mp (le_zero_iff.mp (by simpa [hM0] using ha_le_M2))
      have hν0 : ν = 0 := by linear_combination -hy₃_line - hyx₃0 - ℓ * hx₃0
      have hy₁_eq : y₁ = ℓ * x₁ := by linear_combination hy₁_line + hν0
      have hy₂_eq : y₂ = ℓ * x₂ := by linear_combination hy₂_line + hν0
      have hx₁_ne : x₁ ≠ 0 := fun h => by
        have h1 : 1 < v x₁ := hx₁
        rw [h, v.map_zero] at h1
        exact not_lt_of_ge zero_le_one h1
      have hx₂_ne : x₂ ≠ 0 := fun h => by
        have h1 : 1 < v x₂ := heqx ▸ hx₁
        rw [h, v.map_zero] at h1
        exact not_lt_of_ge zero_le_one h1
      have hx₁_eq : x₁ = ℓ * (ℓ + 1) := by
        have he1 := (tateCurve_equation_iff a x₁ y₁).mp h₁
        rw [hy₁_eq, ha0, add_zero] at he1
        have hfac : x₁ ^ 2 * (x₁ - ℓ * (ℓ + 1)) = 0 := by linear_combination -he1
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hx₁_ne))
      have hx₂_eq : x₂ = ℓ * (ℓ + 1) := by
        have he2 := (tateCurve_equation_iff a x₂ y₂).mp h₂
        rw [hy₂_eq, ha0, add_zero] at he2
        have hfac : x₂ ^ 2 * (x₂ - ℓ * (ℓ + 1)) = 0 := by linear_combination -he2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hx₂_ne))
      have hℓ0 : ℓ * (ℓ + 1) = 0 := by linear_combination hsum - hx₁_eq - hx₂_eq - hx₃0
      rw [hℓ0] at hx₁_eq
      exact hx₁_ne hx₁_eq
    · have hM_pos : 0 < M := zero_lt_iff.mpr hM0
      have hcancel : γ ^ 3 ≤ M ^ 2 := by
        have hpos : 0 < γ ^ 3 * M ^ 2 := mul_pos (pow_pos hγ_pos 3) (pow_pos hM_pos 2)
        have hrewrite : (γ ^ 3 * M ^ 2) * γ ^ 3 ≤ (γ ^ 3 * M ^ 2) * M ^ 2 := by
          calc (γ ^ 3 * M ^ 2) * γ ^ 3 = (γ ^ 3 * γ ^ 3) * M ^ 2 := mul_right_comm _ _ _
            _ = γ ^ 6 * M ^ 2 := by rw [← pow_add]
            _ ≤ γ ^ 3 * M ^ 4 := hfinal
            _ = γ ^ 3 * (M ^ 2 * M ^ 2) := by rw [← pow_add]
            _ = (γ ^ 3 * M ^ 2) * M ^ 2 := (mul_assoc _ _ _).symm
        exact le_of_mul_le_mul_left hrewrite hpos
      have hlt : M ^ 2 < γ ^ 3 :=
        (pow_lt_one₀ zero_le hM_lt (by decide)).trans (one_lt_pow₀ hγ (by decide))
      exact not_lt_of_ge hcancel hlt

/-- Core lemma for $E_a^0(K)$: when $v(x_1) = v(x_2) = 1$, the sum $P_1 + P_2$ satisfies $1 \le v(x_3)$. -/
lemma tateCurve_val_addX_ge_one_of_eq_one {a x₁ y₁ x₂ y₂ : K} [DecidableEq K]
    (ha : v a < 1)
    (h₁ : (tateCurve a).toAffine.Equation x₁ y₁)
    (h₂ : (tateCurve a).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (tateCurve a).toAffine.negY x₂ y₂))
    (hx₁ : v x₁ = 1) (hx₂ : v x₂ = 1) :
    1 ≤ v ((tateCurve a).toAffine.addX x₁ x₂ ((tateCurve a).toAffine.slope x₁ x₂ y₁ y₂)) := by
  set ℓ := (tateCurve a).toAffine.slope x₁ x₂ y₁ y₂
  set x₃ := (tateCurve a).toAffine.addX x₁ x₂ ℓ
  set ν := y₁ - ℓ * x₁
  have hvid := tateCurve_chord_identities h₁ h₂ hxy
  rcases hvid with ⟨_, hsum, hy₁_line, hy₂_line, _, hprod_x, _, _⟩
  by_contra hlt
  push Not at hlt
  have hν_sq_lt : v (ν ^ 2) < 1 := by
    have hsplit : ν ^ 2 = x₁ * x₂ * x₃ + a := by linear_combination -hprod_x
    rw [hsplit]
    refine (v.map_add _ _).trans_lt (max_lt ?_ ha)
    rw [v.map_mul, v.map_mul, hx₁, hx₂, one_mul, one_mul]
    exact hlt
  have hν_lt : v ν < 1 := by
    by_contra hge; push Not at hge
    rw [map_pow] at hν_sq_lt
    exact not_le_of_gt hν_sq_lt (one_le_pow₀ hge)
  have hℓ_mul : v (ℓ * (ℓ + 1)) ≤ 1 := by
    rw [← hsum]
    exact (v.map_add _ _).trans (max_le ((v.map_add _ _).trans (max_le hx₁.le hx₂.le)) hlt.le)
  have hℓ_le : v ℓ ≤ 1 := by
    have hsq := (val_sq_le_of_mul_add_one_le v le_rfl hℓ_mul).1
    by_contra hgt; push Not at hgt
    exact not_lt_of_ge hsq (one_lt_pow₀ hgt (by decide))
  have hres_eq : ∀ {x y : K}, (tateCurve a).toAffine.Equation x y → v x = 1 → y = ℓ * x + ν →
      v (x - ℓ * (ℓ + 1)) < 1 := by
    intro x y heq hx hy_l
    have heq' := (tateCurve_equation_iff a x y).mp heq
    have hid : x ^ 2 * (x - ℓ * (ℓ + 1)) = (2 * ℓ + 1) * ν * x + ν ^ 2 - a := by
      rw [hy_l] at heq'
      linear_combination -heq'
    have hrhs_lt : v ((2 * ℓ + 1) * ν * x + ν ^ 2 - a) < 1 := by
      have h2ℓ : v (2 * ℓ + 1) ≤ 1 := by
        refine (v.map_add _ _).trans (max_le ?_ (by simp))
        rw [v.map_mul]
        have h2 : v (2 : K) ≤ 1 := by simpa using val_natCast_le_one v 2
        exact mul_le_one' h2 hℓ_le
      have ht1 : v ((2 * ℓ + 1) * ν * x) < 1 := by
        rw [v.map_mul, v.map_mul, hx, mul_one]
        calc v (2 * ℓ + 1) * v ν ≤ 1 * v ν := mul_le_mul_right_val h2ℓ
          _ = v ν := one_mul _
          _ < 1 := hν_lt
      rw [sub_eq_add_neg]
      exact (v.map_add _ _).trans_lt (max_lt ((v.map_add _ _).trans_lt (max_lt ht1 hν_sq_lt))
        (by rwa [v.map_neg]))
    rw [← hid, v.map_mul, map_pow, hx, one_pow, one_mul] at hrhs_lt
    exact hrhs_lt
  have hd₂ : v (x₂ - ℓ * (ℓ + 1)) < 1 := hres_eq h₂ hx₂ hy₂_line
  have hx₁_split : x₁ = -(x₂ - ℓ * (ℓ + 1)) + (-x₃) := by linear_combination hsum
  have hx₁_lt : v x₁ < 1 := by
    rw [hx₁_split]
    exact (v.map_add _ _).trans_lt (max_lt (by rwa [v.map_neg]) (by rwa [v.map_neg]))
  rw [hx₁] at hx₁_lt
  exact lt_irrefl 1 hx₁_lt

/-- **Theorem (Unconditional Formal Group Subgroup $E_a^1(K) \le E_a(K)$):**
Over ANY valued field $(K, v)$ of ANY characteristic (including $p = 2, 3$ and mixed char),
$E_a^1(K) = \{\mathcal{O}\} \cup \{(x, y) \in E_a(K) \mid 1 < v(x)\}$ is an `AddSubgroup` of
Mathlib's elliptic curve group `(tateCurve a).toAffine.Point`. -/
def formalGroupSubgroup [DecidableEq K] {a : K} (ha : v a < 1) :
    AddSubgroup (tateCurve a).toAffine.Point where
  carrier := { P | match P with | .zero => True | .some x _ _ => 1 < v x }
  zero_mem' := trivial
  neg_mem' := by
    intro P hP
    cases P with
    | zero => trivial
    | some x y h => simpa [WeierstrassCurve.Affine.Point.neg_some] using hP
  add_mem' := by
    intro P Q hP hQ
    cases P with
    | zero =>
      rw [← WeierstrassCurve.Affine.Point.zero_def, zero_add]
      exact hQ
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
        rw [← WeierstrassCurve.Affine.Point.zero_def, add_zero]
        exact hP
      | some x₂ y₂ h₂ =>
        by_cases hxy : x₁ = x₂ ∧ y₁ = (tateCurve a).toAffine.negY x₂ y₂
        · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2]; trivial
        · rw [WeierstrassCurve.Affine.Point.add_some hxy]
          show 1 < v ((tateCurve a).toAffine.addX x₁ x₂ ((tateCurve a).toAffine.slope x₁ x₂ y₁ y₂))
          rcases lt_trichotomy (v x₁) (v x₂) with hlt | heq | hgt
          · have hxne : x₁ ≠ x₂ := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
            have hslope : (tateCurve a).toAffine.slope x₁ x₂ y₁ y₂ =
                (tateCurve a).toAffine.slope x₂ x₁ y₂ y₁ := by
              rw [WeierstrassCurve.Affine.slope_of_X_ne hxne,
                WeierstrassCurve.Affine.slope_of_X_ne hxne.symm, ← neg_sub y₂ y₁, ← neg_sub x₂ x₁,
                neg_div_neg_eq]
            have haddx : (tateCurve a).toAffine.addX x₁ x₂ ((tateCurve a).toAffine.slope x₁ x₂ y₁ y₂) =
                (tateCurve a).toAffine.addX x₂ x₁ ((tateCurve a).toAffine.slope x₂ x₁ y₂ y₁) := by
              rw [hslope]; simp only [WeierstrassCurve.Affine.addX]; ring
            rw [haddx, tateCurve_val_addX_of_gt_ge_one v ha h₂.1 h₁.1 (le_of_lt hP) hlt]
            exact hP
          · exact tateCurve_val_addX_gt_one_of_eq v ha h₁.1 h₂.1 hxy hP heq
          · rw [tateCurve_val_addX_of_gt_ge_one v ha h₁.1 h₂.1 (le_of_lt hQ) hgt]
            exact hQ

/-- **Theorem (Unconditional Nonsingular Reduction Subgroup $E_a^0(K) \le E_a(K)$):**
Over ANY valued field $(K, v)$ of ANY characteristic (including $p = 2, 3$ and mixed char),
$E_a^0(K) = \{\mathcal{O}\} \cup \{(x, y) \in E_a(K) \mid 1 \le v(x)\}$ is an `AddSubgroup` of
Mathlib's elliptic curve group `(tateCurve a).toAffine.Point`. -/
def nonsingularSubgroup [DecidableEq K] {a : K} (ha : v a < 1) :
    AddSubgroup (tateCurve a).toAffine.Point where
  carrier := { P | match P with | .zero => True | .some x _ _ => 1 ≤ v x }
  zero_mem' := trivial
  neg_mem' := by
    intro P hP
    cases P with
    | zero => trivial
    | some x y h => simpa [WeierstrassCurve.Affine.Point.neg_some] using hP
  add_mem' := by
    intro P Q hP hQ
    cases P with
    | zero =>
      rw [← WeierstrassCurve.Affine.Point.zero_def, zero_add]
      exact hQ
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
        rw [← WeierstrassCurve.Affine.Point.zero_def, add_zero]
        exact hP
      | some x₂ y₂ h₂ =>
        by_cases hxy : x₁ = x₂ ∧ y₁ = (tateCurve a).toAffine.negY x₂ y₂
        · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2]; trivial
        · rw [WeierstrassCurve.Affine.Point.add_some hxy]
          show 1 ≤ v ((tateCurve a).toAffine.addX x₁ x₂ ((tateCurve a).toAffine.slope x₁ x₂ y₁ y₂))
          rcases lt_trichotomy (v x₁) (v x₂) with hlt | heq | hgt
          · have hxne : x₁ ≠ x₂ := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
            have hslope : (tateCurve a).toAffine.slope x₁ x₂ y₁ y₂ =
                (tateCurve a).toAffine.slope x₂ x₁ y₂ y₁ := by
              rw [WeierstrassCurve.Affine.slope_of_X_ne hxne,
                WeierstrassCurve.Affine.slope_of_X_ne hxne.symm, ← neg_sub y₂ y₁, ← neg_sub x₂ x₁,
                neg_div_neg_eq]
            have haddx : (tateCurve a).toAffine.addX x₁ x₂ ((tateCurve a).toAffine.slope x₁ x₂ y₁ y₂) =
                (tateCurve a).toAffine.addX x₂ x₁ ((tateCurve a).toAffine.slope x₂ x₁ y₂ y₁) := by
              rw [hslope]; simp only [WeierstrassCurve.Affine.addX]; ring
            rw [haddx, tateCurve_val_addX_of_gt_ge_one v ha h₂.1 h₁.1 hP hlt]
            exact hP
          · rcases eq_or_lt_of_le hP with hx1_eq1 | hx1_gt1
            · exact tateCurve_val_addX_ge_one_of_eq_one v ha h₁.1 h₂.1 hxy hx1_eq1.symm
                (heq.symm.trans hx1_eq1.symm)
            · exact (tateCurve_val_addX_gt_one_of_eq v ha h₁.1 h₂.1 hxy hx1_gt1 heq).le
          · rw [tateCurve_val_addX_of_gt_ge_one v ha h₁.1 h₂.1 hQ hgt]
            exact hQ

theorem formalGroupSubgroup_le_nonsingularSubgroup [DecidableEq K] {a : K} (ha : v a < 1) :
    formalGroupSubgroup v ha ≤ nonsingularSubgroup v ha := by
  intro P hP
  cases P with
  | zero => trivial
  | some x y h => exact le_of_lt hP

end ValuationTrichotomyAndSubgroups

/-! ## Section 3: Exact Ring-Definable Node Chart Bijection over ANY Henselian Valued Field -/

section NodeChart

variable {K : Type u} [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀) [HenselianLocalRing (ValRing v)]

/-- **Hensel Existence & Uniqueness of the Étale Node Parameter $h(h+1) = x$ (All Characteristics):**
For every $x \in \mathfrak{m}$, there exists a unique $h \in \mathfrak{m}$ with $h(h+1) = x$.
Works in EVERY characteristic (including $p = 2, 3$ and mixed char $(0, p)$)! -/
theorem exists_unique_nodeParam_of_x {x : K} (hx : v x < 1) :
    ∃! h : K, h * (h + 1) = x ∧ v h < 1 := by
  let xO : ValRing v := ⟨x, hx.le⟩
  let f : Polynomial (ValRing v) := X ^ 2 + X - C xO
  have hf_monic : f.Monic := by
    have hdeg : (X - C xO : Polynomial (ValRing v)).degree < (X ^ 2 : Polynomial (ValRing v)).degree := by
      have h1 : (X - C xO : Polynomial (ValRing v)).degree ≤ 1 := by
        calc (X - C xO : Polynomial (ValRing v)).degree
            ≤ max (X : Polynomial (ValRing v)).degree (C xO).degree := degree_sub_le _ _
          _ ≤ max 1 0 := max_le_max degree_X_le degree_C_le
          _ = 1 := by decide
      rw [degree_X_pow]
      exact lt_of_le_of_lt h1 (by decide)
    have hsplit : f = X ^ 2 + (X - C xO) := by simp only [f]; ring
    rw [hsplit]
    exact (monic_X_pow 2).add_of_left hdeg
  have hf_eval : v ((f.eval 0 : ValRing v) : K) < 1 := by
    have h0 : ((f.eval 0 : ValRing v) : K) = -x := by simp [f, xO]
    rw [h0, v.map_neg]
    exact hx
  have hf_deriv : v ((f.derivative.eval 0 : ValRing v) : K) = 1 := by
    have hd : f.derivative = C (2 : ValRing v) * X + 1 := by
      simp only [f, derivative_sub, derivative_add, derivative_X_pow, derivative_X, derivative_C,
        Nat.cast_ofNat, sub_zero, map_ofNat]
      norm_num
    have h0 : ((f.derivative.eval 0 : ValRing v) : K) = 1 := by
      rw [hd]; simp
    rw [h0, v.map_one]
  obtain ⟨hO, ⟨hh_root, hh_lt⟩, hh_uniq⟩ := hensel_lift_simple_root v f hf_monic 0 hf_eval hf_deriv
  have hh_lt' : v (hO : K) < 1 := by simpa using hh_lt
  have hh_eq : (hO : K) * ((hO : K) + 1) = x := by
    have hr : hO ^ 2 + hO - xO = 0 := by simpa [f, IsRoot] using hh_root
    have hK := congrArg (fun z : ValRing v => (z : K)) hr
    change (hO : K) ^ 2 + (hO : K) - x = 0 at hK
    linear_combination hK
  refine ⟨(hO : K), ⟨hh_eq, hh_lt'⟩, ?_⟩
  rintro h' ⟨hh'_eq, hh'_lt⟩
  let h'O : ValRing v := ⟨h', hh'_lt.le⟩
  have h'root : f.IsRoot h'O := by
    simp only [IsRoot, f, eval_sub, eval_add, eval_pow, eval_X, eval_C]
    apply Subtype.ext
    change h' ^ 2 + h' - x = 0
    linear_combination hh'_eq
  have heqO := hh_uniq h'O ⟨h'root, by simpa using hh'_lt⟩
  exact congrArg (fun z : ValRing v => (z : K)) heqO

/-- **Hensel Existence & Uniqueness for the Inverse Node Chart $h(h+1)(1+2h) = d$ (All Characteristics):**
Using the universal monic reciprocal polynomial $H(W) = W^3 - W^2 - 3 d W - 2 d^2$ (with
$H(1) \in \mathfrak{m}$ and $H'(1) = 1 - 3 d \in 1 + \mathfrak{m} \subset \mathcal{O}^\times$
in EVERY characteristic including $p = 2, 3$ and mixed char $(0, p)$), every $d \in \mathfrak{m}$
has a unique preimage $h \in \mathfrak{m}$ with $h(h+1)(1+2h) = d$. -/
theorem exists_unique_nodeParam_of_diff {d : K} (hd : v d < 1) :
    ∃! h : K, h * (h + 1) * (1 + 2 * h) = d ∧ v h < 1 := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨0, ⟨by ring, by simp⟩, ?_⟩
    rintro h ⟨heq, hh_lt⟩
    have h1 : v (h + 1) = 1 := by
      have hsub : v ((h + 1) - 1) < v (1 : K) := by simpa using hh_lt
      simpa using val_eq_of_val_sub_lt v hsub
    have h2 : v (1 + 2 * h) = 1 := by
      have h2le : v (2 : K) ≤ 1 := by simpa using val_natCast_le_one v 2
      have hlt : v (2 * h) < 1 := by
        rw [v.map_mul]
        calc v (2 : K) * v h ≤ 1 * v h := mul_le_mul_right_val h2le
          _ = v h := one_mul _
          _ < 1 := hh_lt
      have hsub : v ((1 + 2 * h) - 1) < v (1 : K) := by simpa using hlt
      simpa using val_eq_of_val_sub_lt v hsub
    have hne1 : h + 1 ≠ 0 := fun h0 => by rw [h0, v.map_zero] at h1; exact zero_ne_one h1
    have hne2 : 1 + 2 * h ≠ 0 := fun h0 => by rw [h0, v.map_zero] at h2; exact zero_ne_one h2
    have h12 : h * (h + 1) = 0 := (mul_eq_zero.mp heq).resolve_right hne2
    exact (mul_eq_zero.mp h12).resolve_right hne1
  · let dO : ValRing v := ⟨d, hd.le⟩
    let H : Polynomial (ValRing v) :=
      X ^ 3 - X ^ 2 - C (3 * dO) * X - C (2 * dO ^ 2)
    have hH_monic : H.Monic := by
      have hsplit : H = X ^ 3 + (-X ^ 2 - C (3 * dO) * X - C (2 * dO ^ 2)) := by
        simp only [H]; ring
      rw [hsplit]
      refine (monic_X_pow 3).add_of_left ?_
      have h2 : (-X ^ 2 : Polynomial (ValRing v)).degree ≤ 2 := by
        rw [degree_neg]; exact degree_X_pow_le 2
      have h1 : (C (3 * dO) * X : Polynomial (ValRing v)).degree ≤ 1 := degree_C_mul_X_le _
      have h0 : (C (2 * dO ^ 2) : Polynomial (ValRing v)).degree ≤ 0 := degree_C_le
      have hle2 : (-X ^ 2 - C (3 * dO) * X - C (2 * dO ^ 2) : Polynomial (ValRing v)).degree ≤ 2 := by
        refine (degree_sub_le _ _).trans (max_le ((degree_sub_le _ _).trans (max_le h2 ?_)) ?_)
        · exact h1.trans (by decide)
        · exact h0.trans (by decide)
      rw [degree_X_pow]
      exact lt_of_le_of_lt hle2 (by decide)
    have hH_eval : v ((H.eval 1 : ValRing v) : K) < 1 := by
      have h1 : ((H.eval 1 : ValRing v) : K) = -(3 * d) + (-(2 * d ^ 2)) := by
        simp only [H, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
        change (1 : K) ^ 3 - 1 ^ 2 - (3 * d) * 1 - 2 * d ^ 2 = -(3 * d) + (-(2 * d ^ 2))
        ring
      rw [h1]
      have h3 : v (3 * d) < 1 := by
        rw [v.map_mul]
        calc v (3 : K) * v d ≤ 1 * v d := mul_le_mul_right_val (by simpa using val_natCast_le_one v 3)
          _ = v d := one_mul _
          _ < 1 := hd
      have h2 : v (2 * d ^ 2) < 1 := by
        rw [v.map_mul, map_pow]
        calc v (2 : K) * v d ^ 2 ≤ 1 * v d ^ 2 := mul_le_mul_right_val (by simpa using val_natCast_le_one v 2)
          _ = v d ^ 2 := one_mul _
          _ < 1 := pow_lt_one₀ zero_le hd (by decide)
      exact (v.map_add _ _).trans_lt (max_lt (by rwa [v.map_neg]) (by rwa [v.map_neg]))
    have hH_deriv : v ((H.derivative.eval 1 : ValRing v) : K) = 1 := by
      have hdH : H.derivative = C (3 : ValRing v) * X ^ 2 - C (2 : ValRing v) * X - C (3 * dO) := by
        simp only [H, derivative_sub, derivative_X_pow, derivative_mul, derivative_C, derivative_X,
          Nat.cast_ofNat, zero_mul, zero_add, mul_one, sub_zero, map_ofNat]
        norm_num
      have h1 : ((H.derivative.eval 1 : ValRing v) : K) = 1 - 3 * d := by
        rw [hdH]
        simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]
        change (3 : K) * 1 ^ 2 - 2 * 1 - 3 * d = 1 - 3 * d
        ring
      rw [h1]
      have h3 : v (3 * d) < 1 := by
        rw [v.map_mul]
        calc v (3 : K) * v d ≤ 1 * v d := mul_le_mul_right_val (by simpa using val_natCast_le_one v 3)
          _ = v d := one_mul _
          _ < 1 := hd
      have hsub : v ((1 - 3 * d) - 1) < v (1 : K) := by
        simpa [sub_sub_cancel_left, v.map_neg] using h3
      simpa using val_eq_of_val_sub_lt v hsub
    obtain ⟨wO, ⟨hw_root, hw_lt⟩, _⟩ := hensel_lift_simple_root v H hH_monic 1 hH_eval hH_deriv
    have hw_val : v (wO : K) = 1 := by
      simpa using val_eq_of_val_sub_lt v (x := (wO : K)) (y := 1) (by simpa using hw_lt)
    have hw_ne : (wO : K) ≠ 0 := fun h0 => by rw [h0, v.map_zero] at hw_val; exact zero_ne_one hw_val
    have hw_eq : (wO : K) ^ 3 - (wO : K) ^ 2 - 3 * d * (wO : K) - 2 * d ^ 2 = 0 := by
      have hr : wO ^ 3 - wO ^ 2 - 3 * dO * wO - 2 * dO ^ 2 = 0 := by
        simpa [H, IsRoot] using hw_root
      exact congrArg (fun z : ValRing v => (z : K)) hr
    let h : K := d / (wO : K)
    have hh_val : v h < 1 := by
      rw [show h = d / (wO : K) from rfl, map_div₀, hw_val, div_one]; exact hd
    have hh_eq : h * (h + 1) * (1 + 2 * h) = d := by
      dsimp only [h]
      field_simp [hw_ne]
      linear_combination -hw_eq
    refine ⟨h, ⟨hh_eq, hh_val⟩, ?_⟩
    rintro h' ⟨hh'_eq, hh'_lt⟩
    have hdiff : (h' - h) * (1 + 3 * (h' + h) + 2 * (h' ^ 2 + h' * h + h ^ 2)) = 0 := by
      linear_combination hh'_eq - hh_eq
    have hunit : v (1 + 3 * (h' + h) + 2 * (h' ^ 2 + h' * h + h ^ 2)) = 1 := by
      have hterm1 : v (3 * (h' + h)) < 1 := by
        rw [v.map_mul]
        calc v (3 : K) * v (h' + h) ≤ 1 * v (h' + h) :=
              mul_le_mul_right_val (by simpa using val_natCast_le_one v 3)
          _ = v (h' + h) := one_mul _
          _ < 1 := (v.map_add _ _).trans_lt (max_lt hh'_lt hh_val)
      have hterm2 : v (2 * (h' ^ 2 + h' * h + h ^ 2)) < 1 := by
        rw [v.map_mul]
        have hsum2 : v (h' ^ 2 + h' * h + h ^ 2) < 1 := by
          refine (v.map_add _ _).trans_lt (max_lt ((v.map_add _ _).trans_lt (max_lt ?_ ?_)) ?_)
          · rw [map_pow]; exact pow_lt_one₀ zero_le hh'_lt (by decide)
          · rw [v.map_mul]; exact mul_lt_one_val hh'_lt hh_val
          · rw [map_pow]; exact pow_lt_one₀ zero_le hh_val (by decide)
        calc v (2 : K) * v (h' ^ 2 + h' * h + h ^ 2) ≤ 1 * v (h' ^ 2 + h' * h + h ^ 2) :=
              mul_le_mul_right_val (by simpa using val_natCast_le_one v 2)
          _ = v (h' ^ 2 + h' * h + h ^ 2) := one_mul _
          _ < 1 := hsum2
      have hsub : v ((1 + 3 * (h' + h) + 2 * (h' ^ 2 + h' * h + h ^ 2)) - 1) < v (1 : K) := by
        have heq_sub : (1 + 3 * (h' + h) + 2 * (h' ^ 2 + h' * h + h ^ 2)) - 1 =
            3 * (h' + h) + 2 * (h' ^ 2 + h' * h + h ^ 2) := by ring
        rw [heq_sub, v.map_one]
        exact (v.map_add _ _).trans_lt (max_lt hterm1 hterm2)
      simpa using val_eq_of_val_sub_lt v hsub
    have hfac_ne : 1 + 3 * (h' + h) + 2 * (h' ^ 2 + h' * h + h ^ 2) ≠ 0 := by
      intro h0; rw [h0, v.map_zero] at hunit; exact zero_ne_one hunit
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hfac_ne)

/-- The canonical étale node parameter $h(x) \in \mathfrak{m}$ solving $h(h+1) = x$. -/
noncomputable def nodeParamOfX {x : K} (hx : v x < 1) : K :=
  (exists_unique_nodeParam_of_x v hx).choose

lemma nodeParamOfX_spec {x : K} (hx : v x < 1) :
    nodeParamOfX v hx * (nodeParamOfX v hx + 1) = x ∧ v (nodeParamOfX v hx) < 1 :=
  (exists_unique_nodeParam_of_x v hx).choose_spec.1

lemma nodeParamOfX_unique {x h : K} (hx : v x < 1) (heq : h * (h + 1) = x) (hh : v h < 1) :
    h = nodeParamOfX v hx :=
  (exists_unique_nodeParam_of_x v hx).choose_spec.2 h ⟨heq, hh⟩

lemma val_nodeParamOfX {x : K} (hx : v x < 1) : v (nodeParamOfX v hx) = v x := by
  have ⟨heq, hh⟩ := nodeParamOfX_spec v hx
  have h1 : v (nodeParamOfX v hx + 1) = 1 := by
    simpa using val_eq_of_val_sub_lt v (x := nodeParamOfX v hx + 1) (y := 1) (by simpa using hh)
  conv_rhs => rw [← heq]
  rw [v.map_mul, h1, mul_one]

/-- The singular tube of $E_a(K)$: affine points with $v(x) < 1$ (equivalently $v(y) < 1$). -/
def SingularTube (a : K) : Type u :=
  { p : K × K // (tateCurve a).toAffine.Equation p.1 p.2 ∧ v p.1 < 1 }

/-- The open node hyperbola $\{(U, V) \in \mathfrak{m}^2 \mid U V = a\}$. -/
def NodeHyperbola (a : K) : Type u :=
  { p : K × K // v p.1 < 1 ∧ v p.2 < 1 ∧ p.1 * p.2 = a }

/-- **Theorem (Exact Ring-Definable Node Chart Bijection — All Characteristics):**
Over ANY Henselian valued field $(K, v)$ of ANY characteristic (including $p = 2, 3$ and mixed
characteristic $(0, p)$) and any $a \in K$ with $v(a) < 1$, the Hensel maps
$$(x, y) \mapsto (y - x h, y + x + x h) \qquad (h \in \mathfrak{m},\; h(h+1) = x)$$
and
$$(U, V) \mapsto (h(h+1), U + h^2(h+1)) \qquad (h \in \mathfrak{m},\; h(h+1)(1+2h) = V - U)$$
define a canonical bijection `SingularTube v a ≃ NodeHyperbola v a`. -/
noncomputable def nodeChartEquiv {a : K} (ha : v a < 1) :
    SingularTube v a ≃ NodeHyperbola v a where
  toFun P :=
    let x := P.1.1
    let y := P.1.2
    let h := nodeParamOfX v P.2.2
    let U := y - x * h
    let V := y + x + x * h
    ⟨(U, V), by
      have ⟨hh_eq, hh_lt⟩ := nodeParamOfX_spec v P.2.2
      have hy_lt : v y < 1 := (tateCurve_val_lt_one_iff v ha P.2.1).mp P.2.2
      have hxh_lt : v (x * h) < 1 := by
        rw [v.map_mul]; exact mul_lt_one_val P.2.2 hh_lt
      have hU_lt : v U < 1 := by
        dsimp only [U]; rw [sub_eq_add_neg]
        exact (v.map_add _ _).trans_lt (max_lt hy_lt (by rwa [v.map_neg]))
      have hV_lt : v V < 1 := by
        dsimp only [V]
        exact (v.map_add _ _).trans_lt (max_lt ((v.map_add _ _).trans_lt (max_lt hy_lt P.2.2)) hxh_lt)
      have hUV : U * V = a := by
        have heq := (tateCurve_equation_iff a x y).mp P.2.1
        dsimp only [U, V]
        linear_combination heq - x ^ 2 * hh_eq
      exact ⟨hU_lt, hV_lt, hUV⟩⟩
  invFun Q :=
    let U := Q.1.1
    let V := Q.1.2
    have hdiff : v (V - U) < 1 := by
      rw [sub_eq_add_neg]
      exact (v.map_add _ _).trans_lt (max_lt Q.2.2.1 (by rw [v.map_neg]; exact Q.2.1))
    let h := (exists_unique_nodeParam_of_diff v hdiff).choose
    let x := h * (h + 1)
    let y := U + x * h
    ⟨(x, y), by
      have ⟨hh_eq, hh_lt⟩ := (exists_unique_nodeParam_of_diff v hdiff).choose_spec.1
      have hh_lt' : v h < 1 := hh_lt
      have hx_lt : v x < 1 := by
        dsimp only [x]
        have h1 : v (h + 1) = 1 := by
          simpa using val_eq_of_val_sub_lt v (x := h + 1) (y := 1) (by simpa using hh_lt')
        rw [v.map_mul, h1, mul_one]; exact hh_lt'
      have heq : (tateCurve a).toAffine.Equation x y := by
        rw [tateCurve_equation_iff]
        have hV_eq : V = U + x * (1 + 2 * h) := by
          change V = U + (h * (h + 1)) * (1 + 2 * h)
          linear_combination -hh_eq
        have hUV : U * V = a := Q.2.2.2
        rw [hV_eq] at hUV
        dsimp only [y, x] at *
        linear_combination hUV
      exact ⟨heq, hx_lt⟩⟩
  left_inv P := by
    apply Subtype.ext
    ext
    · set x := P.1.1
      set y := P.1.2
      set h := nodeParamOfX v P.2.2
      have ⟨hh_eq, hh_lt⟩ := nodeParamOfX_spec v P.2.2
      set U := y - x * h
      set V := y + x + x * h
      have hdiff_eq : V - U = h * (h + 1) * (1 + 2 * h) := by
        dsimp only [U, V]; linear_combination -(1 + 2 * h) * hh_eq
      have hdiff_lt : v (V - U) < 1 := by
        have hy_lt : v y < 1 := (tateCurve_val_lt_one_iff v ha P.2.1).mp P.2.2
        have hxh_lt : v (x * h) < 1 := by rw [v.map_mul]; exact mul_lt_one_val P.2.2 hh_lt
        have hU_lt : v U < 1 := by
          dsimp only [U]; rw [sub_eq_add_neg]
          exact (v.map_add _ _).trans_lt (max_lt hy_lt (by rwa [v.map_neg]))
        have hV_lt : v V < 1 := by
          dsimp only [V]
          exact (v.map_add _ _).trans_lt (max_lt ((v.map_add _ _).trans_lt (max_lt hy_lt P.2.2)) hxh_lt)
        rw [sub_eq_add_neg]; exact (v.map_add _ _).trans_lt (max_lt hV_lt (by rwa [v.map_neg]))
      have hh'_eq : (exists_unique_nodeParam_of_diff v hdiff_lt).choose = h :=
        ((exists_unique_nodeParam_of_diff v hdiff_lt).choose_spec.2 h ⟨hdiff_eq.symm, hh_lt⟩).symm
      change (exists_unique_nodeParam_of_diff v hdiff_lt).choose *
        ((exists_unique_nodeParam_of_diff v hdiff_lt).choose + 1) = x
      rw [hh'_eq]
      exact hh_eq
    · set x := P.1.1
      set y := P.1.2
      set h := nodeParamOfX v P.2.2
      have ⟨hh_eq, hh_lt⟩ := nodeParamOfX_spec v P.2.2
      set U := y - x * h
      set V := y + x + x * h
      have hdiff_eq : V - U = h * (h + 1) * (1 + 2 * h) := by
        dsimp only [U, V]; linear_combination -(1 + 2 * h) * hh_eq
      have hdiff_lt : v (V - U) < 1 := by
        have hy_lt : v y < 1 := (tateCurve_val_lt_one_iff v ha P.2.1).mp P.2.2
        have hxh_lt : v (x * h) < 1 := by rw [v.map_mul]; exact mul_lt_one_val P.2.2 hh_lt
        have hU_lt : v U < 1 := by
          dsimp only [U]; rw [sub_eq_add_neg]
          exact (v.map_add _ _).trans_lt (max_lt hy_lt (by rwa [v.map_neg]))
        have hV_lt : v V < 1 := by
          dsimp only [V]
          exact (v.map_add _ _).trans_lt (max_lt ((v.map_add _ _).trans_lt (max_lt hy_lt P.2.2)) hxh_lt)
        rw [sub_eq_add_neg]; exact (v.map_add _ _).trans_lt (max_lt hV_lt (by rwa [v.map_neg]))
      have hh'_eq : (exists_unique_nodeParam_of_diff v hdiff_lt).choose = h :=
        ((exists_unique_nodeParam_of_diff v hdiff_lt).choose_spec.2 h ⟨hdiff_eq.symm, hh_lt⟩).symm
      change U + ((exists_unique_nodeParam_of_diff v hdiff_lt).choose *
        ((exists_unique_nodeParam_of_diff v hdiff_lt).choose + 1)) *
        (exists_unique_nodeParam_of_diff v hdiff_lt).choose = y
      rw [hh'_eq, hh_eq]
      dsimp only [U]; ring
  right_inv Q := by
    apply Subtype.ext
    set U := Q.1.1
    set V := Q.1.2
    have hdiff_lt : v (V - U) < 1 := by
      rw [sub_eq_add_neg]
      exact (v.map_add _ _).trans_lt (max_lt Q.2.2.1 (by rw [v.map_neg]; exact Q.2.1))
    set h := (exists_unique_nodeParam_of_diff v hdiff_lt).choose
    have ⟨hh_eq, hh_lt⟩ := (exists_unique_nodeParam_of_diff v hdiff_lt).choose_spec.1
    have hh_lt' : v h < 1 := hh_lt
    set x := h * (h + 1)
    set y := U + x * h
    have hx_lt : v x < 1 := by
      dsimp only [x]
      have h1 : v (h + 1) = 1 := by
        simpa using val_eq_of_val_sub_lt v (x := h + 1) (y := 1) (by simpa using hh_lt')
      rw [v.map_mul, h1, mul_one]; exact hh_lt'
    have hparam_eq : nodeParamOfX v hx_lt = h := (nodeParamOfX_unique v hx_lt rfl hh_lt').symm
    ext
    · change y - x * nodeParamOfX v hx_lt = U
      rw [hparam_eq]; dsimp only [y]; ring
    · change y + x + x * nodeParamOfX v hx_lt = V
      rw [hparam_eq]; dsimp only [y, x]; linear_combination hh_eq

/-- Elliptic negation on the singular tube $(x, y) \mapsto (x, -y - x)$ corresponds EXACTLY to
$(U, V) \mapsto (-V, -U)$ in the node chart! -/
theorem nodeChartEquiv_neg {a : K} (ha : v a < 1) (P : SingularTube v a) :
    let Pneg : SingularTube v a :=
      ⟨(P.1.1, -P.1.2 - P.1.1),
        ⟨by simpa [tateCurve_negY] using (WeierstrassCurve.Affine.equation_neg P.1.1 P.1.2).mpr P.2.1,
         P.2.2⟩⟩
    (nodeChartEquiv v ha Pneg).1 = (-(nodeChartEquiv v ha P).1.2, -(nodeChartEquiv v ha P).1.1) := by
  intro Pneg
  refine Prod.ext ?_ ?_
  · change (-P.1.2 - P.1.1) - P.1.1 * nodeParamOfX v P.2.2 =
      -(P.1.2 + P.1.1 + P.1.1 * nodeParamOfX v P.2.2)
    ring
  · change (-P.1.2 - P.1.1) + P.1.1 + P.1.1 * nodeParamOfX v P.2.2 =
      -(P.1.2 - P.1.1 * nodeParamOfX v P.2.2)
    ring

/-- Exact valuation bounds on the node chart: for every singular point $P$, $v(a) < v(U(P)) < 1$
and $v(U(P)) \cdot v(V(P)) = v(a)$. -/
theorem nodeChart_val_bounds {a : K} (ha0 : a ≠ 0) (ha : v a < 1) (P : SingularTube v a) :
    v a < v (nodeChartEquiv v ha P).1.1 ∧
    v (nodeChartEquiv v ha P).1.1 < 1 ∧
    v (nodeChartEquiv v ha P).1.1 * v (nodeChartEquiv v ha P).1.2 = v a := by
  have ⟨hU, hV, hUV⟩ := (nodeChartEquiv v ha P).2
  have hmul : v (nodeChartEquiv v ha P).1.1 * v (nodeChartEquiv v ha P).1.2 = v a := by
    rw [← v.map_mul, hUV]
  have hU_pos : 0 < v (nodeChartEquiv v ha P).1.1 := by
    by_contra h0
    have h0' : v (nodeChartEquiv v ha P).1.1 = 0 := le_zero_iff.mp (not_lt.mp h0)
    rw [h0', zero_mul] at hmul
    exact ha0 (v.zero_iff.mp hmul.symm)
  have hva_lt : v a < v (nodeChartEquiv v ha P).1.1 := by
    rw [← hmul]
    simpa [mul_one] using mul_lt_mul_of_pos_left hV hU_pos
  exact ⟨hva_lt, hU, hmul⟩

/-- Every element $u \in K$ with $v(a) < v(u) < 1$ is realized as the $U$-coordinate of a unique
singular point on $E_a(K)$. -/
theorem nodeChart_val_surj {a u : K} (ha : v a < 1) (hlo : v a < v u) (hhi : v u < 1) :
    ∃! P : SingularTube v a, (nodeChartEquiv v ha P).1.1 = u := by
  have hu0 : u ≠ 0 := fun h => by rw [h, v.map_zero] at hlo; exact not_lt_of_ge zero_le hlo
  have hV_lt : v (a / u) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr (v.ne_zero_iff.mpr hu0))]
    exact hlo
  let Q : NodeHyperbola v a := ⟨(u, a / u), ⟨hhi, hV_lt, mul_div_cancel₀ a hu0⟩⟩
  refine ⟨(nodeChartEquiv v ha).symm Q, ?_, ?_⟩
  · change (nodeChartEquiv v ha ((nodeChartEquiv v ha).symm Q)).1.1 = u
    rw [Equiv.apply_symm_apply]
  · intro P hP
    apply (nodeChartEquiv v ha).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    ext
    · exact hP
    · have hUV : (nodeChartEquiv v ha P).1.1 * (nodeChartEquiv v ha P).1.2 = a :=
        (nodeChartEquiv v ha P).2.2.2
      rw [hP] at hUV
      exact eq_div_of_mul_eq hu0 (by rw [mul_comm]; exact hUV)

end NodeChart

/-! ## Section 4: Characteristic-$p$ Frobenius and Exact Closed-Form Verschiebung ($p = 2, 3$) -/

section FrobeniusAndVerschiebung

section GeneralCharP

variable {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- **Characteristic-$p$ Frobenius Map on $E_a$:**
In characteristic $p$, $(x, y) \mapsto (x^p, y^p)$ preserves the Weierstrass equation $E_a \to E_{a^p}$. -/
lemma tateCurve_frobenius_equation {a x y : K}
    (h : (tateCurve a).toAffine.Equation x y) :
    (tateCurve (a ^ p)).toAffine.Equation (x ^ p) (y ^ p) := by
  rw [tateCurve_equation_iff] at h ⊢
  have hf := congrArg (frobenius K p) h
  simpa only [frobenius_def, map_add, map_mul, map_pow, ← pow_mul, mul_comm p] using hf

lemma tateCurve_frobenius_nonsingular {a x y : K}
    (h : (tateCurve a).toAffine.Nonsingular x y) :
    (tateCurve (a ^ p)).toAffine.Nonsingular (x ^ p) (y ^ p) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff'] at h ⊢
  refine ⟨tateCurve_frobenius_equation p h.1, ?_⟩
  rcases h.2 with hx | hy
  · left
    intro h0
    apply hx
    apply (frobenius_inj K p)
    rw [map_zero]
    have hmap : frobenius K p
        ((tateCurve a).a₁ * y - (3 * x ^ 2 + 2 * (tateCurve a).a₂ * x + (tateCurve a).a₄)) =
        (tateCurve (a ^ p)).a₁ * y ^ p -
          (3 * (x ^ p) ^ 2 + 2 * (tateCurve (a ^ p)).a₂ * x ^ p + (tateCurve (a ^ p)).a₄) := by
      simp only [tateCurve_a₁, tateCurve_a₂, tateCurve_a₄, frobenius_def, map_sub,
        map_mul, map_pow, map_ofNat, one_mul, mul_zero, zero_mul, add_zero, ← pow_mul, mul_comm p]
    rw [hmap]; exact h0
  · right
    intro h0
    apply hy
    apply (frobenius_inj K p)
    rw [map_zero]
    have hmap : frobenius K p (2 * y + (tateCurve a).a₁ * x + (tateCurve a).a₃) =
        2 * y ^ p + (tateCurve (a ^ p)).a₁ * x ^ p + (tateCurve (a ^ p)).a₃ := by
      simp only [tateCurve_a₁, tateCurve_a₃, frobenius_def, map_add, map_mul, map_ofNat, one_mul,
        add_zero]
    rw [hmap]; exact h0

/-- Underlying point map for the characteristic-$p$ Frobenius morphism $F_p : E_a(K) \to E_{a^p}(K)$. -/
def frobeniusPointFun (a : K) :
    (tateCurve a).toAffine.Point → (tateCurve (a ^ p)).toAffine.Point
  | .zero => .zero
  | .some x y h => .some (x ^ p) (y ^ p) (tateCurve_frobenius_nonsingular p h)

@[simp] lemma frobeniusPointFun_zero (a : K) : frobeniusPointFun p a 0 = 0 := rfl

@[simp] lemma frobeniusPointFun_some (a x y : K) (h : (tateCurve a).toAffine.Nonsingular x y) :
    frobeniusPointFun p a (.some x y h) = .some (x ^ p) (y ^ p) (tateCurve_frobenius_nonsingular p h) :=
  rfl

/-- The characteristic-$p$ Frobenius morphism $F_p : E_a(K) \to+ E_{a^p}(K)$ as an `AddMonoidHom`. -/
def frobeniusHom [DecidableEq K] (a : K) :
    (tateCurve a).toAffine.Point →+ (tateCurve (a ^ p)).toAffine.Point where
  toFun := frobeniusPointFun p a
  map_zero' := rfl
  map_add' P Q := by
    have hmap_curve : (tateCurve a).toAffine.map (frobenius K p) = (tateCurve (a ^ p)).toAffine := by
      change (tateCurve a).map (frobenius K p) = tateCurve (a ^ p)
      rw [tateCurve_map, frobenius_def]
    cases P with
    | zero =>
      rw [← WeierstrassCurve.Affine.Point.zero_def, zero_add, frobeniusPointFun_zero, zero_add]
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
        rw [← WeierstrassCurve.Affine.Point.zero_def, add_zero, frobeniusPointFun_zero, add_zero]
      | some x₂ y₂ h₂ =>
        by_cases hxy : x₁ = x₂ ∧ y₁ = (tateCurve a).toAffine.negY x₂ y₂
        · have hxy' : x₁ ^ p = x₂ ^ p ∧ y₁ ^ p = (tateCurve (a ^ p)).toAffine.negY (x₂ ^ p) (y₂ ^ p) := by
            refine ⟨by rw [hxy.1], ?_⟩
            have hneg := WeierstrassCurve.Affine.map_negY (W' := (tateCurve a).toAffine)
              (frobenius K p) x₂ y₂
            rw [hmap_curve] at hneg
            simpa only [frobenius_def, ← hxy.2] using hneg.symm
          rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2, frobeniusPointFun_zero,
            frobeniusPointFun_some, frobeniusPointFun_some,
            WeierstrassCurve.Affine.Point.add_of_Y_eq hxy'.1 hxy'.2]
        · have hxy' : ¬(x₁ ^ p = x₂ ^ p ∧
              y₁ ^ p = (tateCurve (a ^ p)).toAffine.negY (x₂ ^ p) (y₂ ^ p)) := by
            rintro ⟨hx', hy'⟩
            apply hxy
            have hx : x₁ = x₂ := frobenius_inj K p hx'
            have hneg := WeierstrassCurve.Affine.map_negY (W' := (tateCurve a).toAffine)
              (frobenius K p) x₂ y₂
            rw [hmap_curve] at hneg
            have hy : y₁ = (tateCurve a).toAffine.negY x₂ y₂ := by
              apply frobenius_inj K p
              change y₁ ^ p = (frobenius K p) ((tateCurve a).toAffine.negY x₂ y₂)
              rw [← hneg]
              exact hy'
            exact ⟨hx, hy⟩
          rw [WeierstrassCurve.Affine.Point.add_some hxy, frobeniusPointFun_some,
            frobeniusPointFun_some, frobeniusPointFun_some,
            WeierstrassCurve.Affine.Point.add_some hxy']
          have hs := WeierstrassCurve.Affine.map_slope (W := (tateCurve a).toAffine)
            (frobenius K p) x₁ x₂ y₁ y₂
          have hx := WeierstrassCurve.Affine.map_addX (W' := (tateCurve a).toAffine)
            (frobenius K p) x₁ x₂ ((tateCurve a).toAffine.slope x₁ x₂ y₁ y₂)
          have hy := WeierstrassCurve.Affine.map_addY (W' := (tateCurve a).toAffine)
            (frobenius K p) (x₁ := x₁) (x₂ := x₂) (y₁ := y₁)
            ((tateCurve a).toAffine.slope x₁ x₂ y₁ y₂)
          rw [hmap_curve] at hs hx hy
          have hs' : (tateCurve (a ^ p)).toAffine.slope (x₁ ^ p) (x₂ ^ p) (y₁ ^ p) (y₂ ^ p) =
              ((tateCurve a).toAffine.slope x₁ x₂ y₁ y₂) ^ p := hs
          have hx' : ((tateCurve a).toAffine.addX x₁ x₂
              ((tateCurve a).toAffine.slope x₁ x₂ y₁ y₂)) ^ p =
              (tateCurve (a ^ p)).toAffine.addX (x₁ ^ p) (x₂ ^ p)
                ((tateCurve (a ^ p)).toAffine.slope (x₁ ^ p) (x₂ ^ p) (y₁ ^ p) (y₂ ^ p)) := by
            rw [hs']; exact hx.symm
          have hy' : ((tateCurve a).toAffine.addY x₁ x₂ y₁
              ((tateCurve a).toAffine.slope x₁ x₂ y₁ y₂)) ^ p =
              (tateCurve (a ^ p)).toAffine.addY (x₁ ^ p) (x₂ ^ p) (y₁ ^ p)
                ((tateCurve (a ^ p)).toAffine.slope (x₁ ^ p) (x₂ ^ p) (y₁ ^ p) (y₂ ^ p)) := by
            rw [hs']; exact hy.symm
          exact (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mpr ⟨hx', hy'⟩

/-- Frobenius preserves $E_a^0(K)$ and reflects membership in $E_a^0(K)$. -/
theorem frobeniusHom_mem_nonsingular_iff [DecidableEq K]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    {a : K} (ha : v a < 1) (P : (tateCurve a).toAffine.Point) :
    frobeniusHom p a P ∈ nonsingularSubgroup v (by
      rw [map_pow]; exact pow_lt_one₀ zero_le ha (Fact.out : p.Prime).ne_zero) ↔
      P ∈ nonsingularSubgroup v ha := by
  cases P with
  | zero =>
    rw [← WeierstrassCurve.Affine.Point.zero_def, map_zero]
    exact ⟨fun _ => trivial, fun _ => trivial⟩
  | some x y h =>
    change 1 ≤ v (x ^ p) ↔ 1 ≤ v x
    rw [map_pow]
    constructor
    · intro hge
      by_contra hlt; push Not at hlt
      exact not_lt_of_ge hge (pow_lt_one₀ zero_le hlt (Fact.out : p.Prime).ne_zero)
    · exact fun hge => one_le_pow₀ hge

/-- Frobenius acts on the singular-tube node chart by $(U, V) \mapsto (U^p, V^p)$ (scaling
component strata $k \mapsto p k$). -/
theorem frobenius_nodeChart {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) [HenselianLocalRing (ValRing v)]
    {a : K} (ha : v a < 1) (P : SingularTube v a) :
    have hap : v (a ^ p) < 1 := by
      rw [map_pow]; exact pow_lt_one₀ zero_le ha (Fact.out : p.Prime).ne_zero
    let FP : SingularTube v (a ^ p) :=
      ⟨(P.1.1 ^ p, P.1.2 ^ p),
        ⟨tateCurve_frobenius_equation p P.2.1,
         by rw [map_pow]; exact pow_lt_one₀ zero_le P.2.2 (Fact.out : p.Prime).ne_zero⟩⟩
    (nodeChartEquiv v hap FP).1 =
      ((nodeChartEquiv v ha P).1.1 ^ p, (nodeChartEquiv v ha P).1.2 ^ p) := by
  intro hap FP
  set h := nodeParamOfX v P.2.2
  have ⟨hh_eq, hh_lt⟩ := nodeParamOfX_spec v P.2.2
  have hhp_eq : h ^ p * (h ^ p + 1) = P.1.1 ^ p := by
    have := congrArg (frobenius K p) hh_eq
    simpa only [frobenius_def, map_mul, map_add, map_one] using this
  have hhp_lt : v (h ^ p) < 1 := by
    rw [map_pow]; exact pow_lt_one₀ zero_le hh_lt (Fact.out : p.Prime).ne_zero
  have hparam : nodeParamOfX v FP.2.2 = h ^ p :=
    (nodeParamOfX_unique v FP.2.2 hhp_eq hhp_lt).symm
  ext
  · change P.1.2 ^ p - P.1.1 ^ p * nodeParamOfX v FP.2.2 = (P.1.2 - P.1.1 * h) ^ p
    rw [hparam]
    have h1 : frobenius K p (P.1.2 - P.1.1 * h) =
        frobenius K p P.1.2 - frobenius K p P.1.1 * frobenius K p h := by
      rw [map_sub, map_mul]
    exact h1.symm
  · change P.1.2 ^ p + P.1.1 ^ p + P.1.1 ^ p * nodeParamOfX v FP.2.2 =
      (P.1.2 + P.1.1 + P.1.1 * h) ^ p
    rw [hparam]
    have h1 : frobenius K p (P.1.2 + P.1.1 + P.1.1 * h) =
        frobenius K p P.1.2 + frobenius K p P.1.1 + frobenius K p P.1.1 * frobenius K p h := by
      rw [map_add, map_add, map_mul]
    exact h1.symm

end GeneralCharP

section CharTwoVerschiebung

variable {K : Type u} [Field K] [CharP K 2]

/-- **Exact Characteristic-2 Two-Torsion Criterion on $E_a$:**
In characteristic $2$, $(tateCurve\;a)(K)$ contains a nonzero $2$-torsion point if and only if
$a$ is a square in $K$ (namely $T = (0, b)$ with $b^2 = a$). -/
theorem charTwo_twoTorsion_iff [DecidableEq K] {a : K} (ha : a ≠ 0) :
    (∃ P : (tateCurve a).toAffine.Point, P ≠ 0 ∧ P + P = 0) ↔ ∃ b : K, b ^ 2 = a := by
  have h20 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hΔ : (tateCurve a).Δ ≠ 0 := by
    rw [tateCurve_Δ]
    have h432 : (432 : K) = 0 := by
      have : (432 : K) = 216 * (2 : K) := by ring
      rw [this, h20, mul_zero]
    rw [h432, zero_mul, add_zero, mul_one, neg_ne_zero]
    exact ha
  constructor
  · rintro ⟨P, hP0, h2P⟩
    cases P with
    | zero => exact absurd rfl hP0
    | some x y hns =>
      have hy : y = (tateCurve a).toAffine.negY x y := by
        by_contra hne
        rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hne] at h2P
        exact WeierstrassCurve.Affine.Point.some_ne_zero _ h2P
      rw [tateCurve_negY] at hy
      have hx0 : x = 0 := by linear_combination hy - y * h20
      have heq := (tateCurve_equation_iff a x y).mp hns.1
      rw [hx0] at heq
      exact ⟨y, by linear_combination heq⟩
  · rintro ⟨b, hb⟩
    have heq : (tateCurve a).toAffine.Equation 0 b := by
      rw [tateCurve_equation_iff]; linear_combination hb
    have hns : (tateCurve a).toAffine.Nonsingular 0 b :=
      (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp heq
    refine ⟨.some 0 b hns, WeierstrassCurve.Affine.Point.some_ne_zero hns, ?_⟩
    refine WeierstrassCurve.Affine.Point.add_self_of_Y_eq ?_
    rw [tateCurve_negY]; linear_combination b * h20

/-- **Exact Closed-Form Characteristic-2 Verschiebung $V_2 : E_{a^2} \to E_a$:**
For $(X, Y) \in E_{a^2}(K)$ with $X \ne 0$, the formula
$$V_2(X, Y) = \left(X + \frac{a}{X},\;\; Y + a + \frac{a(X + Y + a)}{X^2}\right)$$
lands on $E_a(K)$! -/
theorem verschiebungCharTwo_equation {a X Y : K}
    (h : (tateCurve (a ^ 2)).toAffine.Equation X Y) (hX : X ≠ 0) :
    (tateCurve a).toAffine.Equation (X + a / X) (Y + a + a * (X + Y + a) / X ^ 2) := by
  have h20 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have heq := (tateCurve_equation_iff (a ^ 2) X Y).mp h
  rw [tateCurve_equation_iff]
  field_simp [hX]
  linear_combination
    (X ^ 4 + 2 * a * X ^ 2 + a ^ 2) * heq
    + (a * X ^ 3 * Y + a * X ^ 4 * Y + a ^ 2 * X * Y + a ^ 2 * X ^ 2 + 2 * a ^ 2 * X ^ 2 * Y
       + a ^ 2 * X ^ 3 + a ^ 2 * X ^ 4 + a ^ 3 * Y + a ^ 3 * X + 2 * a ^ 3 * X ^ 2 + a ^ 4) * h20

/-- Exact factorization $[2]_{E_a} = V_2 \circ F_2$ on affine coordinates of $E_a$ in characteristic $2$:
for any point $(x, y) \in E_a(K)$ with $x \ne 0$, doubling $(x, y)$ on $E_a$ equals $V_2(x^2, y^2)$. -/
theorem verschiebungCharTwo_comp_frobenius [DecidableEq K] {a x y : K}
    (h : (tateCurve a).toAffine.Equation x y) (hx : x ≠ 0) :
    let ℓ := (tateCurve a).toAffine.slope x x y y
    (tateCurve a).toAffine.addX x x ℓ = x ^ 2 + a / x ^ 2 ∧
    (tateCurve a).toAffine.addY x x y ℓ = y ^ 2 + a + a * (x ^ 2 + y ^ 2 + a) / (x ^ 2) ^ 2 := by
  have h20 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have heq := (tateCurve_equation_iff a x y).mp h
  have hne : y ≠ (tateCurve a).toAffine.negY x y := by
    intro hy; rw [tateCurve_negY] at hy
    apply hx; linear_combination hy - y * h20
  have hℓ : (tateCurve a).toAffine.slope x x y y = (x ^ 2 + y) / x := by
    have h' := WeierstrassCurve.Affine.slope_of_Y_ne (W := (tateCurve a).toAffine) rfl hne
    rw [h']
    simp only [tateCurve_a₁, tateCurve_a₂, tateCurve_a₄, tateCurve_negY, mul_zero, zero_mul,
      add_zero, one_mul]
    have hden : y - (-y - x) = x := by linear_combination y * h20
    have hnum : 3 * x ^ 2 - y = x ^ 2 + y := by linear_combination (x ^ 2 - y) * h20
    rw [hden, hnum]
  refine ⟨?_, ?_⟩
  · simp only [WeierstrassCurve.Affine.addX, tateCurve_a₁, tateCurve_a₂, hℓ]
    field_simp [hx]
    linear_combination heq + (x ^ 2 * y) * h20
  · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, tateCurve_a₁, tateCurve_a₂,
      tateCurve_a₃, hℓ]
    field_simp [hx]
    linear_combination
      (-x * y - x ^ 2 - 3 * x ^ 3 - x ^ 4 - a) * heq
      + (-x ^ 5 * y - x ^ 6 - x ^ 7 - a * x ^ 2 - 2 * a * x ^ 3 - a * x ^ 4 - a ^ 2) * h20

end CharTwoVerschiebung

section CharThreeVerschiebung

variable {K : Type u} [Field K] [CharP K 3]

/-- **Exact Characteristic-3 $K$-Rational $3$-Torsion on $E_{a^3}$:**
In characteristic $3$, $T = (-a, 0)$ and $-T = (-a, a)$ lie on $E_{a^3}$ and satisfy $T + T = -T$
(hence $3 T = 0$). -/
theorem charThree_threeTorsion_of_cube [DecidableEq K] {a : K} (ha : a ≠ 0) :
    let hΔ : (tateCurve (a ^ 3)).Δ ≠ 0 := by
      rw [tateCurve_Δ]
      have h30 : (3 : K) = 0 := CharP.cast_eq_zero K 3
      have h432 : (432 : K) = 0 := by
        have : (432 : K) = 144 * (3 : K) := by ring
        rw [this, h30, mul_zero]
      rw [h432, zero_mul, add_zero, mul_one, neg_ne_zero]
      exact pow_ne_zero 3 ha
    let hT : (tateCurve (a ^ 3)).toAffine.Nonsingular (-a) 0 :=
      (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp (by
        rw [tateCurve_equation_iff]; ring)
    let T : (tateCurve (a ^ 3)).toAffine.Point := .some (-a) 0 hT
    T + T = -T ∧ T + T + T = 0 := by
  intro hΔ hT T
  have h30 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have hne : (0 : K) ≠ (tateCurve (a ^ 3)).toAffine.negY (-a) 0 := by
    rw [tateCurve_negY]; intro h0; apply ha; linear_combination -h0
  have h2T : T + T = -T := by
    dsimp only [T]
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hne, WeierstrassCurve.Affine.Point.neg_some]
    have hℓ : (tateCurve (a ^ 3)).toAffine.slope (-a) (-a) 0 0 = 0 := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hne]
      simp only [tateCurve_a₁, tateCurve_a₂, tateCurve_a₄, tateCurve_negY, mul_zero, zero_mul,
        add_zero, sub_zero]
      have hnum : (3 : K) * (-a) ^ 2 = 0 := by rw [h30, zero_mul]
      rw [hnum, zero_div]
    congr 1
    · simp only [WeierstrassCurve.Affine.addX, tateCurve_a₁, tateCurve_a₂, hℓ]
      linear_combination a * h30
    · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, tateCurve_a₁, tateCurve_a₂,
        tateCurve_a₃, hℓ]
      linear_combination -a * h30
  refine ⟨h2T, ?_⟩
  rw [h2T, neg_add_cancel]

/-- **Exact Closed-Form Characteristic-3 Verschiebung $V_3 : E_{a^3} \to E_a$:**
For $(X, Y) \in E_{a^3}(K)$ with $X + a \ne 0$, the closed-form rational map
$$V_3(X, Y) = \left(X + a - \frac{a}{X+a} + \frac{a^2}{(X+a)^2},\;\;
  Y + a + \frac{a}{X+a} + \frac{a(a+Y)}{(X+a)^2} + \frac{a^2(a+Y)}{(X+a)^3}\right)$$
lands on $E_a(K)$! -/
theorem verschiebungCharThree_equation {a X Y : K}
    (h : (tateCurve (a ^ 3)).toAffine.Equation X Y) (hD : X + a ≠ 0) :
    (tateCurve a).toAffine.Equation
      (X + a - a / (X + a) + a ^ 2 / (X + a) ^ 2)
      (Y + a + a / (X + a) + a * (a + Y) / (X + a) ^ 2 + a ^ 2 * (a + Y) / (X + a) ^ 3) := by
  have h30 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have heq := (tateCurve_equation_iff (a ^ 3) X Y).mp h
  rw [tateCurve_equation_iff]
  set D := X + a
  have hD' : D ≠ 0 := hD
  have hX : X = D - a := by dsimp only [D]; ring
  have heqD : Y ^ 2 + (D - a) * Y - D ^ 3 = 0 := by
    rw [hX] at heq
    linear_combination heq + (D * a ^ 2 - D ^ 2 * a) * h30
  field_simp [hD']
  linear_combination
    (D ^ 6 + 2 * a * D ^ 4 + a ^ 2 * D ^ 2 + 2 * a ^ 2 * D ^ 3 + 2 * a ^ 3 * D + a ^ 4) * heqD
    + (a * D ^ 6 * Y + 2 * a * D ^ 7 + 2 * a ^ 2 * D ^ 4 * Y + a ^ 3 * D ^ 2 * Y
       + a ^ 3 * D ^ 3 + 2 * a ^ 3 * D ^ 3 * Y + 4 * a ^ 3 * D ^ 4 + 2 * a ^ 4 * D * Y
       + a ^ 5 * Y + 2 * a ^ 5 * D) * h30

end CharThreeVerschiebung

end FrobeniusAndVerschiebung

/-! ## Section 5: Positive Divisibility Reductions and Sharp Barriers -/

section PositiveReductions

/-- **Positive Reduction (Grothendieck Component Pairing Zero Locus $\implies$ Divisibility):**
For $n \ge 1$ and $i, k \in \mathbb{N}$, the annihilators of $i$ and $k$ under the Grothendieck
pairing zero locus $B_n(x, y) \iff n \mid x y$ on $[0, n)$ coincide iff $\gcd(k, n) = \gcd(i, n)$. -/
theorem grothendieck_annihilator_eq_iff {n i k : ℕ} (hn : 0 < n) :
    (∀ j : ℕ, j < n → (n ∣ k * j ↔ n ∣ i * j)) ↔ Nat.gcd k n = Nat.gcd i n := by
  have hdiv : ∀ x j : ℕ, n ∣ x * j ↔ n / Nat.gcd x n ∣ j := by
    intro x j
    set g := Nat.gcd x n
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right x hn
    have hgx : g ∣ x := Nat.gcd_dvd_left x n
    have hgn : g ∣ n := Nat.gcd_dvd_right x n
    have hcop : Nat.Coprime (n / g) (x / g) := (Nat.coprime_div_gcd_div_gcd hg_pos).symm
    have hmul : n ∣ x * j ↔ g * (n / g) ∣ g * ((x / g) * j) := by
      rw [Nat.mul_div_cancel' hgn, ← mul_assoc, Nat.mul_div_cancel' hgx]
    rw [hmul, mul_dvd_mul_iff_left hg_pos.ne', hcop.dvd_mul_left]
  constructor
  · intro hall
    set d₁ := n / Nat.gcd k n
    set d₂ := n / Nat.gcd i n
    have hd₁_dvd : d₁ ∣ n := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right k n)
    have hd₂_dvd : d₂ ∣ n := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right i n)
    have hd₁_pos : 0 < d₁ := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_right k n))
      (Nat.gcd_pos_of_pos_right k hn)
    have hd_eq : d₁ = d₂ := by
      have h12 : d₂ ∣ d₁ := by
        by_cases hlt : d₁ < n
        · have h := (hall d₁ hlt).mp ((hdiv k d₁).mpr dvd_rfl)
          exact (hdiv i d₁).mp h
        · have heq : d₁ = n := le_antisymm (Nat.div_le_self n _) (not_lt.mp hlt)
          rw [heq]; exact hd₂_dvd
      have h21 : d₁ ∣ d₂ := by
        by_cases hlt : d₂ < n
        · have h := (hall d₂ hlt).mpr ((hdiv i d₂).mpr dvd_rfl)
          exact (hdiv k d₂).mp h
        · have heq : d₂ = n := le_antisymm (Nat.div_le_self n _) (not_lt.mp hlt)
          rw [heq]; exact hd₁_dvd
      exact Nat.dvd_antisymm h21 h12
    have hmul1 : Nat.gcd k n * d₁ = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right k n)
    have hmul2 : Nat.gcd i n * d₂ = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right i n)
    rw [← hd_eq] at hmul2
    exact Nat.eq_of_mul_eq_mul_right hd₁_pos (hmul1.trans hmul2.symm)
  · intro hgcd j _
    rw [hdiv k j, hdiv i j, hgcd]

/-- Recovering divisibility $i \mid n$ from the Grothendieck pairing zero locus on $[0, n)$. -/
theorem divisibility_via_grothendieck_annihilator {n i : ℕ} (hi0 : 0 < i) (hin : i < n) :
    i ∣ n ↔ ∀ k : ℕ, 0 < k → k < i → ¬ (∀ j : ℕ, j < n → (n ∣ k * j ↔ n ∣ i * j)) := by
  have hn : 0 < n := hi0.trans hin
  constructor
  · intro hdvd k hk0 hki hall
    have hgcd := (grothendieck_annihilator_eq_iff hn).mp hall
    rw [Nat.gcd_eq_left hdvd] at hgcd
    have hle : i ≤ k := by
      rw [← hgcd]; exact Nat.le_of_dvd hk0 (Nat.gcd_dvd_left k n)
    exact not_lt_of_ge hle hki
  · intro hmin
    by_contra hndvd
    set g := Nat.gcd i n
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_left n hi0
    have hgle : g ≤ i := Nat.le_of_dvd hi0 (Nat.gcd_dvd_left i n)
    have hglt : g < i := lt_of_le_of_ne hgle (fun heq => hndvd (heq ▸ Nat.gcd_dvd_right i n))
    apply hmin g hg0 hglt
    rw [grothendieck_annihilator_eq_iff hn]
    exact Nat.gcd_eq_left (Nat.gcd_dvd_right i n)

/-- **From Divisibility to Squaring and Multiplication on $\mathbb{N}$:**
$\mathrm{lcm}(a, a+1) = a(a+1) = a^2 + a$ recovers squaring and multiplication in $(\mathbb{N}, +, \mid)$. -/
theorem mul_from_divisibility_lcm (a b : ℕ) :
    Nat.lcm a (a + 1) = a ^ 2 + a ∧
    2 * (a * b) + a ^ 2 + b ^ 2 = (a + b) ^ 2 := by
  refine ⟨?_, by ring⟩
  have hcop : Nat.Coprime a (a + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right a)
  rw [hcop.lcm_eq_mul]
  ring

end PositiveReductions

section SharpBarriers

/-- **Barrier Theorem 1 (Uniform Bounded-Period / Bounded-Bend Subgroup Barrier):**
For ANY uniform period bound $P \ge 1$ and bend/transition bound $B$, there exist a prime $q > P$
and modulus $n = q (B + 3)$ such that the cyclic subgroup $H = \{i < n \mid q \mid i\} \subseteq \mathbb{Z}/n\mathbb{Z}$
violates $P$-periodicity at strictly more than $B$ indices $i < n - P$. -/
theorem bounded_periodic_barrier (P B : ℕ) (hP : 0 < P) :
    ∃ (q n : ℕ), q.Prime ∧ P < q ∧ q ∣ n ∧ 0 < n ∧
      B < ((Finset.range (n - P)).filter (fun i => q ∣ i ∧ ¬ q ∣ (i + P))).card := by
  obtain ⟨q, hPq, hq_prime⟩ := Nat.exists_infinite_primes (P + 1)
  have hP_lt_q : P < q := lt_of_lt_of_le (Nat.lt_succ_self P) hPq
  let n := q * (B + 3)
  have hq_dvd_n : q ∣ n := dvd_mul_right q (B + 3)
  have hn_pos : 0 < n := mul_pos hq_prime.pos (by omega)
  refine ⟨q, n, hq_prime, hP_lt_q, hq_dvd_n, hn_pos, ?_⟩
  let S : Finset ℕ := (Finset.range (B + 1)).image (fun k => k * q)
  have hS_card : S.card = B + 1 := by
    rw [Finset.card_image_of_injective _ (fun k₁ k₂ h => Nat.eq_of_mul_eq_mul_right hq_prime.pos h),
      Finset.card_range]
  have hS_sub : S ⊆ (Finset.range (n - P)).filter (fun i => q ∣ i ∧ ¬ q ∣ (i + P)) := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨k, hk, rfl⟩
    have hk_le : k ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, dvd_mul_left q k, ?_⟩
    · have h1 : k * q + P < (B + 1) * q := by
        calc k * q + P < k * q + q := Nat.add_lt_add_left hP_lt_q (k * q)
          _ = (k + 1) * q := by ring
          _ ≤ (B + 1) * q := Nat.mul_le_mul_right q (Nat.add_le_add_right hk_le 1)
      have h2 : (B + 1) * q ≤ n := by
        dsimp only [n]; rw [mul_comm q]; exact Nat.mul_le_mul_right q (by omega)
      omega
    · intro hdvd
      have hqP : q ∣ P := (Nat.dvd_add_right (dvd_mul_left q k)).mp hdvd
      exact not_lt_of_ge (Nat.le_of_dvd hP hqP) hP_lt_q
  calc B < B + 1 := Nat.lt_succ_self B
    _ = S.card := hS_card.symm
    _ ≤ ((Finset.range (n - P)).filter (fun i => q ∣ i ∧ ¬ q ∣ (i + P))).card :=
        Finset.card_le_card hS_sub

/-- Helper: in ANY valued field of characteristic $p$, if $p \nmid m$, then $v(m : K) = 1$. -/
lemma val_natCast_eq_one_of_charP_not_dvd {K : Type u} [Field K] {Γ₀ : Type v}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    (p : ℕ) [Fact p.Prime] [CharP K p] {m : ℕ} (hm : ¬ p ∣ m) :
    v (m : K) = 1 := by
  have hle1 : v (m : K) ≤ 1 := val_natCast_le_one v m
  have hcop : Nat.Coprime m p := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hm).symm
  have hbez := Nat.gcd_eq_gcd_ab m p
  rw [hcop.gcd_eq_one] at hbez
  have hbezK : (1 : K) = (m : K) * (Nat.gcdA m p : K) := by
    have h := congrArg (Int.cast : ℤ → K) hbez
    push_cast at h
    rw [CharP.cast_eq_zero K p, zero_mul, add_zero] at h
    exact h
  have ha_le : v (Nat.gcdA m p : K) ≤ 1 := val_intCast_le_one v (Nat.gcdA m p)
  have hprod : v (m : K) * v (Nat.gcdA m p : K) = 1 := by
    rw [← v.map_mul, ← hbezK, v.map_one]
  refine le_antisymm hle1 ?_
  by_contra hlt
  push Not at hlt
  have hlt1 : v (m : K) * v (Nat.gcdA m p : K) < 1 := by
    calc v (m : K) * v (Nat.gcdA m p : K) ≤ v (m : K) * 1 := mul_le_mul_left_val ha_le
      _ = v (m : K) := mul_one _
      _ < 1 := hlt
  rw [hprod] at hlt1
  exact lt_irrefl 1 hlt1

/-- **Unconditional Torsion-Freeness of $1 + \mathfrak{m}$ in Characteristic $p$ (No Henselian Needed!):**
Over ANY valued field $(K, v)$ of prime characteristic $p$, if $v(u - 1) < 1$ and $u^k = 1$ with
$k \ge 1$, then $u = 1$. -/
theorem principalUnits_torsionFree_charP {K : Type u} [Field K] {Γ₀ : Type v}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    (p : ℕ) [Fact p.Prime] [CharP K p] {u : K} (hu : v (u - 1) < 1) {k : ℕ} (hk : 0 < k)
    (hpow : u ^ k = 1) : u = 1 := by
  induction k using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    by_cases hpk : p ∣ k
    · obtain ⟨k', rfl⟩ := hpk
      have hk' : 0 < k' := by
        rcases Nat.eq_zero_or_pos k' with rfl | hpos
        · simp at hk
        · exact hpos
      have hk'_lt : k' < p * k' := by
        have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
        calc k' = 1 * k' := (one_mul k').symm
          _ < p * k' := Nat.mul_lt_mul_of_pos_right hp1 hk'
      have hroot : u ^ k' = 1 := by
        apply frobenius_inj K p
        simpa only [frobenius_def, map_one, ← pow_mul, mul_comm k' p] using hpow
      exact ih k' hk'_lt hu hk' hroot
    · set δ := u - 1
      have hδ : v δ < 1 := hu
      by_contra hne
      have hδ_ne : δ ≠ 0 := sub_ne_zero.mpr hne
      have hgeom : (u - 1) * (∑ j ∈ Finset.range k, u ^ j) = 0 := by
        rw [mul_comm, geom_sum_mul, hpow, sub_self]
      have hsum0 : ∑ j ∈ Finset.range k, u ^ j = 0 := (mul_eq_zero.mp hgeom).resolve_left hδ_ne
      have hterm_lt : ∀ j : ℕ, v (u ^ j - 1) < 1 := by
        intro j
        induction j with
        | zero => simp
        | succ m ihm =>
          have hsplit : u ^ (m + 1) - 1 = u ^ m * δ + (u ^ m - 1) := by dsimp only [δ]; ring
          have hu_val : v u = 1 := by
            simpa using val_eq_of_val_sub_lt v (x := u) (y := 1) (by simpa using hu)
          rw [hsplit]
          refine (v.map_add _ _).trans_lt (max_lt ?_ ihm)
          rw [v.map_mul, map_pow, hu_val, one_pow, one_mul]
          exact hδ
      have hrest_lt : v (∑ j ∈ Finset.range k, (u ^ j - 1)) < 1 := by
        have hsum_le : ∀ s : Finset ℕ, v (∑ j ∈ s, (u ^ j - 1)) < 1 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s' has ihs =>
            rw [Finset.sum_insert has]
            exact (v.map_add _ _).trans_lt (max_lt (hterm_lt a) ihs)
        exact hsum_le (Finset.range k)
      have hsplit_sum : ∑ j ∈ Finset.range k, u ^ j =
          (k : K) + ∑ j ∈ Finset.range k, (u ^ j - 1) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        ring
      have hk_val : v (k : K) = 1 := val_natCast_eq_one_of_charP_not_dvd v p hpk
      have hv_sum : v (∑ j ∈ Finset.range k, u ^ j) = 1 := by
        rw [hsplit_sum, v.map_add_of_distinct_val (by rw [hk_val]; exact hrest_lt.ne'),
          max_eq_left (by rw [hk_val]; exact hrest_lt.le), hk_val]
      rw [hsum0, v.map_zero] at hv_sum
      exact zero_ne_one hv_sum

/-- **Barrier Theorem 2 (All-$N$ Characteristic-$p$ Kummer Spoof, Including $p \mid N$):**
Over ANY valued field $(K, v)$ of prime characteristic $p$, fix any $q \in K$ with $0 < v(q) < 1$,
any height $n \ge 1$, any torsion level $N \ge 1$ (**INCLUDING $p \mid N$!**), and any nontrivial
principal unit $w \in (1 + \mathfrak{m}) \setminus \{1\}$.
Set $s = q^n$ and $s' = s \cdot w^N$. Then $v(s') = v(s)$, $s'/s = w^N \in (K^\times)^N$,
$v(s'/s - 1) \le v(w - 1)$, yet $(s')^e / q^d$ is NEVER a root of unity for any $d, e \in \mathbb{Z}$
with $e \ne 0$ (so $E_{s'}$ is NOT $K$-isogenous to $E_q$). -/
theorem charP_kummer_spoof {K : Type u} [Field K] {Γ₀ : Type v}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    (p : ℕ) [Fact p.Prime] [CharP K p]
    {q w : K} (hq0 : q ≠ 0) (hq1 : v q < 1)
    (hw1 : v (w - 1) < 1) (hwne : w ≠ 1)
    {n N : ℕ} (hN : 0 < N) :
    let s := q ^ n
    let s' := s * w ^ N
    v s' = v s ∧
    s' / s = w ^ N ∧
    v (s' / s - 1) ≤ v (w - 1) ∧
    ∀ (d e : ℤ) (r : ℕ), e ≠ 0 → 0 < r → (s' ^ e / q ^ d) ^ r ≠ 1 := by
  intro s s'
  have hw_val : v w = 1 := by
    simpa using val_eq_of_val_sub_lt v (x := w) (y := 1) (by simpa using hw1)
  have hs0 : s ≠ 0 := pow_ne_zero n hq0
  have hvs : v s' = v s := by
    dsimp only [s']; rw [v.map_mul, map_pow v w N, hw_val, one_pow, mul_one]
  have hdiv : s' / s = w ^ N := by
    dsimp only [s']; rw [mul_div_cancel_left₀ _ hs0]
  have hprec : v (s' / s - 1) ≤ v (w - 1) := by
    rw [hdiv]
    have hfac : w ^ N - 1 = (w - 1) * ∑ j ∈ Finset.range N, w ^ j := by
      rw [mul_comm, geom_sum_mul]
    rw [hfac, v.map_mul]
    have hsum_le : v (∑ j ∈ Finset.range N, w ^ j) ≤ 1 := by
      have h : ∀ t : Finset ℕ, v (∑ j ∈ t, w ^ j) ≤ 1 := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | @insert a t' hat iht =>
          rw [Finset.sum_insert hat]
          exact (v.map_add _ _).trans (max_le (by rw [map_pow, hw_val, one_pow]) iht)
      exact h (Finset.range N)
    simpa [mul_one] using mul_le_mul_left_val (x := v (w - 1)) hsum_le
  refine ⟨hvs, hdiv, hprec, ?_⟩
  intro d e r he hr hroot
  have hval_one : v (s' ^ e / q ^ d) = 1 := by
    have hpow1 : v (s' ^ e / q ^ d) ^ r = 1 := by rw [← map_pow, hroot, v.map_one]
    rcases lt_trichotomy (v (s' ^ e / q ^ d)) 1 with hlt | heq1 | hgt
    · exact absurd hpow1 (ne_of_lt (pow_lt_one₀ zero_le hlt hr.ne'))
    · exact heq1
    · exact absurd hpow1 (ne_of_gt (one_lt_pow₀ hgt hr.ne'))
  have hs'_val : v s' = v q ^ n := by rw [hvs]; exact map_pow v q n
  have hval_q : v q ^ ((n : ℤ) * e - d) = 1 := by
    have h1 : v (s' ^ e / q ^ d) = v q ^ ((n : ℤ) * e - d) := by
      rw [map_div₀, map_zpow₀, map_zpow₀, hs'_val, ← zpow_natCast, ← zpow_mul,
        ← zpow_sub₀ (v.ne_zero_iff.mpr hq0)]
    rw [← h1, hval_one]
  have hne_d : (n : ℤ) * e = d := by
    by_contra hdiff
    have hne0 : (n : ℤ) * e - d ≠ 0 := sub_ne_zero.mpr hdiff
    rcases lt_or_gt_of_ne hne0 with hneg | hpos
    · set m : ℕ := (-((n : ℤ) * e - d)).toNat
      have hm_pos : 0 < m := by omega
      have hcast : ((n : ℤ) * e - d) = -(m : ℤ) := by omega
      rw [hcast, zpow_neg, zpow_natCast, inv_eq_one] at hval_q
      exact absurd hval_q (ne_of_lt (pow_lt_one₀ zero_le hq1 hm_pos.ne'))
    · set m : ℕ := ((n : ℤ) * e - d).toNat
      have hm_pos : 0 < m := by omega
      have hcast : ((n : ℤ) * e - d) = (m : ℤ) := by omega
      rw [hcast, zpow_natCast] at hval_q
      exact absurd hval_q (ne_of_lt (pow_lt_one₀ zero_le hq1 hm_pos.ne'))
  have hratio : s' ^ e / q ^ d = w ^ ((N : ℤ) * e) := by
    rw [← hne_d]
    dsimp only [s', s]
    rw [mul_zpow, ← zpow_natCast q n, ← zpow_mul, mul_div_cancel_left₀ _ (zpow_ne_zero _ hq0),
      ← zpow_natCast w N, ← zpow_mul]
  rw [hratio, ← zpow_natCast _ r, ← zpow_mul] at hroot
  set M : ℕ := ((N : ℤ) * e * (r : ℤ)).natAbs
  have hM_pos : 0 < M := Int.natAbs_pos.mpr (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne') he)
    (Nat.cast_ne_zero.mpr hr.ne'))
  have hwM : w ^ M = 1 := by
    rcases Int.natAbs_eq ((N : ℤ) * e * (r : ℤ)) with hpos | hneg
    · rw [hpos, zpow_natCast] at hroot; exact hroot
    · rw [hneg, zpow_neg, zpow_natCast, inv_eq_one] at hroot; exact hroot
  exact hwne (principalUnits_torsionFree_charP v p hw1 hM_pos hwM)

/-- **Barrier Theorem 3 (Bounded-Period Character Obstruction on $\Phi_a \cong \mathbb{Z}/n\mathbb{Z}$):**
Any group homomorphism $\chi : \mathbb{Z}/n\mathbb{Z} \to+ A$ whose image has exponent dividing
$B$ (e.g., induced by pairing with torsors of bounded period $\le B$) vanishes identically whenever
$\gcd(n, B) = 1$ (in particular for every prime $n > B$). -/
theorem bounded_period_character_vanishes {A : Type u} [AddCommGroup A]
    {n B : ℕ} (hcop : Nat.Coprime n B) (χ : ZMod n →+ A)
    (hB : ∀ x : ZMod n, B • χ x = 0) :
    ∀ x : ZMod n, χ x = 0 := by
  intro x
  have hn : n • χ x = 0 := by
    rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
  have hbez := Nat.gcd_eq_gcd_ab n B
  rw [hcop.gcd_eq_one] at hbez
  have hbez' : (1 : ℤ) = (n : ℤ) * Nat.gcdA n B + (B : ℤ) * Nat.gcdB n B := by
    simpa using hbez
  have h1 : (1 : ℤ) • χ x = ((n : ℤ) * Nat.gcdA n B + (B : ℤ) * Nat.gcdB n B) • χ x := by
    rw [← hbez']
  rw [one_zsmul, add_zsmul, mul_comm (n : ℤ), mul_zsmul, natCast_zsmul, hn, zsmul_zero, zero_add,
    mul_comm (B : ℤ), mul_zsmul, natCast_zsmul, hB x, zsmul_zero] at h1
  exact h1

end SharpBarriers

end MVLean.Research.LaurentDecidability.TateDiv
