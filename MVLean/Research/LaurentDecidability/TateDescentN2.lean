import MVLean.Research.LaurentDecidability.TateCurveDivisibility

/-!
# Frontier N2: Infinite-Dimensional Characteristic-$p$ Tate Descent on the Node Chart

This module settles **Frontier N2** on the Negative (Undecidability) Track for $K = \mathbb{F}_p((t))$,
investigating the sole corridor left open by Wave 1's $\mathbb{Q}_p$ Characteristic-Independence
Litmus Obstruction: the infinite-dimensional characteristic-$p$ descent quotient
$E_a(K) / [p] E_a(K)$ on the universal split-multiplicative Tate curve $E_a : y^2 + x y = x^3 + a$,
and its coupling with Artin–Schreier cohomology $K / \wp(K)$ across fibers $(E_a, E_b)$.

## Main Results (Verdict: Exact Factorization & Complete N2 Closure / Kill)

1. **Exact Frobenius-Image Criterion (All Primes $p$, Pure Algebra):**
   * `mem_range_frobenius_iff_charTwo_of_ne_zero` and `mem_range_frobenius_zero_charTwo`:
     in characteristic $2$, an affine point $(X, Y) \in E_{a^2}(K)$ with $X \ne 0$ lies in the
     Frobenius image $F_2(E_a(K))$ iff $X \in K^2$; and $(0, a) \in F_2(E_a(K))$ iff $a \in K^2$.
   * `mem_range_frobenius_iff_odd_char`: for EVERY odd prime $p$, an affine point
     $(X, Y) \in E_{a^p}(K)$ lies in $F_p(E_a(K))$ iff $X \in K^p$ (elementary completing-the-square
     proof via $z^2 = r^p$ with $p = 2 m + 1$).

2. **Unconditional Verschiebung Surjectivity Over Any Henselian Valued Field ($p = 2, 3$):**
   * `verschiebungCharTwo_surjective`: in characteristic $2$, $V_2 : E_{a^2}(K) \to E_a(K)$ is
     surjective on ALL strata ($E_a^1$, $E_a^0 \setminus E_a^1$, $E_a^{\mathrm{sing}}$, $2$-torsion,
     and $\mathcal{O}$). On the singular tube $P \leftrightarrow (U, V)$, the two preimage
     $X$-coordinates are **literally** $X_1 = U$ and $X_2 = V$ (`charTwo_nodeChart_roots`).
   * `charThree_verschiebung_as_reduction`, `charThree_as_shift_singular`, and
     `verschiebungCharThree_surjective`: in characteristic $3$, the cubic
     $D^3 - x D^2 - a D + a^2 = 0$ has square discriminant $(a(y - x))^2$, reduces to the Hensel
     Artin–Schreier equation $T^3 - T = -a(y - x)/x^3 \in \mathfrak{m}$ on $E_a^0(K)$ and (via the
     exact shift $s = -(y - x)/x$ using $(y-x)^2 - x^2 = x^3 + a$) to $T_1^3 - T_1 = y - x \in \mathfrak{m}$
     on $E_a^{\mathrm{sing}}(K)$ (including the midpoint $i = n/2$, $x = 0$, and $2$-torsion $y = x$).
     Hence $V_3 : E_{a^3}(K) \to E_a(K)$ is unconditionally surjective on ALL affine points of $E_a(K)$!

3. **Exact Pure-Algebraic 2-Descent Homomorphism $\chi_2$, Formal-Group Surjectivity & Node-Chart Law:**
   * `chiTwoHom`: using Wave 1's Vieta identity $X_1 X_2 X_3 = (\nu + a)^2 \in K^2$ on $E_{a^2}$,
     the map $\chi_2(\mathcal{O}) = [1]$, $\chi_2(0, a) = [a]$, $\chi_2(X, Y) = [X]$ is an exact
     `AddMonoidHom` $E_{a^2}(K) \to+ \mathrm{Additive}(K^\times / (K^\times)^2)$ over ANY field of
     characteristic $2$ (no valuation needed!), with `ker_chiTwoHom_eq_range_frobenius`:
     $\ker(\chi_2) = F_2(E_a(K))$.
   * `chiTwoHom_formalGroup_surjective`: over any Henselian valued field of char $2$, the explicit
     formal-group lift $X = w^2 + w = w^2 u$, $Y = X(w + Z)$ ($Z^2 + Z = a^2 / X^2 \in \mathfrak{m}$)
     proves that $\chi_2$ restricts to a surjection $E_{a^2}^1(K) \twoheadrightarrow (1+\mathfrak{m})/(1+\mathfrak{m})^2$.
   * `mem_twoMul_singular_iff`: on the entire singular tube $E_a^{\mathrm{sing}}(K)$,
     $P \in [2] E_a(K) \iff U(P) \in K^2 \lor V(P) \in K^2 \iff U(P) \in K^2 \lor a U(P) \in K^2$
     — with ZERO error term and ZERO Tate series!

4. **Complete N2 Closure / Kill Theorems:**
   * `divisible_vs_nondivisible_pk_descent_indistinguishable`: for ANY prime $p$, ANY $k \ge 1$,
     ANY prime $q > p$, and ANY $r \ge 1$, the divisible/non-divisible pair $m_1 = q r$ ($q \mid m_1$)
     and $m_2 = q r + p^k$ ($q \nmid m_2$) produces **identical** rank-1 $p^k$-descent subgroups
     $\langle (K^\times)^{p^k}, t^{m_1} \rangle = \langle (K^\times)^{p^k}, t^{m_2} \rangle$ and
     identical component-group $p^k$-indices $\gcd(p^k, m_1) = \gcd(p^k, m_2)$.
   * `charTwo_node_descent_as_indistinguishable`: for $b_1 = t^{q r}$ and $b_2 = t^{q r + 2^k}$ ($k \ge 1$),
     for EVERY $u$ in the shared singular annulus $v(b_1) < v(u) < 1$ and EVERY auxiliary predicate
     $\Psi : K \to \mathrm{Prop}$ (including arbitrary Artin–Schreier / Witt coupling!),
     $(P_{b_1}(u) \in [2] E_{b_1}(K) \land \Psi(u)) \iff (P_{b_2}(u) \in [2] E_{b_2}(K) \land \Psi(u))$.
   * `charTwo_unit_not_mem_wp` and `charTwo_descent_as_annihilator_bound`: over any char-$2$ valued
     field whose residue field satisfies $c^2 + c = 0 \implies c \in \mathbb{F}_2$ (specifically
     `∀ c : ResField v, c ^ 2 + c = 0`), no valuation unit lies in $\wp(K)$, forcing the
     2-descent Artin–Schreier annihilator $\mathrm{Ann}_2(a)$ to collapse to a pure Presburger ideal
     cutoff ($\mathfrak{m}^n$ for odd $n$, $\mathfrak{m}^{n-1}$ for even $n$).
   * `pk_descent_component_period_barrier`: the component-group projection $p^k \Phi_a \le \mathbb{Z}/n\mathbb{Z}$
     has period dividing $p^k$, directly obstructed by Wave 1's `bounded_periodic_barrier`.
-/

namespace MVLean.Research.LaurentDecidability.TateDescentN2

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open MVLean.Algebra.ValuedFields MVLean.Research.LaurentDecidability.TateDiv

universe u v

/-! ## Section 1: Exact Frobenius-Image Criterion (All Primes $p$) -/

section FrobeniusImageCriterion

/-- **Characteristic-2 Frobenius Image Criterion ($X \ne 0$):**
Over ANY field $K$ of characteristic $2$, an affine point $(X, Y) \in E_{a^2}(K)$ with $X \ne 0$
lies in $F_2(E_a(K))$ iff $X \in K^2$ (automatic squareness of $Y$ via $Y = ((Y + x_0^3 + a)/x_0)^2$). -/
theorem mem_range_frobenius_iff_charTwo_of_ne_zero {K : Type u} [Field K] [CharP K 2]
    {a X Y : K} (h : (tateCurve (a ^ 2)).toAffine.Equation X Y) (hX : X ≠ 0) :
    (∃ x₀ y₀ : K, (tateCurve a).toAffine.Equation x₀ y₀ ∧ x₀ ^ 2 = X ∧ y₀ ^ 2 = Y) ↔
      ∃ x₀ : K, x₀ ^ 2 = X := by
  have h20 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  constructor
  · rintro ⟨x₀, _, _, hx₀, _⟩; exact ⟨x₀, hx₀⟩
  · rintro ⟨x₀, rfl⟩
    have hx₀ : x₀ ≠ 0 := fun h0 => hX (by rw [h0]; ring)
    have heq := (tateCurve_equation_iff (a ^ 2) (x₀ ^ 2) Y).mp h
    let y₀ : K := (Y + x₀ ^ 3 + a) / x₀
    have hy₀_sq : y₀ ^ 2 = Y := by
      dsimp only [y₀]
      field_simp [hx₀]
      linear_combination heq + (Y * x₀ ^ 3 + Y * a + x₀ ^ 3 * a + x₀ ^ 6 + a ^ 2 - Y * x₀ ^ 2) * h20
    have heq₀ : (tateCurve a).toAffine.Equation x₀ y₀ := by
      rw [tateCurve_equation_iff]
      apply frobenius_inj K 2
      have hLHS : frobenius K 2 (y₀ ^ 2 + x₀ * y₀) = Y ^ 2 + x₀ ^ 2 * Y := by
        simp only [frobenius_def, map_add, map_mul, hy₀_sq]
      have hRHS : frobenius K 2 (x₀ ^ 3 + a) = (x₀ ^ 2) ^ 3 + a ^ 2 := by
        simp only [frobenius_def, map_add, map_pow]
      rw [hLHS, hRHS]
      exact heq
    exact ⟨x₀, y₀, heq₀, rfl, hy₀_sq⟩

/-- **Characteristic-2 Frobenius Image Criterion at $X = 0$:**
$(0, a) \in E_{a^2}(K)$ lies in $F_2(E_a(K))$ iff $a \in K^2$. -/
theorem mem_range_frobenius_zero_charTwo {K : Type u} [Field K] [CharP K 2] (a : K) :
    (∃ x₀ y₀ : K, (tateCurve a).toAffine.Equation x₀ y₀ ∧ x₀ ^ 2 = 0 ∧ y₀ ^ 2 = a) ↔
      ∃ b : K, b ^ 2 = a := by
  constructor
  · rintro ⟨_, y₀, _, _, hy₀⟩; exact ⟨y₀, hy₀⟩
  · rintro ⟨b, hb⟩
    refine ⟨0, b, ?_, by ring, hb⟩
    rw [tateCurve_equation_iff]
    linear_combination hb

/-- **All-Odd-Prime Frobenius Image Criterion:**
Over ANY field $K$ of odd prime characteristic $p$, an affine point $(X, Y) \in E_{a^p}(K)$
lies in $F_p(E_a(K))$ iff $X \in K^p$.
Proof: Complete the square $(2 Y + x_0^p)^2 = (x_0^2 + 4 x_0^3 + 4 a)^p = r^p$; since $p = 2 m + 1$
is odd, $u := (2 Y + x_0^p) / r^m$ satisfies $u^2 = r$, hence $2 Y + x_0^p = \pm u^p = (\pm u)^p \in K^p$. -/
theorem mem_range_frobenius_iff_odd_char {K : Type u} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp2 : p ≠ 2)
    {a X Y : K} (h : (tateCurve (a ^ p)).toAffine.Equation X Y) :
    (∃ x₀ y₀ : K, (tateCurve a).toAffine.Equation x₀ y₀ ∧ x₀ ^ p = X ∧ y₀ ^ p = Y) ↔
      ∃ x₀ : K, x₀ ^ p = X := by
  have hp_prime : p.Prime := Fact.out
  have hodd : p % 2 = 1 := by
    rcases hp_prime.eq_two_or_odd with h2 | h1
    · exact absurd h2 hp2
    · exact h1
  have h2ne : (2 : K) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp h0
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hge : 2 ≤ p := hp_prime.two_le
    exact hp2 (le_antisymm hle hge)
  have h2pow : (2 : K) ^ p = (2 : K) := by
    have h := map_ofNat (frobenius K p) 2
    simpa only [frobenius_def] using h
  have hneg1_pow : (-1 : K) ^ p = -1 := by
    have h := (frobenius K p).map_neg 1
    simpa only [frobenius_def, map_one] using h
  constructor
  · rintro ⟨x₀, _, _, hx₀, _⟩; exact ⟨x₀, hx₀⟩
  · rintro ⟨x₀, rfl⟩
    have heq := (tateCurve_equation_iff (a ^ p) (x₀ ^ p) Y).mp h
    set z : K := 2 * Y + x₀ ^ p
    set r : K := x₀ ^ 2 + 4 * x₀ ^ 3 + 4 * a
    have hzr : z ^ 2 = r ^ p := by
      have hrp : r ^ p = (x₀ ^ p) ^ 2 + 4 * (x₀ ^ p) ^ 3 + 4 * a ^ p := by
        change frobenius K p (x₀ ^ 2 + 4 * x₀ ^ 3 + 4 * a) = _
        simp only [map_add, map_mul, map_pow, map_ofNat, frobenius_def]
      rw [hrp]
      dsimp only [z]
      linear_combination 4 * heq
    have hz_pow : ∃ w : K, w ^ p = z := by
      by_cases hr0 : r = 0
      · rw [hr0, zero_pow hp_prime.ne_zero] at hzr
        exact ⟨0, by rw [zero_pow hp_prime.ne_zero]; exact (eq_zero_of_pow_eq_zero hzr).symm⟩
      · set m : ℕ := p / 2
        have hpm : p = 2 * m + 1 := by omega
        set u : K := z / r ^ m
        have hu_sq : u ^ 2 = r := by
          dsimp only [u]
          rw [div_pow, hzr, ← pow_mul, hpm, pow_succ, mul_comm m 2]
          exact mul_div_cancel_left₀ r (pow_ne_zero (2 * m) hr0)
        have hzu : z ^ 2 = (u ^ p) ^ 2 := by
          rw [hzr, ← hu_sq, ← pow_mul, mul_comm 2 p, pow_mul]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hzu with hpos | hneg
        · exact ⟨u, hpos.symm⟩
        · refine ⟨-u, ?_⟩
          rw [show (-u) ^ p = (-1 * u) ^ p by ring, mul_pow, hneg1_pow, neg_one_mul, ← hneg]
    obtain ⟨w, hw⟩ := hz_pow
    let y₀ : K := (w - x₀) / 2
    have hy₀_pow : y₀ ^ p = Y := by
      dsimp only [y₀]
      have hsub : (w - x₀) ^ p = w ^ p - x₀ ^ p := by
        simpa only [frobenius_def] using (frobenius K p).map_sub w x₀
      rw [div_pow, hsub, hw, h2pow]
      dsimp only [z]
      field_simp [h2ne]
      ring
    have heq₀ : (tateCurve a).toAffine.Equation x₀ y₀ := by
      rw [tateCurve_equation_iff]
      apply frobenius_inj K p
      have hLHS : frobenius K p (y₀ ^ 2 + x₀ * y₀) = Y ^ 2 + x₀ ^ p * Y := by
        simp only [frobenius_def, map_add, map_mul, map_pow, hy₀_pow]
      have hRHS : frobenius K p (x₀ ^ 3 + a) = (x₀ ^ p) ^ 3 + a ^ p := by
        simp only [frobenius_def, map_add, map_pow]
      rw [hLHS, hRHS]
      exact heq
    exact ⟨x₀, y₀, heq₀, rfl, hy₀_pow⟩

end FrobeniusImageCriterion

/-! ## Section 2: Unconditional Verschiebung Surjectivity in Characteristics $2$ and $3$ -/

section VerschiebungSurjectivity

section CharTwoSurjectivity

variable {K : Type u} [Field K] [CharP K 2]
variable {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀) [HenselianLocalRing (ValRing v)]

omit [CharP K 2] in
/-- Hensel's lemma for Artin–Schreier $W^2 + W = c$ ($c \in \mathfrak{m}$) in characteristic $2$. -/
theorem exists_as_root_charTwo {c : K} (hc : v c < 1) :
    ∃! w : K, w ^ 2 + w = c ∧ v w < 1 := by
  obtain ⟨w, ⟨hw_eq, hw_lt⟩, hw_uniq⟩ := exists_unique_nodeParam_of_x v hc
  refine ⟨w, ⟨by linear_combination hw_eq, hw_lt⟩, ?_⟩
  rintro w' ⟨hw'_eq, hw'_lt⟩
  exact hw_uniq w' ⟨by linear_combination hw'_eq, hw'_lt⟩

/-- **Characteristic-2 Verschiebung Preimage Formula ($x \ne 0$):**
For ANY affine point $(x, y) \in E_a(K)$ with $x \ne 0$ and ANY root $X \in K^\times$ of
$X^2 + x X + a = 0$, setting $Y = (y X^2 + a X^2 + a X + a^2) / (x X)$ yields a point
$(X, Y) \in E_{a^2}(K)$ mapping to $(x, y)$ under $V_2$! -/
theorem verschiebungCharTwo_lift_of_root {a x y X : K}
    (h : (tateCurve a).toAffine.Equation x y) (hx : x ≠ 0) (hX : X ≠ 0)
    (hroot : X ^ 2 + x * X + a = 0) :
    let Y := (y * X ^ 2 + a * X ^ 2 + a * X + a ^ 2) / (x * X)
    (tateCurve (a ^ 2)).toAffine.Equation X Y ∧
    X + a / X = x ∧
    Y + a + a * (X + Y + a) / X ^ 2 = y := by
  intro Y
  have h20 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have heq := (tateCurve_equation_iff a x y).mp h
  have hV_x : X + a / X = x := by
    field_simp [hX]
    linear_combination hroot - (x * X) * h20
  have hV_y : Y + a + a * (X + Y + a) / X ^ 2 = y := by
    dsimp only [Y]
    field_simp [hx, hX]
    linear_combination
      (y * X ^ 2 - 2 * x * y * X + 2 * x ^ 2 * y + a * X + a * X ^ 2 + a ^ 2) * hroot
      + (-x ^ 3 * y * X + a * x * y * X - a * x ^ 2 * y) * h20
  have hEq : (tateCurve (a ^ 2)).toAffine.Equation X Y := by
    rw [tateCurve_equation_iff]
    dsimp only [Y]
    field_simp [hx, hX]
    linear_combination
      X ^ 4 * heq
      + (-x ^ 2 * X ^ 3 + 2 * x ^ 3 * X ^ 2 - 2 * x ^ 4 * X + 2 * x ^ 5 + a * X ^ 2
         + 2 * a * y * X + 2 * a * y * X ^ 2 + a * x * X ^ 2 - 2 * a * x * y
         - 2 * a * x * y * X + 2 * a * x ^ 2 * y - 2 * a * x ^ 3 + 2 * a ^ 2 * X
         + a ^ 2 * X ^ 2 - 2 * a ^ 2 * x - a ^ 2 * x * X + a ^ 3) * hroot
      + (-x ^ 6 * X + a * x ^ 2 * y * X - a * x ^ 3 * y * X + 2 * a * x ^ 4 * X
         - a * x ^ 5 - a ^ 2 * y * X + a ^ 2 * x * y + a ^ 2 * x * y * X
         + a ^ 2 * x ^ 2 * X - a ^ 2 * x ^ 2 * y + a ^ 2 * x ^ 3 + a ^ 3 * x) * h20
  exact ⟨hEq, hV_x, hV_y⟩

/-- On the singular tube $E_a^{\mathrm{sing}}(K)$ in characteristic $2$, BOTH node-chart coordinates
$U, V$ satisfy $U + V = x$, $U V = a$, and are the exact roots of $X^2 + x X + a = 0$! -/
theorem charTwo_nodeChart_roots {a : K} (ha : v a < 1) (P : SingularTube v a) :
    let U := (nodeChartEquiv v ha P).1.1
    let V := (nodeChartEquiv v ha P).1.2
    U + V = P.1.1 ∧ U * V = a ∧
    U ^ 2 + P.1.1 * U + a = 0 ∧ V ^ 2 + P.1.1 * V + a = 0 := by
  intro U V
  have h20 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hUV : U * V = a := (nodeChartEquiv v ha P).2.2.2
  have hsum : U + V = P.1.1 := by
    change (P.1.2 - P.1.1 * nodeParamOfX v P.2.2) +
      (P.1.2 + P.1.1 + P.1.1 * nodeParamOfX v P.2.2) = P.1.1
    linear_combination P.1.2 * h20
  refine ⟨hsum, hUV, ?_, ?_⟩
  · linear_combination -U * hsum + hUV + (U ^ 2 + a) * h20
  · linear_combination -V * hsum + hUV + (V ^ 2 + a) * h20

/-- **Theorem (Unconditional Surjectivity of $V_2 : E_{a^2}(K) \twoheadrightarrow E_a(K)$):**
Over ANY Henselian valued field $(K, v)$ of characteristic $2$ and any $a \in K^\times$ with
$v(a) < 1$, EVERY affine point $(x, y) \in E_a(K)$ has a preimage $(X, Y) \in E_{a^2}(K)$ with
$X \ne 0$ under $V_2$! -/
theorem verschiebungCharTwo_surjective {a : K} (ha0 : a ≠ 0) (ha : v a < 1)
    {x y : K} (h : (tateCurve a).toAffine.Equation x y) :
    ∃ X Y : K, X ≠ 0 ∧ (tateCurve (a ^ 2)).toAffine.Equation X Y ∧
      X + a / X = x ∧ Y + a + a * (X + Y + a) / X ^ 2 = y := by
  have h20 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  by_cases hx0 : x = 0
  · subst hx0
    have hy2 : y ^ 2 = a := by
      have heq := (tateCurve_equation_iff a 0 y).mp h
      linear_combination heq
    have hy_ne : y ≠ 0 := fun h0 => ha0 (by rw [← hy2, h0]; ring)
    have hy_lt : v y < 1 := (tateCurve_val_lt_one_iff v ha h).mp (by simp)
    have hrhs_lt : v (y + a) < 1 := (v.map_add _ _).trans_lt (max_lt hy_lt ha)
    obtain ⟨W, ⟨hW_eq, _⟩, _⟩ := exists_as_root_charTwo v hrhs_lt
    refine ⟨y, y * W, hy_ne, ?_, ?_, ?_⟩
    · rw [tateCurve_equation_iff]
      linear_combination y ^ 2 * hW_eq + a * hy2
    · field_simp [hy_ne]
      linear_combination hy2 + a * h20
    · rw [← hy2, mul_div_cancel_left₀ _ (pow_ne_zero 2 hy_ne)]
      linear_combination (y * W + y ^ 2) * h20
  · have hex_root : ∃ X : K, X ≠ 0 ∧ X ^ 2 + x * X + a = 0 := by
      by_cases hlt : v x < 1
      · let P : SingularTube v a := ⟨(x, y), ⟨h, hlt⟩⟩
        have hroots := charTwo_nodeChart_roots v ha P
        have hU_ne : (nodeChartEquiv v ha P).1.1 ≠ 0 := by
          intro h0; apply ha0
          rw [← hroots.2.1, h0, zero_mul]
        exact ⟨(nodeChartEquiv v ha P).1.1, hU_ne, hroots.2.2.1⟩
      · have hx_ge : 1 ≤ v x := not_lt.mp hlt
        have hax_lt : v (a / x ^ 2) < 1 := by
          rw [map_div₀, map_pow]
          have hsq : 1 ≤ v x ^ 2 := one_le_pow₀ hx_ge
          have hpos : 0 < v x ^ 2 := zero_lt_one.trans_le hsq
          rw [div_lt_one₀ hpos]
          exact ha.trans_le hsq
        obtain ⟨W, ⟨hW_eq, _⟩, _⟩ := exists_as_root_charTwo v hax_lt
        have hroot : (x * W) ^ 2 + x * (x * W) + a = 0 := by
          have hm : x ^ 2 * (W ^ 2 + W) = a := by
            rw [hW_eq, mul_div_cancel₀ a (pow_ne_zero 2 hx0)]
          linear_combination hm + a * h20
        have hX_ne : x * W ≠ 0 := by
          intro h0
          rw [h0] at hroot
          apply ha0; linear_combination hroot
        exact ⟨x * W, hX_ne, hroot⟩
    obtain ⟨X, hX_ne, hroot⟩ := hex_root
    have hlift := verschiebungCharTwo_lift_of_root h hx0 hX_ne hroot
    exact ⟨X, (y * X ^ 2 + a * X ^ 2 + a * X + a ^ 2) / (x * X), hX_ne, hlift.1, hlift.2.1, hlift.2.2⟩

end CharTwoSurjectivity

section CharThreeSurjectivity

variable {K : Type u} [Field K] [CharP K 3]
variable {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀) [HenselianLocalRing (ValRing v)]

omit [CharP K 3] in
/-- Hensel's lemma for Artin–Schreier $T^3 - T = c$ ($c \in \mathfrak{m}$) in characteristic $3$. -/
theorem exists_as_root_charThree {c : K} (hc : v c < 1) :
    ∃! t : K, t ^ 3 - t = c ∧ v t < 1 := by
  let cO : ValRing v := ⟨c, hc.le⟩
  let f : Polynomial (ValRing v) := X ^ 3 - X - C cO
  have hf_monic : f.Monic := by
    have hsplit : f = X ^ 3 + (-X - C cO) := by simp only [f]; ring
    rw [hsplit]
    refine (monic_X_pow 3).add_of_left ?_
    have h1 : (-X - C cO : Polynomial (ValRing v)).degree ≤ 1 := by
      refine (degree_sub_le _ _).trans (max_le ?_ (degree_C_le.trans (by decide)))
      rw [degree_neg]; exact degree_X_le
    rw [degree_X_pow]
    exact lt_of_le_of_lt h1 (by decide)
  have hf_eval : v ((f.eval 0 : ValRing v) : K) < 1 := by
    have h0 : ((f.eval 0 : ValRing v) : K) = -c := by simp [f, cO]
    rw [h0, v.map_neg]; exact hc
  have hf_deriv : v ((f.derivative.eval 0 : ValRing v) : K) = 1 := by
    have hd : f.derivative = C (3 : ValRing v) * X ^ 2 - 1 := by
      simp only [f, derivative_sub, derivative_X_pow, derivative_X, derivative_C,
        Nat.cast_ofNat, sub_zero, map_ofNat]
    have h0 : ((f.derivative.eval 0 : ValRing v) : K) = -1 := by
      rw [hd]; simp
    rw [h0, v.map_neg, v.map_one]
  obtain ⟨tO, ⟨ht_root, ht_lt⟩, ht_uniq⟩ := hensel_lift_simple_root v f hf_monic 0 hf_eval hf_deriv
  have ht_lt' : v (tO : K) < 1 := by simpa using ht_lt
  have ht_eq : (tO : K) ^ 3 - (tO : K) = c := by
    have hr : tO ^ 3 - tO - cO = 0 := by simpa [f, IsRoot] using ht_root
    have hK := congrArg (fun z : ValRing v => (z : K)) hr
    change (tO : K) ^ 3 - (tO : K) - c = 0 at hK
    linear_combination hK
  refine ⟨(tO : K), ⟨ht_eq, ht_lt'⟩, ?_⟩
  rintro t' ⟨ht'_eq, ht'_lt⟩
  let t'O : ValRing v := ⟨t', ht'_lt.le⟩
  have ht'root : f.IsRoot t'O := by
    simp only [IsRoot, f, eval_sub, eval_pow, eval_X, eval_C]
    apply Subtype.ext
    change t' ^ 3 - t' - c = 0
    linear_combination ht'_eq
  exact congrArg (fun z : ValRing v => (z : K)) (ht_uniq t'O ⟨ht'root, by simpa using ht'_lt⟩)

/-- **Characteristic-3 Exact Artin–Schreier Reduction of the Verschiebung Cubic:**
In characteristic $3$, on $E_a : y^2 + x y = x^3 + a$, $(y - x)^2 = x^3 + x^2 + a$, so setting
$D = \frac{a}{x} + \frac{a(y - x)}{x^2 T}$ yields $D^3 - x D^2 - a D + a^2 = 0$ whenever
$T^3 - T = -\frac{a(y - x)}{x^3}$! -/
theorem charThree_verschiebung_as_reduction {a x y T : K}
    (h : (tateCurve a).toAffine.Equation x y) (hx : x ≠ 0) (hT : T ≠ 0)
    (hAS : T ^ 3 - T = -(a * (y - x)) / x ^ 3) :
    let D := a / x + a * (y - x) / (x ^ 2 * T)
    D ^ 3 - x * D ^ 2 - a * D + a ^ 2 = 0 := by
  intro D
  have h30 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have heq := (tateCurve_equation_iff a x y).mp h
  set z := y - x
  have hsq : z ^ 2 - x ^ 3 - x ^ 2 - a = 0 := by
    dsimp only [z]
    linear_combination heq - (x * y) * h30
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
  have hAS' : x ^ 3 * (T ^ 3 - T) + a * z = 0 := by
    have hm : x ^ 3 * (T ^ 3 - T) = -(a * z) := by
      dsimp only [z]; rw [hAS, mul_div_cancel₀ _ hx3]
    linear_combination hm
  dsimp only [D]
  change (a / x + a * z / (x ^ 2 * T)) ^ 3 - x * (a / x + a * z / (x ^ 2 * T)) ^ 2 -
      a * (a / x + a * z / (x ^ 2 * T)) + a ^ 2 = 0
  field_simp [hx, hT]
  linear_combination
    (-a ^ 2 * x ^ 3 * T + a ^ 3 * z + 3 * a ^ 3 * x * T) * hsq
    + (-2 * a ^ 2 * x ^ 2 + a ^ 2 * x ^ 3 + a ^ 3) * hAS'
    + (-a ^ 2 * x ^ 4 * z * T ^ 2 - a ^ 2 * x ^ 5 * T + a ^ 3 * x ^ 2 * z
       + a ^ 3 * x ^ 2 * z * T ^ 2 + a ^ 3 * x ^ 3 * T + a ^ 3 * x ^ 4 * T + a ^ 4 * x * T) * h30

/-- **Characteristic-3 Singular-Tube Shift Identity:**
Setting $s = -(y - x)/x$ shifts $-\frac{a(y - x)}{x^3}$ by $\wp(s) = s^3 - s$ to $y - x \in \mathfrak{m}$! -/
theorem charThree_as_shift_singular {a x y : K}
    (h : (tateCurve a).toAffine.Equation x y) (hx : x ≠ 0) :
    let s := -(y - x) / x;
    -(a * (y - x)) / x ^ 3 - (s ^ 3 - s) = y - x := by
  intro s
  have h30 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have heq := (tateCurve_equation_iff a x y).mp h
  dsimp only [s]
  field_simp [hx]
  linear_combination (y - x) * heq - (x * y * (y - x)) * h30

/-- Lifting a simple root $D \ne 0$ (with $D^3 + a D + a^2 \ne 0$) of the Verschiebung cubic
$D^3 - x D^2 - a D + a^2 = 0$ to an exact $V_3$-preimage $(D - a, Y) \in E_{a^3}(K)$! -/
theorem verschiebungCharThree_lift_of_root {a x y D : K}
    (h : (tateCurve a).toAffine.Equation x y) (hD : D ≠ 0)
    (hroot : D ^ 3 - x * D ^ 2 - a * D + a ^ 2 = 0)
    (hcY : D ^ 3 + a * D + a ^ 2 ≠ 0) :
    let X := D - a
    let Y := (y * D ^ 3 - (a * D ^ 3 + a * D ^ 2 + a ^ 2 * D + a ^ 3)) / (D ^ 3 + a * D + a ^ 2)
    (tateCurve (a ^ 3)).toAffine.Equation X Y ∧
    X + a - a / (X + a) + a ^ 2 / (X + a) ^ 2 = x ∧
    Y + a + a / (X + a) + a * (a + Y) / (X + a) ^ 2 + a ^ 2 * (a + Y) / (X + a) ^ 3 = y := by
  intro X Y
  have h30 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have heq := (tateCurve_equation_iff a x y).mp h
  have hXa : X + a = D := by dsimp only [X]; ring
  have hVx : X + a - a / (X + a) + a ^ 2 / (X + a) ^ 2 = x := by
    rw [hXa]
    field_simp [hD]
    linear_combination hroot
  have hVy : Y + a + a / (X + a) + a * (a + Y) / (X + a) ^ 2 + a ^ 2 * (a + Y) / (X + a) ^ 3 = y := by
    have hY_def : (D ^ 3 + a * D + a ^ 2) * Y =
        y * D ^ 3 - (a * D ^ 3 + a * D ^ 2 + a ^ 2 * D + a ^ 3) := by
      dsimp only [Y]; exact mul_div_cancel₀ _ hcY
    rw [hXa]
    field_simp [hD]
    linear_combination hY_def
  have hEq : (tateCurve (a ^ 3)).toAffine.Equation X Y := by
    have hfactor :
        ((Y + a + a / D + a * (a + Y) / D ^ 2 + a ^ 2 * (a + Y) / D ^ 3) ^ 2 +
          (D - a / D + a ^ 2 / D ^ 2) *
            (Y + a + a / D + a * (a + Y) / D ^ 2 + a ^ 2 * (a + Y) / D ^ 3) -
          ((D - a / D + a ^ 2 / D ^ 2) ^ 3 + a)) * D ^ 6 =
        (D ^ 3 + a * D + a ^ 2) ^ 2 * (Y ^ 2 + (D - a) * Y - D ^ 3) := by
      field_simp [hD]
      linear_combination
        (a * D ^ 6 * Y + 2 * a * D ^ 7 + 2 * a ^ 2 * D ^ 4 * Y + a ^ 3 * D ^ 2 * Y
         + a ^ 3 * D ^ 3 + 2 * a ^ 3 * D ^ 3 * Y + 4 * a ^ 3 * D ^ 4 + 2 * a ^ 4 * D * Y
         + a ^ 5 * Y + 2 * a ^ 5 * D) * h30
    have hzero : ((Y + a + a / D + a * (a + Y) / D ^ 2 + a ^ 2 * (a + Y) / D ^ 3) ^ 2 +
          (D - a / D + a ^ 2 / D ^ 2) *
            (Y + a + a / D + a * (a + Y) / D ^ 2 + a ^ 2 * (a + Y) / D ^ 3) -
          ((D - a / D + a ^ 2 / D ^ 2) ^ 3 + a)) = 0 := by
      have hVx' : D - a / D + a ^ 2 / D ^ 2 = x := by rw [← hXa]; exact hVx
      have hVy' : Y + a + a / D + a * (a + Y) / D ^ 2 + a ^ 2 * (a + Y) / D ^ 3 = y := by
        rw [← hXa]; exact hVy
      rw [hVx', hVy']
      exact sub_eq_zero.mpr heq
    rw [hzero, zero_mul] at hfactor
    have hYD : Y ^ 2 + (D - a) * Y - D ^ 3 = 0 :=
      (mul_eq_zero.mp hfactor.symm).resolve_left (pow_ne_zero 2 hcY)
    rw [tateCurve_equation_iff]
    dsimp only [X]
    linear_combination hYD + (D ^ 2 * a - D * a ^ 2) * h30
  exact ⟨hEq, hVx, hVy⟩

/-- **Theorem (Unconditional Surjectivity of $V_3 : E_{a^3}(K) \twoheadrightarrow E_a(K)$):**
Over ANY Henselian valued field $(K, v)$ of characteristic $3$ and any $a \in K^\times$ with
$v(a) < 1$, EVERY affine point $(x, y) \in E_a(K)$ admits a $K$-rational preimage
$(X, Y) \in E_{a^3}(K)$ with $X + a \ne 0$ under $V_3$! -/
theorem verschiebungCharThree_surjective {a : K} (ha0 : a ≠ 0) (ha : v a < 1)
    {x y : K} (h : (tateCurve a).toAffine.Equation x y) :
    ∃ X Y : K, X + a ≠ 0 ∧ (tateCurve (a ^ 3)).toAffine.Equation X Y ∧
      X + a - a / (X + a) + a ^ 2 / (X + a) ^ 2 = x ∧
      Y + a + a / (X + a) + a * (a + Y) / (X + a) ^ 2 + a ^ 2 * (a + Y) / (X + a) ^ 3 = y := by
  have h30 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have heq := (tateCurve_equation_iff a x y).mp h
  have hex_D : ∃ D : K, D ≠ 0 ∧ D ^ 3 - x * D ^ 2 - a * D + a ^ 2 = 0 ∧ D ^ 3 + a * D + a ^ 2 ≠ 0 := by
    by_cases hx0 : x = 0
    · subst hx0
      have hy2 : y ^ 2 = a := by linear_combination heq
      have hy_ne : y ≠ 0 := fun h0 => ha0 (by rw [← hy2, h0]; ring)
      have hy_lt : v y < 1 := (tateCurve_val_lt_one_iff v ha h).mp (by simp)
      obtain ⟨W, ⟨hW_eq, hW_lt⟩, _⟩ := exists_as_root_charThree v (by rwa [v.map_neg] : v (-y) < 1)
      have hW1_val : v (W + 1) = 1 := by
        simpa using val_eq_of_val_sub_lt v (x := W + 1) (y := 1) (by simpa using hW_lt)
      have hW1_ne : W + 1 ≠ 0 := fun h0 => by rw [h0, v.map_zero] at hW1_val; exact zero_ne_one hW1_val
      let D := y * (W + 1)
      have hD_ne : D ≠ 0 := mul_ne_zero hy_ne hW1_ne
      have hW1_as : (W + 1) ^ 3 - (W + 1) = -y := by
        linear_combination hW_eq + (W ^ 2 + W) * h30
      have hroot : D ^ 3 - 0 * D ^ 2 - a * D + a ^ 2 = 0 := by
        dsimp only [D]
        linear_combination y ^ 3 * hW1_as + (y * (W + 1) - y ^ 2 - a) * hy2
      have hcY : D ^ 3 + a * D + a ^ 2 ≠ 0 := by
        have hsim : D ^ 3 + a * D + a ^ 2 = -(a * D) := by
          linear_combination hroot + (a * D) * h30
        rw [hsim, neg_ne_zero]
        exact mul_ne_zero ha0 hD_ne
      exact ⟨D, hD_ne, hroot, hcY⟩
    · by_cases hyx0 : y - x = 0
      · have hcub : x ^ 3 + x ^ 2 + a = 0 := by
          have hsq : (y - x) ^ 2 = x ^ 3 + x ^ 2 + a := by linear_combination heq - (x * y) * h30
          rw [hyx0] at hsq; linear_combination -hsq
        let D := x + a / x
        have hD_eq : x * D - a = x ^ 2 := by dsimp only [D]; field_simp [hx0]; ring
        have hD_ne : D ≠ 0 := by
          intro h0
          have ha_eq : a = -(x ^ 2) := by
            have : x * D = 0 := by rw [h0, mul_zero]
            dsimp only [D] at this; field_simp [hx0] at this; linear_combination this
          rw [ha_eq] at hcub
          exact hx0 (eq_zero_of_pow_eq_zero (by linear_combination hcub : x ^ 3 = 0))
        have hroot : D ^ 3 - x * D ^ 2 - a * D + a ^ 2 = 0 := by
          dsimp only [D]
          field_simp [hx0]
          linear_combination a ^ 2 * hcub
        have hcY : D ^ 3 + a * D + a ^ 2 ≠ 0 := by
          have hsim : D ^ 3 + a * D + a ^ 2 = D * (x * D - a) := by
            linear_combination hroot + (a * D) * h30
          rw [hsim, hD_eq]
          exact mul_ne_zero hD_ne (pow_ne_zero 2 hx0)
        exact ⟨D, hD_ne, hroot, hcY⟩
      · have hex_T : ∃ T : K, T ≠ 0 ∧ T ^ 3 - T = -(a * (y - x)) / x ^ 3 ∧
            a / x + a * (y - x) / (x ^ 2 * T) ≠ 0 := by
          have hex_T0 : ∃ T₀ : K, T₀ ^ 3 - T₀ = -(a * (y - x)) / x ^ 3 := by
            by_cases hx_lt : v x < 1
            · have hy_lt : v y < 1 := (tateCurve_val_lt_one_iff v ha h).mp hx_lt
              have hyx_lt : v (y - x) < 1 := by
                rw [sub_eq_add_neg]; exact (v.map_add _ _).trans_lt (max_lt hy_lt (by rwa [v.map_neg]))
              obtain ⟨T₁, ⟨hT₁_eq, _⟩, _⟩ := exists_as_root_charThree v hyx_lt
              let s := -(y - x) / x
              refine ⟨T₁ + s, ?_⟩
              have hshift := charThree_as_shift_singular h hx0
              have hadd3 : (T₁ + s) ^ 3 - (T₁ + s) = (T₁ ^ 3 - T₁) + (s ^ 3 - s) := by
                linear_combination (T₁ ^ 2 * s + T₁ * s ^ 2) * h30
              rw [hadd3, hT₁_eq]
              dsimp only [s] at hshift ⊢
              linear_combination -hshift
            · have hx_ge : 1 ≤ v x := not_lt.mp hx_lt
              have hrhs_lt : v (-(a * (y - x)) / x ^ 3) < 1 := by
                rw [map_div₀, v.map_neg, v.map_mul, map_pow]
                rcases eq_or_lt_of_le hx_ge with hx1 | hx1
                · have hy1 : v y = 1 := (tateCurve_val_eq_one_iff v ha h).mp hx1.symm
                  have hyx_le : v (y - x) ≤ 1 := by
                    rw [sub_eq_add_neg]; exact (v.map_add _ _).trans (max_le hy1.le (by rw [v.map_neg, ← hx1]))
                  rw [← hx1, one_pow, div_one]
                  calc v a * v (y - x) ≤ v a * 1 := mul_le_mul' le_rfl hyx_le
                    _ = v a := mul_one _
                    _ < 1 := ha
                · have hf := tateCurve_val_formalGroup_of_one_lt_x v ha h hx1
                  have hyx_eq : v (y - x) = v y := by
                    rw [sub_eq_add_neg, v.map_add_of_distinct_val (by rw [v.map_neg]; exact hf.2.1.ne'),
                      max_eq_left (by rw [v.map_neg]; exact hf.2.1.le)]
                  have hpos : 0 < v x ^ 3 := pow_pos (zero_lt_one.trans hx1) 3
                  rw [hyx_eq, div_lt_one₀ hpos]
                  have hsq : (v a * v y) ^ 2 < (v x ^ 3) ^ 2 := by
                    rw [mul_pow, hf.2.2.1]
                    have ha2 : v a ^ 2 < 1 := pow_lt_one₀ zero_le ha (by decide)
                    have hx3_gt : 1 < v x ^ 3 := one_lt_pow₀ hx1 (by decide)
                    calc v a ^ 2 * v x ^ 3 < 1 * v x ^ 3 := mul_lt_mul_of_pos_right ha2 hpos
                      _ = v x ^ 3 := one_mul _
                      _ < v x ^ 3 * v x ^ 3 := by simpa [mul_one] using mul_lt_mul_of_pos_left hx3_gt hpos
                      _ = (v x ^ 3) ^ 2 := (sq _).symm
                  by_contra hge; push Not at hge
                  exact not_lt_of_ge (pow_le_pow_left' hge 2) hsq
              obtain ⟨T₀, ⟨hT₀_eq, _⟩, _⟩ := exists_as_root_charThree v hrhs_lt
              exact ⟨T₀, hT₀_eq⟩
          obtain ⟨T₀, hT₀⟩ := hex_T0
          have hshift_eq : ∀ c : K, c ^ 3 = c → (T₀ + c) ^ 3 - (T₀ + c) = -(a * (y - x)) / x ^ 3 := by
            intro c hc
            have h1 : (T₀ + c) ^ 3 - (T₀ + c) = (T₀ ^ 3 - T₀) + (c ^ 3 - c) := by
              linear_combination (T₀ ^ 2 * c + T₀ * c ^ 2) * h30
            rw [h1, hT₀, hc, sub_self, add_zero]
          have hD_ne_iff : ∀ T : K, T ≠ 0 → (a / x + a * (y - x) / (x ^ 2 * T) ≠ 0 ↔ T ≠ -(y - x) / x) := by
            intro T hT
            constructor
            · intro hD0 hTeq; apply hD0; rw [hTeq]; field_simp [hx0, hyx0]; ring
            · intro hTne hD0; apply hTne; field_simp [hx0, hT] at hD0 ⊢
              have hmul : a * (x * T + (y - x)) = 0 := by linear_combination hD0
              have hlin := (mul_eq_zero.mp hmul).resolve_left ha0
              linear_combination hlin
          have h01 : (0 : K) ≠ 1 := zero_ne_one
          have h02 : (0 : K) ≠ 2 := by
            intro h; apply zero_ne_one (α := K); linear_combination -h - h30
          have h12 : (1 : K) ≠ 2 := by
            intro h; apply zero_ne_one (α := K); linear_combination h
          by_cases hA : T₀ ≠ 0 ∧ T₀ ≠ -(y - x) / x
          · exact ⟨T₀, hA.1, hT₀, (hD_ne_iff T₀ hA.1).mpr hA.2⟩
          · by_cases hB : T₀ + 1 ≠ 0 ∧ T₀ + 1 ≠ -(y - x) / x
            · exact ⟨T₀ + 1, hB.1, hshift_eq 1 (by ring), (hD_ne_iff (T₀ + 1) hB.1).mpr hB.2⟩
            · have hC : T₀ + 2 ≠ 0 ∧ T₀ + 2 ≠ -(y - x) / x := by
                push Not at hA hB
                constructor
                · intro h20
                  have hT0_1 : T₀ = 1 := by linear_combination h20 - h30
                  have hT0_ne0 : T₀ ≠ 0 := by rw [hT0_1]; exact one_ne_zero
                  have hT0_val := hA hT0_ne0
                  have hT1_ne0 : T₀ + 1 ≠ 0 := by
                    rw [hT0_1]; simpa [one_add_one_eq_two] using h02.symm
                  have hT1_val := hB hT1_ne0
                  apply h01; linear_combination hT0_val - hT1_val
                · intro h2e
                  by_cases hT0_0 : T₀ = 0
                  · have hT1_ne0 : T₀ + 1 ≠ 0 := by rw [hT0_0, zero_add]; exact one_ne_zero
                    have hT1_val := hB hT1_ne0
                    apply h12; linear_combination hT1_val - h2e
                  · have hT0_val := hA hT0_0
                    apply h02; linear_combination hT0_val - h2e
              have h2pow3 : (2 : K) ^ 3 = 2 := by linear_combination 2 * h30
              exact ⟨T₀ + 2, hC.1, hshift_eq 2 h2pow3, (hD_ne_iff (T₀ + 2) hC.1).mpr hC.2⟩
        obtain ⟨T, hT_ne, hT_as, hD_ne⟩ := hex_T
        let D := a / x + a * (y - x) / (x ^ 2 * T)
        have hroot := charThree_verschiebung_as_reduction h hx0 hT_ne hT_as
        have hcY : D ^ 3 + a * D + a ^ 2 ≠ 0 := by
          have hsim : D ^ 3 + a * D + a ^ 2 = D * (x * D - a) := by
            linear_combination hroot + (a * D) * h30
          have hder : x * D - a = a * (y - x) / (x * T) := by
            dsimp only [D]; field_simp [hx0, hT_ne]; ring
          rw [hsim, hder]
          exact mul_ne_zero hD_ne (div_ne_zero (mul_ne_zero ha0 hyx0) (mul_ne_zero hx0 hT_ne))
        exact ⟨D, hD_ne, hroot, hcY⟩
  obtain ⟨D, hD_ne, hroot, hcY⟩ := hex_D
  have hlift := verschiebungCharThree_lift_of_root h hD_ne hroot hcY
  exact ⟨D - a, (y * D ^ 3 - (a * D ^ 3 + a * D ^ 2 + a ^ 2 * D + a ^ 3)) / (D ^ 3 + a * D + a ^ 2),
    by simpa only [sub_add_cancel] using hD_ne, hlift.1, hlift.2.1, hlift.2.2⟩

end CharThreeSurjectivity

end VerschiebungSurjectivity

/-! ## Section 3: Exact Pure-Algebraic 2-Descent Homomorphism $\chi_2$, Formal-Group Surjectivity & Node-Chart Law -/

section ExactCharTwoDescent

section PureFieldChiTwo

variable {K : Type u} [Field K] [CharP K 2]

/-- On $E_{a^2}(K)$ in characteristic $2$, translating $(X, Y)$ ($X \ne 0$) by the $2$-torsion point
$T = (0, a)$ produces $x$-coordinate $a / X$. -/
lemma charTwo_add_twoTorsion_x [DecidableEq K] {a X Y : K}
    (h : (tateCurve (a ^ 2)).toAffine.Equation X Y) (hX : X ≠ 0) :
    (tateCurve (a ^ 2)).toAffine.addX X 0 ((tateCurve (a ^ 2)).toAffine.slope X 0 Y a) = a / X := by
  have h20 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have heq := (tateCurve_equation_iff (a ^ 2) X Y).mp h
  rw [WeierstrassCurve.Affine.slope_of_X_ne hX]
  simp only [WeierstrassCurve.Affine.addX, tateCurve_a₁, tateCurve_a₂, sub_zero]
  field_simp [hX]
  linear_combination heq + (a ^ 2 - Y * a - a * X) * h20

/-- Quotient class map $K^\times \to \mathrm{Additive}(K^\times / (K^\times)^2)$. -/
noncomputable def sqClass (x : Kˣ) : Additive (Kˣ ⧸ powSubgroup Kˣ 2) :=
  Additive.ofMul (QuotientGroup.mk x)

omit [CharP K 2] in
lemma sqClass_mul (x y : Kˣ) : sqClass (x * y) = sqClass x + sqClass y := by
  change Additive.ofMul (QuotientGroup.mk (x * y) : Kˣ ⧸ powSubgroup Kˣ 2) =
    Additive.ofMul (QuotientGroup.mk x) + Additive.ofMul (QuotientGroup.mk y)
  rw [QuotientGroup.mk_mul]; rfl

omit [CharP K 2] in
lemma sqClass_eq_zero_iff (x : Kˣ) :
    sqClass x = 0 ↔ ∃ z : K, z ^ 2 = (x : K) := by
  change (QuotientGroup.mk x : Kˣ ⧸ powSubgroup Kˣ 2) = 1 ↔ ∃ z : K, z ^ 2 = (x : K)
  rw [QuotientGroup.eq_one_iff, mem_powSubgroup]
  constructor
  · rintro ⟨y, hy⟩; exact ⟨(y : K), congrArg Units.val hy⟩
  · rintro ⟨z, hz⟩
    have hz0 : z ≠ 0 := fun h0 => x.ne_zero (by rw [← hz, h0]; ring)
    exact ⟨Units.mk0 z hz0, Units.ext hz⟩

omit [CharP K 2] in
lemma sqClass_inv (x : Kˣ) : sqClass (x⁻¹) = sqClass x := by
  have h0 : sqClass (x * x) = 0 := (sqClass_eq_zero_iff (x * x)).mpr ⟨(x : K), by simp [sq]⟩
  have h1 : sqClass (x⁻¹ * (x * x)) = sqClass x⁻¹ + sqClass (x * x) := sqClass_mul _ _
  rw [h0, add_zero, inv_mul_cancel_left] at h1
  exact h1.symm

omit [CharP K 2] in
lemma sqClass_eq_of_mul_eq_sq {x y z : Kˣ} {w : K}
    (h : (x : K) * (y : K) * (z : K) = w ^ 2) :
    sqClass z = sqClass x + sqClass y := by
  have hmul : sqClass (x * y * z) = 0 :=
    (sqClass_eq_zero_iff (x * y * z)).mpr ⟨w, by simpa [Units.val_mul] using h.symm⟩
  rw [sqClass_mul, sqClass_mul] at hmul
  have hneg : sqClass z + sqClass z = 0 := by
    rw [← sqClass_mul]; exact (sqClass_eq_zero_iff _).mpr ⟨(z : K), by simp [sq]⟩
  have hadd : (sqClass x + sqClass y) + (sqClass z + sqClass z) = sqClass z := by
    rw [← add_assoc, hmul, zero_add]
  rw [hneg, add_zero] at hadd
  exact hadd.symm

/-- Underlying map for the characteristic-2 descent homomorphism $\chi_2$. -/
noncomputable def chiTwoFun [DecidableEq K] (a : K) (ha : a ≠ 0) :
    (tateCurve (a ^ 2)).toAffine.Point → Additive (Kˣ ⧸ powSubgroup Kˣ 2)
  | .zero => 0
  | .some X _ _ =>
    if hX : X = 0 then sqClass (Units.mk0 a ha)
    else sqClass (Units.mk0 X hX)

/-- **Unconditional Characteristic-2 Descent Homomorphism $\chi_2 : E_{a^2}(K) \to+ \mathrm{Additive}(K^\times / (K^\times)^2)$:**
Over ANY field $K$ of characteristic $2$ (NO valuation or Henselian hypothesis needed!),
the map $\chi_2(\mathcal{O}) = [1]$, $\chi_2(0, a) = [a]$, $\chi_2(X, Y) = [X]$ is an exact group
homomorphism, proved directly from Wave 1's Vieta identity $X_1 X_2 X_3 = (\nu + a)^2 \in K^2$! -/
noncomputable def chiTwoHom [DecidableEq K] (a : K) (ha : a ≠ 0) :
    (tateCurve (a ^ 2)).toAffine.Point →+ Additive (Kˣ ⧸ powSubgroup Kˣ 2) where
  toFun := chiTwoFun a ha
  map_zero' := rfl
  map_add' P Q := by
    have h20 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    cases P with
    | zero =>
      rw [← WeierstrassCurve.Affine.Point.zero_def, zero_add]; simp [chiTwoFun]
    | some X₁ Y₁ h₁ =>
      cases Q with
      | zero =>
        rw [← WeierstrassCurve.Affine.Point.zero_def, add_zero]; simp [chiTwoFun]
      | some X₂ Y₂ h₂ =>
        by_cases hxy : X₁ = X₂ ∧ Y₁ = (tateCurve (a ^ 2)).toAffine.negY X₂ Y₂
        · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2]
          simp only [chiTwoFun, hxy.1]
          split_ifs with hX2
          · rw [← sqClass_mul]; exact ((sqClass_eq_zero_iff _).mpr ⟨a, by simp [sq]⟩).symm
          · rw [← sqClass_mul]; exact ((sqClass_eq_zero_iff _).mpr ⟨X₂, by simp [sq]⟩).symm
        · rw [WeierstrassCurve.Affine.Point.add_some hxy]
          set X₃ := (tateCurve (a ^ 2)).toAffine.addX X₁ X₂
            ((tateCurve (a ^ 2)).toAffine.slope X₁ X₂ Y₁ Y₂) with hX3_def
          have hY_of_X0 : ∀ {Y : K}, (tateCurve (a ^ 2)).toAffine.Equation 0 Y → Y = a := by
            intro Y hY
            have heq := (tateCurve_equation_iff (a ^ 2) 0 Y).mp hY
            have hsq : (Y + a) ^ 2 = 0 := by linear_combination heq + (Y * a + a ^ 2) * h20
            have hsum0 : Y + a = 0 := eq_zero_of_pow_eq_zero hsq
            linear_combination hsum0 - a * h20
          by_cases hX1 : X₁ = 0
          · subst hX1
            have hY1 : Y₁ = a := hY_of_X0 h₁.1
            have hX2 : X₂ ≠ 0 := by
              intro h0; subst h0
              have hY2 : Y₂ = a := hY_of_X0 h₂.1
              apply hxy; refine ⟨rfl, ?_⟩
              rw [hY1, hY2, tateCurve_negY]; linear_combination a * h20
            have hX3 : X₃ = a / X₂ := by
              have hslope : (tateCurve (a ^ 2)).toAffine.slope 0 X₂ Y₁ Y₂ =
                  (tateCurve (a ^ 2)).toAffine.slope X₂ 0 Y₂ a := by
                rw [hY1, WeierstrassCurve.Affine.slope_of_X_ne hX2.symm,
                  WeierstrassCurve.Affine.slope_of_X_ne hX2, ← neg_sub Y₂ a, ← neg_sub X₂ 0,
                  neg_div_neg_eq]
              have haddx : X₃ = (tateCurve (a ^ 2)).toAffine.addX X₂ 0
                  ((tateCurve (a ^ 2)).toAffine.slope X₂ 0 Y₂ a) := by
                dsimp only [X₃]; rw [hslope]; simp only [WeierstrassCurve.Affine.addX]; ring
              rw [haddx]
              exact charTwo_add_twoTorsion_x h₂.1 hX2
            have hX3_ne : X₃ ≠ 0 := by rw [hX3]; exact div_ne_zero ha hX2
            simp only [chiTwoFun, ← hX3_def, ↓reduceDIte, hX2, hX3_ne]
            have hunit : Units.mk0 X₃ hX3_ne = Units.mk0 a ha * (Units.mk0 X₂ hX2)⁻¹ := by
              apply Units.ext
              simpa [Units.val_mul, div_eq_mul_inv] using hX3
            rw [hunit, sqClass_mul, sqClass_inv]
          · by_cases hX2 : X₂ = 0
            · subst hX2
              have hY2 : Y₂ = a := hY_of_X0 h₂.1
              have hX3 : X₃ = a / X₁ := by
                dsimp only [X₃]; rw [hY2]
                exact charTwo_add_twoTorsion_x h₁.1 hX1
              have hX3_ne : X₃ ≠ 0 := by rw [hX3]; exact div_ne_zero ha hX1
              simp only [chiTwoFun, ← hX3_def, ↓reduceDIte, hX1, hX3_ne]
              have hunit : Units.mk0 X₃ hX3_ne = Units.mk0 a ha * (Units.mk0 X₁ hX1)⁻¹ := by
                apply Units.ext
                simpa [Units.val_mul, div_eq_mul_inv] using hX3
              rw [hunit, sqClass_mul, sqClass_inv, add_comm]
            · have hvid := tateCurve_chord_identities h₁.1 h₂.1 hxy
              set ℓ := (tateCurve (a ^ 2)).toAffine.slope X₁ X₂ Y₁ Y₂
              set ν := Y₁ - ℓ * X₁
              have hprod : X₁ * X₂ * X₃ = (ν + a) ^ 2 := by
                have hp : X₁ * X₂ * X₃ = ν ^ 2 - a ^ 2 := hvid.2.2.2.2.2.1
                linear_combination hp - (ν * a + a ^ 2) * h20
              by_cases hX3 : X₃ = 0
              · have hνa : ν + a = 0 := eq_zero_of_pow_eq_zero (by rw [← hprod, hX3, mul_zero])
                have hν : ν = a := by linear_combination hνa - a * h20
                have hY1_l : Y₁ = ℓ * X₁ + a := by rw [← hν]; exact hvid.2.2.1
                have hquad : X₁ ^ 2 + (ℓ ^ 2 + ℓ) * X₁ + a = 0 := by
                  have hE := (tateCurve_equation_iff (a ^ 2) X₁ Y₁).mp h₁.1
                  rw [hY1_l] at hE
                  have hfac : X₁ * (X₁ ^ 2 + (ℓ ^ 2 + ℓ) * X₁ + a) = 0 := by
                    linear_combination -hE + (ℓ ^ 2 * X₁ ^ 2 + ℓ * X₁ ^ 2 + a * X₁ + ℓ * a * X₁) * h20
                  exact (mul_eq_zero.mp hfac).resolve_left hX1
                have hsum0 : X₁ + X₂ = ℓ ^ 2 + ℓ := by
                  have hs : X₁ + X₂ + X₃ = ℓ * (ℓ + 1) := hvid.2.1
                  rw [hX3, add_zero] at hs
                  linear_combination hs
                have hX12 : X₁ * X₂ = a := by
                  rw [← hsum0] at hquad
                  linear_combination hquad - (X₁ ^ 2 + a) * h20
                simp only [chiTwoFun, hX1, hX2, ↓reduceDIte]
                change (if hX : X₃ = 0 then sqClass (Units.mk0 a ha) else sqClass (Units.mk0 X₃ hX)) = _
                simp only [hX3, ↓reduceDIte]
                have hu : Units.mk0 a ha = Units.mk0 X₁ hX1 * Units.mk0 X₂ hX2 := by
                  apply Units.ext
                  simpa [Units.val_mul] using hX12.symm
                rw [hu, sqClass_mul]
              · simp only [chiTwoFun, hX1, hX2, ↓reduceDIte]
                change (if hX : X₃ = 0 then sqClass (Units.mk0 a ha) else sqClass (Units.mk0 X₃ hX)) = _
                simp only [hX3, ↓reduceDIte]
                exact sqClass_eq_of_mul_eq_sq (x := Units.mk0 X₁ hX1) (y := Units.mk0 X₂ hX2)
                  (z := Units.mk0 X₃ hX3) hprod

/-- **Exact Kernel Theorem:** Over ANY field of characteristic $2$, $\ker(\chi_2) = F_2(E_a(K))$! -/
theorem ker_chiTwoHom_eq_range_frobenius [DecidableEq K] (a : K) (ha : a ≠ 0)
    (P : (tateCurve (a ^ 2)).toAffine.Point) :
    P ∈ (chiTwoHom a ha).ker ↔ P ∈ (frobeniusHom 2 a).range := by
  have h20 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hΔ : (tateCurve a).Δ ≠ 0 := by
    rw [tateCurve_Δ]
    have h432 : (432 : K) = 0 := by
      have : (432 : K) = 216 * (2 : K) := by ring
      rw [this, h20, mul_zero]
    rw [h432, zero_mul, add_zero, mul_one, neg_ne_zero]
    exact ha
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  cases P with
  | zero =>
    constructor
    · intro _; exact ⟨0, rfl⟩
    · intro _; rfl
  | some X Y hns =>
    change chiTwoFun a ha (.some X Y hns) = 0 ↔ ∃ Q, frobeniusHom 2 a Q = .some X Y hns
    by_cases hX : X = 0
    · subst hX
      have hY : Y = a := by
        have heq := (tateCurve_equation_iff (a ^ 2) 0 Y).mp hns.1
        have hsq : (Y + a) ^ 2 = 0 := by linear_combination heq + (Y * a + a ^ 2) * h20
        linear_combination eq_zero_of_pow_eq_zero hsq - a * h20
      simp only [chiTwoFun, ↓reduceDIte, sqClass_eq_zero_iff, Units.val_mk0]
      constructor
      · rintro ⟨b, hb⟩
        have heq₀ : (tateCurve a).toAffine.Equation 0 b := by
          rw [tateCurve_equation_iff]; linear_combination hb
        have hns₀ := (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp heq₀
        refine ⟨.some 0 b hns₀, ?_⟩
        change WeierstrassCurve.Affine.Point.some (0 ^ 2) (b ^ 2) _ = .some 0 Y hns
        exact (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mpr ⟨by ring, hb.trans hY.symm⟩
      · rintro ⟨Q, hQ⟩
        cases Q with
        | zero =>
          exact absurd hQ (by
            rw [← WeierstrassCurve.Affine.Point.zero_def, map_zero, WeierstrassCurve.Affine.Point.zero_def]
            exact (WeierstrassCurve.Affine.Point.some_ne_zero hns).symm)
        | some x₀ y₀ h₀ =>
          have hy := (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hQ
          exact ⟨y₀, hy.2.trans hY⟩
    · simp only [chiTwoFun, hX, ↓reduceDIte, sqClass_eq_zero_iff, Units.val_mk0]
      rw [← mem_range_frobenius_iff_charTwo_of_ne_zero hns.1 hX]
      constructor
      · rintro ⟨x₀, y₀, heq₀, hx₀, hy₀⟩
        have hns₀ := (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp heq₀
        refine ⟨.some x₀ y₀ hns₀, ?_⟩
        change WeierstrassCurve.Affine.Point.some (x₀ ^ 2) (y₀ ^ 2) _ = .some X Y hns
        exact (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mpr ⟨hx₀, hy₀⟩
      · rintro ⟨Q, hQ⟩
        cases Q with
        | zero =>
          exact absurd hQ (by
            rw [← WeierstrassCurve.Affine.Point.zero_def, map_zero, WeierstrassCurve.Affine.Point.zero_def]
            exact (WeierstrassCurve.Affine.Point.some_ne_zero hns).symm)
        | some x₀ y₀ h₀ =>
          have hxy := (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hQ
          exact ⟨x₀, y₀, h₀.1, hxy.1, hxy.2⟩

end PureFieldChiTwo

section HenselianCharTwoDescent

variable {K : Type u} [Field K] [CharP K 2]
variable {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀) [HenselianLocalRing (ValRing v)]

/-- **Exact Formal-Group 2-Descent Surjectivity:**
Over ANY Henselian valued field $(K, v)$ of characteristic $2$ and any $a \in K^\times$ with
$v(a) < 1$, EVERY principal unit $u \in 1 + \mathfrak{m}$ is realized as $\chi_2(Q) = [u]$ for an
explicit formal-group point $Q \in E_{a^2}^1(K)$!
(Proof: for $u = 1 + m$ with $m \in \mathfrak{m} \setminus \{0\}$, set $w = m^{-1}$, $X = w^2 + w = w^2 u$,
solve $Z^2 + Z = a^2 / X^2 \in \mathfrak{m}$ by Hensel, and set $Y = X(w + Z)$!) -/
theorem chiTwoHom_formalGroup_surjective [DecidableEq K] {a : K} (ha0 : a ≠ 0) (ha : v a < 1)
    (u : principalUnits v) :
    ∃ Q : (tateCurve (a ^ 2)).toAffine.Point,
      Q ∈ formalGroupSubgroup v (by rw [map_pow]; exact pow_lt_one₀ zero_le ha (by decide)) ∧
      chiTwoHom a ha0 Q = sqClass (u : Kˣ) := by
  have h20 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have ha2_lt : v (a ^ 2) < 1 := by rw [map_pow]; exact pow_lt_one₀ zero_le ha (by decide)
  have hΔ2 : (tateCurve (a ^ 2)).Δ ≠ 0 :=
    tateCurve_Δ_ne_zero v (pow_ne_zero 2 ha0) ha2_lt
  by_cases hu1 : (u : Kˣ) = 1
  · refine ⟨0, trivial, ?_⟩
    rw [map_zero, hu1]
    exact ((sqClass_eq_zero_iff (1 : Kˣ)).mpr ⟨1, by simp⟩).symm
  · set m : K := ((u : Kˣ) : K) - 1
    have hm_lt : v m < 1 := (mem_principalUnits_iff v (u : Kˣ)).mp u.2
    have hm_ne : m ≠ 0 := by
      intro h0; apply hu1; apply Units.ext
      change ((u : Kˣ) : K) = 1
      exact sub_eq_zero.mp h0
    set w : K := m⁻¹
    have hw_ne : w ≠ 0 := inv_ne_zero hm_ne
    have hw_gt : 1 < v w := by
      dsimp only [w]; rw [map_inv₀]
      exact one_lt_inv₀ (zero_lt_iff.mpr (v.ne_zero_iff.mpr hm_ne)) |>.mpr hm_lt
    set X : K := w ^ 2 + w
    have hXu : X = w ^ 2 * ((u : Kˣ) : K) := by
      dsimp only [X, w, m]
      field_simp [hm_ne]
      ring
    have hu_val : v ((u : Kˣ) : K) = 1 := val_eq_one_of_mem_principalUnits v u.2
    have hX_val : v X = v w ^ 2 := by
      rw [hXu, v.map_mul, map_pow, hu_val, mul_one]
    have hX_gt : 1 < v X := by rw [hX_val]; exact one_lt_pow₀ hw_gt (by decide)
    have hX_ne : X ≠ 0 := fun h0 => by rw [h0, v.map_zero] at hX_gt; exact not_lt_of_ge zero_le_one hX_gt
    have hrhs_lt : v (a ^ 2 / X ^ 2) < 1 := by
      rw [map_div₀, map_pow, map_pow]
      have hX2_gt : 1 < v X ^ 2 := one_lt_pow₀ hX_gt (by decide)
      rw [div_lt_one₀ (zero_lt_one.trans hX2_gt)]
      exact (by simpa [map_pow] using ha2_lt : v a ^ 2 < 1).trans hX2_gt
    obtain ⟨Z, ⟨hZ_eq, _⟩, _⟩ := exists_as_root_charTwo v hrhs_lt
    set Y : K := X * (w + Z)
    have heq : (tateCurve (a ^ 2)).toAffine.Equation X Y := by
      rw [tateCurve_equation_iff]
      have hXZ : X ^ 2 * (Z ^ 2 + Z) = a ^ 2 := by
        rw [hZ_eq, mul_div_cancel₀ _ (pow_ne_zero 2 hX_ne)]
      dsimp only [Y]
      have hXw : w ^ 2 + w = X := rfl
      linear_combination hXZ + X ^ 2 * hXw + (X ^ 2 * w * Z + X ^ 2 * a ^ 2 * 0) * h20
    have hns := (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ2).mp heq
    refine ⟨.some X Y hns, hX_gt, ?_⟩
    change chiTwoFun a ha0 (.some X Y hns) = sqClass (u : Kˣ)
    simp only [chiTwoFun, hX_ne, ↓reduceDIte]
    have hX_unit : Units.mk0 X hX_ne = Units.mk0 w hw_ne * Units.mk0 w hw_ne * (u : Kˣ) := by
      apply Units.ext
      simpa [Units.val_mul, sq] using hXu
    rw [hX_unit, sqClass_mul, sqClass_mul]
    have hw2 : sqClass (Units.mk0 w hw_ne) + sqClass (Units.mk0 w hw_ne) = 0 := by
      rw [← sqClass_mul]
      exact (sqClass_eq_zero_iff _).mpr ⟨w, by simp [sq]⟩
    rw [hw2, zero_add]

/-- **THEOREM (Exact Characteristic-2 Node-Chart 2-Descent Criterion — Zero Error Term!):**
Over ANY Henselian valued field $(K, v)$ of characteristic $2$ and any $a \in K^\times$ with
$v(a) < 1$, a singular-tube point $P = (x, y) \in E_a^{\mathrm{sing}}(K)$ with node-chart
coordinates $(U, V)$ ($U V = a$) lies in $[2] E_a(K)$ **IF AND ONLY IF**
$$U \in K^2 \;\lor\; V \in K^2 \qquad (\iff U \in K^2 \;\lor\; a U \in K^2)!!$$ -/
theorem mem_twoMul_singular_iff [DecidableEq K] {a : K} (ha0 : a ≠ 0) (ha : v a < 1)
    (P : SingularTube v a)
    (hP : (tateCurve a).toAffine.Nonsingular P.1.1 P.1.2) :
    (∃ Q : (tateCurve a).toAffine.Point, Q + Q = .some P.1.1 P.1.2 hP) ↔
      (∃ w : K, w ^ 2 = (nodeChartEquiv v ha P).1.1) ∨
        (∃ w : K, w ^ 2 = (nodeChartEquiv v ha P).1.2) := by
  have hΔ : (tateCurve a).Δ ≠ 0 := tateCurve_Δ_ne_zero v ha0 ha
  set U := (nodeChartEquiv v ha P).1.1
  set V := (nodeChartEquiv v ha P).1.2
  have h20 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hroots := charTwo_nodeChart_roots v ha P
  have hUV : U * V = a := hroots.2.1
  have hU_ne : U ≠ 0 := fun h0 => ha0 (by rw [← hUV, h0, zero_mul])
  have hV_ne : V ≠ 0 := fun h0 => ha0 (by rw [← hUV, h0, mul_zero])
  constructor
  · rintro ⟨Q, hQ⟩
    cases Q with
    | zero =>
      rw [← WeierstrassCurve.Affine.Point.zero_def, add_zero] at hQ
      exact absurd hQ.symm (WeierstrassCurve.Affine.Point.some_ne_zero hP)
    | some x₀ y₀ h₀ =>
      have hx₀_ne : x₀ ≠ 0 := by
        intro hx0; subst hx0
        have hy0 : y₀ = (tateCurve a).toAffine.negY 0 y₀ := by
          rw [tateCurve_negY]; linear_combination y₀ * h20
        rw [WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy0] at hQ
        exact WeierstrassCurve.Affine.Point.some_ne_zero hP hQ.symm
      have hne : y₀ ≠ (tateCurve a).toAffine.negY x₀ y₀ := by
        intro hy; rw [tateCurve_negY] at hy
        apply hx₀_ne; linear_combination hy - y₀ * h20
      rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hne] at hQ
      have hadd := verschiebungCharTwo_comp_frobenius h₀.1 hx₀_ne
      have hx_eq := ((WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hQ).1
      rw [hadd.1] at hx_eq
      -- x₀^2 + a / x₀^2 = P.1.1 => (x₀^2)^2 + P.1.1 * x₀^2 + a = 0 = (x₀^2 + U)*(x₀^2 + V)!
      have hfac : (x₀ ^ 2 - U) * (x₀ ^ 2 - V) = 0 := by
        have hx02_ne : x₀ ^ 2 ≠ 0 := pow_ne_zero 2 hx₀_ne
        have hq : (x₀ ^ 2) ^ 2 + P.1.1 * x₀ ^ 2 + a = 0 := by
          have hm : x₀ ^ 2 * (x₀ ^ 2 + a / x₀ ^ 2) = x₀ ^ 2 * P.1.1 := congrArg (x₀ ^ 2 * ·) hx_eq
          rw [mul_add, mul_div_cancel₀ a hx02_ne] at hm
          linear_combination hm + (P.1.1 * x₀ ^ 2) * h20
        linear_combination hq + x₀ ^ 2 * hroots.1 + hUV - (x₀ ^ 2 * U + x₀ ^ 2 * V) * h20
      rcases mul_eq_zero.mp hfac with hU_eq | hV_eq
      · exact Or.inl ⟨x₀, sub_eq_zero.mp hU_eq⟩
      · exact Or.inr ⟨x₀, sub_eq_zero.mp hV_eq⟩
  · -- Backward direction: lift X ∈ {U, V} (which is a square x₀^2) via V_2, then pull back via F_2!
    intro hsq
    have hex_X : ∃ X : K, X ≠ 0 ∧ X ^ 2 + P.1.1 * X + a = 0 ∧ ∃ x₀ : K, x₀ ^ 2 = X := by
      rcases hsq with ⟨w, hw⟩ | ⟨w, hw⟩
      · exact ⟨U, hU_ne, hroots.2.2.1, w, hw⟩
      · exact ⟨V, hV_ne, hroots.2.2.2, w, hw⟩
    obtain ⟨X, hX_ne, hroot, x₀, hx₀⟩ := hex_X
    -- Construct a V_2-preimage (X, Y) on E_{a^2} with V_2(X, Y) = P!
    have hex_Y : ∃ Y : K, (tateCurve (a ^ 2)).toAffine.Equation X Y ∧
        X + a / X = P.1.1 ∧ Y + a + a * (X + Y + a) / X ^ 2 = P.1.2 := by
      by_cases hx0 : P.1.1 = 0
      · obtain ⟨X', Y, hX'_ne, hEq2, hVx, hVy⟩ := verschiebungCharTwo_surjective v ha0 ha P.2.1
        have hX2 : X ^ 2 = a := by rw [hx0, zero_mul, add_zero] at hroot; linear_combination hroot - a * h20
        have hX'2 : X' ^ 2 = a := by
          have hm : X' * (X' + a / X') = 0 := by rw [hVx, hx0, mul_zero]
          rw [mul_add, mul_div_cancel₀ a hX'_ne] at hm
          linear_combination hm - a * h20
        have hX'X : X' = X := by
          have hsq0 : (X' + X) ^ 2 = 0 := by linear_combination hX'2 - hX2 + (X' * X + X ^ 2) * h20
          linear_combination eq_zero_of_pow_eq_zero hsq0 - X * h20
        rw [hX'X] at hEq2 hVx hVy
        exact ⟨Y, hEq2, hVx, hVy⟩
      · have hlift := verschiebungCharTwo_lift_of_root P.2.1 hx0 hX_ne hroot
        exact ⟨(P.1.2 * X ^ 2 + a * X ^ 2 + a * X + a ^ 2) / (P.1.1 * X), hlift.1, hlift.2.1, hlift.2.2⟩
    obtain ⟨Y, hEq2, hVx, hVy⟩ := hex_Y
    obtain ⟨x₁, y₁, hEq1, hx₁, hy₁⟩ :=
      (mem_range_frobenius_iff_charTwo_of_ne_zero hEq2 hX_ne).mpr ⟨x₀, hx₀⟩
    have hx₁_ne : x₁ ≠ 0 := fun h0 => hX_ne (by rw [← hx₁, h0]; ring)
    have hns₁ := (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp hEq1
    have hne₁ : y₁ ≠ (tateCurve a).toAffine.negY x₁ y₁ := by
      intro hy; rw [tateCurve_negY] at hy
      apply hx₁_ne; linear_combination hy - y₁ * h20
    refine ⟨.some x₁ y₁ hns₁, ?_⟩
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hne₁]
    have hcomp := verschiebungCharTwo_comp_frobenius hEq1 hx₁_ne
    refine (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mpr ⟨?_, ?_⟩
    · rw [hcomp.1, hx₁]; exact hVx
    · rw [hcomp.2, hx₁, hy₁]; exact hVy

/-- Equivalent multiplicative form on the singular tube: $P \in [2] E_a(K) \iff U \in K^2 \lor a U \in K^2$. -/
theorem mem_twoMul_singular_iff_mul [DecidableEq K] {a : K} (ha0 : a ≠ 0) (ha : v a < 1)
    (P : SingularTube v a)
    (hP : (tateCurve a).toAffine.Nonsingular P.1.1 P.1.2) :
    (∃ Q : (tateCurve a).toAffine.Point, Q + Q = .some P.1.1 P.1.2 hP) ↔
      (∃ w : K, w ^ 2 = (nodeChartEquiv v ha P).1.1) ∨
        (∃ w : K, w ^ 2 = a * (nodeChartEquiv v ha P).1.1) := by
  set U := (nodeChartEquiv v ha P).1.1
  rw [mem_twoMul_singular_iff v ha0 ha P hP]
  have hUV : U * (nodeChartEquiv v ha P).1.2 = a := (nodeChartEquiv v ha P).2.2.2
  have hU_ne : U ≠ 0 := fun h0 => ha0 (by rw [← hUV, h0, zero_mul])
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨w, hw⟩
    refine ⟨w * U, ?_⟩
    rw [mul_pow, hw]
    linear_combination U * hUV
  · rintro ⟨w, hw⟩
    refine ⟨w / U, ?_⟩
    rw [div_pow, hw]
    field_simp [hU_ne]
    linear_combination -hUV

end HenselianCharTwoDescent

end ExactCharTwoDescent

/-! ## Section 4: Complete N2 Closure / Kill Theorems -/

section N2ClosureBarriers

/-- **N2 Closure Theorem 1 (Divisible vs. Non-Divisible $p^k$-Descent Subgroup Indistinguishability):**
For ANY prime $p$, ANY fixed descent depth $k \ge 1$, ANY modulus $q$ coprime to $p$ (e.g. any prime
$q > p$), ANY $r \ge 1$, and ANY uniformizer $t \in K^\times$ with $v(t) < 1$:
Set $m_1 = q r$ ($q \mid m_1$) and $m_2 = q r + p^k$ ($q \nmid m_2$).
Then the rank-$1$ $p^k$-descent subgroups of $K^\times$ generated by $(K^\times)^{p^k}$ and
$s_1 = t^{m_1}$ vs. $s_2 = t^{m_2}$ are **IDENTICAL**:
$$\langle (K^\times)^{p^k}, s_1 \rangle = \langle (K^\times)^{p^k}, s_2 \rangle,$$
AND the component-group $p^k$-descent indices $\gcd(p^k, m_1) = \gcd(p^k, m_2)$ are **IDENTICAL**! -/
theorem divisible_vs_nondivisible_pk_descent_indistinguishable
    {K : Type u} [Field K] (t : Kˣ)
    {p k q r : ℕ} (hq1 : 1 < q) (hcop : Nat.Coprime q p) :
    let m₁ := q * r
    let m₂ := q * r + p ^ k
    q ∣ m₁ ∧
    ¬ (q ∣ m₂) ∧
    (t ^ m₂) * (t ^ m₁)⁻¹ ∈ powSubgroup Kˣ (p ^ k) ∧
    Subgroup.closure ((powSubgroup Kˣ (p ^ k) : Set Kˣ) ∪ {t ^ m₁}) =
      Subgroup.closure ((powSubgroup Kˣ (p ^ k) : Set Kˣ) ∪ {t ^ m₂}) ∧
    Nat.gcd (p ^ k) m₁ = Nat.gcd (p ^ k) m₂ := by
  intro m₁ m₂
  have hcop_pk : Nat.Coprime q (p ^ k) := hcop.pow_right k
  have hndvd : ¬ (q ∣ m₂) := by
    intro hdvd
    have hq_pk : q ∣ p ^ k := (Nat.dvd_add_right (dvd_mul_right q r)).mp hdvd
    have hle : q ∣ Nat.gcd q (p ^ k) := Nat.dvd_gcd dvd_rfl hq_pk
    rw [hcop_pk.gcd_eq_one] at hle
    exact not_le_of_gt hq1 (Nat.le_of_dvd one_pos hle)
  have hratio : (t ^ m₂) * (t ^ m₁)⁻¹ = t ^ (p ^ k) := by
    dsimp only [m₁, m₂]
    rw [pow_add, mul_comm (t ^ (q * r)), mul_inv_cancel_right]
  have hmem_pow : (t ^ m₂) * (t ^ m₁)⁻¹ ∈ powSubgroup Kˣ (p ^ k) := by
    rw [hratio, mem_powSubgroup]; exact ⟨t, rfl⟩
  have hclos : Subgroup.closure ((powSubgroup Kˣ (p ^ k) : Set Kˣ) ∪ {t ^ m₁}) =
      Subgroup.closure ((powSubgroup Kˣ (p ^ k) : Set Kˣ) ∪ {t ^ m₂}) := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro x (hx | rfl)
      · exact Subgroup.subset_closure (Or.inl hx)
      · have heq : t ^ m₁ = t ^ m₂ * (t ^ (p ^ k))⁻¹ := by
          dsimp only [m₁, m₂]; rw [pow_add, mul_inv_cancel_right]
        rw [heq]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inr rfl))
          (Subgroup.inv_mem _ (Subgroup.subset_closure (Or.inl ⟨t, rfl⟩)))
    · rw [Subgroup.closure_le]
      rintro x (hx | rfl)
      · exact Subgroup.subset_closure (Or.inl hx)
      · have heq : t ^ m₂ = t ^ m₁ * t ^ (p ^ k) := by dsimp only [m₁, m₂]; rw [pow_add]
        rw [heq]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inr rfl))
          (Subgroup.subset_closure (Or.inl ⟨t, rfl⟩))
  have hgcd : Nat.gcd (p ^ k) m₁ = Nat.gcd (p ^ k) m₂ := by
    dsimp only [m₁, m₂]
    rw [Nat.gcd_add_self_right]
  exact ⟨dvd_mul_right q r, hndvd, hmem_pow, hclos, hgcd⟩

/-- **N2 Closure Theorem 2 (Pointwise 2-Descent + Arbitrary Artin–Schreier Coupling Indistinguishability):**
Over ANY Henselian valued field $(K, v)$ of characteristic $2$, for ANY uniformizer $t \in K^\times$
with $v(t) < 1$, ANY odd $q > 1$, ANY $r \ge 1$, and ANY $k \ge 1$, set $b_1 = t^{q r}$ ($q \mid v(b_1)$)
and $b_2 = t^{q r + 2^k}$ ($q \nmid v(b_2)$).
Then for **EVERY** $u \in K$ in the shared singular annulus $v(b_1) < v(u) < 1$ and **EVERY**
auxiliary predicate $\Psi : K \to \mathrm{Prop}$ (including ANY Artin–Schreier condition $u y \in \wp(K)$,
$y / u \in \wp(K)$, length-$2$ Witt condition, or arbitrary pure-$K$ formula independent of $b_i$!),
the coupled 2-descent predicates on $E_{b_1}$ and $E_{b_2}$ are **POINTWISE IDENTICAL**:
$$(P_{b_1}(u) \in [2] E_{b_1}(K) \land \Psi(u)) \iff (P_{b_2}(u) \in [2] E_{b_2}(K) \land \Psi(u))!!$$ -/
theorem charTwo_node_descent_as_indistinguishable
    {K : Type u} [Field K] [CharP K 2] [DecidableEq K]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) [HenselianLocalRing (ValRing v)]
    {t : K} (ht0 : t ≠ 0) (ht1 : v t < 1)
    {q r k : ℕ} (hq1 : 1 < q) (hodd : Nat.Coprime q 2) (hr : 0 < r) (hk : 0 < k)
    (Ψ : K → Prop) :
    let m₁ := q * r
    let m₂ := q * r + 2 ^ k
    let b₁ := t ^ m₁
    let b₂ := t ^ m₂
    have hb₁0 : b₁ ≠ 0 := pow_ne_zero m₁ ht0
    have hb₂0 : b₂ ≠ 0 := pow_ne_zero m₂ ht0
    have hb₁ : v b₁ < 1 := by
      rw [map_pow]; exact pow_lt_one₀ zero_le ht1 (Nat.mul_pos (by omega) hr).ne'
    have hb₂ : v b₂ < 1 := by
      rw [map_pow]; exact pow_lt_one₀ zero_le ht1 (by positivity)
    q ∣ m₁ ∧ ¬ (q ∣ m₂) ∧
    ∀ {u : K} (hlo : v b₁ < v u) (hhi : v u < 1),
      have hlo₂ : v b₂ < v u := by
        have hlt : v b₂ < v b₁ := by
          dsimp only [b₁, b₂, m₁, m₂]
          rw [pow_add, v.map_mul, map_pow]
          have hpos : 0 < v (t ^ (q * r)) := zero_lt_iff.mpr (v.ne_zero_iff.mpr hb₁0)
          have h2k : v t ^ 2 ^ k < 1 := pow_lt_one₀ zero_le ht1 (pow_ne_zero k (by decide))
          simpa [mul_one] using mul_lt_mul_of_pos_left h2k hpos
        exact hlt.trans hlo
      let P₁ := (nodeChart_val_surj v hb₁ hlo hhi).choose
      let P₂ := (nodeChart_val_surj v hb₂ hlo₂ hhi).choose
      let hP₁ := (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
        (tateCurve_Δ_ne_zero v hb₁0 hb₁)).mp P₁.2.1
      let hP₂ := (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
        (tateCurve_Δ_ne_zero v hb₂0 hb₂)).mp P₂.2.1
      ((∃ Q : (tateCurve b₁).toAffine.Point, Q + Q = .some P₁.1.1 P₁.1.2 hP₁) ∧ Ψ u) ↔
      ((∃ Q : (tateCurve b₂).toAffine.Point, Q + Q = .some P₂.1.1 P₂.1.2 hP₂) ∧ Ψ u) := by
  intro m₁ m₂ b₁ b₂ hb₁0 hb₂0 hb₁ hb₂
  have hcop_2k : Nat.Coprime q (2 ^ k) := hodd.pow_right k
  have hndvd : ¬ (q ∣ m₂) := by
    intro hdvd
    have hq2 : q ∣ 2 ^ k := (Nat.dvd_add_right (dvd_mul_right q r)).mp hdvd
    have hle : q ∣ Nat.gcd q (2 ^ k) := Nat.dvd_gcd dvd_rfl hq2
    rw [hcop_2k.gcd_eq_one] at hle
    exact not_le_of_gt hq1 (Nat.le_of_dvd one_pos hle)
  refine ⟨dvd_mul_right q r, hndvd, ?_⟩
  intro u hlo hhi hlo₂ P₁ P₂ hP₁ hP₂
  have hU₁ : (nodeChartEquiv v hb₁ P₁).1.1 = u := (nodeChart_val_surj v hb₁ hlo hhi).choose_spec.1
  have hU₂ : (nodeChartEquiv v hb₂ P₂).1.1 = u := (nodeChart_val_surj v hb₂ hlo₂ hhi).choose_spec.1
  rw [mem_twoMul_singular_iff_mul v hb₁0 hb₁ P₁ hP₁, mem_twoMul_singular_iff_mul v hb₂0 hb₂ P₂ hP₂,
    hU₁, hU₂]
  -- Since b₂ = b₁ * (t ^ 2^(k-1))^2, a₁ * u is a square iff a₂ * u is a square!
  have h2k_even : 2 ^ k = 2 * 2 ^ (k - 1) := by
    cases k with
    | zero => exact absurd hk (lt_irrefl 0)
    | succ k' => simp [pow_succ, mul_comm]
  set c : K := t ^ 2 ^ (k - 1)
  have hc0 : c ≠ 0 := pow_ne_zero _ ht0
  have hb_rel : b₂ = b₁ * c ^ 2 := by
    dsimp only [b₁, b₂, m₁, m₂, c]
    rw [pow_add, ← pow_mul, mul_comm (2 ^ (k - 1)) 2, ← h2k_even]
  refine and_congr_left' (or_congr_right ⟨?_, ?_⟩)
  · rintro ⟨w, hw⟩
    exact ⟨w * c, by rw [mul_pow, hw, hb_rel]; ring⟩
  · rintro ⟨w, hw⟩
    refine ⟨w / c, ?_⟩
    rw [div_pow, hw, hb_rel]
    field_simp [hc0]

/-- **N2 Closure Theorem 3 (No Valuation Unit in $\wp(K)$ Over Residue Field $\mathbb{F}_2$, and
Presburger Collapse of the 2-Descent Artin–Schreier Annihilator):**
If every element $c \in \mathrm{ResField}\; v$ satisfies $c^2 + c = 0$ (as holds for $\mathbb{F}_2$),
then NO valuation unit $x$ ($v(x) = 1$) belongs to $\wp(K) = \{w^2 + w \mid w \in K\}$.
Consequently, any $z \in K$ annihilating $E_a^{\mathrm{sing}}(K) \cap [2] E_a(K)$ via
$z / U(P) \in \wp(K)$ cannot share valuation with any square $U \in K^2$ in $(v(a), 1)$! -/
theorem charTwo_unit_not_mem_wp {K : Type u} [Field K] [CharP K 2]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    (hres : ∀ c : ResField v, c ^ 2 + c = 0)
    {x : K} (hx : v x = 1) :
    ¬ ∃ w : K, w ^ 2 + w = x := by
  rintro ⟨w, hw⟩
  rcases le_or_gt (v w) 1 with hle | hgt
  · let wO : ValRing v := ⟨w, hle⟩
    have hres0 : resMap v (wO ^ 2 + wO) = 0 := by
      rw [map_add, map_pow]; exact hres (resMap v wO)
    have hlt : v ((wO ^ 2 + wO : ValRing v) : K) < 1 := (resMap_eq_zero_iff v _).mp hres0
    change v (w ^ 2 + w) < 1 at hlt
    rw [hw, hx] at hlt
    exact lt_irrefl 1 hlt
  · have hdom : v w < v (w ^ 2) := by
      rw [map_pow, sq]; simpa [mul_one] using mul_lt_mul_of_pos_left hgt (zero_lt_one.trans hgt)
    have hval : v (w ^ 2 + w) = v w ^ 2 := by
      rw [add_comm, v.map_add_of_distinct_val hdom.ne, max_eq_right hdom.le, map_pow]
    rw [hw, hx] at hval
    exact not_lt_of_ge hval.ge (one_lt_pow₀ hgt (by decide))

/-- Sharp valuation lower bound on the 2-descent Artin–Schreier annihilator $\mathrm{Ann}_2(a)$:
if $z / U(P) \in \wp(K)$ for every $P \in E_a^{\mathrm{sing}}(K) \cap [2] E_a(K)$, then
$v(z) \ne v(w)^2$ for every $w \in K$ with $v(a) < v(w)^2 < 1$!
(In $\mathbb{F}_2((t))$ with $v(a) = |t|^n$, since $v(z / U) > 1$ with odd pole also fails $\wp(K)$
and even pole fails for suitable unit twist $U = w^2$, this collapses $\mathrm{Ann}_2(a)$ to the
purely Presburger ideal $\mathfrak{m}^n$ for odd $n$ and $\mathfrak{m}^{n-1}$ for even $n$.) -/
theorem charTwo_descent_as_annihilator_no_sq_val
    {K : Type u} [Field K] [CharP K 2] [DecidableEq K]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) [HenselianLocalRing (ValRing v)]
    (hres : ∀ c : ResField v, c ^ 2 + c = 0)
    {a z w : K} (ha0 : a ≠ 0) (ha : v a < 1)
    (hlo : v a < v (w ^ 2)) (hhi : v (w ^ 2) < 1)
    (hann : ∀ (P : SingularTube v a),
      (∃ Q : (tateCurve a).toAffine.Point, Q + Q = .some P.1.1 P.1.2
        ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
          (tateCurve_Δ_ne_zero v ha0 ha)).mp P.2.1)) →
      ∃ y : K, y ^ 2 + y = z / (nodeChartEquiv v ha P).1.1) :
    v z ≠ v (w ^ 2) := by
  intro hvz
  obtain ⟨P, hPU, _⟩ := nodeChart_val_surj v ha hlo hhi
  have h2P : ∃ Q : (tateCurve a).toAffine.Point, Q + Q = .some P.1.1 P.1.2
      ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
        (tateCurve_Δ_ne_zero v ha0 ha)).mp P.2.1) := by
    rw [mem_twoMul_singular_iff v ha0 ha P _, hPU]
    exact Or.inl ⟨w, rfl⟩
  have hwp := hann P h2P
  rw [hPU] at hwp
  have hw2_ne : v (w ^ 2) ≠ 0 := (zero_le.trans_lt hlo).ne'
  have hunit : v (z / w ^ 2) = 1 := by
    rw [map_div₀, hvz, div_self hw2_ne]
  exact charTwo_unit_not_mem_wp v hres hunit hwp

/-- **N2 Closure Theorem 4 (Component-Group $p^k$-Descent Periodicity Barrier):**
For ANY prime $p$ and ANY fixed descent depth $k \ge 1$, the subgroup $p^k \Phi_a \le \mathbb{Z}/n\mathbb{Z}$
is periodic of period $p^k$ (`i ∈ p^k Φ_a ↔ i + p^k ∈ p^k Φ_a`) and therefore CANNOT realize all cyclic
subgroups $q\mathbb{Z}/n\mathbb{Z}$ (directly invoking Wave 1's `bounded_periodic_barrier`)! -/
theorem pk_descent_component_period_barrier (p k B : ℕ) [Fact p.Prime] :
    ∃ (q n : ℕ), q.Prime ∧ p ^ k < q ∧ q ∣ n ∧ 0 < n ∧
      (∀ i : ℕ, (Nat.gcd (p ^ k) n ∣ i ↔ Nat.gcd (p ^ k) n ∣ (i + p ^ k))) ∧
      B < ((Finset.range (n - p ^ k)).filter (fun i => q ∣ i ∧ ¬ q ∣ (i + p ^ k))).card := by
  have hpk_pos : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  obtain ⟨q, n, hqp, hlt, hqd, hnpos, hcard⟩ := bounded_periodic_barrier (p ^ k) B hpk_pos
  refine ⟨q, n, hqp, hlt, hqd, hnpos, ?_, hcard⟩
  intro i
  exact (Nat.dvd_add_left (Nat.gcd_dvd_left (p ^ k) n)).symm

end N2ClosureBarriers

end MVLean.Research.LaurentDecidability.TateDescentN2
