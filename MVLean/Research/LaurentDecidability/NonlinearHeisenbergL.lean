import MVLean.Research.LaurentDecidability.HeisenbergPerfectR1

/-!
# Nonlinear Uncollapsed Heisenberg Systems & Coupled Curves Over Perfect Rank-1 $(L, v)$

This module formalizes **Wave 5 — Probe 1** on the make-or-break boundary for valuation-stratified
quantifier elimination over perfect rank-1 Henselian char-$p$ valued fields $(L, v)$ (such as
$L = \widehat{\mathbb{F}_q((t))^{\mathrm{perf}}}$ and $\mathbb{F}_q((t))^{\mathrm{perf}}$):
the non-abelian Heisenberg system on open balls $x \in B^\circ(x_0, r) \subset L$,
$$z_1^p - z_1 = f_1(x) - \alpha, \qquad z_{2,i}^p - z_{2,i} = z_1 f_{2,i}(x) + f_{3,i}(x) - \beta_i$$
across all three regimes (uncollapsed nonlinear $f_1$, exact critical boundary $r = \rho(f_1)$,
and coupled multi-row / coupled curve systems):

1. **Section 1 — Exact Non-Abelian Heisenberg–Leibniz Reduction & Uncollapsed Joint $(\alpha, \beta)$
   Non-Affineness:**
   - `heisenberg_leibniz_identity` & `heisenberg_frobenius_peel_iter`: exact characteristic-$p$
     operator identity $\wp(\gamma z) = \gamma^p \wp(z) + \wp(\gamma) z$ and $N$-step Frobenius
     peeling of $z_1 b + c$.
   - `heisenberg_pos_val_f2_coupled_exact_affine`: for ANY polynomial $f_1$ (arbitrary degree,
     collapsed or uncollapsed, NO Hensel root hypothesis beyond $\mathfrak{m}_L \subseteq \wp(L)$),
     ANY $m$ coupled Row-2 equations whose $f_{2,i}$ have uniform positive valuation $\ge \delta > 0$
     on $B^\circ(x_0, r)$, and ANY fixed $\alpha \in L$, finite Frobenius peeling eliminates $z_1$
     completely, reducing the non-abelian system **100% equivalently** to an $(m + 1)$-row abelian
     coupled $W_1$ polynomial system whose joint image is an **exact affine $\mathbb{F}_p$-subspace**.
   - `uncollapsed_nonlinear_heisenberg_joint_jump`: for ANY prime $p$, ANY $d \ge 2$ with $p \nmid d$,
     and ANY $r < 0$, the uncollapsed nonlinear system $\wp(z_1) = x^d - \alpha$,
     $\wp(z_2) = z_1(x - x^p) - x^{d+p} - \beta$ on $B^\circ(0, r)$ collapses to the singleton
     $\{[0]\}$ at $\alpha = 0$ yet jumps to ALL of $L / \wp(L)$ at $\alpha = 1$, proving failure of
     joint $(\alpha, \beta)$ affineness even in the uncollapsed nonlinear regime!

2. **Section 2 — General Chord-Newton Hensel–Puiseux & Gauss-Norm Engine (Regimes 1 & 3A):**
   Under the standard Hensel simple-root property `HasHenselSimpleRoot v` (together with
   $\mathfrak{m}_L \subseteq \wp(L)$ and nontrivial rank-1 valuation):
   - `chord_newton_uniform_contraction`: uniform polynomial Chord-Newton approximation
     $W_K(\Delta) \in L[\Delta]$ to the curve $\wp(z_1) = f_1(x) - \alpha$ with arbitrary
     non-$d$-th-power leading coefficient $a_d \in L^\times$ (via $p e = 1 + m d$,
     $Z_0 = a_d^m u_0^p$, $\hat{z}_1 = z_{1,\alpha} + a_d^e (u_0 + \Delta)^d$) and arbitrary
     $\alpha \in L$ (shallow or arbitrarily deep!).
   - `uncollapsed_nonlinear_heisenberg_surjective` (**Regime 1A Flagship**): for ANY polynomial $f_1$
     with minimal Newton-polygon edge $a_d Z^d$ ($p \nmid d$, arbitrary non-$d$-th-power $a_d$,
     $\mu_1(r) < 0$), ANY nonzero polynomial $f_2$ with $\mu_1(r)/p + \nu_2(r) < 0$, $f_3 = 0$, and
     ANY $\alpha$ with $v(\alpha - f_1(x_0)) > \mu_1(r)$, the open-ball $\beta$-image is **ALL of
     $L / \wp(L)$**!
   - `uncollapsed_nonlinear_const_f2_deep_alpha_surjective` (**Regime 1B Flagship**): for constant
     $f_2 = c \neq 0$ with $\mu_1(r)/p + v(c) < 0$ and $f_3 = 0$, full $L / \wp(L)$ surjectivity
     holds for **LITERALLY EVERY $\alpha \in L$** (arbitrarily deep $v(\alpha) \ll \mu_1(r)$)!
   - `coupled_nonlinear_curve_and_W1_surjective` (**Regime 3A Flagship**): for ALL primes $p$, ALL
     $d \ge 2$ with $p \nmid d$, ALL $a \in L^\times$, and ALL $r < 0$ with $v(a) + (d - 1) r < 0$,
     the coupled nonlinear Heisenberg + $W_1$ system $\wp(z_1) = a x^d$, $\wp(z_2) = z_1 x - \beta$,
     $\wp(w) = x - \gamma$ is **simultaneously surjective onto ALL of $(L / \wp(L))^2$** on
     $B^\circ(0, r)$!

3. **Section 3 — Multi-Row Finite Union of $\le p$ Affine Subspaces, Open-Ball Coupled Non-Affineness
   (Regime 3B), and Closed-Ball Critical Boundary Non-Affineness (Regime 2):**
   - `perfect_collapsed_f1_coupled_finite_union_affine`: for ANY collapsed $f_1$ and ANY $m \ge 1$
     coupled Row-2 equations at fixed $\alpha$, the exact joint image in $(L / \wp(L))^m$ is either
     $\emptyset$ or a **finite union of at most $p$ affine $\mathbb{F}_p$-subspaces**
     $\bigcup_{k \in \mathbb{F}_p} A_k$.
   - `fixed_alpha_open_ball_coupled_non_affine` (**Regime 3B Flagship Counterexample**): for ALL
     primes $p \ge 2$ and fixed $\alpha = 0$ on the open ball $B^\circ(0, v(\pi)/2)$, the $m = 2$
     system $\wp(z_1) = x^2$, $\wp(z_{2,1}) = z_1(\pi^{-1} x) - \beta_1$,
     $\wp(z_{2,2}) = \pi^{-1} x - \beta_2$ has exact joint image
     $\bigcup_{k \in \mathbb{F}_p} \{(k\gamma, \gamma)\}$, which is strictly **non-affine** whenever
     $\dim_{\mathbb{F}_p}(L / \wp(L)) \ge 2$.
   - `closed_ball_critical_boundary_non_affine` (**Regime 2 Flagship Counterexample**): for ALL odd
     primes $p \ge 3$ and residue field $\mathbb{F}_p$, at the exact critical boundary
     $r = \rho(X^2) = 0$ with fixed $\alpha = 1$, $\wp(z_1) = x^2 - 1$, $\wp(z_{2,1}) = z_1 - \beta_1$,
     $\wp(z_{2,2}) = z_1 x - \beta_2$ is **empty** on the open ball $B^\circ(0, 0)$ yet produces a
     strictly **non-affine union of $2$ lines** on the closed ball $\bar{B}(0, 0)$!
-/

noncomputable section

namespace MVLean.Research.LaurentDecidability.NonlinearHeisenbergL

open MVLean.Research.LaurentDecidability.CoupledAS
open MVLean.Research.LaurentDecidability.BoundedASOverR1
open MVLean.Research.LaurentDecidability.HeisenbergPerfectR1
open Polynomial Finset

/-! ## Section 1: Exact Non-Abelian Heisenberg–Leibniz Reduction & Joint $(\alpha, \beta)$ Jump -/

section HeisenbergLeibnizAndReduction

variable {R : Type*} [CommRing R]
variable (p : ℕ) [Fact p.Prime] [CharP R p]

omit [Fact p.Prime] [CharP R p] in
/-- **Exact Non-Abelian Heisenberg–Leibniz Identity:**
Over any commutative ring of prime characteristic $p$,
$$\wp(\gamma z) = \gamma^p \wp(z) + \wp(\gamma) z.$$ -/
theorem heisenberg_leibniz_identity (γ z : R) :
    wp p (γ * z) = γ ^ p * wp p z + wp p γ * z := by
  unfold wp
  rw [mul_pow]
  ring

/-- **$N$-Step Frobenius Peeling Identity:**
If $\wp(z) = A$, then for any $b \in R$ and $N \in \mathbb{N}$, setting
$S_N = \sum_{j=0}^{N-1} b^{p^j}$ yields
$$\wp(z S_N) = z (b^{p^N} - b) + A \sum_{j=0}^{N-1} b^{p^{j+1}}.$$ -/
theorem heisenberg_frobenius_peel_iter {z A : R} (hwp : wp p z = A) (b : R) (N : ℕ) :
    wp p (z * ∑ j ∈ Finset.range N, b ^ (p ^ j)) =
      z * (b ^ (p ^ N) - b) + A * ∑ j ∈ Finset.range N, b ^ (p ^ (j + 1)) := by
  induction N with
  | zero =>
    simp [wp_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, wp_add, ih, Finset.sum_range_succ]
    have hstep : wp p (z * b ^ (p ^ k)) =
        b ^ (p ^ (k + 1)) * A + (b ^ (p ^ (k + 1)) - b ^ (p ^ k)) * z := by
      rw [mul_comm, heisenberg_leibniz_identity p (b ^ (p ^ k)) z, hwp]
      unfold wp
      rw [← pow_mul, ← pow_succ]
    rw [hstep]
    ring

/-- Artin–Schreier equivalence form of $N$-step Frobenius peeling:
if $\wp(z) = A$, then for every $b, c \in R$ and $N \in \mathbb{N}$,
$$z b + c \;\equiv\; z b^{p^N} + c + A \sum_{j=0}^{N-1} b^{p^{j+1}} \pmod{\wp(R)}.$$ -/
theorem heisenberg_frobenius_peel_asEq {z A : R} (hwp : wp p z = A) (b c : R) (N : ℕ) :
    ASEq p (z * b + c)
      (z * b ^ (p ^ N) + c + A * ∑ j ∈ Finset.range N, b ^ (p ^ (j + 1))) := by
  apply asEq_symm p
  refine ⟨z * ∑ j ∈ Finset.range N, b ^ (p ^ j), ?_⟩
  rw [heisenberg_frobenius_peel_iter p hwp b N]
  ring

end HeisenbergLeibnizAndReduction

section PositiveValF2Elimination

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p]

omit [CharP L p] in
/-- For any $B \ge 0$, if $\wp(z)$ has valuation $\ge -B$, then $z$ itself has valuation $\ge -B$. -/
theorem hasValGe_of_wp_hasValGe_neg {z : L} {B : ℝ} (hB : 0 ≤ B)
    (hwp : HasValGe v (wp p z) (-B)) : HasValGe v z (-B) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  by_cases hz : z = 0
  · exact Or.inl hz
  · right
    by_contra hlt; push Not at hlt
    have hz_neg : addVal v z < 0 := by linarith
    have hpow_lt : addVal v (z ^ p) < addVal v (-z) := by
      rw [addVal_neg, addVal_pow v hz p]; nlinarith
    have ⟨hne, hval⟩ := addVal_add_eq_left v (pow_ne_zero p hz) (neg_ne_zero.mpr hz) hpow_lt
    have heq : wp p z = z ^ p + (-z) := by unfold wp; ring
    rw [heq] at hwp
    rcases hwp with h0 | hge
    · exact hne h0
    · rw [hval, addVal_pow v hz p] at hge
      nlinarith

/-- Pointwise elimination of $z_1$: if $\wp(z) = A$, $v(z) \ge -B$, $v(b) \ge \delta > 0$,
and $B < p^N \delta$, then $z b + c \equiv c + A \sum_{j=0}^{N-1} b^{p^{j+1}} \pmod{\wp(L)}$. -/
theorem heisenberg_pos_val_f2_eliminates_z1
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    {z A b c : L} {B δ : ℝ} {N : ℕ}
    (hwp : wp p z = A) (hz : HasValGe v z (-B)) (hb : HasValGe v b δ)
    (hN : B < (p : ℝ) ^ N * δ) :
    ASEq p (z * b + c) (c + A * ∑ j ∈ Finset.range N, b ^ (p ^ (j + 1))) := by
  have h1 := heisenberg_frobenius_peel_asEq p hwp b c N
  have hrem : HasValGt v (z * b ^ (p ^ N)) 0 := by
    have hpow : HasValGe v (b ^ (p ^ N)) ((p : ℝ) ^ N * δ) := by
      simpa [Nat.cast_pow] using CoupledAS.hasValGe_pow v hb (p ^ N)
    have hmul := CoupledAS.hasValGe_mul v hz hpow
    exact hasValGt_zero_of_hasValGe_pos v (by linarith) hmul
  have hrem_wp : InWP p (z * b ^ (p ^ N)) :=
    hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr hrem)
  have h2 : ASEq p (z * b ^ (p ^ N) + c + A * ∑ j ∈ Finset.range N, b ^ (p ^ (j + 1)))
      (c + A * ∑ j ∈ Finset.range N, b ^ (p ^ (j + 1))) := by
    rw [ASEq]
    have hsub : (z * b ^ (p ^ N) + c + A * ∑ j ∈ Finset.range N, b ^ (p ^ (j + 1))) -
        (c + A * ∑ j ∈ Finset.range N, b ^ (p ^ (j + 1))) = z * b ^ (p ^ N) := by ring
    rwa [hsub]
  exact asEq_trans p h1 h2

/-- **THEOREM 1A (Unconditional Positive-Valuation $f_2$ Elimination for Arbitrary-Degree $f_1$
& $m$ Coupled Rows):**
Over ANY perfect rank-1 char-$p$ valued field $(L, v)$ with $\mathfrak{m}_L \subseteq \wp(L)$ and
nontrivial valuation, let $f_1 \in L[X]$ be ANY polynomial (arbitrary degree, collapsed OR
uncollapsed — NO Hensel simple-root hypothesis needed!), and let $f_{2,i}, f_{3,i} \in L[X]$
($i \in \mathrm{Fin}\,m$) be $m$ coupled Row-2 polynomials such that every $f_{2,i}$ has uniform
positive valuation $\ge \delta > 0$ on $B^\circ(x_0, r)$. Then for ANY fixed $\alpha \in L$, there
exists an explicit $N \in \mathbb{N}$ such that the pure polynomial $(m + 1)$-tuple
$$G_0 = f_1, \qquad G_{i+1} = f_{3,i} + (f_1 - C(\alpha)) \sum_{j=0}^{N-1} f_{2,i}^{p^{j+1}}$$
is **100% equivalent** to the non-abelian Heisenberg system on $B^\circ(x_0, r)$, and hence the
fixed-$\alpha$ joint $(\beta_1, \dots, \beta_m)$-image is an **exact affine $\mathbb{F}_p$-subspace**
of $(L / \wp(L))^m$! -/
theorem heisenberg_pos_val_f2_coupled_exact_affine [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (f₁ : Polynomial L) {m : ℕ} (f₂ f₃ : Fin m → Polynomial L)
    (x₀ : L) (r δ : ℝ) (hδ : 0 < δ)
    (hf₂_pos : ∀ i : Fin m, ∀ x : L, HasValGt v (x - x₀) r → HasValGe v ((f₂ i).eval x) δ)
    (α : L) :
    ∃ (N : ℕ) (G : Fin (m + 1) → Polynomial L),
      G 0 = f₁ ∧
      (∀ i : Fin m, G i.succ =
        f₃ i + (f₁ - Polynomial.C α) * ∑ j ∈ Finset.range N, (f₂ i) ^ (p ^ (j + 1))) ∧
      ∀ β : Fin m → L,
        let γ : Fin (m + 1) → L := Fin.cons α β
        (∃ x z₁ : L, HasValGt v (x - x₀) r ∧ wp p z₁ = f₁.eval x - α ∧
          ∀ i : Fin m, ASEq p (z₁ * (f₂ i).eval x + (f₃ i).eval x) (β i)) ↔
        (∀ c ∈ collapsedSubspace v p (fun k => shiftPoly (G k) x₀) r,
          ASEq p (∑ k : Fin (m + 1), zcast p (c k) * (G k).eval x₀)
                 (∑ k : Fin (m + 1), zcast p (c k) * γ k)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  obtain ⟨C₁, hC₁⟩ := exists_poly_val_lower_bound v (shiftPoly (f₁ - Polynomial.C α) x₀) r
  let B : ℝ := max 0 (-C₁)
  have hB0 : 0 ≤ B := le_max_left _ _
  have hB_le : -B ≤ C₁ := by
    have h := le_max_right (0 : ℝ) (-C₁)
    dsimp only [B]; linarith
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (B / δ)
  have hN : B < (p : ℝ) ^ N * δ := by
    have h1 : B < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN_gt
    have h2 : (N : ℝ) ≤ (p : ℝ) ^ N := by
      have hnat : N ≤ p ^ N := le_trans (Nat.lt_two_pow_self (n := N)).le
        (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le N)
      exact_mod_cast hnat
    nlinarith
  let G : Fin (m + 1) → Polynomial L :=
    Fin.cons f₁ (fun i =>
      f₃ i + (f₁ - Polynomial.C α) * ∑ j ∈ Finset.range N, (f₂ i) ^ (p ^ (j + 1)))
  have hG0 : G 0 = f₁ := rfl
  have hGsucc (i : Fin m) : G i.succ =
      f₃ i + (f₁ - Polynomial.C α) * ∑ j ∈ Finset.range N, (f₂ i) ^ (p ^ (j + 1)) := rfl
  refine ⟨N, G, hG0, hGsucc, fun β => ?_⟩
  let γ : Fin (m + 1) → L := Fin.cons α β
  have hequiv :
      (∃ x z₁ : L, HasValGt v (x - x₀) r ∧ wp p z₁ = f₁.eval x - α ∧
        ∀ i : Fin m, ASEq p (z₁ * (f₂ i).eval x + (f₃ i).eval x) (β i)) ↔
      (∃ x : L, HasValGt v (x - x₀) r ∧ ∀ k : Fin (m + 1), ASEq p ((G k).eval x) (γ k)) := by
    constructor
    · rintro ⟨x, z₁, hx, hwp1, hrow2⟩
      refine ⟨x, hx, fun k => ?_⟩
      refine Fin.cases ?_ ?_ k
      · change ASEq p (f₁.eval x) α
        exact ⟨z₁, hwp1⟩
      · intro i
        change ASEq p ((G i.succ).eval x) (β i)
        have hA_ge : HasValGe v (f₁.eval x - α) (-B) := by
          have hx_ge : HasValGe v (x - x₀) r := hasValGt_imp_hasValGe v hx
          have hev := hC₁ (x - x₀) hx_ge
          have hrew : (shiftPoly (f₁ - Polynomial.C α) x₀).eval (x - x₀) = f₁.eval x - α := by
            rw [shiftPoly_eval]; simp [add_sub_cancel]
          rw [hrew] at hev
          exact CoupledAS.hasValGe_mono v hB_le hev
        have hz₁_ge : HasValGe v z₁ (-B) :=
          hasValGe_of_wp_hasValGe_neg v p hB0 (by rwa [hwp1])
        have helim := heisenberg_pos_val_f2_eliminates_z1 v p hHensel hwp1 hz₁_ge
          (hf₂_pos i x hx) hN (c := (f₃ i).eval x)
        have hGev : (G i.succ).eval x =
            (f₃ i).eval x + (f₁.eval x - α) * ∑ j ∈ Finset.range N, ((f₂ i).eval x) ^ (p ^ (j + 1)) := by
          rw [hGsucc, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
            Polynomial.eval_C]
          congr 2
          change (Polynomial.evalRingHom x) (∑ j ∈ Finset.range N, (f₂ i) ^ (p ^ (j + 1))) = _
          rw [map_sum]
          simp
        rw [hGev]
        exact asEq_trans p (asEq_symm p helim) (hrow2 i)
    · rintro ⟨x, hx, hGsol⟩
      have h0 : ASEq p (f₁.eval x) α := hGsol 0
      obtain ⟨z₁, hwp1⟩ := h0
      refine ⟨x, z₁, hx, hwp1, fun i => ?_⟩
      have hA_ge : HasValGe v (f₁.eval x - α) (-B) := by
        have hx_ge : HasValGe v (x - x₀) r := hasValGt_imp_hasValGe v hx
        have hev := hC₁ (x - x₀) hx_ge
        have hrew : (shiftPoly (f₁ - Polynomial.C α) x₀).eval (x - x₀) = f₁.eval x - α := by
          rw [shiftPoly_eval]; simp [add_sub_cancel]
        rw [hrew] at hev
        exact CoupledAS.hasValGe_mono v hB_le hev
      have hz₁_ge : HasValGe v z₁ (-B) :=
        hasValGe_of_wp_hasValGe_neg v p hB0 (by rwa [hwp1])
      have helim := heisenberg_pos_val_f2_eliminates_z1 v p hHensel hwp1 hz₁_ge
        (hf₂_pos i x hx) hN (c := (f₃ i).eval x)
      have hGev : (G i.succ).eval x =
          (f₃ i).eval x + (f₁.eval x - α) * ∑ j ∈ Finset.range N, ((f₂ i).eval x) ^ (p ^ (j + 1)) := by
        rw [hGsucc, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_C]
        congr 2
        change (Polynomial.evalRingHom x) (∑ j ∈ Finset.range N, (f₂ i) ^ (p ^ (j + 1))) = _
        rw [map_sum]
        simp
      have hi : ASEq p ((G i.succ).eval x) (β i) := hGsol i.succ
      rw [hGev] at hi
      exact asEq_trans p helim hi
  exact hequiv.trans (exact_coupled_AS_image v p hHensel hNontriv G x₀ r γ)

/-- **THEOREM 1B (Uncollapsed Nonlinear Joint $(\alpha, \beta)$ Failure of Affineness &
Fiber Jump From Singleton to Full $L / \wp(L)$):**
For ANY prime $p$, ANY degree $d \ge 2$ with $p \nmid d$, and ANY open ball radius $r < 0$,
consider the uncollapsed nonlinear Heisenberg system
$$z_1^p - z_1 = x^d - \alpha, \qquad z_2^p - z_2 = z_1 (x - x^p) - x^{d + p} - \beta \qquad (x \in B^\circ(0, r)).$$
1. Row 1 ($f_1(X) = X^d$) is **strictly uncollapsed** at $r$.
2. For $\alpha = 0$, the $\beta$-image collapses to the exact singleton $\{[0]\}$ (`Solvable 0 β ↔ InWP p β`).
3. For $\alpha = 1$, the $\beta$-image jumps to **ALL of $L / \wp(L)$** (`∀ β, Solvable 1 β`).
4. Consequently, for ANY $\beta_0 \notin \wp(L)$, `(0, 0), (1, 0), (1, β₀)` are all solvable while
   `(0, β₀) = (0, 0) + (1, β₀) - (1, 0)` is NOT solvable! -/
theorem uncollapsed_nonlinear_heisenberg_joint_jump [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {d : ℕ} (hd2 : 2 ≤ d) (hnd : ¬ p ∣ d) {r : ℝ} (hr : r < 0) :
    let Solvable : L → L → Prop := fun α β =>
      ∃ x z₁ : L, HasValGt v x r ∧ wp p z₁ = x ^ d - α ∧
        ASEq p (z₁ * (x - x ^ p) - x ^ (d + p)) β
    (¬ IsCollapsedAt v p (Polynomial.X ^ d : Polynomial L) r) ∧
    (∀ β : L, Solvable 0 β ↔ InWP p β) ∧
    (∀ β : L, Solvable 1 β) ∧
    (∀ β₀ : L, ¬ InWP p β₀ →
      Solvable 0 0 ∧ Solvable 1 0 ∧ Solvable 1 β₀ ∧ ¬ Solvable 0 β₀) := by
  intro Solvable
  have hd1 : 1 ≤ d := by omega
  have huncol : ¬ IsCollapsedAt v p (Polynomial.X ^ d : Polynomial L) r := by
    intro hcol
    have h := hcol d hd1 hnd
    have hred : (asReduce p (Polynomial.X ^ d : Polynomial L)).coeff d = 1 := by
      rw [← Polynomial.monomial_one_right_eq_X_pow, asReduce_monomial, splitP_of_not_dvd p hnd,
        frobInv_zero, Polynomial.coeff_monomial_same]
    rw [hred] at h
    have hval := h.resolve_left one_ne_zero
    rw [addVal_one] at hval
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    nlinarith
  -- Key Leibniz identity: if `wp p z₁ = x^d - α`, then
  -- `ASEq p (z₁ * (x - x^p) - x^(d + p)) (-α * x^p)`!
  have hleib : ∀ (α x z₁ : L), wp p z₁ = x ^ d - α →
      ASEq p (z₁ * (x - x ^ p) - x ^ (d + p)) (-(α * x ^ p)) := by
    intro α x z₁ hwp1
    apply asEq_symm p
    refine ⟨x * z₁, ?_⟩
    rw [heisenberg_leibniz_identity p x z₁, hwp1]
    unfold wp
    rw [pow_add]
    ring
  have hfiber0 : ∀ β : L, Solvable 0 β ↔ InWP p β := by
    intro β
    constructor
    · rintro ⟨x, z₁, _, hwp1, hrow2⟩
      have hl := hleib 0 x z₁ hwp1
      rw [zero_mul, neg_zero] at hl
      have h0β : ASEq p 0 β := asEq_trans p (asEq_symm p hl) hrow2
      rw [ASEq, zero_sub] at h0β
      simpa using inWP_neg p h0β
    · intro hβ
      refine ⟨0, 0, Or.inl rfl, ?_, ?_⟩
      · rw [wp_zero, zero_pow (by omega), sub_zero]
      · rw [zero_pow (Fact.out : p.Prime).ne_zero, zero_pow (by omega), sub_self, mul_zero,
          sub_self, ASEq, zero_sub]
        exact inWP_neg p hβ
  have hfiber1 : ∀ β : L, Solvable 1 β := by
    intro β
    let F : Fin 2 → Polynomial L := ![Polynomial.X ^ d, -Polynomial.X]
    have hbot : collapsedSubspace v p (fun i => shiftPoly (F i) 0) r = ⊥ := by
      have hshift0 : (fun i : Fin 2 => shiftPoly (F i) 0) = F := by
        funext i; unfold shiftPoly; simp
      rw [hshift0, Submodule.eq_bot_iff]
      intro c hc
      have hcomb : linComb p F c =
          Polynomial.C (zcast p (c 0) : L) * Polynomial.X ^ d -
          Polynomial.C (zcast p (c 1) : L) * Polynomial.X := by
        unfold linComb
        rw [Fin.sum_univ_two]
        simp [F, sub_eq_add_neg]
      have hred : asReduce p (linComb p F c) =
          Polynomial.monomial d (zcast p (c 0) : L) -
          Polynomial.monomial 1 (zcast p (c 1) : L) := by
        rw [hcomb, asReduce_sub, Polynomial.C_mul_X_pow_eq_monomial, asReduce_monomial,
          splitP_of_not_dvd p hnd, frobInv_zero]
        have hX : Polynomial.C (zcast p (c 1) : L) * Polynomial.X =
            Polynomial.monomial 1 (zcast p (c 1) : L) := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_one]
        rw [hX, asReduce_monomial,
          splitP_of_not_dvd p (Nat.Prime.not_dvd_one (Fact.out : p.Prime)), frobInv_zero]
      have hc0 : c 0 = 0 := by
        by_contra hne
        have hcol_d := hc d hd1 hnd
        rw [hred, Polynomial.coeff_sub, Polynomial.coeff_monomial_same,
          Polynomial.coeff_monomial, Finsupp.single_apply,
          ite_eq_right_iff.mpr (fun h => absurd h (by omega)), sub_zero] at hcol_d
        have hz_ne : (zcast p (c 0) : L) ≠ 0 := fun hz =>
          hne ((ZMod.castHom (dvd_refl p) L).injective (by simpa [zcast] using hz))
        have hval := hcol_d.resolve_left hz_ne
        rw [addVal_zcast v p hne] at hval
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        nlinarith
      have hc1 : c 1 = 0 := by
        by_contra hne
        have hcol_1 := hc 1 le_rfl (Nat.Prime.not_dvd_one (Fact.out : p.Prime))
        rw [hred, Polynomial.coeff_sub, Polynomial.coeff_monomial_same,
          Polynomial.coeff_monomial, Finsupp.single_apply,
          ite_eq_right_iff.mpr (fun h => absurd h (by omega)), zero_sub] at hcol_1
        have hz_ne : -(zcast p (c 1) : L) ≠ 0 := neg_ne_zero.mpr (fun hz =>
          hne ((ZMod.castHom (dvd_refl p) L).injective (by simpa [zcast] using hz)))
        have hval := hcol_1.resolve_left hz_ne
        rw [addVal_neg, addVal_zcast v p hne] at hval
        push_cast at hval
        linarith
      funext i; fin_cases i
      · exact hc0
      · exact hc1
    obtain ⟨x, hx_gt, hsol⟩ :=
      nonresonant_coupled_AS_surjective v p hHensel hNontriv F 0 r hbot ![1, β]
    rw [sub_zero] at hx_gt
    have h0 : ASEq p (x ^ d) 1 := by simpa [F] using hsol 0
    have h1 : ASEq p (-x) β := by simpa [F] using hsol 1
    obtain ⟨z₁, hwp1⟩ := h0
    refine ⟨x, z₁, hx_gt, hwp1, ?_⟩
    have hl := hleib 1 x z₁ hwp1
    rw [one_mul] at hl
    have hpow_neg : ASEq p (-(x ^ p)) (-x) := by
      have h := asEq_pow_p p x
      have hneg := asEq_zcast_mul p (-1 : ZMod p) h
      simpa [zcast_neg, zcast_one] using hneg
    exact asEq_trans p hl (asEq_trans p hpow_neg h1)
  refine ⟨huncol, hfiber0, hfiber1, fun β₀ hβ₀ => ?_⟩
  exact ⟨(hfiber0 0).mpr (inWP_zero p), hfiber1 0, hfiber1 β₀, fun h => hβ₀ ((hfiber0 β₀).mp h)⟩

end PositiveValF2Elimination

/-! ## Section 2: General Chord-Newton Hensel–Puiseux & Gauss-Norm Engine (Regimes 1 & 3A) -/

section ChordNewtonHensel

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p]

/-- **Standard Hensel Simple-Root Axiom** for a rank-1 valued field `(L, v)`:
any integral polynomial `F ∈ 𝒪_L[W]` with a simple root mod `𝔪_L` at `w₀ ∈ 𝒪_L`
(`v(F(w₀)) > 0`, `v(F'(w₀)) = 0`) lifts to a root `w ∈ L` with `v(w - w₀) > 0`. -/
def HasHenselSimpleRoot : Prop :=
  ∀ (F : Polynomial L) (w₀ : L),
    (∀ j : ℕ, HasValGe v (F.coeff j) 0) →
    HasValGe v w₀ 0 →
    HasValGt v (F.eval w₀) 0 →
    (F.derivative.eval w₀ ≠ 0 ∧ addVal v (F.derivative.eval w₀) = 0) →
    ∃ w : L, F.eval w = 0 ∧ HasValGt v (w - w₀) 0

/-- **Gauss-Norm Lower Bound** on `Polynomial L`:
`HasGaussBound v P ρ M` means `∀ n, HasValGe v (P.coeff n) (M - n * ρ)`. -/
def HasGaussBound (P : Polynomial L) (ρ M : ℝ) : Prop :=
  ∀ n : ℕ, HasValGe v (P.coeff n) (M - (n : ℝ) * ρ)

omit [Fact p.Prime] [CharP L p] in
theorem hasGaussBound_zero (ρ M : ℝ) : HasGaussBound v (0 : Polynomial L) ρ M := by
  intro n; simp [hasValGe_zero]

omit [Fact p.Prime] [CharP L p] in
theorem hasGaussBound_mono {P : Polynomial L} {ρ M₁ M₂ : ℝ} (hM : M₁ ≤ M₂)
    (hP : HasGaussBound v P ρ M₂) : HasGaussBound v P ρ M₁ := by
  intro n; exact CoupledAS.hasValGe_mono v (by linarith) (hP n)

omit [Fact p.Prime] [CharP L p] in
theorem hasGaussBound_C {c : L} {ρ M : ℝ} (hc : HasValGe v c M) :
    HasGaussBound v (Polynomial.C c) ρ M := by
  intro n
  rw [Polynomial.coeff_C]
  split_ifs with h0
  · subst h0; simpa using hc
  · exact hasValGe_zero v _

omit [Fact p.Prime] [CharP L p] in
theorem hasGaussBound_X (ρ : ℝ) : HasGaussBound v (Polynomial.X : Polynomial L) ρ ρ := by
  intro n
  rw [Polynomial.coeff_X]
  split_ifs with h1
  · subst h1; simp [HasValGe, addVal_one]
  · exact hasValGe_zero v _

omit [Fact p.Prime] [CharP L p] in
theorem hasGaussBound_add {P Q : Polynomial L} {ρ M : ℝ}
    (hP : HasGaussBound v P ρ M) (hQ : HasGaussBound v Q ρ M) :
    HasGaussBound v (P + Q) ρ M := by
  intro n; rw [Polynomial.coeff_add]; exact CoupledAS.hasValGe_add v (hP n) (hQ n)

omit [Fact p.Prime] [CharP L p] in
theorem hasGaussBound_sub {P Q : Polynomial L} {ρ M : ℝ}
    (hP : HasGaussBound v P ρ M) (hQ : HasGaussBound v Q ρ M) :
    HasGaussBound v (P - Q) ρ M := by
  intro n; rw [Polynomial.coeff_sub]; exact CoupledAS.hasValGe_sub v (hP n) (hQ n)

omit [Fact p.Prime] [CharP L p] in
private theorem poly_sum_coeff {ι : Type*} (s : Finset ι) (g : ι → Polynomial L) (n : ℕ) :
    (∑ i ∈ s, g i).coeff n = ∑ i ∈ s, (g i).coeff n := by
  simp

private theorem fold_min_le_of_mem {ι : Type*} (s : Finset ι) (b : ℝ) (f : ι → ℝ) {i : ι}
    (hi : i ∈ s) : s.fold min b f ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.notMem_empty i hi).elim
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (ih his)

omit [Fact p.Prime] [CharP L p] in
theorem hasGaussBound_neg {P : Polynomial L} {ρ M : ℝ}
    (hP : HasGaussBound v P ρ M) : HasGaussBound v (-P) ρ M := by
  intro n; rw [Polynomial.coeff_neg]; exact CoupledAS.hasValGe_neg v (hP n)

omit [Fact p.Prime] [CharP L p] in
theorem hasGaussBound_sum {ι : Type*} (s : Finset ι) (g : ι → Polynomial L) (ρ M : ℝ)
    (h : ∀ i ∈ s, HasGaussBound v (g i) ρ M) :
    HasGaussBound v (∑ i ∈ s, g i) ρ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasGaussBound_zero v ρ M
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasGaussBound_add v (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

omit [Fact p.Prime] [CharP L p] in
theorem hasGaussBound_mul {P Q : Polynomial L} {ρ M₁ M₂ : ℝ}
    (hP : HasGaussBound v P ρ M₁) (hQ : HasGaussBound v Q ρ M₂) :
    HasGaussBound v (P * Q) ρ (M₁ + M₂) := by
  intro n
  rw [Polynomial.coeff_mul]
  apply hasValGe_sum
  intro ij hij
  have hsum : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  have hm := CoupledAS.hasValGe_mul v (hP ij.1) (hQ ij.2)
  have hcast : (ij.1 : ℝ) + (ij.2 : ℝ) = (n : ℝ) := by exact_mod_cast hsum
  exact CoupledAS.hasValGe_mono v (by rw [← hcast]; linarith) hm

omit [Fact p.Prime] [CharP L p] in
theorem hasGaussBound_pow {P : Polynomial L} {ρ M : ℝ}
    (hP : HasGaussBound v P ρ M) (k : ℕ) :
    HasGaussBound v (P ^ k) ρ ((k : ℝ) * M) := by
  induction k with
  | zero =>
    simpa [Polynomial.C_1] using hasGaussBound_C v (Or.inr (le_of_eq (addVal_one v).symm) : HasValGe v (1 : L) 0)
  | succ n ih =>
    rw [pow_succ]
    have hmul := hasGaussBound_mul v ih hP
    exact hasGaussBound_mono v (by push_cast; linarith) hmul

omit [Fact p.Prime] [CharP L p] in
theorem hasGaussBound_C_mul {c : L} {P : Polynomial L} {ρ M₁ M₂ : ℝ}
    (hc : HasValGe v c M₁) (hP : HasGaussBound v P ρ M₂) :
    HasGaussBound v (Polynomial.C c * P) ρ (M₁ + M₂) :=
  hasGaussBound_mul v (hasGaussBound_C v hc) hP

/-- Helper: `(a + b)^d` split into `a^d + d * a^(d-1) * b + ∑_{k ≥ 2} C(d, k) * b^k * a^(d - k)`. -/
private theorem add_pow_split_ge2 {A : Type*} [CommRing A] (a b : A) {d : ℕ} (hd : 1 ≤ d) :
    (a + b) ^ d = a ^ d + (d : A) * a ^ (d - 1) * b +
      ∑ k ∈ (Finset.range (d + 1)).filter (2 ≤ ·), b ^ k * a ^ (d - k) * (Nat.choose d k : A) := by
  rw [add_comm, add_pow]
  have h0 : 0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
  have h1 : 1 ∈ (Finset.range (d + 1)).erase 0 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1]
  have hfilt : ((Finset.range (d + 1)).erase 0).erase 1 =
      (Finset.range (d + 1)).filter (2 ≤ ·) := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_filter]
    omega
  rw [hfilt]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    pow_one, Nat.choose_one_right]
  ring

/-- Helper: `(1 + u)^d - 1 = ∑_{k ≥ 1} C(d, k) * u^k`. -/
private theorem one_add_pow_sub_one {A : Type*} [CommRing A] (u : A) (d : ℕ) :
    (1 + u) ^ d - 1 =
      ∑ k ∈ (Finset.range (d + 1)).erase 0, u ^ k * (Nat.choose d k : A) := by
  rw [add_comm, add_pow]
  have h0 : 0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ h0]
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
  ring

/-- Helper: `x ^ n - y ^ n = (x - y) * ∑ i ∈ range n, x ^ i * y ^ (n - 1 - i)`. -/
private theorem pow_sub_pow_eq_mul_sum {A : Type*} [CommRing A] (x y : A) (n : ℕ) :
    x ^ n - y ^ n = (x - y) * ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hsplit : x ^ (k + 1) - y ^ (k + 1) = x ^ k * (x - y) + y * (x ^ k - y ^ k) := by
      rw [pow_succ, pow_succ]; ring
    rw [hsplit, ih, Finset.sum_range_succ]
    have hsum : y * ((x - y) * ∑ i ∈ Finset.range k, x ^ i * y ^ (k - 1 - i)) =
        (x - y) * ∑ i ∈ Finset.range k, x ^ i * y ^ (k - i) := by
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have hik : i < k := Finset.mem_range.mp hi
      have hsub : k - i = (k - 1 - i) + 1 := by omega
      rw [hsub, pow_succ]; ring
    rw [hsum]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    ring

/-- **Arithmetic Bezout Lemma:** For any prime $p$ and $d \ge 1$ with $p \nmid d$, there exist
$e \ge 1$ and $m \ge 0$ such that $p \cdot e = 1 + m \cdot d$. -/
theorem exists_coprime_pe_eq_one_add_md {d : ℕ} (hd1 : 1 ≤ d) (hnd : ¬ p ∣ d) :
    ∃ e m : ℕ, 1 ≤ e ∧ p * e = 1 + m * d := by
  by_cases hd : d = 1
  · subst hd
    exact ⟨1, p - 1, le_rfl, by have := (Fact.out : p.Prime).two_le; omega⟩
  · have hd2 : 2 ≤ d := by omega
    have : NeZero d := ⟨by omega⟩
    have hcop : Nat.Coprime p d := ((Fact.out : p.Prime).coprime_iff_not_dvd).mpr hnd
    have hunit : IsUnit (p : ZMod d) := (ZMod.isUnit_iff_coprime p d).mpr hcop
    obtain ⟨u, hu⟩ := hunit
    let e : ℕ := (u⁻¹ : (ZMod d)ˣ).val.val
    have hmod_zmod : ((p * e : ℕ) : ZMod d) = (1 : ZMod d) := by
      push_cast
      rw [← hu]
      change (u : ZMod d) * (((u⁻¹ : (ZMod d)ˣ).val.val : ℕ) : ZMod d) = 1
      rw [ZMod.natCast_zmod_val]
      exact Units.mul_inv u
    have hmod : (p * e) % d = 1 := by
      have h1 : ((p * e % d : ℕ) : ZMod d) = ((1 : ℕ) : ZMod d) := by
        simpa [ZMod.natCast_mod] using hmod_zmod
      have hlt1 : (p * e) % d < d := Nat.mod_lt _ (by omega)
      have hlt2 : 1 < d := by omega
      have hval := congrArg ZMod.val h1
      rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
    have he1 : 1 ≤ e := by
      by_contra h0; push Not at h0
      have he0 : e = 0 := by omega
      rw [he0, mul_zero, Nat.zero_mod] at hmod
      omega
    refine ⟨e, (p * e) / d, he1, ?_⟩
    have hdiv := Nat.div_add_mod (p * e) d
    rw [hmod] at hdiv
    linarith [Nat.mul_comm d ((p * e) / d)]

/-- **Hensel Lift & Precision Bound for $W^d - 1 + E(W) = 0$:**
If $1 \le d$, $p \nmid d$, and every coefficient of $E \in L[W]$ has valuation $\ge \gamma > 0$,
then under `HasHenselSimpleRoot v`, there exists a root $w \in L$ of $w^d - 1 + E(w) = 0$
satisfying `HasValGe v (w - 1) γ`! -/
theorem hensel_root_of_pow_d_sub_one_add
    (hHenselRoot : HasHenselSimpleRoot v)
    {d : ℕ} (hd1 : 1 ≤ d) (hnd : ¬ p ∣ d)
    {E : Polynomial L} {γ : ℝ} (hγ : 0 < γ)
    (hE : ∀ j : ℕ, HasValGe v (E.coeff j) γ) :
    ∃ w : L, w ^ d - 1 + E.eval w = 0 ∧ HasValGe v (w - 1) γ := by
  let F : Polynomial L := Polynomial.X ^ d - 1 + E
  have hF_int : ∀ j : ℕ, HasValGe v (F.coeff j) 0 := by
    intro j
    dsimp only [F]
    rw [Polynomial.coeff_add, Polynomial.coeff_sub]
    have h1 : HasValGe v ((Polynomial.X ^ d : Polynomial L).coeff j) 0 := by
      rw [Polynomial.coeff_X_pow]
      split_ifs
      · exact Or.inr (le_of_eq (addVal_one v).symm)
      · exact hasValGe_zero v _
    have h2 : HasValGe v ((1 : Polynomial L).coeff j) 0 := by
      rw [Polynomial.coeff_one]
      split_ifs
      · exact Or.inr (le_of_eq (addVal_one v).symm)
      · exact hasValGe_zero v _
    have h3 : HasValGe v (E.coeff j) 0 := CoupledAS.hasValGe_mono v hγ.le (hE j)
    exact CoupledAS.hasValGe_add v (CoupledAS.hasValGe_sub v h1 h2) h3
  have h1_ge0 : HasValGe v (1 : L) 0 := Or.inr (le_of_eq (addVal_one v).symm)
  have hE_eval_ge : ∀ x : L, HasValGe v x 0 → HasValGe v (E.eval x) γ := by
    intro x hx
    rw [Polynomial.eval_eq_sum]
    apply hasValGe_sum
    intro j _
    have hm := CoupledAS.hasValGe_mul v (hE j) (CoupledAS.hasValGe_pow v hx j)
    simpa using hm
  have hF1_gt : HasValGt v (F.eval 1) 0 := by
    have hev : F.eval 1 = E.eval 1 := by simp [F]
    rw [hev]
    exact hasValGt_zero_of_hasValGe_pos v hγ (hE_eval_ge 1 h1_ge0)
  have hFderiv : F.derivative.eval 1 ≠ 0 ∧ addVal v (F.derivative.eval 1) = 0 := by
    have hderiv_eq : F.derivative = Polynomial.C (d : L) * Polynomial.X ^ (d - 1) + E.derivative := by
      dsimp only [F]
      rw [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_one,
        sub_zero, Polynomial.derivative_X_pow]
    have hev : F.derivative.eval 1 = (d : L) + E.derivative.eval 1 := by
      rw [hderiv_eq]; simp
    rw [hev]
    have hd_ne : (d : L) ≠ 0 := by
      intro hz
      exact hnd ((CharP.cast_eq_zero_iff L p d).mp hz)
    have hd_val : addVal v (d : L) = 0 := addVal_natCast_of_not_dvd v p hnd
    have hEd_gt : HasValGt v (E.derivative.eval 1) (addVal v (d : L)) := by
      rw [hd_val]
      apply hasValGt_zero_of_hasValGe_pos v hγ
      rw [Polynomial.eval_eq_sum]
      apply hasValGe_sum
      intro j _
      dsimp only
      rw [one_pow, mul_one, Polynomial.coeff_derivative]
      have hm := CoupledAS.hasValGe_mul v (hE (j + 1)) (hasValGe_natCast v p (j + 1))
      simpa using hm
    have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hd_ne hEd_gt
    exact ⟨hne, hval.trans hd_val⟩
  obtain ⟨w, hFw, hw_gt⟩ := hHenselRoot F 1 hF_int h1_ge0 hF1_gt hFderiv
  have hw_eq : w ^ d - 1 + E.eval w = 0 := by simpa [F] using hFw
  refine ⟨w, hw_eq, ?_⟩
  let h : L := w - 1
  by_cases hh0 : h = 0
  · exact Or.inl hh0
  · right
    have hh_pos : 0 < addVal v h := hw_gt.resolve_left hh0
    have hw_ge0 : HasValGe v w 0 := by
      have hrew : w = 1 + h := by dsimp only [h]; ring
      rw [hrew]; exact CoupledAS.hasValGe_add v h1_ge0 (hasValGt_imp_hasValGe v hw_gt)
    have hd_ne : (d : L) ≠ 0 := fun hz => hnd ((CharP.cast_eq_zero_iff L p d).mp hz)
    have hd_val : addVal v (d : L) = 0 := addVal_natCast_of_not_dvd v p hnd
    have hdh_ne : (d : L) * h ≠ 0 := mul_ne_zero hd_ne hh0
    have hdh_val : addVal v ((d : L) * h) = addVal v h := by
      rw [addVal_mul v hd_ne hh0, hd_val, zero_add]
    have hsplit : w ^ d - 1 = (d : L) * h +
        ∑ k ∈ (Finset.range (d + 1)).filter (2 ≤ ·), h ^ k * (1 : L) ^ (d - k) * (Nat.choose d k : L) := by
      have h1 := add_pow_split_ge2 (1 : L) h hd1
      have hw1 : (1 : L) + h = w := by dsimp only [h]; ring
      rw [hw1, one_pow, one_pow, mul_one] at h1
      linear_combination h1
    have hrem_gt : HasValGt v
        (∑ k ∈ (Finset.range (d + 1)).filter (2 ≤ ·), h ^ k * (1 : L) ^ (d - k) * (Nat.choose d k : L))
        (addVal v ((d : L) * h)) := by
      rw [hdh_val]
      apply hasValGt_sum
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
      rw [one_pow, mul_one]
      have hhk : HasValGe v (h ^ k) ((k : ℝ) * addVal v h) :=
        CoupledAS.hasValGe_pow v (Or.inr le_rfl) k
      have hm := CoupledAS.hasValGe_mul v hhk (hasValGe_natCast v p (Nat.choose d k))
      rw [add_zero] at hm
      have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      exact hasValGe_imp_hasValGt v (by nlinarith) hm
    have ⟨hwd_ne, hwd_val⟩ := addVal_add_eq_of_hasValGt v hdh_ne hrem_gt
    rw [← hsplit] at hwd_ne hwd_val
    rw [hdh_val] at hwd_val
    have hnegE : HasValGe v (w ^ d - 1) γ := by
      have heq : w ^ d - 1 = -E.eval w := eq_neg_of_add_eq_zero_left hw_eq
      rw [heq]; exact CoupledAS.hasValGe_neg v (hE_eval_ge w hw_ge0)
    have hge := hnegE.resolve_left hwd_ne
    rwa [hwd_val] at hge

/-- **Chord-Newton Polynomial Iterates** with constant slope $d$:
$W_0 = 1$, $W_{k+1} = W_k - d^{-1}(W_k^d - 1 + E_{\mathrm{fixed}}(W_k) - C_\Delta)$. -/
def chordNewtonPoly (d : ℕ) (E_fixed C_delta : Polynomial L) : ℕ → Polynomial L
  | 0 => 1
  | k + 1 =>
    let W := chordNewtonPoly d E_fixed C_delta k
    W - Polynomial.C (d : L)⁻¹ * (W ^ d - 1 + E_fixed.comp W - C_delta)

/-- **Uniform Chord-Newton Contraction Lemma:**
If $1 \le d$, $p \nmid d$, every coefficient of $E_{\mathrm{fixed}}$ has valuation $\ge \gamma > 0$,
and at a point $\delta \in L$ we have `HasValGe v (C_delta.eval δ) γ`, then for ANY root $w \in L$
of $w^d - 1 + E_{\mathrm{fixed}}(w) - C_\Delta(\delta) = 0$ with `HasValGe v (w - 1) γ`,
every Chord-Newton iterate satisfies
$$\mathrm{HasValGe}\;v\;(W_k(\delta) - w)\;((k + 1) \cdot \gamma)!$$ -/
theorem chord_newton_uniform_contraction
    {d : ℕ} (hd1 : 1 ≤ d) (hnd : ¬ p ∣ d)
    {E_fixed C_delta : Polynomial L} {γ : ℝ} (hγ : 0 < γ)
    (hEf : ∀ j : ℕ, HasValGe v (E_fixed.coeff j) γ)
    {δ w : L}
    (hroot : w ^ d - 1 + E_fixed.eval w - C_delta.eval δ = 0)
    (hw1 : HasValGe v (w - 1) γ) (k : ℕ) :
    HasValGe v ((chordNewtonPoly d E_fixed C_delta k).eval δ - w) (((k + 1 : ℕ) : ℝ) * γ) := by
  have hd_ne : (d : L) ≠ 0 := fun hz => hnd ((CharP.cast_eq_zero_iff L p d).mp hz)
  have hd_inv_ge0 : HasValGe v (d : L)⁻¹ 0 := by
    right; rw [CoupledAS.addVal_inv v hd_ne, addVal_natCast_of_not_dvd v p hnd, neg_zero]
  have hw_ge0 : HasValGe v w 0 := by
    have hrew : w = 1 + (w - 1) := by ring
    rw [hrew]
    exact CoupledAS.hasValGe_add v (Or.inr (le_of_eq (addVal_one v).symm))
      (CoupledAS.hasValGe_mono v hγ.le hw1)
  induction k with
  | zero =>
    simp only [chordNewtonPoly, Polynomial.eval_one]
    rw [show ((0 + 1 : ℕ) : ℝ) * γ = γ by norm_num]
    have hrew : (1 : L) - w = -(w - 1) := by ring
    rw [hrew]; exact CoupledAS.hasValGe_neg v hw1
  | succ k ih =>
    set W : L := (chordNewtonPoly d E_fixed C_delta k).eval δ
    set h : L := W - w
    have hW_eq : W = w + h := by dsimp only [h]; ring
    have hW_ge0 : HasValGe v W 0 := by
      rw [hW_eq]
      exact CoupledAS.hasValGe_add v hw_ge0
        (CoupledAS.hasValGe_mono v (by positivity) ih)
    have hstep_eval : (chordNewtonPoly d E_fixed C_delta (k + 1)).eval δ - w =
        (d : L)⁻¹ * ((d : L) * (1 - w ^ (d - 1)) * h -
          (∑ j ∈ (Finset.range (d + 1)).filter (2 ≤ ·), h ^ j * w ^ (d - j) * (Nat.choose d j : L)) -
          (E_fixed.eval W - E_fixed.eval w)) := by
      have hev : (chordNewtonPoly d E_fixed C_delta (k + 1)).eval δ =
          W - (d : L)⁻¹ * (W ^ d - 1 + E_fixed.eval W - C_delta.eval δ) := by
        simp [chordNewtonPoly, W, Polynomial.eval_comp]
      rw [hev]
      have hpow_diff : W ^ d - 1 + E_fixed.eval W - C_delta.eval δ =
          (W ^ d - w ^ d) + (E_fixed.eval W - E_fixed.eval w) := by
        linear_combination hroot
      rw [hpow_diff, hW_eq, add_pow_split_ge2 w h hd1]
      have hmul : (d : L)⁻¹ * (d : L) = 1 := inv_mul_cancel₀ hd_ne
      calc w + h - (d : L)⁻¹ * (w ^ d + (d : L) * w ^ (d - 1) * h +
            (∑ j ∈ (Finset.range (d + 1)).filter (2 ≤ ·), h ^ j * w ^ (d - j) * (Nat.choose d j : L)) -
            w ^ d + (E_fixed.eval (w + h) - E_fixed.eval w)) - w
          = (d : L)⁻¹ * ((d : L) * h) - (d : L)⁻¹ * ((d : L) * w ^ (d - 1) * h +
            (∑ j ∈ (Finset.range (d + 1)).filter (2 ≤ ·), h ^ j * w ^ (d - j) * (Nat.choose d j : L)) +
            (E_fixed.eval (w + h) - E_fixed.eval w)) := by
              rw [← mul_assoc, hmul, one_mul]; ring
        _ = _ := by ring
    rw [hstep_eval]
    have hτ : (k + 1 : ℕ) * γ + γ = (((k + 1 + 1 : ℕ) : ℝ) * γ) := by push_cast; ring
    have hterm1 : HasValGe v ((d : L) * (1 - w ^ (d - 1)) * h) ((((k + 1 + 1 : ℕ) : ℝ) * γ)) := by
      have h1w : HasValGe v (1 - w ^ (d - 1)) γ := by
        have hfac := pow_sub_pow_eq_mul_sum (1 : L) w (d - 1)
        rw [one_pow] at hfac
        rw [hfac]
        have hsum_ge0 : HasValGe v (∑ i ∈ Finset.range (d - 1), (1 : L) ^ i * w ^ (d - 1 - 1 - i)) 0 := by
          apply hasValGe_sum; intro i _
          rw [one_pow, one_mul]
          simpa using CoupledAS.hasValGe_pow v hw_ge0 (d - 1 - 1 - i)
        have h1mw : HasValGe v (1 - w) γ := by
          have : (1 : L) - w = -(w - 1) := by ring
          rw [this]; exact CoupledAS.hasValGe_neg v hw1
        simpa using CoupledAS.hasValGe_mul v h1mw hsum_ge0
      have hm1 := CoupledAS.hasValGe_mul v (hasValGe_natCast v p d) h1w
      rw [zero_add] at hm1
      have hm2 := CoupledAS.hasValGe_mul v hm1 ih
      exact CoupledAS.hasValGe_mono v (by push_cast; linarith) hm2
    have hterm2 : HasValGe v
        (∑ j ∈ (Finset.range (d + 1)).filter (2 ≤ ·), h ^ j * w ^ (d - j) * (Nat.choose d j : L))
        ((((k + 1 + 1 : ℕ) : ℝ) * γ)) := by
      apply hasValGe_sum
      intro j hj
      have hj2 : 2 ≤ j := (Finset.mem_filter.mp hj).2
      have hhj := CoupledAS.hasValGe_pow v ih j
      have hwk : HasValGe v (w ^ (d - j)) 0 := by
        simpa using CoupledAS.hasValGe_pow v hw_ge0 (d - j)
      have hm := CoupledAS.hasValGe_mul v (CoupledAS.hasValGe_mul v hhj hwk)
        (hasValGe_natCast v p (Nat.choose d j))
      rw [add_zero, add_zero] at hm
      have hj2r : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hkγ_pos : 0 < ((k : ℝ) + 1) * γ := by positivity
      exact CoupledAS.hasValGe_mono v (by push_cast; nlinarith) hm
    have hterm3 : HasValGe v (E_fixed.eval W - E_fixed.eval w) ((((k + 1 + 1 : ℕ) : ℝ) * γ)) := by
      have hdiff : E_fixed.eval W - E_fixed.eval w =
          ∑ j ∈ E_fixed.support, E_fixed.coeff j * (W ^ j - w ^ j) := by
        simp only [Polynomial.eval_eq_sum, Polynomial.sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hdiff]
      apply hasValGe_sum
      intro j _
      rw [pow_sub_pow_eq_mul_sum W w j]
      have hsum_ge0 : HasValGe v (∑ i ∈ Finset.range j, W ^ i * w ^ (j - 1 - i)) 0 := by
        apply hasValGe_sum; intro i _
        have h1 : HasValGe v (W ^ i) 0 := by simpa using CoupledAS.hasValGe_pow v hW_ge0 i
        have h2 : HasValGe v (w ^ (j - 1 - i)) 0 := by simpa using CoupledAS.hasValGe_pow v hw_ge0 (j - 1 - i)
        simpa using CoupledAS.hasValGe_mul v h1 h2
      have hm1 := CoupledAS.hasValGe_mul v (hEf j) (CoupledAS.hasValGe_mul v ih hsum_ge0)
      rw [add_zero] at hm1
      exact CoupledAS.hasValGe_mono v (by push_cast; linarith) hm1
    have hcomb := CoupledAS.hasValGe_sub v (CoupledAS.hasValGe_sub v hterm1 hterm2) hterm3
    simpa using CoupledAS.hasValGe_mul v hd_inv_ge0 hcomb

/-- **Gauss-Norm Bound on Chord-Newton Iterates:**
If `E_fixed` has all coefficients of valuation `≥ γ > 0` and `HasGaussBound v C_delta ρ' γ`,
then EVERY Chord-Newton iterate satisfies `HasGaussBound v (W_k - 1) ρ' γ`! -/
theorem chordNewtonPoly_sub_one_gaussBound
    {d : ℕ} (hnd : ¬ p ∣ d)
    {E_fixed C_delta : Polynomial L} {ρ' γ : ℝ} (hγ : 0 < γ)
    (hEf : ∀ j : ℕ, HasValGe v (E_fixed.coeff j) γ)
    (hC : HasGaussBound v C_delta ρ' γ) (k : ℕ) :
    HasGaussBound v (chordNewtonPoly d E_fixed C_delta k - 1) ρ' γ := by
  have hd_ne : (d : L) ≠ 0 := fun hz => hnd ((CharP.cast_eq_zero_iff L p d).mp hz)
  have hd_inv_ge0 : HasValGe v (d : L)⁻¹ 0 := by
    right; rw [CoupledAS.addVal_inv v hd_ne, addVal_natCast_of_not_dvd v p hnd, neg_zero]
  induction k with
  | zero =>
    simpa [chordNewtonPoly] using hasGaussBound_zero v ρ' γ
  | succ k ih =>
    set W := chordNewtonPoly d E_fixed C_delta k
    set U := W - 1
    have hW_eq : W = 1 + U := by dsimp only [U]; ring
    have hW_gb0 : HasGaussBound v W ρ' 0 := by
      rw [hW_eq]
      have h1 : HasGaussBound v (1 : Polynomial L) ρ' 0 := by
        simpa [Polynomial.C_1] using hasGaussBound_C v (Or.inr (le_of_eq (addVal_one v).symm) : HasValGe v (1 : L) 0)
      exact hasGaussBound_add v h1 (hasGaussBound_mono v hγ.le ih)
    have hstep : chordNewtonPoly d E_fixed C_delta (k + 1) - 1 =
        U - Polynomial.C (d : L)⁻¹ * ((W ^ d - 1) + E_fixed.comp W - C_delta) := by
      simp only [chordNewtonPoly, W, U]; ring
    rw [hstep]
    have hWd : HasGaussBound v (W ^ d - 1) ρ' γ := by
      rw [hW_eq, one_add_pow_sub_one U d]
      apply hasGaussBound_sum
      intro j hj
      have hj1 : 1 ≤ j := Nat.pos_of_ne_zero (Finset.mem_erase.mp hj).1
      have hUj := hasGaussBound_pow v ih j
      have hch : HasGaussBound v ((Nat.choose d j : ℕ) : Polynomial L) ρ' 0 := by
        simpa [Polynomial.C_eq_natCast] using hasGaussBound_C v (hasValGe_natCast v p (Nat.choose d j))
      have hm := hasGaussBound_mul v hUj hch
      rw [add_zero] at hm
      have hj1r : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      exact hasGaussBound_mono v (by nlinarith) hm
    have hEcomp : HasGaussBound v (E_fixed.comp W) ρ' γ := by
      have hEq : E_fixed.comp W =
          ∑ j ∈ E_fixed.support, (Polynomial.monomial j (E_fixed.coeff j)).comp W := by
        conv_lhs => rw [E_fixed.as_sum_support]
        rw [Polynomial.sum_comp]
      rw [hEq]
      apply hasGaussBound_sum
      intro j _
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp]
      have hWj : HasGaussBound v (W ^ j) ρ' 0 := by simpa using hasGaussBound_pow v hW_gb0 j
      simpa using hasGaussBound_C_mul v (hEf j) hWj
    have hinner := hasGaussBound_sub v (hasGaussBound_add v hWd hEcomp) hC
    have hscaled : HasGaussBound v (Polynomial.C (d : L)⁻¹ * ((W ^ d - 1) + E_fixed.comp W - C_delta)) ρ' γ := by
      simpa using hasGaussBound_C_mul v hd_inv_ge0 hinner
    exact hasGaussBound_sub v ih hscaled

/-- **Second-Order Gauss-Norm Bound for $E_{\mathrm{fixed}} = 0$:**
When $E_{\mathrm{fixed}} = 0$ and `HasGaussBound v C_delta ρ' γ`, every iterate $W_{k+1}$
agrees with $W_1 = 1 + d^{-1} C_\Delta$ up to Gauss valuation $\ge 2 \gamma$! -/
theorem chordNewtonPoly_sub_one_step_gaussBound
    {d : ℕ} (hd1 : 1 ≤ d) (hnd : ¬ p ∣ d)
    {C_delta : Polynomial L} {ρ' γ : ℝ} (hγ : 0 < γ)
    (hC : HasGaussBound v C_delta ρ' γ) (k : ℕ) :
    HasGaussBound v (chordNewtonPoly d 0 C_delta (k + 1) - chordNewtonPoly d 0 C_delta 1) ρ' (2 * γ) := by
  have hd_ne : (d : L) ≠ 0 := fun hz => hnd ((CharP.cast_eq_zero_iff L p d).mp hz)
  have hd_inv_ge0 : HasValGe v (d : L)⁻¹ 0 := by
    right; rw [CoupledAS.addVal_inv v hd_ne, addVal_natCast_of_not_dvd v p hnd, neg_zero]
  set W := chordNewtonPoly d 0 C_delta k
  set U := W - 1
  have hU_gb : HasGaussBound v U ρ' γ :=
    chordNewtonPoly_sub_one_gaussBound v p hnd hγ (fun j => by simp [hasValGe_zero]) hC k
  have hW_eq : W = 1 + U := by dsimp only [U]; ring
  have hW1 : chordNewtonPoly d 0 C_delta 1 = 1 + Polynomial.C (d : L)⁻¹ * C_delta := by
    simp only [chordNewtonPoly, one_pow, sub_self, Polynomial.zero_comp, add_zero, zero_sub,
      mul_neg, sub_neg_eq_add]
  have hdiff : chordNewtonPoly d 0 C_delta (k + 1) - chordNewtonPoly d 0 C_delta 1 =
      -(Polynomial.C (d : L)⁻¹ *
        ∑ j ∈ (Finset.range (d + 1)).filter (2 ≤ ·), U ^ j * (Nat.choose d j : Polynomial L)) := by
    have hstep : chordNewtonPoly d 0 C_delta (k + 1) =
        W - Polynomial.C (d : L)⁻¹ * (W ^ d - 1 - C_delta) := by
      simp [chordNewtonPoly, W]
    rw [hstep, hW1, hW_eq, add_pow_split_ge2 (1 : Polynomial L) U hd1]
    simp only [one_pow, mul_one]
    have hmul : Polynomial.C (d : L)⁻¹ * (d : Polynomial L) = 1 := by
      rw [← Polynomial.C_eq_natCast, ← map_mul, inv_mul_cancel₀ hd_ne, map_one]
    calc 1 + U - Polynomial.C (d : L)⁻¹ * (1 + (d : Polynomial L) * U +
          (∑ j ∈ (Finset.range (d + 1)).filter (2 ≤ ·), U ^ j * (Nat.choose d j : Polynomial L)) -
          1 - C_delta) - (1 + Polynomial.C (d : L)⁻¹ * C_delta)
        = U - (Polynomial.C (d : L)⁻¹ * (d : Polynomial L)) * U -
          Polynomial.C (d : L)⁻¹ *
          (∑ j ∈ (Finset.range (d + 1)).filter (2 ≤ ·), U ^ j * (Nat.choose d j : Polynomial L)) := by ring
      _ = _ := by rw [hmul, one_mul]; ring
  rw [hdiff]
  apply hasGaussBound_neg
  have hsum : HasGaussBound v
      (∑ j ∈ (Finset.range (d + 1)).filter (2 ≤ ·), U ^ j * (Nat.choose d j : Polynomial L)) ρ' (2 * γ) := by
    apply hasGaussBound_sum
    intro j hj
    have hj2 : 2 ≤ j := (Finset.mem_filter.mp hj).2
    have hUj := hasGaussBound_pow v hU_gb j
    have hch : HasGaussBound v ((Nat.choose d j : ℕ) : Polynomial L) ρ' 0 := by
      simpa [Polynomial.C_eq_natCast] using hasGaussBound_C v (hasValGe_natCast v p (Nat.choose d j))
    have hm := hasGaussBound_mul v hUj hch
    rw [add_zero] at hm
    have hj2r : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
    exact hasGaussBound_mono v (by nlinarith) hm
  simpa using hasGaussBound_C_mul v hd_inv_ge0 hsum

/-- **Low-Order `(coeff 0, coeff 1)` Preservation for $E_{\mathrm{fixed}} = 0$:**
When `HasValGe v (C_delta.coeff 0) γ_S` and `HasValGe v (C_delta.coeff 1) (γ_S - ρ)` ($\gamma_S > 0$),
every iterate `W_k - 1` preserves the exact same bounds on `coeff 0` and `coeff 1`! -/
theorem chordNewtonPoly_coeff01_bound
    {d : ℕ} (hnd : ¬ p ∣ d)
    {C_delta : Polynomial L} {γ_S ρ : ℝ} (hγ : 0 < γ_S)
    (hC0 : HasValGe v (C_delta.coeff 0) γ_S)
    (hC1 : HasValGe v (C_delta.coeff 1) (γ_S - ρ)) (k : ℕ) :
    HasValGe v ((chordNewtonPoly d 0 C_delta k - 1).coeff 0) γ_S ∧
    HasValGe v ((chordNewtonPoly d 0 C_delta k - 1).coeff 1) (γ_S - ρ) := by
  have hd_ne : (d : L) ≠ 0 := fun hz => hnd ((CharP.cast_eq_zero_iff L p d).mp hz)
  have hd_inv_ge0 : HasValGe v (d : L)⁻¹ 0 := by
    right; rw [CoupledAS.addVal_inv v hd_ne, addVal_natCast_of_not_dvd v p hnd, neg_zero]
  have hpow01 : ∀ (U : Polynomial L), HasValGe v (U.coeff 0) γ_S → HasValGe v (U.coeff 1) (γ_S - ρ) →
      ∀ j : ℕ, 1 ≤ j →
        HasValGe v ((U ^ j).coeff 0) γ_S ∧ HasValGe v ((U ^ j).coeff 1) (γ_S - ρ) := by
    intro U hU0 hU1 j hj
    induction j with
    | zero => omega
    | succ n ih =>
      by_cases hn : n = 0
      · subst hn; simpa using ⟨hU0, hU1⟩
      · obtain ⟨ih0, ih1⟩ := ih (Nat.pos_of_ne_zero hn)
        rw [pow_succ]
        constructor
        · rw [Polynomial.mul_coeff_zero]
          have hm := CoupledAS.hasValGe_mul v ih0 hU0
          exact CoupledAS.hasValGe_mono v (by linarith) hm
        · have hmul1 : (U ^ n * U).coeff 1 = (U ^ n).coeff 0 * U.coeff 1 + (U ^ n).coeff 1 * U.coeff 0 := by
            rw [Polynomial.coeff_mul]
            have hanti : (Finset.HasAntidiagonal.antidiagonal (1 : ℕ)) = {(0, 1), (1, 0)} := by decide
            rw [hanti, Finset.sum_pair (by decide)]
          rw [hmul1]
          have hm1 := CoupledAS.hasValGe_mul v ih0 hU1
          have hm2 := CoupledAS.hasValGe_mul v ih1 hU0
          exact CoupledAS.hasValGe_add v
            (CoupledAS.hasValGe_mono v (by linarith) hm1)
            (CoupledAS.hasValGe_mono v (by linarith) hm2)
  induction k with
  | zero =>
    simp [chordNewtonPoly, hasValGe_zero]
  | succ k ih =>
    obtain ⟨ih0, ih1⟩ := ih
    set U := chordNewtonPoly d 0 C_delta k - 1
    have hstep : chordNewtonPoly d 0 C_delta (k + 1) - 1 =
        U - Polynomial.C (d : L)⁻¹ * (((1 + U) ^ d - 1) - C_delta) := by
      have hW : chordNewtonPoly d 0 C_delta k = 1 + U := by dsimp only [U]; ring
      simp only [chordNewtonPoly, Polynomial.zero_comp, add_zero]
      rw [hW]; ring
    rw [hstep, one_add_pow_sub_one U d]
    have hsum0 : HasValGe v ((∑ j ∈ (Finset.range (d + 1)).erase 0,
        U ^ j * (Nat.choose d j : Polynomial L)).coeff 0) γ_S := by
      rw [poly_sum_coeff]
      apply hasValGe_sum
      intro j hj
      have hj1 : 1 ≤ j := Nat.pos_of_ne_zero (Finset.mem_erase.mp hj).1
      rw [← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C]
      have hm := CoupledAS.hasValGe_mul v (hpow01 U ih0 ih1 j hj1).1 (hasValGe_natCast v p (Nat.choose d j))
      simpa using hm
    have hsum1 : HasValGe v ((∑ j ∈ (Finset.range (d + 1)).erase 0,
        U ^ j * (Nat.choose d j : Polynomial L)).coeff 1) (γ_S - ρ) := by
      rw [poly_sum_coeff]
      apply hasValGe_sum
      intro j hj
      have hj1 : 1 ≤ j := Nat.pos_of_ne_zero (Finset.mem_erase.mp hj).1
      rw [← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C]
      have hm := CoupledAS.hasValGe_mul v (hpow01 U ih0 ih1 j hj1).2 (hasValGe_natCast v p (Nat.choose d j))
      simpa using hm
    constructor
    · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_sub]
      exact CoupledAS.hasValGe_sub v ih0
        (by simpa using CoupledAS.hasValGe_mul v hd_inv_ge0 (CoupledAS.hasValGe_sub v hsum0 hC0))
    · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_sub]
      exact CoupledAS.hasValGe_sub v ih1
        (by simpa using CoupledAS.hasValGe_mul v hd_inv_ge0 (CoupledAS.hasValGe_sub v hsum1 hC1))

/-- **Gauss-Norm Dominance Lemma for `(asReduce p Q).coeff 1`:**
Over a perfect rank-1 char-$p$ field, if `HasGaussBound v Q (ρ + η) (-M)` with `M > 0`,
`0 < η`, `η < M / 2`, AND `Q.coeff 1 ≠ 0` with `addVal v (Q.coeff 1) = -M - ρ`, then
`(asReduce p Q).coeff 1 ≠ 0` AND `addVal v ((asReduce p Q).coeff 1) = -M - ρ`! -/
theorem asReduce_coeff_one_exact_val_of_gaussBound [PerfectRing L p]
    {Q : Polynomial L} {ρ η M : ℝ} (hM : 0 < M) (hηM : η < M / 2)
    (hgb : HasGaussBound v Q (ρ + η) (-M))
    (hc1_ne : Q.coeff 1 ≠ 0) (hc1_val : addVal v (Q.coeff 1) = -M - ρ) :
    (asReduce p Q).coeff 1 ≠ 0 ∧ addVal v ((asReduce p Q).coeff 1) = -M - ρ := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have h1_mem : (1 : ℕ) ∈ Q.support := Polynomial.mem_support_iff.mpr hc1_ne
  have hcoeff1 : (asReduce p Q).coeff 1 = Q.coeff 1 +
      ∑ n ∈ Q.support.erase 1,
        if (splitP p n).2 = 1 then frobInv p (splitP p n).1 (Q.coeff n) else 0 := by
    unfold asReduce
    rw [poly_sum_coeff, ← Finset.add_sum_erase _ _ h1_mem]
    congr 1
    · rw [splitP_of_not_dvd p (Nat.Prime.not_dvd_one (Fact.out : p.Prime)), frobInv_zero,
        Polynomial.coeff_monomial_same]
    · apply Finset.sum_congr rfl
      intro n _
      rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [hcoeff1]
  have hrem_gt : HasValGt v
      (∑ n ∈ Q.support.erase 1,
        if (splitP p n).2 = 1 then frobInv p (splitP p n).1 (Q.coeff n) else 0)
      (addVal v (Q.coeff 1)) := by
    rw [hc1_val]
    apply hasValGt_sum
    intro n hn
    have hn1 : n ≠ 1 := (Finset.mem_erase.mp hn).1
    split_ifs with hsp
    · have hspec := (splitP_spec p n).1
      rw [hsp, mul_one] at hspec
      have he1 : 1 ≤ (splitP p n).1 := by
        by_contra h0; push Not at h0
        have he0 : (splitP p n).1 = 0 := by omega
        rw [he0, pow_zero] at hspec
        exact hn1 hspec
      have hqn := hgb n
      have hfrob := hasValGe_frobInv v p (splitP p n).1 hqn
      have hpe_pos : (0 : ℝ) < (p : ℝ) ^ (splitP p n).1 :=
        pow_pos (by linarith) _
      have hpe_ge2 : (2 : ℝ) ≤ (p : ℝ) ^ (splitP p n).1 := by
        calc (2 : ℝ) ≤ (p : ℝ) := hp2
          _ = (p : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (p : ℝ) ^ (splitP p n).1 := pow_le_pow_right₀ (by linarith) he1
      have hncast : (n : ℝ) = (p : ℝ) ^ (splitP p n).1 := by exact_mod_cast hspec
      have hdiv_eq : (-M - (n : ℝ) * (ρ + η)) / (p : ℝ) ^ (splitP p n).1 =
          -M / (p : ℝ) ^ (splitP p n).1 - (ρ + η) := by
        rw [hncast, sub_div, mul_div_cancel_left₀ _ hpe_pos.ne']
      rw [hdiv_eq] at hfrob
      have hM_div : -M / 2 ≤ -M / (p : ℝ) ^ (splitP p n).1 := by
        have h1 : M / (p : ℝ) ^ (splitP p n).1 ≤ M / 2 :=
          div_le_div_of_nonneg_left hM.le (by positivity) hpe_ge2
        linarith [neg_div ((p : ℝ) ^ (splitP p n).1) M, neg_div (2 : ℝ) M]
      exact hasValGe_imp_hasValGt v (by linarith) hfrob
    · exact hasValGt_zero v _
  have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hc1_ne hrem_gt
  exact ⟨hne, hval.trans hc1_val⟩

/-- Minimal non-$p$-divisible Newton-polygon edge predicate for `g : Polynomial L` at radius `r`:
`d ≥ 1`, `¬ p ∣ d`, `g.coeff d ≠ 0`, `addVal v (g.coeff d) + d * r < 0`, every positive term
`j ≥ 1` satisfies `v(g_j) + j r ≥ v(g_d) + d r`, and every strictly lower positive term
`1 ≤ j < d` satisfies `v(g_j) + j r > v(g_d) + d r`. -/
def HasMinEdgeNonP (g : Polynomial L) (r : ℝ) (d : ℕ) : Prop :=
  1 ≤ d ∧ ¬ p ∣ d ∧ g.coeff d ≠ 0 ∧
  addVal v (g.coeff d) + (d : ℝ) * r < 0 ∧
  (∀ j : ℕ, 1 ≤ j →
    HasValGe v (g.coeff j) (addVal v (g.coeff d) + (d : ℝ) * r - (j : ℝ) * r)) ∧
  (∀ j : ℕ, 1 ≤ j → j < d →
    HasValGt v (g.coeff j) (addVal v (g.coeff d) + (d : ℝ) * r - (j : ℝ) * r))

omit [Fact p.Prime] [CharP L p] in
/-- Every monomial $a X^d$ ($1 \le d$, $p \nmid d$, $a \ne 0$, $v(a) + d r < 0$) satisfies
`HasMinEdgeNonP`. -/
theorem hasMinEdgeNonP_monomial {a : L} {d : ℕ} {r : ℝ}
    (hd1 : 1 ≤ d) (hnd : ¬ p ∣ d) (ha : a ≠ 0) (hneg : addVal v a + (d : ℝ) * r < 0) :
    HasMinEdgeNonP v p (Polynomial.C a * Polynomial.X ^ d) r d := by
  have hcd : (Polynomial.C a * Polynomial.X ^ d).coeff d = a := by
    rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial_same]
  refine ⟨hd1, hnd, by rwa [hcd], by rwa [hcd], ?_, ?_⟩
  · intro j _
    rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Finsupp.single_apply]
    split_ifs with heq
    · subst heq; rw [Finsupp.single_eq_same]; exact Or.inr (by ring_nf; exact le_rfl)
    · exact hasValGe_zero v _
  · intro j _ hjlt
    rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Finsupp.single_apply,
      ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
    exact hasValGt_zero v _

/-- Every AS-reduced polynomial (`asReduce p g = g`) that is uncollapsed at `r` automatically
satisfies `∃ d, HasMinEdgeNonP v p g r d`! -/
theorem exists_hasMinEdgeNonP_of_reduced_uncollapsed [PerfectRing L p]
    {g : Polynomial L} {r : ℝ} (hred : asReduce p g = g)
    (huncol : ¬ IsCollapsedAt v p g r) :
    ∃ d : ℕ, HasMinEdgeNonP v p g r d := by
  classical
  have hex : ∃ j : ℕ, 1 ≤ j ∧ ¬ p ∣ j ∧ ¬ HasValGe v (g.coeff j) (-(j : ℝ) * r) := by
    by_contra hall; push Not at hall
    apply huncol; intro j hj hnd; rw [hred]; exact hall j hj hnd
  obtain ⟨j₀, hj₀1, _, hj₀_not⟩ := hex
  have hj₀_ne : g.coeff j₀ ≠ 0 := fun hz => hj₀_not (Or.inl hz)
  let S : Finset ℕ := g.support.erase 0
  have hS_ne : S.Nonempty := ⟨j₀, Finset.mem_erase.mpr ⟨by omega, Polynomial.mem_support_iff.mpr hj₀_ne⟩⟩
  let μ : ℝ := S.inf' hS_ne (fun j => addVal v (g.coeff j) + (j : ℝ) * r)
  have hμ_neg : μ < 0 := by
    have hle : μ ≤ addVal v (g.coeff j₀) + (j₀ : ℝ) * r :=
      Finset.inf'_le _ (Finset.mem_erase.mpr ⟨by omega, Polynomial.mem_support_iff.mpr hj₀_ne⟩)
    have hlt : addVal v (g.coeff j₀) < -(j₀ : ℝ) * r := by
      by_contra hge; push Not at hge; exact hj₀_not (Or.inr hge)
    linarith
  let F : Finset ℕ := S.filter (fun j => addVal v (g.coeff j) + (j : ℝ) * r = μ)
  have hF_ne : F.Nonempty := by
    obtain ⟨j, hjS, hjeq⟩ := Finset.exists_mem_eq_inf' hS_ne (fun j => addVal v (g.coeff j) + (j : ℝ) * r)
    exact ⟨j, Finset.mem_filter.mpr ⟨hjS, hjeq.symm⟩⟩
  let d : ℕ := F.min' hF_ne
  have hd_mem : d ∈ F := Finset.min'_mem F hF_ne
  have hd_S : d ∈ S := (Finset.mem_filter.mp hd_mem).1
  have hd_eq : addVal v (g.coeff d) + (d : ℝ) * r = μ := (Finset.mem_filter.mp hd_mem).2
  have hd0 : d ≠ 0 := (Finset.mem_erase.mp hd_S).1
  have hd_ne : g.coeff d ≠ 0 := Polynomial.mem_support_iff.mp (Finset.mem_erase.mp hd_S).2
  have hnd : ¬ p ∣ d := by
    intro hdvd
    have hz : g.coeff d = 0 := by rw [← hred]; exact asReduce_coeff_dvd p g hd0 hdvd
    exact hd_ne hz
  refine ⟨d, Nat.pos_of_ne_zero hd0, hnd, hd_ne, by rw [hd_eq]; exact hμ_neg, ?_, ?_⟩
  · intro j hj1
    by_cases hjc : g.coeff j = 0
    · exact Or.inl hjc
    · right
      have hjS : j ∈ S := Finset.mem_erase.mpr ⟨by omega, Polynomial.mem_support_iff.mpr hjc⟩
      have hle : μ ≤ addVal v (g.coeff j) + (j : ℝ) * r := Finset.inf'_le _ hjS
      rw [hd_eq]; linarith
  · intro j hj1 hjlt
    by_cases hjc : g.coeff j = 0
    · exact Or.inl hjc
    · right
      have hjS : j ∈ S := Finset.mem_erase.mpr ⟨by omega, Polynomial.mem_support_iff.mpr hjc⟩
      have hle : μ ≤ addVal v (g.coeff j) + (j : ℝ) * r := Finset.inf'_le _ hjS
      have hne_eq : addVal v (g.coeff j) + (j : ℝ) * r ≠ μ := by
        intro heq
        have hjF : j ∈ F := Finset.mem_filter.mpr ⟨hjS, heq⟩
        have hdle : d ≤ j := Finset.min'_le F j hjF
        omega
      rw [hd_eq]
      exact lt_of_le_of_ne (by linarith) (by intro he; apply hne_eq; linarith)

omit [Fact p.Prime] [CharP L p] in
/-- Strict dominance on a shrunken shell `r < r₀ < r + ε₁` for any polynomial with
`HasMinEdgeNonP v p g r d`. -/
private theorem exists_strict_dom_eps_of_hasMinEdgeNonP
    {g : Polynomial L} {r : ℝ} {d : ℕ} (hedge : HasMinEdgeNonP v p g r d) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧
      ∀ r₀ : ℝ, r < r₀ → r₀ < r + ε₁ →
        addVal v (g.coeff d) + (d : ℝ) * r₀ < 0 ∧
        ∃ γ_dom : ℝ, 0 < γ_dom ∧
          ∀ j : ℕ, 1 ≤ j → j ≠ d →
            HasValGe v (g.coeff j) (addVal v (g.coeff d) + (d : ℝ) * r₀ - (j : ℝ) * r₀ + γ_dom) := by
  classical
  obtain ⟨hd1, _, _, hneg, hge_all, hgt_lt⟩ := hedge
  set μ : ℝ := addVal v (g.coeff d) + (d : ℝ) * r
  let Lset : Finset ℕ := g.support.filter (fun j => 1 ≤ j ∧ j < d)
  have hex_gap : ∃ ε₁ : ℝ, 0 < ε₁ ∧ (d : ℝ) * ε₁ < -μ ∧
      ∀ j ∈ Lset, ((d : ℝ) - (j : ℝ)) * ε₁ < (addVal v (g.coeff j) + (j : ℝ) * r) - μ := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hμ_pos : 0 < -μ := by dsimp only [μ]; linarith
    by_cases hL : Lset = ∅
    · refine ⟨(-μ) / (2 * (d : ℝ)), by positivity, ?_, fun j hj => by rw [hL] at hj; simp at hj⟩
      have h1 : (d : ℝ) * ((-μ) / (2 * (d : ℝ))) = (-μ) / 2 := by field_simp
      linarith
    · have hL_ne : Lset.Nonempty := Finset.nonempty_iff_ne_empty.mpr hL
      let δ_min : ℝ := Lset.inf' hL_ne (fun j =>
        ((addVal v (g.coeff j) + (j : ℝ) * r) - μ) / ((d : ℝ) - (j : ℝ)))
      have hδ_pos : 0 < δ_min := by
        rw [Finset.lt_inf'_iff]
        intro j hj
        have ⟨hjS, hj1, hjlt⟩ := Finset.mem_filter.mp hj
        have hj_ne : g.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hjS
        have hgt := (hgt_lt j hj1 hjlt).resolve_left hj_ne
        have hdj_pos : (0 : ℝ) < (d : ℝ) - (j : ℝ) := by
          have : (j : ℝ) < (d : ℝ) := by exact_mod_cast hjlt
          linarith
        exact div_pos (by linarith) hdj_pos
      let ε₁ : ℝ := min ((-μ) / (2 * (d : ℝ))) (δ_min / 2)
      refine ⟨ε₁, lt_min (by positivity) (by positivity), ?_, ?_⟩
      · have hle : ε₁ ≤ (-μ) / (2 * (d : ℝ)) := min_le_left _ _
        have h1 : (d : ℝ) * ((-μ) / (2 * (d : ℝ))) = (-μ) / 2 := by field_simp
        nlinarith
      · intro j hj
        have ⟨_, _, hjlt⟩ := Finset.mem_filter.mp hj
        have hdj_pos : (0 : ℝ) < (d : ℝ) - (j : ℝ) := by
          have : (j : ℝ) < (d : ℝ) := by exact_mod_cast hjlt
          linarith
        have hle1 : ε₁ ≤ δ_min / 2 := min_le_right _ _
        have hle2 : δ_min ≤ ((addVal v (g.coeff j) + (j : ℝ) * r) - μ) / ((d : ℝ) - (j : ℝ)) :=
          Finset.inf'_le _ hj
        have hlt : ε₁ < ((addVal v (g.coeff j) + (j : ℝ) * r) - μ) / ((d : ℝ) - (j : ℝ)) := by
          linarith
        have hm := (lt_div_iff₀ hdj_pos).mp hlt
        linarith
  obtain ⟨ε₁, hε₁_pos, hε₁_neg, hε₁_lt⟩ := hex_gap
  refine ⟨ε₁, hε₁_pos, fun r₀ hr₀_gt hr₀_lt => ?_⟩
  have hε_pos : 0 < r₀ - r := sub_pos.mpr hr₀_gt
  have hε_lt : r₀ - r < ε₁ := by linarith
  have hneg0 : addVal v (g.coeff d) + (d : ℝ) * r₀ < 0 := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have : addVal v (g.coeff d) + (d : ℝ) * r₀ = μ + (d : ℝ) * (r₀ - r) := by dsimp only [μ]; ring
    rw [this]; nlinarith
  refine ⟨hneg0, ?_⟩
  let Sother : Finset ℕ := g.support.filter (fun j => 1 ≤ j ∧ j ≠ d)
  by_cases hSo : Sother = ∅
  · refine ⟨1, one_pos, fun j hj1 hjd => ?_⟩
    by_cases hjc : g.coeff j = 0
    · exact Or.inl hjc
    · exfalso
      have hmem : j ∈ Sother := Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hjc, hj1, hjd⟩
      rw [hSo] at hmem; simp at hmem
  · have hSo_ne : Sother.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSo
    let γ_dom : ℝ := Sother.inf' hSo_ne (fun j =>
      (addVal v (g.coeff j) + (j : ℝ) * r₀) - (addVal v (g.coeff d) + (d : ℝ) * r₀))
    have hγ_pos : 0 < γ_dom := by
      rw [Finset.lt_inf'_iff]
      intro j hj
      have ⟨hjS, hj1, hjd⟩ := Finset.mem_filter.mp hj
      have hj_ne : g.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hjS
      by_cases hjlt : j < d
      · have hjL : j ∈ Lset := Finset.mem_filter.mpr ⟨hjS, hj1, hjlt⟩
        have hgap := hε₁_lt j hjL
        have hdj_pos : (0 : ℝ) < (d : ℝ) - (j : ℝ) := by
          have : (j : ℝ) < (d : ℝ) := by exact_mod_cast hjlt
          linarith
        have h1 : ((d : ℝ) - (j : ℝ)) * (r₀ - r) < ((d : ℝ) - (j : ℝ)) * ε₁ :=
          mul_lt_mul_of_pos_left hε_lt hdj_pos
        have hrew : (addVal v (g.coeff j) + (j : ℝ) * r₀) - (addVal v (g.coeff d) + (d : ℝ) * r₀) =
            ((addVal v (g.coeff j) + (j : ℝ) * r) - μ) - ((d : ℝ) - (j : ℝ)) * (r₀ - r) := by
          dsimp only [μ]; ring
        rw [hrew]; linarith
      · have hjgt : d < j := by omega
        have hge := (hge_all j hj1).resolve_left hj_ne
        have hjd_pos : (0 : ℝ) < (j : ℝ) - (d : ℝ) := by
          have : (d : ℝ) < (j : ℝ) := by exact_mod_cast hjgt
          linarith
        have hrew : (addVal v (g.coeff j) + (j : ℝ) * r₀) - (addVal v (g.coeff d) + (d : ℝ) * r₀) =
            ((addVal v (g.coeff j) + (j : ℝ) * r) - μ) + ((j : ℝ) - (d : ℝ)) * (r₀ - r) := by
          dsimp only [μ]; ring
        rw [hrew]; nlinarith
    refine ⟨γ_dom, hγ_pos, fun j hj1 hjd => ?_⟩
    by_cases hjc : g.coeff j = 0
    · exact Or.inl hjc
    · right
      have hmem : j ∈ Sother := Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hjc, hj1, hjd⟩
      have hle : γ_dom ≤ (addVal v (g.coeff j) + (j : ℝ) * r₀) - (addVal v (g.coeff d) + (d : ℝ) * r₀) :=
        Finset.inf'_le _ hmem
      linarith

/-- Helper: for any nonzero polynomial `g₂` and radius `r`, there exists `ε₂ > 0` such that
at EVERY `r₀ ∈ (r, r + ε₂)`, `g₂` achieves a single strictly dominant term of valuation
`ν₂(r₀) = addVal v (g₂.coeff s) + s * r₀` (with `addVal v (g₂.coeff s) + s * r` equal to the
minimum over `g₂.support`), so for ANY `Z₀` with `addVal v Z₀ = r₀`,
`g₂.eval Z₀ ≠ 0 ∧ addVal v (g₂.eval Z₀) = ν₂(r₀)` and `∀ j, HasValGe v (g₂.coeff j * Z₀^j) (ν₂(r₀))`! -/
private theorem exists_poly_dom_shell
    {g₂ : Polynomial L} (hg₂ : g₂ ≠ 0) (r : ℝ) :
    ∃ (s : ℕ) (ε₂ : ℝ),
      g₂.coeff s ≠ 0 ∧ 0 < ε₂ ∧
      (∀ j : ℕ, HasValGe v (g₂.coeff j) (addVal v (g₂.coeff s) + (s : ℝ) * r - (j : ℝ) * r)) ∧
      ∀ Z₀ : L, Z₀ ≠ 0 → r < addVal v Z₀ → addVal v Z₀ < r + ε₂ →
        g₂.eval Z₀ ≠ 0 ∧
        addVal v (g₂.eval Z₀) = addVal v (g₂.coeff s) + (s : ℝ) * addVal v Z₀ ∧
        (∀ j : ℕ, HasValGe v (g₂.coeff j * Z₀ ^ j) (addVal v (g₂.coeff s) + (s : ℝ) * addVal v Z₀)) := by
  classical
  have hS_ne : g₂.support.Nonempty := Polynomial.support_nonempty.mpr hg₂
  let ν : ℝ := g₂.support.inf' hS_ne (fun j => addVal v (g₂.coeff j) + (j : ℝ) * r)
  let F : Finset ℕ := g₂.support.filter (fun j => addVal v (g₂.coeff j) + (j : ℝ) * r = ν)
  have hF_ne : F.Nonempty := by
    obtain ⟨j, hjS, hjeq⟩ := Finset.exists_mem_eq_inf' hS_ne (fun j => addVal v (g₂.coeff j) + (j : ℝ) * r)
    exact ⟨j, Finset.mem_filter.mpr ⟨hjS, hjeq.symm⟩⟩
  let s : ℕ := F.min' hF_ne
  have hs_mem : s ∈ F := Finset.min'_mem F hF_ne
  have hs_ne : g₂.coeff s ≠ 0 := Polynomial.mem_support_iff.mp (Finset.mem_filter.mp hs_mem).1
  have hs_eq : addVal v (g₂.coeff s) + (s : ℝ) * r = ν := (Finset.mem_filter.mp hs_mem).2
  have hge_all : ∀ j : ℕ, HasValGe v (g₂.coeff j) (ν - (j : ℝ) * r) := by
    intro j
    by_cases hjc : g₂.coeff j = 0
    · exact Or.inl hjc
    · right
      have hle : ν ≤ addVal v (g₂.coeff j) + (j : ℝ) * r :=
        Finset.inf'_le _ (Polynomial.mem_support_iff.mpr hjc)
      linarith
  have hgt_lt : ∀ j : ℕ, j < s → HasValGt v (g₂.coeff j) (ν - (j : ℝ) * r) := by
    intro j hjlt
    by_cases hjc : g₂.coeff j = 0
    · exact Or.inl hjc
    · right
      have hjS := Polynomial.mem_support_iff.mpr hjc
      have hle : ν ≤ addVal v (g₂.coeff j) + (j : ℝ) * r := Finset.inf'_le _ hjS
      have hne_eq : addVal v (g₂.coeff j) + (j : ℝ) * r ≠ ν := by
        intro heq
        have hjF : j ∈ F := Finset.mem_filter.mpr ⟨hjS, heq⟩
        have hsle : s ≤ j := Finset.min'_le F j hjF
        omega
      exact lt_of_le_of_ne (by linarith) (by intro he; apply hne_eq; linarith)
  let Lset : Finset ℕ := g₂.support.filter (fun j => j < s)
  have hex_eps : ∃ ε₂ : ℝ, 0 < ε₂ ∧
      ∀ j ∈ Lset, ((s : ℝ) - (j : ℝ)) * ε₂ < (addVal v (g₂.coeff j) + (j : ℝ) * r) - ν := by
    by_cases hL : Lset = ∅
    · exact ⟨1, one_pos, fun j hj => by rw [hL] at hj; simp at hj⟩
    · have hL_ne : Lset.Nonempty := Finset.nonempty_iff_ne_empty.mpr hL
      let δ_min : ℝ := Lset.inf' hL_ne (fun j =>
        ((addVal v (g₂.coeff j) + (j : ℝ) * r) - ν) / ((s : ℝ) - (j : ℝ)))
      have hδ_pos : 0 < δ_min := by
        rw [Finset.lt_inf'_iff]
        intro j hj
        have ⟨hjS, hjlt⟩ := Finset.mem_filter.mp hj
        have hj_ne := Polynomial.mem_support_iff.mp hjS
        have hgt := (hgt_lt j hjlt).resolve_left hj_ne
        have hsj_pos : (0 : ℝ) < (s : ℝ) - (j : ℝ) := by
          have : (j : ℝ) < (s : ℝ) := by exact_mod_cast hjlt
          linarith
        exact div_pos (by linarith) hsj_pos
      refine ⟨δ_min / 2, by linarith, fun j hj => ?_⟩
      have ⟨_, hjlt⟩ := Finset.mem_filter.mp hj
      have hsj_pos : (0 : ℝ) < (s : ℝ) - (j : ℝ) := by
        have : (j : ℝ) < (s : ℝ) := by exact_mod_cast hjlt
        linarith
      have hle : δ_min ≤ ((addVal v (g₂.coeff j) + (j : ℝ) * r) - ν) / ((s : ℝ) - (j : ℝ)) :=
        Finset.inf'_le _ hj
      have hlt : δ_min / 2 < ((addVal v (g₂.coeff j) + (j : ℝ) * r) - ν) / ((s : ℝ) - (j : ℝ)) := by
        linarith
      linarith [(lt_div_iff₀ hsj_pos).mp hlt]
  obtain ⟨ε₂, hε₂_pos, hε₂_lt⟩ := hex_eps
  refine ⟨s, ε₂, hs_ne, hε₂_pos, by rwa [hs_eq], fun Z₀ hZ₀ hr₀_gt hr₀_lt => ?_⟩
  set r₀ : ℝ := addVal v Z₀
  have hε_pos : 0 < r₀ - r := sub_pos.mpr hr₀_gt
  have hε_lt : r₀ - r < ε₂ := by linarith
  have hlead_ne : g₂.coeff s * Z₀ ^ s ≠ 0 := mul_ne_zero hs_ne (pow_ne_zero s hZ₀)
  have hlead_val : addVal v (g₂.coeff s * Z₀ ^ s) = addVal v (g₂.coeff s) + (s : ℝ) * r₀ := by
    rw [addVal_mul v hs_ne (pow_ne_zero s hZ₀), addVal_pow v hZ₀ s]
  have hother_gt : ∀ j : ℕ, j ≠ s →
      HasValGt v (g₂.coeff j * Z₀ ^ j) (addVal v (g₂.coeff s) + (s : ℝ) * r₀) := by
    intro j hjs
    by_cases hjc : g₂.coeff j = 0
    · rw [hjc, zero_mul]; exact hasValGt_zero v _
    · right
      rw [addVal_mul v hjc (pow_ne_zero j hZ₀), addVal_pow v hZ₀ j]
      by_cases hjlt : j < s
      · have hjL : j ∈ Lset := Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hjc, hjlt⟩
        have hgap := hε₂_lt j hjL
        have hsj_pos : (0 : ℝ) < (s : ℝ) - (j : ℝ) := by
          have : (j : ℝ) < (s : ℝ) := by exact_mod_cast hjlt
          linarith
        have h1 : ((s : ℝ) - (j : ℝ)) * (r₀ - r) < ((s : ℝ) - (j : ℝ)) * ε₂ :=
          mul_lt_mul_of_pos_left hε_lt hsj_pos
        have hrew : (addVal v (g₂.coeff j) + (j : ℝ) * r₀) - (addVal v (g₂.coeff s) + (s : ℝ) * r₀) =
            ((addVal v (g₂.coeff j) + (j : ℝ) * r) - ν) - ((s : ℝ) - (j : ℝ)) * (r₀ - r) := by
          rw [← hs_eq]; ring
        linarith
      · have hjgt : s < j := by omega
        have hge := (hge_all j).resolve_left hjc
        have hjs_pos : (0 : ℝ) < (j : ℝ) - (s : ℝ) := by
          have : (s : ℝ) < (j : ℝ) := by exact_mod_cast hjgt
          linarith
        have hrew : (addVal v (g₂.coeff j) + (j : ℝ) * r₀) - (addVal v (g₂.coeff s) + (s : ℝ) * r₀) =
            ((addVal v (g₂.coeff j) + (j : ℝ) * r) - ν) + ((j : ℝ) - (s : ℝ)) * (r₀ - r) := by
          rw [← hs_eq]; ring
        nlinarith
  have hev_split : g₂.eval Z₀ = g₂.coeff s * Z₀ ^ s +
      ∑ j ∈ g₂.support.erase s, g₂.coeff j * Z₀ ^ j := by
    rw [Polynomial.eval_eq_sum]
    exact (Finset.add_sum_erase _ _ (Polynomial.mem_support_iff.mpr hs_ne)).symm
  have hsum_gt : HasValGt v (∑ j ∈ g₂.support.erase s, g₂.coeff j * Z₀ ^ j)
      (addVal v (g₂.coeff s * Z₀ ^ s)) := by
    rw [hlead_val]
    apply hasValGt_sum
    intro j hj
    exact hother_gt j (Finset.mem_erase.mp hj).1
  have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hlead_ne hsum_gt
  rw [← hev_split] at hne hval
  rw [hlead_val] at hval
  refine ⟨hne, hval, fun j => ?_⟩
  by_cases hjs : j = s
  · subst hjs; exact Or.inr (le_of_eq hlead_val.symm)
  · exact hasValGt_imp_hasValGe v (hother_gt j hjs)

/-- Helper: uniform Lipschitz bound for `g(Z₀ W) - g(Z₀ W')` on `HasValGe v W 0`, `HasValGe v W' 0`. -/
private theorem hasValGe_eval_scale_sub
    (g : Polynomial L) (Z₀ : L) (M : ℝ)
    (hM : ∀ j : ℕ, HasValGe v (g.coeff j * Z₀ ^ j) M)
    {W W' : L} {τ : ℝ} (hW : HasValGe v W 0) (hW' : HasValGe v W' 0)
    (hdiff : HasValGe v (W - W') τ) :
    HasValGe v (g.eval (Z₀ * W) - g.eval (Z₀ * W')) (M + τ) := by
  have heq : g.eval (Z₀ * W) - g.eval (Z₀ * W') =
      ∑ j ∈ g.support, (g.coeff j * Z₀ ^ j) * (W ^ j - W' ^ j) := by
    simp only [Polynomial.eval_eq_sum, Polynomial.sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _; rw [mul_pow, mul_pow]; ring
  rw [heq]
  apply hasValGe_sum
  intro j _
  rw [pow_sub_pow_eq_mul_sum W W' j]
  have hsum_ge0 : HasValGe v (∑ i ∈ Finset.range j, W ^ i * W' ^ (j - 1 - i)) 0 := by
    apply hasValGe_sum; intro i _
    have h1 : HasValGe v (W ^ i) 0 := by simpa using CoupledAS.hasValGe_pow v hW i
    have h2 : HasValGe v (W' ^ (j - 1 - i)) 0 := by simpa using CoupledAS.hasValGe_pow v hW' (j - 1 - i)
    simpa using CoupledAS.hasValGe_mul v h1 h2
  have hm := CoupledAS.hasValGe_mul v (hM j) (CoupledAS.hasValGe_mul v hdiff hsum_ge0)
  simpa [add_assoc] using hm

/-- **CORE ENGINE (Chord-Newton Curve-to-Polynomial Surjectivity Transfer):**
Given a shifted polynomial `g₁ = shiftPoly f₁ x₀` with strictly dominant non-$p$ monomial `a_d Z^d`
on the shell `v(Z₀) = r₀ > r` (`Z₀ = a_d^m u₀^p`, `p * e = 1 + m * d`, `S₀ = a_d Z₀^d = (a_d^e u₀^d)^p`,
`v(S₀) < 0`), a constant shift `z₁α` making `v(wp(z₁α) + α - g₁(0)) ≥ γ_α` (`γ_α > v(S₀)`),
and ANY `η > 0`:
for ANY `m_r` coupled Row-2 equations `(f₂, f₃)` and ANY `q` auxiliary $W_1$ polynomial rows `h`,
choosing `K : ℕ` sufficiently large yields pure polynomials `Q_K : Fin (m_r + q) → Polynomial L`
such that whenever `collapsedSubspace v p Q_K (addVal v u₀ + η) = ⊥`, EVERY target tuple
`(β, γ_t)` is simultaneously realized on the curve `wp p z₁ = f₁(x) - α` in `B°(x₀, r)`! -/
private theorem chord_newton_curve_transfer [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHenselRoot : HasHenselSimpleRoot v)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {f₁ : Polynomial L} {x₀ : L} {r : ℝ}
    {d e m : ℕ} (hd1 : 1 ≤ d) (hnd : ¬ p ∣ d) (hpem : p * e = 1 + m * d)
    {u₀ : L} (hu₀ : u₀ ≠ 0)
    (ha_ne : (shiftPoly f₁ x₀).coeff d ≠ 0)
    (hr₀_gt : r < addVal v (((shiftPoly f₁ x₀).coeff d) ^ m * u₀ ^ p))
    (hS₀_neg : addVal v (((shiftPoly f₁ x₀).coeff d) *
      ((((shiftPoly f₁ x₀).coeff d) ^ m * u₀ ^ p) ^ d)) < 0)
    {γ_dom : ℝ} (hγ_dom : 0 < γ_dom)
    (hdom : ∀ j : ℕ, 1 ≤ j → j ≠ d →
      HasValGe v ((shiftPoly f₁ x₀).coeff j)
        (addVal v ((shiftPoly f₁ x₀).coeff d) +
          (d : ℝ) * addVal v (((shiftPoly f₁ x₀).coeff d) ^ m * u₀ ^ p) -
          (j : ℝ) * addVal v (((shiftPoly f₁ x₀).coeff d) ^ m * u₀ ^ p) + γ_dom))
    {α z₁α : L} {γ_α : ℝ} (hγ_α : 0 < γ_α)
    (hresα : HasValGe v (wp p z₁α + (α - (shiftPoly f₁ x₀).coeff 0))
      (addVal v (((shiftPoly f₁ x₀).coeff d) *
        ((((shiftPoly f₁ x₀).coeff d) ^ m * u₀ ^ p) ^ d)) + γ_α))
    {η : ℝ} (hη : 0 < η)
    {m_r q : ℕ} (f₂ f₃ : Fin m_r → Polynomial L) (haux : Fin q → Polynomial L) :
    let g₁ := shiftPoly f₁ x₀
    let a_d := g₁.coeff d
    let Z₀ := a_d ^ m * u₀ ^ p
    let S₀ := a_d * Z₀ ^ d
    let E_fixed : Polynomial L :=
      ∑ j ∈ g₁.support.filter (fun j => 1 ≤ j ∧ j ≠ d),
        Polynomial.monomial j (S₀⁻¹ * (g₁.coeff j * Z₀ ^ j))
    let C_delta : Polynomial L :=
      Polynomial.C (S₀⁻¹ * (wp p z₁α + (α - g₁.coeff 0))) +
      ((1 + Polynomial.C (u₀⁻¹ ^ p) * Polynomial.X ^ p) ^ d - 1) -
      Polynomial.C (S₀⁻¹ * a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d
    let γ₁ : ℝ := min (min γ_dom γ_α) (min (-(p - 1 : ℝ) * addVal v S₀ / (p : ℝ)) ((p : ℝ) * η))
    0 < γ₁ ∧
    (∀ j : ℕ, HasValGe v (E_fixed.coeff j) γ₁) ∧
    HasGaussBound v C_delta (addVal v u₀ + η) γ₁ ∧
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      let W_K := chordNewtonPoly d E_fixed C_delta K
      let Z_K := Polynomial.C Z₀ * W_K
      let z1_poly := Polynomial.C z₁α + Polynomial.C (a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d
      let Q : Fin (m_r + q) → Polynomial L :=
        Fin.append
          (fun i => z1_poly * (shiftPoly (f₂ i) x₀).comp Z_K + (shiftPoly (f₃ i) x₀).comp Z_K)
          (fun j => (shiftPoly (haux j) x₀).comp Z_K)
      collapsedSubspace v p Q (addVal v u₀ + η) = ⊥ →
      ∀ (β : Fin m_r → L) (γ_t : Fin q → L),
        ∃ x z₁ : L, HasValGt v (x - x₀) r ∧ wp p z₁ = f₁.eval x - α ∧
          (∀ i : Fin m_r, ASEq p (z₁ * (f₂ i).eval x + (f₃ i).eval x) (β i)) ∧
          (∀ j : Fin q, ASEq p ((haux j).eval x) (γ_t j)) := by
  classical
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  intro g₁ a_d Z₀ S₀ E_fixed C_delta γ₁
  have hZ₀_ne : Z₀ ≠ 0 := mul_ne_zero (pow_ne_zero m ha_ne) (pow_ne_zero p hu₀)
  have hS₀_ne : S₀ ≠ 0 := mul_ne_zero ha_ne (pow_ne_zero d hZ₀_ne)
  have hS₀_pow : S₀ = (a_d ^ e * u₀ ^ d) ^ p := by
    dsimp only [S₀, Z₀]
    rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_succ', mul_pow, ← pow_mul, ← pow_mul,
      show m * d + 1 = p * e by omega, mul_comm d p, mul_comm e p]
  have hS₀_val : addVal v S₀ = addVal v a_d + (d : ℝ) * addVal v Z₀ := by
    dsimp only [S₀]; rw [addVal_mul v ha_ne (pow_ne_zero d hZ₀_ne), addVal_pow v hZ₀_ne d]
  have haeu_ne : a_d ^ e * u₀ ^ d ≠ 0 := mul_ne_zero (pow_ne_zero e ha_ne) (pow_ne_zero d hu₀)
  have haeu_val : addVal v (a_d ^ e * u₀ ^ d) = addVal v S₀ / (p : ℝ) := by
    have h := congrArg (addVal v) hS₀_pow
    rw [addVal_pow v haeu_ne p] at h
    exact eq_div_of_mul_eq hp_pos.ne' (by linarith)
  have hγS_pos : 0 < -(p - 1 : ℝ) * addVal v S₀ / (p : ℝ) := by
    apply div_pos _ hp_pos; nlinarith
  have hγ₁_pos : 0 < γ₁ := lt_min (lt_min hγ_dom hγ_α) (lt_min hγS_pos (by nlinarith))
  have hγ₁_dom : γ₁ ≤ γ_dom := le_trans (min_le_left _ _) (min_le_left _ _)
  have hγ₁_α : γ₁ ≤ γ_α := le_trans (min_le_left _ _) (min_le_right _ _)
  have hγ₁_S : γ₁ ≤ -(p - 1 : ℝ) * addVal v S₀ / (p : ℝ) :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hγ₁_pη : γ₁ ≤ (p : ℝ) * η := le_trans (min_le_right _ _) (min_le_right _ _)
  have hEf_ge : ∀ j : ℕ, HasValGe v (E_fixed.coeff j) γ₁ := by
    intro j
    dsimp only [E_fixed]
    rw [poly_sum_coeff]
    apply hasValGe_sum
    intro k hk
    rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    split_ifs with heq
    · subst heq
      have ⟨_, hk1, hkd⟩ := Finset.mem_filter.mp hk
      have hgk := hdom k hk1 hkd
      have hZ_pow : HasValGe v (Z₀ ^ k) ((k : ℝ) * addVal v Z₀) :=
        Or.inr (le_of_eq (addVal_pow v hZ₀_ne k).symm)
      have hSinv : HasValGe v S₀⁻¹ (-addVal v S₀) :=
        Or.inr (le_of_eq (CoupledAS.addVal_inv v hS₀_ne).symm)
      have hm := CoupledAS.hasValGe_mul v hSinv (CoupledAS.hasValGe_mul v hgk hZ_pow)
      rw [hS₀_val] at hm
      exact CoupledAS.hasValGe_mono v (by linarith) hm
    · exact hasValGe_zero v _
  set ρ' : ℝ := addVal v u₀ + η
  have hC_gb : HasGaussBound v C_delta ρ' γ₁ := by
    dsimp only [C_delta]
    have h1 : HasGaussBound v (Polynomial.C (S₀⁻¹ * (wp p z₁α + (α - g₁.coeff 0)))) ρ' γ₁ := by
      apply hasGaussBound_C
      have hSinv : HasValGe v S₀⁻¹ (-addVal v S₀) :=
        Or.inr (le_of_eq (CoupledAS.addVal_inv v hS₀_ne).symm)
      have hm := CoupledAS.hasValGe_mul v hSinv hresα
      exact CoupledAS.hasValGe_mono v (by linarith) hm
    have h2 : HasGaussBound v ((1 + Polynomial.C (u₀⁻¹ ^ p) * Polynomial.X ^ p) ^ d - 1) ρ' γ₁ := by
      rw [one_add_pow_sub_one]
      have hU : HasGaussBound v (Polynomial.C (u₀⁻¹ ^ p) * Polynomial.X ^ p) ρ' ((p : ℝ) * η) := by
        have hup : HasValGe v (u₀⁻¹ ^ p) (-(p : ℝ) * addVal v u₀) := by
          right; rw [addVal_pow v (inv_ne_zero hu₀) p, CoupledAS.addVal_inv v hu₀]; linarith
        have hXp : HasGaussBound v ((Polynomial.X : Polynomial L) ^ p) ρ' ((p : ℝ) * ρ') :=
          hasGaussBound_pow v (hasGaussBound_X v ρ') p
        have hm := hasGaussBound_C_mul v hup hXp
        exact hasGaussBound_mono v (by dsimp only [ρ']; nlinarith) hm
      apply hasGaussBound_sum
      intro j hj
      have hj1 : 1 ≤ j := Nat.pos_of_ne_zero (Finset.mem_erase.mp hj).1
      have hUj := hasGaussBound_pow v hU j
      have hch : HasGaussBound v ((Nat.choose d j : ℕ) : Polynomial L) ρ' 0 := by
        simpa [Polynomial.C_eq_natCast] using hasGaussBound_C v (hasValGe_natCast v p (Nat.choose d j))
      have hm := hasGaussBound_mul v hUj hch
      rw [add_zero] at hm
      have hj1r : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      exact hasGaussBound_mono v (by nlinarith) hm
    have h3 : HasGaussBound v (Polynomial.C (S₀⁻¹ * a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d) ρ' γ₁ := by
      have huX : HasGaussBound v (Polynomial.C u₀ + Polynomial.X) ρ' (addVal v u₀) :=
        hasGaussBound_add v (hasGaussBound_C v (Or.inr le_rfl))
          (hasGaussBound_mono v (by dsimp only [ρ']; linarith) (hasGaussBound_X v ρ'))
      have huXd := hasGaussBound_pow v huX d
      have hc_ge : HasValGe v (S₀⁻¹ * a_d ^ e) (-addVal v S₀ + (e : ℝ) * addVal v a_d) := by
        right
        rw [addVal_mul v (inv_ne_zero hS₀_ne) (pow_ne_zero e ha_ne),
          CoupledAS.addVal_inv v hS₀_ne, addVal_pow v ha_ne e]
      have hm := hasGaussBound_C_mul v hc_ge huXd
      have hval_eq : (-addVal v S₀ + (e : ℝ) * addVal v a_d) + (d : ℝ) * addVal v u₀ =
          -(p - 1 : ℝ) * addVal v S₀ / (p : ℝ) := by
        have h1 : (e : ℝ) * addVal v a_d + (d : ℝ) * addVal v u₀ = addVal v S₀ / (p : ℝ) := by
          rw [← haeu_val, addVal_mul v (pow_ne_zero e ha_ne) (pow_ne_zero d hu₀),
            addVal_pow v ha_ne e, addVal_pow v hu₀ d]
        have : -addVal v S₀ + addVal v S₀ / (p : ℝ) = -(p - 1 : ℝ) * addVal v S₀ / (p : ℝ) := by
          field_simp; ring
        linarith
      rw [hval_eq] at hm
      exact hasGaussBound_mono v hγ₁_S hm
    exact hasGaussBound_sub v (hasGaussBound_add v h1 h2) h3
  refine ⟨hγ₁_pos, hEf_ge, hC_gb, ?_⟩
  -- Uniform lower bounds for Lipschitz error of `(f₂, f₃, haux)` on `v(W) ≥ 0`!
  have hM2 : ∀ i : Fin m_r, ∃ M : ℝ, ∀ j : ℕ, HasValGe v ((shiftPoly (f₂ i) x₀).coeff j * Z₀ ^ j) M := by
    intro i
    let s2 := (shiftPoly (f₂ i) x₀).support
    by_cases he : s2 = ∅
    · refine ⟨0, fun j => ?_⟩
      have h0 : shiftPoly (f₂ i) x₀ = 0 := Polynomial.support_eq_empty.mp he
      rw [h0, Polynomial.coeff_zero, zero_mul]; exact hasValGe_zero v _
    · have hne : s2.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
      refine ⟨s2.inf' hne (fun j => addVal v ((shiftPoly (f₂ i) x₀).coeff j * Z₀ ^ j)), fun j => ?_⟩
      by_cases hj : (shiftPoly (f₂ i) x₀).coeff j = 0
      · rw [hj, zero_mul]; exact hasValGe_zero v _
      · exact Or.inr (Finset.inf'_le _ (Polynomial.mem_support_iff.mpr hj))
  have hM3 : ∀ i : Fin m_r, ∃ M : ℝ, ∀ j : ℕ, HasValGe v ((shiftPoly (f₃ i) x₀).coeff j * Z₀ ^ j) M := by
    intro i
    let s3 := (shiftPoly (f₃ i) x₀).support
    by_cases he : s3 = ∅
    · refine ⟨0, fun j => ?_⟩
      have h0 : shiftPoly (f₃ i) x₀ = 0 := Polynomial.support_eq_empty.mp he
      rw [h0, Polynomial.coeff_zero, zero_mul]; exact hasValGe_zero v _
    · have hne : s3.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
      refine ⟨s3.inf' hne (fun j => addVal v ((shiftPoly (f₃ i) x₀).coeff j * Z₀ ^ j)), fun j => ?_⟩
      by_cases hj : (shiftPoly (f₃ i) x₀).coeff j = 0
      · rw [hj, zero_mul]; exact hasValGe_zero v _
      · exact Or.inr (Finset.inf'_le _ (Polynomial.mem_support_iff.mpr hj))
  have hMh : ∀ j : Fin q, ∃ M : ℝ, ∀ n : ℕ, HasValGe v ((shiftPoly (haux j) x₀).coeff n * Z₀ ^ n) M := by
    intro j
    let sh := (shiftPoly (haux j) x₀).support
    by_cases he : sh = ∅
    · refine ⟨0, fun n => ?_⟩
      have h0 : shiftPoly (haux j) x₀ = 0 := Polynomial.support_eq_empty.mp he
      rw [h0, Polynomial.coeff_zero, zero_mul]; exact hasValGe_zero v _
    · have hne : sh.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
      refine ⟨sh.inf' hne (fun n => addVal v ((shiftPoly (haux j) x₀).coeff n * Z₀ ^ n)), fun n => ?_⟩
      by_cases hn : (shiftPoly (haux j) x₀).coeff n = 0
      · rw [hn, zero_mul]; exact hasValGe_zero v _
      · exact Or.inr (Finset.inf'_le _ (Polynomial.mem_support_iff.mpr hn))
  choose M2 hM2_spec using hM2
  choose M3 hM3_spec using hM3
  choose Mh hMh_spec using hMh
  -- Lower bound `Mz1` for `z₁(δ) = z₁α + a_d^e (u₀ + δ)^d` on `v(δ) > ρ'`!
  let Mz1 : ℝ := min (if z₁α = 0 then 0 else addVal v z₁α) (addVal v S₀ / (p : ℝ))
  -- Combine all bounds into one uniform constant `C_all`!
  let C_all : ℝ :=
    min (Finset.univ.fold min 0 (fun i : Fin m_r => min (Mz1 + M2 i) (M3 i)))
        (Finset.univ.fold min 0 (fun j : Fin q => Mh j))
  have hC_all_2 (i : Fin m_r) : C_all ≤ Mz1 + M2 i := by
    have h1 : C_all ≤ Finset.univ.fold min 0 (fun i : Fin m_r => min (Mz1 + M2 i) (M3 i)) := min_le_left _ _
    have h2 : Finset.univ.fold min 0 (fun i : Fin m_r => min (Mz1 + M2 i) (M3 i)) ≤ min (Mz1 + M2 i) (M3 i) :=
      fold_min_le_of_mem Finset.univ 0 _ (Finset.mem_univ i)
    exact le_trans h1 (le_trans h2 (min_le_left _ _))
  have hC_all_3 (i : Fin m_r) : C_all ≤ M3 i := by
    have h1 : C_all ≤ Finset.univ.fold min 0 (fun i : Fin m_r => min (Mz1 + M2 i) (M3 i)) := min_le_left _ _
    have h2 : Finset.univ.fold min 0 (fun i : Fin m_r => min (Mz1 + M2 i) (M3 i)) ≤ min (Mz1 + M2 i) (M3 i) :=
      fold_min_le_of_mem Finset.univ 0 _ (Finset.mem_univ i)
    exact le_trans h1 (le_trans h2 (min_le_right _ _))
  have hC_all_h (j : Fin q) : C_all ≤ Mh j := by
    have h1 : C_all ≤ Finset.univ.fold min 0 (fun j : Fin q => Mh j) := min_le_right _ _
    have h2 : Finset.univ.fold min 0 (fun j : Fin q => Mh j) ≤ Mh j :=
      fold_min_le_of_mem Finset.univ 0 _ (Finset.mem_univ j)
    exact le_trans h1 h2
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((-C_all) / γ₁)
  refine ⟨K₀, fun K hKK₀ => ?_⟩
  intro W_K Z_K z1_poly Q hbot β γ_t
  have hbot_sh : collapsedSubspace v p (fun k => shiftPoly (Q k) 0) ρ' = ⊥ := by
    have hsh : (fun k : Fin (m_r + q) => shiftPoly (Q k) 0) = Q := by
      funext k; unfold shiftPoly; simp
    rwa [hsh]
  obtain ⟨δ, hδ_gt, hδ_sol⟩ :=
    nonresonant_coupled_AS_surjective v p hHensel hNontriv Q 0 ρ' hbot_sh (Fin.append β γ_t)
  rw [sub_zero] at hδ_gt
  -- Evaluate `C_delta` at `δ`: `HasValGe v (C_delta.eval δ) γ₁`!
  have hCδ_ge : HasValGe v (C_delta.eval δ) γ₁ := by
    rw [Polynomial.eval_eq_sum]
    apply hasValGe_sum
    intro n _
    have hm := CoupledAS.hasValGe_mul v (hC_gb n) (CoupledAS.hasValGe_pow v (hasValGt_imp_hasValGe v hδ_gt) n)
    exact CoupledAS.hasValGe_mono v (by ring_nf; exact le_rfl) hm
  -- Apply `hensel_root_of_pow_d_sub_one_add` to `E_δ := E_fixed - C (C_delta.eval δ)`!
  let E_δ : Polynomial L := E_fixed - Polynomial.C (C_delta.eval δ)
  have hEδ_ge : ∀ j : ℕ, HasValGe v (E_δ.coeff j) γ₁ := by
    intro j
    dsimp only [E_δ]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C]
    split_ifs
    · exact CoupledAS.hasValGe_sub v (hEf_ge j) hCδ_ge
    · simpa using hEf_ge j
  obtain ⟨w, hw_root', hw1⟩ :=
    hensel_root_of_pow_d_sub_one_add v p hHenselRoot hd1 hnd hγ₁_pos hEδ_ge
  have hw_root : w ^ d - 1 + E_fixed.eval w - C_delta.eval δ = 0 := by
    have : E_δ.eval w = E_fixed.eval w - C_delta.eval δ := by simp [E_δ]
    rw [this] at hw_root'; linear_combination hw_root'
  -- Exact Chord-Newton error bound at `K`:
  have herr_W : HasValGe v (W_K.eval δ - w) (((K + 1 : ℕ) : ℝ) * γ₁) :=
    chord_newton_uniform_contraction v p hd1 hnd hγ₁_pos hEf_ge hw_root hw1 K
  have hW_K_ge0 : HasValGe v (W_K.eval δ) 0 := by
    have hgb := chordNewtonPoly_sub_one_gaussBound v p hnd hγ₁_pos hEf_ge hC_gb K
    have hsub : HasValGe v ((W_K - 1).eval δ) γ₁ := by
      rw [Polynomial.eval_eq_sum]
      apply hasValGe_sum; intro n _
      have hm := CoupledAS.hasValGe_mul v (hgb n) (CoupledAS.hasValGe_pow v (hasValGt_imp_hasValGe v hδ_gt) n)
      exact CoupledAS.hasValGe_mono v (by ring_nf; exact le_rfl) hm
    have heq : W_K.eval δ = 1 + (W_K - 1).eval δ := by simp
    rw [heq]
    exact CoupledAS.hasValGe_add v (Or.inr (le_of_eq (addVal_one v).symm))
      (CoupledAS.hasValGe_mono v hγ₁_pos.le hsub)
  have hw_ge0 : HasValGe v w 0 := by
    have heq : w = 1 + (w - 1) := by ring
    rw [heq]
    exact CoupledAS.hasValGe_add v (Or.inr (le_of_eq (addVal_one v).symm))
      (CoupledAS.hasValGe_mono v hγ₁_pos.le hw1)
  have hprec_pos : 0 < C_all + ((K + 1 : ℕ) : ℝ) * γ₁ := by
    have h1 : -C_all < (K₀ : ℝ) * γ₁ := (div_lt_iff₀ hγ₁_pos).mp hK₀
    have h2 : (K₀ : ℝ) < ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K₀ < K + 1)
    nlinarith
  let x : L := x₀ + Z₀ * w
  let z₁ : L := z₁α + a_d ^ e * (u₀ + δ) ^ d
  have hz₁_ge : HasValGe v z₁ Mz1 := by
    dsimp only [z₁, Mz1]
    apply CoupledAS.hasValGe_add v
    · by_cases hz : z₁α = 0
      · exact Or.inl hz
      · right; simp [hz]
    · have huδ_ge : HasValGe v (u₀ + δ) (addVal v u₀) :=
        CoupledAS.hasValGe_add v (Or.inr le_rfl)
          (CoupledAS.hasValGe_mono v (by dsimp only [ρ']; linarith) (hasValGt_imp_hasValGe v hδ_gt))
      have hm := CoupledAS.hasValGe_mul v (Or.inr (le_of_eq (addVal_pow v ha_ne e).symm))
        (CoupledAS.hasValGe_pow v huδ_ge d)
      have hval : (e : ℝ) * addVal v a_d + (d : ℝ) * addVal v u₀ = addVal v S₀ / (p : ℝ) := by
        rw [← haeu_val, addVal_mul v (pow_ne_zero e ha_ne) (pow_ne_zero d hu₀),
          addVal_pow v ha_ne e, addVal_pow v hu₀ d]
      rw [hval] at hm
      exact CoupledAS.hasValGe_mono v (min_le_right _ _) hm
  refine ⟨x, z₁, ?_, ?_, ?_, ?_⟩
  · -- `x ∈ B°(x₀, r)`
    have hx_sub : x - x₀ = Z₀ * w := by dsimp only [x]; ring
    rw [hx_sub]
    have hZ₀_gt : HasValGt v Z₀ r := Or.inr hr₀_gt
    simpa using hasValGt_mul_of_gt_ge v hZ₀_gt hw_ge0
  · -- `wp p z₁ = f₁.eval x - α`
    have hwp_z1 : wp p z₁ = wp p z₁α + S₀ * (1 + (u₀⁻¹ ^ p) * δ ^ p) ^ d - a_d ^ e * (u₀ + δ) ^ d := by
      dsimp only [z₁]
      rw [wp_add]
      unfold wp
      have hpow_d : (a_d ^ e * (u₀ + δ) ^ d) ^ p = S₀ * (1 + (u₀⁻¹ ^ p) * δ ^ p) ^ d := by
        have hu_fac : (u₀ + δ) ^ p = u₀ ^ p * (1 + (u₀⁻¹ ^ p) * δ ^ p) := by
          rw [add_pow_char, mul_add, mul_one, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hu₀,
            one_pow, one_mul]
        calc (a_d ^ e * (u₀ + δ) ^ d) ^ p
            = (a_d ^ e) ^ p * ((u₀ + δ) ^ p) ^ d := by
                rw [mul_pow]; congr 1; rw [← pow_mul, mul_comm d p, pow_mul]
          _ = (a_d ^ e) ^ p * (u₀ ^ p) ^ d * (1 + (u₀⁻¹ ^ p) * δ ^ p) ^ d := by
                rw [hu_fac, mul_pow, mul_assoc]
          _ = (a_d ^ e * u₀ ^ d) ^ p * (1 + (u₀⁻¹ ^ p) * δ ^ p) ^ d := by
                congr 1; rw [mul_pow]; congr 1; rw [← pow_mul, ← pow_mul, mul_comm p d]
          _ = S₀ * (1 + (u₀⁻¹ ^ p) * δ ^ p) ^ d := by rw [hS₀_pow]
      rw [hpow_d]; ring
    have hg1_ev : f₁.eval x = g₁.coeff 0 + S₀ * w ^ d + S₀ * E_fixed.eval w := by
      have hx_g1 : f₁.eval x = g₁.eval (Z₀ * w) := (shiftPoly_eval f₁ x₀ (Z₀ * w)).symm
      rw [hx_g1, Polynomial.eval_eq_sum, Polynomial.sum]
      have hEf_ev : S₀ * E_fixed.eval w =
          ∑ j ∈ g₁.support.filter (fun j => 1 ≤ j ∧ j ≠ d), g₁.coeff j * (Z₀ * w) ^ j := by
        dsimp only [E_fixed]
        change S₀ * (Polynomial.evalRingHom w) _ = _
        rw [map_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, mul_pow]
        rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hS₀_ne, one_mul]; ring
      rw [hEf_ev]
      have hd_mem : d ∈ g₁.support := Polynomial.mem_support_iff.mpr ha_ne
      by_cases h0_mem : (0 : ℕ) ∈ g₁.support
      · rw [← Finset.add_sum_erase _ _ h0_mem]
        have hd_mem' : d ∈ g₁.support.erase 0 := Finset.mem_erase.mpr ⟨by omega, hd_mem⟩
        rw [← Finset.add_sum_erase _ _ hd_mem']
        have hfilt : (g₁.support.erase 0).erase d = g₁.support.filter (fun j => 1 ≤ j ∧ j ≠ d) := by
          ext j; simp only [Finset.mem_erase, Finset.mem_filter]
          exact ⟨fun ⟨hjd, hj0, hjS⟩ => ⟨hjS, by omega, hjd⟩,
                 fun ⟨hjS, hj1, hjd⟩ => ⟨hjd, by omega, hjS⟩⟩
        rw [hfilt, pow_zero, mul_one, mul_pow]
        dsimp only [S₀]; ring
      · have hc0 : g₁.coeff 0 = 0 := by simpa [Polynomial.mem_support_iff] using h0_mem
        rw [← Finset.add_sum_erase _ _ hd_mem]
        have hfilt : g₁.support.erase d = g₁.support.filter (fun j => 1 ≤ j ∧ j ≠ d) := by
          ext j; simp only [Finset.mem_erase, Finset.mem_filter]
          constructor
          · rintro ⟨hjd, hjS⟩
            have hj0 : j ≠ 0 := fun h0 => h0_mem (h0 ▸ hjS)
            exact ⟨hjS, by omega, hjd⟩
          · rintro ⟨hjS, _, hjd⟩; exact ⟨hjd, hjS⟩
        rw [hfilt, hc0, zero_add, mul_pow]
        dsimp only [S₀]; ring
    have hCδ_ev : S₀ * C_delta.eval δ =
        wp p z₁α + (α - g₁.coeff 0) + S₀ * ((1 + (u₀⁻¹ ^ p) * δ ^ p) ^ d - 1) - a_d ^ e * (u₀ + δ) ^ d := by
      simp only [C_delta, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X]
      have hmul : S₀ * S₀⁻¹ = 1 := mul_inv_cancel₀ hS₀_ne
      calc S₀ * (S₀⁻¹ * (wp p z₁α + (α - g₁.coeff 0)) + ((1 + u₀⁻¹ ^ p * δ ^ p) ^ d - 1) -
            S₀⁻¹ * a_d ^ e * (u₀ + δ) ^ d)
          = (S₀ * S₀⁻¹) * (wp p z₁α + (α - g₁.coeff 0)) +
            S₀ * ((1 + u₀⁻¹ ^ p * δ ^ p) ^ d - 1) -
            (S₀ * S₀⁻¹) * (a_d ^ e * (u₀ + δ) ^ d) := by ring
        _ = _ := by rw [hmul, one_mul, one_mul]
    rw [hwp_z1, hg1_ev]
    have hSroot := congrArg (S₀ * ·) hw_root
    rw [mul_zero] at hSroot
    linear_combination -hSroot - hCδ_ev
  · -- Row-2 equations
    intro i
    have hsol_i : ASEq p ((Q (Fin.castAdd q i)).eval δ) (β i) := by
      simpa [Fin.append_left] using hδ_sol (Fin.castAdd q i)
    have hQev : (Q (Fin.castAdd q i)).eval δ =
        z₁ * (shiftPoly (f₂ i) x₀).eval (Z₀ * W_K.eval δ) +
        (shiftPoly (f₃ i) x₀).eval (Z₀ * W_K.eval δ) := by
      simp [Q, Fin.append_left, z1_poly, Z_K, z₁, Polynomial.eval_comp]
    have hdiff_as : ASEq p (z₁ * (f₂ i).eval x + (f₃ i).eval x) ((Q (Fin.castAdd q i)).eval δ) := by
      rw [hQev, ASEq]
      have h2x : (f₂ i).eval x = (shiftPoly (f₂ i) x₀).eval (Z₀ * w) := (shiftPoly_eval (f₂ i) x₀ (Z₀ * w)).symm
      have h3x : (f₃ i).eval x = (shiftPoly (f₃ i) x₀).eval (Z₀ * w) := (shiftPoly_eval (f₃ i) x₀ (Z₀ * w)).symm
      rw [h2x, h3x]
      have hrew : (z₁ * (shiftPoly (f₂ i) x₀).eval (Z₀ * w) + (shiftPoly (f₃ i) x₀).eval (Z₀ * w)) -
          (z₁ * (shiftPoly (f₂ i) x₀).eval (Z₀ * W_K.eval δ) + (shiftPoly (f₃ i) x₀).eval (Z₀ * W_K.eval δ)) =
          -(z₁ * ((shiftPoly (f₂ i) x₀).eval (Z₀ * W_K.eval δ) - (shiftPoly (f₂ i) x₀).eval (Z₀ * w)) +
            ((shiftPoly (f₃ i) x₀).eval (Z₀ * W_K.eval δ) - (shiftPoly (f₃ i) x₀).eval (Z₀ * w))) := by ring
      rw [hrew]
      apply inWP_neg p
      apply hHensel
      rw [val_lt_one_iff_hasValGt_zero]
      have hd2 := hasValGe_eval_scale_sub v (shiftPoly (f₂ i) x₀) Z₀ (M2 i) (hM2_spec i) hW_K_ge0 hw_ge0 herr_W
      have hd3 := hasValGe_eval_scale_sub v (shiftPoly (f₃ i) x₀) Z₀ (M3 i) (hM3_spec i) hW_K_ge0 hw_ge0 herr_W
      have hm2 := CoupledAS.hasValGe_mul v hz₁_ge hd2
      have h2' : HasValGe v _ (C_all + ((K + 1 : ℕ) : ℝ) * γ₁) :=
        CoupledAS.hasValGe_mono v (by linarith [hC_all_2 i]) hm2
      have h3' : HasValGe v _ (C_all + ((K + 1 : ℕ) : ℝ) * γ₁) :=
        CoupledAS.hasValGe_mono v (by linarith [hC_all_3 i]) hd3
      exact hasValGt_zero_of_hasValGe_pos v hprec_pos (CoupledAS.hasValGe_add v h2' h3')
    exact asEq_trans p hdiff_as hsol_i
  · -- Auxiliary `W₁` rows
    intro j
    have hsol_j : ASEq p ((Q (Fin.natAdd m_r j)).eval δ) (γ_t j) := by
      simpa [Fin.append_right] using hδ_sol (Fin.natAdd m_r j)
    have hQev : (Q (Fin.natAdd m_r j)).eval δ = (shiftPoly (haux j) x₀).eval (Z₀ * W_K.eval δ) := by
      simp [Q, Fin.append_right, Z_K, Polynomial.eval_comp]
    have hdiff_as : ASEq p ((haux j).eval x) ((Q (Fin.natAdd m_r j)).eval δ) := by
      rw [hQev, ASEq, ← shiftPoly_eval (haux j) x₀ (Z₀ * w)]
      have hrew : (shiftPoly (haux j) x₀).eval (Z₀ * w) - (shiftPoly (haux j) x₀).eval (Z₀ * W_K.eval δ) =
          -((shiftPoly (haux j) x₀).eval (Z₀ * W_K.eval δ) - (shiftPoly (haux j) x₀).eval (Z₀ * w)) := by ring
      rw [hrew]
      apply inWP_neg p
      apply hHensel
      rw [val_lt_one_iff_hasValGt_zero]
      have hdh := hasValGe_eval_scale_sub v (shiftPoly (haux j) x₀) Z₀ (Mh j) (hMh_spec j) hW_K_ge0 hw_ge0 herr_W
      have hdh' : HasValGe v _ (C_all + ((K + 1 : ℕ) : ℝ) * γ₁) :=
        CoupledAS.hasValGe_mono v (by linarith [hC_all_h j]) hdh
      exact hasValGt_zero_of_hasValGe_pos v hprec_pos hdh'
    exact asEq_trans p hdiff_as hsol_j

/-- Helper: exact `coeff 1` and Gauss bound for `Q = a_d^e (u₀ + X)^d * g₂(Z₀ W_K)`! -/
private theorem single_row_Q_not_collapsed [PerfectRing L p]
    {d : ℕ} (hd1 : 1 ≤ d) (hnd : ¬ p ∣ d)
    {a_d u₀ Z₀ : L} (ha_ne : a_d ≠ 0) (hu₀ : u₀ ≠ 0)
    {e : ℕ} {g₂ W_K : Polynomial L} {M₁ M₂ ρ' η γ₁ : ℝ}
    (hM₁ : addVal v (a_d ^ e * u₀ ^ d) = -M₁)
    (hρ' : ρ' = addVal v u₀ + η)
    (hη : 0 < η) (hηγ₁ : η < γ₁)
    (hM_pos : 0 < M₁ + M₂) (hηM : η < (M₁ + M₂) / 2)
    (hg₂_ne : g₂.eval Z₀ ≠ 0) (hg₂_val : addVal v (g₂.eval Z₀) = -M₂)
    (hg₂_dom : ∀ j : ℕ, HasValGe v (g₂.coeff j * Z₀ ^ j) (-M₂))
    (hW_gb : HasGaussBound v (W_K - 1) ρ' γ₁) :
    let Q := Polynomial.C (a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d *
      g₂.comp (Polynomial.C Z₀ * W_K)
    (asReduce p Q).coeff 1 ≠ 0 ∧
    addVal v ((asReduce p Q).coeff 1) = -(M₁ + M₂) - addVal v u₀ ∧
    ¬ IsCollapsedAt v p Q ρ' := by
  intro Q
  set M : ℝ := M₁ + M₂
  set A : Polynomial L := Polynomial.C (a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d
  set B : Polynomial L := g₂.comp (Polynomial.C Z₀ * W_K)
  set U : Polynomial L := W_K - 1
  have hW_eq : W_K = 1 + U := by dsimp only [U]; ring
  have hA_gb : HasGaussBound v A ρ' (-M₁) := by
    have huX : HasGaussBound v (Polynomial.C u₀ + Polynomial.X) ρ' (addVal v u₀) :=
      hasGaussBound_add v (hasGaussBound_C v (Or.inr le_rfl))
        (hasGaussBound_mono v (by linarith) (hasGaussBound_X v ρ'))
    have hm := hasGaussBound_C_mul v (Or.inr (le_of_eq (addVal_pow v ha_ne e).symm))
      (hasGaussBound_pow v huX d)
    have hval : (e : ℝ) * addVal v a_d + (d : ℝ) * addVal v u₀ = -M₁ := by
      rw [← hM₁, addVal_mul v (pow_ne_zero e ha_ne) (pow_ne_zero d hu₀),
        addVal_pow v ha_ne e, addVal_pow v hu₀ d]
    rwa [hval] at hm
  -- Split `B = C (g₂.eval Z₀) + R₂` with `HasGaussBound v R₂ ρ' (-M₂ + γ₁)`!
  set R₂ : Polynomial L := B - Polynomial.C (g₂.eval Z₀)
  have hR₂_gb : HasGaussBound v R₂ ρ' (-M₂ + γ₁) := by
    have hR₂_eq : R₂ = ∑ j ∈ g₂.support, Polynomial.C (g₂.coeff j * Z₀ ^ j) * ((1 + U) ^ j - 1) := by
      dsimp only [R₂, B]
      have h1 : g₂.comp (Polynomial.C Z₀ * W_K) =
          ∑ j ∈ g₂.support, (Polynomial.monomial j (g₂.coeff j)).comp (Polynomial.C Z₀ * W_K) := by
        conv_lhs => rw [g₂.as_sum_support]
        rw [Polynomial.sum_comp]
      have h2 : Polynomial.C (g₂.eval Z₀) =
          ∑ j ∈ g₂.support, Polynomial.C (g₂.coeff j * Z₀ ^ j) := by
        rw [Polynomial.eval_eq_sum, Polynomial.sum, map_sum]
      rw [h1, h2, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul, hW_eq]
      ring
    rw [hR₂_eq]
    apply hasGaussBound_sum
    intro j _
    rw [one_add_pow_sub_one U j]
    have hsum : HasGaussBound v (∑ k ∈ (Finset.range (j + 1)).erase 0,
        U ^ k * (Nat.choose j k : Polynomial L)) ρ' γ₁ := by
      apply hasGaussBound_sum
      intro k hk
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (Finset.mem_erase.mp hk).1
      have hUk := hasGaussBound_pow v hW_gb k
      have hch : HasGaussBound v ((Nat.choose j k : ℕ) : Polynomial L) ρ' 0 := by
        simpa [Polynomial.C_eq_natCast] using hasGaussBound_C v (hasValGe_natCast v p (Nat.choose j k))
      have hm := hasGaussBound_mul v hUk hch
      rw [add_zero] at hm
      have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      exact hasGaussBound_mono v (by nlinarith) hm
    exact hasGaussBound_C_mul v (hg₂_dom j) hsum
  have hB_gb : HasGaussBound v B ρ' (-M₂) := by
    have hB_eq : B = Polynomial.C (g₂.eval Z₀) + R₂ := by dsimp only [R₂]; ring
    rw [hB_eq]
    exact hasGaussBound_add v (hasGaussBound_C v (Or.inr (le_of_eq hg₂_val.symm)))
      (hasGaussBound_mono v (by linarith) hR₂_gb)
  have hQ_gb : HasGaussBound v Q ρ' (-M) := by
    have hm := hasGaussBound_mul v hA_gb hB_gb
    exact hasGaussBound_mono v (by dsimp only [M]; linarith) hm
  -- Exact `coeff 1` of `Q = A * C (g₂.eval Z₀) + A * R₂`!
  have hQ_split : Q = A * Polynomial.C (g₂.eval Z₀) + A * R₂ := by
    dsimp only [Q, A, R₂, B]; ring
  have hA1 : A.coeff 1 = (d : L) * a_d ^ e * u₀ ^ (d - 1) := by
    dsimp only [A]
    rw [Polynomial.coeff_C_mul, add_pow_split_ge2 (Polynomial.C u₀) Polynomial.X hd1]
    rw [Polynomial.coeff_add, Polynomial.coeff_add, ← map_pow, Polynomial.coeff_C,
      ite_eq_right_iff.mpr (by omega), zero_add]
    have hlin : ((d : Polynomial L) * Polynomial.C u₀ ^ (d - 1) * Polynomial.X).coeff 1 =
        (d : L) * u₀ ^ (d - 1) := by
      rw [← map_pow, ← Polynomial.C_eq_natCast, ← map_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_one, mul_one]
    have hrem0 : (∑ k ∈ (Finset.range (d + 1)).filter (2 ≤ ·),
        Polynomial.X ^ k * Polynomial.C u₀ ^ (d - k) * (Nat.choose d k : Polynomial L)).coeff 1 = 0 := by
      rw [poly_sum_coeff]
      apply Finset.sum_eq_zero
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
      rw [← map_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul, Polynomial.coeff_X_pow_mul']
      rw [ite_eq_right_iff.mpr (by omega)]
    rw [hlin, hrem0, add_zero]; ring
  have hlead_ne : (A * Polynomial.C (g₂.eval Z₀)).coeff 1 ≠ 0 := by
    rw [Polynomial.coeff_mul_C, hA1]
    have hd_ne : (d : L) ≠ 0 := fun hz => hnd ((CharP.cast_eq_zero_iff L p d).mp hz)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd_ne (pow_ne_zero e ha_ne)) (pow_ne_zero (d - 1) hu₀)) hg₂_ne
  have hlead_val : addVal v ((A * Polynomial.C (g₂.eval Z₀)).coeff 1) = -M - addVal v u₀ := by
    rw [Polynomial.coeff_mul_C, hA1]
    have hd_ne : (d : L) ≠ 0 := fun hz => hnd ((CharP.cast_eq_zero_iff L p d).mp hz)
    rw [addVal_mul v (mul_ne_zero (mul_ne_zero hd_ne (pow_ne_zero e ha_ne)) (pow_ne_zero (d - 1) hu₀)) hg₂_ne,
      addVal_mul v (mul_ne_zero hd_ne (pow_ne_zero e ha_ne)) (pow_ne_zero (d - 1) hu₀),
      addVal_mul v hd_ne (pow_ne_zero e ha_ne), addVal_natCast_of_not_dvd v p hnd, zero_add,
      addVal_pow v ha_ne e, addVal_pow v hu₀ (d - 1), hg₂_val]
    have h1 : (e : ℝ) * addVal v a_d + (d : ℝ) * addVal v u₀ = -M₁ := by
      rw [← hM₁, addVal_mul v (pow_ne_zero e ha_ne) (pow_ne_zero d hu₀),
        addVal_pow v ha_ne e, addVal_pow v hu₀ d]
    have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := Nat.cast_sub hd1
    rw [hsub]; dsimp only [M]; linarith
  have hrem_gt : HasValGt v ((A * R₂).coeff 1) (addVal v ((A * Polynomial.C (g₂.eval Z₀)).coeff 1)) := by
    rw [hlead_val]
    have hAR := hasGaussBound_mul v hA_gb hR₂_gb 1
    simp only [Nat.cast_one, one_mul] at hAR
    exact hasValGe_imp_hasValGt v (by dsimp only [M]; linarith) hAR
  have ⟨hQ1_ne, hQ1_val⟩ := addVal_add_eq_of_hasValGt v hlead_ne hrem_gt
  rw [← Polynomial.coeff_add, ← hQ_split] at hQ1_ne hQ1_val
  rw [hlead_val] at hQ1_val
  have hgb' : HasGaussBound v Q (addVal v u₀ + η) (-M) := by rwa [← hρ']
  obtain ⟨hred_ne, hred_val⟩ :=
    asReduce_coeff_one_exact_val_of_gaussBound v p hM_pos hηM hgb' hQ1_ne hQ1_val
  refine ⟨hred_ne, hred_val, ?_⟩
  intro hcol
  have hc1 := hcol 1 le_rfl (Nat.Prime.not_dvd_one (Fact.out : p.Prime))
  have hge := hc1.resolve_left hred_ne
  rw [hred_val, hρ'] at hge
  push_cast at hge
  linarith

/-- **THEOREM 2B-1 (Regime 1A Flagship — General Uncollapsed Nonlinear $f_1$ Surjectivity):**
Over ANY perfect rank-1 char-$p$ valued field $(L, v)$ satisfying `hHensel`, `HasHenselSimpleRoot v`,
and nontrivial valuation:
for ANY polynomial $f_1 \in L[X]$ whose shifted polynomial `g₁ = shiftPoly f₁ x₀` has a minimal
non-$p$-divisible Newton-polygon edge $a_d Z^d$ at radius $r$ (`HasMinEdgeNonP v p g₁ r d`,
arbitrary degree $d \ge 1$, arbitrary non-$d$-th-power $a_d \in L^\times$!), ANY nonzero polynomial
$f_2 \in L[X]$ whose Gauss valuation $\nu_2(r)$ at $r$ satisfies the supercriticality bound
$$\frac{\mu_1(r)}{p} + \nu_2(r) < 0,$$
and ANY $\alpha \in L$ with `HasValGt v (α - f₁.eval x₀) μ₁(r)`:
the open-ball Heisenberg system
$$z_1^p - z_1 = f_1(x) - \alpha, \qquad z_2^p - z_2 = z_1 f_2(x) - \beta \qquad (x \in B^\circ(x_0, r))$$
is **SURJECTIVE ONTO ALL OF $L / \wp(L)$**! -/
theorem uncollapsed_nonlinear_heisenberg_surjective [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHenselRoot : HasHenselSimpleRoot v)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {f₁ f₂ : Polynomial L} {x₀ : L} {r : ℝ} {d : ℕ}
    (hedge : HasMinEdgeNonP v p (shiftPoly f₁ x₀) r d)
    (hf₂_ne : f₂ ≠ 0)
    (hsuper : ∀ s : ℕ, (shiftPoly f₂ x₀).coeff s ≠ 0 →
      (∀ j : ℕ, HasValGe v ((shiftPoly f₂ x₀).coeff j)
        (addVal v ((shiftPoly f₂ x₀).coeff s) + (s : ℝ) * r - (j : ℝ) * r)) →
      (addVal v ((shiftPoly f₁ x₀).coeff d) + (d : ℝ) * r) / (p : ℝ) +
        (addVal v ((shiftPoly f₂ x₀).coeff s) + (s : ℝ) * r) < 0)
    {α : L}
    (hα_shallow : HasValGt v (α - f₁.eval x₀)
      (addVal v ((shiftPoly f₁ x₀).coeff d) + (d : ℝ) * r))
    (β : L) :
    ∃ x z₁ : L, HasValGt v (x - x₀) r ∧ wp p z₁ = f₁.eval x - α ∧
      ASEq p (z₁ * f₂.eval x) β := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  set g₁ := shiftPoly f₁ x₀
  set g₂ := shiftPoly f₂ x₀
  set a_d := g₁.coeff d
  have ⟨hd1, hnd, ha_ne, hμ1_neg, _, _⟩ := hedge
  have hg₂_ne : g₂ ≠ 0 := by
    intro h0
    have hback := shiftPoly_comp_neg f₂ x₀
    dsimp only [g₂] at h0
    rw [h0] at hback
    exact hf₂_ne (by simpa [shiftPoly] using hback.symm)
  obtain ⟨ε₁, hε₁_pos, hε₁_spec⟩ := exists_strict_dom_eps_of_hasMinEdgeNonP v p hedge
  obtain ⟨s, ε₂, hs_ne, hε₂_pos, hs_min, hε₂_spec⟩ := exists_poly_dom_shell v hg₂_ne r
  have hsuper_s := hsuper s hs_ne hs_min
  set μ₁ : ℝ := addVal v a_d + (d : ℝ) * r
  set ν₂ : ℝ := addVal v (g₂.coeff s) + (s : ℝ) * r
  have hM0_pos : 0 < -(μ₁ / (p : ℝ) + ν₂) := by linarith
  -- Choose ε₃ so `(μ₁ + d * ε) / p + (ν₂ + s * ε) < 0` and `α - g₁(0)` stays > `μ₁ + d * ε`!
  let slope : ℝ := (d : ℝ) / (p : ℝ) + (s : ℝ)
  have hslope_pos : 0 < slope := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    dsimp only [slope]; positivity
  let ε₃ : ℝ := (-(μ₁ / (p : ℝ) + ν₂)) / (2 * slope)
  have hε₃_pos : 0 < ε₃ := by positivity
  have hex_εα : ∃ εα : ℝ, 0 < εα ∧ HasValGt v (α - g₁.coeff 0) (μ₁ + (d : ℝ) * εα) := by
    have hg10 : g₁.coeff 0 = f₁.eval x₀ := by
      rw [Polynomial.coeff_zero_eq_eval_zero, shiftPoly_eval, add_zero]
    rw [hg10]
    rcases hα_shallow with h0 | hgt
    · refine ⟨1, one_pos, Or.inl h0⟩
    · have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hgap_pos : 0 < addVal v (α - f₁.eval x₀) - μ₁ := by dsimp only [μ₁]; linarith
      refine ⟨(addVal v (α - f₁.eval x₀) - μ₁) / (2 * (d : ℝ)), by positivity, Or.inr ?_⟩
      have h1 : (d : ℝ) * ((addVal v (α - f₁.eval x₀) - μ₁) / (2 * (d : ℝ))) =
          (addVal v (α - f₁.eval x₀) - μ₁) / 2 := by field_simp
      linarith
  obtain ⟨εα, hεα_pos, hεα_gt⟩ := hex_εα
  let ε : ℝ := min (min ε₁ ε₂) (min ε₃ εα)
  have hε_pos : 0 < ε := lt_min (lt_min hε₁_pos hε₂_pos) (lt_min hε₃_pos hεα_pos)
  obtain ⟨e, m, _, hpem⟩ := exists_coprime_pe_eq_one_add_md p hd1 hnd
  -- Pick `u₀ ≠ 0` so `r < addVal v (a_d^m * u₀^p) < r + ε`!
  let a_lo : ℝ := (r - (m : ℝ) * addVal v a_d) / (p : ℝ)
  let a_hi : ℝ := (r + ε - (m : ℝ) * addVal v a_d) / (p : ℝ)
  have hlo_hi : a_lo < a_hi := div_lt_div_of_pos_right (by linarith) hp_pos
  obtain ⟨u₀, hu₀, hu₀_lo, hu₀_hi⟩ := exists_addVal_between v p hNontriv hlo_hi
  set Z₀ : L := a_d ^ m * u₀ ^ p
  have hZ₀_ne : Z₀ ≠ 0 := mul_ne_zero (pow_ne_zero m ha_ne) (pow_ne_zero p hu₀)
  have hZ₀_val : addVal v Z₀ = (m : ℝ) * addVal v a_d + (p : ℝ) * addVal v u₀ := by
    dsimp only [Z₀]; rw [addVal_mul v (pow_ne_zero m ha_ne) (pow_ne_zero p hu₀),
      addVal_pow v ha_ne m, addVal_pow v hu₀ p]
  have hr₀_gt : r < addVal v Z₀ := by
    have h := (div_lt_iff₀ hp_pos).mp hu₀_lo; linarith
  have hr₀_lt : addVal v Z₀ < r + ε := by
    have h := (lt_div_iff₀ hp_pos).mp hu₀_hi; linarith
  have hr₀_lt1 : addVal v Z₀ < r + ε₁ := by
    linarith [min_le_left (min ε₁ ε₂) (min ε₃ εα), min_le_left ε₁ ε₂]
  have hr₀_lt2 : addVal v Z₀ < r + ε₂ := by
    linarith [min_le_left (min ε₁ ε₂) (min ε₃ εα), min_le_right ε₁ ε₂]
  have hr₀_lt3 : addVal v Z₀ < r + ε₃ := by
    linarith [min_le_right (min ε₁ ε₂) (min ε₃ εα), min_le_left ε₃ εα]
  have hr₀_ltα : addVal v Z₀ < r + εα := by
    linarith [min_le_right (min ε₁ ε₂) (min ε₃ εα), min_le_right ε₃ εα]
  obtain ⟨hS₀_neg', γ_dom, hγ_dom, hdom⟩ := hε₁_spec (addVal v Z₀) hr₀_gt hr₀_lt1
  obtain ⟨hg₂_ne0, hg₂_val, hg₂_dom⟩ := hε₂_spec Z₀ hZ₀_ne hr₀_gt hr₀_lt2
  set S₀ : L := a_d * Z₀ ^ d
  have hS₀_val : addVal v S₀ = addVal v a_d + (d : ℝ) * addVal v Z₀ := by
    dsimp only [S₀]; rw [addVal_mul v ha_ne (pow_ne_zero d hZ₀_ne), addVal_pow v hZ₀_ne d]
  have hS₀_neg : addVal v S₀ < 0 := by rwa [hS₀_val]
  -- Shallow `α` ⇒ `z₁α = 0` gives strictly positive `γ_α`!
  let γ_α : ℝ := (d : ℝ) * (r + εα - addVal v Z₀)
  have hγ_α : 0 < γ_α := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    dsimp only [γ_α]; nlinarith
  have hresα : HasValGe v (wp p (0 : L) + (α - g₁.coeff 0)) (addVal v S₀ + γ_α) := by
    rw [wp_zero, zero_add]
    have hrew : addVal v S₀ + γ_α = μ₁ + (d : ℝ) * εα := by
      rw [hS₀_val]; dsimp only [μ₁, γ_α]; ring
    rw [hrew]; exact hasValGt_imp_hasValGe v hεα_gt
  set M₁ : ℝ := -addVal v S₀ / (p : ℝ)
  set M₂ : ℝ := -(addVal v (g₂.coeff s) + (s : ℝ) * addVal v Z₀)
  have hM_pos : 0 < M₁ + M₂ := by
    have hrew : M₁ + M₂ = -((μ₁ / (p : ℝ) + ν₂) + slope * (addVal v Z₀ - r)) := by
      dsimp only [M₁, M₂, μ₁, ν₂, slope]
      rw [hS₀_val]; field_simp; ring
    have hstep : slope * (addVal v Z₀ - r) < slope * ε₃ :=
      mul_lt_mul_of_pos_left (by linarith) hslope_pos
    have h3 : slope * ε₃ = (-(μ₁ / (p : ℝ) + ν₂)) / 2 := by dsimp only [ε₃]; field_simp
    rw [hrew]; linarith
  -- Choose `η > 0` small enough that `η < γ₁` and `η < (M₁ + M₂) / 2`!
  let γ_base : ℝ := min (min γ_dom γ_α) (-(p - 1 : ℝ) * addVal v S₀ / (p : ℝ))
  have hγ_base_pos : 0 < γ_base := by
    apply lt_min (lt_min hγ_dom hγ_α)
    apply div_pos _ hp_pos; nlinarith
  let η : ℝ := min (γ_base / 2) ((M₁ + M₂) / 4)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  have hη_lt_M : η < (M₁ + M₂) / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨hγ₁_pos, hEf_ge, hC_gb, K₀, htransfer⟩ :=
    chord_newton_curve_transfer v p hHensel hHenselRoot hNontriv hd1 hnd hpem hu₀ ha_ne
      hr₀_gt hS₀_neg hγ_dom hdom hγ_α hresα hη_pos
      (m_r := 1) (q := 0) (fun _ => f₂) (fun _ => 0) Fin.elim0
  set E_fixed : Polynomial L :=
    ∑ j ∈ g₁.support.filter (fun j => 1 ≤ j ∧ j ≠ d),
      Polynomial.monomial j (S₀⁻¹ * (g₁.coeff j * Z₀ ^ j))
  set C_delta : Polynomial L :=
    Polynomial.C (S₀⁻¹ * (wp p (0 : L) + (α - g₁.coeff 0))) +
    ((1 + Polynomial.C (u₀⁻¹ ^ p) * Polynomial.X ^ p) ^ d - 1) -
    Polynomial.C (S₀⁻¹ * a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d
  set γ₁ : ℝ := min (min γ_dom γ_α) (min (-(p - 1 : ℝ) * addVal v S₀ / (p : ℝ)) ((p : ℝ) * η))
  have hηγ₁ : η < γ₁ := by
    dsimp only [γ₁]
    have hη_le : η ≤ γ_base / 2 := min_le_left _ _
    have hgb_dom : γ_base ≤ γ_dom := le_trans (min_le_left _ _) (min_le_left _ _)
    have hgb_α : γ_base ≤ γ_α := le_trans (min_le_left _ _) (min_le_right _ _)
    have hgb_S : γ_base ≤ -(p - 1 : ℝ) * addVal v S₀ / (p : ℝ) := min_le_right _ _
    exact lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by nlinarith))
  have haeu_val : addVal v (a_d ^ e * u₀ ^ d) = -M₁ := by
    have hS₀_pow : S₀ = (a_d ^ e * u₀ ^ d) ^ p := by
      dsimp only [S₀, Z₀]
      rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_succ', mul_pow, ← pow_mul, ← pow_mul,
        show m * d + 1 = p * e by omega, mul_comm d p, mul_comm e p]
    have haeu_ne : a_d ^ e * u₀ ^ d ≠ 0 := mul_ne_zero (pow_ne_zero e ha_ne) (pow_ne_zero d hu₀)
    have h := congrArg (addVal v) hS₀_pow
    rw [addVal_pow v haeu_ne p] at h
    dsimp only [M₁]
    have hdiv := eq_div_of_mul_eq hp_pos.ne' (by linarith : addVal v (a_d ^ e * u₀ ^ d) * (p : ℝ) = addVal v S₀)
    linarith [neg_div (p : ℝ) (addVal v S₀)]
  have hW_gb : HasGaussBound v (chordNewtonPoly d E_fixed C_delta K₀ - 1) (addVal v u₀ + η) γ₁ :=
    chordNewtonPoly_sub_one_gaussBound v p hnd hγ₁_pos hEf_ge hC_gb K₀
  have ⟨_, _, hQ_notcol⟩ :=
    single_row_Q_not_collapsed v p hd1 hnd ha_ne hu₀ haeu_val rfl hη_pos hηγ₁ hM_pos hη_lt_M
      hg₂_ne0 (by dsimp only [M₂]; rw [hg₂_val]; ring) (by simpa [M₂] using hg₂_dom) hW_gb
  set Q0 := Polynomial.C (a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d *
    g₂.comp (Polynomial.C Z₀ * chordNewtonPoly d E_fixed C_delta K₀)
  have hQ_bot : collapsedSubspace v p
      (Fin.append
        (fun _ : Fin 1 =>
          (Polynomial.C (0 : L) + Polynomial.C (a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d) *
            g₂.comp (Polynomial.C Z₀ * chordNewtonPoly d E_fixed C_delta K₀) +
            (shiftPoly (0 : Polynomial L) x₀).comp (Polynomial.C Z₀ * chordNewtonPoly d E_fixed C_delta K₀))
        (fun j : Fin 0 => (shiftPoly (Fin.elim0 j) x₀).comp (Polynomial.C Z₀ * chordNewtonPoly d E_fixed C_delta K₀)))
      (addVal v u₀ + η) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    funext i
    have hi0 : i = 0 := Fin.eq_zero i
    subst hi0
    by_contra hc0
    have hmem := (collapsedSubspace v p _ (addVal v u₀ + η)).smul_mem (c 0)⁻¹ hc
    have hlin : linComb p
        (Fin.append
          (fun _ : Fin 1 =>
            (Polynomial.C (0 : L) + Polynomial.C (a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d) *
              g₂.comp (Polynomial.C Z₀ * chordNewtonPoly d E_fixed C_delta K₀) +
              (shiftPoly (0 : Polynomial L) x₀).comp (Polynomial.C Z₀ * chordNewtonPoly d E_fixed C_delta K₀))
          (fun j : Fin 0 => (shiftPoly (Fin.elim0 j) x₀).comp (Polynomial.C Z₀ * chordNewtonPoly d E_fixed C_delta K₀)))
        ((c 0)⁻¹ • c) = Q0 := by
      unfold linComb
      rw [Fin.sum_univ_one]
      have h0eq : (0 : Fin (1 + 0)) = Fin.castAdd 0 (0 : Fin 1) := rfl
      rw [h0eq, Fin.append_left]
      simp [Q0, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hc0, shiftPoly]
    change IsCollapsedAt v p _ (addVal v u₀ + η) at hmem
    rw [hlin] at hmem
    exact hQ_notcol hmem
  obtain ⟨x, z₁, hx_gt, hwp1, hrow2, _⟩ := htransfer K₀ le_rfl hQ_bot (fun _ => β) Fin.elim0
  exact ⟨x, z₁, hx_gt, hwp1, by simpa using hrow2 0⟩

/-- **THEOREM 2B-2 (Regime 1B Flagship — Constant $f_2 = c$, Arbitrarily Deep $\alpha \in L$!):**
For ANY uncollapsed polynomial $f_1$ with `HasMinEdgeNonP v p (shiftPoly f₁ x₀) r d`, ANY nonzero
constant $c \in L^\times$ satisfying
$$\frac{\mu_1(r)}{p} + v(c) < 0,$$
and **LITERALLY EVERY $\alpha \in L$** (zero, shallow, or arbitrarily deep $v(\alpha) \ll \mu_1(r)$!):
the open-ball Heisenberg system
$$z_1^p - z_1 = f_1(x) - \alpha, \qquad z_2^p - z_2 = c z_1 - \beta \qquad (x \in B^\circ(x_0, r))$$
is **SURJECTIVE ONTO ALL OF $L / \wp(L)$**! -/
theorem uncollapsed_nonlinear_const_f2_deep_alpha_surjective [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHenselRoot : HasHenselSimpleRoot v)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {f₁ : Polynomial L} {x₀ : L} {r : ℝ} {d : ℕ}
    (hedge : HasMinEdgeNonP v p (shiftPoly f₁ x₀) r d)
    {c : L} (hc_ne : c ≠ 0)
    (hsuper : (addVal v ((shiftPoly f₁ x₀).coeff d) + (d : ℝ) * r) / (p : ℝ) + addVal v c < 0)
    (α β : L) :
    ∃ x z₁ : L, HasValGt v (x - x₀) r ∧ wp p z₁ = f₁.eval x - α ∧
      ASEq p (z₁ * c) β := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  set g₁ := shiftPoly f₁ x₀
  set a_d := g₁.coeff d
  have ⟨hd1, hnd, ha_ne, _, _, _⟩ := hedge
  obtain ⟨ε₁, hε₁_pos, hε₁_spec⟩ := exists_strict_dom_eps_of_hasMinEdgeNonP v p hedge
  set μ₁ : ℝ := addVal v a_d + (d : ℝ) * r
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hsup_pos : 0 < -(μ₁ / (p : ℝ) + addVal v c) := by dsimp only [μ₁]; linarith
  let ε₃ : ℝ := (-(μ₁ / (p : ℝ) + addVal v c)) / (2 * ((d : ℝ) / (p : ℝ)))
  have hε₃_pos : 0 < ε₃ := by positivity
  let ε : ℝ := min ε₁ ε₃
  have hε_pos : 0 < ε := lt_min hε₁_pos hε₃_pos
  obtain ⟨e, m, _, hpem⟩ := exists_coprime_pe_eq_one_add_md p hd1 hnd
  let a_lo : ℝ := (r - (m : ℝ) * addVal v a_d) / (p : ℝ)
  let a_hi : ℝ := (r + ε - (m : ℝ) * addVal v a_d) / (p : ℝ)
  obtain ⟨u₀, hu₀, hu₀_lo, hu₀_hi⟩ :=
    exists_addVal_between v p hNontriv (div_lt_div_of_pos_right (by linarith : r - (m : ℝ) * addVal v a_d < r + ε - (m : ℝ) * addVal v a_d) hp_pos)
  set Z₀ : L := a_d ^ m * u₀ ^ p
  have hZ₀_ne : Z₀ ≠ 0 := mul_ne_zero (pow_ne_zero m ha_ne) (pow_ne_zero p hu₀)
  have hZ₀_val : addVal v Z₀ = (m : ℝ) * addVal v a_d + (p : ℝ) * addVal v u₀ := by
    dsimp only [Z₀]; rw [addVal_mul v (pow_ne_zero m ha_ne) (pow_ne_zero p hu₀),
      addVal_pow v ha_ne m, addVal_pow v hu₀ p]
  have hr₀_gt : r < addVal v Z₀ := by linarith [(div_lt_iff₀ hp_pos).mp hu₀_lo]
  have hr₀_lt : addVal v Z₀ < r + ε := by linarith [(lt_div_iff₀ hp_pos).mp hu₀_hi]
  have hr₀_lt1 : addVal v Z₀ < r + ε₁ := by linarith [min_le_left ε₁ ε₃]
  have hr₀_lt3 : addVal v Z₀ < r + ε₃ := by linarith [min_le_right ε₁ ε₃]
  obtain ⟨hS₀_neg', γ_dom, hγ_dom, hdom⟩ := hε₁_spec (addVal v Z₀) hr₀_gt hr₀_lt1
  set S₀ : L := a_d * Z₀ ^ d
  have hS₀_val : addVal v S₀ = addVal v a_d + (d : ℝ) * addVal v Z₀ := by
    dsimp only [S₀]; rw [addVal_mul v ha_ne (pow_ne_zero d hZ₀_ne), addVal_pow v hZ₀_ne d]
  have hS₀_neg : addVal v S₀ < 0 := by rwa [hS₀_val]
  -- Absorb ARBITRARILY DEEP `α` via `approx_bounded_wp_supercritical_iff`!
  let c₀ : L := -(α - g₁.coeff 0)
  let B : ℝ := max 1 (|addVal v c₀| + 1)
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hr_err_neg : addVal v S₀ / 2 < 0 := by linarith
  have hc₀_ge : HasValGe v c₀ (min (-(p : ℝ) * B) (addVal v S₀ / 2)) := by
    by_cases hc : c₀ = 0
    · exact Or.inl hc
    · right
      have h1 : -|addVal v c₀| ≤ addVal v c₀ := neg_abs_le _
      have h2 : |addVal v c₀| + 1 ≤ B := le_max_right _ _
      exact le_trans (min_le_left _ _) (by nlinarith)
  obtain ⟨z₁α, _, hz₁α_err⟩ :=
    (approx_bounded_wp_supercritical_iff v p hB_pos hr_err_neg c₀).mpr hc₀_ge
  let γ_α : ℝ := -addVal v S₀ / 2
  have hγ_α : 0 < γ_α := by dsimp only [γ_α]; linarith
  have hresα : HasValGe v (wp p z₁α + (α - g₁.coeff 0)) (addVal v S₀ + γ_α) := by
    have hrew : wp p z₁α + (α - g₁.coeff 0) = wp p z₁α - c₀ := by dsimp only [c₀]; ring
    have hval : addVal v S₀ + γ_α = addVal v S₀ / 2 := by dsimp only [γ_α]; ring
    rw [hrew, hval]; exact hz₁α_err
  set M₁ : ℝ := -addVal v S₀ / (p : ℝ)
  set M₂ : ℝ := -addVal v c
  have hM_pos : 0 < M₁ + M₂ := by
    have hrew : M₁ + M₂ = -((μ₁ / (p : ℝ) + addVal v c) + ((d : ℝ) / (p : ℝ)) * (addVal v Z₀ - r)) := by
      dsimp only [M₁, M₂, μ₁]; rw [hS₀_val]; field_simp; ring
    have h3 : ((d : ℝ) / (p : ℝ)) * ε₃ = (-(μ₁ / (p : ℝ) + addVal v c)) / 2 := by
      dsimp only [ε₃]; field_simp
    have hstep : ((d : ℝ) / (p : ℝ)) * (addVal v Z₀ - r) < ((d : ℝ) / (p : ℝ)) * ε₃ :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    rw [hrew]; linarith
  let γ_base : ℝ := min (min γ_dom γ_α) (-(p - 1 : ℝ) * addVal v S₀ / (p : ℝ))
  have hγ_base_pos : 0 < γ_base := lt_min (lt_min hγ_dom hγ_α) (div_pos (by nlinarith) hp_pos)
  let η : ℝ := min (γ_base / 2) ((M₁ + M₂) / 4)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  have hη_lt_M : η < (M₁ + M₂) / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨hγ₁_pos, hEf_ge, hC_gb, K₀, htransfer⟩ :=
    chord_newton_curve_transfer v p hHensel hHenselRoot hNontriv hd1 hnd hpem hu₀ ha_ne
      hr₀_gt hS₀_neg hγ_dom hdom hγ_α hresα hη_pos
      (m_r := 1) (q := 0) (fun _ => Polynomial.C c) (fun _ => 0) Fin.elim0
  set E_fixed : Polynomial L :=
    ∑ j ∈ g₁.support.filter (fun j => 1 ≤ j ∧ j ≠ d),
      Polynomial.monomial j (S₀⁻¹ * (g₁.coeff j * Z₀ ^ j))
  set C_delta : Polynomial L :=
    Polynomial.C (S₀⁻¹ * (wp p z₁α + (α - g₁.coeff 0))) +
    ((1 + Polynomial.C (u₀⁻¹ ^ p) * Polynomial.X ^ p) ^ d - 1) -
    Polynomial.C (S₀⁻¹ * a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d
  set γ₁ : ℝ := min (min γ_dom γ_α) (min (-(p - 1 : ℝ) * addVal v S₀ / (p : ℝ)) ((p : ℝ) * η))
  have hηγ₁ : η < γ₁ := by
    dsimp only [γ₁]
    have hη_le : η ≤ γ_base / 2 := min_le_left _ _
    have hgb_dom : γ_base ≤ γ_dom := le_trans (min_le_left _ _) (min_le_left _ _)
    have hgb_α : γ_base ≤ γ_α := le_trans (min_le_left _ _) (min_le_right _ _)
    have hgb_S : γ_base ≤ -(p - 1 : ℝ) * addVal v S₀ / (p : ℝ) := min_le_right _ _
    exact lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by nlinarith))
  have haeu_val : addVal v (a_d ^ e * u₀ ^ d) = -M₁ := by
    have hS₀_pow : S₀ = (a_d ^ e * u₀ ^ d) ^ p := by
      dsimp only [S₀, Z₀]
      rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_succ', mul_pow, ← pow_mul, ← pow_mul,
        show m * d + 1 = p * e by omega, mul_comm d p, mul_comm e p]
    have haeu_ne : a_d ^ e * u₀ ^ d ≠ 0 := mul_ne_zero (pow_ne_zero e ha_ne) (pow_ne_zero d hu₀)
    have h := congrArg (addVal v) hS₀_pow
    rw [addVal_pow v haeu_ne p] at h
    dsimp only [M₁]
    have hdiv := eq_div_of_mul_eq hp_pos.ne' (by linarith : addVal v (a_d ^ e * u₀ ^ d) * (p : ℝ) = addVal v S₀)
    linarith [neg_div (p : ℝ) (addVal v S₀)]
  have hW_gb : HasGaussBound v (chordNewtonPoly d E_fixed C_delta K₀ - 1) (addVal v u₀ + η) γ₁ :=
    chordNewtonPoly_sub_one_gaussBound v p hnd hγ₁_pos hEf_ge hC_gb K₀
  have hc_dom : ∀ j : ℕ, HasValGe v ((Polynomial.C c).coeff j * Z₀ ^ j) (-M₂) := by
    intro j; rw [Polynomial.coeff_C]; split_ifs with h0
    · subst h0; simp [M₂, HasValGe]
    · simp [hasValGe_zero]
  have ⟨_, _, hQ_notcol⟩ :=
    single_row_Q_not_collapsed v p hd1 hnd ha_ne hu₀ haeu_val rfl hη_pos hηγ₁ hM_pos hη_lt_M
      (g₂ := Polynomial.C c) (by simpa using hc_ne) (by simp [M₂]) hc_dom hW_gb
  set Q0 := Polynomial.C (a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d *
    (Polynomial.C c).comp (Polynomial.C Z₀ * chordNewtonPoly d E_fixed C_delta K₀)
  -- Adding the CONSTANT `Polynomial.C (z₁α * c)` does not change `IsCollapsedAt`!
  have hQ_shift_notcol : ¬ IsCollapsedAt v p (Polynomial.C (z₁α * c) + Q0) (addVal v u₀ + η) := by
    intro hcol
    apply hQ_notcol
    intro j hj1 hndj
    have h := hcol j hj1 hndj
    have hC : asReduce p (Polynomial.C (z₁α * c)) = Polynomial.C (z₁α * c) := by
      rw [← Polynomial.monomial_zero_left, asReduce_monomial, splitP_zero, frobInv_zero]
    rw [asReduce_add, hC, Polynomial.coeff_add, Polynomial.coeff_C,
      ite_eq_right_iff.mpr (by omega), zero_add] at h
    exact h
  have hQ_bot : collapsedSubspace v p
      (Fin.append
        (fun _ : Fin 1 =>
          (Polynomial.C z₁α + Polynomial.C (a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d) *
            (shiftPoly (Polynomial.C c) x₀).comp (Polynomial.C Z₀ * chordNewtonPoly d E_fixed C_delta K₀) +
            (shiftPoly (0 : Polynomial L) x₀).comp (Polynomial.C Z₀ * chordNewtonPoly d E_fixed C_delta K₀))
        (fun j : Fin 0 => (shiftPoly (Fin.elim0 j) x₀).comp (Polynomial.C Z₀ * chordNewtonPoly d E_fixed C_delta K₀)))
      (addVal v u₀ + η) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c_vec hc_mem
    funext i
    have hi0 : i = 0 := Fin.eq_zero i
    subst hi0
    by_contra hc0
    have hc0' : c_vec 0 ≠ 0 := hc0
    have hmem := (collapsedSubspace v p _ (addVal v u₀ + η)).smul_mem (c_vec 0)⁻¹ hc_mem
    have hlin : linComb p
        (Fin.append
          (fun _ : Fin 1 =>
            (Polynomial.C z₁α + Polynomial.C (a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d) *
              (shiftPoly (Polynomial.C c) x₀).comp (Polynomial.C Z₀ * chordNewtonPoly d E_fixed C_delta K₀) +
              (shiftPoly (0 : Polynomial L) x₀).comp (Polynomial.C Z₀ * chordNewtonPoly d E_fixed C_delta K₀))
          (fun j : Fin 0 => (shiftPoly (Fin.elim0 j) x₀).comp (Polynomial.C Z₀ * chordNewtonPoly d E_fixed C_delta K₀)))
        ((c_vec 0)⁻¹ • c_vec) = Polynomial.C (z₁α * c) + Q0 := by
      unfold linComb
      rw [Fin.sum_univ_one]
      have h0eq : (0 : Fin (1 + 0)) = Fin.castAdd 0 (0 : Fin 1) := rfl
      rw [h0eq, Fin.append_left]
      have hsc : ((c_vec (Fin.castAdd 0 (0 : Fin 1)))⁻¹ • c_vec) (Fin.castAdd 0 (0 : Fin 1)) = 1 := by
        change (c_vec 0)⁻¹ * c_vec 0 = 1
        exact inv_mul_cancel₀ hc0'
      rw [hsc, zcast_one, map_one, one_mul]
      simp [Q0, shiftPoly, add_mul, map_mul]
    change IsCollapsedAt v p _ (addVal v u₀ + η) at hmem
    rw [hlin] at hmem
    exact hQ_shift_notcol hmem
  obtain ⟨x, z₁, hx_gt, hwp1, hrow2, _⟩ := htransfer K₀ le_rfl hQ_bot (fun _ => β) Fin.elim0
  exact ⟨x, z₁, hx_gt, hwp1, by simpa using hrow2 0⟩

/-- Helper for `coupled_nonlinear_curve_and_W1_surjective`: exact valuation of
`(asReduce p (C Z₀ * W_K)).coeff 1 = addVal v Z₀ / p - addVal v u₀`. -/
private theorem coupled_Q2_asReduce_coeff_one [PerfectRing L p]
    {d e K : ℕ} (hd1 : 1 ≤ d) (hnd : ¬ p ∣ d) (hK1 : 1 ≤ K)
    {a u₀ Z₀ S₀ : L} (ha : a ≠ 0) (hu₀ : u₀ ≠ 0) (hZ₀_ne : Z₀ ≠ 0) (hS₀_ne : S₀ ≠ 0)
    (hr₀_neg : addVal v Z₀ < 0) (hS₀_lt_r₀ : addVal v S₀ < addVal v Z₀)
    (haeu_val : addVal v (a ^ e * u₀ ^ d) = addVal v S₀ / (p : ℝ))
    {C_delta : Polynomial L}
    (hC_simp : C_delta =
      ((1 + Polynomial.C (u₀⁻¹ ^ p) * Polynomial.X ^ p) ^ d - 1) -
      Polynomial.C (S₀⁻¹ * a ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d)
    {η γ₁ : ℝ} (hη_pos : 0 < η) (hγ₁_eq : γ₁ = (p : ℝ) * η)
    (hη_lt_gap2 : η < ((p : ℝ) - 1) * (-addVal v Z₀) / ((p : ℝ) ^ 2))
    (hC_gb : HasGaussBound v C_delta (addVal v u₀ + η) γ₁) :
    let Q₂ := Polynomial.C Z₀ * chordNewtonPoly d 0 C_delta K
    (asReduce p Q₂).coeff 1 ≠ 0 ∧
    addVal v ((asReduce p Q₂).coeff 1) = addVal v Z₀ / (p : ℝ) - addVal v u₀ := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hS₀_neg : addVal v S₀ < 0 := lt_trans hS₀_lt_r₀ hr₀_neg
  have hγ₁_pos : 0 < γ₁ := by rw [hγ₁_eq]; exact mul_pos hp_pos hη_pos
  set γ_S : ℝ := -(p - 1 : ℝ) * addVal v S₀ / (p : ℝ)
  have hγS_pos : 0 < γ_S := div_pos (by nlinarith) hp_pos
  set gap_p2 : ℝ := ((p : ℝ) - 1) * (-addVal v Z₀) / ((p : ℝ) ^ 2)
  set W_K := chordNewtonPoly d 0 C_delta K
  intro Q₂
  have hW_gb : HasGaussBound v (W_K - 1) (addVal v u₀ + η) γ₁ :=
    chordNewtonPoly_sub_one_gaussBound v p hnd hγ₁_pos
      (fun _ => by rw [Polynomial.coeff_zero]; exact hasValGe_zero v _) hC_gb K
  have hd_ne : (d : L) ≠ 0 := fun hz => hnd ((CharP.cast_eq_zero_iff L p d).mp hz)
  have hA_gb0 : HasGaussBound v (Polynomial.C (S₀⁻¹ * a ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d)
      (addVal v u₀) γ_S := by
    have huX : HasGaussBound v (Polynomial.C u₀ + Polynomial.X) (addVal v u₀) (addVal v u₀) :=
      hasGaussBound_add v (hasGaussBound_C v (Or.inr le_rfl)) (hasGaussBound_X v (addVal v u₀))
    have hc_ge : HasValGe v (S₀⁻¹ * a ^ e) (-addVal v S₀ + (e : ℝ) * addVal v a) := by
      right; rw [addVal_mul v (inv_ne_zero hS₀_ne) (pow_ne_zero e ha),
        CoupledAS.addVal_inv v hS₀_ne, addVal_pow v ha e]
    have hm := hasGaussBound_C_mul v hc_ge (hasGaussBound_pow v huX d)
    have hval : (-addVal v S₀ + (e : ℝ) * addVal v a) + (d : ℝ) * addVal v u₀ = γ_S := by
      have h1 : (e : ℝ) * addVal v a + (d : ℝ) * addVal v u₀ = addVal v S₀ / (p : ℝ) := by
        rw [← addVal_pow v ha e, ← addVal_pow v hu₀ d,
          ← addVal_mul v (pow_ne_zero e ha) (pow_ne_zero d hu₀), haeu_val]
      dsimp only [γ_S]
      have hmul : (-addVal v S₀ + addVal v S₀ / (p : ℝ)) * (p : ℝ) = -((p : ℝ) - 1) * addVal v S₀ := by
        rw [add_mul, div_mul_cancel₀ _ hp_pos.ne']; ring
      have hdiv := eq_div_of_mul_eq hp_pos.ne' hmul
      linarith
    rwa [hval] at hm
  have hPpow_c01 : ∀ n : ℕ, n < p →
      (((1 + Polynomial.C (u₀⁻¹ ^ p) * Polynomial.X ^ p) ^ d - 1).coeff n) = 0 := by
    intro n hnp
    rw [one_add_pow_sub_one, poly_sum_coeff]
    apply Finset.sum_eq_zero
    intro j hj
    have hj1 : 1 ≤ j := Nat.pos_of_ne_zero (Finset.mem_erase.mp hj).1
    rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, ← Polynomial.C_eq_natCast, mul_assoc,
      mul_comm (Polynomial.X ^ _), ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr (fun _ => by have : p ≤ p * j := Nat.le_mul_of_pos_right p hj1; omega),
      mul_zero]
  have hC0 : HasValGe v (C_delta.coeff 0) γ_S := by
    rw [hC_simp, Polynomial.coeff_sub, hPpow_c01 0 (Fact.out : p.Prime).pos, zero_sub]
    exact CoupledAS.hasValGe_neg v (by simpa using hA_gb0 0)
  have hC1 : HasValGe v (C_delta.coeff 1) (γ_S - addVal v u₀) := by
    rw [hC_simp, Polynomial.coeff_sub, hPpow_c01 1 (Fact.out : p.Prime).one_lt, zero_sub]
    exact CoupledAS.hasValGe_neg v (by simpa using hA_gb0 1)
  have ⟨_, hWK_c1⟩ := chordNewtonPoly_coeff01_bound v p hnd hγS_pos hC0 hC1 K
  have hW1_cp_lead : (((1 + Polynomial.C (u₀⁻¹ ^ p) * Polynomial.X ^ p) ^ d - 1).coeff p) =
      (d : L) * u₀⁻¹ ^ p := by
    rw [one_add_pow_sub_one, poly_sum_coeff]
    have h1_mem : 1 ∈ (Finset.range (d + 1)).erase 0 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ h1_mem]
    have hterm1 : ((Polynomial.C (u₀⁻¹ ^ p) * Polynomial.X ^ p) ^ 1 * (Nat.choose d 1 : Polynomial L)).coeff p =
        (d : L) * u₀⁻¹ ^ p := by
      rw [pow_one, Nat.choose_one_right, ← Polynomial.C_eq_natCast, mul_comm _ (Polynomial.C (d : L)),
        ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
    have hrem : ∑ j ∈ ((Finset.range (d + 1)).erase 0).erase 1,
        ((Polynomial.C (u₀⁻¹ ^ p) * Polynomial.X ^ p) ^ j * (Nat.choose d j : Polynomial L)).coeff p = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj2 : 2 ≤ j := by
        have ⟨h1, h2⟩ := Finset.mem_erase.mp hj
        have h0 := (Finset.mem_erase.mp h2).1
        omega
      rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, ← Polynomial.C_eq_natCast, mul_assoc,
        mul_comm (Polynomial.X ^ _), ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (fun _ => by
          have hp1 : 0 < p := (Fact.out : p.Prime).pos
          nlinarith), mul_zero]
    rw [hterm1, hrem, add_zero]
  have hW1_cp : (chordNewtonPoly d 0 C_delta 1).coeff p =
      u₀⁻¹ ^ p - (d : L)⁻¹ * (Polynomial.C (S₀⁻¹ * a ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d).coeff p := by
    have hW1_eq : chordNewtonPoly d 0 C_delta 1 = 1 + Polynomial.C (d : L)⁻¹ * C_delta := by
      simp [chordNewtonPoly]
    rw [hW1_eq, Polynomial.coeff_add, Polynomial.coeff_one,
      ite_eq_right_iff.mpr (fun h : p = 0 => absurd h (Fact.out : p.Prime).ne_zero),
      zero_add, Polynomial.coeff_C_mul,
      hC_simp, Polynomial.coeff_sub, hW1_cp_lead, mul_sub, ← mul_assoc, inv_mul_cancel₀ hd_ne, one_mul]
  have hWK_sub_W1 : HasGaussBound v (W_K - chordNewtonPoly d 0 C_delta 1) (addVal v u₀ + η) (2 * γ₁) := by
    have hK_eq : K = (K - 1) + 1 := by omega
    dsimp only [W_K]; rw [hK_eq]
    exact chordNewtonPoly_sub_one_step_gaussBound v p hd1 hnd hγ₁_pos hC_gb (K - 1)
  have hWK_cp : W_K.coeff p ≠ 0 ∧ addVal v (W_K.coeff p) = -(p : ℝ) * addVal v u₀ := by
    have hsplit : W_K.coeff p = u₀⁻¹ ^ p +
        ((-(d : L)⁻¹ * (Polynomial.C (S₀⁻¹ * a ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d).coeff p) +
          (W_K - chordNewtonPoly d 0 C_delta 1).coeff p) := by
      have h1 : W_K.coeff p = (chordNewtonPoly d 0 C_delta 1).coeff p +
          (W_K - chordNewtonPoly d 0 C_delta 1).coeff p := by
        rw [Polynomial.coeff_sub]; ring
      rw [h1, hW1_cp]; ring
    rw [hsplit]
    have hup_ne : u₀⁻¹ ^ p ≠ 0 := pow_ne_zero p (inv_ne_zero hu₀)
    have hup_val : addVal v (u₀⁻¹ ^ p) = -(p : ℝ) * addVal v u₀ := by
      rw [addVal_pow v (inv_ne_zero hu₀) p, CoupledAS.addVal_inv v hu₀]; ring
    have hd_inv_ge0 : HasValGe v (d : L)⁻¹ 0 := by
      right; rw [CoupledAS.addVal_inv v hd_ne, addVal_natCast_of_not_dvd v p hnd, neg_zero]
    have ht1 : HasValGt v (-(d : L)⁻¹ * (Polynomial.C (S₀⁻¹ * a ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d).coeff p)
        (addVal v (u₀⁻¹ ^ p)) := by
      rw [hup_val]
      have hm := CoupledAS.hasValGe_mul v (CoupledAS.hasValGe_neg v hd_inv_ge0) (hA_gb0 p)
      rw [zero_add] at hm
      exact hasValGe_imp_hasValGt v (by linarith only [hγS_pos]) hm
    have ht2 : HasValGt v ((W_K - chordNewtonPoly d 0 C_delta 1).coeff p) (addVal v (u₀⁻¹ ^ p)) := by
      rw [hup_val]
      have hb := hWK_sub_W1 p
      rw [hγ₁_eq] at hb
      have hpη_pos : 0 < (p : ℝ) * η := mul_pos hp_pos hη_pos
      exact hasValGe_imp_hasValGt v (by linarith only [hpη_pos]) hb
    have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hup_ne (hasValGt_add v ht1 ht2)
    exact ⟨hne, hval.trans hup_val⟩
  have hQ2_cp_ne : Q₂.coeff p ≠ 0 := by
    dsimp only [Q₂]; rw [Polynomial.coeff_C_mul]; exact mul_ne_zero hZ₀_ne hWK_cp.1
  have hQ2_cp_val : addVal v (Q₂.coeff p) = addVal v Z₀ - (p : ℝ) * addVal v u₀ := by
    dsimp only [Q₂]; rw [Polynomial.coeff_C_mul, addVal_mul v hZ₀_ne hWK_cp.1, hWK_cp.2]; ring
  have hp_mem : p ∈ Q₂.support := Polynomial.mem_support_iff.mpr hQ2_cp_ne
  have hsp_p : splitP p p = (1, 1) :=
    splitP_unique p (Fact.out : p.Prime).ne_zero (Nat.Prime.not_dvd_one (Fact.out : p.Prime)) (by simp)
  have hcoeff1 : (asReduce p Q₂).coeff 1 = frobInv p 1 (Q₂.coeff p) +
      ∑ n ∈ Q₂.support.erase p,
        if (splitP p n).2 = 1 then frobInv p (splitP p n).1 (Q₂.coeff n) else 0 := by
    unfold asReduce
    rw [poly_sum_coeff, ← Finset.add_sum_erase _ _ hp_mem]
    congr 1
    · rw [hsp_p, Polynomial.coeff_monomial_same]
    · apply Finset.sum_congr rfl
      intro n _; rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [hcoeff1]
  have hmain_ne : frobInv p 1 (Q₂.coeff p) ≠ 0 := by
    intro hz
    have := frobInv_pow_p_iter p 1 (Q₂.coeff p)
    rw [hz, pow_one, zero_pow (Fact.out : p.Prime).ne_zero] at this
    exact hQ2_cp_ne this.symm
  have hmain_val : addVal v (frobInv p 1 (Q₂.coeff p)) = addVal v Z₀ / (p : ℝ) - addVal v u₀ := by
    rw [addVal_frobInv v p 1 hQ2_cp_ne, hQ2_cp_val, pow_one, sub_div, mul_div_cancel_left₀ _ hp_pos.ne']
  have hQ2_rem_gb : HasGaussBound v (Polynomial.C Z₀ * (W_K - 1)) (addVal v u₀ + η) (addVal v Z₀ + γ₁) :=
    hasGaussBound_C_mul v (Or.inr le_rfl) hW_gb
  have hrem_gt : HasValGt v
      (∑ n ∈ Q₂.support.erase p,
        if (splitP p n).2 = 1 then frobInv p (splitP p n).1 (Q₂.coeff n) else 0)
      (addVal v (frobInv p 1 (Q₂.coeff p))) := by
    rw [hmain_val]
    apply hasValGt_sum
    intro n hn
    have hnp : n ≠ p := (Finset.mem_erase.mp hn).1
    split_ifs with hsp
    · have hspec := (splitP_spec p n).1
      rw [hsp, mul_one] at hspec
      set e_n := (splitP p n).1
      by_cases he0 : e_n = 0
      · have hn1 : n = 1 := by rw [hspec, he0, pow_zero]
        rw [he0, frobInv_zero, hn1]
        have hQ2_1 : Q₂.coeff 1 = Z₀ * (W_K - 1).coeff 1 := by
          dsimp only [Q₂]; rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub,
            Polynomial.coeff_one, ite_eq_right_iff.mpr (by omega), sub_zero]
        rw [hQ2_1]
        have hm := CoupledAS.hasValGe_mul v (Or.inr le_rfl : HasValGe v Z₀ (addVal v Z₀)) hWK_c1
        have hlt : addVal v Z₀ / (p : ℝ) - addVal v u₀ < addVal v Z₀ + (γ_S - addVal v u₀) := by
          have hmul : (addVal v Z₀ + γ_S - addVal v Z₀ / (p : ℝ)) * (p : ℝ) =
              ((p : ℝ) - 1) * (addVal v Z₀ - addVal v S₀) := by
            dsimp only [γ_S]
            rw [sub_mul, add_mul, div_mul_cancel₀ _ hp_pos.ne', div_mul_cancel₀ _ hp_pos.ne']
            ring
          have hpos : 0 < ((p : ℝ) - 1) * (addVal v Z₀ - addVal v S₀) :=
            mul_pos (by linarith only [hp2]) (by linarith only [hS₀_lt_r₀])
          have hpos2 : 0 < addVal v Z₀ + γ_S - addVal v Z₀ / (p : ℝ) := by
            by_contra hle; push Not at hle
            have hle2 : (addVal v Z₀ + γ_S - addVal v Z₀ / (p : ℝ)) * (p : ℝ) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg hle hp_pos.le
            linarith only [hmul, hpos, hle2]
          linarith only [hpos2]
        exact hasValGe_imp_hasValGt v hlt hm
      · have he2 : 2 ≤ e_n := by
          by_contra hlt; push Not at hlt
          have he1 : e_n = 1 := by omega
          apply hnp; rw [hspec, he1, pow_one]
        have hn_ge2 : 2 ≤ n := by
          rw [hspec]
          calc 2 ≤ p := (Fact.out : p.Prime).two_le
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ e_n := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
        have hQ2_n : Q₂.coeff n = (Polynomial.C Z₀ * (W_K - 1)).coeff n := by
          dsimp only [Q₂]
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
            Polynomial.coeff_one, ite_eq_right_iff.mpr (by omega), sub_zero]
        rw [hQ2_n]
        have hgb_n := hQ2_rem_gb n
        have hfrob := hasValGe_frobInv v p e_n hgb_n
        have hpe_pos : (0 : ℝ) < (p : ℝ) ^ e_n := pow_pos hp_pos e_n
        have hpe_gep2 : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ e_n := pow_le_pow_right₀ (by linarith) he2
        have hncast : (n : ℝ) = (p : ℝ) ^ e_n := by exact_mod_cast hspec
        have hdiv_eq : (addVal v Z₀ + γ₁ - (n : ℝ) * (addVal v u₀ + η)) / (p : ℝ) ^ e_n =
            addVal v Z₀ / (p : ℝ) ^ e_n + γ₁ / (p : ℝ) ^ e_n - (addVal v u₀ + η) := by
          rw [hncast, sub_div, add_div, mul_div_cancel_left₀ _ hpe_pos.ne']
        rw [hdiv_eq] at hfrob
        have hZ_div : addVal v Z₀ / (p : ℝ) ^ 2 ≤ addVal v Z₀ / (p : ℝ) ^ e_n := by
          have h1 : (-addVal v Z₀) / (p : ℝ) ^ e_n ≤ (-addVal v Z₀) / (p : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left (by linarith) (pow_pos hp_pos 2) hpe_gep2
          linarith [neg_div ((p : ℝ) ^ e_n) (addVal v Z₀), neg_div ((p : ℝ) ^ 2) (addVal v Z₀)]
        have hgap_eq : addVal v Z₀ / (p : ℝ) ^ 2 - addVal v Z₀ / (p : ℝ) = gap_p2 := by
          have hp2_ne : ((p : ℝ) ^ 2) ≠ 0 := (pow_pos hp_pos 2).ne'
          have hmul : (addVal v Z₀ / (p : ℝ) ^ 2 - addVal v Z₀ / (p : ℝ)) * (p : ℝ) ^ 2 =
              ((p : ℝ) - 1) * (-addVal v Z₀) := by
            rw [sub_mul, div_mul_cancel₀ _ hp2_ne, sq, ← mul_assoc, div_mul_cancel₀ _ hp_pos.ne']
            ring
          dsimp only [gap_p2]
          exact eq_div_of_mul_eq hp2_ne hmul
        have hγ_nn : 0 ≤ γ₁ / (p : ℝ) ^ e_n := div_nonneg hγ₁_pos.le hpe_pos.le
        exact hasValGe_imp_hasValGt v (by linarith only [hZ_div, hgap_eq, hγ_nn, hη_lt_gap2]) hfrob
    · exact hasValGt_zero v _
  have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hmain_ne hrem_gt
  exact ⟨hne, hval.trans hmain_val⟩

/-- **THEOREM 2C (Regime 3A Flagship — Simultaneous Surjectivity of Nonlinear Heisenberg Curve
Coupled With an Independent $W_1$ Row!):**
For ALL primes $p$, ALL degrees $d \ge 2$ with $p \nmid d$, ALL $a \in L^\times$ (arbitrary
non-$d$-th-power!), and ALL $r < 0$ with $v(a) + (d - 1) r < 0$:
the coupled nonlinear curve + $W_1$ system on $B^\circ(0, r)$,
$$z_1^p - z_1 = a x^d, \qquad z_2^p - z_2 = z_1 x - \beta, \qquad w^p - w = x - \gamma,$$
is **SIMULTANEOUSLY SURJECTIVE ONTO ALL OF $(L / \wp(L))^2$**! -/
theorem coupled_nonlinear_curve_and_W1_surjective [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHenselRoot : HasHenselSimpleRoot v)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {d : ℕ} (hd2 : 2 ≤ d) (hnd : ¬ p ∣ d)
    {a : L} (ha : a ≠ 0) {r : ℝ} (hr : r < 0)
    (hdom_cond : addVal v a + ((d - 1 : ℕ) : ℝ) * r < 0)
    (β γ : L) :
    ∃ x z₁ : L, HasValGt v x r ∧ wp p z₁ = a * x ^ d ∧
      ASEq p (z₁ * x) β ∧ ASEq p x γ := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hd1 : 1 ≤ d := by omega
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
  have hdom_pos : 0 < -(addVal v a + ((d - 1 : ℕ) : ℝ) * r) := by linarith
  -- Choose `ε > 0` so `r₀ ∈ (r, r + ε)` keeps `r₀ < 0` AND `v(a) + (d - 1) r₀ < 0`!
  let ε : ℝ := min ((-r) / 2) ((-(addVal v a + ((d - 1 : ℕ) : ℝ) * r)) / (2 * ((d - 1 : ℕ) : ℝ)))
  have hε_pos : 0 < ε := lt_min (by linarith) (by positivity)
  obtain ⟨e, m, _, hpem⟩ := exists_coprime_pe_eq_one_add_md p hd1 hnd
  let a_lo : ℝ := (r - (m : ℝ) * addVal v a) / (p : ℝ)
  let a_hi : ℝ := (r + ε - (m : ℝ) * addVal v a) / (p : ℝ)
  obtain ⟨u₀, hu₀, hu₀_lo, hu₀_hi⟩ :=
    exists_addVal_between v p hNontriv (div_lt_div_of_pos_right (by linarith : r - (m : ℝ) * addVal v a < r + ε - (m : ℝ) * addVal v a) hp_pos)
  set Z₀ : L := a ^ m * u₀ ^ p
  have hZ₀_ne : Z₀ ≠ 0 := mul_ne_zero (pow_ne_zero m ha) (pow_ne_zero p hu₀)
  have hZ₀_val : addVal v Z₀ = (m : ℝ) * addVal v a + (p : ℝ) * addVal v u₀ := by
    dsimp only [Z₀]; rw [addVal_mul v (pow_ne_zero m ha) (pow_ne_zero p hu₀),
      addVal_pow v ha m, addVal_pow v hu₀ p]
  have hr₀_gt : r < addVal v Z₀ := by linarith [(div_lt_iff₀ hp_pos).mp hu₀_lo]
  have hr₀_lt : addVal v Z₀ < r + ε := by linarith [(lt_div_iff₀ hp_pos).mp hu₀_hi]
  have hr₀_neg : addVal v Z₀ < 0 := by
    have h1 : ε ≤ (-r) / 2 := min_le_left _ _
    linarith
  set S₀ : L := a * Z₀ ^ d
  have hS₀_ne : S₀ ≠ 0 := mul_ne_zero ha (pow_ne_zero d hZ₀_ne)
  have hS₀_val : addVal v S₀ = addVal v a + (d : ℝ) * addVal v Z₀ := by
    dsimp only [S₀]; rw [addVal_mul v ha (pow_ne_zero d hZ₀_ne), addVal_pow v hZ₀_ne d]
  have hS₀_lt_r₀ : addVal v S₀ < addVal v Z₀ := by
    have h1 : ε ≤ (-(addVal v a + ((d - 1 : ℕ) : ℝ) * r)) / (2 * ((d - 1 : ℕ) : ℝ)) := min_le_right _ _
    have h2 : ((d - 1 : ℕ) : ℝ) * ε ≤ (-(addVal v a + ((d - 1 : ℕ) : ℝ) * r)) / 2 := by
      calc ((d - 1 : ℕ) : ℝ) * ε
          ≤ ((d - 1 : ℕ) : ℝ) * ((-(addVal v a + ((d - 1 : ℕ) : ℝ) * r)) / (2 * ((d - 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 hd1_pos.le
        _ = (-(addVal v a + ((d - 1 : ℕ) : ℝ) * r)) / 2 := by field_simp
    have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := Nat.cast_sub hd1
    rw [hS₀_val]
    have h3 : ((d - 1 : ℕ) : ℝ) * (addVal v Z₀ - r) < ((d - 1 : ℕ) : ℝ) * ε :=
      mul_lt_mul_of_pos_left (by linarith) hd1_pos
    rw [hsub] at h2 h3 hdom_cond
    linarith
  have hS₀_neg : addVal v S₀ < 0 := lt_trans hS₀_lt_r₀ hr₀_neg
  -- Set up `f₁ = C a * X^d`, `x₀ = 0`, `α = 0`, `z₁α = 0`!
  let f₁ : Polynomial L := Polynomial.C a * Polynomial.X ^ d
  have hsh_f1 : shiftPoly f₁ 0 = f₁ := by unfold shiftPoly; simp
  have hf1_cd : (shiftPoly f₁ 0).coeff d = a := by
    rw [hsh_f1]; simp [f₁, Polynomial.C_mul_X_pow_eq_monomial]
  have hf1_c0 : (shiftPoly f₁ 0).coeff 0 = 0 := by
    rw [hsh_f1]; dsimp only [f₁]
    rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Finsupp.single_apply,
      ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
  have hdom : ∀ j : ℕ, 1 ≤ j → j ≠ d →
      HasValGe v ((shiftPoly f₁ 0).coeff j)
        (addVal v ((shiftPoly f₁ 0).coeff d) +
          (d : ℝ) * addVal v ((shiftPoly f₁ 0).coeff d ^ m * u₀ ^ p) -
          (j : ℝ) * addVal v ((shiftPoly f₁ 0).coeff d ^ m * u₀ ^ p) + 1) := by
    intro j _ hjd
    rw [hsh_f1]; dsimp only [f₁]
    rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Finsupp.single_apply,
      ite_eq_right_iff.mpr (fun h => absurd h hjd.symm)]
    exact hasValGe_zero v _
  have hresα : HasValGe v (wp p (0 : L) + ((0 : L) - (shiftPoly f₁ 0).coeff 0)) (addVal v S₀ + 1) := by
    rw [wp_zero, hf1_c0, sub_zero, add_zero]; exact hasValGe_zero v _
  -- Choose `η > 0` small enough for BOTH `Q₁` and `Q₂`!
  set γ_S : ℝ := -(p - 1 : ℝ) * addVal v S₀ / (p : ℝ)
  have hγS_pos : 0 < γ_S := div_pos (by nlinarith) hp_pos
  set M₁ : ℝ := -addVal v S₀ / (p : ℝ)
  set M₂ : ℝ := -addVal v Z₀
  have hM12_pos : 0 < M₁ + M₂ := by dsimp only [M₁, M₂]; linarith [div_pos (neg_pos.mpr hS₀_neg) hp_pos]
  let gap_p2 : ℝ := ((p : ℝ) - 1) * (-addVal v Z₀) / ((p : ℝ) ^ 2)
  have hgap_p2_pos : 0 < gap_p2 := div_pos (by nlinarith) (pow_pos hp_pos 2)
  have hZ0_neg_pos : 0 < -addVal v Z₀ := by linarith
  let η : ℝ := min (min (min (1 / (2 * (p : ℝ))) (γ_S / (2 * (p : ℝ)))) ((M₁ + M₂) / 4))
                   (min (gap_p2 / 2) ((-addVal v Z₀) / (2 * (p : ℝ))))
  have hη_pos : 0 < η :=
    lt_min (lt_min (lt_min (by positivity) (by positivity)) (by linarith))
           (lt_min (by linarith) (by positivity))
  have hpη_le_1 : (p : ℝ) * η ≤ 1 := by
    have h : η ≤ 1 / (2 * (p : ℝ)) :=
      le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    have h1 : (p : ℝ) * (1 / (2 * (p : ℝ))) = 1 / 2 := by field_simp
    nlinarith
  have hpη_le_γS : (p : ℝ) * η ≤ γ_S := by
    have h : η ≤ γ_S / (2 * (p : ℝ)) :=
      le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    have h1 : (p : ℝ) * (γ_S / (2 * (p : ℝ))) = γ_S / 2 := by field_simp
    nlinarith
  have hη_lt_M12 : η < (M₁ + M₂) / 2 := by
    have h : η ≤ (M₁ + M₂) / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  have hη_lt_gap2 : η < gap_p2 := by
    have h : η ≤ gap_p2 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hη_lt_r0p : η < (-addVal v Z₀) / (p : ℝ) := by
    have h : η ≤ (-addVal v Z₀) / (2 * (p : ℝ)) := le_trans (min_le_right _ _) (min_le_right _ _)
    have hpos : 0 < (-addVal v Z₀) / (p : ℝ) := div_pos (by linarith) hp_pos
    have h2 : (-addVal v Z₀) / (2 * (p : ℝ)) = ((-addVal v Z₀) / (p : ℝ)) / 2 := by ring
    linarith
  obtain ⟨hγ₁_pos, _, hC_gb, K₀, htransfer⟩ :=
    chord_newton_curve_transfer v p hHensel hHenselRoot hNontriv (r := r) hd1 hnd hpem hu₀
      (by rwa [hf1_cd]) (by rwa [hf1_cd] : r < addVal v _) (by rwa [hf1_cd])
      one_pos hdom one_pos (by rwa [hf1_cd]) hη_pos
      (m_r := 1) (q := 1) (fun _ => Polynomial.X) (fun _ => 0) (fun _ => Polynomial.X)
  -- Rewrite `(shiftPoly f₁ 0).coeff d` to `a` immediately so no `whnf` expansion ever occurs!
  rw [hf1_cd] at hγ₁_pos hC_gb htransfer
  -- Take `K := max K₀ 1` so `K = (K - 1) + 1`!
  let K : ℕ := max K₀ 1
  have hKK₀ : K₀ ≤ K := le_max_left _ _
  have hK1 : 1 ≤ K := le_max_right _ _
  -- Note `E_fixed = 0` for `f₁ = C a * X^d`!
  have hEf_zero :
      (∑ j ∈ (shiftPoly f₁ 0).support.filter (fun j => 1 ≤ j ∧ j ≠ d),
        Polynomial.monomial j (S₀⁻¹ * ((shiftPoly f₁ 0).coeff j * Z₀ ^ j))) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hjd : j ≠ d := (Finset.mem_filter.mp hj).2.2
    rw [hsh_f1]; dsimp only [f₁]
    rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Finsupp.single_apply,
      ite_eq_right_iff.mpr (fun h => absurd h hjd.symm),
      zero_mul, mul_zero, Polynomial.monomial_zero_right]
  rw [hEf_zero] at htransfer
  set C_delta : Polynomial L :=
    Polynomial.C (S₀⁻¹ * (wp p (0 : L) + ((0 : L) - (shiftPoly f₁ 0).coeff 0))) +
    ((1 + Polynomial.C (u₀⁻¹ ^ p) * Polynomial.X ^ p) ^ d - 1) -
    Polynomial.C (S₀⁻¹ * a ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d
  have hC_simp : C_delta =
      ((1 + Polynomial.C (u₀⁻¹ ^ p) * Polynomial.X ^ p) ^ d - 1) -
      Polynomial.C (S₀⁻¹ * a ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d := by
    dsimp only [C_delta]; rw [wp_zero, hf1_c0, sub_zero, add_zero, mul_zero, map_zero, zero_add]
  set γ₁ : ℝ := min (min (1 : ℝ) 1) (min γ_S ((p : ℝ) * η))
  have hγ₁_eq : γ₁ = (p : ℝ) * η := by
    dsimp only [γ₁]
    rw [min_self, min_eq_right hpη_le_γS, min_eq_right hpη_le_1]
  have hηγ₁ : η < γ₁ := by rw [hγ₁_eq]; nlinarith
  have hγ₁_pos' : 0 < γ₁ := hγ₁_pos
  have hC_gb' : HasGaussBound v C_delta (addVal v u₀ + η) γ₁ := hC_gb
  have hW_gb : HasGaussBound v (chordNewtonPoly d 0 C_delta K - 1) (addVal v u₀ + η) γ₁ :=
    chordNewtonPoly_sub_one_gaussBound v p hnd hγ₁_pos'
      (fun _ => by rw [Polynomial.coeff_zero]; exact hasValGe_zero v _) hC_gb' K
  -- Exact `(asReduce p Q₁).coeff 1` valuation = `-(M₁ + M₂) - addVal v u₀`!
  have haeu_val : addVal v (a ^ e * u₀ ^ d) = -M₁ := by
    have hS₀_pow : S₀ = (a ^ e * u₀ ^ d) ^ p := by
      dsimp only [S₀, Z₀]
      rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_succ', mul_pow, ← pow_mul, ← pow_mul,
        show m * d + 1 = p * e by omega, mul_comm d p, mul_comm e p]
    have haeu_ne : a ^ e * u₀ ^ d ≠ 0 := mul_ne_zero (pow_ne_zero e ha) (pow_ne_zero d hu₀)
    have h := congrArg (addVal v) hS₀_pow
    rw [addVal_pow v haeu_ne p] at h
    dsimp only [M₁]
    have hdiv := eq_div_of_mul_eq hp_pos.ne' (by linarith : addVal v (a ^ e * u₀ ^ d) * (p : ℝ) = addVal v S₀)
    linarith [neg_div (p : ℝ) (addVal v S₀)]
  have hX_dom : ∀ j : ℕ, HasValGe v ((Polynomial.X : Polynomial L).coeff j * Z₀ ^ j) (-M₂) := by
    intro j; rw [Polynomial.coeff_X]; split_ifs with h1
    · subst h1; simp [M₂, HasValGe]
    · simp [hasValGe_zero]
  set W_K := chordNewtonPoly d 0 C_delta K
  set Q₁ := Polynomial.C (a ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d * (Polynomial.C Z₀ * W_K)
  set Q₂ := Polynomial.C Z₀ * W_K
  have ⟨hQ1_red_ne, hQ1_red_val, _⟩ :=
    single_row_Q_not_collapsed v p hd1 hnd ha hu₀ haeu_val rfl hη_pos hηγ₁ hM12_pos hη_lt_M12
      (g₂ := Polynomial.X) (W_K := W_K) (by simpa using hZ₀_ne) (by simp [M₂]) hX_dom hW_gb
  simp only [Polynomial.X_comp] at hQ1_red_ne hQ1_red_val
  -- Now compute exact `(asReduce p Q₂).coeff 1` valuation = `addVal v Z₀ / p - addVal v u₀`!
  have haeu_val_div : addVal v (a ^ e * u₀ ^ d) = addVal v S₀ / (p : ℝ) := by
    rw [haeu_val]; dsimp only [M₁]; linarith [neg_div (p : ℝ) (addVal v S₀)]
  have hQ2_red : (asReduce p Q₂).coeff 1 ≠ 0 ∧
      addVal v ((asReduce p Q₂).coeff 1) = addVal v Z₀ / (p : ℝ) - addVal v u₀ :=
    coupled_Q2_asReduce_coeff_one v p hd1 hnd hK1 ha hu₀ hZ₀_ne hS₀_ne hr₀_neg hS₀_lt_r₀
      haeu_val_div hC_simp hη_pos hγ₁_eq hη_lt_gap2 hC_gb'
  -- Compare `(asReduce p Q₁).coeff 1` vs `(asReduce p Q₂).coeff 1`!
  have hval_lt : addVal v ((asReduce p Q₁).coeff 1) < addVal v ((asReduce p Q₂).coeff 1) := by
    rw [hQ1_red_val, hQ2_red.2]
    dsimp only [M₁, M₂]
    have hmul : ((addVal v Z₀ / (p : ℝ) - addVal v u₀) -
        (-(-addVal v S₀ / (p : ℝ) + -addVal v Z₀) - addVal v u₀)) * (p : ℝ) =
        -addVal v S₀ + ((p : ℝ) - 1) * (-addVal v Z₀) := by
      have h1 : (addVal v Z₀ / (p : ℝ)) * (p : ℝ) = addVal v Z₀ := div_mul_cancel₀ _ hp_pos.ne'
      have h2 : (-addVal v S₀ / (p : ℝ)) * (p : ℝ) = -addVal v S₀ := div_mul_cancel₀ _ hp_pos.ne'
      linear_combination h1 + h2
    have hpos : 0 < -addVal v S₀ + ((p : ℝ) - 1) * (-addVal v Z₀) := by
      have h1 : 0 < ((p : ℝ) - 1) * (-addVal v Z₀) :=
        mul_pos (by linarith only [hp2]) (by linarith only [hr₀_neg])
      linarith only [hS₀_neg, h1]
    by_contra hle; push Not at hle
    have hle2 : ((addVal v Z₀ / (p : ℝ) - addVal v u₀) -
        (-(-addVal v S₀ / (p : ℝ) + -addVal v Z₀) - addVal v u₀)) * (p : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith only [hle]) hp_pos.le
    linarith only [hmul, hpos, hle2]
  -- Show `collapsedSubspace = ⊥` for `(Q₁, Q₂)` at `addVal v u₀ + η`!
  have hpair_bot : collapsedSubspace v p ![Q₁, Q₂] (addVal v u₀ + η) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    have hcomb : linComb p ![Q₁, Q₂] c =
        Polynomial.C (zcast p (c 0) : L) * Q₁ + Polynomial.C (zcast p (c 1) : L) * Q₂ := by
      unfold linComb; rw [Fin.sum_univ_two]; simp
    have hcol1 := hc 1 le_rfl (Nat.Prime.not_dvd_one (Fact.out : p.Prime))
    rw [hcomb, asReduce_add, asReduce_zcast_smul, asReduce_zcast_smul, Polynomial.coeff_add,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul] at hcol1
    have hc0 : c 0 = 0 := by
      by_contra hc0_ne
      have hz0_ne : (zcast p (c 0) : L) ≠ 0 := fun hz =>
        hc0_ne ((ZMod.castHom (dvd_refl p) L).injective (by rwa [map_zero]))
      have ht1_ne : (zcast p (c 0) : L) * (asReduce p Q₁).coeff 1 ≠ 0 := mul_ne_zero hz0_ne hQ1_red_ne
      have ht1_val : addVal v ((zcast p (c 0) : L) * (asReduce p Q₁).coeff 1) =
          addVal v ((asReduce p Q₁).coeff 1) := by
        rw [addVal_mul v hz0_ne hQ1_red_ne, addVal_zcast v p hc0_ne, zero_add]
      have ht2_gt : HasValGt v ((zcast p (c 1) : L) * (asReduce p Q₂).coeff 1)
          (addVal v ((zcast p (c 0) : L) * (asReduce p Q₁).coeff 1)) := by
        rw [ht1_val]
        by_cases hc1_0 : c 1 = 0
        · rw [hc1_0, zcast_zero, zero_mul]; exact hasValGt_zero v _
        · right
          have hz1_ne : (zcast p (c 1) : L) ≠ 0 := fun hz =>
            hc1_0 ((ZMod.castHom (dvd_refl p) L).injective (by rwa [map_zero]))
          rw [addVal_mul v hz1_ne hQ2_red.1, addVal_zcast v p hc1_0, zero_add]
          exact hval_lt
      have ⟨hsum_ne, hsum_val⟩ := addVal_add_eq_of_hasValGt v ht1_ne ht2_gt
      have hge := hcol1.resolve_left hsum_ne
      rw [hsum_val, ht1_val, hQ1_red_val] at hge
      push_cast at hge
      linarith only [hge, hη_lt_M12, hM12_pos]
    have hc1 : c 1 = 0 := by
      by_contra hc1_ne
      rw [hc0, zcast_zero, zero_mul, zero_add] at hcol1
      have hz1_ne : (zcast p (c 1) : L) ≠ 0 := fun hz =>
        hc1_ne ((ZMod.castHom (dvd_refl p) L).injective (by rwa [map_zero]))
      have ht2_ne : (zcast p (c 1) : L) * (asReduce p Q₂).coeff 1 ≠ 0 := mul_ne_zero hz1_ne hQ2_red.1
      have hge := hcol1.resolve_left ht2_ne
      rw [addVal_mul v hz1_ne hQ2_red.1, addVal_zcast v p hc1_ne, zero_add, hQ2_red.2] at hge
      push_cast at hge
      have hneg := neg_div (p : ℝ) (addVal v Z₀)
      linarith only [hge, hη_lt_r0p, hneg]
    funext i; fin_cases i
    · exact hc0
    · exact hc1
  obtain ⟨x, z₁, hx_gt, hwp1, hrow2, haux_sol⟩ :=
    htransfer K hKK₀ (by
      have hpair : (Fin.append
          (fun _ : Fin 1 =>
            (Polynomial.C (0 : L) + Polynomial.C (a ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d) *
              (shiftPoly Polynomial.X 0).comp (Polynomial.C (a ^ m * u₀ ^ p) * chordNewtonPoly d 0 C_delta K) +
              (shiftPoly (0 : Polynomial L) 0).comp (Polynomial.C (a ^ m * u₀ ^ p) * chordNewtonPoly d 0 C_delta K))
          (fun _ : Fin 1 =>
            (shiftPoly Polynomial.X 0).comp (Polynomial.C (a ^ m * u₀ ^ p) * chordNewtonPoly d 0 C_delta K))) =
          ![Q₁, Q₂] := by
        funext i
        fin_cases i
        · change (Fin.append _ _ (Fin.castAdd 1 (0 : Fin 1))) = Q₁
          rw [Fin.append_left]
          simp only [Q₁, W_K, Z₀, shiftPoly, Polynomial.C_0, zero_add, Polynomial.X_comp,
            Polynomial.zero_comp, add_zero]
        · change (Fin.append _ _ (Fin.natAdd 1 (0 : Fin 1))) = Q₂
          rw [Fin.append_right]
          simp only [Q₂, W_K, Z₀, shiftPoly, Polynomial.X_comp, Polynomial.C_0, zero_add]
      rw [hpair]
      exact hpair_bot) (fun _ => β) (fun _ => γ)
  rw [sub_zero] at hx_gt
  have hwp1' : wp p z₁ = a * x ^ d := by
    simpa [f₁] using hwp1
  exact ⟨x, z₁, hx_gt, hwp1', by simpa using hrow2 0, by simpa using haux_sol 0⟩

end ChordNewtonHensel

/-! ## Section 3: Collapsed-$f_1$ Multi-Row Finite Union of $\le p$ Affine Subspaces, Open-Ball
Coupled Non-Affineness (Regime 3B), and Closed-Ball Critical Boundary Non-Affineness (Regime 2) -/

section CollapsedMultiRowUnionAndBoundary

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p]

/-- **THEOREM 3A (Collapsed-$f_1$ General $m$-Row Finite Union of at Most $p$ Affine Subspaces):**
Over ANY perfect rank-1 char-$p$ valued field $(L, v)$ with $\mathfrak{m}_L \subseteq \wp(L)$
and nontrivial valuation: for ANY collapsed polynomial $f_1$ (`IsCollapsedAt v p (shiftPoly f₁ x₀) r`),
ANY $m \ge 1$ coupled Row-2 polynomials $(f_{2,i}, f_{3,i})$, and ANY fixed $\alpha \in L$:
the joint $(\beta_1, \dots, \beta_m)$-image on the open ball $B^\circ(x_0, r)$ is EITHER
1. **Empty** (when $f_1(x_0) - \alpha \notin \wp(L)$), OR
2. An **EXACT finite union of at most $p$ affine $\mathbb{F}_p$-subspaces**
   $\bigcup_{k \in \mathbb{F}_p} A_k \subseteq (L / \wp(L))^m$,
   where each $A_k$ is cut out by an explicit stabilized subspace
   $V(k) \le (\mathrm{Fin}\,m \to \mathrm{ZMod}\,p)$ pinned at $(z_{1,0} + k) f_{2,i}(x_0) + f_{3,i}(x_0)$! -/
theorem perfect_collapsed_f1_coupled_finite_union_affine [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (f₁ : Polynomial L) {m : ℕ} (f₂ f₃ : Fin m → Polynomial L)
    (x₀ : L) (r : ℝ)
    (hcol1 : IsCollapsedAt v p (shiftPoly f₁ x₀) r) (α : L) :
    (∀ β : Fin m → L, ¬ ∃ x z₁ : L, HasValGt v (x - x₀) r ∧ wp p z₁ = f₁.eval x - α ∧
      ∀ i : Fin m, ASEq p (z₁ * (f₂ i).eval x + (f₃ i).eval x) (β i)) ∨
    (∃ (z₁₀ : L) (V : ZMod p → Submodule (ZMod p) (Fin m → ZMod p)),
      wp p z₁₀ = f₁.eval x₀ - α ∧
      ∀ β : Fin m → L,
        (∃ x z₁ : L, HasValGt v (x - x₀) r ∧ wp p z₁ = f₁.eval x - α ∧
          ∀ i : Fin m, ASEq p (z₁ * (f₂ i).eval x + (f₃ i).eval x) (β i)) ↔
        ∃ k : ZMod p, ∀ c ∈ V k,
          ASEq p (∑ i : Fin m, zcast p (c i) * ((z₁₀ + (zcast p k : L)) * (f₂ i).eval x₀ + (f₃ i).eval x₀))
                 (∑ i : Fin m, zcast p (c i) * β i)) := by
  classical
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  by_cases hα : InWP p (f₁.eval x₀ - α)
  · right
    obtain ⟨z₁₀, hz₁₀⟩ := hα
    let g₁ : Polynomial L := shiftPoly f₁ x₀
    let g₂ : Fin m → Polynomial L := fun i => shiftPoly (f₂ i) x₀
    let g₃ : Fin m → Polynomial L := fun i => shiftPoly (f₃ i) x₀
    obtain ⟨P₀, hP₀⟩ := asReduce_sub_mem_wp_poly p g₁
    let P₁ : Polynomial L := P₀ - Polynomial.C (P₀.coeff 0)
    have hP₁_zero : P₁.eval 0 = 0 := by simp [P₁, Polynomial.coeff_zero_eq_eval_zero]
    have hP₁_wp : wp p P₁ = g₁ - asReduce p g₁ := by
      have hc0 : (wp p P₀).coeff 0 = 0 := by
        rw [hP₀, Polynomial.coeff_sub, asReduce_coeff_zero, sub_self]
      have hwp0 : wp p (P₀.coeff 0) = 0 := by
        have hev : (wp p P₀).eval 0 = wp p (P₀.eval 0) := by
          simp [wp, Polynomial.eval_sub, Polynomial.eval_pow]
        rwa [Polynomial.coeff_zero_eq_eval_zero, hev, ← Polynomial.coeff_zero_eq_eval_zero] at hc0
      have hC0 : wp p (Polynomial.C (P₀.coeff 0)) = 0 := by
        simp only [wp, ← map_pow, ← map_sub]
        change Polynomial.C (wp p (P₀.coeff 0)) = 0
        rw [hwp0, map_zero]
      dsimp only [P₁]; rw [wp_sub, hC0, sub_zero, hP₀]
    let ε₁ : Polynomial L := asReduce p g₁ - Polynomial.C (g₁.eval 0)
    have hε₁_zero : ε₁.eval 0 = 0 := by
      dsimp only [ε₁]
      rw [Polynomial.eval_sub, Polynomial.eval_C, ← Polynomial.coeff_zero_eq_eval_zero,
        asReduce_coeff_zero, Polynomial.coeff_zero_eq_eval_zero, sub_self]
    have hε₁_gb : ∀ r' : ℝ, r < r' → HasGaussBound v ε₁ r' (r' - r) := by
      intro r' hr' n
      by_cases hn0 : n = 0
      · subst hn0
        have hc0 : ε₁.coeff 0 = 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
        rw [hc0]; exact hasValGe_zero v _
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        have hcoeff_eq : ε₁.coeff n = (asReduce p g₁).coeff n := by
          dsimp only [ε₁]; rw [Polynomial.coeff_sub, Polynomial.coeff_C,
            ite_eq_right_iff.mpr (fun h => absurd h hn0), sub_zero]
        rw [hcoeff_eq]
        by_cases hd : p ∣ n
        · rw [asReduce_coeff_dvd p g₁ hn0 hd]; exact hasValGe_zero v _
        · have hge := hcol1 n hn1 hd
          have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          exact CoupledAS.hasValGe_mono v (by nlinarith) hge
    have hε₁_val : ∀ r' : ℝ, r < r' → ∀ Z : L, HasValGt v Z r' →
        HasValGe v (ε₁.eval Z) (r' - r) := by
      intro r' hr' Z hZ
      rw [Polynomial.eval_eq_sum]
      apply hasValGe_sum
      intro j _
      have hm := CoupledAS.hasValGe_mul v (hε₁_gb r' hr' j)
        (CoupledAS.hasValGe_pow v (hasValGt_imp_hasValGe v hZ) j)
      exact CoupledAS.hasValGe_mono v (by ring_nf; exact le_rfl) hm
    -- Uniform Gauss bound `C₂` for all `g₂ i` at `r` (and hence at any `r' ≥ r`)!
    have hC2_each : ∀ i : Fin m, ∃ C : ℝ, HasGaussBound v (g₂ i) r C := by
      intro i
      by_cases he : (g₂ i).support = ∅
      · refine ⟨0, fun n => ?_⟩
        have h0 : g₂ i = 0 := Polynomial.support_eq_empty.mp he
        rw [h0, Polynomial.coeff_zero]; exact hasValGe_zero v _
      · have hne : (g₂ i).support.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
        refine ⟨(g₂ i).support.inf' hne (fun j => addVal v ((g₂ i).coeff j) + (j : ℝ) * r), fun n => ?_⟩
        by_cases hcn : (g₂ i).coeff n = 0
        · exact Or.inl hcn
        · right
          have hle := Finset.inf'_le (f := fun j => addVal v ((g₂ i).coeff j) + (j : ℝ) * r)
            (Polynomial.mem_support_iff.mpr hcn)
          linarith
    choose C2_i hC2_i using hC2_each
    let C₂ : ℝ := Finset.univ.fold min 0 C2_i
    have hC2_gb : ∀ (i : Fin m) (r' : ℝ), r ≤ r' → HasGaussBound v (g₂ i) r' C₂ := by
      intro i r' hrr' n
      have hle : C₂ ≤ C2_i i :=
        fold_min_le_of_mem Finset.univ 0 C2_i (Finset.mem_univ i)
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      exact CoupledAS.hasValGe_mono v (by nlinarith) (hC2_i i n)
    have hC2_eval : ∀ (i : Fin m) (Z : L), HasValGe v Z r → HasValGe v ((g₂ i).eval Z) C₂ := by
      intro i Z hZ
      rw [Polynomial.eval_eq_sum]
      apply hasValGe_sum
      intro n _
      have hm := CoupledAS.hasValGe_mul v (hC2_gb i r le_rfl n) (CoupledAS.hasValGe_pow v hZ n)
      exact CoupledAS.hasValGe_mono v (by ring_nf; exact le_rfl) hm
    -- Truncated Row-2 polynomial tuple `Q k K i`!
    let Q : ZMod p → ℕ → Fin m → Polynomial L := fun k K i =>
      (Polynomial.C (z₁₀ + (zcast p k : L)) + P₁ + (henselTruncPoly p K).comp ε₁) * g₂ i + g₃ i
    have hQ_zero (k : ZMod p) (K : ℕ) (i : Fin m) :
        (Q k K i).eval 0 = (z₁₀ + (zcast p k : L)) * (f₂ i).eval x₀ + (f₃ i).eval x₀ := by
      have hH0 : ((henselTruncPoly p K).comp ε₁).eval 0 = 0 := by
        rw [Polynomial.eval_comp, hε₁_zero]
        dsimp only [henselTruncPoly]
        rw [Polynomial.eval_neg, neg_eq_zero]
        change (Polynomial.evalRingHom (0 : L)) (∑ j ∈ Finset.range K, (Polynomial.X : Polynomial L) ^ (p ^ j)) = 0
        rw [map_sum]
        apply Finset.sum_eq_zero; intro j _
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X]
        exact zero_pow (pow_ne_zero j (Fact.out : p.Prime).ne_zero)
      simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        hP₁_zero, hH0, add_zero]
      simp [g₂, g₃, shiftPoly_eval]
    have happrox (k : ZMod p) (K : ℕ) (r' : ℝ) (hr' : r < r')
        (hprec : 0 < (p : ℝ) ^ K * (r' - r) + C₂) (Z : L) (hZ : HasValGt v Z r')
        (h_Z : L) (hh_wp : wp p h_Z = ε₁.eval Z) (hh_gt : HasValGt v h_Z 0) (i : Fin m) :
        ASEq p ((z₁₀ + (zcast p k : L) + P₁.eval Z + h_Z) * (g₂ i).eval Z + (g₃ i).eval Z)
               ((Q k K i).eval Z) := by
      have hdiff : ((z₁₀ + (zcast p k : L) + P₁.eval Z + h_Z) * (g₂ i).eval Z + (g₃ i).eval Z) -
          (Q k K i).eval Z = (h_Z - (henselTruncPoly p K).eval (ε₁.eval Z)) * (g₂ i).eval Z := by
        simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_comp]; ring
      rw [ASEq, hdiff]
      apply hHensel
      rw [val_lt_one_iff_hasValGt_zero]
      have herr := hasValGe_sub_henselTruncPoly v p (sub_pos.mpr hr') hh_wp hh_gt (hε₁_val r' hr' Z hZ) K
      have hg₂_ge := hC2_eval i Z (CoupledAS.hasValGe_mono v hr'.le (hasValGt_imp_hasValGe v hZ))
      exact hasValGt_zero_of_hasValGe_pos v hprec (CoupledAS.hasValGe_mul v herr hg₂_ge)
    -- Valid precision pairs `Valid K r'`!
    let Valid : ℕ → ℝ → Prop := fun K r' => r < r' ∧ 0 < (p : ℝ) ^ K * (r' - r) + C₂
    have hex_K_for_r' : ∀ r' : ℝ, r < r' → ∃ K : ℕ, Valid K r' := by
      intro r' hr'
      obtain ⟨N, hN⟩ := exists_nat_gt (|C₂| / (r' - r))
      refine ⟨N, hr', ?_⟩
      have h1 : |C₂| < (N : ℝ) * (r' - r) := (div_lt_iff₀ (sub_pos.mpr hr')).mp hN
      have h2 : (N : ℝ) ≤ (p : ℝ) ^ N := by
        have hnat : N ≤ p ^ N := le_trans (Nat.lt_two_pow_self (n := N)).le
          (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le N)
        exact_mod_cast hnat
      have h3 : -|C₂| ≤ C₂ := neg_abs_le C₂
      nlinarith
    -- Key stabilization lemma: if `K₁ ≤ K₂` and `Valid K₁ r'`, then
    -- `collapsedSubspace (Q k K₂) r' = collapsedSubspace (Q k K₁) r'`!
    have hK_inv : ∀ (k : ZMod p) (K₁ K₂ : ℕ) (r' : ℝ), K₁ ≤ K₂ → Valid K₁ r' →
        collapsedSubspace v p (Q k K₂) r' = collapsedSubspace v p (Q k K₁) r' := by
      intro k K₁ K₂ r' hK12 ⟨hr', hprec⟩
      have hdiff_col : ∀ i : Fin m, IsCollapsedAt v p (Q k K₂ i - Q k K₁ i) r' := by
        intro i
        have hdiff_eq : Q k K₂ i - Q k K₁ i =
            -(∑ j ∈ Finset.Ico K₁ K₂, ε₁ ^ (p ^ j)) * g₂ i := by
          dsimp only [Q, henselTruncPoly]
          rw [Polynomial.neg_comp, Polynomial.neg_comp, Polynomial.sum_comp, Polynomial.sum_comp]
          have hsum_split : (∑ j ∈ Finset.range K₂, ((Polynomial.X : Polynomial L) ^ (p ^ j)).comp ε₁) -
              (∑ j ∈ Finset.range K₁, ((Polynomial.X : Polynomial L) ^ (p ^ j)).comp ε₁) =
              ∑ j ∈ Finset.Ico K₁ K₂, ε₁ ^ (p ^ j) := by
            rw [← Finset.sum_range_add_sum_Ico _ hK12, add_sub_cancel_left]
            apply Finset.sum_congr rfl; intro j _; simp [Polynomial.pow_comp]
          linear_combination -g₂ i * hsum_split
        rw [hdiff_eq]
        apply isCollapsedAt_of_all_coeffs v p
        intro n _
        have hsum_gb : HasGaussBound v (-(∑ j ∈ Finset.Ico K₁ K₂, ε₁ ^ (p ^ j))) r'
            ((p : ℝ) ^ K₁ * (r' - r)) := by
          apply hasGaussBound_neg
          apply hasGaussBound_sum
          intro j hj
          have hj1 : K₁ ≤ j := (Finset.mem_Ico.mp hj).1
          have hpow := hasGaussBound_pow v (hε₁_gb r' hr') (p ^ j)
          push_cast at hpow
          have hp_le : (p : ℝ) ^ K₁ ≤ (p : ℝ) ^ j := pow_le_pow_right₀ (by linarith) hj1
          exact hasGaussBound_mono v (by nlinarith) hpow
        have hprod := hasGaussBound_mul v hsum_gb (hC2_gb i r' hr'.le) n
        exact CoupledAS.hasValGe_mono v (by linarith) hprod
      ext c
      change IsCollapsedAt v p (linComb p (Q k K₂) c) r' ↔ IsCollapsedAt v p (linComb p (Q k K₁) c) r'
      have hlin_diff : IsCollapsedAt v p (linComb p (Q k K₂) c - linComb p (Q k K₁) c) r' := by
        have heq : linComb p (Q k K₂) c - linComb p (Q k K₁) c =
            ∑ i : Fin m, Polynomial.C (zcast p (c i) : L) * (Q k K₂ i - Q k K₁ i) := by
          unfold linComb; rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro i _; ring
        rw [heq]
        have hsum_col : ∀ s : Finset (Fin m),
            IsCollapsedAt v p (∑ i ∈ s, Polynomial.C (zcast p (c i) : L) * (Q k K₂ i - Q k K₁ i)) r' := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using isCollapsedAt_zero v p r'
          | insert a s ha ih =>
            rw [Finset.sum_insert ha]
            exact isCollapsedAt_add v p (isCollapsedAt_zcast_smul v p (c a) (hdiff_col a)) ih
        exact hsum_col Finset.univ
      constructor
      · intro h2
        have h1 : linComb p (Q k K₁) c = linComb p (Q k K₂) c +
            Polynomial.C (zcast p (-1 : ZMod p) : L) * (linComb p (Q k K₂) c - linComb p (Q k K₁) c) := by
          simp
        rw [h1]
        exact isCollapsedAt_add v p h2 (isCollapsedAt_zcast_smul v p (-1) hlin_diff)
      · intro h1
        have h2 : linComb p (Q k K₂) c = linComb p (Q k K₁) c +
            (linComb p (Q k K₂) c - linComb p (Q k K₁) c) := by ring
        rw [h2]
        exact isCollapsedAt_add v p h1 hlin_diff
    -- Downward directedness of `{collapsedSubspace (Q k K) r' | Valid K r'}`!
    have hdir : ∀ (k : ZMod p) (K₁ K₂ : ℕ) (r₁ r₂ : ℝ), Valid K₁ r₁ → Valid K₂ r₂ →
        ∃ (K₃ : ℕ) (r₃ : ℝ), Valid K₃ r₃ ∧
          collapsedSubspace v p (Q k K₃) r₃ ≤ collapsedSubspace v p (Q k K₁) r₁ ∧
          collapsedSubspace v p (Q k K₃) r₃ ≤ collapsedSubspace v p (Q k K₂) r₂ := by
      intro k K₁ K₂ r₁ r₂ hV1 hV2
      let r₃ : ℝ := min r₁ r₂
      have hr₃ : r < r₃ := lt_min hV1.1 hV2.1
      obtain ⟨K', hV'⟩ := hex_K_for_r' r₃ hr₃
      let K₃ : ℕ := max K' (max K₁ K₂)
      have hK3_ge' : K' ≤ K₃ := le_max_left _ _
      have hK3_ge1 : K₁ ≤ K₃ := le_trans (le_max_left _ _) (le_max_right _ _)
      have hK3_ge2 : K₂ ≤ K₃ := le_trans (le_max_right _ _) (le_max_right _ _)
      have hV3 : Valid K₃ r₃ := ⟨hr₃, by
        have hp_le : (p : ℝ) ^ K' ≤ (p : ℝ) ^ K₃ := pow_le_pow_right₀ (by linarith) hK3_ge'
        have := hV'.2
        nlinarith⟩
      refine ⟨K₃, r₃, hV3, ?_, ?_⟩
      · rw [← hK_inv k K₁ K₃ r₁ hK3_ge1 hV1]
        intro c hc
        exact isCollapsedAt_mono v p (min_le_left r₁ r₂) hc
      · rw [← hK_inv k K₂ K₃ r₂ hK3_ge2 hV2]
        intro c hc
        exact isCollapsedAt_mono v p (min_le_right r₁ r₂) hc
    -- For each `k : ZMod p`, pick a minimum-cardinality stabilized pair `(K_k, r'_k)`!
    have hex_min : ∀ k : ZMod p, ∃ (K_k : ℕ) (r'_k : ℝ), Valid K_k r'_k ∧
        ∀ (K : ℕ) (r' : ℝ), Valid K r' →
          collapsedSubspace v p (Q k K_k) r'_k ≤ collapsedSubspace v p (Q k K) r' := by
      intro k
      let S_cards : Set ℕ := {n | ∃ (K : ℕ) (r' : ℝ), Valid K r' ∧
        Fintype.card (collapsedSubspace v p (Q k K) r') = n}
      have hSne : S_cards.Nonempty := by
        obtain ⟨K0, hV0⟩ := hex_K_for_r' (r + 1) (by linarith)
        exact ⟨_, K0, r + 1, hV0, rfl⟩
      let n_min := Nat.find hSne
      obtain ⟨K_k, r'_k, hVk, hcard_k⟩ := Nat.find_spec hSne
      refine ⟨K_k, r'_k, hVk, fun K r' hV => ?_⟩
      obtain ⟨K₃, r₃, hV3, hle1, hle2⟩ := hdir k K_k K r'_k r' hVk hV
      have hcard_le : Fintype.card (collapsedSubspace v p (Q k K₃) r₃) ≤
          Fintype.card (collapsedSubspace v p (Q k K_k) r'_k) :=
        Set.card_le_card hle1
      have hcard_ge : Fintype.card (collapsedSubspace v p (Q k K_k) r'_k) ≤
          Fintype.card (collapsedSubspace v p (Q k K₃) r₃) := by
        rw [hcard_k]
        exact Nat.find_min' hSne ⟨K₃, r₃, hV3, rfl⟩
      have heq_sub : collapsedSubspace v p (Q k K₃) r₃ = collapsedSubspace v p (Q k K_k) r'_k := by
        apply SetLike.ext'
        exact Set.eq_of_subset_of_card_le hle1 (by omega)
      rwa [← heq_sub]
    choose K_opt r_opt hV_opt hmin_opt using hex_min
    let V : ZMod p → Submodule (ZMod p) (Fin m → ZMod p) :=
      fun k => collapsedSubspace v p (Q k (K_opt k)) (r_opt k)
    refine ⟨z₁₀, V, hz₁₀, fun β => ?_⟩
    constructor
    · rintro ⟨x, z₁, hx, hwp1, hrow2⟩
      let Z : L := x - x₀
      have hx_eq : x = x₀ + Z := by dsimp only [Z]; ring
      by_cases hZ0 : Z = 0
      · have hxx₀ : x = x₀ := by rw [hx_eq, hZ0, add_zero]
        subst hxx₀
        have hdiff0 : wp p (z₁ - z₁₀) = 0 := by rw [wp_sub, hwp1, hz₁₀, sub_self]
        obtain ⟨k, hk⟩ := (wp_eq_zero_iff_exists_zcast p _).mp hdiff0
        have hz₁eq : z₁ = z₁₀ + (zcast p k : L) := by
          have := eq_add_of_sub_eq hk.symm; rw [this]; ring
        refine ⟨k, fun c _ => ?_⟩
        apply asEq_sum p Finset.univ
        intro i _
        rw [← hz₁eq]
        exact asEq_zcast_mul p (c i) (hrow2 i)
      · have hZ_pos : r < addVal v Z := hx.resolve_left hZ0
        let r' : ℝ := (r + addVal v Z) / 2
        have hr' : r < r' := by dsimp only [r']; linarith
        have hZ_gt' : HasValGt v Z r' := Or.inr (by dsimp only [r']; linarith)
        obtain ⟨K, hVK⟩ := hex_K_for_r' r' hr'
        obtain ⟨h_Z, hh_wp, hh_ge⟩ := exists_wp_root_of_pos_val v p hHensel (sub_pos.mpr hr')
          (hε₁_val r' hr' Z hZ_gt')
        have hh_gt : HasValGt v h_Z 0 := hasValGt_zero_of_hasValGe_pos v (sub_pos.mpr hr') hh_ge
        have hwp_base : wp p (z₁₀ + P₁.eval Z + h_Z) = f₁.eval x - α := by
          rw [wp_add, wp_add, hz₁₀, hh_wp]
          have hP₁_ev : wp p (P₁.eval Z) = g₁.eval Z - (asReduce p g₁).eval Z := by
            have h := congrArg (Polynomial.eval Z) hP₁_wp
            simpa [wp, Polynomial.eval_sub, Polynomial.eval_pow] using h
          rw [hP₁_ev]
          have hg₁_ev : g₁.eval Z = f₁.eval x := by rw [hx_eq]; exact shiftPoly_eval f₁ x₀ Z
          have hg₁_0 : g₁.eval 0 = f₁.eval x₀ := by simp [g₁, shiftPoly_eval]
          simp only [ε₁, Polynomial.eval_sub, Polynomial.eval_C, hg₁_ev, hg₁_0]; ring
        have hker : wp p (z₁ - (z₁₀ + P₁.eval Z + h_Z)) = 0 := by
          rw [wp_sub, hwp1, hwp_base, sub_self]
        obtain ⟨k, hk⟩ := (wp_eq_zero_iff_exists_zcast p _).mp hker
        have hz₁_eq : z₁ = z₁₀ + (zcast p k : L) + P₁.eval Z + h_Z := by
          have := eq_add_of_sub_eq hk.symm; rw [this]; ring
        refine ⟨k, fun c hc => ?_⟩
        have hc_W : c ∈ collapsedSubspace v p (Q k K) r' := hmin_opt k K r' hVK hc
        have hcol_ev := isCollapsedAt_eval_asEq v p hHensel hc_W hZ_gt'
        rw [linComb_eval, linComb_eval] at hcol_ev
        simp_rw [hQ_zero] at hcol_ev
        have hrow_Q : ASEq p (∑ i : Fin m, zcast p (c i) * (Q k K i).eval Z)
            (∑ i : Fin m, zcast p (c i) * β i) := by
          apply asEq_sum p Finset.univ
          intro i _
          apply asEq_zcast_mul p (c i)
          have happ := happrox k K r' hr' hVK.2 Z hZ_gt' h_Z hh_wp hh_gt i
          have hev2 : (g₂ i).eval Z = (f₂ i).eval x := by rw [hx_eq]; exact shiftPoly_eval (f₂ i) x₀ Z
          have hev3 : (g₃ i).eval Z = (f₃ i).eval x := by rw [hx_eq]; exact shiftPoly_eval (f₃ i) x₀ Z
          rw [← hz₁_eq, hev2, hev3] at happ
          exact asEq_trans p (asEq_symm p happ) (hrow2 i)
        exact asEq_trans p (asEq_symm p hcol_ev) hrow_Q
    · rintro ⟨k, haff⟩
      have hsh0 : (fun i : Fin m => shiftPoly (Q k (K_opt k) i) 0) = Q k (K_opt k) := by
        funext i; unfold shiftPoly; simp
      have hsol_Q : ∃ Z : L, HasValGt v (Z - 0) (r_opt k) ∧
          ∀ i : Fin m, ASEq p ((Q k (K_opt k) i).eval Z) (β i) := by
        rw [exact_coupled_AS_image v p hHensel hNontriv (Q k (K_opt k)) 0 (r_opt k) β, hsh0]
        intro c hc
        simpa [hQ_zero] using haff c hc
      obtain ⟨Z, hZ_gt, hZ_sol⟩ := hsol_Q
      rw [sub_zero] at hZ_gt
      have hVk := hV_opt k
      obtain ⟨h_Z, hh_wp, hh_ge⟩ := exists_wp_root_of_pos_val v p hHensel (sub_pos.mpr hVk.1)
        (hε₁_val (r_opt k) hVk.1 Z hZ_gt)
      have hh_gt : HasValGt v h_Z 0 := hasValGt_zero_of_hasValGe_pos v (sub_pos.mpr hVk.1) hh_ge
      let z₁ : L := z₁₀ + (zcast p k : L) + P₁.eval Z + h_Z
      refine ⟨x₀ + Z, z₁, by simpa using hasValGt_mono v hVk.1.le hZ_gt, ?_, fun i => ?_⟩
      · dsimp only [z₁]
        rw [wp_add, wp_add, wp_add, hz₁₀, (wp_eq_zero_iff_exists_zcast p _).mpr ⟨k, rfl⟩,
          add_zero, hh_wp]
        have hP₁_ev : wp p (P₁.eval Z) = g₁.eval Z - (asReduce p g₁).eval Z := by
          have h := congrArg (Polynomial.eval Z) hP₁_wp
          simpa [wp, Polynomial.eval_sub, Polynomial.eval_pow] using h
        rw [hP₁_ev]
        have hg₁_ev : g₁.eval Z = f₁.eval (x₀ + Z) := shiftPoly_eval f₁ x₀ Z
        have hg₁_0 : g₁.eval 0 = f₁.eval x₀ := by simp [g₁, shiftPoly_eval]
        simp only [ε₁, Polynomial.eval_sub, Polynomial.eval_C, hg₁_ev, hg₁_0]; ring
      · have happ := happrox k (K_opt k) (r_opt k) hVk.1 hVk.2 Z hZ_gt h_Z hh_wp hh_gt i
        have hev2 : (g₂ i).eval Z = (f₂ i).eval (x₀ + Z) := shiftPoly_eval (f₂ i) x₀ Z
        have hev3 : (g₃ i).eval Z = (f₃ i).eval (x₀ + Z) := shiftPoly_eval (f₃ i) x₀ Z
        rw [← hev2, ← hev3]
        exact asEq_trans p happ (hZ_sol i)
  · left
    intro β
    rintro ⟨x, z₁, hx, hwp1, _⟩
    apply hα
    have hcon := isCollapsedAt_eval_asEq v p hHensel hcol1 hx
    simp only [shiftPoly_eval, add_zero] at hcon
    have hx_eq : x₀ + (x - x₀) = x := by ring
    rw [hx_eq] at hcon
    have h1 : InWP p (f₁.eval x - α) := ⟨z₁, hwp1⟩
    have hrew : f₁.eval x₀ - α = (f₁.eval x - α) - (f₁.eval x - f₁.eval x₀) := by ring
    rw [hrew]
    exact inWP_sub p h1 hcon

/-- **THEOREM 3B (Regime 3B Flagship Counterexample — Fixed-$\alpha$ Open-Ball $m = 2$
Coupled Non-Affine Union of $p$ Lines, ALL Primes $p \ge 2$):**
Over ANY perfect rank-1 char-$p$ valued field $(L, v)$ with $\mathfrak{m}_L \subseteq \wp(L)$
and $\pi \neq 0$ with $v(\pi) < 1$ (set $r := v(\pi) / 2 > 0$):
consider the fixed-$\alpha = 0$ coupled $m = 2$ Heisenberg system on the open ball $B^\circ(0, r)$:
$$z_1^p - z_1 = x^2, \qquad z_{2,1}^p - z_{2,1} = z_1 (\pi^{-1} x) - \beta_1, \qquad
  z_{2,2}^p - z_{2,2} = \pi^{-1} x - \beta_2.$$
1. **Exact Image:** `Solvable β₁ β₂ ↔ ∃ k : ZMod p, ASEq p β₁ (zcast p k * β₂)` (the exact union
   of $p$ distinct $\mathbb{F}_p$-lines in $(L / \wp(L))^2$!).
2. **Strict Non-Affineness:** Whenever $\gamma_1, \gamma_2 \in L$ are $\mathbb{F}_p$-linearly
   independent modulo $\wp(L)$, `(0, 0)`, `(0, γ₁)`, and `(γ₂, γ₂)` are all solvable, whereas
   `(0, γ₁) + (γ₂, γ₂) - (0, 0) = (γ₂, γ₁ + γ₂)` is **NOT** solvable! -/
theorem fixed_alpha_open_ball_coupled_non_affine [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    {π : L} (hπ_ne : π ≠ 0) (hπ_lt1 : v π < 1) :
    let r : ℝ := addVal v π / 2
    let Solvable : L → L → Prop := fun β₁ β₂ =>
      ∃ x z₁ : L, HasValGt v x r ∧ wp p z₁ = x ^ 2 ∧
        ASEq p (z₁ * (π⁻¹ * x)) β₁ ∧ ASEq p (π⁻¹ * x) β₂
    (∀ β₁ β₂ : L, Solvable β₁ β₂ ↔ ∃ k : ZMod p, ASEq p β₁ ((zcast p k : L) * β₂)) ∧
    (∀ γ₁ γ₂ : L,
      (∀ a b : ZMod p, InWP p ((zcast p a : L) * γ₁ + (zcast p b : L) * γ₂) → a = 0 ∧ b = 0) →
      Solvable 0 0 ∧ Solvable 0 γ₁ ∧ Solvable γ₂ γ₂ ∧ ¬ Solvable γ₂ (γ₁ + γ₂)) := by
  have hNontriv : ∃ π' : L, π' ≠ 0 ∧ v π' < 1 := ⟨π, hπ_ne, hπ_lt1⟩
  have hπ_pos : 0 < addVal v π := ((val_lt_one_iff_hasValGt_zero v π).mp hπ_lt1).resolve_left hπ_ne
  intro r Solvable
  have hx2_ge : ∀ x : L, HasValGt v x r → HasValGe v (x ^ 2) (addVal v π) := by
    intro x hx
    have hpow := hasValGt_pow v hx (by norm_num : 1 ≤ 2)
    have hmul : (2 : ℝ) * r = addVal v π := by dsimp only [r]; ring
    push_cast at hpow
    rw [hmul] at hpow
    exact hasValGt_imp_hasValGe v hpow
  have hchar : ∀ β₁ β₂ : L, Solvable β₁ β₂ ↔ ∃ k : ZMod p, ASEq p β₁ ((zcast p k : L) * β₂) := by
    intro β₁ β₂
    constructor
    · rintro ⟨x, z₁, hx_gt, hwp1, hrow1, hrow2⟩
      obtain ⟨h_x, hhx_wp, hhx_ge⟩ := exists_wp_root_of_pos_val v p hHensel hπ_pos (hx2_ge x hx_gt)
      have hker : wp p (z₁ - h_x) = 0 := by rw [wp_sub, hwp1, hhx_wp, sub_self]
      obtain ⟨k, hk⟩ := (wp_eq_zero_iff_exists_zcast p _).mp hker
      have hz₁_eq : z₁ = (zcast p k : L) + h_x := eq_add_of_sub_eq hk.symm
      have hrem_gt : HasValGt v (h_x * (π⁻¹ * x)) 0 := by
        have hπinv : HasValGe v π⁻¹ (-addVal v π) :=
          Or.inr (le_of_eq (CoupledAS.addVal_inv v hπ_ne).symm)
        have h1 := hasValGt_mul_of_ge_gt v hπinv hx_gt
        have h2 := hasValGt_mul_of_ge_gt v hhx_ge h1
        exact hasValGt_mono v (by dsimp only [r]; linarith) h2
      have hrem_wp : InWP p (h_x * (π⁻¹ * x)) :=
        hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr hrem_gt)
      have hrow1_k : ASEq p (z₁ * (π⁻¹ * x)) ((zcast p k : L) * (π⁻¹ * x)) := by
        rw [ASEq, hz₁_eq]
        have hrew : ((zcast p k : L) + h_x) * (π⁻¹ * x) - (zcast p k : L) * (π⁻¹ * x) =
            h_x * (π⁻¹ * x) := by ring
        rwa [hrew]
      refine ⟨k, asEq_trans p (asEq_symm p hrow1) (asEq_trans p hrow1_k (asEq_zcast_mul p k hrow2))⟩
    · rintro ⟨k, hk⟩
      let a_lin : Fin 1 → L := fun _ => π⁻¹
      have hind : ∀ c : Fin 1 → ZMod p, c ≠ 0 →
          ¬ HasValGe v (∑ i : Fin 1, zcast p (c i) * a_lin i) (-r) := by
        intro c hc hge
        have hc0 : c 0 ≠ 0 := by intro hz; apply hc; funext i; fin_cases i; exact hz
        rw [Fin.sum_univ_one] at hge
        dsimp only [a_lin] at hge
        have hcL : (zcast p (c 0) : L) ≠ 0 := fun hz =>
          hc0 ((ZMod.castHom (dvd_refl p) L).injective (by simpa [zcast] using hz))
        have hprod_ne : (zcast p (c 0) : L) * π⁻¹ ≠ 0 := mul_ne_zero hcL (inv_ne_zero hπ_ne)
        have hval := hge.resolve_left hprod_ne
        rw [addVal_mul v hcL (inv_ne_zero hπ_ne), addVal_zcast v p hc0, zero_add,
          CoupledAS.addVal_inv v hπ_ne] at hval
        dsimp only [r] at hval; linarith
      obtain ⟨x, hx_gt, hx_sol⟩ :=
        linear_open_ball_surjective v p hNontriv a_lin r hind (fun _ : Fin 1 => β₂)
      have hrow2 : ASEq p (π⁻¹ * x) β₂ := hx_sol 0
      obtain ⟨h_x, hhx_wp, hhx_ge⟩ := exists_wp_root_of_pos_val v p hHensel hπ_pos (hx2_ge x hx_gt)
      refine ⟨x, (zcast p k : L) + h_x, hx_gt, ?_, ?_, hrow2⟩
      · rw [wp_add, (wp_eq_zero_iff_exists_zcast p _).mpr ⟨k, rfl⟩, zero_add, hhx_wp]
      · have hrem_gt : HasValGt v (h_x * (π⁻¹ * x)) 0 := by
          have hπinv : HasValGe v π⁻¹ (-addVal v π) :=
            Or.inr (le_of_eq (CoupledAS.addVal_inv v hπ_ne).symm)
          have h1 := hasValGt_mul_of_ge_gt v hπinv hx_gt
          have h2 := hasValGt_mul_of_ge_gt v hhx_ge h1
          exact hasValGt_mono v (by dsimp only [r]; linarith) h2
        have hrem_wp : InWP p (h_x * (π⁻¹ * x)) :=
          hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr hrem_gt)
        have h1 : ASEq p (((zcast p k : L) + h_x) * (π⁻¹ * x)) ((zcast p k : L) * (π⁻¹ * x)) := by
          rw [ASEq]
          have hrew : ((zcast p k : L) + h_x) * (π⁻¹ * x) - (zcast p k : L) * (π⁻¹ * x) =
              h_x * (π⁻¹ * x) := by ring
          rwa [hrew]
        exact asEq_trans p h1 (asEq_trans p (asEq_zcast_mul p k hrow2) (asEq_symm p hk))
  refine ⟨hchar, fun γ₁ γ₂ hind => ?_⟩
  refine ⟨(hchar 0 0).mpr ⟨0, by simp [asEq_refl]⟩,
          (hchar 0 γ₁).mpr ⟨0, by simp [asEq_refl]⟩,
          (hchar γ₂ γ₂).mpr ⟨1, by simp [asEq_refl]⟩, ?_⟩
  intro hsol
  obtain ⟨k, hk⟩ := (hchar γ₂ (γ₁ + γ₂)).mp hsol
  rw [ASEq] at hk
  have hrew : γ₂ - (zcast p k : L) * (γ₁ + γ₂) =
      (zcast p (-k) : L) * γ₁ + (zcast p (1 - k) : L) * γ₂ := by
    rw [zcast_neg, zcast_sub, zcast_one]; ring
  rw [hrew] at hk
  obtain ⟨hnegk, h1mk⟩ := hind (-k) (1 - k) hk
  have hk0 : k = 0 := neg_eq_zero.mp hnegk
  rw [hk0, sub_zero] at h1mk
  exact one_ne_zero h1mk

/-- Helper: residue field $\mathbb{F}_p$ implies $1 \notin \wp(L)$. -/
theorem not_inWP_one_of_resFp
    (hResFp : ∀ u : L, HasValGe v u 0 → ∃ c : ZMod p, HasValGt v (u - (zcast p c : L)) 0) :
    ¬ InWP p (1 : L) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  rintro ⟨w, hw⟩
  have hw_ge0 : HasValGe v w 0 :=
    hasValGe_of_wp_hasValGe_neg v p le_rfl (by rw [hw, neg_zero]; exact Or.inr (le_of_eq (addVal_one v).symm))
  obtain ⟨c, hc⟩ := hResFp w hw_ge0
  have hwp_sub : wp p (w - (zcast p c : L)) = 1 := by
    rw [wp_sub, hw, (wp_eq_zero_iff_exists_zcast p _).mpr ⟨c, rfl⟩, sub_zero]
  have hgt : HasValGt v (wp p (w - (zcast p c : L))) 0 := by
    unfold wp
    exact hasValGt_sub v (by simpa using hasValGt_pow v hc (Fact.out : p.Prime).pos) hc
  rw [hwp_sub] at hgt
  have hval := hgt.resolve_left one_ne_zero
  rw [addVal_one] at hval
  linarith

/-- **THEOREM 3C (Regime 2 Flagship Counterexample — Exact Critical Boundary $r = \rho(X^2) = 0$:
Open Ball $B^\circ(0, 0)$ Empty vs. Closed Ball $\bar{B}(0, 0)$ Non-Affine Union of $2$ Lines,
ALL Odd Primes $p \ge 3$):**
Over ANY rank-1 char-$p$ valued field $(L, v)$ with odd prime $p \ge 3$, $\mathfrak{m}_L \subseteq \wp(L)$,
and residue field $\mathbb{F}_p$ (`hResFp`), consider at the exact critical boundary $r = 0$ with
fixed $\alpha = 1$:
$$z_1^p - z_1 = x^2 - 1, \qquad z_{2,1}^p - z_{2,1} = z_1 - \beta_1, \qquad
  z_{2,2}^p - z_{2,2} = z_1 x - \beta_2.$$
1. **Open Ball $B^\circ(0, 0)$:** Completely **EMPTY** (`∀ β₁ β₂, ¬ OpenSolvable β₁ β₂`).
2. **Closed Ball $\bar{B}(0, 0)$ Exact Image:**
   `ClosedSolvable β₁ β₂ ↔ ∃ k : ZMod p, ASEq p β₁ (zcast p k) ∧ (ASEq p β₂ (zcast p k) ∨ ASEq p β₂ (zcast p (-k)))`
   (an exact union of $2$ lines of size $2p - 1$ in $(L / \wp(L))^2$!).
3. **Strict Non-Affineness on $\bar{B}(0, 0)$:** `(0, 0)`, `(1, 1)`, and `(1, -1)` are all solvable
   on $\bar{B}(0, 0)$, whereas `(1, 1) + (1, -1) - (0, 0) = (2, 0)` is **NOT** solvable on $\bar{B}(0, 0)$! -/
theorem closed_ball_critical_boundary_non_affine
    (hp_odd : 2 < p)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hResFp : ∀ u : L, HasValGe v u 0 → ∃ c : ZMod p, HasValGt v (u - (zcast p c : L)) 0) :
    let OpenSolvable : L → L → Prop := fun β₁ β₂ =>
      ∃ x z₁ : L, HasValGt v x 0 ∧ wp p z₁ = x ^ 2 - 1 ∧
        ASEq p z₁ β₁ ∧ ASEq p (z₁ * x) β₂
    let ClosedSolvable : L → L → Prop := fun β₁ β₂ =>
      ∃ x z₁ : L, HasValGe v x 0 ∧ wp p z₁ = x ^ 2 - 1 ∧
        ASEq p z₁ β₁ ∧ ASEq p (z₁ * x) β₂
    (∀ β₁ β₂ : L, ¬ OpenSolvable β₁ β₂) ∧
    (∀ β₁ β₂ : L, ClosedSolvable β₁ β₂ ↔
      ∃ k : ZMod p, ASEq p β₁ (zcast p k : L) ∧
        (ASEq p β₂ (zcast p k : L) ∨ ASEq p β₂ (zcast p (-k) : L))) ∧
    (ClosedSolvable 0 0 ∧ ClosedSolvable 1 1 ∧ ClosedSolvable 1 (-1) ∧ ¬ ClosedSolvable 2 0) := by
  have h1_notwp : ¬ InWP p (1 : L) := not_inWP_one_of_resFp v p hResFp
  have hzcast_inWP : ∀ u : ZMod p, InWP p (zcast p u : L) ↔ u = 0 := by
    intro u
    constructor
    · intro hwp
      by_contra hu
      apply h1_notwp
      have hmul := inWP_zcast_mul p u⁻¹ hwp
      rw [← zcast_mul, inv_mul_cancel₀ hu, zcast_one] at hmul
      exact hmul
    · rintro rfl; rw [zcast_zero]; exact inWP_zero p
  intro OpenSolvable ClosedSolvable
  have hopen : ∀ β₁ β₂ : L, ¬ OpenSolvable β₁ β₂ := by
    intro β₁ β₂
    rintro ⟨x, z₁, hx_gt, hwp1, _, _⟩
    have hx2_gt : HasValGt v (x ^ 2) 0 := by
      simpa using hasValGt_pow v hx_gt (by norm_num : 1 ≤ 2)
    have hx2_wp : InWP p (x ^ 2) := hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr hx2_gt)
    apply h1_notwp
    have hrew : (1 : L) = x ^ 2 - (x ^ 2 - 1) := by ring
    rw [hrew]
    exact inWP_sub p hx2_wp ⟨z₁, hwp1⟩
  have hclosed : ∀ β₁ β₂ : L, ClosedSolvable β₁ β₂ ↔
      ∃ k : ZMod p, ASEq p β₁ (zcast p k : L) ∧
        (ASEq p β₂ (zcast p k : L) ∨ ASEq p β₂ (zcast p (-k) : L)) := by
    intro β₁ β₂
    constructor
    · rintro ⟨x, z₁, hx_ge, hwp1, hrow1, hrow2⟩
      obtain ⟨c, hc_gt⟩ := hResFp x hx_ge
      set ε : L := x - (zcast p c : L)
      have hx_eq : x = (zcast p c : L) + ε := by dsimp only [ε]; ring
      have herr_gt : HasValGt v (2 * (zcast p c : L) * ε + ε ^ 2) 0 := by
        have h1 : HasValGt v (2 * (zcast p c : L) * ε) 0 := by
          have hc2 : HasValGe v ((2 : L) * (zcast p c : L)) 0 := by
            have hm := CoupledAS.hasValGe_mul v (hasValGe_natCast v p 2) (hasValGe_zcast v p c)
            simpa using hm
          simpa using hasValGt_mul_of_ge_gt v hc2 hc_gt
        have h2 : HasValGt v (ε ^ 2) 0 := by
          simpa using hasValGt_pow v hc_gt (by norm_num : 1 ≤ 2)
        exact hasValGt_add v h1 h2
      have hx2_sub : x ^ 2 - 1 = (zcast p (c ^ 2 - 1) : L) + (2 * (zcast p c : L) * ε + ε ^ 2) := by
        rw [hx_eq, zcast_sub, zcast_one, show c ^ 2 = c * c from sq c, zcast_mul]; ring
      have hc2_inWP : InWP p (zcast p (c ^ 2 - 1) : L) := by
        have h1 : InWP p (x ^ 2 - 1) := ⟨z₁, hwp1⟩
        have h2 : InWP p (2 * (zcast p c : L) * ε + ε ^ 2) :=
          hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr herr_gt)
        have hrew : (zcast p (c ^ 2 - 1) : L) = (x ^ 2 - 1) - (2 * (zcast p c : L) * ε + ε ^ 2) := by
          linear_combination -hx2_sub
        rw [hrew]; exact inWP_sub p h1 h2
      have hc2_eq : c ^ 2 - 1 = 0 := (hzcast_inWP (c ^ 2 - 1)).mp hc2_inWP
      have hc_pm : c = 1 ∨ c = -1 := by
        have hfac : (c - 1) * (c + 1) = 0 := by linear_combination hc2_eq
        rcases mul_eq_zero.mp hfac with h | h
        · left; exact sub_eq_zero.mp h
        · right; exact eq_neg_of_add_eq_zero_left h
      have hx2m1_gt : HasValGt v (x ^ 2 - 1) 0 := by
        rw [hx2_sub, hc2_eq, zcast_zero, zero_add]; exact herr_gt
      -- Find `h` with `wp p h = x^2 - 1` and `HasValGt v h 0`!
      obtain ⟨h, hh_wp, hh_gt⟩ : ∃ h : L, wp p h = x ^ 2 - 1 ∧ HasValGt v h 0 := by
        by_cases hz : x ^ 2 - 1 = 0
        · exact ⟨0, by rw [wp_zero, hz], Or.inl rfl⟩
        · have hpos : 0 < addVal v (x ^ 2 - 1) := hx2m1_gt.resolve_left hz
          obtain ⟨h, hh_wp, hh_ge⟩ := exists_wp_root_of_pos_val v p hHensel hpos (Or.inr le_rfl)
          exact ⟨h, hh_wp, hasValGt_zero_of_hasValGe_pos v hpos hh_ge⟩
      have hker : wp p (z₁ - h) = 0 := by rw [wp_sub, hwp1, hh_wp, sub_self]
      obtain ⟨k, hk⟩ := (wp_eq_zero_iff_exists_zcast p _).mp hker
      have hz₁_eq : z₁ = (zcast p k : L) + h := eq_add_of_sub_eq hk.symm
      have hβ1 : ASEq p β₁ (zcast p k : L) := by
        have h1 : ASEq p z₁ (zcast p k : L) := by
          rw [ASEq, hz₁_eq, add_sub_cancel_left]
          exact hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr hh_gt)
        exact asEq_trans p (asEq_symm p hrow1) h1
      have hrem2_gt : HasValGt v (z₁ * x - (zcast p (k * c) : L)) 0 := by
        have hrew : z₁ * x - (zcast p (k * c) : L) =
            (zcast p k : L) * ε + h * (zcast p c : L) + h * ε := by
          rw [hz₁_eq, hx_eq, zcast_mul]; ring
        rw [hrew]
        have t1 : HasValGt v ((zcast p k : L) * ε) 0 := by
          simpa using hasValGt_mul_of_ge_gt v (hasValGe_zcast v p k) hc_gt
        have t2 : HasValGt v (h * (zcast p c : L)) 0 := by
          simpa using hasValGt_mul_of_gt_ge v hh_gt (hasValGe_zcast v p c)
        have t3 : HasValGt v (h * ε) 0 := by
          simpa using hasValGt_mul_of_ge_gt v (hasValGt_imp_hasValGe v hh_gt) hc_gt
        exact hasValGt_add v (hasValGt_add v t1 t2) t3
      have hβ2 : ASEq p β₂ (zcast p (k * c) : L) := by
        have h1 : ASEq p (z₁ * x) (zcast p (k * c) : L) := by
          rw [ASEq]
          exact hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr hrem2_gt)
        exact asEq_trans p (asEq_symm p hrow2) h1
      refine ⟨k, hβ1, ?_⟩
      rcases hc_pm with rfl | rfl
      · left; simpa using hβ2
      · right; simpa using hβ2
    · rintro ⟨k, hβ1, hβ2⟩
      rcases hβ2 with hβ2p | hβ2m
      · refine ⟨1, zcast p k, Or.inr (le_of_eq (addVal_one v).symm), ?_, asEq_symm p hβ1, ?_⟩
        · rw [(wp_eq_zero_iff_exists_zcast p _).mpr ⟨k, rfl⟩, one_pow, sub_self]
        · simpa using asEq_symm p hβ2p
      · refine ⟨-1, zcast p k, CoupledAS.hasValGe_neg v (Or.inr (le_of_eq (addVal_one v).symm)), ?_,
          asEq_symm p hβ1, ?_⟩
        · rw [(wp_eq_zero_iff_exists_zcast p _).mpr ⟨k, rfl⟩]; ring
        · have hrew : (zcast p k : L) * (-1 : L) = (zcast p (-k) : L) := by
            rw [zcast_neg]; ring
          rw [hrew]; exact asEq_symm p hβ2m
  refine ⟨hopen, hclosed, ?_, ?_, ?_, ?_⟩
  · exact (hclosed 0 0).mpr ⟨0, by simp [asEq_refl], Or.inl (by simp [asEq_refl])⟩
  · exact (hclosed 1 1).mpr ⟨1, by simp [asEq_refl], Or.inl (by simp [asEq_refl])⟩
  · exact (hclosed 1 (-1)).mpr ⟨1, by simp [asEq_refl], Or.inr (by simp [asEq_refl])⟩
  · intro hsol
    obtain ⟨k, hβ1, hβ2⟩ := (hclosed 2 0).mp hsol
    have h2eq : (2 : L) = (zcast p (2 : ZMod p) : L) := by
      rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) from rfl, zcast_natCast]; norm_num
    have hk2 : k = 2 := by
      rw [h2eq, ASEq, ← zcast_sub] at hβ1
      have h0 := (hzcast_inWP (2 - k)).mp hβ1
      exact (sub_eq_zero.mp h0).symm
    have h2_eq_0 : (2 : ZMod p) = 0 := by
      rcases hβ2 with h | h
      · rw [hk2, ASEq, zero_sub, ← zcast_neg] at h
        exact neg_eq_zero.mp ((hzcast_inWP (-2)).mp h)
      · rw [hk2, ASEq, zero_sub, ← zcast_neg, neg_neg] at h
        exact (hzcast_inWP 2).mp h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2_eq_0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega

end CollapsedMultiRowUnionAndBoundary

end MVLean.Research.LaurentDecidability.NonlinearHeisenbergL
