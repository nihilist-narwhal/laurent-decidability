import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.LaurentSeries
import MVLean.Research.LaurentDecidability.NonlinearHeisenbergL
import MVLean.Research.LaurentDecidability.PerfectWittAllLength

/-!
# Wave 6 (Pod 2 — `Pos-Heis-L-II`): Leibniz Normal Form, Simultaneous Curves, & Multivariable $W_n$ Polydisks Over Perfect Rank-1 $(L, v)$

This module resolves all three Frontier B targets over perfect rank-1 characteristic-$p$ valued fields
$(L, v)$ (such as $\mathbb{F}_q((t))^{\mathrm{perf}}$ and $\widehat{\mathbb{F}_q((t))^{\mathrm{perf}}}$):

1. **Target 2A — Complete Leibniz Normal Form & Sharp Classification for General $(f_1, f_2, f_3)$:**
   - Exact $m$-row Leibniz equivalence (`heisenberg_leibniz_equiv`) and exact quadratic $Z_1$-shift
     (`heisenberg_quadratic_z1_equiv`, nontrivial for odd $p \ge 3$).
   - **New Discovery (`heisenberg_odd_prime_quadratic_resonance_collapse`):** For every odd prime
     $p \ge 3$, every uncollapsed $f_1$, every $\alpha \in L$, and every $c \in \mathbb{F}_p^\times$,
     the strictly uncollapsed supercritical system $f_2 = 2 c (f_1 - \alpha)$, $f_3 = c (f_1 - \alpha)^2$
     collapses Row 2 identically to the singleton $\{[0]\}$ via $z_1 f_2(x) + f_3(x) = \wp(c z_1^2)$.
   - **Collapsed-$f_2$ Branch (`heisenberg_collapsed_f2_coupled_exact_affine` & `heisenberg_wave5_caveat_singleton`):**
     For arbitrary $f_1$ (collapsed or uncollapsed) and $m$ coupled rows whose $f_{2,i}$ are $W_1$-collapsed
     on $B^\circ(x_0, r)$ with $f_{2,i}(x_0) \in \wp(L)$, Leibniz peeling + shrinking-ball stabilization
     unconditionally eliminates $z_1$ into an explicit $(m + 1)$-row abelian $W_1$ system, yielding an
     exact affine $\mathbb{F}_p$-subspace image (explicitly capturing the Wave-5 caveat).
   - **Uncollapsed-$f_2$ & Constant-$c \notin \wp(L)$ Branches with Arbitrary $f_3$ (`heisenberg_uncollapsed_f2_not_fp_f1_arbitrary_f3_surjective`,
     `heisenberg_const_f2_not_inWP_arbitrary_f3_surjective`, `heisenberg_char2_f2_eq_f1_arbitrary_f3_surjective`,
     `heisenberg_general_complete_dichotomy`):** Complete zero-gap dichotomy for ALL primes $p \ge 2$,
     ALL uncollapsed $f_1$, ALL $(f_2, f_3) \in L[X]^2$, and ALL $\alpha \in L$!

2. **Target 2B — Two Simultaneous Uncollapsed Nonlinear Artin–Schreier Curves:**
   - Iterated Bézout + Chord-Newton joint surjectivity onto $(L / \wp(L))^2$ for two simultaneous
     uncollapsed nonlinear Artin–Schreier curves on $B^\circ(x_0, r)$:
     - Constant multipliers (`two_simultaneous_nonlinear_curves_const_h_surjective`) and all distinct
       degrees $d_1 \neq d_2$ with $p \nmid d_1, d_2$ and arbitrary non-power leading coefficients
       (`two_simultaneous_distinct_deg_curves_surjective`) for ALL arbitrarily deep
       $(\alpha_1, \alpha_2, \beta_1, \beta_2) \in L^4$.
     - General nonconstant multipliers $h_1, h_2 \in L[X]$ (`two_simultaneous_nonlinear_curves_general_h_surjective`),
       combining Step-1 exact-shell Chord-Newton with Step-2 Target-2A complete dichotomy (`heisenberg_general_complete_dichotomy`).

3. **Target 2C — Exact Multivariable All-Length $W_1$ & $W_n$ ($n \ge 1$) Polydisk Theorem & Imperfect Contrast:**
   - **Decisive Positive Resolution:** Over any perfect rank-1 $(L, v)$ with $\mathfrak{m}_L \subseteq \wp(L)$,
     multivariable $W_1$ AND all-length $W_n$ ($n \ge 1$) on arbitrary open polydisks
     $B^\circ(\mathbf{x}_0, \mathbf{r}) \subset L^k$ (pure negative, mixed $r_1 > 0 > r_2$, boundary,
     or positive radii) NEVER birth non-affine or IP images: the exact joint image is ALWAYS the
     $\mathbb{Z}/p^n\mathbb{Z}$-submodule coset cut out by `mvWnCollapsedSubmodule`, proved by
     exact monomial-curve pullback (`exists_monomial_curve_weights_injective`) + subring functoriality!
   - **Sharp Imperfect Contrast (`imperfect_F2_polydisk_bilinear_non_affine`):** Over imperfect
     $\mathbb{F}_2((t))$, $(t^{-2} X, t^{-2} Y, t^{-3} X Y)$ on $\mathfrak{m}_K \times \mathfrak{m}_K$
     cuts out the strictly non-affine bilinear hyperquadric $\psi_{-1}(\gamma) = \psi_{-1}(\alpha)\psi_{-1}(\beta)$,
     whereas over perfect $L$ the exact same system surjects onto all of $(L / \wp(L))^3$.
-/

noncomputable section

namespace MVLean.Research.LaurentDecidability.PosHeisLII

open MVLean.Research.LaurentDecidability.CoupledAS
open MVLean.Research.LaurentDecidability.BoundedASOverR1
open MVLean.Research.LaurentDecidability.HeisenbergPerfectR1
open MVLean.Research.LaurentDecidability.NonlinearHeisenbergL
open MVLean.Research.LaurentDecidability.PerfectWittAllLength
open Polynomial Finset

/-! ## Section 1 (Target 2A): Complete Leibniz Normal Form & General $(f_1, f_2, f_3)$ Classification -/

section LeibnizNormalFormAlgebra

variable {R : Type*} [CommRing R]
variable (p : ℕ) [Fact p.Prime] [CharP R p]

omit [Fact p.Prime] [CharP R p] in
/-- **Exact Quadratic $Z_1$-Shift Identity (All Primes $p$):**
Over any commutative ring of characteristic $p$,
$$\wp(z^2) = 2 z \wp(z) + \wp(z)^2.$$
For $p = 2$, $2 = 0$ so this reduces to $\wp(z^2) = \wp(z)^2$; for every odd prime $p \ge 3$,
$2$ is invertible in $\mathbb{F}_p$, creating a unique quadratic $Z_1$-resonance direction! -/
theorem heisenberg_quadratic_z1_identity (z : R) :
    wp p (z ^ 2) = 2 * z * wp p z + (wp p z) ^ 2 := by
  unfold wp
  have h1 : (z ^ 2) ^ p = (z ^ p) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [h1]
  ring

/-- **Exact $m$-Row Leibniz Equivalence (Ring-Level):**
Whenever $\wp(z_1) = f_1(x) - \alpha$, substituting $z_{2,i}' = z_{2,i} - \gamma_i(x) z_1$
for any $\gamma : \mathrm{Fin}\,m \to R[X]$ transforms
$(f_{2,i}, f_{3,i})$ equivalently into $(f_{2,i} - \wp(\gamma_i),\, f_{3,i} - \gamma_i^p (f_1 - C(\alpha)))$. -/
theorem heisenberg_leibniz_equiv_pointwise
    {f₁ : Polynomial R} {m : ℕ} (f₂ f₃ γ : Fin m → Polynomial R)
    (α : R) (β : Fin m → R) (x z₁ : R) (hwp1 : wp p z₁ = f₁.eval x - α) :
    (∀ i : Fin m, ASEq p (z₁ * (f₂ i).eval x + (f₃ i).eval x) (β i)) ↔
    (∀ i : Fin m, ASEq p
      (z₁ * (f₂ i - wp p (γ i)).eval x +
        (f₃ i - (γ i) ^ p * (f₁ - Polynomial.C α)).eval x) (β i)) := by
  have heq_row : ∀ i : Fin m,
      ASEq p (z₁ * (f₂ i).eval x + (f₃ i).eval x)
        (z₁ * (f₂ i - wp p (γ i)).eval x +
          (f₃ i - (γ i) ^ p * (f₁ - Polynomial.C α)).eval x) := by
    intro i
    refine ⟨(γ i).eval x * z₁, ?_⟩
    rw [heisenberg_leibniz_identity p ((γ i).eval x) z₁, hwp1]
    have hwp_ev : (wp p (γ i)).eval x = wp p ((γ i).eval x) := by
      simp [wp, Polynomial.eval_sub, Polynomial.eval_pow]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, hwp_ev]
    ring
  constructor
  · intro h i
    exact asEq_trans p (asEq_symm p (heq_row i)) (h i)
  · intro h i
    exact asEq_trans p (heq_row i) (h i)

/-- **Exact $m$-Row Leibniz Equivalence on Open Balls $B^\circ(x_0, r)$:** -/
theorem heisenberg_leibniz_equiv {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℝ))) [CharP L p]
    {f₁ : Polynomial L} {m : ℕ} (f₂ f₃ γ : Fin m → Polynomial L)
    (x₀ : L) (r : ℝ) (α : L) (β : Fin m → L) :
    (∃ x z₁ : L, HasValGt v (x - x₀) r ∧ wp p z₁ = f₁.eval x - α ∧
      ∀ i : Fin m, ASEq p (z₁ * (f₂ i).eval x + (f₃ i).eval x) (β i)) ↔
    (∃ x z₁ : L, HasValGt v (x - x₀) r ∧ wp p z₁ = f₁.eval x - α ∧
      ∀ i : Fin m, ASEq p
        (z₁ * (f₂ i - wp p (γ i)).eval x +
          (f₃ i - (γ i) ^ p * (f₁ - Polynomial.C α)).eval x) (β i)) := by
  constructor
  · rintro ⟨x, z₁, hx, hwp1, hrow⟩
    exact ⟨x, z₁, hx, hwp1, (heisenberg_leibniz_equiv_pointwise p f₂ f₃ γ α β x z₁ hwp1).mp hrow⟩
  · rintro ⟨x, z₁, hx, hwp1, hrow⟩
    exact ⟨x, z₁, hx, hwp1, (heisenberg_leibniz_equiv_pointwise p f₂ f₃ γ α β x z₁ hwp1).mpr hrow⟩

/-- **Exact Quadratic $Z_1$-Shift Equivalence on Open Balls $B^\circ(x_0, r)$:**
For any $c \in \mathrm{ZMod}\,p$, substituting $z_2' = z_2 - c z_1^2$ replaces
$(f_2, f_3)$ equivalently by $(f_2 - 2 c (f_1 - C(\alpha)),\, f_3 - c (f_1 - C(\alpha))^2)$. -/
theorem heisenberg_quadratic_z1_equiv {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℝ))) [CharP L p]
    (f₁ f₂ f₃ : Polynomial L) (c : ZMod p)
    (x₀ : L) (r : ℝ) (α β : L) :
    (∃ x z₁ : L, HasValGt v (x - x₀) r ∧ wp p z₁ = f₁.eval x - α ∧
      ASEq p (z₁ * f₂.eval x + f₃.eval x) β) ↔
    (∃ x z₁ : L, HasValGt v (x - x₀) r ∧ wp p z₁ = f₁.eval x - α ∧
      ASEq p
        (z₁ * (f₂ - Polynomial.C (zcast p (2 * c) : L) * (f₁ - Polynomial.C α)).eval x +
          (f₃ - Polynomial.C (zcast p c : L) * (f₁ - Polynomial.C α) ^ 2).eval x) β) := by
  have heq_row : ∀ x z₁ : L, wp p z₁ = f₁.eval x - α →
      ASEq p (z₁ * f₂.eval x + f₃.eval x)
        (z₁ * (f₂ - Polynomial.C (zcast p (2 * c) : L) * (f₁ - Polynomial.C α)).eval x +
          (f₃ - Polynomial.C (zcast p c : L) * (f₁ - Polynomial.C α) ^ 2).eval x) := by
    intro x z₁ hwp1
    refine ⟨(zcast p c : L) * z₁ ^ 2, ?_⟩
    rw [wp_zcast_mul p c (z₁ ^ 2), heisenberg_quadratic_z1_identity p z₁, hwp1]
    have h2c : (zcast p (2 * c) : L) = 2 * (zcast p c : L) := by
      rw [zcast_mul, show (2 : ZMod p) = ((2 : ℕ) : ZMod p) from rfl, zcast_natCast]; norm_num
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, h2c]
    ring
  constructor
  · rintro ⟨x, z₁, hx, hwp1, hrow⟩
    exact ⟨x, z₁, hx, hwp1, asEq_trans p (asEq_symm p (heq_row x z₁ hwp1)) hrow⟩
  · rintro ⟨x, z₁, hx, hwp1, hrow⟩
    exact ⟨x, z₁, hx, hwp1, asEq_trans p (heq_row x z₁ hwp1) hrow⟩

end LeibnizNormalFormAlgebra

section OddPrimeQuadraticResonanceAndCollapsedF2

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p]

/-- **NEW DISCOVERY — Odd-Prime Quadratic $Z_1$-Resonance Counterexample (Target 2A):**
For EVERY odd prime $p > 2$, EVERY uncollapsed polynomial $f_1 \in L[X]$ with minimal
non-$p$-divisible edge $a_d Z^d$ at radius $r$ (`HasMinEdgeNonP v p (shiftPoly f₁ x₀) r d`),
EVERY $\alpha \in L$, and EVERY $c \in (\mathrm{ZMod}\,p)$ with $c \neq 0$:
setting
$$f_2 := 2 c (f_1 - C(\alpha)), \qquad f_3 := c (f_1 - C(\alpha))^2,$$
1. Both $f_1$ AND $f_2$ are **strictly uncollapsed** at $r$ with supercritical Gauss bound
   $\mu_1(r)/p + \nu_2(r) = (1 + 1/p)\mu_1(r) < 0$;
2. Yet for EVERY $(x, z_1) \in L^2$ solving $\wp(z_1) = f_1(x) - \alpha$,
   $z_1 f_2(x) + f_3(x) = \wp(c z_1^2) \in \wp(L)$, so the open-ball Row-2 image
   collapses identically to the **EXACT SINGLETON $\{[0]\}$** (whenever $f_1$ surjects at $r$,
   which holds unconditionally since $f_1$ is uncollapsed)! -/
theorem heisenberg_odd_prime_quadratic_resonance_collapse [PerfectRing L p]
    (hp_odd : 2 < p)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {f₁ : Polynomial L} {x₀ : L} {r : ℝ} {d : ℕ}
    (hedge : HasMinEdgeNonP v p (shiftPoly f₁ x₀) r d)
    (hred1 : asReduce p (shiftPoly f₁ x₀) = shiftPoly f₁ x₀)
    {c : ZMod p} (hc : c ≠ 0) (α : L) :
    let f₂ : Polynomial L := Polynomial.C (zcast p (2 * c) : L) * (f₁ - Polynomial.C α)
    let f₃ : Polynomial L := Polynomial.C (zcast p c : L) * (f₁ - Polynomial.C α) ^ 2
    (¬ IsCollapsedAt v p (shiftPoly f₁ x₀) r) ∧
    (¬ IsCollapsedAt v p (shiftPoly f₂ x₀) r) ∧
    (∀ β : L,
      (∃ x z₁ : L, HasValGt v (x - x₀) r ∧ wp p z₁ = f₁.eval x - α ∧
        ASEq p (z₁ * f₂.eval x + f₃.eval x) β) ↔ InWP p β) := by
  intro f₂ f₃
  obtain ⟨hd1, hnd, ha_ne, hμ_neg, _, _⟩ := hedge
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have h2c_ne : (2 * c : ZMod p) ≠ 0 := mul_ne_zero h2_ne hc
  have huncol1 : ¬ IsCollapsedAt v p (shiftPoly f₁ x₀) r := by
    intro hcol
    have h := hcol d hd1 hnd
    rw [hred1] at h
    have hval := h.resolve_left ha_ne
    linarith
  have huncol2 : ¬ IsCollapsedAt v p (shiftPoly f₂ x₀) r := by
    intro hcol
    have hsh2 : shiftPoly f₂ x₀ =
        Polynomial.C (zcast p (2 * c) : L) * (shiftPoly f₁ x₀ - Polynomial.C α) := by
      dsimp only [f₂]
      unfold shiftPoly
      simp [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.C_comp]
    have h := hcol d hd1 hnd
    rw [hsh2, asReduce_zcast_smul, asReduce_sub, hred1] at h
    have hC_red : asReduce p (Polynomial.C α) = Polynomial.C α := by
      rw [← Polynomial.monomial_zero_left, asReduce_monomial, splitP_zero, frobInv_zero]
    rw [hC_red, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_C,
      ite_eq_right_iff.mpr (by omega), sub_zero] at h
    have hz_ne : (zcast p (2 * c) : L) ≠ 0 := fun hz =>
      h2c_ne ((ZMod.castHom (dvd_refl p) L).injective (by rwa [map_zero]))
    have hval := h.resolve_left (mul_ne_zero hz_ne ha_ne)
    rw [addVal_mul v hz_ne ha_ne, addVal_zcast v p h2c_ne, zero_add] at hval
    linarith
  refine ⟨huncol1, huncol2, fun β => ?_⟩
  constructor
  · rintro ⟨x, z₁, _, hwp1, hrow2⟩
    have hquad : InWP p (z₁ * f₂.eval x + f₃.eval x) := by
      refine ⟨(zcast p c : L) * z₁ ^ 2, ?_⟩
      rw [wp_zcast_mul p c (z₁ ^ 2), heisenberg_quadratic_z1_identity p z₁, hwp1]
      have h2c : (zcast p (2 * c) : L) = 2 * (zcast p c : L) := by
        rw [zcast_mul, show (2 : ZMod p) = ((2 : ℕ) : ZMod p) from rfl, zcast_natCast]; norm_num
      simp only [f₂, f₃, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_C, h2c]
      ring
    have hβ_neg : InWP p (-β) := by
      have hsub : -β = (z₁ * f₂.eval x + f₃.eval x - β) - (z₁ * f₂.eval x + f₃.eval x) := by ring
      rw [hsub]; exact inWP_sub p hrow2 hquad
    simpa using inWP_neg p hβ_neg
  · intro hβ
    -- Since `f₁` is uncollapsed at `r`, there exists `x ∈ B°(x₀, r)` with `ASEq p (f₁.eval x) α`!
    let F : Fin 1 → Polynomial L := fun _ => f₁
    have hbot : collapsedSubspace v p (fun i => shiftPoly (F i) x₀) r = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro u hu
      funext i; have hi0 : i = 0 := Fin.eq_zero i; subst hi0
      by_contra hu0
      have hmem := (collapsedSubspace v p (fun i => shiftPoly (F i) x₀) r).smul_mem (u 0)⁻¹ hu
      have hlin : linComb p (fun i => shiftPoly (F i) x₀) ((u 0)⁻¹ • u) = shiftPoly f₁ x₀ := by
        unfold linComb; rw [Fin.sum_univ_one]
        simp [F, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hu0]
      change IsCollapsedAt v p _ r at hmem
      rw [hlin] at hmem
      exact huncol1 hmem
    obtain ⟨x, hx, hsol⟩ := nonresonant_coupled_AS_surjective v p hHensel hNontriv F x₀ r hbot (fun _ => α)
    obtain ⟨z₁, hwp1⟩ := hsol 0
    refine ⟨x, z₁, hx, hwp1, ?_⟩
    have hquad : InWP p (z₁ * f₂.eval x + f₃.eval x) := by
      refine ⟨(zcast p c : L) * z₁ ^ 2, ?_⟩
      rw [wp_zcast_mul p c (z₁ ^ 2), heisenberg_quadratic_z1_identity p z₁, hwp1]
      have h2c : (zcast p (2 * c) : L) = 2 * (zcast p c : L) := by
        rw [zcast_mul, show (2 : ZMod p) = ((2 : ℕ) : ZMod p) from rfl, zcast_natCast]; norm_num
      simp only [f₂, f₃, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_C, h2c]
      ring
    exact inWP_sub p hquad hβ

/-- **Leibniz Peeling of Collapsed $f_2$ Into $\mathfrak{m}_L$:**
If $f_2 \in L[X]$ is $W_1$-collapsed on $B^\circ(x_0, r)$ and $f_2(x_0) \in \wp(L)$,
then there exists $\gamma \in L[X]$ such that $\tilde{f}_2 := f_2 - \wp(\gamma)$ satisfies:
1. $\tilde{f}_2(x_0) = 0$;
2. For EVERY $r' > r$, `HasGaussBound v (shiftPoly f̃₂ x₀) r' (r' - r)`;
3. Hence for EVERY $r' > r$ and EVERY $x \in B^\circ(x_0, r')$, `HasValGe v (f̃₂.eval x) (r' - r)`. -/
theorem heisenberg_collapsed_f2_leibniz_peel [PerfectRing L p]
    {f₂ : Polynomial L} {x₀ : L} {r : ℝ}
    (hcol2 : IsCollapsedAt v p (shiftPoly f₂ x₀) r)
    (h0_wp : InWP p (f₂.eval x₀)) :
    ∃ γ : Polynomial L,
      let f₂' := f₂ - wp p γ
      f₂'.eval x₀ = 0 ∧
      (∀ r' : ℝ, r < r' → HasGaussBound v (shiftPoly f₂' x₀) r' (r' - r)) ∧
      (∀ r' : ℝ, r < r' → ∀ x : L, HasValGt v (x - x₀) r' → HasValGe v (f₂'.eval x) (r' - r)) := by
  obtain ⟨c₀, hc₀⟩ := h0_wp
  let g₂ : Polynomial L := shiftPoly f₂ x₀
  obtain ⟨P, hP⟩ := asReduce_sub_mem_wp_poly p g₂
  let γ : Polynomial L := shiftPoly P (-x₀) + Polynomial.C c₀
  have hγ_sh : shiftPoly γ x₀ = P + Polynomial.C c₀ := by
    dsimp only [γ]
    rw [shiftPoly_add]
    have hinv : shiftPoly (shiftPoly P (-x₀)) x₀ = P := by
      simpa using shiftPoly_comp_neg P (-x₀)
    rw [hinv]
    unfold shiftPoly; simp
  have hwp_sh : shiftPoly (f₂ - wp p γ) x₀ = asReduce p g₂ - Polynomial.C (g₂.coeff 0) := by
    have h1 : shiftPoly (f₂ - wp p γ) x₀ = g₂ - wp p (shiftPoly γ x₀) := by
      dsimp only [g₂]; unfold shiftPoly wp
      simp [Polynomial.sub_comp, Polynomial.pow_comp]
    rw [h1, hγ_sh, wp_add, hP]
    have hCc0 : wp p (Polynomial.C c₀) = Polynomial.C (g₂.coeff 0) := by
      simp only [wp, ← map_pow, ← map_sub]
      change Polynomial.C (wp p c₀) = Polynomial.C (g₂.coeff 0)
      rw [hc₀, Polynomial.coeff_zero_eq_eval_zero]
      simp [g₂, shiftPoly_eval]
    rw [hCc0]; ring
  have hgb_all : ∀ r' : ℝ, r < r' → HasGaussBound v (shiftPoly (f₂ - wp p γ) x₀) r' (r' - r) := by
    intro r' hr' n
    rw [hwp_sh]
    by_cases hn0 : n = 0
    · subst hn0
      rw [Polynomial.coeff_sub, asReduce_coeff_zero, Polynomial.coeff_C_zero, sub_self]
      exact hasValGe_zero v _
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      rw [Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right_iff.mpr (fun h => absurd h hn0),
        sub_zero]
      by_cases hd : p ∣ n
      · rw [asReduce_coeff_dvd p g₂ hn0 hd]; exact hasValGe_zero v _
      · have hge := hcol2 n hn1 hd
        have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        exact CoupledAS.hasValGe_mono v (by nlinarith) hge
  refine ⟨γ, ?_, hgb_all, ?_⟩
  · -- `f₂'.eval x₀ = 0`
    have hev0 : (f₂ - wp p γ).eval x₀ = (shiftPoly (f₂ - wp p γ) x₀).eval 0 := by
      rw [shiftPoly_eval, add_zero]
    rw [hev0, hwp_sh, Polynomial.eval_sub, Polynomial.eval_C, ← Polynomial.coeff_zero_eq_eval_zero,
      asReduce_coeff_zero, sub_self]
  · -- Pointwise lower bound `HasValGe v (f₂'.eval x) (r' - r)` on `B°(x₀, r')`
    intro r' hr' x hx
    have hev : (f₂ - wp p γ).eval x = (shiftPoly (f₂ - wp p γ) x₀).eval (x - x₀) := by
      rw [shiftPoly_eval]; simp [add_sub_cancel]
    rw [hev, Polynomial.eval_eq_sum]
    apply hasValGe_sum
    intro n _
    have hm := CoupledAS.hasValGe_mul v (hgb_all r' hr' n)
      (CoupledAS.hasValGe_pow v (hasValGt_imp_hasValGe v hx) n)
    exact CoupledAS.hasValGe_mono v (by ring_nf; exact le_rfl) hm

/-- **THEOREM 2A-1 (Collapsed-$f_2$ Complete $z_1$-Elimination & Exact Affine Image — Arbitrary $f_1$, $m$ Coupled Rows):**
Over ANY perfect rank-1 char-$p$ valued field $(L, v)$ with $\mathfrak{m}_L \subseteq \wp(L)$
and nontrivial valuation (NO Hensel simple-root hypothesis needed!):
for ANY polynomial $f_1 \in L[X]$ (collapsed OR uncollapsed, arbitrary degree), ANY $m$ coupled
Row-2 polynomials $(f_{2,i}, f_{3,i})$ such that EVERY $f_{2,i}$ is $W_1$-collapsed on $B^\circ(x_0, r)$
and $f_{2,i}(x_0) \in \wp(L)$, and ANY fixed $\alpha \in L$:
Leibniz peeling + shrinking-ball stabilization unconditionally eliminates $z_1$ on ALL of $B^\circ(x_0, r)$,
producing explicit peeling polynomials $\gamma_i$, a stabilized radius $r^* > r$, truncation order $N^*$,
and pure abelian polynomials $G : \mathrm{Fin}(m+1) \to L[X]$ ($G_0 = f_1$, $G_{i+1}(x_0) = \tilde{f}_{3,i}(x_0)$)
such that the non-abelian Heisenberg system on $B^\circ(x_0, r)$ is **100% equivalent** to the
$(m + 1)$-row abelian $W_1$ system $G$ on $B^\circ(x_0, r^*)$, yielding an **EXACT AFFINE $\mathbb{F}_p$-SUBSPACE**
image in $(L / \wp(L))^m$! -/
theorem heisenberg_collapsed_f2_coupled_exact_affine [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (f₁ : Polynomial L) {m : ℕ} (f₂ f₃ : Fin m → Polynomial L)
    (x₀ : L) (r : ℝ)
    (hcol2 : ∀ i : Fin m, IsCollapsedAt v p (shiftPoly (f₂ i) x₀) r)
    (h0_wp : ∀ i : Fin m, InWP p ((f₂ i).eval x₀))
    (α : L) :
    ∃ (γ : Fin m → Polynomial L) (r_opt : ℝ) (N_opt : ℕ) (G : Fin (m + 1) → Polynomial L),
      r < r_opt ∧
      (¬ IsCollapsedAt v p (shiftPoly f₁ x₀) r → ¬ IsCollapsedAt v p (shiftPoly f₁ x₀) r_opt) ∧
      G 0 = f₁ ∧
      (∀ i : Fin m, G i.succ =
        (f₃ i - (γ i) ^ p * (f₁ - Polynomial.C α)) +
          (f₁ - Polynomial.C α) * ∑ j ∈ Finset.range N_opt, (f₂ i - wp p (γ i)) ^ (p ^ (j + 1))) ∧
      (∀ β : Fin m → L,
        let target : Fin (m + 1) → L := Fin.cons α β
        (∃ x z₁ : L, HasValGt v (x - x₀) r ∧ wp p z₁ = f₁.eval x - α ∧
          ∀ i : Fin m, ASEq p (z₁ * (f₂ i).eval x + (f₃ i).eval x) (β i)) ↔
        (∀ c ∈ collapsedSubspace v p (fun k => shiftPoly (G k) x₀) r_opt,
          ASEq p (∑ k : Fin (m + 1), zcast p (c k) * (G k).eval x₀)
                 (∑ k : Fin (m + 1), zcast p (c k) * target k))) := by
  classical
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  -- Step 1: Leibniz-peel every `f₂ i` into `f̃₂ i` with `f̃₂ i (x₀) = 0` and uniform Gauss bound `r' - r` on `r' > r`.
  have hpeel : ∀ i : Fin m, ∃ γi : Polynomial L,
      (f₂ i - wp p γi).eval x₀ = 0 ∧
      (∀ r' : ℝ, r < r' → HasGaussBound v (shiftPoly (f₂ i - wp p γi) x₀) r' (r' - r)) ∧
      (∀ r' : ℝ, r < r' → ∀ x : L, HasValGt v (x - x₀) r' → HasValGe v ((f₂ i - wp p γi).eval x) (r' - r)) :=
    fun i => heisenberg_collapsed_f2_leibniz_peel v p (hcol2 i) (h0_wp i)
  choose γ hγ0 hγgb hγev using hpeel
  let f₂' : Fin m → Polynomial L := fun i => f₂ i - wp p (γ i)
  let f₃' : Fin m → Polynomial L := fun i => f₃ i - (γ i) ^ p * (f₁ - Polynomial.C α)
  -- Step 2: Uniform Gauss bound `-B` for `g₁ = shiftPoly (f₁ - C α) x₀` at `r` (hence at every `r' ≥ r`).
  let g₁ : Polynomial L := shiftPoly (f₁ - Polynomial.C α) x₀
  have hCg₁ : ∃ C : ℝ, HasGaussBound v g₁ r C := by
    by_cases he : g₁.support = ∅
    · refine ⟨0, fun n => ?_⟩
      have h0 : g₁ = 0 := Polynomial.support_eq_empty.mp he
      rw [h0, Polynomial.coeff_zero]; exact hasValGe_zero v _
    · have hne : g₁.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
      refine ⟨g₁.support.inf' hne (fun j => addVal v (g₁.coeff j) + (j : ℝ) * r), fun n => ?_⟩
      by_cases hcn : g₁.coeff n = 0
      · exact Or.inl hcn
      · right
        have hle := Finset.inf'_le (f := fun j => addVal v (g₁.coeff j) + (j : ℝ) * r)
          (Polynomial.mem_support_iff.mpr hcn)
        linarith
  obtain ⟨C₁, hC₁_gb⟩ := hCg₁
  let B : ℝ := max 0 (-C₁)
  have hB0 : 0 ≤ B := le_max_left _ _
  have hg₁_gb : ∀ r' : ℝ, r ≤ r' → HasGaussBound v g₁ r' (-B) := by
    intro r' hrr' n
    have hB_le : -B ≤ C₁ := by have := le_max_right (0 : ℝ) (-C₁); dsimp only [B]; linarith
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact CoupledAS.hasValGe_mono v (by nlinarith) (hC₁_gb n)
  have hg₁_eval : ∀ x : L, HasValGe v (x - x₀) r → HasValGe v (f₁.eval x - α) (-B) := by
    intro x hx
    have hrew : f₁.eval x - α = g₁.eval (x - x₀) := by
      dsimp only [g₁]; rw [shiftPoly_eval]; simp [add_sub_cancel]
    rw [hrew, Polynomial.eval_eq_sum]
    apply hasValGe_sum
    intro n _
    have hm := CoupledAS.hasValGe_mul v (hg₁_gb r le_rfl n) (CoupledAS.hasValGe_pow v hx n)
    exact CoupledAS.hasValGe_mono v (by ring_nf; exact le_rfl) hm
  -- Step 3: Family of truncated abelian tuples `Gfam N : Fin (m + 1) → Polynomial L` and `Valid N r'`.
  let Gfam : ℕ → Fin (m + 1) → Polynomial L := fun N =>
    Fin.cons f₁ (fun i => f₃' i + (f₁ - Polynomial.C α) * ∑ j ∈ Finset.range N, (f₂' i) ^ (p ^ (j + 1)))
  have hGfam_eval0 : ∀ (N : ℕ) (k : Fin (m + 1)),
      (Gfam N k).eval x₀ = (Fin.cons (f₁.eval x₀) (fun i => (f₃' i).eval x₀) : Fin (m + 1) → L) k := by
    intro N k
    refine Fin.cases ?_ ?_ k
    · rfl
    · intro i
      change (f₃' i + (f₁ - Polynomial.C α) * ∑ j ∈ Finset.range N, (f₂' i) ^ (p ^ (j + 1))).eval x₀ = (f₃' i).eval x₀
      rw [Polynomial.eval_add, Polynomial.eval_mul]
      have hsum0 : (∑ j ∈ Finset.range N, (f₂' i) ^ (p ^ (j + 1))).eval x₀ = 0 := by
        change (Polynomial.evalRingHom x₀) (∑ j ∈ Finset.range N, (f₂' i) ^ (p ^ (j + 1))) = 0
        rw [map_sum]
        apply Finset.sum_eq_zero; intro j _
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, f₂', hγ0 i]
        exact zero_pow (pow_ne_zero (j + 1) (Fact.out : p.Prime).ne_zero)
      rw [hsum0, mul_zero, add_zero]
  let Valid : ℕ → ℝ → Prop := fun N r' => r < r' ∧ B < (p : ℝ) ^ N * (r' - r)
  have hex_N : ∀ r' : ℝ, r < r' → ∃ N : ℕ, Valid N r' := by
    intro r' hr'
    obtain ⟨N, hN⟩ := exists_nat_gt (B / (r' - r))
    refine ⟨N, hr', ?_⟩
    have h1 : B < (N : ℝ) * (r' - r) := (div_lt_iff₀ (sub_pos.mpr hr')).mp hN
    have h2 : (N : ℝ) ≤ (p : ℝ) ^ N := by
      have hnat : N ≤ p ^ N := le_trans (Nat.lt_two_pow_self (n := N)).le
        (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le N)
      exact_mod_cast hnat
    nlinarith
  -- Stabilization in `N`: for `N₁ ≤ N₂` and `Valid N₁ r'`, `collapsedSubspace` at `r'` is unchanged!
  have hN_inv : ∀ (N₁ N₂ : ℕ) (r' : ℝ), N₁ ≤ N₂ → Valid N₁ r' →
      collapsedSubspace v p (fun k => shiftPoly (Gfam N₂ k) x₀) r' =
      collapsedSubspace v p (fun k => shiftPoly (Gfam N₁ k) x₀) r' := by
    intro N₁ N₂ r' hN12 ⟨hr', hprec⟩
    have hdiff_col : ∀ k : Fin (m + 1),
        IsCollapsedAt v p (shiftPoly (Gfam N₂ k) x₀ - shiftPoly (Gfam N₁ k) x₀) r' := by
      intro k
      refine Fin.cases ?_ ?_ k
      · change IsCollapsedAt v p (shiftPoly f₁ x₀ - shiftPoly f₁ x₀) r'
        rw [sub_self]; exact isCollapsedAt_zero v p r'
      · intro i
        have hdiff_eq : shiftPoly (Gfam N₂ i.succ) x₀ - shiftPoly (Gfam N₁ i.succ) x₀ =
            g₁ * ∑ j ∈ Finset.Ico N₁ N₂, (shiftPoly (f₂' i) x₀) ^ (p ^ (j + 1)) := by
          have hsub_sh : shiftPoly (Gfam N₂ i.succ) x₀ - shiftPoly (Gfam N₁ i.succ) x₀ =
              shiftPoly (Gfam N₂ i.succ - Gfam N₁ i.succ) x₀ := by
            unfold shiftPoly; rw [Polynomial.sub_comp]
          rw [hsub_sh]
          have hGdiff : Gfam N₂ i.succ - Gfam N₁ i.succ =
              (f₁ - Polynomial.C α) * ∑ j ∈ Finset.Ico N₁ N₂, (f₂' i) ^ (p ^ (j + 1)) := by
            change (f₃' i + (f₁ - Polynomial.C α) * ∑ j ∈ Finset.range N₂, (f₂' i) ^ (p ^ (j + 1))) -
              (f₃' i + (f₁ - Polynomial.C α) * ∑ j ∈ Finset.range N₁, (f₂' i) ^ (p ^ (j + 1))) = _
            rw [← Finset.sum_range_add_sum_Ico _ hN12]; ring
          rw [hGdiff]
          unfold shiftPoly
          rw [Polynomial.mul_comp, Polynomial.sum_comp]
          congr 1
          apply Finset.sum_congr rfl; intro j _; rw [Polynomial.pow_comp]
        rw [hdiff_eq]
        apply isCollapsedAt_of_all_coeffs v p
        intro n _
        have hsum_gb : HasGaussBound v (∑ j ∈ Finset.Ico N₁ N₂, (shiftPoly (f₂' i) x₀) ^ (p ^ (j + 1)))
            r' ((p : ℝ) ^ (N₁ + 1) * (r' - r)) := by
          apply hasGaussBound_sum
          intro j hj
          have hj1 : N₁ ≤ j := (Finset.mem_Ico.mp hj).1
          have hpow := hasGaussBound_pow v (hγgb i r' hr') (p ^ (j + 1))
          push_cast at hpow
          have hp_le : (p : ℝ) ^ (N₁ + 1) ≤ (p : ℝ) ^ (j + 1) :=
            pow_le_pow_right₀ (by linarith) (by omega)
          exact hasGaussBound_mono v (by nlinarith) hpow
        have hprod := hasGaussBound_mul v (hg₁_gb r' hr'.le) hsum_gb n
        have hp_gt : B < (p : ℝ) ^ (N₁ + 1) * (r' - r) := by
          have : (p : ℝ) ^ N₁ ≤ (p : ℝ) ^ (N₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ N₁)
          nlinarith
        exact CoupledAS.hasValGe_mono v (by linarith) hprod
    ext c
    change IsCollapsedAt v p (linComb p (fun k => shiftPoly (Gfam N₂ k) x₀) c) r' ↔
           IsCollapsedAt v p (linComb p (fun k => shiftPoly (Gfam N₁ k) x₀) c) r'
    have hlin_diff : IsCollapsedAt v p
        (linComb p (fun k => shiftPoly (Gfam N₂ k) x₀) c -
         linComb p (fun k => shiftPoly (Gfam N₁ k) x₀) c) r' := by
      have heq : linComb p (fun k => shiftPoly (Gfam N₂ k) x₀) c -
          linComb p (fun k => shiftPoly (Gfam N₁ k) x₀) c =
          ∑ k : Fin (m + 1), Polynomial.C (zcast p (c k) : L) *
            (shiftPoly (Gfam N₂ k) x₀ - shiftPoly (Gfam N₁ k) x₀) := by
        unfold linComb; rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro k _; ring
      rw [heq]
      have hsum_col : ∀ s : Finset (Fin (m + 1)),
          IsCollapsedAt v p (∑ k ∈ s, Polynomial.C (zcast p (c k) : L) *
            (shiftPoly (Gfam N₂ k) x₀ - shiftPoly (Gfam N₁ k) x₀)) r' := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using isCollapsedAt_zero v p r'
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact isCollapsedAt_add v p (isCollapsedAt_zcast_smul v p (c a) (hdiff_col a)) ih
      exact hsum_col Finset.univ
    constructor
    · intro h2
      have h1 : linComb p (fun k => shiftPoly (Gfam N₁ k) x₀) c =
          linComb p (fun k => shiftPoly (Gfam N₂ k) x₀) c +
          Polynomial.C (zcast p (-1 : ZMod p) : L) *
            (linComb p (fun k => shiftPoly (Gfam N₂ k) x₀) c -
             linComb p (fun k => shiftPoly (Gfam N₁ k) x₀) c) := by simp
      rw [h1]
      exact isCollapsedAt_add v p h2 (isCollapsedAt_zcast_smul v p (-1) hlin_diff)
    · intro h1
      have h2 : linComb p (fun k => shiftPoly (Gfam N₂ k) x₀) c =
          linComb p (fun k => shiftPoly (Gfam N₁ k) x₀) c +
          (linComb p (fun k => shiftPoly (Gfam N₂ k) x₀) c -
           linComb p (fun k => shiftPoly (Gfam N₁ k) x₀) c) := by ring
      rw [h2]
      exact isCollapsedAt_add v p h1 hlin_diff
  -- Downward directedness & `Nat.find` minimum-cardinality stabilization!
  have hdir : ∀ (N₁ N₂ : ℕ) (r₁ r₂ : ℝ), Valid N₁ r₁ → Valid N₂ r₂ →
      ∃ (N₃ : ℕ) (r₃ : ℝ), Valid N₃ r₃ ∧
        collapsedSubspace v p (fun k => shiftPoly (Gfam N₃ k) x₀) r₃ ≤
          collapsedSubspace v p (fun k => shiftPoly (Gfam N₁ k) x₀) r₁ ∧
        collapsedSubspace v p (fun k => shiftPoly (Gfam N₃ k) x₀) r₃ ≤
          collapsedSubspace v p (fun k => shiftPoly (Gfam N₂ k) x₀) r₂ := by
    intro N₁ N₂ r₁ r₂ hV1 hV2
    let r₃ : ℝ := min r₁ r₂
    have hr₃ : r < r₃ := lt_min hV1.1 hV2.1
    obtain ⟨N', hV'⟩ := hex_N r₃ hr₃
    let N₃ : ℕ := max N' (max N₁ N₂)
    have hV3 : Valid N₃ r₃ := ⟨hr₃, by
      have hp_le : (p : ℝ) ^ N' ≤ (p : ℝ) ^ N₃ := pow_le_pow_right₀ (by linarith) (le_max_left _ _)
      have := hV'.2; nlinarith⟩
    refine ⟨N₃, r₃, hV3, ?_, ?_⟩
    · rw [← hN_inv N₁ N₃ r₁ (le_trans (le_max_left _ _) (le_max_right _ _)) hV1]
      intro c hc; exact isCollapsedAt_mono v p (min_le_left r₁ r₂) hc
    · rw [← hN_inv N₂ N₃ r₂ (le_trans (le_max_right _ _) (le_max_right _ _)) hV2]
      intro c hc; exact isCollapsedAt_mono v p (min_le_right r₁ r₂) hc
  let S_cards : Set ℕ := {n | ∃ (N : ℕ) (r' : ℝ), Valid N r' ∧
    Fintype.card (collapsedSubspace v p (fun k => shiftPoly (Gfam N k) x₀) r') = n}
  have hSne : S_cards.Nonempty := by
    obtain ⟨N0, hV0⟩ := hex_N (r + 1) (by linarith)
    exact ⟨_, N0, r + 1, hV0, rfl⟩
  obtain ⟨N_opt, r_opt, hV_opt, hcard_opt⟩ := Nat.find_spec hSne
  have hmin_opt : ∀ (N : ℕ) (r' : ℝ), Valid N r' →
      collapsedSubspace v p (fun k => shiftPoly (Gfam N_opt k) x₀) r_opt ≤
        collapsedSubspace v p (fun k => shiftPoly (Gfam N k) x₀) r' := by
    intro N r' hV
    obtain ⟨N₃, r₃, hV3, hle1, hle2⟩ := hdir N_opt N r_opt r' hV_opt hV
    have hcard_le : Fintype.card (collapsedSubspace v p (fun k => shiftPoly (Gfam N₃ k) x₀) r₃) ≤
        Fintype.card (collapsedSubspace v p (fun k => shiftPoly (Gfam N_opt k) x₀) r_opt) :=
      Set.card_le_card hle1
    have hcard_ge : Fintype.card (collapsedSubspace v p (fun k => shiftPoly (Gfam N_opt k) x₀) r_opt) ≤
        Fintype.card (collapsedSubspace v p (fun k => shiftPoly (Gfam N₃ k) x₀) r₃) := by
      rw [hcard_opt]; exact Nat.find_min' hSne ⟨N₃, r₃, hV3, rfl⟩
    have heq_sub : collapsedSubspace v p (fun k => shiftPoly (Gfam N₃ k) x₀) r₃ =
        collapsedSubspace v p (fun k => shiftPoly (Gfam N_opt k) x₀) r_opt := by
      apply SetLike.ext'; exact Set.eq_of_subset_of_card_le hle1 (by omega)
    rwa [← heq_sub]
  have huncol_opt : ¬ IsCollapsedAt v p (shiftPoly f₁ x₀) r →
      ¬ IsCollapsedAt v p (shiftPoly f₁ x₀) r_opt := by
    intro huncol hcol_opt
    apply huncol
    intro j hj1 hnd
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    by_cases hcz : (asReduce p (shiftPoly f₁ x₀)).coeff j = 0
    · exact Or.inl hcz
    · right
      apply le_of_forall_pos_le_add
      intro ε hε
      let r' : ℝ := r + ε / (j : ℝ)
      have hr' : r < r' := by dsimp only [r']; linarith [div_pos hε hj_pos]
      obtain ⟨N', hV'⟩ := hex_N r' hr'
      let e₀ : Fin (m + 1) → ZMod p := fun k => if k = 0 then 1 else 0
      have he0_opt : e₀ ∈ collapsedSubspace v p (fun k => shiftPoly (Gfam N_opt k) x₀) r_opt := by
        change IsCollapsedAt v p (linComb p (fun k => shiftPoly (Gfam N_opt k) x₀) e₀) r_opt
        have hlin : linComb p (fun k => shiftPoly (Gfam N_opt k) x₀) e₀ = shiftPoly f₁ x₀ := by
          unfold linComb; rw [Finset.sum_eq_single (0 : Fin (m + 1))]
          · simp [e₀, Gfam]
          · intro k _ hk; simp [e₀, hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        rwa [hlin]
      have he0' := hmin_opt N' r' hV' he0_opt
      change IsCollapsedAt v p (linComb p (fun k => shiftPoly (Gfam N' k) x₀) e₀) r' at he0'
      have hlin' : linComb p (fun k => shiftPoly (Gfam N' k) x₀) e₀ = shiftPoly f₁ x₀ := by
        unfold linComb; rw [Finset.sum_eq_single (0 : Fin (m + 1))]
        · simp [e₀, Gfam]
        · intro k _ hk; simp [e₀, hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hlin'] at he0'
      have hge' := (he0' j hj1 hnd).resolve_left hcz
      have hmul : (j : ℝ) * (ε / (j : ℝ)) = ε := mul_div_cancel₀ ε hj_pos.ne'
      dsimp only [r'] at hge'; linarith
  refine ⟨γ, r_opt, N_opt, Gfam N_opt, hV_opt.1, huncol_opt, rfl, fun _ => rfl, fun β => ?_⟩
  let target : Fin (m + 1) → L := Fin.cons α β
  -- Equivalence via Leibniz peeling first!
  rw [heisenberg_leibniz_equiv p v f₂ f₃ γ x₀ r α β]
  constructor
  · rintro ⟨x, z₁, hx_gt, hwp1, hrow2⟩
    by_cases hxx₀ : x = x₀
    · intro c _
      apply asEq_sum p Finset.univ
      intro k _
      apply asEq_zcast_mul p (c k)
      rw [hGfam_eval0]
      refine Fin.cases ?_ ?_ k
      · rw [← hxx₀]; exact ⟨z₁, hwp1⟩
      · intro i
        have hi := hrow2 i
        change ASEq p (z₁ * (f₂' i).eval x + (f₃' i).eval x) (β i) at hi
        rw [hxx₀, hγ0 i, mul_zero, zero_add] at hi
        exact hi
    · have hx_sub_ne : x - x₀ ≠ 0 := sub_ne_zero.mpr hxx₀
      have hval_gt : r < addVal v (x - x₀) := hx_gt.resolve_left hx_sub_ne
      let r' : ℝ := (r + addVal v (x - x₀)) / 2
      have hr' : r < r' := by dsimp only [r']; linarith
      have hx_gt' : HasValGt v (x - x₀) r' := Or.inr (by dsimp only [r']; linarith)
      obtain ⟨N, hVN⟩ := hex_N r' hr'
      have hz₁_ge : HasValGe v z₁ (-B) :=
        hasValGe_of_wp_hasValGe_neg v p hB0 (by rw [hwp1]; exact hg₁_eval x (hasValGt_imp_hasValGe v hx_gt))
      have hGsol : ∀ k : Fin (m + 1), ASEq p ((Gfam N k).eval x) (target k) := by
        intro k
        refine Fin.cases ?_ ?_ k
        · exact ⟨z₁, hwp1⟩
        · intro i
          have helim := heisenberg_pos_val_f2_eliminates_z1 v p hHensel hwp1 hz₁_ge
            (hγev i r' hr' x hx_gt') hVN.2 (c := (f₃' i).eval x)
          have hGev : (Gfam N i.succ).eval x =
              (f₃' i).eval x + (f₁.eval x - α) * ∑ j ∈ Finset.range N, ((f₂' i).eval x) ^ (p ^ (j + 1)) := by
            change (f₃' i + (f₁ - Polynomial.C α) * ∑ j ∈ Finset.range N, (f₂' i) ^ (p ^ (j + 1))).eval x = _
            rw [Polynomial.eval_add, Polynomial.eval_mul]
            have hfa : (f₁ - Polynomial.C α).eval x = f₁.eval x - α := by simp
            rw [hfa]
            congr 2
            change (Polynomial.evalRingHom x) (∑ j ∈ Finset.range N, (f₂' i) ^ (p ^ (j + 1))) = _
            rw [map_sum]; simp
          rw [hGev]
          exact asEq_trans p (asEq_symm p helim) (hrow2 i)
      intro c hc
      have hc' : c ∈ collapsedSubspace v p (fun k => shiftPoly (Gfam N k) x₀) r' :=
        hmin_opt N r' hVN hc
      have hcon := coupled_affine_constraint v p hHensel (Gfam N) x₀ r' hx_gt' hc'
      have hev0_eq : ∑ k : Fin (m + 1), zcast p (c k) * (Gfam N_opt k).eval x₀ =
          ∑ k : Fin (m + 1), zcast p (c k) * (Gfam N k).eval x₀ := by
        apply Finset.sum_congr rfl; intro k _; rw [hGfam_eval0, hGfam_eval0]
      rw [hev0_eq]
      exact asEq_trans p (asEq_symm p hcon)
        (asEq_sum p Finset.univ _ _ fun k _ => asEq_zcast_mul p (c k) (hGsol k))
  · intro haff
    have hsol_G : ∃ x : L, HasValGt v (x - x₀) r_opt ∧
        ∀ k : Fin (m + 1), ASEq p ((Gfam N_opt k).eval x) (target k) :=
      (exact_coupled_AS_image v p hHensel hNontriv (Gfam N_opt) x₀ r_opt target).mpr haff
    obtain ⟨x, hx_gt', hGsol⟩ := hsol_G
    have hx_gt : HasValGt v (x - x₀) r := hasValGt_mono v hV_opt.1.le hx_gt'
    obtain ⟨z₁, hwp1⟩ := hGsol 0
    have hz₁_ge : HasValGe v z₁ (-B) :=
      hasValGe_of_wp_hasValGe_neg v p hB0 (by rw [hwp1]; exact hg₁_eval x (hasValGt_imp_hasValGe v hx_gt))
    refine ⟨x, z₁, hx_gt, hwp1, fun i => ?_⟩
    have helim := heisenberg_pos_val_f2_eliminates_z1 v p hHensel hwp1 hz₁_ge
      (hγev i r_opt hV_opt.1 x hx_gt') hV_opt.2 (c := (f₃' i).eval x)
    have hGev : (Gfam N_opt i.succ).eval x =
        (f₃' i).eval x + (f₁.eval x - α) * ∑ j ∈ Finset.range N_opt, ((f₂' i).eval x) ^ (p ^ (j + 1)) := by
      change (f₃' i + (f₁ - Polynomial.C α) * ∑ j ∈ Finset.range N_opt, (f₂' i) ^ (p ^ (j + 1))).eval x = _
      rw [Polynomial.eval_add, Polynomial.eval_mul]
      have hfa : (f₁ - Polynomial.C α).eval x = f₁.eval x - α := by simp
      rw [hfa]
      congr 2
      change (Polynomial.evalRingHom x) (∑ j ∈ Finset.range N_opt, (f₂' i) ^ (p ^ (j + 1))) = _
      rw [map_sum]; simp
    have hi := hGsol i.succ
    rw [hGev] at hi
    exact asEq_trans p helim hi

/-- **Wave-5 Caveat Corollary (Explicit Leibniz Normal-Form Explanation):**
For ANY prime $p$, ANY polynomial $f_1 \in L[X]$ (collapsed OR uncollapsed), ANY $c \in L$,
and ANY $\alpha \in L$, the Leibniz-peeled system with $f_2 = c - c^p = \wp(-c)$ and
$f_3 = -c^p f_1$ eliminates $z_1$ completely via $\gamma = -c$:
$$z_1(c - c^p) - c^p f_1(x) \equiv -c^p \alpha \pmod{\wp(L)},$$
collapsing Row 2 to the exact singleton $\{[-c^p \alpha]\}$ whenever Row 1 is solvable on $B^\circ(x_0, r)$! -/
theorem heisenberg_wave5_caveat_singleton
    (f₁ : Polynomial L) (c x₀ α : L) (r : ℝ)
    (hsol1 : ∃ x z₁ : L, HasValGt v (x - x₀) r ∧ wp p z₁ = f₁.eval x - α) :
    ∀ β : L,
      (∃ x z₁ : L, HasValGt v (x - x₀) r ∧ wp p z₁ = f₁.eval x - α ∧
        ASEq p (z₁ * (c - c ^ p) + (-(c ^ p) * f₁.eval x)) β) ↔
      ASEq p (-(c ^ p) * α) β := by
  have hneg_pow : (-c) ^ p = -(c ^ p) := by
    have h := sub_pow_char (R := L) (p := p) 0 c
    rw [zero_sub, zero_pow (Fact.out : p.Prime).ne_zero, zero_sub] at h
    exact h
  have hwp_negc : wp p (-c) = c - c ^ p := by
    unfold wp; rw [hneg_pow]; ring
  have hpeel : ∀ x z₁ : L, wp p z₁ = f₁.eval x - α →
      ASEq p (z₁ * (c - c ^ p) + (-(c ^ p) * f₁.eval x)) (-(c ^ p) * α) := by
    intro x z₁ hwp1
    refine ⟨(-c) * z₁, ?_⟩
    rw [heisenberg_leibniz_identity p (-c) z₁, hwp1, hneg_pow, hwp_negc]
    ring
  intro β
  constructor
  · rintro ⟨x, z₁, _, hwp1, hrow2⟩
    exact asEq_trans p (asEq_symm p (hpeel x z₁ hwp1)) hrow2
  · intro hβ
    obtain ⟨x, z₁, hx, hwp1⟩ := hsol1
    exact ⟨x, z₁, hx, hwp1, asEq_trans p (hpeel x z₁ hwp1) hβ⟩

end OddPrimeQuadraticResonanceAndCollapsedF2

section ChordNewtonEngineGeneral

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p]

/-! ### Reusable Algebraic & Gauss-Norm Helpers for General Chord-Newton -/

private theorem add_pow_split_ge2' {A : Type*} [CommRing A] (a b : A) {d : ℕ} (hd : 1 ≤ d) :
    (a + b) ^ d = a ^ d + (d : A) * a ^ (d - 1) * b +
      ∑ k ∈ (Finset.range (d + 1)).filter (2 ≤ ·), b ^ k * a ^ (d - k) * (Nat.choose d k : A) := by
  rw [add_comm, add_pow]
  have h0 : 0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
  have h1 : 1 ∈ (Finset.range (d + 1)).erase 0 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1]
  have hfilt : ((Finset.range (d + 1)).erase 0).erase 1 =
      (Finset.range (d + 1)).filter (2 ≤ ·) := by
    ext k; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_filter]; omega
  rw [hfilt]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    pow_one, Nat.choose_one_right]
  ring

private theorem one_add_pow_sub_one' {A : Type*} [CommRing A] (u : A) (d : ℕ) :
    (1 + u) ^ d - 1 =
      ∑ k ∈ (Finset.range (d + 1)).erase 0, u ^ k * (Nat.choose d k : A) := by
  rw [add_comm, add_pow]
  have h0 : 0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ h0]
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
  ring

private theorem pow_sub_pow_eq_mul_sum' {A : Type*} [CommRing A] (x y : A) (n : ℕ) :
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
      congr 1; apply Finset.sum_congr rfl
      intro i hi
      have hik : i < k := Finset.mem_range.mp hi
      have hsub : k - i = (k - 1 - i) + 1 := by omega
      rw [hsub, pow_succ]; ring
    rw [hsum]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    ring

private theorem fold_min_le_of_mem' {ι : Type*} (s : Finset ι) (b : ℝ) (f : ι → ℝ) {i : ι}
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
private theorem hasValGe_eval_scale_sub'
    (g : Polynomial L) (Z₀ : L) (M : ℝ)
    (hM : ∀ j : ℕ, HasValGe v (g.coeff j * Z₀ ^ j) M)
    {W W' : L} {τ : ℝ} (hW : HasValGe v W 0) (hW' : HasValGe v W' 0)
    (hdiff : HasValGe v (W - W') τ) :
    HasValGe v (g.eval (Z₀ * W) - g.eval (Z₀ * W')) (M + τ) := by
  have heq : g.eval (Z₀ * W) - g.eval (Z₀ * W') =
      ∑ j ∈ g.support, (g.coeff j * Z₀ ^ j) * (W ^ j - W' ^ j) := by
    simp only [Polynomial.eval_eq_sum, Polynomial.sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _; rw [mul_pow, mul_pow]; ring
  rw [heq]
  apply hasValGe_sum
  intro j _
  rw [pow_sub_pow_eq_mul_sum' W W' j]
  have hsum_ge0 : HasValGe v (∑ i ∈ Finset.range j, W ^ i * W' ^ (j - 1 - i)) 0 := by
    apply hasValGe_sum; intro i _
    have h1 : HasValGe v (W ^ i) 0 := by simpa using CoupledAS.hasValGe_pow v hW i
    have h2 : HasValGe v (W' ^ (j - 1 - i)) 0 := by simpa using CoupledAS.hasValGe_pow v hW' (j - 1 - i)
    simpa using CoupledAS.hasValGe_mul v h1 h2
  have hm := CoupledAS.hasValGe_mul v (hM j) (CoupledAS.hasValGe_mul v hdiff hsum_ge0)
  simpa [add_assoc] using hm

omit [Fact p.Prime] [CharP L p] in
/-- Strict dominance on a shrunken shell `r < r₀ < r + ε₁` for any polynomial with
`HasMinEdgeNonP v p g r d`. -/
theorem exists_strict_dom_eps_of_minEdge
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
        rw [Finset.lt_inf'_iff]; intro j hj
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
          linarith only [hδ_pos, hle1, hle2]
        have hm := (lt_div_iff₀ hdj_pos).mp hlt
        linarith only [hm]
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
      rw [Finset.lt_inf'_iff]; intro j hj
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

/-- **Polynomial Gauss-Norm Residual Bound for Chord-Newton Iterates:**
For EVERY $K \in \mathbb{N}$, the polynomial residual
$R_K := W_K^d - 1 + E_{\mathrm{fixed}}(W_K) - C_\Delta$
satisfies `HasGaussBound v R_K ρ' (((K + 1 : ℕ) : ℝ) * γ₁)`! -/
theorem chordNewtonPoly_residual_gaussBound
    {d : ℕ} (hd1 : 1 ≤ d) (hnd : ¬ p ∣ d)
    {E_fixed C_delta : Polynomial L} {ρ' γ₁ : ℝ} (hγ : 0 < γ₁)
    (hEf : ∀ j : ℕ, HasValGe v (E_fixed.coeff j) γ₁)
    (hC : HasGaussBound v C_delta ρ' γ₁) (K : ℕ) :
    let W := chordNewtonPoly d E_fixed C_delta K
    HasGaussBound v (W ^ d - 1 + E_fixed.comp W - C_delta) ρ' (((K + 1 : ℕ) : ℝ) * γ₁) := by
  have hd_ne : (d : L) ≠ 0 := fun hz => hnd ((CharP.cast_eq_zero_iff L p d).mp hz)
  have hd_inv_ge0 : HasValGe v (d : L)⁻¹ 0 := by
    right; rw [CoupledAS.addVal_inv v hd_ne, addVal_natCast_of_not_dvd v p hnd, neg_zero]
  have h1_gb0 : HasGaussBound v (1 : Polynomial L) ρ' 0 := by
    simpa [Polynomial.C_1] using hasGaussBound_C v (Or.inr (le_of_eq (addVal_one v).symm) : HasValGe v (1 : L) 0)
  induction K with
  | zero =>
    simp only [chordNewtonPoly, one_pow, sub_self, zero_add]
    rw [show ((0 + 1 : ℕ) : ℝ) * γ₁ = γ₁ by norm_num]
    have hE1 : HasGaussBound v (E_fixed.comp 1) ρ' γ₁ := by
      have hEq : E_fixed.comp (1 : Polynomial L) = Polynomial.C (E_fixed.eval 1) := by
        rw [Polynomial.eval_eq_sum]
        conv_lhs => rw [E_fixed.as_sum_support]
        rw [Polynomial.sum_comp, Polynomial.sum, map_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp, one_pow, mul_one, one_pow, mul_one]
      rw [hEq]
      apply hasGaussBound_C
      rw [Polynomial.eval_eq_sum]; apply hasValGe_sum; intro j _
      dsimp only; rw [one_pow, mul_one]; exact hEf j
    exact hasGaussBound_sub v hE1 hC
  | succ k ih =>
    set W := chordNewtonPoly d E_fixed C_delta k
    set R := W ^ d - 1 + E_fixed.comp W - C_delta
    set H := -(Polynomial.C (d : L)⁻¹ * R)
    have hW_next : chordNewtonPoly d E_fixed C_delta (k + 1) = W + H := by
      dsimp only [W, R, H, chordNewtonPoly]; ring
    have hU_gb : HasGaussBound v (W - 1) ρ' γ₁ :=
      chordNewtonPoly_sub_one_gaussBound v p hnd hγ hEf hC k
    have hW_gb0 : HasGaussBound v W ρ' 0 := by
      have : W = 1 + (W - 1) := by ring
      rw [this]; exact hasGaussBound_add v h1_gb0 (hasGaussBound_mono v hγ.le hU_gb)
    have hH_gb : HasGaussBound v H ρ' (((k + 1 : ℕ) : ℝ) * γ₁) := by
      dsimp only [H]; apply hasGaussBound_neg
      simpa using hasGaussBound_C_mul v hd_inv_ge0 ih
    have hWH_gb0 : HasGaussBound v (W + H) ρ' 0 :=
      hasGaussBound_add v hW_gb0 (hasGaussBound_mono v (by positivity) hH_gb)
    -- Split `R_{k+1} = d * (W^(d-1) - 1) * H + ∑_{j ≥ 2} C(d,j) H^j W^(d-j) + (E(W+H) - E(W))`!
    have hsplit : (W + H) ^ d - 1 + E_fixed.comp (W + H) - C_delta =
        (d : Polynomial L) * (W ^ (d - 1) - 1) * H +
        (∑ j ∈ (Finset.range (d + 1)).filter (2 ≤ ·),
          H ^ j * W ^ (d - j) * (Nat.choose d j : Polynomial L)) +
        (E_fixed.comp (W + H) - E_fixed.comp W) := by
      rw [add_pow_split_ge2' W H hd1]
      have hdH : (d : Polynomial L) * H = -R := by
        dsimp only [H]
        rw [mul_neg, ← mul_assoc, ← Polynomial.C_eq_natCast, ← map_mul, mul_inv_cancel₀ hd_ne,
          map_one, one_mul]
      calc W ^ d + (d : Polynomial L) * W ^ (d - 1) * H +
            (∑ j ∈ (Finset.range (d + 1)).filter (2 ≤ ·),
              H ^ j * W ^ (d - j) * (Nat.choose d j : Polynomial L)) -
            1 + E_fixed.comp (W + H) - C_delta
          = R + (d : Polynomial L) * W ^ (d - 1) * H +
            (∑ j ∈ (Finset.range (d + 1)).filter (2 ≤ ·),
              H ^ j * W ^ (d - j) * (Nat.choose d j : Polynomial L)) +
            (E_fixed.comp (W + H) - E_fixed.comp W) := by dsimp only [R]; ring
        _ = (d : Polynomial L) * (W ^ (d - 1) - 1) * H +
            (∑ j ∈ (Finset.range (d + 1)).filter (2 ≤ ·),
              H ^ j * W ^ (d - j) * (Nat.choose d j : Polynomial L)) +
            (E_fixed.comp (W + H) - E_fixed.comp W) := by
            linear_combination hdH
    dsimp only
    rw [hW_next, hsplit]
    have ht1 : HasGaussBound v ((d : Polynomial L) * (W ^ (d - 1) - 1) * H) ρ' (((k + 1 + 1 : ℕ) : ℝ) * γ₁) := by
      have hWd1 : HasGaussBound v (W ^ (d - 1) - 1) ρ' γ₁ := by
        have hfac := pow_sub_pow_eq_mul_sum' W (1 : Polynomial L) (d - 1)
        rw [one_pow] at hfac; rw [hfac]
        have hsum0 : HasGaussBound v (∑ i ∈ Finset.range (d - 1), W ^ i * (1 : Polynomial L) ^ (d - 1 - 1 - i)) ρ' 0 := by
          apply hasGaussBound_sum; intro i _
          rw [one_pow, mul_one]; simpa using hasGaussBound_pow v hW_gb0 i
        simpa using hasGaussBound_mul v hU_gb hsum0
      have hd_gb : HasGaussBound v (d : Polynomial L) ρ' 0 := by
        simpa [Polynomial.C_eq_natCast] using hasGaussBound_C v (hasValGe_natCast v p d)
      have hm := hasGaussBound_mul v (hasGaussBound_mul v hd_gb hWd1) hH_gb
      exact hasGaussBound_mono v (by push_cast; linarith) hm
    have ht2 : HasGaussBound v
        (∑ j ∈ (Finset.range (d + 1)).filter (2 ≤ ·), H ^ j * W ^ (d - j) * (Nat.choose d j : Polynomial L))
        ρ' (((k + 1 + 1 : ℕ) : ℝ) * γ₁) := by
      apply hasGaussBound_sum; intro j hj
      have hj2 : 2 ≤ j := (Finset.mem_filter.mp hj).2
      have hHj := hasGaussBound_pow v hH_gb j
      have hWj : HasGaussBound v (W ^ (d - j)) ρ' 0 := by simpa using hasGaussBound_pow v hW_gb0 (d - j)
      have hch : HasGaussBound v ((Nat.choose d j : ℕ) : Polynomial L) ρ' 0 := by
        simpa [Polynomial.C_eq_natCast] using hasGaussBound_C v (hasValGe_natCast v p (Nat.choose d j))
      have hm := hasGaussBound_mul v (hasGaussBound_mul v hHj hWj) hch
      rw [add_zero, add_zero] at hm
      have hj2r : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hkγ : 0 < ((k : ℝ) + 1) * γ₁ := by positivity
      exact hasGaussBound_mono v (by push_cast; nlinarith) hm
    have ht3 : HasGaussBound v (E_fixed.comp (W + H) - E_fixed.comp W) ρ' (((k + 1 + 1 : ℕ) : ℝ) * γ₁) := by
      have hEq : E_fixed.comp (W + H) - E_fixed.comp W =
          ∑ j ∈ E_fixed.support, Polynomial.C (E_fixed.coeff j) * ((W + H) ^ j - W ^ j) := by
        have h1 : E_fixed.comp (W + H) =
            ∑ j ∈ E_fixed.support, Polynomial.C (E_fixed.coeff j) * (W + H) ^ j := by
          conv_lhs => rw [E_fixed.as_sum_support]; rw [Polynomial.sum_comp]
          apply Finset.sum_congr rfl; intro j _
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
            Polynomial.pow_comp, Polynomial.X_comp]
        have h2 : E_fixed.comp W =
            ∑ j ∈ E_fixed.support, Polynomial.C (E_fixed.coeff j) * W ^ j := by
          conv_lhs => rw [E_fixed.as_sum_support]; rw [Polynomial.sum_comp]
          apply Finset.sum_congr rfl; intro j _
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
            Polynomial.pow_comp, Polynomial.X_comp]
        rw [h1, h2, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hEq]
      apply hasGaussBound_sum; intro j _
      rw [pow_sub_pow_eq_mul_sum' (W + H) W j, add_sub_cancel_left]
      have hsum0 : HasGaussBound v (∑ i ∈ Finset.range j, (W + H) ^ i * W ^ (j - 1 - i)) ρ' 0 := by
        apply hasGaussBound_sum; intro i _
        have ha : HasGaussBound v ((W + H) ^ i) ρ' 0 := by simpa using hasGaussBound_pow v hWH_gb0 i
        have hb : HasGaussBound v (W ^ (j - 1 - i)) ρ' 0 := by simpa using hasGaussBound_pow v hW_gb0 (j - 1 - i)
        simpa using hasGaussBound_mul v ha hb
      have hm := hasGaussBound_C_mul v (hEf j) (hasGaussBound_mul v hH_gb hsum0)
      exact hasGaussBound_mono v (by push_cast; linarith) hm
    exact hasGaussBound_add v (hasGaussBound_add v ht1 ht2) ht3

/-- **General Second-Order Gauss Bound for `W_{k+1} - W_1` (Allowing Arbitrary `E_fixed ≠ 0`!):**
When `∀ j, HasValGe v (E_fixed.coeff j) γ_dom`, `HasGaussBound v C_delta ρ' γ₁`, and
`0 < γ₁ ≤ γ_dom`, every iterate `W_{k+1}` agrees with `W_1 = 1 - d⁻¹ (E_fixed(1) - C_delta)`
up to Gauss valuation `≥ 2 * γ₁`! -/
theorem chordNewtonPoly_sub_W1_gaussBound_general
    {d : ℕ} (hd1 : 1 ≤ d) (hnd : ¬ p ∣ d)
    {E_fixed C_delta : Polynomial L} {ρ' γ₁ γ_dom : ℝ} (hγ₁ : 0 < γ₁) (hγ_le : γ₁ ≤ γ_dom)
    (hEf : ∀ j : ℕ, HasValGe v (E_fixed.coeff j) γ_dom)
    (hC : HasGaussBound v C_delta ρ' γ₁) (k : ℕ) :
    HasGaussBound v
      (chordNewtonPoly d E_fixed C_delta (k + 1) - chordNewtonPoly d E_fixed C_delta 1)
      ρ' (2 * γ₁) := by
  have hd_ne : (d : L) ≠ 0 := fun hz => hnd ((CharP.cast_eq_zero_iff L p d).mp hz)
  have hd_inv_ge0 : HasValGe v (d : L)⁻¹ 0 := by
    right; rw [CoupledAS.addVal_inv v hd_ne, addVal_natCast_of_not_dvd v p hnd, neg_zero]
  have hEf1 : ∀ j : ℕ, HasValGe v (E_fixed.coeff j) γ₁ :=
    fun j => CoupledAS.hasValGe_mono v hγ_le (hEf j)
  set W := chordNewtonPoly d E_fixed C_delta k
  set U := W - 1
  have hU_gb : HasGaussBound v U ρ' γ₁ :=
    chordNewtonPoly_sub_one_gaussBound v p hnd hγ₁ hEf1 hC k
  have hW_eq : W = 1 + U := by dsimp only [U]; ring
  have hW1 : chordNewtonPoly d E_fixed C_delta 1 =
      1 - Polynomial.C (d : L)⁻¹ * (E_fixed.comp 1 - C_delta) := by
    simp [chordNewtonPoly]
  have hdiff : chordNewtonPoly d E_fixed C_delta (k + 1) - chordNewtonPoly d E_fixed C_delta 1 =
      -(Polynomial.C (d : L)⁻¹ *
        ((∑ j ∈ (Finset.range (d + 1)).filter (2 ≤ ·), U ^ j * (Nat.choose d j : Polynomial L)) +
          (E_fixed.comp (1 + U) - E_fixed.comp 1))) := by
    have hstep : chordNewtonPoly d E_fixed C_delta (k + 1) =
        W - Polynomial.C (d : L)⁻¹ * (W ^ d - 1 + E_fixed.comp W - C_delta) := by
      simp [chordNewtonPoly, W]
    rw [hstep, hW1, hW_eq, add_pow_split_ge2' (1 : Polynomial L) U hd1]
    simp only [one_pow, mul_one]
    have hmul : Polynomial.C (d : L)⁻¹ * (d : Polynomial L) = 1 := by
      rw [← Polynomial.C_eq_natCast, ← map_mul, inv_mul_cancel₀ hd_ne, map_one]
    calc 1 + U - Polynomial.C (d : L)⁻¹ * (1 + (d : Polynomial L) * U +
          (∑ j ∈ (Finset.range (d + 1)).filter (2 ≤ ·), U ^ j * (Nat.choose d j : Polynomial L)) -
          1 + E_fixed.comp (1 + U) - C_delta) -
        (1 - Polynomial.C (d : L)⁻¹ * (E_fixed.comp 1 - C_delta))
        = U - (Polynomial.C (d : L)⁻¹ * (d : Polynomial L)) * U -
          Polynomial.C (d : L)⁻¹ *
            ((∑ j ∈ (Finset.range (d + 1)).filter (2 ≤ ·), U ^ j * (Nat.choose d j : Polynomial L)) +
              (E_fixed.comp (1 + U) - E_fixed.comp 1)) := by ring
      _ = _ := by rw [hmul, one_mul]; ring
  rw [hdiff]
  apply hasGaussBound_neg
  have hsum1 : HasGaussBound v
      (∑ j ∈ (Finset.range (d + 1)).filter (2 ≤ ·), U ^ j * (Nat.choose d j : Polynomial L)) ρ' (2 * γ₁) := by
    apply hasGaussBound_sum; intro j hj
    have hj2 : 2 ≤ j := (Finset.mem_filter.mp hj).2
    have hUj := hasGaussBound_pow v hU_gb j
    have hch : HasGaussBound v ((Nat.choose d j : ℕ) : Polynomial L) ρ' 0 := by
      simpa [Polynomial.C_eq_natCast] using hasGaussBound_C v (hasValGe_natCast v p (Nat.choose d j))
    have hm := hasGaussBound_mul v hUj hch
    rw [add_zero] at hm
    have hj2r : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
    exact hasGaussBound_mono v (by nlinarith) hm
  have hE_diff : HasGaussBound v (E_fixed.comp (1 + U) - E_fixed.comp 1) ρ' (2 * γ₁) := by
    have hEq : E_fixed.comp (1 + U) - E_fixed.comp 1 =
        ∑ j ∈ E_fixed.support, Polynomial.C (E_fixed.coeff j) * ((1 + U) ^ j - 1) := by
      have h1 : E_fixed.comp (1 + U) =
          ∑ j ∈ E_fixed.support, Polynomial.C (E_fixed.coeff j) * (1 + U) ^ j := by
        conv_lhs => rw [E_fixed.as_sum_support]; rw [Polynomial.sum_comp]
        apply Finset.sum_congr rfl; intro j _
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp]
      have h2 : E_fixed.comp (1 : Polynomial L) =
          ∑ j ∈ E_fixed.support, Polynomial.C (E_fixed.coeff j) := by
        conv_lhs => rw [E_fixed.as_sum_support]; rw [Polynomial.sum_comp]
        apply Finset.sum_congr rfl; intro j _
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp, one_pow, mul_one]
      rw [h1, h2, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hEq]
    apply hasGaussBound_sum; intro j _
    rw [one_add_pow_sub_one' U j]
    have hinner : HasGaussBound v (∑ r ∈ (Finset.range (j + 1)).erase 0,
        U ^ r * (Nat.choose j r : Polynomial L)) ρ' γ₁ := by
      apply hasGaussBound_sum; intro r hr
      have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (Finset.mem_erase.mp hr).1
      have hUr := hasGaussBound_pow v hU_gb r
      have hch : HasGaussBound v ((Nat.choose j r : ℕ) : Polynomial L) ρ' 0 := by
        simpa [Polynomial.C_eq_natCast] using hasGaussBound_C v (hasValGe_natCast v p (Nat.choose j r))
      have hm := hasGaussBound_mul v hUr hch
      rw [add_zero] at hm
      have hr1r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      exact hasGaussBound_mono v (by nlinarith) hm
    have hm := hasGaussBound_C_mul v (hEf j) hinner
    exact hasGaussBound_mono v (by linarith) hm
  simpa using hasGaussBound_C_mul v hd_inv_ge0 (hasGaussBound_add v hsum1 hE_diff)

/-- **General Low-Order `(coeff 0, coeff 1)` Preservation & Exact `coeff 1` Approximation (Allowing `E_fixed ≠ 0`!):**
When `∀ j, HasValGe v (E_fixed.coeff j) γ_b`, `HasValGe v (C_delta.coeff 0) γ_b`, and
`HasValGe v (C_delta.coeff 1) M1` (`γ_b > 0`), then:
1. Every `U_k = W_k - 1` satisfies `HasValGe v (U_k.coeff 0) γ_b` and `HasValGe v (U_k.coeff 1) M1`;
2. Every `W_{k+1}` agrees with `W_1` at `coeff 1` up to `γ_b + M1` (strictly higher valuation than `M1`!)! -/
theorem chordNewtonPoly_coeff01_general
    {d : ℕ} (hd1 : 1 ≤ d) (hnd : ¬ p ∣ d)
    {E_fixed C_delta : Polynomial L} {γ_b M1 : ℝ} (hγ : 0 < γ_b)
    (hEf : ∀ j : ℕ, HasValGe v (E_fixed.coeff j) γ_b)
    (hC0 : HasValGe v (C_delta.coeff 0) γ_b)
    (hC1 : HasValGe v (C_delta.coeff 1) M1) :
    (∀ k : ℕ,
      HasValGe v ((chordNewtonPoly d E_fixed C_delta k - 1).coeff 0) γ_b ∧
      HasValGe v ((chordNewtonPoly d E_fixed C_delta k - 1).coeff 1) M1) ∧
    (∀ k : ℕ,
      HasValGe v ((chordNewtonPoly d E_fixed C_delta (k + 1) -
        chordNewtonPoly d E_fixed C_delta 1).coeff 1) (γ_b + M1)) := by
  have hd_ne : (d : L) ≠ 0 := fun hz => hnd ((CharP.cast_eq_zero_iff L p d).mp hz)
  have hd_inv_ge0 : HasValGe v (d : L)⁻¹ 0 := by
    right; rw [CoupledAS.addVal_inv v hd_ne, addVal_natCast_of_not_dvd v p hnd, neg_zero]
  have hpow01 : ∀ (U : Polynomial L), HasValGe v (U.coeff 0) γ_b → HasValGe v (U.coeff 1) M1 →
      ∀ j : ℕ, 1 ≤ j →
        HasValGe v ((U ^ j).coeff 0) γ_b ∧ HasValGe v ((U ^ j).coeff 1) M1 := by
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
          exact CoupledAS.hasValGe_mono v (by linarith) (CoupledAS.hasValGe_mul v ih0 hU0)
        · have hmul1 : (U ^ n * U).coeff 1 = (U ^ n).coeff 0 * U.coeff 1 + (U ^ n).coeff 1 * U.coeff 0 := by
            rw [Polynomial.coeff_mul]
            have hanti : (Finset.HasAntidiagonal.antidiagonal (1 : ℕ)) = {(0, 1), (1, 0)} := by decide
            rw [hanti, Finset.sum_pair (by decide)]
          rw [hmul1]
          exact CoupledAS.hasValGe_add v
            (CoupledAS.hasValGe_mono v (by linarith) (CoupledAS.hasValGe_mul v ih0 hU1))
            (CoupledAS.hasValGe_mono v (by linarith) (CoupledAS.hasValGe_mul v ih1 hU0))
  have hpow1_ge2 : ∀ (U : Polynomial L), HasValGe v (U.coeff 0) γ_b → HasValGe v (U.coeff 1) M1 →
      ∀ j : ℕ, 2 ≤ j → HasValGe v ((U ^ j).coeff 1) (γ_b + M1) := by
    intro U hU0 hU1 j hj
    have hj_eq : j = (j - 1) + 1 := by omega
    rw [hj_eq, pow_succ]
    obtain ⟨ih0, ih1⟩ := hpow01 U hU0 hU1 (j - 1) (by omega)
    have hmul1 : (U ^ (j - 1) * U).coeff 1 =
        (U ^ (j - 1)).coeff 0 * U.coeff 1 + (U ^ (j - 1)).coeff 1 * U.coeff 0 := by
      rw [Polynomial.coeff_mul]
      have hanti : (Finset.HasAntidiagonal.antidiagonal (1 : ℕ)) = {(0, 1), (1, 0)} := by decide
      rw [hanti, Finset.sum_pair (by decide)]
    rw [hmul1]
    exact CoupledAS.hasValGe_add v
      (CoupledAS.hasValGe_mul v ih0 hU1)
      (CoupledAS.hasValGe_mono v (by linarith) (CoupledAS.hasValGe_mul v ih1 hU0))
  have hEdiff01 : ∀ (U : Polynomial L), HasValGe v (U.coeff 0) γ_b → HasValGe v (U.coeff 1) M1 →
      HasValGe v ((E_fixed.comp (1 + U) - E_fixed.comp 1).coeff 0) γ_b ∧
      HasValGe v ((E_fixed.comp (1 + U) - E_fixed.comp 1).coeff 1) (γ_b + M1) := by
    intro U hU0 hU1
    have hEq : E_fixed.comp (1 + U) - E_fixed.comp 1 =
        ∑ j ∈ E_fixed.support, Polynomial.C (E_fixed.coeff j) * ((1 + U) ^ j - 1) := by
      have h1 : E_fixed.comp (1 + U) =
          ∑ j ∈ E_fixed.support, Polynomial.C (E_fixed.coeff j) * (1 + U) ^ j := by
        conv_lhs => rw [E_fixed.as_sum_support]; rw [Polynomial.sum_comp]
        apply Finset.sum_congr rfl; intro j _
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp]
      have h2 : E_fixed.comp (1 : Polynomial L) =
          ∑ j ∈ E_fixed.support, Polynomial.C (E_fixed.coeff j) := by
        conv_lhs => rw [E_fixed.as_sum_support]; rw [Polynomial.sum_comp]
        apply Finset.sum_congr rfl; intro j _
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp, one_pow, mul_one]
      rw [h1, h2, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hEq]
    constructor
    · rw [coeff_finset_sum]; apply hasValGe_sum; intro j _
      rw [Polynomial.coeff_C_mul, one_add_pow_sub_one' U j, coeff_finset_sum]
      have hinner : HasValGe v (∑ r ∈ (Finset.range (j + 1)).erase 0,
          (U ^ r * (Nat.choose j r : Polynomial L)).coeff 0) γ_b := by
        apply hasValGe_sum; intro r hr
        have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (Finset.mem_erase.mp hr).1
        rw [← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C]
        simpa using CoupledAS.hasValGe_mul v (hpow01 U hU0 hU1 r hr1).1 (hasValGe_natCast v p (Nat.choose j r))
      exact CoupledAS.hasValGe_mono v (by linarith) (CoupledAS.hasValGe_mul v (hEf j) hinner)
    · rw [coeff_finset_sum]; apply hasValGe_sum; intro j _
      rw [Polynomial.coeff_C_mul, one_add_pow_sub_one' U j, coeff_finset_sum]
      have hinner : HasValGe v (∑ r ∈ (Finset.range (j + 1)).erase 0,
          (U ^ r * (Nat.choose j r : Polynomial L)).coeff 1) M1 := by
        apply hasValGe_sum; intro r hr
        have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (Finset.mem_erase.mp hr).1
        rw [← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C]
        simpa using CoupledAS.hasValGe_mul v (hpow01 U hU0 hU1 r hr1).2 (hasValGe_natCast v p (Nat.choose j r))
      exact CoupledAS.hasValGe_mul v (hEf j) hinner
  have hE1_const : E_fixed.comp (1 : Polynomial L) = Polynomial.C (E_fixed.eval 1) := by
    rw [Polynomial.eval_eq_sum]
    conv_lhs => rw [E_fixed.as_sum_support]
    rw [Polynomial.sum_comp, Polynomial.sum, map_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, one_pow, mul_one, one_pow, mul_one]
  have hE1_0 : HasValGe v ((E_fixed.comp (1 : Polynomial L)).coeff 0) γ_b := by
    rw [hE1_const, Polynomial.coeff_C_zero, Polynomial.eval_eq_sum]
    apply hasValGe_sum; intro j _; dsimp only; rw [one_pow, mul_one]; exact hEf j
  have hE1_1 : (E_fixed.comp (1 : Polynomial L)).coeff 1 = 0 := by
    rw [hE1_const, Polynomial.coeff_C]; simp
  have hall : ∀ k : ℕ,
      HasValGe v ((chordNewtonPoly d E_fixed C_delta k - 1).coeff 0) γ_b ∧
      HasValGe v ((chordNewtonPoly d E_fixed C_delta k - 1).coeff 1) M1 := by
    intro k
    induction k with
    | zero => simp [chordNewtonPoly, hasValGe_zero]
    | succ k ih =>
      obtain ⟨ih0, ih1⟩ := ih
      set U := chordNewtonPoly d E_fixed C_delta k - 1
      have hstep : chordNewtonPoly d E_fixed C_delta (k + 1) - 1 =
          U - Polynomial.C (d : L)⁻¹ *
            (((1 + U) ^ d - 1) + (E_fixed.comp (1 + U) - E_fixed.comp 1) + E_fixed.comp 1 - C_delta) := by
        have hW : chordNewtonPoly d E_fixed C_delta k = 1 + U := by dsimp only [U]; ring
        simp only [chordNewtonPoly]; rw [hW]; ring
      rw [hstep, one_add_pow_sub_one' U d]
      have hsum0 : HasValGe v ((∑ j ∈ (Finset.range (d + 1)).erase 0,
          U ^ j * (Nat.choose d j : Polynomial L)).coeff 0) γ_b := by
        rw [coeff_finset_sum]; apply hasValGe_sum; intro j hj
        have hj1 : 1 ≤ j := Nat.pos_of_ne_zero (Finset.mem_erase.mp hj).1
        rw [← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C]
        simpa using CoupledAS.hasValGe_mul v (hpow01 U ih0 ih1 j hj1).1 (hasValGe_natCast v p (Nat.choose d j))
      have hsum1 : HasValGe v ((∑ j ∈ (Finset.range (d + 1)).erase 0,
          U ^ j * (Nat.choose d j : Polynomial L)).coeff 1) M1 := by
        rw [coeff_finset_sum]; apply hasValGe_sum; intro j hj
        have hj1 : 1 ≤ j := Nat.pos_of_ne_zero (Finset.mem_erase.mp hj).1
        rw [← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C]
        simpa using CoupledAS.hasValGe_mul v (hpow01 U ih0 ih1 j hj1).2 (hasValGe_natCast v p (Nat.choose d j))
      obtain ⟨hEd0, hEd1⟩ := hEdiff01 U ih0 ih1
      have hinner0 : HasValGe v
          ((∑ j ∈ (Finset.range (d + 1)).erase 0, U ^ j * (Nat.choose d j : Polynomial L) +
            (E_fixed.comp (1 + U) - E_fixed.comp 1) + E_fixed.comp 1 - C_delta).coeff 0) γ_b := by
        rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_add]
        exact CoupledAS.hasValGe_sub v
          (CoupledAS.hasValGe_add v (CoupledAS.hasValGe_add v hsum0 hEd0) hE1_0) hC0
      have hinner1 : HasValGe v
          ((∑ j ∈ (Finset.range (d + 1)).erase 0, U ^ j * (Nat.choose d j : Polynomial L) +
            (E_fixed.comp (1 + U) - E_fixed.comp 1) + E_fixed.comp 1 - C_delta).coeff 1) M1 := by
        rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_add, hE1_1, add_zero]
        exact CoupledAS.hasValGe_sub v
          (CoupledAS.hasValGe_add v hsum1 (CoupledAS.hasValGe_mono v (by linarith) hEd1)) hC1
      constructor
      · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        exact CoupledAS.hasValGe_sub v ih0 (by simpa using CoupledAS.hasValGe_mul v hd_inv_ge0 hinner0)
      · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        exact CoupledAS.hasValGe_sub v ih1 (by simpa using CoupledAS.hasValGe_mul v hd_inv_ge0 hinner1)
  refine ⟨hall, fun k => ?_⟩
  obtain ⟨hU0, hU1⟩ := hall k
  set U := chordNewtonPoly d E_fixed C_delta k - 1
  have hW_eq : chordNewtonPoly d E_fixed C_delta k = 1 + U := by dsimp only [U]; ring
  have hW1 : chordNewtonPoly d E_fixed C_delta 1 =
      1 - Polynomial.C (d : L)⁻¹ * (E_fixed.comp 1 - C_delta) := by simp [chordNewtonPoly]
  have hdiff : chordNewtonPoly d E_fixed C_delta (k + 1) - chordNewtonPoly d E_fixed C_delta 1 =
      -(Polynomial.C (d : L)⁻¹ *
        ((∑ j ∈ (Finset.range (d + 1)).filter (2 ≤ ·), U ^ j * (Nat.choose d j : Polynomial L)) +
          (E_fixed.comp (1 + U) - E_fixed.comp 1))) := by
    have hstep : chordNewtonPoly d E_fixed C_delta (k + 1) =
        (1 + U) - Polynomial.C (d : L)⁻¹ * ((1 + U) ^ d - 1 + E_fixed.comp (1 + U) - C_delta) := by
      simp [chordNewtonPoly, ← hW_eq]
    rw [hstep, hW1, add_pow_split_ge2' (1 : Polynomial L) U hd1]
    simp only [one_pow, mul_one]
    have hmul : Polynomial.C (d : L)⁻¹ * (d : Polynomial L) = 1 := by
      rw [← Polynomial.C_eq_natCast, ← map_mul, inv_mul_cancel₀ hd_ne, map_one]
    calc 1 + U - Polynomial.C (d : L)⁻¹ * (1 + (d : Polynomial L) * U +
          (∑ j ∈ (Finset.range (d + 1)).filter (2 ≤ ·), U ^ j * (Nat.choose d j : Polynomial L)) -
          1 + E_fixed.comp (1 + U) - C_delta) -
        (1 - Polynomial.C (d : L)⁻¹ * (E_fixed.comp 1 - C_delta))
        = U - (Polynomial.C (d : L)⁻¹ * (d : Polynomial L)) * U -
          Polynomial.C (d : L)⁻¹ *
            ((∑ j ∈ (Finset.range (d + 1)).filter (2 ≤ ·), U ^ j * (Nat.choose d j : Polynomial L)) +
              (E_fixed.comp (1 + U) - E_fixed.comp 1)) := by ring
      _ = _ := by rw [hmul, one_mul]; ring
  rw [hdiff, Polynomial.coeff_neg, Polynomial.coeff_C_mul, Polynomial.coeff_add]
  apply CoupledAS.hasValGe_neg
  have hsum_ge2 : HasValGe v ((∑ j ∈ (Finset.range (d + 1)).filter (2 ≤ ·),
      U ^ j * (Nat.choose d j : Polynomial L)).coeff 1) (γ_b + M1) := by
    rw [coeff_finset_sum]; apply hasValGe_sum; intro j hj
    have hj2 : 2 ≤ j := (Finset.mem_filter.mp hj).2
    rw [← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C]
    simpa using CoupledAS.hasValGe_mul v (hpow1_ge2 U hU0 hU1 j hj2) (hasValGe_natCast v p (Nat.choose d j))
  simpa using CoupledAS.hasValGe_mul v hd_inv_ge0
    (CoupledAS.hasValGe_add v hsum_ge2 (hEdiff01 U hU0 hU1).2)

/-- **PUBLIC CORE ENGINE (General Chord-Newton Curve Transfer With Exact Shell Witness &
`g₁(Z₀ W_K)` Collapse):**
Upgrade of Wave 5's `chord_newton_curve_transfer` that additionally provides:
1. Exact shell valuation of the witness: `x - x₀ ≠ 0 ∧ addVal v (x - x₀) = addVal v Z₀`;
2. Automatic polynomial collapse `IsCollapsedAt v p (g₁.comp (C Z₀ * W_K)) (addVal v u₀ + η)` for all `K ≥ K₀`! -/
theorem chord_newton_general_transfer [PerfectRing L p]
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
    (∀ j : ℕ, HasValGe v (E_fixed.coeff j) γ_dom) ∧
    HasGaussBound v C_delta (addVal v u₀ + η) γ₁ ∧
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      let W_K := chordNewtonPoly d E_fixed C_delta K
      let Z_K := Polynomial.C Z₀ * W_K
      let z1_poly := Polynomial.C z₁α + Polynomial.C (a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d
      let Q : Fin (m_r + q) → Polynomial L :=
        Fin.append
          (fun i => z1_poly * (shiftPoly (f₂ i) x₀).comp Z_K + (shiftPoly (f₃ i) x₀).comp Z_K)
          (fun j => (shiftPoly (haux j) x₀).comp Z_K)
      IsCollapsedAt v p (g₁.comp Z_K) (addVal v u₀ + η) ∧
      (collapsedSubspace v p Q (addVal v u₀ + η) = ⊥ →
        ∀ (β : Fin m_r → L) (γ_t : Fin q → L),
          ∃ x z₁ : L, HasValGt v (x - x₀) r ∧
            x - x₀ ≠ 0 ∧ addVal v (x - x₀) = addVal v Z₀ ∧
            wp p z₁ = f₁.eval x - α ∧
            (∀ i : Fin m_r, ASEq p (z₁ * (f₂ i).eval x + (f₃ i).eval x) (β i)) ∧
            (∀ j : Fin q, ASEq p ((haux j).eval x) (γ_t j))) := by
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
  have hγS_pos : 0 < -(p - 1 : ℝ) * addVal v S₀ / (p : ℝ) := div_pos (by nlinarith) hp_pos
  have hγ₁_pos : 0 < γ₁ := lt_min (lt_min hγ_dom hγ_α) (lt_min hγS_pos (by nlinarith))
  have hγ₁_dom : γ₁ ≤ γ_dom := le_trans (min_le_left _ _) (min_le_left _ _)
  have hγ₁_α : γ₁ ≤ γ_α := le_trans (min_le_left _ _) (min_le_right _ _)
  have hγ₁_S : γ₁ ≤ -(p - 1 : ℝ) * addVal v S₀ / (p : ℝ) :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hγ₁_pη : γ₁ ≤ (p : ℝ) * η := le_trans (min_le_right _ _) (min_le_right _ _)
  set ρ' : ℝ := addVal v u₀ + η
  have hEf_dom : ∀ j : ℕ, HasValGe v (E_fixed.coeff j) γ_dom := by
    intro j
    dsimp only [E_fixed]
    rw [coeff_finset_sum]
    apply hasValGe_sum
    intro k hk
    rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    split_ifs with hkj
    · have ⟨_, hk1, hkd⟩ := Finset.mem_filter.mp hk
      have hgk := hdom k hk1 hkd
      have hzk : HasValGe v (Z₀ ^ k) ((k : ℝ) * addVal v Z₀) :=
        Or.inr (le_of_eq (addVal_pow v hZ₀_ne k).symm)
      have hSinv : HasValGe v S₀⁻¹ (-addVal v S₀) :=
        Or.inr (le_of_eq (CoupledAS.addVal_inv v hS₀_ne).symm)
      have hm := CoupledAS.hasValGe_mul v hSinv (CoupledAS.hasValGe_mul v hgk hzk)
      exact CoupledAS.hasValGe_mono v (by rw [hS₀_val]; linarith) hm
    · exact hasValGe_zero v _
  have hEf_ge : ∀ j : ℕ, HasValGe v (E_fixed.coeff j) γ₁ :=
    fun j => CoupledAS.hasValGe_mono v hγ₁_dom (hEf_dom j)
  have hC_gb : HasGaussBound v C_delta ρ' γ₁ := by
    dsimp only [C_delta]
    have h1 : HasGaussBound v (Polynomial.C (S₀⁻¹ * (wp p z₁α + (α - g₁.coeff 0)))) ρ' γ₁ := by
      apply hasGaussBound_C
      have hSinv : HasValGe v S₀⁻¹ (-addVal v S₀) :=
        Or.inr (le_of_eq (CoupledAS.addVal_inv v hS₀_ne).symm)
      have hm := CoupledAS.hasValGe_mul v hSinv hresα
      exact CoupledAS.hasValGe_mono v (by linarith) hm
    have h2 : HasGaussBound v ((1 + Polynomial.C (u₀⁻¹ ^ p) * Polynomial.X ^ p) ^ d - 1) ρ' γ₁ := by
      rw [one_add_pow_sub_one' _ d]
      apply hasGaussBound_sum; intro k hk
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (Finset.mem_erase.mp hk).1
      have hbase : HasGaussBound v (Polynomial.C (u₀⁻¹ ^ p) * Polynomial.X ^ p) ρ' ((p : ℝ) * η) := by
        have hup : HasValGe v (u₀⁻¹ ^ p) (-(p : ℝ) * addVal v u₀) := by
          right; rw [addVal_pow v (inv_ne_zero hu₀) p, CoupledAS.addVal_inv v hu₀]; linarith
        have hXp : HasGaussBound v ((Polynomial.X : Polynomial L) ^ p) ρ' ((p : ℝ) * ρ') :=
          hasGaussBound_pow v (hasGaussBound_X v ρ') p
        have hm := hasGaussBound_C_mul v hup hXp
        exact hasGaussBound_mono v (by dsimp only [ρ']; ring_nf; exact le_rfl) hm
      have hpow := hasGaussBound_pow v hbase k
      have hch : HasGaussBound v ((Nat.choose d k : ℕ) : Polynomial L) ρ' 0 := by
        simpa [Polynomial.C_eq_natCast] using hasGaussBound_C v (hasValGe_natCast v p (Nat.choose d k))
      have hm := hasGaussBound_mul v hpow hch
      rw [add_zero] at hm
      have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hpη_pos : 0 < (p : ℝ) * η := by positivity
      exact hasGaussBound_mono v (by nlinarith) hm
    have h3 : HasGaussBound v (Polynomial.C (S₀⁻¹ * a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d) ρ' γ₁ := by
      have huX : HasGaussBound v (Polynomial.C u₀ + Polynomial.X) ρ' (addVal v u₀) :=
        hasGaussBound_add v (hasGaussBound_C v (Or.inr le_rfl))
          (hasGaussBound_mono v (by dsimp only [ρ']; linarith) (hasGaussBound_X v ρ'))
      have hc_ge : HasValGe v (S₀⁻¹ * a_d ^ e) (-addVal v S₀ + (e : ℝ) * addVal v a_d) := by
        right; rw [addVal_mul v (inv_ne_zero hS₀_ne) (pow_ne_zero e ha_ne),
          CoupledAS.addVal_inv v hS₀_ne, addVal_pow v ha_ne e]
      have hm := hasGaussBound_C_mul v hc_ge (hasGaussBound_pow v huX d)
      have hval_eq : (-addVal v S₀ + (e : ℝ) * addVal v a_d) + (d : ℝ) * addVal v u₀ =
          -(p - 1 : ℝ) * addVal v S₀ / (p : ℝ) := by
        have h1' : (e : ℝ) * addVal v a_d + (d : ℝ) * addVal v u₀ = addVal v S₀ / (p : ℝ) := by
          rw [← haeu_val, addVal_mul v (pow_ne_zero e ha_ne) (pow_ne_zero d hu₀),
            addVal_pow v ha_ne e, addVal_pow v hu₀ d]
        have : -addVal v S₀ + addVal v S₀ / (p : ℝ) = -(p - 1 : ℝ) * addVal v S₀ / (p : ℝ) := by
          field_simp; ring
        linarith
      rw [hval_eq] at hm
      exact hasGaussBound_mono v hγ₁_S hm
    exact hasGaussBound_sub v (hasGaussBound_add v h1 h2) h3
  refine ⟨hγ₁_pos, hEf_dom, hC_gb, ?_⟩
  -- Uniform lower bounds for Lipschitz error of `(f₂, f₃, haux)` on `v(W) ≥ 0`!
  have hM2 : ∀ i : Fin m_r, ∃ M : ℝ, ∀ j : ℕ, HasValGe v ((shiftPoly (f₂ i) x₀).coeff j * Z₀ ^ j) M := by
    intro i; let s2 := (shiftPoly (f₂ i) x₀).support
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
    intro i; let s3 := (shiftPoly (f₃ i) x₀).support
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
    intro j; let sh := (shiftPoly (haux j) x₀).support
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
  let Mz1 : ℝ := min (if z₁α = 0 then 0 else addVal v z₁α) (addVal v S₀ / (p : ℝ))
  let C_all : ℝ :=
    min (min (Finset.univ.fold min 0 (fun i : Fin m_r => min (Mz1 + M2 i) (M3 i)))
             (Finset.univ.fold min 0 (fun j : Fin q => Mh j)))
        (addVal v S₀)
  have hC_all_2 (i : Fin m_r) : C_all ≤ Mz1 + M2 i :=
    le_trans (min_le_left _ _) (le_trans (min_le_left _ _)
      (le_trans (fold_min_le_of_mem' Finset.univ 0 _ (Finset.mem_univ i)) (min_le_left _ _)))
  have hC_all_3 (i : Fin m_r) : C_all ≤ M3 i :=
    le_trans (min_le_left _ _) (le_trans (min_le_left _ _)
      (le_trans (fold_min_le_of_mem' Finset.univ 0 _ (Finset.mem_univ i)) (min_le_right _ _)))
  have hC_all_h (j : Fin q) : C_all ≤ Mh j :=
    le_trans (min_le_left _ _) (le_trans (min_le_right _ _)
      (fold_min_le_of_mem' Finset.univ 0 _ (Finset.mem_univ j)))
  have hC_all_S0 : C_all ≤ addVal v S₀ := min_le_right _ _
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((-C_all) / γ₁)
  refine ⟨K₀, fun K hKK₀ => ?_⟩
  intro W_K Z_K z1_poly Q
  have hprec_pos : 0 < C_all + ((K + 1 : ℕ) : ℝ) * γ₁ := by
    have h1 : -C_all < (K₀ : ℝ) * γ₁ := (div_lt_iff₀ hγ₁_pos).mp hK₀
    have h2 : (K₀ : ℝ) < ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K₀ < K + 1)
    nlinarith
  constructor
  · -- Part 1: `IsCollapsedAt v p (g₁.comp Z_K) ρ'`!
    have hres_gb := chordNewtonPoly_residual_gaussBound v p hd1 hnd hγ₁_pos hEf_ge hC_gb K
    have hg1_poly_eq : g₁.comp Z_K =
        Polynomial.C α + wp p z1_poly +
          Polynomial.C S₀ * (W_K ^ d - 1 + E_fixed.comp W_K - C_delta) := by
      have hg1_split : g₁.comp Z_K =
          Polynomial.C (g₁.coeff 0) + Polynomial.C S₀ * W_K ^ d + Polynomial.C S₀ * E_fixed.comp W_K := by
        have hcomp : g₁.comp Z_K =
            ∑ j ∈ g₁.support, Polynomial.C (g₁.coeff j * Z₀ ^ j) * W_K ^ j := by
          conv_lhs => rw [g₁.as_sum_support]; rw [Polynomial.sum_comp]
          apply Finset.sum_congr rfl; intro j _
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
            Polynomial.pow_comp, Polynomial.X_comp]
          dsimp only [Z_K]; rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul]
        have hEf_comp : Polynomial.C S₀ * E_fixed.comp W_K =
            ∑ j ∈ g₁.support.filter (fun j => 1 ≤ j ∧ j ≠ d),
              Polynomial.C (g₁.coeff j * Z₀ ^ j) * W_K ^ j := by
          dsimp only [E_fixed]
          rw [Polynomial.sum_comp, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
            Polynomial.pow_comp, Polynomial.X_comp, ← mul_assoc, ← map_mul,
            ← mul_assoc, mul_inv_cancel₀ hS₀_ne, one_mul]
        rw [hcomp, hEf_comp]
        have hd_mem : d ∈ g₁.support := Polynomial.mem_support_iff.mpr ha_ne
        by_cases h0_mem : (0 : ℕ) ∈ g₁.support
        · rw [← Finset.add_sum_erase _ _ h0_mem]
          have hd_mem' : d ∈ g₁.support.erase 0 := Finset.mem_erase.mpr ⟨by omega, hd_mem⟩
          rw [← Finset.add_sum_erase _ _ hd_mem']
          have hfilt : (g₁.support.erase 0).erase d = g₁.support.filter (fun j => 1 ≤ j ∧ j ≠ d) := by
            ext j; simp only [Finset.mem_erase, Finset.mem_filter]
            exact ⟨fun ⟨hjd, hj0, hjS⟩ => ⟨hjS, by omega, hjd⟩,
                   fun ⟨hjS, hj1, hjd⟩ => ⟨hjd, by omega, hjS⟩⟩
          rw [hfilt, pow_zero, mul_one]; dsimp only [S₀]; ring
        · have hc0 : g₁.coeff 0 = 0 := by simpa [Polynomial.mem_support_iff] using h0_mem
          rw [← Finset.add_sum_erase _ _ hd_mem]
          have hfilt : g₁.support.erase d = g₁.support.filter (fun j => 1 ≤ j ∧ j ≠ d) := by
            ext j; simp only [Finset.mem_erase, Finset.mem_filter]
            constructor
            · rintro ⟨hjd, hjS⟩; exact ⟨hjS, by have : j ≠ 0 := fun h0 => h0_mem (h0 ▸ hjS); omega, hjd⟩
            · rintro ⟨hjS, _, hjd⟩; exact ⟨hjd, hjS⟩
          rw [hfilt, hc0, map_zero, zero_add]
      have hwp_poly : wp p z1_poly =
          Polynomial.C (wp p z₁α) + Polynomial.C S₀ * (1 + Polynomial.C (u₀⁻¹ ^ p) * Polynomial.X ^ p) ^ d -
            Polynomial.C (a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d := by
        dsimp only [z1_poly]
        rw [wp_add]
        have hCwp : wp p (Polynomial.C z₁α) = Polynomial.C (wp p z₁α) := by
          unfold wp; rw [← map_pow, ← map_sub]
        rw [hCwp]
        unfold wp
        have hpow_d : (Polynomial.C (a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d) ^ p =
            Polynomial.C S₀ * (1 + Polynomial.C (u₀⁻¹ ^ p) * Polynomial.X ^ p) ^ d := by
          have hu_fac : (Polynomial.C u₀ + Polynomial.X) ^ p =
              Polynomial.C (u₀ ^ p) * (1 + Polynomial.C (u₀⁻¹ ^ p) * Polynomial.X ^ p) := by
            rw [add_pow_char, mul_add, mul_one, ← map_pow, ← mul_assoc, ← map_mul,
              ← mul_pow, mul_inv_cancel₀ hu₀, one_pow, map_one, one_mul]
          calc (Polynomial.C (a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d) ^ p
              = (Polynomial.C (a_d ^ e)) ^ p * ((Polynomial.C u₀ + Polynomial.X) ^ p) ^ d := by
                  rw [mul_pow]; congr 1; rw [← pow_mul, mul_comm d p, pow_mul]
            _ = (Polynomial.C (a_d ^ e)) ^ p * (Polynomial.C (u₀ ^ p)) ^ d *
                  (1 + Polynomial.C (u₀⁻¹ ^ p) * Polynomial.X ^ p) ^ d := by
                  rw [hu_fac, mul_pow, mul_assoc]
            _ = Polynomial.C ((a_d ^ e * u₀ ^ d) ^ p) *
                  (1 + Polynomial.C (u₀⁻¹ ^ p) * Polynomial.X ^ p) ^ d := by
                  congr 1
                  rw [← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_mul]
                  congr 1
                  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm p d]
            _ = Polynomial.C S₀ * (1 + Polynomial.C (u₀⁻¹ ^ p) * Polynomial.X ^ p) ^ d := by
                  rw [hS₀_pow]
        rw [hpow_d]; ring
      have hSC : Polynomial.C S₀ * C_delta =
          Polynomial.C (wp p z₁α + (α - g₁.coeff 0)) +
          Polynomial.C S₀ * ((1 + Polynomial.C (u₀⁻¹ ^ p) * Polynomial.X ^ p) ^ d - 1) -
          Polynomial.C (a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d := by
        dsimp only [C_delta]
        rw [mul_sub, mul_add, ← map_mul, ← mul_assoc, mul_inv_cancel₀ hS₀_ne, one_mul,
          ← mul_assoc, ← map_mul, ← mul_assoc, mul_inv_cancel₀ hS₀_ne, one_mul]
      have hCsplit : Polynomial.C (wp p z₁α + (α - g₁.coeff 0)) =
          Polynomial.C (wp p z₁α) + Polynomial.C α - Polynomial.C (g₁.coeff 0) := by
        rw [map_add, map_sub]; ring
      rw [hg1_split, hwp_poly]
      linear_combination hSC + hCsplit
    rw [hg1_poly_eq]
    have hwp_col : IsCollapsedAt v p (Polynomial.C α + wp p z1_poly) ρ' := by
      have hsplit_wp : Polynomial.C α + wp p z1_poly =
          Polynomial.C (α + wp p (z1_poly.coeff 0)) + wp p (z1_poly - Polynomial.C (z1_poly.coeff 0)) := by
        have : wp p (Polynomial.C (z1_poly.coeff 0)) = Polynomial.C (wp p (z1_poly.coeff 0)) := by
          unfold wp; rw [← map_pow, ← map_sub]
        rw [wp_sub, this, map_add]; ring
      rw [hsplit_wp]
      intro j hj1 hndj
      have hC0 : asReduce p (Polynomial.C (α + wp p (z1_poly.coeff 0))) =
          Polynomial.C (α + wp p (z1_poly.coeff 0)) := by
        rw [← Polynomial.monomial_zero_left, asReduce_monomial, splitP_zero, frobInv_zero]
      have hwp0 : asReduce p (wp p (z1_poly - Polynomial.C (z1_poly.coeff 0))) = 0 :=
        asReduce_wp_eq_zero_of_coeff_zero p _ (by simp)
      rw [asReduce_add, hC0, hwp0, add_zero, Polynomial.coeff_C,
        ite_eq_right_iff.mpr (by omega)]
      exact hasValGe_zero v _
    have hrem_col : IsCollapsedAt v p (Polynomial.C S₀ * (W_K ^ d - 1 + E_fixed.comp W_K - C_delta)) ρ' := by
      apply isCollapsedAt_of_all_coeffs v p
      intro n _
      have hm := hasGaussBound_C_mul v (Or.inr le_rfl : HasValGe v S₀ (addVal v S₀)) hres_gb n
      exact CoupledAS.hasValGe_mono v (by linarith) hm
    exact isCollapsedAt_add v p hwp_col hrem_col
  · -- Part 2: Curve-to-Polynomial Surjectivity Transfer With Exact Shell Valuation!
    intro hbot β γ_t
    have hbot_sh : collapsedSubspace v p (fun k => shiftPoly (Q k) 0) ρ' = ⊥ := by
      have hsh : (fun k : Fin (m_r + q) => shiftPoly (Q k) 0) = Q := by
        funext k; unfold shiftPoly; simp
      rwa [hsh]
    obtain ⟨δ, hδ_gt, hδ_sol⟩ :=
      nonresonant_coupled_AS_surjective v p hHensel hNontriv Q 0 ρ' hbot_sh (Fin.append β γ_t)
    rw [sub_zero] at hδ_gt
    have hCδ_ge : HasValGe v (C_delta.eval δ) γ₁ := by
      rw [Polynomial.eval_eq_sum]; apply hasValGe_sum; intro n _
      have hm := CoupledAS.hasValGe_mul v (hC_gb n) (CoupledAS.hasValGe_pow v (hasValGt_imp_hasValGe v hδ_gt) n)
      exact CoupledAS.hasValGe_mono v (by ring_nf; exact le_rfl) hm
    let E_δ : Polynomial L := E_fixed - Polynomial.C (C_delta.eval δ)
    have hEδ_ge : ∀ j : ℕ, HasValGe v (E_δ.coeff j) γ₁ := by
      intro j; dsimp only [E_δ]; rw [Polynomial.coeff_sub, Polynomial.coeff_C]
      split_ifs
      · exact CoupledAS.hasValGe_sub v (hEf_ge j) hCδ_ge
      · simpa using hEf_ge j
    obtain ⟨w, hw_root', hw1⟩ :=
      hensel_root_of_pow_d_sub_one_add v p hHenselRoot hd1 hnd hγ₁_pos hEδ_ge
    have hw_root : w ^ d - 1 + E_fixed.eval w - C_delta.eval δ = 0 := by
      have : E_δ.eval w = E_fixed.eval w - C_delta.eval δ := by simp [E_δ]
      rw [this] at hw_root'; linear_combination hw_root'
    have herr_W : HasValGe v (W_K.eval δ - w) (((K + 1 : ℕ) : ℝ) * γ₁) :=
      chord_newton_uniform_contraction v p hd1 hnd hγ₁_pos hEf_ge hw_root hw1 K
    have hW_K_ge0 : HasValGe v (W_K.eval δ) 0 := by
      have hgb := chordNewtonPoly_sub_one_gaussBound v p hnd hγ₁_pos hEf_ge hC_gb K
      have hsub : HasValGe v ((W_K - 1).eval δ) γ₁ := by
        rw [Polynomial.eval_eq_sum]; apply hasValGe_sum; intro n _
        have hm := CoupledAS.hasValGe_mul v (hgb n) (CoupledAS.hasValGe_pow v (hasValGt_imp_hasValGe v hδ_gt) n)
        exact CoupledAS.hasValGe_mono v (by ring_nf; exact le_rfl) hm
      have heq : W_K.eval δ = 1 + (W_K - 1).eval δ := by simp
      rw [heq]
      exact CoupledAS.hasValGe_add v (Or.inr (le_of_eq (addVal_one v).symm))
        (CoupledAS.hasValGe_mono v hγ₁_pos.le hsub)
    have hw_unit : w ≠ 0 ∧ addVal v w = 0 := by
      have hrew : w = 1 + (w - 1) := by ring
      have hw1_gt : HasValGt v (w - 1) (addVal v (1 : L)) := by
        rw [addVal_one]; exact hasValGe_imp_hasValGt v hγ₁_pos hw1
      have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v one_ne_zero hw1_gt
      rw [← hrew] at hne hval
      exact ⟨hne, hval.trans (addVal_one v)⟩
    have hw_ge0 : HasValGe v w 0 := Or.inr (le_of_eq hw_unit.2.symm)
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
    have hx_sub : x - x₀ = Z₀ * w := by dsimp only [x]; ring
    have hx_ne : x - x₀ ≠ 0 := by rw [hx_sub]; exact mul_ne_zero hZ₀_ne hw_unit.1
    have hx_val : addVal v (x - x₀) = addVal v Z₀ := by
      rw [hx_sub, addVal_mul v hZ₀_ne hw_unit.1, hw_unit.2, add_zero]
    refine ⟨x, z₁, Or.inr (by rwa [hx_val]), hx_ne, hx_val, ?_, ?_, ?_⟩
    · -- `wp p z₁ = f₁.eval x - α`
      have hwp_z1 : wp p z₁ = wp p z₁α + S₀ * (1 + (u₀⁻¹ ^ p) * δ ^ p) ^ d - a_d ^ e * (u₀ + δ) ^ d := by
        dsimp only [z₁]; rw [wp_add]; unfold wp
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
          dsimp only [E_fixed]; change S₀ * (Polynomial.evalRingHom w) _ = _
          rw [map_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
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
          rw [hfilt, pow_zero, mul_one, mul_pow]; dsimp only [S₀]; ring
        · have hc0 : g₁.coeff 0 = 0 := by simpa [Polynomial.mem_support_iff] using h0_mem
          rw [← Finset.add_sum_erase _ _ hd_mem]
          have hfilt : g₁.support.erase d = g₁.support.filter (fun j => 1 ≤ j ∧ j ≠ d) := by
            ext j; simp only [Finset.mem_erase, Finset.mem_filter]
            constructor
            · rintro ⟨hjd, hjS⟩; exact ⟨hjS, by have : j ≠ 0 := fun h0 => h0_mem (h0 ▸ hjS); omega, hjd⟩
            · rintro ⟨hjS, _, hjd⟩; exact ⟨hjd, hjS⟩
          rw [hfilt, hc0, zero_add, mul_pow]; dsimp only [S₀]; ring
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
        rw [hrew]; apply inWP_neg p; apply hHensel; rw [val_lt_one_iff_hasValGt_zero]
        have hd2 := hasValGe_eval_scale_sub' v (shiftPoly (f₂ i) x₀) Z₀ (M2 i) (hM2_spec i) hW_K_ge0 hw_ge0 herr_W
        have hd3 := hasValGe_eval_scale_sub' v (shiftPoly (f₃ i) x₀) Z₀ (M3 i) (hM3_spec i) hW_K_ge0 hw_ge0 herr_W
        have h2' : HasValGe v _ (C_all + ((K + 1 : ℕ) : ℝ) * γ₁) :=
          CoupledAS.hasValGe_mono v (by linarith [hC_all_2 i]) (CoupledAS.hasValGe_mul v hz₁_ge hd2)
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
        rw [hrew]; apply inWP_neg p; apply hHensel; rw [val_lt_one_iff_hasValGt_zero]
        have hdh := hasValGe_eval_scale_sub' v (shiftPoly (haux j) x₀) Z₀ (Mh j) (hMh_spec j) hW_K_ge0 hw_ge0 herr_W
        have hdh' : HasValGe v _ (C_all + ((K + 1 : ℕ) : ℝ) * γ₁) :=
          CoupledAS.hasValGe_mono v (by linarith [hC_all_h j]) hdh
        exact hasValGt_zero_of_hasValGe_pos v hprec_pos hdh'
      exact asEq_trans p hdiff_as hsol_j

end ChordNewtonEngineGeneral

section Target2AUncollapsedAndDichotomy

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p]

/-- **Helper: Exact Two-Term Approximation of `(asReduce p (h.comp (C Z₀ * W_K))).coeff 1`:**
For any polynomial `h` strictly dominated on the shell `Z₀` by `b_s Z^s` (`1 ≤ s`, `¬ p ∣ s`,
`ν₂ = addVal v b_s + s * addVal v Z₀ < 0`) with gap `γ_h > 0`, and any Chord-Newton iterate
`W_K` (`1 ≤ K`) for `(E_fixed, C_delta)` with `γ₁ = p * η ≤ γ_b`:
the reduced linear coefficient `(asReduce p (h.comp (C Z₀ * W_K))).coeff 1` equals `T₁ + Tp`
up to a remainder of valuation strictly greater than `min (ν₂ + γ_S - addVal v u₀) (ν₂ / p - addVal v u₀)`,
where:
- `T₁ = -(s * b_s * Z₀^s * S₀⁻¹ * a_d^e * u₀^(d-1))` (exact valuation `ν₂ + γ_S - addVal v u₀`),
- `Tp = frobInv p 1 (s * b_s * Z₀^s) * u₀⁻¹` (exact valuation `ν₂ / p - addVal v u₀`)! -/
theorem eval_poly_on_chordNewton_coeff1_approx [PerfectRing L p]
    {d e s K : ℕ} (hd1 : 1 ≤ d) (hnd : ¬ p ∣ d) (hs1 : 1 ≤ s) (hns : ¬ p ∣ s) (hK1 : 1 ≤ K)
    {a_d u₀ Z₀ S₀ c_α : L} (ha_ne : a_d ≠ 0) (hu₀ : u₀ ≠ 0) (hZ₀_ne : Z₀ ≠ 0) (hS₀_ne : S₀ ≠ 0)
    (hS₀_neg : addVal v S₀ < 0)
    (haeu_val : addVal v (a_d ^ e * u₀ ^ d) = addVal v S₀ / (p : ℝ))
    {E_fixed C_delta : Polynomial L}
    (hC_eq : C_delta = Polynomial.C c_α + ((1 + Polynomial.C (u₀⁻¹ ^ p) * Polynomial.X ^ p) ^ d - 1) -
      Polynomial.C (S₀⁻¹ * a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d)
    {γ_dom γ_α η γ₁ : ℝ} (hγ_dom : 0 < γ_dom) (hγ_α : 0 < γ_α) (hη_pos : 0 < η)
    (hEf : ∀ j : ℕ, HasValGe v (E_fixed.coeff j) γ_dom)
    (hcα : HasValGe v c_α γ_α)
    (hγ₁_eq : γ₁ = (p : ℝ) * η)
    (hγ₁_le_b : γ₁ ≤ min (min γ_dom γ_α) (-(p - 1 : ℝ) * addVal v S₀ / (p : ℝ)))
    (hC_gb : HasGaussBound v C_delta (addVal v u₀ + η) γ₁)
    {h : Polynomial L} (hb_ne : h.coeff s ≠ 0)
    (hν₂_neg : addVal v (h.coeff s) + (s : ℝ) * addVal v Z₀ < 0)
    {γ_h : ℝ} (hγ_h : 0 < γ_h)
    (hdom_h : ∀ j : ℕ, 1 ≤ j → j ≠ s →
      HasValGe v (h.coeff j * Z₀ ^ j) (addVal v (h.coeff s) + (s : ℝ) * addVal v Z₀ + γ_h))
    (hη_gap : η < ((p : ℝ) - 1) * (-(addVal v (h.coeff s) + (s : ℝ) * addVal v Z₀)) / ((p : ℝ) ^ 2)) :
    let W_K := chordNewtonPoly d E_fixed C_delta K
    let P := h.comp (Polynomial.C Z₀ * W_K)
    let ν₂ := addVal v (h.coeff s) + (s : ℝ) * addVal v Z₀
    let γ_S := -(p - 1 : ℝ) * addVal v S₀ / (p : ℝ)
    let T₁ := -((s : L) * h.coeff s * Z₀ ^ s * (S₀⁻¹ * a_d ^ e * u₀ ^ (d - 1)))
    let Tp := frobInv p 1 ((s : L) * h.coeff s * Z₀ ^ s) * u₀⁻¹
    HasValGt v ((asReduce p P).coeff 1 - (T₁ + Tp))
      (min (ν₂ + γ_S - addVal v u₀) (ν₂ / (p : ℝ) - addVal v u₀)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hd_ne : (d : L) ≠ 0 := fun hz => hnd ((CharP.cast_eq_zero_iff L p d).mp hz)
  have hs_ne : (s : L) ≠ 0 := fun hz => hns ((CharP.cast_eq_zero_iff L p s).mp hz)
  have hd_inv_ge0 : HasValGe v (d : L)⁻¹ 0 := by
    right; rw [CoupledAS.addVal_inv v hd_ne, addVal_natCast_of_not_dvd v p hnd, neg_zero]
  intro W_K P ν₂ γ_S T₁ Tp
  have hγS_pos : 0 < γ_S := div_pos (by nlinarith) hp_pos
  set γ_b : ℝ := min (min γ_dom γ_α) γ_S
  have hγb_pos : 0 < γ_b := lt_min (lt_min hγ_dom hγ_α) hγS_pos
  have hγ₁_pos : 0 < γ₁ := by rw [hγ₁_eq]; exact mul_pos hp_pos hη_pos
  have hγ₁_le_dom : γ₁ ≤ γ_dom := le_trans hγ₁_le_b (le_trans (min_le_left _ _) (min_le_left _ _))
  have hEf1 : ∀ j : ℕ, HasValGe v (E_fixed.coeff j) γ₁ :=
    fun j => CoupledAS.hasValGe_mono v hγ₁_le_dom (hEf j)
  have hEf_b : ∀ j : ℕ, HasValGe v (E_fixed.coeff j) γ_b :=
    fun j => CoupledAS.hasValGe_mono v (le_trans (min_le_left _ _) (min_le_left _ _)) (hEf j)
  set ρ' : ℝ := addVal v u₀ + η
  set U := W_K - 1
  have hW_eq : W_K = 1 + U := by dsimp only [U]; ring
  have hU_gb : HasGaussBound v U ρ' γ₁ :=
    chordNewtonPoly_sub_one_gaussBound v p hnd hγ₁_pos hEf1 hC_gb K
  -- Step 1: Gauss bound for `A_poly := C (S₀⁻¹ * a_d^e) * (C u₀ + X)^d` at `addVal v u₀`!
  set A_poly : Polynomial L := Polynomial.C (S₀⁻¹ * a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d
  have hA_gb0 : HasGaussBound v A_poly (addVal v u₀) γ_S := by
    have huX : HasGaussBound v (Polynomial.C u₀ + Polynomial.X) (addVal v u₀) (addVal v u₀) :=
      hasGaussBound_add v (hasGaussBound_C v (Or.inr le_rfl)) (hasGaussBound_X v (addVal v u₀))
    have hc_ge : HasValGe v (S₀⁻¹ * a_d ^ e) (-addVal v S₀ + (e : ℝ) * addVal v a_d) := by
      right; rw [addVal_mul v (inv_ne_zero hS₀_ne) (pow_ne_zero e ha_ne),
        CoupledAS.addVal_inv v hS₀_ne, addVal_pow v ha_ne e]
    have hm := hasGaussBound_C_mul v hc_ge (hasGaussBound_pow v huX d)
    have hval : (-addVal v S₀ + (e : ℝ) * addVal v a_d) + (d : ℝ) * addVal v u₀ = γ_S := by
      have h1 : (e : ℝ) * addVal v a_d + (d : ℝ) * addVal v u₀ = addVal v S₀ / (p : ℝ) := by
        rw [← addVal_pow v ha_ne e, ← addVal_pow v hu₀ d,
          ← addVal_mul v (pow_ne_zero e ha_ne) (pow_ne_zero d hu₀), haeu_val]
      dsimp only [γ_S]
      have hmul : (-addVal v S₀ + addVal v S₀ / (p : ℝ)) * (p : ℝ) = -((p : ℝ) - 1) * addVal v S₀ := by
        rw [add_mul, div_mul_cancel₀ _ hp_pos.ne']; ring
      linarith [eq_div_of_mul_eq hp_pos.ne' hmul]
    rwa [hval] at hm
  -- Step 2: Exact `coeff 0`, `coeff 1`, `coeff p` of `C_delta` and `W_K`!
  have hPpow_lt : ∀ n : ℕ, n < p →
      (((1 + Polynomial.C (u₀⁻¹ ^ p) * Polynomial.X ^ p) ^ d - 1).coeff n) = 0 := by
    intro n hnp
    rw [one_add_pow_sub_one', coeff_finset_sum]
    apply Finset.sum_eq_zero; intro j hj
    have hj1 : 1 ≤ j := Nat.pos_of_ne_zero (Finset.mem_erase.mp hj).1
    rw [mul_pow, ← Polynomial.C_pow, ← pow_mul, ← pow_mul, ← Polynomial.C_eq_natCast, mul_assoc,
      mul_comm (Polynomial.X ^ _), ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr (fun _ => by have : p ≤ p * j := Nat.le_mul_of_pos_right p hj1; omega),
      mul_zero]
  have hA1 : A_poly.coeff 1 = (d : L) * (S₀⁻¹ * a_d ^ e * u₀ ^ (d - 1)) := by
    dsimp only [A_poly]
    rw [Polynomial.coeff_C_mul, add_pow_split_ge2' (Polynomial.C u₀) Polynomial.X hd1,
      Polynomial.coeff_add, Polynomial.coeff_add, ← Polynomial.C_pow, Polynomial.coeff_C,
      ite_eq_right_iff.mpr (by omega), zero_add]
    have hlin : ((d : Polynomial L) * Polynomial.C u₀ ^ (d - 1) * Polynomial.X).coeff 1 =
        (d : L) * u₀ ^ (d - 1) := by
      rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, ← Polynomial.C_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_one, mul_one]
    have hrem0 : (∑ k ∈ (Finset.range (d + 1)).filter (2 ≤ ·),
        Polynomial.X ^ k * Polynomial.C u₀ ^ (d - k) * (Nat.choose d k : Polynomial L)).coeff 1 = 0 := by
      rw [coeff_finset_sum]; apply Finset.sum_eq_zero; intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
      rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← Polynomial.C_mul,
        Polynomial.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega)]
    rw [hlin, hrem0, add_zero]; ring
  have hC0 : HasValGe v (C_delta.coeff 0) γ_b := by
    rw [hC_eq, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_zero,
      hPpow_lt 0 (Fact.out : p.Prime).pos, add_zero]
    exact CoupledAS.hasValGe_sub v
      (CoupledAS.hasValGe_mono v (le_trans (min_le_left _ _) (min_le_right _ _)) hcα)
      (CoupledAS.hasValGe_mono v (min_le_right _ _) (by simpa using hA_gb0 0))
  have hC1_eq : C_delta.coeff 1 = -((d : L) * (S₀⁻¹ * a_d ^ e * u₀ ^ (d - 1))) := by
    rw [hC_eq, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C,
      ite_eq_right_iff.mpr (by omega), hPpow_lt 1 (Fact.out : p.Prime).one_lt, add_zero, zero_sub, hA1]
  have hC1 : HasValGe v (C_delta.coeff 1) (γ_S - addVal v u₀) := by
    rw [hC_eq, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C,
      ite_eq_right_iff.mpr (by omega), hPpow_lt 1 (Fact.out : p.Prime).one_lt, add_zero, zero_sub]
    exact CoupledAS.hasValGe_neg v (by simpa using hA_gb0 1)
  obtain ⟨hU01_all, hWK_sub_W1_c1_all⟩ :=
    chordNewtonPoly_coeff01_general v p hd1 hnd hγb_pos hEf_b hC0 hC1
  have hU0 : HasValGe v (U.coeff 0) γ_b := (hU01_all K).1
  have hU1 : HasValGe v (U.coeff 1) (γ_S - addVal v u₀) := (hU01_all K).2
  have hW1_c1 : (chordNewtonPoly d E_fixed C_delta 1).coeff 1 = -(S₀⁻¹ * a_d ^ e * u₀ ^ (d - 1)) := by
    have hE1_const : E_fixed.comp (1 : Polynomial L) = Polynomial.C (E_fixed.eval 1) := by
      rw [Polynomial.eval_eq_sum]; conv_lhs => rw [E_fixed.as_sum_support]
      rw [Polynomial.sum_comp, Polynomial.sum, map_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, one_pow, mul_one, one_pow, mul_one]
    have hW1 : chordNewtonPoly d E_fixed C_delta 1 =
        1 - Polynomial.C (d : L)⁻¹ * (E_fixed.comp 1 - C_delta) := by simp [chordNewtonPoly]
    rw [hW1, hE1_const, Polynomial.coeff_sub, Polynomial.coeff_one, ite_eq_right_iff.mpr (by omega),
      zero_sub, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_C,
      ite_eq_right_iff.mpr (by omega), zero_sub, hC1_eq]
    rw [neg_neg, ← mul_assoc, inv_mul_cancel₀ hd_ne, one_mul]
  have hU1_approx : HasValGe v (U.coeff 1 - (-(S₀⁻¹ * a_d ^ e * u₀ ^ (d - 1)))) (γ_b + (γ_S - addVal v u₀)) := by
    have hK_eq : K = (K - 1) + 1 := by omega
    have h1 := hWK_sub_W1_c1_all (K - 1)
    rw [← hK_eq] at h1
    have hrew : U.coeff 1 - (-(S₀⁻¹ * a_d ^ e * u₀ ^ (d - 1))) =
        (W_K - chordNewtonPoly d E_fixed C_delta 1).coeff 1 := by
      dsimp only [U, W_K]
      rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_one,
        ite_eq_right_iff.mpr (by omega), sub_zero, hW1_c1]
    rwa [hrew]
  -- Exact `coeff p` of `W_K`: `HasValGt v (W_K.coeff p - u₀⁻¹ ^ p) (-p * addVal v u₀)`!
  have hW1_cp_lead : (((1 + Polynomial.C (u₀⁻¹ ^ p) * Polynomial.X ^ p) ^ d - 1).coeff p) =
      (d : L) * u₀⁻¹ ^ p := by
    rw [one_add_pow_sub_one', coeff_finset_sum]
    have h1_mem : 1 ∈ (Finset.range (d + 1)).erase 0 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ h1_mem]
    have ht1 : ((Polynomial.C (u₀⁻¹ ^ p) * Polynomial.X ^ p) ^ 1 * (Nat.choose d 1 : Polynomial L)).coeff p =
        (d : L) * u₀⁻¹ ^ p := by
      rw [pow_one, Nat.choose_one_right, ← Polynomial.C_eq_natCast, mul_comm _ (Polynomial.C (d : L)),
        ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
    have hrem : ∑ j ∈ ((Finset.range (d + 1)).erase 0).erase 1,
        ((Polynomial.C (u₀⁻¹ ^ p) * Polynomial.X ^ p) ^ j * (Nat.choose d j : Polynomial L)).coeff p = 0 := by
      apply Finset.sum_eq_zero; intro j hj
      have hj2 : 2 ≤ j := by
        have ⟨h1, h2⟩ := Finset.mem_erase.mp hj
        have h0 := (Finset.mem_erase.mp h2).1; omega
      rw [mul_pow, ← Polynomial.C_pow, ← pow_mul, ← pow_mul, ← Polynomial.C_eq_natCast, mul_assoc,
        mul_comm (Polynomial.X ^ _), ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr (fun _ => by have hp1 : 0 < p := (Fact.out : p.Prime).pos; nlinarith),
        mul_zero]
    rw [ht1, hrem, add_zero]
  have hWK_sub_W1_gb : HasGaussBound v (W_K - chordNewtonPoly d E_fixed C_delta 1) ρ' (2 * γ₁) := by
    have hK_eq : K = (K - 1) + 1 := by omega
    dsimp only [W_K]; rw [hK_eq]
    exact chordNewtonPoly_sub_W1_gaussBound_general v p hd1 hnd hγ₁_pos hγ₁_le_dom hEf hC_gb (K - 1)
  have hUp_approx : HasValGt v (U.coeff p - u₀⁻¹ ^ p) (-(p : ℝ) * addVal v u₀) := by
    have hp_ne0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    have hE1_const : E_fixed.comp (1 : Polynomial L) = Polynomial.C (E_fixed.eval 1) := by
      rw [Polynomial.eval_eq_sum]; conv_lhs => rw [E_fixed.as_sum_support]
      rw [Polynomial.sum_comp, Polynomial.sum, map_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, one_pow, mul_one, one_pow, mul_one]
    have hW1_cp : (chordNewtonPoly d E_fixed C_delta 1).coeff p =
        u₀⁻¹ ^ p - (d : L)⁻¹ * A_poly.coeff p := by
      have hW1 : chordNewtonPoly d E_fixed C_delta 1 =
          1 - Polynomial.C (d : L)⁻¹ * (E_fixed.comp 1 - C_delta) := by simp [chordNewtonPoly]
      rw [hW1, hE1_const, Polynomial.coeff_sub, Polynomial.coeff_one,
        ite_eq_right_iff.mpr (fun h0 => absurd h0 hp_ne0),
        zero_sub, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_C,
        ite_eq_right_iff.mpr (fun h0 => absurd h0 hp_ne0), zero_sub, mul_neg, neg_neg, hC_eq,
        Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C,
        ite_eq_right_iff.mpr (fun h0 => absurd h0 hp_ne0), zero_add,
        hW1_cp_lead, mul_sub, ← mul_assoc, inv_mul_cancel₀ hd_ne, one_mul]
    have hsplit : U.coeff p - u₀⁻¹ ^ p =
        (-(d : L)⁻¹ * A_poly.coeff p) + (W_K - chordNewtonPoly d E_fixed C_delta 1).coeff p := by
      have hU_cp : U.coeff p = W_K.coeff p := by
        dsimp only [U]; rw [Polynomial.coeff_sub, Polynomial.coeff_one,
          ite_eq_right_iff.mpr (fun h0 => absurd h0 hp_ne0), sub_zero]
      rw [hU_cp]
      have h1 : W_K.coeff p = (chordNewtonPoly d E_fixed C_delta 1).coeff p +
          (W_K - chordNewtonPoly d E_fixed C_delta 1).coeff p := by rw [Polynomial.coeff_sub]; ring
      rw [h1, hW1_cp]; ring
    rw [hsplit]
    have ht1 : HasValGt v (-(d : L)⁻¹ * A_poly.coeff p) (-(p : ℝ) * addVal v u₀) := by
      have hm := CoupledAS.hasValGe_mul v (CoupledAS.hasValGe_neg v hd_inv_ge0) (hA_gb0 p)
      rw [zero_add] at hm
      exact hasValGe_imp_hasValGt v (by linarith) hm
    have ht2 : HasValGt v ((W_K - chordNewtonPoly d E_fixed C_delta 1).coeff p) (-(p : ℝ) * addVal v u₀) := by
      have hb := hWK_sub_W1_gb p
      rw [hγ₁_eq] at hb
      have hpη_pos : 0 < (p : ℝ) * η := mul_pos hp_pos hη_pos
      exact hasValGe_imp_hasValGt v (by dsimp only [ρ']; linarith) hb
    exact hasValGt_add v ht1 ht2
  -- Step 3: Decompose `P = h.comp (C Z₀ * W_K)` and bound `P.coeff 1`, `P.coeff p`, and higher `p^e`!
  have hP_eq : P = ∑ j ∈ h.support, Polynomial.C (h.coeff j * Z₀ ^ j) * (1 + U) ^ j := by
    dsimp only [P]
    conv_lhs => rw [h.as_sum_support]; rw [Polynomial.sum_comp]
    apply Finset.sum_congr rfl; intro j _
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc,
      ← Polynomial.C_mul, hW_eq]
  have hpow01_U : ∀ j : ℕ, 1 ≤ j →
      HasValGe v ((U ^ j).coeff 0) γ_b ∧ HasValGe v ((U ^ j).coeff 1) (γ_S - addVal v u₀) := by
    intro j hj
    induction j with
    | zero => omega
    | succ n ih =>
      by_cases hn : n = 0
      · subst hn; simpa using ⟨hU0, hU1⟩
      · obtain ⟨ih0, ih1⟩ := ih (Nat.pos_of_ne_zero hn)
        rw [pow_succ]
        constructor
        · rw [Polynomial.mul_coeff_zero]
          exact CoupledAS.hasValGe_mono v (by linarith) (CoupledAS.hasValGe_mul v ih0 hU0)
        · have hmul1 : (U ^ n * U).coeff 1 = (U ^ n).coeff 0 * U.coeff 1 + (U ^ n).coeff 1 * U.coeff 0 := by
            rw [Polynomial.coeff_mul]
            have hanti : (Finset.HasAntidiagonal.antidiagonal (1 : ℕ)) = {(0, 1), (1, 0)} := by decide
            rw [hanti, Finset.sum_pair (by decide)]
          rw [hmul1]
          exact CoupledAS.hasValGe_add v
            (CoupledAS.hasValGe_mono v (by linarith) (CoupledAS.hasValGe_mul v ih0 hU1))
            (CoupledAS.hasValGe_mono v (by linarith) (CoupledAS.hasValGe_mul v ih1 hU0))
  have hpow1_U_ge2 : ∀ j : ℕ, 2 ≤ j → HasValGe v ((U ^ j).coeff 1) (γ_b + (γ_S - addVal v u₀)) := by
    intro j hj
    have hj_eq : j = (j - 1) + 1 := by omega
    rw [hj_eq, pow_succ]
    obtain ⟨ih0, ih1⟩ := hpow01_U (j - 1) (by omega)
    have hmul1 : (U ^ (j - 1) * U).coeff 1 =
        (U ^ (j - 1)).coeff 0 * U.coeff 1 + (U ^ (j - 1)).coeff 1 * U.coeff 0 := by
      rw [Polynomial.coeff_mul]
      have hanti : (Finset.HasAntidiagonal.antidiagonal (1 : ℕ)) = {(0, 1), (1, 0)} := by decide
      rw [hanti, Finset.sum_pair (by decide)]
    rw [hmul1]
    exact CoupledAS.hasValGe_add v
      (CoupledAS.hasValGe_mul v ih0 hU1)
      (CoupledAS.hasValGe_mono v (by linarith) (CoupledAS.hasValGe_mul v ih1 hU0))
  -- Bounds for `((1 + U)^j).coeff 1` and `((1 + U)^j).coeff p`!
  have h1Uj_c1 : ∀ j : ℕ, HasValGe v (((1 + U) ^ j).coeff 1) (γ_S - addVal v u₀) := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0
      rw [pow_zero, Polynomial.coeff_one, ite_eq_right_iff.mpr (by omega)]
      exact hasValGe_zero v _
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have hsplit : (1 + U) ^ j = 1 + ∑ r ∈ (Finset.range (j + 1)).erase 0, U ^ r * (Nat.choose j r : Polynomial L) := by
        have := one_add_pow_sub_one' U j; linear_combination this
      rw [hsplit, Polynomial.coeff_add, Polynomial.coeff_one, ite_eq_right_iff.mpr (by omega), zero_add,
        coeff_finset_sum]
      apply hasValGe_sum; intro r hr
      have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (Finset.mem_erase.mp hr).1
      rw [← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C]
      simpa using CoupledAS.hasValGe_mul v (hpow01_U r hr1).2 (hasValGe_natCast v p (Nat.choose j r))
  have h1Us_c1_err : HasValGe v (((1 + U) ^ s).coeff 1 - (s : L) * (-(S₀⁻¹ * a_d ^ e * u₀ ^ (d - 1))))
      (γ_b + (γ_S - addVal v u₀)) := by
    rw [add_pow_split_ge2' (1 : Polynomial L) U hs1]
    simp only [one_pow, mul_one]
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_one, ite_eq_right_iff.mpr (by omega),
      zero_add, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul]
    have hrew : ((s : L) * U.coeff 1 + (∑ k ∈ (Finset.range (s + 1)).filter (2 ≤ ·),
        U ^ k * (Nat.choose s k : Polynomial L)).coeff 1) - (s : L) * (-(S₀⁻¹ * a_d ^ e * u₀ ^ (d - 1))) =
        (s : L) * (U.coeff 1 - (-(S₀⁻¹ * a_d ^ e * u₀ ^ (d - 1)))) +
        (∑ k ∈ (Finset.range (s + 1)).filter (2 ≤ ·), U ^ k * (Nat.choose s k : Polynomial L)).coeff 1 := by ring
    rw [hrew]
    apply CoupledAS.hasValGe_add v
    · simpa using CoupledAS.hasValGe_mul v (hasValGe_natCast v p s) hU1_approx
    · rw [coeff_finset_sum]; apply hasValGe_sum; intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
      rw [← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C]
      simpa using CoupledAS.hasValGe_mul v (hpow1_U_ge2 k hk2) (hasValGe_natCast v p (Nat.choose s k))
  have h1Uj_cp : ∀ j : ℕ, HasValGe v (((1 + U) ^ j).coeff p) (-(p : ℝ) * addVal v u₀) := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0; rw [pow_zero, Polynomial.coeff_one,
        ite_eq_right_iff.mpr (fun h0 => absurd h0 (Fact.out : p.Prime).ne_zero)]
      exact hasValGe_zero v _
    · have hsplit : (1 + U) ^ j = 1 + ∑ r ∈ (Finset.range (j + 1)).erase 0, U ^ r * (Nat.choose j r : Polynomial L) := by
        have := one_add_pow_sub_one' U j; linear_combination this
      rw [hsplit, Polynomial.coeff_add, Polynomial.coeff_one,
        ite_eq_right_iff.mpr (fun h0 => absurd h0 (Fact.out : p.Prime).ne_zero), zero_add, coeff_finset_sum]
      apply hasValGe_sum; intro r hr
      have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (Finset.mem_erase.mp hr).1
      rw [← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C]
      have hUr := hasGaussBound_pow v hU_gb r p
      rw [hγ₁_eq] at hUr
      have hr1r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      have hpη_pos : 0 < (p : ℝ) * η := mul_pos hp_pos hη_pos
      have hm := CoupledAS.hasValGe_mul v hUr (hasValGe_natCast v p (Nat.choose j r))
      rw [add_zero] at hm
      exact CoupledAS.hasValGe_mono v (by dsimp only [ρ']; nlinarith) hm
  have h1Us_cp_err : HasValGt v (((1 + U) ^ s).coeff p - (s : L) * u₀⁻¹ ^ p) (-(p : ℝ) * addVal v u₀) := by
    rw [add_pow_split_ge2' (1 : Polynomial L) U hs1]
    simp only [one_pow, mul_one]
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_one,
      ite_eq_right_iff.mpr (fun h0 => absurd h0 (Fact.out : p.Prime).ne_zero), zero_add,
      ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul]
    have hrew : ((s : L) * U.coeff p + (∑ k ∈ (Finset.range (s + 1)).filter (2 ≤ ·),
        U ^ k * (Nat.choose s k : Polynomial L)).coeff p) - (s : L) * u₀⁻¹ ^ p =
        (s : L) * (U.coeff p - u₀⁻¹ ^ p) +
        (∑ k ∈ (Finset.range (s + 1)).filter (2 ≤ ·), U ^ k * (Nat.choose s k : Polynomial L)).coeff p := by ring
    rw [hrew]
    apply hasValGt_add v
    · simpa using hasValGt_mul_of_ge_gt v (hasValGe_natCast v p s) hUp_approx
    · rw [coeff_finset_sum]; apply hasValGt_sum; intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
      rw [← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C]
      have hUk := hasGaussBound_pow v hU_gb k p
      rw [hγ₁_eq] at hUk
      have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hpη_pos : 0 < (p : ℝ) * η := mul_pos hp_pos hη_pos
      have hm := CoupledAS.hasValGe_mul v hUk (hasValGe_natCast v p (Nat.choose s k))
      rw [add_zero] at hm
      exact hasValGe_imp_hasValGt v (by dsimp only [ρ']; nlinarith) hm
  -- Now compare `P.coeff 1 - T₁` and `frobInv p 1 (P.coeff p) - Tp`!
  have hs_mem : s ∈ h.support := Polynomial.mem_support_iff.mpr hb_ne
  have hbsZ_val : HasValGe v (h.coeff s * Z₀ ^ s) ν₂ := by
    right; dsimp only [ν₂]; rw [addVal_mul v hb_ne (pow_ne_zero s hZ₀_ne), addVal_pow v hZ₀_ne s]
  have hP1_err : HasValGt v (P.coeff 1 - T₁) (ν₂ + γ_S - addVal v u₀) := by
    rw [hP_eq, coeff_finset_sum, ← Finset.add_sum_erase _ _ hs_mem]
    have hrew : ((Polynomial.C (h.coeff s * Z₀ ^ s) * (1 + U) ^ s).coeff 1 +
        ∑ j ∈ h.support.erase s, (Polynomial.C (h.coeff j * Z₀ ^ j) * (1 + U) ^ j).coeff 1) - T₁ =
        (h.coeff s * Z₀ ^ s) * (((1 + U) ^ s).coeff 1 - (s : L) * (-(S₀⁻¹ * a_d ^ e * u₀ ^ (d - 1)))) +
        ∑ j ∈ h.support.erase s, (h.coeff j * Z₀ ^ j) * ((1 + U) ^ j).coeff 1 := by
      rw [Polynomial.coeff_C_mul]
      have hsum_rew : ∑ j ∈ h.support.erase s, (Polynomial.C (h.coeff j * Z₀ ^ j) * (1 + U) ^ j).coeff 1 =
          ∑ j ∈ h.support.erase s, (h.coeff j * Z₀ ^ j) * ((1 + U) ^ j).coeff 1 := by
        apply Finset.sum_congr rfl; intro j _; rw [Polynomial.coeff_C_mul]
      rw [hsum_rew]; dsimp only [T₁]; ring
    rw [hrew]
    apply hasValGt_add v
    · have hm := CoupledAS.hasValGe_mul v hbsZ_val h1Us_c1_err
      exact hasValGe_imp_hasValGt v (by linarith) hm
    · apply hasValGt_sum; intro j hj
      have hjs : j ≠ s := (Finset.mem_erase.mp hj).1
      by_cases hj0 : j = 0
      · subst hj0
        rw [pow_zero, pow_zero, Polynomial.coeff_one, ite_eq_right_iff.mpr (by omega), mul_zero]
        exact hasValGt_zero v _
      · have hm := CoupledAS.hasValGe_mul v (hdom_h j (Nat.pos_of_ne_zero hj0) hjs) (h1Uj_c1 j)
        exact hasValGe_imp_hasValGt v (by dsimp only [ν₂]; linarith) hm
  have hPp_err : HasValGt v (frobInv p 1 (P.coeff p) - Tp) (ν₂ / (p : ℝ) - addVal v u₀) := by
    have hPp_raw : HasValGt v (P.coeff p - ((s : L) * h.coeff s * Z₀ ^ s * u₀⁻¹ ^ p))
        (ν₂ - (p : ℝ) * addVal v u₀) := by
      rw [hP_eq, coeff_finset_sum, ← Finset.add_sum_erase _ _ hs_mem]
      have hrew : ((Polynomial.C (h.coeff s * Z₀ ^ s) * (1 + U) ^ s).coeff p +
          ∑ j ∈ h.support.erase s, (Polynomial.C (h.coeff j * Z₀ ^ j) * (1 + U) ^ j).coeff p) -
          (s : L) * h.coeff s * Z₀ ^ s * u₀⁻¹ ^ p =
          (h.coeff s * Z₀ ^ s) * (((1 + U) ^ s).coeff p - (s : L) * u₀⁻¹ ^ p) +
          ∑ j ∈ h.support.erase s, (h.coeff j * Z₀ ^ j) * ((1 + U) ^ j).coeff p := by
        rw [Polynomial.coeff_C_mul]
        have hsum_rew : ∑ j ∈ h.support.erase s, (Polynomial.C (h.coeff j * Z₀ ^ j) * (1 + U) ^ j).coeff p =
            ∑ j ∈ h.support.erase s, (h.coeff j * Z₀ ^ j) * ((1 + U) ^ j).coeff p := by
          apply Finset.sum_congr rfl; intro j _; rw [Polynomial.coeff_C_mul]
        rw [hsum_rew]; ring
      rw [hrew]
      apply hasValGt_add v
      · have hm := hasValGt_mul_of_ge_gt v hbsZ_val h1Us_cp_err
        exact hasValGt_mono v (by ring_nf; exact le_rfl) hm
      · apply hasValGt_sum; intro j hj
        have hjs : j ≠ s := (Finset.mem_erase.mp hj).1
        by_cases hj0 : j = 0
        · subst hj0
          rw [pow_zero, pow_zero, Polynomial.coeff_one,
            ite_eq_right_iff.mpr (fun h => absurd h (Fact.out : p.Prime).ne_zero), mul_zero]
          exact hasValGt_zero v _
        · have hm := CoupledAS.hasValGe_mul v (hdom_h j (Nat.pos_of_ne_zero hj0) hjs) (h1Uj_cp j)
          exact hasValGe_imp_hasValGt v (by dsimp only [ν₂]; linarith) hm
    have hfrob_Tp : frobInv p 1 ((s : L) * h.coeff s * Z₀ ^ s * u₀⁻¹ ^ p) = Tp := by
      dsimp only [Tp]
      rw [map_mul]
      congr 1
      apply (frobeniusEquiv L p).injective
      change (frobInv p 1 (u₀⁻¹ ^ p)) ^ p = u₀⁻¹ ^ p
      simpa [pow_one] using frobInv_pow_p_iter p 1 (u₀⁻¹ ^ p)
    rw [← hfrob_Tp, ← map_sub]
    have hgt := hasValGt_frobInv v p 1 hPp_raw
    rw [pow_one, sub_div, mul_div_cancel_left₀ _ hp_pos.ne'] at hgt
    exact hgt
  -- Step 4: Bound all higher `n = p^e` (`e ≥ 2`) contributions to `(asReduce p P).coeff 1`!
  have hP_sub_const_gb : HasGaussBound v (P - Polynomial.C (h.eval Z₀)) ρ' (ν₂ + γ₁) := by
    have hEq : P - Polynomial.C (h.eval Z₀) =
        ∑ j ∈ h.support, Polynomial.C (h.coeff j * Z₀ ^ j) * ((1 + U) ^ j - 1) := by
      rw [hP_eq, Polynomial.eval_eq_sum, Polynomial.sum, map_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hEq]
    apply hasGaussBound_sum; intro j _
    by_cases hj0 : j = 0
    · subst hj0; simp [hasGaussBound_zero]
    · have hj_ge : HasValGe v (h.coeff j * Z₀ ^ j) ν₂ := by
        by_cases hjs : j = s
        · subst hjs; exact hbsZ_val
        · exact CoupledAS.hasValGe_mono v (by dsimp only [ν₂]; linarith) (hdom_h j (Nat.pos_of_ne_zero hj0) hjs)
      rw [one_add_pow_sub_one' U j]
      have hinner : HasGaussBound v (∑ r ∈ (Finset.range (j + 1)).erase 0,
          U ^ r * (Nat.choose j r : Polynomial L)) ρ' γ₁ := by
        apply hasGaussBound_sum; intro r hr
        have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (Finset.mem_erase.mp hr).1
        have hUr := hasGaussBound_pow v hU_gb r
        have hch : HasGaussBound v ((Nat.choose j r : ℕ) : Polynomial L) ρ' 0 := by
          simpa [Polynomial.C_eq_natCast] using hasGaussBound_C v (hasValGe_natCast v p (Nat.choose j r))
        have hm := hasGaussBound_mul v hUr hch; rw [add_zero] at hm
        have hr1r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        exact hasGaussBound_mono v (by nlinarith) hm
      exact hasGaussBound_C_mul v hj_ge hinner
  -- Express `(asReduce p P).coeff 1 = P.coeff 1 + frobInv p 1 (P.coeff p) + ∑_{n ∈ P.support \ {1, p}} ...`!
  have hred_split : (asReduce p P).coeff 1 - (T₁ + Tp) =
      (P.coeff 1 - T₁) + (frobInv p 1 (P.coeff p) - Tp) +
      ∑ n ∈ (P.support.erase 1).erase p,
        if (splitP p n).2 = 1 then frobInv p (splitP p n).1 (P.coeff n) else 0 := by
    have hcoeff1 : (asReduce p P).coeff 1 =
        ∑ n ∈ P.support, if (splitP p n).2 = 1 then frobInv p (splitP p n).1 (P.coeff n) else 0 := by
      unfold asReduce; rw [coeff_finset_sum]
      apply Finset.sum_congr rfl; intro n _; rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [hcoeff1]
    have hsp1 : splitP p 1 = (0, 1) := splitP_of_not_dvd p (Nat.Prime.not_dvd_one (Fact.out : p.Prime))
    have hspp : splitP p p = (1, 1) :=
      splitP_unique p (Fact.out : p.Prime).ne_zero (Nat.Prime.not_dvd_one (Fact.out : p.Prime)) (by simp)
    have h1_step : (∑ n ∈ P.support, if (splitP p n).2 = 1 then frobInv p (splitP p n).1 (P.coeff n) else 0) =
        P.coeff 1 + ∑ n ∈ P.support.erase 1,
          if (splitP p n).2 = 1 then frobInv p (splitP p n).1 (P.coeff n) else 0 := by
      by_cases h1m : (1 : ℕ) ∈ P.support
      · rw [← Finset.add_sum_erase _ _ h1m, hsp1, frobInv_zero]; simp
      · have hP10 : P.coeff 1 = 0 := by simpa [Polynomial.mem_support_iff] using h1m
        rw [hP10, zero_add, Finset.erase_eq_of_notMem h1m]
    have hp_step : (∑ n ∈ P.support.erase 1,
          if (splitP p n).2 = 1 then frobInv p (splitP p n).1 (P.coeff n) else 0) =
        frobInv p 1 (P.coeff p) + ∑ n ∈ (P.support.erase 1).erase p,
          if (splitP p n).2 = 1 then frobInv p (splitP p n).1 (P.coeff n) else 0 := by
      by_cases hpm : p ∈ P.support.erase 1
      · rw [← Finset.add_sum_erase _ _ hpm, hspp]; simp
      · have hPp0 : P.coeff p = 0 := by
          have hpne1 : p ≠ 1 := (Fact.out : p.Prime).ne_one
          have hnot : p ∉ P.support := fun hm => hpm (Finset.mem_erase.mpr ⟨hpne1, hm⟩)
          simpa [Polynomial.mem_support_iff] using hnot
        rw [hPp0, map_zero, zero_add, Finset.erase_eq_of_notMem hpm]
    rw [h1_step, hp_step]; ring
  rw [hred_split]
  have hrem_e2 : HasValGt v
      (∑ n ∈ (P.support.erase 1).erase p,
        if (splitP p n).2 = 1 then frobInv p (splitP p n).1 (P.coeff n) else 0)
      (ν₂ / (p : ℝ) - addVal v u₀) := by
    apply hasValGt_sum; intro n hn
    have hnp : n ≠ p := (Finset.mem_erase.mp hn).1
    have hn1 : n ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hn).2).1
    split_ifs with hsp
    · have hspec := (splitP_spec p n).1; rw [hsp, mul_one] at hspec
      set e_n := (splitP p n).1
      have he2 : 2 ≤ e_n := by
        by_contra hlt; push Not at hlt
        interval_cases e_n
        · exact hn1 (by simpa using hspec)
        · exact hnp (by simpa using hspec)
      have hn0 : n ≠ 0 := by
        rw [hspec]; exact pow_ne_zero e_n (Fact.out : p.Prime).ne_zero
      have hPn : P.coeff n = (P - Polynomial.C (h.eval Z₀)).coeff n := by
        rw [Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right_iff.mpr (fun h0 => absurd h0 hn0), sub_zero]
      rw [hPn]
      have hfrob := hasValGe_frobInv v p e_n (hP_sub_const_gb n)
      have hpe_pos : (0 : ℝ) < (p : ℝ) ^ e_n := pow_pos hp_pos e_n
      have hpe_gep2 : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ e_n := pow_le_pow_right₀ (by linarith) he2
      have hncast : (n : ℝ) = (p : ℝ) ^ e_n := by exact_mod_cast hspec
      have hdiv_eq : (ν₂ + γ₁ - (n : ℝ) * ρ') / (p : ℝ) ^ e_n =
          ν₂ / (p : ℝ) ^ e_n + γ₁ / (p : ℝ) ^ e_n - ρ' := by
        rw [hncast, sub_div, add_div, mul_div_cancel_left₀ _ hpe_pos.ne']
      rw [hdiv_eq] at hfrob
      have hν_div : ν₂ / (p : ℝ) ^ 2 ≤ ν₂ / (p : ℝ) ^ e_n := by
        have h1 : (-ν₂) / (p : ℝ) ^ e_n ≤ (-ν₂) / (p : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by linarith) (pow_pos hp_pos 2) hpe_gep2
        linarith [neg_div ((p : ℝ) ^ e_n) ν₂, neg_div ((p : ℝ) ^ 2) ν₂]
      have hgap_eq : ν₂ / (p : ℝ) ^ 2 - ν₂ / (p : ℝ) = ((p : ℝ) - 1) * (-ν₂) / ((p : ℝ) ^ 2) := by
        have hp2_ne : ((p : ℝ) ^ 2) ≠ 0 := (pow_pos hp_pos 2).ne'
        have hmul : (ν₂ / (p : ℝ) ^ 2 - ν₂ / (p : ℝ)) * (p : ℝ) ^ 2 = ((p : ℝ) - 1) * (-ν₂) := by
          rw [sub_mul, div_mul_cancel₀ _ hp2_ne, sq, ← mul_assoc, div_mul_cancel₀ _ hp_pos.ne']; ring
        exact eq_div_of_mul_eq hp2_ne hmul
      have hγ_nn : 0 ≤ γ₁ / (p : ℝ) ^ e_n := div_nonneg hγ₁_pos.le hpe_pos.le
      exact hasValGe_imp_hasValGt v (by dsimp only [ρ']; linarith) hfrob
    · exact hasValGt_zero v _
  exact hasValGt_add v
    (hasValGt_add v (hasValGt_mono v (min_le_left _ _) hP1_err)
                    (hasValGt_mono v (min_le_right _ _) hPp_err))
    (hasValGt_mono v (min_le_right _ _) hrem_e2)

/-- Helper: in a nontrivial perfect rank-1 valued field, every nonempty open interval `(a, b)`
contains `addVal v u₀` avoiding any finite forbidden set `bad : Finset ℝ`. -/
theorem exists_addVal_between_avoiding [PerfectRing L p]
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1) {a b : ℝ} (hab : a < b) (bad : Finset ℝ) :
    ∃ u : L, u ≠ 0 ∧ a < addVal v u ∧ addVal v u < b ∧ addVal v u ∉ bad := by
  classical
  let B := bad.filter (fun t => a < t ∧ t < b)
  by_cases hB : B = ∅
  · obtain ⟨u, hu, ha, hb⟩ := exists_addVal_between v p hNontriv hab
    refine ⟨u, hu, ha, hb, fun hmem => ?_⟩
    have : addVal v u ∈ B := Finset.mem_filter.mpr ⟨hmem, ha, hb⟩
    rw [hB] at this; exact Finset.notMem_empty _ this
  · have hB_ne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB
    let b' := B.min' hB_ne
    have hb'_mem : b' ∈ B := Finset.min'_mem B hB_ne
    have ha_b' : a < b' := (Finset.mem_filter.mp hb'_mem).2.1
    have hb'_b : b' < b := (Finset.mem_filter.mp hb'_mem).2.2
    obtain ⟨u, hu, ha, hb'⟩ := exists_addVal_between v p hNontriv ha_b'
    refine ⟨u, hu, ha, lt_trans hb' hb'_b, fun hmem => ?_⟩
    have hmemB : addVal v u ∈ B := Finset.mem_filter.mpr ⟨hmem, ha, lt_trans hb' hb'_b⟩
    have hle : b' ≤ addVal v u := Finset.min'_le B _ hmemB
    linarith

/-- **Exact `f₁`-Reduction Equivalence:**
For ANY `(f₁, f₂, f₃)` on `B°(x₀, r)`, substituting `z₁' = z₁ - P(x - x₀)` (where
`wp p P = shiftPoly f₁ x₀ - asReduce p (shiftPoly f₁ x₀)`) yields an equivalent Heisenberg system
with AS-reduced `f₁'` (`shiftPoly f₁' x₀ = asReduce p (shiftPoly f₁ x₀)`) and unchanged `f₂`! -/
theorem heisenberg_reduce_f1_equiv [PerfectRing L p]
    (f₁ f₂ f₃ : Polynomial L) (x₀ α : L) (r : ℝ) :
    ∃ f₁' f₃' : Polynomial L,
      shiftPoly f₁' x₀ = asReduce p (shiftPoly f₁ x₀) ∧
      asReduce p (shiftPoly f₁' x₀) = shiftPoly f₁' x₀ ∧
      (IsCollapsedAt v p (shiftPoly f₁' x₀) r ↔ IsCollapsedAt v p (shiftPoly f₁ x₀) r) ∧
      (∀ c : ZMod p,
        IsCollapsedAt v p (shiftPoly (f₂ - Polynomial.C (zcast p c : L) * f₁') x₀) r ↔
        IsCollapsedAt v p (shiftPoly (f₂ - Polynomial.C (zcast p c : L) * f₁) x₀) r) ∧
      (∀ β : L,
        (∃ x z₁ : L, HasValGt v (x - x₀) r ∧ wp p z₁ = f₁.eval x - α ∧
          ASEq p (z₁ * f₂.eval x + f₃.eval x) β) ↔
        (∃ x z₁' : L, HasValGt v (x - x₀) r ∧ wp p z₁' = f₁'.eval x - α ∧
          ASEq p (z₁' * f₂.eval x + f₃'.eval x) β)) := by
  let g₁ : Polynomial L := shiftPoly f₁ x₀
  obtain ⟨P, hP⟩ := asReduce_sub_mem_wp_poly p g₁
  let f₁' : Polynomial L := shiftPoly (asReduce p g₁) (-x₀)
  let P_x : Polynomial L := shiftPoly P (-x₀)
  let f₃' : Polynomial L := f₃ + P_x * f₂
  have hf1'_sh : shiftPoly f₁' x₀ = asReduce p g₁ := by
    dsimp only [f₁']; simpa using shiftPoly_comp_neg (asReduce p g₁) (-x₀)
  have hPx_sh : shiftPoly P_x x₀ = P := by
    dsimp only [P_x]; simpa using shiftPoly_comp_neg P (-x₀)
  have hwp_Px : ∀ x : L, wp p (P_x.eval x) = f₁.eval x - f₁'.eval x := by
    intro x
    have h1 : P_x.eval x = P.eval (x - x₀) := by
      have := shiftPoly_eval P_x x₀ (x - x₀); rw [hPx_sh, add_sub_cancel] at this; exact this.symm
    have h2 : f₁.eval x = g₁.eval (x - x₀) := by
      have := shiftPoly_eval f₁ x₀ (x - x₀); rw [add_sub_cancel] at this; exact this.symm
    have h3 : f₁'.eval x = (asReduce p g₁).eval (x - x₀) := by
      have := shiftPoly_eval f₁' x₀ (x - x₀); rw [hf1'_sh, add_sub_cancel] at this; exact this.symm
    rw [h1, h2, h3]
    have h := congrArg (Polynomial.eval (x - x₀)) hP
    simpa [wp, Polynomial.eval_sub, Polynomial.eval_pow] using h
  refine ⟨f₁', f₃', hf1'_sh, ?_, ?_, ?_, ?_⟩
  · rw [hf1'_sh, asReduce_idempotent]
  · rw [hf1'_sh]
    exact ⟨fun h => isCollapsedAt_of_asEq_poly v p ⟨P, hP⟩ h,
           fun h => isCollapsedAt_of_asEq_poly v p ⟨-P, by rw [wp_neg, hP]; ring⟩ h⟩
  · intro c
    have hsub_sh : shiftPoly (f₂ - Polynomial.C (zcast p c : L) * f₁) x₀ -
        shiftPoly (f₂ - Polynomial.C (zcast p c : L) * f₁') x₀ =
        wp p (Polynomial.C (zcast p (-c) : L) * P) := by
      have hs1 : shiftPoly (f₂ - Polynomial.C (zcast p c : L) * f₁) x₀ =
          shiftPoly f₂ x₀ - Polynomial.C (zcast p c : L) * g₁ := by
        dsimp only [g₁]; unfold shiftPoly; simp [Polynomial.sub_comp, Polynomial.mul_comp]
      have hs2 : shiftPoly (f₂ - Polynomial.C (zcast p c : L) * f₁') x₀ =
          shiftPoly f₂ x₀ - Polynomial.C (zcast p c : L) * asReduce p g₁ := by
        rw [← hf1'_sh]; unfold shiftPoly; simp [Polynomial.sub_comp, Polynomial.mul_comp]
      rw [hs1, hs2]
      have hwp_c : wp p (Polynomial.C (zcast p (-c) : L) * P) =
          Polynomial.C (zcast p (-c) : L) * wp p P := by
        unfold wp; rw [mul_pow, ← Polynomial.C_pow, zcast_pow_p]; ring
      rw [hwp_c, hP, zcast_neg, map_neg]; ring
    exact ⟨fun h => isCollapsedAt_of_asEq_poly v p ⟨_, hsub_sh.symm⟩ h,
           fun h => isCollapsedAt_of_asEq_poly v p
             ⟨-(Polynomial.C (zcast p (-c) : L) * P), by rw [wp_neg, ← hsub_sh]; ring⟩ h⟩
  · intro β
    constructor
    · rintro ⟨x, z₁, hx, hwp1, hrow2⟩
      refine ⟨x, z₁ - P_x.eval x, hx, ?_, ?_⟩
      · rw [wp_sub, hwp1, hwp_Px x]; ring
      · have hrew : (z₁ - P_x.eval x) * f₂.eval x + f₃'.eval x = z₁ * f₂.eval x + f₃.eval x := by
          dsimp only [f₃']; simp only [Polynomial.eval_add, Polynomial.eval_mul]; ring
        rwa [hrew]
    · rintro ⟨x, z₁', hx, hwp1, hrow2⟩
      refine ⟨x, z₁' + P_x.eval x, hx, ?_, ?_⟩
      · rw [wp_add, hwp1, hwp_Px x]; ring
      · have hrew : (z₁' + P_x.eval x) * f₂.eval x + f₃.eval x = z₁' * f₂.eval x + f₃'.eval x := by
          dsimp only [f₃']; simp only [Polynomial.eval_add, Polynomial.eval_mul]; ring
        rwa [hrew]

/-- **Helper: Exact Valuation of `(asReduce p (h.comp (C Z₀ * W_K))).coeff 1` When `h` Does Not
Cancel Against `(d, a_d)`:**
Covers BOTH `ν₂ ≠ addVal v S₀` AND the residue-field non-`𝔽_p` tie (`s = d ∧ addVal v b_d = addVal v a_d ∧ ∀ c : ZMod p, ...`)! -/
theorem eval_poly_on_chordNewton_coeff1_exact [PerfectRing L p]
    {d e s K : ℕ} (hd1 : 1 ≤ d) (hnd : ¬ p ∣ d) (hs1 : 1 ≤ s) (hns : ¬ p ∣ s) (hK1 : 1 ≤ K)
    {a_d u₀ Z₀ S₀ c_α : L} (ha_ne : a_d ≠ 0) (hu₀ : u₀ ≠ 0) (hZ₀_ne : Z₀ ≠ 0) (hS₀_ne : S₀ ≠ 0)
    (hS₀_def : S₀ = a_d * Z₀ ^ d)
    (hS₀_pow : S₀ = (a_d ^ e * u₀ ^ d) ^ p)
    (hS₀_neg : addVal v S₀ < 0)
    (haeu_val : addVal v (a_d ^ e * u₀ ^ d) = addVal v S₀ / (p : ℝ))
    {E_fixed C_delta : Polynomial L}
    (hC_eq : C_delta = Polynomial.C c_α + ((1 + Polynomial.C (u₀⁻¹ ^ p) * Polynomial.X ^ p) ^ d - 1) -
      Polynomial.C (S₀⁻¹ * a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d)
    {γ_dom γ_α η γ₁ : ℝ} (hγ_dom : 0 < γ_dom) (hγ_α : 0 < γ_α) (hη_pos : 0 < η)
    (hEf : ∀ j : ℕ, HasValGe v (E_fixed.coeff j) γ_dom)
    (hcα : HasValGe v c_α γ_α)
    (hγ₁_eq : γ₁ = (p : ℝ) * η)
    (hγ₁_le_b : γ₁ ≤ min (min γ_dom γ_α) (-(p - 1 : ℝ) * addVal v S₀ / (p : ℝ)))
    (hC_gb : HasGaussBound v C_delta (addVal v u₀ + η) γ₁)
    {h : Polynomial L} (hb_ne : h.coeff s ≠ 0)
    (hν₂_neg : addVal v (h.coeff s) + (s : ℝ) * addVal v Z₀ < 0)
    {γ_h : ℝ} (hγ_h : 0 < γ_h)
    (hdom_h : ∀ j : ℕ, 1 ≤ j → j ≠ s →
      HasValGe v (h.coeff j * Z₀ ^ j) (addVal v (h.coeff s) + (s : ℝ) * addVal v Z₀ + γ_h))
    (hη_gap : η < ((p : ℝ) - 1) * (-(addVal v (h.coeff s) + (s : ℝ) * addVal v Z₀)) / ((p : ℝ) ^ 2))
    (hno_cancel :
      (addVal v (h.coeff s) + (s : ℝ) * addVal v Z₀ ≠ addVal v S₀) ∨
      (s = d ∧ addVal v (h.coeff d) = addVal v a_d ∧
        ∀ c : ZMod p, h.coeff d - (zcast p c : L) * a_d ≠ 0 ∧
          addVal v (h.coeff d - (zcast p c : L) * a_d) = addVal v a_d)) :
    let W_K := chordNewtonPoly d E_fixed C_delta K
    let P := h.comp (Polynomial.C Z₀ * W_K)
    let ν₂ := addVal v (h.coeff s) + (s : ℝ) * addVal v Z₀
    let γ_S := -(p - 1 : ℝ) * addVal v S₀ / (p : ℝ)
    (asReduce p P).coeff 1 ≠ 0 ∧
    addVal v ((asReduce p P).coeff 1) = min (ν₂ + γ_S - addVal v u₀) (ν₂ / (p : ℝ) - addVal v u₀) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hd_ne : (d : L) ≠ 0 := fun hz => hnd ((CharP.cast_eq_zero_iff L p d).mp hz)
  have hs_ne : (s : L) ≠ 0 := fun hz => hns ((CharP.cast_eq_zero_iff L p s).mp hz)
  intro W_K P ν₂ γ_S
  set T₁ := -((s : L) * h.coeff s * Z₀ ^ s * (S₀⁻¹ * a_d ^ e * u₀ ^ (d - 1)))
  set Tp := frobInv p 1 ((s : L) * h.coeff s * Z₀ ^ s) * u₀⁻¹
  have happrox : HasValGt v ((asReduce p P).coeff 1 - (T₁ + Tp))
      (min (ν₂ + γ_S - addVal v u₀) (ν₂ / (p : ℝ) - addVal v u₀)) :=
    eval_poly_on_chordNewton_coeff1_approx v p hd1 hnd hs1 hns hK1 ha_ne hu₀ hZ₀_ne hS₀_ne
      hS₀_neg haeu_val hC_eq hγ_dom hγ_α hη_pos hEf hcα hγ₁_eq hγ₁_le_b hC_gb hb_ne hν₂_neg
      hγ_h hdom_h hη_gap
  have hT1_ne : T₁ ≠ 0 := by
    dsimp only [T₁]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hs_ne hb_ne) (pow_ne_zero s hZ₀_ne))
      (mul_ne_zero (mul_ne_zero (inv_ne_zero hS₀_ne) (pow_ne_zero e ha_ne)) (pow_ne_zero (d - 1) hu₀)))
  have hT1_val : addVal v T₁ = ν₂ + γ_S - addVal v u₀ := by
    dsimp only [T₁]
    rw [addVal_neg, addVal_mul v (mul_ne_zero (mul_ne_zero hs_ne hb_ne) (pow_ne_zero s hZ₀_ne))
        (mul_ne_zero (mul_ne_zero (inv_ne_zero hS₀_ne) (pow_ne_zero e ha_ne)) (pow_ne_zero (d - 1) hu₀)),
      addVal_mul v (mul_ne_zero hs_ne hb_ne) (pow_ne_zero s hZ₀_ne),
      addVal_mul v hs_ne hb_ne, addVal_natCast_of_not_dvd v p hns, zero_add, addVal_pow v hZ₀_ne s,
      addVal_mul v (mul_ne_zero (inv_ne_zero hS₀_ne) (pow_ne_zero e ha_ne)) (pow_ne_zero (d - 1) hu₀),
      addVal_mul v (inv_ne_zero hS₀_ne) (pow_ne_zero e ha_ne), CoupledAS.addVal_inv v hS₀_ne,
      addVal_pow v ha_ne e, addVal_pow v hu₀ (d - 1)]
    have haeu : (e : ℝ) * addVal v a_d + (d : ℝ) * addVal v u₀ = addVal v S₀ / (p : ℝ) := by
      rw [← addVal_pow v ha_ne e, ← addVal_pow v hu₀ d,
        ← addVal_mul v (pow_ne_zero e ha_ne) (pow_ne_zero d hu₀), haeu_val]
    have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := Nat.cast_sub hd1
    have hγS_eq : -addVal v S₀ + addVal v S₀ / (p : ℝ) = γ_S := by
      dsimp only [γ_S]; field_simp; ring
    rw [hsub]; dsimp only [ν₂]; linarith
  have hsbZ_ne : (s : L) * h.coeff s * Z₀ ^ s ≠ 0 :=
    mul_ne_zero (mul_ne_zero hs_ne hb_ne) (pow_ne_zero s hZ₀_ne)
  have hTp_ne : Tp ≠ 0 := by
    dsimp only [Tp]
    refine mul_ne_zero ?_ (inv_ne_zero hu₀)
    intro hz; apply hsbZ_ne
    have h := frobInv_pow_p_iter p 1 ((s : L) * h.coeff s * Z₀ ^ s)
    rw [hz, pow_one, zero_pow (Fact.out : p.Prime).ne_zero] at h; exact h.symm
  have hTp_val : addVal v Tp = ν₂ / (p : ℝ) - addVal v u₀ := by
    have hf_ne : frobInv p 1 ((s : L) * h.coeff s * Z₀ ^ s) ≠ 0 := fun hz =>
      hTp_ne (by dsimp only [Tp]; rw [hz, zero_mul])
    dsimp only [Tp]
    rw [addVal_mul v hf_ne (inv_ne_zero hu₀), addVal_frobInv v p 1 hsbZ_ne, pow_one,
      CoupledAS.addVal_inv v hu₀, addVal_mul v (mul_ne_zero hs_ne hb_ne) (pow_ne_zero s hZ₀_ne),
      addVal_mul v hs_ne hb_ne, addVal_natCast_of_not_dvd v p hns, zero_add, addVal_pow v hZ₀_ne s]
    dsimp only [ν₂]; ring
  have hsum_exact : T₁ + Tp ≠ 0 ∧
      addVal v (T₁ + Tp) = min (ν₂ + γ_S - addVal v u₀) (ν₂ / (p : ℝ) - addVal v u₀) := by
    rcases hno_cancel with hne_S₀ | ⟨hsd, hbd_val, hbd_res⟩
    · have hdiff_mul : ((ν₂ + γ_S - addVal v u₀) - (ν₂ / (p : ℝ) - addVal v u₀)) * (p : ℝ) =
          ((p : ℝ) - 1) * (ν₂ - addVal v S₀) := by
        dsimp only [γ_S]; field_simp; ring
      rcases lt_or_gt_of_ne hne_S₀ with hlt | hgt
      · have hlt_v : addVal v T₁ < addVal v Tp := by
          rw [hT1_val, hTp_val]
          have hneg : ((p : ℝ) - 1) * (ν₂ - addVal v S₀) < 0 :=
            mul_neg_of_pos_of_neg (by linarith) (by linarith)
          by_contra hge; push Not at hge
          have hnn : 0 ≤ ((ν₂ + γ_S - addVal v u₀) - (ν₂ / (p : ℝ) - addVal v u₀)) * (p : ℝ) :=
            mul_nonneg (by linarith) hp_pos.le
          linarith
        have ⟨hne, hval⟩ := addVal_add_eq_left v hT1_ne hTp_ne hlt_v
        rw [hT1_val, hTp_val] at hlt_v
        exact ⟨hne, by rw [hval, hT1_val, min_eq_left hlt_v.le]⟩
      · have hlt_v : addVal v Tp < addVal v T₁ := by
          rw [hT1_val, hTp_val]
          have hpos : 0 < ((p : ℝ) - 1) * (ν₂ - addVal v S₀) :=
            mul_pos (by linarith) (by linarith)
          by_contra hge; push Not at hge
          have hnp : ((ν₂ + γ_S - addVal v u₀) - (ν₂ / (p : ℝ) - addVal v u₀)) * (p : ℝ) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith) hp_pos.le
          linarith
        have ⟨hne, hval⟩ := addVal_add_eq_left v hTp_ne hT1_ne hlt_v
        rw [add_comm] at hne hval
        rw [hT1_val, hTp_val] at hlt_v
        exact ⟨hne, by rw [hval, hTp_val, min_eq_right hlt_v.le]⟩
    · -- Residue-field non-`𝔽_p` tie: `T₁ + Tp = -(d) * a_d^e * u₀^(d-1) * wp p λ`!
      subst s
      set lam : L := frobInv p 1 (h.coeff d * a_d⁻¹)
      have hlam_p : lam ^ p = h.coeff d * a_d⁻¹ := by
        have hfp := frobInv_pow_p_iter p 1 (h.coeff d * a_d⁻¹)
        rw [pow_one] at hfp
        exact hfp
      have hT1_rew : T₁ = -((d : L) * (a_d ^ e * u₀ ^ (d - 1)) * lam ^ p) := by
        dsimp only [T₁]; rw [hlam_p, hS₀_def, mul_inv]
        have hZd : Z₀ ^ d * (Z₀ ^ d)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero d hZ₀_ne)
        calc -((d : L) * h.coeff d * Z₀ ^ d * (a_d⁻¹ * (Z₀ ^ d)⁻¹ * a_d ^ e * u₀ ^ (d - 1)))
            = -((d : L) * h.coeff d * a_d⁻¹ * (Z₀ ^ d * (Z₀ ^ d)⁻¹) * a_d ^ e * u₀ ^ (d - 1)) := by ring
          _ = -((d : L) * (a_d ^ e * u₀ ^ (d - 1)) * (h.coeff d * a_d⁻¹)) := by rw [hZd]; ring
      have hTp_rew : Tp = (d : L) * (a_d ^ e * u₀ ^ (d - 1)) * lam := by
        dsimp only [Tp]
        have harg : (d : L) * h.coeff d * Z₀ ^ d =
            (zcast p (d : ZMod p) : L) * (h.coeff d * a_d⁻¹) * (a_d ^ e * u₀ ^ d) ^ p := by
          rw [zcast_natCast, ← hS₀_pow, hS₀_def]
          have ha1 : a_d⁻¹ * a_d = 1 := inv_mul_cancel₀ ha_ne
          calc (d : L) * h.coeff d * Z₀ ^ d
              = (d : L) * h.coeff d * (a_d⁻¹ * a_d) * Z₀ ^ d := by rw [ha1, mul_one]
            _ = _ := by ring
        rw [harg, map_mul, map_mul, frobInv_zcast, zcast_natCast]
        have hfp : frobInv p 1 ((a_d ^ e * u₀ ^ d) ^ p) = a_d ^ e * u₀ ^ d := by
          apply (frobeniusEquiv L p).injective
          change (frobInv p 1 ((a_d ^ e * u₀ ^ d) ^ p)) ^ p = (a_d ^ e * u₀ ^ d) ^ p
          simpa [pow_one] using frobInv_pow_p_iter p 1 ((a_d ^ e * u₀ ^ d) ^ p)
        rw [hfp]
        have hu_split : u₀ ^ d * u₀⁻¹ = u₀ ^ (d - 1) := by
          have hd_eq : d = (d - 1) + 1 := by omega
          conv_lhs => rw [hd_eq, pow_succ, mul_assoc, mul_inv_cancel₀ hu₀, mul_one]
        calc (d : L) * lam * (a_d ^ e * u₀ ^ d) * u₀⁻¹
            = (d : L) * (a_d ^ e * (u₀ ^ d * u₀⁻¹)) * lam := by ring
          _ = _ := by rw [hu_split]
      have hsum_eq : T₁ + Tp = -((d : L) * (a_d ^ e * u₀ ^ (d - 1)) * wp p lam) := by
        rw [hT1_rew, hTp_rew]; unfold wp; ring
      -- Prove `wp p lam ≠ 0 ∧ addVal v (wp p lam) = 0` via `prod_sub_zcast_eq_wp`!
      have hwp_lam : wp p lam ≠ 0 ∧ addVal v (wp p lam) = 0 := by
        have hprod_p : (wp p lam) ^ p = ∏ c : ZMod p, (a_d⁻¹ * (h.coeff d - (zcast p c : L) * a_d)) := by
          rw [← prod_sub_zcast_eq_wp p lam, ← Finset.prod_pow]
          apply Finset.prod_congr rfl; intro c _
          rw [sub_pow_char, zcast_pow_p, hlam_p]
          have ha1 : a_d⁻¹ * a_d = 1 := inv_mul_cancel₀ ha_ne
          calc h.coeff d * a_d⁻¹ - (zcast p c : L)
              = h.coeff d * a_d⁻¹ - (zcast p c : L) * (a_d⁻¹ * a_d) := by rw [ha1, mul_one]
            _ = _ := by ring
        have hfac : ∀ c : ZMod p,
            a_d⁻¹ * (h.coeff d - (zcast p c : L) * a_d) ≠ 0 ∧
            addVal v (a_d⁻¹ * (h.coeff d - (zcast p c : L) * a_d)) = 0 := by
          intro c
          obtain ⟨hne_c, hval_c⟩ := hbd_res c
          refine ⟨mul_ne_zero (inv_ne_zero ha_ne) hne_c, ?_⟩
          rw [addVal_mul v (inv_ne_zero ha_ne) hne_c, CoupledAS.addVal_inv v ha_ne, hval_c, neg_add_cancel]
        have hprod_ne : (∏ c : ZMod p, (a_d⁻¹ * (h.coeff d - (zcast p c : L) * a_d))) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr (fun c _ => (hfac c).1)
        have hprod_val : ∀ s : Finset (ZMod p),
            (∏ c ∈ s, (a_d⁻¹ * (h.coeff d - (zcast p c : L) * a_d))) ≠ 0 ∧
            addVal v (∏ c ∈ s, (a_d⁻¹ * (h.coeff d - (zcast p c : L) * a_d))) = 0 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp [addVal_one]
          | insert a s ha ih =>
            rw [Finset.prod_insert ha]
            refine ⟨mul_ne_zero (hfac a).1 ih.1, ?_⟩
            rw [addVal_mul v (hfac a).1 ih.1, (hfac a).2, ih.2, add_zero]
        have hne : wp p lam ≠ 0 := fun hz => by
          rw [hz, zero_pow (Fact.out : p.Prime).ne_zero] at hprod_p
          exact hprod_ne hprod_p.symm
        have hval0 : addVal v (wp p lam) = 0 := by
          have h1 := congrArg (addVal v) hprod_p
          rw [addVal_pow v hne p, (hprod_val Finset.univ).2] at h1
          exact (mul_eq_zero.mp h1).resolve_left hp_pos.ne'
        exact ⟨hne, hval0⟩
      have hν₂_eq_S₀ : ν₂ = addVal v S₀ := by
        dsimp only [ν₂]; rw [hS₀_def, addVal_mul v ha_ne (pow_ne_zero d hZ₀_ne),
          addVal_pow v hZ₀_ne d, hbd_val]
      have hmin_eq : min (ν₂ + γ_S - addVal v u₀) (ν₂ / (p : ℝ) - addVal v u₀) =
          addVal v S₀ / (p : ℝ) - addVal v u₀ := by
        rw [hν₂_eq_S₀]
        have heq : addVal v S₀ + γ_S - addVal v u₀ = addVal v S₀ / (p : ℝ) - addVal v u₀ := by
          dsimp only [γ_S]; field_simp; ring
        rw [heq, min_self]
      rw [hsum_eq, hmin_eq]
      refine ⟨neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hd_ne
        (mul_ne_zero (pow_ne_zero e ha_ne) (pow_ne_zero (d - 1) hu₀))) hwp_lam.1), ?_⟩
      rw [addVal_neg, addVal_mul v (mul_ne_zero hd_ne (mul_ne_zero (pow_ne_zero e ha_ne) (pow_ne_zero (d - 1) hu₀))) hwp_lam.1,
        hwp_lam.2, add_zero, addVal_mul v hd_ne (mul_ne_zero (pow_ne_zero e ha_ne) (pow_ne_zero (d - 1) hu₀)),
        addVal_natCast_of_not_dvd v p hnd, zero_add,
        addVal_mul v (pow_ne_zero e ha_ne) (pow_ne_zero (d - 1) hu₀),
        addVal_pow v ha_ne e, addVal_pow v hu₀ (d - 1)]
      have haeu : (e : ℝ) * addVal v a_d + (d : ℝ) * addVal v u₀ = addVal v S₀ / (p : ℝ) := by
        rw [← addVal_pow v ha_ne e, ← addVal_pow v hu₀ d,
          ← addVal_mul v (pow_ne_zero e ha_ne) (pow_ne_zero d hu₀), haeu_val]
      have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := Nat.cast_sub hd1
      rw [hsub]; linarith
  have hrew : (asReduce p P).coeff 1 = (T₁ + Tp) + ((asReduce p P).coeff 1 - (T₁ + Tp)) := by ring
  rw [hrew]
  have happrox' : HasValGt v ((asReduce p P).coeff 1 - (T₁ + Tp)) (addVal v (T₁ + Tp)) := by
    rw [hsum_exact.2]; exact happrox
  have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hsum_exact.1 happrox'
  exact ⟨hne, hval.trans hsum_exact.2⟩

/-- **THEOREM 2A-2 (Flagship Uncollapsed-$f_2$ + Arbitrary-$f_3$ Surjectivity — ALL Primes $p \ge 2$,
ALL $\alpha \in L$, ALL Arbitrary $f_3 \in L[X]$!):**
Over ANY perfect rank-1 char-$p$ valued field $(L, v)$ with $\mathfrak{m}_L \subseteq \wp(L)$,
`HasHenselSimpleRoot v`, and nontrivial valuation:
for ANY uncollapsed $f_1 \in L[X]$ (`¬ IsCollapsedAt v p (shiftPoly f₁ x₀) r`),
ANY $f_2 \in L[X]$ not lying in $\mathbb{F}_p f_1 + (\text{collapsed at } r)$
(`∀ c : ZMod p, ¬ IsCollapsedAt v p (shiftPoly (f₂ - C (zcast p c) * f₁) x₀) r`),
**LITERALLY ANY** polynomial $f_3 \in L[X]$ (arbitrary degree, arbitrary slope ties!),
and **LITERALLY EVERY** $\alpha, \beta \in L$ (shallow OR arbitrarily deep!):
the open-ball Heisenberg system surjects onto **ALL of $L / \wp(L)$**! -/
theorem heisenberg_uncollapsed_f2_not_fp_f1_arbitrary_f3_surjective [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHenselRoot : HasHenselSimpleRoot v)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {f₁ f₂ : Polynomial L} (f₃ : Polynomial L) {x₀ : L} {r : ℝ}
    (huncol1 : ¬ IsCollapsedAt v p (shiftPoly f₁ x₀) r)
    (hf2_not_fp : ∀ c : ZMod p, ¬ IsCollapsedAt v p (shiftPoly (f₂ - Polynomial.C (zcast p c : L) * f₁) x₀) r)
    (α β : L) :
    ∃ x z₁ : L, HasValGt v (x - x₀) r ∧ wp p z₁ = f₁.eval x - α ∧
      ASEq p (z₁ * f₂.eval x + f₃.eval x) β := by
  classical
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  -- Step 1: Reduce `f₁` to AS-reduced `f₁'` via `heisenberg_reduce_f1_equiv`!
  obtain ⟨f₁', f₃', hf1'_sh, hred1, hcol1_iff, hcol2_iff, hequiv⟩ :=
    heisenberg_reduce_f1_equiv v p f₁ f₂ f₃ x₀ α r
  rw [hequiv β]
  have huncol1' : ¬ IsCollapsedAt v p (shiftPoly f₁' x₀) r := fun h => huncol1 (hcol1_iff.mp h)
  have hf2_not_fp' : ∀ c : ZMod p, ¬ IsCollapsedAt v p (shiftPoly (f₂ - Polynomial.C (zcast p c : L) * f₁') x₀) r :=
    fun c hc => hf2_not_fp c ((hcol2_iff c).mp hc)
  set g₁ := shiftPoly f₁' x₀
  obtain ⟨d, hedge1⟩ := exists_hasMinEdgeNonP_of_reduced_uncollapsed v p hred1 huncol1'
  have ⟨hd1, hnd, ha_ne, hμ1_neg, _, _⟩ := hedge1
  set a_d := g₁.coeff d
  -- Step 2: Pick `c₀ : ZMod p` so `h := asReduce p (shiftPoly (f₂ - C (zcast p c₀) * f₁') x₀)`
  -- has `HasMinEdgeNonP v p h r s` AND cannot cancel against `(d, a_d)`!
  set h₀ := asReduce p (shiftPoly f₂ x₀)
  have hex_c0 : ∃ (c₀ : ZMod p) (s : ℕ),
      let h := asReduce p (shiftPoly (f₂ - Polynomial.C (zcast p c₀ : L) * f₁') x₀)
      HasMinEdgeNonP v p h r s ∧
      ((s ≠ d) ∨ (s = d ∧ addVal v (h.coeff d) ≠ addVal v a_d) ∨
        (s = d ∧ addVal v (h.coeff d) = addVal v a_d ∧
          ∀ c : ZMod p, h.coeff d - (zcast p c : L) * a_d ≠ 0 ∧
            addVal v (h.coeff d - (zcast p c : L) * a_d) = addVal v a_d)) := by
    by_cases htie : ∃ c₁ : ZMod p, HasValGt v (h₀.coeff d - (zcast p c₁ : L) * a_d) (addVal v a_d)
    · obtain ⟨c₁, hc₁⟩ := htie
      let h := asReduce p (shiftPoly (f₂ - Polynomial.C (zcast p c₁ : L) * f₁') x₀)
      have huncol_h : ¬ IsCollapsedAt v p h r := by
        intro hc; apply hf2_not_fp' c₁
        intro j hj1 hndj; have := hc j hj1 hndj; rwa [asReduce_idempotent] at this
      obtain ⟨s, hs⟩ := exists_hasMinEdgeNonP_of_reduced_uncollapsed v p (asReduce_idempotent p _) huncol_h
      refine ⟨c₁, s, hs, ?_⟩
      by_cases hsd : s = d
      · right; left; refine ⟨hsd, ?_⟩
        have hcd : h.coeff d = h₀.coeff d - (zcast p c₁ : L) * a_d := by
          dsimp only [h, h₀, a_d, g₁]
          have hsh : shiftPoly (f₂ - Polynomial.C (zcast p c₁ : L) * f₁') x₀ =
              shiftPoly f₂ x₀ - Polynomial.C (zcast p c₁ : L) * shiftPoly f₁' x₀ := by
            unfold shiftPoly; simp [Polynomial.sub_comp, Polynomial.mul_comp]
          rw [hsh, asReduce_sub, asReduce_zcast_smul, hred1, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        rw [hcd]
        have hne_hd : h₀.coeff d - (zcast p c₁ : L) * a_d ≠ 0 := by
          rw [← hcd, ← hsd]; exact hs.2.2.1
        have hgt := hc₁.resolve_left hne_hd
        linarith
      · exact Or.inl hsd
    · push Not at htie
      have huncol_h0 : ¬ IsCollapsedAt v p h₀ r := by
        intro hc; have h0' := hf2_not_fp' 0
        simp only [map_zero, zero_mul, sub_zero] at h0'
        apply h0'; intro j hj1 hndj; have := hc j hj1 hndj; rwa [asReduce_idempotent] at this
      obtain ⟨s, hs⟩ := exists_hasMinEdgeNonP_of_reduced_uncollapsed v p (asReduce_idempotent p _) huncol_h0
      have hh_eq : asReduce p (shiftPoly (f₂ - Polynomial.C (zcast p (0 : ZMod p) : L) * f₁') x₀) = h₀ := by
        simp [h₀]
      refine ⟨0, s, by rwa [hh_eq], ?_⟩
      rw [hh_eq]
      by_cases hsd : s = d
      · by_cases hval_eq : addVal v (h₀.coeff d) = addVal v a_d
        · right; right; refine ⟨hsd, hval_eq, fun c => ?_⟩
          have hnotgt := htie c
          have hge : HasValGe v (h₀.coeff d - (zcast p c : L) * a_d) (addVal v a_d) := by
            apply CoupledAS.hasValGe_sub v (Or.inr (le_of_eq hval_eq.symm))
            simpa using CoupledAS.hasValGe_mul v (hasValGe_zcast v p c) (Or.inr le_rfl)
          have hne_c : h₀.coeff d - (zcast p c : L) * a_d ≠ 0 := fun hz => hnotgt (Or.inl hz)
          have hle_c : addVal v (h₀.coeff d - (zcast p c : L) * a_d) ≤ addVal v a_d := by
            by_contra hlt; push Not at hlt; exact hnotgt (Or.inr hlt)
          exact ⟨hne_c, le_antisymm hle_c (hge.resolve_left hne_c)⟩
        · exact Or.inr (Or.inl ⟨hsd, hval_eq⟩)
      · exact Or.inl hsd
  obtain ⟨c₀, s, hedge_h, hno_cancel_raw⟩ := hex_c0
  set h := asReduce p (shiftPoly (f₂ - Polynomial.C (zcast p c₀ : L) * f₁') x₀)
  have ⟨hs1, hns, hb_ne, _, _, _⟩ := hedge_h
  -- Step 3: Choose shell `Z₀ = a_d^m u₀^p` with `r < addVal v Z₀ < r + min ε₁ ε_h`,
  -- avoiding the single tie point `r₀ = (v(a_d) - v(b_s)) / (s - d)` when `s ≠ d`!
  obtain ⟨ε₁, hε₁_pos, hε₁_spec⟩ := exists_strict_dom_eps_of_minEdge v p hedge1
  obtain ⟨ε_h, hε_h_pos, hε_h_spec⟩ := exists_strict_dom_eps_of_minEdge v p hedge_h
  let ε : ℝ := min ε₁ ε_h
  have hε_pos : 0 < ε := lt_min hε₁_pos hε_h_pos
  obtain ⟨e, m, _, hpem⟩ := exists_coprime_pe_eq_one_add_md p hd1 hnd
  let bad_r : Finset ℝ :=
    if hsd : s ≠ d then {(addVal v a_d - addVal v (h.coeff s)) / ((s : ℝ) - (d : ℝ))} else ∅
  let bad_u : Finset ℝ := bad_r.image (fun r0 => (r0 - (m : ℝ) * addVal v a_d) / (p : ℝ))
  let a_lo : ℝ := (r - (m : ℝ) * addVal v a_d) / (p : ℝ)
  let a_hi : ℝ := (r + ε - (m : ℝ) * addVal v a_d) / (p : ℝ)
  obtain ⟨u₀, hu₀, hu₀_lo, hu₀_hi, hu₀_notbad⟩ :=
    exists_addVal_between_avoiding v p hNontriv
      (div_lt_div_of_pos_right (by linarith : r - (m : ℝ) * addVal v a_d < r + ε - (m : ℝ) * addVal v a_d) hp_pos)
      bad_u
  set Z₀ : L := a_d ^ m * u₀ ^ p
  have hZ₀_ne : Z₀ ≠ 0 := mul_ne_zero (pow_ne_zero m ha_ne) (pow_ne_zero p hu₀)
  have hZ₀_val : addVal v Z₀ = (m : ℝ) * addVal v a_d + (p : ℝ) * addVal v u₀ := by
    dsimp only [Z₀]; rw [addVal_mul v (pow_ne_zero m ha_ne) (pow_ne_zero p hu₀),
      addVal_pow v ha_ne m, addVal_pow v hu₀ p]
  have hr₀_gt : r < addVal v Z₀ := by linarith [(div_lt_iff₀ hp_pos).mp hu₀_lo]
  have hr₀_lt : addVal v Z₀ < r + ε := by linarith [(lt_div_iff₀ hp_pos).mp hu₀_hi]
  obtain ⟨hS₀_neg', γ_dom, hγ_dom, hdom1⟩ := hε₁_spec (addVal v Z₀) hr₀_gt (by linarith [min_le_left ε₁ ε_h])
  obtain ⟨hν₂_neg, γ_h, hγ_h, hdom_h_raw⟩ := hε_h_spec (addVal v Z₀) hr₀_gt (by linarith [min_le_right ε₁ ε_h])
  set S₀ : L := a_d * Z₀ ^ d
  have hS₀_ne : S₀ ≠ 0 := mul_ne_zero ha_ne (pow_ne_zero d hZ₀_ne)
  have hS₀_val : addVal v S₀ = addVal v a_d + (d : ℝ) * addVal v Z₀ := by
    dsimp only [S₀]; rw [addVal_mul v ha_ne (pow_ne_zero d hZ₀_ne), addVal_pow v hZ₀_ne d]
  have hS₀_neg : addVal v S₀ < 0 := by rwa [hS₀_val]
  have hS₀_pow : S₀ = (a_d ^ e * u₀ ^ d) ^ p := by
    dsimp only [S₀, Z₀]
    rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_succ', mul_pow, ← pow_mul, ← pow_mul,
      show m * d + 1 = p * e by omega, mul_comm d p, mul_comm e p]
  have haeu_val : addVal v (a_d ^ e * u₀ ^ d) = addVal v S₀ / (p : ℝ) := by
    have haeu_ne : a_d ^ e * u₀ ^ d ≠ 0 := mul_ne_zero (pow_ne_zero e ha_ne) (pow_ne_zero d hu₀)
    have hh := congrArg (addVal v) hS₀_pow
    rw [addVal_pow v haeu_ne p] at hh
    exact eq_div_of_mul_eq hp_pos.ne' (by linarith)
  have hdom_h : ∀ j : ℕ, 1 ≤ j → j ≠ s →
      HasValGe v (h.coeff j * Z₀ ^ j) (addVal v (h.coeff s) + (s : ℝ) * addVal v Z₀ + γ_h) := by
    intro j hj1 hjs
    have hm := CoupledAS.hasValGe_mul v (hdom_h_raw j hj1 hjs)
      (Or.inr (le_of_eq (addVal_pow v hZ₀_ne j).symm))
    exact CoupledAS.hasValGe_mono v (by ring_nf; exact le_rfl) hm
  -- Verify `hno_cancel` at `Z₀`!
  have hno_cancel :
      (addVal v (h.coeff s) + (s : ℝ) * addVal v Z₀ ≠ addVal v S₀) ∨
      (s = d ∧ addVal v (h.coeff d) = addVal v a_d ∧
        ∀ c : ZMod p, h.coeff d - (zcast p c : L) * a_d ≠ 0 ∧
          addVal v (h.coeff d - (zcast p c : L) * a_d) = addVal v a_d) := by
    rcases hno_cancel_raw with hsd | ⟨rfl, hval_ne⟩ | hres
    · left; intro heq
      rw [hS₀_val] at heq
      have hsd_r : (s : ℝ) - (d : ℝ) ≠ 0 := by
        intro h0; apply hsd; exact_mod_cast (sub_eq_zero.mp h0)
      have hr0_eq : addVal v Z₀ = (addVal v a_d - addVal v (h.coeff s)) / ((s : ℝ) - (d : ℝ)) :=
        eq_div_of_mul_eq hsd_r (by linarith)
      apply hu₀_notbad
      apply Finset.mem_image.mpr
      refine ⟨addVal v Z₀, ?_, ?_⟩
      · dsimp only [bad_r]; rw [dite_eq_left hsd]; exact Finset.mem_singleton.mpr hr0_eq
      · rw [hZ₀_val]; field_simp; ring
    · left; rw [hS₀_val]; intro heq; apply hval_ne; linarith
    · exact Or.inr hres
  -- Step 4: Absorb arbitrarily deep `α` via `approx_bounded_wp_supercritical_iff`!
  let c₀_α : L := -(α - g₁.coeff 0)
  let B : ℝ := max 1 (|addVal v c₀_α| + 1)
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hc₀_ge : HasValGe v c₀_α (min (-(p : ℝ) * B) (addVal v S₀ / 2)) := by
    by_cases hc : c₀_α = 0
    · exact Or.inl hc
    · right
      have h1 : -|addVal v c₀_α| ≤ addVal v c₀_α := neg_abs_le _
      have h2 : |addVal v c₀_α| + 1 ≤ B := le_max_right _ _
      exact le_trans (min_le_left _ _) (by nlinarith)
  obtain ⟨z₁α, _, hz₁α_err⟩ :=
    (approx_bounded_wp_supercritical_iff v p hB_pos (by linarith : addVal v S₀ / 2 < 0) c₀_α).mpr hc₀_ge
  let γ_α : ℝ := -addVal v S₀ / 2
  have hγ_α : 0 < γ_α := by dsimp only [γ_α]; linarith
  have hresα : HasValGe v (wp p z₁α + (α - g₁.coeff 0)) (addVal v S₀ + γ_α) := by
    have hrew : wp p z₁α + (α - g₁.coeff 0) = wp p z₁α - c₀_α := by dsimp only [c₀_α]; ring
    have hval : addVal v S₀ + γ_α = addVal v S₀ / 2 := by dsimp only [γ_α]; ring
    rw [hrew, hval]; exact hz₁α_err
  -- Also `z₁α + 1` satisfies the EXACT SAME `wp p (z₁α + 1) = wp p z₁α`!
  have hwp_shift1 : wp p (z₁α + 1) = wp p z₁α := by
    rw [wp_add, (wp_eq_zero_iff_exists_zcast p (1 : L)).mpr ⟨1, by simp⟩, add_zero]
  have hresα1 : HasValGe v (wp p (z₁α + 1) + (α - g₁.coeff 0)) (addVal v S₀ + γ_α) := by
    rwa [hwp_shift1]
  -- Step 5: Pick `η > 0` small enough for `γ₁ = p * η ≤ γ_b` and `η < gap`!
  set ν₂ : ℝ := addVal v (h.coeff s) + (s : ℝ) * addVal v Z₀
  set γ_S : ℝ := -(p - 1 : ℝ) * addVal v S₀ / (p : ℝ)
  have hγS_pos : 0 < γ_S := div_pos (by nlinarith) hp_pos
  let γ_b : ℝ := min (min γ_dom γ_α) γ_S
  have hγb_pos : 0 < γ_b := lt_min (lt_min hγ_dom hγ_α) hγS_pos
  let gap_p2 : ℝ := ((p : ℝ) - 1) * (-ν₂) / ((p : ℝ) ^ 2)
  have hgap_pos : 0 < gap_p2 := div_pos (by nlinarith) (pow_pos hp_pos 2)
  have hν₂_neg_pos : 0 < -ν₂ := by linarith
  let η : ℝ := min (min (γ_b / (2 * (p : ℝ))) (gap_p2 / 2)) ((-ν₂) / (2 * (p : ℝ)))
  have hη_pos : 0 < η := lt_min (lt_min (by positivity) (by linarith)) (by positivity)
  have hpη_le_γb : (p : ℝ) * η ≤ γ_b := by
    have h1 : η ≤ γ_b / (2 * (p : ℝ)) := le_trans (min_le_left _ _) (min_le_left _ _)
    have h2 : (p : ℝ) * (γ_b / (2 * (p : ℝ))) = γ_b / 2 := by field_simp
    nlinarith
  have hη_lt_gap : η < gap_p2 := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith)
  have hη_lt_νp : η < (-ν₂) / (p : ℝ) := by
    have h1 : η ≤ (-ν₂) / (2 * (p : ℝ)) := min_le_right _ _
    have hpos : 0 < (-ν₂) / (p : ℝ) := div_pos (by linarith) hp_pos
    have h2 : (-ν₂) / (2 * (p : ℝ)) = ((-ν₂) / (p : ℝ)) / 2 := by ring
    linarith
  -- Apply `chord_newton_general_transfer` for BOTH `z₁α` AND `z₁α + 1`!
  obtain ⟨_, hEf_dom, hC_gb, K₀_0, htr0⟩ :=
    chord_newton_general_transfer v p hHensel hHenselRoot hNontriv hd1 hnd hpem hu₀ ha_ne
      hr₀_gt hS₀_neg hγ_dom hdom1 hγ_α hresα hη_pos (m_r := 1) (q := 0) (fun _ => f₂) (fun _ => f₃') Fin.elim0
  obtain ⟨_, _, _, K₀_1, htr1⟩ :=
    chord_newton_general_transfer v p hHensel hHenselRoot hNontriv hd1 hnd hpem hu₀ ha_ne
      hr₀_gt hS₀_neg hγ_dom hdom1 hγ_α hresα1 hη_pos (m_r := 1) (q := 0) (fun _ => f₂) (fun _ => f₃') Fin.elim0
  let K : ℕ := max (max K₀_0 K₀_1) 1
  have hKK0 : K₀_0 ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKK1 : K₀_1 ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hK1 : 1 ≤ K := le_max_right _ _
  -- Note `C_delta` for `z₁α + 1` is IDENTICAL to `C_delta` for `z₁α` because `wp p (z₁α + 1) = wp p z₁α`!
  set E_fixed : Polynomial L :=
    ∑ j ∈ g₁.support.filter (fun j => 1 ≤ j ∧ j ≠ d),
      Polynomial.monomial j (S₀⁻¹ * (g₁.coeff j * Z₀ ^ j))
  set C_delta : Polynomial L :=
    Polynomial.C (S₀⁻¹ * (wp p z₁α + (α - g₁.coeff 0))) +
    ((1 + Polynomial.C (u₀⁻¹ ^ p) * Polynomial.X ^ p) ^ d - 1) -
    Polynomial.C (S₀⁻¹ * a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d
  set W_K := chordNewtonPoly d E_fixed C_delta K
  set Z_K := Polynomial.C Z₀ * W_K
  set γ₁ : ℝ := min (min γ_dom γ_α) (min γ_S ((p : ℝ) * η))
  have hγ₁_eq : γ₁ = (p : ℝ) * η := by
    have h1 : γ_b = min (min γ_dom γ_α) γ_S := rfl
    dsimp only [γ₁]
    have h2 : min (min γ_dom γ_α) (min γ_S ((p : ℝ) * η)) = min γ_b ((p : ℝ) * η) := by
      dsimp only [γ_b]; exact (min_assoc _ _ _).symm
    rw [h2, min_eq_right hpη_le_γb]
  have hcα_ge : HasValGe v (S₀⁻¹ * (wp p z₁α + (α - g₁.coeff 0))) γ_α := by
    have hm := CoupledAS.hasValGe_mul v (Or.inr (le_of_eq (CoupledAS.addVal_inv v hS₀_ne).symm)) hresα
    exact CoupledAS.hasValGe_mono v (by linarith) hm
  have hC_gb' : HasGaussBound v C_delta (addVal v u₀ + η) γ₁ := hC_gb
  -- Step 6: Prove `¬ IsCollapsedAt v p (h.comp Z_K) (addVal v u₀ + η)`!
  have hh_exact := eval_poly_on_chordNewton_coeff1_exact v p hd1 hnd hs1 hns hK1
    ha_ne hu₀ hZ₀_ne hS₀_ne rfl hS₀_pow hS₀_neg haeu_val rfl hγ_dom hγ_α hη_pos hEf_dom hcα_ge
    hγ₁_eq (by rw [hγ₁_eq]; exact hpη_le_γb) hC_gb' hb_ne hν₂_neg hγ_h hdom_h hη_lt_gap hno_cancel
  have hh_notcol : ¬ IsCollapsedAt v p (h.comp Z_K) (addVal v u₀ + η) := by
    intro hcol
    have hc1 := hcol 1 le_rfl (Nat.Prime.not_dvd_one (Fact.out : p.Prime))
    have hge := hc1.resolve_left hh_exact.1
    rw [hh_exact.2] at hge
    have hle : min (ν₂ + γ_S - addVal v u₀) (ν₂ / (p : ℝ) - addVal v u₀) ≤ ν₂ / (p : ℝ) - addVal v u₀ :=
      min_le_right _ _
    push_cast at hge
    have hneg := neg_div (p : ℝ) ν₂
    linarith
  -- Step 7: Sheet-shift! `g₂(Z_K)` is NOT collapsed at `addVal v u₀ + η`!
  obtain ⟨hg1_col, htr0_sol⟩ := htr0 K hKK0
  obtain ⟨_, htr1_sol⟩ := htr1 K hKK1
  have hf2_comp_notcol : ¬ IsCollapsedAt v p ((shiftPoly f₂ x₀).comp Z_K) (addVal v u₀ + η) := by
    intro hcol2
    apply hh_notcol
    have hsh_sub : shiftPoly (f₂ - Polynomial.C (zcast p c₀ : L) * f₁') x₀ =
        shiftPoly f₂ x₀ - Polynomial.C (zcast p c₀ : L) * g₁ := by
      dsimp only [g₁]; unfold shiftPoly; simp [Polynomial.sub_comp, Polynomial.mul_comp]
    obtain ⟨U_h, hU_h⟩ := asReduce_sub_mem_wp_poly p (shiftPoly (f₂ - Polynomial.C (zcast p c₀ : L) * f₁') x₀)
    have hdiff_wp : InWP p (h.comp Z_K - (shiftPoly (f₂ - Polynomial.C (zcast p c₀ : L) * f₁') x₀).comp Z_K) := by
      refine ⟨-(U_h.comp Z_K), ?_⟩
      rw [wp_neg]
      have hwp_comp : wp p (U_h.comp Z_K) = (wp p U_h).comp Z_K := by
        unfold wp; simp [Polynomial.sub_comp, Polynomial.pow_comp]
      rw [hwp_comp, hU_h, Polynomial.sub_comp]; ring
    apply isCollapsedAt_of_asEq_poly v p hdiff_wp
    rw [hsh_sub, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp]
    have hneg_col : IsCollapsedAt v p (Polynomial.C (zcast p (-c₀) : L) * g₁.comp Z_K) (addVal v u₀ + η) :=
      isCollapsedAt_zcast_smul v p (-c₀) hg1_col
    have hrew : (shiftPoly f₂ x₀).comp Z_K - Polynomial.C (zcast p c₀ : L) * g₁.comp Z_K =
        (shiftPoly f₂ x₀).comp Z_K + Polynomial.C (zcast p (-c₀) : L) * g₁.comp Z_K := by
      rw [zcast_neg, map_neg]; ring
    rw [hrew]
    exact isCollapsedAt_add v p hcol2 hneg_col
  -- Step 8: Define `Q₀` (sheet `z₁α`) and `Q₁` (sheet `z₁α + 1`), note `Q₁ - Q₀ = (shiftPoly f₂ x₀).comp Z_K`!
  set z1_poly0 := Polynomial.C z₁α + Polynomial.C (a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d
  set z1_poly1 := Polynomial.C (z₁α + 1) + Polynomial.C (a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d
  set Q₀ := z1_poly0 * (shiftPoly f₂ x₀).comp Z_K + (shiftPoly f₃' x₀).comp Z_K
  set Q₁ := z1_poly1 * (shiftPoly f₂ x₀).comp Z_K + (shiftPoly f₃' x₀).comp Z_K
  have hQ_diff : Q₁ - Q₀ = (shiftPoly f₂ x₀).comp Z_K := by
    dsimp only [Q₁, Q₀, z1_poly1, z1_poly0]; rw [map_add, map_one]; ring
  have hnot_both : ¬ IsCollapsedAt v p Q₀ (addVal v u₀ + η) ∨ ¬ IsCollapsedAt v p Q₁ (addVal v u₀ + η) := by
    by_contra hboth; push Not at hboth
    apply hf2_comp_notcol
    rw [← hQ_diff]
    have hrew : Q₁ - Q₀ = Q₁ + Polynomial.C (zcast p (-1 : ZMod p) : L) * Q₀ := by
      rw [zcast_neg, zcast_one, map_neg, map_one]; ring
    rw [hrew]
    exact isCollapsedAt_add v p hboth.2 (isCollapsedAt_zcast_smul v p (-1) hboth.1)
  have hbot_of_notcol : ∀ (Q_row : Polynomial L), ¬ IsCollapsedAt v p Q_row (addVal v u₀ + η) →
      collapsedSubspace v p
        (Fin.append (fun _ : Fin 1 => Q_row)
          (fun j : Fin 0 => (shiftPoly (Fin.elim0 j) x₀).comp Z_K)) (addVal v u₀ + η) = ⊥ := by
    intro Q_row hnc
    rw [Submodule.eq_bot_iff]; intro c hc
    funext i; have hi0 : i = 0 := Fin.eq_zero i; subst hi0
    by_contra hc0
    have hmem := (collapsedSubspace v p _ (addVal v u₀ + η)).smul_mem (c 0)⁻¹ hc
    have hlin : linComb p
        (Fin.append (fun _ : Fin 1 => Q_row)
          (fun j : Fin 0 => (shiftPoly (Fin.elim0 j) x₀).comp Z_K)) ((c 0)⁻¹ • c) = Q_row := by
      unfold linComb; rw [Fin.sum_univ_one]
      have h0eq : (0 : Fin (1 + 0)) = Fin.castAdd 0 (0 : Fin 1) := rfl
      rw [h0eq, Fin.append_left]
      have hsc : ((c (Fin.castAdd 0 (0 : Fin 1)))⁻¹ • c) (Fin.castAdd 0 (0 : Fin 1)) = 1 :=
        inv_mul_cancel₀ hc0
      rw [hsc, zcast_one, map_one, one_mul]
    change IsCollapsedAt v p _ (addVal v u₀ + η) at hmem
    rw [hlin] at hmem; exact hnc hmem
  rcases hnot_both with hnc0 | hnc1
  · obtain ⟨x, z₁, hx, _, _, hwp1, hrow2, _⟩ := htr0_sol (hbot_of_notcol Q₀ hnc0) (fun _ => β) Fin.elim0
    exact ⟨x, z₁, hx, hwp1, by simpa using hrow2 0⟩
  · have htr1_sol' : collapsedSubspace v p
        (Fin.append (fun _ : Fin 1 => Q₁)
          (fun j : Fin 0 => (shiftPoly (Fin.elim0 j) x₀).comp Z_K)) (addVal v u₀ + η) = ⊥ →
        ∀ (β' : Fin 1 → L) (γ_t : Fin 0 → L),
          ∃ x z₁ : L, HasValGt v (x - x₀) r ∧
            x - x₀ ≠ 0 ∧ addVal v (x - x₀) = addVal v Z₀ ∧
            wp p z₁ = f₁'.eval x - α ∧
            (∀ i : Fin 1, ASEq p (z₁ * f₂.eval x + f₃'.eval x) (β' i)) ∧
            (∀ j : Fin 0, ASEq p ((Fin.elim0 j : Polynomial L).eval x) (γ_t j)) := by
      simpa only [hwp_shift1] using htr1_sol
    obtain ⟨x, z₁, hx, _, _, hwp1, hrow2, _⟩ := htr1_sol' (hbot_of_notcol Q₁ hnc1) (fun _ => β) Fin.elim0
    exact ⟨x, z₁, hx, hwp1, by simpa using hrow2 0⟩

/-- **Helper: Peel Collapsed `f₂` to Constant `f₂.eval x₀` on a Shrunken Ball `B°(x₀, r₁)`:**
Given `HasMinEdgeNonP v p (shiftPoly f₁ x₀) r d` and `IsCollapsedAt v p (shiftPoly f₂ x₀) r`,
produces `r₁ > r` (still satisfying `HasMinEdgeNonP v p (shiftPoly f₁ x₀) r₁ d`) and a polynomial
`f₃_new` such that ANY solution of the pure-constant system with `C (f₂.eval x₀)` and `f₃_new` on
`B°(x₀, r₁)` gives a solution of the original `(f₁, f₂, f₃)` system on `B°(x₀, r)`! -/
theorem heisenberg_peel_collapsed_f2_to_const [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    {f₁ f₂ : Polynomial L} (f₃ : Polynomial L) {x₀ : L} {r : ℝ} {d : ℕ}
    (hedge1 : HasMinEdgeNonP v p (shiftPoly f₁ x₀) r d)
    (hcol2 : IsCollapsedAt v p (shiftPoly f₂ x₀) r) (α : L) :
    ∃ (r₁ : ℝ) (f₃_new : Polynomial L),
      r < r₁ ∧
      HasMinEdgeNonP v p (shiftPoly f₁ x₀) r₁ d ∧
      ∀ β : L,
        (∃ x z₁ : L, HasValGt v (x - x₀) r₁ ∧ wp p z₁ = f₁.eval x - α ∧
          ASEq p (z₁ * f₂.eval x₀ + f₃_new.eval x) β) →
        (∃ x z₁ : L, HasValGt v (x - x₀) r ∧ wp p z₁ = f₁.eval x - α ∧
          ASEq p (z₁ * f₂.eval x + f₃.eval x) β) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  obtain ⟨ε₁, hε₁_pos, hε₁_spec⟩ := exists_strict_dom_eps_of_minEdge v p hedge1
  let r₁ : ℝ := r + ε₁ / 2
  have hr₁_gt : r < r₁ := by dsimp only [r₁]; linarith
  have hr₁_lt : r₁ < r + ε₁ := by dsimp only [r₁]; linarith
  obtain ⟨hneg1, γ_dom, hγ_dom, hdom1⟩ := hε₁_spec r₁ hr₁_gt hr₁_lt
  have hedge1' : HasMinEdgeNonP v p (shiftPoly f₁ x₀) r₁ d := by
    refine ⟨hedge1.1, hedge1.2.1, hedge1.2.2.1, hneg1, ?_, ?_⟩
    · intro j hj1
      by_cases hjd : j = d
      · subst hjd; exact Or.inr (by ring_nf; exact le_rfl)
      · exact CoupledAS.hasValGe_mono v (by linarith) (hdom1 j hj1 hjd)
    · intro j hj1 hjlt
      exact hasValGe_imp_hasValGt v (by linarith) (hdom1 j hj1 (by omega))
  -- Leibniz-peel `f₂` into `C (f₂.eval x₀) + ε₂`, where `ε₂` has val `≥ r₁ - r > 0` on `B°(x₀, r₁)`!
  let g₂ : Polynomial L := shiftPoly f₂ x₀
  obtain ⟨P, hP⟩ := asReduce_sub_mem_wp_poly p g₂
  let γ : Polynomial L := shiftPoly P (-x₀)
  let ε₂ : Polynomial L := (f₂ - wp p γ) - Polynomial.C (f₂.eval x₀)
  have hγ_sh : shiftPoly γ x₀ = P := by dsimp only [γ]; simpa using shiftPoly_comp_neg P (-x₀)
  have hε₂_sh : shiftPoly ε₂ x₀ = asReduce p g₂ - Polynomial.C (g₂.coeff 0) := by
    have h1 : shiftPoly (f₂ - wp p γ) x₀ = g₂ - wp p P := by
      dsimp only [g₂]; rw [← hγ_sh]; unfold shiftPoly wp
      simp [Polynomial.sub_comp, Polynomial.pow_comp]
    have h2 : shiftPoly ε₂ x₀ = shiftPoly (f₂ - wp p γ) x₀ - Polynomial.C (f₂.eval x₀) := by
      dsimp only [ε₂]; unfold shiftPoly; simp [Polynomial.sub_comp]
    have h0 : g₂.coeff 0 = f₂.eval x₀ := by
      rw [Polynomial.coeff_zero_eq_eval_zero, shiftPoly_eval, add_zero]
    rw [h2, h1, hP, h0]; ring
  have hε₂_pos : ∀ x : L, HasValGt v (x - x₀) r₁ → HasValGe v (ε₂.eval x) (r₁ - r) := by
    intro x hx
    have hev : ε₂.eval x = (shiftPoly ε₂ x₀).eval (x - x₀) := by
      rw [shiftPoly_eval]; simp [add_sub_cancel]
    rw [hev, Polynomial.eval_eq_sum]; apply hasValGe_sum; intro n _
    have hgb : HasValGe v ((shiftPoly ε₂ x₀).coeff n) ((r₁ - r) - (n : ℝ) * r₁) := by
      rw [hε₂_sh]
      by_cases hn0 : n = 0
      · subst hn0; rw [Polynomial.coeff_sub, asReduce_coeff_zero, Polynomial.coeff_C_zero, sub_self]
        exact hasValGe_zero v _
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        rw [Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right_iff.mpr (fun h0 => absurd h0 hn0), sub_zero]
        by_cases hd : p ∣ n
        · rw [asReduce_coeff_dvd p g₂ hn0 hd]; exact hasValGe_zero v _
        · have hge := hcol2 n hn1 hd
          have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          exact CoupledAS.hasValGe_mono v (by nlinarith) hge
    have hm := CoupledAS.hasValGe_mul v hgb (CoupledAS.hasValGe_pow v (hasValGt_imp_hasValGe v hx) n)
    exact CoupledAS.hasValGe_mono v (by ring_nf; exact le_rfl) hm
  -- Uniform lower bound for `f₁.eval x - α` on `B°(x₀, r₁)` so we can Frobenius-peel `z₁ * ε₂(x)`!
  obtain ⟨C₁, hC₁⟩ := exists_poly_val_lower_bound v (shiftPoly (f₁ - Polynomial.C α) x₀) r₁
  let B : ℝ := max 0 (-C₁)
  have hB0 : 0 ≤ B := le_max_left _ _
  have hB_le : -B ≤ C₁ := by have := le_max_right (0 : ℝ) (-C₁); dsimp only [B]; linarith
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (B / (r₁ - r))
  have hN : B < (p : ℝ) ^ N * (r₁ - r) := by
    have h1 : B < (N : ℝ) * (r₁ - r) := (div_lt_iff₀ (sub_pos.mpr hr₁_gt)).mp hN_gt
    have h2 : (N : ℝ) ≤ (p : ℝ) ^ N := by
      exact_mod_cast le_trans (Nat.lt_two_pow_self (n := N)).le
        (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le N)
    nlinarith
  let f₃_new : Polynomial L :=
    (f₃ - γ ^ p * (f₁ - Polynomial.C α)) +
      (f₁ - Polynomial.C α) * ∑ j ∈ Finset.range N, ε₂ ^ (p ^ (j + 1))
  refine ⟨r₁, f₃_new, hr₁_gt, hedge1', fun β => ?_⟩
  rintro ⟨x, z₁, hx₁, hwp1, hrow_const⟩
  have hx : HasValGt v (x - x₀) r := hasValGt_mono v hr₁_gt.le hx₁
  have hA_ge : HasValGe v (f₁.eval x - α) (-B) := by
    have hev := hC₁ (x - x₀) (hasValGt_imp_hasValGe v hx₁)
    have hrew : (shiftPoly (f₁ - Polynomial.C α) x₀).eval (x - x₀) = f₁.eval x - α := by
      rw [shiftPoly_eval]; simp [add_sub_cancel]
    rw [hrew] at hev; exact CoupledAS.hasValGe_mono v hB_le hev
  have hz₁_ge : HasValGe v z₁ (-B) := hasValGe_of_wp_hasValGe_neg v p hB0 (by rwa [hwp1])
  have helim := heisenberg_pos_val_f2_eliminates_z1 v p hHensel hwp1 hz₁_ge
    (hε₂_pos x hx₁) hN (c := z₁ * f₂.eval x₀ + (f₃ - γ ^ p * (f₁ - Polynomial.C α)).eval x)
  have hrow_peeled : ASEq p (z₁ * (f₂ - wp p γ).eval x + (f₃ - γ ^ p * (f₁ - Polynomial.C α)).eval x) β := by
    have h1 : z₁ * (f₂ - wp p γ).eval x + (f₃ - γ ^ p * (f₁ - Polynomial.C α)).eval x =
        z₁ * ε₂.eval x + (z₁ * f₂.eval x₀ + (f₃ - γ ^ p * (f₁ - Polynomial.C α)).eval x) := by
      dsimp only [ε₂]; simp only [Polynomial.eval_sub, Polynomial.eval_C]; ring
    have h2 : (z₁ * f₂.eval x₀ + (f₃ - γ ^ p * (f₁ - Polynomial.C α)).eval x) +
        (f₁.eval x - α) * ∑ j ∈ Finset.range N, (ε₂.eval x) ^ (p ^ (j + 1)) =
        z₁ * f₂.eval x₀ + f₃_new.eval x := by
      dsimp only [f₃_new]
      rw [Polynomial.eval_add, Polynomial.eval_mul]
      have hfa : (f₁ - Polynomial.C α).eval x = f₁.eval x - α := by simp
      have hsum : (∑ j ∈ Finset.range N, ε₂ ^ (p ^ (j + 1))).eval x =
          ∑ j ∈ Finset.range N, (ε₂.eval x) ^ (p ^ (j + 1)) := by
        change (Polynomial.evalRingHom x) _ = _; rw [map_sum]; simp
      rw [hfa, hsum]; ring
    rw [h1]
    exact asEq_trans p helim (by rw [h2]; exact hrow_const)
  have hback := (heisenberg_leibniz_equiv_pointwise p (fun _ : Fin 1 => f₂) (fun _ : Fin 1 => f₃)
    (fun _ : Fin 1 => γ) α (fun _ : Fin 1 => β) x z₁ hwp1).mpr (fun _ => hrow_peeled)
  exact ⟨x, z₁, hx, hwp1, hback 0⟩

/-- Helper: a single uncollapsed polynomial gives `collapsedSubspace = ⊥` for `Fin (1 + 0)`. -/
lemma collapsedSubspace_fin1_eq_bot [PerfectRing L p] {Q : Fin (1 + 0) → Polynomial L} {ρ : ℝ}
    (hnot : ¬ IsCollapsedAt v p (Q 0) ρ) :
    collapsedSubspace v p Q ρ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro cv hcv
  funext i; have hi0 : i = 0 := Fin.eq_zero i; subst hi0
  by_contra hc0
  have hmem := (collapsedSubspace v p Q ρ).smul_mem (cv 0)⁻¹ hcv
  have hlin : linComb p Q ((cv 0)⁻¹ • cv) = Q 0 := by
    unfold linComb; rw [Fin.sum_univ_one]
    have hsc : ((cv 0)⁻¹ • cv) 0 = 1 := inv_mul_cancel₀ hc0
    rw [hsc, zcast_one, map_one, one_mul]
  change IsCollapsedAt v p (linComb p Q ((cv 0)⁻¹ • cv)) ρ at hmem
  rw [hlin] at hmem; exact hnot hmem

/-- Private helper for Case B of Theorem 2A-3: constant `c ≠ 0` with `v(c) ≤ 0`, reduced `f₁'`
with minimal edge `d`, and `h₃ = asReduce(shiftPoly f₃_2 x₀)` uncollapsed with `h₃.coeff d = 0`. -/
private theorem heisenberg_const_f2_uncollapsed_h3_surjective [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHenselRoot : HasHenselSimpleRoot v)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {f₁' f₃_2 : Polynomial L} {x₀ c : L} {r₁ : ℝ} {d : ℕ}
    (hedge1' : HasMinEdgeNonP v p (shiftPoly f₁' x₀) r₁ d)
    (hc_ne : c ≠ 0) (hc_val_le0 : addVal v c ≤ 0)
    (hh3_cd : (asReduce p (shiftPoly f₃_2 x₀)).coeff d = 0)
    (hcol3 : ¬ IsCollapsedAt v p (asReduce p (shiftPoly f₃_2 x₀)) r₁)
    (α β : L) :
    ∃ x z₁ : L, HasValGt v (x - x₀) r₁ ∧ wp p z₁ = f₁'.eval x - α ∧
      ASEq p (z₁ * c + f₃_2.eval x) β := by
  classical
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  set g₁ := shiftPoly f₁' x₀
  set a_d := g₁.coeff d
  have ⟨hd1, hnd, ha_ne, _, _, _⟩ := hedge1'
  have hd_ne : (d : L) ≠ 0 := fun hz => hnd ((CharP.cast_eq_zero_iff L p d).mp hz)
  set h₃ := asReduce p (shiftPoly f₃_2 x₀)
  obtain ⟨s, hedge3⟩ := exists_hasMinEdgeNonP_of_reduced_uncollapsed v p (asReduce_idempotent p _) hcol3
  have ⟨hs1, hns, hb_ne, _, _, _⟩ := hedge3
  have hsd : s ≠ d := fun heq => hb_ne (by rw [heq, hh3_cd])
  obtain ⟨ε₁, hε₁_pos, hε₁_spec⟩ := exists_strict_dom_eps_of_minEdge v p hedge1'
  obtain ⟨ε₃, hε₃_pos, hε₃_spec⟩ := exists_strict_dom_eps_of_minEdge v p hedge3
  let ε : ℝ := min ε₁ ε₃
  have hε_pos : 0 < ε := lt_min hε₁_pos hε₃_pos
  obtain ⟨e, m, _, hpem⟩ := exists_coprime_pe_eq_one_add_md p hd1 hnd
  let sd_r : ℝ := (s : ℝ) - (d : ℝ)
  have hsd_r : sd_r ≠ 0 := by
    dsimp only [sd_r]; intro heq
    have : (s : ℝ) = (d : ℝ) := sub_eq_zero.mp heq
    exact hsd (Nat.cast_injective this)
  let bad_r : Finset ℝ :=
    { (addVal v a_d - addVal v (h₃.coeff s)) / sd_r,
      (addVal v c + addVal v a_d - addVal v (h₃.coeff s)) / sd_r,
      ((p : ℝ) * addVal v c + addVal v a_d - addVal v (h₃.coeff s)) / sd_r }
  let bad_u : Finset ℝ := bad_r.image fun r₀ => (r₀ - (m : ℝ) * addVal v a_d) / (p : ℝ)
  obtain ⟨u₀, hu₀, hu₀_lo, hu₀_hi, hu₀_notbad⟩ :=
    exists_addVal_between_avoiding v p hNontriv
      (div_lt_div_of_pos_right (by linarith : r₁ - (m : ℝ) * addVal v a_d < r₁ + ε - (m : ℝ) * addVal v a_d) hp_pos)
      bad_u
  set Z₀ : L := a_d ^ m * u₀ ^ p
  have hZ₀_ne : Z₀ ≠ 0 := mul_ne_zero (pow_ne_zero m ha_ne) (pow_ne_zero p hu₀)
  have hZ₀_val : addVal v Z₀ = (m : ℝ) * addVal v a_d + (p : ℝ) * addVal v u₀ := by
    dsimp only [Z₀]; rw [addVal_mul v (pow_ne_zero m ha_ne) (pow_ne_zero p hu₀),
      addVal_pow v ha_ne m, addVal_pow v hu₀ p]
  have hr₀_gt : r₁ < addVal v Z₀ := by
    have h1 := (div_lt_iff₀ hp_pos).mp hu₀_lo; rw [hZ₀_val]; linarith
  have hr₀_lt : addVal v Z₀ < r₁ + ε := by
    have h1 := (lt_div_iff₀ hp_pos).mp hu₀_hi; rw [hZ₀_val]; linarith
  obtain ⟨hS₀_neg', γ_dom, hγ_dom, hdom1⟩ := hε₁_spec (addVal v Z₀) hr₀_gt (lt_of_lt_of_le hr₀_lt (by dsimp only [ε]; linarith [min_le_left ε₁ ε₃]))
  obtain ⟨hν₃_neg, γ₃, hγ₃, hdom3_raw⟩ := hε₃_spec (addVal v Z₀) hr₀_gt (lt_of_lt_of_le hr₀_lt (by dsimp only [ε]; linarith [min_le_right ε₁ ε₃]))
  set S₀ : L := a_d * Z₀ ^ d
  have hS₀_ne : S₀ ≠ 0 := mul_ne_zero ha_ne (pow_ne_zero d hZ₀_ne)
  have hS₀_val : addVal v S₀ = addVal v a_d + (d : ℝ) * addVal v Z₀ := by
    dsimp only [S₀]; rw [addVal_mul v ha_ne (pow_ne_zero d hZ₀_ne), addVal_pow v hZ₀_ne d]
  have hS₀_neg : addVal v S₀ < 0 := by rwa [hS₀_val]
  have hS₀_pow : S₀ = (a_d ^ e * u₀ ^ d) ^ p := by
    dsimp only [S₀, Z₀]
    rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_succ', mul_pow, ← pow_mul, ← pow_mul,
      show m * d + 1 = p * e by omega, mul_comm d p, mul_comm e p]
  have haeu_val : addVal v (a_d ^ e * u₀ ^ d) = addVal v S₀ / (p : ℝ) := by
    have haeu_ne : a_d ^ e * u₀ ^ d ≠ 0 := mul_ne_zero (pow_ne_zero e ha_ne) (pow_ne_zero d hu₀)
    have hh := congrArg (addVal v) hS₀_pow; rw [addVal_pow v haeu_ne p] at hh
    exact eq_div_of_mul_eq hp_pos.ne' (by linarith)
  have hdom3 : ∀ j : ℕ, 1 ≤ j → j ≠ s →
      HasValGe v (h₃.coeff j * Z₀ ^ j) (addVal v (h₃.coeff s) + (s : ℝ) * addVal v Z₀ + γ₃) := by
    intro j hj1 hjs
    have hm := CoupledAS.hasValGe_mul v (hdom3_raw j hj1 hjs)
      (Or.inr (le_of_eq (addVal_pow v hZ₀_ne j).symm))
    exact CoupledAS.hasValGe_mono v (by dsimp only [h₃]; linarith) hm
  have hr0_notbad : addVal v Z₀ ∉ bad_r := fun hmem => by
    apply hu₀_notbad; apply Finset.mem_image.mpr
    refine ⟨addVal v Z₀, hmem, ?_⟩; rw [hZ₀_val]; field_simp; ring
  set ν₃ : ℝ := addVal v (h₃.coeff s) + (s : ℝ) * addVal v Z₀
  set γ_S : ℝ := -(p - 1 : ℝ) * addVal v S₀ / (p : ℝ)
  have hγS_pos : 0 < γ_S := div_pos (by nlinarith) hp_pos
  have hν₃_ne_S₀ : ν₃ ≠ addVal v S₀ := fun heq => hr0_notbad (by
    have hr : addVal v Z₀ = (addVal v a_d - addVal v (h₃.coeff s)) / sd_r :=
      eq_div_of_mul_eq hsd_r (by rw [hS₀_val] at heq; dsimp only [ν₃, sd_r] at *; linarith)
    simp [bad_r, hr])
  have hval_sep : addVal v c + addVal v S₀ / (p : ℝ) ≠ min (ν₃ + γ_S) (ν₃ / (p : ℝ)) := by
    intro heq
    rcases min_cases (ν₃ + γ_S) (ν₃ / (p : ℝ)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin] at heq
      apply hr0_notbad
      have hγS_rew : γ_S = -addVal v S₀ + addVal v S₀ / (p : ℝ) := by dsimp only [γ_S]; field_simp; ring
      have hr : addVal v Z₀ = (addVal v c + addVal v a_d - addVal v (h₃.coeff s)) / sd_r :=
        eq_div_of_mul_eq hsd_r (by rw [hγS_rew, hS₀_val] at heq; dsimp only [ν₃, sd_r] at *; linarith)
      simp [bad_r, hr]
    · rw [hmin] at heq
      apply hr0_notbad
      have heq_p : (addVal v c + addVal v S₀ / (p : ℝ)) * (p : ℝ) = (ν₃ / (p : ℝ)) * (p : ℝ) :=
        congrArg (· * (p : ℝ)) heq
      rw [add_mul, div_mul_cancel₀ _ hp_pos.ne', div_mul_cancel₀ _ hp_pos.ne'] at heq_p
      have hr : addVal v Z₀ = ((p : ℝ) * addVal v c + addVal v a_d - addVal v (h₃.coeff s)) / sd_r :=
        eq_div_of_mul_eq hsd_r (by rw [hS₀_val] at heq_p; dsimp only [ν₃, sd_r] at *; linarith)
      simp [bad_r, hr]
  let c₀_α : L := -(α - g₁.coeff 0)
  let B : ℝ := max 1 (|addVal v c₀_α| + 1)
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hc₀_ge : HasValGe v c₀_α (min (-(p : ℝ) * B) (addVal v S₀ / 2)) := by
    by_cases hc0 : c₀_α = 0
    · exact Or.inl hc0
    · right; have := neg_abs_le (addVal v c₀_α); have := le_max_right (1 : ℝ) (|addVal v c₀_α| + 1)
      exact le_trans (min_le_left _ _) (by nlinarith)
  obtain ⟨z₁α, _, hz₁α_err⟩ :=
    (approx_bounded_wp_supercritical_iff v p hB_pos (by linarith : addVal v S₀ / 2 < 0) c₀_α).mpr hc₀_ge
  let γ_α : ℝ := -addVal v S₀ / 2
  have hγ_α : 0 < γ_α := by dsimp only [γ_α]; linarith
  have hresα : HasValGe v (wp p z₁α + (α - g₁.coeff 0)) (addVal v S₀ + γ_α) := by
    have hrew : wp p z₁α + (α - g₁.coeff 0) = wp p z₁α - c₀_α := by dsimp only [c₀_α]; ring
    have hval : addVal v S₀ + γ_α = addVal v S₀ / 2 := by dsimp only [γ_α]; ring
    rw [hrew, hval]; exact hz₁α_err
  set M_c : ℝ := -(addVal v c + addVal v S₀ / (p : ℝ))
  have hMc_pos : 0 < M_c := by
    dsimp only [M_c]; have : addVal v S₀ / (p : ℝ) < 0 := div_neg_of_neg_of_pos hS₀_neg hp_pos; linarith
  let γ_b : ℝ := min (min γ_dom γ_α) γ_S
  have hγb_pos : 0 < γ_b := lt_min (lt_min hγ_dom hγ_α) hγS_pos
  have hν₃_neg_pos : 0 < -ν₃ := by linarith
  let gap_p2 : ℝ := ((p : ℝ) - 1) * (-ν₃) / ((p : ℝ) ^ 2)
  have hgap_pos : 0 < gap_p2 :=
    div_pos (mul_pos (by linarith : (0 : ℝ) < (p : ℝ) - 1) hν₃_neg_pos) (pow_pos hp_pos 2)
  let η : ℝ := min (min (γ_b / (2 * (p : ℝ))) (gap_p2 / 2)) (min (M_c / 4) ((-ν₃) / (2 * (p : ℝ))))
  have hη_pos : 0 < η := lt_min (lt_min (div_pos hγb_pos (by linarith)) (by linarith))
    (lt_min (by linarith) (div_pos hν₃_neg_pos (by linarith)))
  have hpη_le_γb : (p : ℝ) * η ≤ γ_b := by
    have h1 : η ≤ γ_b / (2 * (p : ℝ)) := le_trans (min_le_left _ _) (min_le_left _ _)
    have h2 : (p : ℝ) * (γ_b / (2 * (p : ℝ))) = γ_b / 2 := by field_simp
    have h3 : (p : ℝ) * η ≤ (p : ℝ) * (γ_b / (2 * (p : ℝ))) := mul_le_mul_of_nonneg_left h1 hp_pos.le
    linarith
  have hη_lt_gap : η < gap_p2 := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith)
  have hη_lt_Mc : η < M_c / 2 := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)
  have hη_lt_νp : η < (-ν₃) / (p : ℝ) := by
    have h1 : η ≤ (-ν₃) / (2 * (p : ℝ)) := le_trans (min_le_right _ _) (min_le_right _ _)
    have hpos : 0 < (-ν₃) / (p : ℝ) := div_pos hν₃_neg_pos hp_pos
    have h2 : (-ν₃) / (2 * (p : ℝ)) = ((-ν₃) / (p : ℝ)) / 2 := by ring
    linarith
  obtain ⟨_, hEf_dom, hC_gb, K₀, htr⟩ :=
    chord_newton_general_transfer v p hHensel hHenselRoot hNontriv hd1 hnd hpem hu₀ ha_ne
      hr₀_gt hS₀_neg hγ_dom hdom1 hγ_α hresα hη_pos (m_r := 1) (q := 0)
      (fun _ => Polynomial.C c) (fun _ => f₃_2) Fin.elim0
  let K : ℕ := max K₀ 1
  set E_fixed : Polynomial L :=
    ∑ j ∈ g₁.support.filter (fun j => 1 ≤ j ∧ j ≠ d),
      Polynomial.monomial j (S₀⁻¹ * (g₁.coeff j * Z₀ ^ j))
  set C_delta : Polynomial L :=
    Polynomial.C (S₀⁻¹ * (wp p z₁α + (α - g₁.coeff 0))) +
    ((1 + Polynomial.C (u₀⁻¹ ^ p) * Polynomial.X ^ p) ^ d - 1) -
    Polynomial.C (S₀⁻¹ * a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d
  set W_K := chordNewtonPoly d E_fixed C_delta K
  set Z_K := Polynomial.C Z₀ * W_K
  set z1_poly := Polynomial.C z₁α + Polynomial.C (a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d
  set Q_row := z1_poly * (shiftPoly (Polynomial.C c) x₀).comp Z_K + (shiftPoly f₃_2 x₀).comp Z_K
  set γ₁ : ℝ := min (min γ_dom γ_α) (min γ_S ((p : ℝ) * η))
  have hγ₁_eq : γ₁ = (p : ℝ) * η := by
    dsimp only [γ₁]
    have h2 : min (min γ_dom γ_α) (min γ_S ((p : ℝ) * η)) = min γ_b ((p : ℝ) * η) := by
      dsimp only [γ_b]; exact (min_assoc _ _ _).symm
    rw [h2, min_eq_right hpη_le_γb]
  have hcα_ge : HasValGe v (S₀⁻¹ * (wp p z₁α + (α - g₁.coeff 0))) γ_α := by
    have hm := CoupledAS.hasValGe_mul v (Or.inr (le_of_eq (CoupledAS.addVal_inv v hS₀_ne).symm)) hresα
    exact CoupledAS.hasValGe_mono v (by linarith) hm
  have hh3_exact := eval_poly_on_chordNewton_coeff1_exact v p hd1 hnd hs1 hns (le_max_right K₀ 1)
    ha_ne hu₀ hZ₀_ne hS₀_ne rfl hS₀_pow hS₀_neg haeu_val rfl hγ_dom hγ_α hη_pos hEf_dom hcα_ge
    hγ₁_eq (by rw [hγ₁_eq]; exact hpη_le_γb) hC_gb hb_ne hν₃_neg hγ₃ hdom3 hη_lt_gap (Or.inl hν₃_ne_S₀)
  have hz1c_exact : (asReduce p (z1_poly * Polynomial.C c)).coeff 1 ≠ 0 ∧
      addVal v ((asReduce p (z1_poly * Polynomial.C c)).coeff 1) = -M_c - addVal v u₀ := by
    set A := Polynomial.C c * (Polynomial.C (a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d)
    have hA_gb : HasGaussBound v A (addVal v u₀ + η) (-M_c) := by
      have huX : HasGaussBound v (Polynomial.C u₀ + Polynomial.X) (addVal v u₀ + η) (addVal v u₀) :=
        hasGaussBound_add v (hasGaussBound_C v (Or.inr le_rfl))
          (hasGaussBound_mono v (by linarith) (hasGaussBound_X v (addVal v u₀ + η)))
      have hm1 := hasGaussBound_C_mul v (Or.inr (le_of_eq (addVal_pow v ha_ne e).symm))
        (hasGaussBound_pow v huX d)
      have hval1 : (e : ℝ) * addVal v a_d + (d : ℝ) * addVal v u₀ = addVal v S₀ / (p : ℝ) := by
        rw [← haeu_val, addVal_mul v (pow_ne_zero e ha_ne) (pow_ne_zero d hu₀),
          addVal_pow v ha_ne e, addVal_pow v hu₀ d]
      rw [hval1] at hm1
      have hm2 := hasGaussBound_C_mul v (Or.inr le_rfl : HasValGe v c (addVal v c)) hm1
      exact hasGaussBound_mono v (by dsimp only [M_c]; linarith) hm2
    have hA1 : A.coeff 1 = c * ((d : L) * a_d ^ e * u₀ ^ (d - 1)) := by
      dsimp only [A]
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, add_pow_split_ge2' (Polynomial.C u₀) Polynomial.X hd1,
        Polynomial.coeff_add, Polynomial.coeff_add, ← Polynomial.C_pow, Polynomial.coeff_C,
        ite_eq_right_iff.mpr (by omega), zero_add]
      have hlin : ((d : Polynomial L) * Polynomial.C u₀ ^ (d - 1) * Polynomial.X).coeff 1 =
          (d : L) * u₀ ^ (d - 1) := by
        rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, ← Polynomial.C_mul, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_one, mul_one]
      have hrem0 : (∑ k ∈ (Finset.range (d + 1)).filter (2 ≤ ·),
          Polynomial.X ^ k * Polynomial.C u₀ ^ (d - k) * (Nat.choose d k : Polynomial L)).coeff 1 = 0 := by
        rw [coeff_finset_sum]; apply Finset.sum_eq_zero; intro k hk
        have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
        rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← Polynomial.C_mul,
          Polynomial.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega)]
      rw [hlin, hrem0, add_zero]; ring
    have hA1_ne : A.coeff 1 ≠ 0 := by
      rw [hA1]; exact mul_ne_zero hc_ne (mul_ne_zero (mul_ne_zero hd_ne (pow_ne_zero e ha_ne)) (pow_ne_zero (d - 1) hu₀))
    have hA1_val : addVal v (A.coeff 1) = -M_c - addVal v u₀ := by
      rw [hA1, addVal_mul v hc_ne (mul_ne_zero (mul_ne_zero hd_ne (pow_ne_zero e ha_ne)) (pow_ne_zero (d - 1) hu₀)),
        addVal_mul v (mul_ne_zero hd_ne (pow_ne_zero e ha_ne)) (pow_ne_zero (d - 1) hu₀),
        addVal_mul v hd_ne (pow_ne_zero e ha_ne), addVal_natCast_of_not_dvd v p hnd, zero_add,
        addVal_pow v ha_ne e, addVal_pow v hu₀ (d - 1)]
      have hval1 : (e : ℝ) * addVal v a_d + (d : ℝ) * addVal v u₀ = addVal v S₀ / (p : ℝ) := by
        rw [← haeu_val, addVal_mul v (pow_ne_zero e ha_ne) (pow_ne_zero d hu₀),
          addVal_pow v ha_ne e, addVal_pow v hu₀ d]
      have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := Nat.cast_sub hd1
      rw [hsub]; dsimp only [M_c]; linarith
    obtain ⟨hne, hval⟩ := asReduce_coeff_one_exact_val_of_gaussBound v p hMc_pos hη_lt_Mc hA_gb hA1_ne hA1_val
    have hsplit : z1_poly * Polynomial.C c = Polynomial.C (z₁α * c) + A := by
      dsimp only [z1_poly, A]; rw [map_mul]; ring
    have hC0 : asReduce p (Polynomial.C (z₁α * c)) = Polynomial.C (z₁α * c) := by
      rw [← Polynomial.monomial_zero_left, asReduce_monomial, splitP_zero, frobInv_zero]
    rw [hsplit, asReduce_add, hC0, Polynomial.coeff_add, Polynomial.coeff_C,
      ite_eq_right_iff.mpr (by omega), zero_add]
    exact ⟨hne, hval⟩
  have hQ_notcol : ¬ IsCollapsedAt v p Q_row (addVal v u₀ + η) := by
    intro hcol
    obtain ⟨U₃, hU₃⟩ := asReduce_sub_mem_wp_poly p (shiftPoly f₃_2 x₀)
    have hQ_equiv : InWP p ((z1_poly * Polynomial.C c + h₃.comp Z_K) - Q_row) := by
      refine ⟨-(U₃.comp Z_K), ?_⟩
      rw [wp_neg]
      have hw : wp p (U₃.comp Z_K) = (wp p U₃).comp Z_K := by
        unfold wp; simp [Polynomial.sub_comp, Polynomial.pow_comp]
      rw [hw, hU₃, Polynomial.sub_comp]
      dsimp only [Q_row, h₃]; unfold shiftPoly; simp
    have hcol' : IsCollapsedAt v p (z1_poly * Polynomial.C c + h₃.comp Z_K) (addVal v u₀ + η) :=
      isCollapsedAt_of_asEq_poly v p hQ_equiv hcol
    have hc1 := hcol' 1 le_rfl (Nat.Prime.not_dvd_one (Fact.out : p.Prime))
    rw [asReduce_add, Polynomial.coeff_add] at hc1
    have hdiff_val : addVal v ((asReduce p (z1_poly * Polynomial.C c)).coeff 1) ≠
        addVal v ((asReduce p (h₃.comp Z_K)).coeff 1) := by
      rw [hz1c_exact.2, hh3_exact.2]; dsimp only [M_c]
      intro heq; apply hval_sep
      have hmin_sub : min (ν₃ + γ_S - addVal v u₀) (ν₃ / (p : ℝ) - addVal v u₀) =
          min (ν₃ + γ_S) (ν₃ / (p : ℝ)) - addVal v u₀ := by
        rcases le_total (ν₃ + γ_S) (ν₃ / (p : ℝ)) with h | h
        · rw [min_eq_left h, min_eq_left (by linarith)]
        · rw [min_eq_right h, min_eq_right (by linarith)]
      rw [hmin_sub] at heq; linarith
    rcases lt_or_gt_of_ne hdiff_val with hlt | hgt
    · have ⟨hne, hval⟩ := addVal_add_eq_left v hz1c_exact.1 hh3_exact.1 hlt
      have hge := hc1.resolve_left hne
      rw [hval, hz1c_exact.2] at hge; push_cast at hge; linarith
    · have ⟨hne, hval⟩ := addVal_add_eq_left v hh3_exact.1 hz1c_exact.1 hgt
      rw [add_comm] at hne hval
      have hge := hc1.resolve_left hne
      rw [hval, hh3_exact.2] at hge
      have hle : min (ν₃ + γ_S - addVal v u₀) (ν₃ / (p : ℝ) - addVal v u₀) ≤ ν₃ / (p : ℝ) - addVal v u₀ :=
        min_le_right _ _
      push_cast at hge
      have hneg : (-ν₃) / (p : ℝ) = -(ν₃ / (p : ℝ)) := neg_div (p : ℝ) ν₃
      linarith
  have hQ_bot := collapsedSubspace_fin1_eq_bot v p
    (Q := Fin.append (fun _ : Fin 1 => Q_row)
      (fun j : Fin 0 => (shiftPoly (Fin.elim0 j) x₀).comp Z_K)) hQ_notcol
  obtain ⟨_, htr_sol⟩ := htr K (le_max_left K₀ 1)
  obtain ⟨x, z₁, hx₁, _, _, hwp1, hrow2, _⟩ := htr_sol hQ_bot (fun _ => β) Fin.elim0
  exact ⟨x, z₁, hx₁, hwp1, by simpa using hrow2 0⟩

/-- **THEOREM 2A-3 (Constant / Collapsed $f_2$ With $f_2(x_0) \notin \wp(L)$ & Arbitrary $f_3$ —
ALL Primes $p \ge 2$, ALL $\alpha \in L$!):**
If $f_1$ is uncollapsed at $r$, $f_2$ is $W_1$-collapsed at $r$ with $f_2(x_0) \notin \wp(L)$,
and $f_3 \in L[X]$ is **completely arbitrary**, then for EVERY $\alpha, \beta \in L$, the
open-ball Heisenberg system surjects onto **ALL of $L / \wp(L)$**! -/
theorem heisenberg_const_f2_not_inWP_arbitrary_f3_surjective [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHenselRoot : HasHenselSimpleRoot v)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {f₁ f₂ : Polynomial L} (f₃ : Polynomial L) {x₀ : L} {r : ℝ}
    (huncol1 : ¬ IsCollapsedAt v p (shiftPoly f₁ x₀) r)
    (hcol2 : IsCollapsedAt v p (shiftPoly f₂ x₀) r)
    (h0_notwp : ¬ InWP p (f₂.eval x₀))
    (α β : L) :
    ∃ x z₁ : L, HasValGt v (x - x₀) r ∧ wp p z₁ = f₁.eval x - α ∧
      ASEq p (z₁ * f₂.eval x + f₃.eval x) β := by
  classical
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  -- Step 1: Reduce `f₁` to AS-reduced `f₁'`!
  obtain ⟨f₁', f₃_0, hf1'_sh, hred1, hcol1_iff, _, hequiv1⟩ :=
    heisenberg_reduce_f1_equiv v p f₁ f₂ f₃ x₀ α r
  rw [hequiv1 β]
  have huncol1' : ¬ IsCollapsedAt v p (shiftPoly f₁' x₀) r := fun h => huncol1 (hcol1_iff.mp h)
  obtain ⟨d, hedge1⟩ := exists_hasMinEdgeNonP_of_reduced_uncollapsed v p hred1 huncol1'
  -- Step 2: Peel collapsed `f₂` to pure constant `c₀ := f₂.eval x₀ ∉ wp(L)` on `B°(x₀, r₁)`!
  obtain ⟨r₁, f₃_1, _, hedge1', hlift⟩ :=
    heisenberg_peel_collapsed_f2_to_const v p hHensel f₃_0 hedge1 hcol2 α
  apply hlift β
  -- Step 3: Peel `Z^d`-term of `asReduce p (shiftPoly f₃_1 x₀)` via constant Leibniz `γ₀`!
  set g₁ := shiftPoly f₁' x₀
  set a_d := g₁.coeff d
  have ⟨hd1, hnd, ha_ne, hμ1_neg, _, _⟩ := hedge1'
  have hd_ne : (d : L) ≠ 0 := fun hz => hnd ((CharP.cast_eq_zero_iff L p d).mp hz)
  set h₃_raw := asReduce p (shiftPoly f₃_1 x₀)
  let lam_d : L := h₃_raw.coeff d * a_d⁻¹
  let γ₀ : L := frobInv p 1 lam_d
  have hγ₀_p : γ₀ ^ p = lam_d := by simpa [pow_one] using frobInv_pow_p_iter p 1 lam_d
  let c : L := f₂.eval x₀ - wp p γ₀
  have hc_notwp : ¬ InWP p c := fun h => h0_notwp (by
    have hrew : f₂.eval x₀ = c + wp p γ₀ := by dsimp only [c]; ring
    rw [hrew]; exact inWP_add p h ⟨γ₀, rfl⟩)
  have hc_ne : c ≠ 0 := fun hz => hc_notwp (by rw [hz]; exact inWP_zero p)
  have hc_val_le0 : addVal v c ≤ 0 := by
    by_contra hpos; push Not at hpos
    exact hc_notwp (hHensel c ((val_lt_one_iff_hasValGt_zero v c).mpr (Or.inr hpos)))
  let f₃_2 : Polynomial L := f₃_1 - Polynomial.C (γ₀ ^ p) * (f₁' - Polynomial.C α)
  -- Equivalent via constant Leibniz `C γ₀`!
  suffices hsol2 : ∃ x z₁ : L, HasValGt v (x - x₀) r₁ ∧ wp p z₁ = f₁'.eval x - α ∧
      ASEq p (z₁ * c + f₃_2.eval x) β by
    obtain ⟨x, z₁, hx₁, hwp1, hrow2⟩ := hsol2
    have hback := (heisenberg_leibniz_equiv_pointwise p (fun _ : Fin 1 => Polynomial.C (f₂.eval x₀))
      (fun _ : Fin 1 => f₃_1) (fun _ : Fin 1 => Polynomial.C γ₀) α (fun _ : Fin 1 => β) x z₁ hwp1).mpr
    refine ⟨x, z₁, hx₁, hwp1, ?_⟩
    have hrow2' : ASEq p (z₁ * (Polynomial.C (f₂.eval x₀) - wp p (Polynomial.C γ₀)).eval x +
        (f₃_1 - (Polynomial.C γ₀) ^ p * (f₁' - Polynomial.C α)).eval x) β := by
      have h1 : (Polynomial.C (f₂.eval x₀) - wp p (Polynomial.C γ₀)).eval x = c := by
        simp [wp, c]
      have h2 : (f₃_1 - (Polynomial.C γ₀) ^ p * (f₁' - Polynomial.C α)).eval x = f₃_2.eval x := by
        simp [f₃_2]
      rw [h1, h2]; exact hrow2
    simpa using hback (fun _ => hrow2') 0
  -- Note `h₃ := asReduce p (shiftPoly f₃_2 x₀)` has `h₃.coeff d = 0`!
  set h₃ := asReduce p (shiftPoly f₃_2 x₀)
  have hh3_cd : h₃.coeff d = 0 := by
    have hsh : shiftPoly f₃_2 x₀ =
        shiftPoly f₃_1 x₀ - Polynomial.C lam_d * (g₁ - Polynomial.C α) := by
      dsimp only [f₃_2, g₁]; rw [hγ₀_p]; unfold shiftPoly
      simp [Polynomial.sub_comp, Polynomial.mul_comp]
    have hmul_red : asReduce p (Polynomial.C lam_d * (g₁ - Polynomial.C α)) =
        Polynomial.C lam_d * (g₁ - Polynomial.C α) := by
      have h1 : asReduce p (Polynomial.C lam_d * g₁) = Polynomial.C lam_d * g₁ := by
        have hsum : Polynomial.C lam_d * g₁ =
            ∑ n ∈ g₁.support, Polynomial.monomial n (lam_d * g₁.coeff n) := by
          conv_lhs => rw [g₁.as_sum_support]; rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro n _
          rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
            ← mul_assoc, ← Polynomial.C_mul]
        rw [hsum, asReduce_sum]
        apply Finset.sum_congr rfl; intro n hn
        by_cases hn0 : n = 0
        · subst hn0; rw [asReduce_monomial, splitP_zero, frobInv_zero]
        · have hnd_n : ¬ p ∣ n := by
            intro hdvd
            have hz : g₁.coeff n = 0 := by rw [← hred1]; exact asReduce_coeff_dvd p g₁ hn0 hdvd
            exact (Polynomial.mem_support_iff.mp hn) hz
          rw [asReduce_monomial, splitP_of_not_dvd p hnd_n, frobInv_zero]
      have h2 : asReduce p (Polynomial.C lam_d * Polynomial.C α) = Polynomial.C lam_d * Polynomial.C α := by
        rw [← Polynomial.C_mul, ← Polynomial.monomial_zero_left, asReduce_monomial, splitP_zero, frobInv_zero]
      rw [mul_sub, asReduce_sub, h1, h2, ← mul_sub]
    dsimp only [h₃]
    rw [hsh, asReduce_sub, hmul_red, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right_iff.mpr (by omega), sub_zero]
    dsimp only [h₃_raw, lam_d, a_d]
    rw [mul_assoc, inv_mul_cancel₀ ha_ne, mul_one, sub_self]
  -- Now split on whether `h₃` is collapsed at `r₁`!
  by_cases hcol3 : IsCollapsedAt v p h₃ r₁
  · -- Case A: `h₃` is collapsed at `r₁` -> `f₃_2` is collapsed at `r₁`, so `(f₃_2.comp Z_K)` is collapsed!
    -- Apply `chord_newton_general_transfer` directly (exactly like `uncollapsed_nonlinear_const_f2_deep_alpha_surjective`)!
    obtain ⟨ε₁, hε₁_pos, hε₁_spec⟩ := exists_strict_dom_eps_of_minEdge v p hedge1'
    obtain ⟨e, m, _, hpem⟩ := exists_coprime_pe_eq_one_add_md p hd1 hnd
    obtain ⟨u₀, hu₀, hu₀_lo, hu₀_hi⟩ :=
      exists_addVal_between v p hNontriv
        (div_lt_div_of_pos_right (by linarith : r₁ - (m : ℝ) * addVal v a_d < r₁ + ε₁ - (m : ℝ) * addVal v a_d) hp_pos)
    set Z₀ : L := a_d ^ m * u₀ ^ p
    have hZ₀_ne : Z₀ ≠ 0 := mul_ne_zero (pow_ne_zero m ha_ne) (pow_ne_zero p hu₀)
    have hZ₀_val : addVal v Z₀ = (m : ℝ) * addVal v a_d + (p : ℝ) * addVal v u₀ := by
      dsimp only [Z₀]; rw [addVal_mul v (pow_ne_zero m ha_ne) (pow_ne_zero p hu₀),
        addVal_pow v ha_ne m, addVal_pow v hu₀ p]
    have hr₀_gt : r₁ < addVal v Z₀ := by linarith [(div_lt_iff₀ hp_pos).mp hu₀_lo]
    have hr₀_lt : addVal v Z₀ < r₁ + ε₁ := by linarith [(lt_div_iff₀ hp_pos).mp hu₀_hi]
    obtain ⟨hS₀_neg', γ_dom, hγ_dom, hdom1⟩ := hε₁_spec (addVal v Z₀) hr₀_gt hr₀_lt
    set S₀ : L := a_d * Z₀ ^ d
    have hS₀_ne : S₀ ≠ 0 := mul_ne_zero ha_ne (pow_ne_zero d hZ₀_ne)
    have hS₀_val : addVal v S₀ = addVal v a_d + (d : ℝ) * addVal v Z₀ := by
      dsimp only [S₀]; rw [addVal_mul v ha_ne (pow_ne_zero d hZ₀_ne), addVal_pow v hZ₀_ne d]
    have hS₀_neg : addVal v S₀ < 0 := by rwa [hS₀_val]
    have hS₀_pow : S₀ = (a_d ^ e * u₀ ^ d) ^ p := by
      dsimp only [S₀, Z₀]
      rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_succ', mul_pow, ← pow_mul, ← pow_mul,
        show m * d + 1 = p * e by omega, mul_comm d p, mul_comm e p]
    have haeu_val : addVal v (a_d ^ e * u₀ ^ d) = addVal v S₀ / (p : ℝ) := by
      have haeu_ne : a_d ^ e * u₀ ^ d ≠ 0 := mul_ne_zero (pow_ne_zero e ha_ne) (pow_ne_zero d hu₀)
      have hh := congrArg (addVal v) hS₀_pow; rw [addVal_pow v haeu_ne p] at hh
      exact eq_div_of_mul_eq hp_pos.ne' (by linarith)
    -- Deep `α` absorption:
    let c₀_α : L := -(α - g₁.coeff 0)
    let B : ℝ := max 1 (|addVal v c₀_α| + 1)
    have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hc₀_ge : HasValGe v c₀_α (min (-(p : ℝ) * B) (addVal v S₀ / 2)) := by
      by_cases hc0 : c₀_α = 0
      · exact Or.inl hc0
      · right; have := neg_abs_le (addVal v c₀_α); have := le_max_right (1 : ℝ) (|addVal v c₀_α| + 1)
        exact le_trans (min_le_left _ _) (by nlinarith)
    obtain ⟨z₁α, _, hz₁α_err⟩ :=
      (approx_bounded_wp_supercritical_iff v p hB_pos (by linarith : addVal v S₀ / 2 < 0) c₀_α).mpr hc₀_ge
    let γ_α : ℝ := -addVal v S₀ / 2
    have hγ_α : 0 < γ_α := by dsimp only [γ_α]; linarith
    have hresα : HasValGe v (wp p z₁α + (α - g₁.coeff 0)) (addVal v S₀ + γ_α) := by
      have hrew : wp p z₁α + (α - g₁.coeff 0) = wp p z₁α - c₀_α := by dsimp only [c₀_α]; ring
      have hval : addVal v S₀ + γ_α = addVal v S₀ / 2 := by dsimp only [γ_α]; ring
      rw [hrew, hval]; exact hz₁α_err
    set M : ℝ := -(addVal v c + addVal v S₀ / (p : ℝ))
    have hM_pos : 0 < M := by
      dsimp only [M]; have : addVal v S₀ / (p : ℝ) < 0 := div_neg_of_neg_of_pos hS₀_neg hp_pos; linarith
    set γ_S : ℝ := -(p - 1 : ℝ) * addVal v S₀ / (p : ℝ)
    have hγS_pos : 0 < γ_S := div_pos (by nlinarith) hp_pos
    let γ_b : ℝ := min (min γ_dom γ_α) γ_S
    have hγb_pos : 0 < γ_b := lt_min (lt_min hγ_dom hγ_α) hγS_pos
    let η : ℝ := min (γ_b / (2 * (p : ℝ))) (M / 4)
    have hη_pos : 0 < η := lt_min (by positivity) (by linarith)
    obtain ⟨hγ₁_pos, hEf_dom, hC_gb, K₀, htr⟩ :=
      chord_newton_general_transfer v p hHensel hHenselRoot hNontriv hd1 hnd hpem hu₀ ha_ne
        hr₀_gt hS₀_neg hγ_dom hdom1 hγ_α hresα hη_pos (m_r := 1) (q := 0)
        (fun _ => Polynomial.C c) (fun _ => f₃_2) Fin.elim0
    set E_fixed : Polynomial L :=
      ∑ j ∈ g₁.support.filter (fun j => 1 ≤ j ∧ j ≠ d),
        Polynomial.monomial j (S₀⁻¹ * (g₁.coeff j * Z₀ ^ j))
    set C_delta : Polynomial L :=
      Polynomial.C (S₀⁻¹ * (wp p z₁α + (α - g₁.coeff 0))) +
      ((1 + Polynomial.C (u₀⁻¹ ^ p) * Polynomial.X ^ p) ^ d - 1) -
      Polynomial.C (S₀⁻¹ * a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d
    set W_K := chordNewtonPoly d E_fixed C_delta K₀
    set Z_K := Polynomial.C Z₀ * W_K
    set z1_poly := Polynomial.C z₁α + Polynomial.C (a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d
    set Q_row := z1_poly * (shiftPoly (Polynomial.C c) x₀).comp Z_K + (shiftPoly f₃_2 x₀).comp Z_K
    -- Show `(shiftPoly f₃_2 x₀).comp Z_K` is COLLAPSED at `addVal v u₀ + η`!
    have hf3_comp_col : IsCollapsedAt v p ((shiftPoly f₃_2 x₀).comp Z_K) (addVal v u₀ + η) := by
      obtain ⟨U₃, hU₃⟩ := asReduce_sub_mem_wp_poly p (shiftPoly f₃_2 x₀)
      have hwp_comp : InWP p ((shiftPoly f₃_2 x₀).comp Z_K - h₃.comp Z_K) := by
        refine ⟨U₃.comp Z_K, ?_⟩
        have hw : wp p (U₃.comp Z_K) = (wp p U₃).comp Z_K := by
          unfold wp; simp [Polynomial.sub_comp, Polynomial.pow_comp]
        rw [hw, hU₃, Polynomial.sub_comp]
      apply isCollapsedAt_of_asEq_poly v p hwp_comp
      -- Split `h₃ = C (h₃.coeff 0) + (h₃ - C (h₃.coeff 0))`!
      have hh3_split : h₃.comp Z_K = Polynomial.C (h₃.coeff 0) + (h₃ - Polynomial.C (h₃.coeff 0)).comp Z_K := by
        rw [Polynomial.sub_comp, Polynomial.C_comp]; ring
      rw [hh3_split]
      have hC_col : IsCollapsedAt v p (Polynomial.C (h₃.coeff 0)) (addVal v u₀ + η) := by
        intro j hj1 _; have hC0 : asReduce p (Polynomial.C (h₃.coeff 0)) = Polynomial.C (h₃.coeff 0) := by
          rw [← Polynomial.monomial_zero_left, asReduce_monomial, splitP_zero, frobInv_zero]
        rw [hC0, Polynomial.coeff_C, ite_eq_right_iff.mpr (by omega)]; exact hasValGe_zero v _
      have hrem_col : IsCollapsedAt v p ((h₃ - Polynomial.C (h₃.coeff 0)).comp Z_K) (addVal v u₀ + η) := by
        apply isCollapsedAt_of_all_coeffs v p; intro n _
        have hW_gb0 : HasGaussBound v W_K (addVal v u₀ + η) 0 := by
          have hU := chordNewtonPoly_sub_one_gaussBound v p hnd hγ₁_pos
            (fun j => CoupledAS.hasValGe_mono v (le_trans (min_le_left _ _) (min_le_left _ _)) (hEf_dom j)) hC_gb K₀
          have h1 : HasGaussBound v (1 : Polynomial L) (addVal v u₀ + η) 0 := by
            simpa [Polynomial.C_1] using hasGaussBound_C v (Or.inr (le_of_eq (addVal_one v).symm) : HasValGe v (1 : L) 0)
          have hw : W_K = 1 + (W_K - 1) := by ring
          rw [hw]; exact hasGaussBound_add v h1 (hasGaussBound_mono v hγ₁_pos.le hU)
        have hZK_gb : HasGaussBound v Z_K (addVal v u₀ + η) (addVal v Z₀) := by
          dsimp only [Z_K]; simpa using hasGaussBound_C_mul v (Or.inr le_rfl : HasValGe v Z₀ (addVal v Z₀)) hW_gb0
        have hcomp_gb : HasGaussBound v ((h₃ - Polynomial.C (h₃.coeff 0)).comp Z_K) (addVal v u₀ + η) 0 := by
          have hEq : (h₃ - Polynomial.C (h₃.coeff 0)).comp Z_K =
              ∑ j ∈ (h₃ - Polynomial.C (h₃.coeff 0)).support,
                Polynomial.C ((h₃ - Polynomial.C (h₃.coeff 0)).coeff j) * Z_K ^ j := by
            conv_lhs => rw [(h₃ - Polynomial.C (h₃.coeff 0)).as_sum_support]; rw [Polynomial.sum_comp]
            apply Finset.sum_congr rfl; intro j _
            rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
              Polynomial.pow_comp, Polynomial.X_comp]
          rw [hEq]; apply hasGaussBound_sum; intro j hj
          have hj0 : j ≠ 0 := by
            intro h0; subst h0
            have := Polynomial.mem_support_iff.mp hj
            simp at this
          have hndj : ¬ p ∣ j := by
            intro hdvd; apply Polynomial.mem_support_iff.mp hj
            rw [Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right_iff.mpr (fun h => absurd h hj0),
              sub_zero]
            exact asReduce_coeff_dvd p (shiftPoly f₃_2 x₀) hj0 hdvd
          have hcj : HasValGe v ((h₃ - Polynomial.C (h₃.coeff 0)).coeff j) (-(j : ℝ) * r₁) := by
            rw [Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right_iff.mpr (fun h => absurd h hj0), sub_zero]
            have := hcol3 j (Nat.pos_of_ne_zero hj0) hndj
            rwa [asReduce_idempotent] at this
          have hm := hasGaussBound_C_mul v hcj (hasGaussBound_pow v hZK_gb j)
          have hj1r : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj0
          exact hasGaussBound_mono v (by nlinarith) hm
        exact CoupledAS.hasValGe_mono v (by linarith) (hcomp_gb n)
      exact isCollapsedAt_add v p hC_col hrem_col
    -- Meanwhile `z1_poly * C c` is NOT collapsed at `addVal v u₀ + η`!
    have hz1c_notcol : ¬ IsCollapsedAt v p (z1_poly * Polynomial.C c) (addVal v u₀ + η) := by
      set A := Polynomial.C c * (Polynomial.C (a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d)
      have hA_gb : HasGaussBound v A (addVal v u₀ + η) (-M) := by
        have huX : HasGaussBound v (Polynomial.C u₀ + Polynomial.X) (addVal v u₀ + η) (addVal v u₀) :=
          hasGaussBound_add v (hasGaussBound_C v (Or.inr le_rfl))
            (hasGaussBound_mono v (by linarith) (hasGaussBound_X v (addVal v u₀ + η)))
        have hm1 := hasGaussBound_C_mul v (Or.inr (le_of_eq (addVal_pow v ha_ne e).symm))
          (hasGaussBound_pow v huX d)
        have hval1 : (e : ℝ) * addVal v a_d + (d : ℝ) * addVal v u₀ = addVal v S₀ / (p : ℝ) := by
          rw [← haeu_val, addVal_mul v (pow_ne_zero e ha_ne) (pow_ne_zero d hu₀),
            addVal_pow v ha_ne e, addVal_pow v hu₀ d]
        rw [hval1] at hm1
        have hm2 := hasGaussBound_C_mul v (Or.inr le_rfl : HasValGe v c (addVal v c)) hm1
        exact hasGaussBound_mono v (by dsimp only [M]; linarith) hm2
      have hA1 : A.coeff 1 = c * ((d : L) * a_d ^ e * u₀ ^ (d - 1)) := by
        dsimp only [A]
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, add_pow_split_ge2' (Polynomial.C u₀) Polynomial.X hd1,
          Polynomial.coeff_add, Polynomial.coeff_add, ← Polynomial.C_pow, Polynomial.coeff_C,
          ite_eq_right_iff.mpr (by omega), zero_add]
        have hlin : ((d : Polynomial L) * Polynomial.C u₀ ^ (d - 1) * Polynomial.X).coeff 1 =
            (d : L) * u₀ ^ (d - 1) := by
          rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, ← Polynomial.C_mul, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_one, mul_one]
        have hrem0 : (∑ k ∈ (Finset.range (d + 1)).filter (2 ≤ ·),
            Polynomial.X ^ k * Polynomial.C u₀ ^ (d - k) * (Nat.choose d k : Polynomial L)).coeff 1 = 0 := by
          rw [coeff_finset_sum]; apply Finset.sum_eq_zero; intro k hk
          have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
          rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← Polynomial.C_mul,
            Polynomial.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega)]
        rw [hlin, hrem0, add_zero]; ring
      have hA1_ne : A.coeff 1 ≠ 0 := by
        rw [hA1]; exact mul_ne_zero hc_ne (mul_ne_zero (mul_ne_zero hd_ne (pow_ne_zero e ha_ne)) (pow_ne_zero (d - 1) hu₀))
      have hA1_val : addVal v (A.coeff 1) = -M - addVal v u₀ := by
        rw [hA1, addVal_mul v hc_ne (mul_ne_zero (mul_ne_zero hd_ne (pow_ne_zero e ha_ne)) (pow_ne_zero (d - 1) hu₀)),
          addVal_mul v (mul_ne_zero hd_ne (pow_ne_zero e ha_ne)) (pow_ne_zero (d - 1) hu₀),
          addVal_mul v hd_ne (pow_ne_zero e ha_ne), addVal_natCast_of_not_dvd v p hnd, zero_add,
          addVal_pow v ha_ne e, addVal_pow v hu₀ (d - 1)]
        have hval1 : (e : ℝ) * addVal v a_d + (d : ℝ) * addVal v u₀ = addVal v S₀ / (p : ℝ) := by
          rw [← haeu_val, addVal_mul v (pow_ne_zero e ha_ne) (pow_ne_zero d hu₀),
            addVal_pow v ha_ne e, addVal_pow v hu₀ d]
        have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := Nat.cast_sub hd1
        rw [hsub]; dsimp only [M]; linarith
      have hηM : η < M / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      obtain ⟨hred_ne, hred_val⟩ :=
        asReduce_coeff_one_exact_val_of_gaussBound v p hM_pos hηM hA_gb hA1_ne hA1_val
      intro hcol
      have hsplit : z1_poly * Polynomial.C c = Polynomial.C (z₁α * c) + A := by
        dsimp only [z1_poly, A]; rw [map_mul]; ring
      rw [hsplit] at hcol
      have hc1 := hcol 1 le_rfl (Nat.Prime.not_dvd_one (Fact.out : p.Prime))
      have hC0 : asReduce p (Polynomial.C (z₁α * c)) = Polynomial.C (z₁α * c) := by
        rw [← Polynomial.monomial_zero_left, asReduce_monomial, splitP_zero, frobInv_zero]
      rw [asReduce_add, hC0, Polynomial.coeff_add, Polynomial.coeff_C,
        ite_eq_right_iff.mpr (by omega), zero_add] at hc1
      have hge := hc1.resolve_left hred_ne
      rw [hred_val] at hge; push_cast at hge; linarith
    have hQ_notcol : ¬ IsCollapsedAt v p Q_row (addVal v u₀ + η) := by
      intro hcol; apply hz1c_notcol
      have hrew : z1_poly * Polynomial.C c = Q_row + Polynomial.C (zcast p (-1 : ZMod p) : L) * ((shiftPoly f₃_2 x₀).comp Z_K) := by
        dsimp only [Q_row]; rw [zcast_neg, zcast_one, map_neg, map_one]; unfold shiftPoly; simp
      rw [hrew]; exact isCollapsedAt_add v p hcol (isCollapsedAt_zcast_smul v p (-1) hf3_comp_col)
    have hQ_bot := collapsedSubspace_fin1_eq_bot v p
      (Q := Fin.append (fun _ : Fin 1 => Q_row)
        (fun j : Fin 0 => (shiftPoly (Fin.elim0 j) x₀).comp Z_K)) hQ_notcol
    obtain ⟨_, htr_sol⟩ := htr K₀ le_rfl
    obtain ⟨x, z₁, hx₁, _, _, hwp1, hrow2, _⟩ := htr_sol hQ_bot (fun _ => β) Fin.elim0
    exact ⟨x, z₁, hx₁, hwp1, by simpa using hrow2 0⟩
  · -- Case B: `h₃` is UNCOLLAPSED at `r₁` -> delegate to `heisenberg_const_f2_uncollapsed_h3_surjective`!
    exact heisenberg_const_f2_uncollapsed_h3_surjective v p hHensel hHenselRoot hNontriv
      hedge1' hc_ne hc_val_le0 hh3_cd hcol3 α β

/-! ### Characteristic 2 Quadratic-Self-Resonance Surjectivity & Complete Zero-Gap Dichotomy -/

private lemma char2_poly_z1_cube_wp_equiv [CharP L 2] [PerfectRing L 2]
    (A : Polynomial L) (z₁α c_shift : L) :
    let z1_poly := Polynomial.C z₁α + A
    let C_lin := frobInv 2 1 z₁α + z₁α ^ 2 + (c_shift - 1)
    InWP 2 (z1_poly * (wp 2 z1_poly + Polynomial.C c_shift) -
      (A ^ 3 + Polynomial.C C_lin * A + Polynomial.C (z₁α ^ 3 + (c_shift - 1) * z₁α))) := by
  intro z1_poly C_lin
  refine ⟨-z1_poly + Polynomial.C (frobInv 2 1 z₁α) * A, ?_⟩
  have h2 : (2 : Polynomial L) = 0 := by
    rw [← Nat.cast_ofNat (n := 2), ← Polynomial.C_eq_natCast, CharP.cast_eq_zero L 2, map_zero]
  have h3 : (3 : Polynomial L) = 1 := by
    calc (3 : Polynomial L) = 2 + 1 := by norm_num
      _ = 1 := by rw [h2, zero_add]
  have hfrob2 : (frobInv 2 1 z₁α) ^ 2 = z₁α := by
    have h := frobInv_pow_p_iter 2 1 z₁α
    simpa [pow_one] using h
  rw [wp_add, wp_neg]
  have hwpA : wp 2 (Polynomial.C (frobInv 2 1 z₁α) * A) =
      Polynomial.C z₁α * A ^ 2 - Polynomial.C (frobInv 2 1 z₁α) * A := by
    unfold wp; rw [mul_pow, ← map_pow, hfrob2]
  rw [hwpA]
  dsimp only [wp, z1_poly, C_lin]
  have hexp : (Polynomial.C z₁α + A) ^ 3 =
      Polynomial.C (z₁α ^ 3) + Polynomial.C (z₁α ^ 2) * A + Polynomial.C z₁α * A ^ 2 + A ^ 3 := by
    calc (Polynomial.C z₁α + A) ^ 3
        = Polynomial.C z₁α ^ 3 + 3 * Polynomial.C z₁α ^ 2 * A + 3 * Polynomial.C z₁α * A ^ 2 + A ^ 3 := by ring
      _ = Polynomial.C (z₁α ^ 3) + Polynomial.C (z₁α ^ 2) * A + Polynomial.C z₁α * A ^ 2 + A ^ 3 := by
          rw [h3, one_mul, one_mul, map_pow, map_pow]
  have hrew : (Polynomial.C z₁α + A) * ((Polynomial.C z₁α + A) ^ 2 - (Polynomial.C z₁α + A) + Polynomial.C c_shift) -
      (A ^ 3 + Polynomial.C (frobInv 2 1 z₁α + z₁α ^ 2 + (c_shift - 1)) * A +
        Polynomial.C (z₁α ^ 3 + (c_shift - 1) * z₁α)) =
      -((Polynomial.C z₁α + A) ^ 2 - (Polynomial.C z₁α + A)) +
      ((Polynomial.C z₁α + A) ^ 3 + Polynomial.C (c_shift - 1) * (Polynomial.C z₁α + A) -
        (A ^ 3 + Polynomial.C (frobInv 2 1 z₁α + z₁α ^ 2 + (c_shift - 1)) * A +
          Polynomial.C (z₁α ^ 3 + (c_shift - 1) * z₁α))) := by
    simp only [map_sub, map_one]; ring
  rw [hrew, hexp]
  simp only [map_add, map_sub, map_mul, map_one]
  ring

open Classical in
private lemma char2_main_poly_coeff1_exact [CharP L 2] [PerfectRing L 2]
    {d e : ℕ} (hd1 : 1 ≤ d) (hnd : ¬ 2 ∣ d)
    {a_d u₀ S₀ C_lin : L} {η : ℝ}
    (ha_ne : a_d ≠ 0) (hu₀ : u₀ ≠ 0) (_hS₀_neg : addVal v S₀ < 0)
    (haeu_val : addVal v (a_d ^ e * u₀ ^ d) = addVal v S₀ / (2 : ℝ))
    (hη_pos : 0 < η)
    (hη_lt3 : η < (-(3 / 2 * addVal v S₀)) / 2)
    (hC_ne_S₀ : C_lin = 0 ∨ addVal v C_lin ≠ addVal v S₀)
    (hη_lt_lin : C_lin ≠ 0 → addVal v C_lin + addVal v S₀ / 2 < 0 →
      η < (-(addVal v C_lin + addVal v S₀ / 2)) / 2) :
    let A := Polynomial.C (a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d
    let V_main : ℝ := if C_lin ≠ 0 ∧ addVal v C_lin < addVal v S₀
      then addVal v C_lin + addVal v S₀ / 2 else 3 / 2 * addVal v S₀
    (asReduce 2 (A ^ 3 + Polynomial.C C_lin * A)).coeff 1 ≠ 0 ∧
      addVal v ((asReduce 2 (A ^ 3 + Polynomial.C C_lin * A)).coeff 1) = V_main - addVal v u₀ := by
  intro A V_main
  have hnd3 : ¬ 2 ∣ (3 * d) := fun hdvd => by
    rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 2)).mp hdvd with h23 | h2d
    · omega
    · exact hnd h2d
  have hd_ne : (d : L) ≠ 0 := fun hz => hnd ((CharP.cast_eq_zero_iff L 2 d).mp hz)
  have h3d_ne : ((3 * d : ℕ) : L) ≠ 0 := fun hz => hnd3 ((CharP.cast_eq_zero_iff L 2 (3 * d)).mp hz)
  have hval1 : (e : ℝ) * addVal v a_d + (d : ℝ) * addVal v u₀ = addVal v S₀ / (2 : ℝ) := by
    rw [← haeu_val, addVal_mul v (pow_ne_zero e ha_ne) (pow_ne_zero d hu₀),
      addVal_pow v ha_ne e, addVal_pow v hu₀ d]
  have huX : HasGaussBound v (Polynomial.C u₀ + Polynomial.X) (addVal v u₀ + η) (addVal v u₀) :=
    hasGaussBound_add v (hasGaussBound_C v (Or.inr le_rfl))
      (hasGaussBound_mono v (by linarith) (hasGaussBound_X v (addVal v u₀ + η)))
  have hA_gb : HasGaussBound v A (addVal v u₀ + η) (addVal v S₀ / 2) := by
    have hm := hasGaussBound_C_mul v (Or.inr (le_of_eq (addVal_pow v ha_ne e).symm))
      (hasGaussBound_pow v huX d)
    exact hasGaussBound_mono v (by linarith) hm
  have hA3_gb : HasGaussBound v (A ^ 3) (addVal v u₀ + η) (3 / 2 * addVal v S₀) := by
    have hm := hasGaussBound_pow v hA_gb 3
    exact hasGaussBound_mono v (by push_cast; linarith) hm
  have hA3_eq : A ^ 3 = Polynomial.C (a_d ^ (3 * e)) * (Polynomial.C u₀ + Polynomial.X) ^ (3 * d) := by
    dsimp only [A]; rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_comm e 3, mul_comm d 3]
  have hA3_c1 : (A ^ 3).coeff 1 = ((3 * d : ℕ) : L) * a_d ^ (3 * e) * u₀ ^ (3 * d - 1) := by
    rw [hA3_eq, Polynomial.coeff_C_mul, add_pow_split_ge2' (Polynomial.C u₀) Polynomial.X (by omega : 1 ≤ 3 * d),
      Polynomial.coeff_add, Polynomial.coeff_add, ← Polynomial.C_pow, Polynomial.coeff_C,
      ite_eq_right_iff.mpr (by omega), zero_add]
    have hlin : (((3 * d : ℕ) : Polynomial L) * Polynomial.C u₀ ^ (3 * d - 1) * Polynomial.X).coeff 1 =
        ((3 * d : ℕ) : L) * u₀ ^ (3 * d - 1) := by
      rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, ← Polynomial.C_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_one, mul_one]
    have hrem0 : (∑ k ∈ (Finset.range (3 * d + 1)).filter (2 ≤ ·),
        Polynomial.X ^ k * Polynomial.C u₀ ^ (3 * d - k) * (Nat.choose (3 * d) k : Polynomial L)).coeff 1 = 0 := by
      rw [coeff_finset_sum]; apply Finset.sum_eq_zero; intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
      rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← Polynomial.C_mul,
        Polynomial.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega)]
    rw [hlin, hrem0, add_zero]; ring
  have hA3_c1_ne : (A ^ 3).coeff 1 ≠ 0 := by
    rw [hA3_c1]; exact mul_ne_zero (mul_ne_zero h3d_ne (pow_ne_zero _ ha_ne)) (pow_ne_zero _ hu₀)
  have hA3_c1_val : addVal v ((A ^ 3).coeff 1) = 3 / 2 * addVal v S₀ - addVal v u₀ := by
    rw [hA3_c1, addVal_mul v (mul_ne_zero h3d_ne (pow_ne_zero _ ha_ne)) (pow_ne_zero _ hu₀),
      addVal_mul v h3d_ne (pow_ne_zero _ ha_ne), addVal_natCast_of_not_dvd v 2 hnd3, zero_add,
      addVal_pow v ha_ne (3 * e), addVal_pow v hu₀ (3 * d - 1)]
    have hsub : ((3 * d - 1 : ℕ) : ℝ) = 3 * (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 3 * d)]; push_cast; ring
    rw [hsub]; push_cast; linarith
  have hA3_exact : (asReduce 2 (A ^ 3)).coeff 1 ≠ 0 ∧
      addVal v ((asReduce 2 (A ^ 3)).coeff 1) = 3 / 2 * addVal v S₀ - addVal v u₀ := by
    have h := asReduce_coeff_one_exact_val_of_gaussBound v 2 (M := -(3 / 2 * addVal v S₀))
      (by linarith) hη_lt3 (by simpa using hA3_gb) hA3_c1_ne (by simpa using hA3_c1_val)
    simpa using h
  rw [asReduce_add, Polynomial.coeff_add]
  by_cases hC0 : C_lin = 0
  · subst hC0
    have hV : V_main = 3 / 2 * addVal v S₀ := ite_eq_right_iff.mpr (fun h => absurd rfl h.1)
    rw [hV, map_zero, zero_mul, asReduce_zero, Polynomial.coeff_zero, add_zero]
    exact hA3_exact
  · have hC_ne : addVal v C_lin ≠ addVal v S₀ := hC_ne_S₀.resolve_left hC0
    rcases lt_or_gt_of_ne hC_ne with hClt | hCgt
    · -- `addVal v C_lin < addVal v S₀`: `C_lin * A` strictly dominates `A^3`!
      have hV : V_main = addVal v C_lin + addVal v S₀ / 2 := ite_eq_left_iff.mpr (fun h => absurd ⟨hC0, hClt⟩ h)
      rw [hV]
      have hlin_neg : addVal v C_lin + addVal v S₀ / 2 < 0 := by linarith
      have hCA_gb : HasGaussBound v (Polynomial.C C_lin * A) (addVal v u₀ + η) (addVal v C_lin + addVal v S₀ / 2) :=
        hasGaussBound_C_mul v (Or.inr le_rfl) hA_gb
      have hCA_c1 : (Polynomial.C C_lin * A).coeff 1 = C_lin * ((d : L) * a_d ^ e * u₀ ^ (d - 1)) := by
        dsimp only [A]
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, add_pow_split_ge2' (Polynomial.C u₀) Polynomial.X hd1,
          Polynomial.coeff_add, Polynomial.coeff_add, ← Polynomial.C_pow, Polynomial.coeff_C,
          ite_eq_right_iff.mpr (by omega), zero_add]
        have hlin : ((d : Polynomial L) * Polynomial.C u₀ ^ (d - 1) * Polynomial.X).coeff 1 =
            (d : L) * u₀ ^ (d - 1) := by
          rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, ← Polynomial.C_mul, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_one, mul_one]
        have hrem0 : (∑ k ∈ (Finset.range (d + 1)).filter (2 ≤ ·),
            Polynomial.X ^ k * Polynomial.C u₀ ^ (d - k) * (Nat.choose d k : Polynomial L)).coeff 1 = 0 := by
          rw [coeff_finset_sum]; apply Finset.sum_eq_zero; intro k hk
          have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
          rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← Polynomial.C_mul,
            Polynomial.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega)]
        rw [hlin, hrem0, add_zero]; ring
      have hCA_c1_ne : (Polynomial.C C_lin * A).coeff 1 ≠ 0 := by
        rw [hCA_c1]; exact mul_ne_zero hC0 (mul_ne_zero (mul_ne_zero hd_ne (pow_ne_zero e ha_ne)) (pow_ne_zero (d - 1) hu₀))
      have hCA_c1_val : addVal v ((Polynomial.C C_lin * A).coeff 1) = addVal v C_lin + addVal v S₀ / 2 - addVal v u₀ := by
        rw [hCA_c1, addVal_mul v hC0 (mul_ne_zero (mul_ne_zero hd_ne (pow_ne_zero e ha_ne)) (pow_ne_zero (d - 1) hu₀)),
          addVal_mul v (mul_ne_zero hd_ne (pow_ne_zero e ha_ne)) (pow_ne_zero (d - 1) hu₀),
          addVal_mul v hd_ne (pow_ne_zero e ha_ne), addVal_natCast_of_not_dvd v 2 hnd, zero_add,
          addVal_pow v ha_ne e, addVal_pow v hu₀ (d - 1), Nat.cast_sub hd1]
        linarith
      have hCA_exact := asReduce_coeff_one_exact_val_of_gaussBound v 2
        (M := -(addVal v C_lin + addVal v S₀ / 2)) (by linarith) (hη_lt_lin hC0 hlin_neg)
        (by simpa using hCA_gb) hCA_c1_ne (by simpa using hCA_c1_val)
      have hlt : addVal v ((asReduce 2 (Polynomial.C C_lin * A)).coeff 1) <
          addVal v ((asReduce 2 (A ^ 3)).coeff 1) := by
        rw [hCA_exact.2, hA3_exact.2]; linarith
      have ⟨hne, hval⟩ := addVal_add_eq_left v hCA_exact.1 hA3_exact.1 hlt
      rw [add_comm] at hne hval
      exact ⟨hne, by rw [hval, hCA_exact.2]; ring⟩
    · -- `addVal v C_lin > addVal v S₀`: `A^3` strictly dominates `C_lin * A`!
      have hV : V_main = 3 / 2 * addVal v S₀ := ite_eq_right_iff.mpr (fun h => absurd h.2 (not_lt.mpr hCgt.le))
      rw [hV]
      by_cases hlin_neg : addVal v C_lin + addVal v S₀ / 2 < 0
      · have hCA_gb : HasGaussBound v (Polynomial.C C_lin * A) (addVal v u₀ + η) (addVal v C_lin + addVal v S₀ / 2) :=
          hasGaussBound_C_mul v (Or.inr le_rfl) hA_gb
        have hCA_c1 : (Polynomial.C C_lin * A).coeff 1 = C_lin * ((d : L) * a_d ^ e * u₀ ^ (d - 1)) := by
          dsimp only [A]
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, add_pow_split_ge2' (Polynomial.C u₀) Polynomial.X hd1,
            Polynomial.coeff_add, Polynomial.coeff_add, ← Polynomial.C_pow, Polynomial.coeff_C,
            ite_eq_right_iff.mpr (by omega), zero_add]
          have hlin : ((d : Polynomial L) * Polynomial.C u₀ ^ (d - 1) * Polynomial.X).coeff 1 =
              (d : L) * u₀ ^ (d - 1) := by
            rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, ← Polynomial.C_mul, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_one, mul_one]
          have hrem0 : (∑ k ∈ (Finset.range (d + 1)).filter (2 ≤ ·),
              Polynomial.X ^ k * Polynomial.C u₀ ^ (d - k) * (Nat.choose d k : Polynomial L)).coeff 1 = 0 := by
            rw [coeff_finset_sum]; apply Finset.sum_eq_zero; intro k hk
            have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
            rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← Polynomial.C_mul,
              Polynomial.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega)]
          rw [hlin, hrem0, add_zero]; ring
        have hCA_c1_ne : (Polynomial.C C_lin * A).coeff 1 ≠ 0 := by
          rw [hCA_c1]; exact mul_ne_zero hC0 (mul_ne_zero (mul_ne_zero hd_ne (pow_ne_zero e ha_ne)) (pow_ne_zero (d - 1) hu₀))
        have hCA_c1_val : addVal v ((Polynomial.C C_lin * A).coeff 1) = addVal v C_lin + addVal v S₀ / 2 - addVal v u₀ := by
          rw [hCA_c1, addVal_mul v hC0 (mul_ne_zero (mul_ne_zero hd_ne (pow_ne_zero e ha_ne)) (pow_ne_zero (d - 1) hu₀)),
            addVal_mul v (mul_ne_zero hd_ne (pow_ne_zero e ha_ne)) (pow_ne_zero (d - 1) hu₀),
            addVal_mul v hd_ne (pow_ne_zero e ha_ne), addVal_natCast_of_not_dvd v 2 hnd, zero_add,
            addVal_pow v ha_ne e, addVal_pow v hu₀ (d - 1), Nat.cast_sub hd1]
          linarith
        have hCA_exact := asReduce_coeff_one_exact_val_of_gaussBound v 2
          (M := -(addVal v C_lin + addVal v S₀ / 2)) (by linarith) (hη_lt_lin hC0 hlin_neg)
          (by simpa using hCA_gb) hCA_c1_ne (by simpa using hCA_c1_val)
        have hlt : addVal v ((asReduce 2 (A ^ 3)).coeff 1) <
            addVal v ((asReduce 2 (Polynomial.C C_lin * A)).coeff 1) := by
          rw [hA3_exact.2, hCA_exact.2]; linarith
        have ⟨hne, hval⟩ := addVal_add_eq_left v hA3_exact.1 hCA_exact.1 hlt
        exact ⟨hne, hval.trans hA3_exact.2⟩
      · -- `addVal v C_lin + addVal v S₀ / 2 ≥ 0`: `C_lin * A` is collapsed at `addVal v u₀ + η`!
        push Not at hlin_neg
        have hCA_gb0 : HasGaussBound v (Polynomial.C C_lin * A) (addVal v u₀ + η) 0 :=
          hasGaussBound_mono v hlin_neg (hasGaussBound_C_mul v (Or.inr le_rfl) hA_gb)
        have hCA_col : IsCollapsedAt v 2 (Polynomial.C C_lin * A) (addVal v u₀ + η) :=
          isCollapsedAt_of_all_coeffs v 2 _ _ (fun j _ => by simpa using hCA_gb0 j)
        have hc1 := hCA_col 1 le_rfl (Nat.Prime.not_dvd_one (by decide : Nat.Prime 2))
        have hgt : HasValGt v ((asReduce 2 (Polynomial.C C_lin * A)).coeff 1) (addVal v ((asReduce 2 (A ^ 3)).coeff 1)) := by
          rw [hA3_exact.2]
          rcases hc1 with hz | hge
          · exact Or.inl hz
          · right; push_cast at hge; linarith
        have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hA3_exact.1 hgt
        exact ⟨hne, hval.trans hA3_exact.2⟩

private lemma char2_residual_poly_collapsed [CharP L 2] [PerfectRing L 2]
    {g₁ E_fixed C_delta : Polynomial L} {d e m : ℕ}
    {a_d u₀ Z₀ S₀ z₁α α : L} {η γ₁ : ℝ}
    (hd1 : 1 ≤ d) (hnd : ¬ 2 ∣ d) (hpem : 2 * e = 1 + m * d)
    (ha_ne : a_d ≠ 0) (hu₀ : u₀ ≠ 0) (hZ₀_def : Z₀ = a_d ^ m * u₀ ^ 2)
    (hS₀_def : S₀ = a_d * Z₀ ^ d) (ha_eq : a_d = g₁.coeff d)
    (_hS₀_neg : addVal v S₀ < 0)
    (hEf_def : E_fixed = ∑ j ∈ g₁.support.filter (fun j => 1 ≤ j ∧ j ≠ d),
      Polynomial.monomial j (S₀⁻¹ * (g₁.coeff j * Z₀ ^ j)))
    (hC_def : C_delta = Polynomial.C (S₀⁻¹ * (wp 2 z₁α + (α - g₁.coeff 0))) +
      ((1 + Polynomial.C (u₀⁻¹ ^ 2) * Polynomial.X ^ 2) ^ d - 1) -
      Polynomial.C (S₀⁻¹ * a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d)
    (hγ₁_pos : 0 < γ₁) (hEf1 : ∀ j : ℕ, HasValGe v (E_fixed.coeff j) γ₁)
    (hC_gb : HasGaussBound v C_delta (addVal v u₀ + η) γ₁)
    (hη_pos : 0 < η) :
    ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K →
      let W_K := chordNewtonPoly d E_fixed C_delta K
      let Z_K := Polynomial.C Z₀ * W_K
      let z1_poly := Polynomial.C z₁α + Polynomial.C (a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d
      IsCollapsedAt v 2 (z1_poly * (g₁.comp Z_K - Polynomial.C α - wp 2 z1_poly)) (addVal v u₀ + η) := by
  classical
  have hZ₀_ne : Z₀ ≠ 0 := by rw [hZ₀_def]; exact mul_ne_zero (pow_ne_zero m ha_ne) (pow_ne_zero 2 hu₀)
  have hS₀_ne : S₀ ≠ 0 := by rw [hS₀_def]; exact mul_ne_zero ha_ne (pow_ne_zero d hZ₀_ne)
  have hS₀_pow : S₀ = (a_d ^ e * u₀ ^ d) ^ 2 := by
    rw [hS₀_def, hZ₀_def, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_succ', mul_pow,
      ← pow_mul, ← pow_mul, show m * d + 1 = 2 * e by omega, mul_comm d 2, mul_comm e 2]
  have haeu_val : addVal v (a_d ^ e * u₀ ^ d) = addVal v S₀ / (2 : ℝ) := by
    have hne : a_d ^ e * u₀ ^ d ≠ 0 := mul_ne_zero (pow_ne_zero e ha_ne) (pow_ne_zero d hu₀)
    have hh := congrArg (addVal v) hS₀_pow; rw [addVal_pow v hne 2] at hh
    exact eq_div_of_mul_eq (by norm_num) (by push_cast at hh; linarith)
  set z1_poly := Polynomial.C z₁α + Polynomial.C (a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d
  set B_z : ℝ := min (addVal v z₁α) (addVal v S₀ / 2)
  have hz1_gb : HasGaussBound v z1_poly (addVal v u₀ + η) B_z := by
    have huX : HasGaussBound v (Polynomial.C u₀ + Polynomial.X) (addVal v u₀ + η) (addVal v u₀) :=
      hasGaussBound_add v (hasGaussBound_C v (Or.inr le_rfl))
        (hasGaussBound_mono v (by linarith) (hasGaussBound_X v (addVal v u₀ + η)))
    have hA_gb : HasGaussBound v (Polynomial.C (a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d)
        (addVal v u₀ + η) (addVal v S₀ / 2) := by
      have hm := hasGaussBound_C_mul v (Or.inr (le_of_eq (addVal_pow v ha_ne e).symm)) (hasGaussBound_pow v huX d)
      have hval1 : (e : ℝ) * addVal v a_d + (d : ℝ) * addVal v u₀ = addVal v S₀ / 2 := by
        rw [← haeu_val, addVal_mul v (pow_ne_zero e ha_ne) (pow_ne_zero d hu₀),
          addVal_pow v ha_ne e, addVal_pow v hu₀ d]
      exact hasGaussBound_mono v (by linarith) hm
    have hC0 : HasGaussBound v (Polynomial.C z₁α) (addVal v u₀ + η) (addVal v z₁α) :=
      hasGaussBound_C v (if h : z₁α = 0 then Or.inl h else Or.inr le_rfl)
    exact hasGaussBound_add v (hasGaussBound_mono v (min_le_left _ _) hC0)
      (hasGaussBound_mono v (min_le_right _ _) hA_gb)
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (-(addVal v S₀ + B_z) / γ₁)
  refine ⟨K₁, fun K hK => ?_⟩
  set W_K := chordNewtonPoly d E_fixed C_delta K
  set Z_K := Polynomial.C Z₀ * W_K
  have hres_eq : g₁.comp Z_K - Polynomial.C α - wp 2 z1_poly =
      Polynomial.C S₀ * (W_K ^ d + E_fixed.comp W_K - 1 - C_delta) := by
    have hg1_comp : g₁.comp Z_K =
        Polynomial.C (g₁.coeff 0) + Polynomial.C S₀ * (W_K ^ d + E_fixed.comp W_K) := by
      conv_lhs => rw [g₁.as_sum_support, Polynomial.sum_comp]
      rw [hEf_def, Polynomial.sum_comp, mul_add, Finset.mul_sum]
      have h0_split : ∑ j ∈ g₁.support, (Polynomial.monomial j (g₁.coeff j)).comp Z_K =
          Polynomial.C (g₁.coeff 0) +
          Polynomial.C (g₁.coeff d * Z₀ ^ d) * W_K ^ d +
          ∑ j ∈ g₁.support.filter (fun j => 1 ≤ j ∧ j ≠ d), Polynomial.C (g₁.coeff j * Z₀ ^ j) * W_K ^ j := by
        have hd_mem : d ∈ g₁.support := Polynomial.mem_support_iff.mpr (by rw [← ha_eq]; exact ha_ne)
        have hpart : g₁.support = (g₁.support.filter (fun j => j = 0)) ∪ ({d} ∪ g₁.support.filter (fun j => 1 ≤ j ∧ j ≠ d)) := by
          ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
          constructor
          · intro hj
            by_cases hj0 : j = 0
            · exact Or.inl ⟨hj, hj0⟩
            · by_cases hjd : j = d
              · exact Or.inr (Or.inl hjd)
              · exact Or.inr (Or.inr ⟨hj, Nat.pos_of_ne_zero hj0, hjd⟩)
          · rintro (⟨hj, _⟩ | rfl | ⟨hj, _⟩)
            · exact hj
            · exact hd_mem
            · exact hj
        have hdisj1 : Disjoint (g₁.support.filter (fun j => j = 0)) ({d} ∪ g₁.support.filter (fun j => 1 ≤ j ∧ j ≠ d)) := by
          rw [Finset.disjoint_left]; intro j hj1 hj2
          have hj0 : j = 0 := (Finset.mem_filter.mp hj1).2
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter] at hj2
          rcases hj2 with rfl | ⟨_, h1, _⟩ <;> omega
        have hdisj2 : Disjoint ({d} : Finset ℕ) (g₁.support.filter (fun j => 1 ≤ j ∧ j ≠ d)) := by
          rw [Finset.disjoint_left]; intro j hj1 hj2
          have hjd : j = d := Finset.mem_singleton.mp hj1
          exact (Finset.mem_filter.mp hj2).2.2 hjd
        conv_lhs => rw [hpart]
        rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton]
        have hzero_term : ∑ j ∈ g₁.support.filter (fun j => j = 0), (Polynomial.monomial j (g₁.coeff j)).comp Z_K =
            Polynomial.C (g₁.coeff 0) := by
          by_cases h0 : 0 ∈ g₁.support
          · have hfeq : g₁.support.filter (fun j => j = 0) = {0} := by
              ext j; simp only [Finset.mem_filter, Finset.mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨h ▸ h0, h⟩⟩
            rw [hfeq, Finset.sum_singleton, Polynomial.monomial_zero_left, Polynomial.C_comp]
          · have hfeq : g₁.support.filter (fun j => j = 0) = ∅ := by
              ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]; rintro ⟨hj, rfl⟩; exact h0 hj
            rw [hfeq, Finset.sum_empty, Polynomial.notMem_support_iff.mp h0, map_zero]
        have hmon_comp (j : ℕ) : (Polynomial.monomial j (g₁.coeff j)).comp Z_K =
            Polynomial.C (g₁.coeff j * Z₀ ^ j) * W_K ^ j := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
            Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul]
        rw [hzero_term, hmon_comp d, Finset.sum_congr rfl (fun j _ => hmon_comp j)]; ring
      rw [h0_split, ← ha_eq, ← hS₀_def, add_assoc]
      congr 1; congr 1; apply Finset.sum_congr rfl; intro j _
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, ← mul_assoc, ← Polynomial.C_mul,
        ← mul_assoc, mul_inv_cancel₀ hS₀_ne, one_mul]
    have hwp_z1 : wp 2 z1_poly =
        Polynomial.C (wp 2 z₁α) +
        Polynomial.C S₀ * ((1 + Polynomial.C (u₀⁻¹ ^ 2) * Polynomial.X ^ 2) ^ d -
          Polynomial.C (S₀⁻¹ * a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d) := by
      have hC : wp 2 (Polynomial.C z₁α) = Polynomial.C (wp 2 z₁α) := by
        unfold wp; rw [map_sub, map_pow]
      have hA_pow : (Polynomial.C (a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d) ^ 2 =
          Polynomial.C S₀ * (1 + Polynomial.C (u₀⁻¹ ^ 2) * Polynomial.X ^ 2) ^ d := by
        have hsq : (Polynomial.C u₀ + Polynomial.X) ^ 2 = Polynomial.C (u₀ ^ 2) + Polynomial.X ^ 2 := by
          have h2L : (2 : Polynomial L) = 0 := by
            rw [← Nat.cast_ofNat (n := 2), ← Polynomial.C_eq_natCast, CharP.cast_eq_zero L 2, map_zero]
          calc (Polynomial.C u₀ + Polynomial.X) ^ 2
              = Polynomial.C u₀ ^ 2 + 2 * Polynomial.C u₀ * Polynomial.X + Polynomial.X ^ 2 := by ring
            _ = Polynomial.C (u₀ ^ 2) + Polynomial.X ^ 2 := by rw [h2L, zero_mul, zero_mul, add_zero, map_pow]
        have hfac : Polynomial.C (u₀ ^ 2) + Polynomial.X ^ 2 =
            Polynomial.C (u₀ ^ 2) * (1 + Polynomial.C (u₀⁻¹ ^ 2) * Polynomial.X ^ 2) := by
          rw [mul_add, mul_one, ← mul_assoc, ← Polynomial.C_mul, ← mul_pow, mul_inv_cancel₀ hu₀, one_pow, map_one, one_mul]
        calc (Polynomial.C (a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d) ^ 2
            = Polynomial.C ((a_d ^ e) ^ 2) * ((Polynomial.C u₀ + Polynomial.X) ^ 2) ^ d := by
                rw [mul_pow, ← Polynomial.C_pow, pow_right_comm (Polynomial.C u₀ + Polynomial.X) d 2]
          _ = Polynomial.C ((a_d ^ e) ^ 2) * (Polynomial.C (u₀ ^ 2) * (1 + Polynomial.C (u₀⁻¹ ^ 2) * Polynomial.X ^ 2)) ^ d := by
                rw [hsq, hfac]
          _ = Polynomial.C ((a_d ^ e) ^ 2 * (u₀ ^ 2) ^ d) * (1 + Polynomial.C (u₀⁻¹ ^ 2) * Polynomial.X ^ 2) ^ d := by
                rw [mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul]
          _ = Polynomial.C S₀ * (1 + Polynomial.C (u₀⁻¹ ^ 2) * Polynomial.X ^ 2) ^ d := by
                congr 2; rw [hS₀_pow, mul_pow, pow_right_comm u₀ 2 d]
      have hwp_A : wp 2 (Polynomial.C (a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d) =
          Polynomial.C S₀ * ((1 + Polynomial.C (u₀⁻¹ ^ 2) * Polynomial.X ^ 2) ^ d -
            Polynomial.C (S₀⁻¹ * a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d) := by
        unfold wp; rw [hA_pow, mul_sub, ← mul_assoc, ← Polynomial.C_mul, ← mul_assoc, mul_inv_cancel₀ hS₀_ne, one_mul]
      dsimp only [z1_poly]; rw [wp_add, hC, hwp_A]
    rw [hg1_comp, hwp_z1, hC_def]
    have hC_inv : Polynomial.C S₀ * Polynomial.C (S₀⁻¹ * (wp 2 z₁α + (α - g₁.coeff 0))) =
        Polynomial.C (wp 2 z₁α) + Polynomial.C α - Polynomial.C (g₁.coeff 0) := by
      rw [← Polynomial.C_mul, ← mul_assoc, mul_inv_cancel₀ hS₀_ne, one_mul, map_add, map_sub]; ring
    calc Polynomial.C (g₁.coeff 0) + Polynomial.C S₀ * (W_K ^ d + E_fixed.comp W_K) - Polynomial.C α -
            (Polynomial.C (wp 2 z₁α) + Polynomial.C S₀ * ((1 + Polynomial.C (u₀⁻¹ ^ 2) * Polynomial.X ^ 2) ^ d -
              Polynomial.C (S₀⁻¹ * a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d))
        = Polynomial.C S₀ * (W_K ^ d + E_fixed.comp W_K - 1 -
            (((1 + Polynomial.C (u₀⁻¹ ^ 2) * Polynomial.X ^ 2) ^ d - 1) -
              Polynomial.C (S₀⁻¹ * a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d)) -
          (Polynomial.C (wp 2 z₁α) + Polynomial.C α - Polynomial.C (g₁.coeff 0)) := by ring
      _ = Polynomial.C S₀ * (W_K ^ d + E_fixed.comp W_K - 1 -
            (Polynomial.C (S₀⁻¹ * (wp 2 z₁α + (α - g₁.coeff 0))) +
              ((1 + Polynomial.C (u₀⁻¹ ^ 2) * Polynomial.X ^ 2) ^ d - 1) -
              Polynomial.C (S₀⁻¹ * a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d)) := by
          rw [← hC_inv]; ring
  change IsCollapsedAt v 2 (z1_poly * (g₁.comp Z_K - Polynomial.C α - wp 2 z1_poly)) (addVal v u₀ + η)
  rw [hres_eq]
  have hord : W_K ^ d + E_fixed.comp W_K - 1 - C_delta = W_K ^ d - 1 + E_fixed.comp W_K - C_delta := by ring
  rw [hord]
  have hres_gb := chordNewtonPoly_residual_gaussBound v 2 hd1 hnd hγ₁_pos hEf1 hC_gb K
  have hSres_gb := hasGaussBound_C_mul v (Or.inr le_rfl : HasValGe v S₀ (addVal v S₀)) hres_gb
  have hprod_gb := hasGaussBound_mul v hz1_gb hSres_gb
  have hnonneg : (0 : ℝ) ≤ B_z + (addVal v S₀ + ((K + 1 : ℕ) : ℝ) * γ₁) := by
    have hK_r : (K₁ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have h1 : -(addVal v S₀ + B_z) < (K₁ : ℝ) * γ₁ := (div_lt_iff₀ hγ₁_pos).mp hK₁
    have h2 : (K₁ : ℝ) * γ₁ ≤ ((K + 1 : ℕ) : ℝ) * γ₁ :=
      mul_le_mul_of_nonneg_right (by push_cast; linarith) hγ₁_pos.le
    linarith
  have hgb0 := hasGaussBound_mono v hnonneg hprod_gb
  exact isCollapsedAt_of_all_coeffs v 2 _ _ (fun j _ => by simpa using hgb0 j)

lemma isCollapsedAt_comp_of_gaussBound [PerfectRing L p]
    {g Z : Polynomial L} {r ρ : ℝ}
    (hg : IsCollapsedAt v p g r) (hZ : HasGaussBound v Z ρ r) :
    IsCollapsedAt v p (g.comp Z) ρ := by
  obtain ⟨U, hU⟩ := asReduce_sub_mem_wp_poly p g
  set h := asReduce p g
  have heq : InWP p (g.comp Z - h.comp Z) := by
    refine ⟨U.comp Z, ?_⟩
    have hw : wp p (U.comp Z) = (wp p U).comp Z := by
      unfold wp; simp [Polynomial.sub_comp, Polynomial.pow_comp]
    rw [hw, hU, Polynomial.sub_comp]
  apply isCollapsedAt_of_asEq_poly v p heq
  have hsplit : h.comp Z = Polynomial.C (h.coeff 0) + (h - Polynomial.C (h.coeff 0)).comp Z := by
    rw [Polynomial.sub_comp, Polynomial.C_comp]; ring
  rw [hsplit]
  have hC_col : IsCollapsedAt v p (Polynomial.C (h.coeff 0)) ρ := by
    intro j hj1 _
    rw [← Polynomial.monomial_zero_left, asReduce_monomial, splitP_zero, frobInv_zero,
      Polynomial.monomial_zero_left, Polynomial.coeff_C, ite_eq_right_iff.mpr (by omega)]
    exact hasValGe_zero v _
  have hrem_col : IsCollapsedAt v p ((h - Polynomial.C (h.coeff 0)).comp Z) ρ := by
    have hcomp_gb : HasGaussBound v ((h - Polynomial.C (h.coeff 0)).comp Z) ρ 0 := by
      have hEq : (h - Polynomial.C (h.coeff 0)).comp Z =
          ∑ j ∈ (h - Polynomial.C (h.coeff 0)).support,
            Polynomial.C ((h - Polynomial.C (h.coeff 0)).coeff j) * Z ^ j := by
        conv_lhs => rw [(h - Polynomial.C (h.coeff 0)).as_sum_support]; rw [Polynomial.sum_comp]
        apply Finset.sum_congr rfl; intro j _
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp]
      rw [hEq]; apply hasGaussBound_sum; intro j hj
      have hj0 : j ≠ 0 := by
        intro h0; subst h0; exact (Polynomial.mem_support_iff.mp hj) (by simp)
      have hndj : ¬ p ∣ j := by
        intro hdvd; apply Polynomial.mem_support_iff.mp hj
        rw [Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right_iff.mpr (fun h0 => absurd h0 hj0), sub_zero]
        exact asReduce_coeff_dvd p g hj0 hdvd
      have hcj : HasValGe v ((h - Polynomial.C (h.coeff 0)).coeff j) (-(j : ℝ) * r) := by
        rw [Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right_iff.mpr (fun h0 => absurd h0 hj0), sub_zero]
        exact hg j (Nat.pos_of_ne_zero hj0) hndj
      have hm := hasGaussBound_C_mul v hcj (hasGaussBound_pow v hZ j)
      exact hasGaussBound_mono v (by ring_nf; exact le_rfl) hm
    exact isCollapsedAt_of_all_coeffs v p _ _ (fun n _ => by simpa using hcomp_gb n)
  exact isCollapsedAt_add v p hC_col hrem_col

private theorem heisenberg_char2_reduced_surjective [CharP L 2] [PerfectRing L 2]
    (hHensel : ∀ u : L, v u < 1 → InWP 2 u)
    (hHenselRoot : HasHenselSimpleRoot v)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {f₁' f₃_2 : Polynomial L} {x₀ c₀' : L} {r₁ : ℝ} {d : ℕ}
    (hedge1' : HasMinEdgeNonP v 2 (shiftPoly f₁' x₀) r₁ d)
    (hh3_cd : (asReduce 2 (shiftPoly f₃_2 x₀)).coeff d = 0)
    (α β : L) :
    ∃ x z₁ : L, HasValGt v (x - x₀) r₁ ∧ wp 2 z₁ = f₁'.eval x - α ∧
      ASEq 2 (z₁ * (f₁'.eval x + c₀') + f₃_2.eval x) β := by
  classical
  set g₁ := shiftPoly f₁' x₀
  set a_d := g₁.coeff d
  have ⟨hd1, hnd, ha_ne, hμ1_neg, _, _⟩ := hedge1'
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  set h₃ := asReduce 2 (shiftPoly f₃_2 x₀)
  obtain ⟨ε₁, hε₁_pos, hε₁_spec⟩ := exists_strict_dom_eps_of_minEdge v 2 hedge1'
  -- Shrink `ε` so `μ₁(r₁ + ε) < 0` (so ONE fixed `z₁α` works uniformly across `(r₁, r₁ + ε)`!).
  let ε_neg : ℝ := (-(addVal v a_d + (d : ℝ) * r₁)) / (2 * (d : ℝ))
  have hε_neg_pos : 0 < ε_neg := div_pos (by linarith) (by linarith)
  -- Pick `ε_use` simultaneously valid for `g₁` (and `h₃` if uncollapsed):
  by_cases hcol3 : IsCollapsedAt v 2 h₃ r₁
  · -- Subcase A: `h₃` is collapsed at `r₁`!
    let ε : ℝ := min ε₁ ε_neg
    have hε_pos : 0 < ε := lt_min hε₁_pos hε_neg_pos
    let μ_hi : ℝ := addVal v a_d + (d : ℝ) * (r₁ + ε)
    have hμ_hi_neg : μ_hi < 0 := by
      have hle : ε ≤ ε_neg := min_le_right _ _
      have hmul : (d : ℝ) * ε ≤ (d : ℝ) * ε_neg := mul_le_mul_of_nonneg_left hle hd_pos.le
      have hval : (d : ℝ) * ε_neg = -(addVal v a_d + (d : ℝ) * r₁) / 2 := by dsimp only [ε_neg]; field_simp
      dsimp only [μ_hi]; linarith
    -- Choose FIXED `z₁α` BEFORE `r₀`!
    let c₀_α : L := -(α - g₁.coeff 0)
    let B : ℝ := max 1 (|addVal v c₀_α| + 1)
    have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hc₀_ge : HasValGe v c₀_α (min (-(2 : ℝ) * B) (μ_hi / 2)) := by
      by_cases hc0 : c₀_α = 0
      · exact Or.inl hc0
      · right; have := neg_abs_le (addVal v c₀_α); have := le_max_right (1 : ℝ) (|addVal v c₀_α| + 1)
        exact le_trans (min_le_left _ _) (by nlinarith)
    obtain ⟨z₁α, _, hz₁α_err⟩ :=
      (approx_bounded_wp_supercritical_iff v 2 hB_pos (by linarith : μ_hi / 2 < 0) c₀_α).mpr hc₀_ge
    let C_lin : L := frobInv 2 1 z₁α + z₁α ^ 2 + (α + c₀' - 1)
    obtain ⟨e, m, _, hpem⟩ := exists_coprime_pe_eq_one_add_md 2 hd1 hnd
    let bad_r : Finset ℝ := {(addVal v C_lin - addVal v a_d) / (d : ℝ)}
    let bad_u : Finset ℝ := bad_r.image fun r₀ => (r₀ - (m : ℝ) * addVal v a_d) / (2 : ℝ)
    obtain ⟨u₀, hu₀, hu₀_lo, hu₀_hi, hu₀_notbad⟩ :=
      exists_addVal_between_avoiding v 2 hNontriv
        (div_lt_div_of_pos_right (by linarith : r₁ - (m : ℝ) * addVal v a_d < r₁ + ε - (m : ℝ) * addVal v a_d) (by norm_num : (0 : ℝ) < 2))
        bad_u
    set Z₀ : L := a_d ^ m * u₀ ^ 2
    have hZ₀_ne : Z₀ ≠ 0 := mul_ne_zero (pow_ne_zero m ha_ne) (pow_ne_zero 2 hu₀)
    have hZ₀_val : addVal v Z₀ = (m : ℝ) * addVal v a_d + (2 : ℝ) * addVal v u₀ := by
      dsimp only [Z₀]; rw [addVal_mul v (pow_ne_zero m ha_ne) (pow_ne_zero 2 hu₀),
        addVal_pow v ha_ne m, addVal_pow v hu₀ 2]; push_cast; ring
    have hr₀_gt : r₁ < addVal v Z₀ := by
      have h1 := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hu₀_lo; rw [hZ₀_val]; linarith
    have hr₀_lt : addVal v Z₀ < r₁ + ε := by
      have h1 := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hu₀_hi; rw [hZ₀_val]; linarith
    obtain ⟨hS₀_neg', γ_dom, hγ_dom, hdom1⟩ :=
      hε₁_spec (addVal v Z₀) hr₀_gt (lt_of_lt_of_le hr₀_lt (by dsimp only [ε]; linarith [min_le_left ε₁ ε_neg]))
    set S₀ : L := a_d * Z₀ ^ d
    have hS₀_ne : S₀ ≠ 0 := mul_ne_zero ha_ne (pow_ne_zero d hZ₀_ne)
    have hS₀_val : addVal v S₀ = addVal v a_d + (d : ℝ) * addVal v Z₀ := by
      dsimp only [S₀]; rw [addVal_mul v ha_ne (pow_ne_zero d hZ₀_ne), addVal_pow v hZ₀_ne d]
    have hS₀_neg : addVal v S₀ < 0 := by rwa [hS₀_val]
    have hS₀_lt_hi : addVal v S₀ < μ_hi := by
      rw [hS₀_val]; dsimp only [μ_hi]; nlinarith
    have hS₀_pow : S₀ = (a_d ^ e * u₀ ^ d) ^ 2 := by
      dsimp only [S₀, Z₀]
      rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_succ', mul_pow, ← pow_mul, ← pow_mul,
        show m * d + 1 = 2 * e by omega, mul_comm d 2, mul_comm e 2]
    have haeu_val : addVal v (a_d ^ e * u₀ ^ d) = addVal v S₀ / (2 : ℝ) := by
      have hne : a_d ^ e * u₀ ^ d ≠ 0 := mul_ne_zero (pow_ne_zero e ha_ne) (pow_ne_zero d hu₀)
      have hh := congrArg (addVal v) hS₀_pow; rw [addVal_pow v hne 2] at hh
      exact eq_div_of_mul_eq (by norm_num) (by push_cast at hh; linarith)
    have hC_ne_S₀ : C_lin = 0 ∨ addVal v C_lin ≠ addVal v S₀ := by
      right; intro heq; apply hu₀_notbad; apply Finset.mem_image.mpr
      refine ⟨addVal v Z₀, ?_, by rw [hZ₀_val]; field_simp; ring⟩
      have hr : addVal v Z₀ = (addVal v C_lin - addVal v a_d) / (d : ℝ) :=
        eq_div_of_mul_eq hd_pos.ne' (by rw [hS₀_val] at heq; linarith)
      simp [bad_r, hr]
    let γ_α : ℝ := -μ_hi / 2
    have hγ_α : 0 < γ_α := by dsimp only [γ_α]; linarith
    have hresα : HasValGe v (wp 2 z₁α + (α - g₁.coeff 0)) (addVal v S₀ + γ_α) := by
      have hrew : wp 2 z₁α + (α - g₁.coeff 0) = wp 2 z₁α - c₀_α := by dsimp only [c₀_α]; ring
      rw [hrew]; exact CoupledAS.hasValGe_mono v (by dsimp only [γ_α]; linarith) hz₁α_err
    let η_lin : ℝ := if addVal v C_lin + addVal v S₀ / 2 < 0 then (-(addVal v C_lin + addVal v S₀ / 2)) / 4 else 1
    have hη_lin_pos : 0 < η_lin := by dsimp only [η_lin]; split_ifs with h <;> linarith
    let η : ℝ := min (min (-(3 / 2 * addVal v S₀) / 4) η_lin) 1
    have hη_pos : 0 < η := lt_min (lt_min (by linarith) hη_lin_pos) one_pos
    obtain ⟨hγ₁_pos, hEf_dom, hC_gb, K₀, htr⟩ :=
      chord_newton_general_transfer v 2 hHensel hHenselRoot hNontriv hd1 hnd hpem hu₀ ha_ne
        hr₀_gt hS₀_neg hγ_dom hdom1 hγ_α hresα hη_pos (m_r := 1) (q := 0)
        (fun _ => f₁' + Polynomial.C c₀') (fun _ => f₃_2) Fin.elim0
    set E_fixed : Polynomial L :=
      ∑ j ∈ g₁.support.filter (fun j => 1 ≤ j ∧ j ≠ d),
        Polynomial.monomial j (S₀⁻¹ * (g₁.coeff j * Z₀ ^ j))
    set C_delta : Polynomial L :=
      Polynomial.C (S₀⁻¹ * (wp 2 z₁α + (α - g₁.coeff 0))) +
      ((1 + Polynomial.C (u₀⁻¹ ^ 2) * Polynomial.X ^ 2) ^ d - 1) -
      Polynomial.C (S₀⁻¹ * a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d
    set γ₁ : ℝ := min (min γ_dom γ_α) (min (-(2 - 1 : ℝ) * addVal v S₀ / (2 : ℝ)) ((2 : ℝ) * η))
    have hEf1 : ∀ j : ℕ, HasValGe v (E_fixed.coeff j) γ₁ := fun j =>
      CoupledAS.hasValGe_mono v (le_trans (min_le_left _ _) (min_le_left _ _)) (hEf_dom j)
    obtain ⟨K₁, hK₁⟩ := char2_residual_poly_collapsed v hd1 hnd hpem ha_ne hu₀ rfl rfl rfl hS₀_neg
      rfl rfl hγ₁_pos hEf1 hC_gb hη_pos
    let K : ℕ := max K₀ K₁
    set W_K := chordNewtonPoly d E_fixed C_delta K
    set Z_K := Polynomial.C Z₀ * W_K
    set A := Polynomial.C (a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d
    set z1_poly := Polynomial.C z₁α + A
    set Q_row := z1_poly * (shiftPoly (f₁' + Polynomial.C c₀') x₀).comp Z_K + (shiftPoly f₃_2 x₀).comp Z_K
    have hres_col := hK₁ K (le_max_right K₀ K₁)
    have hf3_col : IsCollapsedAt v 2 ((shiftPoly f₃_2 x₀).comp Z_K) (addVal v u₀ + η) := by
      have hf3_r1 : IsCollapsedAt v 2 (shiftPoly f₃_2 x₀) r₁ := by
        intro j hj1 hndj
        have h := hcol3 j hj1 hndj
        rwa [asReduce_idempotent 2 (shiftPoly f₃_2 x₀)] at h
      have hW_gb := chordNewtonPoly_sub_one_gaussBound v 2 hnd hγ₁_pos hEf1 hC_gb K
      have hW_gb0 : HasGaussBound v W_K (addVal v u₀ + η) 0 := by
        have h1 : W_K = 1 + (W_K - 1) := by ring
        rw [h1]; exact hasGaussBound_add v (by simpa using hasGaussBound_C v (Or.inr (le_of_eq (addVal_one v).symm)))
          (hasGaussBound_mono v hγ₁_pos.le hW_gb)
      have hZK_gb : HasGaussBound v Z_K (addVal v u₀ + η) (addVal v Z₀) := by
        simpa using hasGaussBound_C_mul v (Or.inr le_rfl : HasValGe v Z₀ (addVal v Z₀)) hW_gb0
      exact isCollapsedAt_comp_of_gaussBound v 2 hf3_r1 (hasGaussBound_mono v hr₀_gt.le hZK_gb)
    have hmain_exact := char2_main_poly_coeff1_exact v hd1 hnd ha_ne hu₀ hS₀_neg haeu_val hη_pos
      (lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith))
      hC_ne_S₀ (fun _ hneg => lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by dsimp only [η_lin]; rw [ite_eq_left_iff.mpr (fun h => absurd hneg h)]; linarith))
    have hQ_notcol : ¬ IsCollapsedAt v 2 Q_row (addVal v u₀ + η) := by
      intro hcol
      have hsplit : Q_row - (z1_poly * (wp 2 z1_poly + Polynomial.C (α + c₀'))) =
          z1_poly * (g₁.comp Z_K - Polynomial.C α - wp 2 z1_poly) + (shiftPoly f₃_2 x₀).comp Z_K := by
        dsimp only [Q_row, g₁]; unfold shiftPoly; simp [Polynomial.add_comp, Polynomial.C_comp]; ring
      have h1_col : IsCollapsedAt v 2 (z1_poly * (wp 2 z1_poly + Polynomial.C (α + c₀'))) (addVal v u₀ + η) := by
        have hrew : z1_poly * (wp 2 z1_poly + Polynomial.C (α + c₀')) =
            Q_row + Polynomial.C (zcast 2 (-1 : ZMod 2) : L) *
              (z1_poly * (g₁.comp Z_K - Polynomial.C α - wp 2 z1_poly) + (shiftPoly f₃_2 x₀).comp Z_K) := by
          rw [← hsplit, zcast_neg, zcast_one, map_neg, map_one]; ring
        rw [hrew]; exact isCollapsedAt_add v 2 hcol (isCollapsedAt_zcast_smul v 2 (-1) (isCollapsedAt_add v 2 hres_col hf3_col))
      have h2_col : IsCollapsedAt v 2 (A ^ 3 + Polynomial.C C_lin * A +
          Polynomial.C (z₁α ^ 3 + (α + c₀' - 1) * z₁α)) (addVal v u₀ + η) := by
        have heq := inWP_neg 2 (char2_poly_z1_cube_wp_equiv A z₁α (α + c₀'))
        have heq' : InWP 2 ((A ^ 3 + Polynomial.C C_lin * A +
            Polynomial.C (z₁α ^ 3 + (α + c₀' - 1) * z₁α)) -
            z1_poly * (wp 2 z1_poly + Polynomial.C (α + c₀'))) := by
          convert heq using 1; dsimp only [z1_poly, C_lin]; ring
        exact isCollapsedAt_of_asEq_poly v 2 heq' h1_col
      have hc1 := h2_col 1 le_rfl (Nat.Prime.not_dvd_one (by decide : Nat.Prime 2))
      have hC0 : (asReduce 2 (Polynomial.C (z₁α ^ 3 + (α + c₀' - 1) * z₁α))).coeff 1 = 0 := by
        rw [← Polynomial.monomial_zero_left, asReduce_monomial, splitP_zero, frobInv_zero,
          Polynomial.monomial_zero_left, Polynomial.coeff_C, ite_eq_right_iff.mpr (by omega)]
      rw [asReduce_add, Polynomial.coeff_add, hC0, add_zero] at hc1
      have hge := hc1.resolve_left hmain_exact.1
      rw [hmain_exact.2] at hge; push_cast at hge
      have hV_le : (if C_lin ≠ 0 ∧ addVal v C_lin < addVal v S₀
          then addVal v C_lin + addVal v S₀ / 2 else 3 / 2 * addVal v S₀) ≤ 3 / 2 * addVal v S₀ := by
        split_ifs with h
        · linarith [h.2]
        · exact le_rfl
      have hη_le : η ≤ -(3 / 2 * addVal v S₀) / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
      linarith
    have hQ_bot := collapsedSubspace_fin1_eq_bot v 2
      (Q := Fin.append (fun _ : Fin 1 => Q_row) (fun j : Fin 0 => (shiftPoly (Fin.elim0 j) x₀).comp Z_K)) hQ_notcol
    obtain ⟨_, htr_sol⟩ := htr K (le_max_left K₀ K₁)
    obtain ⟨x, z₁, hx₁, _, _, hwp1, hrow2, _⟩ := htr_sol hQ_bot (fun _ => β) Fin.elim0
    exact ⟨x, z₁, hx₁, hwp1, by simpa using hrow2 0⟩
  · -- Subcase B: `h₃` is UNCOLLAPSED at `r₁` with minimal odd edge `b_s Z^s`, `s ≠ d`, `s ≠ 2d`!
    obtain ⟨s, hedge3⟩ := exists_hasMinEdgeNonP_of_reduced_uncollapsed v 2 (asReduce_idempotent 2 _) hcol3
    have ⟨hs1, hns, hb_ne, _, _, _⟩ := hedge3
    have hsd : s ≠ d := fun heq => hb_ne (by rw [heq, hh3_cd])
    have hs2d : s ≠ 2 * d := fun heq => hns ⟨d, heq⟩
    obtain ⟨ε₃, hε₃_pos, hε₃_spec⟩ := exists_strict_dom_eps_of_minEdge v 2 hedge3
    let ε : ℝ := min (min ε₁ ε₃) ε_neg
    have hε_pos : 0 < ε := lt_min (lt_min hε₁_pos hε₃_pos) hε_neg_pos
    let μ_hi : ℝ := addVal v a_d + (d : ℝ) * (r₁ + ε)
    have hμ_hi_neg : μ_hi < 0 := by
      have hle : ε ≤ ε_neg := min_le_right _ _
      have hmul : (d : ℝ) * ε ≤ (d : ℝ) * ε_neg := mul_le_mul_of_nonneg_left hle hd_pos.le
      have hval : (d : ℝ) * ε_neg = -(addVal v a_d + (d : ℝ) * r₁) / 2 := by dsimp only [ε_neg]; field_simp
      dsimp only [μ_hi]; linarith
    let c₀_α : L := -(α - g₁.coeff 0)
    let B : ℝ := max 1 (|addVal v c₀_α| + 1)
    have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hc₀_ge : HasValGe v c₀_α (min (-(2 : ℝ) * B) (μ_hi / 2)) := by
      by_cases hc0 : c₀_α = 0
      · exact Or.inl hc0
      · right; have := neg_abs_le (addVal v c₀_α); have := le_max_right (1 : ℝ) (|addVal v c₀_α| + 1)
        exact le_trans (min_le_left _ _) (by nlinarith)
    obtain ⟨z₁α, _, hz₁α_err⟩ :=
      (approx_bounded_wp_supercritical_iff v 2 hB_pos (by linarith : μ_hi / 2 < 0) c₀_α).mpr hc₀_ge
    let C_lin : L := frobInv 2 1 z₁α + z₁α ^ 2 + (α + c₀' - 1)
    obtain ⟨e, m, _, hpem⟩ := exists_coprime_pe_eq_one_add_md 2 hd1 hnd
    let sd_r : ℝ := (s : ℝ) - (d : ℝ)
    let s2d_r : ℝ := (s : ℝ) - 2 * (d : ℝ)
    have hsd_r : sd_r ≠ 0 := fun h0 => hsd (by exact_mod_cast sub_eq_zero.mp h0)
    have hs2d_r : s2d_r ≠ 0 := fun h0 => hs2d (by
      have h : (s : ℝ) = ((2 * d : ℕ) : ℝ) := by push_cast; dsimp only [s2d_r] at h0; linarith
      exact Nat.cast_injective h)
    let bad_r : Finset ℝ :=
      { (addVal v C_lin - addVal v a_d) / (d : ℝ),
        (addVal v a_d - addVal v (h₃.coeff s)) / sd_r,
        (2 * addVal v a_d - addVal v (h₃.coeff s)) / s2d_r,
        (addVal v C_lin + addVal v a_d - addVal v (h₃.coeff s)) / sd_r }
    let bad_u : Finset ℝ := bad_r.image fun r₀ => (r₀ - (m : ℝ) * addVal v a_d) / (2 : ℝ)
    obtain ⟨u₀, hu₀, hu₀_lo, hu₀_hi, hu₀_notbad⟩ :=
      exists_addVal_between_avoiding v 2 hNontriv
        (div_lt_div_of_pos_right (by linarith : r₁ - (m : ℝ) * addVal v a_d < r₁ + ε - (m : ℝ) * addVal v a_d) (by norm_num : (0 : ℝ) < 2))
        bad_u
    set Z₀ : L := a_d ^ m * u₀ ^ 2
    have hZ₀_ne : Z₀ ≠ 0 := mul_ne_zero (pow_ne_zero m ha_ne) (pow_ne_zero 2 hu₀)
    have hZ₀_val : addVal v Z₀ = (m : ℝ) * addVal v a_d + (2 : ℝ) * addVal v u₀ := by
      dsimp only [Z₀]; rw [addVal_mul v (pow_ne_zero m ha_ne) (pow_ne_zero 2 hu₀),
        addVal_pow v ha_ne m, addVal_pow v hu₀ 2]; push_cast; ring
    have hr₀_gt : r₁ < addVal v Z₀ := by
      have h1 := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hu₀_lo; rw [hZ₀_val]; linarith
    have hr₀_lt : addVal v Z₀ < r₁ + ε := by
      have h1 := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hu₀_hi; rw [hZ₀_val]; linarith
    obtain ⟨hS₀_neg', γ_dom, hγ_dom, hdom1⟩ :=
      hε₁_spec (addVal v Z₀) hr₀_gt (lt_of_lt_of_le hr₀_lt (by dsimp only [ε]; linarith [le_trans (min_le_left (min ε₁ ε₃) ε_neg) (min_le_left ε₁ ε₃)]))
    obtain ⟨hν₃_neg, γ₃, hγ₃, hdom3_raw⟩ :=
      hε₃_spec (addVal v Z₀) hr₀_gt (lt_of_lt_of_le hr₀_lt (by dsimp only [ε]; linarith [le_trans (min_le_left (min ε₁ ε₃) ε_neg) (min_le_right ε₁ ε₃)]))
    set S₀ : L := a_d * Z₀ ^ d
    have hS₀_ne : S₀ ≠ 0 := mul_ne_zero ha_ne (pow_ne_zero d hZ₀_ne)
    have hS₀_val : addVal v S₀ = addVal v a_d + (d : ℝ) * addVal v Z₀ := by
      dsimp only [S₀]; rw [addVal_mul v ha_ne (pow_ne_zero d hZ₀_ne), addVal_pow v hZ₀_ne d]
    have hS₀_neg : addVal v S₀ < 0 := by rwa [hS₀_val]
    have hS₀_lt_hi : addVal v S₀ < μ_hi := by rw [hS₀_val]; dsimp only [μ_hi]; nlinarith
    have hS₀_pow : S₀ = (a_d ^ e * u₀ ^ d) ^ 2 := by
      dsimp only [S₀, Z₀]
      rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_succ', mul_pow, ← pow_mul, ← pow_mul,
        show m * d + 1 = 2 * e by omega, mul_comm d 2, mul_comm e 2]
    have haeu_val : addVal v (a_d ^ e * u₀ ^ d) = addVal v S₀ / (2 : ℝ) := by
      have hne : a_d ^ e * u₀ ^ d ≠ 0 := mul_ne_zero (pow_ne_zero e ha_ne) (pow_ne_zero d hu₀)
      have hh := congrArg (addVal v) hS₀_pow; rw [addVal_pow v hne 2] at hh
      exact eq_div_of_mul_eq (by norm_num) (by push_cast at hh; linarith)
    have hdom3 : ∀ j : ℕ, 1 ≤ j → j ≠ s →
        HasValGe v (h₃.coeff j * Z₀ ^ j) (addVal v (h₃.coeff s) + (s : ℝ) * addVal v Z₀ + γ₃) := by
      intro j hj1 hjs
      have hm := CoupledAS.hasValGe_mul v (hdom3_raw j hj1 hjs)
        (Or.inr (le_of_eq (addVal_pow v hZ₀_ne j).symm))
      exact CoupledAS.hasValGe_mono v (by dsimp only [h₃]; linarith) hm
    have hr0_notbad : addVal v Z₀ ∉ bad_r := fun hmem => by
      apply hu₀_notbad; apply Finset.mem_image.mpr
      refine ⟨addVal v Z₀, hmem, by rw [hZ₀_val]; field_simp; ring⟩
    set ν₃ : ℝ := addVal v (h₃.coeff s) + (s : ℝ) * addVal v Z₀
    set γ_S : ℝ := -(2 - 1 : ℝ) * addVal v S₀ / (2 : ℝ)
    have hγS_pos : 0 < γ_S := by dsimp only [γ_S]; linarith
    have hC_ne_S₀ : C_lin = 0 ∨ addVal v C_lin ≠ addVal v S₀ := by
      right; intro heq; apply hr0_notbad
      have hr : addVal v Z₀ = (addVal v C_lin - addVal v a_d) / (d : ℝ) :=
        eq_div_of_mul_eq hd_pos.ne' (by rw [hS₀_val] at heq; linarith)
      simp [bad_r, hr]
    have hν₃_ne_S₀ : ν₃ ≠ addVal v S₀ := fun heq => hr0_notbad (by
      have hr : addVal v Z₀ = (addVal v a_d - addVal v (h₃.coeff s)) / sd_r :=
        eq_div_of_mul_eq hsd_r (by rw [hS₀_val] at heq; dsimp only [ν₃, sd_r] at *; linarith)
      simp [bad_r, hr])
    set V_main : ℝ := if C_lin ≠ 0 ∧ addVal v C_lin < addVal v S₀
      then addVal v C_lin + addVal v S₀ / 2 else 3 / 2 * addVal v S₀
    have hV_sep : V_main ≠ min (ν₃ + γ_S) (ν₃ / 2) := by
      intro heq
      have hγS_eq : γ_S = -addVal v S₀ / 2 := by dsimp only [γ_S]; ring
      dsimp only [V_main] at heq
      split_ifs at heq with hC
      · -- `V_main = addVal v C_lin + addVal v S₀ / 2`, with `addVal v C_lin < addVal v S₀ < 0`!
        rcases min_cases (ν₃ + γ_S) (ν₃ / 2) with ⟨hmin, hle⟩ | ⟨hmin, hle⟩
        · rw [hmin, hγS_eq] at heq
          apply hr0_notbad
          have hr : addVal v Z₀ = (addVal v C_lin + addVal v a_d - addVal v (h₃.coeff s)) / sd_r :=
            eq_div_of_mul_eq hsd_r (by rw [hS₀_val] at heq; dsimp only [ν₃, sd_r] at *; linarith)
          simp [bad_r, hr]
        · rw [hmin] at heq; rw [hγS_eq] at hle
          -- `ν₃ / 2 = addVal v C_lin + addVal v S₀ / 2` and `ν₃ / 2 ≤ ν₃ - addVal v S₀ / 2` => `0 ≤ addVal v C_lin`, impossible!
          linarith [hC.2]
      · -- `V_main = 3 / 2 * addVal v S₀`!
        rcases min_cases (ν₃ + γ_S) (ν₃ / 2) with ⟨hmin, hle⟩ | ⟨hmin, hle⟩
        · rw [hmin, hγS_eq] at heq
          apply hr0_notbad
          have hr : addVal v Z₀ = (2 * addVal v a_d - addVal v (h₃.coeff s)) / s2d_r :=
            eq_div_of_mul_eq hs2d_r (by rw [hS₀_val] at heq; dsimp only [ν₃, s2d_r] at *; linarith)
          simp [bad_r, hr]
        · rw [hmin] at heq; rw [hγS_eq] at hle
          -- `ν₃ / 2 = 3 / 2 * addVal v S₀` and `ν₃ / 2 ≤ ν₃ - addVal v S₀ / 2` => `0 ≤ addVal v S₀`, impossible!
          linarith
    let γ_α : ℝ := -μ_hi / 2
    have hγ_α : 0 < γ_α := by dsimp only [γ_α]; linarith
    have hresα : HasValGe v (wp 2 z₁α + (α - g₁.coeff 0)) (addVal v S₀ + γ_α) := by
      have hrew : wp 2 z₁α + (α - g₁.coeff 0) = wp 2 z₁α - c₀_α := by dsimp only [c₀_α]; ring
      rw [hrew]; exact CoupledAS.hasValGe_mono v (by dsimp only [γ_α]; linarith) hz₁α_err
    let γ_b : ℝ := min (min γ_dom γ_α) γ_S
    have hγb_pos : 0 < γ_b := lt_min (lt_min hγ_dom hγ_α) hγS_pos
    let gap_p2 : ℝ := ((2 : ℝ) - 1) * (-ν₃) / ((2 : ℝ) ^ 2)
    have hgap_pos : 0 < gap_p2 := by dsimp only [gap_p2]; linarith
    let η_lin : ℝ := if addVal v C_lin + addVal v S₀ / 2 < 0 then (-(addVal v C_lin + addVal v S₀ / 2)) / 4 else 1
    have hη_lin_pos : 0 < η_lin := by dsimp only [η_lin]; split_ifs with h <;> linarith
    let η : ℝ := min (min (γ_b / 4) (gap_p2 / 2)) (min (min (-(3 / 2 * addVal v S₀) / 4) η_lin) ((-ν₃) / 4))
    have hη_pos : 0 < η := lt_min (lt_min (by linarith) (by linarith)) (lt_min (lt_min (by linarith) hη_lin_pos) (by linarith))
    have hpη_le_γb : (2 : ℝ) * η ≤ γ_b := by
      have h1 : η ≤ γ_b / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
      linarith
    have hη_lt_gap : η < gap_p2 := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith)
    have hη_lt_3 : η < (-(3 / 2 * addVal v S₀)) / 2 :=
      lt_of_le_of_lt (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))) (by linarith)
    have hη_lt_νp : η < (-ν₃) / 2 :=
      lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by linarith)
    obtain ⟨hγ₁_pos, hEf_dom, hC_gb, K₀, htr⟩ :=
      chord_newton_general_transfer v 2 hHensel hHenselRoot hNontriv hd1 hnd hpem hu₀ ha_ne
        hr₀_gt hS₀_neg hγ_dom hdom1 hγ_α hresα hη_pos (m_r := 1) (q := 0)
        (fun _ => f₁' + Polynomial.C c₀') (fun _ => f₃_2) Fin.elim0
    set E_fixed : Polynomial L :=
      ∑ j ∈ g₁.support.filter (fun j => 1 ≤ j ∧ j ≠ d),
        Polynomial.monomial j (S₀⁻¹ * (g₁.coeff j * Z₀ ^ j))
    set C_delta : Polynomial L :=
      Polynomial.C (S₀⁻¹ * (wp 2 z₁α + (α - g₁.coeff 0))) +
      ((1 + Polynomial.C (u₀⁻¹ ^ 2) * Polynomial.X ^ 2) ^ d - 1) -
      Polynomial.C (S₀⁻¹ * a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d
    set γ₁ : ℝ := min (min γ_dom γ_α) (min γ_S ((2 : ℝ) * η))
    have hγ₁_eq : γ₁ = (2 : ℝ) * η := by
      dsimp only [γ₁]
      have h2 : min (min γ_dom γ_α) (min γ_S ((2 : ℝ) * η)) = min γ_b ((2 : ℝ) * η) := by
        dsimp only [γ_b]; exact (min_assoc _ _ _).symm
      rw [h2, min_eq_right hpη_le_γb]
    have hEf1 : ∀ j : ℕ, HasValGe v (E_fixed.coeff j) γ₁ := fun j =>
      CoupledAS.hasValGe_mono v (le_trans (min_le_left _ _) (min_le_left _ _)) (hEf_dom j)
    obtain ⟨K₁, hK₁⟩ := char2_residual_poly_collapsed v hd1 hnd hpem ha_ne hu₀ rfl rfl rfl hS₀_neg
      rfl rfl hγ₁_pos hEf1 hC_gb hη_pos
    let K : ℕ := max (max K₀ K₁) 1
    set W_K := chordNewtonPoly d E_fixed C_delta K
    set Z_K := Polynomial.C Z₀ * W_K
    set A := Polynomial.C (a_d ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d
    set z1_poly := Polynomial.C z₁α + A
    set Q_row := z1_poly * (shiftPoly (f₁' + Polynomial.C c₀') x₀).comp Z_K + (shiftPoly f₃_2 x₀).comp Z_K
    have hcα_ge : HasValGe v (S₀⁻¹ * (wp 2 z₁α + (α - g₁.coeff 0))) γ_α := by
      have hm := CoupledAS.hasValGe_mul v (Or.inr (le_of_eq (CoupledAS.addVal_inv v hS₀_ne).symm)) hresα
      exact CoupledAS.hasValGe_mono v (by linarith) hm
    have hh3_exact := eval_poly_on_chordNewton_coeff1_exact v 2 hd1 hnd hs1 hns (le_max_right (max K₀ K₁) 1)
      ha_ne hu₀ hZ₀_ne hS₀_ne rfl hS₀_pow hS₀_neg haeu_val rfl hγ_dom hγ_α hη_pos hEf_dom hcα_ge
      hγ₁_eq (by rw [hγ₁_eq]; exact hpη_le_γb) hC_gb hb_ne hν₃_neg hγ₃ hdom3 hη_lt_gap (Or.inl hν₃_ne_S₀)
    have hmain_exact := char2_main_poly_coeff1_exact v hd1 hnd ha_ne hu₀ hS₀_neg haeu_val hη_pos hη_lt_3
      hC_ne_S₀ (fun _ hneg => lt_of_le_of_lt (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))) (by dsimp only [η_lin]; rw [ite_eq_left_iff.mpr (fun h => absurd hneg h)]; linarith))
    have hres_col := hK₁ K (le_trans (le_max_right K₀ K₁) (le_max_left _ 1))
    have hQ_notcol : ¬ IsCollapsedAt v 2 Q_row (addVal v u₀ + η) := by
      intro hcol
      have hsplit : Q_row - (z1_poly * (wp 2 z1_poly + Polynomial.C (α + c₀')) + (shiftPoly f₃_2 x₀).comp Z_K) =
          z1_poly * (g₁.comp Z_K - Polynomial.C α - wp 2 z1_poly) := by
        dsimp only [Q_row, g₁]; unfold shiftPoly; simp [Polynomial.add_comp, Polynomial.C_comp]; ring
      have h1_col : IsCollapsedAt v 2 (z1_poly * (wp 2 z1_poly + Polynomial.C (α + c₀')) + (shiftPoly f₃_2 x₀).comp Z_K) (addVal v u₀ + η) := by
        have hrew : z1_poly * (wp 2 z1_poly + Polynomial.C (α + c₀')) + (shiftPoly f₃_2 x₀).comp Z_K =
            Q_row + Polynomial.C (zcast 2 (-1 : ZMod 2) : L) * (z1_poly * (g₁.comp Z_K - Polynomial.C α - wp 2 z1_poly)) := by
          rw [← hsplit, zcast_neg, zcast_one, map_neg, map_one]; ring
        rw [hrew]; exact isCollapsedAt_add v 2 hcol (isCollapsedAt_zcast_smul v 2 (-1) hres_col)
      obtain ⟨U₃, hU₃⟩ := asReduce_sub_mem_wp_poly 2 (shiftPoly f₃_2 x₀)
      have h2_equiv : InWP 2 ((A ^ 3 + Polynomial.C C_lin * A + Polynomial.C (z₁α ^ 3 + (α + c₀' - 1) * z₁α) + h₃.comp Z_K) -
          (z1_poly * (wp 2 z1_poly + Polynomial.C (α + c₀')) + (shiftPoly f₃_2 x₀).comp Z_K)) := by
        have h1 := inWP_neg 2 (char2_poly_z1_cube_wp_equiv A z₁α (α + c₀'))
        have h2 : InWP 2 (h₃.comp Z_K - (shiftPoly f₃_2 x₀).comp Z_K) := by
          refine ⟨-(U₃.comp Z_K), ?_⟩
          rw [wp_neg]
          have hw : wp 2 (U₃.comp Z_K) = (wp 2 U₃).comp Z_K := by
            unfold wp; simp [Polynomial.sub_comp, Polynomial.pow_comp]
          rw [hw, hU₃, Polynomial.sub_comp]; dsimp only [h₃]; ring
        have hsum := inWP_add 2 h1 h2
        convert hsum using 1; ring
      have h2_col := isCollapsedAt_of_asEq_poly v 2 h2_equiv h1_col
      have hc1 := h2_col 1 le_rfl (Nat.Prime.not_dvd_one (by decide : Nat.Prime 2))
      have hC0 : (asReduce 2 (Polynomial.C (z₁α ^ 3 + (α + c₀' - 1) * z₁α))).coeff 1 = 0 := by
        rw [← Polynomial.monomial_zero_left, asReduce_monomial, splitP_zero, frobInv_zero,
          Polynomial.monomial_zero_left, Polynomial.coeff_C, ite_eq_right_iff.mpr (by omega)]
      rw [asReduce_add, asReduce_add, Polynomial.coeff_add, Polynomial.coeff_add, hC0, add_zero] at hc1
      have hdiff_val : addVal v ((asReduce 2 (A ^ 3 + Polynomial.C C_lin * A)).coeff 1) ≠
          addVal v ((asReduce 2 (h₃.comp Z_K)).coeff 1) := by
        rw [hmain_exact.2, hh3_exact.2]
        intro heq; apply hV_sep
        have hmin_sub : min (ν₃ + γ_S - addVal v u₀) (ν₃ / (2 : ℝ) - addVal v u₀) =
            min (ν₃ + γ_S) (ν₃ / 2) - addVal v u₀ := by
          rcases le_total (ν₃ + γ_S) (ν₃ / 2) with h | h
          · rw [min_eq_left h, min_eq_left (by linarith)]
          · rw [min_eq_right h, min_eq_right (by linarith)]
        dsimp only [V_main, ν₃, γ_S, h₃] at hmin_sub ⊢
        push_cast at heq
        rw [hmin_sub] at heq; linarith
      rcases lt_or_gt_of_ne hdiff_val with hlt | hgt
      · have ⟨hne, hval⟩ := addVal_add_eq_left v hmain_exact.1 hh3_exact.1 hlt
        have hge := hc1.resolve_left hne
        rw [hval, hmain_exact.2] at hge; push_cast at hge
        have hV_le : V_main ≤ 3 / 2 * addVal v S₀ := by
          dsimp only [V_main]; split_ifs with h
          · linarith [h.2]
          · exact le_rfl
        linarith
      · have ⟨hne, hval⟩ := addVal_add_eq_left v hh3_exact.1 hmain_exact.1 hgt
        rw [add_comm] at hne hval
        have hge := hc1.resolve_left hne
        rw [hval, hh3_exact.2] at hge
        have hle : min (ν₃ + γ_S - addVal v u₀) (ν₃ / (2 : ℝ) - addVal v u₀) ≤ ν₃ / 2 - addVal v u₀ :=
          min_le_right _ _
        dsimp only [ν₃, γ_S, h₃] at hle hη_lt_νp
        push_cast at hge; linarith
    have hQ_bot := collapsedSubspace_fin1_eq_bot v 2
      (Q := Fin.append (fun _ : Fin 1 => Q_row) (fun j : Fin 0 => (shiftPoly (Fin.elim0 j) x₀).comp Z_K)) hQ_notcol
    obtain ⟨_, htr_sol⟩ := htr K (le_trans (le_max_left K₀ K₁) (le_max_left _ 1))
    obtain ⟨x, z₁, hx₁, _, _, hwp1, hrow2, _⟩ := htr_sol hQ_bot (fun _ => β) Fin.elim0
    exact ⟨x, z₁, hx₁, hwp1, by simpa using hrow2 0⟩

/-- **THEOREM 2A-4 (Characteristic-2 Self-Resonant Surjectivity — $p = 2$, $f_2 \equiv f_1 + (\text{collapsed})$,
ALL Arbitrary $f_3 \in L[X]$, ALL $\alpha \in L$!):**
In characteristic $p = 2$, the odd-prime quadratic $Z_1$-resonance disappears completely ($2 = 0$):
for ANY uncollapsed $f_1$, ANY $f_2$ with $f_2 - f_1$ collapsed at $r$, **LITERALLY ANY** $f_3 \in L[X]$,
and **LITERALLY EVERY** $\alpha, \beta \in L$, the open-ball Heisenberg system surjects onto
**ALL of $L / \wp(L)$**! -/
theorem heisenberg_char2_f2_eq_f1_arbitrary_f3_surjective [PerfectRing L p]
    (hp2 : p = 2)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHenselRoot : HasHenselSimpleRoot v)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {f₁ f₂ : Polynomial L} (f₃ : Polynomial L) {x₀ : L} {r : ℝ}
    (huncol1 : ¬ IsCollapsedAt v p (shiftPoly f₁ x₀) r)
    (hcol_diff : IsCollapsedAt v p (shiftPoly (f₂ - f₁) x₀) r)
    (α β : L) :
    ∃ x z₁ : L, HasValGt v (x - x₀) r ∧ wp p z₁ = f₁.eval x - α ∧
      ASEq p (z₁ * f₂.eval x + f₃.eval x) β := by
  subst hp2
  -- Step 1: Reduce `f₁` to AS-reduced `f₁'`!
  obtain ⟨f₁', f₃_0, _, hred1, hcol1_iff, hcol2_iff, hequiv1⟩ :=
    heisenberg_reduce_f1_equiv v 2 f₁ f₂ f₃ x₀ α r
  rw [hequiv1 β]
  have huncol1' : ¬ IsCollapsedAt v 2 (shiftPoly f₁' x₀) r := fun h => huncol1 (hcol1_iff.mp h)
  obtain ⟨d, hedge1⟩ := exists_hasMinEdgeNonP_of_reduced_uncollapsed v 2 hred1 huncol1'
  have hcol_diff' : IsCollapsedAt v 2 (shiftPoly (f₂ - f₁') x₀) r := by
    have h1 := (hcol2_iff 1).mpr (by simpa using hcol_diff)
    simpa using h1
  -- Step 2: Peel `f₂_diff := f₂ - f₁'` to constant `c₀ := (f₂ - f₁').eval x₀` on `B°(x₀, r₁)`!
  set f₂_diff := f₂ - f₁'
  set c₀ := f₂_diff.eval x₀
  obtain ⟨ε₁, hε₁_pos, hε₁_spec⟩ := exists_strict_dom_eps_of_minEdge v 2 hedge1
  set r₁ : ℝ := r + ε₁ / 2
  have hr₁_gt : r < r₁ := by dsimp only [r₁]; linarith
  have hedge1' : HasMinEdgeNonP v 2 (shiftPoly f₁' x₀) r₁ d := by
    obtain ⟨hμ_neg, γ_dom, hγ_dom, hdom⟩ := hε₁_spec r₁ hr₁_gt (by dsimp only [r₁]; linarith)
    refine ⟨hedge1.1, hedge1.2.1, hedge1.2.2.1, hμ_neg, fun j hj1 => ?_, fun j hj1 hlt => ?_⟩
    · by_cases hjd : j = d
      · subst hjd; exact Or.inr (by ring_nf; exact le_rfl)
      · exact CoupledAS.hasValGe_mono v (by linarith) (hdom j hj1 hjd)
    · exact hasValGe_imp_hasValGt v (by linarith) (hdom j hj1 (by omega))
  let g₂ : Polynomial L := shiftPoly f₂_diff x₀
  obtain ⟨P, hP⟩ := asReduce_sub_mem_wp_poly 2 g₂
  let γ : Polynomial L := shiftPoly P (-x₀)
  let ε₂ : Polynomial L := (f₂_diff - wp 2 γ) - Polynomial.C c₀
  have hγ_sh : shiftPoly γ x₀ = P := by dsimp only [γ]; simpa using shiftPoly_comp_neg P (-x₀)
  have hε₂_sh : shiftPoly ε₂ x₀ = asReduce 2 g₂ - Polynomial.C (g₂.coeff 0) := by
    have h1 : shiftPoly (f₂_diff - wp 2 γ) x₀ = g₂ - wp 2 P := by
      dsimp only [g₂]; rw [← hγ_sh]; unfold shiftPoly wp
      simp [Polynomial.sub_comp, Polynomial.pow_comp]
    have h2 : shiftPoly ε₂ x₀ = shiftPoly (f₂_diff - wp 2 γ) x₀ - Polynomial.C c₀ := by
      dsimp only [ε₂]; unfold shiftPoly; simp [Polynomial.sub_comp]
    have h0 : g₂.coeff 0 = c₀ := by
      rw [Polynomial.coeff_zero_eq_eval_zero, shiftPoly_eval, add_zero]
    rw [h2, h1, hP, h0]; ring
  have hε₂_pos : ∀ x : L, HasValGt v (x - x₀) r₁ → HasValGe v (ε₂.eval x) (r₁ - r) := by
    intro x hx
    have hev : ε₂.eval x = (shiftPoly ε₂ x₀).eval (x - x₀) := by
      rw [shiftPoly_eval]; simp [add_sub_cancel]
    rw [hev, Polynomial.eval_eq_sum]; apply hasValGe_sum; intro n _
    have hgb : HasValGe v ((shiftPoly ε₂ x₀).coeff n) ((r₁ - r) - (n : ℝ) * r₁) := by
      rw [hε₂_sh]
      by_cases hn0 : n = 0
      · subst hn0; rw [Polynomial.coeff_sub, asReduce_coeff_zero, Polynomial.coeff_C_zero, sub_self]
        exact hasValGe_zero v _
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        rw [Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right_iff.mpr (fun h0 => absurd h0 hn0), sub_zero]
        by_cases hd : 2 ∣ n
        · rw [asReduce_coeff_dvd 2 g₂ hn0 hd]; exact hasValGe_zero v _
        · have hge := hcol_diff' n hn1 hd
          have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          exact CoupledAS.hasValGe_mono v (by nlinarith) hge
    have hm := CoupledAS.hasValGe_mul v hgb (CoupledAS.hasValGe_pow v (hasValGt_imp_hasValGe v hx) n)
    exact CoupledAS.hasValGe_mono v (by ring_nf; exact le_rfl) hm
  obtain ⟨C₁, hC₁⟩ := exists_poly_val_lower_bound v (shiftPoly (f₁' - Polynomial.C α) x₀) r₁
  let B : ℝ := max 0 (-C₁)
  have hB0 : 0 ≤ B := le_max_left _ _
  have hB_le : -B ≤ C₁ := by have := le_max_right (0 : ℝ) (-C₁); dsimp only [B]; linarith
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (B / (r₁ - r))
  have hN : B < (2 : ℝ) ^ N * (r₁ - r) := by
    have h1 : B < (N : ℝ) * (r₁ - r) := (div_lt_iff₀ (sub_pos.mpr hr₁_gt)).mp hN_gt
    have h2 : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
    nlinarith
  let f₃_1 : Polynomial L :=
    (f₃_0 - γ ^ 2 * (f₁' - Polynomial.C α)) +
      (f₁' - Polynomial.C α) * ∑ j ∈ Finset.range N, ε₂ ^ (2 ^ (j + 1))
  -- Step 3: Constant Leibniz shift `γ₀` killing `(asReduce 2 (shiftPoly f₃_1 x₀)).coeff d`!
  set g₁ := shiftPoly f₁' x₀
  set a_d := g₁.coeff d
  have ha_ne : a_d ≠ 0 := hedge1'.2.2.1
  have hd1 : 1 ≤ d := hedge1'.1
  set h₃_raw := asReduce 2 (shiftPoly f₃_1 x₀)
  let lam_d : L := h₃_raw.coeff d * a_d⁻¹
  let γ₀ : L := frobInv 2 1 lam_d
  have hγ₀_p : γ₀ ^ 2 = lam_d := by simpa [pow_one] using frobInv_pow_p_iter 2 1 lam_d
  let c₀' : L := c₀ - wp 2 γ₀
  let f₃_2 : Polynomial L := f₃_1 - Polynomial.C (γ₀ ^ 2) * (f₁' - Polynomial.C α)
  have hh3_cd : (asReduce 2 (shiftPoly f₃_2 x₀)).coeff d = 0 := by
    have hsh : shiftPoly f₃_2 x₀ =
        shiftPoly f₃_1 x₀ - Polynomial.C lam_d * (g₁ - Polynomial.C α) := by
      dsimp only [f₃_2, g₁]; rw [hγ₀_p]; unfold shiftPoly
      simp [Polynomial.sub_comp, Polynomial.mul_comp]
    have hmul_red : asReduce 2 (Polynomial.C lam_d * (g₁ - Polynomial.C α)) =
        Polynomial.C lam_d * (g₁ - Polynomial.C α) := by
      have h1 : asReduce 2 (Polynomial.C lam_d * g₁) = Polynomial.C lam_d * g₁ := by
        have hsum : Polynomial.C lam_d * g₁ =
            ∑ n ∈ g₁.support, Polynomial.monomial n (lam_d * g₁.coeff n) := by
          conv_lhs => rw [g₁.as_sum_support]; rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro n _
          rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
            ← mul_assoc, ← Polynomial.C_mul]
        rw [hsum, asReduce_sum]
        apply Finset.sum_congr rfl; intro n hn
        by_cases hn0 : n = 0
        · subst hn0; rw [asReduce_monomial, splitP_zero, frobInv_zero]
        · have hnd_n : ¬ 2 ∣ n := by
            intro hdvd
            have hz : g₁.coeff n = 0 := by rw [← hred1]; exact asReduce_coeff_dvd 2 g₁ hn0 hdvd
            exact (Polynomial.mem_support_iff.mp hn) hz
          rw [asReduce_monomial, splitP_of_not_dvd 2 hnd_n, frobInv_zero]
      have h2 : asReduce 2 (Polynomial.C lam_d * Polynomial.C α) = Polynomial.C lam_d * Polynomial.C α := by
        rw [← Polynomial.C_mul, ← Polynomial.monomial_zero_left, asReduce_monomial, splitP_zero, frobInv_zero]
      rw [mul_sub, asReduce_sub, h1, h2, ← mul_sub]
    rw [hsh, asReduce_sub, hmul_red, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right_iff.mpr (by omega), sub_zero]
    dsimp only [h₃_raw, lam_d, a_d]
    rw [mul_assoc, inv_mul_cancel₀ ha_ne, mul_one, sub_self]
  -- Step 4: Invoke `heisenberg_char2_reduced_surjective` and lift back!
  obtain ⟨x, z₁, hx₁, hwp1, hrow2⟩ :=
    heisenberg_char2_reduced_surjective v hHensel hHenselRoot hNontriv hedge1' hh3_cd α β
  have hrow1 : ASEq 2 (z₁ * (f₁'.eval x + c₀) + f₃_1.eval x) β := by
    have hback := (heisenberg_leibniz_equiv_pointwise 2 (fun _ : Fin 1 => f₁' + Polynomial.C c₀)
      (fun _ : Fin 1 => f₃_1) (fun _ : Fin 1 => Polynomial.C γ₀) α (fun _ : Fin 1 => β) x z₁ hwp1).mpr
    have hrow2' : ASEq 2 (z₁ * ((f₁' + Polynomial.C c₀) - wp 2 (Polynomial.C γ₀)).eval x +
        (f₃_1 - (Polynomial.C γ₀) ^ 2 * (f₁' - Polynomial.C α)).eval x) β := by
      have h1 : ((f₁' + Polynomial.C c₀) - wp 2 (Polynomial.C γ₀)).eval x = f₁'.eval x + c₀' := by
        simp [wp, c₀']; ring
      have h2 : (f₃_1 - (Polynomial.C γ₀) ^ 2 * (f₁' - Polynomial.C α)).eval x = f₃_2.eval x := by
        simp [f₃_2]
      rw [h1, h2]; exact hrow2
    simpa using hback (fun _ => hrow2') 0
  have hx : HasValGt v (x - x₀) r := hasValGt_mono v hr₁_gt.le hx₁
  have hA_ge : HasValGe v (f₁'.eval x - α) (-B) := by
    have hev := hC₁ (x - x₀) (hasValGt_imp_hasValGe v hx₁)
    have hrew : (shiftPoly (f₁' - Polynomial.C α) x₀).eval (x - x₀) = f₁'.eval x - α := by
      rw [shiftPoly_eval]; simp [add_sub_cancel]
    rw [hrew] at hev; exact CoupledAS.hasValGe_mono v hB_le hev
  have hz₁_ge : HasValGe v z₁ (-B) := hasValGe_of_wp_hasValGe_neg v 2 hB0 (by rwa [hwp1])
  have helim := heisenberg_pos_val_f2_eliminates_z1 v 2 hHensel hwp1 hz₁_ge
    (hε₂_pos x hx₁) hN (c := z₁ * (f₁'.eval x + c₀) + (f₃_0 - γ ^ 2 * (f₁' - Polynomial.C α)).eval x)
  have hrow_peeled : ASEq 2 (z₁ * (f₂ - wp 2 γ).eval x + (f₃_0 - γ ^ 2 * (f₁' - Polynomial.C α)).eval x) β := by
    have h1 : z₁ * (f₂ - wp 2 γ).eval x + (f₃_0 - γ ^ 2 * (f₁' - Polynomial.C α)).eval x =
        z₁ * ε₂.eval x + (z₁ * (f₁'.eval x + c₀) + (f₃_0 - γ ^ 2 * (f₁' - Polynomial.C α)).eval x) := by
      dsimp only [ε₂, f₂_diff]; simp only [Polynomial.eval_sub, Polynomial.eval_C]; ring
    have h2 : (z₁ * (f₁'.eval x + c₀) + (f₃_0 - γ ^ 2 * (f₁' - Polynomial.C α)).eval x) +
        (f₁'.eval x - α) * ∑ j ∈ Finset.range N, (ε₂.eval x) ^ (2 ^ (j + 1)) =
        z₁ * (f₁'.eval x + c₀) + f₃_1.eval x := by
      dsimp only [f₃_1]
      rw [Polynomial.eval_add, Polynomial.eval_mul]
      have hfa : (f₁' - Polynomial.C α).eval x = f₁'.eval x - α := by simp
      have hsum : (∑ j ∈ Finset.range N, ε₂ ^ (2 ^ (j + 1))).eval x =
          ∑ j ∈ Finset.range N, (ε₂.eval x) ^ (2 ^ (j + 1)) := by
        change (Polynomial.evalRingHom x) _ = _; rw [map_sum]; simp
      rw [hfa, hsum]; ring
    rw [h1]
    exact asEq_trans 2 helim (by rw [h2]; exact hrow1)
  have hback := (heisenberg_leibniz_equiv_pointwise 2 (fun _ : Fin 1 => f₂) (fun _ : Fin 1 => f₃_0)
    (fun _ : Fin 1 => γ) α (fun _ : Fin 1 => β) x z₁ hwp1).mpr (fun _ => hrow_peeled)
  exact ⟨x, z₁, hx, hwp1, hback 0⟩

/-- **THEOREM 2A-5 (Complete Zero-Gap Target-2A Dichotomy — ALL Primes $p \ge 2$, ALL Uncollapsed $f_1$,
ALL $(f_2, f_3) \in L[X]^2$, ALL $\alpha \in L$!):**
Over ANY perfect rank-1 char-$p$ valued field $(L, v)$ with $\mathfrak{m}_L \subseteq \wp(L)$,
`HasHenselSimpleRoot v`, and nontrivial valuation: for ANY uncollapsed $f_1 \in L[X]$ on $B^\circ(x_0, r)$,
ANY polynomials $f_2, f_3 \in L[X]$, and ANY $\alpha \in L$, the Row-2 Artin–Schreier image
$$S(f_1, f_2, f_3, \alpha) := \big\{\beta \in L \;\big|\; \exists x \in B^\circ(x_0, r), \exists z_1 \in L,\;
  \wp(z_1) = f_1(x) - \alpha \;\wedge\; z_1 f_2(x) + f_3(x) \equiv_{\wp} \beta\big\}$$
satisfies the **exact zero-gap dichotomy**:
- **EITHER** $S$ is an **exact singleton** modulo $\wp(L)$ (`∃ β₀, ∀ β, β ∈ S ↔ ASEq p β β₀`) —
  occurring ONLY when $f_2 \in \mathbb{F}_p f_1 + \mathrm{Coll}(r)$ (with $c = 0$ if $p = 2$, or
  quadratic $Z_1$-shift $z_2' = z_2 - \frac{c}{2} z_1^2$ if $p \ge 3$), the shifted constant satisfies
  $f_{2,\text{new}}(x_0) \in \wp(L)$, AND the Leibniz-eliminated Row 2 lies in $\mathbb{F}_p f_1 + \mathrm{Coll}(r)$,
- **OR** $S = L$ (**full surjectivity** onto ALL of $L / \wp(L)$)! -/
theorem heisenberg_general_complete_dichotomy [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHenselRoot : HasHenselSimpleRoot v)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (f₁ f₂ f₃ : Polynomial L) (x₀ : L) (r : ℝ)
    (huncol1 : ¬ IsCollapsedAt v p (shiftPoly f₁ x₀) r)
    (α : L) :
    (∃ β₀ : L, ∀ β : L,
      (∃ x z₁ : L, HasValGt v (x - x₀) r ∧ wp p z₁ = f₁.eval x - α ∧
        ASEq p (z₁ * f₂.eval x + f₃.eval x) β) ↔ ASEq p β β₀) ∨
    (∀ β : L, ∃ x z₁ : L, HasValGt v (x - x₀) r ∧ wp p z₁ = f₁.eval x - α ∧
      ASEq p (z₁ * f₂.eval x + f₃.eval x) β) := by
  classical
  -- Helper: handle any collapsed `f₂_cur` directly!
  have hcollapsed_branch : ∀ (f₂_c f₃_c : Polynomial L),
      IsCollapsedAt v p (shiftPoly f₂_c x₀) r →
      (∃ β₀ : L, ∀ β : L,
        (∃ x z₁ : L, HasValGt v (x - x₀) r ∧ wp p z₁ = f₁.eval x - α ∧
          ASEq p (z₁ * f₂_c.eval x + f₃_c.eval x) β) ↔ ASEq p β β₀) ∨
      (∀ β : L, ∃ x z₁ : L, HasValGt v (x - x₀) r ∧ wp p z₁ = f₁.eval x - α ∧
        ASEq p (z₁ * f₂_c.eval x + f₃_c.eval x) β) := by
    intro f₂_c f₃_c hcol2
    by_cases h0wp : InWP p (f₂_c.eval x₀)
    · -- `f₂_c(x₀) ∈ wp(L)` -> Theorem 2A-1 gives exact affine `W_1` subspace on `(f₁, G 1)`!
      obtain ⟨_, r_opt, _, G, _, huncol_opt, hG0, _, haff⟩ := heisenberg_collapsed_f2_coupled_exact_affine v p hHensel hNontriv
        f₁ (fun _ : Fin 1 => f₂_c) (fun _ : Fin 1 => f₃_c) x₀ r (fun _ => hcol2) (fun _ => h0wp) α
      have huncol1_opt : ¬ IsCollapsedAt v p (shiftPoly f₁ x₀) r_opt := huncol_opt huncol1
      set V := collapsedSubspace v p (fun k => shiftPoly (G k) x₀) r_opt
      by_cases hV : V = ⊥
      · right; intro β
        have h1 := (haff (fun _ => β)).mpr (fun c hc => by
          rw [hV, Submodule.mem_bot] at hc; subst hc; simpa using asEq_refl p (0 : L))
        obtain ⟨x, z₁, hx, hwp1, hrow2⟩ := h1
        exact ⟨x, z₁, hx, hwp1, hrow2 0⟩
      · -- `V ≠ ⊥`: pick `cv ∈ V` with `cv ≠ 0`; since `G 0 = f₁` is uncollapsed at `r_opt`, `cv 1 ≠ 0`!
        have hex : ∃ cv : Fin 2 → ZMod p, cv ∈ V ∧ cv ≠ 0 := by
          by_contra hnone; push Not at hnone
          exact hV ((Submodule.eq_bot_iff V).mpr hnone)
        obtain ⟨cv, hcv_mem, hcv_ne⟩ := hex
        have hcv1_ne : cv 1 ≠ 0 := by
          intro h1
          have hcv0_ne : cv 0 ≠ 0 := by
            intro h0; apply hcv_ne; funext i; fin_cases i <;> assumption
          have hmem' := V.smul_mem (cv 0)⁻¹ hcv_mem
          have hlin : linComb p (fun k => shiftPoly (G k) x₀) ((cv 0)⁻¹ • cv) = shiftPoly f₁ x₀ := by
            unfold linComb; rw [Fin.sum_univ_two]
            simp only [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hcv0_ne, h1, mul_zero,
              map_one, map_zero, one_mul, zero_mul, add_zero, hG0]
          change IsCollapsedAt v p _ r_opt at hmem'
          rw [hlin] at hmem'; exact huncol1_opt hmem'
        let w : Fin 2 → ZMod p := (cv 1)⁻¹ • cv
        have hw_mem : w ∈ V := V.smul_mem (cv 1)⁻¹ hcv_mem
        have hw1 : w 1 = 1 := by simp [w, inv_mul_cancel₀ hcv1_ne]
        let β₀ : L := zcast p (w 0) * (f₁.eval x₀ - α) + (G 1).eval x₀
        left; refine ⟨β₀, fun β => ?_⟩
        have hiff := haff (fun _ => β)
        constructor
        · rintro ⟨x, z₁, hx, hwp1, hrow2⟩
          have hw_eq := hiff.mp ⟨x, z₁, hx, hwp1, fun _ => hrow2⟩ w hw_mem
          rw [Fin.sum_univ_two, Fin.sum_univ_two] at hw_eq
          simp only [hG0, hw1, zcast_one, one_mul, Fin.cons_zero, Fin.cons_one] at hw_eq
          have hsub : β - β₀ = (zcast p (w 0) * α + β) - (zcast p (w 0) * f₁.eval x₀ + (G 1).eval x₀) := by
            dsimp only [β₀]; ring
          rw [ASEq, hsub]; exact asEq_symm p hw_eq
        · intro hβ_eq
          have hsol := hiff.mpr fun u hu => by
            -- Every `u ∈ V` satisfies `u = (u 1) • w`!
            have hu_eq : u = u 1 • w := by
              have hdiff_mem : u - u 1 • w ∈ V := V.sub_mem hu (V.smul_mem (u 1) hw_mem)
              have hd1 : (u - u 1 • w) 1 = 0 := by simp [hw1]
              have hd0 : (u - u 1 • w) 0 = 0 := by
                by_contra h0
                have hmem' := V.smul_mem ((u - u 1 • w) 0)⁻¹ hdiff_mem
                have hlin : linComb p (fun k => shiftPoly (G k) x₀) (((u - u 1 • w) 0)⁻¹ • (u - u 1 • w)) =
                    shiftPoly f₁ x₀ := by
                  unfold linComb; rw [Fin.sum_univ_two]
                  simp only [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ h0, hd1, mul_zero,
                    map_one, map_zero, one_mul, zero_mul, add_zero, hG0]
                change IsCollapsedAt v p _ r_opt at hmem'
                rw [hlin] at hmem'; exact huncol1_opt hmem'
              funext i; fin_cases i
              · exact sub_eq_zero.mp hd0
              · exact sub_eq_zero.mp hd1
            rw [hu_eq, Fin.sum_univ_two, Fin.sum_univ_two]
            simp only [Pi.smul_apply, smul_eq_mul, hw1, mul_one, hG0, Fin.cons_zero, Fin.cons_one,
              zcast_mul]
            have hrew1 : zcast p (u 1) * zcast p (w 0) * f₁.eval x₀ + zcast p (u 1) * (G 1).eval x₀ =
                zcast p (u 1) * (zcast p (w 0) * f₁.eval x₀ + (G 1).eval x₀) := by ring
            have hrew2 : zcast p (u 1) * zcast p (w 0) * α + zcast p (u 1) * β =
                zcast p (u 1) * (zcast p (w 0) * α + β) := by ring
            rw [hrew1, hrew2]
            apply asEq_zcast_mul p (u 1)
            have hdiff : (zcast p (w 0) * f₁.eval x₀ + (G 1).eval x₀) - (zcast p (w 0) * α + β) = -(β - β₀) := by
              dsimp only [β₀]; ring
            rw [ASEq, hdiff]; exact inWP_neg p hβ_eq
          obtain ⟨x, z₁, hx, hwp1, hrow2⟩ := hsol
          exact ⟨x, z₁, hx, hwp1, hrow2 0⟩
    · -- `f₂_c(x₀) ∉ wp(L)` -> Theorem 2A-3 gives full surjectivity!
      right; intro β
      exact heisenberg_const_f2_not_inWP_arbitrary_f3_surjective v p hHensel hHenselRoot hNontriv
        f₃_c huncol1 hcol2 h0wp α β
  -- Now split on whether `f₂ ∈ 𝔽_p f₁ + Coll(r)`!
  by_cases hres : ∃ c : ZMod p, IsCollapsedAt v p (shiftPoly (f₂ - Polynomial.C (zcast p c) * f₁) x₀) r
  · obtain ⟨c, hc_col⟩ := hres
    by_cases hc0 : c = 0
    · subst hc0
      have hcol2 : IsCollapsedAt v p (shiftPoly f₂ x₀) r := by simpa using hc_col
      exact hcollapsed_branch f₂ f₃ hcol2
    · by_cases hp2 : p = 2
      · -- `p = 2` and `c ≠ 0` => `c = 1` -> Theorem 2A-4 gives full surjectivity!
        right; intro β
        have hc1 : c = 1 := by
          subst hp2; fin_cases c
          · exact absurd rfl hc0
          · rfl
        have hcol_diff : IsCollapsedAt v p (shiftPoly (f₂ - f₁) x₀) r := by
          rw [hc1, zcast_one, map_one, one_mul] at hc_col; exact hc_col
        exact heisenberg_char2_f2_eq_f1_arbitrary_f3_surjective v p hp2 hHensel hHenselRoot hNontriv
          f₃ huncol1 hcol_diff α β
      · -- Odd prime `p ≥ 3`: apply quadratic `Z₁`-shift `k := c * 2⁻¹`!
        have h2_ne : (2 : ZMod p) ≠ 0 := by
          intro h0
          have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
          have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
          have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
          omega
        let k : ZMod p := c * (2 : ZMod p)⁻¹
        have h2k : (2 : ZMod p) * k = c := by
          dsimp only [k]; rw [mul_comm, mul_assoc, inv_mul_cancel₀ h2_ne, mul_one]
        let f₂_new : Polynomial L := f₂ - Polynomial.C (zcast p (2 * k)) * (f₁ - Polynomial.C α)
        let f₃_new : Polynomial L := f₃ - Polynomial.C (zcast p k) * (f₁ - Polynomial.C α) ^ 2
        have hcol_new : IsCollapsedAt v p (shiftPoly f₂_new x₀) r := by
          have hrew : shiftPoly f₂_new x₀ =
              shiftPoly (f₂ - Polynomial.C (zcast p c) * f₁) x₀ + Polynomial.C (zcast p c * α) := by
            dsimp only [f₂_new]; rw [h2k]; unfold shiftPoly
            simp [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp]; ring
          rw [hrew]; intro j hj1 hnd
          have hC0 : (asReduce p (Polynomial.C (zcast p c * α))).coeff j = 0 := by
            rw [← Polynomial.monomial_zero_left, asReduce_monomial, splitP_zero, frobInv_zero,
              Polynomial.monomial_zero_left, Polynomial.coeff_C, ite_eq_right_iff.mpr (by omega)]
          rw [asReduce_add, Polynomial.coeff_add, hC0, add_zero]
          exact hc_col j hj1 hnd
        have heq_quad : ∀ β : L,
            (∃ x z₁ : L, HasValGt v (x - x₀) r ∧ wp p z₁ = f₁.eval x - α ∧
              ASEq p (z₁ * f₂.eval x + f₃.eval x) β) ↔
            (∃ x z₁ : L, HasValGt v (x - x₀) r ∧ wp p z₁ = f₁.eval x - α ∧
              ASEq p (z₁ * f₂_new.eval x + f₃_new.eval x) β) := fun β =>
          heisenberg_quadratic_z1_equiv p v f₁ f₂ f₃ k x₀ r α β
        rcases hcollapsed_branch f₂_new f₃_new hcol_new with ⟨β₀, hsing⟩ | hfull
        · left; exact ⟨β₀, fun β => (heq_quad β).trans (hsing β)⟩
        · right; exact fun β => (heq_quad β).mpr (hfull β)
  · -- `∀ c : ZMod p, ¬ IsCollapsedAt (f₂ - c f₁) r` -> Theorem 2A-2 gives full surjectivity!
    push Not at hres
    right; intro β
    exact heisenberg_uncollapsed_f2_not_fp_f1_arbitrary_f3_surjective v p hHensel hHenselRoot hNontriv
      f₃ huncol1 hres α β

end Target2AUncollapsedAndDichotomy

/-!
## Target 2B — Two Simultaneous Uncollapsed Nonlinear Artin–Schreier Curves

Over any perfect rank-1 characteristic-$p$ valued field $(L, v)$ with $\mathfrak{m}_L \subseteq \wp(L)$,
`HasHenselSimpleRoot v`, and nontrivial valuation, we prove joint surjectivity onto $(L / \wp(L))^2$
for two simultaneous uncollapsed nonlinear Artin–Schreier curves on an open ball $B^\circ(x_0, r)$:
$$\wp(z_1) = f_1(x) - \alpha_1, \quad \wp(z_2) = g_1(x) - \alpha_2, \quad
  z_1 h_1(x) \equiv_{\wp} \beta_1, \quad z_2 h_2(x) \equiv_{\wp} \beta_2$$
via Bézout + iterated Chord-Newton (Freeze-and-Solve):
1. **Constant Multipliers & All Distinct Degrees:** Theorems `two_simultaneous_nonlinear_curves_const_h_surjective`
   and `two_simultaneous_distinct_deg_curves_surjective` (ALL distinct degrees $d_1 \neq d_2$, $p \nmid d_1, d_2$,
   arbitrary non-power leading coefficients, ALL arbitrarily deep $\alpha_1, \alpha_2, \beta_1, \beta_2 \in L$).
2. **General Nonconstant Multipliers $(h_1, h_2)$:** Theorem `two_simultaneous_nonlinear_curves_general_h_surjective`,
   combining Step-1 exact-shell Chord-Newton with Step-2 Target-2A complete dichotomy (`heisenberg_general_complete_dichotomy`).
-/

section Target2BSimultaneousCurves

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p]

/-- Helper: two polynomials whose `asReduce`-linear coefficients are nonzero, strictly below `-ρ`,
and have strictly distinct valuations span a trivial `collapsedSubspace = ⊥` at `ρ`. -/
lemma collapsedSubspace_fin2_eq_bot [PerfectRing L p] {Q : Fin 2 → Polynomial L} {ρ : ℝ}
    (h0_ne : (asReduce p (Q 0)).coeff 1 ≠ 0)
    (h1_ne : (asReduce p (Q 1)).coeff 1 ≠ 0)
    (h0_lt : addVal v ((asReduce p (Q 0)).coeff 1) < -ρ)
    (h1_lt : addVal v ((asReduce p (Q 1)).coeff 1) < -ρ)
    (hdiff : addVal v ((asReduce p (Q 0)).coeff 1) ≠ addVal v ((asReduce p (Q 1)).coeff 1)) :
    collapsedSubspace v p Q ρ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro cv hcv
  have hc1 := hcv 1 le_rfl (Nat.Prime.not_dvd_one (Fact.out : p.Prime))
  have hlin : (asReduce p (linComb p Q cv)).coeff 1 =
      (zcast p (cv 0) : L) * (asReduce p (Q 0)).coeff 1 +
      (zcast p (cv 1) : L) * (asReduce p (Q 1)).coeff 1 := by
    unfold linComb; rw [Fin.sum_univ_two, asReduce_add, asReduce_zcast_smul, asReduce_zcast_smul,
      Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  rw [hlin] at hc1
  have hz_ne (c : ZMod p) (hc : c ≠ 0) : (zcast p c : L) ≠ 0 := by
    have h1 : (zcast p c : L) = ((c.val : ℕ) : L) := by
      rw [← zcast_natCast, ZMod.natCast_zmod_val]
    have hnd : ¬ p ∣ c.val := by
      intro hdvd; apply hc
      rw [← ZMod.natCast_zmod_val c]; exact (ZMod.natCast_eq_zero_iff c.val p).mpr hdvd
    rw [h1]; exact fun hz => hnd ((CharP.cast_eq_zero_iff L p c.val).mp hz)
  have hz_val (c : ZMod p) (hc : c ≠ 0) : addVal v (zcast p c : L) = 0 := by
    have h1 : (zcast p c : L) = ((c.val : ℕ) : L) := by
      rw [← zcast_natCast, ZMod.natCast_zmod_val]
    have hnd : ¬ p ∣ c.val := by
      intro hdvd; apply hc
      rw [← ZMod.natCast_zmod_val c]; exact (ZMod.natCast_eq_zero_iff c.val p).mpr hdvd
    rw [h1]; exact addVal_natCast_of_not_dvd v p hnd
  by_cases h0 : cv 0 = 0
  · by_cases h1 : cv 1 = 0
    · funext i; fin_cases i <;> assumption
    · exfalso
      rw [h0, zcast_zero, zero_mul, zero_add] at hc1
      have hne := mul_ne_zero (hz_ne (cv 1) h1) h1_ne
      have hge := hc1.resolve_left hne
      rw [addVal_mul v (hz_ne (cv 1) h1) h1_ne, hz_val (cv 1) h1, zero_add] at hge
      push_cast at hge; linarith
  · by_cases h1 : cv 1 = 0
    · exfalso
      rw [h1, zcast_zero, zero_mul, add_zero] at hc1
      have hne := mul_ne_zero (hz_ne (cv 0) h0) h0_ne
      have hge := hc1.resolve_left hne
      rw [addVal_mul v (hz_ne (cv 0) h0) h0_ne, hz_val (cv 0) h0, zero_add] at hge
      push_cast at hge; linarith
    · exfalso
      have hne0 := mul_ne_zero (hz_ne (cv 0) h0) h0_ne
      have hne1 := mul_ne_zero (hz_ne (cv 1) h1) h1_ne
      have hv0 : addVal v ((zcast p (cv 0) : L) * (asReduce p (Q 0)).coeff 1) =
          addVal v ((asReduce p (Q 0)).coeff 1) := by
        rw [addVal_mul v (hz_ne (cv 0) h0) h0_ne, hz_val (cv 0) h0, zero_add]
      have hv1 : addVal v ((zcast p (cv 1) : L) * (asReduce p (Q 1)).coeff 1) =
          addVal v ((asReduce p (Q 1)).coeff 1) := by
        rw [addVal_mul v (hz_ne (cv 1) h1) h1_ne, hz_val (cv 1) h1, zero_add]
      rcases lt_or_gt_of_ne hdiff with hlt | hgt
      · have ⟨hne, hval⟩ := addVal_add_eq_left v hne0 hne1 (by rwa [hv0, hv1])
        have hge := hc1.resolve_left hne
        rw [hval, hv0] at hge; push_cast at hge; linarith
      · have ⟨hne, hval⟩ := addVal_add_eq_left v hne1 hne0 (by rwa [hv0, hv1])
        rw [add_comm] at hne hval
        have hge := hc1.resolve_left hne
        rw [hval, hv1] at hge; push_cast at hge; linarith

/-- Helper: binomial coefficient of `(C Z + X)^j` at index `k`. -/
lemma coeff_C_add_X_pow (Z : L) (j k : ℕ) :
    ((Polynomial.C Z + Polynomial.X) ^ j).coeff k =
      if k ≤ j then (Nat.choose j k : L) * Z ^ (j - k) else 0 := by
  rw [add_comm, add_pow, coeff_finset_sum]
  by_cases hkj : k ≤ j
  · rw [ite_eq_left_iff.mpr (fun h => absurd hkj h)]
    rw [Finset.sum_eq_single k]
    · rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← Polynomial.C_mul,
        Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h => absurd le_rfl h), Nat.sub_self,
        Polynomial.coeff_C_zero, mul_comm]
    · intro i _ hik
      rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← Polynomial.C_mul,
        Polynomial.coeff_X_pow_mul']
      split_ifs with hle
      · rw [Polynomial.coeff_C, ite_eq_right_iff.mpr (by omega)]
      · rfl
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hkj)]
    apply Finset.sum_eq_zero; intro i hi
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_X_pow_mul']
    split_ifs with hle
    · rw [Polynomial.coeff_C, ite_eq_right_iff.mpr (by omega)]
    · rfl

/-- **Key Shift-Freeze-Linearize Lemma (Target 2B):**
At an exact-shell basepoint `x_s` with `addVal v (x_s - x₀) = r₀ > r`:
1. On `B°(x_s, ρ_s)` where `ρ_s := r₀ - μ₁_r0 + extra` (`extra ≥ 0`, `μ₁_r0 < 0`), every `x`
   lies in `B°(x₀, r)` and satisfies `HasValGt v (f₁.eval x - f₁.eval x_s) extra`;
2. `shiftPoly (g₁ - C (g₁.eval x_s)) x_s` has a strictly dominant **linear** edge (`d = 1`, `HasMinEdgeNonP`)
   at radius `ρ_s` whenever `μ₂_r0 - μ₁_r0 + extra < 0`, with exact linear coefficient valuation `μ₂_r0 - r₀`! -/
lemma shift_freeze_and_linearize_curve2
    {f₁ g₁ : Polynomial L} {x₀ x_s : L} {r r₀ μ₁_r0 μ₂_r0 γ₂ extra : ℝ} {d₂ : ℕ}
    (hr₀ : r < r₀) (hx_ne : x_s - x₀ ≠ 0) (hx_val : addVal v (x_s - x₀) = r₀)
    (hμ₁_neg : μ₁_r0 < 0) (hextra : 0 ≤ extra)
    (hf₁_dom : ∀ j : ℕ, 1 ≤ j → HasValGe v ((shiftPoly f₁ x₀).coeff j) (μ₁_r0 - (j : ℝ) * r₀))
    (hd₂ : 1 ≤ d₂) (hnd₂ : ¬ p ∣ d₂)
    (hb_ne : (shiftPoly g₁ x₀).coeff d₂ ≠ 0)
    (hμ₂_eq : μ₂_r0 = addVal v ((shiftPoly g₁ x₀).coeff d₂) + (d₂ : ℝ) * r₀)
    (hγ₂ : 0 < γ₂)
    (hg₁_dom : ∀ j : ℕ, 1 ≤ j → j ≠ d₂ →
      HasValGe v ((shiftPoly g₁ x₀).coeff j) (μ₂_r0 - (j : ℝ) * r₀ + γ₂))
    (hlin_neg : μ₂_r0 - μ₁_r0 + extra < 0) :
    let ρ_s : ℝ := r₀ - μ₁_r0 + extra
    (∀ x : L, HasValGt v (x - x_s) ρ_s →
      HasValGt v (x - x₀) r ∧ HasValGt v (f₁.eval x - f₁.eval x_s) extra) ∧
    HasMinEdgeNonP v p (shiftPoly (g₁ - Polynomial.C (g₁.eval x_s)) x_s) ρ_s 1 ∧
    addVal v ((shiftPoly (g₁ - Polynomial.C (g₁.eval x_s)) x_s).coeff 1) = μ₂_r0 - r₀ := by
  intro ρ_s
  set Z_s : L := x_s - x₀
  have hρ_gt : r₀ < ρ_s := by dsimp only [ρ_s]; linarith
  have hZ_ge : HasValGe v Z_s r₀ := Or.inr (le_of_eq hx_val.symm)
  -- Helper: coefficient bound for `shiftPoly (h - C (h.eval x_s)) x_s` when `shiftPoly h x₀` has Gauss bound `M` at `r₀`.
  have hshift_coeff : ∀ (h : Polynomial L) (M : ℝ),
      (∀ j : ℕ, 1 ≤ j → HasValGe v ((shiftPoly h x₀).coeff j) (M - (j : ℝ) * r₀)) →
      ∀ k : ℕ, 1 ≤ k → HasValGe v ((shiftPoly h x_s).coeff k) (M - (k : ℝ) * r₀) := by
    intro h M hM k hk1
    set H := shiftPoly h x₀
    have hcomp : shiftPoly h x_s = H.comp (Polynomial.C Z_s + Polynomial.X) := by
      dsimp only [H, Z_s]; unfold shiftPoly
      rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp,
        ← add_assoc, ← Polynomial.C_add, add_sub_cancel]
    rw [hcomp]
    conv_lhs => rw [H.as_sum_support, Polynomial.sum_comp, coeff_finset_sum]
    apply hasValGe_sum; intro j _
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Polynomial.coeff_C_mul, coeff_C_add_X_pow]
    split_ifs with hkj
    · have hj1 : 1 ≤ j := le_trans hk1 hkj
      have hch : HasValGe v ((Nat.choose j k : ℕ) : L) 0 := hasValGe_natCast v p _
      have hZp : HasValGe v (Z_s ^ (j - k)) (((j - k : ℕ) : ℝ) * r₀) :=
        CoupledAS.hasValGe_pow v hZ_ge (j - k)
      have hm1 := CoupledAS.hasValGe_mul v hch hZp
      have hm2 := CoupledAS.hasValGe_mul v (hM j hj1) hm1
      rw [Nat.cast_sub hkj] at hm2
      exact CoupledAS.hasValGe_mono v (by ring_nf; exact le_rfl) hm2
    · rw [mul_zero]; exact hasValGe_zero v _
  -- Part 1: Ball inclusion and `f₁` freezing on `B°(x_s, ρ_s)`!
  have hpart1 : ∀ x : L, HasValGt v (x - x_s) ρ_s →
      HasValGt v (x - x₀) r ∧ HasValGt v (f₁.eval x - f₁.eval x_s) extra := by
    intro x hx
    have hx_sub : x - x₀ = (x - x_s) + Z_s := by dsimp only [Z_s]; ring
    have hball : HasValGt v (x - x₀) r := by
      rw [hx_sub]
      exact hasValGt_add v (hasValGt_mono v (by linarith) hx) (Or.inr (by rw [hx_val]; exact hr₀))
    have hfreeze : HasValGt v (f₁.eval x - f₁.eval x_s) extra := by
      set F := shiftPoly f₁ x_s
      have hev : f₁.eval x - f₁.eval x_s = (F - Polynomial.C (F.coeff 0)).eval (x - x_s) := by
        dsimp only [F]; rw [Polynomial.eval_sub, Polynomial.eval_C, shiftPoly_eval, add_sub_cancel,
          Polynomial.coeff_zero_eq_eval_zero, shiftPoly_eval, add_zero]
      rw [hev, Polynomial.eval_eq_sum]; unfold Polynomial.sum
      apply hasValGt_sum; intro k _
      by_cases hk0 : k = 0
      · subst hk0; simp [hasValGt_zero]
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hck : (F - Polynomial.C (F.coeff 0)).coeff k = F.coeff k := by
          rw [Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right_iff.mpr (fun h => absurd h hk0), sub_zero]
        rw [hck]
        have hge := hshift_coeff f₁ μ₁_r0 hf₁_dom k hk1
        have hpow := hasValGt_pow v hx hk1
        have hm := hasValGt_mul_of_ge_gt v hge hpow
        have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        exact hasValGt_mono v (by dsimp only [ρ_s]; nlinarith) hm
    exact ⟨hball, hfreeze⟩
  -- Part 2: Exact linear coefficient of `shiftPoly (g₁ - C (g₁.eval x_s)) x_s`!
  set G := shiftPoly g₁ x₀
  set G2 := shiftPoly (g₁ - Polynomial.C (g₁.eval x_s)) x_s
  have hG2_coeff (k : ℕ) (hk1 : 1 ≤ k) : G2.coeff k = (shiftPoly g₁ x_s).coeff k := by
    dsimp only [G2]; unfold shiftPoly
    rw [Polynomial.sub_comp, Polynomial.C_comp, Polynomial.coeff_sub, Polynomial.coeff_C,
      ite_eq_right_iff.mpr (by omega), sub_zero]
  have hG2_c1 : G2.coeff 1 ≠ 0 ∧ addVal v (G2.coeff 1) = μ₂_r0 - r₀ := by
    rw [hG2_coeff 1 le_rfl]
    have hcomp : shiftPoly g₁ x_s = G.comp (Polynomial.C Z_s + Polynomial.X) := by
      dsimp only [G, Z_s]; unfold shiftPoly
      rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp,
        ← add_assoc, ← Polynomial.C_add, add_sub_cancel]
    rw [hcomp]
    have hsum : (G.comp (Polynomial.C Z_s + Polynomial.X)).coeff 1 =
        ∑ j ∈ G.support, G.coeff j * (if 1 ≤ j then (j : L) * Z_s ^ (j - 1) else 0) := by
      conv_lhs => rw [G.as_sum_support, Polynomial.sum_comp, coeff_finset_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.coeff_C_mul, coeff_C_add_X_pow]
      split_ifs with h1
      · rw [Nat.choose_one_right]
      · rfl
    rw [hsum]
    have hd₂_mem : d₂ ∈ G.support := Polynomial.mem_support_iff.mpr hb_ne
    rw [← Finset.add_sum_erase _ _ hd₂_mem]
    set lead := G.coeff d₂ * (if 1 ≤ d₂ then (d₂ : L) * Z_s ^ (d₂ - 1) else 0)
    have hlead_eq : lead = G.coeff d₂ * ((d₂ : L) * Z_s ^ (d₂ - 1)) := by
      dsimp only [lead]; rw [ite_eq_left_iff.mpr (fun h => absurd hd₂ h)]
    have hd₂_ne : (d₂ : L) ≠ 0 := fun hz => hnd₂ ((CharP.cast_eq_zero_iff L p d₂).mp hz)
    have hlead_ne : lead ≠ 0 := by
      rw [hlead_eq]; exact mul_ne_zero hb_ne (mul_ne_zero hd₂_ne (pow_ne_zero _ hx_ne))
    have hlead_val : addVal v lead = μ₂_r0 - r₀ := by
      rw [hlead_eq, addVal_mul v hb_ne (mul_ne_zero hd₂_ne (pow_ne_zero _ hx_ne)),
        addVal_mul v hd₂_ne (pow_ne_zero _ hx_ne), addVal_natCast_of_not_dvd v p hnd₂, zero_add,
        addVal_pow v hx_ne (d₂ - 1), hx_val, Nat.cast_sub hd₂, hμ₂_eq]
      ring
    have hrest_gt : HasValGt v (∑ j ∈ G.support.erase d₂,
        G.coeff j * (if 1 ≤ j then (j : L) * Z_s ^ (j - 1) else 0)) (μ₂_r0 - r₀) := by
      apply hasValGe_imp_hasValGt v (by linarith : μ₂_r0 - r₀ < μ₂_r0 - r₀ + γ₂)
      apply hasValGe_sum; intro j hj
      have hjne : j ≠ d₂ := (Finset.mem_erase.mp hj).1
      split_ifs with hj1
      · have h1 := hg₁_dom j hj1 hjne
        have h2 : HasValGe v ((j : L) * Z_s ^ (j - 1)) (((j - 1 : ℕ) : ℝ) * r₀) := by
          have hm := CoupledAS.hasValGe_mul v (hasValGe_natCast v p j) (CoupledAS.hasValGe_pow v hZ_ge (j - 1))
          simpa using hm
        have hm := CoupledAS.hasValGe_mul v h1 h2
        rw [Nat.cast_sub hj1] at hm
        exact CoupledAS.hasValGe_mono v (by ring_nf; exact le_rfl) hm
      · rw [mul_zero]; exact hasValGe_zero v _
    have hrest_gt' : HasValGt v (∑ j ∈ G.support.erase d₂,
        G.coeff j * (if 1 ≤ j then (j : L) * Z_s ^ (j - 1) else 0)) (addVal v lead) := by
      rw [hlead_val]; exact hrest_gt
    have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hlead_ne hrest_gt'
    exact ⟨hne, hval.trans hlead_val⟩
  have hedge2 : HasMinEdgeNonP v p G2 ρ_s 1 := by
    refine ⟨le_rfl, Nat.Prime.not_dvd_one (Fact.out : p.Prime), hG2_c1.1, ?_, ?_, fun j hj1 hlt => by omega⟩
    · rw [hG2_c1.2]; dsimp only [ρ_s]; push_cast; linarith
    · intro k hk1
      rw [hG2_coeff k hk1, hG2_c1.2]
      have hg₁_all : ∀ j : ℕ, 1 ≤ j → HasValGe v (G.coeff j) (μ₂_r0 - (j : ℝ) * r₀) := by
        intro j hj1
        by_cases hjd : j = d₂
        · subst hjd; right; rw [hμ₂_eq]; linarith
        · exact CoupledAS.hasValGe_mono v (by linarith) (hg₁_dom j hj1 hjd)
      have hge := hshift_coeff g₁ μ₂_r0 hg₁_all k hk1
      have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      exact CoupledAS.hasValGe_mono v (by dsimp only [ρ_s]; push_cast; nlinarith) hge
  exact ⟨hpart1, hedge2, hG2_c1.2⟩

private lemma asReduce_coeff1_z1_mul_C [PerfectRing L p]
    {a₁ u₀ c₁ z₁α : L} {d₁ e : ℕ} {valS₀ M_c η : ℝ}
    (hd₁ : 1 ≤ d₁) (hnd₁ : ¬ (p ∣ d₁))
    (ha₁_ne : a₁ ≠ 0) (hu₀ : u₀ ≠ 0) (hc₁_ne : c₁ ≠ 0)
    (haeu_val : addVal v (a₁ ^ e * u₀ ^ d₁) = valS₀ / (p : ℝ))
    (hMc_eq : M_c = -(addVal v c₁ + valS₀ / (p : ℝ)))
    (hMc_pos : 0 < M_c) (hη_pos : 0 < η) (hη_lt_Mc : η < M_c / 2) :
    (asReduce p ((Polynomial.C z₁α + Polynomial.C (a₁ ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d₁) *
      Polynomial.C c₁)).coeff 1 ≠ 0 ∧
    addVal v ((asReduce p ((Polynomial.C z₁α + Polynomial.C (a₁ ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d₁) *
      Polynomial.C c₁)).coeff 1) = -M_c - addVal v u₀ := by
  have hd₁_ne : (d₁ : L) ≠ 0 := fun hz => hnd₁ ((CharP.cast_eq_zero_iff L p d₁).mp hz)
  have hval1 : (e : ℝ) * addVal v a₁ + (d₁ : ℝ) * addVal v u₀ = valS₀ / (p : ℝ) := by
    rw [← haeu_val, addVal_mul v (pow_ne_zero e ha₁_ne) (pow_ne_zero d₁ hu₀),
      addVal_pow v ha₁_ne e, addVal_pow v hu₀ d₁]
  set A := Polynomial.C c₁ * (Polynomial.C (a₁ ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d₁)
  have hA_gb : HasGaussBound v A (addVal v u₀ + η) (-M_c) := by
    have huX : HasGaussBound v (Polynomial.C u₀ + Polynomial.X) (addVal v u₀ + η) (addVal v u₀) :=
      hasGaussBound_add v (hasGaussBound_C v (Or.inr le_rfl))
        (hasGaussBound_mono v (by linarith only [hη_pos]) (hasGaussBound_X v (addVal v u₀ + η)))
    have hm1 := hasGaussBound_C_mul v (Or.inr (le_of_eq (addVal_pow v ha₁_ne e).symm))
      (hasGaussBound_pow v huX d₁)
    rw [hval1] at hm1
    have hm2 := hasGaussBound_C_mul v (Or.inr le_rfl : HasValGe v c₁ (addVal v c₁)) hm1
    exact hasGaussBound_mono v (by linarith only [hMc_eq]) hm2
  have hA1 : A.coeff 1 = c₁ * ((d₁ : L) * a₁ ^ e * u₀ ^ (d₁ - 1)) := by
    dsimp only [A]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, coeff_C_add_X_pow u₀ d₁ 1,
      ite_eq_left_iff.mpr (fun h => absurd hd₁ h), Nat.choose_one_right]; ring
  have hA1_ne : A.coeff 1 ≠ 0 := by
    rw [hA1]; exact mul_ne_zero hc₁_ne (mul_ne_zero (mul_ne_zero hd₁_ne (pow_ne_zero e ha₁_ne)) (pow_ne_zero (d₁ - 1) hu₀))
  have hA1_val : addVal v (A.coeff 1) = -M_c - addVal v u₀ := by
    rw [hA1, addVal_mul v hc₁_ne (mul_ne_zero (mul_ne_zero hd₁_ne (pow_ne_zero e ha₁_ne)) (pow_ne_zero (d₁ - 1) hu₀)),
      addVal_mul v (mul_ne_zero hd₁_ne (pow_ne_zero e ha₁_ne)) (pow_ne_zero (d₁ - 1) hu₀),
      addVal_mul v hd₁_ne (pow_ne_zero e ha₁_ne), addVal_natCast_of_not_dvd v p hnd₁, zero_add,
      addVal_pow v ha₁_ne e, addVal_pow v hu₀ (d₁ - 1), Nat.cast_sub hd₁, Nat.cast_one]
    linarith only [hval1, hMc_eq]
  obtain ⟨hne, hval⟩ := asReduce_coeff_one_exact_val_of_gaussBound v p hMc_pos hη_lt_Mc hA_gb hA1_ne hA1_val
  have hsplit : (Polynomial.C z₁α + Polynomial.C (a₁ ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d₁) *
      Polynomial.C c₁ = Polynomial.C (z₁α * c₁) + A := by
    dsimp only [A]; rw [map_mul]; ring
  have hC0 : asReduce p (Polynomial.C (z₁α * c₁)) = Polynomial.C (z₁α * c₁) := by
    rw [← Polynomial.monomial_zero_left, asReduce_monomial, splitP_zero, frobInv_zero]
  rw [hsplit, asReduce_add, hC0, Polynomial.coeff_add, Polynomial.coeff_C,
    ite_eq_right_iff.mpr (by omega), zero_add]
  exact ⟨hne, hval⟩

/-- **Helper (Target 2B Step 1 — Constant `h₁ = C c₁`):**
On `B°(x₀, r)`, given two curves `f₁` (`d₁`), `g₁` (`d₂`) and nonzero constant `c₁` with
`μ₁ / p + v(c₁) < 0` and `μ₂ - μ₁ + max 0 (-v(c₁)) < 0`, produces an exact-shell basepoint
`(r₀, x_s, z₁_s, z₂_s)` hitting ANY `(α₁, α₂, β₁)` (arbitrarily deep!) with strict dominance at `r₀`. -/
private lemma two_curves_step1_const_h1 [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHenselRoot : HasHenselSimpleRoot v)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {f₁ g₁ : Polynomial L} {x₀ c₁ : L} {r : ℝ} {d₁ d₂ : ℕ}
    (hedge1 : HasMinEdgeNonP v p (shiftPoly f₁ x₀) r d₁)
    (hedge2 : HasMinEdgeNonP v p (shiftPoly g₁ x₀) r d₂)
    (hc₁_ne : c₁ ≠ 0)
    (hsuper1 : (addVal v ((shiftPoly f₁ x₀).coeff d₁) + (d₁ : ℝ) * r) / (p : ℝ) + addVal v c₁ < 0)
    (hfreeze : (addVal v ((shiftPoly g₁ x₀).coeff d₂) + (d₂ : ℝ) * r) -
      (addVal v ((shiftPoly f₁ x₀).coeff d₁) + (d₁ : ℝ) * r) + max 0 (-addVal v c₁) < 0)
    {ε_lim : ℝ} (hε_lim : 0 < ε_lim)
    (α₁ α₂ β₁ : L) :
    ∃ (r₀ : ℝ) (x_s z₁_s z₂_s : L) (γ₂ : ℝ),
      r < r₀ ∧ r₀ < r + ε_lim ∧
      HasValGt v (x_s - x₀) r ∧ x_s - x₀ ≠ 0 ∧ addVal v (x_s - x₀) = r₀ ∧
      addVal v ((shiftPoly f₁ x₀).coeff d₁) + (d₁ : ℝ) * r₀ < 0 ∧
      addVal v ((shiftPoly g₁ x₀).coeff d₂) + (d₂ : ℝ) * r₀ < 0 ∧
      (∀ j : ℕ, 1 ≤ j → HasValGe v ((shiftPoly f₁ x₀).coeff j)
        (addVal v ((shiftPoly f₁ x₀).coeff d₁) + (d₁ : ℝ) * r₀ - (j : ℝ) * r₀)) ∧
      0 < γ₂ ∧
      (∀ j : ℕ, 1 ≤ j → j ≠ d₂ → HasValGe v ((shiftPoly g₁ x₀).coeff j)
        (addVal v ((shiftPoly g₁ x₀).coeff d₂) + (d₂ : ℝ) * r₀ - (j : ℝ) * r₀ + γ₂)) ∧
      wp p z₁_s = f₁.eval x_s - α₁ ∧
      ASEq p (z₁_s * c₁) β₁ ∧
      wp p z₂_s = g₁.eval x_s - α₂ := by
  classical
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  set F₁ := shiftPoly f₁ x₀
  set G₁ := shiftPoly g₁ x₀
  set a₁ := F₁.coeff d₁
  set b₂ := G₁.coeff d₂
  have ⟨hd₁, hnd₁, ha₁_ne, _, _, _⟩ := hedge1
  have ⟨hd₂, hnd₂, hb₂_ne, _, _, _⟩ := hedge2
  have hd₁_ne : (d₁ : L) ≠ 0 := fun hz => hnd₁ ((CharP.cast_eq_zero_iff L p d₁).mp hz)
  obtain ⟨ε₁, hε₁_pos, hε₁_spec⟩ := exists_strict_dom_eps_of_minEdge v p hedge1
  obtain ⟨ε₂, hε₂_pos, hε₂_spec⟩ := exists_strict_dom_eps_of_minEdge v p hedge2
  set μ₁ := addVal v a₁ + (d₁ : ℝ) * r
  set μ₂ := addVal v b₂ + (d₂ : ℝ) * r
  have hM1_pos : 0 < -(μ₁ / (p : ℝ) + addVal v c₁) := by linarith
  have hFr_pos : 0 < -(μ₂ - μ₁ + max 0 (-addVal v c₁)) := by linarith
  have hd1_pos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast (by omega : 0 < d₁)
  have hd2_pos : (0 : ℝ) < (d₂ : ℝ) := by exact_mod_cast (by omega : 0 < d₂)
  let ε_s : ℝ := (-(μ₁ / (p : ℝ) + addVal v c₁)) * (p : ℝ) / (2 * (d₁ : ℝ))
  let ε_f : ℝ := (-(μ₂ - μ₁ + max 0 (-addVal v c₁))) / (2 * ((d₁ : ℝ) + (d₂ : ℝ)))
  have hε_s_pos : 0 < ε_s := div_pos (mul_pos hM1_pos hp_pos) (by linarith)
  have hε_f_pos : 0 < ε_f := div_pos hFr_pos (by linarith)
  let ε : ℝ := min (min ε₁ ε₂) (min (min ε_s ε_f) ε_lim)
  have hε_pos : 0 < ε := lt_min (lt_min hε₁_pos hε₂_pos) (lt_min (lt_min hε_s_pos hε_f_pos) hε_lim)
  obtain ⟨e, m, _, hpem⟩ := exists_coprime_pe_eq_one_add_md p hd₁ hnd₁
  obtain ⟨u₀, hu₀, hu₀_lo, hu₀_hi⟩ :=
    exists_addVal_between v p hNontriv
      (div_lt_div_of_pos_right (by linarith : r - (m : ℝ) * addVal v a₁ < r + ε - (m : ℝ) * addVal v a₁) hp_pos)
  set Z₀ : L := a₁ ^ m * u₀ ^ p
  have hZ₀_ne : Z₀ ≠ 0 := mul_ne_zero (pow_ne_zero m ha₁_ne) (pow_ne_zero p hu₀)
  have hZ₀_val : addVal v Z₀ = (m : ℝ) * addVal v a₁ + (p : ℝ) * addVal v u₀ := by
    dsimp only [Z₀]; rw [addVal_mul v (pow_ne_zero m ha₁_ne) (pow_ne_zero p hu₀),
      addVal_pow v ha₁_ne m, addVal_pow v hu₀ p]
  set r₀ : ℝ := addVal v Z₀
  have hr₀_gt : r < r₀ := by
    have h1 := (div_lt_iff₀ hp_pos).mp hu₀_lo; rw [hZ₀_val]; linarith
  have hr₀_lt : r₀ < r + ε := by
    have h1 := (lt_div_iff₀ hp_pos).mp hu₀_hi; rw [hZ₀_val]; linarith
  have hε_le1 : ε ≤ ε₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε_le2 : ε ≤ ε₂ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε_les : ε ≤ ε_s := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hε_lef : ε ≤ ε_f := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hε_lelim : ε ≤ ε_lim := le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨hS₀_neg', γ_dom, hγ_dom, hdom1⟩ := hε₁_spec r₀ hr₀_gt (by linarith)
  obtain ⟨hμ₂_r0_neg, γ₂, hγ₂, hdom2_raw⟩ := hε₂_spec r₀ hr₀_gt (by linarith)
  set S₀ : L := a₁ * Z₀ ^ d₁
  have hS₀_ne : S₀ ≠ 0 := mul_ne_zero ha₁_ne (pow_ne_zero d₁ hZ₀_ne)
  have hS₀_val : addVal v S₀ = addVal v a₁ + (d₁ : ℝ) * r₀ := by
    dsimp only [S₀, r₀]; rw [addVal_mul v ha₁_ne (pow_ne_zero d₁ hZ₀_ne), addVal_pow v hZ₀_ne d₁]
  have hS₀_neg : addVal v S₀ < 0 := by rwa [hS₀_val]
  have hS₀_pow : S₀ = (a₁ ^ e * u₀ ^ d₁) ^ p := by
    dsimp only [S₀, Z₀]
    rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_succ', mul_pow, ← pow_mul, ← pow_mul,
      show m * d₁ + 1 = p * e by omega, mul_comm d₁ p, mul_comm e p]
  have haeu_val : addVal v (a₁ ^ e * u₀ ^ d₁) = addVal v S₀ / (p : ℝ) := by
    have hne : a₁ ^ e * u₀ ^ d₁ ≠ 0 := mul_ne_zero (pow_ne_zero e ha₁_ne) (pow_ne_zero d₁ hu₀)
    have hh := congrArg (addVal v) hS₀_pow; rw [addVal_pow v hne p] at hh
    exact eq_div_of_mul_eq hp_pos.ne' (by linarith)
  set ν₂ : ℝ := addVal v b₂ + (d₂ : ℝ) * r₀
  have hM1_r0 : addVal v S₀ / (p : ℝ) + addVal v c₁ < 0 := by
    have h1 : (d₁ : ℝ) * (r₀ - r) < (d₁ : ℝ) * ε_s := mul_lt_mul_of_pos_left (by linarith) hd1_pos
    have h2 : (d₁ : ℝ) * ε_s = (-(μ₁ / (p : ℝ) + addVal v c₁)) * (p : ℝ) / 2 := by
      dsimp only [ε_s]; field_simp
    have h3 : addVal v S₀ = μ₁ + (d₁ : ℝ) * (r₀ - r) := by rw [hS₀_val]; dsimp only [μ₁]; ring
    have h4 : (d₁ : ℝ) * (r₀ - r) / (p : ℝ) < (-(μ₁ / (p : ℝ) + addVal v c₁)) / 2 := by
      rw [div_lt_iff₀ hp_pos]; linarith
    rw [h3, add_div]; linarith
  have hFr_r0 : ν₂ - addVal v S₀ + max 0 (-addVal v c₁) < 0 := by
    have h1 : ((d₁ : ℝ) + (d₂ : ℝ)) * (r₀ - r) < ((d₁ : ℝ) + (d₂ : ℝ)) * ε_f :=
      mul_lt_mul_of_pos_left (by linarith) (by linarith)
    have h2 : ((d₁ : ℝ) + (d₂ : ℝ)) * ε_f = (-(μ₂ - μ₁ + max 0 (-addVal v c₁))) / 2 := by
      dsimp only [ε_f]; field_simp
    have h3 : ν₂ - addVal v S₀ = (μ₂ - μ₁) + ((d₂ : ℝ) - (d₁ : ℝ)) * (r₀ - r) := by
      rw [hS₀_val]; dsimp only [ν₂, μ₁, μ₂]; ring
    have h4 : ((d₂ : ℝ) - (d₁ : ℝ)) * (r₀ - r) ≤ ((d₁ : ℝ) + (d₂ : ℝ)) * (r₀ - r) := by
      have : 0 < r₀ - r := by linarith
      nlinarith
    linarith
  have hν₂_lt_S₀ : ν₂ < addVal v S₀ := by
    have : 0 ≤ max 0 (-addVal v c₁) := le_max_left _ _
    linarith
  -- Deep `α₁` absorption:
  let c₀_α : L := -(α₁ - F₁.coeff 0)
  let B : ℝ := max 1 (|addVal v c₀_α| + 1)
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hc₀_ge : HasValGe v c₀_α (min (-(p : ℝ) * B) (addVal v S₀ / 2)) := by
    by_cases hc0 : c₀_α = 0
    · exact Or.inl hc0
    · right; have := neg_abs_le (addVal v c₀_α); have := le_max_right (1 : ℝ) (|addVal v c₀_α| + 1)
      exact le_trans (min_le_left _ _) (by nlinarith)
  obtain ⟨z₁α, _, hz₁α_err⟩ :=
    (approx_bounded_wp_supercritical_iff v p hB_pos (by linarith : addVal v S₀ / 2 < 0) c₀_α).mpr hc₀_ge
  let γ_α : ℝ := -addVal v S₀ / 2
  have hγ_α : 0 < γ_α := by dsimp only [γ_α]; linarith
  have hresα : HasValGe v (wp p z₁α + (α₁ - F₁.coeff 0)) (addVal v S₀ + γ_α) := by
    have hrew : wp p z₁α + (α₁ - F₁.coeff 0) = wp p z₁α - c₀_α := by dsimp only [c₀_α]; ring
    have hval : addVal v S₀ + γ_α = addVal v S₀ / 2 := by dsimp only [γ_α]; ring
    rw [hrew, hval]; exact hz₁α_err
  set M_c : ℝ := -(addVal v c₁ + addVal v S₀ / (p : ℝ))
  have hMc_pos : 0 < M_c := by dsimp only [M_c]; linarith
  set γ_S : ℝ := -(p - 1 : ℝ) * addVal v S₀ / (p : ℝ)
  have hγS_pos : 0 < γ_S := by
    have h1 : 0 < -((p : ℝ) - 1) * addVal v S₀ := by
      have : 0 < ((p : ℝ) - 1) * (-addVal v S₀) := mul_pos (by linarith only [hp2]) (by linarith only [hS₀_neg])
      linarith only [this]
    exact div_pos h1 hp_pos
  let γ_b : ℝ := min (min γ_dom γ_α) γ_S
  have hγb_pos : 0 < γ_b := lt_min (lt_min hγ_dom hγ_α) hγS_pos
  have hν₂_neg_pos : 0 < -ν₂ := by linarith
  let gap_p2 : ℝ := ((p : ℝ) - 1) * (-ν₂) / ((p : ℝ) ^ 2)
  have hgap_pos : 0 < gap_p2 := div_pos (mul_pos (by linarith) hν₂_neg_pos) (pow_pos hp_pos 2)
  let η : ℝ := min (min (γ_b / (2 * (p : ℝ))) (gap_p2 / 2)) (min (M_c / 4) ((-ν₂) / (2 * (p : ℝ))))
  have hη_pos : 0 < η := lt_min (lt_min (div_pos hγb_pos (by linarith)) (by linarith))
    (lt_min (by linarith) (div_pos hν₂_neg_pos (by linarith)))
  have hpη_le_γb : (p : ℝ) * η ≤ γ_b := by
    have h1 : η ≤ γ_b / (2 * (p : ℝ)) := le_trans (min_le_left _ _) (min_le_left _ _)
    have h2 : (p : ℝ) * (γ_b / (2 * (p : ℝ))) = γ_b / 2 := by field_simp
    have h3 := mul_le_mul_of_nonneg_left h1 hp_pos.le
    linarith
  have hη_lt_gap : η < gap_p2 := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith)
  have hη_lt_Mc : η < M_c / 2 := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)
  obtain ⟨_, hEf_dom, hC_gb, K₀, htr⟩ :=
    chord_newton_general_transfer v p hHensel hHenselRoot hNontriv hd₁ hnd₁ hpem hu₀ ha₁_ne
      hr₀_gt hS₀_neg hγ_dom hdom1 hγ_α hresα hη_pos (m_r := 1) (q := 1)
      (fun _ => Polynomial.C c₁) (fun _ => 0) (fun _ => g₁)
  let K : ℕ := max K₀ 1
  set E_fixed : Polynomial L :=
    ∑ j ∈ F₁.support.filter (fun j => 1 ≤ j ∧ j ≠ d₁),
      Polynomial.monomial j (S₀⁻¹ * (F₁.coeff j * Z₀ ^ j))
  set C_delta : Polynomial L :=
    Polynomial.C (S₀⁻¹ * (wp p z₁α + (α₁ - F₁.coeff 0))) +
    ((1 + Polynomial.C (u₀⁻¹ ^ p) * Polynomial.X ^ p) ^ d₁ - 1) -
    Polynomial.C (S₀⁻¹ * a₁ ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d₁
  set W_K := chordNewtonPoly d₁ E_fixed C_delta K
  set Z_K := Polynomial.C Z₀ * W_K
  set z1_poly := Polynomial.C z₁α + Polynomial.C (a₁ ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d₁
  set Q_fam : Fin (1 + 1) → Polynomial L :=
    Fin.append (fun _ : Fin 1 => z1_poly * (shiftPoly (Polynomial.C c₁) x₀).comp Z_K + (shiftPoly (0 : Polynomial L) x₀).comp Z_K)
      (fun _ : Fin 1 => G₁.comp Z_K)
  set γ₁ : ℝ := min (min γ_dom γ_α) (min γ_S ((p : ℝ) * η))
  have hγ₁_eq : γ₁ = (p : ℝ) * η := by
    dsimp only [γ₁]
    have h2 : min (min γ_dom γ_α) (min γ_S ((p : ℝ) * η)) = min γ_b ((p : ℝ) * η) := by
      dsimp only [γ_b]; exact (min_assoc _ _ _).symm
    rw [h2, min_eq_right hpη_le_γb]
  have hcα_ge : HasValGe v (S₀⁻¹ * (wp p z₁α + (α₁ - F₁.coeff 0))) γ_α := by
    have hm := CoupledAS.hasValGe_mul v (Or.inr (le_of_eq (CoupledAS.addVal_inv v hS₀_ne).symm)) hresα
    exact CoupledAS.hasValGe_mono v (by linarith) hm
  have hdom2 : ∀ j : ℕ, 1 ≤ j → j ≠ d₂ → HasValGe v (G₁.coeff j * Z₀ ^ j) (ν₂ + γ₂) := by
    intro j hj1 hjd
    have hm := CoupledAS.hasValGe_mul v (hdom2_raw j hj1 hjd) (Or.inr (le_of_eq (addVal_pow v hZ₀_ne j).symm))
    exact CoupledAS.hasValGe_mono v (by dsimp only [ν₂, b₂, r₀]; linarith) hm
  -- Exact coeff-1 valuation of `Q_fam 1 = G₁.comp Z_K`!
  have hQ1_exact := eval_poly_on_chordNewton_coeff1_exact v p hd₁ hnd₁ hd₂ hnd₂ (le_max_right K₀ 1)
    ha₁_ne hu₀ hZ₀_ne hS₀_ne rfl hS₀_pow hS₀_neg haeu_val rfl hγ_dom hγ_α hη_pos hEf_dom hcα_ge
    hγ₁_eq (by rw [hγ₁_eq]; exact hpη_le_γb) hC_gb hb₂_ne hμ₂_r0_neg hγ₂ hdom2 hη_lt_gap
    (Or.inl (ne_of_lt hν₂_lt_S₀))
  -- Exact coeff-1 valuation of `Q_fam 0 = z1_poly * C c₁`!
  have hQ0_eq : Q_fam 0 = z1_poly * Polynomial.C c₁ := by
    have h0 : (0 : Fin (1 + 1)) = Fin.castAdd 1 (0 : Fin 1) := rfl
    dsimp only [Q_fam]; rw [h0, Fin.append_left]; unfold shiftPoly; simp
  have hQ1_eq : Q_fam 1 = G₁.comp Z_K := by
    have h1 : (1 : Fin (1 + 1)) = Fin.natAdd 1 (0 : Fin 1) := rfl
    dsimp only [Q_fam]; rw [h1, Fin.append_right]
  have hQ0_exact : (asReduce p (Q_fam 0)).coeff 1 ≠ 0 ∧
      addVal v ((asReduce p (Q_fam 0)).coeff 1) = -M_c - addVal v u₀ := by
    rw [hQ0_eq]
    exact asReduce_coeff1_z1_mul_C v p hd₁ hnd₁ ha₁_ne hu₀ hc₁_ne haeu_val rfl hMc_pos hη_pos hη_lt_Mc
  have hQ1_val_lt_Q0 : addVal v ((asReduce p (Q_fam 1)).coeff 1) <
      addVal v ((asReduce p (Q_fam 0)).coeff 1) := by
    rw [hQ1_eq, hQ1_exact.2, hQ0_exact.2]
    have hle : min (ν₂ + γ_S - addVal v u₀) (ν₂ / (p : ℝ) - addVal v u₀) ≤ ν₂ + γ_S - addVal v u₀ :=
      min_le_left _ _
    have hγS_rew : γ_S = -addVal v S₀ + addVal v S₀ / (p : ℝ) := by
      dsimp only [γ_S]
      have h1 : -(↑p - 1 : ℝ) * addVal v S₀ = -((p : ℝ) * addVal v S₀) + addVal v S₀ := by ring
      rw [h1, add_div, neg_div, mul_div_cancel_left₀ _ hp_pos.ne']
    have hmax_ge : -addVal v c₁ ≤ max 0 (-addVal v c₁) := le_max_right _ _
    dsimp only [M_c]
    linarith only [hle, hγS_rew, hmax_ge, hFr_r0]
  have hQ_bot : collapsedSubspace v p Q_fam (addVal v u₀ + η) = ⊥ :=
    collapsedSubspace_fin2_eq_bot v p hQ0_exact.1 (by rw [hQ1_eq]; exact hQ1_exact.1)
      (by rw [hQ0_exact.2]; linarith only [hη_lt_Mc, hMc_pos])
      (by linarith only [hQ1_val_lt_Q0, hQ0_exact.2, hη_lt_Mc, hMc_pos]) (ne_of_gt hQ1_val_lt_Q0)
  obtain ⟨_, htr_sol⟩ := htr K (le_max_left K₀ 1)
  obtain ⟨x_s, z₁_s, hx_s, hne_s, hval_s, hwp1_s, hrow2_s, haux_s⟩ :=
    htr_sol hQ_bot (fun _ => β₁) (fun _ => α₂)
  obtain ⟨z₂_s, hz₂_s⟩ := haux_s 0
  have hf1_all : ∀ j : ℕ, 1 ≤ j → HasValGe v (F₁.coeff j) (addVal v a₁ + (d₁ : ℝ) * r₀ - (j : ℝ) * r₀) := by
    intro j hj1
    by_cases hjd : j = d₁
    · subst hjd; right; dsimp only [a₁]; linarith
    · exact CoupledAS.hasValGe_mono v (by linarith only [hγ_dom]) (hdom1 j hj1 hjd)
  refine ⟨r₀, x_s, z₁_s, z₂_s, γ₂, hr₀_gt, by linarith only [hr₀_lt, hε_lelim], hx_s, hne_s, hval_s,
    hS₀_neg', hμ₂_r0_neg, hf1_all, hγ₂, hdom2_raw, hwp1_s, ?_, hz₂_s⟩
  have hr := hrow2_s 0
  simp only [Polynomial.eval_C, Polynomial.eval_zero, add_zero] at hr
  exact hr

/-- **THEOREM 2B-1 (Two Simultaneous Uncollapsed Nonlinear Artin–Schreier Curves — Constant Multipliers,
ALL Arbitrarily Deep $(\alpha_1, \alpha_2, \beta_1, \beta_2) \in L^4$, ALL Non-Power Leading Coeffs!):**
Over ANY perfect rank-1 char-$p$ valued field $(L, v)$ with $\mathfrak{m}_L \subseteq \wp(L)$,
`HasHenselSimpleRoot v`, and nontrivial valuation, let $f_1, g_1 \in L[X]$ be ANY two uncollapsed
nonlinear polynomials with minimal non-$p$-divisible Newton-polygon edges $d_1, d_2 \ge 1$ ($p \nmid d_1, d_2$,
arbitrary non-power leading coefficients!) and let $c_1, c_2 \in L^\times$ satisfy:
$$\frac{\mu_1(r)}{p} + v(c_1) < 0, \qquad \mu_2(r) - \mu_1(r) + \max(0, -v(c_1)) < 0, \qquad
  \frac{\mu_2(r) - \mu_1(r) + \max(0, -v(c_1))}{p} + v(c_2) < 0.$$
Then for **LITERALLY EVERY** $\alpha_1, \alpha_2, \beta_1, \beta_2 \in L$ (shallow OR arbitrarily deep!),
the simultaneous 2-curve system
$$\wp(z_1) = f_1(x) - \alpha_1, \qquad \wp(z_2) = g_1(x) - \alpha_2, \qquad
  z_1 c_1 \equiv_{\wp} \beta_1, \qquad z_2 c_2 \equiv_{\wp} \beta_2$$
has a joint solution $(x, z_1, z_2)$ with $x \in B^\circ(x_0, r)$! -/
theorem two_simultaneous_nonlinear_curves_const_h_surjective [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHenselRoot : HasHenselSimpleRoot v)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {f₁ g₁ : Polynomial L} {x₀ c₁ c₂ : L} {r : ℝ} {d₁ d₂ : ℕ}
    (hedge1 : HasMinEdgeNonP v p (shiftPoly f₁ x₀) r d₁)
    (hedge2 : HasMinEdgeNonP v p (shiftPoly g₁ x₀) r d₂)
    (hc₁_ne : c₁ ≠ 0) (hc₂_ne : c₂ ≠ 0)
    (hsuper1 : (addVal v ((shiftPoly f₁ x₀).coeff d₁) + (d₁ : ℝ) * r) / (p : ℝ) + addVal v c₁ < 0)
    (hfreeze : (addVal v ((shiftPoly g₁ x₀).coeff d₂) + (d₂ : ℝ) * r) -
      (addVal v ((shiftPoly f₁ x₀).coeff d₁) + (d₁ : ℝ) * r) + max 0 (-addVal v c₁) < 0)
    (hsuper2 : ((addVal v ((shiftPoly g₁ x₀).coeff d₂) + (d₂ : ℝ) * r) -
      (addVal v ((shiftPoly f₁ x₀).coeff d₁) + (d₁ : ℝ) * r) + max 0 (-addVal v c₁)) / (p : ℝ) +
      addVal v c₂ < 0)
    (α₁ α₂ β₁ β₂ : L) :
    ∃ x z₁ z₂ : L, HasValGt v (x - x₀) r ∧
      wp p z₁ = f₁.eval x - α₁ ∧ wp p z₂ = g₁.eval x - α₂ ∧
      ASEq p (z₁ * c₁) β₁ ∧ ASEq p (z₂ * c₂) β₂ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  set μ₁ := addVal v ((shiftPoly f₁ x₀).coeff d₁) + (d₁ : ℝ) * r
  set μ₂ := addVal v ((shiftPoly g₁ x₀).coeff d₂) + (d₂ : ℝ) * r
  set extra : ℝ := max 0 (-addVal v c₁)
  have hd1_pos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast (by have := hedge1.1; omega : 0 < d₁)
  have hd2_pos : (0 : ℝ) < (d₂ : ℝ) := by exact_mod_cast (by have := hedge2.1; omega : 0 < d₂)
  let gap_f : ℝ := -(μ₂ - μ₁ + extra)
  let gap_s2 : ℝ := -((μ₂ - μ₁ + extra) / (p : ℝ) + addVal v c₂)
  let ε_lim : ℝ := min (gap_f / (2 * ((d₁ : ℝ) + (d₂ : ℝ))))
    (gap_s2 * (p : ℝ) / (2 * ((d₁ : ℝ) + (d₂ : ℝ))))
  have hε_lim : 0 < ε_lim := lt_min (div_pos (by dsimp only [gap_f]; linarith) (by linarith))
    (div_pos (mul_pos (by dsimp only [gap_s2]; linarith) hp_pos) (by linarith))
  -- Step 1: Exact-shell witness `(x_s, z₁_s, z₂_s)` hitting `(α₁, α₂, β₁)`!
  obtain ⟨r₀, x_s, z₁_s, z₂_s, γ₂, hr₀_gt, hr₀_lt, _, hx_ne, hx_val, hμ₁_r0_neg, _, hf1_dom, hγ₂, hg1_dom,
    hwp1_s, hβ1_s, hwp2_s⟩ :=
    two_curves_step1_const_h1 v p hHensel hHenselRoot hNontriv hedge1 hedge2 hc₁_ne hsuper1 hfreeze hε_lim α₁ α₂ β₁
  set μ₁_r0 := addVal v ((shiftPoly f₁ x₀).coeff d₁) + (d₁ : ℝ) * r₀
  set μ₂_r0 := addVal v ((shiftPoly g₁ x₀).coeff d₂) + (d₂ : ℝ) * r₀
  have hlin_neg : μ₂_r0 - μ₁_r0 + extra < 0 := by
    have h1 : ε_lim ≤ gap_f / (2 * ((d₁ : ℝ) + (d₂ : ℝ))) := min_le_left _ _
    have h2 : ((d₁ : ℝ) + (d₂ : ℝ)) * (r₀ - r) < ((d₁ : ℝ) + (d₂ : ℝ)) * (gap_f / (2 * ((d₁ : ℝ) + (d₂ : ℝ)))) :=
      mul_lt_mul_of_pos_left (by linarith) (by linarith)
    have h3 : ((d₁ : ℝ) + (d₂ : ℝ)) * (gap_f / (2 * ((d₁ : ℝ) + (d₂ : ℝ)))) = gap_f / 2 := by field_simp
    have h4 : μ₂_r0 - μ₁_r0 = (μ₂ - μ₁) + ((d₂ : ℝ) - (d₁ : ℝ)) * (r₀ - r) := by
      dsimp only [μ₁_r0, μ₂_r0, μ₁, μ₂]; ring
    have h5 : ((d₂ : ℝ) - (d₁ : ℝ)) * (r₀ - r) ≤ ((d₁ : ℝ) + (d₂ : ℝ)) * (r₀ - r) := by nlinarith
    dsimp only [gap_f] at h3; linarith
  have hsuper2_r0 : (μ₂_r0 - μ₁_r0 + extra) / (p : ℝ) + addVal v c₂ < 0 := by
    have h1 : ε_lim ≤ gap_s2 * (p : ℝ) / (2 * ((d₁ : ℝ) + (d₂ : ℝ))) := min_le_right _ _
    have h2 : ((d₁ : ℝ) + (d₂ : ℝ)) * (r₀ - r) < ((d₁ : ℝ) + (d₂ : ℝ)) * (gap_s2 * (p : ℝ) / (2 * ((d₁ : ℝ) + (d₂ : ℝ)))) :=
      mul_lt_mul_of_pos_left (by linarith) (by linarith)
    have h3 : ((d₁ : ℝ) + (d₂ : ℝ)) * (gap_s2 * (p : ℝ) / (2 * ((d₁ : ℝ) + (d₂ : ℝ)))) = gap_s2 * (p : ℝ) / 2 := by field_simp
    have h4 : μ₂_r0 - μ₁_r0 = (μ₂ - μ₁) + ((d₂ : ℝ) - (d₁ : ℝ)) * (r₀ - r) := by
      dsimp only [μ₁_r0, μ₂_r0, μ₁, μ₂]; ring
    have h5 : ((d₂ : ℝ) - (d₁ : ℝ)) * (r₀ - r) ≤ ((d₁ : ℝ) + (d₂ : ℝ)) * (r₀ - r) := by nlinarith
    have h6 : (μ₂_r0 - μ₁_r0 - (μ₂ - μ₁)) / (p : ℝ) < gap_s2 / 2 := by
      rw [div_lt_iff₀ hp_pos]; linarith
    have h7 : (μ₂_r0 - μ₁_r0 + extra) / (p : ℝ) = (μ₂ - μ₁ + extra) / (p : ℝ) + (μ₂_r0 - μ₁_r0 - (μ₂ - μ₁)) / (p : ℝ) := by ring
    dsimp only [gap_s2] at h6; linarith
  -- Step 2: Shift to `x_s` on `B°(x_s, ρ_s)` where `f₁` freezes and Curve 2 is linear (`d = 1`)!
  set ρ_s : ℝ := r₀ - μ₁_r0 + extra
  obtain ⟨hfreeze_ball, hedge2_lin, hlin_val⟩ :=
    shift_freeze_and_linearize_curve2 v p hr₀_gt hx_ne hx_val hμ₁_r0_neg (le_max_left _ _)
      hf1_dom hedge2.1 hedge2.2.1 hedge2.2.2.1 rfl hγ₂ hg1_dom hlin_neg
  -- Solve linearized Curve 2 on `B°(x_s, ρ_s)` with `α = 0` and target `β₂ - z₂_s * c₂`!
  set G₂ := g₁ - Polynomial.C (g₁.eval x_s)
  have hsuper_lin : ∀ s : ℕ, (shiftPoly (Polynomial.C c₂) x_s).coeff s ≠ 0 →
      (∀ j : ℕ, HasValGe v ((shiftPoly (Polynomial.C c₂) x_s).coeff j)
        (addVal v ((shiftPoly (Polynomial.C c₂) x_s).coeff s) + (s : ℝ) * ρ_s - (j : ℝ) * ρ_s)) →
      (addVal v ((shiftPoly G₂ x_s).coeff 1) + (1 : ℝ) * ρ_s) / (p : ℝ) +
        (addVal v ((shiftPoly (Polynomial.C c₂) x_s).coeff s) + (s : ℝ) * ρ_s) < 0 := by
    intro s hs_ne _
    have hsh : shiftPoly (Polynomial.C c₂) x_s = Polynomial.C c₂ := by unfold shiftPoly; simp
    rw [hsh] at hs_ne ⊢
    have hs0 : s = 0 := by
      by_contra hne; apply hs_ne; rw [Polynomial.coeff_C, ite_eq_right_iff.mpr (fun h => absurd h hne)]
    subst hs0
    rw [Polynomial.coeff_C_zero, hlin_val]; simp only [Nat.cast_zero, zero_mul, add_zero, one_mul]
    have hrew : μ₂_r0 - r₀ + ρ_s = μ₂_r0 - μ₁_r0 + extra := by dsimp only [ρ_s]; ring
    rwa [hrew]
  have hα0_shallow : HasValGt v ((0 : L) - G₂.eval x_s) (addVal v ((shiftPoly G₂ x_s).coeff 1) + (1 : ℝ) * ρ_s) := by
    have h0 : G₂.eval x_s = 0 := by dsimp only [G₂]; simp
    rw [h0, sub_self]; exact Or.inl rfl
  obtain ⟨x, z₂', hx_s, hwp2', hrow2'⟩ :=
    uncollapsed_nonlinear_heisenberg_surjective v p hHensel hHenselRoot hNontriv
      hedge2_lin (Polynomial.C_ne_zero.mpr hc₂_ne) hsuper_lin hα0_shallow (β₂ - z₂_s * c₂)
  obtain ⟨hx_ball, hf1_diff_gt⟩ := hfreeze_ball x hx_s
  -- Recover `δz₁` solving `wp p δz₁ = f₁(x) - f₁(x_s)` with `HasValGt v δz₁ extra`!
  obtain ⟨δz₁, hδz₁_wp, hδz₁_gt⟩ : ∃ δz₁ : L, wp p δz₁ = f₁.eval x - f₁.eval x_s ∧ HasValGt v δz₁ extra := by
    by_cases h0 : f₁.eval x - f₁.eval x_s = 0
    · exact ⟨0, by rw [wp_zero, h0], Or.inl rfl⟩
    · have hgt : extra < addVal v (f₁.eval x - f₁.eval x_s) := hf1_diff_gt.resolve_left h0
      have hpos : 0 < addVal v (f₁.eval x - f₁.eval x_s) := lt_of_le_of_lt (le_max_left _ _) hgt
      obtain ⟨δz₁, hwp_δ, hge_δ⟩ := exists_wp_root_of_pos_val v p hHensel hpos (Or.inr le_rfl)
      exact ⟨δz₁, hwp_δ, hasValGe_imp_hasValGt v hgt hge_δ⟩
  refine ⟨x, z₁_s + δz₁, z₂_s + z₂', hx_ball, ?_, ?_, ?_, ?_⟩
  · rw [wp_add, hwp1_s, hδz₁_wp]; ring
  · rw [wp_add, hwp2_s, hwp2']; dsimp only [G₂]; simp
  · have hδc : HasValGt v (δz₁ * c₁) 0 := by
      have hm := hasValGt_mul_of_gt_ge v hδz₁_gt (Or.inr le_rfl : HasValGe v c₁ (addVal v c₁))
      have hge : 0 ≤ extra + addVal v c₁ := by have := le_max_right (0 : ℝ) (-addVal v c₁); dsimp only [extra]; linarith
      exact hasValGt_mono v hge hm
    have hδc_wp : InWP p (δz₁ * c₁) := hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr hδc)
    have h1 : ASEq p ((z₁_s + δz₁) * c₁) (z₁_s * c₁) := by
      rw [ASEq]; have hrew : (z₁_s + δz₁) * c₁ - z₁_s * c₁ = δz₁ * c₁ := by ring
      rwa [hrew]
    exact asEq_trans p h1 hβ1_s
  · have h2 : ASEq p (z₂' * c₂) (β₂ - z₂_s * c₂) := by simpa using hrow2'
    have h3 := asEq_add p (asEq_refl p (z₂_s * c₂)) h2
    have hL : z₂_s * c₂ + z₂' * c₂ = (z₂_s + z₂') * c₂ := by ring
    have hR : z₂_s * c₂ + (β₂ - z₂_s * c₂) = β₂ := by ring
    rwa [hL, hR] at h3

/-- **THEOREM 2B-2 (Headline Distinct-Degree Simultaneous Nonlinear Curves Theorem — ALL Distinct
Degrees $d_1 \neq d_2$, $p \nmid d_1, d_2$, ALL Non-Power Leading Coeffs, ALL Deep $(\alpha_1, \alpha_2, \beta_1, \beta_2)$!):**
For ANY two uncollapsed nonlinear polynomials $f_1, g_1 \in L[X]$ with **distinct** minimal non-$p$-divisible
degrees $d_1 \neq d_2$ ($p \nmid d_1, d_2$, arbitrary non-power leading coefficients!), ANY unit multipliers
$c_1, c_2 \in L^\times$ with `addVal v c₁ = 0` and `addVal v c₂ = 0` (e.g., $c_1 = c_2 = 1$), and
**LITERALLY EVERY** $\alpha_1, \alpha_2, \beta_1, \beta_2 \in L$:
the simultaneous 2-curve system surjects onto **ALL of $(L / \wp(L))^2$** on $B^\circ(x_0, r)$! -/
theorem two_simultaneous_distinct_deg_curves_surjective [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHenselRoot : HasHenselSimpleRoot v)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {f₁ g₁ : Polynomial L} {x₀ c₁ c₂ : L} {r : ℝ} {d₁ d₂ : ℕ}
    (hedge1 : HasMinEdgeNonP v p (shiftPoly f₁ x₀) r d₁)
    (hedge2 : HasMinEdgeNonP v p (shiftPoly g₁ x₀) r d₂)
    (hd_ne : d₁ ≠ d₂)
    (hc₁_ne : c₁ ≠ 0) (hc₂_ne : c₂ ≠ 0)
    (hc₁_val : addVal v c₁ = 0) (hc₂_val : addVal v c₂ = 0)
    (α₁ α₂ β₁ β₂ : L) :
    ∃ x z₁ z₂ : L, HasValGt v (x - x₀) r ∧
      wp p z₁ = f₁.eval x - α₁ ∧ wp p z₂ = g₁.eval x - α₂ ∧
      ASEq p (z₁ * c₁) β₁ ∧ ASEq p (z₂ * c₂) β₂ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨ε₁, hε₁_pos, hε₁_spec⟩ := exists_strict_dom_eps_of_minEdge v p hedge1
  obtain ⟨ε₂, hε₂_pos, hε₂_spec⟩ := exists_strict_dom_eps_of_minEdge v p hedge2
  set ε : ℝ := min ε₁ ε₂
  have hε_pos : 0 < ε := lt_min hε₁_pos hε₂_pos
  -- Pick `r₁ ∈ (r, r + ε)` where `μ₁(r₁) ≠ μ₂(r₁)` (using `d₁ ≠ d₂`, at most one tie point!).
  let r_tie : ℝ := (addVal v ((shiftPoly g₁ x₀).coeff d₂) - addVal v ((shiftPoly f₁ x₀).coeff d₁)) / ((d₁ : ℝ) - (d₂ : ℝ))
  let r₁ : ℝ := if r + ε / 2 = r_tie then r + ε / 3 else r + ε / 2
  have hr₁_gt : r < r₁ := by dsimp only [r₁]; split_ifs <;> linarith
  have hr₁_lt : r₁ < r + ε := by dsimp only [r₁]; split_ifs <;> linarith
  have hr₁_netie : r₁ ≠ r_tie := by
    dsimp only [r₁]; split_ifs with h
    · intro h2; linarith
    · exact h
  have hd_r_ne : (d₁ : ℝ) - (d₂ : ℝ) ≠ 0 := fun h => hd_ne (Nat.cast_injective (sub_eq_zero.mp h))
  have hμ_ne : addVal v ((shiftPoly f₁ x₀).coeff d₁) + (d₁ : ℝ) * r₁ ≠
      addVal v ((shiftPoly g₁ x₀).coeff d₂) + (d₂ : ℝ) * r₁ := by
    intro heq; apply hr₁_netie
    exact eq_div_of_mul_eq hd_r_ne (by linarith)
  have hedge1' : HasMinEdgeNonP v p (shiftPoly f₁ x₀) r₁ d₁ := by
    obtain ⟨hneg, γ, hγ, hdom⟩ := hε₁_spec r₁ hr₁_gt (by linarith [min_le_left ε₁ ε₂])
    refine ⟨hedge1.1, hedge1.2.1, hedge1.2.2.1, hneg, fun j hj1 => ?_, fun j hj1 hlt => ?_⟩
    · by_cases hjd : j = d₁
      · subst hjd; exact Or.inr (by ring_nf; exact le_rfl)
      · exact CoupledAS.hasValGe_mono v (by linarith) (hdom j hj1 hjd)
    · exact hasValGe_imp_hasValGt v (by linarith) (hdom j hj1 (by omega))
  have hedge2' : HasMinEdgeNonP v p (shiftPoly g₁ x₀) r₁ d₂ := by
    obtain ⟨hneg, γ, hγ, hdom⟩ := hε₂_spec r₁ hr₁_gt (by linarith [min_le_right ε₁ ε₂])
    refine ⟨hedge2.1, hedge2.2.1, hedge2.2.2.1, hneg, fun j hj1 => ?_, fun j hj1 hlt => ?_⟩
    · by_cases hjd : j = d₂
      · subst hjd; exact Or.inr (by ring_nf; exact le_rfl)
      · exact CoupledAS.hasValGe_mono v (by linarith) (hdom j hj1 hjd)
    · exact hasValGe_imp_hasValGt v (by linarith) (hdom j hj1 (by omega))
  rcases lt_or_gt_of_ne hμ_ne with h1lt2 | h2lt1
  · -- `μ₁(r₁) < μ₂(r₁) < 0`: swap curves (Curve 2 is `f₁`, Curve 1 is `g₁`)!
    obtain ⟨x, z₂, z₁, hx₁, hwp2, hwp1, hβ2, hβ1⟩ :=
      two_simultaneous_nonlinear_curves_const_h_surjective v p hHensel hHenselRoot hNontriv
        hedge2' hedge1' hc₂_ne hc₁_ne
        (by rw [hc₂_val, add_zero]; exact div_neg_of_neg_of_pos hedge2'.2.2.2.1 hp_pos)
        (by rw [hc₂_val, neg_zero, max_self, add_zero]; linarith)
        (by rw [hc₂_val, hc₁_val, neg_zero, max_self, add_zero, add_zero]; exact div_neg_of_neg_of_pos (by linarith) hp_pos)
        α₂ α₁ β₂ β₁
    exact ⟨x, z₁, z₂, hasValGt_mono v hr₁_gt.le hx₁, hwp1, hwp2, hβ1, hβ2⟩
  · -- `μ₂(r₁) < μ₁(r₁) < 0`: direct order!
    obtain ⟨x, z₁, z₂, hx₁, hwp1, hwp2, hβ1, hβ2⟩ :=
      two_simultaneous_nonlinear_curves_const_h_surjective v p hHensel hHenselRoot hNontriv
        hedge1' hedge2' hc₁_ne hc₂_ne
        (by rw [hc₁_val, add_zero]; exact div_neg_of_neg_of_pos hedge1'.2.2.2.1 hp_pos)
        (by rw [hc₁_val, neg_zero, max_self, add_zero]; linarith)
        (by rw [hc₁_val, hc₂_val, neg_zero, max_self, add_zero, add_zero]; exact div_neg_of_neg_of_pos (by linarith) hp_pos)
        α₁ α₂ β₁ β₂
    exact ⟨x, z₁, z₂, hasValGt_mono v hr₁_gt.le hx₁, hwp1, hwp2, hβ1, hβ2⟩

omit [CharP L p] in
/-- Sharp `1/p` lower bound on `z` from `wp p z`: if `0 < M` and `HasValGe v (wp p z) (-p * M)`,
then `HasValGe v z (-M)`. -/
lemma hasValGe_of_wp_hasValGe_div_p {z : L} {M : ℝ} (hM : 0 < M)
    (hwp : HasValGe v (wp p z) (-(p : ℝ) * M)) : HasValGe v z (-M) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  by_cases hz : z = 0
  · exact Or.inl hz
  · right; by_contra hlt; push Not at hlt
    have hz_neg : addVal v z < 0 := by linarith
    have hpow_lt : addVal v (z ^ p) < addVal v (-z) := by
      rw [addVal_neg, addVal_pow v hz p]; nlinarith
    have ⟨hne, hval⟩ := addVal_add_eq_left v (pow_ne_zero p hz) (neg_ne_zero.mpr hz) hpow_lt
    have heq : wp p z = z ^ p + (-z) := by unfold wp; ring
    rw [heq] at hwp
    rcases hwp with h0 | hge
    · exact hne h0
    · rw [hval, addVal_pow v hz p] at hge; nlinarith

/-- Strict dominance shell for any nonzero polynomial `h : Polynomial L` on `(r, r + ε)`. -/
lemma exists_poly_dom_shell_strict {h : Polynomial L} (hh : h ≠ 0) (r : ℝ) :
    ∃ (s : ℕ) (ε_h : ℝ),
      h.coeff s ≠ 0 ∧ 0 < ε_h ∧
      (∀ j : ℕ, HasValGe v (h.coeff j) (addVal v (h.coeff s) + (s : ℝ) * r - (j : ℝ) * r)) ∧
      ∀ Z₀ : L, Z₀ ≠ 0 → r < addVal v Z₀ → addVal v Z₀ < r + ε_h →
        h.eval Z₀ ≠ 0 ∧
        addVal v (h.eval Z₀) = addVal v (h.coeff s) + (s : ℝ) * addVal v Z₀ ∧
        (∀ j : ℕ, HasValGe v (h.coeff j * Z₀ ^ j) (addVal v (h.coeff s) + (s : ℝ) * addVal v Z₀)) := by
  classical
  have hS_ne : h.support.Nonempty := Polynomial.support_nonempty.mpr hh
  let ν : ℝ := h.support.inf' hS_ne (fun j => addVal v (h.coeff j) + (j : ℝ) * r)
  let F : Finset ℕ := h.support.filter (fun j => addVal v (h.coeff j) + (j : ℝ) * r = ν)
  have hF_ne : F.Nonempty := by
    obtain ⟨j, hjS, hjeq⟩ := Finset.exists_mem_eq_inf' hS_ne (fun j => addVal v (h.coeff j) + (j : ℝ) * r)
    exact ⟨j, Finset.mem_filter.mpr ⟨hjS, hjeq.symm⟩⟩
  -- Pick the SMALLEST degree `s` on the minimal face `F` (so for `r₀ > r`, `s` strictly dominates all `j ≠ s`!).
  let s : ℕ := F.min' hF_ne
  have hs_memF : s ∈ F := Finset.min'_mem F hF_ne
  have ⟨hs_supp, hs_eq⟩ := Finset.mem_filter.mp hs_memF
  have hs_ne : h.coeff s ≠ 0 := Polynomial.mem_support_iff.mp hs_supp
  have hge_all : ∀ j : ℕ, HasValGe v (h.coeff j) (addVal v (h.coeff s) + (s : ℝ) * r - (j : ℝ) * r) := by
    intro j
    by_cases hj : h.coeff j = 0
    · exact Or.inl hj
    · right
      have hle : ν ≤ addVal v (h.coeff j) + (j : ℝ) * r := Finset.inf'_le _ (Polynomial.mem_support_iff.mpr hj)
      linarith
  let Lset : Finset ℕ := h.support.filter (fun j => j < s)
  have hex_ε : ∃ ε_h : ℝ, 0 < ε_h ∧
      ∀ j ∈ Lset, ((s : ℝ) - (j : ℝ)) * ε_h < (addVal v (h.coeff j) + (j : ℝ) * r) - ν := by
    by_cases hL : Lset = ∅
    · exact ⟨1, one_pos, fun j hj => by rw [hL] at hj; simp at hj⟩
    · have hL_ne : Lset.Nonempty := Finset.nonempty_iff_ne_empty.mpr hL
      let δ_min : ℝ := Lset.inf' hL_ne (fun j =>
        ((addVal v (h.coeff j) + (j : ℝ) * r) - ν) / ((s : ℝ) - (j : ℝ)))
      have hδ_pos : 0 < δ_min := by
        rw [Finset.lt_inf'_iff]; intro j hj
        have ⟨hjS, hjlt⟩ := Finset.mem_filter.mp hj
        have hle : ν ≤ addVal v (h.coeff j) + (j : ℝ) * r := Finset.inf'_le _ hjS
        have hne_ν : addVal v (h.coeff j) + (j : ℝ) * r ≠ ν := by
          intro heq
          have hjF : j ∈ F := Finset.mem_filter.mpr ⟨hjS, heq⟩
          have : s ≤ j := Finset.min'_le F j hjF
          omega
        have hdj : (0 : ℝ) < (s : ℝ) - (j : ℝ) := by
          have : (j : ℝ) < (s : ℝ) := by exact_mod_cast hjlt
          linarith
        exact div_pos (by linarith [lt_of_le_of_ne hle hne_ν.symm]) hdj
      refine ⟨δ_min / 2, by linarith, fun j hj => ?_⟩
      have ⟨_, hjlt⟩ := Finset.mem_filter.mp hj
      have hdj : (0 : ℝ) < (s : ℝ) - (j : ℝ) := by
        have : (j : ℝ) < (s : ℝ) := by exact_mod_cast hjlt
        linarith
      have hle2 : δ_min ≤ ((addVal v (h.coeff j) + (j : ℝ) * r) - ν) / ((s : ℝ) - (j : ℝ)) := Finset.inf'_le _ hj
      have hlt : δ_min / 2 < ((addVal v (h.coeff j) + (j : ℝ) * r) - ν) / ((s : ℝ) - (j : ℝ)) :=
        by linarith only [hδ_pos, hle2]
      have hmul := (lt_div_iff₀ hdj).mp hlt
      linarith only [hmul]
  obtain ⟨ε_h, hε_h, hε_lt⟩ := hex_ε
  refine ⟨s, ε_h, hs_ne, hε_h, hge_all, fun Z₀ hZ₀ hr_gt hr_lt => ?_⟩
  have hterm_gt : ∀ j ∈ h.support.erase s,
      HasValGt v (h.coeff j * Z₀ ^ j) (addVal v (h.coeff s) + (s : ℝ) * addVal v Z₀) := by
    intro j hj
    have ⟨hjs, hjS⟩ := Finset.mem_erase.mp hj
    have hj_ne : h.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hjS
    right
    rw [addVal_mul v hj_ne (pow_ne_zero j hZ₀), addVal_pow v hZ₀ j]
    rcases lt_or_gt_of_ne hjs with hjlt | hjgt
    · have h1 := hε_lt j (Finset.mem_filter.mpr ⟨hjS, hjlt⟩)
      have hdj : (0 : ℝ) < (s : ℝ) - (j : ℝ) := by
        have : (j : ℝ) < (s : ℝ) := by exact_mod_cast hjlt
        linarith
      have hmul : ((s : ℝ) - (j : ℝ)) * (addVal v Z₀ - r) < ((s : ℝ) - (j : ℝ)) * ε_h :=
        mul_lt_mul_of_pos_left (by linarith) hdj
      linarith
    · have hge := (hge_all j).resolve_left hj_ne
      have hdj : (0 : ℝ) < (j : ℝ) - (s : ℝ) := by
        have : (s : ℝ) < (j : ℝ) := by exact_mod_cast hjgt
        linarith
      have hmul : 0 < ((j : ℝ) - (s : ℝ)) * (addVal v Z₀ - r) := mul_pos hdj (by linarith)
      linarith
  have hlead_ne : h.coeff s * Z₀ ^ s ≠ 0 := mul_ne_zero hs_ne (pow_ne_zero s hZ₀)
  have hlead_val : addVal v (h.coeff s * Z₀ ^ s) = addVal v (h.coeff s) + (s : ℝ) * addVal v Z₀ := by
    rw [addVal_mul v hs_ne (pow_ne_zero s hZ₀), addVal_pow v hZ₀ s]
  have hev_split : h.eval Z₀ = h.coeff s * Z₀ ^ s + ∑ j ∈ h.support.erase s, h.coeff j * Z₀ ^ j := by
    rw [Polynomial.eval_eq_sum]; unfold Polynomial.sum
    exact (Finset.add_sum_erase _ _ hs_supp).symm
  have hrest_gt : HasValGt v (∑ j ∈ h.support.erase s, h.coeff j * Z₀ ^ j) (addVal v (h.coeff s * Z₀ ^ s)) := by
    rw [hlead_val]
    exact hasValGt_sum v (h.support.erase s) (fun j => h.coeff j * Z₀ ^ j)
      (addVal v (h.coeff s) + (s : ℝ) * addVal v Z₀) hterm_gt
  have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hlead_ne hrest_gt
  rw [← hev_split] at hne hval
  refine ⟨hne, hval.trans hlead_val, fun j => ?_⟩
  by_cases hjs : j = s
  · subst hjs; exact Or.inr (le_of_eq hlead_val.symm)
  · by_cases hj0 : h.coeff j = 0
    · rw [hj0, zero_mul]; exact hasValGe_zero v _
    · exact hasValGt_imp_hasValGe v (hterm_gt j (Finset.mem_erase.mpr ⟨hjs, Polynomial.mem_support_iff.mpr hj0⟩))

/-- Direct Target-2A corollary for Step 2 of Theorem 2B-3:
If `G` is uncollapsed at `ρ` with `G.eval x_s = 0` and `h.eval x_s ∉ wp(L)`, then for EVERY
arbitrary `f₃ : Polynomial L` and EVERY `β : L`, `wp p z = G.eval x ∧ ASEq p (z * h.eval x + f₃.eval x) β`
is solvable on `B°(x_s, ρ)`! -/
lemma heisenberg_uncollapsed_zero_eval_not_inWP_surjective [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHenselRoot : HasHenselSimpleRoot v)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {G h : Polynomial L} (f₃ : Polynomial L) {x_s : L} {ρ : ℝ}
    (huncol : ¬ IsCollapsedAt v p (shiftPoly G x_s) ρ)
    (hG0 : G.eval x_s = 0) (hh_notwp : ¬ InWP p (h.eval x_s))
    (β : L) :
    ∃ x z : L, HasValGt v (x - x_s) ρ ∧ wp p z = G.eval x ∧
      ASEq p (z * h.eval x + f₃.eval x) β := by
  by_cases hres : ∃ c : ZMod p, IsCollapsedAt v p (shiftPoly (h - Polynomial.C (zcast p c) * G) x_s) ρ
  · obtain ⟨c, hc_col⟩ := hres
    by_cases hc0 : c = 0
    · subst hc0
      have hcol_h : IsCollapsedAt v p (shiftPoly h x_s) ρ := by simpa using hc_col
      obtain ⟨x, z, hx, hwp, hrow⟩ := heisenberg_const_f2_not_inWP_arbitrary_f3_surjective v p
        hHensel hHenselRoot hNontriv f₃ huncol hcol_h hh_notwp 0 β
      exact ⟨x, z, hx, by simpa using hwp, hrow⟩
    · by_cases hp2 : p = 2
      · have hc1 : c = 1 := by
          subst hp2; fin_cases c
          · exact absurd rfl hc0
          · rfl
        have hcol_diff : IsCollapsedAt v p (shiftPoly (h - G) x_s) ρ := by
          rw [hc1, zcast_one, map_one, one_mul] at hc_col; exact hc_col
        obtain ⟨x, z, hx, hwp, hrow⟩ := heisenberg_char2_f2_eq_f1_arbitrary_f3_surjective v p hp2
          hHensel hHenselRoot hNontriv f₃ huncol hcol_diff 0 β
        exact ⟨x, z, hx, by simpa using hwp, hrow⟩
      · have h2_ne : (2 : ZMod p) ≠ 0 := by
          intro h0
          have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
          have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
          have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
          omega
        let k : ZMod p := c * (2 : ZMod p)⁻¹
        have h2k : (2 : ZMod p) * k = c := by
          dsimp only [k]; rw [mul_comm, mul_assoc, inv_mul_cancel₀ h2_ne, mul_one]
        let h_new : Polynomial L := h - Polynomial.C (zcast p (2 * k)) * (G - Polynomial.C 0)
        let f₃_new : Polynomial L := f₃ - Polynomial.C (zcast p k) * (G - Polynomial.C 0) ^ 2
        have hcol_new : IsCollapsedAt v p (shiftPoly h_new x_s) ρ := by
          have heq : h_new = h - Polynomial.C (zcast p c) * G := by
            dsimp only [h_new]; rw [h2k, map_zero, sub_zero]
          rwa [heq]
        have hnotwp_new : ¬ InWP p (h_new.eval x_s) := by
          have hev : h_new.eval x_s = h.eval x_s := by
            dsimp only [h_new]; simp [hG0]
          rwa [hev]
        obtain ⟨x, z, hx, hwp, hrow⟩ := heisenberg_const_f2_not_inWP_arbitrary_f3_surjective v p
          hHensel hHenselRoot hNontriv f₃_new huncol hcol_new hnotwp_new 0 β
        have hback := (heisenberg_quadratic_z1_equiv p v G h f₃ k x_s ρ 0 β).mpr ⟨x, z, hx, hwp, hrow⟩
        obtain ⟨x', z', hx', hwp', hrow'⟩ := hback
        exact ⟨x', z', hx', by simpa using hwp', hrow'⟩
  · push Not at hres
    obtain ⟨x, z, hx, hwp, hrow⟩ := heisenberg_uncollapsed_f2_not_fp_f1_arbitrary_f3_surjective v p
      hHensel hHenselRoot hNontriv f₃ huncol hres 0 β
    exact ⟨x, z, hx, by simpa using hwp, hrow⟩

private lemma poly_coeff_mul_one {R : Type*} [Semiring R] (f g : Polynomial R) :
    (f * g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  simp

private lemma asReduce_coeff1_Az_mul_H1 [PerfectRing L p]
    {E_fixed H₁ : Polynomial L} {a₁ u₀ Z₀ S₀ c_alpha : L}
    {d₁ e K : ℕ} {γ_dom γ_α γ_S γ_b γ₁ ν₁_r0 M_1 η : ℝ}
    (hd₁ : 1 ≤ d₁) (hnd₁ : ¬ (p ∣ d₁))
    (ha₁_ne : a₁ ≠ 0) (hu₀ : u₀ ≠ 0) (hS₀_ne : S₀ ≠ 0)
    (haeu_val : addVal v (a₁ ^ e * u₀ ^ d₁) = addVal v S₀ / (p : ℝ))
    (hγS_eq : γ_S = -(p - 1 : ℝ) * addVal v S₀ / (p : ℝ))
    (hγS_pos : 0 < γ_S)
    (hγb_eq : γ_b = min (min γ_dom γ_α) γ_S)
    (hγb_pos : 0 < γ_b)
    (hγ₁_eq : γ₁ = min (min γ_dom γ_α) (min γ_S ((p : ℝ) * η)))
    (hγ₁_pos : 0 < γ₁)
    (hM1_eq : M_1 = -(addVal v S₀ / (p : ℝ) + ν₁_r0))
    (hM1_pos : 0 < M_1) (hη_pos : 0 < η) (hη_lt_M1 : η < M_1 / 2)
    (hEf_dom : ∀ j : ℕ, HasValGe v (E_fixed.coeff j) γ_dom)
    (hcα_ge : HasValGe v c_alpha γ_α)
    (hC_gb : HasGaussBound v
      (Polynomial.C c_alpha + ((1 + Polynomial.C (u₀⁻¹ ^ p) * Polynomial.X ^ p) ^ d₁ - 1) -
        Polynomial.C (S₀⁻¹ * a₁ ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d₁)
      (addVal v u₀ + η) γ₁)
    (hH1_ne : H₁.eval Z₀ ≠ 0)
    (hH1_val : addVal v (H₁.eval Z₀) = ν₁_r0)
    (hH1_dom : ∀ j : ℕ, HasValGe v (H₁.coeff j * Z₀ ^ j) ν₁_r0) :
    let C_delta : Polynomial L :=
      Polynomial.C c_alpha + ((1 + Polynomial.C (u₀⁻¹ ^ p) * Polynomial.X ^ p) ^ d₁ - 1) -
      Polynomial.C (S₀⁻¹ * a₁ ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d₁
    let W_K := chordNewtonPoly d₁ E_fixed C_delta K
    let Z_K := Polynomial.C Z₀ * W_K
    let A_z := Polynomial.C (a₁ ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d₁
    (asReduce p (A_z * H₁.comp Z_K)).coeff 1 ≠ 0 ∧
    addVal v ((asReduce p (A_z * H₁.comp Z_K)).coeff 1) = -M_1 - addVal v u₀ := by
  intro C_delta W_K Z_K A_z
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hd₁_ne : (d₁ : L) ≠ 0 := fun hz => hnd₁ ((CharP.cast_eq_zero_iff L p d₁).mp hz)
  have hval1 : (e : ℝ) * addVal v a₁ + (d₁ : ℝ) * addVal v u₀ = addVal v S₀ / (p : ℝ) := by
    rw [← haeu_val, addVal_mul v (pow_ne_zero e ha₁_ne) (pow_ne_zero d₁ hu₀),
      addVal_pow v ha₁_ne e, addVal_pow v hu₀ d₁]
  have hEf1 : ∀ j : ℕ, HasValGe v (E_fixed.coeff j) γ₁ := fun j =>
    CoupledAS.hasValGe_mono v (by rw [hγ₁_eq]; exact le_trans (min_le_left _ _) (min_le_left _ _)) (hEf_dom j)
  have hU_gb := chordNewtonPoly_sub_one_gaussBound v p hnd₁ hγ₁_pos hEf1 hC_gb K
  have hW_gb0 : HasGaussBound v W_K (addVal v u₀ + η) 0 := by
    have h1 : W_K = 1 + (W_K - 1) := by ring
    rw [h1]
    exact hasGaussBound_add v (by simpa using hasGaussBound_C v (Or.inr (le_of_eq (addVal_one v).symm)))
      (hasGaussBound_mono v hγ₁_pos.le hU_gb)
  have hH1_comp_gb : HasGaussBound v (H₁.comp Z_K) (addVal v u₀ + η) ν₁_r0 := by
    have hEq : H₁.comp Z_K = ∑ j ∈ H₁.support, Polynomial.C (H₁.coeff j * Z₀ ^ j) * W_K ^ j := by
      conv_lhs => rw [H₁.as_sum_support, Polynomial.sum_comp]
      apply Finset.sum_congr rfl; intro j _
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul]
    rw [hEq]; apply hasGaussBound_sum; intro j _
    have hm := hasGaussBound_C_mul v (hH1_dom j) (hasGaussBound_pow v hW_gb0 j)
    simpa using hm
  have huX : HasGaussBound v (Polynomial.C u₀ + Polynomial.X) (addVal v u₀ + η) (addVal v u₀) :=
    hasGaussBound_add v (hasGaussBound_C v (Or.inr le_rfl))
      (hasGaussBound_mono v (by linarith only [hη_pos]) (hasGaussBound_X v (addVal v u₀ + η)))
  have hAz_gb : HasGaussBound v A_z (addVal v u₀ + η) (addVal v S₀ / (p : ℝ)) := by
    have hm := hasGaussBound_C_mul v (Or.inr (le_of_eq (addVal_pow v ha₁_ne e).symm)) (hasGaussBound_pow v huX d₁)
    exact hasGaussBound_mono v (by linarith only [hval1]) hm
  have hprod_gb : HasGaussBound v (A_z * H₁.comp Z_K) (addVal v u₀ + η) (-M_1) := by
    have hm := hasGaussBound_mul v hAz_gb hH1_comp_gb
    exact hasGaussBound_mono v (by linarith only [hM1_eq]) hm
  have hA_gb0 : HasGaussBound v (Polynomial.C (S₀⁻¹ * a₁ ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d₁)
      (addVal v u₀) γ_S := by
    have huX0 : HasGaussBound v (Polynomial.C u₀ + Polynomial.X) (addVal v u₀) (addVal v u₀) :=
      hasGaussBound_add v (hasGaussBound_C v (Or.inr le_rfl)) (hasGaussBound_X v (addVal v u₀))
    have hm := hasGaussBound_C_mul v
      (CoupledAS.hasValGe_mul v (Or.inr (le_of_eq (CoupledAS.addVal_inv v hS₀_ne).symm))
        (Or.inr (le_of_eq (addVal_pow v ha₁_ne e).symm))) (hasGaussBound_pow v huX0 d₁)
    have hγS_rew : γ_S = -addVal v S₀ + addVal v S₀ / (p : ℝ) := by
      rw [hγS_eq]; have : -(↑p - 1 : ℝ) * addVal v S₀ = -((p : ℝ) * addVal v S₀) + addVal v S₀ := by ring
      rw [this, add_div, neg_div, mul_div_cancel_left₀ _ hp_pos.ne']
    exact hasGaussBound_mono v (by linarith only [hval1, hγS_rew]) hm
  have hPpow_lt : ∀ n : ℕ, n < p → ((1 + Polynomial.C (u₀⁻¹ ^ p) * Polynomial.X ^ p) ^ d₁ - 1).coeff n = 0 := by
    intro n hn
    have h1 : ((1 + Polynomial.C (u₀⁻¹ ^ p) * Polynomial.X ^ p) ^ d₁ - 1) =
        ∑ r ∈ (Finset.range (d₁ + 1)).erase 0, (Polynomial.C (u₀⁻¹ ^ p) * Polynomial.X ^ p) ^ r *
          (Nat.choose d₁ r : Polynomial L) := one_add_pow_sub_one' _ d₁
    rw [h1, coeff_finset_sum]; apply Finset.sum_eq_zero; intro r hr
    have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (Finset.mem_erase.mp hr).1
    rw [mul_pow, ← Polynomial.C_pow, ← pow_mul, ← pow_mul, mul_comm p r, ← Polynomial.C_eq_natCast,
      mul_assoc, mul_comm (Polynomial.X ^ (r * p)), ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr (by intro heq; have : p ≤ r * p := Nat.le_mul_of_pos_left p hr1; omega), mul_zero]
  have hC0 : HasValGe v (C_delta.coeff 0) γ_b := by
    dsimp only [C_delta]
    rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_zero,
      hPpow_lt 0 (Fact.out : p.Prime).pos, add_zero]
    have hA0 := hA_gb0 0; rw [Nat.cast_zero, zero_mul, sub_zero] at hA0
    rw [hγb_eq]
    exact CoupledAS.hasValGe_sub v (CoupledAS.hasValGe_mono v (le_trans (min_le_left _ _) (min_le_right _ _)) hcα_ge)
      (CoupledAS.hasValGe_mono v (min_le_right _ _) hA0)
  have hC1 : HasValGe v (C_delta.coeff 1) (γ_S - addVal v u₀) := by
    dsimp only [C_delta]
    rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C, ite_eq_right_iff.mpr (by omega),
      hPpow_lt 1 (Fact.out : p.Prime).one_lt, zero_add, zero_sub]
    have hA1 := hA_gb0 1; push_cast at hA1; rw [one_mul] at hA1
    exact CoupledAS.hasValGe_neg v hA1
  have hEf_b : ∀ j : ℕ, HasValGe v (E_fixed.coeff j) γ_b := fun j =>
    CoupledAS.hasValGe_mono v (by rw [hγb_eq]; exact le_trans (min_le_left _ _) (min_le_left _ _)) (hEf_dom j)
  have ⟨hU0, hU1⟩ := (chordNewtonPoly_coeff01_general v p hd₁ hnd₁ hγb_pos hEf_b hC0 hC1).1 K
  have hW0_ge0 : HasValGe v (W_K.coeff 0) 0 := by
    have h1 : W_K.coeff 0 = 1 + (W_K - 1).coeff 0 := by simp
    rw [h1]; exact CoupledAS.hasValGe_add v (Or.inr (le_of_eq (addVal_one v).symm)) (CoupledAS.hasValGe_mono v hγb_pos.le hU0)
  have hW0_diff : HasValGe v (W_K.coeff 0 - 1) γ_b := by
    have h1 : W_K.coeff 0 - 1 = (W_K - 1).coeff 0 := by simp
    rwa [h1]
  have hH1_c0 : (H₁.comp Z_K).coeff 0 ≠ 0 ∧ addVal v ((H₁.comp Z_K).coeff 0) = ν₁_r0 := by
    have hev0 : (H₁.comp Z_K).coeff 0 = H₁.eval (Z₀ * W_K.coeff 0) := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.coeff_zero_eq_eval_zero]
    rw [hev0]
    have hdiff := hasValGe_eval_scale_sub' v H₁ Z₀ ν₁_r0 hH1_dom hW0_ge0
      (Or.inr (le_of_eq (addVal_one v).symm)) hW0_diff
    have hrew : H₁.eval (Z₀ * W_K.coeff 0) = H₁.eval Z₀ + (H₁.eval (Z₀ * W_K.coeff 0) - H₁.eval (Z₀ * 1)) := by
      rw [mul_one]; ring
    rw [hrew]
    have hgt : HasValGt v (H₁.eval (Z₀ * W_K.coeff 0) - H₁.eval (Z₀ * 1)) (addVal v (H₁.eval Z₀)) := by
      rw [hH1_val]; exact hasValGe_imp_hasValGt v (by linarith only [hγb_pos]) hdiff
    have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hH1_ne hgt
    exact ⟨hne, hval.trans hH1_val⟩
  have hWpow1 : ∀ k : ℕ, HasValGe v ((W_K ^ k).coeff 1) (γ_S - addVal v u₀) ∧ HasValGe v ((W_K ^ k).coeff 0) 0 := by
    intro k; induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [pow_zero, Polynomial.coeff_one]; exact hasValGe_zero v _
      · rw [pow_zero, Polynomial.coeff_one]; simp only [↓reduceIte]; exact Or.inr (le_of_eq (addVal_one v).symm)
    | succ k ih =>
      rw [pow_succ]
      refine ⟨?_, ?_⟩
      · rw [poly_coeff_mul_one]
        have hW1_ge : HasValGe v (W_K.coeff 1) (γ_S - addVal v u₀) := by
          have h1 : W_K.coeff 1 = (W_K - 1).coeff 1 := by simp [Polynomial.coeff_one]
          rwa [h1]
        exact CoupledAS.hasValGe_add v
          (CoupledAS.hasValGe_mono v (by ring_nf; exact le_rfl) (CoupledAS.hasValGe_mul v ih.2 hW1_ge))
          (CoupledAS.hasValGe_mono v (by ring_nf; exact le_rfl) (CoupledAS.hasValGe_mul v ih.1 hW0_ge0))
      · rw [Polynomial.mul_coeff_zero]
        exact CoupledAS.hasValGe_mono v (by ring_nf; exact le_rfl) (CoupledAS.hasValGe_mul v ih.2 hW0_ge0)
  have hH1_c1 : HasValGe v ((H₁.comp Z_K).coeff 1) (ν₁_r0 + γ_S - addVal v u₀) := by
    have hEq : H₁.comp Z_K = ∑ j ∈ H₁.support, Polynomial.C (H₁.coeff j * Z₀ ^ j) * W_K ^ j := by
      conv_lhs => rw [H₁.as_sum_support, Polynomial.sum_comp]
      apply Finset.sum_congr rfl; intro j _
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul]
    rw [hEq, coeff_finset_sum]; apply hasValGe_sum; intro j _
    rw [Polynomial.coeff_C_mul]
    have hm := CoupledAS.hasValGe_mul v (hH1_dom j) (hWpow1 j).1
    exact CoupledAS.hasValGe_mono v (by ring_nf; exact le_rfl) hm
  have hAz_c0 : HasValGe v (A_z.coeff 0) (addVal v S₀ / (p : ℝ)) := by
    have h0 := hAz_gb 0; simpa using h0
  have hAz_c1 : A_z.coeff 1 = (d₁ : L) * a₁ ^ e * u₀ ^ (d₁ - 1) := by
    dsimp only [A_z]
    rw [Polynomial.coeff_C_mul, coeff_C_add_X_pow u₀ d₁ 1,
      ite_eq_left_iff.mpr (fun h => absurd hd₁ h), Nat.choose_one_right]; ring
  have hAz_c1_ne : A_z.coeff 1 ≠ 0 := by
    rw [hAz_c1]; exact mul_ne_zero (mul_ne_zero hd₁_ne (pow_ne_zero e ha₁_ne)) (pow_ne_zero (d₁ - 1) hu₀)
  have hAz_c1_val : addVal v (A_z.coeff 1) = addVal v S₀ / (p : ℝ) - addVal v u₀ := by
    rw [hAz_c1, addVal_mul v (mul_ne_zero hd₁_ne (pow_ne_zero e ha₁_ne)) (pow_ne_zero (d₁ - 1) hu₀),
      addVal_mul v hd₁_ne (pow_ne_zero e ha₁_ne), addVal_natCast_of_not_dvd v p hnd₁, zero_add,
      addVal_pow v ha₁_ne e, addVal_pow v hu₀ (d₁ - 1), Nat.cast_sub hd₁, Nat.cast_one]
    linarith only [hval1]
  have hprod_c1 : (A_z * H₁.comp Z_K).coeff 1 ≠ 0 ∧
      addVal v ((A_z * H₁.comp Z_K).coeff 1) = -M_1 - addVal v u₀ := by
    rw [poly_coeff_mul_one, add_comm]
    have hlead_ne := mul_ne_zero hAz_c1_ne hH1_c0.1
    have hlead_val : addVal v (A_z.coeff 1 * (H₁.comp Z_K).coeff 0) = -M_1 - addVal v u₀ := by
      rw [addVal_mul v hAz_c1_ne hH1_c0.1, hAz_c1_val, hH1_c0.2]; linarith only [hM1_eq]
    have hrem_gt : HasValGt v (A_z.coeff 0 * (H₁.comp Z_K).coeff 1) (addVal v (A_z.coeff 1 * (H₁.comp Z_K).coeff 0)) := by
      rw [hlead_val]
      have hm := CoupledAS.hasValGe_mul v hAz_c0 hH1_c1
      exact hasValGe_imp_hasValGt v (by linarith only [hM1_eq, hγS_pos]) hm
    have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hlead_ne hrem_gt
    exact ⟨hne, hval.trans hlead_val⟩
  exact asReduce_coeff_one_exact_val_of_gaussBound v p hM1_pos hη_lt_M1 hprod_gb hprod_c1.1 hprod_c1.2

/-- Private Step 1 helper for Theorem 2B-3: exact-shell witness `(r₀, x_s, z₁_s, z₂_s)` for
general nonconstant `h₁` with shallow `α₁` and arbitrary `α₂, β₁`. -/
private lemma two_curves_step1_general_h1 [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHenselRoot : HasHenselSimpleRoot v)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {f₁ g₁ h₁ : Polynomial L} {x₀ : L} {r : ℝ} {d₁ d₂ s₁ : ℕ}
    (hedge1 : HasMinEdgeNonP v p (shiftPoly f₁ x₀) r d₁)
    (hedge2 : HasMinEdgeNonP v p (shiftPoly g₁ x₀) r d₂)
    {ε_h1 ε_lim : ℝ} (hε_h1 : 0 < ε_h1) (hε_lim : 0 < ε_lim)
    (hε_h1_spec : ∀ Z₀ : L, Z₀ ≠ 0 → r < addVal v Z₀ → addVal v Z₀ < r + ε_h1 →
      (shiftPoly h₁ x₀).eval Z₀ ≠ 0 ∧
      addVal v ((shiftPoly h₁ x₀).eval Z₀) = addVal v ((shiftPoly h₁ x₀).coeff s₁) + (s₁ : ℝ) * addVal v Z₀ ∧
      (∀ j : ℕ, HasValGe v ((shiftPoly h₁ x₀).coeff j * Z₀ ^ j)
        (addVal v ((shiftPoly h₁ x₀).coeff s₁) + (s₁ : ℝ) * addVal v Z₀)))
    (hsuper1_r : (addVal v ((shiftPoly f₁ x₀).coeff d₁) + (d₁ : ℝ) * r) / (p : ℝ) +
      (addVal v ((shiftPoly h₁ x₀).coeff s₁) + (s₁ : ℝ) * r) < 0)
    (hfreeze_r : (addVal v ((shiftPoly g₁ x₀).coeff d₂) + (d₂ : ℝ) * r) -
      (addVal v ((shiftPoly f₁ x₀).coeff d₁) + (d₁ : ℝ) * r) +
      max 0 (-(addVal v ((shiftPoly h₁ x₀).coeff s₁) + (s₁ : ℝ) * r)) < 0)
    {α₁ : L}
    (hα₁_shallow : HasValGt v (α₁ - f₁.eval x₀) (addVal v ((shiftPoly f₁ x₀).coeff d₁) + (d₁ : ℝ) * r))
    (α₂ β₁ : L) :
    ∃ (r₀ : ℝ) (x_s z₁_s z₂_s : L) (γ₂ : ℝ),
      r < r₀ ∧ r₀ < r + ε_lim ∧ r₀ < r + ε_h1 ∧
      HasValGt v (x_s - x₀) r ∧ x_s - x₀ ≠ 0 ∧ addVal v (x_s - x₀) = r₀ ∧
      addVal v ((shiftPoly f₁ x₀).coeff d₁) + (d₁ : ℝ) * r₀ < 0 ∧
      addVal v ((shiftPoly g₁ x₀).coeff d₂) + (d₂ : ℝ) * r₀ < 0 ∧
      (addVal v ((shiftPoly g₁ x₀).coeff d₂) + (d₂ : ℝ) * r₀) -
        (addVal v ((shiftPoly f₁ x₀).coeff d₁) + (d₁ : ℝ) * r₀) +
        max 0 (-(addVal v ((shiftPoly h₁ x₀).coeff s₁) + (s₁ : ℝ) * r₀)) < 0 ∧
      (∀ j : ℕ, 1 ≤ j → HasValGe v ((shiftPoly f₁ x₀).coeff j)
        (addVal v ((shiftPoly f₁ x₀).coeff d₁) + (d₁ : ℝ) * r₀ - (j : ℝ) * r₀)) ∧
      0 < γ₂ ∧
      (∀ j : ℕ, 1 ≤ j → j ≠ d₂ → HasValGe v ((shiftPoly g₁ x₀).coeff j)
        (addVal v ((shiftPoly g₁ x₀).coeff d₂) + (d₂ : ℝ) * r₀ - (j : ℝ) * r₀ + γ₂)) ∧
      HasValGe v z₁_s ((addVal v ((shiftPoly f₁ x₀).coeff d₁) + (d₁ : ℝ) * r₀) / (p : ℝ)) ∧
      wp p z₁_s = f₁.eval x_s - α₁ ∧
      ASEq p (z₁_s * h₁.eval x_s) β₁ ∧
      wp p z₂_s = g₁.eval x_s - α₂ := by
  classical
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith only [hp2]
  set F₁ := shiftPoly f₁ x₀
  set G₁ := shiftPoly g₁ x₀
  set H₁ := shiftPoly h₁ x₀
  set a₁ := F₁.coeff d₁
  set b₂ := G₁.coeff d₂
  have ⟨hd₁, hnd₁, ha₁_ne, _, _, _⟩ := hedge1
  have ⟨hd₂, hnd₂, hb₂_ne, _, _, _⟩ := hedge2
  have hd₁_ne : (d₁ : L) ≠ 0 := fun hz => hnd₁ ((CharP.cast_eq_zero_iff L p d₁).mp hz)
  obtain ⟨ε₁, hε₁_pos, hε₁_spec⟩ := exists_strict_dom_eps_of_minEdge v p hedge1
  obtain ⟨ε₂, hε₂_pos, hε₂_spec⟩ := exists_strict_dom_eps_of_minEdge v p hedge2
  set μ₁ := addVal v a₁ + (d₁ : ℝ) * r
  set μ₂ := addVal v b₂ + (d₂ : ℝ) * r
  set ν₁ := addVal v (H₁.coeff s₁) + (s₁ : ℝ) * r
  have hd1_pos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast (by omega : 0 < d₁)
  have hd2_pos : (0 : ℝ) < (d₂ : ℝ) := by exact_mod_cast (by omega : 0 < d₂)
  have hs1_nn : (0 : ℝ) ≤ (s₁ : ℝ) := Nat.cast_nonneg s₁
  have hex_εα : ∃ εα : ℝ, 0 < εα ∧ HasValGt v (α₁ - F₁.coeff 0) (μ₁ + (d₁ : ℝ) * εα) := by
    have h0 : F₁.coeff 0 = f₁.eval x₀ := by rw [Polynomial.coeff_zero_eq_eval_zero, shiftPoly_eval, add_zero]
    rw [h0]; rcases hα₁_shallow with hz | hgt
    · exact ⟨1, one_pos, Or.inl hz⟩
    · refine ⟨(addVal v (α₁ - f₁.eval x₀) - μ₁) / (2 * (d₁ : ℝ)), div_pos (by linarith only [hgt]) (by linarith only [hd1_pos]), Or.inr ?_⟩
      have h1 : (d₁ : ℝ) * ((addVal v (α₁ - f₁.eval x₀) - μ₁) / (2 * (d₁ : ℝ))) = (addVal v (α₁ - f₁.eval x₀) - μ₁) / 2 := by field_simp
      linarith only [h1, hgt]
  obtain ⟨εα, hεα_pos, hα_gap⟩ := hex_εα
  let slope1 : ℝ := (d₁ : ℝ) / (p : ℝ) + (s₁ : ℝ) + 1
  let slopeF : ℝ := (d₁ : ℝ) + (d₂ : ℝ) + (s₁ : ℝ) + 1
  have hslope1_pos : 0 < slope1 := by dsimp only [slope1]; have := div_pos hd1_pos hp_pos; linarith only [this, hs1_nn]
  have hslopeF_pos : 0 < slopeF := by dsimp only [slopeF]; linarith only [hd1_pos, hd2_pos, hs1_nn]
  have hε_s1 : 0 < (-(μ₁ / (p : ℝ) + ν₁)) / (2 * slope1) := div_pos (by linarith only [hsuper1_r]) (by linarith only [hslope1_pos])
  have hε_f : 0 < (-(μ₂ - μ₁ + max 0 (-ν₁))) / (2 * slopeF) := div_pos (by linarith only [hfreeze_r]) (by linarith only [hslopeF_pos])
  let ε : ℝ := min (min (min ε₁ ε₂) (min ε_h1 ε_lim))
    (min εα (min ((-(μ₁ / (p : ℝ) + ν₁)) / (2 * slope1)) ((-(μ₂ - μ₁ + max 0 (-ν₁))) / (2 * slopeF))))
  have hε_pos : 0 < ε := lt_min (lt_min (lt_min hε₁_pos hε₂_pos) (lt_min hε_h1 hε_lim))
    (lt_min hεα_pos (lt_min hε_s1 hε_f))
  obtain ⟨e, m, _, hpem⟩ := exists_coprime_pe_eq_one_add_md p hd₁ hnd₁
  obtain ⟨u₀, hu₀, hu₀_lo, hu₀_hi⟩ :=
    exists_addVal_between v p hNontriv
      (div_lt_div_of_pos_right (by linarith only [hε_pos] : r - (m : ℝ) * addVal v a₁ < r + ε - (m : ℝ) * addVal v a₁) hp_pos)
  set Z₀ : L := a₁ ^ m * u₀ ^ p
  have hZ₀_ne : Z₀ ≠ 0 := mul_ne_zero (pow_ne_zero m ha₁_ne) (pow_ne_zero p hu₀)
  have hZ₀_val : addVal v Z₀ = (m : ℝ) * addVal v a₁ + (p : ℝ) * addVal v u₀ := by
    dsimp only [Z₀]; rw [addVal_mul v (pow_ne_zero m ha₁_ne) (pow_ne_zero p hu₀),
      addVal_pow v ha₁_ne m, addVal_pow v hu₀ p]
  set r₀ : ℝ := addVal v Z₀
  have hr₀_gt : r < r₀ := by
    have h1 := (div_lt_iff₀ hp_pos).mp hu₀_lo; rw [hZ₀_val]; linarith only [h1]
  have hr₀_lt : r₀ < r + ε := by
    have h1 := (lt_div_iff₀ hp_pos).mp hu₀_hi; rw [hZ₀_val]; linarith only [h1]
  have hε_le1 : ε ≤ ε₁ := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hε_le2 : ε ≤ ε₂ := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hε_leh1 : ε ≤ ε_h1 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_lelim : ε ≤ ε_lim := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hε_leα : ε ≤ εα := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε_les1 : ε ≤ (-(μ₁ / (p : ℝ) + ν₁)) / (2 * slope1) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_lef : ε ≤ (-(μ₂ - μ₁ + max 0 (-ν₁))) / (2 * slopeF) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨hS₀_neg', γ_dom, hγ_dom, hdom1⟩ := hε₁_spec r₀ hr₀_gt (by linarith only [hr₀_lt, hε_le1])
  obtain ⟨hμ₂_r0_neg, γ₂, hγ₂, hdom2_raw⟩ := hε₂_spec r₀ hr₀_gt (by linarith only [hr₀_lt, hε_le2])
  obtain ⟨hH1_ne, hH1_val, hH1_dom⟩ := hε_h1_spec Z₀ hZ₀_ne hr₀_gt (by linarith only [hr₀_lt, hε_leh1])
  set S₀ : L := a₁ * Z₀ ^ d₁
  have hS₀_ne : S₀ ≠ 0 := mul_ne_zero ha₁_ne (pow_ne_zero d₁ hZ₀_ne)
  have hS₀_val : addVal v S₀ = addVal v a₁ + (d₁ : ℝ) * r₀ := by
    dsimp only [S₀, r₀]; rw [addVal_mul v ha₁_ne (pow_ne_zero d₁ hZ₀_ne), addVal_pow v hZ₀_ne d₁]
  have hS₀_neg : addVal v S₀ < 0 := by rwa [hS₀_val]
  have hS₀_pow : S₀ = (a₁ ^ e * u₀ ^ d₁) ^ p := by
    dsimp only [S₀, Z₀]
    rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_succ', mul_pow, ← pow_mul, ← pow_mul,
      show m * d₁ + 1 = p * e by omega, mul_comm d₁ p, mul_comm e p]
  have haeu_val : addVal v (a₁ ^ e * u₀ ^ d₁) = addVal v S₀ / (p : ℝ) := by
    have hne : a₁ ^ e * u₀ ^ d₁ ≠ 0 := mul_ne_zero (pow_ne_zero e ha₁_ne) (pow_ne_zero d₁ hu₀)
    have hh := congrArg (addVal v) hS₀_pow; rw [addVal_pow v hne p] at hh
    exact eq_div_of_mul_eq hp_pos.ne' (by linarith only [hh])
  set ν₁_r0 : ℝ := addVal v (H₁.coeff s₁) + (s₁ : ℝ) * r₀
  set μ₂_r0 : ℝ := addVal v b₂ + (d₂ : ℝ) * r₀
  have hrr0_pos : 0 < r₀ - r := by linarith only [hr₀_gt]
  have hsuper1_r0 : addVal v S₀ / (p : ℝ) + ν₁_r0 < 0 := by
    have h1 : addVal v S₀ / (p : ℝ) + ν₁_r0 = (μ₁ / (p : ℝ) + ν₁) + ((d₁ : ℝ) / (p : ℝ) + (s₁ : ℝ)) * (r₀ - r) := by
      rw [hS₀_val]; dsimp only [ν₁_r0, μ₁, ν₁]; ring
    have h2 : ((d₁ : ℝ) / (p : ℝ) + (s₁ : ℝ)) * (r₀ - r) ≤ slope1 * (r₀ - r) :=
      mul_le_mul_of_nonneg_right (by dsimp only [slope1]; linarith) hrr0_pos.le
    have h3 : slope1 * (r₀ - r) < slope1 * ((-(μ₁ / (p : ℝ) + ν₁)) / (2 * slope1)) :=
      mul_lt_mul_of_pos_left (by linarith only [hr₀_lt, hε_les1]) hslope1_pos
    have h4 : slope1 * ((-(μ₁ / (p : ℝ) + ν₁)) / (2 * slope1)) = (-(μ₁ / (p : ℝ) + ν₁)) / 2 := by
      have hs : slope1 ≠ 0 := hslope1_pos.ne'
      field_simp
    linarith only [h1, h2, h3, h4, hsuper1_r]
  have hfreeze_r0 : μ₂_r0 - addVal v S₀ + max 0 (-ν₁_r0) < 0 := by
    have hmax_le : max 0 (-ν₁_r0) ≤ max 0 (-ν₁) := by
      have hmul : 0 ≤ (s₁ : ℝ) * (r₀ - r) := mul_nonneg hs1_nn hrr0_pos.le
      have hν_le : ν₁ ≤ ν₁_r0 := by dsimp only [ν₁, ν₁_r0]; linarith only [hmul]
      exact max_le_max le_rfl (by linarith only [hν_le])
    have h1 : μ₂_r0 - addVal v S₀ = (μ₂ - μ₁) + ((d₂ : ℝ) - (d₁ : ℝ)) * (r₀ - r) := by
      rw [hS₀_val]; dsimp only [μ₂_r0, μ₁, μ₂]; ring
    have h2 : ((d₂ : ℝ) - (d₁ : ℝ)) * (r₀ - r) ≤ slopeF * (r₀ - r) :=
      mul_le_mul_of_nonneg_right (by dsimp only [slopeF]; linarith only [hd1_pos, hd2_pos, hs1_nn]) hrr0_pos.le
    have h3 : slopeF * (r₀ - r) < slopeF * ((-(μ₂ - μ₁ + max 0 (-ν₁))) / (2 * slopeF)) :=
      mul_lt_mul_of_pos_left (by linarith only [hr₀_lt, hε_lef]) hslopeF_pos
    have h4 : slopeF * ((-(μ₂ - μ₁ + max 0 (-ν₁))) / (2 * slopeF)) = (-(μ₂ - μ₁ + max 0 (-ν₁))) / 2 := by
      have hs : slopeF ≠ 0 := hslopeF_pos.ne'
      field_simp
    linarith only [h1, h2, h3, h4, hmax_le, hfreeze_r]
  have hμ₂_lt_S₀ : μ₂_r0 < addVal v S₀ := by have h0 : 0 ≤ max 0 (-ν₁_r0) := le_max_left _ _; linarith only [hfreeze_r0, h0]
  let γ_α : ℝ := (d₁ : ℝ) * (r + εα - r₀)
  have hγ_α : 0 < γ_α := mul_pos hd1_pos (by linarith only [hr₀_lt, hε_leα])
  have hresα : HasValGe v (wp p (0 : L) + (α₁ - F₁.coeff 0)) (addVal v S₀ + γ_α) := by
    rw [wp_zero, zero_add]
    have hval : addVal v S₀ + γ_α = μ₁ + (d₁ : ℝ) * εα := by rw [hS₀_val]; dsimp only [γ_α, μ₁]; ring
    rw [hval]; exact hasValGt_imp_hasValGe v hα_gap
  set M_1 : ℝ := -(addVal v S₀ / (p : ℝ) + ν₁_r0)
  have hM1_pos : 0 < M_1 := by dsimp only [M_1]; linarith only [hsuper1_r0]
  set γ_S : ℝ := -(p - 1 : ℝ) * addVal v S₀ / (p : ℝ)
  have hγS_pos : 0 < γ_S := by
    have h1 : 0 < ((p : ℝ) - 1) * (-addVal v S₀) := mul_pos (by linarith only [hp2]) (by linarith only [hS₀_neg])
    exact div_pos (by linarith only [h1]) hp_pos
  let γ_b : ℝ := min (min γ_dom γ_α) γ_S
  have hγb_pos : 0 < γ_b := lt_min (lt_min hγ_dom hγ_α) hγS_pos
  have hμ₂_neg_pos : 0 < -μ₂_r0 := by linarith only [hμ₂_r0_neg]
  let gap_p2 : ℝ := ((p : ℝ) - 1) * (-μ₂_r0) / ((p : ℝ) ^ 2)
  have hgap_pos : 0 < gap_p2 := div_pos (mul_pos (by linarith only [hp2]) hμ₂_neg_pos) (pow_pos hp_pos 2)
  let η : ℝ := min (min (γ_b / (2 * (p : ℝ))) (gap_p2 / 2)) (min (M_1 / 4) ((-μ₂_r0) / (2 * (p : ℝ))))
  have hη_pos : 0 < η := lt_min (lt_min (div_pos hγb_pos (by linarith only [hp_pos])) (by linarith only [hgap_pos]))
    (lt_min (by linarith only [hM1_pos]) (div_pos hμ₂_neg_pos (by linarith only [hp_pos])))
  have hpη_le_γb : (p : ℝ) * η ≤ γ_b := by
    have h1 : η ≤ γ_b / (2 * (p : ℝ)) := le_trans (min_le_left _ _) (min_le_left _ _)
    have h2 : (p : ℝ) * (γ_b / (2 * (p : ℝ))) = γ_b / 2 := by field_simp
    have h3 := mul_le_mul_of_nonneg_left h1 hp_pos.le
    linarith only [h2, h3, hγb_pos]
  have hη_lt_gap : η < gap_p2 := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith only [hgap_pos])
  have hη_lt_M1 : η < M_1 / 2 := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith only [hM1_pos])
  obtain ⟨hγ₁_pos, hEf_dom, hC_gb, K₀, htr⟩ :=
    chord_newton_general_transfer v p hHensel hHenselRoot hNontriv hd₁ hnd₁ hpem hu₀ ha₁_ne
      hr₀_gt hS₀_neg hγ_dom hdom1 hγ_α hresα hη_pos (m_r := 1) (q := 1)
      (fun _ => h₁) (fun _ => 0) (fun _ => g₁)
  let K : ℕ := max K₀ 1
  set E_fixed : Polynomial L :=
    ∑ j ∈ F₁.support.filter (fun j => 1 ≤ j ∧ j ≠ d₁),
      Polynomial.monomial j (S₀⁻¹ * (F₁.coeff j * Z₀ ^ j))
  set C_delta : Polynomial L :=
    Polynomial.C (S₀⁻¹ * (wp p (0 : L) + (α₁ - F₁.coeff 0))) +
    ((1 + Polynomial.C (u₀⁻¹ ^ p) * Polynomial.X ^ p) ^ d₁ - 1) -
    Polynomial.C (S₀⁻¹ * a₁ ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d₁
  set W_K := chordNewtonPoly d₁ E_fixed C_delta K
  set Z_K := Polynomial.C Z₀ * W_K
  set A_z := Polynomial.C (a₁ ^ e) * (Polynomial.C u₀ + Polynomial.X) ^ d₁
  set Q_fam : Fin (1 + 1) → Polynomial L :=
    Fin.append (fun _ : Fin 1 => (Polynomial.C (0 : L) + A_z) * H₁.comp Z_K + (shiftPoly (0 : Polynomial L) x₀).comp Z_K)
      (fun _ : Fin 1 => G₁.comp Z_K)
  set γ₁ : ℝ := min (min γ_dom γ_α) (min γ_S ((p : ℝ) * η))
  have hγ₁_eq : γ₁ = (p : ℝ) * η := by
    dsimp only [γ₁]
    have h2 : min (min γ_dom γ_α) (min γ_S ((p : ℝ) * η)) = min γ_b ((p : ℝ) * η) := by
      dsimp only [γ_b]; exact (min_assoc _ _ _).symm
    rw [h2, min_eq_right hpη_le_γb]
  have hcα_ge : HasValGe v (S₀⁻¹ * (wp p (0 : L) + (α₁ - F₁.coeff 0))) γ_α := by
    have hm := CoupledAS.hasValGe_mul v (Or.inr (le_of_eq (CoupledAS.addVal_inv v hS₀_ne).symm)) hresα
    exact CoupledAS.hasValGe_mono v (by ring_nf; exact le_rfl) hm
  have hdom2 : ∀ j : ℕ, 1 ≤ j → j ≠ d₂ → HasValGe v (G₁.coeff j * Z₀ ^ j) (μ₂_r0 + γ₂) := by
    intro j hj1 hjd
    have hm := CoupledAS.hasValGe_mul v (hdom2_raw j hj1 hjd) (Or.inr (le_of_eq (addVal_pow v hZ₀_ne j).symm))
    exact CoupledAS.hasValGe_mono v (by dsimp only [μ₂_r0, b₂, r₀]; ring_nf; exact le_rfl) hm
  have hQ1_exact := eval_poly_on_chordNewton_coeff1_exact v p hd₁ hnd₁ hd₂ hnd₂ (le_max_right K₀ 1)
    ha₁_ne hu₀ hZ₀_ne hS₀_ne rfl hS₀_pow hS₀_neg haeu_val rfl hγ_dom hγ_α hη_pos hEf_dom hcα_ge
    hγ₁_eq (by rw [hγ₁_eq]; exact hpη_le_γb) hC_gb hb₂_ne hμ₂_r0_neg hγ₂ hdom2 hη_lt_gap
    (Or.inl (ne_of_lt hμ₂_lt_S₀))
  have hQ0_eq : Q_fam 0 = A_z * H₁.comp Z_K := by
    have h0 : (0 : Fin (1 + 1)) = Fin.castAdd 1 (0 : Fin 1) := rfl
    dsimp only [Q_fam]; rw [h0, Fin.append_left]; unfold shiftPoly; simp
  have hQ1_eq : Q_fam 1 = G₁.comp Z_K := by
    have h1 : (1 : Fin (1 + 1)) = Fin.natAdd 1 (0 : Fin 1) := rfl
    dsimp only [Q_fam]; rw [h1, Fin.append_right]
  have hQ0_exact : (asReduce p (Q_fam 0)).coeff 1 ≠ 0 ∧
      addVal v ((asReduce p (Q_fam 0)).coeff 1) = -M_1 - addVal v u₀ := by
    rw [hQ0_eq]
    exact asReduce_coeff1_Az_mul_H1 v p hd₁ hnd₁ ha₁_ne hu₀ hS₀_ne haeu_val rfl hγS_pos rfl
      hγb_pos rfl hγ₁_pos rfl hM1_pos hη_pos hη_lt_M1 hEf_dom hcα_ge hC_gb hH1_ne hH1_val hH1_dom
  have hQ1_val_lt_Q0 : addVal v ((asReduce p (Q_fam 1)).coeff 1) <
      addVal v ((asReduce p (Q_fam 0)).coeff 1) := by
    rw [hQ1_eq, hQ1_exact.2, hQ0_exact.2]
    have hle : min (μ₂_r0 + γ_S - addVal v u₀) (μ₂_r0 / (p : ℝ) - addVal v u₀) ≤ μ₂_r0 + γ_S - addVal v u₀ :=
      min_le_left _ _
    have hγS_rew : γ_S = -addVal v S₀ + addVal v S₀ / (p : ℝ) := by dsimp only [γ_S]; field_simp; ring
    have hmax_ge : -ν₁_r0 ≤ max 0 (-ν₁_r0) := le_max_right _ _
    dsimp only [M_1]
    linarith only [hle, hγS_rew, hmax_ge, hfreeze_r0]
  have hQ_bot : collapsedSubspace v p Q_fam (addVal v u₀ + η) = ⊥ :=
    collapsedSubspace_fin2_eq_bot v p hQ0_exact.1 (by rw [hQ1_eq]; exact hQ1_exact.1)
      (by rw [hQ0_exact.2]; linarith only [hη_lt_M1, hM1_pos])
      (by linarith only [hQ1_val_lt_Q0, hQ0_exact.2, hη_lt_M1, hM1_pos]) (ne_of_gt hQ1_val_lt_Q0)
  obtain ⟨_, htr_sol⟩ := htr K (le_max_left K₀ 1)
  obtain ⟨x_s, z₁_s, hx_s, hne_s, hval_s, hwp1_s, hrow1_s, haux_s⟩ :=
    htr_sol hQ_bot (fun _ => β₁) (fun _ => α₂)
  obtain ⟨z₂_s, hz₂_s⟩ := haux_s 0
  have hf1_all : ∀ j : ℕ, 1 ≤ j → HasValGe v (F₁.coeff j) (addVal v S₀ - (j : ℝ) * r₀) := by
    intro j hj1
    by_cases hjd : j = d₁
    · subst hjd; right; rw [hS₀_val]; linarith
    · have h := hdom1 j hj1 hjd; rw [hS₀_val]; exact CoupledAS.hasValGe_mono v (by linarith only [hγ_dom]) h
  have hz₁_s_ge : HasValGe v z₁_s (addVal v S₀ / (p : ℝ)) := by
    have hf1_eval : HasValGe v (f₁.eval x_s - α₁) (addVal v S₀) := by
      have hev : f₁.eval x_s - α₁ = (F₁.eval (x_s - x₀) - F₁.coeff 0) - (α₁ - F₁.coeff 0) := by
        dsimp only [F₁]; rw [shiftPoly_eval, add_sub_cancel]; ring
      rw [hev]; apply CoupledAS.hasValGe_sub v
      · have heq : F₁.eval (x_s - x₀) - F₁.coeff 0 = ∑ j ∈ F₁.support.erase 0, F₁.coeff j * (x_s - x₀) ^ j := by
          rw [Polynomial.eval_eq_sum]; unfold Polynomial.sum
          by_cases h0 : 0 ∈ F₁.support
          · rw [← Finset.add_sum_erase _ _ h0]; simp
          · rw [Finset.erase_eq_of_notMem h0, Polynomial.notMem_support_iff.mp h0, sub_zero]
        rw [heq]; apply hasValGe_sum; intro j hj
        have hj1 : 1 ≤ j := Nat.pos_of_ne_zero (Finset.mem_erase.mp hj).1
        have hval_s' : addVal v (x_s - x₀) = r₀ := hval_s
        have hm := CoupledAS.hasValGe_mul v (hf1_all j hj1)
          (CoupledAS.hasValGe_pow v (Or.inr (le_of_eq hval_s'.symm)) j)
        exact CoupledAS.hasValGe_mono v (by ring_nf; exact le_rfl) hm
      · have hresα' : HasValGe v (α₁ - F₁.coeff 0) (addVal v S₀ + γ_α) := by simpa [wp_zero] using hresα
        exact CoupledAS.hasValGe_mono v (by linarith only [hγ_α]) hresα'
    have hM : 0 < -addVal v S₀ / (p : ℝ) := div_pos (by linarith only [hS₀_neg]) hp_pos
    have hrew : -(-(addVal v S₀) / (p : ℝ)) = addVal v S₀ / (p : ℝ) := by ring
    rw [← hrew]; apply hasValGe_of_wp_hasValGe_div_p v p hM; rw [hwp1_s]
    have hrew2 : -(p : ℝ) * (-addVal v S₀ / (p : ℝ)) = addVal v S₀ := by field_simp
    rwa [hrew2]
  refine ⟨r₀, x_s, z₁_s, z₂_s, γ₂, hr₀_gt, by linarith only [hr₀_lt, hε_lelim], by linarith only [hr₀_lt, hε_leh1],
    hx_s, hne_s, hval_s, hS₀_neg', hμ₂_r0_neg, by rwa [← hS₀_val], by rwa [← hS₀_val], hγ₂, hdom2_raw,
    by rwa [← hS₀_val], hwp1_s, by simpa using hrow1_s 0, hz₂_s⟩

/-- Helper: if `P : Polynomial L` has linear term of exact val `M - r₀` (`M < 0`, `M - r₀ < -ρ`)
and all `k ≥ 1` coefficients satisfy `HasValGe v (P.coeff k) (M - k * r₀)`, then `¬ IsCollapsedAt v p P ρ`! -/
lemma not_isCollapsedAt_of_linear_dom [PerfectRing L p]
    {P : Polynomial L} {M r₀ ρ : ℝ}
    (hM_neg : M < 0) (hP1_ne : P.coeff 1 ≠ 0) (hP1_val : addVal v (P.coeff 1) = M - r₀)
    (hP_ge : ∀ k : ℕ, 1 ≤ k → HasValGe v (P.coeff k) (M - (k : ℝ) * r₀))
    (hρ_lt : M - r₀ < -ρ) :
    ¬ IsCollapsedAt v p P ρ := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith only [hp2]
  intro hcol
  have hc1 := hcol 1 le_rfl (Nat.Prime.not_dvd_one (Fact.out : p.Prime))
  have hP_as1 : (asReduce p P).coeff 1 = P.coeff 1 +
      ∑ n ∈ P.support.erase 1,
        if (splitP p n).2 = 1 then frobInv p (splitP p n).1 (P.coeff n) else 0 := by
    unfold asReduce; rw [coeff_finset_sum]
    have h1mem : 1 ∈ P.support := Polynomial.mem_support_iff.mpr hP1_ne
    rw [← Finset.add_sum_erase _ _ h1mem]
    congr 1
    · rw [Polynomial.coeff_monomial, Finsupp.single_apply,
        splitP_of_not_dvd p (Nat.Prime.not_dvd_one (Fact.out : p.Prime)),
        frobInv_zero, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    · apply Finset.sum_congr rfl; intro n _; rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [hP_as1] at hc1
  have hrest_gt : HasValGt v (∑ n ∈ P.support.erase 1,
      if (splitP p n).2 = 1 then frobInv p (splitP p n).1 (P.coeff n) else 0) (addVal v (P.coeff 1)) := by
    rw [hP1_val]
    apply hasValGt_sum v (P.support.erase 1); intro n hn
    have hn1 : n ≠ 1 := (Finset.mem_erase.mp hn).1
    split_ifs with hsp
    · have hn0 : n ≠ 0 := fun h0 => by rw [h0, splitP_zero] at hsp; omega
      have hspec := (splitP_spec p n).1
      rw [hsp, mul_one] at hspec
      have he1 : 1 ≤ (splitP p n).1 := by
        by_contra h0; push Not at h0
        have he0 : (splitP p n).1 = 0 := by omega
        rw [he0, pow_zero] at hspec; exact hn1 hspec
      have hfi := hasValGe_frobInv v p (splitP p n).1 (hP_ge n (Nat.pos_of_ne_zero hn0))
      have hpe_pos : (0 : ℝ) < (p : ℝ) ^ (splitP p n).1 := pow_pos hp_pos _
      have hpe_ge2 : (2 : ℝ) ≤ (p : ℝ) ^ (splitP p n).1 := by
        calc (2 : ℝ) ≤ (p : ℝ) := hp2
          _ = (p : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (p : ℝ) ^ (splitP p n).1 := pow_le_pow_right₀ (by linarith only [hp2]) he1
      have hn_eq : (n : ℝ) = (p : ℝ) ^ (splitP p n).1 := by exact_mod_cast hspec
      have hval_gt : M - r₀ < (M - (n : ℝ) * r₀) / (p : ℝ) ^ (splitP p n).1 := by
        rw [hn_eq, sub_div, mul_div_cancel_left₀ _ hpe_pos.ne']
        have hlt : M < M / (p : ℝ) ^ (splitP p n).1 := by
          rw [lt_div_iff₀ hpe_pos]
          have : 0 < ((p : ℝ) ^ (splitP p n).1 - 1) * (-M) := mul_pos (by linarith only [hpe_ge2]) (by linarith only [hM_neg])
          linarith only [this]
        linarith only [hlt]
      exact hasValGe_imp_hasValGt v hval_gt hfi
    · exact hasValGt_zero v _
  have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hP1_ne hrest_gt
  have hge := hc1.resolve_left hne
  rw [hval, hP1_val] at hge; push_cast at hge; linarith only [hge, hρ_lt]

/-- **THEOREM 2B-3 (Two Simultaneous Uncollapsed Nonlinear Artin–Schreier Curves — General Nonconstant
Multipliers $(h_1, h_2)$ in Regime I, Powered by Target 2A!):**
For ANY two uncollapsed nonlinear curves `f₁, g₁` (`HasMinEdgeNonP` of degrees `d₁, d₂`, `p ∤ d₁, d₂`,
arbitrary non-power leading coeffs!), ANY nonzero polynomials `h₁, h₂ : Polynomial L` whose Gauss
valuations `ν₁(r), ν₂(r)` at `r` satisfy:
$$\frac{\mu_1(r)}{p} + \nu_1(r) < 0, \qquad \mu_2(r) - \mu_1(r) + \max(0, -\nu_1(r)) < 0, \qquad \nu_2(r) < 0,$$
ANY shallow `α₁, α₂` (`HasValGt v (α₁ - f₁.eval x₀) μ₁(r)`, `HasValGt v (α₂ - g₁.eval x₀) μ₂(r)`),
and **LITERALLY EVERY** `β₁, β₂ ∈ L`:
the simultaneous 2-curve system surjects onto **ALL of $(L / \wp(L))^2$** on $B^\circ(x_0, r)$! -/
theorem two_simultaneous_nonlinear_curves_general_h_surjective [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHenselRoot : HasHenselSimpleRoot v)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {f₁ g₁ h₁ h₂ : Polynomial L} {x₀ : L} {r : ℝ} {d₁ d₂ : ℕ}
    (hedge1 : HasMinEdgeNonP v p (shiftPoly f₁ x₀) r d₁)
    (hedge2 : HasMinEdgeNonP v p (shiftPoly g₁ x₀) r d₂)
    (hh₁_ne : h₁ ≠ 0) (hh₂_ne : h₂ ≠ 0)
    (hsuper1 : ∀ s₁ : ℕ, (shiftPoly h₁ x₀).coeff s₁ ≠ 0 →
      (∀ j : ℕ, HasValGe v ((shiftPoly h₁ x₀).coeff j)
        (addVal v ((shiftPoly h₁ x₀).coeff s₁) + (s₁ : ℝ) * r - (j : ℝ) * r)) →
      (addVal v ((shiftPoly f₁ x₀).coeff d₁) + (d₁ : ℝ) * r) / (p : ℝ) +
        (addVal v ((shiftPoly h₁ x₀).coeff s₁) + (s₁ : ℝ) * r) < 0)
    (hfreeze : ∀ s₁ : ℕ, (shiftPoly h₁ x₀).coeff s₁ ≠ 0 →
      (∀ j : ℕ, HasValGe v ((shiftPoly h₁ x₀).coeff j)
        (addVal v ((shiftPoly h₁ x₀).coeff s₁) + (s₁ : ℝ) * r - (j : ℝ) * r)) →
      (addVal v ((shiftPoly g₁ x₀).coeff d₂) + (d₂ : ℝ) * r) -
        (addVal v ((shiftPoly f₁ x₀).coeff d₁) + (d₁ : ℝ) * r) +
        max 0 (-(addVal v ((shiftPoly h₁ x₀).coeff s₁) + (s₁ : ℝ) * r)) < 0)
    (hh₂_neg : ∀ s₂ : ℕ, (shiftPoly h₂ x₀).coeff s₂ ≠ 0 →
      (∀ j : ℕ, HasValGe v ((shiftPoly h₂ x₀).coeff j)
        (addVal v ((shiftPoly h₂ x₀).coeff s₂) + (s₂ : ℝ) * r - (j : ℝ) * r)) →
      addVal v ((shiftPoly h₂ x₀).coeff s₂) + (s₂ : ℝ) * r < 0)
    {α₁ α₂ : L}
    (hα₁_shallow : HasValGt v (α₁ - f₁.eval x₀) (addVal v ((shiftPoly f₁ x₀).coeff d₁) + (d₁ : ℝ) * r))
    (hα₂_shallow : HasValGt v (α₂ - g₁.eval x₀) (addVal v ((shiftPoly g₁ x₀).coeff d₂) + (d₂ : ℝ) * r))
    (β₁ β₂ : L) :
    ∃ x z₁ z₂ : L, HasValGt v (x - x₀) r ∧
      wp p z₁ = f₁.eval x - α₁ ∧ wp p z₂ = g₁.eval x - α₂ ∧
      ASEq p (z₁ * h₁.eval x) β₁ ∧ ASEq p (z₂ * h₂.eval x) β₂ := by
  classical
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith only [hp2]
  set F₁ := shiftPoly f₁ x₀
  set G₁ := shiftPoly g₁ x₀
  set H₁ := shiftPoly h₁ x₀
  set H₂ := shiftPoly h₂ x₀
  have hH₁_ne : H₁ ≠ 0 := fun h0 => hh₁_ne (by
    have hb := shiftPoly_comp_neg h₁ x₀; dsimp only [H₁] at h0; rw [h0] at hb
    simpa [shiftPoly] using hb.symm)
  have hH₂_ne : H₂ ≠ 0 := fun h0 => hh₂_ne (by
    have hb := shiftPoly_comp_neg h₂ x₀; dsimp only [H₂] at h0; rw [h0] at hb
    simpa [shiftPoly] using hb.symm)
  have ⟨hd₂, hnd₂, hb₂_ne, _, _, _⟩ := hedge2
  obtain ⟨s₁, ε_h1, hs₁_ne, hε_h1, hs₁_min, hε_h1_spec⟩ := exists_poly_dom_shell_strict v hH₁_ne r
  obtain ⟨s₂, ε_h2, hs₂_ne, hε_h2, hs₂_min, hε_h2_spec⟩ := exists_poly_dom_shell_strict v hH₂_ne r
  set μ₂ := addVal v (G₁.coeff d₂) + (d₂ : ℝ) * r
  set ν₂ := addVal v (H₂.coeff s₂) + (s₂ : ℝ) * r
  have hh₂_neg_r : ν₂ < 0 := hh₂_neg s₂ hs₂_ne hs₂_min
  have hd2_pos : (0 : ℝ) < (d₂ : ℝ) := by exact_mod_cast (by omega : 0 < d₂)
  have hs2_nn : (0 : ℝ) ≤ (s₂ : ℝ) := Nat.cast_nonneg s₂
  have hex_εα₂ : ∃ εα₂ : ℝ, 0 < εα₂ ∧ HasValGt v (α₂ - G₁.coeff 0) (μ₂ + (d₂ : ℝ) * εα₂) := by
    have h0 : G₁.coeff 0 = g₁.eval x₀ := by rw [Polynomial.coeff_zero_eq_eval_zero, shiftPoly_eval, add_zero]
    rw [h0]; rcases hα₂_shallow with hz | hgt
    · exact ⟨1, one_pos, Or.inl hz⟩
    · refine ⟨(addVal v (α₂ - g₁.eval x₀) - μ₂) / (2 * (d₂ : ℝ)), div_pos (by linarith only [hgt]) (by linarith only [hd2_pos]), Or.inr ?_⟩
      have h1 : (d₂ : ℝ) * ((addVal v (α₂ - g₁.eval x₀) - μ₂) / (2 * (d₂ : ℝ))) = (addVal v (α₂ - g₁.eval x₀) - μ₂) / 2 := by field_simp
      linarith only [h1, hgt]
  obtain ⟨εα₂, hεα₂_pos, hα₂_gap⟩ := hex_εα₂
  let slope2 : ℝ := (s₂ : ℝ) + 1
  have hslope2_pos : 0 < slope2 := by dsimp only [slope2]; linarith only [hs2_nn]
  let ε_lim : ℝ := min (min ε_h2 εα₂) ((-ν₂) / (2 * slope2))
  have hε_lim : 0 < ε_lim := lt_min (lt_min hε_h2 hεα₂_pos) (div_pos (by linarith only [hh₂_neg_r]) (by linarith only [hslope2_pos]))
  -- Step 1: Delegate to `two_curves_step1_general_h1`!
  obtain ⟨r₀, x_s, z₁_s, z₂_s, γ₂, hr₀_gt, hr₀_lim, hr₀_h1, _, hne_s, hval_s, hμ₁_r0_neg, hμ₂_r0_neg,
    hfreeze_r0, hf1_all, hγ₂, hdom2_raw, hz₁_s_ge, hwp1_s, hrow1_s, hz₂_s⟩ :=
    two_curves_step1_general_h1 v p hHensel hHenselRoot hNontriv hedge1 hedge2 hε_h1 hε_lim
      hε_h1_spec (hsuper1 s₁ hs₁_ne hs₁_min) (hfreeze s₁ hs₁_ne hs₁_min) hα₁_shallow α₂ β₁
  set μ₁_r0 : ℝ := addVal v (F₁.coeff d₁) + (d₁ : ℝ) * r₀
  set μ₂_r0 : ℝ := addVal v (G₁.coeff d₂) + (d₂ : ℝ) * r₀
  set ν₁_r0 : ℝ := addVal v (H₁.coeff s₁) + (s₁ : ℝ) * r₀
  set ν₂_r0 : ℝ := addVal v (H₂.coeff s₂) + (s₂ : ℝ) * r₀
  have hε_leh2 : ε_lim ≤ ε_h2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε_leα₂ : ε_lim ≤ εα₂ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε_len2 : ε_lim ≤ (-ν₂) / (2 * slope2) := min_le_right _ _
  have hν₂_r0_neg : ν₂_r0 < 0 := by
    have h1 : ν₂_r0 = ν₂ + (s₂ : ℝ) * (r₀ - r) := by dsimp only [ν₂_r0, ν₂]; ring
    have h2 : (s₂ : ℝ) * (r₀ - r) ≤ slope2 * (r₀ - r) :=
      mul_le_mul_of_nonneg_right (by dsimp only [slope2]; linarith) (by linarith only [hr₀_gt])
    have h3 : slope2 * (r₀ - r) < slope2 * ((-ν₂) / (2 * slope2)) :=
      mul_lt_mul_of_pos_left (by linarith only [hr₀_lim, hε_len2]) hslope2_pos
    have h4 : slope2 * ((-ν₂) / (2 * slope2)) = (-ν₂) / 2 := by
      have hs : slope2 ≠ 0 := hslope2_pos.ne'
      field_simp
    linarith only [h1, h2, h3, h4, hh₂_neg_r]
  obtain ⟨h2s_ne, h2s_val, h2s_dom⟩ :=
    hε_h2_spec (x_s - x₀) hne_s (by rw [hval_s]; exact hr₀_gt) (by rw [hval_s]; linarith only [hr₀_lim, hε_leh2])
  obtain ⟨_, hv1_s, h1s_dom⟩ :=
    hε_h1_spec (x_s - x₀) hne_s (by rw [hval_s]; exact hr₀_gt) (by rw [hval_s]; exact hr₀_h1)
  have hz₂_s_ge : HasValGe v z₂_s (μ₂_r0 / (p : ℝ)) := by
    have hg1_all : ∀ j : ℕ, 1 ≤ j → HasValGe v (G₁.coeff j) (μ₂_r0 - (j : ℝ) * r₀) := by
      intro j hj1
      by_cases hjd : j = d₂
      · subst hjd; right; dsimp only [μ₂_r0]; linarith
      · exact CoupledAS.hasValGe_mono v (by linarith only [hγ₂]) (hdom2_raw j hj1 hjd)
    have hg1_eval : HasValGe v (g₁.eval x_s - α₂) μ₂_r0 := by
      have hev : g₁.eval x_s - α₂ = (G₁.eval (x_s - x₀) - G₁.coeff 0) - (α₂ - G₁.coeff 0) := by
        dsimp only [G₁]; rw [shiftPoly_eval, add_sub_cancel]; ring
      rw [hev]; apply CoupledAS.hasValGe_sub v
      · have heq : G₁.eval (x_s - x₀) - G₁.coeff 0 = ∑ j ∈ G₁.support.erase 0, G₁.coeff j * (x_s - x₀) ^ j := by
          rw [Polynomial.eval_eq_sum]; unfold Polynomial.sum
          by_cases h0 : 0 ∈ G₁.support
          · rw [← Finset.add_sum_erase _ _ h0]; simp
          · rw [Finset.erase_eq_of_notMem h0, Polynomial.notMem_support_iff.mp h0, sub_zero]
        rw [heq]; apply hasValGe_sum; intro j hj
        have hj1 : 1 ≤ j := Nat.pos_of_ne_zero (Finset.mem_erase.mp hj).1
        have hm := CoupledAS.hasValGe_mul v (hg1_all j hj1)
          (CoupledAS.hasValGe_pow v (Or.inr (le_of_eq hval_s.symm)) j)
        exact CoupledAS.hasValGe_mono v (by ring_nf; exact le_rfl) hm
      · have hle : μ₂_r0 ≤ μ₂ + (d₂ : ℝ) * εα₂ := by
          have h1 : (d₂ : ℝ) * (r₀ - r) ≤ (d₂ : ℝ) * εα₂ :=
            mul_le_mul_of_nonneg_left (by linarith only [hr₀_lim, hε_leα₂]) hd2_pos.le
          dsimp only [μ₂, μ₂_r0]; linarith only [h1]
        exact hasValGt_imp_hasValGe v (hasValGt_mono v hle hα₂_gap)
    have hM : 0 < -μ₂_r0 / (p : ℝ) := div_pos (by linarith only [hμ₂_r0_neg]) hp_pos
    have hrew : -(-μ₂_r0 / (p : ℝ)) = μ₂_r0 / (p : ℝ) := by ring
    rw [← hrew]
    apply hasValGe_of_wp_hasValGe_div_p v p hM
    rw [hz₂_s]
    have hrew2 : -(p : ℝ) * (-μ₂_r0 / (p : ℝ)) = μ₂_r0 := by field_simp
    rwa [hrew2]
  -- Step 2: Shift to `B°(x_s, ρ_s)` where `f₁` & `z₁ * h₁` freeze and `G₂ := g₁ - C (g₁.eval x_s)` is linear!
  set extra : ℝ := max 0 (-ν₁_r0)
  set ρ_s : ℝ := r₀ - μ₁_r0 + extra
  obtain ⟨hfreeze_ball, hedge2_lin, hlin_val⟩ :=
    shift_freeze_and_linearize_curve2 v p hr₀_gt hne_s hval_s hμ₁_r0_neg (le_max_left _ _)
      hf1_all hd₂ hnd₂ hb₂_ne rfl hγ₂ hdom2_raw hfreeze_r0
  set G₂ := g₁ - Polynomial.C (g₁.eval x_s)
  have hG2_sh_ge : ∀ k : ℕ, 1 ≤ k → HasValGe v ((shiftPoly G₂ x_s).coeff k) (μ₂_r0 - (k : ℝ) * r₀) := by
    intro k hk1
    have hcomp : shiftPoly G₂ x_s = G₁.comp (Polynomial.C (x_s - x₀) + Polynomial.X) - Polynomial.C (g₁.eval x_s) := by
      dsimp only [G₂, G₁]; unfold shiftPoly
      rw [Polynomial.sub_comp, Polynomial.C_comp, Polynomial.comp_assoc, Polynomial.add_comp,
        Polynomial.C_comp, Polynomial.X_comp, ← add_assoc, ← Polynomial.C_add, add_sub_cancel]
    rw [hcomp, Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right_iff.mpr (by omega), sub_zero]
    conv_lhs => rw [G₁.as_sum_support, Polynomial.sum_comp, coeff_finset_sum]
    apply hasValGe_sum; intro j _
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Polynomial.coeff_C_mul, coeff_C_add_X_pow]
    split_ifs with hkj
    · have hj1 : 1 ≤ j := le_trans hk1 hkj
      have hj_ge : HasValGe v (G₁.coeff j) (μ₂_r0 - (j : ℝ) * r₀) := by
        by_cases hjd : j = d₂
        · subst hjd; right; dsimp only [μ₂_r0]; linarith
        · exact CoupledAS.hasValGe_mono v (by linarith only [hγ₂]) (hdom2_raw j hj1 hjd)
      have hm := CoupledAS.hasValGe_mul v hj_ge
        (CoupledAS.hasValGe_mul v (hasValGe_natCast v p (Nat.choose j k))
          (CoupledAS.hasValGe_pow v (Or.inr (le_of_eq hval_s.symm)) (j - k)))
      rw [Nat.cast_sub hkj] at hm
      exact CoupledAS.hasValGe_mono v (by ring_nf; exact le_rfl) hm
    · rw [mul_zero]; exact hasValGe_zero v _
  have huncol_G2 : ¬ IsCollapsedAt v p (shiftPoly G₂ x_s) ρ_s :=
    not_isCollapsedAt_of_linear_dom v p hμ₂_r0_neg hedge2_lin.2.2.1 hlin_val hG2_sh_ge
      (by dsimp only [ρ_s]; linarith only [hfreeze_r0])
  -- Helper: Taylor bound on `h(x) - h(x_s)` for `x ∈ B°(x_s, ρ)` when `H = shiftPoly h x₀` has `hdom` at `r₀`.
  have hdiff_bound : ∀ (h : Polynomial L) (ν_h ρ : ℝ), r₀ < ρ →
      (∀ j : ℕ, HasValGe v ((shiftPoly h x₀).coeff j * (x_s - x₀) ^ j) ν_h) →
      ∀ x : L, HasValGt v (x - x_s) ρ →
        HasValGt v (h.eval x - h.eval x_s) (ν_h + (ρ - r₀)) := by
    intro h ν_h ρ hρ_gt hdom x hx
    set H := shiftPoly h x₀
    have hcomp : shiftPoly h x_s = H.comp (Polynomial.C (x_s - x₀) + Polynomial.X) := by
      dsimp only [H]; unfold shiftPoly
      rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp,
        ← add_assoc, ← Polynomial.C_add, add_sub_cancel]
    have hck_ge : ∀ k : ℕ, 1 ≤ k → HasValGe v ((shiftPoly h x_s).coeff k) (ν_h - (k : ℝ) * r₀) := by
      intro k hk1; rw [hcomp]
      conv_lhs => rw [H.as_sum_support, Polynomial.sum_comp, coeff_finset_sum]
      apply hasValGe_sum; intro j _
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.coeff_C_mul, coeff_C_add_X_pow]
      split_ifs with hkj
      · have hch : HasValGe v ((Nat.choose j k : ℕ) : L) 0 := hasValGe_natCast v p _
        have hj_ge : HasValGe v (H.coeff j) (ν_h - (j : ℝ) * r₀) := by
          have hd := hdom j
          by_cases hcj : H.coeff j = 0
          · exact Or.inl hcj
          · right
            have hge := hd.resolve_left (mul_ne_zero hcj (pow_ne_zero j hne_s))
            rw [addVal_mul v hcj (pow_ne_zero j hne_s), addVal_pow v hne_s j, hval_s] at hge; linarith only [hge]
        have hZp : HasValGe v ((x_s - x₀) ^ (j - k)) (((j - k : ℕ) : ℝ) * r₀) :=
          CoupledAS.hasValGe_pow v (Or.inr (le_of_eq hval_s.symm)) (j - k)
        have hm := CoupledAS.hasValGe_mul v hj_ge (CoupledAS.hasValGe_mul v hch hZp)
        rw [Nat.cast_sub hkj] at hm
        exact CoupledAS.hasValGe_mono v (by ring_nf; exact le_rfl) hm
      · rw [mul_zero]; exact hasValGe_zero v _
    set F := shiftPoly h x_s
    have hev : h.eval x - h.eval x_s = (F - Polynomial.C (F.coeff 0)).eval (x - x_s) := by
      dsimp only [F]; rw [Polynomial.eval_sub, Polynomial.eval_C, shiftPoly_eval, add_sub_cancel,
        Polynomial.coeff_zero_eq_eval_zero, shiftPoly_eval, add_zero]
    rw [hev, Polynomial.eval_eq_sum]; unfold Polynomial.sum
    apply hasValGt_sum; intro k _
    by_cases hk0 : k = 0
    · subst hk0; simp [hasValGt_zero]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hck : (F - Polynomial.C (F.coeff 0)).coeff k = F.coeff k := by
        rw [Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right_iff.mpr (fun h0 => absurd h0 hk0), sub_zero]
      rw [hck]
      have hm := hasValGt_mul_of_ge_gt v (hck_ge k hk1) (hasValGt_pow v hx hk1)
      have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hmul : 1 * (ρ - r₀) ≤ (k : ℝ) * (ρ - r₀) := mul_le_mul_of_nonneg_right hk1r (by linarith only [hρ_gt])
      exact hasValGt_mono v (by linarith only [hmul]) hm
  -- Solve Curve 2 on `B°(x_s, ρ_s)` using Target 2A's Complete Dichotomy (`heisenberg_general_complete_dichotomy`)!
  have hcurve2_surj : ∃ x z₂' : L, HasValGt v (x - x_s) ρ_s ∧ wp p z₂' = G₂.eval x ∧
      ASEq p (z₂' * h₂.eval x + (Polynomial.C z₂_s * h₂).eval x) β₂ := by
    by_cases hLwp : ∀ y : L, InWP p y
    · refine ⟨x_s, 0, Or.inl (sub_self x_s), by dsimp only [G₂]; simp [wp_zero], hLwp _⟩
    · push Not at hLwp
      obtain ⟨γ_bad, hγ_bad⟩ := hLwp
      rcases heisenberg_general_complete_dichotomy v p hHensel hHenselRoot hNontriv
          G₂ h₂ (Polynomial.C z₂_s * h₂) x_s ρ_s huncol_G2 0 with ⟨β₀, hsing⟩ | hfull
      · exfalso
        have hβ₀_eq : ASEq p (z₂_s * h₂.eval x_s) β₀ := by
          have h0 := (hsing (z₂_s * h₂.eval x_s)).mp
            ⟨x_s, 0, Or.inl (sub_self x_s), by dsimp only [G₂]; simp [wp_zero], by simp [asEq_refl]⟩
          exact h0
        by_cases h2wp : InWP p (h₂.eval x_s)
        · -- `h₂.eval x_s = wp p u` with `addVal v (u^p) = ν₂_r0 < 0`! Construct non-singleton witness on `B°(x_s, ρ_small)`!
          obtain ⟨u, hu⟩ := h2wp
          have h2ev : h₂.eval x_s = H₂.eval (x_s - x₀) := by dsimp only [H₂]; rw [shiftPoly_eval]; simp [add_sub_cancel]
          have hu_ne : u ≠ 0 := fun h0 => by rw [h0, wp_zero] at hu; exact h2s_ne (h2ev.symm.trans hu.symm)
          have hup_val : addVal v (u ^ p) = ν₂_r0 := by
            have hval_h2 : addVal v (h₂.eval x_s) = ν₂_r0 := by rw [h2ev, h2s_val, hval_s]
            have hu_neg : addVal v u < 0 := by
              by_contra hge; push Not at hge
              have hge0 : HasValGe v (wp p u) 0 := CoupledAS.hasValGe_sub v
                (by simpa using CoupledAS.hasValGe_pow v (Or.inr hge) p) (Or.inr hge)
              rw [hu] at hge0
              have := hge0.resolve_left (by rwa [h2ev])
              linarith only [this, hval_h2, hν₂_r0_neg]
            have hpow_lt : addVal v (u ^ p) < addVal v (-u) := by
              rw [addVal_neg, addVal_pow v hu_ne p]
              have : 0 < ((p : ℝ) - 1) * (-addVal v u) := mul_pos (by linarith only [hp2]) (by linarith only [hu_neg])
              linarith only [this]
            have ⟨_, hval⟩ := addVal_add_eq_left v (pow_ne_zero p hu_ne) (neg_ne_zero.mpr hu_ne) hpow_lt
            have heq : wp p u = u ^ p + (-u) := by unfold wp; ring
            rw [← heq, hu] at hval; linarith only [hval, hval_h2]
          set ρ_small : ℝ := r₀ - μ₂_r0 - ν₂_r0 / 2
          have hρ_sm_gt : ρ_s < ρ_small := by dsimp only [ρ_s, ρ_small]; linarith only [hfreeze_r0, hν₂_r0_neg]
          have hρ_sm_r0 : r₀ < ρ_small := by dsimp only [ρ_small]; linarith only [hμ₂_r0_neg, hν₂_r0_neg]
          set P_test : Polynomial L := Polynomial.C z₂_s * (h₂ - Polynomial.C (h₂.eval x_s)) - Polynomial.C (u ^ p) * G₂
          set P_sh := shiftPoly P_test x_s
          have hP_sh_eq : P_sh = Polynomial.C z₂_s * (shiftPoly h₂ x_s - Polynomial.C (h₂.eval x_s)) -
              Polynomial.C (u ^ p) * shiftPoly G₂ x_s := by
            dsimp only [P_sh, P_test]; unfold shiftPoly; simp [Polynomial.sub_comp, Polynomial.mul_comp]
          have hH2_sh_ge : ∀ k : ℕ, 1 ≤ k → HasValGe v ((shiftPoly h₂ x_s).coeff k) (ν₂_r0 - (k : ℝ) * r₀) := by
            intro k hk1
            have hcomp : shiftPoly h₂ x_s = H₂.comp (Polynomial.C (x_s - x₀) + Polynomial.X) := by
              dsimp only [H₂]; unfold shiftPoly
              rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp,
                ← add_assoc, ← Polynomial.C_add, add_sub_cancel]
            rw [hcomp]
            conv_lhs => rw [H₂.as_sum_support, Polynomial.sum_comp, coeff_finset_sum]
            apply hasValGe_sum; intro j _
            rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
              Polynomial.pow_comp, Polynomial.X_comp, Polynomial.coeff_C_mul, coeff_C_add_X_pow]
            split_ifs with hkj
            · have hj_ge : HasValGe v (H₂.coeff j) (ν₂_r0 - (j : ℝ) * r₀) := by
                have hd := h2s_dom j; rw [hval_s] at hd
                by_cases hcj : H₂.coeff j = 0
                · exact Or.inl hcj
                · right
                  have hge := hd.resolve_left (mul_ne_zero hcj (pow_ne_zero j hne_s))
                  rw [addVal_mul v hcj (pow_ne_zero j hne_s), addVal_pow v hne_s j, hval_s] at hge; linarith only [hge]
              have hm := CoupledAS.hasValGe_mul v hj_ge
                (CoupledAS.hasValGe_mul v (hasValGe_natCast v p (Nat.choose j k))
                  (CoupledAS.hasValGe_pow v (Or.inr (le_of_eq hval_s.symm)) (j - k)))
              rw [Nat.cast_sub hkj] at hm
              exact CoupledAS.hasValGe_mono v (by ring_nf; exact le_rfl) hm
            · rw [mul_zero]; exact hasValGe_zero v _
          have hμ₂_lt_div : μ₂_r0 < μ₂_r0 / (p : ℝ) := by
            rw [lt_div_iff₀ hp_pos]
            have : 0 < ((p : ℝ) - 1) * (-μ₂_r0) := mul_pos (by linarith only [hp2]) (by linarith only [hμ₂_r0_neg])
            linarith only [this]
          have hlead_ne : -(u ^ p * (shiftPoly G₂ x_s).coeff 1) ≠ 0 :=
            neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero p hu_ne) hedge2_lin.2.2.1)
          have hlead_val : addVal v (-(u ^ p * (shiftPoly G₂ x_s).coeff 1)) = ν₂_r0 + μ₂_r0 - r₀ := by
            rw [addVal_neg, addVal_mul v (pow_ne_zero p hu_ne) hedge2_lin.2.2.1, hup_val, hlin_val]; ring
          have hP1_exact : P_sh.coeff 1 ≠ 0 ∧ addVal v (P_sh.coeff 1) = ν₂_r0 + μ₂_r0 - r₀ := by
            rw [hP_sh_eq, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
              Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right_iff.mpr (by omega), sub_zero,
              sub_eq_add_neg, add_comm]
            have hz_gt : HasValGt v (z₂_s * (shiftPoly h₂ x_s).coeff 1) (addVal v (-(u ^ p * (shiftPoly G₂ x_s).coeff 1))) := by
              rw [hlead_val]
              have hm := CoupledAS.hasValGe_mul v hz₂_s_ge (hH2_sh_ge 1 le_rfl)
              exact hasValGe_imp_hasValGt v (by push_cast; linarith only [hμ₂_lt_div]) hm
            have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hlead_ne hz_gt
            exact ⟨hne, hval.trans hlead_val⟩
          have hP_ge : ∀ k : ℕ, 1 ≤ k → HasValGe v (P_sh.coeff k) (ν₂_r0 + μ₂_r0 - (k : ℝ) * r₀) := by
            intro k hk1
            rw [hP_sh_eq, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
              Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right_iff.mpr (by omega), sub_zero]
            apply CoupledAS.hasValGe_sub v
            · have hm := CoupledAS.hasValGe_mul v hz₂_s_ge (hH2_sh_ge k hk1)
              exact CoupledAS.hasValGe_mono v (by linarith only [hμ₂_lt_div]) hm
            · have hm := CoupledAS.hasValGe_mul v (Or.inr (le_of_eq hup_val.symm)) (hG2_sh_ge k hk1)
              exact CoupledAS.hasValGe_mono v (by ring_nf; exact le_rfl) hm
          have hP_uncol : ¬ IsCollapsedAt v p P_sh ρ_small :=
            not_isCollapsedAt_of_linear_dom v p (by linarith only [hν₂_r0_neg, hμ₂_r0_neg])
              hP1_exact.1 hP1_exact.2 hP_ge (by dsimp only [ρ_small]; linarith only [hν₂_r0_neg])
          -- Use `nonresonant_coupled_AS_surjective` (`m = 1`) on `B°(x_s, ρ_small)` to hit `γ_bad`!
          have hP_bot := collapsedSubspace_fin1_eq_bot v p (Q := fun _ : Fin 1 => P_sh) hP_uncol
          obtain ⟨x_test, hx_test, hP_hit⟩ :=
            nonresonant_coupled_AS_surjective v p hHensel hNontriv (fun _ : Fin 1 => P_test) x_s ρ_small hP_bot (fun _ => γ_bad)
          have hG2_gt : HasValGt v (G₂.eval x_test) (-ν₂_r0 / 2) := by
            have hev : G₂.eval x_test = (shiftPoly G₂ x_s).eval (x_test - x_s) := by
              rw [shiftPoly_eval]; simp [add_sub_cancel]
            rw [hev, Polynomial.eval_eq_sum]; unfold Polynomial.sum
            apply hasValGt_sum; intro k _
            by_cases hk0 : k = 0
            · subst hk0
              have hc0 : (shiftPoly G₂ x_s).coeff 0 = 0 := by
                rw [Polynomial.coeff_zero_eq_eval_zero, shiftPoly_eval, add_zero]; dsimp only [G₂]; simp
              dsimp only; rw [hc0, zero_mul]; exact hasValGt_zero v _
            · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
              have hm := hasValGt_mul_of_ge_gt v (hG2_sh_ge k hk1) (hasValGt_pow v hx_test hk1)
              have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
              have hmul : 1 * (ρ_small - r₀) ≤ (k : ℝ) * (ρ_small - r₀) :=
                mul_le_mul_of_nonneg_right hk1r (by linarith only [hρ_sm_r0])
              exact hasValGt_mono v (by dsimp only [ρ_small] at hmul ⊢; linarith only [hmul]) hm
          -- Hensel root `z₂'_test` of `wp p z₂'_test = G₂.eval x_test` with `HasValGt v z₂'_test (-ν₂_r0 / 2)`!
          obtain ⟨z₂'_t, hz₂'_wp, hz₂'_gt⟩ : ∃ z₂'_t : L, wp p z₂'_t = G₂.eval x_test ∧
              HasValGt v z₂'_t (-ν₂_r0 / 2) := by
            by_cases h0 : G₂.eval x_test = 0
            · exact ⟨0, by rw [wp_zero, h0], Or.inl rfl⟩
            · have hgt : -ν₂_r0 / 2 < addVal v (G₂.eval x_test) := hG2_gt.resolve_left h0
              have hpos : 0 < addVal v (G₂.eval x_test) := lt_trans (by linarith) hgt
              obtain ⟨z, hwp_z, hge_z⟩ := exists_wp_root_of_pos_val v p hHensel hpos (Or.inr le_rfl)
              exact ⟨z, hwp_z, hasValGe_imp_hasValGt v hgt hge_z⟩
          -- `z₂'_t * (h₂.eval x_test - h₂.eval x_s) ∈ 𝔪_L ⊆ wp(L)`!
          have hh2_diff := hdiff_bound h₂ ν₂_r0 ρ_small hρ_sm_r0
            (by intro j; have h := h2s_dom j; rwa [hval_s] at h) x_test hx_test
          have hrem_gt : HasValGt v (z₂'_t * (h₂.eval x_test - h₂.eval x_s)) 0 := by
            have hm := hasValGt_mul_of_ge_gt v (hasValGt_imp_hasValGe v hz₂'_gt) hh2_diff
            exact hasValGt_mono v (by dsimp only [ρ_small]; linarith) hm
          have hrem_wp : InWP p (z₂'_t * (h₂.eval x_test - h₂.eval x_s)) :=
            hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr hrem_gt)
          -- Leibniz identity: `z₂'_t * h₂(x_s) = wp(z₂'_t * u) - u^p * G₂(x_test)`!
          have hleib : ASEq p (z₂'_t * h₂.eval x_s) (-(u ^ p * G₂.eval x_test)) := by
            refine ⟨z₂'_t * u, ?_⟩
            have hid : wp p (z₂'_t * u) = u ^ p * wp p z₂'_t + z₂'_t * wp p u := by
              unfold wp; rw [mul_pow]; ring
            rw [hu, hz₂'_wp] at hid; linear_combination hid
          -- Combine: `(z₂'_t * h₂(x_test) + z₂_s * h₂(x_test)) - z₂_s * h₂(x_s) ≡ P_test(x_test) ≡ γ_bad (mod wp)`!
          have hrow_eq : ASEq p (z₂'_t * h₂.eval x_test + (Polynomial.C z₂_s * h₂).eval x_test)
              (z₂_s * h₂.eval x_s + γ_bad) := by
            have hdecomp : (z₂'_t * h₂.eval x_test + (Polynomial.C z₂_s * h₂).eval x_test) -
                (z₂_s * h₂.eval x_s + P_test.eval x_test) =
                z₂'_t * (h₂.eval x_test - h₂.eval x_s) + (z₂'_t * h₂.eval x_s - (-(u ^ p * G₂.eval x_test))) := by
              dsimp only [P_test]; simp; ring
            have h1 : ASEq p (z₂'_t * h₂.eval x_test + (Polynomial.C z₂_s * h₂).eval x_test)
                (z₂_s * h₂.eval x_s + P_test.eval x_test) := by
              rw [ASEq, hdecomp]; exact inWP_add p hrem_wp hleib
            exact asEq_trans p h1 (asEq_add p (asEq_refl p _) (hP_hit 0))
          -- Contradicts singleton `β₀ ≡ z₂_s * h₂(x_s)`!
          have hhit_sing := (hsing (z₂_s * h₂.eval x_s + γ_bad)).mp
            ⟨x_test, z₂'_t, hasValGt_mono v hρ_sm_gt.le hx_test, by simpa using hz₂'_wp, hrow_eq⟩
          have hcontra := asEq_trans p hhit_sing (asEq_symm p hβ₀_eq)
          have hsub : (z₂_s * h₂.eval x_s + γ_bad) - z₂_s * h₂.eval x_s = γ_bad := by ring
          rw [ASEq, hsub] at hcontra; exact hγ_bad hcontra
        · -- `¬ InWP p (h₂.eval x_s)`: `(x_s, 1)` contradicts singleton `β₀` in 3 lines!
          have h1 := (hsing (1 * h₂.eval x_s + z₂_s * h₂.eval x_s)).mp
            ⟨x_s, 1, Or.inl (sub_self x_s), by dsimp only [G₂]; simp [wp], by simp [asEq_refl]⟩
          have hdiff := asEq_trans p h1 (asEq_symm p hβ₀_eq)
          have hsub : (1 * h₂.eval x_s + z₂_s * h₂.eval x_s) - z₂_s * h₂.eval x_s = h₂.eval x_s := by ring
          rw [ASEq, hsub] at hdiff; exact h2wp hdiff
      · obtain ⟨x, z₂', hx, hwp, hrow⟩ := hfull β₂
        exact ⟨x, z₂', hx, by simpa using hwp, hrow⟩
  obtain ⟨x, z₂', hx_s, hwp2', hrow2'⟩ := hcurve2_surj
  obtain ⟨hx_ball, hf1_diff_gt⟩ := hfreeze_ball x hx_s
  obtain ⟨δz₁, hδz₁_wp, hδz₁_gt⟩ : ∃ δz₁ : L, wp p δz₁ = f₁.eval x - f₁.eval x_s ∧ HasValGt v δz₁ extra := by
    by_cases h0 : f₁.eval x - f₁.eval x_s = 0
    · exact ⟨0, by rw [wp_zero, h0], Or.inl rfl⟩
    · have hgt : extra < addVal v (f₁.eval x - f₁.eval x_s) := hf1_diff_gt.resolve_left h0
      have hpos : 0 < addVal v (f₁.eval x - f₁.eval x_s) := lt_of_le_of_lt (le_max_left _ _) hgt
      obtain ⟨δz₁, hwp_δ, hge_δ⟩ := exists_wp_root_of_pos_val v p hHensel hpos (Or.inr le_rfl)
      exact ⟨δz₁, hwp_δ, hasValGe_imp_hasValGt v hgt hge_δ⟩
  refine ⟨x, z₁_s + δz₁, z₂_s + z₂', hx_ball, ?_, ?_, ?_, ?_⟩
  · rw [wp_add, hwp1_s, hδz₁_wp]; ring
  · rw [wp_add, hz₂_s, hwp2']; dsimp only [G₂]; simp
  · -- Freeze Row 1: `(z₁_s + δz₁) * h₁(x) - z₁_s * h₁(x_s) = δz₁ * h₁(x) + z₁_s * (h₁(x) - h₁(x_s)) ∈ 𝔪_L`!
    have hh1_diff := hdiff_bound h₁ ν₁_r0 ρ_s (by dsimp only [ρ_s]; have h0 : 0 ≤ extra := le_max_left _ _; linarith only [hμ₁_r0_neg, h0])
      (by intro j; have h := h1s_dom j; rwa [hval_s] at h) x hx_s
    have hh1_x_ge : HasValGe v (h₁.eval x) ν₁_r0 := by
      have hrew : h₁.eval x = h₁.eval x_s + (h₁.eval x - h₁.eval x_s) := by ring
      rw [hrew]; apply CoupledAS.hasValGe_add v
      · have hev : h₁.eval x_s = H₁.eval (x_s - x₀) := by dsimp only [H₁]; rw [shiftPoly_eval]; simp [add_sub_cancel]
        rw [hev]; right; rw [hv1_s, hval_s]
      · exact hasValGt_imp_hasValGe v (hasValGt_mono v (by dsimp only [ρ_s]; have h0 : 0 ≤ extra := le_max_left _ _; linarith only [hμ₁_r0_neg, h0]) hh1_diff)
    have ht1 : HasValGt v (δz₁ * h₁.eval x) 0 := by
      have hm := hasValGt_mul_of_gt_ge v hδz₁_gt hh1_x_ge
      have hge : 0 ≤ extra + ν₁_r0 := by have h0 := le_max_right (0 : ℝ) (-ν₁_r0); dsimp only [extra]; linarith only [h0]
      exact hasValGt_mono v hge hm
    have ht2 : HasValGt v (z₁_s * (h₁.eval x - h₁.eval x_s)) 0 := by
      have hm := hasValGt_mul_of_ge_gt v hz₁_s_ge hh1_diff
      have hge : 0 ≤ μ₁_r0 / (p : ℝ) + (ν₁_r0 + (ρ_s - r₀)) := by
        have h1 : 0 ≤ extra + ν₁_r0 := by have h0 := le_max_right (0 : ℝ) (-ν₁_r0); dsimp only [extra]; linarith only [h0]
        have h2 : μ₁_r0 < μ₁_r0 / (p : ℝ) := by
          rw [lt_div_iff₀ hp_pos]
          have : 0 < ((p : ℝ) - 1) * (-μ₁_r0) := mul_pos (by linarith only [hp2]) (by linarith only [hμ₁_r0_neg])
          linarith only [this]
        dsimp only [ρ_s]; linarith only [h1, h2]
      exact hasValGt_mono v hge hm
    have hsum_wp : InWP p (δz₁ * h₁.eval x + z₁_s * (h₁.eval x - h₁.eval x_s)) :=
      hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr (hasValGt_add v ht1 ht2))
    have h1 : ASEq p ((z₁_s + δz₁) * h₁.eval x) (z₁_s * h₁.eval x_s) := by
      rw [ASEq]
      have hrew : (z₁_s + δz₁) * h₁.eval x - z₁_s * h₁.eval x_s =
          δz₁ * h₁.eval x + z₁_s * (h₁.eval x - h₁.eval x_s) := by ring
      rwa [hrew]
    exact asEq_trans p h1 hrow1_s
  · have hrew : (z₂_s + z₂') * h₂.eval x = z₂' * h₂.eval x + (Polynomial.C z₂_s * h₂).eval x := by
      simp; ring
    rwa [hrew]

end Target2BSimultaneousCurves

/-! ## Section 3 (Target 2C): Multivariable $W_1$ & All-Length $W_n$ on Polydisks Over Perfect $L$ + Imperfect Contrast -/

section Target2CMultivariableCore

variable {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p]

omit [Fact p.Prime] in
/-- Canonical `CharP (MvPolynomial (Fin k) L) p` via `MvPolynomial.C`. -/
lemma charP_mvPoly (k : ℕ) : CharP (MvPolynomial (Fin k) L) p :=
  charP_of_injective_ringHom (MvPolynomial.C_injective (Fin k) L) p

private lemma mv_coeff_add {k : ℕ} (f g : MvPolynomial (Fin k) L) (d : Fin k →₀ ℕ) :
    (f + g).coeff d = f.coeff d + g.coeff d := by
  change (f + g).coeff d = (f.coeff + g.coeff) d
  rw [AddMonoidAlgebra.coeff_add]

private lemma mv_coeff_zero {k : ℕ} (d : Fin k →₀ ℕ) :
    (0 : MvPolynomial (Fin k) L).coeff d = 0 := rfl

lemma addVal_zcast_eq_zero_of_ne {c : ZMod p} (hc : c ≠ 0) :
    addVal v (zcast p c : L) = 0 := by
  have hz : (zcast p c : L) = (c.val : L) := by
    rw [← zcast_natCast p c.val, ZMod.natCast_zmod_val]
  rw [hz]
  have hlt := ZMod.val_lt c
  have hpos : 0 < c.val := Nat.pos_of_ne_zero (fun h0 => hc ((ZMod.val_eq_zero c).mp h0))
  have hnd : ¬ (p ∣ c.val) := fun hd => not_le_of_gt hlt (Nat.le_of_dvd hpos hd)
  exact addVal_natCast_of_not_dvd v p hnd

/-- Multi-index `p`-adic splitting `mvSplitP p d = (e, q)` with `d = p ^ e • q` and
`q` primitive (`∃ i, ¬ p ∣ q i`) whenever `d ≠ 0`, and `(0, 0)` when `d = 0`. -/
def mvSplitP {k : ℕ} (d : Fin k →₀ ℕ) : ℕ × (Fin k →₀ ℕ) :=
  if h : d.support.Nonempty then
    let e := d.support.inf' h (fun i => (splitP p (d i)).1)
    (e, d.mapRange (fun n => n / p ^ e) (Nat.zero_div _))
  else (0, 0)

omit [Field L] [CharP L p] in
lemma mvSplitP_zero {k : ℕ} : mvSplitP p (0 : Fin k →₀ ℕ) = (0, 0) := by
  unfold mvSplitP; simp

omit [Field L] [CharP L p] in
lemma mvSplitP_spec_eq {k : ℕ} (d : Fin k →₀ ℕ) :
    d = (p ^ (mvSplitP p d).1) • (mvSplitP p d).2 := by
  unfold mvSplitP
  split_ifs with h
  · ext i
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply]
    by_cases hdi : d i = 0
    · simp [hdi]
    · have him : i ∈ d.support := Finsupp.mem_support_iff.mpr hdi
      have hle : d.support.inf' h (fun j => (splitP p (d j)).1) ≤ (splitP p (d i)).1 :=
        Finset.inf'_le _ him
      have hsp := (splitP_spec p (d i)).1
      have hdvd : p ^ (d.support.inf' h (fun j => (splitP p (d j)).1)) ∣ d i := by
        rw [hsp]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hle) _
      exact (Nat.mul_div_cancel' hdvd).symm
  · have hd0 : d = 0 := Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp h)
    subst hd0; simp

omit [Field L] [CharP L p] in
lemma mvSplitP_spec_prim {k : ℕ} {d : Fin k →₀ ℕ} (hd : d ≠ 0) :
    ∃ i : Fin k, ¬ (p ∣ (mvSplitP p d).2 i) := by
  have hne : d.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (mt Finsupp.support_eq_empty.mp hd)
  unfold mvSplitP
  rw [dite_eq_left hne]
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' hne (fun j => (splitP p (d j)).1)
  refine ⟨i, ?_⟩
  simp only [Finsupp.mapRange_apply]
  have hdi : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
  set e_i := (splitP p (d i)).1
  set q_i := (splitP p (d i)).2
  have ⟨hsp1, hsp2⟩ := splitP_spec p (d i)
  change d i = p ^ e_i * q_i at hsp1
  change d i ≠ 0 → ¬ (p ∣ q_i) at hsp2
  change ¬ (p ∣ d i / p ^ (d.support.inf' hne (fun j => (splitP p (d j)).1)))
  rw [heq, hsp1, Nat.mul_div_cancel_left _ (pow_pos (Fact.out : p.Prime).pos e_i)]
  exact hsp2 hdi

omit [Field L] [CharP L p] in
lemma mvSplitP_snd_ne_zero {k : ℕ} {d : Fin k →₀ ℕ} (hd : d ≠ 0) :
    (mvSplitP p d).2 ≠ 0 := by
  obtain ⟨i, hi⟩ := mvSplitP_spec_prim p hd
  intro h0; rw [h0, Finsupp.coe_zero, Pi.zero_apply] at hi; exact hi (dvd_zero p)

omit [Field L] [CharP L p] in
lemma mvSplitP_unique {k : ℕ} {d q : Fin k →₀ ℕ} {e : ℕ}
    (hprim : ∃ i : Fin k, ¬ (p ∣ q i)) (heq : d = p ^ e • q) :
    mvSplitP p d = (e, q) := by
  obtain ⟨i₀, hi₀⟩ := hprim
  have hqi₀ : q i₀ ≠ 0 := fun h0 => hi₀ (h0 ▸ dvd_zero p)
  have hpe_pos : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  have hdi₀ : d i₀ ≠ 0 := by
    rw [heq, Finsupp.smul_apply, smul_eq_mul]; exact mul_ne_zero hpe_pos.ne' hqi₀
  have hne : d.support.Nonempty := ⟨i₀, Finsupp.mem_support_iff.mpr hdi₀⟩
  have hinf : d.support.inf' hne (fun j => (splitP p (d j)).1) = e := by
    apply le_antisymm
    · have hle : d.support.inf' hne (fun j => (splitP p (d j)).1) ≤ (splitP p (d i₀)).1 :=
        Finset.inf'_le _ (Finsupp.mem_support_iff.mpr hdi₀)
      have hsp := splitP_unique p hdi₀ hi₀ (by rw [heq, Finsupp.smul_apply, smul_eq_mul])
      rw [hsp] at hle; exact hle
    · rw [Finset.le_inf'_iff]; intro j hj
      have hdj : d j ≠ 0 := Finsupp.mem_support_iff.mp hj
      have hqj : q j ≠ 0 := by
        intro h0; apply hdj; rw [heq, Finsupp.smul_apply, smul_eq_mul, h0, mul_zero]
      set e_j := (splitP p (q j)).1
      set q_j := (splitP p (q j)).2
      have ⟨hsp1, hsp2⟩ := splitP_spec p (q j)
      change q j = p ^ e_j * q_j at hsp1
      change q j ≠ 0 → ¬ (p ∣ q_j) at hsp2
      have hdj_eq : d j = p ^ (e + e_j) * q_j := by
        rw [heq, Finsupp.smul_apply, smul_eq_mul, hsp1, pow_add, mul_assoc]
      have hsp := splitP_unique p hdj (hsp2 hqj) hdj_eq
      rw [hsp]; omega
  apply Prod.ext
  · unfold mvSplitP; rw [dite_eq_left hne]; exact hinf
  · ext j
    unfold mvSplitP; rw [dite_eq_left hne]
    simp only [Finsupp.mapRange_apply]
    rw [hinf, heq, Finsupp.smul_apply, smul_eq_mul]
    exact Nat.mul_div_cancel_left _ hpe_pos

omit [Field L] [CharP L p] in
lemma mvSplitP_p_smul {k : ℕ} {d : Fin k →₀ ℕ} (hd : d ≠ 0) :
    mvSplitP p (p • d) = ((mvSplitP p d).1 + 1, (mvSplitP p d).2) := by
  apply mvSplitP_unique p (mvSplitP_spec_prim p hd)
  conv_lhs => rw [mvSplitP_spec_eq p d]
  ext i; simp [pow_succ', mul_assoc]

omit [Field L] [CharP L p] in
lemma mvSplitP_of_prim {k : ℕ} {d : Fin k →₀ ℕ} (hprim : ∃ i : Fin k, ¬ (p ∣ d i)) :
    mvSplitP p d = (0, d) := by
  apply mvSplitP_unique p hprim
  simp

section MvAsReduceCore

variable [PerfectRing L p]

/-- Canonical multivariable Artin–Schreier reduction `mvAsReduce p f`:
reduces every monomial `c * X^d` (`d = p^e • q`, `q` primitive) to `frobInv e c * X^q`. -/
def mvAsReduce {k : ℕ} (f : MvPolynomial (Fin k) L) : MvPolynomial (Fin k) L :=
  ∑ d ∈ f.support, MvPolynomial.monomial (mvSplitP p d).2 (frobInv p (mvSplitP p d).1 (f.coeff d))

/-- Canonical multivariable `℘`-witness `mvAsReduceU p f` with `wp p (mvAsReduceU p f) = f - mvAsReduce p f`
and `(mvAsReduceU p f).eval 0 = 0`. -/
def mvAsReduceU {k : ℕ} (f : MvPolynomial (Fin k) L) : MvPolynomial (Fin k) L :=
  ∑ d ∈ f.support, ∑ s ∈ Finset.range (mvSplitP p d).1,
    MvPolynomial.monomial (p ^ s • (mvSplitP p d).2) (frobInv p ((mvSplitP p d).1 - s) (f.coeff d))

lemma mvAsReduce_monomial {k : ℕ} (d : Fin k →₀ ℕ) (a : L) :
    mvAsReduce p (MvPolynomial.monomial d a) =
      MvPolynomial.monomial (mvSplitP p d).2 (frobInv p (mvSplitP p d).1 a) := by
  unfold mvAsReduce
  by_cases ha : a = 0
  · subst ha; simp [map_zero]
  · have hsupp : (MvPolynomial.monomial d a).support = {d} := by
      ext m; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial, ha, eq_comm]
    rw [hsupp, Finset.sum_singleton, MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr fun h => absurd rfl h]

lemma mvAsReduce_zero {k : ℕ} : mvAsReduce p (0 : MvPolynomial (Fin k) L) = 0 := by
  unfold mvAsReduce; simp

lemma mvAsReduce_coeff {k : ℕ} (f : MvPolynomial (Fin k) L) (q : Fin k →₀ ℕ) :
    (mvAsReduce p f).coeff q =
      ∑ d ∈ f.support, if (mvSplitP p d).2 = q then frobInv p (mvSplitP p d).1 (f.coeff d) else 0 := by
  unfold mvAsReduce
  rw [MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl; intro d _
  rw [MvPolynomial.coeff_monomial]

lemma mvAsReduce_add {k : ℕ} (f g : MvPolynomial (Fin k) L) :
    mvAsReduce p (f + g) = mvAsReduce p f + mvAsReduce p g := by
  classical
  ext q
  rw [mv_coeff_add, mvAsReduce_coeff, mvAsReduce_coeff, mvAsReduce_coeff]
  let S := f.support ∪ g.support
  have h1 : (∑ d ∈ (f + g).support, if (mvSplitP p d).2 = q then frobInv p (mvSplitP p d).1 ((f + g).coeff d) else 0) =
      ∑ d ∈ S, if (mvSplitP p d).2 = q then frobInv p (mvSplitP p d).1 ((f + g).coeff d) else 0 := by
    apply Finset.sum_subset
    · intro d hd
      rw [MvPolynomial.mem_support_iff, mv_coeff_add] at hd
      rw [Finset.mem_union, MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff]
      by_contra h; push Not at h; exact hd (by rw [h.1, h.2, add_zero])
    · intro d _ hnd; rw [MvPolynomial.notMem_support_iff.mp hnd, map_zero, ite_self]
  have h2 : (∑ d ∈ f.support, if (mvSplitP p d).2 = q then frobInv p (mvSplitP p d).1 (f.coeff d) else 0) =
      ∑ d ∈ S, if (mvSplitP p d).2 = q then frobInv p (mvSplitP p d).1 (f.coeff d) else 0 := by
    apply Finset.sum_subset Finset.subset_union_left
    intro d _ hnd; rw [MvPolynomial.notMem_support_iff.mp hnd, map_zero, ite_self]
  have h3 : (∑ d ∈ g.support, if (mvSplitP p d).2 = q then frobInv p (mvSplitP p d).1 (g.coeff d) else 0) =
      ∑ d ∈ S, if (mvSplitP p d).2 = q then frobInv p (mvSplitP p d).1 (g.coeff d) else 0 := by
    apply Finset.sum_subset Finset.subset_union_right
    intro d _ hnd; rw [MvPolynomial.notMem_support_iff.mp hnd, map_zero, ite_self]
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro d _
  rw [mv_coeff_add, map_add]; split_ifs <;> simp

lemma mvAsReduce_zcast_smul {k : ℕ} (c : ZMod p) (f : MvPolynomial (Fin k) L) :
    mvAsReduce p (MvPolynomial.C (zcast p c) * f) = MvPolynomial.C (zcast p c) * mvAsReduce p f := by
  classical
  ext q
  rw [mvAsReduce_coeff, MvPolynomial.coeff_C_mul, mvAsReduce_coeff, Finset.mul_sum]
  have hsub : (MvPolynomial.C (zcast p c) * f).support ⊆ f.support := by
    intro d hd
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hd
    exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hd)
  rw [Finset.sum_subset hsub (fun d _ hnd => by
    rw [MvPolynomial.notMem_support_iff.mp hnd, map_zero, ite_self])]
  apply Finset.sum_congr rfl; intro d _
  rw [MvPolynomial.coeff_C_mul, map_mul, frobInv_zcast]; split_ifs <;> simp

lemma mvAsReduce_sub {k : ℕ} (f g : MvPolynomial (Fin k) L) :
    mvAsReduce p (f - g) = mvAsReduce p f - mvAsReduce p g := by
  have h1 : f - g + g = f := sub_add_cancel f g
  have h2 := congrArg (mvAsReduce p) h1
  rw [mvAsReduce_add] at h2
  exact eq_sub_of_add_eq h2

lemma mvAsReduce_sum {k : ℕ} {ι : Type*} (s : Finset ι) (g : ι → MvPolynomial (Fin k) L) :
    mvAsReduce p (∑ i ∈ s, g i) = ∑ i ∈ s, mvAsReduce p (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvAsReduce_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mvAsReduce_add, ih]

lemma mvAsReduce_coeff_zero {k : ℕ} (f : MvPolynomial (Fin k) L) :
    (mvAsReduce p f).coeff 0 = f.coeff 0 := by
  rw [mvAsReduce_coeff]
  by_cases h0 : (0 : Fin k →₀ ℕ) ∈ f.support
  · rw [Finset.sum_eq_single 0]
    · rw [mvSplitP_zero, ite_eq_left_iff.mpr fun h => absurd rfl h, frobInv_zero]
    · intro d _ hd0
      exact ite_eq_right_iff.mpr (fun h => absurd h (mvSplitP_snd_ne_zero p hd0))
    · intro h; exact (h h0).elim
  · rw [MvPolynomial.notMem_support_iff.mp h0]
    apply Finset.sum_eq_zero; intro d hd
    have hd0 : d ≠ 0 := fun h => h0 (h ▸ hd)
    exact ite_eq_right_iff.mpr (fun h => absurd h (mvSplitP_snd_ne_zero p hd0))

lemma mvAsReduce_coeff_all_dvd {k : ℕ} (f : MvPolynomial (Fin k) L)
    {q : Fin k →₀ ℕ} (hq0 : q ≠ 0) (hdvd : ∀ i : Fin k, p ∣ q i) :
    (mvAsReduce p f).coeff q = 0 := by
  rw [mvAsReduce_coeff]
  apply Finset.sum_eq_zero; intro d _
  split_ifs with heq
  · by_cases hd0 : d = 0
    · subst hd0; rw [mvSplitP_zero] at heq; exact absurd heq.symm hq0
    · obtain ⟨i, hi⟩ := mvSplitP_spec_prim p hd0
      rw [heq] at hi; exact absurd (hdvd i) hi
  · rfl

lemma mvAsReduce_idempotent {k : ℕ} (f : MvPolynomial (Fin k) L) :
    mvAsReduce p (mvAsReduce p f) = mvAsReduce p f := by
  have hdef : mvAsReduce p f = ∑ d ∈ f.support, MvPolynomial.monomial (mvSplitP p d).2 (frobInv p (mvSplitP p d).1 (f.coeff d)) := rfl
  conv_lhs => rw [hdef]
  rw [mvAsReduce_sum]
  conv_rhs => rw [hdef]
  apply Finset.sum_congr rfl; intro d _
  rw [mvAsReduce_monomial]
  by_cases hd0 : d = 0
  · subst hd0; simp [mvSplitP_zero, frobInv_zero]
  · rw [mvSplitP_of_prim p (mvSplitP_spec_prim p hd0), frobInv_zero]

lemma mvAsReduceU_eval_zero {k : ℕ} (f : MvPolynomial (Fin k) L) :
    MvPolynomial.eval (0 : Fin k → L) (mvAsReduceU p f) = 0 := by
  unfold mvAsReduceU
  rw [map_sum]; apply Finset.sum_eq_zero; intro d _
  rw [map_sum]; apply Finset.sum_eq_zero; intro s hs
  rw [Finset.mem_range] at hs
  have hd0 : d ≠ 0 := by intro h0; subst h0; rw [mvSplitP_zero] at hs; omega
  obtain ⟨i, hi⟩ := mvSplitP_spec_prim p hd0
  have hqi : (mvSplitP p d).2 i ≠ 0 := fun h0 => hi (h0 ▸ dvd_zero p)
  have hpos : (p ^ s • (mvSplitP p d).2) i ≠ 0 := by
    simp only [Finsupp.smul_apply, smul_eq_mul]
    exact mul_ne_zero (pow_ne_zero s (Fact.out : p.Prime).ne_zero) hqi
  rw [MvPolynomial.eval_monomial]
  have hprod0 : (p ^ s • (mvSplitP p d).2).prod (fun n e => (0 : Fin k → L) n ^ e) = 0 := by
    unfold Finsupp.prod
    exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hpos) (zero_pow hpos)
  rw [hprod0, mul_zero]

lemma wp_mvAsReduceU {k : ℕ} (f : MvPolynomial (Fin k) L) :
    wp p (mvAsReduceU p f) = f - mvAsReduce p f := by
  have : CharP (MvPolynomial (Fin k) L) p := charP_mvPoly p k
  unfold mvAsReduceU
  rw [wp_sum]
  have hrhs : f - mvAsReduce p f = ∑ d ∈ f.support,
      (MvPolynomial.monomial d (f.coeff d) - MvPolynomial.monomial (mvSplitP p d).2 (frobInv p (mvSplitP p d).1 (f.coeff d))) := by
    rw [Finset.sum_sub_distrib, ← MvPolynomial.as_sum f]; rfl
  rw [hrhs]
  apply Finset.sum_congr rfl; intro d _
  rw [wp_sum]
  set e := (mvSplitP p d).1
  set q := (mvSplitP p d).2
  have hterm : ∀ s ∈ Finset.range e,
      wp p (MvPolynomial.monomial (p ^ s • q) (frobInv p (e - s) (f.coeff d))) =
        MvPolynomial.monomial (p ^ (s + 1) • q) (frobInv p (e - (s + 1)) (f.coeff d)) -
        MvPolynomial.monomial (p ^ s • q) (frobInv p (e - s) (f.coeff d)) := by
    intro s hs
    rw [Finset.mem_range] at hs
    unfold wp
    rw [MvPolynomial.monomial_pow]
    congr 1
    have hsm : p • (p ^ s • q) = p ^ (s + 1) • q := by
      ext i; simp [pow_succ', mul_assoc]
    have hfi : (frobInv p (e - s) (f.coeff d)) ^ p = frobInv p (e - (s + 1)) (f.coeff d) := by
      have heq : e - s = (e - (s + 1)) + 1 := by omega
      rw [heq, frobInv_succ]
      exact (frobeniusEquiv L p).apply_symm_apply _
    rw [hsm, hfi]
  rw [Finset.sum_congr rfl hterm]
  have htele := Finset.sum_range_sub (fun s => MvPolynomial.monomial (p ^ s • q) (frobInv p (e - s) (f.coeff d))) e
  rw [htele, Nat.sub_self, frobInv_zero, Nat.sub_zero, pow_zero, one_smul]
  have hdq : p ^ e • q = d := (mvSplitP_spec_eq p d).symm
  rw [hdq]

lemma mvAsReduce_wp_eq_zero_of_coeff_zero {k : ℕ} (u : MvPolynomial (Fin k) L)
    (hu0 : u.coeff 0 = 0) :
    mvAsReduce p (wp p u) = 0 := by
  have : CharP (MvPolynomial (Fin k) L) p := charP_mvPoly p k
  have hwp_sum : wp p u = ∑ d ∈ u.support,
      (MvPolynomial.monomial (p • d) ((u.coeff d) ^ p) - MvPolynomial.monomial d (u.coeff d)) := by
    conv_lhs => rw [u.as_sum, wp_sum]
    apply Finset.sum_congr rfl; intro d _
    unfold wp; rw [MvPolynomial.monomial_pow]
  rw [hwp_sum, mvAsReduce_sum]
  apply Finset.sum_eq_zero; intro d hd
  have hd0 : d ≠ 0 := fun h0 => (MvPolynomial.mem_support_iff.mp hd) (h0 ▸ hu0)
  rw [mvAsReduce_sub, mvAsReduce_monomial, mvAsReduce_monomial, mvSplitP_p_smul p hd0]
  have hfi : frobInv p ((mvSplitP p d).1 + 1) ((u.coeff d) ^ p) = frobInv p (mvSplitP p d).1 (u.coeff d) := by
    rw [frobInv_add]
    have h1 : frobInv p 1 ((u.coeff d) ^ p) = u.coeff d := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, frobInv_succ, frobInv_zero]
      exact (frobeniusEquiv L p).symm_apply_apply (u.coeff d)
    rw [h1]
  rw [hfi, sub_self]

omit [PerfectRing L p] in
lemma wp_mvPoly_eq_zero_iff {k : ℕ} {u : MvPolynomial (Fin k) L} (hu0 : u.coeff 0 = 0) :
    wp p u = 0 ↔ u = 0 := by
  have : CharP (MvPolynomial (Fin k) L) p := charP_mvPoly p k
  constructor
  · intro hwp
    by_contra hu_ne
    have hne : u.support.Nonempty := by
      rcases Finset.eq_empty_or_nonempty u.support with h | h
      · exact absurd (MvPolynomial.support_eq_empty.mp h) hu_ne
      · exact h
    set S := u.support.image (fun d => ∑ i : Fin k, d i)
    have hSne : S.Nonempty := hne.image _
    set M := S.max' hSne
    obtain ⟨d, hd_supp, hd_sum⟩ := Finset.mem_image.mp (Finset.max'_mem S hSne)
    change ∑ i : Fin k, d i = M at hd_sum
    have hd0 : d ≠ 0 := fun h0 => (MvPolynomial.mem_support_iff.mp hd_supp) (h0 ▸ hu0)
    have hM_pos : 1 ≤ M := by
      rw [← hd_sum]
      have : ∃ i : Fin k, d i ≠ 0 := by
        by_contra hall; push Not at hall; exact hd0 (Finsupp.ext hall)
      obtain ⟨i, hi⟩ := this
      have hle : d i ≤ ∑ j : Fin k, d j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hup_eq : u ^ p = u := sub_eq_zero.mp hwp
    have hup_coeff : (u ^ p).coeff (p • d) = (u.coeff d) ^ p := by
      conv_lhs => rw [u.as_sum, sum_pow_char]
      rw [MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single d]
      · rw [MvPolynomial.monomial_pow, MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr fun h => absurd rfl h]
      · intro d' _ hd'ne
        rw [MvPolynomial.monomial_pow, MvPolynomial.coeff_monomial]
        refine ite_eq_right_iff.mpr fun h => absurd ?_ hd'ne
        ext i
        have hi := congrArg (fun f : Fin k →₀ ℕ => f i) h
        simp only [Finsupp.smul_apply, smul_eq_mul] at hi
        exact Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos hi
      · intro h; exact (h hd_supp).elim
    have hpd_supp : p • d ∈ u.support := by
      rw [← hup_eq, MvPolynomial.mem_support_iff, hup_coeff]
      exact pow_ne_zero p (MvPolynomial.mem_support_iff.mp hd_supp)
    have hle_M : ∑ i : Fin k, (p • d) i ≤ M := Finset.le_max' S _ (Finset.mem_image_of_mem _ hpd_supp)
    have hsum_pd : ∑ i : Fin k, (p • d) i = p * M := by
      rw [← hd_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; simp
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    rw [hsum_pd] at hle_M
    have : 2 * M ≤ p * M := Nat.mul_le_mul_right M hp2
    omega
  · intro h; subst h; exact wp_zero p

end MvAsReduceCore

/-- Weighted degree `∑ i, d_i * r_i` of multi-index `d : Fin k →₀ ℕ` at polydisk radius vector `r : Fin k → ℝ`. -/
def mvDotR {k : ℕ} (d : Fin k →₀ ℕ) (r : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, (d i : ℝ) * r i

omit [Field L] [Fact p.Prime] [CharP L p] in
lemma mvDotR_zero {k : ℕ} (r : Fin k → ℝ) : mvDotR (0 : Fin k →₀ ℕ) r = 0 := by
  unfold mvDotR; simp

omit [Field L] [Fact p.Prime] [CharP L p] in
lemma mvDotR_add {k : ℕ} (d₁ d₂ : Fin k →₀ ℕ) (r : Fin k → ℝ) :
    mvDotR (d₁ + d₂) r = mvDotR d₁ r + mvDotR d₂ r := by
  unfold mvDotR; rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; simp [add_mul]

omit [Field L] [Fact p.Prime] [CharP L p] in
lemma mvDotR_smul {k : ℕ} (c : ℕ) (d : Fin k →₀ ℕ) (r : Fin k → ℝ) :
    mvDotR (c • d) r = (c : ℝ) * mvDotR d r := by
  unfold mvDotR; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; simp [mul_assoc]

/-- **Multivariable Polydisk Ball Subring `𝒪_{L[X_1,...,X_k], r}`:**
Polynomials whose `d`-th coefficient has valuation `≥ -∑ i, d_i * r_i` for ALL `d : Fin k →₀ ℕ`. -/
def mvPolyBallSubring {k : ℕ} (r : Fin k → ℝ) : Subring (MvPolynomial (Fin k) L) where
  carrier := { f | ∀ d : Fin k →₀ ℕ, HasValGe v (f.coeff d) (-mvDotR d r) }
  mul_mem' := fun {f g} hf hg n => by
    classical
    rw [MvPolynomial.coeff_mul]
    apply hasValGe_sum; intro x hx
    have hsum : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hm := CoupledAS.hasValGe_mul v (hf x.1) (hg x.2)
    apply CoupledAS.hasValGe_mono v _ hm
    rw [← hsum, mvDotR_add]; ring_nf; exact le_rfl
  one_mem' := fun d => by
    classical
    change HasValGe v ((1 : MvPolynomial (Fin k) L).coeff d) (-mvDotR d r)
    rw [MvPolynomial.coeff_one]
    split_ifs with h0
    · subst h0; rw [mvDotR_zero, neg_zero]; exact Or.inr (le_of_eq (addVal_one v).symm)
    · exact hasValGe_zero v _
  add_mem' := fun {f g} hf hg d => by
    rw [mv_coeff_add]; exact CoupledAS.hasValGe_add v (hf d) (hg d)
  zero_mem' := fun d => by rw [mv_coeff_zero]; exact hasValGe_zero v _
  neg_mem' := fun {f} hf d => by rw [MvPolynomial.coeff_neg]; exact CoupledAS.hasValGe_neg v (hf d)

lemma mvPolyBallSubring_mvAsReduce [PerfectRing L p] {k : ℕ} {r : Fin k → ℝ}
    {f : MvPolynomial (Fin k) L} (hf : f ∈ mvPolyBallSubring v r) :
    mvAsReduce p f ∈ mvPolyBallSubring v r := by
  intro q
  rw [mvAsReduce_coeff]
  apply hasValGe_sum; intro d _
  split_ifs with hq
  · have hfi := hasValGe_frobInv v p (mvSplitP p d).1 (hf d)
    apply CoupledAS.hasValGe_mono v _ hfi
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    have hpow_pos : (0 : ℝ) < (p : ℝ) ^ (mvSplitP p d).1 := pow_pos hp_pos _
    rw [le_div_iff₀ hpow_pos]
    have hd_eq := mvSplitP_spec_eq p d
    have hdot : mvDotR d r = ((p ^ (mvSplitP p d).1 : ℕ) : ℝ) * mvDotR q r := by
      conv_lhs => rw [hd_eq, hq, mvDotR_smul]
    rw [hdot]; push_cast; ring_nf; exact le_rfl
  · exact hasValGe_zero v _

lemma mvPolyBallSubring_mvAsReduceU [PerfectRing L p] {k : ℕ} {r : Fin k → ℝ}
    {f : MvPolynomial (Fin k) L} (hf : f ∈ mvPolyBallSubring v r) :
    mvAsReduceU p f ∈ mvPolyBallSubring v r := by
  intro q
  unfold mvAsReduceU
  rw [MvPolynomial.coeff_sum]
  apply hasValGe_sum; intro d _
  rw [MvPolynomial.coeff_sum]
  apply hasValGe_sum; intro s hs
  rw [Finset.mem_range] at hs
  rw [MvPolynomial.coeff_monomial]
  split_ifs with hq
  · have hfi := hasValGe_frobInv v p ((mvSplitP p d).1 - s) (hf d)
    apply CoupledAS.hasValGe_mono v _ hfi
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    have hpow_pos : (0 : ℝ) < (p : ℝ) ^ ((mvSplitP p d).1 - s) := pow_pos hp_pos _
    rw [le_div_iff₀ hpow_pos]
    have hd_eq := mvSplitP_spec_eq p d
    have hdot_d : mvDotR d r = ((p ^ (mvSplitP p d).1 : ℕ) : ℝ) * mvDotR (mvSplitP p d).2 r := by
      conv_lhs => rw [hd_eq, mvDotR_smul]
    have hdot_q : mvDotR q r = ((p ^ s : ℕ) : ℝ) * mvDotR (mvSplitP p d).2 r := by
      rw [← hq, mvDotR_smul]
    rw [hdot_d, hdot_q]
    have hpow_mul : (p : ℝ) ^ s * (p : ℝ) ^ ((mvSplitP p d).1 - s) = (p : ℝ) ^ (mvSplitP p d).1 := by
      rw [← pow_add, Nat.add_sub_cancel' hs.le]
    push_cast
    have heq : -((p : ℝ) ^ s * mvDotR (mvSplitP p d).2 r) * (p : ℝ) ^ ((mvSplitP p d).1 - s) =
        -((p : ℝ) ^ (mvSplitP p d).1 * mvDotR (mvSplitP p d).2 r) := by
      calc -((p : ℝ) ^ s * mvDotR (mvSplitP p d).2 r) * (p : ℝ) ^ ((mvSplitP p d).1 - s)
          = -(((p : ℝ) ^ s * (p : ℝ) ^ ((mvSplitP p d).1 - s)) * mvDotR (mvSplitP p d).2 r) := by ring
        _ = -((p : ℝ) ^ (mvSplitP p d).1 * mvDotR (mvSplitP p d).2 r) := by rw [hpow_mul]
    rw [heq]
  · exact hasValGe_zero v _

/-- Multivariable shift ring hom `f(X) ↦ f(x₀ + X)` on `MvPolynomial (Fin k) L`. -/
def mvShiftPolyHom {k : ℕ} (x₀ : Fin k → L) : MvPolynomial (Fin k) L →+* MvPolynomial (Fin k) L :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.C (x₀ i) + MvPolynomial.X i)

/-- Multivariable polynomial shift `f(x₀ + X)`. -/
def mvShiftPoly {k : ℕ} (f : MvPolynomial (Fin k) L) (x₀ : Fin k → L) : MvPolynomial (Fin k) L :=
  mvShiftPolyHom x₀ f

omit [Fact p.Prime] [CharP L p] in
lemma mvShiftPoly_eval {k : ℕ} (f : MvPolynomial (Fin k) L) (x₀ z : Fin k → L) :
    MvPolynomial.eval z (mvShiftPoly f x₀) = MvPolynomial.eval (fun i => x₀ i + z i) f := by
  unfold mvShiftPoly mvShiftPolyHom
  induction f using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval_C, MvPolynomial.eval_C]
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, map_mul, hf, MvPolynomial.eval₂Hom_X', map_add,
      MvPolynomial.eval_C, MvPolynomial.eval_X, MvPolynomial.eval_X]

/-- Multivariable `W_1`-collapse on the open polydisk `B°(0, r)`:
every nonzero primitive monomial of `mvAsReduce p f` has valuation `≥ -∑ i, d_i * r_i`. -/
def IsMvCollapsedAt [PerfectRing L p] {k : ℕ} (f : MvPolynomial (Fin k) L) (r : Fin k → ℝ) : Prop :=
  ∀ d : Fin k →₀ ℕ, d ≠ 0 → (∃ i : Fin k, ¬ (p ∣ d i)) →
    HasValGe v ((mvAsReduce p f).coeff d) (-mvDotR d r)

lemma isMvCollapsedAt_zero [PerfectRing L p] {k : ℕ} (r : Fin k → ℝ) :
    IsMvCollapsedAt v p (0 : MvPolynomial (Fin k) L) r := by
  intro d _ _; rw [mvAsReduce_zero, mv_coeff_zero]; exact hasValGe_zero v _

lemma isMvCollapsedAt_add [PerfectRing L p] {k : ℕ} {f g : MvPolynomial (Fin k) L} {r : Fin k → ℝ}
    (hf : IsMvCollapsedAt v p f r) (hg : IsMvCollapsedAt v p g r) :
    IsMvCollapsedAt v p (f + g) r := by
  intro d hd hprim
  rw [mvAsReduce_add, mv_coeff_add]
  exact CoupledAS.hasValGe_add v (hf d hd hprim) (hg d hd hprim)

lemma isMvCollapsedAt_zcast_smul [PerfectRing L p] {k : ℕ} (c : ZMod p)
    {f : MvPolynomial (Fin k) L} {r : Fin k → ℝ} (hf : IsMvCollapsedAt v p f r) :
    IsMvCollapsedAt v p (MvPolynomial.C (zcast p c) * f) r := by
  intro d hd hprim
  rw [mvAsReduce_zcast_smul, MvPolynomial.coeff_C_mul]
  have hz : HasValGe v (zcast p c : L) 0 := by
    by_cases hc : c = 0
    · subst hc; rw [zcast_zero]; exact hasValGe_zero v _
    · right; exact le_of_eq (addVal_zcast_eq_zero_of_ne v p hc).symm
  simpa using CoupledAS.hasValGe_mul v hz (hf d hd hprim)

/-- `𝔽_p`-linear combination of `m` multivariable polynomials. -/
def mvLinComb {k m : ℕ} (F : Fin m → MvPolynomial (Fin k) L) (c : Fin m → ZMod p) :
    MvPolynomial (Fin k) L :=
  ∑ i : Fin m, MvPolynomial.C (zcast p (c i)) * F i

/-- The `𝔽_p`-subspace of `W_1`-collapsed linear combinations on the open polydisk `B°(0, r)`. -/
def mvCollapsedSubspace [PerfectRing L p] {k m : ℕ}
    (F : Fin m → MvPolynomial (Fin k) L) (r : Fin k → ℝ) :
    Submodule (ZMod p) (Fin m → ZMod p) where
  carrier := { c | IsMvCollapsedAt v p (mvLinComb p F c) r }
  zero_mem' := by
    change IsMvCollapsedAt v p (mvLinComb p F 0) r
    have h0 : mvLinComb p F 0 = 0 := by unfold mvLinComb; simp
    rw [h0]; exact isMvCollapsedAt_zero v p r
  add_mem' := fun {a b} ha hb => by
    change IsMvCollapsedAt v p (mvLinComb p F (a + b)) r
    have hadd : mvLinComb p F (a + b) = mvLinComb p F a + mvLinComb p F b := by
      unfold mvLinComb; rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; simp [add_mul]
    rw [hadd]; exact isMvCollapsedAt_add v p ha hb
  smul_mem' := fun a {c} hc => by
    change IsMvCollapsedAt v p (mvLinComb p F (a • c)) r
    have hsm : mvLinComb p F (a • c) = MvPolynomial.C (zcast p a) * mvLinComb p F c := by
      unfold mvLinComb; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
    rw [hsm]; exact isMvCollapsedAt_zcast_smul v p a hc

lemma mv_eval_isMvCollapsedAt_asEq [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    {k : ℕ} {f : MvPolynomial (Fin k) L} {r : Fin k → ℝ}
    (hcol : IsMvCollapsedAt v p f r) {z : Fin k → L} (hz : ∀ i : Fin k, HasValGt v (z i) (r i)) :
    ASEq p (MvPolynomial.eval z f) (MvPolynomial.eval 0 f) := by
  have : CharP (MvPolynomial (Fin k) L) p := charP_mvPoly p k
  have hred_eq : ASEq p (MvPolynomial.eval z f) (MvPolynomial.eval z (mvAsReduce p f)) := by
    refine ⟨MvPolynomial.eval z (mvAsReduceU p f), ?_⟩
    have h := congrArg (MvPolynomial.eval z) (wp_mvAsReduceU p f)
    simpa [wp] using h
  have hconst : MvPolynomial.eval 0 f = (mvAsReduce p f).coeff 0 := by
    rw [mvAsReduce_coeff_zero]
    conv_lhs => rw [f.as_sum, map_sum]
    by_cases h0 : (0 : Fin k →₀ ℕ) ∈ f.support
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro d _ hd0
        rw [MvPolynomial.eval_monomial]
        have : ∃ i : Fin k, d i ≠ 0 := by
          by_contra hall; push Not at hall; exact hd0 (Finsupp.ext hall)
        obtain ⟨i, hi⟩ := this
        have hp0 : d.prod (fun n e => (0 : Fin k → L) n ^ e) = 0 := by
          unfold Finsupp.prod
          exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) (zero_pow hi)
        rw [hp0, mul_zero]
      · intro h; exact (h h0).elim
    · rw [MvPolynomial.notMem_support_iff.mp h0]
      apply Finset.sum_eq_zero; intro d hd
      have hd0 : d ≠ 0 := fun h => h0 (h ▸ hd)
      rw [MvPolynomial.eval_monomial]
      have : ∃ i : Fin k, d i ≠ 0 := by
        by_contra hall; push Not at hall; exact hd0 (Finsupp.ext hall)
      obtain ⟨i, hi⟩ := this
      have hp0 : d.prod (fun n e => (0 : Fin k → L) n ^ e) = 0 := by
        unfold Finsupp.prod
        exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) (zero_pow hi)
      rw [hp0, mul_zero]
  apply asEq_trans p hred_eq
  rw [hconst]; unfold ASEq
  apply hHensel
  rw [val_lt_one_iff_hasValGt_zero]
  set g := mvAsReduce p f
  have hdiff : MvPolynomial.eval z g - g.coeff 0 =
      ∑ d ∈ g.support.erase 0, g.coeff d * d.prod (fun i e => z i ^ e) := by
    conv_lhs => arg 1; rw [g.as_sum, map_sum]
    by_cases h0 : (0 : Fin k →₀ ℕ) ∈ g.support
    · rw [← Finset.add_sum_erase _ _ h0]; simp [MvPolynomial.eval_monomial]
    · rw [Finset.erase_eq_of_notMem h0, MvPolynomial.notMem_support_iff.mp h0, sub_zero]
      apply Finset.sum_congr rfl; intro d _; rw [MvPolynomial.eval_monomial]
  rw [hdiff]
  apply hasValGt_sum; intro d hd
  have ⟨hd0, hd_supp⟩ := Finset.mem_erase.mp hd
  have hprim : ∃ i : Fin k, ¬ (p ∣ d i) := by
    by_contra hall; push Not at hall
    exact (MvPolynomial.mem_support_iff.mp hd_supp) (mvAsReduce_coeff_all_dvd p f hd0 hall)
  have hc_ge : HasValGe v (g.coeff d) (-mvDotR d r) := hcol d hd0 hprim
  have hprod_gt : HasValGt v (d.prod (fun i e => z i ^ e)) (mvDotR d r) := by
    have hprod_eq : d.prod (fun i e => z i ^ e) = ∏ i : Fin k, z i ^ (d i) := by
      unfold Finsupp.prod
      exact Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
        dsimp only; rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
    rw [hprod_eq]
    have hex : ∃ i₀ : Fin k, 1 ≤ d i₀ := by
      obtain ⟨i₀, hi₀⟩ := hprim
      exact ⟨i₀, Nat.pos_of_ne_zero fun h0 => hi₀ (h0 ▸ dvd_zero p)⟩
    obtain ⟨i₀, hi₀⟩ := hex
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have h1 : HasValGt v (z i₀ ^ d i₀) ((d i₀ : ℝ) * r i₀) := hasValGt_pow v (hz i₀) hi₀
    have h2 : HasValGe v (∏ i ∈ Finset.univ.erase i₀, z i ^ d i) (∑ i ∈ Finset.univ.erase i₀, (d i : ℝ) * r i) := by
      have hgen : ∀ s : Finset (Fin k),
          HasValGe v (∏ i ∈ s, z i ^ d i) (∑ i ∈ s, (d i : ℝ) * r i) := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp; exact Or.inr (le_of_eq (addVal_one v).symm)
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha]
          have hza : HasValGe v (z a ^ d a) ((d a : ℝ) * r a) :=
            CoupledAS.hasValGe_pow v (hasValGt_imp_hasValGe v (hz a)) (d a)
          exact CoupledAS.hasValGe_mul v hza ih
      exact hgen _
    have hm := hasValGt_mul_of_gt_ge v h1 h2
    apply hasValGt_mono v _ hm
    unfold mvDotR; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hm := hasValGt_mul_of_ge_gt v hc_ge hprod_gt
  exact hasValGt_mono v (by linarith) hm

end Target2CMultivariableCore

section Target2CMonomialCurve

variable {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p]

omit [Field L] [CharP L p] in
/-- **Airtight Monomial-Curve Weight Scaling Uniqueness (`exists_monomial_curve_weights_scale_unique`):**
For EVERY prime `p` and EVERY `k, D : ℕ`, there exist positive integer weights `w : Fin k → ℕ`
(`∀ i, 1 ≤ w i`) such that for ALL multi-indices `d₁, d₂ : Fin k →₀ ℕ` bounded by `D` and ALL `e : ℕ`:
$$p^e \cdot \sum_{i : \mathrm{Fin}\,k} d_1(i) w(i) = \sum_{i : \mathrm{Fin}\,k} d_2(i) w(i)
  \implies d_2 = p^e \bullet d_1.$$
In particular, distinct primitive multi-indices in `{0, ..., D}^k` NEVER share the same `p`-free part! -/
theorem exists_monomial_curve_weights_scale_unique (k D : ℕ) :
    ∃ w : Fin k → ℕ, (∀ i, 1 ≤ w i) ∧
      ∀ (d₁ d₂ : Fin k →₀ ℕ) (e : ℕ),
        (∀ i, d₁ i ≤ D) → (∀ i, d₂ i ≤ D) →
        p ^ e * (∑ i : Fin k, d₁ i * w i) = ∑ i : Fin k, d₂ i * w i →
        d₂ = p ^ e • d₁ := by
  have hp_gt1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  induction k with
  | zero =>
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun d₁ d₂ e _ _ _ => ?_⟩
    ext i; exact Fin.elim0 i
  | succ k ih =>
    obtain ⟨w_prev, hw_pos, hw_uniq⟩ := ih
    let S : ℕ := D * ∑ i : Fin k, w_prev i
    let M : ℕ := p * (D * S + 1) + 1
    let w_last : ℕ := p ^ (S + 1) * M
    have hM_pos : 0 < M := by dsimp only [M]; omega
    have hM_not_dvd : ¬ (p ∣ M) := by
      intro hdvd
      have h1 : p ∣ p * (D * S + 1) := dvd_mul_right p _
      have h2 : p ∣ 1 := (Nat.dvd_add_right h1).mp hdvd
      exact (Fact.out : p.Prime).not_dvd_one h2
    have hS_lt_M : S < M := by
      dsimp only [M]
      by_cases hD0 : D = 0
      · have hS0 : S = 0 := by dsimp only [S]; rw [hD0, zero_mul]
        omega
      · have h1 : S ≤ D * S := Nat.le_mul_of_pos_left S (Nat.pos_of_ne_zero hD0)
        have h2 : D * S + 1 ≤ p * (D * S + 1) := Nat.le_mul_of_pos_left _ hp_pos
        omega
    have hDS_lt_M : D * S < M := by
      dsimp only [M]
      have h2 : D * S + 1 ≤ p * (D * S + 1) := Nat.le_mul_of_pos_left _ hp_pos
      omega
    have hw_last_ge_M : M ≤ w_last := by
      dsimp only [w_last]
      exact Nat.le_mul_of_pos_left M (pow_pos hp_pos _)
    have hw_last_pos : 1 ≤ w_last := by omega
    let w : Fin (k + 1) → ℕ := Fin.snoc w_prev w_last
    refine ⟨w, fun i => ?_, fun d₁ d₂ e hd₁ hd₂ heq => ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [w] using hw_last_pos
      · simpa [w] using hw_pos j
    · let d₁' : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => d₁ (Fin.castSucc i))
      let d₂' : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => d₂ (Fin.castSucc i))
      let U₁ : ℕ := ∑ i : Fin k, d₁' i * w_prev i
      let U₂ : ℕ := ∑ i : Fin k, d₂' i * w_prev i
      let a₁ : ℕ := d₁ (Fin.last k)
      let a₂ : ℕ := d₂ (Fin.last k)
      have hU₁_le : U₁ ≤ S := by
        dsimp only [U₁, S]; rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro i _
        exact Nat.mul_le_mul_right _ (hd₁ (Fin.castSucc i))
      have hU₂_le : U₂ ≤ S := by
        dsimp only [U₂, S]; rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro i _
        exact Nat.mul_le_mul_right _ (hd₂ (Fin.castSucc i))
      have ha₁_le : a₁ ≤ D := hd₁ (Fin.last k)
      have ha₂_le : a₂ ≤ D := hd₂ (Fin.last k)
      have hsum1 : ∑ i : Fin (k + 1), d₁ i * w i = U₁ + a₁ * w_last := by
        rw [Fin.sum_univ_castSucc]; simp [w, U₁, d₁', a₁]
      have hsum2 : ∑ i : Fin (k + 1), d₂ i * w i = U₂ + a₂ * w_last := by
        rw [Fin.sum_univ_castSucc]; simp [w, U₂, d₂', a₂]
      rw [hsum1, hsum2] at heq
      have hfinish : a₂ = p ^ e * a₁ → U₂ = p ^ e * U₁ → d₂ = p ^ e • d₁ := by
        intro ha hU
        have hd'_eq : d₂' = p ^ e • d₁' := hw_uniq d₁' d₂' e
          (fun i => hd₁ (Fin.castSucc i)) (fun i => hd₂ (Fin.castSucc i)) hU.symm
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [a₁, a₂, Finsupp.smul_apply, smul_eq_mul] using ha
        · have hj := congrArg (fun f : Fin k →₀ ℕ => f j) hd'_eq
          simpa [d₁', d₂', Finsupp.smul_apply, smul_eq_mul] using hj
      by_cases ha₁0 : a₁ = 0
      · by_cases ha₂0 : a₂ = 0
        · apply hfinish (by simp [ha₁0, ha₂0])
          rw [ha₁0, ha₂0, zero_mul, add_zero, add_zero] at heq; exact heq.symm
        · -- Case D: `a₁ = 0, a₂ > 0`: compare `p`-free parts!
          exfalso
          rw [ha₁0, zero_mul, add_zero] at heq
          have ha₂_pos : 1 ≤ a₂ := Nat.pos_of_ne_zero ha₂0
          have hN2_pos : 0 < U₂ + a₂ * w_last := by
            have : 1 ≤ a₂ * w_last := Nat.mul_pos ha₂_pos hw_last_pos
            omega
          have hU1_ne : U₁ ≠ 0 := by
            intro h0; rw [h0, mul_zero] at heq; omega
          -- `p`-free part of LHS `p^e * U₁` is `(splitP p U₁).2 ≤ U₁ ≤ S`:
          have hsp_lhs : (splitP p (p ^ e * U₁)).2 = (splitP p U₁).2 := by
            set e₁ := (splitP p U₁).1
            set q₁ := (splitP p U₁).2
            have ⟨h1, h2⟩ := splitP_spec p U₁
            change U₁ = p ^ e₁ * q₁ at h1
            change U₁ ≠ 0 → ¬ (p ∣ q₁) at h2
            have hpeU_ne : p ^ e * U₁ ≠ 0 := mul_ne_zero (pow_ne_zero e hp_pos.ne') hU1_ne
            have huniq := splitP_unique p hpeU_ne (h2 hU1_ne)
              (by rw [h1, ← mul_assoc, ← pow_add] : p ^ e * U₁ = p ^ (e + e₁) * q₁)
            rw [huniq]
          have hq_lhs_le : (splitP p (p ^ e * U₁)).2 ≤ S :=
            le_trans (hsp_lhs ▸ splitP_snd_le p U₁) hU₁_le
          -- `p`-free part of RHS `U₂ + a₂ * w_last` is `≥ M > S`:
          have hq_rhs_ge : M ≤ (splitP p (U₂ + a₂ * w_last)).2 := by
            by_cases hU20 : U₂ = 0
            · rw [hU20, zero_add]
              set ea₂ := (splitP p a₂).1
              set qa₂ := (splitP p a₂).2
              have ⟨h1, h2⟩ := splitP_spec p a₂
              change a₂ = p ^ ea₂ * qa₂ at h1
              change a₂ ≠ 0 → ¬ (p ∣ qa₂) at h2
              have hnd : ¬ (p ∣ qa₂ * M) := fun hd =>
                ((Fact.out : p.Prime).dvd_mul.mp hd).elim (h2 ha₂0) hM_not_dvd
              have heq2 : a₂ * w_last = p ^ (ea₂ + (S + 1)) * (qa₂ * M) := by
                dsimp only [w_last]; rw [h1, pow_add]; ring
              have huniq := splitP_unique p (mul_ne_zero ha₂0 (by omega)) hnd heq2
              rw [huniq]
              exact Nat.le_mul_of_pos_left M (splitP_snd_pos p ha₂0)
            · have ⟨h1, h2⟩ := splitP_spec p U₂
              set e₂ := (splitP p U₂).1
              set q₂ := (splitP p U₂).2
              have he₂_lt : e₂ < S + 1 := by
                have hlt1 : e₂ < p ^ e₂ := Nat.lt_pow_self hp_gt1
                have hle2 : p ^ e₂ ≤ U₂ := by
                  have hq2_pos : 1 ≤ q₂ := splitP_snd_pos p hU20
                  have := Nat.le_mul_of_pos_right (p ^ e₂) hq2_pos
                  rwa [← h1] at this
                omega
              have hsub_pos : 1 ≤ S + 1 - e₂ := by omega
              have hnd : ¬ (p ∣ q₂ + a₂ * p ^ (S + 1 - e₂) * M) := by
                intro hd
                have hp_dvd : p ∣ a₂ * p ^ (S + 1 - e₂) * M := by
                  have hpe : p ∣ p ^ (S + 1 - e₂) := dvd_pow_self p (by omega)
                  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpe a₂) M
                exact h2 hU20 ((Nat.dvd_add_left hp_dvd).mp hd)
              have heq2 : U₂ + a₂ * w_last = p ^ e₂ * (q₂ + a₂ * p ^ (S + 1 - e₂) * M) := by
                dsimp only [w_last]
                have hpow : p ^ (S + 1) = p ^ e₂ * p ^ (S + 1 - e₂) := by
                  rw [← pow_add, Nat.add_sub_cancel' (by omega)]
                rw [h1, hpow]; ring
              have huniq := splitP_unique p hN2_pos.ne' hnd heq2
              rw [huniq]
              have hge1 : 1 ≤ a₂ * p ^ (S + 1 - e₂) := Nat.mul_pos ha₂_pos (pow_pos hp_pos _)
              have hgeM : M ≤ a₂ * p ^ (S + 1 - e₂) * M := Nat.le_mul_of_pos_left M hge1
              omega
          rw [heq] at hq_lhs_le
          omega
      · have ha₁_pos : 1 ≤ a₁ := Nat.pos_of_ne_zero ha₁0
        by_cases ha₂0 : a₂ = 0
        · -- Case B: `a₁ > 0, a₂ = 0`: LHS ≥ w_last > S ≥ RHS!
          exfalso
          rw [ha₂0, zero_mul, add_zero] at heq
          have h1 : w_last ≤ p ^ e * (U₁ + a₁ * w_last) := by
            have hpe1 : 1 ≤ p ^ e := pow_pos hp_pos e
            have h2 : w_last ≤ a₁ * w_last := Nat.le_mul_of_pos_left w_last ha₁_pos
            have h3 : w_last ≤ U₁ + a₁ * w_last := by omega
            exact le_trans h3 (Nat.le_mul_of_pos_left _ hpe1)
          omega
        · -- Case C: `a₁ > 0, a₂ > 0`: `p^e ≤ D` and `w_last > D * S` force `a₂ = p^e * a₁` & `U₂ = p^e * U₁`!
          have hpe_le_D : p ^ e ≤ D := by
            have h1 : p ^ e * w_last ≤ U₂ + a₂ * w_last := by
              rw [← heq]
              have : w_last ≤ U₁ + a₁ * w_last := by
                have := Nat.le_mul_of_pos_left w_last ha₁_pos; omega
              exact Nat.mul_le_mul_left (p ^ e) this
            have h2 : U₂ + a₂ * w_last < (D + 1) * w_last := by
              have h3 : a₂ * w_last ≤ D * w_last := Nat.mul_le_mul_right w_last ha₂_le
              rw [add_mul, one_mul]; omega
            have h3 : p ^ e * w_last < (D + 1) * w_last := lt_of_le_of_lt h1 h2
            have h4 : p ^ e < D + 1 := Nat.lt_of_mul_lt_mul_right h3
            omega
          have ha_eq : a₂ = p ^ e * a₁ := by
            rcases lt_trichotomy a₂ (p ^ e * a₁) with hlt | heqa | hgt
            · exfalso
              have h1 : a₂ + 1 ≤ p ^ e * a₁ := hlt
              have hmul : (a₂ + 1) * w_last ≤ (p ^ e * a₁) * w_last := Nat.mul_le_mul_right w_last h1
              have h2 : (a₂ + 1) * w_last ≤ p ^ e * U₁ + (p ^ e * a₁) * w_last :=
                le_trans hmul (Nat.le_add_left _ _)
              have heq' : p ^ e * U₁ + (p ^ e * a₁) * w_last = U₂ + a₂ * w_last := by
                rw [← heq, mul_add, mul_assoc]
              rw [heq', add_mul, one_mul] at h2
              have hS_lt_w : S < w_last := lt_of_lt_of_le hS_lt_M hw_last_ge_M
              omega
            · exact heqa
            · exfalso
              have h1 : p ^ e * a₁ + 1 ≤ a₂ := hgt
              have hmul : (p ^ e * a₁ + 1) * w_last ≤ a₂ * w_last := Nat.mul_le_mul_right w_last h1
              have h2 : (p ^ e * a₁ + 1) * w_last ≤ U₂ + a₂ * w_last :=
                le_trans hmul (Nat.le_add_left _ _)
              have heq' : U₂ + a₂ * w_last = p ^ e * U₁ + (p ^ e * a₁) * w_last := by
                rw [← heq, mul_add, mul_assoc]
              rw [heq', add_mul, one_mul] at h2
              have h3 : p ^ e * U₁ ≤ D * S := Nat.mul_le_mul hpe_le_D hU₁_le
              have hDS_lt_w : D * S < w_last := lt_of_lt_of_le hDS_lt_M hw_last_ge_M
              omega
          apply hfinish ha_eq
          rw [mul_add, ← mul_assoc, ← ha_eq] at heq
          omega

omit [Field L] [CharP L p] in
/-- Immediate corollary: distinct primitive multi-indices bounded by `D` map to distinct `p`-free parts. -/
theorem exists_monomial_curve_weights_injective (k D : ℕ) :
    ∃ w : Fin k → ℕ, (∀ i, 1 ≤ w i) ∧
      ∀ d₁ d₂ : Fin k →₀ ℕ,
        (∀ i, d₁ i ≤ D) → (∀ i, d₂ i ≤ D) →
        (∃ i, ¬ (p ∣ d₁ i)) → (∃ i, ¬ (p ∣ d₂ i)) →
        (splitP p (∑ i : Fin k, d₁ i * w i)).2 = (splitP p (∑ i : Fin k, d₂ i * w i)).2 →
        d₁ = d₂ := by
  obtain ⟨w, hw_pos, hw_sc⟩ := exists_monomial_curve_weights_scale_unique p k D
  refine ⟨w, hw_pos, fun d₁ d₂ hd₁ hd₂ hpr₁ hpr₂ hq => ?_⟩
  set N₁ := ∑ i : Fin k, d₁ i * w i
  set N₂ := ∑ i : Fin k, d₂ i * w i
  set e₁ := (splitP p N₁).1
  set e₂ := (splitP p N₂).1
  set q₁ := (splitP p N₁).2
  set q₂ := (splitP p N₂).2
  have h1 : N₁ = p ^ e₁ * q₁ := (splitP_spec p N₁).1
  have h2 : N₂ = p ^ e₂ * q₂ := (splitP_spec p N₂).1
  have hq' : q₁ = q₂ := hq
  rcases le_total e₁ e₂ with hle | hle
  · have heq : p ^ (e₂ - e₁) * N₁ = N₂ := by
      rw [h1, h2, hq', ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    have hsc := hw_sc d₁ d₂ (e₂ - e₁) hd₁ hd₂ heq
    by_cases hsub0 : e₂ - e₁ = 0
    · rw [hsub0, pow_zero, one_smul] at hsc; exact hsc.symm
    · exfalso; obtain ⟨i, hi⟩ := hpr₂
      rw [hsc, Finsupp.smul_apply, smul_eq_mul] at hi
      exact hi (dvd_mul_of_dvd_left (dvd_pow_self p hsub0) _)
  · have heq : p ^ (e₁ - e₂) * N₂ = N₁ := by
      rw [h1, h2, hq', ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    have hsc := hw_sc d₂ d₁ (e₁ - e₂) hd₂ hd₁ heq
    by_cases hsub0 : e₁ - e₂ = 0
    · rw [hsub0, pow_zero, one_smul] at hsc; exact hsc
    · exfalso; obtain ⟨i, hi⟩ := hpr₁
      rw [hsc, Finsupp.smul_apply, smul_eq_mul] at hi
      exact hi (dvd_mul_of_dvd_left (dvd_pow_self p hsub0) _)

/-- Monomial-curve ring homomorphism `X_i ↦ a_i * X^{w_i}` from `MvPolynomial (Fin k) L` to `Polynomial L`. -/
def monomialCurveHom {k : ℕ} (a : Fin k → L) (w : Fin k → ℕ) :
    MvPolynomial (Fin k) L →+* Polynomial L :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (a i) * Polynomial.X ^ (w i))

omit [Fact p.Prime] [CharP L p] in
lemma monomialCurveHom_monomial {k : ℕ} (a : Fin k → L) (w : Fin k → ℕ)
    (d : Fin k →₀ ℕ) (c : L) :
    monomialCurveHom a w (MvPolynomial.monomial d c) =
      Polynomial.monomial (∑ i : Fin k, d i * w i) (c * ∏ i : Fin k, a i ^ d i) := by
  unfold monomialCurveHom
  rw [MvPolynomial.eval₂Hom_monomial]
  have hprod : d.prod (fun i n => (Polynomial.C (a i) * Polynomial.X ^ (w i)) ^ n) =
      Polynomial.C (∏ i : Fin k, a i ^ d i) * Polynomial.X ^ (∑ i : Fin k, d i * w i) := by
    unfold Finsupp.prod
    have hsub : ∏ i ∈ d.support, (Polynomial.C (a i) * Polynomial.X ^ (w i)) ^ d i =
        ∏ i : Fin k, (Polynomial.C (a i) * Polynomial.X ^ (w i)) ^ d i :=
      Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
        rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
    rw [hsub]
    have hmul : ∀ i : Fin k, (Polynomial.C (a i) * Polynomial.X ^ (w i)) ^ d i =
        Polynomial.C (a i ^ d i) * Polynomial.X ^ (d i * w i) := by
      intro i; rw [mul_pow, ← map_pow, ← pow_mul, mul_comm (w i) (d i)]
    simp_rw [hmul, Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum]
  rw [hprod, ← mul_assoc, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]

omit [Fact p.Prime] [CharP L p] in
lemma monomialCurveHom_eval {k : ℕ} (a : Fin k → L) (w : Fin k → ℕ)
    (f : MvPolynomial (Fin k) L) (t : L) :
    (monomialCurveHom a w f).eval t = MvPolynomial.eval (fun i => a i * t ^ w i) f := by
  unfold monomialCurveHom
  induction f using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.eval₂Hom_C, Polynomial.eval_C, MvPolynomial.eval_C]
  | add f g hf hg => rw [map_add, Polynomial.eval_add, map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, Polynomial.eval_mul, map_mul, hf, MvPolynomial.eval₂Hom_X', Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, MvPolynomial.eval_X]

omit [Fact p.Prime] [CharP L p] in
lemma monomialCurveHom_eval_zero {k : ℕ} (a : Fin k → L) {w : Fin k → ℕ}
    (hw : ∀ i, 1 ≤ w i) (f : MvPolynomial (Fin k) L) :
    (monomialCurveHom a w f).eval 0 = MvPolynomial.eval 0 f := by
  rw [monomialCurveHom_eval]
  have hfun : (fun i : Fin k => a i * (0 : L) ^ w i) = (0 : Fin k → L) := by
    ext i; rw [zero_pow (by have := hw i; omega), mul_zero]; rfl
  rw [hfun]

omit [Fact p.Prime] [CharP L p] in
lemma addVal_prod_pow {k : ℕ} {a : Fin k → L} (ha : ∀ i, a i ≠ 0) (d : Fin k →₀ ℕ) :
    (∏ i : Fin k, a i ^ d i) ≠ 0 ∧
      addVal v (∏ i : Fin k, a i ^ d i) = ∑ i : Fin k, (d i : ℝ) * addVal v (a i) := by
  have hgen : ∀ s : Finset (Fin k),
      (∏ i ∈ s, a i ^ d i) ≠ 0 ∧
        addVal v (∏ i ∈ s, a i ^ d i) = ∑ i ∈ s, (d i : ℝ) * addVal v (a i) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp [addVal_one]
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      have hne : a i ^ d i ≠ 0 := pow_ne_zero (d i) (ha i)
      refine ⟨mul_ne_zero hne ih.1, ?_⟩
      rw [addVal_mul v hne ih.1, addVal_pow v (ha i) (d i), ih.2]
  exact hgen Finset.univ

omit [Fact p.Prime] [CharP L p] in
/-- **Uniform Polydisk Subring Functoriality (ALL radius signs: negative, mixed, boundary, positive!):**
Whenever `r i ≤ addVal v (a i)` (`a i ≠ 0`) for every `i`, `monomialCurveHom a w` maps
`mvPolyBallSubring v r` into `polyBallSubring v 0`! -/
lemma monomialCurveHom_mem_polyBallSubring {k : ℕ} {a : Fin k → L} {w : Fin k → ℕ} {r : Fin k → ℝ}
    (ha_ne : ∀ i, a i ≠ 0) (ha_ge : ∀ i, r i ≤ addVal v (a i))
    {f : MvPolynomial (Fin k) L} (hf : f ∈ mvPolyBallSubring v r) :
    monomialCurveHom a w f ∈ polyBallSubring v 0 := by
  intro n
  have hsum : monomialCurveHom a w f =
      ∑ d ∈ f.support, Polynomial.monomial (∑ i : Fin k, d i * w i) (f.coeff d * ∏ i : Fin k, a i ^ d i) := by
    conv_lhs => rw [f.as_sum, map_sum]
    apply Finset.sum_congr rfl; intro d _; exact monomialCurveHom_monomial a w d (f.coeff d)
  rw [hsum, coeff_finset_sum]
  apply hasValGe_sum; intro d _
  rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  split_ifs
  · have ⟨hp_ne, hp_val⟩ := addVal_prod_pow v ha_ne d
    have hm := CoupledAS.hasValGe_mul v (hf d) (Or.inr (le_of_eq hp_val.symm))
    apply CoupledAS.hasValGe_mono v _ hm
    rw [mul_zero]
    have hdiff : 0 ≤ ∑ i : Fin k, (d i : ℝ) * (addVal v (a i) - r i) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (by linarith [ha_ge i])
    have heq : ∑ i : Fin k, (d i : ℝ) * (addVal v (a i) - r i) =
        -mvDotR d r + ∑ i : Fin k, (d i : ℝ) * addVal v (a i) := by
      unfold mvDotR; simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]; ring
    linarith
  · exact hasValGe_zero v _

/-- **Uniform Finite-Family Non-Collapse Preservation on a Single Monomial Curve:**
Given ANY finite family `𝒢` of `mvAsReduce`-reduced polynomials that are each NOT `W_1`-collapsed
at `r : Fin k → ℝ`, there exist weights `w` (`∀ i, 1 ≤ w i`) and scaling coefficients `a : Fin k → L`
(`∀ i, a i ≠ 0 ∧ r i < addVal v (a i)`) such that EVERY `g ∈ 𝒢` pulls back via `monomialCurveHom a w`
to a univariate polynomial NOT `W_1`-collapsed at `0`! -/
theorem exists_monomial_curve_preserving_noncollapse [PerfectRing L p]
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {k : ℕ} (r : Fin k → ℝ) (𝒢 : Finset (MvPolynomial (Fin k) L))
    (hred : ∀ g ∈ 𝒢, mvAsReduce p g = g)
    (huncol : ∀ g ∈ 𝒢, ¬ IsMvCollapsedAt v p g r) :
    ∃ (a : Fin k → L) (w : Fin k → ℕ),
      (∀ i, 1 ≤ w i) ∧ (∀ i, a i ≠ 0) ∧ (∀ i, r i < addVal v (a i)) ∧
      (∀ g ∈ 𝒢, ¬ IsCollapsedAt v p (monomialCurveHom a w g) 0) := by
  classical
  -- Choose uniform exponent bound `D` across all `g ∈ 𝒢`, `d ∈ g.support`, `i : Fin k`:
  let D : ℕ := 𝒢.sup fun g => g.support.sup fun d => Finset.univ.sup fun i => d i
  have hD_bound : ∀ g ∈ 𝒢, ∀ d ∈ g.support, ∀ i : Fin k, d i ≤ D := by
    intro g hg d hd i
    exact le_trans (Finset.le_sup (f := fun i => d i) (Finset.mem_univ i))
      (le_trans (Finset.le_sup (f := fun d => Finset.univ.sup fun i => d i) hd)
        (Finset.le_sup (f := fun g => g.support.sup fun d => Finset.univ.sup fun i => d i) hg))
  obtain ⟨w, hw_pos, hw_inj⟩ := exists_monomial_curve_weights_injective p k D
  -- For each `g ∈ 𝒢`, pick a witnessing nonzero primitive multi-index `d_g` with `addVal(g.coeff d_g) < -mvDotR d_g r`:
  have hex_wit : ∀ g ∈ 𝒢, ∃ d : Fin k →₀ ℕ,
      d ∈ g.support ∧ (∃ i, ¬ (p ∣ d i)) ∧ addVal v (g.coeff d) < -mvDotR d r := by
    intro g hg
    have hnot := huncol g hg
    unfold IsMvCollapsedAt at hnot; push Not at hnot
    obtain ⟨d, _, hprim, hnotge⟩ := hnot
    rw [hred g hg] at hnotge
    unfold HasValGe at hnotge; push Not at hnotge
    exact ⟨d, MvPolynomial.mem_support_iff.mpr hnotge.1, hprim, hnotge.2⟩
  -- Find a uniform positive margin `δ_min > 0` across all `g ∈ 𝒢`:
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧
      ∀ g ∈ 𝒢, ∃ d ∈ g.support, (∃ i, ¬ (p ∣ d i)) ∧ addVal v (g.coeff d) + mvDotR d r < -δ := by
    by_cases h𝒢 : 𝒢.Nonempty
    · choose d_wit hd_supp hd_prim hd_lt using fun g : {g // g ∈ 𝒢} => hex_wit g.1 g.2
      let gaps : Finset ℝ := 𝒢.attach.image (fun g => (-mvDotR (d_wit g) r - addVal v (g.1.coeff (d_wit g))) / 2)
      have hne_g : gaps.Nonempty := h𝒢.attach.image _
      let δ := gaps.min' hne_g
      have hδ_pos : 0 < δ := by
        rw [Finset.lt_min'_iff]; intro x hx
        obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hx
        have := hd_lt g; linarith
      refine ⟨δ, hδ_pos, fun g hg => ⟨d_wit ⟨g, hg⟩, hd_supp ⟨g, hg⟩, hd_prim ⟨g, hg⟩, ?_⟩⟩
      have hle : δ ≤ (-mvDotR (d_wit ⟨g, hg⟩) r - addVal v (g.coeff (d_wit ⟨g, hg⟩))) / 2 :=
        Finset.min'_le gaps _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ _))
      have hlt := hd_lt ⟨g, hg⟩
      linarith
    · refine ⟨1, one_pos, fun g hg => (h𝒢 ⟨g, hg⟩).elim⟩
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := hex_δ
  let ε_a : ℝ := δ / ((k : ℝ) * (D : ℝ) + 1)
  have hε_pos : 0 < ε_a := div_pos hδ_pos (by positivity)
  have hex_a : ∀ i : Fin k, ∃ ai : L, ai ≠ 0 ∧ r i < addVal v ai ∧ addVal v ai < r i + ε_a :=
    fun i => exists_addVal_between v p hNontriv (by linarith only [hε_pos] : r i < r i + ε_a)
  choose a ha_ne ha_lo ha_hi using hex_a
  refine ⟨a, w, hw_pos, ha_ne, ha_lo, fun g hg hcol => ?_⟩
  obtain ⟨d_g, hd_supp, hd_prim, hd_gap⟩ := hδ_spec g hg
  set n_s : ℕ := ∑ i : Fin k, d_g i * w i
  have hn_pos : 0 < n_s := by
    obtain ⟨i₀, hi₀⟩ := hd_prim
    have hd_pos : 1 ≤ d_g i₀ := Nat.pos_of_ne_zero fun h0 => hi₀ (h0 ▸ dvd_zero p)
    have hle : d_g i₀ * w i₀ ≤ n_s :=
      Finset.single_le_sum (f := fun i => d_g i * w i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
    have hmul : 1 ≤ d_g i₀ * w i₀ := Nat.mul_pos hd_pos (hw_pos i₀)
    omega
  set e_s := (splitP p n_s).1
  set q_s := (splitP p n_s).2
  have hqs_pos : 1 ≤ q_s := splitP_snd_pos p hn_pos.ne'
  have hqs_nd : ¬ (p ∣ q_s) := (splitP_spec p n_s).2 hn_pos.ne'
  have hcol_q := hcol q_s hqs_pos hqs_nd
  simp only [mul_zero] at hcol_q
  -- Compute `(asReduce p (monomialCurveHom a w g)).coeff q_s`: ONLY `d = d_g` survives!
  have hsum_phi : monomialCurveHom a w g =
      ∑ d ∈ g.support, Polynomial.monomial (∑ i : Fin k, d i * w i) (g.coeff d * ∏ i : Fin k, a i ^ d i) := by
    conv_lhs => rw [g.as_sum, map_sum]
    apply Finset.sum_congr rfl; intro d _; exact monomialCurveHom_monomial a w d (g.coeff d)
  have hasr_q : (asReduce p (monomialCurveHom a w g)).coeff q_s =
      frobInv p e_s (g.coeff d_g * ∏ i : Fin k, a i ^ d_g i) := by
    rw [hsum_phi, asReduce_sum, coeff_finset_sum]
    rw [Finset.sum_eq_single d_g]
    · rw [asReduce_monomial, Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_left_iff.mpr fun h => absurd rfl h]
    · intro d hd hdne
      rw [asReduce_monomial, Polynomial.coeff_monomial, Finsupp.single_apply]
      refine ite_eq_right_iff.mpr fun hq_eq => absurd ?_ hdne
      by_cases hd0 : d = 0
      · subst hd0; simp [splitP_zero] at hq_eq; omega
      · have hd_prim' : ∃ i, ¬ (p ∣ d i) := by
          by_contra hall; push Not at hall
          have h0 := mvAsReduce_coeff_all_dvd p g hd0 hall
          rw [hred g hg] at h0
          exact (MvPolynomial.mem_support_iff.mp hd) h0
        exact hw_inj d d_g (hD_bound g hg d hd) (hD_bound g hg d_g hd_supp) hd_prim' hd_prim hq_eq
    · intro h; exact (h hd_supp).elim
  rw [hasr_q] at hcol_q
  have ⟨hprod_ne, hprod_val⟩ := addVal_prod_pow v ha_ne d_g
  have hcoeff_ne : g.coeff d_g * ∏ i : Fin k, a i ^ d_g i ≠ 0 :=
    mul_ne_zero (MvPolynomial.mem_support_iff.mp hd_supp) hprod_ne
  have hfi_ne : frobInv p e_s (g.coeff d_g * ∏ i : Fin k, a i ^ d_g i) ≠ 0 := by
    intro h0; exact hcoeff_ne ((frobInv p e_s).injective (by rwa [map_zero]))
  have hge0 : 0 ≤ addVal v (frobInv p e_s (g.coeff d_g * ∏ i : Fin k, a i ^ d_g i)) :=
    hcol_q.resolve_left hfi_ne
  rw [addVal_frobInv v p e_s hcoeff_ne, addVal_mul v (MvPolynomial.mem_support_iff.mp hd_supp) hprod_ne,
    hprod_val] at hge0
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hnum_nn : 0 ≤ addVal v (g.coeff d_g) + ∑ i : Fin k, (d_g i : ℝ) * addVal v (a i) :=
    (div_nonneg_iff.mp hge0).elim (fun h => h.1) (fun h => absurd h.2 (not_le_of_gt (pow_pos hp_pos e_s)))
  have hsum_lt : ∑ i : Fin k, (d_g i : ℝ) * addVal v (a i) ≤ mvDotR d_g r + ((k : ℝ) * (D : ℝ)) * ε_a := by
    have h1 : ∑ i : Fin k, (d_g i : ℝ) * addVal v (a i) ≤
        ∑ i : Fin k, (d_g i : ℝ) * (r i + ε_a) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha_hi i).le (Nat.cast_nonneg _)
    have h2 : ∑ i : Fin k, (d_g i : ℝ) * (r i + ε_a) = mvDotR d_g r + (∑ i : Fin k, (d_g i : ℝ)) * ε_a := by
      unfold mvDotR; simp_rw [mul_add]; rw [Finset.sum_add_distrib, Finset.sum_mul]
    have h3 : ∑ i : Fin k, (d_g i : ℝ) ≤ (k : ℝ) * (D : ℝ) := by
      calc ∑ i : Fin k, (d_g i : ℝ) ≤ ∑ _i : Fin k, (D : ℝ) :=
            Finset.sum_le_sum fun i _ => by exact_mod_cast hD_bound g hg d_g hd_supp i
        _ = (k : ℝ) * (D : ℝ) := by simp
    have h4 := mul_le_mul_of_nonneg_right h3 hε_pos.le
    linarith
  have hkd_lt : ((k : ℝ) * (D : ℝ)) * ε_a < δ := by
    dsimp only [ε_a]
    have hden : 0 < (k : ℝ) * (D : ℝ) + 1 := by positivity
    rw [mul_div_assoc', div_lt_iff₀ hden]
    nlinarith [hδ_pos]
  linarith

/-- **THEOREM 2C-1 (Exact Multivariable `W_1` Polydisk Theorem — ALL Radius Regimes Over Perfect `L`):**
Over ANY perfect rank-1 characteristic-$p$ valued field $(L, v)$ with $\mathfrak{m}_L \subseteq \wp(L)$
and nontrivial valuation, for EVERY $k, m \in \mathbb{N}$, EVERY $m$-tuple of $k$-variable polynomials
$F_1, \dots, F_m \in L[X_1, \dots, X_k]$, EVERY center $\mathbf{x}_0 \in L^k$, and EVERY radius vector
$\mathbf{r} \in \mathbb{R}^k$ (pure negative, mixed $r_1 > 0 > r_2$, boundary $r_1 = 0 > r_2$, or positive!),
the joint image of $(F_1, \dots, F_m)$ on the open polydisk $B^\circ(\mathbf{x}_0, \mathbf{r})$ in
$(L / \wp(L))^m$ is **EXACTLY** the single affine $\mathbb{F}_p$-subspace coset cut out by
`mvCollapsedSubspace v p (fun i => mvShiftPoly (F i) x₀) r`!
In particular, multivariable $W_1$ on open polydisks over perfect $L$ **NEVER** births a non-affine or IP image! -/
theorem exact_multivar_W1_polydisk_image [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {k m : ℕ} (F : Fin m → MvPolynomial (Fin k) L) (x₀ : Fin k → L) (r : Fin k → ℝ) (α : Fin m → L) :
    (∃ x : Fin k → L, (∀ j : Fin k, HasValGt v (x j - x₀ j) (r j)) ∧
      ∀ i : Fin m, ASEq p (MvPolynomial.eval x (F i)) (α i)) ↔
    (∀ c ∈ mvCollapsedSubspace v p (fun i => mvShiftPoly (F i) x₀) r,
      ASEq p (∑ i : Fin m, zcast p (c i) * MvPolynomial.eval x₀ (F i))
             (∑ i : Fin m, zcast p (c i) * α i)) := by
  classical
  let F_sh : Fin m → MvPolynomial (Fin k) L := fun i => mvShiftPoly (F i) x₀
  constructor
  · rintro ⟨x, hx, hsol⟩ c hc
    let z : Fin k → L := fun j => x j - x₀ j
    have hev_z : MvPolynomial.eval z (mvLinComb p F_sh c) = ∑ i : Fin m, zcast p (c i) * MvPolynomial.eval x (F i) := by
      unfold mvLinComb; rw [map_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [map_mul, MvPolynomial.eval_C, mvShiftPoly_eval]
      have hxz : (fun j => x₀ j + z j) = x := funext fun j => add_sub_cancel (x₀ j) (x j)
      rw [hxz]
    have hev_0 : MvPolynomial.eval 0 (mvLinComb p F_sh c) = ∑ i : Fin m, zcast p (c i) * MvPolynomial.eval x₀ (F i) := by
      unfold mvLinComb; rw [map_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [map_mul, MvPolynomial.eval_C, mvShiftPoly_eval]
      have h0 : (fun j => x₀ j + (0 : Fin k → L) j) = x₀ := funext fun j => add_zero (x₀ j)
      rw [h0]
    have hcon := mv_eval_isMvCollapsedAt_asEq v p hHensel hc hx
    rw [hev_z, hev_0] at hcon
    have hα : ASEq p (∑ i : Fin m, zcast p (c i) * MvPolynomial.eval x (F i))
        (∑ i : Fin m, zcast p (c i) * α i) :=
      asEq_sum p Finset.univ _ _ fun i _ => asEq_zcast_mul p (c i) (hsol i)
    exact asEq_trans p (asEq_symm p hcon) hα
  · intro haff
    let badC : Finset (Fin m → ZMod p) := Finset.univ.filter fun c => c ∉ mvCollapsedSubspace v p F_sh r
    let 𝒢 : Finset (MvPolynomial (Fin k) L) := badC.image fun c => mvAsReduce p (mvLinComb p F_sh c)
    have hred : ∀ g ∈ 𝒢, mvAsReduce p g = g := by
      intro g hg; obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hg; exact mvAsReduce_idempotent p _
    have huncol : ∀ g ∈ 𝒢, ¬ IsMvCollapsedAt v p g r := by
      intro g hg hcol
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hg
      have hnc : c ∉ mvCollapsedSubspace v p F_sh r := (Finset.mem_filter.mp hc).2
      apply hnc
      intro d hd hprim
      have h1 := hcol d hd hprim
      rwa [mvAsReduce_idempotent] at h1
    obtain ⟨a, w, hw_pos, ha_ne, ha_lo, hpres⟩ :=
      exists_monomial_curve_preserving_noncollapse v p hNontriv r 𝒢 hred huncol
    let φ : MvPolynomial (Fin k) L →+* Polynomial L := monomialCurveHom a w
    let f1d : Fin m → Polynomial L := fun i => φ (F_sh i)
    have hf1d_eval0 : ∀ i : Fin m, (f1d i).eval 0 = MvPolynomial.eval x₀ (F i) := by
      intro i; dsimp only [f1d, φ, F_sh]
      rw [monomialCurveHom_eval_zero a hw_pos, mvShiftPoly_eval]
      have h0 : (fun j => x₀ j + (0 : Fin k → L) j) = x₀ := funext fun j => add_zero (x₀ j)
      rw [h0]
    have hsub_le : collapsedSubspace v p (fun i => shiftPoly (f1d i) 0) 0 ≤ mvCollapsedSubspace v p F_sh r := by
      intro c hc
      by_contra hnc
      have hc_bad : c ∈ badC := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hnc⟩
      have hg_mem : mvAsReduce p (mvLinComb p F_sh c) ∈ 𝒢 := Finset.mem_image_of_mem _ hc_bad
      have hnot := hpres _ hg_mem
      apply hnot
      -- Relate `φ (mvAsReduce p (mvLinComb p F_sh c))` and `linComb p f1d c` mod `wp`:
      have hlc : ∑ i : Fin m, Polynomial.C (zcast p (c i)) * shiftPoly (f1d i) 0 = φ (mvLinComb p F_sh c) := by
        unfold mvLinComb; rw [map_sum]
        apply Finset.sum_congr rfl; intro i _
        have hsh0 : shiftPoly (f1d i) 0 = f1d i := by unfold shiftPoly; simp
        rw [hsh0, map_mul]; dsimp only [f1d, φ, monomialCurveHom]; rw [MvPolynomial.eval₂Hom_C]
      have hwp_phi : InWP p (φ (mvAsReduce p (mvLinComb p F_sh c)) - φ (mvLinComb p F_sh c)) := by
        refine ⟨-φ (mvAsReduceU p (mvLinComb p F_sh c)), ?_⟩
        rw [wp_neg]
        have h := congrArg φ (wp_mvAsReduceU p (mvLinComb p F_sh c))
        have hwp_map : φ (wp p (mvAsReduceU p (mvLinComb p F_sh c))) = wp p (φ (mvAsReduceU p (mvLinComb p F_sh c))) := by
          unfold wp; rw [map_sub, map_pow]
        rw [hwp_map, map_sub] at h; rw [h]; ring
      apply isCollapsedAt_of_asEq_poly v p hwp_phi
      rw [← hlc]; exact hc
    have haff1d : ∀ c ∈ collapsedSubspace v p (fun i => shiftPoly (f1d i) 0) 0,
        ASEq p (∑ i : Fin m, zcast p (c i) * (f1d i).eval 0) (∑ i : Fin m, zcast p (c i) * α i) := by
      intro c hc
      have h1 := haff c (hsub_le hc)
      simpa [hf1d_eval0] using h1
    obtain ⟨t, ht, hsol1d⟩ := (exact_coupled_AS_image v p hHensel hNontriv f1d 0 0 α).mpr haff1d
    rw [sub_zero] at ht
    refine ⟨fun j => x₀ j + a j * t ^ w j, fun j => ?_, fun i => ?_⟩
    · rw [add_sub_cancel_left]
      have hpow : HasValGt v (t ^ w j) 0 := by
        have h := hasValGt_pow v ht (hw_pos j); rwa [mul_zero] at h
      have hm := hasValGt_mul_of_ge_gt v (Or.inr (ha_lo j).le) hpow
      rwa [add_zero] at hm
    · have h := hsol1d i
      dsimp only [f1d, φ, F_sh] at h
      rwa [monomialCurveHom_eval, mvShiftPoly_eval] at h

/-- **Explicit 3-Regime Corollary for `(X, Y, XY)` on Open Polydisks `B°((0, 0), (r₁, r₂))` Over Perfect `L`:**
1. Pure negative (`r₁ < 0, r₂ < 0`): ALL 3 rows `(X, Y, XY)` surject onto `(L/wp(L))^3`!
2. Mixed negative product (`r₁ > 0 > r₂`, `r₁ + r₂ < 0`): `X` collapses to `{[0]}`, while `(Y, XY)` STILL surjects onto `{[0]} × (L/wp(L))^2`!
3. Boundary (`r₁ = 0 > r₂`): `X` collapses to `{[0]}`, while `(Y, XY)` STILL surjects onto `{[0]} × (L/wp(L))^2`! -/
theorem multivar_X_Y_XY_three_regimes [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {r₁ r₂ : ℝ} (hr₂ : r₂ < 0) (hr12 : r₁ + r₂ < 0) :
    (r₁ < 0 → ∀ α β γ : L, ∃ x y : L, HasValGt v x r₁ ∧ HasValGt v y r₂ ∧
      ASEq p x α ∧ ASEq p y β ∧ ASEq p (x * y) γ) ∧
    (0 ≤ r₁ → ∀ β γ : L, ∃ x y : L, HasValGt v x r₁ ∧ HasValGt v y r₂ ∧
      ASEq p x 0 ∧ ASEq p y β ∧ ASEq p (x * y) γ) := by
  let X : MvPolynomial (Fin 2) L := MvPolynomial.X 0
  let Y : MvPolynomial (Fin 2) L := MvPolynomial.X 1
  let F : Fin 3 → MvPolynomial (Fin 2) L := ![X, Y, X * Y]
  let r : Fin 2 → ℝ := ![r₁, r₂]
  have hshift : ∀ f : MvPolynomial (Fin 2) L, mvShiftPoly f 0 = f := by
    intro f; unfold mvShiftPoly mvShiftPolyHom
    induction f using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.eval₂Hom_C]
    | add f g hf hg => rw [map_add, hf, hg]
    | mul_X f j hf => rw [map_mul, hf, MvPolynomial.eval₂Hom_X']; simp
  have hd_X : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ 0 := by
    intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
  have hd_Y : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ 0 := by
    intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
  have hd_XY : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ 0 := by
    intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
  have hpr_X : ∃ i : Fin 2, ¬ (p ∣ (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) i) :=
    ⟨0, by simp [(Fact.out : p.Prime).not_dvd_one]⟩
  have hpr_Y : ∃ i : Fin 2, ¬ (p ∣ (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) i) :=
    ⟨1, by simp [(Fact.out : p.Prime).not_dvd_one]⟩
  have hpr_XY : ∃ i : Fin 2, ¬ (p ∣ (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) i) :=
    ⟨0, by simp [(Fact.out : p.Prime).not_dvd_one]⟩
  have hXY_mon : X * Y = MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) (1 : L) := by
    dsimp only [X, Y]; rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  have hlin_red : ∀ c : Fin 3 → ZMod p, mvAsReduce p (mvLinComb p (fun i => mvShiftPoly (F i) 0) c) =
      MvPolynomial.monomial (Finsupp.single 0 1) (zcast p (c 0)) +
      MvPolynomial.monomial (Finsupp.single 1 1) (zcast p (c 1)) +
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (zcast p (c 2)) := by
    intro c
    have hlc : mvLinComb p (fun i => mvShiftPoly (F i) 0) c =
        MvPolynomial.monomial (Finsupp.single 0 1) (zcast p (c 0)) +
        MvPolynomial.monomial (Finsupp.single 1 1) (zcast p (c 1)) +
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (zcast p (c 2)) := by
      unfold mvLinComb
      rw [Fin.sum_univ_three]; dsimp only
      rw [hshift, hshift, hshift]
      simp only [F, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hXY_mon]
      dsimp only [X, Y]
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial,
        MvPolynomial.C_mul_monomial, mul_one, mul_one, mul_one]
    rw [hlc, mvAsReduce_add, mvAsReduce_add, mvAsReduce_monomial, mvAsReduce_monomial, mvAsReduce_monomial,
      mvSplitP_of_prim p hpr_X, mvSplitP_of_prim p hpr_Y, mvSplitP_of_prim p hpr_XY,
      frobInv_zero, frobInv_zero, frobInv_zero]
  have hc_vanish : ∀ (c : Fin 3 → ZMod p),
      c ∈ mvCollapsedSubspace v p (fun i => mvShiftPoly (F i) 0) r →
      c 1 = 0 ∧ c 2 = 0 ∧ (r₁ < 0 → c 0 = 0) := by
    intro c hc
    have hc0 : (mvAsReduce p (mvLinComb p (fun i => mvShiftPoly (F i) 0) c)).coeff (Finsupp.single 0 1) = zcast p (c 0) := by
      rw [hlin_red, mv_coeff_add, mv_coeff_add, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have h10 : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
        intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
      have h20 : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
        intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
      simp [h10, h20]
    have hc1 : (mvAsReduce p (mvLinComb p (fun i => mvShiftPoly (F i) 0) c)).coeff (Finsupp.single 1 1) = zcast p (c 1) := by
      rw [hlin_red, mv_coeff_add, mv_coeff_add, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have h01 : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
        intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
      have h21 : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
        intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
      simp [h01, h21]
    have hc2 : (mvAsReduce p (mvLinComb p (fun i => mvShiftPoly (F i) 0) c)).coeff
        (Finsupp.single 0 1 + Finsupp.single 1 1) = zcast p (c 2) := by
      rw [hlin_red, mv_coeff_add, mv_coeff_add, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have h02 : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := by
        intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
      have h12 : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := by
        intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
      simp [h02, h12]
    have hkill : ∀ (a : ZMod p) (b : ℝ), 0 < b → HasValGe v (zcast p a : L) b → a = 0 := by
      intro a b hb hge
      by_contra ha
      have hne : (zcast p a : L) ≠ 0 := fun h0 => ha (by
        have h1 : (a.val : L) = 0 := by simpa [zcast] using h0
        have hdvd := (CharP.cast_eq_zero_iff L p a.val).mp h1
        have hlt := ZMod.val_lt a
        have hv0 : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        exact (ZMod.val_eq_zero a).mp hv0)
      have hval := addVal_zcast_eq_zero_of_ne v p ha
      have hle := hge.resolve_left hne
      linarith
    refine ⟨hkill (c 1) (-r₂) (by linarith) ?_, hkill (c 2) (-(r₁ + r₂)) (by linarith) ?_,
      fun hr₁ => hkill (c 0) (-r₁) (by linarith) ?_⟩
    · have h := hc (Finsupp.single 1 1) hd_Y hpr_Y
      rw [hc1] at h; unfold mvDotR at h; simpa [r, Fin.sum_univ_two] using h
    · have h := hc (Finsupp.single 0 1 + Finsupp.single 1 1) hd_XY hpr_XY
      rw [hc2] at h; unfold mvDotR at h; simpa [r, Fin.sum_univ_two] using h
    · have h := hc (Finsupp.single 0 1) hd_X hpr_X
      rw [hc0] at h; unfold mvDotR at h; simpa [r, Fin.sum_univ_two] using h
  have hev0 : ∀ i : Fin 3, MvPolynomial.eval 0 (F i) = 0 := by
    intro i; fin_cases i <;> simp [F, X, Y]
  refine ⟨fun hr₁ α β γ => ?_, fun _ β γ => ?_⟩
  · have haff : ∀ c ∈ mvCollapsedSubspace v p (fun i => mvShiftPoly (F i) 0) r,
        ASEq p (∑ i : Fin 3, zcast p (c i) * MvPolynomial.eval 0 (F i))
               (∑ i : Fin 3, zcast p (c i) * (![α, β, γ] : Fin 3 → L) i) := by
      intro c hc
      obtain ⟨h1, h2, h0⟩ := hc_vanish c hc
      simp only [hev0, mul_zero, Finset.sum_const_zero, Fin.sum_univ_three, h0 hr₁, h1, h2, zcast_zero, zero_mul, add_zero]
      exact asEq_refl p 0
    obtain ⟨pt, hpt, hsol⟩ := (exact_multivar_W1_polydisk_image v p hHensel hNontriv F 0 r ![α, β, γ]).mpr haff
    refine ⟨pt 0, pt 1, by simpa [r] using hpt 0, by simpa [r] using hpt 1,
      by simpa [F, X] using hsol 0, by simpa [F, Y] using hsol 1, by simpa [F, X, Y] using hsol 2⟩
  · have haff : ∀ c ∈ mvCollapsedSubspace v p (fun i => mvShiftPoly (F i) 0) r,
        ASEq p (∑ i : Fin 3, zcast p (c i) * MvPolynomial.eval 0 (F i))
               (∑ i : Fin 3, zcast p (c i) * (![0, β, γ] : Fin 3 → L) i) := by
      intro c hc
      obtain ⟨h1, h2, _⟩ := hc_vanish c hc
      simp only [hev0, mul_zero, Finset.sum_const_zero, Fin.sum_univ_three, h1, h2, zcast_zero, zero_mul, add_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact asEq_refl p 0
    obtain ⟨pt, hpt, hsol⟩ := (exact_multivar_W1_polydisk_image v p hHensel hNontriv F 0 r ![0, β, γ]).mpr haff
    refine ⟨pt 0, pt 1, by simpa [r] using hpt 0, by simpa [r] using hpt 1,
      by simpa [F, X] using hsol 0, by simpa [F, Y] using hsol 1, by simpa [F, X, Y] using hsol 2⟩

end Target2CMonomialCurve

section Target2CMultivariableWn

variable {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]

omit [Fact p.Prime] [CharP L p] [PerfectRing L p] in
private lemma mv_eval_zero_eq_coeff_zero {k : ℕ} (f : MvPolynomial (Fin k) L) :
    MvPolynomial.eval (0 : Fin k → L) f = f.coeff 0 := by
  conv_lhs => rw [f.as_sum, map_sum]
  by_cases h0 : (0 : Fin k →₀ ℕ) ∈ f.support
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro d _ hd0
      rw [MvPolynomial.eval_monomial]
      have : ∃ i : Fin k, d i ≠ 0 := by
        by_contra hall; push Not at hall; exact hd0 (Finsupp.ext hall)
      obtain ⟨i, hi⟩ := this
      have hp0 : d.prod (fun n e => (0 : Fin k → L) n ^ e) = 0 := by
        unfold Finsupp.prod
        exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) (zero_pow hi)
      rw [hp0, mul_zero]
    · intro h; exact (h h0).elim
  · rw [MvPolynomial.notMem_support_iff.mp h0]
    apply Finset.sum_eq_zero; intro d hd
    have hd0 : d ≠ 0 := fun h => h0 (h ▸ hd)
    rw [MvPolynomial.eval_monomial]
    have : ∃ i : Fin k, d i ≠ 0 := by
      by_contra hall; push Not at hall; exact hd0 (Finsupp.ext hall)
    obtain ⟨i, hi⟩ := this
    have hp0 : d.prod (fun n e => (0 : Fin k → L) n ^ e) = 0 := by
      unfold Finsupp.prod
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) (zero_pow hi)
    rw [hp0, mul_zero]

/-- Evaluate a multivariable polynomial Witt vector `W : Wn p n (MvPolynomial (Fin k) L)` at `x : Fin k → L`. -/
def mvWnEval {n k : ℕ} (W : Wn p n (MvPolynomial (Fin k) L)) (x : Fin k → L) : Wn p n L :=
  wnMap p n (MvPolynomial.eval x) W

/-- Constant multivariable polynomial Witt vector `C(y)` for `y : Wn p n L`. -/
def mvWnConst {n k : ℕ} (y : Wn p n L) : Wn p n (MvPolynomial (Fin k) L) :=
  wnMap p n MvPolynomial.C y

/-- Shift a multivariable polynomial Witt vector `W(X)` by `x₀ : Fin k → L`, producing `W(x₀ + X)`. -/
def mvWnShift {n k : ℕ} (W : Wn p n (MvPolynomial (Fin k) L)) (x₀ : Fin k → L) :
    Wn p n (MvPolynomial (Fin k) L) :=
  wnMap p n (mvShiftPolyHom x₀) W

omit [CharP L p] [PerfectRing L p] in
lemma coeff_mvWnEval {n k : ℕ} (W : Wn p n (MvPolynomial (Fin k) L)) (x : Fin k → L) (i : Fin n) :
    (mvWnEval p W x).coeff i = MvPolynomial.eval x (W.coeff i) :=
  coeff_wnMap p n (MvPolynomial.eval x) W i

omit [CharP L p] [PerfectRing L p] in
lemma coeff_mvWnConst {n k : ℕ} (y : Wn p n L) (i : Fin n) :
    (mvWnConst p y : Wn p n (MvPolynomial (Fin k) L)).coeff i = MvPolynomial.C (y.coeff i) :=
  coeff_wnMap p n MvPolynomial.C y i

omit [CharP L p] [PerfectRing L p] in
lemma coeff_mvWnShift {n k : ℕ} (W : Wn p n (MvPolynomial (Fin k) L)) (x₀ : Fin k → L) (i : Fin n) :
    (mvWnShift p W x₀).coeff i = mvShiftPoly (W.coeff i) x₀ :=
  coeff_wnMap p n (mvShiftPolyHom x₀) W i

omit [CharP L p] [PerfectRing L p] in
lemma mvWnEval_const {n k : ℕ} (y : Wn p n L) (x : Fin k → L) :
    mvWnEval p (mvWnConst p y : Wn p n (MvPolynomial (Fin k) L)) x = y := by
  ext i; rw [coeff_mvWnEval, coeff_mvWnConst, MvPolynomial.eval_C]

omit [CharP L p] [PerfectRing L p] in
lemma mvWnEval_shift {n k : ℕ} (W : Wn p n (MvPolynomial (Fin k) L)) (x₀ z : Fin k → L) :
    mvWnEval p (mvWnShift p W x₀) z = mvWnEval p W (fun i => x₀ i + z i) := by
  ext i; rw [coeff_mvWnEval, coeff_mvWnShift, coeff_mvWnEval, mvShiftPoly_eval]

/-- Single-step multivariable Artin–Schreier reduction at Witt coordinate `j < n`. -/
def mvWnReduceStep {n k : ℕ} (j : ℕ) (hj : j < n) (W : Wn p n (MvPolynomial (Fin k) L)) :
    Wn p n (MvPolynomial (Fin k) L) :=
  W - wnWp p n (wnVShift p hj.le (wnTeich p (n - j) (mvAsReduceU p (W.coeff ⟨j, hj⟩))))

/-- Sequential multivariable reduction of coordinates `0, 1, ..., j - 1` (`j ≤ n`). -/
def mvWnReduceAux {n k : ℕ} : (j : ℕ) → j ≤ n → Wn p n (MvPolynomial (Fin k) L) →
    Wn p n (MvPolynomial (Fin k) L)
  | 0, _, W => W
  | j + 1, hj, W => mvWnReduceStep p j hj (mvWnReduceAux j (Nat.le_of_succ_le hj) W)

/-- **Canonical Sequential Multivariable `W_n`-Reduction (`mvWnReduce`):**
Subtracts the constant `W(0)` and sequentially reduces coordinates `0, ..., n - 1` modulo `℘_n`. -/
def mvWnReduce {n k : ℕ} (W : Wn p n (MvPolynomial (Fin k) L)) :
    Wn p n (MvPolynomial (Fin k) L) :=
  mvWnReduceAux p n le_rfl (W - mvWnConst p (mvWnEval p W 0))

lemma mvWnReduceStep_coeff_lt {n k j : ℕ} (hj : j < n) (W : Wn p n (MvPolynomial (Fin k) L))
    (i : Fin n) (hi : i.1 < j) :
    (mvWnReduceStep p j hj W).coeff i = W.coeff i := by
  have : CharP (MvPolynomial (Fin k) L) p := charP_mvPoly p k
  unfold mvWnReduceStep
  have htr : TruncatedWittVector.truncate hj.le
      (W - wnWp p n (wnVShift p hj.le (wnTeich p (n - j) (mvAsReduceU p (W.coeff ⟨j, hj⟩))))) =
      TruncatedWittVector.truncate hj.le W := by
    rw [map_sub, wnVShift_wp]
    have h0 : TruncatedWittVector.truncate hj.le
        (wnVShift p hj.le (wnWp p (n - j) (wnTeich p (n - j) (mvAsReduceU p (W.coeff ⟨j, hj⟩))))) = 0 := by
      apply TruncatedWittVector.ext; intro r
      rw [TruncatedWittVector.coeff_truncate, coeff_wnVShift, TruncatedWittVector.coeff_zero]
      exact dite_eq_right (Nat.not_le.mpr r.2)
    rw [h0, sub_zero]
  have h := congrArg (fun z => z.coeff ⟨i.1, hi⟩) htr
  rw [TruncatedWittVector.coeff_truncate, TruncatedWittVector.coeff_truncate] at h
  have hfi : Fin.castLE hj.le ⟨i.1, hi⟩ = i := Fin.ext rfl
  rwa [hfi] at h

lemma mvWnReduceStep_coeff_eq {n k j : ℕ} (hj : j < n) (W : Wn p n (MvPolynomial (Fin k) L)) :
    (mvWnReduceStep p j hj W).coeff ⟨j, hj⟩ = mvAsReduce p (W.coeff ⟨j, hj⟩) := by
  have : CharP (MvPolynomial (Fin k) L) p := charP_mvPoly p k
  unfold mvWnReduceStep
  set T : Wn p (n - j) (MvPolynomial (Fin k) L) :=
    wnWp p (n - j) (wnTeich p (n - j) (mvAsReduceU p (W.coeff ⟨j, hj⟩)))
  set A : Wn p n (MvPolynomial (Fin k) L) := wnInit p hj.le W
  set B : Wn p n (MvPolynomial (Fin k) L) := wnVShift p hj.le (wnTail p hj.le W - T)
  have hwpU : wnWp p n (wnVShift p hj.le (wnTeich p (n - j) (mvAsReduceU p (W.coeff ⟨j, hj⟩)))) =
      wnVShift p hj.le T := wnVShift_wp p hj.le _
  have hsub : W - wnWp p n (wnVShift p hj.le (wnTeich p (n - j) (mvAsReduceU p (W.coeff ⟨j, hj⟩)))) =
      A + B := by
    rw [hwpU]
    have hsp : A + wnVShift p hj.le (wnTail p hj.le W) = W := wn_init_add_VShift p hj.le W
    have hB : B = wnVShift p hj.le (wnTail p hj.le W) - wnVShift p hj.le T := map_sub _ _ _
    conv_lhs => rw [← hsp]
    rw [hB, add_sub_assoc]
  have hcoeff_add : (A + B).coeff ⟨j, hj⟩ = A.coeff ⟨j, hj⟩ + B.coeff ⟨j, hj⟩ := by
    change (WittVector.truncate n (A.out + B.out)).coeff ⟨j, hj⟩ = _
    rw [WittVector.coeff_truncate, WittVector.coeff_add_of_disjoint j A.out B.out]
    · rw [show A.out.coeff j = A.coeff ⟨j, hj⟩ from TruncatedWittVector.coeff_out A ⟨j, hj⟩,
        show B.out.coeff j = B.coeff ⟨j, hj⟩ from TruncatedWittVector.coeff_out B ⟨j, hj⟩]
    · intro m
      by_cases hmn : m < n
      · rw [show A.out.coeff m = A.coeff ⟨m, hmn⟩ from TruncatedWittVector.coeff_out A ⟨m, hmn⟩,
          show B.out.coeff m = B.coeff ⟨m, hmn⟩ from TruncatedWittVector.coeff_out B ⟨m, hmn⟩]
        by_cases hmj : m < j
        · right; dsimp only [B]; rw [coeff_wnVShift]; exact dite_eq_right (Nat.not_le.mpr hmj)
        · left; dsimp only [A]; rw [coeff_wnInit]; exact ite_eq_right hmj
      · left; unfold TruncatedWittVector.out; dsimp only; exact dite_eq_right hmn
  rw [hsub, hcoeff_add]
  have hA0 : A.coeff ⟨j, hj⟩ = 0 := by dsimp only [A]; rw [coeff_wnInit]; simp
  have hBj : B.coeff ⟨j, hj⟩ = (wnTail p hj.le W - T).coeff ⟨0, by omega⟩ := by
    dsimp only [B]; rw [coeff_wnVShift]; simp
  rw [hA0, zero_add, hBj, coeff_zero_sub p (by omega : 1 ≤ n - j)]
  dsimp only [T]
  rw [coeff_zero_wp p (by omega : 1 ≤ n - j), coeff_wnTail, coeff_wnTeich]
  simp only [Nat.zero_add, ↓reduceIte, wp_mvAsReduceU]
  ring

lemma mvWnReduceStep_eval_zero {n k j : ℕ} (hj : j < n) {W : Wn p n (MvPolynomial (Fin k) L)}
    (hW0 : mvWnEval p W 0 = 0) :
    mvWnEval p (mvWnReduceStep p j hj W) 0 = 0 := by
  unfold mvWnReduceStep mvWnEval
  rw [map_sub, wnMap_wp, wnMap_VShift, wnMap_teich, mvAsReduceU_eval_zero, wnTeich_zero,
    map_zero, map_zero, sub_zero]
  exact hW0

lemma mvWnReduceStep_sub_inWnWP {n k j : ℕ} (hj : j < n) (W : Wn p n (MvPolynomial (Fin k) L)) :
    ∃ U : Wn p n (MvPolynomial (Fin k) L), mvWnEval p U 0 = 0 ∧
      W - mvWnReduceStep p j hj W = wnWp p n U := by
  refine ⟨wnVShift p hj.le (wnTeich p (n - j) (mvAsReduceU p (W.coeff ⟨j, hj⟩))), ?_, ?_⟩
  · unfold mvWnEval; rw [wnMap_VShift, wnMap_teich, mvAsReduceU_eval_zero, wnTeich_zero, map_zero]
  · set R := wnWp p n (wnVShift p hj.le (wnTeich p (n - j) (mvAsReduceU p (W.coeff ⟨j, hj⟩))))
    change W - (W - R) = R; abel

lemma mvWnReduceAux_spec {n k : ℕ} :
    ∀ (j : ℕ) (hj : j ≤ n) (W : Wn p n (MvPolynomial (Fin k) L)),
      mvWnEval p W 0 = 0 →
      mvWnEval p (mvWnReduceAux p j hj W) 0 = 0 ∧
      (∃ U : Wn p n (MvPolynomial (Fin k) L), mvWnEval p U 0 = 0 ∧
        W - mvWnReduceAux p j hj W = wnWp p n U) ∧
      (∀ i : Fin n, i.1 < j →
        mvAsReduce p ((mvWnReduceAux p j hj W).coeff i) = (mvWnReduceAux p j hj W).coeff i) := by
  intro j
  induction j with
  | zero =>
    intro hj W hW0
    refine ⟨hW0, ⟨0, map_zero _, ?_⟩, fun i hi => by omega⟩
    change W - W = wnWp p n 0; rw [sub_self, map_zero]
  | succ j ih =>
    intro hj W hW0
    set prev := mvWnReduceAux p j (Nat.le_of_succ_le hj) W
    obtain ⟨h0_prev, ⟨U₁, hU₁0, hwp₁⟩, hred_prev⟩ := ih (Nat.le_of_succ_le hj) W hW0
    obtain ⟨U₂, hU₂0, hwp₂⟩ := mvWnReduceStep_sub_inWnWP p hj prev
    change mvWnEval p (mvWnReduceStep p j hj prev) 0 = 0 ∧
      (∃ U, mvWnEval p U 0 = 0 ∧ W - mvWnReduceStep p j hj prev = wnWp p n U) ∧
      (∀ i : Fin n, i.1 < j + 1 →
        mvAsReduce p ((mvWnReduceStep p j hj prev).coeff i) = (mvWnReduceStep p j hj prev).coeff i)
    refine ⟨mvWnReduceStep_eval_zero p hj h0_prev, ⟨U₁ + U₂, ?_, ?_⟩, ?_⟩
    · unfold mvWnEval at hU₁0 hU₂0 ⊢; rw [map_add, hU₁0, hU₂0, add_zero]
    · rw [map_add, ← hwp₁, ← hwp₂]; abel
    · intro i hi
      by_cases hij : i.1 < j
      · rw [mvWnReduceStep_coeff_lt p hj _ i hij]; exact hred_prev i hij
      · have hieq : i = ⟨j, hj⟩ := Fin.ext (show i.1 = j by omega)
        rw [hieq, mvWnReduceStep_coeff_eq p hj]
        exact mvAsReduce_idempotent p _

lemma mvWnReduce_eval_zero {n k : ℕ} (W : Wn p n (MvPolynomial (Fin k) L)) :
    mvWnEval p (mvWnReduce p W) 0 = 0 := by
  unfold mvWnReduce
  have h0 : mvWnEval p (W - mvWnConst p (mvWnEval p W 0)) 0 = 0 := by
    unfold mvWnEval; rw [map_sub]
    change mvWnEval p W 0 - mvWnEval p (mvWnConst p (mvWnEval p W 0)) 0 = 0
    rw [mvWnEval_const, sub_self]
  exact (mvWnReduceAux_spec p n le_rfl _ h0).1

lemma mvWnReduce_sub_inWnWP {n k : ℕ} (W : Wn p n (MvPolynomial (Fin k) L)) :
    ∃ U : Wn p n (MvPolynomial (Fin k) L), mvWnEval p U 0 = 0 ∧
      (W - mvWnConst p (mvWnEval p W 0)) - mvWnReduce p W = wnWp p n U := by
  unfold mvWnReduce
  have h0 : mvWnEval p (W - mvWnConst p (mvWnEval p W 0)) 0 = 0 := by
    unfold mvWnEval; rw [map_sub]
    change mvWnEval p W 0 - mvWnEval p (mvWnConst p (mvWnEval p W 0)) 0 = 0
    rw [mvWnEval_const, sub_self]
  exact (mvWnReduceAux_spec p n le_rfl _ h0).2.1

lemma mvWnReduce_coord_reduced {n k : ℕ} (W : Wn p n (MvPolynomial (Fin k) L)) (i : Fin n) :
    mvAsReduce p ((mvWnReduce p W).coeff i) = (mvWnReduce p W).coeff i := by
  unfold mvWnReduce
  have h0 : mvWnEval p (W - mvWnConst p (mvWnEval p W 0)) 0 = 0 := by
    unfold mvWnEval; rw [map_sub]
    change mvWnEval p W 0 - mvWnEval p (mvWnConst p (mvWnEval p W 0)) 0 = 0
    rw [mvWnEval_const, sub_self]
  exact (mvWnReduceAux_spec p n le_rfl _ h0).2.2 i i.2

lemma mvWnReduce_unique {n k : ℕ} {R₁ R₂ U : Wn p n (MvPolynomial (Fin k) L)}
    (hR₁_red : ∀ i : Fin n, mvAsReduce p (R₁.coeff i) = R₁.coeff i)
    (hR₂_red : ∀ i : Fin n, mvAsReduce p (R₂.coeff i) = R₂.coeff i)
    (hU0 : mvWnEval p U 0 = 0) (hdiff : R₁ - R₂ = wnWp p n U) :
    R₁ = R₂ ∧ U = 0 := by
  have : CharP (MvPolynomial (Fin k) L) p := charP_mvPoly p k
  have hstep : ∀ j : ℕ, j ≤ n →
      (∀ i : Fin n, i.1 < j → R₁.coeff i = R₂.coeff i ∧ U.coeff i = 0) := by
    intro j
    induction j with
    | zero => intro _ i hi; omega
    | succ j ih =>
      intro hj
      have hprev := ih (Nat.le_of_succ_le hj)
      have hU_lt : ∀ i : Fin n, i.1 < j → U.coeff i = 0 := fun i hi => (hprev i hi).2
      have hU_V : U = wnVShift p (Nat.le_of_succ_le hj) (wnTail p (Nat.le_of_succ_le hj) U) :=
        wn_eq_VShift_tail_of_zero p (Nat.le_of_succ_le hj) hU_lt
      have hR1_eq_R2_lt : wnInit p (Nat.le_of_succ_le hj) R₁ = wnInit p (Nat.le_of_succ_le hj) R₂ := by
        apply TruncatedWittVector.ext; intro i; rw [coeff_wnInit, coeff_wnInit]
        split_ifs with hi
        · exact (hprev i hi).1
        · rfl
      have hR_tail_diff : wnTail p (Nat.le_of_succ_le hj) R₁ - wnTail p (Nat.le_of_succ_le hj) R₂ =
          wnWp p (n - j) (wnTail p (Nat.le_of_succ_le hj) U) := by
        apply wnVShift_injective p (Nat.le_of_succ_le hj)
        rw [map_sub, ← wnVShift_wp, ← hU_V, ← hdiff]
        set I := wnInit p (Nat.le_of_succ_le hj) R₁
        set T₁ := wnVShift p (Nat.le_of_succ_le hj) (wnTail p (Nat.le_of_succ_le hj) R₁)
        set T₂ := wnVShift p (Nat.le_of_succ_le hj) (wnTail p (Nat.le_of_succ_le hj) R₂)
        have h1 : I + T₁ = R₁ := wn_init_add_VShift p (Nat.le_of_succ_le hj) R₁
        have h2 : I + T₂ = R₂ := by rw [hR1_eq_R2_lt]; exact wn_init_add_VShift p (Nat.le_of_succ_le hj) R₂
        rw [← h1, ← h2]; abel
      have hj_diff := congrArg (fun z => z.coeff ⟨0, by omega⟩) hR_tail_diff
      rw [coeff_zero_sub p (by omega : 1 ≤ n - j), coeff_zero_wp p (by omega : 1 ≤ n - j),
        coeff_wnTail, coeff_wnTail, coeff_wnTail] at hj_diff
      simp only [Nat.zero_add] at hj_diff
      have hUj0 : (U.coeff ⟨j, hj⟩).coeff 0 = 0 := by
        have := congrArg (fun z => z.coeff ⟨j, hj⟩) hU0
        rw [coeff_mvWnEval, TruncatedWittVector.coeff_zero, mv_eval_zero_eq_coeff_zero] at this
        exact this
      have hasr0 : mvAsReduce p (R₁.coeff ⟨j, hj⟩ - R₂.coeff ⟨j, hj⟩) = 0 := by
        rw [hj_diff]; exact mvAsReduce_wp_eq_zero_of_coeff_zero p _ hUj0
      rw [mvAsReduce_sub, hR₁_red ⟨j, hj⟩, hR₂_red ⟨j, hj⟩, sub_eq_zero] at hasr0
      rw [hasr0, sub_self] at hj_diff
      have hUj_zero : U.coeff ⟨j, hj⟩ = 0 := (wp_mvPoly_eq_zero_iff p hUj0).mp hj_diff.symm
      intro i hi
      by_cases hilt : i.1 < j
      · exact hprev i hilt
      · have hieq : i = ⟨j, hj⟩ := Fin.ext (show i.1 = j by omega)
        rw [hieq]; exact ⟨hasr0, hUj_zero⟩
  have hall := hstep n le_rfl
  exact ⟨TruncatedWittVector.ext fun i => (hall i i.2).1,
    TruncatedWittVector.ext fun i => by rw [TruncatedWittVector.coeff_zero]; exact (hall i i.2).2⟩

lemma mvWnReduce_eq_of_wnEq_poly_zero {n k : ℕ} {W₁ W₂ U : Wn p n (MvPolynomial (Fin k) L)}
    (hU0 : mvWnEval p U 0 = 0)
    (hdiff : (W₁ - mvWnConst p (mvWnEval p W₁ 0)) - (W₂ - mvWnConst p (mvWnEval p W₂ 0)) = wnWp p n U) :
    mvWnReduce p W₁ = mvWnReduce p W₂ := by
  obtain ⟨U₁, hU₁0, hwp₁⟩ := mvWnReduce_sub_inWnWP p W₁
  obtain ⟨U₂, hU₂0, hwp₂⟩ := mvWnReduce_sub_inWnWP p W₂
  have hrel : mvWnReduce p W₁ - mvWnReduce p W₂ = wnWp p n (U - U₁ + U₂) := by
    rw [map_add, map_sub, ← hdiff, ← hwp₁, ← hwp₂]; abel
  have h0 : mvWnEval p (U - U₁ + U₂) 0 = 0 := by
    unfold mvWnEval at hU0 hU₁0 hU₂0 ⊢
    rw [map_add, map_sub, hU0, hU₁0, hU₂0, sub_self, zero_add]
  exact (mvWnReduce_unique p (mvWnReduce_coord_reduced p W₁) (mvWnReduce_coord_reduced p W₂)
    h0 hrel).1

/-- **Multivariable Length-`n` Witt Collapse (`IsMvWnCollapsedAt`):**
`W ∈ W_n(L[X_1, ..., X_k])` is `W_n`-collapsed on `B°(0, r)` iff EVERY coordinate of `mvWnReduce p W`
is `W_1`-collapsed on `B°(0, r)`. -/
def IsMvWnCollapsedAt {n k : ℕ} (W : Wn p n (MvPolynomial (Fin k) L)) (r : Fin k → ℝ) : Prop :=
  ∀ i : Fin n, IsMvCollapsedAt v p ((mvWnReduce p W).coeff i) r

lemma mvWnReduce_mem_mvPolyBallSubring_iff {n k : ℕ} (W : Wn p n (MvPolynomial (Fin k) L)) (r : Fin k → ℝ) :
    IsMvWnCollapsedAt v p W r ↔ ∀ i : Fin n, (mvWnReduce p W).coeff i ∈ mvPolyBallSubring v r := by
  constructor
  · intro hcol i d
    have hred := mvWnReduce_coord_reduced p W i
    by_cases hd0 : d = 0
    · subst hd0
      have h0 := congrArg (fun z => z.coeff i) (mvWnReduce_eval_zero p W)
      rw [coeff_mvWnEval, TruncatedWittVector.coeff_zero, mv_eval_zero_eq_coeff_zero] at h0
      rw [h0]; exact hasValGe_zero v _
    · by_cases hall : ∀ j : Fin k, p ∣ d j
      · rw [← hred, mvAsReduce_coeff_all_dvd p _ hd0 hall]; exact hasValGe_zero v _
      · push Not at hall
        have := hcol i d hd0 hall
        rwa [hred] at this
  · intro hmem i d _ _
    rw [mvWnReduce_coord_reduced p W i]; exact hmem i d

lemma isMvWnCollapsedAt_of_mvPolyBallSubring {n k : ℕ} {S : Wn p n (MvPolynomial (Fin k) L)}
    {r : Fin k → ℝ} (hS0 : mvWnEval p S 0 = 0)
    (hS_mem : ∀ i : Fin n, S.coeff i ∈ mvPolyBallSubring v r) :
    IsMvWnCollapsedAt v p S r := by
  have : CharP (MvPolynomial (Fin k) L) p := charP_mvPoly p k
  let B := mvPolyBallSubring v r
  have : CharP B p :=
    ⟨fun m => by rw [← B.subtype_injective.eq_iff, map_natCast, map_zero,
      CharP.cast_eq_zero_iff (MvPolynomial (Fin k) L) p]⟩
  have hstep_mem : ∀ (j : ℕ) (hj : j < n) (X : Wn p n (MvPolynomial (Fin k) L)),
      (∀ i : Fin n, X.coeff i ∈ B) →
      (∀ i : Fin n, (mvWnReduceStep p j hj X).coeff i ∈ B) := by
    intro j hj X hX
    let XB : Wn p n B := TruncatedWittVector.mk p fun i => ⟨X.coeff i, hX i⟩
    have hXB : wnMap p n B.subtype XB = X := TruncatedWittVector.ext fun i => by simp [XB]
    let uB : B := ⟨mvAsReduceU p (X.coeff ⟨j, hj⟩), mvPolyBallSubring_mvAsReduceU v p (hX ⟨j, hj⟩)⟩
    let stepB : Wn p n B := XB - wnWp p n (wnVShift p hj.le (wnTeich p (n - j) uB))
    have hstepB : wnMap p n B.subtype stepB = mvWnReduceStep p j hj X := by
      dsimp only [stepB, mvWnReduceStep]
      rw [map_sub, hXB, wnMap_wp, wnMap_VShift, wnMap_teich]; rfl
    intro i; rw [← hstepB, coeff_wnMap]; exact (stepB.coeff i).2
  have haux_mem : ∀ (j : ℕ) (hj : j ≤ n) (X : Wn p n (MvPolynomial (Fin k) L)),
      (∀ i : Fin n, X.coeff i ∈ B) →
      (∀ i : Fin n, (mvWnReduceAux p j hj X).coeff i ∈ B) := by
    intro j; induction j with
    | zero => intro _ X hX; exact hX
    | succ j ih => intro hj X hX; exact hstep_mem j hj _ (ih (Nat.le_of_succ_le hj) X hX)
  rw [mvWnReduce_mem_mvPolyBallSubring_iff]
  unfold mvWnReduce
  rw [hS0, show mvWnConst p (0 : Wn p n L) = (0 : Wn p n (MvPolynomial (Fin k) L)) from
    map_zero (wnMap p n MvPolynomial.C), sub_zero]
  exact haux_mem n le_rfl S hS_mem

lemma isMvWnCollapsedAt_zero {n k : ℕ} (r : Fin k → ℝ) :
    IsMvWnCollapsedAt v p (0 : Wn p n (MvPolynomial (Fin k) L)) r := by
  apply isMvWnCollapsedAt_of_mvPolyBallSubring v p (map_zero _)
  intro i; rw [TruncatedWittVector.coeff_zero]; exact (mvPolyBallSubring v r).zero_mem

lemma isMvWnCollapsedAt_add {n k : ℕ} {W₁ W₂ : Wn p n (MvPolynomial (Fin k) L)} {r : Fin k → ℝ}
    (h1 : IsMvWnCollapsedAt v p W₁ r) (h2 : IsMvWnCollapsedAt v p W₂ r) :
    IsMvWnCollapsedAt v p (W₁ + W₂) r := by
  let B := mvPolyBallSubring v r
  let R₁ := mvWnReduce p W₁
  let R₂ := mvWnReduce p W₂
  have hR₁_mem : ∀ i : Fin n, R₁.coeff i ∈ B := (mvWnReduce_mem_mvPolyBallSubring_iff v p W₁ r).mp h1
  have hR₂_mem : ∀ i : Fin n, R₂.coeff i ∈ B := (mvWnReduce_mem_mvPolyBallSubring_iff v p W₂ r).mp h2
  let R₁B : Wn p n B := TruncatedWittVector.mk p fun i => ⟨R₁.coeff i, hR₁_mem i⟩
  let R₂B : Wn p n B := TruncatedWittVector.mk p fun i => ⟨R₂.coeff i, hR₂_mem i⟩
  have hS_mem : ∀ i : Fin n, (R₁ + R₂).coeff i ∈ B := by
    intro i
    have hmap : wnMap p n B.subtype (R₁B + R₂B) = R₁ + R₂ := by
      rw [map_add]; congr 1 <;> (apply TruncatedWittVector.ext; intro j; simp [R₁B, R₂B])
    rw [← hmap, coeff_wnMap]; exact ((R₁B + R₂B).coeff i).2
  have hS0 : mvWnEval p (R₁ + R₂) 0 = 0 := by
    unfold mvWnEval; rw [map_add]
    change mvWnEval p R₁ 0 + mvWnEval p R₂ 0 = 0
    rw [mvWnReduce_eval_zero, mvWnReduce_eval_zero, add_zero]
  have hcolS : IsMvWnCollapsedAt v p (R₁ + R₂) r :=
    isMvWnCollapsedAt_of_mvPolyBallSubring v p hS0 hS_mem
  obtain ⟨U₁, hU₁0, hwp₁⟩ := mvWnReduce_sub_inWnWP p W₁
  obtain ⟨U₂, hU₂0, hwp₂⟩ := mvWnReduce_sub_inWnWP p W₂
  have hreq : mvWnReduce p (W₁ + W₂) = mvWnReduce p (R₁ + R₂) := by
    apply mvWnReduce_eq_of_wnEq_poly_zero p (U := U₁ + U₂)
    · unfold mvWnEval at hU₁0 hU₂0 ⊢; rw [map_add, hU₁0, hU₂0, add_zero]
    · rw [hS0, show mvWnConst p (0 : Wn p n L) = (0 : Wn p n (MvPolynomial (Fin k) L)) from
        map_zero (wnMap p n MvPolynomial.C), sub_zero, map_add, ← hwp₁, ← hwp₂]
      have hc : mvWnConst p (mvWnEval p (W₁ + W₂) 0) =
          (mvWnConst p (mvWnEval p W₁ 0) : Wn p n (MvPolynomial (Fin k) L)) +
          mvWnConst p (mvWnEval p W₂ 0) := by
        unfold mvWnConst mvWnEval; rw [map_add, map_add]
      rw [hc]; abel
  unfold IsMvWnCollapsedAt; rw [hreq]; exact hcolS

lemma isMvWnCollapsedAt_nsmul {n k : ℕ} (c : ℕ) {W : Wn p n (MvPolynomial (Fin k) L)} {r : Fin k → ℝ}
    (h : IsMvWnCollapsedAt v p W r) : IsMvWnCollapsedAt v p (c • W) r := by
  induction c with
  | zero => simpa using isMvWnCollapsedAt_zero v p r
  | succ c ih => rw [succ_nsmul]; exact isMvWnCollapsedAt_add v p ih h

lemma isMvWnCollapsedAt_zsmul {n k : ℕ} (c : ZMod (p ^ n)) {W : Wn p n (MvPolynomial (Fin k) L)}
    {r : Fin k → ℝ} (h : IsMvWnCollapsedAt v p W r) :
    IsMvWnCollapsedAt v p (wnZsmul p n c W) r :=
  isMvWnCollapsedAt_nsmul v p c.val h

/-- The `ℤ/p^nℤ`-submodule of `W_n`-collapsed linear combinations of `m` multivariable length-`n`
polynomial Witt vectors on the open polydisk `B°(0, r)`. -/
def mvWnCollapsedSubmodule {n k m : ℕ}
    (W : Fin m → Wn p n (MvPolynomial (Fin k) L)) (r : Fin k → ℝ) :
    Submodule (ZMod (p ^ n)) (Fin m → ZMod (p ^ n)) where
  carrier := { c | IsMvWnCollapsedAt v p (wnLinComb p W c) r }
  zero_mem' := by
    have : CharP (MvPolynomial (Fin k) L) p := charP_mvPoly p k
    change IsMvWnCollapsedAt v p (wnLinComb p W 0) r
    rw [wnLinComb_zero]; exact isMvWnCollapsedAt_zero v p r
  add_mem' := fun {a b} ha hb => by
    have : CharP (MvPolynomial (Fin k) L) p := charP_mvPoly p k
    change IsMvWnCollapsedAt v p (wnLinComb p W (a + b)) r
    rw [wnLinComb_add]; exact isMvWnCollapsedAt_add v p ha hb
  smul_mem' := fun a {c} hc => by
    have : CharP (MvPolynomial (Fin k) L) p := charP_mvPoly p k
    change IsMvWnCollapsedAt v p (wnLinComb p W (a • c)) r
    rw [wnLinComb_smul]; exact isMvWnCollapsedAt_zsmul v p a hc

lemma isMvWnCollapsedAt_eval_wnEq
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    {n k : ℕ} {W : Wn p n (MvPolynomial (Fin k) L)} {r : Fin k → ℝ}
    (hcol : IsMvWnCollapsedAt v p W r) {z : Fin k → L} (hz : ∀ j : Fin k, HasValGt v (z j) (r j)) :
    WnEq p n (mvWnEval p W z) (mvWnEval p W 0) := by
  obtain ⟨U, _, hwp⟩ := mvWnReduce_sub_inWnWP p W
  have hdiff : mvWnEval p W z - mvWnEval p W 0 =
      mvWnEval p (mvWnReduce p W) z + wnWp p n (mvWnEval p U z) := by
    have hev := congrArg (fun X => mvWnEval p X z) hwp
    have hev1 : mvWnEval p ((W - mvWnConst p (mvWnEval p W 0)) - mvWnReduce p W) z =
        mvWnEval p W z - mvWnEval p W 0 - mvWnEval p (mvWnReduce p W) z := by
      unfold mvWnEval; rw [map_sub, map_sub]
      have hcz : wnMap p n (MvPolynomial.eval z) (mvWnConst p (wnMap p n (MvPolynomial.eval 0) W)) =
          wnMap p n (MvPolynomial.eval 0) W := mvWnEval_const p _ z
      rw [hcz]
    have hev2 : mvWnEval p (wnWp p n U) z = wnWp p n (mvWnEval p U z) := wnMap_wp p n _ U
    rw [hev1, hev2] at hev; rw [← hev]; abel
  unfold WnEq; rw [hdiff]
  apply inWnWP_add p _ ⟨mvWnEval p U z, rfl⟩
  apply inWnWP_of_val_lt_one p v hHensel
  intro i; rw [coeff_mvWnEval]
  have hmem := (mvWnReduce_mem_mvPolyBallSubring_iff v p W r).mp hcol i
  have h0 : ((mvWnReduce p W).coeff i).coeff 0 = 0 := by
    have := congrArg (fun x => x.coeff i) (mvWnReduce_eval_zero p W)
    rw [coeff_mvWnEval, TruncatedWittVector.coeff_zero, mv_eval_zero_eq_coeff_zero] at this
    exact this
  set g := (mvWnReduce p W).coeff i
  have hgt : HasValGt v (MvPolynomial.eval z g) 0 := by
    conv_lhs => rw [g.as_sum, map_sum]
    apply hasValGt_sum; intro d _
    rw [MvPolynomial.eval_monomial]
    by_cases hd0 : d = 0
    · subst hd0; rw [h0, zero_mul]; exact hasValGt_zero v _
    · have hex : ∃ j₀ : Fin k, 1 ≤ d j₀ := by
        by_contra hall; push Not at hall
        exact hd0 (Finsupp.ext fun j => by have := hall j; change d j = 0; omega)
      obtain ⟨j₀, hj₀⟩ := hex
      have hprod_eq : d.prod (fun j e => z j ^ e) = ∏ j : Fin k, z j ^ d j := by
        unfold Finsupp.prod
        exact Finset.prod_subset (Finset.subset_univ _) fun j _ hj => by
          dsimp only; rw [Finsupp.notMem_support_iff.mp hj, pow_zero]
      rw [hprod_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      have h1 : HasValGt v (z j₀ ^ d j₀) ((d j₀ : ℝ) * r j₀) := hasValGt_pow v (hz j₀) hj₀
      have h2 : HasValGe v (∏ j ∈ Finset.univ.erase j₀, z j ^ d j)
          (∑ j ∈ Finset.univ.erase j₀, (d j : ℝ) * r j) := by
        have hgen : ∀ s : Finset (Fin k),
            HasValGe v (∏ j ∈ s, z j ^ d j) (∑ j ∈ s, (d j : ℝ) * r j) := by
          intro s; classical
          induction s using Finset.induction_on with
          | empty => simp; exact Or.inr (le_of_eq (addVal_one v).symm)
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha]
            exact CoupledAS.hasValGe_mul v
              (CoupledAS.hasValGe_pow v (hasValGt_imp_hasValGe v (hz a)) (d a)) ih
        exact hgen _
      have hprod_gt : HasValGt v (z j₀ ^ d j₀ * ∏ j ∈ Finset.univ.erase j₀, z j ^ d j) (mvDotR d r) := by
        have hm := hasValGt_mul_of_gt_ge v h1 h2
        apply hasValGt_mono v _ hm
        unfold mvDotR; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
      have hm := hasValGt_mul_of_ge_gt v (hmem d) hprod_gt
      exact hasValGt_mono v (by linarith) hm
  exact (val_lt_one_iff_hasValGt_zero v _).mpr hgt

/-- **THEOREM 2C-2 (Exact Multivariable All-Length `W_n` Polydisk Theorem — ALL `n ≥ 1`, ALL Radius Regimes!):**
Over ANY perfect rank-1 characteristic-$p$ valued field $(L, v)$ with $\mathfrak{m}_L \subseteq \wp(L)$
and nontrivial valuation, for EVERY Witt length $n \ge 1$, EVERY $k, m \in \mathbb{N}$, EVERY $m$-tuple
of $k$-variable length-$n$ polynomial Witt vectors $W_1, \dots, W_m \in W_n(L[X_1, \dots, X_k])$,
EVERY center $\mathbf{x}_0 \in L^k$, and EVERY radius vector $\mathbf{r} \in \mathbb{R}^k$
(pure negative, mixed $r_1 > 0 > r_2$, boundary $r_1 = 0 > r_2$, or positive!), the joint image on the
open polydisk $B^\circ(\mathbf{x}_0, \mathbf{r})$ in $(W_n(L) / \wp_n(W_n(L)))^m$ is **EXACTLY** the
single $\mathbb{Z}/p^n\mathbb{Z}$-submodule coset cut out by `mvWnCollapsedSubmodule`!
Proved cleanly with ZERO carry-tracking by monomial-curve pullback (`exists_monomial_curve_preserving_noncollapse`)
+ `wn_init_add_VShift` + Wave 5's `exact_coupled_Wn_image`! -/
theorem exact_multivar_Wn_polydisk_image
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {n k m : ℕ} (hn : 1 ≤ n)
    (W : Fin m → Wn p n (MvPolynomial (Fin k) L)) (x₀ : Fin k → L) (r : Fin k → ℝ)
    (ξ : Fin m → Wn p n L) :
    (∃ x : Fin k → L, (∀ j : Fin k, HasValGt v (x j - x₀ j) (r j)) ∧
      ∀ i : Fin m, WnEq p n (mvWnEval p (W i) x) (ξ i)) ↔
    (∀ c ∈ mvWnCollapsedSubmodule v p (fun i => mvWnShift p (W i) x₀) r,
      WnEq p n (wnLinComb p (fun i => mvWnEval p (W i) x₀) c) (wnLinComb p ξ c)) := by
  classical
  have : CharP (MvPolynomial (Fin k) L) p := charP_mvPoly p k
  have : NeZero (p ^ n) := ⟨(pow_pos (Fact.out : p.Prime).pos n).ne'⟩
  let W_sh : Fin m → Wn p n (MvPolynomial (Fin k) L) := fun i => mvWnShift p (W i) x₀
  constructor
  · rintro ⟨x, hx, hsol⟩ c hc
    let z : Fin k → L := fun j => x j - x₀ j
    have hev_z : mvWnEval p (wnLinComb p W_sh c) z = wnLinComb p (fun i => mvWnEval p (W i) x) c := by
      unfold mvWnEval; rw [wnLinComb_map]
      refine congrArg (fun f => wnLinComb p f c) (funext fun i => ?_)
      change mvWnEval p (mvWnShift p (W i) x₀) z = mvWnEval p (W i) x
      rw [mvWnEval_shift]
      have hxz : (fun j => x₀ j + z j) = x := funext fun j => add_sub_cancel (x₀ j) (x j)
      rw [hxz]
    have hev_0 : mvWnEval p (wnLinComb p W_sh c) 0 = wnLinComb p (fun i => mvWnEval p (W i) x₀) c := by
      unfold mvWnEval; rw [wnLinComb_map]
      refine congrArg (fun f => wnLinComb p f c) (funext fun i => ?_)
      change mvWnEval p (mvWnShift p (W i) x₀) 0 = mvWnEval p (W i) x₀
      rw [mvWnEval_shift]
      have h0 : (fun j => x₀ j + (0 : Fin k → L) j) = x₀ := funext fun j => add_zero (x₀ j)
      rw [h0]
    have hcon := isMvWnCollapsedAt_eval_wnEq v p hHensel hc hx
    rw [hev_z, hev_0] at hcon
    exact wnEq_trans p (wnEq_symm p hcon) (wnEq_linComb p c hsol)
  · intro haff
    let badC : Finset (Fin m → ZMod (p ^ n)) :=
      Finset.univ.filter fun c => c ∉ mvWnCollapsedSubmodule v p W_sh r
    have hfirst_ex : ∀ c ∈ badC,
        ∃ i₀ : ℕ, ∃ hi₀ : i₀ < n,
          ¬ IsMvCollapsedAt v p ((mvWnReduce p (wnLinComb p W_sh c)).coeff ⟨i₀, hi₀⟩) r ∧
          ∀ j : ℕ, j < i₀ → ∀ hj : j < n,
            IsMvCollapsedAt v p ((mvWnReduce p (wnLinComb p W_sh c)).coeff ⟨j, hj⟩) r := by
      intro c hc
      have hnc : ¬ IsMvWnCollapsedAt v p (wnLinComb p W_sh c) r := (Finset.mem_filter.mp hc).2
      unfold IsMvWnCollapsedAt at hnc; push Not at hnc
      obtain ⟨i, hi⟩ := hnc
      have hex : ∃ j : ℕ, ∃ hj : j < n, ¬ IsMvCollapsedAt v p ((mvWnReduce p (wnLinComb p W_sh c)).coeff ⟨j, hj⟩) r :=
        ⟨i.1, i.2, hi⟩
      let i₀ := Nat.find hex
      have hspec := Nat.find_spec hex
      obtain ⟨hi₀, hnot⟩ := hspec
      refine ⟨i₀, hi₀, hnot, fun j hjlt hj => ?_⟩
      by_contra hbad
      exact Nat.find_min hex hjlt ⟨hj, hbad⟩
    choose i₀_of hi₀_of hnot_of hmin_of using fun c : {c // c ∈ badC} => hfirst_ex c.1 c.2
    let 𝒢 : Finset (MvPolynomial (Fin k) L) :=
      badC.attach.image fun c => (mvWnReduce p (wnLinComb p W_sh c.1)).coeff ⟨i₀_of c, hi₀_of c⟩
    have hred : ∀ g ∈ 𝒢, mvAsReduce p g = g := by
      intro g hg; obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hg
      exact mvWnReduce_coord_reduced p _ _
    have huncol : ∀ g ∈ 𝒢, ¬ IsMvCollapsedAt v p g r := by
      intro g hg; obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hg
      exact hnot_of c
    obtain ⟨a, w, hw_pos, ha_ne, ha_lo, hpres⟩ :=
      exists_monomial_curve_preserving_noncollapse v p hNontriv r 𝒢 hred huncol
    let φ : MvPolynomial (Fin k) L →+* Polynomial L := monomialCurveHom a w
    let W1d : Fin m → Wn p n (Polynomial L) := fun i => wnMap p n φ (W_sh i)
    have hφ_eval0 : ∀ X : Wn p n (MvPolynomial (Fin k) L),
        wnEval p (wnMap p n φ X) 0 = mvWnEval p X 0 := by
      intro X; ext i; rw [coeff_wnEval, coeff_wnMap, coeff_mvWnEval]
      exact monomialCurveHom_eval_zero a hw_pos (X.coeff i)
    have hW1d_eval0 : ∀ i : Fin m, wnEval p (W1d i) 0 = mvWnEval p (W i) x₀ := by
      intro i; dsimp only [W1d]; rw [hφ_eval0]
      dsimp only [W_sh]; rw [mvWnEval_shift]
      have h0 : (fun j => x₀ j + (0 : Fin k → L) j) = x₀ := funext fun j => add_zero (x₀ j)
      rw [h0]
    have hsub_le : wnCollapsedSubmodule v p (fun i => wnShift p (W1d i) 0) 0 ≤
        mvWnCollapsedSubmodule v p W_sh r := by
      intro c hc
      by_contra hnc
      have hc_bad : c ∈ badC := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hnc⟩
      let cb : {c // c ∈ badC} := ⟨c, hc_bad⟩
      let i₀ := i₀_of cb
      have hi₀ : i₀ < n := hi₀_of cb
      let Wc := wnLinComb p W_sh c
      let R_c := mvWnReduce p Wc
      have hW1d_comb : wnLinComb p (fun i => wnShift p (W1d i) 0) c = wnMap p n φ Wc := by
        dsimp only [Wc, W1d]
        have hsh : (fun i => wnShift p (wnMap p n φ (W_sh i)) 0) = fun i => wnMap p n φ (W_sh i) :=
          funext fun i => wnShift_zero p _
        rw [hsh, wnLinComb_map]
      have hcol_Wc : IsWnCollapsedAt v p (wnMap p n φ Wc) 0 := by rwa [← hW1d_comb]
      -- Transfer `IsWnCollapsedAt` from `wnMap φ Wc` to `wnMap φ R_c` via `wnReduce_eq_of_wnEq_poly_zero`:
      obtain ⟨U_c, hUc0, hUc_wp⟩ := mvWnReduce_sub_inWnWP p Wc
      have hcol_Rc : IsWnCollapsedAt v p (wnMap p n φ R_c) 0 := by
        have hreq : wnReduce p (wnMap p n φ Wc) = wnReduce p (wnMap p n φ R_c) := by
          apply wnReduce_eq_of_wnEq_poly_zero p (U := wnMap p n φ U_c)
          · rw [hφ_eval0, hUc0]
          · have hR0 : wnEval p (wnMap p n φ R_c) 0 = 0 := by rw [hφ_eval0]; exact mvWnReduce_eval_zero p Wc
            rw [hR0, show wnConst p (0 : Wn p n L) = 0 from map_zero (wnMap p n Polynomial.C), sub_zero]
            have hconst_φ : wnMap p n φ (mvWnConst p (mvWnEval p Wc 0)) =
                wnConst p (wnEval p (wnMap p n φ Wc) 0) := by
              rw [hφ_eval0]; ext i; rw [coeff_wnMap, coeff_mvWnConst, coeff_wnConst]
              dsimp only [φ, monomialCurveHom]; rw [MvPolynomial.eval₂Hom_C]
            have hmap := congrArg (wnMap p n φ) hUc_wp
            rw [map_sub, map_sub, hconst_φ, wnMap_wp] at hmap
            exact hmap
        unfold IsWnCollapsedAt at hcol_Wc ⊢
        rwa [← hreq]
      -- Truncate `wnMap φ R_c` to length `i₀ + 1`, split `I + V^{i₀}(T)`, kill `I`, apply `V`-cancellation!
      let R' : Wn p (i₀ + 1) (Polynomial L) := TruncatedWittVector.truncate (Nat.succ_le_of_lt hi₀) (wnMap p n φ R_c)
      have hcol_R' : IsWnCollapsedAt v p R' 0 := by
        intro j
        have htr := congrArg (fun z => z.coeff j) (wnReduce_truncate p (Nat.succ_le_of_lt hi₀) (wnMap p n φ R_c))
        rw [TruncatedWittVector.coeff_truncate] at htr
        rw [← htr]
        exact hcol_Rc (Fin.castLE (Nat.succ_le_of_lt hi₀) j)
      let I_p : Wn p (i₀ + 1) (Polynomial L) := wnInit p (Nat.le_succ i₀) R'
      let T_p : Wn p (i₀ + 1 - i₀) (Polynomial L) := wnTail p (Nat.le_succ i₀) R'
      have hcol_I : IsWnCollapsedAt v p I_p 0 := by
        apply isWnCollapsedAt_of_polyBallSubring v p
        · ext j; rw [coeff_wnEval, TruncatedWittVector.coeff_zero]; dsimp only [I_p]; rw [coeff_wnInit]
          split_ifs with hj
          · dsimp only [R']; rw [TruncatedWittVector.coeff_truncate, coeff_wnMap]
            rw [monomialCurveHom_eval_zero a hw_pos]
            have h0 := congrArg (fun z => z.coeff (Fin.castLE (Nat.succ_le_of_lt hi₀) j)) (mvWnReduce_eval_zero p Wc)
            simpa [coeff_mvWnEval] using h0
          · exact Polynomial.eval_zero
        · intro j; dsimp only [I_p]; rw [coeff_wnInit]
          split_ifs with hj
          · dsimp only [R']; rw [TruncatedWittVector.coeff_truncate, coeff_wnMap]
            apply monomialCurveHom_mem_polyBallSubring v ha_ne (fun t => (ha_lo t).le)
            have hj_lt : j.1 < n := lt_trans hj hi₀
            have hcol_j : IsMvCollapsedAt v p (R_c.coeff ⟨j.1, hj_lt⟩) r := hmin_of cb j.1 hj hj_lt
            have hred_j : mvAsReduce p (R_c.coeff ⟨j.1, hj_lt⟩) = R_c.coeff ⟨j.1, hj_lt⟩ :=
              mvWnReduce_coord_reduced p Wc ⟨j.1, hj_lt⟩
            have h0_j : (R_c.coeff ⟨j.1, hj_lt⟩).coeff 0 = 0 := by
              have h0 := congrArg (fun z => z.coeff ⟨j.1, hj_lt⟩) (mvWnReduce_eval_zero p Wc)
              rw [coeff_mvWnEval, TruncatedWittVector.coeff_zero, mv_eval_zero_eq_coeff_zero] at h0
              exact h0
            have hcast : Fin.castLE (Nat.succ_le_of_lt hi₀) j = ⟨j.1, hj_lt⟩ := Fin.ext rfl
            rw [hcast]
            intro d
            by_cases hd0 : d = 0
            · subst hd0; rw [h0_j]; exact hasValGe_zero v _
            · by_cases hall : ∀ t : Fin k, p ∣ d t
              · rw [← hred_j, mvAsReduce_coeff_all_dvd p _ hd0 hall]; exact hasValGe_zero v _
              · push Not at hall
                have := hcol_j d hd0 hall
                rwa [hred_j] at this
          · exact (polyBallSubring v 0).zero_mem
      have hneg_I : wnZsmul p (i₀ + 1) (-1) I_p = -I_p := by
        have hsum : I_p + wnZsmul p (i₀ + 1) (-1) I_p = 0 := by
          conv_lhs => arg 1; rw [← wnZsmul_one p (i₀ + 1) I_p]
          rw [← wnZsmul_add_scalar, add_neg_cancel, wnZsmul_zero]
        exact eq_neg_of_add_eq_zero_right hsum
      have hVT_eq : wnVShift p (Nat.le_succ i₀) T_p = R' + wnZsmul p (i₀ + 1) (-1) I_p := by
        rw [hneg_I]
        have hsp : I_p + wnVShift p (Nat.le_succ i₀) T_p = R' := wn_init_add_VShift p (Nat.le_succ i₀) R'
        rw [← hsp]; abel
      have hcol_VT : IsWnCollapsedAt v p (wnVShift p (Nat.le_succ i₀) T_p) 0 := by
        rw [hVT_eq]; exact isWnCollapsedAt_add v p hcol_R' (isWnCollapsedAt_zsmul v p (-1) hcol_I)
      have hcol_T : IsWnCollapsedAt v p T_p 0 := (isWnCollapsedAt_VShift_iff v p (Nat.le_succ i₀) T_p 0).mp hcol_VT
      have hT0 : wnEval p T_p 0 = 0 := by
        ext j; rw [coeff_wnEval, TruncatedWittVector.coeff_zero]
        dsimp only [T_p, R']; rw [coeff_wnTail, TruncatedWittVector.coeff_truncate, coeff_wnMap]
        rw [monomialCurveHom_eval_zero a hw_pos]
        have h0 := congrArg (fun z => z.coeff (Fin.castLE (Nat.succ_le_of_lt hi₀) ⟨j.1 + i₀, by omega⟩))
          (mvWnReduce_eval_zero p Wc)
        simpa [coeff_mvWnEval] using h0
      obtain ⟨U_T, _, hUT_wp⟩ := wnReduce_sub_inWnWP p T_p
      have h0_diff := congrArg (fun z => z.coeff ⟨0, by omega⟩) hUT_wp
      rw [hT0, show wnConst p (0 : Wn p (i₀ + 1 - i₀) L) = 0 from map_zero (wnMap p _ Polynomial.C), sub_zero,
        coeff_zero_sub p (by omega : 1 ≤ i₀ + 1 - i₀), coeff_zero_wp p (by omega : 1 ≤ i₀ + 1 - i₀)] at h0_diff
      have hcol_T0 : IsCollapsedAt v p (T_p.coeff ⟨0, by omega⟩) 0 :=
        isCollapsedAt_of_asEq_poly v p ⟨U_T.coeff ⟨0, by omega⟩, h0_diff.symm⟩ (hcol_T ⟨0, by omega⟩)
      have hT0_eq : T_p.coeff ⟨0, by omega⟩ = φ (R_c.coeff ⟨i₀, hi₀⟩) := by
        dsimp only [T_p, R']; rw [coeff_wnTail, TruncatedWittVector.coeff_truncate, coeff_wnMap]
        congr 1; apply congrArg R_c.coeff; exact Fin.ext (by simp)
      rw [hT0_eq] at hcol_T0
      exact hpres (R_c.coeff ⟨i₀, hi₀⟩) (Finset.mem_image_of_mem _ (Finset.mem_attach badC cb)) hcol_T0
    have haff1d : ∀ c ∈ wnCollapsedSubmodule v p (fun i => wnShift p (W1d i) 0) 0,
        WnEq p n (wnLinComb p (fun i => wnEval p (W1d i) 0) c) (wnLinComb p ξ c) := by
      intro c hc
      have h1 := haff c (hsub_le hc)
      simpa [hW1d_eval0] using h1
    obtain ⟨t, ht, hsol1d⟩ := (exact_coupled_Wn_image v p hHensel hNontriv hn W1d 0 0 ξ).mpr haff1d
    rw [sub_zero] at ht
    refine ⟨fun j => x₀ j + a j * t ^ w j, fun j => ?_, fun i => ?_⟩
    · rw [add_sub_cancel_left]
      have hpow : HasValGt v (t ^ w j) 0 := by
        have h := hasValGt_pow v ht (hw_pos j); rwa [mul_zero] at h
      have hm := hasValGt_mul_of_ge_gt v (Or.inr (ha_lo j).le) hpow
      rwa [add_zero] at hm
    · have h := hsol1d i
      have hev_eq : wnEval p (W1d i) t = mvWnEval p (W i) (fun j => x₀ j + a j * t ^ w j) := by
        ext j; rw [coeff_wnEval, coeff_mvWnEval]
        dsimp only [W1d, φ, W_sh]; rw [coeff_wnMap, coeff_mvWnShift, monomialCurveHom_eval, mvShiftPoly_eval]
      rwa [hev_eq] at h

end Target2CMultivariableWn

section Target2CImperfectContrast

private lemma laurent_zmod2_sq_coeff (z : LaurentSeries (ZMod 2)) (n : ℤ) :
    (z ^ 2).coeff n = if Even n then z.coeff (n / 2) else 0 := by
  classical
  rw [sq, HahnSeries.coeff_mul]
  let S := Finset.antidiagonal z.isPWO_support z.isPWO_support n
  have hinv : ∀ a : ZMod 2, a + a = 0 := by decide
  have hsq : ∀ a : ZMod 2, a * a = a := by decide
  have hswap : ∀ p ∈ S, (p.2, p.1) ∈ S := by
    intro p hp; dsimp only [S] at hp ⊢
    rw [Finset.mem_antidiagonal] at hp ⊢
    exact ⟨hp.2.1, hp.1, by linarith [hp.2.2]⟩
  have hdiag : ∀ p ∈ S, p.1 = p.2 → n = 2 * p.1 := by
    intro p hp heq; dsimp only [S] at hp
    rw [Finset.mem_antidiagonal] at hp; linarith [hp.2.2]
  have hpart : S = S.filter (fun p => p.1 = p.2) ∪
      (S.filter (fun p => p.1 < p.2) ∪ S.filter (fun p => p.2 < p.1)) := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp; rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inr (Or.inl ⟨hp, h⟩)
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr (Or.inr ⟨hp, h⟩)
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj1 : Disjoint (S.filter (fun p => p.1 = p.2))
      (S.filter (fun p => p.1 < p.2) ∪ S.filter (fun p => p.2 < p.1)) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_union] at hp1 hp2; omega
  have hdisj2 : Disjoint (S.filter (fun p => p.1 < p.2)) (S.filter (fun p => p.2 < p.1)) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [Finset.mem_filter] at hp1 hp2; omega
  change ∑ p ∈ S, z.coeff p.1 * z.coeff p.2 = _
  rw [hpart, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
  have hoff : ∑ p ∈ S.filter (fun p => p.1 < p.2), z.coeff p.1 * z.coeff p.2 +
      ∑ p ∈ S.filter (fun p => p.2 < p.1), z.coeff p.1 * z.coeff p.2 = 0 := by
    have hbij : ∑ p ∈ S.filter (fun p => p.2 < p.1), z.coeff p.1 * z.coeff p.2 =
        ∑ p ∈ S.filter (fun p => p.1 < p.2), z.coeff p.2 * z.coeff p.1 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter] at hp ⊢; exact ⟨hswap p hp.1, hp.2⟩
      · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp; refine ⟨(p.2, p.1), ?_, rfl⟩
        simp only [Finset.mem_filter] at hp ⊢; exact ⟨hswap p hp.1, hp.2⟩
      · intro p _; rfl
    rw [hbij, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun p _ => by rw [mul_comm (z.coeff p.2)]; exact hinv _
  rw [hoff, add_zero]
  split_ifs with hev
  · obtain ⟨m, hm⟩ := hev
    have hdiv : n / 2 = m := by omega
    rw [hdiv]
    by_cases hm0 : z.coeff m = 0
    · rw [hm0]
      apply Finset.sum_eq_zero; intro p hp
      simp only [Finset.mem_filter] at hp
      have hpm : p.1 = m := by have := hdiag p hp.1 hp.2; omega
      rw [hpm, hm0, zero_mul]
    · have hmem : (m, m) ∈ S.filter (fun p => p.1 = p.2) := by
        rw [Finset.mem_filter]; refine ⟨?_, rfl⟩
        dsimp only [S]; rw [Finset.mem_antidiagonal]
        exact ⟨hm0, hm0, by omega⟩
      rw [Finset.sum_eq_single (m, m)]
      · exact hsq (z.coeff m)
      · intro p hp hne
        simp only [Finset.mem_filter] at hp
        have hpm : p.1 = m := by have := hdiag p hp.1 hp.2; omega
        exact absurd (Prod.ext hpm (hp.2.symm.trans hpm)) hne
      · intro h; exact (h hmem).elim
  · apply Finset.sum_eq_zero; intro p hp
    simp only [Finset.mem_filter] at hp
    have := hdiag p hp.1 hp.2
    exact absurd ⟨p.1, by omega⟩ hev

private lemma laurent_zmod2_wp_telescoping (z : LaurentSeries (ZMod 2)) (N : ℕ)
    (hN : (-(2 ^ N : ℤ)) < z.order) :
    ∑ k ∈ Finset.range (N + 1), (z ^ 2 - z).coeff (-(2 ^ k : ℤ)) = 0 := by
  have hterm : ∀ k ∈ Finset.range (N + 1),
      (z ^ 2 - z).coeff (-(2 ^ k : ℤ)) =
        (if k = 0 then 0 else z.coeff (-(2 ^ (k - 1) : ℤ))) - z.coeff (-(2 ^ k : ℤ)) := by
    intro k _
    rw [HahnSeries.coeff_sub, laurent_zmod2_sq_coeff]
    cases k with
    | zero =>
      simp only [pow_zero, ↓reduceIte]
      have hne : ¬ Even (-1 : ℤ) := by decide
      rw [ite_eq_right_iff.mpr fun h => absurd h hne]
    | succ k =>
      have hev : Even (-(2 ^ (k + 1) : ℤ)) := ⟨-(2 ^ k : ℤ), by push_cast [pow_succ]; ring⟩
      have hdiv : (-(2 ^ (k + 1) : ℤ)) / 2 = -(2 ^ k : ℤ) := by
        have h : -(2 ^ (k + 1) : ℤ) = (-(2 ^ k : ℤ)) * 2 := by push_cast [pow_succ]; ring
        rw [h, Int.mul_ediv_cancel _ (by norm_num)]
      rw [ite_eq_left_iff.mpr fun h => absurd hev h, hdiv]
      simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ']
  simp only [↓reduceIte, zero_sub, Nat.add_sub_cancel, Nat.succ_ne_zero]
  have htele := Finset.sum_range_sub' (fun k => z.coeff (-(2 ^ k : ℤ))) N
  rw [htele, pow_zero]
  have hlast : z.coeff (-(2 ^ N : ℤ)) = 0 := HahnSeries.coeff_eq_zero_of_lt_order hN
  rw [hlast]; ring

private lemma laurent_zmod2_coeff_neg1_eq_of_asEq {x y : LaurentSeries (ZMod 2)}
    (hx : ∀ n : ℤ, n < -1 → x.coeff n = 0) (hy : ∀ n : ℤ, n < -1 → y.coeff n = 0)
    (heq : ASEq 2 x y) : x.coeff (-1) = y.coeff (-1) := by
  obtain ⟨z, hz⟩ := heq
  let N : ℕ := Int.toNat (-z.order) + 1
  have hN : (-(2 ^ N : ℤ)) < z.order := by
    have hlt : (N : ℕ) < 2 ^ N := Nat.lt_pow_self (by norm_num)
    have hlt_z : (N : ℤ) < (2 ^ N : ℤ) := by exact_mod_cast hlt
    have hge : -z.order ≤ (Int.toNat (-z.order) : ℤ) := Int.self_le_toNat (-z.order)
    have hN_cast : (N : ℤ) = (Int.toNat (-z.order) : ℤ) + 1 := by dsimp only [N]; push_cast; rfl
    linarith
  have htele := laurent_zmod2_wp_telescoping z N hN
  have hwp : wp 2 z = z ^ 2 - z := rfl
  rw [← hwp, hz] at htele
  have hsum_single : ∀ w : LaurentSeries (ZMod 2), (∀ n : ℤ, n < -1 → w.coeff n = 0) →
      ∑ k ∈ Finset.range (N + 1), w.coeff (-(2 ^ k : ℤ)) = w.coeff (-1) := by
    intro w hw
    rw [Finset.sum_range_succ', pow_zero]
    have hrest : ∑ k ∈ Finset.range N, w.coeff (-(2 ^ (k + 1) : ℤ)) = 0 := by
      apply Finset.sum_eq_zero; intro k _
      apply hw
      have h1 : (2 : ℤ) ≤ 2 ^ (k + 1) := by
        have h : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast h
      linarith
    rw [hrest, zero_add]
  have hsplit : ∑ k ∈ Finset.range (N + 1), (x - y).coeff (-(2 ^ k : ℤ)) =
      ∑ k ∈ Finset.range (N + 1), x.coeff (-(2 ^ k : ℤ)) -
      ∑ k ∈ Finset.range (N + 1), y.coeff (-(2 ^ k : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _; exact HahnSeries.coeff_sub
  rw [hsplit, hsum_single x hx, hsum_single y hy] at htele
  exact sub_eq_zero.mp htele

/-- **THEOREM 2C-3a (Sharp Imperfect Counterexample on `𝔪_K × 𝔪_K` Over `K = 𝔽_2((t))`):**
Over **imperfect** `K₂ = LaurentSeries (ZMod 2)`, the 2-variable system
$$(t^{-2} X,\; t^{-2} Y,\; t^{-3} X Y)$$
on the open polydisk $\mathfrak{m}_{K_2} \times \mathfrak{m}_{K_2}$ cuts out the **exact bilinear
hyperquadric** $c = a \cdot b$ on the three $t^{-1}$-coordinates $(a, b, c) \in \mathbb{F}_2^3$:
- All four points $(0,0,0), (t^{-1},0,0), (0,t^{-1},0), (t^{-1},t^{-1},t^{-1})$ ARE attained;
- Their affine combination $(t^{-1}, t^{-1}, 0)$ is **NOT** attained (non-affine AND genuinely IP)!
This proves perfection of $L$ is **strictly indispensable** for Theorems 2C-1 and 2C-2! -/
theorem imperfect_F2_polydisk_bilinear_non_affine :
    let t_m1 : LaurentSeries (ZMod 2) := HahnSeries.single (-1) 1
    let t_m2 : LaurentSeries (ZMod 2) := HahnSeries.single (-2) 1
    let t_m3 : LaurentSeries (ZMod 2) := HahnSeries.single (-3) 1
    (∀ a b c : ZMod 2,
      (∃ x y : LaurentSeries (ZMod 2),
        (∀ n : ℤ, n ≤ 0 → x.coeff n = 0) ∧ (∀ n : ℤ, n ≤ 0 → y.coeff n = 0) ∧
        ASEq 2 (t_m2 * x) (HahnSeries.single (-1) a) ∧
        ASEq 2 (t_m2 * y) (HahnSeries.single (-1) b) ∧
        ASEq 2 (t_m3 * (x * y)) (HahnSeries.single (-1) c)) ↔ c = a * b) ∧
    (¬ ∃ x y : LaurentSeries (ZMod 2),
      (∀ n : ℤ, n ≤ 0 → x.coeff n = 0) ∧ (∀ n : ℤ, n ≤ 0 → y.coeff n = 0) ∧
      ASEq 2 (t_m2 * x) t_m1 ∧ ASEq 2 (t_m2 * y) t_m1 ∧ ASEq 2 (t_m3 * (x * y)) 0) := by
  intro t_m1 t_m2 t_m3
  have hmain : ∀ a b c : ZMod 2,
      (∃ x y : LaurentSeries (ZMod 2),
        (∀ n : ℤ, n ≤ 0 → x.coeff n = 0) ∧ (∀ n : ℤ, n ≤ 0 → y.coeff n = 0) ∧
        ASEq 2 (t_m2 * x) (HahnSeries.single (-1) a) ∧
        ASEq 2 (t_m2 * y) (HahnSeries.single (-1) b) ∧
        ASEq 2 (t_m3 * (x * y)) (HahnSeries.single (-1) c)) ↔ c = a * b := by
    intro a b c
    constructor
    · rintro ⟨x, y, hx, hy, h1, h2, h3⟩
      have hsingle_lt : ∀ (r : ZMod 2) (n : ℤ), n < -1 → (HahnSeries.single (-1 : ℤ) r).coeff n = 0 := by
        intro r n hn; rw [HahnSeries.coeff_single]; split_ifs with h
        · omega
        · rfl
      have ht2x_lt : ∀ n : ℤ, n < -1 → (t_m2 * x).coeff n = 0 := by
        intro n hn; dsimp only [t_m2]; rw [HahnSeries.coeff_single_mul, one_mul]; exact hx _ (by omega)
      have ht2y_lt : ∀ n : ℤ, n < -1 → (t_m2 * y).coeff n = 0 := by
        intro n hn; dsimp only [t_m2]; rw [HahnSeries.coeff_single_mul, one_mul]; exact hy _ (by omega)
      have hxy_le1 : ∀ m : ℤ, m ≤ 1 → (x * y).coeff m = 0 := by
        intro m hm; rw [HahnSeries.coeff_mul]
        apply Finset.sum_eq_zero; intro ij hij
        rw [Finset.mem_antidiagonal] at hij
        by_cases h1le : ij.1 ≤ 0
        · rw [hx ij.1 h1le, zero_mul]
        · rw [hy ij.2 (by omega), mul_zero]
      have ht3xy_lt : ∀ n : ℤ, n < -1 → (t_m3 * (x * y)).coeff n = 0 := by
        intro n hn; dsimp only [t_m3]; rw [HahnSeries.coeff_single_mul, one_mul]; exact hxy_le1 _ (by omega)
      have ha_eq : x.coeff 1 = a := by
        have h := laurent_zmod2_coeff_neg1_eq_of_asEq ht2x_lt (hsingle_lt a) h1
        dsimp only [t_m2] at h
        rw [HahnSeries.coeff_single_mul, one_mul, HahnSeries.coeff_single_same] at h
        have hsub : (-1 : ℤ) - (-2) = 1 := by norm_num
        rwa [hsub] at h
      have hb_eq : y.coeff 1 = b := by
        have h := laurent_zmod2_coeff_neg1_eq_of_asEq ht2y_lt (hsingle_lt b) h2
        dsimp only [t_m2] at h
        rw [HahnSeries.coeff_single_mul, one_mul, HahnSeries.coeff_single_same] at h
        have hsub : (-1 : ℤ) - (-2) = 1 := by norm_num
        rwa [hsub] at h
      have hxy_2 : (x * y).coeff 2 = x.coeff 1 * y.coeff 1 := by
        rw [HahnSeries.coeff_mul]
        by_cases h11 : (1, 1) ∈ Finset.antidiagonal x.isPWO_support y.isPWO_support 2
        · rw [Finset.sum_eq_single (1, 1)]
          · intro ij hij hne
            rw [Finset.mem_antidiagonal] at hij
            by_cases h1le : ij.1 ≤ 0
            · rw [hx ij.1 h1le, zero_mul]
            · by_cases h2le : ij.2 ≤ 0
              · rw [hy ij.2 h2le, mul_zero]
              · exact absurd (Prod.ext (by omega) (by omega)) hne
          · intro h; exact (h h11).elim
        · rw [Finset.mem_antidiagonal] at h11
          have h0 : x.coeff 1 = 0 ∨ y.coeff 1 = 0 := by
            by_contra h; push Not at h; exact h11 ⟨h.1, h.2, by norm_num⟩
          have hprod0 : x.coeff 1 * y.coeff 1 = 0 := h0.elim (fun h => by rw [h, zero_mul]) (fun h => by rw [h, mul_zero])
          rw [hprod0]
          apply Finset.sum_eq_zero; intro ij hij
          rw [Finset.mem_antidiagonal] at hij
          by_cases h1le : ij.1 ≤ 0
          · rw [hx ij.1 h1le, zero_mul]
          · by_cases h2le : ij.2 ≤ 0
            · rw [hy ij.2 h2le, mul_zero]
            · have hi1 : ij.1 = 1 := by omega
              have hj1 : ij.2 = 1 := by omega
              rw [hi1, hj1, hprod0]
      have hc_eq : x.coeff 1 * y.coeff 1 = c := by
        have h := laurent_zmod2_coeff_neg1_eq_of_asEq ht3xy_lt (hsingle_lt c) h3
        dsimp only [t_m3] at h
        rw [HahnSeries.coeff_single_mul, one_mul, HahnSeries.coeff_single_same] at h
        have hsub : (-1 : ℤ) - (-3) = 2 := by norm_num
        rw [hsub, hxy_2] at h; exact h
      rw [← hc_eq, ha_eq, hb_eq]
    · intro hc; subst hc
      refine ⟨HahnSeries.single 1 a, HahnSeries.single 1 b,
        fun n hn => by rw [HahnSeries.coeff_single]; split_ifs <;> first | omega | rfl,
        fun n hn => by rw [HahnSeries.coeff_single]; split_ifs <;> first | omega | rfl,
        ?_, ?_, ?_⟩
      · dsimp only [t_m2]; rw [HahnSeries.single_mul_single, one_mul]; norm_num; exact asEq_refl 2 _
      · dsimp only [t_m2]; rw [HahnSeries.single_mul_single, one_mul]; norm_num; exact asEq_refl 2 _
      · dsimp only [t_m3]; rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul]
        norm_num; exact asEq_refl 2 _
  refine ⟨hmain, fun h => ?_⟩
  have h0 : (0 : LaurentSeries (ZMod 2)) = HahnSeries.single (-1) 0 := by simp
  rw [h0] at h
  have hc := (hmain 1 1 0).mp h
  norm_num at hc

/-- **THEOREM 2C-3b (Sharp Perfect Contrast on the EXACT SAME System & Polydisk `𝔪_L × 𝔪_L`):**
Over ANY perfect rank-1 characteristic-2 valued field `(L, v)` with `𝔪_L ⊆ wp(L)` and any element
`π ∈ Lˣ` with `0 < addVal v π` (e.g., `t` in `𝔽_2((t))^perf`), the **EXACT SAME** 2-variable system
`(π⁻² X, π⁻² Y, π⁻³ X Y)` on the **EXACT SAME** open polydisk `𝔪_L × 𝔪_L = B°((0, 0), (0, 0))`
**SURJECTS ONTO ALL OF `(L / wp(L))^3`** (in particular hitting `([π⁻¹], [π⁻¹], [0])` effortlessly)! -/
theorem perfect_L_polydisk_bilinear_surjective
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    [CharP L 2] [PerfectRing L 2]
    (hHensel : ∀ u : L, v u < 1 → InWP 2 u)
    {π : L} (hπ_ne : π ≠ 0) (hπ_pos : 0 < addVal v π)
    (α β γ : L) :
    ∃ x y : L, HasValGt v x 0 ∧ HasValGt v y 0 ∧
      ASEq 2 (π⁻¹ ^ 2 * x) α ∧ ASEq 2 (π⁻¹ ^ 2 * y) β ∧ ASEq 2 (π⁻¹ ^ 3 * (x * y)) γ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hNontriv : ∃ π₀ : L, π₀ ≠ 0 ∧ v π₀ < 1 :=
    ⟨π, hπ_ne, (val_lt_one_iff_hasValGt_zero v π).mpr (Or.inr hπ_pos)⟩
  let X : MvPolynomial (Fin 2) L := MvPolynomial.X 0
  let Y : MvPolynomial (Fin 2) L := MvPolynomial.X 1
  let F : Fin 3 → MvPolynomial (Fin 2) L :=
    ![MvPolynomial.C (π⁻¹ ^ 2) * X, MvPolynomial.C (π⁻¹ ^ 2) * Y, MvPolynomial.C (π⁻¹ ^ 3) * (X * Y)]
  have hshift : ∀ f : MvPolynomial (Fin 2) L, mvShiftPoly f 0 = f := by
    intro f; unfold mvShiftPoly mvShiftPolyHom
    induction f using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.eval₂Hom_C]
    | add f g hf hg => rw [map_add, hf, hg]
    | mul_X f j hf => rw [map_mul, hf, MvPolynomial.eval₂Hom_X']; simp
  have hd_X : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ 0 := by
    intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
  have hd_Y : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ 0 := by
    intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
  have hd_XY : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ 0 := by
    intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
  have hpr_X : ∃ i : Fin 2, ¬ (2 ∣ (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) i) := ⟨0, by simp⟩
  have hpr_Y : ∃ i : Fin 2, ¬ (2 ∣ (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) i) := ⟨1, by simp⟩
  have hpr_XY : ∃ i : Fin 2, ¬ (2 ∣ (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) i) :=
    ⟨0, by simp⟩
  have hXY_mon : X * Y = MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) (1 : L) := by
    dsimp only [X, Y]; rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  have hlin_red : ∀ c : Fin 3 → ZMod 2, mvAsReduce 2 (mvLinComb 2 (fun i => mvShiftPoly (F i) 0) c) =
      MvPolynomial.monomial (Finsupp.single 0 1) (zcast 2 (c 0) * π⁻¹ ^ 2) +
      MvPolynomial.monomial (Finsupp.single 1 1) (zcast 2 (c 1) * π⁻¹ ^ 2) +
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (zcast 2 (c 2) * π⁻¹ ^ 3) := by
    intro c
    have hlc : mvLinComb 2 (fun i => mvShiftPoly (F i) 0) c =
        MvPolynomial.monomial (Finsupp.single 0 1) (zcast 2 (c 0) * π⁻¹ ^ 2) +
        MvPolynomial.monomial (Finsupp.single 1 1) (zcast 2 (c 1) * π⁻¹ ^ 2) +
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (zcast 2 (c 2) * π⁻¹ ^ 3) := by
      unfold mvLinComb; rw [Fin.sum_univ_three]; dsimp only; rw [hshift, hshift, hshift]
      simp only [F, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hXY_mon]
      dsimp only [X, Y]
      rw [MvPolynomial.X, MvPolynomial.X, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        ← map_mul, ← map_mul, ← map_mul, MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial,
        MvPolynomial.C_mul_monomial, mul_one, mul_one, mul_one]
    rw [hlc, mvAsReduce_add, mvAsReduce_add, mvAsReduce_monomial, mvAsReduce_monomial, mvAsReduce_monomial,
      mvSplitP_of_prim 2 hpr_X, mvSplitP_of_prim 2 hpr_Y, mvSplitP_of_prim 2 hpr_XY,
      frobInv_zero, frobInv_zero, frobInv_zero]
  have hsub_bot : ∀ c ∈ mvCollapsedSubspace v 2 (fun i => mvShiftPoly (F i) 0) 0, c = 0 := by
    intro c hc
    have hkill : ∀ (a : ZMod 2) (k : ℕ), 1 ≤ k → HasValGe v (zcast 2 a * π⁻¹ ^ k) 0 → a = 0 := by
      intro a k hk hge
      by_cases ha : a = 0
      · exact ha
      · exfalso
        have ha1 : a = 1 := by
          have hlt := ZMod.val_lt a
          have hne0 : a.val ≠ 0 := fun h0 => ha ((ZMod.val_eq_zero a).mp h0)
          have hv1 : a.val = 1 := by omega
          rw [← ZMod.natCast_zmod_val a, hv1]; simp
        rw [ha1, zcast_one, one_mul] at hge
        have hne : π⁻¹ ^ k ≠ 0 := pow_ne_zero k (inv_ne_zero hπ_ne)
        have hle := hge.resolve_left hne
        rw [addVal_pow v (inv_ne_zero hπ_ne) k, CoupledAS.addVal_inv v hπ_ne] at hle
        have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith
    have h0 : c 0 = 0 := by
      have h := hc (Finsupp.single 0 1) hd_X hpr_X
      rw [hlin_red, mv_coeff_add, mv_coeff_add, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial] at h
      have h10 : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
        intro heq; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq; simp at this
      have h20 : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
        intro heq; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq; simp at this
      unfold mvDotR at h
      simp only [h10, h20, ↓reduceIte, add_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, neg_zero] at h
      exact hkill (c 0) 2 (by omega) h
    have h1 : c 1 = 0 := by
      have h := hc (Finsupp.single 1 1) hd_Y hpr_Y
      rw [hlin_red, mv_coeff_add, mv_coeff_add, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial] at h
      have h01 : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
        intro heq; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq; simp at this
      have h21 : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
        intro heq; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq; simp at this
      unfold mvDotR at h
      simp only [h01, h21, ↓reduceIte, zero_add, add_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, neg_zero] at h
      exact hkill (c 1) 2 (by omega) h
    have h2 : c 2 = 0 := by
      have h := hc (Finsupp.single 0 1 + Finsupp.single 1 1) hd_XY hpr_XY
      rw [hlin_red, mv_coeff_add, mv_coeff_add, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial] at h
      have h02 : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := by
        intro heq; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq; simp at this
      have h12 : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := by
        intro heq; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq; simp at this
      unfold mvDotR at h
      simp only [h02, h12, ↓reduceIte, zero_add, Pi.zero_apply, mul_zero, Finset.sum_const_zero, neg_zero] at h
      exact hkill (c 2) 3 (by omega) h
    ext i; fin_cases i <;> assumption
  have haff : ∀ c ∈ mvCollapsedSubspace v 2 (fun i => mvShiftPoly (F i) 0) 0,
      ASEq 2 (∑ i : Fin 3, zcast 2 (c i) * MvPolynomial.eval 0 (F i))
             (∑ i : Fin 3, zcast 2 (c i) * (![α, β, γ] : Fin 3 → L) i) := by
    intro c hc; rw [hsub_bot c hc]; simp [asEq_refl]
  obtain ⟨pt, hpt, hsol⟩ := (exact_multivar_W1_polydisk_image v 2 hHensel hNontriv F 0 0 ![α, β, γ]).mpr haff
  refine ⟨pt 0, pt 1, by simpa using hpt 0, by simpa using hpt 1,
    by simpa [F, X] using hsol 0, by simpa [F, Y] using hsol 1, by simpa [F, X, Y] using hsol 2⟩

end Target2CImperfectContrast

end MVLean.Research.LaurentDecidability.PosHeisLII
