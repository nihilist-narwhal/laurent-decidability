import MVLean.Research.LaurentDecidability.FerociousAKE
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Positive Local Uniformization Barrier: Uniform $\mathcal{O}_v$-Definability, $\Sigma_2$ Saturation Equivalence, $d = 1$ Transfer, and Christol/Krasner Barriers

This module formalizes the unconditional algebraic, valuation-theoretic, and model-theoretic core
of Wave 6 Pod 4 (`Pos-LU-Barrier` — Frontier C Positive: $\mathbb{F}_p(t)^h \equiv \mathbb{F}_p((t))$),
building directly on `FerociousAKE.lean`, `PerfectoidCoarsening.lean`, and `HigherRV.lean`:

1. **Section 1 — Uniform 1-Line $\exists$- and $\forall$-Definability of $\mathcal{O}_v$ (All Primes $p \ge 2$):**
   Setting $\ell(p) = 2$ for $p > 2$ and $\ell(2) = 3$ (and generally any $\ell \ge 2$ with
   $p \nmid \ell$), over ANY characteristic-$p$ Henselian valued field $(K, v)$ with uniformizer
   $t$ ($0 < v(t) < 1$ maximal strictly below $1$ — covering $\mathbb{F}_p(t)^h$, $\mathbb{F}_p((t))$,
   and all their elementary extensions $H^*, N$):
   - `mem_valRing_iff_exists_pow`: $x \in \mathcal{O}_v \iff \exists y \in K,\; y^\ell = 1 + t x^\ell$;
   - `mem_valRing_iff_forall_pow`: $x \in \mathcal{O}_v \iff \forall z \in K,\; z^\ell \neq (t x)^\ell + t$;
   - `not_mem_valRing_iff_exists_pow`: $x \notin \mathcal{O}_v \iff \exists z \in K,\; z^\ell = (t x)^\ell + t$;
   - `mem_maxIdeal_iff_exists_pow` & `mem_maxIdeal_iff_forall_pow`:
     $x \in \mathfrak{m}_v \iff \exists y,\; t^{\ell - 1} y^\ell = t^{\ell - 1} + x^\ell \iff \forall z,\; z^\ell \neq x^\ell + t$;
   - `val_le_val_iff_exists_pow`, `val_le_val_iff_forall_pow`, `val_lt_val_iff_exists_pow`:
     uniform pure-ring $\exists$- and $\forall$-definitions of $v(a) \le v(b)$ and $v(b) < v(a)$
     with zero case splits on $a = 0$ or $b = 0$.

2. **Section 2 — Algebraicity, Transcendence-Degree Preservation, and $\mathcal{L}_{\mathrm{val}}(t)$ Elimination:**
   - `isAlgebraic_adjoin_pow_roots`, `trdeg_adjoin_valWitnesses_eq`, `trdeg_adjoin_valWitnesses_le`:
     Adjoining finitely many $\ell$-th root witnesses $w_i$ of elements of $K_0(\bar x)$ is
     algebraic over $K_0(\bar x)$ and preserves transcendence degree:
     $\operatorname{trdeg}_{K_0} K_0(\bar x, \bar w) = \operatorname{trdeg}_{K_0} K_0(\bar x) \le d$.
   - Syntactic quantifier-free $\mathcal{L}_{\mathrm{val}}(t)$-formulas `ValQFFormula` and
     `ValQFFormula.elim_to_ringSystem`: every quantifier-free $\mathcal{L}_{\mathrm{val}}(t)$-formula
     witnessed by $\bar x \in (H^*)^d$ over parameters $\bar y \in K_0^m$ reduces to a finite
     pure-ring polynomial system (equations + inequations) over $K_0$ witnessed by $(\bar x, \bar w)$
     with $\operatorname{trdeg}_{K_0} K_0(\bar x, \bar w) \le d$, whose $K_0$-solutions lift back
     to $K_0$-solutions of the original $\mathcal{L}_{\mathrm{val}}(t)$-formula.

3. **Section 3 — Exact Fixed-$d$ $\Sigma_2$ Saturation Equivalence & One-Sided $\Sigma_3/\Pi_3$ Barrier:**
   - `exists_forall_upward_of_ec`, `exists_forall_downward_of_sigma_ec`,
     `param_exists_forall_and_sigma3_barrier`, and `exists_forall_equiv_iff_sigma_ec`:
     exact `↔` characterization $H \equiv_{\exists\forall_d}^{\mathcal{L}_{\mathrm{val}}(t)} K \iff
     \exists \sigma : K \hookrightarrow H^*,\; \sigma(K) \prec_{\exists_d}^{\mathcal{L}_{\mathrm{val}}(t)} H^*$
     at every fixed $d$, plus parameterized $H \prec_{\exists\forall_d} K$ and One-Sided $\Sigma_3/\Pi_3$
     Barriers whenever $\sigma$ fixes $H$ pointwise.

4. **Section 4 — Separability via Cartier Operators & Collapse of Finite Christol Rank (Probe 4B(a)):**
   - `separable_and_no_purely_insep_of_cartier`, `stdCoarsen_cartier_exists_max`, and
     `finite_cartier_rank_collapses_to_coeffField`: over a $\lambda$-closed coefficient field $K_0$,
     every $x \in M \setminus K_0$ generates an infinite strictly $K_0$-linearly independent
     Cartier branch, so finite $K_0$-linear Christol rank collapses completely to $K_0$.

5. **Section 5 — Complete Unconditional $d = 1$ Local Uniformization & $\exists\forall_{d=1}$ Transfer (All Primes $p \ge 2$):**
   - `dimOne_val_discrete_or_trivial` (Abhyankar discreteness in dimension $1$),
     `dimOneToLaurent` ($K_0$-embedding $F \hookrightarrow K_0((\pi))$),
     `laurentSeries_pow_char_coeff` and `laurentSeries_isSeparable_elem` (unconditional char-$p$
     separability over $K_0(\pi)$ for arbitrary imperfect $K_0$),
     `bivar_newton_hensel_specialize` & `henselian_specialize_laurent_separable` (Pop's largeness
     via `HigherRV.newton_hensel_lift_with_val`),
     `dimOne_localUniformization_transfer`, `stdCoarsen_trivial_of_zpowers`, `dimOne_sigma_ec_Lval`,
     and `exists_forall_dimOne_transfer_Lval`.

6. **Section 6 — Compactness–Krasner $\exists\forall\exists$ Barrier (Probe 4B(c)):**
   - `compact_krasner_tube_witness` and `compact_krasner_exists_forall_exists_transfer`:
     using `generalized_tube_lemma` and $H \prec_\exists K$, no $\exists\forall\exists$ sentence
     with compact $\forall$-domain and Krasner-open existential locus can separate
     $\mathbb{F}_p(t)^h$ from $\mathbb{F}_p((t))$.
-/

namespace MVLean.Research.LaurentDecidability.PosLUBarrier

open MVLean.Algebra.ValuedFields
open MVLean.Research.MixedCharEI
open MVLean.Research.LaurentDecidability.PerfectoidCoarsening
open MVLean.Research.LaurentDecidability.FerociousAKE
open Polynomial

universe u v w

/-! ## Section 1: Uniform 1-Line $\exists$- and $\forall$-Definition of $\mathcal{O}_v$ (All Primes $p \ge 2$) -/

section UniformValRingDefinability

/-- The uniform prime-coprime exponent $\ell(p)$ used in the 1-line $\exists$- and $\forall$-definitions
of $\mathcal{O}_v$ in $\mathcal{L}_{\mathrm{ring}}(t)$: $\ell = 2$ for $p > 2$ and $\ell = 3$ for $p = 2$. -/
def valDefExp (p : ℕ) : ℕ :=
  if p = 2 then 3 else 2

theorem valDefExp_ge_two (p : ℕ) : 2 ≤ valDefExp p := by
  unfold valDefExp
  split_ifs <;> omega

theorem valDefExp_ne_zero (p : ℕ) : valDefExp p ≠ 0 := by
  have := valDefExp_ge_two p
  omega

theorem valDefExp_not_dvd (p : ℕ) [hp : Fact p.Prime] : ¬ p ∣ valDefExp p := by
  unfold valDefExp
  split_ifs with h2
  · subst h2; decide
  · have h3 : 3 ≤ p := by
      have := hp.out.two_le
      omega
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

variable {K : Type u} [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]

private lemma pow_lt_self_of_lt_one_of_two_le {γ : Γ₀} (hγ0 : γ ≠ 0) (hγ1 : γ < 1)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : γ ^ ℓ < γ := by
  have hpos : 0 < γ := zero_lt_iff.mpr hγ0
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hℓ
  rw [hk, pow_add, pow_two, mul_assoc]
  have hk_le : γ * γ ^ k < 1 := by
    calc γ * γ ^ k ≤ γ * 1 := mul_le_mul_of_nonneg_left (pow_le_one' hγ1.le k) zero_le
      _ = γ := mul_one _
      _ < 1 := hγ1
  calc γ * (γ * γ ^ k) < γ * 1 := mul_lt_mul_of_pos_left hk_le hpos
    _ = γ := mul_one _

/-- **Uniformizer Non-Power Lemma:**
If $0 < v(t) < 1$ is maximal strictly below $1$, then $v(t)$ is NEVER an $\ell$-th power in
$\Gamma_v$ for ANY $\ell \ge 2$ (no $\mathbb{Z}$-group divisibility needed!). -/
theorem val_uniformizer_not_pow (v : Valuation K Γ₀) {t : K}
    (ht_ne : v t ≠ 0) (ht_lt : v t < 1)
    (ht_max : ∀ x : K, v x < 1 → v x ≤ v t)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (z : K) :
    v z ^ ℓ ≠ v t := by
  intro heq
  rcases lt_or_ge (v z) 1 with hlt | hge
  · have hle : v z ≤ v t := ht_max z hlt
    have hpow_le : v z ^ ℓ ≤ v t ^ ℓ := pow_le_pow_left' hle ℓ
    have hpow_lt : v t ^ ℓ < v t := pow_lt_self_of_lt_one_of_two_le ht_ne ht_lt hℓ
    exact ne_of_lt (lt_of_le_of_lt hpow_le hpow_lt) heq
  · have h1 : (1 : Γ₀) ≤ v z ^ ℓ := one_le_pow₀ hge
    rw [heq] at h1
    exact not_lt_of_ge h1 ht_lt

/-- **Henselian Principal-Unit $\ell$-th Root Extraction in Characteristic $p$:**
In any char-$p$ Henselian valued field $(K, v)$, if $p \nmid \ell$ ($\ell \ge 1$) and $v(a) < 1$,
then $1 + a$ admits a unique $\ell$-th root $y \in 1 + \mathfrak{m}_v$. -/
theorem exists_unique_pow_eq_one_add_of_charP (v : Valuation K Γ₀) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    {ℓ : ℕ} (hℓ_ne : ℓ ≠ 0) (hndvd : ¬ p ∣ ℓ)
    {a : K} (ha : v a < 1) :
    ∃! y : ValRing v, (y : K) ^ ℓ = 1 + a ∧ v ((y : K) - 1) < 1 := by
  let uO : ValRing v := ⟨1 + a, (v.map_add 1 a).trans (max_le (by simp) ha.le)⟩
  let f : Polynomial (ValRing v) := Polynomial.X ^ ℓ - Polynomial.C uO
  have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C uO hℓ_ne
  have hf_eval : v ((f.eval 1 : ValRing v) : K) < 1 := by
    have hev : ((f.eval 1 : ValRing v) : K) = -a := by
      have h1 : f.eval 1 = 1 - uO := by simp [f]
      rw [h1]
      change (1 : K) - (1 + a) = -a
      ring
    rw [hev, Valuation.map_neg]
    exact ha
  have hf_deriv : v ((f.derivative.eval 1 : ValRing v) : K) = 1 := by
    have hd : f.derivative = Polynomial.C (ℓ : ValRing v) * Polynomial.X ^ (ℓ - 1) := by
      simp [f, Polynomial.derivative_X_pow]
    have hde : ((f.derivative.eval 1 : ValRing v) : K) = (ℓ : K) := by
      have h1 : f.derivative.eval 1 = (ℓ : ValRing v) := by rw [hd]; simp
      rw [h1]; simp
    rw [hde]
    exact val_natCast_eq_one_of_charP v p hndvd
  obtain ⟨y, ⟨hy_root, hy_lt⟩, hy_uniq⟩ :=
    hensel_lift_simple_root v f hf_monic 1 hf_eval hf_deriv
  have hy_pow : (y : K) ^ ℓ = 1 + a := by
    have h0 : ((f.eval y : ValRing v) : K) = 0 := by
      have hr : f.eval y = 0 := hy_root
      rw [hr]; rfl
    have hcalc : ((f.eval y : ValRing v) : K) = (y : K) ^ ℓ - (1 + a) := by
      simp [f, uO]
    rw [hcalc] at h0
    exact sub_eq_zero.mp h0
  refine ⟨y, ⟨hy_pow, hy_lt⟩, ?_⟩
  rintro w ⟨hw_pow, hw_lt⟩
  apply hy_uniq w
  refine ⟨?_, hw_lt⟩
  change f.eval w = 0
  apply Subtype.ext
  have hcalc : ((f.eval w : ValRing v) : K) = (w : K) ^ ℓ - (1 + a) := by simp [f, uO]
  rw [hcalc, hw_pow, sub_self]
  rfl

/-- **Uniform 1-Line Existential ($\exists$) Definition of $\mathcal{O}_v$ (All Primes $p \ge 2$):**
Over ANY char-$p$ Henselian valued field $(K, v)$ with uniformizer $t$ ($0 < v(t) < 1$ maximal
below $1$) and any $\ell \ge 2$ with $p \nmid \ell$:
$$x \in \mathcal{O}_v \iff \exists y \in K,\; y^\ell = 1 + t \cdot x^\ell.$$ -/
theorem mem_valRing_iff_exists_pow (v : Valuation K Γ₀) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    {t : K} (ht_ne : v t ≠ 0) (ht_lt : v t < 1)
    (ht_max : ∀ x : K, v x < 1 → v x ≤ v t)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hndvd : ¬ p ∣ ℓ) (x : K) :
    x ∈ ValRing v ↔ ∃ y : K, y ^ ℓ = 1 + t * x ^ ℓ := by
  have hℓ_ne : ℓ ≠ 0 := by omega
  constructor
  · intro hx
    have htx : v (t * x ^ ℓ) < 1 := by
      rw [Valuation.map_mul, Valuation.map_pow]
      calc v t * v x ^ ℓ ≤ v t * 1 := mul_le_mul_of_nonneg_left (pow_le_one' hx ℓ) zero_le
        _ = v t := mul_one _
        _ < 1 := ht_lt
    obtain ⟨y, ⟨hy_pow, _⟩, _⟩ :=
      exists_unique_pow_eq_one_add_of_charP v p hℓ_ne hndvd htx
    exact ⟨y.1, hy_pow⟩
  · rintro ⟨y, hy⟩
    change v x ≤ 1
    by_contra hgt
    push Not at hgt
    have hx0 : x ≠ 0 := fun h0 => by
      rw [h0, Valuation.map_zero] at hgt
      exact not_lt_of_ge (zero_le : (0 : Γ₀) ≤ 1) hgt
    have hxinv_lt : v x⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ hgt
    have hxinv_le : v x⁻¹ ≤ v t := ht_max x⁻¹ hxinv_lt
    have hvx_ge : (v t)⁻¹ ≤ v x := by
      rw [map_inv₀] at hxinv_le
      have hpos : 0 < v x := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hx0)
      have h1 := mul_le_mul_left hxinv_le (v x)
      rw [inv_mul_cancel₀ hpos.ne'] at h1
      have h2 := mul_le_mul_right h1 (v t)⁻¹
      rwa [mul_one, ← mul_assoc, inv_mul_cancel₀ ht_ne, one_mul] at h2
    have h1_lt_tx : 1 < v (t * x ^ ℓ) := by
      rw [Valuation.map_mul, Valuation.map_pow]
      have hpow_ge : ((v t)⁻¹) ^ ℓ ≤ v x ^ ℓ := pow_le_pow_left' hvx_ge ℓ
      have hmul_ge : v t * ((v t)⁻¹) ^ ℓ ≤ v t * v x ^ ℓ :=
        mul_le_mul_of_nonneg_left hpow_ge zero_le
      have hpow_lt : v t ^ ℓ < v t := pow_lt_self_of_lt_one_of_two_le ht_ne ht_lt hℓ
      have h1_lt : 1 < v t * ((v t)⁻¹) ^ ℓ := by
        rw [inv_pow]
        have hpos_p : 0 < (v t ^ ℓ)⁻¹ := inv_pos.mpr (pow_pos (zero_lt_iff.mpr ht_ne) ℓ)
        have h := mul_lt_mul_of_pos_right hpow_lt hpos_p
        rwa [mul_inv_cancel₀ (pow_ne_zero ℓ ht_ne)] at h
      exact h1_lt.trans_le hmul_ge
    have hval_rhs : v (1 + t * x ^ ℓ) = v (t * x ^ ℓ) := by
      have hlt : v (1 : K) < v (t * x ^ ℓ) := by simpa using h1_lt_tx
      rw [v.map_add_of_distinct_val hlt.ne, max_eq_right hlt.le]
    have hval_eq : v y ^ ℓ = v t * v x ^ ℓ := by
      have := congrArg v hy
      rw [Valuation.map_pow, hval_rhs, Valuation.map_mul, Valuation.map_pow] at this
      exact this
    have hdiv : v (y / x) ^ ℓ = v t := by
      rw [map_div₀, div_pow, hval_eq, mul_div_cancel_right₀ _
        (pow_ne_zero ℓ ((Valuation.ne_zero_iff v).mpr hx0))]
    exact val_uniformizer_not_pow v ht_ne ht_lt ht_max hℓ (y / x) hdiv

/-- **Uniform 1-Line Existential Definition of $K \setminus \mathcal{O}_v$ (All Primes $p \ge 2$):**
With NO case split at $x = 0$ and NO division:
$$x \notin \mathcal{O}_v \iff \exists z \in K,\; z^\ell = (t \cdot x)^\ell + t.$$ -/
theorem not_mem_valRing_iff_exists_pow (v : Valuation K Γ₀) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    {t : K} (ht_ne : v t ≠ 0) (ht_lt : v t < 1)
    (ht_max : ∀ x : K, v x < 1 → v x ≤ v t)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hndvd : ¬ p ∣ ℓ) (x : K) :
    x ∉ ValRing v ↔ ∃ z : K, z ^ ℓ = (t * x) ^ ℓ + t := by
  have ht0 : t ≠ 0 := fun h0 => ht_ne (by simp [h0])
  constructor
  · intro hnot
    have hgt : 1 < v x := lt_of_not_ge hnot
    have hx0 : x ≠ 0 := fun h0 => by
      rw [h0, Valuation.map_zero] at hgt
      exact not_lt_of_ge (zero_le : (0 : Γ₀) ≤ 1) hgt
    have hxinv_le : v x⁻¹ ≤ v t := ht_max x⁻¹ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt)
    have htxinv_mem : (t * x)⁻¹ ∈ ValRing v := by
      change v (t * x)⁻¹ ≤ 1
      rw [mul_inv_rev, Valuation.map_mul, map_inv₀, map_inv₀]
      have hinv : (v x)⁻¹ ≤ v t := by rwa [map_inv₀] at hxinv_le
      have h1 := mul_le_mul_left hinv (v t)⁻¹
      rwa [mul_inv_cancel₀ ht_ne] at h1
    obtain ⟨y, hy⟩ :=
      (mem_valRing_iff_exists_pow v p ht_ne ht_lt ht_max hℓ hndvd (t * x)⁻¹).mp htxinv_mem
    refine ⟨t * x * y, ?_⟩
    rw [mul_pow, hy, mul_add, mul_one, ← mul_assoc, mul_comm ((t * x) ^ ℓ) t, mul_assoc,
      ← mul_pow, mul_inv_cancel₀ (mul_ne_zero ht0 hx0), one_pow, mul_one]
  · rintro ⟨z, hz⟩ hx
    have htx_lt : v ((t * x) ^ ℓ) < v t := by
      rw [Valuation.map_pow, Valuation.map_mul]
      calc (v t * v x) ^ ℓ ≤ (v t * 1) ^ ℓ :=
            pow_le_pow_left' (mul_le_mul_of_nonneg_left hx zero_le) ℓ
        _ = v t ^ ℓ := by rw [mul_one]
        _ < v t := pow_lt_self_of_lt_one_of_two_le ht_ne ht_lt hℓ
    have hval_rhs : v ((t * x) ^ ℓ + t) = v t := by
      rw [v.map_add_of_distinct_val htx_lt.ne, max_eq_right htx_lt.le]
    have hval_z : v z ^ ℓ = v t := by
      have := congrArg v hz
      rwa [Valuation.map_pow, hval_rhs] at this
    exact val_uniformizer_not_pow v ht_ne ht_lt ht_max hℓ z hval_z

/-- **Uniform 1-Line Universal ($\forall$) Definition of $\mathcal{O}_v$ (All Primes $p \ge 2$):**
$$x \in \mathcal{O}_v \iff \forall z \in K,\; z^\ell \neq (t \cdot x)^\ell + t.$$ -/
theorem mem_valRing_iff_forall_pow (v : Valuation K Γ₀) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    {t : K} (ht_ne : v t ≠ 0) (ht_lt : v t < 1)
    (ht_max : ∀ x : K, v x < 1 → v x ≤ v t)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hndvd : ¬ p ∣ ℓ) (x : K) :
    x ∈ ValRing v ↔ ∀ z : K, z ^ ℓ ≠ (t * x) ^ ℓ + t := by
  have h := not_mem_valRing_iff_exists_pow v p ht_ne ht_lt ht_max hℓ hndvd x
  tauto

/-- **Uniform Existential Definition of the Maximal Ideal $\mathfrak{m}_v$:**
$$v(x) < 1 \iff \exists y \in K,\; t^{\ell - 1} \cdot y^\ell = t^{\ell - 1} + x^\ell.$$ -/
theorem mem_maxIdeal_iff_exists_pow (v : Valuation K Γ₀) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    {t : K} (ht_ne : v t ≠ 0) (ht_lt : v t < 1)
    (ht_max : ∀ x : K, v x < 1 → v x ≤ v t)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hndvd : ¬ p ∣ ℓ) (x : K) :
    v x < 1 ↔ ∃ y : K, t ^ (ℓ - 1) * y ^ ℓ = t ^ (ℓ - 1) + x ^ ℓ := by
  have ht0 : t ≠ 0 := fun h0 => ht_ne (by simp [h0])
  have hℓ1 : ℓ - 1 + 1 = ℓ := by omega
  have hmem_iff : v x < 1 ↔ x / t ∈ ValRing v := by
    constructor
    · intro hlt
      change v (x / t) ≤ 1
      rw [map_div₀]
      exact (div_le_one₀ (zero_lt_iff.mpr ht_ne)).mpr (ht_max x hlt)
    · intro hle
      change v (x / t) ≤ 1 at hle
      rw [map_div₀] at hle
      have hxt : v x ≤ v t := (div_le_one₀ (zero_lt_iff.mpr ht_ne)).mp hle
      exact hxt.trans_lt ht_lt
  rw [hmem_iff, mem_valRing_iff_exists_pow v p ht_ne ht_lt ht_max hℓ hndvd (x / t)]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    have hmul : t ^ (ℓ - 1) * y ^ ℓ = t ^ (ℓ - 1) * (1 + t * (x / t) ^ ℓ) := by rw [hy]
    rw [hmul, mul_add, mul_one, ← mul_assoc, ← pow_succ, hℓ1, div_pow,
      mul_div_cancel₀ _ (pow_ne_zero ℓ ht0)]
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    have ht_pow_ne : t ^ (ℓ - 1) ≠ 0 := pow_ne_zero (ℓ - 1) ht0
    apply mul_left_cancel₀ ht_pow_ne
    rw [hy, mul_add, mul_one, ← mul_assoc, ← pow_succ, hℓ1, div_pow,
      mul_div_cancel₀ _ (pow_ne_zero ℓ ht0)]

/-- **Uniform Universal Definition of the Maximal Ideal $\mathfrak{m}_v$:**
$$v(x) < 1 \iff \forall z \in K,\; z^\ell \neq x^\ell + t.$$ -/
theorem mem_maxIdeal_iff_forall_pow (v : Valuation K Γ₀) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    {t : K} (ht_ne : v t ≠ 0) (ht_lt : v t < 1)
    (ht_max : ∀ x : K, v x < 1 → v x ≤ v t)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hndvd : ¬ p ∣ ℓ) (x : K) :
    v x < 1 ↔ ∀ z : K, z ^ ℓ ≠ x ^ ℓ + t := by
  have ht0 : t ≠ 0 := fun h0 => ht_ne (by simp [h0])
  have hmem_iff : v x < 1 ↔ x / t ∈ ValRing v := by
    constructor
    · intro hlt
      change v (x / t) ≤ 1
      rw [map_div₀]
      exact (div_le_one₀ (zero_lt_iff.mpr ht_ne)).mpr (ht_max x hlt)
    · intro hle
      change v (x / t) ≤ 1 at hle
      rw [map_div₀] at hle
      exact ((div_le_one₀ (zero_lt_iff.mpr ht_ne)).mp hle).trans_lt ht_lt
  rw [hmem_iff, mem_valRing_iff_forall_pow v p ht_ne ht_lt ht_max hℓ hndvd (x / t)]
  have hcancel : t * (x / t) = x := mul_div_cancel₀ x ht0
  rw [hcancel]

/-- **Uniform Existential Definition of Valuation Divisibility $v(a) \le v(b)$ (Zero Case Splits!):**
$$v(a) \le v(b) \iff \exists y \in K,\; (b \cdot y)^\ell = b^\ell + t \cdot a^\ell.$$ -/
theorem val_le_val_iff_exists_pow (v : Valuation K Γ₀) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    {t : K} (ht_ne : v t ≠ 0) (ht_lt : v t < 1)
    (ht_max : ∀ x : K, v x < 1 → v x ≤ v t)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hndvd : ¬ p ∣ ℓ) (a b : K) :
    v a ≤ v b ↔ ∃ y : K, (b * y) ^ ℓ = b ^ ℓ + t * a ^ ℓ := by
  have ht0 : t ≠ 0 := fun h0 => ht_ne (by simp [h0])
  have hℓ_ne : ℓ ≠ 0 := by omega
  by_cases hb : b = 0
  · subst hb
    simp only [Valuation.map_zero, le_zero_iff, Valuation.zero_iff, zero_mul, zero_pow hℓ_ne,
      zero_add]
    constructor
    · intro ha0; subst ha0; exact ⟨0, by simp [zero_pow hℓ_ne]⟩
    · rintro ⟨_, h⟩
      rcases mul_eq_zero.mp h.symm with ht0' | ha0
      · exact absurd ht0' ht0
      · exact eq_zero_of_pow_eq_zero ha0
  · have hvb_pos : 0 < v b := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hb)
    have hdiv_iff : v a ≤ v b ↔ a / b ∈ ValRing v := by
      change v a ≤ v b ↔ v (a / b) ≤ 1
      rw [map_div₀, div_le_one₀ hvb_pos]
    rw [hdiv_iff, mem_valRing_iff_exists_pow v p ht_ne ht_lt ht_max hℓ hndvd (a / b)]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      rw [mul_pow, hy, mul_add, mul_one, ← mul_assoc, mul_comm (b ^ ℓ) t, mul_assoc, div_pow,
        mul_div_cancel₀ _ (pow_ne_zero ℓ hb)]
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      apply mul_left_cancel₀ (pow_ne_zero ℓ hb)
      rw [← mul_pow, hy, mul_add, mul_one, ← mul_assoc, mul_comm (b ^ ℓ) t, mul_assoc, div_pow,
        mul_div_cancel₀ _ (pow_ne_zero ℓ hb)]

/-- **Uniform Existential Definition of Strict Valuation Inequality $v(b) < v(a)$:**
$$v(b) < v(a) \iff a \neq 0 \land \exists z \in K,\; z^\ell = (t \cdot a)^\ell + t \cdot b^\ell.$$ -/
theorem val_lt_val_iff_exists_pow (v : Valuation K Γ₀) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    {t : K} (ht_ne : v t ≠ 0) (ht_lt : v t < 1)
    (ht_max : ∀ x : K, v x < 1 → v x ≤ v t)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hndvd : ¬ p ∣ ℓ) (a b : K) :
    v b < v a ↔ a ≠ 0 ∧ ∃ z : K, z ^ ℓ = (t * a) ^ ℓ + t * b ^ ℓ := by
  have hℓ_ne : ℓ ≠ 0 := by omega
  by_cases hb : b = 0
  · subst hb
    simp only [Valuation.map_zero, zero_pow hℓ_ne, mul_zero, add_zero]
    constructor
    · intro hpos
      have ha0 : a ≠ 0 := (Valuation.ne_zero_iff v).mp hpos.ne'
      exact ⟨ha0, ⟨t * a, rfl⟩⟩
    · rintro ⟨ha0, _⟩
      exact zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr ha0)
  · have hvb_pos : 0 < v b := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hb)
    have hlt_iff : v b < v a ↔ a / b ∉ ValRing v := by
      change v b < v a ↔ ¬ v (a / b) ≤ 1
      rw [not_le, map_div₀, one_lt_div₀ hvb_pos]
    rw [hlt_iff, not_mem_valRing_iff_exists_pow v p ht_ne ht_lt ht_max hℓ hndvd (a / b)]
    constructor
    · rintro ⟨z, hz⟩
      have ha0 : a ≠ 0 := by
        intro h0; subst h0
        have : (0 : K) / b ∈ ValRing v := by simp
        exact (not_mem_valRing_iff_exists_pow v p ht_ne ht_lt ht_max hℓ hndvd (0 / b)).mpr
          ⟨z, hz⟩ this
      refine ⟨ha0, b * z, ?_⟩
      rw [mul_pow, hz, mul_add, ← mul_pow, mul_comm b (t * (a / b)), mul_assoc,
        div_mul_cancel₀ a hb, mul_comm (b ^ ℓ) t]
    · rintro ⟨_, z, hz⟩
      refine ⟨z / b, ?_⟩
      rw [div_pow, hz, add_div, mul_comm t (b ^ ℓ), mul_div_cancel_left₀ _ (pow_ne_zero ℓ hb),
        ← div_pow, mul_div_assoc]

/-- **Uniform Universal ($\forall$) Definition of Valuation Divisibility $v(a) \le v(b)$:**
$$v(a) \le v(b) \iff (a \neq 0 \to \forall z \in K,\; z^\ell \neq (t \cdot a)^\ell + t \cdot b^\ell).$$ -/
theorem val_le_val_iff_forall_pow (v : Valuation K Γ₀) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    {t : K} (ht_ne : v t ≠ 0) (ht_lt : v t < 1)
    (ht_max : ∀ x : K, v x < 1 → v x ≤ v t)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hndvd : ¬ p ∣ ℓ) (a b : K) :
    v a ≤ v b ↔ (a ≠ 0 → ∀ z : K, z ^ ℓ ≠ (t * a) ^ ℓ + t * b ^ ℓ) := by
  have h := val_lt_val_iff_exists_pow v p ht_ne ht_lt ht_max hℓ hndvd a b
  rw [← not_lt]
  tauto

/-- **All-Prime Packaged Uniform $\exists$- and $\forall$-Definability of $\mathcal{O}_v$ (`valDefExp p`):**
Applies simultaneously to EVERY prime $p \ge 2$ ($\ell = 2$ for $p > 2$, $\ell = 3$ for $p = 2$). -/
theorem mem_valRing_iff_exists_and_forall_all_primes (v : Valuation K Γ₀)
    [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    {t : K} (ht_ne : v t ≠ 0) (ht_lt : v t < 1)
    (ht_max : ∀ x : K, v x < 1 → v x ≤ v t) (x : K) :
    (x ∈ ValRing v ↔ ∃ y : K, y ^ valDefExp p = 1 + t * x ^ valDefExp p) ∧
    (x ∈ ValRing v ↔ ∀ z : K, z ^ valDefExp p ≠ (t * x) ^ valDefExp p + t) :=
  ⟨mem_valRing_iff_exists_pow v p ht_ne ht_lt ht_max (valDefExp_ge_two p) (valDefExp_not_dvd p) x,
   mem_valRing_iff_forall_pow v p ht_ne ht_lt ht_max (valDefExp_ge_two p) (valDefExp_not_dvd p) x⟩

end UniformValRingDefinability

/-! ## Section 2: Algebraicity, Transcendence-Degree Preservation & $\mathcal{L}_{\mathrm{val}}(t)$ Elimination -/

section TrdegPreservation

variable {K₀ : Type u} [Field K₀] {M : Type u} [Field M] [Algebra K₀ M]

/-- An element `w : M` satisfying `w ^ ℓ = c` for `ℓ ≥ 1` and `c ∈ E` is integral over `E`. -/
theorem isIntegral_of_pow_mem (E : IntermediateField K₀ M) {w : M} {ℓ : ℕ}
    (hℓ : ℓ ≠ 0) (hw : w ^ ℓ ∈ E) :
    IsIntegral E w := by
  let c : E := ⟨w ^ ℓ, hw⟩
  refine ⟨Polynomial.X ^ ℓ - Polynomial.C c, Polynomial.monic_X_pow_sub_C c hℓ, ?_⟩
  simp [c]

/-- An element `w : M` satisfying `w ^ ℓ = c` for `ℓ ≥ 1` and `c ∈ E` is algebraic over `E`. -/
theorem isAlgebraic_of_pow_mem (E : IntermediateField K₀ M) {w : M} {ℓ : ℕ}
    (hℓ : ℓ ≠ 0) (hw : w ^ ℓ ∈ E) :
    IsAlgebraic E w :=
  (isIntegral_of_pow_mem E hℓ hw).isAlgebraic

/-- Adjoining any family `w : Fin r → M` of `ℓ_i`-th roots of elements of `E` yields an algebraic
extension of `E`. -/
theorem isAlgebraic_adjoin_pow_roots (E : IntermediateField K₀ M) {r : ℕ} (w : Fin r → M)
    (hpow : ∀ i : Fin r, ∃ ℓ : ℕ, ℓ ≠ 0 ∧ w i ^ ℓ ∈ E) :
    Algebra.IsAlgebraic E (IntermediateField.adjoin E (Set.range w)) := by
  have hgen : ∀ x ∈ Set.range w, IsIntegral E x := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨ℓ, hℓ, hmem⟩ := hpow i
    exact isIntegral_of_pow_mem E hℓ hmem
  exact IntermediateField.isAlgebraic_adjoin hgen

/-- **Exact Transcendence-Degree Preservation under $\mathcal{O}_v$-Witness Adjunction:**
If $E = K_0(\bar x)$ and every witness $w_i$ satisfies $w_i^{\ell_i} \in E$ ($\ell_i \ge 1$),
then $K_0(\bar x, \bar w)$ is algebraic over $K_0(\bar x)$ and
$$\operatorname{trdeg}_{K_0} K_0(\bar x, \bar w) = \operatorname{trdeg}_{K_0} K_0(\bar x).$$ -/
theorem trdeg_adjoin_valWitnesses_eq {d r : ℕ} (x : Fin d → M) (w : Fin r → M)
    (hpow : ∀ i : Fin r, ∃ ℓ : ℕ, ℓ ≠ 0 ∧
      w i ^ ℓ ∈ IntermediateField.adjoin K₀ (Set.range x)) :
    Algebra.trdeg K₀ (IntermediateField.adjoin K₀ (Set.range x ∪ Set.range w)) =
      Algebra.trdeg K₀ (IntermediateField.adjoin K₀ (Set.range x)) := by
  let E : IntermediateField K₀ M := IntermediateField.adjoin K₀ (Set.range x)
  let F : IntermediateField K₀ M := IntermediateField.adjoin K₀ (Set.range x ∪ Set.range w)
  let A : IntermediateField E M := IntermediateField.adjoin E (Set.range w)
  have hAF : A.restrictScalars K₀ = F := by
    apply le_antisymm
    · intro y hy
      have hEF : E ≤ F := IntermediateField.adjoin.mono K₀ _ _ Set.subset_union_left
      let FE : IntermediateField E M :=
        { carrier := F
          mul_mem' := F.mul_mem
          add_mem' := F.add_mem
          inv_mem' := fun _ hx => F.inv_mem hx
          algebraMap_mem' := fun e => hEF e.2 }
      have hA_le : A ≤ FE := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact IntermediateField.subset_adjoin K₀ _ (Or.inr ⟨i, rfl⟩)
      exact hA_le hy
    · rw [IntermediateField.adjoin_le_iff]
      rintro y (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · change x i ∈ A
        exact A.algebraMap_mem ⟨x i, IntermediateField.subset_adjoin K₀ _ ⟨i, rfl⟩⟩
      · exact IntermediateField.subset_adjoin E _ ⟨i, rfl⟩
  have hAlg : Algebra.IsAlgebraic E A := isAlgebraic_adjoin_pow_roots E w hpow
  have hadd := trdeg_add_eq K₀ E (A := A)
  rw [trdeg_eq_zero_iff.mpr hAlg, add_zero] at hadd
  have hequiv : A ≃ₐ[K₀] F :=
    { toFun := fun a => ⟨a.1, by rw [← hAF]; exact a.2⟩
      invFun := fun b => ⟨b.1, by
        have hb : b.1 ∈ A.restrictScalars K₀ := hAF.symm ▸ b.2
        exact hb⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  rw [← hequiv.trdeg_eq, ← hadd]

/-- **Transcendence-Degree Bound $\operatorname{trdeg}_{K_0} K_0(\bar x) \le d$:** -/
theorem trdeg_adjoin_fin_le {d : ℕ} (x : Fin d → M) :
    Algebra.trdeg K₀ (IntermediateField.adjoin K₀ (Set.range x)) ≤ (d : Cardinal.{u}) := by
  let E := IntermediateField.adjoin K₀ (Set.range x)
  let xE : Fin d → E := fun i => ⟨x i, IntermediateField.subset_adjoin K₀ _ ⟨i, rfl⟩⟩
  let R₀ : Subalgebra K₀ E := Algebra.adjoin K₀ (Set.range xE)
  have hE_alg : Algebra.IsAlgebraic R₀ E := by
    let Q : IntermediateField K₀ M :=
      { carrier := { y : M | ∃ hE : y ∈ E, ∃ a b : R₀, (b : E) ≠ 0 ∧ (b : E) * ⟨y, hE⟩ = a }
        mul_mem' := by
          rintro y₁ y₂ ⟨h1, a₁, b₁, hb₁, eq₁⟩ ⟨h2, a₂, b₂, hb₂, eq₂⟩
          refine ⟨E.mul_mem h1 h2, a₁ * a₂, b₁ * b₂, ?_, ?_⟩
          · exact mul_ne_zero hb₁ hb₂
          · change ((b₁ : E) * (b₂ : E)) * (⟨y₁, h1⟩ * ⟨y₂, h2⟩) = (a₁ : E) * (a₂ : E)
            calc ((b₁ : E) * (b₂ : E)) * (⟨y₁, h1⟩ * ⟨y₂, h2⟩)
                = ((b₁ : E) * ⟨y₁, h1⟩) * ((b₂ : E) * ⟨y₂, h2⟩) := by ring
              _ = (a₁ : E) * (a₂ : E) := by rw [eq₁, eq₂]
        add_mem' := by
          rintro y₁ y₂ ⟨h1, a₁, b₁, hb₁, eq₁⟩ ⟨h2, a₂, b₂, hb₂, eq₂⟩
          refine ⟨E.add_mem h1 h2, a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
          change ((b₁ : E) * (b₂ : E)) * (⟨y₁, h1⟩ + ⟨y₂, h2⟩) =
            (a₁ : E) * (b₂ : E) + (a₂ : E) * (b₁ : E)
          calc ((b₁ : E) * (b₂ : E)) * (⟨y₁, h1⟩ + ⟨y₂, h2⟩)
              = ((b₁ : E) * ⟨y₁, h1⟩) * (b₂ : E) + ((b₂ : E) * ⟨y₂, h2⟩) * (b₁ : E) := by ring
            _ = (a₁ : E) * (b₂ : E) + (a₂ : E) * (b₁ : E) := by rw [eq₁, eq₂]
        inv_mem' := by
          rintro y ⟨h1, a, b, hb, eq1⟩
          by_cases ha : (a : E) = 0
          · have hy0 : (⟨y, h1⟩ : E) = 0 := (mul_eq_zero.mp (eq1.trans ha)).resolve_left hb
            have hyM : y = 0 := congrArg Subtype.val hy0
            subst hyM
            refine ⟨E.inv_mem E.zero_mem, 0, 1, one_ne_zero, ?_⟩
            apply Subtype.ext; simp
          · refine ⟨E.inv_mem h1, b, a, ha, ?_⟩
            have hyne : (⟨y, h1⟩ : E) ≠ 0 := fun h0 => ha (by rw [← eq1, h0, mul_zero])
            change (a : E) * (⟨y, h1⟩)⁻¹ = (b : E)
            rw [← eq1, mul_assoc, mul_inv_cancel₀ hyne, mul_one]
        algebraMap_mem' := fun c =>
          ⟨E.algebraMap_mem c, algebraMap K₀ R₀ c, 1, one_ne_zero, by
            apply Subtype.ext; simp⟩ }
    have hEQ : E ≤ Q := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      refine ⟨IntermediateField.subset_adjoin K₀ _ ⟨i, rfl⟩,
        ⟨xE i, Algebra.subset_adjoin ⟨i, rfl⟩⟩, 1, one_ne_zero, ?_⟩
      apply Subtype.ext; simp [xE]
    rw [Algebra.isAlgebraic_def]
    intro y
    obtain ⟨_, a, b, hb, heq⟩ := hEQ y.2
    refine ⟨Polynomial.C b * Polynomial.X - Polynomial.C a, ?_, ?_⟩
    · intro h0
      have h1 := congrArg (fun p : Polynomial R₀ => p.coeff 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
        mul_one, Polynomial.coeff_C, one_ne_zero, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at h1
      exact hb (congrArg Subtype.val h1)
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      exact sub_eq_zero.mpr heq
  have : Algebra.IsAlgebraic (Algebra.adjoin K₀ (Set.range xE)) E := hE_alg
  have hle : Algebra.trdeg K₀ E ≤ Cardinal.mk (Set.range xE) :=
    Algebra.IsAlgebraic.trdeg_le_cardinalMk K₀ (Set.range xE)
  have hfin : Cardinal.mk (Set.range xE) ≤ (d : Cardinal.{u}) := by
    have h1 := Cardinal.mk_range_le_lift (f := xE)
    simpa using h1
  exact hle.trans hfin

/-- **Combined Transcendence-Degree Bound under $\mathcal{O}_v$-Witness Adjunction ($\le d$):** -/
theorem trdeg_adjoin_valWitnesses_le {d r : ℕ} (x : Fin d → M) (w : Fin r → M)
    (hpow : ∀ i : Fin r, ∃ ℓ : ℕ, ℓ ≠ 0 ∧
      w i ^ ℓ ∈ IntermediateField.adjoin K₀ (Set.range x)) :
    Algebra.trdeg K₀ (IntermediateField.adjoin K₀ (Set.range x ∪ Set.range w)) ≤ (d : Cardinal.{u}) := by
  rw [trdeg_adjoin_valWitnesses_eq x w hpow]
  exact trdeg_adjoin_fin_le x

/-! ### Syntactic Quantifier-Free $\mathcal{L}_{\mathrm{val}}(t)$ Elimination Preserving $\operatorname{trdeg} \le d$ -/

/-- Quantifier-free formulas in the valued-field language $\mathcal{L}_{\mathrm{val}}(t)$ with
$m$ outer/parameter variables and $d$ inner variables, built from polynomial equalities
$p(\bar y, \bar x) = 0$ and valuation divisibility atoms $v(p(\bar y, \bar x)) \le v(q(\bar y, \bar x))$
(with coefficients in `Polynomial ℤ`, where `Polynomial.X` denotes the uniformizer $t$), closed
under full Boolean connectives (`bot`, `imp`). -/
inductive ValQFFormula (m d : ℕ) : Type
  | bot : ValQFFormula m d
  | eq (p : MvPolynomial (Fin m ⊕ Fin d) (Polynomial ℤ)) : ValQFFormula m d
  | valLe (p q : MvPolynomial (Fin m ⊕ Fin d) (Polynomial ℤ)) : ValQFFormula m d
  | imp (φ ψ : ValQFFormula m d) : ValQFFormula m d

namespace ValQFFormula

/-- Evaluate a polynomial over `Polynomial ℤ` at uniformizer `t : K` and tuples `(y, x)`. -/
noncomputable def evalPoly {K : Type*} [CommRing K] (t : K) {m d : ℕ}
    (y : Fin m → K) (x : Fin d → K)
    (p : MvPolynomial (Fin m ⊕ Fin d) (Polynomial ℤ)) : K :=
  MvPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) t) (Sum.elim y x) p

/-- Evaluate a quantifier-free $\mathcal{L}_{\mathrm{val}}(t)$-formula in a valued field `(K, v)`
with uniformizer `t : K`. -/
def eval {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (t : K) {m d : ℕ}
    (y : Fin m → K) (x : Fin d → K) : ValQFFormula m d → Prop
  | bot => False
  | eq p => evalPoly t y x p = 0
  | valLe p q => v (evalPoly t y x p) ≤ v (evalPoly t y x q)
  | imp φ ψ => eval v t y x φ → eval v t y x ψ

/-- Specialize the `Fin m` parameter variables of `p` to `y : Fin m → K₀` and `Polynomial.X` to
`t₀ : K₀`, obtaining an `MvPolynomial (Fin d) K₀`. -/
noncomputable def specPoly {m d : ℕ} (t₀ : K₀) (y : Fin m → K₀)
    (p : MvPolynomial (Fin m ⊕ Fin d) (Polynomial ℤ)) : MvPolynomial (Fin d) K₀ :=
  MvPolynomial.eval₂Hom
    (MvPolynomial.C.comp (Polynomial.eval₂RingHom (Int.castRingHom K₀) t₀))
    (Sum.elim (fun i => MvPolynomial.C (y i)) MvPolynomial.X) p

theorem evalPoly_eq_aeval_specPoly {m d : ℕ} (t₀ : K₀) (y : Fin m → K₀) (x : Fin d → M)
    (p : MvPolynomial (Fin m ⊕ Fin d) (Polynomial ℤ)) :
    evalPoly (algebraMap K₀ M t₀) (algebraMap K₀ M ∘ y) x p =
      MvPolynomial.aeval x (specPoly t₀ y p) := by
  unfold evalPoly specPoly
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.eval₂_C, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.aeval_C]
    simp only [Polynomial.coe_eval₂RingHom]
    have h1 : (Int.castRingHom M) = (algebraMap K₀ M).comp (Int.castRingHom K₀) := by ext; simp
    rw [h1, ← Polynomial.hom_eval₂]
  | add p q ihp ihq =>
    rw [MvPolynomial.eval₂_add, map_add, map_add, ihp, ihq]
  | mul_X p i ih =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, map_mul, ih]
    cases i with
    | inl j => simp
    | inr j => simp

theorem evalPoly_K0_eq_aeval_specPoly {m d : ℕ} (t₀ : K₀) (y : Fin m → K₀) (x : Fin d → K₀)
    (p : MvPolynomial (Fin m ⊕ Fin d) (Polynomial ℤ)) :
    evalPoly t₀ y x p = MvPolynomial.aeval x (specPoly t₀ y p) := by
  simpa using evalPoly_eq_aeval_specPoly (K₀ := K₀) (M := K₀) t₀ y x p

/-- Lift an `MvPolynomial (Fin d) K₀` into `MvPolynomial (Fin d ⊕ Fin r) K₀` via `Sum.inl`. -/
noncomputable def liftX {d r : ℕ} (p : MvPolynomial (Fin d) K₀) :
    MvPolynomial (Fin d ⊕ Fin r) K₀ :=
  MvPolynomial.rename Sum.inl p

theorem aeval_liftX {d r : ℕ} {A : Type*} [CommRing A] [Algebra K₀ A]
    (x : Fin d → A) (w : Fin r → A) (p : MvPolynomial (Fin d) K₀) :
    MvPolynomial.aeval (Sum.elim x w) (liftX p) = MvPolynomial.aeval x p := by
  unfold liftX
  rw [MvPolynomial.aeval_rename]
  rfl

/-- **Syntactic $\mathcal{L}_{\mathrm{val}}(t)$-to-Pure-Ring Elimination Preserving $\operatorname{trdeg} \le d$:**
Let $(M, v)$ extend $(K_0, v_0)$ as char-$p$ Henselian valued fields sharing uniformizer $t_0 \in K_0$
($t = \iota(t_0)$). For EVERY quantifier-free $\mathcal{L}_{\mathrm{val}}(t)$-formula
$\varphi(\bar y, \bar x)$, EVERY parameter tuple $\bar y \in K_0^m$, EVERY witness $\bar x \in M^d$,
and EVERY Boolean truth value $b \in \{\mathrm{false}, \mathrm{true}\}$ matching $\varphi(\bar y, \bar x)$
in $M$: there exist finitely many algebraic $\ell$-th root witnesses $w_1, \dots, w_r \in M$ and a
finite pure-ring polynomial system `(eqs, neqs)` over $K_0$ in variables `Fin d ⊕ Fin r` such that:
1. Every $w_i$ satisfies $w_i^{\ell(p)} \in K_0(\bar x)$, so
   $\operatorname{trdeg}_{K_0} K_0(\bar x, \bar w) \le d$;
2. $(\bar x, \bar w)$ solves `(eqs, neqs)` in $M$;
3. EVERY $K_0$-solution $(\bar x', \bar w')$ to `(eqs, neqs)` satisfies
   $\varphi(\bar y, \bar x') \iff b = \mathrm{true}$ in $(K_0, v_0)$! -/
theorem elim_to_ringSystem
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    {ΓM : Type w} [LinearOrderedCommGroupWithZero ΓM]
    (v₀ : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v₀)]
    (v : Valuation M ΓM) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP M p]
    {t₀ : K₀}
    (ht₀_ne : v₀ t₀ ≠ 0) (ht₀_lt : v₀ t₀ < 1)
    (ht₀_max : ∀ a : K₀, v₀ a < 1 → v₀ a ≤ v₀ t₀)
    (ht_ne : v (algebraMap K₀ M t₀) ≠ 0) (ht_lt : v (algebraMap K₀ M t₀) < 1)
    (ht_max : ∀ a : M, v a < 1 → v a ≤ v (algebraMap K₀ M t₀))
    {m d : ℕ} (y : Fin m → K₀) (x : Fin d → M) (φ : ValQFFormula m d) (b : Bool)
    (hmatch : φ.eval v (algebraMap K₀ M t₀) (algebraMap K₀ M ∘ y) x ↔ b = true) :
    ∃ (r : ℕ) (w : Fin r → M)
      (eqs neqs : List (MvPolynomial (Fin d ⊕ Fin r) K₀)),
      (∀ i : Fin r, w i ^ valDefExp p ∈ IntermediateField.adjoin K₀ (Set.range x)) ∧
      (∀ f ∈ eqs, MvPolynomial.aeval (Sum.elim x w) f = 0) ∧
      (∀ g ∈ neqs, MvPolynomial.aeval (Sum.elim x w) g ≠ 0) ∧
      (∀ (x' : Fin d → K₀) (w' : Fin r → K₀),
        (∀ f ∈ eqs, MvPolynomial.aeval (Sum.elim x' w') f = 0) →
        (∀ g ∈ neqs, MvPolynomial.aeval (Sum.elim x' w') g ≠ 0) →
        (φ.eval v₀ t₀ y x' ↔ b = true)) := by
  let ℓ := valDefExp p
  have hℓ2 : 2 ≤ ℓ := valDefExp_ge_two p
  have hℓndvd : ¬ p ∣ ℓ := valDefExp_not_dvd p
  have hℓne : ℓ ≠ 0 := valDefExp_ne_zero p
  have haeval_mem : ∀ q : MvPolynomial (Fin d) K₀,
      MvPolynomial.aeval x q ∈ IntermediateField.adjoin K₀ (Set.range x) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C]
      exact (IntermediateField.adjoin K₀ (Set.range x)).algebraMap_mem c
    | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add]
      exact (IntermediateField.adjoin K₀ (Set.range x)).add_mem ih₁ ih₂
    | mul_X p₁ i ih =>
      rw [map_mul, MvPolynomial.aeval_X]
      exact (IntermediateField.adjoin K₀ (Set.range x)).mul_mem ih
        (IntermediateField.subset_adjoin K₀ _ ⟨i, rfl⟩)
  induction φ generalizing b with
  | bot =>
    cases b with
    | true => exact False.elim (hmatch.mpr rfl)
    | false => exact ⟨0, Fin.elim0, [], [], fun i => i.elim0, by simp, by simp, fun _ _ _ _ => by simp [eval]⟩
  | eq q =>
    let q₀ : MvPolynomial (Fin d) K₀ := specPoly t₀ y q
    cases b with
    | true =>
      have h0 : MvPolynomial.aeval x q₀ = 0 := by
        rw [← evalPoly_eq_aeval_specPoly]
        exact hmatch.mpr rfl
      refine ⟨0, Fin.elim0, [liftX q₀], [], fun i => i.elim0, ?_, by simp, ?_⟩
      · intro f hf
        simp only [List.mem_singleton] at hf
        subst hf
        simpa [aeval_liftX] using h0
      · intro x' w' heqs _
        have hx0 : MvPolynomial.aeval x' q₀ = 0 := by
          have := heqs (liftX q₀) (by simp)
          simpa [aeval_liftX] using this
        simp [eval, evalPoly_K0_eq_aeval_specPoly, q₀, hx0]
    | false =>
      have hne : MvPolynomial.aeval x q₀ ≠ 0 := by
        intro h0
        have := hmatch.mp (by rw [eval, evalPoly_eq_aeval_specPoly]; exact h0)
        cases this
      refine ⟨0, Fin.elim0, [], [liftX q₀], fun i => i.elim0, by simp, ?_, ?_⟩
      · intro g hg
        simp only [List.mem_singleton] at hg
        subst hg
        simpa [aeval_liftX] using hne
      · intro x' w' _ hneqs
        have hxne : MvPolynomial.aeval x' q₀ ≠ 0 := by
          have := hneqs (liftX q₀) (by simp)
          simpa [aeval_liftX] using this
        rw [eval, evalPoly_K0_eq_aeval_specPoly]
        exact iff_of_false hxne (by decide)
  | valLe p₁ p₂ =>
    let P₁ : MvPolynomial (Fin d) K₀ := specPoly t₀ y p₁
    let P₂ : MvPolynomial (Fin d) K₀ := specPoly t₀ y p₂
    cases b with
    | true =>
      have hle : v (MvPolynomial.aeval x P₁) ≤ v (MvPolynomial.aeval x P₂) := by
        rw [← evalPoly_eq_aeval_specPoly, ← evalPoly_eq_aeval_specPoly]
        exact hmatch.mpr rfl
      by_cases hP₂ : MvPolynomial.aeval x P₂ = 0
      · have hP₁ : MvPolynomial.aeval x P₁ = 0 := by
          rw [hP₂, Valuation.map_zero, le_zero_iff, Valuation.zero_iff] at hle
          exact hle
        refine ⟨0, Fin.elim0, [liftX P₁, liftX P₂], [], fun i => i.elim0, ?_, by simp, ?_⟩
        · intro f hf
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl <;> simp [aeval_liftX, hP₁, hP₂]
        · intro x' w' heqs _
          have h1 : MvPolynomial.aeval x' P₁ = 0 := by
            simpa [aeval_liftX] using heqs (liftX P₁) (by simp)
          have h2 : MvPolynomial.aeval x' P₂ = 0 := by
            simpa [aeval_liftX] using heqs (liftX P₂) (by simp)
          simp [eval, evalPoly_K0_eq_aeval_specPoly, P₁, P₂, h1, h2]
      · obtain ⟨w₀, hw₀⟩ :=
          (val_le_val_iff_exists_pow v p ht_ne ht_lt ht_max hℓ2 hℓndvd
            (MvPolynomial.aeval x P₁) (MvPolynomial.aeval x P₂)).mp hle
        let eqPoly : MvPolynomial (Fin d ⊕ Fin 1) K₀ :=
          (liftX P₂ * MvPolynomial.X (Sum.inr 0)) ^ ℓ -
            (liftX P₂ ^ ℓ + MvPolynomial.C t₀ * liftX P₁ ^ ℓ)
        refine ⟨1, fun _ => w₀, [eqPoly], [liftX P₂], ?_, ?_, ?_, ?_⟩
        · intro i
          let hE := IntermediateField.adjoin K₀ (Set.range x)
          have hw_eq : w₀ ^ ℓ =
              (MvPolynomial.aeval x P₂ ^ ℓ +
                algebraMap K₀ M t₀ * MvPolynomial.aeval x P₁ ^ ℓ) /
                MvPolynomial.aeval x P₂ ^ ℓ := by
            rw [mul_pow] at hw₀
            exact eq_div_of_mul_eq (pow_ne_zero ℓ hP₂)
              ((mul_comm (w₀ ^ ℓ) (MvPolynomial.aeval x P₂ ^ ℓ)).trans hw₀)
          rw [hw_eq]
          exact hE.div_mem
            (hE.add_mem (pow_mem (haeval_mem P₂) ℓ)
              (hE.mul_mem (hE.algebraMap_mem t₀) (pow_mem (haeval_mem P₁) ℓ)))
            (pow_mem (haeval_mem P₂) ℓ)
        · intro f hf
          simp only [List.mem_singleton] at hf
          subst hf
          simp only [eqPoly, map_sub, map_add, map_pow, map_mul, aeval_liftX,
            MvPolynomial.aeval_X, Sum.elim_inr, MvPolynomial.aeval_C]
          exact sub_eq_zero.mpr hw₀
        · intro g hg
          simp only [List.mem_singleton] at hg
          subst hg
          simpa [aeval_liftX] using hP₂
        · intro x' w' heqs _
          have heq' := heqs eqPoly (by simp)
          simp only [eqPoly, map_sub, map_add, map_pow, map_mul, aeval_liftX,
            MvPolynomial.aeval_X, Sum.elim_inr, MvPolynomial.aeval_C,
            sub_eq_zero] at heq'
          have hvle : v₀ (MvPolynomial.aeval x' P₁) ≤ v₀ (MvPolynomial.aeval x' P₂) :=
            (val_le_val_iff_exists_pow v₀ p ht₀_ne ht₀_lt ht₀_max hℓ2 hℓndvd _ _).mpr ⟨w' 0, heq'⟩
          rw [eval, evalPoly_K0_eq_aeval_specPoly, evalPoly_K0_eq_aeval_specPoly]
          exact iff_of_true hvle rfl
    | false =>
      have hgt : v (MvPolynomial.aeval x P₂) < v (MvPolynomial.aeval x P₁) := by
        refine lt_of_not_ge fun hle => ?_
        have := hmatch.mp (by
          rw [eval, evalPoly_eq_aeval_specPoly, evalPoly_eq_aeval_specPoly]
          exact hle)
        cases this
      obtain ⟨hP₁_ne, z₀, hz₀⟩ :=
        (val_lt_val_iff_exists_pow v p ht_ne ht_lt ht_max hℓ2 hℓndvd
          (MvPolynomial.aeval x P₁) (MvPolynomial.aeval x P₂)).mp hgt
      let eqPoly : MvPolynomial (Fin d ⊕ Fin 1) K₀ :=
        MvPolynomial.X (Sum.inr 0) ^ ℓ -
          ((MvPolynomial.C t₀ * liftX P₁) ^ ℓ + MvPolynomial.C t₀ * liftX P₂ ^ ℓ)
      refine ⟨1, fun _ => z₀, [eqPoly], [liftX P₁], ?_, ?_, ?_, ?_⟩
      · intro i
        rw [hz₀]
        let hE := IntermediateField.adjoin K₀ (Set.range x)
        exact hE.add_mem
          (pow_mem (hE.mul_mem (hE.algebraMap_mem t₀) (haeval_mem P₁)) ℓ)
          (hE.mul_mem (hE.algebraMap_mem t₀) (pow_mem (haeval_mem P₂) ℓ))
      · intro f hf
        simp only [List.mem_singleton] at hf
        subst hf
        simp only [eqPoly, map_sub, map_add, map_pow, map_mul, aeval_liftX,
          MvPolynomial.aeval_X, Sum.elim_inr, MvPolynomial.aeval_C]
        exact sub_eq_zero.mpr hz₀
      · intro g hg
        simp only [List.mem_singleton] at hg
        subst hg
        simpa [aeval_liftX] using hP₁_ne
      · intro x' w' heqs hneqs
        have heq' := heqs eqPoly (by simp)
        have hne' := hneqs (liftX P₁) (by simp)
        simp only [eqPoly, map_sub, map_add, map_pow, map_mul, aeval_liftX,
          MvPolynomial.aeval_X, Sum.elim_inr, MvPolynomial.aeval_C,
          sub_eq_zero] at heq'
        simp only [aeval_liftX] at hne'
        have hvgt : v₀ (MvPolynomial.aeval x' P₂) < v₀ (MvPolynomial.aeval x' P₁) :=
          (val_lt_val_iff_exists_pow v₀ p ht₀_ne ht₀_lt ht₀_max hℓ2 hℓndvd _ _).mpr
            ⟨hne', w' 0, heq'⟩
        rw [eval, evalPoly_K0_eq_aeval_specPoly, evalPoly_K0_eq_aeval_specPoly]
        exact iff_of_false (not_le_of_gt hvgt) (by decide)
  | imp φ₁ φ₂ ih₁ ih₂ =>
    cases b with
    | true =>
      have himp : φ₁.eval v (algebraMap K₀ M t₀) (algebraMap K₀ M ∘ y) x →
          φ₂.eval v (algebraMap K₀ M t₀) (algebraMap K₀ M ∘ y) x := hmatch.mpr rfl
      by_cases h1 : φ₁.eval v (algebraMap K₀ M t₀) (algebraMap K₀ M ∘ y) x
      · obtain ⟨r, w, eqs, neqs, hpow, heqs, hneqs, hback⟩ :=
          ih₂ true (by simp [himp h1])
        refine ⟨r, w, eqs, neqs, hpow, heqs, hneqs, fun x' w' he hn => ?_⟩
        have h2' := (hback x' w' he hn).mpr rfl
        simp [eval, h2']
      · obtain ⟨r, w, eqs, neqs, hpow, heqs, hneqs, hback⟩ :=
          ih₁ false (by simp [h1])
        refine ⟨r, w, eqs, neqs, hpow, heqs, hneqs, fun x' w' he hn => ?_⟩
        have h1' : ¬ φ₁.eval v₀ t₀ y x' := fun h => by
          have := (hback x' w' he hn).mp h
          cases this
        simp [eval, h1']
    | false =>
      have hnot : ¬ (φ₁.eval v (algebraMap K₀ M t₀) (algebraMap K₀ M ∘ y) x →
          φ₂.eval v (algebraMap K₀ M t₀) (algebraMap K₀ M ∘ y) x) := fun h => by
        have := hmatch.mp h
        cases this
      have h1 : φ₁.eval v (algebraMap K₀ M t₀) (algebraMap K₀ M ∘ y) x :=
        by_contra fun hn1 => hnot fun h => absurd h hn1
      have h2 : ¬ φ₂.eval v (algebraMap K₀ M t₀) (algebraMap K₀ M ∘ y) x :=
        fun h => hnot fun _ => h
      obtain ⟨r₁, w₁, eqs₁, neqs₁, hpow₁, heqs₁, hneqs₁, hback₁⟩ := ih₁ true (by simp [h1])
      obtain ⟨r₂, w₂, eqs₂, neqs₂, hpow₂, heqs₂, hneqs₂, hback₂⟩ := ih₂ false (by simp [h2])
      let emb₁ : Fin d ⊕ Fin r₁ → Fin d ⊕ Fin (r₁ + r₂) :=
        Sum.map id (Fin.castAdd r₂)
      let emb₂ : Fin d ⊕ Fin r₂ → Fin d ⊕ Fin (r₁ + r₂) :=
        Sum.map id (Fin.natAdd r₁)
      let w : Fin (r₁ + r₂) → M := Fin.append w₁ w₂
      have hw₁ : Sum.elim x w ∘ emb₁ = Sum.elim x w₁ := by
        ext (i | i) <;> simp [emb₁, w]
      have hw₂ : Sum.elim x w ∘ emb₂ = Sum.elim x w₂ := by
        ext (i | i) <;> simp [emb₂, w]
      refine ⟨r₁ + r₂, w,
        eqs₁.map (MvPolynomial.rename emb₁) ++ eqs₂.map (MvPolynomial.rename emb₂),
        neqs₁.map (MvPolynomial.rename emb₁) ++ neqs₂.map (MvPolynomial.rename emb₂),
        ?_, ?_, ?_, ?_⟩
      · intro i
        refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
        · simpa [w] using hpow₁ i₁
        · simpa [w] using hpow₂ i₂
      · intro f hf
        rcases List.mem_append.mp hf with hf₁ | hf₂
        · rcases List.mem_map.mp hf₁ with ⟨f₁, hf₁_mem, rfl⟩
          rw [MvPolynomial.aeval_rename, hw₁]
          exact heqs₁ f₁ hf₁_mem
        · rcases List.mem_map.mp hf₂ with ⟨f₂, hf₂_mem, rfl⟩
          rw [MvPolynomial.aeval_rename, hw₂]
          exact heqs₂ f₂ hf₂_mem
      · intro g hg
        rcases List.mem_append.mp hg with hg₁ | hg₂
        · rcases List.mem_map.mp hg₁ with ⟨g₁, hg₁_mem, rfl⟩
          rw [MvPolynomial.aeval_rename, hw₁]
          exact hneqs₁ g₁ hg₁_mem
        · rcases List.mem_map.mp hg₂ with ⟨g₂, hg₂_mem, rfl⟩
          rw [MvPolynomial.aeval_rename, hw₂]
          exact hneqs₂ g₂ hg₂_mem
      · intro x' w' he hn
        let w₁' : Fin r₁ → K₀ := fun i => w' (Fin.castAdd r₂ i)
        let w₂' : Fin r₂ → K₀ := fun i => w' (Fin.natAdd r₁ i)
        have hw₁' : Sum.elim x' w' ∘ emb₁ = Sum.elim x' w₁' := by
          ext (i | i) <;> simp [emb₁, w₁']
        have hw₂' : Sum.elim x' w' ∘ emb₂ = Sum.elim x' w₂' := by
          ext (i | i) <;> simp [emb₂, w₂']
        have h1' : φ₁.eval v₀ t₀ y x' := (hback₁ x' w₁'
          (fun f hf => by
            have := he _ (List.mem_append_left _ (List.mem_map_of_mem hf))
            rwa [MvPolynomial.aeval_rename, hw₁'] at this)
          (fun g hg => by
            have := hn _ (List.mem_append_left _ (List.mem_map_of_mem hg))
            rwa [MvPolynomial.aeval_rename, hw₁'] at this)).mpr rfl
        have h2' : ¬ φ₂.eval v₀ t₀ y x' := fun h => by
          have := (hback₂ x' w₂'
            (fun f hf => by
              have := he _ (List.mem_append_right _ (List.mem_map_of_mem hf))
              rwa [MvPolynomial.aeval_rename, hw₂'] at this)
            (fun g hg => by
              have := hn _ (List.mem_append_right _ (List.mem_map_of_mem hg))
              rwa [MvPolynomial.aeval_rename, hw₂'] at this)).mp h
          cases this
        simp [eval, h1', h2']

end ValQFFormula

end TrdegPreservation

/-! ## Section 3: Exact $\Sigma_2$ Saturation Equivalence, $\exists\forall_d$ Transfer & $\Sigma_3/\Pi_3$ Barriers -/

section Sigma2SaturationEquivalence

namespace ValQFFormula

/-- Negation `¬ φ := φ → ⊥` in `ValQFFormula`. -/
def not {m d : ℕ} (φ : ValQFFormula m d) : ValQFFormula m d :=
  imp φ bot

/-- Conjunction `φ ∧ ψ := ¬ (φ → ¬ ψ)` in `ValQFFormula`. -/
def and {m d : ℕ} (φ ψ : ValQFFormula m d) : ValQFFormula m d :=
  not (imp φ (not ψ))

/-- Truth `⊤ := ¬ ⊥` in `ValQFFormula`. -/
def top {m d : ℕ} : ValQFFormula m d :=
  not bot

@[simp]
theorem eval_not {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (t : K) {m d : ℕ} (y : Fin m → K) (x : Fin d → K)
    (φ : ValQFFormula m d) :
    φ.not.eval v t y x ↔ ¬ φ.eval v t y x :=
  Iff.rfl

@[simp]
theorem eval_and {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (t : K) {m d : ℕ} (y : Fin m → K) (x : Fin d → K)
    (φ ψ : ValQFFormula m d) :
    (φ.and ψ).eval v t y x ↔ φ.eval v t y x ∧ ψ.eval v t y x := by
  simp only [and, eval_not, eval]
  tauto

@[simp]
theorem eval_top {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (t : K) {m d : ℕ} (y : Fin m → K) (x : Fin d → K) :
    (top (m := m) (d := d)).eval v t y x ↔ True := by
  simp [top, eval]

/-- Reindex the `Fin m` outer/parameter variables along `f : Fin m → Fin m'`. -/
noncomputable def reindexY {m m' d : ℕ} (f : Fin m → Fin m') :
    ValQFFormula m d → ValQFFormula m' d
  | bot => bot
  | eq p => eq (MvPolynomial.rename (Sum.map f id) p)
  | valLe p q => valLe (MvPolynomial.rename (Sum.map f id) p) (MvPolynomial.rename (Sum.map f id) q)
  | imp φ ψ => imp (reindexY f φ) (reindexY f ψ)

theorem evalPoly_rename_reindexY {K : Type*} [CommRing K] (t : K) {m m' d : ℕ}
    (f : Fin m → Fin m') (y : Fin m' → K) (x : Fin d → K)
    (p : MvPolynomial (Fin m ⊕ Fin d) (Polynomial ℤ)) :
    evalPoly t y x (MvPolynomial.rename (Sum.map f id) p) = evalPoly t (y ∘ f) x p := by
  unfold evalPoly
  rw [MvPolynomial.eval₂_rename]
  congr 1
  ext (i | j) <;> rfl

theorem eval_reindexY {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (t : K) {m m' d : ℕ} (f : Fin m → Fin m')
    (y : Fin m' → K) (x : Fin d → K) (φ : ValQFFormula m d) :
    (φ.reindexY f).eval v t y x ↔ φ.eval v t (y ∘ f) x := by
  induction φ with
  | bot => rfl
  | eq p => simp only [reindexY, eval, evalPoly_rename_reindexY]
  | valLe p q => simp only [reindexY, eval, evalPoly_rename_reindexY]
  | imp φ ψ ihφ ihψ => simp only [reindexY, eval, ihφ, ihψ]

/-- Every valued-field embedding `σ : K →+* M` sending `tK ↦ tM` and preserving `O_v`
(`vM (σ a) ≤ 1 ↔ vK a ≤ 1`) preserves ALL quantifier-free $\mathcal{L}_{\mathrm{val}}(t)$-formulas. -/
theorem eval_map_of_valEmb
    {K : Type*} [Field K] {ΓK : Type*} [LinearOrderedCommGroupWithZero ΓK]
    {M : Type*} [Field M] {ΓM : Type*} [LinearOrderedCommGroupWithZero ΓM]
    (vK : Valuation K ΓK) (vM : Valuation M ΓM)
    {tK : K} {tM : M} (σ : K →+* M) (hσt : σ tK = tM)
    (hσO : ∀ a : K, vM (σ a) ≤ 1 ↔ vK a ≤ 1)
    {m d : ℕ} (y : Fin m → K) (x : Fin d → K) (φ : ValQFFormula m d) :
    φ.eval vM tM (σ ∘ y) (σ ∘ x) ↔ φ.eval vK tK y x := by
  have hpoly : ∀ p : MvPolynomial (Fin m ⊕ Fin d) (Polynomial ℤ),
      evalPoly tM (σ ∘ y) (σ ∘ x) p = σ (evalPoly tK y x p) := by
    intro p
    unfold evalPoly
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.eval₂_C, MvPolynomial.eval₂_C]
      simp only [Polynomial.coe_eval₂RingHom]
      have h1 : Int.castRingHom M = σ.comp (Int.castRingHom K) := by ext; simp
      rw [h1, ← hσt, ← Polynomial.hom_eval₂]
    | add p q ihp ihq =>
      rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, map_add, ihp, ihq]
    | mul_X p i ih =>
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_X, map_mul, ih]
      cases i <;> rfl
  have hvalLe : ∀ a b : K, vM (σ a) ≤ vM (σ b) ↔ vK a ≤ vK b := by
    intro a b
    by_cases hb : b = 0
    · subst hb
      simp only [map_zero, le_zero_iff, Valuation.zero_iff]
      exact ⟨fun h => σ.injective (h.trans (map_zero σ).symm), fun h => by rw [h, map_zero]⟩
    · have hσb : σ b ≠ 0 := fun h0 => hb (σ.injective (h0.trans (map_zero σ).symm))
      have h1 : vM (σ a) ≤ vM (σ b) ↔ vM (σ (a / b)) ≤ 1 := by
        rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff vM).mpr hσb))]
      have h2 : vK a ≤ vK b ↔ vK (a / b) ≤ 1 := by
        rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff vK).mpr hb))]
      rw [h1, h2]
      exact hσO (a / b)
  induction φ with
  | bot => rfl
  | eq p =>
    simp only [eval, hpoly]
    exact ⟨fun h => σ.injective (h.trans (map_zero σ).symm), fun h => by rw [h, map_zero]⟩
  | valLe p q =>
    simp only [eval, hpoly]
    exact hvalLe _ _
  | imp φ ψ ihφ ihψ =>
    simp only [eval, ihφ, ihψ]

end ValQFFormula

/-- **Unconditional One-Sided $\Sigma_2$ Transfer (`H ≺_∃ K ⟹ H ⊨ ∃∀_d → K ⊨ ∃∀_d`):**
Since $\mathbb{F}_p(t)^h \prec_\exists \mathbb{F}_p((t))$ (Greenberg 1966 / Artin 1969), every
$\exists\forall_d$ sentence true in $H$ is unconditionally true in $K$ (for EVERY $d \in \mathbb{N}$!). -/
theorem exists_forall_upward_of_ec
    {H K : Type*} (ι : H → K) {m d : ℕ}
    {R : (Fin m → K) → (Fin d → K) → Prop}
    (hec : ∀ y : Fin m → H, (∃ x : Fin d → K, ¬ R (ι ∘ y) x) → ∃ x : Fin d → H, ¬ R (ι ∘ y) (ι ∘ x))
    (hH : ∃ y : Fin m → H, ∀ x : Fin d → H, R (ι ∘ y) (ι ∘ x)) :
    ∃ y : Fin m → K, ∀ x : Fin d → K, R y x := by
  obtain ⟨y, hy⟩ := hH
  refine ⟨ι ∘ y, fun x => ?_⟩
  by_contra hnx
  obtain ⟨xH, hxH⟩ := hec y ⟨x, hnx⟩
  exact hxH (hy xH)

/-- **Downward $\Sigma_2$ Transfer via $\sigma(K) \prec_{\exists_d} H^*$:**
If $H$ and $H^*$ agree on $\exists\forall_d$ sentences (e.g. $H \prec H^*$) and $\sigma : K \hookrightarrow H^*$
is a valued-field embedding satisfying $\sigma(K) \prec_{\exists_d}^{\mathcal{L}_{\mathrm{val}}(t)} H^*$,
then EVERY $\exists\forall_d$ $\mathcal{L}_{\mathrm{val}}(t)$-sentence true in $K$ holds in $H$! -/
theorem exists_forall_downward_of_sigma_ec
    {H K Hs : Type*} [Field H] [Field K] [Field Hs]
    {ΓH ΓK ΓHs : Type*}
    [LinearOrderedCommGroupWithZero ΓH]
    [LinearOrderedCommGroupWithZero ΓK]
    [LinearOrderedCommGroupWithZero ΓHs]
    (vH : Valuation H ΓH) (vK : Valuation K ΓK) (vHs : Valuation Hs ΓHs)
    (tH : H) (tK : K) (tHs : Hs)
    {d : ℕ}
    (hElem : ∀ (m : ℕ) (φ : ValQFFormula m d),
      (∃ y : Fin m → Hs, ∀ x : Fin d → Hs, φ.eval vHs tHs y x) →
      (∃ y : Fin m → H, ∀ x : Fin d → H, φ.eval vH tH y x))
    (σ : K →+* Hs)
    (hσ_ec : ∀ (m : ℕ) (φ : ValQFFormula m d) (y : Fin m → K),
      (∃ x : Fin d → Hs, φ.eval vHs tHs (σ ∘ y) x) →
      (∃ x : Fin d → K, φ.eval vK tK y x))
    {m : ℕ} (φ : ValQFFormula m d)
    (hK : ∃ y : Fin m → K, ∀ x : Fin d → K, φ.eval vK tK y x) :
    ∃ y : Fin m → H, ∀ x : Fin d → H, φ.eval vH tH y x := by
  apply hElem m φ
  obtain ⟨y, hy⟩ := hK
  refine ⟨σ ∘ y, fun x => ?_⟩
  by_contra hnx
  have hex : ∃ x' : Fin d → Hs, φ.not.eval vHs tHs (σ ∘ y) x' := ⟨x, hnx⟩
  obtain ⟨xK, hxK⟩ := hσ_ec m φ.not y hex
  exact hxK (hy xK)

/-- **Parameterized $H \prec_{\exists\forall_d} K$ Transfer & One-Sided $\Sigma_3 / \Pi_3$ Barrier:**
When $\sigma : K \hookrightarrow H^*$ fixes $H$ pointwise ($\sigma \circ \iota = j$) and
$\sigma(K) \prec_{\exists_d} H^*$, EVERY $\exists\forall_d$ formula with parameters in $H$
transfers from $K$ to $H$ — yielding an unconditional **One-Sided $\Sigma_3 / \Pi_3$ Barrier**:
1. Every $\exists \bar z \forall \bar y \exists x_1 \dots x_d\; \varphi(\bar z, \bar y, \bar x)$
   true in $H$ is true in $K$;
2. Every $\forall \bar z \exists \bar y \forall x_1 \dots x_d\; \varphi(\bar z, \bar y, \bar x)$
   true in $K$ is true in $H$. -/
theorem param_exists_forall_and_sigma3_barrier
    {H K Hs : Type*} [Field H] [Field K] [Field Hs]
    {ΓH ΓK ΓHs : Type*}
    [LinearOrderedCommGroupWithZero ΓH]
    [LinearOrderedCommGroupWithZero ΓK]
    [LinearOrderedCommGroupWithZero ΓHs]
    (vH : Valuation H ΓH) (vK : Valuation K ΓK) (vHs : Valuation Hs ΓHs)
    (tH : H) (tK : K) (tHs : Hs)
    (ι : H →+* K) (j : H →+* Hs) (σ : K →+* Hs)
    (hcomm : ∀ a : H, σ (ι a) = j a)
    {d : ℕ}
    (hElemParam : ∀ (r m : ℕ) (φ : ValQFFormula (r + m) d) (c : Fin r → H),
      (∃ y : Fin m → Hs, ∀ x : Fin d → Hs, φ.eval vHs tHs (Fin.append (j ∘ c) y) x) →
      (∃ y : Fin m → H, ∀ x : Fin d → H, φ.eval vH tH (Fin.append c y) x))
    (hσ_ec : ∀ (n : ℕ) (φ : ValQFFormula n d) (y : Fin n → K),
      (∃ x : Fin d → Hs, φ.eval vHs tHs (σ ∘ y) x) →
      (∃ x : Fin d → K, φ.eval vK tK y x)) :
    (∀ (r m : ℕ) (φ : ValQFFormula (r + m) d) (c : Fin r → H),
      (∃ y : Fin m → K, ∀ x : Fin d → K, φ.eval vK tK (Fin.append (ι ∘ c) y) x) →
      (∃ y : Fin m → H, ∀ x : Fin d → H, φ.eval vH tH (Fin.append c y) x)) ∧
    (∀ (r m : ℕ) (φ : ValQFFormula (r + m) d),
      (∃ z : Fin r → H, ∀ y : Fin m → H, ∃ x : Fin d → H, φ.eval vH tH (Fin.append z y) x) →
      (∃ z : Fin r → K, ∀ y : Fin m → K, ∃ x : Fin d → K, φ.eval vK tK (Fin.append z y) x)) ∧
    (∀ (r m : ℕ) (φ : ValQFFormula (r + m) d),
      (∀ z : Fin r → K, ∃ y : Fin m → K, ∀ x : Fin d → K, φ.eval vK tK (Fin.append z y) x) →
      (∀ z : Fin r → H, ∃ y : Fin m → H, ∀ x : Fin d → H, φ.eval vH tH (Fin.append z y) x)) := by
  have hParam : ∀ (r m : ℕ) (φ : ValQFFormula (r + m) d) (c : Fin r → H),
      (∃ y : Fin m → K, ∀ x : Fin d → K, φ.eval vK tK (Fin.append (ι ∘ c) y) x) →
      (∃ y : Fin m → H, ∀ x : Fin d → H, φ.eval vH tH (Fin.append c y) x) := by
    intro r m φ c ⟨y, hy⟩
    apply hElemParam r m φ c
    refine ⟨σ ∘ y, fun x => ?_⟩
    have happ : Fin.append (j ∘ c) (σ ∘ y) = σ ∘ Fin.append (ι ∘ c) y := by
      ext i
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · simp [hcomm]
      · simp
    rw [happ]
    by_contra hnx
    obtain ⟨xK, hxK⟩ := hσ_ec (r + m) φ.not (Fin.append (ι ∘ c) y) ⟨x, hnx⟩
    exact hxK (hy xK)
  refine ⟨hParam, ?_, ?_⟩
  · intro r m φ ⟨z, hz⟩
    refine ⟨ι ∘ z, fun y => ?_⟩
    by_contra hnot
    have hall : ∀ x : Fin d → K, φ.not.eval vK tK (Fin.append (ι ∘ z) y) x :=
      fun x hx => hnot ⟨x, hx⟩
    obtain ⟨yH, hyH⟩ := hParam r m φ.not z ⟨y, hall⟩
    obtain ⟨xH, hxH⟩ := hz yH
    exact hyH xH hxH
  · intro r m φ hK z
    exact hParam r m φ z (hK (ι ∘ z))

/-- A single `∀_d` condition over a set of parameter elements from `K`: an arity `m`, a parameter
tuple `params : Fin m → K`, and a quantifier-free $\mathcal{L}_{\mathrm{val}}(t)$-formula
`φ : ValQFFormula m d` asserting `∀ x : Fin d, φ(params, x)`. -/
structure ForallDCond (K : Type u) (d : ℕ) where
  m : ℕ
  params : Fin m → K
  formula : ValQFFormula m d

/-- Realization of a `ForallDCond` under a map `σ : K → M`. -/
def ForallDCond.Realized {K M : Type*} [Field M] {ΓM : Type*}
    [LinearOrderedCommGroupWithZero ΓM]
    (vM : Valuation M ΓM) (tM : M) {d : ℕ} (σ : K → M) (c : ForallDCond K d) : Prop :=
  ∀ x : Fin d → M, c.formula.eval vM tM (σ ∘ c.params) x

/-- **Exact Dimension-$d$ $\Sigma_2$ Saturation Equivalence (`↔`):**
Let $H \prec_\exists K$ and let $H^* \succ H$ be a $|K|^+$-saturated elementary extension (so
every finitely satisfiable set of $\forall_d$-conditions over $K$ is realized by a map
$\sigma : K \to H^*$). Then for EVERY fixed $d \in \mathbb{N}$:
$$H \equiv_{\exists\forall_d}^{\mathcal{L}_{\mathrm{val}}(t)} K
  \iff
  \exists \text{ valued-field embedding } \sigma : K \hookrightarrow H^*,\;
  \sigma(K) \prec_{\exists_d}^{\mathcal{L}_{\mathrm{val}}(t)} H^*.$$
(Universal quantifiers distribute over finite conjunctions with ZERO increase in arity $d$,
making the saturation equivalence an EXACT `↔` even at each fixed dimension $d$!) -/
theorem exists_forall_equiv_iff_sigma_ec
    {H K Hs : Type u} [Field H] [Field K] [Field Hs]
    {ΓH ΓK ΓHs : Type v}
    [LinearOrderedCommGroupWithZero ΓH]
    [LinearOrderedCommGroupWithZero ΓK]
    [LinearOrderedCommGroupWithZero ΓHs]
    (vH : Valuation H ΓH) (vK : Valuation K ΓK) (vHs : Valuation Hs ΓHs)
    (tH : H) (tK : K) (tHs : Hs)
    (ι : H →+* K) (hιt : ι tH = tK) (hιO : ∀ a : H, vK (ι a) ≤ 1 ↔ vH a ≤ 1)
    {d : ℕ}
    (hH_ec_K : ∀ (m : ℕ) (φ : ValQFFormula m d) (y : Fin m → H),
      (∃ x : Fin d → K, φ.eval vK tK (ι ∘ y) x) →
      (∃ x : Fin d → H, φ.eval vH tH y x))
    (hElem : ∀ (m : ℕ) (φ : ValQFFormula m d),
      (∃ y : Fin m → H, ∀ x : Fin d → H, φ.eval vH tH y x) ↔
      (∃ y : Fin m → Hs, ∀ x : Fin d → Hs, φ.eval vHs tHs y x))
    (hSat : ∀ (T : Set (ForallDCond K d)),
      (∀ (S : Finset (ForallDCond K d)), (↑S : Set _) ⊆ T →
        ∃ σ₀ : K → Hs, ∀ c ∈ S, c.Realized vHs tHs σ₀) →
      ∃ σ : K → Hs, ∀ c ∈ T, c.Realized vHs tHs σ) :
    (∀ (m : ℕ) (φ : ValQFFormula m d),
      (∃ y : Fin m → K, ∀ x : Fin d → K, φ.eval vK tK y x) ↔
      (∃ y : Fin m → H, ∀ x : Fin d → H, φ.eval vH tH y x))
    ↔
    (∃ σ : K →+* Hs, σ tK = tHs ∧
      (∀ a : K, vHs (σ a) ≤ 1 ↔ vK a ≤ 1) ∧
      (∀ (m : ℕ) (φ : ValQFFormula m d) (y : Fin m → K),
        (∃ x : Fin d → Hs, φ.eval vHs tHs (σ ∘ y) x) →
        (∃ x : Fin d → K, φ.eval vK tK y x))) := by
  classical
  constructor
  · intro hEquiv
    -- Form the full `∀_d`-diagram of `(K, vK, tK)`
    let T : Set (ForallDCond K d) := { c | c.Realized vK tK id }
    -- Prove `T` is finitely satisfiable in `Hs` via a SINGLE `∃∀_d` sentence!
    have hFinSat : ∀ (S : Finset (ForallDCond K d)), (↑S : Set _) ⊆ T →
        ∃ σ₀ : K → Hs, ∀ c ∈ S, c.Realized vHs tHs σ₀ := by
      intro S hST
      let L : List (ForallDCond K d) := S.toList
      have hLT : ∀ c ∈ L, c.Realized vK tK id := fun c hc => hST ((Finset.mem_toList).mp hc)
      -- Collect all finitely many distinct parameter elements of `K` appearing in `L`
      let paramFinset : Finset K :=
        S.biUnion fun c => Finset.univ.image c.params
      let M : ℕ := paramFinset.card
      let e : Fin M ≃ paramFinset := (Fintype.equivFinOfCardEq (Fintype.card_coe paramFinset)).symm
      let Y : Fin M → K := fun i => (e i).1
      -- For every `c ∈ S`, map each `i : Fin c.m` to its index in `Fin M`
      have hidx : ∀ c ∈ S, ∀ i : Fin c.m, ∃ j : Fin M, Y j = c.params i := by
        intro c hc i
        have hmem : c.params i ∈ paramFinset :=
          Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        refine ⟨e.symm ⟨c.params i, hmem⟩, ?_⟩
        simp [Y]
      let idxOf (c : ForallDCond K d) (hc : c ∈ S) (i : Fin c.m) : Fin M :=
        Classical.choose (hidx c hc i)
      have hidxOf : ∀ c (hc : c ∈ S) i, Y (idxOf c hc i) = c.params i :=
        fun c hc i => Classical.choose_spec (hidx c hc i)
      -- Fold the list `L` into a SINGLE `ValQFFormula M d` conjunction!
      let conjList : ∀ (l : List (ForallDCond K d)), (∀ c ∈ l, c ∈ S) → ValQFFormula M d :=
        fun l => List.recOn l (fun _ => ValQFFormula.top)
          (fun c rest ih hsub =>
            (c.formula.reindexY (idxOf c (hsub c List.mem_cons_self))).and
              (ih fun c' hc' => hsub c' (List.mem_cons_of_mem c hc')))
      have hconj_eval : ∀ {F : Type u} [Field F] {ΓF : Type v} [LinearOrderedCommGroupWithZero ΓF]
          (vF : Valuation F ΓF) (tF : F) (yF : Fin M → F) (x : Fin d → F)
          (l : List (ForallDCond K d)) (hsub : ∀ c ∈ l, c ∈ S),
          (conjList l hsub).eval vF tF yF x ↔
            ∀ c (hc : c ∈ l), c.formula.eval vF tF (yF ∘ idxOf c (hsub c hc)) x := by
        intro F _ ΓF _ vF tF yF x l
        induction l with
        | nil =>
          intro _
          simp [conjList]
        | cons c rest ih =>
          intro hsub
          simp only [conjList, ValQFFormula.eval_and, ValQFFormula.eval_reindexY, ih]
          constructor
          · rintro ⟨hc, hrest⟩ c' hc'
            rcases List.mem_cons.mp hc' with rfl | hmem
            · exact hc
            · exact hrest c' hmem
          · intro hall
            exact ⟨hall c List.mem_cons_self, fun c' hc' => hall c' (List.mem_cons_of_mem c hc')⟩
      have hLsub : ∀ c ∈ L, c ∈ S := fun c hc => Finset.mem_toList.mp hc
      let Φ : ValQFFormula M d := conjList L hLsub
      have hK_sat : ∃ y : Fin M → K, ∀ x : Fin d → K, Φ.eval vK tK y x := by
        refine ⟨Y, fun x => (hconj_eval vK tK Y x L hLsub).mpr fun c hc => ?_⟩
        have hcomp : Y ∘ idxOf c (hLsub c hc) = id ∘ c.params := by
          ext i; exact hidxOf c (hLsub c hc) i
        rw [hcomp]
        exact hLT c hc x
      have hHs_sat : ∃ y : Fin M → Hs, ∀ x : Fin d → Hs, Φ.eval vHs tHs y x :=
        (hElem M Φ).mp ((hEquiv M Φ).mp hK_sat)
      obtain ⟨yHs, hyHs⟩ := hHs_sat
      let σ₀ : K → Hs := fun a =>
        if ha : a ∈ paramFinset then yHs (e.symm ⟨a, ha⟩) else 0
      refine ⟨σ₀, fun c hc x => ?_⟩
      have hreal := (hconj_eval vHs tHs yHs x L hLsub).mp (hyHs x) c (Finset.mem_toList.mpr hc)
      have hcomp : σ₀ ∘ c.params = yHs ∘ idxOf c hc := by
        ext i
        have hmem : c.params i ∈ paramFinset :=
          Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        have heq : Y (idxOf c hc i) = c.params i := hidxOf c hc i
        have hidx_eq : idxOf c hc i = e.symm ⟨c.params i, hmem⟩ := by
          apply e.injective
          apply Subtype.ext
          simpa [Y] using heq
        simp only [Function.comp_apply, σ₀, hmem, ↓reduceDIte, hidx_eq]
      rwa [hcomp]
    -- Apply saturation of `Hs` to realize the entire `∀_d`-diagram `T`!
    obtain ⟨σ_fun, hσ_real⟩ := hSat T hFinSat
    -- Extract the ring homomorphism `σ : K →+* Hs`, `σ tK = tHs`, `vHs (σ a) ≤ 1 ↔ vK a ≤ 1`,
    -- and `σ(K) ≺_{∃_d} Hs` directly from `hσ_real`!
    have hσ_one : σ_fun 1 = 1 := by
      let c : ForallDCond K d :=
        ⟨1, fun _ => 1, ValQFFormula.eq (MvPolynomial.X (Sum.inl 0) - 1)⟩
      have hcT : c ∈ T := fun x => by
        change ValQFFormula.evalPoly tK (id ∘ fun _ => (1 : K)) x
          (MvPolynomial.X (Sum.inl 0) - 1) = 0
        simp [ValQFFormula.evalPoly]
      have hr := hσ_real c hcT (fun _ => 0)
      change ValQFFormula.evalPoly tHs (σ_fun ∘ fun _ => (1 : K)) (fun _ => 0)
        (MvPolynomial.X (Sum.inl 0) - 1) = 0 at hr
      rw [ValQFFormula.evalPoly, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X,
        MvPolynomial.eval₂_one, Sum.elim_inl, Function.comp_apply, sub_eq_zero] at hr
      exact hr
    have hσ_zero : σ_fun 0 = 0 := by
      let c : ForallDCond K d :=
        ⟨1, fun _ => 0, ValQFFormula.eq (MvPolynomial.X (Sum.inl 0))⟩
      have hcT : c ∈ T := fun x => by
        change ValQFFormula.evalPoly tK (id ∘ fun _ => (0 : K)) x
          (MvPolynomial.X (Sum.inl 0)) = 0
        simp [ValQFFormula.evalPoly]
      have hr := hσ_real c hcT (fun _ => 0)
      change ValQFFormula.evalPoly tHs (σ_fun ∘ fun _ => (0 : K)) (fun _ => 0)
        (MvPolynomial.X (Sum.inl 0)) = 0 at hr
      simpa [ValQFFormula.evalPoly] using hr
    have hσ_add : ∀ a b : K, σ_fun (a + b) = σ_fun a + σ_fun b := by
      intro a b
      let c : ForallDCond K d :=
        ⟨3, ![a, b, a + b],
          ValQFFormula.eq (MvPolynomial.X (Sum.inl 2) -
            (MvPolynomial.X (Sum.inl 0) + MvPolynomial.X (Sum.inl 1)))⟩
      have hcT : c ∈ T := fun x => by
        change ValQFFormula.evalPoly tK (id ∘ ![a, b, a + b]) x _ = 0
        simp [ValQFFormula.evalPoly]
      have hr := hσ_real c hcT (fun _ => 0)
      change ValQFFormula.evalPoly tHs (σ_fun ∘ ![a, b, a + b]) (fun _ => 0) _ = 0 at hr
      rw [ValQFFormula.evalPoly, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_add,
        MvPolynomial.eval₂_X, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X] at hr
      simpa [sub_eq_zero] using hr
    have hσ_mul : ∀ a b : K, σ_fun (a * b) = σ_fun a * σ_fun b := by
      intro a b
      let c : ForallDCond K d :=
        ⟨3, ![a, b, a * b],
          ValQFFormula.eq (MvPolynomial.X (Sum.inl 2) -
            (MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inl 1)))⟩
      have hcT : c ∈ T := fun x => by
        change ValQFFormula.evalPoly tK (id ∘ ![a, b, a * b]) x _ = 0
        simp [ValQFFormula.evalPoly]
      have hr := hσ_real c hcT (fun _ => 0)
      change ValQFFormula.evalPoly tHs (σ_fun ∘ ![a, b, a * b]) (fun _ => 0) _ = 0 at hr
      rw [ValQFFormula.evalPoly, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_X, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X] at hr
      simpa [sub_eq_zero] using hr
    let σ : K →+* Hs :=
      { toFun := σ_fun
        map_one' := hσ_one
        map_mul' := hσ_mul
        map_zero' := hσ_zero
        map_add' := hσ_add }
    have hσt : σ tK = tHs := by
      let c : ForallDCond K d :=
        ⟨1, fun _ => tK, ValQFFormula.eq (MvPolynomial.X (Sum.inl 0) - MvPolynomial.C Polynomial.X)⟩
      have hcT : c ∈ T := fun x => by
        change ValQFFormula.evalPoly tK (id ∘ fun _ => tK) x _ = 0
        simp [ValQFFormula.evalPoly]
      have hr := hσ_real c hcT (fun _ => 0)
      change ValQFFormula.evalPoly tHs (σ_fun ∘ fun _ => tK) (fun _ => 0) _ = 0 at hr
      rw [ValQFFormula.evalPoly, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X,
        MvPolynomial.eval₂_C] at hr
      simpa [σ, sub_eq_zero] using hr
    have hσO : ∀ a : K, vHs (σ a) ≤ 1 ↔ vK a ≤ 1 := by
      intro a
      constructor
      · intro hle
        by_contra hnot
        let c : ForallDCond K d :=
          ⟨1, fun _ => a, (ValQFFormula.valLe (MvPolynomial.X (Sum.inl 0)) 1).not⟩
        have hcT : c ∈ T := fun x h => by
          simp only [c, ValQFFormula.eval, ValQFFormula.evalPoly, MvPolynomial.eval₂_X,
            MvPolynomial.eval₂_one, Sum.elim_inl, Function.comp_apply, id_eq, Valuation.map_one] at h
          exact hnot h
        have hr := hσ_real c hcT (fun _ => 0)
        apply hr
        change vHs (ValQFFormula.evalPoly tHs (σ_fun ∘ fun _ => a) (fun _ => 0)
          (MvPolynomial.X (Sum.inl 0))) ≤
          vHs (ValQFFormula.evalPoly tHs (σ_fun ∘ fun _ => a) (fun _ => 0) 1)
        simpa [σ, ValQFFormula.evalPoly] using hle
      · intro hle
        let c : ForallDCond K d :=
          ⟨1, fun _ => a, ValQFFormula.valLe (MvPolynomial.X (Sum.inl 0)) 1⟩
        have hcT : c ∈ T := fun x => by
          change vK (ValQFFormula.evalPoly tK (id ∘ fun _ => a) x (MvPolynomial.X (Sum.inl 0))) ≤
            vK (ValQFFormula.evalPoly tK (id ∘ fun _ => a) x 1)
          simpa [ValQFFormula.evalPoly] using hle
        have hr := hσ_real c hcT (fun _ => 0)
        change vHs (ValQFFormula.evalPoly tHs (σ_fun ∘ fun _ => a) (fun _ => 0)
          (MvPolynomial.X (Sum.inl 0))) ≤
          vHs (ValQFFormula.evalPoly tHs (σ_fun ∘ fun _ => a) (fun _ => 0) 1) at hr
        simpa [σ, ValQFFormula.evalPoly] using hr
    refine ⟨σ, hσt, hσO, fun m φ y ⟨xHs, hxHs⟩ => ?_⟩
    by_contra hnot
    let c : ForallDCond K d := ⟨m, y, φ.not⟩
    have hcT : c ∈ T := fun xK hxK => hnot ⟨xK, hxK⟩
    exact hσ_real c hcT xHs hxHs
  · rintro ⟨σ, _, _, hσ_ec⟩ m φ
    constructor
    · exact exists_forall_downward_of_sigma_ec vH vK vHs tH tK tHs
        (fun m' φ' => (hElem m' φ').mpr) σ hσ_ec φ
    · intro hH
      refine exists_forall_upward_of_ec ι (R := fun y x => φ.eval vK tK y x) ?_ ?_
      · intro y ⟨xK, hxK⟩
        obtain ⟨xH, hxH⟩ := hH_ec_K m φ.not y ⟨xK, hxK⟩
        refine ⟨xH, fun h => hxH ?_⟩
        exact (ValQFFormula.eval_map_of_valEmb vH vK ι hιt hιO y xH φ).mp h
      · obtain ⟨y, hy⟩ := hH
        refine ⟨y, fun xH => (ValQFFormula.eval_map_of_valEmb vH vK ι hιt hιO y xH φ).mpr (hy xH)⟩

end Sigma2SaturationEquivalence

/-! ## Section 4: Regularity of $H^*/K_0$ & Collapse of Finite-Christol-Rank $\lambda$-Subfields -/

section RegularityAndChristolCollapse

variable {M : Type u} [Field M] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]

/-- **Separability & Linear Disjointness of $H^*/K_0$ from Cartier Orthogonality:**
If $K_0 \le M$ is a char-$p$ subfield with $p$-basis $\{t\}$ ($K_0 = \sum_{j < p} K_0^p t^j$) and
Cartier orthogonality holds in $(M, v)$, then $\{1, t, \dots, t^{p-1}\}$ stays linearly independent
over $M^p$, and $K_0 \cap M^p = K_0^p$ (so $M/K_0$ has zero nontrivial purely inseparable subextensions;
combined with `FerociousAKE.relAlgClosed_coeffField_of_resMap_surj`, $M/K_0$ is regular!). -/
theorem separable_and_no_purely_insep_of_cartier (v : Valuation M Γ₀) (p : ℕ) [hp : Fact p.Prime]
    [CharP M p] {t : M} (ht_ne : v t ≠ 0)
    (hcoset : ∀ (i j : Fin p) (a b : M), a ≠ 0 → b ≠ 0 →
      v a ^ p * v t ^ (i : ℕ) = v b ^ p * v t ^ (j : ℕ) → i = j)
    (K₀ : Subfield M)
    (hK0_cartier : ∀ a ∈ K₀, ∃ c : Fin p → K₀, a = ∑ i : Fin p, (c i : M) ^ p * t ^ (i : ℕ)) :
    (∀ c : Fin p → M, ∑ i : Fin p, c i ^ p * t ^ (i : ℕ) = 0 → ∀ i : Fin p, c i = 0) ∧
    (∀ b : M, b ^ p ∈ K₀ → b ∈ K₀) := by
  have hlin : ∀ c : Fin p → M, ∑ i : Fin p, c i ^ p * t ^ (i : ℕ) = 0 → ∀ i : Fin p, c i = 0 := by
    intro c hc
    have h0 : ∑ i : Fin p, c i ^ p * t ^ (i : ℕ) = ∑ i : Fin p, (0 : M) ^ p * t ^ (i : ℕ) := by
      rw [hc]
      symm
      exact Finset.sum_eq_zero fun i _ => by rw [zero_pow hp.out.ne_zero, zero_mul]
    have heq := cartier_unique v p ht_ne hcoset h0
    intro i
    exact congrFun heq i
  refine ⟨hlin, fun b hb => ?_⟩
  obtain ⟨c, hc⟩ := hK0_cartier (b ^ p) hb
  let d : Fin p → M := fun i =>
    if i.1 = 0 then (c i : M) - b else (c i : M)
  have hsum0 : ∑ i : Fin p, d i ^ p * t ^ (i : ℕ) = 0 := by
    have hsplit : ∀ i : Fin p, d i ^ p * t ^ (i : ℕ) =
        (c i : M) ^ p * t ^ (i : ℕ) - (if i.1 = 0 then b ^ p else 0) := by
      intro i
      by_cases hi : i.1 = 0
      · simp only [d, hi, ↓reduceIte, pow_zero, mul_one, sub_pow_char]
      · simp only [d, hi, ↓reduceIte, sub_zero]
    simp only [hsplit, Finset.sum_sub_distrib]
    have hsingle : ∑ i : Fin p, (if i.1 = 0 then b ^ p else (0 : M)) = b ^ p := by
      rw [Finset.sum_eq_single ⟨0, hp.out.pos⟩]
      · simp
      · intro i _ hi
        have hne : i.1 ≠ 0 := fun h0 => hi (Fin.ext h0)
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hsingle, ← hc, sub_self]
  have hd0 := hlin d hsum0 ⟨0, hp.out.pos⟩
  simp only [d, ↓reduceIte, sub_eq_zero] at hd0
  rw [← hd0]
  exact (c ⟨0, hp.out.pos⟩).2

/-- **Coarse Cartier Maximum Valuation Property (`stdCoarsen` bridge):**
Under the standard coarsening `w = stdCoarsen v`, every Cartier expansion
$x = \sum_{j < p} c_j^p t^j$ satisfies $\exists j,\; w(x) = w(c_j)^p$ (since $w(t) = 1$). -/
theorem stdCoarsen_cartier_exists_max (v : Valuation M Γ₀) (p : ℕ) [hp : Fact p.Prime]
    {t : M} (ht_ne : v t ≠ 0) (ht_lt : Units.mk0 (v t) ht_ne < 1)
    (hγ_max : ∀ γ : ValGroup Γ₀, γ < 1 → γ ≤ Units.mk0 (v t) ht_ne)
    (hcoset : ∀ (i j : Fin p) (a b : M), a ≠ 0 → b ≠ 0 →
      v a ^ p * v t ^ (i : ℕ) = v b ^ p * v t ^ (j : ℕ) → i = j)
    (c : Fin p → M) :
    let w := stdCoarsen v ht_ne ht_lt hγ_max
    ∃ j : Fin p, w (∑ i : Fin p, c i ^ p * t ^ (i : ℕ)) = w (c j) ^ p := by
  intro w
  obtain ⟨j, hj⟩ := val_cartier_eq_exists_max v p hcoset c
  refine ⟨j, ?_⟩
  change coarseValMap _ _ (v (∑ i : Fin p, c i ^ p * t ^ (i : ℕ))) = _
  rw [hj, map_mul, map_pow, map_pow]
  have hwt : coarseValMap (Subgroup.zpowers (Units.mk0 (v t) ht_ne))
      (zpowers_uniformizer_convex ht_lt hγ_max) (v t) = 1 :=
    stdCoarsen_uniformizer_eq_one v ht_ne ht_lt hγ_max
  rw [hwt, one_pow, mul_one]
  rfl

private lemma lt_of_pow_eq_of_lt_one {γ δ : Γ₀} {p : ℕ} (hp : 2 ≤ p)
    (hγ0 : γ ≠ 0) (hγ1 : γ < 1) (hpow : δ ^ p = γ) :
    γ < δ ∧ δ < 1 := by
  have hδ0 : δ ≠ 0 := fun h0 => hγ0 (by rw [← hpow, h0, zero_pow (by omega)])
  have hδ1 : δ < 1 := by
    by_contra hge
    push Not at hge
    have : (1 : Γ₀) ≤ δ ^ p := one_le_pow₀ hge
    rw [hpow] at this
    exact not_lt_of_ge this hγ1
  refine ⟨?_, hδ1⟩
  rw [← hpow]
  exact pow_lt_self_of_lt_one_of_two_le hδ0 hδ1 hp

private lemma gt_of_pow_eq_of_one_lt {γ δ : Γ₀} {p : ℕ} (hp : 2 ≤ p)
    (hγ1 : 1 < γ) (hpow : δ ^ p = γ) :
    1 < δ ∧ δ < γ := by
  have hδ1 : 1 < δ := by
    by_contra hle
    push Not at hle
    have : δ ^ p ≤ 1 := pow_le_one' hle p
    rw [hpow] at this
    exact not_lt_of_ge this hγ1
  refine ⟨hδ1, ?_⟩
  rw [← hpow]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hp
  rw [hk, pow_add, pow_two, mul_assoc]
  have hpos : 0 < δ := zero_lt_one.trans hδ1
  have h1 : 1 < δ * δ ^ k := by
    calc (1 : Γ₀) < δ := hδ1
      _ = δ * 1 := (mul_one _).symm
      _ ≤ δ * δ ^ k := mul_le_mul_of_nonneg_left (one_le_pow₀ hδ1.le) zero_le
  calc δ = δ * 1 := (mul_one _).symm
    _ < δ * (δ * δ ^ k) := mul_lt_mul_of_pos_left h1 hpos

/-- **Probe 4B(a) Headline Theorem — Collapse of Finite-Christol-Rank $\lambda$-Subfields to $K_0$:**
Let $(M, w)$ be a char-$p$ valued field with Cartier operators $\lambda_0, \dots, \lambda_{p-1}$
satisfying $\exists j,\; w(x) = w(\lambda_j(x))^p$, and let $K_0 \le M$ be a $\lambda$-closed
coefficient field ($w$ trivial on $K_0$, $\mathrm{res}_w(K_0) = k_w$).
Then for EVERY $x \in M \setminus K_0$, there exists an infinite Cartier branch
$b_0 = x,\; b_{k+1} = \lambda_{d_k}(b_k)$ whose elements are **strictly $K_0$-linearly independent**
(in particular, $x$ has **INFINITE $K_0$-linear Christol rank**!).
Contrapositively: **finite $K_0$-linear Christol rank collapses completely to $K_0$ itself**,
preventing any finite-Christol-rank partial REL back-and-forth beyond $K_0$. -/
theorem finite_cartier_rank_collapses_to_coeffField
    (w : Valuation M Γ₀) (p : ℕ) [hp : Fact p.Prime]
    (K₀ : Subfield M)
    (htriv : ∀ a ∈ K₀, a ≠ 0 → w a = 1)
    (hsurj : ∀ x : M, w x ≤ 1 → ∃ c ∈ K₀, w (x - c) < 1)
    (lam : Fin p → M → M)
    (hadd : ∀ j x y, lam j (x + y) = lam j x + lam j y)
    (hK0 : ∀ j c, c ∈ K₀ → lam j c ∈ K₀)
    (hmax : ∀ x : M, ∃ j : Fin p, w x = w (lam j x) ^ p)
    {x : M} (hx : x ∉ K₀) :
    ∃ (d : ℕ → Fin p) (b : ℕ → M),
      b 0 = x ∧
      (∀ k : ℕ, b (k + 1) = lam (d k) (b k)) ∧
      (∀ (s : Finset ℕ) (α : ℕ → K₀),
        (∑ k ∈ s, (α k : M) * b k = 0) → ∀ k ∈ s, α k = 0) := by
  classical
  have hp2 : 2 ≤ p := hp.out.two_le
  -- Helper: valuation of a finite sum with a unique strictly maximal term
  have hsum_strict_max : ∀ (s : Finset ℕ) (f : ℕ → M) (k₀ : ℕ), k₀ ∈ s →
      (∀ k ∈ s, k ≠ k₀ → w (f k) < w (f k₀)) → w (∑ k ∈ s, f k) = w (f k₀) := by
    intro s f k₀ hk₀ hlt
    have hsplit : ∑ k ∈ s, f k = f k₀ + ∑ k ∈ s.erase k₀, f k :=
      (Finset.add_sum_erase s f hk₀).symm
    by_cases hemp : s.erase k₀ = ∅
    · rw [hsplit, hemp, Finset.sum_empty, add_zero]
    · obtain ⟨k₁, hk₁⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hpos' : 0 < w (f k₀) :=
        lt_of_le_of_lt zero_le (hlt k₁ (Finset.mem_of_mem_erase hk₁) (Finset.ne_of_mem_erase hk₁))
      have hrest : w (∑ k ∈ s.erase k₀, f k) < w (f k₀) := by
        refine HigherRV.val_finset_sum_lt w (s.erase k₀) f hpos' fun k hk => ?_
        exact hlt k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk)
      rw [hsplit, w.map_add_of_distinct_val hrest.ne', max_eq_left hrest.le]
  rcases le_or_gt (w x) 1 with hle | hgt
  · -- Case 1: `w x ≤ 1`, subtract residue `c ∈ K₀` so `ε = x - c` has `0 < w ε < 1`
    obtain ⟨c₀, hc₀K0, hε_lt⟩ := hsurj x hle
    let ε₀ : M := x - c₀
    have hε₀_ne : ε₀ ≠ 0 := fun h0 => hx (by rw [sub_eq_zero.mp h0]; exact hc₀K0)
    have hε₀_val_ne : w ε₀ ≠ 0 := (Valuation.ne_zero_iff w).mpr hε₀_ne
    -- Build branch `(d k, ε k, c k)` inductively following maximal valuation of `ε k`
    let step : M → Fin p := fun z => Classical.choose (hmax z)
    let ε : ℕ → M := Nat.rec ε₀ (fun _ z => lam (step z) z)
    let d : ℕ → Fin p := fun k => step (ε k)
    let c : ℕ → M := Nat.rec c₀ (fun k z => lam (d k) z)
    let b : ℕ → M := fun k => c k + ε k
    have hc_mem : ∀ k : ℕ, c k ∈ K₀ := by
      intro k
      induction k with
      | zero => exact hc₀K0
      | succ k ih => exact hK0 (d k) (c k) ih
    have hb0 : b 0 = x := by simp [b, c, ε, ε₀]
    have hb_step : ∀ k : ℕ, b (k + 1) = lam (d k) (b k) := fun k => by
      simp [b, c, ε, d, hadd]
    have hε_step : ∀ k : ℕ, w (ε k) = w (ε (k + 1)) ^ p := fun k =>
      Classical.choose_spec (hmax (ε k))
    have hε_prop : ∀ k : ℕ, w (ε k) ≠ 0 ∧ w (ε k) < 1 ∧ w (ε k) < w (ε (k + 1)) := by
      intro k
      induction k with
      | zero =>
        have hlt := lt_of_pow_eq_of_lt_one hp2 hε₀_val_ne hε_lt (hε_step 0).symm
        exact ⟨hε₀_val_ne, hε_lt, hlt.1⟩
      | succ k ih =>
        have h1 : w (ε (k + 1)) ≠ 0 := fun h0 =>
          ih.1 (by rw [hε_step k, h0, zero_pow hp.out.ne_zero])
        have h2 : w (ε (k + 1)) < 1 :=
          (lt_of_pow_eq_of_lt_one hp2 ih.1 ih.2.1 (hε_step k).symm).2
        have h3 := (lt_of_pow_eq_of_lt_one hp2 h1 h2 (hε_step (k + 1)).symm).1
        exact ⟨h1, h2, h3⟩
    have hε_strictMono : StrictMono (fun k => w (ε k)) :=
      strictMono_nat_of_lt_succ fun k => (hε_prop k).2.2
    refine ⟨d, b, hb0, hb_step, fun s α hsum => ?_⟩
    by_contra hnot
    push Not at hnot
    let s' := s.filter fun k => α k ≠ 0
    have hs'_ne : s'.Nonempty := by
      obtain ⟨k, hk, hα⟩ := hnot
      exact ⟨k, Finset.mem_filter.mpr ⟨hk, hα⟩⟩
    let kmax := s'.max' hs'_ne
    have hkmax_mem : kmax ∈ s' := Finset.max'_mem s' hs'_ne
    have hα_max_ne : (α kmax : M) ≠ 0 := by
      have := (Finset.mem_filter.mp hkmax_mem).2
      exact fun h0 => this (Subtype.ext h0)
    -- Separate `∑ α_k ε_k = - ∑ α_k c_k ∈ K₀`
    have hsplit_eq : ∑ k ∈ s', (α k : M) * ε k = -(∑ k ∈ s', (α k : M) * c k) := by
      have hs'_sum : ∑ k ∈ s', (α k : M) * b k = 0 := by
        rw [← hsum]
        refine (Finset.sum_subset (Finset.filter_subset _ s) fun k hks hkn => ?_)
        have h0 : α k = 0 := by
          by_contra hne
          exact hkn (Finset.mem_filter.mpr ⟨hks, hne⟩)
        simp [h0]
      have hadd_sum : ∑ k ∈ s', (α k : M) * b k =
          (∑ k ∈ s', (α k : M) * c k) + (∑ k ∈ s', (α k : M) * ε k) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [b, mul_add]
      rw [hadd_sum] at hs'_sum
      exact eq_neg_of_add_eq_zero_right hs'_sum
    have hrhs_mem : -(∑ k ∈ s', (α k : M) * c k) ∈ K₀ :=
      K₀.neg_mem (K₀.sum_mem fun k _ => K₀.mul_mem (α k).2 (hc_mem k))
    have hval_lhs : w (∑ k ∈ s', (α k : M) * ε k) = w (ε kmax) := by
      have h1 := hsum_strict_max s' (fun k => (α k : M) * ε k) kmax hkmax_mem (fun k hk hne => by
        have hαk : (α k : M) ≠ 0 := fun h0 => (Finset.mem_filter.mp hk).2 (Subtype.ext h0)
        rw [Valuation.map_mul, Valuation.map_mul, htriv _ (α k).2 hαk, htriv _ (α kmax).2 hα_max_ne,
          one_mul, one_mul]
        exact hε_strictMono (lt_of_le_of_ne (Finset.le_max' s' k hk) hne))
      rw [h1, Valuation.map_mul, htriv _ (α kmax).2 hα_max_ne, one_mul]
    rw [hsplit_eq] at hval_lhs
    by_cases hr0 : -(∑ k ∈ s', (α k : M) * c k) = 0
    · rw [hr0, Valuation.map_zero] at hval_lhs
      exact (hε_prop kmax).1 hval_lhs.symm
    · rw [htriv _ hrhs_mem hr0] at hval_lhs
      exact (ne_of_lt (hε_prop kmax).2.1) hval_lhs.symm
  · -- Case 2: `w x > 1`, track strictly decreasing `w (b k) > 1` directly!
    let step : M → Fin p := fun z => Classical.choose (hmax z)
    let b : ℕ → M := Nat.rec x (fun _ z => lam (step z) z)
    let d : ℕ → Fin p := fun k => step (b k)
    have hb_step : ∀ k : ℕ, w (b k) = w (b (k + 1)) ^ p := fun k =>
      Classical.choose_spec (hmax (b k))
    have hb_prop : ∀ k : ℕ, 1 < w (b k) ∧ w (b (k + 1)) < w (b k) := by
      intro k
      induction k with
      | zero =>
        exact ⟨hgt, (gt_of_pow_eq_of_one_lt hp2 hgt (hb_step 0).symm).2⟩
      | succ k ih =>
        have h1 : 1 < w (b (k + 1)) :=
          (gt_of_pow_eq_of_one_lt hp2 ih.1 (hb_step k).symm).1
        exact ⟨h1, (gt_of_pow_eq_of_one_lt hp2 h1 (hb_step (k + 1)).symm).2⟩
    have hb_strictAnti : StrictAnti (fun k => w (b k)) :=
      strictAnti_nat_of_succ_lt fun k => (hb_prop k).2
    refine ⟨d, b, rfl, fun _ => rfl, fun s α hsum => ?_⟩
    by_contra hnot
    push Not at hnot
    let s' := s.filter fun k => α k ≠ 0
    have hs'_ne : s'.Nonempty := by
      obtain ⟨k, hk, hα⟩ := hnot
      exact ⟨k, Finset.mem_filter.mpr ⟨hk, hα⟩⟩
    let kmin := s'.min' hs'_ne
    have hkmin_mem : kmin ∈ s' := Finset.min'_mem s' hs'_ne
    have hα_min_ne : (α kmin : M) ≠ 0 := fun h0 =>
      (Finset.mem_filter.mp hkmin_mem).2 (Subtype.ext h0)
    have hs'_sum : ∑ k ∈ s', (α k : M) * b k = 0 := by
      rw [← hsum]
      refine (Finset.sum_subset (Finset.filter_subset _ s) fun k hks hkn => ?_)
      have h0 : α k = 0 := by
        by_contra hne
        exact hkn (Finset.mem_filter.mpr ⟨hks, hne⟩)
      simp [h0]
    have hval0 : w (∑ k ∈ s', (α k : M) * b k) = w (b kmin) := by
      have h1 := hsum_strict_max s' (fun k => (α k : M) * b k) kmin hkmin_mem (fun k hk hne => by
        have hαk : (α k : M) ≠ 0 := fun h0 => (Finset.mem_filter.mp hk).2 (Subtype.ext h0)
        rw [Valuation.map_mul, Valuation.map_mul, htriv _ (α k).2 hαk, htriv _ (α kmin).2 hα_min_ne,
          one_mul, one_mul]
        exact hb_strictAnti (lt_of_le_of_ne (Finset.min'_le s' k hk) hne.symm))
      rw [h1, Valuation.map_mul, htriv _ (α kmin).2 hα_min_ne, one_mul]
    rw [hs'_sum, Valuation.map_zero] at hval0
    exact (zero_lt_one.trans (hb_prop kmin).1).ne hval0

end RegularityAndChristolCollapse

/-! ## Section 5: Lean-Verified $d = 1$ Local Uniformization, Pop's Largeness, $\exists\forall_{d=1}$ Transfer & Krasner Barrier -/

section DimOneLocalUniformization

/-! ### 5A. Discreteness of $w_F$ on $\operatorname{trdeg}_{K_0} F \le 1$, $\pi$-adic Laurent Embedding, and Char-$p$ Separability -/

section DimOneValuationAndEmbedding

variable {K₀ : Type u} [Field K₀] {F : Type u} [Field F] [Algebra K₀ F]
variable {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]

private lemma val_pow_lt_of_lt_one {γ : Γ₀} (hγ0 : γ ≠ 0) (hγ1 : γ < 1) {a b : ℕ} (hab : a < b) :
    γ ^ b < γ ^ a := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
  have hpow : γ ^ b = γ ^ a * γ ^ (d + 1) := by
    rw [← pow_add, show a + (d + 1) = b by omega]
  rw [hpow]
  have hd_lt : ∀ k : ℕ, γ ^ (k + 1) < 1 := by
    intro k
    induction k with
    | zero => simpa using hγ1
    | succ k ih =>
      rw [pow_succ]
      calc γ ^ (k + 1) * γ ≤ 1 * γ := mul_le_mul_of_nonneg_right ih.le zero_le
        _ = γ := one_mul _
        _ < 1 := hγ1
  calc γ ^ a * γ ^ (d + 1) < γ ^ a * 1 :=
        mul_lt_mul_of_pos_left (hd_lt d) (pow_pos (zero_lt_iff.mpr hγ0) a)
    _ = γ ^ a := mul_one _

/-- If `w` is trivial on `K₀` and `0 < w u < 1`, then for every nonzero `f : Polynomial K₀`,
`w (aeval u f) = w u ^ f.natTrailingDegree`. -/
theorem val_aeval_poly_eq_pow_trailing (w : Valuation F Γ₀)
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1)
    {u : F} (hu_ne : w u ≠ 0) (hu_lt : w u < 1)
    {f : Polynomial K₀} (hf : f ≠ 0) :
    w (Polynomial.aeval u f) = w u ^ f.natTrailingDegree := by
  let k := f.natTrailingDegree
  have hk_ne : f.coeff k ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hf
  have hlead : w (algebraMap K₀ F (f.coeff k) * u ^ k) = w u ^ k := by
    rw [Valuation.map_mul, Valuation.map_pow, htriv _ hk_ne, one_mul]
  have hsplit : Polynomial.aeval u f =
      algebraMap K₀ F (f.coeff k) * u ^ k +
        ∑ i ∈ f.support.erase k, algebraMap K₀ F (f.coeff i) * u ^ i := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    exact (Finset.add_sum_erase _ _ (Polynomial.mem_support_iff.mpr hk_ne)).symm
  have hpos : 0 < w u ^ k := pow_pos (zero_lt_iff.mpr hu_ne) k
  have hrest : w (∑ i ∈ f.support.erase k, algebraMap K₀ F (f.coeff i) * u ^ i) <
      w (algebraMap K₀ F (f.coeff k) * u ^ k) := by
    rw [hlead]
    refine HigherRV.val_finset_sum_lt w _ _ hpos fun i hi => ?_
    have hi_mem := Finset.mem_of_mem_erase hi
    have hi_ne := Finset.ne_of_mem_erase hi
    have hi_gt : k < i := lt_of_le_of_ne
      (Polynomial.natTrailingDegree_le_of_ne_zero (Polynomial.mem_support_iff.mp hi_mem)) hi_ne.symm
    rw [Valuation.map_mul, Valuation.map_pow, htriv _ (Polynomial.mem_support_iff.mp hi_mem), one_mul]
    exact val_pow_lt_of_lt_one hu_ne hu_lt hi_gt
  rw [hsplit, w.map_add_of_distinct_val hrest.ne', max_eq_left hrest.le, hlead]

/-- Every element `u : F` with `0 < w u < 1` over a trivially valued base field `K₀` is
transcendental over `K₀`. -/
theorem transcendental_of_val_lt_one_trivial_base (w : Valuation F Γ₀)
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1)
    {u : F} (hu_ne : w u ≠ 0) (hu_lt : w u < 1) :
    Transcendental K₀ u := by
  intro ⟨f, hf0, hfu⟩
  have hv := val_aeval_poly_eq_pow_trailing w htriv hu_ne hu_lt hf0
  rw [hfu, Valuation.map_zero] at hv
  exact pow_ne_zero f.natTrailingDegree hu_ne hv.symm

/-- Every nonzero element of `K₀(u)` has valuation in `⟨w u⟩` (`Subgroup.zpowers`). -/
theorem val_mem_zpowers_of_mem_adjoin_single (w : Valuation F Γ₀)
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1)
    {u : F} (hu_ne : w u ≠ 0) (hu_lt : w u < 1)
    {y : F} (hy_mem : y ∈ IntermediateField.adjoin K₀ ({u} : Set F)) (hy0 : y ≠ 0) :
    Units.mk0 (w y) ((Valuation.ne_zero_iff w).mpr hy0) ∈
      Subgroup.zpowers (Units.mk0 (w u) hu_ne) := by
  let g : ValGroup Γ₀ := Units.mk0 (w u) hu_ne
  let R : IntermediateField K₀ F :=
    { carrier := { z : F | ∃ p q : Polynomial K₀, q ≠ 0 ∧ Polynomial.aeval u q * z = Polynomial.aeval u p }
      mul_mem' := by
        rintro a b ⟨p₁, q₁, hq₁, eq₁⟩ ⟨p₂, q₂, hq₂, eq₂⟩
        refine ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
        rw [map_mul, map_mul]
        calc Polynomial.aeval u q₁ * Polynomial.aeval u q₂ * (a * b)
            = (Polynomial.aeval u q₁ * a) * (Polynomial.aeval u q₂ * b) := by ring
          _ = Polynomial.aeval u p₁ * Polynomial.aeval u p₂ := by rw [eq₁, eq₂]
      add_mem' := by
        rintro a b ⟨p₁, q₁, hq₁, eq₁⟩ ⟨p₂, q₂, hq₂, eq₂⟩
        refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul]
        calc Polynomial.aeval u q₁ * Polynomial.aeval u q₂ * (a + b)
            = (Polynomial.aeval u q₁ * a) * Polynomial.aeval u q₂ +
              (Polynomial.aeval u q₂ * b) * Polynomial.aeval u q₁ := by ring
          _ = Polynomial.aeval u p₁ * Polynomial.aeval u q₂ +
              Polynomial.aeval u p₂ * Polynomial.aeval u q₁ := by rw [eq₁, eq₂]
      inv_mem' := by
        rintro a ⟨p, q, hq, eq1⟩
        by_cases hp : p = 0
        · subst hp
          have hqne : Polynomial.aeval u q ≠ 0 :=
            fun h0 => transcendental_of_val_lt_one_trivial_base w htriv hu_ne hu_lt ⟨q, hq, h0⟩
          have ha0 : a = 0 := (mul_eq_zero.mp (eq1.trans (map_zero _))).resolve_left hqne
          subst ha0
          refine ⟨0, 1, one_ne_zero, by simp⟩
        · have hpne : Polynomial.aeval u p ≠ 0 :=
            fun h0 => transcendental_of_val_lt_one_trivial_base w htriv hu_ne hu_lt ⟨p, hp, h0⟩
          have ha0 : a ≠ 0 := fun h0 => hpne (by rw [← eq1, h0, mul_zero])
          refine ⟨q, p, hp, ?_⟩
          rw [← eq1, mul_assoc, mul_inv_cancel₀ ha0, mul_one]
      algebraMap_mem' := fun c => ⟨Polynomial.C c, 1, one_ne_zero, by simp⟩ }
  have hle : IntermediateField.adjoin K₀ ({u} : Set F) ≤ R := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ rfl
    exact ⟨Polynomial.X, 1, one_ne_zero, by simp⟩
  obtain ⟨p, q, hq0, heq⟩ := hle hy_mem
  have hq_ne : Polynomial.aeval u q ≠ 0 :=
    fun h0 => transcendental_of_val_lt_one_trivial_base w htriv hu_ne hu_lt ⟨q, hq0, h0⟩
  have hp0 : p ≠ 0 := fun h0 => by
    rw [h0, map_zero] at heq
    exact hy0 ((mul_eq_zero.mp heq).resolve_left hq_ne)
  have hval_p := val_aeval_poly_eq_pow_trailing w htriv hu_ne hu_lt hp0
  have hval_q := val_aeval_poly_eq_pow_trailing w htriv hu_ne hu_lt hq0
  have hval_eq := congrArg w heq
  rw [Valuation.map_mul, hval_p, hval_q] at hval_eq
  refine Subgroup.mem_zpowers_iff.mpr ⟨(p.natTrailingDegree : ℤ) - (q.natTrailingDegree : ℤ), ?_⟩
  ext
  change ((g ^ ((p.natTrailingDegree : ℤ) - (q.natTrailingDegree : ℤ)) : ValGroup Γ₀) : Γ₀) = w y
  rw [zpow_sub, zpow_natCast, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
  change w u ^ p.natTrailingDegree * (w u ^ q.natTrailingDegree)⁻¹ = w y
  rw [← hval_eq, mul_comm (w u ^ q.natTrailingDegree) (w y), mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hu_ne), mul_one]

/-- If `F / K₀` is finitely generated with `trdeg_{K₀} F ≤ 1` and `u : F` is transcendental
over `K₀`, then `F` is finite-dimensional over `K₀(u)`. -/
theorem finiteDimensional_over_adjoin_of_fg_trdeg_le_one
    (hfg : ∃ S : Finset F, IntermediateField.adjoin K₀ (S : Set F) = ⊤)
    (htrdeg : Algebra.trdeg K₀ F ≤ 1)
    {u : F} (hu : Transcendental K₀ u) :
    FiniteDimensional (IntermediateField.adjoin K₀ ({u} : Set F)) F := by
  let E : IntermediateField K₀ F := IntermediateField.adjoin K₀ ({u} : Set F)
  -- Step 1: `1 ≤ trdeg K₀ E` because `{u}` is algebraically independent over `K₀`.
  have hind : AlgebraicIndependent K₀ (fun _ : Unit => (⟨u, IntermediateField.subset_adjoin K₀ _ rfl⟩ : E)) := by
    rw [algebraicIndependent_iff]
    intro p hp
    let toPoly : MvPolynomial Unit K₀ →ₐ[K₀] Polynomial K₀ :=
      MvPolynomial.aeval (fun _ : Unit => Polynomial.X)
    let fromPoly : Polynomial K₀ →ₐ[K₀] MvPolynomial Unit K₀ :=
      Polynomial.aeval (MvPolynomial.X ())
    have hleft : ∀ q : MvPolynomial Unit K₀, fromPoly (toPoly q) = q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c => simp [toPoly, fromPoly]
      | add q₁ q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | mul_X q₁ i ih => cases i; simp [toPoly, fromPoly, map_mul, ih]
    have heval : Polynomial.aeval u (toPoly p) = 0 := by
      have hcomp : ∀ q : MvPolynomial Unit K₀,
          Polynomial.aeval u (toPoly q) =
            (MvPolynomial.aeval (fun _ : Unit => (⟨u, IntermediateField.subset_adjoin K₀ _ rfl⟩ : E)) q : F) := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C c => simp [toPoly]
        | add q₁ q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
        | mul_X q₁ i ih => cases i; simp [toPoly, map_mul, ih]
      rw [hcomp p, hp]; rfl
    have hto0 : toPoly p = 0 := by
      by_contra hne
      exact hu ⟨toPoly p, hne, heval⟩
    rw [← hleft p, hto0, map_zero]
  have h1_le : (1 : Cardinal.{u}) ≤ Algebra.trdeg K₀ E := by
    have h := hind.lift_cardinalMk_le_trdeg
    simpa using h
  -- Step 2: `trdeg K₀ E + trdeg E F = trdeg K₀ F ≤ 1`, hence `trdeg E F = 0`!
  have hadd : Algebra.trdeg K₀ E + Algebra.trdeg E F = Algebra.trdeg K₀ F :=
    trdeg_add_eq K₀ E (A := F)
  have hEF0 : Algebra.trdeg E F = 0 := by
    by_contra hne
    have h1_EF : (1 : Cardinal.{u}) ≤ Algebra.trdeg E F :=
      Cardinal.one_le_iff_ne_zero.mpr hne
    have h2_le : (2 : Cardinal.{u}) ≤ Algebra.trdeg K₀ F := by
      calc (2 : Cardinal.{u}) = 1 + 1 := by norm_num
        _ ≤ Algebra.trdeg K₀ E + Algebra.trdeg E F := add_le_add h1_le h1_EF
        _ = Algebra.trdeg K₀ F := hadd
    have h2_le_1 : (2 : Cardinal.{u}) ≤ 1 := h2_le.trans htrdeg
    exact absurd h2_le_1 (by norm_num)
  have hAlg : Algebra.IsAlgebraic E F := trdeg_eq_zero_iff.mp hEF0
  -- Step 3: `F` is generated over `E` by the finite set `S` of algebraic elements -> finite-dimensional!
  obtain ⟨S, hS⟩ := hfg
  have hEtop : IntermediateField.adjoin E (S : Set F) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ IntermediateField.adjoin K₀ (S : Set F) := by rw [hS]; trivial
    let A : IntermediateField K₀ F := (IntermediateField.adjoin E (S : Set F)).restrictScalars K₀
    have hle : IntermediateField.adjoin K₀ (S : Set F) ≤ A := by
      rw [IntermediateField.adjoin_le_iff]
      intro s hs
      exact IntermediateField.subset_adjoin E (S : Set F) hs
    exact hle hy
  have hfd_adjoin : FiniteDimensional E (IntermediateField.adjoin E (S : Set F)) :=
    IntermediateField.finiteDimensional_adjoin fun s _ =>
      (Algebra.IsAlgebraic.isAlgebraic (R := E) s).isIntegral
  have hequiv : (IntermediateField.adjoin E (S : Set F)) ≃ₗ[E] F :=
    { toFun := fun a => a.1
      invFun := fun b => ⟨b, hEtop.symm ▸ trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.equiv hequiv

/-- **Abhyankar Discreteness in Dimension 1 (`dimOne_val_discrete_or_trivial`):**
Let `F / K₀` be a finitely generated field extension with `trdeg_{K₀} F ≤ 1`, and let `w` be a
valuation on `F` trivial on `K₀` with residue field `K₀`. Then EITHER:
1. `w` is trivial on `F` and `F = K₀` (`∀ x : F, ∃ c : K₀, algebraMap K₀ F c = x`), OR
2. `w` is a **discrete valuation** with a uniformizer `π : F` (`0 < w π < 1`, maximal strictly
   below `1`, and every nonzero `x : F` satisfies `∃ m : ℤ, w x = w π ^ m`)! -/
theorem dimOne_val_discrete_or_trivial (w : Valuation F Γ₀)
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1)
    (hres : ∀ a : F, w a ≤ 1 → ∃ c : K₀, w (a - algebraMap K₀ F c) < 1)
    (hfg : ∃ S : Finset F, IntermediateField.adjoin K₀ (S : Set F) = ⊤)
    (htrdeg : Algebra.trdeg K₀ F ≤ 1) :
    (∀ x : F, ∃ c : K₀, algebraMap K₀ F c = x) ∨
    (∃ (π : F) (hπ0 : w π ≠ 0),
      w π < 1 ∧
      (∀ x : F, w x < 1 → w x ≤ w π) ∧
      (∀ x : F, x ≠ 0 → ∃ m : ℤ, w x = ((Units.mk0 (w π) hπ0) ^ m : ValGroup Γ₀))) := by
  classical
  by_cases htrivF : ∀ x : F, x ≠ 0 → w x = 1
  · left
    intro x
    have hxle : w x ≤ 1 := by
      by_cases hx0 : x = 0
      · subst hx0; simp
      · rw [htrivF x hx0]
    obtain ⟨c, hc⟩ := hres x hxle
    refine ⟨c, ?_⟩
    by_contra hne
    have hsub : x - algebraMap K₀ F c ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    rw [htrivF _ hsub] at hc
    exact lt_irrefl 1 hc
  · right
    push Not at htrivF
    obtain ⟨u₀, hu₀_ne, hu₀_val⟩ := htrivF
    -- Pick `u : F` with `0 < w u < 1` (either `u₀` or `u₀⁻¹`)
    have hu_ex : ∃ u : F, w u ≠ 0 ∧ w u < 1 := by
      rcases lt_or_gt_of_ne hu₀_val with hlt | hgt
      · exact ⟨u₀, (Valuation.ne_zero_iff w).mpr hu₀_ne, hlt⟩
      · exact ⟨u₀⁻¹, (Valuation.ne_zero_iff w).mpr (inv_ne_zero hu₀_ne),
          by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt⟩
    obtain ⟨u, hu_ne, hu_lt⟩ := hu_ex
    let E : IntermediateField K₀ F := IntermediateField.adjoin K₀ ({u} : Set F)
    have hu_trans : Transcendental K₀ u :=
      transcendental_of_val_lt_one_trivial_base w htriv hu_ne hu_lt
    have hfd : FiniteDimensional E F :=
      finiteDimensional_over_adjoin_of_fg_trdeg_le_one hfg htrdeg hu_trans
    let g : ValGroup Γ₀ := Units.mk0 (w u) hu_ne
    have hg_lt : g < 1 := hu_lt
    let H : Subgroup (ValGroup Γ₀) := Subgroup.zpowers g
    let n : ℕ := Module.finrank E F
    have hn_pos : 0 < n := Module.finrank_pos
    have hlin_indep : ∀ (k : ℕ) (v : Fin k → F) (hv0 : ∀ i, v i ≠ 0),
        (∀ i j : Fin k, i ≠ j →
          (Units.mk0 (w (v i)) ((Valuation.ne_zero_iff w).mpr (hv0 i)))⁻¹ *
          (Units.mk0 (w (v j)) ((Valuation.ne_zero_iff w).mpr (hv0 j))) ∉ H) →
        LinearIndependent E v := by
      intro k v hv0 hcoset
      rw [Fintype.linearIndependent_iff]
      intro c hsum
      by_contra hnot
      push Not at hnot
      let s := Finset.univ.filter fun i : Fin k => c i ≠ 0
      have hs_ne : s.Nonempty := by
        obtain ⟨i, hi⟩ := hnot
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      obtain ⟨imax, himax_mem, himax⟩ := Finset.exists_max_image s (fun i => w ((c i : F) * v i)) hs_ne
      have hcmax0 : (c imax : F) ≠ 0 := fun h0 => (Finset.mem_filter.mp himax_mem).2 (Subtype.ext h0)
      have hpos : 0 < w ((c imax : F) * v imax) :=
        zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (mul_ne_zero hcmax0 (hv0 imax)))
      have hstrict : ∀ i ∈ s.erase imax, w ((c i : F) * v i) < w ((c imax : F) * v imax) := by
        intro i hi
        have him := Finset.mem_of_mem_erase hi
        have hine := Finset.ne_of_mem_erase hi
        have hci0 : (c i : F) ≠ 0 := fun h0 => (Finset.mem_filter.mp him).2 (Subtype.ext h0)
        refine lt_of_le_of_ne (himax i him) fun heq => ?_
        have hciH := val_mem_zpowers_of_mem_adjoin_single w htriv hu_ne hu_lt (c i).2 hci0
        have hcmaxH := val_mem_zpowers_of_mem_adjoin_single w htriv hu_ne hu_lt (c imax).2 hcmax0
        have hratio : (Units.mk0 (w (v i)) ((Valuation.ne_zero_iff w).mpr (hv0 i)))⁻¹ *
            (Units.mk0 (w (v imax)) ((Valuation.ne_zero_iff w).mpr (hv0 imax))) =
            Units.mk0 (w (c i : F)) ((Valuation.ne_zero_iff w).mpr hci0) *
            (Units.mk0 (w (c imax : F)) ((Valuation.ne_zero_iff w).mpr hcmax0))⁻¹ := by
          ext
          change (w (v i))⁻¹ * w (v imax) = w (c i : F) * (w (c imax : F))⁻¹
          rw [Valuation.map_mul, Valuation.map_mul] at heq
          have h1 := congrArg (fun z => (w (v i))⁻¹ * z * (w (c imax : F))⁻¹) heq.symm
          have hvi0 : w (v i) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hv0 i)
          have hcm0 : w (c imax : F) ≠ 0 := (Valuation.ne_zero_iff w).mpr hcmax0
          calc (w (v i))⁻¹ * w (v imax)
              = (w (v i))⁻¹ * (w (c imax : F) * w (v imax)) * (w (c imax : F))⁻¹ := by
                rw [mul_assoc, mul_comm (w (c imax : F)) (w (v imax)), mul_assoc,
                  mul_inv_cancel₀ hcm0, mul_one]
            _ = (w (v i))⁻¹ * (w (c i : F) * w (v i)) * (w (c imax : F))⁻¹ := h1
            _ = w (c i : F) * (w (c imax : F))⁻¹ := by
                rw [mul_comm (w (c i : F)) (w (v i)), ← mul_assoc, inv_mul_cancel₀ hvi0, one_mul]
        exact hcoset i imax hine (hratio ▸ H.mul_mem hciH (H.inv_mem hcmaxH))
      have hs_sum : ∑ i ∈ s, (c i : F) * v i = 0 := by
        rw [← hsum]
        refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun i _ hni => ?_
        have h0 : c i = 0 := by
          by_contra hne
          exact hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        simp [h0]
      have hsplit : ∑ i ∈ s, (c i : F) * v i =
          (c imax : F) * v imax + ∑ i ∈ s.erase imax, (c i : F) * v i :=
        (Finset.add_sum_erase s _ himax_mem).symm
      have hrest : w (∑ i ∈ s.erase imax, (c i : F) * v i) < w ((c imax : F) * v imax) :=
        HigherRV.val_finset_sum_lt w _ _ hpos hstrict
      have hval0 : w (∑ i ∈ s, (c i : F) * v i) = w ((c imax : F) * v imax) := by
        rw [hsplit, w.map_add_of_distinct_val hrest.ne', max_eq_left hrest.le]
      rw [hs_sum, Valuation.map_zero] at hval0
      exact hpos.ne hval0
    -- Deduce that `D := n.factorial` sends EVERY `w x` into `H = ⟨g⟩`!
    let D : ℕ := n.factorial
    have hD_pos : 0 < D := Nat.factorial_pos n
    have hD_mem : ∀ (x : F) (hx : x ≠ 0),
        (Units.mk0 (w x) ((Valuation.ne_zero_iff w).mpr hx)) ^ D ∈ H := by
      intro x hx
      let powVec : Fin (n + 1) → F := fun i => x ^ (i : ℕ)
      have hpow0 : ∀ i : Fin (n + 1), powVec i ≠ 0 := fun i => pow_ne_zero _ hx
      have hnot_indep : ¬ LinearIndependent E powVec := by
        intro hind
        have hle := hind.fintype_card_le_finrank
        simp only [Fintype.card_fin] at hle
        omega
      have hex_pair : ∃ i j : Fin (n + 1), i ≠ j ∧
          (Units.mk0 (w (powVec i)) ((Valuation.ne_zero_iff w).mpr (hpow0 i)))⁻¹ *
          (Units.mk0 (w (powVec j)) ((Valuation.ne_zero_iff w).mpr (hpow0 j))) ∈ H := by
        by_contra hall
        push Not at hall
        exact hnot_indep (hlin_indep (n + 1) powVec hpow0 hall)
      obtain ⟨i, j, hne, hijH⟩ := hex_pair
      have hdiff_mem : ∃ d : ℕ, 1 ≤ d ∧ d ≤ n ∧
          (Units.mk0 (w x) ((Valuation.ne_zero_iff w).mpr hx)) ^ d ∈ H := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · refine ⟨j.1 - i.1, by omega, by omega, ?_⟩
          have heq : (Units.mk0 (w x) ((Valuation.ne_zero_iff w).mpr hx)) ^ (j.1 - i.1) =
              (Units.mk0 (w (powVec i)) ((Valuation.ne_zero_iff w).mpr (hpow0 i)))⁻¹ *
              (Units.mk0 (w (powVec j)) ((Valuation.ne_zero_iff w).mpr (hpow0 j))) := by
            ext
            rw [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val]
            change w x ^ (j.1 - i.1) = (w (x ^ i.1))⁻¹ * w (x ^ j.1)
            rw [Valuation.map_pow, Valuation.map_pow,
              show j.1 = i.1 + (j.1 - i.1) by omega, pow_add, ← mul_assoc,
              inv_mul_cancel₀ (pow_ne_zero _ ((Valuation.ne_zero_iff w).mpr hx)), one_mul]
            congr 1; omega
          rw [heq]; exact hijH
        · refine ⟨i.1 - j.1, by omega, by omega, ?_⟩
          have heq : (Units.mk0 (w x) ((Valuation.ne_zero_iff w).mpr hx)) ^ (i.1 - j.1) =
              ((Units.mk0 (w (powVec i)) ((Valuation.ne_zero_iff w).mpr (hpow0 i)))⁻¹ *
              (Units.mk0 (w (powVec j)) ((Valuation.ne_zero_iff w).mpr (hpow0 j))))⁻¹ := by
            ext
            rw [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mul,
              Units.val_inv_eq_inv_val]
            change w x ^ (i.1 - j.1) = ((w (x ^ i.1))⁻¹ * w (x ^ j.1))⁻¹
            rw [mul_inv_rev, inv_inv, Valuation.map_pow, Valuation.map_pow,
              show i.1 = j.1 + (i.1 - j.1) by omega, pow_add, ← mul_assoc,
              inv_mul_cancel₀ (pow_ne_zero _ ((Valuation.ne_zero_iff w).mpr hx)), one_mul]
            congr 1; omega
          rw [heq]; exact H.inv_mem hijH
      obtain ⟨d, hd1, hdn, hdH⟩ := hdiff_mem
      have hdvd : d ∣ D := Nat.dvd_factorial hd1 hdn
      obtain ⟨q, hq⟩ := hdvd
      rw [hq, pow_mul]
      exact H.pow_mem hdH q
    -- Minimize `k ∈ Finset.Icc 1 D` such that `∃ x : F, x ≠ 0 ∧ (w x)^D = g^k`!
    let Kset : Finset ℕ :=
      (Finset.Icc 1 D).filter fun k => ∃ (x : F) (hx : x ≠ 0),
        (Units.mk0 (w x) ((Valuation.ne_zero_iff w).mpr hx)) ^ D = g ^ (k : ℤ)
    have hKset_ne : Kset.Nonempty := by
      refine ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hD_pos, le_rfl⟩,
        u, (Valuation.ne_zero_iff w).mp hu_ne, ?_⟩⟩
      simp [g, zpow_natCast]
    let k₀ : ℕ := Kset.min' hKset_ne
    have hk₀_mem : k₀ ∈ Kset := Finset.min'_mem Kset hKset_ne
    have hk₀_icc := (Finset.mem_filter.mp hk₀_mem).1
    have hk₀_pos : 1 ≤ k₀ := (Finset.mem_Icc.mp hk₀_icc).1
    have hk₀_leD : k₀ ≤ D := (Finset.mem_Icc.mp hk₀_icc).2
    obtain ⟨π, hπ_ne, hπ_pow⟩ := (Finset.mem_filter.mp hk₀_mem).2
    have hπ0 : w π ≠ 0 := (Valuation.ne_zero_iff w).mpr hπ_ne
    have hπ_lt : w π < 1 := by
      by_contra hge
      push Not at hge
      have h1 : (1 : ValGroup Γ₀) ≤ (Units.mk0 (w π) hπ0) ^ D := one_le_pow₀ hge
      rw [hπ_pow, zpow_natCast] at h1
      have hlt1 : g ^ k₀ < 1 := by
        have h : ((g ^ k₀ : ValGroup Γ₀) : Γ₀) < ((1 : ValGroup Γ₀) : Γ₀) := by
          simpa [g] using val_pow_lt_of_lt_one hu_ne hu_lt (Nat.pos_of_ne_zero (by omega))
        exact h
      exact not_lt_of_ge h1 hlt1
    have hzk_lt : ∀ a b : ℤ, b < a → g ^ a < g ^ b := by
      intro a b hba
      have hpos : 0 < a - b := sub_pos.mpr hba
      lift (a - b) to ℕ using hpos.le with d hd
      have hd_pos : 0 < d := by omega
      have hpow : g ^ a = g ^ b * g ^ d := by
        rw [← zpow_natCast, ← zpow_add, hd, add_sub_cancel]
      have hlt' : g ^ d < 1 := by
        have h : ((g ^ d : ValGroup Γ₀) : Γ₀) < 1 := by
          simpa [g] using val_pow_lt_of_lt_one hu_ne hu_lt hd_pos
        exact h
      rw [hpow]
      simpa using mul_lt_mul_right hlt' (g ^ b)
    have hzk_le : ∀ a b : ℤ, b ≤ a → g ^ a ≤ g ^ b := fun a b h => by
      rcases eq_or_lt_of_le h with rfl | hlt
      · exact le_rfl
      · exact (hzk_lt a b hlt).le
    have hzk_lt_iff : ∀ a b : ℤ, g ^ a < g ^ b ↔ b < a := fun a b =>
      ⟨fun hlt => by
        by_contra hnot; push Not at hnot
        exact not_lt_of_ge (hzk_le b a hnot) hlt,
       hzk_lt a b⟩
    refine ⟨π, hπ0, hπ_lt, ?_, ?_⟩
    · intro x hx_lt
      by_cases hx0 : x = 0
      · subst hx0; simp
      · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hD_mem x hx0)
        have hgk_lt : g ^ k < g ^ (0 : ℤ) := by
          rw [zpow_zero, hk]
          have h1 : w x ^ D < 1 := by
            simpa using val_pow_lt_of_lt_one ((Valuation.ne_zero_iff w).mpr hx0) hx_lt hD_pos
          exact h1
        have hk_pos : 0 < k := (hzk_lt_iff k 0).mp hgk_lt
        have hk0_le_k : (k₀ : ℤ) ≤ k := by
          by_contra hlt
          push Not at hlt
          lift k to ℕ using hk_pos.le with kn
          have hkn_mem : kn ∈ Kset := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, x, hx0, hk.symm⟩
          have hmin := Finset.min'_le Kset kn hkn_mem
          change k₀ ≤ kn at hmin
          omega
        have hpow_le : w x ^ D ≤ w π ^ D := by
          have h1 : (Units.mk0 (w x) ((Valuation.ne_zero_iff w).mpr hx0)) ^ D ≤
              (Units.mk0 (w π) hπ0) ^ D := by
            rw [← hk, hπ_pow]
            exact hzk_le k (k₀ : ℤ) hk0_le_k
          exact h1
        exact le_of_pow_le_pow_left_val hD_pos.ne' hpow_le
    · intro x hx0
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hD_mem x hx0)
      let q : ℤ := k / (k₀ : ℤ)
      let r : ℤ := k % (k₀ : ℤ)
      have hkr : k = (k₀ : ℤ) * q + r := by
        have h := Int.emod_add_mul_ediv k (k₀ : ℤ)
        linarith
      have hr0 : 0 ≤ r := Int.emod_nonneg k (by omega)
      have hr_lt : r < (k₀ : ℤ) := Int.emod_lt_of_pos k (by omega)
      have hr_eq0 : r = 0 := by
        by_contra hr_ne
        lift r to ℕ using hr0 with rn
        have hrn_pos : 1 ≤ rn := by omega
        have hπq_ne : π ^ q ≠ 0 := zpow_ne_zero q hπ_ne
        let y : F := x * (π ^ q)⁻¹
        have hy_ne : y ≠ 0 := mul_ne_zero hx0 (inv_ne_zero hπq_ne)
        have hy_pow : (Units.mk0 (w y) ((Valuation.ne_zero_iff w).mpr hy_ne)) ^ D = g ^ (rn : ℤ) := by
          have hy_u : Units.mk0 (w y) ((Valuation.ne_zero_iff w).mpr hy_ne) =
              Units.mk0 (w x) ((Valuation.ne_zero_iff w).mpr hx0) * ((Units.mk0 (w π) hπ0) ^ q)⁻¹ := by
            ext
            rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val]
            change w (x * (π ^ q)⁻¹) = w x * (w π ^ q)⁻¹
            rw [Valuation.map_mul, map_inv₀, map_zpow₀]
          rw [hy_u, mul_pow, inv_pow, ← hk, ← zpow_natCast ((Units.mk0 (w π) hπ0) ^ q) D,
            ← zpow_mul, mul_comm q (D : ℤ), zpow_mul, zpow_natCast, hπ_pow, ← zpow_mul,
            ← zpow_neg, ← zpow_add]
          congr 1
          rw [hkr]; ring
        have hrn_mem : rn ∈ Kset := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hrn_pos, by omega⟩, y, hy_ne, hy_pow⟩
        have hmin := Finset.min'_le Kset rn hrn_mem
        change k₀ ≤ rn at hmin
        omega
      refine ⟨q, ?_⟩
      have hpow_eq : (Units.mk0 (w x) ((Valuation.ne_zero_iff w).mpr hx0)) ^ D =
          ((Units.mk0 (w π) hπ0) ^ q) ^ D := by
        rw [← hk, hkr, hr_eq0, add_zero, zpow_mul, ← hπ_pow, ← zpow_natCast, ← zpow_mul,
          mul_comm (D : ℤ) q, zpow_mul, zpow_natCast]
      have hval_pow : w x ^ D = (((Units.mk0 (w π) hπ0) ^ q : ValGroup Γ₀) : Γ₀) ^ D :=
        congrArg Units.val hpow_eq
      exact le_antisymm
        (le_of_pow_le_pow_left_val hD_pos.ne' hval_pow.le)
        (le_of_pow_le_pow_left_val hD_pos.ne' hval_pow.ge)

/-! ### $\pi$-adic Laurent-Series Embedding `F →ₐ[K₀] LaurentSeries K₀` -/

/-- Extract the unique `K₀` residue coefficient of `a ∈ ValRing w`. -/
private noncomputable def dimOneResCoeff (w : Valuation F Γ₀)
    (hres : ∀ a : F, w a ≤ 1 → ∃ c : K₀, w (a - algebraMap K₀ F c) < 1)
    (a : ValRing w) : K₀ :=
  Classical.choose (hres a.1 a.2)

private theorem dimOneResCoeff_spec (w : Valuation F Γ₀)
    (hres : ∀ a : F, w a ≤ 1 → ∃ c : K₀, w (a - algebraMap K₀ F c) < 1)
    (a : ValRing w) :
    w ((a : F) - algebraMap K₀ F (dimOneResCoeff w hres a)) < 1 :=
  Classical.choose_spec (hres a.1 a.2)

private noncomputable def dimOneStepRem (w : Valuation F Γ₀)
    {π : F} (hπ0 : w π ≠ 0) (hπ_max : ∀ x : F, w x < 1 → w x ≤ w π)
    (hres : ∀ a : F, w a ≤ 1 → ∃ c : K₀, w (a - algebraMap K₀ F c) < 1)
    (a : ValRing w) : ValRing w :=
  ⟨((a : F) - algebraMap K₀ F (dimOneResCoeff w hres a)) * π⁻¹, by
    have hle := hπ_max _ (dimOneResCoeff_spec w hres a)
    change w (((a : F) - algebraMap K₀ F (dimOneResCoeff w hres a)) * π⁻¹) ≤ 1
    rw [Valuation.map_mul, map_inv₀]
    have h1 := mul_le_mul_left hle (w π)⁻¹
    rwa [mul_inv_cancel₀ hπ0] at h1⟩

private noncomputable def dimOneIterRem (w : Valuation F Γ₀)
    {π : F} (hπ0 : w π ≠ 0) (hπ_max : ∀ x : F, w x < 1 → w x ≤ w π)
    (hres : ∀ a : F, w a ≤ 1 → ∃ c : K₀, w (a - algebraMap K₀ F c) < 1)
    (a : ValRing w) : ℕ → ValRing w
  | 0 => a
  | n + 1 => dimOneStepRem w hπ0 hπ_max hres (dimOneIterRem w hπ0 hπ_max hres a n)

private noncomputable def dimOneDigit (w : Valuation F Γ₀)
    {π : F} (hπ0 : w π ≠ 0) (hπ_max : ∀ x : F, w x < 1 → w x ≤ w π)
    (hres : ∀ a : F, w a ≤ 1 → ∃ c : K₀, w (a - algebraMap K₀ F c) < 1)
    (a : ValRing w) (n : ℕ) : K₀ :=
  dimOneResCoeff w hres (dimOneIterRem w hπ0 hπ_max hres a n)

private theorem dimOneDigit_approx (w : Valuation F Γ₀)
    {π : F} (hπ0 : w π ≠ 0) (hπ_max : ∀ x : F, w x < 1 → w x ≤ w π)
    (hres : ∀ a : F, w a ≤ 1 → ∃ c : K₀, w (a - algebraMap K₀ F c) < 1)
    (a : ValRing w) (m : ℕ) :
    w ((a : F) - ∑ i ∈ Finset.range m,
      algebraMap K₀ F (dimOneDigit w hπ0 hπ_max hres a i) * π ^ i) ≤ w π ^ m := by
  have hπne : π ≠ 0 := (Valuation.ne_zero_iff w).mp hπ0
  have htele : ∀ k : ℕ, (a : F) - ∑ i ∈ Finset.range k,
      algebraMap K₀ F (dimOneDigit w hπ0 hπ_max hres a i) * π ^ i =
      (dimOneIterRem w hπ0 hπ_max hres a k : F) * π ^ k := by
    intro k
    induction k with
    | zero => simp [dimOneIterRem]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← sub_sub, ih]
      have hstep : (dimOneIterRem w hπ0 hπ_max hres a (k + 1) : F) * π =
          (dimOneIterRem w hπ0 hπ_max hres a k : F) -
            algebraMap K₀ F (dimOneDigit w hπ0 hπ_max hres a k) := by
        simp only [dimOneIterRem, dimOneStepRem, dimOneDigit]
        field_simp [hπne]
      calc (dimOneIterRem w hπ0 hπ_max hres a k : F) * π ^ k -
            algebraMap K₀ F (dimOneDigit w hπ0 hπ_max hres a k) * π ^ k
          = ((dimOneIterRem w hπ0 hπ_max hres a k : F) -
              algebraMap K₀ F (dimOneDigit w hπ0 hπ_max hres a k)) * π ^ k := by ring
        _ = ((dimOneIterRem w hπ0 hπ_max hres a (k + 1) : F) * π) * π ^ k := by rw [← hstep]
        _ = (dimOneIterRem w hπ0 hπ_max hres a (k + 1) : F) * π ^ (k + 1) := by ring
  rw [htele m, Valuation.map_mul, Valuation.map_pow]
  simpa using mul_le_mul_left (dimOneIterRem w hπ0 hπ_max hres a m).2 (w π ^ m)

private theorem dimOneDigit_unique (w : Valuation F Γ₀)
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1)
    {π : F} (hπ0 : w π ≠ 0) (hπ_lt : w π < 1) (hπ_max : ∀ x : F, w x < 1 → w x ≤ w π)
    (hres : ∀ a : F, w a ≤ 1 → ∃ c : K₀, w (a - algebraMap K₀ F c) < 1)
    (a : ValRing w) (c : ℕ → K₀)
    (hc : ∀ m : ℕ, w ((a : F) - ∑ i ∈ Finset.range m, algebraMap K₀ F (c i) * π ^ i) ≤ w π ^ m) :
    c = dimOneDigit w hπ0 hπ_max hres a := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hsum_eq : ∑ i ∈ Finset.range n, algebraMap K₀ F (c i) * π ^ i =
        ∑ i ∈ Finset.range n, algebraMap K₀ F (dimOneDigit w hπ0 hπ_max hres a i) * π ^ i :=
      Finset.sum_congr rfl fun i hi => by rw [ih i (Finset.mem_range.mp hi)]
    have hdiff : (algebraMap K₀ F (dimOneDigit w hπ0 hπ_max hres a n - c n)) * π ^ n =
        ((a : F) - ∑ i ∈ Finset.range (n + 1), algebraMap K₀ F (c i) * π ^ i) -
        ((a : F) - ∑ i ∈ Finset.range (n + 1),
          algebraMap K₀ F (dimOneDigit w hπ0 hπ_max hres a i) * π ^ i) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hsum_eq, map_sub]
      ring
    have hv_le : w (algebraMap K₀ F (dimOneDigit w hπ0 hπ_max hres a n - c n) * π ^ n) ≤
        w π ^ (n + 1) := by
      rw [hdiff]
      exact (w.map_sub _ _).trans (max_le (hc (n + 1)) (dimOneDigit_approx w hπ0 hπ_max hres a (n + 1)))
    rw [Valuation.map_mul, Valuation.map_pow] at hv_le
    have hlt1 : w (algebraMap K₀ F (dimOneDigit w hπ0 hπ_max hres a n - c n)) < 1 := by
      have h1 : w (algebraMap K₀ F (dimOneDigit w hπ0 hπ_max hres a n - c n)) * w π ^ n <
          1 * w π ^ n := by
        calc w (algebraMap K₀ F (dimOneDigit w hπ0 hπ_max hres a n - c n)) * w π ^ n
            ≤ w π ^ (n + 1) := hv_le
          _ = w π * w π ^ n := by rw [pow_succ']
          _ < 1 * w π ^ n := mul_lt_mul_of_pos_right hπ_lt (pow_pos (zero_lt_iff.mpr hπ0) n)
      exact lt_of_mul_lt_mul_right' h1
    by_contra hne
    have hsub : dimOneDigit w hπ0 hπ_max hres a n - c n ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    rw [htriv _ hsub] at hlt1
    exact lt_irrefl 1 hlt1

private lemma val_finset_sum_le {ι : Type*} (w : Valuation F Γ₀) (s : Finset ι) (f : ι → F)
    {γ : Γ₀} (h : ∀ i ∈ s, w (f i) ≤ γ) : w (∑ i ∈ s, f i) ≤ γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (w.map_add _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- Canonical `K₀`-algebra homomorphism `ValRing w →+* PowerSeries K₀` via `π`-adic digits. -/
noncomputable def dimOneValRingToPowerSeries (w : Valuation F Γ₀)
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1)
    {π : F} (hπ0 : w π ≠ 0) (hπ_lt : w π < 1) (hπ_max : ∀ x : F, w x < 1 → w x ≤ w π)
    (hres : ∀ a : F, w a ≤ 1 → ∃ c : K₀, w (a - algebraMap K₀ F c) < 1) :
    ValRing w →+* PowerSeries K₀ where
  toFun a := PowerSeries.mk (dimOneDigit w hπ0 hπ_max hres a)
  map_one' := by
    ext n
    rw [PowerSeries.coeff_mk]
    have huniq := dimOneDigit_unique w htriv hπ0 hπ_lt hπ_max hres 1
      (fun i => if i = 0 then (1 : K₀) else 0) (fun m => by
        cases m with
        | zero => simp
        | succ m =>
          have hsum : ∑ i ∈ Finset.range (m + 1),
              algebraMap K₀ F (if i = 0 then (1 : K₀) else 0) * π ^ i = (1 : F) := by
            rw [Finset.sum_eq_single 0]
            · simp
            · intro i _ hi0; simp [hi0]
            · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) h0
          change w ((1 : F) - _) ≤ _
          rw [hsum, sub_self, Valuation.map_zero]
          exact zero_le)
    rw [← huniq]
    cases n <;> simp
  map_zero' := by
    ext n
    rw [PowerSeries.coeff_mk]
    have huniq := dimOneDigit_unique w htriv hπ0 hπ_lt hπ_max hres 0 (fun _ => 0) (fun m => by
      change w ((0 : F) - _) ≤ _; simp)
    rw [← huniq]; simp
  map_add' a b := by
    ext n
    rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have huniq := dimOneDigit_unique w htriv hπ0 hπ_lt hπ_max hres (a + b)
      (fun i => dimOneDigit w hπ0 hπ_max hres a i + dimOneDigit w hπ0 hπ_max hres b i)
      (fun m => by
        have hsplit : ((a + b : ValRing w) : F) -
            ∑ i ∈ Finset.range m, algebraMap K₀ F
              (dimOneDigit w hπ0 hπ_max hres a i + dimOneDigit w hπ0 hπ_max hres b i) * π ^ i =
            ((a : F) - ∑ i ∈ Finset.range m,
              algebraMap K₀ F (dimOneDigit w hπ0 hπ_max hres a i) * π ^ i) +
            ((b : F) - ∑ i ∈ Finset.range m,
              algebraMap K₀ F (dimOneDigit w hπ0 hπ_max hres b i) * π ^ i) := by
          change ((a : F) + (b : F)) - _ = _
          simp only [map_add, add_mul, Finset.sum_add_distrib]
          ring
        rw [hsplit]
        exact (w.map_add _ _).trans (max_le
          (dimOneDigit_approx w hπ0 hπ_max hres a m)
          (dimOneDigit_approx w hπ0 hπ_max hres b m)))
    exact congrFun huniq.symm n
  map_mul' a b := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    let da := dimOneDigit w hπ0 hπ_max hres a
    let db := dimOneDigit w hπ0 hπ_max hres b
    let dc : ℕ → K₀ := fun k => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, da x.1 * db x.2
    have htriv_le : ∀ c : K₀, w (algebraMap K₀ F c) ≤ 1 := fun c => by
      by_cases hc : c = 0
      · subst hc; simp
      · rw [htriv c hc]
    have huniq := dimOneDigit_unique w htriv hπ0 hπ_lt hπ_max hres (a * b) dc (fun m => by
      let Pm : F := ∑ i ∈ Finset.range m, algebraMap K₀ F (da i) * π ^ i
      let Qm : F := ∑ j ∈ Finset.range m, algebraMap K₀ F (db j) * π ^ j
      let Rm : F := ∑ k ∈ Finset.range m, algebraMap K₀ F (dc k) * π ^ k
      have hPm_le : w Pm ≤ 1 := val_finset_sum_le w _ _ fun i _ => by
        rw [Valuation.map_mul, Valuation.map_pow]
        exact mul_le_one' (htriv_le _) (pow_le_one' hπ_lt.le i)
      have hPQ_sub_R : w (Pm * Qm - Rm) ≤ w π ^ m := by
        have hPmQm : Pm * Qm = ∑ x ∈ Finset.range m ×ˢ Finset.range m,
            algebraMap K₀ F (da x.1 * db x.2) * π ^ (x.1 + x.2) := by
          rw [Finset.sum_product]
          simp only [Pm, Qm, Finset.sum_mul_sum, map_mul, pow_add]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
        have hRm_eq : Rm = ∑ x ∈ (Finset.range m ×ˢ Finset.range m).filter (fun x => x.1 + x.2 < m),
            algebraMap K₀ F (da x.1 * db x.2) * π ^ (x.1 + x.2) := by
          simp only [Rm, dc, map_sum, Finset.sum_mul]
          rw [Finset.sum_sigma']
          refine Finset.sum_nbij' (fun y => y.2) (fun x => ⟨x.1 + x.2, x⟩)
            (fun y hy => by
              simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hy
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
              exact ⟨⟨by omega, by omega⟩, by omega⟩)
            (fun x hx => by
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
              simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal]
              exact ⟨hx.2, trivial⟩)
            (fun y hy => by
              simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hy
              exact Sigma.ext hy.2 (heq_of_eq rfl))
            (fun _ _ => rfl)
            (fun y hy => by
              simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hy
              rw [hy.2])
        have hdiff_eq : Pm * Qm - Rm =
            ∑ x ∈ (Finset.range m ×ˢ Finset.range m).filter (fun x => ¬ x.1 + x.2 < m),
              algebraMap K₀ F (da x.1 * db x.2) * π ^ (x.1 + x.2) := by
          rw [hPmQm, hRm_eq]
          have hpart := (Finset.sum_filter_add_sum_filter_not
            (Finset.range m ×ˢ Finset.range m) (fun x => x.1 + x.2 < m)
            (fun x => algebraMap K₀ F (da x.1 * db x.2) * π ^ (x.1 + x.2))).symm
          rw [hpart]; ring
        rw [hdiff_eq]
        refine val_finset_sum_le w _ _ fun x hx => ?_
        have hge : m ≤ x.1 + x.2 := Nat.le_of_not_lt (Finset.mem_filter.mp hx).2
        rw [Valuation.map_mul, Valuation.map_pow]
        have hpow_le : w π ^ (x.1 + x.2) ≤ w π ^ m := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
          rw [hd, pow_add]
          simpa using mul_le_mul_right (pow_le_one' hπ_lt.le d) (w π ^ m)
        exact (mul_le_mul_left (htriv_le _) _).trans (by simpa using hpow_le)
      have hab_split : ((a * b : ValRing w) : F) - Rm =
          ((a : F) - Pm) * (b : F) + Pm * ((b : F) - Qm) + (Pm * Qm - Rm) := by
        change (a : F) * (b : F) - Rm = _; ring
      rw [hab_split]
      refine (w.map_add _ _).trans (max_le ?_ hPQ_sub_R)
      refine (w.map_add _ _).trans (max_le ?_ ?_)
      · rw [Valuation.map_mul]
        calc w ((a : F) - Pm) * w (b : F)
            ≤ w π ^ m * 1 := mul_le_mul' (dimOneDigit_approx w hπ0 hπ_max hres a m) b.2
          _ = w π ^ m := mul_one _
      · rw [Valuation.map_mul]
        calc w Pm * w ((b : F) - Qm)
            ≤ 1 * w π ^ m := mul_le_mul' hPm_le (dimOneDigit_approx w hπ0 hπ_max hres b m)
          _ = w π ^ m := one_mul _)
    have hcoeff : dc n = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff x.1 (PowerSeries.mk da) * PowerSeries.coeff x.2 (PowerSeries.mk db) := by
      simp [dc, PowerSeries.coeff_mk]
    rw [← hcoeff]
    exact congrFun huniq.symm n

theorem dimOneValRingToPowerSeries_uniformizer (w : Valuation F Γ₀)
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1)
    {π : F} (hπ0 : w π ≠ 0) (hπ_lt : w π < 1) (hπ_max : ∀ x : F, w x < 1 → w x ≤ w π)
    (hres : ∀ a : F, w a ≤ 1 → ∃ c : K₀, w (a - algebraMap K₀ F c) < 1) :
    dimOneValRingToPowerSeries w htriv hπ0 hπ_lt hπ_max hres ⟨π, hπ_lt.le⟩ = PowerSeries.X := by
  ext n
  rw [dimOneValRingToPowerSeries, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk]
  have huniq := dimOneDigit_unique w htriv hπ0 hπ_lt hπ_max hres ⟨π, hπ_lt.le⟩
    (fun i => if i = 1 then (1 : K₀) else 0) (fun m => by
      rcases m with _ | _ | m
      · simp [hπ_lt.le]
      · simp
      · have hsum : ∑ i ∈ Finset.range (m + 2),
            algebraMap K₀ F (if i = 1 then (1 : K₀) else 0) * π ^ i = π := by
          rw [Finset.sum_eq_single 1]
          · simp
          · intro i _ hi1; simp [hi1]
          · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
        change w (π - _) ≤ _
        rw [hsum, sub_self, Valuation.map_zero]
        exact zero_le)
  rw [← huniq, PowerSeries.coeff_X]

theorem dimOneValRingToPowerSeries_algebraMap (w : Valuation F Γ₀)
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1)
    {π : F} (hπ0 : w π ≠ 0) (hπ_lt : w π < 1) (hπ_max : ∀ x : F, w x < 1 → w x ≤ w π)
    (hres : ∀ a : F, w a ≤ 1 → ∃ c : K₀, w (a - algebraMap K₀ F c) < 1)
    (c : K₀) :
    dimOneValRingToPowerSeries w htriv hπ0 hπ_lt hπ_max hres
      ⟨algebraMap K₀ F c, by
        change w (algebraMap K₀ F c) ≤ 1
        by_cases hc : c = 0
        · subst hc; simp
        · rw [htriv c hc]⟩ =
      PowerSeries.C c := by
  have hc_mem : algebraMap K₀ F c ∈ ValRing w := by
    change w (algebraMap K₀ F c) ≤ 1
    by_cases hc : c = 0
    · subst hc; simp
    · rw [htriv c hc]
  ext n
  rw [dimOneValRingToPowerSeries, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk]
  have huniq := dimOneDigit_unique w htriv hπ0 hπ_lt hπ_max hres ⟨algebraMap K₀ F c, hc_mem⟩
    (fun i => if i = 0 then c else 0) (fun m => by
      cases m with
      | zero => simpa using hc_mem
      | succ m =>
        have hsum : ∑ i ∈ Finset.range (m + 1),
            algebraMap K₀ F (if i = 0 then c else 0) * π ^ i = algebraMap K₀ F c := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro i _ hi0; simp [hi0]
          · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) h0
        change w (algebraMap K₀ F c - _) ≤ _
        rw [hsum, sub_self, Valuation.map_zero]
        exact zero_le)
  rw [← huniq]
  cases n <;> simp

/-- **Canonical $\pi$-adic Embedding `F →ₐ[K₀] LaurentSeries K₀`:**
Every discretely valued extension `(F, w)` of `K₀` with residue field `K₀` and uniformizer `π`
embeds canonically as a `K₀`-algebra into `LaurentSeries K₀` sending `π ↦ t`. -/
noncomputable def dimOneToLaurent (w : Valuation F Γ₀)
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1)
    {π : F} (hπ0 : w π ≠ 0) (hπ_lt : w π < 1) (hπ_max : ∀ x : F, w x < 1 → w x ≤ w π)
    (hπ_gen : ∀ x : F, x ≠ 0 → ∃ m : ℤ, w x = ((Units.mk0 (w π) hπ0) ^ m : ValGroup Γ₀))
    (hres : ∀ a : F, w a ≤ 1 → ∃ c : K₀, w (a - algebraMap K₀ F c) < 1) :
    F →ₐ[K₀] LaurentSeries K₀ := by
  let φ := dimOneValRingToPowerSeries w htriv hπ0 hπ_lt hπ_max hres
  let emb : PowerSeries K₀ →+* LaurentSeries K₀ := HahnSeries.ofPowerSeries ℤ K₀
  have hclear : ∀ x : F, ∃ m : ℕ, w (π ^ m * x) ≤ 1 := by
    intro x
    by_cases hx0 : x = 0
    · exact ⟨0, by simp [hx0]⟩
    · obtain ⟨k, hk⟩ := hπ_gen x hx0
      refine ⟨(-k).toNat, ?_⟩
      rw [Valuation.map_mul, Valuation.map_pow, hk]
      have hge : 0 ≤ (k + ((-k).toNat : ℤ)) := by omega
      lift (k + ((-k).toNat : ℤ)) to ℕ using hge with d hd
      have h1 : w π ^ ((-k).toNat) * (((Units.mk0 (w π) hπ0) ^ k : ValGroup Γ₀) : Γ₀) =
          w π ^ d := by
        change (((Units.mk0 (w π) hπ0) ^ ((-k).toNat : ℤ) * (Units.mk0 (w π) hπ0) ^ k : ValGroup Γ₀) : Γ₀) =
          (((Units.mk0 (w π) hπ0) ^ (d : ℤ) : ValGroup Γ₀) : Γ₀)
        rw [← zpow_add, add_comm, ← hd]
      rw [h1]
      exact pow_le_one' hπ_lt.le d
  have hπk_mem : ∀ k : ℕ, π ^ k ∈ ValRing w := fun k => by
    rw [mem_valRing_iff, Valuation.map_pow]
    exact pow_le_one' hπ_lt.le k
  have hφπ : emb (φ ⟨π, hπ_lt.le⟩) = HahnSeries.single (1 : ℤ) 1 := by
    rw [dimOneValRingToPowerSeries_uniformizer]
    exact HahnSeries.ofPowerSeries_X
  have hφπ_pow : ∀ k : ℕ, emb (φ ⟨π ^ k, hπk_mem k⟩) = HahnSeries.single (k : ℤ) 1 := fun k => by
    have hsub : (⟨π ^ k, hπk_mem k⟩ : ValRing w) = (⟨π, hπ_lt.le⟩ : ValRing w) ^ k := by ext; simp
    rw [hsub, map_pow, map_pow, hφπ, HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow]
  have hwd : ∀ (x : F) (m₁ m₂ : ℕ) (h₁ : w (π ^ m₁ * x) ≤ 1) (h₂ : w (π ^ m₂ * x) ≤ 1),
      emb (φ ⟨π ^ m₁ * x, h₁⟩) * HahnSeries.single (-(m₁ : ℤ)) 1 =
      emb (φ ⟨π ^ m₂ * x, h₂⟩) * HahnSeries.single (-(m₂ : ℤ)) 1 := by
    intro x m₁ m₂ h₁ h₂
    have heq : (⟨π ^ m₂, hπk_mem m₂⟩ : ValRing w) * ⟨π ^ m₁ * x, h₁⟩ =
        ⟨π ^ m₁, hπk_mem m₁⟩ * ⟨π ^ m₂ * x, h₂⟩ := by
      ext; change π ^ m₂ * (π ^ m₁ * x) = π ^ m₁ * (π ^ m₂ * x); ring
    have hmap := congrArg (fun u => emb (φ u)) heq
    rw [map_mul, map_mul, map_mul, map_mul, hφπ_pow m₂, hφπ_pow m₁] at hmap
    calc emb (φ ⟨π ^ m₁ * x, h₁⟩) * HahnSeries.single (-(m₁ : ℤ)) 1
        = HahnSeries.single (-(m₂ : ℤ)) 1 * (HahnSeries.single (m₂ : ℤ) 1 *
            emb (φ ⟨π ^ m₁ * x, h₁⟩)) * HahnSeries.single (-(m₁ : ℤ)) 1 := by
          rw [← mul_assoc, HahnSeries.single_mul_single, neg_add_cancel, mul_one,
            HahnSeries.single_zero_one, one_mul]
      _ = HahnSeries.single (-(m₂ : ℤ)) 1 * (HahnSeries.single (m₁ : ℤ) 1 *
            emb (φ ⟨π ^ m₂ * x, h₂⟩)) * HahnSeries.single (-(m₁ : ℤ)) 1 := by rw [hmap]
      _ = emb (φ ⟨π ^ m₂ * x, h₂⟩) *
            (HahnSeries.single (m₁ : ℤ) 1 * HahnSeries.single (-(m₁ : ℤ)) 1) *
            HahnSeries.single (-(m₂ : ℤ)) 1 := by ring
      _ = emb (φ ⟨π ^ m₂ * x, h₂⟩) * HahnSeries.single (-(m₂ : ℤ)) 1 := by
          rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one,
            HahnSeries.single_zero_one, mul_one]
  refine
    { toFun := fun x =>
        let hm := hclear x
        emb (φ ⟨π ^ Classical.choose hm * x, Classical.choose_spec hm⟩) *
          HahnSeries.single (-((Classical.choose hm : ℕ) : ℤ)) 1
      map_one' := by
        have hm := hclear 1
        have h0 : w (π ^ 0 * (1 : F)) ≤ 1 := by simp
        change emb (φ ⟨π ^ Classical.choose hm * (1 : F), Classical.choose_spec hm⟩) * _ = 1
        rw [hwd 1 (Classical.choose hm) 0 (Classical.choose_spec hm) h0]
        have h1 : (⟨π ^ 0 * (1 : F), h0⟩ : ValRing w) = 1 := by ext; simp
        rw [h1, map_one, map_one, Nat.cast_zero, neg_zero, HahnSeries.single_zero_one, mul_one]
      map_zero' := by
        have hm := hclear 0
        have h0 : w (π ^ 0 * (0 : F)) ≤ 1 := by simp
        change emb (φ ⟨π ^ Classical.choose hm * (0 : F), Classical.choose_spec hm⟩) * _ = 0
        rw [hwd 0 (Classical.choose hm) 0 (Classical.choose_spec hm) h0]
        have h1 : (⟨π ^ 0 * (0 : F), h0⟩ : ValRing w) = 0 := by ext; simp
        rw [h1, map_zero, map_zero, zero_mul]
      map_add' := fun x y => by
        have hmx := hclear x
        have hmy := hclear y
        have hmxy := hclear (x + y)
        let mx := Classical.choose hmx
        let my := Classical.choose hmy
        let m := mx + my
        have hx' : w (π ^ m * x) ≤ 1 := by
          have : π ^ m * x = π ^ my * (π ^ mx * x) := by simp only [m]; ring
          rw [this, Valuation.map_mul, Valuation.map_pow]
          exact mul_le_one' (pow_le_one' hπ_lt.le my) (Classical.choose_spec hmx)
        have hy' : w (π ^ m * y) ≤ 1 := by
          have : π ^ m * y = π ^ mx * (π ^ my * y) := by simp only [m]; ring
          rw [this, Valuation.map_mul, Valuation.map_pow]
          exact mul_le_one' (pow_le_one' hπ_lt.le mx) (Classical.choose_spec hmy)
        have hxy' : w (π ^ m * (x + y)) ≤ 1 := by
          rw [mul_add]; exact (w.map_add _ _).trans (max_le hx' hy')
        change emb (φ ⟨π ^ Classical.choose hmxy * (x + y), Classical.choose_spec hmxy⟩) * _ =
          emb (φ ⟨π ^ mx * x, Classical.choose_spec hmx⟩) * _ +
          emb (φ ⟨π ^ my * y, Classical.choose_spec hmy⟩) * _
        rw [hwd (x + y) (Classical.choose hmxy) m (Classical.choose_spec hmxy) hxy',
          hwd x mx m (Classical.choose_spec hmx) hx',
          hwd y my m (Classical.choose_spec hmy) hy']
        have hadd_sub : (⟨π ^ m * (x + y), hxy'⟩ : ValRing w) =
            ⟨π ^ m * x, hx'⟩ + ⟨π ^ m * y, hy'⟩ := by
          apply Subtype.ext; change π ^ m * (x + y) = π ^ m * x + π ^ m * y; ring
        rw [hadd_sub, map_add, map_add, add_mul]
      map_mul' := fun x y => by
        have hmx := hclear x
        have hmy := hclear y
        have hmxy := hclear (x * y)
        let mx := Classical.choose hmx
        let my := Classical.choose hmy
        have hxy' : w (π ^ (mx + my) * (x * y)) ≤ 1 := by
          have : π ^ (mx + my) * (x * y) = (π ^ mx * x) * (π ^ my * y) := by ring
          rw [this, Valuation.map_mul]
          exact mul_le_one' (Classical.choose_spec hmx) (Classical.choose_spec hmy)
        change emb (φ ⟨π ^ Classical.choose hmxy * (x * y), Classical.choose_spec hmxy⟩) * _ =
          (emb (φ ⟨π ^ mx * x, Classical.choose_spec hmx⟩) * _) *
          (emb (φ ⟨π ^ my * y, Classical.choose_spec hmy⟩) * _)
        rw [hwd (x * y) (Classical.choose hmxy) (mx + my) (Classical.choose_spec hmxy) hxy']
        have hmul_sub : (⟨π ^ (mx + my) * (x * y), hxy'⟩ : ValRing w) =
            ⟨π ^ mx * x, Classical.choose_spec hmx⟩ * ⟨π ^ my * y, Classical.choose_spec hmy⟩ := by
          apply Subtype.ext
          change π ^ (mx + my) * (x * y) = (π ^ mx * x) * (π ^ my * y); ring
        rw [hmul_sub, map_mul, map_mul]
        have hsing : HahnSeries.single (-((mx + my : ℕ) : ℤ)) (1 : K₀) =
            HahnSeries.single (-(mx : ℤ)) 1 * HahnSeries.single (-(my : ℤ)) 1 := by
          rw [HahnSeries.single_mul_single, mul_one, Nat.cast_add, neg_add]
        rw [hsing]; ring
      commutes' := fun c => by
        have hm := hclear (algebraMap K₀ F c)
        have h0 : w (π ^ 0 * algebraMap K₀ F c) ≤ 1 := by
          rw [pow_zero, one_mul]
          by_cases hc : c = 0
          · subst hc; simp
          · rw [htriv c hc]
        change emb (φ ⟨π ^ Classical.choose hm * algebraMap K₀ F c, Classical.choose_spec hm⟩) * _ =
          algebraMap K₀ (LaurentSeries K₀) c
        rw [hwd (algebraMap K₀ F c) (Classical.choose hm) 0 (Classical.choose_spec hm) h0]
        have h1 : (⟨π ^ 0 * algebraMap K₀ F c, h0⟩ : ValRing w) =
            ⟨algebraMap K₀ F c, by simpa using h0⟩ := by ext; simp
        rw [h1, dimOneValRingToPowerSeries_algebraMap, Nat.cast_zero, neg_zero,
          HahnSeries.single_zero_one, mul_one]
        rfl }

theorem dimOneToLaurent_uniformizer (w : Valuation F Γ₀)
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ F c) = 1)
    {π : F} (hπ0 : w π ≠ 0) (hπ_lt : w π < 1) (hπ_max : ∀ x : F, w x < 1 → w x ≤ w π)
    (hπ_gen : ∀ x : F, x ≠ 0 → ∃ m : ℤ, w x = ((Units.mk0 (w π) hπ0) ^ m : ValGroup Γ₀))
    (hres : ∀ a : F, w a ≤ 1 → ∃ c : K₀, w (a - algebraMap K₀ F c) < 1) :
    dimOneToLaurent w htriv hπ0 hπ_lt hπ_max hπ_gen hres π = HahnSeries.single (1 : ℤ) 1 := by
  let φ := dimOneValRingToPowerSeries w htriv hπ0 hπ_lt hπ_max hres
  let emb : PowerSeries K₀ →+* LaurentSeries K₀ := HahnSeries.ofPowerSeries ℤ K₀
  unfold dimOneToLaurent
  dsimp only [AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have hclearπ : ∀ (m : ℕ) (h1 : w (π ^ m * π) ≤ 1),
      emb (φ ⟨π ^ m * π, h1⟩) * HahnSeries.single (-(m : ℤ)) 1 = HahnSeries.single (1 : ℤ) 1 := by
    intro m h1
    have heq : (⟨π ^ m * π, h1⟩ : ValRing w) = (⟨π, hπ_lt.le⟩ : ValRing w) ^ (m + 1) := by
      ext; simp [pow_succ]
    rw [heq, map_pow, map_pow, dimOneValRingToPowerSeries_uniformizer, HahnSeries.ofPowerSeries_X,
      HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow, HahnSeries.single_mul_single, mul_one]
    exact congrArg (fun k : ℤ => HahnSeries.single k (1 : K₀)) (by push_cast; omega)
  exact hclearπ _ _

end DimOneValuationAndEmbedding

/-! ### Char-$p$ Separability of Every Finite Subextension of `LaurentSeries K₀` over `K₀(π)` -/

section LaurentSeparability

variable {K₀ : Type u} [Field K₀]

private lemma powerSeries_pow_char_coeff (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    (g : PowerSeries K₀) :
    (∀ k : ℕ, (g ^ p).coeff (p * k) = (g.coeff k) ^ p) ∧
    (∀ n : ℕ, ¬ p ∣ n → (g ^ p).coeff n = 0) := by
  have : CharP (PowerSeries K₀) p :=
    charP_of_injective_ringHom (f := (PowerSeries.C : K₀ →+* PowerSeries K₀))
      PowerSeries.C_injective p
  have htrunc : ∀ N : ℕ, (g ^ p).coeff N =
      ((∑ i ∈ Finset.range (N + 1), PowerSeries.C (g.coeff i) * PowerSeries.X ^ i) ^ p).coeff N := by
    intro N
    let P : PowerSeries K₀ := ∑ i ∈ Finset.range (N + 1), PowerSeries.C (g.coeff i) * PowerSeries.X ^ i
    have hdiff_coeff : ∀ i < N + 1, (g - P).coeff i = 0 := by
      intro i hi
      rw [map_sub]
      have hP : P.coeff i = g.coeff i := by
        dsimp only [P]
        rw [map_sum, Finset.sum_eq_single i]
        · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]; simp
        · intro j _ hji
          rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
            ite_eq_right_iff.mpr (fun h => absurd h.symm hji), mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
      rw [hP, sub_self]
    have hdvd : PowerSeries.X ^ (N + 1) ∣ (g - P) := by
      rw [PowerSeries.X_pow_dvd_iff]
      exact hdiff_coeff
    obtain ⟨R, hR⟩ := hdvd
    have hg_eq : g = P + PowerSeries.X ^ (N + 1) * R := eq_add_of_sub_eq' hR
    have hgp : g ^ p = P ^ p + PowerSeries.X ^ ((N + 1) * p) * R ^ p := by
      rw [hg_eq, add_pow_char, mul_pow, ← pow_mul]
    rw [hgp, map_add]
    have hrem0 : (PowerSeries.X ^ ((N + 1) * p) * R ^ p).coeff N = 0 := by
      have hdvd' : PowerSeries.X ^ ((N + 1) * p) ∣ PowerSeries.X ^ ((N + 1) * p) * R ^ p :=
        dvd_mul_right _ _
      exact (PowerSeries.X_pow_dvd_iff.mp hdvd') N (by
        have hp2 := hp.out.two_le; nlinarith)
    rw [hrem0, add_zero]
  have hpoly_pow : ∀ N : ℕ,
      (∑ i ∈ Finset.range (N + 1), PowerSeries.C (g.coeff i) * PowerSeries.X ^ i) ^ p =
        ∑ i ∈ Finset.range (N + 1), PowerSeries.C (g.coeff i ^ p) * PowerSeries.X ^ (p * i) := by
    intro N
    rw [sum_pow_char]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, ← map_pow, ← pow_mul, mul_comm i p]
  constructor
  · intro k
    rw [htrunc (p * k), hpoly_pow (p * k), map_sum, Finset.sum_eq_single k]
    · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]; simp
    · intro i _ hik
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
        ite_eq_right_iff.mpr (fun h => absurd (Nat.eq_of_mul_eq_mul_left hp.out.pos h.symm) hik),
        mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by have := hp.out.two_le; nlinarith)) hnot
  · intro n hndvd
    rw [htrunc n, hpoly_pow n, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      ite_eq_right_iff.mpr (fun h => absurd ⟨i, h⟩ hndvd), mul_zero]

/-- **Exact Frobenius Coefficient Formula in `LaurentSeries K₀` (Char `p`):**
For every `α : LaurentSeries K₀`, `(α ^ p).coeff (p * k) = (α.coeff k) ^ p` and
`(α ^ p).coeff n = 0` whenever `¬ ((p : ℤ) ∣ n)`. -/
theorem laurentSeries_pow_char_coeff (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    (α : LaurentSeries K₀) :
    (∀ k : ℤ, (α ^ p).coeff ((p : ℤ) * k) = (α.coeff k) ^ p) ∧
    (∀ n : ℤ, ¬ ((p : ℤ) ∣ n) → (α ^ p).coeff n = 0) := by
  have hfac : α = HahnSeries.single α.order (1 : K₀) *
      HahnSeries.ofPowerSeries ℤ K₀ α.powerSeriesPart :=
    (LaurentSeries.single_order_mul_powerSeriesPart α).symm
  have hαp : α ^ p = HahnSeries.single ((p : ℤ) * α.order) (1 : K₀) *
      HahnSeries.ofPowerSeries ℤ K₀ (α.powerSeriesPart ^ p) := by
    conv_lhs => rw [hfac]
    rw [mul_pow, HahnSeries.single_pow, nsmul_eq_mul, one_pow, map_pow]
  have hcoeff_α : ∀ k : ℤ, α.coeff k =
      if 0 ≤ k - α.order then α.powerSeriesPart.coeff (k - α.order).toNat else 0 := by
    intro k
    conv_lhs => rw [hfac]
    rw [HahnSeries.coeff_single_mul]
    by_cases h0 : 0 ≤ k - α.order
    · simp only [h0, ↓reduceIte, one_mul]
      lift (k - α.order) to ℕ using h0 with d hd
      simp [HahnSeries.ofPowerSeries_apply_coeff]
    · simp only [h0, ↓reduceIte, one_mul]
      have hneg : k - α.order < 0 := lt_of_not_ge h0
      change (HahnSeries.ofPowerSeries ℤ K₀ α.powerSeriesPart).coeff (k - α.order) = 0
      rw [HahnSeries.ofPowerSeries_apply]
      exact HahnSeries.embDomain_of_notMem_range (by
        rintro ⟨m, hm⟩
        change (m : ℤ) = k - α.order at hm
        omega)
  have hcoeff_αp : ∀ n : ℤ, (α ^ p).coeff n =
      if 0 ≤ n - (p : ℤ) * α.order then
        (α.powerSeriesPart ^ p).coeff (n - (p : ℤ) * α.order).toNat
      else 0 := by
    intro n
    rw [hαp, HahnSeries.coeff_single_mul]
    by_cases h0 : 0 ≤ n - (p : ℤ) * α.order
    · simp only [h0, ↓reduceIte, one_mul]
      lift (n - (p : ℤ) * α.order) to ℕ using h0 with d hd
      rw [Int.toNat_natCast, HahnSeries.ofPowerSeries_apply_coeff]
    · simp only [h0, ↓reduceIte, one_mul]
      have hneg : n - (p : ℤ) * α.order < 0 := lt_of_not_ge h0
      change (HahnSeries.ofPowerSeries ℤ K₀ (α.powerSeriesPart ^ p)).coeff (n - (p : ℤ) * α.order) = 0
      rw [HahnSeries.ofPowerSeries_apply]
      exact HahnSeries.embDomain_of_notMem_range (by
        rintro ⟨m, hm⟩
        change (m : ℤ) = n - (p : ℤ) * α.order at hm
        omega)
  obtain ⟨hpk, hnd⟩ := powerSeries_pow_char_coeff p α.powerSeriesPart
  constructor
  · intro k
    rw [hcoeff_αp, hcoeff_α]
    have hsub : (p : ℤ) * k - (p : ℤ) * α.order = (p : ℤ) * (k - α.order) := by ring
    rw [hsub]
    have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
    by_cases h0 : 0 ≤ k - α.order
    · have h0' : 0 ≤ (p : ℤ) * (k - α.order) := mul_nonneg hp_pos.le h0
      simp only [h0, h0', ↓reduceIte]
      have htoNat : ((p : ℤ) * (k - α.order)).toNat = p * (k - α.order).toNat := by
        lift (k - α.order) to ℕ using h0 with d
        rw [← Nat.cast_mul, Int.toNat_natCast, Int.toNat_natCast]
      rw [htoNat, hpk]
    · have h0' : ¬ 0 ≤ (p : ℤ) * (k - α.order) := fun h => h0 (nonneg_of_mul_nonneg_right h hp_pos)
      simp only [h0, h0', ↓reduceIte, zero_pow hp.out.ne_zero]
  · intro n hndvd
    rw [hcoeff_αp]
    split_ifs with h0
    · apply hnd
      intro hdvd
      obtain ⟨d, hd⟩ := hdvd
      apply hndvd
      refine ⟨(d : ℤ) + α.order, ?_⟩
      have h1 : n - (p : ℤ) * α.order = ((n - (p : ℤ) * α.order).toNat : ℤ) := (Int.toNat_of_nonneg h0).symm
      rw [hd, Nat.cast_mul] at h1
      linarith
    · rfl

private structure FrobMod (K₀ : Type u) where
  val : K₀

/-- Helper: in characteristic `p`, for any nonzero `c₀ : K₀`, there exists an additive functional
`φ : K₀ →+ K₀` satisfying `φ c₀ ≠ 0` and `φ (a ^ p * c) = a * φ c` (a coordinate functional of
a basis of `K₀` viewed as a vector space over `K₀` via the Frobenius endomorphism). -/
private lemma exists_frob_linear_functional (p : ℕ) [Fact p.Prime] [CharP K₀ p]
    {c₀ : K₀} (hc₀ : c₀ ≠ 0) :
    ∃ φ : K₀ →+ K₀, φ c₀ ≠ 0 ∧ ∀ a c : K₀, φ (a ^ p * c) = a * φ c := by
  let : AddCommGroup (FrobMod K₀) :=
    { add := fun x y => ⟨x.val + y.val⟩
      zero := ⟨0⟩
      neg := fun x => ⟨-x.val⟩
      sub := fun x y => ⟨x.val - y.val⟩
      nsmul := fun n x => ⟨n • x.val⟩
      zsmul := fun n x => ⟨n • x.val⟩
      add_assoc := fun x y z => congrArg FrobMod.mk (add_assoc x.val y.val z.val)
      zero_add := fun x => congrArg FrobMod.mk (zero_add x.val)
      add_zero := fun x => congrArg FrobMod.mk (add_zero x.val)
      nsmul_zero := fun x => congrArg FrobMod.mk (zero_nsmul x.val)
      nsmul_succ := fun n x => congrArg FrobMod.mk (succ_nsmul x.val n)
      sub_eq_add_neg := fun x y => congrArg FrobMod.mk (sub_eq_add_neg x.val y.val)
      zsmul_zero' := fun x => congrArg FrobMod.mk (zero_zsmul x.val)
      zsmul_succ' := fun n x => congrArg FrobMod.mk (by
        change ((n + 1 : ℕ) : ℤ) • x.val = (n : ℤ) • x.val + x.val
        rw [natCast_zsmul, natCast_zsmul, succ_nsmul])
      zsmul_neg' := fun n x => congrArg FrobMod.mk (by
        change Int.negSucc n • x.val = -(((n + 1 : ℕ) : ℤ) • x.val)
        rw [negSucc_zsmul, natCast_zsmul])
      neg_add_cancel := fun x => congrArg FrobMod.mk (neg_add_cancel x.val)
      add_comm := fun x y => congrArg FrobMod.mk (add_comm x.val y.val) }
  let : Module K₀ (FrobMod K₀) :=
    { smul := fun a x => ⟨a ^ p * x.val⟩
      one_smul := fun x => congrArg FrobMod.mk (by rw [one_pow, one_mul])
      mul_smul := fun a b x => by
        change FrobMod.mk ((a * b) ^ p * x.val) = FrobMod.mk (a ^ p * (b ^ p * x.val))
        exact congrArg FrobMod.mk (by rw [mul_pow, mul_assoc])
      smul_zero := fun a => congrArg FrobMod.mk (mul_zero _)
      smul_add := fun a x y => congrArg FrobMod.mk (mul_add _ _ _)
      add_smul := fun a b x => by
        change FrobMod.mk ((a + b) ^ p * x.val) = FrobMod.mk (a ^ p * x.val + b ^ p * x.val)
        exact congrArg FrobMod.mk (by rw [add_pow_char, add_mul])
      zero_smul := fun x => congrArg FrobMod.mk (by
        rw [zero_pow (Fact.out : p.Prime).ne_zero, zero_mul]) }
  let bas := Module.Basis.ofVectorSpace K₀ (FrobMod K₀)
  have hex : ∃ idx₀, bas.coord idx₀ (FrobMod.mk c₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : (FrobMod.mk c₀ : FrobMod K₀) = 0 := by
      apply bas.repr.injective
      ext idx
      rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
      exact hall idx
    exact hc₀ (congrArg FrobMod.val hzero)
  obtain ⟨idx₀, hne⟩ := hex
  let L : FrobMod K₀ →ₗ[K₀] K₀ := bas.coord idx₀
  let φ : K₀ →+ K₀ :=
    { toFun := fun x => L ⟨x⟩
      map_zero' := L.map_zero
      map_add' := fun x y => L.map_add ⟨x⟩ ⟨y⟩ }
  exact ⟨φ, hne, fun a c => L.map_smul a ⟨c⟩⟩

private lemma laurentSeries_algebraMap_eq_C (c : K₀) :
    algebraMap K₀ (LaurentSeries K₀) c = HahnSeries.C c := by
  ext n
  change (HahnSeries.ofPowerSeries ℤ K₀ (PowerSeries.C c)).coeff n =
    (HahnSeries.single (0 : ℤ) c).coeff n
  rw [HahnSeries.coeff_single]
  by_cases h0 : 0 ≤ n
  · lift n to ℕ using h0 with k
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_C]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      have hne : (k : ℤ) + 1 ≠ 0 := by omega
      simp [hne]
  · have hneg : n < 0 := lt_of_not_ge h0
    rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range
      (by rintro ⟨m, hm⟩; change (m : ℤ) = n at hm; omega)]
    simp [ne_of_lt hneg]

/-- **Unconditional Characteristic-$p$ Separability of `LaurentSeries K₀` over `K₀(π)`:**
For EVERY field `K₀` of prime characteristic `p` (perfect OR imperfect!), EVERY element
`α : LaurentSeries K₀` algebraic over `E = K₀(π)` (`π = HahnSeries.single 1 1`) is
**separable** over `E`! -/
theorem laurentSeries_isSeparable_elem (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {α : LaurentSeries K₀}
    (halg : IsIntegral (IntermediateField.adjoin K₀ ({HahnSeries.single (1 : ℤ) (1 : K₀)} : Set (LaurentSeries K₀))) α) :
    (minpoly (IntermediateField.adjoin K₀ ({HahnSeries.single (1 : ℤ) (1 : K₀)} : Set (LaurentSeries K₀))) α).Separable := by
  classical
  let πL : LaurentSeries K₀ := HahnSeries.single (1 : ℤ) 1
  let E : IntermediateField K₀ (LaurentSeries K₀) := IntermediateField.adjoin K₀ ({πL} : Set (LaurentSeries K₀))
  let f : Polynomial E := minpoly E α
  have hf_irred : Irreducible f := minpoly.irreducible halg
  have hf_monic : f.Monic := minpoly.monic halg
  have hf_deg_pos : 0 < f.natDegree := minpoly.natDegree_pos halg
  rw [Polynomial.separable_iff_derivative_ne_zero hf_irred]
  intro hderiv0
  -- Step 1: In char `p`, `f.derivative = 0` forces `p ∣ i` for every nonzero coeff `f.coeff i`!
  have : CharP E p := charP_of_injective_ringHom (f := algebraMap K₀ E) (algebraMap K₀ E).injective p
  have : CharP (LaurentSeries K₀) p :=
    charP_of_injective_ringHom (f := (HahnSeries.C : K₀ →+* LaurentSeries K₀))
      (fun a b h => by have := congrArg (fun s : LaurentSeries K₀ => s.coeff 0) h; simpa using this) p
  have hcoeff_poly : ∀ (r : Polynomial K₀) (k : ℕ),
      (Polynomial.aeval πL r).coeff (k : ℤ) = r.coeff k := by
    intro r k
    induction r using Polynomial.induction_on' with
    | add r₁ r₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | monomial j c =>
      rw [Polynomial.aeval_monomial, Polynomial.coeff_monomial, laurentSeries_algebraMap_eq_C]
      dsimp only [πL]
      rw [HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow,
        HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_single]
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [Ne.symm hjk]
  have hcoeff_dvd : ∀ i : ℕ, f.coeff i ≠ 0 → p ∣ i := by
    intro i hi
    rcases i with _ | j
    · exact dvd_zero p
    · have h0 := congrArg (fun q : Polynomial E => q.coeff j) hderiv0
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at h0
      rcases mul_eq_zero.mp h0 with hfi | hj1
      · exact absurd hfi hi
      · exact (CharP.cast_eq_zero_iff E p (j + 1)).mp (by simpa using hj1)
  have hp_dvd_deg : p ∣ f.natDegree := hcoeff_dvd f.natDegree (by rw [hf_monic.coeff_natDegree]; exact one_ne_zero)
  obtain ⟨m, hm_eq⟩ := hp_dvd_deg
  have hm_pos : 0 < m := by
    by_contra h0; have : m = 0 := by omega
    rw [this, mul_zero] at hm_eq; omega
  -- Step 2: Express every `f.coeff (p * i) ∈ E = K₀(πL)` as `aeval πL a_i / aeval πL b_i`
  have hE_ratio : ∀ z : E, ∃ a b : Polynomial K₀, b ≠ 0 ∧
      Polynomial.aeval πL b * (z : LaurentSeries K₀) = Polynomial.aeval πL a := by
    intro z
    have hπ_trans : Transcendental K₀ πL := by
      intro ⟨q, hq0, hqeval⟩
      have hne := Polynomial.leadingCoeff_ne_zero.mpr hq0
      have h0 := hcoeff_poly q q.natDegree
      rw [hqeval, HahnSeries.coeff_zero] at h0
      exact hne h0.symm
    let R : IntermediateField K₀ (LaurentSeries K₀) :=
      { carrier := { y | ∃ a b : Polynomial K₀, b ≠ 0 ∧ Polynomial.aeval πL b * y = Polynomial.aeval πL a }
        mul_mem' := by
          rintro y₁ y₂ ⟨a₁, b₁, hb₁, eq₁⟩ ⟨a₂, b₂, hb₂, eq₂⟩
          refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
          rw [map_mul, map_mul]
          calc Polynomial.aeval πL b₁ * Polynomial.aeval πL b₂ * (y₁ * y₂)
              = (Polynomial.aeval πL b₁ * y₁) * (Polynomial.aeval πL b₂ * y₂) := by ring
            _ = Polynomial.aeval πL a₁ * Polynomial.aeval πL a₂ := by rw [eq₁, eq₂]
        add_mem' := by
          rintro y₁ y₂ ⟨a₁, b₁, hb₁, eq₁⟩ ⟨a₂, b₂, hb₂, eq₂⟩
          refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
          rw [map_add, map_mul, map_mul, map_mul]
          calc Polynomial.aeval πL b₁ * Polynomial.aeval πL b₂ * (y₁ + y₂)
              = (Polynomial.aeval πL b₁ * y₁) * Polynomial.aeval πL b₂ +
                (Polynomial.aeval πL b₂ * y₂) * Polynomial.aeval πL b₁ := by ring
            _ = Polynomial.aeval πL a₁ * Polynomial.aeval πL b₂ +
                Polynomial.aeval πL a₂ * Polynomial.aeval πL b₁ := by rw [eq₁, eq₂]
        inv_mem' := by
          rintro y ⟨a, b, hb, eq1⟩
          by_cases ha : a = 0
          · subst ha
            have hbne : Polynomial.aeval πL b ≠ 0 := fun h0 => hπ_trans ⟨b, hb, h0⟩
            have hy0 : y = 0 := (mul_eq_zero.mp (eq1.trans (map_zero _))).resolve_left hbne
            subst hy0; exact ⟨0, 1, one_ne_zero, by simp⟩
          · have hane : Polynomial.aeval πL a ≠ 0 := fun h0 => hπ_trans ⟨a, ha, h0⟩
            have hy0 : y ≠ 0 := fun h0 => hane (by rw [← eq1, h0, mul_zero])
            refine ⟨b, a, ha, ?_⟩
            rw [← eq1, mul_assoc, mul_inv_cancel₀ hy0, mul_one]
        algebraMap_mem' := fun c => ⟨Polynomial.C c, 1, one_ne_zero, by simp⟩ }
    have hER : E ≤ R := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl
      exact ⟨Polynomial.X, 1, one_ne_zero, by simp⟩
    exact hER z.2
  -- Clear denominators across `i = 0..m`
  choose a_num b_den hb_den hab_eq using fun i : Fin (m + 1) => hE_ratio (f.coeff (p * i.1))
  let B : Polynomial K₀ := ∏ i : Fin (m + 1), b_den i
  have hB_ne : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hb_den i
  let A : Fin (m + 1) → Polynomial K₀ := fun i =>
    a_num i * ∏ j ∈ Finset.univ.erase i, b_den j
  have hA_eq : ∀ i : Fin (m + 1),
      Polynomial.aeval πL (A i) = Polynomial.aeval πL B * (f.coeff (p * i.1) : LaurentSeries K₀) := by
    intro i
    have hB_split : B = b_den i * ∏ j ∈ Finset.univ.erase i, b_den j :=
      (Finset.mul_prod_erase Finset.univ b_den (Finset.mem_univ i)).symm
    simp only [A, map_mul]
    rw [hB_split, map_mul, ← hab_eq i]
    ring
  have hAm_ne : A ⟨m, Nat.lt_succ_self m⟩ ≠ 0 := by
    have hfm : (f.coeff (p * m) : LaurentSeries K₀) = 1 := by
      rw [← hm_eq, hf_monic.coeff_natDegree]; rfl
    have heq := hA_eq ⟨m, Nat.lt_succ_self m⟩
    rw [hfm, mul_one] at heq
    intro h0
    rw [h0, map_zero] at heq
    have := hcoeff_poly B B.natDegree
    rw [← heq, HahnSeries.coeff_zero] at this
    exact Polynomial.leadingCoeff_ne_zero.mpr hB_ne this.symm
  -- Step 3: `∑_{i=0}^m aeval πL (A i) * (α^p)^i = 0` in `LaurentSeries K₀`!
  have hsum_zero : ∑ i : Fin (m + 1), Polynomial.aeval πL (A i) * (α ^ p) ^ i.1 = 0 := by
    have hfa : Polynomial.aeval α f = 0 := minpoly.aeval E α
    have hfs : ∑ i : Fin (m + 1), (f.coeff (p * i.1) : LaurentSeries K₀) * (α ^ p) ^ i.1 = 0 := by
      have hf_eq : Polynomial.aeval α f =
          ∑ k ∈ Finset.range (p * m + 1), (f.coeff k : LaurentSeries K₀) * α ^ k := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, hm_eq]
        rfl
      rw [hf_eq] at hfa
      rw [← hfa]
      -- Filter out non-`p`-multiples (which have `f.coeff k = 0`)
      have hfilt : ∑ k ∈ Finset.range (p * m + 1), (f.coeff k : LaurentSeries K₀) * α ^ k =
          ∑ k ∈ (Finset.range (p * m + 1)).filter (fun k => p ∣ k),
            (f.coeff k : LaurentSeries K₀) * α ^ k := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
        have hnd : ¬ p ∣ k := fun h => hk (Finset.mem_filter.mpr ⟨‹_›, h⟩)
        have h0 : f.coeff k = 0 := by
          by_contra hne
          exact hnd (hcoeff_dvd k hne)
        simp [h0]
      rw [hfilt]
      refine Finset.sum_nbij'
        (fun i : Fin (m + 1) => p * i.1)
        (fun k => if hk : k < p * m + 1 then
            ⟨k / p, Nat.lt_succ_iff.mpr (Nat.div_le_of_le_mul (by omega))⟩
          else ⟨0, Nat.zero_lt_succ m⟩)
        (fun i _ => Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by
            have hi := Nat.lt_succ_iff.mp i.2
            have : p * i.1 ≤ p * m := Nat.mul_le_mul_left p hi
            omega), dvd_mul_right p i.1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun i _ => by
          have hlt : p * i.1 < p * m + 1 := by
            have hi := Nat.lt_succ_iff.mp i.2
            have : p * i.1 ≤ p * m := Nat.mul_le_mul_left p hi
            omega
          simp only [hlt, ↓reduceDIte]
          exact Fin.ext (Nat.mul_div_cancel_left i.1 hp.out.pos))
        (fun k hk => by
          have hlt : k < p * m + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
          simp only [hlt, ↓reduceDIte]
          exact Nat.mul_div_cancel' (Finset.mem_filter.mp hk).2)
        (fun i _ => by rw [← pow_mul])
    have hmul : ∑ i : Fin (m + 1), Polynomial.aeval πL (A i) * (α ^ p) ^ i.1 =
        Polynomial.aeval πL B *
          ∑ i : Fin (m + 1), (f.coeff (p * i.1) : LaurentSeries K₀) * (α ^ p) ^ i.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hA_eq i, mul_assoc]
    rw [hmul, hfs, mul_zero]
  -- Step 4: Pick a residue `r₀ : Fin p` and index `k₀` where `(A m).coeff (p * k₀ + r₀) ≠ 0`,
  -- and a Frobenius-linear functional `φ : K₀ →ₗ[K₀] K₀` (with `a • c = a^p * c`)
  -- nonvanishing at `(A m).coeff (p * k₀ + r₀)`!
  have hAm_supp : (A ⟨m, Nat.lt_succ_self m⟩).support.Nonempty :=
    Polynomial.support_nonempty.mpr hAm_ne
  obtain ⟨e₀, he₀⟩ := hAm_supp
  let r₀ : ℕ := e₀ % p
  let k₀ : ℕ := e₀ / p
  have hr₀_lt : r₀ < p := Nat.mod_lt e₀ hp.out.pos
  have he₀_eq : p * k₀ + r₀ = e₀ := Nat.div_add_mod e₀ p
  have hcoeff_ne : (A ⟨m, Nat.lt_succ_self m⟩).coeff (p * k₀ + r₀) ≠ 0 := by
    rw [he₀_eq]; exact Polynomial.mem_support_iff.mp he₀
  -- Obtain Frobenius-linear functional `φ : K₀ →+ K₀` with `φ (A m coeff) ≠ 0`
  obtain ⟨φ, hφ_ne, hφ_smul⟩ := exists_frob_linear_functional p hcoeff_ne
  -- Step 5: Construct the smaller-degree nonzero polynomial `Q ∈ E[X]` of degree `≤ m < p * m`
  -- vanishing at `α` by applying `φ` to the `(p * N + r₀)`-th coefficient of `hsum_zero`!
  let M_deg : ℕ := (Finset.univ.sup fun i : Fin (m + 1) => (A i).natDegree) / p + 1
  let Q_poly : Fin (m + 1) → Polynomial K₀ := fun i =>
    ∑ k ∈ Finset.range M_deg, Polynomial.C (φ ((A i).coeff (p * k + r₀))) * Polynomial.X ^ k
  have hQ_coeff : ∀ (i : Fin (m + 1)) (k : ℕ), k < M_deg →
      (Q_poly i).coeff k = φ ((A i).coeff (p * k + r₀)) := by
    intro i k hk
    change Polynomial.lcoeff K₀ k (Q_poly i) = _
    dsimp only [Q_poly]
    rw [map_sum, Finset.sum_eq_single k]
    · change (Polynomial.C (φ ((A i).coeff (p * k + r₀))) * Polynomial.X ^ k).coeff k = _
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp
    · intro j _ hjk
      change (Polynomial.C (φ ((A i).coeff (p * j + r₀))) * Polynomial.X ^ j).coeff k = 0
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr (fun h => absurd h.symm hjk), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
  have hQm_ne : Q_poly ⟨m, Nat.lt_succ_self m⟩ ≠ 0 := by
    intro h0
    have hk₀_lt : k₀ < M_deg := by
      have he₀_le : e₀ ≤ (A ⟨m, Nat.lt_succ_self m⟩).natDegree :=
        Polynomial.le_natDegree_of_mem_supp e₀ he₀
      have hsup : (A ⟨m, Nat.lt_succ_self m⟩).natDegree ≤
          Finset.univ.sup (fun i : Fin (m + 1) => (A i).natDegree) :=
        Finset.le_sup (f := fun i : Fin (m + 1) => (A i).natDegree) (Finset.mem_univ _)
      have : k₀ ≤ (Finset.univ.sup fun i : Fin (m + 1) => (A i).natDegree) / p :=
        Nat.div_le_div_right (he₀_le.trans hsup)
      omega
    have hc := congrArg (fun q : Polynomial K₀ => q.coeff k₀) h0
    rw [Polynomial.coeff_zero, hQ_coeff _ k₀ hk₀_lt] at hc
    exact hφ_ne hc
  -- Prove `∑ i, aeval πL (Q_poly i) * α^i = 0` in `LaurentSeries K₀` coefficientwise!
  have hQ_vanish : ∑ i : Fin (m + 1), Polynomial.aeval πL (Q_poly i) * α ^ i.1 = 0 := by
    ext N
    rw [HahnSeries.coeff_zero]
    have hmul_coeff : ∀ (P : Polynomial K₀) (s : LaurentSeries K₀) (n : ℤ),
        (Polynomial.aeval πL P * s).coeff n =
          ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * s.coeff (n - (j : ℤ)) := by
      intro P s n
      conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
      rw [map_sum, Finset.sum_mul, HahnSeries.coeff_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, laurentSeries_algebraMap_eq_C]
      dsimp only [πL]
      rw [HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow, mul_assoc,
        HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_single_mul, one_mul,
        smul_eq_mul]
    have h0_coeff := congrArg (fun s : LaurentSeries K₀ => s.coeff ((p : ℤ) * N + (r₀ : ℤ))) hsum_zero
    rw [HahnSeries.coeff_zero, HahnSeries.coeff_sum] at h0_coeff
    have hterm_eq : ∀ i : Fin (m + 1),
        (Polynomial.aeval πL (A i) * (α ^ p) ^ i.1).coeff ((p : ℤ) * N + (r₀ : ℤ)) =
          ∑ k ∈ Finset.range M_deg,
            ((α ^ i.1).coeff (N - (k : ℤ))) ^ p * (A i).coeff (p * k + r₀) := by
      intro i
      rw [hmul_coeff, ← pow_mul, mul_comm p i.1, pow_mul]
      have hfilt : ∑ j ∈ Finset.range ((A i).natDegree + 1),
            (A i).coeff j * ((α ^ i.1) ^ p).coeff ((p : ℤ) * N + (r₀ : ℤ) - (j : ℤ)) =
          ∑ k ∈ Finset.range M_deg,
            (A i).coeff (p * k + r₀) *
              ((α ^ i.1) ^ p).coeff ((p : ℤ) * N + (r₀ : ℤ) - ((p * k + r₀ : ℕ) : ℤ)) := by
        have hdeg_lt : (A i).natDegree + 1 ≤ p * M_deg := by
          have h1 : (A i).natDegree ≤ Finset.univ.sup (fun j : Fin (m + 1) => (A j).natDegree) :=
            Finset.le_sup (f := fun j : Fin (m + 1) => (A j).natDegree) (Finset.mem_univ i)
          have h2 := Nat.div_add_mod (Finset.univ.sup fun j : Fin (m + 1) => (A j).natDegree) p
          have h3 := Nat.mod_lt (Finset.univ.sup fun j : Fin (m + 1) => (A j).natDegree) hp.out.pos
          dsimp only [M_deg]; nlinarith
        have hext : ∑ j ∈ Finset.range ((A i).natDegree + 1),
              (A i).coeff j * ((α ^ i.1) ^ p).coeff ((p : ℤ) * N + (r₀ : ℤ) - (j : ℤ)) =
            ∑ j ∈ Finset.range (p * M_deg),
              (A i).coeff j * ((α ^ i.1) ^ p).coeff ((p : ℤ) * N + (r₀ : ℤ) - (j : ℤ)) := by
          refine Finset.sum_subset (Finset.range_mono hdeg_lt) fun j _ hnot => ?_
          have hj_gt : (A i).natDegree < j := by
            have := Finset.mem_range.not.mp hnot; omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj_gt, zero_mul]
        rw [hext]
        have hfilt2 : ∑ j ∈ Finset.range (p * M_deg),
              (A i).coeff j * ((α ^ i.1) ^ p).coeff ((p : ℤ) * N + (r₀ : ℤ) - (j : ℤ)) =
            ∑ j ∈ (Finset.range (p * M_deg)).filter (fun j => j % p = r₀),
              (A i).coeff j * ((α ^ i.1) ^ p).coeff ((p : ℤ) * N + (r₀ : ℤ) - (j : ℤ)) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
          have hmod_ne : j % p ≠ r₀ := fun h => hnot (Finset.mem_filter.mpr ⟨hj, h⟩)
          have hndvd : ¬ ((p : ℤ) ∣ ((p : ℤ) * N + (r₀ : ℤ) - (j : ℤ))) := by
            intro ⟨q, hq⟩
            apply hmod_ne
            have h1 : (j : ℤ) % (p : ℤ) = (r₀ : ℤ) % (p : ℤ) := by
              have : (j : ℤ) = (r₀ : ℤ) + (p : ℤ) * (N - q) := by linarith
              rw [this, Int.add_mul_emod_self_left]
            have h2 : (r₀ : ℤ) % (p : ℤ) = (r₀ : ℤ) := Int.emod_eq_of_lt (Nat.cast_nonneg r₀) (by exact_mod_cast hr₀_lt)
            rw [h2] at h1
            exact_mod_cast h1
          rw [(laurentSeries_pow_char_coeff p (α ^ i.1)).2 _ hndvd, mul_zero]
        rw [hfilt2]
        symm
        refine Finset.sum_nbij'
          (fun k => p * k + r₀)
          (fun j => j / p)
          (fun k hk => Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by
              have hk' := Finset.mem_range.mp hk; nlinarith),
             by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr₀_lt]⟩)
          (fun j hj => Finset.mem_range.mpr (by
            have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
            exact Nat.div_lt_of_lt_mul hj'))
          (fun k _ => by rw [Nat.mul_add_div hp.out.pos, Nat.div_eq_of_lt hr₀_lt, add_zero])
          (fun j hj => by
            have hmod := (Finset.mem_filter.mp hj).2
            rw [← hmod, Nat.div_add_mod])
          (fun _ _ => rfl)
      rw [hfilt]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hexp : (p : ℤ) * N + (r₀ : ℤ) - ((p * k + r₀ : ℕ) : ℤ) = (p : ℤ) * (N - (k : ℤ)) := by
        push_cast; ring
      rw [hexp, (laurentSeries_pow_char_coeff p (α ^ i.1)).1 (N - (k : ℤ)), mul_comm]
    have hφ0 : φ (∑ i : Fin (m + 1),
        (Polynomial.aeval πL (A i) * (α ^ p) ^ i.1).coeff ((p : ℤ) * N + (r₀ : ℤ))) = 0 := by
      rw [h0_coeff, map_zero]
    rw [map_sum] at hφ0
    rw [HahnSeries.coeff_sum, ← hφ0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hmul_coeff, hterm_eq i, map_sum]
    have hQdeg_le : (Q_poly i).natDegree + 1 ≤ M_deg := by
      have hM_pos : 1 ≤ M_deg := Nat.succ_le_succ (Nat.zero_le _)
      have hle : (Q_poly i).natDegree ≤ M_deg - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
        have hk_lt := Finset.mem_range.mp hk
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
      omega
    have hextQ : ∑ j ∈ Finset.range ((Q_poly i).natDegree + 1),
          (Q_poly i).coeff j * (α ^ i.1).coeff (N - (j : ℤ)) =
        ∑ k ∈ Finset.range M_deg,
          (Q_poly i).coeff k * (α ^ i.1).coeff (N - (k : ℤ)) := by
      refine Finset.sum_subset (Finset.range_mono hQdeg_le) fun j _ hnot => ?_
      have hj_gt : (Q_poly i).natDegree < j := by
        have := Finset.mem_range.not.mp hnot; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj_gt, zero_mul]
    rw [hextQ]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hφ_smul, hQ_coeff i k (Finset.mem_range.mp hk), mul_comm]
  -- Step 6: Package `Q_poly` as a nonzero polynomial `Q : Polynomial E` of degree `≤ m < p * m`
  -- vanishing at `α`, contradicting `minpoly.dvd`!
  have hQ_mem_E : ∀ i : Fin (m + 1), Polynomial.aeval πL (Q_poly i) ∈ E := by
    intro i
    induction Q_poly i using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => rw [map_add]; exact E.add_mem ih₁ ih₂
    | monomial j c =>
      rw [Polynomial.aeval_monomial]
      exact E.mul_mem (E.algebraMap_mem c) (pow_mem (IntermediateField.subset_adjoin K₀ _ rfl) j)
  let Q : Polynomial E :=
    ∑ i : Fin (m + 1), Polynomial.C ⟨Polynomial.aeval πL (Q_poly i), hQ_mem_E i⟩ * Polynomial.X ^ i.1
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : Polynomial E => (q.coeff m : LaurentSeries K₀)) h0
    rw [Polynomial.coeff_zero] at hc
    have hcm_E : Q.coeff m = ⟨Polynomial.aeval πL (Q_poly ⟨m, Nat.lt_succ_self m⟩),
        hQ_mem_E ⟨m, Nat.lt_succ_self m⟩⟩ := by
      change Polynomial.lcoeff E m Q = _
      dsimp only [Q]
      rw [map_sum, Finset.sum_eq_single ⟨m, Nat.lt_succ_self m⟩]
      · change (Polynomial.C (⟨Polynomial.aeval πL (Q_poly ⟨m, Nat.lt_succ_self m⟩),
          hQ_mem_E ⟨m, Nat.lt_succ_self m⟩⟩ : E) * Polynomial.X ^ m).coeff m = _
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp
      · intro i _ him
        have hne : i.1 ≠ m := fun h => him (Fin.ext h)
        change (Polynomial.C (⟨Polynomial.aeval πL (Q_poly i), hQ_mem_E i⟩ : E) * Polynomial.X ^ i.1).coeff m = 0
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right_iff.mpr (fun h => absurd h.symm hne), mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hcm_E] at hc
    change Polynomial.aeval πL (Q_poly ⟨m, Nat.lt_succ_self m⟩) = 0 at hc
    have hlead := hcoeff_poly (Q_poly ⟨m, Nat.lt_succ_self m⟩) (Q_poly ⟨m, Nat.lt_succ_self m⟩).natDegree
    rw [hc, HahnSeries.coeff_zero] at hlead
    exact Polynomial.leadingCoeff_ne_zero.mpr hQm_ne hlead.symm
  have hQ_eval : Polynomial.aeval α Q = 0 := by
    simp only [Q, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    exact hQ_vanish
  have hQ_deg : Q.natDegree ≤ m := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp i.2)
  have hf_le_Q : f.natDegree ≤ Q.natDegree :=
    Polynomial.natDegree_le_of_dvd (minpoly.dvd E α hQ_eval) hQ_ne
  have hp2 : 2 ≤ p := hp.out.two_le
  rw [hm_eq] at hf_le_Q
  nlinarith

end LaurentSeparability

/-! ### Pop's Largeness via Bivariate Newton–Hensel Lifting & Complete $d = 1$ Transfer -/

section PopLargenessAndDimOneTransfer

variable {K₀ : Type u} [Field K₀]

/-- Canonical embedding `K₀[X] →+* K₀[[X]]`. -/
noncomputable def polyToPowerSeries : Polynomial K₀ →+* PowerSeries K₀ :=
  Polynomial.eval₂RingHom PowerSeries.C PowerSeries.X

/-- Bivariate evaluation `K₀[X][Y] →+* K₀[[X]]` sending `X ↦ PowerSeries.X` and `Y ↦ α`. -/
noncomputable def bivarPowerEvalHom (α : PowerSeries K₀) :
    Polynomial (Polynomial K₀) →+* PowerSeries K₀ :=
  Polynomial.eval₂RingHom (polyToPowerSeries (K₀ := K₀)) α

/-- Bivariate evaluation `K₀[X][Y] →+* K₀` sending `(X, Y) ↦ (x, y)`. -/
noncomputable def bivarEvalHom (x y : K₀) :
    Polynomial (Polynomial K₀) →+* K₀ :=
  Polynomial.eval₂RingHom (Polynomial.evalRingHom x) y

private lemma polyToPowerSeries_coeff (q : Polynomial K₀) (k : ℕ) :
    (polyToPowerSeries q).coeff k = q.coeff k := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | monomial j c =>
    simp only [polyToPowerSeries, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      Polynomial.coeff_monomial, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [Ne.symm hjk]

private lemma polyToPowerSeries_injective :
    Function.Injective (polyToPowerSeries (K₀ := K₀)) := by
  intro q₁ q₂ h
  ext k
  have hk := congrArg (fun s : PowerSeries K₀ => s.coeff k) h
  rwa [polyToPowerSeries_coeff, polyToPowerSeries_coeff] at hk

private lemma ofPowerSeries_polyToPowerSeries (q : Polynomial K₀) :
    HahnSeries.ofPowerSeries ℤ K₀ (polyToPowerSeries q) =
      Polynomial.aeval (HahnSeries.single (1 : ℤ) (1 : K₀)) q := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | monomial j c =>
    simp only [polyToPowerSeries, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      map_mul, map_pow, HahnSeries.ofPowerSeries_X, Polynomial.aeval_monomial]
    rfl

private lemma ofPowerSeries_bivarPowerEvalHom (α : PowerSeries K₀)
    (P : Polynomial (Polynomial K₀)) :
    HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α P) =
      Polynomial.eval₂
        (Polynomial.aeval (HahnSeries.single (1 : ℤ) (1 : K₀))).toRingHom
        (HahnSeries.ofPowerSeries ℤ K₀ α) P := by
  unfold bivarPowerEvalHom
  rw [Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂]
  congr 1
  ext c
  · simp [ofPowerSeries_polyToPowerSeries]
  · simp [ofPowerSeries_polyToPowerSeries]

private lemma bivarEvalHom_eq_eval_eval₂ (x y : K₀) (P : Polynomial (Polynomial K₀))
    (α_M : Polynomial K₀) (hy : y = α_M.eval x) :
    bivarEvalHom x y P = (P.eval₂ (RingHom.id (Polynomial K₀)) α_M).eval x := by
  subst hy
  unfold bivarEvalHom
  rw [Polynomial.coe_eval₂RingHom]
  change P.eval₂ (Polynomial.evalRingHom x) (Polynomial.evalRingHom x α_M) =
    Polynomial.evalRingHom x (P.eval₂ (RingHom.id (Polynomial K₀)) α_M)
  rw [Polynomial.hom_eval₂]
  rfl

private lemma bivarPowerEvalHom_trunc_coeff (α : PowerSeries K₀) (M : ℕ)
    (G : Polynomial (Polynomial K₀)) :
    let α_M : Polynomial K₀ :=
      ∑ k ∈ Finset.range (M + 1), Polynomial.C (α.coeff k) * Polynomial.X ^ k
    ∀ k ≤ M, (G.eval₂ (RingHom.id (Polynomial K₀)) α_M).coeff k =
      (bivarPowerEvalHom α G).coeff k := by
  intro α_M k hk
  have hαM_coeff : ∀ j < M + 1, (polyToPowerSeries α_M).coeff j = α.coeff j := by
    intro j hj
    rw [polyToPowerSeries_coeff]
    change Polynomial.lcoeff K₀ j α_M = α.coeff j
    dsimp only [α_M]
    rw [map_sum, Finset.sum_eq_single j]
    · change (Polynomial.C (α.coeff j) * Polynomial.X ^ j).coeff j = α.coeff j
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp
    · intro i _ hij
      change (Polynomial.C (α.coeff i) * Polynomial.X ^ i).coeff j = 0
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr (fun h => absurd h.symm hij), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
  have hdvd_α : PowerSeries.X ^ (M + 1) ∣ α - polyToPowerSeries α_M := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro j hj
    rw [map_sub, hαM_coeff j hj, sub_self]
  have hdvd_eval : α - polyToPowerSeries α_M ∣
      (G.map polyToPowerSeries).eval α -
        (G.map polyToPowerSeries).eval (polyToPowerSeries α_M) :=
    Polynomial.sub_dvd_eval_sub α (polyToPowerSeries α_M) (G.map polyToPowerSeries)
  have hdvd_tot : PowerSeries.X ^ (M + 1) ∣
      bivarPowerEvalHom α G -
        polyToPowerSeries (G.eval₂ (RingHom.id (Polynomial K₀)) α_M) := by
    have h1 : (G.map polyToPowerSeries).eval α = bivarPowerEvalHom α G := by
      rw [Polynomial.eval_map]; rfl
    have h2 : (G.map polyToPowerSeries).eval (polyToPowerSeries α_M) =
        polyToPowerSeries (G.eval₂ (RingHom.id (Polynomial K₀)) α_M) := by
      rw [Polynomial.eval_map, Polynomial.hom_eval₂]; rfl
    rw [← h1, ← h2]
    exact dvd_trans hdvd_α hdvd_eval
  have hsub0 : (bivarPowerEvalHom α G -
      polyToPowerSeries (G.eval₂ (RingHom.id (Polynomial K₀)) α_M)).coeff k = 0 :=
    (PowerSeries.X_pow_dvd_iff.mp hdvd_tot) k (Nat.lt_succ_of_le hk)
  rw [map_sub, polyToPowerSeries_coeff, sub_eq_zero] at hsub0
  exact hsub0.symm

private lemma poly_eq_X_pow_mul_of_coeff_zero (Q : Polynomial K₀) (m : ℕ)
    (h0 : ∀ j < m, Q.coeff j = 0) :
    ∃ R : Polynomial K₀, Q = Polynomial.X ^ m * R := by
  let R : Polynomial K₀ :=
    ∑ j ∈ Finset.range (Q.natDegree + 1),
      if m ≤ j then Polynomial.C (Q.coeff j) * Polynomial.X ^ (j - m) else 0
  refine ⟨R, ?_⟩
  ext n
  rw [Polynomial.coeff_X_pow_mul']
  by_cases hmn : m ≤ n
  · simp only [hmn, ↓reduceIte]
    change Q.coeff n = Polynomial.lcoeff K₀ (n - m) R
    dsimp only [R]
    rw [map_sum]
    by_cases hn : n < Q.natDegree + 1
    · rw [Finset.sum_eq_single n]
      · simp only [hmn, ↓reduceIte]
        change Q.coeff n = (Polynomial.C (Q.coeff n) * Polynomial.X ^ (n - m)).coeff (n - m)
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp
      · intro j _ hjn
        split_ifs with hmj
        · change (Polynomial.C (Q.coeff j) * Polynomial.X ^ (j - m)).coeff (n - m) = 0
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ite_eq_right_iff.mpr (fun h => absurd (by omega) hjn), mul_zero]
        · exact map_zero _
      · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      symm
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      split_ifs with hmj
      · change (Polynomial.C (Q.coeff j) * Polynomial.X ^ (j - m)).coeff (n - m) = 0
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right_iff.mpr (fun h => by omega), mul_zero]
      · exact map_zero _
  · simp only [hmn, ↓reduceIte]
    exact h0 n (lt_of_not_ge hmn)

private lemma poly_factor_leading_order (Q : Polynomial K₀) (k : ℕ)
    (h0 : ∀ j < k, Q.coeff j = 0) :
    ∃ S : Polynomial K₀,
      Q = Polynomial.X ^ k * (Polynomial.C (Q.coeff k) + Polynomial.X * S) := by
  obtain ⟨R, hR⟩ := poly_eq_X_pow_mul_of_coeff_zero Q k h0
  have hR0 : R.coeff 0 = Q.coeff k := by
    have := congrArg (fun p : Polynomial K₀ => p.coeff k) hR
    simpa [Polynomial.coeff_X_pow_mul'] using this.symm
  have hsub0 : ∀ j < 1, (R - Polynomial.C (Q.coeff k)).coeff j = 0 := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp [hR0]
  obtain ⟨S, hS⟩ := poly_eq_X_pow_mul_of_coeff_zero (R - Polynomial.C (Q.coeff k)) 1 hsub0
  refine ⟨S, ?_⟩
  rw [pow_one] at hS
  have hReq : R = Polynomial.C (Q.coeff k) + Polynomial.X * S := eq_add_of_sub_eq' hS
  conv_lhs => rw [hR, hReq]

private lemma exists_val_max_bound {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v₀ : Valuation K₀ Γ₀) {ι : Type*} (s : Finset ι) (f : ι → K₀) :
    ∃ B : K₀, B ≠ 0 ∧ (1 : Γ₀) ≤ v₀ B ∧ ∀ i ∈ s, v₀ (f i) ≤ v₀ B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨B, hB0, hB1, hB⟩ := ih
    by_cases hle : v₀ (f a) ≤ v₀ B
    · refine ⟨B, hB0, hB1, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hle
      · exact hB i his
    · have hlt : v₀ B < v₀ (f a) := lt_of_not_ge hle
      have hfa0 : f a ≠ 0 := by
        intro h0
        rw [h0, Valuation.map_zero] at hlt
        exact not_lt_of_ge zero_le hlt
      refine ⟨f a, hfa0, hB1.trans hlt.le, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact le_rfl
      · exact (hB i his).trans hlt.le

private lemma exists_poly_eval_bound {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v₀ : Valuation K₀ Γ₀) (R : Polynomial K₀) :
    ∃ B : K₀, B ≠ 0 ∧ (1 : Γ₀) ≤ v₀ B ∧ ∀ ε : K₀, v₀ ε ≤ 1 → v₀ (R.eval ε) ≤ v₀ B := by
  obtain ⟨B, hB0, hB1, hB⟩ := exists_val_max_bound v₀ (Finset.range (R.natDegree + 1)) R.coeff
  refine ⟨B, hB0, hB1, fun ε hε => ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  refine val_finset_sum_le v₀ _ _ fun i hi => ?_
  rw [Valuation.map_mul, Valuation.map_pow]
  calc v₀ (R.coeff i) * v₀ ε ^ i
      ≤ v₀ B * 1 := mul_le_mul' (hB i hi) (pow_le_one' hε i)
    _ = v₀ B := mul_one _

private lemma exists_small_elem_below_list {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v₀ : Valuation K₀ Γ₀) (ht₀ : ∃ t₀ : K₀, v₀ t₀ ≠ 0 ∧ v₀ t₀ < 1)
    (bs : List K₀) (hbs : ∀ b ∈ bs, b ≠ 0) :
    ∃ ε : K₀, ε ≠ 0 ∧ v₀ ε < 1 ∧ ∀ b ∈ bs, v₀ ε < v₀ b := by
  obtain ⟨t₀, ht₀0, ht₀1⟩ := ht₀
  have ht₀_ne : t₀ ≠ 0 := (Valuation.ne_zero_iff v₀).mp ht₀0
  have hmin : ∃ m : K₀, m ≠ 0 ∧ v₀ m ≤ 1 ∧ ∀ b ∈ bs, v₀ m ≤ v₀ b := by
    induction bs with
    | nil => exact ⟨1, one_ne_zero, by simp, by simp⟩
    | cons a l ih =>
      obtain ⟨m, hm0, hm1, hm⟩ := ih (fun b hb => hbs b (List.mem_cons_of_mem a hb))
      have ha0 : a ≠ 0 := hbs a List.mem_cons_self
      by_cases hle : v₀ m ≤ v₀ a
      · refine ⟨m, hm0, hm1, fun b hb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hbl
        · exact hle
        · exact hm b hbl
      · have hlt : v₀ a < v₀ m := lt_of_not_ge hle
        refine ⟨a, ha0, hlt.le.trans hm1, fun b hb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hbl
        · exact le_rfl
        · exact hlt.le.trans (hm b hbl)
  obtain ⟨m, hm0, hm1, hm⟩ := hmin
  refine ⟨m * t₀, mul_ne_zero hm0 ht₀_ne, ?_, ?_⟩
  · rw [Valuation.map_mul]
    calc v₀ m * v₀ t₀ ≤ 1 * v₀ t₀ := mul_le_mul' hm1 le_rfl
      _ = v₀ t₀ := one_mul _
      _ < 1 := ht₀1
  · intro b hb
    rw [Valuation.map_mul]
    have hvm_pos : 0 < v₀ m := zero_lt_iff.mpr ((Valuation.ne_zero_iff v₀).mpr hm0)
    calc v₀ m * v₀ t₀ < v₀ m * 1 := mul_lt_mul_of_pos_left ht₀1 hvm_pos
      _ = v₀ m := mul_one _
      _ ≤ v₀ b := hm b hb

private lemma scaleBivar_toValRing {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v₀ : Valuation K₀ Γ₀) (P : Polynomial (Polynomial K₀)) :
    ∃ (d : K₀) (P_v : Polynomial (Polynomial (ValRing v₀))),
      d ≠ 0 ∧
      P_v.map (Polynomial.mapRingHom (ValRing v₀).subtype) =
        Polynomial.C (Polynomial.C d) * P := by
  let maxInner : ℕ := (Finset.range (P.natDegree + 1)).sup fun i => (P.coeff i).natDegree
  let S : Finset (ℕ × ℕ) := Finset.range (P.natDegree + 1) ×ˢ Finset.range (maxInner + 1)
  obtain ⟨B, hB0, hB1, hB⟩ := exists_val_max_bound v₀ S (fun p => (P.coeff p.1).coeff p.2)
  have hBpos : 0 < v₀ B := zero_lt_iff.mpr ((Valuation.ne_zero_iff v₀).mpr hB0)
  let d : K₀ := B⁻¹
  have hd0 : d ≠ 0 := inv_ne_zero hB0
  have hmem : ∀ i j : ℕ, v₀ (d * (P.coeff i).coeff j) ≤ 1 := by
    intro i j
    by_cases hi : i < P.natDegree + 1
    · by_cases hj : j < (P.coeff i).natDegree + 1
      · have hj' : j < maxInner + 1 := by
          have hle : (P.coeff i).natDegree ≤ maxInner :=
            Finset.le_sup (f := fun k => (P.coeff k).natDegree) (Finset.mem_range.mpr hi)
          omega
        have hleB : v₀ ((P.coeff i).coeff j) ≤ v₀ B :=
          hB (i, j) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj'⟩)
        rw [Valuation.map_mul, map_inv₀]
        calc (v₀ B)⁻¹ * v₀ ((P.coeff i).coeff j)
            ≤ (v₀ B)⁻¹ * v₀ B := mul_le_mul' le_rfl hleB
          _ = 1 := inv_mul_cancel₀ (ne_of_gt hBpos)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (P.coeff i).natDegree < j),
          mul_zero, Valuation.map_zero]
        exact zero_le_one' _
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i),
        Polynomial.coeff_zero, mul_zero, Valuation.map_zero]
      exact zero_le_one' _
  let innerV : ℕ → Polynomial (ValRing v₀) := fun i =>
    ∑ j ∈ Finset.range ((P.coeff i).natDegree + 1),
      Polynomial.C (⟨d * (P.coeff i).coeff j, hmem i j⟩ : ValRing v₀) * Polynomial.X ^ j
  let P_v : Polynomial (Polynomial (ValRing v₀)) :=
    ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.C (innerV i) * Polynomial.X ^ i
  refine ⟨d, P_v, hd0, ?_⟩
  ext i j
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.coe_mapRingHom,
    Polynomial.coeff_map, Polynomial.coeff_C_mul]
  change ((P_v.coeff i).coeff j : K₀) = d * (P.coeff i).coeff j
  by_cases hi : i < P.natDegree + 1
  · have hPvi : P_v.coeff i = innerV i := by
      change Polynomial.lcoeff (Polynomial (ValRing v₀)) i P_v = innerV i
      dsimp only [P_v]
      rw [map_sum, Finset.sum_eq_single i]
      · change (Polynomial.C (innerV i) * Polynomial.X ^ i).coeff i = innerV i
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp
      · intro k _ hki
        change (Polynomial.C (innerV k) * Polynomial.X ^ k).coeff i = 0
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right_iff.mpr (fun h => absurd h.symm hki), mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
    rw [hPvi]
    by_cases hj : j < (P.coeff i).natDegree + 1
    · have hinnerj : (innerV i).coeff j = ⟨d * (P.coeff i).coeff j, hmem i j⟩ := by
        change Polynomial.lcoeff (ValRing v₀) j (innerV i) = _
        dsimp only [innerV]
        rw [map_sum, Finset.sum_eq_single j]
        · change (Polynomial.C (⟨d * (P.coeff i).coeff j, hmem i j⟩ : ValRing v₀) *
            Polynomial.X ^ j).coeff j = _
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp
        · intro k _ hkj
          change (Polynomial.C (⟨d * (P.coeff i).coeff k, hmem i k⟩ : ValRing v₀) *
            Polynomial.X ^ k).coeff j = 0
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ite_eq_right_iff.mpr (fun h => absurd h.symm hkj), mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
      rw [hinnerj]
    · have hinner0 : (innerV i).coeff j = 0 := by
        change Polynomial.lcoeff (ValRing v₀) j (innerV i) = 0
        dsimp only [innerV]
        rw [map_sum]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk' := Finset.mem_range.mp hk
        change (Polynomial.C (⟨d * (P.coeff i).coeff k, hmem i k⟩ : ValRing v₀) *
          Polynomial.X ^ k).coeff j = 0
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right_iff.mpr (fun h => by omega), mul_zero]
      rw [hinner0, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]; rfl
  · have hPv0 : P_v.coeff i = 0 := by
      change Polynomial.lcoeff (Polynomial (ValRing v₀)) i P_v = 0
      dsimp only [P_v]
      rw [map_sum]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      change (Polynomial.C (innerV k) * Polynomial.X ^ k).coeff i = 0
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr (fun h => by omega), mul_zero]
    rw [hPv0, Polynomial.coeff_zero,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i),
      Polynomial.coeff_zero, mul_zero]; rfl

private lemma valRing_bivar_eval_coe {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v₀ : Valuation K₀ Γ₀) (Q_v : Polynomial (Polynomial (ValRing v₀)))
    (ε_v y_v : ValRing v₀) :
    (((Q_v.map (Polynomial.evalRingHom ε_v)).eval y_v : ValRing v₀) : K₀) =
      bivarEvalHom (ε_v : K₀) (y_v : K₀)
        (Q_v.map (Polynomial.mapRingHom (ValRing v₀).subtype)) := by
  induction Q_v using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [Polynomial.map_add, Polynomial.eval_add, Polynomial.map_add, map_add, ← ih₁, ← ih₂]
    rfl
  | monomial i q =>
    simp only [Polynomial.map_monomial, Polynomial.eval_monomial]
    change (((q.eval ε_v : ValRing v₀) : K₀)) * (y_v : K₀) ^ i =
      bivarEvalHom (ε_v : K₀) (y_v : K₀)
        (Polynomial.monomial i (q.map (ValRing v₀).subtype))
    unfold bivarEvalHom
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
    congr 1
    change ((ValRing v₀).subtype (q.eval ε_v)) = (q.map (ValRing v₀).subtype).eval (ε_v : K₀)
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ => simp [Polynomial.map_add, Polynomial.eval_add, map_add, ih₁, ih₂]
    | monomial j c => simp [Polynomial.map_monomial, Polynomial.eval_monomial]

/-- **Bivariate Newton–Hensel Specialization (Pop's Largeness Engine):**
Over ANY nontrivial Henselian valued field `(K₀, v₀)` (arbitrary characteristic, arbitrary value
group — no Archimedean or discreteness assumption!), if `α ∈ K₀[[X]]` with `α(0) = 0` is a
simple root of `P(X, Y) ∈ K₀[X][Y]` (`P(X, α) = 0`, `P_Y(X, α) ≠ 0`) and `H(X, α) ≠ 0` for
finitely many `H ∈ H_list`, then there exist `ε, y ∈ K₀` (`ε ≠ 0`) with `P(ε, y) = 0` and
`H(ε, y) ≠ 0` for every `H ∈ H_list`! -/
theorem bivar_newton_hensel_specialize
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v₀ : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v₀)]
    (ht₀ : ∃ t₀ : K₀, v₀ t₀ ≠ 0 ∧ v₀ t₀ < 1)
    (α : PowerSeries K₀) (hα0 : α.coeff 0 = 0)
    (P : Polynomial (Polynomial K₀))
    (hP_zero : bivarPowerEvalHom α P = 0)
    (hP'_ne : bivarPowerEvalHom α P.derivative ≠ 0)
    (H_list : List (Polynomial (Polynomial K₀)))
    (hH_ne : ∀ H ∈ H_list, bivarPowerEvalHom α H ≠ 0) :
    ∃ ε y : K₀, ε ≠ 0 ∧ bivarEvalHom ε y P = 0 ∧
      ∀ H ∈ H_list, bivarEvalHom ε y H ≠ 0 := by
  classical
  -- Step 1: Scale `P` and every `H ∈ H_list` into `ValRing v₀`
  obtain ⟨d_P, P_v, hd_P0, hP_v⟩ := scaleBivar_toValRing v₀ P
  have hP_scale_zero : bivarPowerEvalHom α (Polynomial.C (Polynomial.C d_P) * P) = 0 := by
    rw [map_mul, hP_zero, mul_zero]
  have hP_scale_deriv :
      (Polynomial.C (Polynomial.C d_P) * P).derivative =
        Polynomial.C (Polynomial.C d_P) * P.derivative := by
    rw [Polynomial.derivative_C_mul]
  have hP_scale_deriv_ne :
      bivarPowerEvalHom α (Polynomial.C (Polynomial.C d_P) * P).derivative ≠ 0 := by
    rw [hP_scale_deriv, map_mul]
    have hdC : bivarPowerEvalHom α (Polynomial.C (Polynomial.C d_P)) = PowerSeries.C d_P := by
      simp [bivarPowerEvalHom, polyToPowerSeries]
    rw [hdC]
    intro h0
    have := congrArg (PowerSeries.C d_P⁻¹ * ·) h0
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hd_P0, map_one, one_mul, mul_zero] at this
    exact hP'_ne this
  -- Scale each `H ∈ H_list` into `ValRing v₀`
  let P' : Polynomial (Polynomial K₀) := Polynomial.C (Polynomial.C d_P) * P
  -- Step 2: Least order `s` of `P'_Y(X, α)` and least order `r_H` of each `H(X, α)`
  have hfind_order : ∀ (g : PowerSeries K₀), g ≠ 0 →
      ∃ k : ℕ, g.coeff k ≠ 0 ∧ ∀ j < k, g.coeff j = 0 := by
    intro g hg
    have hex : ∃ n : ℕ, g.coeff n ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hg (PowerSeries.ext hall)
    exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj => by
      by_contra hne; exact Nat.find_min hex hj hne⟩
  obtain ⟨s, hs_ne, hs_min⟩ := hfind_order (bivarPowerEvalHom α P'.derivative) hP_scale_deriv_ne
  -- Choose `d_H, H_v, r_H` for every `H ∈ H_list`
  let mH := H_list.length
  let H_at : Fin mH → Polynomial (Polynomial K₀) := fun i => H_list.get i
  have hH_at_ne : ∀ i : Fin mH, bivarPowerEvalHom α (H_at i) ≠ 0 :=
    fun i => hH_ne (H_at i) (List.get_mem H_list i)
  choose d_H H_v hd_H0 hH_v using fun i : Fin mH => scaleBivar_toValRing v₀ (H_at i)
  let H' : Fin mH → Polynomial (Polynomial K₀) := fun i => Polynomial.C (Polynomial.C (d_H i)) * H_at i
  have hH'_ne : ∀ i : Fin mH, bivarPowerEvalHom α (H' i) ≠ 0 := by
    intro i
    dsimp only [H']
    rw [map_mul]
    have hdC : bivarPowerEvalHom α (Polynomial.C (Polynomial.C (d_H i))) = PowerSeries.C (d_H i) := by
      simp [bivarPowerEvalHom, polyToPowerSeries]
    rw [hdC]
    intro h0
    have := congrArg (PowerSeries.C (d_H i)⁻¹ * ·) h0
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (hd_H0 i), map_one, one_mul, mul_zero] at this
    exact hH_at_ne i this
  choose r_H hr_ne hr_min using fun i : Fin mH => hfind_order (bivarPowerEvalHom α (H' i)) (hH'_ne i)
  -- Step 3: Truncation degree `M = 2 * s + r_max + 1`
  let r_max : ℕ := Finset.univ.sup r_H
  let M : ℕ := 2 * s + r_max + 1
  let α_M : Polynomial K₀ :=
    ∑ k ∈ Finset.range (M + 1), Polynomial.C (α.coeff k) * Polynomial.X ^ k
  have hαM0 : α_M.coeff 0 = 0 := by
    change Polynomial.lcoeff K₀ 0 α_M = 0
    dsimp only [α_M]
    rw [map_sum, Finset.sum_eq_single 0]
    · change (Polynomial.C (α.coeff 0) * Polynomial.X ^ 0).coeff 0 = 0
      simp [hα0]
    · intro k _ hk0
      change (Polynomial.C (α.coeff k) * Polynomial.X ^ k).coeff 0 = 0
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr (fun h => absurd h.symm hk0), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ M)) hnot
  obtain ⟨α_rem, hαM_fac⟩ := poly_eq_X_pow_mul_of_coeff_zero α_M 1 (by
    intro j hj
    obtain rfl : j = 0 := by omega
    exact hαM0)
  rw [pow_one] at hαM_fac
  -- Factor `Q_P = X^(M+1) * R_P`, `Q_D = X^s * (C c_D + X * S_D)`, `Q_H i = X^(r_H i) * (C c_H i + X * S_H i)`
  let Q_P : Polynomial K₀ := P'.eval₂ (RingHom.id (Polynomial K₀)) α_M
  let Q_D : Polynomial K₀ := P'.derivative.eval₂ (RingHom.id (Polynomial K₀)) α_M
  let Q_H : Fin mH → Polynomial K₀ := fun i => (H' i).eval₂ (RingHom.id (Polynomial K₀)) α_M
  have hQP_zero : ∀ j < M + 1, Q_P.coeff j = 0 := by
    intro j hj
    have h1 := bivarPowerEvalHom_trunc_coeff α M P' j (Nat.lt_succ_iff.mp hj)
    rw [h1, hP_scale_zero, map_zero]
  obtain ⟨R_P, hQP_fac⟩ := poly_eq_X_pow_mul_of_coeff_zero Q_P (M + 1) hQP_zero
  have hQD_zero : ∀ j < s, Q_D.coeff j = 0 := by
    intro j hj
    have h1 := bivarPowerEvalHom_trunc_coeff α M P'.derivative j (by omega)
    rw [h1, hs_min j hj]
  have hcD_ne : Q_D.coeff s ≠ 0 := by
    have h1 := bivarPowerEvalHom_trunc_coeff α M P'.derivative s (by omega)
    rw [h1]; exact hs_ne
  obtain ⟨S_D, hQD_fac⟩ := poly_factor_leading_order Q_D s hQD_zero
  let c_D : K₀ := Q_D.coeff s
  have hQH_zero : ∀ (i : Fin mH) (j : ℕ), j < r_H i → (Q_H i).coeff j = 0 := by
    intro i j hj
    have hri_le : r_H i ≤ r_max := Finset.le_sup (f := r_H) (Finset.mem_univ i)
    have h1 := bivarPowerEvalHom_trunc_coeff α M (H' i) j (by omega)
    rw [h1, hr_min i j hj]
  have hcH_ne : ∀ i : Fin mH, (Q_H i).coeff (r_H i) ≠ 0 := by
    intro i
    have hri_le : r_H i ≤ r_max := Finset.le_sup (f := r_H) (Finset.mem_univ i)
    have h1 := bivarPowerEvalHom_trunc_coeff α M (H' i) (r_H i) (by omega)
    rw [h1]; exact hr_ne i
  choose S_H hQH_fac using fun i : Fin mH => poly_factor_leading_order (Q_H i) (r_H i) (hQH_zero i)
  let c_H : Fin mH → K₀ := fun i => (Q_H i).coeff (r_H i)
  -- Step 4: Collect finite nonzero polynomial-evaluation bounds and pick one tiny `ε ≠ 0`!
  obtain ⟨B_α, hBα0, hBα1, hBα⟩ := exists_poly_eval_bound v₀ α_rem
  obtain ⟨B_P, hBP0, hBP1, hBP⟩ := exists_poly_eval_bound v₀ R_P
  obtain ⟨B_D, hBD0, hBD1, hBD⟩ := exists_poly_eval_bound v₀ S_D
  choose B_H hBH0 hBH1 hBH using fun i : Fin mH => exists_poly_eval_bound v₀ (S_H i)
  let thresholds : List K₀ :=
    [B_α⁻¹, c_D / B_D, c_D ^ 2 / B_P] ++
      (List.finRange mH).flatMap fun i => [c_H i / B_H i, c_D * c_H i / B_P]
  have hthresh_ne : ∀ b ∈ thresholds, b ≠ 0 := by
    intro b hb
    simp only [thresholds, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_finRange, true_and] at hb
    rcases hb with (rfl | rfl | rfl) | ⟨i, rfl | rfl⟩
    · exact inv_ne_zero hBα0
    · exact div_ne_zero hcD_ne hBD0
    · exact div_ne_zero (pow_ne_zero 2 hcD_ne) hBP0
    · exact div_ne_zero (hcH_ne i) (hBH0 i)
    · exact div_ne_zero (mul_ne_zero hcD_ne (hcH_ne i)) hBP0
  obtain ⟨ε, hε0, hε1, hε_lt⟩ := exists_small_elem_below_list v₀ ht₀ thresholds hthresh_ne
  have hvε_pos : 0 < v₀ ε := zero_lt_iff.mpr ((Valuation.ne_zero_iff v₀).mpr hε0)
  -- Helper: check membership of each threshold
  have hε_Bα : v₀ ε < v₀ B_α⁻¹ := hε_lt _ (by simp [thresholds])
  have hε_SD : v₀ ε < v₀ (c_D / B_D) := hε_lt _ (by simp [thresholds])
  have hε_NH : v₀ ε < v₀ (c_D ^ 2 / B_P) := hε_lt _ (by simp [thresholds])
  have hε_SH : ∀ i : Fin mH, v₀ ε < v₀ (c_H i / B_H i) := fun i =>
    hε_lt _ (by simp [thresholds]; exact Or.inr (Or.inr (Or.inr ⟨i, Or.inl rfl⟩)))
  have hε_HH : ∀ i : Fin mH, v₀ ε < v₀ (c_D * c_H i / B_P) := fun i =>
    hε_lt _ (by simp [thresholds]; exact Or.inr (Or.inr (Or.inr ⟨i, Or.inr rfl⟩)))
  -- Step 5: `y₀ = α_M.eval ε ∈ ValRing v₀` and exact valuations of `Q_P(ε)`, `Q_D(ε)`, `Q_H i (ε)`
  let y₀ : K₀ := α_M.eval ε
  have hy₀_mem : v₀ y₀ ≤ 1 := by
    dsimp only [y₀]
    rw [hαM_fac, Polynomial.eval_mul, Polynomial.eval_X, Valuation.map_mul]
    have hBα_pos : 0 < v₀ B_α := zero_lt_iff.mpr ((Valuation.ne_zero_iff v₀).mpr hBα0)
    rw [map_inv₀] at hε_Bα
    calc v₀ ε * v₀ (α_rem.eval ε)
        ≤ v₀ ε * v₀ B_α := mul_le_mul' le_rfl (hBα ε hε1.le)
      _ ≤ (v₀ B_α)⁻¹ * v₀ B_α := mul_le_mul' hε_Bα.le le_rfl
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hBα_pos)
  let ε_v : ValRing v₀ := ⟨ε, hε1.le⟩
  let y₀_v : ValRing v₀ := ⟨y₀, hy₀_mem⟩
  let f_v : Polynomial (ValRing v₀) := P_v.map (Polynomial.evalRingHom ε_v)
  have hf_eval_eq : ((f_v.eval y₀_v : ValRing v₀) : K₀) = Q_P.eval ε := by
    rw [valRing_bivar_eval_coe v₀ P_v ε_v y₀_v, hP_v]
    exact bivarEvalHom_eq_eval_eval₂ ε y₀ P' α_M rfl
  have hf'_eval_eq : ((f_v.derivative.eval y₀_v : ValRing v₀) : K₀) = Q_D.eval ε := by
    have hd : f_v.derivative = P_v.derivative.map (Polynomial.evalRingHom ε_v) := by
      dsimp only [f_v]; rw [Polynomial.derivative_map]
    rw [hd, valRing_bivar_eval_coe v₀ P_v.derivative ε_v y₀_v]
    have hderiv_map : P_v.derivative.map (Polynomial.mapRingHom (ValRing v₀).subtype) = P'.derivative := by
      rw [← Polynomial.derivative_map, hP_v]
    rw [hderiv_map]
    exact bivarEvalHom_eq_eval_eval₂ ε y₀ P'.derivative α_M rfl
  -- Exact valuation `v₀ (Q_D.eval ε) = v₀ c_D * v₀ ε ^ s`
  have hvQD : v₀ (Q_D.eval ε) = v₀ c_D * v₀ ε ^ s := by
    rw [hQD_fac, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      Valuation.map_mul, Valuation.map_pow]
    have hSlt : v₀ (ε * S_D.eval ε) < v₀ c_D := by
      rw [Valuation.map_mul]
      have hBD_pos : 0 < v₀ B_D := zero_lt_iff.mpr ((Valuation.ne_zero_iff v₀).mpr hBD0)
      rw [map_div₀] at hε_SD
      calc v₀ ε * v₀ (S_D.eval ε)
          ≤ v₀ ε * v₀ B_D := mul_le_mul' le_rfl (hBD ε hε1.le)
        _ < (v₀ c_D / v₀ B_D) * v₀ B_D := mul_lt_mul_of_pos_right hε_SD hBD_pos
        _ = v₀ c_D := div_mul_cancel₀ _ (ne_of_gt hBD_pos)
    have hadd : v₀ (c_D + ε * S_D.eval ε) = v₀ c_D := by
      rw [v₀.map_add_of_distinct_val (ne_of_gt hSlt), max_eq_left hSlt.le]
    rw [hadd, mul_comm]
  -- Exact valuation `v₀ ((Q_H i).eval ε) = v₀ (c_H i) * v₀ ε ^ (r_H i)`
  have hvQH : ∀ i : Fin mH, v₀ ((Q_H i).eval ε) = v₀ (c_H i) * v₀ ε ^ (r_H i) := by
    intro i
    rw [hQH_fac i, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      Valuation.map_mul, Valuation.map_pow]
    have hSlt : v₀ (ε * (S_H i).eval ε) < v₀ (c_H i) := by
      rw [Valuation.map_mul]
      have hBH_pos : 0 < v₀ (B_H i) := zero_lt_iff.mpr ((Valuation.ne_zero_iff v₀).mpr (hBH0 i))
      have hlti := hε_SH i
      rw [map_div₀] at hlti
      calc v₀ ε * v₀ ((S_H i).eval ε)
          ≤ v₀ ε * v₀ (B_H i) := mul_le_mul' le_rfl (hBH i ε hε1.le)
        _ < (v₀ (c_H i) / v₀ (B_H i)) * v₀ (B_H i) := mul_lt_mul_of_pos_right hlti hBH_pos
        _ = v₀ (c_H i) := div_mul_cancel₀ _ (ne_of_gt hBH_pos)
    have hadd : v₀ (c_H i + ε * (S_H i).eval ε) = v₀ (c_H i) := by
      rw [v₀.map_add_of_distinct_val (ne_of_gt hSlt), max_eq_left hSlt.le]
    rw [hadd, mul_comm]
  -- Upper bound `v₀ (Q_P.eval ε) ≤ v₀ B_P * v₀ ε ^ (M + 1)`
  have hvQP : v₀ (Q_P.eval ε) ≤ v₀ B_P * v₀ ε ^ (M + 1) := by
    rw [hQP_fac, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Valuation.map_mul, Valuation.map_pow, mul_comm]
    exact mul_le_mul' (hBP ε hε1.le) le_rfl
  -- Step 6: Apply `HigherRV.newton_hensel_lift_with_val` to `f_v` at `y₀_v`!
  have hvcD_pos : 0 < v₀ c_D := zero_lt_iff.mpr ((Valuation.ne_zero_iff v₀).mpr hcD_ne)
  have hvBP_pos : 0 < v₀ B_P := zero_lt_iff.mpr ((Valuation.ne_zero_iff v₀).mpr hBP0)
  have hf'_ne : f_v.derivative.eval y₀_v ≠ 0 := by
    intro h0
    have hK0 : Q_D.eval ε = 0 := by rw [← hf'_eval_eq, h0]; rfl
    have hv0 : v₀ (Q_D.eval ε) = 0 := by rw [hK0, Valuation.map_zero]
    rw [hvQD] at hv0
    exact ne_of_gt (mul_pos hvcD_pos (pow_pos hvε_pos s)) hv0
  have hNH_lt :
      v₀ ((f_v.eval y₀_v : ValRing v₀) : K₀) <
        v₀ ((f_v.derivative.eval y₀_v : ValRing v₀) : K₀) ^ 2 := by
    rw [hf_eval_eq, hf'_eval_eq, hvQD, mul_pow, ← pow_mul, mul_comm s 2]
    have hpow_le : v₀ ε ^ (M + 1) ≤ v₀ ε * v₀ ε ^ (2 * s) := by
      have hexp : M + 1 = 1 + (2 * s) + (r_max + 1) := by dsimp only [M]; omega
      rw [hexp, pow_add, pow_add, pow_one]
      calc v₀ ε * v₀ ε ^ (2 * s) * v₀ ε ^ (r_max + 1)
          ≤ v₀ ε * v₀ ε ^ (2 * s) * 1 := mul_le_mul' le_rfl (pow_le_one' hε1.le _)
        _ = v₀ ε * v₀ ε ^ (2 * s) := mul_one _
    have hNH_base : v₀ B_P * v₀ ε < v₀ c_D ^ 2 := by
      rw [map_div₀, map_pow] at hε_NH
      calc v₀ B_P * v₀ ε < v₀ B_P * (v₀ c_D ^ 2 / v₀ B_P) := mul_lt_mul_of_pos_left hε_NH hvBP_pos
        _ = v₀ c_D ^ 2 := mul_div_cancel₀ _ (ne_of_gt hvBP_pos)
    calc v₀ (Q_P.eval ε)
        ≤ v₀ B_P * v₀ ε ^ (M + 1) := hvQP
      _ ≤ v₀ B_P * (v₀ ε * v₀ ε ^ (2 * s)) := mul_le_mul' le_rfl hpow_le
      _ = (v₀ B_P * v₀ ε) * v₀ ε ^ (2 * s) := (mul_assoc _ _ _).symm
      _ < v₀ c_D ^ 2 * v₀ ε ^ (2 * s) :=
          mul_lt_mul_of_pos_right hNH_base (pow_pos hvε_pos (2 * s))
  obtain ⟨y_v, hy_root, _, hy_dist, _⟩ :=
    HigherRV.newton_hensel_lift_with_val v₀ f_v y₀_v hf'_ne hNH_lt
  -- Step 7: Verify `bivarEvalHom ε y_v P = 0` and `bivarEvalHom ε y_v H ≠ 0` for all `H ∈ H_list`!
  refine ⟨ε, (y_v : K₀), hε0, ?_, ?_⟩
  · have hP'_zero : bivarEvalHom ε (y_v : K₀) P' = 0 := by
      change bivarEvalHom (ε_v : K₀) (y_v : K₀) P' = 0
      dsimp only [P']
      rw [← hP_v, ← valRing_bivar_eval_coe v₀ P_v ε_v y_v]
      change ((f_v.eval y_v : ValRing v₀) : K₀) = 0
      rw [hy_root.eq_zero]; rfl
    dsimp only [P'] at hP'_zero
    rw [map_mul] at hP'_zero
    have hdC : bivarEvalHom ε (y_v : K₀) (Polynomial.C (Polynomial.C d_P)) = d_P := by
      simp [bivarEvalHom]
    rw [hdC] at hP'_zero
    exact (mul_eq_zero.mp hP'_zero).resolve_left hd_P0
  · intro H hH
    obtain ⟨i, hi_eq⟩ := List.mem_iff_get.mp hH
    subst hi_eq
    change bivarEvalHom ε (y_v : K₀) (H_at i) ≠ 0
    -- Prove `bivarEvalHom ε y_v (H' i) ≠ 0` via Lipschitz bound on `H_v i`!
    let h_v : Polynomial (ValRing v₀) := (H_v i).map (Polynomial.evalRingHom ε_v)
    have hdiff_le : v₀ (((h_v.eval y_v : ValRing v₀) : K₀) - ((h_v.eval y₀_v : ValRing v₀) : K₀)) ≤
        v₀ ((y_v : K₀) - (y₀_v : K₀)) := by
      obtain ⟨q_v, hqv⟩ := Polynomial.sub_dvd_eval_sub y_v y₀_v h_v
      have hK : ((h_v.eval y_v : ValRing v₀) : K₀) - ((h_v.eval y₀_v : ValRing v₀) : K₀) =
          ((y_v : K₀) - (y₀_v : K₀)) * (q_v : K₀) := by
        simpa using congrArg (fun z : ValRing v₀ => (z : K₀)) hqv
      rw [hK, Valuation.map_mul]
      calc v₀ ((y_v : K₀) - (y₀_v : K₀)) * v₀ (q_v : K₀)
          ≤ v₀ ((y_v : K₀) - (y₀_v : K₀)) * 1 := mul_le_mul' le_rfl q_v.2
        _ = v₀ ((y_v : K₀) - (y₀_v : K₀)) := mul_one _
    have hh0_eq : ((h_v.eval y₀_v : ValRing v₀) : K₀) = (Q_H i).eval ε := by
      rw [valRing_bivar_eval_coe v₀ (H_v i) ε_v y₀_v, hH_v i]
      exact bivarEvalHom_eq_eval_eval₂ ε y₀ (H' i) α_M rfl
    have hhy_eq : ((h_v.eval y_v : ValRing v₀) : K₀) = bivarEvalHom ε (y_v : K₀) (H' i) := by
      rw [valRing_bivar_eval_coe v₀ (H_v i) ε_v y_v, hH_v i]
    have hdist_lt : v₀ ((y_v : K₀) - (y₀_v : K₀)) < v₀ ((Q_H i).eval ε) := by
      rw [hy_dist, hf_eval_eq, hf'_eval_eq, hvQD, hvQH i]
      have hri_le : r_H i ≤ r_max := Finset.le_sup (f := r_H) (Finset.mem_univ i)
      have hden_pos : 0 < v₀ c_D * v₀ ε ^ s := mul_pos hvcD_pos (pow_pos hvε_pos s)
      rw [div_lt_iff₀ hden_pos]
      have hpow_le : v₀ ε ^ (M + 1) ≤ v₀ ε * v₀ ε ^ (r_H i + s) := by
        have hexp : M + 1 = 1 + (r_H i + s) + (s + (r_max - r_H i) + 1) := by
          dsimp only [M]; omega
        rw [hexp, pow_add, pow_add, pow_one]
        calc v₀ ε * v₀ ε ^ (r_H i + s) * v₀ ε ^ (s + (r_max - r_H i) + 1)
            ≤ v₀ ε * v₀ ε ^ (r_H i + s) * 1 := mul_le_mul' le_rfl (pow_le_one' hε1.le _)
          _ = v₀ ε * v₀ ε ^ (r_H i + s) := mul_one _
      have hbase_lt : v₀ B_P * v₀ ε < v₀ c_D * v₀ (c_H i) := by
        have hlti := hε_HH i
        rw [map_div₀, Valuation.map_mul] at hlti
        calc v₀ B_P * v₀ ε < v₀ B_P * (v₀ c_D * v₀ (c_H i) / v₀ B_P) :=
              mul_lt_mul_of_pos_left hlti hvBP_pos
          _ = v₀ c_D * v₀ (c_H i) := mul_div_cancel₀ _ (ne_of_gt hvBP_pos)
      calc v₀ (Q_P.eval ε)
          ≤ v₀ B_P * v₀ ε ^ (M + 1) := hvQP
        _ ≤ v₀ B_P * (v₀ ε * v₀ ε ^ (r_H i + s)) := mul_le_mul' le_rfl hpow_le
        _ = (v₀ B_P * v₀ ε) * v₀ ε ^ (r_H i + s) := (mul_assoc _ _ _).symm
        _ < (v₀ c_D * v₀ (c_H i)) * v₀ ε ^ (r_H i + s) :=
            mul_lt_mul_of_pos_right hbase_lt (pow_pos hvε_pos (r_H i + s))
        _ = v₀ (c_H i) * v₀ ε ^ r_H i * (v₀ c_D * v₀ ε ^ s) := by
            rw [pow_add, mul_comm (v₀ c_D) (v₀ (c_H i))]
            ac_rfl
    have hdiff_strict :
        v₀ (bivarEvalHom ε (y_v : K₀) (H' i) - (Q_H i).eval ε) < v₀ ((Q_H i).eval ε) := by
      conv_lhs => rw [← hhy_eq, ← hh0_eq]
      exact hdiff_le.trans_lt hdist_lt
    have hvHy_eq : v₀ (bivarEvalHom ε (y_v : K₀) (H' i)) = v₀ ((Q_H i).eval ε) := by
      have hsplit : bivarEvalHom ε (y_v : K₀) (H' i) =
          (Q_H i).eval ε + (bivarEvalHom ε (y_v : K₀) (H' i) - (Q_H i).eval ε) := by ring
      rw [hsplit, v₀.map_add_of_distinct_val (ne_of_gt hdiff_strict), max_eq_left hdiff_strict.le]
    intro hH0
    have hH'0 : bivarEvalHom ε (y_v : K₀) (H' i) = 0 := by
      dsimp only [H']; rw [map_mul, hH0, mul_zero]
    rw [hH'0, Valuation.map_zero, hvQH i] at hvHy_eq
    have hvcH_pos : 0 < v₀ (c_H i) := zero_lt_iff.mpr ((Valuation.ne_zero_iff v₀).mpr (hcH_ne i))
    exact ne_of_gt (mul_pos hvcH_pos (pow_pos hvε_pos (r_H i))) hvHy_eq.symm

private lemma laurent_aeval_piE_props :
    let πL : LaurentSeries K₀ := HahnSeries.single (1 : ℤ) 1
    let E : IntermediateField K₀ (LaurentSeries K₀) :=
      IntermediateField.adjoin K₀ ({πL} : Set (LaurentSeries K₀))
    let πE : E := ⟨πL, IntermediateField.subset_adjoin K₀ _ rfl⟩
    (∀ q : Polynomial K₀, ((Polynomial.aeval πE q : E) : LaurentSeries K₀) = Polynomial.aeval πL q) ∧
    Function.Injective (Polynomial.aeval πE : Polynomial K₀ →ₐ[K₀] E).toRingHom ∧
    (∀ q : Polynomial E,
      ∃ (D : Polynomial K₀) (Q : Polynomial (Polynomial K₀)),
        D ≠ 0 ∧ Q.map (Polynomial.aeval πE).toRingHom = Polynomial.C (Polynomial.aeval πE D) * q) := by
  classical
  let πL : LaurentSeries K₀ := HahnSeries.single (1 : ℤ) 1
  let E : IntermediateField K₀ (LaurentSeries K₀) :=
    IntermediateField.adjoin K₀ ({πL} : Set (LaurentSeries K₀))
  have hπ_mem_E : πL ∈ E := IntermediateField.subset_adjoin K₀ _ rfl
  let πE : E := ⟨πL, hπ_mem_E⟩
  have hcoeff_poly : ∀ (r : Polynomial K₀) (k : ℕ),
      (Polynomial.aeval πL r).coeff (k : ℤ) = r.coeff k := by
    intro r k
    induction r using Polynomial.induction_on' with
    | add r₁ r₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | monomial j c =>
      rw [Polynomial.aeval_monomial, Polynomial.coeff_monomial, laurentSeries_algebraMap_eq_C]
      dsimp only [πL]
      rw [HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow,
        HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_single]
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [Ne.symm hjk]
  have haeval_πL_inj : Function.Injective (Polynomial.aeval πL : Polynomial K₀ →ₐ[K₀] LaurentSeries K₀) := by
    intro q₁ q₂ h
    ext k
    have hk := congrArg (fun s : LaurentSeries K₀ => s.coeff (k : ℤ)) h
    rwa [hcoeff_poly, hcoeff_poly] at hk
  have haeval_πE_coe : ∀ q : Polynomial K₀, ((Polynomial.aeval πE q : E) : LaurentSeries K₀) =
      Polynomial.aeval πL q := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | monomial j c => simp [Polynomial.aeval_monomial, πE]
  have haeval_πE_inj : Function.Injective (Polynomial.aeval πE : Polynomial K₀ →ₐ[K₀] E).toRingHom := by
    intro q₁ q₂ h
    apply haeval_πL_inj
    rw [← haeval_πE_coe, ← haeval_πE_coe]
    exact congrArg Subtype.val h
  have hE_ratio : ∀ z : E, ∃ a b : Polynomial K₀, b ≠ 0 ∧
      Polynomial.aeval πE b * z = Polynomial.aeval πE a := by
    intro z
    let R : IntermediateField K₀ (LaurentSeries K₀) :=
      { carrier := { y | ∃ a b : Polynomial K₀, b ≠ 0 ∧ Polynomial.aeval πL b * y = Polynomial.aeval πL a }
        mul_mem' := by
          rintro y₁ y₂ ⟨a₁, b₁, hb₁, eq₁⟩ ⟨a₂, b₂, hb₂, eq₂⟩
          refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
          rw [map_mul, map_mul]
          calc Polynomial.aeval πL b₁ * Polynomial.aeval πL b₂ * (y₁ * y₂)
              = (Polynomial.aeval πL b₁ * y₁) * (Polynomial.aeval πL b₂ * y₂) := by ring
            _ = Polynomial.aeval πL a₁ * Polynomial.aeval πL a₂ := by rw [eq₁, eq₂]
        add_mem' := by
          rintro y₁ y₂ ⟨a₁, b₁, hb₁, eq₁⟩ ⟨a₂, b₂, hb₂, eq₂⟩
          refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
          rw [map_add, map_mul, map_mul, map_mul]
          calc Polynomial.aeval πL b₁ * Polynomial.aeval πL b₂ * (y₁ + y₂)
              = (Polynomial.aeval πL b₁ * y₁) * Polynomial.aeval πL b₂ +
                (Polynomial.aeval πL b₂ * y₂) * Polynomial.aeval πL b₁ := by ring
            _ = Polynomial.aeval πL a₁ * Polynomial.aeval πL b₂ +
                Polynomial.aeval πL a₂ * Polynomial.aeval πL b₁ := by rw [eq₁, eq₂]
        inv_mem' := by
          rintro y ⟨a, b, hb, eq1⟩
          by_cases ha : a = 0
          · subst ha
            have hbne : Polynomial.aeval πL b ≠ 0 := fun h0 => hb (haeval_πL_inj (h0.trans (map_zero _).symm))
            have hy0 : y = 0 := (mul_eq_zero.mp (eq1.trans (map_zero _))).resolve_left hbne
            subst hy0; exact ⟨0, 1, one_ne_zero, by simp⟩
          · have hane : Polynomial.aeval πL a ≠ 0 := fun h0 => ha (haeval_πL_inj (h0.trans (map_zero _).symm))
            have hy0 : y ≠ 0 := fun h0 => hane (by rw [← eq1, h0, mul_zero])
            refine ⟨b, a, ha, ?_⟩
            rw [← eq1, mul_assoc, mul_inv_cancel₀ hy0, mul_one]
        algebraMap_mem' := fun c => ⟨Polynomial.C c, 1, one_ne_zero, by simp⟩ }
    have hER : E ≤ R := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl
      exact ⟨Polynomial.X, 1, one_ne_zero, by simp⟩
    obtain ⟨a, b, hb, heq⟩ := hER z.2
    refine ⟨a, b, hb, Subtype.ext ?_⟩
    simpa [haeval_πE_coe] using heq
  refine ⟨haeval_πE_coe, haeval_πE_inj, ?_⟩
  intro q
  choose a b hb hab using fun j : Fin (q.natDegree + 1) => hE_ratio (q.coeff j.1)
  let D : Polynomial K₀ := ∏ j : Fin (q.natDegree + 1), b j
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hb j
  let A : Fin (q.natDegree + 1) → Polynomial K₀ := fun j =>
    a j * ∏ k ∈ Finset.univ.erase j, b k
  let Q : Polynomial (Polynomial K₀) :=
    ∑ j : Fin (q.natDegree + 1), Polynomial.C (A j) * Polynomial.X ^ j.1
  refine ⟨D, Q, hD_ne, ?_⟩
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  by_cases hj : j < q.natDegree + 1
  · let jf : Fin (q.natDegree + 1) := ⟨j, hj⟩
    have hQj : Q.coeff j = A jf := by
      change Polynomial.lcoeff (Polynomial K₀) j Q = A jf
      dsimp only [Q]
      rw [map_sum, Finset.sum_eq_single jf]
      · change (Polynomial.C (A jf) * Polynomial.X ^ j).coeff j = A jf
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp
      · intro k _ hkj
        have hne : k.1 ≠ j := fun h => hkj (Fin.ext h)
        change (Polynomial.C (A k) * Polynomial.X ^ k.1).coeff j = 0
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right_iff.mpr (fun h => absurd h.symm hne), mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ jf) hnot
    rw [hQj]
    have hD_split : D = b jf * ∏ k ∈ Finset.univ.erase jf, b k :=
      (Finset.mul_prod_erase Finset.univ b (Finset.mem_univ jf)).symm
    dsimp only [A]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
    rw [hD_split, map_mul, ← hab jf]
    change Polynomial.aeval πE (b jf) * q.coeff j *
        Polynomial.aeval πE (∏ k ∈ Finset.univ.erase jf, b k) =
      Polynomial.aeval πE (b jf) * Polynomial.aeval πE (∏ k ∈ Finset.univ.erase jf, b k) * q.coeff j
    ring
  · have hQ0 : Q.coeff j = 0 := by
      change Polynomial.lcoeff (Polynomial K₀) j Q = 0
      dsimp only [Q]
      rw [map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : k.1 ≠ j := by omega
      change (Polynomial.C (A k) * Polynomial.X ^ k.1).coeff j = 0
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr (fun h => absurd h.symm hne), mul_zero]
    rw [hQ0, map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

private lemma clearSubst_eval_general {n : ℕ}
    (S : Polynomial (Polynomial K₀)) (R : Fin n → Polynomial (Polynomial K₀))
    {A : Type u} [CommRing A] [Algebra K₀ A]
    (φ : Polynomial (Polynomial K₀) →+* A)
    (hφC : ∀ c : K₀, φ (Polynomial.C (Polynomial.C c)) = algebraMap K₀ A c)
    (v : Fin n → A) (hv : ∀ i : Fin n, φ S * v i = φ (R i))
    (q : MvPolynomial (Fin n) K₀) :
    φ (∑ d ∈ q.support,
      Polynomial.C (Polynomial.C (q.coeff d)) *
        S ^ (q.totalDegree - ∑ i : Fin n, d i) *
        ∏ i : Fin n, (R i) ^ (d i)) =
      φ S ^ q.totalDegree * MvPolynomial.aeval v q := by
  have hq_sum : MvPolynomial.aeval v q =
      ∑ d ∈ q.support, algebraMap K₀ A (q.coeff d) * ∏ i : Fin n, v i ^ d i := by
    conv_lhs => rw [q.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [hq_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg_le : ∑ i : Fin n, d i ≤ q.totalDegree := by
    have h1 : d.sum (fun _ e => e) ≤ q.totalDegree :=
      Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ e => e) hd
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
  rw [map_mul, map_mul, hφC, map_pow]
  have hprod : φ (∏ i : Fin n, R i ^ d i) =
      φ S ^ (∑ i : Fin n, d i) * ∏ i : Fin n, v i ^ d i := by
    rw [map_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, ← hv i, mul_pow]
  rw [hprod]
  calc algebraMap K₀ A (q.coeff d) * φ S ^ (q.totalDegree - ∑ i : Fin n, d i) *
        (φ S ^ (∑ i : Fin n, d i) * ∏ i : Fin n, v i ^ d i)
      = (φ S ^ (q.totalDegree - ∑ i : Fin n, d i) * φ S ^ (∑ i : Fin n, d i)) *
        (algebraMap K₀ A (q.coeff d) * ∏ i : Fin n, v i ^ d i) := by ring
    _ = φ S ^ q.totalDegree * (algebraMap K₀ A (q.coeff d) * ∏ i : Fin n, v i ^ d i) := by
        rw [← pow_add, Nat.sub_add_cancel hdeg_le]

/-- **Pop's Largeness for Finite Extensions in `LaurentSeries K₀` (Characteristic `p`):**
Let `(K₀, v₀)` be ANY nontrivial Henselian valued field of prime characteristic `p` (perfect OR
imperfect!). If `x : Fin n → LaurentSeries K₀` consists of elements algebraic over `K₀(πL)`
(`πL = HahnSeries.single 1 1`) satisfying a finite system of polynomial equations `eqs` and
inequations `neqs` over `K₀`, then `(eqs, neqs)` already has a solution `x' : Fin n → K₀`! -/
theorem henselian_specialize_laurent_separable
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v₀ : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v₀)]
    (ht₀ : ∃ t₀ : K₀, v₀ t₀ ≠ 0 ∧ v₀ t₀ < 1)
    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]
    {n : ℕ} (x : Fin n → LaurentSeries K₀)
    (hInt : ∀ i : Fin n, IsIntegral
      (IntermediateField.adjoin K₀ ({HahnSeries.single (1 : ℤ) (1 : K₀)} : Set (LaurentSeries K₀)))
      (x i))
    (eqs neqs : List (MvPolynomial (Fin n) K₀))
    (heqs : ∀ f ∈ eqs, MvPolynomial.aeval x f = 0)
    (hneqs : ∀ g ∈ neqs, MvPolynomial.aeval x g ≠ 0) :
    ∃ x' : Fin n → K₀,
      (∀ f ∈ eqs, MvPolynomial.aeval x' f = 0) ∧
      (∀ g ∈ neqs, MvPolynomial.aeval x' g ≠ 0) := by
  classical
  let πL : LaurentSeries K₀ := HahnSeries.single (1 : ℤ) 1
  let E : IntermediateField K₀ (LaurentSeries K₀) :=
    IntermediateField.adjoin K₀ ({πL} : Set (LaurentSeries K₀))
  have hπ_mem_E : πL ∈ E := IntermediateField.subset_adjoin K₀ _ rfl
  let πE : E := ⟨πL, hπ_mem_E⟩
  obtain ⟨haeval_πE_coe, haeval_πE_inj, hclear_polyE⟩ := laurent_aeval_piE_props (K₀ := K₀)
  -- Step 1: Primitive element `β` of `L = E(x_0, ..., x_{n-1})` over `E` (unconditionally separable!)
  let L : IntermediateField E (LaurentSeries K₀) := IntermediateField.adjoin E (Set.range x)
  have : Finite (Set.range x) := Set.finite_range x
  have : FiniteDimensional E L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i, rfl⟩; exact hInt i)
  have : Algebra.IsIntegral E L := Algebra.IsIntegral.of_finite E L
  have : Algebra.IsSeparable E L := ⟨fun z => by
    have hz_int : IsIntegral E (z : LaurentSeries K₀) :=
      (Algebra.IsIntegral.isIntegral z).map L.val
    have hsep : (minpoly E (z : LaurentSeries K₀)).Separable :=
      laurentSeries_isSeparable_elem p hz_int
    have hmin_eq : minpoly E (z : LaurentSeries K₀) = minpoly E z :=
      minpoly.algHom_eq L.val Subtype.val_injective z
    rwa [hmin_eq] at hsep⟩
  obtain ⟨β_L, hβ_prim⟩ := Field.exists_primitive_element E L
  let β : LaurentSeries K₀ := (β_L : LaurentSeries K₀)
  -- Step 2: Shift `β` by a power of `πL ∈ Eˣ` to obtain `α_ps ∈ K₀[[X]]` with `α_ps.coeff 0 = 0`!
  let α_ps : PowerSeries K₀ := PowerSeries.X * β.powerSeriesPart
  have hα0 : α_ps.coeff 0 = 0 := by
    dsimp only [α_ps]
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul]
  let α : LaurentSeries K₀ := HahnSeries.ofPowerSeries ℤ K₀ α_ps
  have hofPS_inj : Function.Injective (HahnSeries.ofPowerSeries ℤ K₀) := by
    intro a b h
    ext k
    have hk := congrArg (fun s : LaurentSeries K₀ => s.coeff (k : ℤ)) h
    simpa [HahnSeries.ofPowerSeries_apply_coeff] using hk
  have hα_eq_shift : α = πL ^ (1 - β.order) * β := by
    have hπpow : ∀ m : ℕ, πL ^ m = HahnSeries.single (m : ℤ) (1 : K₀) := by
      intro m; dsimp only [πL]
      rw [HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow]
    have hπzpow : ∀ k : ℤ, πL ^ k = HahnSeries.single k (1 : K₀) := by
      intro k
      rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
      · rw [zpow_natCast]; exact hπpow m
      · rw [zpow_neg, zpow_natCast]
        symm
        apply eq_inv_of_mul_eq_one_left
        rw [hπpow m, HahnSeries.single_mul_single, mul_one, neg_add_cancel, HahnSeries.single_zero_one]
    calc α
        = HahnSeries.single (1 : ℤ) (1 : K₀) * HahnSeries.ofPowerSeries ℤ K₀ β.powerSeriesPart := by
          dsimp only [α, α_ps]; rw [map_mul, HahnSeries.ofPowerSeries_X]
      _ = HahnSeries.single (1 - β.order) (1 : K₀) *
          (HahnSeries.single β.order (1 : K₀) * HahnSeries.ofPowerSeries ℤ K₀ β.powerSeriesPart) := by
          rw [← mul_assoc, HahnSeries.single_mul_single, mul_one, sub_add_cancel]
      _ = πL ^ (1 - β.order) * β := by
          rw [hπzpow, LaurentSeries.single_order_mul_powerSeriesPart]
  have hπL_ne : πL ≠ 0 := by
    intro h0
    have := congrArg (fun s : LaurentSeries K₀ => s.coeff 1) h0
    simp [πL] at this
  have hshift_mem_E : πL ^ (1 - β.order) ∈ E := zpow_mem hπ_mem_E _
  have hshift_ne : πL ^ (1 - β.order) ≠ 0 := zpow_ne_zero _ hπL_ne
  have hβ_mem_Eα : β ∈ IntermediateField.adjoin E ({α} : Set (LaurentSeries K₀)) := by
    have h1 : β = (πL ^ (1 - β.order))⁻¹ * α := by
      rw [hα_eq_shift, ← mul_assoc, inv_mul_cancel₀ hshift_ne, one_mul]
    rw [h1]
    exact (IntermediateField.adjoin E {α}).mul_mem
      ((IntermediateField.adjoin E {α}).algebraMap_mem ⟨(πL ^ (1 - β.order))⁻¹, E.inv_mem hshift_mem_E⟩)
      (IntermediateField.subset_adjoin E _ rfl)
  have hx_mem_Eα : ∀ i : Fin n, x i ∈ IntermediateField.adjoin E ({α} : Set (LaurentSeries K₀)) := by
    intro i
    have hxi_L : x i ∈ L := IntermediateField.subset_adjoin E _ ⟨i, rfl⟩
    let xiL : L := ⟨x i, hxi_L⟩
    have hxi_mem_top : xiL ∈ (IntermediateField.adjoin E ({β_L} : Set L)) := by
      rw [hβ_prim]; trivial
    have hsub : IntermediateField.adjoin E ({β} : Set (LaurentSeries K₀)) ≤
        IntermediateField.adjoin E ({α} : Set (LaurentSeries K₀)) := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl; exact hβ_mem_Eα
    apply hsub
    have himg : xiL ∈ IntermediateField.adjoin E ({β_L} : Set L) := hxi_mem_top
    rw [IntermediateField.mem_adjoin_simple_iff] at himg ⊢
    obtain ⟨r, s, hrs⟩ := himg
    refine ⟨r, s, ?_⟩
    have hcoe := congrArg (L.val : L → LaurentSeries K₀) hrs
    rw [map_div₀, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply] at hcoe
    exact hcoe
  have hα_int : IsIntegral E α := by
    rw [hα_eq_shift]
    have hβ_int : IsIntegral E β := (Algebra.IsIntegral.isIntegral β_L).map L.val
    exact (isIntegral_algebraMap (x := (⟨πL ^ (1 - β.order), hshift_mem_E⟩ : E))).mul hβ_int
  have hα_sep : (minpoly E α).Separable := laurentSeries_isSeparable_elem p hα_int
  -- Step 3: Clear denominators of `f_min = minpoly E α` into `P : Polynomial (Polynomial K₀)`
  let f_min : Polynomial E := minpoly E α
  obtain ⟨D_P, P, hDP_ne, hP_map⟩ := hclear_polyE f_min
  have hbivar_eq_eval : ∀ Q : Polynomial (Polynomial K₀),
      HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α_ps Q) =
        Polynomial.aeval α (Q.map (Polynomial.aeval πE).toRingHom) := by
    intro Q
    rw [ofPowerSeries_bivarPowerEvalHom]
    induction Q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      rw [Polynomial.eval₂_add, Polynomial.map_add, map_add, ih₁, ih₂]
    | monomial j c =>
      simp only [Polynomial.eval₂_monomial, Polynomial.map_monomial, Polynomial.aeval_monomial]
      change Polynomial.aeval πL c * α ^ j = ((Polynomial.aeval πE c : E) : LaurentSeries K₀) * α ^ j
      rw [haeval_πE_coe]
  have hDP_aeval_ne : (Polynomial.aeval πE D_P : E) ≠ 0 :=
    fun h0 => hDP_ne (haeval_πE_inj (h0.trans (map_zero _).symm))
  have hP_zero : bivarPowerEvalHom α_ps P = 0 := by
    apply hofPS_inj
    rw [map_zero, hbivar_eq_eval, hP_map, map_mul, Polynomial.aeval_C, minpoly.aeval E α, mul_zero]
  have hP'_ne : bivarPowerEvalHom α_ps P.derivative ≠ 0 := by
    intro h0
    have h1 := congrArg (HahnSeries.ofPowerSeries ℤ K₀) h0
    rw [map_zero, hbivar_eq_eval, ← Polynomial.derivative_map, hP_map,
      Polynomial.derivative_C_mul, map_mul, Polynomial.aeval_C] at h1
    have hDne : ((Polynomial.aeval πE D_P : E) : LaurentSeries K₀) ≠ 0 := by
      intro h0'; exact hDP_aeval_ne (Subtype.ext h0')
    have hderiv_zero : Polynomial.aeval α f_min.derivative = 0 :=
      (mul_eq_zero.mp h1).resolve_left hDne
    have hdvd : f_min ∣ f_min.derivative := minpoly.dvd E α hderiv_zero
    have hderiv_ne : f_min.derivative ≠ 0 :=
      (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hα_int)).mp hα_sep
    have hle : f_min.natDegree ≤ f_min.derivative.natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hderiv_ne
    have hlt : f_min.derivative.natDegree < f_min.natDegree :=
      Polynomial.natDegree_derivative_lt (minpoly.natDegree_pos hα_int).ne'
    omega
  -- Step 4: Express each `x i = R i (πL, α) / S(πL, α)` with common nonzero `S : Polynomial (Polynomial K₀)`
  have hx_frac : ∀ i : Fin n,
      ∃ R_i S_i : Polynomial (Polynomial K₀),
        bivarPowerEvalHom α_ps S_i ≠ 0 ∧
        HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α_ps S_i) * x i =
          HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α_ps R_i) := by
    intro i
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff E (x i)).mp (hx_mem_Eα i)
    by_cases hs0 : Polynomial.aeval α s = 0
    · rw [hs0, div_zero] at hrs
      refine ⟨0, 1, by simp, ?_⟩
      simp [hrs]
    · obtain ⟨D_r, R_i, hDr, hRi⟩ := hclear_polyE r
      obtain ⟨D_s, S_i, hDs, hSi⟩ := hclear_polyE s
      refine ⟨Polynomial.C D_s * R_i, Polynomial.C D_r * S_i, ?_, ?_⟩
      · intro h0
        have h1 := congrArg (HahnSeries.ofPowerSeries ℤ K₀) h0
        rw [map_zero, hbivar_eq_eval, Polynomial.map_mul, Polynomial.map_C, hSi,
          map_mul, map_mul, Polynomial.aeval_C, Polynomial.aeval_C] at h1
        have hDr_ne : ((Polynomial.aeval πE D_r : E) : LaurentSeries K₀) ≠ 0 := fun h =>
          hDr (haeval_πE_inj ((Subtype.ext h).trans (map_zero _).symm))
        have hDs_ne : ((Polynomial.aeval πE D_s : E) : LaurentSeries K₀) ≠ 0 := fun h =>
          hDs (haeval_πE_inj ((Subtype.ext h).trans (map_zero _).symm))
        exact hs0 ((mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hDr_ne)).resolve_left hDs_ne)
      · rw [hbivar_eq_eval, hbivar_eq_eval, Polynomial.map_mul, Polynomial.map_C, hSi,
          Polynomial.map_mul, Polynomial.map_C, hRi, map_mul, map_mul, map_mul, map_mul,
          Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_C,
          hrs]
        have hmul : Polynomial.aeval α s * (Polynomial.aeval α r / Polynomial.aeval α s) =
            Polynomial.aeval α r := mul_div_cancel₀ _ hs0
        calc ((Polynomial.aeval πE D_r : E) : LaurentSeries K₀) *
              (((Polynomial.aeval πE D_s : E) : LaurentSeries K₀) * Polynomial.aeval α s) *
              (Polynomial.aeval α r / Polynomial.aeval α s)
            = ((Polynomial.aeval πE D_s : E) : LaurentSeries K₀) *
                (((Polynomial.aeval πE D_r : E) : LaurentSeries K₀) *
                  (Polynomial.aeval α s * (Polynomial.aeval α r / Polynomial.aeval α s))) := by ring
          _ = ((Polynomial.aeval πE D_s : E) : LaurentSeries K₀) *
                (((Polynomial.aeval πE D_r : E) : LaurentSeries K₀) * Polynomial.aeval α r) := by rw [hmul]
  choose R_raw S_raw hS_raw_ne hRS_raw using hx_frac
  let S : Polynomial (Polynomial K₀) := ∏ i : Fin n, S_raw i
  let R : Fin n → Polynomial (Polynomial K₀) := fun i =>
    R_raw i * ∏ j ∈ Finset.univ.erase i, S_raw j
  have hS_ne : bivarPowerEvalHom α_ps S ≠ 0 := by
    dsimp only [S]; rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hS_raw_ne i
  have hRS : ∀ i : Fin n,
      HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α_ps S) * x i =
        HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α_ps (R i)) := by
    intro i
    have hS_split : S = S_raw i * ∏ j ∈ Finset.univ.erase i, S_raw j :=
      (Finset.mul_prod_erase Finset.univ S_raw (Finset.mem_univ i)).symm
    dsimp only [R]
    conv_lhs => rw [hS_split]
    rw [map_mul, map_mul, map_mul, map_mul]
    calc HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α_ps (S_raw i)) *
          HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α_ps (∏ j ∈ Finset.univ.erase i, S_raw j)) * x i
        = (HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α_ps (S_raw i)) * x i) *
          HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α_ps (∏ j ∈ Finset.univ.erase i, S_raw j)) := by ring
      _ = HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α_ps (R_raw i)) *
          HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α_ps (∏ j ∈ Finset.univ.erase i, S_raw j)) := by
          rw [hRS_raw i]
  -- Step 5: Denominator-cleared substitution `clearSubst q` for every `q : MvPolynomial (Fin n) K₀`
  let clearSubst : MvPolynomial (Fin n) K₀ → Polynomial (Polynomial K₀) := fun q =>
    ∑ d ∈ q.support,
      Polynomial.C (Polynomial.C (q.coeff d)) *
        S ^ (q.totalDegree - ∑ i : Fin n, d i) *
        ∏ i : Fin n, (R i) ^ (d i)
  let φL : Polynomial (Polynomial K₀) →+* LaurentSeries K₀ :=
    (HahnSeries.ofPowerSeries ℤ K₀).comp (bivarPowerEvalHom α_ps)
  have hφL_C : ∀ c : K₀, φL (Polynomial.C (Polynomial.C c)) = algebraMap K₀ (LaurentSeries K₀) c := by
    intro c
    simp only [φL, RingHom.comp_apply, bivarPowerEvalHom, polyToPowerSeries,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    rfl
  have hclear_L : ∀ q : MvPolynomial (Fin n) K₀,
      HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α_ps (clearSubst q)) =
        (HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α_ps S)) ^ q.totalDegree *
          MvPolynomial.aeval x q :=
    fun q => clearSubst_eval_general S R φL hφL_C x hRS q
  -- Step 6: For each `f ∈ eqs`, lift `f_min ∣ (clearSubst f).map (aeval πE)` to `C B_f * clearSubst f = P * Q_f`
  have hmin_dvd : ∀ Q : Polynomial (Polynomial K₀),
      bivarPowerEvalHom α_ps Q = 0 →
      ∃ (B_f : Polynomial K₀) (Q_f : Polynomial (Polynomial K₀)),
        B_f ≠ 0 ∧ Polynomial.C B_f * Q = P * Q_f := by
    intro Q hQ0
    have hvan : Polynomial.aeval α (Q.map (Polynomial.aeval πE).toRingHom) = 0 := by
      rw [← hbivar_eq_eval, hQ0, map_zero]
    obtain ⟨G_f, hGf⟩ := minpoly.dvd E α hvan
    obtain ⟨D_G, Q_f, hDG_ne, hQf⟩ := hclear_polyE G_f
    refine ⟨D_P * D_G, Q_f, mul_ne_zero hDP_ne hDG_ne, ?_⟩
    apply Polynomial.map_injective (Polynomial.aeval πE).toRingHom haeval_πE_inj
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul, hGf, hP_map, hQf]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
    ring
  have heq_factor : ∀ f ∈ eqs, ∃ (B_f : Polynomial K₀) (Q_f : Polynomial (Polynomial K₀)),
      B_f ≠ 0 ∧ Polynomial.C B_f * clearSubst f = P * Q_f := by
    intro f hf
    refine hmin_dvd (clearSubst f) ?_
    apply hofPS_inj
    rw [map_zero, hclear_L f, heqs f hf, mul_zero]
  -- Build `H_list` = `[S] ++ [C B_f | f ∈ eqs] ++ [clearSubst g | g ∈ neqs]`
  let mE := eqs.length
  let eq_at : Fin mE → MvPolynomial (Fin n) K₀ := fun i => eqs.get i
  choose B_f Q_f hBf_ne hBf_eq using fun i : Fin mE => heq_factor (eq_at i) (List.get_mem eqs i)
  let H_list : List (Polynomial (Polynomial K₀)) :=
    S :: ((List.finRange mE).map (fun i => Polynomial.C (B_f i)) ++ neqs.map clearSubst)
  have hH_list_ne : ∀ H ∈ H_list, bivarPowerEvalHom α_ps H ≠ 0 := by
    intro H hH
    simp only [H_list, List.mem_cons, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hH
    rcases hH with rfl | ⟨i, rfl⟩ | ⟨g, hg, rfl⟩
    · exact hS_ne
    · intro h0
      have h1 : polyToPowerSeries (B_f i) = 0 := by simpa [bivarPowerEvalHom] using h0
      exact hBf_ne i (polyToPowerSeries_injective (h1.trans (map_zero _).symm))
    · intro h0
      have h1 := congrArg (HahnSeries.ofPowerSeries ℤ K₀) h0
      rw [map_zero, hclear_L g] at h1
      have hSL_ne : HahnSeries.ofPowerSeries ℤ K₀ (bivarPowerEvalHom α_ps S) ≠ 0 :=
        fun h => hS_ne (hofPS_inj (h.trans (map_zero _).symm))
      exact hneqs g hg ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hSL_ne))
  -- Step 7: Apply `bivar_newton_hensel_specialize`!
  obtain ⟨ε, y, _, hP_εy, hH_εy⟩ :=
    bivar_newton_hensel_specialize v₀ ht₀ α_ps hα0 P hP_zero hP'_ne H_list hH_list_ne
  have hS_εy : bivarEvalHom ε y S ≠ 0 := hH_εy S (by simp [H_list])
  let x' : Fin n → K₀ := fun i => bivarEvalHom ε y (R i) / bivarEvalHom ε y S
  have hclear_εy : ∀ q : MvPolynomial (Fin n) K₀,
      bivarEvalHom ε y (clearSubst q) =
        bivarEvalHom ε y S ^ q.totalDegree * MvPolynomial.aeval x' q := by
    intro q
    refine clearSubst_eval_general S R (bivarEvalHom ε y) (fun c => by simp [bivarEvalHom]) x' ?_ q
    intro i; dsimp only [x']; exact mul_div_cancel₀ _ hS_εy
  refine ⟨x', ?_, ?_⟩
  · intro f hf
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hf
    have hBf_εy : bivarEvalHom ε y (Polynomial.C (B_f i)) ≠ 0 :=
      hH_εy _ (by simp [H_list])
    have hprod0 : bivarEvalHom ε y (Polynomial.C (B_f i)) * bivarEvalHom ε y (clearSubst (eq_at i)) = 0 := by
      rw [← map_mul, hBf_eq i, map_mul, hP_εy, zero_mul]
    have hcl0 : bivarEvalHom ε y (clearSubst (eq_at i)) = 0 :=
      (mul_eq_zero.mp hprod0).resolve_left hBf_εy
    rw [hclear_εy] at hcl0
    exact (mul_eq_zero.mp hcl0).resolve_left (pow_ne_zero _ hS_εy)
  · intro g hg
    have hcl_ne : bivarEvalHom ε y (clearSubst g) ≠ 0 :=
      hH_εy _ (by simp [H_list]; exact Or.inr (Or.inr ⟨g, hg, rfl⟩))
    rw [hclear_εy] at hcl_ne
    exact right_ne_zero_of_mul hcl_ne

/-- **Complete Dimension-1 Local Uniformization & Specialization Transfer (Pure-Ring):**
Let `(K₀, v₀)` be ANY nontrivial Henselian valued field of prime characteristic `p`, and let
`(M, w)` be ANY valued field extension of `K₀` on which `w` is trivial on `K₀` and `K₀` surjects
onto the residue field `k_w(M)` (e.g., `w = stdCoarsen vM tM` on `M = H*` over `K₀ = σ(F_p((t)))`).
Then EVERY finite pure-ring system `(eqs, neqs)` over `K₀` solved by a tuple `a : Fin n → M` with
`Algebra.trdeg K₀ K₀(a_0, ..., a_{n-1}) ≤ 1` already has a solution `a' : Fin n → K₀`! -/
theorem dimOne_localUniformization_transfer
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    {M : Type u} [Field M] [Algebra K₀ M]
    {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]
    (v₀ : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v₀)]
    (ht₀ : ∃ t₀ : K₀, v₀ t₀ ≠ 0 ∧ v₀ t₀ < 1)
    (p : ℕ) [Fact p.Prime] [CharP K₀ p]
    (w : Valuation M Γw)
    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ M c) = 1)
    (hres : ∀ a : M, w a ≤ 1 → ∃ c : K₀, w (a - algebraMap K₀ M c) < 1)
    {n : ℕ} (a : Fin n → M)
    (htrdeg : Algebra.trdeg K₀ (IntermediateField.adjoin K₀ (Set.range a)) ≤ 1)
    (eqs neqs : List (MvPolynomial (Fin n) K₀))
    (heqs : ∀ f ∈ eqs, MvPolynomial.aeval a f = 0)
    (hneqs : ∀ g ∈ neqs, MvPolynomial.aeval a g ≠ 0) :
    ∃ a' : Fin n → K₀,
      (∀ f ∈ eqs, MvPolynomial.aeval a' f = 0) ∧
      (∀ g ∈ neqs, MvPolynomial.aeval a' g ≠ 0) := by
  classical
  let F : IntermediateField K₀ M := IntermediateField.adjoin K₀ (Set.range a)
  let wF : Valuation F Γw := w.comap F.val.toRingHom
  have htrivF : ∀ c : K₀, c ≠ 0 → wF (algebraMap K₀ F c) = 1 :=
    fun c hc => htriv c hc
  have hresF : ∀ z : F, wF z ≤ 1 → ∃ c : K₀, wF (z - algebraMap K₀ F c) < 1 :=
    fun z hz => hres z.1 hz
  have hfg : ∃ S : Finset F, IntermediateField.adjoin K₀ (S : Set F) = ⊤ := by
    refine ⟨Finset.univ.image (fun i : Fin n =>
      (⟨a i, IntermediateField.subset_adjoin K₀ _ ⟨i, rfl⟩⟩ : F)), ?_⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, eq_top_iff]
    intro z _
    have hz : z.1 ∈ F := z.2
    let G : IntermediateField K₀ M :=
      (IntermediateField.adjoin K₀ (Set.range (fun i : Fin n =>
        (⟨a i, IntermediateField.subset_adjoin K₀ _ ⟨i, rfl⟩⟩ : F)))).map F.val
    have hFG : F ≤ G := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨a i, IntermediateField.subset_adjoin K₀ _ ⟨i, rfl⟩⟩,
        IntermediateField.subset_adjoin K₀ _ ⟨i, rfl⟩, rfl⟩
    obtain ⟨z', hz', hval⟩ := hFG hz
    have : z' = z := Subtype.ext hval
    rwa [← this]
  have haeval_map : ∀ {A B : Type u} [CommRing A] [CommRing B] [Algebra K₀ A] [Algebra K₀ B]
      (f : A →ₐ[K₀] B) (v : Fin n → A) (q : MvPolynomial (Fin n) K₀),
      f (MvPolynomial.aeval v q) = MvPolynomial.aeval (f ∘ v) q := by
    intro A B _ _ _ _ f v q
    induction q using MvPolynomial.induction_on with
    | C c => simp
    | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | mul_X p₁ i ih => simp [map_mul, ih]
  rcases dimOne_val_discrete_or_trivial wF htrivF hresF hfg htrdeg with
    hF_eq_K₀ | ⟨π, hπ0, hπ_lt, hπ_max, hπ_gen⟩
  · -- Case 1: `wF` is trivial on `F` ⟹ `F = K₀`!
    have ha_in_K₀ : ∀ i : Fin n, ∃ c : K₀, algebraMap K₀ M c = a i := by
      intro i
      obtain ⟨c, hc⟩ := hF_eq_K₀ ⟨a i, IntermediateField.subset_adjoin K₀ _ ⟨i, rfl⟩⟩
      exact ⟨c, congrArg Subtype.val hc⟩
    choose a' ha' using ha_in_K₀
    have ha_eq : a = algebraMap K₀ M ∘ a' := funext fun i => (ha' i).symm
    refine ⟨a', ?_, ?_⟩
    · intro f hf
      have h0 := heqs f hf
      rw [ha_eq] at h0
      have hmap : algebraMap K₀ M (MvPolynomial.aeval a' f) = MvPolynomial.aeval (algebraMap K₀ M ∘ a') f :=
        haeval_map (Algebra.ofId K₀ M) a' f
      rw [← hmap] at h0
      exact (algebraMap K₀ M).injective (h0.trans (map_zero _).symm)
    · intro g hg h0
      apply hneqs g hg
      have hmap : algebraMap K₀ M (MvPolynomial.aeval a' g) = MvPolynomial.aeval (algebraMap K₀ M ∘ a') g :=
        haeval_map (Algebra.ofId K₀ M) a' g
      rw [ha_eq, ← hmap, h0, map_zero]
  · -- Case 2: `wF` is discrete with uniformizer `π` ⟹ embed `F ↪ K₀((πL))` and specialize via Newton–Hensel!
    let ι : F →ₐ[K₀] LaurentSeries K₀ := dimOneToLaurent wF htrivF hπ0 hπ_lt hπ_max hπ_gen hresF
    have hιπ : ι π = HahnSeries.single (1 : ℤ) 1 :=
      dimOneToLaurent_uniformizer wF htrivF hπ0 hπ_lt hπ_max hπ_gen hresF
    have hπ_trans : Transcendental K₀ π :=
      transcendental_of_val_lt_one_trivial_base wF htrivF hπ0 hπ_lt
    have : FiniteDimensional (IntermediateField.adjoin K₀ ({π} : Set F)) F :=
      finiteDimensional_over_adjoin_of_fg_trdeg_le_one hfg htrdeg hπ_trans
    have : Algebra.IsIntegral (IntermediateField.adjoin K₀ ({π} : Set F)) F :=
      Algebra.IsIntegral.of_finite _ _
    let x : Fin n → LaurentSeries K₀ := fun i =>
      ι ⟨a i, IntermediateField.subset_adjoin K₀ _ ⟨i, rfl⟩⟩
    have hx_int : ∀ i : Fin n, IsIntegral
        (IntermediateField.adjoin K₀ ({HahnSeries.single (1 : ℤ) (1 : K₀)} : Set (LaurentSeries K₀)))
        (x i) := by
      intro i
      let aiF : F := ⟨a i, IntermediateField.subset_adjoin K₀ _ ⟨i, rfl⟩⟩
      have hai_int : IsIntegral (IntermediateField.adjoin K₀ ({π} : Set F)) aiF :=
        Algebra.IsIntegral.isIntegral aiF
      obtain ⟨q, hq_monic, hq_eval⟩ := hai_int
      let E_F := IntermediateField.adjoin K₀ ({π} : Set F)
      let E_L := IntermediateField.adjoin K₀ ({HahnSeries.single (1 : ℤ) (1 : K₀)} : Set (LaurentSeries K₀))
      have hι_mem : ∀ z : E_F, ι z.1 ∈ E_L := by
        intro z
        have hle : E_F.map ι ≤ E_L := by
          rw [IntermediateField.map_le_iff_le_comap, IntermediateField.adjoin_le_iff]
          rintro y hy
          rw [Set.mem_singleton_iff] at hy
          change ι y ∈ E_L
          rw [hy, hιπ]
          exact IntermediateField.subset_adjoin K₀ _ rfl
        exact hle ⟨z.1, z.2, rfl⟩
      let φE : E_F →+* E_L :=
        { toFun := fun z => ⟨ι z.1, hι_mem z⟩
          map_one' := Subtype.ext (map_one ι)
          map_mul' := fun z₁ z₂ => Subtype.ext (map_mul ι z₁.1 z₂.1)
          map_zero' := Subtype.ext (map_zero ι)
          map_add' := fun z₁ z₂ => Subtype.ext (map_add ι z₁.1 z₂.1) }
      refine ⟨q.map φE, hq_monic.map φE, ?_⟩
      have hcomm : ∀ r : Polynomial E_F,
          Polynomial.eval₂ (algebraMap E_L (LaurentSeries K₀)) (x i) (r.map φE) =
            ι (Polynomial.eval₂ (algebraMap E_F F) aiF r) := by
        intro r
        induction r using Polynomial.induction_on' with
        | add p₁ p₂ ih₁ ih₂ =>
          simp only [Polynomial.map_add, Polynomial.eval₂_add, map_add, ih₁, ih₂]
        | monomial j c =>
          simp only [Polynomial.map_monomial, Polynomial.eval₂_monomial, map_mul, map_pow]
          rfl
      rw [hcomm q, hq_eval, map_zero]
    let aF : Fin n → F := fun i => ⟨a i, IntermediateField.subset_adjoin K₀ _ ⟨i, rfl⟩⟩
    have hx_eqs : ∀ f ∈ eqs, MvPolynomial.aeval x f = 0 := by
      intro f hf
      have hF : MvPolynomial.aeval aF f = 0 := by
        apply F.val.injective
        change F.val (MvPolynomial.aeval aF f) = 0
        rw [haeval_map F.val aF f]
        exact heqs f hf
      change MvPolynomial.aeval (ι ∘ aF) f = 0
      rw [← haeval_map ι aF f, hF, map_zero]
    have hx_neqs : ∀ g ∈ neqs, MvPolynomial.aeval x g ≠ 0 := by
      intro g hg h0
      apply hneqs g hg
      change MvPolynomial.aeval (ι ∘ aF) g = 0 at h0
      rw [← haeval_map ι aF g] at h0
      have hF0 := ι.injective (h0.trans (map_zero ι).symm)
      have hM0 : F.val (MvPolynomial.aeval aF g) = 0 := by rw [hF0, map_zero]
      rw [haeval_map F.val aF g] at hM0
      exact hM0
    exact henselian_specialize_laurent_separable v₀ ht₀ p x hx_int eqs neqs hx_eqs hx_neqs

/-- For any valued embedding `σ : K →+* M` sending a rank-1 generator `tK` of `(K, vK)` to a
maximal uniformizer `tM` of `(M, vM)`, the standard coarsening `stdCoarsen vM tM` is **trivial**
on `σ(K)`. -/
theorem stdCoarsen_trivial_of_zpowers
    {K M : Type*} [Field K] [Field M]
    {ΓK ΓM : Type*} [LinearOrderedCommGroupWithZero ΓK] [LinearOrderedCommGroupWithZero ΓM]
    (vK : Valuation K ΓK) (vM : Valuation M ΓM)
    {tK : K} {tM : M} (htK0 : vK tK ≠ 0)
    (htM0 : vM tM ≠ 0) (htM_lt : Units.mk0 (vM tM) htM0 < 1)
    (hM_max : ∀ γ : ValGroup ΓM, γ < 1 → γ ≤ Units.mk0 (vM tM) htM0)
    (σ : K →+* M) (hσt : σ tK = tM)
    (hσO : ∀ a : K, vM (σ a) ≤ 1 ↔ vK a ≤ 1)
    (hK_gen : ∀ c : K, c ≠ 0 → ∃ m : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ m : ValGroup ΓK)) :
    ∀ c : K, c ≠ 0 → stdCoarsen vM htM0 htM_lt hM_max (σ c) = 1 := by
  intro c hc
  obtain ⟨m, hm⟩ := hK_gen c hc
  have htK_ne : tK ≠ 0 := (Valuation.ne_zero_iff vK).mp htK0
  have hunitK : vK (c * tK ^ (-m)) = 1 := by
    rw [Valuation.map_mul, map_zpow₀, hm]
    change (((Units.mk0 (vK tK) htK0) ^ m : ValGroup ΓK) : ΓK) *
        (((Units.mk0 (vK tK) htK0 : ValGroup ΓK) : ΓK) ^ (-m)) = 1
    rw [← Units.val_zpow_eq_zpow_val]
    have : ((Units.mk0 (vK tK) htK0) ^ m : ValGroup ΓK) *
        ((Units.mk0 (vK tK) htK0) ^ (-m) : ValGroup ΓK) = 1 := by
      rw [← zpow_add, add_neg_cancel, zpow_zero]
    exact_mod_cast this
  have hunitM : vM (σ (c * tK ^ (-m))) = 1 := by
    apply le_antisymm ((hσO _).mpr hunitK.le)
    have hinv : vK ((c * tK ^ (-m))⁻¹) ≤ 1 := by
      rw [map_inv₀, hunitK, inv_one]
    have hinvM : (vM (σ (c * tK ^ (-m))))⁻¹ ≤ 1 := by
      rw [← map_inv₀ vM, ← map_inv₀ σ]; exact (hσO _).mpr hinv
    have hne : σ (c * tK ^ (-m)) ≠ 0 :=
      fun h0 => mul_ne_zero hc (zpow_ne_zero _ htK_ne) (σ.injective (h0.trans (map_zero σ).symm))
    have hpos : 0 < vM (σ (c * tK ^ (-m))) := zero_lt_iff.mpr ((Valuation.ne_zero_iff vM).mpr hne)
    calc (1 : ΓM) = vM (σ (c * tK ^ (-m))) * (vM (σ (c * tK ^ (-m))))⁻¹ :=
          (mul_inv_cancel₀ (ne_of_gt hpos)).symm
      _ ≤ vM (σ (c * tK ^ (-m))) * 1 := mul_le_mul' le_rfl hinvM
      _ = vM (σ (c * tK ^ (-m))) := mul_one _
  have hσc_eq : σ c = σ (c * tK ^ (-m)) * tM ^ m := by
    rw [map_mul, map_zpow₀, hσt, mul_assoc, ← zpow_add₀ ((Valuation.ne_zero_iff vM).mp htM0),
      neg_add_cancel, zpow_zero, mul_one]
  rw [hσc_eq, Valuation.map_mul, map_zpow₀, stdCoarsen_uniformizer_eq_one vM htM0 htM_lt hM_max,
    one_zpow, mul_one, stdCoarsen, coarsenValuation_eq_one_iff]
  refine ⟨by rw [hunitM]; exact one_ne_zero, ?_⟩
  have h1 : Units.mk0 (vM (σ (c * tK ^ (-m)))) (by rw [hunitM]; exact one_ne_zero) = 1 :=
    Units.ext hunitM
  rw [h1]
  exact (Subgroup.zpowers _).one_mem

/-- **Unconditional $d = 1$ Existential Closedness $\sigma(K) \prec_{\exists_1}^{\mathcal{L}_{\mathrm{val}}(t)} M$:**
Combining Section 2 (`ValQFFormula.elim_to_ringSystem` + `trdeg_adjoin_valWitnesses_le`),
`stdCoarsen_trivial_of_zpowers`, and `dimOne_localUniformization_transfer` (Section 5A + 5B):
for EVERY char-$p$ Henselian rank-1 valued field `(K, vK, tK)` embedded into a char-$p$ Henselian
valued field `(M, vM, tM)` with maximal uniformizer `tM` whose standard coarsening has residue
field `σ(K)` (covering `K = F_p((t))` inside `M = H* ≻ F_p(t)^h` for ALL primes `p ≥ 2`!),
EVERY quantifier-free $\mathcal{L}_{\mathrm{val}}(t)$-formula with `d = 1` existential variable
and parameters in `σ(K)` solved in `M` already has a solution in `K`! -/
theorem dimOne_sigma_ec_Lval
    {K M : Type u} [Field K] [Field M]
    {ΓK ΓM : Type*} [LinearOrderedCommGroupWithZero ΓK] [LinearOrderedCommGroupWithZero ΓM]
    (vK : Valuation K ΓK) [HenselianLocalRing (ValRing vK)]
    (vM : Valuation M ΓM) [HenselianLocalRing (ValRing vM)]
    (p : ℕ) [Fact p.Prime] [CharP K p] [CharP M p]
    {tK : K} {tM : M}
    (htK0 : vK tK ≠ 0) (htK_lt : vK tK < 1) (htK_max : ∀ a : K, vK a < 1 → vK a ≤ vK tK)
    (htM0 : vM tM ≠ 0) (htM_lt : vM tM < 1) (htM_max : ∀ a : M, vM a < 1 → vM a ≤ vM tM)
    (hM_max_grp : ∀ γ : ValGroup ΓM, γ < 1 → γ ≤ Units.mk0 (vM tM) htM0)
    (σ : K →+* M) (hσt : σ tK = tM)
    (hσO : ∀ a : K, vM (σ a) ≤ 1 ↔ vK a ≤ 1)
    (hK_gen : ∀ c : K, c ≠ 0 → ∃ m : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ m : ValGroup ΓK))
    (hres : ∀ a : M, stdCoarsen vM htM0 (Units.val_lt_val.mp htM_lt) hM_max_grp a ≤ 1 →
      ∃ c : K, stdCoarsen vM htM0 (Units.val_lt_val.mp htM_lt) hM_max_grp (a - σ c) < 1)
    {m : ℕ} (φ : ValQFFormula m 1) (y : Fin m → K)
    (hM : ∃ x : Fin 1 → M, φ.eval vM tM (σ ∘ y) x) :
    ∃ x' : Fin 1 → K, φ.eval vK tK y x' := by
  let : Algebra K M := σ.toAlgebra
  obtain ⟨x, hx⟩ := hM
  have hσt' : algebraMap K M tK = tM := hσt
  obtain ⟨r, w_wit, eqs, neqs, hpow, heqs, hneqs, hback⟩ :=
    ValQFFormula.elim_to_ringSystem (K₀ := K) (M := M) (t₀ := tK) vK vM p htK0 htK_lt htK_max
      (by rwa [hσt']) (by rwa [hσt']) (by intro a ha; rw [hσt']; exact htM_max a ha)
      y x φ true (by rw [hσt']; exact iff_of_true hx rfl)
  -- Reindex `Fin 1 ⊕ Fin r ≃ Fin (1 + r)`
  let e : Fin 1 ⊕ Fin r ≃ Fin (1 + r) := finSumFinEquiv
  let a : Fin (1 + r) → M := Sum.elim x w_wit ∘ e.symm
  have hrange : Set.range a = Set.range x ∪ Set.range w_wit := by
    ext z
    simp only [Set.mem_range, Set.mem_union, a, Function.comp_apply]
    constructor
    · rintro ⟨k, rfl⟩
      rcases e.symm k with i | j
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨j, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨e (Sum.inl i), by simp⟩
      · exact ⟨e (Sum.inr j), by simp⟩
  have htrdeg : Algebra.trdeg K (IntermediateField.adjoin K (Set.range a)) ≤ 1 := by
    rw [hrange]
    have hle := trdeg_adjoin_valWitnesses_le (K₀ := K) (M := M) x w_wit
      (fun i => ⟨valDefExp p, valDefExp_ne_zero p, hpow i⟩)
    simpa using hle
  let ren : MvPolynomial (Fin 1 ⊕ Fin r) K →ₐ[K] MvPolynomial (Fin (1 + r)) K :=
    MvPolynomial.rename e
  have hren_aeval : ∀ {A : Type u} [CommRing A] [Algebra K A]
      (v : Fin (1 + r) → A) (q : MvPolynomial (Fin 1 ⊕ Fin r) K),
      MvPolynomial.aeval v (ren q) = MvPolynomial.aeval (v ∘ e) q :=
    fun v q => MvPolynomial.aeval_rename e v q
  have ha_eqs : ∀ f ∈ eqs.map ren, MvPolynomial.aeval a f = 0 := by
    intro f hf
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
    rw [hren_aeval]
    have : a ∘ e = Sum.elim x w_wit := by ext z; simp [a]
    rw [this]
    exact heqs q hq
  have ha_neqs : ∀ g ∈ neqs.map ren, MvPolynomial.aeval a g ≠ 0 := by
    intro g hg
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg
    rw [hren_aeval]
    have : a ∘ e = Sum.elim x w_wit := by ext z; simp [a]
    rw [this]
    exact hneqs q hq
  have htriv : ∀ c : K, c ≠ 0 →
      stdCoarsen vM htM0 (Units.val_lt_val.mp htM_lt) hM_max_grp (algebraMap K M c) = 1 :=
    stdCoarsen_trivial_of_zpowers vK vM htK0 htM0 (Units.val_lt_val.mp htM_lt) hM_max_grp
      σ hσt hσO hK_gen
  obtain ⟨a', ha'_eqs, ha'_neqs⟩ :=
    dimOne_localUniformization_transfer vK ⟨tK, htK0, htK_lt⟩ p
      (stdCoarsen vM htM0 (Units.val_lt_val.mp htM_lt) hM_max_grp)
      htriv hres a htrdeg (eqs.map ren) (neqs.map ren) ha_eqs ha_neqs
  let x' : Fin 1 → K := fun i => a' (e (Sum.inl i))
  let w' : Fin r → K := fun j => a' (e (Sum.inr j))
  have ha'_elim : a' ∘ e = Sum.elim x' w' := by
    ext (i | j) <;> rfl
  refine ⟨x', (hback x' w' ?_ ?_).mpr rfl⟩
  · intro f hf
    have := ha'_eqs (ren f) (List.mem_map_of_mem hf)
    rwa [hren_aeval, ha'_elim] at this
  · intro g hg
    have := ha'_neqs (ren g) (List.mem_map_of_mem hg)
    rwa [hren_aeval, ha'_elim] at this

/-- **Headline Target 4A ($d = 1$, All Primes $p \ge 2$): Complete Unconditional
$\exists\forall_{d=1}$ Transfer & One-Sided $\Sigma_3 / \Pi_3$ Barrier in $\mathcal{L}_{\mathrm{val}}(t)$:**
Given:
- `H ⊆ K` (`ι : H →+* K`, e.g. $\mathbb{F}_p(t)^h \hookrightarrow \mathbb{F}_p((t))$) with
  existential closedness `H ≺_∃ K` (Greenberg–Artin),
- an elementary extension `Hs` of `H` (`j : H →+* Hs`, agreeing with `H` on parameterized
  $\exists\forall_1$ sentences) admitting a valued embedding `σ : K →+* Hs` fixing `H` pointwise
  whose image `σ(K)` surjects onto the residue field of `stdCoarsen vHs tHs`,
we obtain unconditionally for ALL primes $p \ge 2$:
1. **Exact $\exists\forall_1$ equivalence:**
   $(H, v_H, t_H) \equiv_{\exists\forall_1}^{\mathcal{L}_{\mathrm{val}}(t)} (K, v_K, t_K)$;
2. **Parameterized $H \prec_{\exists\forall_1}^{\mathcal{L}_{\mathrm{val}}(t)} K$ transfer**;
3. **One-Sided $\Sigma_3$ Barrier:** every $\exists \bar z \forall \bar y \exists x_1\; \varphi(\bar z, \bar y, x_1)$
   true in $H$ holds in $K$;
4. **One-Sided $\Pi_3$ Barrier:** every $\forall \bar z \exists \bar y \forall x_1\; \varphi(\bar z, \bar y, x_1)$
   true in $K$ holds in $H$. -/
theorem exists_forall_dimOne_transfer_Lval
    {H K Hs : Type u} [Field H] [Field K] [Field Hs]
    {ΓH ΓK ΓHs : Type*}
    [LinearOrderedCommGroupWithZero ΓH]
    [LinearOrderedCommGroupWithZero ΓK]
    [LinearOrderedCommGroupWithZero ΓHs]
    (vH : Valuation H ΓH) (vK : Valuation K ΓK) [HenselianLocalRing (ValRing vK)]
    (vHs : Valuation Hs ΓHs) [HenselianLocalRing (ValRing vHs)]
    (p : ℕ) [Fact p.Prime] [CharP K p] [CharP Hs p]
    {tH : H} {tK : K} {tHs : Hs}
    (htK0 : vK tK ≠ 0) (htK_lt : vK tK < 1) (htK_max : ∀ a : K, vK a < 1 → vK a ≤ vK tK)
    (htHs0 : vHs tHs ≠ 0) (htHs_lt : vHs tHs < 1) (htHs_max : ∀ a : Hs, vHs a < 1 → vHs a ≤ vHs tHs)
    (hHs_max_grp : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)
    (ι : H →+* K)
    (hHK_ec : ∀ (m : ℕ) (φ : ValQFFormula m 1) (y : Fin m → H),
      (∃ x : Fin 1 → K, φ.eval vK tK (ι ∘ y) x) →
      (∃ x : Fin 1 → H, φ.eval vH tH y x))
    (j : H →+* Hs) (σ : K →+* Hs)
    (hcomm : ∀ a : H, σ (ι a) = j a)
    (hσt : σ tK = tHs) (hσO : ∀ a : K, vHs (σ a) ≤ 1 ↔ vK a ≤ 1)
    (hK_gen : ∀ c : K, c ≠ 0 → ∃ m : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ m : ValGroup ΓK))
    (hres : ∀ a : Hs, stdCoarsen vHs htHs0 (Units.val_lt_val.mp htHs_lt) hHs_max_grp a ≤ 1 →
      ∃ c : K, stdCoarsen vHs htHs0 (Units.val_lt_val.mp htHs_lt) hHs_max_grp (a - σ c) < 1)
    (hElemParam : ∀ (r m : ℕ) (φ : ValQFFormula (r + m) 1) (c : Fin r → H),
      (∃ y : Fin m → Hs, ∀ x : Fin 1 → Hs, φ.eval vHs tHs (Fin.append (j ∘ c) y) x) →
      (∃ y : Fin m → H, ∀ x : Fin 1 → H, φ.eval vH tH (Fin.append c y) x)) :
    (∀ (m : ℕ) (φ : ValQFFormula m 1),
      (∃ y : Fin m → H, ∀ x : Fin 1 → H, φ.eval vH tH y x) ↔
      (∃ y : Fin m → K, ∀ x : Fin 1 → K, φ.eval vK tK y x)) ∧
    (∀ (r m : ℕ) (φ : ValQFFormula (r + m) 1) (c : Fin r → H),
      (∃ y : Fin m → K, ∀ x : Fin 1 → K, φ.eval vK tK (Fin.append (ι ∘ c) y) x) →
      (∃ y : Fin m → H, ∀ x : Fin 1 → H, φ.eval vH tH (Fin.append c y) x)) ∧
    (∀ (r m : ℕ) (φ : ValQFFormula (r + m) 1),
      (∃ z : Fin r → H, ∀ y : Fin m → H, ∃ x : Fin 1 → H, φ.eval vH tH (Fin.append z y) x) →
      (∃ z : Fin r → K, ∀ y : Fin m → K, ∃ x : Fin 1 → K, φ.eval vK tK (Fin.append z y) x)) ∧
    (∀ (r m : ℕ) (φ : ValQFFormula (r + m) 1),
      (∀ z : Fin r → K, ∃ y : Fin m → K, ∀ x : Fin 1 → K, φ.eval vK tK (Fin.append z y) x) →
      (∀ z : Fin r → H, ∃ y : Fin m → H, ∀ x : Fin 1 → H, φ.eval vH tH (Fin.append z y) x)) := by
  have hσ_ec : ∀ (n : ℕ) (φ : ValQFFormula n 1) (y : Fin n → K),
      (∃ x : Fin 1 → Hs, φ.eval vHs tHs (σ ∘ y) x) →
      (∃ x : Fin 1 → K, φ.eval vK tK y x) :=
    fun _ φ y hM => dimOne_sigma_ec_Lval vK vHs p htK0 htK_lt htK_max htHs0 htHs_lt htHs_max
      hHs_max_grp σ hσt hσO hK_gen hres φ y hM
  obtain ⟨hParam, hSigma3, hPi3⟩ :=
    param_exists_forall_and_sigma3_barrier vH vK vHs tH tK tHs ι j σ hcomm hElemParam hσ_ec
  refine ⟨?_, hParam, hSigma3, hPi3⟩
  intro m φ
  constructor
  · intro ⟨y, hy⟩
    refine ⟨ι ∘ y, fun x => ?_⟩
    by_contra hnx
    obtain ⟨xH, hxH⟩ := hHK_ec m φ.not y ⟨x, hnx⟩
    exact hxH (hy xH)
  · intro hK
    have h0 := hParam 0 m (φ.reindexY (Fin.natAdd 0)) Fin.elim0
    have happ_K : ∀ y : Fin m → K, Fin.append (ι ∘ (Fin.elim0 : Fin 0 → H)) y ∘ Fin.natAdd 0 = y := by
      intro y; ext i; exact Fin.append_right (ι ∘ (Fin.elim0 : Fin 0 → H)) y i
    have happ_H : ∀ y : Fin m → H, Fin.append (Fin.elim0 : Fin 0 → H) y ∘ Fin.natAdd 0 = y := by
      intro y; ext i; exact Fin.append_right (Fin.elim0 : Fin 0 → H) y i
    obtain ⟨yH, hyH⟩ := h0 (by
      obtain ⟨yK, hyK⟩ := hK
      exact ⟨yK, fun x => (ValQFFormula.eval_reindexY vK tK (Fin.natAdd 0) _ x φ).mpr
        (by rw [happ_K]; exact hyK x)⟩)
    exact ⟨yH, fun x => by
      have h1 := (ValQFFormula.eval_reindexY vH tH (Fin.natAdd 0) _ x φ).mp (hyH x)
      rwa [happ_H] at h1⟩

end PopLargenessAndDimOneTransfer

end DimOneLocalUniformization

/-! ## Section 6: Compactness–Krasner $\exists\forall\exists$ Barrier (Probe 4B(c)) -/

section CompactKrasnerBarrier

/-- **Topological Tube Witness Theorem (Krasner Uniformization over Compact $\forall$-Domain):**
Let `Z, Y` be topological spaces (in our application `Z = K^r` and `Y = O_K^m` or `(P^1(K))^m` with
the `t`-adic topology on `K = F_p((t))`), `S_z ⊆ Z`, `S_y ⊆ Y` compact, and `H ⊆ Z` dense in `S_z`.
If the existential locus `{(z, y) | ∃ x, R z y x}` is **open** in `Z × Y` (as holds for every
smooth/Krasner-open polynomial or Artin–Schreier condition!), then ANY witness `z ∈ S_z` valid
for all `y ∈ S_y` can be approximated by a witness `h ∈ H ∩ S_z` STILL valid for ALL `y ∈ S_y`! -/
theorem compact_krasner_tube_witness
    {Z Y X : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    {S_z H : Set Z} {S_y : Set Y} {R : Z → Y → X → Prop}
    (hSy_compact : IsCompact S_y)
    (hH_dense : ∀ z ∈ S_z, ∀ U : Set Z, IsOpen U → z ∈ U → ∃ h ∈ H ∩ S_z, h ∈ U)
    (hOpen : IsOpen { p : Z × Y | ∃ x : X, R p.1 p.2 x })
    (hK : ∃ z ∈ S_z, ∀ y ∈ S_y, ∃ x : X, R z y x) :
    ∃ h ∈ H ∩ S_z, ∀ y ∈ S_y, ∃ x : X, R h y x := by
  obtain ⟨z, hz_mem, hz⟩ := hK
  have hsub : ({z} : Set Z) ×ˢ S_y ⊆ { p : Z × Y | ∃ x : X, R p.1 p.2 x } := by
    rintro ⟨z', y'⟩ ⟨hz', hy'⟩
    rw [Set.mem_singleton_iff] at hz'
    subst hz'
    exact hz y' hy'
  obtain ⟨U, V, hU_open, _, hzU, hSyV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hSy_compact hOpen hsub
  obtain ⟨h, hh_mem, hhU⟩ := hH_dense z hz_mem U hU_open (hzU (Set.mem_singleton z))
  exact ⟨h, hh_mem, fun y hy => hUV (Set.mk_mem_prod hhU (hSyV hy))⟩

/-- **Compactness–Krasner $\exists\forall\exists$ Transfer Barrier (`K ⊨ ∃∀∃ ⟹ H ⊨ ∃∀∃`):**
Combining `compact_krasner_tube_witness` with Greenberg–Artin existential closedness `H ≺_∃ K`,
NO $\exists\forall\exists$ sentence with a compact $\forall$-domain `S_y` (such as $\mathcal{O}_v^m$
or projective space $\mathbb{P}^m$) and a Krasner-open existential locus `{(z, y) | ∃ x, R z y x}`
can separate $\mathbb{F}_p(t)^h$ from $\mathbb{F}_p((t))$! -/
theorem compact_krasner_exists_forall_exists_transfer
    {Z Y X Y_H X_H : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    {S_z H : Set Z} {S_y : Set Y} {S_yH : Set Y_H}
    (ιY : Y_H → Y) (hιY : ∀ y ∈ S_yH, ιY y ∈ S_y)
    {R : Z → Y → X → Prop} {R_H : Z → Y_H → X_H → Prop}
    (hSy_compact : IsCompact S_y)
    (hH_dense : ∀ z ∈ S_z, ∀ U : Set Z, IsOpen U → z ∈ U → ∃ h ∈ H ∩ S_z, h ∈ U)
    (hOpen : IsOpen { p : Z × Y | ∃ x : X, R p.1 p.2 x })
    (hEC : ∀ h ∈ H ∩ S_z, ∀ y ∈ S_yH, (∃ x : X, R h (ιY y) x) → ∃ xH : X_H, R_H h y xH)
    (hK : ∃ z ∈ S_z, ∀ y ∈ S_y, ∃ x : X, R z y x) :
    ∃ h ∈ H ∩ S_z, ∀ y ∈ S_yH, ∃ xH : X_H, R_H h y xH := by
  obtain ⟨h, hh, hhall⟩ := compact_krasner_tube_witness hSy_compact hH_dense hOpen hK
  exact ⟨h, hh, fun y hy => hEC h hh y hy (hhall (ιY y) (hιY y hy))⟩

end CompactKrasnerBarrier

end MVLean.Research.LaurentDecidability.PosLUBarrier
