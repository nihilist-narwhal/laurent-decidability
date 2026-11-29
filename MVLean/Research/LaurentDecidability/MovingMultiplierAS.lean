import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic

/-!
# Moving Marked Artin–Schreier Multipliers over `𝔽_p((t))`

This module formalizes the exact algebraic structure and rigidity/obstruction theorems for
moving marked Artin–Schreier (AS) multiplier invariants in `K = 𝔽_p((t))`, addressing
Referee Recommendation A and the open nested two-mark collision challenge of
`laurent_25_marked_AS_exact_simulation_and_nonlinear_Moore.md` §6.

## Main Results (all unconditional, zero `sorry`, standard axioms only)
1. **Foundations & `𝒪`-Module Orbit Rigidity** (`R_eq_of_sub_mem_O`, `m_pow_subset_R`,
   `not_m_pow_subset_R`, `R_unit_mul`, `same_depth_orbit_rigidity`):
   Lift-invariance of `R_y = {u ∈ 𝔪 | u y ∈ ℘(K)}` on `Q = K/𝒪`, exact ideal threshold
   `𝔪^{M+1} ⊆ R_y` with `𝔪^M ⊈ R_y`, unit-scaling `R_{a y} = a⁻¹ R_y`, and simultaneous
   `𝒪`-module automorphism equivalence of `{R_{b y} : b ∈ 𝒪}` for any two poles of equal depth.
2. **Exact Stabilizer, Inclusion, and Transporter Classification** (`Stab_R_eq`,
   `R_subset_R_iff`, `Transp_R_iff`):
   For every pole `y` of depth `M ≥ 1`:
   `Stab(R_y) = 𝔽_p + 𝔪^{p ⌊(M-1)/p⌋ + 1}` and
   `R_y ⊆ R_z ↔ z ∈ 𝔽_p · y + t^{-((M-1) mod p)} 𝒪`.
3. **Exact Frobenius-Pullback Dichotomy** (`frobPullbackR_pow_p`, `frobPullbackR_of_not_dvd`):
   For `F⁻¹(R_y) = {u ∈ 𝔪 | u^p y ∈ ℘(K)}`, `F⁻¹(R_{z^p}) = R_z`, while for every pole `y`
   of depth `M` with `p ∤ M`, `F⁻¹(R_y) = 𝔪^{⌊M/p⌋ + 1}` is an exact ideal.
4. **Universal `K^p` Kernel-Sum Collapse & Stabilizer** (`R_add_R_eq_KpTarget`,
   `R_pow_add_R_pow_eq_KpTarget`, `Stab_KpTarget`):
   For ANY `y, z ∈ K^p \ 𝒪` with `v(z) < v(y) = -M < 0`,
   `R_y + R_z = (𝔪 ∩ 𝒪^p) + 𝔪^{N(M)}` (completely independent of `z` and of all digits of `y`
   beyond pole depth `M`), with exact stabilizer `𝒪^p + 𝔪^{N(M) - p}` for `N(M) > p`.
5. **Two-Scale Reciprocal-Linear Frobenius–Moore Decoupling**
   (`outer_commitment_Kp4`, `twoscale_reciprocal_linear_decoupling`, `collision_zone_defeat`):
   Every `y ∈ K^{p^6} \ 𝒪` (including non-`p`-power spoofs `(t⁻¹ + ℘(t⁻ᵈ))^{p^6}` and same-depth
   multi-digit spoofs) admits an arbitrary-depth outer commitment `u ∈ K^{p^4}` and simultaneous
   four-equation linear + reciprocal decoupling `[w] = [β₁]`, `[y w] = [β₂]`, `[u² w⁻¹] = [β₃]`,
   `[y u² w⁻¹] = [β₄]`, defeating the nested two-mark collision test.
-/

noncomputable section

namespace MVLean.Research.LaurentDecidability.MovingAS

open HahnSeries PowerSeries

/-! ## Section 1: Basic Definitions, Valuation Arithmetic, and Frobenius Coefficient Formula -/

section Defs

/-- The formal Laurent series field `K = 𝔽_p((t))`. -/
abbrev K (p : ℕ) := LaurentSeries (ZMod p)

/-- The formal power series ring `𝒪 = 𝔽_p[[t]]`. -/
abbrev O (p : ℕ) := PowerSeries (ZMod p)

/-- Canonical embedding `ℤ → WithTop ℤ` used uniformly for valuation bounds. -/
def wt (n : ℤ) : WithTop ℤ := (n : WithTop ℤ)

/-- The valuation ring `𝒪 ⊂ K`, characterized by `wt 0 ≤ orderTop`. -/
def O_sub (p : ℕ) : Set (K p) := { x | wt 0 ≤ x.orderTop }

/-- The `n`-th power of the maximal ideal `𝔪^n ⊂ K`, characterized by `wt n ≤ orderTop`. -/
def m_ideal (p : ℕ) (n : ℕ) : Set (K p) := { x | wt (n : ℤ) ≤ x.orderTop }

/-- The unit group `𝒪^× ⊂ K`, characterized by `orderTop = wt 0`. -/
def O_units (p : ℕ) : Set (K p) := { x | x.orderTop = wt 0 }

/-- The Artin–Schreier operator `℘(x) = x^p - x` on `𝔽_p((t))`. -/
def wp (p : ℕ) (x : K p) : K p := x ^ p - x

/-- `ASZero x` means `x ∈ ℘(K)`. -/
def ASZero (p : ℕ) (x : K p) : Prop := ∃ z : K p, wp p z = x

/-- `ASEq x y` means `[x] = [y]` in `K / ℘(K)`. -/
def ASEq (p : ℕ) (x y : K p) : Prop := ASZero p (x - y)

/-- The Artin–Schreier zero-kernel `R_y = {u ∈ 𝔪 | u * y ∈ ℘(K)}`. -/
def R (p : ℕ) (y : K p) : Set (K p) := { u | u ∈ m_ideal p 1 ∧ ASZero p (u * y) }

/-- The `𝒪`-stabilizer of a subset `S ⊆ K`: `{h ∈ 𝒪 | h * S ⊆ S}`. -/
def Stab (p : ℕ) (S : Set (K p)) : Set (K p) := { h | h ∈ O_sub p ∧ ∀ u ∈ S, h * u ∈ S }

/-- The Frobenius-pullback kernel `F⁻¹(R_y) = {u ∈ 𝔪 | u^p * y ∈ ℘(K)}`. -/
def FrobPullbackR (p : ℕ) (y : K p) : Set (K p) := { u | u ∈ m_ideal p 1 ∧ ASZero p (u ^ p * y) }

/-- The exact stabilizer ideal cutoff `p * ⌊(M - 1) / p⌋ + 1`. -/
def stabCutoff (p M : ℕ) : ℕ := p * ((M - 1) / p) + 1

/-- The exact kernel-sum cutoff `N(M) = max({0} ∪ {i ≤ M - M/p : p ∤ i}) + 1` for `p ∣ M`. -/
def sumCutoff (p M : ℕ) : ℕ := if p ∣ (M - M / p) then M - M / p else M - M / p + 1

/-- The collapsed `K^p` kernel-sum target `(𝔪 ∩ 𝒪^p) + 𝔪^N`. -/
def KpTarget (p N : ℕ) : Set (K p) :=
  { u | ∃ a b : K p, a ∈ m_ideal p 1 ∧ b ∈ m_ideal p N ∧ u = a ^ p + b }

/-- The collapsed stabilizer subring `𝒪^p + 𝔪^L`. -/
def KpStabRing (p L : ℕ) : Set (K p) :=
  { h | ∃ a b : K p, a ∈ O_sub p ∧ b ∈ m_ideal p L ∧ h = a ^ p + b }

end Defs

section BasicValuation

variable {p : ℕ}

lemma wt_add (a b : ℤ) : wt (a + b) = wt a + wt b := rfl
lemma wt_zero : wt 0 = (0 : WithTop ℤ) := rfl
lemma wt_ne_top (a : ℤ) : wt a ≠ ⊤ := WithTop.coe_ne_top
lemma wt_le_wt {a b : ℤ} : wt a ≤ wt b ↔ a ≤ b := WithTop.coe_le_coe
lemma wt_lt_wt {a b : ℤ} : wt a < wt b ↔ a < b := WithTop.coe_lt_coe
lemma wt_eq_wt {a b : ℤ} : wt a = wt b ↔ a = b := WithTop.coe_eq_coe
lemma orderTop_single_wt {a : ℤ} {c : ZMod p} (hc : c ≠ 0) :
    (HahnSeries.single a c).orderTop = wt a := orderTop_single hc

lemma wt_le_orderTop_add {a b : ℤ} {x y : K p} (hx : wt a ≤ x.orderTop) (hy : wt b ≤ y.orderTop) :
    wt (min a b) ≤ (x + y).orderTop := by
  have h1 : wt (min a b) ≤ x.orderTop := le_trans (wt_le_wt.mpr (min_le_left a b)) hx
  have h2 : wt (min a b) ≤ y.orderTop := le_trans (wt_le_wt.mpr (min_le_right a b)) hy
  exact le_trans (le_inf h1 h2) min_orderTop_le_orderTop_add

lemma wt_le_orderTop_add_same {a : ℤ} {x y : K p} (hx : wt a ≤ x.orderTop) (hy : wt a ≤ y.orderTop) :
    wt a ≤ (x + y).orderTop := by
  simpa using wt_le_orderTop_add hx hy

lemma wt_le_orderTop_sub_same {a : ℤ} {x y : K p} (hx : wt a ≤ x.orderTop) (hy : wt a ≤ y.orderTop) :
    wt a ≤ (x - y).orderTop := by
  rw [sub_eq_add_neg]
  exact wt_le_orderTop_add_same hx (by simpa [orderTop_neg] using hy)

lemma wt_le_orderTop_mul {a b : ℤ} {x y : K p} (hx : wt a ≤ x.orderTop) (hy : wt b ≤ y.orderTop) :
    wt (a + b) ≤ (x * y).orderTop := by
  rw [wt_add]
  exact le_trans (add_le_add hx hy) orderTop_add_le_mul

lemma orderTop_eq_wt_order {x : K p} (hx : x ≠ 0) : x.orderTop = wt x.order :=
  (order_eq_orderTop_of_ne_zero hx).symm

lemma coeff_order_ne_zero' {x : K p} (hx : x ≠ 0) : x.coeff x.order ≠ 0 :=
  HahnSeries.coeff_order_eq_zero.not.mpr hx

lemma order_eq_of_orderTop_eq_wt {x : K p} {a : ℤ} (h : x.orderTop = wt a) :
    x ≠ 0 ∧ x.order = a := by
  have hne : x ≠ 0 := by
    intro h0; rw [h0, orderTop_zero] at h; exact WithTop.top_ne_coe h
  have ho : x.order = a := wt_eq_wt.mp ((orderTop_eq_wt_order hne).symm.trans h)
  exact ⟨hne, ho⟩

lemma orderTop_add_eq_wt_of_lt {x y : K p} {a : ℤ} (hx : x.orderTop = wt a)
    (hy : wt (a + 1) ≤ y.orderTop) : (x + y).orderTop = wt a := by
  have hlt : x.orderTop < y.orderTop := by
    rw [hx]
    exact lt_of_lt_of_le (wt_lt_wt.mpr (by omega)) hy
  rw [orderTop_add_eq_left hlt, hx]

lemma orderTop_sub_eq_wt_of_lt {x y : K p} {a : ℤ} (hx : x.orderTop = wt a)
    (hy : wt (a + 1) ≤ y.orderTop) : (x - y).orderTop = wt a := by
  rw [sub_eq_add_neg]
  exact orderTop_add_eq_wt_of_lt hx (by simpa [orderTop_neg] using hy)

lemma mem_m_ideal_zero_iff (x : K p) : x ∈ m_ideal p 0 ↔ x ∈ O_sub p := by
  simp [m_ideal, O_sub]

lemma zero_mem_O_sub : (0 : K p) ∈ O_sub p := by
  simp [O_sub, orderTop_zero]

lemma zero_mem_m_ideal (n : ℕ) : (0 : K p) ∈ m_ideal p n := by
  simp [m_ideal, orderTop_zero]

lemma m_ideal_mono {m n : ℕ} (h : m ≤ n) : m_ideal p n ⊆ m_ideal p m := by
  intro x hx
  exact le_trans (wt_le_wt.mpr (Int.ofNat_le.mpr h)) hx

lemma m_ideal_subset_O_sub (n : ℕ) : m_ideal p n ⊆ O_sub p := by
  intro x hx
  exact (mem_m_ideal_zero_iff x).mp (m_ideal_mono (Nat.zero_le n) hx)

lemma add_mem_m_ideal {n : ℕ} {x y : K p} (hx : x ∈ m_ideal p n) (hy : y ∈ m_ideal p n) :
    x + y ∈ m_ideal p n := wt_le_orderTop_add_same hx hy

lemma sub_mem_m_ideal {n : ℕ} {x y : K p} (hx : x ∈ m_ideal p n) (hy : y ∈ m_ideal p n) :
    x - y ∈ m_ideal p n := wt_le_orderTop_sub_same hx hy

lemma neg_mem_m_ideal {n : ℕ} {x : K p} (hx : x ∈ m_ideal p n) : -x ∈ m_ideal p n := by
  simpa [m_ideal, orderTop_neg] using hx

lemma mul_mem_m_ideal {m n : ℕ} {x y : K p} (hx : x ∈ m_ideal p m) (hy : y ∈ m_ideal p n) :
    x * y ∈ m_ideal p (m + n) := by
  change wt (((m + n : ℕ) : ℤ)) ≤ (x * y).orderTop
  have : ((m + n : ℕ) : ℤ) = (m : ℤ) + (n : ℤ) := by push_cast; rfl
  rw [this]
  exact wt_le_orderTop_mul hx hy

lemma add_mem_O_sub {x y : K p} (hx : x ∈ O_sub p) (hy : y ∈ O_sub p) : x + y ∈ O_sub p :=
  wt_le_orderTop_add_same hx hy

lemma sub_mem_O_sub {x y : K p} (hx : x ∈ O_sub p) (hy : y ∈ O_sub p) : x - y ∈ O_sub p :=
  wt_le_orderTop_sub_same hx hy

lemma mul_mem_O_sub {x y : K p} (hx : x ∈ O_sub p) (hy : y ∈ O_sub p) : x * y ∈ O_sub p := by
  change wt 0 ≤ (x * y).orderTop
  have h := wt_le_orderTop_mul hx hy
  rwa [add_zero] at h

lemma mul_O_mem_m_ideal {n : ℕ} {h u : K p} (hh : h ∈ O_sub p) (hu : u ∈ m_ideal p n) :
    h * u ∈ m_ideal p n := by
  change wt (n : ℤ) ≤ (h * u).orderTop
  have hm := wt_le_orderTop_mul hh hu
  rwa [zero_add] at hm

lemma C_mem_O_sub (c : ZMod p) : HahnSeries.C c ∈ O_sub p := by
  by_cases hc : c = 0
  · subst hc; simpa using zero_mem_O_sub (p := p)
  · change wt 0 ≤ (HahnSeries.single 0 c).orderTop
    rw [orderTop_single_wt hc]

lemma O_units_ne_zero {a : K p} (ha : a ∈ O_units p) : a ≠ 0 := by
  intro h; subst h; change (0 : K p).orderTop = wt 0 at ha
  rw [orderTop_zero] at ha; exact wt_ne_top 0 ha.symm

lemma O_units_subset_O_sub {a : K p} (ha : a ∈ O_units p) : a ∈ O_sub p := by
  change wt 0 ≤ a.orderTop
  rw [ha]

lemma KpTarget_anti {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) : KpTarget p N₂ ⊆ KpTarget p N₁ := by
  rintro u ⟨a, b, ha, hb, rfl⟩
  exact ⟨a, b, ha, m_ideal_mono h hb, rfl⟩

lemma exists_order_bound (x : K p) : ∃ B : ℕ, wt (-(B : ℤ)) ≤ x.orderTop := by
  by_cases hx : x = 0
  · subst hx; exact ⟨0, by simp [orderTop_zero]⟩
  · refine ⟨(-x.order).toNat, ?_⟩
    rw [orderTop_eq_wt_order hx, wt_le_wt]
    omega

lemma coeff_eq_zero_of_lt_orderTop {x : K p} {n : ℤ} (h : wt n < x.orderTop) :
    x.coeff n = 0 := by
  by_contra hc
  exact not_le_of_gt h (orderTop_le_of_coeff_ne_zero hc)

lemma mem_O_sub_iff_coeff_neg_zero (x : K p) :
    x ∈ O_sub p ↔ ∀ n : ℤ, n < 0 → x.coeff n = 0 := by
  constructor
  · intro hx n hn
    exact coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (wt_lt_wt.mpr hn) hx)
  · intro h
    change wt 0 ≤ x.orderTop
    by_cases hx : x = 0
    · subst hx; simp [orderTop_zero]
    · rw [orderTop_eq_wt_order hx, wt_le_wt]
      by_contra hlt
      exact coeff_order_ne_zero' hx (h x.order (by omega))

lemma mem_m_ideal_iff_coeff_lt_zero (n : ℕ) (x : K p) :
    x ∈ m_ideal p n ↔ ∀ k : ℤ, k < n → x.coeff k = 0 := by
  constructor
  · intro hx k hk
    exact coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (wt_lt_wt.mpr hk) hx)
  · intro h
    change wt (n : ℤ) ≤ x.orderTop
    by_cases hx : x = 0
    · subst hx; simp [orderTop_zero]
    · rw [orderTop_eq_wt_order hx, wt_le_wt]
      by_contra hlt
      exact coeff_order_ne_zero' hx (h x.order (by omega))

lemma powerSeries_mem_O_sub (f : O p) : (f : K p) ∈ O_sub p := by
  rw [mem_O_sub_iff_coeff_neg_zero]
  intro m hm
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨n, hn⟩
  change (n : ℤ) = m at hn
  omega

lemma exists_powerSeries_of_mem_O_sub {x : K p} (hx : x ∈ O_sub p) :
    ∃ f : O p, (f : K p) = x := by
  refine ⟨PowerSeries.mk (fun n : ℕ => x.coeff (n : ℤ)), ?_⟩
  ext k
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mk]
  · have hlt : k < 0 := by omega
    rw [(mem_O_sub_iff_coeff_neg_zero _).mp (powerSeries_mem_O_sub _) k hlt,
      (mem_O_sub_iff_coeff_neg_zero x).mp hx k hlt]

end BasicValuation

section PrimeValuation

variable {p : ℕ} [Fact p.Prime]

lemma prime_pos : 0 < p := (Fact.out : p.Prime).pos
lemma prime_one_lt : 1 < p := (Fact.out : p.Prime).one_lt
lemma prime_ne_zero : p ≠ 0 := (Fact.out : p.Prime).ne_zero

instance instCharPK : CharP (K p) p := by
  exact charP_of_injective_ringHom (HahnSeries.C_injective (Γ := ℤ) (R := ZMod p)) p

lemma wt_le_orderTop_pow {a : ℤ} {x : K p} (n : ℕ) (hx : wt a ≤ x.orderTop) :
    wt ((n : ℤ) * a) ≤ (x ^ n).orderTop := by
  induction n with
  | zero =>
    rw [pow_zero, orderTop_one, Int.ofNat_zero, zero_mul, wt_zero]
  | succ k ih =>
    rw [pow_succ]
    have hmul := wt_le_orderTop_mul ih hx
    have : (((k + 1 : ℕ) : ℤ) * a) = (k : ℤ) * a + a := by push_cast; ring
    rwa [this]

lemma order_pow_eq (x : K p) (n : ℕ) : (x ^ n).order = (n : ℤ) * x.order := by
  rw [HahnSeries.order_pow, nsmul_eq_mul]

lemma orderTop_pow_of_ne_zero {x : K p} (hx : x ≠ 0) (n : ℕ) :
    (x ^ n).orderTop = wt ((n : ℤ) * x.order) := by
  rw [orderTop_eq_wt_order (pow_ne_zero n hx), order_pow_eq]

lemma order_inv_eq {x : K p} (hx : x ≠ 0) : x⁻¹.order = -x.order := by
  have hinv : x⁻¹ ≠ 0 := inv_ne_zero hx
  have h1 : (x * x⁻¹).order = 0 := by rw [mul_inv_cancel₀ hx, HahnSeries.order_one]
  rw [order_mul hx hinv] at h1
  omega

lemma orderTop_inv_eq {x : K p} (hx : x ≠ 0) : (x⁻¹).orderTop = wt (-x.order) := by
  rw [orderTop_eq_wt_order (inv_ne_zero hx), order_inv_eq hx]

lemma inv_mem_O_units {a : K p} (ha : a ∈ O_units p) : a⁻¹ ∈ O_units p := by
  obtain ⟨hne, ho⟩ := order_eq_of_orderTop_eq_wt ha
  change (a⁻¹).orderTop = wt 0
  rw [orderTop_inv_eq hne, ho, neg_zero]

lemma pow_mem_O_units {a : K p} (ha : a ∈ O_units p) (n : ℕ) : a ^ n ∈ O_units p := by
  obtain ⟨hne, ho⟩ := order_eq_of_orderTop_eq_wt ha
  change (a ^ n).orderTop = wt 0
  rw [orderTop_pow_of_ne_zero hne n, ho, mul_zero]

lemma mul_O_units_mem_m_ideal_iff {n : ℕ} {a u : K p} (ha : a ∈ O_units p) :
    a * u ∈ m_ideal p n ↔ u ∈ m_ideal p n := by
  constructor
  · intro h
    have ha_inv : a⁻¹ ∈ O_sub p := O_units_subset_O_sub (inv_mem_O_units ha)
    have := mul_O_mem_m_ideal ha_inv h
    rwa [← mul_assoc, inv_mul_cancel₀ (O_units_ne_zero ha), one_mul] at this
  · intro h
    exact mul_O_mem_m_ideal (O_units_subset_O_sub ha) h

lemma pow_p_mem_m_ideal {n : ℕ} {x : K p} (hx : x ∈ m_ideal p n) : x ^ p ∈ m_ideal p (p * n) := by
  change wt (((p * n : ℕ) : ℤ)) ≤ (x ^ p).orderTop
  have : ((p * n : ℕ) : ℤ) = (p : ℤ) * (n : ℤ) := by push_cast; rfl
  rw [this]
  exact wt_le_orderTop_pow p hx

lemma pow_p_mem_O_sub {x : K p} (hx : x ∈ O_sub p) : x ^ p ∈ O_sub p := by
  change wt 0 ≤ (x ^ p).orderTop
  have h := wt_le_orderTop_pow p hx
  rwa [mul_zero] at h

/-- Frobenius coefficient formula on `Polynomial (ZMod p)`. -/
lemma polynomial_coeff_pow_p (P : Polynomial (ZMod p)) (d : ℕ) :
    (P ^ p).coeff d = if p ∣ d then P.coeff (d / p) else 0 := by
  have hp : 0 < p := prime_pos (p := p)
  have hsum : P = ∑ i ∈ P.support, Polynomial.monomial i (P.coeff i) := P.as_sum_support
  conv_lhs => rw [hsum]
  rw [sum_pow_char]
  have hcoeff_sum : (∑ i ∈ P.support, (Polynomial.monomial i (P.coeff i)) ^ p).coeff d =
      ∑ i ∈ P.support, ((Polynomial.monomial i (P.coeff i)) ^ p).coeff d :=
    map_sum (Polynomial.lcoeff (ZMod p) d) _ _
  rw [hcoeff_sum]
  have hmon : ∀ i : ℕ, ((Polynomial.monomial i (P.coeff i)) ^ p).coeff d =
      if p * i = d then P.coeff i else 0 := by
    intro i
    rw [Polynomial.monomial_pow, ZMod.pow_card, Polynomial.coeff_monomial, mul_comm i p,
      Finsupp.single_apply]
  simp_rw [hmon]
  by_cases hd : p ∣ d
  · rw [ite_eq_left hd]
    by_cases hmem : d / p ∈ P.support
    · rw [Finset.sum_eq_single (d / p)]
      · simp [Nat.mul_div_cancel' hd]
      · intro b _ hne
        have : p * b ≠ d := by
          intro heq
          apply hne
          rw [← heq, Nat.mul_div_cancel_left b hp]
        simp [this]
      · intro hnot; exact absurd hmem hnot
    · have hc0 : P.coeff (d / p) = 0 := Polynomial.notMem_support_iff.mp hmem
      rw [hc0]
      apply Finset.sum_eq_zero
      intro b hb
      have : p * b ≠ d := by
        intro heq
        apply hmem
        have : b = d / p := by rw [← heq, Nat.mul_div_cancel_left b hp]
        rwa [← this]
      simp [this]
  · rw [ite_eq_right hd]
    apply Finset.sum_eq_zero
    intro b _
    have : p * b ≠ d := fun heq => hd ⟨b, heq.symm⟩
    simp [this]

/-- Frobenius coefficient formula on `PowerSeries (ZMod p)`. -/
lemma powerSeries_coeff_pow_p (f : O p) (d : ℕ) :
    PowerSeries.coeff d (f ^ p) = if p ∣ d then PowerSeries.coeff (d / p) f else 0 := by
  have ht := congrArg (fun P : Polynomial (ZMod p) => P.coeff d) (PowerSeries.trunc_trunc_pow f (d + 1) p)
  simp only [PowerSeries.coeff_trunc, Nat.lt_succ_self, ite_true] at ht
  rw [← ht, ← Polynomial.coe_pow, Polynomial.coeff_coe, polynomial_coeff_pow_p]
  by_cases hd : p ∣ d
  · simp [hd, PowerSeries.coeff_trunc, Nat.lt_succ_of_le (Nat.div_le_self d p)]
  · simp [hd]

/-- Frobenius coefficient formula on all of `K = 𝔽_p((t))`. -/
theorem coeff_pow_p (x : K p) (n : ℤ) :
    (x ^ p).coeff n = if (p : ℤ) ∣ n then x.coeff (n / (p : ℤ)) else 0 := by
  have hp : 0 < p := prime_pos (p := p)
  by_cases hx : x = 0
  · subst hx
    rw [zero_pow (prime_ne_zero (p := p))]
    simp
  · let a : ℤ := x.order
    let y : K p := HahnSeries.single (-a) 1 * x
    have hyO : y ∈ O_sub p := by
      have hyne : y ≠ 0 := mul_ne_zero (by simp) hx
      change wt 0 ≤ y.orderTop
      rw [orderTop_eq_wt_order hyne, wt_le_wt, order_mul (by simp) hx, order_single one_ne_zero]
      omega
    obtain ⟨f, hf⟩ := exists_powerSeries_of_mem_O_sub hyO
    have hx_eq : x = HahnSeries.single a 1 * (f : K p) := by
      rw [hf]
      simp only [y, ← mul_assoc, HahnSeries.single_mul_single, add_neg_cancel, one_mul]
      change x = 1 * x
      rw [one_mul]
    have hxp : x ^ p = HahnSeries.single ((p : ℤ) * a) 1 * ((f ^ p : O p) : K p) := by
      conv_lhs => rw [hx_eq]
      rw [mul_pow, HahnSeries.single_pow, one_pow, nsmul_eq_mul, ← PowerSeries.coe_pow]
    have hcoeff_x : ∀ m : ℤ, x.coeff m = ((f : K p)).coeff (m - a) := by
      intro m
      conv_lhs => rw [hx_eq]
      rw [HahnSeries.coeff_single_mul, one_mul]
    have hcoeff_xp : (x ^ p).coeff n = ((f ^ p : O p) : K p).coeff (n - (p : ℤ) * a) := by
      rw [hxp, HahnSeries.coeff_single_mul, one_mul]
    rw [hcoeff_xp, hcoeff_x]
    have hdvd_iff : (p : ℤ) ∣ n ↔ (p : ℤ) ∣ (n - (p : ℤ) * a) := by
      constructor
      · rintro ⟨q, hq⟩; exact ⟨q - a, by linarith⟩
      · rintro ⟨q, hq⟩; exact ⟨q + a, by linarith⟩
    by_cases hneg : n - (p : ℤ) * a < 0
    · have h1 : ((f ^ p : O p) : K p).coeff (n - (p : ℤ) * a) = 0 :=
        (mem_O_sub_iff_coeff_neg_zero _).mp (powerSeries_mem_O_sub (f ^ p)) _ hneg
      rw [h1]
      split_ifs with hd
      · have hdiv_neg : n / (p : ℤ) - a < 0 := by
          obtain ⟨q, rfl⟩ := hd
          rw [Int.mul_ediv_cancel_left q (by omega)]
          nlinarith
        symm
        exact (mem_O_sub_iff_coeff_neg_zero _).mp (powerSeries_mem_O_sub f) _ hdiv_neg
      · rfl
    · have hnonneg : 0 ≤ n - (p : ℤ) * a := by omega
      lift (n - (p : ℤ) * a) to ℕ using hnonneg with d hd_eq
      rw [LaurentSeries.coeff_coe_powerSeries, powerSeries_coeff_pow_p]
      by_cases hd : p ∣ d
      · have hdn : (p : ℤ) ∣ n := hdvd_iff.mpr (Int.ofNat_dvd.mpr hd)
        simp only [hd, hdn, ite_true]
        have hdiv : n / (p : ℤ) - a = ((d / p : ℕ) : ℤ) := by
          obtain ⟨q, hq⟩ := hd
          have hn_eq : n = (p : ℤ) * (a + (q : ℤ)) := by
            have : (d : ℤ) = (p : ℤ) * (q : ℤ) := by exact_mod_cast hq
            linarith
          rw [hn_eq, Int.mul_ediv_cancel_left _ (by omega), hq, Nat.mul_div_cancel_left q hp]
          ring
        rw [hdiv, LaurentSeries.coeff_coe_powerSeries]
      · have hdn : ¬ (p : ℤ) ∣ n := by
          intro h
          apply hd
          exact Int.ofNat_dvd.mp (hdvd_iff.mp h)
        simp only [hd, hdn, ite_false]

end PrimeValuation

/-! ## Section 2: Artin–Schreier Linearity, Positive Tail Solubility, and Exact Obstructions -/

section ArtinSchreier

variable {p : ℕ} [Fact p.Prime]

lemma wp_zero : wp p (0 : K p) = 0 := by
  simp [wp, zero_pow (prime_ne_zero (p := p))]

lemma wp_add (x y : K p) : wp p (x + y) = wp p x + wp p y := by
  simp only [wp, add_pow_char]
  ring

lemma wp_sub (x y : K p) : wp p (x - y) = wp p x - wp p y := by
  simp only [wp, sub_pow_char]
  ring

lemma wp_neg (x : K p) : wp p (-x) = -wp p x := by
  have h := wp_add (p := p) x (-x)
  rw [add_neg_cancel, wp_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma wp_C_mul (c : ZMod p) (x : K p) : wp p (HahnSeries.C c * x) = HahnSeries.C c * wp p x := by
  simp only [wp, mul_pow, ← map_pow, ZMod.pow_card]
  ring

lemma asZero_zero : ASZero p (0 : K p) := ⟨0, wp_zero⟩

lemma asZero_add {x y : K p} (hx : ASZero p x) (hy : ASZero p y) : ASZero p (x + y) := by
  rcases hx with ⟨z₁, rfl⟩; rcases hy with ⟨z₂, rfl⟩
  exact ⟨z₁ + z₂, wp_add z₁ z₂⟩

lemma asZero_sub {x y : K p} (hx : ASZero p x) (hy : ASZero p y) : ASZero p (x - y) := by
  rcases hx with ⟨z₁, rfl⟩; rcases hy with ⟨z₂, rfl⟩
  exact ⟨z₁ - z₂, wp_sub z₁ z₂⟩

lemma asZero_neg {x : K p} (hx : ASZero p x) : ASZero p (-x) := by
  rcases hx with ⟨z, rfl⟩
  exact ⟨-z, wp_neg z⟩

lemma asZero_C_mul (c : ZMod p) {x : K p} (hx : ASZero p x) : ASZero p (HahnSeries.C c * x) := by
  rcases hx with ⟨z, rfl⟩
  exact ⟨HahnSeries.C c * z, wp_C_mul c z⟩

lemma asZero_pow_p_sub (x : K p) : ASZero p (x ^ p - x) := ⟨x, rfl⟩

lemma asEq_refl (x : K p) : ASEq p x x := by
  simp [ASEq, asZero_zero]

lemma asEq_symm {x y : K p} (h : ASEq p x y) : ASEq p y x := by
  simpa [ASEq, neg_sub] using asZero_neg h

lemma asEq_trans {x y z : K p} (h1 : ASEq p x y) (h2 : ASEq p y z) : ASEq p x z := by
  have : x - z = (x - y) + (y - z) := by ring
  rw [ASEq, this]
  exact asZero_add h1 h2

lemma asEq_pow_p (x : K p) : ASEq p (x ^ p) x := asZero_pow_p_sub x

lemma asEq_pow_p_pow (x : K p) : ∀ k : ℕ, ASEq p (x ^ (p ^ k)) x
  | 0 => by simpa using asEq_refl x
  | k + 1 => by
    rw [pow_succ, pow_mul]
    exact asEq_trans (asEq_pow_p (x ^ p ^ k)) (asEq_pow_p_pow x k)

lemma asEq_add {x₁ x₂ y₁ y₂ : K p} (h1 : ASEq p x₁ y₁) (h2 : ASEq p x₂ y₂) :
    ASEq p (x₁ + x₂) (y₁ + y₂) := by
  have : (x₁ + x₂) - (y₁ + y₂) = (x₁ - y₁) + (x₂ - y₂) := by ring
  rw [ASEq, this]
  exact asZero_add h1 h2

lemma asEq_sub {x₁ x₂ y₁ y₂ : K p} (h1 : ASEq p x₁ y₁) (h2 : ASEq p x₂ y₂) :
    ASEq p (x₁ - x₂) (y₁ - y₂) := by
  have : (x₁ - x₂) - (y₁ - y₂) = (x₁ - y₁) - (x₂ - y₂) := by ring
  rw [ASEq, this]
  exact asZero_sub h1 h2

lemma asZero_iff_asEq_zero (x : K p) : ASZero p x ↔ ASEq p x 0 := by
  simp [ASEq]

/-- Recursive coefficient solver for `z^p - z = u` on `𝔪`. -/
private def tailASRec (p : ℕ) [Fact p.Prime] (u : ℕ → ZMod p) : ℕ → ZMod p
  | 0 => 0
  | n + 1 =>
    (if p ∣ (n + 1) then tailASRec p u ((n + 1) / p) else 0) - u (n + 1)
termination_by n => n
decreasing_by
  exact Nat.div_lt_self (Nat.succ_pos n) (Fact.out : p.Prime).one_lt

/-- **Positive tail solubility (`𝔪 ⊆ ℘(K)`)**: every element of `𝔪` is an Artin–Schreier
coboundary. -/
theorem asZero_of_mem_m {u : K p} (hu : u ∈ m_ideal p 1) : ASZero p u := by
  obtain ⟨f, hf⟩ := exists_powerSeries_of_mem_O_sub (m_ideal_subset_O_sub 1 hu)
  have hf0 : PowerSeries.coeff 0 f = 0 := by
    have h0 : u.coeff ((0 : ℕ) : ℤ) = 0 := (mem_m_ideal_iff_coeff_lt_zero 1 u).mp hu 0 (by omega)
    rw [← hf, LaurentSeries.coeff_coe_powerSeries] at h0
    exact h0
  let g : O p := PowerSeries.mk (tailASRec p (fun n => PowerSeries.coeff n f))
  refine ⟨(g : K p), ?_⟩
  rw [← hf, wp, ← PowerSeries.coe_pow, ← PowerSeries.coe_sub]
  congr 1
  ext n
  rw [map_sub, powerSeries_coeff_pow_p]
  cases n with
  | zero =>
    simp [g, tailASRec, hf0]
  | succ k =>
    simp only [g, PowerSeries.coeff_mk]
    have hrec : tailASRec p (fun n => PowerSeries.coeff n f) (k + 1) =
        (if p ∣ (k + 1) then tailASRec p (fun n => PowerSeries.coeff n f) ((k + 1) / p) else 0) -
          PowerSeries.coeff (k + 1) f := by
      conv_lhs => rw [tailASRec.eq_def]
    rw [hrec]
    ring

lemma asEq_of_sub_mem_m {x y : K p} (h : x - y ∈ m_ideal p 1) : ASEq p x y :=
  asZero_of_mem_m h

/-- Any Artin–Schreier root of an element of `𝒪` must itself lie in `𝒪`. -/
lemma root_mem_O_of_wp_mem_O {z : K p} (hz : wp p z ∈ O_sub p) : z ∈ O_sub p := by
  by_contra hnot
  have hzne : z ≠ 0 := by
    intro h; subst h; exact hnot zero_mem_O_sub
  have hlt : z.order < 0 := by
    change ¬ wt 0 ≤ z.orderTop at hnot
    rw [orderTop_eq_wt_order hzne, wt_le_wt] at hnot
    omega
  have hp1 : 1 < p := prime_one_lt (p := p)
  have hord_lt : (z ^ p).orderTop < z.orderTop := by
    rw [orderTop_pow_of_ne_zero hzne p, orderTop_eq_wt_order hzne, wt_lt_wt]
    nlinarith
  have hwp_ord : (wp p z).orderTop = (z ^ p).orderTop := by
    rw [wp, sub_eq_add_neg]
    exact orderTop_add_eq_left (by simpa [orderTop_neg] using hord_lt)
  have hwp_lt : (wp p z).orderTop < wt 0 := by
    rw [hwp_ord, orderTop_pow_of_ne_zero hzne p, wt_lt_wt]
    nlinarith
  exact not_le_of_gt hwp_lt hz

/-- **Obstruction (a) — Constant term**: `℘(K) ∩ 𝒪 ⊆ 𝔪`. -/
theorem coeff_zero_eq_zero_of_asZero_of_mem_O {x : K p} (hxO : x ∈ O_sub p) (hx : ASZero p x) :
    x.coeff 0 = 0 := by
  rcases hx with ⟨z, rfl⟩
  have _ : z ∈ O_sub p := root_mem_O_of_wp_mem_O hxO
  have h0 : (wp p z).coeff 0 = (z ^ p).coeff 0 - z.coeff 0 := rfl
  rw [h0, coeff_pow_p]
  simp

/-- **Obstruction (b) — Prime-to-`p` leading pole**: a nonzero pole whose leading pole order
is not divisible by `p` cannot lie in `℘(K)`. -/
theorem not_asZero_of_order_neg_not_dvd {x : K p} (hx : x ≠ 0) (hneg : x.order < 0)
    (hndvd : ¬ ((p : ℤ) ∣ x.order)) : ¬ ASZero p x := by
  rintro ⟨z, hz⟩
  have hzne : z ≠ 0 := by
    rintro rfl; rw [wp_zero] at hz; exact hx hz.symm
  have hzlt : z.order < 0 := by
    by_contra hge
    have hge' : 0 ≤ z.order := by omega
    have hzO : z ∈ O_sub p := by
      change wt 0 ≤ z.orderTop
      rw [orderTop_eq_wt_order hzne, wt_le_wt]
      exact hge'
    have hwpO : wp p z ∈ O_sub p := sub_mem_O_sub (pow_p_mem_O_sub hzO) hzO
    rw [hz] at hwpO
    change wt 0 ≤ x.orderTop at hwpO
    rw [orderTop_eq_wt_order hx, wt_le_wt] at hwpO
    omega
  have hp1 : 1 < p := prime_one_lt (p := p)
  have hord_lt : (z ^ p).orderTop < z.orderTop := by
    rw [orderTop_pow_of_ne_zero hzne p, orderTop_eq_wt_order hzne, wt_lt_wt]
    nlinarith
  have hwp_ord : x.orderTop = (z ^ p).orderTop := by
    rw [← hz, wp, sub_eq_add_neg]
    exact orderTop_add_eq_left (by simpa [orderTop_neg] using hord_lt)
  rw [orderTop_eq_wt_order hx, orderTop_pow_of_ne_zero hzne p] at hwp_ord
  exact hndvd ⟨z.order, wt_eq_wt.mp hwp_ord⟩

/-- **Obstruction (c) — Isolated primitive polar digit**: if `k ≥ 1`, `p ∤ k`, `x_{-k} ≠ 0`, and
`x_{-k p^h} = 0` for all `h ≥ 1`, then `x ∉ ℘(K)`. -/
theorem not_asZero_of_singleton_primitive {x : K p} {k : ℕ} (hkpos : 0 < k) (hkndvd : ¬ (p ∣ k))
    (hne : x.coeff (-(k : ℤ)) ≠ 0)
    (hzero : ∀ h : ℕ, 0 < h → x.coeff (-((k * p ^ h : ℕ) : ℤ)) = 0) :
    ¬ ASZero p x := by
  rintro ⟨z, hz⟩
  have hp1 : 1 < p := prime_one_lt (p := p)
  have hpz : (p : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (prime_ne_zero (p := p))
  have hray : ∀ h : ℕ, z.coeff (-((k * p ^ h : ℕ) : ℤ)) = -x.coeff (-(k : ℤ)) := by
    intro h
    induction h with
    | zero =>
      simp only [pow_zero, mul_one]
      have h0 := congrArg (fun f : K p => f.coeff (-(k : ℤ))) hz
      change (z ^ p).coeff (-(k : ℤ)) - z.coeff (-(k : ℤ)) = x.coeff (-(k : ℤ)) at h0
      rw [coeff_pow_p] at h0
      have hndvd' : ¬ ((p : ℤ) ∣ -(k : ℤ)) := by
        rw [dvd_neg]
        exact fun h => hkndvd (Int.ofNat_dvd.mp h)
      simp only [hndvd', ite_false, zero_sub] at h0
      exact neg_eq_iff_eq_neg.mp h0
    | succ m ih =>
      have hstep := congrArg (fun f : K p => f.coeff (-((k * p ^ (m + 1) : ℕ) : ℤ))) hz
      change (z ^ p).coeff (-((k * p ^ (m + 1) : ℕ) : ℤ)) -
        z.coeff (-((k * p ^ (m + 1) : ℕ) : ℤ)) = x.coeff (-((k * p ^ (m + 1) : ℕ) : ℤ)) at hstep
      rw [hzero (m + 1) (Nat.succ_pos m), coeff_pow_p] at hstep
      have hdvd : (p : ℤ) ∣ -((k * p ^ (m + 1) : ℕ) : ℤ) := by
        refine ⟨-((k * p ^ m : ℕ) : ℤ), ?_⟩
        push_cast [pow_succ]
        ring
      have hdiv : -((k * p ^ (m + 1) : ℕ) : ℤ) / (p : ℤ) = -((k * p ^ m : ℕ) : ℤ) := by
        have heq : -((k * p ^ (m + 1) : ℕ) : ℤ) = (p : ℤ) * -((k * p ^ m : ℕ) : ℤ) := by
          push_cast [pow_succ]
          ring
        rw [heq, Int.mul_ediv_cancel_left _ hpz]
      simp only [hdvd, ite_true, hdiv, ih, sub_eq_zero] at hstep
      exact hstep.symm
  by_cases hzne : z = 0
  · subst hzne
    have := hray 0
    simp at this
    exact hne this
  · let N : ℕ := (-z.order).toNat + 1
    have hpow_gt : N < p ^ N := Nat.lt_pow_self hp1
    have hlt : wt (-((k * p ^ N : ℕ) : ℤ)) < z.orderTop := by
      rw [orderTop_eq_wt_order hzne, wt_lt_wt]
      have h1 : 1 * p ^ N ≤ k * p ^ N := Nat.mul_le_mul_right _ hkpos
      have hN : -z.order ≤ (N : ℤ) := by dsimp [N]; omega
      omega
    have h0 := coeff_eq_zero_of_lt_orderTop hlt
    rw [hray N] at h0
    exact hne (neg_eq_zero.mp h0)

end ArtinSchreier

/-! ## Section 3: Zero-Kernel `R_y`, Lift-Invariance, Unit-Scaling, and Orbit Rigidity (Theorem 1) -/

section KernelFoundations

variable {p : ℕ} [Fact p.Prime]

lemma zero_mem_R (y : K p) : (0 : K p) ∈ R p y :=
  ⟨zero_mem_m_ideal 1, by simpa using asZero_zero (p := p)⟩

lemma add_mem_R {y u v : K p} (hu : u ∈ R p y) (hv : v ∈ R p y) : u + v ∈ R p y :=
  ⟨add_mem_m_ideal hu.1 hv.1, by rw [add_mul]; exact asZero_add hu.2 hv.2⟩

lemma sub_mem_R {y u v : K p} (hu : u ∈ R p y) (hv : v ∈ R p y) : u - v ∈ R p y :=
  ⟨sub_mem_m_ideal hu.1 hv.1, by rw [sub_mul]; exact asZero_sub hu.2 hv.2⟩

lemma C_mul_mem_R (c : ZMod p) {y u : K p} (hu : u ∈ R p y) : HahnSeries.C c * u ∈ R p y :=
  ⟨mul_O_mem_m_ideal (C_mem_O_sub c) hu.1, by rw [mul_assoc]; exact asZero_C_mul c hu.2⟩

/-- **Lift-invariance on `Q = K/𝒪`**: shifting `y` by an integral series leaves `R_y` unchanged. -/
theorem R_eq_of_sub_mem_O {y y' : K p} (h : y - y' ∈ O_sub p) : R p y = R p y' := by
  ext u
  constructor
  · rintro ⟨hu1, hu2⟩
    refine ⟨hu1, ?_⟩
    have hdiff : u * (y - y') ∈ m_ideal p 1 := by
      simpa [mul_comm] using mul_O_mem_m_ideal h hu1
    have : u * y' = u * y - u * (y - y') := by ring
    rw [this]
    exact asZero_sub hu2 (asZero_of_mem_m hdiff)
  · rintro ⟨hu1, hu2⟩
    refine ⟨hu1, ?_⟩
    have hdiff : u * (y - y') ∈ m_ideal p 1 := by
      simpa [mul_comm] using mul_O_mem_m_ideal h hu1
    have : u * y = u * y' + u * (y - y') := by ring
    rw [this]
    exact asZero_add hu2 (asZero_of_mem_m hdiff)

/-- For integral `y ∈ 𝒪`, `R_y = 𝔪`. -/
theorem R_of_mem_O {y : K p} (hy : y ∈ O_sub p) : R p y = m_ideal p 1 := by
  have h := R_eq_of_sub_mem_O (y := y) (y' := 0) (by simpa using hy)
  rw [h]
  ext u
  simp [R, asZero_zero]

/-- **Ideal containment**: if `y ≠ 0` has pole depth `M` (`y.order = -M`), then `𝔪^{M+1} ⊆ R_y`. -/
theorem m_pow_subset_R {y : K p} {M : ℕ} (hy : y ≠ 0) (hord : y.order = -(M : ℤ)) :
    m_ideal p (M + 1) ⊆ R p y := by
  intro u hu
  refine ⟨m_ideal_mono (Nat.le_add_left 1 M) hu, ?_⟩
  apply asZero_of_mem_m
  change wt 1 ≤ (u * y).orderTop
  have hmul := wt_le_orderTop_mul hu (show wt (-(M : ℤ)) ≤ y.orderTop by
    rw [orderTop_eq_wt_order hy, hord])
  have : ((M + 1 : ℕ) : ℤ) + -(M : ℤ) = 1 := by omega
  rwa [this] at hmul

/-- **Sharpness of ideal containment**: if `y ≠ 0` has pole depth `M`, then `𝔪^M ⊈ R_y`. -/
theorem not_m_pow_subset_R {y : K p} {M : ℕ} (hy : y ≠ 0) (hord : y.order = -(M : ℤ)) :
    ¬ (m_ideal p M ⊆ R p y) := by
  intro hsub
  let u : K p := HahnSeries.single (M : ℤ) (1 : ZMod p)
  have hu_mem : u ∈ m_ideal p M := by
    change wt (M : ℤ) ≤ (HahnSeries.single (M : ℤ) (1 : ZMod p)).orderTop
    rw [orderTop_single_wt one_ne_zero]
  have huR : u ∈ R p y := hsub hu_mem
  have huyO : u * y ∈ O_sub p := by
    change wt 0 ≤ (u * y).orderTop
    have hmul := wt_le_orderTop_mul hu_mem (show wt (-(M : ℤ)) ≤ y.orderTop by
      rw [orderTop_eq_wt_order hy, hord])
    rwa [add_neg_cancel] at hmul
  have hc0 : (u * y).coeff 0 = 0 := coeff_zero_eq_zero_of_asZero_of_mem_O huyO huR.2
  have hc0' : (u * y).coeff 0 = y.coeff (-(M : ℤ)) := by
    dsimp [u]
    rw [HahnSeries.coeff_single_mul, one_mul, zero_sub]
  rw [hc0', ← hord] at hc0
  exact coeff_order_ne_zero' hy hc0

/-- **Unit-scaling law**: for `a ∈ 𝒪^×`, `u ∈ R_{a y} ↔ a u ∈ R_y`. -/
theorem R_unit_mul {a y u : K p} (ha : a ∈ O_units p) :
    u ∈ R p (a * y) ↔ a * u ∈ R p y := by
  change (u ∈ m_ideal p 1 ∧ ASZero p (u * (a * y))) ↔ (a * u ∈ m_ideal p 1 ∧ ASZero p (a * u * y))
  rw [mul_O_units_mem_m_ideal_iff ha]
  have heq : u * (a * y) = a * u * y := by ring
  rw [heq]

/-- **Theorem 1 (`𝒪`-Module Orbit Rigidity Barrier)**:
Any two nonzero poles `y₁, y₂` of the same pole depth have an `𝒪`-unit `a` whose multiplication
automorphism `u ↦ a⁻¹ u` of `𝔪` transports the entire `𝒪`-orbit `{R_{b y₁} : b ∈ 𝒪}` onto
`{R_{b y₂} : b ∈ 𝒪}` simultaneously. -/
theorem same_depth_orbit_rigidity {y₁ y₂ : K p} (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (hord : y₁.order = y₂.order) :
    ∃ a : K p, a ∈ O_units p ∧
      ∀ b : K p, ∀ u : K p, u ∈ R p (b * y₂) ↔ a * u ∈ R p (b * y₁) := by
  let a : K p := y₂ * y₁⁻¹
  have ha : a ∈ O_units p := by
    have hane : a ≠ 0 := mul_ne_zero hy₂ (inv_ne_zero hy₁)
    change a.orderTop = wt 0
    rw [orderTop_eq_wt_order hane, order_mul hy₂ (inv_ne_zero hy₁), order_inv_eq hy₁, hord,
      add_neg_cancel]
  refine ⟨a, ha, fun b u => ?_⟩
  have hby : b * y₂ = a * (b * y₁) := by
    dsimp [a]
    field_simp [hy₁]
  rw [hby]
  exact R_unit_mul ha

end KernelFoundations

/-! ## Section 4: Exact Classification of `Stab(R_y)`, `{z : R_y ⊆ R_z}`, and Transporters (Theorem 2) -/

section StabilizerAndInclusion

variable {p : ℕ} [Fact p.Prime]

/-- Leading-vanishing lemma for `R_{t^{-M}}`: every `u ∈ R_{t^{-M}}` lies in
`𝔪^{((M - 1) mod p) + 1}`. -/
lemma R_monomial_subset_m_rem {M : ℕ} (hM : 1 ≤ M) {u : K p}
    (hu : u ∈ R p (HahnSeries.single (-(M : ℤ)) 1)) :
    u ∈ m_ideal p (((M - 1) % p) + 1) := by
  have hp : 0 < p := prime_pos (p := p)
  rw [mem_m_ideal_iff_coeff_lt_zero]
  intro j hj
  by_cases hjle : j < 1
  · exact (mem_m_ideal_iff_coeff_lt_zero 1 u).mp hu.1 j hjle
  · have hj0 : 0 ≤ j := by omega
    lift j to ℕ using hj0
    have hj_le_r : j ≤ (M - 1) % p := by omega
    have hdiv : M - 1 = p * ((M - 1) / p) + (M - 1) % p := (Nat.div_add_mod (M - 1) p).symm
    have hrem_lt : (M - 1) % p < p := Nat.mod_lt (M - 1) hp
    have hj_lt_M : j < M := by omega
    let k : ℕ := M - j
    have hk_pos : 0 < k := by omega
    have hk_eq : k = p * ((M - 1) / p) + ((M - 1) % p + 1 - j) := by omega
    have hk_ndvd : ¬ (p ∣ k) := by
      intro hdvd
      rw [hk_eq] at hdvd
      have h1 : p ∣ ((M - 1) % p + 1 - j) := (Nat.dvd_add_right (dvd_mul_right p _)).mp hdvd
      have h2 := Nat.le_of_dvd (by omega) h1
      omega
    by_contra hne
    have hprod_k : (u * HahnSeries.single (-(M : ℤ)) 1).coeff (-(k : ℤ)) = u.coeff (j : ℤ) := by
      rw [mul_comm, HahnSeries.coeff_single_mul, one_mul]
      congr 1
      omega
    have hprod_zero : ∀ h : ℕ, 0 < h →
        (u * HahnSeries.single (-(M : ℤ)) 1).coeff (-((k * p ^ h : ℕ) : ℤ)) = 0 := by
      intro h hh
      rw [mul_comm, HahnSeries.coeff_single_mul, one_mul]
      apply (mem_m_ideal_iff_coeff_lt_zero 1 u).mp hu.1
      have hp_le : p ≤ p ^ h := by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ h := Nat.pow_le_pow_right hp hh
      have hkp_ge_M : M ≤ k * p ^ h := by
        have hk_ge : p * ((M - 1) / p) + 1 ≤ k := by omega
        have h1 : k * p ≤ k * p ^ h := Nat.mul_le_mul_left k hp_le
        have h2 : M ≤ k * p := by
          have hmul1 : (p * ((M - 1) / p) + 1) * p ≤ k * p := Nat.mul_le_mul_right p hk_ge
          have hmul2 : p * ((M - 1) / p) ≤ p * ((M - 1) / p) * p :=
            Nat.le_mul_of_pos_right _ hp
          have hmul3 : p * ((M - 1) / p) * p + p = (p * ((M - 1) / p) + 1) * p := by ring
          omega
        exact le_trans h2 h1
      omega
    exact not_asZero_of_singleton_primitive hk_pos hk_ndvd (by rwa [hprod_k]) hprod_zero hu.2

/-- Exact stabilizer of `R_{t^{-M}}` for a monomial pole of depth `M ≥ 1`. -/
lemma Stab_R_monomial {M : ℕ} (hM : 1 ≤ M) (h : K p) :
    h ∈ Stab p (R p (HahnSeries.single (-(M : ℤ)) 1)) ↔
      ∃ c : ZMod p, h - HahnSeries.C c ∈ m_ideal p (stabCutoff p M) := by
  have hp : 0 < p := prime_pos (p := p)
  have hp1 : 1 < p := prime_one_lt (p := p)
  let y : K p := HahnSeries.single (-(M : ℤ)) 1
  have hy_ne : y ≠ 0 := by simp [y]
  have hy_ord : y.order = -(M : ℤ) := order_single one_ne_zero
  constructor
  · intro hh
    refine ⟨h.coeff 0, ?_⟩
    let h' : K p := h - HahnSeries.C (h.coeff 0)
    have hh'_stab : h' ∈ Stab p (R p y) := by
      refine ⟨sub_mem_O_sub hh.1 (C_mem_O_sub _), fun u hu => ?_⟩
      have h1 : h' * u = h * u - HahnSeries.C (h.coeff 0) * u := by ring
      rw [h1]
      exact sub_mem_R (hh.2 u hu) (C_mul_mem_R _ hu)
    have hh'_m : h' ∈ m_ideal p 1 := by
      rw [mem_m_ideal_iff_coeff_lt_zero]
      intro j hj
      by_cases hj0 : j = 0
      · subst hj0
        change h.coeff 0 - (HahnSeries.single 0 (h.coeff 0)).coeff 0 = 0
        rw [coeff_single_same, sub_self]
      · have hlt : j < 0 := by omega
        change h.coeff j - (HahnSeries.single 0 (h.coeff 0)).coeff j = 0
        rw [(mem_O_sub_iff_coeff_neg_zero h).mp hh.1 j hlt, coeff_single_of_ne hj0, sub_self]
    by_contra hnot
    have hh'_ne : h' ≠ 0 := by
      intro h0
      apply hnot
      change h' ∈ m_ideal p (stabCutoff p M)
      rw [h0]
      exact zero_mem_m_ideal _
    have hj_ge1 : 1 ≤ h'.order := by
      have h1 := hh'_m
      change wt 1 ≤ h'.orderTop at h1
      rw [orderTop_eq_wt_order hh'_ne, wt_le_wt] at h1
      exact h1
    have hj_lt : h'.order < (stabCutoff p M : ℤ) := by
      by_contra hge
      apply hnot
      change wt (stabCutoff p M : ℤ) ≤ h'.orderTop
      rw [orderTop_eq_wt_order hh'_ne, wt_le_wt]
      omega
    lift h'.order to ℕ using (by omega : 0 ≤ h'.order) with j hj_eq
    have hj1 : 1 ≤ j := by omega
    have hj_lt_cut : j < stabCutoff p M := by omega
    have hj_le_pq : j ≤ p * ((M - 1) / p) := by
      dsimp [stabCutoff] at hj_lt_cut; omega
    have hq_pos : 1 ≤ (M - 1) / p := by
      have hq_ne : (M - 1) / p ≠ 0 := by
        intro hq0
        rw [hq0, mul_zero] at hj_le_pq
        omega
      exact Nat.one_le_iff_ne_zero.mpr hq_ne
    have hpq_lt_M : p * ((M - 1) / p) < M := by
      have := Nat.div_add_mod (M - 1) p
      omega
    have mk_witness : ∀ k : ℕ, 1 ≤ k → k ≤ (M - 1) / p →
        HahnSeries.single ((M - k : ℕ) : ℤ) (1 : ZMod p) -
        HahnSeries.single ((M - p * k : ℕ) : ℤ) (1 : ZMod p) ∈ R p y := by
      intro k hk1 hkq
      have hpk_lt : p * k < M := lt_of_le_of_lt (Nat.mul_le_mul_left p hkq) hpq_lt_M
      have hk_lt : k < M := lt_of_le_of_lt (Nat.le_mul_of_pos_left k hp) hpk_lt
      refine ⟨sub_mem_m_ideal ?_ ?_, ?_⟩
      · change wt 1 ≤ (HahnSeries.single ((M - k : ℕ) : ℤ) (1 : ZMod p)).orderTop
        rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega
      · change wt 1 ≤ (HahnSeries.single ((M - p * k : ℕ) : ℤ) (1 : ZMod p)).orderTop
        rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega
      · have hprod : (HahnSeries.single ((M - k : ℕ) : ℤ) (1 : ZMod p) -
            HahnSeries.single ((M - p * k : ℕ) : ℤ) (1 : ZMod p)) * y =
            -(wp p (HahnSeries.single (-(k : ℤ)) (1 : ZMod p))) := by
          dsimp [y, wp]
          rw [sub_mul, HahnSeries.single_mul_single, HahnSeries.single_mul_single,
            HahnSeries.single_pow, one_pow, one_mul, nsmul_eq_mul, neg_sub]
          have e1 : ((M - k : ℕ) : ℤ) + -(M : ℤ) = -(k : ℤ) := by omega
          have e2 : ((M - p * k : ℕ) : ℤ) + -(M : ℤ) = (p : ℤ) * -(k : ℤ) := by
            have : ((M - p * k : ℕ) : ℤ) = (M : ℤ) - ((p * k : ℕ) : ℤ) := by omega
            rw [this]; push_cast; ring
          rw [e1, e2]
        rw [hprod]
        exact asZero_neg ⟨_, rfl⟩
    by_cases hpdvd : p ∣ j
    · -- Case 1: p ∣ j
      let k : ℕ := j / p
      have hjk : p * k = j := Nat.mul_div_cancel' hpdvd
      have hk1 : 1 ≤ k := by
        have hk_ne : k ≠ 0 := by
          intro hk0; rw [hk0, mul_zero] at hjk; omega
        exact Nat.one_le_iff_ne_zero.mpr hk_ne
      have hkq : k ≤ (M - 1) / p :=
        Nat.le_of_mul_le_mul_left (by rw [hjk]; exact hj_le_pq) hp
      have hpk_lt : p * k < M := lt_of_le_of_lt (Nat.mul_le_mul_left p hkq) hpq_lt_M
      have hk_lt : k < M := lt_of_le_of_lt (Nat.le_mul_of_pos_left k hp) hpk_lt
      let u : K p := HahnSeries.single ((M - k : ℕ) : ℤ) (1 : ZMod p) -
                     HahnSeries.single ((M - p * k : ℕ) : ℤ) (1 : ZMod p)
      have hhuR : h' * u ∈ R p y := hh'_stab.2 u (mk_witness k hk1 hkq)
      have huy_eq : u * y = HahnSeries.single (-(k : ℤ)) 1 - HahnSeries.single (-(j : ℤ)) 1 := by
        dsimp [u, y]
        rw [sub_mul, HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul]
        have e1 : ((M - k : ℕ) : ℤ) + -(M : ℤ) = -(k : ℤ) := by omega
        have e2 : ((M - p * k : ℕ) : ℤ) + -(M : ℤ) = -(j : ℤ) := by omega
        rw [e1, e2]
      have hterm : h' * u * y =
          h' * HahnSeries.single (-(k : ℤ)) 1 - h' * HahnSeries.single (-(j : ℤ)) 1 := by
        rw [mul_assoc, huy_eq, mul_sub]
      have h1O : h' * HahnSeries.single (-(k : ℤ)) 1 ∈ m_ideal p 1 := by
        change wt 1 ≤ (h' * HahnSeries.single (-(k : ℤ)) 1).orderTop
        have hne1 : h' * HahnSeries.single (-(k : ℤ)) 1 ≠ 0 := mul_ne_zero hh'_ne (by simp)
        rw [orderTop_eq_wt_order hne1, order_mul hh'_ne (by simp),
          order_single one_ne_zero, ← hj_eq, wt_le_wt]
        nlinarith
      have h2O : h' * HahnSeries.single (-(j : ℤ)) 1 ∈ O_sub p := by
        change wt 0 ≤ (h' * HahnSeries.single (-(j : ℤ)) 1).orderTop
        have hne2 : h' * HahnSeries.single (-(j : ℤ)) 1 ≠ 0 := mul_ne_zero hh'_ne (by simp)
        rw [orderTop_eq_wt_order hne2, order_mul hh'_ne (by simp),
          order_single one_ne_zero, ← hj_eq, wt_le_wt]
        omega
      have hprodO : h' * u * y ∈ O_sub p := by
        rw [hterm]
        exact sub_mem_O_sub (m_ideal_subset_O_sub 1 h1O) h2O
      have hc0 := coeff_zero_eq_zero_of_asZero_of_mem_O hprodO hhuR.2
      rw [hterm] at hc0
      have hc1 : (h' * HahnSeries.single (-(k : ℤ)) 1).coeff 0 = 0 :=
        (mem_m_ideal_iff_coeff_lt_zero 1 _).mp h1O 0 (by omega)
      have hc2 : (h' * HahnSeries.single (-(j : ℤ)) 1).coeff 0 = h'.coeff (j : ℤ) := by
        rw [mul_comm, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add, zero_add]
      change (h' * HahnSeries.single (-(k : ℤ)) 1).coeff 0 -
        (h' * HahnSeries.single (-(j : ℤ)) 1).coeff 0 = 0 at hc0
      rw [hc1, hc2, zero_sub, neg_eq_zero, hj_eq] at hc0
      exact coeff_order_ne_zero' hh'_ne hc0
    · -- Case 2: p ∤ j
      let k : ℕ := j / p + 1
      have hk1 : 1 ≤ k := Nat.succ_pos _
      have hjm : p * (j / p) + j % p = j := Nat.div_add_mod j p
      have hrem_pos : 0 < j % p := Nat.pos_of_ne_zero (fun h0 => hpdvd (Nat.dvd_of_mod_eq_zero h0))
      have hj_div_lt : j / p < (M - 1) / p :=
        Nat.lt_of_mul_lt_mul_left (by omega : p * (j / p) < p * ((M - 1) / p))
      have hkq : k ≤ (M - 1) / p := Nat.succ_le_of_lt hj_div_lt
      have hpk_lt : p * k < M := lt_of_le_of_lt (Nat.mul_le_mul_left p hkq) hpq_lt_M
      have hk_lt : k < M := lt_of_le_of_lt (Nat.le_mul_of_pos_left k hp) hpk_lt
      let u : K p := HahnSeries.single ((M - k : ℕ) : ℤ) (1 : ZMod p) -
                     HahnSeries.single ((M - p * k : ℕ) : ℤ) (1 : ZMod p)
      have hhuR : h' * u ∈ R p y := hh'_stab.2 u (mk_witness k hk1 hkq)
      have huy_eq : u * y = HahnSeries.single (-(k : ℤ)) 1 - HahnSeries.single (-((p * k : ℕ) : ℤ)) 1 := by
        dsimp [u, y]
        rw [sub_mul, HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul]
        have e1 : ((M - k : ℕ) : ℤ) + -(M : ℤ) = -(k : ℤ) := by omega
        have e2 : ((M - p * k : ℕ) : ℤ) + -(M : ℤ) = -((p * k : ℕ) : ℤ) := by omega
        rw [e1, e2]
        push_cast
        rfl
      have hterm : h' * u * y =
          h' * HahnSeries.single (-(k : ℤ)) 1 - h' * HahnSeries.single (-((p * k : ℕ) : ℤ)) 1 := by
        rw [mul_assoc, huy_eq, mul_sub]
      have hne1 : h' * HahnSeries.single (-(k : ℤ)) 1 ≠ 0 := mul_ne_zero hh'_ne (by simp)
      have hne2 : h' * HahnSeries.single (-((p * k : ℕ) : ℤ)) 1 ≠ 0 := mul_ne_zero hh'_ne (by simp)
      have hord1 : (h' * HahnSeries.single (-(k : ℤ)) 1).order = (j : ℤ) - (k : ℤ) := by
        rw [order_mul hh'_ne (by simp), order_single one_ne_zero, ← hj_eq]; ring
      have hord2 : (h' * HahnSeries.single (-((p * k : ℕ) : ℤ)) 1).order =
          (j : ℤ) - ((p * k : ℕ) : ℤ) := by
        rw [order_mul hh'_ne (by simp), order_single one_ne_zero, ← hj_eq]; ring
      have hlt_ord : (-(h' * HahnSeries.single (-((p * k : ℕ) : ℤ)) 1)).orderTop <
          (h' * HahnSeries.single (-(k : ℤ)) 1).orderTop := by
        rw [orderTop_neg, orderTop_eq_wt_order hne2, orderTop_eq_wt_order hne1, hord2, hord1, wt_lt_wt]
        have : k < p * k := by nlinarith
        omega
      have hprod_ordTop : (h' * u * y).orderTop = wt ((j : ℤ) - ((p * k : ℕ) : ℤ)) := by
        rw [hterm, sub_eq_add_neg, orderTop_add_eq_right hlt_ord, orderTop_neg,
          orderTop_eq_wt_order hne2, hord2]
      obtain ⟨hprod_ne, hprod_ord⟩ := order_eq_of_orderTop_eq_wt hprod_ordTop
      have hneg : (h' * u * y).order < 0 := by
        rw [hprod_ord]
        have hrem_lt : j % p < p := Nat.mod_lt j hp
        have : j < p * k := by dsimp [k]; nlinarith
        omega
      have hndvd_ord : ¬ ((p : ℤ) ∣ (h' * u * y).order) := by
        rw [hprod_ord]
        intro hd
        have hpk_dvd : (p : ℤ) ∣ ((p * k : ℕ) : ℤ) := by push_cast; exact dvd_mul_right _ _
        have hj_dvd : (p : ℤ) ∣ (j : ℤ) := by
          have : (j : ℤ) = ((j : ℤ) - ((p * k : ℕ) : ℤ)) + ((p * k : ℕ) : ℤ) := by ring
          rw [this]; exact dvd_add hd hpk_dvd
        exact hpdvd (Int.ofNat_dvd.mp hj_dvd)
      exact not_asZero_of_order_neg_not_dvd hprod_ne hneg hndvd_ord hhuR.2
  · -- Sufficiency
    rintro ⟨c, htail⟩
    have hh_eq : h = HahnSeries.C c + (h - HahnSeries.C c) := by ring
    refine ⟨by rw [hh_eq]; exact add_mem_O_sub (C_mem_O_sub c) (m_ideal_subset_O_sub _ htail), ?_⟩
    intro u hu
    rw [hh_eq, add_mul]
    apply add_mem_R (C_mul_mem_R c hu)
    have hu_rem : u ∈ m_ideal p (((M - 1) % p) + 1) := R_monomial_subset_m_rem hM hu
    have hprod := mul_mem_m_ideal htail hu_rem
    have hsum_eq : stabCutoff p M + (((M - 1) % p) + 1) = M + 1 := by
      dsimp [stabCutoff]
      have := Nat.div_add_mod (M - 1) p
      omega
    rw [hsum_eq] at hprod
    exact m_pow_subset_R hy_ne hy_ord hprod

/-- **Theorem 2a (Exact Classification of `Stab(R_y)`)**:
For EVERY nonzero pole `y ∈ K \ 𝒪` of depth `M ≥ 1` (`y.order = -M`),
`Stab(R_y) = 𝔽_p + 𝔪^{p ⌊(M-1)/p⌋ + 1}` — completely independent of `y`'s digits! -/
theorem Stab_R_eq {y : K p} {M : ℕ} (hM : 1 ≤ M) (hy : y ≠ 0) (hord : y.order = -(M : ℤ))
    (h : K p) :
    h ∈ Stab p (R p y) ↔ ∃ c : ZMod p, h - HahnSeries.C c ∈ m_ideal p (stabCutoff p M) := by
  let a : K p := y * HahnSeries.single (M : ℤ) 1
  have ha : a ∈ O_units p := by
    have hne : a ≠ 0 := mul_ne_zero hy (by simp)
    change a.orderTop = wt 0
    rw [orderTop_eq_wt_order hne, order_mul hy (by simp), hord, order_single one_ne_zero,
      neg_add_cancel]
  have hy_eq : y = a * HahnSeries.single (-(M : ℤ)) 1 := by
    dsimp [a]
    rw [mul_assoc, HahnSeries.single_mul_single, add_neg_cancel, one_mul]
    change y = y * 1
    rw [mul_one]
  have hstab_eq : Stab p (R p y) = Stab p (R p (HahnSeries.single (-(M : ℤ)) 1)) := by
    ext g
    change (g ∈ O_sub p ∧ ∀ u ∈ R p y, g * u ∈ R p y) ↔
      (g ∈ O_sub p ∧ ∀ u ∈ R p (HahnSeries.single (-(M : ℤ)) 1),
        g * u ∈ R p (HahnSeries.single (-(M : ℤ)) 1))
    simp only [hy_eq, R_unit_mul ha]
    constructor
    · rintro ⟨hgO, hgu⟩
      refine ⟨hgO, fun u hu => ?_⟩
      have h1 := hgu (a⁻¹ * u) (by rwa [← mul_assoc, mul_inv_cancel₀ (O_units_ne_zero ha), one_mul])
      have h2 : a * (g * (a⁻¹ * u)) = g * u := by
        rw [← mul_assoc, mul_comm a g, mul_assoc g a, ← mul_assoc a a⁻¹,
          mul_inv_cancel₀ (O_units_ne_zero ha), one_mul]
      rwa [h2] at h1
    · rintro ⟨hgO, hgu⟩
      refine ⟨hgO, fun u hu => ?_⟩
      have h1 := hgu (a * u) hu
      have h2 : a * (g * u) = g * (a * u) := by ring
      rwa [h2]
  rw [hstab_eq]
  exact Stab_R_monomial hM h

/-- Corollary: `Stab(R_y)` depends solely on the pole depth of `y`. -/
theorem Stab_R_eq_of_same_depth {y₁ y₂ : K p} {M : ℕ} (hM : 1 ≤ M)
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (h1 : y₁.order = -(M : ℤ)) (h2 : y₂.order = -(M : ℤ)) :
    Stab p (R p y₁) = Stab p (R p y₂) := by
  ext h
  rw [Stab_R_eq hM hy₁ h1, Stab_R_eq hM hy₂ h2]

/-- **Theorem 2b (Exact Kernel-Inclusion Classification)**:
For any pole `y` of depth `M ≥ 1` and any `z ∈ K`,
`R_y ⊆ R_z ↔ ∃ c ∈ 𝔽_p, z - c y ∈ t^{-((M-1) mod p)} 𝒪`. -/
theorem R_subset_R_iff {y z : K p} {M : ℕ} (hM : 1 ≤ M) (hy : y ≠ 0) (hord : y.order = -(M : ℤ)) :
    R p y ⊆ R p z ↔
      ∃ c : ZMod p, wt (-(((M - 1) % p : ℕ) : ℤ)) ≤ (z - HahnSeries.C c * y).orderTop := by
  have hcut_nat : stabCutoff p M + (M - 1) % p = M := by
    dsimp [stabCutoff]
    have := Nat.div_add_mod (M - 1) p
    omega
  have hcut : (stabCutoff p M : ℤ) + -(M : ℤ) = -(((M - 1) % p : ℕ) : ℤ) := by omega
  constructor
  · intro hsub
    have hzyO : z * y⁻¹ ∈ O_sub p := by
      by_contra hnot
      have hzne : z ≠ 0 := by
        rintro rfl; simp [zero_mem_O_sub] at hnot
      have hlt : z.order < -(M : ℤ) := by
        have hne : z * y⁻¹ ≠ 0 := mul_ne_zero hzne (inv_ne_zero hy)
        change ¬ wt 0 ≤ (z * y⁻¹).orderTop at hnot
        rw [orderTop_eq_wt_order hne, order_mul hzne (inv_ne_zero hy),
          order_inv_eq hy, hord, wt_le_wt] at hnot
        omega
      let N : ℕ := (-z.order).toNat
      have hNz : z.order = -(N : ℤ) := by dsimp [N]; omega
      have hNge : M + 1 ≤ N := by omega
      have hsubN : m_ideal p N ⊆ R p z :=
        Set.Subset.trans (m_ideal_mono hNge) (Set.Subset.trans (m_pow_subset_R hy hord) hsub)
      exact not_m_pow_subset_R hzne hNz hsubN
    let h : K p := z * y⁻¹
    have hz_eq : z = h * y := by dsimp [h]; rw [mul_assoc, inv_mul_cancel₀ hy, mul_one]
    have hh_stab : h ∈ Stab p (R p y) := by
      refine ⟨hzyO, fun u hu => ?_⟩
      have huz := hsub hu
      refine ⟨mul_O_mem_m_ideal hzyO hu.1, ?_⟩
      have : h * u * y = u * z := by rw [hz_eq]; ring
      rw [this]
      exact huz.2
    obtain ⟨c, hc⟩ := (Stab_R_eq hM hy hord h).mp hh_stab
    refine ⟨c, ?_⟩
    have hdiff : z - HahnSeries.C c * y = (h - HahnSeries.C c) * y := by rw [hz_eq]; ring
    rw [hdiff, ← hcut]
    exact wt_le_orderTop_mul hc (show wt (-(M : ℤ)) ≤ y.orderTop by rw [orderTop_eq_wt_order hy, hord])
  · rintro ⟨c, hc⟩
    let h : K p := z * y⁻¹
    have hz_eq : z = h * y := by dsimp [h]; rw [mul_assoc, inv_mul_cancel₀ hy, mul_one]
    have htail : h - HahnSeries.C c ∈ m_ideal p (stabCutoff p M) := by
      have heq : h - HahnSeries.C c = (z - HahnSeries.C c * y) * y⁻¹ := by
        dsimp [h]; field_simp [hy]
      rw [heq]
      change wt (stabCutoff p M : ℤ) ≤ ((z - HahnSeries.C c * y) * y⁻¹).orderTop
      have hsum : (stabCutoff p M : ℤ) = -(((M - 1) % p : ℕ) : ℤ) + (M : ℤ) := by omega
      rw [hsum]
      exact wt_le_orderTop_mul hc (show wt (M : ℤ) ≤ (y⁻¹).orderTop by
        rw [orderTop_inv_eq hy, hord, neg_neg])
    have hh_stab : h ∈ Stab p (R p y) := (Stab_R_eq hM hy hord h).mpr ⟨c, htail⟩
    intro u hu
    refine ⟨hu.1, ?_⟩
    have hhu := hh_stab.2 u hu
    have : u * z = h * u * y := by rw [hz_eq]; ring
    rw [this]
    exact hhu.2

/-- **Theorem 2c (Exact Transporter Classification)**:
For any pole `y` of depth `M ≥ 1`, any `z ∈ K`, and `h ∈ 𝒪`,
`h * R_y ⊆ R_z ↔ ∃ c ∈ 𝔽_p, h * z - c * y ∈ t^{-((M-1) mod p)} 𝒪`. -/
theorem Transp_R_iff {y z h : K p} {M : ℕ} (hM : 1 ≤ M) (hy : y ≠ 0) (hord : y.order = -(M : ℤ))
    (hh : h ∈ O_sub p) :
    (∀ u ∈ R p y, h * u ∈ R p z) ↔
      ∃ c : ZMod p, wt (-(((M - 1) % p : ℕ) : ℤ)) ≤ (h * z - HahnSeries.C c * y).orderTop := by
  rw [← R_subset_R_iff hM hy hord]
  constructor
  · intro htr u hu
    refine ⟨hu.1, ?_⟩
    have := (htr u hu).2
    rwa [show u * (h * z) = h * u * z by ring]
  · intro hsub u hu
    refine ⟨mul_O_mem_m_ideal hh hu.1, ?_⟩
    have := (hsub hu).2
    rwa [show h * u * z = u * (h * z) by ring]

end StabilizerAndInclusion

/-! ## Section 5: Exact Frobenius-Pullback Dichotomy `F⁻¹(R_y)` (Theorem 3) -/

section FrobeniusPullback

variable {p : ℕ} [Fact p.Prime]

/-- **Theorem 3a**: On `K^p`, the Frobenius-pullback kernel recovers the `p`-th root kernel:
`F⁻¹(R_{z^p}) = R_z`. -/
theorem frobPullbackR_pow_p (z : K p) : FrobPullbackR p (z ^ p) = R p z := by
  ext u
  change (u ∈ m_ideal p 1 ∧ ASZero p (u ^ p * z ^ p)) ↔ (u ∈ m_ideal p 1 ∧ ASZero p (u * z))
  rw [← mul_pow]
  constructor
  · rintro ⟨hu1, hu2⟩
    refine ⟨hu1, ?_⟩
    rw [asZero_iff_asEq_zero] at hu2 ⊢
    exact asEq_trans (asEq_symm (asEq_pow_p (u * z))) hu2
  · rintro ⟨hu1, hu2⟩
    refine ⟨hu1, ?_⟩
    rw [asZero_iff_asEq_zero] at hu2 ⊢
    exact asEq_trans (asEq_pow_p (u * z)) hu2

/-- **Theorem 3b**: Whenever `y ≠ 0` has pole depth `M` with `p ∤ M`, the Frobenius-pullback
kernel collapses to the exact ideal `F⁻¹(R_y) = 𝔪^{⌊M/p⌋ + 1}` (completely independent of `y`'s
coefficients). -/
theorem frobPullbackR_of_not_dvd {y : K p} {M : ℕ} (hy : y ≠ 0)
    (hord : y.order = -(M : ℤ)) (hndvd : ¬ (p ∣ M)) :
    FrobPullbackR p y = m_ideal p (M / p + 1) := by
  have hp : 0 < p := prime_pos (p := p)
  have hdiv : p * (M / p) + M % p = M := Nat.div_add_mod M p
  have hrem_pos : 0 < M % p := Nat.pos_of_ne_zero (fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0))
  have hrem_lt : M % p < p := Nat.mod_lt M hp
  ext u
  constructor
  · rintro ⟨hu1, hu2⟩
    by_contra hnot
    have hune : u ≠ 0 := by
      rintro rfl; exact hnot (zero_mem_m_ideal _)
    have hu_ge1 : 1 ≤ u.order := by
      change wt 1 ≤ u.orderTop at hu1
      rw [orderTop_eq_wt_order hune, wt_le_wt] at hu1
      exact hu1
    have hu_le : u.order ≤ (M / p : ℤ) := by
      change ¬ wt ((M / p + 1 : ℕ) : ℤ) ≤ u.orderTop at hnot
      rw [orderTop_eq_wt_order hune, wt_le_wt] at hnot
      omega
    have hprod_ne : u ^ p * y ≠ 0 := mul_ne_zero (pow_ne_zero p hune) hy
    have hprod_ord : (u ^ p * y).order = (p : ℤ) * u.order - (M : ℤ) := by
      rw [order_mul (pow_ne_zero p hune) hy, order_pow_eq, hord]; ring
    have hneg : (u ^ p * y).order < 0 := by
      rw [hprod_ord]
      have : p * (M / p) < M := by omega
      nlinarith
    have hndvd_ord : ¬ ((p : ℤ) ∣ (u ^ p * y).order) := by
      rw [hprod_ord]
      intro hd
      have hM_dvd : (p : ℤ) ∣ (M : ℤ) := by
        have : (M : ℤ) = (p : ℤ) * u.order - ((p : ℤ) * u.order - (M : ℤ)) := by ring
        rw [this]
        exact dvd_sub (dvd_mul_right _ _) hd
      exact hndvd (Int.ofNat_dvd.mp hM_dvd)
    exact not_asZero_of_order_neg_not_dvd hprod_ne hneg hndvd_ord hu2
  · intro hu
    refine ⟨m_ideal_mono (Nat.le_add_left 1 (M / p)) hu, ?_⟩
    apply asZero_of_mem_m
    change wt 1 ≤ (u ^ p * y).orderTop
    have hpow := wt_le_orderTop_pow p hu
    have hmul := wt_le_orderTop_mul hpow (show wt (-(M : ℤ)) ≤ y.orderTop by
      rw [orderTop_eq_wt_order hy, hord])
    have hge1 : (1 : ℤ) ≤ (p : ℤ) * ((M / p + 1 : ℕ) : ℤ) + -(M : ℤ) := by
      have : M < p * (M / p + 1) := by nlinarith
      omega
    exact le_trans (wt_le_wt.mpr hge1) hmul

end FrobeniusPullback

/-! ## Section 6: Universal `K^p` Kernel-Sum Collapse and Exact Stabilizer (Theorem 4) -/

section UniversalKpCollapse

variable {p : ℕ} [Fact p.Prime]

lemma mem_KpTarget_subset_m {N : ℕ} {u : K p} (hu : u ∈ KpTarget p N) (hN : 1 ≤ N) :
    u ∈ m_ideal p 1 := by
  have hp1 : 1 ≤ p := Nat.succ_le_of_lt (prime_pos (p := p))
  rcases hu with ⟨a, b, ha, hb, rfl⟩
  have hap : a ^ p ∈ m_ideal p 1 := m_ideal_mono (by simpa using hp1) (pow_p_mem_m_ideal ha)
  exact add_mem_m_ideal hap (m_ideal_mono hN hb)

lemma add_mem_KpTarget {N : ℕ} {u v : K p} (hu : u ∈ KpTarget p N) (hv : v ∈ KpTarget p N) :
    u + v ∈ KpTarget p N := by
  rcases hu with ⟨a₁, b₁, ha₁, hb₁, rfl⟩
  rcases hv with ⟨a₂, b₂, ha₂, hb₂, rfl⟩
  refine ⟨a₁ + a₂, b₁ + b₂, add_mem_m_ideal ha₁ ha₂, add_mem_m_ideal hb₁ hb₂, ?_⟩
  rw [add_pow_char]
  ring

/-- Coefficient characterization of `KpTarget p N = (𝔪 ∩ 𝒪^p) + 𝔪^N`. -/
lemma mem_KpTarget_iff_coeff {N : ℕ} (_hN : 1 ≤ N) {u : K p} (hu : u ∈ m_ideal p 1) :
    u ∈ KpTarget p N ↔ ∀ i : ℕ, 1 ≤ i → i < N → ¬ (p ∣ i) → u.coeff (i : ℤ) = 0 := by
  have hp : 0 < p := prime_pos (p := p)
  have hp1 : 1 ≤ p := Nat.succ_le_of_lt hp
  constructor
  · rintro ⟨a, b, _ha, hb, rfl⟩ i _hi1 hiN hindvd
    change (a ^ p).coeff (i : ℤ) + b.coeff (i : ℤ) = 0
    rw [coeff_pow_p]
    have hindvd' : ¬ ((p : ℤ) ∣ (i : ℤ)) := fun h => hindvd (Int.ofNat_dvd.mp h)
    have hb0 : b.coeff (i : ℤ) = 0 := (mem_m_ideal_iff_coeff_lt_zero N b).mp hb (i : ℤ) (by omega)
    simp [hindvd', hb0]
  · intro hzero
    obtain ⟨f, hf⟩ := exists_powerSeries_of_mem_O_sub (m_ideal_subset_O_sub 1 hu)
    let a_ser : O p := PowerSeries.mk (fun k => if k = 0 then 0 else PowerSeries.coeff (p * k) f)
    let a : K p := (a_ser : K p)
    have ha : a ∈ m_ideal p 1 := by
      rw [mem_m_ideal_iff_coeff_lt_zero]
      intro j hj
      by_cases hj0 : j = 0
      · subst hj0
        change ((a_ser : K p)).coeff ((0 : ℕ) : ℤ) = 0
        rw [LaurentSeries.coeff_coe_powerSeries]
        simp [a_ser]
      · exact (mem_O_sub_iff_coeff_neg_zero _).mp (powerSeries_mem_O_sub a_ser) j (by omega)
    refine ⟨a, u - a ^ p, ha, ?_, by ring⟩
    rw [mem_m_ideal_iff_coeff_lt_zero]
    intro j hj
    by_cases hj1 : j < 1
    · have hap : a ^ p ∈ m_ideal p 1 := m_ideal_mono (by simpa using hp1) (pow_p_mem_m_ideal ha)
      exact (mem_m_ideal_iff_coeff_lt_zero 1 _).mp (sub_mem_m_ideal hu hap) j hj1
    · lift j to ℕ using (by omega : 0 ≤ j)
      change u.coeff (j : ℤ) - (a ^ p).coeff (j : ℤ) = 0
      rw [coeff_pow_p]
      by_cases hpdvd : p ∣ j
      · have hpdvd' : (p : ℤ) ∣ (j : ℤ) := Int.ofNat_dvd.mpr hpdvd
        have hdiv_eq : (j : ℤ) / (p : ℤ) = ((j / p : ℕ) : ℤ) := by
          obtain ⟨q, rfl⟩ := hpdvd
          rw [Nat.mul_div_cancel_left q hp]
          push_cast
          exact Int.mul_ediv_cancel_left (q : ℤ) (by omega)
        have hjdiv_ne : j / p ≠ 0 := by
          intro h0
          have : p * (j / p) = j := Nat.mul_div_cancel' hpdvd
          rw [h0, mul_zero] at this
          omega
        simp only [hpdvd', ite_true, hdiv_eq]
        change u.coeff (j : ℤ) - ((a_ser : K p)).coeff ((j / p : ℕ) : ℤ) = 0
        rw [LaurentSeries.coeff_coe_powerSeries]
        simp only [a_ser, PowerSeries.coeff_mk, hjdiv_ne, ite_false, Nat.mul_div_cancel' hpdvd]
        rw [← hf, LaurentSeries.coeff_coe_powerSeries, sub_self]
      · have hpdvd' : ¬ ((p : ℤ) ∣ (j : ℤ)) := fun h => hpdvd (Int.ofNat_dvd.mp h)
        simp only [hpdvd', ite_false, sub_zero]
        exact hzero j (by omega) (by omega) hpdvd

lemma sumCutoff_ge_one {m₀ : ℕ} (hm : 1 ≤ m₀) : 1 ≤ sumCutoff p (p * m₀) := by
  have hp : 0 < p := prime_pos (p := p)
  have hp1 : 1 < p := prime_one_lt (p := p)
  dsimp [sumCutoff]
  rw [Nat.mul_div_cancel_left m₀ hp]
  have hge : m₀ + 1 ≤ p * m₀ := by
    have : 2 * m₀ ≤ p * m₀ := Nat.mul_le_mul_right m₀ hp1
    omega
  split_ifs <;> omega

lemma sumCutoff_mono {m₀ n₀ : ℕ} (h : m₀ ≤ n₀) :
    sumCutoff p (p * m₀) ≤ sumCutoff p (p * n₀) := by
  have hp : 0 < p := prime_pos (p := p)
  have hp1 : 1 < p := prime_one_lt (p := p)
  have hpm1 : 1 ≤ p - 1 := by omega
  dsimp [sumCutoff]
  rw [Nat.mul_div_cancel_left m₀ hp, Nat.mul_div_cancel_left n₀ hp]
  have h1 : p * m₀ - m₀ = (p - 1) * m₀ := by
    have : p * m₀ = (p - 1) * m₀ + m₀ := by
      rw [← Nat.succ_mul, show (p - 1).succ = p by omega]
    omega
  have h2 : p * n₀ - n₀ = (p - 1) * n₀ := by
    have : p * n₀ = (p - 1) * n₀ + n₀ := by
      rw [← Nat.succ_mul, show (p - 1).succ = p by omega]
    omega
  rw [h1, h2]
  by_cases heq : m₀ = n₀
  · subst heq; exact le_rfl
  · have hlt : m₀ + 1 ≤ n₀ := lt_of_le_of_ne h heq
    have hdiff : (p - 1) * m₀ + 1 ≤ (p - 1) * n₀ := by
      have : (p - 1) * (m₀ + 1) ≤ (p - 1) * n₀ := Nat.mul_le_mul_left (p - 1) hlt
      have : (p - 1) * m₀ + (p - 1) = (p - 1) * (m₀ + 1) := by ring
      omega
    split_ifs <;> omega

/-- **Single-kernel containment on `K^p`**: for ANY `y = y₀^p` (`y₀ ≠ 0`, depth `m₀ ≥ 1`),
`R_{y₀^p} ⊆ (𝔪 ∩ 𝒪^p) + 𝔪^{N(p m₀)}`. -/
theorem R_subset_KpTarget {y₀ : K p} {m₀ : ℕ} (hm : 1 ≤ m₀) (hy₀ : y₀ ≠ 0)
    (hord : y₀.order = -(m₀ : ℤ)) :
    R p (y₀ ^ p) ⊆ KpTarget p (sumCutoff p (p * m₀)) := by
  have hp : 0 < p := prime_pos (p := p)
  let M : ℕ := p * m₀
  let c : K p := y₀ * HahnSeries.single (m₀ : ℤ) 1
  have hc : c ∈ O_units p := by
    have hne : c ≠ 0 := mul_ne_zero hy₀ (by simp)
    change c.orderTop = wt 0
    rw [orderTop_eq_wt_order hne, order_mul hy₀ (by simp), hord, order_single one_ne_zero,
      neg_add_cancel]
  have hy₀_eq : y₀ = c * HahnSeries.single (-(m₀ : ℤ)) 1 := by
    dsimp [c]
    rw [mul_assoc, HahnSeries.single_mul_single, add_neg_cancel, one_mul]
    change y₀ = y₀ * 1
    rw [mul_one]
  have hyp_eq : y₀ ^ p = c ^ p * HahnSeries.single (-(M : ℤ)) 1 := by
    conv_lhs => rw [hy₀_eq]
    rw [mul_pow, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
    exact congrArg (fun k => c ^ p * HahnSeries.single k 1) (by dsimp only [M]; push_cast; ring)
  have hcp : c ^ p ∈ O_units p := pow_mem_O_units hc p
  intro u hu
  rw [hyp_eq, R_unit_mul hcp] at hu
  let v : K p := c ^ p * u
  have hv_mem : v ∈ KpTarget p (sumCutoff p M) := by
    rw [mem_KpTarget_iff_coeff (sumCutoff_ge_one hm) hu.1]
    intro i hi1 hiN hindvd
    have hMdiv : M / p = m₀ := Nat.mul_div_cancel_left m₀ hp
    have hi_le : i ≤ M - m₀ := by
      dsimp [sumCutoff] at hiN
      rw [hMdiv] at hiN
      split_ifs at hiN <;> omega
    let k : ℕ := M - i
    have hk_ge : m₀ ≤ k := by omega
    have hk_pos : 0 < k := by omega
    have hk_ndvd : ¬ (p ∣ k) := by
      intro hd
      apply hindvd
      have hMdvd : p ∣ M := dvd_mul_right p m₀
      have : i = M - k := by omega
      rw [this]
      exact Nat.dvd_sub hMdvd hd
    by_contra hvne
    have hprod_k : (v * HahnSeries.single (-(M : ℤ)) 1).coeff (-(k : ℤ)) = v.coeff (i : ℤ) := by
      rw [mul_comm, HahnSeries.coeff_single_mul, one_mul]
      congr 1
      omega
    have hprod_zero : ∀ h : ℕ, 0 < h →
        (v * HahnSeries.single (-(M : ℤ)) 1).coeff (-((k * p ^ h : ℕ) : ℤ)) = 0 := by
      intro h hh
      rw [mul_comm, HahnSeries.coeff_single_mul, one_mul]
      apply (mem_m_ideal_iff_coeff_lt_zero 1 v).mp hu.1
      have hp_le : p ≤ p ^ h := by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ h := Nat.pow_le_pow_right hp hh
      have hkp_ge : M ≤ k * p ^ h := by
        calc M = p * m₀ := rfl
          _ = m₀ * p := Nat.mul_comm p m₀
          _ ≤ k * p := Nat.mul_le_mul_right p hk_ge
          _ ≤ k * p ^ h := Nat.mul_le_mul_left k hp_le
      omega
    exact not_asZero_of_singleton_primitive hk_pos hk_ndvd (by rwa [hprod_k]) hprod_zero hu.2
  rcases hv_mem with ⟨a, b, ha, hb, hv_eq⟩
  have hcinvO : c⁻¹ ∈ O_sub p := O_units_subset_O_sub (inv_mem_O_units hc)
  have hcpinvO : (c⁻¹) ^ p ∈ O_sub p := pow_p_mem_O_sub hcinvO
  refine ⟨c⁻¹ * a, (c⁻¹) ^ p * b, mul_O_mem_m_ideal hcinvO ha, mul_O_mem_m_ideal hcpinvO hb, ?_⟩
  have h1 : (c⁻¹) ^ p * v = u := by
    dsimp [v]
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (O_units_ne_zero hc), one_pow, one_mul]
  rw [← h1, hv_eq, mul_add, mul_pow]

/-- Every element `u ∈ (𝔪 ∩ 𝒪^p) + 𝔪^{N(p m₀)}` admits an AS-equivalent shallow representative
for `u * y₀^p` of valuation at least `1 - m₀`. -/
lemma asEq_shallow_of_mem_KpTarget {y₀ : K p} {m₀ : ℕ} (hm : 1 ≤ m₀) (hy₀ : y₀ ≠ 0)
    (hord : y₀.order = -(m₀ : ℤ)) {u : K p} (hu : u ∈ KpTarget p (sumCutoff p (p * m₀))) :
    ∃ b_tilde : K p, ASEq p (u * y₀ ^ p) b_tilde ∧ wt (1 - (m₀ : ℤ)) ≤ b_tilde.orderTop := by
  have hp : 0 < p := prime_pos (p := p)
  have hp1 : 1 < p := prime_one_lt (p := p)
  rcases hu with ⟨a, b, ha, hb, rfl⟩
  have hay_eq : ASEq p (a ^ p * y₀ ^ p) (a * y₀) := by
    rw [← mul_pow]; exact asEq_pow_p (a * y₀)
  have hay_ord : wt (1 - (m₀ : ℤ)) ≤ (a * y₀).orderTop := by
    have hmul := wt_le_orderTop_mul ha (show wt (-(m₀ : ℤ)) ≤ y₀.orderTop by
      rw [orderTop_eq_wt_order hy₀, hord])
    have : ((1 : ℕ) : ℤ) + -(m₀ : ℤ) = 1 - (m₀ : ℤ) := by ring
    rwa [this] at hmul
  have hyp_ord : wt (-((p * m₀ : ℕ) : ℤ)) ≤ (y₀ ^ p).orderTop := by
    rw [orderTop_pow_of_ne_zero hy₀ p, hord]
    have : (p : ℤ) * -(m₀ : ℤ) = -((p * m₀ : ℕ) : ℤ) := by push_cast; ring
    rw [this]
  have hMdiv : (p * m₀) / p = m₀ := Nat.mul_div_cancel_left m₀ hp
  by_cases hdvd : p ∣ (p * m₀ - m₀)
  · have hcut : sumCutoff p (p * m₀) = p * m₀ - m₀ := by
      dsimp [sumCutoff]; rw [hMdiv, ite_eq_left hdvd]
    rw [hcut] at hb
    have hby_ord : wt (-(m₀ : ℤ)) ≤ (b * y₀ ^ p).orderTop := by
      have hmul := wt_le_orderTop_mul hb hyp_ord
      have hsub : ((p * m₀ - m₀ : ℕ) : ℤ) + -((p * m₀ : ℕ) : ℤ) = -(m₀ : ℤ) := by
        have : m₀ ≤ p * m₀ := Nat.le_mul_of_pos_left m₀ hp
        omega
      rwa [hsub] at hmul
    have hmdvd : p ∣ m₀ := by
      have : m₀ = p * m₀ - (p * m₀ - m₀) := by
        have : m₀ ≤ p * m₀ := Nat.le_mul_of_pos_left m₀ hp
        omega
      rw [this]
      exact Nat.dvd_sub (dvd_mul_right p m₀) hdvd
    obtain ⟨m₁, hm₁_eq⟩ := hmdvd
    have hm₁_pos : 1 ≤ m₁ := by
      have hm₁_ne : m₁ ≠ 0 := by intro h0; rw [h0, mul_zero] at hm₁_eq; omega
      exact Nat.one_le_iff_ne_zero.mpr hm₁_ne
    let c : ZMod p := (b * y₀ ^ p).coeff (-(m₀ : ℤ))
    let b₁ : K p := b * y₀ ^ p - HahnSeries.single (-(m₀ : ℤ)) c
    let s₁ : K p := HahnSeries.single (-(m₁ : ℤ)) c
    have hs₁_pow : s₁ ^ p = HahnSeries.single (-(m₀ : ℤ)) c := by
      dsimp only [s₁]
      rw [HahnSeries.single_pow, ZMod.pow_card, nsmul_eq_mul]
      exact congrArg (fun k => HahnSeries.single k c) (by rw [hm₁_eq]; push_cast; ring)
    have hb₁_ord : wt (1 - (m₀ : ℤ)) ≤ b₁.orderTop := by
      by_cases hb₁0 : b₁ = 0
      · rw [hb₁0, orderTop_zero]; exact le_top
      · rw [orderTop_eq_wt_order hb₁0, wt_le_wt]
        by_contra hlt
        by_cases heq : b₁.order = -(m₀ : ℤ)
        · have hc0 : b₁.coeff (-(m₀ : ℤ)) = 0 := by
            dsimp [b₁, c]
            change (b * y₀ ^ p).coeff (-(m₀ : ℤ)) -
              (HahnSeries.single (-(m₀ : ℤ)) ((b * y₀ ^ p).coeff (-(m₀ : ℤ)))).coeff (-(m₀ : ℤ)) = 0
            rw [coeff_single_same, sub_self]
          rw [← heq] at hc0
          exact coeff_order_ne_zero' hb₁0 hc0
        · have hstrict : b₁.order < -(m₀ : ℤ) := by omega
          have hc_by : (b * y₀ ^ p).coeff b₁.order = 0 :=
            coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (wt_lt_wt.mpr hstrict) hby_ord)
          have hc_s : (HahnSeries.single (-(m₀ : ℤ)) c).coeff b₁.order = 0 :=
            coeff_single_of_ne heq
          have hc0 : b₁.coeff b₁.order = 0 := by
            change (b * y₀ ^ p).coeff b₁.order - (HahnSeries.single (-(m₀ : ℤ)) c).coeff b₁.order = 0
            rw [hc_by, hc_s, sub_self]
          exact coeff_order_ne_zero' hb₁0 hc0
    have hs₁_ord : wt (1 - (m₀ : ℤ)) ≤ s₁.orderTop := by
      by_cases hc0 : c = 0
      · dsimp [s₁]; rw [hc0]; simp [orderTop_zero]
      · change wt (1 - (m₀ : ℤ)) ≤ (HahnSeries.single (-(m₁ : ℤ)) c).orderTop
        rw [orderTop_single_wt hc0, wt_le_wt]
        have : m₁ + 1 ≤ m₀ := by rw [hm₁_eq]; nlinarith
        omega
    refine ⟨a * y₀ + b₁ + s₁, ?_, wt_le_orderTop_add_same (wt_le_orderTop_add_same hay_ord hb₁_ord) hs₁_ord⟩
    have hsplit : (a ^ p + b) * y₀ ^ p = a ^ p * y₀ ^ p + b₁ + s₁ ^ p := by
      rw [hs₁_pow]; dsimp [b₁]; ring
    rw [hsplit]
    exact asEq_add (asEq_add hay_eq (asEq_refl b₁)) (asEq_pow_p s₁)
  · have hcut : sumCutoff p (p * m₀) = p * m₀ - m₀ + 1 := by
      dsimp [sumCutoff]; rw [hMdiv, ite_eq_right hdvd]
    rw [hcut] at hb
    have hby_ord : wt (1 - (m₀ : ℤ)) ≤ (b * y₀ ^ p).orderTop := by
      have hmul := wt_le_orderTop_mul hb hyp_ord
      have hsub : ((p * m₀ - m₀ + 1 : ℕ) : ℤ) + -((p * m₀ : ℕ) : ℤ) = 1 - (m₀ : ℤ) := by
        have : m₀ ≤ p * m₀ := Nat.le_mul_of_pos_left m₀ hp
        omega
      rwa [hsub] at hmul
    refine ⟨a * y₀ + b * y₀ ^ p, ?_, wt_le_orderTop_add_same hay_ord hby_ord⟩
    rw [add_mul]
    exact asEq_add hay_eq (asEq_refl (b * y₀ ^ p))

/-- **Theorem 4a (Universal `K^p` Kernel-Sum Collapse)**:
For ANY `y = y₀^p` and `z = z₀^p` in `K^p \ 𝒪` with strictly increasing pole depths
`1 ≤ m₀ < n₀` (i.e. `v(z) < v(y) < 0`),
`R_y + R_z = (𝔪 ∩ 𝒪^p) + 𝔪^{N(p m₀)}` — completely independent of `z` and of all digits of `y`
beyond its pole depth! -/
theorem R_add_R_eq_KpTarget {y₀ z₀ : K p} {m₀ n₀ : ℕ} (hm : 1 ≤ m₀) (hmn : m₀ < n₀)
    (hy₀ : y₀ ≠ 0) (hz₀ : z₀ ≠ 0) (hy_ord : y₀.order = -(m₀ : ℤ)) (hz_ord : z₀.order = -(n₀ : ℤ)) :
    { u : K p | ∃ u₁ ∈ R p (y₀ ^ p), ∃ u₂ ∈ R p (z₀ ^ p), u = u₁ + u₂ } =
      KpTarget p (sumCutoff p (p * m₀)) := by
  have hp : 0 < p := prime_pos (p := p)
  have hp1 : 1 < p := prime_one_lt (p := p)
  have hple : 1 ≤ p := Nat.succ_le_of_lt hp
  ext u
  constructor
  · rintro ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    have h1 : u₁ ∈ KpTarget p (sumCutoff p (p * m₀)) := R_subset_KpTarget hm hy₀ hy_ord hu₁
    have h2 : u₂ ∈ KpTarget p (sumCutoff p (p * n₀)) := R_subset_KpTarget (by omega) hz₀ hz_ord hu₂
    have h2' : u₂ ∈ KpTarget p (sumCutoff p (p * m₀)) :=
      KpTarget_anti (sumCutoff_mono (le_of_lt hmn)) h2
    exact add_mem_KpTarget h1 h2'
  · intro hu
    obtain ⟨b_tilde, hb_eq, hb_ord⟩ := asEq_shallow_of_mem_KpTarget hm hy₀ hy_ord hu
    have hz_pow_ne : z₀ ^ p ≠ 0 := pow_ne_zero p hz₀
    have hy_pow_ne : y₀ ^ p ≠ 0 := pow_ne_zero p hy₀
    let ratio : K p := z₀ * (z₀ ^ p)⁻¹
    let term2 : K p := y₀ ^ p * ratio
    let denom : K p := y₀ - term2
    have hratio_ne : ratio ≠ 0 := mul_ne_zero hz₀ (inv_ne_zero hz_pow_ne)
    have hratio_ord : ratio.order = ((p - 1 : ℕ) : ℤ) * (n₀ : ℤ) := by
      dsimp [ratio]
      rw [order_mul hz₀ (inv_ne_zero hz_pow_ne), order_inv_eq hz_pow_ne, order_pow_eq, hz_ord]
      have : (p : ℤ) = ((p - 1 : ℕ) : ℤ) + 1 := by omega
      nlinarith
    have hterm2_ne : term2 ≠ 0 := mul_ne_zero hy_pow_ne hratio_ne
    have hterm2_ord : term2.order = -(m₀ : ℤ) + ((p - 1 : ℕ) : ℤ) * ((n₀ : ℤ) - (m₀ : ℤ)) := by
      dsimp [term2]
      rw [order_mul hy_pow_ne hratio_ne, order_pow_eq, hy_ord, hratio_ord]
      have : (p : ℤ) = ((p - 1 : ℕ) : ℤ) + 1 := by omega
      nlinarith
    have hdenom_ordTop : denom.orderTop = wt (-(m₀ : ℤ)) := by
      apply orderTop_sub_eq_wt_of_lt (by rw [orderTop_eq_wt_order hy₀, hy_ord])
      rw [orderTop_eq_wt_order hterm2_ne, hterm2_ord, wt_le_wt]
      have hpm1 : (1 : ℤ) ≤ ((p - 1 : ℕ) : ℤ) := by omega
      have hnm1 : (1 : ℤ) ≤ (n₀ : ℤ) - (m₀ : ℤ) := by omega
      nlinarith
    obtain ⟨hdenom_ne, hdenom_ord⟩ := order_eq_of_orderTop_eq_wt hdenom_ordTop
    let w₁ : K p := b_tilde * denom⁻¹
    let w₀ : K p := -(ratio * w₁)
    let u₂ : K p := w₀ + w₁ ^ p
    let u₁ : K p := u - u₂
    have hw₁_m : w₁ ∈ m_ideal p 1 := by
      change wt 1 ≤ (b_tilde * denom⁻¹).orderTop
      have hmul := wt_le_orderTop_mul hb_ord (show wt (m₀ : ℤ) ≤ (denom⁻¹).orderTop by
        rw [orderTop_inv_eq hdenom_ne, hdenom_ord, neg_neg])
      have : (1 - (m₀ : ℤ)) + (m₀ : ℤ) = 1 := by ring
      rwa [this] at hmul
    have hw₀_m : w₀ ∈ m_ideal p 1 := by
      apply neg_mem_m_ideal
      have hratioO : ratio ∈ O_sub p := by
        change wt 0 ≤ ratio.orderTop
        rw [orderTop_eq_wt_order hratio_ne, hratio_ord, wt_le_wt]
        nlinarith
      exact mul_O_mem_m_ideal hratioO hw₁_m
    have hu₂_m : u₂ ∈ m_ideal p 1 :=
      add_mem_m_ideal hw₀_m (m_ideal_mono (by simpa using hple) (pow_p_mem_m_ideal hw₁_m))
    have hu_m : u ∈ m_ideal p 1 := mem_KpTarget_subset_m hu (sumCutoff_ge_one hm)
    have hu₁_m : u₁ ∈ m_ideal p 1 := sub_mem_m_ideal hu_m hu₂_m
    have hu₂_R : u₂ ∈ R p (z₀ ^ p) := by
      refine ⟨hu₂_m, ?_⟩
      rw [asZero_iff_asEq_zero]
      have h1 : u₂ * z₀ ^ p = w₀ * z₀ ^ p + (w₁ * z₀) ^ p := by dsimp [u₂]; ring
      have h2 : w₀ * z₀ ^ p + w₁ * z₀ = 0 := by
        dsimp [w₀, ratio]
        field_simp [hz_pow_ne]
        ring
      rw [h1, ← h2]
      exact asEq_add (asEq_refl _) (asEq_pow_p (w₁ * z₀))
    have hu₁_R : u₁ ∈ R p (y₀ ^ p) := by
      refine ⟨hu₁_m, ?_⟩
      have hu₂y : ASEq p (u₂ * y₀ ^ p) b_tilde := by
        have h1 : u₂ * y₀ ^ p = w₀ * y₀ ^ p + (w₁ * y₀) ^ p := by dsimp [u₂]; ring
        have h2 : w₀ * y₀ ^ p + w₁ * y₀ = b_tilde := by
          dsimp [w₀, w₁]
          have hcalc : -(ratio * (b_tilde * denom⁻¹)) * y₀ ^ p + b_tilde * denom⁻¹ * y₀ =
              b_tilde * (denom * denom⁻¹) := by dsimp [denom, term2]; ring
          rw [hcalc, mul_inv_cancel₀ hdenom_ne, mul_one]
        rw [h1, ← h2]
        exact asEq_add (asEq_refl _) (asEq_pow_p (w₁ * y₀))
      have hdiff : u₁ * y₀ ^ p = u * y₀ ^ p - u₂ * y₀ ^ p := by dsimp [u₁]; ring
      rw [hdiff]
      exact asEq_trans hb_eq (asEq_symm hu₂y)
    exact ⟨u₁, hu₁_R, u₂, hu₂_R, by dsimp [u₁]; ring⟩

/-- **Corollary 4b (Universal Power-Sum Collapse on `K^p`)**:
For ANY `y = y₀^p ∈ K^p \ 𝒪` (`m₀ ≥ 1`) and ANY positive integers `1 ≤ m < n`:
`R_{y^m} + R_{y^n} = (𝔪 ∩ 𝒪^p) + 𝔪^{N(m · p m₀)}` (independent of `n` and of `y`'s digits!). -/
theorem R_pow_add_R_pow_eq_KpTarget {y₀ : K p} {m₀ m n : ℕ} (hm₀ : 1 ≤ m₀) (hm : 1 ≤ m)
    (hmn : m < n) (hy₀ : y₀ ≠ 0) (hy_ord : y₀.order = -(m₀ : ℤ)) :
    { u : K p | ∃ u₁ ∈ R p ((y₀ ^ p) ^ m), ∃ u₂ ∈ R p ((y₀ ^ p) ^ n), u = u₁ + u₂ } =
      KpTarget p (sumCutoff p (p * (m * m₀))) := by
  have h1 : (y₀ ^ p) ^ m = (y₀ ^ m) ^ p := by rw [← pow_mul, ← pow_mul, mul_comm]
  have h2 : (y₀ ^ p) ^ n = (y₀ ^ n) ^ p := by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [h1, h2]
  have hoym : (y₀ ^ m).order = -((m * m₀ : ℕ) : ℤ) := by
    rw [order_pow_eq, hy_ord]; push_cast; ring
  have hoyn : (y₀ ^ n).order = -((n * m₀ : ℕ) : ℤ) := by
    rw [order_pow_eq, hy_ord]; push_cast; ring
  exact R_add_R_eq_KpTarget (Nat.one_le_iff_ne_zero.mpr (by positivity))
    (Nat.mul_lt_mul_of_pos_right hmn hm₀) (pow_ne_zero m hy₀) (pow_ne_zero n hy₀) hoym hoyn

/-- **Theorem 4c (Exact Stabilizer of `R_y + R_z`)**:
For `N > p`, `Stab((𝔪 ∩ 𝒪^p) + 𝔪^N) = 𝒪^p + 𝔪^{N - p}`. -/
theorem Stab_KpTarget {N : ℕ} (hN : p < N) (h : K p) :
    h ∈ Stab p (KpTarget p N) ↔ h ∈ KpStabRing p (N - p) := by
  have hp : 0 < p := prime_pos (p := p)
  have hN1 : 1 ≤ N := by omega
  constructor
  · intro hh
    have htp_mem : HahnSeries.single (p : ℤ) (1 : ZMod p) ∈ KpTarget p N := by
      refine ⟨HahnSeries.single 1 1, 0, ?_, zero_mem_m_ideal N, ?_⟩
      · change wt 1 ≤ (HahnSeries.single 1 (1 : ZMod p)).orderTop
        rw [orderTop_single_wt one_ne_zero]
      · rw [HahnSeries.single_pow, one_pow, add_zero, nsmul_eq_mul, mul_one]
    have hhtp : h * HahnSeries.single (p : ℤ) 1 ∈ KpTarget p N := hh.2 _ htp_mem
    have hhtp_m : h * HahnSeries.single (p : ℤ) 1 ∈ m_ideal p 1 :=
      mem_KpTarget_subset_m hhtp hN1
    have hcoeff_zero := (mem_KpTarget_iff_coeff hN1 hhtp_m).mp hhtp
    obtain ⟨f, hf⟩ := exists_powerSeries_of_mem_O_sub hh.1
    let a_ser : O p := PowerSeries.mk (fun k => PowerSeries.coeff (p * k) f)
    let a : K p := (a_ser : K p)
    have haO : a ∈ O_sub p := powerSeries_mem_O_sub a_ser
    refine ⟨a, h - a ^ p, haO, ?_, by ring⟩
    rw [mem_m_ideal_iff_coeff_lt_zero]
    intro j hj
    by_cases hj0 : j < 0
    · exact (mem_O_sub_iff_coeff_neg_zero _).mp (sub_mem_O_sub hh.1 (pow_p_mem_O_sub haO)) j hj0
    · lift j to ℕ using (by omega : 0 ≤ j)
      change h.coeff (j : ℤ) - (a ^ p).coeff (j : ℤ) = 0
      rw [coeff_pow_p]
      by_cases hpdvd : p ∣ j
      · have hpdvd' : (p : ℤ) ∣ (j : ℤ) := Int.ofNat_dvd.mpr hpdvd
        have hdiv_eq : (j : ℤ) / (p : ℤ) = ((j / p : ℕ) : ℤ) := by
          obtain ⟨q, rfl⟩ := hpdvd
          rw [Nat.mul_div_cancel_left q hp]
          push_cast
          exact Int.mul_ediv_cancel_left (q : ℤ) (by omega)
        simp only [hpdvd', ite_true, hdiv_eq]
        change h.coeff (j : ℤ) - ((a_ser : K p)).coeff ((j / p : ℕ) : ℤ) = 0
        rw [LaurentSeries.coeff_coe_powerSeries]
        simp only [a_ser, PowerSeries.coeff_mk, Nat.mul_div_cancel' hpdvd]
        rw [← hf, LaurentSeries.coeff_coe_powerSeries, sub_self]
      · have hpdvd' : ¬ ((p : ℤ) ∣ (j : ℤ)) := fun hd => hpdvd (Int.ofNat_dvd.mp hd)
        simp only [hpdvd', ite_false, sub_zero]
        have hjp_ndvd : ¬ (p ∣ (j + p)) := fun hd =>
          hpdvd ((Nat.dvd_add_left (dvd_refl p)).mp hd)
        have hc := hcoeff_zero (j + p) (by omega) (by omega) hjp_ndvd
        rw [mul_comm, HahnSeries.coeff_single_mul, one_mul] at hc
        have : ((j + p : ℕ) : ℤ) - (p : ℤ) = (j : ℤ) := by omega
        rwa [this] at hc
  · rintro ⟨a, b, haO, hb, rfl⟩
    have hhO : a ^ p + b ∈ O_sub p := add_mem_O_sub (pow_p_mem_O_sub haO) (m_ideal_subset_O_sub _ hb)
    refine ⟨hhO, ?_⟩
    rintro u ⟨c, d, hc, hd, rfl⟩
    refine ⟨a * c, b * c ^ p + (a ^ p + b) * d, mul_O_mem_m_ideal haO hc, ?_, ?_⟩
    · have h1 : b * c ^ p ∈ m_ideal p N := by
        have hmul := mul_mem_m_ideal hb (pow_p_mem_m_ideal hc)
        have heq : (N - p) + p * 1 = N := by omega
        rwa [heq] at hmul
      have h2 : (a ^ p + b) * d ∈ m_ideal p N := mul_O_mem_m_ideal hhO hd
      exact add_mem_m_ideal h1 h2
    · rw [mul_pow]; ring

end UniversalKpCollapse

/-! ## Section 7: Two-Scale Reciprocal-Linear Frobenius–Moore Decoupling (Theorem 5) -/

section TwoScaleDecoupling

variable {p : ℕ} [Fact p.Prime]

/-- Linear 2×2 Cramer identities keeping `det` opaque (avoids expression blowup). -/
private lemma cramer2_solve1 {a b c d r₀ r₁ det : K p} (hdet : det = a * d - b * c) (hne : det ≠ 0) :
    a * ((d * r₀ - b * r₁) * det⁻¹) + b * ((a * r₁ - c * r₀) * det⁻¹) = r₀ := by
  have h : a * ((d * r₀ - b * r₁) * det⁻¹) + b * ((a * r₁ - c * r₀) * det⁻¹) =
      r₀ * ((a * d - b * c) * det⁻¹) := by ring
  rw [h, ← hdet, mul_inv_cancel₀ hne, mul_one]

private lemma cramer2_solve2 {a b c d r₀ r₁ det : K p} (hdet : det = a * d - b * c) (hne : det ≠ 0) :
    c * ((d * r₀ - b * r₁) * det⁻¹) + d * ((a * r₁ - c * r₀) * det⁻¹) = r₁ := by
  have h : c * ((d * r₀ - b * r₁) * det⁻¹) + d * ((a * r₁ - c * r₀) * det⁻¹) =
      r₁ * ((a * d - b * c) * det⁻¹) := by ring
  rw [h, ← hdet, mul_inv_cancel₀ hne, mul_one]

/-- **Lemma 7.1 (Arbitrary-Depth 2-Slope Moore Interpolation)**:
For ANY `y₁ ≠ 0` of pole depth `D₁ ≥ 1`, ANY two targets `b₁, b₂ ∈ K`, and ANY depth
threshold `U₀ : ℕ`, there exists `u ∈ K` of pole depth `≥ U₀` solving
`[u] = [b₁]` and `[y₁^{p^2} * u] = [b₂]`. -/
theorem moore2_arbitrary_depth {y₁ : K p} {D₁ : ℕ} (hD₁ : 1 ≤ D₁) (hy₁ : y₁ ≠ 0)
    (hord : y₁.order = -(D₁ : ℤ)) (b₁ b₂ : K p) (U₀ : ℕ) :
    ∃ u : K p, u ≠ 0 ∧ u.order ≤ -(U₀ : ℤ) ∧ ASEq p u b₁ ∧ ASEq p (y₁ ^ (p ^ 2) * u) b₂ := by
  have hp : 0 < p := prime_pos (p := p)
  have hp1 : 1 < p := prime_one_lt (p := p)
  have hp2 : 2 ≤ p := hp1
  obtain ⟨B₁, hB₁⟩ := exists_order_bound b₁
  obtain ⟨B₂, hB₂⟩ := exists_order_bound b₂
  let B : ℕ := max B₁ B₂
  have hb₁ : wt (-(B : ℤ)) ≤ b₁.orderTop := le_trans (wt_le_wt.mpr (by dsimp [B]; omega)) hB₁
  have hb₂ : wt (-(B : ℤ)) ≤ b₂.orderTop := le_trans (wt_le_wt.mpr (by dsimp [B]; omega)) hB₂
  let K₀ : ℕ := U₀ + B + p ^ 2 * D₁ + 2
  have hB_le_K₀ : B ≤ K₀ := by dsimp [K₀]; omega
  have hU_le_K₀ : U₀ ≤ K₀ := by dsimp [K₀]; omega
  have hK1 : 1 ≤ K₀ := by dsimp [K₀]; omega
  let y_half : K p := y₁ ^ p
  let y : K p := y₁ ^ (p ^ 2)
  have hy_ne : y ≠ 0 := pow_ne_zero _ hy₁
  have hyh_ne : y_half ≠ 0 := pow_ne_zero _ hy₁
  have hy_ord : y.order = -((p ^ 2 * D₁ : ℕ) : ℤ) := by
    dsimp only [y]; rw [order_pow_eq, hord]; push_cast; ring
  have hyh_ord : y_half.order = -((p * D₁ : ℕ) : ℤ) := by
    dsimp only [y_half]; rw [order_pow_eq, hord]; push_cast; ring
  let det : K p := y_half - y
  have hdet_eq : det = 1 * y_half - 1 * y := by dsimp [det]; ring
  have hp_lt_p2 : p + 1 ≤ p ^ 2 := by
    have : p * p = p ^ 2 := (sq p).symm
    nlinarith
  have hdet_ordTop : det.orderTop = wt (-((p ^ 2 * D₁ : ℕ) : ℤ)) := by
    dsimp only [det]
    rw [sub_eq_add_neg, add_comm]
    apply orderTop_add_eq_wt_of_lt
    · rw [orderTop_neg, orderTop_eq_wt_order hy_ne, hy_ord]
    · rw [orderTop_eq_wt_order hyh_ne, hyh_ord, wt_le_wt]
      have : p * D₁ + 1 ≤ p ^ 2 * D₁ := by nlinarith
      omega
  obtain ⟨hdet_ne, hdet_ord⟩ := order_eq_of_orderTop_eq_wt hdet_ordTop
  let c₂ : K p := HahnSeries.single (-(K₀ : ℤ)) 1
  let r₀ : K p := b₁ - c₂
  let r₁ : K p := b₂ - y₁ * c₂
  let c₀ : K p := (y_half * r₀ - r₁) * det⁻¹
  let c₁ : K p := (r₁ - y * r₀) * det⁻¹
  let u : K p := c₀ + c₁ ^ p + c₂ ^ (p ^ 2)
  have hsum1 : c₀ + c₁ = r₀ := by
    have h := cramer2_solve1 (a := 1) (b := 1) (c := y) (d := y_half) (r₀ := r₀) (r₁ := r₁)
      hdet_eq hdet_ne
    simpa [c₀, c₁] using h
  have hsum2 : y * c₀ + y_half * c₁ = r₁ := by
    have h := cramer2_solve2 (a := 1) (b := 1) (c := y) (d := y_half) (r₀ := r₀) (r₁ := r₁)
      hdet_eq hdet_ne
    simpa [c₀, c₁] using h
  have has1 : ASEq p u b₁ := by
    have heq : c₀ + c₁ + c₂ = b₁ := by rw [hsum1]; dsimp [r₀]; ring
    rw [← heq]
    exact asEq_add (asEq_add (asEq_refl c₀) (asEq_pow_p c₁)) (asEq_pow_p_pow c₂ 2)
  have has2 : ASEq p (y * u) b₂ := by
    have hyp1 : y_half ^ p = y := by dsimp [y_half, y]; rw [← pow_mul, show p * p = p ^ 2 by ring]
    have hsplit : y * u = y * c₀ + (y_half * c₁) ^ p + (y₁ * c₂) ^ (p ^ 2) := by
      calc y * u = y * c₀ + y * c₁ ^ p + y * c₂ ^ (p ^ 2) := by dsimp [u]; ring
        _ = y * c₀ + (y_half * c₁) ^ p + (y₁ * c₂) ^ (p ^ 2) := by
          rw [mul_pow y_half c₁ p, mul_pow y₁ c₂ (p ^ 2), hyp1]
    have heq : y * c₀ + y_half * c₁ + y₁ * c₂ = b₂ := by rw [hsum2]; dsimp [r₁]; ring
    rw [hsplit, ← heq]
    exact asEq_add (asEq_add (asEq_refl _) (asEq_pow_p _)) (asEq_pow_p_pow _ 2)
  have hc₂_ordTop : c₂.orderTop = wt (-(K₀ : ℤ)) := orderTop_single one_ne_zero
  have hr₀_ord : wt (-(K₀ : ℤ)) ≤ r₀.orderTop :=
    wt_le_orderTop_sub_same (le_trans (wt_le_wt.mpr (by omega)) hb₁) (by rw [hc₂_ordTop])
  have hr₁_ord : wt (-((D₁ + K₀ : ℕ) : ℤ)) ≤ r₁.orderTop := by
    apply wt_le_orderTop_sub_same
    · exact le_trans (wt_le_wt.mpr (by omega)) hb₂
    · have hmul := wt_le_orderTop_mul (show wt (-(D₁ : ℤ)) ≤ y₁.orderTop by
        rw [orderTop_eq_wt_order hy₁, hord]) (by rw [hc₂_ordTop])
      have : -(D₁ : ℤ) + -(K₀ : ℤ) = -((D₁ + K₀ : ℕ) : ℤ) := by push_cast; ring
      rwa [this] at hmul
  have hdetinv_ord : (det⁻¹).orderTop = wt ((p ^ 2 * D₁ : ℕ) : ℤ) := by
    rw [orderTop_inv_eq hdet_ne, hdet_ord, neg_neg]
  have hc₀_ord : wt (-(K₀ : ℤ)) ≤ c₀.orderTop := by
    dsimp [c₀]
    have h1 := wt_le_orderTop_mul (show wt (-((p * D₁ : ℕ) : ℤ)) ≤ y_half.orderTop by
      rw [orderTop_eq_wt_order hyh_ne, hyh_ord]) hr₀_ord
    have hnum : wt (-((p * D₁ + K₀ : ℕ) : ℤ)) ≤ (y_half * r₀ - r₁).orderTop := by
      apply wt_le_orderTop_sub_same
      · have : -((p * D₁ : ℕ) : ℤ) + -(K₀ : ℤ) = -((p * D₁ + K₀ : ℕ) : ℤ) := by push_cast; ring
        rwa [this] at h1
      · exact le_trans (wt_le_wt.mpr (by
          have : D₁ ≤ p * D₁ := Nat.le_mul_of_pos_left D₁ hp
          omega)) hr₁_ord
    have hprod := wt_le_orderTop_mul hnum (by rw [hdetinv_ord])
    have hpD_le : p * D₁ ≤ p ^ 2 * D₁ := Nat.mul_le_mul_right D₁ (by omega)
    exact le_trans (wt_le_wt.mpr (by omega)) hprod
  have hc₁_ord : wt (-(K₀ : ℤ)) ≤ c₁.orderTop := by
    dsimp [c₁]
    have h1 := wt_le_orderTop_mul (show wt (-((p ^ 2 * D₁ : ℕ) : ℤ)) ≤ y.orderTop by
      rw [orderTop_eq_wt_order hy_ne, hy_ord]) hr₀_ord
    have hnum : wt (-((p ^ 2 * D₁ + K₀ : ℕ) : ℤ)) ≤ (r₁ - y * r₀).orderTop := by
      apply wt_le_orderTop_sub_same
      · have hp2D : D₁ ≤ p ^ 2 * D₁ := Nat.le_mul_of_pos_left D₁ (by positivity)
        exact le_trans (wt_le_wt.mpr (by omega)) hr₁_ord
      · have : -((p ^ 2 * D₁ : ℕ) : ℤ) + -(K₀ : ℤ) = -((p ^ 2 * D₁ + K₀ : ℕ) : ℤ) := by
          push_cast; ring
        rwa [this] at h1
    have hprod := wt_le_orderTop_mul hnum (by rw [hdetinv_ord])
    have : -((p ^ 2 * D₁ + K₀ : ℕ) : ℤ) + ((p ^ 2 * D₁ : ℕ) : ℤ) = -(K₀ : ℤ) := by
      push_cast; ring
    rwa [this] at hprod
  have hc₁p_ord : wt (-((p * K₀ : ℕ) : ℤ)) ≤ (c₁ ^ p).orderTop := by
    have := wt_le_orderTop_pow p hc₁_ord
    have heq : (p : ℤ) * -(K₀ : ℤ) = -((p * K₀ : ℕ) : ℤ) := by push_cast; ring
    rwa [heq] at this
  have hc₂p2_ordTop : (c₂ ^ (p ^ 2)).orderTop = wt (-((p ^ 2 * K₀ : ℕ) : ℤ)) := by
    dsimp only [c₂]
    rw [HahnSeries.single_pow, one_pow, orderTop_single_wt one_ne_zero, nsmul_eq_mul]
    exact congrArg wt (by push_cast; ring)
  have hrest_ord : wt (-((p ^ 2 * K₀ : ℕ) : ℤ) + 1) ≤ (c₀ + c₁ ^ p).orderTop := by
    apply wt_le_orderTop_add_same
    · have h1 : K₀ + 1 ≤ p ^ 2 * K₀ := by nlinarith
      exact le_trans (wt_le_wt.mpr (by omega)) hc₀_ord
    · have h2 : p * K₀ + 1 ≤ p ^ 2 * K₀ := by nlinarith
      exact le_trans (wt_le_wt.mpr (by omega)) hc₁p_ord
  have hu_ordTop : u.orderTop = wt (-((p ^ 2 * K₀ : ℕ) : ℤ)) := by
    dsimp [u]
    rw [add_comm]
    exact orderTop_add_eq_wt_of_lt hc₂p2_ordTop hrest_ord
  obtain ⟨hu_ne, hu_ord⟩ := order_eq_of_orderTop_eq_wt hu_ordTop
  refine ⟨u, hu_ne, ?_, has1, has2⟩
  rw [hu_ord]
  have : U₀ ≤ p ^ 2 * K₀ := le_trans hU_le_K₀ (Nat.le_mul_of_pos_left K₀ (by positivity))
  omega

/-- **Theorem 5a (Arbitrary-Depth `K^{p^4}` Outer Commitment)**:
For ANY `y = y₀^{p^6} ∈ K^{p^6} \ 𝒪` (`y₀ ≠ 0`, depth `d ≥ 1`), ANY outer targets `b₁, b₂ ∈ K`,
and ANY threshold `U₀ : ℕ`, there exists `u_base ≠ 0` of pole depth `d_u ≥ U₀` such that
`u = u_base^{p^4}` solves `[u] = [b₁]` and `[y * u] = [b₂]`. -/
theorem outer_commitment_Kp4 {y₀ : K p} {d : ℕ} (hd : 1 ≤ d) (hy₀ : y₀ ≠ 0)
    (hord : y₀.order = -(d : ℤ)) (b₁ b₂ : K p) (U₀ : ℕ) :
    ∃ u_base : K p, ∃ d_u : ℕ, U₀ ≤ d_u ∧ u_base ≠ 0 ∧ u_base.order = -(d_u : ℤ) ∧
      ASEq p (u_base ^ (p ^ 4)) b₁ ∧ ASEq p (y₀ ^ (p ^ 6) * u_base ^ (p ^ 4)) b₂ := by
  obtain ⟨u_base, hub_ne, hub_ord, has1, has2⟩ :=
    moore2_arbitrary_depth hd hy₀ hord b₁ b₂ (max U₀ 1)
  have hneg : u_base.order ≤ -((max U₀ 1 : ℕ) : ℤ) := hub_ord
  let d_u : ℕ := (-u_base.order).toNat
  have hd_u_ge : U₀ ≤ d_u := by dsimp [d_u]; omega
  have hd_u_ord : u_base.order = -(d_u : ℤ) := by dsimp [d_u]; omega
  refine ⟨u_base, d_u, hd_u_ge, hub_ne, hd_u_ord, ?_, ?_⟩
  · exact asEq_trans (asEq_pow_p_pow u_base 4) has1
  · have hprod : y₀ ^ (p ^ 6) * u_base ^ (p ^ 4) = (y₀ ^ (p ^ 2) * u_base) ^ (p ^ 4) := by
      rw [mul_pow, ← pow_mul, show p ^ 2 * p ^ 4 = p ^ 6 by ring]
    rw [hprod]
    exact asEq_trans (asEq_pow_p_pow _ 4) has2

/-- **Step 1 of Two-Scale Decoupling (Positive-Valuation Reciprocal Solver at Level `N₂ = 2`)**:
Constructs `ζ ≠ 0` of exact positive valuation `p^2 * L` (where `L = (3 * d_u) / 2`) solving
`[u₂^2 * ζ] = [β₃]` and `[y₂ * u₂^2 * ζ] = [β₄]`. -/
private lemma twoscale_step1
    {y_base u_base : K p} {d_y d_u B : ℕ}
    (hdy : 1 ≤ d_y) (hyb : y_base ≠ 0) (hyb_ord : y_base.order = -(d_y : ℤ))
    (hub : u_base ≠ 0) (hub_ord : u_base.order = -(d_u : ℤ))
    (hdu_large : 8 + 16 * p * (d_y + B) ≤ d_u)
    {β₃ β₄ : K p}
    (hβ₃ : wt (-(B : ℤ)) ≤ β₃.orderTop) (hβ₄ : wt (-(B : ℤ)) ≤ β₄.orderTop) :
    ∃ ζ : K p, ζ ≠ 0 ∧ ζ.order = ((p ^ 2 * ((3 * d_u) / 2) : ℕ) : ℤ) ∧
      ASEq p ((u_base ^ (p ^ 2)) ^ 2 * ζ) β₃ ∧
      ASEq p (y_base ^ (p ^ 2) * (u_base ^ (p ^ 2)) ^ 2 * ζ) β₄ := by
  have hp : 0 < p := prime_pos (p := p)
  have hp1 : 1 < p := prime_one_lt (p := p)
  have hp2 : 2 ≤ p := hp1
  have hp_sq : p * p = p ^ 2 := (sq p).symm
  have hp_lt_p2 : p + 1 ≤ p ^ 2 := by nlinarith
  have hB_le : B ≤ d_u / 4 := by
    have : 4 * B ≤ d_u := by nlinarith
    omega
  let u₂ : K p := u_base ^ (p ^ 2)
  let u₂h : K p := u_base ^ p
  let y₂ : K p := y_base ^ (p ^ 2)
  let y₂h : K p := y_base ^ p
  let A₁ : K p := u₂ ^ 2
  let A₁h : K p := u₂h ^ 2
  let A₁q : K p := u_base ^ 2
  let A₂ : K p := y₂ * A₁
  let A₂h : K p := y₂h * A₁h
  let A₂q : K p := y_base * A₁q
  have hA₁_ne : A₁ ≠ 0 := pow_ne_zero 2 (pow_ne_zero _ hub)
  have hA₁h_ne : A₁h ≠ 0 := pow_ne_zero 2 (pow_ne_zero _ hub)
  have hA₁q_ne : A₁q ≠ 0 := pow_ne_zero 2 hub
  have hA₂_ne : A₂ ≠ 0 := mul_ne_zero (pow_ne_zero _ hyb) hA₁_ne
  have hA₂h_ne : A₂h ≠ 0 := mul_ne_zero (pow_ne_zero _ hyb) hA₁h_ne
  have hA₂q_ne : A₂q ≠ 0 := mul_ne_zero hyb hA₁q_ne
  have hA₁_ord : A₁.order = -((2 * p ^ 2 * d_u : ℕ) : ℤ) := by
    dsimp [A₁, u₂]; rw [order_pow_eq, order_pow_eq, hub_ord]; push_cast; ring
  have hA₁h_ord : A₁h.order = -((2 * p * d_u : ℕ) : ℤ) := by
    dsimp [A₁h, u₂h]; rw [order_pow_eq, order_pow_eq, hub_ord]; push_cast; ring
  have hA₁q_ord : A₁q.order = -((2 * d_u : ℕ) : ℤ) := by
    dsimp [A₁q]; rw [order_pow_eq, hub_ord]; push_cast; ring
  have hA₂_ord : A₂.order = -((p ^ 2 * d_y + 2 * p ^ 2 * d_u : ℕ) : ℤ) := by
    dsimp [A₂, y₂]; rw [order_mul (pow_ne_zero _ hyb) hA₁_ne, order_pow_eq, hyb_ord, hA₁_ord]
    push_cast; ring
  have hA₂h_ord : A₂h.order = -((p * d_y + 2 * p * d_u : ℕ) : ℤ) := by
    dsimp [A₂h, y₂h]; rw [order_mul (pow_ne_zero _ hyb) hA₁h_ne, order_pow_eq, hyb_ord, hA₁h_ord]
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
      have : p * d_y + 1 ≤ p ^ 2 * d_y := by nlinarith
      push_cast; linarith
  obtain ⟨hdet₂_ne, hdet₂_ord⟩ := order_eq_of_orderTop_eq_wt hdet₂_ordTop
  have hdet₂inv_ord : (det₂⁻¹).orderTop = wt ((p ^ 2 * d_y + (2 * p ^ 2 + 2 * p) * d_u : ℕ) : ℤ) := by
    rw [orderTop_inv_eq hdet₂_ne, hdet₂_ord, neg_neg]
  let L : ℕ := (3 * d_u) / 2
  have hL_hi : 2 * L ≤ 3 * d_u := Nat.mul_div_le (3 * d_u) 2
  have hL_lo : 3 * d_u - 1 ≤ 2 * L := by dsimp [L]; omega
  let ζ₂ : K p := HahnSeries.single (L : ℤ) 1
  have hζ₂_ordTop : ζ₂.orderTop = wt (L : ℤ) := orderTop_single one_ne_zero
  let r₀ : K p := β₃ - A₁q * ζ₂
  let r₁ : K p := β₄ - A₂q * ζ₂
  let ζ₀ : K p := (A₂h * r₀ - A₁h * r₁) * det₂⁻¹
  let ζ₁ : K p := (A₁ * r₁ - A₂ * r₀) * det₂⁻¹
  let ζ : K p := ζ₀ + ζ₁ ^ p + ζ₂ ^ (p ^ 2)
  have hstep1_eq1 : A₁ * ζ₀ + A₁h * ζ₁ = r₀ :=
    cramer2_solve1 hdet₂_eq hdet₂_ne
  have hstep1_eq2 : A₂ * ζ₀ + A₂h * ζ₁ = r₁ :=
    cramer2_solve2 hdet₂_eq hdet₂_ne
  have hA₁h_pow : A₁h ^ p = A₁ := by
    dsimp [A₁h, A₁, u₂h, u₂]; rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
  have hA₁q_pow : A₁q ^ (p ^ 2) = A₁ := by
    dsimp [A₁q, A₁, u₂]; rw [← pow_mul, ← pow_mul]; congr 1; ring
  have hA₂h_pow : A₂h ^ p = A₂ := by
    dsimp [A₂h, A₂, y₂h, y₂]; rw [mul_pow, ← pow_mul, hp_sq, hA₁h_pow]
  have hA₂q_pow : A₂q ^ (p ^ 2) = A₂ := by
    dsimp [A₂q, A₂, y₂]; rw [mul_pow, hA₁q_pow]
  have hA₁ζ_as : ASEq p (A₁ * ζ) β₃ := by
    have hsplit : A₁ * ζ = A₁ * ζ₀ + (A₁h * ζ₁) ^ p + (A₁q * ζ₂) ^ (p ^ 2) := by
      calc A₁ * ζ = A₁ * ζ₀ + A₁ * ζ₁ ^ p + A₁ * ζ₂ ^ (p ^ 2) := by dsimp [ζ]; ring
        _ = A₁ * ζ₀ + (A₁h * ζ₁) ^ p + (A₁q * ζ₂) ^ (p ^ 2) := by
          rw [mul_pow A₁h ζ₁ p, mul_pow A₁q ζ₂ (p ^ 2), hA₁h_pow, hA₁q_pow]
    have heq : A₁ * ζ₀ + A₁h * ζ₁ + A₁q * ζ₂ = β₃ := by rw [hstep1_eq1]; dsimp [r₀]; ring
    rw [hsplit, ← heq]
    exact asEq_add (asEq_add (asEq_refl _) (asEq_pow_p _)) (asEq_pow_p_pow _ 2)
  have hA₂ζ_as : ASEq p (A₂ * ζ) β₄ := by
    have hsplit : A₂ * ζ = A₂ * ζ₀ + (A₂h * ζ₁) ^ p + (A₂q * ζ₂) ^ (p ^ 2) := by
      calc A₂ * ζ = A₂ * ζ₀ + A₂ * ζ₁ ^ p + A₂ * ζ₂ ^ (p ^ 2) := by dsimp [ζ]; ring
        _ = A₂ * ζ₀ + (A₂h * ζ₁) ^ p + (A₂q * ζ₂) ^ (p ^ 2) := by
          rw [mul_pow A₂h ζ₁ p, mul_pow A₂q ζ₂ (p ^ 2), hA₂h_pow, hA₂q_pow]
    have heq : A₂ * ζ₀ + A₂h * ζ₁ + A₂q * ζ₂ = β₄ := by rw [hstep1_eq2]; dsimp [r₁]; ring
    rw [hsplit, ← heq]
    exact asEq_add (asEq_add (asEq_refl _) (asEq_pow_p _)) (asEq_pow_p_pow _ 2)
  have hr₀_ord : wt ((L : ℤ) - 2 * (d_u : ℤ)) ≤ r₀.orderTop := by
    apply wt_le_orderTop_sub_same
    · exact le_trans (wt_le_wt.mpr (by omega)) hβ₃
    · have hmul := wt_le_orderTop_mul (show wt (-((2 * d_u : ℕ) : ℤ)) ≤ A₁q.orderTop by
        rw [orderTop_eq_wt_order hA₁q_ne, hA₁q_ord]) (by rw [hζ₂_ordTop])
      have : -((2 * d_u : ℕ) : ℤ) + (L : ℤ) = (L : ℤ) - 2 * (d_u : ℤ) := by push_cast; ring
      rwa [this] at hmul
  have hr₁_ord : wt ((L : ℤ) - (d_y : ℤ) - 2 * (d_u : ℤ)) ≤ r₁.orderTop := by
    apply wt_le_orderTop_sub_same
    · exact le_trans (wt_le_wt.mpr (by omega)) hβ₄
    · have hmul := wt_le_orderTop_mul (show wt (-((d_y + 2 * d_u : ℕ) : ℤ)) ≤ A₂q.orderTop by
        rw [orderTop_eq_wt_order hA₂q_ne, hA₂q_ord]) (by rw [hζ₂_ordTop])
      have : -((d_y + 2 * d_u : ℕ) : ℤ) + (L : ℤ) = (L : ℤ) - (d_y : ℤ) - 2 * (d_u : ℤ) := by
        push_cast; ring
      rwa [this] at hmul
  have hζ₀_ord : wt (((p ^ 2 * L : ℕ) : ℤ) + 1) ≤ ζ₀.orderTop := by
    dsimp [ζ₀]
    have h1 := wt_le_orderTop_mul (show wt (-((p * d_y + 2 * p * d_u : ℕ) : ℤ)) ≤ A₂h.orderTop by
      rw [orderTop_eq_wt_order hA₂h_ne, hA₂h_ord]) hr₀_ord
    have h2 := wt_le_orderTop_mul (show wt (-((2 * p * d_u : ℕ) : ℤ)) ≤ A₁h.orderTop by
      rw [orderTop_eq_wt_order hA₁h_ne, hA₁h_ord]) hr₁_ord
    have hnum : wt (-((p * d_y + 2 * p * d_u : ℕ) : ℤ) + ((L : ℤ) - 2 * (d_u : ℤ))) ≤
        (A₂h * r₀ - A₁h * r₁).orderTop := by
      apply wt_le_orderTop_sub_same h1
      have : d_y ≤ p * d_y := Nat.le_mul_of_pos_left d_y hp
      exact le_trans (wt_le_wt.mpr (by push_cast; linarith)) h2
    have hprod := wt_le_orderTop_mul hnum (by rw [hdet₂inv_ord])
    refine le_trans (wt_le_wt.mpr ?_) hprod
    have hpy : ((p * d_y : ℕ) : ℤ) ≤ ((p ^ 2 * d_y : ℕ) : ℤ) :=
      Int.ofNat_le.mpr (Nat.mul_le_mul_right d_y (by omega))
    have hp2_ge : (4 : ℤ) ≤ (p ^ 2 : ℤ) := by
      have : 4 ≤ p ^ 2 := by nlinarith only [hp2, hp_sq]
      exact_mod_cast this
    have h1' : 2 * ((p ^ 2 : ℤ) * (L : ℤ)) ≤ 3 * (p ^ 2 : ℤ) * (d_u : ℤ) := by
      have hL_hi' : (2 : ℤ) * (L : ℤ) ≤ 3 * (d_u : ℤ) := by exact_mod_cast hL_hi
      have hp2_nn : (0 : ℤ) ≤ (p ^ 2 : ℤ) := by positivity
      nlinarith only [hL_hi', hp2_nn]
    have h2' : 3 * (d_u : ℤ) - 1 ≤ 2 * (L : ℤ) := by omega
    have hdu8 : (8 : ℤ) ≤ (d_u : ℤ) := by omega
    push_cast at hpy ⊢
    nlinarith only [hpy, hp2_ge, h1', h2', hdu8]
  have hζ₁_ord : wt ((2 * (p : ℤ) * (d_u : ℤ)) + (L : ℤ) - 2 * (d_u : ℤ)) ≤ ζ₁.orderTop := by
    dsimp [ζ₁]
    have h1 := wt_le_orderTop_mul (show wt (-((2 * p ^ 2 * d_u : ℕ) : ℤ)) ≤ A₁.orderTop by
      rw [orderTop_eq_wt_order hA₁_ne, hA₁_ord]) hr₁_ord
    have h2 := wt_le_orderTop_mul (show wt (-((p ^ 2 * d_y + 2 * p ^ 2 * d_u : ℕ) : ℤ)) ≤ A₂.orderTop by
      rw [orderTop_eq_wt_order hA₂_ne, hA₂_ord]) hr₀_ord
    have hnum : wt (-((p ^ 2 * d_y + 2 * p ^ 2 * d_u : ℕ) : ℤ) + ((L : ℤ) - 2 * (d_u : ℤ))) ≤
        (A₁ * r₁ - A₂ * r₀).orderTop := by
      apply wt_le_orderTop_sub_same
      · have hd1 : ((d_y : ℕ) : ℤ) ≤ ((p ^ 2 * d_y : ℕ) : ℤ) :=
          Int.ofNat_le.mpr (Nat.le_mul_of_pos_left d_y (by positivity))
        exact le_trans (wt_le_wt.mpr (by push_cast at hd1 ⊢; linarith only [hd1])) h1
      · exact h2
    have hprod := wt_le_orderTop_mul hnum (by rw [hdet₂inv_ord])
    exact le_trans (wt_le_wt.mpr (by push_cast; ring_nf; linarith)) hprod
  have hζ₁p_ord : wt (((p ^ 2 * L : ℕ) : ℤ) + 1) ≤ (ζ₁ ^ p).orderTop := by
    have hpow := wt_le_orderTop_pow p hζ₁_ord
    refine le_trans (wt_le_wt.mpr ?_) hpow
    have hpz_sq : (p : ℤ) * (p : ℤ) = (p ^ 2 : ℤ) := by exact_mod_cast hp_sq
    have hL_hi' : (2 : ℤ) * (L : ℤ) ≤ 3 * (d_u : ℤ) := by exact_mod_cast hL_hi
    have hp2_nn : (0 : ℤ) ≤ (p ^ 2 : ℤ) := by positivity
    have h1' : 2 * ((p ^ 2 : ℤ) * (L : ℤ)) ≤ 3 * (p ^ 2 : ℤ) * (d_u : ℤ) := by
      nlinarith only [hL_hi', hp2_nn]
    have h2' : 3 * (d_u : ℤ) - 1 ≤ 2 * (L : ℤ) := by omega
    have h4' : (2 : ℤ) ≤ (p : ℤ) := by omega
    have h5' : (8 : ℤ) ≤ (d_u : ℤ) := by omega
    have h2p : (p : ℤ) * (3 * (d_u : ℤ) - 1) ≤ (p : ℤ) * (2 * (L : ℤ)) :=
      mul_le_mul_of_nonneg_left h2' (by omega)
    have hdu_p2 : (p : ℤ) * (d_u : ℤ) ≤ ((p ^ 2 : ℤ) - (p : ℤ)) * (d_u : ℤ) := by
      have hp_le : (p : ℤ) ≤ (p ^ 2 : ℤ) - (p : ℤ) := by nlinarith only [hpz_sq, h4']
      exact mul_le_mul_of_nonneg_right hp_le (by omega)
    have hdu_8p : 8 * (p : ℤ) ≤ (p : ℤ) * (d_u : ℤ) := by
      have := mul_le_mul_of_nonneg_left h5' (show (0 : ℤ) ≤ (p : ℤ) by omega)
      linarith only [this]
    have hring1 : (p : ℤ) * (2 * (p : ℤ) * (d_u : ℤ) + (L : ℤ) - 2 * (d_u : ℤ)) =
        2 * ((p ^ 2 : ℤ) * (d_u : ℤ)) + (p : ℤ) * (L : ℤ) - 2 * ((p : ℤ) * (d_u : ℤ)) := by
      rw [← hpz_sq]; ring
    have hring2 : ((p ^ 2 : ℤ) - (p : ℤ)) * (d_u : ℤ) =
        (p ^ 2 : ℤ) * (d_u : ℤ) - (p : ℤ) * (d_u : ℤ) := by ring
    have hring3 : (p : ℤ) * (3 * (d_u : ℤ) - 1) = 3 * ((p : ℤ) * (d_u : ℤ)) - (p : ℤ) := by ring
    have hring4 : (p : ℤ) * (2 * (L : ℤ)) = 2 * ((p : ℤ) * (L : ℤ)) := by ring
    push_cast
    linarith only [h1', h2p, hdu_p2, hdu_8p, h4', hring1, hring2, hring3, hring4]
  have hζ₂p2_ordTop : (ζ₂ ^ (p ^ 2)).orderTop = wt ((p ^ 2 * L : ℕ) : ℤ) := by
    dsimp only [ζ₂]
    rw [HahnSeries.single_pow, one_pow, orderTop_single_wt one_ne_zero, nsmul_eq_mul]
    exact congrArg wt (by push_cast; ring)
  have hζ_ordTop : ζ.orderTop = wt ((p ^ 2 * L : ℕ) : ℤ) := by
    dsimp [ζ]
    rw [add_comm]
    exact orderTop_add_eq_wt_of_lt hζ₂p2_ordTop (wt_le_orderTop_add_same hζ₀_ord hζ₁p_ord)
  obtain ⟨hζ_ne, hζ_ord⟩ := order_eq_of_orderTop_eq_wt hζ_ordTop
  exact ⟨ζ, hζ_ne, hζ_ord, hA₁ζ_as, hA₂ζ_as⟩

/-- **Step 2 of Two-Scale Decoupling (Linear Correction Solver)**:
Given `y_base ≠ 0` of depth `d_y ≥ 1` and `ζ ≠ 0` of positive order `p^2 * L`, constructs
`η ∈ K` with `η.orderTop ≥ -p * (B + p^2 * d_y + p^2 * L)` solving
`[η] = [β₁ - ζ⁻¹]` and `[y_base^{p^4} * η] = [β₂ - y_base^{p^2} * ζ⁻¹]`. -/
private lemma twoscale_step2
    {y_base ζ : K p} {d_y L B : ℕ}
    (hdy : 1 ≤ d_y) (hyb : y_base ≠ 0) (hyb_ord : y_base.order = -(d_y : ℤ))
    (hζ_ne : ζ ≠ 0) (hζ_ord : ζ.order = ((p ^ 2 * L : ℕ) : ℤ))
    {β₁ β₂ : K p}
    (hβ₁ : wt (-(B : ℤ)) ≤ β₁.orderTop) (hβ₂ : wt (-(B : ℤ)) ≤ β₂.orderTop) :
    ∃ η : K p,
      wt (-((p * (B + p ^ 2 * d_y + p ^ 2 * L) : ℕ) : ℤ)) ≤ η.orderTop ∧
      ASEq p η (β₁ - ζ⁻¹) ∧
      ASEq p (y_base ^ (p ^ 4) * η) (β₂ - y_base ^ (p ^ 2) * ζ⁻¹) := by
  have hp : 0 < p := prime_pos (p := p)
  have hp1 : 1 < p := prime_one_lt (p := p)
  have hp_sq : p * p = p ^ 2 := (sq p).symm
  let y₂ : K p := y_base ^ (p ^ 2)
  let y_half : K p := y_base ^ (p ^ 3)
  let y : K p := y_base ^ (p ^ 4)
  have hy_ne : y ≠ 0 := pow_ne_zero _ hyb
  have hyh_ne : y_half ≠ 0 := pow_ne_zero _ hyb
  have hy_ord : y.order = -((p ^ 4 * d_y : ℕ) : ℤ) := by
    dsimp [y]; rw [order_pow_eq, hyb_ord]; push_cast; ring
  have hyh_ord : y_half.order = -((p ^ 3 * d_y : ℕ) : ℤ) := by
    dsimp [y_half]; rw [order_pow_eq, hyb_ord]; push_cast; ring
  let det₁ : K p := y_half - y
  have hdet₁_eq : det₁ = 1 * y_half - 1 * y := by dsimp [det₁]; ring
  have hp3_lt_p4 : p ^ 3 + 1 ≤ p ^ 4 := by
    have : p ^ 3 * p = p ^ 4 := by ring
    have : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp
    nlinarith
  have hdet₁_ordTop : det₁.orderTop = wt (-((p ^ 4 * d_y : ℕ) : ℤ)) := by
    dsimp only [det₁]
    rw [sub_eq_add_neg, add_comm]
    apply orderTop_add_eq_wt_of_lt
    · rw [orderTop_neg, orderTop_eq_wt_order hy_ne, hy_ord]
    · rw [orderTop_eq_wt_order hyh_ne, hyh_ord, wt_le_wt]
      have : p ^ 3 * d_y + 1 ≤ p ^ 4 * d_y := by nlinarith
      omega
  obtain ⟨hdet₁_ne, hdet₁_ord⟩ := order_eq_of_orderTop_eq_wt hdet₁_ordTop
  have hdet₁inv_ord : (det₁⁻¹).orderTop = wt ((p ^ 4 * d_y : ℕ) : ℤ) := by
    rw [orderTop_inv_eq hdet₁_ne, hdet₁_ord, neg_neg]
  let γ₀ : K p := β₁ - ζ⁻¹
  let γ₁ : K p := β₂ - y₂ * ζ⁻¹
  let α₀ : K p := (y_half * γ₀ - γ₁) * det₁⁻¹
  let α₁ : K p := (γ₁ - y * γ₀) * det₁⁻¹
  let η : K p := α₀ + α₁ ^ p
  have hstep2_eq1 : α₀ + α₁ = γ₀ := by
    have h := cramer2_solve1 (a := 1) (b := 1) (c := y) (d := y_half) (r₀ := γ₀) (r₁ := γ₁)
      hdet₁_eq hdet₁_ne
    simpa [α₀, α₁] using h
  have hstep2_eq2 : y * α₀ + y_half * α₁ = γ₁ := by
    have h := cramer2_solve2 (a := 1) (b := 1) (c := y) (d := y_half) (r₀ := γ₀) (r₁ := γ₁)
      hdet₁_eq hdet₁_ne
    simpa [α₀, α₁] using h
  have has1 : ASEq p η γ₀ := by
    dsimp [η]; rw [← hstep2_eq1]; exact asEq_add (asEq_refl α₀) (asEq_pow_p α₁)
  have has2 : ASEq p (y * η) γ₁ := by
    have hyhp : y_half ^ p = y := by
      dsimp [y_half, y]; rw [← pow_mul, show p ^ 3 * p = p ^ 4 by ring]
    have hsplit : y * η = y * α₀ + (y_half * α₁) ^ p := by
      calc y * η = y * α₀ + y * α₁ ^ p := by dsimp [η]; ring
        _ = y * α₀ + (y_half * α₁) ^ p := by rw [mul_pow y_half α₁ p, hyhp]
    rw [hsplit, ← hstep2_eq2]
    exact asEq_add (asEq_refl _) (asEq_pow_p _)
  have hζinv_ordTop : (ζ⁻¹).orderTop = wt (-((p ^ 2 * L : ℕ) : ℤ)) := by
    rw [orderTop_inv_eq hζ_ne, hζ_ord]
  have hy₂_ordTop : y₂.orderTop = wt (-((p ^ 2 * d_y : ℕ) : ℤ)) := by
    dsimp [y₂]; rw [orderTop_pow_of_ne_zero hyb, hyb_ord]; congr 1; push_cast; ring
  have hγ₀_ord : wt (-((B + p ^ 2 * L : ℕ) : ℤ)) ≤ γ₀.orderTop := by
    apply wt_le_orderTop_sub_same
    · exact le_trans (wt_le_wt.mpr (by omega)) hβ₁
    · rw [hζinv_ordTop, wt_le_wt]; omega
  have hγ₁_ord : wt (-((B + p ^ 2 * d_y + p ^ 2 * L : ℕ) : ℤ)) ≤ γ₁.orderTop := by
    apply wt_le_orderTop_sub_same
    · exact le_trans (wt_le_wt.mpr (by omega)) hβ₂
    · have hmul := wt_le_orderTop_mul (by rw [hy₂_ordTop]) (by rw [hζinv_ordTop])
      exact le_trans (wt_le_wt.mpr (by push_cast; linarith)) hmul
  have hp2_le_p3 : p ^ 2 ≤ p ^ 3 := Nat.pow_le_pow_right hp (by omega)
  have hp3_le_p4 : p ^ 3 ≤ p ^ 4 := Nat.pow_le_pow_right hp (by omega)
  have hp2_le_p4 : p ^ 2 ≤ p ^ 4 := Nat.pow_le_pow_right hp (by omega)
  have hα₀_ord : wt (-((B + p ^ 2 * d_y + p ^ 2 * L : ℕ) : ℤ)) ≤ α₀.orderTop := by
    dsimp [α₀]
    have h1 := wt_le_orderTop_mul (show wt (-((p ^ 3 * d_y : ℕ) : ℤ)) ≤ y_half.orderTop by
      rw [orderTop_eq_wt_order hyh_ne, hyh_ord]) hγ₀_ord
    have hnum : wt (-((p ^ 3 * d_y + B + p ^ 2 * L : ℕ) : ℤ)) ≤ (y_half * γ₀ - γ₁).orderTop := by
      apply wt_le_orderTop_sub_same
      · exact le_trans (wt_le_wt.mpr (by push_cast; linarith)) h1
      · have hle : ((p ^ 2 * d_y : ℕ) : ℤ) ≤ ((p ^ 3 * d_y : ℕ) : ℤ) :=
          Int.ofNat_le.mpr (Nat.mul_le_mul_right d_y hp2_le_p3)
        exact le_trans (wt_le_wt.mpr (by push_cast at hle ⊢; linarith only [hle])) hγ₁_ord
    have hprod := wt_le_orderTop_mul hnum (by rw [hdet₁inv_ord])
    have hle : ((p ^ 3 * d_y : ℕ) : ℤ) ≤ ((p ^ 4 * d_y : ℕ) : ℤ) :=
      Int.ofNat_le.mpr (Nat.mul_le_mul_right d_y hp3_le_p4)
    have hnn : (0 : ℤ) ≤ (p : ℤ) ^ 2 * (d_y : ℤ) := by positivity
    exact le_trans (wt_le_wt.mpr (by push_cast at hle ⊢; linarith only [hle, hnn])) hprod
  have hα₁_ord : wt (-((B + p ^ 2 * d_y + p ^ 2 * L : ℕ) : ℤ)) ≤ α₁.orderTop := by
    dsimp [α₁]
    have h1 := wt_le_orderTop_mul (show wt (-((p ^ 4 * d_y : ℕ) : ℤ)) ≤ y.orderTop by
      rw [orderTop_eq_wt_order hy_ne, hy_ord]) hγ₀_ord
    have hnum : wt (-((p ^ 4 * d_y + B + p ^ 2 * L : ℕ) : ℤ)) ≤ (γ₁ - y * γ₀).orderTop := by
      apply wt_le_orderTop_sub_same
      · have hle : ((p ^ 2 * d_y : ℕ) : ℤ) ≤ ((p ^ 4 * d_y : ℕ) : ℤ) :=
          Int.ofNat_le.mpr (Nat.mul_le_mul_right d_y hp2_le_p4)
        exact le_trans (wt_le_wt.mpr (by push_cast at hle ⊢; linarith only [hle])) hγ₁_ord
      · exact le_trans (wt_le_wt.mpr (by push_cast; linarith)) h1
    have hprod := wt_le_orderTop_mul hnum (by rw [hdet₁inv_ord])
    have hnn : (0 : ℤ) ≤ (p : ℤ) ^ 2 * (d_y : ℤ) := by positivity
    exact le_trans (wt_le_wt.mpr (by push_cast; linarith only [hnn])) hprod
  have hη_ord : wt (-((p * (B + p ^ 2 * d_y + p ^ 2 * L) : ℕ) : ℤ)) ≤ η.orderTop := by
    apply wt_le_orderTop_add_same
    · have : B + p ^ 2 * d_y + p ^ 2 * L ≤ p * (B + p ^ 2 * d_y + p ^ 2 * L) :=
        Nat.le_mul_of_pos_left _ hp
      exact le_trans (wt_le_wt.mpr (by omega)) hα₀_ord
    · have hpow := wt_le_orderTop_pow p hα₁_ord
      have : (p : ℤ) * -((B + p ^ 2 * d_y + p ^ 2 * L : ℕ) : ℤ) =
          -((p * (B + p ^ 2 * d_y + p ^ 2 * L) : ℕ) : ℤ) := by push_cast; ring
      rwa [this] at hpow
  exact ⟨η, hη_ord, has1, has2⟩

/-- **Theorem 5b (Two-Scale Reciprocal-Linear Frobenius–Moore Decoupling)**:
For ANY `y = y_base^{p^4}` (pole depth `D = p^4 d_y`) and ANY outer commitment `u = u_base^{p^4}`
(pole depth `U = p^4 d_u`) with `d_u ≥ 8 + 16 * p * (d_y + B)`, and ANY four targets
`β₁, β₂, β₃, β₄ ∈ K` of pole depth `≤ B`, there exists a single `w ∈ K^×` with `w.order < u.order`
simultaneously solving ALL FOUR linear + reciprocal Artin–Schreier equations:
`[w] = [β₁]`, `[y w] = [β₂]`, `[u² w⁻¹] = [β₃]`, and `[y u² w⁻¹] = [β₄]`. -/
theorem twoscale_reciprocal_linear_decoupling
    {y_base u_base : K p} {d_y d_u B : ℕ}
    (hdy : 1 ≤ d_y) (hyb : y_base ≠ 0) (hyb_ord : y_base.order = -(d_y : ℤ))
    (hub : u_base ≠ 0) (hub_ord : u_base.order = -(d_u : ℤ))
    (hdu_large : 8 + 16 * p * (d_y + B) ≤ d_u)
    {β₁ β₂ β₃ β₄ : K p}
    (hβ₁ : wt (-(B : ℤ)) ≤ β₁.orderTop) (hβ₂ : wt (-(B : ℤ)) ≤ β₂.orderTop)
    (hβ₃ : wt (-(B : ℤ)) ≤ β₃.orderTop) (hβ₄ : wt (-(B : ℤ)) ≤ β₄.orderTop) :
    ∃ w : K p, w ≠ 0 ∧ w.order < (u_base ^ (p ^ 4)).order ∧
      ASEq p w β₁ ∧
      ASEq p (y_base ^ (p ^ 4) * w) β₂ ∧
      ASEq p ((u_base ^ (p ^ 4)) ^ 2 * w⁻¹) β₃ ∧
      ASEq p (y_base ^ (p ^ 4) * (u_base ^ (p ^ 4)) ^ 2 * w⁻¹) β₄ := by
  have hp : 0 < p := prime_pos (p := p)
  have hp2 : 2 ≤ p := prime_one_lt (p := p)
  let L : ℕ := (3 * d_u) / 2
  have hL_hi : 2 * L ≤ 3 * d_u := Nat.mul_div_le (3 * d_u) 2
  have hL_lo : 3 * d_u ≤ 2 * L + 1 := by dsimp [L]; omega
  obtain ⟨ζ, hζ_ne, hζ_ord, hA₁ζ_as, hA₂ζ_as⟩ :=
    twoscale_step1 hdy hyb hyb_ord hub hub_ord hdu_large hβ₃ hβ₄
  change ζ.order = ((p ^ 2 * L : ℕ) : ℤ) at hζ_ord
  obtain ⟨η, hη_ord, hη_as1, hη_as2⟩ :=
    twoscale_step2 hdy hyb hyb_ord hζ_ne hζ_ord hβ₁ hβ₂
  let y : K p := y_base ^ (p ^ 4)
  let u : K p := u_base ^ (p ^ 4)
  let w₀ : K p := (ζ ^ (p ^ 2))⁻¹
  let w : K p := w₀ + η
  have hw₀_ne : w₀ ≠ 0 := inv_ne_zero (pow_ne_zero _ hζ_ne)
  have hw₀_ord : w₀.order = -((p ^ 4 * L : ℕ) : ℤ) := by
    dsimp [w₀]; rw [order_inv_eq (pow_ne_zero _ hζ_ne), order_pow_eq, hζ_ord]
    push_cast; ring
  have hy_ne : y ≠ 0 := pow_ne_zero _ hyb
  have hu_ne : u ≠ 0 := pow_ne_zero _ hub
  have hy_ord : y.order = -((p ^ 4 * d_y : ℕ) : ℤ) := by
    dsimp [y]; rw [order_pow_eq, hyb_ord]; push_cast; ring
  -- Key arithmetic margin: 2 * p^4 * L ≥ p^4 * d_y + 2 * p^4 * d_u + p*(B + p^2*d_y + p^2*L) + 1
  have hmargin : p ^ 4 * d_y + 2 * p ^ 4 * d_u + p * (B + p ^ 2 * d_y + p ^ 2 * L) + 1 ≤
      2 * p ^ 4 * L := by
    have hp4_pos : 16 ≤ p ^ 4 := by
      have : 2 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left hp2 4
      simpa using this
    have hp3_le_p4 : p ^ 3 ≤ p ^ 4 := Nat.pow_le_pow_right hp (by omega)
    have hp_le_p4 : p ≤ p ^ 4 := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ 4 := Nat.pow_le_pow_right hp (by omega)
    have h6p3 : 6 * p ^ 3 ≤ 3 * p ^ 4 := by
      have : 2 * p ^ 3 ≤ p * p ^ 3 := Nat.mul_le_mul_right (p ^ 3) hp2
      have : 2 * p ^ 3 ≤ p ^ 4 := by simpa [pow_succ'] using this
      omega
    have hdu_bound : 8 + 16 * d_y + 16 * B ≤ d_u := by nlinarith only [hdu_large, hp2]
    have hstepA : 12 * (p ^ 4 * d_u) ≤ 8 * (p ^ 4 * L) + 4 * p ^ 4 := by
      have : 4 * p ^ 4 * (3 * d_u) ≤ 4 * p ^ 4 * (2 * L + 1) :=
        Nat.mul_le_mul_left (4 * p ^ 4) hL_lo
      linarith only [this]
    have hstepB : 4 * (p ^ 3 * L) ≤ 6 * (p ^ 3 * d_u) := by
      have : 2 * p ^ 3 * (2 * L) ≤ 2 * p ^ 3 * (3 * d_u) :=
        Nat.mul_le_mul_left (2 * p ^ 3) hL_hi
      linarith only [this]
    have hstepC : 4 * (p ^ 4 * d_y) + 4 * (p ^ 3 * d_y) + 4 * (p * B) + 4 * p ^ 4 + 4 ≤
        p ^ 4 * d_u := by
      have hB1 : p * B ≤ p ^ 4 * B := Nat.mul_le_mul_right B hp_le_p4
      have hdy1 : p ^ 3 * d_y ≤ p ^ 4 * d_y := Nat.mul_le_mul_right d_y hp3_le_p4
      have hdu1 : p ^ 4 * (8 + 16 * d_y + 16 * B) ≤ p ^ 4 * d_u :=
        Nat.mul_le_mul_left (p ^ 4) hdu_bound
      have hdu1_exp : p ^ 4 * (8 + 16 * d_y + 16 * B) =
          8 * p ^ 4 + 16 * (p ^ 4 * d_y) + 16 * (p ^ 4 * B) := by ring
      linarith only [hB1, hdy1, hdu1, hdu1_exp, hp4_pos,
        Nat.zero_le (p ^ 4 * d_y), Nat.zero_le (p ^ 4 * B)]
    have hstepD : p ^ 4 * d_u + 6 * (p ^ 3 * d_u) ≤ 4 * (p ^ 4 * d_u) := by
      have : 6 * p ^ 3 * d_u ≤ 3 * p ^ 4 * d_u := Nat.mul_le_mul_right d_u h6p3
      linarith only [this]
    have hexpand : p * (B + p ^ 2 * d_y + p ^ 2 * L) = p * B + p ^ 3 * d_y + p ^ 3 * L := by ring
    linarith only [hstepA, hstepB, hstepC, hstepD, hexpand]
  have hw₀_lt_η : wt (w₀.order + 1) ≤ η.orderTop := by
    refine le_trans (wt_le_wt.mpr ?_) hη_ord
    rw [hw₀_ord]
    have hL_le_2du : L ≤ 2 * d_u := by omega
    have hL_lt : p ^ 4 * L ≤ 2 * p ^ 4 * d_u := by
      have := Nat.mul_le_mul_left (p ^ 4) hL_le_2du
      linarith only [this]
    have hnat : p * (B + p ^ 2 * d_y + p ^ 2 * L) + 1 ≤ p ^ 4 * L := by
      have h1 : 2 * p ^ 4 * L = p ^ 4 * L + p ^ 4 * L := by ring
      linarith only [hmargin, hL_lt, h1, Nat.zero_le (p ^ 4 * d_y)]
    have hint : ((p * (B + p ^ 2 * d_y + p ^ 2 * L) + 1 : ℕ) : ℤ) ≤ ((p ^ 4 * L : ℕ) : ℤ) :=
      Int.ofNat_le.mpr hnat
    omega
  have hw_ordTop : w.orderTop = wt (-((p ^ 4 * L : ℕ) : ℤ)) := by
    dsimp only [w]
    exact orderTop_add_eq_wt_of_lt (by rw [orderTop_eq_wt_order hw₀_ne, hw₀_ord])
      (by rwa [hw₀_ord] at hw₀_lt_η)
  obtain ⟨hw_ne, hw_ord⟩ := order_eq_of_orderTop_eq_wt hw_ordTop
  have hw_lt_u : w.order < u.order := by
    dsimp [u]
    rw [hw_ord, order_pow_eq, hub_ord]
    have hdu_lt_L : d_u < L := by dsimp [L]; omega
    have hp4_pos : 0 < p ^ 4 := by positivity
    have hlt_nat : ((p ^ 4 * d_u : ℕ) : ℤ) < ((p ^ 4 * L : ℕ) : ℤ) :=
      Int.ofNat_lt.mpr (Nat.mul_lt_mul_of_pos_left hdu_lt_L hp4_pos)
    push_cast at hlt_nat ⊢
    linarith only [hlt_nat]
  -- Equations 1 & 2
  have heq1 : ASEq p w β₁ := by
    have hw₀_eq : ASEq p w₀ ζ⁻¹ := by dsimp [w₀]; rw [← inv_pow]; exact asEq_pow_p_pow ζ⁻¹ 2
    have hsum : ζ⁻¹ + (β₁ - ζ⁻¹) = β₁ := by ring
    rw [← hsum]
    exact asEq_add hw₀_eq hη_as1
  have heq2 : ASEq p (y * w) β₂ := by
    have hyw₀_eq : ASEq p (y * w₀) (y_base ^ (p ^ 2) * ζ⁻¹) := by
      have : y * w₀ = (y_base ^ (p ^ 2) * ζ⁻¹) ^ (p ^ 2) := by
        dsimp [y, w₀]; rw [mul_pow, inv_pow, ← pow_mul, show p ^ 2 * p ^ 2 = p ^ 4 by ring]
      rw [this]; exact asEq_pow_p_pow _ 2
    have hsum : y_base ^ (p ^ 2) * ζ⁻¹ + (β₂ - y_base ^ (p ^ 2) * ζ⁻¹) = β₂ := by ring
    dsimp [w]; rw [mul_add, ← hsum]
    exact asEq_add hyw₀_eq hη_as2
  -- Equations 3 & 4 via perturbation bound
  have hu2w₀_as : ASEq p (u ^ 2 * w₀⁻¹) β₃ := by
    have : u ^ 2 * w₀⁻¹ = ((u_base ^ (p ^ 2)) ^ 2 * ζ) ^ (p ^ 2) := by
      dsimp [u, w₀]; rw [inv_inv, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      congr 2; ring
    rw [this]; exact asEq_trans (asEq_pow_p_pow _ 2) hA₁ζ_as
  have hyu2w₀_as : ASEq p (y * u ^ 2 * w₀⁻¹) β₄ := by
    have : y * u ^ 2 * w₀⁻¹ = (y_base ^ (p ^ 2) * (u_base ^ (p ^ 2)) ^ 2 * ζ) ^ (p ^ 2) := by
      dsimp [y, u, w₀]
      rw [inv_inv, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      have e1 : p ^ 2 * p ^ 2 = p ^ 4 := by ring
      have e2 : p ^ 4 * 2 = p ^ 2 * (2 * p ^ 2) := by ring
      rw [e1, e2]
    rw [this]; exact asEq_trans (asEq_pow_p_pow _ 2) hA₂ζ_as
  have hu2_ord : (u ^ 2).orderTop = wt (-((2 * p ^ 4 * d_u : ℕ) : ℤ)) := by
    dsimp [u]; rw [orderTop_pow_of_ne_zero hu_ne 2, order_pow_eq, hub_ord]
    congr 1; push_cast; ring
  have hww₀_inv_ord : ((w₀ * w)⁻¹).orderTop = wt ((2 * p ^ 4 * L : ℕ) : ℤ) := by
    rw [orderTop_inv_eq (mul_ne_zero hw₀_ne hw_ne), order_mul hw₀_ne hw_ne, hw₀_ord, hw_ord]
    congr 1; push_cast; ring
  have hpert3_m : u ^ 2 * w⁻¹ - u ^ 2 * w₀⁻¹ ∈ m_ideal p 1 := by
    have hdiff : u ^ 2 * w⁻¹ - u ^ 2 * w₀⁻¹ = -(u ^ 2 * η * (w₀ * w)⁻¹) := by
      have : w - w₀ = η := by dsimp [w]; ring
      field_simp [hw_ne, hw₀_ne]
      rw [← this]; ring
    rw [hdiff]
    apply neg_mem_m_ideal
    change wt 1 ≤ (u ^ 2 * η * (w₀ * w)⁻¹).orderTop
    have h1 := wt_le_orderTop_mul (by rw [hu2_ord]) hη_ord
    have h2 := wt_le_orderTop_mul h1 (by rw [hww₀_inv_ord])
    exact le_trans (wt_le_wt.mpr (by omega)) h2
  have hpert4_m : y * u ^ 2 * w⁻¹ - y * u ^ 2 * w₀⁻¹ ∈ m_ideal p 1 := by
    have hdiff : y * u ^ 2 * w⁻¹ - y * u ^ 2 * w₀⁻¹ = -(y * u ^ 2 * η * (w₀ * w)⁻¹) := by
      have : w - w₀ = η := by dsimp [w]; ring
      field_simp [hw_ne, hw₀_ne]
      rw [← this]; ring
    rw [hdiff]
    apply neg_mem_m_ideal
    change wt 1 ≤ (y * u ^ 2 * η * (w₀ * w)⁻¹).orderTop
    have h0 := wt_le_orderTop_mul (show wt (-((p ^ 4 * d_y : ℕ) : ℤ)) ≤ y.orderTop by
      rw [orderTop_eq_wt_order hy_ne, hy_ord]) (by rw [hu2_ord])
    have h1 := wt_le_orderTop_mul h0 hη_ord
    have h2 := wt_le_orderTop_mul h1 (by rw [hww₀_inv_ord])
    exact le_trans (wt_le_wt.mpr (by omega)) h2
  refine ⟨w, hw_ne, hw_lt_u, heq1, heq2, ?_, ?_⟩
  · exact asEq_trans (asEq_of_sub_mem_m hpert3_m) hu2w₀_as
  · exact asEq_trans (asEq_of_sub_mem_m hpert4_m) hyu2w₀_as

/-- **Corollary 5c (Defeat of the Nested Two-Mark Collision Zone)**:
For EVERY `y = y₀^{p^6} ∈ K^{p^6} \ 𝒪` (including non-`p`-power spoofs `(t⁻¹ + ℘(t⁻ᵈ))^{p^6}` and
same-depth multi-digit spoofs) and ANY collision order `M ≥ 1` (encoding `c = s + t^M`):
there exists a single outer mark `d_pt ≠ 0, y` such that for EVERY bounded-conductor collision-zone
target tuple `(β₁, β₂, β₃, β₄)` (all depths `≤ B`), there exists an inner mark
`b_pt ≠ 0, y, d_pt` matching ALL 8 collision-zone rational AS classes simultaneously. -/
theorem collision_zone_defeat {y₀ : K p} {d M B : ℕ} (hd : 1 ≤ d) (hy₀ : y₀ ≠ 0)
    (hord : y₀.order = -(d : ℤ)) :
    let y : K p := y₀ ^ (p ^ 6)
    ∃ d_pt : K p, d_pt ≠ 0 ∧ d_pt ≠ y ∧
      ∀ β₁ β₂ β₃ β₄ : K p,
        wt (-(B : ℤ)) ≤ β₁.orderTop → wt (-(B : ℤ)) ≤ β₂.orderTop →
        wt (-(B : ℤ)) ≤ β₃.orderTop → wt (-(B : ℤ)) ≤ β₄.orderTop →
        ∃ b_pt : K p, b_pt ≠ 0 ∧ b_pt ≠ y ∧ b_pt ≠ d_pt ∧
          ASEq p b_pt y ∧
          ASZero p b_pt⁻¹ ∧
          ASEq p (y * b_pt) (y ^ 2) ∧
          ASEq p (d_pt * b_pt) (y ^ 2) ∧
          ASEq p (b_pt - d_pt)⁻¹ (β₁ - HahnSeries.single (-(M : ℤ)) 1) ∧
          ASEq p (y * (b_pt - d_pt)⁻¹) (β₂ - HahnSeries.single (-((M + 1 : ℕ) : ℤ)) 1) ∧
          ASEq p (b_pt - y)⁻¹ (HahnSeries.single (-(M : ℤ)) 1 - β₃) ∧
          ASEq p (d_pt * (b_pt - y)⁻¹) (HahnSeries.single (-((M + 1 : ℕ) : ℤ)) 1 + 1 - β₄) := by
  intro y
  have hp : 0 < p := prime_pos (p := p)
  let d_y : ℕ := p ^ 2 * d
  have hdy : 1 ≤ d_y := by
    have : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp
    dsimp [d_y]; nlinarith
  let y_base : K p := y₀ ^ (p ^ 2)
  have hyb_ne : y_base ≠ 0 := pow_ne_zero _ hy₀
  have hyb_ord : y_base.order = -(d_y : ℤ) := by
    dsimp [y_base, d_y]; rw [order_pow_eq, hord]; push_cast; ring
  have hy_eq : y = y_base ^ (p ^ 4) := by
    dsimp [y, y_base]; rw [← pow_mul, show p ^ 2 * p ^ 4 = p ^ 6 by ring]
  let U₀ : ℕ := 8 + 16 * p * (d_y + B)
  let tmM : K p := HahnSeries.single (-(M : ℤ)) 1
  let tmM1 : K p := HahnSeries.single (-((M + 1 : ℕ) : ℤ)) 1
  obtain ⟨u_base, d_u, hdu_ge, hub_ne, hub_ord, hu_as1, hu_as2⟩ :=
    outer_commitment_Kp4 hd hy₀ hord tmM tmM1 U₀
  let u : K p := u_base ^ (p ^ 4)
  have hu_ne : u ≠ 0 := pow_ne_zero _ hub_ne
  have hy_ne : y ≠ 0 := pow_ne_zero _ hy₀
  have hy_ord : y.order = -((p ^ 4 * d_y : ℕ) : ℤ) := by
    rw [hy_eq, order_pow_eq, hyb_ord]; push_cast; ring
  have hu_ord : u.order = -((p ^ 4 * d_u : ℕ) : ℤ) := by
    dsimp [u]; rw [order_pow_eq, hub_ord]; push_cast; ring
  have hp4_ge1 : 1 ≤ p ^ 4 := Nat.one_le_pow 4 p hp
  have hu_gt_2y : 2 * (p ^ 4 * d_y) + 1 ≤ p ^ 4 * d_u := by
    have : 2 * d_y + 1 ≤ d_u := by dsimp [U₀] at hdu_ge; nlinarith
    nlinarith
  let d_pt : K p := y + u⁻¹
  have hd_ne_y : d_pt ≠ y := by
    intro h; dsimp [d_pt] at h
    have : u⁻¹ = 0 := by linear_combination h
    exact inv_ne_zero hu_ne this
  have hd_ordTop : d_pt.orderTop = wt (-((p ^ 4 * d_y : ℕ) : ℤ)) := by
    dsimp only [d_pt]
    apply orderTop_add_eq_wt_of_lt (by rw [orderTop_eq_wt_order hy_ne, hy_ord])
    rw [orderTop_inv_eq hu_ne, hu_ord, neg_neg, wt_le_wt]; omega
  obtain ⟨hd_ne, _⟩ := order_eq_of_orderTop_eq_wt hd_ordTop
  refine ⟨d_pt, hd_ne, hd_ne_y, ?_⟩
  intro β₁ β₂ β₃ β₄ hβ₁ hβ₂ hβ₃ hβ₄
  obtain ⟨w, hw_ne, hw_lt_u, hw1, hw2, hw3, hw4⟩ :=
    twoscale_reciprocal_linear_decoupling hdy hyb_ne hyb_ord hub_ne hub_ord hdu_ge hβ₁ hβ₂ hβ₃ hβ₄
  rw [← hy_eq] at hw2 hw4
  change w.order < u.order at hw_lt_u
  have hwu_ordTop : (w - u).orderTop = wt w.order := by
    apply orderTop_sub_eq_wt_of_lt (orderTop_eq_wt_order hw_ne)
    rw [orderTop_eq_wt_order hu_ne, wt_le_wt]; omega
  obtain ⟨hwu_ne, hwu_ord⟩ := order_eq_of_orderTop_eq_wt hwu_ordTop
  let b_pt : K p := d_pt + (w - u)⁻¹
  have hb_ne_d : b_pt ≠ d_pt := by
    intro h; dsimp [b_pt] at h
    have : (w - u)⁻¹ = 0 := by linear_combination h
    exact inv_ne_zero hwu_ne this
  have hby_eq : b_pt - y = w * (u * (w - u))⁻¹ := by
    dsimp [b_pt, d_pt]
    field_simp [hu_ne, hwu_ne]
    ring
  have hb_ne_y : b_pt ≠ y := by
    intro h
    rw [h, sub_self] at hby_eq
    exact mul_ne_zero hw_ne (inv_ne_zero (mul_ne_zero hu_ne hwu_ne)) hby_eq.symm
  have hby_ordTop : (b_pt - y).orderTop = wt ((p ^ 4 * d_u : ℕ) : ℤ) := by
    rw [hby_eq, orderTop_eq_wt_order (mul_ne_zero hw_ne (inv_ne_zero (mul_ne_zero hu_ne hwu_ne))),
      order_mul hw_ne (inv_ne_zero (mul_ne_zero hu_ne hwu_ne)),
      order_inv_eq (mul_ne_zero hu_ne hwu_ne), order_mul hu_ne hwu_ne, hwu_ord, hu_ord]
    congr 1; ring
  have hb_ordTop : b_pt.orderTop = wt (-((p ^ 4 * d_y : ℕ) : ℤ)) := by
    have : b_pt = y + (b_pt - y) := by ring
    rw [this]
    apply orderTop_add_eq_wt_of_lt (by rw [orderTop_eq_wt_order hy_ne, hy_ord])
    rw [hby_ordTop, wt_le_wt]; omega
  obtain ⟨hb_ne, hb_ord⟩ := order_eq_of_orderTop_eq_wt hb_ordTop
  have h1 : ASEq p b_pt y := by
    apply asEq_of_sub_mem_m
    change wt 1 ≤ (b_pt - y).orderTop
    rw [hby_ordTop, wt_le_wt]; omega
  have h2 : ASZero p b_pt⁻¹ := by
    apply asZero_of_mem_m
    change wt 1 ≤ (b_pt⁻¹).orderTop
    rw [orderTop_inv_eq hb_ne, hb_ord, neg_neg, wt_le_wt]
    have : 1 ≤ p ^ 4 * d_y := by nlinarith
    omega
  have h3 : ASEq p (y * b_pt) (y ^ 2) := by
    apply asEq_of_sub_mem_m
    have : y * b_pt - y ^ 2 = y * (b_pt - y) := by ring
    rw [this]
    change wt 1 ≤ (y * (b_pt - y)).orderTop
    have hmul := wt_le_orderTop_mul (show wt (-((p ^ 4 * d_y : ℕ) : ℤ)) ≤ y.orderTop by
      rw [orderTop_eq_wt_order hy_ne, hy_ord]) (by rw [hby_ordTop])
    exact le_trans (wt_le_wt.mpr (by omega)) hmul
  have h4 : ASEq p (d_pt * b_pt) (y ^ 2) := by
    apply asEq_of_sub_mem_m
    have : d_pt * b_pt - y ^ 2 = y * (b_pt - y) + u⁻¹ * b_pt := by dsimp [d_pt]; ring
    rw [this]
    apply add_mem_m_ideal
    · change wt 1 ≤ (y * (b_pt - y)).orderTop
      have hmul := wt_le_orderTop_mul (show wt (-((p ^ 4 * d_y : ℕ) : ℤ)) ≤ y.orderTop by
        rw [orderTop_eq_wt_order hy_ne, hy_ord]) (by rw [hby_ordTop])
      exact le_trans (wt_le_wt.mpr (by omega)) hmul
    · change wt 1 ≤ (u⁻¹ * b_pt).orderTop
      have hmul := wt_le_orderTop_mul (show wt ((p ^ 4 * d_u : ℕ) : ℤ) ≤ (u⁻¹).orderTop by
        rw [orderTop_inv_eq hu_ne, hu_ord, neg_neg]) (by rw [hb_ordTop])
      exact le_trans (wt_le_wt.mpr (by omega)) hmul
  have h5 : ASEq p (b_pt - d_pt)⁻¹ (β₁ - tmM) := by
    have : (b_pt - d_pt)⁻¹ = w - u := by dsimp [b_pt]; rw [add_sub_cancel_left, inv_inv]
    rw [this]
    exact asEq_sub hw1 hu_as1
  have h6 : ASEq p (y * (b_pt - d_pt)⁻¹) (β₂ - tmM1) := by
    have : y * (b_pt - d_pt)⁻¹ = y * w - y * u := by
      dsimp [b_pt]; rw [add_sub_cancel_left, inv_inv, mul_sub]
    rw [this]
    exact asEq_sub hw2 hu_as2
  have h7 : ASEq p (b_pt - y)⁻¹ (tmM - β₃) := by
    have : (b_pt - y)⁻¹ = u - u ^ 2 * w⁻¹ := by
      rw [hby_eq]; field_simp [hw_ne, hu_ne, hwu_ne]
    rw [this]
    exact asEq_sub hu_as1 hw3
  have h8 : ASEq p (d_pt * (b_pt - y)⁻¹) (tmM1 + 1 - β₄) := by
    have hid : d_pt * (b_pt - y)⁻¹ = (y * u + 1 - y * u ^ 2 * w⁻¹) - u * w⁻¹ := by
      rw [hby_eq]; dsimp [d_pt]; field_simp [hw_ne, hu_ne, hwu_ne]; ring
    have huw_zero : ASZero p (u * w⁻¹) := by
      apply asZero_of_mem_m
      change wt 1 ≤ (u * w⁻¹).orderTop
      have hmul := wt_le_orderTop_mul (show wt u.order ≤ u.orderTop by rw [orderTop_eq_wt_order hu_ne])
        (show wt (-w.order) ≤ (w⁻¹).orderTop by rw [orderTop_inv_eq hw_ne])
      exact le_trans (wt_le_wt.mpr (by omega)) hmul
    rw [hid]
    have hmain : ASEq p (y * u + 1 - y * u ^ 2 * w⁻¹) (tmM1 + 1 - β₄) :=
      asEq_sub (asEq_add hu_as2 (asEq_refl 1)) hw4
    have : ((y * u + 1 - y * u ^ 2 * w⁻¹) - u * w⁻¹) - (tmM1 + 1 - β₄) =
        ((y * u + 1 - y * u ^ 2 * w⁻¹) - (tmM1 + 1 - β₄)) - u * w⁻¹ := by ring
    rw [ASEq, this]
    exact asZero_sub hmain huw_zero
  exact ⟨b_pt, hb_ne, hb_ne_y, hb_ne_d, h1, h2, h3, h4, h5, h6, h7, h8⟩

end TwoScaleDecoupling

end MVLean.Research.LaurentDecidability.MovingAS
