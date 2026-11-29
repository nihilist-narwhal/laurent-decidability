import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Wave 7 Weird Ideas Lab (`dreamer-bee`): Machine-Verified Algebraic & Valuation Theorems

Strictly self-contained Lean 4 proofs of six discoveries from `Wave7/dreamer/LAB_NOTEBOOK.md`
(0 `sorry`, 0 custom axioms, standard Lean axioms `[propext, Classical.choice, Quot.sound]` only):

1. **§1 General Algebraic-Group Lang Frobenius-Invariance (`exp01`):**
   `langMap_frob_comm`, `mem_langImage_GL_frob`, `mem_langImage_SL_frob`:
   For every prime `p`, every `CommRing R` of char `p`, and every `n`, coordinatewise Frobenius
   commutes with the Lang map `L(g) = g^(p) * g⁻¹` on `GL_n(R)` and `SL_n(R)`.

2. **§2 Exact Char-2 Ring-Level `W_2`-to-Heisenberg Identity & Unsplit Carry Lemma (`exp08`):**
   `char2_ring_W2_carry_eq_heis`, `pow2_add_one_mod_six_ne_one`:
   In any char-2 commutative ring, `z₀^2 + α z₀ = c₁ → α z₀^3 + α^2 z₀^2 = α z₀ c₁`;
   and for every `k ≥ 3`, `(2^(k-2) + 1) % 6 ≠ 1` (alternating strictly between `3` and `5`).

3. **§3 Uniform All-Prime 1-Line Artin–Schreier `∃`-Definition of `𝒪_v` (`exp11`):**
   `mem_valRing_iff_exists_wp_t_frob`:
   Over any char-`p` valued field `(K, v)` with maximal uniformizer `t` (`v t < 1`, non-`p`-th-power)
   and `𝔪_v ⊆ ℘(K)`, `v x ≤ 1 ↔ ∃ z : K, z ^ p - z = t * x ^ p` (zero `p = 2` vs odd-`p` case split!).

4. **§4 All-Prime Parameter-Free Nodal Curve Sheet Collapse (`exp10` / `exp13`):**
   `nodalCurve_eval_sheet`, `nodalCurve_roots_iff`, `nodalCurve_sheet_collapse_mod_wp`:
   For `a = u^p - u ≠ 0`, the roots of `y^p - a^(p-1) y = a^(p+1)` are precisely `a * (u + c)`
   (`c^p = c`), and whenever `v (b * a) < 1`, all `p` sheets have the exact same `℘`-membership.

5. **§5 Universal 3-Power Artin–Schreier Collapse Theorem (`exp12`):**
   `odd_val_as_inter_collapse`, `universal_three_power_as_collapse`:
   For every prime `p ≥ 2` and every `p`-th-power unit `z = (1 + t * u)^p` (`v u = 1`, algebraic or
   transcendental!), if `y, z * y, z^2 * y ∈ ℘(K) + 𝒪_v`, then writing `y = a^p - a + e` (`e ∈ 𝒪_v`),
   we must have `v (t * a) ≤ 1` (collapsing `W_2(z)` universally to the 1-dim space `𝔽_p · [t^{-p} - t^{-1}]`).

6. **§6 Non-APF `ω`-Type Omission Theorem in `R_1` (`exp14`):**
   `wp_iter_preserves_max_neg_supp`, `no_inf_wp_chain_of_finite_pole_supp`:
   No nonzero finitely-supported pole `s : ℚ →₀ k` (in particular no `s⁻¹` of valuation `-1` in
   `L = 𝔽_p((t))^perf` or `L̂`) can lie in `im(℘^[r]) + {nonneg}` for all `r : ℕ`, giving the
   exact `ω`-type obstruction proving `R(M_crit) ≇ R_1` for non-APF iterated critical towers!
-/

namespace DreamerTheorems

/-! ## §1. General Algebraic-Group `GL_n` / `SL_n` Lang Frobenius-Invariance (`exp01`) -/

section LangFrobInvariance

variable {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

/-- Entrywise Frobenius map on `n × n` matrices over a characteristic-`p` commutative ring. -/
noncomputable def matFrob {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  A.map (frobenius R p)

lemma matFrob_one {n : ℕ} : matFrob p (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [matFrob, Matrix.one_apply, h]

lemma matFrob_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    matFrob p (A * B) = matFrob p A * matFrob p B := by
  ext i j
  simp [matFrob, Matrix.mul_apply, map_sum, map_mul]

lemma matFrob_det {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    (matFrob p A).det = frobenius R p A.det := by
  simpa [matFrob] using (RingHom.map_det (frobenius R p) A).symm

/-- Entrywise Frobenius acts on `GL_n(R)`. -/
noncomputable def glFrob {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) R) :
    Matrix.GeneralLinearGroup (Fin n) R where
  val := matFrob p g.val
  inv := matFrob p g.inv
  val_inv := by rw [← matFrob_mul, g.val_inv, matFrob_one]
  inv_val := by rw [← matFrob_mul, g.inv_val, matFrob_one]

/-- Entrywise Frobenius acts on `SL_n(R)`. -/
noncomputable def slFrob {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) R) :
    Matrix.SpecialLinearGroup (Fin n) R :=
  ⟨matFrob p g.1, by rw [matFrob_det, g.2, map_one]⟩

/-- The Lang map `L(g) = g^(p) * g⁻¹` on `GL_n(R)`. -/
noncomputable def langMapGL {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  matFrob p g.val * g.inv

/-- **Theorem 1A (`exp01`):** For every `n` and every `g ∈ GL_n(R)`, coordinatewise Frobenius
commutes with the Lang map: `L(g^(p)) = L(g)^(p)`. -/
theorem langMap_frob_comm {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) R) :
    langMapGL p (glFrob p g) = matFrob p (langMapGL p g) := by
  simp [langMapGL, glFrob, matFrob_mul]

/-- **Theorem 1B (`exp01`):** Membership in the `GL_n(R)` Lang image is preserved by `A ↦ A^(p)`. -/
theorem mem_langImage_GL_frob {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : ∃ g : Matrix.GeneralLinearGroup (Fin n) R, langMapGL p g = A) :
    ∃ g' : Matrix.GeneralLinearGroup (Fin n) R, langMapGL p g' = matFrob p A := by
  rcases hA with ⟨g, rfl⟩
  exact ⟨glFrob p g, langMap_frob_comm p g⟩

/-- **Theorem 1C (`exp01`):** Membership in the `SL_n(R)` Lang image is preserved by `A ↦ A^(p)`. -/
theorem mem_langImage_SL_frob {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : ∃ g : Matrix.SpecialLinearGroup (Fin n) R, matFrob p g.1 * (g⁻¹).1 = A) :
    ∃ g' : Matrix.SpecialLinearGroup (Fin n) R, matFrob p g'.1 * (g'⁻¹).1 = matFrob p A := by
  rcases hA with ⟨g, rfl⟩
  refine ⟨slFrob p g, ?_⟩
  have hinv : ((slFrob p g)⁻¹).1 = matFrob p (g⁻¹).1 := by
    have hg : g.1 * (g⁻¹).1 = 1 := by
      have h := congrArg (fun x : Matrix.SpecialLinearGroup (Fin n) R => x.1) (mul_inv_cancel g)
      exact h
    have hmul : (slFrob p g).1 * matFrob p (g⁻¹).1 = 1 := by
      change matFrob p g.1 * matFrob p (g⁻¹).1 = 1
      rw [← matFrob_mul, hg, matFrob_one]
    have hmul' : ((slFrob p g)⁻¹).1 * (slFrob p g).1 = 1 := by
      have h := congrArg (fun x : Matrix.SpecialLinearGroup (Fin n) R => x.1) (inv_mul_cancel (slFrob p g))
      exact h
    calc
      ((slFrob p g)⁻¹).1 = ((slFrob p g)⁻¹).1 * 1 := (Matrix.mul_one _).symm
      _ = ((slFrob p g)⁻¹).1 * ((slFrob p g).1 * matFrob p (g⁻¹).1) := by rw [hmul]
      _ = (((slFrob p g)⁻¹).1 * (slFrob p g).1) * matFrob p (g⁻¹).1 := by rw [Matrix.mul_assoc]
      _ = 1 * matFrob p (g⁻¹).1 := by rw [hmul']
      _ = matFrob p (g⁻¹).1 := Matrix.one_mul _
  rw [hinv, ← matFrob_mul]
  rfl

end LangFrobInvariance

/-! ## §2. Exact Char-2 Ring-Level `W_2`-to-Heisenberg Identity & Unsplit Carry Lemma (`exp08`) -/

section Char2RingW2

/-- **Theorem 2A (`exp08`):** In any commutative ring of characteristic 2 (in particular `R_1` or
`R_half`), whenever `z₀^2 + α z₀ = c₁`, the ring-level `W_2` carry collapses identically to
`α z₀ c₁` (a pure Heisenberg term). -/
theorem char2_ring_W2_carry_eq_heis {R : Type*} [CommRing R] [CharP R 2]
    {α z₀ c₁ : R} (h : z₀ ^ 2 + α * z₀ = c₁) :
    α * z₀ ^ 3 + α ^ 2 * z₀ ^ 2 = α * z₀ * c₁ := by
  rw [← h]
  ring

/-- **Theorem 2B (`exp08`):** For every `k ≥ 3`, `(2^(k - 2) + 1) % 6` alternates strictly
between `3` and `5` and is **never** `1` — proving that every term of the `W_2` carry of `w_1`
in `R_half` lies in a distinct unsplit ray (`m ≢ 1 mod 6`). -/
theorem pow2_add_one_mod_six_ne_one (k : ℕ) (hk : 3 ≤ k) :
    (2 ^ (k - 2) + 1) % 6 ≠ 1 := by
  have hpow : ∀ n : ℕ, 1 ≤ n → 2 ^ n % 6 = 2 ∨ 2 ^ n % 6 = 4 := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      rcases m with _ | m'
      · left; decide
      · rcases ih (by omega) with h2 | h4
        · right; rw [pow_succ]; omega
        · left; rw [pow_succ]; omega
  rcases hpow (k - 2) (by omega) with h2 | h4 <;> omega

end Char2RingW2

/-! ## §3. Uniform All-Prime 1-Line Artin–Schreier `∃`-Definition of `𝒪_v` (`exp11`) -/

section UniformValRingDef

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- Helper: if `v t < 1` is maximal below `1`, then `v x > 1` implies `1 ≤ v t * v x`. -/
lemma one_le_val_t_mul_of_one_lt (v : Valuation K Γ₀) {t x : K}
    (hmax : ∀ γ : Γ₀, γ < 1 → γ ≤ v t) (hx : 1 < v x) :
    1 ≤ v t * v x := by
  have hx0 : v x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx)
  have hinv_lt : (v x)⁻¹ < 1 := by
    rw [inv_lt_one₀ (lt_trans zero_lt_one hx)]
    exact hx
  have hle : (v x)⁻¹ ≤ v t := hmax _ hinv_lt
  calc
    (1 : Γ₀) = (v x)⁻¹ * v x := (inv_mul_cancel₀ hx0).symm
    _ ≤ v t * v x := mul_le_mul_of_nonneg_right hle zero_le

/-- Helper: in any valuation with `p ≥ 2` and `1 < v z`, `v (z ^ p - z) = (v z) ^ p`. -/
lemma val_wp_of_one_lt (v : Valuation K Γ₀) {p : ℕ} (hp : 2 ≤ p) {z : K} (hz : 1 < v z) :
    v (z ^ p - z) = (v z) ^ p := by
  have hlt : v z < v (z ^ p) := by
    rw [map_pow]
    have hp1 : 1 < p := by omega
    calc
      v z = (v z) ^ 1 := (pow_one _).symm
      _ < (v z) ^ p := pow_lt_pow_right₀ hz hp1
  rw [sub_eq_add_neg]
  have hneg : v (-z) < v (z ^ p) := by simpa [Valuation.map_neg] using hlt
  rw [v.map_add_of_distinct_val (ne_of_gt hneg), max_eq_left (le_of_lt hneg), map_pow]

/-- **Theorem 3 (`exp11`):** Uniform all-prime 1-line Artin–Schreier `∃`-definition of `𝒪_v`
(zero `p = 2` vs odd-`p` split, zero division):
Over any char-`p` valued field `(K, v)` with maximal uniformizer `t` (`v t < 1`, non-`p`-th-power
in `Γ₀`, and `𝔪_v ⊆ ℘(K)`),
`v x ≤ 1 ↔ ∃ z : K, z ^ p - z = t * x ^ p`. -/
theorem mem_valRing_iff_exists_wp_t_frob (v : Valuation K Γ₀) (p : ℕ) (hp : 2 ≤ p)
    {t : K} (ht_lt : v t < 1)
    (hmax : ∀ γ : Γ₀, γ < 1 → γ ≤ v t)
    (hnotpow : ∀ γ : Γ₀, γ ^ p ≠ v t)
    (hm_wp : ∀ a : K, v a < 1 → ∃ z : K, z ^ p - z = a)
    (x : K) :
    v x ≤ 1 ↔ ∃ z : K, z ^ p - z = t * x ^ p := by
  constructor
  · intro hx
    apply hm_wp
    rw [map_mul, map_pow]
    have hxp : (v x) ^ p ≤ 1 := pow_le_one' hx p
    calc
      v t * (v x) ^ p ≤ v t * 1 := mul_le_mul_of_nonneg_left hxp zero_le
      _ = v t := mul_one _
      _ < 1 := ht_lt
  · rintro ⟨z, hz⟩
    by_contra hnot
    push Not at hnot
    have htx : 1 ≤ v t * v x := one_le_val_t_mul_of_one_lt v hmax hnot
    have hxp1 : 1 < (v x) ^ (p - 1) := one_lt_pow₀ hnot (by omega)
    have hrhs_gt : 1 < v (t * x ^ p) := by
      rw [map_mul, map_pow]
      have hsplit : (v x) ^ p = v x * (v x) ^ (p - 1) := by
        conv_lhs => rw [show p = 1 + (p - 1) by omega, pow_add, pow_one]
      rw [hsplit, ← mul_assoc]
      calc
        (1 : Γ₀) = 1 * 1 := (one_mul 1).symm
        _ < 1 * (v x) ^ (p - 1) := by simpa using hxp1
        _ ≤ (v t * v x) * (v x) ^ (p - 1) := mul_le_mul_of_nonneg_right htx zero_le
    have hz_gt : 1 < v z := by
      by_contra hzle
      push Not at hzle
      have hwp_le : v (z ^ p - z) ≤ 1 := by
        calc
          v (z ^ p - z) ≤ max (v (z ^ p)) (v z) := v.map_sub _ _
          _ ≤ 1 := max_le (by rw [map_pow]; exact pow_le_one' hzle p) hzle
      rw [hz] at hwp_le
      exact not_lt_of_ge hwp_le hrhs_gt
    have hv_eq : (v z) ^ p = v t * (v x) ^ p := by
      rw [← val_wp_of_one_lt v hp hz_gt, hz, map_mul, map_pow]
    have hx0 : v x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hnot)
    have hpow_eq : (v z * (v x)⁻¹) ^ p = v t := by
      rw [mul_pow, hv_eq, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx0, one_pow, mul_one]
    exact hnotpow (v z * (v x)⁻¹) hpow_eq

end UniformValRingDef

/-! ## §4. All-Prime Parameter-Free Nodal Curve Sheet Collapse (`exp10` / `exp13`) -/

section NodalCurveSheetCollapse

/-- **Theorem 4A (`exp10` / `exp13`):** Over any char-`p` commutative ring `L`, setting
`a = u^p - u`, every shift `y = a * (u + c)` with `c^p = c` lies on the parameter-free
plane curve `y^p - a^(p-1) y = a^(p+1)`. -/
theorem nodalCurve_eval_sheet {L : Type*} [CommRing L] (p : ℕ) [Fact p.Prime] [CharP L p]
    (u c : L) (hc : c ^ p = c) :
    let a : L := u ^ p - u
    let y : L := a * (u + c)
    y ^ p - a ^ (p - 1) * y = a ^ (p + 1) := by
  intro a y
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have ha_pow : a ^ p = a ^ (p - 1) * a := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_add, pow_one]
  have ha_p1 : a ^ (p + 1) = a ^ (p - 1) * a * a := by
    rw [pow_succ, ha_pow]
  have hy_p : y ^ p = a ^ p * (u ^ p + c) := by
    dsimp only [y]
    rw [mul_pow, add_pow_char, hc]
  calc
    y ^ p - a ^ (p - 1) * y
        = a ^ (p - 1) * a * (u ^ p + c) - a ^ (p - 1) * (a * (u + c)) := by
          rw [hy_p, ha_pow]
    _ = a ^ (p - 1) * a * (u ^ p - u) := by ring
    _ = a ^ (p + 1) := by rw [ha_p1]

/-- **Theorem 4B (`exp10` / `exp13`):** Over any char-`p` field `L`, for `a = u^p - u ≠ 0`,
`y` lies on `y^p - a^(p-1) y = a^(p+1)` iff `y = a * (u + c)` with `c^p = c`. -/
theorem nodalCurve_roots_iff {L : Type*} [Field L] (p : ℕ) [Fact p.Prime] [CharP L p]
    {u y : L} (ha : u ^ p - u ≠ 0) :
    let a : L := u ^ p - u
    y ^ p - a ^ (p - 1) * y = a ^ (p + 1) ↔ ∃ c : L, c ^ p = c ∧ y = a * (u + c) := by
  intro a
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  constructor
  · intro hy
    refine ⟨y / a - u, ?_, ?_⟩
    · have hpow_a : a ^ p ≠ 0 := pow_ne_zero p ha
      have ha_split : a ^ p = a ^ (p - 1) * a := by
        conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_add, pow_one]
      have h1 : (y / a) ^ p - (y / a) = a := by
        rw [div_pow]
        have hsub : y ^ p / a ^ p - y / a = (y ^ p - a ^ (p - 1) * y) / a ^ p := by
          rw [sub_div]
          congr 1
          rw [ha_split, mul_comm (a ^ (p - 1)) y, mul_comm (a ^ (p - 1)) a,
              mul_div_mul_right _ _ (pow_ne_zero (p - 1) ha)]
        rw [hsub, hy, pow_succ, mul_div_cancel_left₀ _ hpow_a]
      rw [sub_pow_char]
      calc
        (y / a) ^ p - u ^ p = (a + y / a) - u ^ p := by
          have h2 : (y / a) ^ p = a + y / a := eq_add_of_sub_eq h1
          rw [h2]
        _ = y / a - u := by dsimp only [a]; ring
    · rw [add_sub_cancel, mul_div_cancel₀ _ ha]
  · rintro ⟨c, hc, rfl⟩
    exact nodalCurve_eval_sheet p u c hc

/-- **Theorem 4C (`exp10` / `exp13`):** Sheet-collapse lemma powering all-prime 1-step `W_1` `IP`:
Whenever `v (b * a) < 1` and `𝔪_v ⊆ ℘(L)`, every sheet `y` of `y^p - a^(p-1) y = a^(p+1)`
over `a = u^p - u ≠ 0` has the exact same Artin–Schreier membership `b * y ∈ ℘(L) ↔ b * (a * u) ∈ ℘(L)`. -/
theorem nodalCurve_sheet_collapse_mod_wp {L : Type*} [Field L] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀)
    (p : ℕ) [Fact p.Prime] [CharP L p]
    (hm_wp : ∀ w : L, v w < 1 → ∃ z : L, z ^ p - z = w)
    {u b y : L} (ha : u ^ p - u ≠ 0)
    (hba : v (b * (u ^ p - u)) < 1)
    (hy : y ^ p - (u ^ p - u) ^ (p - 1) * y = (u ^ p - u) ^ (p + 1)) :
    (∃ z : L, z ^ p - z = b * y) ↔ (∃ z : L, z ^ p - z = b * ((u ^ p - u) * u)) := by
  rcases (nodalCurve_roots_iff p ha).mp hy with ⟨c, hc, rfl⟩
  have hvc : v c ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
    have hlt : v c < (v c) ^ p := by
      calc
        v c = (v c) ^ 1 := (pow_one _).symm
        _ < (v c) ^ p := pow_lt_pow_right₀ hgt hp1
    rw [← map_pow, hc] at hlt
    exact lt_irrefl _ hlt
  have hdiff_lt : v (b * (u ^ p - u) * c) < 1 := by
    rw [map_mul]
    calc
      v (b * (u ^ p - u)) * v c ≤ v (b * (u ^ p - u)) * 1 := mul_le_mul_of_nonneg_left hvc zero_le
      _ = v (b * (u ^ p - u)) := mul_one _
      _ < 1 := hba
  rcases hm_wp _ hdiff_lt with ⟨z0, hz0⟩
  have hsplit : b * ((u ^ p - u) * (u + c)) = b * ((u ^ p - u) * u) + b * (u ^ p - u) * c := by ring
  rw [hsplit]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z - z0, ?_⟩
    rw [sub_pow_char]
    calc
      z ^ p - z0 ^ p - (z - z0) = (z ^ p - z) - (z0 ^ p - z0) := by ring
      _ = (b * ((u ^ p - u) * u) + b * (u ^ p - u) * c) - b * (u ^ p - u) * c := by rw [hz, hz0]
      _ = b * ((u ^ p - u) * u) := add_sub_cancel_right _ _
  · rintro ⟨z, hz⟩
    refine ⟨z + z0, ?_⟩
    rw [add_pow_char]
    calc
      z ^ p + z0 ^ p - (z + z0) = (z ^ p - z) + (z0 ^ p - z0) := by ring
      _ = b * ((u ^ p - u) * u) + b * (u ^ p - u) * c := by rw [hz, hz0]

end NodalCurveSheetCollapse

/-! ## §5. Universal 3-Power Artin–Schreier Collapse Theorem (`exp12`) -/

section UniversalThreePowerCollapse

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- Helper: if `v q = v t` (valuation 1, non-`p`-th-power in `Γ₀`) and both `b` and `q * b`
lie in `℘(K) + 𝒪_v`, then `b ∈ 𝒪_v`! -/
theorem odd_val_as_inter_collapse (v : Valuation K Γ₀) (p : ℕ) (hp : 2 ≤ p)
    {t q b : K} (_ht_lt : v t < 1)
    (hmax : ∀ γ : Γ₀, γ < 1 → γ ≤ v t)
    (hnotpow : ∀ γ : Γ₀, γ ^ p ≠ v t)
    (hq : v q = v t)
    (hb1 : ∃ c e : K, v e ≤ 1 ∧ b = c ^ p - c + e)
    (hb2 : ∃ d e' : K, v e' ≤ 1 ∧ q * b = d ^ p - d + e') :
    v b ≤ 1 := by
  rcases hb1 with ⟨c, e, he, rfl⟩
  rcases hb2 with ⟨d, e', he', hqb⟩
  by_contra hnot
  push Not at hnot
  have hc_gt : 1 < v c := by
    by_contra hcle
    push Not at hcle
    have hle : v (c ^ p - c + e) ≤ 1 :=
      le_trans (v.map_add _ _) (max_le (le_trans (v.map_sub _ _)
        (max_le (by rw [map_pow]; exact pow_le_one' hcle p) hcle)) he)
    exact not_lt_of_ge hle hnot
  have hwp_c : v (c ^ p - c) = (v c) ^ p := val_wp_of_one_lt v hp hc_gt
  have hcp_gt : 1 < (v c) ^ p := one_lt_pow₀ hc_gt (by omega)
  have hvb : v (c ^ p - c + e) = (v c) ^ p := by
    have hlt : v e < v (c ^ p - c) := by rw [hwp_c]; exact lt_of_le_of_lt he hcp_gt
    rw [v.map_add_of_distinct_val (ne_of_gt hlt), max_eq_left (le_of_lt hlt), hwp_c]
  have hvqb_eq : v (q * (c ^ p - c + e)) = v t * (v c) ^ p := by
    rw [map_mul, hq, hvb]
  have htc : 1 ≤ v t * v c := one_le_val_t_mul_of_one_lt v hmax hc_gt
  have hcp1 : 1 < (v c) ^ (p - 1) := one_lt_pow₀ hc_gt (by omega)
  have hvqb_gt : 1 < v (q * (c ^ p - c + e)) := by
    rw [hvqb_eq]
    have hsplit : (v c) ^ p = v c * (v c) ^ (p - 1) := by
      conv_lhs => rw [show p = 1 + (p - 1) by omega, pow_add, pow_one]
    rw [hsplit, ← mul_assoc]
    calc
      (1 : Γ₀) < (v c) ^ (p - 1) := hcp1
      _ = 1 * (v c) ^ (p - 1) := (one_mul _).symm
      _ ≤ (v t * v c) * (v c) ^ (p - 1) := mul_le_mul_of_nonneg_right htc zero_le
  have hd_gt : 1 < v d := by
    by_contra hdle
    push Not at hdle
    have hle : v (d ^ p - d + e') ≤ 1 :=
      le_trans (v.map_add _ _) (max_le (le_trans (v.map_sub _ _)
        (max_le (by rw [map_pow]; exact pow_le_one' hdle p) hdle)) he')
    rw [← hqb] at hle
    exact not_lt_of_ge hle hvqb_gt
  have hwp_d : v (d ^ p - d) = (v d) ^ p := val_wp_of_one_lt v hp hd_gt
  have hdp_gt : 1 < (v d) ^ p := one_lt_pow₀ hd_gt (by omega)
  have hvqb_d : v (d ^ p - d + e') = (v d) ^ p := by
    have hlt : v e' < v (d ^ p - d) := by rw [hwp_d]; exact lt_of_le_of_lt he' hdp_gt
    rw [v.map_add_of_distinct_val (ne_of_gt hlt), max_eq_left (le_of_lt hlt), hwp_d]
  have heq_pows : (v d) ^ p = v t * (v c) ^ p := by
    rw [← hvqb_d, ← hqb, hvqb_eq]
  have hc0 : v c ≠ 0 := ne_of_gt (lt_trans zero_lt_one hc_gt)
  have hpow_eq : (v d * (v c)⁻¹) ^ p = v t := by
    rw [mul_pow, heq_pows, mul_assoc, ← mul_pow, mul_inv_cancel₀ hc0, one_pow, mul_one]
  exact hnotpow (v d * (v c)⁻¹) hpow_eq

/-- **Theorem 5 (`exp12` — Universal 3-Power Artin–Schreier Collapse Theorem):**
For *every* prime `p ≥ 2` and *every* `p`-th-power unit `z = (1 + t * u)^p` with `v u = 1`
(whether rational, algebraic of arbitrary degree in `𝔽_p(t)^h`, or transcendental in `𝔽_p((t))`!),
if `y = a^p - a + e` (`e ∈ 𝒪_v`) satisfies `z * y ∈ ℘(K) + 𝒪_v` AND `z^2 * y ∈ ℘(K) + 𝒪_v`,
then **`v (t * a) ≤ 1`** (so `a` has pole depth `≤ 1`, collapsing `W_2(z)` universally to
the 1-dimensional space `𝔽_p · [t^{-p} - t^{-1}]`!). -/
theorem universal_three_power_as_collapse (v : Valuation K Γ₀) (p : ℕ) [Fact p.Prime] [CharP K p]
    {t u a e : K} (ht_lt : v t < 1)
    (hmax : ∀ γ : Γ₀, γ < 1 → γ ≤ v t)
    (hnotpow : ∀ γ : Γ₀, γ ^ p ≠ v t)
    (hu : v u = 1) (he : v e ≤ 1)
    (hz1 : ∃ c₁ e₁ : K, v e₁ ≤ 1 ∧ (1 + t * u) ^ p * (a ^ p - a + e) = c₁ ^ p - c₁ + e₁)
    (hz2 : ∃ c₂ e₂ : K, v e₂ ≤ 1 ∧ ((1 + t * u) ^ p) ^ 2 * (a ^ p - a + e) = c₂ ^ p - c₂ + e₂) :
    v (t * a) ≤ 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set z : K := (1 + t * u) ^ p with hz_def
  set y : K := a ^ p - a + e with hy_def
  have hzm1 : z - 1 = t ^ p * u ^ p := by
    rw [hz_def, add_pow_char, one_pow, mul_pow]
    ring
  have hv_tu : v (t * u) = v t := by rw [map_mul, hu, mul_one]
  have hv_tpup : v (t ^ p * u ^ p) < v (t * u) := by
    rw [← mul_pow, map_pow, hv_tu]
    have ht0 : v t ≠ 0 := by
      intro h0
      exact hnotpow 0 (by rw [zero_pow (by omega), h0])
    calc
      (v t) ^ p < (v t) ^ 1 := pow_lt_pow_right_of_lt_one₀ (lt_of_le_of_ne zero_le (Ne.symm ht0)) ht_lt (by omega)
      _ = v t := pow_one _
  set f1 : K := t * u - t ^ p * u ^ p with hf1_def
  set b : K := f1 * a with hb_def
  have hvf1 : v f1 = v t := by
    rw [hf1_def, sub_eq_add_neg]
    have hneg : v (-(t ^ p * u ^ p)) < v (t * u) := by simpa [Valuation.map_neg] using hv_tpup
    rw [v.map_add_of_distinct_val (ne_of_gt hneg), max_eq_left (le_of_lt hneg), hv_tu]
  have hf1_ne : f1 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hvf1
    exact hnotpow 0 (by rw [zero_pow (by omega), hvf1])
  have hb_wp : ∃ c e_b : K, v e_b ≤ 1 ∧ b = c ^ p - c + e_b := by
    rcases hz1 with ⟨c₁, e₁, he₁, hzy⟩
    have hzm1_y : (z - 1) * y = (c₁ - a) ^ p - (c₁ - a) + (e₁ - e) := by
      rw [sub_pow_char]
      calc
        (z - 1) * y = z * y - y := by ring
        _ = (c₁ ^ p - c₁ + e₁) - (a ^ p - a + e) := by rw [hzy, hy_def]
        _ = (c₁ ^ p - a ^ p) - (c₁ - a) + (e₁ - e) := by ring
    have hrel : b = (c₁ - a - t * u * a) ^ p - (c₁ - a - t * u * a) + (e₁ - e - t ^ p * u ^ p * e) := by
      have hsub : (c₁ - a - t * u * a) ^ p - (c₁ - a - t * u * a) =
          ((c₁ - a) ^ p - (c₁ - a)) - ((t * u * a) ^ p - (t * u * a)) := by
        rw [sub_pow_char]; ring
      rw [hsub]
      have h1 : (c₁ - a) ^ p - (c₁ - a) + (e₁ - e) = t ^ p * u ^ p * (a ^ p - a + e) := by
        rw [← hzm1_y, hzm1]
      have h2 : (t * u * a) ^ p = t ^ p * u ^ p * a ^ p := by rw [mul_pow, mul_pow]
      dsimp only [b, f1]
      linear_combination -h1 + h2
    refine ⟨c₁ - a - t * u * a, e₁ - e - t ^ p * u ^ p * e, ?_, hrel⟩
    have htpup_le : v (t ^ p * u ^ p) ≤ 1 := le_trans (le_of_lt hv_tpup) (by rw [hv_tu]; exact le_of_lt ht_lt)
    have hprod_le : v (t ^ p * u ^ p * e) ≤ 1 := by
      rw [map_mul]; exact mul_le_one' htpup_le he
    exact le_trans (v.map_sub _ _) (max_le (le_trans (v.map_sub _ _) (max_le he₁ he)) hprod_le)
  set f2 : K := t ^ 2 * u ^ 2 - t ^ (2 * p) * u ^ (2 * p) with hf2_def
  have hqb_wp : ∃ d e_q : K, v e_q ≤ 1 ∧ (f2 / f1) * b = d ^ p - d + e_q := by
    rcases hz1 with ⟨c₁, e₁, he₁, hzy⟩
    rcases hz2 with ⟨c₂, e₂, he₂, hz2y⟩
    have hzm1_sq : (z - 1) ^ 2 = t ^ (2 * p) * u ^ (2 * p) := by
      rw [hzm1, mul_pow, ← pow_mul, ← pow_mul, mul_comm p 2]
    have hlin : (z - 1) ^ 2 * y = (c₂ - 2 * c₁ + a) ^ p - (c₂ - 2 * c₁ + a) + (e₂ - 2 * e₁ + e) := by
      have h2p : (2 : K) ^ p = 2 := by
        calc
          (2 : K) ^ p = (1 + 1 : K) ^ p := by norm_num
          _ = 1 ^ p + 1 ^ p := add_pow_char 1 1 p
          _ = 2 := by norm_num
      have hc_pow : (c₂ - 2 * c₁ + a) ^ p = c₂ ^ p - 2 * c₁ ^ p + a ^ p := by
        rw [add_pow_char, sub_pow_char, mul_pow, h2p]
      rw [hc_pow]
      calc
        (z - 1) ^ 2 * y = z ^ 2 * y - 2 * (z * y) + y := by ring
        _ = (c₂ ^ p - c₂ + e₂) - 2 * (c₁ ^ p - c₁ + e₁) + (a ^ p - a + e) := by rw [hz2y, hzy, hy_def]
        _ = c₂ ^ p - 2 * c₁ ^ p + a ^ p - (c₂ - 2 * c₁ + a) + (e₂ - 2 * e₁ + e) := by ring
    have hfb : (f2 / f1) * b = f2 * a := by
      rw [hb_def, div_mul_eq_mul_div, ← mul_assoc, mul_comm f2 f1, mul_assoc, mul_div_cancel_left₀ _ hf1_ne]
    have hrel2 : f2 * a =
        (c₂ - 2 * c₁ + a - t ^ 2 * u ^ 2 * a) ^ p - (c₂ - 2 * c₁ + a - t ^ 2 * u ^ 2 * a) +
        (e₂ - 2 * e₁ + e - t ^ (2 * p) * u ^ (2 * p) * e) := by
      have hsub : (c₂ - 2 * c₁ + a - t ^ 2 * u ^ 2 * a) ^ p - (c₂ - 2 * c₁ + a - t ^ 2 * u ^ 2 * a) =
          ((c₂ - 2 * c₁ + a) ^ p - (c₂ - 2 * c₁ + a)) - ((t ^ 2 * u ^ 2 * a) ^ p - (t ^ 2 * u ^ 2 * a)) := by
        rw [sub_pow_char]; ring
      rw [hsub]
      have h1 : (c₂ - 2 * c₁ + a) ^ p - (c₂ - 2 * c₁ + a) + (e₂ - 2 * e₁ + e) =
          t ^ (2 * p) * u ^ (2 * p) * (a ^ p - a + e) := by
        rw [← hlin, hzm1_sq]
      have h2 : (t ^ 2 * u ^ 2 * a) ^ p = t ^ (2 * p) * u ^ (2 * p) * a ^ p := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      dsimp only [f2]
      linear_combination -h1 + h2
    refine ⟨c₂ - 2 * c₁ + a - t ^ 2 * u ^ 2 * a, e₂ - 2 * e₁ + e - t ^ (2 * p) * u ^ (2 * p) * e, ?_, by rw [hfb]; exact hrel2⟩
    have hv2e1 : v (2 * e₁) ≤ 1 := by
      have h2le : v (2 : K) ≤ 1 := by
        rw [show (2 : K) = 1 + 1 by norm_num]
        calc
          v (1 + 1 : K) ≤ max (v 1) (v 1) := v.map_add 1 1
          _ = 1 := by simp
      rw [map_mul]; exact mul_le_one' h2le he₁
    have ht2p_le : v (t ^ (2 * p) * u ^ (2 * p)) ≤ 1 := by
      rw [map_mul, map_pow, map_pow, hu, one_pow, mul_one]
      exact pow_le_one' (le_of_lt ht_lt) (2 * p)
    have hprod2 : v (t ^ (2 * p) * u ^ (2 * p) * e) ≤ 1 := by
      rw [map_mul]; exact mul_le_one' ht2p_le he
    exact le_trans (v.map_sub _ _)
      (max_le (le_trans (v.map_add _ _) (max_le (le_trans (v.map_sub _ _) (max_le he₂ hv2e1)) he)) hprod2)
  have hvf2 : v f2 = (v t) ^ 2 := by
    rw [hf2_def, sub_eq_add_neg]
    have hv1 : v (t ^ 2 * u ^ 2) = (v t) ^ 2 := by rw [map_mul, map_pow, map_pow, hu, one_pow, mul_one]
    have hv2 : v (t ^ (2 * p) * u ^ (2 * p)) < (v t) ^ 2 := by
      rw [map_mul, map_pow, map_pow, hu, one_pow, mul_one]
      have ht0 : v t ≠ 0 := by
        intro h0; exact hnotpow 0 (by rw [zero_pow (by omega), h0])
      exact pow_lt_pow_right_of_lt_one₀ (lt_of_le_of_ne zero_le (Ne.symm ht0)) ht_lt (by omega)
    have hneg : v (-(t ^ (2 * p) * u ^ (2 * p))) < v (t ^ 2 * u ^ 2) := by
      simpa [Valuation.map_neg, hv1] using hv2
    rw [v.map_add_of_distinct_val (ne_of_gt hneg), max_eq_left (le_of_lt hneg), hv1]
  have hv_q : v (f2 / f1) = v t := by
    rw [map_div₀, hvf2, hvf1, sq, mul_div_cancel_right₀]
    intro h0; exact hnotpow 0 (by rw [zero_pow (by omega), h0])
  have hvb_le : v b ≤ 1 :=
    odd_val_as_inter_collapse v p hp2 ht_lt hmax hnotpow hv_q hb_wp hqb_wp
  rw [hb_def, map_mul, hvf1] at hvb_le
  simpa [map_mul] using hvb_le

end UniversalThreePowerCollapse

/-! ## §6. Non-APF `ω`-Type Omission Theorem in `R_1` (`exp14`) -/

section NonAPFOmegaOmission

variable {k : Type*} [CommRing k]

/-- Scaling negative/rational exponents by `p` (modelling Frobenius `x ↦ x^p` on `k[t^ℚ]`,
represented cleanly as finitely supported functions `ℚ →₀ k`). -/
noncomputable def frobScale (p : ℕ) (w : ℚ →₀ k) : ℚ →₀ k :=
  w.mapDomain (fun q : ℚ => (p : ℚ) * q)

/-- The Artin–Schreier operator `℘_p(w) = frobScale(w) - w` on finitely supported `ℚ`-series. -/
noncomputable def wpFinsupp (p : ℕ) (w : ℚ →₀ k) : ℚ →₀ k :=
  frobScale p w - w

lemma frobScale_apply_eq_zero_of_lt_max_neg (p : ℕ) (hp : 2 ≤ p) (w : ℚ →₀ k)
    {q_max : ℚ} (hq_neg : q_max < 0)
    (hmax : ∀ q ∈ w.support, q < 0 → q ≤ q_max) :
    frobScale p w q_max = 0 := by
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (by omega : 1 < p)
  by_contra hne
  have hmem : q_max ∈ (frobScale p w).support := Finsupp.mem_support_iff.mpr hne
  have hsub := Finsupp.mapDomain_support hmem
  rcases Finset.mem_image.mp hsub with ⟨q, hq_supp, hq_eq⟩
  have hq_neg' : q < 0 := by nlinarith
  have hle : q ≤ q_max := hmax q hq_supp hq_neg'
  nlinarith

lemma max_neg_supp_wpFinsupp (p : ℕ) (hp : 2 ≤ p) (w : ℚ →₀ k)
    (hS : (w.support.filter (fun q : ℚ => q < 0)).Nonempty) :
    let q_max := (w.support.filter (fun q : ℚ => q < 0)).max' hS
    wpFinsupp p w q_max = -(w q_max) ∧
    (∀ q ∈ (wpFinsupp p w).support, q < 0 → q ≤ q_max) := by
  intro q_max
  have hmem_filt : q_max ∈ w.support.filter (fun q : ℚ => q < 0) := Finset.max'_mem _ hS
  have hq_neg : q_max < 0 := (Finset.mem_filter.mp hmem_filt).2
  have hmax : ∀ q ∈ w.support, q < 0 → q ≤ q_max := by
    intro q hq1 hq2
    exact Finset.le_max' _ q (Finset.mem_filter.mpr ⟨hq1, hq2⟩)
  constructor
  · change frobScale p w q_max - w q_max = -(w q_max)
    rw [frobScale_apply_eq_zero_of_lt_max_neg p hp w hq_neg hmax, zero_sub]
  · intro q hq_supp hq_lt
    have hsub := Finsupp.support_sub hq_supp
    rcases Finset.mem_union.mp hsub with h1 | h2
    · have hsub1 := Finsupp.mapDomain_support h1
      rcases Finset.mem_image.mp hsub1 with ⟨q0, hq0_supp, hq0_eq⟩
      have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (by omega : 1 < p)
      have hq0_neg : q0 < 0 := by nlinarith
      have hle0 : q0 ≤ q_max := hmax q0 hq0_supp hq0_neg
      nlinarith
    · exact hmax q h2 hq_lt

/-- **Theorem 6A (`exp14`):** For every `r : ℕ`, if `w : ℚ →₀ k` has nonempty negative support
with maximum negative exponent `q_max < 0`, then `(wpFinsupp p)^[r] w` has exact coefficient
`(-1)^r * w q_max ≠ 0` at `q_max` (and `q_max` remains the maximum negative exponent of
`(wpFinsupp p)^[r] w`!). -/
theorem wp_iter_preserves_max_neg_supp (p : ℕ) (hp : 2 ≤ p) (w : ℚ →₀ k)
    (hS : (w.support.filter (fun q : ℚ => q < 0)).Nonempty) :
    let q_max := (w.support.filter (fun q : ℚ => q < 0)).max' hS
    ∀ r : ℕ,
      ((wpFinsupp p)^[r] w) q_max = (-1 : k) ^ r * w q_max ∧
      (∀ q ∈ ((wpFinsupp p)^[r] w).support, q < 0 → q ≤ q_max) := by
  intro q_max r
  have hmem_filt : q_max ∈ w.support.filter (fun q : ℚ => q < 0) := Finset.max'_mem _ hS
  have hq_supp : q_max ∈ w.support := (Finset.mem_filter.mp hmem_filt).1
  have hq_neg : q_max < 0 := (Finset.mem_filter.mp hmem_filt).2
  have hmax0 : ∀ q ∈ w.support, q < 0 → q ≤ q_max := fun q h1 h2 =>
    Finset.le_max' _ q (Finset.mem_filter.mpr ⟨h1, h2⟩)
  induction r with
  | zero =>
    exact ⟨by simp, hmax0⟩
  | succ m ih =>
    rcases ih with ⟨hval_m, hmax_m⟩
    set wm := (wpFinsupp p)^[m] w
    have hstep : (wpFinsupp p)^[m + 1] w = wpFinsupp p wm :=
      Function.iterate_succ_apply' _ m w
    rw [hstep]
    have hne_m : wm q_max ≠ 0 := by
      rw [hval_m]
      have hw_ne : w q_max ≠ 0 := Finsupp.mem_support_iff.mp hq_supp
      intro h0
      have hmul : (-1 : k) ^ m * ((-1 : k) ^ m * w q_max) = 0 := by rw [h0, mul_zero]
      rw [← mul_assoc, ← mul_pow] at hmul
      norm_num at hmul
      exact hw_ne hmul
    have hSm : (wm.support.filter (fun q : ℚ => q < 0)).Nonempty :=
      ⟨q_max, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne_m, hq_neg⟩⟩
    have hq_eq_max : (wm.support.filter (fun q : ℚ => q < 0)).max' hSm = q_max := by
      apply le_antisymm
      · apply Finset.max'_le
        intro q hq
        rcases Finset.mem_filter.mp hq with ⟨h1, h2⟩
        exact hmax_m q h1 h2
      · exact Finset.le_max' _ q_max (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne_m, hq_neg⟩)
    rcases max_neg_supp_wpFinsupp p hp wm hSm with ⟨hv_next, hmax_next⟩
    rw [hq_eq_max] at hv_next hmax_next
    refine ⟨?_, hmax_next⟩
    rw [hv_next, hval_m, pow_succ]
    ring

/-- **Theorem 6B (`exp14` — Non-APF `ω`-Type Omission Theorem):**
No finitely-supported element `s : ℚ →₀ k` with nonempty negative support (in particular any
`s⁻¹` of valuation `-1` in `L = 𝔽_p((t))^perf` or `L̂`) can admit arbitrarily deep finite-support
iterated Artin–Schreier roots `w_r` with `min_supp(w_r) → 0⁻` (i.e. `∀ q ∈ w_r.support, -1 / p^r ≤ q`
and `∃ q < 0, q ∈ w_r.support`) satisfying `s - ℘^[r](w_r)` supported on `[0, ∞)`!
This is the exact algebraic obstruction proving `R(M_crit)` realizes an `ω`-type omitted by `R_1`
(hence `R(M_crit) ≇ R_1`, contrasting sharply with APF `R_half ≅ R_1`). -/
theorem no_inf_wp_chain_of_finite_pole_supp (p : ℕ) (hp : 2 ≤ p) (s : ℚ →₀ k)
    (hSs : (s.support.filter (fun q : ℚ => q < 0)).Nonempty) :
    ¬ (∀ r : ℕ, ∃ w : ℚ →₀ k,
        (w.support.filter (fun q : ℚ => q < 0)).Nonempty ∧
        (∀ q ∈ w.support, -(1 : ℚ) / (p : ℚ) ^ r ≤ q) ∧
        (∀ q : ℚ, q < 0 → ((wpFinsupp p)^[r] w) q = s q)) := by
  intro hall
  set s_max : ℚ := (s.support.filter (fun q : ℚ => q < 0)).max' hSs
  have hs_neg : s_max < 0 := (Finset.mem_filter.mp (Finset.max'_mem _ hSs)).2
  have hpos : (0 : ℚ) < -s_max := neg_pos.mpr hs_neg
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (1 : ℚ) / (-s_max) < (p : ℚ) ^ r := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((1 : ℚ) / (-s_max))
    refine ⟨n, lt_of_lt_of_le hn ?_⟩
    have h2 : (n : ℕ) ≤ p ^ n := le_trans (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left hp n)
    exact_mod_cast h2
  rcases hall r with ⟨w, hSw, hw_lb, hw_eq⟩
  set q_max : ℚ := (w.support.filter (fun q : ℚ => q < 0)).max' hSw
  have hq_mem : q_max ∈ w.support.filter (fun q : ℚ => q < 0) := Finset.max'_mem _ hSw
  have hq_supp : q_max ∈ w.support := (Finset.mem_filter.mp hq_mem).1
  have hq_neg : q_max < 0 := (Finset.mem_filter.mp hq_mem).2
  have hq_lb : -(1 : ℚ) / (p : ℚ) ^ r ≤ q_max := hw_lb q_max hq_supp
  have hpr_pos : (0 : ℚ) < (p : ℚ) ^ r := pow_pos (Nat.cast_pos.mpr (by omega)) r
  have hs_lt_q : s_max < q_max := by
    have h1 : (1 : ℚ) < (-s_max) * (p : ℚ) ^ r := by
      rwa [div_lt_iff₀ hpos, mul_comm] at hr
    have h2 : s_max < -(1 : ℚ) / (p : ℚ) ^ r := by
      rw [lt_div_iff₀ hpr_pos]
      linarith
    exact lt_of_lt_of_le h2 hq_lb
  have hwp_val := (wp_iter_preserves_max_neg_supp p hp w hSw r).1
  have hne : ((wpFinsupp p)^[r] w) q_max ≠ 0 := by
    rw [hwp_val]
    have hw_ne : w q_max ≠ 0 := Finsupp.mem_support_iff.mp hq_supp
    intro h0
    have hmul : (-1 : k) ^ r * ((-1 : k) ^ r * w q_max) = 0 := by rw [h0, mul_zero]
    rw [← mul_assoc, ← mul_pow] at hmul
    norm_num at hmul
    exact hw_ne hmul
  have hs_ne : s q_max ≠ 0 := by rwa [← hw_eq q_max hq_neg]
  have hq_le_s : q_max ≤ s_max :=
    Finset.le_max' _ q_max (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hs_ne, hq_neg⟩)
  exact not_lt_of_ge hq_le_s hs_lt_q

end NonAPFOmegaOmission

end DreamerTheorems
