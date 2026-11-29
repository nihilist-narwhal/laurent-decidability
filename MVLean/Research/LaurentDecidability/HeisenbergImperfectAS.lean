import MVLean.Research.LaurentDecidability.MovingMultiplierAS
import MVLean.Research.LaurentDecidability.WittLengthTwoAS

/-!
# Non-Abelian Heisenberg (`D_4` / `Heis_3(𝔽_p)`) Artin–Schreier Predicates over Imperfect `𝔽_p((t))`

This module resolves **Wave 4 Frontier W4-A**: the #1 untested Negative-Track escape hatch over
imperfect `K = 𝔽_p((t))` (`LaurentSeries (ZMod p)`) — the pure-ring definable 2-step **non-abelian
Heisenberg / dihedral** solvability predicate:
```
  Heis p a b c  ↔  ∃ z₁ z₂ : K p, wp p z₁ = a ∧ wp p z₂ = z₁ * b + c
```
where `wp p z = z ^ p - z`. Unlike `W_2` (where `z₁` multiplies `a` itself via the quadratic Witt
carry `S_1(z₁, a)`), here `z₁` multiplies an independent element `b`, shifting `z₁ ↦ z₁ + k`
(`k ∈ 𝔽_p`) turns the second condition into a union of `p` Artin–Schreier cosets, and the
first-coordinate kernel `RHeis1 p y = {u ∈ 𝔪 | Heis p (u * y) y 0}` **genuinely breaks same-depth
unit-orbit rigidity** (in sharp contrast with both `W_1` `Stab_R_eq_of_same_depth` and `W_2`
`Stab_R2_eq_of_same_depth`).

## Definitive Verdict: **Sharp Structural Break + Decisive Kill of Two-Scale & Bilinear-Radical Attacks**
1. **Exact Algebraic Structure & Linear Perturbation (`Section 1`)**:
   - `heis_iff_exists_zmod`: exact `p`-coset characterization from any fixed root `z₁`.
   - `heis_frob_iff` / `heis_frob_pow_iff`: exact Frobenius invariance `Heis p (a^p) (b^p) (c^p) ↔ Heis p a b c`.
   - `heis_add_wp_fst`: perturbing `a ↦ a + ℘(δ)` linearizes `z₁ ↦ z₁ + δ` with **zero** nonlinear carry!
   - `heis_small_fst_linearize`: whenever `v(a) ≥ A ≥ 1`, `v(b) ≥ -D`, and `p * A - D ≥ 1`,
     `Heis p a b c ↔ ∃ k : ZMod p, ASZero p (-a * b + c + C k * b)` (exact 3-line identity `z₁ = z₁^p - a`).
   - `heis_self_iff_W2Zero_p2`: at `p = 2`, self-coupled `Heis 2 a a c` coincides identically with `W2Zero 2 (a, c)`.
   - `heis_linear_surjective_unbounded` / `heis_reciprocal_surjective_unbounded`: single-row unbounded surjectivity.
2. **Probe 1 — Exact `RHeis1` Subspace, Ideal Cutoff, Lift Failure, & Unit-Rigidity Break (`Section 2`)**:
   - `RHeis1 p y` is an `𝔽_p`-subspace of `R p y` containing `𝔪^{2d+1}` (`m_pow_subset_RHeis1`), with exact
     threshold `𝔪^{2d} ⊆ RHeis1 p y ↔ ∃ c : ZMod p, c ≠ 0 ∧ ASEq p y (C c)` (`m_pow_2d_subset_RHeis1_iff`).
   - `RHeis1_not_lift_invariant_p2`: fails lift-invariance on `K / 𝒪` already at `d = 2`.
   - `RHeis1_breaks_same_depth_stab_p3` & `RHeis1_breaks_same_depth_stab_p2`: **genuinely breaks same-depth
     stabilizer invariance** (`t^2 ∈ Stab(RHeis1 3 t^{-3})` vs `t^2 ∉ Stab(RHeis1 3 ((1+t) t^{-3}))`, and
     `t^3 ∈ Stab(RHeis1 2 t^{-4})` vs `t^3 ∉ Stab(RHeis1 2 ((1+t) t^{-4}))`).
   - `RHeis1_spoof4_collision_p3`: yet Spoof 4 `t^{-3} + t^{-1}` collides identically with `t^{-3}`
     (`RHeis1 3 (t^{-3} + t^{-1}) = RHeis1 3 t^{-3}`).
3. **Probe 2 — Complete Pole-Depth Rigidity of Both Bilinear Massey Radicals (`Section 3`)**:
   For **every** prime `p` and **every** `y ∈ K p \ 𝒪` of pole depth `d ≥ 1`:
   - `heis_left_radical_eq`: `HeisLeftRad p y = 𝔪^{2d}` (exact, pure function of pole depth `d`!).
   - `heis_right_radical_of_le_p` & `heis_right_radical_of_gt_p`:
     `HeisRightRad p y = 𝔪^d` if `1 ≤ d ≤ p`, and `𝔪^{d + (d - 1) / p + 1}` if `d > p` (exact, pure function of `d`!).
4. **Probe 3 — Decisive Kill via Hierarchical Two-Scale Frobenius–Perturbation Decoupling (`Section 5`)**:
   - `heis_twoscale_2eq_Kp7`: for **every** prime `p ≥ 2`, **every** `y = y₀^{p^7} ∈ K^{p^7} \ 𝒪` (`d = p^7 d₀`),
     and **every** pair of arbitrary targets `c₁, c₂` of pole depth `B < p d₀`, a **single** witness `w ∈ K^×`
     at collision scale `v(w) = -(2 - 1/p^2) d` simultaneously solves `Heis p (w*y) y c₁ ∧ Heis p (w⁻¹*y) y c₂ ∧ Heis p (w⁻¹*y) (w⁻¹*y) 0`.
   - `heis_twoscale_4eq_Kp10`: on `K^{p^10} \ 𝒪`, a 3-stage `K^{p^3}`-lifted perturbation `w = w₀ + η₁ + η₂ + η₃`
     simultaneously solves ALL FOUR non-abelian Heisenberg equations:
     `Heis p (w*y) y c₁ ∧ Heis p (w⁻¹*y) y c₂ ∧ Heis p (w*y) (w*y) c₃ ∧ Heis p (w⁻¹*y) (w⁻¹*y) 0`
     for all primes `p ≥ 2` and all targets `c₁, c₂, c₃` of pole depth `B < p d₀`!
   - `heis_twoscale_4eq_spoof_indistinguishability`: simultaneously satisfied by ALL FOUR Referee §5A spoof
     families inside `K^{p^10} \ 𝒪`.
-/

noncomputable section

namespace MVLean.Research.LaurentDecidability.HeisenbergImperfectAS

open MVLean.Research.LaurentDecidability.MovingAS
open MVLean.Research.LaurentDecidability.WittLengthTwoAS

/-! ### Section 1: Exact Algebraic Theory of `Heis p a b c` over `K p = 𝔽_p((t))` -/

section HeisenbergCore

variable {p : ℕ} [Fact p.Prime]

/-- The pure-ring definable 2-step non-abelian Heisenberg (`D_4` / `Heis_3(𝔽_p)`) solvability
predicate over `K p = 𝔽_p((t))`:
`Heis p a b c ↔ ∃ z₁ z₂, wp p z₁ = a ∧ wp p z₂ = z₁ * b + c`. -/
def Heis (p : ℕ) (a b c : K p) : Prop :=
  ∃ z₁ z₂ : K p, wp p z₁ = a ∧ wp p z₂ = z₁ * b + c

/-- Local `CharP (K p) p` instance (canonical via `ZMod p →+* LaurentSeries (ZMod p)`). -/
private lemma charP_Kp (p : ℕ) [Fact p.Prime] : CharP (K p) p :=
  charP_of_injective_ringHom (algebraMap (ZMod p) (K p)).injective p

/-- Helper: coefficient formula for `HahnSeries.C k`. -/
private lemma coeff_C_eq (k : ZMod p) (n : ℤ) :
    (HahnSeries.C k : K p).coeff n = if n = 0 then k else 0 := by
  rw [HahnSeries.C_apply, HahnSeries.coeff_single]
  by_cases h : n = 0
  · subst h; simp
  · simp [h]

/-- Helper: `HahnSeries.C c * HahnSeries.single a d = HahnSeries.single a (c * d)`. -/
private lemma C_mul_single (c d : ZMod p) (a : ℤ) :
    (HahnSeries.C c : K p) * HahnSeries.single a d = HahnSeries.single a (c * d) := by
  rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add]

/-- Helper: `wp p (HahnSeries.C k) = 0` for every `k : ZMod p`. -/
lemma wp_C (k : ZMod p) : wp p (HahnSeries.C k : K p) = 0 := by
  dsimp [wp]
  have hp : (HahnSeries.C k : K p) ^ p = HahnSeries.C (k ^ p) := by
    rw [← map_pow]
  rw [hp, ZMod.pow_card, sub_self]

/-- Exact kernel of `wp p` on `K p`: `wp p u = 0 ↔ ∃ k : ZMod p, u = HahnSeries.C k`. -/
theorem wp_eq_zero_iff (u : K p) : wp p u = 0 ↔ ∃ k : ZMod p, u = HahnSeries.C k := by
  constructor
  · intro hu
    have huO : u ∈ O_sub p := root_mem_O_of_wp_mem_O (by rw [hu]; exact zero_mem_O_sub)
    refine ⟨u.coeff 0, ?_⟩
    set v : K p := u - HahnSeries.C (u.coeff 0)
    have hv_wp : wp p v = 0 := by
      dsimp only [v]; rw [wp_sub, hu, wp_C, sub_self]
    have hv_m : v ∈ m_ideal p 1 := by
      rw [mem_m_ideal_iff_coeff_lt_zero]
      intro n hn
      have hn' : n < 0 ∨ n = 0 := by omega
      rcases hn' with hneg | rfl
      · dsimp only [v]
        rw [HahnSeries.coeff_sub, (mem_O_sub_iff_coeff_neg_zero u).mp huO n hneg,
          coeff_C_eq, ite_eq_right_iff.mpr (fun h => absurd h (ne_of_lt hneg)), sub_zero]
      · dsimp only [v]
        rw [HahnSeries.coeff_sub, coeff_C_eq, ite_eq_left_iff.mpr (fun h => absurd rfl h), sub_self]
    by_contra hne
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne
    have hv_ord : 1 ≤ v.order := by
      have h1 : wt 1 ≤ v.orderTop := hv_m
      rwa [orderTop_eq_wt_order hv_ne, wt_le_wt] at h1
    have hp1 : 1 < p := prime_one_lt (p := p)
    have hlt : v.orderTop < (v ^ p).orderTop := by
      rw [orderTop_eq_wt_order hv_ne, orderTop_pow_of_ne_zero hv_ne p, wt_lt_wt]
      nlinarith
    have hord_wp : (wp p v).orderTop = v.orderTop := by
      rw [wp, sub_eq_add_neg, add_comm]
      have hneg_lt : (-v).orderTop < (v ^ p).orderTop := by
        simpa [HahnSeries.orderTop_neg] using hlt
      simpa [HahnSeries.orderTop_neg] using HahnSeries.orderTop_add_eq_left hneg_lt
    rw [hv_wp, HahnSeries.orderTop_zero] at hord_wp
    exact (orderTop_eq_wt_order hv_ne ▸ wt_ne_top v.order) hord_wp.symm
  · rintro ⟨k, rfl⟩
    exact wp_C k

/-- Exact `p`-coset characterization of `Heis p a b c` from any fixed root `z₁` of `wp p z₁ = a`. -/
theorem heis_iff_exists_zmod {a b c z₁ : K p} (hz₁ : wp p z₁ = a) :
    Heis p a b c ↔ ∃ k : ZMod p, ASZero p ((z₁ + HahnSeries.C k) * b + c) := by
  constructor
  · rintro ⟨z₁', z₂, hz₁', hz₂⟩
    have hdiff : wp p (z₁' - z₁) = 0 := by rw [wp_sub, hz₁', hz₁, sub_self]
    obtain ⟨k, hk⟩ := (wp_eq_zero_iff (z₁' - z₁)).mp hdiff
    have hz_eq : z₁' = z₁ + HahnSeries.C k := eq_add_of_sub_eq' hk
    exact ⟨k, z₂, by rwa [← hz_eq]⟩
  · rintro ⟨k, z₂, hz₂⟩
    refine ⟨z₁ + HahnSeries.C k, z₂, ?_, hz₂⟩
    rw [wp_add, hz₁, wp_C, add_zero]

/-- Helper: Frobenius `x ↦ x ^ p` is injective on `K p` and preserves `wp p`. -/
lemma frob_injective {x y : K p} (h : x ^ p = y ^ p) : x = y := by
  have : CharP (K p) p := charP_Kp p
  have hsub : (x - y) ^ p = 0 := by
    rw [sub_pow_char, h, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)

lemma wp_pow_p (x : K p) : wp p (x ^ p) = (wp p x) ^ p := by
  have : CharP (K p) p := charP_Kp p
  dsimp [wp]
  rw [sub_pow_char, ← pow_mul]

/-- **Exact Simultaneous Frobenius Invariance (`heis_frob_iff`):**
For ALL `a, b, c : K p`, `Heis p (a ^ p) (b ^ p) (c ^ p) ↔ Heis p a b c`! -/
theorem heis_frob_iff (a b c : K p) :
    Heis p (a ^ p) (b ^ p) (c ^ p) ↔ Heis p a b c := by
  have : CharP (K p) p := charP_Kp p
  constructor
  · rintro ⟨z₁, z₂, hz₁, hz₂⟩
    set u₁ : K p := z₁ - a
    have hu₁_pow : u₁ ^ p = z₁ := by
      dsimp only [u₁]; rw [sub_pow_char]
      have h1 : z₁ ^ p - z₁ = a ^ p := hz₁
      linear_combination h1
    have hu₁_wp : wp p u₁ = a := by
      apply frob_injective (p := p)
      rw [← wp_pow_p, hu₁_pow, hz₁]
    have hz₂' : wp p z₂ = (u₁ * b + c) ^ p := by
      rw [add_pow_char, mul_pow, hu₁_pow]; exact hz₂
    set u₂ : K p := z₂ - (u₁ * b + c)
    have hu₂_pow : u₂ ^ p = z₂ := by
      dsimp only [u₂]; rw [sub_pow_char]
      have h2 : z₂ ^ p - z₂ = (u₁ * b + c) ^ p := hz₂'
      linear_combination h2
    have hu₂_wp : wp p u₂ = u₁ * b + c := by
      apply frob_injective (p := p)
      rw [← wp_pow_p, hu₂_pow, hz₂']
    exact ⟨u₁, u₂, hu₁_wp, hu₂_wp⟩
  · rintro ⟨z₁, z₂, hz₁, hz₂⟩
    refine ⟨z₁ ^ p, z₂ ^ p, by rw [wp_pow_p, hz₁], ?_⟩
    rw [wp_pow_p, hz₂, add_pow_char, mul_pow]

/-- Exact iterated Frobenius invariance for all `n : ℕ`. -/
theorem heis_frob_pow_iff (a b c : K p) (n : ℕ) :
    Heis p (a ^ (p ^ n)) (b ^ (p ^ n)) (c ^ (p ^ n)) ↔ Heis p a b c := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ, pow_mul]
    rw [heis_frob_iff, ih]

/-- **Exact Linear First-Coordinate Perturbation (`heis_add_wp_fst`):**
Unlike `W_2` (which incurs a degree-`p` Witt carry `S_1`), perturbing `a` by `wp p δ` simply shifts
`z₁ ↦ z₁ + δ` linearly with ZERO nonlinear carry! -/
theorem heis_add_wp_fst {a b c z₁ : K p} (hz₁ : wp p z₁ = a) (δ : K p) :
    Heis p (a + wp p δ) b c ↔ ∃ k : ZMod p, ASZero p ((z₁ + δ + HahnSeries.C k) * b + c) := by
  have hz : wp p (z₁ + δ) = a + wp p δ := by rw [wp_add, hz₁]
  exact heis_iff_exists_zmod hz

/-- Every element `a ∈ 𝔪^n` (`n ≥ 1`) admits a unique zero-constant root `z ∈ 𝔪^n` of `wp p z = a`
(with exact order preserved). -/
theorem exists_wp_root_of_mem_m {n : ℕ} (hn : 1 ≤ n) {a : K p} (ha : a ∈ m_ideal p n) :
    ∃ z : K p, wp p z = a ∧ z ∈ m_ideal p n := by
  obtain ⟨z₀, hz₀⟩ := asZero_of_mem_m (m_ideal_mono hn ha)
  have hz₀O : z₀ ∈ O_sub p := root_mem_O_of_wp_mem_O (by rw [hz₀]; exact m_ideal_subset_O_sub n ha)
  set z : K p := z₀ - HahnSeries.C (z₀.coeff 0)
  have hz_wp : wp p z = a := by dsimp only [z]; rw [wp_sub, hz₀, wp_C, sub_zero]
  have hz_m1 : z ∈ m_ideal p 1 := by
    rw [mem_m_ideal_iff_coeff_lt_zero]
    intro k hk
    have hk' : k < 0 ∨ k = 0 := by omega
    rcases hk' with hneg | rfl
    · dsimp only [z]
      rw [HahnSeries.coeff_sub, (mem_O_sub_iff_coeff_neg_zero z₀).mp hz₀O k hneg,
        coeff_C_eq, ite_eq_right_iff.mpr (fun h => absurd h (ne_of_lt hneg)), sub_zero]
    · dsimp only [z]
      rw [HahnSeries.coeff_sub, coeff_C_eq, ite_eq_left_iff.mpr (fun h => absurd rfl h), sub_self]
  refine ⟨z, hz_wp, ?_⟩
  by_cases hz0 : z = 0
  · rw [hz0]; exact zero_mem_m_ideal n
  · have hz_ord : 1 ≤ z.order := by
      have h1 : wt 1 ≤ z.orderTop := hz_m1
      rwa [orderTop_eq_wt_order hz0, wt_le_wt] at h1
    have hp1 : 1 < p := prime_one_lt (p := p)
    have hlt : z.orderTop < (z ^ p).orderTop := by
      rw [orderTop_eq_wt_order hz0, orderTop_pow_of_ne_zero hz0 p, wt_lt_wt]
      nlinarith
    have hord_a : a.orderTop = z.orderTop := by
      rw [← hz_wp, wp, sub_eq_add_neg, add_comm]
      have hneg_lt : (-z).orderTop < (z ^ p).orderTop := by
        simpa [HahnSeries.orderTop_neg] using hlt
      simpa [HahnSeries.orderTop_neg] using HahnSeries.orderTop_add_eq_left hneg_lt
    change wt (n : ℤ) ≤ z.orderTop
    rw [← hord_a]; exact ha

/-- Henselian collapse of `Heis p a b c`: if `a ∈ 𝔪` and `a * b ∈ 𝔪` (via `A + v(b) ≥ 1`), then
the `z₁ * b` term collapses into `𝔪 ⊆ ℘(K)`! -/
theorem heis_of_mem_m {a b c : K p} {A : ℕ} {vb : ℤ}
    (hA : 1 ≤ A) (ha : a ∈ m_ideal p A) (hb : wt vb ≤ b.orderTop) (hsum : 1 ≤ (A : ℤ) + vb) :
    Heis p a b c ↔ ∃ k : ZMod p, ASZero p (c + HahnSeries.C k * b) := by
  obtain ⟨z₁, hz₁, hz₁m⟩ := exists_wp_root_of_mem_m hA ha
  rw [heis_iff_exists_zmod hz₁]
  have hz1b_m : z₁ * b ∈ m_ideal p 1 := by
    change wt 1 ≤ (z₁ * b).orderTop
    exact (wt_le_wt.mpr hsum).trans (wt_le_orderTop_mul hz₁m hb)
  have hz1b_as : ASZero p (z₁ * b) := asZero_of_mem_m hz1b_m
  constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
  · have hrew : c + HahnSeries.C k * b = ((z₁ + HahnSeries.C k) * b + c) - z₁ * b := by ring
    rw [hrew]; exact asZero_sub hk hz1b_as
  · have hrew : (z₁ + HahnSeries.C k) * b + c = (c + HahnSeries.C k * b) + z₁ * b := by ring
    rw [hrew]; exact asZero_add hk hz1b_as

/-- **Exact Small-First-Coordinate Linearization (`heis_small_fst_linearize`):**
If `a ∈ 𝔪^A` (`A ≥ 1`), `v(b) ≥ -D`, and `p * A - D ≥ 1`, then the exact algebraic identity
`z₁ = z₁^p - a` forces `z₁^p * b ∈ 𝔪 ⊆ ℘(K)`, so `Heis p a b c` linearizes **exactly** to:
`Heis p a b c ↔ ∃ k : ZMod p, ASZero p (-a * b + c + C k * b)`! -/
theorem heis_small_fst_linearize {a b c : K p} {A : ℕ} {D : ℤ}
    (hA : 1 ≤ A) (ha : a ∈ m_ideal p A) (hb : wt (-D) ≤ b.orderTop)
    (hmargin : 1 ≤ (p : ℤ) * (A : ℤ) - D) :
    Heis p a b c ↔ ∃ k : ZMod p, ASZero p (-a * b + c + HahnSeries.C k * b) := by
  obtain ⟨z₁, hz₁, hz₁m⟩ := exists_wp_root_of_mem_m hA ha
  rw [heis_iff_exists_zmod hz₁]
  have hz1p_m : z₁ ^ p * b ∈ m_ideal p 1 := by
    change wt 1 ≤ (z₁ ^ p * b).orderTop
    have hpA : wt ((p : ℤ) * (A : ℤ)) ≤ (z₁ ^ p).orderTop := by
      simpa [mul_comm] using wt_le_orderTop_pow p hz₁m
    have hmul := wt_le_orderTop_mul hpA hb
    exact (wt_le_wt.mpr (by omega)).trans hmul
  have hz1p_as : ASZero p (z₁ ^ p * b) := asZero_of_mem_m hz1p_m
  have hz_id : z₁ = z₁ ^ p - a := by
    have h1 : z₁ ^ p - z₁ = a := hz₁
    linear_combination -h1
  constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
  · have hrew : -a * b + c + HahnSeries.C k * b =
        ((z₁ + HahnSeries.C k) * b + c) - z₁ ^ p * b := by linear_combination -b * hz_id
    rw [hrew]; exact asZero_sub hk hz1p_as
  · have hrew : (z₁ + HahnSeries.C k) * b + c =
        (-a * b + c + HahnSeries.C k * b) + z₁ ^ p * b := by linear_combination b * hz_id
    rw [hrew]; exact asZero_add hk hz1p_as

/-- **Exact Coincidence at `p = 2` (`heis_self_iff_W2Zero_p2`):**
At `p = 2`, self-coupled Heisenberg `Heis 2 a a c` coincides identically with length-2 Witt
solvability `W2Zero 2 (a, c)`! -/
theorem heis_self_iff_W2Zero_p2 (a c : K 2) :
    Heis 2 a a c ↔ W2Zero 2 (a, c) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hchar : ∀ x : K 2, wp 2 x = x ^ 2 + x := fun x => by
    have h2 : (2 : K 2) = 0 := CharP.cast_eq_zero (K 2) 2
    dsimp [wp]; linear_combination -x * h2
  rw [mem_W2Zero_p2_iff]
  constructor
  · rintro ⟨z₁, z₂, hz₁, hz₂⟩
    rw [hchar] at hz₁ hz₂
    exact ⟨z₁, z₂, hz₁, by rw [hz₂, add_comm]⟩
  · rintro ⟨z₁, z₂, hz₁, hz₂⟩
    refine ⟨z₁, z₂, ?_, ?_⟩
    · rw [hchar]; exact hz₁
    · rw [hchar, hz₂, add_comm]

/-- Single-equation unbounded linear Heisenberg surjectivity: for ANY `y ≠ 0` and ANY `c : K p`
(with ZERO bound on `c`), there exists `w : K p` solving `Heis p (w * y) y c`! -/
theorem heis_linear_surjective_unbounded {y : K p} (hy : y ≠ 0) (c : K p) :
    ∃ w : K p, Heis p (w * y) y c := by
  refine ⟨y⁻¹ * wp p (-(y⁻¹ * c)), -(y⁻¹ * c), 0, ?_, ?_⟩
  · field_simp [hy]
  · rw [wp_zero]; field_simp [hy]; ring

/-- Single-equation unbounded reciprocal Heisenberg surjectivity: for ANY `y ≠ 0` and ANY `c : K p`,
there exists `w ≠ 0` solving `Heis p (w⁻¹ * y) y c`! -/
theorem heis_reciprocal_surjective_unbounded {y : K p} (hy : y ≠ 0) (c : K p) :
    ∃ w : K p, w ≠ 0 ∧ Heis p (w⁻¹ * y) y c := by
  by_cases hwp0 : wp p (-(y⁻¹ * c)) = 0
  · obtain ⟨B, hB⟩ := exists_order_bound y
    set δ : K p := HahnSeries.single ((B + 1 : ℕ) : ℤ) 1
    have hδ_ord : δ.orderTop = wt ((B + 1 : ℕ) : ℤ) := orderTop_single_wt (one_ne_zero : (1 : ZMod p) ≠ 0)
    have hwp_δ_ne : wp p δ ≠ 0 := by
      intro h0
      obtain ⟨k, hk⟩ := (wp_eq_zero_iff δ).mp h0
      have h1 := congrArg (fun f : K p => f.coeff ((B + 1 : ℕ) : ℤ)) hk
      have hne0 : ((B + 1 : ℕ) : ℤ) ≠ 0 := by omega
      rw [coeff_C_eq, ite_eq_right_iff.mpr (fun h => absurd h hne0)] at h1
      dsimp only [δ] at h1
      simp only [HahnSeries.coeff_single, ↓reduceIte] at h1
      exact one_ne_zero h1
    have hδy_m : δ * y ∈ m_ideal p 1 := by
      change wt 1 ≤ (δ * y).orderTop
      exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hδ_ord.ge hB)
    obtain ⟨z₂, hz₂⟩ := asZero_of_mem_m hδy_m
    set u : K p := y⁻¹ * wp p (-(y⁻¹ * c) + δ)
    have hu_ne : u ≠ 0 := by
      dsimp only [u]; rw [wp_add, hwp0, zero_add]
      exact mul_ne_zero (inv_ne_zero hy) hwp_δ_ne
    refine ⟨u⁻¹, inv_ne_zero hu_ne, -(y⁻¹ * c) + δ, z₂, ?_, ?_⟩
    · rw [inv_inv]; dsimp only [u]; field_simp [hy]
    · have hrew : (-(y⁻¹ * c) + δ) * y + c = δ * y := by field_simp [hy]; ring
      rw [hrew]; exact hz₂
  · set u : K p := y⁻¹ * wp p (-(y⁻¹ * c))
    have hu_ne : u ≠ 0 := mul_ne_zero (inv_ne_zero hy) hwp0
    refine ⟨u⁻¹, inv_ne_zero hu_ne, -(y⁻¹ * c), 0, ?_, ?_⟩
    · rw [inv_inv]; dsimp only [u]; field_simp [hy]
    · rw [wp_zero]; field_simp [hy]; ring

end HeisenbergCore

/-! ### Section 2: Probe 1 — `RHeis1 p y`, Exact Ideal Cutoffs, & Sharp Unit-Rigidity Break -/

section HeisenbergKernelProbe1

variable {p : ℕ} [Fact p.Prime]

/-- The Probe-1 non-abelian Heisenberg zero-kernel:
`RHeis1 p y = { u ∈ 𝔪 | Heis p (u * y) y 0 }`. -/
def RHeis1 (p : ℕ) (y : K p) : Set (K p) :=
  { u | u ∈ m_ideal p 1 ∧ Heis p (u * y) y 0 }

lemma zero_mem_RHeis1 (y : K p) : (0 : K p) ∈ RHeis1 p y :=
  ⟨zero_mem_m_ideal 1, 0, 0, by simp [wp_zero], by simp [wp_zero]⟩

lemma add_mem_RHeis1 {y u v : K p} (hu : u ∈ RHeis1 p y) (hv : v ∈ RHeis1 p y) :
    u + v ∈ RHeis1 p y := by
  refine ⟨add_mem_m_ideal hu.1 hv.1, ?_⟩
  obtain ⟨z₁, z₂, hz₁, hz₂⟩ := hu.2
  obtain ⟨w₁, w₂, hw₁, hw₂⟩ := hv.2
  refine ⟨z₁ + w₁, z₂ + w₂, ?_, ?_⟩
  · rw [wp_add, hz₁, hw₁, add_mul]
  · rw [wp_add, hz₂, hw₂]; ring

lemma sub_mem_RHeis1 {y u v : K p} (hu : u ∈ RHeis1 p y) (hv : v ∈ RHeis1 p y) :
    u - v ∈ RHeis1 p y := by
  refine ⟨sub_mem_m_ideal hu.1 hv.1, ?_⟩
  obtain ⟨z₁, z₂, hz₁, hz₂⟩ := hu.2
  obtain ⟨w₁, w₂, hw₁, hw₂⟩ := hv.2
  refine ⟨z₁ - w₁, z₂ - w₂, ?_, ?_⟩
  · rw [wp_sub, hz₁, hw₁, sub_mul]
  · rw [wp_sub, hz₂, hw₂]; ring

lemma C_mul_mem_RHeis1 (c : ZMod p) {y u : K p} (hu : u ∈ RHeis1 p y) :
    HahnSeries.C c * u ∈ RHeis1 p y := by
  refine ⟨mul_O_mem_m_ideal (C_mem_O_sub c) hu.1, ?_⟩
  obtain ⟨z₁, z₂, hz₁, hz₂⟩ := hu.2
  refine ⟨HahnSeries.C c * z₁, HahnSeries.C c * z₂, ?_, ?_⟩
  · rw [wp_C_mul, hz₁, mul_assoc]
  · rw [wp_C_mul, hz₂]; ring

omit [Fact (Nat.Prime p)] in
lemma RHeis1_subset_R (y : K p) : RHeis1 p y ⊆ R p y := fun _ hu =>
  ⟨hu.1, let ⟨z₁, _, hz₁, _⟩ := hu.2; ⟨z₁, hz₁⟩⟩

/-- **Universal Ideal Containment (`m_pow_subset_RHeis1`):**
For EVERY `y ≠ 0` of pole depth `d ≥ 1`, `𝔪^{2d + 1} ⊆ RHeis1 p y`. -/
theorem m_pow_subset_RHeis1 {y : K p} {d : ℕ} (hy : y ≠ 0) (hord : y.order = -(d : ℤ)) :
    m_ideal p (2 * d + 1) ⊆ RHeis1 p y := by
  intro u hu
  refine ⟨m_ideal_mono (by omega) hu, ?_⟩
  have huy : u * y ∈ m_ideal p (d + 1) := by
    change wt ((d + 1 : ℕ) : ℤ) ≤ (u * y).orderTop
    have hyo : wt (-(d : ℤ)) ≤ y.orderTop := by rw [orderTop_eq_wt_order hy, hord]
    exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hu hyo)
  have hyo : wt (-(d : ℤ)) ≤ y.orderTop := by rw [orderTop_eq_wt_order hy, hord]
  rw [heis_of_mem_m (A := d + 1) (vb := -(d : ℤ)) (by omega) huy hyo (by omega)]
  exact ⟨0, by simp [asZero_zero]⟩

/-- **Exact Sharpness of the `2d`-Threshold (`m_pow_2d_subset_RHeis1_iff`):**
For ANY `y ≠ 0` of pole depth `d ≥ 1`:
`𝔪^{2d} ⊆ RHeis1 p y ↔ ∃ c : ZMod p, c ≠ 0 ∧ ASEq p y (HahnSeries.C c)`.
In particular, whenever `y` has any nonzero polar ray invariant (or `y ∈ ℘(K)`), `𝔪^{2d} ⊈ RHeis1 p y`! -/
theorem m_pow_2d_subset_RHeis1_iff {y : K p} {d : ℕ} (hd : 1 ≤ d)
    (hy : y ≠ 0) (hord : y.order = -(d : ℤ)) :
    m_ideal p (2 * d) ⊆ RHeis1 p y ↔ ∃ c : ZMod p, c ≠ 0 ∧ ASEq p y (HahnSeries.C c) := by
  have hyo : wt (-(d : ℤ)) ≤ y.orderTop := by rw [orderTop_eq_wt_order hy, hord]
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  constructor
  · intro hsub
    set u : K p := HahnSeries.single ((2 * d : ℕ) : ℤ) 1
    have hu_in : u ∈ m_ideal p (2 * d) := by
      change wt ((2 * d : ℕ) : ℤ) ≤ u.orderTop
      rw [orderTop_single_wt (one_ne_zero : (1 : ZMod p) ≠ 0)]
    have hu_heis : Heis p (u * y) y 0 := (hsub hu_in).2
    have huy_m : u * y ∈ m_ideal p d := by
      change wt (d : ℤ) ≤ (u * y).orderTop
      exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hu_in hyo)
    have hmargin : 1 ≤ (p : ℤ) * (d : ℤ) - (d : ℤ) := by nlinarith
    rw [heis_small_fst_linearize hd huy_m hyo hmargin] at hu_heis
    obtain ⟨k, hk⟩ := hu_heis
    have hu_ord : u.orderTop = wt ((2 * d : ℕ) : ℤ) :=
      orderTop_single_wt (one_ne_zero : (1 : ZMod p) ≠ 0)
    have hu_y2_ord : (u * y * y).orderTop = wt 0 := by
      rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, hu_ord,
        orderTop_eq_wt_order hy, hord, ← wt_add, ← wt_add]
      congr 1; omega
    have hu_y2_O : -(u * y) * y ∈ O_sub p := by
      change wt 0 ≤ (-(u * y) * y).orderTop
      rw [neg_mul, HahnSeries.orderTop_neg, hu_y2_ord]
    have hlead_ne : (-(u * y) * y).coeff 0 ≠ 0 := by
      have hne : -(u * y) * y ≠ 0 := by
        intro hz
        have h0 : (-(u * y) * y).orderTop = ⊤ := by rw [hz, HahnSeries.orderTop_zero]
        rw [neg_mul, HahnSeries.orderTop_neg, hu_y2_ord] at h0
        exact wt_ne_top 0 h0
      have hord0 : (-(u * y) * y).order = 0 :=
        (order_eq_of_orderTop_eq_wt (by rw [neg_mul, HahnSeries.orderTop_neg, hu_y2_ord])).2
      rw [← hord0]
      exact coeff_order_ne_zero' hne
    set c₀ : ZMod p := (-(u * y) * y).coeff 0
    have hsub_m : -(u * y) * y - HahnSeries.C c₀ ∈ m_ideal p 1 := by
      rw [mem_m_ideal_iff_coeff_lt_zero]
      intro n hn
      have hn' : n < 0 ∨ n = 0 := by omega
      rcases hn' with hneg | rfl
      · rw [HahnSeries.coeff_sub, (mem_O_sub_iff_coeff_neg_zero _).mp hu_y2_O n hneg,
          coeff_C_eq, ite_eq_right_iff.mpr (fun h => absurd h (ne_of_lt hneg)), sub_zero]
      · rw [HahnSeries.coeff_sub, coeff_C_eq, ite_eq_left_iff.mpr (fun h => absurd rfl h), sub_self]
    have hlin_as : ASZero p (HahnSeries.C c₀ + HahnSeries.C k * y) := by
      have hrew : HahnSeries.C c₀ + HahnSeries.C k * y =
          (-(u * y) * y + 0 + HahnSeries.C k * y) - (-(u * y) * y - HahnSeries.C c₀) := by ring
      rw [hrew]; exact asZero_sub hk (asZero_of_mem_m hsub_m)
    have hk_ne : k ≠ 0 := by
      intro hk0; subst hk0
      simp only [map_zero, zero_mul, add_zero] at hlin_as
      have h0 := coeff_zero_eq_zero_of_asZero_of_mem_O (C_mem_O_sub c₀) hlin_as
      rw [coeff_C_eq] at h0; simp at h0
      exact hlead_ne h0
    refine ⟨-(k⁻¹ * c₀), neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hk_ne) hlead_ne), ?_⟩
    have hmul := asZero_C_mul k⁻¹ hlin_as
    have hrew : y - HahnSeries.C (-(k⁻¹ * c₀)) = HahnSeries.C k⁻¹ * (HahnSeries.C c₀ + HahnSeries.C k * y) := by
      rw [mul_add, ← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel₀ hk_ne, map_one, one_mul,
        map_neg, sub_neg_eq_add, add_comm]
    rw [ASEq, hrew]; exact hmul
  · rintro ⟨c, hc, hyc⟩ u hu
    refine ⟨m_ideal_mono (by omega) hu, ?_⟩
    have huy_m : u * y ∈ m_ideal p d := by
      change wt (d : ℤ) ≤ (u * y).orderTop
      exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hu hyo)
    have hmargin : 1 ≤ (p : ℤ) * (d : ℤ) - (d : ℤ) := by nlinarith
    rw [heis_small_fst_linearize hd huy_m hyo hmargin]
    have hu_y2_O : -(u * y) * y ∈ O_sub p := by
      change wt 0 ≤ (-(u * y) * y).orderTop
      rw [neg_mul, HahnSeries.orderTop_neg]
      exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul huy_m hyo)
    set c₀ : ZMod p := (-(u * y) * y).coeff 0
    have hsub_m : -(u * y) * y - HahnSeries.C c₀ ∈ m_ideal p 1 := by
      rw [mem_m_ideal_iff_coeff_lt_zero]
      intro n hn
      have hn' : n < 0 ∨ n = 0 := by omega
      rcases hn' with hneg | rfl
      · rw [HahnSeries.coeff_sub, (mem_O_sub_iff_coeff_neg_zero _).mp hu_y2_O n hneg,
          coeff_C_eq, ite_eq_right_iff.mpr (fun h => absurd h (ne_of_lt hneg)), sub_zero]
      · rw [HahnSeries.coeff_sub, coeff_C_eq, ite_eq_left_iff.mpr (fun h => absurd rfl h), sub_self]
    refine ⟨-(c₀ * c⁻¹), ?_⟩
    have h1 : ASZero p (HahnSeries.C (-(c₀ * c⁻¹)) * (y - HahnSeries.C c)) := asZero_C_mul _ hyc
    have hrew : -(u * y) * y + 0 + HahnSeries.C (-(c₀ * c⁻¹)) * y =
        (-(u * y) * y - HahnSeries.C c₀) + HahnSeries.C (-(c₀ * c⁻¹)) * (y - HahnSeries.C c) := by
      have hcc : (-(c₀ * c⁻¹)) * c = -c₀ := by rw [neg_mul, mul_assoc, inv_mul_cancel₀ hc, mul_one]
      rw [mul_sub, ← map_mul, hcc, map_neg HahnSeries.C c₀]; ring
    rw [hrew]; exact asZero_add (asZero_of_mem_m hsub_m) h1

/-- **Failure of Lift-Invariance on `K / 𝒪` (`RHeis1_not_lift_invariant_p2`):**
At `p = 2, d = 2`, `t^{-2} + 1` and `t^{-2}` differ by `1 ∈ 𝒪`, yet
`t^3 ∈ RHeis1 2 (t^{-2} + 1)` while `t^3 ∉ RHeis1 2 (t^{-2})`! -/
theorem RHeis1_not_lift_invariant_p2 :
    ∃ y : K 2, RHeis1 2 (y + 1) ≠ RHeis1 2 y := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h2zero : (2 : K 2) = 0 := CharP.cast_eq_zero (K 2) 2
  have hchar2 : ∀ a : K 2, -a = a := fun a => by linear_combination -a * h2zero
  have hself : ∀ a : K 2, a + a = 0 := fun a => by linear_combination a * h2zero
  set y : K 2 := HahnSeries.single (-2) 1
  set u : K 2 := HahnSeries.single 3 1
  refine ⟨y, fun heq => ?_⟩
  have hy_ord : y.orderTop = wt (-2) := orderTop_single_wt (one_ne_zero : (1 : ZMod 2) ≠ 0)
  have hu_ord : u.orderTop = wt 3 := orderTop_single_wt (one_ne_zero : (1 : ZMod 2) ≠ 0)
  have hu_m1 : u ∈ m_ideal 2 1 := by change wt 1 ≤ u.orderTop; rw [hu_ord, wt_le_wt]; omega
  have huy : u * y = HahnSeries.single 1 1 := by
    dsimp only [u, y]; rw [HahnSeries.single_mul_single, one_mul]; congr 1
  have h2y : HahnSeries.single 2 (1 : ZMod 2) * y = 1 := by
    dsimp only [y]; rw [HahnSeries.single_mul_single, one_mul]; norm_num
  have h1y : HahnSeries.single 1 (1 : ZMod 2) * y = HahnSeries.single (-1) 1 := by
    dsimp only [y]; rw [HahnSeries.single_mul_single, one_mul]; congr 1
  have hwp1 : wp 2 (HahnSeries.single (-1) (1 : ZMod 2)) = y + HahnSeries.single (-1) 1 := by
    dsimp [wp, y]
    have hsq : (HahnSeries.single (-1) (1 : ZMod 2)) ^ 2 = HahnSeries.single (-2) 1 := by
      rw [sq, HahnSeries.single_mul_single]; norm_num
    rw [hsq, sub_eq_add_neg, hchar2]
  have hu_not_y : u ∉ RHeis1 2 y := by
    rintro ⟨_, huH⟩
    have huy_m : u * y ∈ m_ideal 2 1 := by
      change wt 1 ≤ (u * y).orderTop; rw [huy, orderTop_single_wt (one_ne_zero : (1 : ZMod 2) ≠ 0)]
    obtain ⟨z₁, hz₁, hz₁m⟩ := exists_wp_root_of_mem_m (n := 1) le_rfl huy_m
    have hz₁_id : z₁ = z₁ ^ 4 + HahnSeries.single 2 1 + HahnSeries.single 1 1 := by
      have h1 : z₁ = z₁ ^ 2 + HahnSeries.single 1 1 := by
        have hw : z₁ ^ 2 - z₁ = HahnSeries.single 1 1 := hz₁.trans huy
        linear_combination -hw - HahnSeries.single 1 (1 : ZMod 2) * h2zero
      have hsq : (HahnSeries.single (1 : ℤ) (1 : ZMod 2)) ^ 2 = HahnSeries.single 2 1 := by
        rw [sq, HahnSeries.single_mul_single]; norm_num
      have hpow2 : z₁ ^ 2 = z₁ ^ 4 + HahnSeries.single 2 1 := by
        have : CharP (K 2) 2 := charP_Kp 2
        conv_lhs => rw [h1]
        rw [add_pow_char, ← pow_mul]
        change z₁ ^ 4 + (HahnSeries.single (1 : ℤ) (1 : ZMod 2)) ^ 2 = _
        rw [hsq]
      linear_combination h1 + hpow2
    have hz14y_m : z₁ ^ 4 * y ∈ m_ideal 2 1 := by
      change wt 1 ≤ (z₁ ^ 4 * y).orderTop
      have h4 : wt 4 ≤ (z₁ ^ 4).orderTop := by simpa using wt_le_orderTop_pow 4 (show wt 1 ≤ z₁.orderTop from hz₁m)
      exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul h4 hy_ord.ge)
    have hprod_eq : z₁ * y = z₁ ^ 4 * y + 1 + HahnSeries.single (-1) 1 := by
      conv_lhs => rw [hz₁_id]
      rw [add_mul, add_mul, h2y, h1y]
    rw [heis_iff_exists_zmod hz₁] at huH
    obtain ⟨k, hk⟩ := huH
    rw [add_mul, add_zero, hprod_eq] at hk
    have hk' : ASZero 2 (1 + HahnSeries.single (-1) 1 + HahnSeries.C k * y) := by
      have hrew : (1 : K 2) + HahnSeries.single (-1) 1 + HahnSeries.C k * y =
          (z₁ ^ 4 * y + 1 + HahnSeries.single (-1) 1 + HahnSeries.C k * y) - z₁ ^ 4 * y := by ring
      rw [hrew]; exact asZero_sub hk (asZero_of_mem_m hz14y_m)
    fin_cases k
    · change ASZero 2 (1 + HahnSeries.single (-1) 1 + HahnSeries.C (0 : ZMod 2) * y) at hk'
      rw [map_zero, zero_mul, add_zero] at hk'
      have h1o : (1 : K 2).orderTop = wt 0 := HahnSeries.orderTop_one
      have hm1o : (HahnSeries.single (-1) (1 : ZMod 2)).orderTop = wt (-1) :=
        orderTop_single_wt one_ne_zero
      have hord : ((1 : K 2) + HahnSeries.single (-1) 1).orderTop = wt (-1) := by
        rw [add_comm]; exact orderTop_add_eq_wt_of_lt hm1o (by rw [h1o, wt_le_wt]; omega)
      have hne : (1 : K 2) + HahnSeries.single (-1) 1 ≠ 0 := (order_eq_of_orderTop_eq_wt hord).1
      exact not_asZero_of_order_neg_not_dvd hne
        (by rw [(order_eq_of_orderTop_eq_wt hord).2]; omega)
        (by rw [(order_eq_of_orderTop_eq_wt hord).2]; decide) hk'
    · change ASZero 2 (1 + HahnSeries.single (-1) 1 + HahnSeries.C (1 : ZMod 2) * y) at hk'
      rw [HahnSeries.C.map_one, one_mul] at hk'
      have h1as : ASZero 2 (1 : K 2) := by
        have hrew : (1 : K 2) = (1 + HahnSeries.single (-1) 1 + y) - wp 2 (HahnSeries.single (-1) 1) := by
          rw [hwp1]; ring
        rw [hrew]; exact asZero_sub hk' ⟨_, rfl⟩
      have h0 := coeff_zero_eq_zero_of_asZero_of_mem_O (C_mem_O_sub 1) h1as
      simp at h0
  have hu_in_y1 : u ∈ RHeis1 2 (y + 1) := by
    refine ⟨hu_m1, ?_⟩
    have huy1 : u * (y + 1) = HahnSeries.single 1 1 + HahnSeries.single 3 1 := by
      rw [mul_add, huy, mul_one]
    have huy1_m : u * (y + 1) ∈ m_ideal 2 1 := by
      rw [huy1]; exact add_mem_m_ideal
        (by change wt 1 ≤ _; rw [orderTop_single_wt (one_ne_zero : (1 : ZMod 2) ≠ 0)])
        (by change wt 1 ≤ _; rw [orderTop_single_wt (one_ne_zero : (1 : ZMod 2) ≠ 0), wt_le_wt]; omega)
    obtain ⟨z₁, hz₁, hz₁m⟩ := exists_wp_root_of_mem_m (n := 1) le_rfl huy1_m
    rw [heis_iff_exists_zmod hz₁]
    refine ⟨1, ?_⟩
    have hz₁_id : z₁ = z₁ ^ 2 + (HahnSeries.single 1 1 + HahnSeries.single 3 1) := by
      have hw : z₁ ^ 2 - z₁ = HahnSeries.single 1 1 + HahnSeries.single 3 1 := hz₁.trans huy1
      linear_combination -hw - (HahnSeries.single 1 (1 : ZMod 2) + HahnSeries.single 3 1) * h2zero
    have hpow2 : z₁ ^ 2 = z₁ ^ 4 + HahnSeries.single 2 1 + HahnSeries.single 6 1 := by
      have : CharP (K 2) 2 := charP_Kp 2
      conv_lhs => rw [hz₁_id]
      rw [add_pow_char, add_pow_char, ← pow_mul]
      have hsq1 : (HahnSeries.single (1 : ℤ) (1 : ZMod 2)) ^ 2 = HahnSeries.single 2 1 := by
        rw [sq, HahnSeries.single_mul_single]; norm_num
      have hsq3 : (HahnSeries.single (3 : ℤ) (1 : ZMod 2)) ^ 2 = HahnSeries.single 6 1 := by
        rw [sq, HahnSeries.single_mul_single]; norm_num
      change z₁ ^ 4 + ((HahnSeries.single (1 : ℤ) (1 : ZMod 2)) ^ 2 +
        (HahnSeries.single (3 : ℤ) (1 : ZMod 2)) ^ 2) = _
      rw [hsq1, hsq3]; ring
    have htail_m : (z₁ ^ 4 + HahnSeries.single 6 1 + HahnSeries.single 3 1) * y + z₁ ∈ m_ideal 2 1 := by
      refine add_mem_m_ideal ?_ hz₁m
      change wt 1 ≤ _
      have hz4 : wt 4 ≤ (z₁ ^ 4).orderTop := by simpa using wt_le_orderTop_pow 4 (show wt 1 ≤ z₁.orderTop from hz₁m)
      have h3 : wt 3 ≤ (z₁ ^ 4 + HahnSeries.single 6 1 + HahnSeries.single 3 1).orderTop := by
        refine wt_le_orderTop_add_same (wt_le_orderTop_add_same ?_ ?_) ?_
        · exact (wt_le_wt.mpr (by omega)).trans hz4
        · rw [orderTop_single_wt (one_ne_zero : (1 : ZMod 2) ≠ 0), wt_le_wt]; omega
        · rw [orderTop_single_wt (one_ne_zero : (1 : ZMod 2) ≠ 0)]
      exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul h3 hy_ord.ge)
    have hrew : (z₁ + HahnSeries.C 1) * (y + 1) + 0 =
        wp 2 (HahnSeries.single (-1) 1) + ((z₁ ^ 4 + HahnSeries.single 6 1 + HahnSeries.single 3 1) * y + z₁) := by
      rw [HahnSeries.C.map_one, add_zero, hwp1]
      have hz_full : z₁ = z₁ ^ 4 + HahnSeries.single 2 1 + HahnSeries.single 6 1 +
          HahnSeries.single 1 1 + HahnSeries.single 3 1 := by linear_combination hz₁_id + hpow2
      have hprod : z₁ * y = (z₁ ^ 4 + HahnSeries.single 6 1 + HahnSeries.single 3 1) * y +
          1 + HahnSeries.single (-1) 1 := by
        conv_lhs => rw [hz_full]
        rw [add_mul, add_mul, add_mul, add_mul, h2y, h1y]; ring
      linear_combination hprod + h2zero
    rw [hrew]; exact asZero_add ⟨_, rfl⟩ (asZero_of_mem_m htail_m)
  rw [heq] at hu_in_y1
  exact hu_not_y hu_in_y1

/-- **Sharp Break of Same-Depth Unit-Orbit Rigidity at `p = 3` (`RHeis1_breaks_same_depth_stab_p3`):**
In sharp contrast with BOTH `W_1` (`Stab_R_eq_of_same_depth`) and `W_2` (`Stab_R2_eq_of_same_depth`),
the non-abelian Heisenberg stabilizer `Stab 3 (RHeis1 3 y)` is **NOT** a function of pole depth!
At `d = 3`, `y₁ = t^{-3}` and its unit twist `y₂ = (1 + t) * t^{-3} = t^{-3} + t^{-2}` have the
exact same pole depth `3`, yet `t^2 ∈ Stab 3 (RHeis1 3 y₁)` while `t^2 ∉ Stab 3 (RHeis1 3 y₂)`! -/
theorem RHeis1_breaks_same_depth_stab_p3 :
    let y₁ : K 3 := HahnSeries.single (-3) 1
    let y₂ : K 3 := (1 + HahnSeries.single 1 1) * HahnSeries.single (-3) 1
    y₁.orderTop = wt (-3) ∧ y₂.orderTop = wt (-3) ∧
      HahnSeries.single 2 1 ∈ Stab 3 (RHeis1 3 y₁) ∧
      HahnSeries.single 2 1 ∉ Stab 3 (RHeis1 3 y₂) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  dsimp only
  set y₁ : K 3 := HahnSeries.single (-3) 1
  set y₂ : K 3 := (1 + HahnSeries.single 1 1) * HahnSeries.single (-3) 1
  have hy₁_o : y₁.orderTop = wt (-3) := orderTop_single_wt (one_ne_zero : (1 : ZMod 3) ≠ 0)
  have hy₁_ne : y₁ ≠ 0 := by intro hz; rw [hz, HahnSeries.orderTop_zero] at hy₁_o; exact wt_ne_top (-3) hy₁_o.symm
  have hunit_o : ((1 : K 3) + HahnSeries.single 1 1).orderTop = wt 0 := by
    apply orderTop_add_eq_wt_of_lt HahnSeries.orderTop_one
    rw [orderTop_single_wt (one_ne_zero : (1 : ZMod 3) ≠ 0), wt_le_wt]; omega
  have hy₂_o : y₂.orderTop = wt (-3) := by
    dsimp only [y₂]; rw [HahnSeries.orderTop_mul, hunit_o, hy₁_o, ← wt_add]; rfl
  have hy₂_ne : y₂ ≠ 0 := (order_eq_of_orderTop_eq_wt hy₂_o).1
  have hy₂_exp : y₂ = HahnSeries.single (-3) 1 + HahnSeries.single (-2) 1 := by
    dsimp only [y₂]; rw [add_mul, one_mul, HahnSeries.single_mul_single, one_mul]; congr 1
  have ht2_O : (HahnSeries.single 2 (1 : ZMod 3)) ∈ O_sub 3 := by
    change wt 0 ≤ _; rw [orderTop_single_wt (one_ne_zero : (1 : ZMod 3) ≠ 0), wt_le_wt]; omega
  refine ⟨hy₁_o, hy₂_o, ?_, ?_⟩
  · -- Part 1: `t^2 ∈ Stab 3 (RHeis1 3 y₁)`!
    refine ⟨ht2_O, fun u hu => ?_⟩
    have hu_m5 : u ∈ m_ideal 3 5 := by
      have huR : u ∈ R 3 y₁ := RHeis1_subset_R y₁ hu
      have hu_m4 : u ∈ m_ideal 3 4 := by
        by_contra hnot
        have hu_ne : u ≠ 0 := fun hz => hnot (hz ▸ zero_mem_m_ideal 4)
        have hu_ord : u.order ≤ 3 := by
          change ¬ wt 4 ≤ u.orderTop at hnot
          rw [orderTop_eq_wt_order hu_ne, wt_le_wt] at hnot; omega
        have hu_ge1 : 1 ≤ u.order := by
          have h1 : wt 1 ≤ u.orderTop := hu.1
          rwa [orderTop_eq_wt_order hu_ne, wt_le_wt] at h1
        have huy_o : (u * y₁).orderTop = wt (u.order - 3) := by
          rw [HahnSeries.orderTop_mul, orderTop_eq_wt_order hu_ne, hy₁_o, ← wt_add]; rfl
        have huy_ne : u * y₁ ≠ 0 := mul_ne_zero hu_ne hy₁_ne
        have huy_ord : (u * y₁).order = u.order - 3 := (order_eq_of_orderTop_eq_wt huy_o).2
        by_cases hu3 : u.order = 3
        · have huyO : u * y₁ ∈ O_sub 3 := by change wt 0 ≤ _; rw [huy_o, hu3, wt_le_wt]; omega
          have h0 := coeff_zero_eq_zero_of_asZero_of_mem_O huyO huR.2
          have hord0 : (u * y₁).order = 0 := by rw [huy_ord, hu3]; omega
          rw [← hord0] at h0; exact coeff_order_ne_zero' huy_ne h0
        · exact not_asZero_of_order_neg_not_dvd huy_ne (by omega)
            (by rw [huy_ord]; omega) huR.2
      by_contra hnot5
      have hu_ne : u ≠ 0 := fun hz => hnot5 (hz ▸ zero_mem_m_ideal 5)
      have hu_ord : u.order = 4 := by
        have h4 : wt 4 ≤ u.orderTop := hu_m4
        rw [orderTop_eq_wt_order hu_ne, wt_le_wt] at h4
        change ¬ wt 5 ≤ u.orderTop at hnot5
        rw [orderTop_eq_wt_order hu_ne, wt_le_wt] at hnot5; omega
      have huy_m1 : u * y₁ ∈ m_ideal 3 1 := by
        change wt 1 ≤ (u * y₁).orderTop
        exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hu_m4 hy₁_o.ge)
      obtain ⟨z₁, hz₁, hz₁m⟩ := exists_wp_root_of_mem_m (n := 1) le_rfl huy_m1
      have hz_id : z₁ = z₁ ^ 3 - u * y₁ := by have h := hz₁; dsimp [wp] at h; linear_combination -h
      have hz13y_O : z₁ ^ 3 * y₁ ∈ O_sub 3 := by
        change wt 0 ≤ (z₁ ^ 3 * y₁).orderTop
        have h3 : wt 3 ≤ (z₁ ^ 3).orderTop := by simpa using wt_le_orderTop_pow 3 (show wt 1 ≤ z₁.orderTop from hz₁m)
        exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul h3 hy₁_o.ge)
      have hu_y1_sq_ord : (-(u * y₁) * y₁).orderTop = wt (-2) := by
        rw [neg_mul, HahnSeries.orderTop_neg, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul,
          orderTop_eq_wt_order hu_ne, hu_ord, hy₁_o, ← wt_add, ← wt_add]; rfl
      obtain ⟨k, hk⟩ := (heis_iff_exists_zmod hz₁).mp hu.2
      have hwp_t1 : wp 3 (HahnSeries.single (-1) (1 : ZMod 3)) = y₁ - HahnSeries.single (-1) 1 := by
        dsimp [wp, y₁]
        have h3 : (HahnSeries.single (-1) (1 : ZMod 3)) ^ 3 = HahnSeries.single (-3) 1 := by
          rw [pow_succ, sq, HahnSeries.single_mul_single, HahnSeries.single_mul_single]; norm_num
        rw [h3]
      have hk' : ASZero 3 (-(u * y₁) * y₁ + (z₁ ^ 3 * y₁ + HahnSeries.C k * HahnSeries.single (-1) 1)) := by
        have hrew : -(u * y₁) * y₁ + (z₁ ^ 3 * y₁ + HahnSeries.C k * HahnSeries.single (-1) 1) =
            ((z₁ + HahnSeries.C k) * y₁ + 0) - HahnSeries.C k * wp 3 (HahnSeries.single (-1) 1) := by
          rw [hwp_t1]; linear_combination -y₁ * hz_id
        rw [hrew]; exact asZero_sub hk (asZero_C_mul k ⟨_, rfl⟩)
      have hrest_ge : wt (-1) ≤ (z₁ ^ 3 * y₁ + HahnSeries.C k * HahnSeries.single (-1) 1).orderTop := by
        refine wt_le_orderTop_add_same ((wt_le_wt.mpr (by omega)).trans hz13y_O) ?_
        have h1 : wt (-1) ≤ (HahnSeries.single (-1) (1 : ZMod 3)).orderTop := by
          rw [orderTop_single_wt (one_ne_zero : (1 : ZMod 3) ≠ 0)]
        exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul (C_mem_O_sub k) h1)
      have htot_ord : (-(u * y₁) * y₁ + (z₁ ^ 3 * y₁ + HahnSeries.C k * HahnSeries.single (-1) 1)).orderTop = wt (-2) :=
        orderTop_add_eq_wt_of_lt hu_y1_sq_ord ((wt_le_wt.mpr (by omega)).trans hrest_ge)
      have htot_ne : -(u * y₁) * y₁ + (z₁ ^ 3 * y₁ + HahnSeries.C k * HahnSeries.single (-1) 1) ≠ 0 :=
        (order_eq_of_orderTop_eq_wt htot_ord).1
      exact not_asZero_of_order_neg_not_dvd htot_ne
        (by rw [(order_eq_of_orderTop_eq_wt htot_ord).2]; omega)
        (by rw [(order_eq_of_orderTop_eq_wt htot_ord).2]; decide) hk'
    have hmul_m7 : HahnSeries.single 2 1 * u ∈ m_ideal 3 (2 * 3 + 1) := by
      change wt ((2 * 3 + 1 : ℕ) : ℤ) ≤ _
      have h2 : wt 2 ≤ (HahnSeries.single 2 (1 : ZMod 3)).orderTop := by
        rw [orderTop_single_wt (one_ne_zero : (1 : ZMod 3) ≠ 0)]
      exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul h2 hu_m5)
    exact m_pow_subset_RHeis1 hy₁_ne (order_eq_of_orderTop_eq_wt hy₁_o).2 hmul_m7
  · -- Part 2: `t^2 ∉ Stab 3 (RHeis1 3 y₂)`! Witness `u := t^4 - t^5 ∈ RHeis1 3 y₂`!
    intro hstab
    set u : K 3 := HahnSeries.single 4 1 - HahnSeries.single 5 1
    have hu_m4 : u ∈ m_ideal 3 4 := sub_mem_m_ideal
      (by change wt 4 ≤ _; rw [orderTop_single_wt (one_ne_zero : (1 : ZMod 3) ≠ 0)])
      (by change wt 4 ≤ _; rw [orderTop_single_wt (one_ne_zero : (1 : ZMod 3) ≠ 0), wt_le_wt]; omega)
    have huy₂ : u * y₂ = HahnSeries.single 1 1 - HahnSeries.single 3 1 := by
      dsimp only [u]; rw [hy₂_exp]
      have hm : ∀ (a b : ℤ), HahnSeries.single a (1 : ZMod 3) * HahnSeries.single b 1 =
          HahnSeries.single (a + b) 1 := fun a b => by rw [HahnSeries.single_mul_single, one_mul]
      rw [sub_mul, mul_add, mul_add, hm, hm, hm, hm]; norm_num; ring
    have huy₂_m1 : u * y₂ ∈ m_ideal 3 1 := by
      rw [huy₂]; exact sub_mem_m_ideal
        (by change wt 1 ≤ _; rw [orderTop_single_wt (one_ne_zero : (1 : ZMod 3) ≠ 0)])
        (by change wt 1 ≤ _; rw [orderTop_single_wt (one_ne_zero : (1 : ZMod 3) ≠ 0), wt_le_wt]; omega)
    have hu_in : u ∈ RHeis1 3 y₂ := by
      refine ⟨m_ideal_mono (by omega) hu_m4, ?_⟩
      obtain ⟨z₁, hz₁, hz₁m⟩ := exists_wp_root_of_mem_m (n := 1) le_rfl huy₂_m1
      rw [heis_iff_exists_zmod hz₁]
      refine ⟨1, ?_⟩
      have hz_id : z₁ = z₁ ^ 3 - (HahnSeries.single 1 1 - HahnSeries.single 3 1) := by
        have h := hz₁.trans huy₂; dsimp [wp] at h; linear_combination -h
      have hcube : z₁ ^ 3 + HahnSeries.single 3 1 ∈ m_ideal 3 4 := by
        have hz3 : wt 3 ≤ (z₁ ^ 3).orderTop := by simpa using wt_le_orderTop_pow 3 (show wt 1 ≤ z₁.orderTop from hz₁m)
        have hz_plus_t : z₁ + HahnSeries.single 1 1 ∈ m_ideal 3 3 := by
          have hrew : z₁ + HahnSeries.single 1 1 = z₁ ^ 3 + HahnSeries.single 3 1 := by
            linear_combination hz_id
          rw [hrew]; refine add_mem_m_ideal ?_ ?_
          · exact (wt_le_wt.mpr (by omega)).trans hz3
          · change wt 3 ≤ _; rw [orderTop_single_wt (one_ne_zero : (1 : ZMod 3) ≠ 0)]
        have : CharP (K 3) 3 := charP_Kp 3
        have hpow : (z₁ + HahnSeries.single 1 1) ^ 3 = z₁ ^ 3 + HahnSeries.single 3 1 := by
          rw [add_pow_char]
          have h3 : (HahnSeries.single (1 : ℤ) (1 : ZMod 3)) ^ 3 = HahnSeries.single 3 1 := by
            rw [pow_succ, sq, HahnSeries.single_mul_single, HahnSeries.single_mul_single]; norm_num
          change z₁ ^ 3 + (HahnSeries.single (1 : ℤ) (1 : ZMod 3)) ^ 3 = _
          rw [h3]
        have h9 := wt_le_orderTop_pow 3 (show wt 3 ≤ (z₁ + HahnSeries.single 1 1).orderTop from hz_plus_t)
        rw [← hpow]
        exact (wt_le_wt.mpr (by norm_num)).trans h9
      have hwp_t1 : wp 3 (HahnSeries.single (-1) (1 : ZMod 3)) =
          HahnSeries.single (-3) 1 - HahnSeries.single (-1) 1 := by
        dsimp [wp]
        have h3 : (HahnSeries.single (-1) (1 : ZMod 3)) ^ 3 = HahnSeries.single (-3) 1 := by
          rw [pow_succ, sq, HahnSeries.single_mul_single, HahnSeries.single_mul_single]; norm_num
        rw [h3]
      have hrew : (z₁ + HahnSeries.C 1) * y₂ + 0 =
          wp 3 (HahnSeries.single (-1) 1) + (z₁ ^ 3 + HahnSeries.single 3 1) * y₂ := by
        rw [HahnSeries.C.map_one, add_zero, hwp_t1]
        have hz2 : z₁ + 1 = 1 - HahnSeries.single 1 1 + (z₁ ^ 3 + HahnSeries.single 3 1) := by
          linear_combination hz_id
        rw [hz2, add_mul, sub_mul, one_mul, hy₂_exp, mul_add]
        have hm1 : HahnSeries.single 1 (1 : ZMod 3) * HahnSeries.single (-3) 1 = HahnSeries.single (-2) 1 := by
          rw [HahnSeries.single_mul_single, one_mul]; congr 1
        have hm2 : HahnSeries.single 1 (1 : ZMod 3) * HahnSeries.single (-2) 1 = HahnSeries.single (-1) 1 := by
          rw [HahnSeries.single_mul_single, one_mul]; congr 1
        rw [hm1, hm2]; ring
      rw [hrew]
      exact asZero_add ⟨_, rfl⟩ (asZero_of_mem_m (by
        change wt 1 ≤ _
        exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hcube hy₂_o.ge)))
    have ht2u_in : HahnSeries.single 2 1 * u ∈ RHeis1 3 y₂ := hstab.2 u hu_in
    have ht2u_eq : HahnSeries.single 2 1 * u = HahnSeries.single 6 1 - HahnSeries.single 7 1 := by
      dsimp only [u]; rw [mul_sub, HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul]
      norm_num
    have ht7_in : HahnSeries.single 7 (1 : ZMod 3) ∈ RHeis1 3 y₂ :=
      m_pow_subset_RHeis1 hy₂_ne (order_eq_of_orderTop_eq_wt hy₂_o).2 (by
        change wt ((2 * 3 + 1 : ℕ) : ℤ) ≤ _; rw [orderTop_single_wt (one_ne_zero : (1 : ZMod 3) ≠ 0)]; norm_num)
    have ht6_in : HahnSeries.single 6 (1 : ZMod 3) ∈ RHeis1 3 y₂ := by
      have hrew : HahnSeries.single 6 (1 : ZMod 3) = HahnSeries.single 2 1 * u + HahnSeries.single 7 1 := by
        rw [ht2u_eq]; ring
      rw [hrew]; exact add_mem_RHeis1 ht2u_in ht7_in
    have hm6_sub : m_ideal 3 6 ⊆ RHeis1 3 y₂ := by
      intro w hw
      set c6 : ZMod 3 := w.coeff 6
      have hrem : w - HahnSeries.C c6 * HahnSeries.single 6 1 ∈ m_ideal 3 (2 * 3 + 1) := by
        rw [mem_m_ideal_iff_coeff_lt_zero]
        intro n hn
        have hn' : n < 6 ∨ n = 6 := by omega
        rcases hn' with hlt | rfl
        · rw [HahnSeries.coeff_sub, (mem_m_ideal_iff_coeff_lt_zero 6 w).mp hw n hlt,
            C_mul_single, HahnSeries.coeff_single]
          simp [ne_of_lt hlt]
        · rw [HahnSeries.coeff_sub, C_mul_single, HahnSeries.coeff_single]
          simp [c6]
      have hrew : w = HahnSeries.C c6 * HahnSeries.single 6 1 + (w - HahnSeries.C c6 * HahnSeries.single 6 1) := by ring
      rw [hrew]
      exact add_mem_RHeis1 (C_mul_mem_RHeis1 c6 ht6_in)
        (m_pow_subset_RHeis1 hy₂_ne (order_eq_of_orderTop_eq_wt hy₂_o).2 hrem)
    obtain ⟨c, _, hy₂c⟩ := (m_pow_2d_subset_RHeis1_iff (d := 3) (by omega) hy₂_ne
      (order_eq_of_orderTop_eq_wt hy₂_o).2).mp hm6_sub
    have hwp_t1 : wp 3 (HahnSeries.single (-1) (1 : ZMod 3)) =
        HahnSeries.single (-3) 1 - HahnSeries.single (-1) 1 := by
      dsimp [wp]
      have h3 : (HahnSeries.single (-1) (1 : ZMod 3)) ^ 3 = HahnSeries.single (-3) 1 := by
        rw [pow_succ, sq, HahnSeries.single_mul_single, HahnSeries.single_mul_single]; norm_num
      rw [h3]
    have has0 : ASZero 3 (HahnSeries.single (-2) 1 + HahnSeries.single (-1) 1 - HahnSeries.C c) := by
      have hrew : HahnSeries.single (-2) (1 : ZMod 3) + HahnSeries.single (-1) 1 - HahnSeries.C c =
          (y₂ - HahnSeries.C c) - wp 3 (HahnSeries.single (-1) 1) := by rw [hy₂_exp, hwp_t1]; ring
      rw [hrew]; exact asZero_sub hy₂c ⟨_, rfl⟩
    have hrest_ge : wt (-1) ≤ (HahnSeries.single (-1) (1 : ZMod 3) - HahnSeries.C c).orderTop :=
      wt_le_orderTop_sub_same (by rw [orderTop_single_wt (one_ne_zero : (1 : ZMod 3) ≠ 0)])
        ((wt_le_wt.mpr (by omega)).trans (C_mem_O_sub c))
    have htot_o : (HahnSeries.single (-2) (1 : ZMod 3) + (HahnSeries.single (-1) 1 - HahnSeries.C c)).orderTop = wt (-2) :=
      orderTop_add_eq_wt_of_lt (orderTop_single_wt (one_ne_zero : (1 : ZMod 3) ≠ 0))
        ((wt_le_wt.mpr (by omega)).trans hrest_ge)
    rw [add_sub_assoc] at has0
    have hne : HahnSeries.single (-2) (1 : ZMod 3) + (HahnSeries.single (-1) 1 - HahnSeries.C c) ≠ 0 :=
      (order_eq_of_orderTop_eq_wt htot_o).1
    exact not_asZero_of_order_neg_not_dvd hne (by rw [(order_eq_of_orderTop_eq_wt htot_o).2]; omega)
      (by rw [(order_eq_of_orderTop_eq_wt htot_o).2]; decide) has0

/-- **Sharp Break of Same-Depth Unit-Orbit Rigidity at `p = 2` (`RHeis1_breaks_same_depth_stab_p2`):**
At `p = 2, d = 4`, `y₁ = t^{-4}` and `y₂ = (1 + t) * t^{-4} = t^{-4} + t^{-3}` have the exact same
pole depth `4`, yet `t^3 ∈ Stab 2 (RHeis1 2 y₁)` while `t^3 ∉ Stab 2 (RHeis1 2 y₂)`! -/
theorem RHeis1_breaks_same_depth_stab_p2 :
    let y₁ : K 2 := HahnSeries.single (-4) 1
    let y₂ : K 2 := (1 + HahnSeries.single 1 1) * HahnSeries.single (-4) 1
    y₁.orderTop = wt (-4) ∧ y₂.orderTop = wt (-4) ∧
      HahnSeries.single 3 1 ∈ Stab 2 (RHeis1 2 y₁) ∧
      HahnSeries.single 3 1 ∉ Stab 2 (RHeis1 2 y₂) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  dsimp only
  have h2zero : (2 : K 2) = 0 := CharP.cast_eq_zero (K 2) 2
  have hchar2 : ∀ a : K 2, -a = a := fun a => by linear_combination -a * h2zero
  set y₁ : K 2 := HahnSeries.single (-4) 1
  set y₂ : K 2 := (1 + HahnSeries.single 1 1) * HahnSeries.single (-4) 1
  have hm : ∀ (a b : ℤ), HahnSeries.single a (1 : ZMod 2) * HahnSeries.single b 1 =
      HahnSeries.single (a + b) 1 := fun a b => by rw [HahnSeries.single_mul_single, one_mul]
  have hsq : ∀ (a : ℤ), (HahnSeries.single a (1 : ZMod 2)) ^ 2 = HahnSeries.single (2 * a) 1 := fun a => by
    rw [sq, hm, show a + a = 2 * a by ring]
  have hy₁_o : y₁.orderTop = wt (-4) := orderTop_single_wt (one_ne_zero : (1 : ZMod 2) ≠ 0)
  have hy₁_ne : y₁ ≠ 0 := (order_eq_of_orderTop_eq_wt hy₁_o).1
  have hunit_o : ((1 : K 2) + HahnSeries.single 1 1).orderTop = wt 0 := by
    apply orderTop_add_eq_wt_of_lt HahnSeries.orderTop_one
    rw [orderTop_single_wt (one_ne_zero : (1 : ZMod 2) ≠ 0), wt_le_wt]; omega
  have hy₂_o : y₂.orderTop = wt (-4) := by
    dsimp only [y₂]; rw [HahnSeries.orderTop_mul, hunit_o, hy₁_o, ← wt_add]; rfl
  have hy₂_ne : y₂ ≠ 0 := (order_eq_of_orderTop_eq_wt hy₂_o).1
  have hy₂_exp : y₂ = HahnSeries.single (-4) 1 + HahnSeries.single (-3) 1 := by
    dsimp only [y₂]; rw [add_mul, one_mul, hm]; norm_num
  have ht3_O : (HahnSeries.single 3 (1 : ZMod 2)) ∈ O_sub 2 := by
    change wt 0 ≤ _; rw [orderTop_single_wt (one_ne_zero : (1 : ZMod 2) ≠ 0), wt_le_wt]; omega
  have hwp_y1 : wp 2 (HahnSeries.single (-2) 1 + HahnSeries.single (-1) 1) =
      HahnSeries.single (-4) 1 + HahnSeries.single (-1) 1 := by
    have : CharP (K 2) 2 := charP_Kp 2
    dsimp [wp]
    rw [add_pow_char, hsq, hsq, sub_eq_add_neg, hchar2]; norm_num
    linear_combination HahnSeries.single (-2) (1 : ZMod 2) * h2zero
  refine ⟨hy₁_o, hy₂_o, ?_, ?_⟩
  · -- Part 1: `t^3 ∈ Stab 2 (RHeis1 2 y₁)`! Show every `u ∈ RHeis1 2 y₁` lies in `m_ideal 2 6`!
    refine ⟨ht3_O, fun u hu => ?_⟩
    have hu_m6 : u ∈ m_ideal 2 6 := by
      have huR : u ∈ R 2 y₁ := RHeis1_subset_R y₁ hu
      have hu_m5 : u ∈ m_ideal 2 5 := by
        by_contra hnot5
        have hu_ne : u ≠ 0 := fun hz => hnot5 (hz ▸ zero_mem_m_ideal 5)
        have hu_ord_le4 : u.order ≤ 4 := by
          change ¬ wt 5 ≤ u.orderTop at hnot5
          rw [orderTop_eq_wt_order hu_ne, wt_le_wt] at hnot5; omega
        have hu_ord_ge1 : 1 ≤ u.order := by
          have h1 : wt 1 ≤ u.orderTop := hu.1
          rwa [orderTop_eq_wt_order hu_ne, wt_le_wt] at h1
        have huy_o : (u * y₁).orderTop = wt (u.order - 4) := by
          rw [HahnSeries.orderTop_mul, orderTop_eq_wt_order hu_ne, hy₁_o, ← wt_add]; rfl
        have huy_ne : u * y₁ ≠ 0 := mul_ne_zero hu_ne hy₁_ne
        have huy_ord : (u * y₁).order = u.order - 4 := (order_eq_of_orderTop_eq_wt huy_o).2
        have hu_eq2 : u.order = 2 := by
          by_cases h4 : u.order = 4
          · exfalso
            have huyO : u * y₁ ∈ O_sub 2 := by change wt 0 ≤ _; rw [huy_o, h4, wt_le_wt]; omega
            have h0 := coeff_zero_eq_zero_of_asZero_of_mem_O huyO huR.2
            have ho0 : (u * y₁).order = 0 := by rw [huy_ord, h4]; omega
            rw [← ho0] at h0; exact coeff_order_ne_zero' huy_ne h0
          · by_cases h2 : u.order = 2
            · exact h2
            · exfalso
              exact not_asZero_of_order_neg_not_dvd huy_ne (by omega)
                (by rw [huy_ord]; omega) huR.2
        obtain ⟨z₁, z₂, hz₁, hz₂⟩ := hu.2
        have hz₁_o : z₁.orderTop = wt (-1) := by
          have hz₁_ne : z₁ ≠ 0 := by intro hz; rw [hz, wp_zero] at hz₁; exact huy_ne hz₁.symm
          have hneg : z₁.order < 0 := by
            by_contra hnn; push Not at hnn
            have hzO : z₁ ∈ O_sub 2 := by change wt 0 ≤ _; rw [orderTop_eq_wt_order hz₁_ne, wt_le_wt]; exact hnn
            have hwpO : wp 2 z₁ ∈ O_sub 2 := sub_mem_O_sub (pow_p_mem_O_sub hzO) hzO
            rw [hz₁] at hwpO
            change wt 0 ≤ (u * y₁).orderTop at hwpO
            rw [huy_o, hu_eq2, wt_le_wt] at hwpO; omega
          have hlt : (z₁ ^ 2).orderTop < z₁.orderTop := by
            rw [orderTop_pow_of_ne_zero hz₁_ne 2, orderTop_eq_wt_order hz₁_ne, wt_lt_wt]; omega
          have hwp_o : (wp 2 z₁).orderTop = (z₁ ^ 2).orderTop := by
            rw [wp, sub_eq_add_neg]; exact HahnSeries.orderTop_add_eq_left (by simpa [HahnSeries.orderTop_neg] using hlt)
          rw [hz₁, huy_o, hu_eq2, orderTop_pow_of_ne_zero hz₁_ne 2, wt_eq_wt] at hwp_o
          rw [orderTop_eq_wt_order hz₁_ne]; congr 1; omega
        have hz1y_o : (z₁ * y₁).orderTop = wt (-5) := by
          rw [HahnSeries.orderTop_mul, hz₁_o, hy₁_o, ← wt_add]; rfl
        have hz1y_ne : z₁ * y₁ ≠ 0 := (order_eq_of_orderTop_eq_wt hz1y_o).1
        exact not_asZero_of_order_neg_not_dvd hz1y_ne
          (by rw [(order_eq_of_orderTop_eq_wt hz1y_o).2]; omega)
          (by rw [(order_eq_of_orderTop_eq_wt hz1y_o).2]; decide) ⟨z₂, by simpa using hz₂⟩
      by_contra hnot6
      have hu_ne : u ≠ 0 := fun hz => hnot6 (hz ▸ zero_mem_m_ideal 6)
      have hu_ord : u.order = 5 := by
        have h5 : wt 5 ≤ u.orderTop := hu_m5
        rw [orderTop_eq_wt_order hu_ne, wt_le_wt] at h5
        change ¬ wt 6 ≤ u.orderTop at hnot6
        rw [orderTop_eq_wt_order hu_ne, wt_le_wt] at hnot6; omega
      have huy_m1 : u * y₁ ∈ m_ideal 2 1 := by
        change wt 1 ≤ (u * y₁).orderTop
        exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hu_m5 hy₁_o.ge)
      obtain ⟨z₁, hz₁, hz₁m⟩ := exists_wp_root_of_mem_m (n := 1) le_rfl huy_m1
      have hz_id : z₁ = z₁ ^ 2 + u * y₁ := by
        have h := hz₁; dsimp [wp] at h; linear_combination -h - (u * y₁) * h2zero
      obtain ⟨k, hk⟩ := (heis_iff_exists_zmod hz₁).mp hu.2
      have hk' : ASZero 2 (u * y₁ * y₁ + (z₁ ^ 2 * y₁ + HahnSeries.C k * HahnSeries.single (-1) 1)) := by
        have hrew : u * y₁ * y₁ + (z₁ ^ 2 * y₁ + HahnSeries.C k * HahnSeries.single (-1) 1) =
            ((z₁ + HahnSeries.C k) * y₁ + 0) + HahnSeries.C k * wp 2 (HahnSeries.single (-2) 1 + HahnSeries.single (-1) 1) := by
          rw [hwp_y1]; dsimp only [y₁]
          linear_combination -HahnSeries.single (-4) (1 : ZMod 2) * hz_id -
            HahnSeries.C k * HahnSeries.single (-4) (1 : ZMod 2) * h2zero
        rw [hrew]; exact asZero_add hk (asZero_C_mul k ⟨_, rfl⟩)
      have huy_sq_o : (u * y₁ * y₁).orderTop = wt (-3) := by
        rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, orderTop_eq_wt_order hu_ne, hu_ord,
          hy₁_o, ← wt_add, ← wt_add]; rfl
      have hrest_ge : wt (-2) ≤ (z₁ ^ 2 * y₁ + HahnSeries.C k * HahnSeries.single (-1) 1).orderTop := by
        refine wt_le_orderTop_add_same ?_ ?_
        · have h2 : wt 2 ≤ (z₁ ^ 2).orderTop := by simpa using wt_le_orderTop_pow 2 (show wt 1 ≤ z₁.orderTop from hz₁m)
          exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul h2 hy₁_o.ge)
        · have h1 : wt (-1) ≤ (HahnSeries.single (-1) (1 : ZMod 2)).orderTop := by
            rw [orderTop_single_wt one_ne_zero]
          exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul (C_mem_O_sub k) h1)
      have htot_o : (u * y₁ * y₁ + (z₁ ^ 2 * y₁ + HahnSeries.C k * HahnSeries.single (-1) 1)).orderTop = wt (-3) :=
        orderTop_add_eq_wt_of_lt huy_sq_o ((wt_le_wt.mpr (by omega)).trans hrest_ge)
      have htot_ne : u * y₁ * y₁ + (z₁ ^ 2 * y₁ + HahnSeries.C k * HahnSeries.single (-1) 1) ≠ 0 :=
        (order_eq_of_orderTop_eq_wt htot_o).1
      exact not_asZero_of_order_neg_not_dvd htot_ne
        (by rw [(order_eq_of_orderTop_eq_wt htot_o).2]; omega)
        (by rw [(order_eq_of_orderTop_eq_wt htot_o).2]; decide) hk'
    have hmul_m9 : HahnSeries.single 3 1 * u ∈ m_ideal 2 (2 * 4 + 1) := by
      change wt ((2 * 4 + 1 : ℕ) : ℤ) ≤ _
      have h3 : wt 3 ≤ (HahnSeries.single 3 (1 : ZMod 2)).orderTop := by
        rw [orderTop_single_wt one_ne_zero]
      exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul h3 hu_m6)
    exact m_pow_subset_RHeis1 hy₁_ne (order_eq_of_orderTop_eq_wt hy₁_o).2 hmul_m9
  · -- Part 2: `t^3 ∉ Stab 2 (RHeis1 2 y₂)`! Witness `u := t^5 + t^6 + t^7 ∈ RHeis1 2 y₂`!
    intro hstab
    set u : K 2 := HahnSeries.single 5 1 + HahnSeries.single 6 1 + HahnSeries.single 7 1
    have hu_m5 : u ∈ m_ideal 2 5 := add_mem_m_ideal (add_mem_m_ideal
      (by change wt 5 ≤ _; rw [orderTop_single_wt one_ne_zero])
      (by change wt 5 ≤ _; rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega))
      (by change wt 5 ≤ _; rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega)
    have huy₂ : u * y₂ = HahnSeries.single 1 1 + HahnSeries.single 4 1 := by
      dsimp only [u]; rw [hy₂_exp]
      rw [add_mul, add_mul, mul_add, mul_add, mul_add, hm, hm, hm, hm, hm, hm]; norm_num
      linear_combination (HahnSeries.single 2 (1 : ZMod 2) + HahnSeries.single 3 1) * h2zero
    have huy₂_m1 : u * y₂ ∈ m_ideal 2 1 := by
      rw [huy₂]; exact add_mem_m_ideal
        (by change wt 1 ≤ _; rw [orderTop_single_wt one_ne_zero])
        (by change wt 1 ≤ _; rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega)
    have hu_in : u ∈ RHeis1 2 y₂ := by
      refine ⟨m_ideal_mono (by omega) hu_m5, ?_⟩
      obtain ⟨z₁, hz₁, hz₁m⟩ := exists_wp_root_of_mem_m (n := 1) le_rfl huy₂_m1
      rw [heis_iff_exists_zmod hz₁]
      refine ⟨1, ?_⟩
      have hz_id : z₁ = z₁ ^ 2 + (HahnSeries.single 1 1 + HahnSeries.single 4 1) := by
        have h := hz₁.trans huy₂; dsimp [wp] at h
        linear_combination -h - (HahnSeries.single 1 (1 : ZMod 2) + HahnSeries.single 4 1) * h2zero
      have : CharP (K 2) 2 := charP_Kp 2
      have hz2 : z₁ ^ 2 = z₁ ^ 4 + HahnSeries.single 2 1 + HahnSeries.single 8 1 := by
        conv_lhs => rw [hz_id]
        rw [add_pow_char, add_pow_char, ← pow_mul]
        change z₁ ^ 4 + ((HahnSeries.single (1 : ℤ) (1 : ZMod 2)) ^ 2 +
          (HahnSeries.single (4 : ℤ) (1 : ZMod 2)) ^ 2) = _
        rw [hsq, hsq]; norm_num; ring
      have hz4 : z₁ ^ 4 = z₁ ^ 8 + HahnSeries.single 4 1 + HahnSeries.single 16 1 := by
        have h := congrArg (· ^ 2) hz2
        rw [← pow_mul, add_pow_char, add_pow_char, ← pow_mul] at h
        change z₁ ^ 4 = z₁ ^ 8 + (HahnSeries.single (2 : ℤ) (1 : ZMod 2)) ^ 2 +
          (HahnSeries.single (8 : ℤ) (1 : ZMod 2)) ^ 2 at h
        rw [hsq, hsq] at h
        norm_num at h; exact h
      have hz_exp : z₁ = HahnSeries.single 1 1 + HahnSeries.single 2 1 +
          (z₁ ^ 8 + HahnSeries.single 8 1 + HahnSeries.single 16 1) := by
        linear_combination hz_id + hz2 + hz4 + HahnSeries.single 4 (1 : ZMod 2) * h2zero
      have hrem_m5 : z₁ ^ 8 + HahnSeries.single 8 1 + HahnSeries.single 16 1 ∈ m_ideal 2 5 := by
        have hz8 : wt 8 ≤ (z₁ ^ 8).orderTop := by simpa using wt_le_orderTop_pow 8 (show wt 1 ≤ z₁.orderTop from hz₁m)
        refine add_mem_m_ideal (add_mem_m_ideal ?_ ?_) ?_
        · exact (wt_le_wt.mpr (by omega)).trans hz8
        · change wt 5 ≤ _; rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega
        · change wt 5 ≤ _; rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega
      have hrew : (z₁ + HahnSeries.C 1) * y₂ + 0 =
          wp 2 (HahnSeries.single (-2) 1 + HahnSeries.single (-1) 1) +
          (z₁ ^ 8 + HahnSeries.single 8 1 + HahnSeries.single 16 1) * y₂ := by
        rw [HahnSeries.C.map_one, add_zero, hwp_y1]
        conv_lhs => rw [hz_exp]
        rw [show (HahnSeries.single 1 1 + HahnSeries.single 2 1 +
            (z₁ ^ 8 + HahnSeries.single 8 1 + HahnSeries.single 16 1) + 1) * y₂ =
            (HahnSeries.single 1 1 + HahnSeries.single 2 1 + 1) * y₂ +
            (z₁ ^ 8 + HahnSeries.single 8 1 + HahnSeries.single 16 1) * y₂ by ring]
        congr 1
        rw [hy₂_exp, add_mul, add_mul, one_mul, mul_add, mul_add, hm, hm, hm, hm]; norm_num
        linear_combination (HahnSeries.single (-3) (1 : ZMod 2) + HahnSeries.single (-2) 1) * h2zero
      rw [hrew]
      exact asZero_add ⟨_, rfl⟩ (asZero_of_mem_m (by
        change wt 1 ≤ _
        exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hrem_m5 hy₂_o.ge)))
    have ht3u_in : HahnSeries.single 3 1 * u ∈ RHeis1 2 y₂ := hstab.2 u hu_in
    have ht3u_eq : HahnSeries.single 3 1 * u =
        HahnSeries.single 8 1 + (HahnSeries.single 9 1 + HahnSeries.single 10 1) := by
      dsimp only [u]; rw [mul_add, mul_add, hm, hm, hm]; norm_num; ring
    have htail_in : HahnSeries.single 9 (1 : ZMod 2) + HahnSeries.single 10 1 ∈ RHeis1 2 y₂ :=
      m_pow_subset_RHeis1 hy₂_ne (order_eq_of_orderTop_eq_wt hy₂_o).2 (add_mem_m_ideal
        (by change wt ((2 * 4 + 1 : ℕ) : ℤ) ≤ _; rw [orderTop_single_wt one_ne_zero]; norm_num)
        (by change wt ((2 * 4 + 1 : ℕ) : ℤ) ≤ _; rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega))
    have ht8_in : HahnSeries.single 8 (1 : ZMod 2) ∈ RHeis1 2 y₂ := by
      have hrew : HahnSeries.single 8 (1 : ZMod 2) =
          HahnSeries.single 3 1 * u - (HahnSeries.single 9 1 + HahnSeries.single 10 1) := by
        rw [ht3u_eq]; ring
      rw [hrew]; exact sub_mem_RHeis1 ht3u_in htail_in
    have hm8_sub : m_ideal 2 8 ⊆ RHeis1 2 y₂ := by
      intro w hw
      set c8 : ZMod 2 := w.coeff 8
      have hrem : w - HahnSeries.C c8 * HahnSeries.single 8 1 ∈ m_ideal 2 (2 * 4 + 1) := by
        rw [mem_m_ideal_iff_coeff_lt_zero]
        intro n hn
        have hn' : n < 8 ∨ n = 8 := by omega
        rcases hn' with hlt | rfl
        · rw [HahnSeries.coeff_sub, (mem_m_ideal_iff_coeff_lt_zero 8 w).mp hw n hlt,
            C_mul_single, HahnSeries.coeff_single]
          simp [ne_of_lt hlt]
        · rw [HahnSeries.coeff_sub, C_mul_single, HahnSeries.coeff_single]
          simp [c8]
      have hrew : w = HahnSeries.C c8 * HahnSeries.single 8 1 + (w - HahnSeries.C c8 * HahnSeries.single 8 1) := by ring
      rw [hrew]
      exact add_mem_RHeis1 (C_mul_mem_RHeis1 c8 ht8_in)
        (m_pow_subset_RHeis1 hy₂_ne (order_eq_of_orderTop_eq_wt hy₂_o).2 hrem)
    obtain ⟨c, _, hy₂c⟩ := (m_pow_2d_subset_RHeis1_iff (d := 4) (by omega) hy₂_ne
      (order_eq_of_orderTop_eq_wt hy₂_o).2).mp hm8_sub
    have has0 : ASZero 2 (HahnSeries.single (-3) 1 + (HahnSeries.single (-1) 1 - HahnSeries.C c)) := by
      have hrew : HahnSeries.single (-3) (1 : ZMod 2) + (HahnSeries.single (-1) 1 - HahnSeries.C c) =
          (y₂ - HahnSeries.C c) + wp 2 (HahnSeries.single (-2) 1 + HahnSeries.single (-1) 1) := by
        rw [hy₂_exp, hwp_y1]
        linear_combination -HahnSeries.single (-4) (1 : ZMod 2) * h2zero
      rw [hrew]; exact asZero_add hy₂c ⟨_, rfl⟩
    have hrest_ge : wt (-1) ≤ (HahnSeries.single (-1) (1 : ZMod 2) - HahnSeries.C c).orderTop :=
      wt_le_orderTop_sub_same (by rw [orderTop_single_wt one_ne_zero])
        ((wt_le_wt.mpr (by omega)).trans (C_mem_O_sub c))
    have htot_o : (HahnSeries.single (-3) (1 : ZMod 2) + (HahnSeries.single (-1) 1 - HahnSeries.C c)).orderTop = wt (-3) :=
      orderTop_add_eq_wt_of_lt (orderTop_single_wt one_ne_zero)
        ((wt_le_wt.mpr (by omega)).trans hrest_ge)
    have hne : HahnSeries.single (-3) (1 : ZMod 2) + (HahnSeries.single (-1) 1 - HahnSeries.C c) ≠ 0 :=
      (order_eq_of_orderTop_eq_wt htot_o).1
    exact not_asZero_of_order_neg_not_dvd hne (by rw [(order_eq_of_orderTop_eq_wt htot_o).2]; omega)
      (by rw [(order_eq_of_orderTop_eq_wt htot_o).2]; decide) has0

/-- **Spoof-4 Exact Kernel Collision (`RHeis1_spoof4_collision_p3`):**
Even though `RHeis1` breaks unit-orbit rigidity, at `p = 3` the target `y₁ = t^{-3} ∈ H` and
Spoof 4 `y₄ = t^{-3} + t^{-1}` have the **EXACT SAME** Heisenberg kernel
`RHeis1 3 y₄ = RHeis1 3 y₁ = 𝔽_3 · t^5 + 𝔪^7` (hence identical stabilizer `𝔽_3 + 𝔪^2`)! -/
theorem RHeis1_spoof4_collision_p3 :
    let y₁ : K 3 := HahnSeries.single (-3) 1
    let y₄ : K 3 := HahnSeries.single (-3) 1 + HahnSeries.single (-1) 1
    RHeis1 3 y₄ = RHeis1 3 y₁ := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  dsimp only
  have h3zero : (3 : K 3) = 0 := CharP.cast_eq_zero (K 3) 3
  have hC2 : (HahnSeries.C (2 : ZMod 3) : K 3) = 2 := by
    have h : (2 : ZMod 3) = 1 + 1 := rfl
    rw [h, map_add, HahnSeries.C.map_one]; ring
  set y₁ : K 3 := HahnSeries.single (-3) 1
  set y₄ : K 3 := HahnSeries.single (-3) 1 + HahnSeries.single (-1) 1
  have hm : ∀ (a b : ℤ), HahnSeries.single a (1 : ZMod 3) * HahnSeries.single b 1 =
      HahnSeries.single (a + b) 1 := fun a b => by rw [HahnSeries.single_mul_single, one_mul]
  have hy₁_o : y₁.orderTop = wt (-3) := orderTop_single_wt (one_ne_zero : (1 : ZMod 3) ≠ 0)
  have hy₁_ne : y₁ ≠ 0 := (order_eq_of_orderTop_eq_wt hy₁_o).1
  have hy₄_o : y₄.orderTop = wt (-3) :=
    orderTop_add_eq_wt_of_lt hy₁_o (by rw [orderTop_single_wt (one_ne_zero : (1 : ZMod 3) ≠ 0), wt_le_wt]; omega)
  have hy₄_ne : y₄ ≠ 0 := (order_eq_of_orderTop_eq_wt hy₄_o).1
  have hwp_t1 : wp 3 (HahnSeries.single (-1) (1 : ZMod 3)) =
      HahnSeries.single (-3) 1 - HahnSeries.single (-1) 1 := by
    dsimp [wp]
    have h3 : (HahnSeries.single (-1) (1 : ZMod 3)) ^ 3 = HahnSeries.single (-3) 1 := by
      rw [pow_succ, sq, hm, hm]; norm_num
    rw [h3]
  have ht5_in_y1 : HahnSeries.single 5 (1 : ZMod 3) ∈ RHeis1 3 y₁ := by
    refine ⟨by change wt 1 ≤ _; rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega, ?_⟩
    have huy : HahnSeries.single 5 (1 : ZMod 3) * y₁ = HahnSeries.single 2 1 := by
      dsimp only [y₁]; rw [hm]; norm_num
    have huy_m2 : HahnSeries.single 5 (1 : ZMod 3) * y₁ ∈ m_ideal 3 2 := by
      rw [huy]; change wt 2 ≤ _; rw [orderTop_single_wt one_ne_zero]
    rw [heis_small_fst_linearize (A := 2) (D := 3) (by omega) huy_m2 hy₁_o.ge (by omega)]
    refine ⟨1, ?_⟩
    rw [huy, HahnSeries.C.map_one, add_zero, neg_mul, one_mul]
    have h2y : HahnSeries.single 2 (1 : ZMod 3) * y₁ = HahnSeries.single (-1) 1 := by
      dsimp only [y₁]; rw [hm]; norm_num
    rw [h2y]; exact ⟨HahnSeries.single (-1) 1, by rw [hwp_t1]; dsimp only [y₁]; ring⟩
  have ht5_in_y4 : HahnSeries.single 5 (1 : ZMod 3) ∈ RHeis1 3 y₄ := by
    refine ⟨by change wt 1 ≤ _; rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega, ?_⟩
    have huy : HahnSeries.single 5 (1 : ZMod 3) * y₄ = HahnSeries.single 2 1 + HahnSeries.single 4 1 := by
      dsimp only [y₄]; rw [mul_add, hm, hm]; norm_num
    have huy_m2 : HahnSeries.single 5 (1 : ZMod 3) * y₄ ∈ m_ideal 3 2 := by
      rw [huy]; exact add_mem_m_ideal
        (by change wt 2 ≤ _; rw [orderTop_single_wt one_ne_zero])
        (by change wt 2 ≤ _; rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega)
    rw [heis_small_fst_linearize (A := 2) (D := 3) (by omega) huy_m2 hy₄_o.ge (by omega)]
    refine ⟨2, ?_⟩
    rw [huy, add_zero, neg_mul]
    have hprod : (HahnSeries.single 2 (1 : ZMod 3) + HahnSeries.single 4 1) * y₄ =
        HahnSeries.single (-1) 1 + HahnSeries.single 1 1 + HahnSeries.single 1 1 + HahnSeries.single 3 1 := by
      dsimp only [y₄]; rw [add_mul, mul_add, mul_add, hm, hm, hm, hm]; norm_num; ring
    have hm1 : -(HahnSeries.single 1 (1 : ZMod 3) + HahnSeries.single 1 1 + HahnSeries.single 3 1) ∈ m_ideal 3 1 := by
      refine neg_mem_m_ideal (add_mem_m_ideal (add_mem_m_ideal ?_ ?_) ?_)
      · change wt 1 ≤ _; rw [orderTop_single_wt one_ne_zero]
      · change wt 1 ≤ _; rw [orderTop_single_wt one_ne_zero]
      · change wt 1 ≤ _; rw [orderTop_single_wt one_ne_zero, wt_le_wt]; omega
    have hrew : -((HahnSeries.single 2 (1 : ZMod 3) + HahnSeries.single 4 1) * y₄) + HahnSeries.C 2 * y₄ =
        HahnSeries.C 2 * wp 3 (HahnSeries.single (-1) 1) +
        (-(HahnSeries.single 1 1 + HahnSeries.single 1 1 + HahnSeries.single 3 1)) := by
      rw [hprod, hwp_t1, hC2]
      dsimp only [y₄]
      linear_combination HahnSeries.single (-1) (1 : ZMod 3) * h3zero
    rw [hrew]; exact asZero_add (asZero_C_mul 2 ⟨_, rfl⟩) (asZero_of_mem_m hm1)
  have hchar_sub : ∀ (y : K 3) (a : ZMod 3), a ≠ 0 → y.orderTop = wt (-3) →
      ASEq 3 y (HahnSeries.C a * HahnSeries.single (-1) 1) →
      HahnSeries.single 5 1 ∈ RHeis1 3 y →
      ∀ u : K 3, u ∈ RHeis1 3 y → ∃ c : ZMod 3, u - HahnSeries.C c * HahnSeries.single 5 1 ∈ m_ideal 3 7 := by
    intro y a ha hyo hy_as ht5_y u hu
    have hy_ne : y ≠ 0 := (order_eq_of_orderTop_eq_wt hyo).1
    have hu_m4 : u ∈ m_ideal 3 4 := by
      have huR : u ∈ R 3 y := RHeis1_subset_R y hu
      by_contra hnot
      have hu_ne : u ≠ 0 := fun hz => hnot (hz ▸ zero_mem_m_ideal 4)
      have hu_le3 : u.order ≤ 3 := by
        change ¬ wt 4 ≤ u.orderTop at hnot; rw [orderTop_eq_wt_order hu_ne, wt_le_wt] at hnot; omega
      have hu_ge1 : 1 ≤ u.order := by
        have h1 : wt 1 ≤ u.orderTop := hu.1; rwa [orderTop_eq_wt_order hu_ne, wt_le_wt] at h1
      have huy_o : (u * y).orderTop = wt (u.order - 3) := by
        rw [HahnSeries.orderTop_mul, orderTop_eq_wt_order hu_ne, hyo, ← wt_add]; rfl
      have huy_ne : u * y ≠ 0 := mul_ne_zero hu_ne hy_ne
      have huy_ord : (u * y).order = u.order - 3 := (order_eq_of_orderTop_eq_wt huy_o).2
      by_cases hu3 : u.order = 3
      · have huyO : u * y ∈ O_sub 3 := by change wt 0 ≤ _; rw [huy_o, hu3, wt_le_wt]; omega
        have h0 := coeff_zero_eq_zero_of_asZero_of_mem_O huyO huR.2
        rw [show (0 : ℤ) = (u * y).order by rw [huy_ord, hu3]; omega] at h0
        exact coeff_order_ne_zero' huy_ne h0
      · exact not_asZero_of_order_neg_not_dvd huy_ne (by omega) (by rw [huy_ord]; omega) huR.2
    have hu_m5 : u ∈ m_ideal 3 5 := by
      by_contra hnot5
      have hu_ne : u ≠ 0 := fun hz => hnot5 (hz ▸ zero_mem_m_ideal 5)
      have hu_ord : u.order = 4 := by
        have h4 : wt 4 ≤ u.orderTop := hu_m4; rw [orderTop_eq_wt_order hu_ne, wt_le_wt] at h4
        change ¬ wt 5 ≤ u.orderTop at hnot5; rw [orderTop_eq_wt_order hu_ne, wt_le_wt] at hnot5; omega
      have huy_m1 : u * y ∈ m_ideal 3 1 := by
        change wt 1 ≤ (u * y).orderTop
        exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hu_m4 hyo.ge)
      obtain ⟨z₁, hz₁, hz₁m⟩ := exists_wp_root_of_mem_m (n := 1) le_rfl huy_m1
      have hz_id : z₁ = z₁ ^ 3 - u * y := by have h := hz₁; dsimp [wp] at h; linear_combination -h
      have hz13y_O : z₁ ^ 3 * y ∈ O_sub 3 := by
        change wt 0 ≤ (z₁ ^ 3 * y).orderTop
        have h3 : wt 3 ≤ (z₁ ^ 3).orderTop := by simpa using wt_le_orderTop_pow 3 (show wt 1 ≤ z₁.orderTop from hz₁m)
        exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul h3 hyo.ge)
      have huy2_o : (-(u * y) * y).orderTop = wt (-2) := by
        rw [neg_mul, HahnSeries.orderTop_neg, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul,
          orderTop_eq_wt_order hu_ne, hu_ord, hyo, ← wt_add, ← wt_add]; rfl
      obtain ⟨k, hk⟩ := (heis_iff_exists_zmod hz₁).mp hu.2
      have hk' : ASZero 3 (-(u * y) * y + (z₁ ^ 3 * y + HahnSeries.C (k * a) * HahnSeries.single (-1) 1)) := by
        have hrew : -(u * y) * y + (z₁ ^ 3 * y + HahnSeries.C (k * a) * HahnSeries.single (-1) 1) =
            ((z₁ + HahnSeries.C k) * y + 0) - HahnSeries.C k * (y - HahnSeries.C a * HahnSeries.single (-1) 1) := by
          rw [map_mul]; linear_combination -y * hz_id
        rw [hrew]; exact asZero_sub hk (asZero_C_mul k hy_as)
      have hrest_ge : wt (-1) ≤ (z₁ ^ 3 * y + HahnSeries.C (k * a) * HahnSeries.single (-1) 1).orderTop := by
        have h1 : wt (-1) ≤ (HahnSeries.single (-1) (1 : ZMod 3)).orderTop := by
          rw [orderTop_single_wt one_ne_zero]
        exact wt_le_orderTop_add_same ((wt_le_wt.mpr (by omega)).trans hz13y_O)
          ((wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul (C_mem_O_sub _) h1))
      have htot_o : (-(u * y) * y + (z₁ ^ 3 * y + HahnSeries.C (k * a) * HahnSeries.single (-1) 1)).orderTop = wt (-2) :=
        orderTop_add_eq_wt_of_lt huy2_o ((wt_le_wt.mpr (by omega)).trans hrest_ge)
      have hne : -(u * y) * y + (z₁ ^ 3 * y + HahnSeries.C (k * a) * HahnSeries.single (-1) 1) ≠ 0 :=
        (order_eq_of_orderTop_eq_wt htot_o).1
      exact not_asZero_of_order_neg_not_dvd hne
        (by rw [(order_eq_of_orderTop_eq_wt htot_o).2]; omega)
        (by rw [(order_eq_of_orderTop_eq_wt htot_o).2]; decide) hk'
    refine ⟨u.coeff 5, ?_⟩
    set v : K 3 := u - HahnSeries.C (u.coeff 5) * HahnSeries.single 5 1
    have hv_in : v ∈ RHeis1 3 y := sub_mem_RHeis1 hu (C_mul_mem_RHeis1 _ ht5_y)
    have hv_m6 : v ∈ m_ideal 3 6 := by
      rw [mem_m_ideal_iff_coeff_lt_zero]
      intro n hn
      have hn' : n < 5 ∨ n = 5 := by omega
      rcases hn' with hlt | rfl
      · dsimp only [v]
        rw [HahnSeries.coeff_sub, (mem_m_ideal_iff_coeff_lt_zero 5 u).mp hu_m5 n hlt,
          C_mul_single, HahnSeries.coeff_single]
        simp [ne_of_lt hlt]
      · dsimp only [v]
        rw [HahnSeries.coeff_sub, C_mul_single, HahnSeries.coeff_single]
        simp
    by_contra hnot7
    have hv_ne : v ≠ 0 := fun hz => hnot7 (hz ▸ zero_mem_m_ideal 7)
    have hv_ord : v.order = 6 := by
      have h6 : wt 6 ≤ v.orderTop := hv_m6; rw [orderTop_eq_wt_order hv_ne, wt_le_wt] at h6
      change ¬ wt 7 ≤ v.orderTop at hnot7; rw [orderTop_eq_wt_order hv_ne, wt_le_wt] at hnot7; omega
    have hvy_m3 : v * y ∈ m_ideal 3 3 := by
      change wt 3 ≤ (v * y).orderTop
      exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hv_m6 hyo.ge)
    have hlin := (heis_small_fst_linearize (A := 3) (D := 3) (by omega) hvy_m3 hyo.ge (by omega)).mp hv_in.2
    obtain ⟨k, hk⟩ := hlin
    have hk' : ASZero 3 (-(v * y) * y + HahnSeries.C (k * a) * HahnSeries.single (-1) 1) := by
      have hrew : -(v * y) * y + HahnSeries.C (k * a) * HahnSeries.single (-1) 1 =
          (-(v * y) * y + 0 + HahnSeries.C k * y) - HahnSeries.C k * (y - HahnSeries.C a * HahnSeries.single (-1) 1) := by
        rw [map_mul]; ring
      rw [hrew]; exact asZero_sub hk (asZero_C_mul k hy_as)
    have hvy2_o : (-(v * y) * y).orderTop = wt 0 := by
      rw [neg_mul, HahnSeries.orderTop_neg, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul,
        orderTop_eq_wt_order hv_ne, hv_ord, hyo, ← wt_add, ← wt_add]; rfl
    by_cases hk0 : k = 0
    · subst hk0; simp only [zero_mul, map_zero, add_zero] at hk'
      have h0 := coeff_zero_eq_zero_of_asZero_of_mem_O (by change wt 0 ≤ _; rw [hvy2_o]) hk'
      have hne0 : -(v * y) * y ≠ 0 := (order_eq_of_orderTop_eq_wt hvy2_o).1
      rw [← (order_eq_of_orderTop_eq_wt hvy2_o).2] at h0
      exact coeff_order_ne_zero' hne0 h0
    · have hka_ne : k * a ≠ 0 := mul_ne_zero hk0 ha
      have hterm_o : (HahnSeries.C (k * a) * HahnSeries.single (-1) 1).orderTop = wt (-1) := by
        rw [C_mul_single, mul_one]
        exact orderTop_single_wt hka_ne
      have htot_o : (-(v * y) * y + HahnSeries.C (k * a) * HahnSeries.single (-1) 1).orderTop = wt (-1) := by
        rw [add_comm]; exact orderTop_add_eq_wt_of_lt hterm_o (by rw [hvy2_o, wt_le_wt]; omega)
      have hne : -(v * y) * y + HahnSeries.C (k * a) * HahnSeries.single (-1) 1 ≠ 0 :=
        (order_eq_of_orderTop_eq_wt htot_o).1
      exact not_asZero_of_order_neg_not_dvd hne (by rw [(order_eq_of_orderTop_eq_wt htot_o).2]; omega)
        (by rw [(order_eq_of_orderTop_eq_wt htot_o).2]; decide) hk'
  have hy₁_as : ASEq 3 y₁ (HahnSeries.C 1 * HahnSeries.single (-1) 1) :=
    ⟨HahnSeries.single (-1) 1, by rw [hwp_t1, HahnSeries.C.map_one, one_mul]⟩
  have hy₄_as : ASEq 3 y₄ (HahnSeries.C 2 * HahnSeries.single (-1) 1) := by
    refine ⟨HahnSeries.single (-1) 1, ?_⟩
    rw [hwp_t1, hC2]; dsimp only [y₄]; ring
  ext u; constructor
  · intro hu
    have h2ne : (2 : ZMod 3) ≠ 0 := by intro h; cases h
    obtain ⟨c, hrem⟩ := hchar_sub y₄ 2 h2ne hy₄_o hy₄_as ht5_in_y4 u hu
    have hrew : u = HahnSeries.C c * HahnSeries.single 5 1 + (u - HahnSeries.C c * HahnSeries.single 5 1) := by ring
    rw [hrew]
    exact add_mem_RHeis1 (C_mul_mem_RHeis1 c ht5_in_y1)
      (m_pow_subset_RHeis1 hy₁_ne (order_eq_of_orderTop_eq_wt hy₁_o).2 hrem)
  · intro hu
    obtain ⟨c, hrem⟩ := hchar_sub y₁ 1 one_ne_zero hy₁_o hy₁_as ht5_in_y1 u hu
    have hrew : u = HahnSeries.C c * HahnSeries.single 5 1 + (u - HahnSeries.C c * HahnSeries.single 5 1) := by ring
    rw [hrew]
    exact add_mem_RHeis1 (C_mul_mem_RHeis1 c ht5_in_y4)
      (m_pow_subset_RHeis1 hy₄_ne (order_eq_of_orderTop_eq_wt hy₄_o).2 hrem)

end HeisenbergKernelProbe1

/-! ### Section 3: Probe 2 — Complete Pole-Depth Rigidity of Both Bilinear Massey Radicals -/

section HeisenbergBilinearRadicals

variable {p : ℕ} [Fact p.Prime]

/-- Left radical of the two-variable Heisenberg Massey pairing `(u, v) ↦ Heis p (u * y) (v * y) 0`. -/
def HeisLeftRad (p : ℕ) (y : K p) : Set (K p) :=
  { u | u ∈ m_ideal p 1 ∧ ∀ v : K p, v ∈ m_ideal p 1 → Heis p (u * y) (v * y) 0 }

/-- Right radical of the two-variable Heisenberg Massey pairing `(u, v) ↦ Heis p (u * y) (v * y) 0`
over `u ∈ R p y`. -/
def HeisRightRad (p : ℕ) (y : K p) : Set (K p) :=
  { v | v ∈ m_ideal p 1 ∧ ∀ u : K p, u ∈ R p y → Heis p (u * y) (v * y) 0 }

/-- Helper: raising `single a c` to `p ^ e` gives `single (p ^ e * a) c` in `K p`. -/
lemma single_pow_p_pow (a : ℤ) (c : ZMod p) (e : ℕ) :
    (HahnSeries.single a c : K p) ^ (p ^ e) = HahnSeries.single (((p ^ e : ℕ) : ℤ) * a) c := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_mul, ih]
    have hpow : ∀ n : ℕ, (HahnSeries.single (((p ^ e : ℕ) : ℤ) * a) c : K p) ^ n =
        HahnSeries.single ((n : ℤ) * (((p ^ e : ℕ) : ℤ) * a)) (c ^ n) := by
      intro n; induction n with
      | zero => simp
      | succ n ihn =>
        rw [pow_succ, ihn, HahnSeries.single_mul_single, ← pow_succ]
        rw [show ((n : ℤ) * (((p ^ e : ℕ) : ℤ) * a) + (((p ^ e : ℕ) : ℤ) * a)) =
          (((n + 1 : ℕ) : ℤ) * (((p ^ e : ℕ) : ℤ) * a)) by push_cast; ring]
    rw [hpow p, ZMod.pow_card]
    rw [show (p : ℤ) * (((p ^ e : ℕ) : ℤ) * a) = ((p ^ e * p : ℕ) : ℤ) * a by push_cast; ring]

/-- Helper: a single nonzero negative monomial plus ANY element of `𝒪` NEVER lies in `℘(K)`! -/
theorem not_asZero_single_neg_add_O {r : ℕ} (hr : 1 ≤ r) {c : ZMod p} (hc : c ≠ 0)
    {w : K p} (hw : w ∈ O_sub p) :
    ¬ ASZero p (HahnSeries.single (-(r : ℤ)) c + w) := by
  have hr_ne : r ≠ 0 := by omega
  set e : ℕ := r.factorization p
  set m : ℕ := r / p ^ e
  have hdvd : p ^ e ∣ r := Nat.ordProj_dvd r p
  have hm_eq : p ^ e * m = r := Nat.mul_div_cancel' hdvd
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 => by rw [hm0, mul_zero] at hm_eq; exact hr_ne hm_eq.symm
  have hm_ndvd : ¬ p ∣ m := Nat.not_dvd_ordCompl (Fact.out : p.Prime) hr_ne
  have hsingle_eq : (HahnSeries.single (-(m : ℤ)) c : K p) ^ (p ^ e) = HahnSeries.single (-(r : ℤ)) c := by
    rw [single_pow_p_pow]
    have hmulz : ((p ^ e : ℕ) : ℤ) * (m : ℤ) = (r : ℤ) := by exact_mod_cast hm_eq
    rw [show ((p ^ e : ℕ) : ℤ) * -(m : ℤ) = -(r : ℤ) by linarith]
  intro has0
  have has_m : ASZero p (HahnSeries.single (-(m : ℤ)) c + w) := by
    have heq := asEq_pow_p_pow (HahnSeries.single (-(m : ℤ)) c : K p) e
    rw [hsingle_eq] at heq
    have hrew : HahnSeries.single (-(m : ℤ)) c + w =
        (HahnSeries.single (-(r : ℤ)) c + w) - (HahnSeries.single (-(r : ℤ)) c - HahnSeries.single (-(m : ℤ)) c) := by
      ring
    rw [hrew]; exact asZero_sub has0 heq
  have hord : (HahnSeries.single (-(m : ℤ)) c + w).orderTop = wt (-(m : ℤ)) :=
    orderTop_add_eq_wt_of_lt (orderTop_single_wt hc) ((wt_le_wt.mpr (by omega)).trans hw)
  have hne : HahnSeries.single (-(m : ℤ)) c + w ≠ 0 := (order_eq_of_orderTop_eq_wt hord).1
  exact not_asZero_of_order_neg_not_dvd hne
    (by rw [(order_eq_of_orderTop_eq_wt hord).2]; omega)
    (by rw [(order_eq_of_orderTop_eq_wt hord).2, dvd_neg]; exact fun h => hm_ndvd (Int.ofNat_dvd.mp h)) has_m

/-- **Exact Left Radical Theorem (`heis_left_radical_eq`):**
For EVERY prime `p` and EVERY `y ∈ K p \ 𝒪` of pole depth `d ≥ 1`, the left radical of the
non-abelian Heisenberg bilinear pairing `(u, v) ↦ Heis p (u * y) (v * y) 0` is **EXACTLY `𝔪^{2d}`**
— 100% rigid, depending purely on pole depth `d`! -/
theorem heis_left_radical_eq {y : K p} {d : ℕ} (hd : 1 ≤ d)
    (hy : y ≠ 0) (hord : y.order = -(d : ℤ)) :
    HeisLeftRad p y = m_ideal p (2 * d) := by
  have hyo : y.orderTop = wt (-(d : ℤ)) := by rw [orderTop_eq_wt_order hy, hord]
  ext u; constructor
  · rintro ⟨hu_m1, hforall⟩
    by_contra hnot
    have hu_ne : u ≠ 0 := fun hz => hnot (hz ▸ zero_mem_m_ideal (2 * d))
    have hu_le : u.order ≤ (2 * d : ℤ) - 1 := by
      change ¬ wt ((2 * d : ℕ) : ℤ) ≤ u.orderTop at hnot
      rw [orderTop_eq_wt_order hu_ne, wt_le_wt] at hnot; omega
    have ht1_m : (HahnSeries.single 1 (1 : ZMod p)) ∈ m_ideal p 1 := by
      change wt 1 ≤ _; rw [orderTop_single_wt (one_ne_zero : (1 : ZMod p) ≠ 0)]
    obtain ⟨z₀, _, hz₀, _⟩ := hforall _ ht1_m
    set z₁ : K p := z₀ - HahnSeries.C (z₀.coeff 0)
    have hz₁_wp : wp p z₁ = u * y := by dsimp only [z₁]; rw [wp_sub, hz₀, wp_C, sub_zero]
    have hz₁_c0 : z₁.coeff 0 = 0 := by
      dsimp only [z₁]; rw [HahnSeries.coeff_sub, coeff_C_eq, ite_eq_left_iff.mpr (fun h => absurd rfl h), sub_self]
    have hz₁_ne : z₁ ≠ 0 := by
      intro hz; rw [hz, wp_zero] at hz₁_wp; exact mul_ne_zero hu_ne hy hz₁_wp.symm
    have hz₁_ord_ne0 : z₁.order ≠ 0 := fun h0 => coeff_order_ne_zero' hz₁_ne (h0 ▸ hz₁_c0)
    rcases lt_or_gt_of_ne hz₁_ord_ne0 with hz_neg | hz_pos
    · set s : ℤ := -z₁.order
      have hs : 1 ≤ s := by omega
      set v : K p := y⁻¹ * HahnSeries.single (s - 1) 1
      have hv_m : v ∈ m_ideal p 1 := by
        change wt 1 ≤ v.orderTop
        dsimp only [v]
        rw [HahnSeries.orderTop_mul, orderTop_inv_eq hy, hord, neg_neg,
          orderTop_single_wt (one_ne_zero : (1 : ZMod p) ≠ 0), ← wt_add, wt_le_wt]; omega
      have hHeis := (heis_iff_exists_zmod hz₁_wp).mp (hforall v hv_m)
      obtain ⟨k, hk⟩ := hHeis
      have hvy : v * y = HahnSeries.single (s - 1) 1 := by
        dsimp only [v]; rw [mul_comm y⁻¹, mul_assoc, inv_mul_cancel₀ hy, mul_one]
      rw [add_mul, add_zero, hvy] at hk
      have hz1v_o : (z₁ * HahnSeries.single (s - 1) 1).orderTop = wt (-1) := by
        rw [HahnSeries.orderTop_mul, orderTop_eq_wt_order hz₁_ne,
          orderTop_single_wt (one_ne_zero : (1 : ZMod p) ≠ 0), ← wt_add]
        congr 1; omega
      have hkv_O : HahnSeries.C k * HahnSeries.single (s - 1) 1 ∈ O_sub p := by
        change wt 0 ≤ _
        have hs1 : wt (s - 1) ≤ (HahnSeries.single (s - 1) (1 : ZMod p)).orderTop := by
          rw [orderTop_single_wt (one_ne_zero : (1 : ZMod p) ≠ 0)]
        exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul (C_mem_O_sub k) hs1)
      have htot_o : (z₁ * HahnSeries.single (s - 1) 1 + HahnSeries.C k * HahnSeries.single (s - 1) 1).orderTop = wt (-1) :=
        orderTop_add_eq_wt_of_lt hz1v_o ((wt_le_wt.mpr (by omega)).trans hkv_O)
      have hne : z₁ * HahnSeries.single (s - 1) 1 + HahnSeries.C k * HahnSeries.single (s - 1) 1 ≠ 0 :=
        (order_eq_of_orderTop_eq_wt htot_o).1
      exact not_asZero_of_order_neg_not_dvd hne
        (by rw [(order_eq_of_orderTop_eq_wt htot_o).2]; omega)
        (by rw [(order_eq_of_orderTop_eq_wt htot_o).2, dvd_neg]; exact_mod_cast (Fact.out : p.Prime).not_dvd_one) hk
    · have hr_le : z₁.order ≤ (d : ℤ) - 1 := by
        have hp1 : 1 < p := prime_one_lt (p := p)
        have hlt : z₁.orderTop < (z₁ ^ p).orderTop := by
          rw [orderTop_eq_wt_order hz₁_ne, orderTop_pow_of_ne_zero hz₁_ne p, wt_lt_wt]; nlinarith
        have hwp_o : (u * y).orderTop = z₁.orderTop := by
          rw [← hz₁_wp, wp, sub_eq_add_neg, add_comm]
          have hneg_lt : (-z₁).orderTop < (z₁ ^ p).orderTop := by
            simpa [HahnSeries.orderTop_neg] using hlt
          simpa [HahnSeries.orderTop_neg] using HahnSeries.orderTop_add_eq_left hneg_lt
        rw [HahnSeries.orderTop_mul, orderTop_eq_wt_order hu_ne, hyo, ← wt_add,
          orderTop_eq_wt_order hz₁_ne, wt_eq_wt] at hwp_o
        omega
      set r : ℕ := z₁.order.toNat
      have hr_eq : (r : ℤ) = z₁.order := Int.toNat_of_nonneg (by omega)
      have hr_ge1 : 1 ≤ r := by omega
      set v : K p := y⁻¹ * HahnSeries.single (-(r : ℤ)) 1
      have hv_m : v ∈ m_ideal p 1 := by
        change wt 1 ≤ v.orderTop
        dsimp only [v]
        rw [HahnSeries.orderTop_mul, orderTop_inv_eq hy, hord, neg_neg,
          orderTop_single_wt (one_ne_zero : (1 : ZMod p) ≠ 0), ← wt_add, wt_le_wt]; omega
      have hHeis := (heis_iff_exists_zmod hz₁_wp).mp (hforall v hv_m)
      obtain ⟨k, hk⟩ := hHeis
      have hvy : v * y = HahnSeries.single (-(r : ℤ)) 1 := by
        dsimp only [v]; rw [mul_comm y⁻¹, mul_assoc, inv_mul_cancel₀ hy, mul_one]
      rw [add_mul, add_zero, hvy] at hk
      have hz1v_o : (z₁ * HahnSeries.single (-(r : ℤ)) 1).orderTop = wt 0 := by
        rw [HahnSeries.orderTop_mul, orderTop_eq_wt_order hz₁_ne,
          orderTop_single_wt (one_ne_zero : (1 : ZMod p) ≠ 0), ← wt_add, ← hr_eq, add_neg_cancel]
      by_cases hk0 : k = 0
      · subst hk0; simp only [map_zero, zero_mul, add_zero] at hk
        have h0 := coeff_zero_eq_zero_of_asZero_of_mem_O (by change wt 0 ≤ _; rw [hz1v_o]) hk
        have hne : z₁ * HahnSeries.single (-(r : ℤ)) 1 ≠ 0 := (order_eq_of_orderTop_eq_wt hz1v_o).1
        rw [← (order_eq_of_orderTop_eq_wt hz1v_o).2] at h0
        exact coeff_order_ne_zero' hne h0
      · rw [add_comm, C_mul_single, mul_one] at hk
        exact not_asZero_single_neg_add_O hr_ge1 hk0 (by change wt 0 ≤ _; rw [hz1v_o]) hk
  · intro hu
    refine ⟨m_ideal_mono (by omega) hu, fun v hv => ?_⟩
    have huy_m : u * y ∈ m_ideal p d := by
      change wt (d : ℤ) ≤ (u * y).orderTop
      exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hu hyo.ge)
    have hvy_ge : wt (1 - (d : ℤ)) ≤ (v * y).orderTop :=
      (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hv hyo.ge)
    rw [heis_of_mem_m (A := d) (vb := 1 - (d : ℤ)) hd huy_m hvy_ge (by omega)]
    exact ⟨0, by simp [asZero_zero]⟩

/-- Helper: every element of `HeisRightRad p y` lies in `m_ideal p d` (holds for ALL `d ≥ 1`!). -/
private lemma heis_right_radical_subset_m_d {y : K p} {d : ℕ}
    (hy : y ≠ 0) (hord : y.order = -(d : ℤ)) :
    HeisRightRad p y ⊆ m_ideal p d := by
  have hyo : y.orderTop = wt (-(d : ℤ)) := by rw [orderTop_eq_wt_order hy, hord]
  intro v ⟨hv_m1, hforall⟩
  by_contra hnot
  have hv_ne : v ≠ 0 := fun hz => hnot (hz ▸ zero_mem_m_ideal d)
  have hv_lt : v.order < (d : ℤ) := by
    change ¬ wt (d : ℤ) ≤ v.orderTop at hnot
    rw [orderTop_eq_wt_order hv_ne, wt_le_wt] at hnot; omega
  set s : ℕ := ((d : ℤ) - v.order).toNat
  have hs_eq : (s : ℤ) = (d : ℤ) - v.order := Int.toNat_of_nonneg (by omega)
  have hs_ge1 : 1 ≤ s := by omega
  have hvy_o : (v * y).orderTop = wt (-(s : ℤ)) := by
    rw [HahnSeries.orderTop_mul, orderTop_eq_wt_order hv_ne, hyo, ← wt_add]
    congr 1; omega
  have hvy_ne : v * y ≠ 0 := mul_ne_zero hv_ne hy
  have hyinv_o : wt (d : ℤ) ≤ y⁻¹.orderTop := by rw [orderTop_inv_eq hy, hord, neg_neg]
  by_cases hconst : ∃ c : ZMod p, ASEq p (v * y) (HahnSeries.C c)
  · obtain ⟨c, hvyc⟩ := hconst
    have hs_ge2 : 2 ≤ s := by
      by_contra hlt2
      have hs1 : s = 1 := by omega
      have hdiff_o : (v * y - HahnSeries.C c).orderTop = wt (-1) := by
        rw [sub_eq_add_neg]
        have hnegc : wt 0 ≤ (-HahnSeries.C c : K p).orderTop := by
          rw [HahnSeries.orderTop_neg]; exact C_mem_O_sub c
        exact orderTop_add_eq_wt_of_lt (by rw [hvy_o, hs1]; rfl) ((wt_le_wt.mpr (by omega)).trans hnegc)
      have hne : v * y - HahnSeries.C c ≠ 0 := (order_eq_of_orderTop_eq_wt hdiff_o).1
      exact not_asZero_of_order_neg_not_dvd hne
        (by rw [(order_eq_of_orderTop_eq_wt hdiff_o).2]; omega)
        (by rw [(order_eq_of_orderTop_eq_wt hdiff_o).2, dvd_neg]; exact_mod_cast (Fact.out : p.Prime).not_dvd_one) hvyc
    set z₁ : K p := HahnSeries.single ((s - 1 : ℕ) : ℤ) 1
    set u : K p := y⁻¹ * wp p z₁
    have hz₁_o : z₁.orderTop = wt ((s - 1 : ℕ) : ℤ) := orderTop_single_wt (one_ne_zero : (1 : ZMod p) ≠ 0)
    have hwpz_ge : wt ((s - 1 : ℕ) : ℤ) ≤ (wp p z₁).orderTop := by
      refine wt_le_orderTop_sub_same ?_ hz₁_o.ge
      exact (wt_le_wt.mpr (by have := prime_one_lt (p := p); nlinarith)).trans (wt_le_orderTop_pow p hz₁_o.ge)
    have hu_m1 : u ∈ m_ideal p 1 := by
      change wt 1 ≤ u.orderTop
      dsimp only [u]
      exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hyinv_o hwpz_ge)
    have huy : u * y = wp p z₁ := by dsimp only [u]; rw [mul_comm y⁻¹, mul_assoc, inv_mul_cancel₀ hy, mul_one]
    have huR : u ∈ R p y := ⟨hu_m1, z₁, huy.symm⟩
    obtain ⟨k, hk⟩ := (heis_iff_exists_zmod huy.symm).mp (hforall u huR)
    rw [add_mul, add_zero] at hk
    have hk' : ASZero p (z₁ * (v * y) + HahnSeries.C (k * c)) := by
      have hrew : z₁ * (v * y) + HahnSeries.C (k * c) =
          (z₁ * (v * y) + HahnSeries.C k * (v * y)) - HahnSeries.C k * (v * y - HahnSeries.C c) := by
        rw [map_mul]; ring
      rw [hrew]; exact asZero_sub hk (asZero_C_mul k hvyc)
    have hzv_o : (z₁ * (v * y)).orderTop = wt (-1) := by
      rw [HahnSeries.orderTop_mul, hz₁_o, hvy_o, ← wt_add]; congr 1; omega
    have htot_o : (z₁ * (v * y) + HahnSeries.C (k * c)).orderTop = wt (-1) :=
      orderTop_add_eq_wt_of_lt hzv_o ((wt_le_wt.mpr (by omega)).trans (C_mem_O_sub _))
    have hne : z₁ * (v * y) + HahnSeries.C (k * c) ≠ 0 := (order_eq_of_orderTop_eq_wt htot_o).1
    exact not_asZero_of_order_neg_not_dvd hne
      (by rw [(order_eq_of_orderTop_eq_wt htot_o).2]; omega)
      (by rw [(order_eq_of_orderTop_eq_wt htot_o).2, dvd_neg]; exact_mod_cast (Fact.out : p.Prime).not_dvd_one) hk'
  · push Not at hconst
    set z₁ : K p := HahnSeries.single (s : ℤ) 1
    set u : K p := y⁻¹ * wp p z₁
    have hz₁_o : z₁.orderTop = wt (s : ℤ) := orderTop_single_wt (one_ne_zero : (1 : ZMod p) ≠ 0)
    have hwpz_ge : wt (s : ℤ) ≤ (wp p z₁).orderTop := by
      refine wt_le_orderTop_sub_same ?_ hz₁_o.ge
      exact (wt_le_wt.mpr (by have := prime_one_lt (p := p); nlinarith)).trans (wt_le_orderTop_pow p hz₁_o.ge)
    have hu_m1 : u ∈ m_ideal p 1 := by
      change wt 1 ≤ u.orderTop
      dsimp only [u]
      exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hyinv_o hwpz_ge)
    have huy : u * y = wp p z₁ := by dsimp only [u]; rw [mul_comm y⁻¹, mul_assoc, inv_mul_cancel₀ hy, mul_one]
    have huR : u ∈ R p y := ⟨hu_m1, z₁, huy.symm⟩
    obtain ⟨k, hk⟩ := (heis_iff_exists_zmod huy.symm).mp (hforall u huR)
    rw [add_mul, add_zero] at hk
    have hzv_o : (z₁ * (v * y)).orderTop = wt 0 := by
      rw [HahnSeries.orderTop_mul, hz₁_o, hvy_o, ← wt_add, add_neg_cancel]
    have hzv_ne : z₁ * (v * y) ≠ 0 := (order_eq_of_orderTop_eq_wt hzv_o).1
    set c₀ : ZMod p := (z₁ * (v * y)).coeff 0
    have hc₀_ne : c₀ ≠ 0 := by
      dsimp only [c₀]; rw [← (order_eq_of_orderTop_eq_wt hzv_o).2]; exact coeff_order_ne_zero' hzv_ne
    have hsub_m : z₁ * (v * y) - HahnSeries.C c₀ ∈ m_ideal p 1 := by
      rw [mem_m_ideal_iff_coeff_lt_zero]
      intro n hn
      have hn' : n < 0 ∨ n = 0 := by omega
      rcases hn' with hneg | rfl
      · rw [HahnSeries.coeff_sub,
          (mem_O_sub_iff_coeff_neg_zero _).mp (by change wt 0 ≤ _; rw [hzv_o]) n hneg,
          coeff_C_eq, ite_eq_right_iff.mpr (fun h => absurd h (ne_of_lt hneg)), sub_zero]
      · rw [HahnSeries.coeff_sub, coeff_C_eq, ite_eq_left_iff.mpr (fun h => absurd rfl h), sub_self]
    have hlin : ASZero p (HahnSeries.C c₀ + HahnSeries.C k * (v * y)) := by
      have hrew : HahnSeries.C c₀ + HahnSeries.C k * (v * y) =
          (z₁ * (v * y) + HahnSeries.C k * (v * y)) - (z₁ * (v * y) - HahnSeries.C c₀) := by ring
      rw [hrew]; exact asZero_sub hk (asZero_of_mem_m hsub_m)
    by_cases hk0 : k = 0
    · subst hk0; simp only [map_zero, zero_mul, add_zero] at hlin
      have h0 := coeff_zero_eq_zero_of_asZero_of_mem_O (C_mem_O_sub c₀) hlin
      rw [coeff_C_eq] at h0; simp at h0; exact hc₀_ne h0
    · apply hconst (-(k⁻¹ * c₀))
      have hmul := asZero_C_mul k⁻¹ hlin
      have hrew : v * y - HahnSeries.C (-(k⁻¹ * c₀)) =
          HahnSeries.C k⁻¹ * (HahnSeries.C c₀ + HahnSeries.C k * (v * y)) := by
        rw [mul_add, ← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel₀ hk0, map_one, one_mul,
          map_neg, sub_neg_eq_add, add_comm]
      rw [ASEq, hrew]; exact hmul

/-- **Exact Right Radical Theorem, Small-Pole Regime `1 ≤ d ≤ p` (`heis_right_radical_of_le_p`):**
For EVERY prime `p` and EVERY `y ∈ K p \ 𝒪` of pole depth `1 ≤ d ≤ p`, `HeisRightRad p y = 𝔪^d`! -/
theorem heis_right_radical_of_le_p {y : K p} {d : ℕ} (hd : 1 ≤ d) (hdp : d ≤ p)
    (hy : y ≠ 0) (hord : y.order = -(d : ℤ)) :
    HeisRightRad p y = m_ideal p d := by
  have hyo : y.orderTop = wt (-(d : ℤ)) := by rw [orderTop_eq_wt_order hy, hord]
  apply Set.Subset.antisymm (heis_right_radical_subset_m_d hy hord)
  intro v hv
  refine ⟨m_ideal_mono hd hv, fun u huR => ?_⟩
  have huy_m1 : u * y ∈ m_ideal p 1 := by
    by_contra hnot
    have hu_ne : u ≠ 0 := fun hz => hnot (by rw [hz, zero_mul]; exact zero_mem_m_ideal 1)
    have huy_ne : u * y ≠ 0 := mul_ne_zero hu_ne hy
    have huy_le0 : (u * y).order ≤ 0 := by
      change ¬ wt 1 ≤ (u * y).orderTop at hnot
      rw [orderTop_eq_wt_order huy_ne, wt_le_wt] at hnot; omega
    have hu_ge1 : 1 ≤ u.order := by
      have h1 : wt 1 ≤ u.orderTop := huR.1
      rwa [orderTop_eq_wt_order hu_ne, wt_le_wt] at h1
    have huy_ord : (u * y).order = u.order - (d : ℤ) :=
      (order_eq_of_orderTop_eq_wt (by
        rw [HahnSeries.orderTop_mul, orderTop_eq_wt_order hu_ne, hyo, ← wt_add]; rfl)).2
    by_cases h0 : (u * y).order = 0
    · have huyO : u * y ∈ O_sub p := by
        change wt 0 ≤ (u * y).orderTop; rw [orderTop_eq_wt_order huy_ne, h0]
      have hc0 := coeff_zero_eq_zero_of_asZero_of_mem_O huyO huR.2
      rw [← h0] at hc0; exact coeff_order_ne_zero' huy_ne hc0
    · exact not_asZero_of_order_neg_not_dvd huy_ne (by omega)
        (by
          rintro ⟨q, hq⟩
          have hneg : -(d : ℤ) + 1 ≤ (u * y).order := by omega
          have hlt0 : (u * y).order < 0 := by omega
          have hpz : (0 : ℤ) < (p : ℤ) := by exact_mod_cast prime_pos (p := p)
          have hqle : q ≤ -1 := by nlinarith
          have hple : (p : ℤ) * q ≤ -(p : ℤ) := by nlinarith
          omega) huR.2
  have hvy_O : v * y ∈ O_sub p := by
    change wt 0 ≤ (v * y).orderTop
    exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hv hyo.ge)
  rw [heis_of_mem_m (A := 1) (vb := 0) le_rfl huy_m1 hvy_O (by omega)]
  exact ⟨0, by simp [asZero_zero]⟩

/-- **Exact Right Radical Theorem, Generic Regime `d > p` (`heis_right_radical_of_gt_p`):**
For EVERY prime `p` and EVERY `y ∈ K p \ 𝒪` of pole depth `d > p`,
`HeisRightRad p y = 𝔪^{d + (d - 1) / p + 1}` — 100% rigid, depending purely on pole depth `d`! -/
theorem heis_right_radical_of_gt_p {y : K p} {d : ℕ} (hdp : p < d)
    (hy : y ≠ 0) (hord : y.order = -(d : ℤ)) :
    HeisRightRad p y = m_ideal p (d + (d - 1) / p + 1) := by
  have hyo : y.orderTop = wt (-(d : ℤ)) := by rw [orderTop_eq_wt_order hy, hord]
  set m₀ : ℕ := (d - 1) / p
  have hm₀_pos : 1 ≤ m₀ := Nat.div_pos (by omega) (prime_pos (p := p))
  have hpm₀_lt : p * m₀ ≤ d - 1 := Nat.mul_div_le (d - 1) p
  ext v; constructor
  · intro hv_rad
    have hv_md : v ∈ m_ideal p d := heis_right_radical_subset_m_d hy hord hv_rad
    by_contra hnot
    have hv_ne : v ≠ 0 := fun hz => hnot (hz ▸ zero_mem_m_ideal _)
    have hv_ge : (d : ℤ) ≤ v.order := by
      have h1 : wt (d : ℤ) ≤ v.orderTop := hv_md
      rwa [orderTop_eq_wt_order hv_ne, wt_le_wt] at h1
    have hv_le : v.order ≤ (d : ℤ) + (m₀ : ℤ) := by
      change ¬ wt ((d + m₀ + 1 : ℕ) : ℤ) ≤ v.orderTop at hnot
      rw [orderTop_eq_wt_order hv_ne, wt_le_wt] at hnot; omega
    have hyinv_o : wt (d : ℤ) ≤ y⁻¹.orderTop := by rw [orderTop_inv_eq hy, hord, neg_neg]
    by_cases hvd : v.order = (d : ℤ)
    · set z₁ : K p := HahnSeries.single (-1) 1
      set u : K p := y⁻¹ * wp p z₁
      have hz₁_o : z₁.orderTop = wt (-1) := orderTop_single_wt (one_ne_zero : (1 : ZMod p) ≠ 0)
      have hwpz_ge : wt (-(p : ℤ)) ≤ (wp p z₁).orderTop := by
        refine wt_le_orderTop_sub_same ?_ ((wt_le_wt.mpr (by have := prime_one_lt (p := p); omega)).trans hz₁_o.ge)
        simpa using wt_le_orderTop_pow p hz₁_o.ge
      have hu_m1 : u ∈ m_ideal p 1 := by
        change wt 1 ≤ u.orderTop; dsimp only [u]
        exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hyinv_o hwpz_ge)
      have huy : u * y = wp p z₁ := by dsimp only [u]; rw [mul_comm y⁻¹, mul_assoc, inv_mul_cancel₀ hy, mul_one]
      have huR : u ∈ R p y := ⟨hu_m1, z₁, huy.symm⟩
      obtain ⟨k, hk⟩ := (heis_iff_exists_zmod huy.symm).mp (hv_rad.2 u huR)
      rw [add_mul, add_zero] at hk
      have hvy_o : (v * y).orderTop = wt 0 := by
        rw [HahnSeries.orderTop_mul, orderTop_eq_wt_order hv_ne, hvd, hyo, ← wt_add, add_neg_cancel]
      have hzv_o : (z₁ * (v * y)).orderTop = wt (-1) := by
        rw [HahnSeries.orderTop_mul, hz₁_o, hvy_o, ← wt_add]; rfl
      have hkv_O : HahnSeries.C k * (v * y) ∈ O_sub p := mul_mem_O_sub (C_mem_O_sub k) (by change wt 0 ≤ _; rw [hvy_o])
      have htot_o : (z₁ * (v * y) + HahnSeries.C k * (v * y)).orderTop = wt (-1) :=
        orderTop_add_eq_wt_of_lt hzv_o ((wt_le_wt.mpr (by omega)).trans hkv_O)
      have hne : z₁ * (v * y) + HahnSeries.C k * (v * y) ≠ 0 := (order_eq_of_orderTop_eq_wt htot_o).1
      exact not_asZero_of_order_neg_not_dvd hne
        (by rw [(order_eq_of_orderTop_eq_wt htot_o).2]; omega)
        (by rw [(order_eq_of_orderTop_eq_wt htot_o).2, dvd_neg]; exact_mod_cast (Fact.out : p.Prime).not_dvd_one) hk
    · set m : ℕ := (v.order - (d : ℤ)).toNat
      have hm_eq : (m : ℤ) = v.order - (d : ℤ) := Int.toNat_of_nonneg (by omega)
      have hm_ge1 : 1 ≤ m := by omega
      have hm_le : m ≤ m₀ := by omega
      have hpm_lt : p * m ≤ d - 1 := (Nat.mul_le_mul_left p hm_le).trans hpm₀_lt
      set z₁ : K p := HahnSeries.single (-(m : ℤ)) 1
      set u : K p := y⁻¹ * wp p z₁
      have hz₁_o : z₁.orderTop = wt (-(m : ℤ)) := orderTop_single_wt (one_ne_zero : (1 : ZMod p) ≠ 0)
      have hwpz_ge : wt (-((p * m : ℕ) : ℤ)) ≤ (wp p z₁).orderTop := by
        refine wt_le_orderTop_sub_same ?_ ((wt_le_wt.mpr (by
          have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le; push_cast; nlinarith)).trans hz₁_o.ge)
        simpa [Nat.cast_mul] using wt_le_orderTop_pow p hz₁_o.ge
      have hu_m1 : u ∈ m_ideal p 1 := by
        change wt 1 ≤ u.orderTop; dsimp only [u]
        exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hyinv_o hwpz_ge)
      have huy : u * y = wp p z₁ := by dsimp only [u]; rw [mul_comm y⁻¹, mul_assoc, inv_mul_cancel₀ hy, mul_one]
      have huR : u ∈ R p y := ⟨hu_m1, z₁, huy.symm⟩
      obtain ⟨k, hk⟩ := (heis_iff_exists_zmod huy.symm).mp (hv_rad.2 u huR)
      rw [add_mul, add_zero] at hk
      have hvy_o : (v * y).orderTop = wt (m : ℤ) := by
        rw [HahnSeries.orderTop_mul, orderTop_eq_wt_order hv_ne, hyo, ← wt_add]; congr 1; omega
      have hkv_m1 : HahnSeries.C k * (v * y) ∈ m_ideal p 1 := by
        change wt 1 ≤ _
        exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul (C_mem_O_sub k) hvy_o.ge)
      have hzv_o : (z₁ * (v * y)).orderTop = wt 0 := by
        rw [HahnSeries.orderTop_mul, hz₁_o, hvy_o, ← wt_add, neg_add_cancel]
      have htot_o : (z₁ * (v * y) + HahnSeries.C k * (v * y)).orderTop = wt 0 :=
        orderTop_add_eq_wt_of_lt hzv_o ((wt_le_wt.mpr (by omega)).trans hkv_m1)
      have hne : z₁ * (v * y) + HahnSeries.C k * (v * y) ≠ 0 := (order_eq_of_orderTop_eq_wt htot_o).1
      have h0 := coeff_zero_eq_zero_of_asZero_of_mem_O (by change wt 0 ≤ _; rw [htot_o]) hk
      rw [← (order_eq_of_orderTop_eq_wt htot_o).2] at h0
      exact coeff_order_ne_zero' hne h0
  · intro hv
    refine ⟨m_ideal_mono (by omega) hv, fun u huR => ?_⟩
    obtain ⟨z₁, hz₁⟩ := huR.2
    have huy_ge : wt (-((d - 1 : ℕ) : ℤ)) ≤ (u * y).orderTop := by
      have hmul := wt_le_orderTop_mul huR.1 hyo.ge
      exact (wt_le_wt.mpr (by omega)).trans hmul
    have hz₁_ge : wt (-(m₀ : ℤ)) ≤ z₁.orderTop := orderTop_wp_root_bound hz₁ huy_ge
    have hvy_ge : wt ((m₀ + 1 : ℕ) : ℤ) ≤ (v * y).orderTop :=
      (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hv hyo.ge)
    have hzv_m1 : z₁ * (v * y) ∈ m_ideal p 1 := by
      change wt 1 ≤ (z₁ * (v * y)).orderTop
      exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hz₁_ge hvy_ge)
    obtain ⟨z₂, hz₂⟩ := asZero_of_mem_m hzv_m1
    exact ⟨z₁, z₂, hz₁, by simpa using hz₂⟩

end HeisenbergBilinearRadicals

/-! ### Section 4: Frobenius-Power & Perturbation Helpers -/

section FrobeniusPowerHelpers

variable {p : ℕ} [Fact p.Prime]

/-- Exact telescoping identity for `wp p`:
`wp p (∑ j ∈ Finset.range k, x ^ (p ^ j)) = x ^ (p ^ k) - x`! -/
theorem wp_telescoping_pow (x : K p) (k : ℕ) :
    wp p (∑ j ∈ Finset.range k, x ^ (p ^ j)) = x ^ (p ^ k) - x := by
  induction k with
  | zero => simp [wp_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, wp_add, ih]
    dsimp [wp]
    rw [← pow_mul, ← pow_succ]
    ring

/-- Explicit 2-step telescoping identity `wp p (x ^ p + x) = x ^ (p ^ 2) - x`. -/
lemma wp_telescoping_two (x : K p) :
    wp p (x ^ p + x) = x ^ (p ^ 2) - x := by
  have h := wp_telescoping_pow x 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    pow_zero, pow_one, pow_one, add_comm] at h
  exact h

/-- Explicit 3-step telescoping identity `wp p (x ^ (p ^ 2) + x ^ p + x) = x ^ (p ^ 3) - x`. -/
lemma wp_telescoping_three (x : K p) :
    wp p (x ^ (p ^ 2) + x ^ p + x) = x ^ (p ^ 3) - x := by
  have h := wp_telescoping_pow x 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, pow_zero, pow_one, pow_one] at h
  simpa [add_assoc, add_comm, add_left_comm] using h

/-- Exact `ASZero p (x ^ (p ^ k) - x)` for all `x : K p` and `k : ℕ`. -/
lemma asZero_pow_p_pow_sub (x : K p) (k : ℕ) : ASZero p (x ^ (p ^ k) - x) :=
  ⟨∑ j ∈ Finset.range k, x ^ (p ^ j), wp_telescoping_pow x k⟩

/-- Exact perturbation bound on reciprocals: if `w₀.orderTop = wt a` and `wt b ≤ η.orderTop`
with `a < b`, then `(w₀ + η) ≠ 0`, `(w₀ + η).orderTop = wt a`, and
`wt (b - 2 * a) ≤ ((w₀ + η)⁻¹ - w₀⁻¹).orderTop`! -/
lemma orderTop_inv_sub_inv {w₀ η : K p} {a b : ℤ}
    (hw₀ : w₀.orderTop = wt a) (hη : wt b ≤ η.orderTop) (hab : a < b) :
    w₀ + η ≠ 0 ∧ (w₀ + η).orderTop = wt a ∧ wt (b - 2 * a) ≤ ((w₀ + η)⁻¹ - w₀⁻¹).orderTop := by
  have hw₀_ne : w₀ ≠ 0 := (order_eq_of_orderTop_eq_wt hw₀).1
  have hsum_o : (w₀ + η).orderTop = wt a :=
    orderTop_add_eq_wt_of_lt hw₀ ((wt_le_wt.mpr (by omega)).trans hη)
  have hsum_ne : w₀ + η ≠ 0 := (order_eq_of_orderTop_eq_wt hsum_o).1
  refine ⟨hsum_ne, hsum_o, ?_⟩
  have hid : (w₀ + η)⁻¹ - w₀⁻¹ = -(η * (w₀ + η)⁻¹ * w₀⁻¹) := by
    field_simp [hsum_ne, hw₀_ne]; ring
  rw [hid, HahnSeries.orderTop_neg]
  have hinv1 : ((w₀ + η)⁻¹).orderTop = wt (-a) := by
    rw [orderTop_inv_eq hsum_ne, (order_eq_of_orderTop_eq_wt hsum_o).2]
  have hinv2 : (w₀⁻¹).orderTop = wt (-a) := by
    rw [orderTop_inv_eq hw₀_ne, (order_eq_of_orderTop_eq_wt hw₀).2]
  have hmul := wt_le_orderTop_mul (wt_le_orderTop_mul hη hinv1.ge) hinv2.ge
  exact (wt_le_wt.mpr (by omega)).trans hmul

end FrobeniusPowerHelpers

/-! ### Section 5: Probe 3 — Decisive Kill via Hierarchical Two-Scale Heisenberg Decoupling -/

section TwoScaleHeisenbergDecoupling

variable {p : ℕ} [Fact p.Prime]

/-! Pure integer polynomial margin helpers (isolated from `HahnSeries` context for fast elaboration). -/

private lemma pow_int_ge_one {p : ℕ} (hp : 2 ≤ p) (k : ℕ) : (1 : ℤ) ≤ (p : ℤ) ^ k :=
  one_le_pow₀ (by omega)

private lemma poly_3p3_sub_p {p : ℕ} (hp : 2 ≤ p) : (1 : ℤ) ≤ 3 * (p : ℤ) ^ 3 - (p : ℤ) := by
  have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hsq : (4 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
  have hrew : 3 * (p : ℤ) ^ 3 - (p : ℤ) = (p : ℤ) * (3 * (p : ℤ) ^ 2 - 1) := by ring
  rw [hrew]; nlinarith

private lemma poly_p_le_p5_3p4_m_p2 {p : ℕ} (hp : 2 ≤ p) :
    (p : ℤ) ≤ (p : ℤ) ^ 5 + 3 * (p : ℤ) ^ 4 - (p : ℤ) ^ 2 := by
  have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hsq : (4 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
  have h3 : (8 : ℤ) ≤ (p : ℤ) ^ 3 := by nlinarith
  have h4 : (16 : ℤ) ≤ (p : ℤ) ^ 4 := by nlinarith
  have hrew : (p : ℤ) ^ 5 + 3 * (p : ℤ) ^ 4 - (p : ℤ) ^ 2 =
      (p : ℤ) ^ 2 * ((p : ℤ) ^ 3 + 3 * (p : ℤ) ^ 2 - 1) := by ring
  rw [hrew]; nlinarith

private lemma poly_eta1_pos {p d₀ : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d₀) :
    (1 : ℤ) ≤ (((p ^ 5 : ℕ) : ℤ) - 3 * ((p ^ 3 : ℕ) : ℤ) + (p : ℤ)) * (d₀ : ℤ) := by
  have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hdz : (1 : ℤ) ≤ (d₀ : ℤ) := by exact_mod_cast hd
  have hsq : (4 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
  have h1 : (5 : ℤ) ≤ ((p : ℤ) ^ 2 - 3) * (p : ℤ) ^ 2 + 1 := by nlinarith
  have h2 : (10 : ℤ) ≤ (p : ℤ) * (((p : ℤ) ^ 2 - 3) * (p : ℤ) ^ 2 + 1) := by nlinarith
  have heq : (((p ^ 5 : ℕ) : ℤ) - 3 * ((p ^ 3 : ℕ) : ℤ) + (p : ℤ)) =
      (p : ℤ) * (((p : ℤ) ^ 2 - 3) * (p : ℤ) ^ 2 + 1) := by push_cast; ring
  rw [heq]; nlinarith

private lemma poly_eta1_kp7_pos {p d₀ : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d₀) :
    (1 : ℤ) ≤ (((p ^ 7 : ℕ) : ℤ) - 3 * ((p ^ 5 : ℕ) : ℤ) + ((p ^ 3 : ℕ) : ℤ)) * (d₀ : ℤ) := by
  have h1 := poly_eta1_pos hp hd
  have hsq : (1 : ℤ) ≤ (p : ℤ) ^ 2 := pow_int_ge_one hp 2
  have heq : (((p ^ 7 : ℕ) : ℤ) - 3 * ((p ^ 5 : ℕ) : ℤ) + ((p ^ 3 : ℕ) : ℤ)) * (d₀ : ℤ) =
      (p : ℤ) ^ 2 * ((((p ^ 5 : ℕ) : ℤ) - 3 * ((p ^ 3 : ℕ) : ℤ) + (p : ℤ)) * (d₀ : ℤ)) := by
    push_cast; ring
  rw [heq]; nlinarith

private lemma poly_deltaB_pos {p d₀ : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d₀) :
    (1 : ℤ) ≤ (((p ^ 7 : ℕ) : ℤ) - ((p ^ 5 : ℕ) : ℤ) - 3 * ((p ^ 4 : ℕ) : ℤ) + ((p ^ 2 : ℕ) : ℤ)) * (d₀ : ℤ) := by
  have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hdz : (1 : ℤ) ≤ (d₀ : ℤ) := by exact_mod_cast hd
  have hsq : (4 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
  have h3 : (3 : ℤ) ≤ (p : ℤ) ^ 3 - (p : ℤ) - 3 := by
    have : (p : ℤ) ^ 3 - (p : ℤ) - 3 = (p : ℤ) * ((p : ℤ) ^ 2 - 1) - 3 := by ring
    rw [this]; nlinarith
  have h5 : (13 : ℤ) ≤ (p : ℤ) ^ 2 * ((p : ℤ) ^ 3 - (p : ℤ) - 3) + 1 := by nlinarith
  have h7 : (52 : ℤ) ≤ (p : ℤ) ^ 2 * ((p : ℤ) ^ 2 * ((p : ℤ) ^ 3 - (p : ℤ) - 3) + 1) := by nlinarith
  have heq : (((p ^ 7 : ℕ) : ℤ) - ((p ^ 5 : ℕ) : ℤ) - 3 * ((p ^ 4 : ℕ) : ℤ) + ((p ^ 2 : ℕ) : ℤ)) =
      (p : ℤ) ^ 2 * ((p : ℤ) ^ 2 * ((p : ℤ) ^ 3 - (p : ℤ) - 3) + 1) := by push_cast; ring
  rw [heq]; nlinarith

private lemma poly_k_p2_sub_1_pos {p d₀ : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d₀) (c : ℤ) (hc : 1 ≤ c) (e : ℕ) :
    (1 : ℤ) ≤ (c * (p : ℤ) ^ 2 - 1) * (p : ℤ) ^ e * (d₀ : ℤ) := by
  have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hdz : (1 : ℤ) ≤ (d₀ : ℤ) := by exact_mod_cast hd
  have hsq : (4 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
  have he : (1 : ℤ) ≤ (p : ℤ) ^ e := pow_int_ge_one hp e
  have h1 : (3 : ℤ) ≤ c * (p : ℤ) ^ 2 - 1 := by nlinarith
  have h2 : (3 : ℤ) ≤ (c * (p : ℤ) ^ 2 - 1) * (p : ℤ) ^ e := by nlinarith
  nlinarith

private lemma poly_p2_sub_p_sub_1_pos {p d₀ : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d₀) (e : ℕ) :
    (1 : ℤ) ≤ ((p : ℤ) ^ 2 - (p : ℤ) - 1) * (p : ℤ) ^ e * (d₀ : ℤ) := by
  have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hdz : (1 : ℤ) ≤ (d₀ : ℤ) := by exact_mod_cast hd
  have he : (1 : ℤ) ≤ (p : ℤ) ^ e := pow_int_ge_one hp e
  have h1 : (1 : ℤ) ≤ (p : ℤ) ^ 2 - (p : ℤ) - 1 := by nlinarith
  have h2 : (1 : ℤ) ≤ ((p : ℤ) ^ 2 - (p : ℤ) - 1) * (p : ℤ) ^ e := by nlinarith
  nlinarith

private lemma nat_pow_sub_ge_one {p : ℕ} (hp : 2 ≤ p) (e : ℕ) : 1 ≤ p ^ (e + 2) - p ^ e := by
  have hpe : 1 ≤ p ^ e := Nat.one_le_pow e p (by omega)
  have hsq : 4 ≤ p ^ 2 := by nlinarith
  have hmul : p ^ (e + 2) = p ^ 2 * p ^ e := by rw [pow_add, mul_comm]
  rw [hmul]
  have h4 : 4 * p ^ e ≤ p ^ 2 * p ^ e := Nat.mul_le_mul_right (p ^ e) hsq
  omega

private lemma poly_p_le_R3 {p : ℕ} (hp : 2 ≤ p) :
    (p : ℤ) ≤ 3 * (p : ℤ) ^ 7 + 3 * (p : ℤ) ^ 6 - (p : ℤ) ^ 5 - (p : ℤ) ^ 4 := by
  have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hsq : (4 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
  have h4 : (16 : ℤ) ≤ (p : ℤ) ^ 4 := by
    have : (p : ℤ) ^ 4 = (p : ℤ) ^ 2 * (p : ℤ) ^ 2 := by ring
    rw [this]; nlinarith
  have h1 : (33 : ℤ) ≤ 3 * (p : ℤ) ^ 3 + 3 * (p : ℤ) ^ 2 - (p : ℤ) - 1 := by
    have : 3 * (p : ℤ) ^ 3 + 3 * (p : ℤ) ^ 2 - (p : ℤ) - 1 =
        (p : ℤ) * (3 * (p : ℤ) ^ 2 - 1) + (3 * (p : ℤ) ^ 2 - 1) := by ring
    rw [this]; nlinarith
  have hrew : 3 * (p : ℤ) ^ 7 + 3 * (p : ℤ) ^ 6 - (p : ℤ) ^ 5 - (p : ℤ) ^ 4 =
      (p : ℤ) ^ 4 * (3 * (p : ℤ) ^ 3 + 3 * (p : ℤ) ^ 2 - (p : ℤ) - 1) := by ring
  have hp4 : (p : ℤ) ≤ (p : ℤ) ^ 4 := by
    have : (p : ℤ) ^ 4 = (p : ℤ) * ((p : ℤ) * (p : ℤ) ^ 2) := by ring
    have h3 : (8 : ℤ) ≤ (p : ℤ) * (p : ℤ) ^ 2 := by nlinarith
    rw [this]; nlinarith
  rw [hrew]; nlinarith

private lemma poly_deltaA_margin_u2 {p d₀ : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d₀) :
    (1 : ℤ) ≤
      (3 * ((p ^ 10 : ℕ) : ℤ) - 3 * ((p ^ 9 : ℕ) : ℤ) - ((p ^ 8 : ℕ) : ℤ) - 2 * ((p ^ 7 : ℕ) : ℤ) -
        3 * ((p ^ 6 : ℕ) : ℤ) + ((p ^ 5 : ℕ) : ℤ) + ((p ^ 4 : ℕ) : ℤ)) * (d₀ : ℤ) := by
  have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hdz : (1 : ℤ) ≤ (d₀ : ℤ) := by exact_mod_cast hd
  have hsq : (4 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
  have h3 : (8 : ℤ) ≤ (p : ℤ) ^ 3 := by nlinarith
  have hfac : (0 : ℤ) ≤ 3 * (p : ℤ) ^ 3 + 3 * (p : ℤ) ^ 2 + 5 * (p : ℤ) + 8 := by nlinarith
  have hpoly : (13 : ℤ) ≤ 3 * (p : ℤ) ^ 4 - 3 * (p : ℤ) ^ 3 - (p : ℤ) ^ 2 - 2 * (p : ℤ) - 3 := by
    have : 3 * (p : ℤ) ^ 4 - 3 * (p : ℤ) ^ 3 - (p : ℤ) ^ 2 - 2 * (p : ℤ) - 3 =
        ((p : ℤ) - 2) * (3 * (p : ℤ) ^ 3 + 3 * (p : ℤ) ^ 2 + 5 * (p : ℤ) + 8) + 13 := by ring
    rw [this]; nlinarith
  have hp6 : (1 : ℤ) ≤ (p : ℤ) ^ 6 := pow_int_ge_one hp 6
  have hp45 : (0 : ℤ) ≤ (p : ℤ) ^ 5 + (p : ℤ) ^ 4 := by positivity
  have hmain : (13 : ℤ) ≤ (p : ℤ) ^ 6 * (3 * (p : ℤ) ^ 4 - 3 * (p : ℤ) ^ 3 - (p : ℤ) ^ 2 - 2 * (p : ℤ) - 3) +
      ((p : ℤ) ^ 5 + (p : ℤ) ^ 4) := by nlinarith
  have heq : 3 * ((p ^ 10 : ℕ) : ℤ) - 3 * ((p ^ 9 : ℕ) : ℤ) - ((p ^ 8 : ℕ) : ℤ) - 2 * ((p ^ 7 : ℕ) : ℤ) -
      3 * ((p ^ 6 : ℕ) : ℤ) + ((p ^ 5 : ℕ) : ℤ) + ((p ^ 4 : ℕ) : ℤ) =
      (p : ℤ) ^ 6 * (3 * (p : ℤ) ^ 4 - 3 * (p : ℤ) ^ 3 - (p : ℤ) ^ 2 - 2 * (p : ℤ) - 3) +
      ((p : ℤ) ^ 5 + (p : ℤ) ^ 4) := by push_cast; ring
  rw [heq]; nlinarith

private lemma poly_deltaA_margin_y {p d₀ : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d₀) :
    (1 : ℤ) ≤
      (2 * ((p ^ 10 : ℕ) : ℤ) - ((p ^ 8 : ℕ) : ℤ) - 3 * ((p ^ 7 : ℕ) : ℤ) -
        3 * ((p ^ 6 : ℕ) : ℤ) + ((p ^ 5 : ℕ) : ℤ) + ((p ^ 4 : ℕ) : ℤ)) * (d₀ : ℤ) := by
  have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hdz : (1 : ℤ) ≤ (d₀ : ℤ) := by exact_mod_cast hd
  have hsq : (4 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
  have h3 : (8 : ℤ) ≤ (p : ℤ) ^ 3 := by nlinarith
  have hfac : (0 : ℤ) ≤ 2 * (p : ℤ) ^ 3 + 4 * (p : ℤ) ^ 2 + 7 * (p : ℤ) + 11 := by nlinarith
  have hpoly : (19 : ℤ) ≤ 2 * (p : ℤ) ^ 4 - (p : ℤ) ^ 2 - 3 * (p : ℤ) - 3 := by
    have : 2 * (p : ℤ) ^ 4 - (p : ℤ) ^ 2 - 3 * (p : ℤ) - 3 =
        ((p : ℤ) - 2) * (2 * (p : ℤ) ^ 3 + 4 * (p : ℤ) ^ 2 + 7 * (p : ℤ) + 11) + 19 := by ring
    rw [this]; nlinarith
  have hp6 : (1 : ℤ) ≤ (p : ℤ) ^ 6 := pow_int_ge_one hp 6
  have hp45 : (0 : ℤ) ≤ (p : ℤ) ^ 5 + (p : ℤ) ^ 4 := by positivity
  have hmain : (19 : ℤ) ≤ (p : ℤ) ^ 6 * (2 * (p : ℤ) ^ 4 - (p : ℤ) ^ 2 - 3 * (p : ℤ) - 3) +
      ((p : ℤ) ^ 5 + (p : ℤ) ^ 4) := by nlinarith
  have heq : 2 * ((p ^ 10 : ℕ) : ℤ) - ((p ^ 8 : ℕ) : ℤ) - 3 * ((p ^ 7 : ℕ) : ℤ) -
      3 * ((p ^ 6 : ℕ) : ℤ) + ((p ^ 5 : ℕ) : ℤ) + ((p ^ 4 : ℕ) : ℤ) =
      (p : ℤ) ^ 6 * (2 * (p : ℤ) ^ 4 - (p : ℤ) ^ 2 - 3 * (p : ℤ) - 3) +
      ((p : ℤ) ^ 5 + (p : ℤ) ^ 4) := by push_cast; ring
  rw [heq]; nlinarith

/-- **Two-Scale Non-Abelian Heisenberg Decoupling on `K^{p^7} \ 𝒪` (`heis_twoscale_2eq_Kp7`):**
For **EVERY** prime `p ≥ 2`, **EVERY** `y = y₀ ^ (p ^ 7) ∈ K^{p^7} \ 𝒪` with `y₀.order = -d₀`
(`d₀ ≥ 1`, so `y.order = -p^7 d₀`), and **EVERY** pair of arbitrary targets `c₁, c₂ : K p` with pole
depths `≤ B < p * d₀`:
there exists a **SINGLE** witness `w ∈ K p` (`w ≠ 0`, at collision scale `v(w) = -(2 - 1/p^2) d`)
simultaneously solving ALL THREE non-abelian Heisenberg equations:
1. `Heis p (w * y) y c₁` (linear Heisenberg),
2. `Heis p (w⁻¹ * y) y c₂` (reciprocal Heisenberg),
3. `Heis p (w⁻¹ * y) (w⁻¹ * y) 0` (reciprocal self-coupled Heisenberg)! -/
theorem heis_twoscale_2eq_Kp7 {y₀ : K p} {d₀ B : ℕ} (hd₀ : 1 ≤ d₀) (hy₀ : y₀ ≠ 0)
    (hord₀ : y₀.order = -(d₀ : ℤ))
    {c₁ c₂ : K p} (hB : B < p * d₀)
    (hc₁ : wt (-(B : ℤ)) ≤ c₁.orderTop) (hc₂ : wt (-(B : ℤ)) ≤ c₂.orderTop) :
    let y : K p := y₀ ^ (p ^ 7)
    ∃ w : K p, w ≠ 0 ∧
      Heis p (w * y) y c₁ ∧
      Heis p (w⁻¹ * y) y c₂ ∧
      Heis p (w⁻¹ * y) (w⁻¹ * y) 0 := by
  dsimp only
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hBz : (B : ℤ) < (p : ℤ) * (d₀ : ℤ) := by exact_mod_cast hB
  set y : K p := y₀ ^ (p ^ 7)
  have hy_ne : y ≠ 0 := pow_ne_zero (p ^ 7) hy₀
  have hy_o : y.orderTop = wt (-(((p ^ 7 : ℕ) : ℤ) * (d₀ : ℤ))) := by
    dsimp only [y]; rw [orderTop_pow_of_ne_zero hy₀ (p ^ 7), hord₀]; congr 1; ring
  have hyinv_o : wt (((p ^ 7 : ℕ) : ℤ) * (d₀ : ℤ)) ≤ y⁻¹.orderTop := by
    rw [orderTop_inv_eq hy_ne, (order_eq_of_orderTop_eq_wt hy_o).2, neg_neg]
  set y_r : K p := y₀ ^ (p ^ 3)
  set y_q : K p := y₀ ^ (p ^ 5)
  have hy_r_ne : y_r ≠ 0 := pow_ne_zero _ hy₀
  have hy_q_ne : y_q ≠ 0 := pow_ne_zero _ hy₀
  have hy_from_r : y = y_r ^ (p ^ 4) := by dsimp only [y, y_r]; rw [← pow_mul, ← pow_add]
  have hy_from_q : y = y_q ^ (p ^ 2) := by dsimp only [y, y_q]; rw [← pow_mul, ← pow_add]
  set S_r : K p := wp p (HahnSeries.single (-(d₀ : ℤ)) 1) + c₂
  have hwp_d₀_o : (wp p (HahnSeries.single (-(d₀ : ℤ)) (1 : ZMod p))).orderTop = wt (-((p : ℤ) * (d₀ : ℤ))) := by
    dsimp [wp]
    have h1 : (HahnSeries.single (-(d₀ : ℤ)) (1 : ZMod p)) ≠ 0 :=
      (order_eq_of_orderTop_eq_wt (orderTop_single_wt (one_ne_zero : (1 : ZMod p) ≠ 0))).1
    have hp_o : ((HahnSeries.single (-(d₀ : ℤ)) (1 : ZMod p)) ^ p).orderTop = wt (-((p : ℤ) * (d₀ : ℤ))) := by
      rw [orderTop_pow_of_ne_zero h1 p, (order_eq_of_orderTop_eq_wt (orderTop_single_wt (one_ne_zero : (1 : ZMod p) ≠ 0))).2]
      congr 1; ring
    have hgap : (1 : ℤ) ≤ ((p : ℤ) - 1) * (d₀ : ℤ) := by
      have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp2
      have hdz : (1 : ℤ) ≤ (d₀ : ℤ) := by exact_mod_cast hd₀
      nlinarith
    exact orderTop_sub_eq_wt_of_lt hp_o
      (by rw [orderTop_single_wt (one_ne_zero : (1 : ZMod p) ≠ 0), wt_le_wt]; linarith)
  have hSr_o : S_r.orderTop = wt (-((p : ℤ) * (d₀ : ℤ))) :=
    orderTop_add_eq_wt_of_lt hwp_d₀_o ((wt_le_wt.mpr (by omega)).trans hc₂)
  have hSr_ne : S_r ≠ 0 := (order_eq_of_orderTop_eq_wt hSr_o).1
  set w₀_r : K p := y_r ^ 2 * S_r⁻¹
  set w₀ : K p := w₀_r ^ (p ^ 4)
  have hw₀r_ne : w₀_r ≠ 0 := mul_ne_zero (pow_ne_zero 2 hy_r_ne) (inv_ne_zero hSr_ne)
  have hy_r_o : y_r.orderTop = wt (-(((p ^ 3 : ℕ) : ℤ) * (d₀ : ℤ))) := by
    dsimp only [y_r]; rw [orderTop_pow_of_ne_zero hy₀ (p ^ 3), hord₀]; congr 1; ring
  have hw₀r_o : w₀_r.orderTop = wt (-((2 * ((p ^ 3 : ℕ) : ℤ) - (p : ℤ)) * (d₀ : ℤ))) := by
    dsimp only [w₀_r]
    rw [HahnSeries.orderTop_mul, orderTop_pow_of_ne_zero hy_r_ne 2,
      (order_eq_of_orderTop_eq_wt hy_r_o).2, orderTop_inv_eq hSr_ne, (order_eq_of_orderTop_eq_wt hSr_o).2, ← wt_add]
    congr 1; ring
  have hw₀_o : w₀.orderTop = wt (-((2 * ((p ^ 7 : ℕ) : ℤ) - ((p ^ 5 : ℕ) : ℤ)) * (d₀ : ℤ))) := by
    dsimp only [w₀]
    rw [orderTop_pow_of_ne_zero hw₀r_ne (p ^ 4), (order_eq_of_orderTop_eq_wt hw₀r_o).2]
    congr 1; push_cast; ring
  set A_r : K p := w₀_r * y_r
  have hAr_o : A_r.orderTop = wt (-((3 * ((p ^ 3 : ℕ) : ℤ) - (p : ℤ)) * (d₀ : ℤ))) := by
    dsimp only [A_r]; rw [HahnSeries.orderTop_mul, hw₀r_o, hy_r_o, ← wt_add]; congr 1; ring
  have hAr_ne : A_r ≠ 0 := mul_ne_zero hw₀r_ne hy_r_ne
  set η₁_q : K p := -(y_q⁻¹ * A_r)
  set η₁ : K p := η₁_q ^ (p ^ 2)
  have hy_q_o : y_q.orderTop = wt (-(((p ^ 5 : ℕ) : ℤ) * (d₀ : ℤ))) := by
    dsimp only [y_q]; rw [orderTop_pow_of_ne_zero hy₀ (p ^ 5), hord₀]; congr 1; ring
  have hη₁q_o : η₁_q.orderTop = wt ((((p ^ 5 : ℕ) : ℤ) - 3 * ((p ^ 3 : ℕ) : ℤ) + (p : ℤ)) * (d₀ : ℤ)) := by
    dsimp only [η₁_q]
    rw [HahnSeries.orderTop_neg, HahnSeries.orderTop_mul, orderTop_inv_eq hy_q_ne,
      (order_eq_of_orderTop_eq_wt hy_q_o).2, hAr_o, ← wt_add]
    congr 1; ring
  have hη₁q_ne : η₁_q ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hy_q_ne) hAr_ne)
  have hη₁_o : η₁.orderTop = wt ((((p ^ 7 : ℕ) : ℤ) - 3 * ((p ^ 5 : ℕ) : ℤ) + ((p ^ 3 : ℕ) : ℤ)) * (d₀ : ℤ)) := by
    dsimp only [η₁]
    rw [orderTop_pow_of_ne_zero hη₁q_ne (p ^ 2), (order_eq_of_orderTop_eq_wt hη₁q_o).2]
    congr 1; push_cast; ring
  have hη₁_pos_val := poly_eta1_kp7_pos hp2 hd₀
  set w₁ : K p := w₀ + η₁
  set u₁_q : K p := A_r ^ p + A_r
  set u₁ : K p := u₁_q ^ (p ^ 2)
  have hu₁_wp : wp p u₁ = w₁ * y := by
    have : CharP (K p) p := charP_Kp p
    have hstep1 : wp p u₁_q = A_r ^ (p ^ 2) - A_r := wp_telescoping_two A_r
    have hwp_pow : ∀ (x : K p) (n : ℕ), wp p (x ^ (p ^ n)) = (wp p x) ^ (p ^ n) := by
      intro x n; induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, pow_mul, wp_pow_p, ih, ← pow_mul, ← pow_succ]
    dsimp only [u₁]
    rw [hwp_pow u₁_q 2, hstep1]
    have hsub_pow : (A_r ^ (p ^ 2) - A_r) ^ (p ^ 2) = A_r ^ (p ^ 4) - A_r ^ (p ^ 2) := by
      rw [show (p ^ 2 : ℕ) = p * p by ring, pow_mul, sub_pow_char, sub_pow_char, ← pow_mul, ← pow_mul, ← pow_mul]
      congr 1; congr 1; ring
    rw [hsub_pow]
    have hw₀y : w₀ * y = A_r ^ (p ^ 4) := by
      dsimp only [w₀, A_r]; rw [hy_from_r, ← mul_pow]
    have hη₁y : η₁ * y = -(A_r ^ (p ^ 2)) := by
      dsimp only [η₁, η₁_q]
      rw [hy_from_q, ← mul_pow, neg_mul, mul_assoc, mul_comm A_r y_q, ← mul_assoc,
        inv_mul_cancel₀ hy_q_ne, one_mul]
      have hneg : (-A_r) ^ (p ^ 2) = -(A_r ^ (p ^ 2)) := by
        rw [show (-A_r) = 0 - A_r by ring, show (p ^ 2 : ℕ) = p * p by ring, pow_mul,
          sub_pow_char, sub_pow_char, zero_pow (prime_ne_zero (p := p)),
          zero_pow (prime_ne_zero (p := p)), zero_sub, ← pow_mul]
      exact hneg
    dsimp only [w₁]; rw [add_mul, hw₀y, hη₁y, sub_eq_add_neg]
  set δ : K p := -(y⁻¹ * (u₁_q * y_q + c₁))
  have hu₁q_ge : wt (-((3 * ((p ^ 4 : ℕ) : ℤ) - ((p ^ 2 : ℕ) : ℤ)) * (d₀ : ℤ))) ≤ u₁_q.orderTop := by
    dsimp only [u₁_q]
    have h1 : (A_r ^ p).orderTop = wt (-((3 * ((p ^ 4 : ℕ) : ℤ) - ((p ^ 2 : ℕ) : ℤ)) * (d₀ : ℤ))) := by
      rw [orderTop_pow_of_ne_zero hAr_ne p, (order_eq_of_orderTop_eq_wt hAr_o).2]; congr 1; push_cast; ring
    refine wt_le_orderTop_add_same h1.ge ?_
    rw [hAr_o, wt_le_wt]
    have h3p := poly_3p3_sub_p hp2
    have hdz : (1 : ℤ) ≤ (d₀ : ℤ) := by exact_mod_cast hd₀
    have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp2
    have hpos1 : (1 : ℤ) ≤ (3 * (p : ℤ) ^ 3 - (p : ℤ)) * ((p : ℤ) - 1) := by nlinarith
    have hpos2 : (1 : ℤ) ≤ (3 * (p : ℤ) ^ 3 - (p : ℤ)) * ((p : ℤ) - 1) * (d₀ : ℤ) := by nlinarith
    push_cast; linarith
  have hu₁qyq_ge : wt (-((((p ^ 5 : ℕ) : ℤ) + 3 * ((p ^ 4 : ℕ) : ℤ) - ((p ^ 2 : ℕ) : ℤ)) * (d₀ : ℤ))) ≤
      (u₁_q * y_q).orderTop :=
    (wt_le_wt.mpr (by push_cast; ring_nf; rfl)).trans (wt_le_orderTop_mul hu₁q_ge hy_q_o.ge)
  have hc₁_ge : wt (-((((p ^ 5 : ℕ) : ℤ) + 3 * ((p ^ 4 : ℕ) : ℤ) - ((p ^ 2 : ℕ) : ℤ)) * (d₀ : ℤ))) ≤ c₁.orderTop := by
    refine (wt_le_wt.mpr ?_).trans hc₁
    have h1 := poly_p_le_p5_3p4_m_p2 hp2
    have hdz : (0 : ℤ) ≤ (d₀ : ℤ) := by omega
    have h2 : (p : ℤ) * (d₀ : ℤ) ≤ ((p : ℤ) ^ 5 + 3 * (p : ℤ) ^ 4 - (p : ℤ) ^ 2) * (d₀ : ℤ) :=
      mul_le_mul_of_nonneg_right h1 hdz
    push_cast; linarith
  have hδ_ge : wt ((((p ^ 7 : ℕ) : ℤ) - ((p ^ 5 : ℕ) : ℤ) - 3 * ((p ^ 4 : ℕ) : ℤ) + ((p ^ 2 : ℕ) : ℤ)) * (d₀ : ℤ)) ≤
      δ.orderTop := by
    dsimp only [δ]; rw [HahnSeries.orderTop_neg]
    have hmul := wt_le_orderTop_mul hyinv_o (wt_le_orderTop_add_same hu₁qyq_ge hc₁_ge)
    exact (wt_le_wt.mpr (by push_cast; ring_nf; rfl)).trans hmul
  have hδ_m1 : δ ∈ m_ideal p 1 := (wt_le_wt.mpr (poly_deltaB_pos hp2 hd₀)).trans hδ_ge
  set η₂ : K p := y⁻¹ * wp p δ
  have hwpδ_m1 : wp p δ ∈ m_ideal p 1 :=
    sub_mem_m_ideal (m_ideal_mono (Fact.out : p.Prime).one_le (by simpa using pow_p_mem_m_ideal hδ_m1)) hδ_m1
  have hη₂_ge : wt (((p ^ 7 : ℕ) : ℤ) * (d₀ : ℤ) + 1) ≤ η₂.orderTop := by
    dsimp only [η₂]
    exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hyinv_o hwpδ_m1)
  set η : K p := η₁ + η₂
  have hη_ge1 : wt 1 ≤ η.orderTop := by
    refine wt_le_orderTop_add_same ((wt_le_wt.mpr hη₁_pos_val).trans hη₁_o.ge) ?_
    have hnn : (0 : ℤ) ≤ ((p ^ 7 : ℕ) : ℤ) * (d₀ : ℤ) := by positivity
    exact (wt_le_wt.mpr (by linarith)).trans hη₂_ge
  set w : K p := w₀ + η
  have hlt_w₀_η : -((2 * ((p ^ 7 : ℕ) : ℤ) - ((p ^ 5 : ℕ) : ℤ)) * (d₀ : ℤ)) < 1 := by
    have hpos := poly_k_p2_sub_1_pos hp2 hd₀ 2 (by omega) 5
    have heq : (2 * ((p ^ 7 : ℕ) : ℤ) - ((p ^ 5 : ℕ) : ℤ)) * (d₀ : ℤ) =
        (2 * (p : ℤ) ^ 2 - 1) * (p : ℤ) ^ 5 * (d₀ : ℤ) := by push_cast; ring
    linarith
  obtain ⟨hw_ne, hw_o, hinv_diff⟩ := orderTop_inv_sub_inv hw₀_o hη_ge1 hlt_w₀_η
  refine ⟨w, hw_ne, ?_, ?_, ?_⟩
  · -- **(Eq1) `Heis p (w * y) y c₁`:**
    have hwy_wp : wp p (u₁ + δ) = w * y := by
      calc wp p (u₁ + δ) = wp p u₁ + wp p δ := wp_add u₁ δ
        _ = w₁ * y + wp p δ := by rw [hu₁_wp]
        _ = w₁ * y + η₂ * y := by dsimp only [η₂]; rw [mul_comm y⁻¹, mul_assoc, inv_mul_cancel₀ hy_ne, mul_one]
        _ = (w₁ + η₂) * y := (add_mul w₁ η₂ y).symm
        _ = w * y := by congr 1; dsimp only [w, w₁, η]; ring
    have hsec : (u₁ + δ) * y + c₁ = (u₁_q * y_q) ^ (p ^ 2) - u₁_q * y_q := by
      rw [add_mul]
      have h1 : u₁ * y = (u₁_q * y_q) ^ (p ^ 2) := by dsimp only [u₁]; rw [hy_from_q, ← mul_pow]
      have h2 : δ * y = -(u₁_q * y_q + c₁) := by
        dsimp only [δ]; rw [neg_mul, mul_comm y⁻¹, mul_assoc, inv_mul_cancel₀ hy_ne, mul_one]
      rw [h1, h2]; ring
    obtain ⟨z₂, hz₂⟩ := asZero_pow_p_pow_sub (u₁_q * y_q) 2
    exact ⟨u₁ + δ, z₂, hwy_wp, by rw [hsec]; exact hz₂⟩
  · -- **(Eq2) `Heis p (w⁻¹ * y) y c₂`:**
    set A : ℕ := (p ^ 7 - p ^ 5) * d₀
    have hA_ge1 : 1 ≤ A := Nat.mul_pos (nat_pow_sub_ge_one hp2 5) hd₀
    have hA_cast : (A : ℤ) = (((p ^ 7 : ℕ) : ℤ) - ((p ^ 5 : ℕ) : ℤ)) * (d₀ : ℤ) := by
      have hle : p ^ 5 ≤ p ^ 7 := Nat.pow_le_pow_right (prime_pos (p := p)) (by omega)
      dsimp only [A]; push_cast [Nat.cast_sub hle]; ring
    have hwinvy_m : w⁻¹ * y ∈ m_ideal p A := by
      change wt (A : ℤ) ≤ (w⁻¹ * y).orderTop
      rw [HahnSeries.orderTop_mul, orderTop_inv_eq hw_ne, (order_eq_of_orderTop_eq_wt hw_o).2, hy_o, ← wt_add, hA_cast]
      apply wt_le_wt.mpr; push_cast; ring_nf; rfl
    have hmargin : 1 ≤ (p : ℤ) * (A : ℤ) - (((p ^ 7 : ℕ) : ℤ) * (d₀ : ℤ)) := by
      rw [hA_cast]
      have hpos := poly_p2_sub_p_sub_1_pos hp2 hd₀ 6
      have heq : (p : ℤ) * ((((p ^ 7 : ℕ) : ℤ) - ((p ^ 5 : ℕ) : ℤ)) * (d₀ : ℤ)) - ((p ^ 7 : ℕ) : ℤ) * (d₀ : ℤ) =
          ((p : ℤ) ^ 2 - (p : ℤ) - 1) * (p : ℤ) ^ 6 * (d₀ : ℤ) := by push_cast; ring
      linarith
    rw [heis_small_fst_linearize hA_ge1 hwinvy_m hy_o.ge hmargin]
    refine ⟨0, ?_⟩
    simp only [map_zero, zero_mul, add_zero]
    have hdiff_m1 : (w⁻¹ - w₀⁻¹) * y ^ 2 ∈ m_ideal p 1 := by
      change wt 1 ≤ ((w⁻¹ - w₀⁻¹) * y ^ 2).orderTop
      have hy2_o : (y ^ 2).orderTop = wt (-(2 * ((p ^ 7 : ℕ) : ℤ) * (d₀ : ℤ))) := by
        rw [orderTop_pow_of_ne_zero hy_ne 2, (order_eq_of_orderTop_eq_wt hy_o).2]; congr 1; ring
      have hmul := wt_le_orderTop_mul hinv_diff hy2_o.ge
      refine (wt_le_wt.mpr ?_).trans hmul
      have hpos := poly_k_p2_sub_1_pos hp2 hd₀ 1 le_rfl 5
      have heq : 1 - 2 * -((2 * ((p ^ 7 : ℕ) : ℤ) - ((p ^ 5 : ℕ) : ℤ)) * (d₀ : ℤ)) +
          -(2 * ((p ^ 7 : ℕ) : ℤ) * (d₀ : ℤ)) =
          1 + 2 * (((p : ℤ) ^ 2 - 1) * (p : ℤ) ^ 5 * (d₀ : ℤ)) := by push_cast; ring
      linarith
    have hw₀inv_y2 : w₀⁻¹ * y ^ 2 = S_r ^ (p ^ 4) := by
      calc w₀⁻¹ * y ^ 2
          = (w₀_r ^ (p ^ 4))⁻¹ * (y_r ^ (p ^ 4)) ^ 2 := by rw [hy_from_r]
        _ = (w₀_r⁻¹ * y_r ^ 2) ^ (p ^ 4) := by
            rw [← inv_pow, ← pow_mul, mul_comm (p ^ 4) 2, pow_mul, ← mul_pow]
        _ = S_r ^ (p ^ 4) := by
            congr 1; dsimp only [w₀_r]
            rw [mul_inv, inv_inv, mul_comm (y_r ^ 2)⁻¹, mul_assoc,
              inv_mul_cancel₀ (pow_ne_zero 2 hy_r_ne), mul_one]
    have hS_sub_c2 : ASZero p (S_r ^ (p ^ 4) - c₂) := by
      have : CharP (K p) p := charP_Kp p
      have hS_exp : S_r ^ (p ^ 4) =
          (wp p (HahnSeries.single (-(d₀ : ℤ)) 1)) ^ (p ^ 4) + c₂ ^ (p ^ 4) := by
        dsimp only [S_r]
        have hadd_p : ∀ (a b : K p) (n : ℕ), (a + b) ^ (p ^ n) = a ^ (p ^ n) + b ^ (p ^ n) := by
          intro a b n; induction n with
          | zero => simp
          | succ n ih => rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_mul, ← pow_succ]
        exact hadd_p _ _ 4
      have hwp_pow : ∀ (x : K p) (n : ℕ), (wp p x) ^ (p ^ n) = wp p (x ^ (p ^ n)) := by
        intro x n; induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, pow_mul, ih, ← wp_pow_p, ← pow_mul, ← pow_succ]
      rw [hS_exp, hwp_pow, add_sub_assoc]
      exact asZero_add ⟨_, rfl⟩ (asZero_pow_p_pow_sub c₂ 4)
    have hrew : -(w⁻¹ * y) * y + c₂ = -((w⁻¹ - w₀⁻¹) * y ^ 2) - (S_r ^ (p ^ 4) - c₂) := by
      rw [← hw₀inv_y2]; ring
    rw [hrew]; exact asZero_sub (asZero_neg (asZero_of_mem_m hdiff_m1)) hS_sub_c2
  · -- **(Eq3) `Heis p (w⁻¹ * y) (w⁻¹ * y) 0`:**
    have hwinvy_m1 : w⁻¹ * y ∈ m_ideal p 1 := by
      change wt 1 ≤ (w⁻¹ * y).orderTop
      rw [HahnSeries.orderTop_mul, orderTop_inv_eq hw_ne, (order_eq_of_orderTop_eq_wt hw_o).2, hy_o, ← wt_add]
      apply wt_le_wt.mpr
      have hpos := poly_k_p2_sub_1_pos hp2 hd₀ 1 le_rfl 5
      have heq : -(-((2 * ((p ^ 7 : ℕ) : ℤ) - ((p ^ 5 : ℕ) : ℤ)) * (d₀ : ℤ))) + -(((p ^ 7 : ℕ) : ℤ) * (d₀ : ℤ)) =
          (1 * (p : ℤ) ^ 2 - 1) * (p : ℤ) ^ 5 * (d₀ : ℤ) := by push_cast; ring
      linarith
    rw [heis_of_mem_m (A := 1) (vb := 1) le_rfl hwinvy_m1 hwinvy_m1 (by omega)]
    exact ⟨0, by simp [asZero_zero]⟩

/-- **Flagship 4-Equation Non-Abelian Heisenberg Bundle Kill on `K^{p^{10}} \ 𝒪` (`heis_twoscale_4eq_Kp10`):**
For **EVERY** prime `p ≥ 2`, **EVERY** `y = y₀ ^ (p ^ 10) ∈ K^{p^{10}} \ 𝒪` with `y₀.order = -d₀`
(`d₀ ≥ 1`), and **EVERY** triple of arbitrary targets `c₁, c₂, c₃ : K p` with pole depths `≤ B < p * d₀`:
there exists a **SINGLE** witness `w ∈ K p` (`w ≠ 0`) simultaneously solving **ALL FOUR**
non-abelian Heisenberg equations (linear, reciprocal, linear self-coupled `W_2`-type, and reciprocal self-coupled!):
1. `Heis p (w * y) y c₁`,
2. `Heis p (w⁻¹ * y) y c₂`,
3. `Heis p (w * y) (w * y) c₃`,
4. `Heis p (w⁻¹ * y) (w⁻¹ * y) 0`! -/
theorem heis_twoscale_4eq_Kp10 {y₀ : K p} {d₀ B : ℕ} (hd₀ : 1 ≤ d₀) (hy₀ : y₀ ≠ 0)
    (hord₀ : y₀.order = -(d₀ : ℤ))
    {c₁ c₂ c₃ : K p} (hB : B < p * d₀)
    (hc₁ : wt (-(B : ℤ)) ≤ c₁.orderTop) (hc₂ : wt (-(B : ℤ)) ≤ c₂.orderTop)
    (hc₃ : wt (-(B : ℤ)) ≤ c₃.orderTop) :
    let y : K p := y₀ ^ (p ^ 10)
    ∃ w : K p, w ≠ 0 ∧
      Heis p (w * y) y c₁ ∧
      Heis p (w⁻¹ * y) y c₂ ∧
      Heis p (w * y) (w * y) c₃ ∧
      Heis p (w⁻¹ * y) (w⁻¹ * y) 0 := by
  dsimp only
  have : CharP (K p) p := charP_Kp p
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hBz : (B : ℤ) < (p : ℤ) * (d₀ : ℤ) := by exact_mod_cast hB
  have hadd_p : ∀ (a b : K p) (n : ℕ), (a + b) ^ (p ^ n) = a ^ (p ^ n) + b ^ (p ^ n) := by
    intro a b n; induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_mul, ← pow_succ]
  have hsub_p : ∀ (a b : K p) (n : ℕ), (a - b) ^ (p ^ n) = a ^ (p ^ n) - b ^ (p ^ n) := by
    intro a b n; induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_mul, ih, sub_pow_char, ← pow_mul, ← pow_mul, ← pow_succ]
  have hwp_p : ∀ (x : K p) (n : ℕ), wp p (x ^ (p ^ n)) = (wp p x) ^ (p ^ n) := by
    intro x n; induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_mul, wp_pow_p, ih, ← pow_mul, ← pow_succ]
  set y : K p := y₀ ^ (p ^ 10)
  set y_r : K p := y₀ ^ (p ^ 3)
  set y_q : K p := y₀ ^ (p ^ 5)
  set y_L : K p := y₀ ^ (p ^ 7)
  have hy_ne : y ≠ 0 := pow_ne_zero _ hy₀
  have hy_r_ne : y_r ≠ 0 := pow_ne_zero _ hy₀
  have hy_q_ne : y_q ≠ 0 := pow_ne_zero _ hy₀
  have hy_L_ne : y_L ≠ 0 := pow_ne_zero _ hy₀
  have hy_from_L : y = y_L ^ (p ^ 3) := by dsimp only [y, y_L]; rw [← pow_mul, ← pow_add]
  have hy_L_from_q : y_L = y_q ^ (p ^ 2) := by dsimp only [y_L, y_q]; rw [← pow_mul, ← pow_add]
  have hy_q_from_r : y_q = y_r ^ (p ^ 2) := by dsimp only [y_q, y_r]; rw [← pow_mul, ← pow_add]
  have hy_from_r : y = y_r ^ (p ^ 7) := by dsimp only [y, y_r]; rw [← pow_mul, ← pow_add]
  have hy_o : y.orderTop = wt (-(((p ^ 10 : ℕ) : ℤ) * (d₀ : ℤ))) := by
    dsimp only [y]; rw [orderTop_pow_of_ne_zero hy₀ _, hord₀]; congr 1; ring
  have hy_r_o : y_r.orderTop = wt (-(((p ^ 3 : ℕ) : ℤ) * (d₀ : ℤ))) := by
    dsimp only [y_r]; rw [orderTop_pow_of_ne_zero hy₀ _, hord₀]; congr 1; ring
  have hy_q_o : y_q.orderTop = wt (-(((p ^ 5 : ℕ) : ℤ) * (d₀ : ℤ))) := by
    dsimp only [y_q]; rw [orderTop_pow_of_ne_zero hy₀ _, hord₀]; congr 1; ring
  have hy_L_o : y_L.orderTop = wt (-(((p ^ 7 : ℕ) : ℤ) * (d₀ : ℤ))) := by
    dsimp only [y_L]; rw [orderTop_pow_of_ne_zero hy₀ _, hord₀]; congr 1; ring
  have hyinv_o : wt (((p ^ 10 : ℕ) : ℤ) * (d₀ : ℤ)) ≤ y⁻¹.orderTop := by
    rw [orderTop_inv_eq hy_ne, (order_eq_of_orderTop_eq_wt hy_o).2, neg_neg]
  have hyLinv_o : wt (((p ^ 7 : ℕ) : ℤ) * (d₀ : ℤ)) ≤ y_L⁻¹.orderTop := by
    rw [orderTop_inv_eq hy_L_ne, (order_eq_of_orderTop_eq_wt hy_L_o).2, neg_neg]
  set S_r : K p := wp p (HahnSeries.single (-(d₀ : ℤ)) 1) + c₂
  have hwp_d₀_o : (wp p (HahnSeries.single (-(d₀ : ℤ)) (1 : ZMod p))).orderTop = wt (-((p : ℤ) * (d₀ : ℤ))) := by
    dsimp [wp]
    have h1 : (HahnSeries.single (-(d₀ : ℤ)) (1 : ZMod p)) ≠ 0 :=
      (order_eq_of_orderTop_eq_wt (orderTop_single_wt (one_ne_zero : (1 : ZMod p) ≠ 0))).1
    have hp_o : ((HahnSeries.single (-(d₀ : ℤ)) (1 : ZMod p)) ^ p).orderTop = wt (-((p : ℤ) * (d₀ : ℤ))) := by
      rw [orderTop_pow_of_ne_zero h1 p, (order_eq_of_orderTop_eq_wt (orderTop_single_wt (one_ne_zero : (1 : ZMod p) ≠ 0))).2]
      congr 1; ring
    have hgap : (1 : ℤ) ≤ ((p : ℤ) - 1) * (d₀ : ℤ) := by
      have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp2
      have hdz : (1 : ℤ) ≤ (d₀ : ℤ) := by exact_mod_cast hd₀
      nlinarith
    exact orderTop_sub_eq_wt_of_lt hp_o
      (by rw [orderTop_single_wt (one_ne_zero : (1 : ZMod p) ≠ 0), wt_le_wt]; linarith)
  have hSr_o : S_r.orderTop = wt (-((p : ℤ) * (d₀ : ℤ))) :=
    orderTop_add_eq_wt_of_lt hwp_d₀_o ((wt_le_wt.mpr (by omega)).trans hc₂)
  have hSr_ne : S_r ≠ 0 := (order_eq_of_orderTop_eq_wt hSr_o).1
  set w₀_r : K p := y_r ^ 2 * S_r⁻¹
  set w₀_q : K p := w₀_r ^ (p ^ 2)
  set w₀_L : K p := w₀_r ^ (p ^ 4)
  set w₀ : K p := w₀_r ^ (p ^ 7)
  have hw₀r_ne : w₀_r ≠ 0 := mul_ne_zero (pow_ne_zero 2 hy_r_ne) (inv_ne_zero hSr_ne)
  have hw₀r_o : w₀_r.orderTop = wt (-((2 * ((p ^ 3 : ℕ) : ℤ) - (p : ℤ)) * (d₀ : ℤ))) := by
    dsimp only [w₀_r]
    rw [HahnSeries.orderTop_mul, orderTop_pow_of_ne_zero hy_r_ne 2, (order_eq_of_orderTop_eq_wt hy_r_o).2,
      orderTop_inv_eq hSr_ne, (order_eq_of_orderTop_eq_wt hSr_o).2, ← wt_add]
    congr 1; ring
  have hw₀_o : w₀.orderTop = wt (-((2 * ((p ^ 10 : ℕ) : ℤ) - ((p ^ 8 : ℕ) : ℤ)) * (d₀ : ℤ))) := by
    dsimp only [w₀]; rw [orderTop_pow_of_ne_zero hw₀r_ne _, (order_eq_of_orderTop_eq_wt hw₀r_o).2]
    congr 1; push_cast; ring
  set A_r : K p := w₀_r * y_r
  have hAr_ne : A_r ≠ 0 := mul_ne_zero hw₀r_ne hy_r_ne
  have hAr_o : A_r.orderTop = wt (-((3 * ((p ^ 3 : ℕ) : ℤ) - (p : ℤ)) * (d₀ : ℤ))) := by
    dsimp only [A_r]; rw [HahnSeries.orderTop_mul, hw₀r_o, hy_r_o, ← wt_add]; congr 1; ring
  set η₁_q : K p := -(y_q⁻¹ * A_r)
  have hη₁q_o : η₁_q.orderTop = wt ((((p ^ 5 : ℕ) : ℤ) - 3 * ((p ^ 3 : ℕ) : ℤ) + (p : ℤ)) * (d₀ : ℤ)) := by
    dsimp only [η₁_q]
    rw [HahnSeries.orderTop_neg, HahnSeries.orderTop_mul, orderTop_inv_eq hy_q_ne,
      (order_eq_of_orderTop_eq_wt hy_q_o).2, hAr_o, ← wt_add]
    congr 1; ring
  have hη₁q_pos := poly_eta1_pos hp2 hd₀
  set w₁_q : K p := w₀_q + η₁_q
  set w₁_L : K p := w₁_q ^ (p ^ 2)
  set u₁_q : K p := A_r ^ p + A_r
  set u₁_L : K p := u₁_q ^ (p ^ 2)
  have hu₁q_wp : wp p u₁_q = w₁_q * y_q := by
    dsimp only [u₁_q, w₁_q, w₀_q, η₁_q]
    rw [wp_telescoping_two, add_mul, neg_mul, mul_comm y_q⁻¹, mul_assoc, inv_mul_cancel₀ hy_q_ne,
      mul_one, hy_q_from_r, ← mul_pow]
    dsimp only [A_r]; rw [sub_eq_add_neg]
  have hu₁L_wp : wp p u₁_L = w₁_L * y_L := by
    dsimp only [u₁_L, w₁_L]; rw [hwp_p, hu₁q_wp, hy_L_from_q, mul_pow]
  set δB_L : K p := -(y_L⁻¹ * (u₁_q * y_q + c₁))
  have hu₁q_o : u₁_q.orderTop = wt (-((3 * ((p ^ 4 : ℕ) : ℤ) - ((p ^ 2 : ℕ) : ℤ)) * (d₀ : ℤ))) := by
    dsimp only [u₁_q]
    have h1 : (A_r ^ p).orderTop = wt (-((3 * ((p ^ 4 : ℕ) : ℤ) - ((p ^ 2 : ℕ) : ℤ)) * (d₀ : ℤ))) := by
      rw [orderTop_pow_of_ne_zero hAr_ne p, (order_eq_of_orderTop_eq_wt hAr_o).2]; congr 1; push_cast; ring
    exact orderTop_add_eq_wt_of_lt h1 (by
      rw [hAr_o, wt_le_wt]
      have h3p := poly_3p3_sub_p hp2
      have hdz : (1 : ℤ) ≤ (d₀ : ℤ) := by exact_mod_cast hd₀
      have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp2
      have hpos1 : (1 : ℤ) ≤ (3 * (p : ℤ) ^ 3 - (p : ℤ)) * ((p : ℤ) - 1) := by nlinarith
      have hpos2 : (1 : ℤ) ≤ (3 * (p : ℤ) ^ 3 - (p : ℤ)) * ((p : ℤ) - 1) * (d₀ : ℤ) := by nlinarith
      push_cast; linarith)
  have hu₁qyq_ge : wt (-((((p ^ 5 : ℕ) : ℤ) + 3 * ((p ^ 4 : ℕ) : ℤ) - ((p ^ 2 : ℕ) : ℤ)) * (d₀ : ℤ))) ≤
      (u₁_q * y_q).orderTop :=
    (wt_le_wt.mpr (by push_cast; ring_nf; rfl)).trans (wt_le_orderTop_mul hu₁q_o.ge hy_q_o.ge)
  have hc₁_ge : wt (-((((p ^ 5 : ℕ) : ℤ) + 3 * ((p ^ 4 : ℕ) : ℤ) - ((p ^ 2 : ℕ) : ℤ)) * (d₀ : ℤ))) ≤ c₁.orderTop := by
    refine (wt_le_wt.mpr ?_).trans hc₁
    have h1 := poly_p_le_p5_3p4_m_p2 hp2
    have hdz : (0 : ℤ) ≤ (d₀ : ℤ) := by omega
    have h2 : (p : ℤ) * (d₀ : ℤ) ≤ ((p : ℤ) ^ 5 + 3 * (p : ℤ) ^ 4 - (p : ℤ) ^ 2) * (d₀ : ℤ) :=
      mul_le_mul_of_nonneg_right h1 hdz
    push_cast; linarith
  have hδBL_ge : wt ((((p ^ 7 : ℕ) : ℤ) - ((p ^ 5 : ℕ) : ℤ) - 3 * ((p ^ 4 : ℕ) : ℤ) + ((p ^ 2 : ℕ) : ℤ)) * (d₀ : ℤ)) ≤
      δB_L.orderTop := by
    dsimp only [δB_L]; rw [HahnSeries.orderTop_neg]
    have hmul := wt_le_orderTop_mul hyLinv_o (wt_le_orderTop_add_same hu₁qyq_ge hc₁_ge)
    exact (wt_le_wt.mpr (by push_cast; ring_nf; rfl)).trans hmul
  have hδBL_m1 : δB_L ∈ m_ideal p 1 := (wt_le_wt.mpr (poly_deltaB_pos hp2 hd₀)).trans hδBL_ge
  set η₂_L : K p := y_L⁻¹ * wp p δB_L
  have hwpδBL_m1 : wp p δB_L ∈ m_ideal p 1 :=
    sub_mem_m_ideal (m_ideal_mono (Fact.out : p.Prime).one_le (by simpa using pow_p_mem_m_ideal hδBL_m1)) hδBL_m1
  have hη₂L_m1 : η₂_L ∈ m_ideal p 1 := by
    dsimp only [η₂_L]; change wt 1 ≤ _
    have hnn : (0 : ℤ) ≤ (p : ℤ) ^ 7 * (d₀ : ℤ) := by positivity
    exact (wt_le_wt.mpr (by push_cast; linarith)).trans (wt_le_orderTop_mul hyLinv_o hwpδBL_m1)
  set w₂_L : K p := w₁_L + η₂_L
  set w₂ : K p := w₂_L ^ (p ^ 3)
  set u₂_L : K p := u₁_L + δB_L
  set u₂ : K p := u₂_L ^ (p ^ 3)
  have hu₂L_wp : wp p u₂_L = w₂_L * y_L := by
    dsimp only [u₂_L, w₂_L, η₂_L]
    rw [wp_add, hu₁L_wp, add_mul, mul_comm y_L⁻¹, mul_assoc, inv_mul_cancel₀ hy_L_ne, mul_one]
  have hw₀L_o : w₀_L.orderTop = wt (-((2 * ((p ^ 7 : ℕ) : ℤ) - ((p ^ 5 : ℕ) : ℤ)) * (d₀ : ℤ))) := by
    dsimp only [w₀_L]; rw [orderTop_pow_of_ne_zero hw₀r_ne _, (order_eq_of_orderTop_eq_wt hw₀r_o).2]
    congr 1; push_cast; ring
  have hη₁L_m1 : η₁_q ^ (p ^ 2) ∈ m_ideal p 1 := by
    change wt 1 ≤ _
    have hp2_ge1 : (1 : ℤ) ≤ ((p ^ 2 : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow 2 p (prime_pos (p := p))
    exact (wt_le_wt.mpr (by linarith)).trans
      (wt_le_orderTop_pow (p ^ 2) ((wt_le_wt.mpr hη₁q_pos).trans hη₁q_o.ge))
  have hw₂L_eq : w₂_L = w₀_L + (η₁_q ^ (p ^ 2) + η₂_L) := by
    dsimp only [w₂_L, w₁_L, w₁_q, w₀_L, w₀_q]; rw [hadd_p, ← pow_mul, ← pow_add]; ring
  have hw₂L_o : w₂_L.orderTop = wt (-((2 * ((p ^ 7 : ℕ) : ℤ) - ((p ^ 5 : ℕ) : ℤ)) * (d₀ : ℤ))) := by
    rw [hw₂L_eq]
    apply orderTop_add_eq_wt_of_lt hw₀L_o
    refine (wt_le_wt.mpr ?_).trans (add_mem_m_ideal hη₁L_m1 hη₂L_m1)
    have hpos := poly_k_p2_sub_1_pos hp2 hd₀ 2 (by omega) 5
    have heq : (2 * ((p ^ 7 : ℕ) : ℤ) - ((p ^ 5 : ℕ) : ℤ)) * (d₀ : ℤ) =
        (2 * (p : ℤ) ^ 2 - 1) * (p : ℤ) ^ 5 * (d₀ : ℤ) := by push_cast; ring
    linarith
  have hw₂L_ne : w₂_L ≠ 0 := (order_eq_of_orderTop_eq_wt hw₂L_o).1
  have hw₂LyL_o : (w₂_L * y_L).orderTop = wt (-((3 * ((p ^ 7 : ℕ) : ℤ) - ((p ^ 5 : ℕ) : ℤ)) * (d₀ : ℤ))) := by
    rw [HahnSeries.orderTop_mul, hw₂L_o, hy_L_o, ← wt_add]; congr 1; ring
  have hw₂LyL_ne : w₂_L * y_L ≠ 0 := mul_ne_zero hw₂L_ne hy_L_ne
  have hu₁q_ne : u₁_q ≠ 0 := (order_eq_of_orderTop_eq_wt hu₁q_o).1
  have hu₁L_o : u₁_L.orderTop = wt (-((3 * ((p ^ 6 : ℕ) : ℤ) - ((p ^ 4 : ℕ) : ℤ)) * (d₀ : ℤ))) := by
    dsimp only [u₁_L]; rw [orderTop_pow_of_ne_zero hu₁q_ne _, (order_eq_of_orderTop_eq_wt hu₁q_o).2]
    congr 1; push_cast; ring
  have hu₂L_o : u₂_L.orderTop = wt (-((3 * ((p ^ 6 : ℕ) : ℤ) - ((p ^ 4 : ℕ) : ℤ)) * (d₀ : ℤ))) := by
    dsimp only [u₂_L]
    apply orderTop_add_eq_wt_of_lt hu₁L_o
    refine (wt_le_wt.mpr ?_).trans hδBL_m1
    have hpos := poly_k_p2_sub_1_pos hp2 hd₀ 3 (by omega) 4
    have heq : (3 * ((p ^ 6 : ℕ) : ℤ) - ((p ^ 4 : ℕ) : ℤ)) * (d₀ : ℤ) =
        (3 * (p : ℤ) ^ 2 - 1) * (p : ℤ) ^ 4 * (d₀ : ℤ) := by push_cast; ring
    linarith
  have hu₂L_ne : u₂_L ≠ 0 := (order_eq_of_orderTop_eq_wt hu₂L_o).1
  have hw₂y_o : (w₂ * y).orderTop = wt (-((3 * ((p ^ 10 : ℕ) : ℤ) - ((p ^ 8 : ℕ) : ℤ)) * (d₀ : ℤ))) := by
    have heq : w₂ * y = (w₂_L * y_L) ^ (p ^ 3) := by dsimp only [w₂]; rw [hy_from_L, ← mul_pow]
    rw [heq, orderTop_pow_of_ne_zero hw₂LyL_ne _, (order_eq_of_orderTop_eq_wt hw₂LyL_o).2]
    congr 1; push_cast; ring
  have hw₂y_ne : w₂ * y ≠ 0 := mul_ne_zero (pow_ne_zero _ hw₂L_ne) hy_ne
  have hw₂y_inv_o : wt ((3 * ((p ^ 10 : ℕ) : ℤ) - ((p ^ 8 : ℕ) : ℤ)) * (d₀ : ℤ)) ≤ (w₂ * y)⁻¹.orderTop := by
    rw [orderTop_inv_eq hw₂y_ne, (order_eq_of_orderTop_eq_wt hw₂y_o).2, neg_neg]
  have hu₂_o : u₂.orderTop = wt (-((3 * ((p ^ 9 : ℕ) : ℤ) - ((p ^ 7 : ℕ) : ℤ)) * (d₀ : ℤ))) := by
    dsimp only [u₂]; rw [orderTop_pow_of_ne_zero hu₂L_ne _, (order_eq_of_orderTop_eq_wt hu₂L_o).2]
    congr 1; push_cast; ring
  set R3_rt : K p := u₂_L * (w₂_L * y_L)
  have hR3_o : R3_rt.orderTop =
      wt (-((3 * ((p ^ 7 : ℕ) : ℤ) + 3 * ((p ^ 6 : ℕ) : ℤ) - ((p ^ 5 : ℕ) : ℤ) - ((p ^ 4 : ℕ) : ℤ)) * (d₀ : ℤ))) := by
    dsimp only [R3_rt]; rw [HahnSeries.orderTop_mul, hu₂L_o, hw₂LyL_o, ← wt_add]; congr 1; ring
  have hc₃_ge : wt (-((3 * ((p ^ 7 : ℕ) : ℤ) + 3 * ((p ^ 6 : ℕ) : ℤ) - ((p ^ 5 : ℕ) : ℤ) - ((p ^ 4 : ℕ) : ℤ)) * (d₀ : ℤ))) ≤
      c₃.orderTop := by
    refine (wt_le_wt.mpr ?_).trans hc₃
    have h1 := poly_p_le_R3 hp2
    have hdz : (0 : ℤ) ≤ (d₀ : ℤ) := by omega
    have h2 := mul_le_mul_of_nonneg_right h1 hdz
    push_cast; linarith
  set δA : K p := -((w₂ * y)⁻¹ * (R3_rt + c₃))
  have hδA_ge : wt ((3 * ((p ^ 10 : ℕ) : ℤ) - ((p ^ 8 : ℕ) : ℤ) - 3 * ((p ^ 7 : ℕ) : ℤ) -
      3 * ((p ^ 6 : ℕ) : ℤ) + ((p ^ 5 : ℕ) : ℤ) + ((p ^ 4 : ℕ) : ℤ)) * (d₀ : ℤ)) ≤ δA.orderTop := by
    dsimp only [δA]; rw [HahnSeries.orderTop_neg]
    have hmul := wt_le_orderTop_mul hw₂y_inv_o (wt_le_orderTop_add_same hR3_o.ge hc₃_ge)
    exact (wt_le_wt.mpr (by push_cast; ring_nf; rfl)).trans hmul
  have hδA_margin_u2 := poly_deltaA_margin_u2 hp2 hd₀
  have hδA_margin_y := poly_deltaA_margin_y hp2 hd₀
  have hδA_val_pos : (1 : ℤ) ≤ (3 * ((p ^ 10 : ℕ) : ℤ) - ((p ^ 8 : ℕ) : ℤ) - 3 * ((p ^ 7 : ℕ) : ℤ) -
      3 * ((p ^ 6 : ℕ) : ℤ) + ((p ^ 5 : ℕ) : ℤ) + ((p ^ 4 : ℕ) : ℤ)) * (d₀ : ℤ) := by
    have hp10 : (0 : ℤ) ≤ ((p ^ 10 : ℕ) : ℤ) * (d₀ : ℤ) := by positivity
    linarith
  have hδA_m1 : δA ∈ m_ideal p 1 := (wt_le_wt.mpr hδA_val_pos).trans hδA_ge
  have hwpδA_ge : wt ((3 * ((p ^ 10 : ℕ) : ℤ) - ((p ^ 8 : ℕ) : ℤ) - 3 * ((p ^ 7 : ℕ) : ℤ) -
      3 * ((p ^ 6 : ℕ) : ℤ) + ((p ^ 5 : ℕ) : ℤ) + ((p ^ 4 : ℕ) : ℤ)) * (d₀ : ℤ)) ≤ (wp p δA).orderTop := by
    refine wt_le_orderTop_sub_same ?_ hδA_ge
    have hmul : (3 * ((p ^ 10 : ℕ) : ℤ) - ((p ^ 8 : ℕ) : ℤ) - 3 * ((p ^ 7 : ℕ) : ℤ) -
        3 * ((p ^ 6 : ℕ) : ℤ) + ((p ^ 5 : ℕ) : ℤ) + ((p ^ 4 : ℕ) : ℤ)) * (d₀ : ℤ) ≤
        (p : ℤ) * ((3 * ((p ^ 10 : ℕ) : ℤ) - ((p ^ 8 : ℕ) : ℤ) - 3 * ((p ^ 7 : ℕ) : ℤ) -
        3 * ((p ^ 6 : ℕ) : ℤ) + ((p ^ 5 : ℕ) : ℤ) + ((p ^ 4 : ℕ) : ℤ)) * (d₀ : ℤ)) :=
      le_mul_of_one_le_left (by linarith) (by omega)
    exact (wt_le_wt.mpr hmul).trans (wt_le_orderTop_pow p hδA_ge)
  have hwpδA_m1 : wp p δA ∈ m_ideal p 1 :=
    sub_mem_m_ideal (m_ideal_mono (Fact.out : p.Prime).one_le (by simpa using pow_p_mem_m_ideal hδA_m1)) hδA_m1
  set η₃ : K p := y⁻¹ * wp p δA
  have hη₃_m1 : η₃ ∈ m_ideal p 1 := by
    dsimp only [η₃]; change wt 1 ≤ _
    have hnn : (0 : ℤ) ≤ (p : ℤ) ^ 10 * (d₀ : ℤ) := by positivity
    exact (wt_le_wt.mpr (by push_cast; linarith)).trans (wt_le_orderTop_mul hyinv_o hwpδA_m1)
  set w : K p := w₂ + η₃
  have hw_eq_w0 : w = w₀ + ((η₁_q ^ (p ^ 5) + η₂_L ^ (p ^ 3)) + η₃) := by
    dsimp only [w, w₂, w₀]; rw [hw₂L_eq, hadd_p, hadd_p]; dsimp only [w₀_L]
    rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add]; ring
  have hηtot_m1 : (η₁_q ^ (p ^ 5) + η₂_L ^ (p ^ 3)) + η₃ ∈ m_ideal p 1 := by
    refine add_mem_m_ideal (add_mem_m_ideal ?_ ?_) hη₃_m1
    · change wt 1 ≤ _
      have hp5 : (1 : ℤ) ≤ (p : ℤ) ^ 5 := pow_int_ge_one hp2 5
      exact (wt_le_wt.mpr (by push_cast; linarith)).trans
        (wt_le_orderTop_pow (p ^ 5) ((wt_le_wt.mpr hη₁q_pos).trans hη₁q_o.ge))
    · change wt 1 ≤ _
      have hp3 : (1 : ℤ) ≤ (p : ℤ) ^ 3 := pow_int_ge_one hp2 3
      exact (wt_le_wt.mpr (by push_cast; linarith)).trans (wt_le_orderTop_pow (p ^ 3) hη₂L_m1)
  have hlt_w₀_η : -((2 * ((p ^ 10 : ℕ) : ℤ) - ((p ^ 8 : ℕ) : ℤ)) * (d₀ : ℤ)) < 1 := by
    have hpos := poly_k_p2_sub_1_pos hp2 hd₀ 2 (by omega) 8
    have heq : (2 * ((p ^ 10 : ℕ) : ℤ) - ((p ^ 8 : ℕ) : ℤ)) * (d₀ : ℤ) =
        (2 * (p : ℤ) ^ 2 - 1) * (p : ℤ) ^ 8 * (d₀ : ℤ) := by push_cast; ring
    linarith
  obtain ⟨hw_ne, hw_o, hinv_diff⟩ := orderTop_inv_sub_inv hw₀_o hηtot_m1 hlt_w₀_η
  rw [← hw_eq_w0] at hw_ne hw_o hinv_diff
  have hwy_wp : wp p (u₂ + δA) = w * y := by
    rw [wp_add]
    have hu₂_wp : wp p u₂ = w₂ * y := by dsimp only [u₂, w₂]; rw [hwp_p, hu₂L_wp, hy_from_L, mul_pow]
    rw [hu₂_wp]; dsimp only [w, η₃]
    rw [add_mul, mul_comm y⁻¹, mul_assoc, inv_mul_cancel₀ hy_ne, mul_one]
  refine ⟨w, hw_ne, ?_, ?_, ?_, ?_⟩
  · -- **(Eq1) `Heis p (w * y) y c₁`:**
    have hδAy_m1 : δA * y ∈ m_ideal p 1 := by
      change wt 1 ≤ (δA * y).orderTop
      exact (wt_le_wt.mpr (by linarith)).trans (wt_le_orderTop_mul hδA_ge hy_o.ge)
    have hu2y_as : ASZero p (u₂ * y + c₁) := by
      have h1 : u₂ * y = (u₂_L * y_L) ^ (p ^ 3) := by dsimp only [u₂]; rw [hy_from_L, ← mul_pow]
      have h2 : u₂_L * y_L = (u₁_q * y_q) ^ (p ^ 2) - u₁_q * y_q - c₁ := by
        dsimp only [u₂_L, u₁_L, δB_L]
        rw [add_mul, neg_mul, mul_comm y_L⁻¹, mul_assoc, inv_mul_cancel₀ hy_L_ne, mul_one,
          hy_L_from_q, ← mul_pow]; ring
      rw [h1, h2, hsub_p, hsub_p]
      have hrew : ((u₁_q * y_q) ^ (p ^ 2)) ^ (p ^ 3) - (u₁_q * y_q) ^ (p ^ 3) - c₁ ^ (p ^ 3) + c₁ =
          (((u₁_q * y_q) ^ (p ^ 3)) ^ (p ^ 2) - (u₁_q * y_q) ^ (p ^ 3)) - (c₁ ^ (p ^ 3) - c₁) := by
        rw [← pow_mul, ← pow_mul, mul_comm (p ^ 2) (p ^ 3)]; ring
      rw [hrew]; exact asZero_sub (asZero_pow_p_pow_sub ((u₁_q * y_q) ^ (p ^ 3)) 2) (asZero_pow_p_pow_sub c₁ 3)
    obtain ⟨z₂, hz₂⟩ := asZero_add hu2y_as (asZero_of_mem_m hδAy_m1)
    exact ⟨u₂ + δA, z₂, hwy_wp, by rw [hz₂]; ring⟩
  · -- **(Eq2) `Heis p (w⁻¹ * y) y c₂`:**
    set A : ℕ := (p ^ 10 - p ^ 8) * d₀
    have hA_ge1 : 1 ≤ A := Nat.mul_pos (nat_pow_sub_ge_one hp2 8) hd₀
    have hA_cast : (A : ℤ) = (((p ^ 10 : ℕ) : ℤ) - ((p ^ 8 : ℕ) : ℤ)) * (d₀ : ℤ) := by
      have hle : p ^ 8 ≤ p ^ 10 := Nat.pow_le_pow_right (prime_pos (p := p)) (by omega)
      dsimp only [A]; push_cast [Nat.cast_sub hle]; ring
    have hwinvy_m : w⁻¹ * y ∈ m_ideal p A := by
      change wt (A : ℤ) ≤ (w⁻¹ * y).orderTop
      rw [HahnSeries.orderTop_mul, orderTop_inv_eq hw_ne, (order_eq_of_orderTop_eq_wt hw_o).2, hy_o, ← wt_add, hA_cast]
      apply wt_le_wt.mpr; push_cast; ring_nf; rfl
    have hmargin : 1 ≤ (p : ℤ) * (A : ℤ) - (((p ^ 10 : ℕ) : ℤ) * (d₀ : ℤ)) := by
      rw [hA_cast]
      have hpos := poly_p2_sub_p_sub_1_pos hp2 hd₀ 9
      have heq : (p : ℤ) * ((((p ^ 10 : ℕ) : ℤ) - ((p ^ 8 : ℕ) : ℤ)) * (d₀ : ℤ)) - ((p ^ 10 : ℕ) : ℤ) * (d₀ : ℤ) =
          ((p : ℤ) ^ 2 - (p : ℤ) - 1) * (p : ℤ) ^ 9 * (d₀ : ℤ) := by push_cast; ring
      linarith
    rw [heis_small_fst_linearize hA_ge1 hwinvy_m hy_o.ge hmargin]
    refine ⟨0, ?_⟩
    simp only [map_zero, zero_mul, add_zero]
    have hdiff_m1 : (w⁻¹ - w₀⁻¹) * y ^ 2 ∈ m_ideal p 1 := by
      change wt 1 ≤ ((w⁻¹ - w₀⁻¹) * y ^ 2).orderTop
      have hy2_o : (y ^ 2).orderTop = wt (-(2 * ((p ^ 10 : ℕ) : ℤ) * (d₀ : ℤ))) := by
        rw [orderTop_pow_of_ne_zero hy_ne 2, (order_eq_of_orderTop_eq_wt hy_o).2]; congr 1; ring
      have hmul := wt_le_orderTop_mul hinv_diff hy2_o.ge
      refine (wt_le_wt.mpr ?_).trans hmul
      have hpos := poly_k_p2_sub_1_pos hp2 hd₀ 1 le_rfl 8
      have heq : 1 - 2 * -((2 * ((p ^ 10 : ℕ) : ℤ) - ((p ^ 8 : ℕ) : ℤ)) * (d₀ : ℤ)) +
          -(2 * ((p ^ 10 : ℕ) : ℤ) * (d₀ : ℤ)) =
          1 + 2 * (((p : ℤ) ^ 2 - 1) * (p : ℤ) ^ 8 * (d₀ : ℤ)) := by push_cast; ring
      linarith
    have hw₀inv_y2 : w₀⁻¹ * y ^ 2 = S_r ^ (p ^ 7) := by
      calc w₀⁻¹ * y ^ 2
          = (w₀_r ^ (p ^ 7))⁻¹ * (y_r ^ (p ^ 7)) ^ 2 := by rw [hy_from_r]
        _ = (w₀_r⁻¹ * y_r ^ 2) ^ (p ^ 7) := by
            rw [← inv_pow, ← pow_mul, mul_comm (p ^ 7) 2, pow_mul, ← mul_pow]
        _ = S_r ^ (p ^ 7) := by
            congr 1; dsimp only [w₀_r]
            rw [mul_inv, inv_inv, mul_comm (y_r ^ 2)⁻¹, mul_assoc,
              inv_mul_cancel₀ (pow_ne_zero 2 hy_r_ne), mul_one]
    have hS_sub_c2 : ASZero p (S_r ^ (p ^ 7) - c₂) := by
      dsimp only [S_r]; rw [hadd_p, ← hwp_p, add_sub_assoc]
      exact asZero_add ⟨_, rfl⟩ (asZero_pow_p_pow_sub c₂ 7)
    have hrew : -(w⁻¹ * y) * y + c₂ = -((w⁻¹ - w₀⁻¹) * y ^ 2) - (S_r ^ (p ^ 7) - c₂) := by
      rw [← hw₀inv_y2]; ring
    rw [hrew]; exact asZero_sub (asZero_neg (asZero_of_mem_m hdiff_m1)) hS_sub_c2
  · -- **(Eq3) `Heis p (w * y) (w * y) c₃`:**
    have hwy_eq : w * y = w₂ * y + wp p δA := by
      dsimp only [w, η₃]; rw [add_mul, mul_comm y⁻¹, mul_assoc, inv_mul_cancel₀ hy_ne, mul_one]
    have hu2_wpδA_m1 : u₂ * wp p δA ∈ m_ideal p 1 := by
      change wt 1 ≤ (u₂ * wp p δA).orderTop
      exact (wt_le_wt.mpr (by linarith)).trans (wt_le_orderTop_mul hu₂_o.ge hwpδA_ge)
    have hδA_wpδA_m1 : δA * wp p δA ∈ m_ideal p 1 :=
      m_ideal_mono (by omega) (mul_mem_m_ideal hδA_m1 hwpδA_m1)
    have hsec : (u₂ + δA) * (w * y) + c₃ =
        (R3_rt ^ (p ^ 3) - R3_rt) + (u₂ * wp p δA + δA * wp p δA) := by
      rw [hwy_eq]
      have h1 : u₂ * (w₂ * y) = R3_rt ^ (p ^ 3) := by
        dsimp only [u₂, w₂, R3_rt]; rw [hy_from_L, ← mul_pow, ← mul_pow]
      have h2 : δA * (w₂ * y) = -(R3_rt + c₃) := by
        dsimp only [δA]; rw [neg_mul, mul_comm (w₂ * y)⁻¹, mul_assoc, inv_mul_cancel₀ hw₂y_ne, mul_one]
      have hexp : (u₂ + δA) * (w₂ * y + wp p δA) + c₃ =
          u₂ * (w₂ * y) + δA * (w₂ * y) + c₃ + (u₂ * wp p δA + δA * wp p δA) := by ring
      rw [hexp, h1, h2]; ring
    obtain ⟨z₂, hz₂⟩ := asZero_add (asZero_pow_p_pow_sub R3_rt 3)
      (asZero_of_mem_m (add_mem_m_ideal hu2_wpδA_m1 hδA_wpδA_m1))
    exact ⟨u₂ + δA, z₂, hwy_wp, by rw [hsec]; exact hz₂⟩
  · -- **(Eq4) `Heis p (w⁻¹ * y) (w⁻¹ * y) 0`:**
    have hwinvy_m1 : w⁻¹ * y ∈ m_ideal p 1 := by
      change wt 1 ≤ (w⁻¹ * y).orderTop
      rw [HahnSeries.orderTop_mul, orderTop_inv_eq hw_ne, (order_eq_of_orderTop_eq_wt hw_o).2, hy_o, ← wt_add]
      apply wt_le_wt.mpr
      have hpos := poly_k_p2_sub_1_pos hp2 hd₀ 1 le_rfl 8
      have heq : -(-((2 * ((p ^ 10 : ℕ) : ℤ) - ((p ^ 8 : ℕ) : ℤ)) * (d₀ : ℤ))) + -(((p ^ 10 : ℕ) : ℤ) * (d₀ : ℤ)) =
          (1 * (p : ℤ) ^ 2 - 1) * (p : ℤ) ^ 8 * (d₀ : ℤ) := by push_cast; ring
      linarith
    rw [heis_of_mem_m (A := 1) (vb := 1) le_rfl hwinvy_m1 hwinvy_m1 (by omega)]
    exact ⟨0, by simp [asZero_zero]⟩

/-- **Referee §5A 4-Spoof Indistinguishability Corollary (`heis_twoscale_4eq_spoof_indistinguishability`):**
For EVERY prime `p ≥ 2` and EVERY triple of fixed targets `c₁, c₂, c₃` of pole depth `≤ B`,
the 4-equation non-abelian Heisenberg bundle holds simultaneously for:
- Target `H`: `t^{-p^{10} d₀}` (e.g., `d₀ = p^k`),
- Spoof 1 (non-`p`-power monomial): `t^{-m · p^{10} d₀}` (`p ∤ m`),
- Spoof 2 (AS-equivalent): `(t^{-1} + wp(t^{-d₀}))^{p^{10}}`,
- Spoof 3 (`K^p`-unit twist): `((1 + t) * t^{-d₀})^{p^{10}}`,
- Spoof 4 (multi-digit Frobenius iterate): `(t^{-p d₀} + t^{-d₀})^{p^{10}}`! -/
theorem heis_twoscale_4eq_spoof_indistinguishability {d₀ B : ℕ} (hd₀ : 1 ≤ d₀) (hB : B < p * d₀)
    {c₁ c₂ c₃ : K p} (hc₁ : wt (-(B : ℤ)) ≤ c₁.orderTop)
    (hc₂ : wt (-(B : ℤ)) ≤ c₂.orderTop) (hc₃ : wt (-(B : ℤ)) ≤ c₃.orderTop) :
    let P : K p → Prop := fun y =>
      ∃ w : K p, w ≠ 0 ∧
        Heis p (w * y) y c₁ ∧ Heis p (w⁻¹ * y) y c₂ ∧
        Heis p (w * y) (w * y) c₃ ∧ Heis p (w⁻¹ * y) (w⁻¹ * y) 0
    P ((HahnSeries.single (-(d₀ : ℤ)) 1) ^ (p ^ 10)) ∧
    P ((HahnSeries.single (-1) 1 + wp p (HahnSeries.single (-(d₀ : ℤ)) 1)) ^ (p ^ 10)) ∧
    P (((1 + HahnSeries.single 1 1) * HahnSeries.single (-(d₀ : ℤ)) 1) ^ (p ^ 10)) ∧
    P ((HahnSeries.single (-((p * d₀ : ℕ) : ℤ)) 1 + HahnSeries.single (-(d₀ : ℤ)) 1) ^ (p ^ 10)) := by
  dsimp only
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h1_o : (HahnSeries.single (-(d₀ : ℤ)) (1 : ZMod p)).orderTop = wt (-(d₀ : ℤ)) :=
    orderTop_single_wt (one_ne_zero : (1 : ZMod p) ≠ 0)
  have h1_ne : (HahnSeries.single (-(d₀ : ℤ)) (1 : ZMod p) : K p) ≠ 0 :=
    (order_eq_of_orderTop_eq_wt h1_o).1
  have hwp_o : (wp p (HahnSeries.single (-(d₀ : ℤ)) (1 : ZMod p))).orderTop = wt (-((p * d₀ : ℕ) : ℤ)) := by
    dsimp [wp]
    have hpow_o : ((HahnSeries.single (-(d₀ : ℤ)) (1 : ZMod p)) ^ p).orderTop = wt (-((p * d₀ : ℕ) : ℤ)) := by
      rw [orderTop_pow_of_ne_zero h1_ne p, (order_eq_of_orderTop_eq_wt h1_o).2]; congr 1; push_cast; ring
    exact orderTop_sub_eq_wt_of_lt hpow_o (by rw [h1_o, wt_le_wt]; nlinarith)
  have h2_o : (HahnSeries.single (-1) (1 : ZMod p) + wp p (HahnSeries.single (-(d₀ : ℤ)) 1)).orderTop =
      wt (-((p * d₀ : ℕ) : ℤ)) := by
    rw [add_comm]
    exact orderTop_add_eq_wt_of_lt hwp_o
      (by rw [orderTop_single_wt (one_ne_zero : (1 : ZMod p) ≠ 0), wt_le_wt]; push_cast; nlinarith)
  have h2_ne : (HahnSeries.single (-1) (1 : ZMod p) + wp p (HahnSeries.single (-(d₀ : ℤ)) 1) : K p) ≠ 0 :=
    (order_eq_of_orderTop_eq_wt h2_o).1
  have hunit_o : ((1 : K p) + HahnSeries.single 1 1).orderTop = wt 0 :=
    orderTop_add_eq_wt_of_lt HahnSeries.orderTop_one
      (by rw [orderTop_single_wt (one_ne_zero : (1 : ZMod p) ≠ 0), wt_le_wt]; omega)
  have h3_o : (((1 : K p) + HahnSeries.single 1 1) * HahnSeries.single (-(d₀ : ℤ)) 1).orderTop = wt (-(d₀ : ℤ)) := by
    rw [HahnSeries.orderTop_mul, hunit_o, h1_o, ← wt_add, zero_add]
  have h3_ne : (((1 : K p) + HahnSeries.single 1 1) * HahnSeries.single (-(d₀ : ℤ)) 1 : K p) ≠ 0 :=
    (order_eq_of_orderTop_eq_wt h3_o).1
  have h4_o : (HahnSeries.single (-((p * d₀ : ℕ) : ℤ)) (1 : ZMod p) + HahnSeries.single (-(d₀ : ℤ)) 1).orderTop =
      wt (-((p * d₀ : ℕ) : ℤ)) :=
    orderTop_add_eq_wt_of_lt (orderTop_single_wt (one_ne_zero : (1 : ZMod p) ≠ 0))
      (by rw [h1_o, wt_le_wt, Nat.cast_mul]; nlinarith)
  have h4_ne : (HahnSeries.single (-((p * d₀ : ℕ) : ℤ)) (1 : ZMod p) + HahnSeries.single (-(d₀ : ℤ)) 1 : K p) ≠ 0 :=
    (order_eq_of_orderTop_eq_wt h4_o).1
  have hpd₀ : 1 ≤ p * d₀ := by nlinarith
  have hBp : B < p * (p * d₀) := by nlinarith
  exact ⟨
    heis_twoscale_4eq_Kp10 hd₀ h1_ne (order_eq_of_orderTop_eq_wt h1_o).2 hB hc₁ hc₂ hc₃,
    heis_twoscale_4eq_Kp10 hpd₀ h2_ne (order_eq_of_orderTop_eq_wt h2_o).2 hBp hc₁ hc₂ hc₃,
    heis_twoscale_4eq_Kp10 hd₀ h3_ne (order_eq_of_orderTop_eq_wt h3_o).2 hB hc₁ hc₂ hc₃,
    heis_twoscale_4eq_Kp10 hpd₀ h4_ne (order_eq_of_orderTop_eq_wt h4_o).2 hBp hc₁ hc₂ hc₃⟩

end TwoScaleHeisenbergDecoupling

end MVLean.Research.LaurentDecidability.HeisenbergImperfectAS
