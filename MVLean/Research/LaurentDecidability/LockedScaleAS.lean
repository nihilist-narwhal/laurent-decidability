import MVLean.Research.LaurentDecidability.CoupledArtinSchreier

/-!
# Frontier N1(a): Scale-Locked Nonlinear Imperfect Artin–Schreier Hypersurfaces

This module formalizes the exact algebraic structure and **Kill Verdict** for Frontier N1(a)
over the imperfect Laurent series field `K p := LaurentSeries (ZMod p)` ($\mathbb{F}_p((t))$).

In `CoupledArtinSchreier.lean` (`imperfect_F3_quadratic_coupling`, `imperfect_F3_non_affine`),
we showed that pinning the valuation scale blocks $K^{p^N}$ decoupling and creates genuine
non-affine quadratic Artin–Schreier hypersurfaces in imperfect $\mathbb{F}_p((t))$. Here we
prove that these scale-locked nonlinear hypersurfaces **nonetheless collapse cleanly** against
the Referee §5A spoofs:

1. **Exact AS Invariant Characterization & Constructive Hensel $d$-th Roots (Section 1):**
   - `inWP_of_hasOrdGe_one`: $\mathfrak{m} \subseteq \wp(K)$ constructively over $\mathbb{F}_p((t))$.
   - `inWP_iff_invariants_zero` / `asEq_iff_invariants_eq`: $f \in \wp(K)$ iff $f_0 = 0$ and
     $\psi_k(f) = 0$ for all negative primitive $k < 0, p \nmid k$.
   - `exists_principalUnit_root`: constructive Hensel $d$-th root $\alpha \in 1 + t^D \mathcal{O}$
     for every $w \in 1 + t^D \mathcal{O}$ ($D \ge 1$) and $p \nmid d$.
2. **Theorem 1 — Exact Reparametrization Collapse on Pinned Ideals, Shells & Balls (Section 2):**
   - `pinned_ideal_reparam_collapse`: For any $y_2 = w y_1$ with $w \in 1 + t^D \mathcal{O}$ and
     any valuation-invariant domain $U \subseteq \mathfrak{m}^k$ (ideals $\mathfrak{m}^k$, exact
     shells $v(u) = k$), every mixed-degree polynomial tuple $\sum c u^d y^e$ with $d k + D > e M$
     on unbalanced terms ($d \ne e$) produces the **literal set-theoretically identical** joint
     AS image for $y_1$ and $y_2$ — killing Spoof 4 $(t^{-p}+t^{-1})^{p^n}$, Spoof 2
     $(t^{-1}+\wp(t^{-d_0}))^{p^n}$, and deep Spoof 3 $(1+c t^{p^r}) t^{-p^n}$.
   - `pure_degree_hensel_collapse`: Single nonlinear degree $u^d y$ ($p \nmid d$) collapses
     identically for **all** principal units $w \in 1 + \mathfrak{m}$ ($D = 1$).
   - `ball_centered_collapse` & `pinned_poly_and_linear_collapse`: Collapse of ball-centered
     maps on $B^\circ(y, -M + \delta)$ ($D > \delta$) and $(x^{d_i}, y x)$ on $v(x) \ge -k$
     ($D > d_{\max} k$).
3. **Exact $p$-Basis Structure of $R_{z^p}$ (Section 3):**
   - `Rker_Kp_structure` & `Rker_Kp_mk`: Exact characterization of $u = u_0^p + r \in R_{z^p}$
     showing $v(r) \ge (p - 1) m + 1$ and $r z^p \equiv -\mathrm{NF}_<(u_0 z) \pmod{\mathfrak{m}}$.
4. **Theorem 2 — Exact Stratified-Cone Classification on $R_{z^p}$ (Section 4):**
   - `Kp_nonlinear_Ry_image_exact`: For ANY prime $p$, ANY $g \in \mathbb{F}_p[X]$ with
     lowest-degree term $c_d X^d$ ($d \ge 2, p \nmid d, c_d \ne 0$), and ANY $y = z^p \in K^p \setminus \mathcal{O}$
     of depth $p m$, the exact image $\{ [g(u) y] \mid u \in R_y \}$ equals the leading-power
     stratified cone `InStratifiedCone p d m (c_d * c_0)` — **100% independent** of all higher
     unit digits $w \in 1 + \mathfrak{m}$ (even $D = p$, killing Spoof 3 for **all** $r \ge 1$,
     all Spoof 4, and all leading-$1$ Spoof 2!) and **100% independent** of all higher terms
     of $g(u)$!
5. **Theorem 3 — Bilinear Pairing Surjectivity on $R_{z^p} \times R_{z^p}$ (Section 5):**
   - `Kp_bilinear_Ry_surjective`: For every prime $p \ge 2$, $m \ge 2$, and $y = z^p$,
     $\{[u v y] \mid u, v \in R_y\}$ is the **entire** linear ray box $\mathcal{B}_m$,
     independent of both $w \in 1 + \mathfrak{m}$ and leading residue $c_0 \in \mathbb{F}_p^\times$.
6. **Theorem 4 — Frobenius Descent on $R_y \cap R_{y^2}$ ($p \ge 3$) & Non-$K^p$ Sharpness (Section 6):**
   - `Rker_inter_sq_frobenius_descent` & `Rker_inter_sq_nonlinear_drop`: For odd $p \ge 3$ and
     $y = z^p$, $u \in R_y \cap R_{y^2}$ forces $u = u_0^p + r$ with $u_0 \in R_z$ and
     $v(r) \ge p m + 1$, dropping $[u^d y] = [u_0^d z]$ one Frobenius layer.
   - `non_Kp_breaks_cone_F3`: Concrete witness on `LaurentSeries (ZMod 3)` proving non-$K^3$
     unit twists $(1 + t) t^{-12}$ genuinely escape the Theorem 2 cone (sharpness of $y \in K^p$).
-/

noncomputable section

namespace MVLean.Research.LaurentDecidability.LockedScaleAS

open Finset MVLean.Research.LaurentDecidability.CoupledAS

/-! ### Section 1: Exact Order API, $\mathfrak{m} \subseteq \wp(K)$, AS Invariants & Hensel Roots -/

section LaurentCore

/-- Concrete imperfect Laurent series field `𝔽_p((t))`. -/
abbrev K (p : ℕ) := LaurentSeries (ZMod p)

/-- Monomial `t^n` in `𝔽_p((t))`. -/
abbrev tPow (p : ℕ) (n : ℤ) : K p := HahnSeries.single n (1 : ZMod p)

/-- `HasOrdGe x n` means `v(x) ≥ n`, i.e. all coefficients strictly below `n` vanish. -/
def HasOrdGe {p : ℕ} (x : K p) (n : ℤ) : Prop :=
  ∀ i : ℤ, i < n → x.coeff i = 0

/-- `HasOrdEq x n` means `v(x) = n`, i.e. `v(x) ≥ n` and `x_n ≠ 0`. -/
def HasOrdEq {p : ℕ} (x : K p) (n : ℤ) : Prop :=
  HasOrdGe x n ∧ x.coeff n ≠ 0

/-- Principal unit `w ∈ 1 + t^D 𝒪`. -/
def IsPrincipalUnit {p : ℕ} (w : K p) (D : ℕ) : Prop :=
  HasOrdGe (w - 1) (D : ℤ)

private theorem coeff_order_ne_zero {p : ℕ} {f : K p} (hf : f ≠ 0) :
    f.coeff f.order ≠ 0 := by
  have h := HahnSeries.leadingCoeff_ne_zero.mpr hf
  rw [HahnSeries.leadingCoeff, HahnSeries.orderTop] at h
  rw [HahnSeries.order]
  simp only [hf, ↓reduceDIte] at h ⊢
  exact h

theorem hasOrdGe_iff_order {p : ℕ} {x : K p} (hx : x ≠ 0) (n : ℤ) :
    HasOrdGe x n ↔ n ≤ x.order := by
  constructor
  · intro h
    by_contra hlt
    exact coeff_order_ne_zero hx (h x.order (lt_of_not_ge hlt))
  · intro hle i hi
    exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hi hle)

private theorem supp_bddBelow_of_forall_lt {p : ℕ} (b : ℤ → ZMod p) (L : ℤ)
    (hb : ∀ i : ℤ, i < L → b i = 0) : BddBelow (Function.support b) :=
  ⟨L, fun i hi => by by_contra h; exact hi (hb i (lt_of_not_ge h))⟩

theorem hasOrdEq_ne_zero {p : ℕ} {x : K p} {n : ℤ} (h : HasOrdEq x n) : x ≠ 0 := by
  intro hz
  have h2 := h.2
  rw [hz, HahnSeries.coeff_zero] at h2
  exact h2 rfl

theorem hasOrdEq_order {p : ℕ} {x : K p} {n : ℤ} (h : HasOrdEq x n) : x.order = n := by
  have hne := hasOrdEq_ne_zero h
  have hle : n ≤ x.order := (hasOrdGe_iff_order hne n).mp h.1
  have hge : x.order ≤ n := by
    by_contra hlt
    exact h.2 (HahnSeries.coeff_eq_zero_of_lt_order (lt_of_not_ge hlt))
  exact le_antisymm hge hle

theorem hasOrdGe_zero {p : ℕ} (n : ℤ) : HasOrdGe (0 : K p) n := fun _ _ => HahnSeries.coeff_zero

theorem hasOrdGe_one {p : ℕ} : HasOrdGe (1 : K p) 0 := by
  intro i hi
  change (HahnSeries.single (0 : ℤ) (1 : ZMod p)).coeff i = 0
  rw [HahnSeries.coeff_single]
  split_ifs with h
  · omega
  · rfl

theorem hasOrdGe_mono {p : ℕ} {x : K p} {m n : ℤ} (hmn : m ≤ n) (hx : HasOrdGe x n) :
    HasOrdGe x m :=
  fun i hi => hx i (lt_of_lt_of_le hi hmn)

theorem hasOrdGe_add {p : ℕ} {x y : K p} {n : ℤ} (hx : HasOrdGe x n) (hy : HasOrdGe y n) :
    HasOrdGe (x + y) n := fun i hi => by
  rw [HahnSeries.coeff_add, hx i hi, hy i hi, add_zero]

theorem hasOrdGe_neg {p : ℕ} {x : K p} {n : ℤ} (hx : HasOrdGe x n) : HasOrdGe (-x) n :=
  fun i hi => by rw [HahnSeries.coeff_neg, hx i hi, neg_zero]

theorem hasOrdGe_sub {p : ℕ} {x y : K p} {n : ℤ} (hx : HasOrdGe x n) (hy : HasOrdGe y n) :
    HasOrdGe (x - y) n := fun i hi => by
  rw [HahnSeries.coeff_sub, hx i hi, hy i hi, sub_zero]

theorem hasOrdGe_single {p : ℕ} (n : ℤ) (c : ZMod p) : HasOrdGe (HahnSeries.single n c : K p) n := by
  intro i hi
  rw [HahnSeries.coeff_single]
  split_ifs with h
  · omega
  · rfl

theorem hasOrdGe_sum {p : ℕ} {ι : Type*} (s : Finset ι) (f : ι → K p) (n : ℤ)
    (hf : ∀ i ∈ s, HasOrdGe (f i) n) : HasOrdGe (∑ i ∈ s, f i) n := by
  intro j hj
  rw [HahnSeries.coeff_sum]
  exact Finset.sum_eq_zero fun i hi => hf i hi j hj

theorem hasOrdGe_mul {p : ℕ} [Fact p.Prime] {x y : K p} {m n : ℤ}
    (hx : HasOrdGe x m) (hy : HasOrdGe y n) : HasOrdGe (x * y) (m + n) := by
  by_cases hx0 : x = 0
  · simp [hx0, hasOrdGe_zero]
  by_cases hy0 : y = 0
  · simp [hy0, hasOrdGe_zero]
  rw [hasOrdGe_iff_order (mul_ne_zero hx0 hy0), HahnSeries.order_mul hx0 hy0]
  exact add_le_add ((hasOrdGe_iff_order hx0 m).mp hx) ((hasOrdGe_iff_order hy0 n).mp hy)

theorem hasOrdGe_pow {p : ℕ} [Fact p.Prime] {x : K p} {n : ℤ} (hx : HasOrdGe x n) (d : ℕ) :
    HasOrdGe (x ^ d) ((d : ℤ) * n) := by
  induction d with
  | zero => simpa using hasOrdGe_one (p := p)
  | succ d ih =>
    rw [pow_succ]
    have hmul := hasOrdGe_mul ih hx
    have heq : ((d + 1 : ℕ) : ℤ) * n = (d : ℤ) * n + n := by push_cast; ring
    rwa [heq]

theorem hasOrdGe_coeff_mul_add {p : ℕ} [Fact p.Prime] {x y : K p} {m n : ℤ}
    (hx : HasOrdGe x m) (hy : HasOrdGe y n) :
    (x * y).coeff (m + n) = x.coeff m * y.coeff n := by
  let x₀ : K p := HahnSeries.single m (x.coeff m)
  let y₀ : K p := HahnSeries.single n (y.coeff n)
  let rx : K p := x - x₀
  let ry : K p := y - y₀
  have hrx : HasOrdGe rx (m + 1) := by
    intro i hi
    dsimp only [rx, x₀]
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_single]
    by_cases him : i = m
    · subst him; simp
    · simp only [him, ↓reduceIte, sub_zero]
      exact hx i (by omega)
  have hry : HasOrdGe ry (n + 1) := by
    intro i hi
    dsimp only [ry, y₀]
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_single]
    by_cases hin : i = n
    · subst hin; simp
    · simp only [hin, ↓reduceIte, sub_zero]
      exact hy i (by omega)
  have hx0_ord : HasOrdGe x₀ m := hasOrdGe_single m (x.coeff m)
  have hy0_ord : HasOrdGe y₀ n := hasOrdGe_single n (y.coeff n)
  have hexp : x * y = x₀ * y₀ + x₀ * ry + rx * y₀ + rx * ry := by
    have hx_eq : x = x₀ + rx := by dsimp only [rx]; abel
    have hy_eq : y = y₀ + ry := by dsimp only [ry]; abel
    rw [hx_eq, hy_eq]; ring
  rw [hexp, HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_add]
  have h1 : (x₀ * ry).coeff (m + n) = 0 := hasOrdGe_mul hx0_ord hry (m + n) (by omega)
  have h2 : (rx * y₀).coeff (m + n) = 0 := hasOrdGe_mul hrx hy0_ord (m + n) (by omega)
  have h3 : (rx * ry).coeff (m + n) = 0 := hasOrdGe_mul hrx hry (m + n) (by omega)
  rw [h1, h2, h3, add_zero, add_zero, add_zero]
  dsimp only [x₀, y₀]
  rw [HahnSeries.single_mul_single, HahnSeries.coeff_single]
  simp

theorem hasOrdEq_mul {p : ℕ} [Fact p.Prime] {x y : K p} {m n : ℤ}
    (hx : HasOrdEq x m) (hy : HasOrdEq y n) : HasOrdEq (x * y) (m + n) := by
  refine ⟨hasOrdGe_mul hx.1 hy.1, ?_⟩
  rw [hasOrdGe_coeff_mul_add hx.1 hy.1]
  exact mul_ne_zero hx.2 hy.2

theorem hasOrdEq_pow {p : ℕ} [Fact p.Prime] {x : K p} {n : ℤ} (hx : HasOrdEq x n) (d : ℕ) :
    HasOrdEq (x ^ d) ((d : ℤ) * n) := by
  induction d with
  | zero =>
    refine ⟨by simpa using hasOrdGe_one (p := p), ?_⟩
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    change (HahnSeries.single (0 : ℤ) (1 : ZMod p)).coeff 0 ≠ 0
    simp
  | succ d ih =>
    rw [pow_succ]
    have hmul := hasOrdEq_mul ih hx
    have heq : ((d + 1 : ℕ) : ℤ) * n = (d : ℤ) * n + n := by push_cast; ring
    rwa [heq]

theorem hasOrdGe_pow_coeff {p : ℕ} [Fact p.Prime] {x : K p} {n : ℤ} (hx : HasOrdGe x n) (d : ℕ) :
    (x ^ d).coeff ((d : ℤ) * n) = (x.coeff n) ^ d := by
  induction d with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    change (HahnSeries.single (0 : ℤ) (1 : ZMod p)).coeff 0 = 1
    simp
  | succ d ih =>
    rw [pow_succ, pow_succ]
    have heq : ((d + 1 : ℕ) : ℤ) * n = (d : ℤ) * n + n := by push_cast; ring
    rw [heq, hasOrdGe_coeff_mul_add (hasOrdGe_pow hx d) hx, ih]

theorem hasOrdEq_inv {p : ℕ} [Fact p.Prime] {x : K p} {n : ℤ} (hx : HasOrdEq x n) :
    HasOrdEq x⁻¹ (-n) := by
  have hx0 : x ≠ 0 := hasOrdEq_ne_zero hx
  have hinv0 : x⁻¹ ≠ 0 := inv_ne_zero hx0
  have hmul_ord : (x * x⁻¹).order = x.order + x⁻¹.order := HahnSeries.order_mul hx0 hinv0
  have h1_ord : (1 : K p).order = 0 := by
    have h1 : HasOrdEq (1 : K p) 0 := by
      refine ⟨hasOrdGe_one, ?_⟩
      change (HahnSeries.single (0 : ℤ) (1 : ZMod p)).coeff 0 ≠ 0
      simp
    exact hasOrdEq_order h1
  rw [mul_inv_cancel₀ hx0, h1_ord, hasOrdEq_order hx] at hmul_ord
  have hinv_ord : x⁻¹.order = -n := by linarith
  have hge : HasOrdGe x⁻¹ (-n) := (hasOrdGe_iff_order hinv0 (-n)).mpr hinv_ord.ge
  refine ⟨hge, ?_⟩
  rw [← hinv_ord]
  exact coeff_order_ne_zero hinv0

theorem hasOrdEq_single {p : ℕ} [Fact p.Prime] (n : ℤ) {c : ZMod p} (hc : c ≠ 0) :
    HasOrdEq (HahnSeries.single n c : K p) n :=
  ⟨hasOrdGe_single n c, by simpa using hc⟩

theorem isPrincipalUnit_hasOrdEq_zero {p : ℕ} [Fact p.Prime] {w : K p} {D : ℕ}
    (hD : 1 ≤ D) (hw : IsPrincipalUnit w D) : HasOrdEq w 0 := by
  have h1 : HasOrdGe (w - 1) 1 := hasOrdGe_mono (by exact_mod_cast hD) hw
  have hge : HasOrdGe w 0 := by
    have heq : w = (w - 1) + 1 := by ring
    rw [heq]
    exact hasOrdGe_add (hasOrdGe_mono (by omega) h1) hasOrdGe_one
  have hc0 : w.coeff 0 = 1 := by
    have h0 := h1 0 (by omega)
    rw [HahnSeries.coeff_sub] at h0
    have h10 : (1 : K p).coeff 0 = 1 := by
      change (HahnSeries.single (0 : ℤ) (1 : ZMod p)).coeff 0 = 1
      simp
    rw [h10] at h0
    exact sub_eq_zero.mp h0
  exact ⟨hge, by rw [hc0]; exact one_ne_zero⟩

theorem isPrincipalUnit_inv {p : ℕ} [Fact p.Prime] {w : K p} {D : ℕ}
    (hD : 1 ≤ D) (hw : IsPrincipalUnit w D) : IsPrincipalUnit w⁻¹ D := by
  have hw_ord : HasOrdEq w 0 := isPrincipalUnit_hasOrdEq_zero hD hw
  have hwinv_ord : HasOrdEq w⁻¹ 0 := by simpa using hasOrdEq_inv hw_ord
  have hw0 : w ≠ 0 := hasOrdEq_ne_zero hw_ord
  have heq : w⁻¹ - 1 = -((w - 1) * w⁻¹) := by
    rw [sub_mul, mul_inv_cancel₀ hw0, one_mul]; ring
  unfold IsPrincipalUnit
  rw [heq]
  have hmul := hasOrdGe_mul hw hwinv_ord.1
  rw [add_zero] at hmul
  exact hasOrdGe_neg hmul

theorem isPrincipalUnit_mul {p : ℕ} [Fact p.Prime] {w₁ w₂ : K p} {D : ℕ}
    (hD : 1 ≤ D) (hw₁ : IsPrincipalUnit w₁ D) (hw₂ : IsPrincipalUnit w₂ D) :
    IsPrincipalUnit (w₁ * w₂) D := by
  have hw₁0 := (isPrincipalUnit_hasOrdEq_zero hD hw₁).1
  have heq : w₁ * w₂ - 1 = w₁ * (w₂ - 1) + (w₁ - 1) := by ring
  unfold IsPrincipalUnit
  rw [heq]
  have h1 := hasOrdGe_mul hw₁0 hw₂
  rw [zero_add] at h1
  exact hasOrdGe_add h1 hw₁

theorem isPrincipalUnit_pow {p : ℕ} [Fact p.Prime] {w : K p} {D : ℕ}
    (hD : 1 ≤ D) (hw : IsPrincipalUnit w D) (n : ℕ) : IsPrincipalUnit (w ^ n) D := by
  induction n with
  | zero => simp [IsPrincipalUnit, hasOrdGe_zero]
  | succ n ih =>
    rw [pow_succ]
    exact isPrincipalUnit_mul hD ih hw

theorem isPrincipalUnit_zpow {p : ℕ} [Fact p.Prime] {w : K p} {D : ℕ}
    (hD : 1 ≤ D) (hw : IsPrincipalUnit w D) (n : ℤ) : IsPrincipalUnit (w ^ n) D := by
  cases n with
  | ofNat k =>
    simpa using isPrincipalUnit_pow hD hw k
  | negSucc k =>
    rw [zpow_negSucc]
    exact isPrincipalUnit_inv hD (isPrincipalUnit_pow hD hw (k + 1))

/-! #### Constructive Maximal-Ideal Artin–Schreier Surjectivity ($\mathfrak{m} \subseteq \wp(K)$) -/

/-- Recursive coefficient solver for `y^p - y = u` when `u ∈ 𝔪` (`HasOrdGe u 1`). -/
private def tailASCoeff (p : ℕ) [Fact p.Prime] (u : K p) : ℕ → ZMod p
  | 0 => 0
  | n + 1 =>
    -u.coeff (n + 1 : ℤ) +
      if p ∣ (n + 1) then tailASCoeff p u ((n + 1) / p) else 0
termination_by n => n
decreasing_by
  exact Nat.div_lt_self (Nat.succ_pos n) (Fact.out : p.Prime).one_lt

/-- **Henselian Maximal Ideal $\mathfrak{m} \subseteq \wp(\mathbb{F}_p((t)))$:**
Every `u : K p` with `HasOrdGe u 1` lies in the image of `wp p`. -/
theorem inWP_of_hasOrdGe_one (p : ℕ) [Fact p.Prime] {u : K p} (hu : HasOrdGe u 1) :
    InWP p u := by
  let b : ℤ → ZMod p := fun n => if n ≤ 0 then 0 else tailASCoeff p u n.toNat
  have hb_lo : ∀ i : ℤ, i < 1 → b i = 0 := fun i hi => by
    dsimp only [b]; split_ifs with h
    · rfl
    · omega
  let y : K p := HahnSeries.ofSuppBddBelow b (supp_bddBelow_of_forall_lt b 1 hb_lo)
  refine ⟨y, ?_⟩
  ext n
  rw [laurent_coeff_wp]
  have hy_coeff (k : ℤ) : y.coeff k = b k := rfl
  simp_rw [hy_coeff]
  by_cases hn : n ≤ 0
  · have hdiv : ∀ _h : (p : ℤ) ∣ n, b (n / (p : ℤ)) = 0 := by
      intro _
      have hp : (0 : ℤ) < (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
      have hq : n / (p : ℤ) ≤ 0 := by
        have h1 := Int.emod_add_mul_ediv n (p : ℤ)
        have h2 := Int.emod_nonneg n hp.ne'
        nlinarith
      exact hb_lo _ (by omega)
    have hbn : b n = 0 := hb_lo n (by omega)
    have hun : u.coeff n = 0 := hu n (by omega)
    rw [hbn, hun]
    split_ifs with hd
    · rw [hdiv hd, sub_zero]
    · simp
  · have hn_pos : 0 < n := by omega
    obtain ⟨m, hm⟩ : ∃ m : ℕ, n = (m + 1 : ℤ) := ⟨(n - 1).toNat, by omega⟩
    have hto : n.toNat = m + 1 := by omega
    have hbn : b n = -u.coeff n + if p ∣ (m + 1) then tailASCoeff p u ((m + 1) / p) else 0 := by
      dsimp only [b]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hn), hto, tailASCoeff.eq_def]
      simp [hm]
    have hdvd_iff : ((p : ℤ) ∣ n) ↔ (p ∣ (m + 1)) := by
      rw [hm]
      exact_mod_cast (Int.ofNat_dvd (m := p) (n := m + 1))
    rw [hbn]
    by_cases hd : p ∣ (m + 1)
    · have hdz : (p : ℤ) ∣ n := hdvd_iff.mpr hd
      rw [ite_eq_left_iff.mpr (fun h => absurd hdz h),
          ite_eq_left_iff.mpr (fun h => absurd hd h)]
      have hq_eq : n / (p : ℤ) = (((m + 1) / p : ℕ) : ℤ) := by
        rw [hm, ← Nat.cast_one, ← Nat.cast_add, ← Int.natCast_ediv]
      have hq_pos : 0 < (m + 1) / p := by
        obtain ⟨q, hq⟩ := hd
        have hq0 : q ≠ 0 := by intro hz; rw [hz, mul_zero] at hq; omega
        rw [hq, Nat.mul_div_cancel_left q (Fact.out : p.Prime).pos]
        omega
      have hbq : b (n / (p : ℤ)) = tailASCoeff p u ((m + 1) / p) := by
        rw [hq_eq]
        dsimp only [b]
        rw [ite_eq_right_iff.mpr (fun h => by omega)]
        exact congrArg (tailASCoeff p u) (Int.toNat_natCast _)
      rw [hbq]; ring
    · have hndz : ¬ ((p : ℤ) ∣ n) := fun h => hd (hdvd_iff.mp h)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hndz),
          ite_eq_right_iff.mpr (fun h => absurd h hd)]
      ring

theorem asEq_of_hasOrdGe_one (p : ℕ) [Fact p.Prime] {a b : K p} (h : HasOrdGe (a - b) 1) :
    ASEq p a b :=
  inWP_of_hasOrdGe_one p h

/-! #### Exact Equivalence: `InWP p f ↔ f_0 = 0 ∧ ∀ primitive k < 0, asRayInv p k f = 0` -/

/-- Exact Artin–Schreier normal form of `f : K p` (finite sum over primitive negative rays + `f_0`). -/
def asNormalForm (p : ℕ) (f : K p) : K p :=
  HahnSeries.single (0 : ℤ) (f.coeff 0) +
    ∑ k ∈ (Finset.Ico f.order 0).filter (fun k => ¬ (p : ℤ) ∣ k),
      HahnSeries.single k (asRayInv p k f)

theorem asEq_asNormalForm (p : ℕ) [Fact p.Prime] (f : K p) :
    ASEq p f (asNormalForm p f) := by
  classical
  have _ : CharP (K p) p :=
    charP_of_injective_ringHom (algebraMap (ZMod p) (K p)).injective p
  -- Split `f = f_le + f_pos` where `f_le = ∑ i ∈ Ico f.order 1, single i (f.coeff i)` and `f_pos ∈ 𝔪`!
  let S : Finset ℤ := Finset.Ico f.order 1
  let f_le : K p := ∑ i ∈ S, HahnSeries.single i (f.coeff i)
  have hf_pos : HasOrdGe (f - f_le) 1 := by
    intro i hi
    rw [HahnSeries.coeff_sub]
    dsimp only [f_le]
    rw [HahnSeries.coeff_sum]
    simp_rw [HahnSeries.coeff_single]
    by_cases hlo : f.order ≤ i
    · have hmem : i ∈ S := Finset.mem_Ico.mpr ⟨hlo, hi⟩
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro hnot; exact absurd hmem hnot
    · have hnot : i ∉ S := fun hm => hlo (Finset.mem_Ico.mp hm).1
      have hz : f.coeff i = 0 := HahnSeries.coeff_eq_zero_of_lt_order (lt_of_not_ge hlo)
      rw [hz, Finset.sum_eq_zero]
      · simp
      · intro x hx
        split_ifs with h
        · exact absurd (h ▸ hx) hnot
        · rfl
  have h1 : ASEq p f f_le := asEq_of_hasOrdGe_one p hf_pos
  -- Each negative term `single i (f.coeff i)` peels via `splitP p (-i).toNat` to its primitive ray!
  let prim : ℤ → ℤ := fun i =>
    if i < 0 then -((splitP p (-i).toNat).2 : ℤ) else 0
  let expP : ℤ → ℕ := fun i =>
    if i < 0 then (splitP p (-i).toNat).1 else 0
  have hpeel_term (i : ℤ) (hi : i < 0) :
      ASEq p (HahnSeries.single i (f.coeff i) : K p) (HahnSeries.single (prim i) (f.coeff i)) := by
    have hsp := (splitP_spec p (-i).toNat).1
    have hi_eq : i = (p : ℤ) ^ (expP i) * prim i := by
      dsimp only [expP, prim]
      rw [ite_eq_left_iff.mpr (fun h => absurd hi h), ite_eq_left_iff.mpr (fun h => absurd hi h)]
      have h1 : ((-i).toNat : ℤ) = -i := Int.toNat_of_nonneg (by omega)
      have h2 : ((p ^ (splitP p (-i).toNat).1 * (splitP p (-i).toNat).2 : ℕ) : ℤ) = -i := by
        rw [← hsp, h1]
      push_cast at h2
      linarith
    have hpow : (HahnSeries.single (prim i) (f.coeff i) : K p) ^ (p ^ expP i) =
        HahnSeries.single i (f.coeff i) := by
      rw [HahnSeries.single_pow, nsmul_eq_mul, Nat.cast_pow, ← hi_eq]
      have hcard : ∀ e : ℕ, (f.coeff i) ^ (p ^ e) = f.coeff i := by
        intro e
        induction e with
        | zero => simp
        | succ e ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
      rw [hcard]
    rw [← hpow]
    exact asEq_pow_p_iter p _ (expP i)
  -- Peel `f_le` term-by-term:
  have h2 : ASEq p f_le (∑ i ∈ S, HahnSeries.single (prim i) (f.coeff i)) := by
    dsimp only [f_le]
    apply asEq_sum p S
    intro i hi
    have hi1 : i < 1 := (Finset.mem_Ico.mp hi).2
    by_cases hneg : i < 0
    · exact hpeel_term i hneg
    · have hi0 : i = 0 := by omega
      subst hi0
      dsimp only [prim]
      simp [asEq_refl]
  -- Group `∑ i ∈ S, single (prim i) (f.coeff i)` into `0` and primitive rays `k ∈ Ico f.order 0`!
  have hgroup : (∑ i ∈ S, (HahnSeries.single (prim i) (f.coeff i) : K p)) = asNormalForm p f := by
    ext n
    rw [HahnSeries.coeff_sum]
    simp_rw [HahnSeries.coeff_single]
    by_cases hn0 : n = 0
    · subst hn0
      have hrhs0 : (asNormalForm p f).coeff 0 = f.coeff 0 := by
        unfold asNormalForm
        rw [HahnSeries.coeff_add, HahnSeries.coeff_single, ite_eq_left rfl, HahnSeries.coeff_sum]
        have hsum0 : ∑ k ∈ (Finset.Ico f.order 0).filter (fun k => ¬ (p : ℤ) ∣ k),
            (HahnSeries.single k (asRayInv p k f) : K p).coeff 0 = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have hk0 : k < 0 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).2
          rw [HahnSeries.coeff_single, ite_eq_right (by omega)]
        rw [hsum0, add_zero]
      rw [hrhs0]
      by_cases hord0 : f.order ≤ 0
      · have h0mem : (0 : ℤ) ∈ S := Finset.mem_Ico.mpr ⟨hord0, by omega⟩
        rw [Finset.sum_eq_single 0]
        · dsimp only [prim]; simp
        · intro i hi hi0
          have hi_lt : i < 0 := by have := (Finset.mem_Ico.mp hi).2; omega
          have hprim_neg : prim i < 0 := by
            dsimp only [prim]
            rw [ite_eq_left_iff.mpr (fun h => absurd hi_lt h)]
            have hpos := splitP_snd_pos p (show (-i).toNat ≠ 0 by omega)
            omega
          simp [show (0 : ℤ) ≠ prim i by omega]
        · intro hnot; exact absurd h0mem hnot
      · have hz : f.coeff 0 = 0 := HahnSeries.coeff_eq_zero_of_lt_order (lt_of_not_ge hord0)
        rw [hz]
        apply Finset.sum_eq_zero
        intro i hi
        have := (Finset.mem_Ico.mp hi).1
        have := (Finset.mem_Ico.mp hi).2
        omega
    · by_cases hcond : f.order ≤ n ∧ n < 0 ∧ ¬ (p : ℤ) ∣ n
      · obtain ⟨hord_n, hn_neg, hnd_n⟩ := hcond
        have hn_mem : n ∈ (Finset.Ico f.order 0).filter (fun k => ¬ (p : ℤ) ∣ k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hord_n, hn_neg⟩, hnd_n⟩
        have hrhs_n : (asNormalForm p f).coeff n = asRayInv p n f := by
          unfold asNormalForm
          rw [HahnSeries.coeff_add, HahnSeries.coeff_single, ite_eq_right hn0, zero_add, HahnSeries.coeff_sum]
          rw [Finset.sum_eq_single n]
          · rw [HahnSeries.coeff_single, ite_eq_left rfl]
          · intro k _ hkn; rw [HahnSeries.coeff_single, ite_eq_right (Ne.symm hkn)]
          · intro hnot; exact absurd hn_mem hnot
        rw [hrhs_n]
        -- Show `∑ i ∈ S, (if n = prim i then f.coeff i else 0) = asRayInv p n f`!
        let M := (-f.order).toNat + 1
        rw [asRayInv_eq_sum_range p hn_neg f (M := M) le_rfl]
        -- Bijection between `e ∈ range M` with `p^e * n ≥ f.order` and `i ∈ S` with `prim i = n`!
        trans (∑ i ∈ S.filter (fun i => n = prim i), f.coeff i)
        · rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro i _
          by_cases h : n = prim i <;> simp [h]
        symm
        have hfilt_M :
            ∑ e ∈ Finset.range M, f.coeff ((p : ℤ) ^ e * n) =
            ∑ e ∈ (Finset.range M).filter (fun e => f.order ≤ (p : ℤ) ^ e * n),
              f.coeff ((p : ℤ) ^ e * n) := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro e he hnot
          have hlt : (p : ℤ) ^ e * n < f.order := by
            simp only [Finset.mem_filter, he, true_and, not_le] at hnot
            exact hnot
          exact HahnSeries.coeff_eq_zero_of_lt_order hlt
        rw [hfilt_M]
        apply Finset.sum_bij (fun e _ => (p : ℤ) ^ e * n)
        · intro e he
          have hlo := (Finset.mem_filter.mp he).2
          have hp_pos : (0 : ℤ) < (p : ℤ) ^ e :=
            pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) e
          have hneg_prod : (p : ℤ) ^ e * n < 0 := mul_neg_of_pos_of_neg hp_pos hn_neg
          refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo, by omega⟩, ?_⟩
          dsimp only [prim]
          rw [ite_eq_left_iff.mpr (fun h => absurd hneg_prod h)]
          have hnd_nat : ¬ p ∣ (-n).toNat := by
            intro hd; apply hnd_n
            have h1 : ((-n).toNat : ℤ) = -n := Int.toNat_of_nonneg (by omega)
            have h2 : (p : ℤ) ∣ -n := by rw [← h1]; exact_mod_cast hd
            exact dvd_neg.mp h2
          have heq_nat : (-((p : ℤ) ^ e * n)).toNat = p ^ e * (-n).toNat := by
            have h1 : -((p : ℤ) ^ e * n) = ((p ^ e * (-n).toNat : ℕ) : ℤ) := by
              push_cast
              rw [Int.toNat_of_nonneg (by omega)]
              ring
            rw [h1]; exact Int.toNat_natCast _
          have hsp_eq := splitP_unique p (show (-((p : ℤ) ^ e * n)).toNat ≠ 0 by omega)
            hnd_nat heq_nat
          rw [hsp_eq]
          have h1 : ((-n).toNat : ℤ) = -n := Int.toNat_of_nonneg (by omega)
          linarith
        · intro e₁ _ e₂ _ heq
          have h1 : (p : ℤ) ^ e₁ = (p : ℤ) ^ e₂ := mul_right_cancel₀ (by omega : n ≠ 0) heq
          have h2 : p ^ e₁ = p ^ e₂ := by exact_mod_cast h1
          exact Nat.pow_right_injective (Fact.out : p.Prime).two_le h2
        · intro i hi
          have hiS := (Finset.mem_filter.mp hi).1
          have hprim_i := (Finset.mem_filter.mp hi).2
          have hi_lo := (Finset.mem_Ico.mp hiS).1
          have hi_hi := (Finset.mem_Ico.mp hiS).2
          have hi_neg : i < 0 := by
            by_contra hge
            dsimp only [prim] at hprim_i
            rw [ite_eq_right_iff.mpr (fun h => absurd h hge)] at hprim_i
            omega
          refine ⟨expP i, ?_, ?_⟩
          · have hi_eq : i = (p : ℤ) ^ expP i * n := by
              have hsp := (splitP_spec p (-i).toNat).1
              have hp_eq : prim i = -((splitP p (-i).toNat).2 : ℤ) := by
                dsimp only [prim]; exact ite_eq_left_iff.mpr fun h => absurd hi_neg h
              have he_eq : expP i = (splitP p (-i).toNat).1 := by
                dsimp only [expP]; exact ite_eq_left_iff.mpr fun h => absurd hi_neg h
              have h1 : ((-i).toNat : ℤ) = -i := Int.toNat_of_nonneg (by omega)
              have h2 : ((p ^ (splitP p (-i).toNat).1 * (splitP p (-i).toNat).2 : ℕ) : ℤ) = -i := by
                rw [← hsp, h1]
              push_cast at h2
              rw [he_eq, hprim_i, hp_eq]; linarith
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, by rwa [← hi_eq]⟩
            -- Prove `expP i < M = (-f.order).toNat + 1`!
            have hlt_pow : expP i < p ^ expP i := lt_of_lt_of_le Nat.lt_two_pow_self
              (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le (expP i))
            have hle_i : (p : ℤ) ^ expP i ≤ -i := by
              have hn1 : n ≤ -1 := by omega
              have hpe : (0 : ℤ) ≤ (p : ℤ) ^ expP i := by positivity
              have hmul : (p : ℤ) ^ expP i * n ≤ (p : ℤ) ^ expP i * (-1) :=
                mul_le_mul_of_nonneg_left hn1 hpe
              linarith
            have hle_ord : -i ≤ -f.order := by omega
            have hle_nat : -f.order ≤ ((-f.order).toNat : ℤ) := Int.self_le_toNat _
            have hpe_le : ((p ^ expP i : ℕ) : ℤ) ≤ ((-f.order).toNat : ℤ) := by
              push_cast; linarith
            have hpe_le_nat : p ^ expP i ≤ (-f.order).toNat := by exact_mod_cast hpe_le
            dsimp only [M]; omega
          · have hsp := (splitP_spec p (-i).toNat).1
            have hp_eq : prim i = -((splitP p (-i).toNat).2 : ℤ) := by
              dsimp only [prim]; exact ite_eq_left_iff.mpr fun h => absurd hi_neg h
            have he_eq : expP i = (splitP p (-i).toNat).1 := by
              dsimp only [expP]; exact ite_eq_left_iff.mpr fun h => absurd hi_neg h
            have h1 : ((-i).toNat : ℤ) = -i := Int.toNat_of_nonneg (by omega)
            have h2 : ((p ^ (splitP p (-i).toNat).1 * (splitP p (-i).toNat).2 : ℕ) : ℤ) = -i := by
              rw [← hsp, h1]
            push_cast at h2
            rw [he_eq, hprim_i, hp_eq]; linarith
        · intro e _; rfl
      · -- `n` is NOT a valid primitive negative ray ≥ `f.order`: BOTH sides are 0!
        have hrhs : (asNormalForm p f).coeff n = 0 := by
          unfold asNormalForm
          rw [HahnSeries.coeff_add, HahnSeries.coeff_single, ite_eq_right hn0, zero_add, HahnSeries.coeff_sum]
          apply Finset.sum_eq_zero
          intro k hk
          have hk1 := Finset.mem_filter.mp hk
          have hk2 := Finset.mem_Ico.mp hk1.1
          rw [HahnSeries.coeff_single, ite_eq_right (fun heq => by subst heq; exact hcond ⟨hk2.1, hk2.2, hk1.2⟩)]
        rw [hrhs]
        apply Finset.sum_eq_zero
        intro i hi
        split_ifs with heq
        · exfalso
          apply hcond
          have hi1 := (Finset.mem_Ico.mp hi).1
          have hi2 := (Finset.mem_Ico.mp hi).2
          have hi_neg : i < 0 := by
            by_contra hge
            dsimp only [prim] at heq
            rw [ite_eq_right_iff.mpr (fun h => absurd h hge)] at heq
            exact hn0 heq
          have hsp := splitP_spec p (-i).toNat
          have hprim_eq : prim i = -((splitP p (-i).toNat).2 : ℤ) := by
            dsimp only [prim]; exact ite_eq_left_iff.mpr fun h => absurd hi_neg h
          have hpos := splitP_snd_pos p (show (-i).toNat ≠ 0 by omega)
          have hle := splitP_snd_le p (-i).toNat
          have hnd_nat : ¬ p ∣ (splitP p (-i).toNat).2 := hsp.2 (by omega)
          have hnd_int : ¬ (p : ℤ) ∣ prim i := by
            rw [hprim_eq, dvd_neg]
            intro hd; exact hnd_nat (by exact_mod_cast hd)
          have hord_le : f.order ≤ prim i := by
            rw [hprim_eq]
            have h1 : ((-i).toNat : ℤ) = -i := Int.toNat_of_nonneg (by omega)
            have h2 : ((splitP p (-i).toNat).2 : ℤ) ≤ -i := by
              rw [← h1]; exact_mod_cast hle
            linarith
          rw [heq]
          exact ⟨hord_le, by rw [hprim_eq]; omega, hnd_int⟩
        · rfl
  rw [← hgroup]
  exact asEq_trans p h1 h2

/-- **Complete Exact Artin–Schreier Membership Criterion on $\mathbb{F}_p((t))$:**
`f ∈ wp(K)` iff `f_0 = 0` and every negative primitive ray invariant `asRayInv p k f` vanishes! -/
theorem inWP_iff_invariants_zero (p : ℕ) [Fact p.Prime] (f : K p) :
    InWP p f ↔ (f.coeff 0 = 0 ∧ ∀ k : ℤ, k < 0 → ¬ (p : ℤ) ∣ k → asRayInv p k f = 0) := by
  have _ : CharP (K p) p :=
    charP_of_injective_ringHom (algebraMap (ZMod p) (K p)).injective p
  constructor
  · intro h
    have h0 : ASEq p f 0 := by simpa [ASEq] using h
    refine ⟨?_, fun k hk hnd => ?_⟩
    · simpa using laurent_coeff_zero_eq_of_asEq p h0
    · have := asRayInv_eq_of_asEq p hk hnd h0
      rw [this]
      unfold asRayInv
      apply Finset.sum_eq_zero; intro _ _; exact HahnSeries.coeff_zero
  · rintro ⟨hf0, hray⟩
    have hnf : asNormalForm p f = 0 := by
      unfold asNormalForm
      rw [hf0, map_zero, zero_add]
      apply Finset.sum_eq_zero
      intro k hk
      have hk1 := Finset.mem_filter.mp hk
      have hk2 := Finset.mem_Ico.mp hk1.1
      rw [hray k hk2.2 hk1.2, map_zero]
    have heq := asEq_asNormalForm p f
    rw [hnf, ASEq, sub_zero] at heq
    exact heq

/-- **Complete Exact Artin–Schreier Congruence Criterion on $\mathbb{F}_p((t))$:** -/
theorem asEq_iff_invariants_eq (p : ℕ) [Fact p.Prime] (f g : K p) :
    ASEq p f g ↔ (f.coeff 0 = g.coeff 0 ∧
      ∀ k : ℤ, k < 0 → ¬ (p : ℤ) ∣ k → asRayInv p k f = asRayInv p k g) := by
  rw [ASEq, inWP_iff_invariants_zero]
  constructor
  · rintro ⟨h0, hr⟩
    refine ⟨sub_eq_zero.mp (by simpa [HahnSeries.coeff_sub] using h0), fun k hk hnd => ?_⟩
    have := hr k hk hnd
    rw [asRayInv_sub p hk] at this
    exact sub_eq_zero.mp this
  · rintro ⟨h0, hr⟩
    refine ⟨by rw [HahnSeries.coeff_sub, h0, sub_self], fun k hk hnd => ?_⟩
    rw [asRayInv_sub p hk, hr k hk hnd, sub_self]

/-! #### Constructive Hensel $d$-th Root of Principal Units ($p \nmid d$) -/

private theorem coeff_pow_prefix_eq {p : ℕ} [Fact p.Prime] {a b : K p} {N : ℕ}
    (ha : HasOrdGe a 0) (hb : HasOrdGe b 0) (hab : HasOrdGe (a - b) (N : ℤ))
    (d : ℕ) : HasOrdGe (a ^ d - b ^ d) (N : ℤ) := by
  induction d with
  | zero => simp [hasOrdGe_zero]
  | succ d ih =>
    have heq : a ^ (d + 1) - b ^ (d + 1) = a ^ d * (a - b) + (a ^ d - b ^ d) * b := by ring
    rw [heq]
    have h1 := hasOrdGe_mul (by simpa using hasOrdGe_pow ha d) hab
    have h2 := hasOrdGe_mul ih hb
    rw [zero_add] at h1
    rw [add_zero] at h2
    exact hasOrdGe_add h1 h2

private theorem coeff_pow_add_single {p : ℕ} [Fact p.Prime] {a : K p} {n : ℕ}
    (ha : HasOrdGe a 0) (ha0 : a.coeff 0 = 1) (hn : 1 ≤ n) (c : ZMod p) (d : ℕ) :
    ((a + HahnSeries.single (n : ℤ) c) ^ d).coeff (n : ℤ) =
      (a ^ d).coeff (n : ℤ) + (d : ZMod p) * c := by
  induction d with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul, add_zero]
  | succ d ih =>
    rw [pow_succ, pow_succ, mul_add]
    rw [HahnSeries.coeff_add]
    have hsc : HasOrdGe (HahnSeries.single (n : ℤ) c : K p) (n : ℤ) := hasOrdGe_single _ _
    have hsum : HasOrdGe (a + HahnSeries.single (n : ℤ) c) 0 :=
      hasOrdGe_add ha (hasOrdGe_mono (by omega) hsc)
    have hpow_ge : HasOrdGe ((a + HahnSeries.single (n : ℤ) c) ^ d) 0 := by
      simpa using hasOrdGe_pow hsum d
    have hpow_c0 : ((a + HahnSeries.single (n : ℤ) c) ^ d).coeff 0 = 1 := by
      have h1 := hasOrdGe_pow_coeff hsum d
      simp only [mul_zero] at h1
      rw [h1, HahnSeries.coeff_add, ha0, HahnSeries.coeff_single]
      simp [show (0 : ℤ) ≠ (n : ℤ) by omega]
    have hterm2 : ((a + HahnSeries.single (n : ℤ) c) ^ d * HahnSeries.single (n : ℤ) c).coeff (n : ℤ) = c := by
      have h := hasOrdGe_coeff_mul_add hpow_ge hsc
      rw [zero_add, hpow_c0, one_mul, HahnSeries.coeff_single] at h
      simpa using h
    have hterm1 : ((a + HahnSeries.single (n : ℤ) c) ^ d * a).coeff (n : ℤ) =
        (a ^ d * a).coeff (n : ℤ) + (d : ZMod p) * c := by
      -- Split `((a + s)^d - a^d) * a` where `(a + s)^d - a^d` has order ≥ n!
      have hdiff_ge : HasOrdGe ((a + HahnSeries.single (n : ℤ) c) ^ d - a ^ d) (n : ℤ) := by
        have h := coeff_pow_prefix_eq hsum ha (by simpa using hsc) d
        exact h
      have heq : (a + HahnSeries.single (n : ℤ) c) ^ d * a =
          a ^ d * a + ((a + HahnSeries.single (n : ℤ) c) ^ d - a ^ d) * a := by ring
      rw [heq, HahnSeries.coeff_add]
      have hmul := hasOrdGe_coeff_mul_add hdiff_ge ha
      rw [add_zero, HahnSeries.coeff_sub, ih, ha0, mul_one] at hmul
      rw [hmul]; ring
    rw [hterm1, hterm2]
    push_cast; ring

/-- Structurally recursive Hensel prefix for `α^d = w` (`w ∈ 1 + 𝔪`, `p ∤ d`). -/
private def henselPrefix (p d : ℕ) (w : K p) : ℕ → K p
  | 0 => 1
  | n + 1 =>
    let prev := henselPrefix p d w n
    prev + HahnSeries.single ((n + 1 : ℕ) : ℤ)
      ((d : ZMod p)⁻¹ * (w.coeff ((n + 1 : ℕ) : ℤ) - (prev ^ d).coeff ((n + 1 : ℕ) : ℤ)))

private theorem henselPrefix_hasOrdGe (p d : ℕ) (w : K p) (N : ℕ) :
    HasOrdGe (henselPrefix p d w N) 0 := by
  induction N with
  | zero => exact hasOrdGe_one
  | succ n ih =>
    dsimp only [henselPrefix]
    exact hasOrdGe_add ih (hasOrdGe_mono (by omega) (hasOrdGe_single _ _))

private theorem henselPrefix_coeff_eq_of_le (p d : ℕ) (w : K p) {n N : ℕ} (h : n ≤ N) :
    (henselPrefix p d w N).coeff (n : ℤ) = (henselPrefix p d w n).coeff (n : ℤ) := by
  induction h with
  | refl => rfl
  | @step m hnm ih =>
    dsimp only [henselPrefix]
    rw [HahnSeries.coeff_add, HahnSeries.coeff_single]
    have hnm' : n ≤ m := hnm
    have hne : (n : ℤ) ≠ ((m + 1 : ℕ) : ℤ) := by omega
    rw [ite_eq_right hne, ih, add_zero]

private theorem henselPrefix_coeff_zero (p d : ℕ) (w : K p) (N : ℕ) :
    (henselPrefix p d w N).coeff 0 = 1 := by
  have h := henselPrefix_coeff_eq_of_le p d w (Nat.zero_le N)
  rw [Nat.cast_zero] at h
  rw [h]
  change (HahnSeries.single (0 : ℤ) (1 : ZMod p)).coeff 0 = 1
  simp

private theorem henselPrefix_coeff_gt (p d : ℕ) (w : K p) {N : ℕ} {i : ℤ} (hi : (N : ℤ) < i) :
    (henselPrefix p d w N).coeff i = 0 := by
  induction N with
  | zero =>
    change (HahnSeries.single (0 : ℤ) (1 : ZMod p)).coeff i = 0
    rw [HahnSeries.coeff_single]; simp [show i ≠ 0 by omega]
  | succ n ih =>
    dsimp only [henselPrefix]
    rw [HahnSeries.coeff_add, ih (by omega), HahnSeries.coeff_single, ite_eq_right (by omega), add_zero]

/-- **Constructive Hensel $d$-th Root in $\mathbb{F}_p((t))$:**
For every prime $p$, $d \ge 1$ with $p \nmid d$, $D \ge 1$, and $w \in 1 + t^D \mathcal{O}$,
there exists $\alpha \in 1 + t^D \mathcal{O}$ with $\alpha^d = w$. -/
theorem exists_principalUnit_root (p d : ℕ) [Fact p.Prime] (hnd : ¬ p ∣ d)
    {w : K p} {D : ℕ} (hD : 1 ≤ D) (hw : IsPrincipalUnit w D) :
    ∃ α : K p, IsPrincipalUnit α D ∧ α ^ d = w := by
  have hd_ne : (d : ZMod p) ≠ 0 := by
    intro h; exact hnd ((ZMod.natCast_eq_zero_iff d p).mp h)
  let b : ℤ → ZMod p := fun i => if i < 0 then 0 else (henselPrefix p d w i.toNat).coeff i
  have hb_lo : ∀ i : ℤ, i < 0 → b i = 0 := fun i hi => by
    dsimp only [b]; exact ite_eq_left_iff.mpr fun h => absurd hi h
  let α : K p := HahnSeries.ofSuppBddBelow b (supp_bddBelow_of_forall_lt b 0 hb_lo)
  have hα_ge : HasOrdGe α 0 := fun i hi => hb_lo i hi
  have hα_coeff (n : ℕ) : α.coeff (n : ℤ) = (henselPrefix p d w n).coeff (n : ℤ) := by
    change b (n : ℤ) = _
    dsimp only [b]
    rw [ite_eq_right_iff.mpr (fun h => by omega)]
    simp
  have hα0 : α.coeff 0 = 1 := by
    have := hα_coeff 0
    rw [Nat.cast_zero, henselPrefix_coeff_zero] at this
    exact this
  have hα_sub_pref (N : ℕ) : HasOrdGe (α - henselPrefix p d w N) ((N + 1 : ℕ) : ℤ) := by
    intro i hi
    rw [HahnSeries.coeff_sub]
    by_cases hi0 : i < 0
    · rw [hα_ge i hi0, henselPrefix_hasOrdGe p d w N i hi0, sub_zero]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = (k : ℤ) := ⟨i.toNat, by omega⟩
      rw [hα_coeff k, henselPrefix_coeff_eq_of_le p d w (by omega : k ≤ N), sub_self]
  have hpow_eq : α ^ d = w := by
    ext i
    have hw_ord : HasOrdEq w 0 := isPrincipalUnit_hasOrdEq_zero hD hw
    by_cases hi0 : i < 0
    · rw [hasOrdGe_pow hα_ge d i (by simpa using hi0), hw_ord.1 i hi0]
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = (n : ℤ) := ⟨i.toNat, by omega⟩
      cases n with
      | zero =>
        have h1 := hasOrdGe_pow_coeff hα_ge d
        simp only [mul_zero] at h1
        have hw0 : w.coeff 0 = 1 := by
          have h := hw 0 (by omega)
          rw [HahnSeries.coeff_sub] at h
          have h10 : (1 : K p).coeff 0 = 1 := by
            change (HahnSeries.single (0 : ℤ) (1 : ZMod p)).coeff 0 = 1; simp
          rw [h10] at h
          exact sub_eq_zero.mp h
        rw [Nat.cast_zero, h1, hα0, one_pow, hw0]
      | succ n =>
        have hdiff := coeff_pow_prefix_eq hα_ge (henselPrefix_hasOrdGe p d w (n + 1))
          (hα_sub_pref (n + 1)) d
        have hmatch : (α ^ d).coeff ((n + 1 : ℕ) : ℤ) =
            ((henselPrefix p d w (n + 1)) ^ d).coeff ((n + 1 : ℕ) : ℤ) := by
          have h0 := hdiff ((n + 1 : ℕ) : ℤ) (by omega)
          rw [HahnSeries.coeff_sub] at h0
          exact sub_eq_zero.mp h0
        rw [hmatch]
        dsimp only [henselPrefix]
        rw [coeff_pow_add_single (henselPrefix_hasOrdGe p d w n) (henselPrefix_coeff_zero p d w n)
          (by omega : 1 ≤ n + 1)]
        rw [← mul_assoc, mul_inv_cancel₀ hd_ne, one_mul]
        ring
  have hpref_one : ∀ N : ℕ, N < D → henselPrefix p d w N = 1 := by
    intro N
    induction N with
    | zero => intro _; rfl
    | succ k ih =>
      intro hkD
      dsimp only [henselPrefix]
      rw [ih (by omega)]
      have hw_c : w.coeff ((k + 1 : ℕ) : ℤ) = 0 := by
        have h := hw ((k + 1 : ℕ) : ℤ) (by omega)
        rw [HahnSeries.coeff_sub] at h
        have h1c : (1 : K p).coeff ((k + 1 : ℕ) : ℤ) = 0 := by
          change (HahnSeries.single (0 : ℤ) (1 : ZMod p)).coeff ((k + 1 : ℕ) : ℤ) = 0
          rw [HahnSeries.coeff_single, ite_eq_right (by omega)]
        rw [h1c, sub_zero] at h
        exact h
      have h1pow : ((1 : K p) ^ d).coeff ((k + 1 : ℕ) : ℤ) = 0 := by
        rw [one_pow]
        change (HahnSeries.single (0 : ℤ) (1 : ZMod p)).coeff ((k + 1 : ℕ) : ℤ) = 0
        rw [HahnSeries.coeff_single, ite_eq_right (by omega)]
      rw [hw_c, h1pow, sub_self, mul_zero, map_zero, add_zero]
  have hα_unit : IsPrincipalUnit α D := by
    intro i hi
    rw [HahnSeries.coeff_sub]
    by_cases hi0 : i < 0
    · rw [hα_ge i hi0, hasOrdGe_one i hi0, sub_zero]
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = (n : ℤ) := ⟨i.toNat, by omega⟩
      rw [hα_coeff n, hpref_one n (by omega), sub_self]
  exact ⟨α, hα_unit, hpow_eq⟩

theorem algebraMap_zmod_eq_single {p : ℕ} [Fact p.Prime] (c : ZMod p) :
    algebraMap (ZMod p) (K p) c = HahnSeries.single (0 : ℤ) c := by
  rw [← ZMod.natCast_zmod_val c, map_natCast, ← HahnSeries.C_apply, map_natCast]

end LaurentCore

/-! ### Section 2: Theorem 1 — Exact Reparametrization Collapse on Pinned Ideals, Shells & Balls -/

section ReparamCollapse

/-- A bivariate polynomial `∑ (c, d, e), c * u^d * y^e` over `ZMod p`. -/
def evalBiv {p : ℕ} (terms : List (ZMod p × ℕ × ℕ)) (u y : K p) : K p :=
  (terms.map fun t => (HahnSeries.single 0 t.1 : K p) * u ^ t.2.1 * y ^ t.2.2).sum

theorem hasOrdGe_zmod_single {p : ℕ} (c : ZMod p) : HasOrdGe (HahnSeries.single 0 c : K p) 0 :=
  hasOrdGe_single 0 c

/-- **Theorem 1A (Exact Valuation-Reparametrization Collapse on Pinned Ideals & Shells):**
Suppose `y₁, y₂ : K p` both have pole depth `M` (`HasOrdEq y₁ (-M)`) and agree up to relative
jet depth `D ≥ 1` (`IsPrincipalUnit (y₂ * y₁⁻¹) D`). Let `U ⊆ K p` be ANY valuation-invariant
domain (such as an ideal `{u | HasOrdGe u k}`, an exact shell `{u | HasOrdEq u k}`, or any
union of shells) contained in `𝔪^k`. Then for EVERY finite tuple of bivariate polynomial rows
`F : Fin r → List (ZMod p × ℕ × ℕ)` whose unbalanced terms (`d ≠ e`) satisfy `d * k + D > e * M`,
the exact joint Artin–Schreier image of `F(·, y₁)` and `F(·, y₂)` on `U` are **LITERALLY IDENTICAL**
as subsets of `(K / wp(K))^r`! (Balanced terms `(u * y)^e` need NO bound on `D` at all!) -/
theorem pinned_ideal_reparam_collapse (p : ℕ) [Fact p.Prime]
    {M D : ℕ} {k : ℤ} {y₁ y₂ : K p} (hD : 1 ≤ D)
    (hy₁ : HasOrdEq y₁ (-(M : ℤ))) (hw : IsPrincipalUnit (y₂ * y₁⁻¹) D)
    (U : Set (K p))
    (hU_ord : ∀ u ∈ U, HasOrdGe u k)
    (hU_inv : ∀ (w : K p), IsPrincipalUnit w D → ∀ u ∈ U, w * u ∈ U)
    {r : ℕ} (F : Fin r → List (ZMod p × ℕ × ℕ))
    (hbound : ∀ i : Fin r, ∀ term ∈ F i, term.2.1 ≠ term.2.2 →
      (term.2.2 : ℤ) * (M : ℤ) < (term.2.1 : ℤ) * k + (D : ℤ))
    (α : Fin r → K p) :
    (∃ u ∈ U, ∀ i : Fin r, ASEq p (evalBiv (F i) u y₁) (α i)) ↔
    (∃ u ∈ U, ∀ i : Fin r, ASEq p (evalBiv (F i) u y₂) (α i)) := by
  have _ : CharP (K p) p :=
    charP_of_injective_ringHom (algebraMap (ZMod p) (K p)).injective p
  let w : K p := y₂ * y₁⁻¹
  have hy₁_ne : y₁ ≠ 0 := hasOrdEq_ne_zero hy₁
  have hy₂_eq : y₂ = w * y₁ := by dsimp only [w]; rw [mul_assoc, inv_mul_cancel₀ hy₁_ne, mul_one]
  have hwinv : IsPrincipalUnit w⁻¹ D := isPrincipalUnit_inv hD hw
  have hw_ord : HasOrdEq w 0 := isPrincipalUnit_hasOrdEq_zero hD hw
  have hw_ne : w ≠ 0 := hasOrdEq_ne_zero hw_ord
  have hterm_asEq : ∀ (i : Fin r) (u : K p), u ∈ U →
      ASEq p (evalBiv (F i) (w⁻¹ * u) y₂) (evalBiv (F i) u y₁) := by
    intro i u hu
    apply asEq_of_hasOrdGe_one p
    have hsub_list : ∀ (L : List (ZMod p × ℕ × ℕ)),
        (∀ term ∈ L, term.2.1 ≠ term.2.2 → (term.2.2 : ℤ) * (M : ℤ) < (term.2.1 : ℤ) * k + (D : ℤ)) →
        HasOrdGe (evalBiv L (w⁻¹ * u) y₂ - evalBiv L u y₁) 1 := by
      intro L hL
      induction L with
      | nil => simp [evalBiv, hasOrdGe_zero]
      | cons term rest ih =>
        have hhd := hL term (List.mem_cons_self ..)
        have htl := ih fun t ht => hL t (List.mem_cons_of_mem _ ht)
        unfold evalBiv at htl ⊢
        simp only [List.map_cons, List.sum_cons]
        have hsplit : ((HahnSeries.single 0 term.1 : K p) * (w⁻¹ * u) ^ term.2.1 * y₂ ^ term.2.2 +
            (rest.map fun t => (HahnSeries.single 0 t.1 : K p) * (w⁻¹ * u) ^ t.2.1 * y₂ ^ t.2.2).sum) -
            ((HahnSeries.single 0 term.1 : K p) * u ^ term.2.1 * y₁ ^ term.2.2 +
            (rest.map fun t => (HahnSeries.single 0 t.1 : K p) * u ^ t.2.1 * y₁ ^ t.2.2).sum) =
            ((HahnSeries.single 0 term.1 : K p) * ((w⁻¹ * u) ^ term.2.1 * y₂ ^ term.2.2 -
              u ^ term.2.1 * y₁ ^ term.2.2)) +
            ((rest.map fun t => (HahnSeries.single 0 t.1 : K p) * (w⁻¹ * u) ^ t.2.1 * y₂ ^ t.2.2).sum -
             (rest.map fun t => (HahnSeries.single 0 t.1 : K p) * u ^ t.2.1 * y₁ ^ t.2.2).sum) := by ring
        rw [hsplit]
        apply hasOrdGe_add _ htl
        have hfactor : (w⁻¹ * u) ^ term.2.1 * y₂ ^ term.2.2 - u ^ term.2.1 * y₁ ^ term.2.2 =
            (w ^ ((term.2.2 : ℤ) - (term.2.1 : ℤ)) - 1) * (u ^ term.2.1 * y₁ ^ term.2.2) := by
          rw [hy₂_eq, mul_pow, mul_pow, inv_pow, zpow_sub₀ hw_ne, zpow_natCast, zpow_natCast]
          field_simp [pow_ne_zero _ hw_ne]
        rw [hfactor]
        by_cases hde : term.2.1 = term.2.2
        · simp [hde, hasOrdGe_zero]
        · have hwp : IsPrincipalUnit (w ^ ((term.2.2 : ℤ) - (term.2.1 : ℤ))) D :=
            isPrincipalUnit_zpow hD hw _
          have hu_pow : HasOrdGe (u ^ term.2.1) ((term.2.1 : ℤ) * k) :=
            hasOrdGe_pow (hU_ord u hu) term.2.1
          have hy_pow : HasOrdGe (y₁ ^ term.2.2) ((term.2.2 : ℤ) * (-(M : ℤ))) :=
            hasOrdGe_pow hy₁.1 term.2.2
          have hprod := hasOrdGe_mul (hasOrdGe_zmod_single term.1)
            (hasOrdGe_mul hwp (hasOrdGe_mul hu_pow hy_pow))
          apply hasOrdGe_mono _ hprod
          have hlt := hhd hde
          linarith
    exact hsub_list (F i) (hbound i)
  constructor
  · rintro ⟨u, hu, hsol⟩
    refine ⟨w⁻¹ * u, hU_inv w⁻¹ hwinv u hu, fun i => ?_⟩
    exact asEq_trans p (hterm_asEq i u hu) (hsol i)
  · rintro ⟨u, hu, hsol⟩
    refine ⟨w * u, hU_inv w hw u hu, fun i => ?_⟩
    have hback : w⁻¹ * (w * u) = u := by rw [← mul_assoc, inv_mul_cancel₀ hw_ne, one_mul]
    have h := hterm_asEq i (w * u) (hU_inv w hw u hu)
    rw [hback] at h
    exact asEq_trans p (asEq_symm p h) (hsol i)

/-- Standard ideal domain `{u | HasOrdGe u k}` is invariant under principal units `1 + t^D 𝒪`. -/
theorem ideal_domain_unit_invariant (p : ℕ) [Fact p.Prime] {D : ℕ} (hD : 1 ≤ D) (k : ℤ) :
    ∀ (w : K p), IsPrincipalUnit w D → ∀ u : K p, HasOrdGe u k → HasOrdGe (w * u) k := by
  intro w hw u hu
  have h := hasOrdGe_mul (isPrincipalUnit_hasOrdEq_zero hD hw).1 hu
  simpa using h

/-- Exact shell domain `{u | HasOrdEq u k}` is invariant under principal units `1 + t^D 𝒪`. -/
theorem shell_domain_unit_invariant (p : ℕ) [Fact p.Prime] {D : ℕ} (hD : 1 ≤ D) (k : ℤ) :
    ∀ (w : K p), IsPrincipalUnit w D → ∀ u : K p, HasOrdEq u k → HasOrdEq (w * u) k := by
  intro w hw u hu
  have h := hasOrdEq_mul (isPrincipalUnit_hasOrdEq_zero hD hw) hu
  simpa using h

/-- **Explicit Spoof 4 Pinned-Scale Collapse:**
For $y_1 = t^{-p^{n+1}}$ and Spoof 4 $y_2 = (t^{-p} + t^{-1})^{p^n}$, their ratio is
$1 + t^{(p-1)p^n} \in 1 + t^{(p-1)p^n} \mathcal{O}$. Thus on any ideal $\mathfrak{m}^k$ (or shell
$v(u) = k$) with $d k > p^n$ (in particular ALL windows $k \ge \lfloor M/2 \rfloor$ for $d \ge 2$),
the exact joint non-affine AS image of `([u y], [u^d y], [u^2 y^2])` for Spoof 4 is **LITERALLY
IDENTICAL** to that of $t^{-p^{n+1}}$! -/
theorem spoof4_pinned_collapse (p : ℕ) [Fact p.Prime] (n d : ℕ) {k : ℤ}
    (hk : (p ^ n : ℤ) < (d : ℤ) * k) (α₁ α₂ α₃ : K p) :
    let y₁ : K p := tPow p (-(p ^ (n + 1) : ℤ))
    let y₂ : K p := (tPow p (-(p : ℤ)) + tPow p (-1)) ^ (p ^ n)
    (∃ u : K p, HasOrdGe u k ∧ ASEq p (u * y₁) α₁ ∧ ASEq p (u ^ d * y₁) α₂ ∧
      ASEq p (u ^ 2 * y₁ ^ 2) α₃) ↔
    (∃ u : K p, HasOrdGe u k ∧ ASEq p (u * y₂) α₁ ∧ ASEq p (u ^ d * y₂) α₂ ∧
      ASEq p (u ^ 2 * y₂ ^ 2) α₃) := by
  have _ : CharP (K p) p :=
    charP_of_injective_ringHom (algebraMap (ZMod p) (K p)).injective p
  intro y₁ y₂
  have hy₁_ord : HasOrdEq y₁ (-(p ^ (n + 1) : ℕ)) := by
    simpa [y₁] using hasOrdEq_single (p := p) (-(p ^ (n + 1) : ℤ)) (one_ne_zero : (1 : ZMod p) ≠ 0)
  have hy₂_exp : y₂ = tPow p (-(p ^ (n + 1) : ℤ)) + tPow p (-(p ^ n : ℤ)) := by
    dsimp only [y₂]
    have hiter : ∀ (a b : K p) (e : ℕ), (a + b) ^ (p ^ e) = a ^ (p ^ e) + b ^ (p ^ e) := by
      intro a b e
      induction e with
      | zero => simp
      | succ e ih => rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_mul, ← pow_succ]
    rw [hiter, HahnSeries.single_pow, HahnSeries.single_pow, one_pow, nsmul_eq_mul, nsmul_eq_mul]
    congr 1
    · congr 1; rw [pow_succ]; push_cast; ring
    · congr 1; push_cast; ring
  have hratio : y₂ * y₁⁻¹ = 1 + tPow p (((p - 1) * p ^ n : ℕ) : ℤ) := by
    have hy₁_inv : y₁⁻¹ = tPow p (p ^ (n + 1) : ℤ) := by
      apply inv_eq_of_mul_eq_one_right
      dsimp only [y₁]
      rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]; rfl
    rw [hy₂_exp, hy₁_inv, add_mul, HahnSeries.single_mul_single, HahnSeries.single_mul_single,
      neg_add_cancel, mul_one]
    have hexp : -(p ^ n : ℤ) + (p ^ (n + 1) : ℤ) = (((p - 1) * p ^ n : ℕ) : ℤ) := by
      have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
      rw [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_pow, Nat.cast_one, pow_succ]
      ring
    rw [hexp]; rfl
  have hD : 1 ≤ (p - 1) * p ^ n := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hpn : 1 ≤ p ^ n := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    exact Nat.mul_pos (by omega) hpn
  have hw : IsPrincipalUnit (y₂ * y₁⁻¹) ((p - 1) * p ^ n) := by
    unfold IsPrincipalUnit
    rw [hratio, add_sub_cancel_left]
    exact hasOrdGe_single _ _
  let F : Fin 3 → List (ZMod p × ℕ × ℕ) := fun i =>
    match i with
    | ⟨0, _⟩ => [(1, 1, 1)]
    | ⟨1, _⟩ => [(1, d, 1)]
    | ⟨2, _⟩ => [(1, 2, 2)]
  let targ : Fin 3 → K p := fun i =>
    match i with
    | ⟨0, _⟩ => α₁
    | ⟨1, _⟩ => α₂
    | ⟨2, _⟩ => α₃
  have hbound : ∀ i : Fin 3, ∀ term ∈ F i, term.2.1 ≠ term.2.2 →
      (term.2.2 : ℤ) * ((p ^ (n + 1) : ℕ) : ℤ) < (term.2.1 : ℤ) * k + (((p - 1) * p ^ n : ℕ) : ℤ) := by
    intro i term hmem hne
    fin_cases i
    · simp only [F, List.mem_singleton] at hmem; subst hmem; exact absurd rfl hne
    · simp only [F, List.mem_singleton] at hmem; subst hmem
      have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
      simp only [Nat.cast_one, one_mul]
      rw [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_pow, Nat.cast_pow, Nat.cast_one, pow_succ]
      linarith
    · simp only [F, List.mem_singleton] at hmem; subst hmem; exact absurd rfl hne
  have hcol := pinned_ideal_reparam_collapse p (M := p ^ (n + 1)) (D := (p - 1) * p ^ n) (k := k)
    hD hy₁_ord hw {u | HasOrdGe u k} (fun _ hu => hu) (ideal_domain_unit_invariant p hD k)
    F hbound targ
  have heval (u y : K p) :
      (∀ i : Fin 3, ASEq p (evalBiv (F i) u y) (targ i)) ↔
      (ASEq p (u * y) α₁ ∧ ASEq p (u ^ d * y) α₂ ∧ ASEq p (u ^ 2 * y ^ 2) α₃) := by
    have h1s : (HahnSeries.single (0 : ℤ) (1 : ZMod p) : K p) = 1 := rfl
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · simpa [F, targ, evalBiv, h1s] using h ⟨0, by omega⟩
      · simpa [F, targ, evalBiv, h1s] using h ⟨1, by omega⟩
      · simpa [F, targ, evalBiv, h1s] using h ⟨2, by omega⟩
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i
      · simpa [F, targ, evalBiv, h1s] using h0
      · simpa [F, targ, evalBiv, h1s] using h1
      · simpa [F, targ, evalBiv, h1s] using h2
  simpa only [Set.mem_ofPred_eq, heval] using hcol

/-- **Theorem 1B (Pure Nonlinear Degree Hensel $d$-th Root Collapse — ALL Principal Units $D = 1$):**
For ANY prime $p$, ANY $d \ge 1$ with $p \nmid d$, ANY $y_1, y_2$ with `HasOrdEq y₁ (-M)` and
`IsPrincipalUnit (y₂ * y₁⁻¹) 1` (ANY $w \in 1 + \mathfrak{m}$, even $D = 1$!), and ANY
valuation-invariant domain $U$, `u ↦ u^d * y₁` and `u ↦ u^d * y₂` have the **EXACT SAME IMAGE**
even in $K p$ itself (and hence modulo $\wp(K)$)! -/
theorem pure_degree_hensel_collapse (p d : ℕ) [Fact p.Prime] (hnd : ¬ p ∣ d)
    {M : ℤ} {y₁ y₂ : K p} (hy₁ : HasOrdEq y₁ (-M)) (hw : IsPrincipalUnit (y₂ * y₁⁻¹) 1)
    (U : Set (K p)) (hU_inv : ∀ (w : K p), IsPrincipalUnit w 1 → ∀ u ∈ U, w * u ∈ U)
    (α : K p) :
    (∃ u ∈ U, ASEq p (u ^ d * y₁) α) ↔ (∃ u ∈ U, ASEq p (u ^ d * y₂) α) := by
  let w : K p := y₂ * y₁⁻¹
  have hy₁_ne : y₁ ≠ 0 := hasOrdEq_ne_zero hy₁
  have hy₂_eq : y₂ = w * y₁ := by dsimp only [w]; rw [mul_assoc, inv_mul_cancel₀ hy₁_ne, mul_one]
  obtain ⟨β, hβ_unit, hβ_pow⟩ := exists_principalUnit_root p d hnd le_rfl hw
  have hβinv := isPrincipalUnit_inv le_rfl hβ_unit
  have hβ_ne : β ≠ 0 := hasOrdEq_ne_zero (isPrincipalUnit_hasOrdEq_zero le_rfl hβ_unit)
  constructor
  · rintro ⟨u, hu, hsol⟩
    refine ⟨β⁻¹ * u, hU_inv β⁻¹ hβinv u hu, ?_⟩
    have heq : (β⁻¹ * u) ^ d * y₂ = u ^ d * y₁ := by
      rw [mul_pow, inv_pow, hy₂_eq]; dsimp only [w]; rw [← hβ_pow]
      field_simp [pow_ne_zero d hβ_ne]
    rwa [heq]
  · rintro ⟨u, hu, hsol⟩
    refine ⟨β * u, hU_inv β hβ_unit u hu, ?_⟩
    have heq : (β * u) ^ d * y₁ = u ^ d * y₂ := by
      rw [mul_pow, hβ_pow]
      field_simp [hy₁_ne]
    rwa [heq]

/-- **Theorem 1C (Ball-Centered & Fixed-Window Collapse):**
(i) On $B^\circ(y, -M + \delta)$, whenever $y_2 - y_1$ has order $\ge D - M > -M + \delta$,
the balls $B^\circ(y_1, -M + \delta)$ and $B^\circ(y_2, -M + \delta)$ are **literally identical**. -/
theorem ball_centered_eq_of_jet_match {p : ℕ} {M D : ℕ} {δ : ℤ} {y₁ y₂ : K p}
    (hD : δ < (D : ℤ)) (hdiff : HasOrdGe (y₂ - y₁) ((D : ℤ) - (M : ℤ))) :
    {x : K p | HasOrdGe (x - y₁) (-(M : ℤ) + δ + 1)} =
    {x : K p | HasOrdGe (x - y₂) (-(M : ℤ) + δ + 1)} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  have hge : HasOrdGe (y₂ - y₁) (-(M : ℤ) + δ + 1) := hasOrdGe_mono (by omega) hdiff
  constructor
  · intro hx
    have heq : x - y₂ = (x - y₁) - (y₂ - y₁) := by ring
    rw [heq]; exact hasOrdGe_sub hx hge
  · intro hx
    have heq : x - y₁ = (x - y₂) + (y₂ - y₁) := by ring
    rw [heq]; exact hasOrdGe_add hx hge

/-- (ii) For `([x], [x^d], [y * x])` on `v(x) ≥ -k`, whenever `D > d * k` (`d ≥ 1`, `k ≥ 0`),
`y₁` and `y₂` with `y₂ * y₁⁻¹ ∈ 1 + t^D 𝒪` have the **literal identical** joint AS image! -/
theorem pinned_three_row_collapse (p : ℕ) [Fact p.Prime]
    {M D k d : ℕ} {y₁ y₂ : K p} (hD : 1 ≤ D) (hd : 1 ≤ d)
    (hbound : d * k < D)
    (hy₁ : HasOrdEq y₁ (-(M : ℤ))) (hw : IsPrincipalUnit (y₂ * y₁⁻¹) D)
    (α₁ α₂ α₃ : K p) :
    (∃ x : K p, HasOrdGe x (-(k : ℤ)) ∧ ASEq p x α₁ ∧ ASEq p (x ^ d) α₂ ∧ ASEq p (y₁ * x) α₃) ↔
    (∃ x : K p, HasOrdGe x (-(k : ℤ)) ∧ ASEq p x α₁ ∧ ASEq p (x ^ d) α₂ ∧ ASEq p (y₂ * x) α₃) := by
  let F : Fin 3 → List (ZMod p × ℕ × ℕ) := fun i =>
    match i with
    | ⟨0, _⟩ => [(1, 1, 0)]
    | ⟨1, _⟩ => [(1, d, 0)]
    | ⟨2, _⟩ => [(1, 1, 1)]
  let targ : Fin 3 → K p := fun i =>
    match i with
    | ⟨0, _⟩ => α₁
    | ⟨1, _⟩ => α₂
    | ⟨2, _⟩ => α₃
  have hb : ∀ i : Fin 3, ∀ term ∈ F i, term.2.1 ≠ term.2.2 →
      (term.2.2 : ℤ) * (M : ℤ) < (term.2.1 : ℤ) * (-(k : ℤ)) + (D : ℤ) := by
    intro i term hmem hne
    fin_cases i
    · simp only [F, List.mem_singleton] at hmem; subst hmem
      have : k < D := lt_of_le_of_lt (Nat.le_mul_of_pos_left k hd) hbound
      simp; omega
    · simp only [F, List.mem_singleton] at hmem; subst hmem
      simp only [Nat.cast_zero, zero_mul]
      have : ((d * k : ℕ) : ℤ) < (D : ℤ) := by exact_mod_cast hbound
      push_cast at this; linarith
    · simp only [F, List.mem_singleton] at hmem; subst hmem; exact absurd rfl hne
  have hcol := pinned_ideal_reparam_collapse p (M := M) (D := D) (k := -(k : ℤ))
    hD hy₁ hw {x | HasOrdGe x (-(k : ℤ))} (fun _ hx => hx) (ideal_domain_unit_invariant p hD _)
    F hb targ
  have heval (x y : K p) :
      (∀ i : Fin 3, ASEq p (evalBiv (F i) x y) (targ i)) ↔
      (ASEq p x α₁ ∧ ASEq p (x ^ d) α₂ ∧ ASEq p (y * x) α₃) := by
    have h1s : (HahnSeries.single (0 : ℤ) (1 : ZMod p) : K p) = 1 := rfl
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · simpa [F, targ, evalBiv, h1s] using h ⟨0, by omega⟩
      · simpa [F, targ, evalBiv, h1s] using h ⟨1, by omega⟩
      · simpa [F, targ, evalBiv, h1s, mul_comm] using h ⟨2, by omega⟩
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i
      · simpa [F, targ, evalBiv, h1s] using h0
      · simpa [F, targ, evalBiv, h1s] using h1
      · simpa [F, targ, evalBiv, h1s, mul_comm] using h2
  simpa only [Set.mem_ofPred_eq, heval] using hcol

/-- **Theorem 1D (Rigid-Step Shell Collapse — $v(\delta) = v(y) + 1$):**
On the exact rigid-step shell `S(y, 1 - M) = { x | HasOrdEq (x - y) (1 - M) }` (which forces
`δ = x - y ∉ K^{p^N}` whenever `p ∣ M`, directly generalizing Counterexample 2.3's `B°(t^{-2}, -2)`
to a moving pole `y`), whenever `y₂ - y₁` has order `≥ D - M` with `D ≥ 2` (covering **ALL**
Spoof 2 with `D ≥ 2`, **ALL** Spoof 3 with `r ≥ 1` (`D = p^r ≥ 2`), and **ALL** Spoof 4 with
`n ≥ 1` (`D = (p-1)p^n ≥ 2`)), the shells `S(y₁, 1 - M)` and `S(y₂, 1 - M)` are **LITERALLY
IDENTICAL** subsets of `K p`! Hence EVERY pure `x`-polynomial AS map `([P₁(x)], ..., [P_s(x)])`
has the 100% literal identical joint image on `y₁` and `y₂`! -/
theorem rigid_step_shell_eq_of_jet_match {p : ℕ} {M D : ℕ} {y₁ y₂ : K p}
    (hD : 2 ≤ D) (hdiff : HasOrdGe (y₂ - y₁) ((D : ℤ) - (M : ℤ))) :
    {x : K p | HasOrdEq (x - y₁) (1 - (M : ℤ))} =
    {x : K p | HasOrdEq (x - y₂) (1 - (M : ℤ))} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  have hge2 : HasOrdGe (y₂ - y₁) (2 - (M : ℤ)) := hasOrdGe_mono (by omega) hdiff
  have hge1 : HasOrdGe (y₂ - y₁) (1 - (M : ℤ)) := hasOrdGe_mono (by omega) hge2
  have hc0 : (y₂ - y₁).coeff (1 - (M : ℤ)) = 0 := hge2 (1 - (M : ℤ)) (by omega)
  constructor
  · rintro ⟨hord, hne⟩
    have heq : x - y₂ = (x - y₁) - (y₂ - y₁) := by ring
    rw [heq]
    refine ⟨hasOrdGe_sub hord hge1, ?_⟩
    rw [HahnSeries.coeff_sub, hc0, sub_zero]
    exact hne
  · rintro ⟨hord, hne⟩
    have heq : x - y₁ = (x - y₂) + (y₂ - y₁) := by ring
    rw [heq]
    refine ⟨hasOrdGe_add hord hge1, ?_⟩
    rw [HahnSeries.coeff_add, hc0, add_zero]
    exact hne

/-- **Theorem 1E (Exact Translation Collapse for Explicit Rigid-Step Cross-Terms):**
On the rigid-step shell `HasOrdEq δ (1 - M)`, for EVERY `d ≥ 1`, ANY `D ≥ 2` with
`HasOrdGe (y₂ - y₁) (D - M)`, and ANY targets `α, β : K p`, the joint AS image of
`([δ], [(y + δ)^d - y^d])` (quadratic `2 y δ + δ^2` for `p ≥ 3`, cubic `y^2 δ + y δ^2 + δ^3`
for `p = 2`) at `y₂` is **LITERALLY** the image at `y₁` translated by the constant vector
`([y₁ - y₂], [y₁^d - y₂^d])` — zero cross-term sensitivity to `y₂ - y₁`! -/
theorem rigid_step_cross_term_translation (p d : ℕ) [Fact p.Prime] {M D : ℕ} {y₁ y₂ : K p}
    (hD : 2 ≤ D) (hdiff : HasOrdGe (y₂ - y₁) ((D : ℤ) - (M : ℤ))) (α β : K p) :
    (∃ δ : K p, HasOrdEq δ (1 - (M : ℤ)) ∧ ASEq p δ α ∧ ASEq p ((y₂ + δ) ^ d - y₂ ^ d) β) ↔
    (∃ δ : K p, HasOrdEq δ (1 - (M : ℤ)) ∧ ASEq p δ (α + (y₂ - y₁)) ∧
      ASEq p ((y₁ + δ) ^ d - y₁ ^ d) (β + (y₂ ^ d - y₁ ^ d))) := by
  have _ : CharP (K p) p :=
    charP_of_injective_ringHom (algebraMap (ZMod p) (K p)).injective p
  have hge2 : HasOrdGe (y₂ - y₁) (2 - (M : ℤ)) := hasOrdGe_mono (by omega) hdiff
  have hge1 : HasOrdGe (y₂ - y₁) (1 - (M : ℤ)) := hasOrdGe_mono (by omega) hge2
  have hc0 : (y₂ - y₁).coeff (1 - (M : ℤ)) = 0 := hge2 (1 - (M : ℤ)) (by omega)
  constructor
  · rintro ⟨δ, ⟨hord, hne⟩, h1, h2⟩
    refine ⟨δ + (y₂ - y₁), ⟨hasOrdGe_add hord hge1, by rw [HahnSeries.coeff_add, hc0, add_zero]; exact hne⟩, ?_, ?_⟩
    · exact asEq_add p h1 (asEq_refl p _)
    · have hrew : (y₁ + (δ + (y₂ - y₁))) ^ d - y₁ ^ d = ((y₂ + δ) ^ d - y₂ ^ d) + (y₂ ^ d - y₁ ^ d) := by
        have : y₁ + (δ + (y₂ - y₁)) = y₂ + δ := by ring
        rw [this]; ring
      rw [hrew]
      exact asEq_add p h2 (asEq_refl p _)
  · rintro ⟨δ', ⟨hord, hne⟩, h1, h2⟩
    refine ⟨δ' - (y₂ - y₁), ⟨hasOrdGe_sub hord hge1, by rw [HahnSeries.coeff_sub, hc0, sub_zero]; exact hne⟩, ?_, ?_⟩
    · have hsub := asEq_sub p h1 (asEq_refl p (y₂ - y₁))
      simpa [add_sub_cancel_right] using hsub
    · have hrew : (y₂ + (δ' - (y₂ - y₁))) ^ d - y₂ ^ d = ((y₁ + δ') ^ d - y₁ ^ d) - (y₂ ^ d - y₁ ^ d) := by
        have : y₂ + (δ' - (y₂ - y₁)) = y₁ + δ' := by ring
        rw [this]; ring
      rw [hrew]
      have hsub := asEq_sub p h2 (asEq_refl p (y₂ ^ d - y₁ ^ d))
      simpa [add_sub_cancel_right] using hsub

private lemma zmod2_three_eq_one : (3 : ZMod 2) = 1 := by decide

/-- **Theorem 1F (Empty Rigid-Step Zero-Fibers Whenever $p \mid M$):**
For ANY pole `y` of depth `M ≥ 1` with `p ∣ M` (`HasOrdEq y (-M)`) and ANY rigid-step
perturbation `δ` (`HasOrdEq δ (1 - M)`): `δ ∉ wp(K p)`, `y * δ ∉ wp(K p)`,
`(y + δ)^2 - y^2 ∉ wp(K p)` (for `p ≥ 3`), and `(y + δ)^3 - y^3 ∉ wp(K p)` (for `p = 2`)!
Every rigid-step zero-fiber is identically empty across `H`, `Spoof 1` (`p ∣ M`), `Spoof 2`, `Spoof 3`, and `Spoof 4`. -/
theorem rigid_step_cross_term_not_inWP (p M : ℕ) [Fact p.Prime] (hM : 1 ≤ M) (hdvd : p ∣ M)
    {y δ : K p} (hy : HasOrdEq y (-(M : ℤ))) (hδ : HasOrdEq δ (1 - (M : ℤ))) :
    ¬ InWP p δ ∧ ¬ InWP p (y * δ) ∧
    (3 ≤ p → ¬ InWP p ((y + δ) ^ 2 - y ^ 2)) ∧
    (p = 2 → ¬ InWP p ((y + δ) ^ 3 - y ^ 3)) := by
  have not_wp_of_coprime_lead : ∀ (f : K p) (k : ℤ), k < 0 → ¬ (p : ℤ) ∣ k → HasOrdEq f k → ¬ InWP p f := by
    intro f k hk_neg hk_nd hf hwp
    have h0 := ((inWP_iff_invariants_zero p f).mp hwp).2 k hk_neg hk_nd
    have hray : asRayInv p k f = f.coeff k := by
      unfold asRayInv
      rw [Finset.sum_eq_single 0]
      · simp
      · intro e _ he0
        have hpe : (2 : ℤ) ≤ (p : ℤ) ^ e := by
          have h1 : p ^ 1 ≤ p ^ e := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
          have h2 : 2 ≤ p ^ e := le_trans (Fact.out : p.Prime).two_le (by simpa using h1)
          exact_mod_cast h2
        exact hf.1 _ (by nlinarith)
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [hray] at h0
    exact hf.2 h0
  have hdvd_z : (p : ℤ) ∣ (M : ℤ) := by exact_mod_cast hdvd
  have hp_not_dvd_one : ¬ (p : ℤ) ∣ (1 : ℤ) := by
    intro h
    have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).two_le
    have hle := Int.le_of_dvd (by omega) h
    omega
  have hnd1 : ¬ (p : ℤ) ∣ (1 - (M : ℤ)) := by
    intro h; exact hp_not_dvd_one (by simpa using dvd_add h hdvd_z)
  have hnd2 : ¬ (p : ℤ) ∣ (1 - 2 * (M : ℤ)) := by
    intro h; exact hp_not_dvd_one (by simpa using dvd_add h (dvd_mul_of_dvd_right hdvd_z 2))
  have hnd3 : ¬ (p : ℤ) ∣ (1 - 3 * (M : ℤ)) := by
    intro h; exact hp_not_dvd_one (by simpa using dvd_add h (dvd_mul_of_dvd_right hdvd_z 3))
  have hM2 : 2 ≤ M := by
    obtain ⟨q, hq⟩ := hdvd
    have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hq; omega)
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    nlinarith
  have hyd : HasOrdEq (y * δ) (1 - 2 * (M : ℤ)) := by
    have h := hasOrdEq_mul hy hδ
    rwa [show -(M : ℤ) + (1 - (M : ℤ)) = 1 - 2 * (M : ℤ) by ring] at h
  refine ⟨not_wp_of_coprime_lead δ (1 - (M : ℤ)) (by omega) hnd1 hδ,
    not_wp_of_coprime_lead (y * δ) (1 - 2 * (M : ℤ)) (by omega) hnd2 hyd, ?_, ?_⟩
  · intro hp3
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h
      have h2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
      have := Nat.le_of_dvd (by omega) h2
      omega
    have hord2 : HasOrdEq ((y + δ) ^ 2 - y ^ 2) (1 - 2 * (M : ℤ)) := by
      have hexp : (y + δ) ^ 2 - y ^ 2 = (HahnSeries.single (0 : ℤ) (2 : ZMod p) : K p) * (y * δ) + δ ^ 2 := by
        have h2c : (2 : K p) = HahnSeries.single (0 : ℤ) (2 : ZMod p) := by
          rw [← algebraMap_zmod_eq_single, map_ofNat]
        rw [← h2c]; ring
      rw [hexp]
      have hA : HasOrdEq ((HahnSeries.single (0 : ℤ) (2 : ZMod p) : K p) * (y * δ)) (1 - 2 * (M : ℤ)) := by
        simpa using hasOrdEq_mul (hasOrdEq_single (0 : ℤ) h2ne) hyd
      have hB : HasOrdGe (δ ^ 2) (2 - 2 * (M : ℤ)) := by
        have h := hasOrdGe_pow hδ.1 2
        apply hasOrdGe_mono _ h; push_cast; linarith
      refine ⟨hasOrdGe_add hA.1 (hasOrdGe_mono (by omega) hB), ?_⟩
      rw [HahnSeries.coeff_add, hB _ (by omega), add_zero]
      exact hA.2
    exact not_wp_of_coprime_lead _ _ (by omega) hnd2 hord2
  · intro hp2
    subst hp2
    have hord3 : HasOrdEq ((y + δ) ^ 3 - y ^ 3) (1 - 3 * (M : ℤ)) := by
      have hexp : (y + δ) ^ 3 - y ^ 3 = y ^ 2 * δ + (y * δ ^ 2 + δ ^ 3) := by
        have h3 : (3 : K 2) = 1 := by
          calc (3 : K 2) = algebraMap (ZMod 2) (K 2) 3 := (map_ofNat _ 3).symm
            _ = algebraMap (ZMod 2) (K 2) 1 := by rw [zmod2_three_eq_one]
            _ = 1 := map_one _
        calc (y + δ) ^ 3 - y ^ 3 = (3 : K 2) * y ^ 2 * δ + (3 : K 2) * y * δ ^ 2 + δ ^ 3 := by ring
          _ = y ^ 2 * δ + (y * δ ^ 2 + δ ^ 3) := by rw [h3]; ring
      rw [hexp]
      have hA : HasOrdEq (y ^ 2 * δ) (1 - 3 * (M : ℤ)) := by
        have h := hasOrdEq_mul (hasOrdEq_pow hy 2) hδ
        rwa [show ((2 : ℕ) : ℤ) * -(M : ℤ) + (1 - (M : ℤ)) = 1 - 3 * (M : ℤ) by push_cast; ring] at h
      have hB1 : HasOrdGe (y * δ ^ 2) (2 - 3 * (M : ℤ)) := by
        have h := hasOrdGe_mul hy.1 (hasOrdGe_pow hδ.1 2)
        apply hasOrdGe_mono _ h; push_cast; linarith
      have hB2 : HasOrdGe (δ ^ 3) (2 - 3 * (M : ℤ)) := by
        have h := hasOrdGe_pow hδ.1 3
        apply hasOrdGe_mono _ h; push_cast; linarith
      have hB := hasOrdGe_add hB1 hB2
      refine ⟨hasOrdGe_add hA.1 (hasOrdGe_mono (by omega) hB), ?_⟩
      rw [HahnSeries.coeff_add, hB _ (by omega), add_zero]
      exact hA.2
    exact not_wp_of_coprime_lead _ _ (by omega) hnd3 hord3

end ReparamCollapse

/-! ### Section 3: Exact $p$-Basis Decomposition of $R_{z^p}$ on $K^p$ -/

section RkerStructure

/-- The marked Artin–Schreier zero-kernel `R_y = { u ∈ 𝔪 | u * y ∈ wp(K) }`. -/
def Rker (p : ℕ) (y : K p) : Set (K p) :=
  {u | HasOrdGe u 1 ∧ InWP p (u * y)}

/-- Pure negative-ray Artin–Schreier normal form `NF_<(x)` (strictly negative primitive rays only). -/
def asNegNF (p : ℕ) (x : K p) : K p :=
  ∑ k ∈ (Finset.Ico x.order 0).filter (fun k => ¬ (p : ℤ) ∣ k),
    HahnSeries.single k (asRayInv p k x)

theorem asNegNF_coeff (p : ℕ) [Fact p.Prime] (x : K p) (i : ℤ) :
    (asNegNF p x).coeff i = if i < 0 ∧ ¬ (p : ℤ) ∣ i then asRayInv p i x else 0 := by
  unfold asNegNF
  rw [HahnSeries.coeff_sum]
  simp_rw [HahnSeries.coeff_single]
  by_cases hc : i < 0 ∧ ¬ (p : ℤ) ∣ i
  · rw [ite_eq_left_iff.mpr (fun h => absurd hc h)]
    by_cases hlo : x.order ≤ i
    · have hmem : i ∈ (Finset.Ico x.order 0).filter (fun k => ¬ (p : ℤ) ∣ k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo, hc.1⟩, hc.2⟩
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · intro hnot; exact absurd hmem hnot
    · have hnot : i ∉ (Finset.Ico x.order 0).filter (fun k => ¬ (p : ℤ) ∣ k) := by
        intro hm; exact hlo (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1
      have hzero_ray : asRayInv p i x = 0 := by
        unfold asRayInv
        apply Finset.sum_eq_zero
        intro e _
        have hpe : (1 : ℤ) ≤ (p : ℤ) ^ e := by
          have : 1 ≤ p ^ e := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
          exact_mod_cast this
        have hlt : (p : ℤ) ^ e * i < x.order := by
          have hi1 : i ≤ -1 := by omega
          have hmul : (p : ℤ) ^ e * i ≤ 1 * i := mul_le_mul_of_nonpos_right hpe (by omega)
          linarith
        exact HahnSeries.coeff_eq_zero_of_lt_order hlt
      rw [hzero_ray]
      apply Finset.sum_eq_zero
      intro k hk
      split_ifs with h
      · exact absurd (h ▸ hk) hnot
      · rfl
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hc)]
    apply Finset.sum_eq_zero
    intro k hk
    split_ifs with h
    · subst h
      have hf := Finset.mem_filter.mp hk
      exact absurd ⟨(Finset.mem_Ico.mp hf.1).2, hf.2⟩ hc
    · rfl

theorem asNegNF_hasOrdGe (p : ℕ) [Fact p.Prime] {x : K p} {n : ℤ} (hx : HasOrdGe x n) :
    HasOrdGe (asNegNF p x) n := by
  intro i hi
  rw [asNegNF_coeff]
  split_ifs with hc
  · unfold asRayInv
    apply Finset.sum_eq_zero
    intro e _
    have hpe : (1 : ℤ) ≤ (p : ℤ) ^ e := by
      have : 1 ≤ p ^ e := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
      exact_mod_cast this
    have hmul : (p : ℤ) ^ e * i ≤ 1 * i := mul_le_mul_of_nonpos_right hpe (by omega)
    exact hx _ (by linarith)
  · rfl

/-- Exact `p`-basis split `u = u₀^p + r` in `𝔽_p((t))` where `r` has zero coefficients at all
multiples of `p`. -/
theorem pBasis_split (p : ℕ) [Fact p.Prime] (u : K p) :
    ∃ (u₀ r : K p), u = u₀ ^ p + r ∧
      (∀ n : ℤ, u₀.coeff n = u.coeff ((p : ℤ) * n)) ∧
      (∀ n : ℤ, (p : ℤ) ∣ n → r.coeff n = 0) := by
  have hp : (0 : ℤ) < (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let b : ℤ → ZMod p := fun n => u.coeff ((p : ℤ) * n)
  let L : ℤ := u.order / (p : ℤ) - 1
  have hb_lo : ∀ i : ℤ, i < L → b i = 0 := by
    intro i hi
    dsimp only [b]
    apply HahnSeries.coeff_eq_zero_of_lt_order
    have h1 : (p : ℤ) * i < (p : ℤ) * L := mul_lt_mul_of_pos_left hi hp
    have h2 : (p : ℤ) * (u.order / (p : ℤ)) ≤ u.order := by
      have ha := Int.emod_add_mul_ediv u.order (p : ℤ)
      have hb := Int.emod_nonneg u.order hp.ne'
      linarith
    dsimp only [L] at h1
    linarith
  let u₀ : K p := HahnSeries.ofSuppBddBelow b (supp_bddBelow_of_forall_lt b L hb_lo)
  let r : K p := u - u₀ ^ p
  refine ⟨u₀, r, by dsimp only [r]; abel, fun n => rfl, fun n hd => ?_⟩
  dsimp only [r]
  rw [HahnSeries.coeff_sub, laurent_coeff_pow_prime, ite_eq_left_iff.mpr (fun h => absurd hd h)]
  obtain ⟨k, rfl⟩ := hd
  rw [Int.mul_ediv_cancel_left k hp.ne']
  change u.coeff ((p : ℤ) * k) - u.coeff ((p : ℤ) * k) = 0
  ring

theorem hasOrdGe_of_pBasis_split (p : ℕ) [Fact p.Prime] {u u₀ r : K p} {n : ℤ}
    (hu : HasOrdGe u ((p : ℤ) * n - (p : ℤ) + 1)) (hsplit : u = u₀ ^ p + r)
    (hr : ∀ i : ℤ, (p : ℤ) ∣ i → r.coeff i = 0) : HasOrdGe u₀ n := by
  have hp : (0 : ℤ) < (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  intro i hi
  have hpi : (p : ℤ) * i < (p : ℤ) * n - (p : ℤ) + 1 := by nlinarith
  have h0 := hu ((p : ℤ) * i) hpi
  rw [hsplit, HahnSeries.coeff_add, laurent_coeff_pow_prime,
    ite_eq_left_iff.mpr (fun h => absurd (dvd_mul_right (p : ℤ) i) h),
    Int.mul_ediv_cancel_left i hp.ne', hr _ (dvd_mul_right (p : ℤ) i), add_zero] at h0
  exact h0

/-- **Exact $p$-Basis Structure of $R_{z^p}$:**
Every $u \in R_{z^p}$ (where $z$ has pole depth $m \ge 1$) splits as $u = u_0^p + r$ with:
1. `HasOrdGe u₀ 1` ($u_0 \in \mathfrak{m}$),
2. `(u₀ * z).coeff 0 = 0`,
3. `HasOrdGe (r * z ^ p + asNegNF p (u₀ * z)) 1` (hence `HasOrdGe (r * z ^ p) (1 - m)` and
   `HasOrdGe r ((p - 1) * m + 1)`!). -/
theorem Rker_Kp_structure (p : ℕ) [Fact p.Prime] {m : ℕ} {z u : K p}
    (hz : HasOrdEq z (-(m : ℤ))) (hu : u ∈ Rker p (z ^ p)) :
    ∃ (u₀ r : K p), u = u₀ ^ p + r ∧
      (∀ n : ℤ, (p : ℤ) ∣ n → r.coeff n = 0) ∧
      HasOrdGe u₀ 1 ∧
      (u₀ * z).coeff 0 = 0 ∧
      HasOrdGe (r * z ^ p + asNegNF p (u₀ * z)) 1 ∧
      HasOrdGe (r * z ^ p) (1 - (m : ℤ)) ∧
      HasOrdGe r (((p - 1) * m + 1 : ℕ) : ℤ) := by
  have _ : CharP (K p) p :=
    charP_of_injective_ringHom (algebraMap (ZMod p) (K p)).injective p
  obtain ⟨u₀, r, hsplit, _, hr_p⟩ := pBasis_split p u
  have hu₀_ge : HasOrdGe u₀ 1 := by
    have hp : (0 : ℤ) < (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
    apply hasOrdGe_of_pBasis_split p _ hsplit hr_p
    simpa using hu.1
  -- Show `(r * z ^ p).coeff n = 0` for EVERY `p ∣ n`!
  have hrz_p : ∀ n : ℤ, (p : ℤ) ∣ n → (r * z ^ p).coeff n = 0 := by
    intro n hd
    -- Split `r * z^p` by truncating `z^p` and `r`, or use `coeff_pow_prime` directly!
    -- Even cleaner: write `z^p` as finite sum up to `N` + tail!
    let M : ℤ := max (n + 1 - r.order) ((z ^ p).order + 1)
    let Sz : Finset ℤ := Finset.Ico (z ^ p).order M
    let zp_head : K p := ∑ j ∈ Sz, HahnSeries.single j ((z ^ p).coeff j)
    let zp_tail : K p := z ^ p - zp_head
    have htail_ge : HasOrdGe zp_tail M := by
      intro j hj
      dsimp only [zp_tail, zp_head]
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
      simp_rw [HahnSeries.coeff_single]
      by_cases hlo : (z ^ p).order ≤ j
      · have hmem : j ∈ Sz := Finset.mem_Ico.mpr ⟨hlo, hj⟩
        rw [Finset.sum_eq_single j]
        · simp
        · intro x _ hx; simp [Ne.symm hx]
        · intro hnot; exact absurd hmem hnot
      · have hnot : j ∉ Sz := fun hm => hlo (Finset.mem_Ico.mp hm).1
        have hzero := HahnSeries.coeff_eq_zero_of_lt_order (lt_of_not_ge hlo)
        rw [hzero, Finset.sum_eq_zero]
        · simp
        · intro x hx
          split_ifs with h
          · exact absurd (h ▸ hx) hnot
          · rfl
    have hr_ord : HasOrdGe r r.order := by
      by_cases hr0 : r = 0
      · simp [hr0, hasOrdGe_zero]
      · exact (hasOrdGe_iff_order hr0 r.order).mpr le_rfl
    have htail_mul : (r * zp_tail).coeff n = 0 := by
      apply hasOrdGe_mul hr_ord htail_ge n
      have : n + 1 - r.order ≤ M := le_max_left _ _
      linarith
    have hzp_eq : z ^ p = zp_head + zp_tail := by dsimp only [zp_tail]; abel
    rw [hzp_eq, mul_add, HahnSeries.coeff_add, htail_mul, add_zero]
    dsimp only [zp_head]
    rw [Finset.mul_sum, HahnSeries.coeff_sum]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hdj : (p : ℤ) ∣ j
    · rw [mul_comm, HahnSeries.coeff_single_mul]
      rw [hr_p (n - j) (dvd_sub hd hdj), mul_zero]
    · rw [laurent_coeff_pow_prime, ite_eq_right_iff.mpr (fun h => absurd h hdj),
        map_zero, mul_zero, HahnSeries.coeff_zero]
  -- Now use `u * z^p = (u₀ * z)^p + r * z^p ∈ wp(K)`, hence `u₀ * z + r * z^p ∈ wp(K)`!
  have hu_wp : InWP p (u₀ * z + r * z ^ p) := by
    have h1 : u * z ^ p = (u₀ * z) ^ p + r * z ^ p := by rw [hsplit, add_mul, mul_pow]
    have h2 : ASEq p (u * z ^ p) (u₀ * z + r * z ^ p) := by
      rw [h1]
      exact asEq_add p (asEq_pow_p p (u₀ * z)) (asEq_refl p _)
    have h3 : ASEq p (u₀ * z + r * z ^ p) 0 :=
      asEq_trans p (asEq_symm p h2) (by simpa [ASEq] using hu.2)
    simpa [ASEq] using h3
  obtain ⟨hc0, hray⟩ := (inWP_iff_invariants_zero p _).mp hu_wp
  have hu₀z_c0 : (u₀ * z).coeff 0 = 0 := by
    rw [HahnSeries.coeff_add, hrz_p 0 (dvd_zero _), add_zero] at hc0
    exact hc0
  -- For every primitive negative `k < 0, p ∤ k`, `asRayInv p k (r * z^p) = (r * z^p).coeff k`!
  have hrz_ray (k : ℤ) (hk : k < 0) : asRayInv p k (r * z ^ p) = (r * z ^ p).coeff k := by
    unfold asRayInv
    rw [Finset.sum_eq_single 0]
    · simp
    · intro e _ he0
      apply hrz_p
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      rw [pow_succ', mul_assoc]
      exact dvd_mul_right _ _
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hrz_plus : HasOrdGe (r * z ^ p + asNegNF p (u₀ * z)) 1 := by
    intro i hi
    rw [HahnSeries.coeff_add, asNegNF_coeff]
    by_cases hdi : (p : ℤ) ∣ i
    · rw [hrz_p i hdi, ite_eq_right_iff.mpr (fun h => absurd hdi h.2), add_zero]
    · have hi_neg : i < 0 := by
        by_contra hge
        have hi0 : i = 0 := by omega
        exact hdi (hi0 ▸ dvd_zero _)
      rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hi_neg, hdi⟩ h)]
      have hr_eq := hray i hi_neg hdi
      rw [asRayInv_add p hi_neg, hrz_ray i hi_neg] at hr_eq
      rw [add_comm]
      exact hr_eq
  have hu₀z_ge : HasOrdGe (u₀ * z) (1 - (m : ℤ)) := by
    have h := hasOrdGe_mul hu₀_ge hz.1
    rwa [show (1 : ℤ) + -(m : ℤ) = 1 - (m : ℤ) by ring] at h
  have hneg_ge : HasOrdGe (asNegNF p (u₀ * z)) (1 - (m : ℤ)) := asNegNF_hasOrdGe p hu₀z_ge
  have hrz_ge : HasOrdGe (r * z ^ p) (1 - (m : ℤ)) := by
    have heq : r * z ^ p = (r * z ^ p + asNegNF p (u₀ * z)) - asNegNF p (u₀ * z) := by ring
    rw [heq]
    exact hasOrdGe_sub (hasOrdGe_mono (by omega) hrz_plus) hneg_ge
  have hr_ge : HasOrdGe r (((p - 1) * m + 1 : ℕ) : ℤ) := by
    have hzp : HasOrdEq (z ^ p) (-((p * m : ℕ) : ℤ)) := by
      have h := hasOrdEq_pow hz p
      simpa [mul_neg, Nat.cast_mul] using h
    have hzpinv : HasOrdEq (z ^ p)⁻¹ ((p * m : ℕ) : ℤ) := by
      simpa using hasOrdEq_inv hzp
    have hne : z ^ p ≠ 0 := hasOrdEq_ne_zero hzp
    have heq : r = (r * z ^ p) * (z ^ p)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
    rw [heq]
    have hmul := hasOrdGe_mul hrz_ge hzpinv.1
    apply hasOrdGe_mono _ hmul
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_mul]
    push_cast; ring_nf; linarith
  exact ⟨u₀, r, hsplit, hr_p, hu₀_ge, hu₀z_c0, hrz_plus, hrz_ge, hr_ge⟩

/-- **Constructive Parametrization of $R_{z^p}$:**
Given ANY `u₀ ∈ 𝔪` with `(u₀ * z).coeff 0 = 0`, setting `r := -asNegNF p (u₀ * z) * (z ^ p)⁻¹`
produces an element `u := u₀ ^ p + r ∈ Rker p (z ^ p)` with exact `r * z ^ p = -asNegNF p (u₀ * z)`
and `HasOrdGe r ((p - 1) * m + 1)`! -/
theorem Rker_Kp_mk (p : ℕ) [Fact p.Prime] {m : ℕ} {z u₀ : K p}
    (hz : HasOrdEq z (-(m : ℤ))) (hu₀ : HasOrdGe u₀ 1) (hc0 : (u₀ * z).coeff 0 = 0) :
    let r : K p := -(asNegNF p (u₀ * z)) * (z ^ p)⁻¹
    u₀ ^ p + r ∈ Rker p (z ^ p) ∧
    r * z ^ p = -(asNegNF p (u₀ * z)) ∧
    HasOrdGe r (((p - 1) * m + 1 : ℕ) : ℤ) := by
  have _ : CharP (K p) p :=
    charP_of_injective_ringHom (algebraMap (ZMod p) (K p)).injective p
  intro r
  have hzp : HasOrdEq (z ^ p) (-((p * m : ℕ) : ℤ)) := by
    have h := hasOrdEq_pow hz p
    simpa [mul_neg, Nat.cast_mul] using h
  have hzp_ne : z ^ p ≠ 0 := hasOrdEq_ne_zero hzp
  have hrz_eq : r * z ^ p = -(asNegNF p (u₀ * z)) := by
    dsimp only [r]; rw [mul_assoc, inv_mul_cancel₀ hzp_ne, mul_one]
  have hu₀z_ge : HasOrdGe (u₀ * z) (1 - (m : ℤ)) := by
    have h := hasOrdGe_mul hu₀ hz.1
    rwa [show (1 : ℤ) + -(m : ℤ) = 1 - (m : ℤ) by ring] at h
  have hr_ge : HasOrdGe r (((p - 1) * m + 1 : ℕ) : ℤ) := by
    have hzpinv : HasOrdEq (z ^ p)⁻¹ ((p * m : ℕ) : ℤ) := by simpa using hasOrdEq_inv hzp
    dsimp only [r]
    have hmul := hasOrdGe_mul (hasOrdGe_neg (asNegNF_hasOrdGe p hu₀z_ge)) hzpinv.1
    apply hasOrdGe_mono _ hmul
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_mul]
    push_cast; ring_nf; linarith
  have hu_ge : HasOrdGe (u₀ ^ p + r) 1 := by
    have hup : HasOrdGe (u₀ ^ p) 1 := by
      apply hasOrdGe_mono _ (hasOrdGe_pow hu₀ p)
      have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
      rw [mul_one]; exact_mod_cast hp1
    exact hasOrdGe_add hup (hasOrdGe_mono (by omega) hr_ge)
  have hu_wp : InWP p ((u₀ ^ p + r) * z ^ p) := by
    have hexp : (u₀ ^ p + r) * z ^ p = (u₀ * z) ^ p - asNegNF p (u₀ * z) := by
      rw [add_mul, mul_pow, hrz_eq]; ring
    rw [hexp]
    have h1 : ASEq p ((u₀ * z) ^ p - asNegNF p (u₀ * z)) (u₀ * z - asNegNF p (u₀ * z)) :=
      asEq_sub p (asEq_pow_p p (u₀ * z)) (asEq_refl p _)
    have h2 : ASEq p (u₀ * z) (asNegNF p (u₀ * z)) := by
      have hnf := asEq_asNormalForm p (u₀ * z)
      unfold asNormalForm at hnf
      rw [hc0, map_zero, zero_add] at hnf
      exact hnf
    have h3 : ASEq p ((u₀ * z) ^ p - asNegNF p (u₀ * z)) 0 :=
      asEq_trans p h1 (by simpa [ASEq] using h2)
    simpa [ASEq] using h3
  exact ⟨⟨hu_ge, hu_wp⟩, hrz_eq, hr_ge⟩

end RkerStructure

/-! ### Section 4: Theorem 2 — Exact Stratified-Cone Classification on $R_{z^p}$ -/

section StratifiedCone

/-- Evaluate a polynomial over `ZMod p` at an element of `K p = LaurentSeries (ZMod p)`. -/
def evalFpPoly {p : ℕ} (g : Polynomial (ZMod p)) (u : K p) : K p :=
  Polynomial.eval₂ (algebraMap (ZMod p) (K p)) u g

theorem evalFpPoly_eq_sum {p : ℕ} [Fact p.Prime] (g : Polynomial (ZMod p)) (u : K p) :
    evalFpPoly g u = ∑ j ∈ g.support, HahnSeries.single (0 : ℤ) (g.coeff j) * u ^ j := by
  unfold evalFpPoly
  rw [Polynomial.eval₂_eq_sum]
  unfold Polynomial.sum
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  rw [algebraMap_zmod_eq_single]

theorem evalFpPoly_hasOrdGe {p : ℕ} [Fact p.Prime] {g : Polynomial (ZMod p)} {d : ℕ}
    (hg : ∀ j < d, g.coeff j = 0) {u : K p} {a : ℤ} (ha : 0 ≤ a) (hu : HasOrdGe u a) :
    HasOrdGe (evalFpPoly g u) ((d : ℤ) * a) := by
  rw [evalFpPoly_eq_sum]
  apply hasOrdGe_sum
  intro j hj
  have hjd : d ≤ j := by
    by_contra hlt
    exact Polynomial.mem_support_iff.mp hj (hg j (lt_of_not_ge hlt))
  have hpow := hasOrdGe_pow hu j
  have hmul := hasOrdGe_mul (hasOrdGe_single (0 : ℤ) (g.coeff j)) hpow
  rw [zero_add] at hmul
  apply hasOrdGe_mono _ hmul
  have hjr : (d : ℤ) ≤ (j : ℤ) := by exact_mod_cast hjd
  exact mul_le_mul_of_nonneg_right hjr ha

theorem evalFpPoly_leading_coeff {p : ℕ} [Fact p.Prime] {g : Polynomial (ZMod p)} {d : ℕ}
    (hg : ∀ j < d, g.coeff j = 0) {u : K p} {a : ℤ} (ha : 1 ≤ a) (hu : HasOrdGe u a) :
    (evalFpPoly g u).coeff ((d : ℤ) * a) = g.coeff d * (u.coeff a) ^ d := by
  rw [evalFpPoly_eq_sum, HahnSeries.coeff_sum]
  by_cases hd_mem : d ∈ g.support
  · rw [Finset.sum_eq_single d]
    · have h := hasOrdGe_coeff_mul_add (hasOrdGe_single (0 : ℤ) (g.coeff d)) (hasOrdGe_pow hu d)
      rw [zero_add, HahnSeries.coeff_single, ite_eq_left rfl, hasOrdGe_pow_coeff hu d] at h
      exact h
    · intro j hj hjd
      have hgt : d < j := by
        by_contra hle
        have hlt : j < d := lt_of_le_of_ne (not_lt.mp hle) hjd
        exact Polynomial.mem_support_iff.mp hj (hg j hlt)
      have hmul := hasOrdGe_mul (hasOrdGe_single (0 : ℤ) (g.coeff j)) (hasOrdGe_pow hu j)
      rw [zero_add] at hmul
      apply hmul
      have hjr : (d : ℤ) + 1 ≤ (j : ℤ) := by exact_mod_cast hgt
      nlinarith
    · intro hnot; exact absurd hd_mem hnot
  · have hgd0 : g.coeff d = 0 := by simpa [Polynomial.mem_support_iff] using hd_mem
    rw [hgd0, zero_mul]
    apply Finset.sum_eq_zero
    intro j hj
    have hgt : d < j := by
      have hne : j ≠ d := fun heq => hd_mem (heq ▸ hj)
      by_contra hle
      exact Polynomial.mem_support_iff.mp hj (hg j (lt_of_le_of_ne (not_lt.mp hle) hne))
    have hmul := hasOrdGe_mul (hasOrdGe_single (0 : ℤ) (g.coeff j)) (hasOrdGe_pow hu j)
    rw [zero_add] at hmul
    apply hmul
    have hjr : (d : ℤ) + 1 ≤ (j : ℤ) := by exact_mod_cast hgt
    nlinarith

theorem evalFpPoly_deriv_hasOrdGe {p : ℕ} [Fact p.Prime] {g : Polynomial (ZMod p)} {d : ℕ}
    (hd : 1 ≤ d) (hg : ∀ j < d, g.coeff j = 0) {u : K p} {a : ℤ} (ha : 0 ≤ a) (hu : HasOrdGe u a) :
    HasOrdGe (evalFpPoly g.derivative u) (((d - 1 : ℕ) : ℤ) * a) := by
  apply evalFpPoly_hasOrdGe _ ha hu
  intro j hj
  rw [Polynomial.coeff_derivative]
  rw [hg (j + 1) (by omega), zero_mul]

/-- Exact binomial linearization modulo `𝔪` on `u = u₀^p + r ∈ R_{z^p}`:
`(u₀^p + r)^j * z^p - (u₀^(p j) + j * u₀^(p(j-1)) * r) * z^p ∈ 𝔪` for ALL `j : ℕ`! -/
private theorem binomial_Ry_tail_hasOrdGe (p : ℕ) [Fact p.Prime] {m : ℕ} {z u₀ r : K p}
    (hz : HasOrdEq z (-(m : ℤ))) (hu₀ : HasOrdGe u₀ 1)
    (hr : HasOrdGe r (((p - 1) * m + 1 : ℕ) : ℤ)) (j : ℕ) :
    HasOrdGe (((u₀ ^ p + r) ^ j - (u₀ ^ (p * j) + (j : K p) * u₀ ^ (p * (j - 1)) * r)) * z ^ p) 1 := by
  have hzp : HasOrdGe (z ^ p) (-((p * m : ℕ) : ℤ)) := by
    have h := hasOrdGe_pow hz.1 p; simpa [mul_neg, Nat.cast_mul] using h
  have hup_ge : HasOrdGe (u₀ ^ p) 1 := by
    apply hasOrdGe_mono _ (hasOrdGe_pow hu₀ p)
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
    rw [mul_one]; exact_mod_cast hp1
  have hu_ge : HasOrdGe (u₀ ^ p + r) 1 :=
    hasOrdGe_add hup_ge (hasOrdGe_mono (by omega) hr)
  induction j with
  | zero => simp [hasOrdGe_zero]
  | succ j ih =>
    cases j with
    | zero => simp [hasOrdGe_zero]
    | succ k =>
      have hident : ((u₀ ^ p + r) ^ (k + 2) -
          (u₀ ^ (p * (k + 2)) + ((k + 2 : ℕ) : K p) * u₀ ^ (p * (k + 1)) * r)) * z ^ p =
          (u₀ ^ p + r) * (((u₀ ^ p + r) ^ (k + 1) -
            (u₀ ^ (p * (k + 1)) + ((k + 1 : ℕ) : K p) * u₀ ^ (p * k) * r)) * z ^ p) +
          (((k + 1 : ℕ) : K p) * u₀ ^ (p * k) * r ^ 2 * z ^ p) := by
        have h1 : u₀ ^ (p * (k + 2)) = u₀ ^ p * u₀ ^ (p * (k + 1)) := by
          rw [← pow_add]; congr 1; ring
        have h2 : u₀ ^ (p * (k + 1)) = u₀ ^ p * u₀ ^ (p * k) := by
          rw [← pow_add]; congr 1; ring
        have h3 : ((k + 2 : ℕ) : K p) = ((k + 1 : ℕ) : K p) + 1 := by push_cast; ring
        rw [pow_succ', h1, h2, h3]
        ring
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [show k + 1 + 1 = k + 2 from rfl] at *
      rw [hident]
      apply hasOrdGe_add
      · exact hasOrdGe_mono (by omega) (hasOrdGe_mul hu_ge ih)
      · have hnat : HasOrdGe (((k + 1 : ℕ) : K p)) 0 := by
          have : (((k + 1 : ℕ) : K p)) = HahnSeries.single 0 ((k + 1 : ℕ) : ZMod p) := by
            rw [← algebraMap_zmod_eq_single, map_natCast]
          rw [this]; exact hasOrdGe_single 0 _
        have hu_pow : HasOrdGe (u₀ ^ (p * k)) 0 :=
          hasOrdGe_mono (by positivity) (hasOrdGe_pow hu₀ (p * k))
        have hr2 : HasOrdGe (r ^ 2) ((2 : ℤ) * (((p - 1) * m + 1 : ℕ) : ℤ)) := hasOrdGe_pow hr 2
        have hmul := hasOrdGe_mul (hasOrdGe_mul (hasOrdGe_mul hnat hu_pow) hr2) hzp
        apply hasOrdGe_mono _ hmul
        have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
        have hsub : (p - 1 : ℕ) * m + (p - 1 : ℕ) * m ≥ p * m := by
          have h1 : p ≤ (p - 1) + (p - 1) := by omega
          calc p * m ≤ ((p - 1) + (p - 1)) * m := Nat.mul_le_mul_right m h1
            _ = (p - 1) * m + (p - 1) * m := add_mul _ _ _
        have hsub_z : (((p - 1) * m + (p - 1) * m : ℕ) : ℤ) ≥ ((p * m : ℕ) : ℤ) := by
          exact_mod_cast hsub
        push_cast at hsub_z ⊢
        linarith

/-- Reduced operator `g(u₀) * z - (g'(u₀))^p * asNegNF p (u₀ * z)` governing `g(u) * z^p` on `R_{z^p}`! -/
def reducedOp (p : ℕ) (g : Polynomial (ZMod p)) (z u₀ : K p) : K p :=
  evalFpPoly g u₀ * z - (evalFpPoly g.derivative u₀) ^ p * asNegNF p (u₀ * z)

/-- **Exact Artin–Schreier Reduction on $R_{z^p}$:**
For ANY polynomial `g ∈ 𝔽_p[X]` with `g.coeff 0 = 0` and ANY `u = u₀^p + r ∈ R_{z^p}`,
`g(u) * z^p ≡ reducedOp p g z u₀ (mod wp(K))`! -/
theorem Kp_poly_Ry_asEq_reducedOp (p : ℕ) [Fact p.Prime] {m : ℕ}
    {g : Polynomial (ZMod p)} (hg0 : g.coeff 0 = 0)
    {z u u₀ r : K p} (hz : HasOrdEq z (-(m : ℤ)))
    (hsplit : u = u₀ ^ p + r) (hu₀ : HasOrdGe u₀ 1)
    (hrz : HasOrdGe (r * z ^ p + asNegNF p (u₀ * z)) 1)
    (hr : HasOrdGe r (((p - 1) * m + 1 : ℕ) : ℤ)) :
    ASEq p (evalFpPoly g u * z ^ p) (reducedOp p g z u₀) := by
  have _ : CharP (K p) p :=
    charP_of_injective_ringHom (algebraMap (ZMod p) (K p)).injective p
  -- Step 1: Expand `g(u) * z^p` and apply `binomial_Ry_tail_hasOrdGe` term-by-term!
  have hlin : HasOrdGe (evalFpPoly g u * z ^ p -
      ((evalFpPoly g u₀ * z) ^ p + (evalFpPoly g.derivative u₀) ^ p * (r * z ^ p))) 1 := by
    -- Express `(evalFpPoly g u₀ * z)^p = ∑ j ∈ g.support, c_j * u₀^(p j) * z^p`
    have hg_pow : (evalFpPoly g u₀ * z) ^ p =
        ∑ j ∈ g.support, HahnSeries.single (0 : ℤ) (g.coeff j) * u₀ ^ (p * j) * z ^ p := by
      rw [mul_pow, evalFpPoly_eq_sum, sum_pow_char, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_pow, HahnSeries.single_pow, smul_zero, ZMod.pow_card, ← pow_mul, mul_comm j p]
    -- Express `(evalFpPoly g.derivative u₀)^p = ∑ j ∈ g.support, c_j * j * u₀^(p*(j-1))`
    have hderiv_pow : (evalFpPoly g.derivative u₀) ^ p =
        ∑ j ∈ g.support, HahnSeries.single (0 : ℤ) (g.coeff j) * (j : K p) * u₀ ^ (p * (j - 1)) := by
      -- First rewrite `evalFpPoly g.derivative u₀ = ∑ j ∈ g.support, single 0 (g.coeff j * j) * u₀^(j-1)`
      have hderiv_eq : evalFpPoly g.derivative u₀ =
          ∑ j ∈ g.support, HahnSeries.single (0 : ℤ) (g.coeff j) * (j : K p) * u₀ ^ (j - 1) := by
        rw [evalFpPoly_eq_sum]
        have hsupp : g.derivative.support ⊆ g.support.image (fun j => j - 1) := by
          intro k hk
          rw [Polynomial.mem_support_iff, Polynomial.coeff_derivative] at hk
          have hne : g.coeff (k + 1) ≠ 0 := left_ne_zero_of_mul hk
          exact Finset.mem_image.mpr ⟨k + 1, Polynomial.mem_support_iff.mpr hne, by omega⟩
        rw [Finset.sum_subset hsupp]
        · -- Reindex sum over `g.support.image (· - 1)` back to `g.support` (since `0 ∉ g.support`!)
          have h0not : 0 ∉ g.support := by simpa [Polynomial.mem_support_iff] using hg0
          rw [Finset.sum_image]
          · apply Finset.sum_congr rfl
            intro j hj
            have hj1 : 1 ≤ j := Nat.pos_of_ne_zero fun hz => h0not (hz ▸ hj)
            rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hj1]
            have hj_eq : (((j - 1 : ℕ) : ZMod p) + 1) = (j : ZMod p) := by
              rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hj1]
            have hcast : HahnSeries.single (0 : ℤ) (g.coeff j * (j : ZMod p)) =
                (HahnSeries.single (0 : ℤ) (g.coeff j) : K p) * (j : K p) := by
              rw [← algebraMap_zmod_eq_single, map_mul, algebraMap_zmod_eq_single, map_natCast]
            rw [hj_eq, hcast]
          · intro a ha b hb hab
            have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun hz => h0not (hz ▸ ha)
            have hb1 : 1 ≤ b := Nat.pos_of_ne_zero fun hz => h0not (hz ▸ hb)
            dsimp only at hab; omega
        · intro k _ hnot
          have hk0 : g.derivative.coeff k = 0 := by simpa [Polynomial.mem_support_iff] using hnot
          rw [hk0, map_zero, zero_mul]
      rw [hderiv_eq, sum_pow_char]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_pow, mul_pow, HahnSeries.single_pow, smul_zero, ZMod.pow_card, ← pow_mul, mul_comm (j - 1) p]
      have hj_pow : ((j : K p) ^ p) = (j : K p) := by
        have : (j : K p) = algebraMap (ZMod p) (K p) (j : ZMod p) := (map_natCast _ j).symm
        rw [this, ← map_pow, ZMod.pow_card]
      rw [hj_pow]
    rw [evalFpPoly_eq_sum, Finset.sum_mul, hg_pow, hderiv_pow, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply hasOrdGe_sum
    intro j _
    rw [hsplit]
    have hfac : HahnSeries.single (0 : ℤ) (g.coeff j) * (u₀ ^ p + r) ^ j * z ^ p -
        (HahnSeries.single (0 : ℤ) (g.coeff j) * u₀ ^ (p * j) * z ^ p +
          HahnSeries.single (0 : ℤ) (g.coeff j) * (j : K p) * u₀ ^ (p * (j - 1)) * (r * z ^ p)) =
        HahnSeries.single (0 : ℤ) (g.coeff j) *
          (((u₀ ^ p + r) ^ j - (u₀ ^ (p * j) + (j : K p) * u₀ ^ (p * (j - 1)) * r)) * z ^ p) := by
      ring
    rw [hfac]
    have hmul := hasOrdGe_mul (hasOrdGe_single (0 : ℤ) (g.coeff j))
      (binomial_Ry_tail_hasOrdGe p hz hu₀ hr j)
    rwa [zero_add] at hmul
  -- Step 2: Replace `(evalFpPoly g u₀ * z)^p` by `evalFpPoly g u₀ * z` (via `asEq_pow_p`),
  -- and replace `r * z^p` by `-asNegNF p (u₀ * z)` (error has order ≥ 1)!
  have h1 : ASEq p (evalFpPoly g u * z ^ p)
      ((evalFpPoly g u₀ * z) ^ p + (evalFpPoly g.derivative u₀) ^ p * (r * z ^ p)) :=
    asEq_of_hasOrdGe_one p hlin
  have h2 : ASEq p ((evalFpPoly g u₀ * z) ^ p + (evalFpPoly g.derivative u₀) ^ p * (r * z ^ p))
      (evalFpPoly g u₀ * z + (evalFpPoly g.derivative u₀) ^ p * (r * z ^ p)) :=
    asEq_add p (asEq_pow_p p _) (asEq_refl p _)
  have h3 : ASEq p (evalFpPoly g u₀ * z + (evalFpPoly g.derivative u₀) ^ p * (r * z ^ p))
      (reducedOp p g z u₀) := by
    apply asEq_of_hasOrdGe_one p
    unfold reducedOp
    have hfac : (evalFpPoly g u₀ * z + (evalFpPoly g.derivative u₀) ^ p * (r * z ^ p)) -
        (evalFpPoly g u₀ * z - (evalFpPoly g.derivative u₀) ^ p * asNegNF p (u₀ * z)) =
        (evalFpPoly g.derivative u₀) ^ p * (r * z ^ p + asNegNF p (u₀ * z)) := by ring
    rw [hfac]
    have hdg : HasOrdGe (evalFpPoly g.derivative u₀) 0 := by
      have h := evalFpPoly_hasOrdGe (g := g.derivative) (d := 0)
        (fun j hj => absurd hj (Nat.not_lt_zero j)) (by omega : (0 : ℤ) ≤ 1) hu₀
      simpa using h
    have hdgp : HasOrdGe ((evalFpPoly g.derivative u₀) ^ p) 0 := by
      simpa using hasOrdGe_pow hdg p
    have hmul := hasOrdGe_mul hdgp hrz
    rwa [zero_add] at hmul
  exact asEq_trans p (asEq_trans p h1 h2) h3

theorem asNegNF_add (p : ℕ) [Fact p.Prime] (x y : K p) :
    asNegNF p (x + y) = asNegNF p x + asNegNF p y := by
  ext i
  rw [HahnSeries.coeff_add, asNegNF_coeff, asNegNF_coeff, asNegNF_coeff]
  split_ifs with hc
  · exact asRayInv_add p hc.1 x y
  · simp

/-- **Exact Leading Term of `reducedOp`:**
When `u₀` has order `a ≥ 1`, `g` has lowest term `g_d X^d` (`d ≥ 2`), and `z` has order `-m`,
`reducedOp p g z u₀` has order `≥ d*a - m` with exact leading coefficient `g_d * (u₀_a)^d * z_{-m}`! -/
theorem reducedOp_leading (p : ℕ) [Fact p.Prime] {d m a : ℕ}
    {g : Polynomial (ZMod p)} (hd : 2 ≤ d) (hg : ∀ j < d, g.coeff j = 0)
    (ha : 1 ≤ a) {z u₀ : K p} (hz : HasOrdEq z (-(m : ℤ))) (hu₀ : HasOrdGe u₀ (a : ℤ)) :
    HasOrdGe (reducedOp p g z u₀) ((d * a : ℕ) - (m : ℤ)) ∧
    (reducedOp p g z u₀).coeff ((d * a : ℕ) - (m : ℤ)) =
      g.coeff d * (u₀.coeff (a : ℤ)) ^ d * z.coeff (-(m : ℤ)) := by
  have hg_ge : HasOrdGe (evalFpPoly g u₀) ((d : ℤ) * (a : ℤ)) :=
    evalFpPoly_hasOrdGe hg (by omega) hu₀
  have h1_ge : HasOrdGe (evalFpPoly g u₀ * z) ((d * a : ℕ) - (m : ℤ)) := by
    have h := hasOrdGe_mul hg_ge hz.1
    rw [Nat.cast_mul]; rwa [show (d : ℤ) * (a : ℤ) + -(m : ℤ) = (d : ℤ) * (a : ℤ) - (m : ℤ) by ring] at h
  have h2_ge : HasOrdGe ((evalFpPoly g.derivative u₀) ^ p * asNegNF p (u₀ * z))
      (((d * a : ℕ) : ℤ) - (m : ℤ) + 1) := by
    have hdg := evalFpPoly_deriv_hasOrdGe (by omega) hg (by omega) hu₀
    have hdgp := hasOrdGe_pow hdg p
    have hu₀z : HasOrdGe (u₀ * z) ((a : ℤ) - (m : ℤ)) := by
      have h := hasOrdGe_mul hu₀ hz.1; rwa [show (a : ℤ) + -(m : ℤ) = (a : ℤ) - (m : ℤ) by ring] at h
    have hneg := asNegNF_hasOrdGe p hu₀z
    have hmul := hasOrdGe_mul hdgp hneg
    apply hasOrdGe_mono _ hmul
    have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).two_le
    have hd2 : (2 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
    have ha1 : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
    have hsub : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := Nat.cast_sub (by omega)
    rw [Nat.cast_mul, hsub]
    have hda : (1 : ℤ) ≤ ((d : ℤ) - 1) * (a : ℤ) := by nlinarith
    nlinarith
  refine ⟨hasOrdGe_sub h1_ge (hasOrdGe_mono (by omega) h2_ge), ?_⟩
  unfold reducedOp
  rw [HahnSeries.coeff_sub, h2_ge _ (by omega), sub_zero]
  have hmul_c := hasOrdGe_coeff_mul_add hg_ge hz.1
  rw [Nat.cast_mul, show (d : ℤ) * (a : ℤ) - (m : ℤ) = (d : ℤ) * (a : ℤ) + -(m : ℤ) by ring,
    hmul_c, evalFpPoly_leading_coeff hg (by exact_mod_cast ha) hu₀]

/-- **Exact Lower-Triangular Perturbation Lemma for `reducedOp`:**
Adding `single b x` (`a < b`) to `u₀` (with `HasOrdGe u₀ a`) changes `reducedOp p g z u₀` ONLY
at exponents `≥ (d - 1)*a + b - m`, with exact linear coefficient `d * g_d * (u₀_a)^(d-1) * z_{-m} * x`
at `(d - 1)*a + b - m`! -/
theorem reducedOp_add_single (p : ℕ) [Fact p.Prime] {d m a b : ℕ}
    {g : Polynomial (ZMod p)} (hd : 2 ≤ d) (hg : ∀ j < d, g.coeff j = 0)
    (ha : 1 ≤ a) (hab : a < b) {z u₀ : K p} (hz : HasOrdEq z (-(m : ℤ)))
    (hu₀ : HasOrdGe u₀ (a : ℤ)) (x : ZMod p) :
    let e : ℤ := (((d - 1) * a + b : ℕ) : ℤ) - (m : ℤ)
    HasOrdGe (reducedOp p g z (u₀ + HahnSeries.single (b : ℤ) x) - reducedOp p g z u₀) e ∧
    (reducedOp p g z (u₀ + HahnSeries.single (b : ℤ) x) - reducedOp p g z u₀).coeff e =
      (d : ZMod p) * g.coeff d * (u₀.coeff (a : ℤ)) ^ (d - 1) * z.coeff (-(m : ℤ)) * x := by
  have _ : CharP (K p) p :=
    charP_of_injective_ringHom (algebraMap (ZMod p) (K p)).injective p
  intro e
  set s : K p := HahnSeries.single (b : ℤ) x
  have hs_ge : HasOrdGe s (b : ℤ) := hasOrdGe_single _ _
  have hu'_ge : HasOrdGe (u₀ + s) (a : ℤ) :=
    hasOrdGe_add hu₀ (hasOrdGe_mono (by omega) hs_ge)
  -- Helper: `(u₀ + s)^j - u₀^j` has order `≥ (j - 1) * a + b`, and at `j = d` its `(d-1)*a + b` coeff is `d * (u₀_a)^(d-1) * x`!
  have hpow_diff : ∀ j : ℕ, 1 ≤ j →
      HasOrdGe ((u₀ + s) ^ j - u₀ ^ j) ((((j - 1) * a + b : ℕ) : ℤ)) ∧
      ((u₀ + s) ^ j - u₀ ^ j).coeff ((((j - 1) * a + b : ℕ) : ℤ)) =
        (j : ZMod p) * (u₀.coeff (a : ℤ)) ^ (j - 1) * x := by
    intro j hj
    induction j with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero =>
        simp only [pow_one, add_sub_cancel_left, Nat.sub_self, zero_mul, zero_add,
          Nat.cast_one, pow_zero, mul_one, one_mul]
        exact ⟨hs_ge, by simp [s]⟩
      | succ k =>
        obtain ⟨ih_ge, ih_c⟩ := ih (by omega)
        simp only [Nat.add_sub_cancel] at ih_ge ih_c ⊢
        have hstep : (u₀ + s) ^ (k + 2) - u₀ ^ (k + 2) =
            (u₀ + s) ^ (k + 1) * s + ((u₀ + s) ^ (k + 1) - u₀ ^ (k + 1)) * u₀ := by
          rw [pow_succ, pow_succ]; ring
        rw [show k + 1 + 1 = k + 2 from rfl, hstep]
        have h1_ge : HasOrdGe ((u₀ + s) ^ (k + 1) * s) ((((k + 1) * a + b : ℕ) : ℤ)) := by
          have h := hasOrdGe_mul (hasOrdGe_pow hu'_ge (k + 1)) hs_ge
          push_cast at h ⊢; exact h
        have h2_ge : HasOrdGe (((u₀ + s) ^ (k + 1) - u₀ ^ (k + 1)) * u₀) ((((k + 1) * a + b : ℕ) : ℤ)) := by
          have h := hasOrdGe_mul ih_ge hu₀
          apply hasOrdGe_mono _ h
          push_cast; linarith
        refine ⟨hasOrdGe_add h1_ge h2_ge, ?_⟩
        rw [HahnSeries.coeff_add]
        have hc1 : ((u₀ + s) ^ (k + 1) * s).coeff ((((k + 1) * a + b : ℕ) : ℤ)) =
            (u₀.coeff (a : ℤ)) ^ (k + 1) * x := by
          have h := hasOrdGe_coeff_mul_add (hasOrdGe_pow hu'_ge (k + 1)) hs_ge
          have heq : ((((k + 1) * a + b : ℕ) : ℤ)) = ((k + 1 : ℕ) : ℤ) * (a : ℤ) + (b : ℤ) := by
            push_cast; ring
          rw [heq, h, hasOrdGe_pow_coeff hu'_ge (k + 1)]
          have hu'a : (u₀ + s).coeff (a : ℤ) = u₀.coeff (a : ℤ) := by
            rw [HahnSeries.coeff_add, hs_ge (a : ℤ) (by omega), add_zero]
          rw [hu'a]; simp [s]
        have hc2 : (((u₀ + s) ^ (k + 1) - u₀ ^ (k + 1)) * u₀).coeff ((((k + 1) * a + b : ℕ) : ℤ)) =
            ((k + 1 : ℕ) : ZMod p) * (u₀.coeff (a : ℤ)) ^ (k + 1) * x := by
          have h := hasOrdGe_coeff_mul_add ih_ge hu₀
          have heq : ((((k + 1) * a + b : ℕ) : ℤ)) = (((k * a + b : ℕ) : ℤ)) + (a : ℤ) := by
            push_cast; ring
          rw [heq, h, ih_c, pow_succ]
          ring
        rw [hc1, hc2]
        have hnat : ((k + 2 : ℕ) : ZMod p) = ((k + 1 : ℕ) : ZMod p) + 1 := by push_cast; ring
        rw [hnat]; ring
  -- Part 1: `(evalFpPoly g (u₀ + s) - evalFpPoly g u₀) * z` has order `≥ e` and exact coeff at `e`!
  have hpart1_ge : HasOrdGe (evalFpPoly g (u₀ + s) - evalFpPoly g u₀) (((d - 1) * a + b : ℕ) : ℤ) := by
    rw [evalFpPoly_eq_sum, evalFpPoly_eq_sum, ← Finset.sum_sub_distrib]
    apply hasOrdGe_sum
    intro j hj
    rw [← mul_sub]
    have hjd : d ≤ j := by
      by_contra hlt; exact Polynomial.mem_support_iff.mp hj (hg j (lt_of_not_ge hlt))
    have hmul := hasOrdGe_mul (hasOrdGe_single (0 : ℤ) (g.coeff j)) (hpow_diff j (by omega)).1
    rw [zero_add] at hmul
    apply hasOrdGe_mono _ hmul
    have h1 : (d - 1) * a + b ≤ (j - 1) * a + b :=
      Nat.add_le_add_right (Nat.mul_le_mul_right a (by omega)) b
    exact_mod_cast h1
  have hpart1_c : (evalFpPoly g (u₀ + s) - evalFpPoly g u₀).coeff (((d - 1) * a + b : ℕ) : ℤ) =
      (d : ZMod p) * g.coeff d * (u₀.coeff (a : ℤ)) ^ (d - 1) * x := by
    rw [evalFpPoly_eq_sum, evalFpPoly_eq_sum, ← Finset.sum_sub_distrib, HahnSeries.coeff_sum]
    by_cases hd_mem : d ∈ g.support
    · rw [Finset.sum_eq_single d]
      · rw [← mul_sub]
        have h := hasOrdGe_coeff_mul_add (hasOrdGe_single (0 : ℤ) (g.coeff d))
          (hpow_diff d (by omega)).1
        rw [zero_add, HahnSeries.coeff_single, ite_eq_left rfl, (hpow_diff d (by omega)).2] at h
        rw [h]; ring
      · intro j hj hjd
        rw [← mul_sub]
        have hgt : d < j := by
          by_contra hle
          exact Polynomial.mem_support_iff.mp hj (hg j (lt_of_le_of_ne (not_lt.mp hle) hjd))
        have hmul := hasOrdGe_mul (hasOrdGe_single (0 : ℤ) (g.coeff j)) (hpow_diff j (by omega)).1
        rw [zero_add] at hmul
        apply hmul
        have h1 : (d - 1) * a + b < (j - 1) * a + b :=
          Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right (by omega) (by omega)) b
        exact_mod_cast h1
      · intro hnot; exact absurd hd_mem hnot
    · have hgd0 : g.coeff d = 0 := by simpa [Polynomial.mem_support_iff] using hd_mem
      rw [hgd0, mul_zero, zero_mul, zero_mul]
      apply Finset.sum_eq_zero
      intro j hj
      rw [← mul_sub]
      have hgt : d < j := by
        have hne : j ≠ d := fun heq => hd_mem (heq ▸ hj)
        by_contra hle
        exact Polynomial.mem_support_iff.mp hj (hg j (lt_of_le_of_ne (not_lt.mp hle) hne))
      have hmul := hasOrdGe_mul (hasOrdGe_single (0 : ℤ) (g.coeff j)) (hpow_diff j (by omega)).1
      rw [zero_add] at hmul
      apply hmul
      have h1 : (d - 1) * a + b < (j - 1) * a + b :=
        Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right (by omega) (by omega)) b
      exact_mod_cast h1
  -- Part 2: `((g'(u₀ + s))^p * asNegNF(u₀'*z) - (g'(u₀))^p * asNegNF(u₀*z))` has order `≥ e + 1`!
  have hpart2_ge : HasOrdGe
      ((evalFpPoly g.derivative (u₀ + s)) ^ p * asNegNF p ((u₀ + s) * z) -
       (evalFpPoly g.derivative u₀) ^ p * asNegNF p (u₀ * z)) (e + 1) := by
    have hsplit : (evalFpPoly g.derivative (u₀ + s)) ^ p * asNegNF p ((u₀ + s) * z) -
        (evalFpPoly g.derivative u₀) ^ p * asNegNF p (u₀ * z) =
        ((evalFpPoly g.derivative (u₀ + s) - evalFpPoly g.derivative u₀) ^ p) *
          asNegNF p ((u₀ + s) * z) +
        (evalFpPoly g.derivative u₀) ^ p * asNegNF p (s * z) := by
      rw [sub_pow_char, add_mul, asNegNF_add]
      ring
    rw [hsplit]
    apply hasOrdGe_add
    · -- `(g'(u₀ + s) - g'(u₀))^p * asNegNF((u₀+s)*z)`
      have hdg_diff : HasOrdGe (evalFpPoly g.derivative (u₀ + s) - evalFpPoly g.derivative u₀)
          (((d - 2) * a + b : ℕ) : ℤ) := by
        rw [evalFpPoly_eq_sum, evalFpPoly_eq_sum, ← Finset.sum_sub_distrib]
        apply hasOrdGe_sum
        intro j hj
        rw [← mul_sub]
        have hj_ge : d - 1 ≤ j := by
          by_contra hlt
          have h0 : g.derivative.coeff j = 0 := by
            rw [Polynomial.coeff_derivative, hg (j + 1) (by omega), zero_mul]
          exact Polynomial.mem_support_iff.mp hj h0
        have hmul := hasOrdGe_mul (hasOrdGe_single (0 : ℤ) (g.derivative.coeff j))
          (hpow_diff j (by omega)).1
        rw [zero_add] at hmul
        apply hasOrdGe_mono _ hmul
        have h1 : (d - 2) * a + b ≤ (j - 1) * a + b := by
          have : d - 2 ≤ j - 1 := by omega
          nlinarith
        exact_mod_cast h1
      have h1p := hasOrdGe_pow hdg_diff p
      have hu'z : HasOrdGe ((u₀ + s) * z) ((a : ℤ) - (m : ℤ)) := by
        have h := hasOrdGe_mul hu'_ge hz.1
        rwa [show (a : ℤ) + -(m : ℤ) = (a : ℤ) - (m : ℤ) by ring] at h
      have hmul := hasOrdGe_mul h1p (asNegNF_hasOrdGe p hu'z)
      apply hasOrdGe_mono _ hmul
      dsimp only [e]
      have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).two_le
      have hd2 : (2 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
      have ha1 : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
      have hab_z : (a : ℤ) + 1 ≤ (b : ℤ) := by exact_mod_cast hab
      have hsub1 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := Nat.cast_sub (by omega)
      have hsub2 : ((d - 2 : ℕ) : ℤ) = (d : ℤ) - 2 := Nat.cast_sub (by omega)
      push_cast
      rw [hsub1, hsub2]
      have hpos : (0 : ℤ) ≤ ((d : ℤ) - 2) * (a : ℤ) := by nlinarith
      have hmul2 : 2 * (((d : ℤ) - 2) * (a : ℤ) + (b : ℤ)) ≤
          (p : ℤ) * (((d : ℤ) - 2) * (a : ℤ) + (b : ℤ)) := by nlinarith
      nlinarith
    · -- `(g'(u₀))^p * asNegNF(s * z)`
      have hdg := evalFpPoly_deriv_hasOrdGe (by omega) hg (by omega) hu₀
      have hdgp := hasOrdGe_pow hdg p
      have hsz : HasOrdGe (s * z) ((b : ℤ) - (m : ℤ)) := by
        have h := hasOrdGe_mul hs_ge hz.1
        rwa [show (b : ℤ) + -(m : ℤ) = (b : ℤ) - (m : ℤ) by ring] at h
      have hmul := hasOrdGe_mul hdgp (asNegNF_hasOrdGe p hsz)
      apply hasOrdGe_mono _ hmul
      dsimp only [e]
      have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).two_le
      have hd2 : (2 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
      have ha1 : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
      have hsub1 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := Nat.cast_sub (by omega)
      push_cast
      rw [hsub1]
      have hda : (1 : ℤ) ≤ ((d : ℤ) - 1) * (a : ℤ) := by nlinarith
      nlinarith
  -- Combine Part 1 and Part 2!
  have hcomb : reducedOp p g z (u₀ + s) - reducedOp p g z u₀ =
      (evalFpPoly g (u₀ + s) - evalFpPoly g u₀) * z -
      ((evalFpPoly g.derivative (u₀ + s)) ^ p * asNegNF p ((u₀ + s) * z) -
       (evalFpPoly g.derivative u₀) ^ p * asNegNF p (u₀ * z)) := by
    unfold reducedOp; ring
  rw [hcomb]
  have hp1_z : HasOrdGe ((evalFpPoly g (u₀ + s) - evalFpPoly g u₀) * z) e := by
    have h := hasOrdGe_mul hpart1_ge hz.1
    dsimp only [e]; rwa [show (((d - 1) * a + b : ℕ) : ℤ) + -(m : ℤ) =
      (((d - 1) * a + b : ℕ) : ℤ) - (m : ℤ) by ring] at h
  refine ⟨hasOrdGe_sub hp1_z (hasOrdGe_mono (by omega) hpart2_ge), ?_⟩
  rw [HahnSeries.coeff_sub, hpart2_ge e (by omega), sub_zero]
  have hmul_c := hasOrdGe_coeff_mul_add hpart1_ge hz.1
  have he_eq : e = (((d - 1) * a + b : ℕ) : ℤ) + -(m : ℤ) := by dsimp only [e]; ring
  rw [he_eq, hmul_c, hpart1_c]
  ring

/-- The leading-power stratified cone `𝒞(p, d, m, lead) ⊆ K p` (closed modulo `wp(K)`). -/
def InStratifiedCone (p d m : ℕ) (lead : ZMod p) (α : K p) : Prop :=
  InWP p α ∨
  ∃ a : ℕ, 1 ≤ a ∧ d * a ≤ m ∧
    (∀ k : ℤ, k < ((d * a : ℕ) : ℤ) - (m : ℤ) → ¬ (p : ℤ) ∣ k → asRayInv p k α = 0) ∧
    (if ((d * a : ℕ) : ℤ) - (m : ℤ) = 0 then
       ∃ c : ZMod p, c ≠ 0 ∧ α.coeff 0 = c ^ d * lead
     else if ¬ (p : ℤ) ∣ (((d * a : ℕ) : ℤ) - (m : ℤ)) then
       ∃ c : ZMod p, c ≠ 0 ∧ asRayInv p (((d * a : ℕ) : ℤ) - (m : ℤ)) α = c ^ d * lead
     else True)

/-- **THEOREM 2 (FLAGSHIP N1(a) KILL THEOREM — Exact Stratified-Cone Classification on $R_{z^p}$):**
For EVERY prime $p$, EVERY polynomial $g \in \mathbb{F}_p[X]$ with lowest-degree term $c_d X^d$
($d \ge 2$, $p \nmid d$, $c_d \ne 0$), EVERY $m \ge 1$, and EVERY $z \in K_p$ of pole depth $m$
(`HasOrdEq z (-m)` with leading residue $c_0 = z_{-m} \ne 0$):
$$\bigl\{ [g(u) z^p] \in K_p / \wp(K_p) \;\big|\; u \in R_{z^p} \bigr\} \;=\; \mathcal{C}(p, d, m, c_d c_0).$$
In particular, the exact nonlinear AS image is **100% independent** of EVERY higher unit digit
$w \in 1 + \mathfrak{m}$ (killing Spoof 3 for **all** $r \ge 1$, all Spoof 4, and all leading-$1$
Spoof 2!) and **100% independent** of all higher polynomial terms $c_{d+1} X^{d+1} + \dots + c_D X^D$! -/
theorem Kp_nonlinear_Ry_image_exact (p d m : ℕ) [Fact p.Prime]
    (hd : 2 ≤ d) (hnd : ¬ p ∣ d)
    {g : Polynomial (ZMod p)} (hg_lo : ∀ j < d, g.coeff j = 0) (hg_d : g.coeff d ≠ 0)
    {z : K p} (hz : HasOrdEq z (-(m : ℤ))) (α : K p) :
    (∃ u ∈ Rker p (z ^ p), ASEq p (evalFpPoly g u * z ^ p) α) ↔
    InStratifiedCone p d m (g.coeff d * z.coeff (-(m : ℤ))) α := by
  have _ : CharP (K p) p :=
    charP_of_injective_ringHom (algebraMap (ZMod p) (K p)).injective p
  have hg0 : g.coeff 0 = 0 := hg_lo 0 (by omega)
  have hd_ne : (d : ZMod p) ≠ 0 := fun h => hnd ((ZMod.natCast_eq_zero_iff d p).mp h)
  constructor
  · -- (→) Forward direction: every `u ∈ Rker p (z^p)` lands inside `InStratifiedCone`!
    rintro ⟨u, hu, heq⟩
    obtain ⟨u₀, r, hsplit, _, hu₀, _, hrz, _, hr⟩ := Rker_Kp_structure p hz hu
    have hred := Kp_poly_Ry_asEq_reducedOp p hg0 hz hsplit hu₀ hrz hr
    have hα : ASEq p (reducedOp p g z u₀) α := asEq_trans p (asEq_symm p hred) heq
    -- Case split on whether `u₀` has order `a ≤ m / d` or `> m / d`!
    by_cases hhigh : HasOrdGe u₀ ((m / d + 1 : ℕ) : ℤ)
    · left
      have hlead := reducedOp_leading p hd hg_lo (a := m / d + 1) (Nat.succ_pos _) hz hhigh
      have hge1 : HasOrdGe (reducedOp p g z u₀) 1 := by
        apply hasOrdGe_mono _ hlead.1
        have hdm : m < d * (m / d + 1) := by
          have := Nat.lt_div_mul_add (a := m) (b := d) (by omega)
          nlinarith
        have hdm_z : (m : ℤ) < ((d * (m / d + 1) : ℕ) : ℤ) := by exact_mod_cast hdm
        linarith
      have hwp0 : InWP p (reducedOp p g z u₀) := inWP_of_hasOrdGe_one p hge1
      have h0α : ASEq p 0 α := asEq_trans p (asEq_symm p (by simpa [ASEq] using hwp0)) hα
      have hα0 : ASEq p α 0 := asEq_symm p h0α
      simpa [ASEq] using hα0
    · -- `u₀ ≠ 0` and `1 ≤ u₀.order ≤ m / d`!
      have hu₀_ne : u₀ ≠ 0 := fun h0 => hhigh (h0 ▸ hasOrdGe_zero _)
      have hord_ge1 : (1 : ℤ) ≤ u₀.order := (hasOrdGe_iff_order hu₀_ne 1).mp hu₀
      have hord_lt : u₀.order < ((m / d + 1 : ℕ) : ℤ) := by
        by_contra hge
        exact hhigh ((hasOrdGe_iff_order hu₀_ne _).mpr (not_lt.mp hge))
      let a : ℕ := u₀.order.toNat
      have ha_eq : (a : ℤ) = u₀.order := Int.toNat_of_nonneg (by omega)
      have ha1 : 1 ≤ a := by omega
      have hda_le : d * a ≤ m := by
        have ha_le : a ≤ m / d := by omega
        exact (Nat.mul_le_mul_left d ha_le).trans (Nat.mul_div_le m d)
      have hu₀_a : HasOrdGe u₀ (a : ℤ) := (hasOrdGe_iff_order hu₀_ne _).mpr ha_eq.le
      have hc_ne : u₀.coeff (a : ℤ) ≠ 0 := by rw [ha_eq]; exact coeff_order_ne_zero hu₀_ne
      obtain ⟨hred_ge, hred_c⟩ := reducedOp_leading p hd hg_lo ha1 hz hu₀_a
      obtain ⟨hinv0, hinvR⟩ := (asEq_iff_invariants_eq p _ _).mp hα
      right
      refine ⟨a, ha1, hda_le, ?_, ?_⟩
      · intro k hk hnd_k
        rw [← hinvR k (by omega) hnd_k]
        unfold asRayInv
        apply Finset.sum_eq_zero
        intro e _
        have hpe : (1 : ℤ) ≤ (p : ℤ) ^ e := by
          have : 1 ≤ p ^ e := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
          exact_mod_cast this
        have hmul : (p : ℤ) ^ e * k ≤ 1 * k := mul_le_mul_of_nonpos_right hpe (by omega)
        exact hred_ge _ (by linarith)
      · split_ifs with h0 hnd_top
        · refine ⟨u₀.coeff (a : ℤ), hc_ne, ?_⟩
          rw [← hinv0, ← h0, hred_c]; ring
        · refine ⟨u₀.coeff (a : ℤ), hc_ne, ?_⟩
          have htop_neg : ((d * a : ℕ) : ℤ) - (m : ℤ) < 0 := by omega
          rw [← hinvR _ htop_neg hnd_top]
          -- Show `asRayInv p (d*a - m) (reducedOp p g z u₀) = (reducedOp p g z u₀).coeff (d*a - m)`!
          unfold asRayInv
          rw [Finset.sum_eq_single 0]
          · simp only [pow_zero, one_mul, hred_c]; ring
          · intro e _ he0
            have hpe : (2 : ℤ) ≤ (p : ℤ) ^ e := by
              have h1 : p ^ 1 ≤ p ^ e := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
              have h2 : 2 ≤ p ^ e := le_trans (Fact.out : p.Prime).two_le (by simpa using h1)
              exact_mod_cast h2
            have hlt : (p : ℤ) ^ e * (((d * a : ℕ) : ℤ) - (m : ℤ)) < ((d * a : ℕ) : ℤ) - (m : ℤ) := by
              nlinarith
            exact hred_ge _ hlt
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · -- (←) Converse direction: build explicit `u ∈ Rker p (z^p)` via lower-triangular solve!
    rintro (hwp | ⟨a, ha1, hda_le, hvanish, htop⟩)
    · refine ⟨0, ⟨hasOrdGe_zero 1, by simpa using inWP_zero p⟩, ?_⟩
      have hev0 : evalFpPoly g (0 : K p) = 0 := by
        rw [evalFpPoly_eq_sum]
        apply Finset.sum_eq_zero
        intro j hj
        have hj0 : j ≠ 0 := fun h => Polynomial.mem_support_iff.mp hj (h ▸ hg0)
        rw [zero_pow hj0, mul_zero]
      rw [hev0, zero_mul]
      have hα0 : ASEq p α 0 := by simpa [ASEq] using hwp
      exact asEq_symm p hα0
    · -- Construct target series `T` with `ASEq p T α`, `HasOrdGe T (d*a - m)`, and `T.coeff (d*a - m) = c^d * g_d * c₀`!
      let e₀ : ℤ := ((d * a : ℕ) : ℤ) - (m : ℤ)
      have he₀_le0 : e₀ ≤ 0 := by dsimp only [e₀]; omega
      have hT_ex : ∃ (c : ZMod p) (T : K p), c ≠ 0 ∧ ASEq p T α ∧ HasOrdGe T e₀ ∧
          T.coeff e₀ = g.coeff d * c ^ d * z.coeff (-(m : ℤ)) := by
        by_cases h0 : e₀ = 0
        · rw [ite_eq_left_iff.mpr (fun h => absurd h0 h)] at htop
          obtain ⟨c, hc_ne, hc_eq⟩ := htop
          refine ⟨c, HahnSeries.single (0 : ℤ) (α.coeff 0), hc_ne, ?_, ?_, ?_⟩
          · have hnf := asEq_asNormalForm p α
            unfold asNormalForm at hnf
            have hsum0 : ∑ k ∈ (Finset.Ico α.order 0).filter (fun k => ¬ (p : ℤ) ∣ k),
                (HahnSeries.single k (asRayInv p k α) : K p) = 0 := by
              apply Finset.sum_eq_zero
              intro k hk
              have hkf := Finset.mem_filter.mp hk
              have hk0 : k < 0 := (Finset.mem_Ico.mp hkf.1).2
              rw [hvanish k (by omega) hkf.2, map_zero]
            rw [hsum0, add_zero] at hnf
            exact asEq_symm p hnf
          · rw [h0]; exact hasOrdGe_single 0 _
          · rw [h0]; simp [hc_eq]; ring
        · rw [ite_eq_right_iff.mpr (fun h => absurd h h0)] at htop
          by_cases hnd_e₀ : ¬ (p : ℤ) ∣ e₀
          · rw [ite_eq_left_iff.mpr (fun h => absurd hnd_e₀ h)] at htop
            obtain ⟨c, hc_ne, hc_eq⟩ := htop
            refine ⟨c, asNormalForm p α, hc_ne, asEq_symm p (asEq_asNormalForm p α), ?_, ?_⟩
            · intro i hi
              unfold asNormalForm
              rw [HahnSeries.coeff_add, HahnSeries.coeff_single, ite_eq_right (by omega), zero_add]
              change (asNegNF p α).coeff i = 0
              rw [asNegNF_coeff]
              split_ifs with hc
              · exact hvanish i hi hc.2
              · rfl
            · unfold asNormalForm
              rw [HahnSeries.coeff_add, HahnSeries.coeff_single, ite_eq_right h0, zero_add]
              change (asNegNF p α).coeff e₀ = _
              rw [asNegNF_coeff, ite_eq_left ⟨by omega, hnd_e₀⟩, hc_eq]
              ring
          · -- `e₀ < 0` and `(p : ℤ) ∣ e₀`: take `c = 1` and shift `asNormalForm p α` by `wp(single (e₀ / p) lead)`!
            have hd_e₀ : (p : ℤ) ∣ e₀ := not_not.mp hnd_e₀
            let lead : ZMod p := g.coeff d * z.coeff (-(m : ℤ))
            let q : ℤ := e₀ / (p : ℤ)
            have hp : (0 : ℤ) < (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
            have hpq : (p : ℤ) * q = e₀ := Int.mul_ediv_cancel' hd_e₀
            have he₀_lt_q : e₀ < q := by
              have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).two_le
              have he₀_neg : e₀ < 0 := lt_of_le_of_ne he₀_le0 h0
              nlinarith
            let shift : K p := HahnSeries.single e₀ lead - HahnSeries.single q lead
            have hshift_wp : InWP p shift := by
              refine ⟨HahnSeries.single q lead, ?_⟩
              unfold wp
              rw [HahnSeries.single_pow, nsmul_eq_mul, ZMod.pow_card, hpq]
            let T : K p := asNormalForm p α + shift
            refine ⟨1, T, one_ne_zero, ?_, ?_, ?_⟩
            · have h1 : ASEq p T (asNormalForm p α) := by
                dsimp only [T]; rw [ASEq, add_sub_cancel_left]; exact hshift_wp
              exact asEq_trans p h1 (asEq_symm p (asEq_asNormalForm p α))
            · intro i hi
              dsimp only [T, shift]
              rw [HahnSeries.coeff_add, HahnSeries.coeff_sub, HahnSeries.coeff_single,
                HahnSeries.coeff_single]
              have hnf0 : (asNormalForm p α).coeff i = 0 := by
                unfold asNormalForm
                rw [HahnSeries.coeff_add, HahnSeries.coeff_single, ite_eq_right (by omega), zero_add]
                change (asNegNF p α).coeff i = 0
                rw [asNegNF_coeff]
                split_ifs with hc
                · exact hvanish i hi hc.2
                · rfl
              rw [hnf0]; simp [show i ≠ e₀ by omega, show i ≠ q by omega]
            · dsimp only [T, shift]
              rw [HahnSeries.coeff_add, HahnSeries.coeff_sub, HahnSeries.coeff_single,
                HahnSeries.coeff_single]
              have hnf_e0 : (asNormalForm p α).coeff e₀ = 0 := by
                unfold asNormalForm
                rw [HahnSeries.coeff_add, HahnSeries.coeff_single, ite_eq_right h0, zero_add]
                change (asNegNF p α).coeff e₀ = 0
                rw [asNegNF_coeff, ite_eq_right (fun h => h.2 hd_e₀)]
              rw [hnf_e0]; simp [show e₀ ≠ q by omega, lead]
      obtain ⟨c, T, hc_ne, hT_asEq, hT_ge, hT_c⟩ := hT_ex
      -- Lower-triangular induction on `N : ℕ`!
      have hsolve : ∀ N : ℕ, ∃ u₀ : K p, HasOrdGe u₀ (a : ℤ) ∧ u₀.coeff (a : ℤ) = c ∧
          HasOrdGe (reducedOp p g z u₀ - T) (e₀ + (N : ℤ) + 1) := by
        intro N
        induction N with
        | zero =>
          refine ⟨HahnSeries.single (a : ℤ) c, hasOrdGe_single _ _, by simp, ?_⟩
          obtain ⟨hge, hc⟩ := reducedOp_leading p hd hg_lo ha1 hz (hasOrdGe_single (a : ℤ) c)
          intro i hi
          rw [HahnSeries.coeff_sub]
          by_cases hie : i = e₀
          · subst hie
            simp only [HahnSeries.coeff_single, ↓reduceIte] at hc
            rw [hc, hT_c, sub_self]
          · rw [hge i (by omega), hT_ge i (by omega), sub_self]
        | succ N ih =>
          obtain ⟨u₀, hu₀_ge, hu₀_c, hdiff_ge⟩ := ih
          let b : ℕ := a + N + 1
          let diag : ZMod p := (d : ZMod p) * g.coeff d * c ^ (d - 1) * z.coeff (-(m : ℤ))
          have hdiag_ne : diag ≠ 0 :=
            mul_ne_zero (mul_ne_zero (mul_ne_zero hd_ne hg_d) (pow_ne_zero _ hc_ne)) hz.2
          let x : ZMod p := -diag⁻¹ * (reducedOp p g z u₀ - T).coeff (e₀ + (N : ℤ) + 1)
          let u₀' : K p := u₀ + HahnSeries.single (b : ℤ) x
          obtain ⟨hpert_ge, hpert_c⟩ :=
            reducedOp_add_single p hd hg_lo ha1 (show a < b by omega) hz hu₀_ge x
          have he_match : (((d - 1) * a + b : ℕ) : ℤ) - (m : ℤ) = e₀ + (N : ℤ) + 1 := by
            dsimp only [e₀, b]
            have h1 : (d - 1) * a + (a + N + 1) = d * a + N + 1 := by
              have : (d - 1) * a + a = d * a := by
                rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
              omega
            rw [h1]; push_cast; ring
          rw [he_match] at hpert_ge hpert_c
          rw [hu₀_c] at hpert_c
          refine ⟨u₀', hasOrdGe_add hu₀_ge (hasOrdGe_mono (by omega) (hasOrdGe_single _ _)), ?_, ?_⟩
          · dsimp only [u₀']; rw [HahnSeries.coeff_add, HahnSeries.coeff_single]
            simp [show (a : ℤ) ≠ (b : ℤ) by omega, hu₀_c]
          · intro i hi
            have hrew : reducedOp p g z u₀' - T =
                (reducedOp p g z u₀' - reducedOp p g z u₀) + (reducedOp p g z u₀ - T) := by ring
            rw [hrew, HahnSeries.coeff_add]
            by_cases hie : i = e₀ + (N : ℤ) + 1
            · subst hie
              rw [hpert_c]
              change diag * x + (reducedOp p g z u₀ - T).coeff (e₀ + (N : ℤ) + 1) = 0
              dsimp only [x]
              rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ hdiag_ne, one_mul, neg_add_cancel]
            · rw [hpert_ge i (by omega), hdiff_ge i (by omega), add_zero]
      -- Instantiate at `N := m - d * a` so `e₀ + N + 1 = 1`!
      obtain ⟨u₀, hu₀_ge, _, hdiff1⟩ := hsolve (m - d * a)
      have he1 : e₀ + ((m - d * a : ℕ) : ℤ) + 1 = 1 := by
        dsimp only [e₀]; rw [Nat.cast_sub hda_le]; ring
      rw [he1] at hdiff1
      -- Adjust `u₀` at exponent `m` so `(u₀_fin * z).coeff 0 = 0`, preserving `reducedOp` mod `𝔪`!
      have ha_lt_m : a < m := by nlinarith
      let xm : ZMod p := -(z.coeff (-(m : ℤ)))⁻¹ * (u₀ * z).coeff 0
      let u₀_fin : K p := u₀ + HahnSeries.single (m : ℤ) xm
      have hu₀_fin_ge : HasOrdGe u₀_fin 1 :=
        hasOrdGe_add (hasOrdGe_mono (by exact_mod_cast ha1) hu₀_ge)
          (hasOrdGe_mono (by omega) (hasOrdGe_single _ _))
      have hfin_c0 : (u₀_fin * z).coeff 0 = 0 := by
        dsimp only [u₀_fin]
        rw [add_mul, HahnSeries.coeff_add]
        have hmul := hasOrdGe_coeff_mul_add (hasOrdGe_single (m : ℤ) xm) hz.1
        rw [add_neg_cancel, HahnSeries.coeff_single, ite_eq_left rfl] at hmul
        rw [hmul]
        dsimp only [xm]
        rw [neg_mul, mul_comm _ (z.coeff _), mul_neg, ← mul_assoc, mul_inv_cancel₀ hz.2, one_mul]
        ring
      have hpert_m := (reducedOp_add_single p hd hg_lo ha1 ha_lt_m hz hu₀_ge xm).1
      have hpert_m1 : HasOrdGe (reducedOp p g z u₀_fin - reducedOp p g z u₀) 1 := by
        apply hasOrdGe_mono _ hpert_m
        have h1 : 1 ≤ (d - 1) * a := Nat.mul_pos (by omega) ha1
        have h2 : (m : ℤ) + 1 ≤ (((d - 1) * a + m : ℕ) : ℤ) := by push_cast; omega
        linarith
      have hfin_asEq : ASEq p (reducedOp p g z u₀_fin) α :=
        asEq_trans p (asEq_trans p (asEq_of_hasOrdGe_one p hpert_m1) (asEq_of_hasOrdGe_one p hdiff1))
          hT_asEq
      obtain ⟨hu_in, hrz_eq, hr_ge⟩ := Rker_Kp_mk p hz hu₀_fin_ge hfin_c0
      refine ⟨u₀_fin ^ p + (-(asNegNF p (u₀_fin * z)) * (z ^ p)⁻¹), hu_in, ?_⟩
      have hred_fin := Kp_poly_Ry_asEq_reducedOp p hg0 hz rfl hu₀_fin_ge
        (by rw [hrz_eq, neg_add_cancel]; exact hasOrdGe_zero 1) hr_ge
      exact asEq_trans p hred_fin hfin_asEq

/-- **Corollary 2A (Complete $K^p$-Unit Twist Invariance on $R_{z^p}$ — EVEN $D = p$!):**
For ANY two $K^p$ poles $y_1 = z_1^p, y_2 = z_2^p$ of the same depth $p m$ and same leading
residue (`z₁.coeff (-m) = z₂.coeff (-m)` — in particular, $y_2 = w^p y_1$ for **EVERY** principal
unit $w \in 1 + \mathfrak{m}$, covering ALL Spoof 3 for every $r \ge 1$, ALL Spoof 4, and ALL
leading-1 Spoof 2!), the exact nonlinear image `{ [g(u) * y] | u ∈ R_y }` is **LITERALLY IDENTICAL**! -/
theorem Kp_nonlinear_Ry_unit_invariant (p d m : ℕ) [Fact p.Prime]
    (hd : 2 ≤ d) (hnd : ¬ p ∣ d)
    {g : Polynomial (ZMod p)} (hg_lo : ∀ j < d, g.coeff j = 0) (hg_d : g.coeff d ≠ 0)
    {z₁ z₂ : K p} (hz₁ : HasOrdEq z₁ (-(m : ℤ))) (hz₂ : HasOrdEq z₂ (-(m : ℤ)))
    (hlead : z₁.coeff (-(m : ℤ)) = z₂.coeff (-(m : ℤ))) (α : K p) :
    (∃ u ∈ Rker p (z₁ ^ p), ASEq p (evalFpPoly g u * z₁ ^ p) α) ↔
    (∃ u ∈ Rker p (z₂ ^ p), ASEq p (evalFpPoly g u * z₂ ^ p) α) := by
  rw [Kp_nonlinear_Ry_image_exact p d m hd hnd hg_lo hg_d hz₁,
    Kp_nonlinear_Ry_image_exact p d m hd hnd hg_lo hg_d hz₂, hlead]

/-- **Corollary 2B (Higher-Degree & Frobenius Terms Completely Erased):**
Adding arbitrary higher terms `∑_{j > d} c_j u^j` (including `u^p`) to `c_d u^d` leaves the
exact nonlinear AS image `{ [g(u) * z^p] | u ∈ R_{z^p} }` **100% unchanged**! -/
theorem Kp_nonlinear_Ry_higher_terms_irrelevant (p d m : ℕ) [Fact p.Prime]
    (hd : 2 ≤ d) (hnd : ¬ p ∣ d)
    {g₁ g₂ : Polynomial (ZMod p)}
    (hg₁_lo : ∀ j < d, g₁.coeff j = 0) (hg₂_lo : ∀ j < d, g₂.coeff j = 0)
    (hlead : g₁.coeff d = g₂.coeff d) (hg_d : g₁.coeff d ≠ 0)
    {z : K p} (hz : HasOrdEq z (-(m : ℤ))) (α : K p) :
    (∃ u ∈ Rker p (z ^ p), ASEq p (evalFpPoly g₁ u * z ^ p) α) ↔
    (∃ u ∈ Rker p (z ^ p), ASEq p (evalFpPoly g₂ u * z ^ p) α) := by
  rw [Kp_nonlinear_Ry_image_exact p d m hd hnd hg₁_lo hg_d hz,
    Kp_nonlinear_Ry_image_exact p d m hd hnd hg₂_lo (hlead ▸ hg_d) hz, hlead]

/-- **Corollary 2C (Period-$p$ Collapse to Full Affine Ray Box):**
Whenever $p \mid (m - d)$ and $d < m$, the stratified cone collapses to the **ENTIRE** linear ray
box `∀ k < d - m, ¬ p ∣ k → asRayInv p k α = 0` (100% affine, zero nonlinear obstruction)! -/
theorem Kp_nonlinear_Ry_affine_of_dvd (p d m : ℕ) [Fact p.Prime]
    (hd : 2 ≤ d) (hnd : ¬ p ∣ d) (hdm : d < m) (hdvd : p ∣ (m - d))
    {g : Polynomial (ZMod p)} (hg_lo : ∀ j < d, g.coeff j = 0) (hg_d : g.coeff d ≠ 0)
    {z : K p} (hz : HasOrdEq z (-(m : ℤ))) (α : K p) :
    (∃ u ∈ Rker p (z ^ p), ASEq p (evalFpPoly g u * z ^ p) α) ↔
    (∀ k : ℤ, k < (d : ℤ) - (m : ℤ) → ¬ (p : ℤ) ∣ k → asRayInv p k α = 0) := by
  rw [Kp_nonlinear_Ry_image_exact p d m hd hnd hg_lo hg_d hz]
  constructor
  · rintro (hwp | ⟨a, ha1, _, hvanish, _⟩) k hk hnd_k
    · exact ((inWP_iff_invariants_zero p α).mp hwp).2 k (by omega) hnd_k
    · apply hvanish k _ hnd_k
      have : (d : ℤ) ≤ ((d * a : ℕ) : ℤ) := by exact_mod_cast Nat.le_mul_of_pos_right d ha1
      linarith
  · intro hall
    right
    refine ⟨1, le_rfl, by omega, by simpa using hall, ?_⟩
    have hneg : (d : ℤ) - (m : ℤ) ≠ 0 := by omega
    have hdiv : (p : ℤ) ∣ ((d : ℤ) - (m : ℤ)) := by
      have heq : (d : ℤ) - (m : ℤ) = -((m - d : ℕ) : ℤ) := by
        rw [Nat.cast_sub hdm.le]; ring
      rw [heq, dvd_neg]; exact_mod_cast hdvd
    simp [hneg, hdiv]

/-- **Corollary 2D (Explicit Spoof 3 Collapse on $R_y$ for ALL $r \ge 1$!):**
For ANY $n \ge 1$, ANY $r \ge 1$, and ANY $c \in \mathbb{F}_p$, Spoof 3
$y_2 = (1 + c t^{p^r}) t^{-p^n}$ has the **LITERAL IDENTICAL** nonlinear image `{ [g(u) y] | u ∈ R_y }`
as $y_1 = t^{-p^n}$! -/
theorem spoof3_Ry_exact_collapse (p d n r : ℕ) [Fact p.Prime]
    (hd : 2 ≤ d) (hnd : ¬ p ∣ d) (hn : 1 ≤ n) (hr : 1 ≤ r) (c : ZMod p)
    {g : Polynomial (ZMod p)} (hg_lo : ∀ j < d, g.coeff j = 0) (hg_d : g.coeff d ≠ 0) (α : K p) :
    let y₁ : K p := tPow p (-(p ^ n : ℤ))
    let y₂ : K p := (1 + HahnSeries.single (p ^ r : ℤ) c) * tPow p (-(p ^ n : ℤ))
    (∃ u ∈ Rker p y₁, ASEq p (evalFpPoly g u * y₁) α) ↔
    (∃ u ∈ Rker p y₂, ASEq p (evalFpPoly g u * y₂) α) := by
  have _ : CharP (K p) p :=
    charP_of_injective_ringHom (algebraMap (ZMod p) (K p)).injective p
  intro y₁ y₂
  let m : ℕ := p ^ (n - 1)
  let z₁ : K p := tPow p (-(m : ℤ))
  let z₂ : K p := (1 + HahnSeries.single (p ^ (r - 1) : ℤ) c) * tPow p (-(m : ℤ))
  have hy₁_eq : y₁ = z₁ ^ p := by
    dsimp only [y₁, z₁, m]
    rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul]
    congr 1
    have hpow : ((p * p ^ (n - 1) : ℕ) : ℤ) = ((p ^ n : ℕ) : ℤ) := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    push_cast at hpow ⊢; linarith
  have hy₂_eq : y₂ = z₂ ^ p := by
    dsimp only [y₂, z₂, m]
    rw [mul_pow, add_pow_char, one_pow, HahnSeries.single_pow, HahnSeries.single_pow,
      ZMod.pow_card, one_pow, nsmul_eq_mul, nsmul_eq_mul]
    congr 2
    · have hpow : ((p * p ^ (r - 1) : ℕ) : ℤ) = ((p ^ r : ℕ) : ℤ) := by
        rw [← pow_succ', Nat.sub_add_cancel hr]
      push_cast at hpow
      exact congrArg (fun e => (HahnSeries.single e c : K p)) hpow.symm
    · have hpow : ((p * p ^ (n - 1) : ℕ) : ℤ) = ((p ^ n : ℕ) : ℤ) := by
        rw [← pow_succ', Nat.sub_add_cancel hn]
      push_cast at hpow ⊢; linarith
  have hz₁ : HasOrdEq z₁ (-(m : ℤ)) := hasOrdEq_single _ one_ne_zero
  have hw_u : IsPrincipalUnit (1 + HahnSeries.single (p ^ (r - 1) : ℤ) c) 1 := by
    unfold IsPrincipalUnit
    rw [add_sub_cancel_left]
    apply hasOrdGe_mono _ (hasOrdGe_single _ _)
    have : 1 ≤ p ^ (r - 1) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    exact_mod_cast this
  have hz₂ : HasOrdEq z₂ (-(m : ℤ)) := by
    have h := hasOrdEq_mul (isPrincipalUnit_hasOrdEq_zero le_rfl hw_u) hz₁
    simpa [z₂] using h
  have hlead : z₁.coeff (-(m : ℤ)) = z₂.coeff (-(m : ℤ)) := by
    dsimp only [z₂]
    have h := hasOrdGe_coeff_mul_add (isPrincipalUnit_hasOrdEq_zero le_rfl hw_u).1 hz₁.1
    rw [zero_add] at h
    have hw0 : (1 + HahnSeries.single (p ^ (r - 1) : ℤ) c : K p).coeff 0 = 1 := by
      rw [HahnSeries.coeff_add, HahnSeries.coeff_single]
      have hpos : (0 : ℤ) ≠ (p ^ (r - 1) : ℤ) := by
        have h1 : (1 : ℤ) ≤ ((p ^ (r - 1) : ℕ) : ℤ) := by
          exact_mod_cast Nat.one_le_pow (r - 1) p (Fact.out : p.Prime).pos
        push_cast at h1; omega
      change (HahnSeries.single (0 : ℤ) (1 : ZMod p)).coeff 0 + _ = 1
      simp [hpos]
    rw [h, hw0, one_mul]
  rw [hy₁_eq, hy₂_eq]
  exact Kp_nonlinear_Ry_unit_invariant p d m hd hnd hg_lo hg_d hz₁ hz₂ hlead α

/-- **Corollary 2E (Explicit Spoof 4 Collapse on $R_y$ for ALL $n \ge 1$!):**
For ANY $n \ge 1$, Spoof 4 $y_2 = (t^{-p} + t^{-1})^{p^n}$ has the **LITERAL IDENTICAL** nonlinear
image `{ [g(u) y] | u ∈ R_y }` as $y_1 = t^{-p^{n+1}}$! -/
theorem spoof4_Ry_exact_collapse (p d n : ℕ) [Fact p.Prime]
    (hd : 2 ≤ d) (hnd : ¬ p ∣ d) (hn : 1 ≤ n)
    {g : Polynomial (ZMod p)} (hg_lo : ∀ j < d, g.coeff j = 0) (hg_d : g.coeff d ≠ 0) (α : K p) :
    let y₁ : K p := tPow p (-(p ^ (n + 1) : ℤ))
    let y₂ : K p := (tPow p (-(p : ℤ)) + tPow p (-1)) ^ (p ^ n)
    (∃ u ∈ Rker p y₁, ASEq p (evalFpPoly g u * y₁) α) ↔
    (∃ u ∈ Rker p y₂, ASEq p (evalFpPoly g u * y₂) α) := by
  have _ : CharP (K p) p :=
    charP_of_injective_ringHom (algebraMap (ZMod p) (K p)).injective p
  intro y₁ y₂
  let m : ℕ := p ^ n
  let z₁ : K p := tPow p (-(m : ℤ))
  let z₂ : K p := (tPow p (-(p : ℤ)) + tPow p (-1)) ^ (p ^ (n - 1))
  have hy₁_eq : y₁ = z₁ ^ p := by
    dsimp only [y₁, z₁, m]
    rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul]
    congr 1; rw [pow_succ']; push_cast; ring
  have hy₂_eq : y₂ = z₂ ^ p := by
    dsimp only [y₂, z₂]
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hn]
  have hz₂_exp : z₂ = tPow p (-(m : ℤ)) + tPow p (-(p ^ (n - 1) : ℤ)) := by
    dsimp only [z₂, m]
    have hiter : ∀ (a b : K p) (e : ℕ), (a + b) ^ (p ^ e) = a ^ (p ^ e) + b ^ (p ^ e) := by
      intro a b e
      induction e with
      | zero => simp
      | succ e ih => rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_mul, ← pow_succ]
    rw [hiter, HahnSeries.single_pow, HahnSeries.single_pow, one_pow, nsmul_eq_mul, nsmul_eq_mul]
    congr 1
    · congr 1
      have hpow : p ^ (n - 1) * p = p ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
      rw [← hpow]; push_cast; ring
    · congr 1; push_cast; ring
  have hz₁ : HasOrdEq z₁ (-(m : ℤ)) := hasOrdEq_single _ one_ne_zero
  have hlt_exp : -(m : ℤ) < -(p ^ (n - 1) : ℤ) := by
    dsimp only [m]
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hpos : 1 ≤ p ^ (n - 1) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have hlt : p ^ (n - 1) < p ^ n := by
      have : p ^ n = p ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
      nlinarith
    have : ((p ^ (n - 1) : ℕ) : ℤ) < ((p ^ n : ℕ) : ℤ) := by exact_mod_cast hlt
    push_cast at this ⊢; linarith
  have hz₂ : HasOrdEq z₂ (-(m : ℤ)) := by
    rw [hz₂_exp]
    refine ⟨hasOrdGe_add (hasOrdGe_single _ _) (hasOrdGe_mono hlt_exp.le (hasOrdGe_single _ _)), ?_⟩
    rw [HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_single]
    simp [show -(m : ℤ) ≠ -(p ^ (n - 1) : ℤ) by omega]
  have hlead : z₁.coeff (-(m : ℤ)) = z₂.coeff (-(m : ℤ)) := by
    rw [hz₂_exp]
    dsimp only [z₁]
    rw [HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_single]
    simp [show -(m : ℤ) ≠ -(p ^ (n - 1) : ℤ) by omega]
  rw [hy₁_eq, hy₂_eq]
  exact Kp_nonlinear_Ry_unit_invariant p d m hd hnd hg_lo hg_d hz₁ hz₂ hlead α

end StratifiedCone

/-! ### Section 5: Theorem 3 — Exact Bilinear Pairing Surjectivity on $R_{z^p} \times R_{z^p}$ -/

section BilinearPairing

/-- Reduced bilinear operator governing `u * v * z^p` on `R_{z^p} × R_{z^p}`. -/
def bilinOp (p : ℕ) (z u₀ v₀ : K p) : K p :=
  u₀ * v₀ * z - u₀ ^ p * asNegNF p (v₀ * z) - v₀ ^ p * asNegNF p (u₀ * z)

theorem Kp_bilinear_asEq_bilinOp (p : ℕ) [Fact p.Prime] {m : ℕ}
    {z u u₀ ru v v₀ rv : K p} (hz : HasOrdEq z (-(m : ℤ)))
    (hu_sp : u = u₀ ^ p + ru) (hv_sp : v = v₀ ^ p + rv)
    (hu₀ : HasOrdGe u₀ 1) (hv₀ : HasOrdGe v₀ 1)
    (hru_z : HasOrdGe (ru * z ^ p + asNegNF p (u₀ * z)) 1)
    (hrv_z : HasOrdGe (rv * z ^ p + asNegNF p (v₀ * z)) 1)
    (hru : HasOrdGe ru (((p - 1) * m + 1 : ℕ) : ℤ))
    (hrv : HasOrdGe rv (((p - 1) * m + 1 : ℕ) : ℤ)) :
    ASEq p (u * v * z ^ p) (bilinOp p z u₀ v₀) := by
  have _ : CharP (K p) p :=
    charP_of_injective_ringHom (algebraMap (ZMod p) (K p)).injective p
  have hzp : HasOrdGe (z ^ p) (-((p * m : ℕ) : ℤ)) := by
    have h := hasOrdGe_pow hz.1 p; simpa [mul_neg, Nat.cast_mul] using h
  have hexp : u * v * z ^ p =
      (u₀ * v₀ * z) ^ p + u₀ ^ p * (rv * z ^ p) + v₀ ^ p * (ru * z ^ p) + ru * rv * z ^ p := by
    rw [hu_sp, hv_sp]; ring
  rw [hexp]
  have htail : HasOrdGe (ru * rv * z ^ p) 1 := by
    have hmul := hasOrdGe_mul (hasOrdGe_mul hru hrv) hzp
    apply hasOrdGe_mono _ hmul
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hsub : (p - 1) * m + (p - 1) * m ≥ p * m := by
      have h1 : p ≤ (p - 1) + (p - 1) := by omega
      calc p * m ≤ ((p - 1) + (p - 1)) * m := Nat.mul_le_mul_right m h1
        _ = (p - 1) * m + (p - 1) * m := add_mul _ _ _
    have hsub_z : (((p - 1) * m + (p - 1) * m : ℕ) : ℤ) ≥ ((p * m : ℕ) : ℤ) := by
      exact_mod_cast hsub
    push_cast at hsub_z ⊢; linarith
  have h1 : ASEq p ((u₀ * v₀ * z) ^ p + u₀ ^ p * (rv * z ^ p) + v₀ ^ p * (ru * z ^ p) + ru * rv * z ^ p)
      (u₀ * v₀ * z + u₀ ^ p * (rv * z ^ p) + v₀ ^ p * (ru * z ^ p)) := by
    have hA : ASEq p ((u₀ * v₀ * z) ^ p) (u₀ * v₀ * z) := asEq_pow_p p _
    have hB : ASEq p (ru * rv * z ^ p) 0 := asEq_of_hasOrdGe_one p (by simpa using htail)
    simpa using asEq_add p (asEq_add p (asEq_add p hA (asEq_refl p _)) (asEq_refl p _)) hB
  have h2 : ASEq p (u₀ * v₀ * z + u₀ ^ p * (rv * z ^ p) + v₀ ^ p * (ru * z ^ p)) (bilinOp p z u₀ v₀) := by
    apply asEq_of_hasOrdGe_one p
    unfold bilinOp
    have hdiff : (u₀ * v₀ * z + u₀ ^ p * (rv * z ^ p) + v₀ ^ p * (ru * z ^ p)) -
        (u₀ * v₀ * z - u₀ ^ p * asNegNF p (v₀ * z) - v₀ ^ p * asNegNF p (u₀ * z)) =
        u₀ ^ p * (rv * z ^ p + asNegNF p (v₀ * z)) +
        v₀ ^ p * (ru * z ^ p + asNegNF p (u₀ * z)) := by ring
    rw [hdiff]
    have hup : HasOrdGe (u₀ ^ p) 0 := hasOrdGe_mono (by positivity) (hasOrdGe_pow hu₀ p)
    have hvp : HasOrdGe (v₀ ^ p) 0 := hasOrdGe_mono (by positivity) (hasOrdGe_pow hv₀ p)
    exact hasOrdGe_add (by simpa using hasOrdGe_mul hup hrv_z) (by simpa using hasOrdGe_mul hvp hru_z)
  exact asEq_trans p h1 h2

/-- **THEOREM 3 (Exact Bilinear Pairing Surjectivity on $R_{z^p} \times R_{z^p}$):**
For EVERY prime $p$ (including $p = 2$!), EVERY $m \ge 2$, and EVERY $z \in K_p$ of pole depth $m$
(`HasOrdEq z (-m)`), the bilinear pairing `(u, v) ∈ R_{z^p} × R_{z^p} ↦ [u * v * z^p]` hits
**EXACTLY** the full linear ray box `{ α | ∀ k < 2 - m, ¬ p ∣ k → asRayInv p k α = 0 }`,
completely independent of both the unit part AND the leading residue of $z$! -/
theorem Kp_bilinear_Ry_surjective (p m : ℕ) [Fact p.Prime] (hm : 2 ≤ m)
    {z : K p} (hz : HasOrdEq z (-(m : ℤ))) (α : K p) :
    (∃ u ∈ Rker p (z ^ p), ∃ v ∈ Rker p (z ^ p), ASEq p (u * v * z ^ p) α) ↔
    (∀ k : ℤ, k < 2 - (m : ℤ) → ¬ (p : ℤ) ∣ k → asRayInv p k α = 0) := by
  have _ : CharP (K p) p :=
    charP_of_injective_ringHom (algebraMap (ZMod p) (K p)).injective p
  constructor
  · rintro ⟨u, hu, v, hv, heq⟩ k hk hnd_k
    obtain ⟨u₀, ru, hu_sp, _, hu₀, _, hru_z, _, hru⟩ := Rker_Kp_structure p hz hu
    obtain ⟨v₀, rv, hv_sp, _, hv₀, _, hrv_z, _, hrv⟩ := Rker_Kp_structure p hz hv
    have hred := Kp_bilinear_asEq_bilinOp p hz hu_sp hv_sp hu₀ hv₀ hru_z hrv_z hru hrv
    have hα : ASEq p (bilinOp p z u₀ v₀) α := asEq_trans p (asEq_symm p hred) heq
    have hbilin_ge : HasOrdGe (bilinOp p z u₀ v₀) (2 - (m : ℤ)) := by
      unfold bilinOp
      have h1 : HasOrdGe (u₀ * v₀ * z) (2 - (m : ℤ)) := by
        have h := hasOrdGe_mul (hasOrdGe_mul hu₀ hv₀) hz.1
        rwa [show (1 : ℤ) + 1 + -(m : ℤ) = 2 - (m : ℤ) by ring] at h
      have hup : HasOrdGe (u₀ ^ p) (p : ℤ) := by simpa using hasOrdGe_pow hu₀ p
      have hvp : HasOrdGe (v₀ ^ p) (p : ℤ) := by simpa using hasOrdGe_pow hv₀ p
      have h2 : HasOrdGe (u₀ ^ p * asNegNF p (v₀ * z)) (2 - (m : ℤ)) := by
        have hvz : HasOrdGe (v₀ * z) (1 - (m : ℤ)) := by
          have h := hasOrdGe_mul hv₀ hz.1; rwa [show (1 : ℤ) + -(m : ℤ) = 1 - (m : ℤ) by ring] at h
        have h := hasOrdGe_mul hup (asNegNF_hasOrdGe p hvz)
        apply hasOrdGe_mono _ h
        have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).two_le
        linarith
      have h3 : HasOrdGe (v₀ ^ p * asNegNF p (u₀ * z)) (2 - (m : ℤ)) := by
        have huz : HasOrdGe (u₀ * z) (1 - (m : ℤ)) := by
          have h := hasOrdGe_mul hu₀ hz.1; rwa [show (1 : ℤ) + -(m : ℤ) = 1 - (m : ℤ) by ring] at h
        have h := hasOrdGe_mul hvp (asNegNF_hasOrdGe p huz)
        apply hasOrdGe_mono _ h
        have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).two_le
        linarith
      exact hasOrdGe_sub (hasOrdGe_sub h1 h2) h3
    rw [← ((asEq_iff_invariants_eq p _ _).mp hα).2 k (by omega) hnd_k]
    unfold asRayInv
    apply Finset.sum_eq_zero
    intro e _
    have hpe : (1 : ℤ) ≤ (p : ℤ) ^ e := by
      have : 1 ≤ p ^ e := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
      exact_mod_cast this
    have hmul : (p : ℤ) ^ e * k ≤ 1 * k := mul_le_mul_of_nonpos_right hpe (by omega)
    exact hbilin_ge _ (by linarith)
  · intro hall
    -- Fix `u₀ = t + xm * t^m` with `(u₀ * z).coeff 0 = 0`!
    let xm : ZMod p := -(z.coeff (-(m : ℤ)))⁻¹ * (HahnSeries.single (1 : ℤ) (1 : ZMod p) * z).coeff 0
    let u₀ : K p := HahnSeries.single (1 : ℤ) 1 + HahnSeries.single (m : ℤ) xm
    have hu₀_ge : HasOrdGe u₀ 1 :=
      hasOrdGe_add (hasOrdGe_single 1 1) (hasOrdGe_mono (by omega) (hasOrdGe_single _ _))
    have hu₀_c1 : u₀.coeff 1 = 1 := by
      dsimp only [u₀]; rw [HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_single]
      simp [show (1 : ℤ) ≠ (m : ℤ) by omega]
    have hu₀_c0 : (u₀ * z).coeff 0 = 0 := by
      dsimp only [u₀]; rw [add_mul, HahnSeries.coeff_add]
      have hmul := hasOrdGe_coeff_mul_add (hasOrdGe_single (m : ℤ) xm) hz.1
      rw [add_neg_cancel, HahnSeries.coeff_single, ite_eq_left rfl] at hmul
      rw [hmul]; dsimp only [xm]
      rw [neg_mul, mul_comm _ (z.coeff _), mul_neg, ← mul_assoc, mul_inv_cancel₀ hz.2, one_mul]; ring
    -- Perturbation lemma for `bilinOp p z u₀ (v₀ + single b x)` (`b ≥ 1`):
    have hpert : ∀ (v₀ : K p) (b : ℕ) (x : ZMod p), 1 ≤ b →
        HasOrdGe (bilinOp p z u₀ (v₀ + HahnSeries.single (b : ℤ) x) - bilinOp p z u₀ v₀)
          (1 + (b : ℤ) - (m : ℤ)) ∧
        (bilinOp p z u₀ (v₀ + HahnSeries.single (b : ℤ) x) - bilinOp p z u₀ v₀).coeff
          (1 + (b : ℤ) - (m : ℤ)) = z.coeff (-(m : ℤ)) * x := by
      intro v₀ b x hb
      set s : K p := HahnSeries.single (b : ℤ) x
      have hdiff : bilinOp p z u₀ (v₀ + s) - bilinOp p z u₀ v₀ =
          u₀ * s * z - u₀ ^ p * asNegNF p (s * z) - s ^ p * asNegNF p (u₀ * z) := by
        unfold bilinOp
        rw [show (v₀ + s) * z = v₀ * z + s * z from add_mul v₀ s z, asNegNF_add, add_pow_char v₀ s]
        ring
      rw [hdiff]
      have h1 : HasOrdGe (u₀ * s * z) (1 + (b : ℤ) - (m : ℤ)) := by
        have h := hasOrdGe_mul (hasOrdGe_mul hu₀_ge (hasOrdGe_single (b : ℤ) x)) hz.1
        rwa [show (1 : ℤ) + (b : ℤ) + -(m : ℤ) = 1 + (b : ℤ) - (m : ℤ) by ring] at h
      have h2 : HasOrdGe (u₀ ^ p * asNegNF p (s * z)) (1 + (b : ℤ) - (m : ℤ) + 1) := by
        have hup : HasOrdGe (u₀ ^ p) (p : ℤ) := by simpa using hasOrdGe_pow hu₀_ge p
        have hsz : HasOrdGe (s * z) ((b : ℤ) - (m : ℤ)) := by
          have h := hasOrdGe_mul (hasOrdGe_single (b : ℤ) x) hz.1
          rwa [show (b : ℤ) + -(m : ℤ) = (b : ℤ) - (m : ℤ) by ring] at h
        have h := hasOrdGe_mul hup (asNegNF_hasOrdGe p hsz)
        apply hasOrdGe_mono _ h
        have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).two_le
        linarith
      have h3 : HasOrdGe (s ^ p * asNegNF p (u₀ * z)) (1 + (b : ℤ) - (m : ℤ) + 1) := by
        have hsp : HasOrdGe (s ^ p) ((p : ℤ) * (b : ℤ)) := hasOrdGe_pow (hasOrdGe_single (b : ℤ) x) p
        have huz : HasOrdGe (u₀ * z) (1 - (m : ℤ)) := by
          have h := hasOrdGe_mul hu₀_ge hz.1
          rwa [show (1 : ℤ) + -(m : ℤ) = 1 - (m : ℤ) by ring] at h
        have h := hasOrdGe_mul hsp (asNegNF_hasOrdGe p huz)
        apply hasOrdGe_mono _ h
        have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).two_le
        have hb1 : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
        nlinarith
      refine ⟨hasOrdGe_sub (hasOrdGe_sub h1 (hasOrdGe_mono (by omega) h2)) (hasOrdGe_mono (by omega) h3), ?_⟩
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub, h2 _ (by omega), h3 _ (by omega), sub_zero, sub_zero]
      have hmul1 := hasOrdGe_coeff_mul_add (hasOrdGe_mul hu₀_ge (hasOrdGe_single (b : ℤ) x)) hz.1
      have hmul2 := hasOrdGe_coeff_mul_add hu₀_ge (hasOrdGe_single (b : ℤ) x)
      rw [show (1 : ℤ) + (b : ℤ) - (m : ℤ) = (1 + (b : ℤ)) + -(m : ℤ) by ring, hmul1, hmul2,
        hu₀_c1, one_mul, HahnSeries.coeff_single, ite_eq_left rfl, mul_comm]
    -- Solve lower-triangularly for `v₀` matching `T := asNormalForm p α`!
    let T : K p := asNormalForm p α
    have hT_ge : HasOrdGe T (2 - (m : ℤ)) := by
      intro i hi
      dsimp only [T]; unfold asNormalForm
      rw [HahnSeries.coeff_add, HahnSeries.coeff_single, ite_eq_right (by omega), zero_add]
      change (asNegNF p α).coeff i = 0
      rw [asNegNF_coeff]
      split_ifs with hc
      · exact hall i hi hc.2
      · rfl
    have hsolve : ∀ N : ℕ, ∃ v₀ : K p, HasOrdGe v₀ 1 ∧
        HasOrdGe (bilinOp p z u₀ v₀ - T) (2 - (m : ℤ) + (N : ℤ)) := by
      intro N
      induction N with
      | zero =>
        refine ⟨0, hasOrdGe_zero 1, ?_⟩
        have hb0 : bilinOp p z u₀ 0 = 0 := by
          unfold bilinOp
          have hneg0 : asNegNF p (0 : K p) = 0 := by
            ext i; rw [asNegNF_coeff, HahnSeries.coeff_zero]
            split_ifs with hc
            · unfold asRayInv; apply Finset.sum_eq_zero; intro _ _; exact HahnSeries.coeff_zero
            · rfl
          simp [zero_pow (Fact.out : p.Prime).ne_zero, hneg0]
        rw [hb0, zero_sub, Nat.cast_zero, add_zero]
        exact hasOrdGe_neg hT_ge
      | succ N ih =>
        obtain ⟨v₀, hv₀_ge, hdiff_ge⟩ := ih
        let b : ℕ := N + 1
        let x : ZMod p := -(z.coeff (-(m : ℤ)))⁻¹ * (bilinOp p z u₀ v₀ - T).coeff (2 - (m : ℤ) + (N : ℤ))
        let v₀' : K p := v₀ + HahnSeries.single (b : ℤ) x
        obtain ⟨hp_ge, hp_c⟩ := hpert v₀ b x (by omega)
        have he_eq : 1 + (b : ℤ) - (m : ℤ) = 2 - (m : ℤ) + (N : ℤ) := by dsimp only [b]; push_cast; ring
        rw [he_eq] at hp_ge hp_c
        refine ⟨v₀', hasOrdGe_add hv₀_ge (hasOrdGe_mono (by omega) (hasOrdGe_single _ _)), ?_⟩
        intro i hi
        have hrew : bilinOp p z u₀ v₀' - T =
            (bilinOp p z u₀ v₀' - bilinOp p z u₀ v₀) + (bilinOp p z u₀ v₀ - T) := by ring
        rw [hrew, HahnSeries.coeff_add]
        by_cases hie : i = 2 - (m : ℤ) + (N : ℤ)
        · subst hie
          rw [hp_c]
          dsimp only [x]
          rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ hz.2, one_mul, neg_add_cancel]
        · rw [hp_ge i (by omega), hdiff_ge i (by omega), add_zero]
    obtain ⟨v₀, hv₀_ge, hdiff1⟩ := hsolve (m - 1)
    have he1 : 2 - (m : ℤ) + ((m - 1 : ℕ) : ℤ) = 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [he1] at hdiff1
    -- Adjust `v₀` at `b = m` so `(v₀_fin * z).coeff 0 = 0`!
    let ym : ZMod p := -(z.coeff (-(m : ℤ)))⁻¹ * (v₀ * z).coeff 0
    let v₀_fin : K p := v₀ + HahnSeries.single (m : ℤ) ym
    have hv₀_fin_ge : HasOrdGe v₀_fin 1 :=
      hasOrdGe_add hv₀_ge (hasOrdGe_mono (by omega) (hasOrdGe_single _ _))
    have hv₀_fin_c0 : (v₀_fin * z).coeff 0 = 0 := by
      dsimp only [v₀_fin]; rw [add_mul, HahnSeries.coeff_add]
      have hmul := hasOrdGe_coeff_mul_add (hasOrdGe_single (m : ℤ) ym) hz.1
      rw [add_neg_cancel, HahnSeries.coeff_single, ite_eq_left rfl] at hmul
      rw [hmul]; dsimp only [ym]
      rw [neg_mul, mul_comm _ (z.coeff _), mul_neg, ← mul_assoc, mul_inv_cancel₀ hz.2, one_mul]; ring
    have hpert_m := (hpert v₀ m ym (by omega)).1
    have hpert_m1 : HasOrdGe (bilinOp p z u₀ v₀_fin - bilinOp p z u₀ v₀) 1 := by
      simpa using hpert_m
    obtain ⟨hu_in, hru_eq, hru_ge⟩ := Rker_Kp_mk p hz hu₀_ge hu₀_c0
    obtain ⟨hv_in, hrv_eq, hrv_ge⟩ := Rker_Kp_mk p hz hv₀_fin_ge hv₀_fin_c0
    refine ⟨_, hu_in, _, hv_in, ?_⟩
    have hred := Kp_bilinear_asEq_bilinOp p hz rfl rfl hu₀_ge hv₀_fin_ge
      (by rw [hru_eq, neg_add_cancel]; exact hasOrdGe_zero 1)
      (by rw [hrv_eq, neg_add_cancel]; exact hasOrdGe_zero 1) hru_ge hrv_ge
    exact asEq_trans p hred (asEq_trans p (asEq_of_hasOrdGe_one p hpert_m1)
      (asEq_trans p (asEq_of_hasOrdGe_one p hdiff1) (asEq_symm p (asEq_asNormalForm p α))))

end BilinearPairing

/-! ### Section 6: Theorem 4 — Frobenius Descent on $R_y \cap R_{y^2}$ ($p \ge 3$) & Non-$K^p$ Sharpness -/

section FrobeniusDescentAndSharpness

/-- **THEOREM 4 (Exact Frobenius Descent on $R_{z^p} \cap R_{z^{2p}}$ for Odd Primes $p \ge 3$):**
For every odd prime $p \ge 3$, $m \ge 1$, $z \in K_p$ of pole depth $m$, and $y = z^p$:
every $u \in R_y \cap R_{y^2}$ splits as $u = u_0^p + r$ with **$u_0 \in R_z$** and
**`HasOrdGe r (p * m + 1)`** (so $u \equiv u_0^p \pmod{\mathfrak{m}^{p m + 1}}$), and hence
`ASEq p (u^d * y) (u₀^d * z)` for EVERY $d \ge 1$! -/
theorem Rker_inter_sq_frobenius_descent (p m : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p)
    {z u : K p} (hz : HasOrdEq z (-(m : ℤ)))
    (hu1 : u ∈ Rker p (z ^ p)) (hu2 : u ∈ Rker p ((z ^ p) ^ 2)) :
    ∃ (u₀ r : K p), u = u₀ ^ p + r ∧ u₀ ∈ Rker p z ∧
      HasOrdGe r (((p * m + 1 : ℕ) : ℤ)) ∧
      ∀ d : ℕ, 1 ≤ d → ASEq p (u ^ d * z ^ p) (u₀ ^ d * z) := by
  have _ : CharP (K p) p :=
    charP_of_injective_ringHom (algebraMap (ZMod p) (K p)).injective p
  obtain ⟨u₀, r, hsplit, hr_p, hu₀_ge, hu₀z_c0, hrz_plus, hrz_ge, _⟩ := Rker_Kp_structure p hz hu1
  -- Show `u₀ ∈ Rker p z`, i.e., `∀ k < 0, ¬ p ∣ k → asRayInv p k (u₀ * z) = 0`!
  have hu₀_in : u₀ ∈ Rker p z := by
    refine ⟨hu₀_ge, (inWP_iff_invariants_zero p (u₀ * z)).mpr ⟨hu₀z_c0, ?_⟩⟩
    -- Suppose for contradiction that `asNegNF p (u₀ * z) ≠ 0`!
    by_contra hnot
    push Not at hnot
    obtain ⟨k₀, hk₀_neg, hk₀_nd, hk₀_ne⟩ := hnot
    -- Then `r * z^p` has a nonzero coefficient at `k₀ < 0` (`p ∤ k₀`), hence `r * z^p ≠ 0`!
    have hrz_ne : r * z ^ p ≠ 0 := by
      intro h0
      have h := hrz_plus k₀ (by omega)
      rw [h0, zero_add, asNegNF_coeff, ite_eq_left_iff.mpr (fun h => absurd ⟨hk₀_neg, hk₀_nd⟩ h)] at h
      exact hk₀_ne h
    -- Consider `k := (r * z^p).order`: must satisfy `k < 0` and `¬ (p : ℤ) ∣ k`!
    set k : ℤ := (r * z ^ p).order
    have hk_coeff_ne : (r * z ^ p).coeff k ≠ 0 := coeff_order_ne_zero hrz_ne
    have hk_le : k ≤ k₀ := by
      by_contra hgt
      have h0 : (r * z ^ p).coeff k₀ = 0 := HahnSeries.coeff_eq_zero_of_lt_order (not_le.mp hgt)
      have h := hrz_plus k₀ (by omega)
      rw [HahnSeries.coeff_add, h0, zero_add, asNegNF_coeff,
        ite_eq_left_iff.mpr (fun h => absurd ⟨hk₀_neg, hk₀_nd⟩ h)] at h
      exact hk₀_ne h
    have hk_neg : k < 0 := lt_of_le_of_lt hk_le hk₀_neg
    have hk_nd : ¬ (p : ℤ) ∣ k := by
      intro hd
      have h := hrz_plus k (by omega)
      rw [HahnSeries.coeff_add, asNegNF_coeff, ite_eq_right_iff.mpr (fun h => absurd hd h.2), add_zero] at h
      exact hk_coeff_ne h
    -- Now inspect `u * (z^p)^2 = (u₀ * z^2)^p + (r * z^p) * z^p ∈ wp(K)` at primitive ray `k - p * m`!
    have hzp : HasOrdEq (z ^ p) (-((p * m : ℕ) : ℤ)) := by
      have h := hasOrdEq_pow hz p; simpa [mul_neg, Nat.cast_mul] using h
    have hrz_ord : HasOrdEq (r * z ^ p) k :=
      ⟨(hasOrdGe_iff_order hrz_ne k).mpr le_rfl, hk_coeff_ne⟩
    have hrz2_ord : HasOrdEq ((r * z ^ p) * z ^ p) (k - ((p * m : ℕ) : ℤ)) := by
      have h := hasOrdEq_mul hrz_ord hzp
      rwa [show k + -((p * m : ℕ) : ℤ) = k - ((p * m : ℕ) : ℤ) by ring] at h
    have hray_nd : ¬ (p : ℤ) ∣ (k - ((p * m : ℕ) : ℤ)) := by
      intro hd
      apply hk_nd
      have hpm : (p : ℤ) ∣ ((p * m : ℕ) : ℤ) := by rw [Nat.cast_mul]; exact dvd_mul_right _ _
      simpa using dvd_add hd hpm
    have hray_neg : k - ((p * m : ℕ) : ℤ) < 0 := by omega
    -- Show `u₀ * z^2 + (r * z^p) * z^p ∈ wp(K)`:
    have hwp2 : InWP p (u₀ * z ^ 2 + (r * z ^ p) * z ^ p) := by
      have hexp : u * (z ^ p) ^ 2 = (u₀ * z ^ 2) ^ p + (r * z ^ p) * z ^ p := by
        rw [hsplit, add_mul, mul_pow]; ring
      have h1 : ASEq p (u * (z ^ p) ^ 2) (u₀ * z ^ 2 + (r * z ^ p) * z ^ p) := by
        rw [hexp]; exact asEq_add p (asEq_pow_p p _) (asEq_refl p _)
      have h2 : ASEq p (u₀ * z ^ 2 + (r * z ^ p) * z ^ p) 0 :=
        asEq_trans p (asEq_symm p h1) (by simpa [ASEq] using hu2.2)
      simpa [ASEq] using h2
    have hzero := ((inWP_iff_invariants_zero p _).mp hwp2).2 _ hray_neg hray_nd
    rw [asRayInv_add p hray_neg] at hzero
    -- Since `p ≥ 3`, `k - p * m ≤ -1 - 3 * m < 1 - 2 * m`, so `asRayInv` of `u₀ * z^2` vanishes!
    have hu₀z2_ge : HasOrdGe (u₀ * z ^ 2) (1 - 2 * (m : ℤ)) := by
      have h := hasOrdGe_mul hu₀_ge (hasOrdGe_pow hz.1 2)
      rwa [show (1 : ℤ) + (2 : ℕ) * -(m : ℤ) = 1 - 2 * (m : ℤ) by push_cast; ring] at h
    have hray_u₀z2 : asRayInv p (k - ((p * m : ℕ) : ℤ)) (u₀ * z ^ 2) = 0 := by
      unfold asRayInv
      apply Finset.sum_eq_zero
      intro e _
      have hpe : (1 : ℤ) ≤ (p : ℤ) ^ e := by
        have : 1 ≤ p ^ e := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
        exact_mod_cast this
      have hmul : (p : ℤ) ^ e * (k - ((p * m : ℕ) : ℤ)) ≤ 1 * (k - ((p * m : ℕ) : ℤ)) :=
        mul_le_mul_of_nonpos_right hpe hray_neg.le
      apply hu₀z2_ge
      have hp3_z : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp3
      have hm_z : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
      rw [Nat.cast_mul] at hmul ⊢
      nlinarith
    -- Meanwhile `asRayInv` of `(r * z^p) * z^p` at its own exact order `k - p*m` is its leading coeff `≠ 0`!
    have hray_rz2 : asRayInv p (k - ((p * m : ℕ) : ℤ)) ((r * z ^ p) * z ^ p) =
        ((r * z ^ p) * z ^ p).coeff (k - ((p * m : ℕ) : ℤ)) := by
      unfold asRayInv
      rw [Finset.sum_eq_single 0]
      · simp
      · intro e _ he0
        have hpe : (2 : ℤ) ≤ (p : ℤ) ^ e := by
          have h1 : p ^ 1 ≤ p ^ e := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
          have h2 : 2 ≤ p ^ e := le_trans (Fact.out : p.Prime).two_le (by simpa using h1)
          exact_mod_cast h2
        exact hrz2_ord.1 _ (by nlinarith)
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [hray_u₀z2, zero_add, hray_rz2] at hzero
    exact hrz2_ord.2 hzero
  -- Since `u₀ ∈ Rker p z`, `asNegNF p (u₀ * z) = 0`, so `HasOrdGe (r * z^p) 1`, hence `HasOrdGe r (p*m + 1)`!
  have hneg0 : asNegNF p (u₀ * z) = 0 := by
    ext i
    rw [asNegNF_coeff, HahnSeries.coeff_zero]
    split_ifs with hc
    · exact ((inWP_iff_invariants_zero p _).mp hu₀_in.2).2 i hc.1 hc.2
    · rfl
  rw [hneg0, add_zero] at hrz_plus
  have hzp : HasOrdEq (z ^ p) (-((p * m : ℕ) : ℤ)) := by
    have h := hasOrdEq_pow hz p; simpa [mul_neg, Nat.cast_mul] using h
  have hr_deep : HasOrdGe r (((p * m + 1 : ℕ) : ℤ)) := by
    have hzpinv : HasOrdEq (z ^ p)⁻¹ ((p * m : ℕ) : ℤ) := by simpa using hasOrdEq_inv hzp
    have heq : r = (r * z ^ p) * (z ^ p)⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ (hasOrdEq_ne_zero hzp), mul_one]
    rw [heq]
    have hmul := hasOrdGe_mul hrz_plus hzpinv.1
    apply hasOrdGe_mono _ hmul
    push_cast; linarith
  refine ⟨u₀, r, hsplit, hu₀_in, hr_deep, fun d hd => ?_⟩
  -- For every `d ≥ 1`, `u^d * z^p - (u₀^d * z)^p = (u^d - u₀^(p d)) * z^p ∈ 𝔪`, hence `ASEq p (u^d * z^p) (u₀^d * z)`!
  have hdiff_pow : HasOrdGe ((u ^ d - (u₀ ^ p) ^ d) * z ^ p) 1 := by
    have hup_ge : HasOrdGe (u₀ ^ p) 0 := hasOrdGe_mono (by positivity) (hasOrdGe_pow hu₀_ge p)
    have hu_ge : HasOrdGe u 0 := hasOrdGe_mono (by omega) hu1.1
    have hab : HasOrdGe (u - u₀ ^ p) (((p * m + 1 : ℕ) : ℤ)) := by
      rw [hsplit, add_sub_cancel_left]; exact hr_deep
    have hpow := coeff_pow_prefix_eq hu_ge hup_ge hab d
    have hmul := hasOrdGe_mul hpow hzp.1
    apply hasOrdGe_mono _ hmul
    push_cast; linarith
  have h1 : ASEq p (u ^ d * z ^ p) ((u₀ ^ d * z) ^ p) := by
    apply asEq_of_hasOrdGe_one p
    have heq : u ^ d * z ^ p - (u₀ ^ d * z) ^ p = (u ^ d - (u₀ ^ p) ^ d) * z ^ p := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm d p]; ring
    rwa [heq]
  exact asEq_trans p h1 (asEq_pow_p p _)

private lemma zmod3_neg_one_eq_two : (-1 : ZMod 3) = 2 := by decide
private lemma zmod3_two_ne_zero : (2 : ZMod 3) ≠ 0 := by decide
private lemma zmod3_not_dvd_m5 : ¬ ((3 : ℕ) : ℤ) ∣ (-5 : ℤ) := by decide

/-- **Sharpness Witness on Concrete `LaurentSeries (ZMod 3)`:**
The `y ∈ K^p` hypothesis in Theorem 2 (`Kp_nonlinear_Ry_image_exact`) is **SHARP**:
at `p = 3, d = 2, m = 4` (`M = 12`), the non-$K^3$ pole `y_bad = (1 + t) * t^{-12}` has an explicit
witness `u = (t^3 - t^9) * (1 + t)⁻¹ ∈ R_{y_bad}` whose square `u^2 * y_bad` has
`asRayInv 3 (-5) (u^2 * y_bad) = 2 ≠ 0`, escaping `InStratifiedCone 3 2 4 1` (where every element
has `asRayInv 3 (-5) = 0`)! -/
theorem non_Kp_breaks_cone_F3 :
    let y_bad : K 3 := (1 + tPow 3 1) * tPow 3 (-12)
    HasOrdEq y_bad (-12) ∧
    ∃ u ∈ Rker 3 y_bad, ¬ InStratifiedCone 3 2 4 1 (u ^ 2 * y_bad) := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro y_bad
  have hw : IsPrincipalUnit (1 + tPow 3 1) 1 := by
    unfold IsPrincipalUnit; rw [add_sub_cancel_left]; exact hasOrdGe_single 1 1
  have hw_ord : HasOrdEq (1 + tPow 3 1) 0 := isPrincipalUnit_hasOrdEq_zero le_rfl hw
  have hw_ne : (1 + tPow 3 1 : K 3) ≠ 0 := hasOrdEq_ne_zero hw_ord
  have hy_ord : HasOrdEq y_bad (-12) := by
    have h := hasOrdEq_mul hw_ord (hasOrdEq_single (p := 3) (-12) one_ne_zero)
    simpa [y_bad] using h
  refine ⟨hy_ord, ?_⟩
  let u : K 3 := (tPow 3 3 - tPow 3 9) * (1 + tPow 3 1)⁻¹
  have hwinv : IsPrincipalUnit (1 + tPow 3 1)⁻¹ 1 := isPrincipalUnit_inv le_rfl hw
  have hwinv_ord : HasOrdEq (1 + tPow 3 1)⁻¹ 0 := isPrincipalUnit_hasOrdEq_zero le_rfl hwinv
  have hu_ge : HasOrdGe u 1 := by
    have h1 : HasOrdGe (tPow 3 3 - tPow 3 9) 3 :=
      hasOrdGe_sub (hasOrdGe_single 3 1) (hasOrdGe_mono (by omega) (hasOrdGe_single 9 1))
    have hmul := hasOrdGe_mul h1 hwinv_ord.1
    exact hasOrdGe_mono (by omega) hmul
  have huy : u * y_bad = wp 3 (tPow 3 (-3)) := by
    dsimp only [u, y_bad]
    have h1 : (tPow 3 3 - tPow 3 9) * (1 + tPow 3 1)⁻¹ * ((1 + tPow 3 1) * tPow 3 (-12)) =
        (tPow 3 3 - tPow 3 9) * tPow 3 (-12) := by
      rw [mul_assoc, ← mul_assoc (1 + tPow 3 1)⁻¹, inv_mul_cancel₀ hw_ne, one_mul]
    rw [h1, sub_mul, HahnSeries.single_mul_single, HahnSeries.single_mul_single, mul_one]
    unfold wp
    rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul]
    norm_num
  have hu_in : u ∈ Rker 3 y_bad := ⟨hu_ge, ⟨tPow 3 (-3), huy.symm⟩⟩
  refine ⟨u, hu_in, ?_⟩
  -- Compute `asRayInv 3 (-5) (u^2 * y_bad) = 2 ≠ 0`!
  have hu2y : u ^ 2 * y_bad = (tPow 3 (-6) - 2 * 1 + tPow 3 6) * (1 + tPow 3 1)⁻¹ := by
    dsimp only [u, y_bad]
    have h1 : ((tPow 3 3 - tPow 3 9) * (1 + tPow 3 1)⁻¹) ^ 2 * ((1 + tPow 3 1) * tPow 3 (-12)) =
        ((tPow 3 3 - tPow 3 9) ^ 2 * tPow 3 (-12)) * (1 + tPow 3 1)⁻¹ := by
      field_simp [hw_ne]
    rw [h1]
    congr 1
    have hsq : (tPow 3 3 - tPow 3 9) ^ 2 = tPow 3 6 - 2 * tPow 3 12 + tPow 3 18 := by
      rw [sub_sq, mul_assoc (2 : K 3), HahnSeries.single_pow, HahnSeries.single_pow,
        HahnSeries.single_mul_single, one_pow, mul_one, nsmul_eq_mul, nsmul_eq_mul]
      norm_num
    rw [hsq, add_mul, sub_mul, mul_assoc, HahnSeries.single_mul_single,
      HahnSeries.single_mul_single, HahnSeries.single_mul_single, mul_one]
    norm_num
  have hu2y_ge : HasOrdGe (u ^ 2 * y_bad) (-6) := by
    rw [hu2y]
    have h2 : HasOrdGe ((2 : K 3) * 1) 0 := by
      rw [mul_one, show (2 : K 3) = HahnSeries.single 0 (2 : ZMod 3) from by
        rw [← algebraMap_zmod_eq_single, map_ofNat]]
      exact hasOrdGe_single 0 _
    have h1 : HasOrdGe (tPow 3 (-6) - 2 * 1 + tPow 3 6) (-6) :=
      hasOrdGe_add
        (hasOrdGe_sub (hasOrdGe_single (-6) 1) (hasOrdGe_mono (by omega) h2))
        (hasOrdGe_mono (by omega) (hasOrdGe_single 6 1))
    simpa using hasOrdGe_mul h1 hwinv_ord.1
  -- Compute `(1 + tPow 3 1)⁻¹.coeff 0 = 1` and `(1 + tPow 3 1)⁻¹.coeff 1 = 2`!
  have hinv_c0 : (1 + tPow 3 1 : K 3)⁻¹.coeff 0 = 1 := by
    have h := hwinv 0 (by omega)
    rw [HahnSeries.coeff_sub] at h
    have h10 : (1 : K 3).coeff 0 = 1 := by
      change (HahnSeries.single (0 : ℤ) (1 : ZMod 3)).coeff 0 = 1; simp
    rw [h10] at h; exact sub_eq_zero.mp h
  have hinv_c1 : (1 + tPow 3 1 : K 3)⁻¹.coeff 1 = 2 := by
    have hprod : ((1 + tPow 3 1 : K 3) * (1 + tPow 3 1)⁻¹).coeff 1 = 0 := by
      rw [mul_inv_cancel₀ hw_ne]
      change (HahnSeries.single (0 : ℤ) (1 : ZMod 3)).coeff 1 = 0
      rw [HahnSeries.coeff_single]; simp
    rw [add_mul, one_mul, HahnSeries.coeff_add] at hprod
    have ht1 : (tPow 3 1 * (1 + tPow 3 1)⁻¹).coeff 1 = 1 := by
      have h := hasOrdGe_coeff_mul_add (hasOrdGe_single (1 : ℤ) (1 : ZMod 3)) hwinv_ord.1
      rw [add_zero, HahnSeries.coeff_single, ite_eq_left rfl, hinv_c0, one_mul] at h
      exact h
    rw [ht1] at hprod
    have : ((1 + tPow 3 1 : K 3)⁻¹).coeff 1 = -1 := eq_neg_of_add_eq_zero_left hprod
    rw [this]; exact zmod3_neg_one_eq_two
  have hu2y_c5 : (u ^ 2 * y_bad).coeff (-5) = 2 := by
    rw [hu2y, add_mul, sub_mul, HahnSeries.coeff_add, HahnSeries.coeff_sub]
    have hA : (tPow 3 (-6) * (1 + tPow 3 1)⁻¹).coeff (-5) = 2 := by
      rw [HahnSeries.coeff_single_mul, one_mul]
      have : (-5 : ℤ) - (-6) = 1 := by norm_num
      rw [this, hinv_c1]
    have hB : (2 * (1 : K 3) * (1 + tPow 3 1)⁻¹).coeff (-5) = 0 := by
      rw [mul_one]
      have hge : HasOrdGe ((2 : K 3) * (1 + tPow 3 1)⁻¹) 0 := by
        have h2 : (2 : K 3) = HahnSeries.single 0 (2 : ZMod 3) := by
          rw [← algebraMap_zmod_eq_single, map_ofNat]
        rw [h2]; simpa using hasOrdGe_mul (hasOrdGe_single 0 (2 : ZMod 3)) hwinv_ord.1
      exact hge (-5) (by omega)
    have hC : (tPow 3 6 * (1 + tPow 3 1)⁻¹).coeff (-5) = 0 := by
      have hge : HasOrdGe (tPow 3 6 * (1 + tPow 3 1)⁻¹) 6 := by
        simpa using hasOrdGe_mul (hasOrdGe_single (6 : ℤ) (1 : ZMod 3)) hwinv_ord.1
      exact hge (-5) (by omega)
    rw [hA, hB, hC]; ring
  have hray5 : asRayInv 3 (-5) (u ^ 2 * y_bad) = 2 := by
    unfold asRayInv
    rw [Finset.sum_eq_single 0]
    · simp [hu2y_c5]
    · intro e _ he0
      have h3e : (3 : ℤ) ≤ ((3 : ℕ) : ℤ) ^ e := by
        have h1 : 3 ^ 1 ≤ 3 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast (by simpa using h1 : 3 ≤ 3 ^ e)
      exact hu2y_ge _ (by linarith)
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  -- Contradict `InStratifiedCone 3 2 4 1 (u^2 * y_bad)`!
  rintro (hwp | ⟨a, ha1, _, hvanish, _⟩)
  · have h0 := ((inWP_iff_invariants_zero 3 _).mp hwp).2 (-5) (by omega) zmod3_not_dvd_m5
    rw [hray5] at h0
    exact zmod3_two_ne_zero h0
  · have h0 := hvanish (-5) (by omega) zmod3_not_dvd_m5
    rw [hray5] at h0
    exact zmod3_two_ne_zero h0

end FrobeniusDescentAndSharpness

end MVLean.Research.LaurentDecidability.LockedScaleAS
