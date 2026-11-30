import MVLean.Research.LaurentDecidability.W11RCritEquivAttack

/-!
# Wave 12 Pod 3 (`w12-rcrit-surgical-psi` — Frontier A / North Star #3A):
# All-Prime Unary Dynamics `Φ_p` & EF-Completeness, All-Prime Surgical Ray-Killers `ψ_k^{[p,c]}`,
# Production All-Prime `W_2 / R_c` Non-Splitting, & Nonlinear Existential Transfer Across `psiUltra p`

This module advances Frontier A (`Th(R_1)` and `RCrit p ≡? R1Quot p`) across ALL primes `p ≥ 2` in 5 sections:

0. **Section 0 — Shared Utilities, Universal Nilpotent `c`-th Root Engine, All-Prime AS Kernel, & `IsCritBetaElem p`:**
   - Universal existence and uniqueness of `u = 1 + X * q` solving `u ^ c = 1 - X` and `u ^ c * (1 - X) = 1`
     for any nilpotent `X` in any char-`p` commutative ring (`¬ p ∣ c`), via quadratic Newton lifting + 1-line unit factorization.
   - All-prime exact Artin–Schreier kernel `ker(z ↦ z^p - a^(p-1) z) = (a)` in `R1Quot p` and `RCrit p`.
   - Pure-ring predicate `IsCritBetaElem p R b` (exact valuation `(p-1)/p`, coinciding with `IsInvPElem 2 R` at `p = 2`).

1. **Section 1 (Target 3B — Part 1) — Production All-Prime `W_2 / C_{p^2}` & Higher-Conductor `R_c` Non-Splitting:**
   - Promoted into production from `DreamerW11AllPrimeW2.lean` & `DreamerW11PhaseAndPBasis.lean`:
     exact prime-to-`p` Artin–Schreier ray projection `asRay`, `w0Poly_as_eq_t0InvPoly`,
     `asRay_witt2CarryPoly_eq`, `asRay_t0InvPoly_pow_eq`,
     **`all_prime_W2_carry_never_splits_in_RCrit`**, **`Rc_witt2_max_pole_formula`**,
     and **`Rc_witt2_carry_never_splits_with_twists`** (ALL primes `p`, ALL stages `K ≥ 1`, ALL prime-to-`p` conductors `c`,
     and arbitrary stage-0 prime-to-`p` twists!).

2. **Section 2 (Target 3A) — All-Prime Unary Dynamics `Φ_p`, Exact 2-Term Law, Depth `p^{v_p(m-1)}`, `1^-`-Density, & EF-Completeness:**
   - All-prime pure-ring bijection `phiP p ↔ stepP p` on `IsCritBetaElem p` (`Φ_p(b) = b - b * b^{1/p} = b * (1 - b)^{-(p-1)/p}`).
   - Exact binomial iterate expansion `Φ_p^n(b) = ∑_{k=0}^n (-1)^k * C(n, k) * P_k(b)` (all `p ≥ 2`, all `n ≥ 0`),
     universal 2-term law `Φ_p^{p^r}(b) = b - P_{p^r}(b)`, exact displacement `1 - 1 / p^{p^{v_p(k)} + 1}`,
     exact orbit depth `p^{v_p(m - 1)}` on `b_m = t^{(p-1)/p} - t^{1 - 1/p^m}`, exact ultrametric isometry,
     1-line `1^-`-density of `im(Φ_p^K)`, cycle-freeness, and full first-order unary EF-completeness
     `phiP_unary_elementary_equiv_R1_RCrit` (blind to `ℤ`-chains!).

3. **Section 3 (Target 3B — Part 2) — All-Prime Surgical Ray-Killer Theorem `ψ_k^{[p,c]}`, Towers into `R1Ultra p`, & Surgical `C_4 / D_4 / S_3` Splitters:**
   - All-prime surgical ray-killer endomorphisms `psiSurgical p c k : R1Quot p →+* R1Quot p`
     (`t ↦ t * (1 - t^{c(1 - 1/p^k)})^{-1/c}`, `p ∤ c`, `k ≥ 1`), with `psiSurgical p 1 1 = asExtEmbed p`,
     exact ray-`c` killing identity, exact un-targeted ray survival theorem (`r' < c` stays at `r'`,
     `r' > c` lands uncollided on `(r' - c) * p^k + c`), and descending multi-ray surgery `psiSurgicalList`.
   - General perfected non-APF towers `RTower p seq` (specializing to `R_c(p)`, arbitrary ray-subset `R_S(p)`,
     and all-rays Artin–Schreier closure `RMaxAS p` = `𝒪_{L^{AS}}/(t)`) embedding injectively and
     existentially-closedly into `R1Ultra p` (`rTowerToUltra p seq`).
   - Concrete surgical splitters inside `R1Quot 2`: `a* = psiSurgical 2 5 3 (psiUnified 2 3 (t^{1/4}))`
     simultaneously splits full cyclic `C_4` (`W_2`, `d = 0`) AND full non-abelian `D_4` (`c = 0`)
     (while leaving rays `3, 7, 9` dead!), and `psiSurgical 2 3 4` surgically splits the wild non-additive
     `S_3` cubic `Y^3 + t^{1/4} Y + t^{3/4}` from 1 root to 3 distinct roots (leaving the ray-5 cubic unsplit!).

4. **Section 4 (Target 3C) — All-Prime Unified `ψ_m^{(p)}` (Injective, Non-Surjective) & Nonlinear Existential Transfer Across `psiUltra p`:**
   - All-prime unified endomorphism `psiUnified p m : R1Quot p →+* R1Quot p` (`t ↦ t * (1 - t^{1 - 1/p^{m-1}})^{1/(p-1)}`),
     exact image `psiUnified p m (t^{(p-1)/p}) = b_m`, injectivity, and strict layer-jump non-surjectivity.
   - All-prime arbitrary-valuation Artin–Schreier / quadratic transfer (`0 < v(a) ≤ 1/p`, incl. exact constant-term checks!)
     across `psiUltra p` and between `RCrit p` and `R1Quot p`.
   - Non-additive char-2 depressed cubic `Y^3 + a Y + c = 0` (`3 v(a) < 2 v(c)`, `v(c) - v(a) ≤ 1/2`)
     3-root splitting transfer across `psiUltra 2` and between `RCrit 2` and `R1Quot 2`.
   - Pure-ring equivalence of `W_2` carry cancellation (`d = a z_0`) and `I_{3/4}`-invariant non-abelian `D_4` towers
     (`y^2 + a y = a z_0`) with Stage-2 depth (`depth(a^2) ≥ 2`), exact odd-`m` parity law, and full transfer
     between `RCrit 2` and `R1Quot 2`.
-/

noncomputable section

namespace MVLean.Research.LaurentDecidability.W12RCritSurgicalPsi

open MVLean.Research.LaurentDecidability.BoundedASOverR1
open MVLean.Research.LaurentDecidability.HeisenbergPerfectR1
open MVLean.Research.LaurentDecidability.R1UnitFilterDepth3
open MVLean.Research.LaurentDecidability.R1AntiHahn
open MVLean.Research.LaurentDecidability.W7R1Completeness
open MVLean.Research.LaurentDecidability.W8R1NonAPF
open MVLean.Research.LaurentDecidability.W9RCritAcidTest
open MVLean.Research.LaurentDecidability.W10RCritEFGame
open MVLean.Research.LaurentDecidability.W10R1MultiOpCRT
open MVLean.Research.LaurentDecidability.W11RCritEquivAttack

/-! ## Section 0: Shared Utilities, Universal Nilpotent `c`-th Root Engine, All-Prime AS Kernel, & `IsCritBetaElem p` -/

section Section0Engine

private theorem isZInvP_inv_pow_w12 (p n : ℕ) [Fact p.Prime] :
    IsZInvP p ((1 : ℚ) / (p : ℚ) ^ n) := ⟨1, n, by simp⟩

private theorem mkScalar_natCast_w12 (p : ℕ) [Fact p.Prime] (m : ℕ) :
    (m : R1Quot p) = mkScalar p (m : ZMod p) := by
  induction m with
  | zero => simp [mkScalar_zero]
  | succ k ih => rw [Nat.cast_succ, Nat.cast_succ, ih, mkScalar_add, mkScalar_one]

private theorem mkScalar_neg_w12 (p : ℕ) [Fact p.Prime] (c : ZMod p) :
    mkScalar p (-c) = -mkScalar p c := by
  apply eq_neg_of_add_eq_zero_left
  rw [← mkScalar_add, neg_add_cancel, mkScalar_zero]

private theorem ringHom_mkScalar_w12 (p : ℕ) [Fact p.Prime] (f : R1Quot p →+* R1Quot p) (c : ZMod p) :
    f (mkScalar p c) = mkScalar p c := by
  have hc : mkScalar p c = ((c.val : ℕ) : R1Quot p) := by
    rw [mkScalar_natCast_w12, ZMod.natCast_zmod_val]
  rw [hc, map_natCast]

private theorem monomR1_pow_w12 (p : ℕ) [Fact p.Prime] {q : ℚ} (hq0 : 0 ≤ q) (hqp : IsZInvP p q)
    (m : ℕ) :
    monomR1 p q hq0 hqp ^ m =
      monomR1 p ((m : ℚ) * q) (by positivity) (isZInvP_mul (isZInvP_intCast p m) hqp) := by
  unfold monomR1
  rw [← mkR1_pow, mkR1_eq_iff, tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
  exact truncEq_refl _

private theorem monomR1_mul_w12 (p : ℕ) [Fact p.Prime] {q₁ q₂ : ℚ}
    (h10 : 0 ≤ q₁) (h1p : IsZInvP p q₁) (h20 : 0 ≤ q₂) (h2p : IsZInvP p q₂) :
    monomR1 p q₁ h10 h1p * monomR1 p q₂ h20 h2p =
      monomR1 p (q₁ + q₂) (by linarith) (isZInvP_add h1p h2p) := by
  unfold monomR1
  rw [← mkR1_mul, mkR1_eq_iff, tQ, tQ, HahnSeries.single_mul_single, one_mul]
  exact truncEq_refl _

private theorem monomR1_eq_zero_of_ge_one_w12 (p : ℕ) [Fact p.Prime] {q : ℚ}
    (hq0 : 0 ≤ q) (hqp : IsZInvP p q) (hq1 : 1 ≤ q) :
    monomR1 p q hq0 hqp = 0 := by
  unfold monomR1; rw [← mkR1_zero, mkR1_eq_iff]
  intro r hr
  rw [HahnSeries.coeff_zero, tQ, HahnSeries.coeff_single, ite_eq_right (by linarith)]

private theorem r1_add_pow_prime_pow_w12 (p : ℕ) [Fact p.Prime] (n : ℕ) (x y : R1Quot p) :
    (x + y) ^ (p ^ n) = x ^ (p ^ n) + y ^ (p ^ n) := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_mul, ← pow_succ]

private theorem r1_sub_pow_prime_pow_w12 (p : ℕ) [Fact p.Prime] (n : ℕ) (x y : R1Quot p) :
    (x - y) ^ (p ^ n) = x ^ (p ^ n) - y ^ (p ^ n) := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_mul, ih, sub_pow_char, ← pow_mul, ← pow_mul, ← pow_succ]

private theorem r1_sum_pow_prime_w12 (p : ℕ) [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → R1Quot p) : (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, (f i) ^ p := by
  classical
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  induction s using Finset.induction with
  | empty => simp [(Fact.out : p.Prime).ne_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih]

private theorem r1ValGe_of_monom_w12 (p : ℕ) [Fact p.Prime] (q : ℚ) (hq0 : 0 ≤ q) (hqp : IsZInvP p q) :
    R1ValGe p q (monomR1 p q hq0 hqp) := by
  intro r hr1 hrq
  unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right (ne_of_lt hrq)]

private theorem r1ValGe_sum_w12 (p : ℕ) [Fact p.Prime] {ι : Type*} (s : Finset ι) (r : ℚ)
    (g : ι → R1Quot p) (hg : ∀ i ∈ s, R1ValGe p r (g i)) :
    R1ValGe p r (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [r1ValGe_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact r1ValGe_add p (hg a (Finset.mem_insert_self a s))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private theorem r1ValGe_neg_w12 (p : ℕ) [Fact p.Prime] {r : ℚ} {x : R1Quot p}
    (hx : R1ValGe p r x) : R1ValGe p r (-x) := by
  simpa using r1ValGe_sub p (r1ValGe_zero p r) hx

private theorem r1Coeff_sum_w12 (p : ℕ) [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (q : ℚ) (hq1 : q < 1) (g : ι → R1Quot p) :
    r1Coeff p q hq1 (∑ i ∈ s, g i) = ∑ i ∈ s, r1Coeff p q hq1 (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [r1Coeff_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, r1Coeff_add, ih]

private theorem r1Coeff_mkScalar_mul_w12 (p : ℕ) [Fact p.Prime] (q : ℚ) (hq1 : q < 1)
    (c : ZMod p) (x : R1Quot p) :
    r1Coeff p q hq1 (mkScalar p c * x) = c * r1Coeff p q hq1 x := by
  induction x using Quotient.inductionOn' with
  | h f =>
    have hf_in : InR1 p f.1 := f.2
    have hmk : Quotient.mk'' f = mkR1 p f.1 hf_in := rfl
    rw [hmk, mkScalar, ← mkR1_mul, r1Coeff_mkR1, r1Coeff_mkR1,
      HahnSeries.coeff_single_mul, sub_zero]

private theorem r1Coeff_congr_w12 (p : ℕ) [Fact p.Prime] {q₁ q₂ : ℚ}
    (h1 : q₁ < 1) (h2 : q₂ < 1) (heq : q₁ = q₂) (x : R1Quot p) :
    r1Coeff p q₁ h1 x = r1Coeff p q₂ h2 x := by subst heq; rfl

private theorem r1Quot_ext_coeff_w12 (p : ℕ) [Fact p.Prime] {x y : R1Quot p}
    (h : ∀ q : ℚ, (hq1 : q < 1) → r1Coeff p q hq1 x = r1Coeff p q hq1 y) : x = y := by
  induction x using Quotient.inductionOn' with
  | h fx =>
    induction y using Quotient.inductionOn' with
    | h fy =>
      have hfx_in : InR1 p fx.1 := fx.2
      have hfy_in : InR1 p fy.1 := fy.2
      have h1 : Quotient.mk'' fx = mkR1 p fx.1 hfx_in := rfl
      have h2 : Quotient.mk'' fy = mkR1 p fy.1 hfy_in := rfl
      rw [h1, h2, mkR1_eq_iff]
      intro q hq
      have := h q hq
      rwa [h1, h2, r1Coeff_mkR1, r1Coeff_mkR1] at this

private theorem r1Quot_ringHom_ext_w12 (p : ℕ) [Fact p.Prime] (f₁ f₂ : R1Quot p →+* R1Quot p)
    (hgen : ∀ n : ℕ,
      f₁ (monomR1 p (1 / (p : ℚ) ^ n) (by positivity) (isZInvP_inv_pow_w12 p n)) =
      f₂ (monomR1 p (1 / (p : ℚ) ^ n) (by positivity) (isZInvP_inv_pow_w12 p n))) :
    f₁ = f₂ := by
  apply RingHom.ext; intro x
  obtain ⟨M, hM⟩ := exists_inR1Layer p x
  rw [eq_sum_of_inR1Layer p M hM, map_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, map_mul, ringHom_mkScalar_w12 p f₁, ringHom_mkScalar_w12 p f₂, map_pow, map_pow]
  have heq : monomR1 p (1 / (p : ℚ) ^ M) (by positivity) ⟨1, M, by simp⟩ =
      monomR1 p (1 / (p : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w12 p M) := rfl
  rw [heq, hgen M]

private theorem monomR1_inv_pow_succ_pow_w12 (p n : ℕ) [Fact p.Prime] :
    monomR1 p (1 / (p : ℚ) ^ (n + 1)) (by positivity) (isZInvP_inv_pow_w12 p (n + 1)) ^ p =
    monomR1 p (1 / (p : ℚ) ^ n) (by positivity) (isZInvP_inv_pow_w12 p n) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [monomR1_pow_w12]; unfold monomR1; rw [mkR1_eq_iff]
  have heq : (p : ℚ) * (1 / (p : ℚ) ^ (n + 1)) = 1 / (p : ℚ) ^ n := by
    rw [pow_succ]; field_simp [hp_pos.ne', (pow_pos hp_pos n).ne']
  rw [heq]; exact truncEq_refl _

/-! ### Part 0A: Universal Nilpotent `c`-th Root Engine in Any Characteristic-`p` Ring -/

private theorem isUnit_of_mul_eq_one_w12 {R : Type*} [CommRing R] (a b : R) (h : a * b = 1) :
    IsUnit a :=
  ⟨⟨a, b, h, by rw [mul_comm]; exact h⟩, rfl⟩

private theorem hasLeadingVal_congr_w12 (p : ℕ) [Fact p.Prime] {q₁ q₂ : ℚ} {h1 : q₁ < 1}
    {h2 : q₂ < 1} (heq : q₁ = q₂) {x : R1Quot p} (hx : HasLeadingVal p q₁ h1 x) :
    HasLeadingVal p q₂ h2 x := by
  subst heq; exact hx

private theorem hasLeadingVal_mul_w12 (p : ℕ) [Fact p.Prime] {q₁ q₂ : ℚ}
    {h1 : q₁ < 1} {h2 : q₂ < 1} (hsum : q₁ + q₂ < 1) {x y : R1Quot p}
    (hx : HasLeadingVal p q₁ h1 x) (hy : HasLeadingVal p q₂ h2 y) :
    HasLeadingVal p (q₁ + q₂) hsum (x * y) ∧
    r1Coeff p (q₁ + q₂) hsum (x * y) = r1Coeff p q₁ h1 x * r1Coeff p q₂ h2 y := by
  obtain ⟨fx, hfx_eq⟩ := Quotient.exists_rep x
  obtain ⟨fy, hfy_eq⟩ := Quotient.exists_rep y
  have hfx : InR1 p fx.1 := fx.2
  have hfy : InR1 p fy.1 := fy.2
  have hmx : x = mkR1 p fx.1 hfx := hfx_eq.symm
  have hmy : y = mkR1 p fy.1 hfy := hfy_eq.symm
  have hx_lt : ∀ r < q₁, fx.1.coeff r = 0 := fun r hr => by
    have := hx.2 r hr; rwa [hmx, r1Coeff_mkR1] at this
  have hy_lt : ∀ r < q₂, fy.1.coeff r = 0 := fun r hr => by
    have := hy.2 r hr; rwa [hmy, r1Coeff_mkR1] at this
  have hx_ne : fx.1.coeff q₁ ≠ 0 := by have := hx.1; rwa [hmx, r1Coeff_mkR1] at this
  have hy_ne : fy.1.coeff q₂ ≠ 0 := by have := hy.1; rwa [hmy, r1Coeff_mkR1] at this
  have hcoeff_sum : r1Coeff p (q₁ + q₂) hsum (x * y) = fx.1.coeff q₁ * fy.1.coeff q₂ := by
    rw [hmx, hmy, ← mkR1_mul, r1Coeff_mkR1, HahnSeries.coeff_mul]
    have hmem : (q₁, q₂) ∈ Finset.antidiagonal fx.1.isPWO_support fy.1.isPWO_support (q₁ + q₂) := by
      rw [Finset.mem_antidiagonal]
      exact ⟨(HahnSeries.mem_support _ _).mpr hx_ne, (HahnSeries.mem_support _ _).mpr hy_ne, rfl⟩
    rw [Finset.sum_eq_single (q₁, q₂)]
    · intro pr hpr hne
      rw [Finset.mem_antidiagonal] at hpr
      by_cases h1lt : pr.1 < q₁
      · rw [hx_lt pr.1 h1lt, zero_mul]
      · by_cases h2lt : pr.2 < q₂
        · rw [hy_lt pr.2 h2lt, mul_zero]
        · exfalso; apply hne
          have he1 : pr.1 = q₁ := by linarith [hpr.2.2]
          have he2 : pr.2 = q₂ := by linarith [hpr.2.2]
          exact Prod.ext he1 he2
    · intro hnot; exact absurd hmem hnot
  have hcoeff_eq : r1Coeff p (q₁ + q₂) hsum (x * y) =
      r1Coeff p q₁ h1 x * r1Coeff p q₂ h2 y := by
    rw [hcoeff_sum, hmx, hmy, r1Coeff_mkR1, r1Coeff_mkR1]
  refine ⟨⟨by rw [hcoeff_sum]; exact mul_ne_zero hx_ne hy_ne, fun r hr => ?_⟩, hcoeff_eq⟩
  have hge := r1ValGe_mul p (fun s _ hs => hx.2 s hs) (fun s _ hs => hy.2 s hs)
  exact hge r (lt_trans hr hsum) hr

private theorem isUnit_one_add_of_nilpotent {R : Type*} [CommRing R] {w : R} {M : ℕ}
    (hw : w ^ M = 0) : IsUnit (1 + w) := by
  have hgeom : (1 + w) * (∑ j ∈ Finset.range M, (-w) ^ j) = 1 := by
    have h := geom_sum_mul (-w) M
    have hpow : (-w) ^ M = 0 := by rw [neg_pow, hw, mul_zero]
    calc (1 + w) * (∑ j ∈ Finset.range M, (-w) ^ j)
        = -((∑ j ∈ Finset.range M, (-w) ^ j) * (-w - 1)) := by ring
      _ = -((-w) ^ M - 1) := by rw [h]
      _ = 1 := by rw [hpow]; ring
  exact isUnit_of_mul_eq_one_w12 _ _ hgeom

private theorem isUnit_add_nilpotent {R : Type*} [CommRing R] {a w : R} {M : ℕ}
    (ha : IsUnit a) (hw : w ^ M = 0) : IsUnit (a + w) := by
  obtain ⟨u, rfl⟩ := ha
  have hnil : ((u⁻¹ : Rˣ) * w) ^ M = 0 := by rw [mul_pow, hw, mul_zero]
  have h1 : IsUnit (1 + (u⁻¹ : Rˣ) * w) := isUnit_one_add_of_nilpotent hnil
  have heq : (u : R) + w = (u : R) * (1 + (u⁻¹ : Rˣ) * w) := by
    rw [mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul]
  rw [heq]
  exact u.isUnit.mul h1

private theorem charP_natCast_isUnit {R : Type*} [CommRing R] {p c : ℕ}
    [hp : Fact p.Prime] [CharP R p] (hc : ¬ p ∣ c) : IsUnit (c : R) := by
  have hcz : (c : ZMod p) ≠ 0 := fun h => hc ((ZMod.natCast_eq_zero_iff c p).mp h)
  let γ : ZMod p := (c : ZMod p)⁻¹
  have hmul : (c : ZMod p) * γ = 1 := mul_inv_cancel₀ hcz
  have hnat : ((c * γ.val : ℕ) : ZMod p) = 1 := by
    push_cast; rwa [ZMod.natCast_zmod_val]
  have hmod : (c * γ.val) % p = 1 % p :=
    (ZMod.natCast_eq_natCast_iff' (c * γ.val) 1 p).mp (by simpa using hnat)
  have hmod1 : 1 % p = 1 := Nat.mod_eq_of_lt hp.out.one_lt
  rw [hmod1] at hmod
  have hdiv := Nat.div_add_mod (c * γ.val) p
  rw [hmod] at hdiv
  have hcast : ((c * γ.val : ℕ) : R) = 1 := by
    rw [← hdiv, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero R p, zero_mul, zero_add, Nat.cast_one]
  exact isUnit_of_mul_eq_one_w12 (c : R) (γ.val : R) (by simpa [Nat.cast_mul] using hcast)

private theorem binomial_sub_linear {R : Type*} [CommRing R] (S h : R) (c : ℕ) (hc : 1 ≤ c) :
    ∃ Q : R, (S + h) ^ c = S ^ c + (c : R) * S ^ (c - 1) * h + h ^ 2 * Q := by
  induction c with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact ⟨0, by simp⟩
    | succ m =>
      obtain ⟨Q, hQ⟩ := ih (by omega)
      refine ⟨S * Q + (m + 1 : ℕ) * S ^ m + h * Q, ?_⟩
      rw [pow_succ, hQ]
      have hm1 : m + 1 - 1 = m := by omega
      have hm2 : m + 1 + 1 - 1 = m + 1 := by omega
      rw [hm1, hm2]
      push_cast
      have hpow : S ^ m * S = S ^ (m + 1) := by rw [pow_succ]
      calc (S ^ (m + 1) + ((m : R) + 1) * S ^ m * h + h ^ 2 * Q) * (S + h)
          = S ^ (m + 1) * S + (S ^ (m + 1) + ((m : R) + 1) * (S ^ m * S)) * h +
              h ^ 2 * (S * Q + ((m : R) + 1) * S ^ m + h * Q) := by ring
        _ = S ^ (m + 1 + 1) + ((m : R) + 1 + 1) * S ^ (m + 1) * h +
              h ^ 2 * (S * Q + ((m : R) + 1) * S ^ m + h * Q) := by
            rw [← pow_succ S (m + 1), hpow]; ring

/-- **1-Line Uniqueness of Nilpotent `c`-th Roots (All Primes `p ≥ 2`, `p ∤ c`):**
In ANY char-`p` commutative ring `R`, if `X` is nilpotent, `p ∤ c`, and `u₁, u₂ ∈ 1 + (X)` satisfy
`u₁ ^ c = u₂ ^ c`, then `u₁ = u₂`! -/
theorem nilpotent_cth_root_unique {R : Type*} [CommRing R] {p c M : ℕ}
    [Fact p.Prime] [CharP R p] (hc : ¬ p ∣ c) {X u₁ u₂ : R} (hX : X ^ M = 0)
    (hu₁ : ∃ q₁, u₁ = 1 + X * q₁) (hu₂ : ∃ q₂, u₂ = 1 + X * q₂)
    (heq : u₁ ^ c = u₂ ^ c) : u₁ = u₂ := by
  have hc1 : 1 ≤ c := by
    by_contra h
    have h0 : c = 0 := by omega
    subst h0; exact hc (dvd_zero p)
  obtain ⟨q₁, rfl⟩ := hu₁
  obtain ⟨q₂, rfl⟩ := hu₂
  have hu1_unit : IsUnit (1 + X * q₁) :=
    isUnit_one_add_of_nilpotent (M := M) (by rw [mul_pow, hX, zero_mul])
  obtain ⟨v, hv⟩ := hu1_unit
  set δ : R := X * (q₂ - q₁) * (v⁻¹ : Rˣ)
  have hδ_nil : δ ^ M = 0 := by
    dsimp only [δ]; rw [mul_pow, mul_pow, hX, zero_mul, zero_mul]
  have h1δ : 1 + δ = (1 + X * q₂) * (v⁻¹ : Rˣ) := by
    dsimp only [δ]
    calc 1 + X * (q₂ - q₁) * (v⁻¹ : Rˣ)
        = (v : R) * (v⁻¹ : Rˣ) + (X * q₂ - X * q₁) * (v⁻¹ : Rˣ) := by rw [Units.mul_inv]; ring
      _ = ((1 + X * q₁) + (X * q₂ - X * q₁)) * (v⁻¹ : Rˣ) := by rw [hv]; ring
      _ = (1 + X * q₂) * (v⁻¹ : Rˣ) := by ring
  have hpow1 : (1 + δ) ^ c = 1 := by
    rw [h1δ, mul_pow, ← heq, ← hv, ← mul_pow, Units.mul_inv, one_pow]
  obtain ⟨Q, hQ⟩ := binomial_sub_linear (1 : R) δ c hc1
  rw [one_pow, one_pow, mul_one] at hQ
  have hfac : δ * ((c : R) + δ * Q) = 0 := by
    have h0 : (1 + δ) ^ c - 1 = 0 := sub_eq_zero.mpr hpow1
    rw [hQ] at h0
    calc δ * ((c : R) + δ * Q) = 1 + (c : R) * δ + δ ^ 2 * Q - 1 := by ring
      _ = 0 := h0
  have hunit : IsUnit ((c : R) + δ * Q) :=
    isUnit_add_nilpotent (charP_natCast_isUnit hc) (M := M) (by rw [mul_pow, hδ_nil, zero_mul])
  have hδ0 : δ = 0 := by
    obtain ⟨w, hw⟩ := hunit
    have h1 := congrArg (fun x : R => x * ((w⁻¹ : Rˣ) : R)) hfac
    rw [zero_mul, mul_assoc, ← hw, Units.mul_inv, mul_one] at h1
    exact h1
  have hsub0 : (1 + X * q₂) * (v⁻¹ : Rˣ) = 1 := by rw [← h1δ, hδ0, add_zero]
  have hmulv := congrArg (· * (v : R)) hsub0
  rw [one_mul, mul_assoc, Units.inv_mul, mul_one, hv] at hmulv
  exact hmulv.symm

/-- **Universal Existence & Uniqueness of Nilpotent `c`-th Roots (`(1 - X)^{1/c}` and `(1 - X)^{-1/c}`):**
For EVERY prime `p ≥ 2`, EVERY `c` with `¬ p ∣ c`, EVERY char-`p` commutative ring `R`,
and EVERY nilpotent `X : R` (`X ^ M = 0`):
1. There exists a UNIQUE `v ∈ 1 + (X)` solving `v ^ c = 1 - X`;
2. There exists a UNIQUE `u ∈ 1 + (X)` solving `u ^ c * (1 - X) = 1`! -/
theorem exists_unique_nilpotent_cth_root {R : Type*} [CommRing R] {p c M : ℕ}
    [Fact p.Prime] [CharP R p] (hc : ¬ p ∣ c) {X : R} (hX : X ^ M = 0) :
    (∃! v : R, (∃ q, v = 1 + X * q) ∧ v ^ c = 1 - X) ∧
    (∃! u : R, (∃ q, u = 1 + X * q) ∧ u ^ c * (1 - X) = 1) := by
  have hc1 : 1 ≤ c := by
    by_contra h
    have h0 : c = 0 := by omega
    subst h0; exact hc (dvd_zero p)
  obtain ⟨uc, huc⟩ := charP_natCast_isUnit (R := R) hc
  have hnewton : ∀ k : ℕ, ∃ S : R, (∃ q, S = 1 + X * q) ∧ X ^ (2 ^ k) ∣ (S ^ c - (1 - X)) := by
    intro k; induction k with
    | zero => exact ⟨1, ⟨0, by simp⟩, ⟨1, by ring⟩⟩
    | succ k ih =>
      obtain ⟨S, ⟨q, rfl⟩, ⟨t, ht⟩⟩ := ih
      have hS_unit : IsUnit (1 + X * q) :=
        isUnit_one_add_of_nilpotent (M := M) (by rw [mul_pow, hX, zero_mul])
      obtain ⟨uS, huS⟩ := hS_unit
      let r := (1 + X * q) ^ c - (1 - X)
      let h := -((uc⁻¹ : Rˣ) : R) * ((uS⁻¹ : Rˣ) : R) ^ (c - 1) * r
      have hr_eq : r = X ^ (2 ^ k) * t := ht
      have hdiv_h : X ^ (2 ^ k) ∣ h :=
        ⟨-((uc⁻¹ : Rˣ) : R) * ((uS⁻¹ : Rˣ) : R) ^ (c - 1) * t, by dsimp only [h]; rw [hr_eq]; ring⟩
      have hdiv_X_h : X ∣ h := dvd_trans (dvd_pow_self X (by positivity)) hdiv_h
      obtain ⟨qh, hqh⟩ := hdiv_X_h
      obtain ⟨Q, hQ⟩ := binomial_sub_linear (1 + X * q) h c hc1
      have hlin : (c : R) * (1 + X * q) ^ (c - 1) * h = -r := by
        dsimp only [h]
        have h1 : (c : R) * ((uc⁻¹ : Rˣ) : R) = 1 := by rw [← huc, Units.mul_inv]
        have h2 : (1 + X * q) ^ (c - 1) * ((uS⁻¹ : Rˣ) : R) ^ (c - 1) = 1 := by
          rw [← huS, ← mul_pow, Units.mul_inv, one_pow]
        calc (c : R) * (1 + X * q) ^ (c - 1) * (-((uc⁻¹ : Rˣ) : R) * ((uS⁻¹ : Rˣ) : R) ^ (c - 1) * r)
            = -(((c : R) * ((uc⁻¹ : Rˣ) : R)) *
                ((1 + X * q) ^ (c - 1) * ((uS⁻¹ : Rˣ) : R) ^ (c - 1)) * r) := by ring
          _ = -r := by rw [h1, h2]; ring
      refine ⟨(1 + X * q) + h, ⟨q + qh, by rw [hqh]; ring⟩, ?_⟩
      obtain ⟨th, hth⟩ := hdiv_h
      refine ⟨th ^ 2 * Q, ?_⟩
      have hsub : ((1 + X * q) + h) ^ c - (1 - X) = h ^ 2 * Q := by
        rw [hQ, hlin]; dsimp only [r]; ring
      rw [hsub, hth, mul_pow, ← pow_mul, show 2 ^ k * 2 = 2 ^ (k + 1) by rw [pow_succ]]
      ring
  obtain ⟨v, hv_form, hv_dvd⟩ := hnewton M
  have hX2M : X ^ (2 ^ M) = 0 := by
    have hle : M ≤ 2 ^ M := Nat.lt_two_pow_self.le
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd, pow_add, hX, zero_mul]
  have hv_eq : v ^ c = 1 - X := by
    obtain ⟨t, ht⟩ := hv_dvd
    rw [hX2M, zero_mul] at ht
    exact sub_eq_zero.mp ht
  have hv_uniq : ∀ v', (∃ q, v' = 1 + X * q) ∧ v' ^ c = 1 - X → v' = v := by
    intro v' ⟨hv'f, hv'e⟩
    exact nilpotent_cth_root_unique hc hX hv'f hv_form (by rw [hv'e, hv_eq])
  obtain ⟨qv, hqv⟩ := hv_form
  have h1X_unit : IsUnit (1 - X) := by
    rw [sub_eq_add_neg]
    exact isUnit_one_add_of_nilpotent (M := M) (w := -X) (by rw [neg_pow, hX, mul_zero])
  have hv_unit : IsUnit v := by
    rw [hqv]; exact isUnit_one_add_of_nilpotent (M := M) (by rw [mul_pow, hX, zero_mul])
  obtain ⟨uv, huv⟩ := hv_unit
  let u : R := (uv⁻¹ : Rˣ)
  have hu_form : ∃ qu, u = 1 + X * qu := by
    refine ⟨-qv * u, ?_⟩
    have h1 : v * u = 1 := by rw [← huv]; exact Units.mul_inv uv
    rw [hqv] at h1
    calc u = 1 + (1 + X * qv) * u - 1 - X * qv * u := by ring
      _ = 1 + 1 - 1 - X * qv * u := by rw [h1]
      _ = 1 + X * (-qv * u) := by ring
  have hu_eq : u ^ c * (1 - X) = 1 := by
    rw [← hv_eq, ← mul_pow, ← huv, Units.inv_mul, one_pow]
  refine ⟨⟨v, ⟨⟨qv, hqv⟩, hv_eq⟩, hv_uniq⟩, ⟨u, ⟨hu_form, hu_eq⟩, fun u' ⟨hu'f, hu'e⟩ => ?_⟩⟩
  have hpow_eq : u' ^ c = u ^ c := by
    obtain ⟨w1, hw1⟩ := h1X_unit
    have h1 : u' ^ c * (w1 : R) = u ^ c * (w1 : R) := by rw [hw1, hu'e, hu_eq]
    have h2 := congrArg (· * ((w1⁻¹ : Rˣ) : R)) h1
    simpa [mul_assoc] using h2
  exact nilpotent_cth_root_unique hc hX hu'f hu_form hpow_eq

/-- Chosen unique nilpotent `c`-th root `v ∈ 1 + (X)` solving `v ^ c = 1 - X`. -/
def nilpotentCthRoot {R : Type*} [CommRing R] (p c : ℕ) [Fact p.Prime] [CharP R p]
    (hc : ¬ p ∣ c) {X : R} (hX : ∃ M, X ^ M = 0) : R :=
  Classical.choose (exists_unique_nilpotent_cth_root hc (Classical.choose_spec hX)).1

theorem nilpotentCthRoot_spec {R : Type*} [CommRing R] (p c : ℕ) [Fact p.Prime] [CharP R p]
    (hc : ¬ p ∣ c) {X : R} (hX : ∃ M, X ^ M = 0) :
    (∃ q, nilpotentCthRoot p c hc hX = 1 + X * q) ∧
    (nilpotentCthRoot p c hc hX) ^ c = 1 - X :=
  (Classical.choose_spec (exists_unique_nilpotent_cth_root hc (Classical.choose_spec hX)).1).1

theorem nilpotentCthRoot_unique {R : Type*} [CommRing R] (p c : ℕ) [Fact p.Prime] [CharP R p]
    (hc : ¬ p ∣ c) {X : R} (hX : ∃ M, X ^ M = 0) {v : R}
    (hv1 : ∃ q, v = 1 + X * q) (hv2 : v ^ c = 1 - X) :
    v = nilpotentCthRoot p c hc hX :=
  (Classical.choose_spec (exists_unique_nilpotent_cth_root hc (Classical.choose_spec hX)).1).2 v ⟨hv1, hv2⟩

/-- Chosen unique nilpotent inverse `c`-th root `u ∈ 1 + (X)` solving `u ^ c * (1 - X) = 1`. -/
def nilpotentInvCthRoot {R : Type*} [CommRing R] (p c : ℕ) [Fact p.Prime] [CharP R p]
    (hc : ¬ p ∣ c) {X : R} (hX : ∃ M, X ^ M = 0) : R :=
  Classical.choose (exists_unique_nilpotent_cth_root hc (Classical.choose_spec hX)).2

theorem nilpotentInvCthRoot_spec {R : Type*} [CommRing R] (p c : ℕ) [Fact p.Prime] [CharP R p]
    (hc : ¬ p ∣ c) {X : R} (hX : ∃ M, X ^ M = 0) :
    (∃ q, nilpotentInvCthRoot p c hc hX = 1 + X * q) ∧
    (nilpotentInvCthRoot p c hc hX) ^ c * (1 - X) = 1 :=
  (Classical.choose_spec (exists_unique_nilpotent_cth_root hc (Classical.choose_spec hX)).2).1

theorem nilpotentInvCthRoot_unique {R : Type*} [CommRing R] (p c : ℕ) [Fact p.Prime] [CharP R p]
    (hc : ¬ p ∣ c) {X : R} (hX : ∃ M, X ^ M = 0) {u : R}
    (hu1 : ∃ q, u = 1 + X * q) (hu2 : u ^ c * (1 - X) = 1) :
    u = nilpotentInvCthRoot p c hc hX :=
  (Classical.choose_spec (exists_unique_nilpotent_cth_root hc (Classical.choose_spec hX)).2).2 u ⟨hu1, hu2⟩

/-- Automatic `p`-th root compatibility for `nilpotentCthRoot`:
if `X₁ ^ p = X₀`, then `(nilpotentCthRoot X₁) ^ p = nilpotentCthRoot X₀`! -/
theorem nilpotentCthRoot_pow_prime {R : Type*} [CommRing R] (p c : ℕ) [Fact p.Prime] [CharP R p]
    (hc : ¬ p ∣ c) {X₀ X₁ : R} (hX₀ : ∃ M, X₀ ^ M = 0) (hX₁ : ∃ M, X₁ ^ M = 0)
    (hpow : X₁ ^ p = X₀) :
    (nilpotentCthRoot p c hc hX₁) ^ p = nilpotentCthRoot p c hc hX₀ := by
  obtain ⟨⟨q, hq⟩, hvc⟩ := nilpotentCthRoot_spec p c hc hX₁
  apply nilpotentCthRoot_unique p c hc hX₀
  · refine ⟨q ^ p, ?_⟩
    rw [hq, add_pow_char, one_pow, mul_pow, hpow]
  · rw [← pow_mul, mul_comm p c, pow_mul, hvc, sub_pow_char, one_pow, hpow]

/-- Automatic `p`-th root compatibility for `nilpotentInvCthRoot`:
if `X₁ ^ p = X₀`, then `(nilpotentInvCthRoot X₁) ^ p = nilpotentInvCthRoot X₀`! -/
theorem nilpotentInvCthRoot_pow_prime {R : Type*} [CommRing R] (p c : ℕ) [Fact p.Prime] [CharP R p]
    (hc : ¬ p ∣ c) {X₀ X₁ : R} (hX₀ : ∃ M, X₀ ^ M = 0) (hX₁ : ∃ M, X₁ ^ M = 0)
    (hpow : X₁ ^ p = X₀) :
    (nilpotentInvCthRoot p c hc hX₁) ^ p = nilpotentInvCthRoot p c hc hX₀ := by
  obtain ⟨⟨q, hq⟩, huc⟩ := nilpotentInvCthRoot_spec p c hc hX₁
  apply nilpotentInvCthRoot_unique p c hc hX₀
  · refine ⟨q ^ p, ?_⟩
    rw [hq, add_pow_char, one_pow, mul_pow, hpow]
  · have h1 := congrArg (· ^ p) huc
    rw [mul_pow, one_pow, sub_pow_char, one_pow, hpow, ← pow_mul, mul_comm c p, pow_mul] at h1
    exact h1

/-! ### Part 0B: Pure-Ring `IsCritBetaElem p` & All-Prime Exact Artin–Schreier Kernel -/

private theorem tInvPR1_leadingVal_w12 (p : ℕ) [Fact p.Prime] :
    HasLeadingVal p (1 / (p : ℚ))
      (by
        have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
        have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
        rw [div_lt_one hp_pos]; exact hp_gt1) (tInvPR1 p) :=
  hasLeadingVal_congr_w12 p (by rw [pow_one]) (tInvPR1_leadingVal p)

private theorem isInvPElem_R1_hasLeadingVal_w12 (p : ℕ) [Fact p.Prime] {a : R1Quot p}
    (ha : IsInvPElem p (R1Quot p) a) :
    HasLeadingVal p (1 / (p : ℚ))
      (by
        have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
        have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
        rw [div_lt_one hp_pos]; exact hp_gt1) a := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h1p_lt1 : (1 : ℚ) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; exact hp_gt1
  obtain ⟨q, hq1, _, _, hlead⟩ := exists_leadingVal_of_ne_zero p ha.1
  have hq_ge : 1 / (p : ℚ) ≤ q := by
    have hge_pow : R1ValGe p 1 (a ^ p) := (r1ValGe_one_iff_eq_zero p).mpr ha.2.1
    have hge_a : R1ValGe p (1 / (p : ℚ)) a :=
      r1ValGe_of_pow_prime_valGe p le_rfl (by rwa [mul_one_div_cancel hp_pos.ne'])
    by_contra hlt; exact hlead.1 (hge_a q hq1 (not_le.mp hlt))
  have hq_le : q ≤ 1 / (p : ℚ) := by
    have hdvd : a ∣ tInvPR1 p := ha.2.2 (tInvPR1 p) (tInvPR1_pow_p_eq_zero p)
    rw [R1_dvd_iff_valGe] at hdvd
    have hge_t := hdvd.2 q hq1 hlead
    by_contra hlt
    exact (tInvPR1_leadingVal_w12 p).1 (hge_t _ h1p_lt1 (not_le.mp hlt))
  have hq_eq : q = 1 / (p : ℚ) := le_antisymm hq_le hq_ge
  subst hq_eq; exact hlead

/-- **Pure-Ring Predicate `IsCritBetaElem p R b`:**
Characterizes elements of exact critical Artin–Schreier coefficient valuation `(p - 1)/p`
purely in `L_ring`: `b ≠ 0`, `b ^ 2 = 0`, `b` annihilates all `y` with `y ^ p = 0`, and
`b` divides every element that annihilates all `y` with `y ^ p = 0`!
At `p = 2`, this coincides identically with `IsInvPElem 2 R`; for all primes `p ≥ 2`,
it contains `a ^ (p - 1)` for every `a ∈ IsInvPElem p R` and is the exact domain of the
single-valued pure-ring bijection `Φ_p ↔ Step_p`! -/
def IsCritBetaElem (p : ℕ) (R : Type*) [CommRing R] (b : R) : Prop :=
  b ≠ 0 ∧ b ^ 2 = 0 ∧ (∀ y : R, y ^ p = 0 → b * y = 0) ∧
    (∀ x : R, (∀ y : R, y ^ p = 0 → x * y = 0) → b ∣ x)

theorem isCritBetaElem_R1_iff_hasLeadingVal (p : ℕ) [Fact p.Prime] (b : R1Quot p) :
    IsCritBetaElem p (R1Quot p) b ↔
      HasLeadingVal p (((p : ℚ) - 1) / (p : ℚ))
        (by
          have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
          rw [div_lt_one hp_pos]; linarith) b := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hbeta_lt1 : ((p : ℚ) - 1) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; linarith
  have hmul_tInvP_zero : ∀ x : R1Quot p, x * tInvPR1 p = 0 → R1ValGe p (((p : ℚ) - 1) / (p : ℚ)) x := by
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0]; exact r1ValGe_zero p _
    · obtain ⟨qx, hqx1, _, _, hlx⟩ := exists_leadingVal_of_ne_zero p hx0
      have hge : ((p : ℚ) - 1) / (p : ℚ) ≤ qx := by
        by_contra hlt
        push Not at hlt
        have hsum_lt1 : qx + 1 / (p : ℚ) < 1 := by
          have : ((p : ℚ) - 1) / (p : ℚ) + 1 / (p : ℚ) = 1 := by field_simp [hp_pos.ne']; ring
          linarith
        have hlead_mul := (hasLeadingVal_mul_w12 p hsum_lt1 hlx (tInvPR1_leadingVal_w12 p)).1
        exact hlead_mul.1 (hx ▸ r1Coeff_zero p _ hsum_lt1)
      exact r1ValGe_mono p hge (fun r _ hr => hlx.2 r hr)
  constructor
  · rintro ⟨hbne, _, hann, hdiv⟩
    obtain ⟨q, hq1, _, _, hlead⟩ := exists_leadingVal_of_ne_zero p hbne
    have hq_ge : ((p : ℚ) - 1) / (p : ℚ) ≤ q := by
      have hval := hmul_tInvP_zero b (hann (tInvPR1 p) (tInvPR1_pow_p_eq_zero p))
      by_contra hlt; exact hlead.1 (hval q hq1 (not_le.mp hlt))
    have hbeta_nn : 0 ≤ ((p : ℚ) - 1) / (p : ℚ) := div_nonneg (by linarith) hp_pos.le
    have hbeta_zp : IsZInvP p (((p : ℚ) - 1) / (p : ℚ)) := ⟨(p : ℤ) - 1, 1, by push_cast; rw [pow_one]⟩
    let β := monomR1 p (((p : ℚ) - 1) / (p : ℚ)) hbeta_nn hbeta_zp
    have hβ_ann : ∀ y : R1Quot p, y ^ p = 0 → β * y = 0 := by
      intro y hy
      rw [← r1ValGe_one_iff_eq_zero p]
      have hy_ge : R1ValGe p (1 / (p : ℚ)) y :=
        r1ValGe_of_pow_prime_valGe p le_rfl (by
          rw [mul_one_div_cancel hp_pos.ne']; exact (r1ValGe_one_iff_eq_zero p).mpr hy)
      have hmul := r1ValGe_mul p (r1ValGe_of_monom_w12 p _ hbeta_nn hbeta_zp) hy_ge
      have hsum : ((p : ℚ) - 1) / (p : ℚ) + 1 / (p : ℚ) = 1 := by field_simp [hp_pos.ne']; ring
      rwa [hsum] at hmul
    have hdvd : b ∣ β := hdiv β hβ_ann
    rw [R1_dvd_iff_valGe] at hdvd
    have hβ_ge := hdvd.2 q hq1 hlead
    have hq_le : q ≤ ((p : ℚ) - 1) / (p : ℚ) := by
      by_contra hlt
      have hβ_coeff : r1Coeff p (((p : ℚ) - 1) / (p : ℚ)) hbeta_lt1 β = 1 := by
        dsimp only [β]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same]
      have h0 := hβ_ge _ hbeta_lt1 (not_le.mp hlt)
      rw [hβ_coeff] at h0; exact one_ne_zero h0
    have hq_eq : q = ((p : ℚ) - 1) / (p : ℚ) := le_antisymm hq_le hq_ge
    subst hq_eq; exact hlead
  · intro hlead
    have hb_ge : R1ValGe p (((p : ℚ) - 1) / (p : ℚ)) b := fun r _ hr => hlead.2 r hr
    refine ⟨fun h0 => hlead.1 (h0 ▸ r1Coeff_zero p _ hbeta_lt1), ?_, ?_, ?_⟩
    · rw [← r1ValGe_one_iff_eq_zero p]
      have hsq := r1ValGe_pow p hb_ge 2
      apply r1ValGe_mono p _ hsq
      push_cast
      have h1 : (p : ℚ) ≤ 2 * ((p : ℚ) - 1) := by linarith
      have h2 : (1 : ℚ) ≤ (2 * ((p : ℚ) - 1)) / (p : ℚ) := (one_le_div hp_pos).mpr h1
      have h3 : (2 : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) = (2 * ((p : ℚ) - 1)) / (p : ℚ) := by ring
      linarith
    · intro y hy
      rw [← r1ValGe_one_iff_eq_zero p]
      have hy_ge : R1ValGe p (1 / (p : ℚ)) y :=
        r1ValGe_of_pow_prime_valGe p le_rfl (by
          rw [mul_one_div_cancel hp_pos.ne']; exact (r1ValGe_one_iff_eq_zero p).mpr hy)
      have hmul := r1ValGe_mul p hb_ge hy_ge
      have hsum : ((p : ℚ) - 1) / (p : ℚ) + 1 / (p : ℚ) = 1 := by field_simp [hp_pos.ne']; ring
      rwa [hsum] at hmul
    · intro x hx
      rw [R1_dvd_iff_valGe]
      refine ⟨fun h0 => (hlead.1 (h0 ▸ r1Coeff_zero p _ hbeta_lt1)).elim, fun a ha1 halead => ?_⟩
      rw [leadingVal_unique p halead hlead]
      exact hmul_tInvP_zero x (hx (tInvPR1 p) (tInvPR1_pow_p_eq_zero p))

theorem isCritBetaElem_R1_of_isInvPElem_pow (p : ℕ) [Fact p.Prime] {a : R1Quot p}
    (ha : IsInvPElem p (R1Quot p) a) : IsCritBetaElem p (R1Quot p) (a ^ (p - 1)) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  rw [isCritBetaElem_R1_iff_hasLeadingVal]
  have hla := isInvPElem_R1_hasLeadingVal_w12 p ha
  have hpow : ∀ k : ℕ, (hk : (k : ℚ) * (1 / (p : ℚ)) < 1) →
      HasLeadingVal p ((k : ℚ) * (1 / (p : ℚ))) hk (a ^ k) := by
    intro k hk; induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, pow_zero]
      exact ⟨by
        change r1Coeff p 0 one_pos (mkR1 p 1 (inR1_one p)) ≠ 0
        rw [r1Coeff_mkR1]; simp, fun r hr => by
          change r1Coeff p r (lt_trans hr one_pos) (mkR1 p 1 (inR1_one p)) = 0
          rw [r1Coeff_mkR1]; change (HahnSeries.single (0 : ℚ) (1 : ZMod p)).coeff r = 0
          rw [HahnSeries.coeff_single, ite_eq_right (ne_of_lt hr)]⟩
    | succ k ih =>
      have hk_prev : (k : ℚ) * (1 / (p : ℚ)) < 1 := by
        have h1 : (0 : ℚ) < 1 / (p : ℚ) := by positivity
        push_cast at hk; linarith
      have hsum : (k : ℚ) * (1 / (p : ℚ)) + 1 / (p : ℚ) < 1 := by push_cast at hk; linarith
      have hmul := (hasLeadingVal_mul_w12 p hsum (ih hk_prev) hla).1
      rw [pow_succ]
      exact hasLeadingVal_congr_w12 p (by push_cast; ring) hmul
  have hlt : ((p - 1 : ℕ) : ℚ) * (1 / (p : ℚ)) < 1 := by
    rw [Nat.cast_sub hp1, Nat.cast_one, mul_one_div, div_lt_one hp_pos]; linarith
  exact hasLeadingVal_congr_w12 p (by rw [Nat.cast_sub hp1, Nat.cast_one]; ring) (hpow (p - 1) hlt)

theorem isCritBetaElem_R1_of_asExtEmbed (p : ℕ) [Fact p.Prime] {b : R1Quot p}
    (hb : IsCritBetaElem p (R1Quot p) b) : IsCritBetaElem p (R1Quot p) (asExtEmbed p b) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hbeta_lt1 : ((p : ℚ) - 1) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; linarith
  rw [isCritBetaElem_R1_iff_hasLeadingVal] at hb ⊢
  obtain ⟨u, hu⟩ : ∃ u : (R1Quot p)ˣ, b = (u : R1Quot p) * (tInvPR1 p) ^ (p - 1) := by
    have hbeta := (isCritBetaElem_R1_iff_hasLeadingVal p ((tInvPR1 p) ^ (p - 1))).mp
      (isCritBetaElem_R1_of_isInvPElem_pow p (tInvPR1_isInvPElem p))
    have hd1 : (tInvPR1 p) ^ (p - 1) ∣ b := by
      rw [R1_dvd_iff_valGe]
      refine ⟨fun h0 => (hbeta.1 (h0 ▸ r1Coeff_zero p _ hbeta_lt1)).elim, fun q hq1 hq => ?_⟩
      rw [leadingVal_unique p hq hbeta]; exact fun r _ hr => hb.2 r hr
    obtain ⟨w, hw⟩ := hd1
    have hw_lead : HasLeadingVal p 0 one_pos w := by
      refine ⟨?_, fun r hr => r1ValGe_zero_all p w r (lt_trans hr one_pos) hr⟩
      intro h0
      have hpos : ∃ qw > 0, R1ValGe p qw w := by
        by_cases hw0 : w = 0
        · exact ⟨1 / 2, by norm_num, by rw [hw0]; exact r1ValGe_zero p _⟩
        · obtain ⟨qw, hqw1, hqw0, _, hlw⟩ := exists_leadingVal_of_ne_zero p hw0
          have hqw_pos : 0 < qw := lt_of_le_of_ne hqw0 (fun heq => hlw.1 (heq ▸ h0))
          exact ⟨qw, hqw_pos, fun r _ hr => hlw.2 r hr⟩
      obtain ⟨qw, hqw_pos, hqw_ge⟩ := hpos
      have hmul := r1ValGe_mul p (fun r _ hr => hbeta.2 r hr) hqw_ge
      rw [← hw] at hmul
      exact hb.1 (hmul _ hbeta_lt1 (by linarith))
    have hc0 : r1Coeff p 0 one_pos w ≠ 0 := hw_lead.1
    let c0 := r1Coeff p 0 one_pos w
    let w' := mkScalar p c0⁻¹ * w - 1
    have hw'_pos : ∃ q > 0, R1ValGe p q w' := by
      by_cases h0 : w' = 0
      · exact ⟨1 / 2, by norm_num, by rw [h0]; exact r1ValGe_zero p _⟩
      · obtain ⟨qw, hqw1, hqw0, _, hlw⟩ := exists_leadingVal_of_ne_zero p h0
        have hqw_ne : qw ≠ 0 := by
          intro hq0; subst hq0
          apply hlw.1
          dsimp only [w']
          rw [r1Coeff_sub, r1Coeff_mkScalar_mul_w12, inv_mul_cancel₀ hc0]
          change (1 : ZMod p) - r1Coeff p 0 one_pos (mkR1 p 1 (inR1_one p)) = 0
          rw [r1Coeff_mkR1]; simp
        exact ⟨qw, lt_of_le_of_ne hqw0 hqw_ne.symm, fun r _ hr => hlw.2 r hr⟩
    obtain ⟨qw, hqw_pos, hqw_ge⟩ := hw'_pos
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / qw)
    have hnil : w' ^ M = 0 := by
      rw [← r1ValGe_one_iff_eq_zero p]
      apply r1ValGe_mono p _ (r1ValGe_pow p hqw_ge M)
      linarith [(div_lt_iff₀ hqw_pos).mp hM]
    have hunit1 : IsUnit (1 + w') := isUnit_one_add_of_nilpotent hnil
    have hunit_c0 : IsUnit (mkScalar p c0) :=
      isUnit_of_mul_eq_one_w12 _ (mkScalar p c0⁻¹) (by rw [← mkScalar_mul, mul_inv_cancel₀ hc0, mkScalar_one])
    have hw_eq : w = mkScalar p c0 * (1 + w') := by
      dsimp only [w']
      calc w = (mkScalar p c0 * mkScalar p c0⁻¹) * w := by
              rw [← mkScalar_mul, mul_inv_cancel₀ hc0, mkScalar_one, one_mul]
        _ = mkScalar p c0 * (1 + (mkScalar p c0⁻¹ * w - 1)) := by ring
    obtain ⟨u, hu_eq⟩ := hw_eq ▸ hunit_c0.mul hunit1
    exact ⟨u, by rw [hw, ← hu_eq, mul_comm]⟩
  rw [hu, map_mul, map_pow]
  have h1 := (isCritBetaElem_R1_iff_hasLeadingVal p ((asExtEmbed p (tInvPR1 p)) ^ (p - 1))).mp
    (isCritBetaElem_R1_of_isInvPElem_pow p (asExtIter_isInvPElem p 1 (tInvPR1_isInvPElem p)))
  have hu_unit : IsUnit (asExtEmbed p (u : R1Quot p)) := u.isUnit.map (asExtEmbed p)
  have hunit_lead : ∀ v : (R1Quot p)ˣ, HasLeadingVal p 0 one_pos (v : R1Quot p) := by
    intro v
    have hv_ne : (v : R1Quot p) ≠ 0 := by
      intro h0
      have hmul := Units.mul_inv v
      rw [h0, zero_mul] at hmul
      have hc := congrArg (r1Coeff p 0 one_pos) hmul
      rw [r1Coeff_zero] at hc
      change (0 : ZMod p) = r1Coeff p 0 one_pos (mkR1 p 1 (inR1_one p)) at hc
      rw [r1Coeff_mkR1] at hc; simp at hc
    refine ⟨?_, fun r hr => r1ValGe_zero_all p _ r (lt_trans hr one_pos) hr⟩
    intro h0
    have hpos : ∃ q > 0, R1ValGe p q (v : R1Quot p) := by
      obtain ⟨qv, hqv1, hqv0, _, hlv⟩ := exists_leadingVal_of_ne_zero p hv_ne
      exact ⟨qv, lt_of_le_of_ne hqv0 (fun heq => hlv.1 (heq ▸ h0)), fun r _ hr => hlv.2 r hr⟩
    obtain ⟨qv, hqv_pos, hqv_ge⟩ := hpos
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / qv)
    have hnil : (v : R1Quot p) ^ M = 0 := by
      rw [← r1ValGe_one_iff_eq_zero p]
      apply r1ValGe_mono p _ (r1ValGe_pow p hqv_ge M)
      linarith [(div_lt_iff₀ hqv_pos).mp hM]
    have hmul := congrArg (· * ((v⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ M) hnil
    rw [← mul_pow, Units.mul_inv, one_pow, zero_mul] at hmul
    have hc := congrArg (r1Coeff p 0 one_pos) hmul
    rw [r1Coeff_zero] at hc
    change r1Coeff p 0 one_pos (mkR1 p 1 (inR1_one p)) = 0 at hc
    rw [r1Coeff_mkR1] at hc; simp at hc
  obtain ⟨v, hv⟩ := hu_unit
  rw [← hv]
  exact hasLeadingVal_congr_w12 p (zero_add _)
    (hasLeadingVal_mul_w12 p (by linarith) (hunit_lead v) h1).1

theorem isCritBetaElem_R1_of_asExtIter (p : ℕ) [Fact p.Prime] (K : ℕ) {b : R1Quot p}
    (hb : IsCritBetaElem p (R1Quot p) b) : IsCritBetaElem p (R1Quot p) (asExtIter p K b) := by
  induction K with
  | zero => simpa [asExtIter_zero] using hb
  | succ K ih => rw [asExtIter_succ]; exact isCritBetaElem_R1_of_asExtEmbed p ih

theorem isCritBetaElem_toRCrit (p : ℕ) [Fact p.Prime] (n : ℕ) {b : R1Quot p}
    (hb : IsCritBetaElem p (R1Quot p) b) : IsCritBetaElem p (RCrit p) (toRCrit p n b) := by
  refine ⟨fun h0 => hb.1 (toRCrit_injective p n (by rw [map_zero]; exact h0)),
    by rw [← map_pow, hb.2.1, map_zero], ?_, ?_⟩
  · intro y hy
    obtain ⟨ny, uy, rfl⟩ := exists_toRCrit p y
    let N := max n ny
    have h1 : toRCrit p n b = toRCrit p N (asExtIter p (N - n) b) := by
      change mkRCrit p n b = mkRCrit p N _; rw [mkRCrit_eq_iff]
      exact ⟨N, le_max_left _ _, le_rfl, by simp [asExtIter_zero]⟩
    have h2 : toRCrit p ny uy = toRCrit p N (asExtIter p (N - ny) uy) := by
      change mkRCrit p ny uy = mkRCrit p N _; rw [mkRCrit_eq_iff]
      exact ⟨N, le_max_right _ _, le_rfl, by simp [asExtIter_zero]⟩
    rw [h1, h2, ← map_mul]
    have huy0 : (asExtIter p (N - ny) uy) ^ p = 0 :=
      toRCrit_injective p N (by rw [map_pow, ← h2, hy, map_zero])
    rw [(isCritBetaElem_R1_of_asExtIter p (N - n) hb).2.2.1 _ huy0, map_zero]
  · intro x hx
    obtain ⟨nx, ux, rfl⟩ := exists_toRCrit p x
    let N := max n nx
    have h1 : toRCrit p n b = toRCrit p N (asExtIter p (N - n) b) := by
      change mkRCrit p n b = mkRCrit p N _; rw [mkRCrit_eq_iff]
      exact ⟨N, le_max_left _ _, le_rfl, by simp [asExtIter_zero]⟩
    have h2 : toRCrit p nx ux = toRCrit p N (asExtIter p (N - nx) ux) := by
      change mkRCrit p nx ux = mkRCrit p N _; rw [mkRCrit_eq_iff]
      exact ⟨N, le_max_right _ _, le_rfl, by simp [asExtIter_zero]⟩
    rw [h1, h2, toRCrit_preserves_dvd]
    refine (isCritBetaElem_R1_of_asExtIter p (N - n) hb).2.2.2 _ fun y hy => ?_
    apply toRCrit_injective p N
    rw [map_mul, map_zero, ← h2]
    exact hx (toRCrit p N y) (by rw [← map_pow, hy, map_zero])

theorem isCritBetaElem_R1_of_toRCrit (p n : ℕ) [Fact p.Prime] {b : R1Quot p}
    (hb : IsCritBetaElem p (RCrit p) (toRCrit p n b)) : IsCritBetaElem p (R1Quot p) b := by
  refine ⟨fun h0 => hb.1 (by rw [h0, map_zero]),
    toRCrit_injective p n (by rw [map_pow, hb.2.1, map_zero]), ?_, ?_⟩
  · intro y hy
    apply toRCrit_injective p n
    rw [map_mul, map_zero]
    exact hb.2.2.1 (toRCrit p n y) (by rw [← map_pow, hy, map_zero])
  · intro x hx
    rw [← toRCrit_preserves_dvd p n b x]
    refine hb.2.2.2 (toRCrit p n x) fun y hy => ?_
    obtain ⟨ny, uy, rfl⟩ := exists_toRCrit p y
    let N := max n ny
    have h1 : toRCrit p n x = toRCrit p N (asExtIter p (N - n) x) := by
      change mkRCrit p n x = mkRCrit p N _; rw [mkRCrit_eq_iff]
      exact ⟨N, le_max_left _ _, le_rfl, by simp [asExtIter_zero]⟩
    have h2 : toRCrit p ny uy = toRCrit p N (asExtIter p (N - ny) uy) := by
      change mkRCrit p ny uy = mkRCrit p N _; rw [mkRCrit_eq_iff]
      exact ⟨N, le_max_right _ _, le_rfl, by simp [asExtIter_zero]⟩
    rw [h1, h2, ← map_mul]
    have huy0 : (asExtIter p (N - ny) uy) ^ p = 0 :=
      toRCrit_injective p N (by rw [map_pow, ← h2, hy, map_zero])
    have hβ_dvd : (tInvPR1 p) ^ (p - 1) ∣ x :=
      (isCritBetaElem_R1_of_isInvPElem_pow p (tInvPR1_isInvPElem p)).2.2.2 x hx
    obtain ⟨q, rfl⟩ := hβ_dvd
    have hβ_iter := isCritBetaElem_R1_of_asExtIter p (N - n)
      (isCritBetaElem_R1_of_isInvPElem_pow p (tInvPR1_isInvPElem p))
    have hzero : asExtIter p (N - n) (tInvPR1 p ^ (p - 1) * q) * asExtIter p (N - ny) uy = 0 := by
      rw [map_mul, mul_assoc, mul_comm (asExtIter p (N - n) q), ← mul_assoc,
        hβ_iter.2.2.1 _ huy0, zero_mul]
    rw [hzero, map_zero]

/-- At `p = 2`, `IsCritBetaElem 2` coincides identically with `IsInvPElem 2` in both `R1Quot 2` and `RCrit 2`! -/
theorem isCritBetaElem_iff_isInv2_R1_and_RCrit :
    (∀ b : R1Quot 2, IsCritBetaElem 2 (R1Quot 2) b ↔ IsInvPElem 2 (R1Quot 2) b) ∧
    (∀ b : RCrit 2, IsCritBetaElem 2 (RCrit 2) b ↔ IsInvPElem 2 (RCrit 2) b) := by
  have hR1 : ∀ b : R1Quot 2, IsCritBetaElem 2 (R1Quot 2) b ↔ IsInvPElem 2 (R1Quot 2) b := by
    intro b; constructor
    · intro hb
      rw [isCritBetaElem_R1_iff_hasLeadingVal] at hb
      have hb' : HasLeadingVal 2 (1 / 2) (by norm_num) b :=
        hasLeadingVal_congr_w12 2 (by norm_num) hb
      refine ⟨fun h0 => hb'.1 (h0 ▸ r1Coeff_zero 2 _ _), ?_, fun y hy => ?_⟩
      · rw [← r1ValGe_one_iff_eq_zero 2]
        have hsq := r1ValGe_pow 2 (fun r _ hr => hb'.2 r hr) 2
        exact r1ValGe_mono 2 (by norm_num) hsq
      · rw [R1_dvd_iff_valGe]
        refine ⟨fun h0 => (hb'.1 (h0 ▸ r1Coeff_zero 2 _ _)).elim, fun q hq1 hq => ?_⟩
        rw [leadingVal_unique 2 hq hb']
        exact r1ValGe_of_pow_prime_valGe 2 le_rfl (by
          simpa using (r1ValGe_one_iff_eq_zero 2).mpr hy)
    · intro hb
      simpa [pow_one] using isCritBetaElem_R1_of_isInvPElem_pow 2 hb
  refine ⟨hR1, fun b => ?_⟩
  obtain ⟨n, u, rfl⟩ := exists_toRCrit 2 b
  constructor
  · intro hb
    have hu := (hR1 u).mp (isCritBetaElem_R1_of_toRCrit 2 n hb)
    refine ⟨fun h0 => hu.1 (toRCrit_injective 2 n (by rw [map_zero]; exact h0)),
      by rw [← map_pow, hu.2.1, map_zero], fun y hy => ?_⟩
    obtain ⟨ny, uy, rfl⟩ := exists_toRCrit 2 y
    let N := max n ny
    have h1 : toRCrit 2 n u = toRCrit 2 N (asExtIter 2 (N - n) u) := by
      change mkRCrit 2 n u = mkRCrit 2 N _; rw [mkRCrit_eq_iff]
      exact ⟨N, le_max_left _ _, le_rfl, by simp [asExtIter_zero]⟩
    have h2 : toRCrit 2 ny uy = toRCrit 2 N (asExtIter 2 (N - ny) uy) := by
      change mkRCrit 2 ny uy = mkRCrit 2 N _; rw [mkRCrit_eq_iff]
      exact ⟨N, le_max_right _ _, le_rfl, by simp [asExtIter_zero]⟩
    rw [h1, h2, toRCrit_preserves_dvd]
    have huy0 : (asExtIter 2 (N - ny) uy) ^ 2 = 0 :=
      toRCrit_injective 2 N (by rw [map_pow, ← h2, hy, map_zero])
    exact (asExtIter_isInvPElem 2 (N - n) hu).2.2 _ huy0
  · intro hb
    exact isCritBetaElem_toRCrit 2 n ((hR1 u).mpr (isInvPElem_R1_of_toRCrit 2 n hb))

/-- **All-Prime Exact `IsCritBetaElem` Artin–Schreier Kernel (`R1Quot p` & `RCrit p`):**
For EVERY prime `p ≥ 2` and EVERY `b ∈ IsCritBetaElem p`, `z ^ p - b * z = 0 ↔ z ^ p = 0`! -/
theorem asOp_beta_ker_eq_pow_p_R1 (p : ℕ) [Fact p.Prime] {b : R1Quot p}
    (hb : IsCritBetaElem p (R1Quot p) b) (z : R1Quot p) :
    z ^ p - b * z = 0 ↔ z ^ p = 0 := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hlb := (isCritBetaElem_R1_iff_hasLeadingVal p b).mp hb
  constructor
  · intro hker
    have hpow_eq : z ^ p = b * z := sub_eq_zero.mp hker
    by_cases hz0 : z = 0
    · rw [hz0, zero_pow (Fact.out : p.Prime).ne_zero]
    · obtain ⟨qz, hqz1, hqz0, _, hlz⟩ := exists_leadingVal_of_ne_zero p hz0
      have hqz_ge : 1 / (p : ℚ) ≤ qz := by
        by_contra hlt; push Not at hlt
        have hpqz_lt1 : (p : ℚ) * qz < 1 := by
          have := mul_lt_mul_of_pos_left hlt hp_pos
          rwa [mul_one_div_cancel hp_pos.ne'] at this
        have hrhs_ge : R1ValGe p (((p : ℚ) - 1) / (p : ℚ) + qz) (b * z) :=
          r1ValGe_mul p (fun r _ hr => hlb.2 r hr) (fun r _ hr => hlz.2 r hr)
        have hstrict : (p : ℚ) * qz < ((p : ℚ) - 1) / (p : ℚ) + qz := by
          have h1 : ((p : ℚ) - 1) * qz < ((p : ℚ) - 1) * (1 / (p : ℚ)) :=
            mul_lt_mul_of_pos_left hlt (by linarith)
          have h2 : ((p : ℚ) - 1) * (1 / (p : ℚ)) = ((p : ℚ) - 1) / (p : ℚ) := by ring
          linarith
        have hzp0 : r1Coeff p ((p : ℚ) * qz) hpqz_lt1 (z ^ p) = 0 := by
          rw [hpow_eq]; exact hrhs_ge _ hpqz_lt1 hstrict
        have hlead_zp : HasLeadingVal p ((p : ℚ) * qz) hpqz_lt1 (z ^ p) := by
          have hiter : ∀ k : ℕ, (hk : (k : ℚ) * qz < 1) → HasLeadingVal p ((k : ℚ) * qz) hk (z ^ k) := by
            intro k hk; induction k with
            | zero =>
              simp only [Nat.cast_zero, zero_mul, pow_zero]
              exact ⟨by change r1Coeff p 0 one_pos (mkR1 p 1 (inR1_one p)) ≠ 0; rw [r1Coeff_mkR1]; simp,
                fun r hr => by
                  change r1Coeff p r (lt_trans hr one_pos) (mkR1 p 1 (inR1_one p)) = 0
                  rw [r1Coeff_mkR1]; change (HahnSeries.single (0 : ℚ) (1 : ZMod p)).coeff r = 0
                  rw [HahnSeries.coeff_single, ite_eq_right (ne_of_lt hr)]⟩
            | succ k ih =>
              have hk_prev : (k : ℚ) * qz < 1 := by push_cast at hk; linarith
              have hsum : (k : ℚ) * qz + qz < 1 := by push_cast at hk; linarith
              have hmul := (hasLeadingVal_mul_w12 p hsum (ih hk_prev) hlz).1
              rw [pow_succ]
              exact hasLeadingVal_congr_w12 p (by push_cast; ring) hmul
          exact hiter p hpqz_lt1
        exact hlead_zp.1 hzp0
      rw [← r1ValGe_one_iff_eq_zero p]
      exact r1ValGe_mono p (by
        have := mul_le_mul_of_nonneg_left hqz_ge hp_pos.le
        rwa [mul_one_div_cancel hp_pos.ne'] at this)
        (r1ValGe_pow p (fun r _ hr => hlz.2 r hr) p)
  · intro hz0; rw [hz0, hb.2.2.1 z hz0, sub_zero]

theorem asOp_beta_ker_eq_pow_p_RCrit (p : ℕ) [Fact p.Prime] {b : RCrit p}
    (hb : IsCritBetaElem p (RCrit p) b) (z : RCrit p) :
    z ^ p - b * z = 0 ↔ z ^ p = 0 := by
  obtain ⟨nb, ub, rfl⟩ := exists_toRCrit p b
  obtain ⟨nz, uz, rfl⟩ := exists_toRCrit p z
  let N := max nb nz
  have h1 : toRCrit p nb ub = toRCrit p N (asExtIter p (N - nb) ub) := by
    change mkRCrit p nb ub = mkRCrit p N _; rw [mkRCrit_eq_iff]
    exact ⟨N, le_max_left _ _, le_rfl, by simp [asExtIter_zero]⟩
  have h2 : toRCrit p nz uz = toRCrit p N (asExtIter p (N - nz) uz) := by
    change mkRCrit p nz uz = mkRCrit p N _; rw [mkRCrit_eq_iff]
    exact ⟨N, le_max_right _ _, le_rfl, by simp [asExtIter_zero]⟩
  rw [h1, h2]
  rw [h1] at hb
  have hub := isCritBetaElem_R1_of_toRCrit p N hb
  constructor
  · intro h
    have h0 : (asExtIter p (N - nz) uz) ^ p = 0 :=
      (asOp_beta_ker_eq_pow_p_R1 p hub _).mp (toRCrit_injective p N (by
        rw [map_sub, map_pow, map_mul, map_zero]; exact h))
    rw [← map_pow, h0, map_zero]
  · intro hz0; rw [hz0, hb.2.2.1 _ hz0, sub_zero]

/-- **All-Prime Exact Artin–Schreier Kernel in `R1Quot p`:**
For EVERY prime `p ≥ 2`, EVERY `a ∈ IsInvPElem p (R1Quot p)`, and EVERY `z : R1Quot p`:
`z ^ p - a ^ (p - 1) * z = 0 ↔ a ∣ z`! -/
theorem asOp_ker_eq_dvd_R1 (p : ℕ) [Fact p.Prime] {a : R1Quot p}
    (ha : IsInvPElem p (R1Quot p) a) (z : R1Quot p) :
    z ^ p - a ^ (p - 1) * z = 0 ↔ a ∣ z := by
  rw [asOp_beta_ker_eq_pow_p_R1 p (isCritBetaElem_R1_of_isInvPElem_pow p ha)]
  exact ⟨ha.2.2 z, fun ⟨q, hq⟩ => by rw [hq, mul_pow, ha.2.1, zero_mul]⟩

/-- **All-Prime Exact Artin–Schreier Kernel in `RCrit p`:**
For EVERY prime `p ≥ 2`, EVERY `a ∈ IsInvPElem p (RCrit p)`, and EVERY `z : RCrit p`:
`z ^ p - a ^ (p - 1) * z = 0 ↔ a ∣ z`! -/
theorem asOp_ker_eq_dvd_RCrit (p : ℕ) [Fact p.Prime] {a : RCrit p}
    (ha : IsInvPElem p (RCrit p) a) (z : RCrit p) :
    z ^ p - a ^ (p - 1) * z = 0 ↔ a ∣ z := by
  obtain ⟨na, ua, rfl⟩ := exists_toRCrit p a
  have hua := isInvPElem_R1_of_toRCrit p na ha
  have hbeta : IsCritBetaElem p (RCrit p) (toRCrit p na ua ^ (p - 1)) := by
    rw [← map_pow]; exact isCritBetaElem_toRCrit p na (isCritBetaElem_R1_of_isInvPElem_pow p hua)
  rw [asOp_beta_ker_eq_pow_p_RCrit p hbeta]
  exact ⟨ha.2.2 z, fun ⟨q, hq⟩ => by rw [hq, mul_pow, ha.2.1, zero_mul]⟩

end Section0Engine

/-! ## Section 1 (Target 3B — Part 1): Production Integration of All-Prime `W_2 / C_{p^2}` & Higher-Conductor `R_c` Non-Splitting -/

section AllPrimeW2AndRcNonSplitting

open Polynomial BigOperators

/-- In `(ZMod p)[X]` (`p` prime), the `n`-th coefficient of `f ^ p` is `f.coeff (n / p)` if `p ∣ n`
and `0` otherwise. -/
theorem coeff_pow_prime_zmod {p : ℕ} [hp : Fact p.Prime] (f : Polynomial (ZMod p)) (n : ℕ) :
    (f ^ p).coeff n = if p ∣ n then f.coeff (n / p) else 0 := by
  induction f using Polynomial.induction_on' generalizing n with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [add_pow_char, Polynomial.coeff_add, ih₁, ih₂, Polynomial.coeff_add]
    split_ifs <;> simp
  | monomial k a =>
    rw [Polynomial.monomial_pow, ZMod.pow_card, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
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

private lemma poly_coeff_finset_sum_w12 {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (F : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, F i).coeff n = ∑ i ∈ s, (F i).coeff n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-- The Artin–Schreier ray projection `asRay p N f := ∑_{j=0}^{deg f} f.coeff (N * p^j)` in `ZMod p`. -/
def asRay (p N : ℕ) (f : Polynomial (ZMod p)) : ZMod p :=
  ∑ j ∈ Finset.range (f.natDegree + 1), f.coeff (N * p ^ j)

private lemma lt_mul_pow_of_le_w12 {p N j : ℕ} (hp : 2 ≤ p) (hN : 1 ≤ N) :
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
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  have hlt := lt_mul_pow_of_le_w12 hp.out.two_le hN (j := j)
  omega

theorem asRay_add {p N : ℕ} [Fact p.Prime] (hN : 1 ≤ N)
    (f g : Polynomial (ZMod p)) :
    asRay p N (f + g) = asRay p N f + asRay p N g := by
  set M := max f.natDegree g.natDegree + 1
  have hfg : (f + g).natDegree + 1 ≤ M := by
    have := Polynomial.natDegree_add_le f g; omega
  rw [asRay_eq_sum_range M hN (f + g) hfg,
      asRay_eq_sum_range M hN f (by omega),
      asRay_eq_sum_range M hN g (by omega),
      ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => Polynomial.coeff_add f g _

theorem asRay_C_mul {p N : ℕ} [Fact p.Prime] (hN : 1 ≤ N)
    (c : ZMod p) (f : Polynomial (ZMod p)) :
    asRay p N (Polynomial.C c * f) = c * asRay p N f := by
  set M := f.natDegree + 1
  have hcf : (Polynomial.C c * f).natDegree + 1 ≤ M := by
    have := Polynomial.natDegree_C_mul_le c f; omega
  rw [asRay_eq_sum_range M hN (Polynomial.C c * f) hcf,
      asRay_eq_sum_range M hN f le_rfl,
      Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Polynomial.coeff_C_mul f

theorem asRay_zero {p N : ℕ} : asRay p N (0 : Polynomial (ZMod p)) = 0 := by
  simp [asRay]

theorem asRay_sum {p N : ℕ} [Fact p.Prime] (hN : 1 ≤ N)
    {ι : Type*} (s : Finset ι) (F : ι → Polynomial (ZMod p)) :
    asRay p N (∑ i ∈ s, F i) = ∑ i ∈ s, asRay p N (F i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [asRay_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, asRay_add hN, ih]

theorem asRay_C {p N : ℕ} [Fact p.Prime] (hN : 1 ≤ N) (d : ZMod p) :
    asRay p N (Polynomial.C d) = 0 := by
  rw [asRay_eq_sum_range 1 hN (Polynomial.C d) (by simp)]
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, Polynomial.coeff_C]
  have hN0 : N ≠ 0 := by omega
  simp [hN0]

/-- **Core Artin–Schreier Invariance:** For every prime-to-`p` ray `N`, `asRay p N` kills `g^p - g`. -/
theorem asRay_wp_eq_zero {p N : ℕ} [hp : Fact p.Prime] (hN : ¬ p ∣ N)
    (g : Polynomial (ZMod p)) :
    asRay p N (g ^ p - g) = 0 := by
  have hNpos : 1 ≤ N := by
    by_contra h
    have h0 : N = 0 := by omega
    subst h0; exact hN (dvd_zero p)
  set M := max (g ^ p).natDegree g.natDegree + 1
  have hsub_deg : (g ^ p - g).natDegree + 1 ≤ M + 1 := by
    have h1 := Polynomial.natDegree_sub_le (g ^ p) g; omega
  rw [asRay_eq_sum_range (M + 1) hNpos (g ^ p - g) hsub_deg]
  have hsplit :
      (∑ j ∈ Finset.range (M + 1), (g ^ p - g).coeff (N * p ^ j))
      = (∑ j ∈ Finset.range (M + 1), (g ^ p).coeff (N * p ^ j))
        - (∑ j ∈ Finset.range (M + 1), g.coeff (N * p ^ j)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => Polynomial.coeff_sub (g ^ p) g _
  rw [hsplit]
  have hpow_sum :
      (∑ j ∈ Finset.range (M + 1), (g ^ p).coeff (N * p ^ j))
      = ∑ j ∈ Finset.range M, g.coeff (N * p ^ j) := by
    rw [Finset.sum_range_succ']
    have h0 : (g ^ p).coeff (N * p ^ 0) = 0 := by
      rw [pow_zero, mul_one, coeff_pow_prime_zmod]; simp [hN]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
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
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hlt := lt_mul_pow_of_le_w12 hp.out.two_le hNpos (j := M); omega
    rw [hlast, add_zero]
  rw [hpow_sum, hg_sum, sub_self]

theorem asRay_eq_zero_of_natDegree_lt {p N : ℕ} [hp : Fact p.Prime]
    (f : Polynomial (ZMod p)) (hdeg : f.natDegree < N) :
    asRay p N f = 0 := by
  unfold asRay
  refine Finset.sum_eq_zero fun j _ => ?_
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  have h1 : 1 ≤ p ^ j := Nat.one_le_pow j p hp.out.pos
  have h2 : N ≤ N * p ^ j := Nat.le_mul_of_pos_right N (by omega)
  omega

theorem asRay_eq_coeff_of_natDegree_lt_mul {p N : ℕ} [hp : Fact p.Prime] (hN : 1 ≤ N)
    (f : Polynomial (ZMod p)) (hdeg : f.natDegree < N * p) :
    asRay p N f = f.coeff N := by
  rw [asRay_eq_sum_range (f.natDegree + 2) hN f (by omega)]
  rw [Finset.sum_range_succ', pow_zero, mul_one]
  have hrest : (∑ j ∈ Finset.range (f.natDegree + 1), f.coeff (N * p ^ (j + 1))) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have h1 : p ≤ p ^ (j + 1) := by
      rw [pow_succ]; exact Nat.le_mul_of_pos_left p (Nat.one_le_pow j p hp.out.pos)
    have h2 : N * p ≤ N * p ^ (j + 1) := Nat.mul_le_mul_left N h1
    omega
  rw [hrest, zero_add]

theorem coeff_comp_X_pow {R : Type*} [CommSemiring R] (f : Polynomial R) {c : ℕ} (hc : 1 ≤ c)
    (n : ℕ) :
    (f.comp (Polynomial.X ^ c)).coeff n = if c ∣ n then f.coeff (n / c) else 0 := by
  induction f using Polynomial.induction_on' generalizing n with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, ih₁, ih₂, Polynomial.coeff_add]
    split_ifs <;> simp
  | monomial k a =>
    rw [Polynomial.monomial_comp, ← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_monomial]
    by_cases h1 : n = c * k
    · subst h1
      have hdvd : c ∣ c * k := ⟨k, rfl⟩
      have hdiv : c * k / c = k := Nat.mul_div_cancel_left k (by omega)
      simp [hdvd, hdiv]
    · by_cases h2 : c ∣ n
      · rcases h2 with ⟨m, rfl⟩
        have hne : k ≠ m := fun h => h1 (by rw [h])
        have hdiv : c * m / c = m := Nat.mul_div_cancel_left m (by omega)
        simp [h1, hdiv, hne]
      · simp [h1, h2]

theorem asRay_comp_X_pow {p N c : ℕ} [Fact p.Prime] (hN : 1 ≤ N) (hc : 1 ≤ c)
    (f : Polynomial (ZMod p)) :
    asRay p (c * N) (f.comp (Polynomial.X ^ c)) = asRay p N f := by
  have hcN : 1 ≤ c * N := Nat.mul_pos (by omega) (by omega)
  set M := max ((f.comp (Polynomial.X ^ c)).natDegree + 1) (f.natDegree + 1)
  rw [asRay_eq_sum_range M hcN (f.comp (Polynomial.X ^ c)) (le_max_left _ _),
      asRay_eq_sum_range M hN f (le_max_right _ _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_comp_X_pow f hc, mul_assoc]
  have hdvd : c ∣ c * (N * p ^ j) := ⟨N * p ^ j, rfl⟩
  rw [ite_eq_left hdvd, Nat.mul_div_cancel_left _ (by omega)]

/-- Stage-`K` polynomial representation of `t_0^{-1}` in `L_K = 𝔽_p((t_K))^{perf}` (`X = t_K^{-1/p^K}`). -/
def t0InvPoly (p K : ℕ) : Polynomial (ZMod p) :=
  ∑ r ∈ Finset.range (K + 1),
    Polynomial.C (((-1 : ZMod p) ^ r) * (Nat.choose K r : ZMod p)) * Polynomial.X ^ (p ^ (K - r))

/-- Stage-`K` Artin–Schreier root `w_0` of `w_0^p - w_0 = t_0^{-1}` in `(ZMod p)[X]` (`K ≥ 1`). -/
def w0Poly (p K : ℕ) : Polynomial (ZMod p) :=
  ∑ r ∈ Finset.range K,
    Polynomial.C (((-1 : ZMod p) ^ r) * (Nat.choose (K - 1) r : ZMod p)) *
      Polynomial.X ^ (p ^ (K - 1 - r))

/-- Length-2 Witt (`W_2 / C_{p^2}`) carry `S_1(w^p, -w)` in characteristic `p`. -/
def witt2CarryPoly (p : ℕ) (w : Polynomial (ZMod p)) : Polynomial (ZMod p) :=
  ∑ j ∈ Finset.Ico 1 p,
    Polynomial.C (((-1 : ZMod p) ^ (j + 1)) * ((Nat.choose p j / p : ℕ) : ZMod p)) *
      w ^ (p * (p - j) + j)

theorem witt2CarryPoly_comp (p : ℕ) (w q : Polynomial (ZMod p)) :
    witt2CarryPoly p (w.comp q) = (witt2CarryPoly p w).comp q := by
  unfold witt2CarryPoly
  rw [Polynomial.sum_comp]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp]

private lemma sum_pow_prime_poly_w12 {p : ℕ} [hp : Fact p.Prime] {ι : Type*} (s : Finset ι)
    (F : ι → Polynomial (ZMod p)) :
    (∑ i ∈ s, F i) ^ p = ∑ i ∈ s, (F i) ^ p := by
  classical
  induction s using Finset.induction with
  | empty => simp [hp.out.ne_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih]

/-- **Exact Artin–Schreier Splitting at Stage `K ≥ 1`:**
`(w0Poly p K)^p - w0Poly p K = t0InvPoly p K` in `(ZMod p)[X]`. -/
theorem w0Poly_as_eq_t0InvPoly (p K : ℕ) [hp : Fact p.Prime] (hK : 1 ≤ K) :
    (w0Poly p K) ^ p - w0Poly p K = t0InvPoly p K := by
  cases K with
  | zero => omega
  | succ K' =>
    unfold w0Poly t0InvPoly
    simp only [Nat.add_sub_cancel]
    rw [sum_pow_prime_poly_w12]
    have hpow_term : ∀ r ∈ Finset.range (K' + 1),
        ((Polynomial.C (((-1 : ZMod p) ^ r * (Nat.choose K' r : ZMod p))) *
          Polynomial.X ^ (p ^ (K' - r))) ^ p)
        = (Polynomial.C (((-1 : ZMod p) ^ r * (Nat.choose K' r : ZMod p))) *
            Polynomial.X ^ (p ^ (K' + 1 - r))) := by
      intro r hr; rw [Finset.mem_range] at hr
      rw [mul_pow, ← Polynomial.C_pow, ZMod.pow_card, ← pow_mul]
      have hexp : p ^ (K' - r) * p = p ^ (K' + 1 - r) := by rw [← pow_succ]; congr 1; omega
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
      refine Finset.sum_congr rfl fun r _ => ?_
      have hexp : K' + 1 - (r + 1) = K' - r := by omega
      rw [hexp, ← sub_mul, ← map_sub]
      congr 2; rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]; ring
    have h0 : ((-1 : ZMod p) ^ 0 * (Nat.choose K' 0 : ZMod p)) =
              ((-1 : ZMod p) ^ 0 * (Nat.choose (K' + 1) 0 : ZMod p)) := by simp
    have hlast : -(Polynomial.C (((-1 : ZMod p) ^ K' * (Nat.choose K' K' : ZMod p))) *
                    Polynomial.X ^ (p ^ (K' - K')))
                 = Polynomial.C (((-1 : ZMod p) ^ (K' + 1) *
                    (Nat.choose (K' + 1) (K' + 1) : ZMod p))) *
                    Polynomial.X ^ (p ^ (K' + 1 - (K' + 1))) := by
      simp only [Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self, pow_zero, pow_one,
        ← neg_mul, ← map_neg]
      congr 2; rw [pow_succ]; ring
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

private def tailPolyW12 (p M : ℕ) : Polynomial (ZMod p) :=
  ∑ r ∈ Finset.Ico 1 (M + 1),
    Polynomial.C (((-1 : ZMod p) ^ r) * (Nat.choose M r : ZMod p)) *
      Polynomial.X ^ (p ^ (M - r))

private lemma t0InvPoly_eq_X_pow_add_tail_w12 (p M : ℕ) :
    t0InvPoly p M = Polynomial.X ^ (p ^ M) + tailPolyW12 p M := by
  unfold t0InvPoly tailPolyW12
  have hsplit : Finset.range (M + 1) = insert 0 (Finset.Ico 1 (M + 1)) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp)]; simp

private lemma w0Poly_eq_t0InvPoly_pred_w12 (p K : ℕ) (hK : 1 ≤ K) :
    w0Poly p K = t0InvPoly p (K - 1) := by
  cases K with
  | zero => omega
  | succ K' => unfold w0Poly t0InvPoly; simp

private lemma natDegree_tailPoly_le_w12 (p M : ℕ) [hp : Fact p.Prime] (hM : 1 ≤ M) :
    (tailPolyW12 p M).natDegree ≤ p ^ (M - 1) := by
  unfold tailPolyW12
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun r hr => ?_⟩
  rw [Finset.mem_Ico] at hr
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_X_pow]
  exact Nat.pow_le_pow_right hp.out.pos (by omega)

private lemma natDegree_t0InvPoly_le_w12 (p M : ℕ) [hp : Fact p.Prime] :
    (t0InvPoly p M).natDegree ≤ p ^ M := by
  unfold t0InvPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun r _ => ?_⟩
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_X_pow]
  exact Nat.pow_le_pow_right hp.out.pos (Nat.sub_le M r)

private lemma coeff_one_tailPoly_w12 (p M : ℕ) [hp : Fact p.Prime] (hM : 1 ≤ M) :
    (tailPolyW12 p M).coeff 1 = (-1 : ZMod p) ^ M := by
  unfold tailPolyW12
  rw [poly_coeff_finset_sum_w12]
  have hmem : M ∈ Finset.Ico 1 (M + 1) := by simp [hM]
  rw [Finset.sum_eq_single M]
  · rw [Nat.sub_self, pow_zero, pow_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Nat.choose_self, Nat.cast_one, mul_one]
  · intro r hr hne
    rw [Finset.mem_Ico] at hr
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hgt : 1 < p ^ (M - r) := by
      have hpos : 1 ≤ M - r := by omega
      have h1 : p ^ 1 ≤ p ^ (M - r) := Nat.pow_le_pow_right hp.out.pos hpos
      rw [pow_one] at h1; have hp2 := hp.out.two_le; omega
    have hneq : 1 ≠ p ^ (M - r) := by omega
    simp [hneq]
  · intro h; exact absurd hmem h

private lemma witt_exp_le_top_w12 (p j : ℕ) (hj1 : 1 ≤ j) (hjp : j < p) :
    p * (p - j) + j ≤ p * (p - 1) + 1 := by
  have h1 : p * (p - j) + p * j = p * p := by rw [← Nat.mul_add, Nat.sub_add_cancel hjp.le]
  have h2 : p * (p - 1) + p * 1 = p * p := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have h3 : (p - 1) * 1 ≤ (p - 1) * j := Nat.mul_le_mul_left (p - 1) hj1
  have h4 : (p - 1) * j + j = p * j := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left j (by omega : 0 < p))]
  omega

private lemma witt_exp_le_non_top_w12 (p j : ℕ) (hj2 : 2 ≤ j) (hjp : j < p) :
    p * (p - j) + j ≤ p * (p - 1) := by
  have h1 : p * (p - j) + p * j = p * p := by rw [← Nat.mul_add, Nat.sub_add_cancel hjp.le]
  have h2 : p * (p - 1) + p * 1 = p * p := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have h3 : (p - 1) * 2 ≤ (p - 1) * j := Nat.mul_le_mul_left (p - 1) hj2
  have h4 : (p - 1) * j + j = p * j := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left j (by omega : 0 < p))]
  omega

theorem coeff_t0InvPoly_pow_topRay (p M m : ℕ) [hp : Fact p.Prime] (hM : 1 ≤ M) (hm : 1 ≤ m) :
    ((t0InvPoly p M) ^ m).coeff ((m - 1) * p ^ M + 1) = (m : ZMod p) * (-1 : ZMod p) ^ M := by
  rw [t0InvPoly_eq_X_pow_add_tail_w12, add_pow, poly_coeff_finset_sum_w12]
  set N := (m - 1) * p ^ M + 1
  have hmem : m - 1 ∈ Finset.range (m + 1) := by rw [Finset.mem_range]; omega
  rw [Finset.sum_eq_single (m - 1)]
  · have hsub : m - (m - 1) = 1 := by omega
    rw [hsub, pow_one, ← pow_mul, mul_comm (p ^ M) (m - 1)]
    have hch : Nat.choose m (m - 1) = m := by
      cases m with
      | zero => omega
      | succ m' => simp [Nat.choose_succ_self_right]
    rw [hch, mul_comm _ (↑m : Polynomial (ZMod p)), ← mul_assoc]
    have hcast : (↑m : Polynomial (ZMod p)) = Polynomial.C (m : ZMod p) := by simp
    rw [hcast, mul_assoc, Polynomial.coeff_C_mul,
      mul_comm (Polynomial.X ^ ((m - 1) * p ^ M)) (tailPolyW12 p M)]
    have hN_eq : N = 1 + (m - 1) * p ^ M := by omega
    rw [hN_eq, Polynomial.coeff_mul_X_pow, coeff_one_tailPoly_w12 p M hM]
  · intro s hs hne
    rw [Finset.mem_range] at hs
    by_cases hsm : s = m
    · rw [hsm]
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, ← pow_mul]
      rw [Polynomial.coeff_X_pow]
      have hpM : 2 ≤ p ^ M := by
        have h1 : p ^ 1 ≤ p ^ M := Nat.pow_le_pow_right hp.out.pos hM
        rw [pow_one] at h1; have := hp.out.two_le; omega
      have hlt : N < p ^ M * m := by
        have h1 : (m - 1) * p ^ M + p ^ M = m * p ^ M := by
          cases m with
          | zero => omega
          | succ m' => simp; ring
        have h2 : p ^ M * m = m * p ^ M := mul_comm _ _
        omega
      have hneN : N ≠ p ^ M * m := by omega
      simp [hneN]
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hdeg1 : ((Polynomial.X ^ (p ^ M)) ^ s * (tailPolyW12 p M) ^ (m - s) *
          (Nat.choose m s : Polynomial (ZMod p))).natDegree
          ≤ s * p ^ M + (m - s) * p ^ (M - 1) := by
        calc
          ((Polynomial.X ^ (p ^ M)) ^ s * (tailPolyW12 p M) ^ (m - s) *
              (Nat.choose m s : Polynomial (ZMod p))).natDegree
            ≤ ((Polynomial.X ^ (p ^ M)) ^ s * (tailPolyW12 p M) ^ (m - s)).natDegree +
              (Nat.choose m s : Polynomial (ZMod p)).natDegree := Polynomial.natDegree_mul_le
          _ = ((Polynomial.X ^ (p ^ M)) ^ s * (tailPolyW12 p M) ^ (m - s)).natDegree := by
              have hC : (Nat.choose m s : Polynomial (ZMod p)) =
                  Polynomial.C (Nat.choose m s : ZMod p) := by simp
              rw [hC, Polynomial.natDegree_C, add_zero]
          _ ≤ ((Polynomial.X ^ (p ^ M)) ^ s).natDegree +
              ((tailPolyW12 p M) ^ (m - s)).natDegree := Polynomial.natDegree_mul_le
          _ ≤ s * p ^ M + (m - s) * p ^ (M - 1) := by
              apply Nat.add_le_add
              · rw [← pow_mul, Polynomial.natDegree_X_pow, mul_comm]
              · exact Polynomial.natDegree_pow_le.trans
                  (Nat.mul_le_mul_left (m - s) (natDegree_tailPoly_le_w12 p M hM))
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
          rw [hpM_eq, ← mul_assoc]; exact Nat.mul_le_mul_right _ hstep1
        have hstep3 : s * p ^ M + (m - 1 - s) * p ^ M = (m - 1) * p ^ M := by
          rw [← add_mul]; congr 1; omega
        omega
      omega
  · intro h; exact absurd hmem h

private lemma natDegree_witt2CarryPoly_le_w12 (p K : ℕ) [Fact p.Prime] (hK : 1 ≤ K) :
    (witt2CarryPoly p (w0Poly p K)).natDegree ≤ (p * (p - 1) + 1) * p ^ (K - 1) := by
  have hw0_deg : (w0Poly p K).natDegree ≤ p ^ (K - 1) := by
    rw [w0Poly_eq_t0InvPoly_pred_w12 p K hK]
    exact natDegree_t0InvPoly_le_w12 p (K - 1)
  unfold witt2CarryPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j hj => ?_⟩
  rw [Finset.mem_Ico] at hj
  refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_pow_le.trans ?_)
  exact (Nat.mul_le_mul_left _ hw0_deg).trans
    (Nat.mul_le_mul_right _ (witt_exp_le_top_w12 p j hj.1 hj.2))

/-- **All-Prime `W_2 / C_{p^2}` Carry Top-Ray Theorem:**
For EVERY prime `p` and EVERY stage `K ≥ 1`:
`asRay p ((p - 1) * p ^ K + 1) (witt2CarryPoly p (w0Poly p K)) = (-1 : ZMod p) ^ (K - 1) ≠ 0`! -/
theorem asRay_witt2CarryPoly_eq (p K : ℕ) [hp : Fact p.Prime] (hK : 1 ≤ K) :
    asRay p ((p - 1) * p ^ K + 1) (witt2CarryPoly p (w0Poly p K)) = (-1 : ZMod p) ^ (K - 1) := by
  set N := (p - 1) * p ^ K + 1
  have hNpos : 1 ≤ N := by omega
  have hp2 : 2 ≤ p := hp.out.two_le
  have hw0_deg : (w0Poly p K).natDegree ≤ p ^ (K - 1) := by
    rw [w0Poly_eq_t0InvPoly_pred_w12 p K hK]; exact natDegree_t0InvPoly_le_w12 p (K - 1)
  have hcarry_deg := natDegree_witt2CarryPoly_le_w12 p K hK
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
      change ((p - 1) * p ^ K + 1) * p = _; rw [hpK_eq]; ring
    have hppos : 0 < p := hp.out.pos
    omega
  rw [asRay_eq_coeff_of_natDegree_lt_mul hNpos _ hdeg_lt_Np]
  unfold witt2CarryPoly
  rw [poly_coeff_finset_sum_w12]
  have h1mem : 1 ∈ Finset.Ico 1 p := by simp [hp.out.one_lt]
  rw [Finset.sum_eq_single 1]
  · simp only [Nat.choose_one_right, Nat.div_self hp.out.pos, Nat.cast_one, mul_one,
      show (1 + 1 : ℕ) = 2 by rfl, neg_one_sq, map_one, one_mul]
    by_cases hK1 : K = 1
    · subst hK1
      have hw0_1 : w0Poly p 1 = Polynomial.X := by unfold w0Poly; simp
      rw [hw0_1, Polynomial.coeff_X_pow]
      have hN1 : N = p * (p - 1) + 1 := by change (p - 1) * p ^ 1 + 1 = p * (p - 1) + 1; ring
      simp [hN1]
    · have hM : 1 ≤ K - 1 := by omega
      have hm : 1 ≤ p * (p - 1) + 1 := by omega
      rw [w0Poly_eq_t0InvPoly_pred_w12 p K hK]
      have hN_rewrite : N = (p * (p - 1) + 1 - 1) * p ^ (K - 1) + 1 := by
        change (p - 1) * p ^ K + 1 = (p * (p - 1)) * p ^ (K - 1) + 1; rw [hpK_eq]; ring
      rw [hN_rewrite, coeff_t0InvPoly_pow_topRay p (K - 1) (p * (p - 1) + 1) hM hm]
      have hcast : ((p * (p - 1) + 1 : ℕ) : ZMod p) = 1 := by push_cast; simp
      rw [hcast, one_mul]
  · intro j hj hne
    rw [Finset.mem_Ico] at hj
    have hj2 : 2 ≤ j := by omega
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hdeg_j : (Polynomial.C (((-1 : ZMod p) ^ (j + 1) *
        ((Nat.choose p j / p : ℕ) : ZMod p))) *
        (w0Poly p K) ^ (p * (p - j) + j)).natDegree
        ≤ (p * (p - j) + j) * p ^ (K - 1) :=
      (Polynomial.natDegree_C_mul_le _ _).trans
        (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hw0_deg))
    have h1 : (p * (p - j) + j) * p ^ (K - 1) ≤ (p * (p - 1)) * p ^ (K - 1) :=
      Nat.mul_le_mul_right _ (witt_exp_le_non_top_w12 p j hj2 hj.2)
    have h2 : (p * (p - 1)) * p ^ (K - 1) = (p - 1) * p ^ K := by rw [hpK_eq]; ring
    omega
  · intro h; exact absurd h1mem h

/-- **Stage-0 Pole Top-Ray Theorem:**
For EVERY prime `p`, EVERY stage `K ≥ 1`, and EVERY `m ≥ 2` with `¬ p ∣ m`:
`asRay p ((m - 1) * p ^ K + 1) ((t0InvPoly p K) ^ m) = (m : ZMod p) * (-1 : ZMod p) ^ K ≠ 0`! -/
theorem asRay_t0InvPoly_pow_eq (p K m : ℕ) [hp : Fact p.Prime] (hK : 1 ≤ K)
    (hm : 2 ≤ m) (hndvd : ¬ p ∣ m) :
    asRay p ((m - 1) * p ^ K + 1) ((t0InvPoly p K) ^ m) = (m : ZMod p) * (-1 : ZMod p) ^ K := by
  set N := (m - 1) * p ^ K + 1
  have hNpos : 1 ≤ N := by omega
  have hdeg_le : ((t0InvPoly p K) ^ m).natDegree ≤ m * p ^ K :=
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left m (natDegree_t0InvPoly_le_w12 p K))
  have hdeg_lt_Np : ((t0InvPoly p K) ^ m).natDegree < N * p := by
    have hcoeff_lt : m ≤ (m - 1) * p := by
      by_cases hp2 : p = 2
      · subst hp2
        have hm3 : 3 ≤ m := by
          by_contra h
          have : m = 2 := by omega
          subst this; exact hndvd (dvd_refl 2)
        omega
      · have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
        have h1 : (m - 1) * 3 ≤ (m - 1) * p := Nat.mul_le_mul_left (m - 1) hp3
        omega
    have hmul : m * p ^ K ≤ (m - 1) * p ^ K * p := by
      calc m * p ^ K ≤ ((m - 1) * p) * p ^ K := Nat.mul_le_mul_right _ hcoeff_lt
        _ = (m - 1) * p ^ K * p := by ring
    have hppos : 0 < p := hp.out.pos
    have hNp : N * p = (m - 1) * p ^ K * p + p := by change ((m - 1) * p ^ K + 1) * p = _; ring
    omega
  rw [asRay_eq_coeff_of_natDegree_lt_mul hNpos _ hdeg_lt_Np]
  exact coeff_t0InvPoly_pow_topRay p K m hK (by omega)

/-- **Exact `R_c` Higher-Conductor `W_2` Carry Max-Pole Formula:**
For EVERY prime `p`, EVERY stage `K ≥ 1`, and EVERY conductor `c ≥ 1`:
`asRay p (c * ((p - 1) * p ^ K + 1)) (witt2CarryPoly p ((w0Poly p K).comp (X ^ c))) = (-1 : ZMod p) ^ (K - 1)`! -/
theorem Rc_witt2_max_pole_formula (p K c : ℕ) [Fact p.Prime] (hK : 1 ≤ K) (hc : 1 ≤ c) :
    let w0_c := (w0Poly p K).comp (Polynomial.X ^ c)
    asRay p (c * ((p - 1) * p ^ K + 1)) (witt2CarryPoly p w0_c) = (-1 : ZMod p) ^ (K - 1) := by
  dsimp only
  rw [witt2CarryPoly_comp, asRay_comp_X_pow (by omega) hc, asRay_witt2CarryPoly_eq p K hK]

/-- **PRODUCTION HEADLINE 1A (All-Prime `R_c` Length-2 Witt Non-Splitting Theorem, with Arbitrary Twists):**
For EVERY prime `p`, EVERY stage `K ≥ 1`, EVERY prime-to-`p` conductor `c`, EVERY finite set `S`
of prime-to-`p` pole orders, EVERY `a : ℕ → ZMod p`, EVERY `g : (ZMod p)[X]`, and EVERY `d : ZMod p`:
`∑ m ∈ S, C (a m) * ((t0InvPoly p K).comp (X ^ c)) ^ m + witt2CarryPoly p ((w0Poly p K).comp (X ^ c)) ≠ g ^ p - g + C d`! -/
theorem Rc_witt2_carry_never_splits_with_twists
    (p K c : ℕ) [hp : Fact p.Prime] (hK : 1 ≤ K) (hc_ndvd : ¬ p ∣ c)
    (S : Finset ℕ) (hS : ∀ m ∈ S, ¬ p ∣ m) (a : ℕ → ZMod p)
    (g : Polynomial (ZMod p)) (d : ZMod p) :
    let t0_c := (t0InvPoly p K).comp (Polynomial.X ^ c)
    let w0_c := (w0Poly p K).comp (Polynomial.X ^ c)
    (∑ m ∈ S, Polynomial.C (a m) * t0_c ^ m) + witt2CarryPoly p w0_c ≠
      g ^ p - g + Polynomial.C d := by
  dsimp only
  intro heq
  have hc : 1 ≤ c := by
    by_contra h
    have h0 : c = 0 := by omega
    subst h0; exact hc_ndvd (dvd_zero p)
  have hneg1_ne : ∀ n : ℕ, ((-1 : ZMod p) ^ n) ≠ 0 := fun n =>
    pow_ne_zero n (fun h => one_ne_zero (neg_eq_zero.mp h))
  have hp2 : 2 ≤ p := hp.out.two_le
  have hRHS_zero : ∀ N : ℕ, ¬ p ∣ N → asRay p N (g ^ p - g + Polynomial.C d) = 0 := by
    intro N hN
    have hNpos : 1 ≤ N := by
      by_contra h
      have h0 : N = 0 := by omega
      subst h0; exact hN (dvd_zero p)
    rw [asRay_add hNpos, asRay_wp_eq_zero hN g, asRay_C hNpos d, add_zero]
  classical
  let Sbig := S.filter (fun m => p < m ∧ a m ≠ 0)
  by_cases hbig : Sbig.Nonempty
  · set mmax := Sbig.max' hbig
    have hmmax_mem : mmax ∈ Sbig := Finset.max'_mem Sbig hbig
    have hmmax_S : mmax ∈ S := (Finset.mem_filter.mp hmmax_mem).1
    have hmmax_gt_p : p < mmax := (Finset.mem_filter.mp hmmax_mem).2.1
    have hamax_ne : a mmax ≠ 0 := (Finset.mem_filter.mp hmmax_mem).2.2
    have hmmax_ndvd : ¬ p ∣ mmax := hS mmax hmmax_S
    set N₀ := (mmax - 1) * p ^ K + 1
    set N := c * N₀
    have hN₀pos : 1 ≤ N₀ := by omega
    have hNpos : 1 ≤ N := Nat.mul_pos (by omega) hN₀pos
    have hN₀_ndvd : ¬ p ∣ N₀ := by
      intro hdvd
      have hd1 : p ∣ (mmax - 1) * p ^ K := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
      exact hp.out.not_dvd_one ((Nat.dvd_add_right hd1).mp hdvd)
    have hN_ndvd : ¬ p ∣ N := fun h => (hp.out.dvd_mul.mp h).elim hc_ndvd hN₀_ndvd
    have hray := congrArg (asRay p N) heq
    rw [hRHS_zero N hN_ndvd, asRay_add hNpos, asRay_sum hNpos] at hray
    have hcarry_zero : asRay p N (witt2CarryPoly p ((w0Poly p K).comp (Polynomial.X ^ c))) = 0 := by
      rw [witt2CarryPoly_comp, asRay_comp_X_pow hN₀pos hc]
      apply asRay_eq_zero_of_natDegree_lt
      have hcarry_deg := natDegree_witt2CarryPoly_le_w12 p K hK
      have hpK_eq : p ^ K = p * p ^ (K - 1) := by
        cases K with
        | zero => omega
        | succ K' => simp [pow_succ, mul_comm]
      have h1 : p * (p - 1) + 1 ≤ p * p := by
        have : p * (p - 1) + p * 1 = p * p := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : 1 ≤ p)]
        omega
      have h2 : (p * (p - 1) + 1) * p ^ (K - 1) ≤ p * p ^ K := by
        rw [hpK_eq]
        calc (p * (p - 1) + 1) * p ^ (K - 1)
            ≤ (p * p) * p ^ (K - 1) := Nat.mul_le_mul_right _ h1
          _ = p * (p * p ^ (K - 1)) := by ring
      have h3 : p * p ^ K ≤ (mmax - 1) * p ^ K := Nat.mul_le_mul_right _ (by omega)
      omega
    have hsum_eq :
        (∑ m ∈ S, asRay p N (Polynomial.C (a m) * ((t0InvPoly p K).comp (Polynomial.X ^ c)) ^ m)) =
          a mmax * ((mmax : ZMod p) * (-1 : ZMod p) ^ K) := by
      rw [Finset.sum_eq_single mmax]
      · rw [asRay_C_mul hNpos, ← Polynomial.pow_comp, asRay_comp_X_pow hN₀pos hc,
          asRay_t0InvPoly_pow_eq p K mmax hK (by omega) hmmax_ndvd]
      · intro m hm hne
        rw [asRay_C_mul hNpos, ← Polynomial.pow_comp, asRay_comp_X_pow hN₀pos hc]
        by_cases ham : a m = 0
        · rw [ham, zero_mul]
        · have hm_lt : m < mmax := by
            by_cases hmp : p < m
            · have hm_big : m ∈ Sbig := Finset.mem_filter.mpr ⟨hm, hmp, ham⟩
              have hle : m ≤ mmax := Finset.le_max' Sbig m hm_big; omega
            · omega
          have hdeg_lt : ((t0InvPoly p K) ^ m).natDegree < N₀ := by
            have h1 : ((t0InvPoly p K) ^ m).natDegree ≤ m * p ^ K :=
              Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left m (natDegree_t0InvPoly_le_w12 p K))
            have h2 : m * p ^ K ≤ (mmax - 1) * p ^ K := Nat.mul_le_mul_right _ (by omega)
            omega
          rw [asRay_eq_zero_of_natDegree_lt _ hdeg_lt, mul_zero]
      · intro h; exact absurd hmmax_S h
    rw [hsum_eq, hcarry_zero, add_zero] at hray
    have hmmax_cast_ne : (mmax : ZMod p) ≠ 0 := fun h0 =>
      hmmax_ndvd ((ZMod.natCast_eq_zero_iff mmax p).mp h0)
    exact mul_ne_zero hamax_ne (mul_ne_zero hmmax_cast_ne (hneg1_ne K)) hray
  · set N₀ := (p - 1) * p ^ K + 1
    set N := c * N₀
    have hN₀pos : 1 ≤ N₀ := by omega
    have hNpos : 1 ≤ N := Nat.mul_pos (by omega) hN₀pos
    have hN₀_ndvd : ¬ p ∣ N₀ := by
      intro hdvd
      have hd1 : p ∣ (p - 1) * p ^ K := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
      exact hp.out.not_dvd_one ((Nat.dvd_add_right hd1).mp hdvd)
    have hN_ndvd : ¬ p ∣ N := fun h => (hp.out.dvd_mul.mp h).elim hc_ndvd hN₀_ndvd
    have hray := congrArg (asRay p N) heq
    rw [hRHS_zero N hN_ndvd, asRay_add hNpos, asRay_sum hNpos,
      Rc_witt2_max_pole_formula p K c hK hc] at hray
    have hsum_zero :
        (∑ m ∈ S, asRay p N (Polynomial.C (a m) * ((t0InvPoly p K).comp (Polynomial.X ^ c)) ^ m)) =
          0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [asRay_C_mul hNpos, ← Polynomial.pow_comp, asRay_comp_X_pow hN₀pos hc]
      by_cases ham : a m = 0
      · rw [ham, zero_mul]
      · have hm_le_p : m ≤ p := by
          by_contra hgt; exact hbig ⟨m, Finset.mem_filter.mpr ⟨hm, by omega, ham⟩⟩
        have hm_lt_p : m < p := by
          have hne : m ≠ p := fun h => hS m hm (h ▸ dvd_refl p); omega
        have hdeg_lt : ((t0InvPoly p K) ^ m).natDegree < N₀ := by
          have h1 : ((t0InvPoly p K) ^ m).natDegree ≤ m * p ^ K :=
            Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left m (natDegree_t0InvPoly_le_w12 p K))
          have h2 : m * p ^ K ≤ (p - 1) * p ^ K := Nat.mul_le_mul_right _ (by omega)
          omega
        rw [asRay_eq_zero_of_natDegree_lt _ hdeg_lt, mul_zero]
    rw [hsum_zero, zero_add] at hray
    exact hneg1_ne (K - 1) hray

/-- **PRODUCTION HEADLINE 1B (All-Prime Length-2 Witt `W_2 / C_{p^2}` Non-Splitting in `RCrit p`):**
Specializing `Rc_witt2_carry_never_splits_with_twists` at conductor `c = 1`:
for EVERY prime `p`, EVERY stage `K ≥ 1`, EVERY finite set `S` of prime-to-`p` pole orders,
EVERY `c : ℕ → ZMod p`, EVERY `g : (ZMod p)[X]`, and EVERY `d : ZMod p`:
`∑ m ∈ S, C (c m) * (t0InvPoly p K) ^ m + witt2CarryPoly p (w0Poly p K) ≠ g ^ p - g + C d`! -/
theorem all_prime_W2_carry_never_splits_in_RCrit
    (p K : ℕ) [hp : Fact p.Prime] (hK : 1 ≤ K)
    (S : Finset ℕ) (hS : ∀ m ∈ S, ¬ p ∣ m) (c : ℕ → ZMod p)
    (g : Polynomial (ZMod p)) (d : ZMod p) :
    (∑ m ∈ S, Polynomial.C (c m) * (t0InvPoly p K) ^ m) + witt2CarryPoly p (w0Poly p K)
      ≠ g ^ p - g + Polynomial.C d := by
  have h1 := Rc_witt2_carry_never_splits_with_twists p K 1 hK hp.out.not_dvd_one S hS c g d
  simpa only [pow_one, Polynomial.comp_X] using h1

end AllPrimeW2AndRcNonSplitting

/-! ## Section 2 (Target 3A): All-Prime Unary Dynamics `Φ_p`, Exact 2-Term Law, Depth `p^{v_p(m-1)}`, `1^-`-Density, & EF-Completeness -/

section AllPrimePhiDynamicsAndEF

/-! ### Part 2A: Pure-Ring Bijection `Φ_p ↔ Step_p` on `IsCritBetaElem p` -/

private theorem phiP_pure_identities {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
    {b s : R} (hb : IsCritBetaElem p R b) (hs : s ^ p = b) :
    b * s ^ 2 = 0 ∧
    IsUnit (1 + s) ∧
    b * (1 + s) ^ (p - 1) = b - b * s ∧
    (1 + s) ^ p - (b - b * s) * (1 + s) = 1 := by
  have hp1 : 1 ≤ p := hp.out.one_le
  have hsq_pow : (s ^ 2) ^ p = 0 := by rw [← pow_mul, mul_comm 2 p, pow_mul, hs, hb.2.1]
  have hbs2 : b * s ^ 2 = 0 := hb.2.2.1 (s ^ 2) hsq_pow
  have hs_nil : s ^ (2 * p) = 0 := by rw [pow_mul]; exact hsq_pow
  have hunit : IsUnit (1 + s) := isUnit_one_add_of_nilpotent hs_nil
  have hmul_pow : ∀ k : ℕ, b * (1 + s) ^ k = b + (k : R) * (b * s) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ih, Nat.cast_succ]
      calc (b + (k : R) * (b * s)) * (1 + s)
          = b + ((k : R) + 1) * (b * s) + (k : R) * (b * s ^ 2) := by ring
        _ = b + ((k : R) + 1) * (b * s) := by rw [hbs2, mul_zero, add_zero]
  have hpm1_cast : ((p - 1 : ℕ) : R) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    have h : ((p - 1 : ℕ) : R) + ((1 : ℕ) : R) = (p : R) := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hp1]
    simpa [CharP.cast_eq_zero R p] using h
  have hpow_eq : b * (1 + s) ^ (p - 1) = b - b * s := by
    rw [hmul_pow (p - 1), hpm1_cast]; ring
  have hAS : (1 + s) ^ p - (b - b * s) * (1 + s) = 1 := by
    rw [add_pow_char, one_pow, hs]
    calc 1 + b - (b - b * s) * (1 + s) = 1 + b * s ^ 2 := by ring
      _ = 1 := by rw [hbs2, add_zero]
  exact ⟨hbs2, hunit, hpow_eq, hAS⟩

private theorem isCritBetaElem_mul_unit {p : ℕ} {R : Type*} [CommRing R] {b : R}
    (hb : IsCritBetaElem p R b) (u : Rˣ) : IsCritBetaElem p R (b * (u : R)) := by
  refine ⟨fun h0 => hb.1 (by
      have h := congrArg (· * ((u⁻¹ : Rˣ) : R)) h0
      simpa [mul_assoc] using h),
    by rw [mul_pow, hb.2.1, zero_mul],
    fun y hy => by rw [mul_comm b (u : R), mul_assoc, hb.2.2.1 y hy, mul_zero],
    fun x hx => ?_⟩
  obtain ⟨q, rfl⟩ := hb.2.2.2 x hx
  exact ⟨((u⁻¹ : Rˣ) : R) * q, by rw [mul_assoc, ← mul_assoc (u : R), Units.mul_inv, one_mul]⟩

/-- Pure-ring `Φ_p(b) := b - b * b^{1/p} = b * (1 - b)^{-(p-1)/p}` on `R1Quot p`. -/
def phiPR1 (p : ℕ) [Fact p.Prime] (b : R1Quot p) : R1Quot p :=
  b - b * Classical.choose (R1_frobenius_surjective p b)

/-- Pure-ring `Φ_p(b) := b - b * b^{1/p} = b * (1 - b)^{-(p-1)/p}` on `RCrit p`. -/
def phiPRCrit (p : ℕ) [Fact p.Prime] (b : RCrit p) : RCrit p :=
  b - b * Classical.choose (RCrit_frobenius_surjective p b)

theorem phiPR1_eq_of_pow_prime (p : ℕ) [Fact p.Prime] {b s : R1Quot p}
    (hb : IsCritBetaElem p (R1Quot p) b) (hs : s ^ p = b) :
    phiPR1 p b = b - b * s := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  unfold phiPR1
  have hs0 : (Classical.choose (R1_frobenius_surjective p b)) ^ p = b :=
    Classical.choose_spec (R1_frobenius_surjective p b)
  have hdiff : (Classical.choose (R1_frobenius_surjective p b) - s) ^ p = 0 := by
    rw [sub_pow_char, hs0, hs, sub_self]
  have hmul0 := hb.2.2.1 _ hdiff
  have heq : b * Classical.choose (R1_frobenius_surjective p b) = b * s :=
    sub_eq_zero.mp (by rw [← mul_sub]; exact hmul0)
  rw [heq]

private theorem rcrit_charP_w12 (p : ℕ) [Fact p.Prime] : CharP (RCrit p) p := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  refine ⟨fun n => ?_⟩
  have h : ((n : RCrit p) = 0) ↔ ((n : R1Quot p) = 0) := by
    rw [← map_natCast (toRCrit p 0), ← map_zero (toRCrit p 0)]
    exact (toRCrit_injective p 0).eq_iff
  rw [h, CharP.cast_eq_zero_iff (R1Quot p) p n]

theorem phiPRCrit_eq_of_pow_prime (p : ℕ) [Fact p.Prime] {b s : RCrit p}
    (hb : IsCritBetaElem p (RCrit p) b) (hs : s ^ p = b) :
    phiPRCrit p b = b - b * s := by
  have _ : CharP (RCrit p) p := rcrit_charP_w12 p
  unfold phiPRCrit
  have hs0 : (Classical.choose (RCrit_frobenius_surjective p b)) ^ p = b :=
    Classical.choose_spec (RCrit_frobenius_surjective p b)
  have hdiff : (Classical.choose (RCrit_frobenius_surjective p b) - s) ^ p = 0 := by
    rw [sub_pow_char, hs0, hs, sub_self]
  have hmul0 := hb.2.2.1 _ hdiff
  have heq : b * Classical.choose (RCrit_frobenius_surjective p b) = b * s :=
    sub_eq_zero.mp (by rw [← mul_sub]; exact hmul0)
  rw [heq]

theorem phiPR1_preserves_isCritBeta (p : ℕ) [Fact p.Prime] {b : R1Quot p}
    (hb : IsCritBetaElem p (R1Quot p) b) : IsCritBetaElem p (R1Quot p) (phiPR1 p b) := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  obtain ⟨s, hs⟩ := R1_frobenius_surjective p b
  have hid := phiP_pure_identities hb hs
  obtain ⟨u, hu⟩ := hid.2.1.pow (p - 1)
  rw [phiPR1_eq_of_pow_prime p hb hs, ← hid.2.2.1, ← hu]
  exact isCritBetaElem_mul_unit hb u

theorem phiPRCrit_preserves_isCritBeta (p : ℕ) [Fact p.Prime] {b : RCrit p}
    (hb : IsCritBetaElem p (RCrit p) b) : IsCritBetaElem p (RCrit p) (phiPRCrit p b) := by
  have _ : CharP (RCrit p) p := rcrit_charP_w12 p
  obtain ⟨s, hs⟩ := RCrit_frobenius_surjective p b
  have hid := phiP_pure_identities hb hs
  obtain ⟨u, hu⟩ := hid.2.1.pow (p - 1)
  rw [phiPRCrit_eq_of_pow_prime p hb hs, ← hid.2.2.1, ← hu]
  exact isCritBetaElem_mul_unit hb u

theorem phiPRCrit_toRCrit (p n : ℕ) [Fact p.Prime] {b : R1Quot p}
    (hb : IsCritBetaElem p (R1Quot p) b) :
    toRCrit p n (phiPR1 p b) = phiPRCrit p (toRCrit p n b) := by
  obtain ⟨s, hs⟩ := R1_frobenius_surjective p b
  rw [phiPR1_eq_of_pow_prime p hb hs, map_sub, map_mul]
  exact (phiPRCrit_eq_of_pow_prime p (isCritBetaElem_toRCrit p n hb)
    (by rw [← map_pow, hs])).symm

theorem phiPR1_two_eq_critStep2 {b : R1Quot 2} (hb : IsInvPElem 2 (R1Quot 2) b) :
    phiPR1 2 b = critStep2 b := by
  have _ : CharP (R1Quot 2) 2 := R1Quot_charP 2
  have hbeta := isCritBetaElem_iff_isInv2_R1_and_RCrit.1 b |>.mpr hb
  obtain ⟨s, hs⟩ := R1_frobenius_surjective 2 b
  rw [phiPR1_eq_of_pow_prime 2 hbeta hs, critStep2_eq_of_sq hb hs]
  have h2 : (b * s) + (b * s) = 0 := by
    have := CharP.cast_eq_zero (R1Quot 2) 2
    calc b * s + b * s = ((2 : ℕ) : R1Quot 2) * (b * s) := by push_cast; ring
      _ = 0 := by rw [this, zero_mul]
  have hneg : -(b * s) = b * s := neg_eq_iff_add_eq_zero.mpr h2
  calc b - b * s = b + -(b * s) := sub_eq_add_neg _ _
    _ = b + b * s := by rw [hneg]
    _ = b * (1 + s) := by ring

/-- **THEOREM 2A (All-Prime Pure-Ring Bijection `Φ_p ↔ Step_p` on `IsCritBetaElem p`, Both `R1Quot p` & `RCrit p`):**
For EVERY prime `p ≥ 2` and `R ∈ {R1Quot p, RCrit p}`:
1. `Φ_p` maps `IsCritBetaElem p R` injectively onto `{b' ∈ IsCritBetaElem p R | ∃ z, z ^ p - b' * z = 1}`;
2. For every `b' ∈ IsCritBetaElem p R` with `z ^ p - b' * z = 1`, `z` is a unit,
   `Step_p(b') := b' * (z⁻¹) ^ (p - 1)` is independent of the choice of `z`, lies in `IsCritBetaElem p R`,
   and satisfies `Φ_p(Step_p(b')) = b'` and `Step_p(Φ_p(b)) = b`! -/
theorem phiP_stepP_bijection_R1 (p : ℕ) [hp : Fact p.Prime] :
    (∀ b : R1Quot p, IsCritBetaElem p (R1Quot p) b →
      IsCritBetaElem p (R1Quot p) (phiPR1 p b) ∧
      ∃ z : (R1Quot p)ˣ, (z : R1Quot p) ^ p - phiPR1 p b * (z : R1Quot p) = 1 ∧
        phiPR1 p b * ((z⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ (p - 1) = b) ∧
    (∀ b₁ b₂ : R1Quot p, IsCritBetaElem p (R1Quot p) b₁ → IsCritBetaElem p (R1Quot p) b₂ →
      phiPR1 p b₁ = phiPR1 p b₂ → b₁ = b₂) ∧
    (∀ b' : R1Quot p, IsCritBetaElem p (R1Quot p) b' → ∀ z : R1Quot p, z ^ p - b' * z = 1 →
      ∃ u : (R1Quot p)ˣ, (u : R1Quot p) = z ∧
        IsCritBetaElem p (R1Quot p) (b' * ((u⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ (p - 1)) ∧
        phiPR1 p (b' * ((u⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ (p - 1)) = b') := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  have hp1 : 1 ≤ p := hp.out.one_le
  have h1 : ∀ b : R1Quot p, IsCritBetaElem p (R1Quot p) b →
      IsCritBetaElem p (R1Quot p) (phiPR1 p b) ∧
      ∃ z : (R1Quot p)ˣ, (z : R1Quot p) ^ p - phiPR1 p b * (z : R1Quot p) = 1 ∧
        phiPR1 p b * ((z⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ (p - 1) = b := by
    intro b hb
    obtain ⟨s, hs⟩ := R1_frobenius_surjective p b
    have hid := phiP_pure_identities hb hs
    obtain ⟨z, hz⟩ := hid.2.1
    refine ⟨phiPR1_preserves_isCritBeta p hb, z, ?_, ?_⟩
    · rw [hz, phiPR1_eq_of_pow_prime p hb hs]; exact hid.2.2.2
    · rw [phiPR1_eq_of_pow_prime p hb hs, ← hid.2.2.1, ← hz, mul_assoc, ← mul_pow,
        Units.mul_inv, one_pow, mul_one]
  have h3 : ∀ b' : R1Quot p, IsCritBetaElem p (R1Quot p) b' → ∀ z : R1Quot p, z ^ p - b' * z = 1 →
      ∃ u : (R1Quot p)ˣ, (u : R1Quot p) = z ∧
        IsCritBetaElem p (R1Quot p) (b' * ((u⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ (p - 1)) ∧
        phiPR1 p (b' * ((u⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ (p - 1)) = b' := by
    intro b' hb' z hz
    have hzp : z ^ p = 1 + b' * z := eq_add_of_sub_eq hz
    have hzp_unit : IsUnit (z ^ p) := by
      rw [hzp]; exact isUnit_one_add_of_nilpotent (M := 2) (by rw [mul_pow, hb'.2.1, zero_mul])
    have hz_unit : IsUnit z := by
      obtain ⟨w, hw⟩ := hzp_unit
      have hmul : z * (z ^ (p - 1) * ((w⁻¹ : (R1Quot p)ˣ) : R1Quot p)) = 1 := by
        have hpow : z * z ^ (p - 1) = z ^ p := by rw [← pow_succ', Nat.sub_add_cancel hp1]
        rw [← mul_assoc, hpow, ← hw, Units.mul_inv]
      exact isUnit_of_mul_eq_one_w12 _ _ hmul
    obtain ⟨u, hu⟩ := hz_unit
    let b := b' * ((u⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ (p - 1)
    have hb : IsCritBetaElem p (R1Quot p) b := isCritBetaElem_mul_unit hb' ((u⁻¹) ^ (p - 1))
    have hb_eq_bz : b = b' * z := by
      have hb'zp : b' * z ^ p = b' := by
        rw [hzp, mul_add, mul_one, ← mul_assoc, ← sq, hb'.2.1, zero_mul, add_zero]
      have hpow_z : z ^ p = z * z ^ (p - 1) := (by rw [← pow_succ', Nat.sub_add_cancel hp1] : z * z ^ (p - 1) = z ^ p).symm
      have h1' := congrArg (· * ((u⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ (p - 1)) hb'zp
      rw [hpow_z, ← hu] at h1'
      calc b = b' * ((u⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ (p - 1) := rfl
        _ = b' * ((u : R1Quot p) * (u : R1Quot p) ^ (p - 1)) * ((u⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ (p - 1) := h1'.symm
        _ = b' * (u : R1Quot p) * (((u : R1Quot p) * ((u⁻¹ : (R1Quot p)ˣ) : R1Quot p)) ^ (p - 1)) := by
            rw [mul_pow]; ring
        _ = b' * z := by rw [Units.mul_inv, one_pow, mul_one, hu]
    have hs_pow : (z - 1) ^ p = b := by
      rw [sub_pow_char, one_pow, hzp, hb_eq_bz]; ring
    have hid := phiP_pure_identities hb hs_pow
    have hphi : phiPR1 p b = b' := by
      rw [phiPR1_eq_of_pow_prime p hb hs_pow, ← hid.2.2.1,
        show (1 + (z - 1)) = (u : R1Quot p) by rw [hu]; ring]
      dsimp only [b]
      rw [mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
    exact ⟨u, hu, hb, hphi⟩
  refine ⟨h1, ?_, h3⟩
  intro b₁ b₂ hb₁ hb₂ heq
  obtain ⟨_, z₁, hz₁_as, hz₁_inv⟩ := h1 b₁ hb₁
  obtain ⟨_, z₂, hz₂_as, hz₂_inv⟩ := h1 b₂ hb₂
  rw [← heq] at hz₂_as hz₂_inv
  have hker : ((z₁ : R1Quot p) - (z₂ : R1Quot p)) ^ p - phiPR1 p b₁ * ((z₁ : R1Quot p) - (z₂ : R1Quot p)) = 0 := by
    rw [sub_pow_char, mul_sub]
    calc (z₁ : R1Quot p) ^ p - (z₂ : R1Quot p) ^ p - (phiPR1 p b₁ * (z₁ : R1Quot p) - phiPR1 p b₁ * (z₂ : R1Quot p))
        = ((z₁ : R1Quot p) ^ p - phiPR1 p b₁ * (z₁ : R1Quot p)) -
          ((z₂ : R1Quot p) ^ p - phiPR1 p b₁ * (z₂ : R1Quot p)) := by ring
      _ = 1 - 1 := by rw [hz₁_as, hz₂_as]
      _ = 0 := sub_self 1
  have hdiff_pow0 : ((z₁ : R1Quot p) - (z₂ : R1Quot p)) ^ p = 0 :=
    (asOp_beta_ker_eq_pow_p_R1 p (phiPR1_preserves_isCritBeta p hb₁) _).mp hker
  have hbmul : phiPR1 p b₁ * (z₁ : R1Quot p) = phiPR1 p b₁ * (z₂ : R1Quot p) :=
    sub_eq_zero.mp (by rw [← mul_sub]; exact (phiPR1_preserves_isCritBeta p hb₁).2.2.1 _ hdiff_pow0)
  have hbinv : phiPR1 p b₁ * ((z₁⁻¹ : (R1Quot p)ˣ) : R1Quot p) =
      phiPR1 p b₁ * ((z₂⁻¹ : (R1Quot p)ˣ) : R1Quot p) := by
    have h := congrArg (· * ((z₁⁻¹ : (R1Quot p)ˣ) : R1Quot p) * ((z₂⁻¹ : (R1Quot p)ˣ) : R1Quot p)) hbmul
    have hL : phiPR1 p b₁ * (z₁ : R1Quot p) * ((z₁⁻¹ : (R1Quot p)ˣ) : R1Quot p) * ((z₂⁻¹ : (R1Quot p)ˣ) : R1Quot p) =
        phiPR1 p b₁ * ((z₂⁻¹ : (R1Quot p)ˣ) : R1Quot p) := by
      rw [mul_assoc (phiPR1 p b₁), Units.mul_inv, mul_one]
    have hR : phiPR1 p b₁ * (z₂ : R1Quot p) * ((z₁⁻¹ : (R1Quot p)ˣ) : R1Quot p) * ((z₂⁻¹ : (R1Quot p)ˣ) : R1Quot p) =
        phiPR1 p b₁ * ((z₁⁻¹ : (R1Quot p)ˣ) : R1Quot p) := by
      calc phiPR1 p b₁ * (z₂ : R1Quot p) * ((z₁⁻¹ : (R1Quot p)ˣ) : R1Quot p) * ((z₂⁻¹ : (R1Quot p)ˣ) : R1Quot p)
          = phiPR1 p b₁ * ((z₂ : R1Quot p) * ((z₂⁻¹ : (R1Quot p)ˣ) : R1Quot p)) * ((z₁⁻¹ : (R1Quot p)ˣ) : R1Quot p) := by ring
        _ = phiPR1 p b₁ * ((z₁⁻¹ : (R1Quot p)ˣ) : R1Quot p) := by rw [Units.mul_inv, mul_one]
    rw [hL, hR] at h; exact h.symm
  have hpow_inv : ∀ k : ℕ, phiPR1 p b₁ * ((z₁⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ k =
      phiPR1 p b₁ * ((z₂⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      calc phiPR1 p b₁ * ((z₁⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ (k + 1)
          = (phiPR1 p b₁ * ((z₁⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ k) * ((z₁⁻¹ : (R1Quot p)ˣ) : R1Quot p) := by rw [pow_succ]; ring
        _ = (phiPR1 p b₁ * ((z₂⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ k) * ((z₁⁻¹ : (R1Quot p)ˣ) : R1Quot p) := by rw [ih]
        _ = (phiPR1 p b₁ * ((z₁⁻¹ : (R1Quot p)ˣ) : R1Quot p)) * ((z₂⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ k := by ring
        _ = (phiPR1 p b₁ * ((z₂⁻¹ : (R1Quot p)ˣ) : R1Quot p)) * ((z₂⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ k := by rw [hbinv]
        _ = phiPR1 p b₁ * ((z₂⁻¹ : (R1Quot p)ˣ) : R1Quot p) ^ (k + 1) := by rw [pow_succ]; ring
  rw [← hz₁_inv, ← hz₂_inv]; exact hpow_inv (p - 1)

theorem phiP_stepP_bijection_RCrit (p : ℕ) [hp : Fact p.Prime] :
    (∀ b : RCrit p, IsCritBetaElem p (RCrit p) b →
      IsCritBetaElem p (RCrit p) (phiPRCrit p b) ∧
      ∃ z : (RCrit p)ˣ, (z : RCrit p) ^ p - phiPRCrit p b * (z : RCrit p) = 1 ∧
        phiPRCrit p b * ((z⁻¹ : (RCrit p)ˣ) : RCrit p) ^ (p - 1) = b) ∧
    (∀ b₁ b₂ : RCrit p, IsCritBetaElem p (RCrit p) b₁ → IsCritBetaElem p (RCrit p) b₂ →
      phiPRCrit p b₁ = phiPRCrit p b₂ → b₁ = b₂) ∧
    (∀ b' : RCrit p, IsCritBetaElem p (RCrit p) b' → ∀ z : RCrit p, z ^ p - b' * z = 1 →
      ∃ u : (RCrit p)ˣ, (u : RCrit p) = z ∧
        IsCritBetaElem p (RCrit p) (b' * ((u⁻¹ : (RCrit p)ˣ) : RCrit p) ^ (p - 1)) ∧
        phiPRCrit p (b' * ((u⁻¹ : (RCrit p)ˣ) : RCrit p) ^ (p - 1)) = b') := by
  have _ : CharP (RCrit p) p := rcrit_charP_w12 p
  have hp1 : 1 ≤ p := hp.out.one_le
  have h1 : ∀ b : RCrit p, IsCritBetaElem p (RCrit p) b →
      IsCritBetaElem p (RCrit p) (phiPRCrit p b) ∧
      ∃ z : (RCrit p)ˣ, (z : RCrit p) ^ p - phiPRCrit p b * (z : RCrit p) = 1 ∧
        phiPRCrit p b * ((z⁻¹ : (RCrit p)ˣ) : RCrit p) ^ (p - 1) = b := by
    intro b hb
    obtain ⟨s, hs⟩ := RCrit_frobenius_surjective p b
    have hid := phiP_pure_identities hb hs
    obtain ⟨z, hz⟩ := hid.2.1
    refine ⟨phiPRCrit_preserves_isCritBeta p hb, z, ?_, ?_⟩
    · rw [hz, phiPRCrit_eq_of_pow_prime p hb hs]; exact hid.2.2.2
    · rw [phiPRCrit_eq_of_pow_prime p hb hs, ← hid.2.2.1, ← hz, mul_assoc, ← mul_pow,
        Units.mul_inv, one_pow, mul_one]
  have h3 : ∀ b' : RCrit p, IsCritBetaElem p (RCrit p) b' → ∀ z : RCrit p, z ^ p - b' * z = 1 →
      ∃ u : (RCrit p)ˣ, (u : RCrit p) = z ∧
        IsCritBetaElem p (RCrit p) (b' * ((u⁻¹ : (RCrit p)ˣ) : RCrit p) ^ (p - 1)) ∧
        phiPRCrit p (b' * ((u⁻¹ : (RCrit p)ˣ) : RCrit p) ^ (p - 1)) = b' := by
    intro b' hb' z hz
    have hzp : z ^ p = 1 + b' * z := eq_add_of_sub_eq hz
    have hzp_unit : IsUnit (z ^ p) := by
      rw [hzp]; exact isUnit_one_add_of_nilpotent (M := 2) (by rw [mul_pow, hb'.2.1, zero_mul])
    have hz_unit : IsUnit z := by
      obtain ⟨w, hw⟩ := hzp_unit
      have hmul : z * (z ^ (p - 1) * ((w⁻¹ : (RCrit p)ˣ) : RCrit p)) = 1 := by
        have hpow : z * z ^ (p - 1) = z ^ p := by rw [← pow_succ', Nat.sub_add_cancel hp1]
        rw [← mul_assoc, hpow, ← hw, Units.mul_inv]
      exact isUnit_of_mul_eq_one_w12 _ _ hmul
    obtain ⟨u, hu⟩ := hz_unit
    let b := b' * ((u⁻¹ : (RCrit p)ˣ) : RCrit p) ^ (p - 1)
    have hb : IsCritBetaElem p (RCrit p) b := isCritBetaElem_mul_unit hb' ((u⁻¹) ^ (p - 1))
    have hb_eq_bz : b = b' * z := by
      have hb'zp : b' * z ^ p = b' := by
        rw [hzp, mul_add, mul_one, ← mul_assoc, ← sq, hb'.2.1, zero_mul, add_zero]
      have hpow_z : z ^ p = z * z ^ (p - 1) := (by rw [← pow_succ', Nat.sub_add_cancel hp1] : z * z ^ (p - 1) = z ^ p).symm
      have h1' := congrArg (· * ((u⁻¹ : (RCrit p)ˣ) : RCrit p) ^ (p - 1)) hb'zp
      rw [hpow_z, ← hu] at h1'
      calc b = b' * ((u⁻¹ : (RCrit p)ˣ) : RCrit p) ^ (p - 1) := rfl
        _ = b' * ((u : RCrit p) * (u : RCrit p) ^ (p - 1)) * ((u⁻¹ : (RCrit p)ˣ) : RCrit p) ^ (p - 1) := h1'.symm
        _ = b' * (u : RCrit p) * (((u : RCrit p) * ((u⁻¹ : (RCrit p)ˣ) : RCrit p)) ^ (p - 1)) := by
            rw [mul_pow]; ring
        _ = b' * z := by rw [Units.mul_inv, one_pow, mul_one, hu]
    have hs_pow : (z - 1) ^ p = b := by
      rw [sub_pow_char, one_pow, hzp, hb_eq_bz]; ring
    have hid := phiP_pure_identities hb hs_pow
    have hphi : phiPRCrit p b = b' := by
      rw [phiPRCrit_eq_of_pow_prime p hb hs_pow, ← hid.2.2.1,
        show (1 + (z - 1)) = (u : RCrit p) by rw [hu]; ring]
      dsimp only [b]
      rw [mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
    exact ⟨u, hu, hb, hphi⟩
  refine ⟨h1, ?_, h3⟩
  intro b₁ b₂ hb₁ hb₂ heq
  obtain ⟨_, z₁, hz₁_as, hz₁_inv⟩ := h1 b₁ hb₁
  obtain ⟨_, z₂, hz₂_as, hz₂_inv⟩ := h1 b₂ hb₂
  rw [← heq] at hz₂_as hz₂_inv
  have hker : ((z₁ : RCrit p) - (z₂ : RCrit p)) ^ p - phiPRCrit p b₁ * ((z₁ : RCrit p) - (z₂ : RCrit p)) = 0 := by
    rw [sub_pow_char, mul_sub]
    calc (z₁ : RCrit p) ^ p - (z₂ : RCrit p) ^ p - (phiPRCrit p b₁ * (z₁ : RCrit p) - phiPRCrit p b₁ * (z₂ : RCrit p))
        = ((z₁ : RCrit p) ^ p - phiPRCrit p b₁ * (z₁ : RCrit p)) -
          ((z₂ : RCrit p) ^ p - phiPRCrit p b₁ * (z₂ : RCrit p)) := by ring
      _ = 1 - 1 := by rw [hz₁_as, hz₂_as]
      _ = 0 := sub_self 1
  have hdiff_pow0 : ((z₁ : RCrit p) - (z₂ : RCrit p)) ^ p = 0 :=
    (asOp_beta_ker_eq_pow_p_RCrit p (phiPRCrit_preserves_isCritBeta p hb₁) _).mp hker
  have hbmul : phiPRCrit p b₁ * (z₁ : RCrit p) = phiPRCrit p b₁ * (z₂ : RCrit p) :=
    sub_eq_zero.mp (by rw [← mul_sub]; exact (phiPRCrit_preserves_isCritBeta p hb₁).2.2.1 _ hdiff_pow0)
  have hbinv : phiPRCrit p b₁ * ((z₁⁻¹ : (RCrit p)ˣ) : RCrit p) =
      phiPRCrit p b₁ * ((z₂⁻¹ : (RCrit p)ˣ) : RCrit p) := by
    have h := congrArg (· * ((z₁⁻¹ : (RCrit p)ˣ) : RCrit p) * ((z₂⁻¹ : (RCrit p)ˣ) : RCrit p)) hbmul
    have hL : phiPRCrit p b₁ * (z₁ : RCrit p) * ((z₁⁻¹ : (RCrit p)ˣ) : RCrit p) * ((z₂⁻¹ : (RCrit p)ˣ) : RCrit p) =
        phiPRCrit p b₁ * ((z₂⁻¹ : (RCrit p)ˣ) : RCrit p) := by
      rw [mul_assoc (phiPRCrit p b₁), Units.mul_inv, mul_one]
    have hR : phiPRCrit p b₁ * (z₂ : RCrit p) * ((z₁⁻¹ : (RCrit p)ˣ) : RCrit p) * ((z₂⁻¹ : (RCrit p)ˣ) : RCrit p) =
        phiPRCrit p b₁ * ((z₁⁻¹ : (RCrit p)ˣ) : RCrit p) := by
      calc phiPRCrit p b₁ * (z₂ : RCrit p) * ((z₁⁻¹ : (RCrit p)ˣ) : RCrit p) * ((z₂⁻¹ : (RCrit p)ˣ) : RCrit p)
          = phiPRCrit p b₁ * ((z₂ : RCrit p) * ((z₂⁻¹ : (RCrit p)ˣ) : RCrit p)) * ((z₁⁻¹ : (RCrit p)ˣ) : RCrit p) := by ring
        _ = phiPRCrit p b₁ * ((z₁⁻¹ : (RCrit p)ˣ) : RCrit p) := by rw [Units.mul_inv, mul_one]
    rw [hL, hR] at h; exact h.symm
  have hpow_inv : ∀ k : ℕ, phiPRCrit p b₁ * ((z₁⁻¹ : (RCrit p)ˣ) : RCrit p) ^ k =
      phiPRCrit p b₁ * ((z₂⁻¹ : (RCrit p)ˣ) : RCrit p) ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      calc phiPRCrit p b₁ * ((z₁⁻¹ : (RCrit p)ˣ) : RCrit p) ^ (k + 1)
          = (phiPRCrit p b₁ * ((z₁⁻¹ : (RCrit p)ˣ) : RCrit p) ^ k) * ((z₁⁻¹ : (RCrit p)ˣ) : RCrit p) := by rw [pow_succ]; ring
        _ = (phiPRCrit p b₁ * ((z₂⁻¹ : (RCrit p)ˣ) : RCrit p) ^ k) * ((z₁⁻¹ : (RCrit p)ˣ) : RCrit p) := by rw [ih]
        _ = (phiPRCrit p b₁ * ((z₁⁻¹ : (RCrit p)ˣ) : RCrit p)) * ((z₂⁻¹ : (RCrit p)ˣ) : RCrit p) ^ k := by ring
        _ = (phiPRCrit p b₁ * ((z₂⁻¹ : (RCrit p)ˣ) : RCrit p)) * ((z₂⁻¹ : (RCrit p)ˣ) : RCrit p) ^ k := by rw [hbinv]
        _ = phiPRCrit p b₁ * ((z₂⁻¹ : (RCrit p)ˣ) : RCrit p) ^ (k + 1) := by rw [pow_succ]; ring
  rw [← hz₁_inv, ← hz₂_inv]; exact hpow_inv (p - 1)

/-! ### Part 2B: Exact Binomial & 2-Term Power Law `Φ_p^{p^r}`, Displacement, Isometry, & `1^-`-Density -/

private theorem hasLeadingVal_pow_prime_w12 (p : ℕ) [hp : Fact p.Prime] {q : ℚ}
    {hq1 : q < 1} (hpq1 : (p : ℚ) * q < 1) {x : R1Quot p} (hx : HasLeadingVal p q hq1 x) :
    HasLeadingVal p ((p : ℚ) * q) hpq1 (x ^ p) := by
  have hq0 : 0 ≤ q := by
    by_contra hneg; push Not at hneg
    exact hx.1 (r1ValGe_zero_all p x q hq1 hneg)
  have hiter : ∀ k : ℕ, (hk : (k : ℚ) * q < 1) → HasLeadingVal p ((k : ℚ) * q) hk (x ^ k) := by
    intro k hk; induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, pow_zero]
      exact ⟨by change r1Coeff p 0 one_pos (mkR1 p 1 (inR1_one p)) ≠ 0; rw [r1Coeff_mkR1]; simp,
        fun r hr => by
          change r1Coeff p r (lt_trans hr one_pos) (mkR1 p 1 (inR1_one p)) = 0
          rw [r1Coeff_mkR1]; change (HahnSeries.single (0 : ℚ) (1 : ZMod p)).coeff r = 0
          rw [HahnSeries.coeff_single, ite_eq_right (ne_of_lt hr)]⟩
    | succ k ih =>
      have hk_prev : (k : ℚ) * q < 1 := by push_cast at hk; linarith
      have hsum : (k : ℚ) * q + q < 1 := by push_cast at hk; linarith
      have hmul := (hasLeadingVal_mul_w12 p hsum (ih hk_prev) hx).1
      rw [pow_succ]
      exact hasLeadingVal_congr_w12 p (by push_cast; ring) hmul
  exact hiter p hpq1

private theorem hasLeadingVal_of_pow_prime_w12 (p : ℕ) [hp : Fact p.Prime] {q : ℚ}
    {hq1 : q < 1} {s x : R1Quot p} (hs : s ^ p = x) (hx : HasLeadingVal p q hq1 x) :
    HasLeadingVal p (q / (p : ℚ))
      (by
        have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
        have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.out.one_lt.le
        rw [div_lt_one hp_pos]; linarith) s := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  have hs_ne : s ≠ 0 := fun h0 => hx.1 (by rw [← hs, h0, zero_pow hp.out.ne_zero, r1Coeff_zero])
  obtain ⟨qs, hqs1, _, _, hls⟩ := exists_leadingVal_of_ne_zero p hs_ne
  have hqs_lt : qs < 1 / (p : ℚ) := by
    by_contra hge; push Not at hge
    have hpow0 : s ^ p = 0 := by
      rw [← r1ValGe_one_iff_eq_zero p]
      exact r1ValGe_mono p (by
        have := mul_le_mul_of_nonneg_left hge hp_pos.le
        rwa [mul_one_div_cancel hp_pos.ne'] at this)
        (r1ValGe_pow p (fun r _ hr => hls.2 r hr) p)
    exact hx.1 (by rw [← hs, hpow0, r1Coeff_zero])
  have hpqs_lt1 : (p : ℚ) * qs < 1 := by
    have := mul_lt_mul_of_pos_left hqs_lt hp_pos
    rwa [mul_one_div_cancel hp_pos.ne'] at this
  have hlead_sp := hasLeadingVal_pow_prime_w12 p hpqs_lt1 hls
  rw [hs] at hlead_sp
  have hmul_eq : (p : ℚ) * qs = q := leadingVal_unique p hlead_sp hx
  have hqs_eq : qs = q / (p : ℚ) := by rw [← hmul_eq, mul_div_cancel_left₀ _ hp_pos.ne']
  exact hasLeadingVal_congr_w12 p hqs_eq hls

/-- Iterated `p^j`-th Frobenius root `frobRootR1 p j b` in `R1Quot p` (`(frobRootR1 p (j+1) b)^p = frobRootR1 p j b`). -/
def frobRootR1 (p : ℕ) [Fact p.Prime] : ℕ → R1Quot p → R1Quot p
  | 0, b => b
  | j + 1, b => Classical.choose (R1_frobenius_surjective p (frobRootR1 p j b))

theorem frobRootR1_pow_prime (p : ℕ) [Fact p.Prime] (j : ℕ) (b : R1Quot p) :
    frobRootR1 p (j + 1) b ^ p = frobRootR1 p j b :=
  Classical.choose_spec (R1_frobenius_surjective p (frobRootR1 p j b))

private theorem frobRootR1_hasLeadingVal (p : ℕ) [hp : Fact p.Prime] (j : ℕ) {b : R1Quot p}
    (hb : IsCritBetaElem p (R1Quot p) b) :
    HasLeadingVal p (((p : ℚ) - 1) / (p : ℚ) ^ (j + 1))
      (by
        have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
        have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.out.one_lt.le
        rw [div_lt_one (pow_pos hp_pos (j + 1))]
        have h1 : (p : ℚ) ≤ (p : ℚ) ^ (j + 1) := by
          calc (p : ℚ) = (p : ℚ) ^ 1 := (pow_one _).symm
            _ ≤ (p : ℚ) ^ (j + 1) := pow_le_pow_right₀ hp1 (Nat.succ_pos j)
        linarith) (frobRootR1 p j b) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  induction j with
  | zero =>
    exact hasLeadingVal_congr_w12 p (by rw [pow_one]) ((isCritBetaElem_R1_iff_hasLeadingVal p b).mp hb)
  | succ j ih =>
    have h := hasLeadingVal_of_pow_prime_w12 p (frobRootR1_pow_prime p j b) ih
    exact hasLeadingVal_congr_w12 p (by rw [div_div, ← pow_succ]) h

/-- Exact geometric-root product `P_k(b) := ∏_{j=0}^k b^{1/p^j} = b^{(p - p^{-k})/(p - 1)}` in `R1Quot p`. -/
def phiProdR1 (p : ℕ) [Fact p.Prime] (k : ℕ) (b : R1Quot p) : R1Quot p :=
  ∏ j ∈ Finset.range (k + 1), frobRootR1 p j b

theorem phiProdR1_zero (p : ℕ) [Fact p.Prime] (b : R1Quot p) : phiProdR1 p 0 b = b := by
  simp [phiProdR1, frobRootR1]

theorem phiProdR1_hasLeadingVal (p : ℕ) [hp : Fact p.Prime] (k : ℕ) {b : R1Quot p}
    (hb : IsCritBetaElem p (R1Quot p) b) :
    HasLeadingVal p (1 - 1 / (p : ℚ) ^ (k + 1))
      (by
        have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
        have := div_pos (one_pos (α := ℚ)) (pow_pos hp_pos (k + 1))
        linarith) (phiProdR1 p k b) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  induction k with
  | zero =>
    rw [phiProdR1_zero]
    exact hasLeadingVal_congr_w12 p (by rw [pow_one]; field_simp [hp_pos.ne'])
      ((isCritBetaElem_R1_iff_hasLeadingVal p b).mp hb)
  | succ k ih =>
    have hprod : phiProdR1 p (k + 1) b = phiProdR1 p k b * frobRootR1 p (k + 1) b := by
      unfold phiProdR1; rw [Finset.prod_range_succ]
    rw [hprod]
    have hsum_eq : (1 - 1 / (p : ℚ) ^ (k + 1)) + (((p : ℚ) - 1) / (p : ℚ) ^ (k + 2)) =
        1 - 1 / (p : ℚ) ^ (k + 2) := by
      rw [pow_succ (p : ℚ) (k + 1)]; field_simp [hp_pos.ne', (pow_pos hp_pos (k + 1)).ne']; ring
    have hsum_lt : (1 - 1 / (p : ℚ) ^ (k + 1)) + (((p : ℚ) - 1) / (p : ℚ) ^ (k + 2)) < 1 := by
      rw [hsum_eq]; have := div_pos (one_pos (α := ℚ)) (pow_pos hp_pos (k + 2)); linarith
    have hmul := (hasLeadingVal_mul_w12 p hsum_lt ih (frobRootR1_hasLeadingVal p (k + 1) hb)).1
    exact hasLeadingVal_congr_w12 p hsum_eq hmul

private theorem phiPR1_on_poly_comb (p : ℕ) [hp : Fact p.Prime] {b : R1Quot p}
    (hb : IsCritBetaElem p (R1Quot p) b) (N : ℕ) (c : ℕ → ZMod p) (hc0 : c 0 = 1) :
    let x := ∑ k ∈ Finset.range (N + 1), mkScalar p (c k) * phiProdR1 p k b
    IsCritBetaElem p (R1Quot p) x ∧
    phiPR1 p x =
      (∑ k ∈ Finset.range (N + 1), mkScalar p (c k) * phiProdR1 p k b) -
      (∑ k ∈ Finset.range (N + 1), mkScalar p (c k) * phiProdR1 p (k + 1) b) := by
  dsimp only
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.out.one_lt.le
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.out.two_le
  set x := ∑ k ∈ Finset.range (N + 1), mkScalar p (c k) * phiProdR1 p k b
  have htail_ge : ∀ k : ℕ, 1 ≤ k → R1ValGe p (1 - 1 / (p : ℚ) ^ 2) (phiProdR1 p k b) := by
    intro k hk
    have hlk := phiProdR1_hasLeadingVal p k hb
    have hle : 1 - 1 / (p : ℚ) ^ 2 ≤ 1 - 1 / (p : ℚ) ^ (k + 1) := by
      have hpow : (p : ℚ) ^ 2 ≤ (p : ℚ) ^ (k + 1) := pow_le_pow_right₀ hp1 (by omega)
      have hdiv := one_div_le_one_div_of_le (pow_pos hp_pos 2) hpow
      linarith
    exact r1ValGe_mono p hle (fun r _ hr => hlk.2 r hr)
  have hx_beta : IsCritBetaElem p (R1Quot p) x := by
    rw [isCritBetaElem_R1_iff_hasLeadingVal]
    have hbeta_lt1 : ((p : ℚ) - 1) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; linarith
    have hstrict : ((p : ℚ) - 1) / (p : ℚ) < 1 - 1 / (p : ℚ) ^ 2 := by
      have h1 : ((p : ℚ) - 1) / (p : ℚ) = 1 - 1 / (p : ℚ) := by field_simp [hp_pos.ne']
      rw [h1, sq, sub_lt_sub_iff_left]
      exact one_div_lt_one_div_of_lt hp_pos (by nlinarith)
    have hsplit : x = b + ∑ k ∈ Finset.range N, mkScalar p (c (k + 1)) * phiProdR1 p (k + 1) b := by
      dsimp only [x]; rw [Finset.sum_range_succ', hc0, mkScalar_one, one_mul, phiProdR1_zero, add_comm]
    have hsum_ge : R1ValGe p (1 - 1 / (p : ℚ) ^ 2)
        (∑ k ∈ Finset.range N, mkScalar p (c (k + 1)) * phiProdR1 p (k + 1) b) := by
      refine r1ValGe_sum_w12 p _ _ _ fun k _ => ?_
      have := r1ValGe_mul p (r1ValGe_zero_all p (mkScalar p (c (k + 1)))) (htail_ge (k + 1) (by omega))
      rwa [zero_add] at this
    have hlb := (isCritBetaElem_R1_iff_hasLeadingVal p b).mp hb
    refine ⟨?_, fun r hr => ?_⟩
    · rw [hsplit, r1Coeff_add, hsum_ge _ hbeta_lt1 hstrict, add_zero]; exact hlb.1
    · rw [hsplit, r1Coeff_add, hlb.2 r hr, hsum_ge r (lt_trans hr hbeta_lt1) (lt_trans hr hstrict), add_zero]
  let Q : ℕ → R1Quot p := fun k => ∏ j ∈ Finset.range (k + 1), frobRootR1 p (j + 1) b
  have hQ_pow : ∀ k, Q k ^ p = phiProdR1 p k b := by
    intro k; dsimp only [Q]; unfold phiProdR1
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun j _ => frobRootR1_pow_prime p j b
  have hb_mul_Q : ∀ k, b * Q k = phiProdR1 p (k + 1) b := by
    intro k; dsimp only [Q]; unfold phiProdR1
    rw [Finset.prod_range_succ' (fun j => frobRootR1 p j b) (k + 1), mul_comm]; rfl
  have hQ_ge : ∀ k, R1ValGe p (((p : ℚ) - 1) / (p : ℚ) ^ 2) (Q k) := by
    intro k; dsimp only [Q]; rw [Finset.prod_range_succ']
    have h1 : R1ValGe p (((p : ℚ) - 1) / (p : ℚ) ^ 2) (frobRootR1 p 1 b) :=
      fun r _ hr => (frobRootR1_hasLeadingVal p 1 hb).2 r hr
    have hmul := r1ValGe_mul p (r1ValGe_zero_all p (∏ j ∈ Finset.range k, frobRootR1 p (j + 1 + 1) b)) h1
    rwa [zero_add] at hmul
  have hP_mul_Q_zero : ∀ i k, 1 ≤ i → phiProdR1 p i b * Q k = 0 := by
    intro i k hi
    rw [← r1ValGe_one_iff_eq_zero p]
    have hmul := r1ValGe_mul p (htail_ge i hi) (hQ_ge k)
    apply r1ValGe_mono p _ hmul
    have h1 : (1 : ℚ) - 1 / (p : ℚ) ^ 2 + ((p : ℚ) - 1) / (p : ℚ) ^ 2 = 1 + ((p : ℚ) - 2) / (p : ℚ) ^ 2 := by
      field_simp [(pow_pos hp_pos 2).ne']; ring
    have h2 : (0 : ℚ) ≤ ((p : ℚ) - 2) / (p : ℚ) ^ 2 := div_nonneg (by linarith) (pow_pos hp_pos 2).le
    linarith
  let s := ∑ k ∈ Finset.range (N + 1), mkScalar p (c k) * Q k
  have hs_pow : s ^ p = x := by
    dsimp only [s, x]
    rw [r1_sum_pow_prime_w12]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, hQ_pow]
    have hsc : mkScalar p (c k) ^ p = mkScalar p (c k) := by
      have hpow : ∀ n : ℕ, mkScalar p (c k) ^ n = mkScalar p ((c k) ^ n) := by
        intro n; induction n with
        | zero => simp [mkScalar_one]
        | succ n ihn => rw [pow_succ, pow_succ, ihn, ← mkScalar_mul]
      rw [hpow p, ZMod.pow_card]
    rw [hsc]
  refine ⟨hx_beta, ?_⟩
  rw [phiPR1_eq_of_pow_prime p hx_beta hs_pow]
  have hxs : x * s = ∑ k ∈ Finset.range (N + 1), mkScalar p (c k) * phiProdR1 p (k + 1) b := by
    dsimp only [x, s]
    rw [Finset.sum_mul, Finset.sum_range_succ']
    have hrest : (∑ i ∈ Finset.range N, (mkScalar p (c (i + 1)) * phiProdR1 p (i + 1) b) *
        ∑ k ∈ Finset.range (N + 1), mkScalar p (c k) * Q k) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      calc (mkScalar p (c (i + 1)) * phiProdR1 p (i + 1) b) * (mkScalar p (c k) * Q k)
          = (mkScalar p (c (i + 1)) * mkScalar p (c k)) * (phiProdR1 p (i + 1) b * Q k) := by ring
        _ = 0 := by rw [hP_mul_Q_zero (i + 1) k (by omega), mul_zero]
    rw [hrest, zero_add, hc0, mkScalar_one, one_mul, phiProdR1_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    calc b * (mkScalar p (c k) * Q k) = mkScalar p (c k) * (b * Q k) := by ring
      _ = mkScalar p (c k) * phiProdR1 p (k + 1) b := by rw [hb_mul_Q]
  rw [hxs]

/-- **THEOREM 2B (Exact All-Prime Binomial Iterate Expansion of `Φ_p^n`):**
For EVERY prime `p ≥ 2`, EVERY `n : ℕ`, and EVERY `b ∈ IsCritBetaElem p (R1Quot p)`:
`(phiPR1 p)^[n] b = ∑_{k=0}^n (-1)^k * C(n, k) * P_k(b)`! -/
theorem phiPR1_iterate_binomial (p : ℕ) [Fact p.Prime] (n : ℕ) {b : R1Quot p}
    (hb : IsCritBetaElem p (R1Quot p) b) :
    (phiPR1 p)^[n] b =
      ∑ k ∈ Finset.range (n + 1),
        mkScalar p (((-1 : ZMod p) ^ k) * (Nat.choose n k : ZMod p)) * phiProdR1 p k b := by
  induction n with
  | zero => simp [phiProdR1_zero, mkScalar_one]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have hstep := (phiPR1_on_poly_comb p hb n
      (fun k => ((-1 : ZMod p) ^ k) * (Nat.choose n k : ZMod p)) (by simp)).2
    rw [hstep]
    rw [Finset.sum_range_succ' (fun k =>
        mkScalar p (((-1 : ZMod p) ^ k) * (Nat.choose n k : ZMod p)) * phiProdR1 p k b) n]
    rw [Finset.sum_range_succ (fun k =>
        mkScalar p (((-1 : ZMod p) ^ k) * (Nat.choose n k : ZMod p)) * phiProdR1 p (k + 1) b) n]
    rw [Finset.sum_range_succ' (fun k =>
        mkScalar p (((-1 : ZMod p) ^ k) * (Nat.choose (n + 1) k : ZMod p)) * phiProdR1 p k b) (n + 1)]
    rw [Finset.sum_range_succ (fun k =>
        mkScalar p (((-1 : ZMod p) ^ (k + 1)) * (Nat.choose (n + 1) (k + 1) : ZMod p)) *
          phiProdR1 p (k + 1) b) n]
    have hmid :
        (∑ k ∈ Finset.range n,
          mkScalar p (((-1 : ZMod p) ^ (k + 1)) * (Nat.choose n (k + 1) : ZMod p)) * phiProdR1 p (k + 1) b) -
        (∑ k ∈ Finset.range n,
          mkScalar p (((-1 : ZMod p) ^ k) * (Nat.choose n k : ZMod p)) * phiProdR1 p (k + 1) b) =
        ∑ k ∈ Finset.range n,
          mkScalar p (((-1 : ZMod p) ^ (k + 1)) * (Nat.choose (n + 1) (k + 1) : ZMod p)) *
            phiProdR1 p (k + 1) b := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← sub_mul, sub_eq_add_neg, ← mkScalar_neg_w12, ← mkScalar_add]
      congr 2
      rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]; ring
    have h0 : ((-1 : ZMod p) ^ 0 * (Nat.choose n 0 : ZMod p)) =
              ((-1 : ZMod p) ^ 0 * (Nat.choose (n + 1) 0 : ZMod p)) := by simp
    have hlast : -(mkScalar p (((-1 : ZMod p) ^ n) * (Nat.choose n n : ZMod p)) * phiProdR1 p (n + 1) b) =
        mkScalar p (((-1 : ZMod p) ^ (n + 1)) * (Nat.choose (n + 1) (n + 1) : ZMod p)) *
          phiProdR1 p (n + 1) b := by
      rw [← neg_mul, ← mkScalar_neg_w12]
      congr 2; simp only [Nat.choose_self, Nat.cast_one, mul_one, pow_succ]; ring
    rw [← hmid, h0]
    calc (∑ x ∈ Finset.range n,
            mkScalar p ((-1 : ZMod p) ^ (x + 1) * (Nat.choose n (x + 1) : ZMod p)) * phiProdR1 p (x + 1) b) +
          mkScalar p ((-1 : ZMod p) ^ 0 * (Nat.choose (n + 1) 0 : ZMod p)) * phiProdR1 p 0 b -
        ((∑ x ∈ Finset.range n,
            mkScalar p ((-1 : ZMod p) ^ x * (Nat.choose n x : ZMod p)) * phiProdR1 p (x + 1) b) +
          mkScalar p ((-1 : ZMod p) ^ n * (Nat.choose n n : ZMod p)) * phiProdR1 p (n + 1) b)
        = ((∑ x ∈ Finset.range n,
              mkScalar p ((-1 : ZMod p) ^ (x + 1) * (Nat.choose n (x + 1) : ZMod p)) * phiProdR1 p (x + 1) b) -
            (∑ x ∈ Finset.range n,
              mkScalar p ((-1 : ZMod p) ^ x * (Nat.choose n x : ZMod p)) * phiProdR1 p (x + 1) b)) +
          -(mkScalar p ((-1 : ZMod p) ^ n * (Nat.choose n n : ZMod p)) * phiProdR1 p (n + 1) b) +
          mkScalar p ((-1 : ZMod p) ^ 0 * (Nat.choose (n + 1) 0 : ZMod p)) * phiProdR1 p 0 b := by abel
      _ = _ := by rw [hlast]

private theorem zmod_poly_one_sub_X_pow_coeff (p n k : ℕ) [Fact p.Prime] :
    ((1 - Polynomial.X : Polynomial (ZMod p)) ^ n).coeff k =
      if k ≤ n then ((-1 : ZMod p) ^ k) * (Nat.choose n k : ZMod p) else 0 := by
  have h1 : (1 - Polynomial.X : Polynomial (ZMod p)) ^ n =
      ∑ j ∈ Finset.range (n + 1),
        Polynomial.C (((-1 : ZMod p) ^ j) * (Nat.choose n j : ZMod p)) * Polynomial.X ^ j := by
    rw [sub_eq_add_neg, add_comm (1 : Polynomial (ZMod p)), add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
    have hC1 : ((-1 : Polynomial (ZMod p)) ^ j) = Polynomial.C ((-1 : ZMod p) ^ j) := by
      rw [map_pow, map_neg, map_one]
    have hC2 : (Nat.choose n j : Polynomial (ZMod p)) = Polynomial.C (Nat.choose n j : ZMod p) := by simp
    rw [hC1, hC2, map_mul]; ring
  rw [h1, poly_coeff_finset_sum_w12]
  by_cases hkn : k ≤ n
  · rw [ite_eq_left hkn, Finset.sum_eq_single k]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
    · intro j _ hne; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (Ne.symm hne), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [ite_eq_right hkn]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]

private theorem zmod_poly_sub_pow_prime_pow (p r : ℕ) [Fact p.Prime] (f g : Polynomial (ZMod p)) :
    (f - g) ^ (p ^ r) = f ^ (p ^ r) - g ^ (p ^ r) := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, pow_mul, ih, sub_pow_char, ← pow_mul, ← pow_mul, ← pow_succ]

/-- **HEADLINE THEOREM 2C (Universal All-Prime 2-Term Iterate Law `Φ_p^{p^r}`):**
For EVERY prime `p ≥ 2`, EVERY `r : ℕ`, and EVERY `b ∈ IsCritBetaElem p (R1Quot p)`:
`(phiPR1 p)^[p ^ r] b = b - phiProdR1 p (p ^ r) b` (`≡ b - b^{(p - p^{-p^r})/(p - 1)} mod t`)! -/
theorem phiPR1_iterate_prime_pow (p : ℕ) [hp : Fact p.Prime] (r : ℕ) {b : R1Quot p}
    (hb : IsCritBetaElem p (R1Quot p) b) :
    (phiPR1 p)^[p ^ r] b = b - phiProdR1 p (p ^ r) b := by
  rw [phiPR1_iterate_binomial p (p ^ r) hb]
  have hcoeff : ∀ k ≤ p ^ r, ((-1 : ZMod p) ^ k) * (Nat.choose (p ^ r) k : ZMod p) =
      if k = 0 then 1 else if k = p ^ r then -1 else 0 := by
    intro k hk
    have h1 := zmod_poly_one_sub_X_pow_coeff p (p ^ r) k
    rw [ite_eq_left hk] at h1
    rw [← h1, zmod_poly_sub_pow_prime_pow, one_pow, Polynomial.coeff_sub,
      Polynomial.coeff_one, Polynomial.coeff_X_pow]
    have hpr_pos : p ^ r ≠ 0 := pow_ne_zero r hp.out.ne_zero
    by_cases hk0 : k = 0
    · subst hk0; rw [ite_eq_left rfl, ite_eq_right hpr_pos.symm, sub_zero, ite_eq_left rfl]
    · by_cases hkpr : k = p ^ r
      · subst hkpr; rw [ite_eq_right hpr_pos, ite_eq_left rfl, zero_sub, ite_eq_right hpr_pos, ite_eq_left rfl]
      · rw [ite_eq_right hk0, ite_eq_right hkpr, sub_zero, ite_eq_right hk0, ite_eq_right hkpr]
  have hmid : (∑ k ∈ Finset.range (p ^ r - 1),
      mkScalar p (((-1 : ZMod p) ^ (k + 1)) * (Nat.choose (p ^ r) (k + 1) : ZMod p)) *
        phiProdR1 p (k + 1) b) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hpr_pos : 1 ≤ p ^ r := Nat.one_le_pow r p hp.out.pos
    rw [hcoeff (k + 1) (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      mkScalar_zero, zero_mul]
  have hpr_sub : p ^ r = (p ^ r - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_pow r p hp.out.pos)).symm
  have hsum_split : ∑ k ∈ Finset.range (p ^ r),
      mkScalar p (((-1 : ZMod p) ^ k) * (Nat.choose (p ^ r) k : ZMod p)) * phiProdR1 p k b = b := by
    rw [show Finset.range (p ^ r) = Finset.range ((p ^ r - 1) + 1) by congr 1, Finset.sum_range_succ']
    rw [hmid, zero_add]
    simp [phiProdR1_zero, mkScalar_one]
  have htop : mkScalar p (((-1 : ZMod p) ^ (p ^ r)) * (Nat.choose (p ^ r) (p ^ r) : ZMod p)) *
      phiProdR1 p (p ^ r) b = -phiProdR1 p (p ^ r) b := by
    rw [hcoeff (p ^ r) le_rfl, ite_eq_right (pow_ne_zero r hp.out.ne_zero), ite_eq_left rfl,
      mkScalar_neg_w12, mkScalar_one]; ring
  calc (∑ k ∈ Finset.range (p ^ r + 1),
          mkScalar p ((-1 : ZMod p) ^ k * (Nat.choose (p ^ r) k : ZMod p)) * phiProdR1 p k b)
      = (∑ k ∈ Finset.range (p ^ r),
          mkScalar p ((-1 : ZMod p) ^ k * (Nat.choose (p ^ r) k : ZMod p)) * phiProdR1 p k b) +
        mkScalar p ((-1 : ZMod p) ^ (p ^ r) * (Nat.choose (p ^ r) (p ^ r) : ZMod p)) *
          phiProdR1 p (p ^ r) b := Finset.sum_range_succ _ _
    _ = b + -phiProdR1 p (p ^ r) b := by rw [hsum_split, htop]
    _ = b - phiProdR1 p (p ^ r) b := (sub_eq_add_neg _ _).symm

/-- **HEADLINE THEOREM 2D (Exact Double-Exponential Displacement Law `1 - 1 / p^{p^{v_p(k)} + 1}`):**
For EVERY prime `p ≥ 2`, EVERY `k ≥ 1`, and EVERY `b ∈ IsCritBetaElem p (R1Quot p)`:
`(phiPR1 p)^[k] b - b` has exact leading valuation `1 - 1 / p^{p^{v_p(k)} + 1}`! -/
theorem phiPR1_iterate_displacement (p : ℕ) [hp : Fact p.Prime] {k : ℕ} (hk : 1 ≤ k)
    {b : R1Quot p} (hb : IsCritBetaElem p (R1Quot p) b) :
    HasLeadingVal p (1 - 1 / (p : ℚ) ^ (p ^ (k.factorization p) + 1))
      (by
        have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
        have := div_pos (one_pos (α := ℚ)) (pow_pos hp_pos (p ^ (k.factorization p) + 1))
        linarith) ((phiPR1 p)^[k] b - b) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.out.one_lt.le
  set r := k.factorization p
  set q := p ^ r
  set m := k / q
  have hq_pos : 1 ≤ q := Nat.one_le_pow r p hp.out.pos
  have hk_eq : k = q * m := (Nat.mul_div_cancel' (Nat.ordProj_dvd k p)).symm
  have hm_ndvd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp.out (by omega)
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hk_eq; omega
  have hq_le_k : q ≤ k := by rw [hk_eq]; exact Nat.le_mul_of_pos_right q hm_pos
  have hpoly_eq : (1 - Polynomial.X : Polynomial (ZMod p)) ^ k =
      (1 - Polynomial.X ^ q : Polynomial (ZMod p)) ^ m := by
    rw [hk_eq, pow_mul, zmod_poly_sub_pow_prime_pow, one_pow]
  have hpoly_coeff : ∀ j : ℕ, ((1 - Polynomial.X ^ q : Polynomial (ZMod p)) ^ m).coeff j =
      if q ∣ j ∧ j / q ≤ m then ((-1 : ZMod p) ^ (j / q)) * (Nat.choose m (j / q) : ZMod p) else 0 := by
    intro j
    have hcomp : (1 - Polynomial.X ^ q : Polynomial (ZMod p)) ^ m =
        ((1 - Polynomial.X : Polynomial (ZMod p)) ^ m).comp (Polynomial.X ^ q) := by
      rw [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp]
    rw [hcomp, coeff_comp_X_pow _ hq_pos, zmod_poly_one_sub_X_pow_coeff]
    by_cases hdvd : q ∣ j
    · by_cases hle : j / q ≤ m <;> simp [hdvd, hle]
    · simp [hdvd]
  have hbin_coeff : ∀ j ≤ k, ((-1 : ZMod p) ^ j) * (Nat.choose k j : ZMod p) =
      if q ∣ j ∧ j / q ≤ m then ((-1 : ZMod p) ^ (j / q)) * (Nat.choose m (j / q) : ZMod p) else 0 := by
    intro j hj
    have h := zmod_poly_one_sub_X_pow_coeff p k j
    rw [ite_eq_left hj, hpoly_eq, hpoly_coeff] at h
    exact h.symm
  have hsub_eq : (phiPR1 p)^[k] b - b =
      ∑ j ∈ Finset.Ico q (k + 1),
        mkScalar p (((-1 : ZMod p) ^ j) * (Nat.choose k j : ZMod p)) * phiProdR1 p j b := by
    rw [phiPR1_iterate_binomial p k hb]
    have hsplit1 : Finset.range (k + 1) = insert 0 (Finset.Ico 1 (k + 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit1, Finset.sum_insert (by simp)]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, mkScalar_one, one_mul,
      phiProdR1_zero, add_sub_cancel_left]
    symm
    refine Finset.sum_subset (fun j hj => by rw [Finset.mem_Ico] at hj ⊢; omega) ?_
    intro j hj hnot
    rw [Finset.mem_Ico] at hj hnot
    have hlt_q : j < q := by omega
    have hndvd : ¬ q ∣ j := fun hd => absurd (Nat.le_of_dvd (by omega) hd) (by omega)
    rw [hbin_coeff j (by omega), ite_eq_right (fun h => hndvd h.1), mkScalar_zero, zero_mul]
  rw [hsub_eq]
  have hq_mem : q ∈ Finset.Ico q (k + 1) := by rw [Finset.mem_Ico]; omega
  have hsplit_q : Finset.Ico q (k + 1) = insert q (Finset.Ico (q + 1) (k + 1)) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hsplit_q, Finset.sum_insert (by simp)]
  have hcq : ((-1 : ZMod p) ^ q) * (Nat.choose k q : ZMod p) = -(m : ZMod p) := by
    rw [hbin_coeff q hq_le_k, ite_eq_left ⟨dvd_refl q, by rw [Nat.div_self (by omega)]; exact hm_pos⟩,
      Nat.div_self (by omega), pow_one, Nat.choose_one_right]; ring
  have hm_ne : (-(m : ZMod p)) ≠ 0 := by
    intro h0; exact hm_ndvd ((ZMod.natCast_eq_zero_iff m p).mp (neg_eq_zero.mp h0))
  have hlPq := phiProdR1_hasLeadingVal p q hb
  have hq_lt1 : 1 - 1 / (p : ℚ) ^ (q + 1) < 1 := by
    have := div_pos (one_pos (α := ℚ)) (pow_pos hp_pos (q + 1)); linarith
  have htail_ge : R1ValGe p (1 - 1 / (p : ℚ) ^ (q + 2))
      (∑ j ∈ Finset.Ico (q + 1) (k + 1),
        mkScalar p (((-1 : ZMod p) ^ j) * (Nat.choose k j : ZMod p)) * phiProdR1 p j b) := by
    refine r1ValGe_sum_w12 p _ _ _ fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have hlj := phiProdR1_hasLeadingVal p j hb
    have hle : 1 - 1 / (p : ℚ) ^ (q + 2) ≤ 1 - 1 / (p : ℚ) ^ (j + 1) := by
      have hpow : (p : ℚ) ^ (q + 2) ≤ (p : ℚ) ^ (j + 1) := pow_le_pow_right₀ hp1 (by omega)
      linarith [one_div_le_one_div_of_le (pow_pos hp_pos (q + 2)) hpow]
    have hmul := r1ValGe_mul p (r1ValGe_zero_all p (mkScalar p (((-1 : ZMod p) ^ j) * (Nat.choose k j : ZMod p))))
      (r1ValGe_mono p hle (fun s _ hs => hlj.2 s hs))
    rwa [zero_add] at hmul
  have hstrict : 1 - 1 / (p : ℚ) ^ (q + 1) < 1 - 1 / (p : ℚ) ^ (q + 2) := by
    have hlt_pow : (p : ℚ) ^ (q + 1) < (p : ℚ) ^ (q + 2) :=
      pow_lt_pow_right₀ (by exact_mod_cast hp.out.one_lt) (by omega)
    linarith [one_div_lt_one_div_of_lt (pow_pos hp_pos (q + 1)) hlt_pow]
  refine ⟨?_, fun s hs => ?_⟩
  · rw [r1Coeff_add, r1Coeff_mkScalar_mul_w12, hcq, htail_ge _ hq_lt1 hstrict, add_zero]
    exact mul_ne_zero hm_ne hlPq.1
  · rw [r1Coeff_add, r1Coeff_mkScalar_mul_w12, hlPq.2 s hs, mul_zero,
      htail_ge s (lt_trans hs hq_lt1) (lt_trans hs hstrict), add_zero]

/-- **COROLLARY 2E (Unconditional Cycle-Freeness of `Φ_p` in BOTH `R1Quot p` and `RCrit p`):**
For EVERY prime `p ≥ 2` and EVERY `k ≥ 1`:
1. `∀ b ∈ IsCritBetaElem p (R1Quot p), (phiPR1 p)^[k] b ≠ b`;
2. `∀ b ∈ IsCritBetaElem p (RCrit p), (phiPRCrit p)^[k] b ≠ b`! -/
theorem phiP_cycle_free_R1_and_RCrit (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) :
    (∀ b : R1Quot p, IsCritBetaElem p (R1Quot p) b → (phiPR1 p)^[k] b ≠ b) ∧
    (∀ b : RCrit p, IsCritBetaElem p (RCrit p) b → (phiPRCrit p)^[k] b ≠ b) := by
  have hR1 : ∀ b : R1Quot p, IsCritBetaElem p (R1Quot p) b → (phiPR1 p)^[k] b ≠ b := by
    intro b hb heq
    have hdisp := phiPR1_iterate_displacement p hk hb
    rw [heq, sub_self] at hdisp
    exact hdisp.1 (r1Coeff_zero p _ _)
  refine ⟨hR1, fun b hb heq => ?_⟩
  obtain ⟨n, u, rfl⟩ := exists_toRCrit p b
  have hu := isCritBetaElem_R1_of_toRCrit p n hb
  have hiter_comm : ∀ j : ℕ, toRCrit p n ((phiPR1 p)^[j] u) = (phiPRCrit p)^[j] (toRCrit p n u) ∧
      IsCritBetaElem p (R1Quot p) ((phiPR1 p)^[j] u) := by
    intro j; induction j with
    | zero => exact ⟨rfl, hu⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih.1]
      exact ⟨phiPRCrit_toRCrit p n ih.2, phiPR1_preserves_isCritBeta p ih.2⟩
  rw [← (hiter_comm k).1] at heq
  exact hR1 u hu (toRCrit_injective p n heq)

/-- **THEOREM 2F (All-Prime Exact Ultrametric Isometry of `Φ_p` on `IsCritBetaElem p`):**
For EVERY prime `p ≥ 2` and EVERY `b₁, b₂ ∈ IsCritBetaElem p (R1Quot p)` with `HasLeadingVal p q (b₁ - b₂)`:
1. `HasLeadingVal p q (phiPR1 p b₁ - phiPR1 p b₂)` (exact ultrametric isometry!);
2. Whenever `((p : ℚ) - 1) / (p : ℚ) < q` (same leading coefficient, automatic at `p = 2`!),
   the exact non-isometry term `(phiPR1 p b₁ - phiPR1 p b₂) - (b₁ - b₂)` has exact leading valuation
   `((p : ℚ) - 1) / (p : ℚ) + q / (p : ℚ)`! -/
theorem phiPR1_ultrametric_isometry (p : ℕ) [hp : Fact p.Prime] {b₁ b₂ : R1Quot p}
    (hb₁ : IsCritBetaElem p (R1Quot p) b₁) (hb₂ : IsCritBetaElem p (R1Quot p) b₂)
    {q : ℚ} {hq1 : q < 1} (hdiff : HasLeadingVal p q hq1 (b₁ - b₂)) :
    HasLeadingVal p q hq1 (phiPR1 p b₁ - phiPR1 p b₂) ∧
    (((p : ℚ) - 1) / (p : ℚ) < q →
      HasLeadingVal p (((p : ℚ) - 1) / (p : ℚ) + q / (p : ℚ))
        (by
          have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
          have h1 : q / (p : ℚ) < 1 / (p : ℚ) := div_lt_div_of_pos_right hq1 hp_pos
          have h2 : ((p : ℚ) - 1) / (p : ℚ) + 1 / (p : ℚ) = 1 := by field_simp [hp_pos.ne']; ring
          linarith) ((phiPR1 p b₁ - phiPR1 p b₂) - (b₁ - b₂))) := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.out.two_le
  obtain ⟨s₁, hs₁⟩ := R1_frobenius_surjective p b₁
  obtain ⟨s₂, hs₂⟩ := R1_frobenius_surjective p b₂
  have hdecomp : phiPR1 p b₁ - phiPR1 p b₂ = (b₁ - b₂) - ((b₁ - b₂) * s₁ + b₂ * (s₁ - s₂)) := by
    rw [phiPR1_eq_of_pow_prime p hb₁ hs₁, phiPR1_eq_of_pow_prime p hb₂ hs₂]; ring
  have hls₁ := hasLeadingVal_of_pow_prime_w12 p hs₁ ((isCritBetaElem_R1_iff_hasLeadingVal p b₁).mp hb₁)
  have hlb₂ := (isCritBetaElem_R1_iff_hasLeadingVal p b₂).mp hb₂
  have hdiff_pow : (s₁ - s₂) ^ p = b₁ - b₂ := by rw [sub_pow_char, hs₁, hs₂]
  have hlsdiff := hasLeadingVal_of_pow_prime_w12 p hdiff_pow hdiff
  have h1_ge : R1ValGe p (q + (((p : ℚ) - 1) / (p : ℚ)) / (p : ℚ)) ((b₁ - b₂) * s₁) :=
    r1ValGe_mul p (fun r _ hr => hdiff.2 r hr) (fun r _ hr => hls₁.2 r hr)
  have h2_ge : R1ValGe p (((p : ℚ) - 1) / (p : ℚ) + q / (p : ℚ)) (b₂ * (s₁ - s₂)) :=
    r1ValGe_mul p (fun r _ hr => hlb₂.2 r hr) (fun r _ hr => hlsdiff.2 r hr)
  have hq_lt_t1 : q < q + (((p : ℚ) - 1) / (p : ℚ)) / (p : ℚ) := by
    have : (0 : ℚ) < (((p : ℚ) - 1) / (p : ℚ)) / (p : ℚ) :=
      div_pos (div_pos (by linarith) hp_pos) hp_pos
    linarith
  have hq_lt_t2 : q < ((p : ℚ) - 1) / (p : ℚ) + q / (p : ℚ) := by
    have hmul : (p : ℚ) * q < (p : ℚ) - 1 + q := by nlinarith
    have hdiv : q < ((p : ℚ) - 1 + q) / (p : ℚ) := by rw [lt_div_iff₀ hp_pos]; linarith
    have heq : ((p : ℚ) - 1 + q) / (p : ℚ) = ((p : ℚ) - 1) / (p : ℚ) + q / (p : ℚ) := by ring
    linarith
  constructor
  · rw [hdecomp]
    refine ⟨?_, fun r hr => ?_⟩
    · rw [r1Coeff_sub, r1Coeff_add, h1_ge q hq1 hq_lt_t1, h2_ge q hq1 hq_lt_t2, add_zero, sub_zero]
      exact hdiff.1
    · rw [r1Coeff_sub, r1Coeff_add, hdiff.2 r hr,
        h1_ge r (lt_trans hr hq1) (lt_trans hr hq_lt_t1),
        h2_ge r (lt_trans hr hq1) (lt_trans hr hq_lt_t2), add_zero, sub_zero]
  · intro hq_gt
    have hsum_lt1 : ((p : ℚ) - 1) / (p : ℚ) + q / (p : ℚ) < 1 := by
      have h1 : q / (p : ℚ) < 1 / (p : ℚ) := div_lt_div_of_pos_right hq1 hp_pos
      have h2 : ((p : ℚ) - 1) / (p : ℚ) + 1 / (p : ℚ) = 1 := by field_simp [hp_pos.ne']; ring
      linarith
    have hstrict_t1 : ((p : ℚ) - 1) / (p : ℚ) + q / (p : ℚ) < q + (((p : ℚ) - 1) / (p : ℚ)) / (p : ℚ) := by
      have h1 : ((p : ℚ) - 1) / (p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) < ((p : ℚ) - 1) / (p : ℚ) * q :=
        mul_lt_mul_of_pos_left hq_gt (div_pos (by linarith) hp_pos)
      have h2 : q + (((p : ℚ) - 1) / (p : ℚ)) / (p : ℚ) - (((p : ℚ) - 1) / (p : ℚ) + q / (p : ℚ)) =
          ((p : ℚ) - 1) / (p : ℚ) * (q - ((p : ℚ) - 1) / (p : ℚ)) := by
        field_simp [hp_pos.ne']; ring
      have h3 : (0 : ℚ) < ((p : ℚ) - 1) / (p : ℚ) * (q - ((p : ℚ) - 1) / (p : ℚ)) :=
        mul_pos (div_pos (by linarith) hp_pos) (by linarith)
      linarith
    have hl_t2 := (hasLeadingVal_mul_w12 p hsum_lt1 hlb₂ hlsdiff).1
    have hsub_eq : (phiPR1 p b₁ - phiPR1 p b₂) - (b₁ - b₂) = -((b₁ - b₂) * s₁ + b₂ * (s₁ - s₂)) := by
      rw [hdecomp]; ring
    rw [hsub_eq]
    refine ⟨?_, fun r hr => ?_⟩
    · rw [show -((b₁ - b₂) * s₁ + b₂ * (s₁ - s₂)) = 0 - ((b₁ - b₂) * s₁ + b₂ * (s₁ - s₂)) by ring,
        r1Coeff_sub, r1Coeff_zero, r1Coeff_add, h1_ge _ hsum_lt1 hstrict_t1, zero_add, zero_sub]
      exact neg_ne_zero.mpr hl_t2.1
    · rw [show -((b₁ - b₂) * s₁ + b₂ * (s₁ - s₂)) = 0 - ((b₁ - b₂) * s₁ + b₂ * (s₁ - s₂)) by ring,
        r1Coeff_sub, r1Coeff_zero, r1Coeff_add,
        h1_ge r (lt_trans hr hsum_lt1) (lt_trans hr hstrict_t1), hl_t2.2 r hr, add_zero, sub_zero]

/-- **THEOREM 2G (1-Line `1^-`-Density of `im(Φ_p^K)` in `IsCritBetaElem p (R1Quot p)` for ALL `p, K`):**
For EVERY prime `p ≥ 2`, EVERY `K : ℕ`, EVERY `b ∈ IsCritBetaElem p (R1Quot p)` (even dead!),
and EVERY target precision `q < 1`, there exists `x ∈ IsCritBetaElem p (R1Quot p)` such that
`b' = (phiPR1 p)^[K] x` satisfies `R1ValGe p q (b' - b)`!
(1-line witness: `x := (phiPR1 p)^[p ^ R - K] b`, so `b' = (phiPR1 p)^[p ^ R] b = b - P_{p^R}(b)`!) -/
theorem phiPR1_image_one_minus_dense (p : ℕ) [hp : Fact p.Prime] (K : ℕ) {b : R1Quot p}
    (hb : IsCritBetaElem p (R1Quot p) b) (q : ℚ) (hq1 : q < 1) :
    ∃ x : R1Quot p, IsCritBetaElem p (R1Quot p) x ∧
      R1ValGe p q ((phiPR1 p)^[K] x - b) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  have hp2 : 2 ≤ p := hp.out.two_le
  have h1q_pos : 0 < 1 - q := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - q))
  let R := max K N
  have hK_le : K ≤ p ^ R := le_trans (le_max_left K N)
    (le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hp2 R))
  have hN_le : N ≤ p ^ R + 1 := le_trans (le_max_right K N)
    (le_trans Nat.lt_two_pow_self.le (Nat.le_succ_of_le (Nat.pow_le_pow_left hp2 R)))
  have hiter_beta : ∀ m : ℕ, IsCritBetaElem p (R1Quot p) ((phiPR1 p)^[m] b) := by
    intro m; induction m with
    | zero => exact hb
    | succ m ih => rw [Function.iterate_succ_apply']; exact phiPR1_preserves_isCritBeta p ih
  refine ⟨(phiPR1 p)^[p ^ R - K] b, hiter_beta (p ^ R - K), ?_⟩
  rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hK_le, phiPR1_iterate_prime_pow p R hb,
    show b - phiProdR1 p (p ^ R) b - b = -phiProdR1 p (p ^ R) b by ring]
  apply r1ValGe_neg_w12
  have hl := phiProdR1_hasLeadingVal p (p ^ R) hb
  apply r1ValGe_mono p _ (fun r _ hr => hl.2 r hr)
  have hpow_gt : (N : ℚ) < (p : ℚ) ^ (p ^ R + 1) := by
    have h1 : N < p ^ (p ^ R + 1) := lt_of_le_of_lt hN_le
      (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp2 _))
    exact_mod_cast h1
  have hinv_lt : 1 / (p : ℚ) ^ (p ^ R + 1) < 1 - q := by
    rw [div_lt_iff₀ (pow_pos hp_pos _)]
    have h1 := (div_lt_iff₀ h1q_pos).mp hN
    nlinarith
  linarith

/-! ### Part 2C: Exact All-Prime Orbit Depth `p^{v_p(m - 1)}` on `b_m = t^{(p-1)/p} - t^{1 - 1/p^m}` -/

private def tBetaW12 (p : ℕ) [hp : Fact p.Prime] : R1Quot p :=
  monomR1 p (((p : ℚ) - 1) / (p : ℚ))
    (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hp.out.one_lt.le)) (by exact_mod_cast hp.out.pos.le))
    ⟨(p : ℤ) - 1, 1, by push_cast; rw [pow_one]⟩

private def rayMonomW12 (p k : ℕ) [hp : Fact p.Prime] : R1Quot p :=
  monomR1 p (1 - 1 / (p : ℚ) ^ k)
    (by
      have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
      have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.out.one_lt.le
      have hle : (1 : ℚ) / (p : ℚ) ^ k ≤ 1 := by
        rw [div_le_one (pow_pos hp_pos k)]; exact one_le_pow₀ hp1
      linarith)
    (isZInvP_sub (isZInvP_one p) (isZInvP_inv_pow_w12 p k))

private theorem r1Coeff_pow_prime_w12 (p : ℕ) [hp : Fact p.Prime] (z : R1Quot p)
    (q : ℚ) (hq1 : q < 1) (hpq1 : (p : ℚ) * q < 1) :
    r1Coeff p ((p : ℚ) * q) hpq1 (z ^ p) = r1Coeff p q hq1 z := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  obtain ⟨M, hM⟩ := exists_inR1Layer p z
  rw [eq_sum_of_inR1Layer p M hM, r1_sum_pow_prime_w12, r1Coeff_sum_w12, r1Coeff_sum_w12]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hr_lt1 : (r.1 : ℚ) / (p : ℚ) ^ M < 1 := by
    rw [div_lt_one (pow_pos hp_pos M)]; exact_mod_cast r.isLt
  have hsc : mkScalar p (r1Coeff p ((r.1 : ℚ) / (p : ℚ) ^ M) hr_lt1 z) ^ p =
      mkScalar p (r1Coeff p ((r.1 : ℚ) / (p : ℚ) ^ M) hr_lt1 z) := by
    have hpow : ∀ n : ℕ, mkScalar p (r1Coeff p ((r.1 : ℚ) / (p : ℚ) ^ M) hr_lt1 z) ^ n =
        mkScalar p ((r1Coeff p ((r.1 : ℚ) / (p : ℚ) ^ M) hr_lt1 z) ^ n) := by
      intro n; induction n with
      | zero => simp [mkScalar_one]
      | succ n ihn => rw [pow_succ, pow_succ, ihn, ← mkScalar_mul]
    rw [hpow p, ZMod.pow_card]
  rw [mul_pow, hsc, r1Coeff_mkScalar_mul_w12, r1Coeff_mkScalar_mul_w12]
  congr 1
  rw [← pow_mul, monomR1_pow_w12, monomR1_pow_w12]
  unfold monomR1; rw [r1Coeff_mkR1, r1Coeff_mkR1, tQ, tQ, HahnSeries.coeff_single, HahnSeries.coeff_single]
  have heq_iff : ((p : ℚ) * q = ((r.1 * p : ℕ) : ℚ) * (1 / (p : ℚ) ^ M)) ↔
      (q = (r.1 : ℚ) * (1 / (p : ℚ) ^ M)) := by
    push_cast
    constructor
    · intro h; apply mul_left_cancel₀ hp_pos.ne'
      calc (p : ℚ) * q = (r.1 : ℚ) * (p : ℚ) * (1 / (p : ℚ) ^ M) := h
        _ = (p : ℚ) * ((r.1 : ℚ) * (1 / (p : ℚ) ^ M)) := by ring
    · intro h
      calc (p : ℚ) * q = (p : ℚ) * ((r.1 : ℚ) * (1 / (p : ℚ) ^ M)) := by rw [h]
        _ = (r.1 : ℚ) * (p : ℚ) * (1 / (p : ℚ) ^ M) := by ring
  by_cases hcond : q = (r.1 : ℚ) * (1 / (p : ℚ) ^ M)
  · rw [ite_eq_left (heq_iff.mpr hcond), ite_eq_left hcond]
  · rw [ite_eq_right (fun h => hcond (heq_iff.mp h)), ite_eq_right hcond]

/-- Canonical depth-`p^{v_p(m-1)}` test element `b_m = t^{(p-1)/p} - t^{1 - 1/p^m} ∈ R1Quot p` (`m ≥ 2`). -/
def phiDepthTestBm (p m : ℕ) [hp : Fact p.Prime] : R1Quot p :=
  tBetaW12 p - rayMonomW12 p m

private theorem phiProdR1_tBeta_eq (p k : ℕ) [hp : Fact p.Prime] :
    phiProdR1 p k (tBetaW12 p) = rayMonomW12 p (k + 1) := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.out.one_lt.le
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.out.two_le
  let mRoot : ℕ → R1Quot p := fun j =>
    monomR1 p (((p : ℚ) - 1) / (p : ℚ) ^ (j + 1))
      (div_nonneg (by linarith) (pow_pos hp_pos _).le)
      ⟨(p : ℤ) - 1, j + 1, by push_cast; rfl⟩
  have hmRoot_pow : ∀ j, mRoot (j + 1) ^ p = mRoot j := by
    intro j; dsimp only [mRoot]; unfold monomR1
    rw [← mkR1_pow, mkR1_eq_iff, tQ, tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
    have heq : (p : ℚ) * (((p : ℚ) - 1) / (p : ℚ) ^ (j + 2)) = ((p : ℚ) - 1) / (p : ℚ) ^ (j + 1) := by
      rw [pow_succ (p : ℚ) (j + 1)]; field_simp [hp_pos.ne', (pow_pos hp_pos (j + 1)).ne']
    rw [heq]; exact truncEq_refl _
  have hroot_diff : ∀ j, R1ValGe p (1 / (p : ℚ) ^ j) (frobRootR1 p j (tBetaW12 p) - mRoot j) := by
    intro j; induction j with
    | zero =>
      have h0 : frobRootR1 p 0 (tBetaW12 p) = mRoot 0 := by
        dsimp only [frobRootR1, mRoot, tBetaW12]; unfold monomR1; rw [mkR1_eq_iff, pow_one]; exact truncEq_refl _
      rw [h0, sub_self]; exact r1ValGe_zero p _
    | succ j ih =>
      have hle_inv : (1 : ℚ) / (p : ℚ) ^ (j + 1) ≤ 1 / (p : ℚ) := by
        apply one_div_le_one_div_of_le hp_pos
        calc (p : ℚ) = (p : ℚ) ^ 1 := (pow_one _).symm
          _ ≤ (p : ℚ) ^ (j + 1) := pow_le_pow_right₀ hp1 (Nat.succ_pos j)
      apply r1ValGe_of_pow_prime_valGe p hle_inv
      rw [sub_pow_char, frobRootR1_pow_prime, hmRoot_pow]
      have h2 : (p : ℚ) * (1 / (p : ℚ) ^ (j + 1)) = 1 / (p : ℚ) ^ j := by
        rw [pow_succ]; field_simp [hp_pos.ne', (pow_pos hp_pos j).ne']
      rwa [h2]
  have hprod_m : ∀ k, (∏ j ∈ Finset.range (k + 1), mRoot j) = rayMonomW12 p (k + 1) := by
    intro k; induction k with
    | zero =>
      rw [Finset.prod_range_one]; dsimp only [mRoot, rayMonomW12]; unfold monomR1; rw [mkR1_eq_iff, pow_one]
      have heq : ((p : ℚ) - 1) / (p : ℚ) = 1 - 1 / (p : ℚ) := by field_simp [hp_pos.ne']
      rw [heq]; exact truncEq_refl _
    | succ k ih =>
      rw [Finset.prod_range_succ, ih]; dsimp only [mRoot, rayMonomW12]; unfold monomR1
      rw [← mkR1_mul, mkR1_eq_iff, tQ, tQ, tQ, HahnSeries.single_mul_single, one_mul]
      have heq : 1 - 1 / (p : ℚ) ^ (k + 1) + ((p : ℚ) - 1) / (p : ℚ) ^ (k + 2) =
          1 - 1 / (p : ℚ) ^ (k + 2) := by
        rw [pow_succ (p : ℚ) (k + 1)]; field_simp [hp_pos.ne', (pow_pos hp_pos (k + 1)).ne']; ring
      rw [heq]; exact truncEq_refl _
  rw [← hprod_m k]
  induction k with
  | zero =>
    rw [phiProdR1_zero, Finset.prod_range_one]
    dsimp only [tBetaW12, mRoot]; unfold monomR1; rw [mkR1_eq_iff, pow_one]; exact truncEq_refl _
  | succ k ih =>
    have h1 : phiProdR1 p (k + 1) (tBetaW12 p) = phiProdR1 p k (tBetaW12 p) * frobRootR1 p (k + 1) (tBetaW12 p) := by
      unfold phiProdR1; rw [Finset.prod_range_succ]
    rw [h1, Finset.prod_range_succ, ih]
    apply sub_eq_zero.mp
    rw [← mul_sub, ← r1ValGe_one_iff_eq_zero p]
    have hge1 : R1ValGe p (1 - 1 / (p : ℚ) ^ (k + 1)) (∏ j ∈ Finset.range (k + 1), mRoot j) := by
      rw [hprod_m k]; exact r1ValGe_of_monom_w12 p _ _ _
    have hmul := r1ValGe_mul p hge1 (hroot_diff (k + 1))
    have hsum : 1 - 1 / (p : ℚ) ^ (k + 1) + 1 / (p : ℚ) ^ (k + 1) = 1 := by ring
    rwa [hsum] at hmul

private theorem rayMonomW12_valGe (p j : ℕ) [hp : Fact p.Prime] :
    R1ValGe p (1 - 1 / (p : ℚ)) (rayMonomW12 p (j + 1)) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.out.one_lt.le
  have hle : 1 - 1 / (p : ℚ) ≤ 1 - 1 / (p : ℚ) ^ (j + 1) := by
    have hpow : (p : ℚ) ≤ (p : ℚ) ^ (j + 1) := by
      calc (p : ℚ) = (p : ℚ) ^ 1 := (pow_one _).symm
        _ ≤ (p : ℚ) ^ (j + 1) := pow_le_pow_right₀ hp1 (Nat.succ_pos j)
    linarith [one_div_le_one_div_of_le hp_pos hpow]
  exact r1ValGe_mono p hle (r1ValGe_of_monom_w12 p _ _ _)

private theorem rayMonomW12_mul_coeff (p j k : ℕ) [hp : Fact p.Prime] (z : R1Quot p)
    (hz0 : r1Coeff p 0 one_pos z = 1)
    (hz_gap : ∀ (q : ℚ) (hq0 : 0 < q) (hq_lt : q < ((p : ℚ) - 1) / (p : ℚ) ^ 2),
      r1Coeff p q (by
        have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
        have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.out.two_le
        have h1 : ((p : ℚ) - 1) / (p : ℚ) ^ 2 < 1 := by rw [div_lt_one (pow_pos hp_pos 2)]; nlinarith
        linarith) z = 0)
    (hqk1 : 1 - 1 / (p : ℚ) ^ k < 1) :
    r1Coeff p (1 - 1 / (p : ℚ) ^ k) hqk1 (rayMonomW12 p (j + 1) * z) =
    if j = 0 then
      r1Coeff p (1 / (p : ℚ) - 1 / (p : ℚ) ^ k)
        (by
          have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
          have h1 : (1 : ℚ) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; exact_mod_cast hp.out.one_lt
          have := div_pos (one_pos (α := ℚ)) (pow_pos hp_pos k)
          linarith) z
    else if j + 1 = k then 1
    else 0 := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.out.one_lt.le
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.out.two_le
  obtain ⟨fz, hfz_eq⟩ := Quotient.exists_rep z
  have hfz : InR1 p fz.1 := fz.2
  have hmz : z = mkR1 p fz.1 hfz := hfz_eq.symm
  unfold rayMonomW12 monomR1
  rw [hmz, ← mkR1_mul, r1Coeff_mkR1, tQ, HahnSeries.coeff_single_mul, one_mul]
  have hdiff_exp : 1 - 1 / (p : ℚ) ^ k - (1 - 1 / (p : ℚ) ^ (j + 1)) =
      1 / (p : ℚ) ^ (j + 1) - 1 / (p : ℚ) ^ k := by ring
  rw [hdiff_exp]
  by_cases hj0 : j = 0
  · subst hj0; rw [ite_eq_left rfl, pow_one, r1Coeff_mkR1]
  · rw [ite_eq_right hj0]
    by_cases hjk : j + 1 = k
    · rw [ite_eq_left hjk, hjk, sub_self]
      have := hz0; rwa [hmz, r1Coeff_mkR1] at this
    · rw [ite_eq_right hjk]
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have hpos_d : 0 < 1 / (p : ℚ) ^ (j + 1) - 1 / (p : ℚ) ^ k := by
          have hpow : (p : ℚ) ^ (j + 1) < (p : ℚ) ^ k :=
            pow_lt_pow_right₀ (by exact_mod_cast hp.out.one_lt) hlt
          linarith [one_div_lt_one_div_of_lt (pow_pos hp_pos (j + 1)) hpow]
        have hlt_gap : 1 / (p : ℚ) ^ (j + 1) - 1 / (p : ℚ) ^ k < ((p : ℚ) - 1) / (p : ℚ) ^ 2 := by
          have hpow : (p : ℚ) ^ 2 ≤ (p : ℚ) ^ (j + 1) := pow_le_pow_right₀ hp1 (by omega)
          have h1 : 1 / (p : ℚ) ^ (j + 1) ≤ 1 / (p : ℚ) ^ 2 :=
            one_div_le_one_div_of_le (pow_pos hp_pos 2) hpow
          have h2 : 1 / (p : ℚ) ^ 2 ≤ ((p : ℚ) - 1) / (p : ℚ) ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (pow_pos hp_pos 2).le
          have h3 : (0 : ℚ) < 1 / (p : ℚ) ^ k := div_pos one_pos (pow_pos hp_pos k)
          linarith
        have h0 := hz_gap _ hpos_d hlt_gap
        rwa [hmz, r1Coeff_mkR1] at h0
      · have hneg_d : 1 / (p : ℚ) ^ (j + 1) - 1 / (p : ℚ) ^ k < 0 := by
          have hpow : (p : ℚ) ^ k < (p : ℚ) ^ (j + 1) :=
            pow_lt_pow_right₀ (by exact_mod_cast hp.out.one_lt) hgt
          linarith [one_div_lt_one_div_of_lt (pow_pos hp_pos k) hpow]
        by_contra hne
        have hnn := (hfz.1 _ ((HahnSeries.mem_support _ _).mpr hne)).1
        linarith

/-- **All-Prime Ray-1 Telescoping Obstruction Lemma:**
For ANY `N : ℕ` and ANY `α : ℕ → ZMod p` with `α 0 = 1`, let
`c := ∑_{j=0}^N α_j * t^{1 - 1/p^{j+1}} ∈ R1Quot p`.
If `∃ z : R1Quot p, z ^ p - c * z = 1`, then `∑_{j=0}^N α_j = 0` in `ZMod p`! -/
theorem ray1_sum_zero_of_split_comb (p : ℕ) [hp : Fact p.Prime] (N : ℕ) (α : ℕ → ZMod p)
    (hα0 : α 0 = 1) :
    let c : R1Quot p := ∑ j ∈ Finset.range (N + 1), mkScalar p (α j) * rayMonomW12 p (j + 1)
    (∃ z : R1Quot p, z ^ p - c * z = 1) → (∑ j ∈ Finset.range (N + 1), α j) = 0 := by
  dsimp only
  intro ⟨z, hz⟩
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.out.one_lt.le
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.out.two_le
  set c : R1Quot p := ∑ j ∈ Finset.range (N + 1), mkScalar p (α j) * rayMonomW12 p (j + 1)
  have hc_ge : R1ValGe p (1 - 1 / (p : ℚ)) c := by
    refine r1ValGe_sum_w12 p _ _ _ fun j _ => ?_
    have hmul := r1ValGe_mul p (r1ValGe_zero_all p (mkScalar p (α j))) (rayMonomW12_valGe p j)
    rwa [zero_add] at hmul
  have hcz_ge : R1ValGe p (1 - 1 / (p : ℚ)) (c * z) := by
    have := r1ValGe_mul p hc_ge (r1ValGe_zero_all p z); rwa [add_zero] at this
  have hzp_eq : z ^ p = 1 + c * z := eq_add_of_sub_eq hz
  -- Step 1: `r1Coeff p 0 z = 1`!
  have hz0_one : r1Coeff p 0 one_pos z = 1 := by
    have h1 := r1Coeff_pow_prime_w12 p z 0 one_pos (by simp)
    have h2 : r1Coeff p 0 one_pos (z ^ p) = r1Coeff p 0 one_pos z :=
      (r1Coeff_congr_w12 p one_pos (by simp) (mul_zero (p : ℚ)).symm (z ^ p)).trans h1
    rw [← h2, hzp_eq, r1Coeff_add]
    have hcz0 : r1Coeff p 0 one_pos (c * z) = 0 :=
      hcz_ge 0 one_pos (by
        have hlt : (1 : ℚ) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; exact_mod_cast hp.out.one_lt
        linarith)
    rw [hcz0, add_zero]
    change r1Coeff p 0 one_pos (mkR1 p 1 (inR1_one p)) = 1
    rw [r1Coeff_mkR1]; simp
  -- Step 2: `r1Coeff p q z = 0` for EVERY `0 < q < (p - 1) / p^2`!
  have hz_gap_zero : ∀ (q : ℚ) (hq0 : 0 < q) (hq_lt : q < ((p : ℚ) - 1) / (p : ℚ) ^ 2),
      r1Coeff p q (by
        have h1 : ((p : ℚ) - 1) / (p : ℚ) ^ 2 < 1 := by
          rw [div_lt_one (pow_pos hp_pos 2)]; nlinarith
        linarith) z = 0 := by
    intro q hq0 hq_lt
    have hpq_lt_beta : (p : ℚ) * q < 1 - 1 / (p : ℚ) := by
      have h1 : (p : ℚ) * (((p : ℚ) - 1) / (p : ℚ) ^ 2) = 1 - 1 / (p : ℚ) := by
        rw [sq]; field_simp [hp_pos.ne']
      linarith [mul_lt_mul_of_pos_left hq_lt hp_pos]
    have hpq_lt1 : (p : ℚ) * q < 1 := by
      have := div_pos (one_pos (α := ℚ)) hp_pos; linarith
    have hq1 : q < 1 := by
      have h1 : ((p : ℚ) - 1) / (p : ℚ) ^ 2 < 1 := by
        rw [div_lt_one (pow_pos hp_pos 2)]; nlinarith
      linarith
    rw [← r1Coeff_pow_prime_w12 p z q hq1 hpq_lt1, hzp_eq, r1Coeff_add, hcz_ge _ hpq_lt1 hpq_lt_beta, add_zero]
    change r1Coeff p ((p : ℚ) * q) hpq_lt1 (mkR1 p 1 (inR1_one p)) = 0
    rw [r1Coeff_mkR1]; change (HahnSeries.single (0 : ℚ) (1 : ZMod p)).coeff ((p : ℚ) * q) = 0
    rw [HahnSeries.coeff_single, ite_eq_right (ne_of_gt (mul_pos hp_pos hq0))]
  -- Step 3: Telescoping identity at `k = 1..M` where `M > max N (layer(z))`!
  obtain ⟨Mz, hMz⟩ := exists_inR1Layer p z
  let M := max (N + 1) (Mz + 1)
  let seqZ : ℕ → ZMod p := fun k =>
    r1Coeff p (1 / (p : ℚ) - 1 / (p : ℚ) ^ (k + 1))
      (by
        have h1 : (1 : ℚ) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; exact_mod_cast hp.out.one_lt
        have h2 := div_pos (one_pos (α := ℚ)) (pow_pos hp_pos (k + 1))
        linarith) z
  have hseqZ_0 : seqZ 0 = 1 := by
    dsimp only [seqZ]
    have heq : (1 : ℚ) / (p : ℚ) - 1 / (p : ℚ) ^ (0 + 1) = 0 := by rw [pow_one, sub_self]
    rw [r1Coeff_congr_w12 p _ one_pos heq, hz0_one]
  have hseqZ_M : seqZ M = 0 := by
    dsimp only [seqZ]
    by_contra hne
    obtain ⟨r, hr⟩ := hMz _ _ hne
    have hmul := congrArg (· * (p : ℚ) ^ (M + 1)) hr
    have hL : (1 / (p : ℚ) - 1 / (p : ℚ) ^ (M + 1)) * (p : ℚ) ^ (M + 1) = (p : ℚ) ^ M - 1 := by
      rw [pow_succ (p : ℚ) M]; field_simp [hp_pos.ne', (pow_pos hp_pos M).ne']
    have hR : ((r : ℚ) / (p : ℚ) ^ Mz) * (p : ℚ) ^ (M + 1) = (r : ℚ) * (p : ℚ) ^ (M + 1 - Mz) := by
      have hpow : (p : ℚ) ^ (M + 1) = (p : ℚ) ^ Mz * (p : ℚ) ^ (M + 1 - Mz) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hpow]; field_simp [(pow_pos hp_pos Mz).ne']
    rw [hL, hR] at hmul
    have hnat_eq : p ^ M - 1 = r * p ^ (M + 1 - Mz) := by
      have h1 : ((p ^ M - 1 : ℕ) : ℚ) = ((r * p ^ (M + 1 - Mz) : ℕ) : ℚ) := by
        rw [Nat.cast_sub (Nat.one_le_pow M p hp.out.pos), Nat.cast_pow, Nat.cast_one,
          Nat.cast_mul, Nat.cast_pow]
        exact hmul
      exact_mod_cast h1
    have hp_dvd_rhs : p ∣ r * p ^ (M + 1 - Mz) :=
      dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) r
    rw [← hnat_eq] at hp_dvd_rhs
    have hp_dvd_pM : p ∣ p ^ M := dvd_pow_self p (by omega)
    have hsub : p ^ M = (p ^ M - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_pow M p hp.out.pos)).symm
    exact hp.out.not_dvd_one ((Nat.dvd_add_right hp_dvd_rhs).mp (hsub ▸ hp_dvd_pM))
  have hstep_k : ∀ k : ℕ, 1 ≤ k → k ≤ M →
      seqZ k - seqZ (k - 1) = if k - 1 ≤ N ∧ 1 ≤ k - 1 then α (k - 1) else 0 := by
    intro k hk hkM
    have hqk1 : 1 - 1 / (p : ℚ) ^ k < 1 := by
      have := div_pos (one_pos (α := ℚ)) (pow_pos hp_pos k); linarith
    have hq_pos : 0 < 1 - 1 / (p : ℚ) ^ k := by
      have h1 : (1 : ℚ) / (p : ℚ) ^ k < 1 := by
        rw [div_lt_one (pow_pos hp_pos k)]
        calc (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.one_lt
          _ = (p : ℚ) ^ 1 := (pow_one _).symm
          _ ≤ (p : ℚ) ^ k := pow_le_pow_right₀ hp1 hk
      linarith
    have hcoeff_eq := congrArg (r1Coeff p (1 - 1 / (p : ℚ) ^ k) hqk1) hz
    rw [r1Coeff_sub] at hcoeff_eq
    have hrhs_zero : r1Coeff p (1 - 1 / (p : ℚ) ^ k) hqk1 1 = 0 := by
      change r1Coeff p _ hqk1 (mkR1 p 1 (inR1_one p)) = 0
      rw [r1Coeff_mkR1]; change (HahnSeries.single (0 : ℚ) (1 : ZMod p)).coeff _ = 0
      rw [HahnSeries.coeff_single, ite_eq_right (ne_of_gt hq_pos)]
    rw [hrhs_zero] at hcoeff_eq
    have hzp_k : r1Coeff p (1 - 1 / (p : ℚ) ^ k) hqk1 (z ^ p) = seqZ k := by
      have heq_q : (p : ℚ) * (1 / (p : ℚ) - 1 / (p : ℚ) ^ (k + 1)) = 1 - 1 / (p : ℚ) ^ k := by
        rw [pow_succ (p : ℚ) k]; field_simp [hp_pos.ne', (pow_pos hp_pos k).ne']
      have hlt_q : (p : ℚ) * (1 / (p : ℚ) - 1 / (p : ℚ) ^ (k + 1)) < 1 := by rw [heq_q]; exact hqk1
      rw [r1Coeff_congr_w12 p hqk1 hlt_q heq_q.symm]
      exact r1Coeff_pow_prime_w12 p z _ _ hlt_q
    have hcz_k : r1Coeff p (1 - 1 / (p : ℚ) ^ k) hqk1 (c * z) =
        seqZ (k - 1) + (if k - 1 ≤ N ∧ 1 ≤ k - 1 then α (k - 1) else 0) := by
      dsimp only [c]
      rw [Finset.sum_mul, r1Coeff_sum_w12]
      have h1 : ∀ j ∈ Finset.range (N + 1),
          r1Coeff p (1 - 1 / (p : ℚ) ^ k) hqk1 (mkScalar p (α j) * rayMonomW12 p (j + 1) * z) =
          α j * (if j = 0 then seqZ (k - 1) else if j + 1 = k then 1 else 0) := by
        intro j _
        rw [mul_assoc, r1Coeff_mkScalar_mul_w12, rayMonomW12_mul_coeff p j k z hz0_one hz_gap_zero hqk1]
        congr 1
        by_cases hj0 : j = 0
        · rw [ite_eq_left hj0, ite_eq_left hj0]
          dsimp only [seqZ]
          have hk_sub : k - 1 + 1 = k := Nat.sub_add_cancel hk
          exact r1Coeff_congr_w12 p _ _ (by rw [hk_sub]) z
        · rw [ite_eq_right hj0, ite_eq_right hj0]
      rw [Finset.sum_congr rfl h1, Finset.sum_range_succ', ite_eq_left rfl, hα0, one_mul, add_comm]
      congr 1
      by_cases hcond : k - 1 ≤ N ∧ 1 ≤ k - 1
      · rw [ite_eq_left hcond]
        have hmem : k - 2 ∈ Finset.range N := by rw [Finset.mem_range]; omega
        rw [Finset.sum_eq_single (k - 2)]
        · have hne0 : k - 2 + 1 ≠ 0 := by omega
          have heqk : k - 2 + 1 + 1 = k := by omega
          rw [ite_eq_right hne0, ite_eq_left heqk, mul_one]
          congr 1; omega
        · intro j _ hne
          rw [ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]
        · intro hnot; exact absurd hmem hnot
      · rw [ite_eq_right hcond]
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]
    rw [hzp_k, hcz_k] at hcoeff_eq
    calc seqZ k - seqZ (k - 1)
        = (seqZ k - (seqZ (k - 1) + (if k - 1 ≤ N ∧ 1 ≤ k - 1 then α (k - 1) else 0))) +
          (if k - 1 ≤ N ∧ 1 ≤ k - 1 then α (k - 1) else 0) := by ring
      _ = 0 + (if k - 1 ≤ N ∧ 1 ≤ k - 1 then α (k - 1) else 0) := by rw [hcoeff_eq]
      _ = if k - 1 ≤ N ∧ 1 ≤ k - 1 then α (k - 1) else 0 := zero_add _
  have htele : seqZ M - seqZ 0 = ∑ k ∈ Finset.range M, (seqZ (k + 1) - seqZ k) := by
    rw [Finset.sum_range_sub]
  have hsum_rhs : ∑ k ∈ Finset.range M, (seqZ (k + 1) - seqZ k) =
      ∑ j ∈ Finset.range N, α (j + 1) := by
    have hcongr : ∑ k ∈ Finset.range M, (seqZ (k + 1) - seqZ k) =
        ∑ k ∈ Finset.range M, (if k ≤ N ∧ 1 ≤ k then α k else 0) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      simpa only [Nat.add_sub_cancel] using hstep_k (k + 1) (by omega) (by omega)
    rw [hcongr]
    have hM_ge : N + 1 ≤ M := le_max_left _ _
    have hsub : ∑ k ∈ Finset.range M, (if k ≤ N ∧ 1 ≤ k then α k else 0) =
        ∑ k ∈ Finset.range (N + 1), (if k ≤ N ∧ 1 ≤ k then α k else 0) := by
      symm
      refine Finset.sum_subset (Finset.range_mono hM_ge) fun k hk hnot => ?_
      rw [Finset.mem_range] at hnot
      rw [ite_eq_right (by omega)]
    rw [hsub, Finset.sum_range_succ']
    simp only [Nat.zero_le, nonpos_iff_eq_zero, one_ne_zero, and_false, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [ite_eq_left (by omega)]
  rw [hsum_rhs, hseqZ_M, hseqZ_0, zero_sub] at htele
  rw [Finset.sum_range_succ', hα0, add_comm]
  calc 1 + ∑ j ∈ Finset.range N, α (j + 1) = 1 + (-1 : ZMod p) := by rw [← htele]
    _ = 0 := by ring

/-- **HEADLINE THEOREM 2H (Exact All-Prime Orbit Depth `p^{v_p(m - 1)}` on `b_m = t^{(p-1)/p} - t^{1 - 1/p^m}`):**
For EVERY prime `p ≥ 2` and EVERY `m ≥ 2`, letting `d := p ^ ((m - 1).factorization p)`:
1. `IsCritBetaElem p (R1Quot p) (phiDepthTestBm p m)`;
2. `∃ c, IsCritBetaElem p (R1Quot p) c ∧ (phiPR1 p)^[d] c = phiDepthTestBm p m` (exact depth `≥ d`!);
3. `¬ ∃ c, IsCritBetaElem p (R1Quot p) c ∧ (phiPR1 p)^[d + 1] c = phiDepthTestBm p m` (exact depth `= d`!)! -/
theorem stepP_orbit_depth_bm (p m : ℕ) [hp : Fact p.Prime] (hm : 2 ≤ m) :
    let d := p ^ ((m - 1).factorization p)
    IsCritBetaElem p (R1Quot p) (phiDepthTestBm p m) ∧
    (∃ c : R1Quot p, IsCritBetaElem p (R1Quot p) c ∧ (phiPR1 p)^[d] c = phiDepthTestBm p m) ∧
    (¬ ∃ c : R1Quot p, IsCritBetaElem p (R1Quot p) c ∧ (phiPR1 p)^[d + 1] c = phiDepthTestBm p m) := by
  dsimp only
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.out.two_le
  set r := (m - 1).factorization p
  set d := p ^ r
  set u := (m - 1) / d
  have hd_pos : 1 ≤ d := Nat.one_le_pow r p hp.out.pos
  have hm_eq : m - 1 = d * u := (Nat.mul_div_cancel' (Nat.ordProj_dvd (m - 1) p)).symm
  have hu_ndvd : ¬ p ∣ u := Nat.not_dvd_ordCompl hp.out (by omega)
  have hu_pos : 1 ≤ u := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hm_eq; omega
  have htBeta : IsCritBetaElem p (R1Quot p) (tBetaW12 p) := by
    rw [isCritBetaElem_R1_iff_hasLeadingVal]
    refine ⟨?_, fun s hs => r1ValGe_of_monom_w12 p _ _ _ s (lt_trans hs (by rw [div_lt_one hp_pos]; linarith)) hs⟩
    unfold tBetaW12 monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same]; exact one_ne_zero
  let N := (u - 1) * d
  let α : ℕ → ZMod p := fun j => if d ∣ j ∧ j / d < u then 1 else 0
  have hα0 : α 0 = 1 := by dsimp only [α]; rw [ite_eq_left ⟨dvd_zero d, by rw [Nat.zero_div]; exact hu_pos⟩]
  let c_base : R1Quot p := ∑ j ∈ Finset.range (N + 1), mkScalar p (α j) * phiProdR1 p j (tBetaW12 p)
  have hc_beta : IsCritBetaElem p (R1Quot p) c_base := (phiPR1_on_poly_comb p htBeta N α hα0).1
  let Qpoly : Polynomial (ZMod p) := ∑ j ∈ Finset.range (N + 1), Polynomial.C (α j) * Polynomial.X ^ j
  have hQ_coeff : ∀ j, Qpoly.coeff j = if j ≤ N then α j else 0 := by
    intro j; dsimp only [Qpoly]; rw [poly_coeff_finset_sum_w12]
    by_cases hj : j ≤ N
    · rw [ite_eq_left hj, Finset.sum_eq_single j]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
      · intro i _ hne; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (Ne.symm hne), mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right hj]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]
  have hiter_poly : ∀ k : ℕ,
      (phiPR1 p)^[k] c_base =
        ∑ j ∈ Finset.range (N + k + 1),
          mkScalar p (((1 - Polynomial.X : Polynomial (ZMod p)) ^ k * Qpoly).coeff j) *
            phiProdR1 p j (tBetaW12 p) := by
    intro k; induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq, pow_zero, one_mul, Nat.add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [hQ_coeff j, ite_eq_left (by omega)]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      set f : Polynomial (ZMod p) := (1 - Polynomial.X : Polynomial (ZMod p)) ^ k * Qpoly
      have h0c : f.coeff 0 = 1 := by
        dsimp only [f]
        rw [Polynomial.mul_coeff_zero, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
          Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, sub_zero, one_pow,
          hQ_coeff 0, ite_eq_left (Nat.zero_le N), hα0, one_mul]
      have hstep := (phiPR1_on_poly_comb p htBeta (N + k) (fun j => f.coeff j) h0c).2
      rw [hstep]
      have hfk : (1 - Polynomial.X : Polynomial (ZMod p)) ^ (k + 1) * Qpoly = f - Polynomial.X * f := by
        dsimp only [f]; rw [pow_succ]; ring
      have hdeg_f : ∀ j, N + k < j → f.coeff j = 0 := by
        intro j hj; apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have hdQ : Qpoly.natDegree ≤ N := by
          dsimp only [Qpoly]
          refine (Polynomial.natDegree_sum_le _ _).trans ?_
          rw [Finset.fold_max_le]
          refine ⟨Nat.zero_le _, fun i hi => ?_⟩
          rw [Finset.mem_range] at hi
          refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
          rw [Polynomial.natDegree_X_pow]; omega
        have hd1 : ((1 - Polynomial.X : Polynomial (ZMod p)) ^ k).natDegree ≤ k := by
          refine Polynomial.natDegree_pow_le.trans ?_
          have h1 : (1 - Polynomial.X : Polynomial (ZMod p)).natDegree ≤ 1 := by
            refine (Polynomial.natDegree_sub_le _ _).trans ?_
            simp
          exact le_trans (Nat.mul_le_mul_left k h1) (by omega)
        have hdf : f.natDegree ≤ N + k := by
          dsimp only [f]; exact Polynomial.natDegree_mul_le.trans (by omega)
        omega
      rw [show N + (k + 1) + 1 = (N + k + 1) + 1 by omega]
      rw [Finset.sum_range_succ' (fun j => mkScalar p (f.coeff j) * phiProdR1 p j (tBetaW12 p)) (N + k)]
      rw [Finset.sum_range_succ (fun j => mkScalar p (f.coeff j) * phiProdR1 p (j + 1) (tBetaW12 p)) (N + k)]
      rw [Finset.sum_range_succ' (fun j =>
          mkScalar p (((1 - Polynomial.X : Polynomial (ZMod p)) ^ (k + 1) * Qpoly).coeff j) *
            phiProdR1 p j (tBetaW12 p)) (N + k + 1)]
      rw [Finset.sum_range_succ (fun j =>
          mkScalar p (((1 - Polynomial.X : Polynomial (ZMod p)) ^ (k + 1) * Qpoly).coeff (j + 1)) *
            phiProdR1 p (j + 1) (tBetaW12 p)) (N + k)]
      have h0eq : ((1 - Polynomial.X : Polynomial (ZMod p)) ^ (k + 1) * Qpoly).coeff 0 = f.coeff 0 := by
        rw [hfk, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, sub_zero]
      have hmid_eq : ∀ j ∈ Finset.range (N + k),
          mkScalar p (((1 - Polynomial.X : Polynomial (ZMod p)) ^ (k + 1) * Qpoly).coeff (j + 1)) *
            phiProdR1 p (j + 1) (tBetaW12 p) =
          mkScalar p (f.coeff (j + 1)) * phiProdR1 p (j + 1) (tBetaW12 p) -
          mkScalar p (f.coeff j) * phiProdR1 p (j + 1) (tBetaW12 p) := by
        intro j _
        rw [hfk, Polynomial.coeff_sub, Polynomial.coeff_X_mul, ← sub_mul,
          sub_eq_add_neg (f.coeff (j + 1)), mkScalar_add, mkScalar_neg_w12, ← sub_eq_add_neg]
      have hlast_eq :
          mkScalar p (((1 - Polynomial.X : Polynomial (ZMod p)) ^ (k + 1) * Qpoly).coeff (N + k + 1)) *
            phiProdR1 p (N + k + 1) (tBetaW12 p) =
          -(mkScalar p (f.coeff (N + k)) * phiProdR1 p (N + k + 1) (tBetaW12 p)) := by
        rw [hfk, Polynomial.coeff_sub, Polynomial.coeff_X_mul, hdeg_f (N + k + 1) (by omega),
          zero_sub, mkScalar_neg_w12, neg_mul]
      rw [h0eq, hlast_eq, Finset.sum_congr rfl hmid_eq, Finset.sum_sub_distrib]
      abel
  have hQ_geom : Qpoly = ∑ i ∈ Finset.range u, Polynomial.X ^ (i * d) := by
    ext j; rw [hQ_coeff j, poly_coeff_finset_sum_w12]
    dsimp only [α]
    by_cases hcond : d ∣ j ∧ j / d < u
    · have hj_le : j ≤ N := by
        have h1 : j / d ≤ u - 1 := by omega
        have h2 : j = (j / d) * d := by
          obtain ⟨q, rfl⟩ := hcond.1; rw [Nat.mul_div_cancel_left q (by omega), mul_comm]
        have h3 := Nat.mul_le_mul_right d h1
        dsimp only [N]; omega
      rw [ite_eq_left hj_le, ite_eq_left hcond]
      rw [Finset.sum_eq_single (j / d)]
      · rw [Polynomial.coeff_X_pow]
        have heq : j = j / d * d := by
          obtain ⟨q, rfl⟩ := hcond.1; rw [Nat.mul_div_cancel_left q (by omega), mul_comm]
        rw [ite_eq_left heq]
      · intro i hi hne
        rw [Polynomial.coeff_X_pow, ite_eq_right]
        intro heq
        apply hne; rw [heq, Nat.mul_div_cancel i (by omega)]
      · intro hnot; exact absurd (Finset.mem_range.mpr hcond.2) hnot
    · have hL : (if j ≤ N then if d ∣ j ∧ j / d < u then (1 : ZMod p) else 0 else 0) = 0 := by
        split_ifs <;> tauto
      rw [hL]
      symm; refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [Polynomial.coeff_X_pow, ite_eq_right]
      intro heq
      apply hcond
      exact ⟨⟨i, by rw [heq, mul_comm]⟩, by rw [heq, Nat.mul_div_cancel i (by omega)]; exact hi⟩
  have hprod_poly : (1 - Polynomial.X : Polynomial (ZMod p)) ^ d * Qpoly =
      1 - Polynomial.X ^ (m - 1) := by
    rw [hQ_geom, zmod_poly_sub_pow_prime_pow, one_pow]
    have hgeom : (∑ i ∈ Finset.range u, (Polynomial.X ^ d : Polynomial (ZMod p)) ^ i) *
        (Polynomial.X ^ d - 1) = (Polynomial.X ^ d) ^ u - 1 := geom_sum_mul _ u
    have hsum_eq : ∑ i ∈ Finset.range u, (Polynomial.X ^ (i * d) : Polynomial (ZMod p)) =
        ∑ i ∈ Finset.range u, (Polynomial.X ^ d : Polynomial (ZMod p)) ^ i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← pow_mul, mul_comm]
    rw [hsum_eq]
    calc (1 - Polynomial.X ^ d) * ∑ i ∈ Finset.range u, (Polynomial.X ^ d : Polynomial (ZMod p)) ^ i
        = -((∑ i ∈ Finset.range u, (Polynomial.X ^ d : Polynomial (ZMod p)) ^ i) * (Polynomial.X ^ d - 1)) := by ring
      _ = -((Polynomial.X ^ d) ^ u - 1) := by rw [hgeom]
      _ = 1 - Polynomial.X ^ (d * u) := by rw [← pow_mul]; ring
      _ = 1 - Polynomial.X ^ (m - 1) := by rw [← hm_eq]
  have hiter_d : (phiPR1 p)^[d] c_base = phiDepthTestBm p m := by
    rw [hiter_poly d, hprod_poly]
    have hNd : N + d = m - 1 := by
      dsimp only [N]
      obtain ⟨u', hu'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
      have h1 : (u - 1) * d + d = u * d := by rw [hu']; simp; ring
      rw [h1, mul_comm, ← hm_eq]
    rw [hNd]
    have hcoeff_1m : ∀ j, (1 - Polynomial.X ^ (m - 1) : Polynomial (ZMod p)).coeff j =
        if j = 0 then 1 else if j = m - 1 then -1 else 0 := by
      intro j; rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow]
      by_cases hj0 : j = 0
      · subst hj0; simp [show (0 : ℕ) ≠ m - 1 by omega]
      · by_cases hjm : j = m - 1
        · subst hjm; simp [hj0]
        · simp [hj0, hjm]
    rw [Finset.sum_range_succ]
    have hsum0 : ∑ j ∈ Finset.range (m - 1),
        mkScalar p ((1 - Polynomial.X ^ (m - 1) : Polynomial (ZMod p)).coeff j) * phiProdR1 p j (tBetaW12 p) =
        tBetaW12 p := by
      have hrange : Finset.range (m - 1) = Finset.range ((m - 2) + 1) := by congr 1; omega
      rw [hrange, Finset.sum_range_succ']
      have hmid : (∑ j ∈ Finset.range (m - 2),
          mkScalar p ((1 - Polynomial.X ^ (m - 1) : Polynomial (ZMod p)).coeff (j + 1)) *
            phiProdR1 p (j + 1) (tBetaW12 p)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [hcoeff_1m (j + 1), ite_eq_right (by omega), ite_eq_right (by omega), mkScalar_zero, zero_mul]
      rw [hmid, zero_add, hcoeff_1m 0, ite_eq_left rfl, mkScalar_one, one_mul, phiProdR1_zero]
    rw [hsum0, hcoeff_1m (m - 1), ite_eq_right (by omega), ite_eq_left rfl, mkScalar_neg_w12, mkScalar_one]
    have hP_last : phiProdR1 p (m - 1) (tBetaW12 p) = rayMonomW12 p m := by
      rw [phiProdR1_tBeta_eq p (m - 1), show m - 1 + 1 = m by omega]
    rw [hP_last]; unfold phiDepthTestBm; ring
  have hbm_beta : IsCritBetaElem p (R1Quot p) (phiDepthTestBm p m) := by
    rw [← hiter_d]
    have hpres : ∀ k, IsCritBetaElem p (R1Quot p) ((phiPR1 p)^[k] c_base) := by
      intro k; induction k with
      | zero => exact hc_beta
      | succ k ih => rw [Function.iterate_succ_apply']; exact phiPR1_preserves_isCritBeta p ih
    exact hpres d
  have hc_dead : ¬ ∃ z : R1Quot p, z ^ p - c_base * z = 1 := by
    intro hsplit
    have hc_eq : c_base = ∑ j ∈ Finset.range (N + 1), mkScalar p (α j) * rayMonomW12 p (j + 1) := by
      dsimp only [c_base]
      exact Finset.sum_congr rfl fun j _ => by rw [phiProdR1_tBeta_eq p j]
    rw [hc_eq] at hsplit
    have hsum0 := ray1_sum_zero_of_split_comb p N α hα0 hsplit
    have hsum_eq_u : ∑ j ∈ Finset.range (N + 1), α j = (u : ZMod p) := by
      have h1 : (Polynomial.evalRingHom (1 : ZMod p)) Qpoly = ∑ j ∈ Finset.range (N + 1), α j := by
        dsimp only [Qpoly]; rw [map_sum]
        exact Finset.sum_congr rfl fun j _ => by simp
      have h2 : (Polynomial.evalRingHom (1 : ZMod p)) Qpoly = (u : ZMod p) := by
        rw [hQ_geom, map_sum]; simp
      rw [← h1, h2]
    rw [hsum_eq_u] at hsum0
    exact hu_ndvd ((ZMod.natCast_eq_zero_iff u p).mp hsum0)
  refine ⟨hbm_beta, ⟨c_base, hc_beta, hiter_d⟩, ?_⟩
  rintro ⟨c', hc'_beta, hc'_eq⟩
  have hiter_inj : ∀ k x y, IsCritBetaElem p (R1Quot p) x → IsCritBetaElem p (R1Quot p) y →
      (phiPR1 p)^[k] x = (phiPR1 p)^[k] y → x = y := by
    intro k; induction k with
    | zero => intro x y _ _ h; exact h
    | succ k ih =>
      intro x y hx hy heq
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at heq
      have h1 := ih (phiPR1 p x) (phiPR1 p y) (phiPR1_preserves_isCritBeta p hx)
        (phiPR1_preserves_isCritBeta p hy) heq
      exact (phiP_stepP_bijection_R1 p).2.1 x y hx hy h1
  rw [Function.iterate_succ_apply] at hc'_eq
  have hphi_eq : phiPR1 p c' = c_base :=
    hiter_inj d (phiPR1 p c') c_base (phiPR1_preserves_isCritBeta p hc'_beta) hc_beta (hc'_eq.trans hiter_d.symm)
  obtain ⟨_, z, hz_as, _⟩ := (phiP_stepP_bijection_R1 p).1 c' hc'_beta
  rw [hphi_eq] at hz_as
  exact hc_dead ⟨(z : R1Quot p), hz_as⟩

/-! ### Part 2D: First-Order Unary Language & Back-and-Forth / EF-Completeness of `(IsCritBetaElem_p, Φ_p)` -/

/-- First-order formulas in the pure unary language `L_f = {f}` with `n` free variables.
Atomic formula `eq i j k l` denotes `f^[k] (v i) = f^[l] (v j)`. -/
inductive UnaryFormula : ℕ → Type
  | eq (n : ℕ) (i j : Fin n) (k l : ℕ) : UnaryFormula n
  | not {n : ℕ} (φ : UnaryFormula n) : UnaryFormula n
  | and {n : ℕ} (φ ψ : UnaryFormula n) : UnaryFormula n
  | ex {n : ℕ} (φ : UnaryFormula (n + 1)) : UnaryFormula n

/-- Tarski semantics of `UnaryFormula n` in any unary structure `(X, f)`. -/
def UnaryFormula.eval {X : Type*} (f : X → X) : ∀ {n : ℕ}, (Fin n → X) → UnaryFormula n → Prop
  | _, v, .eq _ i j k l => f^[k] (v i) = f^[l] (v j)
  | _, v, .not φ => ¬ φ.eval f v
  | _, v, .and φ ψ => φ.eval f v ∧ ψ.eval f v
  | _, v, .ex φ => ∃ x : X, φ.eval f (Fin.cons x v)

/-- Radius bound needed in the Ehrenfeucht–Fraïssé local isomorphism invariant for `φ`. -/
def UnaryFormula.radius : ∀ {n : ℕ}, UnaryFormula n → ℕ
  | _, .eq _ _ _ k l => max k l
  | _, .not φ => φ.radius
  | _, .and φ ψ => max φ.radius ψ.radius
  | _, .ex φ => 2 * φ.radius

private def UnaryLocalIso {X Y : Type*} (f : X → X) (g : Y → Y) (R : ℕ)
    {n : ℕ} (u : Fin n → X) (v : Fin n → Y) : Prop :=
  (∀ i : Fin n, ∀ k ≤ R, (∃ x : X, f^[k] x = u i) ↔ (∃ y : Y, g^[k] y = v i)) ∧
  (∀ i j : Fin n, ∀ k l : ℕ, k ≤ R → l ≤ R → (f^[k] (u i) = f^[l] (u j) ↔ g^[k] (v i) = g^[l] (v j)))

private theorem unaryLocalIso_mono {X Y : Type*} {f : X → X} {g : Y → Y} {R₁ R₂ : ℕ}
    (hle : R₁ ≤ R₂) {n : ℕ} {u : Fin n → X} {v : Fin n → Y}
    (h : UnaryLocalIso f g R₂ u v) : UnaryLocalIso f g R₁ u v :=
  ⟨fun i k hk => h.1 i k (le_trans hk hle),
   fun i j k l hk hl => h.2 i j k l (le_trans hk hle) (le_trans hl hle)⟩

private theorem unaryLocalIso_symm {X Y : Type*} {f : X → X} {g : Y → Y} {R : ℕ}
    {n : ℕ} {u : Fin n → X} {v : Fin n → Y} (h : UnaryLocalIso f g R u v) :
    UnaryLocalIso g f R v u :=
  ⟨fun i k hk => (h.1 i k hk).symm, fun i j k l hk hl => (h.2 i j k l hk hl).symm⟩

private theorem iter_eq_iff_of_inj_cycleFree {X : Type*} {f : X → X}
    (hinj : Function.Injective f) (hcf : ∀ k ≥ 1, ∀ x : X, f^[k] x ≠ x) (x : X) (k l : ℕ) :
    f^[k] x = f^[l] x ↔ k = l := by
  constructor
  · intro heq
    rcases lt_trichotomy k l with hlt | rfl | hgt
    · have h1 : f^[k] x = f^[k] (f^[l - k] x) := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]; exact heq
      have h2 := hinj.iterate k h1
      exact absurd h2.symm (hcf (l - k) (by omega) x)
    · rfl
    · have h1 : f^[l] (f^[k - l] x) = f^[l] x := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hgt.le]; exact heq
      have h2 := hinj.iterate l h1
      exact absurd h2 (hcf (k - l) (by omega) x)
  · rintro rfl; rfl

private theorem iter_preimage_mono {Z : Type*} (h : Z → Z) {a b : ℕ} (hab : a ≤ b) {z : Z}
    (hz : ∃ z₀, h^[b] z₀ = z) : ∃ z₀, h^[a] z₀ = z := by
  obtain ⟨z₀, hz₀⟩ := hz
  exact ⟨h^[b - a] z₀, by rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hab, hz₀]⟩

private theorem exists_fresh_root {Y : Type*} {g : Y → Y} (hginj : Function.Injective g)
    (hinf : {w : Y | ∀ z : Y, g z ≠ w}.Infinite) {n : ℕ} (v : Fin n → Y) :
    ∃ w : Y, (∀ z : Y, g z ≠ w) ∧ ∀ i : Fin n, ∀ t : ℕ, g^[t] w ≠ v i := by
  classical
  let Roots : Set Y := {w : Y | ∀ z : Y, g z ≠ w}
  let Bad : Set Y := {w ∈ Roots | ∃ i : Fin n, ∃ t : ℕ, g^[t] w = v i}
  have hBad_fin : Bad.Finite := by
    have hsub : Bad ⊆ ⋃ i : Fin n, {w ∈ Roots | ∃ t : ℕ, g^[t] w = v i} := by
      intro w ⟨hwR, i, t, ht⟩; exact Set.mem_iUnion.mpr ⟨i, hwR, t, ht⟩
    refine Set.Finite.subset (Set.finite_iUnion fun i => ?_) hsub
    refine Set.Subsingleton.finite fun w₁ ⟨hw₁R, t₁, ht₁⟩ w₂ ⟨hw₂R, t₂, ht₂⟩ => ?_
    rcases le_total t₁ t₂ with hle | hle
    · have h1 : g^[t₁] w₁ = g^[t₁] (g^[t₂ - t₁] w₂) := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hle, ht₁, ht₂]
      have h2 : w₁ = g^[t₂ - t₁] w₂ := hginj.iterate t₁ h1
      by_cases heq : t₁ = t₂
      · subst heq; simpa using h2
      · exfalso
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t₂ - t₁ ≠ 0)
        rw [hd, Function.iterate_succ_apply'] at h2
        exact hw₁R (g^[d] w₂) h2.symm
    · have h1 : g^[t₂] (g^[t₁ - t₂] w₁) = g^[t₂] w₂ := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hle, ht₁, ht₂]
      have h2 : g^[t₁ - t₂] w₁ = w₂ := hginj.iterate t₂ h1
      by_cases heq : t₁ = t₂
      · subst heq; simpa using h2
      · exfalso
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t₁ - t₂ ≠ 0)
        rw [hd, Function.iterate_succ_apply'] at h2
        exact hw₂R (g^[d] w₁) h2
  obtain ⟨w, hwR, hwNot⟩ := (hinf.sdiff hBad_fin).nonempty
  refine ⟨w, hwR, fun i t ht => hwNot ⟨hwR, i, t, ht⟩⟩

private theorem unaryLocalIso_forth {X Y : Type*} {f : X → X} {g : Y → Y}
    (hfinj : Function.Injective f) (hginj : Function.Injective g)
    (hfcf : ∀ k ≥ 1, ∀ x : X, f^[k] x ≠ x) (hgcf : ∀ k ≥ 1, ∀ y : Y, g^[k] y ≠ y)
    (hYinf : {w : Y | ∀ z : Y, g z ≠ w}.Infinite)
    (r : ℕ) {n : ℕ} {u : Fin n → X} {v : Fin n → Y}
    (hiso : UnaryLocalIso f g (2 * r) u v) (x : X) :
    ∃ y : Y, UnaryLocalIso f g r (Fin.cons x u) (Fin.cons y v) := by
  classical
  have hbuild : ∀ y : Y,
      (∀ k ≤ r, (∃ x₀, f^[k] x₀ = x) ↔ (∃ y₀, g^[k] y₀ = y)) →
      (∀ i : Fin n, ∀ k l : ℕ, k ≤ r → l ≤ r → (f^[k] x = f^[l] (u i) ↔ g^[k] y = g^[l] (v i))) →
      UnaryLocalIso f g r (Fin.cons x u) (Fin.cons y v) := by
    intro y hdepth hcross
    refine ⟨fun i k hk => ?_, fun i j k l hk hl => ?_⟩
    · refine Fin.cases ?_ (fun i' => ?_) i
      · exact hdepth k hk
      · exact hiso.1 i' k (by omega)
    · refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [Fin.cons_zero]
          rw [iter_eq_iff_of_inj_cycleFree hfinj hfcf, iter_eq_iff_of_inj_cycleFree hginj hgcf]
        · exact hcross j' k l hk hl
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [Fin.cons_succ, Fin.cons_zero]
          rw [eq_comm, eq_comm (a := g^[k] (v i'))]
          exact hcross i' l k hl hk
        · exact hiso.2 i' j' k l (by omega) (by omega)
  by_cases hcase1 : ∃ i : Fin n, ∃ a ≤ r, f^[a] (u i) = x
  · obtain ⟨i, a, ha, rfl⟩ := hcase1
    refine ⟨g^[a] (v i), hbuild (g^[a] (v i)) (fun k hk => ?_) (fun j k l hk hl => ?_)⟩
    · by_cases hka : k ≤ a
      · exact ⟨fun _ => ⟨g^[a - k] (v i), by rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hka]⟩,
               fun _ => ⟨f^[a - k] (u i), by rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hka]⟩⟩
      · have hak : a ≤ k := by omega
        have hX : (∃ x₀, f^[k] x₀ = f^[a] (u i)) ↔ (∃ x₀, f^[k - a] x₀ = u i) := by
          constructor
          · rintro ⟨x₀, hx₀⟩
            rw [show k = a + (k - a) by omega, Function.iterate_add_apply] at hx₀
            exact ⟨x₀, hfinj.iterate a hx₀⟩
          · rintro ⟨x₀, hx₀⟩
            exact ⟨x₀, by rw [show k = a + (k - a) by omega, Function.iterate_add_apply, hx₀]⟩
        have hY : (∃ y₀, g^[k] y₀ = g^[a] (v i)) ↔ (∃ y₀, g^[k - a] y₀ = v i) := by
          constructor
          · rintro ⟨y₀, hy₀⟩
            rw [show k = a + (k - a) by omega, Function.iterate_add_apply] at hy₀
            exact ⟨y₀, hginj.iterate a hy₀⟩
          · rintro ⟨y₀, hy₀⟩
            exact ⟨y₀, by rw [show k = a + (k - a) by omega, Function.iterate_add_apply, hy₀]⟩
        rw [hX, hY]; exact hiso.1 i (k - a) (by omega)
    · rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
      exact hiso.2 i j (k + a) l (by omega) (by omega)
  · by_cases hcase2 : ∃ i : Fin n, ∃ a ≤ r, f^[a] x = u i
    · obtain ⟨i, a, ha, hax⟩ := hcase2
      obtain ⟨y, hy⟩ := (hiso.1 i a (by omega)).mp ⟨x, hax⟩
      refine ⟨y, hbuild y (fun k hk => ?_) (fun j k l hk hl => ?_)⟩
      · have hX : (∃ x₀, f^[k] x₀ = x) ↔ (∃ x₀, f^[a + k] x₀ = u i) := by
          constructor
          · rintro ⟨x₀, hx₀⟩; exact ⟨x₀, by rw [Function.iterate_add_apply, hx₀, hax]⟩
          · rintro ⟨x₀, hx₀⟩
            rw [Function.iterate_add_apply, ← hax] at hx₀
            exact ⟨x₀, hfinj.iterate a hx₀⟩
        have hY : (∃ y₀, g^[k] y₀ = y) ↔ (∃ y₀, g^[a + k] y₀ = v i) := by
          constructor
          · rintro ⟨y₀, hy₀⟩; exact ⟨y₀, by rw [Function.iterate_add_apply, hy₀, hy]⟩
          · rintro ⟨y₀, hy₀⟩
            rw [Function.iterate_add_apply, ← hy] at hy₀
            exact ⟨y₀, hginj.iterate a hy₀⟩
        rw [hX, hY]; exact hiso.1 i (a + k) (by omega)
      · have hX : f^[k] x = f^[l] (u j) ↔ f^[k] (u i) = f^[a + l] (u j) := by
          rw [← (hfinj.iterate a).eq_iff, ← Function.iterate_add_apply, add_comm a k,
            Function.iterate_add_apply, hax, ← Function.iterate_add_apply]
        have hY : g^[k] y = g^[l] (v j) ↔ g^[k] (v i) = g^[a + l] (v j) := by
          rw [← (hginj.iterate a).eq_iff, ← Function.iterate_add_apply, add_comm a k,
            Function.iterate_add_apply, hy, ← Function.iterate_add_apply]
        rw [hX, hY]; exact hiso.2 i j k (a + l) (by omega) (by omega)
    · -- Case 3: `x` is at distance `> r` from every `u i`! Pick a fresh root `w` in `Y`!
      obtain ⟨w, hwR, hwDisj⟩ := exists_fresh_root hginj hYinf v
      have hdisj_x : ∀ i : Fin n, ∀ k l : ℕ, k ≤ r → l ≤ r → f^[k] x ≠ f^[l] (u i) := by
        intro i k l hk hl heq
        rcases le_total k l with hkl | hlk
        · have h1 : f^[k] x = f^[k] (f^[l - k] (u i)) := by
            rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hkl]; exact heq
          exact hcase1 ⟨i, l - k, by omega, (hfinj.iterate k h1).symm⟩
        · have h1 : f^[l] (f^[k - l] x) = f^[l] (u i) := by
            rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlk]; exact heq
          exact hcase2 ⟨i, k - l, by omega, hfinj.iterate l h1⟩
      have hdisj_w : ∀ s : ℕ, ∀ i : Fin n, ∀ k l : ℕ, g^[k] (g^[s] w) ≠ g^[l] (v i) := by
        intro s i k l heq
        rw [← Function.iterate_add_apply] at heq
        rcases le_total l (k + s) with hle | hlt
        · have h1 : g^[l] (g^[k + s - l] w) = g^[l] (v i) := by
            rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hle]; exact heq
          exact hwDisj i (k + s - l) (hginj.iterate l h1)
        · by_cases heql : l = k + s
          · rw [heql] at heq; exact hwDisj i 0 (hginj.iterate (k + s) heq)
          · have h1 : g^[k + s] w = g^[k + s] (g^[l - (k + s)] (v i)) := by
              rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt]; exact heq
            have h2 := hginj.iterate (k + s) h1
            obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l - (k + s) ≠ 0)
            rw [hd, Function.iterate_succ_apply'] at h2
            exact hwR (g^[d] (v i)) h2.symm
      by_cases hdeep : ∃ x₀ : X, f^[r] x₀ = x
      · refine ⟨g^[r] w, hbuild (g^[r] w) (fun k hk => ?_) (fun i k l hk hl => ?_)⟩
        · exact ⟨fun _ => iter_preimage_mono g hk ⟨w, rfl⟩, fun _ => iter_preimage_mono f hk hdeep⟩
        · exact ⟨fun h => absurd h (hdisj_x i k l hk hl), fun h => absurd h (hdisj_w r i k l)⟩
      · -- `x` has exact finite depth `s < r`!
        have hex_max : ∃ s < r, (∃ x₀, f^[s] x₀ = x) ∧ ¬ (∃ x₀, f^[s + 1] x₀ = x) := by
          have hex_bad : ∃ m : ℕ, ¬ (∃ x₀, f^[m] x₀ = x) := ⟨r, hdeep⟩
          let m := Nat.find hex_bad
          have hm_bad : ¬ (∃ x₀, f^[m] x₀ = x) := Nat.find_spec hex_bad
          have hm_le : m ≤ r := Nat.find_min' hex_bad hdeep
          have hm_pos : 1 ≤ m := by
            by_contra h0
            have hm0 : m = 0 := by omega
            exact hm_bad ⟨x, by rw [hm0]; rfl⟩
          refine ⟨m - 1, by omega, ?_, by rwa [Nat.sub_add_cancel hm_pos]⟩
          by_contra hnot
          exact Nat.find_min hex_bad (by omega : m - 1 < m) hnot
        obtain ⟨s, hsr, hs_yes, hs_no⟩ := hex_max
        refine ⟨g^[s] w, hbuild (g^[s] w) (fun k hk => ?_) (fun i k l hk hl => ?_)⟩
        · by_cases hks : k ≤ s
          · exact ⟨fun _ => iter_preimage_mono g hks ⟨w, rfl⟩, fun _ => iter_preimage_mono f hks hs_yes⟩
          · constructor
            · intro hkx; exact absurd (iter_preimage_mono f (by omega : s + 1 ≤ k) hkx) hs_no
            · rintro ⟨y₀, hy₀⟩
              have h1 : g^[s] (g^[k - s] y₀) = g^[s] w := by
                rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (by omega : s ≤ k)]; exact hy₀
              have h2 := hginj.iterate s h1
              obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - s ≠ 0)
              rw [hd, Function.iterate_succ_apply'] at h2
              exact absurd h2 (hwR _)
        · exact ⟨fun h => absurd h (hdisj_x i k l hk hl), fun h => absurd h (hdisj_w s i k l)⟩

/-- **HEADLINE THEOREM 2I (General Back-and-Forth / EF-Completeness of Cycle-Free Injective Unary Structures with Infinitely Many Roots):**
ANY two injective, cycle-free unary structures `(X, f)` and `(Y, g)` with infinitely many roots
are elementarily equivalent in the full first-order unary language `L_f = {f}` (completely blind to `ℤ`-chains)! -/
theorem unary_inj_cycleFree_infRoots_EF_equiv {X Y : Type*} (f : X → X) (g : Y → Y)
    (hfinj : Function.Injective f) (hginj : Function.Injective g)
    (hfcf : ∀ k ≥ 1, ∀ x : X, f^[k] x ≠ x) (hgcf : ∀ k ≥ 1, ∀ y : Y, g^[k] y ≠ y)
    (hXinf : {w : X | ∀ z : X, f z ≠ w}.Infinite)
    (hYinf : {w : Y | ∀ z : Y, g z ≠ w}.Infinite) :
    ∀ φ : UnaryFormula 0, φ.eval f Fin.elim0 ↔ φ.eval g Fin.elim0 := by
  have hmain : ∀ {n : ℕ} (φ : UnaryFormula n) (u : Fin n → X) (v : Fin n → Y),
      UnaryLocalIso f g φ.radius u v → (φ.eval f u ↔ φ.eval g v) := by
    intro n φ; induction φ with
    | eq n i j k l =>
      intro u v hiso
      exact hiso.2 i j k l (le_max_left k l) (le_max_right k l)
    | not φ ih =>
      intro u v hiso; exact not_congr (ih u v hiso)
    | and φ ψ ih₁ ih₂ =>
      intro u v hiso
      exact and_congr (ih₁ u v (unaryLocalIso_mono (le_max_left _ _) hiso))
        (ih₂ u v (unaryLocalIso_mono (le_max_right _ _) hiso))
    | ex φ ih =>
      intro u v hiso
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨y, hy⟩ := unaryLocalIso_forth hfinj hginj hfcf hgcf hYinf φ.radius hiso x
        exact ⟨y, (ih _ _ hy).mp hx⟩
      · rintro ⟨y, hy⟩
        obtain ⟨x, hx⟩ := unaryLocalIso_forth hginj hfinj hgcf hfcf hXinf φ.radius
          (unaryLocalIso_symm hiso) y
        exact ⟨x, (ih _ _ (unaryLocalIso_symm hx)).mpr hy⟩
  intro φ
  exact hmain φ Fin.elim0 Fin.elim0 ⟨fun i => i.elim0, fun i => i.elim0⟩

/-- Subtype of critical beta elements in `R1Quot p` with unary operator `Φ_p`. -/
abbrev CritBetaR1 (p : ℕ) [Fact p.Prime] := {b : R1Quot p // IsCritBetaElem p (R1Quot p) b}

/-- Subtype of critical beta elements in `RCrit p` with unary operator `Φ_p`. -/
abbrev CritBetaRCrit (p : ℕ) [Fact p.Prime] := {b : RCrit p // IsCritBetaElem p (RCrit p) b}

def phiPR1Sub (p : ℕ) [Fact p.Prime] (b : CritBetaR1 p) : CritBetaR1 p :=
  ⟨phiPR1 p b.1, phiPR1_preserves_isCritBeta p b.2⟩

def phiPRCritSub (p : ℕ) [Fact p.Prime] (b : CritBetaRCrit p) : CritBetaRCrit p :=
  ⟨phiPRCrit p b.1, phiPRCrit_preserves_isCritBeta p b.2⟩

/-- **HEADLINE THEOREM 2J (All-Prime First-Order Elementary Equivalence of Unary `(IsCritBetaElem_p, Φ_p)` Between `R1Quot p` and `RCrit p`):**
For EVERY prime `p ≥ 2` and EVERY first-order sentence `φ : UnaryFormula 0`:
`(CritBetaR1 p, Φ_p) ⊨ φ  ↔  (CritBetaRCrit p, Φ_p) ⊨ φ`!
(In particular, at `p = 2`, `(IsInvPElem 2 (R1Quot 2), Φ_2) ≡ (IsInvPElem 2 (RCrit 2), Φ_2)`,
proving that NO first-order sentence in `(IsCritBetaElem_p, Φ_p)` can distinguish `RCrit p`'s `ℤ`-chains
from `R1Quot p`'s `ℕ`-rays!) -/
theorem phiP_unary_elementary_equiv_R1_RCrit (p : ℕ) [hp : Fact p.Prime] :
    ∀ φ : UnaryFormula 0,
      φ.eval (phiPR1Sub p) Fin.elim0 ↔ φ.eval (phiPRCritSub p) Fin.elim0 := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  have hp1 : 1 ≤ p := hp.out.one_le
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.out.two_le
  have hfinj : Function.Injective (phiPR1Sub p) := by
    intro x y hxy; exact Subtype.ext ((phiP_stepP_bijection_R1 p).2.1 x.1 y.1 x.2 y.2 (congrArg Subtype.val hxy))
  have hginj : Function.Injective (phiPRCritSub p) := by
    intro x y hxy; exact Subtype.ext ((phiP_stepP_bijection_RCrit p).2.1 x.1 y.1 x.2 y.2 (congrArg Subtype.val hxy))
  have hiter_sub1 : ∀ k (x : CritBetaR1 p), ((phiPR1Sub p)^[k] x).1 = (phiPR1 p)^[k] x.1 := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact congrArg (phiPR1 p) (ih x)
  have hiter_sub2 : ∀ k (y : CritBetaRCrit p), ((phiPRCritSub p)^[k] y).1 = (phiPRCrit p)^[k] y.1 := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact congrArg (phiPRCrit p) (ih y)
  have hfcf : ∀ k ≥ 1, ∀ x : CritBetaR1 p, (phiPR1Sub p)^[k] x ≠ x := by
    intro k hk x heq
    exact (phiP_cycle_free_R1_and_RCrit p hk).1 x.1 x.2 (by rw [← hiter_sub1, heq])
  have hgcf : ∀ k ≥ 1, ∀ y : CritBetaRCrit p, (phiPRCritSub p)^[k] y ≠ y := by
    intro k hk y heq
    exact (phiP_cycle_free_R1_and_RCrit p hk).2 y.1 y.2 (by rw [← hiter_sub2, heq])
  -- Construct infinitely many dead roots using `psiMap_as_reflection_eventually` on `tInvPR1 p`!
  have hnot_split : ¬ InHR1 p (tInvPR1 p) 1 := by
    rintro ⟨z, hz⟩
    have hpow_t : tInvPR1 p ^ (p - 1) = rayMonomW12 p 1 := by
      unfold tInvPR1 rayMonomW12
      rw [monomR1_pow_w12]; unfold monomR1; rw [mkR1_eq_iff, pow_one, Nat.cast_sub hp1, Nat.cast_one]
      have : ((p : ℚ) - 1) * (1 / (p : ℚ)) = 1 - 1 / (p : ℚ) := by field_simp [hp_pos.ne']
      rw [this]; exact truncEq_refl _
    have h0 : (∑ j ∈ Finset.range (0 + 1), (fun _ : ℕ => (1 : ZMod p)) j) = 0 :=
      ray1_sum_zero_of_split_comb p 0 (fun _ => 1) rfl ⟨z, by
        simpa [Finset.sum_range_one, mkScalar_one, hpow_t] using hz⟩
    simp at h0
  obtain ⟨M₀, hM₀⟩ := psiMap_as_reflection_eventually p (tInvPR1_isInvPElem p) hnot_split
  let deadR1 : ℕ → CritBetaR1 p := fun n =>
    ⟨(psiMap p (M₀ + n) (tInvPR1 p)) ^ (p - 1),
      isCritBetaElem_R1_of_isInvPElem_pow p (psiMap_preserves_isInvPElem p (M₀ + n) (tInvPR1_isInvPElem p))⟩
  let deadRC : ℕ → CritBetaRCrit p := fun n =>
    ⟨toRCrit p 0 (deadR1 n).1, isCritBetaElem_toRCrit p 0 (deadR1 n).2⟩
  have hpsiEps_zinvp : ∀ m : ℕ, IsZInvP p (psiEpsExp p m) := fun m =>
    isZInvP_sub (isZInvP_one p) ⟨(psiQ p m : ℤ), m + 3, by unfold psiQ; push_cast; rfl⟩
  -- Exact two-term formula `(psiMap p m (tInvPR1 p)) ^ (p - 1) = t^{(p-1)/p} - t^{(p-1)/p + psiEpsExp p m / p}`!
  have hdead_formula : ∀ m : ℕ,
      (psiMap p m (tInvPR1 p)) ^ (p - 1) =
        monomR1 p (((p : ℚ) - 1) / (p : ℚ)) (div_nonneg (by linarith) hp_pos.le)
          ⟨(p : ℤ) - 1, 1, by push_cast; rw [pow_one]⟩ -
        monomR1 p (((p : ℚ) - 1) / (p : ℚ) + psiEpsExp p m / (p : ℚ))
          (by
            have h1 : (0 : ℚ) ≤ ((p : ℚ) - 1) / (p : ℚ) := div_nonneg (by linarith) hp_pos.le
            have h2 : (0 : ℚ) < psiEpsExp p m := by
              unfold psiEpsExp psiQ
              have hpow : (2 : ℚ) * ((p : ℚ) * ((m : ℚ) + 1) + 1) ≤ (p : ℚ) ^ (m + 3) := by
                have h2m : 2 * (p * (m + 1) + 1) ≤ p ^ (m + 3) := by
                  induction m with
                  | zero =>
                    have hp2n : 2 ≤ p := hp.out.two_le
                    have h3 : p ^ 3 = p * p * p := by ring
                    rw [h3]; nlinarith
                  | succ k ih =>
                    have hp2n : 2 ≤ p := hp.out.two_le
                    have hpowk : p ^ (k + 1 + 3) = p * p ^ (k + 3) := by
                      rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ, mul_comm]
                    have h2p : 2 * p ≤ p ^ (k + 3) := by
                      have h1 : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp2n
                      have h2 : p * p = p ^ 2 := by ring
                      have h3 : p ^ 2 ≤ p ^ (k + 3) := Nat.pow_le_pow_right hp.out.pos (by omega)
                      omega
                    rw [hpowk]; nlinarith
                exact_mod_cast h2m
              have hdiv : ((p : ℚ) * ((m : ℚ) + 1) + 1) / (p : ℚ) ^ (m + 3) ≤ 1 / 2 := by
                rw [div_le_div_iff₀ (pow_pos hp_pos (m + 3)) (by norm_num)]; linarith
              push_cast; linarith
            linarith [div_pos h2 hp_pos])
          (isZInvP_add ⟨(p : ℤ) - 1, 1, by push_cast; rw [pow_one]⟩
            (by simpa [pow_one] using isZInvP_div_pow_p (hpsiEps_zinvp m) 1)) := by
    intro m
    have ht1 : tInvPR1 p = monomR1 p (1 / (p : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w12 p 1) := rfl
    rw [ht1, psiMap_inv_pow]
    unfold psiGen
    rw [mul_pow]
    have hpow_t : monomR1 p (1 / (p : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w12 p 1) ^ (p - 1) =
        monomR1 p (((p : ℚ) - 1) / (p : ℚ)) (div_nonneg (by linarith) hp_pos.le)
          ⟨(p : ℤ) - 1, 1, by push_cast; rw [pow_one]⟩ := by
      rw [monomR1_pow_w12]; unfold monomR1; rw [mkR1_eq_iff, pow_one, Nat.cast_sub hp1, Nat.cast_one]
      have : ((p : ℚ) - 1) * (1 / (p : ℚ)) = ((p : ℚ) - 1) / (p : ℚ) := by ring
      rw [this]; exact truncEq_refl _
    rw [hpow_t]
    have heps_half : (1 : ℚ) / 2 ≤ psiEpsExp p m := by
      unfold psiEpsExp psiQ
      have h2m : 2 * (p * (m + 1) + 1) ≤ p ^ (m + 3) := by
        induction m with
        | zero =>
          have hp2n : 2 ≤ p := hp.out.two_le
          have h3 : p ^ 3 = p * p * p := by ring
          rw [h3]; nlinarith
        | succ k ih =>
          have hp2n : 2 ≤ p := hp.out.two_le
          have hpowk : p ^ (k + 1 + 3) = p * p ^ (k + 3) := by
            rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ, mul_comm]
          have h2p : 2 * p ≤ p ^ (k + 3) := by
            have h1 : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp2n
            have h2 : p * p = p ^ 2 := by ring
            have h3 : p ^ 2 ≤ p ^ (k + 3) := Nat.pow_le_pow_right hp.out.pos (by omega)
            omega
          rw [hpowk]; nlinarith
      have hle : (2 : ℚ) * ((p : ℚ) * ((m : ℚ) + 1) + 1) ≤ (p : ℚ) ^ (m + 3) := by exact_mod_cast h2m
      have hdiv : ((p : ℚ) * ((m : ℚ) + 1) + 1) / (p : ℚ) ^ (m + 3) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (pow_pos hp_pos (m + 3)) (by norm_num)]; linarith
      push_cast; linarith
    set β := monomR1 p (((p : ℚ) - 1) / (p : ℚ)) (div_nonneg (by linarith) hp_pos.le)
      ⟨(p : ℤ) - 1, 1, by push_cast; rw [pow_one]⟩
    set e := monomR1 p (psiEpsExp p m / (p : ℚ) ^ 1) (by rw [pow_one]; exact div_nonneg (by linarith) hp_pos.le)
      (isZInvP_div_pow_p (hpsiEps_zinvp m) 1)
    have hbe2 : β * e ^ 2 = 0 := by
      rw [← r1ValGe_one_iff_eq_zero p]
      have h1 : R1ValGe p (((p : ℚ) - 1) / (p : ℚ)) β := r1ValGe_of_monom_w12 p _ _ _
      have h2 : R1ValGe p ((2 : ℕ) * (psiEpsExp p m / (p : ℚ) ^ 1)) (e ^ 2) :=
        r1ValGe_pow p (r1ValGe_of_monom_w12 p _ _ _) 2
      apply r1ValGe_mono p _ (r1ValGe_mul p h1 h2)
      rw [pow_one]; push_cast
      have h3 : 1 / (p : ℚ) ≤ 2 * (psiEpsExp p m / (p : ℚ)) := by
        have : 1 ≤ 2 * psiEpsExp p m := by linarith
        calc 1 / (p : ℚ) ≤ (2 * psiEpsExp p m) / (p : ℚ) := div_le_div_of_nonneg_right this hp_pos.le
          _ = 2 * (psiEpsExp p m / (p : ℚ)) := by ring
      have h4 : ((p : ℚ) - 1) / (p : ℚ) + 1 / (p : ℚ) = 1 := by field_simp [hp_pos.ne']; ring
      linarith
    have hmul_pow : ∀ k : ℕ, β * (1 + e) ^ k = β + (k : R1Quot p) * (β * e) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← mul_assoc, ih, Nat.cast_succ]
        calc (β + (k : R1Quot p) * (β * e)) * (1 + e)
            = β + ((k : R1Quot p) + 1) * (β * e) + (k : R1Quot p) * (β * e ^ 2) := by ring
          _ = β + ((k : R1Quot p) + 1) * (β * e) := by rw [hbe2, mul_zero, add_zero]
    have hpm1 : ((p - 1 : ℕ) : R1Quot p) = -1 := by
      apply eq_neg_of_add_eq_zero_left
      have h : ((p - 1 : ℕ) : R1Quot p) + ((1 : ℕ) : R1Quot p) = (p : R1Quot p) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hp1]
      simpa [CharP.cast_eq_zero (R1Quot p) p] using h
    rw [hmul_pow (p - 1), hpm1]
    have hbe_eq : β * e = monomR1 p (((p : ℚ) - 1) / (p : ℚ) + psiEpsExp p m / (p : ℚ))
        (add_nonneg (div_nonneg (by linarith) hp_pos.le) (div_nonneg (by linarith) hp_pos.le))
        (isZInvP_add ⟨(p : ℤ) - 1, 1, by push_cast; rw [pow_one]⟩
          (by simpa [pow_one] using isZInvP_div_pow_p (hpsiEps_zinvp m) 1)) := by
      dsimp only [β, e]; unfold monomR1
      rw [← mkR1_mul, mkR1_eq_iff, tQ, tQ, tQ, HahnSeries.single_mul_single, one_mul, pow_one]
      exact truncEq_refl _
    rw [hbe_eq]; ring
  have hpsiEps_strictMono : StrictMono (psiEpsExp p) := by
    refine strictMono_nat_of_lt_succ fun m => ?_
    unfold psiEpsExp psiQ
    have hlt : ((p : ℚ) * ((m + 1 : ℕ) + 1) + 1) / (p : ℚ) ^ (m + 1 + 3) <
        ((p : ℚ) * ((m : ℚ) + 1) + 1) / (p : ℚ) ^ (m + 3) := by
      rw [show m + 1 + 3 = (m + 3) + 1 by omega, pow_succ (p : ℚ) (m + 3),
        div_lt_div_iff₀ (mul_pos (pow_pos hp_pos (m + 3)) hp_pos) (pow_pos hp_pos (m + 3))]
      have hpow_pos := pow_pos hp_pos (m + 3)
      have h1nat : p * (m + 1 + 1) + 1 < (p * (m + 1) + 1) * p := by
        have hp2n : 2 ≤ p := hp.out.two_le
        have h1 : p * (m + 1) ≤ p * (m + 1) * p := Nat.le_mul_of_pos_right _ hp.out.pos
        have h2 : p * (m + 1) + p * (m + 1) ≤ (p * (m + 1)) * p := by
          have := Nat.mul_le_mul_left (p * (m + 1)) hp2n; omega
        nlinarith
      have h1 : (p : ℚ) * ((m + 1 : ℕ) + 1) + 1 < ((p : ℚ) * ((m : ℚ) + 1) + 1) * (p : ℚ) := by
        exact_mod_cast h1nat
      nlinarith
    push_cast at hlt ⊢; linarith
  have hdeadR1_inj : Function.Injective deadR1 := by
    intro n₁ n₂ heq
    have hval := congrArg Subtype.val heq
    dsimp only [deadR1] at hval
    rw [hdead_formula (M₀ + n₁), hdead_formula (M₀ + n₂)] at hval
    have hmeq := sub_right_inj.mp hval
    have hlt1 : ∀ m, ((p : ℚ) - 1) / (p : ℚ) + psiEpsExp p m / (p : ℚ) < 1 := by
      intro m
      have heps_lt : psiEpsExp p m < 1 := by
        unfold psiEpsExp psiQ
        have : (0 : ℚ) < ((p * (m + 1) + 1 : ℕ) : ℚ) / (p : ℚ) ^ (m + 3) :=
          div_pos (by positivity) (pow_pos hp_pos _)
        linarith
      have h1 : psiEpsExp p m / (p : ℚ) < 1 / (p : ℚ) := div_lt_div_of_pos_right heps_lt hp_pos
      have h2 : ((p : ℚ) - 1) / (p : ℚ) + 1 / (p : ℚ) = 1 := by field_simp [hp_pos.ne']; ring
      linarith
    have hc := congrArg (r1Coeff p (((p : ℚ) - 1) / (p : ℚ) + psiEpsExp p (M₀ + n₁) / (p : ℚ)) (hlt1 (M₀ + n₁))) hmeq
    unfold monomR1 at hc
    rw [r1Coeff_mkR1, r1Coeff_mkR1, tQ, tQ, HahnSeries.coeff_single_same, HahnSeries.coeff_single] at hc
    have hexp_eq : ((p : ℚ) - 1) / (p : ℚ) + psiEpsExp p (M₀ + n₂) / (p : ℚ) =
        ((p : ℚ) - 1) / (p : ℚ) + psiEpsExp p (M₀ + n₁) / (p : ℚ) := by
      by_contra hne; rw [ite_eq_right (Ne.symm hne)] at hc; exact one_ne_zero hc
    have heps_eq : psiEpsExp p (M₀ + n₂) = psiEpsExp p (M₀ + n₁) := by
      have h1 : psiEpsExp p (M₀ + n₂) / (p : ℚ) = psiEpsExp p (M₀ + n₁) / (p : ℚ) := by linarith
      exact (div_left_inj₀ hp_pos.ne').mp h1
    have hMn := hpsiEps_strictMono.injective heps_eq
    omega
  have hdeadRC_inj : Function.Injective deadRC := by
    intro n₁ n₂ heq
    exact hdeadR1_inj (Subtype.ext (toRCrit_injective p 0 (congrArg Subtype.val heq)))
  have hdeadRC_root : ∀ n : ℕ, ∀ z : CritBetaRCrit p, phiPRCritSub p z ≠ deadRC n := by
    intro n z hz
    have hnot := hM₀ (M₀ + n) (by omega)
    rw [map_one, map_one] at hnot
    obtain ⟨_, u, hu_as, _⟩ := (phiP_stepP_bijection_RCrit p).1 z.1 z.2
    have hval := congrArg Subtype.val hz
    change phiPRCrit p z.1 = toRCrit p 0 ((psiMap p (M₀ + n) (tInvPR1 p)) ^ (p - 1)) at hval
    rw [hval, map_pow] at hu_as
    exact hnot ⟨(u : RCrit p), hu_as⟩
  have hdeadR1_root : ∀ n : ℕ, ∀ z : CritBetaR1 p, phiPR1Sub p z ≠ deadR1 n := by
    intro n z hz
    apply hdeadRC_root n ⟨toRCrit p 0 z.1, isCritBetaElem_toRCrit p 0 z.2⟩
    apply Subtype.ext
    change phiPRCrit p (toRCrit p 0 z.1) = toRCrit p 0 (deadR1 n).1
    rw [← phiPRCrit_toRCrit p 0 z.2]
    exact congrArg (toRCrit p 0) (congrArg Subtype.val hz)
  have hXinf : {w : CritBetaR1 p | ∀ z : CritBetaR1 p, phiPR1Sub p z ≠ w}.Infinite :=
    Set.infinite_of_injective_forall_mem hdeadR1_inj hdeadR1_root
  have hYinf : {w : CritBetaRCrit p | ∀ z : CritBetaRCrit p, phiPRCritSub p z ≠ w}.Infinite :=
    Set.infinite_of_injective_forall_mem hdeadRC_inj hdeadRC_root
  exact unary_inj_cycleFree_infRoots_EF_equiv (phiPR1Sub p) (phiPRCritSub p) hfinj hginj hfcf hgcf hXinf hYinf

end AllPrimePhiDynamicsAndEF

/-! ## Section 3: All-Prime Surgical Ray-Killers `ψ_k^{[p,c]}`, Arbitrary Ray-Subset Towers `R_S(p) / RMaxAS p ↪_∃ R1Ultra p`, & Concrete `C_4`/`D_4`/`S_3` Splitters in `R1Quot 2` (Target 3B — Part 2) -/

section AllPrimeSurgicalPsiAndTowers

/-! ### Part 3A: Polynomial Expansion of `(1 - X)^{±1/c}` & All-Prime Surgical Endomorphisms `psiSurgical p c k` -/

/-- Ring homomorphism `mkScalarHom p : ZMod p →+* R1Quot p`. -/
private def mkScalarHom (p : ℕ) [Fact p.Prime] : ZMod p →+* R1Quot p where
  toFun := mkScalar p
  map_one' := mkScalar_one p
  map_mul' := mkScalar_mul p
  map_zero' := mkScalar_zero p
  map_add' := mkScalar_add p

private theorem poly_mul_coeff_one {R : Type*} [CommRing R] (f g : Polynomial R) :
    (f * g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]; simp

private theorem exists_cthRoot_poly (p c M : ℕ) [hp : Fact p.Prime] (hc : ¬ p ∣ c) :
    ∃ P : Polynomial (ZMod p),
      P.coeff 0 = 1 ∧
      (2 ≤ M → P.coeff 1 = -(c : ZMod p)⁻¹) ∧
      Polynomial.X ^ M ∣ P ^ c - (1 - Polynomial.X) := by
  have hc1 : 1 ≤ c := Nat.pos_of_ne_zero fun h0 => hc (h0 ▸ dvd_zero p)
  have hcz : (c : ZMod p) ≠ 0 := fun h0 => hc ((ZMod.natCast_eq_zero_iff c p).mp h0)
  induction M with
  | zero => exact ⟨1, by simp, by omega, by simp⟩
  | succ M ih =>
    cases M with
    | zero =>
      refine ⟨1, by simp, by omega, ⟨1, by rw [pow_one, one_pow]; ring⟩⟩
    | succ m =>
      obtain ⟨P, hP0, hP1, ⟨R, hR⟩⟩ := ih
      let γ : ZMod p := -(c : ZMod p)⁻¹ * R.coeff 0
      let h : Polynomial (ZMod p) := Polynomial.C γ * Polynomial.X ^ (m + 1)
      let P' := P + h
      have hP'0 : P'.coeff 0 = 1 := by
        dsimp only [P', h]
        rw [Polynomial.coeff_add, hP0, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right (Nat.succ_ne_zero m).symm, mul_zero, add_zero]
      have hP'1 : 2 ≤ m + 2 → P'.coeff 1 = -(c : ZMod p)⁻¹ := by
        intro _
        cases m with
        | zero =>
          have hP'1_eq : P'.coeff 1 = P.coeff 1 + γ := by
            dsimp only [P', h]
            rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, pow_one, Polynomial.coeff_X_one, mul_one]
          have hPc1 : (P ^ c).coeff 1 = (c : ZMod p) * P.coeff 1 := by
            have hgen : ∀ k : ℕ, (P ^ k).coeff 0 = 1 ∧ (P ^ k).coeff 1 = (k : ZMod p) * P.coeff 1 := by
              intro k; induction k with
              | zero =>
                refine ⟨by simp, ?_⟩
                rw [pow_zero, Polynomial.coeff_one, ite_eq_right one_ne_zero, Nat.cast_zero, zero_mul]
              | succ k ihk =>
                rw [pow_succ, Polynomial.mul_coeff_zero, ihk.1, hP0, mul_one]
                refine ⟨rfl, ?_⟩
                rw [poly_mul_coeff_one, ihk.1, ihk.2, hP0, Nat.cast_succ]; ring
            exact (hgen c).2
          have hR0 : R.coeff 0 = (c : ZMod p) * P.coeff 1 + 1 := by
            have h1 := congrArg (fun Q : Polynomial (ZMod p) => Q.coeff 1) hR
            rw [Polynomial.coeff_sub, hPc1, Polynomial.coeff_sub, Polynomial.coeff_one,
              Polynomial.coeff_X_one, ite_eq_right one_ne_zero, zero_sub, sub_neg_eq_add,
              pow_one, Polynomial.coeff_X_mul] at h1
            exact h1.symm
          rw [hP'1_eq]; dsimp only [γ]; rw [hR0]
          calc P.coeff 1 + -(c : ZMod p)⁻¹ * ((c : ZMod p) * P.coeff 1 + 1)
              = P.coeff 1 - ((c : ZMod p)⁻¹ * (c : ZMod p)) * P.coeff 1 - (c : ZMod p)⁻¹ := by ring
            _ = P.coeff 1 - 1 * P.coeff 1 - (c : ZMod p)⁻¹ := by rw [inv_mul_cancel₀ hcz]
            _ = -(c : ZMod p)⁻¹ := by ring
        | succ m' =>
          dsimp only [P', h]
          rw [Polynomial.coeff_add, hP1 (by omega), Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ite_eq_right (by omega), mul_zero, add_zero]
      obtain ⟨Q, hQ⟩ := binomial_sub_linear P h c hc1
      have hdiv : Polynomial.X ^ (m + 2) ∣ P' ^ c - (1 - Polynomial.X) := by
        have hstep : P' ^ c - (1 - Polynomial.X) =
            Polynomial.X ^ (m + 1) * (R + (c : Polynomial (ZMod p)) * P ^ (c - 1) * Polynomial.C γ +
              Polynomial.C γ ^ 2 * Polynomial.X ^ (m + 1) * Q) := by
          dsimp only [P']
          rw [hQ]
          have h1 : P ^ c + (c : Polynomial (ZMod p)) * P ^ (c - 1) * h + h ^ 2 * Q - (1 - Polynomial.X) =
              (P ^ c - (1 - Polynomial.X)) + (c : Polynomial (ZMod p)) * P ^ (c - 1) * h + h ^ 2 * Q := by ring
          rw [h1, hR]; dsimp only [h]; ring
        rw [hstep, pow_succ]
        apply mul_dvd_mul_left
        rw [Polynomial.X_dvd_iff]
        rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero,
          Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero,
          Polynomial.coeff_X_pow, ite_eq_right (Nat.succ_ne_zero m).symm, mul_zero, zero_mul, add_zero]
        have hPpow0 : (P ^ (c - 1)).coeff 0 = 1 := by
          rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero,
            hP0, one_pow]
        have hc_coeff0 : ((c : Polynomial (ZMod p)).coeff 0) = (c : ZMod p) := by
          rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C_zero]
        rw [hc_coeff0, hPpow0, mul_one]
        dsimp only [γ]
        calc R.coeff 0 + (c : ZMod p) * (-(c : ZMod p)⁻¹ * R.coeff 0)
            = R.coeff 0 - ((c : ZMod p) * (c : ZMod p)⁻¹) * R.coeff 0 := by ring
          _ = R.coeff 0 - 1 * R.coeff 0 := by rw [mul_inv_cancel₀ hcz]
          _ = 0 := by ring
      exact ⟨P', hP'0, hP'1, hdiv⟩

private theorem exists_invCthRoot_poly (p c M : ℕ) [hp : Fact p.Prime] (hc : ¬ p ∣ c) :
    ∃ P : Polynomial (ZMod p),
      P.coeff 0 = 1 ∧
      (2 ≤ M → P.coeff 1 = (c : ZMod p)⁻¹) ∧
      Polynomial.X ^ M ∣ P ^ c * (1 - Polynomial.X) - 1 := by
  have hc1 : 1 ≤ c := Nat.pos_of_ne_zero fun h0 => hc (h0 ▸ dvd_zero p)
  have hcz : (c : ZMod p) ≠ 0 := fun h0 => hc ((ZMod.natCast_eq_zero_iff c p).mp h0)
  obtain ⟨V, hV0, hV1, ⟨RV, hRV⟩⟩ := exists_cthRoot_poly p c M hc
  let P : Polynomial (ZMod p) := ∑ j ∈ Finset.range M, (1 - V) ^ j
  have h1V_dvd : Polynomial.X ∣ (1 - V) := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_one, ite_eq_left rfl, hV0, sub_self]
  have hVP_dvd : Polynomial.X ^ M ∣ V * P - 1 := by
    have hgeom : (1 - (1 - V)) * P = 1 - (1 - V) ^ M := by
      dsimp only [P]
      have hg := geom_sum_mul (1 - V) M
      calc (1 - (1 - V)) * ∑ j ∈ Finset.range M, (1 - V) ^ j
          = -((∑ j ∈ Finset.range M, (1 - V) ^ j) * ((1 - V) - 1)) := by ring
        _ = -((1 - V) ^ M - 1) := by rw [hg]
        _ = 1 - (1 - V) ^ M := by ring
    have h1 : V * P - 1 = -(1 - V) ^ M := by
      have : 1 - (1 - V) = V := by ring
      rw [this] at hgeom; linear_combination hgeom
    rw [h1]
    exact dvd_neg.mpr (pow_dvd_pow_of_dvd h1V_dvd M)
  cases M with
  | zero => exact ⟨1, by simp, by omega, by simp⟩
  | succ m =>
    have hP0 : P.coeff 0 = 1 := by
      dsimp only [P]
      rw [poly_coeff_finset_sum_w12, Finset.sum_range_succ']
      have hrest : (∑ j ∈ Finset.range m, ((1 - V) ^ (j + 1)).coeff 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_one, ← Polynomial.coeff_zero_eq_eval_zero, hV0, sub_self,
          zero_pow (Nat.succ_ne_zero j)]
      rw [hrest, zero_add, pow_zero, Polynomial.coeff_one, ite_eq_left rfl]
    have hP1 : 2 ≤ m + 1 → P.coeff 1 = (c : ZMod p)⁻¹ := by
      intro hm2
      obtain ⟨T, hT⟩ := hVP_dvd
      have hc1_eq := congrArg (fun Q : Polynomial (ZMod p) => Q.coeff 1) hT
      rw [Polynomial.coeff_sub, Polynomial.coeff_one, ite_eq_right one_ne_zero, sub_zero,
        poly_mul_coeff_one, hV0, hP0, one_mul, mul_one, Polynomial.coeff_X_pow_mul',
        ite_eq_right (by omega : ¬ m + 1 ≤ 1)] at hc1_eq
      rw [hV1 hm2] at hc1_eq
      linear_combination hc1_eq
    have hdiv : Polynomial.X ^ (m + 1) ∣ P ^ c * (1 - Polynomial.X) - 1 := by
      obtain ⟨T, hT⟩ := hVP_dvd
      have hVPc : Polynomial.X ^ (m + 1) ∣ (V * P) ^ c - 1 := by
        have hfac : (V * P) ^ c - 1 = (V * P - 1) * ∑ j ∈ Finset.range c, (V * P) ^ j := by
          rw [mul_comm (V * P - 1), geom_sum_mul]
        rw [hfac, hT]
        exact ⟨T * ∑ j ∈ Finset.range c, (V * P) ^ j, by ring⟩
      have hsub : P ^ c * (1 - Polynomial.X) - 1 =
          ((V * P) ^ c - 1) - P ^ c * (V ^ c - (1 - Polynomial.X)) := by rw [mul_pow]; ring
      rw [hsub]
      exact dvd_sub hVPc (dvd_mul_of_dvd_right ⟨RV, hRV⟩ _)
    exact ⟨P, hP0, hP1, hdiv⟩

private theorem nilpotentCthRoot_eq_eval_poly (p c M : ℕ) [Fact p.Prime] [CharP (R1Quot p) p]
    (hc : ¬ p ∣ c) {x : R1Quot p} (hx : x ^ M = 0) {P : Polynomial (ZMod p)}
    (hP0 : P.coeff 0 = 1) (hPdvd : Polynomial.X ^ M ∣ P ^ c - (1 - Polynomial.X)) :
    nilpotentCthRoot p c hc ⟨M, hx⟩ = Polynomial.eval₂ (mkScalarHom p) x P := by
  symm
  apply nilpotentCthRoot_unique p c hc ⟨M, hx⟩
  · have hdvd : Polynomial.X ∣ P - 1 := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, hP0, Polynomial.coeff_one, ite_eq_left rfl, sub_self]
    obtain ⟨Q, hQ⟩ := hdvd
    refine ⟨Polynomial.eval₂ (mkScalarHom p) x Q, ?_⟩
    have hP : P = 1 + Polynomial.X * Q := by linear_combination hQ
    rw [hP, Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_mul, Polynomial.eval₂_X]
  · obtain ⟨R, hR⟩ := hPdvd
    have h1 := congrArg (Polynomial.eval₂ (mkScalarHom p) x) hR
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_one,
      Polynomial.eval₂_X, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, hx,
      zero_mul] at h1
    exact sub_eq_zero.mp h1

private theorem nilpotentInvCthRoot_eq_eval_poly (p c M : ℕ) [Fact p.Prime] [CharP (R1Quot p) p]
    (hc : ¬ p ∣ c) {x : R1Quot p} (hx : x ^ M = 0) {P : Polynomial (ZMod p)}
    (hP0 : P.coeff 0 = 1) (hPdvd : Polynomial.X ^ M ∣ P ^ c * (1 - Polynomial.X) - 1) :
    nilpotentInvCthRoot p c hc ⟨M, hx⟩ = Polynomial.eval₂ (mkScalarHom p) x P := by
  symm
  apply nilpotentInvCthRoot_unique p c hc ⟨M, hx⟩
  · have hdvd : Polynomial.X ∣ P - 1 := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, hP0, Polynomial.coeff_one, ite_eq_left rfl, sub_self]
    obtain ⟨Q, hQ⟩ := hdvd
    refine ⟨Polynomial.eval₂ (mkScalarHom p) x Q, ?_⟩
    have hP : P = 1 + Polynomial.X * Q := by linear_combination hQ
    rw [hP, Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_mul, Polynomial.eval₂_X]
  · obtain ⟨R, hR⟩ := hPdvd
    have h1 := congrArg (Polynomial.eval₂ (mkScalarHom p) x) hR
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
      Polynomial.eval₂_one, Polynomial.eval₂_X, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, hx, zero_mul] at h1
    exact sub_eq_zero.mp h1

private theorem psiSurgExp_pos (p c k N : ℕ) [hp : Fact p.Prime] (hc : ¬ p ∣ c) (hk : 1 ≤ k) :
    (0 : ℚ) < (c : ℚ) * (1 - 1 / (p : ℚ) ^ k) / (p : ℚ) ^ N := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  have hc_pos_nat : 0 < c := Nat.pos_of_ne_zero fun h0 => hc (h0 ▸ dvd_zero p)
  have hc_pos : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc_pos_nat
  have h1_lt : (1 : ℚ) < (p : ℚ) ^ k :=
    one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) (by omega)
  have hsub_pos : (0 : ℚ) < 1 - 1 / (p : ℚ) ^ k := by
    have : 1 / (p : ℚ) ^ k < 1 := by rw [div_lt_one (pow_pos hp_pos k)]; exact h1_lt
    linarith
  exact div_pos (mul_pos hc_pos hsub_pos) (pow_pos hp_pos N)

private theorem psiSurgExp_zinvp (p c k N : ℕ) [Fact p.Prime] :
    IsZInvP p ((c : ℚ) * (1 - 1 / (p : ℚ) ^ k) / (p : ℚ) ^ N) :=
  isZInvP_div_pow_p (isZInvP_mul (isZInvP_intCast p c)
    (isZInvP_sub (isZInvP_one p) (isZInvP_inv_pow_w12 p k))) N

/-- Perturbation monomial `X_N = t^{c(1 - 1/p^k)/p^N} ∈ R1Quot p` of `ψ_k^{[p,c]}`. -/
def psiSurgX (p c k N : ℕ) [hp : Fact p.Prime] (hc : ¬ p ∣ c) (hk : 1 ≤ k) : R1Quot p :=
  monomR1 p ((c : ℚ) * (1 - 1 / (p : ℚ) ^ k) / (p : ℚ) ^ N)
    (psiSurgExp_pos p c k N hc hk).le (psiSurgExp_zinvp p c k N)

private theorem psiSurgX_nilpotent (p c k N : ℕ) [hp : Fact p.Prime] (hc : ¬ p ∣ c) (hk : 1 ≤ k) :
    ∃ M : ℕ, psiSurgX p c k N hc hk ^ M = 0 := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  have hc1_nat : 1 ≤ c := Nat.pos_of_ne_zero fun h0 => hc (h0 ▸ dvd_zero p)
  have hc1 : (1 : ℚ) ≤ (c : ℚ) := by exact_mod_cast hc1_nat
  have h2_le : (2 : ℚ) ≤ (p : ℚ) ^ k := by
    have h1 : 2 ≤ p ^ k := le_trans hp.out.two_le
      (by calc p = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ k := Nat.pow_le_pow_right hp.out.pos hk)
    exact_mod_cast h1
  have hhalf : (1 : ℚ) / 2 ≤ 1 - 1 / (p : ℚ) ^ k := by
    have : 1 / (p : ℚ) ^ k ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2_le
    linarith
  refine ⟨2 * p ^ N, ?_⟩
  unfold psiSurgX
  rw [monomR1_pow_w12]
  apply monomR1_eq_zero_of_ge_one_w12
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  have hge : (1 : ℚ) / 2 ≤ (c : ℚ) * (1 - 1 / (p : ℚ) ^ k) := by nlinarith
  have hmul : (2 : ℚ) * (p : ℚ) ^ N * ((c : ℚ) * (1 - 1 / (p : ℚ) ^ k) / (p : ℚ) ^ N) =
      2 * ((c : ℚ) * (1 - 1 / (p : ℚ) ^ k)) := by
    field_simp [(pow_pos hp_pos N).ne']
  rw [hmul]; linarith

private theorem psiSurgX_pow_prime (p c k N : ℕ) [hp : Fact p.Prime] (hc : ¬ p ∣ c) (hk : 1 ≤ k) :
    psiSurgX p c k (N + 1) hc hk ^ p = psiSurgX p c k N hc hk := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  unfold psiSurgX; rw [monomR1_pow_w12]; unfold monomR1; rw [mkR1_eq_iff]
  have heq : (p : ℚ) * ((c : ℚ) * (1 - 1 / (p : ℚ) ^ k) / (p : ℚ) ^ (N + 1)) =
      (c : ℚ) * (1 - 1 / (p : ℚ) ^ k) / (p : ℚ) ^ N := by
    rw [pow_succ]; field_simp [hp_pos.ne', (pow_pos hp_pos N).ne']
  rw [heq]; exact truncEq_refl _

/-- Unique unit factor `u_N = (1 - X_N)^{-1/c} ∈ R1Quot p` solving `u_N^c * (1 - X_N) = 1`. -/
def psiSurgUnit (p c k : ℕ) [Fact p.Prime] (hc : ¬ p ∣ c) (hk : 1 ≤ k) (N : ℕ) : R1Quot p :=
  let _ : CharP (R1Quot p) p := R1Quot_charP p
  nilpotentInvCthRoot p c hc (psiSurgX_nilpotent p c k N hc hk)

/-- Inverse unit factor `v_N = (1 - X_N)^{1/c} ∈ R1Quot p` solving `v_N^c = 1 - X_N`. -/
def psiSurgInvUnit (p c k : ℕ) [Fact p.Prime] (hc : ¬ p ∣ c) (hk : 1 ≤ k) (N : ℕ) : R1Quot p :=
  let _ : CharP (R1Quot p) p := R1Quot_charP p
  nilpotentCthRoot p c hc (psiSurgX_nilpotent p c k N hc hk)

private theorem psiSurgUnit_mul_invUnit (p c k : ℕ) [Fact p.Prime] (hc : ¬ p ∣ c) (hk : 1 ≤ k) (N : ℕ) :
    psiSurgUnit p c k hc hk N * psiSurgInvUnit p c k hc hk N = 1 := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  obtain ⟨⟨qu, hqu⟩, huc⟩ := nilpotentInvCthRoot_spec p c hc (psiSurgX_nilpotent p c k N hc hk)
  obtain ⟨⟨qv, hqv⟩, hvc⟩ := nilpotentCthRoot_spec p c hc (psiSurgX_nilpotent p c k N hc hk)
  obtain ⟨M, hM⟩ := psiSurgX_nilpotent p c k N hc hk
  change nilpotentInvCthRoot p c hc (psiSurgX_nilpotent p c k N hc hk) *
      nilpotentCthRoot p c hc (psiSurgX_nilpotent p c k N hc hk) = 1
  apply nilpotent_cth_root_unique hc hM
  · refine ⟨qu + qv + psiSurgX p c k N hc hk * (qu * qv), ?_⟩
    rw [hqu, hqv]; ring
  · exact ⟨0, by simp⟩
  · rw [mul_pow, hvc, huc, one_pow]

private theorem psiSurgUnit_pow_prime (p c k : ℕ) [Fact p.Prime] (hc : ¬ p ∣ c) (hk : 1 ≤ k) (N : ℕ) :
    psiSurgUnit p c k hc hk (N + 1) ^ p = psiSurgUnit p c k hc hk N := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  exact nilpotentInvCthRoot_pow_prime p c hc (psiSurgX_nilpotent p c k N hc hk)
    (psiSurgX_nilpotent p c k (N + 1) hc hk) (psiSurgX_pow_prime p c k N hc hk)

private theorem psiSurgUnit_pow_prime_pow (p c k : ℕ) [Fact p.Prime] (hc : ¬ p ∣ c) (hk : 1 ≤ k) (N : ℕ) :
    psiSurgUnit p c k hc hk N ^ (p ^ N) = psiSurgUnit p c k hc hk 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ', pow_mul, psiSurgUnit_pow_prime, ih]

/-- Generator `psiSurgGen p c k hc hk N = t^{1/p^N} * (1 - X_N)^{-1/c}` of `ψ_k^{[p,c]}`. -/
def psiSurgGen (p c k : ℕ) [Fact p.Prime] (hc : ¬ p ∣ c) (hk : 1 ≤ k) (N : ℕ) : R1Quot p :=
  monomR1 p (1 / (p : ℚ) ^ N) (by positivity) (isZInvP_inv_pow_w12 p N) *
    psiSurgUnit p c k hc hk N

private theorem psiSurgGen_zero (p c k : ℕ) [Fact p.Prime] (hc : ¬ p ∣ c) (hk : 1 ≤ k) :
    psiSurgGen p c k hc hk 0 = 0 := by
  unfold psiSurgGen
  rw [monomR1_eq_zero_of_ge_one_w12 p _ _ (by simp), zero_mul]

private theorem psiSurgGen_pow_prime (p c k : ℕ) [Fact p.Prime] (hc : ¬ p ∣ c) (hk : 1 ≤ k) (N : ℕ) :
    psiSurgGen p c k hc hk (N + 1) ^ p = psiSurgGen p c k hc hk N := by
  unfold psiSurgGen
  rw [mul_pow, monomR1_inv_pow_succ_pow_w12, psiSurgUnit_pow_prime]

/-- **ALL-PRIME SURGICAL RAY-KILLER ENDOMORPHISM `ψ_k^{[p,c]} : R1Quot p →+* R1Quot p`:**
For EVERY prime `p ≥ 2`, EVERY `c` with `¬ p ∣ c`, and EVERY `k ≥ 1`, sends
`t^{1/p^N} ↦ t^{1/p^N} * (1 - t^{c(1 - 1/p^k)/p^N})^{-1/c}`! -/
def psiSurgical (p c k : ℕ) [Fact p.Prime] (hc : ¬ p ∣ c) (hk : 1 ≤ k) : R1Quot p →+* R1Quot p :=
  mkR1Endo p (psiSurgGen p c k hc hk) (psiSurgGen_zero p c k hc hk) (psiSurgGen_pow_prime p c k hc hk)

theorem psiSurgical_inv_pow (p c k : ℕ) [Fact p.Prime] (hc : ¬ p ∣ c) (hk : 1 ≤ k) (N : ℕ) :
    psiSurgical p c k hc hk (monomR1 p (1 / (p : ℚ) ^ N) (by positivity) (isZInvP_inv_pow_w12 p N)) =
      psiSurgGen p c k hc hk N :=
  mkR1Endo_inv_pow p _ _ _ N

theorem psiSurgical_monom (p c k : ℕ) [Fact p.Prime] (hc : ¬ p ∣ c) (hk : 1 ≤ k)
    (a N : ℕ) (hnn : 0 ≤ (a : ℚ) / (p : ℚ) ^ N) (hzp : IsZInvP p ((a : ℚ) / (p : ℚ) ^ N)) :
    psiSurgical p c k hc hk (monomR1 p ((a : ℚ) / (p : ℚ) ^ N) hnn hzp) =
      psiSurgGen p c k hc hk N ^ a :=
  mkR1Endo_monomR1 p _ _ _ a N hnn hzp

/-- **EXACT UNIFICATION:** `ψ_1^{[p,1]}` coincides identically with `asExtEmbed p` for EVERY prime `p ≥ 2`! -/
theorem psiSurgical_c1_k1_eq_asExtEmbed (p : ℕ) [hp : Fact p.Prime] :
    psiSurgical p 1 1 hp.out.not_dvd_one le_rfl = asExtEmbed p := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  apply r1Quot_ringHom_ext_w12
  intro N
  rw [psiSurgical_inv_pow, asExtEmbed_monom]
  have hmon : asExtMonom p (1 / (p : ℚ) ^ N) = asExtGen p N := by
    have h1 := asExtMonom_eq p 1 N; simpa using h1
  rw [hmon]
  unfold psiSurgGen asExtGen
  congr 1
  have hX_eq : psiSurgX p 1 1 N hp.out.not_dvd_one le_rfl =
      monomR1 p (((p : ℚ) - 1) / (p : ℚ) ^ (N + 1)) (by
        have : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.out.one_lt.le
        exact div_nonneg (by linarith) (pow_pos hp_pos _).le)
        (isZInvP_div_pow_p (isZInvP_sub (isZInvP_intCast p p) (isZInvP_one p)) (N + 1)) := by
    unfold psiSurgX monomR1; rw [mkR1_eq_iff]
    have heq : ((1 : ℕ) : ℚ) * (1 - 1 / (p : ℚ) ^ 1) / (p : ℚ) ^ N =
        ((p : ℚ) - 1) / (p : ℚ) ^ (N + 1) := by
      rw [pow_one, pow_succ]; field_simp [hp_pos.ne', (pow_pos hp_pos N).ne']; ring
    rw [heq]; exact truncEq_refl _
  have hmul_as : (1 - psiSurgX p 1 1 N hp.out.not_dvd_one le_rfl) * asExtUnitInv p N = 1 := by
    rw [hX_eq]; unfold asExtUnitInv; dsimp only; rw [mul_comm, geom_sum_mul_neg]
    have hzero : monomR1 p (((p : ℚ) - 1) / (p : ℚ) ^ (N + 1)) (by
          have : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.out.one_lt.le
          exact div_nonneg (by linarith) (pow_pos hp_pos _).le)
          (isZInvP_div_pow_p (isZInvP_sub (isZInvP_intCast p p) (isZInvP_one p)) (N + 1)) ^
          (p ^ (N + 1)) = 0 := by
      rw [monomR1_pow_w12]
      apply monomR1_eq_zero_of_ge_one_w12
      have h2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.out.two_le
      have hmul : ((p ^ (N + 1) : ℕ) : ℚ) * (((p : ℚ) - 1) / (p : ℚ) ^ (N + 1)) = (p : ℚ) - 1 := by
        push_cast; field_simp [(pow_pos hp_pos (N + 1)).ne']
      linarith
    rw [hzero, sub_zero]
  have hmul_surg : psiSurgUnit p 1 1 hp.out.not_dvd_one le_rfl N *
      (1 - psiSurgX p 1 1 N hp.out.not_dvd_one le_rfl) = 1 := by
    have hspec := (nilpotentInvCthRoot_spec p 1 hp.out.not_dvd_one
      (psiSurgX_nilpotent p 1 1 N hp.out.not_dvd_one le_rfl)).2
    simpa [psiSurgUnit] using hspec
  calc psiSurgUnit p 1 1 hp.out.not_dvd_one le_rfl N
      = psiSurgUnit p 1 1 hp.out.not_dvd_one le_rfl N * 1 := (mul_one _).symm
    _ = psiSurgUnit p 1 1 hp.out.not_dvd_one le_rfl N *
          ((1 - psiSurgX p 1 1 N hp.out.not_dvd_one le_rfl) * asExtUnitInv p N) := by rw [hmul_as]
    _ = (psiSurgUnit p 1 1 hp.out.not_dvd_one le_rfl N *
          (1 - psiSurgX p 1 1 N hp.out.not_dvd_one le_rfl)) * asExtUnitInv p N := by ring
    _ = 1 * asExtUnitInv p N := by rw [hmul_surg]
    _ = asExtUnitInv p N := one_mul _

/-- Generic leading-valuation preservation for ANY `mkR1Endo` whose generator `g N = t^{1/p^N} * u N`
has `u N = 1 + rem` with `R1ValGe p ε rem` (`ε > 0`). -/
private theorem endo_preserves_leadingVal_of_unit (p : ℕ) [hp : Fact p.Prime]
    (g : ℕ → R1Quot p) (hg0 : g 0 = 0) (hgp : ∀ n, g (n + 1) ^ p = g n)
    (hlead_gen : ∀ (n a : ℕ) (hlt : (a : ℚ) / (p : ℚ) ^ n < 1),
      HasLeadingVal p ((a : ℚ) / (p : ℚ) ^ n) hlt (g n ^ a) ∧
      r1Coeff p ((a : ℚ) / (p : ℚ) ^ n) hlt (g n ^ a) = 1)
    {q : ℚ} {hq1 : q < 1} {x : R1Quot p} (hx : HasLeadingVal p q hq1 x) :
    HasLeadingVal p q hq1 (mkR1Endo p g hg0 hgp x) ∧
    r1Coeff p q hq1 (mkR1Endo p g hg0 hgp x) = r1Coeff p q hq1 x := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  obtain ⟨M, hM⟩ := exists_inR1Layer p x
  obtain ⟨r₀, hr₀_eq⟩ := hM q hq1 hx.1
  have hr₀_lt : r₀ < p ^ M := by
    have : (r₀ : ℚ) < (p : ℚ) ^ M := by rwa [← div_lt_one (pow_pos hp_pos M), ← hr₀_eq]
    exact_mod_cast this
  have hx_exp := eq_sum_of_inR1Layer p M hM
  have hf_exp : mkR1Endo p g hg0 hgp x = ∑ r : Fin (p ^ M),
      mkScalar p (r1Coeff p ((r.1 : ℚ) / (p : ℚ) ^ M)
        (by rw [div_lt_one (pow_pos hp_pos M)]; exact_mod_cast r.isLt) x) * g M ^ r.1 := by
    conv_lhs => rw [hx_exp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, ringHom_mkScalar_w12, map_pow]
    have hg : monomR1 p (1 / (p : ℚ) ^ M) (by positivity) ⟨1, M, by simp⟩ =
        monomR1 p (1 / (p : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w12 p M) := rfl
    rw [hg, mkR1Endo_inv_pow]
  have hcoeff_at : r1Coeff p q hq1 (mkR1Endo p g hg0 hgp x) = r1Coeff p q hq1 x := by
    rw [hf_exp, r1Coeff_sum_w12, Finset.sum_eq_single (⟨r₀, hr₀_lt⟩ : Fin (p ^ M))]
    · rw [r1Coeff_mkScalar_mul_w12]
      have hr₀_lt1 : (r₀ : ℚ) / (p : ℚ) ^ M < 1 := by rw [← hr₀_eq]; exact hq1
      have h1 := (hlead_gen M r₀ hr₀_lt1).2
      rw [r1Coeff_congr_w12 p hq1 hr₀_lt1 hr₀_eq, h1, mul_one]
      exact r1Coeff_congr_w12 p hr₀_lt1 hq1 hr₀_eq.symm x
    · intro r _ hne
      rw [r1Coeff_mkScalar_mul_w12]
      have hne_nat : r.1 ≠ r₀ := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne_nat with hlt | hgt
      · have hlt_q : (r.1 : ℚ) / (p : ℚ) ^ M < q := by
          rw [hr₀_eq]; apply div_lt_div_of_pos_right _ (pow_pos hp_pos M); exact_mod_cast hlt
        rw [hx.2 _ hlt_q, zero_mul]
      · have hgt_q : q < (r.1 : ℚ) / (p : ℚ) ^ M := by
          rw [hr₀_eq]; apply div_lt_div_of_pos_right _ (pow_pos hp_pos M); exact_mod_cast hgt
        have hlt1 : (r.1 : ℚ) / (p : ℚ) ^ M < 1 := by
          rw [div_lt_one (pow_pos hp_pos M)]; exact_mod_cast r.isLt
        rw [(hlead_gen M r.1 hlt1).1.2 q hgt_q, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ (⟨r₀, hr₀_lt⟩ : Fin (p ^ M))) hnot
  refine ⟨⟨by rw [hcoeff_at]; exact hx.1, fun s hs => ?_⟩, hcoeff_at⟩
  rw [hf_exp, r1Coeff_sum_w12]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [r1Coeff_mkScalar_mul_w12]
  by_cases hlt : (r.1 : ℚ) / (p : ℚ) ^ M < q
  · rw [hx.2 _ hlt, zero_mul]
  · have hlt1 : (r.1 : ℚ) / (p : ℚ) ^ M < 1 := by
      rw [div_lt_one (pow_pos hp_pos M)]; exact_mod_cast r.isLt
    rw [(hlead_gen M r.1 hlt1).1.2 s (lt_of_lt_of_le hs (not_lt.mp hlt)), mul_zero]

private theorem endo_inj_dvd_invP_of_leadingVal (p : ℕ) [hp : Fact p.Prime]
    (f : R1Quot p →+* R1Quot p)
    (hlead : ∀ {q : ℚ} {hq1 : q < 1} {x : R1Quot p}, HasLeadingVal p q hq1 x →
      HasLeadingVal p q hq1 (f x) ∧ r1Coeff p q hq1 (f x) = r1Coeff p q hq1 x) :
    Function.Injective f ∧
    (∀ x y : R1Quot p, f x ∣ f y ↔ x ∣ y) ∧
    (∀ a : R1Quot p, IsInvPElem p (R1Quot p) a → IsInvPElem p (R1Quot p) (f a)) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.one_lt
  have hinj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    obtain ⟨q, hq1, _, _, hl⟩ := exists_leadingVal_of_ne_zero p (sub_ne_zero.mpr hne)
    have hl' := (hlead hl).1
    have h0 : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    exact hl'.1 (h0 ▸ r1Coeff_zero p q hq1)
  have hdvd : ∀ x y : R1Quot p, f x ∣ f y ↔ x ∣ y := by
    intro x y
    constructor
    · intro h
      by_cases hx0 : x = 0
      · subst hx0; rw [map_zero, zero_dvd_iff] at h
        have hy0 : y = 0 := hinj (by rw [h, map_zero])
        rw [hy0]
      · by_cases hy0 : y = 0
        · rw [hy0]; exact dvd_zero x
        · obtain ⟨qx, hqx1, _, _, hlx⟩ := exists_leadingVal_of_ne_zero p hx0
          obtain ⟨qy, hqy1, _, _, hly⟩ := exists_leadingVal_of_ne_zero p hy0
          have hlx' := (hlead hlx).1
          have hly' := (hlead hly).1
          have hle : qx ≤ qy := by
            rw [R1_dvd_iff_valGe] at h
            have hge := h.2 qx hqx1 hlx'
            by_contra hlt; exact hly'.1 (hge qy hqy1 (not_le.mp hlt))
          rw [R1_dvd_iff_valGe]
          refine ⟨fun h0 => (hx0 h0).elim, fun a ha1 halead => ?_⟩
          rw [leadingVal_unique p halead hlx]
          intro r _ hr; exact hly.2 r (lt_of_lt_of_le hr hle)
    · rintro ⟨w, rfl⟩; exact ⟨f w, map_mul f x w⟩
  refine ⟨hinj, hdvd, fun a ha => ?_⟩
  have h1p_lt1 : (1 : ℚ) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; exact hp_gt1
  have hla := (hlead (isInvPElem_R1_hasLeadingVal_w12 p ha)).1
  refine ⟨fun h0 => hla.1 (h0 ▸ r1Coeff_zero p _ h1p_lt1),
    by rw [← map_pow, ha.2.1, map_zero], fun y hy => ?_⟩
  rw [R1_dvd_iff_valGe]
  refine ⟨fun h0 => (hla.1 (h0 ▸ r1Coeff_zero p _ h1p_lt1)).elim, fun b hb1 hblead => ?_⟩
  rw [leadingVal_unique p hblead hla]
  have hpow := (r1ValGe_one_iff_eq_zero p).mpr hy
  have hmul : R1ValGe p ((p : ℚ) * (1 / (p : ℚ))) (y ^ p) := by rwa [mul_one_div_cancel hp_pos.ne']
  exact r1ValGe_of_pow_prime_valGe p le_rfl hmul

private theorem monom_mul_one_add_valGe_leading (p : ℕ) [hp : Fact p.Prime]
    {n a : ℕ} (hlt : (a : ℚ) / (p : ℚ) ^ n < 1) {u : R1Quot p} {ε : ℚ} (hε : 0 < ε)
    (hu : ∃ rem : R1Quot p, u = 1 + rem ∧ R1ValGe p ε rem) :
    HasLeadingVal p ((a : ℚ) / (p : ℚ) ^ n) hlt
      ((monomR1 p (1 / (p : ℚ) ^ n) (by positivity) (isZInvP_inv_pow_w12 p n) * u) ^ a) ∧
    r1Coeff p ((a : ℚ) / (p : ℚ) ^ n) hlt
      ((monomR1 p (1 / (p : ℚ) ^ n) (by positivity) (isZInvP_inv_pow_w12 p n) * u) ^ a) = 1 := by
  obtain ⟨r₀, rfl, hr₀⟩ := hu
  have hpow_rem : ∀ k : ℕ, ∃ rem : R1Quot p, (1 + r₀) ^ k = 1 + rem ∧ R1ValGe p ε rem := by
    intro k; induction k with
    | zero => exact ⟨0, by simp, r1ValGe_zero p ε⟩
    | succ k ih =>
      obtain ⟨rem, hreq, hrge⟩ := ih
      refine ⟨rem + r₀ + rem * r₀, by rw [pow_succ, hreq]; ring,
        r1ValGe_add p (r1ValGe_add p hrge hr₀)
          (r1ValGe_mono p (by linarith) (r1ValGe_mul p hrge hr₀))⟩
  obtain ⟨rem, hrem_eq, hrem_ge⟩ := hpow_rem a
  set g := monomR1 p (1 / (p : ℚ) ^ n) (by positivity) (isZInvP_inv_pow_w12 p n)
  have hga : g ^ a = monomR1 p ((a : ℚ) / (p : ℚ) ^ n) (by positivity) ⟨a, n, by simp⟩ := by
    dsimp only [g]; rw [monomR1_pow_w12]; unfold monomR1; rw [mkR1_eq_iff]
    have : (a : ℚ) * (1 / (p : ℚ) ^ n) = (a : ℚ) / (p : ℚ) ^ n := by ring
    rw [this]; exact truncEq_refl _
  have hdecomp : (g * (1 + r₀)) ^ a = g ^ a + g ^ a * rem := by
    rw [mul_pow, hrem_eq]; ring
  have hga_ge : R1ValGe p ((a : ℚ) / (p : ℚ) ^ n) (g ^ a) := by
    rw [hga]; exact r1ValGe_of_monom_w12 p _ _ _
  have htail_ge : R1ValGe p ((a : ℚ) / (p : ℚ) ^ n + ε) (g ^ a * rem) :=
    r1ValGe_mul p hga_ge hrem_ge
  have hcoeff_ga : r1Coeff p ((a : ℚ) / (p : ℚ) ^ n) hlt (g ^ a) = 1 := by
    rw [hga]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same]
  have hcoeff : r1Coeff p ((a : ℚ) / (p : ℚ) ^ n) hlt ((g * (1 + r₀)) ^ a) = 1 := by
    rw [hdecomp, r1Coeff_add, hcoeff_ga, htail_ge _ hlt (by linarith), add_zero]
  refine ⟨⟨by rw [hcoeff]; exact one_ne_zero, fun q hq => ?_⟩, hcoeff⟩
  rw [hdecomp, r1Coeff_add, hga_ge q (lt_trans hq hlt) hq,
    htail_ge q (lt_trans hq hlt) (by linarith), add_zero]

/-- **THEOREM 3A (`psiSurgical p c k` Preserves Leading Valuations, Injectivity, Divisibility, & `IsInvPElem`):** -/
theorem psiSurgical_preserves_leadingVal (p c k : ℕ) [hp : Fact p.Prime] (hc : ¬ p ∣ c) (hk : 1 ≤ k)
    {q : ℚ} {hq1 : q < 1} {x : R1Quot p} (hx : HasLeadingVal p q hq1 x) :
    HasLeadingVal p q hq1 (psiSurgical p c k hc hk x) ∧
    r1Coeff p q hq1 (psiSurgical p c k hc hk x) = r1Coeff p q hq1 x := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  apply endo_preserves_leadingVal_of_unit p (psiSurgGen p c k hc hk)
    (psiSurgGen_zero p c k hc hk) (psiSurgGen_pow_prime p c k hc hk) (fun n a hlt => ?_) hx
  obtain ⟨⟨q0, hq0⟩, _⟩ := nilpotentInvCthRoot_spec p c hc (psiSurgX_nilpotent p c k n hc hk)
  refine monom_mul_one_add_valGe_leading p hlt (psiSurgExp_pos p c k n hc hk)
    ⟨psiSurgX p c k n hc hk * q0, hq0, ?_⟩
  have hX_ge : R1ValGe p ((c : ℚ) * (1 - 1 / (p : ℚ) ^ k) / (p : ℚ) ^ n) (psiSurgX p c k n hc hk) :=
    r1ValGe_of_monom_w12 p _ _ _
  have := r1ValGe_mul p hX_ge (r1ValGe_zero_all p q0)
  rwa [add_zero] at this

theorem psiSurgical_injective (p c k : ℕ) [Fact p.Prime] (hc : ¬ p ∣ c) (hk : 1 ≤ k) :
    Function.Injective (psiSurgical p c k hc hk) :=
  (endo_inj_dvd_invP_of_leadingVal p (psiSurgical p c k hc hk)
    (fun hx => psiSurgical_preserves_leadingVal p c k hc hk hx)).1

theorem psiSurgical_preserves_dvd (p c k : ℕ) [Fact p.Prime] (hc : ¬ p ∣ c) (hk : 1 ≤ k)
    (x y : R1Quot p) : psiSurgical p c k hc hk x ∣ psiSurgical p c k hc hk y ↔ x ∣ y :=
  (endo_inj_dvd_invP_of_leadingVal p (psiSurgical p c k hc hk)
    (fun hx => psiSurgical_preserves_leadingVal p c k hc hk hx)).2.1 x y

theorem psiSurgical_preserves_isInvPElem (p c k : ℕ) [Fact p.Prime] (hc : ¬ p ∣ c) (hk : 1 ≤ k)
    {a : R1Quot p} (ha : IsInvPElem p (R1Quot p) a) :
    IsInvPElem p (R1Quot p) (psiSurgical p c k hc hk a) :=
  (endo_inj_dvd_invP_of_leadingVal p (psiSurgical p c k hc hk)
    (fun hx => psiSurgical_preserves_leadingVal p c k hc hk hx)).2.2 a ha

/-! ### Part 3B: Exact Ray-`c` Killing, Exact Un-Targeted Ray Survival, & Descending Multi-Ray Surgery -/

/-- Canonical ray-`r` pole monomial `t^{1 - r/p^N} ∈ R1Quot p` (`r < p ^ N`). -/
def rayPoleR1 (p N r : ℕ) [hp : Fact p.Prime] (hr : r < p ^ N) : R1Quot p :=
  monomR1 p (1 - (r : ℚ) / (p : ℚ) ^ N)
    (by
      have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
      have hlt : (r : ℚ) / (p : ℚ) ^ N < 1 := by
        rw [div_lt_one (pow_pos hp_pos N)]; exact_mod_cast hr
      linarith)
    (isZInvP_sub (isZInvP_one p) ⟨(r : ℤ), N, by simp⟩)

/-- Normalized surgical ray-action `normPsi p c k hc hk y := v_0 * ψ_k^{[p,c]}(y)`
where `v_0 = u_0⁻¹` satisfies `InHR1 p (ψ(t^{1/p})) (ψ(y)) ↔ InH p (normPsi y)`! -/
def normPsi (p c k : ℕ) [Fact p.Prime] (hc : ¬ p ∣ c) (hk : 1 ≤ k) (y : R1Quot p) : R1Quot p :=
  psiSurgInvUnit p c k hc hk 0 * psiSurgical p c k hc hk y

private theorem inHR1_psiSurgical_iff_inH_normPsi (p c k : ℕ) [hp : Fact p.Prime]
    (hc : ¬ p ∣ c) (hk : 1 ≤ k) (y : R1Quot p) :
    InHR1 p (psiSurgical p c k hc hk (tInvPR1 p)) (psiSurgical p c k hc hk y) ↔
      InH p (normPsi p c k hc hk y) := by
  have hp1 : 1 ≤ p := hp.out.one_le
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  have ht1 : tInvPR1 p = monomR1 p (1 / (p : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w12 p 1) := rfl
  have hpsi_t1 : psiSurgical p c k hc hk (tInvPR1 p) =
      tInvPR1 p * psiSurgUnit p c k hc hk 1 := by
    rw [ht1, psiSurgical_inv_pow]; rfl
  have htbeta : tInvPR1 p ^ (p - 1) = betaR1 p := by
    unfold tInvPR1 betaR1; rw [monomR1_pow_w12]; unfold monomR1; rw [mkR1_eq_iff, pow_one,
      Nat.cast_sub hp1, Nat.cast_one]
    have : ((p : ℚ) - 1) * (1 / (p : ℚ)) = 1 - 1 / (p : ℚ) := by field_simp [hp_pos.ne']
    rw [this]; exact truncEq_refl _
  have hu1_p : psiSurgUnit p c k hc hk 1 ^ p = psiSurgUnit p c k hc hk 0 :=
    psiSurgUnit_pow_prime p c k hc hk 0
  have hu1_split : psiSurgUnit p c k hc hk 1 ^ (p - 1) * psiSurgUnit p c k hc hk 1 =
      psiSurgUnit p c k hc hk 0 := by
    rw [← pow_succ, Nat.sub_add_cancel hp1, hu1_p]
  have huv0 : psiSurgUnit p c k hc hk 0 * psiSurgInvUnit p c k hc hk 0 = 1 :=
    psiSurgUnit_mul_invUnit p c k hc hk 0
  have huv1 : psiSurgUnit p c k hc hk 1 * psiSurgInvUnit p c k hc hk 1 = 1 :=
    psiSurgUnit_mul_invUnit p c k hc hk 1
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨psiSurgInvUnit p c k hc hk 1 * z, ?_⟩
    have hmul : psiSurgUnit p c k hc hk 0 *
        ((psiSurgInvUnit p c k hc hk 1 * z) ^ p - betaR1 p * (psiSurgInvUnit p c k hc hk 1 * z)) =
        psiSurgical p c k hc hk y := by
      have hv1_p : psiSurgUnit p c k hc hk 0 * psiSurgInvUnit p c k hc hk 1 ^ p = 1 := by
        rw [← hu1_p, ← mul_pow, huv1, one_pow]
      have hv1_pm1 : psiSurgUnit p c k hc hk 0 * psiSurgInvUnit p c k hc hk 1 =
          psiSurgUnit p c k hc hk 1 ^ (p - 1) := by
        calc psiSurgUnit p c k hc hk 0 * psiSurgInvUnit p c k hc hk 1
            = (psiSurgUnit p c k hc hk 1 ^ (p - 1) * psiSurgUnit p c k hc hk 1) *
                psiSurgInvUnit p c k hc hk 1 := by rw [hu1_split]
          _ = psiSurgUnit p c k hc hk 1 ^ (p - 1) *
                (psiSurgUnit p c k hc hk 1 * psiSurgInvUnit p c k hc hk 1) := by ring
          _ = psiSurgUnit p c k hc hk 1 ^ (p - 1) := by rw [huv1, mul_one]
      rw [mul_sub, mul_pow]
      calc psiSurgUnit p c k hc hk 0 * (psiSurgInvUnit p c k hc hk 1 ^ p * z ^ p) -
            psiSurgUnit p c k hc hk 0 * (betaR1 p * (psiSurgInvUnit p c k hc hk 1 * z))
          = (psiSurgUnit p c k hc hk 0 * psiSurgInvUnit p c k hc hk 1 ^ p) * z ^ p -
            betaR1 p * (psiSurgUnit p c k hc hk 0 * psiSurgInvUnit p c k hc hk 1) * z := by ring
        _ = z ^ p - (tInvPR1 p ^ (p - 1) * psiSurgUnit p c k hc hk 1 ^ (p - 1)) * z := by
            rw [hv1_p, one_mul, hv1_pm1, htbeta]
        _ = z ^ p - (psiSurgical p c k hc hk (tInvPR1 p)) ^ (p - 1) * z := by
            rw [hpsi_t1, mul_pow]
        _ = psiSurgical p c k hc hk y := hz
    have h2 := congrArg (psiSurgInvUnit p c k hc hk 0 * ·) hmul
    unfold normPsi
    calc (psiSurgInvUnit p c k hc hk 1 * z) ^ p - betaR1 p * (psiSurgInvUnit p c k hc hk 1 * z)
        = (psiSurgUnit p c k hc hk 0 * psiSurgInvUnit p c k hc hk 0) *
            ((psiSurgInvUnit p c k hc hk 1 * z) ^ p - betaR1 p * (psiSurgInvUnit p c k hc hk 1 * z)) := by
            rw [huv0, one_mul]
      _ = psiSurgInvUnit p c k hc hk 0 * (psiSurgUnit p c k hc hk 0 *
            ((psiSurgInvUnit p c k hc hk 1 * z) ^ p - betaR1 p * (psiSurgInvUnit p c k hc hk 1 * z))) := by ring
      _ = psiSurgInvUnit p c k hc hk 0 * psiSurgical p c k hc hk y := h2
  · rintro ⟨w, hw⟩
    refine ⟨psiSurgUnit p c k hc hk 1 * w, ?_⟩
    rw [hpsi_t1, mul_pow, mul_pow, htbeta, hu1_p]
    calc psiSurgUnit p c k hc hk 0 * w ^ p -
          betaR1 p * psiSurgUnit p c k hc hk 1 ^ (p - 1) * (psiSurgUnit p c k hc hk 1 * w)
        = psiSurgUnit p c k hc hk 0 * w ^ p -
          betaR1 p * (psiSurgUnit p c k hc hk 1 ^ (p - 1) * psiSurgUnit p c k hc hk 1) * w := by ring
      _ = psiSurgUnit p c k hc hk 0 * (w ^ p - betaR1 p * w) := by rw [hu1_split]; ring
      _ = psiSurgUnit p c k hc hk 0 * (psiSurgInvUnit p c k hc hk 0 * psiSurgical p c k hc hk y) := by
          rw [hw]; rfl
      _ = (psiSurgUnit p c k hc hk 0 * psiSurgInvUnit p c k hc hk 0) * psiSurgical p c k hc hk y := by ring
      _ = psiSurgical p c k hc hk y := by rw [huv0, one_mul]

private theorem normPsi_rayPole_eq (p c k N r : ℕ) [hp : Fact p.Prime]
    (hc : ¬ p ∣ c) (hk : 1 ≤ k) (hr : r < p ^ N) :
    normPsi p c k hc hk (rayPoleR1 p N r hr) =
      rayPoleR1 p N r hr * psiSurgInvUnit p c k hc hk N ^ r := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  have hmon_eq : rayPoleR1 p N r hr =
      monomR1 p (((p ^ N - r : ℕ) : ℚ) / (p : ℚ) ^ N) (by positivity) ⟨(p ^ N - r : ℕ), N, by simp⟩ := by
    unfold rayPoleR1 monomR1; rw [mkR1_eq_iff, Nat.cast_sub hr.le, Nat.cast_pow]
    have : ((p : ℚ) ^ N - (r : ℚ)) / (p : ℚ) ^ N = 1 - (r : ℚ) / (p : ℚ) ^ N := by
      field_simp [(pow_pos hp_pos N).ne']
    rw [this]; exact truncEq_refl _
  unfold normPsi
  have hpsi_mon : psiSurgical p c k hc hk (rayPoleR1 p N r hr) = psiSurgGen p c k hc hk N ^ (p ^ N - r) := by
    rw [hmon_eq]
    exact psiSurgical_monom p c k hc hk (p ^ N - r) N (by positivity) ⟨(p ^ N - r : ℕ), N, by simp⟩
  rw [hpsi_mon]
  unfold psiSurgGen
  rw [mul_pow]
  have htm : monomR1 p (1 / (p : ℚ) ^ N) (by positivity) (isZInvP_inv_pow_w12 p N) ^ (p ^ N - r) =
      rayPoleR1 p N r hr := by
    rw [monomR1_pow_w12, hmon_eq]; unfold monomR1; rw [mkR1_eq_iff]
    have : ((p ^ N - r : ℕ) : ℚ) * (1 / (p : ℚ) ^ N) = ((p ^ N - r : ℕ) : ℚ) / (p : ℚ) ^ N := by ring
    rw [this]; exact truncEq_refl _
  rw [htm]
  have huv_N : psiSurgUnit p c k hc hk N * psiSurgInvUnit p c k hc hk N = 1 :=
    psiSurgUnit_mul_invUnit p c k hc hk N
  have huv_0 : psiSurgUnit p c k hc hk 0 * psiSurgInvUnit p c k hc hk 0 = 1 :=
    psiSurgUnit_mul_invUnit p c k hc hk 0
  have huN_pow : psiSurgUnit p c k hc hk N ^ (p ^ N - r) * psiSurgUnit p c k hc hk N ^ r =
      psiSurgUnit p c k hc hk 0 := by
    rw [← pow_add, Nat.sub_add_cancel hr.le, psiSurgUnit_pow_prime_pow]
  have hkey : psiSurgInvUnit p c k hc hk 0 * psiSurgUnit p c k hc hk N ^ (p ^ N - r) =
      psiSurgInvUnit p c k hc hk N ^ r := by
    calc psiSurgInvUnit p c k hc hk 0 * psiSurgUnit p c k hc hk N ^ (p ^ N - r)
        = psiSurgInvUnit p c k hc hk 0 * psiSurgUnit p c k hc hk N ^ (p ^ N - r) *
            (psiSurgUnit p c k hc hk N * psiSurgInvUnit p c k hc hk N) ^ r := by rw [huv_N, one_pow, mul_one]
      _ = psiSurgInvUnit p c k hc hk 0 *
            (psiSurgUnit p c k hc hk N ^ (p ^ N - r) * psiSurgUnit p c k hc hk N ^ r) *
            psiSurgInvUnit p c k hc hk N ^ r := by rw [mul_pow]; ring
      _ = (psiSurgUnit p c k hc hk 0 * psiSurgInvUnit p c k hc hk 0) *
            psiSurgInvUnit p c k hc hk N ^ r := by rw [huN_pow]; ring
      _ = psiSurgInvUnit p c k hc hk N ^ r := by rw [huv_0, one_mul]
  calc psiSurgInvUnit p c k hc hk 0 * (rayPoleR1 p N r hr * psiSurgUnit p c k hc hk N ^ (p ^ N - r))
      = rayPoleR1 p N r hr * (psiSurgInvUnit p c k hc hk 0 * psiSurgUnit p c k hc hk N ^ (p ^ N - r)) := by ring
    _ = rayPoleR1 p N r hr * psiSurgInvUnit p c k hc hk N ^ r := by rw [hkey]

/-- **HEADLINE THEOREM 3B-I (Exact All-Prime Ray-`c` Killing Law):**
For EVERY prime `p ≥ 2`, EVERY `c` with `¬ p ∣ c`, EVERY `k ≥ 1`, and EVERY `N ≥ 1` with `c < p ^ N`:
1. `normPsi p c k hc hk (rayPoleR1 p N c hcN) = rayPoleR1 p N c hcN - rayPoleR1 p (N + k) c _` (exact 2-term shift!);
2. `InHR1 p (psiSurgical p c k hc hk (tInvPR1 p)) (psiSurgical p c k hc hk (rayPoleR1 p N c hcN))`! -/
theorem psiSurgical_kills_ray_c (p c k N : ℕ) [hp : Fact p.Prime]
    (hc : ¬ p ∣ c) (hk : 1 ≤ k) (hcN : c < p ^ N) :
    let hcNk : c < p ^ (N + k) := lt_of_lt_of_le hcN (Nat.pow_le_pow_right hp.out.pos (Nat.le_add_right N k))
    normPsi p c k hc hk (rayPoleR1 p N c hcN) = rayPoleR1 p N c hcN - rayPoleR1 p (N + k) c hcNk ∧
    InHR1 p (psiSurgical p c k hc hk (tInvPR1 p)) (psiSurgical p c k hc hk (rayPoleR1 p N c hcN)) := by
  dsimp only
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  have hcNk : c < p ^ (N + k) := lt_of_lt_of_le hcN (Nat.pow_le_pow_right hp.out.pos (Nat.le_add_right N k))
  have hvc : psiSurgInvUnit p c k hc hk N ^ c = 1 - psiSurgX p c k N hc hk :=
    (nilpotentCthRoot_spec p c hc (psiSurgX_nilpotent p c k N hc hk)).2
  have hprod : rayPoleR1 p N c hcN * psiSurgX p c k N hc hk = rayPoleR1 p (N + k) c hcNk := by
    unfold rayPoleR1 psiSurgX monomR1
    rw [← mkR1_mul, mkR1_eq_iff, tQ, tQ, tQ, HahnSeries.single_mul_single, one_mul]
    have heq : 1 - (c : ℚ) / (p : ℚ) ^ N + (c : ℚ) * (1 - 1 / (p : ℚ) ^ k) / (p : ℚ) ^ N =
        1 - (c : ℚ) / (p : ℚ) ^ (N + k) := by
      rw [pow_add]; field_simp [(pow_pos hp_pos N).ne', (pow_pos hp_pos k).ne']; ring
    rw [heq]; exact truncEq_refl _
  have hnorm : normPsi p c k hc hk (rayPoleR1 p N c hcN) = rayPoleR1 p N c hcN - rayPoleR1 p (N + k) c hcNk := by
    rw [normPsi_rayPole_eq, hvc, mul_sub, mul_one, hprod]
  refine ⟨hnorm, (inHR1_psiSurgical_iff_inH_normPsi p c k hc hk _).mpr ?_⟩
  rw [hnorm]
  -- Explicit telescoping Artin–Schreier witness `w = ∑_{j < k} t^{1/p - c/p^{N + j + 1}}`!
  let wTerm : ℕ → R1Quot p := fun j =>
    monomR1 p (1 / (p : ℚ) - (c : ℚ) / (p : ℚ) ^ (N + j + 1))
      (by
        have hlt_c : (c : ℚ) < (p : ℚ) ^ (N + j) := by
          exact_mod_cast lt_of_lt_of_le hcN (Nat.pow_le_pow_right hp.out.pos (Nat.le_add_right N j))
        have hdiv : (c : ℚ) / (p : ℚ) ^ (N + j + 1) < 1 / (p : ℚ) := by
          rw [pow_succ, div_lt_div_iff₀ (mul_pos (pow_pos hp_pos (N + j)) hp_pos) hp_pos]; nlinarith
        linarith)
      (isZInvP_sub ⟨(1 : ℤ), 1, by simp⟩ ⟨(c : ℤ), N + j + 1, by simp⟩)
  have hw_pow : ∀ j : ℕ, wTerm j ^ p = rayPoleR1 p (N + j) c
      (lt_of_lt_of_le hcN (Nat.pow_le_pow_right hp.out.pos (Nat.le_add_right N j))) := by
    intro j; dsimp only [wTerm]; unfold rayPoleR1 monomR1
    rw [← mkR1_pow, mkR1_eq_iff, tQ, tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
    have heq : (p : ℚ) * (1 / (p : ℚ) - (c : ℚ) / (p : ℚ) ^ (N + j + 1)) =
        1 - (c : ℚ) / (p : ℚ) ^ (N + j) := by
      rw [pow_succ]; field_simp [hp_pos.ne', (pow_pos hp_pos (N + j)).ne']
    rw [heq]; exact truncEq_refl _
  have hw_mul : ∀ j : ℕ, betaR1 p * wTerm j = rayPoleR1 p (N + (j + 1)) c
      (lt_of_lt_of_le hcN (Nat.pow_le_pow_right hp.out.pos (Nat.le_add_right N (j + 1)))) := by
    intro j; dsimp only [wTerm]; unfold betaR1 rayPoleR1 monomR1
    rw [← mkR1_mul, mkR1_eq_iff, tQ, tQ, tQ, HahnSeries.single_mul_single, one_mul]
    have heq : 1 - 1 / (p : ℚ) + (1 / (p : ℚ) - (c : ℚ) / (p : ℚ) ^ (N + j + 1)) =
        1 - (c : ℚ) / (p : ℚ) ^ (N + (j + 1)) := by rw [show N + (j + 1) = N + j + 1 by omega]; ring
    rw [heq]; exact truncEq_refl _
  refine ⟨∑ j ∈ Finset.range k, wTerm j, ?_⟩
  rw [r1_sum_pow_prime_w12, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ Finset.range k, wTerm j ^ p - betaR1 p * wTerm j =
      rayPoleR1 p (N + j) c (lt_of_lt_of_le hcN (Nat.pow_le_pow_right hp.out.pos (Nat.le_add_right N j))) -
      rayPoleR1 p (N + (j + 1)) c (lt_of_lt_of_le hcN (Nat.pow_le_pow_right hp.out.pos (Nat.le_add_right N (j + 1)))) :=
    fun j _ => by rw [hw_pow j, hw_mul j]
  rw [Finset.sum_congr rfl hterm]
  exact Finset.sum_range_sub' (fun j => rayPoleR1 p (N + j) c
    (lt_of_lt_of_le hcN (Nat.pow_le_pow_right hp.out.pos (Nat.le_add_right N j)))) k

/-- Key `p`-adic arithmetic helper: `A / p^a = B / p^b` with `A < B` and `¬ p ∣ B` is impossible! -/
private theorem nat_div_pow_ne_of_lt_ndvd (p a b A B : ℕ) [hp : Fact p.Prime]
    (hAB : A < B) (hB : ¬ p ∣ B) :
    (A : ℚ) / (p : ℚ) ^ a ≠ (B : ℚ) / (p : ℚ) ^ b := by
  intro heq
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  have hcross : (A : ℚ) * (p : ℚ) ^ b = (B : ℚ) * (p : ℚ) ^ a := by
    rwa [div_eq_div_iff (pow_pos hp_pos a).ne' (pow_pos hp_pos b).ne'] at heq
  have hnat : A * p ^ b = B * p ^ a := by exact_mod_cast hcross
  rcases le_or_gt b a with hba | hab
  · have hpow : p ^ a = p ^ b * p ^ (a - b) := by rw [← pow_add, Nat.add_sub_cancel' hba]
    rw [hpow, ← mul_assoc] at hnat
    have h1 := Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos b)
      (by linarith [mul_comm (B * p ^ b) (p ^ (a - b)), mul_comm B (p ^ b)] :
        A * p ^ b = (B * p ^ (a - b)) * p ^ b)
    have hge : B ≤ B * p ^ (a - b) := Nat.le_mul_of_pos_right B (pow_pos hp.out.pos _)
    omega
  · have hpow : p ^ b = p ^ a * p ^ (b - a) := by rw [← pow_add, Nat.add_sub_cancel' hab.le]
    rw [hpow, ← mul_assoc] at hnat
    have h1 := Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos a)
      (by linarith [mul_comm (A * p ^ a) (p ^ (b - a)), mul_comm A (p ^ a)] :
        (A * p ^ (b - a)) * p ^ a = B * p ^ a)
    have hp_dvd : p ∣ B := h1 ▸ dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) A
    exact hB hp_dvd

/-- Helper: `(P ^ r).coeff 0 = 1` and `(P ^ r).coeff 1 = r * P.coeff 1` when `P.coeff 0 = 1`. -/
private theorem poly_pow_coeff_zero_one {R : Type*} [CommRing R] (P : Polynomial R) (h0 : P.coeff 0 = 1) (r : ℕ) :
    (P ^ r).coeff 0 = 1 ∧ (P ^ r).coeff 1 = (r : R) * P.coeff 1 := by
  induction r with
  | zero =>
    refine ⟨by simp, ?_⟩
    rw [pow_zero, Polynomial.coeff_one, ite_eq_right one_ne_zero, Nat.cast_zero, zero_mul]
  | succ r ih =>
    rw [pow_succ, Polynomial.mul_coeff_zero, ih.1, h0, mul_one]
    refine ⟨rfl, ?_⟩
    rw [poly_mul_coeff_one, ih.1, ih.2, h0, Nat.cast_succ]; ring

/-- **Ray-Sum Coefficient Formula for `normPsi` on a Single Ray `r ≠ c` (`p ∤ r`):**
If `r < c`, then `normPsi p c k hc hk (rayPoleR1 p N r hr)` has a representative `HSeries` whose
ray-`r` telescoping sum is `1 ≠ 0` (exact survival on ray `r`!).
If `r > c`, its ray-`R₁` (`R₁ = (r - c) * p ^ k + c`) telescoping sum is `-(r : ZMod p) * (c : ZMod p)⁻¹ ≠ 0`! -/
theorem psiSurgical_preserves_other_ray (p c k N r : ℕ) [hp : Fact p.Prime]
    (hc : ¬ p ∣ c) (hk : 1 ≤ k) (hrN : r < p ^ N) (hr : ¬ p ∣ r) (hne : r ≠ c) :
    ¬ InHR1 p (psiSurgical p c k hc hk (tInvPR1 p)) (psiSurgical p c k hc hk (rayPoleR1 p N r hrN)) := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  have hc_pos : 1 ≤ c := Nat.pos_of_ne_zero fun h0 => hc (h0 ▸ dvd_zero p)
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun h0 => hr (h0 ▸ dvd_zero p)
  have hcz : (c : ZMod p) ≠ 0 := fun h0 => hc ((ZMod.natCast_eq_zero_iff c p).mp h0)
  have hrz : (r : ZMod p) ≠ 0 := fun h0 => hr ((ZMod.natCast_eq_zero_iff r p).mp h0)
  rw [inHR1_psiSurgical_iff_inH_normPsi, normPsi_rayPole_eq]
  obtain ⟨M₀, hM₀⟩ := psiSurgX_nilpotent p c k N hc hk
  let M := max M₀ 2
  have hXM : psiSurgX p c k N hc hk ^ M = 0 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_left M₀ 2)
    dsimp only [M]; rw [hd, pow_add, hM₀, zero_mul]
  obtain ⟨P, hP0, hP1, hPdvd⟩ := exists_cthRoot_poly p c M hc
  have hv_eq : psiSurgInvUnit p c k hc hk N = Polynomial.eval₂ (mkScalarHom p) (psiSurgX p c k N hc hk) P := by
    unfold psiSurgInvUnit
    have huniq := nilpotentCthRoot_eq_eval_poly p c M hc hXM hP0 hPdvd
    have heq_root : nilpotentCthRoot p c hc (psiSurgX_nilpotent p c k N hc hk) =
        nilpotentCthRoot p c hc ⟨M, hXM⟩ := by
      apply nilpotentCthRoot_unique
      · exact (nilpotentCthRoot_spec p c hc _).1
      · exact (nilpotentCthRoot_spec p c hc _).2
    rw [heq_root, huniq]
  let Q : Polynomial (ZMod p) := P ^ r
  have hQ0 : Q.coeff 0 = 1 := (poly_pow_coeff_zero_one P hP0 r).1
  have hQ1 : Q.coeff 1 = -(r : ZMod p) * (c : ZMod p)⁻¹ := by
    rw [(poly_pow_coeff_zero_one P hP0 r).2, hP1 (le_max_right M₀ 2)]; ring
  let qX : ℚ := (c : ℚ) * (1 - 1 / (p : ℚ) ^ k) / (p : ℚ) ^ N
  let q0 : ℚ := 1 - (r : ℚ) / (p : ℚ) ^ N
  have hq0_nn : 0 ≤ q0 := by
    have : (r : ℚ) / (p : ℚ) ^ N < 1 := by rw [div_lt_one (pow_pos hp_pos N)]; exact_mod_cast hrN
    linarith
  have hqX_pos : 0 < qX := psiSurgExp_pos p c k N hc hk
  let cH : HSeries p := ∑ j ∈ Finset.range (Q.natDegree + 1),
    HahnSeries.single (q0 + (j : ℚ) * qX) (Q.coeff j)
  have hcH_in : InR1 p cH := by
    refine inR1_sum _ _ fun j _ => inR1_single (by positivity) ?_ _
    exact isZInvP_add (isZInvP_sub (isZInvP_one p) ⟨(r : ℤ), N, by simp⟩)
      (isZInvP_mul (isZInvP_intCast p j) (psiSurgExp_zinvp p c k N))
  have hmk_eq : rayPoleR1 p N r hrN * psiSurgInvUnit p c k hc hk N ^ r = mkR1 p cH hcH_in := by
    rw [hv_eq, ← Polynomial.eval₂_pow (mkScalarHom p), Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
    change ∑ j ∈ Finset.range (Q.natDegree + 1),
        rayPoleR1 p N r hrN * (mkScalar p (Q.coeff j) * psiSurgX p c k N hc hk ^ j) = mkR1 p cH hcH_in
    have hsum_mk : mkR1 p cH hcH_in = ∑ j ∈ Finset.range (Q.natDegree + 1),
        mkR1 p (HahnSeries.single (q0 + (j : ℚ) * qX) (Q.coeff j))
          (inR1_single (by positivity)
            (isZInvP_add (isZInvP_sub (isZInvP_one p) ⟨(r : ℤ), N, by simp⟩)
              (isZInvP_mul (isZInvP_intCast p j) (psiSurgExp_zinvp p c k N))) _) := by
      dsimp only [cH]
      have hgen : ∀ (S : Finset ℕ) (f : ℕ → HSeries p) (hf : ∀ j ∈ S, InR1 p (f j)),
          mkR1 p (∑ j ∈ S, f j) (inR1_sum S f hf) = ∑ j ∈ S.attach, mkR1 p (f j.1) (hf j.1 j.2) := by
        intro S f hf
        classical
        induction S using Finset.induction_on with
        | empty => simp [mkR1_zero]
        | insert a s ha ih =>
          have hfs : ∀ j ∈ s, InR1 p (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
          have h1 : mkR1 p (∑ j ∈ insert a s, f j) (inR1_sum (insert a s) f hf) =
              mkR1 p (f a + ∑ j ∈ s, f j) (inR1_add (hf a (Finset.mem_insert_self a s)) (inR1_sum s f hfs)) := by
            rw [mkR1_eq_iff, Finset.sum_insert ha]; exact truncEq_refl _
          rw [h1, mkR1_add p (hf a (Finset.mem_insert_self a s)) (inR1_sum s f hfs), ih hfs,
            Finset.attach_insert, Finset.sum_insert (by simp [ha]),
            Finset.sum_image (fun x _ y _ hxy => Subtype.ext (by simpa using congrArg Subtype.val hxy))]
      have hterm_in : ∀ j ∈ Finset.range (Q.natDegree + 1),
          InR1 p (HahnSeries.single (q0 + (j : ℚ) * qX) (Q.coeff j)) :=
        fun j _ => inR1_single (by positivity)
          (isZInvP_add (isZInvP_sub (isZInvP_one p) ⟨(r : ℤ), N, by simp⟩)
            (isZInvP_mul (isZInvP_intCast p j) (psiSurgExp_zinvp p c k N))) _
      rw [hgen _ _ hterm_in, Finset.sum_attach (s := Finset.range (Q.natDegree + 1))
        (f := fun j => mkR1 p (HahnSeries.single (q0 + (j : ℚ) * qX) (Q.coeff j))
          (inR1_single (by positivity)
            (isZInvP_add (isZInvP_sub (isZInvP_one p) ⟨(r : ℤ), N, by simp⟩)
              (isZInvP_mul (isZInvP_intCast p j) (psiSurgExp_zinvp p c k N))) _))]
    rw [hsum_mk]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show rayPoleR1 p N r hrN * (mkScalar p (Q.coeff j) * psiSurgX p c k N hc hk ^ j) =
      mkScalar p (Q.coeff j) * (rayPoleR1 p N r hrN * psiSurgX p c k N hc hk ^ j) by ring]
    unfold rayPoleR1 psiSurgX mkScalar
    rw [monomR1_pow_w12]; unfold monomR1
    rw [← mkR1_mul, ← mkR1_mul, mkR1_eq_iff, tQ, tQ, HahnSeries.single_mul_single,
      HahnSeries.single_mul_single, zero_add, one_mul, mul_one]
    exact truncEq_refl _
  rw [hmk_eq]
  intro hInH
  -- Helper: `q0 + j * qX = 1 - ((r * p^k - j * c * (p^k - 1)) / p^{N + k})`!
  have hexp_sub : ∀ j : ℕ, 1 - (q0 + (j : ℚ) * qX) =
      ((r : ℚ) * (p : ℚ) ^ k - (j : ℚ) * (c : ℚ) * ((p : ℚ) ^ k - 1)) / (p : ℚ) ^ (N + k) := by
    intro j; dsimp only [q0, qX]
    rw [pow_add]; field_simp [(pow_pos hp_pos N).ne', (pow_pos hp_pos k).ne']; ring
  -- Helper: call `asOp_telescoping_ray_sum` on `cH` for any `δ0 > 1/p`!
  have htele : ∀ (δ0 : ℚ), (1 : ℚ) / (p : ℚ) < δ0 →
      ∃ M₁ : ℕ, ∀ M ≥ M₁, ∑ n ∈ Finset.range M, cH.coeff (1 - δ0 / (p : ℚ) ^ n) = 0 := by
    intro δ0 hδ0
    obtain ⟨z, hz⟩ := hInH
    obtain ⟨fz, hfz_eq⟩ := Quotient.exists_rep z
    have hfz_in : InR1 p fz.1 := fz.2
    have hz_mk : z = mkR1 p fz.1 hfz_in := hfz_eq.symm
    have hβ_in : InR1 p (tQ p (1 - 1 / (p : ℚ))) :=
      inR1_single (by
        have : (1 : ℚ) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; exact_mod_cast hp.out.one_lt
        linarith) (isZInvP_sub (isZInvP_one p) ⟨(1 : ℤ), 1, by simp⟩) 1
    have hβ_mk : betaR1 p = mkR1 p (tQ p (1 - 1 / (p : ℚ))) hβ_in := rfl
    rw [hz_mk, hβ_mk, ← mkR1_pow, ← mkR1_mul] at hz
    have hsub : mkR1 p (fz.1 ^ p) (inR1_pow hfz_in p) - mkR1 p (tQ p (1 - 1 / (p : ℚ)) * fz.1)
        (inR1_mul hβ_in hfz_in) = mkR1 p (fz.1 ^ p - tQ p (1 - 1 / (p : ℚ)) * fz.1)
        (inR1_sub (inR1_pow hfz_in p) (inR1_mul hβ_in hfz_in)) := by
      unfold mkR1; exact (map_sub (Ideal.Quotient.mk (R1TruncIdeal p)) _ _).symm
    rw [hsub, mkR1_eq_iff] at hz
    exact asOp_telescoping_ray_sum p hfz_in hz hδ0
  rcases lt_or_gt_of_ne hne with hlt_c | hgt_c
  · -- Case 1: `r < c` -> ray `r` survives with exact sum `Q.coeff 0 = 1 ≠ 0`!
    have hδ_gt : (1 : ℚ) / (p : ℚ) < (r : ℚ) := by
      have h1 : (1 : ℚ) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; exact_mod_cast hp.out.one_lt
      have h2 : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr_pos
      linarith
    obtain ⟨M₁, hM₁⟩ := htele (r : ℚ) hδ_gt
    have hsum0 := hM₁ (max M₁ (N + 1)) (le_max_left _ _)
    have hcoeff_cH : ∀ n : ℕ, cH.coeff (1 - (r : ℚ) / (p : ℚ) ^ n) = if n = N then 1 else 0 := by
      intro n; dsimp only [cH]; rw [HahnSeries.coeff_sum]
      rw [Finset.sum_eq_single 0]
      · rw [Nat.cast_zero, zero_mul, add_zero, hQ0, HahnSeries.coeff_single]
        have hiff : (1 - (r : ℚ) / (p : ℚ) ^ n = q0) ↔ n = N := by
          dsimp only [q0]
          constructor
          · intro hEq
            have h1 : (r : ℚ) / (p : ℚ) ^ n = (r : ℚ) / (p : ℚ) ^ N := by linarith
            have hrq : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
            have h2 : (p : ℚ) ^ n = (p : ℚ) ^ N := by
              have h3 := (div_eq_div_iff (pow_pos hp_pos n).ne' (pow_pos hp_pos N).ne').mp h1
              exact (mul_left_cancel₀ hrq h3).symm
            have h3 : p ^ n = p ^ N := by exact_mod_cast h2
            exact Nat.pow_right_injective hp.out.two_le h3
          · rintro rfl; rfl
        by_cases hn : n = N
        · rw [ite_eq_left (hiff.mpr hn), ite_eq_left hn]
        · rw [ite_eq_right (fun h => hn (hiff.mp h)), ite_eq_right hn]
      · intro j _ hj0
        rw [HahnSeries.coeff_single, ite_eq_right]
        intro hEq
        have h1 : (r : ℚ) / (p : ℚ) ^ n =
            ((r : ℚ) * (p : ℚ) ^ k - (j : ℚ) * (c : ℚ) * ((p : ℚ) ^ k - 1)) / (p : ℚ) ^ (N + k) := by
          linarith [hexp_sub j, hEq]
        have hpos_L : (0 : ℚ) < (r : ℚ) / (p : ℚ) ^ n :=
          div_pos (by exact_mod_cast hr_pos) (pow_pos hp_pos n)
        have hpos_num : (0 : ℚ) < (r : ℚ) * (p : ℚ) ^ k - (j : ℚ) * (c : ℚ) * ((p : ℚ) ^ k - 1) := by
          have := (div_pos_iff_of_pos_right (pow_pos hp_pos (N + k))).mp (h1 ▸ hpos_L)
          exact this
        have hjc_lt : j * c * (p ^ k - 1) < r * p ^ k := by
          have h1q : (j : ℚ) * (c : ℚ) * ((p : ℚ) ^ k - 1) < (r : ℚ) * (p : ℚ) ^ k := by linarith
          have hp1k : 1 ≤ p ^ k := Nat.one_le_pow k p hp.out.pos
          have hcast : ((j * c * (p ^ k - 1) : ℕ) : ℚ) < ((r * p ^ k : ℕ) : ℚ) := by
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp1k, Nat.cast_pow, Nat.cast_one,
              Nat.cast_mul, Nat.cast_pow]
            exact h1q
          exact_mod_cast hcast
        let Nj := r * p ^ k - j * c * (p ^ k - 1)
        have hNj_pos : 0 < Nj := by dsimp only [Nj]; omega
        have hNj_eq : (r : ℚ) / (p : ℚ) ^ n = (Nj : ℚ) / (p : ℚ) ^ (N + k) := by
          rw [h1]; dsimp only [Nj]
          rw [Nat.cast_sub hjc_lt.le, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
            Nat.cast_sub (Nat.one_le_pow k p hp.out.pos), Nat.cast_pow, Nat.cast_one]
        have hNj_lt : Nj < r * p ^ k := by
          dsimp only [Nj]
          have hpk1 : 1 ≤ p ^ k - 1 := by
            have := one_lt_pow₀ hp.out.one_lt (by omega : k ≠ 0); omega
          have hpos : 0 < j * c * (p ^ k - 1) := Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hj0) hc_pos) hpk1
          omega
        -- Cross-multiply `r * p^{N+k} = Nj * p^n`:
        have hcross : r * p ^ (N + k) = Nj * p ^ n := by
          have hq := (div_eq_div_iff (pow_pos hp_pos n).ne' (pow_pos hp_pos (N + k)).ne').mp hNj_eq
          exact_mod_cast hq
        have hn_gt_N : N < n := by
          by_contra hle
          have hle' : n ≤ N := not_lt.mp hle
          have hpow : p ^ (N + k) = p ^ n * p ^ (N + k - n) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
          rw [hpow, ← mul_assoc] at hcross
          have h2 := Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos n)
            (by linarith [mul_comm (r * p ^ n) (p ^ (N + k - n)), mul_comm r (p ^ n)] :
              (r * p ^ (N + k - n)) * p ^ n = Nj * p ^ n)
          have hge : p ^ k ≤ p ^ (N + k - n) := Nat.pow_le_pow_right hp.out.pos (by omega)
          have : r * p ^ k ≤ Nj := h2 ▸ Nat.mul_le_mul_left r hge
          omega
        have hn_le : n ≤ N + k := by
          by_contra hgt
          have hpow : p ^ n = p ^ (N + k) * p ^ (n - (N + k)) := by
            rw [← pow_add, Nat.add_sub_cancel' (by omega)]
          rw [hpow, ← mul_assoc] at hcross
          have h2 := Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos (N + k))
            (by linarith [mul_comm (Nj * p ^ (N + k)) (p ^ (n - (N + k))), mul_comm Nj (p ^ (N + k))] :
              r * p ^ (N + k) = (Nj * p ^ (n - (N + k))) * p ^ (N + k))
          exact hr (h2 ▸ dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) Nj)
        let s := N + k - n
        have hs_lt_k : s < k := by dsimp only [s]; omega
        have hNj_rs : Nj = r * p ^ s := by
          have hpow : p ^ (N + k) = p ^ n * p ^ s := by
            dsimp only [s]; rw [← pow_add, Nat.add_sub_cancel' hn_le]
          rw [hpow, ← mul_assoc] at hcross
          exact (Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos n)
            (by linarith [mul_comm (r * p ^ n) (p ^ s), mul_comm r (p ^ n)] :
              (r * p ^ s) * p ^ n = Nj * p ^ n)).symm
        -- Hence `r * (p^k - p^s) = j * c * (p^k - 1)`, and since `p^s ∣ r * (p^k - p^s)` and `p ∤ c, p ∤ (p^k - 1)`:
        have hrel : r * (p ^ k - p ^ s) = j * c * (p ^ k - 1) := by
          have h1 : Nj + j * c * (p ^ k - 1) = r * p ^ k := Nat.sub_add_cancel hjc_lt.le
          rw [hNj_rs] at h1
          have hle_ps : p ^ s ≤ p ^ k := Nat.pow_le_pow_right hp.out.pos hs_lt_k.le
          have h2 : r * p ^ s + r * (p ^ k - p ^ s) = r * p ^ k := by
            rw [← Nat.mul_add, Nat.add_sub_cancel' hle_ps]
          omega
        have hps_dvd_lhs : p ^ s ∣ r * (p ^ k - p ^ s) := by
          have hpow : p ^ k = p ^ s * p ^ (k - s) := by rw [← pow_add, Nat.add_sub_cancel' hs_lt_k.le]
          refine dvd_mul_of_dvd_right ⟨p ^ (k - s) - 1, ?_⟩ r
          rw [Nat.mul_sub_left_distrib, mul_one, ← hpow]
        have hcop_c : Nat.Coprime (p ^ s) c := (hp.out.coprime_iff_not_dvd.mpr hc).pow_left s
        have hcop_pk : Nat.Coprime (p ^ s) (p ^ k - 1) := by
          apply Nat.Coprime.pow_left
          rw [hp.out.coprime_iff_not_dvd]
          intro hdvd
          have hpk : p ∣ p ^ k := dvd_pow_self p (by omega)
          have hsub : p ^ k = (p ^ k - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_pow k p hp.out.pos)).symm
          exact hp.out.not_dvd_one ((Nat.dvd_add_right hdvd).mp (hsub ▸ hpk))
        have hps_dvd_j : p ^ s ∣ j := by
          rw [hrel] at hps_dvd_lhs
          have h1 := hcop_pk.dvd_of_dvd_mul_right hps_dvd_lhs
          exact hcop_c.dvd_of_dvd_mul_right h1
        obtain ⟨j', hj'_eq⟩ := hps_dvd_j
        have hj'_pos : 1 ≤ j' := Nat.pos_of_ne_zero fun h0 => hj0 (by rw [hj'_eq, h0, mul_zero])
        have hcancel : r * (p ^ (k - s) - 1) = j' * c * (p ^ k - 1) := by
          have hpow : p ^ k - p ^ s = p ^ s * (p ^ (k - s) - 1) := by
            rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_cancel' hs_lt_k.le]
          rw [hpow, hj'_eq] at hrel
          exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos s) (by linarith)
        have hle_pk : p ^ (k - s) - 1 ≤ p ^ k - 1 :=
          Nat.sub_le_sub_right (Nat.pow_le_pow_right hp.out.pos (Nat.sub_le k s)) 1
        have hpk1_pos : 1 ≤ p ^ k - 1 := by
          have := one_lt_pow₀ hp.out.one_lt (by omega : k ≠ 0); omega
        have hlt_strict : r * (p ^ (k - s) - 1) < j' * c * (p ^ k - 1) := by
          calc r * (p ^ (k - s) - 1) ≤ r * (p ^ k - 1) := Nat.mul_le_mul_left r hle_pk
            _ < c * (p ^ k - 1) := Nat.mul_lt_mul_of_pos_right hlt_c hpk1_pos
            _ ≤ j' * c * (p ^ k - 1) := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left c hj'_pos)
        omega
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hnot
    rw [Finset.sum_congr rfl fun n _ => hcoeff_cH n] at hsum0
    rw [Finset.sum_eq_single N] at hsum0
    · simp at hsum0
    · intro n _ hne'; rw [ite_eq_right hne']
    · intro hnot; exact absurd (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_right _ _))) hnot
  · -- Case 2: `r > c` -> shifted ray `R₁ = (r - c) * p ^ k + c` survives with exact sum `Q.coeff 1 = -r/c ≠ 0`!
    let R₁ : ℕ := (r - c) * p ^ k + c
    have hR₁_ndvd : ¬ p ∣ R₁ := by
      dsimp only [R₁]; intro hdiv
      have hterm : p ∣ (r - c) * p ^ k := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
      exact hc ((Nat.dvd_add_right hterm).mp hdiv)
    have hR₁_eq_sub : R₁ = r * p ^ k - c * (p ^ k - 1) := by
      dsimp only [R₁]
      have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.out.pos
      have h1 : ((r - c) * p ^ k + c) + c * (p ^ k - 1) = r * p ^ k := by
        calc (r - c) * p ^ k + c + c * (p ^ k - 1)
            = (r - c) * p ^ k + c * (1 + (p ^ k - 1)) := by ring
          _ = (r - c) * p ^ k + c * p ^ k := by rw [add_comm 1, Nat.sub_add_cancel hpk1]
          _ = ((r - c) + c) * p ^ k := by rw [← Nat.add_mul]
          _ = r * p ^ k := by rw [Nat.sub_add_cancel hgt_c.le]
      omega
    have hR₁_gt_r : r < R₁ := by
      dsimp only [R₁]
      have h2pk : 2 ≤ p ^ k := le_trans hp.out.two_le
        (by calc p = p ^ 1 := (pow_one p).symm
              _ ≤ p ^ k := Nat.pow_le_pow_right hp.out.pos hk)
      have h1 : 2 * (r - c) ≤ (r - c) * p ^ k := by
        rw [mul_comm]; exact Nat.mul_le_mul_left (r - c) h2pk
      omega
    have hδ_gt : (1 : ℚ) / (p : ℚ) < (R₁ : ℚ) := by
      have h1 : (1 : ℚ) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; exact_mod_cast hp.out.one_lt
      have h2 : (1 : ℚ) ≤ (R₁ : ℚ) := by exact_mod_cast (by omega : 1 ≤ R₁)
      linarith
    obtain ⟨M₁, hM₁⟩ := htele (R₁ : ℚ) hδ_gt
    have hsum0 := hM₁ (max M₁ (N + k + 1)) (le_max_left _ _)
    have h1_mem : 1 ∈ Finset.range (Q.natDegree + 1) := by
      rw [Finset.mem_range]
      by_contra hle
      have hdeg0 : Q.natDegree = 0 := by omega
      have h0 : Q.coeff 1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hQ1] at h0
      exact mul_ne_zero (neg_ne_zero.mpr hrz) (inv_ne_zero hcz) h0
    have hcoeff_cH : ∀ n : ℕ, cH.coeff (1 - (R₁ : ℚ) / (p : ℚ) ^ n) =
        if n = N + k then -(r : ZMod p) * (c : ZMod p)⁻¹ else 0 := by
      intro n; dsimp only [cH]; rw [HahnSeries.coeff_sum]
      rw [Finset.sum_eq_single 1]
      · rw [hQ1, HahnSeries.coeff_single]
        have hq1_eq : q0 + (1 : ℕ) * qX = 1 - (R₁ : ℚ) / (p : ℚ) ^ (N + k) := by
          have h1 := hexp_sub 1
          have hcast : (R₁ : ℚ) = (r : ℚ) * (p : ℚ) ^ k - (1 : ℕ) * (c : ℚ) * ((p : ℚ) ^ k - 1) := by
            dsimp only [R₁]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hgt_c.le, Nat.cast_pow]; ring
          rw [← hcast] at h1; linarith
        rw [hq1_eq]
        have hiff : (1 - (R₁ : ℚ) / (p : ℚ) ^ n = 1 - (R₁ : ℚ) / (p : ℚ) ^ (N + k)) ↔ n = N + k := by
          constructor
          · intro hEq
            have h1 : (R₁ : ℚ) / (p : ℚ) ^ n = (R₁ : ℚ) / (p : ℚ) ^ (N + k) := by linarith
            have hR1q : (R₁ : ℚ) ≠ 0 := by exact_mod_cast (by omega : R₁ ≠ 0)
            have h2 : (p : ℚ) ^ n = (p : ℚ) ^ (N + k) := by
              have h3 := (div_eq_div_iff (pow_pos hp_pos n).ne' (pow_pos hp_pos (N + k)).ne').mp h1
              exact (mul_left_cancel₀ hR1q h3).symm
            exact Nat.pow_right_injective hp.out.two_le (by exact_mod_cast h2)
          · rintro rfl; rfl
        by_cases hn : n = N + k
        · rw [ite_eq_left (hiff.mpr hn), ite_eq_left hn]
        · rw [ite_eq_right (fun h => hn (hiff.mp h)), ite_eq_right hn]
      · intro j _ hj1
        rw [HahnSeries.coeff_single, ite_eq_right]
        intro hEq
        cases j with
        | zero =>
          rw [Nat.cast_zero, zero_mul, add_zero] at hEq
          have h1 : (r : ℚ) / (p : ℚ) ^ N = (R₁ : ℚ) / (p : ℚ) ^ n := by dsimp only [q0] at hEq; linarith
          exact nat_div_pow_ne_of_lt_ndvd p N n r R₁ hR₁_gt_r hR₁_ndvd h1
        | succ j' =>
          have hj_ge2 : 2 ≤ j' + 1 := by omega
          have h1 : (R₁ : ℚ) / (p : ℚ) ^ n =
              ((r : ℚ) * (p : ℚ) ^ k - ((j' + 1 : ℕ) : ℚ) * (c : ℚ) * ((p : ℚ) ^ k - 1)) /
                (p : ℚ) ^ (N + k) := by linarith [hexp_sub (j' + 1), hEq]
          have hpos_L : (0 : ℚ) < (R₁ : ℚ) / (p : ℚ) ^ n :=
            div_pos (by exact_mod_cast (by omega : 0 < R₁)) (pow_pos hp_pos n)
          have hpos_num : (0 : ℚ) < (r : ℚ) * (p : ℚ) ^ k - ((j' + 1 : ℕ) : ℚ) * (c : ℚ) * ((p : ℚ) ^ k - 1) :=
            (div_pos_iff_of_pos_right (pow_pos hp_pos (N + k))).mp (h1 ▸ hpos_L)
          have hjc_lt : (j' + 1) * c * (p ^ k - 1) < r * p ^ k := by
            have hp1k : 1 ≤ p ^ k := Nat.one_le_pow k p hp.out.pos
            have hcast : (((j' + 1) * c * (p ^ k - 1) : ℕ) : ℚ) < ((r * p ^ k : ℕ) : ℚ) := by
              rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp1k, Nat.cast_pow, Nat.cast_one,
                Nat.cast_mul, Nat.cast_pow]; linarith
            exact_mod_cast hcast
          let Nj := r * p ^ k - (j' + 1) * c * (p ^ k - 1)
          have hNj_pos : 0 < Nj := by dsimp only [Nj]; omega
          have hNj_lt_R1 : Nj < R₁ := by
            rw [hR₁_eq_sub]; dsimp only [Nj]
            have hpk1 : 1 ≤ p ^ k - 1 := by
              have := one_lt_pow₀ hp.out.one_lt (by omega : k ≠ 0); omega
            have hstep : c * (p ^ k - 1) < (j' + 1) * c * (p ^ k - 1) := by
              have h1 : 1 * c < (j' + 1) * c := Nat.mul_lt_mul_of_pos_right (by omega) hc_pos
              rw [one_mul] at h1
              exact Nat.mul_lt_mul_of_pos_right h1 hpk1
            omega
          have hNj_eq : (Nj : ℚ) / (p : ℚ) ^ (N + k) = (R₁ : ℚ) / (p : ℚ) ^ n := by
            rw [h1]; dsimp only [Nj]
            rw [Nat.cast_sub hjc_lt.le, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
              Nat.cast_sub (Nat.one_le_pow k p hp.out.pos), Nat.cast_pow, Nat.cast_one]
          exact nat_div_pow_ne_of_lt_ndvd p (N + k) n Nj R₁ hNj_lt_R1 hR₁_ndvd hNj_eq
      · intro hnot; exact absurd h1_mem hnot
    rw [Finset.sum_congr rfl fun n _ => hcoeff_cH n] at hsum0
    rw [Finset.sum_eq_single (N + k)] at hsum0
    · simp only [↓reduceIte] at hsum0
      exact mul_ne_zero (neg_ne_zero.mpr hrz) (inv_ne_zero hcz) hsum0
    · intro n _ hne'; rw [ite_eq_right hne']
    · intro hnot
      exact absurd (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self (N + k)) (le_max_right _ _))) hnot

/-- Helper: when `r < c` and `c ≤ p ^ k`, `normPsi p c k hc hk` fixes `rayPoleR1 p N r hrN` ON THE NOSE! -/
theorem normPsi_rayPole_eq_self_of_lt (p c k N r : ℕ) [hp : Fact p.Prime]
    (hc : ¬ p ∣ c) (hk : 1 ≤ k) (hrN : r < p ^ N) (hrc : r < c) (hcpk : c ≤ p ^ k) :
    normPsi p c k hc hk (rayPoleR1 p N r hrN) = rayPoleR1 p N r hrN := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  rw [normPsi_rayPole_eq]
  obtain ⟨⟨qv, hqv⟩, _⟩ := nilpotentCthRoot_spec p c hc (psiSurgX_nilpotent p c k N hc hk)
  have hmulX : rayPoleR1 p N r hrN * psiSurgX p c k N hc hk = 0 := by
    unfold rayPoleR1 psiSurgX; rw [monomR1_mul_w12]
    apply monomR1_eq_zero_of_ge_one_w12
    have h1 : (r : ℚ) + 1 ≤ (c : ℚ) := by exact_mod_cast (by omega : r + 1 ≤ c)
    have h2 : (c : ℚ) / (p : ℚ) ^ k ≤ 1 := by rw [div_le_one (pow_pos hp_pos k)]; exact_mod_cast hcpk
    have hnum : (0 : ℚ) ≤ (c : ℚ) * (1 - 1 / (p : ℚ) ^ k) - (r : ℚ) := by
      have heq : (c : ℚ) * (1 - 1 / (p : ℚ) ^ k) = (c : ℚ) - (c : ℚ) / (p : ℚ) ^ k := by ring
      linarith
    have hdiv : 0 ≤ ((c : ℚ) * (1 - 1 / (p : ℚ) ^ k) - (r : ℚ)) / (p : ℚ) ^ N :=
      div_nonneg hnum (pow_pos hp_pos N).le
    have hcomb : 1 - (r : ℚ) / (p : ℚ) ^ N + (c : ℚ) * (1 - 1 / (p : ℚ) ^ k) / (p : ℚ) ^ N =
        1 + ((c : ℚ) * (1 - 1 / (p : ℚ) ^ k) - (r : ℚ)) / (p : ℚ) ^ N := by ring
    linarith
  have hv_step : ∀ m : ℕ, rayPoleR1 p N r hrN * psiSurgInvUnit p c k hc hk N ^ m = rayPoleR1 p N r hrN := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, ih]
      change rayPoleR1 p N r hrN * nilpotentCthRoot p c hc (psiSurgX_nilpotent p c k N hc hk) = _
      rw [hqv, mul_add, mul_one, ← mul_assoc, hmulX, zero_mul, add_zero]
  exact hv_step r

/-- Helper: `InH p y → InH p (normPsi p c k hc hk y)` (every surgical endomorphism preserves splitting!). -/
theorem normPsi_preserves_inH (p c k : ℕ) [Fact p.Prime] (hc : ¬ p ∣ c) (hk : 1 ≤ k)
    {y : R1Quot p} (hy : InH p y) : InH p (normPsi p c k hc hk y) := by
  rw [← inHR1_psiSurgical_iff_inH_normPsi]
  rw [← inHR1_tInvPR1_iff_inH] at hy
  obtain ⟨z, hz⟩ := hy
  refine ⟨psiSurgical p c k hc hk z, ?_⟩
  rw [← map_pow, ← map_pow, ← map_mul, ← map_sub, hz]

/-- **HEADLINE THEOREM 3B-II (Exact Two-Step Descending Multi-Ray Surgery `ψ_{k₂}^{[p,c₂]} ∘ ψ_{k₁}^{[p,c₁]}`):**
For EVERY prime `p ≥ 2`, EVERY `c₁ > c₂` (`p ∤ c₁`, `p ∤ c₂`), `k₁, k₂ ≥ 1` with `c₁ ≤ p ^ k₁`:
1. The composite `Φ := (psiSurgical p c₂ k₂ hc₂ hk₂).comp (psiSurgical p c₁ k₁ hc₁ hk₁)` kills **BOTH**
   ray `c₁` AND ray `c₂` simultaneously!
2. EVERY ray `r < c₁` with `p ∤ r` and `r ≠ c₂` stays **STRICTLY DEAD** under `Φ`! -/
theorem psiSurgical_two_step_descending (p c₁ c₂ k₁ k₂ : ℕ) [hp : Fact p.Prime]
    (hc₁ : ¬ p ∣ c₁) (hc₂ : ¬ p ∣ c₂) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hgt : c₂ < c₁) (hcpk : c₁ ≤ p ^ k₁) :
    let Φ := (psiSurgical p c₂ k₂ hc₂ hk₂).comp (psiSurgical p c₁ k₁ hc₁ hk₁)
    (∀ N (h1 : c₁ < p ^ N), InHR1 p (Φ (tInvPR1 p)) (Φ (rayPoleR1 p N c₁ h1))) ∧
    (∀ N (h2 : c₂ < p ^ N), InHR1 p (Φ (tInvPR1 p)) (Φ (rayPoleR1 p N c₂ h2))) ∧
    (∀ N r (hrN : r < p ^ N), ¬ p ∣ r → r < c₁ → r ≠ c₂ →
      ¬ InHR1 p (Φ (tInvPR1 p)) (Φ (rayPoleR1 p N r hrN))) := by
  dsimp only
  have hp1 : 1 ≤ p := hp.out.one_le
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  let ψ₁ := psiSurgical p c₁ k₁ hc₁ hk₁
  let ψ₂ := psiSurgical p c₂ k₂ hc₂ hk₂
  let Φ := ψ₂.comp ψ₁
  -- Functorial normalization identity: `InHR1 p (Φ (t^{1/p})) (Φ y) ↔ InH p (normPsi₂ (normPsi₁ y))`!
  have hfunc : ∀ y : R1Quot p,
      InHR1 p (Φ (tInvPR1 p)) (Φ y) ↔ InH p (normPsi p c₂ k₂ hc₂ hk₂ (normPsi p c₁ k₁ hc₁ hk₁ y)) := by
    intro y
    have ht1 : tInvPR1 p = monomR1 p (1 / (p : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w12 p 1) := rfl
    have hψ₁_t : ψ₁ (tInvPR1 p) = tInvPR1 p * psiSurgUnit p c₁ k₁ hc₁ hk₁ 1 := by
      dsimp only [ψ₁]; rw [ht1, psiSurgical_inv_pow]; rfl
    have hΦ_t : Φ (tInvPR1 p) = ψ₂ (tInvPR1 p) * ψ₂ (psiSurgUnit p c₁ k₁ hc₁ hk₁ 1) := by
      dsimp only [Φ]; rw [RingHom.comp_apply, hψ₁_t, map_mul]
    have hu1_p : psiSurgUnit p c₁ k₁ hc₁ hk₁ 1 ^ p = psiSurgUnit p c₁ k₁ hc₁ hk₁ 0 :=
      psiSurgUnit_pow_prime p c₁ k₁ hc₁ hk₁ 0
    have hu1_split : psiSurgUnit p c₁ k₁ hc₁ hk₁ 1 ^ (p - 1) * psiSurgUnit p c₁ k₁ hc₁ hk₁ 1 =
        psiSurgUnit p c₁ k₁ hc₁ hk₁ 0 := by rw [← pow_succ, Nat.sub_add_cancel hp1, hu1_p]
    have huv0 : psiSurgUnit p c₁ k₁ hc₁ hk₁ 0 * psiSurgInvUnit p c₁ k₁ hc₁ hk₁ 0 = 1 :=
      psiSurgUnit_mul_invUnit p c₁ k₁ hc₁ hk₁ 0
    have huv1 : psiSurgUnit p c₁ k₁ hc₁ hk₁ 1 * psiSurgInvUnit p c₁ k₁ hc₁ hk₁ 1 = 1 :=
      psiSurgUnit_mul_invUnit p c₁ k₁ hc₁ hk₁ 1
    rw [← inHR1_psiSurgical_iff_inH_normPsi p c₂ k₂ hc₂ hk₂]
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨ψ₂ (psiSurgInvUnit p c₁ k₁ hc₁ hk₁ 1) * z, ?_⟩
      have hmul : ψ₂ (psiSurgUnit p c₁ k₁ hc₁ hk₁ 0) *
          ((ψ₂ (psiSurgInvUnit p c₁ k₁ hc₁ hk₁ 1) * z) ^ p -
            ψ₂ (tInvPR1 p) ^ (p - 1) * (ψ₂ (psiSurgInvUnit p c₁ k₁ hc₁ hk₁ 1) * z)) =
          ψ₂ (ψ₁ y) := by
        have h1 : ψ₂ (psiSurgUnit p c₁ k₁ hc₁ hk₁ 0) * ψ₂ (psiSurgInvUnit p c₁ k₁ hc₁ hk₁ 1) ^ p = 1 := by
          rw [← map_pow, ← map_mul, ← hu1_p, ← mul_pow, huv1, one_pow, map_one]
        have h2 : ψ₂ (psiSurgUnit p c₁ k₁ hc₁ hk₁ 0) * ψ₂ (psiSurgInvUnit p c₁ k₁ hc₁ hk₁ 1) =
            ψ₂ (psiSurgUnit p c₁ k₁ hc₁ hk₁ 1) ^ (p - 1) := by
          rw [← map_mul, ← map_pow]
          congr 1
          calc psiSurgUnit p c₁ k₁ hc₁ hk₁ 0 * psiSurgInvUnit p c₁ k₁ hc₁ hk₁ 1
              = (psiSurgUnit p c₁ k₁ hc₁ hk₁ 1 ^ (p - 1) * psiSurgUnit p c₁ k₁ hc₁ hk₁ 1) *
                  psiSurgInvUnit p c₁ k₁ hc₁ hk₁ 1 := by rw [hu1_split]
            _ = psiSurgUnit p c₁ k₁ hc₁ hk₁ 1 ^ (p - 1) *
                  (psiSurgUnit p c₁ k₁ hc₁ hk₁ 1 * psiSurgInvUnit p c₁ k₁ hc₁ hk₁ 1) := by ring
            _ = psiSurgUnit p c₁ k₁ hc₁ hk₁ 1 ^ (p - 1) := by rw [huv1, mul_one]
        rw [mul_sub, mul_pow]
        calc ψ₂ (psiSurgUnit p c₁ k₁ hc₁ hk₁ 0) * (ψ₂ (psiSurgInvUnit p c₁ k₁ hc₁ hk₁ 1) ^ p * z ^ p) -
              ψ₂ (psiSurgUnit p c₁ k₁ hc₁ hk₁ 0) * (ψ₂ (tInvPR1 p) ^ (p - 1) * (ψ₂ (psiSurgInvUnit p c₁ k₁ hc₁ hk₁ 1) * z))
            = (ψ₂ (psiSurgUnit p c₁ k₁ hc₁ hk₁ 0) * ψ₂ (psiSurgInvUnit p c₁ k₁ hc₁ hk₁ 1) ^ p) * z ^ p -
              (ψ₂ (tInvPR1 p) ^ (p - 1) * (ψ₂ (psiSurgUnit p c₁ k₁ hc₁ hk₁ 0) * ψ₂ (psiSurgInvUnit p c₁ k₁ hc₁ hk₁ 1))) * z := by ring
          _ = z ^ p - (Φ (tInvPR1 p)) ^ (p - 1) * z := by rw [h1, one_mul, h2, hΦ_t, mul_pow]
          _ = Φ y := hz
      have h3 := congrArg (ψ₂ (psiSurgInvUnit p c₁ k₁ hc₁ hk₁ 0) * ·) hmul
      unfold normPsi; rw [map_mul]
      calc (ψ₂ (psiSurgInvUnit p c₁ k₁ hc₁ hk₁ 1) * z) ^ p -
            ψ₂ (tInvPR1 p) ^ (p - 1) * (ψ₂ (psiSurgInvUnit p c₁ k₁ hc₁ hk₁ 1) * z)
          = ψ₂ (psiSurgUnit p c₁ k₁ hc₁ hk₁ 0 * psiSurgInvUnit p c₁ k₁ hc₁ hk₁ 0) *
              ((ψ₂ (psiSurgInvUnit p c₁ k₁ hc₁ hk₁ 1) * z) ^ p -
                ψ₂ (tInvPR1 p) ^ (p - 1) * (ψ₂ (psiSurgInvUnit p c₁ k₁ hc₁ hk₁ 1) * z)) := by
              rw [huv0, map_one, one_mul]
        _ = ψ₂ (psiSurgInvUnit p c₁ k₁ hc₁ hk₁ 0) * (ψ₂ (psiSurgUnit p c₁ k₁ hc₁ hk₁ 0) *
              ((ψ₂ (psiSurgInvUnit p c₁ k₁ hc₁ hk₁ 1) * z) ^ p -
                ψ₂ (tInvPR1 p) ^ (p - 1) * (ψ₂ (psiSurgInvUnit p c₁ k₁ hc₁ hk₁ 1) * z))) := by rw [map_mul]; ring
        _ = ψ₂ (psiSurgInvUnit p c₁ k₁ hc₁ hk₁ 0) * ψ₂ (ψ₁ y) := h3
    · rintro ⟨w, hw⟩
      refine ⟨ψ₂ (psiSurgUnit p c₁ k₁ hc₁ hk₁ 1) * w, ?_⟩
      rw [hΦ_t, mul_pow, mul_pow, ← map_pow, hu1_p]
      have hsplit2 : ψ₂ (psiSurgUnit p c₁ k₁ hc₁ hk₁ 1) ^ (p - 1) * ψ₂ (psiSurgUnit p c₁ k₁ hc₁ hk₁ 1) =
          ψ₂ (psiSurgUnit p c₁ k₁ hc₁ hk₁ 0) := by rw [← map_pow, ← map_mul, hu1_split]
      calc ψ₂ (psiSurgUnit p c₁ k₁ hc₁ hk₁ 0) * w ^ p -
            ψ₂ (tInvPR1 p) ^ (p - 1) * ψ₂ (psiSurgUnit p c₁ k₁ hc₁ hk₁ 1) ^ (p - 1) *
              (ψ₂ (psiSurgUnit p c₁ k₁ hc₁ hk₁ 1) * w)
          = ψ₂ (psiSurgUnit p c₁ k₁ hc₁ hk₁ 0) * w ^ p -
            ψ₂ (tInvPR1 p) ^ (p - 1) *
              (ψ₂ (psiSurgUnit p c₁ k₁ hc₁ hk₁ 1) ^ (p - 1) * ψ₂ (psiSurgUnit p c₁ k₁ hc₁ hk₁ 1)) * w := by ring
        _ = ψ₂ (psiSurgUnit p c₁ k₁ hc₁ hk₁ 0) * (w ^ p - ψ₂ (tInvPR1 p) ^ (p - 1) * w) := by rw [hsplit2]; ring
        _ = ψ₂ (psiSurgUnit p c₁ k₁ hc₁ hk₁ 0) * ψ₂ (psiSurgInvUnit p c₁ k₁ hc₁ hk₁ 0 * ψ₁ y) := by rw [hw]; rfl
        _ = ψ₂ ((psiSurgUnit p c₁ k₁ hc₁ hk₁ 0 * psiSurgInvUnit p c₁ k₁ hc₁ hk₁ 0) * ψ₁ y) := by
            rw [← map_mul, mul_assoc]
        _ = Φ y := by rw [huv0, one_mul]; rfl
  refine ⟨fun N h1 => ?_, fun N h2 => ?_, fun N r hrN hr hrc1 hne2 => ?_⟩
  · rw [hfunc]
    exact normPsi_preserves_inH p c₂ k₂ hc₂ hk₂
      ((inHR1_psiSurgical_iff_inH_normPsi p c₁ k₁ hc₁ hk₁ _).mp (psiSurgical_kills_ray_c p c₁ k₁ N hc₁ hk₁ h1).2)
  · rw [hfunc, normPsi_rayPole_eq_self_of_lt p c₁ k₁ N c₂ hc₁ hk₁ h2 hgt hcpk]
    exact (inHR1_psiSurgical_iff_inH_normPsi p c₂ k₂ hc₂ hk₂ _).mp (psiSurgical_kills_ray_c p c₂ k₂ N hc₂ hk₂ h2).2
  · rw [hfunc, normPsi_rayPole_eq_self_of_lt p c₁ k₁ N r hc₁ hk₁ hrN hrc1 hcpk,
      ← inHR1_psiSurgical_iff_inH_normPsi p c₂ k₂ hc₂ hk₂]
    exact psiSurgical_preserves_other_ray p c₂ k₂ N r hc₂ hk₂ hrN hr hne2

/-! ### Part 3C: General Perfected Surgical Direct-Limit Towers `RTower p seq ↪_∃ R1Ultra p` (`R_c(p)`, `R_S(p)`, `RMaxAS p`, `RLinearSubAPF`) -/

/-- Transition iterate `rTowerIter p seq kseq hseq hkseq m d : R1Quot p →+* R1Quot p` composing
`d` consecutive surgical ray-killers starting at stage `m`. -/
def rTowerIter (p : ℕ) [Fact p.Prime] (seq kseq : ℕ → ℕ)
    (hseq : ∀ n, ¬ p ∣ seq n) (hkseq : ∀ n, 1 ≤ kseq n) (m : ℕ) : ℕ → (R1Quot p →+* R1Quot p)
  | 0 => RingHom.id (R1Quot p)
  | d + 1 => (psiSurgical p (seq (m + d)) (kseq (m + d)) (hseq (m + d)) (hkseq (m + d))).comp
      (rTowerIter p seq kseq hseq hkseq m d)

theorem rTowerIter_zero (p : ℕ) [Fact p.Prime] (seq kseq : ℕ → ℕ)
    (hseq : ∀ n, ¬ p ∣ seq n) (hkseq : ∀ n, 1 ≤ kseq n) (m : ℕ) (x : R1Quot p) :
    rTowerIter p seq kseq hseq hkseq m 0 x = x := rfl

theorem rTowerIter_succ (p : ℕ) [Fact p.Prime] (seq kseq : ℕ → ℕ)
    (hseq : ∀ n, ¬ p ∣ seq n) (hkseq : ∀ n, 1 ≤ kseq n) (m d : ℕ) (x : R1Quot p) :
    rTowerIter p seq kseq hseq hkseq m (d + 1) x =
      psiSurgical p (seq (m + d)) (kseq (m + d)) (hseq (m + d)) (hkseq (m + d))
        (rTowerIter p seq kseq hseq hkseq m d x) := rfl

theorem rTowerIter_add (p : ℕ) [Fact p.Prime] (seq kseq : ℕ → ℕ)
    (hseq : ∀ n, ¬ p ∣ seq n) (hkseq : ∀ n, 1 ≤ kseq n) (m d₁ d₂ : ℕ) (x : R1Quot p) :
    rTowerIter p seq kseq hseq hkseq (m + d₁) d₂ (rTowerIter p seq kseq hseq hkseq m d₁ x) =
      rTowerIter p seq kseq hseq hkseq m (d₁ + d₂) x := by
  induction d₂ with
  | zero => rfl
  | succ d₂ ih =>
    rw [rTowerIter_succ, ih, show m + d₁ + d₂ = m + (d₁ + d₂) by omega]
    rfl

theorem rTowerIter_injective (p : ℕ) [Fact p.Prime] (seq kseq : ℕ → ℕ)
    (hseq : ∀ n, ¬ p ∣ seq n) (hkseq : ∀ n, 1 ≤ kseq n) (m d : ℕ) :
    Function.Injective (rTowerIter p seq kseq hseq hkseq m d) := by
  induction d with
  | zero => exact Function.injective_id
  | succ d ih => exact (psiSurgical_injective p _ _ _ _).comp ih

/-- Direct-limit equivalence relation for the general surgical tower `RTower p seq kseq`. -/
def RTowerRel (p : ℕ) [Fact p.Prime] (seq kseq : ℕ → ℕ)
    (hseq : ∀ n, ¬ p ∣ seq n) (hkseq : ∀ n, 1 ≤ kseq n) (a b : ℕ × R1Quot p) : Prop :=
  ∃ k : ℕ, a.1 ≤ k ∧ b.1 ≤ k ∧
    rTowerIter p seq kseq hseq hkseq a.1 (k - a.1) a.2 =
    rTowerIter p seq kseq hseq hkseq b.1 (k - b.1) b.2

private theorem rTowerRel_refl (p : ℕ) [Fact p.Prime] (seq kseq : ℕ → ℕ)
    (hseq : ∀ n, ¬ p ∣ seq n) (hkseq : ∀ n, 1 ≤ kseq n) (a : ℕ × R1Quot p) :
    RTowerRel p seq kseq hseq hkseq a a := ⟨a.1, le_rfl, le_rfl, rfl⟩

private theorem rTowerRel_symm (p : ℕ) [Fact p.Prime] (seq kseq : ℕ → ℕ)
    (hseq : ∀ n, ¬ p ∣ seq n) (hkseq : ∀ n, 1 ≤ kseq n) {a b : ℕ × R1Quot p}
    (h : RTowerRel p seq kseq hseq hkseq a b) : RTowerRel p seq kseq hseq hkseq b a := by
  rcases h with ⟨k, ha, hb, heq⟩; exact ⟨k, hb, ha, heq.symm⟩

private theorem rTowerIter_fuse (p : ℕ) [Fact p.Prime] (seq kseq : ℕ → ℕ)
    (hseq : ∀ n, ¬ p ∣ seq n) (hkseq : ∀ n, 1 ≤ kseq n) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (x : R1Quot p) :
    rTowerIter p seq kseq hseq hkseq b (c - b) (rTowerIter p seq kseq hseq hkseq a (b - a) x) =
      rTowerIter p seq kseq hseq hkseq a (c - a) x := by
  obtain ⟨d₁, rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨d₂, rfl⟩ := Nat.exists_eq_add_of_le hbc
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, show a + d₁ + d₂ - a = d₁ + d₂ by omega]
  exact rTowerIter_add p seq kseq hseq hkseq a d₁ d₂ x

private theorem rTowerRel_trans (p : ℕ) [Fact p.Prime] (seq kseq : ℕ → ℕ)
    (hseq : ∀ n, ¬ p ∣ seq n) (hkseq : ∀ n, 1 ≤ kseq n) {a b c : ℕ × R1Quot p}
    (hab : RTowerRel p seq kseq hseq hkseq a b) (hbc : RTowerRel p seq kseq hseq hkseq b c) :
    RTowerRel p seq kseq hseq hkseq a c := by
  rcases hab with ⟨k₁, ha1, hb1, h1⟩
  rcases hbc with ⟨k₂, hb2, hc2, h2⟩
  let K := max k₁ k₂
  have hK1 : k₁ ≤ K := le_max_left _ _
  have hK2 : k₂ ≤ K := le_max_right _ _
  refine ⟨K, le_trans ha1 hK1, le_trans hc2 hK2, ?_⟩
  rw [← rTowerIter_fuse p seq kseq hseq hkseq ha1 hK1, h1,
    rTowerIter_fuse p seq kseq hseq hkseq hb1 hK1,
    ← rTowerIter_fuse p seq kseq hseq hkseq hb2 hK2, h2,
    rTowerIter_fuse p seq kseq hseq hkseq hc2 hK2]

def rTowerSetoid (p : ℕ) [Fact p.Prime] (seq kseq : ℕ → ℕ)
    (hseq : ∀ n, ¬ p ∣ seq n) (hkseq : ∀ n, 1 ≤ kseq n) : Setoid (ℕ × R1Quot p) where
  r := RTowerRel p seq kseq hseq hkseq
  iseqv := ⟨rTowerRel_refl p seq kseq hseq hkseq,
            rTowerRel_symm p seq kseq hseq hkseq,
            rTowerRel_trans p seq kseq hseq hkseq⟩

/-- **General Perfected Surgical Tower Ring `RTower p seq kseq := varinjlim (R1Quot p →_{ψ_{k_n}^{[p, seq n]}} R1Quot p)`:**
Simultaneously subsumes `RCrit p`, every single-ray tower `R_c(p)`, every arbitrary ray-subset tower
`R_S(p)`, the maximal Artin–Schreier closure `RMaxAS p` (`𝒪_{L^{AS}}/(t)`), and linear sub-APF towers! -/
def RTower (p : ℕ) [Fact p.Prime] (seq kseq : ℕ → ℕ)
    (hseq : ∀ n, ¬ p ∣ seq n) (hkseq : ∀ n, 1 ≤ kseq n) : Type :=
  Quotient (rTowerSetoid p seq kseq hseq hkseq)

def mkRTower (p : ℕ) [Fact p.Prime] (seq kseq : ℕ → ℕ)
    (hseq : ∀ n, ¬ p ∣ seq n) (hkseq : ∀ n, 1 ≤ kseq n) (n : ℕ) (x : R1Quot p) :
    RTower p seq kseq hseq hkseq :=
  Quotient.mk (rTowerSetoid p seq kseq hseq hkseq) (n, x)

theorem mkRTower_eq_iff (p : ℕ) [Fact p.Prime] (seq kseq : ℕ → ℕ)
    (hseq : ∀ n, ¬ p ∣ seq n) (hkseq : ∀ n, 1 ≤ kseq n) (n m : ℕ) (x y : R1Quot p) :
    mkRTower p seq kseq hseq hkseq n x = mkRTower p seq kseq hseq hkseq m y ↔
      ∃ k : ℕ, n ≤ k ∧ m ≤ k ∧
        rTowerIter p seq kseq hseq hkseq n (k - n) x =
        rTowerIter p seq kseq hseq hkseq m (k - m) y :=
  Quotient.eq (r := rTowerSetoid p seq kseq hseq hkseq)

theorem mkRTower_lift_ge (p : ℕ) [Fact p.Prime] (seq kseq : ℕ → ℕ)
    (hseq : ∀ n, ¬ p ∣ seq n) (hkseq : ∀ n, 1 ≤ kseq n) {n m : ℕ} (h : n ≤ m) (x : R1Quot p) :
    mkRTower p seq kseq hseq hkseq n x =
      mkRTower p seq kseq hseq hkseq m (rTowerIter p seq kseq hseq hkseq n (m - n) x) := by
  rw [mkRTower_eq_iff]; exact ⟨m, h, le_rfl, by simp [rTowerIter_zero]⟩

instance (p : ℕ) [Fact p.Prime] (seq kseq : ℕ → ℕ)
    (hseq : ∀ n, ¬ p ∣ seq n) (hkseq : ∀ n, 1 ≤ kseq n) : Zero (RTower p seq kseq hseq hkseq) :=
  ⟨mkRTower p seq kseq hseq hkseq 0 0⟩

instance (p : ℕ) [Fact p.Prime] (seq kseq : ℕ → ℕ)
    (hseq : ∀ n, ¬ p ∣ seq n) (hkseq : ∀ n, 1 ≤ kseq n) : One (RTower p seq kseq hseq hkseq) :=
  ⟨mkRTower p seq kseq hseq hkseq 0 1⟩

instance (p : ℕ) [Fact p.Prime] (seq kseq : ℕ → ℕ)
    (hseq : ∀ n, ¬ p ∣ seq n) (hkseq : ∀ n, 1 ≤ kseq n) : Add (RTower p seq kseq hseq hkseq) where
  add := Quotient.lift₂ (fun a b => mkRTower p seq kseq hseq hkseq (max a.1 b.1)
    (rTowerIter p seq kseq hseq hkseq a.1 (max a.1 b.1 - a.1) a.2 +
     rTowerIter p seq kseq hseq hkseq b.1 (max a.1 b.1 - b.1) b.2)) (by
    intro a₁ b₁ a₂ b₂ ⟨k₁, ha1, ha2, h1⟩ ⟨k₂, hb1, hb2, h2⟩
    rw [mkRTower_eq_iff]
    let K := max (max k₁ k₂) (max (max a₁.1 b₁.1) (max a₂.1 b₂.1))
    have hK_ab1 : max a₁.1 b₁.1 ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
    have hK_ab2 : max a₂.1 b₂.1 ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
    have hK_k1 : k₁ ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
    have hK_k2 : k₂ ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
    refine ⟨K, hK_ab1, hK_ab2, ?_⟩
    rw [map_add, map_add,
      rTowerIter_fuse p seq kseq hseq hkseq (le_max_left _ _) hK_ab1,
      rTowerIter_fuse p seq kseq hseq hkseq (le_max_right _ _) hK_ab1,
      rTowerIter_fuse p seq kseq hseq hkseq (le_max_left _ _) hK_ab2,
      rTowerIter_fuse p seq kseq hseq hkseq (le_max_right _ _) hK_ab2]
    rw [← rTowerIter_fuse p seq kseq hseq hkseq ha1 hK_k1, h1,
      rTowerIter_fuse p seq kseq hseq hkseq ha2 hK_k1,
      ← rTowerIter_fuse p seq kseq hseq hkseq hb1 hK_k2, h2,
      rTowerIter_fuse p seq kseq hseq hkseq hb2 hK_k2])

instance (p : ℕ) [Fact p.Prime] (seq kseq : ℕ → ℕ)
    (hseq : ∀ n, ¬ p ∣ seq n) (hkseq : ∀ n, 1 ≤ kseq n) : Mul (RTower p seq kseq hseq hkseq) where
  mul := Quotient.lift₂ (fun a b => mkRTower p seq kseq hseq hkseq (max a.1 b.1)
    (rTowerIter p seq kseq hseq hkseq a.1 (max a.1 b.1 - a.1) a.2 *
     rTowerIter p seq kseq hseq hkseq b.1 (max a.1 b.1 - b.1) b.2)) (by
    intro a₁ b₁ a₂ b₂ ⟨k₁, ha1, ha2, h1⟩ ⟨k₂, hb1, hb2, h2⟩
    rw [mkRTower_eq_iff]
    let K := max (max k₁ k₂) (max (max a₁.1 b₁.1) (max a₂.1 b₂.1))
    have hK_ab1 : max a₁.1 b₁.1 ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
    have hK_ab2 : max a₂.1 b₂.1 ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
    have hK_k1 : k₁ ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
    have hK_k2 : k₂ ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
    refine ⟨K, hK_ab1, hK_ab2, ?_⟩
    rw [map_mul, map_mul,
      rTowerIter_fuse p seq kseq hseq hkseq (le_max_left _ _) hK_ab1,
      rTowerIter_fuse p seq kseq hseq hkseq (le_max_right _ _) hK_ab1,
      rTowerIter_fuse p seq kseq hseq hkseq (le_max_left _ _) hK_ab2,
      rTowerIter_fuse p seq kseq hseq hkseq (le_max_right _ _) hK_ab2]
    rw [← rTowerIter_fuse p seq kseq hseq hkseq ha1 hK_k1, h1,
      rTowerIter_fuse p seq kseq hseq hkseq ha2 hK_k1,
      ← rTowerIter_fuse p seq kseq hseq hkseq hb1 hK_k2, h2,
      rTowerIter_fuse p seq kseq hseq hkseq hb2 hK_k2])

instance (p : ℕ) [Fact p.Prime] (seq kseq : ℕ → ℕ)
    (hseq : ∀ n, ¬ p ∣ seq n) (hkseq : ∀ n, 1 ≤ kseq n) : Neg (RTower p seq kseq hseq hkseq) where
  neg := Quotient.lift (fun a => mkRTower p seq kseq hseq hkseq a.1 (-a.2)) (by
    intro a₁ a₂ ⟨k, h1, h2, heq⟩
    rw [mkRTower_eq_iff]; exact ⟨k, h1, h2, by rw [map_neg, map_neg, heq]⟩)

private theorem mkRTower_add_same (p : ℕ) [Fact p.Prime] (seq kseq : ℕ → ℕ)
    (hseq : ∀ n, ¬ p ∣ seq n) (hkseq : ∀ n, 1 ≤ kseq n) (n : ℕ) (x y : R1Quot p) :
    mkRTower p seq kseq hseq hkseq n x + mkRTower p seq kseq hseq hkseq n y =
      mkRTower p seq kseq hseq hkseq n (x + y) := by
  change mkRTower p seq kseq hseq hkseq (max n n) _ = _
  rw [mkRTower_eq_iff]; refine ⟨n, by omega, le_rfl, ?_⟩
  simp [max_self, rTowerIter_zero]

private theorem mkRTower_mul_same (p : ℕ) [Fact p.Prime] (seq kseq : ℕ → ℕ)
    (hseq : ∀ n, ¬ p ∣ seq n) (hkseq : ∀ n, 1 ≤ kseq n) (n : ℕ) (x y : R1Quot p) :
    mkRTower p seq kseq hseq hkseq n x * mkRTower p seq kseq hseq hkseq n y =
      mkRTower p seq kseq hseq hkseq n (x * y) := by
  change mkRTower p seq kseq hseq hkseq (max n n) _ = _
  rw [mkRTower_eq_iff]; refine ⟨n, by omega, le_rfl, ?_⟩
  simp [max_self, rTowerIter_zero]

private theorem mkRTower_zero_eq (p : ℕ) [Fact p.Prime] (seq kseq : ℕ → ℕ)
    (hseq : ∀ n, ¬ p ∣ seq n) (hkseq : ∀ n, 1 ≤ kseq n) (n : ℕ) :
    mkRTower p seq kseq hseq hkseq n 0 = 0 := by
  change mkRTower p seq kseq hseq hkseq n 0 = mkRTower p seq kseq hseq hkseq 0 0
  rw [mkRTower_eq_iff]; exact ⟨n, le_rfl, Nat.zero_le n, by simp⟩

private theorem mkRTower_one_eq (p : ℕ) [Fact p.Prime] (seq kseq : ℕ → ℕ)
    (hseq : ∀ n, ¬ p ∣ seq n) (hkseq : ∀ n, 1 ≤ kseq n) (n : ℕ) :
    mkRTower p seq kseq hseq hkseq n 1 = 1 := by
  change mkRTower p seq kseq hseq hkseq n 1 = mkRTower p seq kseq hseq hkseq 0 1
  rw [mkRTower_eq_iff]; exact ⟨n, le_rfl, Nat.zero_le n, by simp⟩

private theorem rTower_common_two (p : ℕ) [Fact p.Prime] (seq kseq : ℕ → ℕ)
    (hseq : ∀ n, ¬ p ∣ seq n) (hkseq : ∀ n, 1 ≤ kseq n)
    (a b : RTower p seq kseq hseq hkseq) :
    ∃ (n : ℕ) (x y : R1Quot p),
      a = mkRTower p seq kseq hseq hkseq n x ∧ b = mkRTower p seq kseq hseq hkseq n y := by
  obtain ⟨⟨n₁, x₁⟩, rfl⟩ := Quotient.exists_rep a
  obtain ⟨⟨n₂, x₂⟩, rfl⟩ := Quotient.exists_rep b
  exact ⟨max n₁ n₂,
    rTowerIter p seq kseq hseq hkseq n₁ (max n₁ n₂ - n₁) x₁,
    rTowerIter p seq kseq hseq hkseq n₂ (max n₁ n₂ - n₂) x₂,
    mkRTower_lift_ge p seq kseq hseq hkseq (le_max_left _ _) x₁,
    mkRTower_lift_ge p seq kseq hseq hkseq (le_max_right _ _) x₂⟩

private theorem rTower_common_three (p : ℕ) [Fact p.Prime] (seq kseq : ℕ → ℕ)
    (hseq : ∀ n, ¬ p ∣ seq n) (hkseq : ∀ n, 1 ≤ kseq n)
    (a b c : RTower p seq kseq hseq hkseq) :
    ∃ (n : ℕ) (x y z : R1Quot p),
      a = mkRTower p seq kseq hseq hkseq n x ∧
      b = mkRTower p seq kseq hseq hkseq n y ∧
      c = mkRTower p seq kseq hseq hkseq n z := by
  obtain ⟨⟨n₁, x₁⟩, rfl⟩ := Quotient.exists_rep a
  obtain ⟨⟨n₂, x₂⟩, rfl⟩ := Quotient.exists_rep b
  obtain ⟨⟨n₃, x₃⟩, rfl⟩ := Quotient.exists_rep c
  let N := max (max n₁ n₂) n₃
  exact ⟨N,
    rTowerIter p seq kseq hseq hkseq n₁ (N - n₁) x₁,
    rTowerIter p seq kseq hseq hkseq n₂ (N - n₂) x₂,
    rTowerIter p seq kseq hseq hkseq n₃ (N - n₃) x₃,
    mkRTower_lift_ge p seq kseq hseq hkseq (le_trans (le_max_left _ _) (le_max_left _ _)) x₁,
    mkRTower_lift_ge p seq kseq hseq hkseq (le_trans (le_max_right _ _) (le_max_left _ _)) x₂,
    mkRTower_lift_ge p seq kseq hseq hkseq (le_max_right _ _) x₃⟩

instance (p : ℕ) [Fact p.Prime] (seq kseq : ℕ → ℕ)
    (hseq : ∀ n, ¬ p ∣ seq n) (hkseq : ∀ n, 1 ≤ kseq n) : CommRing (RTower p seq kseq hseq hkseq) where
  add_assoc a b c := by
    rcases rTower_common_three p seq kseq hseq hkseq a b c with ⟨n, x, y, z, rfl, rfl, rfl⟩
    simp only [mkRTower_add_same, add_assoc]
  zero_add a := by
    obtain ⟨⟨n, x⟩, rfl⟩ := Quotient.exists_rep a
    change 0 + mkRTower p seq kseq hseq hkseq n x = mkRTower p seq kseq hseq hkseq n x
    rw [← mkRTower_zero_eq p seq kseq hseq hkseq n, mkRTower_add_same, zero_add]
  add_zero a := by
    obtain ⟨⟨n, x⟩, rfl⟩ := Quotient.exists_rep a
    change mkRTower p seq kseq hseq hkseq n x + 0 = mkRTower p seq kseq hseq hkseq n x
    rw [← mkRTower_zero_eq p seq kseq hseq hkseq n, mkRTower_add_same, add_zero]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by
    obtain ⟨⟨n, x⟩, rfl⟩ := Quotient.exists_rep a
    change mkRTower p seq kseq hseq hkseq n (-x) + mkRTower p seq kseq hseq hkseq n x = 0
    rw [mkRTower_add_same, neg_add_cancel, mkRTower_zero_eq]
  add_comm a b := by
    rcases rTower_common_two p seq kseq hseq hkseq a b with ⟨n, x, y, rfl, rfl⟩
    simp only [mkRTower_add_same, add_comm]
  mul_assoc a b c := by
    rcases rTower_common_three p seq kseq hseq hkseq a b c with ⟨n, x, y, z, rfl, rfl, rfl⟩
    simp only [mkRTower_mul_same, mul_assoc]
  one_mul a := by
    obtain ⟨⟨n, x⟩, rfl⟩ := Quotient.exists_rep a
    change 1 * mkRTower p seq kseq hseq hkseq n x = mkRTower p seq kseq hseq hkseq n x
    rw [← mkRTower_one_eq p seq kseq hseq hkseq n, mkRTower_mul_same, one_mul]
  mul_one a := by
    obtain ⟨⟨n, x⟩, rfl⟩ := Quotient.exists_rep a
    change mkRTower p seq kseq hseq hkseq n x * 1 = mkRTower p seq kseq hseq hkseq n x
    rw [← mkRTower_one_eq p seq kseq hseq hkseq n, mkRTower_mul_same, mul_one]
  zero_mul a := by
    obtain ⟨⟨n, x⟩, rfl⟩ := Quotient.exists_rep a
    change 0 * mkRTower p seq kseq hseq hkseq n x = 0
    rw [← mkRTower_zero_eq p seq kseq hseq hkseq n, mkRTower_mul_same, zero_mul]
  mul_zero a := by
    obtain ⟨⟨n, x⟩, rfl⟩ := Quotient.exists_rep a
    change mkRTower p seq kseq hseq hkseq n x * 0 = 0
    rw [← mkRTower_zero_eq p seq kseq hseq hkseq n, mkRTower_mul_same, mul_zero]
  mul_comm a b := by
    rcases rTower_common_two p seq kseq hseq hkseq a b with ⟨n, x, y, rfl, rfl⟩
    simp only [mkRTower_mul_same, mul_comm]
  left_distrib a b c := by
    rcases rTower_common_three p seq kseq hseq hkseq a b c with ⟨n, x, y, z, rfl, rfl, rfl⟩
    simp only [mkRTower_add_same, mkRTower_mul_same, left_distrib]
  right_distrib a b c := by
    rcases rTower_common_three p seq kseq hseq hkseq a b c with ⟨n, x, y, z, rfl, rfl, rfl⟩
    simp only [mkRTower_add_same, mkRTower_mul_same, right_distrib]

/-- Stage-`n` canonical embedding `toRTower p seq kseq hseq hkseq n : R1Quot p →+* RTower p seq kseq hseq hkseq`. -/
def toRTower (p : ℕ) [Fact p.Prime] (seq kseq : ℕ → ℕ)
    (hseq : ∀ n, ¬ p ∣ seq n) (hkseq : ∀ n, 1 ≤ kseq n) (n : ℕ) :
    R1Quot p →+* RTower p seq kseq hseq hkseq where
  toFun := mkRTower p seq kseq hseq hkseq n
  map_one' := mkRTower_one_eq p seq kseq hseq hkseq n
  map_mul' := fun x y => (mkRTower_mul_same p seq kseq hseq hkseq n x y).symm
  map_zero' := mkRTower_zero_eq p seq kseq hseq hkseq n
  map_add' := fun x y => (mkRTower_add_same p seq kseq hseq hkseq n x y).symm

theorem toRTower_injective (p : ℕ) [Fact p.Prime] (seq kseq : ℕ → ℕ)
    (hseq : ∀ n, ¬ p ∣ seq n) (hkseq : ∀ n, 1 ≤ kseq n) (n : ℕ) :
    Function.Injective (toRTower p seq kseq hseq hkseq n) := by
  intro x y hxy
  rcases (mkRTower_eq_iff p seq kseq hseq hkseq n n x y).mp hxy with ⟨k, _, _, heq⟩
  exact rTowerIter_injective p seq kseq hseq hkseq n (k - n) heq

/-- **HEADLINE THEOREM 3C-I (Canonical Ultrapower Embedding `rTowerToUltra : RTower p seq kseq ↪_∃ R1Ultra p`):**
EVERY surgical tower `RTower p seq kseq` embeds injectively AND existentially-closedly into `R1Ultra p`! -/
def rTowerToUltra (p : ℕ) [Fact p.Prime] (seq kseq : ℕ → ℕ)
    (hseq : ∀ n, ¬ p ∣ seq n) (hkseq : ∀ n, 1 ≤ kseq n) :
    RTower p seq kseq hseq hkseq →+* R1Ultra p where
  toFun := Quotient.lift (fun a => (fun k => if a.1 ≤ k then
      rTowerIter p seq kseq hseq hkseq a.1 (k - a.1) a.2 else 0 : R1Ultra p)) (by
    intro a b ⟨k₀, ha, hb, heq⟩
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [eventually_ge_omegaUltra k₀] with k hk
    have hak : a.1 ≤ k := le_trans ha hk
    have hbk : b.1 ≤ k := le_trans hb hk
    simp only [hak, hbk, ite_true]
    rw [← rTowerIter_fuse p seq kseq hseq hkseq ha hk, heq,
      rTowerIter_fuse p seq kseq hseq hkseq hb hk])
  map_one' := by
    apply Filter.Germ.coe_eq.mpr; filter_upwards [eventually_ge_omegaUltra 0] with k _; simp
  map_mul' a b := by
    rcases rTower_common_two p seq kseq hseq hkseq a b with ⟨n, x, y, rfl, rfl⟩
    rw [mkRTower_mul_same]
    apply Filter.Germ.coe_eq.mpr; filter_upwards [eventually_ge_omegaUltra n] with k hk
    simp [hk, map_mul]
  map_zero' := by
    apply Filter.Germ.coe_eq.mpr; filter_upwards [eventually_ge_omegaUltra 0] with k _; simp
  map_add' a b := by
    rcases rTower_common_two p seq kseq hseq hkseq a b with ⟨n, x, y, rfl, rfl⟩
    rw [mkRTower_add_same]
    apply Filter.Germ.coe_eq.mpr; filter_upwards [eventually_ge_omegaUltra n] with k hk
    simp [hk, map_add]

theorem rTowerToUltra_injective (p : ℕ) [Fact p.Prime] (seq kseq : ℕ → ℕ)
    (hseq : ∀ n, ¬ p ∣ seq n) (hkseq : ∀ n, 1 ≤ kseq n) :
    Function.Injective (rTowerToUltra p seq kseq hseq hkseq) := by
  intro a b hab
  rcases rTower_common_two p seq kseq hseq hkseq a b with ⟨n, x, y, rfl, rfl⟩
  have hEv : ∀ᶠ k in (omegaUltra : Filter ℕ),
      (if n ≤ k then rTowerIter p seq kseq hseq hkseq n (k - n) x else 0) =
      (if n ≤ k then rTowerIter p seq kseq hseq hkseq n (k - n) y else 0) :=
    Filter.Germ.coe_eq.mp hab
  rcases (hEv.and (eventually_ge_omegaUltra n)).exists with ⟨k, heq, hk⟩
  simp only [hk, ite_true] at heq
  rw [rTowerIter_injective p seq kseq hseq hkseq n (k - n) heq]

theorem rTowerToUltra_existentially_closed (p : ℕ) [Fact p.Prime] (seq kseq : ℕ → ℕ)
    (hseq : ∀ n, ¬ p ∣ seq n) (hkseq : ∀ n, 1 ≤ kseq n) {m d : ℕ}
    (Q : ∀ (R : Type) [CommRing R], (Fin m → R) → (Fin d → R) → Prop)
    (hPres : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S),
      Function.Injective f → ∀ (u : Fin m → R) (v : Fin d → R),
      Q R u v ↔ Q S (f ∘ u) (f ∘ v))
    (hLos : ∀ (u : ℕ → Fin m → R1Quot p) (v : ℕ → Fin d → R1Quot p),
      Q (R1Ultra p) (fun i => (fun k => u k i : R1Ultra p)) (fun j => (fun k => v k j : R1Ultra p)) →
      ∀ᶠ k in (omegaUltra : Filter ℕ), Q (R1Quot p) (u k) (v k))
    (a : Fin m → RTower p seq kseq hseq hkseq) :
    (∃ b : Fin d → R1Ultra p, Q (R1Ultra p) (rTowerToUltra p seq kseq hseq hkseq ∘ a) b) ↔
    (∃ b : Fin d → RTower p seq kseq hseq hkseq, Q (RTower p seq kseq hseq hkseq) a b) := by
  constructor
  · rintro ⟨b, hb⟩
    have hstage : ∀ i : Fin m, ∃ n : ℕ, ∃ x : R1Quot p, toRTower p seq kseq hseq hkseq n x = a i := by
      intro i; obtain ⟨⟨n, x⟩, hx⟩ := Quotient.exists_rep (a i); exact ⟨n, x, hx⟩
    choose n x hx using hstage
    let N := Finset.univ.sup n
    let u₀ : Fin m → R1Quot p := fun i => rTowerIter p seq kseq hseq hkseq (n i) (N - n i) (x i)
    have hau : a = toRTower p seq kseq hseq hkseq N ∘ u₀ := by
      funext i; dsimp only [Function.comp_apply, u₀]
      rw [← hx i]; exact mkRTower_lift_ge p seq kseq hseq hkseq (Finset.le_sup (Finset.mem_univ i)) (x i)
    have hrep : ∀ j : Fin d, ∃ g : ℕ → R1Quot p, (g : R1Ultra p) = b j :=
      fun j => Quotient.exists_rep (b j)
    choose g hg using hrep
    let uSeq : ℕ → Fin m → R1Quot p := fun k i =>
      if N ≤ k then rTowerIter p seq kseq hseq hkseq N (k - N) (u₀ i) else 0
    have ha_seq : rTowerToUltra p seq kseq hseq hkseq ∘ a = fun i => (fun k => uSeq k i : R1Ultra p) := by
      funext i; rw [hau]; rfl
    have hb_seq : b = fun j => (fun k => g j k : R1Ultra p) := by funext j; exact (hg j).symm
    rw [ha_seq, hb_seq] at hb
    have hEv := (hLos uSeq (fun k j => g j k) hb).and (eventually_ge_omegaUltra N)
    rcases hEv.exists with ⟨k, hQk, hkN⟩
    have hu_eq : uSeq k = rTowerIter p seq kseq hseq hkseq N (k - N) ∘ u₀ := by
      funext i; simp [uSeq, hkN]
    rw [hu_eq] at hQk
    refine ⟨toRTower p seq kseq hseq hkseq k ∘ (fun j => g j k), ?_⟩
    have ha_k : a = toRTower p seq kseq hseq hkseq k ∘ (rTowerIter p seq kseq hseq hkseq N (k - N) ∘ u₀) := by
      funext i; rw [hau]; exact mkRTower_lift_ge p seq kseq hseq hkseq hkN (u₀ i)
    rw [ha_k]
    exact (hPres (toRTower p seq kseq hseq hkseq k) (toRTower_injective p seq kseq hseq hkseq k) _ _).mp hQk
  · rintro ⟨b, hb⟩
    exact ⟨rTowerToUltra p seq kseq hseq hkseq ∘ b,
      (hPres (rTowerToUltra p seq kseq hseq hkseq) (rTowerToUltra_injective p seq kseq hseq hkseq) a b).mp hb⟩

/-- Surjective enumeration of all prime-to-`p` positive integers, hitting EVERY `c` (`¬ p ∣ c`) at
infinitely many stages `n : ℕ` via Cantor pairing `Nat.unpair`. -/
def allPrimeToPRays (p : ℕ) (n : ℕ) : ℕ :=
  let k := (Nat.unpair n).1
  p * (k / (p - 1)) + (k % (p - 1)) + 1

theorem allPrimeToPRays_ndvd (p n : ℕ) [hp : Fact p.Prime] : ¬ p ∣ allPrimeToPRays p n := by
  unfold allPrimeToPRays
  intro hdiv
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have hlt : (Nat.unpair n).1 % (p - 1) < p - 1 := Nat.mod_lt _ hp1
  have hr_pos : 1 ≤ (Nat.unpair n).1 % (p - 1) + 1 := Nat.succ_pos _
  have hr_lt : (Nat.unpair n).1 % (p - 1) + 1 < p := by omega
  have hterm : p ∣ p * ((Nat.unpair n).1 / (p - 1)) := dvd_mul_right p _
  have h1 : p ∣ (Nat.unpair n).1 % (p - 1) + 1 := by
    rw [add_assoc] at hdiv; exact (Nat.dvd_add_right hterm).mp hdiv
  exact absurd (Nat.le_of_dvd hr_pos h1) (by omega)

theorem allPrimeToPRays_surj_inf (p c s : ℕ) [hp : Fact p.Prime] (hc : ¬ p ∣ c) :
    ∃ n ≥ s, allPrimeToPRays p n = c := by
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have hmod_ne : c % p ≠ 0 := fun h0 => hc (Nat.dvd_of_mod_eq_zero h0)
  have hmod_lt : c % p < p := Nat.mod_lt c hp.out.pos
  have hmod_pos : 1 ≤ c % p := Nat.pos_of_ne_zero hmod_ne
  let k := (c / p) * (p - 1) + (c % p - 1)
  refine ⟨Nat.pair k s, Nat.right_le_pair k s, ?_⟩
  unfold allPrimeToPRays
  rw [Nat.unpair_pair]
  have hlt : c % p - 1 < p - 1 := by omega
  have hdiv_k : k / (p - 1) = c / p := by
    dsimp only [k]
    rw [mul_comm (c / p), Nat.mul_add_div hp1, Nat.div_eq_of_lt hlt, add_zero]
  have hmod_k : k % (p - 1) = c % p - 1 := by
    dsimp only [k]
    rw [mul_comm (c / p), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  dsimp only
  rw [hdiv_k, hmod_k, add_assoc, Nat.sub_add_cancel hmod_pos, Nat.div_add_mod]

/-- **Single-Ray Tower `R_c(p)`:** iterated surgical tower killing ray `c` (`p ∤ c`) at every stage. -/
abbrev RCayTower (p c : ℕ) [Fact p.Prime] (hc : ¬ p ∣ c) : Type :=
  RTower p (fun _ => c) (fun _ => 1) (fun _ => hc) (fun _ => le_rfl)

/-- **Arbitrary Ray-Subset Tower `R_S(p)`:** given any enumerated prime-to-`p` ray set `enum : ℕ → ℕ`,
visits every `enum j` infinitely often via `Nat.unpair`. -/
abbrev RSubsetTower (p : ℕ) [Fact p.Prime] (enum : ℕ → ℕ) (henum : ∀ j, ¬ p ∣ enum j) : Type :=
  RTower p (fun n => enum (Nat.unpair n).1) (fun _ => 1) (fun n => henum (Nat.unpair n).1) (fun _ => le_rfl)

/-- **Maximal Artin–Schreier Closure Ring `RMaxAS p` (`𝒪_{L^{AS}}/(t)`):**
kills EVERY prime-to-`p` ray `c` (`¬ p ∣ c`) at infinitely many stages AND embeds injectively and
existentially-closedly into `R1Ultra p`! -/
abbrev RMaxAS (p : ℕ) [Fact p.Prime] : Type :=
  RTower p (allPrimeToPRays p) (fun _ => 1) (fun n => allPrimeToPRays_ndvd p n) (fun _ => le_rfl)

private theorem two_not_dvd_odd (k : ℕ) : ¬ 2 ∣ (2 * k + 1) := by omega

/-- **Linear Sub-APF Tower `RLinearSubAPF` (`c_k = 2k + 1` at `p = 2`):**
kills odd ray `2k + 1` at stage `k` (from `#246`) AND embeds injectively and existentially-closedly into `R1Ultra 2`! -/
abbrev RLinearSubAPF : Type :=
  RTower 2 (fun k => 2 * k + 1) (fun _ => 1) two_not_dvd_odd (fun _ => le_rfl)

/-- **HEADLINE THEOREM 3C-II (Surgical Tower Splitting & Existential Embedding into `R1Ultra p`):**
1. In `RCayTower p c hc` (`R_c(p)`), EVERY ray-`c` pole splits at EVERY stage `s`, and `R_c(p) ↪_∃ R1Ultra p`.
2. In `RSubsetTower p enum henum` (`R_S(p)`), EVERY ray `enum j` splits at infinitely many stages, and `R_S(p) ↪_∃ R1Ultra p`.
3. In `RMaxAS p` (`𝒪_{L^{AS}}/(t)`), EVERY prime-to-`p` ray `c` (`¬ p ∣ c`) splits at infinitely many stages,
   and `RMaxAS p ↪_∃ R1Ultra p`!
4. In `RLinearSubAPF` (`c_k = 2k + 1` at `p = 2`), odd ray `2k + 1` splits at stage `k`, and `RLinearSubAPF ↪_∃ R1Ultra 2`! -/
theorem RCayTower_kills_ray_c_and_embeds_R1Ultra (p c : ℕ) [hp : Fact p.Prime] (hc : ¬ p ∣ c) :
    (∀ (s N : ℕ) (hcN : c < p ^ N),
      ∃ z : RCayTower p c hc,
        z ^ p - (toRTower p (fun _ => c) (fun _ => 1) (fun _ => hc) (fun _ => le_rfl) s (tInvPR1 p)) ^ (p - 1) * z =
        toRTower p (fun _ => c) (fun _ => 1) (fun _ => hc) (fun _ => le_rfl) s (rayPoleR1 p N c hcN)) ∧
    Function.Injective (rTowerToUltra p (fun _ => c) (fun _ => 1) (fun _ => hc) (fun _ => le_rfl)) := by
  refine ⟨fun s N hcN => ?_, rTowerToUltra_injective p _ _ _ _⟩
  obtain ⟨z, hz⟩ := (psiSurgical_kills_ray_c p c 1 N hc le_rfl hcN).2
  refine ⟨toRTower p (fun _ => c) (fun _ => 1) (fun _ => hc) (fun _ => le_rfl) (s + 1) z, ?_⟩
  have hstep : ∀ x : R1Quot p,
      toRTower p (fun _ => c) (fun _ => 1) (fun _ => hc) (fun _ => le_rfl) s x =
      toRTower p (fun _ => c) (fun _ => 1) (fun _ => hc) (fun _ => le_rfl) (s + 1)
        (psiSurgical p c 1 hc le_rfl x) := fun x => by
    have h := mkRTower_lift_ge p (fun _ => c) (fun _ => 1) (fun _ => hc) (fun _ => le_rfl) (Nat.le_succ s) x
    simpa [toRTower, Nat.add_sub_cancel_left, rTowerIter_succ, rTowerIter_zero] using h
  rw [hstep (tInvPR1 p), hstep (rayPoleR1 p N c hcN), ← map_pow, ← map_pow, ← map_mul, ← map_sub, hz]

theorem RSubsetTower_kills_subset_and_embeds_R1Ultra (p : ℕ) [hp : Fact p.Prime]
    (enum : ℕ → ℕ) (henum : ∀ j, ¬ p ∣ enum j) :
    (∀ (j s₀ N : ℕ) (hN : enum j < p ^ N), ∃ n ≥ s₀,
      ∃ z : RSubsetTower p enum henum,
        z ^ p - (toRTower p (fun k => enum (Nat.unpair k).1) (fun _ => 1)
          (fun k => henum (Nat.unpair k).1) (fun _ => le_rfl) n (tInvPR1 p)) ^ (p - 1) * z =
        toRTower p (fun k => enum (Nat.unpair k).1) (fun _ => 1)
          (fun k => henum (Nat.unpair k).1) (fun _ => le_rfl) n (rayPoleR1 p N (enum j) hN)) ∧
    Function.Injective (rTowerToUltra p (fun k => enum (Nat.unpair k).1) (fun _ => 1)
      (fun k => henum (Nat.unpair k).1) (fun _ => le_rfl)) := by
  refine ⟨fun j s₀ N hN => ?_, rTowerToUltra_injective p _ _ _ _⟩
  let n := Nat.pair j s₀
  have hns : s₀ ≤ n := Nat.right_le_pair j s₀
  have hunp : (Nat.unpair n).1 = j := by dsimp only [n]; rw [Nat.unpair_pair]
  have hN' : enum (Nat.unpair n).1 < p ^ N := by rwa [hunp]
  obtain ⟨z, hz⟩ := (psiSurgical_kills_ray_c p (enum (Nat.unpair n).1) 1 N (henum _) le_rfl hN').2
  refine ⟨n, hns, toRTower p (fun k => enum (Nat.unpair k).1) (fun _ => 1)
    (fun k => henum (Nat.unpair k).1) (fun _ => le_rfl) (n + 1) z, ?_⟩
  have hstep : ∀ x : R1Quot p,
      toRTower p (fun k => enum (Nat.unpair k).1) (fun _ => 1)
        (fun k => henum (Nat.unpair k).1) (fun _ => le_rfl) n x =
      toRTower p (fun k => enum (Nat.unpair k).1) (fun _ => 1)
        (fun k => henum (Nat.unpair k).1) (fun _ => le_rfl) (n + 1)
        (psiSurgical p (enum (Nat.unpair n).1) 1 (henum _) le_rfl x) := fun x => by
    have h := mkRTower_lift_ge p (fun k => enum (Nat.unpair k).1) (fun _ => 1)
      (fun k => henum (Nat.unpair k).1) (fun _ => le_rfl) (Nat.le_succ n) x
    simpa [toRTower, Nat.add_sub_cancel_left, rTowerIter_succ, rTowerIter_zero] using h
  have hpole : rayPoleR1 p N (enum j) hN = rayPoleR1 p N (enum (Nat.unpair n).1) hN' := by
    unfold rayPoleR1 monomR1; rw [mkR1_eq_iff, hunp]; exact truncEq_refl _
  rw [hpole, hstep (tInvPR1 p), hstep (rayPoleR1 p N _ hN'), ← map_pow, ← map_pow, ← map_mul, ← map_sub, hz]

theorem RMaxAS_splits_all_rays_inf_stages_and_embeds_R1Ultra (p : ℕ) [hp : Fact p.Prime] :
    (∀ (c s₀ N : ℕ) (_ : ¬ p ∣ c) (hcN : c < p ^ N), ∃ n ≥ s₀,
      ∃ z : RMaxAS p,
        z ^ p - (toRTower p (allPrimeToPRays p) (fun _ => 1) (fun k => allPrimeToPRays_ndvd p k) (fun _ => le_rfl) n
          (tInvPR1 p)) ^ (p - 1) * z =
        toRTower p (allPrimeToPRays p) (fun _ => 1) (fun k => allPrimeToPRays_ndvd p k) (fun _ => le_rfl) n
          (rayPoleR1 p N c hcN)) ∧
    Function.Injective (rTowerToUltra p (allPrimeToPRays p) (fun _ => 1) (fun k => allPrimeToPRays_ndvd p k) (fun _ => le_rfl)) := by
  refine ⟨fun c s₀ N hc hcN => ?_, rTowerToUltra_injective p _ _ _ _⟩
  obtain ⟨n, hns, hnc⟩ := allPrimeToPRays_surj_inf p c s₀ hc
  have hcN' : allPrimeToPRays p n < p ^ N := by rwa [hnc]
  obtain ⟨z, hz⟩ := (psiSurgical_kills_ray_c p (allPrimeToPRays p n) 1 N (allPrimeToPRays_ndvd p n) le_rfl hcN').2
  refine ⟨n, hns, toRTower p (allPrimeToPRays p) (fun _ => 1) (fun k => allPrimeToPRays_ndvd p k) (fun _ => le_rfl) (n + 1) z, ?_⟩
  have hstep : ∀ x : R1Quot p,
      toRTower p (allPrimeToPRays p) (fun _ => 1) (fun k => allPrimeToPRays_ndvd p k) (fun _ => le_rfl) n x =
      toRTower p (allPrimeToPRays p) (fun _ => 1) (fun k => allPrimeToPRays_ndvd p k) (fun _ => le_rfl) (n + 1)
        (psiSurgical p (allPrimeToPRays p n) 1 (allPrimeToPRays_ndvd p n) le_rfl x) := fun x => by
    have h := mkRTower_lift_ge p (allPrimeToPRays p) (fun _ => 1) (fun k => allPrimeToPRays_ndvd p k) (fun _ => le_rfl) (Nat.le_succ n) x
    simpa [toRTower, Nat.add_sub_cancel_left, rTowerIter_succ, rTowerIter_zero] using h
  have hpole : rayPoleR1 p N c hcN = rayPoleR1 p N (allPrimeToPRays p n) hcN' := by
    unfold rayPoleR1 monomR1; rw [mkR1_eq_iff, hnc]; exact truncEq_refl _
  rw [hpole, hstep (tInvPR1 p), hstep (rayPoleR1 p N _ hcN'), ← map_pow, ← map_pow, ← map_mul, ← map_sub, hz]

theorem RLinearSubAPF_kills_odd_rays_and_embeds_R1Ultra :
    (∀ (k N : ℕ) (hN : 2 * k + 1 < 2 ^ N),
      ∃ z : RLinearSubAPF,
        z ^ 2 - toRTower 2 (fun k => 2 * k + 1) (fun _ => 1) two_not_dvd_odd (fun _ => le_rfl) k
          (tInvPR1 2) * z =
        toRTower 2 (fun k => 2 * k + 1) (fun _ => 1) two_not_dvd_odd (fun _ => le_rfl) k
          (rayPoleR1 2 N (2 * k + 1) hN)) ∧
    Function.Injective (rTowerToUltra 2 (fun k => 2 * k + 1) (fun _ => 1)
      two_not_dvd_odd (fun _ => le_rfl)) := by
  refine ⟨fun k N hN => ?_, rTowerToUltra_injective 2 _ _ _ _⟩
  obtain ⟨z, hz⟩ := (psiSurgical_kills_ray_c 2 (2 * k + 1) 1 N (two_not_dvd_odd k) le_rfl hN).2
  refine ⟨toRTower 2 (fun k => 2 * k + 1) (fun _ => 1) two_not_dvd_odd (fun _ => le_rfl) (k + 1) z, ?_⟩
  have hstep : ∀ x : R1Quot 2,
      toRTower 2 (fun k => 2 * k + 1) (fun _ => 1) two_not_dvd_odd (fun _ => le_rfl) k x =
      toRTower 2 (fun k => 2 * k + 1) (fun _ => 1) two_not_dvd_odd (fun _ => le_rfl) (k + 1)
        (psiSurgical 2 (2 * k + 1) 1 (two_not_dvd_odd k) le_rfl x) := fun x => by
    have h := mkRTower_lift_ge 2 (fun k => 2 * k + 1) (fun _ => 1) two_not_dvd_odd (fun _ => le_rfl) (Nat.le_succ k) x
    simpa [toRTower, Nat.add_sub_cancel_left, rTowerIter_succ, rTowerIter_zero] using h
  rw [hstep (tInvPR1 2), hstep (rayPoleR1 2 N (2 * k + 1) hN)]
  have hpow1 : (psiSurgical 2 (2 * k + 1) 1 (two_not_dvd_odd k) le_rfl (tInvPR1 2)) ^ (2 - 1) =
      psiSurgical 2 (2 * k + 1) 1 (two_not_dvd_odd k) le_rfl (tInvPR1 2) := pow_one _
  rw [hpow1] at hz
  rw [← map_pow, ← map_mul, ← map_sub, hz]

/-! ### Part 3D: All-Prime Unified `psiUnified p m` & Concrete Surgical `C_4`/`D_4`/`S_3` Splitters in `R1Quot 2` -/

private theorem prime_not_dvd_pred {p : ℕ} [hp : Fact p.Prime] : ¬ p ∣ (p - 1) := by
  intro hdvd
  have hp1 : 1 ≤ p := hp.out.one_le
  have hsub : p = (p - 1) + 1 := (Nat.sub_add_cancel hp1).symm
  exact hp.out.not_dvd_one ((Nat.dvd_add_right hdvd).mp (hsub ▸ dvd_refl p))

private theorem psiUnifiedExp_pos (p m N : ℕ) [hp : Fact p.Prime] (hm : 2 ≤ m) :
    (0 : ℚ) < (1 - 1 / (p : ℚ) ^ (m - 1)) / (p : ℚ) ^ N := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  have h1_lt : (1 : ℚ) < (p : ℚ) ^ (m - 1) :=
    one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) (by omega)
  have hsub : (0 : ℚ) < 1 - 1 / (p : ℚ) ^ (m - 1) := by
    have : 1 / (p : ℚ) ^ (m - 1) < 1 := by rw [div_lt_one (pow_pos hp_pos _)]; exact h1_lt
    linarith
  exact div_pos hsub (pow_pos hp_pos N)

private theorem psiUnifiedExp_zinvp (p m N : ℕ) [Fact p.Prime] :
    IsZInvP p ((1 - 1 / (p : ℚ) ^ (m - 1)) / (p : ℚ) ^ N) :=
  isZInvP_div_pow_p (isZInvP_sub (isZInvP_one p) (isZInvP_inv_pow_w12 p (m - 1))) N

/-- Perturbation monomial `X_N = t^{(1 - 1/p^{m-1})/p^N} ∈ R1Quot p` of `ψ_m^{(p)}`. -/
def psiUnifiedX (p m N : ℕ) [hp : Fact p.Prime] (hm : 2 ≤ m) : R1Quot p :=
  monomR1 p ((1 - 1 / (p : ℚ) ^ (m - 1)) / (p : ℚ) ^ N)
    (psiUnifiedExp_pos p m N hm).le (psiUnifiedExp_zinvp p m N)

private theorem psiUnifiedX_nilpotent (p m N : ℕ) [hp : Fact p.Prime] (hm : 2 ≤ m) :
    ∃ M : ℕ, psiUnifiedX p m N hm ^ M = 0 := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  have h2_le : (2 : ℚ) ≤ (p : ℚ) ^ (m - 1) := by
    have h1 : 2 ≤ p ^ (m - 1) := le_trans hp.out.two_le
      (by calc p = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ (m - 1) := Nat.pow_le_pow_right hp.out.pos (by omega))
    exact_mod_cast h1
  have hhalf : (1 : ℚ) / 2 ≤ 1 - 1 / (p : ℚ) ^ (m - 1) := by
    have : 1 / (p : ℚ) ^ (m - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2_le
    linarith
  refine ⟨2 * p ^ N, ?_⟩
  unfold psiUnifiedX; rw [monomR1_pow_w12]
  apply monomR1_eq_zero_of_ge_one_w12
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  have hmul : (2 : ℚ) * (p : ℚ) ^ N * ((1 - 1 / (p : ℚ) ^ (m - 1)) / (p : ℚ) ^ N) =
      2 * (1 - 1 / (p : ℚ) ^ (m - 1)) := by field_simp [(pow_pos hp_pos N).ne']
  rw [hmul]; linarith

private theorem psiUnifiedX_pow_prime (p m N : ℕ) [hp : Fact p.Prime] (hm : 2 ≤ m) :
    psiUnifiedX p m (N + 1) hm ^ p = psiUnifiedX p m N hm := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  unfold psiUnifiedX; rw [monomR1_pow_w12]; unfold monomR1; rw [mkR1_eq_iff]
  have heq : (p : ℚ) * ((1 - 1 / (p : ℚ) ^ (m - 1)) / (p : ℚ) ^ (N + 1)) =
      (1 - 1 / (p : ℚ) ^ (m - 1)) / (p : ℚ) ^ N := by
    rw [pow_succ]; field_simp [hp_pos.ne', (pow_pos hp_pos N).ne']
  rw [heq]; exact truncEq_refl _

/-- Unique `(p-1)`-th root `v_N = (1 - t^{(1 - 1/p^{m-1})/p^N})^{1/(p-1)} ∈ R1Quot p`. -/
def psiUnifiedUnit (p m : ℕ) [Fact p.Prime] (hm : 2 ≤ m) (N : ℕ) : R1Quot p :=
  let _ : CharP (R1Quot p) p := R1Quot_charP p
  nilpotentCthRoot p (p - 1) prime_not_dvd_pred (psiUnifiedX_nilpotent p m N hm)

/-- Generator `psiUnifiedGen p m hm N = t^{1/p^N} * (1 - X_N)^{1/(p-1)}` of `ψ_m^{(p)}`. -/
def psiUnifiedGen (p m : ℕ) [Fact p.Prime] (hm : 2 ≤ m) (N : ℕ) : R1Quot p :=
  monomR1 p (1 / (p : ℚ) ^ N) (by positivity) (isZInvP_inv_pow_w12 p N) *
    psiUnifiedUnit p m hm N

private theorem psiUnifiedGen_zero (p m : ℕ) [Fact p.Prime] (hm : 2 ≤ m) :
    psiUnifiedGen p m hm 0 = 0 := by
  unfold psiUnifiedGen; rw [monomR1_eq_zero_of_ge_one_w12 p _ _ (by simp), zero_mul]

private theorem psiUnifiedGen_pow_prime (p m : ℕ) [Fact p.Prime] (hm : 2 ≤ m) (N : ℕ) :
    psiUnifiedGen p m hm (N + 1) ^ p = psiUnifiedGen p m hm N := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  unfold psiUnifiedGen
  rw [mul_pow, monomR1_inv_pow_succ_pow_w12]
  congr 1
  exact nilpotentCthRoot_pow_prime p (p - 1) prime_not_dvd_pred
    (psiUnifiedX_nilpotent p m N hm) (psiUnifiedX_nilpotent p m (N + 1) hm)
    (psiUnifiedX_pow_prime p m N hm)

/-- **ALL-PRIME UNIFIED ENDOMORPHISM `ψ_m^{(p)} : R1Quot p →+* R1Quot p` (`m ≥ 2`):**
Sends `t^{1/p^N} ↦ t^{1/p^N} * (1 - t^{(1 - 1/p^{m-1})/p^N})^{1/(p-1)}`, mapping `t^{(p-1)/p}`
directly to the canonical depth-`p^{v_p(m-1)}` test element `b_m = t^{(p-1)/p} - t^{1 - 1/p^m}`! -/
def psiUnified (p m : ℕ) [Fact p.Prime] (hm : 2 ≤ m) : R1Quot p →+* R1Quot p :=
  mkR1Endo p (psiUnifiedGen p m hm) (psiUnifiedGen_zero p m hm) (psiUnifiedGen_pow_prime p m hm)

theorem psiUnified_inv_pow (p m : ℕ) [Fact p.Prime] (hm : 2 ≤ m) (N : ℕ) :
    psiUnified p m hm (monomR1 p (1 / (p : ℚ) ^ N) (by positivity) (isZInvP_inv_pow_w12 p N)) =
      psiUnifiedGen p m hm N :=
  mkR1Endo_inv_pow p _ _ _ N

/-- Verified computable `𝔽_2[x]/(x^{2^M})` evaluator (`x = t^{1/2^M}`) for exact kernel-checked witnesses
(uses pure kernel `decide`). -/
private def evalExps2 (M : ℕ) (L : List ℕ) : R1Quot 2 :=
  (L.map fun e => monomR1 2 (1 / (2 : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w12 2 M) ^ e).sum

private def listMulMod (N : ℕ) (A B : List ℕ) : List ℕ :=
  A.flatMap fun a => B.filterMap fun b => if a + b < N then some (a + b) else none

private def listSqMod (N : ℕ) (A : List ℕ) : List ℕ :=
  A.filterMap fun a => if 2 * a < N then some (2 * a) else none

private def listParity (L : List ℕ) (i : ℕ) : Bool :=
  (L.count i) % 2 == 1

private def listEqMod (N : ℕ) (A B : List ℕ) : Bool :=
  (List.range N).all fun i => listParity A i == listParity B i

private theorem evalExps2_nil (M : ℕ) : evalExps2 M [] = 0 := rfl

private theorem evalExps2_cons (M : ℕ) (a : ℕ) (L : List ℕ) :
    evalExps2 M (a :: L) =
      monomR1 2 (1 / (2 : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w12 2 M) ^ a + evalExps2 M L := rfl

private theorem evalExps2_append (M : ℕ) (A B : List ℕ) :
    evalExps2 M (A ++ B) = evalExps2 M A + evalExps2 M B := by
  unfold evalExps2; rw [List.map_append, List.sum_append]

private theorem evalExps2_pow_zero_of_ge (M e : ℕ) (he : 2 ^ M ≤ e) :
    monomR1 2 (1 / (2 : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w12 2 M) ^ e = 0 := by
  rw [monomR1_pow_w12]
  apply monomR1_eq_zero_of_ge_one_w12
  have h1 : (2 : ℚ) ^ M ≤ (e : ℚ) := by exact_mod_cast he
  have h2 : (0 : ℚ) < (2 : ℚ) ^ M := by positivity
  rw [show (e : ℚ) * (1 / (2 : ℚ) ^ M) = (e : ℚ) / (2 : ℚ) ^ M by ring, one_le_div h2]
  exact h1

private theorem evalExps2_listSqMod (M : ℕ) (A : List ℕ) :
    evalExps2 M (listSqMod (2 ^ M) A) = (evalExps2 M A) ^ 2 := by
  have _ : CharP (R1Quot 2) 2 := R1Quot_charP 2
  induction A with
  | nil => simp [listSqMod, evalExps2]
  | cons a t ih =>
    unfold listSqMod
    rw [List.filterMap_cons, evalExps2_cons, add_pow_char]
    by_cases hlt : 2 * a < 2 ^ M
    · simp only [hlt, ↓reduceIte]
      change monomR1 2 (1 / (2 : ℚ) ^ M) _ _ ^ (2 * a) + evalExps2 M (listSqMod (2 ^ M) t) = _
      rw [ih, mul_comm 2 a, pow_mul]
    · simp only [hlt, ↓reduceIte]
      change evalExps2 M (listSqMod (2 ^ M) t) = _
      rw [ih, ← pow_mul, mul_comm a 2, evalExps2_pow_zero_of_ge M (2 * a) (not_lt.mp hlt), zero_add]

private theorem evalExps2_listMulMod (M : ℕ) (A B : List ℕ) :
    evalExps2 M (listMulMod (2 ^ M) A B) = evalExps2 M A * evalExps2 M B := by
  have hsingle : ∀ a : ℕ, evalExps2 M (B.filterMap fun b => if a + b < 2 ^ M then some (a + b) else none) =
      monomR1 2 (1 / (2 : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w12 2 M) ^ a * evalExps2 M B := by
    intro a; induction B with
    | nil => simp [evalExps2]
    | cons b t ih =>
      rw [List.filterMap_cons, evalExps2_cons, mul_add]
      by_cases hlt : a + b < 2 ^ M
      · simp only [hlt, ↓reduceIte, evalExps2_cons, ih, pow_add]
      · simp only [hlt, ↓reduceIte, ih]
        rw [← pow_add, evalExps2_pow_zero_of_ge M (a + b) (not_lt.mp hlt), zero_add]
  induction A with
  | nil => simp [listMulMod, evalExps2]
  | cons a t ih =>
    unfold listMulMod
    rw [List.flatMap_cons, evalExps2_append, hsingle a, evalExps2_cons, add_mul]
    exact congrArg (monomR1 2 (1 / (2 : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w12 2 M) ^ a * evalExps2 M B + ·) ih

private theorem evalExps2_eq_of_listEqMod (M : ℕ) (A B : List ℕ)
    (h : listEqMod (2 ^ M) A B = true) : evalExps2 M A = evalExps2 M B := by
  classical
  have h2_pos : (0 : ℚ) < (2 : ℚ) ^ M := by positivity
  have hcoeff : ∀ (L : List ℕ) (q : ℚ) (hq1 : q < 1),
      r1Coeff 2 q hq1 (evalExps2 M L) =
        if hq : ∃ i : ℕ, i < 2 ^ M ∧ q = (i : ℚ) / (2 : ℚ) ^ M then
          ((L.count (Classical.choose hq) : ℕ) : ZMod 2)
        else 0 := by
    intro L q hq1
    induction L with
    | nil =>
      rw [evalExps2_nil, r1Coeff_zero]
      split_ifs <;> simp
    | cons a t ih =>
      rw [evalExps2_cons, r1Coeff_add, ih]
      have hterm : r1Coeff 2 q hq1 (monomR1 2 (1 / (2 : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w12 2 M) ^ a) =
          if q = (a : ℚ) / (2 : ℚ) ^ M then 1 else 0 := by
        rw [monomR1_pow_w12]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single]
        rw [show (a : ℚ) * (1 / (2 : ℚ) ^ M) = (a : ℚ) / (2 : ℚ) ^ M by ring]
        split_ifs <;> rfl
      rw [hterm]
      by_cases hq : ∃ i : ℕ, i < 2 ^ M ∧ q = (i : ℚ) / (2 : ℚ) ^ M
      · rw [dite_eq_left hq, dite_eq_left hq]
        set i : ℕ := Classical.choose hq
        have hi_eq : q = (i : ℚ) / (2 : ℚ) ^ M := (Classical.choose_spec hq).2
        rw [List.count_cons]
        by_cases hia : a = i
        · subst hia
          simp [hi_eq, add_comm]
        · have hne_q : q ≠ (a : ℚ) / (2 : ℚ) ^ M := by
            intro heq; rw [hi_eq] at heq
            have h1 : (i : ℚ) = (a : ℚ) := (div_left_inj₀ h2_pos.ne').mp heq
            exact hia (by exact_mod_cast h1.symm)
          simp [hne_q, hia]
      · rw [dite_eq_right hq, dite_eq_right hq]
        have hne_q : q ≠ (a : ℚ) / (2 : ℚ) ^ M := by
          intro heq
          have ha_lt : a < 2 ^ M := by
            have : (a : ℚ) < (2 : ℚ) ^ M := by rwa [← div_lt_one h2_pos, ← heq]
            exact_mod_cast this
          exact hq ⟨a, ha_lt, heq⟩
        rw [ite_eq_right hne_q, add_zero]
  apply r1Quot_ext_coeff_w12
  intro q hq1
  rw [hcoeff A q hq1, hcoeff B q hq1]
  by_cases hq : ∃ i : ℕ, i < 2 ^ M ∧ q = (i : ℚ) / (2 : ℚ) ^ M
  · rw [dite_eq_left hq, dite_eq_left hq]
    set i : ℕ := Classical.choose hq
    have hi_lt : i < 2 ^ M := (Classical.choose_spec hq).1
    have hpar : listParity A i = listParity B i := by
      unfold listEqMod at h
      rw [List.all_eq_true] at h
      exact beq_iff_eq.mp (h i (List.mem_range.mpr hi_lt))
    unfold listParity at hpar
    have hmod_eq : A.count i % 2 = B.count i % 2 := by
      have h1 : A.count i % 2 < 2 := Nat.mod_lt _ (by omega)
      have h2 : B.count i % 2 < 2 := Nat.mod_lt _ (by omega)
      by_cases ha : A.count i % 2 = 1 <;> by_cases hb : B.count i % 2 = 1 <;> simp_all
    exact (ZMod.natCast_eq_natCast_iff' (A.count i) (B.count i) 2).mpr hmod_eq
  · rw [dite_eq_right hq, dite_eq_right hq]

/-- **HEADLINE THEOREM 3D-I (Concrete Surgical Simultaneous `C_4` (`W_2`, `d = 0`) + `D_4` (`c = 0`) Splitter in `R1Quot 2` While Leaving Rays `3, 7, 9` Strictly Dead!):**
Let `aStar := psiSurgical 2 5 3 _ _ (psiUnified 2 3 _ (t^{1/4})) = t^{1/4} + t^{7/16} + t^{91/128} ∈ R1Quot 2`.
1. `aStar = evalExps2 7 [32, 56, 91]`;
2. `aStar` simultaneously splits FULL cyclic `C_4` (`W_2`, `d = 0`: `z0^2 + aStar*z0 = 1 ∧ z1^2 + aStar^2*z1 = aStar*z0^3`)
   AND FULL non-abelian `D_4` (`c = 0`: `y^2 + aStar*y = z0`) inside `R1Quot 2`!
3. Meanwhile, under the descending `(5, 1)` surgical composite `psiSurgical 2 1 3 ∘ psiSurgical 2 5 3`,
   rays `1, 5` are killed while ray `3` (and under `psiSurgical 2 5 3`, rays `3, 7, 9`) stays strictly dead! -/
theorem surgical_C4_and_D4_split_in_R1Quot2 :
    let tQuarter : R1Quot 2 := monomR1 2 (1 / (2 : ℚ) ^ 2) (by positivity) (isZInvP_inv_pow_w12 2 2)
    let aStar : R1Quot 2 :=
      psiSurgical 2 5 3 (by decide) (by omega) (psiUnified 2 3 (by omega) tQuarter)
    aStar = evalExps2 7 [32, 56, 91] ∧
    (∃ z₀ z₁ y : R1Quot 2,
      z₀ ^ 2 + aStar * z₀ = 1 ∧
      z₁ ^ 2 + aStar ^ 2 * z₁ = aStar * z₀ ^ 3 ∧
      y ^ 2 + aStar * y = z₀) ∧
    (¬ InHR1 2 (psiSurgical 2 5 3 (by decide) (by omega) (tInvPR1 2))
        (psiSurgical 2 5 3 (by decide) (by omega) (rayPoleR1 2 2 3 (by norm_num)))) ∧
    (¬ InHR1 2 (psiSurgical 2 5 3 (by decide) (by omega) (tInvPR1 2))
        (psiSurgical 2 5 3 (by decide) (by omega) (rayPoleR1 2 3 7 (by norm_num)))) ∧
    (¬ InHR1 2 (psiSurgical 2 5 3 (by decide) (by omega) (tInvPR1 2))
        (psiSurgical 2 5 3 (by decide) (by omega) (rayPoleR1 2 4 9 (by norm_num)))) := by
  dsimp only
  have _ : CharP (R1Quot 2) 2 := R1Quot_charP 2
  set x7 := monomR1 2 (1 / (2 : ℚ) ^ 7) (by positivity) (isZInvP_inv_pow_w12 2 7)
  have hx7_pow : ∀ (e : ℕ) (q : ℚ) (hq0 : 0 ≤ q) (hqp : IsZInvP 2 q),
      q = (e : ℚ) / 128 → monomR1 2 q hq0 hqp = x7 ^ e := by
    intro e q hq0 hqp hq; dsimp only [x7]; rw [monomR1_pow_w12]; unfold monomR1; rw [mkR1_eq_iff, hq]
    have : (e : ℚ) / 128 = (e : ℚ) * (1 / (2 : ℚ) ^ 7) := by norm_num; ring
    rw [this]; exact truncEq_refl _
  -- Step 1: Compute `psiUnified 2 3 (t^{1/4}) = t^{1/4} + t^{7/16}`!
  have h1 : psiUnified 2 3 (by omega)
      (monomR1 2 (1 / (2 : ℚ) ^ 2) (by positivity) (isZInvP_inv_pow_w12 2 2)) =
      monomR1 2 (1 / (2 : ℚ) ^ 2) (by positivity) (isZInvP_inv_pow_w12 2 2) +
      monomR1 2 (7 / (2 : ℚ) ^ 4) (by positivity) ⟨7, 4, by simp⟩ := by
    have hinv := psiUnified_inv_pow 2 3 (by omega) 2
    simp only [Nat.cast_ofNat] at hinv
    rw [hinv]; unfold psiUnifiedGen
    have hv1 : psiUnifiedUnit 2 3 (by omega) 2 = 1 - psiUnifiedX 2 3 2 (by omega) := by
      have hspec := (nilpotentCthRoot_spec 2 (2 - 1) prime_not_dvd_pred (psiUnifiedX_nilpotent 2 3 2 (by omega))).2
      simpa [psiUnifiedUnit] using hspec
    rw [hv1, mul_sub, mul_one]
    have hneg_add : ∀ u v : R1Quot 2, u - v = u + v := fun u v => by
      have h2 : v + v = 0 := by
        have := CharP.cast_eq_zero (R1Quot 2) 2
        calc v + v = ((2 : ℕ) : R1Quot 2) * v := by push_cast; ring
          _ = 0 := by rw [this, zero_mul]
      rw [sub_eq_add_neg, neg_eq_iff_add_eq_zero.mpr h2]
    rw [hneg_add]; congr 1
    unfold psiUnifiedX; rw [monomR1_mul_w12]; unfold monomR1; rw [mkR1_eq_iff]
    simp only [Nat.cast_ofNat]
    have : (1 : ℚ) / (2 : ℚ) ^ 2 + (1 - 1 / (2 : ℚ) ^ (3 - 1)) / (2 : ℚ) ^ 2 = 7 / (2 : ℚ) ^ 4 := by norm_num
    rw [this]; exact truncEq_refl _
  -- Step 2: Apply `psiSurgical 2 5 3` to `t^{1/4} + t^{7/16}` = `x7^32 + x7^56 + x7^91`!
  have haStar_eq : psiSurgical 2 5 3 (by decide) (by omega)
      (psiUnified 2 3 (by omega) (monomR1 2 (1 / (2 : ℚ) ^ 2) (by positivity) (isZInvP_inv_pow_w12 2 2))) =
      evalExps2 7 [32, 56, 91] := by
    have hinv2 := psiSurgical_inv_pow 2 5 3 (by decide) (by omega) 2
    simp only [Nat.cast_ofNat] at hinv2
    rw [h1, map_add, hinv2]
    have h7_16 : psiSurgical 2 5 3 (by decide) (by omega)
        (monomR1 2 (7 / (2 : ℚ) ^ 4) (by positivity) ⟨7, 4, by simp⟩) =
        psiSurgGen 2 5 3 (by decide) (by omega) 4 ^ 7 := by
      have := psiSurgical_monom 2 5 3 (by decide) (by omega) 7 4 (by positivity) ⟨7, 4, by simp⟩
      simpa using this
    rw [h7_16]
    have hX2_zero : psiSurgX 2 5 3 2 (by decide) (by omega) = 0 := by
      unfold psiSurgX; apply monomR1_eq_zero_of_ge_one_w12; norm_num
    have hu2_one : psiSurgUnit 2 5 3 (by decide) (by omega) 2 = 1 := by
      obtain ⟨⟨q2, hq2⟩, _⟩ := nilpotentInvCthRoot_spec 2 5 (by decide) (psiSurgX_nilpotent 2 5 3 2 (by decide) (by omega))
      change nilpotentInvCthRoot 2 5 (by decide) (psiSurgX_nilpotent 2 5 3 2 (by decide) (by omega)) = 1
      rw [hq2, hX2_zero, zero_mul, add_zero]
    have hg2 : psiSurgGen 2 5 3 (by decide) (by omega) 2 = x7 ^ 32 := by
      unfold psiSurgGen; rw [hu2_one, mul_one]
      exact hx7_pow 32 _ _ _ (by norm_num)
    have hX4_eq : psiSurgX 2 5 3 4 (by decide) (by omega) = x7 ^ 35 := by
      unfold psiSurgX; exact hx7_pow 35 _ _ _ (by norm_num)
    have hu4_eq : psiSurgUnit 2 5 3 (by decide) (by omega) 4 = 1 + x7 ^ 35 + x7 ^ 70 + x7 ^ 105 := by
      symm
      apply nilpotentInvCthRoot_unique 2 5 (by decide) (psiSurgX_nilpotent 2 5 3 4 (by decide) (by omega))
      · refine ⟨1 + x7 ^ 35 + x7 ^ 70, ?_⟩
        rw [hX4_eq]; ring
      · rw [hX4_eq]
        have hneg_add : ∀ u v : R1Quot 2, u - v = u + v := fun u v => by
          have h2 : v + v = 0 := by
            have := CharP.cast_eq_zero (R1Quot 2) 2
            calc v + v = ((2 : ℕ) : R1Quot 2) * v := by push_cast; ring
              _ = 0 := by rw [this, zero_mul]
          rw [sub_eq_add_neg, neg_eq_iff_add_eq_zero.mpr h2]
        rw [hneg_add]
        have hLHS : (1 + x7 ^ 35 + x7 ^ 70 + x7 ^ 105) ^ 5 * (1 + x7 ^ 35) =
            evalExps2 7 (listMulMod 128
              (listMulMod 128 (listSqMod 128 (listSqMod 128 [0, 35, 70, 105])) [0, 35, 70, 105])
              [0, 35]) := by
          have hA : evalExps2 7 [0, 35, 70, 105] = 1 + x7 ^ 35 + x7 ^ 70 + x7 ^ 105 := by
            dsimp only [x7]; simp only [evalExps2, List.map, List.sum_cons, List.sum_nil, pow_zero, add_zero]; ring
          have hB : evalExps2 7 [0, 35] = 1 + x7 ^ 35 := by
            dsimp only [x7]; simp only [evalExps2, List.map, List.sum_cons, List.sum_nil, pow_zero, add_zero]
          rw [show (128 : ℕ) = 2 ^ 7 by norm_num, evalExps2_listMulMod, evalExps2_listMulMod,
            evalExps2_listSqMod, evalExps2_listSqMod, hA, hB]; ring
        have h1_eval : (1 : R1Quot 2) = evalExps2 7 [0] := by simp [evalExps2]
        rw [hLHS, h1_eval]
        exact evalExps2_eq_of_listEqMod 7 _ _ (by decide)
    have hg4_pow7 : psiSurgGen 2 5 3 (by decide) (by omega) 4 ^ 7 = x7 ^ 56 + x7 ^ 91 := by
      unfold psiSurgGen; rw [mul_pow, hu4_eq]
      have ht4 : monomR1 2 (1 / ((2 : ℕ) : ℚ) ^ 4) (by positivity) (isZInvP_inv_pow_w12 2 4) ^ 7 = x7 ^ 56 := by
        rw [monomR1_pow_w12]; exact hx7_pow 56 _ _ _ (by norm_num)
      rw [ht4]
      have hLHS : x7 ^ 56 * (1 + x7 ^ 35 + x7 ^ 70 + x7 ^ 105) ^ 7 =
          evalExps2 7 (listMulMod 128 [56]
            (listMulMod 128 (listSqMod 128 (listSqMod 128 [0, 35, 70, 105]))
              (listMulMod 128 (listSqMod 128 [0, 35, 70, 105]) [0, 35, 70, 105]))) := by
        have hA : evalExps2 7 [0, 35, 70, 105] = 1 + x7 ^ 35 + x7 ^ 70 + x7 ^ 105 := by
          dsimp only [x7]; simp only [evalExps2, List.map, List.sum_cons, List.sum_nil, pow_zero, add_zero]; ring
        have h56 : evalExps2 7 [56] = x7 ^ 56 := by dsimp only [x7]; simp [evalExps2]
        rw [show (128 : ℕ) = 2 ^ 7 by norm_num, evalExps2_listMulMod, evalExps2_listMulMod,
          evalExps2_listMulMod, evalExps2_listSqMod, evalExps2_listSqMod, hA, h56]; ring
      have hRHS : x7 ^ 56 + x7 ^ 91 = evalExps2 7 [56, 91] := by
        dsimp only [x7]; simp only [evalExps2, List.map, List.sum_cons, List.sum_nil, add_zero]
      rw [hLHS, hRHS]
      exact evalExps2_eq_of_listEqMod 7 _ _ (by decide)
    rw [hg2, hg4_pow7]
    dsimp only [x7]; simp only [evalExps2, List.map, List.sum_cons, List.sum_nil, add_zero]
  refine ⟨haStar_eq, ?_,
    psiSurgical_preserves_other_ray 2 5 3 2 3 (by decide) (by omega) (by norm_num) (by decide) (by omega),
    psiSurgical_preserves_other_ray 2 5 3 3 7 (by decide) (by omega) (by norm_num) (by decide) (by omega),
    psiSurgical_preserves_other_ray 2 5 3 4 9 (by decide) (by omega) (by norm_num) (by decide) (by omega)⟩
  rw [haStar_eq]
  let aL := [32, 56, 91]
  let z0L := [0, 16, 24, 40, 59, 64, 75, 86, 88, 96, 110, 112, 120, 123]
  let z1L := [16, 24, 32, 44, 54, 64, 72, 80, 92, 102]
  let yL := [0, 8, 12, 16, 22, 24, 27, 32, 36, 43, 46, 48, 51, 59, 71, 72, 78, 80, 81, 88, 96, 104, 107, 118, 120, 124]
  refine ⟨evalExps2 7 z0L, evalExps2 7 z1L, evalExps2 7 yL, ?_, ?_, ?_⟩
  · have h1 : evalExps2 7 z0L ^ 2 + evalExps2 7 aL * evalExps2 7 z0L =
        evalExps2 7 (listSqMod 128 z0L ++ listMulMod 128 aL z0L) := by
      rw [evalExps2_append, show (128 : ℕ) = 2 ^ 7 by norm_num, evalExps2_listSqMod, evalExps2_listMulMod]
    have h1R : (1 : R1Quot 2) = evalExps2 7 [0] := by simp [evalExps2]
    rw [h1, h1R]
    exact evalExps2_eq_of_listEqMod 7 _ _ (by decide)
  · have h2L : evalExps2 7 z1L ^ 2 + evalExps2 7 aL ^ 2 * evalExps2 7 z1L =
        evalExps2 7 (listSqMod 128 z1L ++ listMulMod 128 (listSqMod 128 aL) z1L) := by
      rw [evalExps2_append, show (128 : ℕ) = 2 ^ 7 by norm_num, evalExps2_listSqMod,
        evalExps2_listMulMod, evalExps2_listSqMod]
    have h2R : evalExps2 7 aL * evalExps2 7 z0L ^ 3 =
        evalExps2 7 (listMulMod 128 (listMulMod 128 aL (listSqMod 128 z0L)) z0L) := by
      rw [show (128 : ℕ) = 2 ^ 7 by norm_num, evalExps2_listMulMod, evalExps2_listMulMod,
        evalExps2_listSqMod]; ring
    rw [h2L, h2R]
    exact evalExps2_eq_of_listEqMod 7 _ _ (by decide)
  · have h3L : evalExps2 7 yL ^ 2 + evalExps2 7 aL * evalExps2 7 yL =
        evalExps2 7 (listSqMod 128 yL ++ listMulMod 128 aL yL) := by
      rw [evalExps2_append, show (128 : ℕ) = 2 ^ 7 by norm_num, evalExps2_listSqMod, evalExps2_listMulMod]
    rw [h3L]
    exact evalExps2_eq_of_listEqMod 7 _ _ (by decide)

/-- **HEADLINE THEOREM 3D-II (Concrete Surgical Non-Additive `S_3` Cubic Splitting `1 → 3` Roots via `ψ_4^{[2,3]}` in `R1Quot 2`, Leaving Ray-5 Cubic Unsplit!):**
1. Before surgery, `Y^3 + t^{1/4} Y + t^{3/4} = 0` has exact root `Y_1 = t^{1/2}` and its residual quadratic
   factor `W^2 + t^{1/2} W + t^{1/4} = 0` is ray-3 dead (`¬ InHR1 2 (t^{1/2}) (t^{1/4})`).
2. After `ψ := psiSurgical 2 3 4`, `pa := ψ(t^{1/4}) = t^{1/4} + t^{61/64}` and `pc := ψ(t^{3/4}) = t^{3/4}`,
   and `Y^3 + pa * Y + pc = 0` splits completely into **3 pairwise distinct roots** `y₁, y₂, y₃ ∈ R1Quot 2`!
3. Meanwhile, ray 5 (`t^{3/8} = rayPoleR1 2 3 5`) stays strictly dead under `ψ_4^{[2,3]}`! -/
theorem surgical_S3_cubic_split_in_R1Quot2 :
    let ψ := psiSurgical 2 3 4 (by decide) (by omega)
    let a0 : R1Quot 2 := monomR1 2 (1 / (2 : ℚ) ^ 2) (by positivity) (isZInvP_inv_pow_w12 2 2)
    let c0 : R1Quot 2 := monomR1 2 (3 / (2 : ℚ) ^ 2) (by positivity) ⟨3, 2, by simp⟩
    (tInvPR1 2 ^ 3 + a0 * tInvPR1 2 + c0 = 0 ∧
      ¬ InHR1 2 (tInvPR1 2) a0) ∧
    (ψ a0 = evalExps2 6 [16, 61] ∧ ψ c0 = evalExps2 6 [48]) ∧
    (∃ y₁ y₂ y₃ : R1Quot 2,
      y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃ ∧
      y₁ ^ 3 + ψ a0 * y₁ + ψ c0 = 0 ∧
      y₂ ^ 3 + ψ a0 * y₂ + ψ c0 = 0 ∧
      y₃ ^ 3 + ψ a0 * y₃ + ψ c0 = 0) ∧
    ¬ InHR1 2 (ψ (tInvPR1 2)) (ψ (rayPoleR1 2 3 5 (by norm_num))) := by
  dsimp only
  have _ : CharP (R1Quot 2) 2 := R1Quot_charP 2
  set x6 := monomR1 2 (1 / (2 : ℚ) ^ 6) (by positivity) (isZInvP_inv_pow_w12 2 6)
  have hx6_pow : ∀ (e : ℕ) (q : ℚ) (hq0 : 0 ≤ q) (hqp : IsZInvP 2 q),
      q = (e : ℚ) / 64 → monomR1 2 q hq0 hqp = x6 ^ e := by
    intro e q hq0 hqp hq; dsimp only [x6]; rw [monomR1_pow_w12]; unfold monomR1; rw [mkR1_eq_iff, hq]
    have : (e : ℚ) / 64 = (e : ℚ) * (1 / (2 : ℚ) ^ 6) := by norm_num; ring
    rw [this]; exact truncEq_refl _
  have hchar2_add_self : ∀ u : R1Quot 2, u + u = 0 := fun u => by
    have := CharP.cast_eq_zero (R1Quot 2) 2
    calc u + u = ((2 : ℕ) : R1Quot 2) * u := by push_cast; ring
      _ = 0 := by rw [this, zero_mul]
  -- Part 1: Before surgery, `t^{1/2}` is a root and `t^{1/4} = rayPoleR1 2 2 3` is dead!
  have hpre_root : tInvPR1 2 ^ 3 +
      monomR1 2 (1 / (2 : ℚ) ^ 2) (by positivity) (isZInvP_inv_pow_w12 2 2) * tInvPR1 2 +
      monomR1 2 (3 / (2 : ℚ) ^ 2) (by positivity) ⟨3, 2, by simp⟩ = 0 := by
    have h1 : tInvPR1 2 ^ 3 = 0 := by
      unfold tInvPR1; rw [monomR1_pow_w12]; apply monomR1_eq_zero_of_ge_one_w12; norm_num
    have h2 : monomR1 2 (1 / (2 : ℚ) ^ 2) (by positivity) (isZInvP_inv_pow_w12 2 2) * tInvPR1 2 =
        monomR1 2 (3 / (2 : ℚ) ^ 2) (by positivity) ⟨3, 2, by simp⟩ := by
      unfold tInvPR1; rw [monomR1_mul_w12]; unfold monomR1; rw [mkR1_eq_iff]
      have : (1 : ℚ) / (2 : ℚ) ^ 2 + 1 / ((2 : ℕ) : ℚ) ^ 1 = 3 / (2 : ℚ) ^ 2 := by norm_num
      rw [this]; exact truncEq_refl _
    rw [h1, zero_add, h2, hchar2_add_self]
  have hpre_dead : ¬ InHR1 2 (tInvPR1 2)
      (monomR1 2 (1 / (2 : ℚ) ^ 2) (by positivity) (isZInvP_inv_pow_w12 2 2)) := by
    intro hsplit
    have ha0_eq : monomR1 2 (1 / (2 : ℚ) ^ 2) (by positivity) (isZInvP_inv_pow_w12 2 2) =
        rayPoleR1 2 2 3 (by norm_num) := by
      unfold rayPoleR1 monomR1; rw [mkR1_eq_iff]; norm_num; exact truncEq_refl _
    rw [ha0_eq] at hsplit
    obtain ⟨z, hz⟩ := hsplit
    apply psiSurgical_preserves_other_ray 2 5 3 2 3 (by decide) (by omega) (by norm_num) (by decide) (by omega)
    refine ⟨psiSurgical 2 5 3 (by decide) (by omega) z, ?_⟩
    rw [← map_pow, ← map_pow, ← map_mul, ← map_sub, hz]
  -- Part 2: Compute `ψ(a0) = evalExps2 6 [16, 61]` and `ψ(c0) = evalExps2 6 [48]`!
  have hX2_eq : psiSurgX 2 3 4 2 (by decide) (by omega) = x6 ^ 45 := by
    unfold psiSurgX; exact hx6_pow 45 _ _ _ (by norm_num)
  have hu2_eq : psiSurgUnit 2 3 4 (by decide) (by omega) 2 = 1 + x6 ^ 45 := by
    symm
    apply nilpotentInvCthRoot_unique 2 3 (by decide) (psiSurgX_nilpotent 2 3 4 2 (by decide) (by omega))
    · exact ⟨1, by rw [hX2_eq, mul_one]⟩
    · rw [hX2_eq]
      have hneg_add : ∀ u v : R1Quot 2, u - v = u + v := fun u v => by
        rw [sub_eq_add_neg, neg_eq_iff_add_eq_zero.mpr (hchar2_add_self v)]
      rw [hneg_add]
      have hLHS : (1 + x6 ^ 45) ^ 3 * (1 + x6 ^ 45) =
          evalExps2 6 (listSqMod 64 (listSqMod 64 [0, 45])) := by
        have hA : evalExps2 6 [0, 45] = 1 + x6 ^ 45 := by
          dsimp only [x6]; simp only [evalExps2, List.map, List.sum_cons, List.sum_nil, pow_zero, add_zero]
        rw [show (64 : ℕ) = 2 ^ 6 by norm_num, evalExps2_listSqMod, evalExps2_listSqMod, hA]; ring
      have hR : (1 : R1Quot 2) = evalExps2 6 [0] := by simp [evalExps2]
      rw [hLHS, hR]
      exact evalExps2_eq_of_listEqMod 6 _ _ (by decide)
  have hpa : psiSurgical 2 3 4 (by decide) (by omega)
      (monomR1 2 (1 / (2 : ℚ) ^ 2) (by positivity) (isZInvP_inv_pow_w12 2 2)) = evalExps2 6 [16, 61] := by
    have hinv := psiSurgical_inv_pow 2 3 4 (by decide) (by omega) 2
    simp only [Nat.cast_ofNat] at hinv
    rw [hinv]; unfold psiSurgGen; rw [hu2_eq]
    rw [hx6_pow 16 _ _ _ (by norm_num), mul_add, mul_one, ← pow_add]
    dsimp only [x6]; simp only [evalExps2, List.map, List.sum_cons, List.sum_nil, add_zero]
  have hpc : psiSurgical 2 3 4 (by decide) (by omega)
      (monomR1 2 (3 / (2 : ℚ) ^ 2) (by positivity) ⟨3, 2, by simp⟩) = evalExps2 6 [48] := by
    have hmon := psiSurgical_monom 2 3 4 (by decide) (by omega) 3 2 (by positivity) ⟨3, 2, by simp⟩
    simp only [Nat.cast_ofNat] at hmon
    rw [hmon]; unfold psiSurgGen; rw [mul_pow, hu2_eq]
    have ht3 : monomR1 2 (1 / ((2 : ℕ) : ℚ) ^ 2) (by positivity) (isZInvP_inv_pow_w12 2 2) ^ 3 = x6 ^ 48 := by
      rw [monomR1_pow_w12]; exact hx6_pow 48 _ _ _ (by norm_num)
    rw [ht3]
    have hLHS : x6 ^ 48 * (1 + x6 ^ 45) ^ 3 =
        evalExps2 6 (listMulMod 64 [48] (listMulMod 64 (listSqMod 64 [0, 45]) [0, 45])) := by
      have hA : evalExps2 6 [0, 45] = 1 + x6 ^ 45 := by
        dsimp only [x6]; simp only [evalExps2, List.map, List.sum_cons, List.sum_nil, pow_zero, add_zero]
      have h48 : evalExps2 6 [48] = x6 ^ 48 := by dsimp only [x6]; simp [evalExps2]
      rw [show (64 : ℕ) = 2 ^ 6 by norm_num, evalExps2_listMulMod, evalExps2_listMulMod,
        evalExps2_listSqMod, hA, h48]; ring
    rw [hLHS]
    exact evalExps2_eq_of_listEqMod 6 _ _ (by decide)
  refine ⟨⟨hpre_root, hpre_dead⟩, ⟨hpa, hpc⟩, ?_,
    psiSurgical_preserves_other_ray 2 3 4 3 5 (by decide) (by omega) (by norm_num) (by decide) (by omega)⟩
  rw [hpa, hpc]
  let paL := [16, 61]
  let pcL := [48]
  let y1L := [32]
  let y2L := [8, 20, 26, 29]
  let y3L := [8, 20, 26, 29, 32]
  have hcheck_root : ∀ L : List ℕ,
      listEqMod 64 (listMulMod 64 (listSqMod 64 L) L ++ listMulMod 64 paL L ++ pcL) [] = true →
      evalExps2 6 L ^ 3 + evalExps2 6 paL * evalExps2 6 L + evalExps2 6 pcL = 0 := by
    intro L hL
    have hLHS : evalExps2 6 L ^ 3 + evalExps2 6 paL * evalExps2 6 L + evalExps2 6 pcL =
        evalExps2 6 (listMulMod 64 (listSqMod 64 L) L ++ listMulMod 64 paL L ++ pcL) := by
      rw [evalExps2_append, evalExps2_append, show (64 : ℕ) = 2 ^ 6 by norm_num,
        evalExps2_listMulMod, evalExps2_listSqMod, evalExps2_listMulMod]; ring
    rw [hLHS, ← evalExps2_nil 6]
    exact evalExps2_eq_of_listEqMod 6 _ _ hL
  -- Distinctness via exact `r1Coeff` at `8/64` and `32/64`!
  have hcoeff_ev : ∀ (L : List ℕ) (i : ℕ) (hi : i < 64),
      r1Coeff 2 ((i : ℚ) / 64) (by rw [div_lt_one (by norm_num)]; exact_mod_cast hi) (evalExps2 6 L) =
      ((L.count i : ℕ) : ZMod 2) := by
    intro L i hi
    induction L with
    | nil => simp [evalExps2, r1Coeff_zero]
    | cons a t ih =>
      rw [evalExps2_cons, r1Coeff_add, ih, List.count_cons]
      have hterm : r1Coeff 2 ((i : ℚ) / 64) (by rw [div_lt_one (by norm_num)]; exact_mod_cast hi)
          (monomR1 2 (1 / (2 : ℚ) ^ 6) (by positivity) (isZInvP_inv_pow_w12 2 6) ^ a) =
          if a = i then 1 else 0 := by
        rw [monomR1_pow_w12]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single]
        have hiff : ((i : ℚ) / 64 = (a : ℚ) * (1 / (2 : ℚ) ^ 6)) ↔ a = i := by
          constructor
          · intro h
            have h1 : (i : ℚ) = (a : ℚ) := by linarith
            exact (by exact_mod_cast h1 : i = a).symm
          · rintro rfl; norm_num; ring
        by_cases h : a = i
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
        · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
      rw [hterm]
      by_cases h : a = i
      · subst h; simp [add_comm]
      · simp [h]
  refine ⟨evalExps2 6 y1L, evalExps2 6 y2L, evalExps2 6 y3L, ?_, ?_, ?_,
    hcheck_root y1L (by decide), hcheck_root y2L (by decide), hcheck_root y3L (by decide)⟩
  · intro heq
    have h := congrArg (r1Coeff 2 (((8 : ℕ) : ℚ) / 64) (by norm_num)) heq
    rw [hcoeff_ev y1L 8 (by norm_num), hcoeff_ev y2L 8 (by norm_num)] at h
    exact absurd h (by decide)
  · intro heq
    have h := congrArg (r1Coeff 2 (((8 : ℕ) : ℚ) / 64) (by norm_num)) heq
    rw [hcoeff_ev y1L 8 (by norm_num), hcoeff_ev y3L 8 (by norm_num)] at h
    exact absurd h (by decide)
  · intro heq
    have h := congrArg (r1Coeff 2 (((32 : ℕ) : ℚ) / 64) (by norm_num)) heq
    rw [hcoeff_ev y2L 32 (by norm_num), hcoeff_ev y3L 32 (by norm_num)] at h
    exact absurd h (by decide)

end AllPrimeSurgicalPsiAndTowers

/-! ## Section 4 (Target 3C): All-Prime Unified `ψ_m^{(p)}` (Injective, Non-Surjective) & Nonlinear Existential Transfer Across `psiUltra p` -/

section UnifiedPsiAndNonlinearTransfer

private theorem isZInvP_nat_div_pow_w12 (p a n : ℕ) :
    IsZInvP p ((a : ℚ) / (p : ℚ) ^ n) :=
  ⟨(a : ℤ), n, by simp⟩

private theorem charP_of_inj_w12 {R S : Type*} [CommRing R] [CommRing S] {p : ℕ}
    [CharP R p] (f : R →+* S) (hf : Function.Injective f) : CharP S p :=
  ⟨fun n => by
    rw [← CharP.cast_eq_zero_iff R p n]
    constructor
    · intro h; exact hf (by rw [map_natCast, map_zero]; exact h)
    · intro h; rw [← map_natCast f, h, map_zero]⟩

/-! ### Part 4A: All-Prime Unified `psiUnified p m` — Exact `b_m` Image, Leading-Val / Injectivity, & Strict Layer-Jump Non-Surjectivity -/

theorem psiUnified_monom (p m : ℕ) [Fact p.Prime] (hm : 2 ≤ m)
    (a n : ℕ) (h0 : 0 ≤ (a : ℚ) / (p : ℚ) ^ n) (hp_z : IsZInvP p ((a : ℚ) / (p : ℚ) ^ n)) :
    psiUnified p m hm (monomR1 p ((a : ℚ) / (p : ℚ) ^ n) h0 hp_z) = psiUnifiedGen p m hm n ^ a :=
  mkR1Endo_monomR1 p _ _ _ a n h0 hp_z

/-- **THEOREM 4A-I (`psiUnified p m` Maps `t^{(p-1)/p}` Exactly to the Depth-`p^{v_p(m-1)}` Test Element `b_m`):** -/
theorem psiUnified_on_tBeta (p m : ℕ) [hp : Fact p.Prime] (hm : 2 ≤ m) :
    psiUnified p m hm (tBetaW12 p) = phiDepthTestBm p m := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  have hp1 : 1 ≤ p := hp.out.one_le
  have htBeta_eq : tBetaW12 p =
      monomR1 p (((p - 1 : ℕ) : ℚ) / (p : ℚ) ^ 1)
        (by positivity) (isZInvP_nat_div_pow_w12 p (p - 1) 1) := by
    unfold tBetaW12 monomR1; rw [mkR1_eq_iff, pow_one, Nat.cast_sub hp1, Nat.cast_one]
    exact truncEq_refl _
  rw [htBeta_eq, psiUnified_monom]
  unfold psiUnifiedGen
  rw [mul_pow]
  have hunit_pow : psiUnifiedUnit p m hm 1 ^ (p - 1) = 1 - psiUnifiedX p m 1 hm :=
    (nilpotentCthRoot_spec p (p - 1) prime_not_dvd_pred (psiUnifiedX_nilpotent p m 1 hm)).2
  rw [hunit_pow, mul_sub, mul_one]
  have hterm1 : monomR1 p (1 / (p : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow_w12 p 1) ^ (p - 1) =
      tBetaW12 p := by
    rw [monomR1_pow_w12]; unfold tBetaW12 monomR1; rw [mkR1_eq_iff]
    rw [pow_one, Nat.cast_sub hp1, Nat.cast_one]
    have : ((p : ℚ) - 1) * (1 / (p : ℚ)) = ((p : ℚ) - 1) / (p : ℚ) := by ring
    rw [this]; exact truncEq_refl _
  rw [hterm1]
  unfold phiDepthTestBm
  congr 1
  unfold tBetaW12 psiUnifiedX rayMonomW12 monomR1
  rw [← mkR1_mul, mkR1_eq_iff, tQ, tQ, tQ, HahnSeries.single_mul_single, one_mul]
  have hexp : ((p : ℚ) - 1) / (p : ℚ) + (1 - 1 / (p : ℚ) ^ (m - 1)) / (p : ℚ) ^ 1 =
      1 - 1 / (p : ℚ) ^ m := by
    have hm_sub : (m - 1) + 1 = m := by omega
    have hpow : (p : ℚ) ^ m = (p : ℚ) ^ (m - 1) * (p : ℚ) := by
      rw [← pow_succ, hm_sub]
    rw [pow_one, hpow]
    field_simp [hp_pos.ne', (pow_pos hp_pos (m - 1)).ne']
    ring
  rw [hexp]; exact truncEq_refl _

theorem psiUnified_on_tBeta_exact_depth (p m : ℕ) [hp : Fact p.Prime] (hm : 2 ≤ m) :
    let d := p ^ ((m - 1).factorization p)
    let bm := psiUnified p m hm (tBetaW12 p)
    IsCritBetaElem p (R1Quot p) bm ∧
    (∃ c : R1Quot p, IsCritBetaElem p (R1Quot p) c ∧ (phiPR1 p)^[d] c = bm) ∧
    (¬ ∃ c : R1Quot p, IsCritBetaElem p (R1Quot p) c ∧ (phiPR1 p)^[d + 1] c = bm) := by
  dsimp only; rw [psiUnified_on_tBeta p m hm]; exact stepP_orbit_depth_bm p m hm

theorem psiUnified_preserves_leadingVal (p m : ℕ) [hp : Fact p.Prime] (hm : 2 ≤ m)
    {q : ℚ} {hq1 : q < 1} {x : R1Quot p} (hx : HasLeadingVal p q hq1 x) :
    HasLeadingVal p q hq1 (psiUnified p m hm x) ∧
    r1Coeff p q hq1 (psiUnified p m hm x) = r1Coeff p q hq1 x := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  apply endo_preserves_leadingVal_of_unit p (psiUnifiedGen p m hm)
    (psiUnifiedGen_zero p m hm) (psiUnifiedGen_pow_prime p m hm) (fun n a hlt => ?_) hx
  obtain ⟨⟨q0, hq0⟩, _⟩ := nilpotentCthRoot_spec p (p - 1) prime_not_dvd_pred (psiUnifiedX_nilpotent p m n hm)
  refine monom_mul_one_add_valGe_leading p hlt (psiUnifiedExp_pos p m n hm)
    ⟨psiUnifiedX p m n hm * q0, hq0, ?_⟩
  have hX_ge : R1ValGe p ((1 - 1 / (p : ℚ) ^ (m - 1)) / (p : ℚ) ^ n) (psiUnifiedX p m n hm) :=
    r1ValGe_of_monom_w12 p _ _ _
  have := r1ValGe_mul p hX_ge (r1ValGe_zero_all p q0)
  rwa [add_zero] at this

theorem psiUnified_injective (p m : ℕ) [Fact p.Prime] (hm : 2 ≤ m) :
    Function.Injective (psiUnified p m hm) :=
  (endo_inj_dvd_invP_of_leadingVal p (psiUnified p m hm)
    (fun hx => psiUnified_preserves_leadingVal p m hm hx)).1

theorem psiUnified_preserves_dvd (p m : ℕ) [Fact p.Prime] (hm : 2 ≤ m)
    (x y : R1Quot p) : psiUnified p m hm x ∣ psiUnified p m hm y ↔ x ∣ y :=
  (endo_inj_dvd_invP_of_leadingVal p (psiUnified p m hm)
    (fun hx => psiUnified_preserves_leadingVal p m hm hx)).2.1 x y

theorem psiUnified_preserves_isInvPElem (p m : ℕ) [Fact p.Prime] (hm : 2 ≤ m)
    {a : R1Quot p} (ha : IsInvPElem p (R1Quot p) a) :
    IsInvPElem p (R1Quot p) (psiUnified p m hm a) :=
  (endo_inj_dvd_invP_of_leadingVal p (psiUnified p m hm)
    (fun hx => psiUnified_preserves_leadingVal p m hm hx)).2.2 a ha

private theorem inR1Layer_zero_w12 (p K : ℕ) [Fact p.Prime] : InR1Layer p K (0 : R1Quot p) :=
  fun q hq1 hne => absurd (r1Coeff_zero p q hq1) hne

private theorem inR1Layer_add_w12 (p K : ℕ) [Fact p.Prime] {x y : R1Quot p}
    (hx : InR1Layer p K x) (hy : InR1Layer p K y) : InR1Layer p K (x + y) := by
  intro q hq1 hne
  rw [r1Coeff_add] at hne
  by_cases h1 : r1Coeff p q hq1 x = 0
  · rw [h1, zero_add] at hne; exact hy q hq1 hne
  · exact hx q hq1 h1

private theorem inR1Layer_sum_w12 (p K : ℕ) [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → R1Quot p) (hf : ∀ i ∈ s, InR1Layer p K (f i)) :
    InR1Layer p K (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [inR1Layer_zero_w12]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact inR1Layer_add_w12 p K (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem inR1Layer_mkScalar_w12 (p K : ℕ) [Fact p.Prime] (c : ZMod p) :
    InR1Layer p K (mkScalar p c) := by
  intro q hq1 hne
  unfold mkScalar at hne; rw [r1Coeff_mkR1, HahnSeries.coeff_single] at hne
  have hq0 : q = 0 := by by_contra h; exact hne (ite_eq_right h)
  exact ⟨0, by simp [hq0]⟩

private theorem inR1Layer_monom_w12 (p K a : ℕ) [Fact p.Prime]
    (h0 : 0 ≤ (a : ℚ) / (p : ℚ) ^ K) (hpz : IsZInvP p ((a : ℚ) / (p : ℚ) ^ K)) :
    InR1Layer p K (monomR1 p ((a : ℚ) / (p : ℚ) ^ K) h0 hpz) := by
  intro q hq1 hne
  unfold monomR1 at hne; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single] at hne
  have hqa : q = (a : ℚ) / (p : ℚ) ^ K := by by_contra h; exact hne (ite_eq_right h)
  exact ⟨a, hqa⟩

private theorem inR1Layer_mono_w12 (p : ℕ) [hp : Fact p.Prime] {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂)
    {x : R1Quot p} (hx : InR1Layer p K₁ x) : InR1Layer p K₂ x := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  intro q hq1 hne
  obtain ⟨r, hr⟩ := hx q hq1 hne
  refine ⟨r * p ^ (K₂ - K₁), ?_⟩
  rw [hr, Nat.cast_mul, Nat.cast_pow]
  have hpow : (p : ℚ) ^ K₂ = (p : ℚ) ^ K₁ * (p : ℚ) ^ (K₂ - K₁) := by
    rw [← pow_add, Nat.add_sub_cancel' hK]
  rw [hpow]; field_simp [(pow_pos hp_pos K₁).ne', (pow_pos hp_pos (K₂ - K₁)).ne']

private theorem inR1Layer_mul_w12 (p K : ℕ) [hp : Fact p.Prime] {x y : R1Quot p}
    (hx : InR1Layer p K x) (hy : InR1Layer p K y) : InR1Layer p K (x * y) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  rw [eq_sum_of_inR1Layer p K hx, eq_sum_of_inR1Layer p K hy, Finset.sum_mul]
  refine inR1Layer_sum_w12 p K _ _ fun rx _ => ?_
  rw [Finset.mul_sum]
  refine inR1Layer_sum_w12 p K _ _ fun ry _ => ?_
  set cx := r1Coeff p ((rx.1 : ℚ) / (p : ℚ) ^ K) (by rw [div_lt_one (pow_pos hp_pos K)]; exact_mod_cast rx.isLt) x
  set cy := r1Coeff p ((ry.1 : ℚ) / (p : ℚ) ^ K) (by rw [div_lt_one (pow_pos hp_pos K)]; exact_mod_cast ry.isLt) y
  have hmon_eq : monomR1 p (1 / (p : ℚ) ^ K) (by positivity) ⟨1, K, by simp⟩ =
      monomR1 p (1 / (p : ℚ) ^ K) (by positivity) (isZInvP_inv_pow_w12 p K) := rfl
  have hm : monomR1 p (1 / (p : ℚ) ^ K) (by positivity) (isZInvP_inv_pow_w12 p K) ^ rx.1 *
      monomR1 p (1 / (p : ℚ) ^ K) (by positivity) (isZInvP_inv_pow_w12 p K) ^ ry.1 =
      monomR1 p (((rx.1 + ry.1 : ℕ) : ℚ) / (p : ℚ) ^ K) (by positivity)
        (isZInvP_nat_div_pow_w12 p (rx.1 + ry.1) K) := by
    rw [← pow_add, monomR1_pow_w12]; unfold monomR1; rw [mkR1_eq_iff]
    have : ((rx.1 + ry.1 : ℕ) : ℚ) * (1 / (p : ℚ) ^ K) = ((rx.1 + ry.1 : ℕ) : ℚ) / (p : ℚ) ^ K := by ring
    rw [this]; exact truncEq_refl _
  have hprod :
      mkScalar p cx * monomR1 p (1 / (p : ℚ) ^ K) (by positivity) ⟨1, K, by simp⟩ ^ rx.1 *
      (mkScalar p cy * monomR1 p (1 / (p : ℚ) ^ K) (by positivity) ⟨1, K, by simp⟩ ^ ry.1) =
      mkScalar p (cx * cy) *
      monomR1 p (((rx.1 + ry.1 : ℕ) : ℚ) / (p : ℚ) ^ K) (by positivity)
        (isZInvP_nat_div_pow_w12 p (rx.1 + ry.1) K) := by
    rw [hmon_eq, mkScalar_mul]
    calc mkScalar p cx * monomR1 p (1 / (p : ℚ) ^ K) (by positivity) (isZInvP_inv_pow_w12 p K) ^ rx.1 *
          (mkScalar p cy * monomR1 p (1 / (p : ℚ) ^ K) (by positivity) (isZInvP_inv_pow_w12 p K) ^ ry.1)
        = (mkScalar p cx * mkScalar p cy) *
          (monomR1 p (1 / (p : ℚ) ^ K) (by positivity) (isZInvP_inv_pow_w12 p K) ^ rx.1 *
           monomR1 p (1 / (p : ℚ) ^ K) (by positivity) (isZInvP_inv_pow_w12 p K) ^ ry.1) := by ring
      _ = _ := by rw [hm]
  rw [hprod]
  intro q hq1 hne
  rw [r1Coeff_mkScalar_mul_w12] at hne
  have hmne : r1Coeff p q hq1 (monomR1 p (((rx.1 + ry.1 : ℕ) : ℚ) / (p : ℚ) ^ K) (by positivity)
      (isZInvP_nat_div_pow_w12 p (rx.1 + ry.1) K)) ≠ 0 :=
    fun h0 => hne (by rw [h0, mul_zero])
  exact inR1Layer_monom_w12 p K (rx.1 + ry.1) _ _ q hq1 hmne

private theorem inR1Layer_pow_w12 (p K : ℕ) [Fact p.Prime] {x : R1Quot p}
    (hx : InR1Layer p K x) (n : ℕ) : InR1Layer p K (x ^ n) := by
  induction n with
  | zero => rw [pow_zero, ← mkScalar_one p]; exact inR1Layer_mkScalar_w12 p K 1
  | succ n ih => rw [pow_succ]; exact inR1Layer_mul_w12 p K ih hx

private theorem psiUnified_inR1Layer (p m N : ℕ) [hp : Fact p.Prime] (hm : 2 ≤ m)
    {x : R1Quot p} (hx : InR1Layer p N x) :
    InR1Layer p (N + m - 1) (psiUnified p m hm x) := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  have hX_layer : InR1Layer p (N + m - 1) (psiUnifiedX p m N hm) := by
    have hX_eq : psiUnifiedX p m N hm =
        monomR1 p (((p ^ (m - 1) - 1 : ℕ) : ℚ) / (p : ℚ) ^ (N + m - 1))
          (by positivity) (isZInvP_nat_div_pow_w12 p (p ^ (m - 1) - 1) (N + m - 1)) := by
      unfold psiUnifiedX monomR1; rw [mkR1_eq_iff]
      have hpow : (p : ℚ) ^ (N + m - 1) = (p : ℚ) ^ N * (p : ℚ) ^ (m - 1) := by
        rw [← pow_add]; congr 1; omega
      have hnum : (1 - 1 / (p : ℚ) ^ (m - 1)) / (p : ℚ) ^ N =
          ((p ^ (m - 1) - 1 : ℕ) : ℚ) / (p : ℚ) ^ (N + m - 1) := by
        rw [Nat.cast_sub (Nat.one_le_pow (m - 1) p hp.out.pos), Nat.cast_pow, Nat.cast_one, hpow]
        field_simp [(pow_pos hp_pos N).ne', (pow_pos hp_pos (m - 1)).ne']
      rw [hnum]; exact truncEq_refl _
    rw [hX_eq]; exact inR1Layer_monom_w12 p (N + m - 1) (p ^ (m - 1) - 1) _ _
  have hu_layer : InR1Layer p (N + m - 1) (psiUnifiedUnit p m hm N) := by
    obtain ⟨K, hK⟩ := psiUnifiedX_nilpotent p m N hm
    obtain ⟨P, hP0, _, hPdvd⟩ := exists_cthRoot_poly p (p - 1) K prime_not_dvd_pred
    have hP : psiUnifiedUnit p m hm N = Polynomial.eval₂ (mkScalarHom p) (psiUnifiedX p m N hm) P := by
      have h1 := nilpotentCthRoot_eq_eval_poly p (p - 1) K prime_not_dvd_pred hK hP0 hPdvd
      unfold psiUnifiedUnit
      exact (nilpotentCthRoot_unique p (p - 1) prime_not_dvd_pred (psiUnifiedX_nilpotent p m N hm)
        (nilpotentCthRoot_spec p (p - 1) prime_not_dvd_pred ⟨K, hK⟩).1
        (nilpotentCthRoot_spec p (p - 1) prime_not_dvd_pred ⟨K, hK⟩).2).symm.trans h1
    rw [hP, Polynomial.eval₂_eq_sum_range]
    refine inR1Layer_sum_w12 p (N + m - 1) _ _ fun j _ => ?_
    exact inR1Layer_mul_w12 p (N + m - 1) (inR1Layer_mkScalar_w12 p _ _)
      (inR1Layer_pow_w12 p _ hX_layer j)
  have hg_layer : InR1Layer p (N + m - 1) (psiUnifiedGen p m hm N) := by
    unfold psiUnifiedGen
    refine inR1Layer_mul_w12 p (N + m - 1) ?_ hu_layer
    have ht_layer : InR1Layer p N (monomR1 p (1 / (p : ℚ) ^ N) (by positivity) (isZInvP_inv_pow_w12 p N)) :=
      inR1Layer_monom_w12 p N 1 _ _
    exact inR1Layer_mono_w12 p (by omega) ht_layer
  rw [eq_sum_of_inR1Layer p N hx, map_sum]
  refine inR1Layer_sum_w12 p (N + m - 1) _ _ fun r _ => ?_
  rw [map_mul, ringHom_mkScalar_w12, map_pow]
  have hg_eq : monomR1 p (1 / (p : ℚ) ^ N) (by positivity) ⟨1, N, by simp⟩ =
      monomR1 p (1 / (p : ℚ) ^ N) (by positivity) (isZInvP_inv_pow_w12 p N) := rfl
  rw [hg_eq, psiUnified_inv_pow]
  exact inR1Layer_mul_w12 p (N + m - 1) (inR1Layer_mkScalar_w12 p _ _) (inR1Layer_pow_w12 p _ hg_layer r.1)

private theorem psiUnifiedUnit_linear_expansion (p m M : ℕ) [hp : Fact p.Prime]
    (hm : 2 ≤ m) :
    ∃ rem : R1Quot p,
      psiUnifiedUnit p m hm M = 1 + psiUnifiedX p m M hm + psiUnifiedX p m M hm ^ 2 * rem := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  obtain ⟨K0, hK0⟩ := psiUnifiedX_nilpotent p m M hm
  let K := max K0 2
  have hK : psiUnifiedX p m M hm ^ K = 0 := by
    have hle : K0 ≤ K := le_max_left K0 2
    rw [← Nat.add_sub_cancel' hle, pow_add, hK0, zero_mul]
  obtain ⟨P, hP0, hP1, hPdvd⟩ := exists_cthRoot_poly p (p - 1) K prime_not_dvd_pred
  have hP_eval : psiUnifiedUnit p m hm M = Polynomial.eval₂ (mkScalarHom p) (psiUnifiedX p m M hm) P := by
    have h1 := nilpotentCthRoot_eq_eval_poly p (p - 1) K prime_not_dvd_pred hK hP0 hPdvd
    unfold psiUnifiedUnit
    exact (nilpotentCthRoot_unique p (p - 1) prime_not_dvd_pred (psiUnifiedX_nilpotent p m M hm)
      (nilpotentCthRoot_spec p (p - 1) prime_not_dvd_pred ⟨K, hK⟩).1
      (nilpotentCthRoot_spec p (p - 1) prime_not_dvd_pred ⟨K, hK⟩).2).symm.trans h1
  have hP1_one : P.coeff 1 = 1 := by
    have h1 := hP1 (le_max_right K0 2)
    have hpm1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
      have h0 : ((p - 1 : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p) = 0 := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hp.out.one_le, ZMod.natCast_self]
      rw [Nat.cast_one] at h0
      exact eq_neg_of_add_eq_zero_left h0
    rw [h1, hpm1, inv_neg, inv_one, neg_neg]
  let Q : Polynomial (ZMod p) := ∑ j ∈ Finset.range (P.natDegree + 1),
    if 2 ≤ j then Polynomial.C (P.coeff j) * Polynomial.X ^ (j - 2) else 0
  have hQ : P = 1 + Polynomial.X + Polynomial.X ^ 2 * Q := by
    ext k
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_one,
      Polynomial.coeff_X, Polynomial.coeff_X_pow_mul']
    cases k with
    | zero => simp [hP0]
    | succ k =>
      cases k with
      | zero => simp [hP1_one]
      | succ k =>
        rw [ite_eq_right (by omega : k + 1 + 1 ≠ 0), ite_eq_right (by omega : 1 ≠ k + 1 + 1),
          zero_add, zero_add, ite_eq_left (by omega : 2 ≤ k + 1 + 1)]
        have hsub : k + 1 + 1 - 2 = k := by omega
        rw [hsub]
        dsimp only [Q]
        conv_rhs => rw [← Polynomial.lcoeff_apply, map_sum]
        simp only [Polynomial.lcoeff_apply]
        by_cases hlt : k + 2 < P.natDegree + 1
        · rw [Finset.sum_eq_single (k + 2)]
          · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          · intro j _ hne
            by_cases hj2 : 2 ≤ j
            · rw [ite_eq_left hj2, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
                ite_eq_right (by omega), mul_zero]
            · rw [ite_eq_right hj2, Polynomial.coeff_zero]
          · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          symm
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [Finset.mem_range] at hj
          by_cases hj2 : 2 ≤ j
          · rw [ite_eq_left hj2, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              ite_eq_right (by omega), mul_zero]
          · rw [ite_eq_right hj2, Polynomial.coeff_zero]
  refine ⟨Polynomial.eval₂ (mkScalarHom p) (psiUnifiedX p m M hm) Q, ?_⟩
  rw [hP_eval, hQ, Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_one,
    Polynomial.eval₂_X, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X]

/-- **THEOREM 4A-II (Strict Layer-Jump Theorem for `psiUnified p m`):**
For EVERY prime `p ≥ 2`, EVERY `m ≥ 2`, and EVERY non-constant `x ∈ R1Quot p` with minimal layer `M ≥ 1`:
`psiUnified p m hm x` does NOT lie in `InR1Layer p (M + m - 2)`! -/
theorem psiUnified_strict_layer_jump (p m M : ℕ) [hp : Fact p.Prime] (hm : 2 ≤ m)
    (hM : 1 ≤ M) {x : R1Quot p} (hIn : InR1Layer p M x) (hMin : ¬ InR1Layer p (M - 1) x) :
    ¬ InR1Layer p (M + m - 2) (psiUnified p m hm x) := by
  classical
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.out.one_lt.le
  -- There exists some `a < p^M` with `¬ p ∣ a` and `r1Coeff (a/p^M) x ≠ 0`:
  have hex_ndvd : ∃ (a : ℕ) (ha_lt : a < p ^ M), ¬ p ∣ a ∧
      r1Coeff p ((a : ℚ) / (p : ℚ) ^ M)
        (by rw [div_lt_one (pow_pos hp_pos M)]; exact_mod_cast ha_lt) x ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hMin
    intro q hq1 hne
    obtain ⟨a, ha_eq⟩ := hIn q hq1 hne
    have ha_lt : a < p ^ M := by
      have : (a : ℚ) < (p : ℚ) ^ M := by rwa [← div_lt_one (pow_pos hp_pos M), ← ha_eq]
      exact_mod_cast this
    have hcoeff_ne : r1Coeff p ((a : ℚ) / (p : ℚ) ^ M)
        (by rw [div_lt_one (pow_pos hp_pos M)]; exact_mod_cast ha_lt) x ≠ 0 := by
      rwa [r1Coeff_congr_w12 p _ hq1 ha_eq.symm]
    have hdvd : p ∣ a := by
      by_contra hndvd
      exact hcoeff_ne (hall a ha_lt hndvd)
    obtain ⟨b, rfl⟩ := hdvd
    refine ⟨b, ?_⟩
    rw [ha_eq, Nat.cast_mul]
    have hpow : (p : ℚ) ^ M = (p : ℚ) * (p : ℚ) ^ (M - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hM]
    rw [hpow]; field_simp [hp_pos.ne', (pow_pos hp_pos (M - 1)).ne']
  -- Pick the MINIMAL such `a₀`:
  let S : Finset ℕ := (Finset.range (p ^ M)).filter fun a =>
    ¬ p ∣ a ∧ ∀ hlt : (a : ℚ) / (p : ℚ) ^ M < 1, r1Coeff p ((a : ℚ) / (p : ℚ) ^ M) hlt x ≠ 0
  have hS_ne : S.Nonempty := by
    obtain ⟨a, ha_lt, ha_ndvd, ha_ne⟩ := hex_ndvd
    refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_lt, ha_ndvd, fun hlt => ?_⟩⟩
    rwa [r1Coeff_congr_w12 p hlt _ rfl]
  let a₀ : ℕ := S.min' hS_ne
  have ha₀_mem : a₀ ∈ S := Finset.min'_mem S hS_ne
  have ha₀_lt : a₀ < p ^ M := Finset.mem_range.mp (Finset.mem_filter.mp ha₀_mem).1
  have ha₀_ndvd : ¬ p ∣ a₀ := (Finset.mem_filter.mp ha₀_mem).2.1
  have ha₀_lt1 : (a₀ : ℚ) / (p : ℚ) ^ M < 1 := by
    rw [div_lt_one (pow_pos hp_pos M)]; exact_mod_cast ha₀_lt
  have ha₀_ne : r1Coeff p ((a₀ : ℚ) / (p : ℚ) ^ M) ha₀_lt1 x ≠ 0 :=
    (Finset.mem_filter.mp ha₀_mem).2.2 ha₀_lt1
  have ha₀_min : ∀ a : ℕ, a < a₀ → ¬ p ∣ a →
      ∀ hlt : (a : ℚ) / (p : ℚ) ^ M < 1, r1Coeff p ((a : ℚ) / (p : ℚ) ^ M) hlt x = 0 := by
    intro a ha_lt_a0 ha_ndvd hlt
    by_contra hne
    have hmem : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans ha_lt_a0 ha₀_lt),
      ha_ndvd, fun hlt' => by rwa [r1Coeff_congr_w12 p hlt' hlt rfl]⟩
    exact not_lt.mpr (Finset.min'_le S a hmem) ha_lt_a0
  -- Target exponent `q₁ = (a₀ + 1)/p^M - 1/p^{M + m - 1} < 1`:
  set qX : ℚ := (1 - 1 / (p : ℚ) ^ (m - 1)) / (p : ℚ) ^ M
  set q₁ : ℚ := (a₀ : ℚ) / (p : ℚ) ^ M + qX
  have hq₁_eq : q₁ = ((a₀ : ℚ) + 1) / (p : ℚ) ^ M - 1 / (p : ℚ) ^ (M + m - 1) := by
    dsimp only [q₁, qX]
    have hpow : (p : ℚ) ^ (M + m - 1) = (p : ℚ) ^ M * (p : ℚ) ^ (m - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]; field_simp [(pow_pos hp_pos M).ne', (pow_pos hp_pos (m - 1)).ne']; ring
  have hq₁_lt1 : q₁ < 1 := by
    rw [hq₁_eq]
    have hle1 : ((a₀ : ℚ) + 1) / (p : ℚ) ^ M ≤ 1 := by
      rw [div_le_one (pow_pos hp_pos M)]; exact_mod_cast (by omega : a₀ + 1 ≤ p ^ M)
    have hpos : (0 : ℚ) < 1 / (p : ℚ) ^ (M + m - 1) := div_pos one_pos (pow_pos hp_pos _)
    linarith
  -- `q₁` is NOT representable in layer `M + m - 2`!
  have hq₁_not_prev : ∀ r : ℕ, q₁ ≠ (r : ℚ) / (p : ℚ) ^ (M + m - 2) := by
    intro r hr
    rw [hq₁_eq] at hr
    have hmul := congrArg (· * (p : ℚ) ^ (M + m - 1)) hr
    have hpow1 : (p : ℚ) ^ (M + m - 1) = (p : ℚ) ^ M * (p : ℚ) ^ (m - 1) := by
      rw [← pow_add]; congr 1; omega
    have hpow2 : (p : ℚ) ^ (M + m - 1) = (p : ℚ) ^ (M + m - 2) * (p : ℚ) := by
      rw [← pow_succ]; congr 1; omega
    have hL : (((a₀ : ℚ) + 1) / (p : ℚ) ^ M - 1 / (p : ℚ) ^ (M + m - 1)) * (p : ℚ) ^ (M + m - 1) =
        ((a₀ : ℚ) + 1) * (p : ℚ) ^ (m - 1) - 1 := by
      rw [sub_mul, div_mul_cancel₀ _ (pow_pos hp_pos _).ne', hpow1]
      field_simp [(pow_pos hp_pos M).ne']
    have hR : ((r : ℚ) / (p : ℚ) ^ (M + m - 2)) * (p : ℚ) ^ (M + m - 1) = (r : ℚ) * (p : ℚ) := by
      rw [hpow2]; field_simp [(pow_pos hp_pos (M + m - 2)).ne']
    rw [hL, hR] at hmul
    have hge1 : 1 ≤ (a₀ + 1) * p ^ (m - 1) := Nat.mul_pos (Nat.succ_pos a₀) (pow_pos hp.out.pos _)
    have hnat : (a₀ + 1) * p ^ (m - 1) - 1 = r * p := by
      have hcast : (((a₀ + 1) * p ^ (m - 1) - 1 : ℕ) : ℚ) = ((r * p : ℕ) : ℚ) := by
        rw [Nat.cast_sub hge1, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_mul]
        exact hmul
      exact_mod_cast hcast
    have hdvd_lhs : p ∣ ((a₀ + 1) * p ^ (m - 1) - 1) := by rw [hnat]; exact dvd_mul_left p r
    have hdvd_prod : p ∣ (a₀ + 1) * p ^ (m - 1) := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
    have hadd : (a₀ + 1) * p ^ (m - 1) = ((a₀ + 1) * p ^ (m - 1) - 1) + 1 := (Nat.sub_add_cancel hge1).symm
    exact hp.out.not_dvd_one ((Nat.dvd_add_right hdvd_lhs).mp (hadd ▸ hdvd_prod))
  -- Split `x = x_prev + x_top` (`p ∣ r` vs `¬ p ∣ r`):
  obtain ⟨R, hR⟩ := psiUnifiedUnit_linear_expansion p m M hm
  have hunit_pow : ∀ a : ℕ, ∃ Ra : R1Quot p,
      psiUnifiedUnit p m hm M ^ a =
        1 + mkScalar p (a : ZMod p) * psiUnifiedX p m M hm + psiUnifiedX p m M hm ^ 2 * Ra := by
    intro a; induction a with
    | zero => exact ⟨0, by simp [mkScalar_zero]⟩
    | succ a ih =>
      obtain ⟨Ra, hRa⟩ := ih
      refine ⟨Ra + psiUnifiedX p m M hm * Ra + R + mkScalar p (a : ZMod p) +
        mkScalar p (a : ZMod p) * psiUnifiedX p m M hm * R +
        psiUnifiedX p m M hm ^ 2 * Ra * R, ?_⟩
      rw [pow_succ, hRa, hR, Nat.cast_succ, mkScalar_add, mkScalar_one]; ring
  have hcoeff_ne : r1Coeff p q₁ hq₁_lt1 (psiUnified p m hm x) ≠ 0 := by
    rw [eq_sum_of_inR1Layer p M hIn, map_sum, r1Coeff_sum_w12]
    rw [Finset.sum_eq_single (⟨a₀, ha₀_lt⟩ : Fin (p ^ M))]
    · -- Main term `a = a₀`: exact nonzero coeff `c_{a₀} * a₀ ≠ 0`!
      rw [map_mul, ringHom_mkScalar_w12, map_pow]
      have hg_eq : monomR1 p (1 / (p : ℚ) ^ M) (by positivity) ⟨1, M, by simp⟩ =
          monomR1 p (1 / (p : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w12 p M) := rfl
      rw [hg_eq, psiUnified_inv_pow, r1Coeff_mkScalar_mul_w12]
      unfold psiUnifiedGen
      obtain ⟨Ra, hRa⟩ := hunit_pow a₀
      rw [mul_pow, hRa]
      set tA := monomR1 p (1 / (p : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w12 p M) ^ a₀
      have htA_eq : tA = monomR1 p ((a₀ : ℚ) / (p : ℚ) ^ M) (by positivity) (isZInvP_nat_div_pow_w12 p a₀ M) := by
        dsimp only [tA]; rw [monomR1_pow_w12]; unfold monomR1; rw [mkR1_eq_iff]
        have : (a₀ : ℚ) * (1 / (p : ℚ) ^ M) = (a₀ : ℚ) / (p : ℚ) ^ M := by ring
        rw [this]; exact truncEq_refl _
      have htA_valGe : R1ValGe p ((a₀ : ℚ) / (p : ℚ) ^ M) tA := by
        rw [htA_eq]; exact r1ValGe_of_monom_w12 p _ _ _
      have hqX_pos : 0 < qX := psiUnifiedExp_pos p m M hm
      have hX_valGe : R1ValGe p qX (psiUnifiedX p m M hm) := r1ValGe_of_monom_w12 p _ _ _
      have hterm0 : r1Coeff p q₁ hq₁_lt1 tA = 0 := by
        rw [htA_eq]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single,
          ite_eq_right (by dsimp only [q₁]; linarith)]
      have hterm1 : r1Coeff p q₁ hq₁_lt1 (tA * (mkScalar p (a₀ : ZMod p) * psiUnifiedX p m M hm)) =
          (a₀ : ZMod p) := by
        rw [show tA * (mkScalar p (a₀ : ZMod p) * psiUnifiedX p m M hm) =
          mkScalar p (a₀ : ZMod p) * (tA * psiUnifiedX p m M hm) by ring]
        rw [r1Coeff_mkScalar_mul_w12, htA_eq]
        unfold psiUnifiedX; rw [monomR1_mul_w12]; unfold monomR1
        rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same, mul_one]
      have hterm2 : r1Coeff p q₁ hq₁_lt1 (tA * (psiUnifiedX p m M hm ^ 2 * Ra)) = 0 := by
        have hX2 : R1ValGe p (qX + qX) (psiUnifiedX p m M hm ^ 2) := by
          rw [sq]; exact r1ValGe_mul p hX_valGe hX_valGe
        have h1 := r1ValGe_mul p htA_valGe (r1ValGe_mul p hX2 (r1ValGe_zero_all p Ra))
        rw [add_zero] at h1
        exact h1 q₁ hq₁_lt1 (by dsimp only [q₁]; linarith)
      rw [mul_add, mul_add, mul_one, r1Coeff_add, r1Coeff_add, hterm0, zero_add, hterm1, hterm2, add_zero]
      have ha₀_zmod_ne : (a₀ : ZMod p) ≠ 0 := by
        intro h0; exact ha₀_ndvd ((ZMod.natCast_eq_zero_iff a₀ p).mp h0)
      exact mul_ne_zero (by rwa [r1Coeff_congr_w12 p _ ha₀_lt1 rfl]) ha₀_zmod_ne
    · intro r _ hr_ne
      have hr_ne_nat : r.1 ≠ a₀ := fun h => hr_ne (Fin.ext h)
      rw [map_mul, ringHom_mkScalar_w12, map_pow, r1Coeff_mkScalar_mul_w12]
      by_cases hdiv : p ∣ r.1
      · -- `p ∣ r.1`: term lies in `InR1Layer p (M - 1)`, so image lies in `InR1Layer p (M + m - 2)`!
        obtain ⟨b, hb⟩ := hdiv
        have hmon_eq1 : monomR1 p (1 / (p : ℚ) ^ M) (by positivity) ⟨1, M, by simp⟩ =
            monomR1 p (1 / (p : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w12 p M) := rfl
        have hmon_prev : InR1Layer p (M - 1)
            (monomR1 p (1 / (p : ℚ) ^ M) (by positivity) ⟨1, M, by simp⟩ ^ r.1) := by
          rw [hmon_eq1, hb, pow_mul, monomR1_pow_w12]
          have hstep : monomR1 p ((p : ℚ) * (1 / (p : ℚ) ^ M)) (by positivity)
              (isZInvP_mul (isZInvP_intCast p p) (isZInvP_inv_pow_w12 p M)) =
              monomR1 p (1 / (p : ℚ) ^ (M - 1)) (by positivity) (isZInvP_inv_pow_w12 p (M - 1)) := by
            unfold monomR1; rw [mkR1_eq_iff]
            have hpow : (p : ℚ) ^ M = (p : ℚ) * (p : ℚ) ^ (M - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel hM]
            have heq : (p : ℚ) * (1 / (p : ℚ) ^ M) = 1 / (p : ℚ) ^ (M - 1) := by
              rw [hpow]; field_simp [hp_pos.ne', (pow_pos hp_pos (M - 1)).ne']
            rw [heq]; exact truncEq_refl _
          rw [hstep, monomR1_pow_w12]
          have hbm : monomR1 p ((b : ℚ) * (1 / (p : ℚ) ^ (M - 1))) (by positivity)
              (isZInvP_mul (isZInvP_intCast p b) (isZInvP_inv_pow_w12 p (M - 1))) =
              monomR1 p ((b : ℚ) / (p : ℚ) ^ (M - 1)) (by positivity) (isZInvP_nat_div_pow_w12 p b (M - 1)) := by
            unfold monomR1; rw [mkR1_eq_iff]
            have : (b : ℚ) * (1 / (p : ℚ) ^ (M - 1)) = (b : ℚ) / (p : ℚ) ^ (M - 1) := by ring
            rw [this]; exact truncEq_refl _
          rw [hbm]; exact inR1Layer_monom_w12 p (M - 1) b _ _
        have himg := psiUnified_inR1Layer p m (M - 1) hm hmon_prev
        have hlay : M - 1 + m - 1 = M + m - 2 := by omega
        rw [hlay, map_pow] at himg
        have h0 : r1Coeff p q₁ hq₁_lt1
            (psiUnified p m hm (monomR1 p (1 / (p : ℚ) ^ M) (by positivity) ⟨1, M, by simp⟩) ^ r.1) = 0 := by
          by_contra hne
          obtain ⟨u, hu⟩ := himg q₁ hq₁_lt1 hne
          exact hq₁_not_prev u hu
        rw [h0, mul_zero]
      · -- `¬ p ∣ r.1`: either `r.1 < a₀` (`c_r = 0`) or `r.1 ≥ a₀ + 1` (valuation `≥ (a₀+1)/p^M > q₁`)!
        rcases lt_or_gt_of_ne hr_ne_nat with hlt | hgt
        · rw [ha₀_min r.1 hlt hdiv, zero_mul]
        · have hg_eq : monomR1 p (1 / (p : ℚ) ^ M) (by positivity) ⟨1, M, by simp⟩ =
              monomR1 p (1 / (p : ℚ) ^ M) (by positivity) (isZInvP_inv_pow_w12 p M) := rfl
          rw [hg_eq, psiUnified_inv_pow]
          have hge_g : R1ValGe p ((r.1 : ℚ) / (p : ℚ) ^ M) (psiUnifiedGen p m hm M ^ r.1) := by
            unfold psiUnifiedGen; rw [mul_pow, monomR1_pow_w12]
            have h1 : R1ValGe p ((r.1 : ℚ) * (1 / (p : ℚ) ^ M))
                (monomR1 p ((r.1 : ℚ) * (1 / (p : ℚ) ^ M)) (by positivity)
                  (isZInvP_mul (isZInvP_intCast p r.1) (isZInvP_inv_pow_w12 p M))) :=
              r1ValGe_of_monom_w12 p _ _ _
            have h2 := r1ValGe_mul p h1 (r1ValGe_zero_all p (psiUnifiedUnit p m hm M ^ r.1))
            rw [add_zero] at h2
            exact r1ValGe_mono p (le_of_eq (by ring : (r.1 : ℚ) / (p : ℚ) ^ M = (r.1 : ℚ) * (1 / (p : ℚ) ^ M))) h2
          have hq₁_lt_r : q₁ < (r.1 : ℚ) / (p : ℚ) ^ M := by
            rw [hq₁_eq]
            have hle : ((a₀ : ℚ) + 1) / (p : ℚ) ^ M ≤ (r.1 : ℚ) / (p : ℚ) ^ M := by
              apply div_le_div_of_nonneg_right _ (pow_pos hp_pos M).le
              exact_mod_cast (by omega : a₀ + 1 ≤ r.1)
            have hpos : (0 : ℚ) < 1 / (p : ℚ) ^ (M + m - 1) := div_pos one_pos (pow_pos hp_pos _)
            linarith
          rw [hge_g q₁ hq₁_lt1 hq₁_lt_r, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ (⟨a₀, ha₀_lt⟩ : Fin (p ^ M))) hnot
  intro hlay
  obtain ⟨u, hu⟩ := hlay q₁ hq₁_lt1 hcoeff_ne
  exact hq₁_not_prev u hu

/-- **HEADLINE THEOREM 4A-III (All-Prime Non-Surjectivity of `psiUnified p m`):**
For EVERY prime `p ≥ 2` and EVERY `m ≥ 2`:
1. `tInvPR1 p ∉ Set.range (psiUnified p m hm)`;
2. `tBetaW12 p ∉ Set.range (psiUnified p m hm)`;
3. `¬ Function.Surjective (psiUnified p m hm)`! -/
theorem psiUnified_not_surjective (p m : ℕ) [hp : Fact p.Prime] (hm : 2 ≤ m) :
    tInvPR1 p ∉ Set.range (psiUnified p m hm) ∧
    (monomR1 p (((p : ℚ) - 1) / (p : ℚ))
      (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hp.out.one_lt.le)) (by exact_mod_cast hp.out.pos.le))
      ⟨(p : ℤ) - 1, 1, by push_cast; rw [pow_one]⟩) ∉ Set.range (psiUnified p m hm) ∧
    ¬ Function.Surjective (psiUnified p m hm) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  have hnot_layer1 : ∀ y : R1Quot p, InR1Layer p 1 y →
      (∃ q : ℚ, 0 < q ∧ ∃ hq1 : q < 1, r1Coeff p q hq1 y ≠ 0) →
      y ∉ Set.range (psiUnified p m hm) := by
    intro y hy_lay ⟨q, hq0, hq1, hq_ne⟩ ⟨x, hx⟩
    classical
    let M : ℕ := Nat.find (exists_inR1Layer p x)
    have hM_in : InR1Layer p M x := Nat.find_spec (exists_inR1Layer p x)
    by_cases hM0 : M = 0
    · rw [hM0] at hM_in
      have hx_sc : x = mkScalar p (r1Coeff p 0 one_pos x) := by
        apply r1Quot_ext_coeff_w12 p; intro s hs1
        unfold mkScalar; rw [r1Coeff_mkR1, HahnSeries.coeff_single]
        by_cases hs0 : s = 0
        · subst hs0; rw [ite_eq_left rfl]
        · rw [ite_eq_right hs0]
          by_contra hne
          obtain ⟨r, hr⟩ := hM_in s hs1 hne
          rw [pow_zero, div_one] at hr
          have hr_lt : r < 1 := by exact_mod_cast (hr ▸ hs1 : (r : ℚ) < 1)
          have hr0 : r = 0 := by omega
          exact hs0 (by rw [hr, hr0, Nat.cast_zero])
      rw [hx_sc, ringHom_mkScalar_w12] at hx
      rw [← hx] at hq_ne
      unfold mkScalar at hq_ne
      rw [r1Coeff_mkR1, HahnSeries.coeff_single, ite_eq_right (ne_of_gt hq0)] at hq_ne
      exact hq_ne rfl
    · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
      have hM_min : ¬ InR1Layer p (M - 1) x := Nat.find_min (exists_inR1Layer p x) (by omega)
      have hjump := psiUnified_strict_layer_jump p m M hm hM1 hM_in hM_min
      rw [hx] at hjump
      exact hjump (inR1Layer_mono_w12 p (by omega : 1 ≤ M + m - 2) hy_lay)
  have htInv_not : tInvPR1 p ∉ Set.range (psiUnified p m hm) := by
    apply hnot_layer1 (tInvPR1 p)
    · unfold tInvPR1; exact inR1Layer_monom_w12 p 1 1 _ _
    · refine ⟨1 / (p : ℚ), div_pos one_pos hp_pos,
        by rw [div_lt_one hp_pos]; exact_mod_cast hp.out.one_lt, (tInvPR1_leadingVal_w12 p).1⟩
  have htBeta_not :
      monomR1 p (((p : ℚ) - 1) / (p : ℚ))
        (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hp.out.one_lt.le)) (by exact_mod_cast hp.out.pos.le))
        ⟨(p : ℤ) - 1, 1, by push_cast; rw [pow_one]⟩ ∉ Set.range (psiUnified p m hm) := by
    apply hnot_layer1
    · have heq : monomR1 p (((p : ℚ) - 1) / (p : ℚ))
          (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hp.out.one_lt.le)) (by exact_mod_cast hp.out.pos.le))
          ⟨(p : ℤ) - 1, 1, by push_cast; rw [pow_one]⟩ =
          monomR1 p (((p - 1 : ℕ) : ℚ) / (p : ℚ) ^ 1) (by positivity) (isZInvP_nat_div_pow_w12 p (p - 1) 1) := by
        unfold monomR1; rw [mkR1_eq_iff]
        have hq : ((p : ℚ) - 1) / (p : ℚ) = ((p - 1 : ℕ) : ℚ) / (p : ℚ) ^ 1 := by
          rw [pow_one, Nat.cast_sub hp.out.one_le, Nat.cast_one]
        rw [hq]; exact truncEq_refl _
      rw [heq]; exact inR1Layer_monom_w12 p 1 (p - 1) _ _
    · refine ⟨((p : ℚ) - 1) / (p : ℚ),
        div_pos (sub_pos.mpr (by exact_mod_cast hp.out.one_lt)) hp_pos,
        by rw [div_lt_one hp_pos]; linarith, ?_⟩
      unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same]; exact one_ne_zero
  exact ⟨htInv_not, htBeta_not, fun hsurj => htInv_not (hsurj (tInvPR1 p))⟩

/-! ### Part 4B: All-Prime Arbitrary-Valuation Artin–Schreier Transfer (`0 < v(a) ≤ 1/p`) Across `psiUltra p` & `LWildExtQF` -/

/-- **Pure-Ring Predicate `IsSubCritElem p R a`:**
Characterizes elements of valuation `0 < v(a) ≤ 1/p` purely in `L_ring`:
`a ≠ 0`, `a` is a zero-divisor (`∃ y ≠ 0, a * y = 0`), and `a` divides every `y` with `y ^ p = 0`. -/
def IsSubCritElem (p : ℕ) (R : Type*) [CommRing R] (a : R) : Prop :=
  a ≠ 0 ∧ (∃ y : R, y ≠ 0 ∧ a * y = 0) ∧ (∀ y : R, y ^ p = 0 → a ∣ y)

theorem isSubCritElem_of_isInvPElem {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] {a : R}
    (ha : IsInvPElem p R a) : IsSubCritElem p R a := by
  refine ⟨ha.1, ?_, ha.2.2⟩
  -- Pick maximal `k < p` with `a ^ k ≠ 0`: since `a ^ 1 = a ≠ 0` and `a ^ p = 0`, exists `k` with `a^k ≠ 0 ∧ a * a^k = 0`!
  classical
  have hex : ∃ n : ℕ, a ^ (n + 1) = 0 := ⟨p - 1, by rw [Nat.sub_add_cancel hp.out.one_le]; exact ha.2.1⟩
  let n₀ := Nat.find hex
  have hn0_eq : a ^ (n₀ + 1) = 0 := Nat.find_spec hex
  have hn0_pos : 1 ≤ n₀ := by
    by_contra h0
    have heq0 : n₀ = 0 := by omega
    rw [heq0, zero_add, pow_one] at hn0_eq
    exact ha.1 hn0_eq
  have hprev : a ^ n₀ ≠ 0 := by
    have hlt : n₀ - 1 < n₀ := by omega
    have hspec := Nat.find_min hex hlt
    rwa [Nat.sub_add_cancel hn0_pos] at hspec
  exact ⟨a ^ n₀, hprev, by rw [← pow_succ', hn0_eq]⟩

theorem isSubCritElem_R1_iff_hasLeadingVal (p : ℕ) [hp : Fact p.Prime] (a : R1Quot p) :
    IsSubCritElem p (R1Quot p) a ↔
    ∃ (α : ℚ) (hα1 : α < 1), 0 < α ∧ α ≤ 1 / (p : ℚ) ∧ HasLeadingVal p α hα1 a := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.one_lt
  have h1p_lt1 : (1 : ℚ) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; exact hp_gt1
  constructor
  · rintro ⟨ha0, ⟨y, hy0, hay⟩, hdiv⟩
    obtain ⟨α, hα1, hα0, _, ha_lead⟩ := exists_leadingVal_of_ne_zero p ha0
    have hα_pos : 0 < α := by
      by_contra hle
      have hα_eq0 : α = 0 := le_antisymm (not_lt.mp hle) hα0
      subst hα_eq0
      obtain ⟨β, hβ1, _, _, hy_lead⟩ := exists_leadingVal_of_ne_zero p hy0
      have hmul := (hasLeadingVal_mul_w12 p (by linarith : (0 : ℚ) + β < 1) ha_lead hy_lead).1
      exact hmul.1 (by rw [hay, r1Coeff_zero])
    have hα_le : α ≤ 1 / (p : ℚ) := by
      have hdvd : a ∣ tInvPR1 p := hdiv (tInvPR1 p) (tInvPR1_pow_p_eq_zero p)
      rw [R1_dvd_iff_valGe] at hdvd
      have hge := hdvd.2 α hα1 ha_lead
      by_contra hgt
      exact (tInvPR1_leadingVal_w12 p).1 (hge _ h1p_lt1 (not_le.mp hgt))
    exact ⟨α, hα1, hα_pos, hα_le, ha_lead⟩
  · rintro ⟨α, hα1, hα_pos, hα_le, ha_lead⟩
    have ha0 : a ≠ 0 := fun h0 => ha_lead.1 (h0 ▸ r1Coeff_zero p α hα1)
    obtain ⟨M, hM⟩ := exists_inR1Layer p a
    obtain ⟨r, hr⟩ := hM α hα1 ha_lead.1
    have h1mα_z : IsZInvP p (1 - α) := isZInvP_sub (isZInvP_one p) ⟨r, M, by simpa using hr⟩
    refine ⟨ha0, ?_, ?_⟩
    · refine ⟨monomR1 p (1 - α) (by linarith) h1mα_z, ?_, ?_⟩
      · intro h0
        have h1 := congrArg (r1Coeff p (1 - α) (by linarith)) h0
        unfold monomR1 at h1
        rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same, r1Coeff_zero] at h1
        exact one_ne_zero h1
      · rw [← r1ValGe_one_iff_eq_zero p]
        have ha_ge : R1ValGe p α a := fun q _ hq => ha_lead.2 q hq
        have hy_ge : R1ValGe p (1 - α) (monomR1 p (1 - α) (by linarith) h1mα_z) :=
          r1ValGe_of_monom_w12 p _ _ _
        have hmul := r1ValGe_mul p ha_ge hy_ge
        rwa [add_sub_cancel] at hmul
    · intro y hy
      rw [R1_dvd_iff_valGe]
      refine ⟨fun h0 => (ha0 h0).elim, fun q hq1 hq_lead => ?_⟩
      rw [leadingVal_unique p hq_lead ha_lead]
      have hpow := (r1ValGe_one_iff_eq_zero p).mpr hy
      have h1p : R1ValGe p (1 / (p : ℚ)) y :=
        r1ValGe_of_pow_prime_valGe p le_rfl (by rwa [mul_one_div_cancel hp_pos.ne'])
      exact r1ValGe_mono p hα_le h1p

private theorem isSubCritElem_of_leadingVal_endo (p : ℕ) [hp : Fact p.Prime]
    (f : R1Quot p →+* R1Quot p)
    (hlead : ∀ {q : ℚ} {hq1 : q < 1} {x : R1Quot p}, HasLeadingVal p q hq1 x →
      HasLeadingVal p q hq1 (f x))
    (a : R1Quot p) :
    IsSubCritElem p (R1Quot p) (f a) ↔ IsSubCritElem p (R1Quot p) a := by
  have hinj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    obtain ⟨q, hq1, _, _, hl⟩ := exists_leadingVal_of_ne_zero p (sub_ne_zero.mpr hne)
    have hl' := hlead hl
    have h0 : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    exact hl'.1 (h0 ▸ r1Coeff_zero p q hq1)
  rw [isSubCritElem_R1_iff_hasLeadingVal, isSubCritElem_R1_iff_hasLeadingVal]
  constructor
  · rintro ⟨α, hα1, hα_pos, hα_le, hfa_lead⟩
    have ha0 : a ≠ 0 := fun h0 => hfa_lead.1 (by rw [h0, map_zero, r1Coeff_zero])
    obtain ⟨β, hβ1, _, _, ha_lead⟩ := exists_leadingVal_of_ne_zero p ha0
    have hfa_lead2 := hlead ha_lead
    have hEq := leadingVal_unique p hfa_lead hfa_lead2
    subst hEq
    exact ⟨α, hα1, hα_pos, hα_le, ha_lead⟩
  · rintro ⟨α, hα1, hα_pos, hα_le, ha_lead⟩
    exact ⟨α, hα1, hα_pos, hα_le, hlead ha_lead⟩

theorem psiMap_preserves_isSubCritElem_iff (p m : ℕ) [Fact p.Prime] (a : R1Quot p) :
    IsSubCritElem p (R1Quot p) (psiMap p m a) ↔ IsSubCritElem p (R1Quot p) a :=
  isSubCritElem_of_leadingVal_endo p (psiMap p m) (fun hx => (psiMap_preserves_leadingVal p m hx).1) a

private theorem asExtIter_preserves_leadingVal_w12 (p K : ℕ) [hp : Fact p.Prime]
    {q : ℚ} {hq1 : q < 1} {x : R1Quot p} (hx : HasLeadingVal p q hq1 x) :
    HasLeadingVal p q hq1 (asExtIter p K x) := by
  induction K with
  | zero => simpa [asExtIter_zero] using hx
  | succ K ih =>
    rw [asExtIter_succ, ← psiSurgical_c1_k1_eq_asExtEmbed p]
    exact (psiSurgical_preserves_leadingVal p 1 1 hp.out.not_dvd_one le_rfl ih).1

private theorem asExtIter_preserves_isSubCritElem_iff (p K : ℕ) [Fact p.Prime] (a : R1Quot p) :
    IsSubCritElem p (R1Quot p) (asExtIter p K a) ↔ IsSubCritElem p (R1Quot p) a :=
  isSubCritElem_of_leadingVal_endo p (asExtIter p K) (fun hx => asExtIter_preserves_leadingVal_w12 p K hx) a

private theorem toRCrit_preserves_isSubCritElem_iff (p n : ℕ) [Fact p.Prime] (a : R1Quot p) :
    IsSubCritElem p (RCrit p) (toRCrit p n a) ↔ IsSubCritElem p (R1Quot p) a := by
  constructor
  · rintro ⟨ha0, ⟨y, hy0, hay⟩, hdiv⟩
    refine ⟨fun h0 => ha0 (by rw [h0, map_zero]), ?_, ?_⟩
    · obtain ⟨my, uy, rfl⟩ := exists_toRCrit p y
      let K := max n my
      have h1 : toRCrit p n a = toRCrit p K (asExtIter p (K - n) a) := by
        change mkRCrit p n a = mkRCrit p K _
        rw [mkRCrit_eq_iff]; exact ⟨K, le_max_left _ _, le_rfl, by simp [asExtIter_zero]⟩
      have h2 : toRCrit p my uy = toRCrit p K (asExtIter p (K - my) uy) := by
        change mkRCrit p my uy = mkRCrit p K _
        rw [mkRCrit_eq_iff]; exact ⟨K, le_max_right _ _, le_rfl, by simp [asExtIter_zero]⟩
      rw [h1, h2, ← map_mul] at hay
      have hmul0 : asExtIter p (K - n) a * asExtIter p (K - my) uy = 0 :=
        toRCrit_injective p K (by rw [map_zero]; exact hay)
      have huy_ne : asExtIter p (K - my) uy ≠ 0 :=
        fun h0 => hy0 (by rw [h2, h0, map_zero])
      have hsub_K : IsSubCritElem p (R1Quot p) (asExtIter p (K - n) a) := by
        refine ⟨fun h0 => ha0 (by rw [h1, h0, map_zero]), ⟨_, huy_ne, hmul0⟩, fun w hw => ?_⟩
        exact (toRCrit_preserves_dvd p K _ _).mp
          (by rw [← h1]; exact hdiv (toRCrit p K w) (by rw [← map_pow, hw, map_zero]))
      exact ((asExtIter_preserves_isSubCritElem_iff p (K - n) a).mp hsub_K).2.1
    · intro y hy
      exact (toRCrit_preserves_dvd p n a y).mp (hdiv (toRCrit p n y) (by rw [← map_pow, hy, map_zero]))
  · rintro ⟨ha0, ⟨y, hy0, hay⟩, hdiv⟩
    refine ⟨fun h0 => ha0 (toRCrit_injective p n (by rw [map_zero]; exact h0)),
      ⟨toRCrit p n y, fun h0 => hy0 (toRCrit_injective p n (by rw [map_zero]; exact h0)),
        by rw [← map_mul, hay, map_zero]⟩, fun y hy => ?_⟩
    obtain ⟨my, uy, rfl⟩ := exists_toRCrit p y
    let K := max n my
    have h1 : toRCrit p n a = toRCrit p K (asExtIter p (K - n) a) := by
      change mkRCrit p n a = mkRCrit p K _
      rw [mkRCrit_eq_iff]; exact ⟨K, le_max_left _ _, le_rfl, by simp [asExtIter_zero]⟩
    have h2 : toRCrit p my uy = toRCrit p K (asExtIter p (K - my) uy) := by
      change mkRCrit p my uy = mkRCrit p K _
      rw [mkRCrit_eq_iff]; exact ⟨K, le_max_right _ _, le_rfl, by simp [asExtIter_zero]⟩
    rw [h1, h2, toRCrit_preserves_dvd]
    have huy0 : asExtIter p (K - my) uy ^ p = 0 :=
      toRCrit_injective p K (by rw [map_pow, ← h2, hy, map_zero])
    exact ((asExtIter_preserves_isSubCritElem_iff p (K - n) a).mpr ⟨ha0, ⟨y, hy0, hay⟩, hdiv⟩).2.2 _ huy0

private theorem germ_coe_pow_w12 {R : Type} [CommRing R] (f : ℕ → R) (n : ℕ) :
    ((f : Filter.Germ (omegaUltra : Filter ℕ) R) ^ n) =
    ((fun k => (f k) ^ n) : Filter.Germ (omegaUltra : Filter ℕ) R) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih]; apply Filter.Germ.coe_eq.mpr; filter_upwards with k; rw [pow_succ]

theorem isSubCritElem_germ_iff {R : Type} [CommRing R] (p : ℕ) (f : ℕ → R) :
    IsSubCritElem p (Filter.Germ (omegaUltra : Filter ℕ) R) (f : Filter.Germ (omegaUltra : Filter ℕ) R) ↔
    ∀ᶠ k in (omegaUltra : Filter ℕ), IsSubCritElem p R (f k) := by
  constructor
  · rintro ⟨hne0, ⟨y, hy0, hfy⟩, hdiv⟩
    have hev_ne0 : ∀ᶠ k in (omegaUltra : Filter ℕ), f k ≠ 0 := by
      rcases omegaUltra.mem_or_compl_mem {k | f k ≠ 0} with h | h
      · exact h
      · exfalso; apply hne0; apply Filter.Germ.coe_eq.mpr
        exact Filter.mem_of_superset h fun k hk => by simpa using hk
    have hev_zd : ∀ᶠ k in (omegaUltra : Filter ℕ), ∃ u : R, u ≠ 0 ∧ f k * u = 0 := by
      induction y using Filter.Germ.inductionOn with
      | h fy =>
        have hfy_ne0 : ∀ᶠ k in (omegaUltra : Filter ℕ), fy k ≠ 0 := by
          rcases omegaUltra.mem_or_compl_mem {k | fy k ≠ 0} with h | h
          · exact h
          · exfalso; apply hy0; apply Filter.Germ.coe_eq.mpr
            exact Filter.mem_of_superset h fun k hk => by simpa using hk
        have hmul0 : ∀ᶠ k in (omegaUltra : Filter ℕ), f k * fy k = 0 := Filter.Germ.coe_eq.mp hfy
        filter_upwards [hfy_ne0, hmul0] with k h1 h2 using ⟨fy k, h1, h2⟩
    have hev_div : ∀ᶠ k in (omegaUltra : Filter ℕ), ∀ u : R, u ^ p = 0 → f k ∣ u := by
      rcases omegaUltra.mem_or_compl_mem {k | ∀ u : R, u ^ p = 0 → f k ∣ u} with h | h
      · exact h
      · exfalso; classical
        have h' : ∀ᶠ k in (omegaUltra : Filter ℕ), ¬ (∀ u : R, u ^ p = 0 → f k ∣ u) := h
        have hbad : ∀ k, ¬ (∀ u : R, u ^ p = 0 → f k ∣ u) →
            ∃ u : R, u ^ p = 0 ∧ ¬ (f k ∣ u) := fun k hk => by push Not at hk; exact hk
        let uSeq : ℕ → R := fun k =>
          if hk : ¬ (∀ u : R, u ^ p = 0 → f k ∣ u) then Classical.choose (hbad k hk) else 0
        have hu_pow : (uSeq : Filter.Germ (omegaUltra : Filter ℕ) R) ^ p = 0 := by
          rw [germ_coe_pow_w12]; apply Filter.Germ.coe_eq.mpr
          exact h'.mono fun k hk => by
            dsimp only [uSeq]; rw [dite_eq_left hk]; exact (Classical.choose_spec (hbad k hk)).1
        obtain ⟨q, hq⟩ := hdiv (uSeq : Filter.Germ (omegaUltra : Filter ℕ) R) hu_pow
        induction q using Filter.Germ.inductionOn with
        | h fq =>
          obtain ⟨k, hk_bad, hk_eq⟩ := (h'.and (Filter.Germ.coe_eq.mp hq)).exists
          have hspec := (Classical.choose_spec (hbad k hk_bad)).2
          have hueq : uSeq k = Classical.choose (hbad k hk_bad) := dite_eq_left hk_bad
          exact hspec ⟨fq k, hueq ▸ hk_eq⟩
    filter_upwards [hev_ne0, hev_zd, hev_div] with k h1 h2 h3 using ⟨h1, h2, h3⟩
  · intro hev
    classical
    refine ⟨fun h0 => ?_, ?_, ?_⟩
    · obtain ⟨k, hk, hk0⟩ := (hev.and (Filter.Germ.coe_eq.mp h0)).exists
      exact hk.1 hk0
    · let ySeq : ℕ → R := fun k =>
        if h : ∃ u : R, u ≠ 0 ∧ f k * u = 0 then Classical.choose h else 0
      refine ⟨(ySeq : Filter.Germ (omegaUltra : Filter ℕ) R), fun h0 => ?_, ?_⟩
      · obtain ⟨k, hk, hk0⟩ := (hev.and (Filter.Germ.coe_eq.mp h0)).exists
        have h1 : ySeq k = Classical.choose hk.2.1 := dite_eq_left hk.2.1
        exact (Classical.choose_spec hk.2.1).1 (h1 ▸ hk0)
      · apply Filter.Germ.coe_eq.mpr
        exact hev.mono fun k hk => by
          dsimp only [ySeq]; rw [dite_eq_left hk.2.1]; exact (Classical.choose_spec hk.2.1).2
    · intro y hy
      induction y using Filter.Germ.inductionOn with
      | h fy =>
        rw [germ_coe_pow_w12] at hy
        have hev_y := (Filter.Germ.coe_eq.mp hy).and hev
        have hex : ∀ k, (fy k) ^ p = 0 ∧ IsSubCritElem p R (f k) → ∃ q, fy k = f k * q :=
          fun k hk => hk.2.2.2 (fy k) hk.1
        let qSeq : ℕ → R := fun k =>
          if h : (fy k) ^ p = 0 ∧ IsSubCritElem p R (f k) then Classical.choose (hex k h) else 0
        refine ⟨(qSeq : Filter.Germ (omegaUltra : Filter ℕ) R), Filter.Germ.coe_eq.mpr (hev_y.mono fun k hk => ?_)⟩
        dsimp only [qSeq]; rw [dite_eq_left hk]; exact Classical.choose_spec (hex k hk)

theorem psiUltra_preserves_isSubCritElem_iff (p : ℕ) [Fact p.Prime] (a : R1Quot p) :
    IsSubCritElem p (RCritUltra p) (psiUltra p a) ↔ IsSubCritElem p (R1Quot p) a := by
  change IsSubCritElem p (Filter.Germ (omegaUltra : Filter ℕ) (RCrit p))
    ((fun m => toRCrit p 0 (psiMap p m a)) : Filter.Germ (omegaUltra : Filter ℕ) (RCrit p)) ↔ _
  rw [isSubCritElem_germ_iff]
  constructor
  · intro hev; obtain ⟨m, hm⟩ := hev.exists
    exact (psiMap_preserves_isSubCritElem_iff p m a).mp ((toRCrit_preserves_isSubCritElem_iff p 0 _).mp hm)
  · intro ha
    filter_upwards with m
    exact (toRCrit_preserves_isSubCritElem_iff p 0 _).mpr ((psiMap_preserves_isSubCritElem_iff p m a).mpr ha)

theorem rcritToUltraPow_preserves_isSubCritElem_iff (p : ℕ) [hp : Fact p.Prime] (a : RCrit p) :
    IsSubCritElem p (R1Ultra p) (rcritToUltraPow p a) ↔ IsSubCritElem p (RCrit p) a := by
  have hp2 : 2 ≤ p := hp.out.two_le
  obtain ⟨n, x, rfl⟩ := exists_toRCrit p a
  have hseq : rcritToUltraPow p (toRCrit p n x) =
      ((fun k => if n ≤ p ^ k then asExtIter p (p ^ k - n) x else 0) : R1Ultra p) := rfl
  rw [hseq, isSubCritElem_germ_iff, toRCrit_preserves_isSubCritElem_iff]
  constructor
  · intro hev
    obtain ⟨k, hk_sub, hk_n⟩ := (hev.and (eventually_ge_omegaUltra n)).exists
    have hpk : n ≤ p ^ k := le_trans hk_n (le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hp2 k))
    simp only [hpk, ite_true] at hk_sub
    exact (asExtIter_preserves_isSubCritElem_iff p (p ^ k - n) x).mp hk_sub
  · intro hx
    refine (eventually_ge_omegaUltra n).mono fun k hk => ?_
    have hpk : n ≤ p ^ k := le_trans hk (le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hp2 k))
    simp only [hpk, ite_true]
    exact (asExtIter_preserves_isSubCritElem_iff p (p ^ k - n) x).mpr hx

private theorem r1Coeff_mul_of_valGe_w12 (p : ℕ) [Fact p.Prime] {q₁ q₂ : ℚ}
    (h1 : q₁ < 1) (h2 : q₂ < 1) (hsum : q₁ + q₂ < 1) {x y : R1Quot p}
    (hx : R1ValGe p q₁ x) (hy : R1ValGe p q₂ y) :
    r1Coeff p (q₁ + q₂) hsum (x * y) = r1Coeff p q₁ h1 x * r1Coeff p q₂ h2 y := by
  obtain ⟨fx, hfx_eq⟩ := Quotient.exists_rep x
  obtain ⟨fy, hfy_eq⟩ := Quotient.exists_rep y
  have hfx : InR1 p fx.1 := fx.2
  have hfy : InR1 p fy.1 := fy.2
  have hmx : x = mkR1 p fx.1 hfx := hfx_eq.symm
  have hmy : y = mkR1 p fy.1 hfy := hfy_eq.symm
  rw [hmx, hmy, ← mkR1_mul, r1Coeff_mkR1, r1Coeff_mkR1, r1Coeff_mkR1, HahnSeries.coeff_mul]
  have hx_lt : ∀ r < q₁, fx.1.coeff r = 0 := fun r hr => by
    have := hx r (lt_trans hr h1) hr; rwa [hmx, r1Coeff_mkR1] at this
  have hy_lt : ∀ r < q₂, fy.1.coeff r = 0 := fun r hr => by
    have := hy r (lt_trans hr h2) hr; rwa [hmy, r1Coeff_mkR1] at this
  by_cases hmem : (q₁, q₂) ∈ Finset.antidiagonal fx.1.isPWO_support fy.1.isPWO_support (q₁ + q₂)
  · rw [Finset.sum_eq_single (q₁, q₂)]
    · intro ab hab hne
      rw [Finset.mem_antidiagonal] at hab
      by_cases hlt : ab.1 < q₁
      · rw [hx_lt ab.1 hlt, zero_mul]
      · have hgt : q₁ < ab.1 := lt_of_le_of_ne (not_lt.mp hlt) fun heq => hne (Prod.ext heq.symm (by linarith [hab.2.2]))
        rw [hy_lt ab.2 (by linarith [hab.2.2]), mul_zero]
    · intro hnot; exact absurd hmem hnot
  · have hzero : fx.1.coeff q₁ * fy.1.coeff q₂ = 0 := by
      by_contra hne
      have h1' : q₁ ∈ fx.1.support := (HahnSeries.mem_support _ _).mpr (left_ne_zero_of_mul hne)
      have h2' : q₂ ∈ fy.1.support := (HahnSeries.mem_support _ _).mpr (right_ne_zero_of_mul hne)
      exact hmem (Finset.mem_antidiagonal.mpr ⟨h1', h2', rfl⟩)
    rw [hzero]
    refine Finset.sum_eq_zero fun ab hab => ?_
    rw [Finset.mem_antidiagonal] at hab
    by_cases hlt : ab.1 < q₁
    · rw [hx_lt ab.1 hlt, zero_mul]
    · by_cases heq : ab.1 = q₁
      · have h2eq : ab.2 = q₂ := by linarith [hab.2.2]
        have hpair : ab = (q₁, q₂) := Prod.ext heq h2eq
        exact absurd (Finset.mem_antidiagonal.mpr (hpair ▸ hab)) hmem
      · rw [hy_lt ab.2 (by linarith [lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq), hab.2.2]), mul_zero]

private theorem hasLeadingVal_pow_w12 (p : ℕ) [Fact p.Prime] {q : ℚ} {hq1 : q < 1} {x : R1Quot p}
    (hx : HasLeadingVal p q hq1 x) :
    ∀ (k : ℕ) (_hk : 1 ≤ k) (hkq1 : (k : ℚ) * q < 1),
      HasLeadingVal p ((k : ℚ) * q) hkq1 (x ^ k) ∧
      r1Coeff p ((k : ℚ) * q) hkq1 (x ^ k) = (r1Coeff p q hq1 x) ^ k := by
  have hx0 : x ≠ 0 := fun h0 => hx.1 (by rw [h0, r1Coeff_zero])
  have hq0 : 0 ≤ q := by
    obtain ⟨α, _, hα0, _, hαl⟩ := exists_leadingVal_of_ne_zero p hx0
    rwa [leadingVal_unique p hx hαl]
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ hkq1
    cases k with
    | zero =>
      have h1q : ((0 + 1 : ℕ) : ℚ) * q = q := by simp
      have hpow1 : x ^ (0 + 1) = x := pow_one x
      have hpow1' : r1Coeff p q hq1 x ^ (0 + 1) = r1Coeff p q hq1 x := pow_one _
      rw [hpow1, hpow1']
      exact ⟨hasLeadingVal_congr_w12 p h1q.symm hx, r1Coeff_congr_w12 p hkq1 hq1 h1q x⟩
    | succ k =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      have hsum : ((k + 1 : ℕ) : ℚ) * q + q = ((k + 2 : ℕ) : ℚ) * q := by push_cast; ring
      have hprev_lt : ((k + 1 : ℕ) : ℚ) * q < 1 := by linarith
      obtain ⟨hpl, hpc⟩ := ih hk1 hprev_lt
      have hmul := hasLeadingVal_mul_w12 p (by rwa [hsum]) hpl hx
      rw [← pow_succ] at hmul
      refine ⟨hasLeadingVal_congr_w12 p hsum hmul.1, ?_⟩
      rw [r1Coeff_congr_w12 p hkq1 (by rwa [hsum]) hsum.symm, hmul.2, hpc, ← pow_succ]

private theorem r1_nilpotent_as_absorb (p : ℕ) [hp : Fact p.Prime] {r : R1Quot p}
    (hr0 : r1Coeff p 0 one_pos r = 0) :
    ∃ u : R1Quot p, u ^ p - u = -r := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  obtain ⟨M, hM⟩ := exists_inR1Layer p r
  have hr_ge : R1ValGe p (1 / (p : ℚ) ^ M) r := by
    intro q hq1 hq_lt
    by_contra hne
    obtain ⟨k, hk⟩ := hM q hq1 hne
    have hk_lt1 : k < 1 := by
      have : (k : ℚ) / (p : ℚ) ^ M < 1 / (p : ℚ) ^ M := hk ▸ hq_lt
      have : (k : ℚ) < 1 := (div_lt_div_iff_of_pos_right (pow_pos hp_pos M)).mp this
      exact_mod_cast this
    have hk0 : k = 0 := by omega
    rw [hk0, Nat.cast_zero, zero_div] at hk
    exact hne (by rw [r1Coeff_congr_w12 p hq1 one_pos hk, hr0])
  -- `r ^ (p ^ M) = 0`:
  have hr_nil : r ^ (p ^ M) = 0 := by
    rw [← r1ValGe_one_iff_eq_zero p]
    have hpow : ∀ n : ℕ, R1ValGe p ((n : ℚ) * (1 / (p : ℚ) ^ M)) (r ^ n) := by
      intro n; induction n with
      | zero => rw [Nat.cast_zero, zero_mul, pow_zero]; exact r1ValGe_zero_all p 1
      | succ n ihn =>
        rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
        exact r1ValGe_mul p ihn hr_ge
    have h1 := hpow (p ^ M)
    rwa [Nat.cast_pow, mul_one_div_cancel (pow_pos hp_pos M).ne'] at h1
  refine ⟨∑ j ∈ Finset.range M, r ^ (p ^ j), ?_⟩
  rw [r1_sum_pow_prime_w12]
  have hshift : ∑ j ∈ Finset.range M, (r ^ (p ^ j)) ^ p = ∑ j ∈ Finset.range M, r ^ (p ^ (j + 1)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← pow_mul, ← pow_succ]
  rw [hshift, ← Finset.sum_sub_distrib, Finset.sum_range_sub (fun j => r ^ (p ^ j)), pow_zero, pow_one, hr_nil, zero_sub]

/-- **HEADLINE THEOREM 4B-I (All-Prime Arbitrary-Valuation Artin–Schreier Reflection Across `psiUltra p`):**
For EVERY prime `p ≥ 2`, EVERY `a : R1Quot p` with `IsSubCritElem p (R1Quot p) a` (`0 < v(a) ≤ 1/p`),
and EVERY `c : R1Quot p`:
`(∃ z : RCritUltra p, z ^ p - (psiUltra p a) ^ (p - 1) * z = psiUltra p c) ↔ InHR1 p a c`!
(Includes the exact constant-term obstruction at `0 < v(a) < 1/p`!) -/
theorem psiUltra_arbVal_AS_iff (p : ℕ) [hp : Fact p.Prime] {a : R1Quot p}
    (ha : IsSubCritElem p (R1Quot p) a) (c : R1Quot p) :
    (∃ z : RCritUltra p, z ^ p - (psiUltra p a) ^ (p - 1) * z = psiUltra p c) ↔ InHR1 p a c := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.one_lt
  have h1p_lt1 : (1 : ℚ) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; exact hp_gt1
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨α, hα1, hα_pos, hα_le, ha_lead⟩ := (isSubCritElem_R1_iff_hasLeadingVal p a).mp ha
    rcases eq_or_lt_of_le hα_le with hα_eq | hα_lt
    · -- Case 1: `α = 1 / p` -> `IsInvPElem p (R1Quot p) a`, direct from `psiUltra_inH_iff`!
      subst hα_eq
      have ha_inv : IsInvPElem p (R1Quot p) a := by
        refine ⟨ha.1, ?_, ha.2.2⟩
        rw [← r1ValGe_one_iff_eq_zero p]
        have hpow : ∀ k : ℕ, R1ValGe p ((k : ℚ) * (1 / (p : ℚ))) (a ^ k) := by
          intro k; induction k with
          | zero => simp [r1ValGe_zero_all]
          | succ k ihk =>
            rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
            exact r1ValGe_mul p ihk (fun q _ hq => ha_lead.2 q hq)
        have h1 := hpow p
        rwa [mul_one_div_cancel hp_pos.ne'] at h1
      exact (psiUltra_inH_iff p ha_inv c).mp ⟨z, hz⟩
    · -- Case 2: `0 < α < 1 / p` -> scale by `t^d` (`d = 1/p - α`) + absorb `r₊` + force `r₀ = 0` via Łoś + Fermat!
      set d : ℚ := 1 / (p : ℚ) - α
      have hd_pos : 0 < d := by dsimp only [d]; linarith
      have hd_lt1 : d < 1 := by dsimp only [d]; linarith
      obtain ⟨Ma, hMa⟩ := exists_inR1Layer p a
      obtain ⟨ra, hra⟩ := hMa α hα1 ha_lead.1
      have hd_zinvp : IsZInvP p d :=
        isZInvP_sub (isZInvP_inv_pow_w12 p 1 |> fun h => by simpa [pow_one] using h)
          ⟨ra, Ma, by simpa using hra⟩
      set td : R1Quot p := monomR1 p d hd_pos.le hd_zinvp
      have htd_lead : HasLeadingVal p d hd_lt1 td := by
        refine ⟨?_, fun q hq => r1ValGe_of_monom_w12 p d hd_pos.le hd_zinvp q (lt_trans hq hd_lt1) hq⟩
        dsimp only [td]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same]; exact one_ne_zero
      set a' : R1Quot p := td * a
      set c' : R1Quot p := td ^ p * c
      have ha'_lead : HasLeadingVal p (1 / (p : ℚ)) h1p_lt1 a' := by
        have hsum : d + α = 1 / (p : ℚ) := by dsimp only [d]; ring
        have hmul := (hasLeadingVal_mul_w12 p (by rwa [hsum]) htd_lead ha_lead).1
        exact hasLeadingVal_congr_w12 p hsum hmul
      have ha'_inv : IsInvPElem p (R1Quot p) a' := by
        refine ⟨fun h0 => ha'_lead.1 (h0 ▸ r1Coeff_zero p _ h1p_lt1), ?_, fun y hy => ?_⟩
        · rw [← r1ValGe_one_iff_eq_zero p]
          have hpow : ∀ k : ℕ, R1ValGe p ((k : ℚ) * (1 / (p : ℚ))) (a' ^ k) := by
            intro k; induction k with
            | zero => simp [r1ValGe_zero_all]
            | succ k ihk =>
              rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
              exact r1ValGe_mul p ihk (fun q _ hq => ha'_lead.2 q hq)
          have h1 := hpow p; rwa [mul_one_div_cancel hp_pos.ne'] at h1
        · rw [R1_dvd_iff_valGe]
          refine ⟨fun h0 => (ha'_lead.1 (h0 ▸ r1Coeff_zero p _ h1p_lt1)).elim, fun q hq1 hql => ?_⟩
          rw [leadingVal_unique p hql ha'_lead]
          have hpow := (r1ValGe_one_iff_eq_zero p).mpr hy
          exact r1ValGe_of_pow_prime_valGe p le_rfl (by rwa [mul_one_div_cancel hp_pos.ne'])
      -- Pull back scaled solution via `psiUltra_inH_iff`:
      have hscaled_ultra : ∃ w : RCritUltra p,
          w ^ p - (psiUltra p a') ^ (p - 1) * w = psiUltra p c' := by
        refine ⟨psiUltra p td * z, ?_⟩
        have hpow_td : (psiUltra p td) ^ (p - 1) * psiUltra p td = (psiUltra p td) ^ p := by
          rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
        dsimp only [a', c']
        rw [map_mul, map_mul, map_pow, mul_pow, mul_pow]
        calc psiUltra p td ^ p * z ^ p -
              psiUltra p td ^ (p - 1) * psiUltra p a ^ (p - 1) * (psiUltra p td * z)
            = psiUltra p td ^ p * z ^ p -
              (psiUltra p td ^ (p - 1) * psiUltra p td) * (psiUltra p a ^ (p - 1) * z) := by ring
          _ = psiUltra p td ^ p * (z ^ p - psiUltra p a ^ (p - 1) * z) := by rw [hpow_td]; ring
          _ = psiUltra p td ^ p * psiUltra p c := by rw [hz]
      obtain ⟨w, hw⟩ := (psiUltra_inH_iff p ha'_inv c').mp hscaled_ultra
      -- Step 1: `R1ValGe p d w`, hence `td ∣ w`!
      have hw_valGe : R1ValGe p d w := by
        by_contra hnot
        have hw_ne0 : w ≠ 0 := fun h0 => hnot (h0 ▸ r1ValGe_zero p d)
        obtain ⟨β, hβ1, _, _, hw_lead⟩ := exists_leadingVal_of_ne_zero p hw_ne0
        have hβ_lt_d : β < d := by
          by_contra hge
          exact hnot (fun q _ hq => hw_lead.2 q (lt_of_lt_of_le hq (not_lt.mp hge)))
        have hpβ_lt1 : (p : ℚ) * β < 1 := by
          have : (p : ℚ) * d = 1 - (p : ℚ) * α := by dsimp only [d]; field_simp [hp_pos.ne']
          have h1 : (p : ℚ) * β < (p : ℚ) * d := mul_lt_mul_of_pos_left hβ_lt_d hp_pos
          linarith [mul_pos hp_pos hα_pos]
        have hwp_lead := (hasLeadingVal_pow_w12 p hw_lead p hp.out.one_le hpβ_lt1).1
        have ha'pm1_ge : R1ValGe p (((p : ℚ) - 1) / (p : ℚ)) (a' ^ (p - 1)) := by
          have hpow : ∀ k : ℕ, R1ValGe p ((k : ℚ) * (1 / (p : ℚ))) (a' ^ k) := by
            intro k; induction k with
            | zero => simp [r1ValGe_zero_all]
            | succ k ihk =>
              rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
              exact r1ValGe_mul p ihk (fun q _ hq => ha'_lead.2 q hq)
          have h1 := hpow (p - 1)
          rw [Nat.cast_sub hp.out.one_le, Nat.cast_one, show ((p : ℚ) - 1) * (1 / (p : ℚ)) = ((p : ℚ) - 1) / (p : ℚ) by ring] at h1
          exact h1
        have hlin_ge : R1ValGe p (((p : ℚ) - 1) / (p : ℚ) + β) (a' ^ (p - 1) * w) :=
          r1ValGe_mul p ha'pm1_ge (fun q _ hq => hw_lead.2 q hq)
        have htdp_ge : R1ValGe p ((p : ℚ) * d) (td ^ p) := by
          dsimp only [td]; rw [monomR1_pow_w12]; exact r1ValGe_of_monom_w12 p _ _ _
        have hc'_ge : R1ValGe p ((p : ℚ) * d) c' := by
          have := r1ValGe_mul p htdp_ge (r1ValGe_zero_all p c); rwa [add_zero] at this
        have hwp_eq : w ^ p = a' ^ (p - 1) * w + c' := by rw [add_comm]; exact eq_add_of_sub_eq hw
        have hlt_lin : (p : ℚ) * β < ((p : ℚ) - 1) / (p : ℚ) + β := by
          have h1 : β < 1 / (p : ℚ) := by dsimp only [d] at hβ_lt_d; linarith
          have h2 : ((p : ℚ) - 1) * β < ((p : ℚ) - 1) * (1 / (p : ℚ)) :=
            mul_lt_mul_of_pos_left h1 (sub_pos.mpr hp_gt1)
          have h3 : ((p : ℚ) - 1) * (1 / (p : ℚ)) = ((p : ℚ) - 1) / (p : ℚ) := by ring
          linarith
        have hlt_c' : (p : ℚ) * β < (p : ℚ) * d := mul_lt_mul_of_pos_left hβ_lt_d hp_pos
        have h0 : r1Coeff p ((p : ℚ) * β) hpβ_lt1 (w ^ p) = 0 := by
          rw [hwp_eq, r1Coeff_add, hlin_ge _ hpβ_lt1 hlt_lin, hc'_ge _ hpβ_lt1 hlt_c', add_zero]
        exact hwp_lead.1 h0
      have htd_dvd_w : td ∣ w := by
        rw [R1_dvd_iff_valGe]
        refine ⟨fun h0 => (htd_lead.1 (h0 ▸ r1Coeff_zero p d hd_lt1)).elim, fun q hq1 hql => ?_⟩
        rw [leadingVal_unique p hql htd_lead]; exact hw_valGe
      obtain ⟨z₁, hz₁_eq⟩ := htd_dvd_w
      -- Step 2: `a ^ p ∣ (z₁ ^ p - a ^ (p - 1) * z₁ - c)`!
      set err : R1Quot p := z₁ ^ p - a ^ (p - 1) * z₁ - c
      have htdp_mul_err : td ^ p * err = 0 := by
        have hpow_td : td ^ (p - 1) * td = td ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
        dsimp only [err]
        calc td ^ p * (z₁ ^ p - a ^ (p - 1) * z₁ - c)
            = (td * z₁) ^ p - (td ^ (p - 1) * td) * (a ^ (p - 1) * z₁) - td ^ p * c := by rw [mul_pow, hpow_td]; ring
          _ = w ^ p - a' ^ (p - 1) * w - c' := by dsimp only [a', c']; rw [hz₁_eq, mul_pow]; ring
          _ = 0 := sub_eq_zero.mpr hw
      have hpα_lt1 : (p : ℚ) * α < 1 := by
        have := mul_lt_mul_of_pos_left hα_lt hp_pos
        rwa [mul_one_div_cancel hp_pos.ne'] at this
      have hpd_lt1 : (p : ℚ) * d < 1 := by
        have : (p : ℚ) * d = 1 - (p : ℚ) * α := by dsimp only [d]; field_simp [hp_pos.ne']
        linarith [mul_pos hp_pos hα_pos]
      have htdp_lead := (hasLeadingVal_pow_w12 p htd_lead p hp.out.one_le hpd_lt1).1
      have herr_ge : R1ValGe p ((p : ℚ) * α) err := by
        by_contra hnot
        have herr_ne : err ≠ 0 := fun h0 => hnot (h0 ▸ r1ValGe_zero p _)
        obtain ⟨β, hβ1, _, _, herr_lead⟩ := exists_leadingVal_of_ne_zero p herr_ne
        have hβ_lt : β < (p : ℚ) * α := by
          by_contra hge; exact hnot (fun q _ hq => herr_lead.2 q (lt_of_lt_of_le hq (not_lt.mp hge)))
        have hsum_lt1 : (p : ℚ) * d + β < 1 := by
          have : (p : ℚ) * d + (p : ℚ) * α = 1 := by dsimp only [d]; field_simp [hp_pos.ne']; ring
          linarith
        have hmul := (hasLeadingVal_mul_w12 p hsum_lt1 htdp_lead herr_lead).1
        exact hmul.1 (by rw [htdp_mul_err, r1Coeff_zero])
      have hap_lead := (hasLeadingVal_pow_w12 p ha_lead p hp.out.one_le hpα_lt1).1
      have hap_dvd_err : a ^ p ∣ err := by
        rw [R1_dvd_iff_valGe]
        refine ⟨fun h0 => (hap_lead.1 (h0 ▸ r1Coeff_zero p _ hpα_lt1)).elim, fun q hq1 hql => ?_⟩
        rw [leadingVal_unique p hql hap_lead]; exact herr_ge
      obtain ⟨r, hr_eq⟩ := hap_dvd_err
      -- Step 3: Split `r = mkScalar p r₀ + rPos` and absorb `rPos`!
      set r₀ : ZMod p := r1Coeff p 0 one_pos r
      set rPos : R1Quot p := r - mkScalar p r₀
      have hrPos_0 : r1Coeff p 0 one_pos rPos = 0 := by
        dsimp only [rPos, r₀]; rw [r1Coeff_sub]; unfold mkScalar
        rw [r1Coeff_mkR1, HahnSeries.coeff_single_same, sub_self]
      obtain ⟨u, hu⟩ := r1_nilpotent_as_absorb p hrPos_0
      set z₀ : R1Quot p := z₁ + a * u
      have hz₀_eq : z₀ ^ p - a ^ (p - 1) * z₀ = c + a ^ p * mkScalar p r₀ := by
        have hpow_a : a ^ (p - 1) * a = a ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
        have hz₁_eq2 : z₁ ^ p - a ^ (p - 1) * z₁ = c + a ^ p * r := by
          have : err = a ^ p * r := hr_eq; dsimp only [err] at this; exact sub_eq_iff_eq_add'.mp this
        have hr_split : r = mkScalar p r₀ + rPos := by dsimp only [rPos]; ring
        dsimp only [z₀]
        rw [add_pow_char, mul_pow]
        calc z₁ ^ p + a ^ p * u ^ p - a ^ (p - 1) * (z₁ + a * u)
            = (z₁ ^ p - a ^ (p - 1) * z₁) + a ^ p * u ^ p - (a ^ (p - 1) * a) * u := by ring
          _ = (c + a ^ p * (mkScalar p r₀ + rPos)) + a ^ p * (u ^ p - u) := by rw [hz₁_eq2, hr_split, hpow_a]; ring
          _ = c + a ^ p * mkScalar p r₀ := by rw [hu]; ring
      -- Step 4: Force `r₀ = 0` via `z ∈ RCritUltra p`, Łoś, `asExtIter`, and Fermat!
      have hr₀_zero : r₀ = 0 := by
        have hΔ_eq : (psiUltra p z₀ - z) ^ p - (psiUltra p a) ^ (p - 1) * (psiUltra p z₀ - z) =
            (psiUltra p a) ^ p * ((r₀.val : ℕ) : RCritUltra p) := by
          have _ : CharP (RCritUltra p) p := charP_of_inj_w12 (psiUltra p) (psiUltra_injective p)
          have hz₀_u : (psiUltra p z₀) ^ p - (psiUltra p a) ^ (p - 1) * psiUltra p z₀ =
              psiUltra p c + (psiUltra p a) ^ p * psiUltra p (mkScalar p r₀) := by
            rw [← map_pow, ← map_pow, ← map_mul, ← map_sub, hz₀_eq, map_add, map_mul, map_pow]
          have hsc : psiUltra p (mkScalar p r₀) = ((r₀.val : ℕ) : RCritUltra p) := by
            have h1 : mkScalar p r₀ = ((r₀.val : ℕ) : R1Quot p) := by
              rw [mkScalar_natCast_w12, ZMod.natCast_zmod_val]
            rw [h1, map_natCast]
          rw [hsc] at hz₀_u
          rw [sub_pow_char]
          calc psiUltra p z₀ ^ p - z ^ p - psiUltra p a ^ (p - 1) * (psiUltra p z₀ - z)
              = (psiUltra p z₀ ^ p - psiUltra p a ^ (p - 1) * psiUltra p z₀) -
                (z ^ p - psiUltra p a ^ (p - 1) * z) := by ring
            _ = (psiUltra p c + psiUltra p a ^ p * (r₀.val : RCritUltra p)) - psiUltra p c := by rw [hz₀_u, hz]
            _ = psiUltra p a ^ p * (r₀.val : RCritUltra p) := add_sub_cancel_left _ _
        generalize hΔdef : psiUltra p z₀ - z = Δ at hΔ_eq
        clear hΔdef
        induction Δ using Filter.Germ.inductionOn with
        | h fΔ =>
          have hnat_germ : ((r₀.val : ℕ) : RCritUltra p) =
              ((fun _ : ℕ => ((r₀.val : ℕ) : RCrit p)) : RCritUltra p) := by
            have hnat : ∀ n : ℕ, (n : RCritUltra p) = ((fun _ : ℕ => (n : RCrit p)) : RCritUltra p) := fun n => by
              induction n with
              | zero => rfl
              | succ n ihn => rw [Nat.cast_succ, ihn]; apply Filter.Germ.coe_eq.mpr; filter_upwards with k; simp
            exact hnat r₀.val
          have hlhs : ((fΔ : RCritUltra p) ^ p - (psiUltra p a) ^ (p - 1) * (fΔ : RCritUltra p)) =
              ((fun m => (fΔ m) ^ p - (toRCrit p 0 (psiMap p m a)) ^ (p - 1) * fΔ m) : RCritUltra p) := by
            change ((fΔ : RCritUltra p) ^ p - ((fun m => toRCrit p 0 (psiMap p m a)) : RCritUltra p) ^ (p - 1) * (fΔ : RCritUltra p)) = _
            rw [germ_coe_pow_w12, germ_coe_pow_w12]
            apply Filter.Germ.coe_eq.mpr; filter_upwards with m; rfl
          have hrhs : (psiUltra p a) ^ p * ((r₀.val : ℕ) : RCritUltra p) =
              ((fun m => (toRCrit p 0 (psiMap p m a)) ^ p * ((r₀.val : ℕ) : RCrit p)) : RCritUltra p) := by
            change ((fun m => toRCrit p 0 (psiMap p m a)) : RCritUltra p) ^ p * ((r₀.val : ℕ) : RCritUltra p) = _
            rw [germ_coe_pow_w12, hnat_germ]
            apply Filter.Germ.coe_eq.mpr; filter_upwards with m; rfl
          rw [hlhs, hrhs] at hΔ_eq
          obtain ⟨m, hm⟩ := (Filter.Germ.coe_eq.mp hΔ_eq).exists
          obtain ⟨K, dK, hdK⟩ := exists_toRCrit p (fΔ m)
          set AK : R1Quot p := asExtIter p K (psiMap p m a)
          have hliftA : toRCrit p 0 (psiMap p m a) = toRCrit p K AK := by
            change mkRCrit p 0 (psiMap p m a) = mkRCrit p K _
            rw [mkRCrit_eq_iff]; exact ⟨K, Nat.zero_le K, le_rfl, by simp [AK, asExtIter_zero]⟩
          dsimp only at hm
          rw [← hdK, hliftA] at hm
          have hsc_K : ((r₀.val : ℕ) : RCrit p) = toRCrit p K (mkScalar p r₀) := by
            have h1 : mkScalar p r₀ = ((r₀.val : ℕ) : R1Quot p) := by
              rw [mkScalar_natCast_w12, ZMod.natCast_zmod_val]
            rw [h1, map_natCast]
          have hR1_eq : dK ^ p - AK ^ (p - 1) * dK = AK ^ p * mkScalar p r₀ :=
            toRCrit_injective p K (by
              rw [map_sub, map_mul, map_mul, map_pow, map_pow, map_pow, ← hsc_K]
              exact hm)
          have hAK_lead : HasLeadingVal p α hα1 AK :=
            asExtIter_preserves_leadingVal_w12 p K (psiMap_preserves_leadingVal p m ha_lead).1
          -- Show `R1ValGe p α dK`!
          have hdK_ge : R1ValGe p α dK := by
            by_contra hnot
            have hdK_ne : dK ≠ 0 := fun h0 => hnot (h0 ▸ r1ValGe_zero p α)
            obtain ⟨β, hβ1, _, _, hdK_lead⟩ := exists_leadingVal_of_ne_zero p hdK_ne
            have hβ_lt : β < α := by
              by_contra hge; exact hnot (fun q _ hq => hdK_lead.2 q (lt_of_lt_of_le hq (not_lt.mp hge)))
            have hpβ_lt1 : (p : ℚ) * β < 1 := by linarith [mul_lt_mul_of_pos_left hβ_lt hp_pos]
            have hdp_lead := (hasLeadingVal_pow_w12 p hdK_lead p hp.out.one_le hpβ_lt1).1
            have hAKpm1_ge : R1ValGe p (((p - 1 : ℕ) : ℚ) * α) (AK ^ (p - 1)) := by
              have hpm1_lt1 : ((p - 1 : ℕ) : ℚ) * α < 1 := by
                rw [Nat.cast_sub hp.out.one_le, Nat.cast_one]; linarith
              have hl := (hasLeadingVal_pow_w12 p hAK_lead (p - 1) (Nat.sub_pos_of_lt hp.out.one_lt) hpm1_lt1).1
              exact fun q _ hq => hl.2 q hq
            have hlin_ge : R1ValGe p (((p - 1 : ℕ) : ℚ) * α + β) (AK ^ (p - 1) * dK) :=
              r1ValGe_mul p hAKpm1_ge (fun q _ hq => hdK_lead.2 q hq)
            have hAKp_ge : R1ValGe p ((p : ℚ) * α) (AK ^ p) :=
              fun q _ hq => (hasLeadingVal_pow_w12 p hAK_lead p hp.out.one_le hpα_lt1).1.2 q hq
            have hrhs_ge : R1ValGe p ((p : ℚ) * α) (AK ^ p * mkScalar p r₀) := by
              have := r1ValGe_mul p hAKp_ge (r1ValGe_zero_all p (mkScalar p r₀)); rwa [add_zero] at this
            have hdp_eq : dK ^ p = AK ^ (p - 1) * dK + AK ^ p * mkScalar p r₀ := by
              rw [add_comm]; exact eq_add_of_sub_eq hR1_eq
            have hlt1 : (p : ℚ) * β < ((p - 1 : ℕ) : ℚ) * α + β := by
              rw [Nat.cast_sub hp.out.one_le, Nat.cast_one]
              nlinarith [sub_pos.mpr hp_gt1]
            have hlt2 : (p : ℚ) * β < (p : ℚ) * α := mul_lt_mul_of_pos_left hβ_lt hp_pos
            have h0 : r1Coeff p ((p : ℚ) * β) hpβ_lt1 (dK ^ p) = 0 := by
              rw [hdp_eq, r1Coeff_add, hlin_ge _ hpβ_lt1 hlt1, hrhs_ge _ hpβ_lt1 hlt2, add_zero]
            exact hdp_lead.1 h0
          -- Compare coefficients at `(p : ℚ) * α < 1` using Fermat's Little Theorem!
          have hcoeff := congrArg (r1Coeff p ((p : ℚ) * α) hpα_lt1) hR1_eq
          rw [r1Coeff_sub, r1Coeff_pow_prime_w12 p dK α hα1 hpα_lt1] at hcoeff
          have hpm1_lt1 : ((p - 1 : ℕ) : ℚ) * α < 1 := by
            rw [Nat.cast_sub hp.out.one_le, Nat.cast_one]; linarith
          have hsum_α : ((p - 1 : ℕ) : ℚ) * α + α = (p : ℚ) * α := by
            rw [Nat.cast_sub hp.out.one_le, Nat.cast_one]; ring
          have hAKpm1 := hasLeadingVal_pow_w12 p hAK_lead (p - 1) (Nat.sub_pos_of_lt hp.out.one_lt) hpm1_lt1
          have hlin_c : r1Coeff p ((p : ℚ) * α) hpα_lt1 (AK ^ (p - 1) * dK) =
              (r1Coeff p α hα1 AK) ^ (p - 1) * r1Coeff p α hα1 dK := by
            rw [r1Coeff_congr_w12 p hpα_lt1 (by rwa [hsum_α]) hsum_α.symm,
              r1Coeff_mul_of_valGe_w12 p hpm1_lt1 hα1 (by rwa [hsum_α])
                (fun q _ hq => hAKpm1.1.2 q hq) hdK_ge, hAKpm1.2]
          have hfermat : (r1Coeff p α hα1 AK) ^ (p - 1) = 1 :=
            ZMod.pow_card_sub_one_eq_one hAK_lead.1
          rw [hlin_c, hfermat, one_mul, sub_self, mul_comm (AK ^ p), r1Coeff_mkScalar_mul_w12,
            (hasLeadingVal_pow_w12 p hAK_lead p hp.out.one_le hpα_lt1).2, ZMod.pow_card] at hcoeff
          exact (mul_eq_zero.mp hcoeff.symm).resolve_right hAK_lead.1
      rw [hr₀_zero, mkScalar_zero, mul_zero, add_zero] at hz₀_eq
      exact ⟨z₀, hz₀_eq⟩
  · rintro ⟨z, hz⟩
    refine ⟨psiUltra p z, ?_⟩
    rw [← map_pow, ← map_pow, ← map_mul, ← map_sub, hz]

/-- Extended quantifier-free `L_wild^+(p)` language adding arbitrary-valuation Artin–Schreier
predicates `arbAS f g` (`IsSubCritElem p R (eval f) ∧ ∃ z, z^p - (eval f)^(p-1) * z = eval g`). -/
inductive LWildExtQF (p m : ℕ) : Type
  | eq    (f g : MvPolynomial (Fin m) ℤ) : LWildExtQF p m
  | dvd   (f g : MvPolynomial (Fin m) ℤ) : LWildExtQF p m
  | inH   (f g : MvPolynomial (Fin m) ℤ) : LWildExtQF p m
  | arbAS (f g : MvPolynomial (Fin m) ℤ) : LWildExtQF p m
  | not   (φ : LWildExtQF p m) : LWildExtQF p m
  | and   (φ ψ : LWildExtQF p m) : LWildExtQF p m

def LWildExtQF.eval {p m : ℕ} (R : Type*) [CommRing R] (v : Fin m → R) : LWildExtQF p m → Prop
  | .eq f g    => MvPolynomial.eval₂ (Int.castRingHom R) v f = MvPolynomial.eval₂ (Int.castRingHom R) v g
  | .dvd f g   => MvPolynomial.eval₂ (Int.castRingHom R) v f ∣ MvPolynomial.eval₂ (Int.castRingHom R) v g
  | .inH f g   =>
      IsInvPElem p R (MvPolynomial.eval₂ (Int.castRingHom R) v f) ∧
      ∃ z : R, z ^ p - (MvPolynomial.eval₂ (Int.castRingHom R) v f) ^ (p - 1) * z =
        MvPolynomial.eval₂ (Int.castRingHom R) v g
  | .arbAS f g =>
      IsSubCritElem p R (MvPolynomial.eval₂ (Int.castRingHom R) v f) ∧
      ∃ z : R, z ^ p - (MvPolynomial.eval₂ (Int.castRingHom R) v f) ^ (p - 1) * z =
        MvPolynomial.eval₂ (Int.castRingHom R) v g
  | .not φ     => ¬ φ.eval R v
  | .and φ ψ   => φ.eval R v ∧ ψ.eval R v

private theorem eval₂_intCast_comp_w12 {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S)
    {m : ℕ} (v : Fin m → R) (f : MvPolynomial (Fin m) ℤ) :
    MvPolynomial.eval₂ (Int.castRingHom S) (h ∘ v) f =
    h (MvPolynomial.eval₂ (Int.castRingHom R) v f) := by
  have hcomp : h.comp (Int.castRingHom R) = Int.castRingHom S := by ext; simp
  rw [← hcomp]
  exact (MvPolynomial.hom_eval₂ f (Int.castRingHom R) h v).symm

theorem psiUltra_preserves_LWildExtQF (p : ℕ) [Fact p.Prime] {m : ℕ} (φ : LWildExtQF p m)
    (v : Fin m → R1Quot p) :
    φ.eval (RCritUltra p) (psiUltra p ∘ v) ↔ φ.eval (R1Quot p) v := by
  induction φ with
  | eq f g =>
    simp only [LWildExtQF.eval, eval₂_intCast_comp_w12]
    exact (psiUltra_injective p).eq_iff
  | dvd f g =>
    simp only [LWildExtQF.eval, eval₂_intCast_comp_w12]
    exact psiUltra_preserves_dvd p _ _
  | inH f g =>
    simp only [LWildExtQF.eval, eval₂_intCast_comp_w12]
    constructor
    · rintro ⟨hinv, hAS⟩
      have hinv' := (psiUltra_preserves_isInvPElem_iff p _).mp hinv
      exact ⟨hinv', (psiUltra_inH_iff p hinv' _).mp hAS⟩
    · rintro ⟨hinv, hAS⟩
      exact ⟨(psiUltra_preserves_isInvPElem_iff p _).mpr hinv, (psiUltra_inH_iff p hinv _).mpr hAS⟩
  | arbAS f g =>
    simp only [LWildExtQF.eval, eval₂_intCast_comp_w12]
    constructor
    · rintro ⟨hsub, hAS⟩
      have hsub' := (psiUltra_preserves_isSubCritElem_iff p _).mp hsub
      exact ⟨hsub', (psiUltra_arbVal_AS_iff p hsub' _).mp hAS⟩
    · rintro ⟨hsub, hAS⟩
      exact ⟨(psiUltra_preserves_isSubCritElem_iff p _).mpr hsub, (psiUltra_arbVal_AS_iff p hsub _).mpr hAS⟩
  | not φ ih => simp only [LWildExtQF.eval, ih]
  | and φ ψ ih1 ih2 => simp only [LWildExtQF.eval, ih1, ih2]

theorem LWildExtQF_germ_iff {R : Type} [CommRing R] (p : ℕ) {m : ℕ} (φ : LWildExtQF p m)
    (v : ℕ → Fin m → R) :
    φ.eval (Filter.Germ (omegaUltra : Filter ℕ) R)
      (fun i => (fun k => v k i : Filter.Germ (omegaUltra : Filter ℕ) R)) ↔
    ∀ᶠ k in (omegaUltra : Filter ℕ), φ.eval R (v k) := by
  have heval_germ : ∀ f : MvPolynomial (Fin m) ℤ,
      MvPolynomial.eval₂ (Int.castRingHom (Filter.Germ (omegaUltra : Filter ℕ) R))
        (fun i => (fun k => v k i : Filter.Germ (omegaUltra : Filter ℕ) R)) f =
      ((fun k => MvPolynomial.eval₂ (Int.castRingHom R) (v k) f) : Filter.Germ (omegaUltra : Filter ℕ) R) := by
    intro f; induction f using MvPolynomial.induction_on with
    | C a =>
      have hcast : ∀ z : ℤ, (z : Filter.Germ (omegaUltra : Filter ℕ) R) =
          ((fun _ : ℕ => (z : R)) : Filter.Germ (omegaUltra : Filter ℕ) R) := fun z => by
        have hnat : ∀ r : ℕ, (r : Filter.Germ (omegaUltra : Filter ℕ) R) =
            ((fun _ : ℕ => (r : R)) : Filter.Germ (omegaUltra : Filter ℕ) R) := fun r => by
          induction r with
          | zero => rfl
          | succ r ihr => rw [Nat.cast_succ, ihr]; apply Filter.Germ.coe_eq.mpr; filter_upwards with k; simp
        cases z with
        | ofNat n => simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; exact hnat n
        | negSucc n => simp only [Int.cast_negSucc]; rw [hnat (n + 1)]; rfl
      rw [MvPolynomial.eval₂_C]
      have hconst : (fun k => MvPolynomial.eval₂ (Int.castRingHom R) (v k) (MvPolynomial.C a)) =
          (fun _ : ℕ => (a : R)) := funext fun _ => by rw [MvPolynomial.eval₂_C]; rfl
      rw [hconst]; exact hcast a
    | add f₁ f₂ ih1 ih2 =>
      rw [MvPolynomial.eval₂_add, ih1, ih2]
      apply Filter.Germ.coe_eq.mpr; filter_upwards with k; rw [MvPolynomial.eval₂_add]
    | mul_X f i ih =>
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, ih]
      apply Filter.Germ.coe_eq.mpr; filter_upwards with k; rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
  have hAS_germ : ∀ (f g : MvPolynomial (Fin m) ℤ),
      (∃ z : Filter.Germ (omegaUltra : Filter ℕ) R,
        z ^ p - ((fun k => MvPolynomial.eval₂ (Int.castRingHom R) (v k) f) : Filter.Germ (omegaUltra : Filter ℕ) R) ^ (p - 1) * z =
          ((fun k => MvPolynomial.eval₂ (Int.castRingHom R) (v k) g) : Filter.Germ (omegaUltra : Filter ℕ) R)) ↔
      ∀ᶠ k in (omegaUltra : Filter ℕ), ∃ z : R,
        z ^ p - (MvPolynomial.eval₂ (Int.castRingHom R) (v k) f) ^ (p - 1) * z =
          MvPolynomial.eval₂ (Int.castRingHom R) (v k) g := by
    intro f g; constructor
    · rintro ⟨z, hz⟩
      induction z using Filter.Germ.inductionOn with
      | h fz =>
        rw [germ_coe_pow_w12, germ_coe_pow_w12] at hz
        exact (Filter.Germ.coe_eq.mp hz).mono fun k hk => ⟨fz k, hk⟩
    · intro hev; classical
      let zSeq : ℕ → R := fun k =>
        if h : ∃ z : R, z ^ p - (MvPolynomial.eval₂ (Int.castRingHom R) (v k) f) ^ (p - 1) * z =
            MvPolynomial.eval₂ (Int.castRingHom R) (v k) g
        then Classical.choose h else 0
      refine ⟨(zSeq : Filter.Germ (omegaUltra : Filter ℕ) R), ?_⟩
      rw [germ_coe_pow_w12, germ_coe_pow_w12]
      exact Filter.Germ.coe_eq.mpr (hev.mono fun k hk => by
        dsimp only [zSeq]; rw [dite_eq_left hk]; exact Classical.choose_spec hk)
  induction φ with
  | eq f g =>
    exact LWildQF_germ_iff p (.eq f g) v
  | dvd f g =>
    exact LWildQF_germ_iff p (.dvd f g) v
  | inH f g =>
    exact LWildQF_germ_iff p (.inH f g) v
  | arbAS f g =>
    simp only [LWildExtQF.eval, heval_germ]
    rw [isSubCritElem_germ_iff, hAS_germ]
    exact ⟨fun ⟨h1, h2⟩ => h1.and h2, fun h => ⟨h.mono fun _ hk => hk.1, h.mono fun _ hk => hk.2⟩⟩
  | not φ ih =>
    simp only [LWildExtQF.eval, ih]
    constructor
    · intro hnot
      rcases omegaUltra.mem_or_compl_mem {k | φ.eval R (v k)} with h | h
      · exact (hnot h).elim
      · exact h
    · intro hneg hpos
      obtain ⟨k, hk1, hk2⟩ := (hpos.and hneg).exists
      exact hk2 hk1
  | and φ ψ ih1 ih2 =>
    simp only [LWildExtQF.eval, ih1, ih2]
    exact ⟨fun ⟨h1, h2⟩ => h1.and h2, fun h => ⟨h.mono fun _ hk => hk.1, h.mono fun _ hk => hk.2⟩⟩

theorem rcritToUltraPow_preserves_LWildExtQF (p : ℕ) [Fact p.Prime] {m : ℕ} (φ : LWildExtQF p m)
    (v : Fin m → RCrit p) :
    φ.eval (R1Ultra p) (rcritToUltraPow p ∘ v) ↔ φ.eval (RCrit p) v := by
  have hAS_iff : ∀ a c : RCrit p,
      (∃ z : R1Ultra p, z ^ p - (rcritToUltraPow p a) ^ (p - 1) * z = rcritToUltraPow p c) ↔
      (∃ z : RCrit p, z ^ p - a ^ (p - 1) * z = c) := by
    intro a c
    have hEC := rcritToUltraPow_existentially_closed p (m := 2) (d := 1)
      (fun R _ u w => (w 0) ^ p - (u 0) ^ (p - 1) * (w 0) = u 1)
      (fun f hf u w => by simp [← map_pow, ← map_mul, ← map_sub, hf.eq_iff])
      (fun u w h => by
        have hl : ((fun k => w k 0 : R1Ultra p) ^ p - (fun k => u k 0 : R1Ultra p) ^ (p - 1) * (fun k => w k 0 : R1Ultra p)) =
            ((fun k => (w k 0) ^ p - (u k 0) ^ (p - 1) * w k 0) : R1Ultra p) := by
          rw [germ_coe_pow_w12, germ_coe_pow_w12]; apply Filter.Germ.coe_eq.mpr; filter_upwards with k; rfl
        rw [hl] at h; exact Filter.Germ.coe_eq.mp h) ![a, c]
    constructor
    · rintro ⟨z, hz⟩; obtain ⟨zC, hzC⟩ := hEC.mp ⟨![z], hz⟩; exact ⟨zC 0, hzC⟩
    · rintro ⟨z, hz⟩; refine ⟨rcritToUltraPow p z, ?_⟩; rw [← map_pow, ← map_pow, ← map_mul, ← map_sub, hz]
  induction φ with
  | eq f g => exact rcritToUltraPow_preserves_LWildQF p (.eq f g) v
  | dvd f g => exact rcritToUltraPow_preserves_LWildQF p (.dvd f g) v
  | inH f g => exact rcritToUltraPow_preserves_LWildQF p (.inH f g) v
  | arbAS f g =>
    simp only [LWildExtQF.eval, eval₂_intCast_comp_w12]
    rw [rcritToUltraPow_preserves_isSubCritElem_iff, hAS_iff]
  | not φ ih => simp only [LWildExtQF.eval, ih]
  | and φ ψ ih1 ih2 => simp only [LWildExtQF.eval, ih1, ih2]

/-- **HEADLINE THEOREM 4B-II (All-Prime Bidirectional `Σ_1`/`Π_1` Transfer in Extended `L_wild^+(p)` Including Arbitrary-Valuation Artin–Schreier Predicates `0 < v(a) ≤ 1/p`):** -/
theorem RCrit_equiv_R1_Sigma1_Pi1_LWildExt (p : ℕ) [Fact p.Prime] {m : ℕ} (φ : LWildExtQF p m) :
    ((∃ v : Fin m → RCrit p, φ.eval (RCrit p) v) ↔
     (∃ v : Fin m → R1Quot p, φ.eval (R1Quot p) v)) ∧
    ((∀ v : Fin m → RCrit p, φ.eval (RCrit p) v) ↔
     (∀ v : Fin m → R1Quot p, φ.eval (R1Quot p) v)) := by
  have hEx : ∀ ψ : LWildExtQF p m,
      (∃ v : Fin m → RCrit p, ψ.eval (RCrit p) v) ↔
      (∃ v : Fin m → R1Quot p, ψ.eval (R1Quot p) v) := by
    intro ψ; constructor
    · rintro ⟨v, hv⟩
      have hU : ψ.eval (R1Ultra p) (rcritToUltraPow p ∘ v) :=
        (rcritToUltraPow_preserves_LWildExtQF p ψ v).mpr hv
      choose f hf using fun i : Fin m => Quotient.exists_rep (rcritToUltraPow p (v i))
      have hcomp : rcritToUltraPow p ∘ v = fun i => (fun k => f i k : R1Ultra p) :=
        funext fun i => (hf i).symm
      rw [hcomp, LWildExtQF_germ_iff] at hU
      obtain ⟨k, hk⟩ := hU.exists
      exact ⟨fun i => f i k, hk⟩
    · rintro ⟨v, hv⟩
      have hU : ψ.eval (RCritUltra p) (psiUltra p ∘ v) :=
        (psiUltra_preserves_LWildExtQF p ψ v).mpr hv
      have hcomp : psiUltra p ∘ v = fun i => (fun k => toRCrit p 0 (psiMap p k (v i)) : RCritUltra p) := rfl
      rw [hcomp, LWildExtQF_germ_iff] at hU
      obtain ⟨k, hk⟩ := hU.exists
      exact ⟨fun i => toRCrit p 0 (psiMap p k (v i)), hk⟩
  refine ⟨hEx φ, ?_⟩
  have hneg := hEx (.not φ)
  simp only [LWildExtQF.eval] at hneg
  constructor
  · intro hC v; by_contra hnot; obtain ⟨vC, hvC⟩ := hneg.mpr ⟨v, hnot⟩; exact hvC (hC vC)
  · intro hR v; by_contra hnot; obtain ⟨vR, hvR⟩ := hneg.mp ⟨v, hnot⟩; exact hvR (hR vR)

theorem RCrit_equiv_R1_arbVal_AS_transfer (p : ℕ) [Fact p.Prime] {m : ℕ}
    (f g : MvPolynomial (Fin m) ℤ) (side : LWildExtQF p m) :
    ((∃ v : Fin m → RCrit p, side.eval (RCrit p) v ∧
        IsSubCritElem p (RCrit p) (MvPolynomial.eval₂ (Int.castRingHom (RCrit p)) v f) ∧
        ∃ z : RCrit p, z ^ p - (MvPolynomial.eval₂ (Int.castRingHom (RCrit p)) v f) ^ (p - 1) * z =
          MvPolynomial.eval₂ (Int.castRingHom (RCrit p)) v g) ↔
     (∃ v : Fin m → R1Quot p, side.eval (R1Quot p) v ∧
        IsSubCritElem p (R1Quot p) (MvPolynomial.eval₂ (Int.castRingHom (R1Quot p)) v f) ∧
        ∃ z : R1Quot p, z ^ p - (MvPolynomial.eval₂ (Int.castRingHom (R1Quot p)) v f) ^ (p - 1) * z =
          MvPolynomial.eval₂ (Int.castRingHom (R1Quot p)) v g)) ∧
    ((∃ v : Fin m → RCrit p, side.eval (RCrit p) v ∧
        IsSubCritElem p (RCrit p) (MvPolynomial.eval₂ (Int.castRingHom (RCrit p)) v f) ∧
        ¬ ∃ z : RCrit p, z ^ p - (MvPolynomial.eval₂ (Int.castRingHom (RCrit p)) v f) ^ (p - 1) * z =
          MvPolynomial.eval₂ (Int.castRingHom (RCrit p)) v g) ↔
     (∃ v : Fin m → R1Quot p, side.eval (R1Quot p) v ∧
        IsSubCritElem p (R1Quot p) (MvPolynomial.eval₂ (Int.castRingHom (R1Quot p)) v f) ∧
        ¬ ∃ z : R1Quot p, z ^ p - (MvPolynomial.eval₂ (Int.castRingHom (R1Quot p)) v f) ^ (p - 1) * z =
          MvPolynomial.eval₂ (Int.castRingHom (R1Quot p)) v g)) := by
  refine ⟨(RCrit_equiv_R1_Sigma1_Pi1_LWildExt p (.and side (.arbAS f g))).1, ?_⟩
  have h2 := (RCrit_equiv_R1_Sigma1_Pi1_LWildExt p
    (.and side (.and (.arbAS f 0) (.not (.arbAS f g))))).1
  -- Note `arbAS f 0` holds iff `IsSubCritElem p R (eval f)` (since `z = 0` solves `0^p - a^{p-1}*0 = 0`)!
  have hzero_as : ∀ (R : Type) [CommRing R] (v : Fin m → R),
      ((LWildExtQF.and side (.and (.arbAS f 0) (.not (.arbAS f g))) : LWildExtQF p m).eval R v) ↔
      (side.eval R v ∧ IsSubCritElem p R (MvPolynomial.eval₂ (Int.castRingHom R) v f) ∧
        ¬ ∃ z : R, z ^ p - (MvPolynomial.eval₂ (Int.castRingHom R) v f) ^ (p - 1) * z =
          MvPolynomial.eval₂ (Int.castRingHom R) v g) := by
    intro R _ v
    simp only [LWildExtQF.eval, MvPolynomial.eval₂_zero]
    constructor
    · rintro ⟨hs, ⟨hsub, _⟩, hnot⟩
      exact ⟨hs, hsub, fun hAS => hnot ⟨hsub, hAS⟩⟩
    · rintro ⟨hs, hsub, hnot⟩
      exact ⟨hs, ⟨hsub, ⟨0, by simp [zero_pow (Fact.out : p.Prime).ne_zero]⟩⟩, fun ⟨_, hAS⟩ => hnot hAS⟩
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨v', hv'⟩ := h2.mp ⟨v, (hzero_as (RCrit p) v).mpr hv⟩
    exact ⟨v', (hzero_as (R1Quot p) v').mp hv'⟩
  · rintro ⟨v, hv⟩
    obtain ⟨v', hv'⟩ := h2.mpr ⟨v, (hzero_as (R1Quot p) v).mpr hv⟩
    exact ⟨v', (hzero_as (RCrit p) v').mp hv'⟩

/-! ### Part 4C: Non-Additive Char-2 Depressed Cubics (`Y^3 + a Y + c = 0`) Transfer Across `psiUltra 2` & `RCrit 2 ↔ R1Quot 2` -/

private theorem char2_add_self_w12 {R : Type*} [CommRing R] [CharP R 2] (x : R) : x + x = 0 := by
  have h2 : ((2 : ℕ) : R) = 0 := CharP.cast_eq_zero R 2
  calc x + x = ((2 : ℕ) : R) * x := by push_cast; ring
    _ = 0 := by rw [h2, zero_mul]

private theorem char2_sub_eq_add_w12 {R : Type*} [CommRing R] [CharP R 2] (x y : R) : x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_iff_add_eq_zero.mpr (char2_add_self_w12 y)]

private theorem char2_neg_eq_w12 {R : Type*} [CommRing R] [CharP R 2] (x : R) : -x = x :=
  neg_eq_iff_add_eq_zero.mpr (char2_add_self_w12 x)

private theorem char2_add_sq_w12 {R : Type*} [CommRing R] [CharP R 2] (x y : R) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h2 := char2_add_self_w12 (R := R)
  calc (x + y) ^ 2 = x ^ 2 + y ^ 2 + (x * y + x * y) := by ring
    _ = x ^ 2 + y ^ 2 := by rw [h2, add_zero]

private theorem char2_eq_of_add_eq_zero_w12 {R : Type*} [CommRing R] [CharP R 2] {x y : R}
    (h : x + y = 0) : x = y := by
  calc x = x + (y + y) := by rw [char2_add_self_w12, add_zero]
    _ = (x + y) + y := by ring
    _ = y := by rw [h, zero_add]

/-- Pure char-2 factorization of a depressed cubic `Y^3 + a Y + c` at any root `y₁`. -/
theorem char2_depressed_cubic_factor {R : Type*} [CommRing R] [CharP R 2]
    {a c y₁ : R} (hy₁ : y₁ ^ 3 + a * y₁ + c = 0) (Y : R) :
    Y ^ 3 + a * Y + c = (Y + y₁) * (Y ^ 2 + y₁ * Y + (a + y₁ ^ 2)) := by
  have h2 := char2_add_self_w12 (R := R)
  calc Y ^ 3 + a * Y + c
      = Y ^ 3 + a * Y + c + (y₁ ^ 3 + a * y₁ + c) := by rw [hy₁, add_zero]
    _ = (Y + y₁) * (Y ^ 2 + y₁ * Y + (a + y₁ ^ 2)) - (Y * y₁ ^ 2 + Y * y₁ ^ 2) -
        (Y ^ 2 * y₁ + Y ^ 2 * y₁) + (c + c) := by ring
    _ = (Y + y₁) * (Y ^ 2 + y₁ * Y + (a + y₁ ^ 2)) := by rw [h2, h2, h2, sub_zero, sub_zero, add_zero]

/-- Pinned 3-root Vieta splitting of a depressed char-2 cubic `Y^3 + a Y + c` containing root `y₁`:
`Y^3 + a Y + c = (Y + y₁)(Y + y₂)(Y + y₃)` with `y₁, y₂, y₃` pairwise distinct. -/
def Char2CubicPinnedSplit3 (R : Type*) [CommRing R] (a c y₁ : R) : Prop :=
  y₁ ^ 3 + a * y₁ + c = 0 ∧
  ∃ y₂ y₃ : R, y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃ ∧
    y₁ + y₂ + y₃ = 0 ∧ y₁ * y₂ + y₁ * y₃ + y₂ * y₃ = a ∧ y₁ * y₂ * y₃ = c

theorem char2_cubic_pinnedSplit3_iff_AS {R : Type*} [CommRing R] [CharP R 2]
    {a c y₁ : R} (hy₁ : y₁ ^ 3 + a * y₁ + c = 0) (hy1_ne : y₁ ≠ 0) (ha_ne : y₁ ^ 2 ≠ a) :
    Char2CubicPinnedSplit3 R a c y₁ ↔ (∃ y₂ : R, y₂ ^ 2 + y₁ * y₂ = a + y₁ ^ 2) := by
  have h2 := char2_add_self_w12 (R := R)
  constructor
  · rintro ⟨_, y₂, y₃, _, _, _, hsum, hsym2, _⟩
    have hy₃ : y₃ = y₁ + y₂ := (char2_eq_of_add_eq_zero_w12 hsum).symm
    refine ⟨y₂, ?_⟩
    rw [hy₃] at hsym2
    have h1 : y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2 = a := by
      calc y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2
          = (y₁ * y₂ + y₁ * (y₁ + y₂) + y₂ * (y₁ + y₂)) - (y₁ * y₂ + y₁ * y₂) := by ring
        _ = a - 0 := by rw [hsym2, h2]
        _ = a := sub_zero a
    apply char2_eq_of_add_eq_zero_w12
    calc (y₂ ^ 2 + y₁ * y₂) + (a + y₁ ^ 2) = (y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2) + a := by ring
      _ = a + a := by rw [h1]
      _ = 0 := h2 a
  · rintro ⟨y₂, hy₂⟩
    refine ⟨hy₁, y₂, y₁ + y₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro heq; subst heq
      have h0 : y₁ ^ 2 + y₁ ^ 2 = 0 := h2 (y₁ ^ 2)
      rw [show y₁ ^ 2 + y₁ * y₁ = y₁ ^ 2 + y₁ ^ 2 by ring, h0] at hy₂
      exact ha_ne (char2_eq_of_add_eq_zero_w12 hy₂.symm).symm
    · intro heq
      have hy₂0 : y₂ = 0 := by
        have h1 : y₁ + (y₁ + y₂) = 0 := by rw [← heq]; exact h2 y₁
        calc y₂ = (y₁ + y₁) + y₂ := by rw [h2, zero_add]
          _ = y₁ + (y₁ + y₂) := by ring
          _ = 0 := h1
      rw [hy₂0, sq, zero_mul, mul_zero, add_zero] at hy₂
      exact ha_ne (char2_eq_of_add_eq_zero_w12 hy₂.symm).symm
    · intro heq
      apply hy1_ne
      calc y₁ = y₁ + (y₂ + y₂) := by rw [h2, add_zero]
        _ = (y₁ + y₂) + y₂ := by ring
        _ = y₂ + y₂ := by rw [← heq]
        _ = 0 := h2 y₂
    · calc y₁ + y₂ + (y₁ + y₂) = (y₁ + y₂) + (y₁ + y₂) := rfl
        _ = 0 := h2 _
    · calc y₁ * y₂ + y₁ * (y₁ + y₂) + y₂ * (y₁ + y₂)
          = (y₂ ^ 2 + y₁ * y₂) + y₁ ^ 2 + (y₁ * y₂ + y₁ * y₂) := by ring
        _ = (a + y₁ ^ 2) + y₁ ^ 2 + 0 := by rw [hy₂, h2]
        _ = a + (y₁ ^ 2 + y₁ ^ 2) := by ring
        _ = a := by rw [h2, add_zero]
    · apply char2_eq_of_add_eq_zero_w12
      calc y₁ * y₂ * (y₁ + y₂) + c = y₁ * (y₂ ^ 2 + y₁ * y₂) + c := by ring
        _ = y₁ * (a + y₁ ^ 2) + c := by rw [hy₂]
        _ = y₁ ^ 3 + a * y₁ + c := by ring
        _ = 0 := hy₁

/-- **THEOREM 4C-I (Constructive Hensel Root of Non-Additive Char-2 Depressed Cubics in `R1Quot 2`):**
Whenever `a, c ∈ R1Quot 2` have leading valuations `α, γ` with `0 < α`, `3 * α < 2 * γ`, and `γ - α ≤ 1/2`,
there exists a root `y₁ ∈ R1Quot 2` of `y₁ ^ 3 + a * y₁ + c = 0` with exact leading valuation `γ - α`
(hence `IsSubCritElem 2 (R1Quot 2) y₁` and `y₁ ^ 2 ≠ a`)! -/
theorem R1_char2_cubic_hensel_root {a c : R1Quot 2} {α γ : ℚ} {hα1 : α < 1} {hγ1 : γ < 1}
    (ha : HasLeadingVal 2 α hα1 a) (hc : HasLeadingVal 2 γ hγ1 c)
    (hα_pos : 0 < α) (hslope : 3 * α < 2 * γ) (hβ_le : γ - α ≤ 1 / 2) :
    ∃ y₁ : R1Quot 2,
      HasLeadingVal 2 (γ - α) (by linarith) y₁ ∧
      IsSubCritElem 2 (R1Quot 2) y₁ ∧
      y₁ ^ 2 ≠ a ∧
      y₁ ^ 3 + a * y₁ + c = 0 := by
  have _ : CharP (R1Quot 2) 2 := R1Quot_charP 2
  have h2 := char2_add_self_w12 (R := R1Quot 2)
  set β : ℚ := γ - α
  set δ : ℚ := 2 * γ - 3 * α
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  have hβ_lt1 : β < 1 := by dsimp only [β]; linarith
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hdiv_clean : ∀ (r : ℚ) (e : R1Quot 2), 0 ≤ r → R1ValGe 2 (α + r) e →
      ∃ h : R1Quot 2, e = a * h ∧ R1ValGe 2 r h := by
    intro r e hr0 he
    by_cases hge1 : 1 ≤ α + r
    · have he0 : e = 0 := (r1ValGe_one_iff_eq_zero 2).mp (r1ValGe_mono 2 hge1 he)
      exact ⟨0, by rw [he0, mul_zero], r1ValGe_zero 2 r⟩
    · have hlt1 : α + r < 1 := not_le.mp hge1
      have hdvd : a ∣ e := by
        rw [R1_dvd_iff_valGe]
        refine ⟨fun h0 => (ha.1 (h0 ▸ r1Coeff_zero 2 α hα1)).elim, fun q hq1 hql => ?_⟩
        rw [leadingVal_unique 2 hql ha]
        exact r1ValGe_mono 2 (by linarith) he
      obtain ⟨h, hh⟩ := hdvd
      refine ⟨h, hh, ?_⟩
      by_contra hnot
      have hh0 : h ≠ 0 := fun h0 => hnot (h0 ▸ r1ValGe_zero 2 r)
      obtain ⟨ρ, hρ1, _, _, hh_lead⟩ := exists_leadingVal_of_ne_zero 2 hh0
      have hρ_lt : ρ < r := by
        by_contra hge; exact hnot (fun q _ hq => hh_lead.2 q (lt_of_lt_of_le hq (not_lt.mp hge)))
      have hmul := (hasLeadingVal_mul_w12 2 (by linarith : α + ρ < 1) ha hh_lead).1
      exact hmul.1 (by rw [← hh]; exact he (α + ρ) (by linarith) (by linarith))
  have hiter : ∀ k : ℕ, ∃ u : R1Quot 2,
      R1ValGe 2 β u ∧ R1ValGe 2 (γ + (k : ℚ) * δ) (u ^ 3 + a * u + c) := by
    intro k; induction k with
    | zero =>
      refine ⟨0, r1ValGe_zero 2 β, ?_⟩
      simp only [zero_pow (by norm_num : 3 ≠ 0), mul_zero, add_zero, zero_add, Nat.cast_zero, zero_mul]
      exact fun q _ hq => hc.2 q hq
    | succ k ih =>
      obtain ⟨u, hu_ge, he_ge⟩ := ih
      have hr_eq : α + (β + (k : ℚ) * δ) = γ + (k : ℚ) * δ := by dsimp only [β]; ring
      obtain ⟨h, hh_eq, hh_ge⟩ := hdiv_clean (β + (k : ℚ) * δ) (u ^ 3 + a * u + c) (by positivity) (by rwa [hr_eq])
      refine ⟨u + h, r1ValGe_add 2 hu_ge (r1ValGe_mono 2 (by linarith [mul_nonneg (Nat.cast_nonneg k) hδ_pos.le]) hh_ge), ?_⟩
      have hexpand : (u + h) ^ 3 + a * (u + h) + c = u ^ 2 * h + u * h ^ 2 + h ^ 3 := by
        calc (u + h) ^ 3 + a * (u + h) + c
            = ((u ^ 3 + a * u + c) + a * h) + (u ^ 2 * h + u ^ 2 * h) + (u * h ^ 2 + u * h ^ 2) +
              (u ^ 2 * h + u * h ^ 2 + h ^ 3) := by ring
          _ = (a * h + a * h) + 0 + 0 + (u ^ 2 * h + u * h ^ 2 + h ^ 3) := by rw [hh_eq, h2 (u ^ 2 * h), h2 (u * h ^ 2)]
          _ = u ^ 2 * h + u * h ^ 2 + h ^ 3 := by rw [h2]; ring
      rw [hexpand]
      have hu2 : R1ValGe 2 (β + β) (u ^ 2) := by rw [sq]; exact r1ValGe_mul 2 hu_ge hu_ge
      have hh2 : R1ValGe 2 ((β + (k : ℚ) * δ) + (β + (k : ℚ) * δ)) (h ^ 2) := by
        rw [sq]; exact r1ValGe_mul 2 hh_ge hh_ge
      have ht1 : R1ValGe 2 (γ + ((k + 1 : ℕ) : ℚ) * δ) (u ^ 2 * h) := by
        have h1 := r1ValGe_mul 2 hu2 hh_ge
        refine r1ValGe_mono 2 ?_ h1
        dsimp only [β, δ]; push_cast; linarith
      have ht2 : R1ValGe 2 (γ + ((k + 1 : ℕ) : ℚ) * δ) (u * h ^ 2) := by
        have h1 := r1ValGe_mul 2 hu_ge hh2
        refine r1ValGe_mono 2 ?_ h1
        dsimp only [β, δ]; push_cast; nlinarith [Nat.cast_nonneg (α := ℚ) k]
      have ht3 : R1ValGe 2 (γ + ((k + 1 : ℕ) : ℚ) * δ) (h ^ 3) := by
        have h1 : R1ValGe 2 (((β + (k : ℚ) * δ) + (β + (k : ℚ) * δ)) + (β + (k : ℚ) * δ)) (h ^ 2 * h) :=
          r1ValGe_mul 2 hh2 hh_ge
        rw [show h ^ 3 = h ^ 2 * h by ring]
        refine r1ValGe_mono 2 ?_ h1
        dsimp only [β, δ]; push_cast; nlinarith [Nat.cast_nonneg (α := ℚ) k]
      exact r1ValGe_add 2 (r1ValGe_add 2 ht1 ht2) ht3
  obtain ⟨K, hK⟩ := exists_nat_gt ((1 - γ) / δ)
  obtain ⟨y₁, hy₁_ge, hy₁_err⟩ := hiter K
  have h1_le : 1 ≤ γ + (K : ℚ) * δ := by
    have := (div_lt_iff₀ hδ_pos).mp hK; linarith
  have hy₁_root : y₁ ^ 3 + a * y₁ + c = 0 :=
    (r1ValGe_one_iff_eq_zero 2).mp (r1ValGe_mono 2 h1_le hy₁_err)
  -- Check `HasLeadingVal 2 β hβ_lt1 y₁`:
  have hy₁_lead : HasLeadingVal 2 β hβ_lt1 y₁ := by
    refine ⟨?_, fun q hq => hy₁_ge q (lt_trans hq hβ_lt1) hq⟩
    have hay₁ : a * y₁ = c + y₁ ^ 3 :=
      char2_eq_of_add_eq_zero_w12 (by calc a * y₁ + (c + y₁ ^ 3) = y₁ ^ 3 + a * y₁ + c := by ring
                                        _ = 0 := hy₁_root)
    have hy₁3_ge : R1ValGe 2 (β + β + β) (y₁ ^ 3) := by
      rw [show y₁ ^ 3 = y₁ * y₁ * y₁ by ring]
      exact r1ValGe_mul 2 (r1ValGe_mul 2 hy₁_ge hy₁_ge) hy₁_ge
    have hcoeff_ay : r1Coeff 2 γ hγ1 (a * y₁) = r1Coeff 2 γ hγ1 c := by
      rw [hay₁, r1Coeff_add, hy₁3_ge γ hγ1 (by dsimp only [β]; linarith), add_zero]
    have hsum : α + β = γ := by dsimp only [β]; ring
    have hmul_c : r1Coeff 2 γ hγ1 (a * y₁) = r1Coeff 2 α hα1 a * r1Coeff 2 β hβ_lt1 y₁ := by
      rw [r1Coeff_congr_w12 2 hγ1 (by rwa [hsum]) hsum.symm]
      exact r1Coeff_mul_of_valGe_w12 2 hα1 hβ_lt1 (by rwa [hsum]) (fun q _ hq => ha.2 q hq) hy₁_ge
    intro h0
    rw [h0, mul_zero] at hmul_c
    exact hc.1 (hcoeff_ay.symm.trans hmul_c)
  have hy₁_sub : IsSubCritElem 2 (R1Quot 2) y₁ :=
    (isSubCritElem_R1_iff_hasLeadingVal 2 y₁).mpr ⟨β, hβ_lt1, hβ_pos, by norm_num; exact hβ_le, hy₁_lead⟩
  have hy₁_sq_ne : y₁ ^ 2 ≠ a := by
    intro heq
    have hge : R1ValGe 2 (β + β) (y₁ ^ 2) := by rw [sq]; exact r1ValGe_mul 2 hy₁_ge hy₁_ge
    exact ha.1 (heq ▸ hge α hα1 (by dsimp only [β]; linarith))
  exact ⟨y₁, hy₁_lead, hy₁_sub, hy₁_sq_ne, hy₁_root⟩

/-- **HEADLINE THEOREM 4C-II (Exact 3-Root Splitting Reflection Along `psiUltra 2` for Non-Additive Char-2 Depressed Cubics):**
For EVERY `(a, c)` in `R1Quot 2` with `HasLeadingVal 2 α _ a`, `HasLeadingVal 2 γ _ c`, `0 < α`, `3α < 2γ`, `γ - α ≤ 1/2`,
and ANY Hensel root `y₁ ∈ R1Quot 2` of `Y^3 + a Y + c = 0` with `HasLeadingVal 2 (γ - α) _ y₁`:
`Char2CubicPinnedSplit3 (RCritUltra 2) (psiUltra 2 a) (psiUltra 2 c) (psiUltra 2 y₁) ↔ Char2CubicPinnedSplit3 (R1Quot 2) a c y₁`! -/
theorem psiUltra2_depressed_cubic_split3_iff {a c y₁ : R1Quot 2}
    (hy₁ : y₁ ^ 3 + a * y₁ + c = 0) (hy₁_sub : IsSubCritElem 2 (R1Quot 2) y₁) (ha_ne : y₁ ^ 2 ≠ a) :
    Char2CubicPinnedSplit3 (RCritUltra 2) (psiUltra 2 a) (psiUltra 2 c) (psiUltra 2 y₁) ↔
    Char2CubicPinnedSplit3 (R1Quot 2) a c y₁ := by
  have _ : CharP (R1Quot 2) 2 := R1Quot_charP 2
  have _ : CharP (RCritUltra 2) 2 := charP_of_inj_w12 (psiUltra 2) (psiUltra_injective 2)
  have hy₁_u : (psiUltra 2 y₁) ^ 3 + psiUltra 2 a * psiUltra 2 y₁ + psiUltra 2 c = 0 := by
    rw [← map_pow, ← map_mul, ← map_add, ← map_add, hy₁, map_zero]
  have hy1_ne_u : psiUltra 2 y₁ ≠ 0 :=
    fun h0 => hy₁_sub.1 (psiUltra_injective 2 (by rw [map_zero]; exact h0))
  have ha_ne_u : (psiUltra 2 y₁) ^ 2 ≠ psiUltra 2 a :=
    fun h0 => ha_ne (psiUltra_injective 2 (by rw [map_pow]; exact h0))
  rw [char2_cubic_pinnedSplit3_iff_AS hy₁_u hy1_ne_u ha_ne_u,
    char2_cubic_pinnedSplit3_iff_AS hy₁ hy₁_sub.1 ha_ne]
  have h1 := psiUltra_arbVal_AS_iff 2 hy₁_sub (a + y₁ ^ 2)
  rw [map_add, map_pow] at h1
  simpa only [InHR1, show (2 : ℕ) - 1 = 1 from rfl, pow_one, char2_sub_eq_add_w12] using h1

/-- **HEADLINE THEOREM 4C-III (Bidirectional Transfer of Pinned Char-2 Depressed Cubics Between `RCrit 2` and `R1Quot 2`):**
For ANY `LWildExtQF 2 m` side constraint and polynomials `fa, fc, fy₁` (e.g. `fa = X 0, fc = X 1, fy₁ = X 2`),
BOTH existence of a 3-root-splitting pinned depressed cubic AND existence of a 1-root-only pinned depressed cubic
transfer bidirectionally between `RCrit 2` and `R1Quot 2`! -/
theorem RCrit2_equiv_R1_depressed_cubic_transfer {m : ℕ}
    (fa fc fy₁ : MvPolynomial (Fin m) ℤ) (side : LWildExtQF 2 m) :
    ((∃ v : Fin m → RCrit 2, side.eval (RCrit 2) v ∧
        IsSubCritElem 2 (RCrit 2) (MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fy₁) ∧
        (MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fy₁) ^ 2 ≠
          MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fa ∧
        Char2CubicPinnedSplit3 (RCrit 2)
          (MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fa)
          (MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fc)
          (MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fy₁)) ↔
     (∃ v : Fin m → R1Quot 2, side.eval (R1Quot 2) v ∧
        IsSubCritElem 2 (R1Quot 2) (MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fy₁) ∧
        (MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fy₁) ^ 2 ≠
          MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fa ∧
        Char2CubicPinnedSplit3 (R1Quot 2)
          (MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fa)
          (MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fc)
          (MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fy₁))) ∧
    ((∃ v : Fin m → RCrit 2, side.eval (RCrit 2) v ∧
        IsSubCritElem 2 (RCrit 2) (MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fy₁) ∧
        (MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fy₁) ^ 2 ≠
          MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fa ∧
        (MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fy₁) ^ 3 +
          MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fa *
            MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fy₁ +
          MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fc = 0 ∧
        ¬ Char2CubicPinnedSplit3 (RCrit 2)
          (MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fa)
          (MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fc)
          (MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fy₁)) ↔
     (∃ v : Fin m → R1Quot 2, side.eval (R1Quot 2) v ∧
        IsSubCritElem 2 (R1Quot 2) (MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fy₁) ∧
        (MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fy₁) ^ 2 ≠
          MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fa ∧
        (MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fy₁) ^ 3 +
          MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fa *
            MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fy₁ +
          MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fc = 0 ∧
        ¬ Char2CubicPinnedSplit3 (R1Quot 2)
          (MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fa)
          (MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fc)
          (MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fy₁))) := by
  have _ : CharP (R1Quot 2) 2 := R1Quot_charP 2
  have _ : CharP (RCrit 2) 2 := charP_of_inj_w12 (toRCrit 2 0) (toRCrit_injective 2 0)
  let side' : LWildExtQF 2 m :=
    .and side (.and (.eq (fy₁ ^ 3 + fa * fy₁ + fc) 0) (.not (.eq (fy₁ ^ 2) fa)))
  have htr := RCrit_equiv_R1_arbVal_AS_transfer 2 fy₁ (fa + fy₁ ^ 2) side'
  have hchar : ∀ (R : Type) [CommRing R] [CharP R 2] (v : Fin m → R),
      (side'.eval R v ∧
        IsSubCritElem 2 R (MvPolynomial.eval₂ (Int.castRingHom R) v fy₁) ∧
        (∃ z : R, z ^ 2 - (MvPolynomial.eval₂ (Int.castRingHom R) v fy₁) ^ (2 - 1) * z =
          MvPolynomial.eval₂ (Int.castRingHom R) v (fa + fy₁ ^ 2))) ↔
      (side.eval R v ∧
        IsSubCritElem 2 R (MvPolynomial.eval₂ (Int.castRingHom R) v fy₁) ∧
        (MvPolynomial.eval₂ (Int.castRingHom R) v fy₁) ^ 2 ≠ MvPolynomial.eval₂ (Int.castRingHom R) v fa ∧
        Char2CubicPinnedSplit3 R
          (MvPolynomial.eval₂ (Int.castRingHom R) v fa)
          (MvPolynomial.eval₂ (Int.castRingHom R) v fc)
          (MvPolynomial.eval₂ (Int.castRingHom R) v fy₁)) := by
    intro R _ _ v
    simp only [side', LWildExtQF.eval, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_pow, MvPolynomial.eval₂_zero, show (2 : ℕ) - 1 = 1 from rfl,
      pow_one, char2_sub_eq_add_w12]
    constructor
    · rintro ⟨⟨hs, hroot, hne⟩, hsub, hAS⟩
      exact ⟨hs, hsub, hne, (char2_cubic_pinnedSplit3_iff_AS hroot hsub.1 hne).mpr hAS⟩
    · rintro ⟨hs, hsub, hne, hsplit⟩
      exact ⟨⟨hs, hsplit.1, hne⟩, hsub, (char2_cubic_pinnedSplit3_iff_AS hsplit.1 hsub.1 hne).mp hsplit⟩
  have hchar_neg : ∀ (R : Type) [CommRing R] [CharP R 2] (v : Fin m → R),
      (side'.eval R v ∧
        IsSubCritElem 2 R (MvPolynomial.eval₂ (Int.castRingHom R) v fy₁) ∧
        ¬ (∃ z : R, z ^ 2 - (MvPolynomial.eval₂ (Int.castRingHom R) v fy₁) ^ (2 - 1) * z =
          MvPolynomial.eval₂ (Int.castRingHom R) v (fa + fy₁ ^ 2))) ↔
      (side.eval R v ∧
        IsSubCritElem 2 R (MvPolynomial.eval₂ (Int.castRingHom R) v fy₁) ∧
        (MvPolynomial.eval₂ (Int.castRingHom R) v fy₁) ^ 2 ≠ MvPolynomial.eval₂ (Int.castRingHom R) v fa ∧
        (MvPolynomial.eval₂ (Int.castRingHom R) v fy₁) ^ 3 +
          MvPolynomial.eval₂ (Int.castRingHom R) v fa * MvPolynomial.eval₂ (Int.castRingHom R) v fy₁ +
          MvPolynomial.eval₂ (Int.castRingHom R) v fc = 0 ∧
        ¬ Char2CubicPinnedSplit3 R
          (MvPolynomial.eval₂ (Int.castRingHom R) v fa)
          (MvPolynomial.eval₂ (Int.castRingHom R) v fc)
          (MvPolynomial.eval₂ (Int.castRingHom R) v fy₁)) := by
    intro R _ _ v
    simp only [side', LWildExtQF.eval, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_pow, MvPolynomial.eval₂_zero, show (2 : ℕ) - 1 = 1 from rfl,
      pow_one, char2_sub_eq_add_w12]
    constructor
    · rintro ⟨⟨hs, hroot, hne⟩, hsub, hnot⟩
      exact ⟨hs, hsub, hne, hroot, fun hsp => hnot ((char2_cubic_pinnedSplit3_iff_AS hroot hsub.1 hne).mp hsp)⟩
    · rintro ⟨hs, hsub, hne, hroot, hnot⟩
      exact ⟨⟨hs, hroot, hne⟩, hsub, fun hAS => hnot ((char2_cubic_pinnedSplit3_iff_AS hroot hsub.1 hne).mpr hAS)⟩
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨v, hv⟩; obtain ⟨v', hv'⟩ := htr.1.mp ⟨v, (hchar (RCrit 2) v).mpr hv⟩
      exact ⟨v', (hchar (R1Quot 2) v').mp hv'⟩
    · rintro ⟨v, hv⟩; obtain ⟨v', hv'⟩ := htr.1.mpr ⟨v, (hchar (R1Quot 2) v).mpr hv⟩
      exact ⟨v', (hchar (RCrit 2) v').mp hv'⟩
  · constructor
    · rintro ⟨v, hv⟩; obtain ⟨v', hv'⟩ := htr.2.mp ⟨v, (hchar_neg (RCrit 2) v).mpr hv⟩
      exact ⟨v', (hchar_neg (R1Quot 2) v').mp hv'⟩
    · rintro ⟨v, hv⟩; obtain ⟨v', hv'⟩ := htr.2.mpr ⟨v, (hchar_neg (R1Quot 2) v).mpr hv⟩
      exact ⟨v', (hchar_neg (RCrit 2) v').mp hv'⟩

/-! ### Part 4D: Pure-Ring `W_2` Carry Cancellation, `I_{3/4}`-Invariant `D_4` Tower, `C_4 ∧ D_4 ⇒ Step_2(a^2)` Alive, Rigid `3/4`-Wall Involution, & Odd-`m` Parity Transfer -/

/-- Full cyclic `C_4` (`W_2`, `d = 0`) splitting predicate in any char-2 ring `R`. -/
def FullC4Split (R : Type*) [CommRing R] (a : R) : Prop :=
  ∃ z₀ z₁ : R, z₀ ^ 2 + a * z₀ = 1 ∧ z₁ ^ 2 + a ^ 2 * z₁ = a * z₀ ^ 3

/-- `W_2` carry-cancellation (`d = a * z₀`) splitting predicate in any char-2 ring `R`. -/
def W2CarryCancelSplit (R : Type*) [CommRing R] (a : R) : Prop :=
  ∃ z₀ z₁ : R, z₀ ^ 2 + a * z₀ = 1 ∧ z₁ ^ 2 + a ^ 2 * z₁ = a * z₀ ^ 3 + a * z₀

/-- `I_{3/4}`-invariant non-abelian `D_4` tower (`y^2 + a y = a z₀`) splitting predicate in any char-2 ring `R`. -/
def D4InvTowerSplit (R : Type*) [CommRing R] (a : R) : Prop :=
  ∃ z₀ y : R, z₀ ^ 2 + a * z₀ = 1 ∧ y ^ 2 + a * y = a * z₀

/-- **THEOREM 4D-I (Pure Char-2 Ring `W_2` Carry Cancellation ↔ `Step_2(a^2)` Alive):**
In ANY char-2 commutative ring `R`, for ANY `a, z₀ : R` with `z₀^2 + a * z₀ = 1`:
1. `a * z₀ ^ 3 + a * z₀ = a ^ 2 * z₀ ^ 2`;
2. `z₀ * (z₀ + a) = 1`;
3. `(∃ z₁ : R, z₁^2 + a^2 * z₁ = a * z₀^3 + a * z₀) ↔ (∃ v : R, v^2 + (a^2 * (z₀ + a)^2) * v = 1)`! -/
theorem char2_W2_carry_cancel_iff_step2_alive {R : Type*} [CommRing R] [CharP R 2]
    {a z₀ : R} (hz₀ : z₀ ^ 2 + a * z₀ = 1) :
    a * z₀ ^ 3 + a * z₀ = a ^ 2 * z₀ ^ 2 ∧
    z₀ * (z₀ + a) = 1 ∧
    ((∃ z₁ : R, z₁ ^ 2 + a ^ 2 * z₁ = a * z₀ ^ 3 + a * z₀) ↔
     (∃ v : R, v ^ 2 + (a ^ 2 * (z₀ + a) ^ 2) * v = 1)) := by
  have h2 := char2_add_self_w12 (R := R)
  have hinv : z₀ * (z₀ + a) = 1 := by
    calc z₀ * (z₀ + a) = z₀ ^ 2 + a * z₀ := by ring
      _ = 1 := hz₀
  have hinv2 : z₀ ^ 2 * (z₀ + a) ^ 2 = 1 := by rw [← mul_pow, hinv, one_pow]
  have hcancel : a * z₀ ^ 3 + a * z₀ = a ^ 2 * z₀ ^ 2 := by
    apply char2_eq_of_add_eq_zero_w12
    calc (a * z₀ ^ 3 + a * z₀) + a ^ 2 * z₀ ^ 2
        = a * z₀ * (z₀ ^ 2 + a * z₀) + a * z₀ := by ring
      _ = a * z₀ + a * z₀ := by rw [hz₀, mul_one]
      _ = 0 := h2 _
  refine ⟨hcancel, hinv, ?_⟩
  rw [hcancel]
  constructor
  · rintro ⟨z₁, hz₁⟩
    refine ⟨z₁ * (z₀ + a) ^ 2 + 1, ?_⟩
    rw [char2_add_sq_w12, one_pow]
    calc (z₁ * (z₀ + a) ^ 2) ^ 2 + 1 + a ^ 2 * (z₀ + a) ^ 2 * (z₁ * (z₀ + a) ^ 2 + 1)
        = (z₁ ^ 2 + a ^ 2 * z₁) * (z₀ + a) ^ 4 + a ^ 2 * (z₀ + a) ^ 2 + 1 := by ring
      _ = a ^ 2 * (z₀ ^ 2 * (z₀ + a) ^ 2) * (z₀ + a) ^ 2 + a ^ 2 * (z₀ + a) ^ 2 + 1 := by rw [hz₁]; ring
      _ = (a ^ 2 * (z₀ + a) ^ 2 + a ^ 2 * (z₀ + a) ^ 2) + 1 := by rw [hinv2, mul_one]
      _ = 1 := by rw [h2, zero_add]
  · rintro ⟨v, hv⟩
    refine ⟨(v + 1) * z₀ ^ 2, ?_⟩
    have hv' : v ^ 2 + 1 = a ^ 2 * (z₀ + a) ^ 2 * v :=
      char2_eq_of_add_eq_zero_w12 (by
        calc (v ^ 2 + 1) + a ^ 2 * (z₀ + a) ^ 2 * v
            = (v ^ 2 + a ^ 2 * (z₀ + a) ^ 2 * v) + 1 := by ring
          _ = 1 + 1 := by rw [hv]
          _ = 0 := h2 1)
    rw [mul_pow, char2_add_sq_w12, one_pow, hv']
    calc a ^ 2 * (z₀ + a) ^ 2 * v * (z₀ ^ 2) ^ 2 + a ^ 2 * ((v + 1) * z₀ ^ 2)
        = a ^ 2 * (z₀ ^ 2 * (z₀ + a) ^ 2) * v * z₀ ^ 2 + a ^ 2 * v * z₀ ^ 2 + a ^ 2 * z₀ ^ 2 := by ring
      _ = (a ^ 2 * v * z₀ ^ 2 + a ^ 2 * v * z₀ ^ 2) + a ^ 2 * z₀ ^ 2 := by rw [hinv2, mul_one]
      _ = a ^ 2 * z₀ ^ 2 := by rw [h2, zero_add]

/-- **THEOREM 4D-II (Pure Char-2 Ring `C_4 ∧ D_4 ⇒ Step_2(a^2)` Alive):**
In ANY char-2 commutative ring `R`, if `z₀^2 + a*z₀ = 1`, `z₁^2 + a^2*z₁ = a*z₀^3` (`C_4`),
and `y^2 + a*y = z₀` (`D_4`, `c = 0`), then `T := z₁ + y^2 + z₀^2` solves `T^2 + a^2*T = a^2*z₀^2`,
and hence `Step_2(a^2)` is ALIVE (`∃ v, v^2 + (a^2 * (z₀ + a)^2) * v = 1`)! -/
theorem char2_C4_and_D4_implies_step2_alive {R : Type*} [CommRing R] [CharP R 2]
    {a z₀ z₁ y : R} (hz₀ : z₀ ^ 2 + a * z₀ = 1)
    (hC4 : z₁ ^ 2 + a ^ 2 * z₁ = a * z₀ ^ 3) (hD4 : y ^ 2 + a * y = z₀) :
    let T := z₁ + y ^ 2 + z₀ ^ 2
    T ^ 2 + a ^ 2 * T = a ^ 2 * z₀ ^ 2 ∧
    ∃ v : R, v ^ 2 + (a ^ 2 * (z₀ + a) ^ 2) * v = 1 := by
  have h2 := char2_add_self_w12 (R := R)
  have hT : (z₁ + y ^ 2 + z₀ ^ 2) ^ 2 + a ^ 2 * (z₁ + y ^ 2 + z₀ ^ 2) = a ^ 2 * z₀ ^ 2 := by
    have hD4_sq : y ^ 4 + a ^ 2 * y ^ 2 = z₀ ^ 2 := by
      have hsq := congrArg (· ^ 2) hD4
      rw [char2_add_sq_w12] at hsq
      calc y ^ 4 + a ^ 2 * y ^ 2 = (y ^ 2) ^ 2 + (a * y) ^ 2 := by ring
        _ = z₀ ^ 2 := hsq
    rw [char2_add_sq_w12, char2_add_sq_w12]
    calc z₁ ^ 2 + (y ^ 2) ^ 2 + (z₀ ^ 2) ^ 2 + a ^ 2 * (z₁ + y ^ 2 + z₀ ^ 2)
        = (z₁ ^ 2 + a ^ 2 * z₁) + (y ^ 4 + a ^ 2 * y ^ 2) + z₀ ^ 4 + a ^ 2 * z₀ ^ 2 := by ring
      _ = a * z₀ ^ 3 + z₀ ^ 2 + z₀ ^ 4 + a ^ 2 * z₀ ^ 2 := by rw [hC4, hD4_sq]
      _ = z₀ ^ 2 * (z₀ ^ 2 + a * z₀) + z₀ ^ 2 + a ^ 2 * z₀ ^ 2 := by ring
      _ = (z₀ ^ 2 + z₀ ^ 2) + a ^ 2 * z₀ ^ 2 := by rw [hz₀, mul_one]
      _ = a ^ 2 * z₀ ^ 2 := by rw [h2, zero_add]
  have hiff := char2_W2_carry_cancel_iff_step2_alive hz₀
  refine ⟨hT, hiff.2.2.mp ⟨z₁ + y ^ 2 + z₀ ^ 2, by rw [hiff.1]; exact hT⟩⟩

/-- **THEOREM 4D-III (Pure Char-2 Ring Rigid `3/4`-Wall Involution `1 + γ` for `FullC_4`, `W_2`-Cancel, & `D_4`):**
In ANY char-2 commutative ring `R`, for ANY `a, γ : R` with `γ ^ 2 = 0`:
`(1 + γ) ^ 2 = 1`, `(a + a * γ) ^ 2 = a ^ 2`, AND the involution `(z₀, z₁, y) ↦ ((1 + γ) z₀, z₁, (1 + γ) y)`
simultaneously proves 100% invariance of:
1. `FullC4Split R (a + a * γ) ↔ FullC4Split R a`;
2. `W2CarryCancelSplit R (a + a * γ) ↔ W2CarryCancelSplit R a`;
3. `D4InvTowerSplit R (a + a * γ) ↔ D4InvTowerSplit R a`! -/
theorem char2_threeQuarter_wall_involution_pureRing {R : Type*} [CommRing R] [CharP R 2]
    (a γ : R) (hγ : γ ^ 2 = 0) :
    (1 + γ) ^ 2 = 1 ∧
    (a + a * γ) ^ 2 = a ^ 2 ∧
    (FullC4Split R (a + a * γ) ↔ FullC4Split R a) ∧
    (W2CarryCancelSplit R (a + a * γ) ↔ W2CarryCancelSplit R a) ∧
    (D4InvTowerSplit R (a + a * γ) ↔ D4InvTowerSplit R a) := by
  have h2 := char2_add_self_w12 (R := R)
  have hu2 : (1 + γ) ^ 2 = 1 := by
    calc (1 + γ) ^ 2 = 1 + (γ + γ) + γ ^ 2 := by ring
      _ = 1 := by rw [h2, hγ, add_zero, add_zero]
  have ha_sq : (a + a * γ) ^ 2 = a ^ 2 := by
    calc (a + a * γ) ^ 2 = a ^ 2 * (1 + γ) ^ 2 := by ring
      _ = a ^ 2 := by rw [hu2, mul_one]
  have ha_inv : (a + a * γ) + (a + a * γ) * γ = a := by
    calc (a + a * γ) + (a + a * γ) * γ = a * (1 + γ) ^ 2 := by ring
      _ = a := by rw [hu2, mul_one]
  have hC4_fwd : ∀ x : R, FullC4Split R x → FullC4Split R (x + x * γ) := by
    rintro x ⟨z₀, z₁, hz₀, hz₁⟩
    refine ⟨(1 + γ) * z₀, z₁, ?_, ?_⟩
    · calc ((1 + γ) * z₀) ^ 2 + (x + x * γ) * ((1 + γ) * z₀)
          = (1 + γ) ^ 2 * (z₀ ^ 2 + x * z₀) := by ring
        _ = 1 := by rw [hu2, hz₀, mul_one]
    · calc z₁ ^ 2 + (x + x * γ) ^ 2 * z₁ = z₁ ^ 2 + x ^ 2 * (1 + γ) ^ 2 * z₁ := by ring
        _ = x * z₀ ^ 3 := by rw [hu2, mul_one]; exact hz₁
        _ = x * ((1 + γ) ^ 2) ^ 2 * z₀ ^ 3 := by rw [hu2, one_pow, mul_one]
        _ = (x + x * γ) * ((1 + γ) * z₀) ^ 3 := by ring
  have hW2c_fwd : ∀ x : R, W2CarryCancelSplit R x → W2CarryCancelSplit R (x + x * γ) := by
    rintro x ⟨z₀, z₁, hz₀, hz₁⟩
    refine ⟨(1 + γ) * z₀, z₁, ?_, ?_⟩
    · calc ((1 + γ) * z₀) ^ 2 + (x + x * γ) * ((1 + γ) * z₀)
          = (1 + γ) ^ 2 * (z₀ ^ 2 + x * z₀) := by ring
        _ = 1 := by rw [hu2, hz₀, mul_one]
    · calc z₁ ^ 2 + (x + x * γ) ^ 2 * z₁ = z₁ ^ 2 + x ^ 2 * (1 + γ) ^ 2 * z₁ := by ring
        _ = x * z₀ ^ 3 + x * z₀ := by rw [hu2, mul_one]; exact hz₁
        _ = x * ((1 + γ) ^ 2) ^ 2 * z₀ ^ 3 + x * (1 + γ) ^ 2 * z₀ := by rw [hu2, one_pow, mul_one]
        _ = (x + x * γ) * ((1 + γ) * z₀) ^ 3 + (x + x * γ) * ((1 + γ) * z₀) := by ring
  have hD4_fwd : ∀ x : R, D4InvTowerSplit R x → D4InvTowerSplit R (x + x * γ) := by
    rintro x ⟨z₀, y, hz₀, hy⟩
    refine ⟨(1 + γ) * z₀, (1 + γ) * y, ?_, ?_⟩
    · calc ((1 + γ) * z₀) ^ 2 + (x + x * γ) * ((1 + γ) * z₀)
          = (1 + γ) ^ 2 * (z₀ ^ 2 + x * z₀) := by ring
        _ = 1 := by rw [hu2, hz₀, mul_one]
    · calc ((1 + γ) * y) ^ 2 + (x + x * γ) * ((1 + γ) * y)
          = (1 + γ) ^ 2 * (y ^ 2 + x * y) := by ring
        _ = x * z₀ := by rw [hu2, one_mul]; exact hy
        _ = x * (1 + γ) ^ 2 * z₀ := by rw [hu2, mul_one]
        _ = (x + x * γ) * ((1 + γ) * z₀) := by ring
  refine ⟨hu2, ha_sq,
    ⟨fun h => ha_inv ▸ hC4_fwd (a + a * γ) h, hC4_fwd a⟩,
    ⟨fun h => ha_inv ▸ hW2c_fwd (a + a * γ) h, hW2c_fwd a⟩,
    ⟨fun h => ha_inv ▸ hD4_fwd (a + a * γ) h, hD4_fwd a⟩⟩

/-- **THEOREM 4D-IIIb (Universal All-Prime Top-Wall Order-`p` Automorphism `u = 1 + γ`, `γ^p = 0`):**
In ANY char-`p` commutative ring `R`, for ANY prime `p ≥ 2` and ANY `a, z₀, γ : R` with `γ ^ p = 0`,
`u := 1 + γ` satisfies `u ^ p = 1`, `(u * a) ^ p = a ^ p`, `(u * z₀) ^ p = z₀ ^ p`, and
`(u * a) ^ (p - 1) * (u * z₀) = a ^ (p - 1) * z₀`, leaving EVERY Witt-vector carry equation
`F(z₀^p, a^{p-1} z₀, a^p)` identically invariant under `(a, z₀, z₁, ...) ↦ (u * a, u * z₀, z₁, ...)`! -/
theorem charP_topWall_automorphism_pureRing {R : Type*} [CommRing R] (p : ℕ) [hp : Fact p.Prime]
    [CharP R p] (a z₀ γ : R) (hγ : γ ^ p = 0) :
    let u := 1 + γ
    u ^ p = 1 ∧
    (u * a) ^ p = a ^ p ∧
    (u * z₀) ^ p = z₀ ^ p ∧
    (u * a) ^ (p - 1) * (u * z₀) = a ^ (p - 1) * z₀ ∧
    ((u * z₀) ^ p - (u * a) ^ (p - 1) * (u * z₀) = z₀ ^ p - a ^ (p - 1) * z₀) := by
  dsimp only
  have hu : (1 + γ) ^ p = 1 := by rw [add_pow_char, one_pow, hγ, add_zero]
  have hua : ((1 + γ) * a) ^ p = a ^ p := by rw [mul_pow, hu, one_mul]
  have huz : ((1 + γ) * z₀) ^ p = z₀ ^ p := by rw [mul_pow, hu, one_mul]
  have hmix : ((1 + γ) * a) ^ (p - 1) * ((1 + γ) * z₀) = a ^ (p - 1) * z₀ := by
    have hpow : (1 + γ) ^ (p - 1) * (1 + γ) = (1 + γ) ^ p := by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
    calc ((1 + γ) * a) ^ (p - 1) * ((1 + γ) * z₀)
        = ((1 + γ) ^ (p - 1) * (1 + γ)) * (a ^ (p - 1) * z₀) := by rw [mul_pow]; ring
      _ = a ^ (p - 1) * z₀ := by rw [hpow, hu, one_mul]
  exact ⟨hu, hua, huz, hmix, by rw [huz, hmix]⟩

/-- Specialization of the rigid `3/4`-wall involution to ALL `v(a) = 1/4, v(δ) ≥ 3/4` in `R1Quot 2` and `RCrit 2`. -/
theorem char2_threeQuarter_wall_R1_and_RCrit {a δ : R1Quot 2}
    (ha : HasLeadingVal 2 (1 / 4) (by norm_num) a) (hδ : R1ValGe 2 (3 / 4) δ) :
    (FullC4Split (R1Quot 2) (a + δ) ↔ FullC4Split (R1Quot 2) a) ∧
    (W2CarryCancelSplit (R1Quot 2) (a + δ) ↔ W2CarryCancelSplit (R1Quot 2) a) ∧
    (D4InvTowerSplit (R1Quot 2) (a + δ) ↔ D4InvTowerSplit (R1Quot 2) a) ∧
    (∀ n : ℕ,
      (FullC4Split (RCrit 2) (toRCrit 2 n a + toRCrit 2 n δ) ↔ FullC4Split (RCrit 2) (toRCrit 2 n a)) ∧
      (W2CarryCancelSplit (RCrit 2) (toRCrit 2 n a + toRCrit 2 n δ) ↔ W2CarryCancelSplit (RCrit 2) (toRCrit 2 n a)) ∧
      (D4InvTowerSplit (RCrit 2) (toRCrit 2 n a + toRCrit 2 n δ) ↔ D4InvTowerSplit (RCrit 2) (toRCrit 2 n a))) := by
  have _ : CharP (R1Quot 2) 2 := R1Quot_charP 2
  have _ : CharP (RCrit 2) 2 := charP_of_inj_w12 (toRCrit 2 0) (toRCrit_injective 2 0)
  -- Since `v(a) = 1/4` and `v(δ) ≥ 3/4`, `δ = a * γ` with `γ ^ 2 = 0`!
  have hdvd : a ∣ δ := by
    rw [R1_dvd_iff_valGe]
    refine ⟨fun h0 => (ha.1 (h0 ▸ r1Coeff_zero 2 _ (by norm_num))).elim, fun q hq1 hql => ?_⟩
    rw [leadingVal_unique 2 hql ha]
    exact r1ValGe_mono 2 (by norm_num) hδ
  obtain ⟨γ, hγ_eq⟩ := hdvd
  have hγ_ge : R1ValGe 2 (1 / 2) γ := by
    by_contra hnot
    have hγ0 : γ ≠ 0 := fun h0 => hnot (h0 ▸ r1ValGe_zero 2 _)
    obtain ⟨ρ, hρ1, _, _, hγ_lead⟩ := exists_leadingVal_of_ne_zero 2 hγ0
    have hρ_lt : ρ < 1 / 2 := by
      by_contra hge; exact hnot (fun q _ hq => hγ_lead.2 q (lt_of_lt_of_le hq (not_lt.mp hge)))
    have hmul := (hasLeadingVal_mul_w12 2 (by linarith : (1 : ℚ) / 4 + ρ < 1) ha hγ_lead).1
    exact hmul.1 (by rw [← hγ_eq]; exact hδ _ (by linarith) (by linarith))
  have hγ_sq : γ ^ 2 = 0 := by
    rw [← r1ValGe_one_iff_eq_zero 2, sq]
    have := r1ValGe_mul 2 hγ_ge hγ_ge
    rwa [show (1 : ℚ) / 2 + 1 / 2 = 1 by norm_num] at this
  have hR1 := char2_threeQuarter_wall_involution_pureRing a γ hγ_sq
  rw [← hγ_eq] at hR1
  refine ⟨hR1.2.2.1, hR1.2.2.2.1, hR1.2.2.2.2, fun n => ?_⟩
  have hγn_sq : (toRCrit 2 n γ) ^ 2 = 0 := by rw [← map_pow, hγ_sq, map_zero]
  have hRC := char2_threeQuarter_wall_involution_pureRing (toRCrit 2 n a) (toRCrit 2 n γ) hγn_sq
  rw [← map_mul, ← hγ_eq] at hRC
  exact ⟨hRC.2.2.1, hRC.2.2.2.1, hRC.2.2.2.2⟩

private theorem isInvPElem2_sq_iff_quarter (a : R1Quot 2) :
    IsInvPElem 2 (R1Quot 2) (a ^ 2) ↔ HasLeadingVal 2 (1 / 4) (by norm_num) a := by
  constructor
  · intro ha2
    have hl2 : HasLeadingVal 2 (1 / 2) (by norm_num) (a ^ 2) := by
      have := isInvPElem_R1_hasLeadingVal_w12 2 ha2
      exact hasLeadingVal_congr_w12 2 (by norm_num) this
    have ha0 : a ≠ 0 := fun h0 => ha2.1 (by rw [h0, zero_pow (by norm_num)])
    obtain ⟨α, hα1, _, _, ha_lead⟩ := exists_leadingVal_of_ne_zero 2 ha0
    have h2α_lt1 : (2 : ℚ) * α < 1 := by
      by_contra hge
      have hge1 : 1 ≤ α + α := by linarith
      have ha2_0 : a ^ 2 = 0 := by
        rw [← r1ValGe_one_iff_eq_zero 2, sq]
        exact r1ValGe_mono 2 hge1 (r1ValGe_mul 2 (fun q _ hq => ha_lead.2 q hq) (fun q _ hq => ha_lead.2 q hq))
      exact ha2.1 ha2_0
    have hl2' := (hasLeadingVal_pow_w12 2 ha_lead 2 (by omega) h2α_lt1).1
    have hEq := leadingVal_unique 2 hl2' hl2
    have hα_eq : α = 1 / 4 := by linarith
    exact hasLeadingVal_congr_w12 2 hα_eq ha_lead
  · intro ha
    have hl2 := (hasLeadingVal_pow_w12 2 ha 2 (by omega) (by norm_num : (2 : ℚ) * (1 / 4) < 1)).1
    have hl2' : HasLeadingVal 2 (1 / 2) (by norm_num) (a ^ 2) :=
      hasLeadingVal_congr_w12 2 (by norm_num) hl2
    refine ⟨fun h0 => hl2'.1 (h0 ▸ r1Coeff_zero 2 _ (by norm_num)), ?_, fun y hy => ?_⟩
    · rw [← r1ValGe_one_iff_eq_zero 2, sq]
      have := r1ValGe_mul 2 (fun q _ hq => hl2'.2 q hq) (fun q _ hq => hl2'.2 q hq)
      rwa [show (1 : ℚ) / 2 + 1 / 2 = 1 by norm_num] at this
    · rw [R1_dvd_iff_valGe]
      refine ⟨fun h0 => (hl2'.1 (h0 ▸ r1Coeff_zero 2 _ (by norm_num))).elim, fun q hq1 hql => ?_⟩
      rw [leadingVal_unique 2 hql hl2']
      have hpow := (r1ValGe_one_iff_eq_zero 2).mpr hy
      exact r1ValGe_of_pow_prime_valGe 2 le_rfl (by rwa [show ((2 : ℕ) : ℚ) * (1 / 2) = 1 by norm_num])

/-- **THEOREM 4D-IV (Exact Equivalence of `W_2` Carry Cancellation, `I_{3/4}`-Invariant `D_4`, & Layer-1 + `Step_2(a^2)`-Depth ≥ 2 in `R1Quot 2`):**
For EVERY `a ∈ R1Quot 2` with `v(a) = 1/4` (`HasLeadingVal 2 (1/4) _ a`):
1. `W2CarryCancelSplit (R1Quot 2) a ↔ D4InvTowerSplit (R1Quot 2) a`;
2. `W2CarryCancelSplit (R1Quot 2) a ↔ ((∃ z₀ : R1Quot 2, z₀ ^ 2 + a * z₀ = 1) ∧ ∃ c : R1Quot 2, IsCritBetaElem 2 (R1Quot 2) c ∧ (phiPR1 2)^[2] c = a ^ 2)`! -/
theorem R1_W2_carry_cancel_iff_D4_inv_tower {a : R1Quot 2}
    (ha : HasLeadingVal 2 (1 / 4) (by norm_num) a) :
    (W2CarryCancelSplit (R1Quot 2) a ↔ D4InvTowerSplit (R1Quot 2) a) ∧
    (W2CarryCancelSplit (R1Quot 2) a ↔
      ((∃ z₀ : R1Quot 2, z₀ ^ 2 + a * z₀ = 1) ∧
       ∃ c : R1Quot 2, IsCritBetaElem 2 (R1Quot 2) c ∧ (phiPR1 2)^[2] c = a ^ 2)) := by
  have _ : CharP (R1Quot 2) 2 := R1Quot_charP 2
  have h2 := char2_add_self_w12 (R := R1Quot 2)
  have ha2_inv : IsInvPElem 2 (R1Quot 2) (a ^ 2) := (isInvPElem2_sq_iff_quarter a).mpr ha
  have ha2_beta : IsCritBetaElem 2 (R1Quot 2) (a ^ 2) :=
    (isCritBetaElem_iff_isInv2_R1_and_RCrit.1 (a ^ 2)).mpr ha2_inv
  have hW2_iff_D4 : W2CarryCancelSplit (R1Quot 2) a ↔ D4InvTowerSplit (R1Quot 2) a := by
    constructor
    · rintro ⟨z₀, z₁, hz₀, hz₁⟩
      have hcancel := (char2_W2_carry_cancel_iff_step2_alive hz₀).1
      rw [hcancel] at hz₁
      set y₀ := frobRootR1 2 1 z₁
      have hy₀_sq : y₀ ^ 2 = z₁ := frobRootR1_pow_prime 2 0 z₁
      set e := y₀ ^ 2 + a * y₀ + a * z₀
      have he_sq : e ^ 2 = 0 := by
        dsimp only [e]
        rw [char2_add_sq_w12, char2_add_sq_w12, mul_pow, mul_pow, hy₀_sq]
        calc z₁ ^ 2 + a ^ 2 * z₁ + a ^ 2 * z₀ ^ 2 = a ^ 2 * z₀ ^ 2 + a ^ 2 * z₀ ^ 2 := by rw [hz₁]
          _ = 0 := h2 _
      obtain ⟨r, hr⟩ := ha2_inv.2.2 e he_sq
      set r₀ : ZMod 2 := r1Coeff 2 0 one_pos r
      set rPos : R1Quot 2 := r - mkScalar 2 r₀
      have hrPos_0 : r1Coeff 2 0 one_pos rPos = 0 := by
        dsimp only [rPos, r₀]; rw [r1Coeff_sub]; unfold mkScalar
        rw [r1Coeff_mkR1, HahnSeries.coeff_single_same, sub_self]
      obtain ⟨u, hu⟩ := r1_nilpotent_as_absorb 2 hrPos_0
      have hu2 : u ^ 2 + u = rPos := by
        rw [char2_sub_eq_add_w12, char2_neg_eq_w12] at hu; exact hu
      have hr₀_sq : mkScalar 2 r₀ ^ 2 + mkScalar 2 r₀ = 0 := by
        rw [sq, ← mkScalar_mul, ← mkScalar_add]
        have h2z : ∀ x : ZMod 2, x * x + x = 0 := by decide
        rw [h2z r₀, mkScalar_zero]
      refine ⟨z₀ + mkScalar 2 r₀ * a, y₀ + a * u, ?_, ?_⟩
      · rw [char2_add_sq_w12, mul_pow]
        calc z₀ ^ 2 + mkScalar 2 r₀ ^ 2 * a ^ 2 + a * (z₀ + mkScalar 2 r₀ * a)
            = (z₀ ^ 2 + a * z₀) + (mkScalar 2 r₀ ^ 2 + mkScalar 2 r₀) * a ^ 2 := by ring
          _ = 1 := by rw [hz₀, hr₀_sq]; ring
      · have hy₀_eq : y₀ ^ 2 + a * y₀ = a * z₀ + a ^ 2 * mkScalar 2 r₀ + a ^ 2 * rPos := by
          have hr_split : r = mkScalar 2 r₀ + rPos := by dsimp only [rPos]; ring
          have h1 : y₀ ^ 2 + a * y₀ + a * z₀ = a ^ 2 * (mkScalar 2 r₀ + rPos) := by rw [← hr_split]; exact hr
          apply char2_eq_of_add_eq_zero_w12
          calc (y₀ ^ 2 + a * y₀) + (a * z₀ + a ^ 2 * mkScalar 2 r₀ + a ^ 2 * rPos)
              = (y₀ ^ 2 + a * y₀ + a * z₀) + a ^ 2 * (mkScalar 2 r₀ + rPos) := by ring
            _ = a ^ 2 * (mkScalar 2 r₀ + rPos) + a ^ 2 * (mkScalar 2 r₀ + rPos) := by rw [h1]
            _ = 0 := h2 _
        rw [char2_add_sq_w12, mul_pow]
        calc y₀ ^ 2 + a ^ 2 * u ^ 2 + a * (y₀ + a * u)
            = (y₀ ^ 2 + a * y₀) + a ^ 2 * (u ^ 2 + u) := by ring
          _ = (a * z₀ + a ^ 2 * mkScalar 2 r₀ + a ^ 2 * rPos) + a ^ 2 * rPos := by rw [hy₀_eq, hu2]
          _ = a * (z₀ + mkScalar 2 r₀ * a) + (a ^ 2 * rPos + a ^ 2 * rPos) := by ring
          _ = a * (z₀ + mkScalar 2 r₀ * a) := by rw [h2, add_zero]
    · rintro ⟨z₀, y, hz₀, hy⟩
      have hcancel := (char2_W2_carry_cancel_iff_step2_alive hz₀).1
      refine ⟨z₀, y ^ 2, hz₀, ?_⟩
      rw [hcancel]
      have hsq := congrArg (· ^ 2) hy
      rw [char2_add_sq_w12, mul_pow, mul_pow] at hsq
      exact hsq
  have hW2_iff_phi2 : W2CarryCancelSplit (R1Quot 2) a ↔
      ((∃ z₀ : R1Quot 2, z₀ ^ 2 + a * z₀ = 1) ∧
       ∃ c : R1Quot 2, IsCritBetaElem 2 (R1Quot 2) c ∧ (phiPR1 2)^[2] c = a ^ 2) := by
    have hbij := phiP_stepP_bijection_R1 2
    constructor
    · rintro ⟨z₀, z₁, hz₀, hz₁⟩
      refine ⟨⟨z₀, hz₀⟩, ?_⟩
      obtain ⟨v, hv⟩ := (char2_W2_carry_cancel_iff_step2_alive hz₀).2.2.mp ⟨z₁, hz₁⟩
      have hinv := (char2_W2_carry_cancel_iff_step2_alive hz₀).2.1
      have hsq_z0 : (z₀ ^ 2) ^ 2 - a ^ 2 * z₀ ^ 2 = 1 := by
        rw [char2_sub_eq_add_w12]
        have hsq := congrArg (· ^ 2) hz₀
        rw [char2_add_sq_w12, mul_pow, one_pow] at hsq
        exact hsq
      obtain ⟨u, hu, hb1_beta, hb1_phi⟩ := hbij.2.2 (a ^ 2) ha2_beta (z₀ ^ 2) hsq_z0
      have hu_inv : ((u⁻¹ : (R1Quot 2)ˣ) : R1Quot 2) = (z₀ + a) ^ 2 := by
        have hmul : (u : R1Quot 2) * (z₀ + a) ^ 2 = 1 := by rw [hu, ← mul_pow, hinv, one_pow]
        calc ((u⁻¹ : (R1Quot 2)ˣ) : R1Quot 2) = ((u⁻¹ : (R1Quot 2)ˣ) : R1Quot 2) * ((u : R1Quot 2) * (z₀ + a) ^ 2) := by rw [hmul, mul_one]
          _ = (((u⁻¹ : (R1Quot 2)ˣ) : R1Quot 2) * (u : R1Quot 2)) * (z₀ + a) ^ 2 := by ring
          _ = (z₀ + a) ^ 2 := by rw [Units.inv_mul, one_mul]
      rw [pow_one, hu_inv] at hb1_beta hb1_phi
      have hv' : v ^ 2 - (a ^ 2 * (z₀ + a) ^ 2) * v = 1 := by rw [char2_sub_eq_add_w12]; exact hv
      obtain ⟨_, _, hc_beta, hc_phi⟩ := hbij.2.2 _ hb1_beta v hv'
      refine ⟨_, hc_beta, ?_⟩
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
      rw [hc_phi, hb1_phi]
    · rintro ⟨⟨z₀, hz₀⟩, ⟨c, hc_beta, hc_phi2⟩⟩
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at hc_phi2
      set b₁ := phiPR1 2 c
      have hb₁_beta : IsCritBetaElem 2 (R1Quot 2) b₁ := (hbij.1 c hc_beta).1
      obtain ⟨v_u, hv_eq, _⟩ := (hbij.1 c hc_beta).2
      have hinv := (char2_W2_carry_cancel_iff_step2_alive hz₀).2.1
      have hsq_z0 : (z₀ ^ 2) ^ 2 - a ^ 2 * z₀ ^ 2 = 1 := by
        rw [char2_sub_eq_add_w12]
        have hsq := congrArg (· ^ 2) hz₀
        rw [char2_add_sq_w12, mul_pow, one_pow] at hsq
        exact hsq
      obtain ⟨u, hu, hb1'_beta, hb1'_phi⟩ := hbij.2.2 (a ^ 2) ha2_beta (z₀ ^ 2) hsq_z0
      have hu_inv : ((u⁻¹ : (R1Quot 2)ˣ) : R1Quot 2) = (z₀ + a) ^ 2 := by
        have hmul : (u : R1Quot 2) * (z₀ + a) ^ 2 = 1 := by rw [hu, ← mul_pow, hinv, one_pow]
        calc ((u⁻¹ : (R1Quot 2)ˣ) : R1Quot 2) = ((u⁻¹ : (R1Quot 2)ˣ) : R1Quot 2) * ((u : R1Quot 2) * (z₀ + a) ^ 2) := by rw [hmul, mul_one]
          _ = (((u⁻¹ : (R1Quot 2)ˣ) : R1Quot 2) * (u : R1Quot 2)) * (z₀ + a) ^ 2 := by ring
          _ = (z₀ + a) ^ 2 := by rw [Units.inv_mul, one_mul]
      rw [pow_one, hu_inv] at hb1'_beta hb1'_phi
      have hb1_eq : b₁ = a ^ 2 * (z₀ + a) ^ 2 :=
        hbij.2.1 b₁ (a ^ 2 * (z₀ + a) ^ 2) hb₁_beta hb1'_beta (hc_phi2.trans hb1'_phi.symm)
      dsimp only [b₁] at hb1_eq
      rw [hb1_eq, char2_sub_eq_add_w12] at hv_eq
      obtain ⟨z₁, hz₁⟩ := (char2_W2_carry_cancel_iff_step2_alive hz₀).2.2.mpr ⟨(v_u : R1Quot 2), hv_eq⟩
      exact ⟨z₀, z₁, hz₀, hz₁⟩
  exact ⟨hW2_iff_D4, hW2_iff_phi2⟩

/-- **THEOREM 4D-V (Exact Odd-`m` Parity Law on `a_m = ψ_m^{(2)}(t^{1/4})`, `m ≥ 3`):**
For EVERY `m ≥ 3`, letting `a_m := psiUnified 2 m _ (t^{1/4}) ∈ R1Quot 2`:
1. `a_m ^ 2 = phiDepthTestBm 2 m = t^{1/2} + t^{1 - 1/2^m}`;
2. Layer-1 `z₀ ^ 2 + a_m * z₀ = 1` ALWAYS splits in `R1Quot 2`;
3. `W2CarryCancelSplit (R1Quot 2) a_m ↔ D4InvTowerSplit (R1Quot 2) a_m ↔ 2 ∣ (m - 1)` (i.e. `m` is odd)! -/
theorem char2_W2_cancel_odd_m_parity (m : ℕ) (hm : 3 ≤ m) :
    let tQuarter : R1Quot 2 := monomR1 2 (1 / (2 : ℚ) ^ 2) (by positivity) (isZInvP_inv_pow_w12 2 2)
    let am : R1Quot 2 := psiUnified 2 m (by omega) tQuarter
    am ^ 2 = phiDepthTestBm 2 m ∧
    (∃ z₀ : R1Quot 2, z₀ ^ 2 + am * z₀ = 1) ∧
    (W2CarryCancelSplit (R1Quot 2) am ↔ 2 ∣ (m - 1)) ∧
    (D4InvTowerSplit (R1Quot 2) am ↔ 2 ∣ (m - 1)) := by
  dsimp only
  have _ : CharP (R1Quot 2) 2 := R1Quot_charP 2
  have h2 := char2_add_self_w12 (R := R1Quot 2)
  set tQtr : R1Quot 2 := monomR1 2 (1 / (2 : ℚ) ^ 2) (by positivity) (isZInvP_inv_pow_w12 2 2)
  set am : R1Quot 2 := psiUnified 2 m (by omega) tQtr
  have htQtr_sq : tQtr ^ 2 = tBetaW12 2 := by
    dsimp only [tQtr]; rw [monomR1_pow_w12]; unfold tBetaW12 monomR1; rw [mkR1_eq_iff]
    norm_num; exact truncEq_refl _
  have ham_sq : am ^ 2 = phiDepthTestBm 2 m := by
    dsimp only [am]; rw [← map_pow, htQtr_sq, psiUnified_on_tBeta 2 m (by omega)]
  have htQtr_lead : HasLeadingVal 2 (1 / 4) (by norm_num) tQtr := by
    refine ⟨?_, fun q hq => ?_⟩
    · dsimp only [tQtr]; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single]; norm_num
    · have hge := r1ValGe_of_monom_w12 2 (1 / (2 : ℚ) ^ 2) (by positivity) (isZInvP_inv_pow_w12 2 2)
      exact hge q (by linarith) (by linarith)
  have ham_lead : HasLeadingVal 2 (1 / 4) (by norm_num) am :=
    (psiUnified_preserves_leadingVal 2 m (by omega) htQtr_lead).1
  -- Explicit formula `am = t^{1/4} + t^{1/2 - 1/2^{m+1}}` (since `p - 1 = 1` at `p = 2`!):
  have ham_explicit : am = tQtr +
      monomR1 2 (1 / 2 - 1 / (2 : ℚ) ^ (m + 1))
        (by
          have h1 : (1 : ℚ) / (2 : ℚ) ^ (m + 1) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by
              calc (2 : ℚ) = (2 : ℚ) ^ 1 := (pow_one _).symm
                _ ≤ (2 : ℚ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega))
          linarith)
        (isZInvP_sub (isZInvP_inv_pow_w12 2 1 |> fun h => by simpa [pow_one] using h) (isZInvP_inv_pow_w12 2 (m + 1))) := by
    dsimp only [am, tQtr]
    have hinv := psiUnified_inv_pow 2 m (by omega) 2
    simp only [Nat.cast_ofNat] at hinv
    rw [hinv]; unfold psiUnifiedGen
    have hu_eq : psiUnifiedUnit 2 m (by omega) 2 = 1 + psiUnifiedX 2 m 2 (by omega) := by
      have hspec := (nilpotentCthRoot_spec 2 (2 - 1) prime_not_dvd_pred (psiUnifiedX_nilpotent 2 m 2 (by omega))).2
      change psiUnifiedUnit 2 m (by omega) 2 ^ 1 = 1 - psiUnifiedX 2 m 2 (by omega) at hspec
      rw [pow_one, char2_sub_eq_add_w12] at hspec; exact hspec
    rw [hu_eq, mul_add, mul_one]
    congr 1
    unfold psiUnifiedX; rw [monomR1_mul_w12]; unfold monomR1; rw [mkR1_eq_iff]
    have hexp : 1 / ((2 : ℕ) : ℚ) ^ 2 + (1 - 1 / ((2 : ℕ) : ℚ) ^ (m - 1)) / ((2 : ℕ) : ℚ) ^ 2 =
        1 / 2 - 1 / (2 : ℚ) ^ (m + 1) := by
      simp only [Nat.cast_ofNat]
      have hpow : (2 : ℚ) ^ (m + 1) = (2 : ℚ) ^ (m - 1) * (2 : ℚ) ^ 2 := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]; field_simp [(pow_pos (by norm_num : (0 : ℚ) < 2) (m - 1)).ne']; ring
    rw [hexp]; exact truncEq_refl _
  -- Construct `z₀` solving `z₀ ^ 2 + am * z₀ = 1` via telescoping `S_m = ∑_{j < m} t^{1/4 - 1/2^{j+2}}`!
  have hz0_ex : ∃ z₀ : R1Quot 2, z₀ ^ 2 + am * z₀ = 1 := by
    let term : ℕ → R1Quot 2 := fun j =>
      monomR1 2 (1 / 4 - 1 / (2 : ℚ) ^ (j + 2))
        (by
          have h1 : (1 : ℚ) / (2 : ℚ) ^ (j + 2) ≤ 1 / 4 :=
            one_div_le_one_div_of_le (by norm_num) (by
              calc (4 : ℚ) = (2 : ℚ) ^ 2 := by norm_num
                _ ≤ (2 : ℚ) ^ (j + 2) := pow_le_pow_right₀ (by norm_num) (by omega))
          linarith)
        (isZInvP_sub (isZInvP_inv_pow_w12 2 2 |> fun h => by simpa [show (2 : ℚ) ^ 2 = 4 by norm_num] using h)
          (isZInvP_inv_pow_w12 2 (j + 2)))
    let tail : R1Quot 2 := ∑ j ∈ Finset.range (m - 1), term (j + 1)
    let Sm : R1Quot 2 := 1 + tail
    have hterm0 : term 0 = 1 := by
      dsimp only [term]; unfold monomR1; rw [← mkR1_one, mkR1_eq_iff]
      norm_num; exact truncEq_refl _
    have hSm_sum : Sm = ∑ j ∈ Finset.range m, term j := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_rhs => rw [hm_eq, Finset.sum_range_succ', hterm0]
      dsimp only [Sm, tail]; ring
    have hstep_tele : ∀ j : ℕ, term j ^ 2 + tQtr * term j =
        monomR1 2 (1 / 2 - 1 / (2 : ℚ) ^ (j + 1))
          (by
            have h1 : (1 : ℚ) / (2 : ℚ) ^ (j + 1) ≤ 1 / 2 :=
              one_div_le_one_div_of_le (by norm_num) (by
                calc (2 : ℚ) = (2 : ℚ) ^ 1 := (pow_one _).symm
                  _ ≤ (2 : ℚ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega))
            linarith)
          (isZInvP_sub (isZInvP_inv_pow_w12 2 1 |> fun h => by simpa [pow_one] using h)
            (isZInvP_inv_pow_w12 2 (j + 1))) +
        monomR1 2 (1 / 2 - 1 / (2 : ℚ) ^ (j + 2))
          (by
            have h1 : (1 : ℚ) / (2 : ℚ) ^ (j + 2) ≤ 1 / 2 :=
              one_div_le_one_div_of_le (by norm_num) (by
                calc (2 : ℚ) = (2 : ℚ) ^ 1 := (pow_one _).symm
                  _ ≤ (2 : ℚ) ^ (j + 2) := pow_le_pow_right₀ (by norm_num) (by omega))
            linarith)
          (isZInvP_sub (isZInvP_inv_pow_w12 2 1 |> fun h => by simpa [pow_one] using h)
            (isZInvP_inv_pow_w12 2 (j + 2))) := by
      intro j; dsimp only [term, tQtr]
      rw [monomR1_pow_w12, monomR1_mul_w12]
      congr 1
      · unfold monomR1; rw [mkR1_eq_iff]
        have : ((2 : ℕ) : ℚ) * (1 / 4 - 1 / (2 : ℚ) ^ (j + 2)) = 1 / 2 - 1 / (2 : ℚ) ^ (j + 1) := by
          rw [pow_succ (2 : ℚ) (j + 1)]; push_cast; field_simp [(pow_pos (by norm_num : (0 : ℚ) < 2) (j + 1)).ne']; ring
        rw [this]; exact truncEq_refl _
      · unfold monomR1; rw [mkR1_eq_iff]
        have : 1 / (2 : ℚ) ^ 2 + (1 / 4 - 1 / (2 : ℚ) ^ (j + 2)) = 1 / 2 - 1 / (2 : ℚ) ^ (j + 2) := by ring
        rw [this]; exact truncEq_refl _
    let fMon : ℕ → R1Quot 2 := fun k =>
      monomR1 2 (1 / 2 - 1 / (2 : ℚ) ^ (k + 1))
        (by
          have h1 : (1 : ℚ) / (2 : ℚ) ^ (k + 1) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by
              calc (2 : ℚ) = (2 : ℚ) ^ 1 := (pow_one _).symm
                _ ≤ (2 : ℚ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega))
          linarith)
        (isZInvP_sub (isZInvP_inv_pow_w12 2 1 |> fun h => by simpa [pow_one] using h)
          (isZInvP_inv_pow_w12 2 (k + 1)))
    have hfMon0 : fMon 0 = 1 := by
      dsimp only [fMon]; unfold monomR1; rw [← mkR1_one, mkR1_eq_iff]; norm_num; exact truncEq_refl _
    have hSm_tQtr : Sm ^ 2 + tQtr * Sm = 1 + fMon m := by
      rw [hSm_sum, r1_sum_pow_prime_w12, Finset.mul_sum, ← Finset.sum_add_distrib]
      have hcongr : ∑ j ∈ Finset.range m, (term j ^ 2 + tQtr * term j) =
          ∑ j ∈ Finset.range m, (fMon (j + 1) - fMon j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hstep_tele j, char2_sub_eq_add_w12 (R := R1Quot 2), add_comm]
      rw [hcongr, Finset.sum_range_sub, char2_sub_eq_add_w12 (R := R1Quot 2), hfMon0, add_comm]
    have hSm_am : Sm ^ 2 + am * Sm + 1 = fMon m * tail := by
      have ham_f : am = tQtr + fMon m := ham_explicit
      calc Sm ^ 2 + am * Sm + 1 = (Sm ^ 2 + tQtr * Sm) + fMon m * (1 + tail) + 1 := by
            rw [ham_f]; dsimp only [Sm]; ring
        _ = (1 + 1) + (fMon m + fMon m) + fMon m * tail := by rw [hSm_tQtr]; ring
        _ = fMon m * tail := by rw [h2, h2]; ring
    have htail_ge : R1ValGe 2 (1 / 8) tail := by
      refine r1ValGe_sum_w12 2 _ _ _ fun j _ => ?_
      refine r1ValGe_mono 2 ?_ (r1ValGe_of_monom_w12 2 _ _ _)
      have h1 : (1 : ℚ) / (2 : ℚ) ^ (j + 1 + 2) ≤ 1 / 8 :=
        one_div_le_one_div_of_le (by norm_num) (by
          calc (8 : ℚ) = (2 : ℚ) ^ 3 := by norm_num
            _ ≤ (2 : ℚ) ^ (j + 1 + 2) := pow_le_pow_right₀ (by norm_num) (by omega))
      linarith
    have hfMon_ge : R1ValGe 2 (1 / 2 - 1 / (2 : ℚ) ^ (m + 1)) (fMon m) :=
      r1ValGe_of_monom_w12 2 _ _ _
    have herr_ge : R1ValGe 2 (9 / 16) (fMon m * tail) := by
      refine r1ValGe_mono 2 ?_ (r1ValGe_mul 2 hfMon_ge htail_ge)
      have h1 : (1 : ℚ) / (2 : ℚ) ^ (m + 1) ≤ 1 / 16 :=
        one_div_le_one_div_of_le (by norm_num) (by
          calc (16 : ℚ) = (2 : ℚ) ^ 4 := by norm_num
            _ ≤ (2 : ℚ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega))
      linarith
    have ham2_lead : HasLeadingVal 2 (1 / 2) (by norm_num) (am ^ 2) :=
      hasLeadingVal_congr_w12 2 (by norm_num) (hasLeadingVal_pow_w12 2 ham_lead 2 (by omega) (by norm_num)).1
    have hdvd : am ^ 2 ∣ (fMon m * tail) := by
      rw [R1_dvd_iff_valGe]
      refine ⟨fun h0 => (ham2_lead.1 (h0 ▸ r1Coeff_zero 2 _ (by norm_num))).elim, fun q hq1 hql => ?_⟩
      rw [leadingVal_unique 2 hql ham2_lead]
      exact r1ValGe_mono 2 (by norm_num) herr_ge
    obtain ⟨r, hr⟩ := hdvd
    have hr0 : r1Coeff 2 0 one_pos r = 0 := by
      have hc := r1Coeff_mul_of_valGe_w12 2 (by norm_num : (1 : ℚ) / 2 < 1) one_pos
        (by norm_num : (1 : ℚ) / 2 + 0 < 1) (fun q _ hq => ham2_lead.2 q hq) (r1ValGe_zero_all 2 r)
      rw [← hr] at hc
      have h0 : r1Coeff 2 (1 / 2 + 0) (by norm_num) (fMon m * tail) = 0 := herr_ge _ (by norm_num) (by norm_num)
      rw [h0] at hc
      exact (mul_eq_zero.mp hc.symm).resolve_left ham2_lead.1
    obtain ⟨u, hu⟩ := r1_nilpotent_as_absorb 2 hr0
    have hu2 : u ^ 2 + u = r := by
      rw [char2_sub_eq_add_w12, char2_neg_eq_w12] at hu; exact hu
    refine ⟨Sm + am * u, ?_⟩
    rw [char2_add_sq_w12, mul_pow]
    have hSm_am' : Sm ^ 2 + am * Sm = fMon m * tail + 1 :=
      char2_eq_of_add_eq_zero_w12 (by
        calc (Sm ^ 2 + am * Sm) + (fMon m * tail + 1)
            = (Sm ^ 2 + am * Sm + 1) + fMon m * tail := by ring
          _ = fMon m * tail + fMon m * tail := by rw [hSm_am]
          _ = 0 := h2 _)
    calc Sm ^ 2 + am ^ 2 * u ^ 2 + am * (Sm + am * u)
        = (Sm ^ 2 + am * Sm) + am ^ 2 * (u ^ 2 + u) := by ring
      _ = (fMon m * tail + 1) + am ^ 2 * r := by rw [hSm_am', hu2]
      _ = (fMon m * tail + fMon m * tail) + 1 := by rw [← hr]; ring
      _ = 1 := by rw [h2, zero_add]
  have hequiv := R1_W2_carry_cancel_iff_D4_inv_tower ham_lead
  have hdepth := stepP_orbit_depth_bm 2 m (by omega)
  have hphi2_iff_even : (∃ c : R1Quot 2, IsCritBetaElem 2 (R1Quot 2) c ∧ (phiPR1 2)^[2] c = am ^ 2) ↔
      2 ∣ (m - 1) := by
    rw [ham_sq]
    set d := 2 ^ ((m - 1).factorization 2)
    constructor
    · intro h2ex
      by_contra hodd
      have hfac0 : (m - 1).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hodd
      have hd1 : d = 1 := by dsimp only [d]; rw [hfac0, pow_zero]
      have hnot2 := hdepth.2.2
      rw [hd1] at hnot2
      exact hnot2 h2ex
    · intro heven
      have hfac_pos : 1 ≤ (m - 1).factorization 2 :=
        Nat.Prime.factorization_pos_of_dvd (by decide) (by omega) heven
      have hd_ge2 : 2 ≤ d := by
        dsimp only [d]
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ ((m - 1).factorization 2) := Nat.pow_le_pow_right (by omega) hfac_pos
      obtain ⟨c₀, hc₀_beta, hc₀_eq⟩ := hdepth.2.1
      have hiter_beta : ∀ k : ℕ, IsCritBetaElem 2 (R1Quot 2) ((phiPR1 2)^[k] c₀) := by
        intro k; induction k with
        | zero => simpa using hc₀_beta
        | succ k ihk => rw [Function.iterate_succ_apply']; exact phiPR1_preserves_isCritBeta 2 ihk
      refine ⟨(phiPR1 2)^[d - 2] c₀, hiter_beta (d - 2), ?_⟩
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hd_ge2]
      exact hc₀_eq
  have hW2_iff : W2CarryCancelSplit (R1Quot 2) am ↔ 2 ∣ (m - 1) := by
    rw [hequiv.2, hphi2_iff_even]; exact ⟨fun h => h.2, fun h => ⟨hz0_ex, h⟩⟩
  exact ⟨ham_sq, hz0_ex, hW2_iff, hequiv.1.symm.trans hW2_iff⟩

private theorem isInvPElem_mul_unit_w12 {p : ℕ} {R : Type*} [CommRing R] {a u uInv : R}
    (ha : IsInvPElem p R a) (hu : u * uInv = 1) : IsInvPElem p R (a * u) := by
  refine ⟨fun h0 => ha.1 (by calc a = (a * u) * uInv := by rw [mul_assoc, hu, mul_one]
                              _ = 0 := by rw [h0, zero_mul]),
    by rw [mul_pow, ha.2.1, zero_mul], fun y hy => ?_⟩
  obtain ⟨q, hq⟩ := ha.2.2 y hy
  exact ⟨q * uInv, by calc y = a * q := hq
                        _ = (a * u) * (q * uInv) := by rw [show (a * u) * (q * uInv) = a * (u * uInv) * q by ring, hu, mul_one]⟩

private theorem isSubCritElem2_of_isInvPElem_sq {R : Type*} [CommRing R] {a : R}
    (ha2 : IsInvPElem 2 R (a ^ 2)) : IsSubCritElem 2 R a := by
  refine ⟨fun h0 => ha2.1 (by rw [h0, zero_pow (by norm_num)]), ?_, fun y hy => ?_⟩
  · by_cases ha3 : a ^ 3 = 0
    · exact ⟨a ^ 2, ha2.1, by rw [← pow_succ', ha3]⟩
    · exact ⟨a ^ 3, ha3, by rw [← pow_succ', show a ^ 4 = (a ^ 2) ^ 2 by ring, ha2.2.1]⟩
  · obtain ⟨q, hq⟩ := ha2.2.2 y hy
    exact ⟨a * q, by rw [hq]; ring⟩

private theorem char2_W2_cancel_z0_indep_R1_and_RCrit :
    (∀ (a z₀ z₀' : R1Quot 2), IsInvPElem 2 (R1Quot 2) (a ^ 2) →
      z₀ ^ 2 + a * z₀ = 1 → z₀' ^ 2 + a * z₀' = 1 →
      a ^ 2 * z₀' ^ 2 = a ^ 2 * z₀ ^ 2) ∧
    (∀ (a z₀ z₀' : RCrit 2), IsInvPElem 2 (RCrit 2) (a ^ 2) →
      z₀ ^ 2 + a * z₀ = 1 → z₀' ^ 2 + a * z₀' = 1 →
      a ^ 2 * z₀' ^ 2 = a ^ 2 * z₀ ^ 2) := by
  have _ : CharP (R1Quot 2) 2 := R1Quot_charP 2
  have _ : CharP (RCrit 2) 2 := charP_of_inj_w12 (toRCrit 2 0) (toRCrit_injective 2 0)
  have hgen : ∀ (R : Type) [CommRing R] [CharP R 2]
      (hker : ∀ {b : R}, IsInvPElem 2 R b → ∀ z : R, z ^ 2 - b * z = 0 → b ∣ z)
      (a z₀ z₀' : R), IsInvPElem 2 R (a ^ 2) →
      z₀ ^ 2 + a * z₀ = 1 → z₀' ^ 2 + a * z₀' = 1 →
      a ^ 2 * z₀' ^ 2 = a ^ 2 * z₀ ^ 2 := by
    intro R _ _ hker a z₀ z₀' ha2 hz₀ hz₀'
    have hsq : ∀ z : R, z ^ 2 + a * z = 1 → (z ^ 2) ^ 2 - a ^ 2 * z ^ 2 = 1 := fun z hz => by
      rw [char2_sub_eq_add_w12]
      have h := congrArg (· ^ 2) hz
      rw [char2_add_sq_w12, mul_pow, one_pow] at h
      exact h
    have hdiff_ker : (z₀' ^ 2 - z₀ ^ 2) ^ 2 - a ^ 2 * (z₀' ^ 2 - z₀ ^ 2) = 0 := by
      rw [sub_pow_char]
      calc (z₀' ^ 2) ^ 2 - (z₀ ^ 2) ^ 2 - a ^ 2 * (z₀' ^ 2 - z₀ ^ 2)
          = ((z₀' ^ 2) ^ 2 - a ^ 2 * z₀' ^ 2) - ((z₀ ^ 2) ^ 2 - a ^ 2 * z₀ ^ 2) := by ring
        _ = 1 - 1 := by rw [hsq z₀' hz₀', hsq z₀ hz₀]
        _ = 0 := sub_self 1
    obtain ⟨q, hq⟩ := hker ha2 (z₀' ^ 2 - z₀ ^ 2) hdiff_ker
    have hmul0 : a ^ 2 * (z₀' ^ 2 - z₀ ^ 2) = 0 := by
      rw [hq, ← mul_assoc, ← sq, ha2.2.1, zero_mul]
    exact sub_eq_zero.mp (by rw [← mul_sub]; exact hmul0)
  refine ⟨hgen (R1Quot 2) (fun hb z hz => (asOp_ker_eq_dvd_R1 2 hb z).mp (by simpa using hz)),
          hgen (RCrit 2) (fun hb z hz => (asOp_ker_eq_dvd_RCrit 2 hb z).mp (by simpa using hz))⟩

/-- **HEADLINE THEOREM 4D-VI (Exact Reflection of `W_2` Carry Cancellation & `I_{3/4}`-Invariant `D_4` Along `psiUltra 2`):**
For EVERY `a, z₀ ∈ R1Quot 2` with `v(a) = 1/4` (`HasLeadingVal 2 (1/4) _ a`) and `z₀ ^ 2 + a * z₀ = 1`:
1. `(∃ z₁ : RCritUltra 2, z₁^2 + (psiUltra 2 a)^2 * z₁ = psiUltra 2 a * (psiUltra 2 z₀)^3 + psiUltra 2 a * psiUltra 2 z₀) ↔ (∃ z₁ : R1Quot 2, z₁^2 + a^2 * z₁ = a * z₀^3 + a * z₀)`;
2. `(∃ y : RCritUltra 2, y^2 + psiUltra 2 a * y = psiUltra 2 a * psiUltra 2 z₀) ↔ (∃ y : R1Quot 2, y^2 + a * y = a * z₀)`! -/
theorem psiUltra2_W2_cancel_and_D4_iff {a z₀ : R1Quot 2}
    (ha : HasLeadingVal 2 (1 / 4) (by norm_num) a) (hz₀ : z₀ ^ 2 + a * z₀ = 1) :
    ((∃ z₁ : RCritUltra 2,
        z₁ ^ 2 + (psiUltra 2 a) ^ 2 * z₁ =
          psiUltra 2 a * (psiUltra 2 z₀) ^ 3 + psiUltra 2 a * psiUltra 2 z₀) ↔
     (∃ z₁ : R1Quot 2, z₁ ^ 2 + a ^ 2 * z₁ = a * z₀ ^ 3 + a * z₀)) ∧
    ((∃ y : RCritUltra 2, y ^ 2 + psiUltra 2 a * y = psiUltra 2 a * psiUltra 2 z₀) ↔
     (∃ y : R1Quot 2, y ^ 2 + a * y = a * z₀)) := by
  have _ : CharP (R1Quot 2) 2 := R1Quot_charP 2
  have _ : CharP (RCritUltra 2) 2 := charP_of_inj_w12 (psiUltra 2) (psiUltra_injective 2)
  have hz₀_u : (psiUltra 2 z₀) ^ 2 + psiUltra 2 a * psiUltra 2 z₀ = 1 := by
    rw [← map_pow, ← map_mul, ← map_add, hz₀, map_one]
  have ha2_inv : IsInvPElem 2 (R1Quot 2) (a ^ 2) := (isInvPElem2_sq_iff_quarter a).mpr ha
  have hinv := (char2_W2_carry_cancel_iff_step2_alive hz₀).2.1
  have hb1_inv : IsInvPElem 2 (R1Quot 2) (a ^ 2 * (z₀ + a) ^ 2) :=
    isInvPElem_mul_unit_w12 ha2_inv (by rw [← mul_pow, mul_comm, hinv, one_pow])
  have ha_sub : IsSubCritElem 2 (R1Quot 2) a := isSubCritElem2_of_isInvPElem_sq ha2_inv
  refine ⟨?_, ?_⟩
  · rw [(char2_W2_carry_cancel_iff_step2_alive hz₀_u).2.2,
        (char2_W2_carry_cancel_iff_step2_alive hz₀).2.2]
    have h1 := psiUltra_inH_iff 2 hb1_inv 1
    rw [map_mul, map_pow, map_pow, map_add, map_one] at h1
    simpa only [InHR1, show (2 : ℕ) - 1 = 1 from rfl, pow_one, char2_sub_eq_add_w12] using h1
  · have h2 := psiUltra_arbVal_AS_iff 2 ha_sub (a * z₀)
    rw [map_mul] at h2
    simpa only [InHR1, show (2 : ℕ) - 1 = 1 from rfl, pow_one, char2_sub_eq_add_w12] using h2

/-- **HEADLINE THEOREM 4D-VII (Bidirectional Existential Transfer of `W_2` Carry Cancellation & `I_{3/4}`-Invariant `D_4` Between `RCrit 2` and `R1Quot 2`):**
1. Pinned (`(a, z₀)`) AND unpinned (`a` with `IsInvPElem 2 (a^2)`) positive AND negated `W_2` carry cancellation
   transfer bidirectionally between `RCrit 2` and `R1Quot 2`!
2. Pinned (`(a, z₀)`) positive AND negated `I_{3/4}`-invariant `D_4` (`y^2 + a*y = a*z₀`), plus unpinned positive
   `D4InvTowerSplit`, transfer bidirectionally between `RCrit 2` and `R1Quot 2`! -/
theorem RCrit2_equiv_R1_W2_cancel_and_D4_transfer {m : ℕ}
    (fa fz₀ : MvPolynomial (Fin m) ℤ) (side : LWildExtQF 2 m) :
    ((∃ v : Fin m → RCrit 2, side.eval (RCrit 2) v ∧
        IsInvPElem 2 (RCrit 2) ((MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fa) ^ 2) ∧
        (MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fz₀) ^ 2 +
          MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fa *
            MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fz₀ = 1 ∧
        W2CarryCancelSplit (RCrit 2) (MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fa)) ↔
     (∃ v : Fin m → R1Quot 2, side.eval (R1Quot 2) v ∧
        IsInvPElem 2 (R1Quot 2) ((MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fa) ^ 2) ∧
        (MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fz₀) ^ 2 +
          MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fa *
            MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fz₀ = 1 ∧
        W2CarryCancelSplit (R1Quot 2) (MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fa))) ∧
    ((∃ v : Fin m → RCrit 2, side.eval (RCrit 2) v ∧
        IsInvPElem 2 (RCrit 2) ((MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fa) ^ 2) ∧
        (MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fz₀) ^ 2 +
          MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fa *
            MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fz₀ = 1 ∧
        ¬ W2CarryCancelSplit (RCrit 2) (MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fa)) ↔
     (∃ v : Fin m → R1Quot 2, side.eval (R1Quot 2) v ∧
        IsInvPElem 2 (R1Quot 2) ((MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fa) ^ 2) ∧
        (MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fz₀) ^ 2 +
          MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fa *
            MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fz₀ = 1 ∧
        ¬ W2CarryCancelSplit (R1Quot 2) (MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fa))) ∧
    ((∃ v : Fin m → RCrit 2, side.eval (RCrit 2) v ∧
        IsInvPElem 2 (RCrit 2) ((MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fa) ^ 2) ∧
        (MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fz₀) ^ 2 +
          MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fa *
            MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fz₀ = 1 ∧
        ∃ y : RCrit 2, y ^ 2 + MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fa * y =
          MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fa *
            MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fz₀) ↔
     (∃ v : Fin m → R1Quot 2, side.eval (R1Quot 2) v ∧
        IsInvPElem 2 (R1Quot 2) ((MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fa) ^ 2) ∧
        (MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fz₀) ^ 2 +
          MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fa *
            MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fz₀ = 1 ∧
        ∃ y : R1Quot 2, y ^ 2 + MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fa * y =
          MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fa *
            MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fz₀)) ∧
    ((∃ v : Fin m → RCrit 2, side.eval (RCrit 2) v ∧
        IsInvPElem 2 (RCrit 2) ((MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fa) ^ 2) ∧
        (MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fz₀) ^ 2 +
          MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fa *
            MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fz₀ = 1 ∧
        ¬ ∃ y : RCrit 2, y ^ 2 + MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fa * y =
          MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fa *
            MvPolynomial.eval₂ (Int.castRingHom (RCrit 2)) v fz₀) ↔
     (∃ v : Fin m → R1Quot 2, side.eval (R1Quot 2) v ∧
        IsInvPElem 2 (R1Quot 2) ((MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fa) ^ 2) ∧
        (MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fz₀) ^ 2 +
          MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fa *
            MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fz₀ = 1 ∧
        ¬ ∃ y : R1Quot 2, y ^ 2 + MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fa * y =
          MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fa *
            MvPolynomial.eval₂ (Int.castRingHom (R1Quot 2)) v fz₀)) := by
  have _ : CharP (R1Quot 2) 2 := R1Quot_charP 2
  have _ : CharP (RCrit 2) 2 := charP_of_inj_w12 (toRCrit 2 0) (toRCrit_injective 2 0)
  let base : LWildExtQF 2 m :=
    .and side (.and (.inH (fa ^ 2) 0) (.eq (fz₀ ^ 2 + fa * fz₀) 1))
  let fb1 : MvPolynomial (Fin m) ℤ := fa ^ 2 * (fz₀ + fa) ^ 2
  have hbase_iff : ∀ (R : Type) [CommRing R] (v : Fin m → R),
      base.eval R v ↔
        (side.eval R v ∧
          IsInvPElem 2 R ((MvPolynomial.eval₂ (Int.castRingHom R) v fa) ^ 2) ∧
          (MvPolynomial.eval₂ (Int.castRingHom R) v fz₀) ^ 2 +
            MvPolynomial.eval₂ (Int.castRingHom R) v fa *
              MvPolynomial.eval₂ (Int.castRingHom R) v fz₀ = 1) := by
    intro R _ v
    simp only [base, LWildExtQF.eval, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_pow, MvPolynomial.eval₂_zero, MvPolynomial.eval₂_one]
    constructor
    · rintro ⟨hs, ⟨hinv, _⟩, hz0⟩; exact ⟨hs, hinv, hz0⟩
    · rintro ⟨hs, hinv, hz0⟩; exact ⟨hs, ⟨hinv, ⟨0, by simp⟩⟩, hz0⟩
  have hW2_eval : ∀ (R : Type) [CommRing R] [CharP R 2]
      (hindep : ∀ (a z₀ z₀' : R), IsInvPElem 2 R (a ^ 2) →
        z₀ ^ 2 + a * z₀ = 1 → z₀' ^ 2 + a * z₀' = 1 → a ^ 2 * z₀' ^ 2 = a ^ 2 * z₀ ^ 2)
      (v : Fin m → R),
      (base.eval R v ∧ (LWildExtQF.inH fb1 1 : LWildExtQF 2 m).eval R v) ↔
      (side.eval R v ∧
        IsInvPElem 2 R ((MvPolynomial.eval₂ (Int.castRingHom R) v fa) ^ 2) ∧
        (MvPolynomial.eval₂ (Int.castRingHom R) v fz₀) ^ 2 +
          MvPolynomial.eval₂ (Int.castRingHom R) v fa *
            MvPolynomial.eval₂ (Int.castRingHom R) v fz₀ = 1 ∧
        W2CarryCancelSplit R (MvPolynomial.eval₂ (Int.castRingHom R) v fa)) := by
    intro R _ _ hindep v
    rw [hbase_iff]
    simp only [LWildExtQF.eval, fb1, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow,
      MvPolynomial.eval₂_add, MvPolynomial.eval₂_one, show (2 : ℕ) - 1 = 1 from rfl,
      pow_one, char2_sub_eq_add_w12]
    set a := MvPolynomial.eval₂ (Int.castRingHom R) v fa
    set z₀ := MvPolynomial.eval₂ (Int.castRingHom R) v fz₀
    constructor
    · rintro ⟨⟨hs, ha2, hz₀⟩, ⟨_, hv⟩⟩
      obtain ⟨z₁, hz₁⟩ := (char2_W2_carry_cancel_iff_step2_alive hz₀).2.2.mpr hv
      exact ⟨hs, ha2, hz₀, ⟨z₀, z₁, hz₀, hz₁⟩⟩
    · rintro ⟨hs, ha2, hz₀, ⟨z₀', z₁, hz₀', hz₁⟩⟩
      have heq_rhs : a * z₀' ^ 3 + a * z₀' = a * z₀ ^ 3 + a * z₀ := by
        rw [(char2_W2_carry_cancel_iff_step2_alive hz₀').1,
            (char2_W2_carry_cancel_iff_step2_alive hz₀).1,
            hindep a z₀ z₀' ha2 hz₀ hz₀']
      rw [heq_rhs] at hz₁
      have hinv := (char2_W2_carry_cancel_iff_step2_alive hz₀).2.1
      have hb1_inv : IsInvPElem 2 R (a ^ 2 * (z₀ + a) ^ 2) :=
        isInvPElem_mul_unit_w12 ha2 (by rw [← mul_pow, mul_comm, hinv, one_pow])
      exact ⟨⟨hs, ha2, hz₀⟩, ⟨hb1_inv, (char2_W2_carry_cancel_iff_step2_alive hz₀).2.2.mp ⟨z₁, hz₁⟩⟩⟩
  have hW2_eval_neg : ∀ (R : Type) [CommRing R] [CharP R 2]
      (hindep : ∀ (a z₀ z₀' : R), IsInvPElem 2 R (a ^ 2) →
        z₀ ^ 2 + a * z₀ = 1 → z₀' ^ 2 + a * z₀' = 1 → a ^ 2 * z₀' ^ 2 = a ^ 2 * z₀ ^ 2)
      (v : Fin m → R),
      (base.eval R v ∧ ¬ (LWildExtQF.inH fb1 1 : LWildExtQF 2 m).eval R v) ↔
      (side.eval R v ∧
        IsInvPElem 2 R ((MvPolynomial.eval₂ (Int.castRingHom R) v fa) ^ 2) ∧
        (MvPolynomial.eval₂ (Int.castRingHom R) v fz₀) ^ 2 +
          MvPolynomial.eval₂ (Int.castRingHom R) v fa *
            MvPolynomial.eval₂ (Int.castRingHom R) v fz₀ = 1 ∧
        ¬ W2CarryCancelSplit R (MvPolynomial.eval₂ (Int.castRingHom R) v fa)) := by
    intro R _ _ hindep v
    have hpos := hW2_eval R hindep v
    rw [hbase_iff]
    constructor
    · rintro ⟨⟨hs, ha2, hz₀⟩, hnot⟩
      exact ⟨hs, ha2, hz₀, fun hW => hnot (hpos.mpr ⟨hs, ha2, hz₀, hW⟩).2⟩
    · rintro ⟨hs, ha2, hz₀, hnot⟩
      exact ⟨⟨hs, ha2, hz₀⟩, fun hI => hnot (hpos.mp ⟨(hbase_iff R v).mpr ⟨hs, ha2, hz₀⟩, hI⟩).2.2.2⟩
  have hD4_pos := (RCrit_equiv_R1_Sigma1_Pi1_LWildExt 2 (.and base (.arbAS fa (fa * fz₀)))).1
  have hD4_neg := (RCrit_equiv_R1_Sigma1_Pi1_LWildExt 2 (.and base (.not (.arbAS fa (fa * fz₀))))).1
  have hW2_pos := (RCrit_equiv_R1_Sigma1_Pi1_LWildExt 2 (.and base (.inH fb1 1))).1
  have hW2_neg := (RCrit_equiv_R1_Sigma1_Pi1_LWildExt 2 (.and base (.not (.inH fb1 1)))).1
  have hD4_eval : ∀ (R : Type) [CommRing R] [CharP R 2] (v : Fin m → R),
      ((LWildExtQF.and base (.arbAS fa (fa * fz₀)) : LWildExtQF 2 m).eval R v) ↔
      (side.eval R v ∧
        IsInvPElem 2 R ((MvPolynomial.eval₂ (Int.castRingHom R) v fa) ^ 2) ∧
        (MvPolynomial.eval₂ (Int.castRingHom R) v fz₀) ^ 2 +
          MvPolynomial.eval₂ (Int.castRingHom R) v fa *
            MvPolynomial.eval₂ (Int.castRingHom R) v fz₀ = 1 ∧
        ∃ y : R, y ^ 2 + MvPolynomial.eval₂ (Int.castRingHom R) v fa * y =
          MvPolynomial.eval₂ (Int.castRingHom R) v fa *
            MvPolynomial.eval₂ (Int.castRingHom R) v fz₀) := by
    intro R _ _ v
    simp only [LWildExtQF.eval, hbase_iff, MvPolynomial.eval₂_mul, show (2 : ℕ) - 1 = 1 from rfl,
      pow_one, char2_sub_eq_add_w12]
    constructor
    · rintro ⟨⟨hs, ha2, hz₀⟩, ⟨_, hy⟩⟩; exact ⟨hs, ha2, hz₀, hy⟩
    · rintro ⟨hs, ha2, hz₀, hy⟩; exact ⟨⟨hs, ha2, hz₀⟩, ⟨isSubCritElem2_of_isInvPElem_sq ha2, hy⟩⟩
  have hD4_eval_neg : ∀ (R : Type) [CommRing R] [CharP R 2] (v : Fin m → R),
      ((LWildExtQF.and base (.not (.arbAS fa (fa * fz₀))) : LWildExtQF 2 m).eval R v) ↔
      (side.eval R v ∧
        IsInvPElem 2 R ((MvPolynomial.eval₂ (Int.castRingHom R) v fa) ^ 2) ∧
        (MvPolynomial.eval₂ (Int.castRingHom R) v fz₀) ^ 2 +
          MvPolynomial.eval₂ (Int.castRingHom R) v fa *
            MvPolynomial.eval₂ (Int.castRingHom R) v fz₀ = 1 ∧
        ¬ ∃ y : R, y ^ 2 + MvPolynomial.eval₂ (Int.castRingHom R) v fa * y =
          MvPolynomial.eval₂ (Int.castRingHom R) v fa *
            MvPolynomial.eval₂ (Int.castRingHom R) v fz₀) := by
    intro R _ _ v
    simp only [LWildExtQF.eval, hbase_iff, MvPolynomial.eval₂_mul, show (2 : ℕ) - 1 = 1 from rfl,
      pow_one, char2_sub_eq_add_w12]
    constructor
    · rintro ⟨⟨hs, ha2, hz₀⟩, hnot⟩
      exact ⟨hs, ha2, hz₀, fun hy => hnot ⟨isSubCritElem2_of_isInvPElem_sq ha2, hy⟩⟩
    · rintro ⟨hs, ha2, hz₀, hnot⟩
      exact ⟨⟨hs, ha2, hz₀⟩, fun ⟨_, hy⟩ => hnot hy⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨v, hv⟩
      obtain ⟨v', hv'⟩ := hW2_pos.mp ⟨v, (hW2_eval (RCrit 2) char2_W2_cancel_z0_indep_R1_and_RCrit.2 v).mpr hv⟩
      exact ⟨v', (hW2_eval (R1Quot 2) char2_W2_cancel_z0_indep_R1_and_RCrit.1 v').mp hv'⟩
    · rintro ⟨v, hv⟩
      obtain ⟨v', hv'⟩ := hW2_pos.mpr ⟨v, (hW2_eval (R1Quot 2) char2_W2_cancel_z0_indep_R1_and_RCrit.1 v).mpr hv⟩
      exact ⟨v', (hW2_eval (RCrit 2) char2_W2_cancel_z0_indep_R1_and_RCrit.2 v').mp hv'⟩
  · constructor
    · rintro ⟨v, hv⟩
      obtain ⟨v', hv'⟩ := hW2_neg.mp ⟨v, (hW2_eval_neg (RCrit 2) char2_W2_cancel_z0_indep_R1_and_RCrit.2 v).mpr hv⟩
      exact ⟨v', (hW2_eval_neg (R1Quot 2) char2_W2_cancel_z0_indep_R1_and_RCrit.1 v').mp hv'⟩
    · rintro ⟨v, hv⟩
      obtain ⟨v', hv'⟩ := hW2_neg.mpr ⟨v, (hW2_eval_neg (R1Quot 2) char2_W2_cancel_z0_indep_R1_and_RCrit.1 v).mpr hv⟩
      exact ⟨v', (hW2_eval_neg (RCrit 2) char2_W2_cancel_z0_indep_R1_and_RCrit.2 v').mp hv'⟩
  · constructor
    · rintro ⟨v, hv⟩
      obtain ⟨v', hv'⟩ := hD4_pos.mp ⟨v, (hD4_eval (RCrit 2) v).mpr hv⟩
      exact ⟨v', (hD4_eval (R1Quot 2) v').mp hv'⟩
    · rintro ⟨v, hv⟩
      obtain ⟨v', hv'⟩ := hD4_pos.mpr ⟨v, (hD4_eval (R1Quot 2) v).mpr hv⟩
      exact ⟨v', (hD4_eval (RCrit 2) v').mp hv'⟩
  · constructor
    · rintro ⟨v, hv⟩
      obtain ⟨v', hv'⟩ := hD4_neg.mp ⟨v, (hD4_eval_neg (RCrit 2) v).mpr hv⟩
      exact ⟨v', (hD4_eval_neg (R1Quot 2) v').mp hv'⟩
    · rintro ⟨v, hv⟩
      obtain ⟨v', hv'⟩ := hD4_neg.mpr ⟨v, (hD4_eval_neg (R1Quot 2) v).mpr hv⟩
      exact ⟨v', (hD4_eval_neg (RCrit 2) v').mp hv'⟩

end UnifiedPsiAndNonlinearTransfer

end MVLean.Research.LaurentDecidability.W12RCritSurgicalPsi
