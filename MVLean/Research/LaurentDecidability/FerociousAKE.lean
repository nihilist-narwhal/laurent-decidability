import MVLean.Research.LaurentDecidability.PerfectoidCoarsening
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.HahnSeries.Valuation
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.SplittingField.Construction

/-!
# Ferocious Coarsening, Cartier Orthogonality, REL Obstruction, and Hahn Truncation Invariance

This module formalizes the unconditional algebraic and valuation-theoretic core of Frontier P2
(Wave 3) on the positive/negative decidability frontier for $\mathbb{F}_p((t))$ vs.
$\mathbb{F}_p(t)^h$, building on `PerfectoidCoarsening.lean`:

1. **Section 1 — Coarsening Parity Theorem for $(N, w)$ and $(H^*, w)$:**
   For any equicharacteristic-$p$ Henselian valued field $(M, v)$ with maximal uniformizer
   $t$ ($v(t)$ maximal strictly below $1$), prime residue field $\mathbb{F}_p$, $\mathbb{Z}$-group
   value group, and $\aleph_1$-saturation digit-realization axiom (satisfied simultaneously by
   every nonstandard $N \succ \mathbb{F}_p((t))$ and every $\aleph_1$-saturated
   $H^* \succ \mathbb{F}_p(t)^h$):
   - $\Delta_t = \langle v(t) \rangle$ is multiplicatively convex (`zpowers_uniformizer_convex`);
   - the coarsened valuation $w = v / \Delta_t$ is Henselian (`henselianLocalRing_stdCoarsen`)
     with completely divisible value group (`coarseGroup_divisible_stdCoarsen`), valuation ring
     $\mathcal{O}_w = \mathcal{O}_v[1/t]$ (`mem_stdCoarsen_valRing_iff`), and maximal ideal
     $\mathfrak{m}_w = \bigcap_{m \ge 1} t^m \mathcal{O}_v$ (`mem_stdCoarsen_maxIdeal_iff`);
   - the coarsened residue ring $\mathcal{O}_v / (\mathfrak{m}_w \cap \mathcal{O}_v)$ is
     canonically ring-isomorphic to $\mathbb{F}_p[[t]]$
     (`stdCoarsenValRingModMaxEquivPowerSeries`) and the coarsened residue field $k_w$ is
     canonically ring-isomorphic to $\mathbb{F}_p((t))$
     (`stdCoarsenResFieldEquivLaurentSeries`), sending $\mathrm{res}_w(t) \mapsto t$.

2. **Section 2 — Cartier $\lambda$-Orthogonality, Coarse Compatibility & Coefficient Fields:**
   - Exact ultrametric orthogonality of the Cartier expansion $x = \sum_{j=0}^{p-1} c_j^p t^j$
     (`val_cartier_orthogonality_le`, `val_cartier_eq_exists_max`, `cartier_unique`);
   - Preservation of $\mathcal{O}_v$, $\mathcal{O}_w$, $\mathfrak{m}_w$, and commutation with
     $\mathrm{res}_w$ (`cartier_mem_valRing_iff`, `cartier_mem_stdCoarsen_valRing_iff`,
     `cartier_mem_stdCoarsen_maxIdeal_iff`, `resMap_cartier_compat`);
   - Every coefficient subfield $K_0 \subseteq \mathcal{O}_w$ mapping onto $k_w$ is automatically
     relatively algebraically closed in $M$ (`relAlgClosed_coeffField_of_resMap_surj`).

3. **Section 3 — General Degree-$p$ Ferocious Polynomials & Exact Derivative Non-Cancellation:**
   - Irreducibility of $X^p - c$ when $c \notin k^p$ (`irreducible_X_pow_prime_sub_C`) and of
     every monic degree-$p$ polynomial over $\mathcal{O}_w$ reducing to $X^p - \bar{c}$
     (`ferocious_poly_irreducible`, via a direct valuation Gauss lemma with no UFD hypothesis);
   - Invariance of $\mathfrak{m}_w$-coefficients under $\mathcal{O}_w$-shifts
     (`ferocious_shift_preserves_maxIdeal`);
   - **Exact Derivative Non-Cancellation Theorem (`ferocious_poly_deriv_noncancellation`)**:
     after a $\lambda_0$-shift so $v(c) \notin v(K)^p$, all $p-1$ derivative terms
     $j a_j \theta^{j-1}$ lie in pairwise distinct cosets of $\Gamma_K$, giving zero cancellation:
     $v_E(f'(\theta)) = \max_{1 \le j < p} v(a_j) v_E(\theta)^{j-1}$ and
     $w_E(f'(\theta)) = \max_{1 \le j < p} w(a_j) < 1$ (`ferocious_poly_coarse_deriv_lt_one`).

4. **Section 4 — Explicit REL Obstruction Witness & $\forall\exists$ Separator Barrier:**
   - Concrete witness in $\mathbb{F}_p((t))$ (`rel_obstruction_frob_as_pair`):
     $a_1 = (t^{-p} - t^{-1})^{p^n} \in \wp(\mathbb{F}_p((t)))$ vs.
     $a_2 = t^{-p^{n+1}} \notin \wp(\mathbb{F}_p((t)))$ have identical $p^k$-th root orders for
     all $0 \le k \le n$ and ratio $r_{1,k}/r_{2,k} = 1 - t^{(p-1)p^{n-k}}$;
   - Henselian Artin–Schreier ball invariance (`henselian_artin_schreier_ball_invariance`) and
     the $\forall\exists$ existential-closure / open-failure separator barriers
     (`forall_exists_transfer_of_ec`, `no_open_failure_separator_of_dense`).

5. **Section 5 — Hahn Extension Truncation-Ring Invariance ($R_1(L((s^G))) \cong R_1(L)$):**
   Resolves Mariana Vicaría's Point 1 (`L^{eq}` vs. `R_1^{eq}`): for any valued field $(L, v)$
   with $0 < v(t) \le 1$ and any linearly ordered abelian group $G$, the Hahn series field
   $L((s^G))$ with composite lexicographic valuation $v^*$ satisfies
   $\mathcal{O}_{v^*} / t \mathcal{O}_{v^*} \simeq_{+*} \mathcal{O}_v / t \mathcal{O}_v$
   (`hahnExtension_truncation_ring_equiv`) while $G$ contributes arbitrarily many new coarse
   value-group classes (`hahnCompVal_single_lt_C`).
-/

namespace MVLean.Research.LaurentDecidability.FerociousAKE

open MVLean.Algebra.ValuedFields
open MVLean.Research.LaurentDecidability.PerfectoidCoarsening
open Polynomial

universe u v w

/-! ## Section 1: Coarsening Parity Theorem for $(N, w)$ and $(H^*, w)$ -/

section CoarseningParity

variable {K : Type u} [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]

private lemma pow_lt_one_of_lt_one_grp {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]
    {g : G} (hg : g < 1) : ∀ {k : ℕ}, k ≠ 0 → g ^ k < 1 := by
  intro k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  clear hk
  induction j with
  | zero => simpa using hg
  | succ j ih =>
    rw [pow_succ]
    calc g ^ (j + 1) * g < 1 * g := mul_lt_mul_left ih g
      _ = g := one_mul g
      _ < 1 := hg

private lemma zpow_le_zpow_of_lt_one {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]
    {g : G} (hg : g < 1) {m n : ℤ} (h : n ≤ m) : g ^ m ≤ g ^ n := by
  have hd : 0 ≤ m - n := sub_nonneg.mpr h
  lift (m - n) to ℕ using hd with k hk
  have hmul : g ^ m * (g ^ n)⁻¹ ≤ 1 := by
    rw [← zpow_neg, ← zpow_add, ← sub_eq_add_neg, ← hk, zpow_natCast]
    exact pow_le_one' hg.le k
  have := mul_le_mul_left hmul (g ^ n)
  simpa [mul_assoc] using this

private lemma zpow_lt_zpow_of_lt_one {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]
    {g : G} (hg : g < 1) {m n : ℤ} (h : n < m) : g ^ m < g ^ n := by
  have hle : g ^ m ≤ g ^ n := zpow_le_zpow_of_lt_one hg h.le
  refine lt_of_le_of_ne hle fun heq => ?_
  have h1 : g ^ (m - n) = 1 := by
    rw [zpow_sub, heq, mul_inv_cancel]
  have hd : 0 < m - n := sub_pos.mpr h
  lift (m - n) to ℕ using hd.le with k hk
  have hk0 : k ≠ 0 := by omega
  rw [zpow_natCast] at h1
  exact (pow_lt_one_of_lt_one_grp hg hk0).ne h1

private lemma zpow_le_zpow_iff_of_lt_one {G : Type*} [CommGroup G] [LinearOrder G]
    [IsOrderedMonoid G] {g : G} (hg : g < 1) {m n : ℤ} :
    g ^ m ≤ g ^ n ↔ n ≤ m := by
  constructor
  · intro hle
    by_contra hlt
    push Not at hlt
    exact not_lt_of_ge hle (zpow_lt_zpow_of_lt_one hg hlt)
  · exact zpow_le_zpow_of_lt_one hg

private lemma mem_zpowers_of_pow_le_le_one {G : Type*} [CommGroup G] [LinearOrder G]
    [IsOrderedMonoid G] {g : G}
    (hmax : ∀ γ : G, γ < 1 → γ ≤ g) :
    ∀ (d : ℕ) (c : G), g ^ d ≤ c → c ≤ 1 → c ∈ Subgroup.zpowers g := by
  intro d
  induction d with
  | zero =>
    intro c hlo hhi
    simp only [pow_zero] at hlo
    have hc : c = 1 := le_antisymm hhi hlo
    subst hc
    exact (Subgroup.zpowers g).one_mem
  | succ d ih =>
    intro c hlo hhi
    rcases eq_or_lt_of_le hhi with rfl | hlt
    · exact (Subgroup.zpowers g).one_mem
    · have hcg : c ≤ g := hmax c hlt
      have hlo' : g ^ d ≤ c * g⁻¹ := by
        have h1 : g ^ (d + 1) * g⁻¹ ≤ c * g⁻¹ := mul_le_mul_left hlo g⁻¹
        rwa [pow_succ, mul_assoc, mul_inv_cancel, mul_one] at h1
      have hhi' : c * g⁻¹ ≤ 1 := by
        have h1 : c * g⁻¹ ≤ g * g⁻¹ := mul_le_mul_left hcg g⁻¹
        rwa [mul_inv_cancel] at h1
      have hmem : c * g⁻¹ ∈ Subgroup.zpowers g := ih (c * g⁻¹) hlo' hhi'
      have hmul : (c * g⁻¹) * g ∈ Subgroup.zpowers g :=
        (Subgroup.zpowers g).mul_mem hmem (Subgroup.mem_zpowers g)
      simpa [mul_assoc] using hmul

/-- **Convexity of $\Delta_t = \langle v(t) \rangle$:**
Whenever `g : ValGroup Γ₀` is maximal strictly below `1` (the exact value-group property of the
uniformizer $t$ in both $N \succ \mathbb{F}_p((t))$ and $H^* \succ \mathbb{F}_p(t)^h$), its cyclic
subgroup `Subgroup.zpowers g` is multiplicatively convex. -/
theorem zpowers_uniformizer_convex {g : ValGroup Γ₀} (hg : g < 1)
    (hmax : ∀ γ : ValGroup Γ₀, γ < 1 → γ ≤ g) :
    IsMulConvex (Subgroup.zpowers g) := by
  intro a c b ha hb hac hcb
  rcases Subgroup.mem_zpowers_iff.mp ha with ⟨m, rfl⟩
  rcases Subgroup.mem_zpowers_iff.mp hb with ⟨n, rfl⟩
  have hmn : n ≤ m := (zpow_le_zpow_iff_of_lt_one hg).mp (hac.trans hcb)
  have hd_nonneg : 0 ≤ m - n := sub_nonneg.mpr hmn
  lift (m - n) to ℕ using hd_nonneg with d hd
  have hlo' : g ^ d ≤ c * g ^ (-n) := by
    have h1 : g ^ m * g ^ (-n) ≤ c * g ^ (-n) := mul_le_mul_left hac (g ^ (-n))
    rw [← zpow_add, ← sub_eq_add_neg, ← hd, zpow_natCast] at h1
    exact h1
  have hhi' : c * g ^ (-n) ≤ 1 := by
    have h1 : c * g ^ (-n) ≤ g ^ n * g ^ (-n) := mul_le_mul_left hcb (g ^ (-n))
    rwa [← zpow_add, add_neg_cancel, zpow_zero] at h1
  have hmem : c * g ^ (-n) ∈ Subgroup.zpowers g :=
    mem_zpowers_of_pow_le_le_one hmax d (c * g ^ (-n)) hlo' hhi'
  have hmul : (c * g ^ (-n)) * g ^ n ∈ Subgroup.zpowers g :=
    (Subgroup.zpowers g).mul_mem hmem (Subgroup.zpow_mem _ (Subgroup.mem_zpowers g) n)
  simpa [mul_assoc, ← zpow_add] using hmul

/-- The canonical standard coarsening `w = v / ⟨v(t)⟩` of a valued field `(K, v)` along a maximal
uniformizer `t`. Applies identically to both `N ≻ F_p((t))` and `H* ≻ F_p(t)^h`. -/
noncomputable def stdCoarsen (v : Valuation K Γ₀) {t : K} (ht_ne : v t ≠ 0)
    (ht_lt : Units.mk0 (v t) ht_ne < 1)
    (hγ_max : ∀ γ : ValGroup Γ₀, γ < 1 → γ ≤ Units.mk0 (v t) ht_ne) :
    Valuation K (WithZero (CoarseGroup (Subgroup.zpowers (Units.mk0 (v t) ht_ne))
      (zpowers_uniformizer_convex ht_lt hγ_max))) :=
  coarsenValuation (Subgroup.zpowers (Units.mk0 (v t) ht_ne)) v
    (zpowers_uniformizer_convex ht_lt hγ_max)

theorem stdCoarsen_uniformizer_eq_one (v : Valuation K Γ₀) {t : K} (ht_ne : v t ≠ 0)
    (ht_lt : Units.mk0 (v t) ht_ne < 1)
    (hγ_max : ∀ γ : ValGroup Γ₀, γ < 1 → γ ≤ Units.mk0 (v t) ht_ne) :
    stdCoarsen v ht_ne ht_lt hγ_max t = 1 := by
  rw [stdCoarsen, coarsenValuation_eq_one_iff]
  exact ⟨ht_ne, Subgroup.mem_zpowers _⟩

theorem henselianLocalRing_stdCoarsen (v : Valuation K Γ₀) [HenselianLocalRing (ValRing v)]
    {t : K} (ht_ne : v t ≠ 0) (ht_lt : Units.mk0 (v t) ht_ne < 1)
    (hγ_max : ∀ γ : ValGroup Γ₀, γ < 1 → γ ≤ Units.mk0 (v t) ht_ne) :
    HenselianLocalRing (ValRing (stdCoarsen v ht_ne ht_lt hγ_max)) := by
  refine henselianLocalRing_coarsenValuation _ v (zpowers_uniformizer_convex ht_lt hγ_max) ?_
  intro d hd hd_le
  rcases Subgroup.mem_zpowers_iff.mp hd with ⟨k, rfl⟩
  have hk_nonneg : 0 ≤ k := by
    have h1 : (Units.mk0 (v t) ht_ne) ^ k ≤ (Units.mk0 (v t) ht_ne) ^ (0 : ℤ) := by
      simpa using hd_le
    exact (zpow_le_zpow_iff_of_lt_one ht_lt).mp h1
  lift k to ℕ using hk_nonneg with m
  refine ⟨t ^ m, ?_⟩
  rw [Valuation.map_pow, zpow_natCast]
  rfl

theorem coarseGroup_divisible_stdCoarsen {t : K} {v : Valuation K Γ₀} (ht_ne : v t ≠ 0)
    (ht_lt : Units.mk0 (v t) ht_ne < 1)
    (hγ_max : ∀ γ : ValGroup Γ₀, γ < 1 → γ ≤ Units.mk0 (v t) ht_ne)
    (n : ℕ)
    (hz : ∀ x : ValGroup Γ₀, ∃ r : ℤ, ∃ y : ValGroup Γ₀, x = (Units.mk0 (v t) ht_ne) ^ r * y ^ n) :
    ∀ q : CoarseGroup (Subgroup.zpowers (Units.mk0 (v t) ht_ne))
      (zpowers_uniformizer_convex ht_lt hγ_max),
    ∃ u, u ^ n = q :=
  coarseGroup_divisible_of_zGroup_step (Subgroup.zpowers (Units.mk0 (v t) ht_ne))
    (zpowers_uniformizer_convex ht_lt hγ_max)
    (Units.mk0 (v t) ht_ne) (Subgroup.mem_zpowers _) n hz

/-- **Coarsened Valuation Ring = Localization at `t`:**
`x ∈ ValRing w ↔ ∃ m : ℕ, v (t ^ m * x) ≤ 1` ($\mathcal{O}_w = \mathcal{O}_v[1/t]$). -/
theorem mem_stdCoarsen_valRing_iff (v : Valuation K Γ₀) {t : K} (ht_ne : v t ≠ 0)
    (ht_lt : Units.mk0 (v t) ht_ne < 1)
    (hγ_max : ∀ γ : ValGroup Γ₀, γ < 1 → γ ≤ Units.mk0 (v t) ht_ne) (x : K) :
    x ∈ ValRing (stdCoarsen v ht_ne ht_lt hγ_max) ↔ ∃ m : ℕ, v (t ^ m * x) ≤ 1 := by
  let tU : ValGroup Γ₀ := Units.mk0 (v t) ht_ne
  let hΔ := zpowers_uniformizer_convex ht_lt hγ_max
  constructor
  · intro hx
    by_cases hx0 : v x = 0
    · refine ⟨0, ?_⟩
      simp [hx0]
    · have hle : CoarseGroup.ofValGroup (Subgroup.zpowers tU) hΔ (Units.mk0 (v x) hx0) ≤ 1 := by
        change (stdCoarsen v ht_ne ht_lt hγ_max) x ≤ 1 at hx
        rw [stdCoarsen, coarsenValuation_apply, coarseValMap_of_ne_zero _ hΔ hx0] at hx
        exact WithZero.coe_le_coe.mp hx
      rcases (CoarseGroup.ofValGroup_le_iff (hΔ := hΔ) _ 1).mp hle with ⟨d, hd, hxd⟩
      rw [one_mul] at hxd
      rcases Subgroup.mem_zpowers_iff.mp hd with ⟨k, rfl⟩
      refine ⟨(-k).toNat, ?_⟩
      have hmk : -((-k).toNat : ℤ) ≤ k := by omega
      have hpow : tU ^ k ≤ tU ^ (-((-k).toNat : ℤ)) := zpow_le_zpow_of_lt_one ht_lt hmk
      have hprod : tU ^ ((-k).toNat : ℤ) * Units.mk0 (v x) hx0 ≤ 1 := by
        calc tU ^ ((-k).toNat : ℤ) * Units.mk0 (v x) hx0
            ≤ tU ^ ((-k).toNat : ℤ) * tU ^ k := mul_le_mul_right hxd _
          _ ≤ tU ^ ((-k).toNat : ℤ) * tU ^ (-((-k).toNat : ℤ)) := mul_le_mul_right hpow _
          _ = 1 := by rw [← zpow_add, add_neg_cancel, zpow_zero]
      have hprod' : ((tU ^ ((-k).toNat : ℤ) * Units.mk0 (v x) hx0 : ValGroup Γ₀) : Γ₀) ≤ (1 : Γ₀) :=
        hprod
      rw [zpow_natCast] at hprod'
      simpa [tU, Valuation.map_mul, Valuation.map_pow] using hprod'
  · rintro ⟨m, hm⟩
    have hw_mul : stdCoarsen v ht_ne ht_lt hγ_max (t ^ m * x) ≤ 1 :=
      valRing_le_valRing_coarsenValuation _ v hΔ hm
    rw [Valuation.map_mul, Valuation.map_pow, stdCoarsen_uniformizer_eq_one, one_pow, one_mul]
      at hw_mul
    exact hw_mul

/-- **Coarsened Maximal Ideal = Intersection of `t^m O_v`:**
`a ∈ MaxIdeal w ↔ ∀ m : ℕ, v (a : K) ≤ v t ^ m` ($\mathfrak{m}_w = \bigcap_{m \ge 1} t^m \mathcal{O}_v$). -/
theorem mem_stdCoarsen_maxIdeal_iff (v : Valuation K Γ₀) {t : K} (ht_ne : v t ≠ 0)
    (ht_lt : Units.mk0 (v t) ht_ne < 1)
    (hγ_max : ∀ γ : ValGroup Γ₀, γ < 1 → γ ≤ Units.mk0 (v t) ht_ne)
    (a : ValRing (stdCoarsen v ht_ne ht_lt hγ_max)) :
    a ∈ MaxIdeal (stdCoarsen v ht_ne ht_lt hγ_max) ↔ ∀ m : ℕ, v (a : K) ≤ v t ^ m := by
  let tU : ValGroup Γ₀ := Units.mk0 (v t) ht_ne
  let hΔ := zpowers_uniformizer_convex ht_lt hγ_max
  let w := stdCoarsen v ht_ne ht_lt hγ_max
  rw [mem_maxIdeal_iff]
  constructor
  · intro ha m
    have htm : w (t ^ m) = 1 := by
      rw [Valuation.map_pow, stdCoarsen_uniformizer_eq_one, one_pow]
    have hlt := val_lt_of_coarsenValuation_lt_one_of_eq_one _ v hΔ ha htm
    simpa [Valuation.map_pow] using hlt.le
  · intro hall
    by_cases ha0 : v (a : K) = 0
    · change coarseValMap _ hΔ (v (a : K)) < 1
      rw [ha0, map_zero]
      exact zero_lt_one
    · have hle : w (a : K) ≤ 1 := a.2
      refine lt_of_le_of_ne hle fun heq => ?_
      change coarsenValuation (Subgroup.zpowers tU) v hΔ (a : K) = 1 at heq
      rw [coarsenValuation_eq_one_iff] at heq
      rcases heq with ⟨_, hmem⟩
      rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨k, hk⟩
      let m : ℕ := k.toNat + 1
      have hkm : k < (m : ℤ) := by omega
      have hstrict : tU ^ (m : ℤ) < tU ^ k := zpow_lt_zpow_of_lt_one ht_lt hkm
      have hstrict' : ((tU ^ (m : ℤ) : ValGroup Γ₀) : Γ₀) < ((tU ^ k : ValGroup Γ₀) : Γ₀) :=
        hstrict
      rw [hk, zpow_natCast] at hstrict'
      have hbound : v (a : K) ≤ v t ^ m := hall m
      exact not_lt_of_ge hbound (by simpa [tU] using hstrict')

/-! ### Digit Extraction, Power-Series Ring Isomorphism, and Laurent-Series Residue Field -/

section DigitExtraction

variable (v : Valuation K Γ₀) (p : ℕ) [hp : Fact p.Prime] [CharP K p]

/-- Canonical embedding of the prime field `ZMod p` into a char-`p` field `K`. -/
def liftZMod (K : Type u) [Field K] (p : ℕ) [CharP K p] : ZMod p →+* K :=
  ZMod.castHom dvd_rfl K

theorem val_liftZMod_eq_one_of_ne_zero {c : ZMod p} (hc : c ≠ 0) :
    v (liftZMod K p c) = 1 := by
  have hval_lt : c.val < p := ZMod.val_lt c
  have hval_ne : c.val ≠ 0 := fun h0 => hc ((ZMod.val_eq_zero c).mp h0)
  have hndvd : ¬ p ∣ c.val := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hval_ne) hval_lt
  have hcast : liftZMod K p c = (c.val : K) := by
    simp [liftZMod]
  rw [hcast]
  exact val_natCast_eq_one_of_charP v p hndvd

theorem val_liftZMod_le_one (c : ZMod p) : v (liftZMod K p c) ≤ 1 := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [val_liftZMod_eq_one_of_ne_zero v p hc]

theorem liftZMod_eq_of_val_sub_lt_one {c₁ c₂ : ZMod p}
    (h : v (liftZMod K p c₁ - liftZMod K p c₂) < 1) : c₁ = c₂ := by
  by_contra hne
  have hsub : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
  have h1 : v (liftZMod K p (c₁ - c₂)) = 1 := val_liftZMod_eq_one_of_ne_zero v p hsub
  rw [map_sub] at h1
  exact (ne_of_lt h) h1

/-- Extract the unique `ZMod p` residue digit of `a ∈ ValRing v` when `ResField v ≃ F_p`. -/
noncomputable def resDigit (hres : ∀ x : K, v x ≤ 1 → ∃ c : ZMod p, v (x - liftZMod K p c) < 1)
    (a : ValRing v) : ZMod p :=
  Classical.choose (hres a.1 a.2)

omit hp in
theorem resDigit_spec (hres : ∀ x : K, v x ≤ 1 → ∃ c : ZMod p, v (x - liftZMod K p c) < 1)
    (a : ValRing v) :
    v ((a : K) - liftZMod K p (resDigit v p hres a)) < 1 :=
  Classical.choose_spec (hres a.1 a.2)

/-- Divide `a - resDigit(a)` by the uniformizer `t` to obtain the next remainder in `ValRing v`. -/
noncomputable def stepRem {t : K} (ht_ne : v t ≠ 0)
    (ht_max : ∀ x : K, v x < 1 → v x ≤ v t)
    (hres : ∀ x : K, v x ≤ 1 → ∃ c : ZMod p, v (x - liftZMod K p c) < 1)
    (a : ValRing v) : ValRing v :=
  ⟨((a : K) - liftZMod K p (resDigit v p hres a)) * t⁻¹, by
    have hle : v ((a : K) - liftZMod K p (resDigit v p hres a)) ≤ v t :=
      ht_max _ (resDigit_spec v p hres a)
    change v (((a : K) - liftZMod K p (resDigit v p hres a)) * t⁻¹) ≤ 1
    rw [Valuation.map_mul, map_inv₀]
    have := mul_le_mul_left hle (v t)⁻¹
    rwa [mul_inv_cancel₀ ht_ne] at this⟩

/-- Iterated remainder sequence for the `t`-adic digit expansion of `a ∈ ValRing v`. -/
noncomputable def iterRem {t : K} (ht_ne : v t ≠ 0)
    (ht_max : ∀ x : K, v x < 1 → v x ≤ v t)
    (hres : ∀ x : K, v x ≤ 1 → ∃ c : ZMod p, v (x - liftZMod K p c) < 1)
    (a : ValRing v) : ℕ → ValRing v
  | 0 => a
  | n + 1 => stepRem v p ht_ne ht_max hres (iterRem ht_ne ht_max hres a n)

/-- The `n`-th `t`-adic digit in `ZMod p` of `a ∈ ValRing v`. -/
noncomputable def digitSeq {t : K} (ht_ne : v t ≠ 0)
    (ht_max : ∀ x : K, v x < 1 → v x ≤ v t)
    (hres : ∀ x : K, v x ≤ 1 → ∃ c : ZMod p, v (x - liftZMod K p c) < 1)
    (a : ValRing v) (n : ℕ) : ZMod p :=
  resDigit v p hres (iterRem v p ht_ne ht_max hres a n)

omit hp in
theorem digitSeq_telescope {t : K} (ht_ne : v t ≠ 0)
    (ht_max : ∀ x : K, v x < 1 → v x ≤ v t)
    (hres : ∀ x : K, v x ≤ 1 → ∃ c : ZMod p, v (x - liftZMod K p c) < 1)
    (a : ValRing v) (m : ℕ) :
    (a : K) - ∑ i ∈ Finset.range m, liftZMod K p (digitSeq v p ht_ne ht_max hres a i) * t ^ i =
      (iterRem v p ht_ne ht_max hres a m : K) * t ^ m := by
  have ht0 : t ≠ 0 := fun h0 => ht_ne (by simp [h0])
  induction m with
  | zero => simp [iterRem]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih]
    have hstep : (iterRem v p ht_ne ht_max hres a (m + 1) : K) * t =
        (iterRem v p ht_ne ht_max hres a m : K) -
          liftZMod K p (digitSeq v p ht_ne ht_max hres a m) := by
      simp only [iterRem, stepRem, digitSeq]
      field_simp [ht0]
    calc (iterRem v p ht_ne ht_max hres a m : K) * t ^ m -
          liftZMod K p (digitSeq v p ht_ne ht_max hres a m) * t ^ m
        = ((iterRem v p ht_ne ht_max hres a m : K) -
            liftZMod K p (digitSeq v p ht_ne ht_max hres a m)) * t ^ m := by ring
      _ = ((iterRem v p ht_ne ht_max hres a (m + 1) : K) * t) * t ^ m := by rw [← hstep]
      _ = (iterRem v p ht_ne ht_max hres a (m + 1) : K) * t ^ (m + 1) := by ring

omit hp in
theorem digitSeq_approx {t : K} (ht_ne : v t ≠ 0)
    (ht_max : ∀ x : K, v x < 1 → v x ≤ v t)
    (hres : ∀ x : K, v x ≤ 1 → ∃ c : ZMod p, v (x - liftZMod K p c) < 1)
    (a : ValRing v) (m : ℕ) :
    v ((a : K) - ∑ i ∈ Finset.range m,
      liftZMod K p (digitSeq v p ht_ne ht_max hres a i) * t ^ i) ≤ v t ^ m := by
  rw [digitSeq_telescope v p ht_ne ht_max hres a m, Valuation.map_mul, Valuation.map_pow]
  have hle : v (iterRem v p ht_ne ht_max hres a m : K) ≤ 1 := (iterRem v p ht_ne ht_max hres a m).2
  simpa using mul_le_mul_left hle (v t ^ m)

theorem digitSeq_unique {t : K} (ht_ne : v t ≠ 0) (ht_lt : v t < 1)
    (ht_max : ∀ x : K, v x < 1 → v x ≤ v t)
    (hres : ∀ x : K, v x ≤ 1 → ∃ c : ZMod p, v (x - liftZMod K p c) < 1)
    (a : ValRing v) (c : ℕ → ZMod p)
    (hc : ∀ m : ℕ, v ((a : K) - ∑ i ∈ Finset.range m, liftZMod K p (c i) * t ^ i) ≤ v t ^ m) :
    c = digitSeq v p ht_ne ht_max hres a := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hsum_eq : ∑ i ∈ Finset.range n, liftZMod K p (c i) * t ^ i =
        ∑ i ∈ Finset.range n, liftZMod K p (digitSeq v p ht_ne ht_max hres a i) * t ^ i :=
      Finset.sum_congr rfl fun i hi => by rw [ih i (Finset.mem_range.mp hi)]
    have hc1 := hc (n + 1)
    have hd1 := digitSeq_approx v p ht_ne ht_max hres a (n + 1)
    have hdiff : (liftZMod K p (digitSeq v p ht_ne ht_max hres a n) - liftZMod K p (c n)) * t ^ n =
        ((a : K) - ∑ i ∈ Finset.range (n + 1), liftZMod K p (c i) * t ^ i) -
        ((a : K) - ∑ i ∈ Finset.range (n + 1),
          liftZMod K p (digitSeq v p ht_ne ht_max hres a i) * t ^ i) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hsum_eq]
      ring
    have hv_le : v ((liftZMod K p (digitSeq v p ht_ne ht_max hres a n) -
        liftZMod K p (c n)) * t ^ n) ≤ v t ^ (n + 1) := by
      rw [hdiff]
      exact (v.map_sub _ _).trans (max_le hc1 hd1)
    rw [Valuation.map_mul, Valuation.map_pow] at hv_le
    have htn_ne : v t ^ n ≠ 0 := pow_ne_zero n ht_ne
    have hv_lt : v (liftZMod K p (digitSeq v p ht_ne ht_max hres a n) - liftZMod K p (c n)) < 1 := by
      have h1 : v (liftZMod K p (digitSeq v p ht_ne ht_max hres a n) - liftZMod K p (c n)) *
          v t ^ n < 1 * v t ^ n := by
        calc v (liftZMod K p (digitSeq v p ht_ne ht_max hres a n) - liftZMod K p (c n)) * v t ^ n
            ≤ v t ^ (n + 1) := hv_le
          _ = v t * v t ^ n := by rw [pow_succ']
          _ < 1 * v t ^ n := mul_lt_mul_of_pos_right ht_lt (zero_lt_iff.mpr htn_ne)
      exact lt_of_mul_lt_mul_right' h1
    exact (liftZMod_eq_of_val_sub_lt_one v p hv_lt).symm

/-- Helper: valuation of a finite sum is at most a uniform upper bound on summands. -/
private lemma val_sum_le_of_forall {ι : Type*} (s : Finset ι) (f : ι → K) {γ : Γ₀}
    (h : ∀ i ∈ s, v (f i) ≤ γ) : v (∑ i ∈ s, f i) ≤ γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (v.map_add _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- Helper: valuation of a finite sum is strictly below a positive strict bound on all summands. -/
private lemma val_sum_lt_of_forall {ι : Type*} (s : Finset ι) (f : ι → K) {γ : Γ₀}
    (hγ : 0 < γ) (h : ∀ i ∈ s, v (f i) < γ) : v (∑ i ∈ s, f i) < γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hγ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (v.map_add _ _).trans_lt (max_lt (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- **Canonical `t`-adic Power-Series Homomorphism $\mathcal{O}_v \to \mathbb{F}_p[[t]]$:**
Sends every element of `ValRing v` to its `t`-adic formal power series over `ZMod p`. -/
noncomputable def digitPowerSeriesHom {t : K} (ht_ne : v t ≠ 0) (ht_lt : v t < 1)
    (ht_max : ∀ x : K, v x < 1 → v x ≤ v t)
    (hres : ∀ x : K, v x ≤ 1 → ∃ c : ZMod p, v (x - liftZMod K p c) < 1) :
    ValRing v →+* PowerSeries (ZMod p) where
  toFun a := PowerSeries.mk (digitSeq v p ht_ne ht_max hres a)
  map_one' := by
    ext n
    rw [PowerSeries.coeff_mk]
    have huniq := digitSeq_unique v p ht_ne ht_lt ht_max hres 1
      (fun i => if i = 0 then (1 : ZMod p) else 0) (fun m => by
        cases m with
        | zero => simp
        | succ m =>
          have hsum : ∑ i ∈ Finset.range (m + 1),
              liftZMod K p (if i = 0 then (1 : ZMod p) else 0) * t ^ i = (1 : K) := by
            rw [Finset.sum_eq_single 0]
            · simp
            · intro i _ hi0; simp [hi0]
            · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) h0
          change v ((1 : K) - _) ≤ _
          rw [hsum, sub_self, Valuation.map_zero]
          exact zero_le)
    rw [← huniq]
    cases n with
    | zero => simp
    | succ n => simp
  map_zero' := by
    ext n
    rw [PowerSeries.coeff_mk]
    have huniq := digitSeq_unique v p ht_ne ht_lt ht_max hres 0 (fun _ => 0) (fun m => by
      change v ((0 : K) - _) ≤ _
      simp)
    rw [← huniq]
    simp
  map_add' a b := by
    ext n
    rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have huniq := digitSeq_unique v p ht_ne ht_lt ht_max hres (a + b)
      (fun i => digitSeq v p ht_ne ht_max hres a i + digitSeq v p ht_ne ht_max hres b i)
      (fun m => by
        have hcoe : ((a + b : ValRing v) : K) = (a : K) + (b : K) := rfl
        have hsplit : ((a + b : ValRing v) : K) -
            ∑ i ∈ Finset.range m, liftZMod K p
              (digitSeq v p ht_ne ht_max hres a i + digitSeq v p ht_ne ht_max hres b i) * t ^ i =
            ((a : K) - ∑ i ∈ Finset.range m,
              liftZMod K p (digitSeq v p ht_ne ht_max hres a i) * t ^ i) +
            ((b : K) - ∑ i ∈ Finset.range m,
              liftZMod K p (digitSeq v p ht_ne ht_max hres b i) * t ^ i) := by
          rw [hcoe]
          simp only [map_add, add_mul, Finset.sum_add_distrib]
          ring
        rw [hsplit]
        exact (v.map_add _ _).trans (max_le
          (digitSeq_approx v p ht_ne ht_max hres a m)
          (digitSeq_approx v p ht_ne ht_max hres b m)))
    exact congrFun huniq.symm n
  map_mul' a b := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    let da := digitSeq v p ht_ne ht_max hres a
    let db := digitSeq v p ht_ne ht_max hres b
    let dc : ℕ → ZMod p := fun k => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, da x.1 * db x.2
    have huniq := digitSeq_unique v p ht_ne ht_lt ht_max hres (a * b) dc (fun m => by
      let Pm : K := ∑ i ∈ Finset.range m, liftZMod K p (da i) * t ^ i
      let Qm : K := ∑ j ∈ Finset.range m, liftZMod K p (db j) * t ^ j
      let Rm : K := ∑ k ∈ Finset.range m, liftZMod K p (dc k) * t ^ k
      have hPm_le : v Pm ≤ 1 := val_sum_le_of_forall v _ _ fun i _ => by
        rw [Valuation.map_mul, Valuation.map_pow]
        exact mul_le_one' (val_liftZMod_le_one v p _) (pow_le_one' ht_lt.le i)
      have hPQ_sub_R : v (Pm * Qm - Rm) ≤ v t ^ m := by
        have hPmQm : Pm * Qm = ∑ x ∈ Finset.range m ×ˢ Finset.range m,
            liftZMod K p (da x.1 * db x.2) * t ^ (x.1 + x.2) := by
          rw [Finset.sum_product]
          simp only [Pm, Qm, Finset.sum_mul_sum, map_mul, pow_add]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
        have hRm_eq : Rm = ∑ x ∈ (Finset.range m ×ˢ Finset.range m).filter (fun x => x.1 + x.2 < m),
            liftZMod K p (da x.1 * db x.2) * t ^ (x.1 + x.2) := by
          simp only [Rm, dc, map_sum, Finset.sum_mul]
          rw [Finset.sum_sigma']
          refine Finset.sum_nbij'
            (fun y => y.2)
            (fun x => ⟨x.1 + x.2, x⟩)
            (fun y hy => ?_)
            (fun x hx => ?_)
            (fun y hy => ?_)
            (fun x hx => rfl)
            (fun y hy => ?_)
          · simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hy
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            exact ⟨⟨by omega, by omega⟩, by omega⟩
          · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal]
            exact ⟨hx.2, trivial⟩
          · simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hy
            exact Sigma.ext hy.2 (heq_of_eq rfl)
          · simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hy
            rw [hy.2]
        have hdiff_eq : Pm * Qm - Rm =
            ∑ x ∈ (Finset.range m ×ˢ Finset.range m).filter (fun x => ¬ x.1 + x.2 < m),
              liftZMod K p (da x.1 * db x.2) * t ^ (x.1 + x.2) := by
          rw [hPmQm, hRm_eq]
          have hpart := (Finset.sum_filter_add_sum_filter_not
            (Finset.range m ×ˢ Finset.range m) (fun x => x.1 + x.2 < m)
            (fun x => liftZMod K p (da x.1 * db x.2) * t ^ (x.1 + x.2))).symm
          rw [hpart]
          ring
        rw [hdiff_eq]
        refine val_sum_le_of_forall v _ _ fun x hx => ?_
        have hge : m ≤ x.1 + x.2 := Nat.le_of_not_lt (Finset.mem_filter.mp hx).2
        rw [Valuation.map_mul, Valuation.map_pow]
        have hpow_le : v t ^ (x.1 + x.2) ≤ v t ^ m := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
          rw [hd, pow_add]
          simpa using mul_le_mul_right (pow_le_one' ht_lt.le d) (v t ^ m)
        exact (mul_le_mul_left (val_liftZMod_le_one v p _) _).trans (by simpa using hpow_le)
      have hcoe_mul : ((a * b : ValRing v) : K) = (a : K) * (b : K) := rfl
      have hab_split : ((a * b : ValRing v) : K) - Rm =
          ((a : K) - Pm) * (b : K) + Pm * ((b : K) - Qm) + (Pm * Qm - Rm) := by
        rw [hcoe_mul]; ring
      rw [hab_split]
      refine (v.map_add _ _).trans (max_le ?_ hPQ_sub_R)
      refine (v.map_add _ _).trans (max_le ?_ ?_)
      · rw [Valuation.map_mul]
        calc v ((a : K) - Pm) * v (b : K)
            ≤ v t ^ m * 1 := mul_le_mul' (digitSeq_approx v p ht_ne ht_max hres a m) b.2
          _ = v t ^ m := mul_one _
      · rw [Valuation.map_mul]
        calc v Pm * v ((b : K) - Qm)
            ≤ 1 * v t ^ m := mul_le_mul' hPm_le (digitSeq_approx v p ht_ne ht_max hres b m)
          _ = v t ^ m := one_mul _)
    have hcoeff : dc n = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff x.1 (PowerSeries.mk da) * PowerSeries.coeff x.2 (PowerSeries.mk db) := by
      simp [dc, PowerSeries.coeff_mk]
    rw [← hcoeff]
    exact congrFun huniq.symm n

theorem digitPowerSeriesHom_uniformizer {t : K} (ht_ne : v t ≠ 0) (ht_lt : v t < 1)
    (ht_max : ∀ x : K, v x < 1 → v x ≤ v t)
    (hres : ∀ x : K, v x ≤ 1 → ∃ c : ZMod p, v (x - liftZMod K p c) < 1) :
    digitPowerSeriesHom v p ht_ne ht_lt ht_max hres ⟨t, ht_lt.le⟩ = PowerSeries.X := by
  ext n
  rw [digitPowerSeriesHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
  have huniq := digitSeq_unique v p ht_ne ht_lt ht_max hres ⟨t, ht_lt.le⟩
    (fun i => if i = 1 then (1 : ZMod p) else 0) (fun m => by
      rcases m with _ | _ | m
      · simp [ht_lt.le]
      · simp
      · have hsum : ∑ i ∈ Finset.range (m + 2),
            liftZMod K p (if i = 1 then (1 : ZMod p) else 0) * t ^ i = t := by
          rw [Finset.sum_eq_single 1]
          · simp
          · intro i _ hi1; simp [hi1]
          · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
        change v (t - _) ≤ _
        rw [hsum, sub_self, Valuation.map_zero]
        exact zero_le)
  rw [← huniq, PowerSeries.coeff_X]

theorem mem_ker_digitPowerSeriesHom_iff {t : K} (ht_ne : v t ≠ 0) (ht_lt : v t < 1)
    (ht_max : ∀ x : K, v x < 1 → v x ≤ v t)
    (hres : ∀ x : K, v x ≤ 1 → ∃ c : ZMod p, v (x - liftZMod K p c) < 1)
    (a : ValRing v) :
    a ∈ RingHom.ker (digitPowerSeriesHom v p ht_ne ht_lt ht_max hres) ↔
      ∀ m : ℕ, v (a : K) ≤ v t ^ m := by
  rw [RingHom.mem_ker]
  constructor
  · intro h0 m
    have hcoeff : ∀ i, digitSeq v p ht_ne ht_max hres a i = 0 := fun i => by
      have := congrArg (PowerSeries.coeff i) h0
      simpa [digitPowerSeriesHom] using this
    have hap := digitSeq_approx v p ht_ne ht_max hres a m
    have hsum : ∑ i ∈ Finset.range m,
        liftZMod K p (digitSeq v p ht_ne ht_max hres a i) * t ^ i = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [hcoeff i]
    simpa [hsum] using hap
  · intro hall
    have huniq := digitSeq_unique v p ht_ne ht_lt ht_max hres a (fun _ => 0) (fun m => by
      simpa using hall m)
    ext n
    simp [digitPowerSeriesHom, ← huniq]

theorem digitPowerSeriesHom_surjective {t : K} (ht_ne : v t ≠ 0) (ht_lt : v t < 1)
    (ht_max : ∀ x : K, v x < 1 → v x ≤ v t)
    (hres : ∀ x : K, v x ≤ 1 → ∃ c : ZMod p, v (x - liftZMod K p c) < 1)
    (hsat : ∀ c : ℕ → ZMod p, ∃ b : ValRing v, ∀ m : ℕ,
      v ((b : K) - ∑ i ∈ Finset.range m, liftZMod K p (c i) * t ^ i) ≤ v t ^ m) :
    Function.Surjective (digitPowerSeriesHom v p ht_ne ht_lt ht_max hres) := by
  intro f
  obtain ⟨b, hb⟩ := hsat (fun n => PowerSeries.coeff n f)
  refine ⟨b, ?_⟩
  have huniq := digitSeq_unique v p ht_ne ht_lt ht_max hres b (fun n => PowerSeries.coeff n f) hb
  ext n
  simp [digitPowerSeriesHom, ← huniq]

/-- **Coarsened Valuation-Ring Quotient $\mathcal{O}_v / (\mathfrak{m}_w \cap \mathcal{O}_v)
\simeq_{+*} \mathbb{F}_p[[t]]$:**
Unconditional ring isomorphism holding for both nonstandard $N \succ \mathbb{F}_p((t))$ and
$\aleph_1$-saturated $H^* \succ \mathbb{F}_p(t)^h$. -/
noncomputable def stdCoarsenValRingModMaxEquivPowerSeries
    {t : K} (ht_ne : v t ≠ 0) (ht_lt : Units.mk0 (v t) ht_ne < 1)
    (hγ_max : ∀ γ : ValGroup Γ₀, γ < 1 → γ ≤ Units.mk0 (v t) ht_ne)
    (hres : ∀ x : K, v x ≤ 1 → ∃ c : ZMod p, v (x - liftZMod K p c) < 1)
    (hsat : ∀ c : ℕ → ZMod p, ∃ b : ValRing v, ∀ m : ℕ,
      v ((b : K) - ∑ i ∈ Finset.range m, liftZMod K p (c i) * t ^ i) ≤ v t ^ m) :
    (ValRing v ⧸ (MaxIdeal (stdCoarsen v ht_ne ht_lt hγ_max)).comap
      (Subring.inclusion (show (ValRing v).toSubring ≤
        (ValRing (stdCoarsen v ht_ne ht_lt hγ_max)).toSubring from
          valRing_le_valRing_coarsenValuation _ v (zpowers_uniformizer_convex ht_lt hγ_max)))) ≃+*
      PowerSeries (ZMod p) :=
  have ht_lt' : v t < 1 := ht_lt
  have ht_max : ∀ x : K, v x < 1 → v x ≤ v t := fun x hx => by
    by_cases hx0 : v x = 0
    · rw [hx0]; exact zero_le
    · exact hγ_max (Units.mk0 (v x) hx0) hx
  have hker : (MaxIdeal (stdCoarsen v ht_ne ht_lt hγ_max)).comap
      (Subring.inclusion (show (ValRing v).toSubring ≤
        (ValRing (stdCoarsen v ht_ne ht_lt hγ_max)).toSubring from
          valRing_le_valRing_coarsenValuation _ v (zpowers_uniformizer_convex ht_lt hγ_max))) =
      RingHom.ker (digitPowerSeriesHom v p ht_ne ht_lt' ht_max hres) := by
    ext a
    change (⟨a.1, valRing_le_valRing_coarsenValuation _ v
      (zpowers_uniformizer_convex ht_lt hγ_max) a.2⟩ :
        ValRing (stdCoarsen v ht_ne ht_lt hγ_max)) ∈
      MaxIdeal (stdCoarsen v ht_ne ht_lt hγ_max) ↔
      a ∈ RingHom.ker (digitPowerSeriesHom v p ht_ne ht_lt' ht_max hres)
    rw [mem_stdCoarsen_maxIdeal_iff, mem_ker_digitPowerSeriesHom_iff]
  (Ideal.quotEquivOfEq hker).trans
    (RingHom.quotientKerEquivOfSurjective
      (digitPowerSeriesHom_surjective v p ht_ne ht_lt' ht_max hres hsat))

/-- Helper ring homomorphism `ValRing w →+* LaurentSeries (ZMod p)` obtained by localizing
`digitPowerSeriesHom` at the uniformizer `t`. -/
noncomputable def coarseValRingToLaurent
    {t : K} (ht_ne : v t ≠ 0) (ht_lt : Units.mk0 (v t) ht_ne < 1)
    (hγ_max : ∀ γ : ValGroup Γ₀, γ < 1 → γ ≤ Units.mk0 (v t) ht_ne)
    (hres : ∀ x : K, v x ≤ 1 → ∃ c : ZMod p, v (x - liftZMod K p c) < 1) :
    ValRing (stdCoarsen v ht_ne ht_lt hγ_max) →+* LaurentSeries (ZMod p) := by
  have ht_lt' : v t < 1 := ht_lt
  have ht_max : ∀ x : K, v x < 1 → v x ≤ v t := fun x hx => by
    by_cases hx0 : v x = 0
    · rw [hx0]; exact zero_le
    · exact hγ_max (Units.mk0 (v x) hx0) hx
  let φ := digitPowerSeriesHom v p ht_ne ht_lt' ht_max hres
  let emb : PowerSeries (ZMod p) →+* LaurentSeries (ZMod p) := HahnSeries.ofPowerSeries ℤ (ZMod p)
  have htk_mem : ∀ k : ℕ, t ^ k ∈ ValRing v := fun k => by
    rw [mem_valRing_iff, Valuation.map_pow]
    exact pow_le_one' ht_lt'.le k
  have hφt : emb (φ ⟨t, ht_lt'.le⟩) = HahnSeries.single (1 : ℤ) 1 := by
    rw [digitPowerSeriesHom_uniformizer]
    exact HahnSeries.ofPowerSeries_X
  have hφt_pow : ∀ k : ℕ, emb (φ ⟨t ^ k, htk_mem k⟩) =
      HahnSeries.single (k : ℤ) 1 := fun k => by
    have hsub : (⟨t ^ k, htk_mem k⟩ : ValRing v) = (⟨t, ht_lt'.le⟩ : ValRing v) ^ k := by
      ext; simp
    rw [hsub, map_pow, map_pow, hφt, HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow]
  have hwd : ∀ (x : K) (m₁ m₂ : ℕ) (h₁ : v (t ^ m₁ * x) ≤ 1) (h₂ : v (t ^ m₂ * x) ≤ 1),
      emb (φ ⟨t ^ m₁ * x, h₁⟩) * HahnSeries.single (-(m₁ : ℤ)) 1 =
      emb (φ ⟨t ^ m₂ * x, h₂⟩) * HahnSeries.single (-(m₂ : ℤ)) 1 := by
    intro x m₁ m₂ h₁ h₂
    have heq : (⟨t ^ m₂, htk_mem m₂⟩ : ValRing v) * ⟨t ^ m₁ * x, h₁⟩ =
        ⟨t ^ m₁, htk_mem m₁⟩ * ⟨t ^ m₂ * x, h₂⟩ := by
      ext; change t ^ m₂ * (t ^ m₁ * x) = t ^ m₁ * (t ^ m₂ * x); ring
    have hmap := congrArg (fun u => emb (φ u)) heq
    rw [map_mul, map_mul, map_mul, map_mul, hφt_pow m₂, hφt_pow m₁] at hmap
    calc emb (φ ⟨t ^ m₁ * x, h₁⟩) * HahnSeries.single (-(m₁ : ℤ)) 1
        = HahnSeries.single (-(m₂ : ℤ)) 1 * (HahnSeries.single (m₂ : ℤ) 1 *
            emb (φ ⟨t ^ m₁ * x, h₁⟩)) * HahnSeries.single (-(m₁ : ℤ)) 1 := by
          rw [← mul_assoc, HahnSeries.single_mul_single, neg_add_cancel, mul_one,
            HahnSeries.single_zero_one, one_mul]
      _ = HahnSeries.single (-(m₂ : ℤ)) 1 * (HahnSeries.single (m₁ : ℤ) 1 *
            emb (φ ⟨t ^ m₂ * x, h₂⟩)) * HahnSeries.single (-(m₁ : ℤ)) 1 := by rw [hmap]
      _ = emb (φ ⟨t ^ m₂ * x, h₂⟩) *
            (HahnSeries.single (m₁ : ℤ) 1 * HahnSeries.single (-(m₁ : ℤ)) 1) *
            HahnSeries.single (-(m₂ : ℤ)) 1 := by ring
      _ = emb (φ ⟨t ^ m₂ * x, h₂⟩) * HahnSeries.single (-(m₂ : ℤ)) 1 := by
          rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one,
            HahnSeries.single_zero_one, mul_one]
  refine
    { toFun := fun x =>
        let hm := (mem_stdCoarsen_valRing_iff v ht_ne ht_lt hγ_max x.1).mp x.2
        emb (φ ⟨t ^ Classical.choose hm * x.1, Classical.choose_spec hm⟩) *
          HahnSeries.single (-((Classical.choose hm : ℕ) : ℤ)) 1
      map_one' := by
        let w := stdCoarsen v ht_ne ht_lt hγ_max
        have hm := (mem_stdCoarsen_valRing_iff v ht_ne ht_lt hγ_max (1 : K)).mp (1 : ValRing w).2
        have h0 : v (t ^ 0 * (1 : K)) ≤ 1 := by simp
        change emb (φ ⟨t ^ Classical.choose hm * (1 : K), Classical.choose_spec hm⟩) *
          HahnSeries.single (-((Classical.choose hm : ℕ) : ℤ)) 1 = 1
        rw [hwd 1 (Classical.choose hm) 0 (Classical.choose_spec hm) h0]
        have h1 : (⟨t ^ 0 * (1 : K), h0⟩ : ValRing v) = 1 := by ext; simp
        rw [h1, map_one, map_one, Nat.cast_zero, neg_zero, HahnSeries.single_zero_one, mul_one]
      map_zero' := by
        let w := stdCoarsen v ht_ne ht_lt hγ_max
        have hm := (mem_stdCoarsen_valRing_iff v ht_ne ht_lt hγ_max (0 : K)).mp (0 : ValRing w).2
        have h0 : v (t ^ 0 * (0 : K)) ≤ 1 := by simp
        change emb (φ ⟨t ^ Classical.choose hm * (0 : K), Classical.choose_spec hm⟩) *
          HahnSeries.single (-((Classical.choose hm : ℕ) : ℤ)) 1 = 0
        rw [hwd 0 (Classical.choose hm) 0 (Classical.choose_spec hm) h0]
        have h1 : (⟨t ^ 0 * (0 : K), h0⟩ : ValRing v) = 0 := by ext; simp
        rw [h1, map_zero, map_zero, zero_mul]
      map_add' := fun x y => by
        have hmx := (mem_stdCoarsen_valRing_iff v ht_ne ht_lt hγ_max x.1).mp x.2
        have hmy := (mem_stdCoarsen_valRing_iff v ht_ne ht_lt hγ_max y.1).mp y.2
        have hmxy := (mem_stdCoarsen_valRing_iff v ht_ne ht_lt hγ_max (x.1 + y.1)).mp (x + y).2
        let mx := Classical.choose hmx
        let my := Classical.choose hmy
        let m := mx + my
        have hx' : v (t ^ m * x.1) ≤ 1 := by
          have : t ^ m * x.1 = t ^ my * (t ^ mx * x.1) := by simp only [m]; ring
          rw [this, Valuation.map_mul, Valuation.map_pow]
          exact mul_le_one' (pow_le_one' ht_lt'.le my) (Classical.choose_spec hmx)
        have hy' : v (t ^ m * y.1) ≤ 1 := by
          have : t ^ m * y.1 = t ^ mx * (t ^ my * y.1) := by simp only [m]; ring
          rw [this, Valuation.map_mul, Valuation.map_pow]
          exact mul_le_one' (pow_le_one' ht_lt'.le mx) (Classical.choose_spec hmy)
        have hxy' : v (t ^ m * (x.1 + y.1)) ≤ 1 := by
          rw [mul_add]
          exact (v.map_add _ _).trans (max_le hx' hy')
        change emb (φ ⟨t ^ Classical.choose hmxy * (x.1 + y.1), Classical.choose_spec hmxy⟩) * _ =
          emb (φ ⟨t ^ mx * x.1, Classical.choose_spec hmx⟩) * _ +
          emb (φ ⟨t ^ my * y.1, Classical.choose_spec hmy⟩) * _
        rw [hwd (x.1 + y.1) (Classical.choose hmxy) m (Classical.choose_spec hmxy) hxy',
          hwd x.1 mx m (Classical.choose_spec hmx) hx',
          hwd y.1 my m (Classical.choose_spec hmy) hy', ← add_mul, ← map_add, ← map_add]
        congr 3
        ext
        change t ^ m * (x.1 + y.1) = t ^ m * x.1 + t ^ m * y.1
        ring
      map_mul' := fun x y => by
        have hmx := (mem_stdCoarsen_valRing_iff v ht_ne ht_lt hγ_max x.1).mp x.2
        have hmy := (mem_stdCoarsen_valRing_iff v ht_ne ht_lt hγ_max y.1).mp y.2
        have hmxy := (mem_stdCoarsen_valRing_iff v ht_ne ht_lt hγ_max (x.1 * y.1)).mp (x * y).2
        let mx := Classical.choose hmx
        let my := Classical.choose hmy
        have hxy' : v (t ^ (mx + my) * (x.1 * y.1)) ≤ 1 := by
          have : t ^ (mx + my) * (x.1 * y.1) = (t ^ mx * x.1) * (t ^ my * y.1) := by ring
          rw [this, Valuation.map_mul]
          exact mul_le_one' (Classical.choose_spec hmx) (Classical.choose_spec hmy)
        change emb (φ ⟨t ^ Classical.choose hmxy * (x.1 * y.1), Classical.choose_spec hmxy⟩) * _ =
          (emb (φ ⟨t ^ mx * x.1, Classical.choose_spec hmx⟩) * _) *
          (emb (φ ⟨t ^ my * y.1, Classical.choose_spec hmy⟩) * _)
        rw [hwd (x.1 * y.1) (Classical.choose hmxy) (mx + my) (Classical.choose_spec hmxy) hxy']
        have hmul_sub : (⟨t ^ (mx + my) * (x.1 * y.1), hxy'⟩ : ValRing v) =
            ⟨t ^ mx * x.1, Classical.choose_spec hmx⟩ * ⟨t ^ my * y.1, Classical.choose_spec hmy⟩ := by
          ext; change t ^ (mx + my) * (x.1 * y.1) = (t ^ mx * x.1) * (t ^ my * y.1); ring
        rw [hmul_sub, map_mul, map_mul]
        have hsing : HahnSeries.single (-((mx + my : ℕ) : ℤ)) (1 : ZMod p) =
            HahnSeries.single (-(mx : ℤ)) 1 * HahnSeries.single (-(my : ℤ)) 1 := by
          rw [HahnSeries.single_mul_single, mul_one, Nat.cast_add, neg_add]
        rw [hsing]
        ring }

theorem coarseValRingToLaurent_of_valRing
    {t : K} (ht_ne : v t ≠ 0) (ht_lt : Units.mk0 (v t) ht_ne < 1)
    (hγ_max : ∀ γ : ValGroup Γ₀, γ < 1 → γ ≤ Units.mk0 (v t) ht_ne)
    (hres : ∀ x : K, v x ≤ 1 → ∃ c : ZMod p, v (x - liftZMod K p c) < 1)
    (a : ValRing v) :
    coarseValRingToLaurent v p ht_ne ht_lt hγ_max hres
      ⟨a.1, valRing_le_valRing_coarsenValuation _ v (zpowers_uniformizer_convex ht_lt hγ_max) a.2⟩ =
      HahnSeries.ofPowerSeries ℤ (ZMod p)
        (digitPowerSeriesHom v p ht_ne (show v t < 1 from ht_lt) (fun x hx => by
          by_cases hx0 : v x = 0
          · rw [hx0]; exact zero_le
          · exact hγ_max (Units.mk0 (v x) hx0) hx) hres a) := by
  have ht_lt' : v t < 1 := ht_lt
  have ht_max : ∀ x : K, v x < 1 → v x ≤ v t := fun x hx => by
    by_cases hx0 : v x = 0
    · rw [hx0]; exact zero_le
    · exact hγ_max (Units.mk0 (v x) hx0) hx
  let φ := digitPowerSeriesHom v p ht_ne ht_lt' ht_max hres
  let emb : PowerSeries (ZMod p) →+* LaurentSeries (ZMod p) := HahnSeries.ofPowerSeries ℤ (ZMod p)
  have hm := (mem_stdCoarsen_valRing_iff v ht_ne ht_lt hγ_max a.1).mp
    (valRing_le_valRing_coarsenValuation _ v (zpowers_uniformizer_convex ht_lt hγ_max) a.2)
  change emb (φ ⟨t ^ Classical.choose hm * a.1, Classical.choose_spec hm⟩) *
    HahnSeries.single (-((Classical.choose hm : ℕ) : ℤ)) 1 = emb (φ a)
  let m := Classical.choose hm
  have heq : (⟨t ^ m * a.1, Classical.choose_spec hm⟩ : ValRing v) =
      (⟨t, ht_lt'.le⟩ : ValRing v) ^ m * a := by
    ext; simp
  rw [heq, map_mul, map_pow, map_mul, map_pow, digitPowerSeriesHom_uniformizer,
    HahnSeries.ofPowerSeries_X, HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow]
  calc HahnSeries.single (m : ℤ) (1 : ZMod p) * emb (φ a) * HahnSeries.single (-(m : ℤ)) 1
      = emb (φ a) * (HahnSeries.single (m : ℤ) 1 * HahnSeries.single (-(m : ℤ)) 1) := by ring
    _ = emb (φ a) := by
        rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one,
          HahnSeries.single_zero_one, mul_one]

theorem coarseValRingToLaurent_uniformizer
    {t : K} (ht_ne : v t ≠ 0) (ht_lt : Units.mk0 (v t) ht_ne < 1)
    (hγ_max : ∀ γ : ValGroup Γ₀, γ < 1 → γ ≤ Units.mk0 (v t) ht_ne)
    (hres : ∀ x : K, v x ≤ 1 → ∃ c : ZMod p, v (x - liftZMod K p c) < 1) :
    coarseValRingToLaurent v p ht_ne ht_lt hγ_max hres
      ⟨t, (stdCoarsen_uniformizer_eq_one v ht_ne ht_lt hγ_max).le⟩ =
      HahnSeries.single (1 : ℤ) 1 := by
  have ht_lt' : v t < 1 := ht_lt
  have h := coarseValRingToLaurent_of_valRing v p ht_ne ht_lt hγ_max hres ⟨t, ht_lt'.le⟩
  refine h.trans ?_
  rw [digitPowerSeriesHom_uniformizer, HahnSeries.ofPowerSeries_X]

theorem ker_coarseValRingToLaurent
    {t : K} (ht_ne : v t ≠ 0) (ht_lt : Units.mk0 (v t) ht_ne < 1)
    (hγ_max : ∀ γ : ValGroup Γ₀, γ < 1 → γ ≤ Units.mk0 (v t) ht_ne)
    (hres : ∀ x : K, v x ≤ 1 → ∃ c : ZMod p, v (x - liftZMod K p c) < 1) :
    RingHom.ker (coarseValRingToLaurent v p ht_ne ht_lt hγ_max hres) =
      MaxIdeal (stdCoarsen v ht_ne ht_lt hγ_max) := by
  have ht_lt' : v t < 1 := ht_lt
  have ht_max : ∀ x : K, v x < 1 → v x ≤ v t := fun x hx => by
    by_cases hx0 : v x = 0
    · rw [hx0]; exact zero_le
    · exact hγ_max (Units.mk0 (v x) hx0) hx
  let φ := digitPowerSeriesHom v p ht_ne ht_lt' ht_max hres
  ext x
  rw [RingHom.mem_ker, mem_stdCoarsen_maxIdeal_iff]
  have hm := (mem_stdCoarsen_valRing_iff v ht_ne ht_lt hγ_max x.1).mp x.2
  let m := Classical.choose hm
  let a : ValRing v := ⟨t ^ m * x.1, Classical.choose_spec hm⟩
  have hsing_ne : (HahnSeries.single (-(m : ℤ)) (1 : ZMod p)) ≠ 0 := by
    intro h0
    have := congrArg (fun s : LaurentSeries (ZMod p) => s.coeff (-(m : ℤ))) h0
    simp at this
  have hiff : coarseValRingToLaurent v p ht_ne ht_lt hγ_max hres x = 0 ↔ φ a = 0 := by
    have heval : coarseValRingToLaurent v p ht_ne ht_lt hγ_max hres x =
        HahnSeries.ofPowerSeries ℤ (ZMod p) (φ a) * HahnSeries.single (-(m : ℤ)) 1 := rfl
    rw [heval, mul_eq_zero]
    simp only [hsing_ne, or_false]
    constructor
    · intro h0
      exact HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm)
    · intro h0; rw [h0, map_zero]
  rw [hiff, ← RingHom.mem_ker, mem_ker_digitPowerSeriesHom_iff]
  constructor
  · intro hall k
    have h1 := hall (m + k)
    change v (t ^ m * x.1) ≤ v t ^ (m + k) at h1
    rw [Valuation.map_mul, Valuation.map_pow, pow_add] at h1
    have h2 := mul_le_mul_right h1 (v t ^ m)⁻¹
    rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero m ht_ne), one_mul, one_mul] at h2
  · intro hall k
    change v (t ^ m * x.1) ≤ v t ^ k
    rw [Valuation.map_mul, Valuation.map_pow]
    have h1 := hall k
    calc v t ^ m * v x.1 ≤ 1 * v t ^ k := mul_le_mul' (pow_le_one' ht_lt'.le m) h1
      _ = v t ^ k := one_mul _

theorem coarseValRingToLaurent_surjective
    {t : K} (ht_ne : v t ≠ 0) (ht_lt : Units.mk0 (v t) ht_ne < 1)
    (hγ_max : ∀ γ : ValGroup Γ₀, γ < 1 → γ ≤ Units.mk0 (v t) ht_ne)
    (hres : ∀ x : K, v x ≤ 1 → ∃ c : ZMod p, v (x - liftZMod K p c) < 1)
    (hsat : ∀ c : ℕ → ZMod p, ∃ b : ValRing v, ∀ m : ℕ,
      v ((b : K) - ∑ i ∈ Finset.range m, liftZMod K p (c i) * t ^ i) ≤ v t ^ m) :
    Function.Surjective (coarseValRingToLaurent v p ht_ne ht_lt hγ_max hres) := by
  have ht_lt' : v t < 1 := ht_lt
  have ht_max : ∀ x : K, v x < 1 → v x ≤ v t := fun x hx => by
    by_cases hx0 : v x = 0
    · rw [hx0]; exact zero_le
    · exact hγ_max (Units.mk0 (v x) hx0) hx
  let w := stdCoarsen v ht_ne ht_lt hγ_max
  let ψ := coarseValRingToLaurent v p ht_ne ht_lt hγ_max hres
  have htw : w t = 1 := stdCoarsen_uniformizer_eq_one v ht_ne ht_lt hγ_max
  have ht0 : t ≠ 0 := fun h0 => ht_ne (by simp [h0])
  have htinv_mem : t⁻¹ ∈ ValRing w := by
    rw [mem_valRing_iff, map_inv₀, htw, inv_one]
  have hψt : ψ ⟨t, htw.le⟩ = HahnSeries.single (1 : ℤ) 1 :=
    coarseValRingToLaurent_uniformizer v p ht_ne ht_lt hγ_max hres
  have hψtinv : ψ ⟨t⁻¹, htinv_mem⟩ = HahnSeries.single (-1 : ℤ) 1 := by
    have hmul : (⟨t, htw.le⟩ : ValRing w) * ⟨t⁻¹, htinv_mem⟩ = 1 := by
      ext; exact mul_inv_cancel₀ ht0
    have h1 := congrArg ψ hmul
    rw [map_mul, map_one, hψt] at h1
    calc ψ ⟨t⁻¹, htinv_mem⟩
        = HahnSeries.single (-1 : ℤ) 1 * (HahnSeries.single 1 1 * ψ ⟨t⁻¹, htinv_mem⟩) := by
          rw [← mul_assoc, HahnSeries.single_mul_single, neg_add_cancel, mul_one,
            HahnSeries.single_zero_one, one_mul]
      _ = HahnSeries.single (-1 : ℤ) 1 := by rw [h1, mul_one]
  intro f
  obtain ⟨a, ha⟩ := digitPowerSeriesHom_surjective v p ht_ne ht_lt' ht_max hres hsat
    f.powerSeriesPart
  have ha_w : a.1 ∈ ValRing w :=
    valRing_le_valRing_coarsenValuation _ v (zpowers_uniformizer_convex ht_lt hγ_max) a.2
  have hψa : ψ ⟨a.1, ha_w⟩ = HahnSeries.ofPowerSeries ℤ (ZMod p) f.powerSeriesPart := by
    rw [coarseValRingToLaurent_of_valRing, ha]
  have htpow_mem : t ^ f.order ∈ ValRing w := by
    rw [mem_valRing_iff, map_zpow₀, htw, one_zpow]
  have hψ_zpow : ∀ z : ℤ, ψ ⟨t ^ z, by rw [mem_valRing_iff, map_zpow₀, htw, one_zpow]⟩ =
      HahnSeries.single z 1 := fun z => by
    cases z with
    | ofNat n =>
      have heq : (⟨t ^ Int.ofNat n, by rw [mem_valRing_iff, map_zpow₀, htw, one_zpow]⟩ : ValRing w) =
          (⟨t, htw.le⟩ : ValRing w) ^ n := by ext; simp
      rw [heq, map_pow, hψt, HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow]
      rfl
    | negSucc n =>
      have heq : (⟨t ^ Int.negSucc n, by rw [mem_valRing_iff, map_zpow₀, htw, one_zpow]⟩ : ValRing w) =
          (⟨t⁻¹, htinv_mem⟩ : ValRing w) ^ (n + 1) := by
        ext; simp [zpow_negSucc, inv_pow]
      rw [heq, map_pow, hψtinv, HahnSeries.single_pow, nsmul_eq_mul, mul_neg_one, one_pow]
      rfl
  refine ⟨⟨t ^ f.order, htpow_mem⟩ * ⟨a.1, ha_w⟩, ?_⟩
  rw [map_mul, hψ_zpow f.order, hψa]
  exact LaurentSeries.single_order_mul_powerSeriesPart f

/-- **Coarsening Parity Theorem — Canonical Residue Field Isomorphism $k_w \simeq_{+*} \mathbb{F}_p((t))$:**
For every char-$p$ valued field $(M, v)$ with maximal uniformizer $t$, residue field $\mathbb{F}_p$,
and countable digit-realization ($\aleph_1$-saturation) — covering BOTH nonstandard
$N \succ \mathbb{F}_p((t))$ AND $\aleph_1$-saturated $H^* \succ \mathbb{F}_p(t)^h$ — the
coarsened residue field $\mathrm{ResField}(w)$ is canonically ring-isomorphic to
`LaurentSeries (ZMod p)`. -/
noncomputable def stdCoarsenResFieldEquivLaurentSeries
    {t : K} (ht_ne : v t ≠ 0) (ht_lt : Units.mk0 (v t) ht_ne < 1)
    (hγ_max : ∀ γ : ValGroup Γ₀, γ < 1 → γ ≤ Units.mk0 (v t) ht_ne)
    (hres : ∀ x : K, v x ≤ 1 → ∃ c : ZMod p, v (x - liftZMod K p c) < 1)
    (hsat : ∀ c : ℕ → ZMod p, ∃ b : ValRing v, ∀ m : ℕ,
      v ((b : K) - ∑ i ∈ Finset.range m, liftZMod K p (c i) * t ^ i) ≤ v t ^ m) :
    ResField (stdCoarsen v ht_ne ht_lt hγ_max) ≃+* LaurentSeries (ZMod p) :=
  (Ideal.quotEquivOfEq (ker_coarseValRingToLaurent v p ht_ne ht_lt hγ_max hres).symm).trans
    (RingHom.quotientKerEquivOfSurjective
      (coarseValRingToLaurent_surjective v p ht_ne ht_lt hγ_max hres hsat))

theorem stdCoarsenResFieldEquivLaurentSeries_uniformizer
    {t : K} (ht_ne : v t ≠ 0) (ht_lt : Units.mk0 (v t) ht_ne < 1)
    (hγ_max : ∀ γ : ValGroup Γ₀, γ < 1 → γ ≤ Units.mk0 (v t) ht_ne)
    (hres : ∀ x : K, v x ≤ 1 → ∃ c : ZMod p, v (x - liftZMod K p c) < 1)
    (hsat : ∀ c : ℕ → ZMod p, ∃ b : ValRing v, ∀ m : ℕ,
      v ((b : K) - ∑ i ∈ Finset.range m, liftZMod K p (c i) * t ^ i) ≤ v t ^ m) :
    stdCoarsenResFieldEquivLaurentSeries v p ht_ne ht_lt hγ_max hres hsat
      (resMap (stdCoarsen v ht_ne ht_lt hγ_max)
        ⟨t, (stdCoarsen_uniformizer_eq_one v ht_ne ht_lt hγ_max).le⟩) =
      HahnSeries.single (1 : ℤ) 1 := by
  simp only [stdCoarsenResFieldEquivLaurentSeries, resMap]
  change (RingHom.quotientKerEquivOfSurjective
    (coarseValRingToLaurent_surjective v p ht_ne ht_lt hγ_max hres hsat))
    (Ideal.Quotient.mk _ ⟨t, (stdCoarsen_uniformizer_eq_one v ht_ne ht_lt hγ_max).le⟩) =
    HahnSeries.single (1 : ℤ) 1
  rw [RingHom.quotientKerEquivOfSurjective_apply_mk]
  exact coarseValRingToLaurent_uniformizer v p ht_ne ht_lt hγ_max hres

end DigitExtraction

end CoarseningParity

/-! ## Section 2: Cartier $\lambda$-Orthogonality, Coarse Compatibility & Coefficient Fields -/

section CartierAndCoeffFields

variable {K : Type u} [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]

/-- **Cartier Valuation Orthogonality (Lower Bound):**
Whenever $v(t)^0, \dots, v(t)^{p-1}$ lie in distinct cosets of $\Gamma_v^p$, every summand
$c_j^p t^j$ has valuation at most the valuation of the full Cartier sum $\sum_{j < p} c_j^p t^j$. -/
theorem val_cartier_orthogonality_le (v : Valuation K Γ₀) (p : ℕ) [hp : Fact p.Prime]
    {t : K}
    (hcoset : ∀ (i j : Fin p) (a b : K), a ≠ 0 → b ≠ 0 →
      v a ^ p * v t ^ (i : ℕ) = v b ^ p * v t ^ (j : ℕ) → i = j)
    (c : Fin p → K) (j₀ : Fin p) :
    v (c j₀) ^ p * v t ^ (j₀ : ℕ) ≤ v (∑ i : Fin p, c i ^ p * t ^ (i : ℕ)) := by
  have hp_pos : 0 < p := hp.out.pos
  have hne_univ : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp_pos⟩, Finset.mem_univ _⟩
  obtain ⟨jmax, _, hjmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin p))
    (fun i : Fin p => v (c i) ^ p * v t ^ (i : ℕ)) hne_univ
  by_cases hzero : v (c jmax) ^ p * v t ^ (jmax : ℕ) = 0
  · have h0 : v (c j₀) ^ p * v t ^ (j₀ : ℕ) = 0 :=
      le_zero_iff.mp ((hjmax j₀ (Finset.mem_univ j₀)).trans hzero.le)
    rw [h0]
    exact zero_le
  · have hmax_pos : 0 < v (c jmax) ^ p * v t ^ (jmax : ℕ) := zero_lt_iff.mpr hzero
    have hcjmax_ne : c jmax ≠ 0 := by
      intro h0
      rw [h0, Valuation.map_zero, zero_pow hp_pos.ne', zero_mul] at hzero
      exact hzero rfl
    have hstrict : ∀ i ∈ (Finset.univ : Finset (Fin p)).erase jmax,
        v (c i ^ p * t ^ (i : ℕ)) < v (c jmax ^ p * t ^ (jmax : ℕ)) := by
      intro i hi
      have hne : i ≠ jmax := Finset.ne_of_mem_erase hi
      rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
        Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
      refine lt_of_le_of_ne (hjmax i (Finset.mem_univ i)) fun heq => ?_
      have hci_ne : c i ≠ 0 := by
        intro h0
        rw [h0, Valuation.map_zero, zero_pow hp_pos.ne', zero_mul] at heq
        exact hzero heq.symm
      exact hne (hcoset i jmax (c i) (c jmax) hci_ne hcjmax_ne heq)
    have hsplit : ∑ i : Fin p, c i ^ p * t ^ (i : ℕ) =
        c jmax ^ p * t ^ (jmax : ℕ) +
          ∑ i ∈ (Finset.univ : Finset (Fin p)).erase jmax, c i ^ p * t ^ (i : ℕ) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ jmax)).symm
    have hrest_lt : v (∑ i ∈ (Finset.univ : Finset (Fin p)).erase jmax, c i ^ p * t ^ (i : ℕ)) <
        v (c jmax ^ p * t ^ (jmax : ℕ)) := by
      refine val_sum_lt_of_forall v _ _ ?_ hstrict
      simpa [Valuation.map_mul, Valuation.map_pow] using hmax_pos
    rw [hsplit, v.map_add_of_distinct_val hrest_lt.ne', max_eq_left hrest_lt.le,
      Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
    exact hjmax j₀ (Finset.mem_univ j₀)

/-- **Exact Maximum Achievement for Cartier Expansions:**
The valuation of $\sum_{j < p} c_j^p t^j$ is literally equal to $\max_j (v(c_j)^p v(t)^j)$. -/
theorem val_cartier_eq_exists_max (v : Valuation K Γ₀) (p : ℕ) [hp : Fact p.Prime]
    {t : K}
    (hcoset : ∀ (i j : Fin p) (a b : K), a ≠ 0 → b ≠ 0 →
      v a ^ p * v t ^ (i : ℕ) = v b ^ p * v t ^ (j : ℕ) → i = j)
    (c : Fin p → K) :
    ∃ j : Fin p, v (∑ i : Fin p, c i ^ p * t ^ (i : ℕ)) = v (c j) ^ p * v t ^ (j : ℕ) := by
  have hp_pos : 0 < p := hp.out.pos
  have hne_univ : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp_pos⟩, Finset.mem_univ _⟩
  obtain ⟨jmax, _, hjmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin p))
    (fun i : Fin p => v (c i) ^ p * v t ^ (i : ℕ)) hne_univ
  refine ⟨jmax, le_antisymm ?_ (val_cartier_orthogonality_le v p hcoset c jmax)⟩
  refine val_sum_le_of_forall v _ _ fun i _ => ?_
  rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
  exact hjmax i (Finset.mem_univ i)

/-- **Uniqueness of Cartier $\lambda$-Coordinates:**
In characteristic $p$, $p$-independence of $\{1, t, \dots, t^{p-1}\}$ follows immediately from
Cartier valuation orthogonality. -/
theorem cartier_unique (v : Valuation K Γ₀) (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    {t : K} (ht_ne : v t ≠ 0)
    (hcoset : ∀ (i j : Fin p) (a b : K), a ≠ 0 → b ≠ 0 →
      v a ^ p * v t ^ (i : ℕ) = v b ^ p * v t ^ (j : ℕ) → i = j)
    {c d : Fin p → K}
    (heq : ∑ i : Fin p, c i ^ p * t ^ (i : ℕ) = ∑ i : Fin p, d i ^ p * t ^ (i : ℕ)) :
    c = d := by
  have hsub : ∑ i : Fin p, (c i - d i) ^ p * t ^ (i : ℕ) = 0 := by
    have : ∀ i : Fin p, (c i - d i) ^ p * t ^ (i : ℕ) =
        c i ^ p * t ^ (i : ℕ) - d i ^ p * t ^ (i : ℕ) := fun i => by
      rw [sub_pow_char, sub_mul]
    simp only [this, Finset.sum_sub_distrib, heq, sub_self]
  funext j
  have hle := val_cartier_orthogonality_le v p hcoset (fun i => c i - d i) j
  rw [hsub, Valuation.map_zero] at hle
  have hzero : v (c j - d j) ^ p * v t ^ (j : ℕ) = 0 := le_zero_iff.mp hle
  rcases mul_eq_zero.mp hzero with hcp | ht0
  · have h0 : v (c j - d j) = 0 := eq_zero_of_pow_eq_zero hcp
    exact sub_eq_zero.mp ((Valuation.zero_iff v).mp h0)
  · exact absurd ht0 (pow_ne_zero _ ht_ne)

private lemma pow_lt_one_of_lt_one_g0 {γ : Γ₀} (hγ : γ < 1) : ∀ {k : ℕ}, k ≠ 0 → γ ^ k < 1 := by
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  clear hk
  induction d with
  | zero => simpa using hγ
  | succ d ih =>
    rw [pow_succ]
    have h1 : γ ^ (d + 1) * γ ≤ 1 * γ := mul_le_mul_left ih.le γ
    rw [one_mul] at h1
    exact h1.trans_lt hγ

/-- **Fine Integrality Criterion for Cartier Coordinates:**
$\sum_{j < p} c_j^p t^j \in \mathcal{O}_v \iff \forall j, c_j \in \mathcal{O}_v$. -/
theorem cartier_mem_valRing_iff (v : Valuation K Γ₀) (p : ℕ) [hp : Fact p.Prime]
    {t : K} (ht_ne : v t ≠ 0) (ht_lt : v t < 1)
    (ht_max : ∀ x : K, v x < 1 → v x ≤ v t)
    (hcoset : ∀ (i j : Fin p) (a b : K), a ≠ 0 → b ≠ 0 →
      v a ^ p * v t ^ (i : ℕ) = v b ^ p * v t ^ (j : ℕ) → i = j)
    (c : Fin p → K) :
    (∑ i : Fin p, c i ^ p * t ^ (i : ℕ)) ∈ ValRing v ↔ ∀ j : Fin p, c j ∈ ValRing v := by
  constructor
  · intro hx j
    change v (c j) ≤ 1
    by_contra hgt
    push Not at hgt
    have hcj0 : c j ≠ 0 := fun h0 => by
      rw [h0, Valuation.map_zero] at hgt
      exact not_lt_of_ge (zero_le : (0 : Γ₀) ≤ 1) hgt
    have hinv_lt : v (c j)⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ hgt
    have hinv_le : v (c j)⁻¹ ≤ v t := ht_max _ hinv_lt
    have hv_ge : (v t)⁻¹ ≤ v (c j) := by
      rw [map_inv₀] at hinv_le
      have hpos_c : 0 < v (c j) := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hcj0)
      have h1 := mul_le_mul_left hinv_le (v (c j))
      rw [inv_mul_cancel₀ hpos_c.ne'] at h1
      have h2 := mul_le_mul_right h1 (v t)⁻¹
      rwa [mul_one, ← mul_assoc, inv_mul_cancel₀ ht_ne, one_mul] at h2
    have hterm_gt : 1 < v (c j) ^ p * v t ^ (j : ℕ) := by
      have hp_pow : ((v t)⁻¹) ^ p ≤ v (c j) ^ p := pow_le_pow_left' hv_ge p
      have hmul := mul_le_mul_left hp_pow (v t ^ (j : ℕ))
      have hpos : 0 < v t := zero_lt_iff.mpr ht_ne
      have hlt_pow : v t ^ p < v t ^ (j : ℕ) := by
        let jn : ℕ := j.1
        have hjn : jn < p := j.2
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hjn
        change v t ^ p < v t ^ jn
        have hpow_eq : v t ^ p = v t ^ jn * v t ^ (d + 1) := by
          rw [← pow_add, show jn + (d + 1) = p by omega]
        rw [hpow_eq]
        have hlt1 : v t ^ (d + 1) < 1 := pow_lt_one_of_lt_one_g0 ht_lt (Nat.succ_ne_zero d)
        calc v t ^ jn * v t ^ (d + 1)
            < v t ^ jn * 1 := mul_lt_mul_of_pos_left hlt1 (pow_pos hpos jn)
          _ = v t ^ jn := mul_one _
      have h1_lt : 1 < ((v t)⁻¹) ^ p * v t ^ (j : ℕ) := by
        rw [inv_pow]
        have h := mul_lt_mul_of_pos_left hlt_pow (inv_pos.mpr (pow_pos hpos p))
        rwa [inv_mul_cancel₀ (pow_ne_zero p ht_ne)] at h
      exact h1_lt.trans_le hmul
    have hle := (val_cartier_orthogonality_le v p hcoset c j).trans hx
    exact not_lt_of_ge hle hterm_gt
  · intro hall
    refine val_sum_le_of_forall v _ _ fun i _ => ?_
    rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
    exact mul_le_one' (pow_le_one' (hall i) p) (pow_le_one' ht_lt.le _)

/-- **Coarse Valuation Ring Compatibility for Cartier Coordinates:**
$\sum_{j < p} c_j^p t^j \in \mathcal{O}_w \iff \forall j, c_j \in \mathcal{O}_w$. -/
theorem cartier_mem_stdCoarsen_valRing_iff (v : Valuation K Γ₀) (p : ℕ) [hp : Fact p.Prime]
    {t : K} (ht_ne : v t ≠ 0) (ht_lt : Units.mk0 (v t) ht_ne < 1)
    (hγ_max : ∀ γ : ValGroup Γ₀, γ < 1 → γ ≤ Units.mk0 (v t) ht_ne)
    (hcoset : ∀ (i j : Fin p) (a b : K), a ≠ 0 → b ≠ 0 →
      v a ^ p * v t ^ (i : ℕ) = v b ^ p * v t ^ (j : ℕ) → i = j)
    (c : Fin p → K) :
    (∑ i : Fin p, c i ^ p * t ^ (i : ℕ)) ∈ ValRing (stdCoarsen v ht_ne ht_lt hγ_max) ↔
      ∀ j : Fin p, c j ∈ ValRing (stdCoarsen v ht_ne ht_lt hγ_max) := by
  let w := stdCoarsen v ht_ne ht_lt hγ_max
  let hΔ := zpowers_uniformizer_convex ht_lt hγ_max
  have hwt : w t = 1 := stdCoarsen_uniformizer_eq_one v ht_ne ht_lt hγ_max
  constructor
  · intro hx j
    change w (c j) ≤ 1
    have hterm : w (c j ^ p * t ^ (j : ℕ)) ≤ w (∑ i : Fin p, c i ^ p * t ^ (i : ℕ)) := by
      change coarseValMap _ hΔ (v (c j ^ p * t ^ (j : ℕ))) ≤
        coarseValMap _ hΔ (v (∑ i : Fin p, c i ^ p * t ^ (i : ℕ)))
      refine coarseValMap_mono _ hΔ ?_
      rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
      exact val_cartier_orthogonality_le v p hcoset c j
    have hpow : w (c j) ^ p ≤ 1 := by
      have h1 := hterm.trans hx
      rwa [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hwt, one_pow, mul_one] at h1
    exact le_one_of_pow_le_one_val hp.out.ne_zero hpow
  · intro hall
    refine val_sum_le_of_forall w _ _ fun i _ => ?_
    rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hwt, one_pow, mul_one]
    exact pow_le_one' (hall i) p

/-- **Coarse Maximal Ideal Compatibility for Cartier Coordinates:**
$w(\sum_{j < p} c_j^p t^j) < 1 \iff \forall j, w(c_j) < 1$. -/
theorem cartier_mem_stdCoarsen_maxIdeal_iff (v : Valuation K Γ₀) (p : ℕ) [hp : Fact p.Prime]
    {t : K} (ht_ne : v t ≠ 0) (ht_lt : Units.mk0 (v t) ht_ne < 1)
    (hγ_max : ∀ γ : ValGroup Γ₀, γ < 1 → γ ≤ Units.mk0 (v t) ht_ne)
    (hcoset : ∀ (i j : Fin p) (a b : K), a ≠ 0 → b ≠ 0 →
      v a ^ p * v t ^ (i : ℕ) = v b ^ p * v t ^ (j : ℕ) → i = j)
    (c : Fin p → K) :
    stdCoarsen v ht_ne ht_lt hγ_max (∑ i : Fin p, c i ^ p * t ^ (i : ℕ)) < 1 ↔
      ∀ j : Fin p, stdCoarsen v ht_ne ht_lt hγ_max (c j) < 1 := by
  let w := stdCoarsen v ht_ne ht_lt hγ_max
  let hΔ := zpowers_uniformizer_convex ht_lt hγ_max
  have hwt : w t = 1 := stdCoarsen_uniformizer_eq_one v ht_ne ht_lt hγ_max
  constructor
  · intro hx j
    have hterm : w (c j ^ p * t ^ (j : ℕ)) ≤ w (∑ i : Fin p, c i ^ p * t ^ (i : ℕ)) := by
      change coarseValMap _ hΔ (v (c j ^ p * t ^ (j : ℕ))) ≤
        coarseValMap _ hΔ (v (∑ i : Fin p, c i ^ p * t ^ (i : ℕ)))
      refine coarseValMap_mono _ hΔ ?_
      rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
      exact val_cartier_orthogonality_le v p hcoset c j
    have hpow : w (c j) ^ p < 1 := by
      have h1 := hterm.trans_lt hx
      rwa [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hwt, one_pow, mul_one] at h1
    by_contra hge
    push Not at hge
    have : (1 : _) ≤ w (c j) ^ p := one_le_pow₀ hge
    exact not_lt_of_ge this hpow
  · intro hall
    refine val_sum_lt_of_forall w _ _ zero_lt_one fun i _ => ?_
    rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hwt, one_pow, mul_one]
    exact pow_lt_one_of_lt_one_g0 (hall i) hp.out.ne_zero

/-- **Commutation of Cartier Coordinates with the Coarsened Residue Map $\mathrm{res}_w$:**
If $x = \sum_{j < p} c_j^p t^j \in \mathcal{O}_w$, then each $c_j \in \mathcal{O}_w$ and
$\mathrm{res}_w(x) = \sum_{j < p} \mathrm{res}_w(c_j)^p \mathrm{res}_w(t)^j$ in $k_w$. -/
theorem resMap_cartier_compat (v : Valuation K Γ₀) (p : ℕ) [hp : Fact p.Prime]
    {t : K} (ht_ne : v t ≠ 0) (ht_lt : Units.mk0 (v t) ht_ne < 1)
    (hγ_max : ∀ γ : ValGroup Γ₀, γ < 1 → γ ≤ Units.mk0 (v t) ht_ne)
    (hcoset : ∀ (i j : Fin p) (a b : K), a ≠ 0 → b ≠ 0 →
      v a ^ p * v t ^ (i : ℕ) = v b ^ p * v t ^ (j : ℕ) → i = j)
    (c : Fin p → K)
    (hx : (∑ i : Fin p, c i ^ p * t ^ (i : ℕ)) ∈ ValRing (stdCoarsen v ht_ne ht_lt hγ_max)) :
    let w := stdCoarsen v ht_ne ht_lt hγ_max
    let hc := (cartier_mem_stdCoarsen_valRing_iff v p ht_ne ht_lt hγ_max hcoset c).mp hx
    resMap w ⟨∑ i : Fin p, c i ^ p * t ^ (i : ℕ), hx⟩ =
      ∑ i : Fin p, (resMap w ⟨c i, hc i⟩) ^ p *
        (resMap w ⟨t, (stdCoarsen_uniformizer_eq_one v ht_ne ht_lt hγ_max).le⟩) ^ (i : ℕ) := by
  intro w hc
  have heq : (⟨∑ i : Fin p, c i ^ p * t ^ (i : ℕ), hx⟩ : ValRing w) =
      ∑ i : Fin p, (⟨c i, hc i⟩ : ValRing w) ^ p *
        (⟨t, (stdCoarsen_uniformizer_eq_one v ht_ne ht_lt hγ_max).le⟩ : ValRing w) ^ (i : ℕ) := by
    apply Subtype.ext
    change ∑ i : Fin p, c i ^ p * t ^ (i : ℕ) =
      (ValRing w).subtype (∑ i : Fin p, (⟨c i, hc i⟩ : ValRing w) ^ p *
        (⟨t, (stdCoarsen_uniformizer_eq_one v ht_ne ht_lt hγ_max).le⟩ : ValRing w) ^ (i : ℕ))
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [heq, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, map_pow]

/-- **Coefficient Field Automatic Relative Algebraic Closure:**
In ANY valued field `(K, w)`, any coefficient subfield `K₀ ≤ K` (trivial `w` on `K₀` and
`resMap w` maps `K₀` onto `ResField w`) is automatically relatively algebraically closed in `K`.
Applies directly to $\sigma(\mathbb{F}_p((t))) \subseteq \mathcal{O}_{H^*, w}$. -/
theorem relAlgClosed_coeffField_of_resMap_surj (w : Valuation K Γ₀) (K₀ : Subfield K)
    (htriv : ∀ a ∈ K₀, a ≠ 0 → w a = 1)
    (hsurj : ∀ y : ResField w, ∃ a ∈ K₀, ∃ ha : a ∈ ValRing w, resMap w ⟨a, ha⟩ = y)
    {u : K} (halg : ∃ f : Polynomial K₀, f ≠ 0 ∧ Polynomial.aeval u f = 0) :
    u ∈ K₀ := by
  have hlt_zero : ∀ z : K, w z < 1 → (∃ g : Polynomial K₀, g ≠ 0 ∧ Polynomial.aeval z g = 0) →
      z = 0 := by
    intro z hz ⟨g, hg0, hgz⟩
    by_contra hz0
    have hz_pos : 0 < w z := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hz0)
    let k := g.natTrailingDegree
    have hk_ne : g.coeff k ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hg0
    have hlead : w ((g.coeff k : K) * z ^ k) = w z ^ k := by
      rw [Valuation.map_mul, Valuation.map_pow, htriv (g.coeff k : K) (g.coeff k).2
        (by exact_mod_cast hk_ne), one_mul]
    have hsplit : Polynomial.aeval z g =
        (g.coeff k : K) * z ^ k +
          ∑ i ∈ g.support.erase k, (g.coeff i : K) * z ^ i := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      have hk_mem : k ∈ g.support := Polynomial.mem_support_iff.mpr hk_ne
      exact (Finset.add_sum_erase _ _ hk_mem).symm
    have hrest_lt : w (∑ i ∈ g.support.erase k, (g.coeff i : K) * z ^ i) <
        w ((g.coeff k : K) * z ^ k) := by
      rw [hlead]
      refine val_sum_lt_of_forall w _ _ (pow_pos hz_pos k) fun i hi => ?_
      have hi_mem : i ∈ g.support := Finset.mem_of_mem_erase hi
      have hi_ne : i ≠ k := Finset.ne_of_mem_erase hi
      have hi_ge : k ≤ i := Polynomial.natTrailingDegree_le_of_ne_zero
        (Polynomial.mem_support_iff.mp hi_mem)
      have hi_gt : k < i := lt_of_le_of_ne hi_ge hi_ne.symm
      rw [Valuation.map_mul, Valuation.map_pow, htriv (g.coeff i : K) (g.coeff i).2
        (by exact_mod_cast Polynomial.mem_support_iff.mp hi_mem), one_mul]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hi_gt
      have hpow_eq : w z ^ i = w z ^ k * w z ^ (d + 1) := by
        rw [← pow_add, show k + (d + 1) = i by omega]
      rw [hpow_eq]
      have hd_lt : w z ^ (d + 1) < 1 := pow_lt_one_of_lt_one_g0 hz (Nat.succ_ne_zero d)
      calc w z ^ k * w z ^ (d + 1)
          < w z ^ k * 1 := mul_lt_mul_of_pos_left hd_lt (pow_pos hz_pos k)
        _ = w z ^ k := mul_one _
    have hval_eval : w (Polynomial.aeval z g) = w z ^ k := by
      rw [hsplit, w.map_add_of_distinct_val hrest_lt.ne', max_eq_left hrest_lt.le, hlead]
    rw [hgz, Valuation.map_zero] at hval_eval
    exact (pow_ne_zero k hz_pos.ne') hval_eval.symm
  rcases lt_trichotomy (w u) 1 with hlt | heq | hgt
  · rw [hlt_zero u hlt halg]
    exact K₀.zero_mem
  · obtain ⟨c, hcK0, hcV, hres_eq⟩ := hsurj (resMap w ⟨u, heq.le⟩)
    have hdiff_lt : w (u - c) < 1 := by
      have h0 : resMap w (⟨u, heq.le⟩ - ⟨c, hcV⟩) = 0 := by
        rw [map_sub, hres_eq, sub_self]
      exact (resMap_eq_zero_iff w _).mp h0
    have hdiff_alg : ∃ g : Polynomial K₀, g ≠ 0 ∧ Polynomial.aeval (u - c) g = 0 := by
      rcases halg with ⟨f, hf0, hfu⟩
      let c₀ : K₀ := ⟨c, hcK0⟩
      refine ⟨f.comp (Polynomial.X + Polynomial.C c₀), ?_, ?_⟩
      · intro h0
        have hcomp : (f.comp (Polynomial.X + Polynomial.C c₀)).comp
            (Polynomial.X - Polynomial.C c₀) = f := by
          rw [Polynomial.comp_assoc]
          have hlin : (Polynomial.X + Polynomial.C c₀).comp (Polynomial.X - Polynomial.C c₀) =
              Polynomial.X := by
            simp [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
          rw [hlin, Polynomial.comp_X]
        rw [h0, Polynomial.zero_comp] at hcomp
        exact hf0 hcomp.symm
      · rw [Polynomial.aeval_comp]
        have harg : Polynomial.aeval (u - c) (Polynomial.X + Polynomial.C c₀) = u := by
          simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C]
          change (u - c) + c = u
          ring
        rw [harg, hfu]
    have huc0 := hlt_zero (u - c) hdiff_lt hdiff_alg
    have hu_eq : u = c := sub_eq_zero.mp huc0
    rw [hu_eq]
    exact hcK0
  · exfalso
    have hu0 : u ≠ 0 := fun h0 => by
      rw [h0, Valuation.map_zero] at hgt
      exact not_lt_of_ge (zero_le : (0 : Γ₀) ≤ 1) hgt
    have hinv_lt : w u⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ hgt
    have hinv_alg : ∃ g : Polynomial K₀, g ≠ 0 ∧ Polynomial.aeval u⁻¹ g = 0 := by
      rcases halg with ⟨f, hf0, hfu⟩
      let g : Polynomial K₀ :=
        ∑ i ∈ Finset.range (f.natDegree + 1),
          Polynomial.C (f.coeff i) * Polynomial.X ^ (f.natDegree - i)
      have hg_ne : g ≠ 0 := by
        intro hg0
        have h0 := congrArg (fun q : Polynomial K₀ => q.coeff 0) hg0
        have hcs : g.coeff 0 = ∑ i ∈ Finset.range (f.natDegree + 1),
            (Polynomial.C (f.coeff i) * Polynomial.X ^ (f.natDegree - i)).coeff 0 :=
          map_sum (Polynomial.lcoeff K₀ 0) _ _
        rw [Polynomial.coeff_zero, hcs] at h0
        have hsum0 : ∑ i ∈ Finset.range (f.natDegree + 1),
            (Polynomial.C (f.coeff i) * Polynomial.X ^ (f.natDegree - i)).coeff 0 =
            f.leadingCoeff := by
          rw [Finset.sum_eq_single f.natDegree]
          · rw [Nat.sub_self, pow_zero, mul_one, Polynomial.coeff_C_zero, Polynomial.leadingCoeff]
          · intro i hi hne
            have hi_lt : i < f.natDegree := lt_of_le_of_ne
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
            have hpos : f.natDegree - i ≠ 0 := by omega
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              ite_eq_right_iff.mpr (fun h => absurd h.symm hpos), mul_zero]
          · intro hnot
            exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
        rw [hsum0] at h0
        exact Polynomial.leadingCoeff_ne_zero.mpr hf0 h0
      refine ⟨g, hg_ne, ?_⟩
      have hd : u ^ f.natDegree * Polynomial.aeval u⁻¹ g = Polynomial.aeval u f := by
        simp only [g, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
          Finset.mul_sum]
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_le : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hpow : u ^ f.natDegree * (u⁻¹) ^ (f.natDegree - i) = u ^ i := by
          rw [inv_pow]
          have h1 : u ^ i * u ^ (f.natDegree - i) = u ^ f.natDegree := by
            rw [← pow_add, Nat.add_sub_of_le hi_le]
          rw [← h1, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hu0), mul_one]
        calc u ^ f.natDegree * ((algebraMap K₀ K) (f.coeff i) * u⁻¹ ^ (f.natDegree - i))
            = (algebraMap K₀ K) (f.coeff i) * (u ^ f.natDegree * u⁻¹ ^ (f.natDegree - i)) := by ring
          _ = (algebraMap K₀ K) (f.coeff i) * u ^ i := by rw [hpow]
      have hzero : u ^ f.natDegree * Polynomial.aeval u⁻¹ g = 0 := hd.trans hfu
      exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ hu0)
    exact inv_ne_zero hu0 (hlt_zero u⁻¹ hinv_lt hinv_alg)

end CartierAndCoeffFields

/-! ## Section 3: General Degree-$p$ Ferocious Polynomials & Exact Derivative Non-Cancellation -/

section FerociousDegreeP

variable {K : Type u} [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]

/-- **Irreducibility of $X^p - c$ when $c \notin k^p$:**
Unconditional proof over any field `k` of prime characteristic `p` using splitting field + Bézout. -/
theorem irreducible_X_pow_prime_sub_C {k : Type*} [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    {c : k} (hnotpow : ∀ y : k, y ^ p ≠ c) :
    Irreducible (Polynomial.X ^ p - Polynomial.C c) := by
  let f : Polynomial k := Polynomial.X ^ p - Polynomial.C c
  have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C c hp.out.ne_zero
  have hf_deg : f.natDegree = p := Polynomial.natDegree_X_pow_sub_C c
  have hc_ne : c ≠ 0 := fun h0 => hnotpow 0 (by rw [zero_pow hp.out.ne_zero, h0])
  rw [irreducible_iff]
  refine ⟨fun hu => ?_, fun g h hfact => ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [hf_deg] at this
    exact hp.out.ne_zero this
  · change f = g * h at hfact
    by_contra hneither
    push Not at hneither
    rcases hneither with ⟨hg_nu, hh_nu⟩
    have hg0 : g ≠ 0 := fun h0 => hf_monic.ne_zero (by rw [hfact, h0, zero_mul])
    have hh0 : h ≠ 0 := fun h0 => hf_monic.ne_zero (by rw [hfact, h0, mul_zero])
    have hdeg_g : 1 ≤ g.natDegree := by
      by_contra hlt
      have h0 : g.natDegree = 0 := by omega
      exact hg_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hg0, h0]; rfl))
    have hdeg_h : 1 ≤ h.natDegree := by
      by_contra hlt
      have h0 : h.natDegree = 0 := by omega
      exact hh_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hh0, h0]; rfl))
    have hdeg_sum : g.natDegree + h.natDegree = p := by
      have := congrArg Polynomial.natDegree hfact
      rw [hf_deg, Polynomial.natDegree_mul hg0 hh0] at this
      exact this.symm
    have hdegp : g.natDegree < p := by omega
    let g₁ : Polynomial k := Polynomial.C (g.leadingCoeff)⁻¹ * g
    have hg₁_monic : g₁.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg0)]
    have hg₁_deg : g₁.natDegree = g.natDegree :=
      Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg0))
    have hg₁_dvd : g₁ ∣ f := by
      refine ⟨Polynomial.C g.leadingCoeff * h, ?_⟩
      simp only [g₁]
      calc f = g * h := hfact
        _ = (Polynomial.C g.leadingCoeff⁻¹ * Polynomial.C g.leadingCoeff) * (g * h) := by
            rw [← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg0), map_one,
              one_mul]
        _ = Polynomial.C g.leadingCoeff⁻¹ * g * (Polynomial.C g.leadingCoeff * h) := by ring
    let L := Polynomial.SplittingField f
    let ι : k →+* L := algebraMap k L
    have : CharP L p := charP_of_injective_ringHom ι.injective p
    have hsplit : Polynomial.Splits (f.map ι) := Polynomial.SplittingField.splits f
    have hdegL : (f.map ι).natDegree = p := by
      rw [Polynomial.natDegree_map_eq_of_injective ι.injective, hf_deg]
    obtain ⟨α, hα⟩ := hsplit.exists_eval_eq_zero
      (Polynomial.degree_ne_of_natDegree_ne (by rw [hdegL]; exact hp.out.ne_zero))
    have hα_pow : α ^ p = ι c := by
      have : (f.map ι).eval α = α ^ p - ι c := by simp [f]
      rw [this, sub_eq_zero] at hα
      exact hα
    have hα_ne : α ≠ 0 := fun h0 => by
      rw [h0, zero_pow hp.out.ne_zero] at hα_pow
      exact hc_ne (ι.injective (hα_pow.symm.trans (map_zero ι).symm))
    have hfL : f.map ι = (Polynomial.X - Polynomial.C α) ^ p := by
      rw [sub_pow_char, ← Polynomial.C_pow, hα_pow]
      simp [f]
    have hgL_dvd : g₁.map ι ∣ (Polynomial.X - Polynomial.C α) ^ p := by
      rw [← hfL]
      exact Polynomial.map_dvd ι hg₁_dvd
    have hprime : Prime (Polynomial.X - Polynomial.C α : Polynomial L) :=
      (Polynomial.irreducible_X_sub_C α).prime
    obtain ⟨m, _, hassoc⟩ := (dvd_prime_pow hprime p).mp hgL_dvd
    have hgL_monic : (g₁.map ι).Monic := hg₁_monic.map ι
    have hlin_monic : ((Polynomial.X - Polynomial.C α : Polynomial L) ^ m).Monic :=
      (Polynomial.monic_X_sub_C α).pow m
    have hgL_eq : g₁.map ι = (Polynomial.X - Polynomial.C α) ^ m :=
      Polynomial.eq_of_monic_of_associated hgL_monic hlin_monic hassoc
    have hm_eq : m = g₁.natDegree := by
      have h1 := congrArg Polynomial.natDegree hgL_eq
      rw [Polynomial.natDegree_map_eq_of_injective ι.injective,
        Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at h1
      exact h1.symm
    subst hm_eq
    have hcoeff0 := congrArg (fun q : Polynomial L => q.eval 0) hgL_eq
    simp only [Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub] at hcoeff0
    have hpow_d : α ^ g₁.natDegree = ι ((-1 : k) ^ g₁.natDegree * g₁.coeff 0) := by
      rw [neg_eq_neg_one_mul, mul_pow] at hcoeff0
      have hsign : (-1 : L) ^ g₁.natDegree * ((-1 : L) ^ g₁.natDegree * α ^ g₁.natDegree) =
          α ^ g₁.natDegree := by
        rw [← mul_assoc, ← mul_pow]; norm_num
      rw [← hsign, ← hcoeff0, map_mul, map_pow, map_neg, map_one]
    have hcop : Nat.Coprime g₁.natDegree p :=
      (hp.out.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
    let r : ℤ := Nat.gcdA g₁.natDegree p
    let s : ℤ := Nat.gcdB g₁.natDegree p
    have hbez : (g₁.natDegree : ℤ) * r + (p : ℤ) * s = 1 := by
      have h := Nat.gcd_eq_gcd_ab g₁.natDegree p
      rw [hcop.gcd_eq_one] at h
      simpa [r, s, mul_comm] using h.symm
    let y : k := ((-1 : k) ^ g₁.natDegree * g₁.coeff 0) ^ r * c ^ s
    have hιy : ι y = α := by
      dsimp only [y]
      rw [map_mul, map_zpow₀, map_zpow₀, ← hpow_d, ← hα_pow, ← zpow_natCast α g₁.natDegree,
        ← zpow_natCast α p, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hα_ne, hbez, zpow_one]
    have hyp : y ^ p = c := by
      apply ι.injective
      rw [map_pow, hιy, hα_pow]
    exact hnotpow y hyp

/-- Helper: Valuation Gauss lemma scaling — any nonzero polynomial over a valued field `K` can be
scaled by a nonzero constant so all coefficients lie in `ValRing w` and at least one coefficient is
a unit (`w = 1`). -/
private lemma exists_primitive_scale (w : Valuation K Γ₀) {g : Polynomial K} (hg : g ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ (∀ i, w (a * g.coeff i) ≤ 1) ∧ (∃ i, w (a * g.coeff i) = 1) := by
  have hsupp : g.support.Nonempty := Polynomial.support_nonempty.mpr hg
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image g.support (fun i => w (g.coeff i)) hsupp
  have hc0 : g.coeff i₀ ≠ 0 := Polynomial.mem_support_iff.mp hi₀
  refine ⟨(g.coeff i₀)⁻¹, inv_ne_zero hc0, ?_, ⟨i₀, ?_⟩⟩
  · intro i
    rw [Valuation.map_mul, map_inv₀]
    by_cases hi : i ∈ g.support
    · have hle := hmax i hi
      have := mul_le_mul_right hle (w (g.coeff i₀))⁻¹
      rwa [inv_mul_cancel₀ ((Valuation.ne_zero_iff w).mpr hc0)] at this
    · rw [Polynomial.notMem_support_iff.mp hi, Valuation.map_zero, mul_zero]
      exact zero_le
  · rw [Valuation.map_mul, map_inv₀, inv_mul_cancel₀ ((Valuation.ne_zero_iff w).mpr hc0)]

/-- **Irreducibility of General Degree-$p$ Ferocious Polynomials over $(K, w)$:**
Any monic degree-$p$ polynomial $f \in \mathcal{O}_w[Z]$ whose reduction mod $\mathfrak{m}_w$ is
$Z^p - \bar{c}$ with $\bar{c} \notin k_w^p$ is irreducible over the full field $K$ (proved via a
direct valuation Gauss lemma with NO UFD assumption on $\mathcal{O}_w$). -/
theorem ferocious_poly_irreducible (w : Valuation K Γ₀) (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    (f : Polynomial (ValRing w)) (hf_monic : f.Monic) (hf_deg : f.natDegree = p)
    {cbar : ResField w} (hnotpow : ∀ y : ResField w, y ^ p ≠ cbar)
    (hred : f.map (resMap w) = Polynomial.X ^ p - Polynomial.C cbar) :
    Irreducible (f.map (algebraMap (ValRing w) K)) := by
  have : CharP (ResField w) p := charP_resField w p
  have hirred_bar : Irreducible (f.map (resMap w)) := by
    rw [hred]
    exact irreducible_X_pow_prime_sub_C p hnotpow
  let fK := f.map (algebraMap (ValRing w) K)
  have hfK_monic : fK.Monic := hf_monic.map _
  have hfK_deg : fK.natDegree = p := by
    rw [Polynomial.natDegree_map_eq_of_injective Subtype.val_injective, hf_deg]
  rw [irreducible_iff]
  refine ⟨fun hu => ?_, fun gK hK hfact => ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [hfK_deg] at this
    exact hp.out.ne_zero this
  · change fK = gK * hK at hfact
    by_contra hneither
    push Not at hneither
    rcases hneither with ⟨hg_nu, hh_nu⟩
    have hgK0 : gK ≠ 0 := fun h0 => hfK_monic.ne_zero (by rw [hfact, h0, zero_mul])
    have hhK0 : hK ≠ 0 := fun h0 => hfK_monic.ne_zero (by rw [hfact, h0, mul_zero])
    have hdeg_gK : 1 ≤ gK.natDegree := by
      by_contra hlt
      have h0 : gK.natDegree = 0 := by omega
      exact hg_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hgK0, h0]; rfl))
    have hdeg_hK : 1 ≤ hK.natDegree := by
      by_contra hlt
      have h0 : hK.natDegree = 0 := by omega
      exact hh_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hhK0, h0]; rfl))
    obtain ⟨a, ha0, ha_le, ⟨ia, hia⟩⟩ := exists_primitive_scale w hgK0
    obtain ⟨b, hb0, hb_le, ⟨ib, hib⟩⟩ := exists_primitive_scale w hhK0
    let gO : Polynomial (ValRing w) :=
      ∑ i ∈ gK.support, Polynomial.C (⟨a * gK.coeff i, ha_le i⟩ : ValRing w) * Polynomial.X ^ i
    let hO : Polynomial (ValRing w) :=
      ∑ i ∈ hK.support, Polynomial.C (⟨b * hK.coeff i, hb_le i⟩ : ValRing w) * Polynomial.X ^ i
    have hgO_coeff : ∀ i, gO.coeff i = ⟨a * gK.coeff i, ha_le i⟩ := fun i => by
      have hcs : gO.coeff i = ∑ j ∈ gK.support,
          (Polynomial.C (⟨a * gK.coeff j, ha_le j⟩ : ValRing w) * Polynomial.X ^ j).coeff i :=
        map_sum (Polynomial.lcoeff (ValRing w) i) _ _
      rw [hcs]
      by_cases hi : i ∈ gK.support
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ite_eq_right_iff.mpr (fun h => absurd h.symm hji), mul_zero]
        · intro hnot; exact absurd hi hnot
      · rw [Finset.sum_eq_zero fun j hj => by
          have hji : j ≠ i := fun h => hi (h ▸ hj)
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ite_eq_right_iff.mpr (fun h => absurd h.symm hji), mul_zero]]
        ext
        simp [Polynomial.notMem_support_iff.mp hi]
    have hhO_coeff : ∀ i, hO.coeff i = ⟨b * hK.coeff i, hb_le i⟩ := fun i => by
      have hcs : hO.coeff i = ∑ j ∈ hK.support,
          (Polynomial.C (⟨b * hK.coeff j, hb_le j⟩ : ValRing w) * Polynomial.X ^ j).coeff i :=
        map_sum (Polynomial.lcoeff (ValRing w) i) _ _
      rw [hcs]
      by_cases hi : i ∈ hK.support
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ite_eq_right_iff.mpr (fun h => absurd h.symm hji), mul_zero]
        · intro hnot; exact absurd hi hnot
      · rw [Finset.sum_eq_zero fun j hj => by
          have hji : j ≠ i := fun h => hi (h ▸ hj)
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ite_eq_right_iff.mpr (fun h => absurd h.symm hji), mul_zero]]
        ext
        simp [Polynomial.notMem_support_iff.mp hi]
    have hgO_map : gO.map (algebraMap (ValRing w) K) = Polynomial.C a * gK := by
      ext i
      rw [Polynomial.coeff_map, hgO_coeff, Polynomial.coeff_C_mul]
      rfl
    have hhO_map : hO.map (algebraMap (ValRing w) K) = Polynomial.C b * hK := by
      ext i
      rw [Polynomial.coeff_map, hhO_coeff, Polynomial.coeff_C_mul]
      rfl
    have hg_bar_ne : gO.map (resMap w) ≠ 0 := by
      intro h0
      have hi := congrArg (fun q => q.coeff ia) h0
      rw [Polynomial.coeff_map, hgO_coeff, Polynomial.coeff_zero] at hi
      exact (resMap_ne_zero_iff w ⟨a * gK.coeff ia, ha_le ia⟩).mpr hia hi
    have hh_bar_ne : hO.map (resMap w) ≠ 0 := by
      intro h0
      have hi := congrArg (fun q => q.coeff ib) h0
      rw [Polynomial.coeff_map, hhO_coeff, Polynomial.coeff_zero] at hi
      exact (resMap_ne_zero_iff w ⟨b * hK.coeff ib, hb_le ib⟩).mpr hib hi
    have hprod_bar_ne : (gO * hO).map (resMap w) ≠ 0 := by
      rw [Polynomial.map_mul]
      exact mul_ne_zero hg_bar_ne hh_bar_ne
    have hprod_K : (gO * hO).map (algebraMap (ValRing w) K) = Polynomial.C (a * b) * fK := by
      rw [Polynomial.map_mul, hgO_map, hhO_map, map_mul, hfact]
      ring
    have hab_le : w (a * b) ≤ 1 := by
      have hlead : ((gO * hO).coeff p : K) = a * b * fK.coeff p := by
        have := congrArg (fun q => q.coeff p) hprod_K
        rw [Polynomial.coeff_map, Polynomial.coeff_C_mul] at this
        exact this
      have hfKp : fK.coeff p = 1 := by rw [← hfK_deg]; exact hfK_monic.leadingCoeff
      rw [hfKp, mul_one] at hlead
      rw [← hlead]
      exact ((gO * hO).coeff p).2
    have hab_eq : w (a * b) = 1 := by
      refine le_antisymm hab_le (not_lt.mp fun hlt => hprod_bar_ne ?_)
      ext i
      rw [Polynomial.coeff_map, Polynomial.coeff_zero, resMap_eq_zero_iff]
      have hi : ((gO * hO).coeff i : K) = (a * b) * fK.coeff i := by
        have := congrArg (fun q => q.coeff i) hprod_K
        rw [Polynomial.coeff_map, Polynomial.coeff_C_mul] at this
        exact this
      rw [hi, Valuation.map_mul]
      have hfi : w (fK.coeff i) ≤ 1 := by
        dsimp only [fK]
        rw [Polynomial.coeff_map]
        exact (f.coeff i).2
      calc w (a * b) * w (fK.coeff i) ≤ w (a * b) * 1 := mul_le_mul_right hfi _
        _ = w (a * b) := mul_one _
        _ < 1 := hlt
    have hab_inv_mem : (a * b)⁻¹ ∈ ValRing w := by
      rw [mem_valRing_iff, map_inv₀, hab_eq, inv_one]
    let u : ValRing w := ⟨(a * b)⁻¹, hab_inv_mem⟩
    have hf_eq_O : f = Polynomial.C u * gO * hO := by
      apply Polynomial.map_injective (algebraMap (ValRing w) K) Subtype.val_injective
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, mul_assoc, ← Polynomial.map_mul,
        hprod_K, ← mul_assoc, ← map_mul]
      have huab : (u : K) * (a * b) = 1 := inv_mul_cancel₀ (mul_ne_zero ha0 hb0)
      change fK = Polynomial.C ((u : K) * (a * b)) * fK
      rw [huab, map_one, one_mul]
    have hdeg_gO : gO.natDegree = gK.natDegree := by
      have := congrArg Polynomial.natDegree hgO_map
      rw [Polynomial.natDegree_map_eq_of_injective Subtype.val_injective,
        Polynomial.natDegree_C_mul ha0] at this
      exact this
    have hdeg_hO : hO.natDegree = hK.natDegree := by
      have := congrArg Polynomial.natDegree hhO_map
      rw [Polynomial.natDegree_map_eq_of_injective Subtype.val_injective,
        Polynomial.natDegree_C_mul hb0] at this
      exact this
    have hdeg_sum : gK.natDegree + hK.natDegree = p := by
      have := congrArg Polynomial.natDegree hfact
      rw [hfK_deg, Polynomial.natDegree_mul hgK0 hhK0] at this
      exact this.symm
    have hbar_fact : f.map (resMap w) =
        (Polynomial.C (resMap w u) * gO.map (resMap w)) * hO.map (resMap w) := by
      conv_lhs => rw [hf_eq_O]
      simp [Polynomial.map_mul, Polynomial.map_C]
    rcases hirred_bar.isUnit_or_isUnit hbar_fact with hu1 | hu2
    · have hd0 : (Polynomial.C (resMap w u) * gO.map (resMap w)).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit hu1
      have hdeg_prod : (f.map (resMap w)).natDegree = p := by
        rw [hred, Polynomial.natDegree_X_pow_sub_C]
      have hdeg_le : (hO.map (resMap w)).natDegree ≤ hK.natDegree :=
        Polynomial.natDegree_map_le.trans hdeg_hO.le
      have h1 : p ≤ 0 + hK.natDegree := by
        rw [← hdeg_prod, hbar_fact]
        exact (Polynomial.natDegree_mul_le).trans (add_le_add hd0.le hdeg_le)
      omega
    · have hd0 : (hO.map (resMap w)).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit hu2
      have hdeg_prod : (f.map (resMap w)).natDegree = p := by
        rw [hred, Polynomial.natDegree_X_pow_sub_C]
      have hdeg_le : (Polynomial.C (resMap w u) * gO.map (resMap w)).natDegree ≤ gK.natDegree := by
        have h1 := Polynomial.natDegree_C_mul_le (resMap w u) (gO.map (resMap w))
        exact h1.trans (Polynomial.natDegree_map_le.trans hdeg_gO.le)
      have h1 : p ≤ gK.natDegree + 0 := by
        rw [← hdeg_prod, hbar_fact]
        exact (Polynomial.natDegree_mul_le).trans (add_le_add hdeg_le hd0.le)
      omega

/-- **Shift Invariance of Ferocious Coefficients:**
Translating $Z \mapsto Z + b$ with $b \in \mathcal{O}_w$ in a degree-$p$ ferocious polynomial
$f(Z) = Z^p + \sum_{j=1}^{p-1} a_j Z^j - c$ ($a_j \in \mathfrak{m}_w$) leaves all intermediate
coefficients strictly inside $\mathfrak{m}_w$. -/
theorem ferocious_shift_preserves_maxIdeal (w : Valuation K Γ₀) (p : ℕ) [hp : Fact p.Prime]
    [CharP K p] (a : ℕ → K) (c b : K)
    (ha : ∀ j ∈ Finset.Ico 1 p, w (a j) < 1) (hb : w b ≤ 1) :
    let f : Polynomial K :=
      Polynomial.X ^ p + ∑ j ∈ Finset.Ico 1 p, Polynomial.C (a j) * Polynomial.X ^ j - Polynomial.C c
    let f₁ : Polynomial K := f.comp (Polynomial.X + Polynomial.C b)
    ∀ j ∈ Finset.Ico 1 p, w (f₁.coeff j) < 1 := by
  intro f f₁ j hj
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  have hjp : j < p := (Finset.mem_Ico.mp hj).2
  have hf1_eq : f₁ = Polynomial.X ^ p + Polynomial.C (b ^ p - c) +
      ∑ k ∈ Finset.Ico 1 p, Polynomial.C (a k) * (Polynomial.X + Polynomial.C b) ^ k := by
    simp only [f₁, f, Polynomial.sub_comp, Polynomial.add_comp, Polynomial.pow_comp,
      Polynomial.X_comp, Polynomial.C_comp, Polynomial.sum_comp, Polynomial.mul_comp]
    rw [add_pow_char, ← Polynomial.C_pow, map_sub]
    ring
  rw [hf1_eq, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.coeff_C, ite_eq_right_iff.mpr (fun h => absurd h hjp.ne),
    ite_eq_right_iff.mpr (fun h => absurd h (by omega)), add_zero, zero_add]
  have hcoeff_sum : (∑ k ∈ Finset.Ico 1 p, Polynomial.C (a k) * (Polynomial.X + Polynomial.C b) ^ k).coeff j =
      ∑ k ∈ Finset.Ico 1 p, (Polynomial.C (a k) * (Polynomial.X + Polynomial.C b) ^ k).coeff j := by
    exact map_sum (Polynomial.lcoeff K j) _ _
  rw [hcoeff_sum]
  refine val_sum_lt_of_forall w _ _ zero_lt_one fun k hk => ?_
  rw [Polynomial.coeff_C_mul, Valuation.map_mul]
  have hpow_le : w (((Polynomial.X + Polynomial.C b) ^ k).coeff j) ≤ 1 := by
    rw [add_pow]
    have hcs : (∑ m ∈ Finset.range (k + 1),
        Polynomial.X ^ m * Polynomial.C b ^ (k - m) * ((k.choose m : ℕ) : Polynomial K)).coeff j =
        ∑ m ∈ Finset.range (k + 1),
          (Polynomial.X ^ m * Polynomial.C b ^ (k - m) * ((k.choose m : ℕ) : Polynomial K)).coeff j :=
      map_sum (Polynomial.lcoeff K j) _ _
    rw [hcs]
    refine val_sum_le_of_forall w _ _ fun m _ => ?_
    rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul, Polynomial.coeff_mul_C]
    by_cases hmj : m = j
    · subst hmj
      rw [Polynomial.coeff_X_pow_self, one_mul, Valuation.map_mul, Valuation.map_pow]
      have hnat : w ((k.choose m : ℕ) : K) ≤ 1 := by
        by_cases hdvd : p ∣ k.choose m
        · obtain ⟨q, hq⟩ := hdvd
          have : ((k.choose m : ℕ) : K) = 0 := by
            rw [hq, Nat.cast_mul, CharP.cast_eq_zero, zero_mul]
          rw [this, Valuation.map_zero]; exact zero_le
        · rw [val_natCast_eq_one_of_charP w p hdvd]
      exact mul_le_one' (pow_le_one' hb _) hnat
    · rw [Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (fun h => absurd h.symm hmj),
        zero_mul, Valuation.map_zero]
      exact zero_le
  exact (mul_le_mul_right hpow_le _).trans_lt (by simpa using ha k hk)

/-- **Exact Derivative Non-Cancellation Theorem for General Degree-$p$ Ferocious Polynomials:**
Let $(E, v_E)$ extend $(K, v)$ in characteristic $p$, and let
$f(Z) = Z^p + \sum_{j=1}^{p-1} a_j Z^j - c \in K[Z]$. Suppose $\theta \in E$ is a root of $f$
such that every intermediate term satisfies $v(a_j) v_E(\theta)^j < v(c)$ and $v(c) \notin v(K)^p$
(achieved after a single $\lambda_0$-shift!). Then:
1. $v_E(\theta)^p = v(c)$;
2. all nonzero derivative terms $j a_j \theta^{j-1}$ ($1 \le j < p$) have pairwise distinct
   valuations, so **ZERO cancellation occurs**:
   `v_E (f'(θ)) = max_{1 ≤ j < p} (v(a_j) * v_E(θ)^{j-1})`. -/
theorem ferocious_poly_deriv_noncancellation
    {E : Type u} [Field E] [Algebra K E]
    (v : Valuation K Γ₀) (vE : Valuation E Γ₀)
    (hext : ∀ x : K, vE (algebraMap K E x) = v x)
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] [CharP E p]
    (a : ℕ → K) (c : K) (θ : E)
    (hf_root : Polynomial.aeval θ
      (Polynomial.X ^ p + ∑ j ∈ Finset.Ico 1 p, Polynomial.C (a j) * Polynomial.X ^ j -
        Polynomial.C c) = 0)
    (hdom : ∀ j ∈ Finset.Ico 1 p, v (a j) * vE θ ^ j < v c)
    (hc_notpow : ∀ x : K, v x ^ p ≠ v c) :
    let f : Polynomial K :=
      Polynomial.X ^ p + ∑ j ∈ Finset.Ico 1 p, Polynomial.C (a j) * Polynomial.X ^ j - Polynomial.C c
    vE θ ^ p = v c ∧
    (∀ j ∈ Finset.Ico 1 p, v (a j) * vE θ ^ (j - 1) ≤ vE (Polynomial.aeval θ f.derivative)) ∧
    ((∃ j ∈ Finset.Ico 1 p, a j ≠ 0) →
      ∃ j ∈ Finset.Ico 1 p, vE (Polynomial.aeval θ f.derivative) = v (a j) * vE θ ^ (j - 1)) := by
  intro f
  have hvc_ne : v c ≠ 0 := fun h0 => hc_notpow 0 (by rw [Valuation.map_zero, zero_pow hp.out.ne_zero, h0])
  have hvc_pos : 0 < v c := zero_lt_iff.mpr hvc_ne
  -- Step 1: `vE θ ^ p = v c`
  have hθ_pow : θ ^ p = algebraMap K E c -
      ∑ j ∈ Finset.Ico 1 p, algebraMap K E (a j) * θ ^ j := by
    have h1 : θ ^ p + ∑ j ∈ Finset.Ico 1 p, algebraMap K E (a j) * θ ^ j - algebraMap K E c = 0 := by
      simpa [f, map_sub, map_add, map_pow, map_sum, map_mul] using hf_root
    exact eq_sub_of_add_eq (sub_eq_zero.mp h1)
  have hsum_lt : vE (∑ j ∈ Finset.Ico 1 p, algebraMap K E (a j) * θ ^ j) < vE (algebraMap K E c) := by
    rw [hext c]
    refine val_sum_lt_of_forall vE _ _ hvc_pos fun j hj => ?_
    rw [Valuation.map_mul, Valuation.map_pow, hext]
    exact hdom j hj
  have hval_θp : vE θ ^ p = v c := by
    rw [← Valuation.map_pow, hθ_pow, sub_eq_add_neg]
    have hneg_lt : vE (-(∑ j ∈ Finset.Ico 1 p, algebraMap K E (a j) * θ ^ j)) <
        vE (algebraMap K E c) := by
      rwa [Valuation.map_neg]
    rw [vE.map_add_of_distinct_val hneg_lt.ne', max_eq_left hneg_lt.le, hext c]
  have hθ_ne : vE θ ≠ 0 := fun h0 => hvc_ne (by rw [← hval_θp, h0, zero_pow hp.out.ne_zero])
  -- Step 2: Explicit formula for `aeval θ f.derivative` in char `p`
  have hderiv_eval : Polynomial.aeval θ f.derivative =
      ∑ j ∈ Finset.Ico 1 p, (j : E) * algebraMap K E (a j) * θ ^ (j - 1) := by
    have hdp : (Polynomial.X ^ p : Polynomial K).derivative = 0 := by
      rw [Polynomial.derivative_X_pow, CharP.cast_eq_zero, map_zero, zero_mul]
    have hdf : f.derivative =
        ∑ j ∈ Finset.Ico 1 p, (j : Polynomial K) * Polynomial.C (a j) * Polynomial.X ^ (j - 1) := by
      simp only [f, Polynomial.derivative_sub, Polynomial.derivative_add, hdp,
        Polynomial.derivative_C, sub_zero, zero_add, Polynomial.derivative_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Polynomial.C_eq_natCast]
      ring
    rw [hdf, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [map_mul, map_pow]
  -- Step 3: Pairwise distinctness of nonzero derivative-term valuations!
  have hdistinct : ∀ i ∈ Finset.Ico 1 p, ∀ j ∈ Finset.Ico 1 p, i ≠ j →
      a i ≠ 0 → a j ≠ 0 →
      v (a i) * vE θ ^ (i - 1) ≠ v (a j) * vE θ ^ (j - 1) := by
    intro i hi j hj hne hai haj heq
    wlog hij : i < j generalizing i j with H
    · exact H j hj i hi hne.symm haj hai heq.symm (lt_of_le_of_ne (not_lt.mp hij) hne.symm)
    have hi1 := (Finset.mem_Ico.mp hi).1
    have hip := (Finset.mem_Ico.mp hi).2
    have hj1 := (Finset.mem_Ico.mp hj).1
    have hjp := (Finset.mem_Ico.mp hj).2
    let d : ℕ := j - i
    have hd1 : 1 ≤ d := by omega
    have hdp : d < p := by omega
    have hpow_d : vE θ ^ d = v (a i / a j) := by
      have hmul : v (a j) * (vE θ ^ (i - 1) * vE θ ^ d) = v (a i) * vE θ ^ (i - 1) := by
        rw [← pow_add, show i - 1 + d = j - 1 by omega]
        exact heq.symm
      have hmul' : v (a j) * vE θ ^ d = v (a i) := by
        have hpos : 0 < vE θ ^ (i - 1) := zero_lt_iff.mpr (pow_ne_zero _ hθ_ne)
        have h1 : (v (a j) * vE θ ^ d) * vE θ ^ (i - 1) = v (a i) * vE θ ^ (i - 1) := by
          simpa [mul_assoc, mul_comm, mul_left_comm] using hmul
        exact mul_right_cancel₀ hpos.ne' h1
      rw [map_div₀, div_eq_mul_inv, ← hmul', mul_comm (v (a j)), mul_assoc,
        mul_inv_cancel₀ ((Valuation.ne_zero_iff v).mpr haj), mul_one]
    have hcop : Nat.Coprime d p :=
      (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd1 hdp)).symm
    let r : ℤ := Nat.gcdA d p
    let s : ℤ := Nat.gcdB d p
    have hbez : (d : ℤ) * r + (p : ℤ) * s = 1 := by
      have h := Nat.gcd_eq_gcd_ab d p
      rw [hcop.gcd_eq_one] at h
      simpa [r, s, mul_comm] using h.symm
    let x : K := (a i / a j) ^ r * c ^ s
    have hvx : v x = vE θ := by
      simp only [x, Valuation.map_mul, map_zpow₀, ← hpow_d, ← hval_θp]
      rw [← zpow_natCast (vE θ) d, ← zpow_natCast (vE θ) p,
        ← zpow_mul, ← zpow_mul, ← zpow_add₀ hθ_ne, hbez, zpow_one]
    exact hc_notpow x (by rw [hvx, hval_θp])
  -- Step 4: Valuation of each summand `j * a_j * θ^{j-1}` equals `v (a j) * vE θ ^ (j - 1)`
  have hterm_val : ∀ j ∈ Finset.Ico 1 p,
      vE ((j : E) * algebraMap K E (a j) * θ ^ (j - 1)) = v (a j) * vE θ ^ (j - 1) := by
    intro j hj
    have hndvd : ¬ p ∣ j :=
      Nat.not_dvd_of_pos_of_lt (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow,
      val_natCast_eq_one_of_charP vE p hndvd, one_mul, hext]
  -- Step 5: Maximize over `Finset.Ico 1 p`
  have hne_ico : (Finset.Ico 1 p).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hp.out.one_lt⟩⟩
  obtain ⟨jmax, hjmax_mem, hjmax⟩ := Finset.exists_max_image (Finset.Ico 1 p)
    (fun j => v (a j) * vE θ ^ (j - 1)) hne_ico
  have hval_deriv : vE (Polynomial.aeval θ f.derivative) = v (a jmax) * vE θ ^ (jmax - 1) := by
    rw [hderiv_eval]
    by_cases hzero : v (a jmax) * vE θ ^ (jmax - 1) = 0
    · rw [hzero]
      refine le_zero_iff.mp (val_sum_le_of_forall vE _ _ fun j hj => ?_)
      rw [hterm_val j hj]
      exact (hjmax j hj).trans hzero.le
    · have hpos : 0 < v (a jmax) * vE θ ^ (jmax - 1) := zero_lt_iff.mpr hzero
      have hajmax_ne : a jmax ≠ 0 := by
        intro h0
        rw [h0, Valuation.map_zero, zero_mul] at hzero
        exact hzero rfl
      have hsplit : ∑ j ∈ Finset.Ico 1 p, (j : E) * algebraMap K E (a j) * θ ^ (j - 1) =
          (jmax : E) * algebraMap K E (a jmax) * θ ^ (jmax - 1) +
            ∑ j ∈ (Finset.Ico 1 p).erase jmax,
              (j : E) * algebraMap K E (a j) * θ ^ (j - 1) :=
        (Finset.add_sum_erase _ _ hjmax_mem).symm
      have hrest_lt : vE (∑ j ∈ (Finset.Ico 1 p).erase jmax,
          (j : E) * algebraMap K E (a j) * θ ^ (j - 1)) <
          vE ((jmax : E) * algebraMap K E (a jmax) * θ ^ (jmax - 1)) := by
        rw [hterm_val jmax hjmax_mem]
        refine val_sum_lt_of_forall vE _ _ hpos fun j hj => ?_
        have hj_mem := Finset.mem_of_mem_erase hj
        have hj_ne := Finset.ne_of_mem_erase hj
        rw [hterm_val j hj_mem]
        refine lt_of_le_of_ne (hjmax j hj_mem) fun heq => ?_
        have haj_ne : a j ≠ 0 := by
          intro h0
          rw [h0, Valuation.map_zero, zero_mul] at heq
          exact hzero heq.symm
        exact hdistinct j hj_mem jmax hjmax_mem hj_ne haj_ne hajmax_ne heq
      rw [hsplit, vE.map_add_of_distinct_val hrest_lt.ne', max_eq_left hrest_lt.le,
        hterm_val jmax hjmax_mem]
  refine ⟨hval_θp, fun j hj => by rw [hval_deriv]; exact hjmax j hj, fun _ => ⟨jmax, hjmax_mem, hval_deriv⟩⟩

/-- **Coarsened Ferocious Derivative Drop Corollary:**
Under convex-subgroup coarsening `wE = coarsenValuation Δ vE hΔ`, whenever `wE θ = 1` and all
intermediate coefficients satisfy `w (a j) < 1`, the ferocious derivative valuation satisfies
`wE (f'(θ)) = max_{1 ≤ j < p} w (a j) < 1`. -/
theorem ferocious_poly_coarse_deriv_lt_one
    {E : Type u} [Field E] [Algebra K E]
    (Δ : Subgroup (ValGroup Γ₀)) (hΔ : IsMulConvex Δ)
    (v : Valuation K Γ₀) (vE : Valuation E Γ₀)
    (hext : ∀ x : K, vE (algebraMap K E x) = v x)
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] [CharP E p]
    (a : ℕ → K) (c : K) (θ : E)
    (hf_root : Polynomial.aeval θ
      (Polynomial.X ^ p + ∑ j ∈ Finset.Ico 1 p, Polynomial.C (a j) * Polynomial.X ^ j -
        Polynomial.C c) = 0)
    (hdom : ∀ j ∈ Finset.Ico 1 p, v (a j) * vE θ ^ j < v c)
    (hc_notpow : ∀ x : K, v x ^ p ≠ v c)
    (hθ_unit : coarsenValuation Δ vE hΔ θ = 1)
    (ha_max : ∀ j ∈ Finset.Ico 1 p, coarsenValuation Δ v hΔ (a j) < 1) :
    let f : Polynomial K :=
      Polynomial.X ^ p + ∑ j ∈ Finset.Ico 1 p, Polynomial.C (a j) * Polynomial.X ^ j - Polynomial.C c
    coarsenValuation Δ vE hΔ (Polynomial.aeval θ f.derivative) < 1 := by
  intro f
  obtain ⟨_, _, hex⟩ := ferocious_poly_deriv_noncancellation v vE hext p a c θ hf_root hdom hc_notpow
  by_cases hsep : ∃ j ∈ Finset.Ico 1 p, a j ≠ 0
  · obtain ⟨j, hj, hval⟩ := hex hsep
    change coarseValMap Δ hΔ (vE (Polynomial.aeval θ f.derivative)) < 1
    rw [hval, map_mul, map_pow]
    have hθ1 : coarseValMap Δ hΔ (vE θ) = 1 := hθ_unit
    rw [hθ1, one_pow, mul_one]
    exact ha_max j hj
  · push Not at hsep
    have hderiv0 : Polynomial.aeval θ f.derivative = 0 := by
      have hdp : (Polynomial.X ^ p : Polynomial K).derivative = 0 := by
        rw [Polynomial.derivative_X_pow, CharP.cast_eq_zero, map_zero, zero_mul]
      have hdf : f.derivative =
          ∑ j ∈ Finset.Ico 1 p, (j : Polynomial K) * Polynomial.C (a j) * Polynomial.X ^ (j - 1) := by
        simp only [f, Polynomial.derivative_sub, Polynomial.derivative_add, hdp,
          Polynomial.derivative_C, sub_zero, zero_add, Polynomial.derivative_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Polynomial.C_eq_natCast]
        ring
      rw [hdf, map_sum]
      exact Finset.sum_eq_zero fun j hj => by simp [hsep j hj]
    rw [hderiv0, Valuation.map_zero]
    exact zero_lt_one

end FerociousDegreeP

/-! ## Section 4: Explicit REL Obstruction Witness & $\forall\exists$ Separator Barrier -/

section RELObstructionAndBarrier

private lemma charP_laurentSeries_zmod (p : ℕ) [Fact p.Prime] :
    CharP (LaurentSeries (ZMod p)) p :=
  charP_of_injective_ringHom (f := (HahnSeries.C : ZMod p →+* LaurentSeries (ZMod p)))
    (fun a b h => by
      have := congrArg (fun s : LaurentSeries (ZMod p) => s.coeff 0) h
      simpa using this) p

/-- **Exact Artin–Schreier Non-Membership of $t^{-p^n}$ in $\mathbb{F}_p((t))$:**
For every prime $p$ and every $n \in \mathbb{N}$, $t^{-p^n} \notin \wp(\mathbb{F}_p((t)))$. -/
theorem laurent_single_neg_prime_pow_not_mem_as (p : ℕ) [hp : Fact p.Prime] :
    ∀ (n : ℕ) (z : LaurentSeries (ZMod p)),
      z ^ p - z ≠ HahnSeries.single (-(p ^ n : ℤ)) (1 : ZMod p) := by
  have : CharP (LaurentSeries (ZMod p)) p := charP_laurentSeries_zmod p
  intro n
  induction n with
  | zero =>
    intro z hEq
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0, zero_pow hp.out.ne_zero, sub_zero] at hEq
      have := congrArg (fun s : LaurentSeries (ZMod p) => s.coeff (-1)) hEq
      simp at this
    have hz_ord : (z ^ p).orderTop = p • z.orderTop := by
      have hpow : ∀ k : ℕ, (z ^ k).orderTop = k • z.orderTop := fun k => by
        induction k with
        | zero => simp [HahnSeries.orderTop_one]
        | succ k ih =>
          rw [pow_succ, HahnSeries.orderTop_mul, ih, succ_nsmul]
      exact hpow p
    have hsingle_ord : (HahnSeries.single (-1 : ℤ) (1 : ZMod p)).orderTop = (-1 : ℤ) :=
      HahnSeries.orderTop_single one_ne_zero
    have hord_z : z.orderTop = (z.order : WithTop ℤ) :=
      (HahnSeries.order_eq_orderTop_of_ne_zero hz0).symm
    rcases le_or_gt (0 : ℤ) z.order with hge | hlt
    · have hle_zp : (0 : WithTop ℤ) ≤ (z ^ p).orderTop := by
        rw [hz_ord, hord_z]
        exact WithTop.coe_le_coe.mpr (by
          change 0 ≤ (p : ℤ) * z.order
          exact mul_nonneg (Nat.cast_nonneg p) hge)
      have hle_z : (0 : WithTop ℤ) ≤ (-z).orderTop := by
        rw [HahnSeries.orderTop_neg, hord_z]
        exact WithTop.coe_le_coe.mpr hge
      have hle_sub : (0 : WithTop ℤ) ≤ (z ^ p - z).orderTop := by
        rw [sub_eq_add_neg]
        exact (le_min hle_zp hle_z).trans HahnSeries.min_orderTop_le_orderTop_add
      rw [hEq, pow_zero, hsingle_ord] at hle_sub
      have : (0 : ℤ) ≤ -1 := WithTop.coe_le_coe.mp hle_sub
      omega
    · have hzp_lt : (z ^ p).orderTop < (-z).orderTop := by
        rw [hz_ord, HahnSeries.orderTop_neg, hord_z]
        exact WithTop.coe_lt_coe.mpr (by
          change (p : ℤ) * z.order < z.order
          have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.out.two_le
          nlinarith)
      have hsub_ord : (z ^ p - z).orderTop = (z ^ p).orderTop := by
        rw [sub_eq_add_neg]
        exact HahnSeries.orderTop_add_eq_left hzp_lt
      rw [hEq, pow_zero, hsingle_ord, hz_ord, hord_z] at hsub_ord
      have hval : (-1 : ℤ) = (p : ℤ) * z.order := WithTop.coe_injective hsub_ord
      have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.out.two_le
      nlinarith
  | succ n ih =>
    intro z hEq
    let s : LaurentSeries (ZMod p) := HahnSeries.single (-(p ^ n : ℤ)) 1
    have hsp : s ^ p = HahnSeries.single (-(p ^ (n + 1) : ℤ)) 1 := by
      simp only [s, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
      exact congrArg (fun e => HahnSeries.single e (1 : ZMod p)) (by ring)
    have hz' : (z - s) ^ p - (z - s) = s := by
      rw [sub_pow_char]
      calc z ^ p - s ^ p - (z - s)
          = (z ^ p - z) - s ^ p + s := by ring
        _ = HahnSeries.single (-(p ^ (n + 1) : ℤ)) 1 -
            HahnSeries.single (-(p ^ (n + 1) : ℤ)) 1 + s := by rw [hEq, hsp]
        _ = s := by ring
    exact ih (z - s) hz'

/-- **Explicit REL-Failure Counterexample Pair in $\mathbb{F}_p((t))$:**
For every prime $p$ and $n \in \mathbb{N}$, the pair
$a_1 = (t^{-p} - t^{-1})^{p^n}$ and $a_2 = t^{-p^{n+1}}$ in `LaurentSeries (ZMod p)` satisfies:
1. $a_1 \in \wp(\mathbb{F}_p((t)))$ (`∃ z, z^p - z = a_1`);
2. $a_2 \notin \wp(\mathbb{F}_p((t)))$ (`∀ z, z^p - z ≠ a_2`);
3. for every $k \le n$, their $p^k$-th roots $r_{1,k}, r_{2,k}$ have identical order
   $-p^{n+1-k}$ and ratio $r_{1,k} / r_{2,k} = 1 - t^{(p-1)p^{n-k}}$ (valuation gap
   $(p-1)p^{n-k} \to \infty$ in an ultraproduct $N = \mathbb{F}_p((t))_{\mathcal{U}}$!). -/
theorem rel_obstruction_frob_as_pair (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    let a₁ : LaurentSeries (ZMod p) :=
      (HahnSeries.single (-(p : ℤ)) 1 - HahnSeries.single (-1 : ℤ) 1) ^ (p ^ n)
    let a₂ : LaurentSeries (ZMod p) := HahnSeries.single (-(p ^ (n + 1) : ℤ)) 1
    (∃ z : LaurentSeries (ZMod p), z ^ p - z = a₁) ∧
    (∀ z : LaurentSeries (ZMod p), z ^ p - z ≠ a₂) ∧
    (∀ k ≤ n,
      let r₁ : LaurentSeries (ZMod p) :=
        (HahnSeries.single (-(p : ℤ)) 1 - HahnSeries.single (-1 : ℤ) 1) ^ (p ^ (n - k))
      let r₂ : LaurentSeries (ZMod p) := HahnSeries.single (-(p ^ (n + 1 - k) : ℤ)) 1
      r₁ ^ (p ^ k) = a₁ ∧ r₂ ^ (p ^ k) = a₂ ∧
      r₁ / r₂ = 1 - HahnSeries.single (((p : ℤ) - 1) * (p ^ (n - k) : ℤ)) 1) := by
  have : CharP (LaurentSeries (ZMod p)) p := charP_laurentSeries_zmod p
  intro a₁ a₂
  have hpow : ∀ m : ℕ, (HahnSeries.single (-(p : ℤ)) (1 : ZMod p) -
      HahnSeries.single (-1 : ℤ) 1) ^ (p ^ m) =
      HahnSeries.single (-(p ^ (m + 1) : ℤ)) 1 - HahnSeries.single (-(p ^ m : ℤ)) 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_mul, ih, sub_pow_char, HahnSeries.single_pow, HahnSeries.single_pow,
        one_pow, nsmul_eq_mul, nsmul_eq_mul]
      refine congrArg₂ (· - ·)
        (congrArg (fun e => HahnSeries.single e (1 : ZMod p)) (by ring))
        (congrArg (fun e => HahnSeries.single e (1 : ZMod p)) (by ring))
  refine ⟨?_, laurent_single_neg_prime_pow_not_mem_as p (n + 1), ?_⟩
  · refine ⟨HahnSeries.single (-(p ^ n : ℤ)) 1, ?_⟩
    dsimp only [a₁]
    rw [hpow n, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
    exact congrArg (fun x => x - HahnSeries.single (-(p ^ n : ℤ)) 1)
      (congrArg (fun e => HahnSeries.single e (1 : ZMod p)) (by ring))
  · intro k hk r₁ r₂
    have hpow_single : ∀ (e : ℤ) (m : ℕ),
        (HahnSeries.single e (1 : ZMod p)) ^ (p ^ m) = HahnSeries.single (e * (p ^ m : ℤ)) 1 := by
      intro e m
      rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul]
      exact congrArg (fun x => HahnSeries.single x (1 : ZMod p)) (by push_cast; ring)
    have hr1_pow : r₁ ^ (p ^ k) = a₁ := by
      simp only [r₁, a₁, ← pow_mul, ← pow_add, Nat.sub_add_cancel hk]
    have hr2_pow : r₂ ^ (p ^ k) = a₂ := by
      simp only [r₂, a₂, hpow_single]
      refine congrArg (fun e => HahnSeries.single e (1 : ZMod p)) ?_
      have hsub : n + 1 - k + k = n + 1 := Nat.sub_add_cancel (by omega)
      calc -(p ^ (n + 1 - k) : ℤ) * (p ^ k : ℤ)
          = -((p : ℤ) ^ (n + 1 - k + k)) := by rw [pow_add]; ring
        _ = -(p ^ (n + 1) : ℤ) := by rw [hsub]
    have hr1_exp : r₁ = HahnSeries.single (-(p ^ (n + 1 - k) : ℤ)) 1 -
        HahnSeries.single (-(p ^ (n - k) : ℤ)) 1 := by
      have heq_idx : n - k + 1 = n + 1 - k := by omega
      simpa [r₁, heq_idx] using hpow (n - k)
    refine ⟨hr1_pow, hr2_pow, ?_⟩
    rw [hr1_exp, sub_div]
    simp only [r₂, HahnSeries.single_div_single, sub_self, div_one, HahnSeries.single_zero_one]
    refine congrArg (fun x => (1 : LaurentSeries (ZMod p)) - x)
      (congrArg (fun e => HahnSeries.single e (1 : ZMod p)) ?_)
    have heq_idx : n + 1 - k = (n - k) + 1 := by omega
    rw [heq_idx, pow_succ]
    ring

/-- **Henselian Artin–Schreier Open-Ball Invariance:**
In any Henselian char-$p$ valued field $(K, v)$, if $v(y' - y) < 1$ then
$y' \in \wp(K) \iff y \in \wp(K)$. Hence both $\wp(K)$ and $K \setminus \wp(K)$ are
valuation-clopen! -/
theorem henselian_artin_schreier_ball_invariance
    {K : Type u} [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] {y y' : K}
    (hclose : v (y' - y) < 1) :
    (∃ z : K, z ^ p - z = y') ↔ (∃ z : K, z ^ p - z = y) := by
  have hlift : ∀ d : K, v d < 1 → ∃ u : K, u ^ p - u = d := by
    intro d hd
    let dO : ValRing v := ⟨d, hd.le⟩
    let f : Polynomial (ValRing v) := Polynomial.X ^ p - Polynomial.X - Polynomial.C dO
    have hf_monic : f.Monic := by
      have hdeg1 : (Polynomial.X + Polynomial.C dO : Polynomial (ValRing v)).degree <
          (Polynomial.X ^ p : Polynomial (ValRing v)).degree := by
        have h1 : (Polynomial.X + Polynomial.C dO : Polynomial (ValRing v)).degree ≤ 1 :=
          (Polynomial.degree_add_le _ _).trans
            (max_le Polynomial.degree_X_le (Polynomial.degree_C_le.trans zero_le_one))
        rw [Polynomial.degree_X_pow]
        exact h1.trans_lt (by exact_mod_cast hp.out.one_lt)
      have hf_eq : f = Polynomial.X ^ p - (Polynomial.X + Polynomial.C dO) := by ring
      rw [hf_eq]
      exact (Polynomial.monic_X_pow p).sub_of_left hdeg1
    have heval : v ((f.eval 0 : ValRing v) : K) < 1 := by
      have : ((f.eval 0 : ValRing v) : K) = -d := by
        simp [f, dO, zero_pow hp.out.ne_zero]
      rw [this, Valuation.map_neg]
      exact hd
    have hderiv : v ((f.derivative.eval 0 : ValRing v) : K) = 1 := by
      have hp0 : (p : ValRing v) = 0 := by
        apply Subtype.ext
        change (p : K) = 0
        exact CharP.cast_eq_zero K p
      have hdf : f.derivative = -1 := by
        simp only [f, Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X,
          Polynomial.derivative_C, hp0, map_zero, zero_mul, sub_zero, zero_sub]
      rw [hdf, Polynomial.eval_neg, Polynomial.eval_one]
      simp
    obtain ⟨a, ⟨ha_root, _⟩, _⟩ := hensel_lift_simple_root v f hf_monic 0 heval hderiv
    refine ⟨a.1, ?_⟩
    have h0 : ((f.eval a : ValRing v) : K) = 0 := by
      change ((f.eval a : ValRing v) : K) = ((0 : ValRing v) : K)
      exact congrArg Subtype.val ha_root
    have hcalc : ((f.eval a : ValRing v) : K) = a.1 ^ p - a.1 - d := by
      simp [f, dO]
    rw [hcalc] at h0
    exact sub_eq_zero.mp h0
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨u, hu⟩ := hlift (y' - y) hclose
    refine ⟨z - u, ?_⟩
    rw [sub_pow_char]
    calc z ^ p - u ^ p - (z - u) = (z ^ p - z) - (u ^ p - u) := by ring
      _ = y' - (y' - y) := by rw [hz, hu]
      _ = y := by ring
  · rintro ⟨z, hz⟩
    obtain ⟨u, hu⟩ := hlift (y' - y) hclose
    refine ⟨z + u, ?_⟩
    rw [add_pow_char]
    calc z ^ p + u ^ p - (z + u) = (z ^ p - z) + (u ^ p - u) := by ring
      _ = y + (y' - y) := by rw [hz, hu]
      _ = y' := by ring

/-- **$\forall\exists$ Downward Transfer from Existential Closure:**
Because $\mathbb{F}_p(t)^h \preccurlyeq_\exists \mathbb{F}_p((t))$ (Greenberg 1966 / Artin 1969),
every $\forall\exists$ sentence true in $\mathbb{F}_p((t))$ is automatically true in
$\mathbb{F}_p(t)^h$. Any $\forall\exists$ separator MUST be true in $\mathbb{F}_p(t)^h$ and false
at some transcendental parameter in $\mathbb{F}_p((t))$. -/
theorem forall_exists_transfer_of_ec {H K : Type*} (ι : H → K) {R : K → K → Prop}
    (hec : ∀ y : H, (∃ x : K, R (ι y) x) → ∃ x : H, R (ι y) (ι x))
    (hK : ∀ y : K, ∃ x : K, R y x) :
    ∀ y : H, ∃ x : H, R (ι y) (ι x) :=
  fun y => hec y (hK (ι y))

/-- **Empty-Interior Barrier for Dense-Subfield Separators:**
If `H ⊆ K` is valuation-dense (as $\mathbb{F}_p(t)^h \subset \mathbb{F}_p((t))$) and a predicate
`P : K → Prop` has valuation-open failure locus `{y | ¬ P y}`, then `P` CANNOT hold on all of `H`
while failing on `K`. -/
theorem no_open_failure_separator_of_dense
    {K : Type u} [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {H : Set K}
    (hdense : ∀ y : K, ∀ γ : Γ₀, γ ≠ 0 → ∃ h ∈ H, v (y - h) < γ)
    {P : K → Prop}
    (hopen : ∀ y : K, ¬ P y → ∃ γ : Γ₀, γ ≠ 0 ∧ ∀ z : K, v (z - y) < γ → ¬ P z)
    (hH : ∀ h ∈ H, P h) :
    ∀ y : K, P y := by
  intro y
  by_contra hny
  obtain ⟨γ, hγ0, hball⟩ := hopen y hny
  obtain ⟨h, hhH, hvh⟩ := hdense y γ hγ0
  have hvy : v (h - y) < γ := by rwa [← neg_sub, Valuation.map_neg]
  exact hball h hvy (hH h hhH)

end RELObstructionAndBarrier

/-! ## Section 5: Hahn Extension Truncation-Ring Invariance ($R_1(L((s^G))) \cong R_1(L)$) -/

section HahnTruncationInvariance

/-- Lexicographic composite multiplicative value group for the Hahn extension `L((s^G))` over a
valued field `(L, v)`. Larger outer `G`-order corresponds to SMALLER multiplicative valuation, so
`x ≤ y ↔ y.outer < x.outer ∨ (x.outer = y.outer ∧ x.inner ≤ y.inner)`. -/
structure CompGroup (G : Type u) (Γ : Type v) where
  outer : G
  inner : Γ

namespace CompGroup

@[ext]
theorem ext {G : Type u} {Γ : Type v} {x y : CompGroup G Γ}
    (ho : x.outer = y.outer) (hi : x.inner = y.inner) : x = y := by
  cases x; cases y; congr

variable {G : Type u} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
variable {Γ : Type v} [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ]

instance : CommGroup (CompGroup G Γ) where
  one := ⟨0, 1⟩
  mul x y := ⟨x.outer + y.outer, x.inner * y.inner⟩
  inv x := ⟨-x.outer, x.inner⁻¹⟩
  div x y := ⟨x.outer - y.outer, x.inner / y.inner⟩
  mul_assoc a b c := ext (add_assoc _ _ _) (mul_assoc _ _ _)
  one_mul a := ext (zero_add _) (one_mul _)
  mul_one a := ext (add_zero _) (mul_one _)
  inv_mul_cancel a := ext (neg_add_cancel _) (inv_mul_cancel _)
  mul_comm a b := ext (add_comm _ _) (mul_comm _ _)
  div_eq_mul_inv a b := ext (sub_eq_add_neg _ _) (div_eq_mul_inv _ _)

instance : LE (CompGroup G Γ) where
  le x y := y.outer < x.outer ∨ (x.outer = y.outer ∧ x.inner ≤ y.inner)

instance : LT (CompGroup G Γ) where
  lt x y := y.outer < x.outer ∨ (x.outer = y.outer ∧ x.inner < y.inner)

noncomputable instance : LinearOrder (CompGroup G Γ) where
  le := (· ≤ ·)
  lt := (· < ·)
  le_refl x := Or.inr ⟨rfl, le_rfl⟩
  le_trans x y z h1 h2 := by
    rcases h1 with h1 | ⟨ho1, hi1⟩
    · rcases h2 with h2 | ⟨ho2, _⟩
      · exact Or.inl (h2.trans h1)
      · exact Or.inl (by rwa [← ho2])
    · rcases h2 with h2 | ⟨ho2, hi2⟩
      · exact Or.inl (by rwa [ho1])
      · exact Or.inr ⟨ho1.trans ho2, hi1.trans hi2⟩
  le_antisymm x y h1 h2 := by
    rcases h1 with h1 | ⟨ho1, hi1⟩
    · rcases h2 with h2 | ⟨ho2, _⟩
      · exact absurd (h1.trans h2) (lt_irrefl _)
      · rw [ho2] at h1; exact absurd h1 (lt_irrefl _)
    · rcases h2 with h2 | ⟨_, hi2⟩
      · rw [ho1] at h2; exact absurd h2 (lt_irrefl _)
      · exact ext ho1 (le_antisymm hi1 hi2)
  le_total x y := by
    rcases lt_trichotomy x.outer y.outer with hlt | heq | hgt
    · exact Or.inr (Or.inl hlt)
    · rcases le_total x.inner y.inner with hle | hge
      · exact Or.inl (Or.inr ⟨heq, hle⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hge⟩)
    · exact Or.inl (Or.inl hgt)
  lt_iff_le_not_ge x y := by
    constructor
    · rintro (hlt | ⟨ho, hi⟩)
      · refine ⟨Or.inl hlt, ?_⟩
        rintro (hgt | ⟨ho', _⟩)
        · exact (lt_asymm hlt hgt)
        · rw [ho'] at hlt; exact lt_irrefl _ hlt
      · refine ⟨Or.inr ⟨ho, hi.le⟩, ?_⟩
        rintro (hgt | ⟨_, hge⟩)
        · rw [ho] at hgt; exact lt_irrefl _ hgt
        · exact not_lt_of_ge hge hi
    · rintro ⟨h1 | ⟨ho, hi⟩, hnot⟩
      · exact Or.inl h1
      · refine Or.inr ⟨ho, lt_of_le_of_ne hi fun heq => hnot ?_⟩
        exact Or.inr ⟨ho.symm, heq.ge⟩
  toDecidableLE := Classical.decRel _

instance : IsOrderedMonoid (CompGroup G Γ) where
  mul_le_mul_left x y h z := by
    rcases h with hlt | ⟨ho, hi⟩
    · exact Or.inl (add_lt_add_of_lt_of_le hlt le_rfl)
    · exact Or.inr ⟨congrArg (· + z.outer) ho, mul_le_mul_left hi z.inner⟩

end CompGroup

variable {L : Type u} [Field L] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
variable (G : Type w) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- **Composite Valuation $v^* = v_t \circ v_s$ on the Hahn Series Field $L((s^G))$:**
Sends $0 \mapsto 0$ and any nonzero $x \in L((s^G))$ to `(x.order, v (x.leadingCoeff))`. -/
noncomputable def hahnCompVal (v : Valuation L Γ₀) :
    Valuation (HahnSeries G L) (WithZero (CompGroup G (ValGroup Γ₀))) where
  toFun x := open Classical in
    if h : x = 0 then 0
    else WithZero.coe (⟨x.order, Units.mk0 (v x.leadingCoeff)
      ((Valuation.ne_zero_iff v).mpr (HahnSeries.leadingCoeff_ne_zero.mpr h))⟩ :
      CompGroup G (ValGroup Γ₀))
  map_zero' := by classical simp
  map_one' := by
    classical
    simp only [one_ne_zero, ↓reduceDIte]
    change WithZero.coe _ = WithZero.coe (1 : CompGroup G (ValGroup Γ₀))
    congr 1
    ext
    · exact HahnSeries.order_one
    · change v (1 : HahnSeries G L).leadingCoeff = 1
      rw [HahnSeries.leadingCoeff_one, Valuation.map_one]
  map_mul' x y := by
    classical
    by_cases hx : x = 0
    · subst hx; simp
    · by_cases hy : y = 0
      · subst hy; simp
      · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
        simp only [hx, hy, hxy, ↓reduceDIte]
        change WithZero.coe _ = WithZero.coe (_ * _)
        congr 1
        ext
        · exact HahnSeries.order_mul hx hy
        · change v (x * y).leadingCoeff = v x.leadingCoeff * v y.leadingCoeff
          rw [HahnSeries.leadingCoeff_mul, Valuation.map_mul]
  map_add_le_max' x y := by
    classical
    by_cases hx : x = 0
    · subst hx; simp
    · by_cases hy : y = 0
      · subst hy; simp
      · by_cases hxy : x + y = 0
        · simp [hxy]
        · simp only [hx, hy, hxy, ↓reduceDIte]
          have hord_le : min x.order y.order ≤ (x + y).order := by
            have h := HahnSeries.min_orderTop_le_orderTop_add (x := x) (y := y)
            rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx,
              ← HahnSeries.order_eq_orderTop_of_ne_zero hy,
              ← HahnSeries.order_eq_orderTop_of_ne_zero hxy] at h
            exact WithTop.coe_le_coe.mp (by simpa [WithTop.coe_min] using h)
          rcases lt_or_eq_of_le hord_le with hlt | heq
          · rcases le_total x.order y.order with hxy_o | hyx_o
            · rw [min_eq_left hxy_o] at hlt
              exact le_trans (WithZero.coe_le_coe.mpr (Or.inl hlt)) (le_max_left _ _)
            · rw [min_eq_right hyx_o] at hlt
              exact le_trans (WithZero.coe_le_coe.mpr (Or.inl hlt)) (le_max_right _ _)
          · rcases lt_trichotomy x.order y.order with hlt | ho_eq | hgt
            · have ho : (x + y).order = x.order := by rw [← heq, min_eq_left hlt.le]
              have hlc : (x + y).leadingCoeff = x.leadingCoeff := by
                rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, ho,
                  HahnSeries.coeff_add, HahnSeries.coeff_eq_zero_of_lt_order hlt, add_zero]
              refine le_trans (WithZero.coe_le_coe.mpr (Or.inr ⟨ho, ?_⟩)) (le_max_left _ _)
              change v (x + y).leadingCoeff ≤ v x.leadingCoeff
              rw [hlc]
            · have ho : (x + y).order = x.order := by rw [← heq, ho_eq, min_self]
              have hlc : (x + y).leadingCoeff = x.leadingCoeff + y.leadingCoeff := by
                rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq,
                  HahnSeries.leadingCoeff_eq, ho, HahnSeries.coeff_add, ho_eq]
              rcases le_total (v x.leadingCoeff) (v y.leadingCoeff) with hvle | hvge
              · refine le_trans (WithZero.coe_le_coe.mpr (Or.inr ⟨ho.trans ho_eq, ?_⟩))
                  (le_max_right _ _)
                change v (x + y).leadingCoeff ≤ v y.leadingCoeff
                rw [hlc]
                exact (v.map_add _ _).trans (max_le hvle le_rfl)
              · refine le_trans (WithZero.coe_le_coe.mpr (Or.inr ⟨ho, ?_⟩)) (le_max_left _ _)
                change v (x + y).leadingCoeff ≤ v x.leadingCoeff
                rw [hlc]
                exact (v.map_add _ _).trans (max_le le_rfl hvge)
            · have ho : (x + y).order = y.order := by rw [← heq, min_eq_right hgt.le]
              have hlc : (x + y).leadingCoeff = y.leadingCoeff := by
                rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, ho,
                  HahnSeries.coeff_add, HahnSeries.coeff_eq_zero_of_lt_order hgt, zero_add]
              refine le_trans (WithZero.coe_le_coe.mpr (Or.inr ⟨ho, ?_⟩)) (le_max_right _ _)
              change v (x + y).leadingCoeff ≤ v y.leadingCoeff
              rw [hlc]

theorem mem_hahnCompVal_valRing_iff (v : Valuation L Γ₀) (x : HahnSeries G L) :
    x ∈ ValRing (hahnCompVal G v) ↔ (∀ g : G, g < 0 → x.coeff g = 0) ∧ v (x.coeff 0) ≤ 1 := by
  classical
  change hahnCompVal G v x ≤ 1 ↔ _
  by_cases hx : x = 0
  · subst hx; simp
  · simp only [hahnCompVal, Valuation.coe_mk, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
      hx, ↓reduceDIte]
    have hcoe_le : WithZero.coe (⟨x.order, Units.mk0 (v x.leadingCoeff)
        ((Valuation.ne_zero_iff v).mpr (HahnSeries.leadingCoeff_ne_zero.mpr hx))⟩ :
        CompGroup G (ValGroup Γ₀)) ≤ (1 : WithZero (CompGroup G (ValGroup Γ₀))) ↔
      (⟨x.order, Units.mk0 (v x.leadingCoeff)
        ((Valuation.ne_zero_iff v).mpr (HahnSeries.leadingCoeff_ne_zero.mpr hx))⟩ :
        CompGroup G (ValGroup Γ₀)) ≤ ⟨0, 1⟩ := WithZero.coe_le_coe
    rw [hcoe_le]
    constructor
    · rintro (hpos | ⟨ho0, hvle⟩)
      · refine ⟨fun g hg => HahnSeries.coeff_eq_zero_of_lt_order (hg.trans hpos), ?_⟩
        rw [HahnSeries.coeff_eq_zero_of_lt_order hpos, Valuation.map_zero]
        exact zero_le
      · dsimp only at ho0 hvle
        refine ⟨fun g hg => HahnSeries.coeff_eq_zero_of_lt_order (by rwa [ho0]), ?_⟩
        have hlc : x.coeff 0 = x.leadingCoeff := by
          rw [HahnSeries.leadingCoeff_eq, ho0]
        rw [hlc]
        exact hvle
    · rintro ⟨hneg, hv0⟩
      have hge0 : (0 : G) ≤ x.order := by
        by_contra hlt
        push Not at hlt
        have hne_ord : x.coeff x.order ≠ 0 := by
          rw [← HahnSeries.leadingCoeff_eq]
          exact HahnSeries.leadingCoeff_ne_zero.mpr hx
        exact hne_ord (hneg x.order hlt)
      rcases lt_or_eq_of_le hge0 with hpos | ho0
      · exact Or.inl hpos
      · refine Or.inr ⟨ho0.symm, ?_⟩
        change v x.leadingCoeff ≤ 1
        rw [HahnSeries.leadingCoeff_eq, ← ho0]
        exact hv0

theorem hahnCompVal_C_lt_one_of_lt_one (v : Valuation L Γ₀) {t : L} (ht : v t < 1) :
    hahnCompVal G v (HahnSeries.C t) < 1 := by
  classical
  by_cases ht0 : t = 0
  · subst ht0; simp
  · have hC0 : (HahnSeries.C t : HahnSeries G L) ≠ 0 := by
      intro h0
      have := congrArg (fun s : HahnSeries G L => s.coeff 0) h0
      simp at this
      exact ht0 this
    simp only [hahnCompVal, Valuation.coe_mk, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
      hC0, ↓reduceDIte]
    change WithZero.coe (⟨(HahnSeries.C t : HahnSeries G L).order, _⟩ : CompGroup G (ValGroup Γ₀)) <
      WithZero.coe (1 : CompGroup G (ValGroup Γ₀))
    refine WithZero.coe_lt_coe.mpr (Or.inr ⟨HahnSeries.order_C, ?_⟩)
    change v (HahnSeries.C t : HahnSeries G L).leadingCoeff < 1
    rw [HahnSeries.leadingCoeff_eq, HahnSeries.order_C, HahnSeries.C_apply,
      HahnSeries.coeff_single_same]
    exact ht

/-- For every strictly positive `g : G` and every nonzero `a : L`, `v*(s^g) < v*(a)`: thus `G`
embeds into new coarse Archimedean classes of `Γ(v*)` (making `|Γ(v*)| ≥ |G|`) while `R_1` stays
unchanged. -/
theorem hahnCompVal_single_lt_C (v : Valuation L Γ₀) {g : G} (hg : 0 < g) {a : L} (ha : a ≠ 0) :
    hahnCompVal G v (HahnSeries.single g 1) < hahnCompVal G v (HahnSeries.C a) := by
  classical
  have hs0 : (HahnSeries.single g (1 : L)) ≠ 0 := by
    intro h0
    have := congrArg (fun s : HahnSeries G L => s.coeff g) h0
    simp at this
  have hC0 : (HahnSeries.C a : HahnSeries G L) ≠ 0 := by
    intro h0
    have := congrArg (fun s : HahnSeries G L => s.coeff 0) h0
    simp at this
    exact ha this
  simp only [hahnCompVal, Valuation.coe_mk, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
    hs0, hC0, ↓reduceDIte]
  refine WithZero.coe_lt_coe.mpr (Or.inl ?_)
  change (HahnSeries.C a : HahnSeries G L).order < (HahnSeries.single g (1 : L)).order
  rw [HahnSeries.order_C, HahnSeries.order_single one_ne_zero]
  exact hg

/-- Helper: `(x * y).coeff 0 = x.coeff 0 * y.coeff 0` for non-negatively supported Hahn series. -/
private lemma coeff_mul_zero_of_nonneg (x y : HahnSeries G L)
    (hx : ∀ g : G, g < 0 → x.coeff g = 0) (hy : ∀ g : G, g < 0 → y.coeff g = 0) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  rw [HahnSeries.coeff_mul]
  let S := Finset.antidiagonal x.isPWO_support' y.isPWO_support' 0
  have hpair0 : ∀ p ∈ S, p = ((0 : G), (0 : G)) := by
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    have hp1 : 0 ≤ p.1 := by
      by_contra hlt; push Not at hlt
      exact hp.1 (hx p.1 hlt)
    have hp2 : 0 ≤ p.2 := by
      by_contra hlt; push Not at hlt
      exact hp.2.1 (hy p.2 hlt)
    have h10 : p.1 = 0 := by
      by_contra hne
      have hpos : 0 < p.1 := lt_of_le_of_ne hp1 (Ne.symm hne)
      have hsum : 0 < p.1 + p.2 := add_pos_of_pos_of_nonneg hpos hp2
      exact hsum.ne' hp.2.2
    have h20 : p.2 = 0 := by
      have := hp.2.2
      rwa [h10, zero_add] at this
    exact Prod.ext h10 h20
  by_cases h0 : ((0 : G), (0 : G)) ∈ S
  · rw [Finset.sum_eq_single ((0 : G), (0 : G))]
    · intro p hp hpne
      exact absurd (hpair0 p hp) hpne
    · intro hnot; exact absurd h0 hnot
  · have hsum0 : ∑ p ∈ S, x.coeff p.1 * y.coeff p.2 = 0 :=
      Finset.sum_eq_zero fun p hp => absurd (hpair0 p hp ▸ hp) h0
    change ∑ p ∈ S, x.coeff p.1 * y.coeff p.2 = x.coeff 0 * y.coeff 0
    rw [hsum0]
    rw [Finset.mem_antidiagonal] at h0
    by_cases hx0 : x.coeff 0 = 0
    · simp [hx0]
    · by_cases hy0 : y.coeff 0 = 0
      · simp [hy0]
      · exact absurd ⟨hx0, hy0, zero_add 0⟩ h0

private lemma coeff_C_of_lt_zero (a : L) {g : G} (hg : g < 0) :
    (HahnSeries.C a : HahnSeries G L).coeff g = 0 := by
  rw [HahnSeries.C_apply, HahnSeries.coeff_single]
  simp [hg.ne]

/-- **Hahn Extension Truncation-Ring Invariance ($R_1(L((s^G))) \simeq_{+*} R_1(L)$):**
For any valued field `(L, v)`, any linearly ordered abelian group `G`, and any nonzero element
`t ∈ ValRing v`, the truncation ring $\mathcal{O}_{v^*} / t \mathcal{O}_{v^*}$ of the Hahn
extension $(L((s^G)), v^*)$ is canonically ring-isomorphic to $\mathcal{O}_v / t \mathcal{O}_v$.
Combined with Jahnke–Kartas AKE (`L ≼ L((s^{ℚ^(κ)}))` for $L = \widehat{\mathbb{F}_p((t))^{\mathrm{perf}}}$),
this cleanly resolves Mariana Vicaría's Point 1: neither $\Gamma$, $L/\mathcal{O}_L$, $\mathrm{RV}$,
nor $\mathrm{Bal}$ is internal to $R_1$ inside $L^{\mathrm{eq}}$! -/
noncomputable def hahnExtension_truncation_ring_equiv (v : Valuation L Γ₀)
    {t : L} (ht_ne : v t ≠ 0) (ht_le : v t ≤ 1) :
    (ValRing (hahnCompVal G v) ⧸
      Ideal.span {(⟨HahnSeries.C t, (mem_hahnCompVal_valRing_iff G v _).mpr
        ⟨fun _ hg => coeff_C_of_lt_zero G t hg, by simpa using ht_le⟩⟩ :
        ValRing (hahnCompVal G v))}) ≃+*
    (ValRing v ⧸ Ideal.span {(⟨t, ht_le⟩ : ValRing v)}) := by
  have ht0 : t ≠ 0 := fun h0 => ht_ne (by simp [h0])
  let tH : ValRing (hahnCompVal G v) :=
    ⟨HahnSeries.C t, (mem_hahnCompVal_valRing_iff G v _).mpr
      ⟨fun _ hg => coeff_C_of_lt_zero G t hg, by simpa using ht_le⟩⟩
  let coeff0Hom : ValRing (hahnCompVal G v) →+* ValRing v :=
    { toFun := fun x => ⟨x.1.coeff 0, ((mem_hahnCompVal_valRing_iff G v x.1).mp x.2).2⟩
      map_one' := by ext; simp
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp
      map_mul' := fun x y => by
        ext
        exact coeff_mul_zero_of_nonneg G x.1 y.1
          ((mem_hahnCompVal_valRing_iff G v x.1).mp x.2).1
          ((mem_hahnCompVal_valRing_iff G v y.1).mp y.2).1 }
  let π : ValRing (hahnCompVal G v) →+* (ValRing v ⧸ Ideal.span {(⟨t, ht_le⟩ : ValRing v)}) :=
    (Ideal.Quotient.mk (Ideal.span {(⟨t, ht_le⟩ : ValRing v)})).comp coeff0Hom
  have hsurj : Function.Surjective π := by
    intro q
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    have ha_le : v a.1 ≤ 1 := a.2
    refine ⟨⟨HahnSeries.C a.1, (mem_hahnCompVal_valRing_iff G v _).mpr
      ⟨fun _ hg => coeff_C_of_lt_zero G a.1 hg, by simpa using ha_le⟩⟩, ?_⟩
    simp only [π, RingHom.comp_apply, coeff0Hom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    congr 1
    ext
    simp
  have hker : RingHom.ker π = Ideal.span {tH} := by
    ext x
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    simp only [π, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩
      have hc0 : x.1.coeff 0 = t * c.1 := congrArg Subtype.val hc
      let y : HahnSeries G L := HahnSeries.C t⁻¹ * x.1
      have hy_mem : y ∈ ValRing (hahnCompVal G v) := by
        rw [mem_hahnCompVal_valRing_iff]
        refine ⟨fun g hg => ?_, ?_⟩
        · simp only [y, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
            ((mem_hahnCompVal_valRing_iff G v x.1).mp x.2).1 g hg, mul_zero]
        · simp only [y, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, hc0,
            ← mul_assoc, inv_mul_cancel₀ ht0, one_mul]
          exact c.2
      refine ⟨⟨y, hy_mem⟩, ?_⟩
      apply Subtype.ext
      change x.1 = HahnSeries.C t * (HahnSeries.C t⁻¹ * x.1)
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ht0, map_one, one_mul]
    · rintro ⟨y, hy⟩
      refine ⟨coeff0Hom y, ?_⟩
      have h1 := congrArg coeff0Hom hy
      rw [map_mul] at h1
      refine h1.trans ?_
      congr 1
      ext
      simp [coeff0Hom, tH]
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

end HahnTruncationInvariance

end MVLean.Research.LaurentDecidability.FerociousAKE
