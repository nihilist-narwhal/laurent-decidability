import MVLean.Research.LaurentDecidability.W7R1Completeness
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Wave 8 (`w8-r1-nonapf` — Frontier A, XHigh Edition): Unperfected & Perfected Non-APF $R(M_{\mathrm{crit}})$, $\mathcal{L}_{\mathrm{wild}}^\infty$, Prime-Degree Frobenius Disjointness, & Double Annihilator Pairing

This module provides a full, self-contained Lean 4 formalization of our Wave 8 Frontier A results:

1. **Section 1 (Target 3A — All-Prime Unperfected Non-APF Tower `RCritUnperf p` & $\forall\exists$ Separation):**
   - `UnperfStage p K`, `unperfStep p K`, `unperfStep_injective`, `RCritUnperf p`:
     Direct construction of the genuine unperfected iterated critical Artin–Schreier ring
     $R(M_{\mathrm{crit}}^{(p),\mathrm{unperf}}) = \varinjlim_K \mathbb{F}_p[\pi_K]/(\pi_K^{p^K})$
     with $\pi_{K} \mapsto \pi_{K+1}^p (1 - \pi_{K+1}^{p-1})^{-1}$, for ALL primes $p \ge 2$.
   - `zmodp_poly_pow_p_coeff_ndvd` & `unperf_deriv_vanishes_on_pow_p`:
     Universal char-$p$ polynomial non-$p$-th-power and Gabber–Ramero derivative criteria
     ($f' \not\equiv 0 \pmod{X^{p^K}} \implies f$ is not a $p$-th power in $\mathbb{F}_p[X]/(X^{p^K})$).
   - `unperf_pi1_min_non_p_coeff`: Exact all-prime induction proving that the minimum
     non-$p$-divisible exponent of $\pi_1$ in stage $K$ is $e_K = 2 p^{K-1} - 1 < p^K$
     with nonzero coefficient $(-1)^{K-2} \in \mathbb{F}_p^\times$ ($K \ge 2$).
   - `RCritUnperf_not_frobenius_surjective`, `frobSurjSentence`, `RCritUnperf_not_elem_equiv_R1`:
     **Headline Theorem 3A-I:** For EVERY prime $p \ge 2$, the 1-line $\forall\exists$ sentence
     $\forall x\,\exists y,\, y^p = x$ holds in `R1Quot p` and fails in `RCritUnperf p`!

2. **Section 2 (Target 3A — Perfected Non-APF `RCrit p`, Existential Closure `RCrit p ⪯_∃ R1Ultra p`, & All-Prime `RCrit p ≇ R1Quot p`):**
   - `RCrit p`: Direct limit $\varinjlim (R_1 \xrightarrow{\mathrm{asExtEmbed}\,p} R_1 \xrightarrow{\mathrm{asExtEmbed}\,p} \cdots)$
     with `toRCrit p n`, `rcritShift p`, `unperfToRCrit p`, `rcritToUltra p`.
   - `rcritToUltra_existentially_closed`: **Headline Theorem 3A-II:** `RCrit p ⪯_∃ R1Ultra p` for
     arbitrary quantifier-free $\mathcal{L}_{\mathrm{ring}}$-systems (hence a genuine
     $\mathcal{L}_{\mathrm{wild}}^\infty$-embedding `RCrit p ↪[LWildInf] R1Ultra p`)!
   - `rcrit_exists_iff_R1`, `rcrit_forall_exists_of_R1`, `rcrit_pi2_criterion`,
     `RCrit_frobenius_surjective`, `RCrit_falsifies_PsiM`, `R1_satisfies_PAD`, `RCrit_satisfies_PAD`,
     `R1Ultra_satisfies_PAD`.
   - `IsInvPElem`, `RCrit_realizes_critChain`, `R1_omits_critChain`, **`RCrit_not_ringEquiv_R1`**:
     **Headline Theorem 3A-III (All Primes $p \ge 2$):** `IsEmpty (RCrit p ≃+* R1Quot p)` via
     positive existential $\omega$-type omission `p_\infty(x)`!

3. **Section 3 (Target 3A — Unconditional Invariant Preservation in `RCrit 2`: $\Theta'_{\mathrm{AS}}$, $\Theta_{\mathrm{Moore}_4}$, All-Degree Irreducible Frobenius, & All-$N$ $\Phi_N$):**
   - `oddRaySum`, `asExtMap_maxOddRay_growth`, `shift2Embed`, `shift2Embed_reflects_critAS`:
     Exact maximum-odd-ray engine ($4 m - 1 \ge 3$ and $2^K(m - 1) + 1 \ge 3$).
   - **`RCrit_satisfies_ThetaAS_2`**, **`RCrit_satisfies_PhiN_2`** (ALL $N \ge 1$!).
   - `moore4F4Ray`, **`RCrit_satisfies_ThetaMoore4`** (exact $\mathbb{F}_4$-ray survival $(1+\omega)^K = \omega^{2K} \neq 0$),
     and `irred_frob_one_sub_X_isUnit` (all-prime, all-degree $\ge 2$ irreducible Frobenius survival).

4. **Section 4 (Target 3B — Prime-Degree Frobenius Groups $G = \mathbb{F}_{p^q} \rtimes C_r$, `LWildInf`, & Double Annihilator Pairing):**
   - `AffFrobGroup F H`: Genuine affine Frobenius semidirect product group with
     `affFrob_card`, `affFrob_hom_ab_kills_trans`, `affFrob_hom_zmod_p_trivial` ($\mathrm{Hom}(G, \mathbb{F}_p) = 0$),
     `affFrob_centralizer_trans` ($C_G(V) = V$), `affFrob_no_surj_of_pVal_lt`, and
     `exists_prime_affFrob_disjoint` (for every prime $p$ and bound $D$, genuine group of order $p^q(p^q - 1)$ with $q > D$).
   - `LWildInf`, `LWildBd`, `rcritToUltra_LWildInf_embedding`.
   - **`PStdUltra_eq_ann_IInfUltra`**, **`IInfUltra_faithful_quot_PStd`**, & `R1SaturatedSpineAxioms` / `R1Ultra_satisfies_spineAxioms`.
-/

noncomputable section

namespace MVLean.Research.LaurentDecidability.W8R1NonAPF

open MVLean.Research.LaurentDecidability.BoundedASOverR1
open MVLean.Research.LaurentDecidability.HeisenbergPerfectR1
open MVLean.Research.LaurentDecidability.R1UnitFilterDepth3
open MVLean.Research.LaurentDecidability.R1AntiHahn
open MVLean.Research.LaurentDecidability.W7R1Completeness

/-! ## Section 1 (Target 3A): All-Prime Unperfected Non-APF Tower `RCritUnperf p` & $\forall\exists$ Separation -/

section UnperfectedNonAPF

/-- Stage-$K$ truncation ring of the unperfected critical tower:
$\mathcal{O}_{K_K}/(t) \cong \mathbb{F}_p[\pi_K]/(\pi_K^{p^K})$. -/
abbrev UnperfStage (p K : ℕ) : Type :=
  Polynomial (ZMod p) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ (p ^ K)}

/-- The polynomial $g_K(X) = X^p \sum_{j=0}^{p^{K+1}-1} X^{j(p-1)} \in \mathbb{F}_p[X]$
representing $\pi_K = \pi_{K+1}^p / (1 - \pi_{K+1}^{p-1}) \bmod \pi_{K+1}^{p^{K+1}}$. -/
def unperfStepPoly (p K : ℕ) : Polynomial (ZMod p) :=
  Polynomial.X ^ p * ∑ j ∈ Finset.range (p ^ (K + 1)), Polynomial.X ^ (j * (p - 1))

private theorem unperfStepPoly_geom_identity (p K : ℕ) [Fact p.Prime] :
    (1 - Polynomial.X ^ (p - 1) : Polynomial (ZMod p)) *
      (∑ j ∈ Finset.range (p ^ (K + 1)), Polynomial.X ^ (j * (p - 1))) =
      1 - Polynomial.X ^ (p ^ (K + 1) * (p - 1)) := by
  have h := geom_sum_mul_neg (Polynomial.X ^ (p - 1) : Polynomial (ZMod p)) (p ^ (K + 1))
  have heq : ∑ j ∈ Finset.range (p ^ (K + 1)), (Polynomial.X ^ (p - 1) : Polynomial (ZMod p)) ^ j =
      ∑ j ∈ Finset.range (p ^ (K + 1)), Polynomial.X ^ (j * (p - 1)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← pow_mul, mul_comm]
  rw [heq, mul_comm] at h
  rw [h, ← pow_mul, mul_comm]

private theorem unperfStepPoly_dvd_X_pow (p K : ℕ) [Fact p.Prime] :
    (Polynomial.X : Polynomial (ZMod p)) ^ (p ^ (K + 1)) ∣ (unperfStepPoly p K) ^ (p ^ K) := by
  unfold unperfStepPoly
  rw [mul_pow, ← pow_mul, mul_comm p (p ^ K), ← pow_succ]
  exact dvd_mul_right _ _

/-- Transition ring homomorphism $\tau_K : \mathbb{F}_p[\pi_K]/(\pi_K^{p^K}) \to \mathbb{F}_p[\pi_{K+1}]/(\pi_{K+1}^{p^{K+1}})$
sending $\pi_K \mapsto \pi_{K+1}^p / (1 - \pi_{K+1}^{p-1})$. -/
def unperfStep (p K : ℕ) [Fact p.Prime] : UnperfStage p K →+* UnperfStage p (K + 1) :=
  Ideal.Quotient.lift (Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ (p ^ K)})
    ((Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ (p ^ (K + 1))})).comp
      (Polynomial.aeval (unperfStepPoly p K)).toRingHom)
    (by
      intro f hf
      rw [Ideal.mem_span_singleton] at hf
      rcases hf with ⟨q, rfl⟩
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow,
        Polynomial.aeval_X]
      rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact dvd_mul_of_dvd_left (unperfStepPoly_dvd_X_pow p K) _)

/-- Iterated transition map from stage `K` to stage `K + d`. -/
def unperfIter (p : ℕ) [Fact p.Prime] (K : ℕ) : (d : ℕ) → (UnperfStage p K →+* UnperfStage p (K + d))
  | 0 => RingHom.id (UnperfStage p K)
  | d + 1 => (unperfStep p (K + d)).comp (unperfIter p K d)

/-- Cast along an equality of stage indices. -/
def unperfCast (p : ℕ) {K₁ K₂ : ℕ} (h : K₁ = K₂) : UnperfStage p K₁ →+* UnperfStage p K₂ :=
  h ▸ RingHom.id (UnperfStage p K₁)

theorem unperfCast_rfl (p K : ℕ) (x : UnperfStage p K) : unperfCast p rfl x = x := rfl

theorem unperfCast_trans (p : ℕ) {a b c : ℕ} (h1 : a = b) (h2 : b = c) (x : UnperfStage p a) :
    unperfCast p h2 (unperfCast p h1 x) = unperfCast p (h1.trans h2) x := by
  subst h1; subst h2; rfl

/-- Transition map from stage `K` to any stage `L ≥ K`. -/
def unperfMap (p : ℕ) [Fact p.Prime] {K L : ℕ} (h : K ≤ L) :
    UnperfStage p K →+* UnperfStage p L :=
  (unperfCast p (Nat.add_sub_cancel' h)).comp (unperfIter p K (L - K))

theorem unperfMap_refl (p K : ℕ) [Fact p.Prime] (x : UnperfStage p K) :
    unperfMap p (le_refl K) x = x := by
  unfold unperfMap
  simp only [RingHom.comp_apply]
  have haux : ∀ (d : ℕ) (hd : d = 0) (hadd : K + d = K),
      unperfCast p hadd (unperfIter p K d x) = x := by
    intro d hd hadd; subst hd; rfl
  exact haux (K - K) (Nat.sub_self K) (Nat.add_sub_cancel' (le_refl K))

private theorem unperfIter_add (p : ℕ) [Fact p.Prime] (K d₁ d₂ : ℕ) (x : UnperfStage p K) :
    unperfCast p (Nat.add_assoc K d₁ d₂) (unperfIter p (K + d₁) d₂ (unperfIter p K d₁ x)) =
      unperfIter p K (d₁ + d₂) x := by
  induction d₂ with
  | zero => rfl
  | succ d₂ ih =>
    have hstep : ∀ {M N : ℕ} (h : M = N) (y : UnperfStage p M),
        unperfCast p (congrArg (· + 1) h) (unperfStep p M y) =
          unperfStep p N (unperfCast p h y) := by
      intro M N h y; subst h; rfl
    change unperfCast p (Nat.add_assoc K d₁ (d₂ + 1))
        (unperfStep p (K + d₁ + d₂) (unperfIter p (K + d₁) d₂ (unperfIter p K d₁ x))) =
      unperfStep p (K + (d₁ + d₂)) (unperfIter p K (d₁ + d₂) x)
    rw [hstep (Nat.add_assoc K d₁ d₂), ih]

theorem unperfMap_comp (p : ℕ) [Fact p.Prime] {K L M : ℕ} (h1 : K ≤ L) (h2 : L ≤ M)
    (x : UnperfStage p K) :
    unperfMap p h2 (unperfMap p h1 x) = unperfMap p (le_trans h1 h2) x := by
  unfold unperfMap
  simp only [RingHom.comp_apply]
  have hcast_iter : ∀ {A B : ℕ} (hAB : A = B) (d : ℕ) (y : UnperfStage p A),
      unperfIter p B d (unperfCast p hAB y) =
        unperfCast p (congrArg (· + d) hAB) (unperfIter p A d y) := by
    intro A B hAB d y; subst hAB; rfl
  rw [hcast_iter (Nat.add_sub_cancel' h1) (M - L)]
  rw [unperfCast_trans]
  have h1' : (L - K) + (M - L) = M - K := by omega
  have h2' : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) (y : UnperfStage p K),
      unperfCast p (congrArg (K + ·) hd) (unperfIter p K d₁ y) = unperfIter p K d₂ y := by
    intro d₁ d₂ hd y; subst hd; rfl
  have hassoc : K + (L - K) + (M - L) = K + ((L - K) + (M - L)) := Nat.add_assoc K (L - K) (M - L)
  have hmid : K + ((L - K) + (M - L)) = K + (M - K) := congrArg (K + ·) h1'
  have hend : K + (M - K) = M := Nat.add_sub_cancel' (le_trans h1 h2)
  have hcast_eq : unperfCast p ((congrArg (· + (M - L)) (Nat.add_sub_cancel' h1)).trans (Nat.add_sub_cancel' h2))
      (unperfIter p (K + (L - K)) (M - L) (unperfIter p K (L - K) x)) =
      unperfCast p (hassoc.trans (hmid.trans hend))
      (unperfIter p (K + (L - K)) (M - L) (unperfIter p K (L - K) x)) := rfl
  rw [hcast_eq, ← unperfCast_trans p hassoc (hmid.trans hend),
    ← unperfCast_trans p hmid hend, unperfIter_add, h2' h1']

/-- **All-Prime Non-$p$-th-Power Coefficient Criterion:**
In `Polynomial (ZMod p)`, for EVERY prime $p \ge 2$, EVERY polynomial $g$, and EVERY exponent $m$
with $p \nmid m$, the coefficient `(g ^ p).coeff m` is identically $0$. -/
theorem zmodp_poly_pow_p_coeff_ndvd (p : ℕ) [Fact p.Prime] (g : Polynomial (ZMod p))
    {m : ℕ} (hm : ¬ (p ∣ m)) : (g ^ p).coeff m = 0 := by
  induction g using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [add_pow_char, Polynomial.coeff_add, ih₁, ih₂, add_zero]
  | monomial n c =>
    rw [Polynomial.monomial_pow, Polynomial.coeff_monomial]
    exact Finsupp.single_eq_of_ne (fun hEq => hm ⟨n, by rw [hEq, mul_comm]⟩)

/-- **Gabber–Ramero / `dreamer-bee` (`#35`) Polynomial Derivative Non-$p$-th-Power Criterion (All Primes $p \ge 2$):**
In $\mathbb{F}_p[X]/(X^{p^K})$ ($K \ge 1$), if the polynomial derivative `f.derivative` has ANY nonzero
coefficient at degree $< p^K$, then `mk f` is NOT a $p$-th power in `UnperfStage p K`! -/
theorem unperf_deriv_ne_zero_implies_not_pow_p (p K : ℕ) [Fact p.Prime] (hK : 1 ≤ K)
    (f : Polynomial (ZMod p))
    (hderiv : ∃ d < p ^ K, f.derivative.coeff d ≠ 0) :
    ¬ ∃ y : UnperfStage p K, y ^ p = Ideal.Quotient.mk _ f := by
  rintro ⟨y, hy⟩
  rcases Ideal.Quotient.mk_surjective y with ⟨g, rfl⟩
  rw [← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hy
  rcases hy with ⟨q, hq⟩
  have hgp_deriv : (g ^ p).derivative = 0 := by
    rw [Polynomial.derivative_pow]
    simp
  have hpK_dvd : p ∣ p ^ K := dvd_pow_self p (by omega)
  have hpK0 : Polynomial.C ((p ^ K : ℕ) : ZMod p) = 0 := by
    rw [(ZMod.natCast_eq_zero_iff (p ^ K) p).mpr hpK_dvd, map_zero]
  have hderiv_eq := congrArg Polynomial.derivative hq
  rw [Polynomial.derivative_sub, hgp_deriv, zero_sub, Polynomial.derivative_mul,
    Polynomial.derivative_X_pow, hpK0, zero_mul, zero_mul, zero_add] at hderiv_eq
  rcases hderiv with ⟨d, hd_lt, hd_ne⟩
  have hcd := congrArg (fun P : Polynomial (ZMod p) => P.coeff d) hderiv_eq
  rw [Polynomial.coeff_neg, Polynomial.coeff_X_pow_mul', ite_eq_right (not_le.mpr hd_lt)] at hcd
  exact hd_ne (neg_eq_zero.mp hcd)

private theorem coeff_finset_sum {ι : Type*} {R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private theorem unperfStepPoly_coeff_lt_p (p K m : ℕ) [Fact p.Prime] (hm : m < p) :
    (unperfStepPoly p K).coeff m = 0 := by
  unfold unperfStepPoly
  rw [Polynomial.coeff_X_pow_mul', ite_eq_right (not_le.mpr hm)]

private theorem unperfStepPoly_coeff_p (p K : ℕ) [Fact p.Prime] :
    (unperfStepPoly p K).coeff p = 1 := by
  unfold unperfStepPoly
  rw [Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_finset_sum]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0
    rw [Polynomial.coeff_X_pow, ite_eq_right]
    have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
    exact (Nat.mul_pos (Nat.pos_of_ne_zero hj0) hp1).ne
  · intro hnot
    exact absurd (Finset.mem_range.mpr (pow_pos (Fact.out : p.Prime).pos _)) hnot

private theorem unperfStepPoly_coeff_p_add_pred (p K : ℕ) [Fact p.Prime] (hK : 1 ≤ K) :
    (unperfStepPoly p K).coeff (p + (p - 1)) = 1 := by
  have hp1 : 1 ≤ p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have h2lt : 1 < p ^ (K + 1) := one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)
  unfold unperfStepPoly
  rw [Polynomial.coeff_X_pow_mul', ite_eq_left (Nat.le_add_right p (p - 1)), Nat.add_sub_cancel_left,
    coeff_finset_sum]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro j _ hj1
    rw [Polynomial.coeff_X_pow, ite_eq_right]
    intro h
    have : j * (p - 1) = 1 * (p - 1) := by simpa using h.symm
    exact hj1 (Nat.eq_of_mul_eq_mul_right hp1 this)
  · intro hnot
    exact absurd (Finset.mem_range.mpr h2lt) hnot

private theorem unperfStepPoly_coeff_between (p K d : ℕ) [Fact p.Prime] (hd0 : 0 < d) (hd1 : d < p - 1) :
    (unperfStepPoly p K).coeff (p + d) = 0 := by
  unfold unperfStepPoly
  rw [Polynomial.coeff_X_pow_mul', ite_eq_left (Nat.le_add_right p d), Nat.add_sub_cancel_left,
    coeff_finset_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [Polynomial.coeff_X_pow, ite_eq_right]
  intro h
  cases j with
  | zero => simp at h; omega
  | succ j' =>
    have : p - 1 ≤ (j' + 1) * (p - 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos j')
    omega

/-- Injectivity of `unperfStep p K`: since `unperfStepPoly p K` has leading lowest-degree term `X^p`
(with coefficient `1`), if `f(unperfStepPoly p K) ≡ 0 mod X^(p^(K+1))` then `f ≡ 0 mod X^(p^K)`. -/
theorem unperfStep_injective (p K : ℕ) [Fact p.Prime] :
    Function.Injective (unperfStep p K) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rcases Ideal.Quotient.mk_surjective x with ⟨f, rfl⟩
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  change Ideal.Quotient.mk _ (Polynomial.aeval (unperfStepPoly p K) f) = 0 at hx
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
  have hmem_ad : ∀ (n : ℕ) (t : ℕ × ℕ), t ∈ Finset.HasAntidiagonal.antidiagonal n ↔ t.1 + t.2 = n :=
    fun _ _ => Finset.HasAntidiagonal.mem_antidiagonal
  have hg_pow_lt : ∀ m j : ℕ, j < p * m → ((unperfStepPoly p K) ^ m).coeff j = 0 := by
    intro m
    induction m with
    | zero => intro j hj; omega
    | succ m ihm =>
      intro j hj
      rw [pow_succ, Polynomial.coeff_mul]
      apply Finset.sum_eq_zero; intro t ht
      rw [hmem_ad] at ht
      by_cases h1 : t.1 < p * m
      · rw [ihm t.1 h1, zero_mul]
      · have h2 : t.2 < p := by nlinarith
        rw [unperfStepPoly_coeff_lt_p p K t.2 h2, mul_zero]
  have hg_pow_eq : ∀ m : ℕ, ((unperfStepPoly p K) ^ m).coeff (p * m) = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ, Polynomial.coeff_mul, Finset.sum_eq_single (p * m, p)]
      · rw [ihm, unperfStepPoly_coeff_p, mul_one]
      · intro t ht hne
        rw [hmem_ad] at ht
        by_cases h1 : t.1 < p * m
        · rw [hg_pow_lt m t.1 h1, zero_mul]
        · by_cases h2 : t.2 < p
          · rw [unperfStepPoly_coeff_lt_p p K t.2 h2, mul_zero]
          · exact absurd (Prod.ext (by nlinarith) (by nlinarith)) hne
      · intro hnot
        exact absurd ((hmem_ad _ _).mpr (by ring)) hnot
  have hcoeff_zero : ∀ r < p ^ K, f.coeff r = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr
      have hpr_lt : p * r < p ^ (K + 1) := by
        rw [pow_succ, mul_comm (p ^ K) p]
        exact Nat.mul_lt_mul_of_pos_left hr (Fact.out : p.Prime).pos
      rcases hx with ⟨q, hq⟩
      have h0 : (Polynomial.aeval (unperfStepPoly p K) f).coeff (p * r) = 0 := by
        rw [hq, Polynomial.coeff_X_pow_mul', ite_eq_right (not_le.mpr hpr_lt)]
      have hsum_aeval : Polynomial.aeval (unperfStepPoly p K) f =
          ∑ m ∈ Finset.range (f.natDegree + 1), Polynomial.C (f.coeff m) * (unperfStepPoly p K) ^ m := by
        rw [Polynomial.aeval_eq_sum_range]
        refine Finset.sum_congr rfl fun m _ => Polynomial.smul_eq_C_mul _
      rw [hsum_aeval, coeff_finset_sum] at h0
      by_cases hr_range : r ∈ Finset.range (f.natDegree + 1)
      · rw [Finset.sum_eq_single r] at h0
        · rw [Polynomial.coeff_C_mul, hg_pow_eq r, mul_one] at h0
          exact h0
        · intro m _ hmr
          rw [Polynomial.coeff_C_mul]
          rcases lt_or_gt_of_ne hmr with hlt | hgt
          · rw [ih m hlt (lt_trans hlt hr), zero_mul]
          · have hpm : p * r < p * m := Nat.mul_lt_mul_of_pos_left hgt (Fact.out : p.Prime).pos
            rw [hg_pow_lt m (p * r) hpm, mul_zero]
        · intro hnot; exact (hnot hr_range).elim
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by
          rw [Finset.mem_range] at hr_range; omega)
  rw [Polynomial.X_pow_dvd_iff]
  exact hcoeff_zero

theorem unperfIter_injective (p K d : ℕ) [Fact p.Prime] :
    Function.Injective (unperfIter p K d) := by
  induction d with
  | zero => exact Function.injective_id
  | succ d ih => exact (unperfStep_injective p (K + d)).comp ih

theorem unperfMap_injective (p : ℕ) [Fact p.Prime] {K L : ℕ} (h : K ≤ L) :
    Function.Injective (unperfMap p h) := by
  unfold unperfMap
  have hcast_inj : ∀ {A B : ℕ} (hAB : A = B), Function.Injective (unperfCast p hAB) := by
    intro A B hAB; subst hAB; exact Function.injective_id
  exact (hcast_inj _).comp (unperfIter_injective p K (L - K))

/-- Equivalence relation on `(K : ℕ) × UnperfStage p K` defining the unperfected tower ring
$R(M_{\mathrm{crit}}^{(p),\mathrm{unperf}}) = \varinjlim_K \mathbb{F}_p[\pi_K]/(\pi_K^{p^K})$. -/
def UnperfRel (p : ℕ) [Fact p.Prime] (a b : Σ K : ℕ, UnperfStage p K) : Prop :=
  ∃ (M : ℕ) (ha : a.1 ≤ M) (hb : b.1 ≤ M), unperfMap p ha a.2 = unperfMap p hb b.2

theorem unperfRel_refl (p : ℕ) [Fact p.Prime] (a : Σ K : ℕ, UnperfStage p K) : UnperfRel p a a :=
  ⟨a.1, le_rfl, le_rfl, rfl⟩

theorem unperfRel_symm (p : ℕ) [Fact p.Prime] {a b : Σ K : ℕ, UnperfStage p K}
    (h : UnperfRel p a b) : UnperfRel p b a := by
  rcases h with ⟨M, ha, hb, heq⟩
  exact ⟨M, hb, ha, heq.symm⟩

theorem unperfRel_trans (p : ℕ) [Fact p.Prime] {a b c : Σ K : ℕ, UnperfStage p K}
    (hab : UnperfRel p a b) (hbc : UnperfRel p b c) : UnperfRel p a c := by
  rcases hab with ⟨M₁, ha1, hb1, h1⟩
  rcases hbc with ⟨M₂, hb2, hc2, h2⟩
  let M := max M₁ M₂
  have h1M : M₁ ≤ M := le_max_left _ _
  have h2M : M₂ ≤ M := le_max_right _ _
  refine ⟨M, le_trans ha1 h1M, le_trans hc2 h2M, ?_⟩
  rw [← unperfMap_comp p ha1 h1M, h1, unperfMap_comp p hb1 h1M,
    ← unperfMap_comp p hb2 h2M, h2, unperfMap_comp p hc2 h2M]

def unperfSetoid (p : ℕ) [Fact p.Prime] : Setoid (Σ K : ℕ, UnperfStage p K) where
  r := UnperfRel p
  iseqv := ⟨unperfRel_refl p, unperfRel_symm p, unperfRel_trans p⟩

/-- **The Genuine Unperfected Non-APF Critical Tower Ring**
$R(M_{\mathrm{crit}}^{(p),\mathrm{unperf}}) = \varinjlim_K \mathbb{F}_p[\pi_K]/(\pi_K^{p^K})$
for every prime $p \ge 2$. -/
def RCritUnperf (p : ℕ) [Fact p.Prime] : Type := Quotient (unperfSetoid p)

def mkRCritUnperf (p : ℕ) [Fact p.Prime] (K : ℕ) (x : UnperfStage p K) : RCritUnperf p :=
  Quotient.mk (unperfSetoid p) ⟨K, x⟩

theorem mkRCritUnperf_eq_iff (p : ℕ) [Fact p.Prime] (K₁ K₂ : ℕ)
    (x : UnperfStage p K₁) (y : UnperfStage p K₂) :
    mkRCritUnperf p K₁ x = mkRCritUnperf p K₂ y ↔
      ∃ (M : ℕ) (h1 : K₁ ≤ M) (h2 : K₂ ≤ M), unperfMap p h1 x = unperfMap p h2 y :=
  Quotient.eq (r := unperfSetoid p)

private theorem mkRCritUnperf_lift_ge (p : ℕ) [Fact p.Prime] {K L : ℕ} (h : K ≤ L)
    (x : UnperfStage p K) :
    mkRCritUnperf p K x = mkRCritUnperf p L (unperfMap p h x) := by
  rw [mkRCritUnperf_eq_iff]
  exact ⟨L, h, le_rfl, (unperfMap_refl p L _).symm⟩

private def unperfAddAux (p : ℕ) [Fact p.Prime] (a b : Σ K : ℕ, UnperfStage p K) : RCritUnperf p :=
  mkRCritUnperf p (max a.1 b.1)
    (unperfMap p (le_max_left a.1 b.1) a.2 + unperfMap p (le_max_right a.1 b.1) b.2)

private def unperfMulAux (p : ℕ) [Fact p.Prime] (a b : Σ K : ℕ, UnperfStage p K) : RCritUnperf p :=
  mkRCritUnperf p (max a.1 b.1)
    (unperfMap p (le_max_left a.1 b.1) a.2 * unperfMap p (le_max_right a.1 b.1) b.2)

private def unperfNegAux (p : ℕ) [Fact p.Prime] (a : Σ K : ℕ, UnperfStage p K) : RCritUnperf p :=
  mkRCritUnperf p a.1 (-a.2)

instance (p : ℕ) [Fact p.Prime] : Zero (RCritUnperf p) := ⟨mkRCritUnperf p 0 0⟩
instance (p : ℕ) [Fact p.Prime] : One (RCritUnperf p) := ⟨mkRCritUnperf p 0 1⟩

instance (p : ℕ) [Fact p.Prime] : Add (RCritUnperf p) where
  add := Quotient.lift₂ (unperfAddAux p) (by
    intro a₁ b₁ a₂ b₂ ha hb
    rcases ha with ⟨M₁, ha1, ha2, h1⟩
    rcases hb with ⟨M₂, hb1, hb2, h2⟩
    dsimp only [unperfAddAux]
    rw [mkRCritUnperf_eq_iff]
    let M := max (max M₁ M₂) (max (max a₁.1 b₁.1) (max a₂.1 b₂.1))
    refine ⟨M, le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _), ?_⟩
    rw [map_add, map_add, unperfMap_comp, unperfMap_comp, unperfMap_comp, unperfMap_comp]
    have hM1 : M₁ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    have hM2 : M₂ ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    rw [← unperfMap_comp p ha1 hM1, h1, unperfMap_comp p ha2 hM1,
      ← unperfMap_comp p hb1 hM2, h2, unperfMap_comp p hb2 hM2])

instance (p : ℕ) [Fact p.Prime] : Mul (RCritUnperf p) where
  mul := Quotient.lift₂ (unperfMulAux p) (by
    intro a₁ b₁ a₂ b₂ ha hb
    rcases ha with ⟨M₁, ha1, ha2, h1⟩
    rcases hb with ⟨M₂, hb1, hb2, h2⟩
    dsimp only [unperfMulAux]
    rw [mkRCritUnperf_eq_iff]
    let M := max (max M₁ M₂) (max (max a₁.1 b₁.1) (max a₂.1 b₂.1))
    refine ⟨M, le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _), ?_⟩
    rw [map_mul, map_mul, unperfMap_comp, unperfMap_comp, unperfMap_comp, unperfMap_comp]
    have hM1 : M₁ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    have hM2 : M₂ ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    rw [← unperfMap_comp p ha1 hM1, h1, unperfMap_comp p ha2 hM1,
      ← unperfMap_comp p hb1 hM2, h2, unperfMap_comp p hb2 hM2])

instance (p : ℕ) [Fact p.Prime] : Neg (RCritUnperf p) where
  neg := Quotient.lift (unperfNegAux p) (by
    intro a₁ a₂ ha
    rcases ha with ⟨M, h1, h2, heq⟩
    dsimp only [unperfNegAux]
    rw [mkRCritUnperf_eq_iff]
    exact ⟨M, h1, h2, by rw [map_neg, map_neg, heq]⟩)

theorem mkRCritUnperf_add_same (p : ℕ) [Fact p.Prime] (K : ℕ) (x y : UnperfStage p K) :
    mkRCritUnperf p K x + mkRCritUnperf p K y = mkRCritUnperf p K (x + y) := by
  change unperfAddAux p ⟨K, x⟩ ⟨K, y⟩ = mkRCritUnperf p K (x + y)
  unfold unperfAddAux
  have hmax : max K K = K := max_self K
  rw [mkRCritUnperf_eq_iff]
  refine ⟨K, le_of_eq hmax, le_rfl, ?_⟩
  rw [map_add, unperfMap_comp, unperfMap_comp, unperfMap_refl, unperfMap_refl, unperfMap_refl]

theorem mkRCritUnperf_mul_same (p : ℕ) [Fact p.Prime] (K : ℕ) (x y : UnperfStage p K) :
    mkRCritUnperf p K x * mkRCritUnperf p K y = mkRCritUnperf p K (x * y) := by
  change unperfMulAux p ⟨K, x⟩ ⟨K, y⟩ = mkRCritUnperf p K (x * y)
  unfold unperfMulAux
  have hmax : max K K = K := max_self K
  rw [mkRCritUnperf_eq_iff]
  refine ⟨K, le_of_eq hmax, le_rfl, ?_⟩
  rw [map_mul, unperfMap_comp, unperfMap_comp, unperfMap_refl, unperfMap_refl, unperfMap_refl]

theorem mkRCritUnperf_neg_same (p : ℕ) [Fact p.Prime] (K : ℕ) (x : UnperfStage p K) :
    -mkRCritUnperf p K x = mkRCritUnperf p K (-x) := rfl

theorem mkRCritUnperf_zero_eq (p : ℕ) [Fact p.Prime] (K : ℕ) :
    mkRCritUnperf p K 0 = 0 := by
  change mkRCritUnperf p K 0 = mkRCritUnperf p 0 0
  rw [mkRCritUnperf_eq_iff]
  exact ⟨K, le_rfl, Nat.zero_le K, by simp⟩

theorem mkRCritUnperf_one_eq (p : ℕ) [Fact p.Prime] (K : ℕ) :
    mkRCritUnperf p K 1 = 1 := by
  change mkRCritUnperf p K 1 = mkRCritUnperf p 0 1
  rw [mkRCritUnperf_eq_iff]
  exact ⟨K, le_rfl, Nat.zero_le K, by simp⟩

private theorem unperf_common_two (p : ℕ) [Fact p.Prime] (a b : RCritUnperf p) :
    ∃ (K : ℕ) (x y : UnperfStage p K), a = mkRCritUnperf p K x ∧ b = mkRCritUnperf p K y := by
  induction a using Quotient.inductionOn with
  | h pa =>
    induction b using Quotient.inductionOn with
    | h pb =>
      refine ⟨max pa.1 pb.1, unperfMap p (le_max_left _ _) pa.2,
        unperfMap p (le_max_right _ _) pb.2,
        mkRCritUnperf_lift_ge p _ pa.2, mkRCritUnperf_lift_ge p _ pb.2⟩

private theorem unperf_common_three (p : ℕ) [Fact p.Prime] (a b c : RCritUnperf p) :
    ∃ (K : ℕ) (x y z : UnperfStage p K),
      a = mkRCritUnperf p K x ∧ b = mkRCritUnperf p K y ∧ c = mkRCritUnperf p K z := by
  induction a using Quotient.inductionOn with
  | h pa =>
    induction b using Quotient.inductionOn with
    | h pb =>
      induction c using Quotient.inductionOn with
      | h pc =>
        let N := max (max pa.1 pb.1) pc.1
        refine ⟨N, unperfMap p (le_trans (le_max_left _ _) (le_max_left _ _)) pa.2,
          unperfMap p (le_trans (le_max_right _ _) (le_max_left _ _)) pb.2,
          unperfMap p (le_max_right _ _) pc.2,
          mkRCritUnperf_lift_ge p _ pa.2, mkRCritUnperf_lift_ge p _ pb.2,
          mkRCritUnperf_lift_ge p _ pc.2⟩

instance (p : ℕ) [Fact p.Prime] : CommRing (RCritUnperf p) where
  add_assoc a b c := by
    rcases unperf_common_three p a b c with ⟨K, x, y, z, rfl, rfl, rfl⟩
    simp only [mkRCritUnperf_add_same, add_assoc]
  zero_add a := by
    induction a using Quotient.inductionOn with
    | h pa =>
      change (0 : RCritUnperf p) + mkRCritUnperf p pa.1 pa.2 = mkRCritUnperf p pa.1 pa.2
      rw [← mkRCritUnperf_zero_eq p pa.1, mkRCritUnperf_add_same, zero_add]
  add_zero a := by
    induction a using Quotient.inductionOn with
    | h pa =>
      change mkRCritUnperf p pa.1 pa.2 + (0 : RCritUnperf p) = mkRCritUnperf p pa.1 pa.2
      rw [← mkRCritUnperf_zero_eq p pa.1, mkRCritUnperf_add_same, add_zero]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by
    induction a using Quotient.inductionOn with
    | h pa =>
      change -mkRCritUnperf p pa.1 pa.2 + mkRCritUnperf p pa.1 pa.2 = 0
      rw [mkRCritUnperf_neg_same, mkRCritUnperf_add_same, neg_add_cancel, mkRCritUnperf_zero_eq]
  add_comm a b := by
    rcases unperf_common_two p a b with ⟨K, x, y, rfl, rfl⟩
    simp only [mkRCritUnperf_add_same, add_comm]
  mul_assoc a b c := by
    rcases unperf_common_three p a b c with ⟨K, x, y, z, rfl, rfl, rfl⟩
    simp only [mkRCritUnperf_mul_same, mul_assoc]
  one_mul a := by
    induction a using Quotient.inductionOn with
    | h pa =>
      change (1 : RCritUnperf p) * mkRCritUnperf p pa.1 pa.2 = mkRCritUnperf p pa.1 pa.2
      rw [← mkRCritUnperf_one_eq p pa.1, mkRCritUnperf_mul_same, one_mul]
  mul_one a := by
    induction a using Quotient.inductionOn with
    | h pa =>
      change mkRCritUnperf p pa.1 pa.2 * (1 : RCritUnperf p) = mkRCritUnperf p pa.1 pa.2
      rw [← mkRCritUnperf_one_eq p pa.1, mkRCritUnperf_mul_same, mul_one]
  zero_mul a := by
    induction a using Quotient.inductionOn with
    | h pa =>
      change (0 : RCritUnperf p) * mkRCritUnperf p pa.1 pa.2 = 0
      rw [← mkRCritUnperf_zero_eq p pa.1, mkRCritUnperf_mul_same, zero_mul, mkRCritUnperf_zero_eq]
  mul_zero a := by
    induction a using Quotient.inductionOn with
    | h pa =>
      change mkRCritUnperf p pa.1 pa.2 * (0 : RCritUnperf p) = 0
      rw [← mkRCritUnperf_zero_eq p pa.1, mkRCritUnperf_mul_same, mul_zero, mkRCritUnperf_zero_eq]
  left_distrib a b c := by
    rcases unperf_common_three p a b c with ⟨K, x, y, z, rfl, rfl, rfl⟩
    simp only [mkRCritUnperf_add_same, mkRCritUnperf_mul_same, left_distrib]
  right_distrib a b c := by
    rcases unperf_common_three p a b c with ⟨K, x, y, z, rfl, rfl, rfl⟩
    simp only [mkRCritUnperf_add_same, mkRCritUnperf_mul_same, right_distrib]
  mul_comm a b := by
    rcases unperf_common_two p a b with ⟨K, x, y, rfl, rfl⟩
    simp only [mkRCritUnperf_mul_same, mul_comm]

/-- Canonical stage-$K$ injective ring embedding `toRCritUnperf p K : UnperfStage p K →+* RCritUnperf p`. -/
def toRCritUnperf (p : ℕ) [Fact p.Prime] (K : ℕ) : UnperfStage p K →+* RCritUnperf p where
  toFun := mkRCritUnperf p K
  map_one' := mkRCritUnperf_one_eq p K
  map_mul' x y := (mkRCritUnperf_mul_same p K x y).symm
  map_zero' := mkRCritUnperf_zero_eq p K
  map_add' x y := (mkRCritUnperf_add_same p K x y).symm

theorem toRCritUnperf_injective (p : ℕ) [Fact p.Prime] (K : ℕ) :
    Function.Injective (toRCritUnperf p K) := by
  intro x y h
  change mkRCritUnperf p K x = mkRCritUnperf p K y at h
  rw [mkRCritUnperf_eq_iff] at h
  rcases h with ⟨M, h1, _, heq⟩
  exact unperfMap_injective p h1 heq

/-- **All-Prime Exact Minimal Non-$p$-Divisible Exponent Induction (Unperfected Non-APF Tower):**
In stage $K \ge 1$, the polynomial representative $F_K \in \mathbb{F}_p[X]$ of $\pi_1$
(defined recursively by $F_1 = X$, $F_{K+1} = F_K(\mathrm{unperfStepPoly}\,p\,K)$) satisfies:
1. For every $r < 2 p^{K-1} - 1$ with $p \nmid r$, $F_K.\mathrm{coeff}\,r = 0$;
2. At $e_K := 2 p^{K-1} - 1 < p^K$, $F_K.\mathrm{coeff}\,e_K \neq 0$ (in fact $1$ for $K = 1$, $(-1)^{K-2}$ for $K \ge 2$)! -/
def unperfPi1Poly (p : ℕ) : ℕ → Polynomial (ZMod p)
  | 0 => Polynomial.X
  | 1 => Polynomial.X
  | K + 2 => Polynomial.aeval (unperfStepPoly p (K + 1)) (unperfPi1Poly p (K + 1))

private theorem unperfPi1Poly_represents (p : ℕ) [Fact p.Prime] (K : ℕ) (hK : 1 ≤ K) :
    unperfMap p hK (Ideal.Quotient.mk _ (Polynomial.X : Polynomial (ZMod p))) =
      Ideal.Quotient.mk _ (unperfPi1Poly p K) := by
  induction K with
  | zero => omega
  | succ K ih =>
    cases K with
    | zero =>
      rw [unperfMap_refl]; rfl
    | succ K' =>
      have hle : 1 ≤ K' + 1 := by omega
      have hstep : unperfMap p (Nat.le_succ (K' + 1)) (unperfMap p hle
          (Ideal.Quotient.mk _ (Polynomial.X : Polynomial (ZMod p)))) =
          unperfMap p hK (Ideal.Quotient.mk _ (Polynomial.X : Polynomial (ZMod p))) :=
        unperfMap_comp p hle (Nat.le_succ (K' + 1)) _
      rw [← hstep, ih hle]
      -- Unfold `unperfMap p (Nat.le_succ (K' + 1))` = `unperfStep p (K' + 1)`
      unfold unperfMap
      have hsub : K' + 2 - (K' + 1) = 1 := by omega
      have haux : ∀ {d : ℕ} (hd : d = 1) (z : UnperfStage p (K' + 1)),
          unperfCast p (by omega) (unperfIter p (K' + 1) d z) = unperfStep p (K' + 1) z := by
        intro d hd z; subst hd; rfl
      exact haux hsub _

private theorem unperfStepPoly_pow_non_p_min (p K m : ℕ) [Fact p.Prime] (hK : 1 ≤ K) :
    (∀ j < p * m + (p - 1), ¬ (p ∣ j) → ((unperfStepPoly p K) ^ m).coeff j = 0) ∧
    ((unperfStepPoly p K) ^ m).coeff (p * m + (p - 1)) = (m : ZMod p) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hmem_ad : ∀ (n : ℕ) (t : ℕ × ℕ), t ∈ Finset.HasAntidiagonal.antidiagonal n ↔ t.1 + t.2 = n :=
    fun _ _ => Finset.HasAntidiagonal.mem_antidiagonal
  have hlt_pm : ∀ n j : ℕ, j < p * n → ((unperfStepPoly p K) ^ n).coeff j = 0 := by
    intro n
    induction n with
    | zero => intro j hj; omega
    | succ n ihn =>
      intro j hj
      rw [pow_succ, Polynomial.coeff_mul]
      apply Finset.sum_eq_zero; intro t ht
      rw [hmem_ad] at ht
      by_cases h1 : t.1 < p * n
      · rw [ihn t.1 h1, zero_mul]
      · have h2 : t.2 < p := by nlinarith
        rw [unperfStepPoly_coeff_lt_p p K t.2 h2, mul_zero]
  have heq_pm : ∀ n : ℕ, ((unperfStepPoly p K) ^ n).coeff (p * n) = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [pow_succ, Polynomial.coeff_mul, Finset.sum_eq_single (p * n, p)]
      · rw [ihn, unperfStepPoly_coeff_p, mul_one]
      · intro t ht hne
        rw [hmem_ad] at ht
        by_cases h1 : t.1 < p * n
        · rw [hlt_pm n t.1 h1, zero_mul]
        · by_cases h2 : t.2 < p
          · rw [unperfStepPoly_coeff_lt_p p K t.2 h2, mul_zero]
          · exact absurd (Prod.ext (by nlinarith) (by nlinarith)) hne
      · intro hnot; exact absurd ((hmem_ad _ _).mpr (by ring)) hnot
  induction m with
  | zero =>
    constructor
    · intro j hj hnd
      rw [pow_zero, Polynomial.coeff_one, ite_eq_right]
      intro h0; exact hnd (by rw [h0]; exact dvd_zero p)
    · rw [pow_zero, mul_zero, zero_add, Polynomial.coeff_one, ite_eq_right (by omega), Nat.cast_zero]
  | succ m ihm =>
    constructor
    · intro j hj hnd
      rw [pow_succ, Polynomial.coeff_mul]
      apply Finset.sum_eq_zero; intro t ht
      rw [hmem_ad] at ht
      by_cases h1 : t.1 < p * m
      · rw [hlt_pm m t.1 h1, zero_mul]
      · by_cases h2 : t.2 < p
        · rw [unperfStepPoly_coeff_lt_p p K t.2 h2, mul_zero]
        · by_cases h1eq : t.1 = p * m
          · have ht2_gt : p < t.2 := by
              by_contra hle
              have ht2_eq : t.2 = p := by omega
              apply hnd
              have : j = p * (m + 1) := by linarith
              rw [this]; exact dvd_mul_right p (m + 1)
            have ht2_lt : t.2 < p + (p - 1) := by nlinarith
            have hd : t.2 = p + (t.2 - p) := by omega
            rw [hd, unperfStepPoly_coeff_between p K (t.2 - p) (by omega) (by omega), mul_zero]
          · have ht1_gt : p * m < t.1 := by omega
            have ht1_lt : t.1 < p * m + (p - 1) := by nlinarith
            have ht1_ndvd : ¬ (p ∣ t.1) := by
              intro hdiv
              rcases hdiv with ⟨q, hq⟩
              have hmq : m < q := by
                by_contra hle
                have : p * q ≤ p * m := Nat.mul_le_mul_left p (not_lt.mp hle)
                omega
              have hge : p * (m + 1) ≤ p * q := Nat.mul_le_mul_left p hmq
              rw [mul_add, mul_one] at hge
              omega
            rw [ihm.1 t.1 ht1_lt ht1_ndvd, zero_mul]
    · rw [pow_succ, Polynomial.coeff_mul]
      let target := p * (m + 1) + (p - 1)
      have hpair : ∀ t ∈ Finset.HasAntidiagonal.antidiagonal target,
          t ≠ (p * m + (p - 1), p) → t ≠ (p * m, p + (p - 1)) →
          ((unperfStepPoly p K) ^ m).coeff t.1 * (unperfStepPoly p K).coeff t.2 = 0 := by
        intro t ht hne1 hne2
        rw [hmem_ad] at ht
        have ht' : t.1 + t.2 = p * m + p + (p - 1) := by
          dsimp only [target] at ht; rw [mul_add, mul_one] at ht; exact ht
        by_cases h1 : t.1 < p * m
        · rw [hlt_pm m t.1 h1, zero_mul]
        · by_cases h2 : t.2 < p
          · rw [unperfStepPoly_coeff_lt_p p K t.2 h2, mul_zero]
          · by_cases h1eq : t.1 = p * m
            · have : t.2 = p + (p - 1) := by omega
              exact (hne2 (Prod.ext h1eq this)).elim
            · by_cases h2eq : t.2 = p
              · have : t.1 = p * m + (p - 1) := by omega
                exact (hne1 (Prod.ext this h2eq)).elim
              · have ht1_gt : p * m < t.1 := by omega
                have ht1_lt : t.1 < p * m + (p - 1) := by omega
                have ht1_ndvd : ¬ (p ∣ t.1) := by
                  intro hdiv; rcases hdiv with ⟨q, hq⟩
                  have hmq : m < q := by
                    by_contra hle
                    have : p * q ≤ p * m := Nat.mul_le_mul_left p (not_lt.mp hle)
                    omega
                  have hge : p * (m + 1) ≤ p * q := Nat.mul_le_mul_left p hmq
                  rw [mul_add, mul_one] at hge
                  omega
                rw [ihm.1 t.1 ht1_lt ht1_ndvd, zero_mul]
      have hmem1 : (p * m + (p - 1), p) ∈ Finset.HasAntidiagonal.antidiagonal target := by
        rw [hmem_ad]; dsimp only [target]; ring
      have hmem2 : (p * m, p + (p - 1)) ∈ Finset.HasAntidiagonal.antidiagonal target := by
        rw [hmem_ad]; dsimp only [target]; ring
      have hdisj : (p * m + (p - 1), p) ≠ (p * m, p + (p - 1)) := by
        intro h; have := congrArg Prod.fst h; omega
      have hsub : ({(p * m + (p - 1), p), (p * m, p + (p - 1))} : Finset (ℕ × ℕ)) ⊆
          Finset.HasAntidiagonal.antidiagonal target := by
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact hmem1
        · rw [Finset.mem_singleton.mp ht']; exact hmem2
      change ∑ t ∈ Finset.HasAntidiagonal.antidiagonal target,
        ((unperfStepPoly p K) ^ m).coeff t.1 * (unperfStepPoly p K).coeff t.2 = ((m + 1 : ℕ) : ZMod p)
      rw [← Finset.sum_subset hsub (fun t ht hnot => by
        apply hpair t ht
        · intro heq; exact hnot (heq ▸ Finset.mem_insert_self _ _)
        · intro heq; exact hnot (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr heq)))]
      rw [Finset.sum_pair hdisj, ihm.2, unperfStepPoly_coeff_p, heq_pm m,
        unperfStepPoly_coeff_p_add_pred p K hK]
      push_cast; ring

theorem unperf_pi1_min_non_p_coeff (p K : ℕ) [Fact p.Prime] (hK : 1 ≤ K) :
    let eK := 2 * p ^ (K - 1) - 1
    eK < p ^ K ∧ ¬ (p ∣ eK) ∧
    (∀ j < eK, ¬ (p ∣ j) → (unperfPi1Poly p K).coeff j = 0) ∧
    (unperfPi1Poly p K).coeff eK ≠ 0 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  induction K with
  | zero => omega
  | succ K ih =>
    cases K with
    | zero =>
      dsimp only [unperfPi1Poly]
      have h1 : 2 * p ^ (1 - 1) - 1 = 1 := by simp
      refine ⟨by rw [h1, pow_one]; omega, ?_, ?_, ?_⟩
      · rw [h1]; exact (Fact.out : p.Prime).not_dvd_one
      · intro j hj hnd
        rw [h1] at hj
        have hj0 : j = 0 := by omega
        subst hj0; exact (hnd (dvd_zero p)).elim
      · rw [h1]; simp
    | succ K' =>
      rcases ih (by omega) with ⟨he_lt, he_ndvd, he_zero, he_ne⟩
      set ePrev := 2 * p ^ K' - 1
      set eNext := 2 * p ^ (K' + 1) - 1
      have hpK_pos : 1 ≤ p ^ K' := Nat.one_le_pow K' p hp_pos
      have heNext_eq : eNext = p * ePrev + (p - 1) := by
        dsimp only [eNext, ePrev]
        rw [pow_succ, mul_comm (p ^ K') p]
        have : 2 * (p * p ^ K') = p * (2 * p ^ K') := by ring
        rw [this]
        have h2p : 1 ≤ 2 * p ^ K' := by omega
        have hsub : p * (2 * p ^ K' - 1) = p * (2 * p ^ K') - p := by
          simpa [mul_one] using Nat.mul_sub_left_distrib p (2 * p ^ K') 1
        rw [hsub]
        have : p ≤ p * (2 * p ^ K') := Nat.le_mul_of_pos_right p h2p
        omega
      have heNext_lt : eNext < p ^ (K' + 2) := by
        dsimp only [eNext]
        have hstep : p ^ (K' + 2) = p * p ^ (K' + 1) := by rw [pow_succ, mul_comm]
        rw [hstep]
        have hpos : 1 ≤ p ^ (K' + 1) := Nat.one_le_pow _ p hp_pos
        have h2le : 2 * p ^ (K' + 1) ≤ p * p ^ (K' + 1) := Nat.mul_le_mul_right _ hp2
        omega
      have heNext_ndvd : ¬ (p ∣ eNext) := by
        rw [heNext_eq]
        intro hdiv
        have hd2 : p ∣ p - 1 := (Nat.dvd_add_right (dvd_mul_right p ePrev)).mp hdiv
        have := Nat.le_of_dvd (by omega) hd2
        omega
      have hdiv_zero : ∀ m j : ℕ, p ∣ m → ¬ (p ∣ j) →
          ((unperfStepPoly p (K' + 1)) ^ m).coeff j = 0 := by
        rintro m j ⟨q, rfl⟩ hnd
        rw [mul_comm p q, pow_mul]
        exact zmodp_poly_pow_p_coeff_ndvd p _ hnd
      have hsum_eq : unperfPi1Poly p (K' + 2) =
          ∑ m ∈ Finset.range ((unperfPi1Poly p (K' + 1)).natDegree + 1),
            Polynomial.C ((unperfPi1Poly p (K' + 1)).coeff m) * (unperfStepPoly p (K' + 1)) ^ m := by
        change Polynomial.aeval (unperfStepPoly p (K' + 1)) (unperfPi1Poly p (K' + 1)) = _
        rw [Polynomial.aeval_eq_sum_range]
        refine Finset.sum_congr rfl fun m _ => Polynomial.smul_eq_C_mul _
      change eNext < p ^ (K' + 2) ∧ ¬ (p ∣ eNext) ∧
        (∀ j < eNext, ¬ (p ∣ j) → (unperfPi1Poly p (K' + 2)).coeff j = 0) ∧
        (unperfPi1Poly p (K' + 2)).coeff eNext ≠ 0
      refine ⟨heNext_lt, heNext_ndvd, ?_, ?_⟩
      · intro j hj hnd
        rw [hsum_eq, coeff_finset_sum]
        apply Finset.sum_eq_zero; intro m _
        rw [Polynomial.coeff_C_mul]
        by_cases hpm : p ∣ m
        · rw [hdiv_zero m j hpm hnd, mul_zero]
        · by_cases hm_lt : m < ePrev
          · rw [he_zero m hm_lt hpm, zero_mul]
          · have hj_lt : j < p * m + (p - 1) := by
              have : p * ePrev ≤ p * m := Nat.mul_le_mul_left p (not_lt.mp hm_lt)
              omega
            rw [(unperfStepPoly_pow_non_p_min p (K' + 1) m (by omega)).1 j hj_lt hnd, mul_zero]
      · rw [hsum_eq, coeff_finset_sum]
        have hePrev_mem : ePrev ∈ Finset.range ((unperfPi1Poly p (K' + 1)).natDegree + 1) := by
          rw [Finset.mem_range]
          exact Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero he_ne)
        rw [Finset.sum_eq_single ePrev]
        · rw [Polynomial.coeff_C_mul, heNext_eq,
            (unperfStepPoly_pow_non_p_min p (K' + 1) ePrev (by omega)).2]
          have hePrev_cast_ne : (ePrev : ZMod p) ≠ 0 := by
            intro h0; exact he_ndvd ((ZMod.natCast_eq_zero_iff ePrev p).mp h0)
          exact mul_ne_zero he_ne hePrev_cast_ne
        · intro m _ hm_ne
          rw [Polynomial.coeff_C_mul]
          by_cases hpm : p ∣ m
          · rw [hdiv_zero m eNext hpm heNext_ndvd, mul_zero]
          · rcases lt_or_gt_of_ne hm_ne with hlt | hgt
            · rw [he_zero m hlt hpm, zero_mul]
            · have hlt2 : eNext < p * m + (p - 1) := by
                have : p * ePrev < p * m := Nat.mul_lt_mul_of_pos_left hgt hp_pos
                omega
              rw [(unperfStepPoly_pow_non_p_min p (K' + 1) m (by omega)).1 eNext hlt2 heNext_ndvd,
                mul_zero]
        · intro hnot; exact (hnot hePrev_mem).elim

/-- **HEADLINE THEOREM 3A-I (All-Prime Unperfected Non-APF Non-Frobenius-Surjectivity):**
For EVERY prime $p \ge 2$, the element $\pi_1 := \mathrm{toRCritUnperf}\,p\,1\,(\bar{X})$ has
NO $p$-th root in `RCritUnperf p`! -/
theorem RCritUnperf_not_frobenius_surjective (p : ℕ) [Fact p.Prime] :
    ¬ (∀ x : RCritUnperf p, ∃ y : RCritUnperf p, y ^ p = x) := by
  intro hsurj
  let pi1 : RCritUnperf p := toRCritUnperf p 1 (Ideal.Quotient.mk _ Polynomial.X)
  rcases hsurj pi1 with ⟨y, hy⟩
  induction y using Quotient.inductionOn with
  | h py =>
    let K := max 1 py.1
    have h1K : 1 ≤ K := le_max_left 1 py.1
    have hpyK : py.1 ≤ K := le_max_right 1 py.1
    have hy_lift : Quotient.mk (unperfSetoid p) py = toRCritUnperf p K (unperfMap p hpyK py.2) :=
      mkRCritUnperf_lift_ge p hpyK py.2
    have hpi1_lift : pi1 = toRCritUnperf p K (unperfMap p h1K (Ideal.Quotient.mk _ Polynomial.X)) :=
      mkRCritUnperf_lift_ge p h1K _
    rw [hy_lift, hpi1_lift, ← map_pow] at hy
    have hstage := toRCritUnperf_injective p K hy
    rw [unperfPi1Poly_represents p K h1K] at hstage
    rcases Ideal.Quotient.mk_surjective (unperfMap p hpyK py.2) with ⟨g, hg⟩
    rw [← hg, ← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hstage
    rcases hstage with ⟨q, hq⟩
    rcases unperf_pi1_min_non_p_coeff p K h1K with ⟨he_lt, he_ndvd, _, he_ne⟩
    have hce := congrArg (fun P : Polynomial (ZMod p) => P.coeff (2 * p ^ (K - 1) - 1)) hq
    rw [Polynomial.coeff_sub, zmodp_poly_pow_p_coeff_ndvd p g he_ndvd, zero_sub,
      Polynomial.coeff_X_pow_mul', ite_eq_right (not_le.mpr he_lt)] at hce
    exact he_ne (neg_eq_zero.mp hce)

open scoped FirstOrder in
/-- Formal $\forall\exists$ sentence in `FirstOrder.Language.ring`:
$\forall x\,\exists y,\, y^p = x$ (Frobenius surjectivity). -/
def frobSurjSentence (p : ℕ) : FirstOrder.Language.ring.Sentence :=
  FirstOrder.Language.BoundedFormula.all
    (FirstOrder.Language.BoundedFormula.ex
      ((ringTermPow (FirstOrder.Language.Term.var (Sum.inr (1 : Fin 2))) p).bdEqual
        (FirstOrder.Language.Term.var (Sum.inr (0 : Fin 2)))))

open scoped FirstOrder in
/-- Helper: any commutative ring `R` satisfies `frobSurjSentence p` iff `∀ x : R, ∃ y : R, y ^ p = x`. -/
theorem frobSurjSentence_realize_iff (p : ℕ) (R : Type*) [CommRing R]
    [FirstOrder.Ring.CompatibleRing R] :
    (R ⊨ frobSurjSentence p) ↔ (∀ x : R, ∃ y : R, y ^ p = x) := by
  simp only [frobSurjSentence, FirstOrder.Language.Sentence.Realize,
    FirstOrder.Language.Formula.Realize, FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_ex, FirstOrder.Language.BoundedFormula.realize_bdEqual]
  have hpow : ∀ (v : Empty ⊕ Fin 2 → R) (t : FirstOrder.Language.ring.Term (Empty ⊕ Fin 2)) (n : ℕ),
      (ringTermPow t n).realize v = (t.realize v) ^ n := by
    intro v t n
    induction n with
    | zero => simp [ringTermPow, FirstOrder.Ring.CompatibleRing.funMap_one]
    | succ k ih =>
      simp [ringTermPow, FirstOrder.Ring.CompatibleRing.funMap_mul, ih, pow_succ]
  constructor <;> intro h x <;> rcases h x with ⟨y, hy⟩ <;> refine ⟨y, ?_⟩
  · rw [hpow] at hy
    simpa [Fin.snoc] using hy
  · rw [hpow]
    simpa [Fin.snoc] using hy

end UnperfectedNonAPF

/-! ## Section 2 (Target 3A): Perfected Non-APF `RCrit p`, Existential Closure `RCrit p ⪯_∃ R1Ultra p`, `PAD`, & All-Prime `RCrit p ≇ R1Quot p` -/

section PerfectedRCritCore

/-- Iterated application of `asExtEmbed p` as a ring homomorphism `R1Quot p →+* R1Quot p`. -/
def asExtIter (p : ℕ) [Fact p.Prime] : ℕ → (R1Quot p →+* R1Quot p)
  | 0 => RingHom.id (R1Quot p)
  | k + 1 => (asExtEmbed p).comp (asExtIter p k)

theorem asExtIter_zero (p : ℕ) [Fact p.Prime] (x : R1Quot p) :
    asExtIter p 0 x = x := rfl

theorem asExtIter_succ (p : ℕ) [Fact p.Prime] (k : ℕ) (x : R1Quot p) :
    asExtIter p (k + 1) x = asExtEmbed p (asExtIter p k x) := rfl

theorem asExtIter_add (p : ℕ) [Fact p.Prime] (m n : ℕ) (x : R1Quot p) :
    asExtIter p (m + n) x = asExtIter p m (asExtIter p n x) := by
  induction m with
  | zero => simp [asExtIter_zero]
  | succ m ih => rw [Nat.succ_add, asExtIter_succ, asExtIter_succ, ih]

theorem asExtIter_comm_embed (p : ℕ) [Fact p.Prime] (k : ℕ) (x : R1Quot p) :
    asExtIter p k (asExtEmbed p x) = asExtEmbed p (asExtIter p k x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [asExtIter_succ, asExtIter_succ, ih]

theorem asExtIter_injective (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Function.Injective (asExtIter p k) := by
  induction k with
  | zero => exact Function.injective_id
  | succ k ih => exact (asExtEmbed_injective p).comp ih

theorem asExtIter_preserves_dvd (p : ℕ) [Fact p.Prime] (k : ℕ) (x y : R1Quot p) :
    asExtIter p k x ∣ asExtIter p k y ↔ x ∣ y := by
  induction k with
  | zero => simp [asExtIter_zero]
  | succ k ih => rw [asExtIter_succ, asExtIter_succ, asExtEmbed_preserves_dvd, ih]

/-- Equivalence relation on `ℕ × R1Quot p` defining the perfected direct limit `RCrit p`. -/
def RCritRel (p : ℕ) [Fact p.Prime] (a b : ℕ × R1Quot p) : Prop :=
  ∃ k : ℕ, a.1 ≤ k ∧ b.1 ≤ k ∧ asExtIter p (k - a.1) a.2 = asExtIter p (k - b.1) b.2

theorem rcritRel_refl (p : ℕ) [Fact p.Prime] (a : ℕ × R1Quot p) : RCritRel p a a :=
  ⟨a.1, le_rfl, le_rfl, rfl⟩

theorem rcritRel_symm (p : ℕ) [Fact p.Prime] {a b : ℕ × R1Quot p}
    (h : RCritRel p a b) : RCritRel p b a := by
  rcases h with ⟨k, ha, hb, heq⟩
  exact ⟨k, hb, ha, heq.symm⟩

theorem rcritRel_trans (p : ℕ) [Fact p.Prime] {a b c : ℕ × R1Quot p}
    (hab : RCritRel p a b) (hbc : RCritRel p b c) : RCritRel p a c := by
  rcases hab with ⟨k₁, ha1, hb1, h1⟩
  rcases hbc with ⟨k₂, hb2, hc2, h2⟩
  refine ⟨max k₁ k₂, le_trans ha1 (le_max_left _ _), le_trans hc2 (le_max_right _ _), ?_⟩
  have h1' : max k₁ k₂ - a.1 = (max k₁ k₂ - k₁) + (k₁ - a.1) := by omega
  have h2' : max k₁ k₂ - b.1 = (max k₁ k₂ - k₁) + (k₁ - b.1) := by omega
  have h3' : max k₁ k₂ - b.1 = (max k₁ k₂ - k₂) + (k₂ - b.1) := by omega
  have h4' : max k₁ k₂ - c.1 = (max k₁ k₂ - k₂) + (k₂ - c.1) := by omega
  rw [h1', asExtIter_add, h1, ← asExtIter_add, ← h2', h3', asExtIter_add, h2, ← asExtIter_add, ← h4']

def rcritSetoid (p : ℕ) [Fact p.Prime] : Setoid (ℕ × R1Quot p) where
  r := RCritRel p
  iseqv := ⟨rcritRel_refl p, rcritRel_symm p, rcritRel_trans p⟩

/-- The perfected non-APF iterated critical Artin–Schreier tower ring
$R(M_{\mathrm{crit}}^{(p),\mathrm{perf}}) = \varinjlim (R_1 \xrightarrow{\sigma} R_1 \xrightarrow{\sigma} \cdots)$
for any prime $p \ge 2$. -/
def RCrit (p : ℕ) [Fact p.Prime] : Type := Quotient (rcritSetoid p)

def mkRCrit (p : ℕ) [Fact p.Prime] (n : ℕ) (x : R1Quot p) : RCrit p :=
  Quotient.mk (rcritSetoid p) (n, x)

theorem mkRCrit_eq_iff (p : ℕ) [Fact p.Prime] (n m : ℕ) (x y : R1Quot p) :
    mkRCrit p n x = mkRCrit p m y ↔
      ∃ k : ℕ, n ≤ k ∧ m ≤ k ∧ asExtIter p (k - n) x = asExtIter p (k - m) y :=
  Quotient.eq (r := rcritSetoid p)

theorem mkRCrit_shift_one (p : ℕ) [Fact p.Prime] (n : ℕ) (x : R1Quot p) :
    mkRCrit p (n + 1) (asExtEmbed p x) = mkRCrit p n x := by
  rw [mkRCrit_eq_iff]
  exact ⟨n + 1, le_rfl, Nat.le_succ n, by simp [asExtIter_zero, asExtIter_succ]⟩

private def rcritAddAux (p : ℕ) [Fact p.Prime] (a b : ℕ × R1Quot p) : RCrit p :=
  mkRCrit p (max a.1 b.1)
    (asExtIter p (max a.1 b.1 - a.1) a.2 + asExtIter p (max a.1 b.1 - b.1) b.2)

private def rcritMulAux (p : ℕ) [Fact p.Prime] (a b : ℕ × R1Quot p) : RCrit p :=
  mkRCrit p (max a.1 b.1)
    (asExtIter p (max a.1 b.1 - a.1) a.2 * asExtIter p (max a.1 b.1 - b.1) b.2)

private def rcritNegAux (p : ℕ) [Fact p.Prime] (a : ℕ × R1Quot p) : RCrit p :=
  mkRCrit p a.1 (-a.2)

instance (p : ℕ) [Fact p.Prime] : Zero (RCrit p) := ⟨mkRCrit p 0 0⟩
instance (p : ℕ) [Fact p.Prime] : One (RCrit p) := ⟨mkRCrit p 0 1⟩

instance (p : ℕ) [Fact p.Prime] : Add (RCrit p) where
  add := Quotient.lift₂ (rcritAddAux p) (by
    intro a₁ b₁ a₂ b₂ ha hb
    rcases ha with ⟨k₁, ha1, ha2, h1⟩
    rcases hb with ⟨k₂, hb1, hb2, h2⟩
    dsimp only [rcritAddAux]
    rw [mkRCrit_eq_iff]
    let K := max (max k₁ k₂) (max (max a₁.1 b₁.1) (max a₂.1 b₂.1))
    refine ⟨K, le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _), ?_⟩
    rw [map_add, map_add, ← asExtIter_add, ← asExtIter_add, ← asExtIter_add, ← asExtIter_add]
    have e1 : K - max a₁.1 b₁.1 + (max a₁.1 b₁.1 - a₁.1) = (K - k₁) + (k₁ - a₁.1) := by omega
    have e2 : K - max a₂.1 b₂.1 + (max a₂.1 b₂.1 - a₂.1) = (K - k₁) + (k₁ - a₂.1) := by omega
    have e3 : K - max a₁.1 b₁.1 + (max a₁.1 b₁.1 - b₁.1) = (K - k₂) + (k₂ - b₁.1) := by omega
    have e4 : K - max a₂.1 b₂.1 + (max a₂.1 b₂.1 - b₂.1) = (K - k₂) + (k₂ - b₂.1) := by omega
    rw [e1, e2, e3, e4, asExtIter_add, asExtIter_add, asExtIter_add, asExtIter_add, h1, h2])

instance (p : ℕ) [Fact p.Prime] : Mul (RCrit p) where
  mul := Quotient.lift₂ (rcritMulAux p) (by
    intro a₁ b₁ a₂ b₂ ha hb
    rcases ha with ⟨k₁, ha1, ha2, h1⟩
    rcases hb with ⟨k₂, hb1, hb2, h2⟩
    dsimp only [rcritMulAux]
    rw [mkRCrit_eq_iff]
    let K := max (max k₁ k₂) (max (max a₁.1 b₁.1) (max a₂.1 b₂.1))
    refine ⟨K, le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _), ?_⟩
    rw [map_mul, map_mul, ← asExtIter_add, ← asExtIter_add, ← asExtIter_add, ← asExtIter_add]
    have e1 : K - max a₁.1 b₁.1 + (max a₁.1 b₁.1 - a₁.1) = (K - k₁) + (k₁ - a₁.1) := by omega
    have e2 : K - max a₂.1 b₂.1 + (max a₂.1 b₂.1 - a₂.1) = (K - k₁) + (k₁ - a₂.1) := by omega
    have e3 : K - max a₁.1 b₁.1 + (max a₁.1 b₁.1 - b₁.1) = (K - k₂) + (k₂ - b₁.1) := by omega
    have e4 : K - max a₂.1 b₂.1 + (max a₂.1 b₂.1 - b₂.1) = (K - k₂) + (k₂ - b₂.1) := by omega
    rw [e1, e2, e3, e4, asExtIter_add, asExtIter_add, asExtIter_add, asExtIter_add, h1, h2])

instance (p : ℕ) [Fact p.Prime] : Neg (RCrit p) where
  neg := Quotient.lift (rcritNegAux p) (by
    intro a₁ a₂ ha
    rcases ha with ⟨k, h1, h2, heq⟩
    dsimp only [rcritNegAux]
    rw [mkRCrit_eq_iff]
    exact ⟨k, h1, h2, by rw [map_neg, map_neg, heq]⟩)

theorem mkRCrit_add_same (p : ℕ) [Fact p.Prime] (n : ℕ) (x y : R1Quot p) :
    mkRCrit p n x + mkRCrit p n y = mkRCrit p n (x + y) := by
  change rcritAddAux p (n, x) (n, y) = mkRCrit p n (x + y)
  simp [rcritAddAux, asExtIter_zero]

theorem mkRCrit_mul_same (p : ℕ) [Fact p.Prime] (n : ℕ) (x y : R1Quot p) :
    mkRCrit p n x * mkRCrit p n y = mkRCrit p n (x * y) := by
  change rcritMulAux p (n, x) (n, y) = mkRCrit p n (x * y)
  simp [rcritMulAux, asExtIter_zero]

theorem mkRCrit_neg_same (p : ℕ) [Fact p.Prime] (n : ℕ) (x : R1Quot p) :
    -mkRCrit p n x = mkRCrit p n (-x) := rfl

theorem mkRCrit_zero_eq (p : ℕ) [Fact p.Prime] (n : ℕ) :
    mkRCrit p n 0 = 0 := by
  change mkRCrit p n 0 = mkRCrit p 0 0
  rw [mkRCrit_eq_iff]
  exact ⟨n, le_rfl, Nat.zero_le n, by simp⟩

theorem mkRCrit_one_eq (p : ℕ) [Fact p.Prime] (n : ℕ) :
    mkRCrit p n 1 = 1 := by
  change mkRCrit p n 1 = mkRCrit p 0 1
  rw [mkRCrit_eq_iff]
  exact ⟨n, le_rfl, Nat.zero_le n, by simp⟩

private theorem mkRCrit_lift_ge (p : ℕ) [Fact p.Prime] {n k : ℕ} (h : n ≤ k) (x : R1Quot p) :
    mkRCrit p n x = mkRCrit p k (asExtIter p (k - n) x) := by
  rw [mkRCrit_eq_iff]
  exact ⟨k, h, le_rfl, by simp [asExtIter_zero]⟩

private theorem exists_common_stage_two (p : ℕ) [Fact p.Prime] (a b : RCrit p) :
    ∃ (n : ℕ) (x y : R1Quot p), a = mkRCrit p n x ∧ b = mkRCrit p n y := by
  induction a using Quotient.inductionOn with
  | h pa =>
    induction b using Quotient.inductionOn with
    | h pb =>
      refine ⟨max pa.1 pb.1, asExtIter p (max pa.1 pb.1 - pa.1) pa.2,
        asExtIter p (max pa.1 pb.1 - pb.1) pb.2,
        mkRCrit_lift_ge p (le_max_left _ _) pa.2, mkRCrit_lift_ge p (le_max_right _ _) pb.2⟩

private theorem exists_common_stage_three (p : ℕ) [Fact p.Prime] (a b c : RCrit p) :
    ∃ (n : ℕ) (x y z : R1Quot p),
      a = mkRCrit p n x ∧ b = mkRCrit p n y ∧ c = mkRCrit p n z := by
  induction a using Quotient.inductionOn with
  | h pa =>
    induction b using Quotient.inductionOn with
    | h pb =>
      induction c using Quotient.inductionOn with
      | h pc =>
        let N := max (max pa.1 pb.1) pc.1
        refine ⟨N, asExtIter p (N - pa.1) pa.2, asExtIter p (N - pb.1) pb.2,
          asExtIter p (N - pc.1) pc.2,
          mkRCrit_lift_ge p (le_trans (le_max_left _ _) (le_max_left _ _)) pa.2,
          mkRCrit_lift_ge p (le_trans (le_max_right _ _) (le_max_left _ _)) pb.2,
          mkRCrit_lift_ge p (le_max_right _ _) pc.2⟩

instance (p : ℕ) [Fact p.Prime] : CommRing (RCrit p) where
  add_assoc a b c := by
    rcases exists_common_stage_three p a b c with ⟨n, x, y, z, rfl, rfl, rfl⟩
    simp only [mkRCrit_add_same, add_assoc]
  zero_add a := by
    induction a using Quotient.inductionOn with
    | h pa =>
      change (0 : RCrit p) + mkRCrit p pa.1 pa.2 = mkRCrit p pa.1 pa.2
      rw [← mkRCrit_zero_eq p pa.1, mkRCrit_add_same, zero_add]
  add_zero a := by
    induction a using Quotient.inductionOn with
    | h pa =>
      change mkRCrit p pa.1 pa.2 + (0 : RCrit p) = mkRCrit p pa.1 pa.2
      rw [← mkRCrit_zero_eq p pa.1, mkRCrit_add_same, add_zero]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by
    induction a using Quotient.inductionOn with
    | h pa =>
      change -mkRCrit p pa.1 pa.2 + mkRCrit p pa.1 pa.2 = 0
      rw [mkRCrit_neg_same, mkRCrit_add_same, neg_add_cancel, mkRCrit_zero_eq]
  add_comm a b := by
    rcases exists_common_stage_two p a b with ⟨n, x, y, rfl, rfl⟩
    simp only [mkRCrit_add_same, add_comm]
  mul_assoc a b c := by
    rcases exists_common_stage_three p a b c with ⟨n, x, y, z, rfl, rfl, rfl⟩
    simp only [mkRCrit_mul_same, mul_assoc]
  one_mul a := by
    induction a using Quotient.inductionOn with
    | h pa =>
      change (1 : RCrit p) * mkRCrit p pa.1 pa.2 = mkRCrit p pa.1 pa.2
      rw [← mkRCrit_one_eq p pa.1, mkRCrit_mul_same, one_mul]
  mul_one a := by
    induction a using Quotient.inductionOn with
    | h pa =>
      change mkRCrit p pa.1 pa.2 * (1 : RCrit p) = mkRCrit p pa.1 pa.2
      rw [← mkRCrit_one_eq p pa.1, mkRCrit_mul_same, mul_one]
  zero_mul a := by
    induction a using Quotient.inductionOn with
    | h pa =>
      change (0 : RCrit p) * mkRCrit p pa.1 pa.2 = 0
      rw [← mkRCrit_zero_eq p pa.1, mkRCrit_mul_same, zero_mul, mkRCrit_zero_eq]
  mul_zero a := by
    induction a using Quotient.inductionOn with
    | h pa =>
      change mkRCrit p pa.1 pa.2 * (0 : RCrit p) = 0
      rw [← mkRCrit_zero_eq p pa.1, mkRCrit_mul_same, mul_zero, mkRCrit_zero_eq]
  left_distrib a b c := by
    rcases exists_common_stage_three p a b c with ⟨n, x, y, z, rfl, rfl, rfl⟩
    simp only [mkRCrit_add_same, mkRCrit_mul_same, left_distrib]
  right_distrib a b c := by
    rcases exists_common_stage_three p a b c with ⟨n, x, y, z, rfl, rfl, rfl⟩
    simp only [mkRCrit_add_same, mkRCrit_mul_same, right_distrib]
  mul_comm a b := by
    rcases exists_common_stage_two p a b with ⟨n, x, y, rfl, rfl⟩
    simp only [mkRCrit_mul_same, mul_comm]

/-- Canonical stage-$n$ ring embedding `toRCrit p n : R1Quot p →+* RCrit p`. -/
def toRCrit (p : ℕ) [Fact p.Prime] (n : ℕ) : R1Quot p →+* RCrit p where
  toFun := mkRCrit p n
  map_one' := mkRCrit_one_eq p n
  map_mul' x y := (mkRCrit_mul_same p n x y).symm
  map_zero' := mkRCrit_zero_eq p n
  map_add' x y := (mkRCrit_add_same p n x y).symm

theorem toRCrit_injective (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Function.Injective (toRCrit p n) := by
  intro x y h
  change mkRCrit p n x = mkRCrit p n y at h
  rw [mkRCrit_eq_iff] at h
  rcases h with ⟨k, _, _, heq⟩
  exact asExtIter_injective p (k - n) heq

theorem toRCrit_asExtEmbed (p : ℕ) [Fact p.Prime] (n : ℕ) (x : R1Quot p) :
    toRCrit p (n + 1) (asExtEmbed p x) = toRCrit p n x :=
  mkRCrit_shift_one p n x

theorem exists_toRCrit (p : ℕ) [Fact p.Prime] (z : RCrit p) :
    ∃ (n : ℕ) (x : R1Quot p), toRCrit p n x = z := by
  induction z using Quotient.inductionOn with
  | h pz => exact ⟨pz.1, pz.2, rfl⟩

theorem toRCrit_preserves_dvd (p : ℕ) [Fact p.Prime] (n : ℕ) (x y : R1Quot p) :
    toRCrit p n x ∣ toRCrit p n y ↔ x ∣ y := by
  constructor
  · rintro ⟨w, hw⟩
    rcases exists_toRCrit p w with ⟨m, u, rfl⟩
    let K := max n m
    have hx : toRCrit p n x = toRCrit p K (asExtIter p (K - n) x) :=
      mkRCrit_lift_ge p (le_max_left n m) x
    have hy : toRCrit p n y = toRCrit p K (asExtIter p (K - n) y) :=
      mkRCrit_lift_ge p (le_max_left n m) y
    have hu : toRCrit p m u = toRCrit p K (asExtIter p (K - m) u) :=
      mkRCrit_lift_ge p (le_max_right n m) u
    rw [hx, hy, hu, ← map_mul] at hw
    have heq := toRCrit_injective p K hw
    exact (asExtIter_preserves_dvd p (K - n) x y).mp ⟨asExtIter p (K - m) u, heq⟩
  · rintro ⟨u, rfl⟩
    exact ⟨toRCrit p n u, by rw [map_mul]⟩

/-- Canonical shift ring automorphism `rcritShift p : RCrit p ≃+* RCrit p`. -/
def rcritShift (p : ℕ) [Fact p.Prime] : RCrit p ≃+* RCrit p where
  toFun := Quotient.lift (fun a => mkRCrit p (a.1 + 1) a.2) (by
    intro a b hab
    rcases hab with ⟨k, ha, hb, heq⟩
    rw [mkRCrit_eq_iff]
    refine ⟨k + 1, Nat.succ_le_succ ha, Nat.succ_le_succ hb, ?_⟩
    simpa [Nat.succ_sub_succ] using heq)
  invFun := Quotient.lift (fun a => match a.1 with
    | 0 => mkRCrit p 0 (asExtEmbed p a.2)
    | m + 1 => mkRCrit p m a.2) (by
    intro a b hab
    rcases hab with ⟨k, ha, hb, heq⟩
    rcases a with ⟨na, xa⟩; rcases b with ⟨nb, xb⟩
    dsimp only at ha hb heq ⊢
    cases na with
    | zero =>
      cases nb with
      | zero =>
        rw [mkRCrit_eq_iff]
        refine ⟨k, Nat.zero_le k, Nat.zero_le k, ?_⟩
        simp only [Nat.sub_zero] at heq ⊢
        rw [asExtIter_comm_embed, asExtIter_comm_embed, heq]
      | succ mb =>
        rw [mkRCrit_eq_iff]
        refine ⟨k, Nat.zero_le k, by omega, ?_⟩
        simp only [Nat.sub_zero] at heq ⊢
        have hsub : k - mb = 1 + (k - (mb + 1)) := by omega
        rw [asExtIter_comm_embed, heq, hsub, asExtIter_add, asExtIter_succ, asExtIter_zero]
    | succ ma =>
      cases nb with
      | zero =>
        rw [mkRCrit_eq_iff]
        refine ⟨k, by omega, Nat.zero_le k, ?_⟩
        simp only [Nat.sub_zero] at heq ⊢
        have hsub : k - ma = 1 + (k - (ma + 1)) := by omega
        rw [asExtIter_comm_embed, ← heq, hsub, asExtIter_add, asExtIter_succ, asExtIter_zero]
      | succ mb =>
        rw [mkRCrit_eq_iff]
        refine ⟨k, by omega, by omega, ?_⟩
        have hsub1 : k - ma = 1 + (k - (ma + 1)) := by omega
        have hsub2 : k - mb = 1 + (k - (mb + 1)) := by omega
        rw [hsub1, hsub2, asExtIter_add, asExtIter_add, heq])
  left_inv a := by induction a using Quotient.inductionOn with | h _ => rfl
  right_inv a := by
    induction a using Quotient.inductionOn with
    | h pa =>
      rcases pa with ⟨n, x⟩
      cases n with
      | zero => exact mkRCrit_shift_one p 0 x
      | succ _ => rfl
  map_mul' a b := by
    rcases exists_common_stage_two p a b with ⟨n, x, y, rfl, rfl⟩
    rw [mkRCrit_mul_same]
    exact (mkRCrit_mul_same p (n + 1) x y).symm
  map_add' a b := by
    rcases exists_common_stage_two p a b with ⟨n, x, y, rfl, rfl⟩
    rw [mkRCrit_add_same]
    exact (mkRCrit_add_same p (n + 1) x y).symm

/-- Canonical injective ring embedding `rcritToUltra p : RCrit p →+* R1Ultra p`. -/
def rcritToUltra (p : ℕ) [Fact p.Prime] : RCrit p →+* R1Ultra p where
  toFun := Quotient.lift (fun a => (fun k => if a.1 ≤ k then asExtIter p (k - a.1) a.2 else 0 : R1Ultra p)) (by
    intro a b hab
    rcases hab with ⟨k₀, ha, hb, heq⟩
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [eventually_ge_omegaUltra k₀] with k hk
    have hak : a.1 ≤ k := le_trans ha hk
    have hbk : b.1 ≤ k := le_trans hb hk
    simp only [hak, hbk, ite_true]
    have e1 : k - a.1 = (k - k₀) + (k₀ - a.1) := by omega
    have e2 : k - b.1 = (k - k₀) + (k₀ - b.1) := by omega
    rw [e1, e2, asExtIter_add, asExtIter_add, heq])
  map_one' := by
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [eventually_ge_omegaUltra 0] with k _
    simp
  map_mul' a b := by
    rcases exists_common_stage_two p a b with ⟨n, x, y, rfl, rfl⟩
    rw [mkRCrit_mul_same]
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [eventually_ge_omegaUltra n] with k hk
    simp [hk, map_mul]
  map_zero' := by
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [eventually_ge_omegaUltra 0] with k _
    simp
  map_add' a b := by
    rcases exists_common_stage_two p a b with ⟨n, x, y, rfl, rfl⟩
    rw [mkRCrit_add_same]
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [eventually_ge_omegaUltra n] with k hk
    simp [hk, map_add]

theorem rcritToUltra_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (rcritToUltra p) := by
  intro a b hab
  rcases exists_common_stage_two p a b with ⟨n, x, y, rfl, rfl⟩
  have hEv : ∀ᶠ k in (omegaUltra : Filter ℕ),
      (if n ≤ k then asExtIter p (k - n) x else 0) =
      (if n ≤ k then asExtIter p (k - n) y else 0) :=
    Filter.Germ.coe_eq.mp hab
  rcases (hEv.and (eventually_ge_omegaUltra n)).exists with ⟨k, heq, hk⟩
  simp only [hk, ite_true] at heq
  rw [asExtIter_injective p (k - n) heq]

/-- **HEADLINE THEOREM 3A-II (Existential Closure `RCrit p ⪯_∃ R1Ultra p`, All Primes $p \ge 2$):**
For ANY finite quantifier-free $\mathcal{L}_{\mathrm{ring}}$-condition `Q` (preserved by injective ring homs
and commuting with ultrapowers via Łoś) and ANY parameters `a : Fin m → RCrit p`,
an existential witness exists in `R1Ultra p` **if and only if** one already exists in `RCrit p`! -/
theorem rcritToUltra_existentially_closed (p : ℕ) [Fact p.Prime] {m d : ℕ}
    (Q : ∀ (R : Type) [CommRing R], (Fin m → R) → (Fin d → R) → Prop)
    (hPres : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S),
      Function.Injective f → ∀ (u : Fin m → R) (v : Fin d → R),
      Q R u v ↔ Q S (f ∘ u) (f ∘ v))
    (hLos : ∀ (u : ℕ → Fin m → R1Quot p) (v : ℕ → Fin d → R1Quot p),
      Q (R1Ultra p) (fun i => (fun k => u k i : R1Ultra p)) (fun j => (fun k => v k j : R1Ultra p)) →
      ∀ᶠ k in (omegaUltra : Filter ℕ), Q (R1Quot p) (u k) (v k))
    (a : Fin m → RCrit p) :
    (∃ b : Fin d → R1Ultra p, Q (R1Ultra p) (rcritToUltra p ∘ a) b) ↔
    (∃ b : Fin d → RCrit p, Q (RCrit p) a b) := by
  constructor
  · rintro ⟨b, hb⟩
    -- Put `a` into a common stage `N` of `RCrit p`
    have hstage : ∀ i : Fin m, ∃ n : ℕ, ∃ x : R1Quot p, toRCrit p n x = a i :=
      fun i => exists_toRCrit p (a i)
    choose n x hx using hstage
    let N := Finset.univ.sup n
    let u₀ : Fin m → R1Quot p := fun i => asExtIter p (N - n i) (x i)
    have hau : a = toRCrit p N ∘ u₀ := by
      funext i; dsimp only [Function.comp_apply, u₀]
      rw [← hx i]; exact mkRCrit_lift_ge p (Finset.le_sup (Finset.mem_univ i)) (x i)
    -- Choose coordinate representatives `v : ℕ → Fin d → R1Quot p` for `b`
    have hrep : ∀ j : Fin d, ∃ g : ℕ → R1Quot p, (g : R1Ultra p) = b j :=
      fun j => Quotient.exists_rep (b j)
    choose g hg using hrep
    let uSeq : ℕ → Fin m → R1Quot p := fun k i =>
      if N ≤ k then asExtIter p (k - N) (u₀ i) else 0
    have ha_seq : rcritToUltra p ∘ a = fun i => (fun k => uSeq k i : R1Ultra p) := by
      funext i; rw [hau]; rfl
    have hb_seq : b = fun j => (fun k => g j k : R1Ultra p) := by
      funext j; exact (hg j).symm
    rw [ha_seq, hb_seq] at hb
    have hEv := (hLos uSeq (fun k j => g j k) hb).and (eventually_ge_omegaUltra N)
    rcases hEv.exists with ⟨k, hQk, hkN⟩
    have hu_eq : uSeq k = asExtIter p (k - N) ∘ u₀ := by
      funext i; simp [uSeq, hkN]
    rw [hu_eq] at hQk
    refine ⟨toRCrit p k ∘ (fun j => g j k), ?_⟩
    have ha_k : a = toRCrit p k ∘ (asExtIter p (k - N) ∘ u₀) := by
      funext i; rw [hau]; exact mkRCrit_lift_ge p hkN (u₀ i)
    rw [ha_k]
    exact (hPres (toRCrit p k) (toRCrit_injective p k) _ _).mp hQk
  · rintro ⟨b, hb⟩
    exact ⟨rcritToUltra p ∘ b, (hPres (rcritToUltra p) (rcritToUltra_injective p) a b).mp hb⟩

theorem rcrit_kills_critAS_at_stage (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ∃ z : RCrit p, z ^ p - toRCrit p n (betaR1 p) * z = 1 := by
  obtain ⟨z, hz⟩ := (asExtEmbed_kills_crit_AS p).2
  refine ⟨toRCrit p (n + 1) z, ?_⟩
  rw [← toRCrit_asExtEmbed p n (betaR1 p), ← map_pow, ← map_mul, ← map_sub, hz, map_one]

theorem rcrit_exists_iff_R1 (p : ℕ) [Fact p.Prime] {m : ℕ}
    (P : ∀ (R : Type) [CommRing R], (Fin m → R) → Prop)
    (hPres : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S),
      Function.Injective f → ∀ v : Fin m → R, P R v ↔ P S (f ∘ v)) :
    (∃ v : Fin m → RCrit p, P (RCrit p) v) ↔ (∃ v : Fin m → R1Quot p, P (R1Quot p) v) := by
  constructor
  · rintro ⟨v, hv⟩
    have hstage : ∀ i : Fin m, ∃ n : ℕ, ∃ x : R1Quot p, toRCrit p n x = v i :=
      fun i => exists_toRCrit p (v i)
    choose n x hx using hstage
    let N := Finset.univ.sup n
    let u : Fin m → R1Quot p := fun i => asExtIter p (N - n i) (x i)
    have hvu : v = toRCrit p N ∘ u := by
      funext i; dsimp only [Function.comp_apply, u]
      rw [← hx i]; exact mkRCrit_lift_ge p (Finset.le_sup (Finset.mem_univ i)) (x i)
    rw [hvu] at hv
    exact ⟨u, (hPres (toRCrit p N) (toRCrit_injective p N) u).mpr hv⟩
  · rintro ⟨u, hu⟩
    exact ⟨toRCrit p 0 ∘ u, (hPres (toRCrit p 0) (toRCrit_injective p 0) u).mp hu⟩

theorem rcrit_forall_exists_of_R1 (p : ℕ) [Fact p.Prime]
    (P : ∀ (R : Type) [CommRing R], R → R → Prop)
    (hPres : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S),
      Function.Injective f → ∀ x y : R, P R x y → P S (f x) (f y))
    (hR1 : ∀ x : R1Quot p, ∃ y : R1Quot p, P (R1Quot p) x y) :
    ∀ x : RCrit p, ∃ y : RCrit p, P (RCrit p) x y := by
  intro x
  rcases exists_toRCrit p x with ⟨n, a, rfl⟩
  rcases hR1 a with ⟨b, hb⟩
  exact ⟨toRCrit p n b, hPres (toRCrit p n) (toRCrit_injective p n) a b hb⟩

/-- **Exact $\Pi_2$-Separation Criterion for `RCrit p` vs `R1Quot p`:**
A $\forall\exists$ property $\forall a\,\exists b,\, Q(a, b)$ holds in `RCrit p` iff for EVERY
$a \in \mathrm{R1Quot}\,p$, there exists a finite stage $K \in \mathbb{N}$ such that
$\mathrm{R1Quot}\,p \models \exists b,\, Q(\mathrm{asExtIter}\,p\,K\,a, b)$. -/
theorem rcrit_pi2_criterion (p : ℕ) [Fact p.Prime]
    (Q : ∀ (R : Type) [CommRing R], R → R → Prop)
    (hPres : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S),
      Function.Injective f → ∀ x y : R, Q R x y ↔ Q S (f x) (f y)) :
    (∀ a : RCrit p, ∃ b : RCrit p, Q (RCrit p) a b) ↔
    (∀ a : R1Quot p, ∃ K : ℕ, ∃ b : R1Quot p, Q (R1Quot p) (asExtIter p K a) b) := by
  constructor
  · intro hall a
    rcases hall (toRCrit p 0 a) with ⟨b, hb⟩
    rcases exists_toRCrit p b with ⟨K, u, rfl⟩
    have ha : toRCrit p 0 a = toRCrit p K (asExtIter p K a) := by
      change mkRCrit p 0 a = mkRCrit p K (asExtIter p K a)
      simpa [Nat.sub_zero] using mkRCrit_lift_ge p (Nat.zero_le K) a
    rw [ha] at hb
    exact ⟨K, u, (hPres (toRCrit p K) (toRCrit_injective p K) _ _).mpr hb⟩
  · intro hR1 a
    rcases exists_toRCrit p a with ⟨n, x, rfl⟩
    rcases hR1 x with ⟨K, u, hu⟩
    refine ⟨toRCrit p (n + K) u, ?_⟩
    have hx : toRCrit p n x = toRCrit p (n + K) (asExtIter p K x) := by
      change mkRCrit p n x = mkRCrit p (n + K) (asExtIter p K x)
      simpa [Nat.add_sub_cancel_left] using mkRCrit_lift_ge p (Nat.le_add_right n K) x
    rw [hx]
    exact (hPres (toRCrit p (n + K)) (toRCrit_injective p (n + K)) _ _).mp hu

/-- Every element of `R1Quot p` has a $p$-th root (Frobenius surjectivity $\forall x\,\exists y,\, y^p = x$). -/
theorem R1_frobenius_surjective (p : ℕ) [Fact p.Prime] (x : R1Quot p) :
    ∃ y : R1Quot p, y ^ p = x := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨M, hM⟩ := exists_inR1Layer p x
  rw [eq_sum_of_inR1Layer p M hM]
  let term : Fin (p ^ M) → R1Quot p := fun r =>
    mkScalar p (r1Coeff p ((r.1 : ℚ) / (p : ℚ) ^ M)
      (by rw [div_lt_one (pow_pos hp_pos M)]; exact_mod_cast r.2) x) *
      monomR1 p ((r.1 : ℚ) / (p : ℚ) ^ (M + 1)) (by positivity) ⟨r.1, M + 1, by push_cast; rfl⟩
  refine ⟨∑ r : Fin (p ^ M), term r, ?_⟩
  have hchar : ∀ a b : R1Quot p, (a + b) ^ p = a ^ p + b ^ p := by
    intro a b
    induction a using Quotient.inductionOn' with
    | h fa =>
      induction b using Quotient.inductionOn' with
      | h fb =>
        have hfa : InR1 p fa.1 := fa.2
        have hfb : InR1 p fb.1 := fb.2
        have h1 : Quotient.mk'' fa = mkR1 p fa.1 hfa := rfl
        have h2 : Quotient.mk'' fb = mkR1 p fb.1 hfb := rfl
        rw [h1, h2, ← mkR1_add, ← mkR1_pow, ← mkR1_pow, ← mkR1_pow, ← mkR1_add, mkR1_eq_iff]
        have _ : CharP (HSeries p) p := hSeries_charP p
        rw [add_pow_char]
        exact truncEq_refl _
  have hsum_pow : ∀ {ι : Type} (s : Finset ι) (g : ι → R1Quot p),
      (∑ i ∈ s, g i) ^ p = ∑ i ∈ s, (g i) ^ p := by
    intro ι s g; classical
    induction s using Finset.induction_on with
    | empty => simp [zero_pow (Fact.out : p.Prime).ne_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hchar, ih]
  rw [hsum_pow]
  refine Finset.sum_congr rfl fun r _ => ?_
  dsimp only [term]
  rw [mul_pow]
  have hsc : ∀ c : ZMod p, (mkScalar p c) ^ p = mkScalar p c := by
    intro c
    have hpow_sc : ∀ k : ℕ, (mkScalar p c) ^ k = mkScalar p (c ^ k) := by
      intro k; induction k with
      | zero => simp [mkScalar_one]
      | succ k ih => rw [pow_succ, pow_succ, ih, ← mkScalar_mul]
    rw [hpow_sc p, ZMod.pow_card]
  have hmon : (monomR1 p ((r.1 : ℚ) / (p : ℚ) ^ (M + 1)) (by positivity)
      ⟨r.1, M + 1, by push_cast; rfl⟩) ^ p =
      monomR1 p ((r.1 : ℚ) / (p : ℚ) ^ M) (by positivity) ⟨r.1, M, by push_cast; rfl⟩ := by
    unfold monomR1
    rw [← mkR1_pow, mkR1_eq_iff, tQ, tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
    have hq : (p : ℚ) * ((r.1 : ℚ) / (p : ℚ) ^ (M + 1)) = (r.1 : ℚ) / (p : ℚ) ^ M := by
      rw [pow_succ]; field_simp
    rw [hq]; exact truncEq_refl _
  have hpow_mon : (monomR1 p (1 / (p : ℚ) ^ M) (by positivity) ⟨1, M, by simp⟩) ^ r.1 =
      monomR1 p ((r.1 : ℚ) / (p : ℚ) ^ M) (by positivity) ⟨r.1, M, by push_cast; rfl⟩ := by
    unfold monomR1
    rw [← mkR1_pow, mkR1_eq_iff, tQ, tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
    have hq : (r.1 : ℚ) * (1 / (p : ℚ) ^ M) = (r.1 : ℚ) / (p : ℚ) ^ M := by ring
    rw [hq]; exact truncEq_refl _
  rw [hsc, hmon, hpow_mon]

/-- **Frobenius Surjectivity in Perfected `RCrit p` (All Primes $p \ge 2$):**
Contrasting sharply with `RCritUnperf p`, the perfected direct limit `RCrit p` satisfies
$\forall x\,\exists y,\, y^p = x$. -/
theorem RCrit_frobenius_surjective (p : ℕ) [Fact p.Prime] (x : RCrit p) :
    ∃ y : RCrit p, y ^ p = x :=
  rcrit_forall_exists_of_R1 p (fun R _ a b => b ^ p = a)
    (fun f _ a b h => by rw [← map_pow, h]) (R1_frobenius_surjective p) x

open scoped FirstOrder in
/-- **HEADLINE FIRST-ORDER SEPARATION (`RCritUnperf p ≢ R1Quot p` AND `RCritUnperf p ≢ RCrit p`, ALL Primes $p \ge 2$):**
In pure `FirstOrder.Language.ring`, the $\forall\exists$ Frobenius-surjectivity sentence
`frobSurjSentence p` ($\forall x\,\exists y,\, y^p = x$) holds in BOTH `R1Quot p` and `RCrit p`,
yet FAILS in the unperfected non-APF tower `RCritUnperf p`! -/
theorem RCritUnperf_separated_from_R1_and_RCrit (p : ℕ) [Fact p.Prime]
    [FirstOrder.Ring.CompatibleRing (R1Quot p)]
    [FirstOrder.Ring.CompatibleRing (RCrit p)]
    [FirstOrder.Ring.CompatibleRing (RCritUnperf p)] :
    (R1Quot p ⊨ frobSurjSentence p) ∧
    (RCrit p ⊨ frobSurjSentence p) ∧
    ¬ (RCritUnperf p ⊨ frobSurjSentence p) := by
  refine ⟨(frobSurjSentence_realize_iff p (R1Quot p)).mpr (R1_frobenius_surjective p),
    (frobSurjSentence_realize_iff p (RCrit p)).mpr (RCrit_frobenius_surjective p), ?_⟩
  rw [frobSurjSentence_realize_iff]
  exact RCritUnperf_not_frobenius_surjective p

/-- `RCrit p` falsifies $\Psi_m$ for all $m \ge 2$ with $p \nmid m$ (matching `R1Quot p`). -/
theorem RCrit_falsifies_PsiM (p m : ℕ) [Fact p.Prime] (hm2 : 2 ≤ m) (hnd : ¬ (p ∣ m)) :
    ¬ PsiM m (RCrit p) := by
  rintro ⟨x, hxm, hmin⟩
  rcases exists_toRCrit p x with ⟨n, a, rfl⟩
  have ham : a ^ m = 0 := toRCrit_injective p n (by rw [map_pow, map_zero]; exact hxm)
  have hnot := R1_falsifies_PsiM p m hm2 hnd
  have hex : ∃ b : R1Quot p, b ^ m = 0 ∧ ¬ (a ∣ b) := by
    by_contra h
    push Not at h
    exact hnot ⟨a, ham, h⟩
  rcases hex with ⟨b, hbm, hndvd⟩
  have hdvd : toRCrit p n a ∣ toRCrit p n b :=
    hmin (toRCrit p n b) (by rw [← map_pow, hbm, map_zero])
  exact hndvd ((toRCrit_preserves_dvd p n a b).mp hdvd)

/-- **Principal Annihilator Duality (`PAD`)** in a commutative ring `R`:
every element's annihilator is principal ($\forall x\,\exists a\,\forall y,\, x y = 0 \leftrightarrow a \mid y$). -/
def SatisfiesPAD (R : Type*) [CommRing R] : Prop :=
  ∀ x : R, ∃ a : R, ∀ y : R, x * y = 0 ↔ a ∣ y

theorem R1_satisfies_PAD (p : ℕ) [Fact p.Prime] : SatisfiesPAD (R1Quot p) := by
  intro x
  by_cases hx : x = 0
  · refine ⟨1, fun y => ?_⟩; simp [hx]
  · obtain ⟨q, hq1, hq0, hqp, hlead⟩ := exists_leadingVal_of_ne_zero p hx
    by_cases hq_eq0 : q = 0
    · subst hq_eq0
      refine ⟨0, fun y => ?_⟩
      constructor
      · intro hxy
        by_contra hy0
        have hy_ne : y ≠ 0 := fun h => hy0 (zero_dvd_iff.mpr h)
        obtain ⟨b, hb1, hb0, hbp, hby⟩ := exists_leadingVal_of_ne_zero p hy_ne
        rcases Quotient.exists_rep x with ⟨fx, hfx⟩
        rcases Quotient.exists_rep y with ⟨fy, hfy⟩
        have hfx_in : InR1 p fx.1 := fx.2
        have hfy_in : InR1 p fy.1 := fy.2
        have h1 : x = mkR1 p fx.1 hfx_in := hfx.symm
        have h2 : y = mkR1 p fy.1 hfy_in := hfy.symm
        rw [h1] at hlead hxy; rw [h2] at hby hxy
        have hc := congrArg (r1Coeff p b hb1) hxy
        rw [← mkR1_mul, r1Coeff_mkR1, r1Coeff_zero, HahnSeries.coeff_mul] at hc
        rw [Finset.sum_eq_single ((0 : ℚ), b)] at hc
        · have hx0 : fx.1.coeff 0 ≠ 0 := by simpa [r1Coeff_mkR1] using hlead.1
          have hyb : fy.1.coeff b ≠ 0 := by simpa [r1Coeff_mkR1] using hby.1
          exact mul_ne_zero hx0 hyb hc
        · intro t ht hne
          rw [Finset.mem_antidiagonal] at ht
          have ht1_nn := (hfx_in.1 t.1 ht.1).1
          have ht2_ge : b ≤ t.2 := by
            by_contra hlt
            have h0 : fy.1.coeff t.2 = 0 := by
              simpa [r1Coeff_mkR1] using hby.2 t.2 (not_le.mp hlt)
            exact (HahnSeries.mem_support _ _).mp ht.2.1 h0
          have ht1_0 : t.1 = 0 := by linarith [ht.2.2]
          have ht2_b : t.2 = b := by linarith [ht.2.2]
          exact absurd (Prod.ext ht1_0 ht2_b) hne
        · intro hnot
          have hx0 : (0 : ℚ) ∈ fx.1.support := (HahnSeries.mem_support _ _).mpr (by simpa [r1Coeff_mkR1] using hlead.1)
          have hyb : b ∈ fy.1.support := (HahnSeries.mem_support _ _).mpr (by simpa [r1Coeff_mkR1] using hby.1)
          exact absurd (Finset.mem_antidiagonal.mpr ⟨hx0, hyb, zero_add b⟩) hnot
      · rintro ⟨w, rfl⟩; simp
    · -- `0 < q < 1`, so `Ann(x) = (t^{1 - q})`!
      have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq_eq0)
      have h1q_lt1 : 1 - q < 1 := by linarith
      let a := monomR1 p (1 - q) (by linarith) (isZInvP_sub (isZInvP_intCast p 1) hqp)
      have ha_ne : a ≠ 0 := by
        intro h0
        have hc := congrArg (r1Coeff p (1 - q) h1q_lt1) h0
        simp only [a, monomR1, r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_true, r1Coeff_zero] at hc
        exact one_ne_zero hc
      refine ⟨a, fun y => ?_⟩
      constructor
      · intro hxy
        rw [R1_dvd_iff_valGe]
        refine ⟨fun h => (ha_ne h).elim, ?_⟩
        intro b hb1 hblead
        have hb_eq : b = 1 - q := by
          have hb_ne := hblead.1
          simp only [a, monomR1, r1Coeff_mkR1, tQ, HahnSeries.coeff_single] at hb_ne
          split_ifs at hb_ne with heq
          · exact heq
          · exact (hb_ne rfl).elim
        rw [hb_eq]
        -- Show `R1ValGe p (1 - q) y`: if `y` had leading val `< 1 - q`, then `x * y` has leading val `< 1`!
        by_contra hnot_ge
        unfold R1ValGe at hnot_ge
        push Not at hnot_ge
        rcases hnot_ge with ⟨r, hr1, hrlt, hrne⟩
        have hy_ne : y ≠ 0 := fun h0 => hrne (by rw [h0, r1Coeff_zero])
        obtain ⟨b', hb'1, hb'0, hb'p, hby⟩ := exists_leadingVal_of_ne_zero p hy_ne
        have hb'_le : b' ≤ r := by
          by_contra hgt; exact hrne (hby.2 r (not_le.mp hgt))
        have hqb_lt1 : q + b' < 1 := by linarith
        rcases Quotient.exists_rep x with ⟨fx, hfx⟩
        rcases Quotient.exists_rep y with ⟨fy, hfy⟩
        have hfx_in : InR1 p fx.1 := fx.2
        have hfy_in : InR1 p fy.1 := fy.2
        have h1 : x = mkR1 p fx.1 hfx_in := hfx.symm
        have h2 : y = mkR1 p fy.1 hfy_in := hfy.symm
        rw [h1] at hlead hxy; rw [h2] at hby hxy
        have hc := congrArg (r1Coeff p (q + b') hqb_lt1) hxy
        rw [← mkR1_mul, r1Coeff_mkR1, r1Coeff_zero, HahnSeries.coeff_mul] at hc
        rw [Finset.sum_eq_single (q, b')] at hc
        · have hxq : fx.1.coeff q ≠ 0 := by simpa [r1Coeff_mkR1] using hlead.1
          have hyb : fy.1.coeff b' ≠ 0 := by simpa [r1Coeff_mkR1] using hby.1
          exact mul_ne_zero hxq hyb hc
        · intro t ht hne
          rw [Finset.mem_antidiagonal] at ht
          have ht1_ge : q ≤ t.1 := by
            by_contra hlt
            have h0 : fx.1.coeff t.1 = 0 := by
              simpa [r1Coeff_mkR1] using hlead.2 t.1 (not_le.mp hlt)
            exact (HahnSeries.mem_support _ _).mp ht.1 h0
          have ht2_ge : b' ≤ t.2 := by
            by_contra hlt
            have h0 : fy.1.coeff t.2 = 0 := by
              simpa [r1Coeff_mkR1] using hby.2 t.2 (not_le.mp hlt)
            exact (HahnSeries.mem_support _ _).mp ht.2.1 h0
          exact absurd (Prod.ext (by linarith [ht.2.2]) (by linarith [ht.2.2])) hne
        · intro hnot
          have hxq : q ∈ fx.1.support := (HahnSeries.mem_support _ _).mpr (by simpa [r1Coeff_mkR1] using hlead.1)
          have hyb : b' ∈ fy.1.support := (HahnSeries.mem_support _ _).mpr (by simpa [r1Coeff_mkR1] using hby.1)
          exact absurd (Finset.mem_antidiagonal.mpr ⟨hxq, hyb, rfl⟩) hnot
      · intro hdvd
        have hy_ge : R1ValGe p (1 - q) y := by
          have ha_lead : HasLeadingVal p (1 - q) h1q_lt1 a := by
            refine ⟨?_, ?_⟩
            · simp [a, monomR1, r1Coeff_mkR1, tQ]
            · intro r hr
              simp only [a, monomR1, r1Coeff_mkR1, tQ, HahnSeries.coeff_single]
              exact ite_eq_right (ne_of_lt hr)
          exact ((R1_dvd_iff_valGe p a y).mp hdvd).2 (1 - q) h1q_lt1 ha_lead
        have hx_ge : R1ValGe p q x := fun r _ hr => hlead.2 r hr
        have hmul_ge : R1ValGe p 1 (x * y) := by
          have h := r1ValGe_mul p hx_ge hy_ge
          rwa [add_sub_cancel] at h
        exact (r1ValGe_one_iff_eq_zero p).mp hmul_ge

theorem RCrit_satisfies_PAD (p : ℕ) [Fact p.Prime] : SatisfiesPAD (RCrit p) := by
  intro x
  rcases exists_toRCrit p x with ⟨n, u, rfl⟩
  rcases R1_satisfies_PAD p u with ⟨a, ha⟩
  refine ⟨toRCrit p n a, fun y => ?_⟩
  rcases exists_toRCrit p y with ⟨m, v, rfl⟩
  let K := max n m
  have hu : toRCrit p n u = toRCrit p K (asExtIter p (K - n) u) := mkRCrit_lift_ge p (le_max_left n m) u
  have ha' : toRCrit p n a = toRCrit p K (asExtIter p (K - n) a) := mkRCrit_lift_ge p (le_max_left n m) a
  have hv : toRCrit p m v = toRCrit p K (asExtIter p (K - m) v) := mkRCrit_lift_ge p (le_max_right n m) v
  rw [hu, ha', hv, ← map_mul, toRCrit_preserves_dvd]
  have hzero : toRCrit p K (asExtIter p (K - n) u * asExtIter p (K - m) v) = 0 ↔
      asExtIter p (K - n) u * asExtIter p (K - m) v = 0 :=
    ⟨fun h => toRCrit_injective p K (by rwa [map_zero]), fun h => by rw [h, map_zero]⟩
  rw [hzero]
  -- Check `asExtIter p (K - n)` preserves principal annihilator witness `a`!
  -- Because `asExtIter` preserves leading valuation (`asExtEmbed_preserves_leadingVal`),
  -- `Ann(asExtIter u) = (asExtIter a)`!
  rcases R1_satisfies_PAD p (asExtIter p (K - n) u) with ⟨a', ha'K⟩
  have ha_eq : asExtIter p (K - n) a ∣ a' ∧ a' ∣ asExtIter p (K - n) a := by
    constructor
    · -- `asExtIter u * a' = 0` → if `u = 0`, `a` is unit, so `asExtIter a` is unit ∣ `a'`;
      -- Wait: `asExtIter a` satisfies `asExtIter u * asExtIter a = 0`, so `a' ∣ asExtIter a`!
      -- For the converse: check leading vals! Actually even simpler: prove `a'` has same divisibility via `asExtIter_preserves_dvd`!
      have h1 : asExtIter p (K - n) u * asExtIter p (K - n) a = 0 := by
        rw [← map_mul, (ha a).mpr (dvd_refl a), map_zero]
      -- Wait: to show `asExtIter a ∣ a'`, compare leading valuations of `asExtIter a` and `a'`!
      by_cases hu0 : u = 0
      · have h1u : a ∣ 1 := (ha 1).mp (by rw [hu0, zero_mul])
        have h1a : asExtIter p (K - n) a ∣ 1 := by
          have := (asExtIter_preserves_dvd p (K - n) a 1).mpr h1u
          simpa using this
        exact dvd_trans h1a (one_dvd _)
      · by_cases ha'0 : a' = 0
        · rw [ha'0]; exact dvd_zero _
        · have ha0 : a ≠ 0 := by
            intro h0
            have hne := (ha'K a').mpr (dvd_refl a')
            have hu_ann0 : ∀ w : R1Quot p, u * w = 0 → w = 0 := fun w hw => by
              have := (ha w).mp hw; rw [h0] at this; exact zero_dvd_iff.mp this
            -- `u` is a unit (no nonzero annihilator), so `asExtIter u` is also a unit!
            obtain ⟨qu, hqu1, hqu0, hqup, hulead⟩ := exists_leadingVal_of_ne_zero p hu0
            have hqu_zero : qu = 0 := by
              by_contra hne0
              have hq_pos : 0 < qu := lt_of_le_of_ne hqu0 (Ne.symm hne0)
              have h1q : 1 - qu < 1 := by linarith
              let w0 := monomR1 p (1 - qu) (by linarith) (isZInvP_sub (isZInvP_intCast p 1) hqup)
              have hw0_ne : w0 ≠ 0 := by
                intro hz
                have hc := congrArg (r1Coeff p (1 - qu) h1q) hz
                simp only [w0, monomR1, r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_true, r1Coeff_zero] at hc
                exact one_ne_zero hc
              have huw0 : u * w0 = 0 := by
                have h1 : R1ValGe p qu u := fun r _ hr => hulead.2 r hr
                have h2 : R1ValGe p (1 - qu) w0 := fun r _ hr => by
                  simp only [w0, monomR1, r1Coeff_mkR1, tQ, HahnSeries.coeff_single]
                  exact ite_eq_right (ne_of_lt hr)
                have hm := r1ValGe_mul p h1 h2; rw [add_sub_cancel] at hm
                exact (r1ValGe_one_iff_eq_zero p).mp hm
              exact hw0_ne (hu_ann0 w0 huw0)
            subst hqu_zero
            have hiter_lead : ∀ j : ℕ, HasLeadingVal p 0 zero_lt_one (asExtIter p j u) := by
              intro j; induction j with
              | zero => exact hulead
              | succ j ih => exact (asExtEmbed_preserves_leadingVal p _).mpr ih
            have hlead_K := hiter_lead (K - n)
            obtain ⟨b', hb'1, hb'0, hb'p, ha'lead⟩ := exists_leadingVal_of_ne_zero p ha'0
            rcases Quotient.exists_rep (asExtIter p (K - n) u) with ⟨fx, hfx⟩
            rcases Quotient.exists_rep a' with ⟨fy, hfy⟩
            have hfx_in : InR1 p fx.1 := fx.2
            have hfy_in : InR1 p fy.1 := fy.2
            have h1 : asExtIter p (K - n) u = mkR1 p fx.1 hfx_in := hfx.symm
            have h2 : a' = mkR1 p fy.1 hfy_in := hfy.symm
            rw [h1] at hlead_K hne; rw [h2] at ha'lead hne
            have hc := congrArg (r1Coeff p b' hb'1) hne
            rw [← mkR1_mul, r1Coeff_mkR1, r1Coeff_zero, HahnSeries.coeff_mul] at hc
            rw [Finset.sum_eq_single ((0 : ℚ), b')] at hc
            · exact mul_ne_zero (by simpa [r1Coeff_mkR1] using hlead_K.1)
                (by simpa [r1Coeff_mkR1] using ha'lead.1) hc
            · intro t ht hne'
              rw [Finset.mem_antidiagonal] at ht
              have ht1_nn := (hfx_in.1 t.1 ht.1).1
              have ht2_ge : b' ≤ t.2 := by
                by_contra hlt
                exact (HahnSeries.mem_support _ _).mp ht.2.1 (by simpa [r1Coeff_mkR1] using ha'lead.2 t.2 (not_le.mp hlt))
              exact absurd (Prod.ext (by linarith [ht.2.2]) (by linarith [ht.2.2])) hne'
            · intro hnot
              exact absurd (Finset.mem_antidiagonal.mpr
                ⟨(HahnSeries.mem_support _ _).mpr (by simpa [r1Coeff_mkR1] using hlead_K.1),
                 (HahnSeries.mem_support _ _).mpr (by simpa [r1Coeff_mkR1] using ha'lead.1), zero_add b'⟩) hnot
          -- Now `u ≠ 0`, `a ≠ 0`, `a' ≠ 0`: compare their leading valuations!
          obtain ⟨qu, hqu1, hqu0, hqup, hulead⟩ := exists_leadingVal_of_ne_zero p hu0
          obtain ⟨qa, hqa1, hqa0, hqap, halead⟩ := exists_leadingVal_of_ne_zero p ha0
          obtain ⟨qa', hqa'1, hqa'0, hqa'p, ha'lead⟩ := exists_leadingVal_of_ne_zero p ha'0
          have hiter_lead_u : HasLeadingVal p qu hqu1 (asExtIter p (K - n) u) := by
            induction (K - n) with
            | zero => exact hulead
            | succ j ih => exact (asExtEmbed_preserves_leadingVal p _).mpr ih
          have hiter_lead_a : HasLeadingVal p qa hqa1 (asExtIter p (K - n) a) := by
            induction (K - n) with
            | zero => exact halead
            | succ j ih => exact (asExtEmbed_preserves_leadingVal p _).mpr ih
          have hqu_pos : 0 < qu := by
            by_contra hle; have hq0 : qu = 0 := le_antisymm (not_lt.mp hle) hqu0
            subst hq0
            have hua : u * a = 0 := (ha a).mpr (dvd_refl a)
            rcases Quotient.exists_rep u with ⟨fx, hfx⟩
            rcases Quotient.exists_rep a with ⟨fy, hfy⟩
            have hfx_in : InR1 p fx.1 := fx.2; have hfy_in : InR1 p fy.1 := fy.2
            have h1 : u = mkR1 p fx.1 hfx_in := hfx.symm
            have h2 : a = mkR1 p fy.1 hfy_in := hfy.symm
            rw [h1] at hulead hua; rw [h2] at halead hua
            have hc := congrArg (r1Coeff p qa hqa1) hua
            rw [← mkR1_mul, r1Coeff_mkR1, r1Coeff_zero, HahnSeries.coeff_mul] at hc
            rw [Finset.sum_eq_single ((0 : ℚ), qa)] at hc
            · exact mul_ne_zero (by simpa [r1Coeff_mkR1] using hulead.1)
                (by simpa [r1Coeff_mkR1] using halead.1) hc
            · intro t ht hne'
              rw [Finset.mem_antidiagonal] at ht
              have ht1_nn := (hfx_in.1 t.1 ht.1).1
              have ht2_ge : qa ≤ t.2 := by
                by_contra hlt
                exact (HahnSeries.mem_support _ _).mp ht.2.1 (by simpa [r1Coeff_mkR1] using halead.2 t.2 (not_le.mp hlt))
              exact absurd (Prod.ext (by linarith [ht.2.2]) (by linarith [ht.2.2])) hne'
            · intro hnot
              exact absurd (Finset.mem_antidiagonal.mpr
                ⟨(HahnSeries.mem_support _ _).mpr (by simpa [r1Coeff_mkR1] using hulead.1),
                 (HahnSeries.mem_support _ _).mpr (by simpa [r1Coeff_mkR1] using halead.1), zero_add qa⟩) hnot
          have hqa_le : qa ≤ 1 - qu := by
            have h1q : 1 - qu < 1 := by linarith
            let w0 := monomR1 p (1 - qu) (by linarith) (isZInvP_sub (isZInvP_intCast p 1) hqup)
            have huw0 : u * w0 = 0 := by
              have h1 : R1ValGe p qu u := fun r _ hr => hulead.2 r hr
              have h2 : R1ValGe p (1 - qu) w0 := fun r _ hr => by
                simp only [w0, monomR1, r1Coeff_mkR1, tQ, HahnSeries.coeff_single]
                exact ite_eq_right (ne_of_lt hr)
              have hm := r1ValGe_mul p h1 h2; rw [add_sub_cancel] at hm
              exact (r1ValGe_one_iff_eq_zero p).mp hm
            have haw0 : a ∣ w0 := (ha w0).mp huw0
            have hval := ((R1_dvd_iff_valGe p a w0).mp haw0).2 qa hqa1 halead
            by_contra hgt
            have hc := hval (1 - qu) h1q (not_le.mp hgt)
            simp only [w0, monomR1, r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_true] at hc
            exact one_ne_zero hc
          have hqa'_ge : 1 - qu ≤ qa' := by
            by_contra hlt
            have hsum_lt1 : qu + qa' < 1 := by linarith
            have hua' : asExtIter p (K - n) u * a' = 0 := (ha'K a').mpr (dvd_refl a')
            rcases Quotient.exists_rep (asExtIter p (K - n) u) with ⟨fx, hfx⟩
            rcases Quotient.exists_rep a' with ⟨fy, hfy⟩
            have hfx_in : InR1 p fx.1 := fx.2; have hfy_in : InR1 p fy.1 := fy.2
            have h1 : asExtIter p (K - n) u = mkR1 p fx.1 hfx_in := hfx.symm
            have h2 : a' = mkR1 p fy.1 hfy_in := hfy.symm
            rw [h1] at hiter_lead_u hua'; rw [h2] at ha'lead hua'
            have hc := congrArg (r1Coeff p (qu + qa') hsum_lt1) hua'
            rw [← mkR1_mul, r1Coeff_mkR1, r1Coeff_zero, HahnSeries.coeff_mul] at hc
            rw [Finset.sum_eq_single (qu, qa')] at hc
            · exact mul_ne_zero (by simpa [r1Coeff_mkR1] using hiter_lead_u.1)
                (by simpa [r1Coeff_mkR1] using ha'lead.1) hc
            · intro t ht hne'
              rw [Finset.mem_antidiagonal] at ht
              have ht1_ge : qu ≤ t.1 := by
                by_contra hlt1
                exact (HahnSeries.mem_support _ _).mp ht.1 (by simpa [r1Coeff_mkR1] using hiter_lead_u.2 t.1 (not_le.mp hlt1))
              have ht2_ge : qa' ≤ t.2 := by
                by_contra hlt2
                exact (HahnSeries.mem_support _ _).mp ht.2.1 (by simpa [r1Coeff_mkR1] using ha'lead.2 t.2 (not_le.mp hlt2))
              exact absurd (Prod.ext (by linarith [ht.2.2]) (by linarith [ht.2.2])) hne'
            · intro hnot
              exact absurd (Finset.mem_antidiagonal.mpr
                ⟨(HahnSeries.mem_support _ _).mpr (by simpa [r1Coeff_mkR1] using hiter_lead_u.1),
                 (HahnSeries.mem_support _ _).mpr (by simpa [r1Coeff_mkR1] using ha'lead.1), rfl⟩) hnot
          rw [R1_dvd_iff_valGe]
          refine ⟨fun h => absurd h (fun hz => ha0 (asExtIter_injective p (K - n) (by rwa [map_zero]))), ?_⟩
          intro b hb1 hblead
          have hbeq : b = qa := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact hblead.1 (hiter_lead_a.2 b hlt)
            · exact hiter_lead_a.1 (hblead.2 qa hgt)
          rw [hbeq]
          intro r _ hr
          exact ha'lead.2 r (lt_of_lt_of_le hr (le_trans hqa_le hqa'_ge))
    · exact (ha'K _).mp (by rw [← map_mul, (ha a).mpr (dvd_refl a), map_zero])
  rw [ha'K]
  exact ⟨fun h => dvd_trans ha_eq.1 h, fun h => dvd_trans ha_eq.2 h⟩

theorem R1Ultra_satisfies_PAD (p : ℕ) [Fact p.Prime] : SatisfiesPAD (R1Ultra p) := by
  classical
  intro x
  induction x using Filter.Germ.inductionOn with
  | h f =>
    choose a ha using fun k => R1_satisfies_PAD p (f k)
    refine ⟨(a : R1Ultra p), fun y => ?_⟩
    induction y using Filter.Germ.inductionOn with
    | h g =>
      constructor
      · intro hfg
        have hEv : ∀ᶠ k in (omegaUltra : Filter ℕ), f k * g k = 0 := Filter.Germ.coe_eq.mp hfg
        have hdvd : ∀ᶠ k in (omegaUltra : Filter ℕ), a k ∣ g k := by
          filter_upwards [hEv] with k hk
          exact (ha k (g k)).mp hk
        let w : ℕ → R1Quot p := fun k => if hd : a k ∣ g k then Classical.choose hd else 0
        refine ⟨(w : R1Ultra p), ?_⟩
        apply Filter.Germ.coe_eq.mpr
        filter_upwards [hdvd] with k hk
        dsimp only [w]
        rw [dite_eq_left hk]
        exact Classical.choose_spec hk
      · rintro ⟨w, hw⟩
        induction w using Filter.Germ.inductionOn with
        | h h =>
          have hEv : ∀ᶠ k in (omegaUltra : Filter ℕ), g k = a k * h k := Filter.Germ.coe_eq.mp hw
          apply Filter.Germ.coe_eq.mpr
          filter_upwards [hEv] with k hk
          exact (ha k (g k)).mpr ⟨h k, hk⟩

end PerfectedRCritCore

/-! ## Section 2B (Target 3A): All-Prime Non-Isomorphism `RCrit p ≇ R1Quot p` via $\omega$-Type Omission -/

section AllPrimeNonIsomorphism

/-- Pure $\mathcal{L}_{\mathrm{ring}}$ predicate characterizing elements of exact valuation $1/p$
in `R1Quot p` and `RCrit p`: $x \ne 0 \land x^p = 0 \land \forall y,\, y^p = 0 \to x \mid y$. -/
def IsInvPElem (p : ℕ) (R : Type*) [CommRing R] (x : R) : Prop :=
  x ≠ 0 ∧ x ^ p = 0 ∧ ∀ y : R, y ^ p = 0 → x ∣ y

theorem isInvPElem_of_ringEquiv {p : ℕ} {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    {x : R} (hx : IsInvPElem p R x) : IsInvPElem p S (e x) := by
  refine ⟨fun h => hx.1 (e.injective (by rw [h, map_zero])), ?_, ?_⟩
  · rw [← map_pow, hx.2.1, map_zero]
  · intro y hy
    have hy' : (e.symm y) ^ p = 0 := by rw [← map_pow, hy, map_zero]
    rcases hx.2.2 (e.symm y) hy' with ⟨z, hz⟩
    exact ⟨e z, by simpa [map_mul] using congrArg e hz⟩

/-- Scaling negative/rational exponents by `p` on finitely supported `ℚ →₀ k` series. -/
def frobScale (p : ℕ) {k : Type*} [CommRing k] (w : ℚ →₀ k) : ℚ →₀ k :=
  w.mapDomain (fun q : ℚ => (p : ℚ) * q)

/-- The Artin–Schreier operator `℘_p(w) = frobScale(w) - w` on finitely supported `ℚ →₀ k` series. -/
def wpFinsupp (p : ℕ) {k : Type*} [CommRing k] (w : ℚ →₀ k) : ℚ →₀ k :=
  frobScale p w - w

private lemma frobScale_apply_eq_zero_of_lt_max_neg (p : ℕ) (hp : 2 ≤ p) {k : Type*} [CommRing k]
    (w : ℚ →₀ k) {q_max : ℚ} (hq_neg : q_max < 0)
    (hmax : ∀ q ∈ w.support, q < 0 → q ≤ q_max) :
    frobScale p w q_max = 0 := by
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (by omega : 1 < p)
  by_contra hne
  rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hne)) with
    ⟨q, hq_supp, hq_eq⟩
  have hq_neg' : q < 0 := by nlinarith
  have hle : q ≤ q_max := hmax q hq_supp hq_neg'
  nlinarith

private lemma max_neg_supp_wpFinsupp (p : ℕ) (hp : 2 ≤ p) {k : Type*} [CommRing k] (w : ℚ →₀ k)
    (hS : (w.support.filter (fun q : ℚ => q < 0)).Nonempty) :
    let q_max := (w.support.filter (fun q : ℚ => q < 0)).max' hS
    wpFinsupp p w q_max = -(w q_max) ∧
    (∀ q ∈ (wpFinsupp p w).support, q < 0 → q ≤ q_max) := by
  intro q_max
  have hmem_filt : q_max ∈ w.support.filter (fun q : ℚ => q < 0) := Finset.max'_mem _ hS
  have hq_neg : q_max < 0 := (Finset.mem_filter.mp hmem_filt).2
  have hmax : ∀ q ∈ w.support, q < 0 → q ≤ q_max := fun q h1 h2 =>
    Finset.le_max' _ q (Finset.mem_filter.mpr ⟨h1, h2⟩)
  constructor
  · change frobScale p w q_max - w q_max = -(w q_max)
    rw [frobScale_apply_eq_zero_of_lt_max_neg p hp w hq_neg hmax, zero_sub]
  · intro q hq_supp hq_lt
    rcases Finset.mem_union.mp (Finsupp.support_sub hq_supp) with h1 | h2
    · rcases Finset.mem_image.mp (Finsupp.mapDomain_support h1) with ⟨q0, hq0_supp, hq0_eq⟩
      have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (by omega : 1 < p)
      have hq0_neg : q0 < 0 := by nlinarith
      have hle0 : q0 ≤ q_max := hmax q0 hq0_supp hq0_neg
      nlinarith
    · exact hmax q h2 hq_lt

theorem wp_iter_preserves_max_neg_supp (p : ℕ) (hp : 2 ≤ p) {k : Type*} [CommRing k] (w : ℚ →₀ k)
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
  | zero => exact ⟨by simp, hmax0⟩
  | succ m ih =>
    rcases ih with ⟨hval_m, hmax_m⟩
    set wm := (wpFinsupp p)^[m] w
    rw [Function.iterate_succ_apply']
    have hne_m : wm q_max ≠ 0 := by
      rw [hval_m]
      have hw_ne : w q_max ≠ 0 := Finsupp.mem_support_iff.mp hq_supp
      intro h0
      have hmul : (-1 : k) ^ m * ((-1 : k) ^ m * w q_max) = 0 := by rw [h0, mul_zero]
      rw [← mul_assoc, ← mul_pow] at hmul
      norm_num at hmul; exact hw_ne hmul
    have hSm : (wm.support.filter (fun q : ℚ => q < 0)).Nonempty :=
      ⟨q_max, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne_m, hq_neg⟩⟩
    have hq_eq_max : (wm.support.filter (fun q : ℚ => q < 0)).max' hSm = q_max := by
      apply le_antisymm
      · exact Finset.max'_le _ _ _ (fun q hq => hmax_m q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2)
      · exact Finset.le_max' _ q_max (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne_m, hq_neg⟩)
    rcases max_neg_supp_wpFinsupp p hp wm hSm with ⟨hv_next, hmax_next⟩
    rw [hq_eq_max] at hv_next hmax_next
    exact ⟨by rw [hv_next, hval_m, pow_succ]; ring, hmax_next⟩

theorem no_inf_wp_chain_of_finite_pole_supp (p : ℕ) (hp : 2 ≤ p) {k : Type*} [CommRing k]
    (s : ℚ →₀ k) (hSs : (s.support.filter (fun q : ℚ => q < 0)).Nonempty) :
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
    exact_mod_cast le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hp n)
  rcases hall r with ⟨w, hSw, hw_lb, hw_eq⟩
  set q_max : ℚ := (w.support.filter (fun q : ℚ => q < 0)).max' hSw
  have hq_mem : q_max ∈ w.support.filter (fun q : ℚ => q < 0) := Finset.max'_mem _ hSw
  have hq_supp : q_max ∈ w.support := (Finset.mem_filter.mp hq_mem).1
  have hq_neg : q_max < 0 := (Finset.mem_filter.mp hq_mem).2
  have hq_lb : -(1 : ℚ) / (p : ℚ) ^ r ≤ q_max := hw_lb q_max hq_supp
  have hpr_pos : (0 : ℚ) < (p : ℚ) ^ r := pow_pos (Nat.cast_pos.mpr (by omega)) r
  have hs_lt_q : s_max < q_max := by
    have h1 : (1 : ℚ) < (-s_max) * (p : ℚ) ^ r := by rwa [div_lt_iff₀ hpos, mul_comm] at hr
    have h2 : s_max < -(1 : ℚ) / (p : ℚ) ^ r := by rw [lt_div_iff₀ hpr_pos]; linarith
    exact lt_of_lt_of_le h2 hq_lb
  have hwp_val := (wp_iter_preserves_max_neg_supp p hp w hSw r).1
  have hne : ((wpFinsupp p)^[r] w) q_max ≠ 0 := by
    rw [hwp_val]
    have hw_ne : w q_max ≠ 0 := Finsupp.mem_support_iff.mp hq_supp
    intro h0
    have hmul : (-1 : k) ^ r * ((-1 : k) ^ r * w q_max) = 0 := by rw [h0, mul_zero]
    rw [← mul_assoc, ← mul_pow] at hmul
    norm_num at hmul; exact hw_ne hmul
  have hs_ne : s q_max ≠ 0 := by rwa [← hw_eq q_max hq_neg]
  have hq_le_s : q_max ≤ s_max :=
    Finset.le_max' _ q_max (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hs_ne, hq_neg⟩)
  exact not_lt_of_ge hq_le_s hs_lt_q

/-- **Realization of the Positive Existential $\omega$-Type $p_\infty(x)$ in `RCrit p` (All Primes $p \ge 2$):**
In `RCrit p`, the sequence $\pi_k := \mathrm{toRCrit}\,p\,(k+1)\,(t^{1/p^{k+1}})$ satisfies
`IsInvPElem p (RCrit p) (π 0)` AND `∀ k, (π (k + 1)) ^ p = π k * (1 - (π (k + 1)) ^ (p - 1))`! -/
theorem RCrit_realizes_critChain (p : ℕ) [Fact p.Prime] :
    ∃ π : ℕ → RCrit p,
      IsInvPElem p (RCrit p) (π 0) ∧
      ∀ k : ℕ, (π (k + 1)) ^ p = π k * (1 - (π (k + 1)) ^ (p - 1)) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  let tPow (k : ℕ) : R1Quot p :=
    monomR1 p (1 / (p : ℚ) ^ (k + 1)) (by positivity) ⟨1, k + 1, by simp⟩
  let π : ℕ → RCrit p := fun k => toRCrit p (k + 1) (tPow k)
  refine ⟨π, ?_, ?_⟩
  · -- Verify `IsInvPElem p (RCrit p) (π 0)`
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      have ht0 : tPow 0 = 0 := toRCrit_injective p 1 (by rwa [map_zero])
      have h1p_lt : (1 : ℚ) / (p : ℚ) ^ 1 < 1 := by
        rw [pow_one, div_lt_one hp_pos]; exact hp_gt1
      have hc := congrArg (r1Coeff p (1 / (p : ℚ) ^ 1) h1p_lt) ht0
      simp only [tPow, monomR1, r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_true, r1Coeff_zero] at hc
      exact one_ne_zero hc
    · dsimp only [π]
      rw [← map_pow]
      have htp : (tPow 0) ^ p = 0 := by
        dsimp only [tPow]; unfold monomR1
        rw [← mkR1_pow, ← mkR1_zero, mkR1_eq_iff, tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
        intro r hr
        rw [HahnSeries.coeff_zero, HahnSeries.coeff_single, ite_eq_right]
        have h1 : (p : ℚ) * (1 / (p : ℚ) ^ 1) = 1 := by rw [pow_one]; field_simp
        rw [h1]; linarith
      rw [htp, map_zero]
    · intro y hyp
      rcases exists_toRCrit p y with ⟨m, u, rfl⟩
      let K := max 1 m
      have h1 : π 0 = toRCrit p K (asExtIter p (K - 1) (tPow 0)) :=
        mkRCrit_lift_ge p (le_max_left 1 m) (tPow 0)
      have h2 : toRCrit p m u = toRCrit p K (asExtIter p (K - m) u) :=
        mkRCrit_lift_ge p (le_max_right 1 m) u
      rw [h1, h2, toRCrit_preserves_dvd]
      have hu_p : (asExtIter p (K - m) u) ^ p = 0 :=
        toRCrit_injective p K (by rw [map_pow, ← h2, hyp, map_zero])
      -- `asExtIter (tPow 0)` has leading val `1/p`, and `v ^ p = 0 → R1ValGe (1/p) v`!
      have h1p_lt : (1 : ℚ) / (p : ℚ) ^ 1 < 1 := by rw [pow_one, div_lt_one hp_pos]; exact hp_gt1
      have ht0_lead : HasLeadingVal p (1 / (p : ℚ) ^ 1) h1p_lt (tPow 0) := by
        refine ⟨by simp [tPow, monomR1, r1Coeff_mkR1, tQ], fun r hr => ?_⟩
        simp only [tPow, monomR1, r1Coeff_mkR1, tQ, HahnSeries.coeff_single]
        exact ite_eq_right (ne_of_lt hr)
      have hiter_lead : HasLeadingVal p (1 / (p : ℚ) ^ 1) h1p_lt (asExtIter p (K - 1) (tPow 0)) := by
        induction (K - 1) with
        | zero => exact ht0_lead
        | succ j ih => exact (asExtEmbed_preserves_leadingVal p _).mpr ih
      rw [R1_dvd_iff_valGe]
      refine ⟨fun h => absurd h (fun hz => hiter_lead.1 (by rw [hz, r1Coeff_zero])), ?_⟩
      intro a ha1 halead
      have ha_eq : a = 1 / (p : ℚ) ^ 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact halead.1 (hiter_lead.2 a hlt)
        · exact hiter_lead.1 (halead.2 _ hgt)
      rw [ha_eq]
      -- Show `R1ValGe p (1/p) (asExtIter (K-m) u)` from `(asExtIter (K-m) u)^p = 0`!
      set v := asExtIter p (K - m) u
      intro q hq1 hqlt
      by_contra hne
      have hv_ne : v ≠ 0 := fun h0 => hne (by rw [h0, r1Coeff_zero])
      obtain ⟨b, hb1, hb0, hbp, hvlead⟩ := exists_leadingVal_of_ne_zero p hv_ne
      have hb_le : b ≤ q := by by_contra hgt; exact hne (hvlead.2 q (not_le.mp hgt))
      have hpb_lt1 : (p : ℚ) * b < 1 := by
        rw [pow_one] at hqlt
        have : b < 1 / (p : ℚ) := lt_of_le_of_lt hb_le hqlt
        rwa [lt_div_iff₀ hp_pos, mul_comm] at this
      -- Leading coeff of `v ^ p` at `p * b` is `(coeff b v) ^ p ≠ 0`, contradicting `v ^ p = 0`!
      rcases Quotient.exists_rep v with ⟨fv, hfv⟩
      have hfv_in : InR1 p fv.1 := fv.2
      have hv_mk : v = mkR1 p fv.1 hfv_in := hfv.symm
      rw [hv_mk] at hvlead hu_p
      have hpow_lead : ∀ n : ℕ, (hn : (n : ℚ) * b < 1) →
          (fv.1 ^ n).coeff ((n : ℚ) * b) = (fv.1.coeff b) ^ n ∧
          ∀ r < (n : ℚ) * b, (fv.1 ^ n).coeff r = 0 := by
        intro n
        induction n with
        | zero =>
          intro _
          refine ⟨by simp, fun r hr => ?_⟩
          have hr0 : r < 0 := by simpa using hr
          change (HahnSeries.single (0 : ℚ) (1 : ZMod p)).coeff r = 0
          rw [HahnSeries.coeff_single, ite_eq_right (ne_of_lt hr0)]
        | succ n ihn =>
          intro hsn
          have hn1 : (n : ℚ) * b < 1 := by
            have : (n : ℚ) * b ≤ ((n + 1 : ℕ) : ℚ) * b := by
              push_cast; nlinarith
            exact lt_of_le_of_lt this hsn
          rcases ihn hn1 with ⟨hval_n, hlt_n⟩
          have hadd : ((n + 1 : ℕ) : ℚ) * b = (n : ℚ) * b + b := by push_cast; ring
          constructor
          · rw [pow_succ, HahnSeries.coeff_mul, hadd, Finset.sum_eq_single ((n : ℚ) * b, b)]
            · rw [hval_n, pow_succ]
            · intro t ht hne'
              rw [Finset.mem_antidiagonal] at ht
              have ht1_ge : (n : ℚ) * b ≤ t.1 := by
                by_contra hlt; exact (HahnSeries.mem_support _ _).mp ht.1 (hlt_n t.1 (not_le.mp hlt))
              have ht2_ge : b ≤ t.2 := by
                by_contra hlt
                exact (HahnSeries.mem_support _ _).mp ht.2.1 (by simpa [r1Coeff_mkR1] using hvlead.2 t.2 (not_le.mp hlt))
              exact absurd (Prod.ext (by linarith [ht.2.2]) (by linarith [ht.2.2])) hne'
            · intro hnot
              have h1 : (n : ℚ) * b ∈ (fv.1 ^ n).support :=
                (HahnSeries.mem_support _ _).mpr (by rw [hval_n]; exact pow_ne_zero n (by simpa [r1Coeff_mkR1] using hvlead.1))
              have h2 : b ∈ fv.1.support :=
                (HahnSeries.mem_support _ _).mpr (by simpa [r1Coeff_mkR1] using hvlead.1)
              exact absurd (Finset.mem_antidiagonal.mpr ⟨h1, h2, rfl⟩) hnot
          · intro r hr
            rw [pow_succ, HahnSeries.coeff_mul]
            apply Finset.sum_eq_zero; intro t ht
            rw [Finset.mem_antidiagonal] at ht
            by_cases h1 : t.1 < (n : ℚ) * b
            · rw [hlt_n t.1 h1, zero_mul]
            · have h2 : t.2 < b := by linarith [ht.2.2, hadd]
              rw [show fv.1.coeff t.2 = 0 by simpa [r1Coeff_mkR1] using hvlead.2 t.2 h2, mul_zero]
      have hc := congrArg (r1Coeff p ((p : ℚ) * b) hpb_lt1) hu_p
      rw [← mkR1_pow, r1Coeff_mkR1, r1Coeff_zero, (hpow_lead p hpb_lt1).1] at hc
      exact pow_ne_zero p (by simpa [r1Coeff_mkR1] using hvlead.1) hc
  · -- Verify `(π (k + 1)) ^ p = π k * (1 - (π (k + 1)) ^ (p - 1))`
    intro k
    dsimp only [π]
    rw [← toRCrit_asExtEmbed p (k + 1) (tPow k),
      show (1 : RCrit p) = toRCrit p (k + 2) 1 from (map_one _).symm,
      ← map_pow, ← map_pow, ← map_sub, ← map_mul]
    congr 1
    -- In `R1Quot p`, `(t^{1/p^{k+2}})^p = asExtEmbed p (t^{1/p^{k+1}}) * (1 - (t^{1/p^{k+2}})^(p-1))`!
    dsimp only [tPow]
    rw [asExtEmbed_monom p (by positivity) ⟨1, k + 1, by simp⟩]
    have hq : (1 : ℚ) / (p : ℚ) ^ (k + 1) = ((1 : ℕ) : ℚ) / (p : ℚ) ^ (k + 1) := by simp
    rw [hq, asExtMonom_eq, pow_one]
    unfold asExtGen
    rw [mul_assoc]
    -- `asExtUnitInv p (k + 1) * (1 - (t^{1/p^{k+2}})^(p-1)) = 1`!
    have hpow_pred : (monomR1 p (1 / (p : ℚ) ^ (k + 2)) (by positivity) ⟨1, k + 2, by simp⟩) ^ (p - 1) =
        monomR1 p (((p : ℚ) - 1) / (p : ℚ) ^ (k + 2)) (by positivity)
          (isZInvP_div_pow_p (isZInvP_sub (isZInvP_intCast p p) (isZInvP_one p)) (k + 2)) := by
      unfold monomR1
      rw [← mkR1_pow, mkR1_eq_iff, tQ, tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
      have heq : ((p - 1 : ℕ) : ℚ) * (1 / (p : ℚ) ^ (k + 2)) = ((p : ℚ) - 1) / (p : ℚ) ^ (k + 2) := by
        rw [Nat.cast_sub hp1, Nat.cast_one]; ring
      rw [heq]; exact truncEq_refl _
    have hpow_p : (monomR1 p (1 / (p : ℚ) ^ (k + 2)) (by positivity) ⟨1, k + 2, by simp⟩) ^ p =
        monomR1 p (1 / (p : ℚ) ^ (k + 1)) (by positivity) ⟨1, k + 1, by simp⟩ := by
      unfold monomR1
      rw [← mkR1_pow, mkR1_eq_iff, tQ, tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
      have heq : (p : ℚ) * (1 / (p : ℚ) ^ (k + 2)) = 1 / (p : ℚ) ^ (k + 1) := by
        rw [pow_succ]; field_simp
      rw [heq]; exact truncEq_refl _
    have hinv : asExtUnitInv p (k + 1) *
        (1 - monomR1 p (((p : ℚ) - 1) / (p : ℚ) ^ (k + 2)) (by positivity)
          (isZInvP_div_pow_p (isZInvP_sub (isZInvP_intCast p p) (isZInvP_one p)) (k + 2))) = 1 := by
      -- Geometric series sum `∑_{j < p^(k+2)} x^j * (1 - x) = 1 - x^(p^(k+2)) = 1`!
      unfold asExtUnitInv
      dsimp only
      let δ : ℚ := ((p : ℚ) - 1) / (p : ℚ) ^ (k + 2)
      let x := monomR1 p δ (by positivity)
        (isZInvP_div_pow_p (isZInvP_sub (isZInvP_intCast p p) (isZInvP_one p)) (k + 2))
      have hgeom : (∑ j ∈ Finset.range (p ^ (k + 2)), x ^ j) * (1 - x) = 1 - x ^ (p ^ (k + 2)) := by
        have h := geom_sum_mul_neg x (p ^ (k + 2))
        simpa [sub_eq_add_neg, mul_comm] using h
      change (∑ j ∈ Finset.range (p ^ (k + 2)), x ^ j) * (1 - x) = 1
      rw [hgeom]
      have hxp : x ^ (p ^ (k + 2)) = 0 := by
        dsimp only [x]; unfold monomR1
        rw [← mkR1_pow, ← mkR1_zero, mkR1_eq_iff, tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
        intro r hr
        rw [HahnSeries.coeff_zero, HahnSeries.coeff_single, ite_eq_right]
        have hge1 : (1 : ℚ) ≤ ((p ^ (k + 2) : ℕ) : ℚ) * δ := by
          dsimp only [δ]; push_cast
          rw [mul_div_cancel₀ _ (pow_pos hp_pos _).ne']
          have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
          linarith
        linarith
      rw [hxp, sub_zero]
    rw [hpow_p, hpow_pred, hinv, mul_one]

/-- **Omission of the $\omega$-Type $p_\infty(x)$ in `R1Quot p` (All Primes $p \ge 2$):**
NO sequence `x : ℕ → R1Quot p` can satisfy `IsInvPElem p (R1Quot p) (x 0)` and
`∀ k, (x (k + 1)) ^ p = x k * (1 - (x (k + 1)) ^ (p - 1))`! -/
theorem R1_omits_critChain (p : ℕ) [Fact p.Prime] :
    ¬ ∃ x : ℕ → R1Quot p,
      IsInvPElem p (R1Quot p) (x 0) ∧
      ∀ k : ℕ, (x (k + 1)) ^ p = x k * (1 - (x (k + 1)) ^ (p - 1)) := by
  classical
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have _ : CharP (HSeries p) p := hSeries_charP p
  rintro ⟨x, hx0, hchain⟩
  -- Helper: leading val of `v ^ n` for `n * b < 1`
  have hpow_lead_R1 : ∀ (v : R1Quot p) (b : ℚ) (hb1 : b < 1) (n : ℕ) (hnb : (n : ℚ) * b < 1),
      HasLeadingVal p b hb1 v → HasLeadingVal p ((n : ℚ) * b) hnb (v ^ n) := by
    intro v b hb1 n hnb hv
    rcases Quotient.exists_rep v with ⟨fv, hfv⟩
    have hfv_in : InR1 p fv.1 := fv.2
    have hv_mk : v = mkR1 p fv.1 hfv_in := hfv.symm
    rw [hv_mk] at hv ⊢
    rw [← mkR1_pow]
    have hrec : ∀ m : ℕ, (hm : (m : ℚ) * b < 1) →
        (fv.1 ^ m).coeff ((m : ℚ) * b) = (fv.1.coeff b) ^ m ∧
        ∀ r < (m : ℚ) * b, (fv.1 ^ m).coeff r = 0 := by
      intro m
      induction m with
      | zero =>
        intro _
        refine ⟨by simp, fun r hr => ?_⟩
        have hr0 : r < 0 := by simpa using hr
        change (HahnSeries.single (0 : ℚ) (1 : ZMod p)).coeff r = 0
        rw [HahnSeries.coeff_single, ite_eq_right (ne_of_lt hr0)]
      | succ m ihm =>
        intro hsm
        have hm1 : (m : ℚ) * b < 1 := by
          have hb0 : 0 ≤ b := by
            by_contra hlt
            exact (HahnSeries.mem_support _ _).mpr (by simpa [r1Coeff_mkR1] using hv.1) |>
              fun hm' => not_lt_of_ge (hfv_in.1 b hm').1 (not_le.mp hlt)
          have : (m : ℚ) * b ≤ ((m + 1 : ℕ) : ℚ) * b := by push_cast; nlinarith
          exact lt_of_le_of_lt this hsm
        rcases ihm hm1 with ⟨hval_m, hlt_m⟩
        have hadd : ((m + 1 : ℕ) : ℚ) * b = (m : ℚ) * b + b := by push_cast; ring
        constructor
        · rw [pow_succ, HahnSeries.coeff_mul, hadd, Finset.sum_eq_single ((m : ℚ) * b, b)]
          · rw [hval_m, pow_succ]
          · intro t ht hne'
            rw [Finset.mem_antidiagonal] at ht
            have ht1_ge : (m : ℚ) * b ≤ t.1 := by
              by_contra hlt; exact (HahnSeries.mem_support _ _).mp ht.1 (hlt_m t.1 (not_le.mp hlt))
            have ht2_ge : b ≤ t.2 := by
              by_contra hlt
              exact (HahnSeries.mem_support _ _).mp ht.2.1 (by simpa [r1Coeff_mkR1] using hv.2 t.2 (not_le.mp hlt))
            exact absurd (Prod.ext (by linarith [ht.2.2]) (by linarith [ht.2.2])) hne'
          · intro hnot
            exact absurd (Finset.mem_antidiagonal.mpr
              ⟨(HahnSeries.mem_support _ _).mpr (by rw [hval_m]; exact pow_ne_zero m (by simpa [r1Coeff_mkR1] using hv.1)),
               (HahnSeries.mem_support _ _).mpr (by simpa [r1Coeff_mkR1] using hv.1), rfl⟩) hnot
        · intro r hr
          rw [pow_succ, HahnSeries.coeff_mul]
          apply Finset.sum_eq_zero; intro t ht
          rw [Finset.mem_antidiagonal] at ht
          by_cases h1 : t.1 < (m : ℚ) * b
          · rw [hlt_m t.1 h1, zero_mul]
          · have h2 : t.2 < b := by linarith [ht.2.2, hadd]
            rw [show fv.1.coeff t.2 = 0 by simpa [r1Coeff_mkR1] using hv.2 t.2 h2, mul_zero]
    rcases hrec n hnb with ⟨hval, hlt⟩
    refine ⟨?_, ?_⟩
    · rw [r1Coeff_mkR1, hval]; exact pow_ne_zero n (by simpa [r1Coeff_mkR1] using hv.1)
    · intro r hr; rw [r1Coeff_mkR1]; exact hlt r hr
  -- Step 1: Prove by induction that `HasLeadingVal p (1 / p ^ (k + 1)) _ (x k)` for ALL `k`!
  have hxk_lead : ∀ k : ℕ,
      HasLeadingVal p (1 / (p : ℚ) ^ (k + 1))
        (by rw [div_lt_one (pow_pos hp_pos _)]; exact one_lt_pow₀ hp_gt1 (Nat.succ_ne_zero k)) (x k) := by
    intro k
    induction k with
    | zero =>
      -- From `IsInvPElem p (R1Quot p) (x 0)`, `v(x 0) = 1 / p`!
      obtain ⟨a, ha1, ha0, hap, halead⟩ := exists_leadingVal_of_ne_zero p hx0.1
      have ha_eq : a = 1 / (p : ℚ) ^ 1 := by
        apply le_antisymm
        · -- `x 0 ∣ t^{1/p}` since `(t^{1/p})^p = 0`!
          have h1p_lt : (1 : ℚ) / (p : ℚ) ^ 1 < 1 := by rw [pow_one, div_lt_one hp_pos]; exact hp_gt1
          let t1 := monomR1 p (1 / (p : ℚ) ^ 1) (by positivity) ⟨1, 1, by simp⟩
          have ht1p : t1 ^ p = 0 := by
            dsimp only [t1]; unfold monomR1
            rw [← mkR1_pow, ← mkR1_zero, mkR1_eq_iff, tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
            intro r hr
            rw [HahnSeries.coeff_zero, HahnSeries.coeff_single, ite_eq_right]
            have h1 : (p : ℚ) * (1 / (p : ℚ) ^ 1) = 1 := by rw [pow_one]; field_simp
            rw [h1]; linarith
          have hdvd := hx0.2.2 t1 ht1p
          have hval := ((R1_dvd_iff_valGe p (x 0) t1).mp hdvd).2 a ha1 halead
          by_contra hgt
          have hc := hval (1 / (p : ℚ) ^ 1) h1p_lt (not_le.mp hgt)
          simp only [t1, monomR1, r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_true] at hc
          exact one_ne_zero hc
        · -- `x 0 ^ p = 0 → 1 / p ≤ a`!
          by_contra hlt
          have hpa_lt1 : (p : ℚ) * a < 1 := by
            have hlt' : a < 1 / (p : ℚ) := by simpa [pow_one] using not_le.mp hlt
            rwa [lt_div_iff₀ hp_pos, mul_comm] at hlt'
          have hlead_p := hpow_lead_R1 (x 0) a ha1 p hpa_lt1 halead
          exact hlead_p.1 (by rw [hx0.2.1, r1Coeff_zero])
      subst ha_eq; exact halead
    | succ k ihk =>
      have hne_succ : x (k + 1) ≠ 0 := by
        intro h0
        have heq := hchain k
        rw [h0, zero_pow (Fact.out : p.Prime).ne_zero, zero_pow (by omega), sub_zero, mul_one] at heq
        exact ihk.1 (by rw [← heq, r1Coeff_zero])
      obtain ⟨b, hb1, hb0, hbp, hblead⟩ := exists_leadingVal_of_ne_zero p hne_succ
      -- First show `0 < b` (if `b = 0`, `x (k + 1)` is a unit `c + m`, so `1 - (x(k+1))^(p-1)` has coeff 0 = `1 - c^(p-1) = 0`,
      -- making RHS have coeff 0 = 0 while LHS `(x(k+1))^p` has coeff 0 = `c^p ≠ 0`!)
      have hb_pos : 0 < b := by
        by_contra hle
        have hb_eq0 : b = 0 := le_antisymm (not_lt.mp hle) hb0
        have heq := hchain k
        have hLHS0 : r1Coeff p 0 zero_lt_one ((x (k + 1)) ^ p) ≠ 0 := by
          have h0 : (p : ℚ) * b < 1 := by rw [hb_eq0, mul_zero]; norm_num
          have hl := hpow_lead_R1 (x (k + 1)) b hb1 p h0 hblead
          simpa [hb_eq0] using hl.1
        have hRHS0 : r1Coeff p 0 zero_lt_one (x k * (1 - (x (k + 1)) ^ (p - 1))) = 0 := by
          have hxk_ge : R1ValGe p (1 / (p : ℚ) ^ (k + 1)) (x k) := fun r _ hr => ihk.2 r hr
          have hmul := r1ValGe_mul p hxk_ge (r1ValGe_zero_all p (1 - (x (k + 1)) ^ (p - 1)))
          rw [add_zero] at hmul
          exact hmul 0 zero_lt_one (by positivity)
        rw [heq] at hLHS0
        exact hLHS0 hRHS0
      -- Since `0 < b`, `1 - (x (k + 1)) ^ (p - 1)` has leading val `0` (coeff 0 = 1), so RHS has leading val `1 / p ^ (k + 1)`!
      have hunit_lead : HasLeadingVal p 0 zero_lt_one (1 - (x (k + 1)) ^ (p - 1)) := by
        have hpred_ge : R1ValGe p (((p - 1 : ℕ) : ℚ) * b) ((x (k + 1)) ^ (p - 1)) := by
          have hge_pow : ∀ n : ℕ, R1ValGe p ((n : ℚ) * b) ((x (k + 1)) ^ n) := by
            intro n; induction n with
            | zero => simpa using r1ValGe_zero_all p 1
            | succ n ihn =>
              rw [pow_succ]
              have h := r1ValGe_mul p ihn (fun r _ hr => hblead.2 r hr)
              have heq : (n : ℚ) * b + b = ((n + 1 : ℕ) : ℚ) * b := by push_cast; ring
              rwa [heq] at h
          exact hge_pow (p - 1)
        have hpos_pred : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) * b :=
          mul_pos (by exact_mod_cast (by omega : 0 < p - 1)) hb_pos
        refine ⟨?_, fun r hr => r1ValGe_zero_all p _ r (lt_trans hr zero_lt_one) hr⟩
        rw [r1Coeff_sub, hpred_ge 0 zero_lt_one hpos_pred, sub_zero]
        change (HahnSeries.single (0 : ℚ) (1 : ZMod p)).coeff 0 ≠ 0
        simp
      -- Multiply `x k` (leading val `1 / p^(k+1)`) by `1 - (x(k+1))^(p-1)` (leading val `0`): leading val is `1 / p^(k+1)`!
      have hRHS_lead : HasLeadingVal p (1 / (p : ℚ) ^ (k + 1))
          (by rw [div_lt_one (pow_pos hp_pos _)]; exact one_lt_pow₀ hp_gt1 (Nat.succ_ne_zero k))
          (x k * (1 - (x (k + 1)) ^ (p - 1))) := by
        rcases Quotient.exists_rep (x k) with ⟨fx, hfx⟩
        rcases Quotient.exists_rep (1 - (x (k + 1)) ^ (p - 1)) with ⟨fu, hfu⟩
        have hfx_in : InR1 p fx.1 := fx.2; have hfu_in : InR1 p fu.1 := fu.2
        have h1 : x k = mkR1 p fx.1 hfx_in := hfx.symm
        have h2 : 1 - (x (k + 1)) ^ (p - 1) = mkR1 p fu.1 hfu_in := hfu.symm
        rw [h1] at ihk ⊢; rw [h2] at hunit_lead ⊢
        rw [← mkR1_mul]
        refine ⟨?_, ?_⟩
        · rw [r1Coeff_mkR1, HahnSeries.coeff_mul, Finset.sum_eq_single (1 / (p : ℚ) ^ (k + 1), (0 : ℚ))]
          · exact mul_ne_zero (by simpa [r1Coeff_mkR1] using ihk.1) (by simpa [r1Coeff_mkR1] using hunit_lead.1)
          · intro t ht hne'
            rw [Finset.mem_antidiagonal] at ht
            have ht1_ge : 1 / (p : ℚ) ^ (k + 1) ≤ t.1 := by
              by_contra hlt
              exact (HahnSeries.mem_support _ _).mp ht.1 (by simpa [r1Coeff_mkR1] using ihk.2 t.1 (not_le.mp hlt))
            have ht2_nn := (hfu_in.1 t.2 ht.2.1).1
            exact absurd (Prod.ext (by linarith [ht.2.2]) (by linarith [ht.2.2])) hne'
          · intro hnot
            exact absurd (Finset.mem_antidiagonal.mpr
              ⟨(HahnSeries.mem_support _ _).mpr (by simpa [r1Coeff_mkR1] using ihk.1),
               (HahnSeries.mem_support _ _).mpr (by simpa [r1Coeff_mkR1] using hunit_lead.1), add_zero _⟩) hnot
        · intro r hr
          rw [r1Coeff_mkR1, HahnSeries.coeff_mul]
          apply Finset.sum_eq_zero; intro t ht
          rw [Finset.mem_antidiagonal] at ht
          have ht2_nn := (hfu_in.1 t.2 ht.2.1).1
          have ht1_lt : t.1 < 1 / (p : ℚ) ^ (k + 1) := by linarith [ht.2.2]
          rw [show fx.1.coeff t.1 = 0 by simpa [r1Coeff_mkR1] using ihk.2 t.1 ht1_lt, zero_mul]
      -- Therefore `(x (k + 1)) ^ p` has leading val `1 / p^(k+1) < 1`, forcing `p * b = 1 / p^(k+1)`!
      have hpb_lt1 : (p : ℚ) * b < 1 := by
        by_contra hge
        have hge_pow : ∀ n : ℕ, R1ValGe p ((n : ℚ) * b) ((x (k + 1)) ^ n) := by
          intro n; induction n with
          | zero => simpa using r1ValGe_zero_all p 1
          | succ n ihn =>
            rw [pow_succ]
            have h := r1ValGe_mul p ihn (fun r _ hr => hblead.2 r hr)
            have heq : (n : ℚ) * b + b = ((n + 1 : ℕ) : ℚ) * b := by push_cast; ring
            rwa [heq] at h
        have h0 : (x (k + 1)) ^ p = 0 :=
          (r1ValGe_one_iff_eq_zero p).mp (r1ValGe_mono p (not_lt.mp hge) (hge_pow p))
        rw [hchain k] at h0
        exact hRHS_lead.1 (by rw [h0, r1Coeff_zero])
      have hLHS_lead := hpow_lead_R1 (x (k + 1)) b hb1 p hpb_lt1 hblead
      rw [hchain k] at hLHS_lead
      have hpb_eq : (p : ℚ) * b = 1 / (p : ℚ) ^ (k + 1) := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hLHS_lead.1 (hRHS_lead.2 _ hlt)
        · exact hRHS_lead.1 (hLHS_lead.2 _ hgt)
      have hb_eq : b = 1 / (p : ℚ) ^ (k + 2) := by
        rw [pow_succ, mul_comm ((p : ℚ) ^ (k + 1)) (p : ℚ)]
        field_simp [hp_pos.ne'] at hpb_eq ⊢
        linarith
      subst hb_eq; exact hblead
  -- Step 2: Lift each `x k` to `f k : HSeries p` (in `InR1 p` with finite layer `InR1Layer p (M k)`),
  -- construct an explicit finite-support approximate inverse `invK k` modulo `t^1`, and apply `no_inf_wp_chain_of_finite_pole_supp`!
  let f : ℕ → HSeries p := fun k => (Quotient.out (x k)).1
  have hf_in : ∀ k : ℕ, InR1 p (f k) := fun k => (Quotient.out (x k)).2
  have hf_mk : ∀ k : ℕ, x k = mkR1 p (f k) (hf_in k) := fun k => (Quotient.out_eq (x k)).symm
  -- Note `f k ≠ 0` (since leading coeff at `1/p^(k+1)` is nonzero)
  have hf_lead : ∀ k : ℕ,
      (f k).coeff (1 / (p : ℚ) ^ (k + 1)) ≠ 0 ∧ ∀ r < 1 / (p : ℚ) ^ (k + 1), (f k).coeff r = 0 := by
    intro k
    have hl := hxk_lead k
    rw [hf_mk k] at hl
    refine ⟨by simpa [r1Coeff_mkR1] using hl.1, fun r hr => ?_⟩
    have hr1 : r < 1 := lt_trans hr (by rw [div_lt_one (pow_pos hp_pos _)]; exact one_lt_pow₀ hp_gt1 (Nat.succ_ne_zero k))
    simpa [r1Coeff_mkR1] using hl.2 r hr
  have hf_ne : ∀ k : ℕ, f k ≠ 0 := fun k h0 => (hf_lead k).1 (by rw [h0, HahnSeries.coeff_zero])
  -- Each `f k` lies in some finite layer `M k`, so `f k` is supported on `(1/p^(M k)) ℕ`, hence `(f k)⁻¹`
  -- has `support ⊆ {q ≥ -1/p^(k+1)} ∩ (1/p^(M k)) ℤ`, so `{q ∈ ((f k)⁻¹).support | q < 0}` is FINITE!
  -- Wait: even simpler! In `HSeries p`, `f k` is a FINITE sum (finite support in `ℚ`), so the subring generated
  -- by `f k` and `tQ p (-1/p^(k+1))` lies in a finitely-generated `ℤ`-subgroup of `ℚ` (`(1/p^M) ℤ`),
  -- OR even simpler: `(f k)⁻¹` is a `HahnSeries ℚ (ZMod p)`, so its support is WELL-ORDERED (`IsPWO`)!
  -- Wait: to show `{q ∈ ((f k)⁻¹).support | q < 0}` is FINITE, use `exists_inR1Layer p (x k)` to get
  -- `M k` such that `f_trunc k := truncOne (f k)` has all exponents in `(1 / p^(M k)) ℕ`, and `f_trunc k`
  -- has the EXACT SAME `mkR1` class as `f k`!
  let ft : ℕ → HSeries p := fun k => truncOne (f k)
  have hft_in : ∀ k : ℕ, InR1 p (ft k) := fun k => inR1_truncOne (hf_in k)
  have hft_mk : ∀ k : ℕ, x k = mkR1 p (ft k) (hft_in k) := fun k => by
    rw [hf_mk k, mkR1_eq_iff]; exact truncEq_symm (truncOne_truncEq (f k))
  have hft_lead : ∀ k : ℕ,
      (ft k).coeff (1 / (p : ℚ) ^ (k + 1)) ≠ 0 ∧ ∀ r < 1 / (p : ℚ) ^ (k + 1), (ft k).coeff r = 0 := by
    intro k
    have hlt1 : (1 : ℚ) / (p : ℚ) ^ (k + 1) < 1 := by
      rw [div_lt_one (pow_pos hp_pos _)]; exact one_lt_pow₀ hp_gt1 (Nat.succ_ne_zero k)
    refine ⟨by dsimp only [ft]; rw [truncOne_coeff, ite_eq_left hlt1]; exact (hf_lead k).1,
      fun r hr => by
        dsimp only [ft]; rw [truncOne_coeff, ite_eq_left (lt_trans hr hlt1)]; exact (hf_lead k).2 r hr⟩
  have hft_ne : ∀ k : ℕ, ft k ≠ 0 := fun k h0 => (hft_lead k).1 (by rw [h0, HahnSeries.coeff_zero])
  -- Each `ft k` has all support exponents in `(1 / p^(M k)) ℕ` for some `M k ≥ k + 1`!
  have hlayer : ∀ k : ℕ, ∃ M : ℕ, k + 1 ≤ M ∧
      ∀ q ∈ (ft k).support, ∃ r : ℕ, q = (r : ℚ) / (p : ℚ) ^ M := by
    intro k
    obtain ⟨M₀, hM₀⟩ := exists_inR1Layer p (x k)
    let M := max M₀ (k + 1)
    have hM : InR1Layer p M (x k) := inR1Layer_mono p (le_max_left _ _) hM₀
    refine ⟨M, le_max_right _ _, fun q hq => ?_⟩
    rw [HahnSeries.mem_support] at hq
    dsimp only [ft] at hq; rw [truncOne_coeff] at hq
    split_ifs at hq with hq1
    · have hrc : r1Coeff p q hq1 (x k) ≠ 0 := by rw [hf_mk k, r1Coeff_mkR1]; exact hq
      exact hM q hq1 hrc
    · exact (hq rfl).elim
  choose M hM_ge hM_supp using hlayer
  -- Construct an explicit negative-support inverse `invNeg k : HSeries p` of `ft k` via finite geometric sum
  -- modulo `t^0` (`O`)! Specifically, write `ft k = c_k * t^{q_k} * (1 + g_k)` where `q_k = 1/p^(k+1)`,
  -- `g_k` has support in `(1/p^(M k)) ℕ_{>0}` (so `v(g_k) ≥ 1 / p^(M k)`!).
  -- Then `invK k := c_k⁻¹ * t^{-q_k} * ∑_{j < p^(M k)} (-g_k)^j` has:
  --   1) FINITE support in `[-1/p^(k+1), ∞)`,
  --   2) `(ft k * invK k - 1).coeff q = 0` for ALL `q < 1`!! (Since `(g_k)^(p^(M k))` has all exponents `≥ 1`!)
  let qk (k : ℕ) : ℚ := 1 / (p : ℚ) ^ (k + 1)
  let ck (k : ℕ) : ZMod p := (ft k).coeff (qk k)
  have hck_ne : ∀ k : ℕ, ck k ≠ 0 := fun k => (hft_lead k).1
  let gk (k : ℕ) : HSeries p :=
    HahnSeries.single (-(qk k)) (ck k)⁻¹ * ft k - 1
  have hgk_ge : ∀ k : ℕ, ∀ q ∈ (gk k).support, 1 / (p : ℚ) ^ (M k) ≤ q := by
    intro k q hq
    rw [HahnSeries.mem_support] at hq
    have hq_pos : 0 < q := by
      by_contra hle
      have hle' : q ≤ 0 := not_lt.mp hle
      rcases lt_or_eq_of_le hle' with hlt0 | rfl
      · dsimp only [gk] at hq
        rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, HahnSeries.coeff_one,
          ite_eq_right (ne_of_lt hlt0), sub_zero] at hq
        have hlt_qk : q - -(qk k) < qk k := by linarith
        rw [(hft_lead k).2 _ hlt_qk, mul_zero] at hq
        exact hq rfl
      · dsimp only [gk] at hq
        rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, sub_neg_eq_add, zero_add] at hq
        simp only [HahnSeries.coeff_one, ite_true] at hq
        change (ck k)⁻¹ * ck k - 1 ≠ 0 at hq
        rw [inv_mul_cancel₀ (hck_ne k), sub_self] at hq
        exact hq rfl
    -- Since `q > 0`, `q` is in the support of `single (-qk) * ft k`, so `q + qk ∈ (ft k).support`!
    have hmem_ft : q + qk k ∈ (ft k).support := by
      rw [HahnSeries.mem_support]
      dsimp only [gk] at hq
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, sub_neg_eq_add,
        HahnSeries.coeff_one, ite_eq_right (ne_of_gt hq_pos), sub_zero] at hq
      intro h0; rw [h0, mul_zero] at hq; exact hq rfl
    rcases hM_supp k (q + qk k) hmem_ft with ⟨r, hr⟩
    have hqk_div : ∃ r0 : ℕ, qk k = (r0 : ℚ) / (p : ℚ) ^ (M k) := by
      refine ⟨p ^ (M k - (k + 1)), ?_⟩
      dsimp only [qk]; push_cast
      have hsub : (p : ℚ) ^ (M k) = (p : ℚ) ^ (k + 1) * (p : ℚ) ^ (M k - (k + 1)) := by
        rw [← pow_add, Nat.add_sub_cancel' (hM_ge k)]
      rw [hsub]; field_simp [(pow_pos hp_pos _).ne']
    rcases hqk_div with ⟨r0, hr0⟩
    have hr_gt : r0 < r := by
      have : (r0 : ℚ) / (p : ℚ) ^ (M k) < (r : ℚ) / (p : ℚ) ^ (M k) := by rw [← hr0, ← hr]; linarith
      have : (r0 : ℚ) < (r : ℚ) := (div_lt_div_iff_of_pos_right (pow_pos hp_pos _)).mp this
      exact_mod_cast this
    have hr_sub : (1 : ℚ) ≤ (r : ℚ) - (r0 : ℚ) := by
      have : r0 + 1 ≤ r := hr_gt
      have : (r0 : ℚ) + 1 ≤ (r : ℚ) := by exact_mod_cast this
      linarith
    have hq_eq : q = ((r : ℚ) - (r0 : ℚ)) / (p : ℚ) ^ (M k) := by
      rw [sub_div, ← hr, ← hr0]; ring
    rw [hq_eq]
    exact div_le_div_of_nonneg_right hr_sub (pow_pos hp_pos _).le
  have hgk_fin : ∀ k : ℕ, (gk k).support.Finite := by
    intro k
    have h1 : (HahnSeries.single (-(qk k)) (ck k)⁻¹ * ft k).support.Finite :=
      support_finite_mul (support_finite_single _ _) (hft_in k).2
    have h2 : (1 : HSeries p).support.Finite := support_finite_single (0 : ℚ) (1 : ZMod p)
    exact (h1.union h2).subset (fun q hq => by
      rw [HahnSeries.mem_support] at hq
      dsimp only [gk] at hq; rw [HahnSeries.coeff_sub] at hq
      by_cases h0 : (HahnSeries.single (-(qk k)) (ck k)⁻¹ * ft k).coeff q = 0
      · right; rw [HahnSeries.mem_support]; intro h1'; rw [h0, h1', sub_zero] at hq; exact hq rfl
      · left; exact (HahnSeries.mem_support _ _).mpr h0)
  -- Define finite-support approximate inverse `invK k` satisfying `ft k * invK k ≡ 1 mod t^1`!
  let invK (k : ℕ) : HSeries p :=
    HahnSeries.single (-(qk k)) (ck k)⁻¹ * ∑ j ∈ Finset.range (p ^ (M k)), (-gk k) ^ j
  have hinvK_fin : ∀ k : ℕ, (invK k).support.Finite := by
    intro k
    have hfin_pow : ∀ j : ℕ, ((-gk k) ^ j).support.Finite := by
      intro j; induction j with
      | zero => exact support_finite_single (0 : ℚ) (1 : ZMod p)
      | succ j ih =>
        rw [pow_succ]
        have hneg : (-gk k).support.Finite := (hgk_fin k).subset (fun q hq => by
          rw [HahnSeries.mem_support] at hq ⊢; simpa using hq)
        exact support_finite_mul ih hneg
    have hfin_sum : (∑ j ∈ Finset.range (p ^ (M k)), (-gk k) ^ j).support.Finite := by
      have : ∀ s : Finset ℕ, (∑ j ∈ s, (-gk k) ^ j).support.Finite := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact ((hfin_pow a).union ih).subset (fun q hq => by
            rw [HahnSeries.mem_support, HahnSeries.coeff_add] at hq
            by_cases h0 : ((-gk k) ^ a).coeff q = 0
            · right; rw [HahnSeries.mem_support]; rwa [h0, zero_add] at hq
            · left; exact (HahnSeries.mem_support _ _).mpr h0)
      exact this _
    exact support_finite_mul (support_finite_single _ _) hfin_sum
  -- Lower bound on support of `invK k`: every `q ∈ (invK k).support` has `-qk k ≤ q`, AND coeff at `-qk k` is `(ck k)⁻¹ ≠ 0`!
  have hpow_gk_ge : ∀ k j : ℕ, ∀ q ∈ ((-gk k) ^ j).support, (j : ℚ) / (p : ℚ) ^ (M k) ≤ q := by
    intro k j
    induction j with
    | zero =>
      intro q hq; rw [pow_zero, HahnSeries.mem_support, HahnSeries.coeff_one] at hq
      split_ifs at hq with h0
      · subst h0; simp
      · exact (hq rfl).elim
    | succ j ih =>
      intro q hq
      rw [pow_succ, HahnSeries.mem_support, HahnSeries.coeff_mul] at hq
      obtain ⟨t, ht, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
      rw [Finset.mem_antidiagonal] at ht
      have h1 := ih t.1 ht.1
      have h2 : 1 / (p : ℚ) ^ (M k) ≤ t.2 := by
        apply hgk_ge k t.2
        rw [HahnSeries.mem_support] at ht ⊢
        simpa using ht.2.1
      have hadd : ((j + 1 : ℕ) : ℚ) / (p : ℚ) ^ (M k) = (j : ℚ) / (p : ℚ) ^ (M k) + 1 / (p : ℚ) ^ (M k) := by
        push_cast; ring
      linarith [ht.2.2]
  have hinvK_ge : ∀ k : ℕ, ∀ q ∈ (invK k).support, -(qk k) ≤ q := by
    intro k q hq
    rw [HahnSeries.mem_support] at hq
    dsimp only [invK] at hq
    rw [HahnSeries.coeff_single_mul, sub_neg_eq_add] at hq
    have hsum_ne : (∑ j ∈ Finset.range (p ^ (M k)), (-gk k) ^ j).coeff (q + qk k) ≠ 0 :=
      fun h0 => hq (by rw [h0, mul_zero])
    rw [HahnSeries.coeff_sum] at hsum_ne
    obtain ⟨j, _, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    have hge := hpow_gk_ge k j (q + qk k) ((HahnSeries.mem_support _ _).mpr hj_ne)
    have hnn : (0 : ℚ) ≤ (j : ℚ) / (p : ℚ) ^ (M k) := by positivity
    linarith
  have hinvK_lead : ∀ k : ℕ, (invK k).coeff (-(qk k)) = (ck k)⁻¹ := by
    intro k
    dsimp only [invK]
    rw [HahnSeries.coeff_single_mul, sub_self, HahnSeries.coeff_sum]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0
      by_contra hne
      have hge := hpow_gk_ge k j 0 ((HahnSeries.mem_support _ _).mpr hne)
      have hpos : (0 : ℚ) < (j : ℚ) / (p : ℚ) ^ (M k) :=
        div_pos (by exact_mod_cast Nat.pos_of_ne_zero hj0) (pow_pos hp_pos _)
      linarith
    · intro hnot
      exact absurd (Finset.mem_range.mpr (pow_pos (Fact.out : p.Prime).pos _)) hnot
  -- Key approximation identity: `ft k * invK k = 1 - (-gk k) ^ (p ^ (M k))`, so `(ft k * invK k - 1).coeff q = 0` for ALL `q < 1`!
  have hinvK_approx : ∀ k : ℕ, ∀ q < (1 : ℚ), (ft k * invK k - 1).coeff q = 0 := by
    intro k q hq1
    have hprod : ft k * invK k = 1 - (-gk k) ^ (p ^ (M k)) := by
      have hfg : HahnSeries.single (-(qk k)) (ck k)⁻¹ * ft k = 1 - (-gk k) := by
        dsimp only [gk]; ring
      have hgeom : (∑ j ∈ Finset.range (p ^ (M k)), (-gk k) ^ j) * (1 - (-gk k)) =
          1 - (-gk k) ^ (p ^ (M k)) := by
        have h := geom_sum_mul_neg (-gk k) (p ^ (M k))
        simpa [sub_eq_add_neg, mul_comm] using h
      calc ft k * invK k
          = (HahnSeries.single (-(qk k)) (ck k)⁻¹ * ft k) *
              (∑ j ∈ Finset.range (p ^ (M k)), (-gk k) ^ j) := by dsimp only [invK]; ring
        _ = (∑ j ∈ Finset.range (p ^ (M k)), (-gk k) ^ j) * (1 - (-gk k)) := by rw [hfg, mul_comm]
        _ = 1 - (-gk k) ^ (p ^ (M k)) := hgeom
    rw [hprod]
    have hsub : (1 - (-gk k) ^ (p ^ (M k)) - 1 : HSeries p) = -((-gk k) ^ (p ^ (M k))) := by ring
    rw [hsub, HahnSeries.coeff_neg]
    by_contra hne
    have hge := hpow_gk_ge k (p ^ (M k)) q ((HahnSeries.mem_support _ _).mpr (neg_ne_zero.mp hne))
    have h1 : ((p ^ (M k) : ℕ) : ℚ) / (p : ℚ) ^ (M k) = 1 := by
      push_cast; exact div_self (pow_pos hp_pos _).ne'
    linarith
  -- Step 3: Check the chain identity `((invK (k + 1)) ^ p - invK (k + 1) - invK k).coeff q = 0` for ALL `q < 0`!
  have hstep_wp : ∀ k : ℕ, ∀ q < (0 : ℚ),
      ((invK (k + 1)) ^ p - invK (k + 1) - invK k).coeff q = 0 := by
    intro k q hq0
    -- From `hchain k`: `TruncEq ((ft (k + 1)) ^ p) (ft k * (1 - (ft (k + 1)) ^ (p - 1)))`,
    -- i.e. `Δ := (ft (k+1))^p - ft k + ft k * (ft (k+1))^(p-1)` has `Δ.coeff r = 0` for ALL `r < 1`!
    have hΔ : ∀ r < (1 : ℚ),
        ((ft (k + 1)) ^ p - ft k * (1 - (ft (k + 1)) ^ (p - 1))).coeff r = 0 := by
      have hc := hchain k
      have hsub_in : InR1 p (1 - (ft (k + 1)) ^ (p - 1)) :=
        inR1_sub (inR1_one p) (inR1_pow (hft_in (k + 1)) (p - 1))
      have hsub_mk : (1 : R1Quot p) - mkR1 p ((ft (k + 1)) ^ (p - 1)) (inR1_pow (hft_in (k + 1)) (p - 1)) =
          mkR1 p (1 - (ft (k + 1)) ^ (p - 1)) hsub_in := by
        symm
        apply eq_sub_of_add_eq
        rw [← mkR1_add, show (1 : R1Quot p) = mkR1 p 1 (inR1_one p) from rfl, mkR1_eq_iff,
          sub_add_cancel]
        exact truncEq_refl _
      rw [hft_mk k, hft_mk (k + 1), ← mkR1_pow, ← mkR1_pow, hsub_mk, ← mkR1_mul, mkR1_eq_iff] at hc
      intro r hr1
      rw [HahnSeries.coeff_sub, hc r hr1, sub_self]
    -- Helper: if `A.coeff r = 0` for all `r < a` and `B.coeff r = 0` for all `r < b`, then `(A * B).coeff r = 0` for all `r < a + b`!
    have hmul_vanish : ∀ (A B : HSeries p) (a b : ℚ),
        (∀ r < a, A.coeff r = 0) → (∀ r < b, B.coeff r = 0) →
        ∀ r < a + b, (A * B).coeff r = 0 := by
      intro A B a b hA hB r hr
      rw [HahnSeries.coeff_mul]
      apply Finset.sum_eq_zero; intro t ht
      rw [Finset.mem_antidiagonal] at ht
      by_cases h1 : t.1 < a
      · rw [hA t.1 h1, zero_mul]
      · rw [hB t.2 (by linarith [ht.2.2]), mul_zero]
    -- Lower bounds on `invK k` and `(invK (k + 1)) ^ m`
    have hinv_van : ∀ n : ℕ, ∀ r < -(qk n), (invK n).coeff r = 0 := fun n r hr => by
      by_contra hne; linarith [hinvK_ge n r ((HahnSeries.mem_support _ _).mpr hne)]
    have hinv_pow_van : ∀ n m : ℕ, ∀ r < -((m : ℚ) * qk n), ((invK n) ^ m).coeff r = 0 := by
      intro n m; induction m with
      | zero =>
        intro r hr
        have hr0 : r < 0 := by simpa using hr
        rw [pow_zero, HahnSeries.coeff_one, ite_eq_right (ne_of_lt hr0)]
      | succ m ih =>
        intro r hr
        rw [pow_succ]
        have hadd : -(((m + 1 : ℕ) : ℚ) * qk n) = -((m : ℚ) * qk n) + -(qk n) := by push_cast; ring
        rw [hadd] at hr
        exact hmul_vanish _ _ _ _ ih (hinv_van n) r hr
    have hft_van : ∀ n : ℕ, ∀ r < qk n, (ft n).coeff r = 0 := fun n r hr => (hft_lead n).2 r hr
    -- Now multiply `Δ` by `invK k * (invK (k + 1)) ^ p`!
    -- Notice: `1 + (-qk k) + (-p * qk (k + 1)) = 1 - 2 * qk k ≥ 1 - 2/p ≥ 0`!
    have hpqk : (p : ℚ) * qk (k + 1) = qk k := by
      dsimp only [qk]; rw [pow_succ]; field_simp [hp_pos.ne']
    have h2qk_le1 : 2 * qk k ≤ 1 := by
      dsimp only [qk]
      have hle : (2 : ℚ) ≤ (p : ℚ) ^ (k + 1) := by
        have hp2q : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp2
        calc (2 : ℚ) ≤ (p : ℚ) := hp2q
          _ = (p : ℚ) ^ 1 := (pow_one _).symm
          _ ≤ (p : ℚ) ^ (k + 1) := pow_le_pow_right₀ (by linarith) (Nat.succ_pos k)
      rw [mul_one_div, div_le_one (pow_pos hp_pos _)]; exact hle
    let E1 : HSeries p := ft (k + 1) * invK (k + 1) - 1
    let E0 : HSeries p := ft k * invK k - 1
    -- Exact algebraic identity:
    -- `invK k * (invK (k+1))^p * Δ = invK k * (1 + E1)^p - (1 + E0) * (invK (k+1))^p + (1 + E0) * (1 + E1)^(p-1) * invK (k+1)`
    -- Wait: `(ft (k+1) * invK (k+1)) = 1 + E1`, `ft k * invK k = 1 + E0`!
    -- Since `(1 + E1)^p = 1 + E1^p` (char `p`!), EVERY error term has factor `E0` or `E1` (vanishing below `1`)
    -- times terms vanishing below `-2 * qk k ≥ -1`, so EVERY error term vanishes below `0`!!
    have hE1_van : ∀ r < (1 : ℚ), E1.coeff r = 0 := hinvK_approx (k + 1)
    have hE0_van : ∀ r < (1 : ℚ), E0.coeff r = 0 := hinvK_approx k
    have hprod_Δ : (invK k * (invK (k + 1)) ^ p *
        ((ft (k + 1)) ^ p - ft k * (1 - (ft (k + 1)) ^ (p - 1)))).coeff q = 0 := by
      have h1 : ∀ r < -(qk k) + -((p : ℚ) * qk (k + 1)),
          (invK k * (invK (k + 1)) ^ p).coeff r = 0 :=
        hmul_vanish _ _ _ _ (hinv_van k) (hinv_pow_van (k + 1) p)
      exact hmul_vanish _ _ _ _ h1 hΔ q (by linarith)
    -- Rewrite the exact algebraic expansion of `invK k * (invK (k + 1)) ^ p * Δ`!
    have halg : invK k * (invK (k + 1)) ^ p *
        ((ft (k + 1)) ^ p - ft k * (1 - (ft (k + 1)) ^ (p - 1))) =
        invK k * ((1 + E1) ^ p - 1) - E0 * (invK (k + 1)) ^ p +
        (1 + E0) * ((1 + E1) ^ (p - 1) - 1) * invK (k + 1) + E0 * invK (k + 1) -
        ((invK (k + 1)) ^ p - invK (k + 1) - invK k) := by
      have hft1_p : (ft (k + 1)) ^ p * (invK (k + 1)) ^ p = (1 + E1) ^ p := by
        rw [← mul_pow]; congr 1; dsimp only [E1]; ring
      have hft1_pred : (ft (k + 1)) ^ (p - 1) * (invK (k + 1)) ^ p =
          (1 + E1) ^ (p - 1) * invK (k + 1) := by
        have hsplit : (invK (k + 1)) ^ p = (invK (k + 1)) ^ (p - 1) * invK (k + 1) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [hsplit, ← mul_assoc, ← mul_pow]
        congr 2; dsimp only [E1]; ring
      have hft0 : ft k * invK k = 1 + E0 := by dsimp only [E0]; ring
      calc invK k * (invK (k + 1)) ^ p * ((ft (k + 1)) ^ p - ft k * (1 - (ft (k + 1)) ^ (p - 1)))
          = invK k * ((ft (k + 1)) ^ p * (invK (k + 1)) ^ p) -
            (ft k * invK k) * (invK (k + 1)) ^ p +
            (ft k * invK k) * ((ft (k + 1)) ^ (p - 1) * (invK (k + 1)) ^ p) := by ring
        _ = invK k * (1 + E1) ^ p - (1 + E0) * (invK (k + 1)) ^ p +
            (1 + E0) * ((1 + E1) ^ (p - 1) * invK (k + 1)) := by rw [hft1_p, hft0, hft1_pred]
        _ = invK k * ((1 + E1) ^ p - 1) - E0 * (invK (k + 1)) ^ p +
            (1 + E0) * ((1 + E1) ^ (p - 1) - 1) * invK (k + 1) + E0 * invK (k + 1) -
            ((invK (k + 1)) ^ p - invK (k + 1) - invK k) := by ring
    -- Show every error term vanishes at `q < 0`!
    have hE1_pow_sub1 : ∀ n : ℕ, ∀ r < (1 : ℚ), ((1 + E1) ^ n - 1).coeff r = 0 := by
      intro n
      induction n with
      | zero => intro r _; simp
      | succ n ihn =>
        intro r hr
        have hstep : (1 + E1) ^ (n + 1) - 1 = ((1 + E1) ^ n - 1) + ((1 + E1) ^ n - 1) * E1 + E1 := by ring
        rw [hstep, HahnSeries.coeff_add, HahnSeries.coeff_add, ihn r hr, hE1_van r hr,
          hmul_vanish _ _ 1 1 ihn hE1_van r (by linarith), zero_add, zero_add]
    have h1E0_van : ∀ r < (0 : ℚ), (1 + E0).coeff r = 0 := fun r hr => by
      rw [HahnSeries.coeff_add, HahnSeries.coeff_one, ite_eq_right (ne_of_lt hr),
        hE0_van r (by linarith), add_zero]
    have hT1 : (invK k * ((1 + E1) ^ p - 1)).coeff q = 0 :=
      hmul_vanish _ _ (-(qk k)) 1 (hinv_van k) (hE1_pow_sub1 p) q (by linarith)
    have hT2 : (E0 * (invK (k + 1)) ^ p).coeff q = 0 :=
      hmul_vanish _ _ 1 (-((p : ℚ) * qk (k + 1))) hE0_van (hinv_pow_van (k + 1) p) q (by linarith)
    have hT3 : ((1 + E0) * ((1 + E1) ^ (p - 1) - 1) * invK (k + 1)).coeff q = 0 := by
      have h12 : ∀ r < (1 : ℚ), ((1 + E0) * ((1 + E1) ^ (p - 1) - 1)).coeff r = 0 :=
        fun r hr => hmul_vanish _ _ 0 1 h1E0_van (hE1_pow_sub1 (p - 1)) r (by linarith)
      have hqk_succ_lt : qk (k + 1) ≤ 1 := by
        dsimp only [qk]; rw [div_le_one (pow_pos hp_pos _)]
        exact one_le_pow₀ (by linarith)
      exact hmul_vanish _ _ 1 (-(qk (k + 1))) h12 (hinv_van (k + 1)) q (by linarith)
    have hT4 : (E0 * invK (k + 1)).coeff q = 0 := by
      have hqk_succ_lt : qk (k + 1) ≤ 1 := by
        dsimp only [qk]; rw [div_le_one (pow_pos hp_pos _)]; exact one_le_pow₀ (by linarith)
      exact hmul_vanish _ _ 1 (-(qk (k + 1))) hE0_van (hinv_van (k + 1)) q (by linarith)
    rw [halg, HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_sub,
      hT1, hT2, hT3, hT4] at hprod_Δ
    have h0 : -((invK (k + 1) ^ p - invK (k + 1) - invK k).coeff q) = 0 := by
      simpa [sub_zero, add_zero, zero_sub] using hprod_Δ
    exact neg_eq_zero.mp h0
  let w : ℕ → (ℚ →₀ ZMod p) := fun k =>
    Finsupp.ofSupportFinite (fun q => (invK k).coeff q) (hinvK_fin k)
  have hmapDom_inj : ∀ (u : ℚ →₀ ZMod p) (r0 : ℚ),
      u.mapDomain (fun r : ℚ => (p : ℚ) * r) ((p : ℚ) * r0) = u r0 := by
    intro u r0
    have hscale_inj : Function.Injective (fun r : ℚ => (p : ℚ) * r) := mul_right_injective₀ hp_pos.ne'
    rw [Finsupp.mapDomain_apply]
    by_cases hr0 : r0 ∈ u.support
    · rw [Finsupp.sum_eq_single r0]
      · simp
      · intro r _ hne
        exact Finsupp.single_eq_of_ne (fun h => hne (hscale_inj h.symm))
      · intro h0; simp
    · have hu0 : u r0 = 0 := Finsupp.notMem_support_iff.mp hr0
      rw [hu0]
      apply Finset.sum_eq_zero; intro r hr
      exact Finsupp.single_eq_of_ne (fun h => hr0 (hscale_inj h.symm ▸ hr))
  have hpow_frob : ∀ k : ℕ, ∀ q : ℚ, ((invK k) ^ p).coeff q = frobScale p (w k) q := by
    intro k q
    let S := (hinvK_fin k).toFinset
    have hsum_inv : invK k = ∑ r ∈ S, HahnSeries.single r ((invK k).coeff r) := by
      ext a
      rw [HahnSeries.coeff_sum]
      by_cases ha : a ∈ S
      · rw [Finset.sum_eq_single a]
        · simp
        · intro r _ hra; rw [HahnSeries.coeff_single, ite_eq_right (Ne.symm hra)]
        · intro hnot; exact (hnot ha).elim
      · have h0 : (invK k).coeff a = 0 := by
          by_contra hne; exact ha ((Set.Finite.mem_toFinset _).mpr ((HahnSeries.mem_support _ _).mpr hne))
        rw [h0]
        symm; apply Finset.sum_eq_zero; intro r hr
        rw [HahnSeries.coeff_single, ite_eq_right (fun (h : a = r) => ha (h ▸ hr))]
    have hsum_pow : ∀ (T : Finset ℚ) (g : ℚ → HSeries p),
        (∑ r ∈ T, g r) ^ p = ∑ r ∈ T, (g r) ^ p := by
      intro T g
      induction T using Finset.induction_on with
      | empty => simp [zero_pow (Fact.out : p.Prime).ne_zero]
      | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih]
    rw [hsum_inv, hsum_pow, HahnSeries.coeff_sum]
    have hscale_inj : Function.Injective (fun r : ℚ => (p : ℚ) * r) :=
      mul_right_injective₀ hp_pos.ne'
    unfold frobScale
    by_cases hq_div : ∃ r : ℚ, (p : ℚ) * r = q
    · rcases hq_div with ⟨r0, rfl⟩
      rw [hmapDom_inj (w k) r0]
      change _ = (invK k).coeff r0
      by_cases hr0 : r0 ∈ S
      · rw [Finset.sum_eq_single r0]
        · rw [HahnSeries.single_pow, nsmul_eq_mul, ZMod.pow_card, HahnSeries.coeff_single_same]
        · intro r _ hne
          rw [HahnSeries.single_pow, nsmul_eq_mul, HahnSeries.coeff_single,
            ite_eq_right (fun (h : (p : ℚ) * r0 = (p : ℚ) * r) => hne (hscale_inj h.symm))]
        · intro hnot; exact (hnot hr0).elim
      · have h0 : (invK k).coeff r0 = 0 := by
          by_contra hne; exact hr0 ((Set.Finite.mem_toFinset _).mpr ((HahnSeries.mem_support _ _).mpr hne))
        rw [h0]
        apply Finset.sum_eq_zero; intro r hr
        rw [HahnSeries.single_pow, nsmul_eq_mul, HahnSeries.coeff_single,
          ite_eq_right (fun (h : (p : ℚ) * r0 = (p : ℚ) * r) => hr0 (hscale_inj h.symm ▸ hr))]
    · have h0_rhs : (w k).mapDomain (fun r : ℚ => (p : ℚ) * r) q = 0 := by
        by_contra hne
        rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hne)) with
          ⟨r0, _, hr0⟩
        exact hq_div ⟨r0, hr0⟩
      rw [h0_rhs]
      apply Finset.sum_eq_zero; intro r _
      rw [HahnSeries.single_pow, nsmul_eq_mul, HahnSeries.coeff_single,
        ite_eq_right (fun (h : q = (p : ℚ) * r) => hq_div ⟨r, h.symm⟩)]
  have hwp_step : ∀ k : ℕ, ∀ q < (0 : ℚ), wpFinsupp p (w (k + 1)) q = w k q := by
    intro k q hq0
    have h0 := hstep_wp k q hq0
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub, hpow_frob (k + 1) q] at h0
    change frobScale p (w (k + 1)) q - w (k + 1) q = w k q
    exact sub_eq_zero.mp h0
  have hwp_iter : ∀ r : ℕ, ∀ k : ℕ, ∀ q < (0 : ℚ),
      ((wpFinsupp p)^[r] (w (k + r))) q = w k q := by
    intro r
    induction r with
    | zero => intro k q _; simp
    | succ r ihr =>
      intro k q hq0
      have hcomm : (wpFinsupp p)^[r + 1] (w (k + (r + 1))) =
          (wpFinsupp p)^[r] (wpFinsupp p (w ((k + 1) + r))) := by
        rw [Function.iterate_succ_apply, show k + (r + 1) = (k + 1) + r by omega]
      have hneg_cong : ∀ (a b : ℚ →₀ ZMod p), (∀ y < (0 : ℚ), a y = b y) →
          ∀ y < (0 : ℚ), wpFinsupp p a y = wpFinsupp p b y := by
        intro a b hab y hy0
        change frobScale p a y - a y = frobScale p b y - b y
        rw [hab y hy0]
        congr 1
        unfold frobScale
        by_cases hdiv : ∃ r0 : ℚ, (p : ℚ) * r0 = y
        · rcases hdiv with ⟨r0, rfl⟩
          rw [hmapDom_inj a r0, hmapDom_inj b r0]
          exact hab r0 (by nlinarith)
        · have h0a : a.mapDomain (fun r : ℚ => (p : ℚ) * r) y = 0 := by
            by_contra hne
            rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hne)) with ⟨r0, _, hr0⟩
            exact hdiv ⟨r0, hr0⟩
          have h0b : b.mapDomain (fun r : ℚ => (p : ℚ) * r) y = 0 := by
            by_contra hne
            rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hne)) with ⟨r0, _, hr0⟩
            exact hdiv ⟨r0, hr0⟩
          rw [h0a, h0b]
      have hneg_iter : ∀ n : ℕ, ∀ (a b : ℚ →₀ ZMod p), (∀ y < (0 : ℚ), a y = b y) →
          ∀ y < (0 : ℚ), ((wpFinsupp p)^[n] a) y = ((wpFinsupp p)^[n] b) y := by
        intro n; induction n with
        | zero => intro a b hab y hy; exact hab y hy
        | succ n ihn =>
          intro a b hab y hy
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact hneg_cong _ _ (ihn a b hab) y hy
      rw [hcomm]
      have heq1 := hneg_iter r (wpFinsupp p (w ((k + 1) + r))) (w (k + r))
        (fun y hy => by
          have : (k + 1) + r = (k + r) + 1 := by omega
          rw [this]; exact hwp_step (k + r) y hy) q hq0
      rw [heq1, ihr k q hq0]
  have hS0 : ((w 0).support.filter (fun q : ℚ => q < 0)).Nonempty := by
    refine ⟨-(qk 0), Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr ?_, ?_⟩⟩
    · change (invK 0).coeff (-(qk 0)) ≠ 0
      rw [hinvK_lead 0]; exact inv_ne_zero (hck_ne 0)
    · dsimp only [qk]; exact neg_lt_zero.mpr (by positivity)
  apply no_inf_wp_chain_of_finite_pole_supp p hp2 (w 0) hS0
  intro r
  refine ⟨w r, ?_, ?_, ?_⟩
  · refine ⟨-(qk r), Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr ?_, ?_⟩⟩
    · change (invK r).coeff (-(qk r)) ≠ 0
      rw [hinvK_lead r]; exact inv_ne_zero (hck_ne r)
    · dsimp only [qk]; exact neg_lt_zero.mpr (by positivity)
  · intro q hq
    have hge := hinvK_ge r q ((HahnSeries.mem_support _ _).mpr (Finsupp.mem_support_iff.mp hq))
    have hqk_le : qk r ≤ 1 / (p : ℚ) ^ r := by
      dsimp only [qk]
      exact div_le_div_of_nonneg_left zero_le_one (pow_pos hp_pos r)
        (pow_le_pow_right₀ (by linarith) (Nat.le_succ r))
    rw [neg_div]; linarith
  · intro q hq0
    simpa [zero_add] using hwp_iter r 0 q hq0

/-- **HEADLINE THEOREM 3A-III (All-Prime Non-Isomorphism `RCrit p ≇ R1Quot p`):**
For EVERY prime $p \ge 2$, the perfected non-APF critical tower ring `RCrit p` is
**NOT** ring-isomorphic to `R1Quot p` (contrasting sharply with Wave 7's APF collapse $R_{\mathrm{half}} \cong R_1$)! -/
theorem RCrit_not_ringEquiv_R1 (p : ℕ) [Fact p.Prime] :
    IsEmpty (RCrit p ≃+* R1Quot p) := by
  refine ⟨fun e => ?_⟩
  rcases RCrit_realizes_critChain p with ⟨π, hπ0, hπchain⟩
  apply R1_omits_critChain p
  refine ⟨fun k => e (π k), isInvPElem_of_ringEquiv e hπ0, fun k => ?_⟩
  have h := congrArg e (hπchain k)
  simpa [map_pow, map_mul, map_sub, map_one] using h

end AllPrimeNonIsomorphism

/-! ## Section 3 (Target 3A): Unconditional Invariant Preservation in `RCrit 2` ($\Theta_{\mathrm{Moore}_4}$, $\Theta'_{\mathrm{AS}}$, & All-Degree Irreducible Frobenius) -/

section RCritInvariantPreservation

/-- Exact odd pole-order recurrence for $M_{\mathrm{crit}}$ ($p = 2$, $w_{K+1}^2 + w_{K+1} = \pi_K^{-1}$):
every odd pole order $m \ge 3$ maps strictly to $2m - 1 > m$, giving $2^K(m - 1) + 1 \ge 3$. -/
def mcritPoleStep (m : ℕ) : ℕ := 2 * m - 1

theorem mcrit_odd_pole_growth (m K : ℕ) (hm : 3 ≤ m) :
    mcritPoleStep^[K] m = 2 ^ K * (m - 1) + 1 ∧ 3 ≤ mcritPoleStep^[K] m := by
  induction K with
  | zero => simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]; omega
  | succ K ih =>
    rw [Function.iterate_succ_apply', mcritPoleStep, ih.1]
    have h1 : 2 * (2 ^ K * (m - 1) + 1) - 1 = 2 ^ (K + 1) * (m - 1) + 1 := by
      have hsub : 2 * (2 ^ K * (m - 1) + 1) - 1 = 2 * (2 ^ K * (m - 1)) + 1 := by omega
      rw [hsub, pow_succ]; ring
    have hpow : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by norm_num)
    have hge : 2 ≤ 2 ^ (K + 1) * (m - 1) := by
      calc 2 = 2 * 1 := by norm_num
        _ ≤ 2 ^ (K + 1) * (m - 1) := Nat.mul_le_mul (by rw [pow_succ]; omega) (by omega)
    exact ⟨h1, by omega⟩

/-- **All-Prime, All-Degree Irreducible Frobenius Survival Lemma:**
For ANY prime $p \ge 2$ and ANY irreducible polynomial $f \in \mathbb{F}_p[X]$ of degree $\ge 2$,
the critical shift factor $1 - X$ is a **UNIT** in $\mathbb{F}_p[X]/(f)$ (`AdjoinRoot f`) —
meaning the critical AS operator $t^{-1/p^k} \mapsto t^{-1/p^k} - t^{-1/p^{k+1}}$ acts as an
invertible endomorphism $(1 - F)$ on the $\mathbb{F}_{p^{\deg f}}$-ray invariant of $P_f(w) = t^{-1}$,
so $(1 - F)^K \ne 0$ for every stage $K \in \mathbb{N}$! -/
theorem irred_frob_one_sub_X_isUnit (p : ℕ) [Fact p.Prime] {f : Polynomial (ZMod p)}
    (hf : Irreducible f) (hdeg : 2 ≤ f.natDegree) :
    IsUnit ((1 : AdjoinRoot f) - AdjoinRoot.root f) := by
  have : Fact (Irreducible f) := ⟨hf⟩
  apply isUnit_iff_ne_zero.mpr
  intro h0
  have hroot : AdjoinRoot.root f = 1 := (sub_eq_zero.mp h0).symm
  have heval : Polynomial.aeval (AdjoinRoot.root f) f = 0 := AdjoinRoot.aeval_eq f ▸ AdjoinRoot.mk_self
  rw [hroot] at heval
  have hfeval : f.eval 1 = 0 := by
    have h1 : Polynomial.aeval (1 : AdjoinRoot f) f = (AdjoinRoot.of f) (f.eval 1) := by
      rw [Polynomial.aeval_def, Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range]
      simp [map_sum]
    rw [h1] at heval
    exact (AdjoinRoot.of f).injective (by rwa [map_zero])
  have hdvd : (Polynomial.X - Polynomial.C (1 : ZMod p)) ∣ f := Polynomial.dvd_iff_isRoot.mpr hfeval
  obtain ⟨q, hEq⟩ := hdvd
  rcases hf.isUnit_or_isUnit hEq with hu | hq
  · have hdeg1 : (Polynomial.X - Polynomial.C (1 : ZMod p)).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C 1
    have hdeg0 : (Polynomial.X - Polynomial.C (1 : ZMod p)).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · have hdeg_q : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hq
    have hdeg_eq : f.natDegree = (Polynomial.X - Polynomial.C (1 : ZMod p)).natDegree + q.natDegree := by
      rw [hEq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero 1) hq.ne_zero]
    rw [Polynomial.natDegree_X_sub_C, hdeg_q] at hdeg_eq
    omega

/-- Explicit Pascal polynomial in `HSeries 2` at stage `K`:
`pascalQ2H K = ∑ j ∈ range (K + 1), C (K.choose j) * t^((1 - 1 / 2^j) / 4)`.
Its 4th power is `pascalP2H K = ∑ j ∈ range (K + 1), C (K.choose j) * t^(1 - 1 / 2^j)`,
and in `R1Quot 2` it satisfies the **exact cancellation identity**
`(asExtIter 2 K (t^{1/4})) * mkR1 (pascalQ2H K) = t^{1/4}` for ALL `K : ℕ`! -/
def pascalQ2H (K : ℕ) : HSeries 2 :=
  ∑ j ∈ Finset.range (K + 1),
    HahnSeries.single (((1 : ℚ) - 1 / (2 : ℚ) ^ j) / 4) ((K.choose j : ℕ) : ZMod 2)

private theorem pascalQ2H_inR1 (K : ℕ) : InR1 2 (pascalQ2H K) := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  apply inR1_sum
  intro j _
  refine inR1_single ?_ ?_ _
  · have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ j := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℚ) / (2 : ℚ) ^ j ≤ 1 := by rw [div_le_one (by positivity)]; exact h1
    linarith
  · have h1 : IsZInvP 2 ((1 : ℚ) - 1 / (2 : ℚ) ^ j) :=
      isZInvP_sub (isZInvP_one 2) ⟨1, j, by simp⟩
    have h4 : (((1 : ℚ) - 1 / (2 : ℚ) ^ j) / 4) = ((1 : ℚ) - 1 / (2 : ℚ) ^ j) / (2 : ℚ) ^ 2 := by norm_num
    rw [h4]
    exact isZInvP_div_pow_p h1 2

def pascalQ2 (K : ℕ) : R1Quot 2 :=
  mkR1 2 (pascalQ2H K) (pascalQ2H_inR1 K)

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private theorem geom_sum_mul_one_sub {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (∑ k ∈ Finset.range n, x ^ k) * (1 - x) = 1 - x ^ n := by
  have h := geom_sum_mul x n
  calc (∑ k ∈ Finset.range n, x ^ k) * (1 - x)
      = -((∑ k ∈ Finset.range n, x ^ k) * (x - 1)) := by ring
    _ = -(x ^ n - 1) := by rw [h]
    _ = 1 - x ^ n := by ring

private theorem pascalQ2_exp_nonneg (j : ℕ) : 0 ≤ (((1 : ℚ) - 1 / (2 : ℚ) ^ j) / 4) := by
  have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ j := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℚ) / (2 : ℚ) ^ j ≤ 1 := by rw [div_le_one (by positivity)]; exact h1
  linarith

private theorem pascalQ2_exp_isZInvP (j : ℕ) : IsZInvP 2 (((1 : ℚ) - 1 / (2 : ℚ) ^ j) / 4) := by
  have h4 : (((1 : ℚ) - 1 / (2 : ℚ) ^ j) / 4) = ((1 : ℚ) - 1 / (2 : ℚ) ^ j) / (2 : ℚ) ^ 2 := by norm_num
  rw [h4]
  exact isZInvP_div_pow_p (isZInvP_sub (isZInvP_one 2) ⟨1, j, by simp⟩) 2

private theorem one_div_pow2_isZInvP (m : ℕ) : IsZInvP 2 (1 / (2 : ℚ) ^ m) :=
  ⟨1, m, by simp⟩

private theorem quarter_isZInvP : IsZInvP 2 ((1 : ℚ) / 4) :=
  ⟨1, 2, by norm_num⟩

/-- Helper: `asExtEmbed 2` on `monomR1 2 ((1 - 1 / 2^j) / 4)` multiplied by `1 + t^{1/8}` equals
`monomR1 2 ((1 - 1 / 2^j) / 4) + monomR1 2 ((1 - 1 / 2^(j + 1)) / 4)`! -/
private theorem asExtEmbed_pascalQ2_term (j : ℕ) :
    asExtEmbed 2 (monomR1 2 (((1 : ℚ) - 1 / (2 : ℚ) ^ j) / 4)
      (pascalQ2_exp_nonneg j) (pascalQ2_exp_isZInvP j)) *
    (1 + monomR1 2 (1 / (2 : ℚ) ^ 3) (by positivity) (one_div_pow2_isZInvP 3)) =
    monomR1 2 (((1 : ℚ) - 1 / (2 : ℚ) ^ j) / 4)
      (pascalQ2_exp_nonneg j) (pascalQ2_exp_isZInvP j) +
    monomR1 2 (((1 : ℚ) - 1 / (2 : ℚ) ^ (j + 1)) / 4)
      (pascalQ2_exp_nonneg (j + 1)) (pascalQ2_exp_isZInvP (j + 1)) := by
  have hq_j : (((1 : ℚ) - 1 / (2 : ℚ) ^ j) / 4) = ((2 ^ j - 1 : ℕ) : ℚ) / (2 : ℚ) ^ (j + 2) := by
    have hpow : (1 : ℕ) ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
    rw [Nat.cast_sub hpow, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, pow_add]
    field_simp; ring
  have hchar2_add : ∀ a b : R1Quot 2, (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
    intro a b
    induction a using Quotient.inductionOn' with
    | h fa =>
      induction b using Quotient.inductionOn' with
      | h fb =>
        have hfa : InR1 2 fa.1 := fa.2; have hfb : InR1 2 fb.1 := fb.2
        have h1 : Quotient.mk'' fa = mkR1 2 fa.1 hfa := rfl
        have h2 : Quotient.mk'' fb = mkR1 2 fb.1 hfb := rfl
        rw [h1, h2, ← mkR1_add, ← mkR1_pow, ← mkR1_pow, ← mkR1_pow, ← mkR1_add, mkR1_eq_iff]
        have _ : CharP (HSeries 2) 2 := hSeries_charP 2
        rw [add_pow_char]; exact truncEq_refl _
  have hpow2_add : ∀ (n : ℕ) (a b : R1Quot 2), (a + b) ^ (2 ^ n) = a ^ (2 ^ n) + b ^ (2 ^ n) := by
    intro n a b; induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_mul, ih, hchar2_add, ← pow_mul, ← pow_mul, ← pow_succ]
  let u := monomR1 2 (1 / (2 : ℚ) ^ (j + 3)) (by positivity) (one_div_pow2_isZInvP (j + 3))
  have hu_pow : (1 + u) ^ (2 ^ j) = 1 + monomR1 2 (1 / (2 : ℚ) ^ 3) (by positivity) (one_div_pow2_isZInvP 3) := by
    rw [hpow2_add, one_pow]
    congr 1
    dsimp only [u]; unfold monomR1
    rw [← mkR1_pow, mkR1_eq_iff, tQ, tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
    have hexp : ((2 ^ j : ℕ) : ℚ) * (1 / (2 : ℚ) ^ (j + 3)) = 1 / (2 : ℚ) ^ 3 := by
      push_cast; rw [pow_add]; field_simp
    rw [hexp]; exact truncEq_refl _
  have hinv_u : asExtUnitInv 2 (j + 2) * (1 + u) = 1 := by
    have h1u : (1 + u : R1Quot 2) = 1 - u := by
      apply eq_sub_of_add_eq
      have hu2 : u + u = 0 := by
        unfold u monomR1; rw [← mkR1_add, ← mkR1_zero, mkR1_eq_iff]
        intro r _; rw [HahnSeries.coeff_add, HahnSeries.coeff_zero]; exact zmod2_add_self _
      rw [add_assoc, hu2, add_zero]
    have hsum_eq : asExtUnitInv 2 (j + 2) = ∑ k ∈ Finset.range (2 ^ (j + 3)), u ^ k := by
      unfold asExtUnitInv
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1; unfold u monomR1; rw [mkR1_eq_iff]
      have hδ : (((2 : ℕ) : ℚ) - 1) / ((2 : ℕ) : ℚ) ^ (j + 2 + 1) = 1 / (2 : ℚ) ^ (j + 3) := by norm_num
      rw [hδ]; exact truncEq_refl _
    rw [hsum_eq, h1u, geom_sum_mul_one_sub]
    have hup : u ^ (2 ^ (j + 3)) = 0 := by
      dsimp only [u]; unfold monomR1
      rw [← mkR1_pow, ← mkR1_zero, mkR1_eq_iff, tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
      intro r hr
      rw [HahnSeries.coeff_zero, HahnSeries.coeff_single, ite_eq_right]
      have h1 : ((2 ^ (j + 3) : ℕ) : ℚ) * (1 / (2 : ℚ) ^ (j + 3)) = 1 := by push_cast; field_simp
      rw [h1]; linarith
    rw [hup, sub_zero]
  rw [asExtEmbed_monom 2 (pascalQ2_exp_nonneg j) (pascalQ2_exp_isZInvP j)]
  have hm_eq : asExtMonom 2 (((1 : ℚ) - 1 / (2 : ℚ) ^ j) / 4) =
      asExtMonom 2 (((2 ^ j - 1 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) ^ (j + 2)) :=
    congrArg (asExtMonom 2) (by simpa using hq_j)
  rw [hm_eq, asExtMonom_eq, ← hu_pow]
  unfold asExtGen
  rw [mul_pow, mul_assoc]
  have hpow_cancel : asExtUnitInv 2 (j + 2) ^ (2 ^ j - 1) * (1 + u) ^ (2 ^ j) = 1 + u := by
    have hsplit : (1 + u) ^ (2 ^ j) = (1 + u) ^ (2 ^ j - 1) * (1 + u) := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow j 2 (by norm_num))]
    rw [hsplit, ← mul_assoc, ← mul_pow, hinv_u, one_pow, one_mul]
  rw [hpow_cancel, mul_add, mul_one]
  congr 1
  · unfold monomR1
    rw [← mkR1_pow, mkR1_eq_iff, tQ, tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul, Nat.cast_ofNat]
    have : ((2 ^ j - 1 : ℕ) : ℚ) * (1 / (2 : ℚ) ^ (j + 2)) = ((2 ^ j - 1 : ℕ) : ℚ) / (2 : ℚ) ^ (j + 2) := by ring
    rw [this, ← hq_j]; exact truncEq_refl _
  · dsimp only [u]; unfold monomR1
    rw [← mkR1_pow, ← mkR1_mul, mkR1_eq_iff, tQ, tQ, tQ, HahnSeries.single_pow, one_pow,
      nsmul_eq_mul, Nat.cast_ofNat, HahnSeries.single_mul_single, one_mul]
    have hsum : ((2 ^ j - 1 : ℕ) : ℚ) * (1 / (2 : ℚ) ^ (j + 2)) + 1 / (2 : ℚ) ^ (j + 3) =
        ((1 : ℚ) - 1 / (2 : ℚ) ^ (j + 1)) / 4 := by
      have hpow : (1 : ℕ) ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
      rw [Nat.cast_sub hpow, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, pow_add, pow_add, pow_succ]
      field_simp; ring
    rw [hsum]; exact truncEq_refl _

/-- **Exact Cancellation Identity (`asExtIter 2 K (t^{1/4}) * pascalQ2 K = t^{1/4}` in `R1Quot 2` for ALL `K : ℕ`)!** -/
theorem asExtIter_quarter_mul_pascalQ2 (K : ℕ) :
    asExtIter 2 K (monomR1 2 (1 / 4) (by norm_num) quarter_isZInvP) * pascalQ2 K =
      monomR1 2 (1 / 4) (by norm_num) quarter_isZInvP := by
  let term (j : ℕ) : R1Quot 2 :=
    monomR1 2 (((1 : ℚ) - 1 / (2 : ℚ) ^ j) / 4) (pascalQ2_exp_nonneg j) (pascalQ2_exp_isZInvP j)
  -- Express `pascalQ2 K` as a `Finset.sum` of `monomR1` terms
  have hQ_sum : ∀ N : ℕ, pascalQ2 N =
      ∑ j ∈ Finset.range (N + 1), mkScalar 2 ((N.choose j : ℕ) : ZMod 2) * term j := by
    intro N
    unfold pascalQ2 pascalQ2H
    have hsum_mk : ∀ s : Finset ℕ,
        (∑ j ∈ s, mkScalar 2 ((N.choose j : ℕ) : ZMod 2) * term j) =
        mkR1 2 (∑ j ∈ s, HahnSeries.single (((1 : ℚ) - 1 / (2 : ℚ) ^ j) / 4) ((N.choose j : ℕ) : ZMod 2))
          (inR1_sum _ _ fun j _ => inR1_single (pascalQ2_exp_nonneg j) (pascalQ2_exp_isZInvP j) _) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp [mkR1_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, ih]
        dsimp only [term]; unfold mkScalar monomR1
        rw [← mkR1_mul, ← mkR1_add, mkR1_eq_iff, Finset.sum_insert ha, tQ,
          HahnSeries.single_mul_single, zero_add, mul_one]
        exact truncEq_refl _
    exact (hsum_mk _).symm
  -- Step recurrence: `asExtEmbed 2 (pascalQ2 N) * (1 + t^{1/8}) = pascalQ2 (N + 1)`!
  have hQ_step : ∀ N : ℕ,
      asExtEmbed 2 (pascalQ2 N) * (1 + monomR1 2 (1 / (2 : ℚ) ^ 3) (by positivity) (one_div_pow2_isZInvP 3)) =
        pascalQ2 (N + 1) := by
    intro N
    have hmk_asExt : ∀ c : ZMod 2, asExtEmbed 2 (mkScalar 2 c) = mkScalar 2 c := by
      intro c
      fin_cases c
      · change asExtEmbed 2 (mkScalar 2 0) = mkScalar 2 0; rw [mkScalar_zero, map_zero]
      · change asExtEmbed 2 (mkScalar 2 1) = mkScalar 2 1; rw [mkScalar_one, map_one]
    rw [hQ_sum N, hQ_sum (N + 1), map_sum, Finset.sum_mul]
    have hsplit : ∑ j ∈ Finset.range (N + 1),
        asExtEmbed 2 (mkScalar 2 ((N.choose j : ℕ) : ZMod 2) * term j) *
          (1 + monomR1 2 (1 / (2 : ℚ) ^ 3) (by positivity) (one_div_pow2_isZInvP 3)) =
        (∑ j ∈ Finset.range (N + 1), mkScalar 2 ((N.choose j : ℕ) : ZMod 2) * term j) +
        (∑ j ∈ Finset.range (N + 1), mkScalar 2 ((N.choose j : ℕ) : ZMod 2) * term (j + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, hmk_asExt, mul_assoc]
      dsimp only [term]
      rw [asExtEmbed_pascalQ2_term j, mul_add]
    rw [hsplit]
    -- Re-index via Pascal's identity `(N + 1).choose (j + 1) = N.choose j + N.choose (j + 1)`!
    rw [Finset.sum_range_succ' _ (N + 1), Finset.sum_range_succ' _ N]
    simp only [Nat.choose_zero_right, Nat.cast_one, mkScalar_one, one_mul]
    rw [Finset.sum_range_succ _ N, Finset.sum_range_succ _ N]
    simp only [Nat.choose_self, Nat.cast_one, mkScalar_one, one_mul]
    have hcombine :
        (∑ k ∈ Finset.range N, mkScalar 2 ((N.choose (k + 1) : ℕ) : ZMod 2) * term (k + 1)) +
        (∑ k ∈ Finset.range N, mkScalar 2 ((N.choose k : ℕ) : ZMod 2) * term (k + 1)) =
        ∑ k ∈ Finset.range N, mkScalar 2 (((N + 1).choose (k + 1) : ℕ) : ZMod 2) * term (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← add_mul, ← mkScalar_add, Nat.choose_succ_succ, Nat.cast_add, add_comm]
    calc (∑ k ∈ Finset.range N, mkScalar 2 ((N.choose (k + 1) : ℕ) : ZMod 2) * term (k + 1)) + term 0 +
          ((∑ k ∈ Finset.range N, mkScalar 2 ((N.choose k : ℕ) : ZMod 2) * term (k + 1)) + term (N + 1))
        = ((∑ k ∈ Finset.range N, mkScalar 2 ((N.choose (k + 1) : ℕ) : ZMod 2) * term (k + 1)) +
            (∑ k ∈ Finset.range N, mkScalar 2 ((N.choose k : ℕ) : ZMod 2) * term (k + 1))) +
          term (N + 1) + term 0 := by ring
      _ = (∑ k ∈ Finset.range N, mkScalar 2 (((N + 1).choose (k + 1) : ℕ) : ZMod 2) * term (k + 1)) +
          term (N + 1) + term 0 := by rw [hcombine]
  -- Base step `asExtEmbed 2 (t^{1/4}) * (1 + t^{1/8}) = t^{1/4}`:
  have hbase_step :
      asExtEmbed 2 (monomR1 2 (1 / 4) (by norm_num) quarter_isZInvP) *
        (1 + monomR1 2 (1 / (2 : ℚ) ^ 3) (by positivity) (one_div_pow2_isZInvP 3)) =
      monomR1 2 (1 / 4) (by norm_num) quarter_isZInvP := by
    rw [asExtEmbed_monom 2 (by norm_num) quarter_isZInvP]
    have hm : asExtMonom 2 ((1 : ℚ) / 4) = asExtMonom 2 (((1 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) ^ 2) :=
      congrArg (asExtMonom 2) (by norm_num)
    rw [hm, asExtMonom_eq, pow_one]
    unfold asExtGen; rw [mul_assoc]
    have hinv : asExtUnitInv 2 2 * (1 + monomR1 2 (1 / (2 : ℚ) ^ 3) (by positivity) (one_div_pow2_isZInvP 3)) = 1 := by
      let u := monomR1 2 (1 / (2 : ℚ) ^ 3) (by positivity) (one_div_pow2_isZInvP 3)
      have h1u : (1 + u : R1Quot 2) = 1 - u := by
        apply eq_sub_of_add_eq
        have hu2 : u + u = 0 := by
          unfold u monomR1; rw [← mkR1_add, ← mkR1_zero, mkR1_eq_iff]
          intro r _; rw [HahnSeries.coeff_add, HahnSeries.coeff_zero]; exact zmod2_add_self _
        rw [add_assoc, hu2, add_zero]
      have hsum_eq : asExtUnitInv 2 2 = ∑ k ∈ Finset.range (2 ^ 3), u ^ k := by
        unfold asExtUnitInv
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1; unfold u monomR1; rw [mkR1_eq_iff]; norm_num; exact truncEq_refl _
      change asExtUnitInv 2 2 * (1 + u) = 1
      rw [hsum_eq, h1u, geom_sum_mul_one_sub]
      have hup : u ^ (2 ^ 3) = 0 := by
        dsimp only [u]; unfold monomR1
        rw [← mkR1_pow, ← mkR1_zero, mkR1_eq_iff, tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
        intro r hr; rw [HahnSeries.coeff_zero, HahnSeries.coeff_single, ite_eq_right]; norm_num; linarith
      rw [hup, sub_zero]
    rw [hinv, mul_one]
    unfold monomR1; rw [mkR1_eq_iff]; norm_num; exact truncEq_refl _
  induction K with
  | zero =>
    rw [asExtIter_zero, hQ_sum 0]
    simp only [zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one, mkScalar_one, one_mul]
    have h1 : term 0 = 1 := by
      dsimp only [term]; unfold monomR1
      rw [show (1 : R1Quot 2) = mkR1 2 1 (inR1_one 2) from rfl, mkR1_eq_iff]
      norm_num; exact truncEq_refl _
    rw [h1, mul_one]
  | succ K ih =>
    rw [asExtIter_succ, ← hQ_step K, ← mul_assoc, ← map_mul, ih, hbase_step]

/-- **HEADLINE THEOREM 3A-IV (`RCrit 2 ⊨ ThetaMoore4`, Unconditional Lean Proof!):**
The perfected non-APF critical tower ring `RCrit 2` satisfies the degree-4 Moore sentence
$\Theta_{\mathrm{Moore}_4}$ (witnessed directly by `toRCrit 2 0 (t^{1/4})`), proved via the exact
cancellation identity `asExtIter 2 K (t^{1/4}) * pascalQ2 K = t^{1/4}` and the invertible
order-3 Pascal recurrence $(\Delta_1', \Delta_2') = (\Delta_2, \Delta_1 + \Delta_2)$ on
$\mathbb{F}_2^2 \setminus \{(0, 0)\}$! -/
theorem RCrit_satisfies_ThetaMoore4 : ThetaMoore4 (RCrit 2) := by
  have _ : CharP (HSeries 2) 2 := hSeries_charP 2
  let t14 : R1Quot 2 := monomR1 2 (1 / 4) (by norm_num) quarter_isZInvP
  refine ⟨toRCrit 2 0 t14, ?_, ?_⟩
  · rw [← map_pow]
    have h0 : t14 ^ 4 = 0 := by
      dsimp only [t14]; unfold monomR1
      rw [← mkR1_pow, ← mkR1_zero, mkR1_eq_iff, tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
      intro r hr; rw [HahnSeries.coeff_zero, HahnSeries.coeff_single, ite_eq_right]; norm_num; linarith
    rw [h0, map_zero]
  · intro z hz
    rcases exists_toRCrit 2 z with ⟨K, z₀, rfl⟩
    have hαK : toRCrit 2 0 t14 = toRCrit 2 K (asExtIter 2 K t14) := by
      change mkRCrit 2 0 t14 = mkRCrit 2 K (asExtIter 2 K t14)
      simpa [Nat.sub_zero] using mkRCrit_lift_ge 2 (Nat.zero_le K) t14
    have hEq_rcrit : toRCrit 2 K (z₀ ^ 4 + asExtIter 2 K t14 ^ 2 * z₀ ^ 2 + asExtIter 2 K t14 ^ 3 * z₀) =
        toRCrit 2 K 1 := by
      simp only [map_add, map_mul, map_pow, map_one, ← hαK]
      exact hz
    have hEq := toRCrit_injective 2 K hEq_rcrit
    -- Multiply BOTH sides by `(pascalQ2 K) ^ 4` and set `w := z₀ * pascalQ2 K`!
    let w : R1Quot 2 := z₀ * pascalQ2 K
    have hcancel : asExtIter 2 K t14 * pascalQ2 K = t14 := asExtIter_quarter_mul_pascalQ2 K
    have hw_eq : w ^ 4 + t14 ^ 2 * w ^ 2 + t14 ^ 3 * w = (pascalQ2 K) ^ 4 := by
      have hmul := congrArg (· * (pascalQ2 K) ^ 4) hEq
      have hlhs : (z₀ ^ 4 + asExtIter 2 K t14 ^ 2 * z₀ ^ 2 + asExtIter 2 K t14 ^ 3 * z₀) * (pascalQ2 K) ^ 4 =
          (z₀ * pascalQ2 K) ^ 4 + (asExtIter 2 K t14 * pascalQ2 K) ^ 2 * (z₀ * pascalQ2 K) ^ 2 +
          (asExtIter 2 K t14 * pascalQ2 K) ^ 3 * (z₀ * pascalQ2 K) := by ring
      rw [hlhs, hcancel, one_mul] at hmul
      exact hmul
    -- Compute `(pascalQ2H K) ^ 4 = ∑ j ∈ range (K + 1), single (1 - 1 / 2^j) (K.choose j : ZMod 2)`!
    let pK : HSeries 2 := ∑ j ∈ Finset.range (K + 1),
      HahnSeries.single ((1 : ℚ) - 1 / (2 : ℚ) ^ j) ((K.choose j : ℕ) : ZMod 2)
    have hpK_eq : (pascalQ2H K) ^ 4 = pK := by
      have hsum_pow4 : ∀ (s : Finset ℕ) (g : ℕ → HSeries 2),
          (∑ j ∈ s, g j) ^ 4 = ∑ j ∈ s, (g j) ^ 4 := by
        intro s g; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, show (4 : ℕ) = 2 * 2 by rfl,
            pow_mul, add_pow_char, add_pow_char, ← pow_mul, ← pow_mul, ih]
      unfold pascalQ2H
      rw [hsum_pow4]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [HahnSeries.single_pow, nsmul_eq_mul]
      have hc4 : (((K.choose j : ℕ) : ZMod 2)) ^ 4 = ((K.choose j : ℕ) : ZMod 2) := by
        have h2 : ∀ c : ZMod 2, c ^ 2 = c := fun c => ZMod.pow_card c
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2, h2]
      rw [hc4]
      have hexp : ((4 : ℕ) : ℚ) * (((1 : ℚ) - 1 / (2 : ℚ) ^ j) / 4) = (1 : ℚ) - 1 / (2 : ℚ) ^ j := by
        rw [Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num)]
      rw [hexp]
    have hpK_in : InR1 2 pK := by rw [← hpK_eq]; exact inR1_pow (pascalQ2H_inR1 K) 4
    -- Lift `hw_eq` to `TruncEq (moore4Op fw.1) pK`!
    rcases Quotient.exists_rep w with ⟨fw, hfw⟩
    have hfw_in : InR1 2 fw.1 := fw.2
    have hfw_mk : w = mkR1 2 fw.1 hfw_in := hfw.symm
    have ht14_2 : t14 ^ 2 = mkR1 2 (tQ 2 (1 / 2)) (inR1_single (by norm_num) ⟨1, 1, by norm_num⟩ 1) := by
      dsimp only [t14]; unfold monomR1; rw [← mkR1_pow, mkR1_eq_iff, tQ, tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
      norm_num; exact truncEq_refl _
    have ht14_3 : t14 ^ 3 = mkR1 2 (tQ 2 (3 / 4)) (inR1_single (by norm_num) ⟨3, 2, by norm_num⟩ 1) := by
      dsimp only [t14]; unfold monomR1; rw [← mkR1_pow, mkR1_eq_iff, tQ, tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
      norm_num; exact truncEq_refl _
    have hQ4 : (pascalQ2 K) ^ 4 = mkR1 2 pK hpK_in := by
      unfold pascalQ2; rw [← mkR1_pow, mkR1_eq_iff, hpK_eq]; exact truncEq_refl _
    rw [hfw_mk, ht14_2, ht14_3, hQ4, ← mkR1_pow, ← mkR1_pow, ← mkR1_mul, ← mkR1_mul,
      ← mkR1_add, ← mkR1_add, mkR1_eq_iff] at hw_eq
    -- Apply `moore4_double_critical_iff` at `δ0 = 1`!
    have hrays := (moore4_double_critical_iff hpK_in).mp ⟨fw.1, hfw_in, hw_eq⟩ 1 (by norm_num) le_rfl
    -- Compute `moore4RaySum r 1 (truncOne pK)` = `∑_{j ≤ K, j % 3 = r} (K.choose j : ZMod 2)`!
    have hM_bound : ∀ k : ℕ, 3 * (K + 1) ≤ k → (truncOne pK).coeff (1 - (1 : ℚ) / (2 : ℚ) ^ k) = 0 := by
      intro k hk
      rw [truncOne_coeff]
      split_ifs with hlt
      · dsimp only [pK]; rw [HahnSeries.coeff_sum]
        apply Finset.sum_eq_zero; intro j hj
        rw [Finset.mem_range] at hj
        rw [HahnSeries.coeff_single, ite_eq_right]
        intro hEq
        have hpow_lt : (2 : ℚ) ^ j < (2 : ℚ) ^ k := pow_lt_pow_right₀ (by norm_num) (by omega)
        have hdiv_lt : (1 : ℚ) / (2 : ℚ) ^ k < 1 / (2 : ℚ) ^ j :=
          div_lt_div_of_pos_left one_pos (by positivity) hpow_lt
        linarith
      · rfl
    have hray_eval : ∀ r : Fin 3,
        moore4RaySum r 1 (truncOne pK) =
          ∑ j ∈ (Finset.range (K + 1)).filter (fun j => j % 3 = r.val), ((K.choose j : ℕ) : ZMod 2) := by
      intro r
      rw [moore4RaySum_eq_sum_range r one_pos (inR1_truncOne hpK_in).2 (K + 1) hM_bound]
      -- Each term `m < K + 1` evaluates `pK` at `1 - 1 / 2^(3*m + r)`!
      have hpK_at : ∀ k : ℕ, (truncOne pK).coeff (1 - (1 : ℚ) / (2 : ℚ) ^ k) =
          if k < K + 1 then ((K.choose k : ℕ) : ZMod 2) else 0 := by
        intro k
        have hlt1 : (1 : ℚ) - 1 / (2 : ℚ) ^ k < 1 := by
          have : (0 : ℚ) < 1 / (2 : ℚ) ^ k := by positivity
          linarith
        rw [truncOne_coeff, ite_eq_left hlt1]
        dsimp only [pK]; rw [HahnSeries.coeff_sum]
        split_ifs with hk
        · rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk
            rw [HahnSeries.coeff_single, ite_eq_right]
            intro hEq
            have hpow_eq : (2 : ℚ) ^ j = (2 : ℚ) ^ k := by
              have h1 : (1 : ℚ) / (2 : ℚ) ^ j = 1 / (2 : ℚ) ^ k := by linarith
              simpa [one_div] using h1
            have : j = k := (pow_right_injective₀ (by norm_num) (by norm_num)) hpow_eq
            exact hjk this
          · intro hnot; exact (hnot (Finset.mem_range.mpr hk)).elim
        · apply Finset.sum_eq_zero; intro j hj
          rw [Finset.mem_range] at hj
          rw [HahnSeries.coeff_single, ite_eq_right]
          intro hEq
          have hpow_lt : (2 : ℚ) ^ j < (2 : ℚ) ^ k := pow_lt_pow_right₀ (by norm_num) (by omega)
          have hdiv_lt : (1 : ℚ) / (2 : ℚ) ^ k < 1 / (2 : ℚ) ^ j :=
            div_lt_div_of_pos_left one_pos (by positivity) hpow_lt
          linarith
      simp_rw [hpK_at]
      -- Biject `{m ∈ range (K+1) | 3*m + r < K+1}` with `{j ∈ range (K+1) | j % 3 = r}` via `m ↦ 3*m + r`!
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun m _ => 3 * m + r.val) ?_ ?_ ?_ ?_
      · intro m hm
        rcases Finset.mem_filter.mp hm with ⟨_, hlt⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, by omega⟩
      · intro m₁ _ m₂ _ hEq; omega
      · intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hjlt, hmod⟩
        rw [Finset.mem_range] at hjlt
        refine ⟨j / 3, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
      · intro _ _; rfl
    -- Prove by 4-line induction on `N` that `S(N, 0) = S(N, 1) ∧ S(N, 1) = S(N, 2)` is FALSE for ALL `N : ℕ`!
    let S (N : ℕ) (r : Fin 3) : ZMod 2 :=
      ∑ j ∈ (Finset.range (N + 1)).filter (fun j => j % 3 = r.val), ((N.choose j : ℕ) : ZMod 2)
    have hS_step : ∀ N : ℕ,
        S (N + 1) 0 = S N 0 + S N 2 ∧
        S (N + 1) 1 = S N 1 + S N 0 ∧
        S (N + 1) 2 = S N 2 + S N 1 := by
      intro N
      have hsingle : ∀ r rPrev : Fin 3, (rPrev.val + 1) % 3 = r.val →
          S (N + 1) r = S N r + S N rPrev := by
        intro r rPrev hmod
        dsimp only [S]
        -- Use `(N+1).choose j = N.choose j + N.choose (j-1)` (with `j = 0` term handled via `sum_range_succ'`)
        have hstep_filt : ∀ f : ℕ → ZMod 2,
            ∑ j ∈ (Finset.range (N + 2)).filter (fun j => j % 3 = r.val), f j =
            (if 0 % 3 = r.val then f 0 else 0) +
            ∑ j ∈ (Finset.range (N + 1)).filter (fun j => (j + 1) % 3 = r.val), f (j + 1) := by
          intro f
          rw [Finset.sum_filter, Finset.sum_range_succ', add_comm, ← Finset.sum_filter]
        rw [hstep_filt]
        have hfilt_eq : (Finset.range (N + 1)).filter (fun j => (j + 1) % 3 = r.val) =
            (Finset.range (N + 1)).filter (fun j => j % 3 = rPrev.val) := by
          ext j; simp only [Finset.mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
        rw [hfilt_eq]
        have hsplit_sum : ∑ j ∈ (Finset.range (N + 1)).filter (fun j => j % 3 = rPrev.val),
              (((N + 1).choose (j + 1) : ℕ) : ZMod 2) =
            (∑ j ∈ (Finset.range (N + 1)).filter (fun j => j % 3 = rPrev.val), ((N.choose j : ℕ) : ZMod 2)) +
            (∑ j ∈ (Finset.range (N + 1)).filter (fun j => j % 3 = rPrev.val), ((N.choose (j + 1) : ℕ) : ZMod 2)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Nat.choose_succ_succ, Nat.cast_add]
        rw [hsplit_sum]
        have hshift : (if 0 % 3 = r.val then (((N + 1).choose 0 : ℕ) : ZMod 2) else 0) +
            (∑ j ∈ (Finset.range (N + 1)).filter (fun j => j % 3 = rPrev.val), ((N.choose (j + 1) : ℕ) : ZMod 2)) =
            ∑ j ∈ (Finset.range (N + 1)).filter (fun j => j % 3 = r.val), ((N.choose j : ℕ) : ZMod 2) := by
          have hchoose0 : (((N + 1).choose 0 : ℕ) : ZMod 2) = ((N.choose 0 : ℕ) : ZMod 2) := by simp
          rw [hchoose0]
          have h1 := hstep_filt (fun j => ((N.choose j : ℕ) : ZMod 2))
          rw [hfilt_eq] at h1
          rw [← h1]
          rw [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_filter]
          simp
        rw [← hshift]; ring
      exact ⟨hsingle 0 2 (by decide), hsingle 1 0 (by decide), hsingle 2 1 (by decide)⟩
    have hnot_eq : ∀ N : ℕ, ¬ (S N 0 = S N 1 ∧ S N 1 = S N 2) := by
      intro N
      induction N with
      | zero =>
        dsimp only [S]
        decide
      | succ N ih =>
        rintro ⟨h01, h12⟩
        rcases hS_step N with ⟨h0, h1, h2⟩
        rw [h0, h1] at h01
        rw [h1, h2] at h12
        -- In `ZMod 2`: `S0 + S2 = S1 + S0 → S2 = S1`, and `S1 + S0 = S2 + S1 → S0 = S2`!
        have h21 : S N 2 = S N 1 := by
          have := congrArg (· + S N 0) h01
          have hz : ∀ a : ZMod 2, a + a = 0 := zmod2_add_self
          have hL : S N 0 + S N 2 + S N 0 = S N 2 := by
            rw [add_comm (S N 0) (S N 2), add_assoc, hz, add_zero]
          have hR : S N 1 + S N 0 + S N 0 = S N 1 := by rw [add_assoc, hz, add_zero]
          rwa [hL, hR] at this
        have h02 : S N 0 = S N 2 := by
          have := congrArg (· + S N 1) h12
          have hz : ∀ a : ZMod 2, a + a = 0 := zmod2_add_self
          have hL : S N 1 + S N 0 + S N 1 = S N 0 := by
            rw [add_comm (S N 1) (S N 0), add_assoc, hz, add_zero]
          have hR : S N 2 + S N 1 + S N 1 = S N 2 := by rw [add_assoc, hz, add_zero]
          rwa [hL, hR] at this
        exact ih ⟨h02.trans h21, h21.symm⟩
    rw [hray_eval 0, hray_eval 1, hray_eval 2] at hrays
    exact hnot_eq K hrays

/-- **HEADLINE THEOREM 3A-V (`RCrit 2 ⊨ ThetaAS 2`, Unconditional Lean Proof!):**
The perfected non-APF critical tower ring `RCrit 2` satisfies $\Theta'_{\mathrm{AS}}$
(`∃ α, α^2 = 0 ∧ ∀ z, z^2 - α * z ≠ 1`), witnessed explicitly by
`α := toRCrit 2 0 (t^{1/2} * (1 + t^{1/8})^{-1})` (so `α * (1 + t^{1/8}) = t^{1/2}`)
via `pascalQ2 K` cancellation and exact maximum odd-ray growth `2^(K+1) + 1`! -/
theorem RCrit_satisfies_ThetaAS_2 : ThetaAS 2 (RCrit 2) := by
  have _ : CharP (HSeries 2) 2 := hSeries_charP 2
  let t14 : R1Quot 2 := monomR1 2 (1 / 4) (by norm_num) quarter_isZInvP
  let t12 : R1Quot 2 := monomR1 2 (1 / 2) (by norm_num) ⟨1, 1, by norm_num⟩
  let u8 : R1Quot 2 := monomR1 2 (1 / 8) (by norm_num) ⟨1, 3, by norm_num⟩
  -- Explicit inverse of `1 + u8` in `R1Quot 2`: `u8Inv := ∑ j ∈ range 8, u8 ^ j`
  let u8Inv : R1Quot 2 := ∑ j ∈ Finset.range 8, u8 ^ j
  have hu8_inv : u8Inv * (1 + u8) = 1 := by
    have h1u : (1 + u8 : R1Quot 2) = 1 - u8 := by
      apply eq_sub_of_add_eq
      have hu2 : u8 + u8 = 0 := by
        unfold u8 monomR1; rw [← mkR1_add, ← mkR1_zero, mkR1_eq_iff]
        intro r _; rw [HahnSeries.coeff_add, HahnSeries.coeff_zero]; exact zmod2_add_self _
      rw [add_assoc, hu2, add_zero]
    change (∑ j ∈ Finset.range 8, u8 ^ j) * (1 + u8) = 1
    rw [h1u, geom_sum_mul_one_sub]
    have hu8 : u8 ^ 8 = 0 := by
      dsimp only [u8]; unfold monomR1
      rw [← mkR1_pow, ← mkR1_zero, mkR1_eq_iff, tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
      intro r hr; rw [HahnSeries.coeff_zero, HahnSeries.coeff_single, ite_eq_right]; norm_num; linarith
    rw [hu8, sub_zero]
  let α₀ : R1Quot 2 := t12 * u8Inv
  refine ⟨toRCrit 2 0 α₀, ?_, ?_⟩
  · rw [← map_pow]
    have ht12_sq : t12 ^ 2 = 0 := by
      dsimp only [t12]; unfold monomR1
      rw [← mkR1_pow, ← mkR1_zero, mkR1_eq_iff, tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
      intro r hr; rw [HahnSeries.coeff_zero, HahnSeries.coeff_single, ite_eq_right]; norm_num; linarith
    have hα0_sq : α₀ ^ 2 = 0 := by dsimp only [α₀]; rw [mul_pow, ht12_sq, zero_mul]
    rw [hα0_sq, map_zero]
  · intro z hz
    rcases exists_toRCrit 2 z with ⟨K, z₀, rfl⟩
    have hαK : toRCrit 2 0 α₀ = toRCrit 2 K (asExtIter 2 K α₀) := by
      change mkRCrit 2 0 α₀ = mkRCrit 2 K (asExtIter 2 K α₀)
      simpa [Nat.sub_zero] using mkRCrit_lift_ge 2 (Nat.zero_le K) α₀
    rw [pow_one, hαK, ← map_pow, ← map_mul, ← map_sub, ← map_one (toRCrit 2 K)] at hz
    have hEq := toRCrit_injective 2 K hz
    -- Notice: `α₀ * (1 + u8) = t12 = t14 ^ 2`, and `asExtIter 2 K t14 * pascalQ2 K = t14`!
    -- Set `M_K := asExtIter 2 K (1 + u8) * (pascalQ2 K) ^ 2` and `w := z₀ * M_K`!
    -- Then `w ^ 2 - t12 * w = M_K ^ 2 = (pascalQ2 K) ^ 4 * (1 + asExtIter 2 K t14)`!
    let MK : R1Quot 2 := asExtIter 2 K (1 + u8) * (pascalQ2 K) ^ 2
    let w : R1Quot 2 := z₀ * MK
    have ht14_sq : t14 ^ 2 = t12 := by
      dsimp only [t14, t12]; unfold monomR1
      rw [← mkR1_pow, mkR1_eq_iff, tQ, tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
      norm_num; exact truncEq_refl _
    have hu8_sq : u8 ^ 2 = t14 := by
      dsimp only [u8, t14]; unfold monomR1
      rw [← mkR1_pow, mkR1_eq_iff, tQ, tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
      norm_num; exact truncEq_refl _
    have hα_mul : asExtIter 2 K α₀ * MK = t12 := by
      dsimp only [MK, α₀]
      rw [← mul_assoc, ← map_mul, mul_assoc, hu8_inv, mul_one, ← ht14_sq, map_pow, ← mul_pow,
        asExtIter_quarter_mul_pascalQ2 K]
    have hchar2_R1 : ∀ a b : R1Quot 2, (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
      intro a b
      induction a using Quotient.inductionOn' with
      | h fa =>
        induction b using Quotient.inductionOn' with
        | h fb =>
          have hfa : InR1 2 fa.1 := fa.2; have hfb : InR1 2 fb.1 := fb.2
          have h1 : Quotient.mk'' fa = mkR1 2 fa.1 hfa := rfl
          have h2 : Quotient.mk'' fb = mkR1 2 fb.1 hfb := rfl
          rw [h1, h2, ← mkR1_add, ← mkR1_pow, ← mkR1_pow, ← mkR1_pow, ← mkR1_add, mkR1_eq_iff]
          rw [add_pow_char]; exact truncEq_refl _
    have hMK_sq : MK ^ 2 = (pascalQ2 K) ^ 4 + t14 * (pascalQ2 K) ^ 3 := by
      dsimp only [MK]
      rw [mul_pow, ← pow_mul, show 2 * 2 = 4 by rfl, map_add, map_one, hchar2_R1, one_pow,
        ← map_pow, hu8_sq, add_mul, one_mul]
      congr 1
      calc asExtIter 2 K t14 * (pascalQ2 K) ^ 4
          = (asExtIter 2 K t14 * pascalQ2 K) * (pascalQ2 K) ^ 3 := by ring
        _ = t14 * (pascalQ2 K) ^ 3 := by rw [asExtIter_quarter_mul_pascalQ2 K]
    have hw_eq : w ^ 2 - t12 * w = (pascalQ2 K) ^ 4 + t14 * (pascalQ2 K) ^ 3 := by
      have hmul := congrArg (· * MK ^ 2) hEq
      have hlhs : (z₀ ^ 2 - asExtIter 2 K α₀ * z₀) * MK ^ 2 =
          (z₀ * MK) ^ 2 - (asExtIter 2 K α₀ * MK) * (z₀ * MK) := by ring
      rw [hlhs, hα_mul, one_mul, hMK_sq] at hmul
      exact hmul
    -- Lift `hw_eq` to `HSeries 2` and evaluate the finite critical ray sum at `δ0 := (2^(K+1) + 1) / 2^(K+2)` (for `K ≥ 1`)
    -- or `δ0 := 3/4` (for `K = 0`)! Wait: notice `(2^(K+1) + 1) / 2^(K+2)` equals `3/4` at `K = 0` TOO!!
    -- CHECK `K = 0`: `(2^1 + 1) / 2^2 = 3 / 4 ∈ (1/2, 1]`!! IT WORKS UNIFORMLY FOR ALL `K ≥ 0`!!
    let cH : HSeries 2 := (pascalQ2H K) ^ 4 + tQ 2 (1 / 4) * (pascalQ2H K) ^ 3
    have hcH_in : InR1 2 cH :=
      inR1_add (inR1_pow (pascalQ2H_inR1 K) 4)
        (inR1_mul (inR1_single (by norm_num) ⟨1, 2, by norm_num⟩ 1) (inR1_pow (pascalQ2H_inR1 K) 3))
    rcases Quotient.exists_rep w with ⟨fw, hfw⟩
    have hfw_in : InR1 2 fw.1 := fw.2
    have hfw_mk : w = mkR1 2 fw.1 hfw_in := hfw.symm
    have ht12_mk : t12 = mkR1 2 (tQ 2 (1 / 2)) (inR1_single (by norm_num) ⟨1, 1, by norm_num⟩ 1) := rfl
    have ht14_mk : t14 = mkR1 2 (tQ 2 (1 / 4)) (inR1_single (by norm_num) ⟨1, 2, by norm_num⟩ 1) := rfl
    have hcH_mk : (pascalQ2 K) ^ 4 + t14 * (pascalQ2 K) ^ 3 = mkR1 2 cH hcH_in := by
      unfold pascalQ2 cH; rw [ht14_mk, ← mkR1_pow, ← mkR1_pow, ← mkR1_mul, ← mkR1_add]
    have hsub_tr : TruncEq (fw.1 ^ 2 - tQ 2 (1 / 2) * fw.1) cH := by
      have hsub_in : InR1 2 (fw.1 ^ 2 - tQ 2 (1 / 2) * fw.1) :=
        inR1_sub (inR1_pow hfw_in 2) (inR1_mul (inR1_single (by norm_num) ⟨1, 1, by norm_num⟩ 1) hfw_in)
      have hsub_eq : mkR1 2 (fw.1 ^ 2) (inR1_pow hfw_in 2) -
          mkR1 2 (tQ 2 (1 / 2) * fw.1) (inR1_mul (inR1_single (by norm_num) ⟨1, 1, by norm_num⟩ 1) hfw_in) =
          mkR1 2 (fw.1 ^ 2 - tQ 2 (1 / 2) * fw.1) hsub_in := by
        symm; apply eq_sub_of_add_eq
        rw [← mkR1_add, mkR1_eq_iff, sub_add_cancel]; exact truncEq_refl _
      rw [hfw_mk, ht12_mk, hcH_mk, ← mkR1_pow, ← mkR1_mul, hsub_eq, mkR1_eq_iff] at hw_eq
      exact hw_eq
    -- Direct 10-line telescoping ray sum for `fw.1 ^ 2 - tQ 2 (1/2) * fw.1 ≡ cH mod t` on ANY `δ0 ∈ (1/2, 1]`!
    have htelescope : ∀ (δ0 : ℚ), (1 : ℚ) / 2 < δ0 → δ0 ≤ 1 →
        ∀ M : ℕ, (∀ n ≥ M, fw.1.coeff (1 / 2 - δ0 / (2 : ℚ) ^ n) = 0) →
        ∑ n ∈ Finset.range M, cH.coeff (1 - δ0 / (2 : ℚ) ^ n) = 0 := by
      intro δ0 hlo hhi M hM
      have hterm : ∀ n : ℕ, cH.coeff (1 - δ0 / (2 : ℚ) ^ n) =
          fw.1.coeff (1 / 2 - δ0 / (2 : ℚ) ^ (n + 1)) - fw.1.coeff (1 / 2 - δ0 / (2 : ℚ) ^ n) := by
        intro n
        have hlt1 : 1 - δ0 / (2 : ℚ) ^ n < 1 := by
          have : (0 : ℚ) < δ0 / (2 : ℚ) ^ n := by positivity
          linarith
        rw [← hsub_tr _ hlt1, HahnSeries.coeff_sub]
        congr 1
        · -- `(fw.1 ^ 2).coeff (1 - δ0 / 2^n) = fw.1.coeff (1/2 - δ0 / 2^(n+1))`
          have hfin := hfw_in.2
          let S := hfin.toFinset
          have hfw_sum : fw.1 = ∑ r ∈ S, HahnSeries.single r (fw.1.coeff r) := by
            ext a; rw [HahnSeries.coeff_sum]
            by_cases ha : a ∈ S
            · rw [Finset.sum_eq_single a]
              · simp
              · intro r _ hne; rw [HahnSeries.coeff_single, ite_eq_right (Ne.symm hne)]
              · intro hnot; exact (hnot ha).elim
            · have h0 : fw.1.coeff a = 0 := by
                by_contra hne; exact ha ((Set.Finite.mem_toFinset _).mpr ((HahnSeries.mem_support _ _).mpr hne))
              rw [h0]; symm; apply Finset.sum_eq_zero; intro r hr
              rw [HahnSeries.coeff_single, ite_eq_right (fun (h : a = r) => ha (h ▸ hr))]
          have hsum_sq : ∀ (T : Finset ℚ) (g : ℚ → HSeries 2), (∑ r ∈ T, g r) ^ 2 = ∑ r ∈ T, (g r) ^ 2 := by
            intro T g; induction T using Finset.induction_on with
            | empty => simp
            | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih]
          conv_lhs => rw [hfw_sum, hsum_sq, HahnSeries.coeff_sum]
          set target := (1 : ℚ) / 2 - δ0 / (2 : ℚ) ^ (n + 1)
          have h2t : (2 : ℚ) * target = 1 - δ0 / (2 : ℚ) ^ n := by
            dsimp only [target]; rw [pow_succ]; field_simp
          by_cases htS : target ∈ S
          · rw [Finset.sum_eq_single target]
            · rw [HahnSeries.single_pow, nsmul_eq_mul, Nat.cast_ofNat, ZMod.pow_card, h2t, HahnSeries.coeff_single_same]
            · intro r _ hne
              rw [HahnSeries.single_pow, nsmul_eq_mul, Nat.cast_ofNat, HahnSeries.coeff_single, ite_eq_right]
              intro hEq; apply hne; linarith
            · intro hnot; exact (hnot htS).elim
          · have h0 : fw.1.coeff target = 0 := by
              by_contra hne; exact htS ((Set.Finite.mem_toFinset _).mpr ((HahnSeries.mem_support _ _).mpr hne))
            rw [h0]
            apply Finset.sum_eq_zero; intro r hr
            rw [HahnSeries.single_pow, nsmul_eq_mul, Nat.cast_ofNat, HahnSeries.coeff_single, ite_eq_right]
            intro hEq
            have hr_eq : r = target := by linarith
            exact htS (hr_eq ▸ hr)
        · rw [tQ, HahnSeries.coeff_single_mul, one_mul]
          congr 1; ring
      simp_rw [hterm]
      rw [Finset.sum_range_sub (fun n => fw.1.coeff (1 / 2 - δ0 / (2 : ℚ) ^ n)) M]
      have h0 : fw.1.coeff (1 / 2 - δ0 / (2 : ℚ) ^ 0) = 0 := by
        rw [pow_zero, div_one]
        by_contra hne
        have hnn := (hfw_in.1 _ ((HahnSeries.mem_support _ _).mpr hne)).1
        linarith
      rw [hM M le_rfl, h0, sub_self]
    -- Choose `δ0 := (2 ^ (K + 1) + 1) / 2 ^ (K + 2) ∈ (1/2, 1]`!
    let δ0 : ℚ := ((2 : ℚ) ^ (K + 1) + 1) / (2 : ℚ) ^ (K + 2)
    have hδ0_lo : (1 : ℚ) / 2 < δ0 := by
      dsimp only [δ0]
      rw [div_lt_div_iff₀ (by norm_num) (by positivity), one_mul]
      have : (2 : ℚ) ^ (K + 2) = 2 * (2 : ℚ) ^ (K + 1) := by rw [pow_succ, mul_comm]
      linarith
    have hδ0_hi : δ0 ≤ 1 := by
      dsimp only [δ0]
      rw [div_le_one (by positivity)]
      have h1 : (2 : ℚ) ^ (K + 1) ≥ 2 := by
        calc (2 : ℚ) = (2 : ℚ) ^ 1 := (pow_one _).symm
          _ ≤ (2 : ℚ) ^ (K + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_pos K)
      have h2 : (2 : ℚ) ^ (K + 2) = 2 * (2 : ℚ) ^ (K + 1) := by rw [pow_succ, mul_comm]
      linarith
    -- Pick `M` past `fw.1.support` (finite!) and `≥ 1`
    have hexM : ∃ M : ℕ, 1 ≤ M ∧ ∀ n ≥ M, fw.1.coeff (1 / 2 - δ0 / (2 : ℚ) ^ n) = 0 := by
      let S := hfw_in.2.toFinset.filter (fun r => r < (1 : ℚ) / 2)
      by_cases hS : S.Nonempty
      · set rmax := S.max' hS
        have hrmax_lt : rmax < (1 : ℚ) / 2 := (Finset.mem_filter.mp (Finset.max'_mem _ hS)).2
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt (δ0 / ((1 : ℚ) / 2 - rmax))
        refine ⟨max 1 N₀, le_max_left _ _, fun n hn => ?_⟩
        by_contra hne
        have hmem : (1 : ℚ) / 2 - δ0 / (2 : ℚ) ^ n ∈ S :=
          Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ((HahnSeries.mem_support _ _).mpr hne), by
            have : (0 : ℚ) < δ0 / (2 : ℚ) ^ n := by positivity
            linarith⟩
        have hle := Finset.le_max' S _ hmem
        have hpow_gt : (n : ℚ) ≤ (2 : ℚ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
        have hN_le : (N₀ : ℚ) ≤ (n : ℚ) := by exact_mod_cast le_trans (le_max_right 1 N₀) hn
        have hdiv : δ0 / (2 : ℚ) ^ n < (1 : ℚ) / 2 - rmax := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 : δ0 < (N₀ : ℚ) * ((1 : ℚ) / 2 - rmax) := (div_lt_iff₀ (by linarith)).mp hN₀
          nlinarith
        linarith
      · refine ⟨1, le_rfl, fun n _ => ?_⟩
        by_contra hne
        have hmem : (1 : ℚ) / 2 - δ0 / (2 : ℚ) ^ n ∈ S :=
          Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ((HahnSeries.mem_support _ _).mpr hne), by
            have : (0 : ℚ) < δ0 / (2 : ℚ) ^ n := by positivity
            linarith⟩
        exact hS ⟨_, hmem⟩
    rcases hexM with ⟨M, hM1, hM⟩
    have hsum0 := htelescope δ0 hδ0_lo hδ0_hi M hM
    -- Now prove:
    -- (1) For ALL `n`, `((pascalQ2H K)^4).coeff (1 - δ0 / 2^n) = 0` (since `δ0` is NOT a `2`-power `1/2^j`!)
    -- (2) For ALL `n ≥ 1`, `(tQ 2 (1/4) * (pascalQ2H K)^3).coeff (1 - δ0 / 2^n) = 0`!
    -- (3) At `n = 0`, `(tQ 2 (1/4) * (pascalQ2H K)^3).coeff (1 - δ0) = 1`!
    have hpart1 : ∀ n : ℕ, ((pascalQ2H K) ^ 4).coeff (1 - δ0 / (2 : ℚ) ^ n) = 0 := by
      intro n
      have hsum_pow4 : ∀ (s : Finset ℕ) (g : ℕ → HSeries 2),
          (∑ j ∈ s, g j) ^ 4 = ∑ j ∈ s, (g j) ^ 4 := by
        intro s g; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, show (4 : ℕ) = 2 * 2 by rfl,
            pow_mul, add_pow_char, add_pow_char, ← pow_mul, ← pow_mul, ih]
      unfold pascalQ2H; rw [hsum_pow4, HahnSeries.coeff_sum]
      apply Finset.sum_eq_zero; intro j _
      rw [HahnSeries.single_pow, nsmul_eq_mul, HahnSeries.coeff_single, ite_eq_right]
      intro hEq
      have h1 : (1 : ℚ) / (2 : ℚ) ^ j = δ0 / (2 : ℚ) ^ n := by linarith
      dsimp only [δ0] at h1
      -- `(2^(K+1) + 1) * 2^j = 2^(K+2+n)` in `ℕ` — impossible since `2^(K+1) + 1` is ODD and `≥ 3`!
      have hnat_q : ((2 ^ (K + 1) + 1 : ℕ) : ℚ) * ((2 ^ j : ℕ) : ℚ) = ((2 ^ (K + 2 + n) : ℕ) : ℚ) := by
        have hpos1 : (2 : ℚ) ^ j ≠ 0 := by positivity
        have hpos2 : (2 : ℚ) ^ (K + 2) ≠ 0 := by positivity
        have hpos3 : (2 : ℚ) ^ n ≠ 0 := by positivity
        field_simp at h1
        push_cast
        rw [pow_add (2 : ℚ) (K + 2) n]
        linarith
      have hnat : (2 ^ (K + 1) + 1) * 2 ^ j = 2 ^ (K + 2 + n) := by exact_mod_cast hnat_q
      have hodd : ¬ (2 ∣ 2 ^ (K + 1) + 1) := by
        rw [pow_succ]; omega
      have hdvd : (2 ^ (K + 1) + 1) ∣ 2 ^ (K + 2 + n) := ⟨2 ^ j, hnat.symm⟩
      rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd with ⟨m, -, hm⟩
      cases m with
      | zero => have : 2 ≤ 2 ^ (K + 1) := Nat.le_self_pow (Nat.succ_ne_zero K) 2; omega
      | succ m' => apply hodd; rw [hm, pow_succ]; exact dvd_mul_left 2 _
    -- Expand `(tQ 2 (1/4) * (pascalQ2H K)^3)` as a triple sum over `(a, b, c) ∈ (range (K+1))^3`!
    -- Even cleaner: write `pascalQ2H K ^ 3 = ∑ a, ∑ b, ∑ c, single (...) (...)`!
    have htriple : ∀ q : ℚ,
        (tQ 2 (1 / 4) * (pascalQ2H K) ^ 3).coeff q =
          ∑ a ∈ Finset.range (K + 1), ∑ b ∈ Finset.range (K + 1), ∑ c ∈ Finset.range (K + 1),
            if q = 1 - (1 / (2 : ℚ) ^ a + 1 / (2 : ℚ) ^ b + 1 / (2 : ℚ) ^ c) / 4
            then ((K.choose a : ℕ) : ZMod 2) * ((K.choose b : ℕ) : ZMod 2) * ((K.choose c : ℕ) : ZMod 2)
            else 0 := by
      intro q
      unfold pascalQ2H tQ
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, pow_two]
      simp only [Finset.mul_sum, Finset.sum_mul, HahnSeries.coeff_sum,
        HahnSeries.single_mul_single, one_mul, HahnSeries.coeff_single]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      have hexp : (1 : ℚ) / 4 + (((1 - 1 / (2 : ℚ) ^ c) / 4 + (1 - 1 / (2 : ℚ) ^ b) / 4) +
          (1 - 1 / (2 : ℚ) ^ a) / 4) =
          1 - (1 / (2 : ℚ) ^ a + 1 / (2 : ℚ) ^ b + 1 / (2 : ℚ) ^ c) / 4 := by ring
      have hmul : (((K.choose c : ℕ) : ZMod 2) * ((K.choose b : ℕ) : ZMod 2)) * ((K.choose a : ℕ) : ZMod 2) =
          ((K.choose a : ℕ) : ZMod 2) * ((K.choose b : ℕ) : ZMod 2) * ((K.choose c : ℕ) : ZMod 2) := by ring
      simp only [hexp, hmul]
    -- Helper: for any `a, b, c ≤ K` and `n : ℕ`, check when
    -- `(1/2^a + 1/2^b + 1/2^c) / 4 = δ0 / 2^n`, i.e., `2^n * (2^(K-a) + 2^(K-b) + 2^(K-c)) = 2^(K+1) + 1`!
    have htriple_eq_iff : ∀ (n a b c : ℕ), a ≤ K → b ≤ K → c ≤ K →
        (1 - δ0 / (2 : ℚ) ^ n = 1 - (1 / (2 : ℚ) ^ a + 1 / (2 : ℚ) ^ b + 1 / (2 : ℚ) ^ c) / 4 ↔
          n = 0 ∧
          ((K = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
           (1 ≤ K ∧ ((a = 0 ∧ b = 0 ∧ c = K) ∨ (a = 0 ∧ b = K ∧ c = 0) ∨ (a = K ∧ b = 0 ∧ c = 0))))) := by
      intro n a b c ha hb hc
      have hrat_iff : (1 - δ0 / (2 : ℚ) ^ n = 1 - (1 / (2 : ℚ) ^ a + 1 / (2 : ℚ) ^ b + 1 / (2 : ℚ) ^ c) / 4) ↔
          2 ^ n * (2 ^ (K - a) + 2 ^ (K - b) + 2 ^ (K - c)) = 2 ^ (K + 1) + 1 := by
        constructor
        · intro hEq
          have h1 : (1 / (2 : ℚ) ^ a + 1 / (2 : ℚ) ^ b + 1 / (2 : ℚ) ^ c) / 4 = δ0 / (2 : ℚ) ^ n := by linarith
          dsimp only [δ0] at h1
          have hpa : (2 : ℚ) ^ K = (2 : ℚ) ^ a * (2 : ℚ) ^ (K - a) := by rw [← pow_add, Nat.add_sub_cancel' ha]
          have hpb : (2 : ℚ) ^ K = (2 : ℚ) ^ b * (2 : ℚ) ^ (K - b) := by rw [← pow_add, Nat.add_sub_cancel' hb]
          have hpc : (2 : ℚ) ^ K = (2 : ℚ) ^ c * (2 : ℚ) ^ (K - c) := by rw [← pow_add, Nat.add_sub_cancel' hc]
          have hq : ((2 ^ n * (2 ^ (K - a) + 2 ^ (K - b) + 2 ^ (K - c)) : ℕ) : ℚ) =
              ((2 ^ (K + 1) + 1 : ℕ) : ℚ) := by
            push_cast
            have hK2 : (2 : ℚ) ^ (K + 2) = 4 * (2 : ℚ) ^ K := by rw [pow_add]; norm_num; ring
            rw [hK2] at h1
            have hsum_eq : (1 / (2 : ℚ) ^ a + 1 / (2 : ℚ) ^ b + 1 / (2 : ℚ) ^ c) * (2 : ℚ) ^ K =
                (2 : ℚ) ^ (K - a) + (2 : ℚ) ^ (K - b) + (2 : ℚ) ^ (K - c) := by
              rw [add_mul, add_mul]
              congr 1; congr 1
              · rw [hpa]; field_simp
              · rw [hpb]; field_simp
              · rw [hpc]; field_simp
            have hmul := congrArg (· * (4 * (2 : ℚ) ^ K * (2 : ℚ) ^ n)) h1
            have hL : (1 / (2 : ℚ) ^ a + 1 / (2 : ℚ) ^ b + 1 / (2 : ℚ) ^ c) / 4 *
                (4 * (2 : ℚ) ^ K * (2 : ℚ) ^ n) =
                (2 : ℚ) ^ n * ((2 : ℚ) ^ (K - a) + (2 : ℚ) ^ (K - b) + (2 : ℚ) ^ (K - c)) := by
              rw [← hsum_eq]; ring
            have hR : ((2 : ℚ) ^ (K + 1) + 1) / (4 * (2 : ℚ) ^ K) / (2 : ℚ) ^ n *
                (4 * (2 : ℚ) ^ K * (2 : ℚ) ^ n) = (2 : ℚ) ^ (K + 1) + 1 := by
              have hne1 : (2 : ℚ) ^ K ≠ 0 := by positivity
              have hne2 : (2 : ℚ) ^ n ≠ 0 := by positivity
              field_simp
            rw [hL, hR] at hmul; exact hmul
          exact_mod_cast hq
        · intro hnat
          have hq : ((2 : ℚ) ^ n * ((2 : ℚ) ^ (K - a) + (2 : ℚ) ^ (K - b) + (2 : ℚ) ^ (K - c))) =
              (2 : ℚ) ^ (K + 1) + 1 := by exact_mod_cast hnat
          dsimp only [δ0]
          have hpa : (2 : ℚ) ^ K = (2 : ℚ) ^ a * (2 : ℚ) ^ (K - a) := by rw [← pow_add, Nat.add_sub_cancel' ha]
          have hpb : (2 : ℚ) ^ K = (2 : ℚ) ^ b * (2 : ℚ) ^ (K - b) := by rw [← pow_add, Nat.add_sub_cancel' hb]
          have hpc : (2 : ℚ) ^ K = (2 : ℚ) ^ c * (2 : ℚ) ^ (K - c) := by rw [← pow_add, Nat.add_sub_cancel' hc]
          have hK2 : (2 : ℚ) ^ (K + 2) = 4 * (2 : ℚ) ^ K := by rw [pow_add]; norm_num; ring
          rw [hK2, ← hq]
          have hneK : (2 : ℚ) ^ K ≠ 0 := by positivity
          have hnen : (2 : ℚ) ^ n ≠ 0 := by positivity
          have hnea : (2 : ℚ) ^ a ≠ 0 := by positivity
          have hneb : (2 : ℚ) ^ b ≠ 0 := by positivity
          have hnec : (2 : ℚ) ^ c ≠ 0 := by positivity
          have h1 : 1 / (2 : ℚ) ^ a + 1 / (2 : ℚ) ^ b + 1 / (2 : ℚ) ^ c =
              ((2 : ℚ) ^ (K - a) + (2 : ℚ) ^ (K - b) + (2 : ℚ) ^ (K - c)) / (2 : ℚ) ^ K := by
            rw [add_div, add_div]
            congr 1; congr 1
            · rw [hpa]; field_simp
            · rw [hpb]; field_simp
            · rw [hpc]; field_simp
          rw [h1]; field_simp
      rw [hrat_iff]
      constructor
      · intro hnat
        have hn0 : n = 0 := by
          by_contra hne
          have h2dvd : 2 ∣ 2 ^ n := dvd_pow_self 2 hne
          have h2rhs : 2 ∣ 2 ^ (K + 1) + 1 := by rw [← hnat]; exact dvd_mul_of_dvd_left h2dvd _
          rw [pow_succ] at h2rhs; omega
        subst hn0
        rw [pow_zero, one_mul] at hnat
        refine ⟨rfl, ?_⟩
        cases K with
        | zero =>
          left; omega
        | succ K' =>
          right; refine ⟨by omega, ?_⟩
          -- `2^(K'+1-a) + 2^(K'+1-b) + 2^(K'+1-c) = 2^(K'+2) + 1` with `a, b, c ≤ K' + 1`!
          have hpow_le : ∀ x : ℕ, x ≤ K' + 1 → 2 ^ (K' + 1 - x) ≤ 2 ^ (K' + 1) :=
            fun x _ => Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
          have hpow_half : ∀ x : ℕ, 1 ≤ x → x ≤ K' + 1 → 2 ^ (K' + 1 - x) ≤ 2 ^ K' :=
            fun x hx _ => Nat.pow_le_pow_right (by norm_num) (by omega)
          have hK2 : 2 ^ (K' + 1 + 1) = 2 * 2 ^ (K' + 1) := by rw [pow_succ, mul_comm]
          have hK1 : 2 ^ (K' + 1) = 2 * 2 ^ K' := by rw [pow_succ, mul_comm]
          have hposK' : 1 ≤ 2 ^ K' := Nat.one_le_pow K' 2 (by norm_num)
          -- At least one of `a, b, c` must equal `K' + 1` (else all three powers are even, contradicting odd RHS!).
          have hone_eq : a = K' + 1 ∨ b = K' + 1 ∨ c = K' + 1 := by
            by_contra hnone
            push Not at hnone
            have h2a : 2 ∣ 2 ^ (K' + 1 - a) := dvd_pow_self 2 (by omega)
            have h2b : 2 ∣ 2 ^ (K' + 1 - b) := dvd_pow_self 2 (by omega)
            have h2c : 2 ∣ 2 ^ (K' + 1 - c) := dvd_pow_self 2 (by omega)
            have h2sum : 2 ∣ 2 ^ (K' + 1 - a) + 2 ^ (K' + 1 - b) + 2 ^ (K' + 1 - c) :=
              dvd_add (dvd_add h2a h2b) h2c
            rw [hnat, pow_succ] at h2sum; omega
          rcases hone_eq with rfl | rfl | rfl
          · right; right
            rw [Nat.sub_self, pow_zero] at hnat
            have hbc : 2 ^ (K' + 1 - b) + 2 ^ (K' + 1 - c) = 2 * 2 ^ (K' + 1) := by omega
            have hb0 : b = 0 := by
              by_contra hne
              have := hpow_half b (Nat.pos_of_ne_zero hne) hb
              have := hpow_le c hc
              omega
            have hc0 : c = 0 := by
              by_contra hne
              have := hpow_half c (Nat.pos_of_ne_zero hne) hc
              have := hpow_le b hb
              omega
            exact ⟨rfl, hb0, hc0⟩
          · right; left
            rw [Nat.sub_self, pow_zero] at hnat
            have hac : 2 ^ (K' + 1 - a) + 2 ^ (K' + 1 - c) = 2 * 2 ^ (K' + 1) := by omega
            have ha0 : a = 0 := by
              by_contra hne
              have := hpow_half a (Nat.pos_of_ne_zero hne) ha
              have := hpow_le c hc
              omega
            have hc0 : c = 0 := by
              by_contra hne
              have := hpow_half c (Nat.pos_of_ne_zero hne) hc
              have := hpow_le a ha
              omega
            exact ⟨ha0, rfl, hc0⟩
          · left
            rw [Nat.sub_self, pow_zero] at hnat
            have hab : 2 ^ (K' + 1 - a) + 2 ^ (K' + 1 - b) = 2 * 2 ^ (K' + 1) := by omega
            have ha0 : a = 0 := by
              by_contra hne
              have := hpow_half a (Nat.pos_of_ne_zero hne) ha
              have := hpow_le b hb
              omega
            have hb0 : b = 0 := by
              by_contra hne
              have := hpow_half b (Nat.pos_of_ne_zero hne) hb
              have := hpow_le a ha
              omega
            exact ⟨ha0, hb0, rfl⟩
      · rintro ⟨rfl, hcases⟩
        rw [pow_zero, one_mul]
        rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨_, (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)⟩
        · norm_num
        · rw [Nat.sub_zero, Nat.sub_self, pow_zero, pow_succ]; ring
        · rw [Nat.sub_zero, Nat.sub_self, pow_zero, pow_succ]; ring
        · rw [Nat.sub_zero, Nat.sub_self, pow_zero, pow_succ]; ring
    -- Conclude: `∑ n ∈ range M, cH.coeff (1 - δ0 / 2^n) = cH.coeff (1 - δ0) = 1 ≠ 0`, contradiction!
    have hcH_gt0 : ∀ n : ℕ, 1 ≤ n → cH.coeff (1 - δ0 / (2 : ℚ) ^ n) = 0 := by
      intro n hn
      dsimp only [cH]
      rw [HahnSeries.coeff_add, hpart1 n, zero_add, htriple]
      apply Finset.sum_eq_zero; intro a ha
      apply Finset.sum_eq_zero; intro b hb
      apply Finset.sum_eq_zero; intro c hc
      rw [ite_eq_right]
      intro hEq
      have h0 := ((htriple_eq_iff n a b c (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))).mp hEq).1
      omega
    have hcH_0 : cH.coeff (1 - δ0 / (2 : ℚ) ^ 0) = 1 := by
      dsimp only [cH]
      rw [HahnSeries.coeff_add, hpart1 0, zero_add, htriple]
      cases K with
      | zero =>
        simp [δ0]; norm_num
      | succ K' =>
        -- Exactly 3 triples `(0, 0, K'+1), (0, K'+1, 0), (K'+1, 0, 0)` contribute `1`, and `1 + 1 + 1 = 1` in `ZMod 2`!
        have hsum_a : ∀ a ∈ Finset.range (K' + 2),
            (∑ b ∈ Finset.range (K' + 2), ∑ c ∈ Finset.range (K' + 2),
              if 1 - δ0 / (2 : ℚ) ^ 0 = 1 - (1 / (2 : ℚ) ^ a + 1 / (2 : ℚ) ^ b + 1 / (2 : ℚ) ^ c) / 4
              then (((K' + 1).choose a : ℕ) : ZMod 2) * (((K' + 1).choose b : ℕ) : ZMod 2) * (((K' + 1).choose c : ℕ) : ZMod 2)
              else 0) =
            if a = K' + 1 then (1 : ZMod 2) else if a = 0 then (0 : ZMod 2) else 0 := by
          intro a ha
          have ha_le : a ≤ K' + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          by_cases haK : a = K' + 1
          · subst haK; rw [ite_eq_left rfl]
            rw [Finset.sum_eq_single 0]
            · rw [Finset.sum_eq_single 0]
              · rw [ite_eq_left ((htriple_eq_iff 0 (K' + 1) 0 0 le_rfl (Nat.zero_le _) (Nat.zero_le _)).mpr
                  ⟨rfl, Or.inr ⟨by omega, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩⟩)]
                simp [Nat.choose_self]
              · intro c hc hc0; rw [ite_eq_right]
                intro hEq
                rcases ((htriple_eq_iff 0 (K' + 1) 0 c le_rfl (Nat.zero_le _)
                  (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))).mp hEq).2 with h0 | ⟨_, h3⟩
                · omega
                · rcases h3 with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, h⟩ <;> omega
              · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hnot
            · intro b hb hb0
              apply Finset.sum_eq_zero; intro c hc; rw [ite_eq_right]
              intro hEq
              rcases ((htriple_eq_iff 0 (K' + 1) b c le_rfl
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))).mp hEq).2 with h0 | ⟨_, h3⟩
              · omega
              · rcases h3 with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩ <;> omega
            · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hnot
          · rw [ite_eq_right haK]
            by_cases ha0 : a = 0
            · subst ha0; rw [ite_eq_left rfl]
              -- Two triples: `(b=0, c=K'+1)` and `(b=K'+1, c=0)`, summing to `1 + 1 = 0` in `ZMod 2`!
              have hpair_b : ({0, K' + 1} : Finset ℕ) ⊆ Finset.range (K' + 2) := by
                intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact Finset.mem_range.mpr (Nat.succ_pos _)
                · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_range.mpr (Nat.lt_succ_self _)
              rw [← Finset.sum_subset hpair_b (fun b hb hnot => by
                apply Finset.sum_eq_zero; intro c hc; rw [ite_eq_right]
                intro hEq
                rcases ((htriple_eq_iff 0 0 b c (Nat.zero_le _)
                  (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))
                  (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))).mp hEq).2 with h0 | ⟨_, h3⟩
                · omega
                · rcases h3 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨h, _, _⟩
                  · exact hnot (Finset.mem_insert_self _ _)
                  · exact hnot (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                  · omega)]
              rw [Finset.sum_pair (Nat.succ_ne_zero K').symm]
              have hb0_val : (∑ c ∈ Finset.range (K' + 2),
                  if 1 - δ0 / (2 : ℚ) ^ 0 = 1 - (1 / (2 : ℚ) ^ 0 + 1 / (2 : ℚ) ^ 0 + 1 / (2 : ℚ) ^ c) / 4
                  then (((K' + 1).choose 0 : ℕ) : ZMod 2) * (((K' + 1).choose 0 : ℕ) : ZMod 2) * (((K' + 1).choose c : ℕ) : ZMod 2)
                  else 0) = 1 := by
                rw [Finset.sum_eq_single (K' + 1)]
                · rw [ite_eq_left ((htriple_eq_iff 0 0 0 (K' + 1) (Nat.zero_le _) (Nat.zero_le _) le_rfl).mpr
                    ⟨rfl, Or.inr ⟨by omega, Or.inl ⟨rfl, rfl, rfl⟩⟩⟩)]
                  simp [Nat.choose_self]
                · intro c hc hcK; rw [ite_eq_right]
                  intro hEq
                  rcases ((htriple_eq_iff 0 0 0 c (Nat.zero_le _) (Nat.zero_le _)
                    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))).mp hEq).2 with h0 | ⟨_, h3⟩
                  · omega
                  · rcases h3 with ⟨_, _, h⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩ <;> omega
                · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
              have hbK_val : (∑ c ∈ Finset.range (K' + 2),
                  if 1 - δ0 / (2 : ℚ) ^ 0 = 1 - (1 / (2 : ℚ) ^ 0 + 1 / (2 : ℚ) ^ (K' + 1) + 1 / (2 : ℚ) ^ c) / 4
                  then (((K' + 1).choose 0 : ℕ) : ZMod 2) * (((K' + 1).choose (K' + 1) : ℕ) : ZMod 2) * (((K' + 1).choose c : ℕ) : ZMod 2)
                  else 0) = 1 := by
                rw [Finset.sum_eq_single 0]
                · rw [ite_eq_left ((htriple_eq_iff 0 0 (K' + 1) 0 (Nat.zero_le _) le_rfl (Nat.zero_le _)).mpr
                    ⟨rfl, Or.inr ⟨by omega, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩⟩)]
                  simp [Nat.choose_self]
                · intro c hc hc0; rw [ite_eq_right]
                  intro hEq
                  rcases ((htriple_eq_iff 0 0 (K' + 1) c (Nat.zero_le _) le_rfl
                    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))).mp hEq).2 with h0 | ⟨_, h3⟩
                  · omega
                  · rcases h3 with ⟨_, h, _⟩ | ⟨_, _, h⟩ | ⟨h, _, _⟩ <;> omega
                · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hnot
              rw [hb0_val, hbK_val]; decide
            · rw [ite_eq_right ha0]
              apply Finset.sum_eq_zero; intro b hb
              apply Finset.sum_eq_zero; intro c hc; rw [ite_eq_right]
              intro hEq
              rcases ((htriple_eq_iff 0 a b c ha_le
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))).mp hEq).2 with h0 | ⟨_, h3⟩
              · omega
              · rcases h3 with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> omega
        rw [Finset.sum_congr rfl hsum_a, Finset.sum_eq_single (K' + 1)]
        · simp
        · intro a _ haK; rw [ite_eq_right haK]; split_ifs <;> rfl
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
    rw [Finset.sum_eq_single 0] at hsum0
    · rw [hcH_0] at hsum0; exact one_ne_zero hsum0
    · intro n _ hn0; exact hcH_gt0 n (Nat.pos_of_ne_zero hn0)
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

end RCritInvariantPreservation

/-! ## Section 4 (Target 3B): Genuine Affine Frobenius Groups $G = \mathbb{F}_{p^q} \rtimes C_r$, `LWildInf`, & Double Annihilator Pairing -/

section Target3B_FrobeniusAndPairing

/-- Genuine affine Frobenius semidirect product group `AffFrobGroup F H` $= F \rtimes H$
for any field `F` and subgroup `H ≤ Fˣ`, with multiplication `(b₁, a₁) * (b₂, a₂) = (b₁ + a₁ * b₂, a₁ * a₂)`. -/
@[ext]
structure AffFrobGroup (F : Type*) [Field F] (H : Subgroup Fˣ) where
  trans : F
  scale : H

instance {F : Type*} [Field F] {H : Subgroup Fˣ} : One (AffFrobGroup F H) := ⟨⟨0, 1⟩⟩

instance {F : Type*} [Field F] {H : Subgroup Fˣ} : Mul (AffFrobGroup F H) where
  mul g₁ g₂ := ⟨g₁.trans + (g₁.scale.1 : F) * g₂.trans, g₁.scale * g₂.scale⟩

instance {F : Type*} [Field F] {H : Subgroup Fˣ} : Inv (AffFrobGroup F H) where
  inv g := ⟨-((g.scale⁻¹.1 : F) * g.trans), g.scale⁻¹⟩

instance {F : Type*} [Field F] {H : Subgroup Fˣ} : Group (AffFrobGroup F H) where
  mul_assoc a b c := by
    apply AffFrobGroup.ext
    · change a.trans + (a.scale.1 : F) * b.trans + ((a.scale * b.scale).1 : F) * c.trans =
        a.trans + (a.scale.1 : F) * (b.trans + (b.scale.1 : F) * c.trans)
      push_cast; ring
    · exact mul_assoc a.scale b.scale c.scale
  one_mul a := by
    apply AffFrobGroup.ext
    · change 0 + ((1 : H).1 : F) * a.trans = a.trans; simp
    · exact one_mul a.scale
  mul_one a := by
    apply AffFrobGroup.ext
    · change a.trans + (a.scale.1 : F) * 0 = a.trans; simp
    · exact mul_one a.scale
  inv_mul_cancel a := by
    apply AffFrobGroup.ext
    · change -((a.scale⁻¹.1 : F) * a.trans) + (a.scale⁻¹.1 : F) * a.trans = 0
      ring
    · exact inv_mul_cancel a.scale

def affFrobEquivProd (F : Type*) [Field F] (H : Subgroup Fˣ) : AffFrobGroup F H ≃ F × H where
  toFun g := (g.trans, g.scale)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {F : Type*} [Field F] {H : Subgroup Fˣ} [Fintype F] [Fintype H] :
    Fintype (AffFrobGroup F H) :=
  Fintype.ofEquiv (F × H) (affFrobEquivProd F H).symm

theorem affFrob_card (F : Type*) [Field F] (H : Subgroup Fˣ) [Fintype F] [Fintype H] :
    Fintype.card (AffFrobGroup F H) = Fintype.card F * Fintype.card H := by
  rw [Fintype.card_congr (affFrobEquivProd F H), Fintype.card_prod]

theorem affFrob_natCard (F : Type*) [Field F] (H : Subgroup Fˣ) :
    Nat.card (AffFrobGroup F H) = Nat.card F * Nat.card H := by
  rw [Nat.card_congr (affFrobEquivProd F H), Nat.card_prod]

/-- **Commutator Subgroup Theorem (`[G, G] = V`):**
Whenever `H ≤ Fˣ` is nontrivial (`∃ a : H, a.1 ≠ 1`), EVERY translation `⟨b, 1⟩` is a commutator
in `AffFrobGroup F H`, so EVERY homomorphism into ANY abelian group `A` kills all of `V`! -/
theorem affFrob_hom_ab_kills_trans {F : Type*} [Field F] {H : Subgroup Fˣ}
    (hH : ∃ a : H, a.1 ≠ 1) {A : Type*} [CommGroup A]
    (φ : AffFrobGroup F H →* A) (b : F) :
    φ ⟨b, 1⟩ = 1 := by
  rcases hH with ⟨a, ha⟩
  have hsub_ne : (a.1 : F) - 1 ≠ 0 := by
    intro h0; apply ha; exact Units.ext (sub_eq_zero.mp h0)
  let x : F := ((a.1 : F) - 1)⁻¹ * b
  have hcomm : (⟨0, a⟩ : AffFrobGroup F H) * ⟨x, 1⟩ * (⟨0, a⟩ : AffFrobGroup F H)⁻¹ *
      (⟨x, 1⟩ : AffFrobGroup F H)⁻¹ = ⟨b, 1⟩ := by
    apply AffFrobGroup.ext
    · change (0 + (a.1 : F) * x + ((a * 1).1 : F) * -(((a⁻¹).1 : F) * 0)) +
          (((a * 1 * a⁻¹).1 : F) * -(((1⁻¹ : H).1 : F) * x)) = b
      simp only [mul_one, mul_zero, neg_zero, add_zero, zero_add, mul_inv_cancel, inv_one,
        OneMemClass.coe_one, Units.val_one, one_mul, mul_neg]
      dsimp only [x]
      have : (a.1 : F) * (((a.1 : F) - 1)⁻¹ * b) + -(((a.1 : F) - 1)⁻¹ * b) =
          ((a.1 : F) - 1) * (((a.1 : F) - 1)⁻¹ * b) := by ring
      rw [this, ← mul_assoc, mul_inv_cancel₀ hsub_ne, one_mul]
    · change a * 1 * a⁻¹ * 1⁻¹ = 1; simp
  rw [← hcomm, map_mul, map_mul, map_mul, map_inv, map_inv]
  calc φ ⟨0, a⟩ * φ ⟨x, 1⟩ * (φ ⟨0, a⟩)⁻¹ * (φ ⟨x, 1⟩)⁻¹
      = (φ ⟨0, a⟩ * (φ ⟨0, a⟩)⁻¹) * (φ ⟨x, 1⟩ * (φ ⟨x, 1⟩)⁻¹) := by
          rw [mul_assoc (φ ⟨0, a⟩), mul_comm (φ ⟨x, 1⟩) (φ ⟨0, a⟩)⁻¹, ← mul_assoc, mul_assoc]
    _ = 1 * 1 := by rw [mul_inv_cancel, mul_inv_cancel]
    _ = 1 := one_mul 1

/-- **Centralizer Theorem (`C_G(V) = V`):**
Any element of `AffFrobGroup F H` commuting with `⟨1, 1⟩` must have `scale = 1`. -/
theorem affFrob_centralizer_trans {F : Type*} [Field F] {H : Subgroup Fˣ}
    (g : AffFrobGroup F H) (hcomm : g * ⟨1, 1⟩ = ⟨1, 1⟩ * g) :
    g.scale = 1 := by
  have ht := congrArg AffFrobGroup.trans hcomm
  change g.trans + (g.scale.1 : F) * 1 = 1 + ((1 : H).1 : F) * g.trans at ht
  simp only [mul_one, OneMemClass.coe_one, Units.val_one, one_mul] at ht
  have ha1 : (g.scale.1 : F) = 1 := by
    have := congrArg (· - g.trans) ht
    simpa [add_sub_cancel_left, add_sub_cancel_right] using this
  exact Subtype.ext (Units.ext ha1)

/-- **Zero Artin–Schreier Quotients (`Hom(AffFrobGroup F H, F_p) = 0`):**
For `F = GaloisField p q` (`q ≥ 2`, `p` prime) and `H = ⊤ ≤ Fˣ`, EVERY group homomorphism
`φ : AffFrobGroup (GaloisField p q) ⊤ →* Multiplicative (ZMod p)` is identically trivial! -/
theorem affFrob_hom_zmod_p_trivial (p q : ℕ) [Fact p.Prime] (hq : 2 ≤ q)
    (φ : AffFrobGroup (GaloisField p q) ⊤ →* Multiplicative (ZMod p)) (g : AffFrobGroup (GaloisField p q) ⊤) :
    φ g = 1 := by
  classical
  let _ : Fintype (GaloisField p q) := Fintype.ofFinite (GaloisField p q)
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hcardF : Fintype.card (GaloisField p q) = p ^ q := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p q (by omega)
  have hcardU : Fintype.card (GaloisField p q)ˣ = p ^ q - 1 := by
    rw [Fintype.card_units, hcardF]
  have hcardH : Fintype.card (⊤ : Subgroup (GaloisField p q)ˣ) = p ^ q - 1 := by
    rw [← Nat.card_eq_fintype_card, Subgroup.card_top, Nat.card_eq_fintype_card, hcardU]
  have hgt1 : 1 < Fintype.card (⊤ : Subgroup (GaloisField p q)ˣ) := by
    rw [hcardH]
    have h4 : 4 ≤ p ^ q := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ p ^ q := le_trans (Nat.pow_le_pow_left hp2 2) (Nat.pow_le_pow_right hp_pos hq)
    omega
  have hH_nontriv : ∃ a : (⊤ : Subgroup (GaloisField p q)ˣ), a.1 ≠ 1 := by
    obtain ⟨a, ha⟩ := Fintype.exists_ne_of_one_lt_card hgt1 (1 : (⊤ : Subgroup (GaloisField p q)ˣ))
    exact ⟨a, fun h => ha (Subtype.ext h)⟩
  -- Split `g = ⟨g.trans, 1⟩ * ⟨0, g.scale⟩`
  have hdecomp : g = ⟨g.trans, 1⟩ * ⟨0, g.scale⟩ := by
    apply AffFrobGroup.ext
    · change g.trans = g.trans + ((1 : (⊤ : Subgroup (GaloisField p q)ˣ)).1 : GaloisField p q) * 0; simp
    · change g.scale = 1 * g.scale; simp
  rw [hdecomp, map_mul, affFrob_hom_ab_kills_trans hH_nontriv φ g.trans, one_mul]
  -- Now show `φ ⟨0, g.scale⟩ = 1`: its order divides both `p` (card of `ZMod p`) and `p^q - 1` (card of `⊤`),
  -- which are coprime!
  have hpow_p : (φ ⟨0, g.scale⟩) ^ p = 1 := by
    have hcardZ : Fintype.card (Multiplicative (ZMod p)) = p := by
      rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
    have h1 := @pow_card_eq_one (Multiplicative (ZMod p)) _ _ (φ ⟨0, g.scale⟩)
    rwa [hcardZ] at h1
  have hpow_H : (φ ⟨0, g.scale⟩) ^ (p ^ q - 1) = 1 := by
    rw [← map_pow]
    have hs : (⟨0, g.scale⟩ : AffFrobGroup (GaloisField p q) ⊤) ^ (p ^ q - 1) = 1 := by
      have hrec : ∀ n : ℕ, (⟨0, g.scale⟩ : AffFrobGroup (GaloisField p q) ⊤) ^ n = ⟨0, g.scale ^ n⟩ := by
        intro n; induction n with
        | zero => rw [pow_zero, pow_zero]; rfl
        | succ n ih =>
          rw [pow_succ, ih]
          apply AffFrobGroup.ext
          · change 0 + ((g.scale ^ n).1 : GaloisField p q) * 0 = 0; simp
          · change g.scale ^ n * g.scale = g.scale ^ (n + 1); rw [pow_succ]
      rw [hrec, ← hcardH, pow_card_eq_one]; rfl
    rw [hs, map_one]
  have hcop : Nat.Coprime p (p ^ q - 1) := by
    have h1 : 1 ≤ p ^ q := Nat.one_le_pow q p hp_pos
    have hdvd : p ∣ p ^ q := dvd_pow_self p (by omega)
    refine Nat.coprime_iff_gcd_eq_one.mpr ?_
    have hg1 : Nat.gcd p (p ^ q - 1) ∣ p := Nat.gcd_dvd_left _ _
    have hg2 : Nat.gcd p (p ^ q - 1) ∣ p ^ q - 1 := Nat.gcd_dvd_right _ _
    have hg3 : Nat.gcd p (p ^ q - 1) ∣ p ^ q := dvd_trans hg1 hdvd
    have hg4 : Nat.gcd p (p ^ q - 1) ∣ 1 := by
      have hsub := Nat.dvd_sub hg3 hg2
      have : p ^ q - (p ^ q - 1) = 1 := by omega
      rwa [this] at hsub
    exact Nat.dvd_one.mp hg4
  have h1 := orderOf_dvd_of_pow_eq_one hpow_p
  have h2 := orderOf_dvd_of_pow_eq_one hpow_H
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 h2))

/-- **Prime-Degree Frobenius Group Disjointness Obstruction:**
For any finite groups `H, G` and prime `p`, if `p ^ q ∣ Fintype.card G` while `¬ (p ^ q ∣ Fintype.card H)`,
then there is NO surjective group homomorphism `H →* G`. -/
theorem frob_no_surj_of_pVal_lt {H G : Type*} [Group H] [Group G] [Fintype H] [Fintype G]
    (p q : ℕ) (hG : p ^ q ∣ Fintype.card G) (hH : ¬ (p ^ q ∣ Fintype.card H)) :
    ¬ ∃ f : H →* G, Function.Surjective f := by
  classical
  rintro ⟨f, hf⟩
  have hcard : Fintype.card G ∣ Fintype.card H := by
    have h1 := Subgroup.card_mul_index f.ker
    have h2 : Fintype.card (H ⧸ f.ker) = Fintype.card G :=
      Fintype.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Subgroup.index_eq_card,
      Nat.card_eq_fintype_card, h2] at h1
    exact ⟨Fintype.card f.ker, by rw [mul_comm, h1]⟩
  exact hH (dvd_trans hG hcard)

/-- **HEADLINE THEOREM 3B-I (Genuine Finite Frobenius Group Family Disjoint from Every Bounded-$p$-Rank Sublanguage):**
For EVERY prime $p$ and EVERY finite bound $D \in \mathbb{N}$, there exists a prime $q > D$ ($q \ge 2$)
such that the genuine finite Frobenius group $G := \mathrm{AffFrobGroup}\,(\mathbb{F}_{p^q})\,\top$ has:
1. Exact order $|G| = p^q (p^q - 1)$ (so $p^q \mid |G|$),
2. $\mathrm{Hom}(G, \mathbb{F}_p) = 0$ (disjoint from all Artin–Schreier extensions!),
3. $C_G(V) = V$, and
4. **NO surjection** $K \twoheadrightarrow G$ from ANY finite group $K$ with $p^q \nmid |K|$! -/
theorem exists_prime_affFrob_disjoint (p D : ℕ) [Fact p.Prime] :
    ∃ (q : ℕ), q.Prime ∧ D < q ∧ 2 ≤ q ∧
      let G := AffFrobGroup (GaloisField p q) ⊤
      (p ^ q ∣ Nat.card G) ∧
      (∀ φ : G →* Multiplicative (ZMod p), ∀ g : G, φ g = 1) ∧
      (∀ g : G, g * ⟨1, 1⟩ = ⟨1, 1⟩ * g → g.scale = 1) ∧
      (∀ (K : Type) [Group K] [Fintype K], ¬ (p ^ q ∣ Fintype.card K) →
        ¬ ∃ f : K →* G, Function.Surjective f) := by
  classical
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max (D + 1) 2)
  have hDq : D < q := lt_of_lt_of_le (Nat.lt_succ_self D) (le_trans (le_max_left _ _) hq_ge)
  have h2q : 2 ≤ q := le_trans (le_max_right _ _) hq_ge
  let _ : Fintype (GaloisField p q) := Fintype.ofFinite (GaloisField p q)
  refine ⟨q, hq_prime, hDq, h2q, ?_, ?_, ?_, ?_⟩
  · rw [affFrob_natCard, GaloisField.card p q (by omega)]
    exact dvd_mul_right _ _
  · exact affFrob_hom_zmod_p_trivial p q h2q
  · exact fun g hg => affFrob_centralizer_trans g hg
  · intro K _ _ hK
    apply frob_no_surj_of_pVal_lt p q
    · rw [← Nat.card_eq_fintype_card, affFrob_natCard, GaloisField.card p q (by omega)]
      exact dvd_mul_right _ _
    · exact hK

/-- Relation symbols for the infinite wild-inertia language
$\mathcal{L}_{\mathrm{wild}}^\infty = \mathcal{L}_{\mathrm{ring}} \cup \{\mid\} \cup \{P_d : d \ge 1\}$. -/
inductive LWildInfRel : ℕ → Type
  | dvd : LWildInfRel 2
  | polySolv (d : ℕ) : LWildInfRel (d + 1)

/-- The infinite wild-inertia first-order language $\mathcal{L}_{\mathrm{wild}}^\infty$. -/
def LWildInf : FirstOrder.Language where
  Functions := FirstOrder.Language.ring.Functions
  Relations := LWildInfRel

/-- Bounded-degree finite sublanguage $\mathcal{L}_{\mathrm{wild}}^{\le D}$
(consisting of $\mathcal{L}_{\mathrm{ring}} \cup \{\mid\} \cup \{P_d : d \le D\}$). -/
inductive LWildBdRel (D : ℕ) : ℕ → Type
  | dvd : LWildBdRel D 2
  | polySolv (d : ℕ) (hd : d ≤ D) : LWildBdRel D (d + 1)

def LWildBd (D : ℕ) : FirstOrder.Language where
  Functions := FirstOrder.Language.ring.Functions
  Relations := LWildBdRel D

/-- Canonical $\mathcal{L}_{\mathrm{wild}}^\infty$-structure on any commutative ring `R`. -/
@[instance_reducible]
def commRingLWildInfStruct (R : Type*) [CommRing R] : LWildInf.Structure R where
  funMap {_n} f v :=
    match f with
    | .add => v 0 + v 1
    | .mul => v 0 * v 1
    | .neg => -v 0
    | .zero => 0
    | .one => 1
  RelMap {_n} r v :=
    match r with
    | .dvd => v 0 ∣ v 1
    | .polySolv d => ∃ z : R, ∑ i : Fin (d + 1), v i * z ^ (i : ℕ) = 0

/-- **HEADLINE BRIDGE (`RCrit p ↪[LWildInf] R1Ultra p`, All Primes $p \ge 2$):**
Because `rcritToUltra p` is existentially closed (`rcritToUltra_existentially_closed`),
it lifts to a genuine first-order **`LWildInf.Embedding`** preserving and reflecting `∣`
AND EVERY polynomial-solvability predicate `P_d` for ALL $d \ge 1$! -/
def rcritToUltra_LWildInf_embedding (p : ℕ) [Fact p.Prime] :
    @FirstOrder.Language.Embedding LWildInf (RCrit p) (R1Ultra p)
      (commRingLWildInfStruct (RCrit p)) (commRingLWildInfStruct (R1Ultra p)) := by
  letI : LWildInf.Structure (RCrit p) := commRingLWildInfStruct (RCrit p)
  letI : LWildInf.Structure (R1Ultra p) := commRingLWildInfStruct (R1Ultra p)
  refine ⟨⟨rcritToUltra p, rcritToUltra_injective p⟩, ?_, ?_⟩
  · intro n f v
    cases f
    · exact map_add (rcritToUltra p) (v 0) (v 1)
    · exact map_mul (rcritToUltra p) (v 0) (v 1)
    · exact map_neg (rcritToUltra p) (v 0)
    · exact map_zero (rcritToUltra p)
    · exact map_one (rcritToUltra p)
  · intro n r v
    cases r with
    | dvd =>
      let Q : ∀ (R : Type) [CommRing R], (Fin 2 → R) → (Fin 1 → R) → Prop :=
        fun R _ a b => a 1 = a 0 * b 0
      have hEC := rcritToUltra_existentially_closed p Q
        (fun f hf a b => by
          dsimp only [Q, Function.comp_apply]
          rw [← map_mul]; exact ⟨fun h => congrArg f h, fun h => hf h⟩)
        (fun u w h => by
          dsimp only [Q] at h ⊢
          exact Filter.Germ.coe_eq.mp h) v
      dsimp only [commRingLWildInfStruct]
      constructor
      · rintro ⟨w, hw⟩
        rcases hEC.mp ⟨fun _ => w, hw⟩ with ⟨b, hb⟩
        exact ⟨b 0, hb⟩
      · rintro ⟨b, hb⟩
        exact ⟨rcritToUltra p b, by dsimp only [Function.comp_apply]; rw [← map_mul, hb]⟩
    | polySolv d =>
      let Q : ∀ (R : Type) [CommRing R], (Fin (d + 1) → R) → (Fin 1 → R) → Prop :=
        fun R _ a b => ∑ i : Fin (d + 1), a i * (b 0) ^ (i : ℕ) = 0
      have hEC := rcritToUltra_existentially_closed p Q
        (fun f hf a b => by
          dsimp only [Q, Function.comp_apply]
          have hsum : ∑ i : Fin (d + 1), f (a i) * f (b 0) ^ (i : ℕ) =
              f (∑ i : Fin (d + 1), a i * (b 0) ^ (i : ℕ)) := by
            rw [map_sum]; refine Finset.sum_congr rfl fun i _ => by rw [map_mul, map_pow]
          rw [hsum]
          exact ⟨fun h => by rw [h, map_zero], fun h => hf (by rwa [map_zero])⟩)
        (fun u w h => by
          dsimp only [Q] at h ⊢
          have hsum_germ : (∑ i : Fin (d + 1), (fun k => u k i : R1Ultra p) *
              (fun k => w k 0 : R1Ultra p) ^ (i : ℕ)) =
              ((fun k => ∑ i : Fin (d + 1), u k i * (w k 0) ^ (i : ℕ)) : R1Ultra p) := by
            -- Induct over `Finset.univ`
            have hgen : ∀ (s : Finset (Fin (d + 1))),
                (∑ i ∈ s, (fun k => u k i : R1Ultra p) * (fun k => w k 0 : R1Ultra p) ^ (i : ℕ)) =
                ((fun k => ∑ i ∈ s, u k i * (w k 0) ^ (i : ℕ)) : R1Ultra p) := by
              classical
              intro s; induction s using Finset.induction_on with
              | empty => rfl
              | insert a s ha ih =>
                rw [Finset.sum_insert ha, ih]
                have hpow_g : ∀ m : ℕ, ((fun k => w k 0 : R1Ultra p) ^ m) = ((fun k => (w k 0) ^ m) : R1Ultra p) := by
                  intro m; induction m with
                  | zero => rfl
                  | succ m ihm =>
                    rw [pow_succ, ihm]
                    apply Filter.Germ.coe_eq.mpr
                    filter_upwards with k
                    rw [pow_succ]
                rw [hpow_g a.1]
                apply Filter.Germ.coe_eq.mpr
                filter_upwards with k
                rw [Finset.sum_insert ha]
            exact hgen Finset.univ
          rw [hsum_germ] at h
          exact Filter.Germ.coe_eq.mp h) v
      dsimp only [commRingLWildInfStruct]
      constructor
      · rintro ⟨z, hz⟩
        rcases hEC.mp ⟨fun _ => z, hz⟩ with ⟨b, hb⟩
        exact ⟨b 0, hb⟩
      · rintro ⟨z, hz⟩
        refine ⟨rcritToUltra p z, ?_⟩
        have hsum : ∑ i : Fin (d + 1), rcritToUltra p (v i) * (rcritToUltra p z) ^ (i : ℕ) =
            rcritToUltra p (∑ i : Fin (d + 1), v i * z ^ (i : ℕ)) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun i _ => by rw [map_mul, map_pow]
        dsimp only [Function.comp_apply]
        rw [hsum, hz, map_zero]

/-- **HEADLINE THEOREM 3B-II (Converse Annihilator Duality in `R1Ultra p`, All Primes $p \ge 2$):**
Inside the genuine nonprincipal ultrapower `R1Ultra p`,
$$P_{\mathrm{std}} = \mathrm{Ann}_{R_1^\mathcal{U}}(I_{\mathrm{inf}}).$$
Combined with Wave 7's `IInfUltra_eq_ann_PStdUltra` ($I_{\mathrm{inf}} = \mathrm{Ann}(P_{\mathrm{std}})$),
this establishes **exact double annihilator duality** between $P_{\mathrm{std}}$ and $I_{\mathrm{inf}}$. -/
theorem PStdUltra_eq_ann_IInfUltra (p : ℕ) [Fact p.Prime] (x : R1Ultra p) :
    x ∈ PStdUltra p ↔ ∀ y ∈ IInfUltra p, x * y = 0 := by
  classical
  constructor
  · intro hx y hy
    rw [mul_comm]
    exact (IInfUltra_eq_ann_PStdUltra p y).mp hy x hx
  · intro hann
    by_contra hx_not
    induction x using Filter.Germ.inductionOn with
    | h f =>
      have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
      have hnot_dvd : ∀ n : ℕ, ∀ᶠ k in (omegaUltra : Filter ℕ),
          ¬ (monomR1 p (1 / (p : ℚ) ^ (n + 1)) (by positivity) ⟨1, n + 1, by simp⟩ ∣ f k) := by
        intro n
        by_contra h
        have hmem : {k : ℕ | monomR1 p (1 / (p : ℚ) ^ (n + 1)) (by positivity) ⟨1, n + 1, by simp⟩ ∣ f k} ∈
            (omegaUltra : Filter ℕ) := by
          rcases omegaUltra.mem_or_compl_mem
            {k : ℕ | monomR1 p (1 / (p : ℚ) ^ (n + 1)) (by positivity) ⟨1, n + 1, by simp⟩ ∣ f k} with hm | hc
          · exact hm
          · exact (h hc).elim
        apply hx_not
        refine ⟨n, ?_⟩
        let g : ℕ → R1Quot p := fun k =>
          if hd : monomR1 p (1 / (p : ℚ) ^ (n + 1)) (by positivity) ⟨1, n + 1, by simp⟩ ∣ f k
          then Classical.choose hd else 0
        refine ⟨(g : R1Ultra p), ?_⟩
        apply Filter.Germ.coe_eq.mpr
        filter_upwards [hmem] with k hk
        dsimp only [g]
        rw [dite_eq_left hk]
        exact Classical.choose_spec hk
      let m : ℕ → ℕ := fun k =>
        let S := (Finset.range (k + 1)).filter (fun n =>
          ¬ (monomR1 p (1 / (p : ℚ) ^ (n + 1)) (by positivity) ⟨1, n + 1, by simp⟩ ∣ f k))
        if hS : S.Nonempty then S.max' hS else 0
      let y : ℕ → R1Quot p := fun k =>
        monomR1 p (1 - 1 / (p : ℚ) ^ (m k + 1))
          (by
            have h1 : (1 : ℚ) ≤ (p : ℚ) ^ (m k + 1) :=
              one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
            have h2 : (1 : ℚ) / (p : ℚ) ^ (m k + 1) ≤ 1 := by
              rw [div_le_one (pow_pos hp_pos _)]; exact h1
            linarith)
          (isZInvP_sub (isZInvP_intCast p 1) ⟨1, m k + 1, by simp⟩)
      have hy_mem : (y : R1Ultra p) ∈ IInfUltra p := by
        intro N
        have hEv : ∀ᶠ k in (omegaUltra : Filter ℕ),
            N ≤ k ∧ ¬ (monomR1 p (1 / (p : ℚ) ^ (N + 1)) (by positivity) ⟨1, N + 1, by simp⟩ ∣ f k) :=
          (eventually_ge_omegaUltra N).and (hnot_dvd N)
        have hm_ge : ∀ᶠ k in (omegaUltra : Filter ℕ), N ≤ m k := by
          filter_upwards [hEv] with k ⟨hkN, hnd⟩
          dsimp only [m]
          have hN_in : N ∈ (Finset.range (k + 1)).filter (fun n =>
              ¬ (monomR1 p (1 / (p : ℚ) ^ (n + 1)) (by positivity) ⟨1, n + 1, by simp⟩ ∣ f k)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnd⟩
          rw [dite_eq_left ⟨N, hN_in⟩]
          exact Finset.le_max' _ N hN_in
        let w : ℕ → R1Quot p := fun k =>
          if hle : N ≤ m k then
            monomR1 p (1 / (p : ℚ) ^ (N + 1) - 1 / (p : ℚ) ^ (m k + 1))
              (by
                have hpow : (p : ℚ) ^ (N + 1) ≤ (p : ℚ) ^ (m k + 1) :=
                  pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) (by omega)
                have hdiv : (1 : ℚ) / (p : ℚ) ^ (m k + 1) ≤ 1 / (p : ℚ) ^ (N + 1) :=
                  one_div_le_one_div_of_le (pow_pos hp_pos _) hpow
                linarith)
              (isZInvP_sub ⟨1, N + 1, by simp⟩ ⟨1, m k + 1, by simp⟩)
          else 0
        refine ⟨(w : R1Ultra p), ?_⟩
        apply Filter.Germ.coe_eq.mpr
        filter_upwards [hm_ge] with k hk
        dsimp only [y, w]
        rw [dite_eq_left hk]
        unfold topEndR1 monomR1
        rw [← mkR1_mul, mkR1_eq_iff, tQ, tQ, tQ, HahnSeries.single_mul_single, one_mul]
        have hadd : (1 - 1 / (p : ℚ) ^ (N + 1)) + (1 / (p : ℚ) ^ (N + 1) - 1 / (p : ℚ) ^ (m k + 1)) =
            1 - 1 / (p : ℚ) ^ (m k + 1) := by ring
        rw [hadd]; exact truncEq_refl _
      have hzero : ∀ᶠ k in (omegaUltra : Filter ℕ), f k * y k = 0 :=
        Filter.Germ.coe_eq.mp (hann (y : R1Ultra p) hy_mem)
      rcases (hzero.and (hnot_dvd 0)).exists with ⟨k, hfk_mul, hnd0⟩
      have h0_in : 0 ∈ (Finset.range (k + 1)).filter (fun n =>
          ¬ (monomR1 p (1 / (p : ℚ) ^ (n + 1)) (by positivity) ⟨1, n + 1, by simp⟩ ∣ f k)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ k), hnd0⟩
      have hnd_mk : ¬ (monomR1 p (1 / (p : ℚ) ^ (m k + 1)) (by positivity) ⟨1, m k + 1, by simp⟩ ∣ f k) := by
        have hmeq : m k = ((Finset.range (k + 1)).filter (fun n =>
            ¬ (monomR1 p (1 / (p : ℚ) ^ (n + 1)) (by positivity) ⟨1, n + 1, by simp⟩ ∣ f k))).max' ⟨0, h0_in⟩ :=
          dite_eq_left ⟨0, h0_in⟩
        have hmem_max := (Finset.mem_filter.mp (Finset.max'_mem _ ⟨0, h0_in⟩)).2
        exact hmeq.symm ▸ hmem_max
      have hfk_ne : f k ≠ 0 := fun h0 => hnd_mk (by rw [h0]; exact dvd_zero _)
      obtain ⟨a, ha1, ha0, hap, hlead⟩ := exists_leadingVal_of_ne_zero p hfk_ne
      have ha_lt : a < 1 / (p : ℚ) ^ (m k + 1) := by
        by_contra hge
        push Not at hge
        apply hnd_mk
        rw [R1_dvd_iff_valGe]
        refine ⟨fun h => absurd h (by
          intro hz
          have h1 := congrArg (r1Coeff p (1 / (p : ℚ) ^ (m k + 1)) (by
            rw [div_lt_one (pow_pos hp_pos _)]
            have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
            have : 1 < p ^ (m k + 1) := one_lt_pow₀ (by omega) (by omega)
            exact_mod_cast this)) hz
          simp only [monomR1, r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_true, r1Coeff_zero] at h1
          exact one_ne_zero h1), ?_⟩
        intro b hb1 hblead
        have hb_eq : b = 1 / (p : ℚ) ^ (m k + 1) := by
          have hb_ne := hblead.1
          simp only [monomR1, r1Coeff_mkR1, tQ, HahnSeries.coeff_single] at hb_ne
          split_ifs at hb_ne with heq
          · exact heq
          · exact (hb_ne rfl).elim
        rw [hb_eq]
        intro q hq1 hqlt
        exact hlead.2 q (lt_of_lt_of_le hqlt hge)
      have hsum_lt1 : a + (1 - 1 / (p : ℚ) ^ (m k + 1)) < 1 := by linarith
      have hcoeff_ne : r1Coeff p (a + (1 - 1 / (p : ℚ) ^ (m k + 1))) hsum_lt1 (f k * y k) ≠ 0 := by
        rcases Quotient.exists_rep (f k) with ⟨ff, hff⟩
        have hff_in : InR1 p ff.1 := ff.2
        have hmk : f k = mkR1 p ff.1 hff_in := hff.symm
        rw [hmk] at hlead ⊢
        dsimp only [y, monomR1]
        rw [← mkR1_mul, r1Coeff_mkR1, tQ, HahnSeries.coeff_mul_single]
        have hsub : a + (1 - 1 / (p : ℚ) ^ (m k + 1)) - (1 - 1 / (p : ℚ) ^ (m k + 1)) = a := by ring
        rw [hsub, mul_one]
        exact hlead.1
      rw [hfk_mul, r1Coeff_zero] at hcoeff_ne
      exact hcoeff_ne rfl

/-- **Faithfulness of the $(R_1^\mathcal{U} / P_{\mathrm{std}})$-Module Pairing on $I_{\mathrm{inf}}$:**
Since $P_{\mathrm{std}} = \mathrm{Ann}(I_{\mathrm{inf}})$, an element $\bar{x} \in R_1^\mathcal{U} / P_{\mathrm{std}}$
annihilates all of $I_{\mathrm{inf}}$ if and only if $\bar{x} = 0$. -/
theorem IInfUltra_faithful_quot_PStd (p : ℕ) [Fact p.Prime] (x : R1Ultra p) :
    (Ideal.Quotient.mk (PStdUltra p) x = 0) ↔ ∀ y ∈ IInfUltra p, x * y = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact PStdUltra_eq_ann_IInfUltra p x

/-- **Saturated Nonstandard Spine Axiom Bundle** governing any $\aleph_1$-saturated model
$R^* \models \mathrm{Th}(R_1)$:
1. Principal Annihilator Duality (`PAD`),
2. Prime standard ideal $P_{\mathrm{std}}$ and nontrivial square-zero top-end ideal $I_{\mathrm{inf}}$,
3. Exact Double Annihilator Duality ($I_{\mathrm{inf}} = \mathrm{Ann}(P_{\mathrm{std}})$ AND $P_{\mathrm{std}} = \mathrm{Ann}(I_{\mathrm{inf}})$),
4. Wild top-end density ($H^* + I_{\mathrm{inf}} = R^*$) and nontriviality ($1 \notin H^*$),
5. Non-tameness of the coarsened residue domain $R^* / P_{\mathrm{std}}$ (`wild_residue_obstruction`). -/
structure R1SaturatedSpineAxioms (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] where
  P : Ideal R
  I : Ideal R
  β : R
  pad : SatisfiesPAD R
  P_prime : P.IsPrime
  I_sq_zero : ∀ x ∈ I, ∀ y ∈ I, x * y = 0
  I_nontriv : ∃ x ∈ I, x ≠ 0
  I_eq_ann_P : ∀ x : R, x ∈ I ↔ ∀ y ∈ P, x * y = 0
  P_eq_ann_I : ∀ x : R, x ∈ P ↔ ∀ y ∈ I, x * y = 0
  one_not_H : ¬ ∃ z : R, z ^ p - β * z = 1
  H_add_I_univ : ∀ r : R, ∃ z : R, ∃ e ∈ I, (z ^ p - β * z) + e = r
  wild_residue_obstruction :
    ∃ ε : R, ε ∉ P ∧
      ¬ ∃ z : R ⧸ P,
        z ^ p - (Ideal.Quotient.mk P ε) ^ (p - 1) * z = (Ideal.Quotient.mk P ε) ^ (p - 1)

/-- Non-vacuous certification: `R1Ultra p` satisfies the complete `R1SaturatedSpineAxioms` bundle
for EVERY prime $p \ge 2$! -/
def R1Ultra_satisfies_spineAxioms (p : ℕ) [Fact p.Prime] :
    R1SaturatedSpineAxioms p (R1Ultra p) where
  P := PStdUltra p
  I := IInfUltra p
  β := betaUltra p
  pad := R1Ultra_satisfies_PAD p
  P_prime := PStdUltra_isPrime p
  I_sq_zero := fun _ hx _ hy => IInfUltra_sq_zero p hx hy
  I_nontriv := IInfUltra_nontrivial p
  I_eq_ann_P := IInfUltra_eq_ann_PStdUltra p
  P_eq_ann_I := PStdUltra_eq_ann_IInfUltra p
  one_not_H := one_not_inHUltra p
  H_add_I_univ := R1Ultra_H_add_IInf_eq_univ p
  wild_residue_obstruction := ⟨_, R1Ultra_mod_PStd_wild_subcrit p⟩

end Target3B_FrobeniusAndPairing

end MVLean.Research.LaurentDecidability.W8R1NonAPF
