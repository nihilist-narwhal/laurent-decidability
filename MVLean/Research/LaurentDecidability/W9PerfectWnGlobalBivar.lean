import MVLean.Research.LaurentDecidability.W8PerfectRationalWn

/-!
# Wave 9 (Pod 4 — `w9-perf-wn-global-bivar`): Global 1-Variable All-Length $W_n$ Rational Classification, Universal Tropical & Hensel-Smooth $W_n$ Engines, & General 2-Variable Curve Classifications Over Perfect `L`

This module completes Frontier B (Targets 4A & 4B) over perfect rank-1 characteristic-$p$ ($p \ge 2$)
valued fields $(L, v)$:

1. **Section 1 — All-Length $W_n$ Polynomial Reduction, $L$-to-$E$ Collapse Lift, & Laurent Reduced-Ball Peeling:**
   - `exists_polyWnReduce`: Canonical Artin–Schreier–Witt reduction on `Wn p n (Polynomial L)`.
   - `rat1_collapsed_L_imp_collapsed_E_Wn`: All-length $W_n$ ($n \ge 0$) lift of pole-free ball collapse from $L$ to $E$.
   - `mvLaurent_collapsed_R_in_ball`: Standalone `i₀`-peeling lemma forcing every coordinate of the canonical reduced Laurent Witt vector $R$ into `mvLaurentBallSubring`.

2. **Section 2 — Global 1-Variable General Rational All-Length $W_n$ Classification (Target 4A — 100% Closed!):**
   - `rat1_annulus_collapsed_offset_Wn`: Open-annulus constant-offset theorem for ALL Witt lengths $n \ge 1$ via the `M = max(M₁, M₂)` constant-cancellation principle.
   - `rat1_vertex_sphere_collapsed_Wn`: Vertex-sphere Gauss-residue rigidity for ALL Witt lengths $n \ge 1$ via uniform rational Witt approximation + inductive `V`-shift layer peeling (works for both finite and infinite residue fields!).
   - `rat1_general_global_finite_union_cosets_Wn`, `rat1_general_full_domain_finite_union_cosets_Wn`,
     `rat1_split_global_finite_union_cosets_Wn`, `rat1_poly_frac_global_finite_union_cosets_Wn`,
     `rat1_poly_frac_ball_annulus_finite_union_cosets_Wn`: Complete global 1-variable rational $W_n$ finite-union-of-affine-$\mathbb{Z}/p^n\mathbb{Z}$-cosets classification (ALL $n \ge 1$, ALL $p \ge 2$, split & non-split denominators).

3. **Section 3 — Universal Multivariable Tropical Monomial-Dominance & Hensel-Transversal Smooth Curve Ball $W_n$ Engines (Target 4B Foundations):**
   - `mvRat_tropical_monomial_dom_finite_union_cosets_Wn` & `mvRat_tropical_complement_finite_union_cosets_Wn`
   - `rat2_hensel_smooth_ball_finite_union_cosets_Wn` (via simplified Newton iteration + `M = max(M₁, M₂)`)

4. **Section 4 — Sweeping Global 2-Variable Fixed-Denominator Rational $W_n$ Classifications & Sharp Perfect/Imperfect Contrast:**
   - Arbitrary polynomial-graph curves $Y - P(X)$, wild inseparable power lines $a Y^{p^k} + b X^{p^k} + c$,
     arbitrary $r$-line central hyperplane arrangements $\prod_{j=1}^r (a_j X + b_j Y)$,
     general 3-line triangle arrangements $X Y (X + Y - 1)$, singular cuspidal cubic $Y^2 - X^3$,
     singular nodal cubic $Y^2 - X^3 - X^2$, smooth good-reduction elliptic curves $Y^2 - X^3 - a X - b$
     (odd $p$) and $Y^2 + Y - X^3 - a X - b$ ($p = 2$) — ALL for ALL Witt lengths $n \ge 1$!
   - `rat2_bad_red_elliptic_perfection_surjective_W1`: Global surjectivity of $(S/\pi^2, S^p / (S^p(U^p-U) - \pi^{-2}S^{p+1} + 1))$ over perfect $(L, v)$ for all $p \ge 2$ (contrasted with its imperfect failure).
-/

noncomputable section

namespace MVLean.Research.LaurentDecidability.W9PerfectWnGlobalBivar

open MVLean.Research.LaurentDecidability.CoupledAS
open MVLean.Research.LaurentDecidability.BoundedASOverR1
open MVLean.Research.LaurentDecidability.HeisenbergPerfectR1
open MVLean.Research.LaurentDecidability.NonlinearHeisenbergL
open MVLean.Research.LaurentDecidability.PerfectWittAllLength
open MVLean.Research.LaurentDecidability.PosHeisLII
open MVLean.Research.LaurentDecidability.W7PerfectGlobal
open MVLean.Research.LaurentDecidability.W8PerfectRationalWn
open Polynomial Finset

/-! ## Section 1: All-Length $W_n$ Polynomial Reduction, $L$-to-$E$ Collapse Lift, & Laurent Reduced-Ball Peeling -/

section WnPolyReductionAndLift

variable {L E : Type*} [Field L] [Field E] [Algebra L E]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (vE : Valuation E (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p] [CharP E p]

lemma addVal_algebraMap_ext (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x) (z : L) :
    addVal vE (algebraMap L E z) = addVal v z := by
  by_cases hz : z = 0
  · subst hz; simp [addVal]
  · have hiz : algebraMap L E z ≠ 0 := fun h => hz ((algebraMap L E).injective (by simpa using h))
    unfold addVal; simp only [hiz, hz, ↓reduceDIte]
    congr 2
    have h1 : ∀ (a b : WithZero (Multiplicative ℝ)) (ha : a ≠ 0) (hb : b ≠ 0),
        a = b → WithZero.unzero ha = WithZero.unzero hb := by rintro a b ha hb rfl; rfl
    exact h1 _ _ _ _ (hv_ext z)

lemma hasValGe_algebraMap_ext (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x) (z : L) (M : ℝ) :
    HasValGe vE (algebraMap L E z) M ↔ HasValGe v z M := by
  unfold HasValGe
  rw [addVal_algebraMap_ext v vE hv_ext z, map_eq_zero_iff (algebraMap L E) (algebraMap L E).injective]

lemma hasValGt_algebraMap_ext (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x) (z : L) (M : ℝ) :
    HasValGt vE (algebraMap L E z) M ↔ HasValGt v z M := by
  unfold HasValGt
  rw [addVal_algebraMap_ext v vE hv_ext z, map_eq_zero_iff (algebraMap L E) (algebraMap L E).injective]

/-- Base-change of a rational Witt vector from `Localization.Away G` to `Localization.Away (G.map ι)`. -/
def locWnMapExt {n : ℕ} {G : Polynomial L} (W : Wn p n (Localization.Away G)) :
    Wn p n (Localization.Away (G.map (algebraMap L E))) :=
  wnMap p n (locMapExt (E := E)) W

/-- Evaluation of a rational Witt vector over `E` at a pole-free point `y ∈ E`. -/
def locWnEvalE {n : ℕ} {G : Polynomial L} (y : E) (hy : (G.map (algebraMap L E)).eval y ≠ 0)
    (W : Wn p n (Localization.Away (G.map (algebraMap L E)))) : Wn p n E :=
  wnMap p n (locEvalHomE (E := E) y hy) W

omit [CharP L p] [CharP E p] in
lemma coeff_locWnMapExt {n : ℕ} {G : Polynomial L} (W : Wn p n (Localization.Away G)) (i : Fin n) :
    (locWnMapExt (E := E) p W).coeff i = locMapExt (E := E) (W.coeff i) :=
  coeff_wnMap p n (locMapExt (E := E)) W i

omit [CharP L p] [CharP E p] in
lemma coeff_locWnEvalE {n : ℕ} {G : Polynomial L} (y : E) (hy : (G.map (algebraMap L E)).eval y ≠ 0)
    (W : Wn p n (Localization.Away (G.map (algebraMap L E)))) (i : Fin n) :
    (locWnEvalE (E := E) p y hy W).coeff i = locEvalHomE (E := E) y hy (W.coeff i) :=
  coeff_wnMap p n (locEvalHomE (E := E) y hy) W i

omit [CharP L p] [CharP E p] in
lemma locWnEvalE_locWnMapExt {n : ℕ} {G : Polynomial L} (x : L) (hx : G.eval x ≠ 0)
    (hxE : (G.map (algebraMap L E)).eval (algebraMap L E x) ≠ 0)
    (W : Wn p n (Localization.Away G)) :
    locWnEvalE (E := E) p (algebraMap L E x) hxE (locWnMapExt (E := E) p W) =
      wnMap p n (algebraMap L E) (locWnEval p W hx) := by
  unfold locWnEvalE locWnMapExt locWnEval
  rw [← wnMap_comp, ← wnMap_comp]
  have hhom : (locEvalHomE (E := E) (algebraMap L E x) hxE).comp (locMapExt (E := E)) =
      (algebraMap L E).comp (locEvalHom x hx) := locEvalHomE_comp_locMapExt (E := E) x hx hxE
  rw [hhom]

/-- `asReduce` commutes with `Polynomial.map (algebraMap L E)` over perfect fields `L, E` of char `p`. -/
lemma map_asReduce_eq [PerfectRing L p] [PerfectRing E p] (P : Polynomial L) :
    (asReduce p P).map (algebraMap L E) = asReduce p (P.map (algebraMap L E)) := by
  have hfrob1 : ∀ a : L, algebraMap L E ((frobeniusEquiv L p).symm a) =
      (frobeniusEquiv E p).symm (algebraMap L E a) := fun a => by
    apply frobenius_inj E p
    change (algebraMap L E ((frobeniusEquiv L p).symm a)) ^ p =
      ((frobeniusEquiv E p).symm (algebraMap L E a)) ^ p
    rw [← map_pow]
    have hL : ((frobeniusEquiv L p).symm a) ^ p = a := (frobeniusEquiv L p).apply_symm_apply a
    have hE : ((frobeniusEquiv E p).symm (algebraMap L E a)) ^ p = algebraMap L E a :=
      (frobeniusEquiv E p).apply_symm_apply (algebraMap L E a)
    rw [hL, hE]
  have hfrob : ∀ (k : ℕ) (a : L), algebraMap L E (frobInv p k a) = frobInv p k (algebraMap L E a) := by
    intro k
    induction k with
    | zero => intro a; rfl
    | succ k ih =>
      intro a; rw [frobInv_succ, frobInv_succ, hfrob1, ih]
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    rw [asReduce_add, Polynomial.map_add, Polynomial.map_add, asReduce_add, h₁, h₂]
  | monomial d a =>
    rw [asReduce_monomial, Polynomial.map_monomial, Polynomial.map_monomial, asReduce_monomial, hfrob]

/-- **Canonical $W_n$ Artin–Schreier–Witt Reduction on Univariate Polynomials `Wn p n (Polynomial L)`:**
For any `W : Wn p n (Polynomial L)`, returns `(C, R, U)` with `W - wnMap C C - R = wnWp U`,
every coordinate of `R` `asReduce`-reduced, and `(R.coeff i).coeff 0 = 0`. -/
theorem exists_polyWnReduce [PerfectRing L p] :
    ∀ (n : ℕ) (W : Wn p n (Polynomial L)),
      ∃ (C : Wn p n L) (R U : Wn p n (Polynomial L)),
        (∀ i : Fin n, asReduce p (R.coeff i) = R.coeff i) ∧
        (∀ i : Fin n, (R.coeff i).coeff 0 = 0) ∧
        W - wnMap p n Polynomial.C C - R = wnWp p n U := by
  intro n
  induction n with
  | zero =>
    intro W
    refine ⟨0, 0, 0, fun i => i.elim0, fun i => i.elim0, ?_⟩
    ext i; exact i.elim0
  | succ n ih =>
    intro W
    let f0 : Polynomial L := W.coeff 0
    let c0 : L := (asReduce p f0).coeff 0
    let r0 : Polynomial L := asReduce p f0 - Polynomial.C c0
    obtain ⟨u0, hu0⟩ := asReduce_sub_mem_wp_poly p f0
    have hC_red : asReduce p (Polynomial.C c0) = Polynomial.C c0 := by
      rw [← Polynomial.monomial_zero_left, asReduce_monomial]
      have hsp0 : splitP p 0 = (0, 0) := by
        unfold splitP; simp
      rw [hsp0]; rfl
    have hr0_red : asReduce p r0 = r0 := by
      dsimp only [r0]
      rw [asReduce_sub, asReduce_idempotent, hC_red]
    have hr0_c0 : r0.coeff 0 = 0 := by
      dsimp only [r0]; simp [c0]
    have hf0_eq : f0 - Polynomial.C c0 - r0 = wp p u0 := by
      dsimp only [r0]; rw [hu0]; ring
    let W_rem : Wn p (n + 1) (Polynomial L) :=
      W - wnMap p (n + 1) Polynomial.C (wnTeich p (n + 1) c0) -
        wnTeich p (n + 1) r0 - wnWp p (n + 1) (wnTeich p (n + 1) u0)
    have hW_rem0 : W_rem.coeff ⟨0, Nat.succ_pos n⟩ = 0 := by
      have h1 : 1 ≤ n + 1 := Nat.succ_pos n
      dsimp only [W_rem]
      rw [coeff_zero_sub p h1, coeff_zero_sub p h1, coeff_zero_sub p h1,
        coeff_zero_wp p h1, coeff_wnTeich, coeff_wnTeich, coeff_wnMap, coeff_wnTeich]
      simp only [↓reduceIte]
      change f0 - Polynomial.C c0 - r0 - wp p u0 = 0
      rw [hf0_eq, sub_self]
    have hV_rem : W_rem = wnVShift p (Nat.succ_pos n) (wnTail p (Nat.succ_pos n) W_rem) := by
      apply wn_eq_VShift_tail_of_zero p (Nat.succ_pos n)
      intro i hi
      have hi0 : i = ⟨0, Nat.succ_pos n⟩ := by ext; change i.1 = 0; omega
      rw [hi0]; exact hW_rem0
    obtain ⟨C_t, R_t, U_t, hRt_red, hRt_c0, hRt_eq⟩ := ih (wnTail p (Nat.succ_pos n) W_rem)
    let C : Wn p (n + 1) L := wnTeich p (n + 1) c0 + wnVShift p (Nat.succ_pos n) C_t
    let R : Wn p (n + 1) (Polynomial L) := wnTeich p (n + 1) r0 + wnVShift p (Nat.succ_pos n) R_t
    let U : Wn p (n + 1) (Polynomial L) := wnTeich p (n + 1) u0 + wnVShift p (Nat.succ_pos n) U_t
    have hR_coeff : ∀ i : Fin (n + 1),
        R.coeff i = if h : i.1 = 0 then r0 else R_t.coeff ⟨i.1 - 1, by omega⟩ := by
      intro i
      let R' : Wn p (n + 1) (Polynomial L) :=
        TruncatedWittVector.mk p fun j => if h : j.1 = 0 then r0 else R_t.coeff ⟨j.1 - 1, by omega⟩
      have hR'_init : wnInit p (Nat.succ_pos n) R' = wnTeich p (n + 1) r0 := by
        ext j; rw [coeff_wnInit, coeff_wnTeich]
        split_ifs with h1 h2 h2
        · dsimp only [R']; rw [TruncatedWittVector.coeff_mk]; simp [show j.1 = 0 by omega]
        · omega
        · omega
        · rfl
      have hR'_tail : wnTail p (Nat.succ_pos n) R' = R_t := by
        ext j; rw [coeff_wnTail]; dsimp only [R']; rw [TruncatedWittVector.coeff_mk]; simp
      have hR_eq : R = R' := by
        dsimp only [R]; rw [← hR'_init, ← hR'_tail, wn_init_add_VShift]
      rw [hR_eq]; dsimp only [R']; rw [TruncatedWittVector.coeff_mk]
    refine ⟨C, R, U, ?_, ?_, ?_⟩
    · intro i; rw [hR_coeff i]; split_ifs with hi
      · exact hr0_red
      · exact hRt_red ⟨i.1 - 1, by omega⟩
    · intro i; rw [hR_coeff i]; split_ifs with hi
      · exact hr0_c0
      · exact hRt_c0 ⟨i.1 - 1, by omega⟩
    · have hV_eq := congrArg (wnVShift p (Nat.succ_pos n)) hRt_eq
      rw [map_sub, map_sub] at hV_eq
      have hC_map : wnMap p (n + 1) Polynomial.C C =
          wnMap p (n + 1) Polynomial.C (wnTeich p (n + 1) c0) +
            wnVShift p (Nat.succ_pos n) (wnMap p n Polynomial.C C_t) := by
        dsimp only [C]; rw [map_add, wnMap_VShift]; rfl
      have hU_wp : wnWp p (n + 1) U =
          wnWp p (n + 1) (wnTeich p (n + 1) u0) + wnVShift p (Nat.succ_pos n) (wnWp p n U_t) := by
        dsimp only [U]; rw [map_add, wnVShift_wp]; rfl
      rw [hC_map, hU_wp]
      dsimp only [R]
      rw [← hV_eq, ← hV_rem]
      dsimp only [W_rem]; abel

omit [CharP L p] [CharP E p] in
/-- Simultaneous `L`/`E` Taylor polynomial approximation of `F : Localization.Away G` on
`B°(ι x₀, poleRadius + ε) ⊆ E` to arbitrary valuation precision `M_target : ℝ`, using ONE
polynomial `T : Polynomial L` with `T.eval 0 = locEvalHom x₀ hx₀ F`. -/
lemma rat1_poly_approx_ge_LE
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    {r : ℕ} (hr : 1 ≤ r) {G : Polynomial L}
    {aG : E} (haG : aG ≠ 0) {α : Fin r → E} {e : Fin r → ℕ}
    (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : G.map (algebraMap L E) = Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    {x₀ : L} (hx₀ : G.eval x₀ ≠ 0)
    (F : Localization.Away G) {ε : ℝ} (hε : 0 < ε) (M_target : ℝ) :
    ∃ T : Polynomial L,
      T.eval 0 = locEvalHom x₀ hx₀ F ∧
      ∀ (h : E) (hh : HasValGt vE h (poleRadius (L := L) vE hr α x₀ + ε)),
        have hxE_ne : (G.map (algebraMap L E)).eval (algebraMap L E x₀ + h) ≠ 0 := by
          have hx₀E : (G.map (algebraMap L E)).eval (algebraMap L E x₀) ≠ 0 := by
            rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
            exact fun h0 => hx₀ ((algebraMap L E).injective (by simpa using h0))
          exact (eval_G_ball_const_val (L := E) (E := E) vE vE (fun _ => rfl) hr haG he_pos
            (by simpa using hG_split) hx₀E hε.le (x := algebraMap L E x₀ + h) (by simpa [poleRadius] using hh)).1
        HasValGt vE (locEvalHomE (E := E) (algebraMap L E x₀ + h) hxE_ne (locMapExt (E := E) F) -
          (T.map (algebraMap L E)).eval h) M_target := by
  classical
  have haddVal_ext := addVal_algebraMap_ext v vE hv_ext
  have hge_ext := hasValGe_algebraMap_ext v vE hv_ext
  have hx₀E : (G.map (algebraMap L E)).eval (algebraMap L E x₀) ≠ 0 := by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
    exact fun h0 => hx₀ ((algebraMap L E).injective (by simpa using h0))
  let r0 : ℝ := poleRadius (L := L) vE hr α x₀
  obtain ⟨⟨f, ⟨s, k, rfl⟩⟩, hF_eq⟩ := IsLocalization.surj (Submonoid.powers G) F
  have hF_mk : F = IsLocalization.mk' (Localization.Away G) f (⟨G ^ k, k, rfl⟩ : Submonoid.powers G) :=
    IsLocalization.eq_mk'_iff_mul_eq.mpr (by simpa using hF_eq)
  let δ_poly : Polynomial L := Polynomial.C (G.eval x₀)⁻¹ * shiftPoly G x₀ - 1
  let f_shift : Polynomial L := shiftPoly f x₀
  let fCands : Finset ℝ :=
    insert 0 (f_shift.support.image fun d => |addVal v (f_shift.coeff d) + (d : ℝ) * (r0 + ε)|)
  let B_f : ℝ := fCands.max' ⟨0, Finset.mem_insert_self 0 _⟩
  let C_err : ℝ := B_f + (k : ℝ) * addVal v (G.eval x₀)
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((max 0 M_target + C_err) / ε)
  let N : ℕ := max 1 N0
  have hN1 : 1 ≤ N := le_max_left 1 N0
  have hNε : max 0 M_target + C_err < (N : ℝ) * ε := by
    have h1 : max 0 M_target + C_err < (N0 : ℝ) * ε := (div_lt_iff₀ hε).mp hN0
    have h2 : (N0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right 1 N0
    nlinarith
  let inv1 : Polynomial L := ∑ s ∈ Finset.range N, (-δ_poly) ^ s
  let T : Polynomial L := Polynomial.C ((G.eval x₀) ^ k)⁻¹ * f_shift * inv1 ^ k
  refine ⟨T, ?_, ?_⟩
  · rw [hF_mk, locEvalHom_mk]
    dsimp only [T]
    have hδ0 : δ_poly.eval 0 = 0 := by
      dsimp only [δ_poly, shiftPoly]; simp [inv_mul_cancel₀ hx₀]
    have hinv1_0 : inv1.eval 0 = 1 := by
      dsimp only [inv1]
      change (Polynomial.evalRingHom 0) (∑ s ∈ Finset.range N, (-δ_poly) ^ s) = 1
      rw [map_sum, Finset.sum_eq_single 0]
      · simp
      · intro s _ hs0; simp [hδ0, zero_pow hs0]
      · intro h; exact (h (Finset.mem_range.mpr hN1)).elim
    have hf0 : f_shift.eval 0 = f.eval x₀ := by dsimp only [f_shift, shiftPoly]; rw [Polynomial.eval_comp]; simp
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, hf0, hinv1_0, one_pow, mul_one]
    rw [div_eq_mul_inv, mul_comm]
  · intro h hh hxE_ne
    have hGE_info := eval_G_ball_const_val (L := E) (E := E) vE vE (fun _ => rfl) hr haG he_pos
      (by simpa using hG_split) hx₀E hε.le (x := algebraMap L E x₀ + h) (by simpa [poleRadius, r0] using hh)
    have hF_evE : locEvalHomE (E := E) (algebraMap L E x₀ + h) hxE_ne (locMapExt (E := E) F) =
        (f.map (algebraMap L E)).eval (algebraMap L E x₀ + h) /
        ((G.map (algebraMap L E)).eval (algebraMap L E x₀ + h)) ^ k := by
      have hGk_ne : ((G.map (algebraMap L E)).eval (algebraMap L E x₀ + h)) ^ k ≠ 0 := pow_ne_zero k hxE_ne
      rw [eq_div_iff hGk_ne]
      have h1 := congrArg (fun z => locEvalHomE (E := E) (algebraMap L E x₀ + h) hxE_ne (locMapExt (E := E) z)) hF_eq
      rw [map_mul, map_mul] at h1
      have hlift : ∀ P : Polynomial L,
          locEvalHomE (E := E) (algebraMap L E x₀ + h) hxE_ne
            (locMapExt (E := E) (algebraMap (Polynomial L) (Localization.Away G) P)) =
          (P.map (algebraMap L E)).eval (algebraMap L E x₀ + h) := fun P => by
        dsimp only [locEvalHomE, locMapExt]
        rw [IsLocalization.Away.lift_eq]; simp only [RingHom.comp_apply]
        rw [IsLocalization.Away.lift_eq]; rfl
      rw [hlift, hlift] at h1
      simpa [Polynomial.map_pow, Polynomial.eval_pow] using h1
    rw [hF_evE]
    set d : E := (δ_poly.map (algebraMap L E)).eval h
    have hd_eq : d = (G.map (algebraMap L E)).eval (algebraMap L E x₀ + h) /
        (G.map (algebraMap L E)).eval (algebraMap L E x₀) - 1 := by
      dsimp only [d, δ_poly, shiftPoly]
      rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_one,
        Polynomial.map_comp, Polynomial.map_add, Polynomial.map_C, Polynomial.map_X]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, map_inv₀]
      have hGx0_eq : algebraMap L E (G.eval x₀) = (G.map (algebraMap L E)).eval (algebraMap L E x₀) := by
        rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
      rw [hGx0_eq, div_eq_mul_inv, mul_comm]
    have hd_gt : HasValGt vE d ε := by rw [hd_eq]; exact hGE_info.2.2
    have hgeom : (1 + d) * (inv1.map (algebraMap L E)).eval h = 1 - (-d) ^ N := by
      dsimp only [inv1]
      rw [Polynomial.map_sum]
      have hev : (∑ s ∈ Finset.range N, ((-δ_poly) ^ s).map (algebraMap L E)).eval h =
          ∑ s ∈ Finset.range N, (-d) ^ s := by
        change (Polynomial.evalRingHom h) _ = _
        rw [map_sum]; apply Finset.sum_congr rfl; intro s _
        simp [d, Polynomial.map_pow, Polynomial.map_neg]
      rw [hev]
      have h1 : (∑ s ∈ Finset.range N, (-d) ^ s) * (1 - (-d)) = 1 - (-d) ^ N := geom_sum_mul_neg (-d) N
      rw [mul_comm] at h1
      have h1d : 1 + d = 1 - (-d) := by ring
      rw [h1d]; exact h1
    have hdiff_pow : HasValGt vE (1 - ((1 + d) * (inv1.map (algebraMap L E)).eval h) ^ k) ((N : ℝ) * ε) := by
      rw [hgeom]
      have hdN : HasValGt vE ((-d) ^ N) ((N : ℝ) * ε) :=
        hasValGt_pow vE (hasValGt_neg vE hd_gt) hN1
      have hbase_ge : HasValGe vE (1 - (-d) ^ N) 0 :=
        CoupledAS.hasValGe_sub vE (Or.inr (le_of_eq (addVal_one vE).symm))
          (hasValGt_imp_hasValGe vE (hasValGt_mono vE (by positivity) hdN))
      have hrec : ∀ m : ℕ, HasValGt vE (1 - (1 - (-d) ^ N) ^ m) ((N : ℝ) * ε) := by
        intro m; induction m with
        | zero => simp [hasValGt_zero]
        | succ m ihm =>
          have hrew : 1 - (1 - (-d) ^ N) ^ (m + 1) =
              (-d) ^ N * (1 - (-d) ^ N) ^ m + (1 - (1 - (-d) ^ N) ^ m) := by ring
          rw [hrew]
          have hm := hasValGt_mul_of_gt_ge vE hdN (by simpa using CoupledAS.hasValGe_pow vE hbase_ge m)
          rw [add_zero] at hm
          exact hasValGt_add vE hm ihm
      exact hrec k
    have hf_shift_ev : (f_shift.map (algebraMap L E)).eval h =
        (f.map (algebraMap L E)).eval (algebraMap L E x₀ + h) := by
      dsimp only [f_shift, shiftPoly]
      rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_comp]
      simp
    have hrem : (f.map (algebraMap L E)).eval (algebraMap L E x₀ + h) /
        ((G.map (algebraMap L E)).eval (algebraMap L E x₀ + h)) ^ k - (T.map (algebraMap L E)).eval h =
        ((f.map (algebraMap L E)).eval (algebraMap L E x₀ + h) *
          (((G.map (algebraMap L E)).eval (algebraMap L E x₀ + h)) ^ k)⁻¹) *
          (1 - ((1 + d) * (inv1.map (algebraMap L E)).eval h) ^ k) := by
      dsimp only [T]
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, hf_shift_ev, map_inv₀, map_pow]
      have hGx0_eq : algebraMap L E (G.eval x₀) = (G.map (algebraMap L E)).eval (algebraMap L E x₀) := by
        rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
      have h1d_eq : 1 + d = (G.map (algebraMap L E)).eval (algebraMap L E x₀ + h) /
          (G.map (algebraMap L E)).eval (algebraMap L E x₀) := by rw [hd_eq]; ring
      rw [hGx0_eq, h1d_eq, mul_pow, div_pow]
      field_simp [hxE_ne, hx₀E]
    rw [hrem]
    have hBf_geE : HasValGe vE ((f.map (algebraMap L E)).eval (algebraMap L E x₀ + h)) (-B_f) := by
      rw [← hf_shift_ev, Polynomial.eval_eq_sum, Polynomial.sum_def]
      apply hasValGe_sum; intro deg hdeg
      have hdeg_L : deg ∈ f_shift.support := by
        rw [Polynomial.mem_support_iff, Polynomial.coeff_map] at hdeg
        exact Polynomial.mem_support_iff.mpr fun h0 => hdeg (by rw [h0, map_zero])
      have hmem : |addVal v (f_shift.coeff deg) + (deg : ℝ) * (r0 + ε)| ∈ fCands :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨deg, hdeg_L, rfl⟩)
      have hle := Finset.le_max' fCands _ hmem
      rw [Polynomial.coeff_map]
      by_cases hd0 : deg = 0
      · subst hd0; simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, add_zero] at hle ⊢
        rw [hge_ext]; exact Or.inr (by linarith [neg_abs_le (addVal v (f_shift.coeff 0))])
      · have hpow := hasValGt_imp_hasValGe vE (hasValGt_pow vE hh (Nat.pos_of_ne_zero hd0))
        have hcoeff_ge : HasValGe vE (algebraMap L E (f_shift.coeff deg)) (addVal v (f_shift.coeff deg)) := by
          rw [hge_ext]; exact Or.inr (le_refl _)
        have hm := CoupledAS.hasValGe_mul vE hcoeff_ge hpow
        exact CoupledAS.hasValGe_mono vE (by linarith [neg_abs_le (addVal v (f_shift.coeff deg) + (deg : ℝ) * (r0 + ε))]) hm
    have hGk_geE : HasValGe vE ((((G.map (algebraMap L E)).eval (algebraMap L E x₀ + h)) ^ k)⁻¹)
        (-((k : ℝ) * addVal v (G.eval x₀))) := by
      right
      rw [CoupledAS.addVal_inv vE (pow_ne_zero k hxE_ne), CoupledAS.addVal_pow vE hxE_ne k, hGE_info.2.1]
      have hGx0_eq : (G.map (algebraMap L E)).eval (algebraMap L E x₀) = algebraMap L E (G.eval x₀) := by
        rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
      rw [hGx0_eq, haddVal_ext]
    have hpref_ge := CoupledAS.hasValGe_mono vE (show -C_err ≤ -B_f + -((k : ℝ) * addVal v (G.eval x₀)) by linarith)
      (CoupledAS.hasValGe_mul vE hBf_geE hGk_geE)
    exact hasValGt_mono vE (by linarith [le_max_right (0 : ℝ) M_target]) (hasValGt_mul_of_ge_gt vE hpref_ge hdiff_pow)

/-- **THEOREM 1A (All-Length $W_n$ $L$-to-$E$ Collapse Lift):**
If `L ≠ ℘(L)` and `W : Wn p n (Localization.Away G)` is $W_n$-collapsed on `B°(x₀, poleRadius) ∩ L`,
then its base-change `locWnMapExt W` is $W_n$-collapsed on ALL of `B°(ι x₀, poleRadius) ⊆ E`! -/
theorem rat1_collapsed_L_imp_collapsed_E_Wn [PerfectRing L p] [PerfectRing E p]
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHensel_E : ∀ u : E, vE u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hNotTriv_L : ∃ α₀ : L, ¬ InWP p α₀)
    {r n : ℕ} (hr : 1 ≤ r) {G : Polynomial L}
    {aG : E} (haG : aG ≠ 0) {α : Fin r → E} {e : Fin r → ℕ}
    (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : G.map (algebraMap L E) = Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    (W : Wn p n (Localization.Away G)) {x₀ : L} (hx₀ : G.eval x₀ ≠ 0)
    (hcol_L : ∀ (x : L) (hx : HasValGt v (x - x₀) (poleRadius (L := L) vE hr α x₀)),
      WnEq p n (locWnEval p W (eval_G_ball_const_val v vE hv_ext hr haG he_pos hG_split hx₀ le_rfl (by simpa using hx)).1)
               (locWnEval p W hx₀)) :
    ∀ (y : E) (hy : HasValGt vE (y - algebraMap L E x₀) (poleRadius (L := L) vE hr α x₀)),
      have hy_ne : (G.map (algebraMap L E)).eval y ≠ 0 := by
        have hGE : (G.map (algebraMap L E)).eval (algebraMap L E x₀) ≠ 0 := by
          rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
          exact fun h0 => hx₀ ((algebraMap L E).injective (by simpa using h0))
        exact (eval_G_ball_const_val (L := E) (E := E) vE vE (fun _ => rfl) hr haG he_pos
          (by simpa using hG_split) hGE le_rfl (by simpa [poleRadius] using hy)).1
      WnEq p n (locWnEvalE (E := E) p y hy_ne (locWnMapExt (E := E) p W))
               (wnMap p n (algebraMap L E) (locWnEval p W hx₀)) := by
  classical
  obtain ⟨α₀, hα₀⟩ := hNotTriv_L
  have haddVal_ext := addVal_algebraMap_ext v vE hv_ext
  have hge_ext := hasValGe_algebraMap_ext v vE hv_ext
  have hgt_ext := hasValGt_algebraMap_ext v vE hv_ext
  have hx₀E : (G.map (algebraMap L E)).eval (algebraMap L E x₀) ≠ 0 := by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
    exact fun h0 => hx₀ ((algebraMap L E).injective (by simpa using h0))
  let r0 : ℝ := poleRadius (L := L) vE hr α x₀
  intro y hy hy_ne
  by_cases hy0 : y = algebraMap L E x₀
  · subst hy0
    have hcongr : locWnEvalE (E := E) p (algebraMap L E x₀) hy_ne (locWnMapExt (E := E) p W) =
        locWnEvalE (E := E) p (algebraMap L E x₀) hx₀E (locWnMapExt (E := E) p W) := rfl
    rw [hcongr, locWnEvalE_locWnMapExt]; exact wnEq_refl p _
  -- Non-trivial `y ≠ ι x₀`: pick `ε := (addVal vE (y - ι x₀) - r0) / 2 > 0`!
  have hynz : y - algebraMap L E x₀ ≠ 0 := sub_ne_zero.mpr hy0
  have hgt_y : r0 < addVal vE (y - algebraMap L E x₀) := hy.resolve_left hynz
  let ε : ℝ := (addVal vE (y - algebraMap L E x₀) - r0) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hy_in : HasValGt vE (y - algebraMap L E x₀) (r0 + ε) := Or.inr (by dsimp only [ε]; linarith)
  -- Step 1: Uniform lower bound `-B_val` for every `(W.coeff j)` on `B°(ι x₀, r0 + ε) ⊆ E`!
  choose T0_of hT0_ev0 hT0_spec using fun j : Fin n =>
    rat1_poly_approx_ge_LE v vE hv_ext hr haG he_pos hG_split hx₀ (W.coeff j) hε_pos 0
  let coeffVals : Finset ℝ :=
    insert 0 ((Finset.univ : Finset (Fin n)).biUnion fun j =>
      (T0_of j).support.image fun d => |addVal v ((T0_of j).coeff d) + (d : ℝ) * (r0 + ε)|)
  let B_val : ℝ := coeffVals.max' ⟨0, Finset.mem_insert_self 0 _⟩
  have hB_nn : 0 ≤ B_val := Finset.le_max' coeffVals 0 (Finset.mem_insert_self 0 _)
  have hW_ge_B : ∀ (j : Fin n) (h : E) (hh : HasValGt vE h (r0 + ε)),
      HasValGe vE (locEvalHomE (E := E) (algebraMap L E x₀ + h)
        (eval_G_ball_const_val (L := E) (E := E) vE vE (fun _ => rfl) hr haG he_pos
          (by simpa using hG_split) hx₀E hε_pos.le (x := algebraMap L E x₀ + h) (by simpa [poleRadius, r0] using hh)).1
        (locMapExt (E := E) (W.coeff j))) (-B_val) := by
    intro j h hh
    have hT0_ge : HasValGe vE (((T0_of j).map (algebraMap L E)).eval h) (-B_val) := by
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
      apply hasValGe_sum; intro d hd
      have hd_L : d ∈ (T0_of j).support := by
        rw [Polynomial.mem_support_iff, Polynomial.coeff_map] at hd
        exact Polynomial.mem_support_iff.mpr fun h0 => hd (by rw [h0, map_zero])
      have hle := Finset.le_max' coeffVals _
        (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image.mpr ⟨d, hd_L, rfl⟩⟩))
      rw [Polynomial.coeff_map]
      by_cases hd0 : d = 0
      · subst hd0; simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, add_zero] at hle ⊢
        rw [hge_ext]; exact Or.inr (by linarith [neg_abs_le (addVal v ((T0_of j).coeff 0))])
      · have hpow := hasValGt_imp_hasValGe vE (hasValGt_pow vE hh (Nat.pos_of_ne_zero hd0))
        have hc_ge : HasValGe vE (algebraMap L E ((T0_of j).coeff d)) (addVal v ((T0_of j).coeff d)) := by
          rw [hge_ext]; exact Or.inr (le_refl _)
        have hm := CoupledAS.hasValGe_mul vE hc_ge hpow
        exact CoupledAS.hasValGe_mono vE (by linarith [neg_abs_le (addVal v ((T0_of j).coeff d) + (d : ℝ) * (r0 + ε))]) hm
    have hdiff0 := hT0_spec j h hh
    have hrew : locEvalHomE (E := E) (algebraMap L E x₀ + h)
        (eval_G_ball_const_val (L := E) (E := E) vE vE (fun _ => rfl) hr haG he_pos
          (by simpa using hG_split) hx₀E hε_pos.le (x := algebraMap L E x₀ + h) (by simpa [poleRadius, r0] using hh)).1
        (locMapExt (E := E) (W.coeff j)) =
        ((T0_of j).map (algebraMap L E)).eval h +
        (locEvalHomE (E := E) (algebraMap L E x₀ + h)
          (eval_G_ball_const_val (L := E) (E := E) vE vE (fun _ => rfl) hr haG he_pos
            (by simpa using hG_split) hx₀E hε_pos.le (x := algebraMap L E x₀ + h) (by simpa [poleRadius, r0] using hh)).1
          (locMapExt (E := E) (W.coeff j)) - ((T0_of j).map (algebraMap L E)).eval h) := by ring
    rw [hrew]
    exact CoupledAS.hasValGe_add vE hT0_ge (hasValGt_imp_hasValGe vE (hasValGt_mono vE (by linarith) hdiff0))
  -- Step 2: Witt continuity bound `M_wn` + simultaneous `L`/`E` polynomial Witt approximation `T`!
  obtain ⟨M_wn, _, hM_spec_E⟩ := exists_wn_sub_val_lt_one_bound vE p n B_val hB_nn
  obtain ⟨M_wnL, _, hM_spec_L⟩ := exists_wn_sub_val_lt_one_bound v p n B_val hB_nn
  let M_tot : ℝ := max M_wn M_wnL
  choose T_poly hT_ev0 hT_spec using fun j : Fin n =>
    rat1_poly_approx_ge_LE v vE hv_ext hr haG he_pos hG_split hx₀ (W.coeff j) hε_pos M_tot
  let T : Wn p n (Polynomial L) := TruncatedWittVector.mk p T_poly
  let T_E : Wn p n (Polynomial E) := wnMap p n (Polynomial.mapRingHom (algebraMap L E)) T
  have hT_ev0_eq : wnMap p n (Polynomial.evalRingHom 0) T = locWnEval p W hx₀ :=
    TruncatedWittVector.ext fun j => by
      rw [coeff_wnMap, coeff_locWnEval]; dsimp only [T]; rw [TruncatedWittVector.coeff_mk]
      exact hT_ev0 j
  have hT_approx_E : ∀ (h : E) (hh : HasValGt vE h (r0 + ε)),
      WnEq p n (locWnEvalE (E := E) p (algebraMap L E x₀ + h)
          (eval_G_ball_const_val (L := E) (E := E) vE vE (fun _ => rfl) hr haG he_pos
            (by simpa using hG_split) hx₀E hε_pos.le (x := algebraMap L E x₀ + h) (by simpa [poleRadius, r0] using hh)).1
          (locWnMapExt (E := E) p W))
        (wnMap p n (Polynomial.evalRingHom h) T_E) := by
    intro h hh
    apply inWnWP_of_val_lt_one p vE hHensel_E n
    apply hM_spec_E
    · intro j; rw [coeff_locWnEvalE, coeff_locWnMapExt]; exact hW_ge_B j h hh
    · intro j
      rw [coeff_locWnEvalE, coeff_locWnMapExt, coeff_wnMap]
      dsimp only [T_E]; rw [coeff_wnMap]; dsimp only [T]; rw [TruncatedWittVector.coeff_mk]
      exact hasValGt_mono vE (le_max_left M_wn M_wnL) (hT_spec j h hh)
  have hT_approx_L : ∀ (h : L) (hh : HasValGt v h (r0 + ε)),
      WnEq p n (locWnEval p W
          (eval_G_ball_const_val v vE hv_ext hr haG he_pos hG_split hx₀ hε_pos.le (x := x₀ + h) (by simpa [r0] using hh)).1)
        (wnMap p n (Polynomial.evalRingHom h) T) := by
    intro h hh
    have hhh_E : HasValGt vE (algebraMap L E h) (r0 + ε) := (hgt_ext h (r0 + ε)).mpr hh
    have hx_ne_L : G.eval (x₀ + h) ≠ 0 :=
      (eval_G_ball_const_val v vE hv_ext hr haG he_pos hG_split hx₀ hε_pos.le (x := x₀ + h) (by simpa [r0] using hh)).1
    have hx_ne_E : (G.map (algebraMap L E)).eval (algebraMap L E (x₀ + h)) ≠ 0 := by
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
      exact fun h0 => hx_ne_L ((algebraMap L E).injective (by simpa using h0))
    have hcongrE : ∀ (y₁ y₂ : E) (h1 : (G.map (algebraMap L E)).eval y₁ ≠ 0) (h2 : (G.map (algebraMap L E)).eval y₂ ≠ 0)
        (F : Localization.Away G), y₁ = y₂ →
        locEvalHomE (E := E) y₁ h1 (locMapExt (E := E) F) = locEvalHomE (E := E) y₂ h2 (locMapExt (E := E) F) := by
      rintro y₁ _ h1 h2 F rfl; rfl
    apply inWnWP_of_val_lt_one p v hHensel n
    apply hM_spec_L
    · intro j
      rw [coeff_locWnEval, ← hge_ext]
      have hcomp := RingHom.congr_fun (locEvalHomE_comp_locMapExt (E := E) (x₀ + h) hx_ne_L hx_ne_E) (W.coeff j)
      simp only [RingHom.comp_apply] at hcomp
      have hx_ne_E2 : (G.map (algebraMap L E)).eval (algebraMap L E x₀ + algebraMap L E h) ≠ 0 :=
        (eval_G_ball_const_val (L := E) (E := E) vE vE (fun _ => rfl) hr haG he_pos
          (by simpa using hG_split) hx₀E hε_pos.le (x := algebraMap L E x₀ + algebraMap L E h)
          (by simpa [poleRadius, r0] using hhh_E)).1
      rw [← hcomp, hcongrE _ _ hx_ne_E hx_ne_E2 _ (map_add (algebraMap L E) x₀ h)]
      exact hW_ge_B j (algebraMap L E h) hhh_E
    · intro j
      rw [coeff_locWnEval, coeff_wnMap]
      dsimp only [T]; rw [TruncatedWittVector.coeff_mk, ← hgt_ext, map_sub]
      have hcomp := RingHom.congr_fun (locEvalHomE_comp_locMapExt (E := E) (x₀ + h) hx_ne_L hx_ne_E) (W.coeff j)
      simp only [RingHom.comp_apply] at hcomp
      have hx_ne_E2 : (G.map (algebraMap L E)).eval (algebraMap L E x₀ + algebraMap L E h) ≠ 0 :=
        (eval_G_ball_const_val (L := E) (E := E) vE vE (fun _ => rfl) hr haG he_pos
          (by simpa using hG_split) hx₀E hε_pos.le (x := algebraMap L E x₀ + algebraMap L E h)
          (by simpa [poleRadius, r0] using hhh_E)).1
      rw [← hcomp, hcongrE _ _ hx_ne_E hx_ne_E2 _ (map_add (algebraMap L E) x₀ h)]
      have hev_map : algebraMap L E ((Polynomial.evalRingHom h) (T_poly j)) =
          ((T_poly j).map (algebraMap L E)).eval (algebraMap L E h) := by
        simp [Polynomial.eval_map, Polynomial.eval₂_at_apply]
      rw [hev_map]
      exact hasValGt_mono vE (le_max_right M_wn M_wnL) (hT_spec j (algebraMap L E h) hhh_E)
  -- Step 3: Canonical `W_n` reduction `T - wnConst C - R = wnWp U` over `L`!
  obtain ⟨C, R, U, hR_red, hR_c0, hR_eq⟩ := exists_polyWnReduce p n T
  have hR_same_L : ∀ (h : L) (hh : HasValGt v h (r0 + ε)),
      WnEq p n (wnMap p n (Polynomial.evalRingHom h) R) (wnMap p n (Polynomial.evalRingHom 0) R) := by
    intro h hh
    have hTh := hT_approx_L h hh
    have hcol_h := hcol_L (x₀ + h) (hasValGt_mono v (le_add_of_nonneg_right hε_pos.le) (by simpa [r0] using hh))
    have hloc_congr : locWnEval p W
        (eval_G_ball_const_val v vE hv_ext hr haG he_pos hG_split hx₀ hε_pos.le (x := x₀ + h) (by simpa [r0] using hh)).1 =
        locWnEval p W
        (eval_G_ball_const_val v vE hv_ext hr haG he_pos hG_split hx₀ le_rfl (x := x₀ + h)
          (by simpa [r0] using hasValGt_mono v (le_add_of_nonneg_right hε_pos.le) hh)).1 := rfl
    rw [← hloc_congr] at hcol_h
    have hT_same : WnEq p n (wnMap p n (Polynomial.evalRingHom h) T) (wnMap p n (Polynomial.evalRingHom 0) T) := by
      rw [hT_ev0_eq]; exact wnEq_trans p (wnEq_symm p hTh) hcol_h
    have hev_const : ∀ z : L, wnMap p n (Polynomial.evalRingHom z) (wnMap p n Polynomial.C C) = C := fun z => by
      rw [← wnMap_comp]
      have hc : (Polynomial.evalRingHom z).comp Polynomial.C = RingHom.id L := by ext a; simp
      rw [hc, wnMap_id]
    have hTR : ∀ z : L, WnEq p n (wnMap p n (Polynomial.evalRingHom z) T)
        (C + wnMap p n (Polynomial.evalRingHom z) R) := fun z => by
      refine ⟨wnMap p n (Polynomial.evalRingHom z) U, ?_⟩
      have hm := congrArg (wnMap p n (Polynomial.evalRingHom z)) hR_eq
      rw [map_sub, map_sub, hev_const z, wnMap_wp] at hm
      rw [← hm]; abel
    have hCR := wnEq_trans p (wnEq_symm p (hTR h)) (wnEq_trans p hT_same (hTR 0))
    simpa using wnEq_sub p hCR (wnEq_refl p C)
  -- Step 4: `i₀`-peeling proves EVERY `R.coeff i` is `IsCollapsedAt v p _ (r0 + ε)` over `L`!
  have hR_col_L : ∀ i : Fin n, IsCollapsedAt v p (R.coeff i) (r0 + ε) := by
    by_contra hnot_all; push Not at hnot_all
    obtain ⟨i_bad, hi_bad⟩ := hnot_all
    have hex : ∃ j : ℕ, ∃ hj : j < n, ¬ IsCollapsedAt v p (R.coeff ⟨j, hj⟩) (r0 + ε) :=
      ⟨i_bad.1, i_bad.2, hi_bad⟩
    let i₀ := Nat.find hex
    obtain ⟨hi₀, hnc⟩ := Nat.find_spec hex
    have hmin : ∀ j : ℕ, j < i₀ → ∀ hj : j < n, IsCollapsedAt v p (R.coeff ⟨j, hj⟩) (r0 + ε) := by
      intro j hjlt hj; by_contra hbad; exact Nat.find_min hex hjlt ⟨hj, hbad⟩
    -- By `exact_coupled_AS_image` on `R.coeff i₀`, pick `h ∈ B°(0, r0 + ε) ∩ L` hitting `+ α₀`!
    have h1row := (exact_coupled_AS_image v p hHensel hNontriv
      (fun _ : Fin 1 => R.coeff ⟨i₀, hi₀⟩) 0 (r0 + ε)
      (fun _ : Fin 1 => (R.coeff ⟨i₀, hi₀⟩).eval 0 + α₀)).mpr
    have hshift0 : (fun _ : Fin 1 => shiftPoly (R.coeff ⟨i₀, hi₀⟩) 0) = (fun _ : Fin 1 => R.coeff ⟨i₀, hi₀⟩) :=
      funext fun _ => by unfold shiftPoly; simp
    rw [hshift0] at h1row
    have htriv : ∀ c ∈ collapsedSubspace v p (fun _ : Fin 1 => R.coeff ⟨i₀, hi₀⟩) (r0 + ε), c = 0 := by
      intro c hc; ext s; rw [Subsingleton.elim s 0]; by_contra hc0
      have hc0' : c 0 ≠ 0 := hc0
      have hlin : linComb p (fun _ : Fin 1 => R.coeff ⟨i₀, hi₀⟩) c = Polynomial.C (zcast p (c 0)) * R.coeff ⟨i₀, hi₀⟩ := by
        unfold linComb; simp
      have hcol_c : IsCollapsedAt v p (Polynomial.C (zcast p (c 0)) * R.coeff ⟨i₀, hi₀⟩) (r0 + ε) := by rwa [← hlin]
      apply hnc; intro m hm hprim
      have h1 := hcol_c m hm hprim
      rw [asReduce_zcast_smul, Polynomial.coeff_C_mul] at h1
      have hzc_ne : (zcast p (c 0) : L) ≠ 0 := fun h0 => by
        have : ((c 0).val : L) = 0 := by simpa [zcast] using h0
        exact hc0' ((ZMod.val_eq_zero _).mp
          (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff L p _).mp this) (c 0).val_lt))
      rcases h1 with h0 | hge
      · exact Or.inl ((mul_eq_zero.mp h0).resolve_left hzc_ne)
      · have hinv_ge : HasValGe v ((zcast p (c 0) : L)⁻¹) 0 :=
          Or.inr (by rw [CoupledAS.addVal_inv v hzc_ne, addVal_zcast_eq_zero_of_ne v p hc0', neg_zero])
        have hm' := CoupledAS.hasValGe_mul v hinv_ge (Or.inr hge)
        rw [← mul_assoc, inv_mul_cancel₀ hzc_ne, one_mul, zero_add] at hm'; exact hm'
    obtain ⟨h, hh0, hRh_sol⟩ := h1row fun c hc => by rw [htriv c hc]; simp [asEq_refl]
    have hh : HasValGt v h (r0 + ε) := by simpa using hh0
    -- For every `j < i₀`, `(R.coeff j).eval 0 = 0` and `(R.coeff j).eval h ∈ 𝔪_L`!
    have hsmall_L : ∀ (j : ℕ) (hjlt : j < i₀) (hj : j < n),
        HasValGt v ((R.coeff ⟨j, hj⟩).eval h) 0 ∧ (R.coeff ⟨j, hj⟩).eval 0 = 0 := by
      intro j hjlt hj
      have hc0 : (R.coeff ⟨j, hj⟩).eval 0 = 0 := by
        rw [← Polynomial.coeff_zero_eq_eval_zero]; exact hR_c0 ⟨j, hj⟩
      refine ⟨?_, hc0⟩
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
      apply hasValGt_sum; intro d hd
      by_cases hd0 : d = 0
      · subst hd0; exfalso; exact (Polynomial.mem_support_iff.mp hd) (hR_c0 ⟨j, hj⟩)
      · have hprim : ¬ p ∣ d := fun hdvd => by
          have h0 := asReduce_coeff_dvd p (R.coeff ⟨j, hj⟩) hd0 hdvd
          rw [hR_red ⟨j, hj⟩] at h0
          exact (Polynomial.mem_support_iff.mp hd) h0
        have hcol_d := hmin j hjlt hj d (Nat.pos_of_ne_zero hd0) hprim
        rw [hR_red ⟨j, hj⟩] at hcol_d
        have hpow := hasValGt_pow v hh (Nat.pos_of_ne_zero hd0)
        simpa using hasValGt_mul_of_ge_gt v hcol_d hpow
    -- Peel off `wnInit i₀` via `wn_init_add_VShift` + `wnEq_VShift_iff`!
    have htr_le : i₀ + 1 ≤ n := hi₀
    let A_tr := TruncatedWittVector.truncate htr_le (wnMap p n (Polynomial.evalRingHom h) R)
    let B_tr := TruncatedWittVector.truncate htr_le (wnMap p n (Polynomial.evalRingHom 0) R)
    have hinit_eq : WnEq p (i₀ + 1) (wnInit p (Nat.le_succ i₀) A_tr) (wnInit p (Nat.le_succ i₀) B_tr) := by
      apply inWnWP_of_val_lt_one p v hHensel (i₀ + 1)
      apply wn_sub_val_lt_one_of_O_L_diff_mL v p
      · intro j; rw [coeff_wnInit]; split_ifs with hjlt
        · dsimp only [A_tr]; rw [TruncatedWittVector.coeff_truncate, coeff_wnMap]
          exact hasValGt_imp_hasValGe v (hsmall_L j.1 hjlt (lt_trans hjlt hi₀)).1
        · exact hasValGe_zero v _
      · intro j; rw [coeff_wnInit]; split_ifs with hjlt
        · dsimp only [B_tr]; rw [TruncatedWittVector.coeff_truncate, coeff_wnMap]
          have hcast : Fin.castLE htr_le j = ⟨j.1, lt_trans hjlt hi₀⟩ := rfl
          rw [hcast]
          change HasValGe v ((R.coeff ⟨j.1, lt_trans hjlt hi₀⟩).eval 0) 0
          rw [(hsmall_L j.1 hjlt (lt_trans hjlt hi₀)).2]; exact hasValGe_zero v _
        · exact hasValGe_zero v _
      · intro j; rw [coeff_wnInit, coeff_wnInit]; split_ifs with hjlt
        · dsimp only [A_tr, B_tr]
          rw [TruncatedWittVector.coeff_truncate, TruncatedWittVector.coeff_truncate, coeff_wnMap, coeff_wnMap]
          have hcast : Fin.castLE htr_le j = ⟨j.1, lt_trans hjlt hi₀⟩ := rfl
          rw [hcast]
          change HasValGt v ((R.coeff ⟨j.1, lt_trans hjlt hi₀⟩).eval h - (R.coeff ⟨j.1, lt_trans hjlt hi₀⟩).eval 0) 0
          rw [(hsmall_L j.1 hjlt (lt_trans hjlt hi₀)).2, sub_zero]
          exact (hsmall_L j.1 hjlt (lt_trans hjlt hi₀)).1
        · rw [sub_self]; exact hasValGt_zero v _
    have hV_tail_eq : WnEq p (i₀ + 1)
        (wnVShift p (Nat.le_succ i₀) (wnTail p (Nat.le_succ i₀) A_tr))
        (wnVShift p (Nat.le_succ i₀) (wnTail p (Nat.le_succ i₀) B_tr)) := by
      have hsub := wnEq_sub p (wnEq_truncate p htr_le (hR_same_L h hh)) hinit_eq
      rw [sub_eq_of_eq_add' (wn_init_add_VShift p (Nat.le_succ i₀) A_tr).symm,
          sub_eq_of_eq_add' (wn_init_add_VShift p (Nat.le_succ i₀) B_tr).symm] at hsub
      exact hsub
    obtain ⟨Ut, hUt⟩ := (wnEq_VShift_iff p (Nat.le_succ i₀) _ _).mp hV_tail_eq
    have hRi0_same : ASEq p ((R.coeff ⟨i₀, hi₀⟩).eval h) ((R.coeff ⟨i₀, hi₀⟩).eval 0) := by
      refine ⟨Ut.coeff ⟨0, by omega⟩, ?_⟩
      have hc0 := congrArg (fun X => X.coeff ⟨0, by omega⟩) hUt
      rw [coeff_zero_wp p (by omega : 1 ≤ (i₀ + 1) - i₀),
        coeff_zero_sub p (by omega : 1 ≤ (i₀ + 1) - i₀),
        coeff_wnTail, coeff_wnTail] at hc0
      dsimp only [A_tr, B_tr] at hc0
      rw [TruncatedWittVector.coeff_truncate, TruncatedWittVector.coeff_truncate, coeff_wnMap, coeff_wnMap] at hc0
      have hidx : (⟨i₀ + 0, by omega⟩ : Fin (i₀ + 1)).castLE htr_le = ⟨i₀, hi₀⟩ := by ext; simp
      simpa [hidx] using hc0
    have hα0_wp : InWP p α₀ := by
      have h1 := asEq_trans p (asEq_symm p hRi0_same) (hRh_sol 0)
      unfold ASEq at h1
      have hrew : (R.coeff ⟨i₀, hi₀⟩).eval 0 - ((R.coeff ⟨i₀, hi₀⟩).eval 0 + α₀) = -α₀ := by ring
      rw [hrew] at h1; simpa using inWP_neg p h1
    exact hα₀ hα0_wp
  -- Step 5: Map `(C, R, U)` to `E` and evaluate at `h_y := y - ι x₀ ∈ B°(0, r0 + ε) ⊆ E`!
  let mapP : Polynomial L →+* Polynomial E := Polynomial.mapRingHom (algebraMap L E)
  let R_E : Wn p n (Polynomial E) := wnMap p n mapP R
  let U_E : Wn p n (Polynomial E) := wnMap p n mapP U
  let C_E : Wn p n E := wnMap p n (algebraMap L E) C
  have hRE_eq : T_E - wnMap p n Polynomial.C C_E - R_E = wnWp p n U_E := by
    have hm := congrArg (wnMap p n mapP) hR_eq
    rw [map_sub, map_sub, wnMap_wp] at hm
    have hC_comm : wnMap p n mapP (wnMap p n Polynomial.C C) = wnMap p n Polynomial.C C_E := by
      dsimp only [C_E]; rw [← wnMap_comp, ← wnMap_comp]
      have hhom : mapP.comp Polynomial.C = Polynomial.C.comp (algebraMap L E) := by
        ext a; simp [mapP]
      rw [hhom]
    rwa [hC_comm] at hm
  let h_y : E := y - algebraMap L E x₀
  have hRE_small : ∀ i : Fin n,
      HasValGt vE ((R_E.coeff i).eval h_y) 0 ∧ (R_E.coeff i).eval 0 = 0 := by
    intro i
    have hRi_eq : R_E.coeff i = (R.coeff i).map (algebraMap L E) := coeff_wnMap p n mapP R i
    rw [hRi_eq]
    have hc0 : ((R.coeff i).map (algebraMap L E)).eval 0 = 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, hR_c0 i, map_zero]
    refine ⟨?_, hc0⟩
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    apply hasValGt_sum; intro d hd
    have hd_L : d ∈ (R.coeff i).support := by
      rw [Polynomial.mem_support_iff, Polynomial.coeff_map] at hd
      exact Polynomial.mem_support_iff.mpr fun h0 => hd (by rw [h0, map_zero])
    by_cases hd0 : d = 0
    · subst hd0; exfalso; exact (Polynomial.mem_support_iff.mp hd_L) (hR_c0 i)
    · have hprim : ¬ p ∣ d := fun hdvd => by
        have h0 := asReduce_coeff_dvd p (R.coeff i) hd0 hdvd
        rw [hR_red i] at h0
        exact (Polynomial.mem_support_iff.mp hd_L) h0
      have hcol_d := hR_col_L i d (Nat.pos_of_ne_zero hd0) hprim
      rw [hR_red i] at hcol_d
      rw [Polynomial.coeff_map]
      have hcol_E : HasValGe vE (algebraMap L E ((R.coeff i).coeff d)) (-(d : ℝ) * (r0 + ε)) :=
        (hge_ext _ _).mpr hcol_d
      have hpow := hasValGt_pow vE hy_in (Nat.pos_of_ne_zero hd0)
      simpa using hasValGt_mul_of_ge_gt vE hcol_E hpow
  have hRE_same : WnEq p n (wnMap p n (Polynomial.evalRingHom h_y) R_E)
      (wnMap p n (Polynomial.evalRingHom 0) R_E) := by
    apply inWnWP_of_val_lt_one p vE hHensel_E n
    apply wn_sub_val_lt_one_of_O_L_diff_mL vE p
    · intro j; rw [coeff_wnMap]; exact hasValGt_imp_hasValGe vE (hRE_small j).1
    · intro j; rw [coeff_wnMap]; change HasValGe vE ((R_E.coeff j).eval 0) 0
      rw [(hRE_small j).2]; exact hasValGe_zero vE _
    · intro j
      rw [coeff_wnMap p n (Polynomial.evalRingHom h_y),
          coeff_wnMap p n (Polynomial.evalRingHom (0 : E))]
      change HasValGt vE ((R_E.coeff j).eval h_y - (R_E.coeff j).eval 0) 0
      rw [(hRE_small j).2, sub_zero]; exact (hRE_small j).1
  have hTE_same : WnEq p n (wnMap p n (Polynomial.evalRingHom h_y) T_E)
      (wnMap p n (Polynomial.evalRingHom 0) T_E) := by
    have hev_const : ∀ z : E, wnMap p n (Polynomial.evalRingHom z) (wnMap p n Polynomial.C C_E) = C_E := fun z => by
      rw [← wnMap_comp]
      have hc : (Polynomial.evalRingHom z).comp Polynomial.C = RingHom.id E := by ext a; simp
      rw [hc, wnMap_id]
    have hTR : ∀ z : E, WnEq p n (wnMap p n (Polynomial.evalRingHom z) T_E)
        (C_E + wnMap p n (Polynomial.evalRingHom z) R_E) := fun z => by
      refine ⟨wnMap p n (Polynomial.evalRingHom z) U_E, ?_⟩
      have hm := congrArg (wnMap p n (Polynomial.evalRingHom z)) hRE_eq
      rw [map_sub, map_sub, hev_const z, wnMap_wp] at hm
      rw [← hm]; abel
    exact wnEq_trans p (hTR h_y) (wnEq_trans p (wnEq_add p (wnEq_refl p C_E) hRE_same) (wnEq_symm p (hTR 0)))
  have hTE_ev0 : wnMap p n (Polynomial.evalRingHom 0) T_E =
      wnMap p n (algebraMap L E) (locWnEval p W hx₀) := by
    rw [← hT_ev0_eq]; dsimp only [T_E]; rw [← wnMap_comp, ← wnMap_comp]
    have hhom : (Polynomial.evalRingHom (0 : E)).comp mapP =
        (algebraMap L E).comp (Polynomial.evalRingHom (0 : L)) := by
      ext a
      · simp [mapP]
      · simp [mapP]
    rw [hhom]
  have hFy_TE := hT_approx_E h_y hy_in
  have hy_eq : algebraMap L E x₀ + h_y = y := by dsimp only [h_y]; ring
  have hcongr_W : ∀ (y₁ y₂ : E) (h1 : (G.map (algebraMap L E)).eval y₁ ≠ 0) (h2 : (G.map (algebraMap L E)).eval y₂ ≠ 0),
      y₁ = y₂ → locWnEvalE (E := E) p y₁ h1 (locWnMapExt (E := E) p W) =
                locWnEvalE (E := E) p y₂ h2 (locWnMapExt (E := E) p W) := by
    rintro y₁ _ h1 h2 rfl; rfl
  rw [hcongr_W _ _ _ hy_ne hy_eq] at hFy_TE
  rw [hTE_ev0] at hTE_same
  exact wnEq_trans p hFy_TE hTE_same

local instance instCharPMvLaurentE (k : ℕ) : CharP (MvLaurent k E) p := charP_mvLaurent p k

/-- **LEMMA 1B (Standalone Laurent Reduced-Ball `i₀`-Peeling Lemma):**
Over ANY perfect rank-1 `(E, vE)` with `hHensel_E`, `hNontriv_E`, `hNotTriv_E`:
if `W : Wn p n (MvLaurent k E)` has canonical reduced form `W - mvLaurentWnConst C - R = wnWp U`
(every `R.coeff i` `mvLaurentAsReduce`-reduced with `(R.coeff i).coeff 0 = 0`), and `W` is
$W_n$-collapsed on `B°(t₀, addVal vE t₀)`, then EVERY `R.coeff i` lies in `mvLaurentBallSubring vE (addVal vE t₀)`! -/
lemma mvLaurent_collapsed_R_in_ball [PerfectRing E p]
    (hHensel_E : ∀ u : E, vE u < 1 → InWP p u)
    (hNontriv_E : ∃ π : E, π ≠ 0 ∧ vE π < 1)
    (hNotTriv_E : ∃ α₀ : E, ¬ InWP p α₀)
    {n k : ℕ} (W : Wn p n (MvLaurent k E))
    (C : Wn p n E) (R U : Wn p n (MvLaurent k E))
    (hR_red : ∀ i : Fin n, mvLaurentAsReduce p (R.coeff i) = R.coeff i)
    (hR_c0 : ∀ i : Fin n, (R.coeff i).coeff 0 = 0)
    (hR_eq : W - mvLaurentWnConst (k := k) p C - R = wnWp p n U)
    {t₀ : Fin k → E} (ht₀ : ∀ j : Fin k, t₀ j ≠ 0)
    (hcol : ∀ (t : Fin k → E) (ht_ne : ∀ j : Fin k, t j ≠ 0),
      (∀ j : Fin k, HasValGt vE (t j - t₀ j) (addVal vE (t₀ j))) →
      WnEq p n (mvLaurentWnEval p W ht_ne) (mvLaurentWnEval p W ht₀)) :
    ∀ i : Fin n, R.coeff i ∈ mvLaurentBallSubring vE (fun j => addVal vE (t₀ j)) := by
  classical
  obtain ⟨α₀, hα₀⟩ := hNotTriv_E
  by_contra hnot_all; push Not at hnot_all
  obtain ⟨i_bad, hi_bad⟩ := hnot_all
  have hex : ∃ j : ℕ, ∃ hj : j < n,
      R.coeff ⟨j, hj⟩ ∉ mvLaurentBallSubring vE (fun s => addVal vE (t₀ s)) :=
    ⟨i_bad.1, i_bad.2, hi_bad⟩
  let i₀ := Nat.find hex
  obtain ⟨hi₀, hnot_ball⟩ := Nat.find_spec hex
  have hmin : ∀ j : ℕ, j < i₀ → ∀ hj : j < n,
      R.coeff ⟨j, hj⟩ ∈ mvLaurentBallSubring vE (fun s => addVal vE (t₀ s)) := by
    intro j hjlt hj; by_contra hbad; exact Nat.find_min hex hjlt ⟨hj, hbad⟩
  have hnc_W1 : ¬ IsMvLaurentCollapsedAt vE p (R.coeff ⟨i₀, hi₀⟩) (fun s => addVal vE (t₀ s)) := by
    intro hc; apply hnot_ball; intro q
    by_cases hq0 : q = 0
    · subst hq0; rw [hR_c0 ⟨i₀, hi₀⟩]; exact hasValGe_zero vE _
    · by_cases hprim : ∃ s : Fin k, ¬ ((p : ℤ) ∣ q s)
      · have h1 := hc q hq0 hprim; rwa [hR_red ⟨i₀, hi₀⟩] at h1
      · push Not at hprim
        have h0 := mvLaurentAsReduce_coeff_all_dvd p (R.coeff ⟨i₀, hi₀⟩) hq0 hprim
        rw [hR_red ⟨i₀, hi₀⟩] at h0; rw [h0]; exact hasValGe_zero vE _
  have h1row := (exact_mvLaurent_shell_W1_image vE p hHensel_E hNontriv_E
    (fun _ : Fin 1 => R.coeff ⟨i₀, hi₀⟩) ht₀
    (fun _ : Fin 1 => mvLaurentEval t₀ (R.coeff ⟨i₀, hi₀⟩) + α₀)).mpr
  have htriv_col : ∀ d ∈ mvLaurentCollapsedSubspace vE p (fun _ : Fin 1 => R.coeff ⟨i₀, hi₀⟩)
      (fun s => addVal vE (t₀ s)), d = 0 := by
    intro d hd; ext s; rw [Subsingleton.elim s 0]; by_contra hd0
    have hd0' : d 0 ≠ 0 := hd0
    have hlc : mvLaurentLinComb p (fun _ : Fin 1 => R.coeff ⟨i₀, hi₀⟩) d =
        AddMonoidAlgebra.single 0 (zcast p (d 0)) * R.coeff ⟨i₀, hi₀⟩ := by unfold mvLaurentLinComb; simp
    have hcol_d : IsMvLaurentCollapsedAt vE p
        (AddMonoidAlgebra.single 0 (zcast p (d 0)) * R.coeff ⟨i₀, hi₀⟩)
        (fun s => addVal vE (t₀ s)) := by rwa [← hlc]
    apply hnc_W1; intro q hq hprim
    have h1 := hcol_d q hq hprim
    rw [mvLaurentAsReduce_zcast_smul] at h1
    have hcoeff_smul : (AddMonoidAlgebra.single (0 : Fin k → ℤ) (zcast p (d 0)) *
        mvLaurentAsReduce p (R.coeff ⟨i₀, hi₀⟩)).coeff q =
        zcast p (d 0) * (mvLaurentAsReduce p (R.coeff ⟨i₀, hi₀⟩)).coeff q := by
      rw [AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
      unfold Finsupp.sum
      by_cases hqs : q ∈ (mvLaurentAsReduce p (R.coeff ⟨i₀, hi₀⟩)).coeff.support
      · rw [Finset.sum_eq_single q]; · simp
        · intro b _ hbq; simp [hbq]
        · intro h; exact (h hqs).elim
      · rw [Finsupp.notMem_support_iff.mp hqs, mul_zero]
        apply Finset.sum_eq_zero; intro b hb; simp [show b ≠ q from fun h => hqs (h ▸ hb)]
    rw [hcoeff_smul] at h1
    have hzc_ne : (zcast p (d 0) : E) ≠ 0 := fun h0 => by
      have : ((d 0).val : E) = 0 := by simpa [zcast] using h0
      exact hd0' ((ZMod.val_eq_zero _).mp
        (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff E p _).mp this) (d 0).val_lt))
    rcases h1 with h0 | hge
    · exact Or.inl ((mul_eq_zero.mp h0).resolve_left hzc_ne)
    · have hinv_ge : HasValGe vE ((zcast p (d 0) : E)⁻¹) 0 :=
        Or.inr (by rw [CoupledAS.addVal_inv vE hzc_ne, addVal_zcast_eq_zero_of_ne vE p hd0', neg_zero])
      have hm := CoupledAS.hasValGe_mul vE hinv_ge (Or.inr hge)
      rw [← mul_assoc, inv_mul_cancel₀ hzc_ne, one_mul, zero_add] at hm; exact hm
  obtain ⟨t, ht_ball, ht_sol⟩ := h1row fun d hd => by rw [htriv_col d hd]; simp [asEq_refl]
  have ht_ne : ∀ j : Fin k, t j ≠ 0 := fun j => by
    have hrew : t j = t₀ j + (t j - t₀ j) := by ring
    rw [hrew]; exact (addVal_add_eq_of_hasValGt vE (ht₀ j) (ht_ball j)).1
  have hW_same : WnEq p n (mvLaurentWnEval p W ht_ne) (mvLaurentWnEval p W ht₀) := hcol t ht_ne ht_ball
  have hR_same : WnEq p n (mvLaurentWnEval p R ht_ne) (mvLaurentWnEval p R ht₀) := by
    have hWR : ∀ (z : Fin k → E) (hz : ∀ j, z j ≠ 0),
        WnEq p n (mvLaurentWnEval p W hz) (C + mvLaurentWnEval p R hz) := fun z hz => by
      refine ⟨mvLaurentWnEval p U hz, ?_⟩
      have hm := congrArg (mvLaurentWnEval p · hz) hR_eq
      rw [mvLaurentWnEval_sub, mvLaurentWnEval_sub, mvLaurentWnEval_const, mvLaurentWnEval_wp] at hm
      rw [← hm]; abel
    have hCR := wnEq_trans p (wnEq_symm p (hWR t ht_ne)) (wnEq_trans p hW_same (hWR t₀ ht₀))
    simpa using wnEq_sub p hCR (wnEq_refl p C)
  have htr_le : i₀ + 1 ≤ n := hi₀
  let A_tr := TruncatedWittVector.truncate htr_le (mvLaurentWnEval p R ht_ne)
  let B_tr := TruncatedWittVector.truncate htr_le (mvLaurentWnEval p R ht₀)
  have hinit_eq : WnEq p (i₀ + 1) (wnInit p (Nat.le_succ i₀) A_tr) (wnInit p (Nat.le_succ i₀) B_tr) := by
    apply inWnWP_of_val_lt_one p vE hHensel_E (i₀ + 1)
    apply wn_sub_val_lt_one_of_O_L_diff_mL vE p
    · intro j; rw [coeff_wnInit]; split_ifs with hjlt
      · dsimp only [A_tr]; rw [TruncatedWittVector.coeff_truncate, coeff_mvLaurentWnEval]
        have h_val : ∀ s : Fin k, addVal vE (t s) = addVal vE (t₀ s) := fun s => by
          have hrew : t s = t₀ s + (t s - t₀ s) := by ring
          rw [hrew]; exact (addVal_add_eq_of_hasValGt vE (ht₀ s) (ht_ball s)).2
        exact mvLaurentEval_mem_ballSubring_ge vE ht_ne (fun s => (h_val s).symm)
          (hmin j.1 hjlt (lt_trans hjlt hi₀))
      · exact hasValGe_zero vE _
    · intro j; rw [coeff_wnInit]; split_ifs with hjlt
      · dsimp only [B_tr]; rw [TruncatedWittVector.coeff_truncate, coeff_mvLaurentWnEval]
        exact mvLaurentEval_mem_ballSubring_ge vE ht₀ (fun _ => rfl)
          (hmin j.1 hjlt (lt_trans hjlt hi₀))
      · exact hasValGe_zero vE _
    · intro j; rw [coeff_wnInit, coeff_wnInit]; split_ifs with hjlt
      · dsimp only [A_tr, B_tr]
        rw [TruncatedWittVector.coeff_truncate, TruncatedWittVector.coeff_truncate,
          coeff_mvLaurentWnEval, coeff_mvLaurentWnEval]
        exact mvLaurentEval_mem_ballSubring_diff_gt vE ht₀ ht_ball
          (hmin j.1 hjlt (lt_trans hjlt hi₀))
      · rw [sub_self]; exact hasValGt_zero vE _
  have hV_tail_eq : WnEq p (i₀ + 1)
      (wnVShift p (Nat.le_succ i₀) (wnTail p (Nat.le_succ i₀) A_tr))
      (wnVShift p (Nat.le_succ i₀) (wnTail p (Nat.le_succ i₀) B_tr)) := by
    have hsub := wnEq_sub p (wnEq_truncate p htr_le hR_same) hinit_eq
    rw [sub_eq_of_eq_add' (wn_init_add_VShift p (Nat.le_succ i₀) A_tr).symm,
        sub_eq_of_eq_add' (wn_init_add_VShift p (Nat.le_succ i₀) B_tr).symm] at hsub
    exact hsub
  obtain ⟨Ut, hUt⟩ := (wnEq_VShift_iff p (Nat.le_succ i₀) _ _).mp hV_tail_eq
  have hRi0_same : ASEq p (mvLaurentEval t (R.coeff ⟨i₀, hi₀⟩)) (mvLaurentEval t₀ (R.coeff ⟨i₀, hi₀⟩)) := by
    refine ⟨Ut.coeff ⟨0, by omega⟩, ?_⟩
    have hc0 := congrArg (fun X => X.coeff ⟨0, by omega⟩) hUt
    rw [coeff_zero_wp p (by omega : 1 ≤ (i₀ + 1) - i₀),
      coeff_zero_sub p (by omega : 1 ≤ (i₀ + 1) - i₀),
      coeff_wnTail, coeff_wnTail] at hc0
    dsimp only [A_tr, B_tr] at hc0
    rw [TruncatedWittVector.coeff_truncate, TruncatedWittVector.coeff_truncate,
      coeff_mvLaurentWnEval, coeff_mvLaurentWnEval] at hc0
    have hidx : (⟨i₀ + 0, by omega⟩ : Fin (i₀ + 1)).castLE htr_le = ⟨i₀, hi₀⟩ := by ext; simp
    simpa [hidx] using hc0
  have hα₀_wp : InWP p α₀ := by
    have h := asEq_trans p (asEq_symm p hRi0_same) (ht_sol 0)
    unfold ASEq at h
    have hrew : mvLaurentEval t₀ (R.coeff ⟨i₀, hi₀⟩) - (mvLaurentEval t₀ (R.coeff ⟨i₀, hi₀⟩) + α₀) = -α₀ := by ring
    rw [hrew] at h; simpa using inWP_neg p h
  exact hα₀ hα₀_wp

omit [CharP E p] in
/-- Closure of `W_n(𝒪_E)` under addition. -/
lemma wn_add_hasValGe_zero {n : ℕ} {A B : Wn p n E}
    (hA : ∀ i : Fin n, HasValGe vE (A.coeff i) 0)
    (hB : ∀ i : Fin n, HasValGe vE (B.coeff i) 0) :
    ∀ i : Fin n, HasValGe vE ((A + B).coeff i) 0 := by
  let O := vE.valuationSubring
  let A' : Wn p n O := TruncatedWittVector.mk p fun j =>
    ⟨A.coeff j, (val_le_one_iff_hasValGe_zero vE _).mpr (hA j)⟩
  let B' : Wn p n O := TruncatedWittVector.mk p fun j =>
    ⟨B.coeff j, (val_le_one_iff_hasValGe_zero vE _).mpr (hB j)⟩
  have hA' : wnMap p n O.subtype A' = A := TruncatedWittVector.ext fun j => by rw [coeff_wnMap]; rfl
  have hB' : wnMap p n O.subtype B' = B := TruncatedWittVector.ext fun j => by rw [coeff_wnMap]; rfl
  have hmap : wnMap p n O.subtype (A' + B') = A + B := by rw [map_add, hA', hB']
  intro i; rw [← hmap, coeff_wnMap]
  exact (val_le_one_iff_hasValGe_zero vE _).mp ((A' + B').coeff i).2

omit [CharP E p] in
/-- Closure of `W_n(𝒪_E)` under subtraction. -/
lemma wn_sub_hasValGe_zero {n : ℕ} {A B : Wn p n E}
    (hA : ∀ i : Fin n, HasValGe vE (A.coeff i) 0)
    (hB : ∀ i : Fin n, HasValGe vE (B.coeff i) 0) :
    ∀ i : Fin n, HasValGe vE ((A - B).coeff i) 0 := by
  let O := vE.valuationSubring
  let A' : Wn p n O := TruncatedWittVector.mk p fun j =>
    ⟨A.coeff j, (val_le_one_iff_hasValGe_zero vE _).mpr (hA j)⟩
  let B' : Wn p n O := TruncatedWittVector.mk p fun j =>
    ⟨B.coeff j, (val_le_one_iff_hasValGe_zero vE _).mpr (hB j)⟩
  have hA' : wnMap p n O.subtype A' = A := TruncatedWittVector.ext fun j => by rw [coeff_wnMap]; rfl
  have hB' : wnMap p n O.subtype B' = B := TruncatedWittVector.ext fun j => by rw [coeff_wnMap]; rfl
  have hmap : wnMap p n O.subtype (A' - B') = A - B := by rw [map_sub, hA', hB']
  intro i; rw [← hmap, coeff_wnMap]
  exact (val_le_one_iff_hasValGe_zero vE _).mp ((A' - B').coeff i).2

end WnPolyReductionAndLift

/-! ## Section 2: Global 1-Variable General Rational All-Length $W_n$ Classification (Target 4A) -/

section GlobalRat1Wn

variable {L E : Type*} [Field L] [Field E] [Algebra L E]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (vE : Valuation E (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p] [CharP E p]

local instance instCharPMvLaurentE2 (k : ℕ) : CharP (MvLaurent k E) p := charP_mvLaurent p k

/-- Helper: uniform valuation continuity of any polynomial `Q_p : Polynomial E` on `{a | HasValGe vE a (-B)}`
to arbitrary target valuation `M_target : ℝ`. -/
lemma poly_eval_diff_gt_of_bound
    (Q_p : Polynomial E) (B : ℝ) (hB : 0 ≤ B) (M_target : ℝ) :
    ∃ M_Q : ℝ, 0 ≤ M_Q ∧ ∀ a b : E, HasValGe vE a (-B) → HasValGe vE b (-B) →
      HasValGt vE (a - b) M_Q → HasValGt vE (Q_p.eval a - Q_p.eval b) M_target := by
  classical
  let Sc : Finset ℝ :=
    insert 0 (Q_p.support.image fun d => max 0 M_target + |addVal vE (Q_p.coeff d)| + (d : ℝ) * B)
  let M_Q : ℝ := Sc.max' ⟨0, Finset.mem_insert_self 0 _⟩
  refine ⟨M_Q, Finset.le_max' Sc 0 (Finset.mem_insert_self 0 _), fun a b ha hb hab => ?_⟩
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def,
    ← Finset.sum_sub_distrib]
  apply hasValGt_sum; intro d hd
  rw [← mul_sub]
  have hpow_diff : ∀ m : ℕ, HasValGt vE (a ^ m - b ^ m) (M_Q - (m : ℝ) * B) := by
    intro m; induction m with
    | zero => simp [hasValGt_zero]
    | succ m ihm =>
      have hrew : a ^ (m + 1) - b ^ (m + 1) = (a - b) * a ^ m + b * (a ^ m - b ^ m) := by ring
      rw [hrew]
      have ha_m : HasValGe vE (a ^ m) (-((m : ℝ) * B)) := by
        simpa [mul_neg] using CoupledAS.hasValGe_pow vE ha m
      apply hasValGt_add vE
      · exact hasValGt_mono vE (by push_cast; nlinarith) (hasValGt_mul_of_gt_ge vE hab ha_m)
      · exact hasValGt_mono vE (by push_cast; linarith) (hasValGt_mul_of_ge_gt vE hb ihm)
  have hcoeff_ge : HasValGe vE (Q_p.coeff d) (-|addVal vE (Q_p.coeff d)|) := by
    by_cases hc0 : Q_p.coeff d = 0
    · exact Or.inl hc0
    · exact Or.inr (neg_abs_le _)
  have hle : max 0 M_target + |addVal vE (Q_p.coeff d)| + (d : ℝ) * B ≤ M_Q :=
    Finset.le_max' Sc _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d, hd, rfl⟩))
  exact hasValGt_mono vE (by linarith [le_max_right (0 : ℝ) M_target])
    (hasValGt_mul_of_ge_gt vE hcoeff_ge (hpow_diff d))

/-- Helper: uniform valuation lower bound on `Q_p.eval a` for `HasValGe vE a (-B)`. -/
lemma poly_eval_ge_of_bound (Q_p : Polynomial E) (B : ℝ) (_hB : 0 ≤ B) :
    ∃ C_Q : ℝ, 0 ≤ C_Q ∧ ∀ a : E, HasValGe vE a (-B) → HasValGe vE (Q_p.eval a) (-C_Q) := by
  classical
  let Sc : Finset ℝ := insert 0 (Q_p.support.image fun d => |addVal vE (Q_p.coeff d)| + (d : ℝ) * B)
  let C_Q : ℝ := Sc.max' ⟨0, Finset.mem_insert_self 0 _⟩
  refine ⟨C_Q, Finset.le_max' Sc 0 (Finset.mem_insert_self 0 _), fun a ha => ?_⟩
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  apply hasValGe_sum; intro d hd
  have hcoeff_ge : HasValGe vE (Q_p.coeff d) (-|addVal vE (Q_p.coeff d)|) := by
    by_cases hc0 : Q_p.coeff d = 0
    · exact Or.inl hc0
    · exact Or.inr (neg_abs_le _)
  have hpow : HasValGe vE (a ^ d) (-((d : ℝ) * B)) := by
    simpa [mul_neg] using CoupledAS.hasValGe_pow vE ha d
  have hle : |addVal vE (Q_p.coeff d)| + (d : ℝ) * B ≤ C_Q :=
    Finset.le_max' Sc _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d, hd, rfl⟩))
  exact CoupledAS.hasValGe_mono vE (by linarith) (CoupledAS.hasValGe_mul vE hcoeff_ge hpow)

/-! ### 2.1 Open-Annulus Constant-Offset Theorem for ALL Witt Lengths `n ≥ 1` -/

/-- **THEOREM 2A (Open-Annulus Constant-Offset Theorem for ALL Witt Lengths `n ≥ 1`):**
Fix ANY `W : Wn p n (Localization.Away G)`, ANY root index `j₀ : Fin r`, and ANY subset
`P_in : Finset (Fin r)` with `j₀ ∈ P_in`. There exists a **SINGLE FIXED CONSTANT `C_ann : Wn p n E`**
(completely independent of `x₀`!) such that for EVERY `x₀ ∈ L` with `G.eval x₀ ≠ 0` lying in the
open annulus `(j₀, P_in)` where `W` is $W_n$-collapsed on `B°(x₀, poleRadius) ∩ L`:
$$\exists O \in W_n(\mathcal{O}_E), \quad \iota(W(x_0)) - C_{\mathrm{ann}} \equiv_{\wp_n} O!$$
Proved cleanly via the `M = max(M₁, M₂)` Laurent-reduction constant-cancellation principle! -/
theorem rat1_annulus_collapsed_offset_Wn [PerfectRing L p] [PerfectRing E p]
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHensel_E : ∀ u : E, vE u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hNotTriv_E : ∃ α₀ : E, ¬ InWP p α₀)
    (hNotTriv_L : ∃ α₀ : L, ¬ InWP p α₀)
    {r n : ℕ} (hr : 1 ≤ r) {G : Polynomial L}
    {aG : E} (haG : aG ≠ 0) {α : Fin r → E} (hα_inj : Function.Injective α) {e : Fin r → ℕ}
    (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : G.map (algebraMap L E) = Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    (W : Wn p n (Localization.Away G)) (j₀ : Fin r) (P_in : Finset (Fin r)) (hj₀_in : j₀ ∈ P_in) :
    ∃ C_ann : Wn p n E, ∀ (x₀ : L) (hx₀ : G.eval x₀ ≠ 0),
      addVal vE (algebraMap L E x₀ - α j₀) = poleRadius (L := L) vE hr α x₀ →
      (∀ j ∈ P_in, HasValGt vE (α j - α j₀) (addVal vE (algebraMap L E x₀ - α j₀))) →
      (∀ j : Fin r, j ∉ P_in → addVal vE (α j - α j₀) < addVal vE (algebraMap L E x₀ - α j₀)) →
      (∀ (x : L) (hx : HasValGt v (x - x₀) (poleRadius (L := L) vE hr α x₀)),
        WnEq p n (locWnEval p W (eval_G_ball_const_val v vE hv_ext hr haG he_pos hG_split hx₀ le_rfl (by simpa using hx)).1)
                 (locWnEval p W hx₀)) →
      ∃ O : Wn p n E, (∀ i : Fin n, HasValGe vE (O.coeff i) 0) ∧
        WnEq p n (wnMap p n (algebraMap L E) (locWnEval p W hx₀) - C_ann) O := by
  classical
  have hNontriv_E : ∃ π : E, π ≠ 0 ∧ vE π < 1 := by
    obtain ⟨π, hπ_ne, hπ_lt⟩ := hNontriv
    exact ⟨algebraMap L E π, fun h => hπ_ne ((algebraMap L E).injective (by simpa using h)), by rwa [hv_ext]⟩
  -- Step 1: Decompose EVERY coordinate `W.coeff i` into fraction-decomposition pairs `(P i, Q i)` over `E`!
  have hpf_coord : ∀ i : Fin n, ∃ (P : Polynomial E) (Q : Fin r → Polynomial E),
      (∀ j : Fin r, (Q j).coeff 0 = 0) ∧
      ∀ (y : E) (hy : (G.map (algebraMap L E)).eval y ≠ 0),
        locEvalHomE (E := E) y hy (locMapExt (E := E) (W.coeff i)) =
          P.eval y + ∑ j : Fin r, (Q j).eval (y - α j)⁻¹ := by
    intro i
    obtain ⟨⟨f, ⟨s, k, rfl⟩⟩, hF_eq⟩ := IsLocalization.surj (Submonoid.powers G) (W.coeff i)
    have hGk_split : (G.map (algebraMap L E)) ^ k =
        Polynomial.C (aG ^ k) * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ (k * e j) := by
      rw [hG_split, mul_pow, ← map_pow, ← Finset.prod_pow]
      congr 1; apply Finset.prod_congr rfl; intro j _; rw [← pow_mul, mul_comm]
    obtain ⟨P, Q, hQ0, hPF⟩ := exists_partial_fraction_of_splits r α hα_inj (fun j => k * e j)
      (aG ^ k) (pow_ne_zero k haG) (f.map (algebraMap L E))
    refine ⟨P, Q, hQ0, fun y hy => ?_⟩
    have hy_ne_α : ∀ j : Fin r, y ≠ α j := fun j heq => by
      subst heq; apply hy; rw [hG_split, Polynomial.eval_mul, Polynomial.eval_prod]
      have hterm : ((Polynomial.X - Polynomial.C (α j)) ^ e j).eval (α j) = 0 := by
        rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
        exact zero_pow (Nat.ne_of_gt (he_pos j))
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hterm, mul_zero]
    rw [← hPF y hy_ne_α]
    have hGk_eval : ((G.map (algebraMap L E)).eval y) ^ k =
        aG ^ k * ∏ j : Fin r, (y - α j) ^ (k * e j) := by
      have h := congrArg (Polynomial.eval y) hGk_split
      simpa [Polynomial.eval_pow, Polynomial.eval_prod] using h
    rw [← hGk_eval, eq_div_iff (pow_ne_zero k hy)]
    have h1 := congrArg (fun z => locEvalHomE (E := E) y hy (locMapExt (E := E) z)) hF_eq
    rw [map_mul, map_mul] at h1
    have hlift : ∀ H : Polynomial L,
        locEvalHomE (E := E) y hy (locMapExt (E := E) (algebraMap (Polynomial L) (Localization.Away G) H)) =
        (H.map (algebraMap L E)).eval y := fun H => by
      dsimp only [locEvalHomE, locMapExt]
      rw [IsLocalization.Away.lift_eq]; simp only [RingHom.comp_apply]
      rw [IsLocalization.Away.lift_eq]; rfl
    rw [hlift, hlift] at h1
    simpa [Polynomial.map_pow, Polynomial.eval_pow] using h1
  choose P Q hQ0 hFE_pf using hpf_coord
  -- Step 2: ONE fixed `x₀`-independent sequence of Laurent Witt vectors `L_of : ℕ → Wn p n (MvLaurent 1 E)`!
  let invIn : ℕ → Fin r → MvLaurent 1 E := fun M j =>
    ∑ s ∈ Finset.range M, AddMonoidAlgebra.single (fun _ : Fin 1 => -((s + 1 : ℕ) : ℤ)) ((α j - α j₀) ^ s)
  let invOut : ℕ → Fin r → MvLaurent 1 E := fun M j =>
    ∑ s ∈ Finset.range M, AddMonoidAlgebra.single (fun _ : Fin 1 => (s : ℤ)) ((-1 : E) ^ s * ((α j₀ - α j) ^ (s + 1))⁻¹)
  let L_coord : ℕ → Fin n → MvLaurent 1 E := fun M i =>
    polyToLaurent1 (shiftPoly (P i) (α j₀)) +
    ∑ j ∈ P_in, Polynomial.aeval (invIn M j) (Q i j) +
    ∑ j ∈ Finset.univ.filter (fun j => j ∉ P_in), Polynomial.aeval (invOut M j) (Q i j)
  let L_of : ℕ → Wn p n (MvLaurent 1 E) := fun M => TruncatedWittVector.mk p (L_coord M)
  -- Step 3: Monotone approximation threshold: for ANY `x₀` in the open annulus, `∃ M₀, ∀ M ≥ M₀`,
  -- `L_of M` approximates `locWnMapExt W` within `℘_n(W_n(E))` on ALL of `B°(ι x₀, ρ)`!
  have hex_thresh : ∀ (x₀ : L) (hx₀ : G.eval x₀ ≠ 0),
      addVal vE (algebraMap L E x₀ - α j₀) = poleRadius (L := L) vE hr α x₀ →
      (∀ j ∈ P_in, HasValGt vE (α j - α j₀) (addVal vE (algebraMap L E x₀ - α j₀))) →
      (∀ j : Fin r, j ∉ P_in → addVal vE (α j - α j₀) < addVal vE (algebraMap L E x₀ - α j₀)) →
      ∃ M₀ : ℕ, ∀ (M : ℕ), M₀ ≤ M →
        ∀ (y : E) (hy : HasValGt vE (y - algebraMap L E x₀) (addVal vE (algebraMap L E x₀ - α j₀)))
          (hy_ne : (G.map (algebraMap L E)).eval y ≠ 0) (hyt_ne : y - α j₀ ≠ 0),
          WnEq p n (locWnEvalE (E := E) p y hy_ne (locWnMapExt (E := E) p W))
                   (mvLaurentWnEval p (L_of M) (fun _ : Fin 1 => hyt_ne)) := by
    intro x₀ hx₀ hrad_eq hPin hPout
    let t₀ : E := algebraMap L E x₀ - α j₀
    have ht₀_ne : t₀ ≠ 0 := by
      intro h0; apply hx₀
      have h0' : algebraMap L E x₀ - α j₀ = 0 := h0
      have hGE : (G.map (algebraMap L E)).eval (algebraMap L E x₀) = 0 := by
        rw [hG_split, Polynomial.eval_mul, Polynomial.eval_prod]
        have hterm : ((Polynomial.X - Polynomial.C (α j₀)) ^ e j₀).eval (algebraMap L E x₀) = 0 := by
          rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, h0']
          exact zero_pow (Nat.ne_of_gt (he_pos j₀))
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hterm, mul_zero]
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply] at hGE
      exact (algebraMap L E).injective (by simpa using hGE)
    let ρ : ℝ := addVal vE t₀
    let δCands : Finset ℝ :=
      insert 1 ((P_in.filter (fun j => α j - α j₀ ≠ 0)).image (fun j => addVal vE (α j - α j₀) - ρ) ∪
        (Finset.univ.filter (fun j => j ∉ P_in)).image (fun j => ρ - addVal vE (α j - α j₀)))
    let δ : ℝ := δCands.min' ⟨1, Finset.mem_insert_self 1 _⟩
    have hδ_pos : 0 < δ := by
      have hmem : δ ∈ δCands := Finset.min'_mem δCands ⟨1, Finset.mem_insert_self 1 _⟩
      rcases Finset.mem_insert.mp hmem with h1 | hz'
      · rw [h1]; exact one_pos
      · rcases Finset.mem_union.mp hz' with hz1 | hz2
        · obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hz1
          have hne : α j - α j₀ ≠ 0 := (Finset.mem_filter.mp hj).2
          have hgt := (hPin j (Finset.mem_filter.mp hj).1).resolve_left hne
          linarith
        · obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hz2
          have hlt := hPout j (Finset.mem_filter.mp hj).2
          linarith
    -- Uniform valuation lower bound `-B_val` on `(W_E y).coeff i` across `B°(ι x₀, ρ)`!
    let S_inv : Finset ℝ :=
      insert (max |addVal vE (α j₀)| |ρ|)
        (Finset.univ.image fun j : Fin r => max |ρ| |addVal vE (α j - α j₀)|)
    let B_inv : ℝ := S_inv.max' ⟨_, Finset.mem_insert_self _ _⟩
    have hB_inv_nn : 0 ≤ B_inv := le_trans (le_trans (abs_nonneg _) (le_max_left _ _))
      (Finset.le_max' S_inv _ (Finset.mem_insert_self _ _))
    choose CP_of hCP_nn hCP_spec using fun i : Fin n => poly_eval_ge_of_bound vE (P i) B_inv hB_inv_nn
    choose CQ_of hCQ_nn hCQ_spec using fun ij : Fin n × Fin r => poly_eval_ge_of_bound vE (Q ij.1 ij.2) B_inv hB_inv_nn
    let S_Bval : Finset ℝ :=
      insert 0 ((Finset.univ : Finset (Fin n)).image CP_of ∪
        (Finset.univ : Finset (Fin n × Fin r)).image CQ_of)
    let B_val : ℝ := S_Bval.max' ⟨0, Finset.mem_insert_self 0 _⟩
    have hB_val_nn : 0 ≤ B_val := Finset.le_max' S_Bval 0 (Finset.mem_insert_self 0 _)
    obtain ⟨M_wn, hMwn_nn, hMwn_spec⟩ := exists_wn_sub_val_lt_one_bound vE p n B_val hB_val_nn
    choose MQ_of hMQ_nn hMQ_spec using fun ij : Fin n × Fin r =>
      poly_eval_diff_gt_of_bound vE (Q ij.1 ij.2) B_inv hB_inv_nn M_wn
    let M_max : ℝ := (insert 0 ((Finset.univ : Finset (Fin n × Fin r)).image MQ_of)).max' ⟨0, Finset.mem_insert_self 0 _⟩
    obtain ⟨M0_nat, hM0_nat⟩ := exists_nat_gt ((M_max + B_inv) / δ)
    let M₀ : ℕ := max 1 M0_nat
    refine ⟨M₀, fun M hM y hy hy_ne hyt_ne => ?_⟩
    have hMδ : M_max + B_inv < (M : ℝ) * δ := by
      have h1 : M_max + B_inv < (M0_nat : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hM0_nat
      have h2 : (M0_nat : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_trans (le_max_right 1 M0_nat) hM
      nlinarith
    have hy_t_rew : y - α j₀ = t₀ + (y - algebraMap L E x₀) := by dsimp only [t₀]; ring
    have ⟨_, hyt_val⟩ := addVal_add_eq_of_hasValGt vE ht₀_ne hy
    rw [← hy_t_rew] at hyt_val
    have hy_ge : HasValGe vE y (-B_inv) := by
      have hy_rew : y = α j₀ + (y - α j₀) := by ring
      rw [hy_rew]
      have hB_a : |addVal vE (α j₀)| ≤ B_inv := le_trans (le_max_left _ _)
        (Finset.le_max' S_inv _ (Finset.mem_insert_self _ _))
      have hB_r : |ρ| ≤ B_inv := le_trans (le_max_right _ _)
        (Finset.le_max' S_inv _ (Finset.mem_insert_self _ _))
      apply CoupledAS.hasValGe_add vE
      · by_cases h0 : α j₀ = 0
        · exact Or.inl h0
        · exact Or.inr (by linarith [neg_abs_le (addVal vE (α j₀))])
      · exact Or.inr (by rw [hyt_val]; change -B_inv ≤ ρ; linarith [neg_abs_le ρ])
    have hinv_y_ge_all : ∀ j : Fin r, HasValGe vE (y - α j)⁻¹ (-B_inv) := fun j => by
      by_cases hj : j ∈ P_in
      · have hyj_rew : y - α j = (y - α j₀) + (-(α j - α j₀)) := by ring
        have ⟨hyj_ne, hyj_val⟩ := addVal_add_eq_of_hasValGt vE hyt_ne (y := -(α j - α j₀))
          (by rw [hyt_val]; exact hasValGt_neg vE (hPin j hj))
        rw [← hyj_rew] at hyj_ne hyj_val
        have hB_ρ : |ρ| ≤ B_inv := le_trans (le_max_left |ρ| |addVal vE (α j - α j₀)|)
          (Finset.le_max' S_inv _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)))
        right; rw [CoupledAS.addVal_inv vE hyj_ne, hyj_val, hyt_val]; change -B_inv ≤ -ρ; linarith [le_abs_self ρ]
      · have hdiff_ne : α j₀ - α j ≠ 0 := fun h0 => hj (hα_inj (sub_eq_zero.mp h0).symm ▸ hj₀_in)
        have hdiff_val : addVal vE (α j₀ - α j) = addVal vE (α j - α j₀) := by
          have hrew : α j₀ - α j = -(α j - α j₀) := by ring
          rw [hrew, CoupledAS.addVal_neg]
        have hyj_rew : y - α j = (α j₀ - α j) + (y - α j₀) := by ring
        have ⟨hyj_ne, hyj_val⟩ := addVal_add_eq_of_hasValGt vE hdiff_ne (y := y - α j₀)
          (Or.inr (by rw [hyt_val, hdiff_val]; exact hPout j hj))
        rw [← hyj_rew] at hyj_ne hyj_val
        have hB_j : |addVal vE (α j - α j₀)| ≤ B_inv := le_trans (le_max_right |ρ| |addVal vE (α j - α j₀)|)
          (Finset.le_max' S_inv _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)))
        right; rw [CoupledAS.addVal_inv vE hyj_ne, hyj_val, hdiff_val]
        linarith [le_abs_self (addVal vE (α j - α j₀))]
    apply inWnWP_of_val_lt_one p vE hHensel_E n
    apply hMwn_spec
    · -- Coordinate lower bound `-B_val`:
      intro i
      rw [coeff_locWnEvalE, coeff_locWnMapExt, hFE_pf i y hy_ne]
      apply CoupledAS.hasValGe_add vE
      · have hle : CP_of i ≤ B_val := Finset.le_max' S_Bval _
          (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))
        exact CoupledAS.hasValGe_mono vE (by linarith) (hCP_spec i y hy_ge)
      · apply hasValGe_sum; intro j _
        have hle : CQ_of (i, j) ≤ B_val := Finset.le_max' S_Bval _
          (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)))
        exact CoupledAS.hasValGe_mono vE (by linarith) (hCQ_spec (i, j) _ (hinv_y_ge_all j))
    · -- Coordinate approximation precision `> M_wn`:
      intro i
      rw [coeff_locWnEvalE, coeff_locWnMapExt, coeff_mvLaurentWnEval]
      dsimp only [L_of]; rw [TruncatedWittVector.coeff_mk]
      have hL_ev : mvLaurentEval (fun _ : Fin 1 => y - α j₀) (L_coord M i) =
          (P i).eval y +
          ∑ j ∈ P_in, (Q i j).eval (mvLaurentEval (fun _ : Fin 1 => y - α j₀) (invIn M j)) +
          ∑ j ∈ Finset.univ.filter (fun j => j ∉ P_in), (Q i j).eval (mvLaurentEval (fun _ : Fin 1 => y - α j₀) (invOut M j)) := by
        dsimp only [L_coord]
        rw [mvLaurentEval_add, mvLaurentEval_add, mvLaurentEval_polyToLaurent1, mvLaurentEval_sum, mvLaurentEval_sum]
        have hP_ev : (shiftPoly (P i) (α j₀)).eval (y - α j₀) = (P i).eval y := by
          dsimp only [shiftPoly]; rw [Polynomial.eval_comp]; simp
        have haeval_ev : ∀ (H : MvLaurent 1 E) (Qp : Polynomial E),
            mvLaurentEval (fun _ : Fin 1 => y - α j₀) (Polynomial.aeval H Qp) =
            Qp.eval (mvLaurentEval (fun _ : Fin 1 => y - α j₀) H) := fun H Qp => by
          have hhom : mvLaurentEvalHom (fun _ : Fin 1 => y - α j₀) (fun _ => hyt_ne) (Polynomial.aeval H Qp) =
              Qp.eval (mvLaurentEvalHom (fun _ : Fin 1 => y - α j₀) (fun _ => hyt_ne) H) := by
            induction Qp using Polynomial.induction_on' with
            | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, Polynomial.eval_add, h₁, h₂]
            | monomial d a =>
              rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, map_mul, map_pow]
              congr 1; change mvLaurentEval _ (AddMonoidAlgebra.single 0 a) = a; rw [mvLaurentEval_single]; simp
          exact hhom
        rw [hP_ev]; congr 1; congr 1
        · apply Finset.sum_congr rfl; intro j _; exact haeval_ev _ _
        · apply Finset.sum_congr rfl; intro j _; exact haeval_ev _ _
      rw [hFE_pf i y hy_ne, hL_ev]
      have hsplit : ((P i).eval y + ∑ j : Fin r, (Q i j).eval (y - α j)⁻¹) -
          ((P i).eval y + ∑ j ∈ P_in, (Q i j).eval (mvLaurentEval (fun _ => y - α j₀) (invIn M j)) +
           ∑ j ∈ Finset.univ.filter (fun j => j ∉ P_in), (Q i j).eval (mvLaurentEval (fun _ => y - α j₀) (invOut M j))) =
          (∑ j ∈ P_in, ((Q i j).eval (y - α j)⁻¹ - (Q i j).eval (mvLaurentEval (fun _ => y - α j₀) (invIn M j)))) +
          (∑ j ∈ Finset.univ.filter (fun j => j ∉ P_in),
            ((Q i j).eval (y - α j)⁻¹ - (Q i j).eval (mvLaurentEval (fun _ => y - α j₀) (invOut M j)))) := by
        have hpart : ∑ j : Fin r, (Q i j).eval (y - α j)⁻¹ =
            (∑ j ∈ P_in, (Q i j).eval (y - α j)⁻¹) +
            ∑ j ∈ Finset.univ.filter (fun j => j ∉ P_in), (Q i j).eval (y - α j)⁻¹ := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ P_in)]
          congr 1; apply Finset.sum_congr _ (fun _ _ => rfl); ext j; simp
        rw [hpart, Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring
      rw [hsplit]
      apply hasValGt_add vE
      · apply hasValGt_sum; intro j hj
        have hMQ_le : MQ_of (i, j) ≤ M_max := Finset.le_max' _ _
          (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))
        have hyj_rew : y - α j = (y - α j₀) + (-(α j - α j₀)) := by ring
        have ⟨hyj_ne, hyj_val⟩ := addVal_add_eq_of_hasValGt vE hyt_ne (y := -(α j - α j₀))
          (by rw [hyt_val]; exact hasValGt_neg vE (hPin j hj))
        rw [← hyj_rew] at hyj_ne hyj_val
        have hinv_y_ge := hinv_y_ge_all j
        let w_j : E := (α j - α j₀) / (y - α j₀)
        have hw_ge : HasValGe vE w_j δ := by
          dsimp only [w_j]
          by_cases h0 : α j - α j₀ = 0
          · rw [h0, zero_div]; exact Or.inl rfl
          · right
            rw [div_eq_mul_inv, addVal_mul vE h0 (inv_ne_zero hyt_ne), CoupledAS.addVal_inv vE hyt_ne, hyt_val]
            have hle : δ ≤ addVal vE (α j - α j₀) - ρ := Finset.min'_le δCands _
              (Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, h0⟩, rfl⟩)))
            change δ ≤ addVal vE (α j - α j₀) + -ρ; linarith
        have hinvIn_ev : mvLaurentEval (fun _ : Fin 1 => y - α j₀) (invIn M j) =
            (y - α j₀)⁻¹ * ∑ s ∈ Finset.range M, w_j ^ s := by
          dsimp only [invIn]; rw [mvLaurentEval_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro s _
          rw [mvLaurentEval_single]; simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
            zpow_neg, zpow_natCast, div_pow, w_j]
          rw [pow_succ', mul_inv]; ring
        have hdiff_eq : (y - α j)⁻¹ - mvLaurentEval (fun _ : Fin 1 => y - α j₀) (invIn M j) =
            (y - α j)⁻¹ * w_j ^ M := by
          rw [hinvIn_ev]
          have hgeom := geom_sum_mul_neg w_j M
          have h1w : 1 - w_j = (y - α j) / (y - α j₀) := by dsimp only [w_j]; field_simp [hyt_ne]; ring
          have h1w_ne : 1 - w_j ≠ 0 := by rw [h1w]; exact div_ne_zero hyj_ne hyt_ne
          have hsum_eq : ∑ s ∈ Finset.range M, w_j ^ s = (1 - w_j ^ M) / (1 - w_j) := eq_div_of_mul_eq h1w_ne hgeom
          rw [hsum_eq, h1w]; field_simp [hyj_ne, hyt_ne]; ring
        have hdiff_gt : HasValGt vE ((y - α j)⁻¹ - mvLaurentEval (fun _ : Fin 1 => y - α j₀) (invIn M j)) (MQ_of (i, j)) := by
          rw [hdiff_eq]
          have hm := CoupledAS.hasValGe_mul vE hinv_y_ge (CoupledAS.hasValGe_pow vE hw_ge M)
          rcases hm with h0 | hval
          · exact Or.inl h0
          · right; linarith
        have hinvIn_ge : HasValGe vE (mvLaurentEval (fun _ : Fin 1 => y - α j₀) (invIn M j)) (-B_inv) := by
          have hrew : mvLaurentEval (fun _ : Fin 1 => y - α j₀) (invIn M j) =
              (y - α j)⁻¹ - ((y - α j)⁻¹ - mvLaurentEval (fun _ : Fin 1 => y - α j₀) (invIn M j)) := by ring
          rw [hrew]
          exact CoupledAS.hasValGe_sub vE hinv_y_ge
            (hasValGt_imp_hasValGe vE (hasValGt_mono vE (by linarith [hMQ_nn (i, j)]) hdiff_gt))
        exact hMQ_spec (i, j) _ _ hinv_y_ge hinvIn_ge hdiff_gt
      · apply hasValGt_sum; intro j hj
        have hj_not : j ∉ P_in := (Finset.mem_filter.mp hj).2
        have hMQ_le : MQ_of (i, j) ≤ M_max := Finset.le_max' _ _
          (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))
        have hdiff_ne : α j₀ - α j ≠ 0 := fun h0 => hj_not (hα_inj (sub_eq_zero.mp h0).symm ▸ hj₀_in)
        have hdiff_val : addVal vE (α j₀ - α j) = addVal vE (α j - α j₀) := by
          have hrew : α j₀ - α j = -(α j - α j₀) := by ring
          rw [hrew, CoupledAS.addVal_neg]
        have hyj_rew : y - α j = (α j₀ - α j) + (y - α j₀) := by ring
        have ⟨hyj_ne, hyj_val⟩ := addVal_add_eq_of_hasValGt vE hdiff_ne (y := y - α j₀)
          (Or.inr (by rw [hyt_val, hdiff_val]; exact hPout j hj_not))
        rw [← hyj_rew] at hyj_ne hyj_val
        have hinv_y_ge := hinv_y_ge_all j
        let u_j : E := -(y - α j₀) / (α j₀ - α j)
        have hu_ge : HasValGe vE u_j δ := by
          dsimp only [u_j]; right
          rw [div_eq_mul_inv, addVal_mul vE (neg_ne_zero.mpr hyt_ne) (inv_ne_zero hdiff_ne),
            CoupledAS.addVal_neg, CoupledAS.addVal_inv vE hdiff_ne, hyt_val, hdiff_val]
          have hle : δ ≤ ρ - addVal vE (α j - α j₀) := Finset.min'_le δCands _
            (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)))
          change δ ≤ ρ + -addVal vE (α j - α j₀); linarith
        have hinvOut_ev : mvLaurentEval (fun _ : Fin 1 => y - α j₀) (invOut M j) =
            (α j₀ - α j)⁻¹ * ∑ s ∈ Finset.range M, u_j ^ s := by
          dsimp only [invOut]; rw [mvLaurentEval_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro s _
          rw [mvLaurentEval_single]; simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
            zpow_natCast, u_j]
          have hneg : (-(y - α j₀)) ^ s = (-1 : E) ^ s * (y - α j₀) ^ s := by rw [neg_eq_neg_one_mul, mul_pow]
          rw [div_pow, hneg, pow_succ', mul_inv]; ring
        have hdiff_eq : (y - α j)⁻¹ - mvLaurentEval (fun _ : Fin 1 => y - α j₀) (invOut M j) =
            (y - α j)⁻¹ * u_j ^ M := by
          rw [hinvOut_ev]
          have hgeom := geom_sum_mul_neg u_j M
          have h1u : 1 - u_j = (y - α j) / (α j₀ - α j) := by dsimp only [u_j]; field_simp [hdiff_ne]; ring
          have h1u_ne : 1 - u_j ≠ 0 := by rw [h1u]; exact div_ne_zero hyj_ne hdiff_ne
          have hsum_eq : ∑ s ∈ Finset.range M, u_j ^ s = (1 - u_j ^ M) / (1 - u_j) := eq_div_of_mul_eq h1u_ne hgeom
          rw [hsum_eq, h1u]; field_simp [hyj_ne, hdiff_ne]; ring
        have hdiff_gt : HasValGt vE ((y - α j)⁻¹ - mvLaurentEval (fun _ : Fin 1 => y - α j₀) (invOut M j)) (MQ_of (i, j)) := by
          rw [hdiff_eq]
          have hm := CoupledAS.hasValGe_mul vE hinv_y_ge (CoupledAS.hasValGe_pow vE hu_ge M)
          rcases hm with h0 | hval
          · exact Or.inl h0
          · right; linarith
        have hinvOut_ge : HasValGe vE (mvLaurentEval (fun _ : Fin 1 => y - α j₀) (invOut M j)) (-B_inv) := by
          have hrew : mvLaurentEval (fun _ : Fin 1 => y - α j₀) (invOut M j) =
              (y - α j)⁻¹ - ((y - α j)⁻¹ - mvLaurentEval (fun _ : Fin 1 => y - α j₀) (invOut M j)) := by ring
          rw [hrew]
          exact CoupledAS.hasValGe_sub vE hinv_y_ge
            (hasValGt_imp_hasValGe vE (hasValGt_mono vE (by linarith [hMQ_nn (i, j)]) hdiff_gt))
        exact hMQ_spec (i, j) _ _ hinv_y_ge hinvOut_ge hdiff_gt
  -- Step 4: `M = max(M_ref, M_x0)` cancellation!
  let IsGoodAnn : L → Prop := fun x₀ =>
    ∃ (hx₀ : G.eval x₀ ≠ 0),
      addVal vE (algebraMap L E x₀ - α j₀) = poleRadius (L := L) vE hr α x₀ ∧
      (∀ j ∈ P_in, HasValGt vE (α j - α j₀) (addVal vE (algebraMap L E x₀ - α j₀))) ∧
      (∀ j : Fin r, j ∉ P_in → addVal vE (α j - α j₀) < addVal vE (algebraMap L E x₀ - α j₀)) ∧
      (∀ (x : L) (hx : HasValGt v (x - x₀) (poleRadius (L := L) vE hr α x₀)),
        WnEq p n (locWnEval p W (eval_G_ball_const_val v vE hv_ext hr haG he_pos hG_split hx₀ le_rfl (by simpa using hx)).1)
                 (locWnEval p W hx₀))
  by_cases hex_ref : ∃ x_ref : L, IsGoodAnn x_ref
  swap
  · refine ⟨0, fun x₀ hx₀ hrad hPin hPout hcol =>
      False.elim (hex_ref ⟨x₀, hx₀, hrad, hPin, hPout, hcol⟩)⟩
  obtain ⟨x_ref, hx_ref, hrad_ref, hPin_ref, hPout_ref, hcol_ref⟩ := hex_ref
  obtain ⟨M_ref, hM_ref⟩ := hex_thresh x_ref hx_ref hrad_ref hPin_ref hPout_ref
  refine ⟨wnMap p n (algebraMap L E) (locWnEval p W hx_ref), fun x₀ hx₀ hrad_0 hPin_0 hPout_0 hcol_0 => ?_⟩
  obtain ⟨M_0, hM_0⟩ := hex_thresh x₀ hx₀ hrad_0 hPin_0 hPout_0
  let M : ℕ := max M_ref M_0
  obtain ⟨C_M, R_M, U_M, hRM_red, hRM_c0, hRM_eq⟩ := exists_mvLaurentWnReduce p n (L_of M)
  -- Helper: for ANY collapsed point `z` in the annulus with `L_of M` approximating `W_E` on `B°(ι z, ρ)`,
  -- `W_E(ι z) ≡_{℘_n} C_M + O_z` with `O_z ∈ W_n(𝒪_E)`!
  have hpoint_O : ∀ (z : L) (hz : G.eval z ≠ 0),
      addVal vE (algebraMap L E z - α j₀) = poleRadius (L := L) vE hr α z →
      (∀ (x : L) (hx : HasValGt v (x - z) (poleRadius (L := L) vE hr α z)),
        WnEq p n (locWnEval p W (eval_G_ball_const_val v vE hv_ext hr haG he_pos hG_split hz le_rfl (by simpa using hx)).1)
                 (locWnEval p W hz)) →
      (∀ (y : E) (hy : HasValGt vE (y - algebraMap L E z) (addVal vE (algebraMap L E z - α j₀)))
         (hy_ne : (G.map (algebraMap L E)).eval y ≠ 0) (hyt_ne : y - α j₀ ≠ 0),
        WnEq p n (locWnEvalE (E := E) p y hy_ne (locWnMapExt (E := E) p W))
                 (mvLaurentWnEval p (L_of M) (fun _ : Fin 1 => hyt_ne))) →
      ∃ O : Wn p n E, (∀ i : Fin n, HasValGe vE (O.coeff i) 0) ∧
        WnEq p n (wnMap p n (algebraMap L E) (locWnEval p W hz)) (C_M + O) := by
    intro z hz hrad_z hcol_z happrox_z
    let tz : E := algebraMap L E z - α j₀
    have htz_ne : tz ≠ 0 := by
      intro h0; apply hz
      have h0' : algebraMap L E z - α j₀ = 0 := h0
      have hGE : (G.map (algebraMap L E)).eval (algebraMap L E z) = 0 := by
        rw [hG_split, Polynomial.eval_mul, Polynomial.eval_prod]
        have hterm : ((Polynomial.X - Polynomial.C (α j₀)) ^ e j₀).eval (algebraMap L E z) = 0 := by
          rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, h0']
          exact zero_pow (Nat.ne_of_gt (he_pos j₀))
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hterm, mul_zero]
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply] at hGE
      exact (algebraMap L E).injective (by simpa using hGE)
    have hzE : (G.map (algebraMap L E)).eval (algebraMap L E z) ≠ 0 := by
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
      exact fun h0 => hz ((algebraMap L E).injective (by simpa using h0))
    have hcol_E := rat1_collapsed_L_imp_collapsed_E_Wn v vE p hv_ext hHensel hHensel_E hNontriv hNotTriv_L
      hr haG he_pos hG_split W hz hcol_z
    have hWz_L : WnEq p n (wnMap p n (algebraMap L E) (locWnEval p W hz))
        (mvLaurentWnEval p (L_of M) (fun _ : Fin 1 => htz_ne)) := by
      have h1 := happrox_z (algebraMap L E z) (by rw [sub_self]; exact hasValGt_zero vE _) hzE htz_ne
      rwa [locWnEvalE_locWnMapExt] at h1
    have hLM_col : ∀ (t : Fin 1 → E) (ht_ne : ∀ j : Fin 1, t j ≠ 0),
        (∀ j : Fin 1, HasValGt vE (t j - tz) (addVal vE tz)) →
        WnEq p n (mvLaurentWnEval p (L_of M) ht_ne) (mvLaurentWnEval p (L_of M) (fun _ : Fin 1 => htz_ne)) := by
      intro t ht_ne ht_ball
      let y : E := α j₀ + t 0
      have hy_ball : HasValGt vE (y - algebraMap L E z) (addVal vE tz) := by
        have hrew : y - algebraMap L E z = t 0 - tz := by dsimp only [y, tz]; ring
        rw [hrew]; exact ht_ball 0
      have hy_rad : HasValGt vE (y - algebraMap L E z) (poleRadius (L := L) vE hr α z) := by
        rwa [← hrad_z]
      have hy_ne : (G.map (algebraMap L E)).eval y ≠ 0 :=
        (eval_G_ball_const_val (L := E) (E := E) vE vE (fun _ => rfl) hr haG he_pos
          (by simpa using hG_split) hzE le_rfl (by simpa [poleRadius] using hy_rad)).1
      have hyt_eq : y - α j₀ = t 0 := by dsimp only [y]; ring
      have hyt_ne : y - α j₀ ≠ 0 := by rw [hyt_eq]; exact ht_ne 0
      have h1 := happrox_z y hy_ball hy_ne hyt_ne
      have hvec : (fun _ : Fin 1 => y - α j₀) = t := funext fun s => by rw [Subsingleton.elim s 0, hyt_eq]
      have hcongr_L : mvLaurentWnEval p (L_of M) (fun _ : Fin 1 => hyt_ne) = mvLaurentWnEval p (L_of M) ht_ne := by
        ext i; rw [coeff_mvLaurentWnEval, coeff_mvLaurentWnEval, hvec]
      rw [hcongr_L] at h1
      exact wnEq_trans p (wnEq_symm p h1) (wnEq_trans p (hcol_E y hy_rad) hWz_L)
    have hRM_ball := mvLaurent_collapsed_R_in_ball vE p hHensel_E hNontriv_E hNotTriv_E
      (L_of M) C_M R_M U_M hRM_red hRM_c0 hRM_eq (fun _ : Fin 1 => htz_ne) hLM_col
    refine ⟨mvLaurentWnEval p R_M (fun _ : Fin 1 => htz_ne), fun i => ?_, ?_⟩
    · rw [coeff_mvLaurentWnEval]
      exact mvLaurentEval_mem_ballSubring_ge vE (fun _ : Fin 1 => htz_ne) (fun _ => rfl) (hRM_ball i)
    · have hLR : WnEq p n (mvLaurentWnEval p (L_of M) (fun _ : Fin 1 => htz_ne))
          (C_M + mvLaurentWnEval p R_M (fun _ : Fin 1 => htz_ne)) := by
        refine ⟨mvLaurentWnEval p U_M (fun _ : Fin 1 => htz_ne), ?_⟩
        have hm := congrArg (mvLaurentWnEval p · (fun _ : Fin 1 => htz_ne)) hRM_eq
        rw [mvLaurentWnEval_sub, mvLaurentWnEval_sub, mvLaurentWnEval_const, mvLaurentWnEval_wp] at hm
        rw [← hm]; abel
      exact wnEq_trans p hWz_L hLR
  obtain ⟨O_0, hO0_ge, hO0_eq⟩ := hpoint_O x₀ hx₀ hrad_0 hcol_0
    (fun y hy hy_ne hyt_ne => hM_0 M (le_max_right M_ref M_0) y hy hy_ne hyt_ne)
  obtain ⟨O_ref, hOref_ge, hOref_eq⟩ := hpoint_O x_ref hx_ref hrad_ref hcol_ref
    (fun y hy hy_ne hyt_ne => hM_ref M (le_max_left M_ref M_0) y hy hy_ne hyt_ne)
  refine ⟨O_0 - O_ref, wn_sub_hasValGe_zero vE p hO0_ge hOref_ge, ?_⟩
  have hsub := wnEq_sub p hO0_eq hOref_eq
  have hrew : (C_M + O_0) - (C_M + O_ref) = O_0 - O_ref := by abel
  rwa [hrew] at hsub

/-! ### 2.2 Vertex-Sphere Gauss-Residue Rigidity for ALL Witt Lengths `n ≥ 1` -/

omit [Fact (Nat.Prime p)] [CharP E p] in
/-- Over any nontrivially valued field `(E, vE)`, `E` is infinite, so two elements of
`Localization.Away D` (`D ≠ 0`) that agree at every non-root `u : E` of `D` are equal! -/
lemma loc_eq_of_eval_eq (hNontriv_E : ∃ π : E, π ≠ 0 ∧ vE π < 1)
    {D : Polynomial E} (hD_ne : D ≠ 0) (a b : Localization.Away D)
    (heval : ∀ (u : E) (hu : D.eval u ≠ 0), locEvalHom u hu a = locEvalHom u hu b) : a = b := by
  classical
  have hInf : Infinite E := by
    obtain ⟨π, hπ_ne, hπ_lt⟩ := hNontriv_E
    have hπ_pos : 0 < addVal vE π := by
      have hgt := (val_lt_one_iff_hasValGt_zero vE π).mp hπ_lt
      exact hgt.resolve_left hπ_ne
    refine Infinite.of_injective (fun k : ℕ => π ^ k) fun k₁ k₂ heq => ?_
    have hv := congrArg (addVal vE) heq
    rw [CoupledAS.addVal_pow vE hπ_ne k₁, CoupledAS.addVal_pow vE hπ_ne k₂] at hv
    have hcast : (k₁ : ℝ) = (k₂ : ℝ) := mul_right_cancel₀ hπ_pos.ne' hv
    exact Nat.cast_injective hcast
  suffices h0 : a - b = 0 from sub_eq_zero.mp h0
  obtain ⟨⟨f, ⟨_, k, rfl⟩⟩, hfab⟩ := IsLocalization.surj (Submonoid.powers D) (a - b)
  have hfD_zero : f * D = 0 := by
    by_contra hne
    obtain ⟨u, hu_not⟩ := Set.Infinite.exists_notMem_finset Set.infinite_univ (f * D).roots.toFinset
    have hu_nroot : (f * D).eval u ≠ 0 := fun h0 => by
      apply hu_not.2
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr h0)
    have hDu : D.eval u ≠ 0 := right_ne_zero_of_mul (by rwa [Polynomial.eval_mul] at hu_nroot)
    have hfu : f.eval u ≠ 0 := left_ne_zero_of_mul (by rwa [Polynomial.eval_mul] at hu_nroot)
    have h1 := congrArg (locEvalHom u hDu) hfab
    rw [map_mul, map_sub, heval u hDu, sub_self, zero_mul] at h1
    have hlift : locEvalHom u hDu (algebraMap (Polynomial E) (Localization.Away D) f) = f.eval u := by
      dsimp only [locEvalHom]; rw [IsLocalization.Away.lift_eq]; rfl
    rw [hlift] at h1
    exact hfu h1.symm
  have hf0 : f = 0 := (mul_eq_zero.mp hfD_zero).resolve_right hD_ne
  rw [hf0, map_zero] at hfab
  have hu : IsUnit (algebraMap (Polynomial E) (Localization.Away D) (D ^ k)) :=
    IsLocalization.map_units (Localization.Away D) (⟨D ^ k, k, rfl⟩ : Submonoid.powers D)
  exact hu.mul_left_eq_zero.mp (by simpa using hfab)

omit [CharP L p] in
/-- Helper: uniform rational Witt-vector approximation on the ENTIRE vertex sphere
`addVal vE (y - α j₀) = addVal vE π_v` for ALL Witt lengths `n ≥ 1`!
Produces a finite residue-cluster representative set `Reps ⊆ Fin r` and a SINGLE fixed
`H : Wn p n (Localization.Away D_Reps)` (where `D_Reps = ∏ s ∈ Reps, (X - C (β s))`)
such that `W_E(α j₀ + π_v u) ≡_{℘_n} H(u)` uniformly for EVERY `u` on the vertex sphere! -/
theorem vertex_sphere_uniform_rat_approx_Wn
    (hHensel_E : ∀ u : E, vE u < 1 → InWP p u)
    {r n : ℕ} {G : Polynomial L}
    {aG : E} (haG : aG ≠ 0) {α : Fin r → E} (hα_inj : Function.Injective α) {e : Fin r → ℕ}
    (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : G.map (algebraMap L E) = Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    (W : Wn p n (Localization.Away G)) (j₀ : Fin r) (π_v : E) (hπv_ne : π_v ≠ 0) :
    let β : Fin r → E := fun s => (α s - α j₀) / π_v
    ∃ (Reps : Finset (Fin r))
      (H : Wn p n (Localization.Away (∏ s ∈ Reps, (Polynomial.X - Polynomial.C (β s))))),
      (∀ s ∈ Reps, HasValGe vE (β s) 0) ∧
      (∀ s₁ ∈ Reps, ∀ s₂ ∈ Reps, s₁ ≠ s₂ → β s₁ - β s₂ ≠ 0 ∧ addVal vE (β s₁ - β s₂) = 0) ∧
      ∀ (u : E), HasValGe vE u 0 →
        (∀ s ∈ Reps, u - β s ≠ 0 ∧ addVal vE (u - β s) = 0) →
        ∀ (hy_ne : (G.map (algebraMap L E)).eval (α j₀ + π_v * u) ≠ 0)
          (hD_ne : (∏ s ∈ Reps, (Polynomial.X - Polynomial.C (β s))).eval u ≠ 0),
        WnEq p n (locWnEvalE (E := E) p (α j₀ + π_v * u) hy_ne (locWnMapExt (E := E) p W))
                 (locWnEval p H hD_ne) := by
  classical
  dsimp only
  set v₀ : ℝ := addVal vE π_v
  set β : Fin r → E := fun s => (α s - α j₀) / π_v
  -- Step 1: Decompose EVERY coordinate `W.coeff i` into fraction-decomposition pairs `(P i, Q i)` over `E`!
  have hpf_coord : ∀ i : Fin n, ∃ (P : Polynomial E) (Q : Fin r → Polynomial E),
      (∀ j : Fin r, (Q j).coeff 0 = 0) ∧
      ∀ (y : E) (hy : (G.map (algebraMap L E)).eval y ≠ 0),
        locEvalHomE (E := E) y hy (locMapExt (E := E) (W.coeff i)) =
          P.eval y + ∑ j : Fin r, (Q j).eval (y - α j)⁻¹ := by
    intro i
    obtain ⟨⟨f, ⟨s, k, rfl⟩⟩, hF_eq⟩ := IsLocalization.surj (Submonoid.powers G) (W.coeff i)
    have hGk_split : (G.map (algebraMap L E)) ^ k =
        Polynomial.C (aG ^ k) * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ (k * e j) := by
      rw [hG_split, mul_pow, ← map_pow, ← Finset.prod_pow]
      congr 1; apply Finset.prod_congr rfl; intro j _; rw [← pow_mul, mul_comm]
    obtain ⟨P, Q, hQ0, hPF⟩ := exists_partial_fraction_of_splits r α hα_inj (fun j => k * e j)
      (aG ^ k) (pow_ne_zero k haG) (f.map (algebraMap L E))
    refine ⟨P, Q, hQ0, fun y hy => ?_⟩
    have hy_ne_α : ∀ j : Fin r, y ≠ α j := fun j heq => by
      subst heq; apply hy; rw [hG_split, Polynomial.eval_mul, Polynomial.eval_prod]
      have hterm : ((Polynomial.X - Polynomial.C (α j)) ^ e j).eval (α j) = 0 := by
        rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
        exact zero_pow (Nat.ne_of_gt (he_pos j))
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hterm, mul_zero]
    rw [← hPF y hy_ne_α]
    have hGk_eval : ((G.map (algebraMap L E)).eval y) ^ k =
        aG ^ k * ∏ j : Fin r, (y - α j) ^ (k * e j) := by
      have h := congrArg (Polynomial.eval y) hGk_split
      simpa [Polynomial.eval_pow, Polynomial.eval_prod] using h
    rw [← hGk_eval, eq_div_iff (pow_ne_zero k hy)]
    have h1 := congrArg (fun z => locEvalHomE (E := E) y hy (locMapExt (E := E) z)) hF_eq
    rw [map_mul, map_mul] at h1
    have hlift : ∀ H : Polynomial L,
        locEvalHomE (E := E) y hy (locMapExt (E := E) (algebraMap (Polynomial L) (Localization.Away G) H)) =
        (H.map (algebraMap L E)).eval y := fun H => by
      dsimp only [locEvalHomE, locMapExt]
      rw [IsLocalization.Away.lift_eq]; simp only [RingHom.comp_apply]
      rw [IsLocalization.Away.lift_eq]; rfl
    rw [hlift, hlift] at h1
    simpa [Polynomial.map_pow, Polynomial.eval_pow] using h1
  choose P Q hQ0 hFE_pf using hpf_coord
  -- Step 2: Partition poles into `P_cl` (valuation ≥ v₀) and `P_out` (valuation < v₀), and cluster `P_cl` mod `𝔪_E`!
  let P_cl : Finset (Fin r) := Finset.univ.filter fun j => HasValGe vE (α j - α j₀) v₀
  let P_out : Finset (Fin r) := Finset.univ.filter fun j => ¬ HasValGe vE (α j - α j₀) v₀
  have hβ_ge : ∀ j ∈ P_cl, HasValGe vE (β j) 0 := fun j hj => by
    have hge := (Finset.mem_filter.mp hj).2
    dsimp only [β]
    rcases hge with h0 | hval
    · rw [h0, zero_div]; exact Or.inl rfl
    · by_cases hne : α j - α j₀ = 0
      · rw [hne, zero_div]; exact Or.inl rfl
      · right
        rw [div_eq_mul_inv, addVal_mul vE hne (inv_ne_zero hπv_ne), CoupledAS.addVal_inv vE hπv_ne]
        change 0 ≤ addVal vE (α j - α j₀) + -v₀; linarith
  let resCl : Fin r → Finset (Fin r) := fun j => P_cl.filter fun k => HasValGt vE (β j - β k) 0
  have hresCl_self : ∀ j ∈ P_cl, j ∈ resCl j := fun j hj =>
    Finset.mem_filter.mpr ⟨hj, by rw [sub_self]; exact hasValGt_zero vE _⟩
  have hresCl_eq : ∀ j₁ ∈ P_cl, ∀ j₂ ∈ P_cl, HasValGt vE (β j₁ - β j₂) 0 → resCl j₁ = resCl j₂ := by
    intro j₁ _ j₂ _ h12
    ext k; simp only [resCl, Finset.mem_filter]
    constructor
    · rintro ⟨hk, h1k⟩; refine ⟨hk, ?_⟩
      have hrew : β j₂ - β k = (β j₁ - β k) - (β j₁ - β j₂) := by ring
      rw [hrew]; exact hasValGt_sub vE h1k h12
    · rintro ⟨hk, h2k⟩; refine ⟨hk, ?_⟩
      have hrew : β j₁ - β k = (β j₁ - β j₂) + (β j₂ - β k) := by ring
      rw [hrew]; exact hasValGt_add vE h12 h2k
  let Blocks : Finset (Finset (Fin r)) := P_cl.image resCl
  have hBlock_ne : ∀ B ∈ Blocks, B.Nonempty := fun B hB => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hB
    exact ⟨j, hresCl_self j hj⟩
  let repB : ∀ B : Finset (Fin r), B ∈ Blocks → Fin r := fun B hB => (hBlock_ne B hB).choose
  have hrepB_mem : ∀ B (hB : B ∈ Blocks), repB B hB ∈ B := fun B hB => (hBlock_ne B hB).choose_spec
  let Reps : Finset (Fin r) := Blocks.attach.image fun B => repB B.1 B.2
  have hReps_sub : ∀ s ∈ Reps, s ∈ P_cl := fun s hs => by
    obtain ⟨⟨B, hB⟩, _, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
    exact (Finset.mem_filter.mp (hrepB_mem _ hB)).1
  have hReps_sep : ∀ s₁ ∈ Reps, ∀ s₂ ∈ Reps, s₁ ≠ s₂ → β s₁ - β s₂ ≠ 0 ∧ addVal vE (β s₁ - β s₂) = 0 := by
    intro s₁ hs₁ s₂ hs₂ hne
    obtain ⟨⟨B₁, hB₁⟩, _, rfl⟩ := Finset.mem_image.mp hs₁
    obtain ⟨⟨B₂, hB₂⟩, _, rfl⟩ := Finset.mem_image.mp hs₂
    have hnot_gt : ¬ HasValGt vE (β (repB B₁ hB₁) - β (repB B₂ hB₂)) 0 := by
      intro hgt
      have hB1_eq : B₁ = resCl (repB B₁ hB₁) := by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hB₁
        exact hresCl_eq j hj _ (hReps_sub _ (Finset.mem_image.mpr ⟨⟨resCl j, hB₁⟩, Finset.mem_attach _ _, rfl⟩))
          (Finset.mem_filter.mp (hrepB_mem _ hB₁)).2
      have hB2_eq : B₂ = resCl (repB B₂ hB₂) := by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hB₂
        exact hresCl_eq j hj _ (hReps_sub _ (Finset.mem_image.mpr ⟨⟨resCl j, hB₂⟩, Finset.mem_attach _ _, rfl⟩))
          (Finset.mem_filter.mp (hrepB_mem _ hB₂)).2
      have hB12 : B₁ = B₂ := by
        rw [hB1_eq, hB2_eq]
        exact hresCl_eq _ (hReps_sub _ (Finset.mem_image.mpr ⟨⟨B₁, hB₁⟩, Finset.mem_attach _ _, rfl⟩))
          _ (hReps_sub _ (Finset.mem_image.mpr ⟨⟨B₂, hB₂⟩, Finset.mem_attach _ _, rfl⟩)) hgt
      have hrep_congr : ∀ (X Y : Finset (Fin r)) (hX : X ∈ Blocks) (hY : Y ∈ Blocks), X = Y → repB X hX = repB Y hY := by
        rintro X _ hX hY rfl; rfl
      exact hne (hrep_congr B₁ B₂ hB₁ hB₂ hB12)
    have hsub_ne : β (repB B₁ hB₁) - β (repB B₂ hB₂) ≠ 0 := fun h0 => hnot_gt (Or.inl h0)
    have hge := CoupledAS.hasValGe_sub vE
      (hβ_ge _ (hReps_sub _ (Finset.mem_image.mpr ⟨⟨B₁, hB₁⟩, Finset.mem_attach _ _, rfl⟩)))
      (hβ_ge _ (hReps_sub _ (Finset.mem_image.mpr ⟨⟨B₂, hB₂⟩, Finset.mem_attach _ _, rfl⟩)))
    exact ⟨hsub_ne, le_antisymm (not_lt.mp fun hgt => hnot_gt (Or.inr hgt)) (hge.resolve_left hsub_ne)⟩
  have hPcl_disj : ∀ s₁ ∈ Reps, ∀ s₂ ∈ Reps, s₁ ≠ s₂ → Disjoint (resCl s₁) (resCl s₂) := by
    intro s₁ hs₁ s₂ hs₂ hne
    rw [Finset.disjoint_left]; intro j hj₁ hj₂
    have h1 := (Finset.mem_filter.mp hj₁).2
    have h2 := (Finset.mem_filter.mp hj₂).2
    have hgt : HasValGt vE (β s₁ - β s₂) 0 := by
      have hrew : β s₁ - β s₂ = (β s₁ - β j) - (β s₂ - β j) := by ring
      rw [hrew]; exact hasValGt_sub vE h1 h2
    have ⟨hsub_ne, hval0⟩ := hReps_sep s₁ hs₁ s₂ hs₂ hne
    have hpos := hgt.resolve_left hsub_ne; linarith
  have hPcl_biUnion : Reps.biUnion resCl = P_cl := by
    ext j; simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨s, _, hj⟩; exact (Finset.mem_filter.mp hj).1
    · intro hj
      have hB_mem : resCl j ∈ Blocks := Finset.mem_image.mpr ⟨j, hj, rfl⟩
      let s := repB (resCl j) hB_mem
      have hs_rep : s ∈ Reps := Finset.mem_image.mpr ⟨⟨resCl j, hB_mem⟩, Finset.mem_attach _ _, rfl⟩
      have hs_in : s ∈ resCl j := hrepB_mem (resCl j) hB_mem
      have hjs_gt : HasValGt vE (β s - β j) 0 := by
        have hrew : β s - β j = -(β j - β s) := by ring
        rw [hrew]; exact hasValGt_neg vE (Finset.mem_filter.mp hs_in).2
      exact ⟨s, hs_rep, Finset.mem_filter.mpr ⟨hj, hjs_gt⟩⟩
  -- Step 3: Spectral gap `δ_v > 0`, uniform lower bound `-B_val`, and Witt continuity precision `M_wn`!
  let δCands : Finset ℝ :=
    insert 1 (
      (P_out.image fun j => v₀ - addVal vE (α j - α j₀)) ∪
      (Reps.biUnion fun s => ((resCl s).filter fun j => β j - β s ≠ 0).image fun j => addVal vE (β j - β s)))
  let δ_v : ℝ := δCands.min' ⟨1, Finset.mem_insert_self 1 _⟩
  have hδv_pos : 0 < δ_v := by
    have hmem : δ_v ∈ δCands := Finset.min'_mem δCands ⟨1, Finset.mem_insert_self 1 _⟩
    rcases Finset.mem_insert.mp hmem with h1 | h12
    · rw [h1]; exact one_pos
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp h1
        have hnot := (Finset.mem_filter.mp hj).2
        have hne : α j - α j₀ ≠ 0 := fun h0 => hnot (Or.inl h0)
        have hlt : addVal vE (α j - α j₀) < v₀ := not_le.mp fun hge => hnot (Or.inr hge)
        linarith
      · obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp h2
        obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hs
        have hne : β j - β s ≠ 0 := (Finset.mem_filter.mp hj).2
        have hgt_sj := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
        have hgt_js : HasValGt vE (β j - β s) 0 := by
          have hrew : β j - β s = -(β s - β j) := by ring
          rw [hrew]; exact hasValGt_neg vE hgt_sj
        have hpos := hgt_js.resolve_left hne; linarith
  let S_B : Finset ℝ :=
    insert (max |addVal vE (α j₀)| |v₀|)
      (Finset.univ.image fun j : Fin r => max |v₀| |addVal vE (α j - α j₀)|)
  let B_v : ℝ := S_B.max' ⟨_, Finset.mem_insert_self _ _⟩
  have hBv_nn : 0 ≤ B_v := le_trans (le_trans (abs_nonneg _) (le_max_left _ _))
    (Finset.le_max' S_B _ (Finset.mem_insert_self _ _))
  choose CP_of hCP_nn hCP_spec using fun i : Fin n => poly_eval_ge_of_bound vE (P i) B_v hBv_nn
  choose CQ_of hCQ_nn hCQ_spec using fun ij : Fin n × Fin r => poly_eval_ge_of_bound vE (Q ij.1 ij.2) B_v hBv_nn
  let S_Bval : Finset ℝ :=
    insert 0 ((Finset.univ : Finset (Fin n)).image CP_of ∪
      (Finset.univ : Finset (Fin n × Fin r)).image CQ_of)
  let B_val : ℝ := S_Bval.max' ⟨0, Finset.mem_insert_self 0 _⟩
  have hB_val_nn : 0 ≤ B_val := Finset.le_max' S_Bval 0 (Finset.mem_insert_self 0 _)
  obtain ⟨M_wn, _, hMwn_spec⟩ := exists_wn_sub_val_lt_one_bound vE p n B_val hB_val_nn
  choose MQ_of hMQ_nn hMQ_spec using fun ij : Fin n × Fin r =>
    poly_eval_diff_gt_of_bound vE (Q ij.1 ij.2) B_v hBv_nn M_wn
  let S_M : Finset ℝ := insert 0 ((Finset.univ : Finset (Fin n × Fin r)).image MQ_of)
  let M_max : ℝ := S_M.max' ⟨0, Finset.mem_insert_self 0 _⟩
  obtain ⟨M0, hM0⟩ := exists_nat_gt ((M_max + B_v) / δ_v)
  let M_unif : ℕ := max 1 M0
  have hMδ : M_max + B_v < (M_unif : ℝ) * δ_v := by
    have h1 : M_max + B_v < (M0 : ℝ) * δ_v := (div_lt_iff₀ hδv_pos).mp hM0
    have h2 : (M0 : ℝ) ≤ (M_unif : ℝ) := by exact_mod_cast le_max_right 1 M0
    nlinarith
  -- Step 4: Construct `D_Reps` and the FIXED rational Witt vector `H : Wn p n (Localization.Away D_Reps)`!
  let D_Reps : Polynomial E := ∏ s ∈ Reps, (Polynomial.X - Polynomial.C (β s))
  let invFactor : Fin r → Localization.Away D_Reps := fun s =>
    IsLocalization.mk' (Localization.Away D_Reps)
      (∏ s' ∈ Reps.erase s, (Polynomial.X - Polynomial.C (β s')))
      (⟨D_Reps ^ 1, 1, rfl⟩ : Submonoid.powers D_Reps)
  let invOutPoly : Fin r → Polynomial E := fun j =>
    ∑ m ∈ Finset.range M_unif, Polynomial.C ((α j₀ - α j)⁻¹ * (-π_v / (α j₀ - α j)) ^ m) * Polynomial.X ^ m
  let invInPoly : Fin r → Fin r → Polynomial E := fun s j =>
    ∑ m ∈ Finset.range M_unif, Polynomial.C (π_v⁻¹ * (β j - β s) ^ m) * Polynomial.X ^ (m + 1)
  let P_tot : Fin n → Polynomial E := fun i =>
    (P i).comp (Polynomial.C (α j₀) + Polynomial.C π_v * Polynomial.X) +
    ∑ j ∈ P_out, (Q i j).comp (invOutPoly j)
  let Q_tot : Fin n → Fin r → Polynomial E := fun i s =>
    ∑ j ∈ resCl s, (Q i j).comp (invInPoly s j)
  let H_coord : Fin n → Localization.Away D_Reps := fun i =>
    algebraMap (Polynomial E) (Localization.Away D_Reps) (P_tot i) +
    ∑ s ∈ Reps, Polynomial.aeval (invFactor s) (Q_tot i s)
  let H : Wn p n (Localization.Away D_Reps) := TruncatedWittVector.mk p H_coord
  refine ⟨Reps, H, fun s hs => hβ_ge s (hReps_sub s hs), hReps_sep, fun u hu_ge hu_sep hy_ne hD_ne => ?_⟩
  set y : E := α j₀ + π_v * u
  -- Evaluate `invFactor s` at `u`:
  have hinvF_ev : ∀ s ∈ Reps, locEvalHom u hD_ne (invFactor s) = (u - β s)⁻¹ := fun s hs => by
    dsimp only [invFactor]
    rw [locEvalHom_mk, pow_one, Polynomial.eval_prod]
    have hD_ev : D_Reps.eval u = (u - β s) * ∏ s' ∈ Reps.erase s, (u - β s') := by
      dsimp only [D_Reps]; rw [Polynomial.eval_prod, ← Finset.mul_prod_erase Reps _ hs]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hprod_ne : ∏ s' ∈ Reps.erase s, (u - β s') ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s' hs' => (hu_sep s' (Finset.mem_erase.mp hs').2).1
    have hus_ne : u - β s ≠ 0 := (hu_sep s hs).1
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [hD_ev]; field_simp [hus_ne, hprod_ne]
  have hH_ev : ∀ i : Fin n, locEvalHom u hD_ne (H.coeff i) =
      (P_tot i).eval u + ∑ s ∈ Reps, (Q_tot i s).eval (u - β s)⁻¹ := fun i => by
    dsimp only [H]; rw [TruncatedWittVector.coeff_mk]; dsimp only [H_coord]
    rw [map_add, map_sum]
    have h1 : locEvalHom u hD_ne (algebraMap (Polynomial E) (Localization.Away D_Reps) (P_tot i)) = (P_tot i).eval u := by
      dsimp only [locEvalHom]; rw [IsLocalization.Away.lift_eq]; rfl
    rw [h1]; congr 1; apply Finset.sum_congr rfl; intro s hs
    induction Q_tot i s using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, Polynomial.eval_add, hp₁, hp₂]
    | monomial d a =>
      rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, map_mul, map_pow, hinvF_ev s hs]
      congr 1
      change locEvalHom u hD_ne (algebraMap (Polynomial E) (Localization.Away D_Reps) (Polynomial.C a)) = a
      dsimp only [locEvalHom]; rw [IsLocalization.Away.lift_eq]; simp
  -- Uniform bounds on `y` and `(y - α j)⁻¹`!
  have hy_ge : HasValGe vE y (-B_v) := by
    dsimp only [y]
    have hBa : |addVal vE (α j₀)| ≤ B_v := le_trans (le_max_left _ _) (Finset.le_max' S_B _ (Finset.mem_insert_self _ _))
    have hBv0 : |v₀| ≤ B_v := le_trans (le_max_right _ _) (Finset.le_max' S_B _ (Finset.mem_insert_self _ _))
    apply CoupledAS.hasValGe_add vE
    · by_cases h0 : α j₀ = 0
      · exact Or.inl h0
      · exact Or.inr (by linarith [neg_abs_le (addVal vE (α j₀))])
    · have hm := CoupledAS.hasValGe_mul vE (Or.inr (le_refl v₀)) hu_ge; rw [add_zero] at hm
      exact CoupledAS.hasValGe_mono vE (by linarith [neg_abs_le v₀]) hm
  have hinv_out_ge : ∀ j ∈ P_out, HasValGe vE (y - α j)⁻¹ (-B_v) := fun j hj => by
    have hnot := (Finset.mem_filter.mp hj).2
    have hα_ne : α j - α j₀ ≠ 0 := fun h0 => hnot (Or.inl h0)
    have hα_lt : addVal vE (α j - α j₀) < v₀ := not_le.mp fun hge => hnot (Or.inr hge)
    have hdiff_ne : α j₀ - α j ≠ 0 := fun h0 => hα_ne (by linear_combination -h0)
    have hdiff_val : addVal vE (α j₀ - α j) = addVal vE (α j - α j₀) := by
      have hrew : α j₀ - α j = -(α j - α j₀) := by ring
      rw [hrew, CoupledAS.addVal_neg]
    have hπu_ge : HasValGe vE (π_v * u) v₀ := by
      have hm := CoupledAS.hasValGe_mul vE (Or.inr (le_refl v₀)) hu_ge; rwa [add_zero] at hm
    have hyj_rew : y - α j = (α j₀ - α j) + π_v * u := by dsimp only [y]; ring
    have hπu_gt : HasValGt vE (π_v * u) (addVal vE (α j₀ - α j)) := by
      rcases hπu_ge with h0 | hval
      · exact Or.inl h0
      · right; rw [hdiff_val]; linarith
    have ⟨hyj_ne, hyj_val⟩ := addVal_add_eq_of_hasValGt vE hdiff_ne hπu_gt
    rw [← hyj_rew] at hyj_ne hyj_val
    have hB_j : |addVal vE (α j - α j₀)| ≤ B_v := le_trans (le_max_right |v₀| |addVal vE (α j - α j₀)|)
      (Finset.le_max' S_B _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)))
    right; rw [CoupledAS.addVal_inv vE hyj_ne, hyj_val, hdiff_val]
    linarith [le_abs_self (addVal vE (α j - α j₀))]
  have hinv_in_ge : ∀ s ∈ Reps, ∀ j ∈ resCl s, HasValGe vE (y - α j)⁻¹ (-B_v) := fun s hs j hj => by
    have ⟨hus_ne, hus_val⟩ := hu_sep s hs
    have hgt_sj := (Finset.mem_filter.mp hj).2
    have hgt_js : HasValGt vE (β j - β s) 0 := by
      have hrew : β j - β s = -(β s - β j) := by ring
      rw [hrew]; exact hasValGt_neg vE hgt_sj
    have huj_rew : u - β j = (u - β s) + (-(β j - β s)) := by ring
    have ⟨huj_ne, huj_val⟩ := addVal_add_eq_of_hasValGt vE hus_ne (y := -(β j - β s))
      (by rw [hus_val]; exact hasValGt_neg vE hgt_js)
    rw [← huj_rew] at huj_ne huj_val
    have hyj_eq : y - α j = π_v * (u - β j) := by dsimp only [y, β]; field_simp [hπv_ne]; ring
    have hyj_ne : y - α j ≠ 0 := by rw [hyj_eq]; exact mul_ne_zero hπv_ne huj_ne
    have hB_v0 : |v₀| ≤ B_v := le_trans (le_max_left |v₀| |addVal vE (α j - α j₀)|)
      (Finset.le_max' S_B _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)))
    right; rw [CoupledAS.addVal_inv vE hyj_ne, hyj_eq, addVal_mul vE hπv_ne huj_ne, huj_val, hus_val, add_zero]
    change -B_v ≤ -v₀; linarith [le_abs_self v₀]
  have hinv_all_ge : ∀ j : Fin r, HasValGe vE (y - α j)⁻¹ (-B_v) := fun j => by
    by_cases hj : j ∈ P_cl
    · rw [← hPcl_biUnion] at hj
      obtain ⟨s, hs, hjs⟩ := Finset.mem_biUnion.mp hj
      exact hinv_in_ge s hs j hjs
    · exact hinv_out_ge j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)⟩)
  apply inWnWP_of_val_lt_one p vE hHensel_E n
  apply hMwn_spec
  · intro i
    rw [coeff_locWnEvalE, coeff_locWnMapExt, hFE_pf i y hy_ne]
    apply CoupledAS.hasValGe_add vE
    · have hle : CP_of i ≤ B_val := Finset.le_max' S_Bval _
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))
      exact CoupledAS.hasValGe_mono vE (by linarith) (hCP_spec i y hy_ge)
    · apply hasValGe_sum; intro j _
      have hle : CQ_of (i, j) ≤ B_val := Finset.le_max' S_Bval _
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)))
      exact CoupledAS.hasValGe_mono vE (by linarith) (hCQ_spec (i, j) _ (hinv_all_ge j))
  · intro i
    rw [coeff_locWnEvalE, coeff_locWnMapExt, coeff_locWnEval, hH_ev i, hFE_pf i y hy_ne]
    have hPtot_ev : (P_tot i).eval u = (P i).eval y + ∑ j ∈ P_out, (Q i j).eval ((invOutPoly j).eval u) := by
      dsimp only [P_tot, y]
      rw [Polynomial.eval_add, Polynomial.eval_comp]
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
      congr 1; change (Polynomial.evalRingHom u) _ = _
      rw [map_sum]; apply Finset.sum_congr rfl; intro j _; simp [Polynomial.eval_comp]
    have hQtot_ev : ∑ s ∈ Reps, (Q_tot i s).eval (u - β s)⁻¹ =
        ∑ s ∈ Reps, ∑ j ∈ resCl s, (Q i j).eval ((invInPoly s j).eval (u - β s)⁻¹) := by
      apply Finset.sum_congr rfl; intro s _
      dsimp only [Q_tot]; change (Polynomial.evalRingHom (u - β s)⁻¹) _ = _
      rw [map_sum]; apply Finset.sum_congr rfl; intro j _; simp [Polynomial.eval_comp]
    have hpart : ∑ j : Fin r, (Q i j).eval (y - α j)⁻¹ =
        (∑ j ∈ P_out, (Q i j).eval (y - α j)⁻¹) +
        ∑ s ∈ Reps, ∑ j ∈ resCl s, (Q i j).eval (y - α j)⁻¹ := by
      have h1 : ∑ j : Fin r, (Q i j).eval (y - α j)⁻¹ =
          (∑ j ∈ P_cl, (Q i j).eval (y - α j)⁻¹) + ∑ j ∈ P_out, (Q i j).eval (y - α j)⁻¹ := by
        dsimp only [P_cl, P_out]
        exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => HasValGe vE (α j - α j₀) v₀) _).symm
      rw [h1, add_comm, ← hPcl_biUnion, Finset.sum_biUnion (fun s₁ hs₁ s₂ hs₂ hne => hPcl_disj s₁ hs₁ s₂ hs₂ hne)]
    rw [hPtot_ev, hQtot_ev, hpart]
    have hsplit : ((P i).eval y + ((∑ j ∈ P_out, (Q i j).eval (y - α j)⁻¹) +
          ∑ s ∈ Reps, ∑ j ∈ resCl s, (Q i j).eval (y - α j)⁻¹)) -
        ((P i).eval y + ∑ j ∈ P_out, (Q i j).eval ((invOutPoly j).eval u) +
          ∑ s ∈ Reps, ∑ j ∈ resCl s, (Q i j).eval ((invInPoly s j).eval (u - β s)⁻¹)) =
        (∑ j ∈ P_out, ((Q i j).eval (y - α j)⁻¹ - (Q i j).eval ((invOutPoly j).eval u))) +
        ∑ s ∈ Reps, ∑ j ∈ resCl s, ((Q i j).eval (y - α j)⁻¹ - (Q i j).eval ((invInPoly s j).eval (u - β s)⁻¹)) := by
      rw [Finset.sum_sub_distrib]
      have h2 : (∑ s ∈ Reps, ∑ j ∈ resCl s, (Q i j).eval (y - α j)⁻¹) -
          (∑ s ∈ Reps, ∑ j ∈ resCl s, (Q i j).eval ((invInPoly s j).eval (u - β s)⁻¹)) =
          ∑ s ∈ Reps, ∑ j ∈ resCl s, ((Q i j).eval (y - α j)⁻¹ - (Q i j).eval ((invInPoly s j).eval (u - β s)⁻¹)) := by
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro s _; rw [← Finset.sum_sub_distrib]
      linear_combination h2
    rw [hsplit]
    apply hasValGt_add vE
    · apply hasValGt_sum; intro j hj
      have hMQ_le : MQ_of (i, j) ≤ M_max := Finset.le_max' S_M _
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))
      have hnot := (Finset.mem_filter.mp hj).2
      have hα_ne : α j - α j₀ ≠ 0 := fun h0 => hnot (Or.inl h0)
      have hα_lt : addVal vE (α j - α j₀) < v₀ := not_le.mp fun hge => hnot (Or.inr hge)
      have hdiff_ne : α j₀ - α j ≠ 0 := fun h0 => hα_ne (by linear_combination -h0)
      have hdiff_val : addVal vE (α j₀ - α j) = addVal vE (α j - α j₀) := by
        have hrew : α j₀ - α j = -(α j - α j₀) := by ring
        rw [hrew, CoupledAS.addVal_neg]
      have hπu_ge : HasValGe vE (π_v * u) v₀ := by
        have hm := CoupledAS.hasValGe_mul vE (Or.inr (le_refl v₀)) hu_ge; rwa [add_zero] at hm
      have hyj_rew : y - α j = (α j₀ - α j) + π_v * u := by dsimp only [y]; ring
      have hπu_gt : HasValGt vE (π_v * u) (addVal vE (α j₀ - α j)) := by
        rcases hπu_ge with h0 | hval
        · exact Or.inl h0
        · right; rw [hdiff_val]; linarith
      have ⟨hyj_ne, _⟩ := addVal_add_eq_of_hasValGt vE hdiff_ne hπu_gt
      rw [← hyj_rew] at hyj_ne
      have hinv_y_ge := hinv_out_ge j hj
      let w : E := (-π_v / (α j₀ - α j)) * u
      have hw_ge : HasValGe vE w δ_v := by
        have hbase_ge : HasValGe vE (-π_v / (α j₀ - α j)) δ_v := by
          right
          rw [div_eq_mul_inv, addVal_mul vE (neg_ne_zero.mpr hπv_ne) (inv_ne_zero hdiff_ne),
            CoupledAS.addVal_neg, CoupledAS.addVal_inv vE hdiff_ne, hdiff_val]
          have hle : δ_v ≤ v₀ - addVal vE (α j - α j₀) := Finset.min'_le δCands _
            (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)))
          change δ_v ≤ v₀ + -addVal vE (α j - α j₀); linarith
        have hm := CoupledAS.hasValGe_mul vE hbase_ge hu_ge; rwa [add_zero] at hm
      have hev_out : (invOutPoly j).eval u = (α j₀ - α j)⁻¹ * ∑ m ∈ Finset.range M_unif, w ^ m := by
        dsimp only [invOutPoly]; change (Polynomial.evalRingHom u) _ = _
        rw [map_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X, w, mul_pow]; ring
      have hdiff_eq : (y - α j)⁻¹ - (invOutPoly j).eval u = (y - α j)⁻¹ * w ^ M_unif := by
        rw [hev_out]
        have hgeom := geom_sum_mul_neg w M_unif
        have h1w : 1 - w = (y - α j) / (α j₀ - α j) := by dsimp only [w, y]; field_simp [hdiff_ne]; ring
        have h1w_ne : 1 - w ≠ 0 := by rw [h1w]; exact div_ne_zero hyj_ne hdiff_ne
        have hsum_eq : ∑ m ∈ Finset.range M_unif, w ^ m = (1 - w ^ M_unif) / (1 - w) := eq_div_of_mul_eq h1w_ne hgeom
        rw [hsum_eq, h1w]; field_simp [hyj_ne, hdiff_ne]; ring
      have hdiff_gt : HasValGt vE ((y - α j)⁻¹ - (invOutPoly j).eval u) (MQ_of (i, j)) := by
        rw [hdiff_eq]
        have hm := CoupledAS.hasValGe_mul vE hinv_y_ge (CoupledAS.hasValGe_pow vE hw_ge M_unif)
        rcases hm with h0 | hval
        · exact Or.inl h0
        · right; linarith
      have hinvOut_ge : HasValGe vE ((invOutPoly j).eval u) (-B_v) := by
        have hrew : (invOutPoly j).eval u = (y - α j)⁻¹ - ((y - α j)⁻¹ - (invOutPoly j).eval u) := by ring
        rw [hrew]
        exact CoupledAS.hasValGe_sub vE hinv_y_ge
          (hasValGt_imp_hasValGe vE (hasValGt_mono vE (by linarith [hMQ_nn (i, j)]) hdiff_gt))
      exact hMQ_spec (i, j) _ _ hinv_y_ge hinvOut_ge hdiff_gt
    · apply hasValGt_sum; intro s hs
      apply hasValGt_sum; intro j hj
      have hMQ_le : MQ_of (i, j) ≤ M_max := Finset.le_max' S_M _
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))
      have ⟨hus_ne, hus_val⟩ := hu_sep s hs
      have hgt_sj := (Finset.mem_filter.mp hj).2
      have hgt_js : HasValGt vE (β j - β s) 0 := by
        have hrew : β j - β s = -(β s - β j) := by ring
        rw [hrew]; exact hasValGt_neg vE hgt_sj
      have huj_rew : u - β j = (u - β s) + (-(β j - β s)) := by ring
      have ⟨huj_ne, _⟩ := addVal_add_eq_of_hasValGt vE hus_ne (y := -(β j - β s))
        (by rw [hus_val]; exact hasValGt_neg vE hgt_js)
      rw [← huj_rew] at huj_ne
      have hyj_eq : y - α j = π_v * (u - β j) := by dsimp only [y, β]; field_simp [hπv_ne]; ring
      have hinv_y_ge := hinv_in_ge s hs j hj
      let w : E := (β j - β s) * (u - β s)⁻¹
      have hev_in : (invInPoly s j).eval (u - β s)⁻¹ =
          π_v⁻¹ * (u - β s)⁻¹ * ∑ m ∈ Finset.range M_unif, w ^ m := by
        dsimp only [invInPoly]; change (Polynomial.evalRingHom (u - β s)⁻¹) _ = _
        rw [map_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X, w, mul_pow]; rw [pow_succ]; ring
      have hdiff_eq : (y - α j)⁻¹ - (invInPoly s j).eval (u - β s)⁻¹ = (y - α j)⁻¹ * w ^ M_unif := by
        rw [hev_in, hyj_eq]
        have hgeom := geom_sum_mul_neg w M_unif
        have h1w : 1 - w = (u - β j) * (u - β s)⁻¹ := by
          dsimp only [w]
          have h1 : (u - β s) * (u - β s)⁻¹ = 1 := mul_inv_cancel₀ hus_ne
          calc 1 - (β j - β s) * (u - β s)⁻¹
              = (u - β s) * (u - β s)⁻¹ - (β j - β s) * (u - β s)⁻¹ := by rw [h1]
            _ = (u - β j) * (u - β s)⁻¹ := by ring
        have h1w_ne : 1 - w ≠ 0 := by rw [h1w]; exact mul_ne_zero huj_ne (inv_ne_zero hus_ne)
        have hsum_eq : ∑ m ∈ Finset.range M_unif, w ^ m = (1 - w ^ M_unif) / (1 - w) := eq_div_of_mul_eq h1w_ne hgeom
        rw [hsum_eq, h1w]
        have hcalc : (π_v * (u - β j))⁻¹ - π_v⁻¹ * (u - β s)⁻¹ * ((1 - w ^ M_unif) / ((u - β j) * (u - β s)⁻¹)) =
            (π_v * (u - β j))⁻¹ * w ^ M_unif := by
          have h1 : (π_v * (u - β j))⁻¹ = π_v⁻¹ * (u - β j)⁻¹ := mul_inv π_v (u - β j)
          have h2 : (1 - w ^ M_unif) / ((u - β j) * (u - β s)⁻¹) =
              (1 - w ^ M_unif) * (u - β j)⁻¹ * (u - β s) := by
            rw [div_eq_mul_inv, mul_inv, inv_inv, mul_assoc]
          rw [h1, h2]
          have hcancel : (u - β s)⁻¹ * (u - β s) = 1 := inv_mul_cancel₀ hus_ne
          calc π_v⁻¹ * (u - β j)⁻¹ - π_v⁻¹ * (u - β s)⁻¹ * ((1 - w ^ M_unif) * (u - β j)⁻¹ * (u - β s))
              = π_v⁻¹ * (u - β j)⁻¹ - π_v⁻¹ * (u - β j)⁻¹ * (1 - w ^ M_unif) * ((u - β s)⁻¹ * (u - β s)) := by ring
            _ = π_v⁻¹ * (u - β j)⁻¹ - π_v⁻¹ * (u - β j)⁻¹ * (1 - w ^ M_unif) * 1 := by rw [hcancel]
            _ = π_v⁻¹ * (u - β j)⁻¹ * w ^ M_unif := by ring
        exact hcalc
      have hw_ge : HasValGe vE w δ_v := by
        dsimp only [w]
        by_cases h0 : β j - β s = 0
        · rw [h0, zero_mul]; exact Or.inl rfl
        · right
          rw [addVal_mul vE h0 (inv_ne_zero hus_ne), CoupledAS.addVal_inv vE hus_ne, hus_val, neg_zero, add_zero]
          exact Finset.min'_le δCands _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, h0⟩, rfl⟩⟩)))
      have hdiff_gt : HasValGt vE ((y - α j)⁻¹ - (invInPoly s j).eval (u - β s)⁻¹) (MQ_of (i, j)) := by
        rw [hdiff_eq]
        have hm := CoupledAS.hasValGe_mul vE hinv_y_ge (CoupledAS.hasValGe_pow vE hw_ge M_unif)
        rcases hm with h0 | hval
        · exact Or.inl h0
        · right; linarith
      have hinvIn_ge : HasValGe vE ((invInPoly s j).eval (u - β s)⁻¹) (-B_v) := by
        have hrew : (invInPoly s j).eval (u - β s)⁻¹ = (y - α j)⁻¹ - ((y - α j)⁻¹ - (invInPoly s j).eval (u - β s)⁻¹) := by ring
        rw [hrew]
        exact CoupledAS.hasValGe_sub vE hinv_y_ge
          (hasValGt_imp_hasValGe vE (hasValGt_mono vE (by linarith [hMQ_nn (i, j)]) hdiff_gt))
      exact hMQ_spec (i, j) _ _ hinv_y_ge hinvIn_ge hdiff_gt

end GlobalRat1Wn

section VertexSpherePureE

/-! Pure-`E` Gauss-residue rigidity helpers + inductive `V`-shift peeling for ALL Witt lengths `n ≥ 1`. -/

private lemma exists_finite_bad_balls_of_gauss_unit
    {E : Type*} [Field E] (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (N : Polynomial E) (hN_int : ∀ d, HasValGe vE (N.coeff d) 0)
    (hN_unit : ∃ d, N.coeff d ≠ 0 ∧ addVal vE (N.coeff d) = 0) :
    ∃ Bad : Finset E, ∀ u : E, HasValGe vE u 0 → HasValGt vE (N.eval u) 0 →
      ∃ b ∈ Bad, HasValGt vE (u - b) 0 := by
  classical
  induction hn : N.natDegree using Nat.strong_induction_on generalizing N with
  | ind deg ih =>
    by_cases hex : ∃ u₀ : E, HasValGe vE u₀ 0 ∧ HasValGt vE (N.eval u₀) 0
    · obtain ⟨u₀, hu₀_ge, hu₀_gt⟩ := hex
      have hdeg_pos : 1 ≤ N.natDegree := by
        by_contra hlt
        have h0 : N.natDegree = 0 := by omega
        obtain ⟨d, hd_ne, hd_val⟩ := hN_unit
        have hd_le : d ≤ 0 := h0 ▸ Polynomial.le_natDegree_of_ne_zero hd_ne
        have hd0 : d = 0 := Nat.eq_zero_of_le_zero hd_le
        subst hd0
        have hN_C : N = Polynomial.C (N.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
        have hev : N.eval u₀ = N.coeff 0 := by conv_lhs => rw [hN_C]; simp
        rw [hev] at hu₀_gt
        have hgt := hu₀_gt.resolve_left hd_ne
        linarith
      set Q : Polynomial E := N /ₘ (Polynomial.X - Polynomial.C u₀)
      have hN_div : N = Polynomial.C (N.eval u₀) + (Polynomial.X - Polynomial.C u₀) * Q := by
        have h1 := Polynomial.modByMonic_add_div N (Polynomial.X - Polynomial.C u₀)
        rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at h1
        exact h1.symm
      have hcoeff_succ : ∀ d : ℕ, N.coeff (d + 1) = Q.coeff d - u₀ * Q.coeff (d + 1) := fun d => by
        conv_lhs => rw [hN_div]
        rw [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add, sub_mul, Polynomial.coeff_sub,
          Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      have hcoeff_zero : N.coeff 0 = N.eval u₀ - u₀ * Q.coeff 0 := by
        conv_lhs => rw [hN_div]
        rw [Polynomial.coeff_add, Polynomial.coeff_C_zero, sub_mul, Polynomial.coeff_sub,
          Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul]; ring
      have hQ_deg_lt : Q.natDegree < deg := by
        rw [← hn]
        by_cases hQ0 : Q = 0
        · rw [hQ0, Polynomial.natDegree_zero]; omega
        · have hX_ne : (Polynomial.X - Polynomial.C u₀ : Polynomial E) ≠ 0 := Polynomial.X_sub_C_ne_zero u₀
          have hmul_deg : ((Polynomial.X - Polynomial.C u₀) * Q).natDegree = 1 + Q.natDegree := by
            rw [Polynomial.natDegree_mul hX_ne hQ0, Polynomial.natDegree_X_sub_C]
          have hN_eq_deg : N.natDegree = ((Polynomial.X - Polynomial.C u₀) * Q).natDegree := by
            conv_lhs => rw [hN_div]
            rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt]
            rw [Polynomial.natDegree_C, hmul_deg]; omega
          omega
      have hQ_int : ∀ d : ℕ, HasValGe vE (Q.coeff d) 0 := by
        have hdown : ∀ k : ℕ, HasValGe vE (Q.coeff (Q.natDegree + 1 - k)) 0 := by
          intro k
          induction k with
          | zero =>
            rw [Nat.sub_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)]
            exact Or.inl rfl
          | succ k ihk =>
            by_cases hle : k + 1 ≤ Q.natDegree + 1
            · set d := Q.natDegree + 1 - (k + 1)
              have hd1 : d + 1 = Q.natDegree + 1 - k := by omega
              have hrec : Q.coeff d = N.coeff (d + 1) + u₀ * Q.coeff (d + 1) := by
                have h := hcoeff_succ d; linear_combination -h
              rw [hrec, hd1]
              have hmul := CoupledAS.hasValGe_mul vE hu₀_ge ihk
              rw [add_zero] at hmul
              exact CoupledAS.hasValGe_add vE (hN_int _) hmul
            · have h0 : Q.natDegree + 1 - (k + 1) = 0 := by omega
              have h0' : Q.natDegree + 1 - k = 0 := by omega
              rw [h0]; rwa [h0'] at ihk
        intro d
        by_cases hlt : Q.natDegree < d
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]; exact Or.inl rfl
        · have heq : d = Q.natDegree + 1 - (Q.natDegree + 1 - d) := by omega
          rw [heq]; exact hdown (Q.natDegree + 1 - d)
      have hQ_unit : ∃ d, Q.coeff d ≠ 0 ∧ addVal vE (Q.coeff d) = 0 := by
        by_contra hno; push Not at hno
        have hQ_gt : ∀ d : ℕ, HasValGt vE (Q.coeff d) 0 := fun d => by
          by_cases hc0 : Q.coeff d = 0
          · exact Or.inl hc0
          · right
            have hge := (hQ_int d).resolve_left hc0
            exact lt_of_le_of_ne hge (Ne.symm (hno d hc0))
        obtain ⟨d, hd_ne, hd_val⟩ := hN_unit
        have hNd_gt : HasValGt vE (N.coeff d) 0 := by
          cases d with
          | zero =>
            rw [hcoeff_zero]
            have hm := hasValGt_mul_of_ge_gt vE hu₀_ge (hQ_gt 0)
            rw [add_zero] at hm
            exact hasValGt_sub vE hu₀_gt hm
          | succ k =>
            rw [hcoeff_succ k]
            have hm := hasValGt_mul_of_ge_gt vE hu₀_ge (hQ_gt (k + 1))
            rw [add_zero] at hm
            exact hasValGt_sub vE (hQ_gt k) hm
        have hgt := hNd_gt.resolve_left hd_ne
        linarith
      obtain ⟨Bad_Q, hBad_Q⟩ := ih Q.natDegree hQ_deg_lt Q hQ_int hQ_unit rfl
      refine ⟨insert u₀ Bad_Q, fun u hu_ge hu_gt => ?_⟩
      have hprod_eq : (u - u₀) * Q.eval u = N.eval u - N.eval u₀ := by
        have h1 := congrArg (Polynomial.eval u) hN_div
        simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
          Polynomial.eval_sub, Polynomial.eval_X] at h1
        linear_combination -h1
      have hprod_gt : HasValGt vE ((u - u₀) * Q.eval u) 0 := by
        rw [hprod_eq]; exact hasValGt_sub vE hu_gt hu₀_gt
      have huu₀_ge : HasValGe vE (u - u₀) 0 := CoupledAS.hasValGe_sub vE hu_ge hu₀_ge
      have hQu_ge : HasValGe vE (Q.eval u) 0 := by
        rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
        apply hasValGe_sum; intro d _
        have hp : HasValGe vE (u ^ d) 0 := by simpa using CoupledAS.hasValGe_pow vE hu_ge d
        have hm := CoupledAS.hasValGe_mul vE (hQ_int d) hp
        simpa using hm
      by_cases h1 : HasValGt vE (u - u₀) 0
      · exact ⟨u₀, Finset.mem_insert_self u₀ Bad_Q, h1⟩
      · have hQu_gt : HasValGt vE (Q.eval u) 0 := by
          by_contra h2
          have hne1 : u - u₀ ≠ 0 := fun h0 => h1 (Or.inl h0)
          have hne2 : Q.eval u ≠ 0 := fun h0 => h2 (Or.inl h0)
          have hv1 : addVal vE (u - u₀) = 0 :=
            le_antisymm (not_lt.mp fun hgt => h1 (Or.inr hgt)) (huu₀_ge.resolve_left hne1)
          have hv2 : addVal vE (Q.eval u) = 0 :=
            le_antisymm (not_lt.mp fun hgt => h2 (Or.inr hgt)) (hQu_ge.resolve_left hne2)
          have hp_gt := hprod_gt.resolve_left (mul_ne_zero hne1 hne2)
          rw [addVal_mul vE hne1 hne2, hv1, hv2, add_zero] at hp_gt
          exact lt_irrefl 0 hp_gt
        obtain ⟨b, hb_mem, hb_gt⟩ := hBad_Q u hu_ge hQu_gt
        exact ⟨b, Finset.mem_insert_of_mem hb_mem, hb_gt⟩
    · push Not at hex
      exact ⟨∅, fun u hu_ge hu_gt => (hex u hu_ge hu_gt).elim⟩

private lemma addVal_asReduce_coeff_one_of_strict_dom
    {E : Type*} [Field E] (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP E p] [PerfectRing E p]
    (T : Polynomial E) {lam : ℝ} (hlam : 0 < lam)
    (hT_ge : ∀ m : ℕ, 1 ≤ m → HasValGe vE (T.coeff m) (-lam))
    (hT1_ne : T.coeff 1 ≠ 0) (hT1_val : addVal vE (T.coeff 1) = -lam) :
    (asReduce p T).coeff 1 ≠ 0 ∧ addVal vE ((asReduce p T).coeff 1) = -lam := by
  classical
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  have hred_c1 : (asReduce p T).coeff 1 =
      T.coeff 1 + ∑ n ∈ T.support.erase 1,
        (Polynomial.monomial (splitP p n).2 (frobInv p (splitP p n).1 (T.coeff n))).coeff 1 := by
    unfold asReduce
    rw [coeff_finset_sum]
    have h1_mem : 1 ∈ T.support := Polynomial.mem_support_iff.mpr hT1_ne
    rw [← Finset.add_sum_erase T.support _ h1_mem]
    congr 1
    have hsp1 : splitP p 1 = (0, 1) :=
      splitP_unique p Nat.one_ne_zero (Nat.Prime.not_dvd_one (Fact.out : Nat.Prime p)) (by ring)
    rw [hsp1, frobInv_zero, Polynomial.coeff_monomial_same]
  have hrest_gt : HasValGt vE (∑ n ∈ T.support.erase 1,
      (Polynomial.monomial (splitP p n).2 (frobInv p (splitP p n).1 (T.coeff n))).coeff 1) (-lam) := by
    apply hasValGt_sum; intro n hn
    have hn1 : n ≠ 1 := (Finset.mem_erase.mp hn).1
    have hn_supp : n ∈ T.support := (Finset.mem_erase.mp hn).2
    by_cases hsp2 : (splitP p n).2 = 1
    · rw [hsp2, Polynomial.coeff_monomial_same]
      have hn0 : n ≠ 0 := by
        intro h0; subst h0
        have : (splitP p 0).2 = 0 := by rw [splitP_zero]
        omega
      have hspec := (splitP_spec p n).1
      have he_pos : 1 ≤ (splitP p n).1 := by
        by_contra hlt
        have he0 : (splitP p n).1 = 0 := by omega
        rw [he0, hsp2, pow_zero, mul_one] at hspec
        exact hn1 hspec
      set e := (splitP p n).1
      by_cases hfn0 : frobInv p e (T.coeff n) = 0
      · exact Or.inl hfn0
      · right
        have hcn0 : T.coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn_supp
        have hpow_eq : (frobInv p e (T.coeff n)) ^ (p ^ e) = T.coeff n := frobInv_pow_p_iter p e (T.coeff n)
        have hval_pow : ((p ^ e : ℕ) : ℝ) * addVal vE (frobInv p e (T.coeff n)) = addVal vE (T.coeff n) := by
          rw [← CoupledAS.addVal_pow vE hfn0 (p ^ e), hpow_eq]
        have hcn_ge : -lam ≤ addVal vE (T.coeff n) := (hT_ge n (Nat.pos_of_ne_zero hn0)).resolve_left hcn0
        have hpe_gt1 : (1 : ℝ) < ((p ^ e : ℕ) : ℝ) := by
          have : 1 < p ^ e := one_lt_pow₀ (Fact.out : Nat.Prime p).one_lt (by omega)
          exact_mod_cast this
        nlinarith
    · rw [Polynomial.coeff_monomial_of_ne _ (Ne.symm hsp2)]; exact Or.inl rfl
  rw [hred_c1]
  have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt vE hT1_ne
    (y := ∑ n ∈ T.support.erase 1, (Polynomial.monomial (splitP p n).2 (frobInv p (splitP p n).1 (T.coeff n))).coeff 1)
    (by rwa [hT1_val])
  exact ⟨hne, by rw [hval, hT1_val]⟩

private noncomputable def polyKeepUnit {E : Type*} [Field E]
    (vE : Valuation E (WithZero (Multiplicative ℝ))) (R : Polynomial E) : Polynomial E := by
  classical
  exact ∑ d ∈ R.support, if addVal vE (R.coeff d) = 0 then Polynomial.monomial d (R.coeff d) else 0

private lemma polyKeepUnit_coeff {E : Type*} [Field E]
    (vE : Valuation E (WithZero (Multiplicative ℝ))) (R : Polynomial E) (d : ℕ) :
    letI := Classical.decEq E; letI := Classical.decEq ℝ
    (polyKeepUnit vE R).coeff d = if R.coeff d ≠ 0 ∧ addVal vE (R.coeff d) = 0 then R.coeff d else 0 := by
  classical
  unfold polyKeepUnit; rw [coeff_finset_sum]
  by_cases hmem : d ∈ R.support
  · rw [Finset.sum_eq_single d]
    · have hd_ne : R.coeff d ≠ 0 := Polynomial.mem_support_iff.mp hmem
      split_ifs with h1 h2 h2
      · rw [Polynomial.coeff_monomial_same]
      · exact (h2 ⟨hd_ne, h1⟩).elim
      · exact (h1 h2.2).elim
      · simp
    · intro k _ hkd
      split_ifs
      · rw [Polynomial.coeff_monomial_of_ne _ (Ne.symm hkd)]
      · simp
    · intro h; exact (h hmem).elim
  · have hd0 : R.coeff d = 0 := Polynomial.notMem_support_iff.mp hmem
    simp only [hd0, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
    apply Finset.sum_eq_zero; intro k hk
    have hkd : k ≠ d := fun h => hmem (h ▸ hk)
    split_ifs
    · rw [Polynomial.coeff_monomial_of_ne _ (Ne.symm hkd)]
    · simp

private lemma poly_mul_int {E : Type*} [Field E]
    (vE : Valuation E (WithZero (Multiplicative ℝ))) (A B : Polynomial E)
    (hA : ∀ d, HasValGe vE (A.coeff d) 0) (hB : ∀ d, HasValGe vE (B.coeff d) 0) :
    ∀ d, HasValGe vE ((A * B).coeff d) 0 := fun d => by
  rw [Polynomial.coeff_mul]
  apply hasValGe_sum; intro x _
  have hm := CoupledAS.hasValGe_mul vE (hA x.1) (hB x.2); rwa [add_zero] at hm

private lemma poly_pow_int {E : Type*} [Field E]
    (vE : Valuation E (WithZero (Multiplicative ℝ))) (A : Polynomial E) (m : ℕ)
    (hA : ∀ d, HasValGe vE (A.coeff d) 0) :
    ∀ d, HasValGe vE ((A ^ m).coeff d) 0 := by
  induction m with
  | zero =>
    intro d; rw [pow_zero, Polynomial.coeff_one]
    split_ifs
    · exact Or.inr (le_of_eq (addVal_one vE).symm)
    · exact Or.inl rfl
  | succ m ihm => rw [pow_succ]; exact poly_mul_int vE _ _ ihm hA

private lemma poly_prod_int {E : Type*} [Field E]
    (vE : Valuation E (WithZero (Multiplicative ℝ))) {ι : Type*} (S : Finset ι) (g : ι → Polynomial E)
    (hg : ∀ i ∈ S, ∀ d, HasValGe vE ((g i).coeff d) 0) :
    ∀ d, HasValGe vE ((∏ i ∈ S, g i).coeff d) 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro d; rw [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs
    · exact Or.inr (le_of_eq (addVal_one vE).symm)
    · exact Or.inl rfl
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    exact poly_mul_int vE _ _ (hg a (Finset.mem_insert_self a S))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private lemma nat_hasValGe_zero {E : Type*} [Field E]
    (vE : Valuation E (WithZero (Multiplicative ℝ))) (m : ℕ) : HasValGe vE (m : E) 0 := by
  induction m with
  | zero => simp [HasValGe]
  | succ m ihm =>
    rw [Nat.cast_succ]; exact CoupledAS.hasValGe_add vE ihm (Or.inr (le_of_eq (addVal_one vE).symm))

private lemma nat_addVal_zero_of_not_dvd {E : Type*} [Field E]
    (vE : Valuation E (WithZero (Multiplicative ℝ))) (p : ℕ) [Fact p.Prime] [CharP E p]
    (m : ℕ) (hnd : ¬ p ∣ m) : (m : E) ≠ 0 ∧ addVal vE (m : E) = 0 := by
  have hne : (m : E) ≠ 0 := fun h0 => hnd ((CharP.cast_eq_zero_iff E p m).mp h0)
  have hge := (nat_hasValGe_zero vE m).resolve_left hne
  have hpow : ∀ k : ℕ, ((k : E)) ^ p = (k : E) := fun k => by
    induction k with
    | zero => simp [zero_pow (Fact.out : Nat.Prime p).ne_zero]
    | succ k ihk => rw [Nat.cast_succ, add_pow_char, ihk, one_pow]
  have hp_val : (p : ℝ) * addVal vE (m : E) = addVal vE (m : E) := by
    rw [← CoupledAS.addVal_pow vE hne p, hpow m]
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  exact ⟨hne, by nlinarith⟩

private lemma vertex_sphere_deriv_bad_balls
    {E : Type*} [Field E] (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP E p]
    {r : ℕ} (Reps : Finset (Fin r)) (β : Fin r → E)
    (hβ_ge : ∀ s ∈ Reps, HasValGe vE (β s) 0)
    (hReps_sep : ∀ s₁ ∈ Reps, ∀ s₂ ∈ Reps, s₁ ≠ s₂ → β s₁ - β s₂ ≠ 0 ∧ addVal vE (β s₁ - β s₂) = 0)
    (P_star : Polynomial E) (Q_star : Fin r → Polynomial E)
    (hPstar_int : ∀ d, HasValGe vE (P_star.coeff d) 0)
    (hQstar_int : ∀ s ∈ Reps, ∀ d, HasValGe vE ((Q_star s).coeff d) 0)
    (hPstar_dvd : ∀ d, p ∣ d → P_star.coeff d = 0)
    (hQstar_dvd : ∀ s d, p ∣ d → (Q_star s).coeff d = 0)
    (hunit_att : (∃ d, P_star.coeff d = 1) ∨ (∃ s ∈ Reps, ∃ d, (Q_star s).coeff d = 1)) :
    ∃ Bad : Finset E, ∀ u₀ : E, HasValGe vE u₀ 0 →
      (∀ s ∈ Reps, u₀ - β s ≠ 0 ∧ addVal vE (u₀ - β s) = 0) →
      (∀ b ∈ Bad, ¬ HasValGt vE (u₀ - b) 0) →
      let a1_star : E := (Polynomial.derivative P_star).eval u₀ -
        ∑ s ∈ Reps, ∑ d ∈ (Q_star s).support, (d : E) * (Q_star s).coeff d * ((u₀ - β s)⁻¹) ^ (d + 1)
      a1_star ≠ 0 ∧ addVal vE a1_star = 0 := by
  classical
  set P_dom : Polynomial E := polyKeepUnit vE P_star
  set Q_dom : Fin r → Polynomial E := fun s => polyKeepUnit vE (Q_star s)
  have hPdom_dvd : ∀ d, p ∣ d → P_dom.coeff d = 0 := fun d hd => by
    dsimp only [P_dom]; rw [polyKeepUnit_coeff]; split_ifs with h
    · exfalso; exact h.1 (hPstar_dvd d hd)
    · rfl
  have hQdom_dvd : ∀ s d, p ∣ d → (Q_dom s).coeff d = 0 := fun s d hd => by
    dsimp only [Q_dom]; rw [polyKeepUnit_coeff]; split_ifs with h
    · exfalso; exact h.1 (hQstar_dvd s d hd)
    · rfl
  have hPdom_unit : ∀ d, P_dom.coeff d ≠ 0 → addVal vE (P_dom.coeff d) = 0 := fun d hd => by
    dsimp only [P_dom] at hd ⊢; rw [polyKeepUnit_coeff] at hd ⊢; split_ifs at hd ⊢ with h
    · exact h.2
    · exact (hd rfl).elim
  have hQdom_unit : ∀ s d, (Q_dom s).coeff d ≠ 0 → addVal vE ((Q_dom s).coeff d) = 0 := fun s d hd => by
    dsimp only [Q_dom] at hd ⊢; rw [polyKeepUnit_coeff] at hd ⊢; split_ifs at hd ⊢ with h
    · exact h.2
    · exact (hd rfl).elim
  have hPdiff_gt : ∀ d, HasValGt vE ((P_star - P_dom).coeff d) 0 := fun d => by
    dsimp only [P_dom]; rw [Polynomial.coeff_sub, polyKeepUnit_coeff]
    split_ifs with h
    · rw [sub_self]; exact Or.inl rfl
    · rw [sub_zero]
      by_cases hc0 : P_star.coeff d = 0
      · exact Or.inl hc0
      · right
        have hge := (hPstar_int d).resolve_left hc0
        exact lt_of_le_of_ne hge (Ne.symm fun h0 => h ⟨hc0, h0⟩)
  have hQdiff_gt : ∀ s ∈ Reps, ∀ d, HasValGt vE ((Q_star s - Q_dom s).coeff d) 0 := fun s hs d => by
    dsimp only [Q_dom]; rw [Polynomial.coeff_sub, polyKeepUnit_coeff]
    split_ifs with h
    · rw [sub_self]; exact Or.inl rfl
    · rw [sub_zero]
      by_cases hc0 : (Q_star s).coeff d = 0
      · exact Or.inl hc0
      · right
        have hge := (hQstar_int s hs d).resolve_left hc0
        exact lt_of_le_of_ne hge (Ne.symm fun h0 => h ⟨hc0, h0⟩)
  have hdom_nonempty : P_dom ≠ 0 ∨ ∃ s ∈ Reps, Q_dom s ≠ 0 := by
    rcases hunit_att with ⟨d, hd_eq⟩ | ⟨s, hs, d, hd_eq⟩
    · left; intro h0
      have hc : P_dom.coeff d = 0 := by rw [h0, Polynomial.coeff_zero]
      dsimp only [P_dom] at hc; rw [polyKeepUnit_coeff, hd_eq] at hc
      simp [one_ne_zero, addVal_one vE] at hc
    · right; refine ⟨s, hs, fun h0 => ?_⟩
      have hc : (Q_dom s).coeff d = 0 := by rw [h0, Polynomial.coeff_zero]
      dsimp only [Q_dom] at hc; rw [polyKeepUnit_coeff, hd_eq] at hc
      simp [one_ne_zero, addVal_one vE] at hc
  set S_act : Finset (Fin r) := Reps.filter fun s => Q_dom s ≠ 0
  set D_of : Fin r → ℕ := fun s => (Q_dom s).natDegree
  set W_poly : Polynomial E := ∏ s ∈ S_act, (Polynomial.X - Polynomial.C (β s)) ^ (D_of s + 1)
  set N_star : Polynomial E :=
    Polynomial.derivative P_dom * W_poly -
    ∑ s ∈ S_act,
      (∑ d ∈ (Q_dom s).support,
        Polynomial.C ((d : E) * (Q_dom s).coeff d) * (Polynomial.X - Polynomial.C (β s)) ^ (D_of s - d)) *
      ∏ s' ∈ S_act.erase s, (Polynomial.X - Polynomial.C (β s')) ^ (D_of s' + 1)
  have hXsub_int : ∀ s ∈ Reps, ∀ d, HasValGe vE ((Polynomial.X - Polynomial.C (β s)).coeff d) 0 := fun s hs d => by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    apply CoupledAS.hasValGe_sub vE
    · split_ifs
      · exact Or.inr (le_of_eq (addVal_one vE).symm)
      · exact Or.inl rfl
    · split_ifs
      · exact hβ_ge s hs
      · exact Or.inl rfl
  have hSact_sub : ∀ s ∈ S_act, s ∈ Reps := fun s hs => by
    change s ∈ Reps.filter _ at hs; exact (Finset.mem_filter.mp hs).1
  have hSact_ne : ∀ s ∈ S_act, Q_dom s ≠ 0 := fun s hs => by
    change s ∈ Reps.filter _ at hs; exact (Finset.mem_filter.mp hs).2
  have hW_int : ∀ d, HasValGe vE (W_poly.coeff d) 0 :=
    poly_prod_int vE S_act (fun s => (Polynomial.X - Polynomial.C (β s)) ^ (D_of s + 1))
      (fun s hs => poly_pow_int vE (Polynomial.X - Polynomial.C (β s)) (D_of s + 1) (hXsub_int s (hSact_sub s hs)))
  have hPdom_der_int : ∀ k, HasValGe vE ((Polynomial.derivative P_dom).coeff k) 0 := fun k => by
    rw [Polynomial.coeff_derivative, ← Nat.cast_succ]
    have hPd : HasValGe vE (P_dom.coeff (k + 1)) 0 := by
      by_cases hc0 : P_dom.coeff (k + 1) = 0
      · exact Or.inl hc0
      · exact Or.inr (le_of_eq (hPdom_unit _ hc0).symm)
    have hm := CoupledAS.hasValGe_mul vE hPd (nat_hasValGe_zero vE (k + 1)); rwa [add_zero] at hm
  have hN_int : ∀ d, HasValGe vE (N_star.coeff d) 0 := fun d => by
    dsimp only [N_star]
    rw [Polynomial.coeff_sub]
    apply CoupledAS.hasValGe_sub vE (poly_mul_int vE _ _ hPdom_der_int hW_int d)
    rw [coeff_finset_sum]; apply hasValGe_sum; intro s hs
    apply poly_mul_int vE _ _
    · intro k; rw [coeff_finset_sum]; apply hasValGe_sum; intro m _
      rw [Polynomial.coeff_C_mul]
      have hQd : HasValGe vE ((Q_dom s).coeff m) 0 := by
        by_cases hc0 : (Q_dom s).coeff m = 0
        · exact Or.inl hc0
        · exact Or.inr (le_of_eq (hQdom_unit s m hc0).symm)
      have hm1 := CoupledAS.hasValGe_mul vE (nat_hasValGe_zero vE m) hQd; rw [add_zero] at hm1
      have hm2 := CoupledAS.hasValGe_mul vE hm1
        (poly_pow_int vE (Polynomial.X - Polynomial.C (β s)) (D_of s - m) (hXsub_int s (hSact_sub s hs)) k)
      rwa [add_zero] at hm2
    · exact poly_prod_int vE (S_act.erase s) (fun s' => (Polynomial.X - Polynomial.C (β s')) ^ (D_of s' + 1))
        (fun s' hs' => poly_pow_int vE (Polynomial.X - Polynomial.C (β s')) (D_of s' + 1)
          (hXsub_int s' (hSact_sub s' (Finset.mem_erase.mp hs').2)))
  have hN_unit : ∃ d, N_star.coeff d ≠ 0 ∧ addVal vE (N_star.coeff d) = 0 := by
    by_contra hno; push Not at hno
    have hN_gt : ∀ d, HasValGt vE (N_star.coeff d) 0 := fun d => by
      by_cases hc0 : N_star.coeff d = 0
      · exact Or.inl hc0
      · right; exact lt_of_le_of_ne ((hN_int d).resolve_left hc0) (Ne.symm (hno d hc0))
    by_cases hS : S_act.Nonempty
    · obtain ⟨s₀, hs₀⟩ := hS
      have hs₀_rep : s₀ ∈ Reps := hSact_sub s₀ hs₀
      have hQ0_ne : Q_dom s₀ ≠ 0 := hSact_ne s₀ hs₀
      have hD0_lc : (Q_dom s₀).coeff (D_of s₀) ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0_ne
      have hD0_ndvd : ¬ p ∣ D_of s₀ := fun hdvd => hD0_lc (hQdom_dvd s₀ _ hdvd)
      have hN_ev_s0 : N_star.eval (β s₀) =
          -((D_of s₀ : E) * (Q_dom s₀).coeff (D_of s₀) *
            ∏ s' ∈ S_act.erase s₀, (β s₀ - β s') ^ (D_of s' + 1)) := by
        dsimp only [N_star, W_poly]
        rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_prod]
        have hW0 : ∏ s ∈ S_act, ((Polynomial.X - Polynomial.C (β s)) ^ (D_of s + 1)).eval (β s₀) = 0 :=
          Finset.prod_eq_zero hs₀ (by simp [zero_pow (Nat.succ_ne_zero _)])
        rw [hW0, mul_zero, zero_sub]; congr 1
        change (Polynomial.evalRingHom (β s₀)) _ = _
        rw [map_sum, Finset.sum_eq_single s₀]
        · rw [map_mul, map_sum, map_prod]
          simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]
          congr 1
          have hD0_mem : D_of s₀ ∈ (Q_dom s₀).support := Polynomial.mem_support_iff.mpr hD0_lc
          rw [Finset.sum_eq_single (D_of s₀)]
          · simp
          · intro d hd hdne
            have hd_le : d ≤ D_of s₀ := Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hd)
            have hpos : D_of s₀ - d ≠ 0 := by omega
            simp [zero_pow hpos]
          · intro h; exact (h hD0_mem).elim
        · intro s _ hsne
          simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_prod,
            Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          have h0 : ∏ s' ∈ S_act.erase s, (β s₀ - β s') ^ (D_of s' + 1) = 0 :=
            Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hsne, hs₀⟩) (by simp [zero_pow (Nat.succ_ne_zero _)])
          rw [h0, mul_zero]
        · intro h; exact (h hs₀).elim
      have hprod_unit : (∏ s' ∈ S_act.erase s₀, (β s₀ - β s') ^ (D_of s' + 1)) ≠ 0 ∧
          addVal vE (∏ s' ∈ S_act.erase s₀, (β s₀ - β s') ^ (D_of s' + 1)) = 0 := by
        have hind : ∀ T : Finset (Fin r), (∀ s' ∈ T, s' ∈ Reps ∧ s' ≠ s₀) →
            (∏ s' ∈ T, (β s₀ - β s') ^ (D_of s' + 1)) ≠ 0 ∧
            addVal vE (∏ s' ∈ T, (β s₀ - β s') ^ (D_of s' + 1)) = 0 := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro _; exact ⟨one_ne_zero, addVal_one vE⟩
          | insert a T ha ih =>
            intro hT
            rw [Finset.prod_insert ha]
            have ⟨ha_rep, ha_ne⟩ := hT a (Finset.mem_insert_self a T)
            have ⟨hd_ne, hd_val⟩ := hReps_sep s₀ hs₀_rep a ha_rep ha_ne.symm
            have ⟨hT_ne, hT_val⟩ := ih fun s' hs' => hT s' (Finset.mem_insert_of_mem hs')
            refine ⟨mul_ne_zero (pow_ne_zero _ hd_ne) hT_ne, ?_⟩
            rw [addVal_mul vE (pow_ne_zero _ hd_ne) hT_ne, CoupledAS.addVal_pow vE hd_ne, hd_val, hT_val]; ring
        exact hind (S_act.erase s₀) fun s' hs' =>
          ⟨hSact_sub s' (Finset.mem_erase.mp hs').2, (Finset.mem_erase.mp hs').1⟩
      have ⟨hD_ne, hD_val⟩ := nat_addVal_zero_of_not_dvd vE p (D_of s₀) hD0_ndvd
      have hlc_val := hQdom_unit s₀ (D_of s₀) hD0_lc
      have hEv_ne : N_star.eval (β s₀) ≠ 0 := by
        rw [hN_ev_s0]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hD_ne hD0_lc) hprod_unit.1)
      have hEv_val : addVal vE (N_star.eval (β s₀)) = 0 := by
        rw [hN_ev_s0, CoupledAS.addVal_neg, addVal_mul vE (mul_ne_zero hD_ne hD0_lc) hprod_unit.1,
          addVal_mul vE hD_ne hD0_lc, hD_val, hlc_val, hprod_unit.2]; ring
      have hEv_gt : HasValGt vE (N_star.eval (β s₀)) 0 := by
        rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
        apply hasValGt_sum; intro d _
        have hm := hasValGt_mul_of_gt_ge vE (hN_gt d)
          (by simpa using CoupledAS.hasValGe_pow vE (hβ_ge s₀ hs₀_rep) d)
        rwa [add_zero] at hm
      have hpos := hEv_gt.resolve_left hEv_ne; linarith
    · have hS_empty : S_act = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      have hPdom_ne : P_dom ≠ 0 := hdom_nonempty.resolve_right fun ⟨s, hs, hq⟩ =>
        (Finset.notMem_empty s) (hS_empty ▸ Finset.mem_filter.mpr ⟨hs, hq⟩)
      have hN_eq : N_star = Polynomial.derivative P_dom := by
        dsimp only [N_star, W_poly]; rw [hS_empty]; simp
      set d₀ := P_dom.natDegree
      have hd₀_lc : P_dom.coeff d₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPdom_ne
      have hd₀_ndvd : ¬ p ∣ d₀ := fun hdvd => hd₀_lc (hPdom_dvd d₀ hdvd)
      have hd₀_pos : 1 ≤ d₀ := by
        by_contra hlt; have : d₀ = 0 := by omega
        exact hd₀_ndvd (this ▸ dvd_zero p)
      have hc_eq : N_star.coeff (d₀ - 1) = P_dom.coeff d₀ * (d₀ : E) := by
        rw [hN_eq, Polynomial.coeff_derivative, ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hd₀_pos]
      have ⟨hdu_ne, hdu_val⟩ := nat_addVal_zero_of_not_dvd vE p d₀ hd₀_ndvd
      have hne : N_star.coeff (d₀ - 1) ≠ 0 := by rw [hc_eq]; exact mul_ne_zero hd₀_lc hdu_ne
      have hval : addVal vE (N_star.coeff (d₀ - 1)) = 0 := by
        rw [hc_eq, addVal_mul vE hd₀_lc hdu_ne, hPdom_unit d₀ hd₀_lc, hdu_val, add_zero]
      have hpos := (hN_gt (d₀ - 1)).resolve_left hne; linarith
  obtain ⟨Bad, hBad⟩ := exists_finite_bad_balls_of_gauss_unit vE N_star hN_int hN_unit
  refine ⟨Bad, fun u₀ hu0_ge hu0_sep hnot_bad => ?_⟩
  have hN_u0_not_gt : ¬ HasValGt vE (N_star.eval u₀) 0 := fun hgt => by
    obtain ⟨b, hb_mem, hb_gt⟩ := hBad u₀ hu0_ge hgt
    exact hnot_bad b hb_mem hb_gt
  have hN_u0_ge : HasValGe vE (N_star.eval u₀) 0 := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]; apply hasValGe_sum; intro d _
    have hm := CoupledAS.hasValGe_mul vE (hN_int d) (by simpa using CoupledAS.hasValGe_pow vE hu0_ge d)
    rwa [add_zero] at hm
  have hN_u0_ne : N_star.eval u₀ ≠ 0 := fun h0 => hN_u0_not_gt (Or.inl h0)
  have hN_u0_val : addVal vE (N_star.eval u₀) = 0 :=
    le_antisymm (not_lt.mp fun hgt => hN_u0_not_gt (Or.inr hgt)) (hN_u0_ge.resolve_left hN_u0_ne)
  have hW_u0 : W_poly.eval u₀ ≠ 0 ∧ addVal vE (W_poly.eval u₀) = 0 := by
    dsimp only [W_poly]; rw [Polynomial.eval_prod]
    have hind : ∀ T : Finset (Fin r), (∀ s ∈ T, s ∈ Reps) →
        (∏ s ∈ T, ((Polynomial.X - Polynomial.C (β s)) ^ (D_of s + 1)).eval u₀) ≠ 0 ∧
        addVal vE (∏ s ∈ T, ((Polynomial.X - Polynomial.C (β s)) ^ (D_of s + 1)).eval u₀) = 0 := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; exact ⟨one_ne_zero, addVal_one vE⟩
      | insert a T ha ih =>
        intro hT; rw [Finset.prod_insert ha]
        have ⟨ha_ne, ha_val⟩ := hu0_sep a (hT a (Finset.mem_insert_self a T))
        have ⟨hT_ne, hT_val⟩ := ih fun s hs => hT s (Finset.mem_insert_of_mem hs)
        have ha_ev : ((Polynomial.X - Polynomial.C (β a)) ^ (D_of a + 1)).eval u₀ = (u₀ - β a) ^ (D_of a + 1) := by simp
        rw [ha_ev]
        refine ⟨mul_ne_zero (pow_ne_zero _ ha_ne) hT_ne, ?_⟩
        rw [addVal_mul vE (pow_ne_zero _ ha_ne) hT_ne, CoupledAS.addVal_pow vE ha_ne, ha_val, hT_val]; ring
    exact hind S_act fun s hs => hSact_sub s hs
  let a1_dom : E := (Polynomial.derivative P_dom).eval u₀ -
    ∑ s ∈ S_act, ∑ d ∈ (Q_dom s).support, (d : E) * (Q_dom s).coeff d * ((u₀ - β s)⁻¹) ^ (d + 1)
  have ha1_dom_eq : a1_dom = N_star.eval u₀ / W_poly.eval u₀ := by
    rw [eq_div_iff hW_u0.1]
    dsimp only [a1_dom, N_star]
    rw [Polynomial.eval_sub, Polynomial.eval_mul, sub_mul]; congr 1
    change (∑ s ∈ S_act, _) * W_poly.eval u₀ = (Polynomial.evalRingHom u₀) _
    rw [Finset.sum_mul, map_sum]; apply Finset.sum_congr rfl; intro s hs
    have hW_split : W_poly.eval u₀ =
        (u₀ - β s) ^ (D_of s + 1) * ∏ s' ∈ S_act.erase s, (u₀ - β s') ^ (D_of s' + 1) := by
      dsimp only [W_poly]; rw [Polynomial.eval_prod, ← Finset.mul_prod_erase S_act _ hs]
      simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [map_mul, map_sum, map_prod]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]
    rw [hW_split, ← mul_assoc]; congr 1
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro d hd
    have ⟨hus_ne, _⟩ := hu0_sep s (hSact_sub s hs)
    have hd_le : d ≤ D_of s := Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hd)
    have hexp : D_of s + 1 = (D_of s - d) + (d + 1) := by omega
    rw [hexp, pow_add, inv_pow]; field_simp [hus_ne]; ring
  have ha1_dom_ne : a1_dom ≠ 0 := by rw [ha1_dom_eq]; exact div_ne_zero hN_u0_ne hW_u0.1
  have ha1_dom_val : addVal vE a1_dom = 0 := by
    rw [ha1_dom_eq, div_eq_mul_inv, addVal_mul vE hN_u0_ne (inv_ne_zero hW_u0.1),
      CoupledAS.addVal_inv vE hW_u0.1, hN_u0_val, hW_u0.2]; ring
  let a1_star : E := (Polynomial.derivative P_star).eval u₀ -
    ∑ s ∈ Reps, ∑ d ∈ (Q_star s).support, (d : E) * (Q_star s).coeff d * ((u₀ - β s)⁻¹) ^ (d + 1)
  have ha1_diff_gt : HasValGt vE (a1_star - a1_dom) 0 := by
    have hP_diff_gt : HasValGt vE ((Polynomial.derivative P_star).eval u₀ - (Polynomial.derivative P_dom).eval u₀) 0 := by
      rw [← Polynomial.eval_sub, ← map_sub Polynomial.derivative, Polynomial.eval_eq_sum, Polynomial.sum_def]
      apply hasValGt_sum; intro d _
      rw [Polynomial.coeff_derivative, ← Nat.cast_succ]
      have hm1 := hasValGt_mul_of_gt_ge vE (hPdiff_gt (d + 1)) (nat_hasValGe_zero vE (d + 1)); rw [add_zero] at hm1
      have hp := CoupledAS.hasValGe_pow vE hu0_ge d; rw [mul_zero] at hp
      have hm2 := hasValGt_mul_of_gt_ge vE hm1 hp
      rwa [add_zero] at hm2
    have hQ_diff_gt : HasValGt vE (
        (∑ s ∈ Reps, ∑ d ∈ (Q_star s).support, (d : E) * (Q_star s).coeff d * ((u₀ - β s)⁻¹) ^ (d + 1)) -
        (∑ s ∈ S_act, ∑ d ∈ (Q_dom s).support, (d : E) * (Q_dom s).coeff d * ((u₀ - β s)⁻¹) ^ (d + 1))) 0 := by
      have hSact_sum : ∑ s ∈ S_act, ∑ d ∈ (Q_dom s).support, (d : E) * (Q_dom s).coeff d * ((u₀ - β s)⁻¹) ^ (d + 1) =
          ∑ s ∈ Reps, ∑ d ∈ (Q_dom s).support, (d : E) * (Q_dom s).coeff d * ((u₀ - β s)⁻¹) ^ (d + 1) := by
        dsimp only [S_act]
        exact Finset.sum_subset (Finset.filter_subset _ Reps) fun s hs_rep hs => by
          have hq0 : Q_dom s = 0 := by by_contra hne; exact hs (Finset.mem_filter.mpr ⟨hs_rep, hne⟩)
          rw [hq0, Polynomial.support_zero, Finset.sum_empty]
      rw [hSact_sum, ← Finset.sum_sub_distrib]
      apply hasValGt_sum; intro s hs
      have hsupp_sub : (Q_dom s).support ⊆ (Q_star s).support := fun d hd => by
        dsimp only [Q_dom] at hd; rw [Polynomial.mem_support_iff, polyKeepUnit_coeff] at hd
        split_ifs at hd with h
        · exact Polynomial.mem_support_iff.mpr h.1
        · exact (hd rfl).elim
      have hsub_inner : (∑ d ∈ (Q_star s).support, (d : E) * (Q_star s).coeff d * ((u₀ - β s)⁻¹) ^ (d + 1)) -
          (∑ d ∈ (Q_dom s).support, (d : E) * (Q_dom s).coeff d * ((u₀ - β s)⁻¹) ^ (d + 1)) =
          ∑ d ∈ (Q_star s).support, (d : E) * ((Q_star s - Q_dom s).coeff d) * ((u₀ - β s)⁻¹) ^ (d + 1) := by
        have h1 : ∑ d ∈ (Q_dom s).support, (d : E) * (Q_dom s).coeff d * ((u₀ - β s)⁻¹) ^ (d + 1) =
            ∑ d ∈ (Q_star s).support, (d : E) * (Q_dom s).coeff d * ((u₀ - β s)⁻¹) ^ (d + 1) :=
          Finset.sum_subset hsupp_sub fun d _ hd => by rw [Polynomial.notMem_support_iff.mp hd]; ring
        rw [h1, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro d _
        rw [Polynomial.coeff_sub]; ring
      rw [hsub_inner]; apply hasValGt_sum; intro d _
      have ⟨hus_ne, hus_val⟩ := hu0_sep s hs
      have hinv_ge : HasValGe vE ((u₀ - β s)⁻¹) 0 :=
        Or.inr (by rw [CoupledAS.addVal_inv vE hus_ne, hus_val, neg_zero])
      have hm1 := hasValGt_mul_of_ge_gt vE (nat_hasValGe_zero vE d) (hQdiff_gt s hs d); rw [zero_add] at hm1
      have hp := CoupledAS.hasValGe_pow vE hinv_ge (d + 1); rw [mul_zero] at hp
      have hm2 := hasValGt_mul_of_gt_ge vE hm1 hp
      rwa [add_zero] at hm2
    have hrew : a1_star - a1_dom =
        ((Polynomial.derivative P_star).eval u₀ - (Polynomial.derivative P_dom).eval u₀) -
        ((∑ s ∈ Reps, ∑ d ∈ (Q_star s).support, (d : E) * (Q_star s).coeff d * ((u₀ - β s)⁻¹) ^ (d + 1)) -
         (∑ s ∈ S_act, ∑ d ∈ (Q_dom s).support, (d : E) * (Q_dom s).coeff d * ((u₀ - β s)⁻¹) ^ (d + 1))) := by
      dsimp only [a1_star, a1_dom]; ring
    rw [hrew]; exact hasValGt_sub vE hP_diff_gt hQ_diff_gt
  have ha1_rew : a1_star = a1_dom + (a1_star - a1_dom) := by ring
  have ⟨ha1_star_ne, ha1_star_val⟩ := addVal_add_eq_of_hasValGt vE ha1_dom_ne (y := a1_star - a1_dom) (by rw [ha1_dom_val]; exact ha1_diff_gt)
  rw [← ha1_rew] at ha1_star_ne ha1_star_val
  rw [ha1_dom_val] at ha1_star_val
  exact ⟨ha1_star_ne, ha1_star_val⟩

/-- Pure-`E` negative-coefficient Gauss-residue contradiction on a vertex sphere: if ANY reduced
fraction-decomposition coefficient of `P_tilde` or `Q_red s` has strictly negative valuation, then outside
a FINITE set `Bad` of residue balls, the rational function CANNOT be `W_1`-collapsed on `B°(u₀, 0)`! -/
theorem vertex_sphere_pureE_neg_coeff_bad_balls
    {E : Type*} [Field E] (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP E p] [PerfectRing E p]
    (hHensel_E : ∀ u : E, vE u < 1 → InWP p u)
    (hNontriv_E : ∃ π : E, π ≠ 0 ∧ vE π < 1)
    (hNotTriv_E : ∃ α₀ : E, ¬ InWP p α₀)
    {r : ℕ} (Reps : Finset (Fin r)) (β : Fin r → E)
    (hβ_ge : ∀ s ∈ Reps, HasValGe vE (β s) 0)
    (hReps_sep : ∀ s₁ ∈ Reps, ∀ s₂ ∈ Reps, s₁ ≠ s₂ → β s₁ - β s₂ ≠ 0 ∧ addVal vE (β s₁ - β s₂) = 0)
    (P_tilde : Polynomial E) (Q_red : Fin r → Polynomial E)
    (hPt_dvd : ∀ d, p ∣ d → P_tilde.coeff d = 0)
    (hQr_dvd : ∀ s d, p ∣ d → (Q_red s).coeff d = 0)
    (hNeg : (∃ d, P_tilde.coeff d ≠ 0 ∧ addVal vE (P_tilde.coeff d) < 0) ∨
            (∃ s ∈ Reps, ∃ d, (Q_red s).coeff d ≠ 0 ∧ addVal vE ((Q_red s).coeff d) < 0)) :
    ∃ Bad : Finset E, ∀ u₀ : E, HasValGe vE u₀ 0 →
      (∀ s ∈ Reps, u₀ - β s ≠ 0 ∧ addVal vE (u₀ - β s) = 0) →
      (∀ b ∈ Bad, ¬ HasValGt vE (u₀ - b) 0) →
      ¬ (∀ w : E, HasValGt vE w 0 →
          ASEq p (P_tilde.eval (u₀ + w) + ∑ s ∈ Reps, (Q_red s).eval (u₀ + w - β s)⁻¹)
                 (P_tilde.eval u₀ + ∑ s ∈ Reps, (Q_red s).eval (u₀ - β s)⁻¹)) := by
  classical
  let coeffSet : Finset E :=
    (P_tilde.support.image fun d => P_tilde.coeff d) ∪
    (Reps.biUnion fun s => (Q_red s).support.image fun d => (Q_red s).coeff d)
  let negCoeffs : Finset E := coeffSet.filter fun c => c ≠ 0 ∧ addVal vE c < 0
  have hneg : negCoeffs.Nonempty := by
    rcases hNeg with ⟨d, hd_ne, hd_lt⟩ | ⟨s, hs, d, hd_ne, hd_lt⟩
    · refine ⟨P_tilde.coeff d, Finset.mem_filter.mpr ⟨?_, hd_ne, hd_lt⟩⟩
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨d, Polynomial.mem_support_iff.mpr hd_ne, rfl⟩)
    · refine ⟨(Q_red s).coeff d, Finset.mem_filter.mpr ⟨?_, hd_ne, hd_lt⟩⟩
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image.mpr ⟨d, Polynomial.mem_support_iff.mpr hd_ne, rfl⟩⟩)
  obtain ⟨γ, hγ_mem, hγ_min⟩ := Finset.exists_min_image negCoeffs (addVal vE) hneg
  have hγ_ne : γ ≠ 0 := (Finset.mem_filter.mp hγ_mem).2.1
  have hγ_lt : addVal vE γ < 0 := (Finset.mem_filter.mp hγ_mem).2.2
  have hall_ge : ∀ c ∈ coeffSet, HasValGe vE c (addVal vE γ) := fun c hc => by
    by_cases hc0 : c = 0
    · exact Or.inl hc0
    · right
      by_cases hlt : addVal vE c < 0
      · exact hγ_min c (Finset.mem_filter.mpr ⟨hc, hc0, hlt⟩)
      · linarith
  let P_star : Polynomial E := Polynomial.C γ⁻¹ * P_tilde
  let Q_star : Fin r → Polynomial E := fun s => Polynomial.C γ⁻¹ * Q_red s
  have hPstar_int : ∀ d, HasValGe vE (P_star.coeff d) 0 := fun d => by
    dsimp only [P_star]; rw [Polynomial.coeff_C_mul]
    by_cases hd : P_tilde.coeff d = 0
    · rw [hd, mul_zero]; exact Or.inl rfl
    · have hmem : P_tilde.coeff d ∈ coeffSet :=
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨d, Polynomial.mem_support_iff.mpr hd, rfl⟩)
      have hge := (hall_ge _ hmem).resolve_left hd
      right; rw [addVal_mul vE (inv_ne_zero hγ_ne) hd, CoupledAS.addVal_inv vE hγ_ne]; linarith
  have hQstar_int : ∀ s ∈ Reps, ∀ d, HasValGe vE ((Q_star s).coeff d) 0 := fun s hs d => by
    dsimp only [Q_star]; rw [Polynomial.coeff_C_mul]
    by_cases hd : (Q_red s).coeff d = 0
    · rw [hd, mul_zero]; exact Or.inl rfl
    · have hmem : (Q_red s).coeff d ∈ coeffSet :=
        Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image.mpr ⟨d, Polynomial.mem_support_iff.mpr hd, rfl⟩⟩)
      have hge := (hall_ge _ hmem).resolve_left hd
      right; rw [addVal_mul vE (inv_ne_zero hγ_ne) hd, CoupledAS.addVal_inv vE hγ_ne]; linarith
  have hunit_att : (∃ d, P_star.coeff d = 1) ∨ (∃ s ∈ Reps, ∃ d, (Q_star s).coeff d = 1) := by
    rcases Finset.mem_union.mp (Finset.mem_filter.mp hγ_mem).1 with h1 | h2
    · obtain ⟨d, _, hd_eq⟩ := Finset.mem_image.mp h1
      exact Or.inl ⟨d, by dsimp only [P_star]; rw [Polynomial.coeff_C_mul, hd_eq, inv_mul_cancel₀ hγ_ne]⟩
    · obtain ⟨s, hs, h2'⟩ := Finset.mem_biUnion.mp h2
      obtain ⟨d, _, hd_eq⟩ := Finset.mem_image.mp h2'
      exact Or.inr ⟨s, hs, d, by dsimp only [Q_star]; rw [Polynomial.coeff_C_mul, hd_eq, inv_mul_cancel₀ hγ_ne]⟩
  obtain ⟨Bad, hBad⟩ := vertex_sphere_deriv_bad_balls vE p Reps β hβ_ge hReps_sep
    P_star Q_star hPstar_int hQstar_int
    (fun d hd => by dsimp only [P_star]; rw [Polynomial.coeff_C_mul, hPt_dvd d hd, mul_zero])
    (fun s d hd => by dsimp only [Q_star]; rw [Polynomial.coeff_C_mul, hQr_dvd s d hd, mul_zero])
    hunit_att
  refine ⟨Bad, fun u₀ hu0_ge hu0_sep hnot_bad hcol => ?_⟩
  have ha1_unit := hBad u₀ hu0_ge hu0_sep hnot_bad
  set lam : ℝ := -addVal vE γ
  have hlam_pos : 0 < lam := by dsimp only [lam]; linarith
  have hγ_val : addVal vE γ = -lam := by dsimp only [lam]; ring
  let a1_star : E := (Polynomial.derivative P_star).eval u₀ -
    ∑ s ∈ Reps, ∑ d ∈ (Q_star s).support, (d : E) * (Q_star s).coeff d * ((u₀ - β s)⁻¹) ^ (d + 1)
  have ha1_star_ne : a1_star ≠ 0 := ha1_unit.1
  have ha1_star_val : addVal vE a1_star = 0 := ha1_unit.2
  have hQr_c0 : ∀ s : Fin r, (Q_red s).coeff 0 = 0 := fun s => hQr_dvd s 0 (dvd_zero p)
  set ε_w : ℝ := lam / 2
  have hεw_pos : 0 < ε_w := by dsimp only [ε_w]; linarith
  let geom_s : Fin r → Polynomial E := fun s =>
    ∑ m ∈ Finset.range 3, Polynomial.C ((u₀ - β s)⁻¹ * (-(u₀ - β s)⁻¹) ^ m) * Polynomial.X ^ m
  let T_star : Polynomial E :=
    shiftPoly P_star u₀ + ∑ s ∈ Reps, (Q_star s).comp (geom_s s)
  let T_w : Polynomial E := Polynomial.C γ * T_star
  have hTstar_int : ∀ m, HasValGe vE (T_star.coeff m) 0 := by
    have hshift_int : ∀ m, HasValGe vE ((shiftPoly P_star u₀).coeff m) 0 := by
      dsimp only [shiftPoly]
      rw [P_star.as_sum_support, Polynomial.sum_comp]
      intro m; rw [coeff_finset_sum]; apply hasValGe_sum; intro d _
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.coeff_C_mul]
      have hp := poly_pow_int vE (Polynomial.C u₀ + Polynomial.X) d (fun k => by
        rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X]
        apply CoupledAS.hasValGe_add vE
        · split_ifs
          · exact hu0_ge
          · exact Or.inl rfl
        · split_ifs
          · exact Or.inr (le_of_eq (addVal_one vE).symm)
          · exact Or.inl rfl) m
      have hm := CoupledAS.hasValGe_mul vE (hPstar_int d) hp; rwa [add_zero] at hm
    have hgeom_int : ∀ s ∈ Reps, ∀ m, HasValGe vE ((geom_s s).coeff m) 0 := fun s hs m => by
      dsimp only [geom_s]; rw [coeff_finset_sum]; apply hasValGe_sum; intro j _
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs
      · rw [mul_one]
        have ⟨hus_ne, hus_val⟩ := hu0_sep s hs
        have hinv_ge : HasValGe vE (u₀ - β s)⁻¹ 0 :=
          Or.inr (by rw [CoupledAS.addVal_inv vE hus_ne, hus_val, neg_zero])
        have hp := CoupledAS.hasValGe_pow vE (CoupledAS.hasValGe_neg vE hinv_ge) j; rw [mul_zero] at hp
        have hm1 := CoupledAS.hasValGe_mul vE hinv_ge hp
        rwa [add_zero] at hm1
      · rw [mul_zero]; exact Or.inl rfl
    intro m; dsimp only [T_star]
    rw [Polynomial.coeff_add, coeff_finset_sum]
    apply CoupledAS.hasValGe_add vE (hshift_int m)
    apply hasValGe_sum; intro s hs
    rw [(Q_star s).as_sum_support, Polynomial.sum_comp, coeff_finset_sum]
    apply hasValGe_sum; intro d _
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp, Polynomial.coeff_C_mul]
    have hm := CoupledAS.hasValGe_mul vE (hQstar_int s hs d) (poly_pow_int vE _ d (hgeom_int s hs) m)
    rwa [add_zero] at hm
  have hTstar_c1 : T_star.coeff 1 = a1_star := by
    dsimp only [T_star, a1_star]
    rw [Polynomial.coeff_add, coeff_finset_sum]
    have hP1 : (shiftPoly P_star u₀).coeff 1 = (Polynomial.derivative P_star).eval u₀ := by
      have h1 : ∀ R : Polynomial E, R.coeff 1 = (Polynomial.derivative R).eval 0 := fun R => by
        rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp
      rw [h1 (shiftPoly P_star u₀)]
      dsimp only [shiftPoly]
      rw [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_C,
        Polynomial.derivative_X, zero_add, one_mul, Polynomial.eval_comp]; simp
    have hQ1 : ∀ s ∈ Reps, ((Q_star s).comp (geom_s s)).coeff 1 =
        -(∑ d ∈ (Q_star s).support, (d : E) * (Q_star s).coeff d * ((u₀ - β s)⁻¹) ^ (d + 1)) := fun s _ => by
      have h1 : ∀ R : Polynomial E, R.coeff 1 = (Polynomial.derivative R).eval 0 := fun R => by
        rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp
      rw [h1, Polynomial.derivative_comp, Polynomial.eval_mul, Polynomial.eval_comp]
      have hg0 : (geom_s s).eval 0 = (u₀ - β s)⁻¹ := by
        dsimp only [geom_s]; change (Polynomial.evalRingHom 0) _ = _
        rw [map_sum, Finset.sum_eq_single 0]
        · simp
        · intro m _ hm0; simp [zero_pow hm0]
        · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
      have hdg0 : (Polynomial.derivative (geom_s s)).eval 0 = -((u₀ - β s)⁻¹ ^ 2) := by
        rw [← h1 (geom_s s)]; dsimp only [geom_s]; rw [coeff_finset_sum, Finset.sum_eq_single 1]
        · simp [pow_two]
        · intro m _ hm1
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          simp only [Ne.symm hm1, ↓reduceIte, mul_zero]
        · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
      rw [hg0, hdg0]
      have hgen : ∀ R : Polynomial E,
          (Polynomial.derivative R).eval (u₀ - β s)⁻¹ =
          ∑ d ∈ R.support, (d : E) * R.coeff d * (u₀ - β s)⁻¹ ^ (d - 1) := fun R => by
        conv_lhs => rw [R.as_sum_support, map_sum]
        change (Polynomial.evalRingHom (u₀ - β s)⁻¹) _ = _
        rw [map_sum]; apply Finset.sum_congr rfl; intro d _
        rw [Polynomial.derivative_monomial]
        cases d with
        | zero => simp
        | succ d =>
          simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, Nat.add_sub_cancel, Nat.cast_succ]
          ring
      rw [hgen (Q_star s), neg_mul, Finset.mul_sum]; congr 1
      apply Finset.sum_congr rfl; intro d hd
      have hd_pos : 1 ≤ d := by
        by_contra hlt; have hd0 : d = 0 := by omega
        subst hd0; apply Polynomial.mem_support_iff.mp hd
        dsimp only [Q_star]; rw [Polynomial.coeff_C_mul, hQr_c0 s, mul_zero]
      have hexp : 2 + (d - 1) = d + 1 := by omega
      have hrew : (u₀ - β s)⁻¹ ^ 2 * ((d : E) * (Q_star s).coeff d * (u₀ - β s)⁻¹ ^ (d - 1)) =
          (d : E) * (Q_star s).coeff d * ((u₀ - β s)⁻¹ ^ 2 * (u₀ - β s)⁻¹ ^ (d - 1)) := by ring
      rw [hrew, ← pow_add, hexp]
    rw [hP1, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; apply Finset.sum_congr rfl; intro s hs; exact hQ1 s hs
  have hTw_ge : ∀ m, 1 ≤ m → HasValGe vE (T_w.coeff m) (-lam) := fun m _ => by
    dsimp only [T_w]; rw [Polynomial.coeff_C_mul]
    have h1 := CoupledAS.hasValGe_mul vE (Or.inr (le_of_eq hγ_val.symm)) (hTstar_int m)
    rwa [add_zero] at h1
  have hTw_c1 : T_w.coeff 1 = γ * a1_star := by
    dsimp only [T_w]; rw [Polynomial.coeff_C_mul, hTstar_c1]
  have hTw1_ne : T_w.coeff 1 ≠ 0 := by rw [hTw_c1]; exact mul_ne_zero hγ_ne ha1_star_ne
  have hTw1_val : addVal vE (T_w.coeff 1) = -lam := by
    rw [hTw_c1, addVal_mul vE hγ_ne ha1_star_ne, hγ_val, ha1_star_val, add_zero]
  have ⟨hred1_ne, hred1_val⟩ :=
    addVal_asReduce_coeff_one_of_strict_dom vE p T_w hlam_pos hTw_ge hTw1_ne hTw1_val
  have hTw_not_col : ¬ IsCollapsedAt vE p T_w ε_w := fun hcol_at => by
    have h1 := hcol_at 1 le_rfl (Nat.Prime.not_dvd_one (Fact.out : Nat.Prime p))
    have hge := h1.resolve_left hred1_ne
    rw [hred1_val] at hge; dsimp only [ε_w] at hge; linarith
  obtain ⟨α₀E, hα₀E⟩ := hNotTriv_E
  have h1row := (exact_coupled_AS_image vE p hHensel_E hNontriv_E
    (fun _ : Fin 1 => T_w) 0 ε_w (fun _ : Fin 1 => T_w.eval 0 + α₀E)).mpr
  have hshift0 : (fun _ : Fin 1 => shiftPoly T_w 0) = (fun _ : Fin 1 => T_w) := funext fun _ => by
    unfold shiftPoly; simp
  rw [hshift0] at h1row
  have htriv : ∀ c ∈ collapsedSubspace vE p (fun _ : Fin 1 => T_w) ε_w, c = 0 := by
    intro c hc; ext i; rw [Subsingleton.elim i 0]; by_contra hc0
    have hc0' : c 0 ≠ 0 := hc0
    have hlin : linComb p (fun _ : Fin 1 => T_w) c = Polynomial.C (zcast p (c 0)) * T_w := by
      unfold linComb; simp
    have hcol_c : IsCollapsedAt vE p (Polynomial.C (zcast p (c 0)) * T_w) ε_w := by rwa [← hlin]
    apply hTw_not_col; intro m hm hprim
    have h1 := hcol_c m hm hprim
    rw [asReduce_zcast_smul, Polynomial.coeff_C_mul] at h1
    have hzc_ne : (zcast p (c 0) : E) ≠ 0 := fun h0 => by
      have : ((c 0).val : E) = 0 := by simpa [zcast] using h0
      exact hc0' ((ZMod.val_eq_zero _).mp
        (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff E p _).mp this) (c 0).val_lt))
    rcases h1 with h0 | hge
    · exact Or.inl ((mul_eq_zero.mp h0).resolve_left hzc_ne)
    · have hinv_ge : HasValGe vE ((zcast p (c 0) : E)⁻¹) 0 :=
        Or.inr (by rw [CoupledAS.addVal_inv vE hzc_ne, addVal_zcast_eq_zero_of_ne vE p hc0', neg_zero])
      have hm' := CoupledAS.hasValGe_mul vE hinv_ge (Or.inr hge)
      rw [← mul_assoc, inv_mul_cancel₀ hzc_ne, one_mul, zero_add] at hm'; exact hm'
  obtain ⟨w, hw0, hTw_sol⟩ := h1row fun c hc => by rw [htriv c hc]; simp [asEq_refl]
  have hw_gt : HasValGt vE w ε_w := by simpa using hw0
  have hw_gt0 : HasValGt vE w 0 := hasValGt_mono vE hεw_pos.le hw_gt
  have huw_sep : ∀ s ∈ Reps, (u₀ + w) - β s ≠ 0 ∧ addVal vE ((u₀ + w) - β s) = 0 := fun s hs => by
    have ⟨hus_ne, hus_val⟩ := hu0_sep s hs
    have hrew : (u₀ + w) - β s = (u₀ - β s) + w := by ring
    have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt vE hus_ne (y := w) (by rwa [hus_val])
    rw [← hrew] at hne hval; exact ⟨hne, by rw [hval, hus_val]⟩
  have hH_Tw_w : HasValGt vE ((P_tilde.eval (u₀ + w) + ∑ s ∈ Reps, (Q_red s).eval (u₀ + w - β s)⁻¹) -
      T_w.eval w) 0 := by
    have hP_fact : P_tilde.eval (u₀ + w) = γ * (shiftPoly P_star u₀).eval w := by
      dsimp only [shiftPoly, P_star]; rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C]
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      rw [← mul_assoc, mul_inv_cancel₀ hγ_ne, one_mul]
    have hQ_fact : ∀ s ∈ Reps, (Q_red s).eval (u₀ + w - β s)⁻¹ = γ * (Q_star s).eval (u₀ + w - β s)⁻¹ := fun s _ => by
      dsimp only [Q_star]; rw [Polynomial.eval_mul, Polynomial.eval_C, ← mul_assoc, mul_inv_cancel₀ hγ_ne, one_mul]
    have hTw_ev : T_w.eval w = γ * ((shiftPoly P_star u₀).eval w + ∑ s ∈ Reps, (Q_star s).eval ((geom_s s).eval w)) := by
      dsimp only [T_w, T_star]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add]
      congr 2; change (Polynomial.evalRingHom w) _ = _
      rw [map_sum]; apply Finset.sum_congr rfl; intro s _; simp [Polynomial.eval_comp]
    rw [hP_fact, Finset.sum_congr rfl hQ_fact, ← Finset.mul_sum, hTw_ev]
    have hrew : (γ * (shiftPoly P_star u₀).eval w + γ * ∑ s ∈ Reps, (Q_star s).eval (u₀ + w - β s)⁻¹) -
        γ * ((shiftPoly P_star u₀).eval w + ∑ s ∈ Reps, (Q_star s).eval ((geom_s s).eval w)) =
        γ * ∑ s ∈ Reps, ((Q_star s).eval (u₀ + w - β s)⁻¹ - (Q_star s).eval ((geom_s s).eval w)) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hrew]
    have hsum_gt : HasValGt vE (∑ s ∈ Reps, ((Q_star s).eval (u₀ + w - β s)⁻¹ - (Q_star s).eval ((geom_s s).eval w))) lam := by
      apply hasValGt_sum; intro s hs
      have ⟨hus_ne, hus_val⟩ := hu0_sep s hs
      have ⟨huws_ne, huws_val⟩ := huw_sep s hs
      let z : E := -(u₀ - β s)⁻¹ * w
      have hz_gt : HasValGt vE z ε_w := by
        dsimp only [z]
        have hinv_ge : HasValGe vE (-(u₀ - β s)⁻¹) 0 :=
          CoupledAS.hasValGe_neg vE (Or.inr (by rw [CoupledAS.addVal_inv vE hus_ne, hus_val, neg_zero]))
        have hm := hasValGt_mul_of_ge_gt vE hinv_ge hw_gt; rwa [zero_add] at hm
      have hgeom_ev : (geom_s s).eval w = (u₀ - β s)⁻¹ * ∑ m ∈ Finset.range 3, z ^ m := by
        dsimp only [geom_s]; change (Polynomial.evalRingHom w) _ = _
        rw [map_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X, z, mul_pow]; ring
      have hdiff_inv : (u₀ + w - β s)⁻¹ - (geom_s s).eval w = (u₀ + w - β s)⁻¹ * z ^ 3 := by
        rw [hgeom_ev]
        have hgeom := geom_sum_mul_neg z 3
        have h1z : 1 - z = (u₀ + w - β s) * (u₀ - β s)⁻¹ := by
          dsimp only [z]; field_simp [hus_ne]; ring
        have h1z_ne : 1 - z ≠ 0 := by rw [h1z]; exact mul_ne_zero huws_ne (inv_ne_zero hus_ne)
        have hsum_eq : ∑ m ∈ Finset.range 3, z ^ m = (1 - z ^ 3) / (1 - z) := eq_div_of_mul_eq h1z_ne hgeom
        rw [hsum_eq, h1z]; field_simp [huws_ne, hus_ne]; ring
      have ha_ge : HasValGe vE (u₀ + w - β s)⁻¹ 0 :=
        Or.inr (by rw [CoupledAS.addVal_inv vE huws_ne, huws_val, neg_zero])
      have hdiff_gt : HasValGt vE ((u₀ + w - β s)⁻¹ - (geom_s s).eval w) lam := by
        rw [hdiff_inv]
        have hz3 := hasValGt_pow vE hz_gt (by omega : 1 ≤ 3)
        have hm := hasValGt_mul_of_ge_gt vE ha_ge hz3
        exact hasValGt_mono vE (by dsimp only [ε_w]; push_cast; linarith) hm
      have hb_ge : HasValGe vE ((geom_s s).eval w) 0 := by
        have hrew2 : (geom_s s).eval w = (u₀ + w - β s)⁻¹ - ((u₀ + w - β s)⁻¹ - (geom_s s).eval w) := by ring
        rw [hrew2]; exact CoupledAS.hasValGe_sub vE ha_ge
          (hasValGt_imp_hasValGe vE (hasValGt_mono vE hlam_pos.le hdiff_gt))
      rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def,
        ← Finset.sum_sub_distrib]
      apply hasValGt_sum; intro d _
      rw [← mul_sub]
      have hpow_d : ∀ m : ℕ, HasValGt vE ((u₀ + w - β s)⁻¹ ^ m - ((geom_s s).eval w) ^ m) lam := by
        intro m; induction m with
        | zero => simp [hasValGt_zero]
        | succ m ihm =>
          have hrew3 : (u₀ + w - β s)⁻¹ ^ (m + 1) - ((geom_s s).eval w) ^ (m + 1) =
              ((u₀ + w - β s)⁻¹ - (geom_s s).eval w) * (u₀ + w - β s)⁻¹ ^ m +
              (geom_s s).eval w * ((u₀ + w - β s)⁻¹ ^ m - ((geom_s s).eval w) ^ m) := by ring
          rw [hrew3]
          apply hasValGt_add vE
          · have hp := CoupledAS.hasValGe_pow vE ha_ge m; rw [mul_zero] at hp
            have hm := hasValGt_mul_of_gt_ge vE hdiff_gt hp
            rwa [add_zero] at hm
          · have hm := hasValGt_mul_of_ge_gt vE hb_ge ihm; rwa [zero_add] at hm
      have hm := hasValGt_mul_of_ge_gt vE (hQstar_int s hs d) (hpow_d d)
      rwa [zero_add] at hm
    have htot := hasValGt_mul_of_ge_gt vE (Or.inr (le_of_eq hγ_val.symm)) hsum_gt
    exact hasValGt_mono vE (by linarith) htot
  have hTw0_eq : T_w.eval 0 = P_tilde.eval u₀ + ∑ s ∈ Reps, (Q_red s).eval (u₀ - β s)⁻¹ := by
    dsimp only [T_w, T_star]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add]
    have hsh0 : (shiftPoly P_star u₀).eval 0 = P_star.eval u₀ := by
      dsimp only [shiftPoly]; rw [Polynomial.eval_comp]; simp
    have hsum0 : (∑ s ∈ Reps, (Q_star s).comp (geom_s s)).eval 0 = ∑ s ∈ Reps, (Q_star s).eval (u₀ - β s)⁻¹ := by
      change (Polynomial.evalRingHom 0) _ = _
      rw [map_sum]; apply Finset.sum_congr rfl; intro s _
      have hg0 : (geom_s s).eval 0 = (u₀ - β s)⁻¹ := by
        dsimp only [geom_s]; change (Polynomial.evalRingHom 0) _ = _
        rw [map_sum, Finset.sum_eq_single 0]
        · simp
        · intro m _ hm0; simp [zero_pow hm0]
        · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
      simp [Polynomial.eval_comp, hg0]
    rw [hsh0, hsum0, mul_add, Finset.mul_sum]
    have hP : γ * P_star.eval u₀ = P_tilde.eval u₀ := by
      dsimp only [P_star]; rw [Polynomial.eval_mul, Polynomial.eval_C, ← mul_assoc, mul_inv_cancel₀ hγ_ne, one_mul]
    have hQ : ∀ s ∈ Reps, γ * (Q_star s).eval (u₀ - β s)⁻¹ = (Q_red s).eval (u₀ - β s)⁻¹ := fun s _ => by
      dsimp only [Q_star]; rw [Polynomial.eval_mul, Polynomial.eval_C, ← mul_assoc, mul_inv_cancel₀ hγ_ne, one_mul]
    rw [hP, Finset.sum_congr rfl hQ]
  have hEval_Tw : ASEq p (P_tilde.eval (u₀ + w) + ∑ s ∈ Reps, (Q_red s).eval (u₀ + w - β s)⁻¹) (T_w.eval w) :=
    hHensel_E _ ((val_lt_one_iff_hasValGt_zero vE _).mpr hH_Tw_w)
  have hEval_col : ASEq p (P_tilde.eval (u₀ + w) + ∑ s ∈ Reps, (Q_red s).eval (u₀ + w - β s)⁻¹) (T_w.eval 0) := by
    rw [hTw0_eq]; exact hcol w hw_gt0
  have hTw_same : ASEq p (T_w.eval w) (T_w.eval 0) :=
    asEq_trans p (asEq_symm p hEval_Tw) hEval_col
  have hα0_wp : InWP p α₀E := by
    have h := asEq_trans p (asEq_symm p hTw_same) (hTw_sol 0)
    unfold ASEq at h
    have hrew : T_w.eval 0 - (T_w.eval 0 + α₀E) = -α₀E := by ring
    rw [hrew] at h; simpa using inWP_neg p h
  exact hα₀E hα0_wp

/-- **Inductive `V`-Shift Layer-Peeling Vertex-Sphere Rigidity for ALL Witt Lengths `n ≥ 0`:**
For any `H ∈ W_n(Localization.Away D_Reps)` (where `D_Reps = ∏ s ∈ Reps, (X - β s)` has residually
separated roots in `𝒪_E`), there exist a SINGLE fixed constant `C_vert ∈ W_n(E)` and a FINITE set
`Bad : Finset E` of bad residue balls such that at EVERY `u₀ ∈ 𝒪_E` separated from `Reps` and
avoiding `Bad`: if `H` is `W_n`-collapsed on `B°(u₀, 0)`, then `H(u₀) - C_vert ∈ W_n(𝒪_E) + ℘_n(W_n(E))`! -/
theorem vertex_sphere_Rvert_collapsed_Wn
    {E : Type*} [Field E] (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP E p] [PerfectRing E p]
    (hHensel_E : ∀ u : E, vE u < 1 → InWP p u)
    (hNontriv_E : ∃ π : E, π ≠ 0 ∧ vE π < 1)
    (hNotTriv_E : ∃ α₀ : E, ¬ InWP p α₀)
    {r : ℕ} (Reps : Finset (Fin r)) (β : Fin r → E)
    (hβ_ge : ∀ s ∈ Reps, HasValGe vE (β s) 0)
    (hReps_sep : ∀ s₁ ∈ Reps, ∀ s₂ ∈ Reps, s₁ ≠ s₂ → β s₁ - β s₂ ≠ 0 ∧ addVal vE (β s₁ - β s₂) = 0)
    (n : ℕ) (H : Wn p n (Localization.Away (∏ s ∈ Reps, (Polynomial.X - Polynomial.C (β s))))) :
    ∃ (C_vert : Wn p n E) (Bad : Finset E),
      ∀ (u₀ : E), HasValGe vE u₀ 0 →
        (∀ s ∈ Reps, u₀ - β s ≠ 0 ∧ addVal vE (u₀ - β s) = 0) →
        (∀ b ∈ Bad, ¬ HasValGt vE (u₀ - b) 0) →
        ∀ (hD0 : (∏ s ∈ Reps, (Polynomial.X - Polynomial.C (β s))).eval u₀ ≠ 0),
        (∀ (w : E), HasValGt vE w 0 →
           ∀ (hDw : (∏ s ∈ Reps, (Polynomial.X - Polynomial.C (β s))).eval (u₀ + w) ≠ 0),
          WnEq p n (locWnEval p H hDw) (locWnEval p H hD0)) →
        ∃ O : Wn p n E, (∀ i : Fin n, HasValGe vE (O.coeff i) 0) ∧
          WnEq p n (locWnEval p H hD0 - C_vert) O := by
  classical
  let D_Reps : Polynomial E := ∏ s ∈ Reps, (Polynomial.X - Polynomial.C (β s))
  have hD_monic : D_Reps.Monic :=
    Polynomial.monic_prod_of_monic Reps _ fun s _ => Polynomial.monic_X_sub_C (β s)
  have hD_ne : D_Reps ≠ 0 := hD_monic.ne_zero
  have hD_nzd : Submonoid.powers D_Reps ≤ nonZeroDivisors (Polynomial E) := by
    rintro _ ⟨k, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hD_ne)
  have hinj_loc : Function.Injective (algebraMap (Polynomial E) (Localization.Away D_Reps)) :=
    IsLocalization.injective (Localization.Away D_Reps) hD_nzd
  have : CharP (Localization.Away D_Reps) p := charP_of_injective_ringHom hinj_loc p
  revert H
  induction n with
  | zero =>
    intro H
    refine ⟨0, ∅, fun _ _ _ _ _ _ => ⟨0, fun i => i.elim0, ?_⟩⟩
    have h0 : locWnEval p H ‹_› - 0 = 0 := TruncatedWittVector.ext fun i => i.elim0
    rw [h0]; exact wnEq_refl p 0
  | succ n ih =>
    intro H
    let h₀ : Localization.Away D_Reps := H.coeff ⟨0, Nat.succ_pos n⟩
    -- Step 1: Partial-fraction decomposition of `h₀` over `E`!
    obtain ⟨⟨f₀, ⟨_, k₀, rfl⟩⟩, hf₀_eq⟩ := IsLocalization.surj (Submonoid.powers D_Reps) h₀
    let k : ℕ := k₀ + 1
    let f : Polynomial E := f₀ * D_Reps
    have hf_eq : h₀ * algebraMap (Polynomial E) (Localization.Away D_Reps) (D_Reps ^ k) =
        algebraMap (Polynomial E) (Localization.Away D_Reps) f := by
      dsimp only [k, f]; rw [pow_succ, map_mul, ← mul_assoc, hf₀_eq, ← map_mul]
    let eR : Fin Reps.card ≃ {s // s ∈ Reps} := (Fintype.equivFinOfCardEq (Fintype.card_coe Reps)).symm
    let αR : Fin Reps.card → E := fun j => β (eR j).1
    have hαR_inj : Function.Injective αR := by
      intro j₁ j₂ heq
      by_contra hne
      have hne' : (eR j₁).1 ≠ (eR j₂).1 := fun h => hne (eR.injective (Subtype.ext h))
      exact (hReps_sep _ (eR j₁).2 _ (eR j₂).2 hne').1 (sub_eq_zero.mpr heq)
    have hDk_split : D_Reps ^ k =
        Polynomial.C (1 : E) * ∏ j : Fin Reps.card, (Polynomial.X - Polynomial.C (αR j)) ^ k := by
      rw [map_one, one_mul]
      dsimp only [D_Reps, αR]
      rw [← Finset.prod_pow, ← Finset.prod_coe_sort Reps]
      exact (Fintype.prod_equiv eR
        (fun j : Fin Reps.card => (Polynomial.X - Polynomial.C (β (eR j).1)) ^ k)
        (fun s : {s // s ∈ Reps} => (Polynomial.X - Polynomial.C (β s.1)) ^ k)
        (fun _ => rfl)).symm
    obtain ⟨P₀, Q_idx, hQidx0, hPF⟩ := exists_partial_fraction_of_splits Reps.card αR hαR_inj (fun _ => k)
      (1 : E) one_ne_zero f
    let Q₀ : Fin r → Polynomial E := fun s => if hs : s ∈ Reps then Q_idx (eR.symm ⟨s, hs⟩) else 0
    have hQ₀_c0 : ∀ s : Fin r, (Q₀ s).coeff 0 = 0 := fun s => by
      dsimp only [Q₀]; split_ifs with hs
      · exact hQidx0 _
      · simp
    have hh₀_pf : ∀ (u : E) (hDu : D_Reps.eval u ≠ 0),
        locEvalHom u hDu h₀ = P₀.eval u + ∑ s ∈ Reps, (Q₀ s).eval (u - β s)⁻¹ := by
      intro u hDu
      have hu_ne : ∀ j : Fin Reps.card, u ≠ αR j := fun j heq => by
        apply hDu; dsimp only [D_Reps]; rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (eR j).2 (by simp [αR] at heq; simp [heq])
      have hsum_eq : ∑ j : Fin Reps.card, (Q_idx j).eval (u - αR j)⁻¹ =
          ∑ s ∈ Reps, (Q₀ s).eval (u - β s)⁻¹ := by
        rw [← Finset.sum_coe_sort Reps]
        exact Fintype.sum_equiv eR
          (fun j : Fin Reps.card => (Q_idx j).eval (u - αR j)⁻¹)
          (fun s : {s // s ∈ Reps} => (Q₀ s.1).eval (u - β s.1)⁻¹)
          (fun j => by dsimp only [Q₀, αR]; simp [(eR j).2])
      rw [← hsum_eq, ← hPF u hu_ne]
      have hDk_ev : (D_Reps.eval u) ^ k = 1 * ∏ j : Fin Reps.card, (u - αR j) ^ k := by
        have h1 := congrArg (Polynomial.eval u) hDk_split
        simpa [Polynomial.eval_pow, Polynomial.eval_prod] using h1
      rw [← hDk_ev, eq_div_iff (pow_ne_zero k hDu)]
      have h1 := congrArg (locEvalHom u hDu) hf_eq
      rw [map_mul] at h1
      have hlift : ∀ R : Polynomial E, locEvalHom u hDu (algebraMap (Polynomial E) (Localization.Away D_Reps) R) = R.eval u :=
        fun R => by dsimp only [locEvalHom]; rw [IsLocalization.Away.lift_eq]; rfl
      rw [hlift, hlift, Polynomial.eval_pow] at h1
      exact h1
    -- Step 2: Artin–Schreier normal form `h₀ = c₀ + r₀_loc + (u₀_loc^p - u₀_loc)` in `Localization.Away D_Reps`!
    let c₀ : E := P₀.coeff 0
    let P_pos : Polynomial E := P₀ - Polynomial.C c₀
    have hPpos0 : P_pos.coeff 0 = 0 := by simp [P_pos, c₀]
    let P_red : Polynomial E := asReduce p P_pos
    obtain ⟨U_P, hUP⟩ := asReduce_sub_mem_wp_poly p P_pos
    let Q_red : Fin r → Polynomial E := fun s => asReduce p (Q₀ s)
    choose U_Q hUQ using fun s : Fin r => asReduce_sub_mem_wp_poly p (Q₀ s)
    have hPred_dvd : ∀ d, p ∣ d → P_red.coeff d = 0 := fun d hd => by
      by_cases hd0 : d = 0
      · subst hd0; dsimp only [P_red]; rw [asReduce_coeff_zero, hPpos0]
      · exact asReduce_coeff_dvd p P_pos hd0 hd
    have hQred_dvd : ∀ s d, p ∣ d → (Q_red s).coeff d = 0 := fun s d hd => by
      by_cases hd0 : d = 0
      · subst hd0; dsimp only [Q_red]; rw [asReduce_coeff_zero, hQ₀_c0 s]
      · exact asReduce_coeff_dvd p (Q₀ s) hd0 hd
    let invF : Fin r → Localization.Away D_Reps := fun s =>
      IsLocalization.mk' (Localization.Away D_Reps)
        (∏ s' ∈ Reps.erase s, (Polynomial.X - Polynomial.C (β s')))
        (⟨D_Reps ^ 1, 1, rfl⟩ : Submonoid.powers D_Reps)
    have hinvF_ev : ∀ (u : E) (hDu : D_Reps.eval u ≠ 0) (s : Fin r), s ∈ Reps →
        locEvalHom u hDu (invF s) = (u - β s)⁻¹ := by
      intro u hDu s hs
      dsimp only [invF]
      rw [locEvalHom_mk, pow_one, Polynomial.eval_prod]
      have hD_sp : D_Reps.eval u = (u - β s) * ∏ s' ∈ Reps.erase s, (u - β s') := by
        dsimp only [D_Reps]; rw [Polynomial.eval_prod, ← Finset.mul_prod_erase Reps _ hs]
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have hus_ne : u - β s ≠ 0 := left_ne_zero_of_mul (hD_sp ▸ hDu)
      have hpr_ne : ∏ s' ∈ Reps.erase s, (u - β s') ≠ 0 := right_ne_zero_of_mul (hD_sp ▸ hDu)
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hD_sp]
      field_simp [hus_ne, hpr_ne]
    let c₀_loc : Localization.Away D_Reps := algebraMap (Polynomial E) (Localization.Away D_Reps) (Polynomial.C c₀)
    let r₀_loc : Localization.Away D_Reps :=
      algebraMap (Polynomial E) (Localization.Away D_Reps) P_red +
      ∑ s ∈ Reps, Polynomial.aeval (invF s) (Q_red s)
    let u₀_loc : Localization.Away D_Reps :=
      algebraMap (Polynomial E) (Localization.Away D_Reps) U_P +
      ∑ s ∈ Reps, Polynomial.aeval (invF s) (U_Q s)
    have hloc_lift : ∀ (u : E) (hDu : D_Reps.eval u ≠ 0) (R : Polynomial E),
        locEvalHom u hDu (algebraMap (Polynomial E) (Localization.Away D_Reps) R) = R.eval u := fun u hDu R => by
      dsimp only [locEvalHom]; rw [IsLocalization.Away.lift_eq]; rfl
    have hloc_aeval : ∀ (u : E) (hDu : D_Reps.eval u ≠ 0) (s : Fin r) (hs : s ∈ Reps) (R : Polynomial E),
        locEvalHom u hDu (Polynomial.aeval (invF s) R) = R.eval (u - β s)⁻¹ := fun u hDu s hs R => by
      induction R using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, Polynomial.eval_add, h₁, h₂]
      | monomial k a =>
        rw [Polynomial.aeval_monomial, map_mul, map_pow, hinvF_ev u hDu s hs, Polynomial.eval_monomial]
        congr 1
        have hC : algebraMap E (Localization.Away D_Reps) a =
            algebraMap (Polynomial E) (Localization.Away D_Reps) (Polynomial.C a) := rfl
        rw [hC, hloc_lift, Polynomial.eval_C]
    have hr₀_ev : ∀ (u : E) (hDu : D_Reps.eval u ≠ 0),
        locEvalHom u hDu r₀_loc = P_red.eval u + ∑ s ∈ Reps, (Q_red s).eval (u - β s)⁻¹ := fun u hDu => by
      dsimp only [r₀_loc]; rw [map_add, hloc_lift, map_sum]
      congr 1; apply Finset.sum_congr rfl; intro s hs; exact hloc_aeval u hDu s hs (Q_red s)
    have hu₀_ev : ∀ (u : E) (hDu : D_Reps.eval u ≠ 0),
        locEvalHom u hDu u₀_loc = U_P.eval u + ∑ s ∈ Reps, (U_Q s).eval (u - β s)⁻¹ := fun u hDu => by
      dsimp only [u₀_loc]; rw [map_add, hloc_lift, map_sum]
      congr 1; apply Finset.sum_congr rfl; intro s hs; exact hloc_aeval u hDu s hs (U_Q s)
    have hc₀_ev : ∀ (u : E) (hDu : D_Reps.eval u ≠ 0), locEvalHom u hDu c₀_loc = c₀ := fun u hDu => by
      dsimp only [c₀_loc]; rw [hloc_lift, Polynomial.eval_C]
    have hh₀_loc_eq : h₀ = c₀_loc + r₀_loc + (u₀_loc ^ p - u₀_loc) := by
      apply loc_eq_of_eval_eq vE hNontriv_E hD_ne
      intro u hDu
      rw [hh₀_pf u hDu, map_add, map_add, map_sub, map_pow, hc₀_ev u hDu, hr₀_ev u hDu, hu₀_ev u hDu]
      have hfrob_sum : (U_P.eval u + ∑ s ∈ Reps, (U_Q s).eval (u - β s)⁻¹) ^ p =
          (U_P.eval u) ^ p + ∑ s ∈ Reps, ((U_Q s).eval (u - β s)⁻¹) ^ p := by
        change (frobenius E p) _ = _
        rw [map_add, map_sum]; rfl
      rw [hfrob_sum]
      have hUP_ev : (U_P.eval u) ^ p - U_P.eval u = P₀.eval u - c₀ - P_red.eval u := by
        have h1 := congrArg (Polynomial.eval u) hUP
        unfold wp at h1
        simp only [Polynomial.eval_sub, Polynomial.eval_pow, P_pos, Polynomial.eval_C] at h1
        exact h1
      have hUQ_ev : ∀ s ∈ Reps, ((U_Q s).eval (u - β s)⁻¹) ^ p - (U_Q s).eval (u - β s)⁻¹ =
          (Q₀ s).eval (u - β s)⁻¹ - (Q_red s).eval (u - β s)⁻¹ := fun s _ => by
        have h1 := congrArg (Polynomial.eval (u - β s)⁻¹) (hUQ s)
        unfold wp at h1
        simpa only [Polynomial.eval_sub, Polynomial.eval_pow] using h1
      have hsum_diff : (∑ s ∈ Reps, ((U_Q s).eval (u - β s)⁻¹) ^ p) -
          (∑ s ∈ Reps, (U_Q s).eval (u - β s)⁻¹) =
          ∑ s ∈ Reps, (Q₀ s).eval (u - β s)⁻¹ - ∑ s ∈ Reps, (Q_red s).eval (u - β s)⁻¹ := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl hUQ_ev
      linear_combination -hUP_ev - hsum_diff
    -- Step 3: Branch on whether ANY reduced coefficient has negative valuation!
    by_cases hNeg :
        (∃ d, P_red.coeff d ≠ 0 ∧ addVal vE (P_red.coeff d) < 0) ∨
        (∃ s ∈ Reps, ∃ d, (Q_red s).coeff d ≠ 0 ∧ addVal vE ((Q_red s).coeff d) < 0)
    · -- Case A: Some reduced coeff has negative valuation → `#73` kills ALL points outside finite `Bad`!
      obtain ⟨Bad, hBad⟩ := vertex_sphere_pureE_neg_coeff_bad_balls vE p hHensel_E hNontriv_E hNotTriv_E
        Reps β hβ_ge hReps_sep P_red Q_red hPred_dvd hQred_dvd hNeg
      refine ⟨0, Bad, fun u₀ hu0_ge hu0_sep hnot_bad hD0 hcol => ?_⟩
      exfalso
      apply hBad u₀ hu0_ge hu0_sep hnot_bad
      intro w hw
      have huw_sep : ∀ s ∈ Reps, (u₀ + w) - β s ≠ 0 ∧ addVal vE ((u₀ + w) - β s) = 0 := fun s hs => by
        have ⟨hus_ne, hus_val⟩ := hu0_sep s hs
        have hrew : (u₀ + w) - β s = (u₀ - β s) + w := by ring
        have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt vE hus_ne (y := w) (by rwa [hus_val])
        rw [← hrew] at hne hval; exact ⟨hne, by rw [hval, hus_val]⟩
      have hDw : D_Reps.eval (u₀ + w) ≠ 0 := by
        dsimp only [D_Reps]; rw [Polynomial.eval_prod]
        exact Finset.prod_ne_zero_iff.mpr fun s hs => by
          simpa [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using (huw_sep s hs).1
      have h0_eq : ASEq p (locEvalHom (u₀ + w) hDw h₀) (locEvalHom u₀ hD0 h₀) := by
        obtain ⟨U, hU⟩ := hcol w hw hDw
        refine ⟨U.coeff ⟨0, Nat.succ_pos n⟩, ?_⟩
        have h0 := congrArg (fun X => X.coeff ⟨0, Nat.succ_pos n⟩) hU
        rw [coeff_zero_wp p (Nat.succ_pos n), coeff_zero_sub p (Nat.succ_pos n),
          coeff_locWnEval, coeff_locWnEval] at h0
        exact h0
      have hrw : ASEq p (locEvalHom (u₀ + w) hDw h₀)
          (c₀ + (P_red.eval (u₀ + w) + ∑ s ∈ Reps, (Q_red s).eval (u₀ + w - β s)⁻¹)) := by
        refine ⟨locEvalHom (u₀ + w) hDw u₀_loc, ?_⟩
        have h1 := congrArg (locEvalHom (u₀ + w) hDw) hh₀_loc_eq
        rw [map_add, map_add, map_sub, map_pow, hc₀_ev, hr₀_ev] at h1
        unfold wp; linear_combination -h1
      have hr0 : ASEq p (locEvalHom u₀ hD0 h₀)
          (c₀ + (P_red.eval u₀ + ∑ s ∈ Reps, (Q_red s).eval (u₀ - β s)⁻¹)) := by
        refine ⟨locEvalHom u₀ hD0 u₀_loc, ?_⟩
        have h1 := congrArg (locEvalHom u₀ hD0) hh₀_loc_eq
        rw [map_add, map_add, map_sub, map_pow, hc₀_ev, hr₀_ev] at h1
        unfold wp; linear_combination -h1
      have hcr : ASEq p
          (c₀ + (P_red.eval (u₀ + w) + ∑ s ∈ Reps, (Q_red s).eval (u₀ + w - β s)⁻¹))
          (c₀ + (P_red.eval u₀ + ∑ s ∈ Reps, (Q_red s).eval (u₀ - β s)⁻¹)) :=
        asEq_trans p (asEq_symm p hrw) (asEq_trans p h0_eq hr0)
      unfold ASEq at hcr ⊢
      have hrew : (c₀ + (P_red.eval (u₀ + w) + ∑ s ∈ Reps, (Q_red s).eval (u₀ + w - β s)⁻¹)) -
          (c₀ + (P_red.eval u₀ + ∑ s ∈ Reps, (Q_red s).eval (u₀ - β s)⁻¹)) =
          (P_red.eval (u₀ + w) + ∑ s ∈ Reps, (Q_red s).eval (u₀ + w - β s)⁻¹) -
          (P_red.eval u₀ + ∑ s ∈ Reps, (Q_red s).eval (u₀ - β s)⁻¹) := by ring
      rwa [hrew] at hcr
    · -- Case B: ALL coefficients of `P_red` and `Q_red s` (`s ∈ Reps`) lie in `𝒪_E`!
      push Not at hNeg
      have hPred_int : ∀ d, HasValGe vE (P_red.coeff d) 0 := fun d => by
        by_cases h0 : P_red.coeff d = 0
        · exact Or.inl h0
        · exact Or.inr (hNeg.1 d h0)
      have hQred_int : ∀ s ∈ Reps, ∀ d, HasValGe vE ((Q_red s).coeff d) 0 := fun s hs d => by
        by_cases h0 : (Q_red s).coeff d = 0
        · exact Or.inl h0
        · exact Or.inr (hNeg.2 s hs d h0)
      -- Peel layer 0 into `V(H_tail)` inside `W_{n+1}(Localization.Away D_Reps)`!
      let H_rem : Wn p (n + 1) (Localization.Away D_Reps) :=
        H - wnTeich p (n + 1) c₀_loc - wnTeich p (n + 1) r₀_loc - wnWp p (n + 1) (wnTeich p (n + 1) u₀_loc)
      have hHrem0 : H_rem.coeff ⟨0, Nat.succ_pos n⟩ = 0 := by
        dsimp only [H_rem]
        rw [coeff_zero_sub p (Nat.succ_pos n), coeff_zero_sub p (Nat.succ_pos n),
          coeff_zero_sub p (Nat.succ_pos n), coeff_zero_wp p (Nat.succ_pos n),
          coeff_wnTeich, coeff_wnTeich, coeff_wnTeich]
        simp only [↓reduceIte]
        change h₀ - c₀_loc - r₀_loc - (u₀_loc ^ p - u₀_loc) = 0
        rw [hh₀_loc_eq]; ring
      let H_tail : Wn p n (Localization.Away D_Reps) := wnTail p (Nat.succ_pos n) H_rem
      have hHrem_V : H_rem = wnVShift p (Nat.succ_pos n) H_tail :=
        wn_eq_VShift_tail_of_zero p (Nat.succ_pos n) fun j hj => by
          have hj0 : j = ⟨0, Nat.succ_pos n⟩ := by ext; change j.1 = 0; omega
          rw [hj0]; exact hHrem0
      obtain ⟨C_tail, Bad, hIH⟩ := ih H_tail
      refine ⟨wnTeich p (n + 1) c₀ + wnVShift p (Nat.succ_pos n) C_tail, Bad,
        fun u₀ hu0_ge hu0_sep hnot_bad hD0 hcol => ?_⟩
      -- Helper: integral polynomial evaluation & Lipschitz continuity on `𝒪_E`!
      have hpoly_int_eval : ∀ (R : Polynomial E) (hR : ∀ d, HasValGe vE (R.coeff d) 0)
          {a : E} (ha : HasValGe vE a 0), HasValGe vE (R.eval a) 0 := fun R hR a ha => by
        rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
        apply hasValGe_sum; intro d _
        have hm := CoupledAS.hasValGe_mul vE (hR d) (by simpa using CoupledAS.hasValGe_pow vE ha d)
        rwa [add_zero] at hm
      have hpoly_int_diff : ∀ (R : Polynomial E) (hR : ∀ d, HasValGe vE (R.coeff d) 0)
          {a b : E} (ha : HasValGe vE a 0) (hb : HasValGe vE b 0) (hab : HasValGt vE (a - b) 0),
          HasValGt vE (R.eval a - R.eval b) 0 := fun R hR a b ha hb hab => by
        rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def,
          ← Finset.sum_sub_distrib]
        apply hasValGt_sum; intro d _
        rw [← mul_sub]
        have hpow_d : ∀ m : ℕ, HasValGt vE (a ^ m - b ^ m) 0 := by
          intro m; induction m with
          | zero => simp [hasValGt_zero]
          | succ m ihm =>
            have hrew : a ^ (m + 1) - b ^ (m + 1) = (a - b) * a ^ m + b * (a ^ m - b ^ m) := by ring
            rw [hrew]
            apply hasValGt_add vE
            · have hm := hasValGt_mul_of_gt_ge vE hab (by simpa using CoupledAS.hasValGe_pow vE ha m)
              rwa [add_zero] at hm
            · have hm := hasValGt_mul_of_ge_gt vE hb ihm; rwa [zero_add] at hm
        have hm := hasValGt_mul_of_ge_gt vE (hR d) (hpow_d d); rwa [zero_add] at hm
      have hr₀_ge : ∀ (u : E) (hu_ge : HasValGe vE u 0)
          (hu_sep : ∀ s ∈ Reps, u - β s ≠ 0 ∧ addVal vE (u - β s) = 0)
          (hDu : D_Reps.eval u ≠ 0), HasValGe vE (locEvalHom u hDu r₀_loc) 0 := fun u hu_ge hu_sep hDu => by
        rw [hr₀_ev u hDu]
        apply CoupledAS.hasValGe_add vE (hpoly_int_eval P_red hPred_int hu_ge)
        apply hasValGe_sum; intro s hs
        have ⟨hus_ne, hus_val⟩ := hu_sep s hs
        have hinv_ge : HasValGe vE (u - β s)⁻¹ 0 :=
          Or.inr (by rw [CoupledAS.addVal_inv vE hus_ne, hus_val, neg_zero])
        exact hpoly_int_eval (Q_red s) (hQred_int s hs) hinv_ge
      have hlocTeich : ∀ (u : E) (hDu : D_Reps.eval u ≠ 0) (a : Localization.Away D_Reps),
          locWnEval p (wnTeich p (n + 1) a) hDu = wnTeich p (n + 1) (locEvalHom u hDu a) := fun u hDu a => by
        ext j; rw [coeff_locWnEval, coeff_wnTeich, coeff_wnTeich]; split_ifs <;> simp
      have hHrem_eval : ∀ (u : E) (hDu : D_Reps.eval u ≠ 0),
          wnVShift p (Nat.succ_pos n) (locWnEval p H_tail hDu) =
            locWnEval p H hDu - wnTeich p (n + 1) c₀ -
            wnTeich p (n + 1) (locEvalHom u hDu r₀_loc) -
            wnWp p (n + 1) (wnTeich p (n + 1) (locEvalHom u hDu u₀_loc)) := fun u hDu => by
        have h1 : locWnEval p H_rem hDu = wnVShift p (Nat.succ_pos n) (locWnEval p H_tail hDu) := by
          conv_lhs => rw [hHrem_V]
          unfold locWnEval; rw [wnMap_VShift]
        rw [← h1]
        have hsub : locWnEval p H_rem hDu =
            locWnEval p H hDu - locWnEval p (wnTeich p (n + 1) c₀_loc) hDu -
            locWnEval p (wnTeich p (n + 1) r₀_loc) hDu -
            wnWp p (n + 1) (locWnEval p (wnTeich p (n + 1) u₀_loc) hDu) := by
          dsimp only [H_rem]; unfold locWnEval; rw [map_sub, map_sub, map_sub, wnMap_wp]
        rw [hsub, hlocTeich, hlocTeich, hlocTeich, hc₀_ev]
      -- Show `H_tail` is `W_n`-collapsed on `B°(u₀, 0)`!
      have htail_col : ∀ (w : E) (hw : HasValGt vE w 0) (hDw : D_Reps.eval (u₀ + w) ≠ 0),
          WnEq p n (locWnEval p H_tail hDw) (locWnEval p H_tail hD0) := by
        intro w hw hDw
        apply (wnEq_VShift_iff p (Nat.succ_pos n) _ _).mp
        rw [hHrem_eval (u₀ + w) hDw, hHrem_eval u₀ hD0]
        have huw_ge : HasValGe vE (u₀ + w) 0 := CoupledAS.hasValGe_add vE hu0_ge (hasValGt_imp_hasValGe vE hw)
        have huw_sep : ∀ s ∈ Reps, (u₀ + w) - β s ≠ 0 ∧ addVal vE ((u₀ + w) - β s) = 0 := fun s hs => by
          have ⟨hus_ne, hus_val⟩ := hu0_sep s hs
          have hrew : (u₀ + w) - β s = (u₀ - β s) + w := by ring
          have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt vE hus_ne (y := w) (by rwa [hus_val])
          rw [← hrew] at hne hval; exact ⟨hne, by rw [hval, hus_val]⟩
        have hr_diff_gt : HasValGt vE (locEvalHom (u₀ + w) hDw r₀_loc - locEvalHom u₀ hD0 r₀_loc) 0 := by
          rw [hr₀_ev (u₀ + w) hDw, hr₀_ev u₀ hD0]
          have hrew : (P_red.eval (u₀ + w) + ∑ s ∈ Reps, (Q_red s).eval (u₀ + w - β s)⁻¹) -
              (P_red.eval u₀ + ∑ s ∈ Reps, (Q_red s).eval (u₀ - β s)⁻¹) =
              (P_red.eval (u₀ + w) - P_red.eval u₀) +
              ∑ s ∈ Reps, ((Q_red s).eval (u₀ + w - β s)⁻¹ - (Q_red s).eval (u₀ - β s)⁻¹) := by
            rw [Finset.sum_sub_distrib]; ring
          rw [hrew]
          apply hasValGt_add vE
          · exact hpoly_int_diff P_red hPred_int huw_ge hu0_ge (by simpa using hw)
          · apply hasValGt_sum; intro s hs
            have ⟨hus_ne, hus_val⟩ := hu0_sep s hs
            have ⟨huws_ne, huws_val⟩ := huw_sep s hs
            have hinv0 : HasValGe vE (u₀ - β s)⁻¹ 0 :=
              Or.inr (by rw [CoupledAS.addVal_inv vE hus_ne, hus_val, neg_zero])
            have hinvw : HasValGe vE (u₀ + w - β s)⁻¹ 0 :=
              Or.inr (by rw [CoupledAS.addVal_inv vE huws_ne, huws_val, neg_zero])
            have hinv_diff : HasValGt vE ((u₀ + w - β s)⁻¹ - (u₀ - β s)⁻¹) 0 := by
              have hrew2 : (u₀ + w - β s)⁻¹ - (u₀ - β s)⁻¹ = -w * ((u₀ + w - β s)⁻¹ * (u₀ - β s)⁻¹) := by
                field_simp [huws_ne, hus_ne]; ring
              rw [hrew2]
              have hm1 := CoupledAS.hasValGe_mul vE hinvw hinv0; rw [add_zero] at hm1
              have hm2 := hasValGt_mul_of_gt_ge vE (hasValGt_neg vE hw) hm1; rwa [add_zero] at hm2
            exact hpoly_int_diff (Q_red s) (hQred_int s hs) hinvw hinv0 hinv_diff
        have hteich_r_eq : WnEq p (n + 1)
            (wnTeich p (n + 1) (locEvalHom (u₀ + w) hDw r₀_loc))
            (wnTeich p (n + 1) (locEvalHom u₀ hD0 r₀_loc)) := by
          apply inWnWP_of_val_lt_one p vE hHensel_E
          apply wn_sub_val_lt_one_of_O_L_diff_mL vE p
          · intro j; rw [coeff_wnTeich]; split_ifs
            · exact hr₀_ge (u₀ + w) huw_ge huw_sep hDw
            · exact Or.inl rfl
          · intro j; rw [coeff_wnTeich]; split_ifs
            · exact hr₀_ge u₀ hu0_ge hu0_sep hD0
            · exact Or.inl rfl
          · intro j; rw [coeff_wnTeich, coeff_wnTeich]; split_ifs
            · exact hr_diff_gt
            · rw [sub_self]; exact hasValGt_zero vE _
        have hwp_eq : WnEq p (n + 1)
            (wnWp p (n + 1) (wnTeich p (n + 1) (locEvalHom (u₀ + w) hDw u₀_loc)))
            (wnWp p (n + 1) (wnTeich p (n + 1) (locEvalHom u₀ hD0 u₀_loc))) :=
          ⟨wnTeich p (n + 1) (locEvalHom (u₀ + w) hDw u₀_loc) - wnTeich p (n + 1) (locEvalHom u₀ hD0 u₀_loc),
            by rw [map_sub]⟩
        exact wnEq_sub p (wnEq_sub p (wnEq_sub p (hcol w hw hDw) (wnEq_refl p _)) hteich_r_eq) hwp_eq
      -- Apply IH to `H_tail` and lift back via `wnVShift`!
      obtain ⟨O_tail, hOtail_ge, hOtail_eq⟩ := hIH u₀ hu0_ge hu0_sep hnot_bad hD0 htail_col
      let O : Wn p (n + 1) E := wnVShift p (Nat.succ_pos n) O_tail + wnTeich p (n + 1) (locEvalHom u₀ hD0 r₀_loc)
      refine ⟨O, ?_, ?_⟩
      · apply wn_add_hasValGe_zero vE p
        · intro j; rw [coeff_wnVShift]; split_ifs
          · exact hOtail_ge _
          · exact Or.inl rfl
        · intro j; rw [coeff_wnTeich]; split_ifs
          · exact hr₀_ge u₀ hu0_ge hu0_sep hD0
          · exact Or.inl rfl
      · have hV_eq : WnEq p (n + 1)
            (wnVShift p (Nat.succ_pos n) (locWnEval p H_tail hD0) - wnVShift p (Nat.succ_pos n) C_tail)
            (wnVShift p (Nat.succ_pos n) O_tail) := by
          rw [← map_sub]; exact (wnEq_VShift_iff p (Nat.succ_pos n) _ _).mpr hOtail_eq
        have hrel : (locWnEval p H hD0 - (wnTeich p (n + 1) c₀ + wnVShift p (Nat.succ_pos n) C_tail)) - O =
            ((wnVShift p (Nat.succ_pos n) (locWnEval p H_tail hD0) - wnVShift p (Nat.succ_pos n) C_tail) -
              wnVShift p (Nat.succ_pos n) O_tail) +
            wnWp p (n + 1) (wnTeich p (n + 1) (locEvalHom u₀ hD0 u₀_loc)) := by
          rw [hHrem_eval u₀ hD0]; dsimp only [O]; abel
        unfold WnEq; rw [hrel]
        exact inWnWP_add p hV_eq ⟨_, rfl⟩

end VertexSpherePureE

section GlobalRat1WnMaster

variable {L E : Type*} [Field L] [Field E] [Algebra L E]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (vE : Valuation E (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p] [CharP E p]

/-- **THEOREM 2B (Vertex-Sphere Gauss-Residue Rigidity for ALL Witt Lengths `n ≥ 1`):**
On any vertex sphere `addVal vE (ι x₀ - α j₀) = poleRadius x₀ = addVal vE π_v`, for ANY single
rational Witt vector `W ∈ W_n(Localization.Away G)`, there exist a SINGLE fixed constant
`C_vert ∈ W_n(E)` and a FINITE set `Bad : Finset E` of bad residue balls such that for EVERY
`x₀ ∈ L` on the vertex sphere where `W` is `W_n`-collapsed on `B°(x₀, poleRadius x₀)`:
either `(ι x₀ - α j₀) / π_v` falls in one of the finitely many bad residue balls `B°(b, 0)` (`b ∈ Bad`),
OR `W_E(ι x₀) - C_vert ∈ W_n(𝒪_E) + ℘_n(W_n(E))`! -/
theorem rat1_vertex_sphere_collapsed_Wn [PerfectRing L p] [PerfectRing E p]
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHensel_E : ∀ u : E, vE u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hNotTriv_E : ∃ α₀ : E, ¬ InWP p α₀)
    (hNotTriv_L : ∃ α₀ : L, ¬ InWP p α₀)
    {r n : ℕ} (hr : 1 ≤ r) {G : Polynomial L}
    {aG : E} (haG : aG ≠ 0) {α : Fin r → E} (hα_inj : Function.Injective α) {e : Fin r → ℕ}
    (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : G.map (algebraMap L E) = Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    (W : Wn p n (Localization.Away G)) (j₀ : Fin r) (π_v : E) (hπv_ne : π_v ≠ 0) :
    ∃ (C_vert : Wn p n E) (Bad : Finset E),
      ∀ (x₀ : L) (hx₀ : G.eval x₀ ≠ 0),
        addVal vE (algebraMap L E x₀ - α j₀) = poleRadius (L := L) vE hr α x₀ →
        addVal vE (algebraMap L E x₀ - α j₀) = addVal vE π_v →
        (∀ (x : L) (hx : HasValGt v (x - x₀) (poleRadius (L := L) vE hr α x₀)),
          WnEq p n (locWnEval p W
              (eval_G_ball_const_val v vE hv_ext hr haG he_pos hG_split hx₀ le_rfl (by simpa using hx)).1)
            (locWnEval p W hx₀)) →
        (∃ b ∈ Bad, HasValGt vE ((algebraMap L E x₀ - α j₀) / π_v - b) 0) ∨
        ∃ O : Wn p n E, (∀ i : Fin n, HasValGe vE (O.coeff i) 0) ∧
          WnEq p n (wnMap p n (algebraMap L E) (locWnEval p W hx₀) - C_vert) O := by
  classical
  have hNontriv_E : ∃ π : E, π ≠ 0 ∧ vE π < 1 := by
    obtain ⟨π, hπ_ne, hπ_lt⟩ := hNontriv
    exact ⟨algebraMap L E π, fun h => hπ_ne ((algebraMap L E).injective (by simpa using h)),
      by rwa [hv_ext]⟩
  let β : Fin r → E := fun s => (α s - α j₀) / π_v
  obtain ⟨Reps, H, hβ_ge, hReps_sep, hH_approx⟩ :=
    vertex_sphere_uniform_rat_approx_Wn vE p hHensel_E haG hα_inj he_pos hG_split W j₀ π_v hπv_ne
  obtain ⟨C_vert, Bad, hRvert⟩ :=
    vertex_sphere_Rvert_collapsed_Wn vE p hHensel_E hNontriv_E hNotTriv_E Reps β hβ_ge hReps_sep n H
  refine ⟨C_vert, Bad, fun x₀ hx₀ hrad_eq hval_eq hcol_L => ?_⟩
  by_cases hbad : ∃ b ∈ Bad, HasValGt vE ((algebraMap L E x₀ - α j₀) / π_v - b) 0
  · exact Or.inl hbad
  · push Not at hbad
    right
    set u₀ : E := (algebraMap L E x₀ - α j₀) / π_v
    have hy0_eq : α j₀ + π_v * u₀ = algebraMap L E x₀ := by
      dsimp only [u₀]; field_simp [hπv_ne]; ring
    have hx₀E : (G.map (algebraMap L E)).eval (algebraMap L E x₀) ≠ 0 := by
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]; exact fun h => hx₀ ((algebraMap L E).injective (by simpa using h))
    have hx₀_ne_α : ∀ j : Fin r, algebraMap L E x₀ - α j ≠ 0 := fun j h0 => by
      apply hx₀E; rw [hG_split, Polynomial.eval_mul, Polynomial.eval_prod]
      have hterm : ((Polynomial.X - Polynomial.C (α j)) ^ e j).eval (algebraMap L E x₀) = 0 := by
        rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, h0]
        exact zero_pow (Nat.ne_of_gt (he_pos j))
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hterm, mul_zero]
    have hu0_ge : HasValGe vE u₀ 0 := by
      dsimp only [u₀]; right
      rw [div_eq_mul_inv, addVal_mul vE (hx₀_ne_α j₀) (inv_ne_zero hπv_ne),
        CoupledAS.addVal_inv vE hπv_ne, hval_eq, add_neg_cancel]
    have hu0_sep : ∀ s ∈ Reps, u₀ - β s ≠ 0 ∧ addVal vE (u₀ - β s) = 0 := fun s hs => by
      have hsub_eq : u₀ - β s = (algebraMap L E x₀ - α s) / π_v := by
        dsimp only [u₀, β]; field_simp [hπv_ne]; ring
      have hne : u₀ - β s ≠ 0 := by rw [hsub_eq]; exact div_ne_zero (hx₀_ne_α s) hπv_ne
      have hle : addVal vE (u₀ - β s) ≤ 0 := by
        rw [hsub_eq, div_eq_mul_inv, addVal_mul vE (hx₀_ne_α s) (inv_ne_zero hπv_ne),
          CoupledAS.addVal_inv vE hπv_ne]
        have hrad := le_poleRadius (L := L) vE hr α x₀ s
        linarith
      have hge := (CoupledAS.hasValGe_sub vE hu0_ge (hβ_ge s hs)).resolve_left hne
      exact ⟨hne, le_antisymm hle hge⟩
    let D_Reps : Polynomial E := ∏ s ∈ Reps, (Polynomial.X - Polynomial.C (β s))
    have hD0 : D_Reps.eval u₀ ≠ 0 := by
      dsimp only [D_Reps]; rw [Polynomial.eval_prod]
      exact Finset.prod_ne_zero_iff.mpr fun s hs => by
        simpa [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using (hu0_sep s hs).1
    have hcol_E := rat1_collapsed_L_imp_collapsed_E_Wn v vE p hv_ext hHensel hHensel_E hNontriv hNotTriv_L
      hr haG he_pos hG_split W hx₀ hcol_L
    have hy0_ne : (G.map (algebraMap L E)).eval (α j₀ + π_v * u₀) ≠ 0 := by rwa [hy0_eq]
    have hH_u0 : WnEq p n (wnMap p n (algebraMap L E) (locWnEval p W hx₀)) (locWnEval p H hD0) := by
      have h1 := hH_approx u₀ hu0_ge hu0_sep hy0_ne hD0
      have hcongr : locWnEvalE (E := E) p (α j₀ + π_v * u₀) hy0_ne (locWnMapExt (E := E) p W) =
          locWnEvalE (E := E) p (algebraMap L E x₀) hx₀E (locWnMapExt (E := E) p W) := by
        have hfn : ∀ (a b : E) (ha : (G.map (algebraMap L E)).eval a ≠ 0) (hb : (G.map (algebraMap L E)).eval b ≠ 0),
            a = b → locWnEvalE (E := E) p a ha (locWnMapExt (E := E) p W) =
                    locWnEvalE (E := E) p b hb (locWnMapExt (E := E) p W) := by rintro a _ ha hb rfl; rfl
        exact hfn _ _ hy0_ne hx₀E hy0_eq
      rw [hcongr, locWnEvalE_locWnMapExt (E := E) p x₀ hx₀ hx₀E W] at h1
      exact h1
    have hH_col : ∀ (w : E) (hw : HasValGt vE w 0) (hDw : D_Reps.eval (u₀ + w) ≠ 0),
        WnEq p n (locWnEval p H hDw) (locWnEval p H hD0) := by
      intro w hw hDw
      have huw_ge : HasValGe vE (u₀ + w) 0 := CoupledAS.hasValGe_add vE hu0_ge (hasValGt_imp_hasValGe vE hw)
      have huw_sep : ∀ s ∈ Reps, (u₀ + w) - β s ≠ 0 ∧ addVal vE ((u₀ + w) - β s) = 0 := fun s hs => by
        have ⟨hus_ne, hus_val⟩ := hu0_sep s hs
        have hrew : (u₀ + w) - β s = (u₀ - β s) + w := by ring
        have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt vE hus_ne (y := w) (by rwa [hus_val])
        rw [← hrew] at hne hval; exact ⟨hne, by rw [hval, hus_val]⟩
      set y : E := α j₀ + π_v * (u₀ + w)
      have hy_sub : y - algebraMap L E x₀ = π_v * w := by dsimp only [y]; rw [← hy0_eq]; ring
      have hy_gt : HasValGt vE (y - algebraMap L E x₀) (poleRadius (L := L) vE hr α x₀) := by
        rw [hy_sub, ← hrad_eq, hval_eq]
        have hm := hasValGt_mul_of_ge_gt vE (Or.inr (le_refl (addVal vE π_v))) hw
        rwa [add_zero] at hm
      have hy_ne : (G.map (algebraMap L E)).eval y ≠ 0 := by
        rw [hG_split, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
        apply mul_ne_zero haG
        apply Finset.prod_ne_zero_iff.mpr; intro j _
        simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        apply pow_ne_zero
        have hrew : y - α j = (algebraMap L E x₀ - α j) + (y - algebraMap L E x₀) := by ring
        rw [hrew]
        exact (addVal_add_eq_of_hasValGt vE (hx₀_ne_α j)
          (hasValGt_mono vE (le_poleRadius (L := L) vE hr α x₀ j) hy_gt)).1
      have h1 := hH_approx (u₀ + w) huw_ge huw_sep hy_ne hDw
      have h2 := hcol_E y hy_gt
      have h2' : WnEq p n (locWnEvalE (E := E) p y hy_ne (locWnMapExt (E := E) p W))
          (wnMap p n (algebraMap L E) (locWnEval p W hx₀)) := by convert h2
      exact wnEq_trans p (wnEq_symm p h1) (wnEq_trans p h2' hH_u0)
    obtain ⟨O, hO_ge, hO_eq⟩ := hRvert u₀ hu0_ge hu0_sep hbad hD0 hH_col
    refine ⟨O, hO_ge, wnEq_trans p (wnEq_sub p hH_u0 (wnEq_refl p C_vert)) hO_eq⟩

/-! ### 2.3 Master Global 1-Variable General Rational All-Length $W_n$ Classification (Target 4A — 100% Closed!) -/

/-- Helper: if `∀ a : K, InWP p a` (every element is an Artin–Schreier image), then `∀ A : Wn p n K, InWnWP p n A`! -/
lemma inWnWP_all_of_inWP_all {K : Type*} [Field K] [CharP K p]
    (hAll : ∀ a : K, InWP p a) : ∀ (n : ℕ) (A : Wn p n K), InWnWP p n A := by
  intro n
  induction n with
  | zero =>
    intro A
    have h0 : A = 0 := TruncatedWittVector.ext fun i => i.elim0
    rw [h0]; exact inWnWP_zero p 0
  | succ n ih =>
    intro A
    obtain ⟨u₀, hu₀⟩ := hAll (A.coeff ⟨0, Nat.succ_pos n⟩)
    let A_rem : Wn p (n + 1) K := A - wnWp p (n + 1) (wnTeich p (n + 1) u₀)
    have h0 : A_rem.coeff ⟨0, Nat.succ_pos n⟩ = 0 := by
      dsimp only [A_rem]
      rw [coeff_zero_sub p (Nat.succ_pos n), coeff_zero_wp p (Nat.succ_pos n), coeff_wnTeich]
      simp only [↓reduceIte, hu₀, sub_self]
    have hV : A_rem = wnVShift p (Nat.succ_pos n) (wnTail p (Nat.succ_pos n) A_rem) :=
      wn_eq_VShift_tail_of_zero p (Nat.succ_pos n) fun j hj => by
        have hj0 : j = ⟨0, Nat.succ_pos n⟩ := by ext; change j.1 = 0; omega
        rw [hj0]; exact h0
    have htail : InWnWP p (n + 1) A_rem := by
      rw [hV]; exact (inWnWP_VShift_iff p (Nat.succ_pos n) _).mpr (ih _)
    have hrew : A = A_rem + wnWp p (n + 1) (wnTeich p (n + 1) u₀) := by dsimp only [A_rem]; abel
    rw [hrew]; exact inWnWP_add p htail ⟨_, rfl⟩

/-- **THEOREM 2C (GLOBAL 1-VARIABLE GENERAL RATIONAL ALL-LENGTH $W_n$ FINITE-UNION THEOREM — TARGET 4A!):**
Over ANY perfect rank-1 characteristic-$p$ valued field `(L, v)` (`p ≥ 2`) with `hHensel`, `hNontriv`,
and ANY finite perfect valued extension `(E, vE)` with `hHensel_E` and `hFinRes_E`:
for **EVERY** Witt length `n ≥ 1`, **EVERY** tuple size `m`, **EVERY** denominator `G : Polynomial L`
splitting over `E` with `r ≥ 1` roots (split OR non-split over `L`!), **EVERY** rational Witt tuple
`W : Fin m → Wn p n (Localization.Away G)`, and **EVERY** domain `D ⊆ {x : L | G.eval x ≠ 0}`
invariant under pole-free open balls `B°(x₀, poleRadius)`:
the joint $W_n$-image of `W` on `D` is **EXACTLY** a **FINITE UNION OF AFFINE `ℤ/p^nℤ`-COSETS**! -/
theorem rat1_general_global_finite_union_cosets_Wn
    [PerfectRing L p] [PerfectRing E p] [FiniteDimensional L E]
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHensel_E : ∀ u : E, vE u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes_E : ∃ S : Finset E, ∀ u : E, HasValGe vE u 0 → ∃ s ∈ S, ASEq p u s)
    {r n m : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) {G : Polynomial L}
    {aG : E} (haG : aG ≠ 0) {α : Fin r → E} (hα_inj : Function.Injective α) {e : Fin r → ℕ}
    (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : G.map (algebraMap L E) = Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    (W : Fin m → Wn p n (Localization.Away G))
    (D : Set L)
    (hD_poleFree : ∀ x ∈ D, G.eval x ≠ 0)
    (hD_ball : ∀ x₀ ∈ D, ∀ x : L, HasValGt v (x - x₀) (poleRadius (L := L) vE hr α x₀) → x ∈ D) :
    ∃ (N : ℕ) (S : Fin N → Submodule (ZMod (p ^ n)) (Fin m → ZMod (p ^ n)))
      (a : Fin N → Fin m → Wn p n L),
      ∀ ξ : Fin m → Wn p n L,
        (∃ (x : L) (hx : x ∈ D), ∀ i : Fin m, WnEq p n (locWnEval p (W i) (hD_poleFree x hx)) (ξ i)) ↔
        ∃ k : Fin N, ∀ c ∈ S k,
          WnEq p n (wnLinComb p ξ c) (wnLinComb p (a k) c) := by
  classical
  have : NeZero (p ^ n) := ⟨(pow_pos (Fact.out : p.Prime).pos n).ne'⟩
  -- Helper: if `W_n(L) / ℘_n(W_n(L))` is covered by a FINITE set `K`, ANY image is a finite union of singleton cosets!
  have hfin_triv : (∃ K : Finset (Wn p n L), ∀ z : Wn p n L, ∃ k ∈ K, WnEq p n z k) →
      ∃ (N : ℕ) (S : Fin N → Submodule (ZMod (p ^ n)) (Fin m → ZMod (p ^ n)))
        (a : Fin N → Fin m → Wn p n L),
        ∀ ξ : Fin m → Wn p n L,
          (∃ (x : L) (hx : x ∈ D), ∀ i : Fin m, WnEq p n (locWnEval p (W i) (hD_poleFree x hx)) (ξ i)) ↔
          ∃ k : Fin N, ∀ c ∈ S k,
            WnEq p n (wnLinComb p ξ c) (wnLinComb p (a k) c) := by
    rintro ⟨K, hK⟩
    let Tup := Fin m → {k // k ∈ K}
    let Hit : Finset Tup := Finset.univ.filter fun t =>
      ∃ (x : L) (hx : x ∈ D), ∀ i : Fin m, WnEq p n (locWnEval p (W i) (hD_poleFree x hx)) (t i).1
    let eHit : Fin Hit.card ≃ {t // t ∈ Hit} := (Fintype.equivFinOfCardEq (Fintype.card_coe Hit)).symm
    refine ⟨Hit.card, fun _ => ⊤, fun k i => ((eHit k).1 i).1, fun ξ => ?_⟩
    constructor
    · rintro ⟨x, hx, hsol⟩
      choose t_of ht_mem ht_eq using fun i : Fin m => hK (locWnEval p (W i) (hD_poleFree x hx))
      let t : Tup := fun i => ⟨t_of i, ht_mem i⟩
      have ht_hit : t ∈ Hit := Finset.mem_filter.mpr ⟨Finset.mem_univ t, x, hx, fun i => ht_eq i⟩
      refine ⟨eHit.symm ⟨t, ht_hit⟩, fun c _ => ?_⟩
      simp only [Equiv.apply_symm_apply]
      exact wnEq_linComb p c fun i => wnEq_trans p (wnEq_symm p (hsol i)) (ht_eq i)
    · rintro ⟨k, hk⟩
      obtain ⟨x, hx, hxt⟩ := (Finset.mem_filter.mp (eHit k).2).2
      refine ⟨x, hx, fun i => ?_⟩
      let ei : Fin m → ZMod (p ^ n) := fun j => if j = i then 1 else 0
      have hci := hk ei Submodule.mem_top
      have hsum_e : ∀ g : Fin m → Wn p n L, wnLinComb p g ei = g i := fun g => by
        unfold wnLinComb
        rw [Finset.sum_eq_single i]
        · simp only [ei, ↓reduceIte]
          have h1 := wnZsmul_natCast p n 1 (g i)
          simpa using h1
        · intro j _ hji; simp [ei, hji, wnZsmul_zero]
        · intro h; exact (h (Finset.mem_univ i)).elim
      rw [hsum_e, hsum_e] at hci
      exact wnEq_trans p (hxt i) (wnEq_symm p hci)
  -- Eliminate degenerate cases `E = ℘(E)` or `L = ℘(L)` via `finite_WnL_inter_wpE`!
  by_cases hNotTriv_E : ∃ α₀ : E, ¬ InWP p α₀
  swap
  · push Not at hNotTriv_E
    obtain ⟨K, hK⟩ := finite_WnL_inter_wpE (L := L) (E := E) p n
    exact hfin_triv ⟨K, fun z => hK z (inWnWP_all_of_inWP_all p hNotTriv_E n _)⟩
  by_cases hNotTriv_L : ∃ α₀ : L, ¬ InWP p α₀
  swap
  · push Not at hNotTriv_L
    exact hfin_triv ⟨{0}, fun z => ⟨0, Finset.mem_singleton_self 0, by
      unfold WnEq; rw [sub_zero]; exact inWnWP_all_of_inWP_all p hNotTriv_L n z⟩⟩
  -- Both `L ≠ ℘(L)` and `E ≠ ℘(E)`! Deploy Theorems 2A + 2B + 3C + 4A!
  have haddVal_ext : ∀ z : L, addVal vE (algebraMap L E z) = addVal v z :=
    addVal_algebraMap_ext v vE hv_ext
  have hlin_eval : ∀ (x : L) (hx : G.eval x ≠ 0) (c : Fin m → ZMod (p ^ n)),
      locWnEval p (wnLinComb p W c) hx = wnLinComb p (fun i => locWnEval p (W i) hx) c := fun x hx c => by
    unfold locWnEval; exact wnLinComb_map p (locEvalHom x hx) W c
  -- Step 1: Collect `C_ann` (Theorem 2A) for all `(j₀, P_in, c)` with `j₀ ∈ P_in`!
  choose C_ann hC_ann using fun (triple : {q : Fin r × Finset (Fin r) // q.1 ∈ q.2} × (Fin m → ZMod (p ^ n))) =>
    rat1_annulus_collapsed_offset_Wn v vE p hv_ext hHensel hHensel_E hNontriv hNotTriv_E hNotTriv_L
      hr haG hα_inj he_pos hG_split (wnLinComb p W triple.2) triple.1.1.1 triple.1.1.2 triple.1.2
  -- Step 2: Collect `(C_vert, Bad)` (Theorem 2B) for all `(j₀, q, c)` with `q.1 ≠ q.2`!
  let NePairs : Finset (Fin r × Fin r) := Finset.univ.filter fun q => q.1 ≠ q.2
  have hπ_ne : ∀ q : {q : Fin r × Fin r // q ∈ NePairs}, α q.1.2 - α q.1.1 ≠ 0 := fun q h0 =>
    (Finset.mem_filter.mp q.2).2 (hα_inj (sub_eq_zero.mp h0).symm)
  choose C_vert Bad_of hC_vert using
    fun (quad : Fin r × {q : Fin r × Fin r // q ∈ NePairs} × (Fin m → ZMod (p ^ n))) =>
      rat1_vertex_sphere_collapsed_Wn v vE p hv_ext hHensel hHensel_E hNontriv hNotTriv_E hNotTriv_L
        hr haG hα_inj he_pos hG_split (wnLinComb p W quad.2.2) quad.1 (α quad.2.1.1.2 - α quad.2.1.1.1)
        (hπ_ne quad.2.1)
  let Bad_all : Fin r → {q : Fin r × Fin r // q ∈ NePairs} → Finset E := fun j₀ q =>
    Finset.univ.biUnion fun c : Fin m → ZMod (p ^ n) => Bad_of (j₀, q, c)
  let Bad_union : Finset E :=
    Finset.univ.biUnion fun j₀ : Fin r => Finset.univ.biUnion fun q : {q : Fin r × Fin r // q ∈ NePairs} => Bad_all j₀ q
  -- Step 3: All-length finite descent cover `S_L : Finset (Wn p n L)` for `W_n(L) ∩ (W_n(𝒪_E) + ℘_n(W_n(E)))`!
  obtain ⟨S_L, hSL⟩ := finite_WnL_inter_WnOE_add_wpE (L := L) (E := E) vE p hFinRes_E n
  obtain ⟨s₀_L, hs₀_L_mem, _⟩ := hSL 0 ⟨0, fun i => by rw [TruncatedWittVector.coeff_zero]; exact Or.inl rfl, by simp [wnEq_refl]⟩
  let s₀_sub : {s // s ∈ S_L} := ⟨s₀_L, hs₀_L_mem⟩
  -- Step 4: FINITE bucket type `Bkt` (Annulus | Vertex-Good | Vertex-BadBall)!
  let Kset : (x₀ : L) → (hx₀ : G.eval x₀ ≠ 0) → Finset (Fin m → ZMod (p ^ n)) := fun x₀ hx₀ =>
    Finset.univ.filter fun c => c ∈ rat1WnCollapsedSubmodule v vE p hv_ext hr haG he_pos hG_split W hx₀
  let Bkt :=
    ({q : Fin r × Finset (Fin r) // q.1 ∈ q.2} × Finset (Fin m → ZMod (p ^ n))) ⊕
    ((Fin r × {q : Fin r × Fin r // q ∈ NePairs} × Finset (Fin m → ZMod (p ^ n))) ⊕
     (Fin r × {q : Fin r × Fin r // q ∈ NePairs} × {b // b ∈ Bad_union}))
  let V_P : Finset ℝ := NePairs.image fun q => addVal vE (α q.2 - α q.1)
  have hclassify_bkt : ∀ (x₀ : L) (hx₀ : G.eval x₀ ≠ 0),
      ∃ β : Bkt,
        match β with
        | Sum.inl (⟨(j₀, P_in), hj₀⟩, Ks) =>
            Ks = Kset x₀ hx₀ ∧
            ∀ c ∈ Ks, ∃ O : Wn p n E, (∀ i : Fin n, HasValGe vE (O.coeff i) 0) ∧
              WnEq p n (wnMap p n (algebraMap L E) (locWnEval p (wnLinComb p W c) hx₀) - C_ann (⟨(j₀, P_in), hj₀⟩, c)) O
        | Sum.inr (Sum.inl (j₀, q, Ks)) =>
            Ks = Kset x₀ hx₀ ∧
            ∀ c ∈ Ks, ∃ O : Wn p n E, (∀ i : Fin n, HasValGe vE (O.coeff i) 0) ∧
              WnEq p n (wnMap p n (algebraMap L E) (locWnEval p (wnLinComb p W c) hx₀) - C_vert (j₀, q, c)) O
        | Sum.inr (Sum.inr (j₀, q, b)) =>
            addVal vE (algebraMap L E x₀ - α j₀) = poleRadius (L := L) vE hr α x₀ ∧
            addVal vE (algebraMap L E x₀ - α j₀) = addVal vE (α q.1.2 - α q.1.1) ∧
            HasValGt vE ((algebraMap L E x₀ - α j₀) / (α q.1.2 - α q.1.1) - b.1) 0 := by
    intro x₀ hx₀
    obtain ⟨j₀, hj₀_rad⟩ := exists_poleRadius_eq (L := L) vE hr α x₀
    by_cases hV : poleRadius (L := L) vE hr α x₀ ∈ V_P
    · obtain ⟨q_raw, hq_mem, hq_val⟩ := Finset.mem_image.mp hV
      let q : {q : Fin r × Fin r // q ∈ NePairs} := ⟨q_raw, hq_mem⟩
      by_cases hbad : ∃ b ∈ Bad_all j₀ q, HasValGt vE ((algebraMap L E x₀ - α j₀) / (α q.1.2 - α q.1.1) - b) 0
      · obtain ⟨b, hb_mem, hb_gt⟩ := hbad
        have hb_u : b ∈ Bad_union :=
          Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀, Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, hb_mem⟩⟩
        exact ⟨Sum.inr (Sum.inr (j₀, q, ⟨b, hb_u⟩)), hj₀_rad, hj₀_rad.trans hq_val.symm, hb_gt⟩
      · push Not at hbad
        refine ⟨Sum.inr (Sum.inl (j₀, q, Kset x₀ hx₀)), rfl, fun c hc => ?_⟩
        have hc_col : c ∈ rat1WnCollapsedSubmodule v vE p hv_ext hr haG he_pos hG_split W hx₀ :=
          (Finset.mem_filter.mp hc).2
        have hc_col' : ∀ (x : L) (hx : HasValGt v (x - x₀) (poleRadius (L := L) vE hr α x₀)),
            WnEq p n (locWnEval p (wnLinComb p W c)
                (eval_G_ball_const_val v vE hv_ext hr haG he_pos hG_split hx₀ le_rfl (by simpa using hx)).1)
              (locWnEval p (wnLinComb p W c) hx₀) := fun x hx => by
          rw [hlin_eval, hlin_eval]; exact hc_col x hx
        rcases hC_vert (j₀, q, c) x₀ hx₀ hj₀_rad (hj₀_rad.trans hq_val.symm) hc_col' with ⟨b, hb, hgt⟩ | hO
        · exfalso; exact hbad b (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, hb⟩) hgt
        · exact hO
    · let P_in : Finset (Fin r) := Finset.univ.filter fun j =>
        HasValGt vE (α j - α j₀) (addVal vE (algebraMap L E x₀ - α j₀))
      have hj₀_in : j₀ ∈ P_in := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, by rw [sub_self]; exact hasValGt_zero vE _⟩
      have hPin : ∀ j ∈ P_in, HasValGt vE (α j - α j₀) (addVal vE (algebraMap L E x₀ - α j₀)) := fun j hj =>
        (Finset.mem_filter.mp hj).2
      have hPout : ∀ j : Fin r, j ∉ P_in → addVal vE (α j - α j₀) < addVal vE (algebraMap L E x₀ - α j₀) := by
        intro j hj
        have hnot : ¬ HasValGt vE (α j - α j₀) (addVal vE (algebraMap L E x₀ - α j₀)) := fun h =>
          hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        have hne_α : α j - α j₀ ≠ 0 := fun h0 => hnot (Or.inl h0)
        have hj_ne : j₀ ≠ j := fun heq => hne_α (by rw [heq, sub_self])
        have hle : addVal vE (α j - α j₀) ≤ addVal vE (algebraMap L E x₀ - α j₀) :=
          not_lt.mp fun hgt => hnot (Or.inr hgt)
        have hmemV : addVal vE (α j - α j₀) ∈ V_P :=
          Finset.mem_image.mpr ⟨(j₀, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_ne⟩, rfl⟩
        exact lt_of_le_of_ne hle fun heq => hV (by rw [← hj₀_rad, ← heq]; exact hmemV)
      refine ⟨Sum.inl (⟨(j₀, P_in), hj₀_in⟩, Kset x₀ hx₀), rfl, fun c hc => ?_⟩
      have hc_col : c ∈ rat1WnCollapsedSubmodule v vE p hv_ext hr haG he_pos hG_split W hx₀ :=
        (Finset.mem_filter.mp hc).2
      have hc_col' : ∀ (x : L) (hx : HasValGt v (x - x₀) (poleRadius (L := L) vE hr α x₀)),
          WnEq p n (locWnEval p (wnLinComb p W c)
              (eval_G_ball_const_val v vE hv_ext hr haG he_pos hG_split hx₀ le_rfl (by simpa using hx)).1)
            (locWnEval p (wnLinComb p W c) hx₀) := fun x hx => by
        rw [hlin_eval, hlin_eval]; exact hc_col x hx
      exact hC_ann (⟨(j₀, P_in), hj₀_in⟩, c) x₀ hx₀ hj₀_rad hPin hPout hc_col'
  choose bktOf hbktOf using fun x : {x // x ∈ D} => hclassify_bkt x.1 (hD_poleFree x.1 x.2)
  have hBkt_fin : (Set.range bktOf).Finite := Set.toFinite _
  let HitBkt : Finset Bkt := hBkt_fin.toFinset
  choose baseOf hbaseOf using fun β : {β // β ∈ HitBkt} => (Set.Finite.mem_toFinset hBkt_fin).mp β.2
  -- Step 5: Refine each `x ∈ D` by a finite signature `sigOf x : (Fin m → ZMod (p^n)) → {s // s ∈ S_L}`!
  let Sig := (Fin m → ZMod (p ^ n)) → {s // s ∈ S_L}
  let FullBkt := Bkt × Sig
  have hsig_ex : ∀ x : {x // x ∈ D}, ∃ sig : Sig,
      (∀ (jP : {q : Fin r × Finset (Fin r) // q.1 ∈ q.2}) (Ks : Finset (Fin m → ZMod (p ^ n)))
         (hβ : Sum.inl (jP, Ks) ∈ HitBkt),
        bktOf x = Sum.inl (jP, Ks) →
        ∀ c ∈ Ks, WnEq p n (locWnEval p (wnLinComb p W c) (hD_poleFree x.1 x.2) -
                            locWnEval p (wnLinComb p W c) (hD_poleFree _ (baseOf ⟨Sum.inl (jP, Ks), hβ⟩).2)) (sig c).1) ∧
      (∀ (j₀ : Fin r) (q : {q : Fin r × Fin r // q ∈ NePairs}) (Ks : Finset (Fin m → ZMod (p ^ n)))
         (hβ : Sum.inr (Sum.inl (j₀, q, Ks)) ∈ HitBkt),
        bktOf x = Sum.inr (Sum.inl (j₀, q, Ks)) →
        ∀ c ∈ Ks, WnEq p n (locWnEval p (wnLinComb p W c) (hD_poleFree x.1 x.2) -
                            locWnEval p (wnLinComb p W c) (hD_poleFree _ (baseOf ⟨Sum.inr (Sum.inl (j₀, q, Ks)), hβ⟩).2)) (sig c).1) := by
    intro x
    cases hβ_eq : bktOf x with
    | inl p1 =>
      rcases p1 with ⟨jP, Ks⟩
      have hβ : Sum.inl (jP, Ks) ∈ HitBkt := (Set.Finite.mem_toFinset hBkt_fin).mpr ⟨x, hβ_eq⟩
      set x₀ := baseOf ⟨Sum.inl (jP, Ks), hβ⟩
      have hx_spec := hbktOf x; rw [hβ_eq] at hx_spec
      have hx₀_spec := hbktOf x₀; rw [hbaseOf ⟨Sum.inl (jP, Ks), hβ⟩] at hx₀_spec
      have hsub_ex : ∀ c : Fin m → ZMod (p ^ n), ∃ s : {s // s ∈ S_L}, c ∈ Ks →
          WnEq p n (locWnEval p (wnLinComb p W c) (hD_poleFree x.1 x.2) -
                    locWnEval p (wnLinComb p W c) (hD_poleFree x₀.1 x₀.2)) s.1 := fun c => by
        by_cases hc : c ∈ Ks
        · obtain ⟨O₁, hO₁_ge, hO₁_eq⟩ := hx_spec.2 c hc
          obtain ⟨O₂, hO₂_ge, hO₂_eq⟩ := hx₀_spec.2 c hc
          have hdiff_oe : WnEq p n (wnMap p n (algebraMap L E)
              (locWnEval p (wnLinComb p W c) (hD_poleFree x.1 x.2) -
               locWnEval p (wnLinComb p W c) (hD_poleFree x₀.1 x₀.2))) (O₁ - O₂) := by
            rw [map_sub]
            have hrew : wnMap p n (algebraMap L E) (locWnEval p (wnLinComb p W c) (hD_poleFree x.1 x.2)) -
                wnMap p n (algebraMap L E) (locWnEval p (wnLinComb p W c) (hD_poleFree x₀.1 x₀.2)) =
                (wnMap p n (algebraMap L E) (locWnEval p (wnLinComb p W c) (hD_poleFree x.1 x.2)) - C_ann (jP, c)) -
                (wnMap p n (algebraMap L E) (locWnEval p (wnLinComb p W c) (hD_poleFree x₀.1 x₀.2)) - C_ann (jP, c)) := by abel
            rw [hrew]; exact wnEq_sub p hO₁_eq hO₂_eq
          obtain ⟨s, hs_mem, hs_eq⟩ := hSL _ ⟨O₁ - O₂, wn_sub_hasValGe_zero vE p hO₁_ge hO₂_ge, hdiff_oe⟩
          exact ⟨⟨s, hs_mem⟩, fun _ => hs_eq⟩
        · exact ⟨s₀_sub, fun h => (hc h).elim⟩
      choose sig hsig using hsub_ex
      refine ⟨sig, ?_, ?_⟩
      · intro jP' Ks' hβ' heq c hc
        have hpair : (jP, Ks) = (jP', Ks') := Sum.inl.inj heq
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        exact hsig c hc
      · intro j₀ q Ks' _ heq; exact nomatch heq
    | inr p2 =>
      cases p2 with
      | inl p2a =>
        rcases p2a with ⟨j₀, q, Ks⟩
        have hβ : Sum.inr (Sum.inl (j₀, q, Ks)) ∈ HitBkt := (Set.Finite.mem_toFinset hBkt_fin).mpr ⟨x, hβ_eq⟩
        set x₀ := baseOf ⟨Sum.inr (Sum.inl (j₀, q, Ks)), hβ⟩
        have hx_spec := hbktOf x; rw [hβ_eq] at hx_spec
        have hx₀_spec := hbktOf x₀; rw [hbaseOf ⟨Sum.inr (Sum.inl (j₀, q, Ks)), hβ⟩] at hx₀_spec
        have hsub_ex : ∀ c : Fin m → ZMod (p ^ n), ∃ s : {s // s ∈ S_L}, c ∈ Ks →
            WnEq p n (locWnEval p (wnLinComb p W c) (hD_poleFree x.1 x.2) -
                      locWnEval p (wnLinComb p W c) (hD_poleFree x₀.1 x₀.2)) s.1 := fun c => by
          by_cases hc : c ∈ Ks
          · obtain ⟨O₁, hO₁_ge, hO₁_eq⟩ := hx_spec.2 c hc
            obtain ⟨O₂, hO₂_ge, hO₂_eq⟩ := hx₀_spec.2 c hc
            have hdiff_oe : WnEq p n (wnMap p n (algebraMap L E)
                (locWnEval p (wnLinComb p W c) (hD_poleFree x.1 x.2) -
                 locWnEval p (wnLinComb p W c) (hD_poleFree x₀.1 x₀.2))) (O₁ - O₂) := by
              rw [map_sub]
              have hrew : wnMap p n (algebraMap L E) (locWnEval p (wnLinComb p W c) (hD_poleFree x.1 x.2)) -
                  wnMap p n (algebraMap L E) (locWnEval p (wnLinComb p W c) (hD_poleFree x₀.1 x₀.2)) =
                  (wnMap p n (algebraMap L E) (locWnEval p (wnLinComb p W c) (hD_poleFree x.1 x.2)) - C_vert (j₀, q, c)) -
                  (wnMap p n (algebraMap L E) (locWnEval p (wnLinComb p W c) (hD_poleFree x₀.1 x₀.2)) - C_vert (j₀, q, c)) := by abel
              rw [hrew]; exact wnEq_sub p hO₁_eq hO₂_eq
            obtain ⟨s, hs_mem, hs_eq⟩ := hSL _ ⟨O₁ - O₂, wn_sub_hasValGe_zero vE p hO₁_ge hO₂_ge, hdiff_oe⟩
            exact ⟨⟨s, hs_mem⟩, fun _ => hs_eq⟩
          · exact ⟨s₀_sub, fun h => (hc h).elim⟩
        choose sig hsig using hsub_ex
        refine ⟨sig, ?_, ?_⟩
        · intro jP' Ks' _ heq; exact nomatch heq
        · intro j₀' q' Ks' hβ' heq c hc
          have htriple : (j₀, q, Ks) = (j₀', q', Ks') := Sum.inl.inj (Sum.inr.inj heq)
          rcases Prod.mk.inj htriple with ⟨rfl, hqK⟩
          rcases Prod.mk.inj hqK with ⟨rfl, rfl⟩
          exact hsig c hc
      | inr p2b =>
        refine ⟨fun _ => s₀_sub, ?_, ?_⟩
        · intro jP' Ks' _ heq; exact nomatch heq
        · intro j₀' q' Ks' _ heq; exact nomatch heq
  choose sigOf hsigOf using hsig_ex
  -- Step 6: Any two `x₁, x₂ ∈ D` with the SAME `(bktOf, sigOf)` agree on ALL collapsed combinations of `x₂`!
  have hsame_coset : ∀ (x₁ x₂ : {x // x ∈ D}),
      bktOf x₁ = bktOf x₂ → sigOf x₁ = sigOf x₂ →
      ∀ c ∈ rat1WnCollapsedSubmodule v vE p hv_ext hr haG he_pos hG_split W (hD_poleFree x₂.1 x₂.2),
        WnEq p n (locWnEval p (wnLinComb p W c) (hD_poleFree x₁.1 x₁.2))
                 (locWnEval p (wnLinComb p W c) (hD_poleFree x₂.1 x₂.2)) := by
    intro x₁ x₂ hbkt hsig c hc
    have hb1 := hbktOf x₁
    have hb2 := hbktOf x₂
    cases hβ : bktOf x₂ with
    | inl p1 =>
      rcases p1 with ⟨jP, Ks⟩
      rw [hβ] at hb2
      have hc_Ks : c ∈ Ks := hb2.1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
      have hβ_hit : Sum.inl (jP, Ks) ∈ HitBkt := (Set.Finite.mem_toFinset hBkt_fin).mpr ⟨x₂, hβ⟩
      have h1 := (hsigOf x₁).1 jP Ks hβ_hit (hbkt.trans hβ) c hc_Ks
      have h2 := (hsigOf x₂).1 jP Ks hβ_hit hβ c hc_Ks
      rw [hsig] at h1
      have hdiff := wnEq_sub p h1 h2
      have hrew1 : (locWnEval p (wnLinComb p W c) (hD_poleFree x₁.1 x₁.2) -
            locWnEval p (wnLinComb p W c) (hD_poleFree _ (baseOf ⟨Sum.inl (jP, Ks), hβ_hit⟩).2)) -
          (locWnEval p (wnLinComb p W c) (hD_poleFree x₂.1 x₂.2) -
            locWnEval p (wnLinComb p W c) (hD_poleFree _ (baseOf ⟨Sum.inl (jP, Ks), hβ_hit⟩).2)) =
          locWnEval p (wnLinComb p W c) (hD_poleFree x₁.1 x₁.2) -
          locWnEval p (wnLinComb p W c) (hD_poleFree x₂.1 x₂.2) := by abel
      rw [hrew1, sub_self] at hdiff; unfold WnEq at hdiff ⊢; rwa [sub_zero] at hdiff
    | inr p2 =>
      cases p2 with
      | inl p2a =>
        rcases p2a with ⟨j₀, q, Ks⟩
        rw [hβ] at hb2
        have hc_Ks : c ∈ Ks := hb2.1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
        have hβ_hit : Sum.inr (Sum.inl (j₀, q, Ks)) ∈ HitBkt := (Set.Finite.mem_toFinset hBkt_fin).mpr ⟨x₂, hβ⟩
        have h1 := (hsigOf x₁).2 j₀ q Ks hβ_hit (hbkt.trans hβ) c hc_Ks
        have h2 := (hsigOf x₂).2 j₀ q Ks hβ_hit hβ c hc_Ks
        rw [hsig] at h1
        have hdiff := wnEq_sub p h1 h2
        have hrew1 : (locWnEval p (wnLinComb p W c) (hD_poleFree x₁.1 x₁.2) -
              locWnEval p (wnLinComb p W c) (hD_poleFree _ (baseOf ⟨Sum.inr (Sum.inl (j₀, q, Ks)), hβ_hit⟩).2)) -
            (locWnEval p (wnLinComb p W c) (hD_poleFree x₂.1 x₂.2) -
              locWnEval p (wnLinComb p W c) (hD_poleFree _ (baseOf ⟨Sum.inr (Sum.inl (j₀, q, Ks)), hβ_hit⟩).2)) =
            locWnEval p (wnLinComb p W c) (hD_poleFree x₁.1 x₁.2) -
            locWnEval p (wnLinComb p W c) (hD_poleFree x₂.1 x₂.2) := by abel
        rw [hrew1, sub_self] at hdiff; unfold WnEq at hdiff ⊢; rwa [sub_zero] at hdiff
      | inr p2b =>
        rcases p2b with ⟨j₀, q, b⟩
        rw [hβ] at hb2; rw [hbkt, hβ] at hb1
        set π_v := α q.1.2 - α q.1.1
        have hπv_ne : π_v ≠ 0 := hπ_ne q
        have hdiff_gt : HasValGt vE ((algebraMap L E x₁.1 - algebraMap L E x₂.1) / π_v) 0 := by
          have hrew : (algebraMap L E x₁.1 - algebraMap L E x₂.1) / π_v =
              ((algebraMap L E x₁.1 - α j₀) / π_v - b.1) - ((algebraMap L E x₂.1 - α j₀) / π_v - b.1) := by ring
          rw [hrew]; exact hasValGt_sub vE hb1.2.2 hb2.2.2
        have hmul_gt : HasValGt vE (algebraMap L E (x₁.1 - x₂.1)) (addVal vE π_v) := by
          have hrew : algebraMap L E (x₁.1 - x₂.1) = π_v * ((algebraMap L E x₁.1 - algebraMap L E x₂.1) / π_v) := by
            rw [map_sub]; field_simp [hπv_ne]
          rw [hrew]
          have hm := hasValGt_mul_of_ge_gt vE (Or.inr (le_refl (addVal vE π_v))) hdiff_gt
          rwa [add_zero] at hm
        have hx1_in_ball : HasValGt v (x₁.1 - x₂.1) (poleRadius (L := L) vE hr α x₂.1) := by
          rw [← hb2.1, hb2.2.1]
          unfold HasValGt at hmul_gt ⊢
          rwa [map_eq_zero_iff (algebraMap L E) (algebraMap L E).injective, haddVal_ext] at hmul_gt
        have hcol_x1 := hc x₁.1 hx1_in_ball
        rw [hlin_eval, hlin_eval]
        exact hcol_x1
  -- Step 7: Index all hit `(bkt, sig)` pairs via `Set.toFinite (Set.range fullOf)` (fast, no giant `Finset.univ`!)
  let fullOf : {x // x ∈ D} → FullBkt := fun x => (bktOf x, sigOf x)
  have hImg_fin : (Set.range fullOf).Finite := Set.toFinite _
  let HitFull : Finset FullBkt := hImg_fin.toFinset
  let eFull : Fin HitFull.card ≃ {fb // fb ∈ HitFull} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe HitFull)).symm
  choose witOf hwit_eq using fun k : Fin HitFull.card =>
    (Set.Finite.mem_toFinset hImg_fin).mp (eFull k).2
  have hwit_bkt : ∀ k : Fin HitFull.card, bktOf (witOf k) = (eFull k).1.1 := fun k =>
    congrArg Prod.fst (hwit_eq k)
  have hwit_sig : ∀ k : Fin HitFull.card, sigOf (witOf k) = (eFull k).1.2 := fun k =>
    congrArg Prod.snd (hwit_eq k)
  refine ⟨HitFull.card,
    fun k => rat1WnCollapsedSubmodule v vE p hv_ext hr haG he_pos hG_split W (hD_poleFree (witOf k).1 (witOf k).2),
    fun k i => locWnEval p (W i) (hD_poleFree (witOf k).1 (witOf k).2),
    fun ξ => ?_⟩
  constructor
  · rintro ⟨x, hx, hsol⟩
    let xs : {x // x ∈ D} := ⟨x, hx⟩
    have hfb_mem : fullOf xs ∈ HitFull :=
      (Set.Finite.mem_toFinset hImg_fin).mpr ⟨xs, rfl⟩
    let k : Fin HitFull.card := eFull.symm ⟨fullOf xs, hfb_mem⟩
    have hwk_bkt : bktOf xs = bktOf (witOf k) := by
      have h1 := hwit_bkt k; dsimp only [k] at h1; simp only [Equiv.apply_symm_apply] at h1; exact h1.symm
    have hwk_sig : sigOf xs = sigOf (witOf k) := by
      have h1 := hwit_sig k; dsimp only [k] at h1; simp only [Equiv.apply_symm_apply] at h1; exact h1.symm
    refine ⟨k, fun c hc => ?_⟩
    have hsame := hsame_coset xs (witOf k) hwk_bkt hwk_sig c hc
    rw [hlin_eval, hlin_eval] at hsame
    exact wnEq_trans p (wnEq_symm p (wnEq_linComb p c hsol)) hsame
  · rintro ⟨k, hk⟩
    have haff : ∀ c ∈ rat1WnCollapsedSubmodule v vE p hv_ext hr haG he_pos hG_split W
        (hD_poleFree (witOf k).1 (witOf k).2),
        WnEq p n (wnLinComb p (fun i => locWnEval p (W i) (hD_poleFree (witOf k).1 (witOf k).2)) c)
                 (wnLinComb p ξ c) := fun c hc => wnEq_symm p (hk c hc)
    obtain ⟨x, hx_ball, hsol⟩ := (exact_rat1_shell_Wn_image v vE p hv_ext hHensel hNontriv hr hn haG he_pos hG_split
      W (hD_poleFree (witOf k).1 (witOf k).2) ξ).mpr haff
    exact ⟨x, hD_ball (witOf k).1 (witOf k).2 x hx_ball, hsol⟩

/-- **COROLLARY 2C' (Full Punctured Affine Line `{x : L | G.eval x ≠ 0}`, Including `r = 0` Polynomials, ALL `n ≥ 1`!):** -/
theorem rat1_general_full_domain_finite_union_cosets_Wn
    [PerfectRing L p] [PerfectRing E p] [FiniteDimensional L E]
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHensel_E : ∀ u : E, vE u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes_E : ∃ S : Finset E, ∀ u : E, HasValGe vE u 0 → ∃ s ∈ S, ASEq p u s)
    {r n m : ℕ} (hn : 1 ≤ n) {G : Polynomial L}
    {aG : E} (haG : aG ≠ 0) {α : Fin r → E} (hα_inj : Function.Injective α) {e : Fin r → ℕ}
    (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : G.map (algebraMap L E) = Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    (W : Fin m → Wn p n (Localization.Away G)) :
    ∃ (N : ℕ) (S : Fin N → Submodule (ZMod (p ^ n)) (Fin m → ZMod (p ^ n)))
      (a : Fin N → Fin m → Wn p n L),
      ∀ ξ : Fin m → Wn p n L,
        (∃ (x : L) (hx : G.eval x ≠ 0), ∀ i : Fin m, WnEq p n (locWnEval p (W i) hx) (ξ i)) ↔
        ∃ k : Fin N, ∀ c ∈ S k,
          WnEq p n (wnLinComb p ξ c) (wnLinComb p (a k) c) := by
  classical
  cases r with
  | zero =>
    have hG_deg0 : G.natDegree = 0 := by
      have h1 : (G.map (algebraMap L E)).natDegree = 0 := by rw [hG_split]; simp [Polynomial.natDegree_C]
      rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap L E).injective] at h1
    have hG_C : G = Polynomial.C (G.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hG_deg0
    have hG0_ne : G.coeff 0 ≠ 0 := fun h0 => by
      have hG0 : G = 0 := by rw [hG_C, h0, map_zero]
      rw [hG0, Polynomial.map_zero] at hG_split
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hG_split
      exact haG (Polynomial.C_eq_zero.mp hG_split.symm)
    have hpoly_of : ∀ (i : Fin m) (j : Fin n), ∃ P : Polynomial L,
        ∀ (x : L) (hx : G.eval x ≠ 0), locEvalHom x hx ((W i).coeff j) = P.eval x := fun i j => by
      obtain ⟨⟨f, ⟨_, k, rfl⟩⟩, hFeq⟩ := IsLocalization.surj (Submonoid.powers G) ((W i).coeff j)
      refine ⟨Polynomial.C ((G.coeff 0) ^ k)⁻¹ * f, fun x hx => ?_⟩
      have hGx : G.eval x = G.coeff 0 := by conv_lhs => rw [hG_C]; simp
      have h1 := congrArg (locEvalHom x hx) hFeq
      rw [map_mul] at h1
      have hlift : ∀ H : Polynomial L, locEvalHom x hx (algebraMap (Polynomial L) (Localization.Away G) H) = H.eval x :=
        fun H => by dsimp only [locEvalHom]; rw [IsLocalization.Away.lift_eq]; rfl
      rw [hlift, hlift] at h1
      simp only [Polynomial.eval_pow, hGx] at h1
      rw [Polynomial.eval_mul, Polynomial.eval_C, ← div_eq_inv_mul, eq_div_iff (pow_ne_zero k hG0_ne)]
      exact h1
    choose P hP using hpoly_of
    have hGx_ne : ∀ x : L, G.eval x ≠ 0 := fun x => by rw [hG_C, Polynomial.eval_C]; exact hG0_ne
    let toMv : Polynomial L →+* MvPolynomial (Fin 1) L :=
      (Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) L)).toRingHom
    have htoMv_ev : ∀ (Q : Polynomial L) (x : L), MvPolynomial.eval (fun _ : Fin 1 => x) (toMv Q) = Q.eval x := fun Q x => by
      dsimp only [toMv]; induction Q using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, Polynomial.eval_add, h₁, h₂]
      | monomial k a => simp [Polynomial.aeval_monomial]
    let Wmv : Fin m → Wn p n (MvPolynomial (Fin 1) L) := fun i =>
      TruncatedWittVector.mk p fun j => toMv (P i j)
    have hWmv_ev : ∀ (x : L) (hx : G.eval x ≠ 0) (i : Fin m),
        mvWnEval p (Wmv i) (fun _ : Fin 1 => x) = locWnEval p (W i) hx := fun x hx i => by
      ext j
      rw [coeff_mvWnEval, coeff_locWnEval]
      dsimp only [Wmv]; rw [TruncatedWittVector.coeff_mk, htoMv_ev, hP i j x hx]
    refine ⟨1, fun _ => mvWnGlobalCollapsedSubmodule p Wmv,
      fun _ i => mvWnEval p (Wmv i) 0, fun ξ => ?_⟩
    have hglob := exact_multivar_Wn_global_image v p hHensel hNontriv hn Wmv ξ
    constructor
    · rintro ⟨x, hx, hsol⟩
      refine ⟨0, fun c hc => ?_⟩
      have h1 := hglob.mp ⟨fun _ => x, fun i => by rw [hWmv_ev x hx i]; exact hsol i⟩ c hc
      exact wnEq_symm p h1
    · rintro ⟨_, hk⟩
      obtain ⟨xv, hxv⟩ := hglob.mpr fun c hc => wnEq_symm p (hk c hc)
      refine ⟨xv 0, hGx_ne (xv 0), fun i => ?_⟩
      have hxv_eq : (fun _ : Fin 1 => xv 0) = xv := funext fun j => by rw [Subsingleton.elim j 0]
      rw [← hWmv_ev (xv 0) (hGx_ne (xv 0)) i, hxv_eq]
      exact hxv i
  | succ r' =>
    exact rat1_general_global_finite_union_cosets_Wn v vE p hv_ext hHensel hHensel_E hNontriv hFinRes_E
      (Nat.succ_pos r') hn haG hα_inj he_pos hG_split W {x : L | G.eval x ≠ 0} (fun _ hx => hx)
      (fun x₀ hx₀ x hx => (eval_G_ball_const_val v vE hv_ext (Nat.succ_pos r') haG he_pos hG_split hx₀ le_rfl (by simpa using hx)).1)

/-- **COROLLARY 2D (Split-Denominator Pure-`L` Global 1-Variable Rational $W_n$ Theorem — ALL `n ≥ 1`!):** -/
theorem rat1_split_global_finite_union_cosets_Wn
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {r n m : ℕ} (hn : 1 ≤ n) {G : Polynomial L}
    {aG : L} (haG : aG ≠ 0) {α : Fin r → L} (hα_inj : Function.Injective α) {e : Fin r → ℕ}
    (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : G = Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    (W : Fin m → Wn p n (Localization.Away G)) :
    ∃ (N : ℕ) (S : Fin N → Submodule (ZMod (p ^ n)) (Fin m → ZMod (p ^ n)))
      (a : Fin N → Fin m → Wn p n L),
      ∀ ξ : Fin m → Wn p n L,
        (∃ (x : L) (hx : G.eval x ≠ 0), ∀ i : Fin m, WnEq p n (locWnEval p (W i) hx) (ξ i)) ↔
        ∃ k : Fin N, ∀ c ∈ S k,
          WnEq p n (wnLinComb p ξ c) (wnLinComb p (a k) c) :=
  rat1_general_full_domain_finite_union_cosets_Wn (L := L) (E := L) v v p
    (fun _ => rfl) hHensel hHensel hNontriv hFinRes hn haG hα_inj he_pos
    (by simpa [Polynomial.map_id] using hG_split) W

/-- **COROLLARY 2E (Localization-Free Coordinatewise 1-Variable Rational Witt Tuple `(f_{i,j}/g_{i,j})`, ALL `n ≥ 1`!):** -/
theorem rat1_poly_frac_global_finite_union_cosets_Wn
    [PerfectRing L p] [PerfectRing E p] [FiniteDimensional L E]
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHensel_E : ∀ u : E, vE u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes_E : ∃ S : Finset E, ∀ u : E, HasValGe vE u 0 → ∃ s ∈ S, ASEq p u s)
    {r n m : ℕ} (hn : 1 ≤ n) (f g : Fin m → Fin n → Polynomial L)
    {aG : E} (haG : aG ≠ 0) {α : Fin r → E} (hα_inj : Function.Injective α) {e : Fin r → ℕ}
    (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : (∏ ij : Fin m × Fin n, g ij.1 ij.2).map (algebraMap L E) =
      Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j) :
    ∃ (N : ℕ) (S : Fin N → Submodule (ZMod (p ^ n)) (Fin m → ZMod (p ^ n)))
      (a : Fin N → Fin m → Wn p n L),
      ∀ ξ : Fin m → Wn p n L,
        (∃ x : L, (∀ i j, (g i j).eval x ≠ 0) ∧
          ∀ i : Fin m, WnEq p n (TruncatedWittVector.mk p fun j => (f i j).eval x / (g i j).eval x) (ξ i)) ↔
        ∃ k : Fin N, ∀ c ∈ S k,
          WnEq p n (wnLinComb p ξ c) (wnLinComb p (a k) c) := by
  classical
  let G : Polynomial L := ∏ ij : Fin m × Fin n, g ij.1 ij.2
  let W : Fin m → Wn p n (Localization.Away G) := fun i =>
    TruncatedWittVector.mk p fun j =>
      IsLocalization.mk' (Localization.Away G)
        (f i j * ∏ pq ∈ Finset.univ.erase (i, j), g pq.1 pq.2)
        (⟨G ^ 1, 1, rfl⟩ : Submonoid.powers G)
  obtain ⟨N, S, a, hspec⟩ := rat1_general_full_domain_finite_union_cosets_Wn v vE p
    hv_ext hHensel hHensel_E hNontriv hFinRes_E hn haG hα_inj he_pos hG_split W
  refine ⟨N, S, a, fun ξ => ?_⟩
  rw [← hspec ξ]
  have hWi_eval : ∀ (x : L) (hGx : G.eval x ≠ 0) (i : Fin m),
      locWnEval p (W i) hGx = TruncatedWittVector.mk p fun j => (f i j).eval x / (g i j).eval x := fun x hGx i => by
    have hgx : ∀ (p' : Fin m) (q' : Fin n), (g p' q').eval x ≠ 0 := fun p' q' => by
      dsimp only [G] at hGx; rw [Polynomial.eval_prod] at hGx
      exact (Finset.prod_ne_zero_iff.mp hGx) (p', q') (Finset.mem_univ _)
    ext j
    rw [coeff_locWnEval, TruncatedWittVector.coeff_mk, TruncatedWittVector.coeff_mk, locEvalHom_mk, pow_one,
      Polynomial.eval_mul, Polynomial.eval_prod]
    have hG_sp : G.eval x = (g i j).eval x * ∏ pq ∈ Finset.univ.erase (i, j), (g pq.1 pq.2).eval x := by
      dsimp only [G]; rw [Polynomial.eval_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (i, j))]
    have hpr_ne : ∏ pq ∈ Finset.univ.erase (i, j), (g pq.1 pq.2).eval x ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun pq _ => hgx pq.1 pq.2
    rw [hG_sp]; field_simp [hgx i j, hpr_ne]
  constructor
  · rintro ⟨x, hgx, hsol⟩
    have hGx : G.eval x ≠ 0 := by
      dsimp only [G]; rw [Polynomial.eval_prod]
      exact Finset.prod_ne_zero_iff.mpr fun pq _ => hgx pq.1 pq.2
    refine ⟨x, hGx, fun i => ?_⟩
    rw [hWi_eval x hGx i]; exact hsol i
  · rintro ⟨x, hGx, hsol⟩
    have hgx : ∀ i j, (g i j).eval x ≠ 0 := fun i j => by
      have hGx' : (∏ ij : Fin m × Fin n, g ij.1 ij.2).eval x ≠ 0 := hGx
      rw [Polynomial.eval_prod] at hGx'
      exact (Finset.prod_ne_zero_iff.mp hGx') (i, j) (Finset.mem_univ _)
    refine ⟨x, hgx, fun i => ?_⟩
    rw [← hWi_eval x hGx i]; exact hsol i

/-- **COROLLARY 2F (Arbitrary Open/Closed Valuation Balls & Annuli Centered at ANY `x_c ∈ L`, ALL `n ≥ 1`!):** -/
theorem rat1_poly_frac_ball_annulus_finite_union_cosets_Wn
    [PerfectRing L p] [PerfectRing E p] [FiniteDimensional L E]
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHensel_E : ∀ u : E, vE u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes_E : ∃ S : Finset E, ∀ u : E, HasValGe vE u 0 → ∃ s ∈ S, ASEq p u s)
    {r n m : ℕ} (hn : 1 ≤ n) (f g : Fin m → Fin n → Polynomial L) (x_c : L) (I : Set ℝ)
    {aG : E} (haG : aG ≠ 0) {α : Fin r → E} (hα_inj : Function.Injective α) {e : Fin r → ℕ}
    (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : ((Polynomial.X - Polynomial.C x_c) * ∏ ij : Fin m × Fin n, g ij.1 ij.2).map (algebraMap L E) =
      Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j) :
    ∃ (N : ℕ) (S : Fin N → Submodule (ZMod (p ^ n)) (Fin m → ZMod (p ^ n)))
      (a : Fin N → Fin m → Wn p n L),
      ∀ ξ : Fin m → Wn p n L,
        (∃ x : L, (∀ i j, (g i j).eval x ≠ 0) ∧ x ≠ x_c ∧ addVal v (x - x_c) ∈ I ∧
          ∀ i : Fin m, WnEq p n (TruncatedWittVector.mk p fun j => (f i j).eval x / (g i j).eval x) (ξ i)) ↔
        ∃ k : Fin N, ∀ c ∈ S k,
          WnEq p n (wnLinComb p ξ c) (wnLinComb p (a k) c) := by
  classical
  let G : Polynomial L := (Polynomial.X - Polynomial.C x_c) * ∏ ij : Fin m × Fin n, g ij.1 ij.2
  have hr : 1 ≤ r := by
    by_contra hlt
    have hr0 : r = 0 := by omega
    have hev : (G.map (algebraMap L E)).eval (algebraMap L E x_c) = 0 := by
      dsimp only [G]; rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; simp
    rw [hG_split] at hev; subst hr0
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Polynomial.eval_C] at hev
    exact haG hev
  have hxc_root : ∃ j_c : Fin r, α j_c = algebraMap L E x_c := by
    have hev : (G.map (algebraMap L E)).eval (algebraMap L E x_c) = 0 := by
      dsimp only [G]; rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; simp
    rw [hG_split, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hev
    have hprod0 : ∏ j : Fin r, ((Polynomial.X - Polynomial.C (α j)) ^ e j).eval (algebraMap L E x_c) = 0 :=
      (mul_eq_zero.mp hev).resolve_left haG
    obtain ⟨j_c, _, hjc⟩ := Finset.prod_eq_zero_iff.mp hprod0
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hjc
    exact ⟨j_c, (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hjc)).symm⟩
  obtain ⟨j_c, hj_c⟩ := hxc_root
  have haddVal_ext : ∀ z : L, addVal vE (algebraMap L E z) = addVal v z := addVal_algebraMap_ext v vE hv_ext
  let D : Set L := {x : L | G.eval x ≠ 0 ∧ addVal v (x - x_c) ∈ I}
  have hD_ball : ∀ x₀ ∈ D, ∀ x : L, HasValGt v (x - x₀) (poleRadius (L := L) vE hr α x₀) → x ∈ D := by
    intro x₀ hx₀ x hx_ball
    refine ⟨(eval_G_ball_const_val v vE hv_ext hr haG he_pos hG_split hx₀.1 le_rfl (by simpa using hx_ball)).1, ?_⟩
    have hx₀_ne : x₀ - x_c ≠ 0 := fun h0 => hx₀.1 (by dsimp only [G]; simp [sub_eq_zero.mp h0])
    have hle_rad : addVal v (x₀ - x_c) ≤ poleRadius (L := L) vE hr α x₀ := by
      rw [← haddVal_ext, map_sub, ← hj_c]; exact le_poleRadius (L := L) vE hr α x₀ j_c
    have hgt : HasValGt v (x - x₀) (addVal v (x₀ - x_c)) := hasValGt_mono v hle_rad hx_ball
    have hrew : x - x_c = (x₀ - x_c) + (x - x₀) := by ring
    have ⟨_, hval⟩ := addVal_add_eq_of_hasValGt v hx₀_ne hgt
    rw [hrew, hval]; exact hx₀.2
  let W : Fin m → Wn p n (Localization.Away G) := fun i =>
    TruncatedWittVector.mk p fun j =>
      IsLocalization.mk' (Localization.Away G)
        (f i j * (Polynomial.X - Polynomial.C x_c) * ∏ pq ∈ Finset.univ.erase (i, j), g pq.1 pq.2)
        (⟨G ^ 1, 1, rfl⟩ : Submonoid.powers G)
  obtain ⟨N, S, a, hspec⟩ := rat1_general_global_finite_union_cosets_Wn v vE p
    hv_ext hHensel hHensel_E hNontriv hFinRes_E hr hn haG hα_inj he_pos hG_split W D (fun _ hx => hx.1) hD_ball
  refine ⟨N, S, a, fun ξ => ?_⟩
  rw [← hspec ξ]
  have hWi_eval : ∀ (x : L) (hGx : G.eval x ≠ 0) (i : Fin m),
      locWnEval p (W i) hGx = TruncatedWittVector.mk p fun j => (f i j).eval x / (g i j).eval x := fun x hGx i => by
    have hxc : x - x_c ≠ 0 := fun h0 => hGx (by dsimp only [G]; simp [sub_eq_zero.mp h0])
    have hgx : ∀ (p' : Fin m) (q' : Fin n), (g p' q').eval x ≠ 0 := fun p' q' => by
      dsimp only [G] at hGx; rw [Polynomial.eval_mul, Polynomial.eval_prod] at hGx
      exact (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hGx)) (p', q') (Finset.mem_univ _)
    ext j
    rw [coeff_locWnEval, TruncatedWittVector.coeff_mk, TruncatedWittVector.coeff_mk, locEvalHom_mk, pow_one,
      Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_prod]
    have hG_ev : G.eval x = (x - x_c) * ((g i j).eval x * ∏ pq ∈ Finset.univ.erase (i, j), (g pq.1 pq.2).eval x) := by
      dsimp only [G]; rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (i, j))]
    have hpr_ne : ∏ pq ∈ Finset.univ.erase (i, j), (g pq.1 pq.2).eval x ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun pq _ => hgx pq.1 pq.2
    rw [hG_ev]; field_simp [hxc, hgx i j, hpr_ne]
  constructor
  · rintro ⟨x, hgx, hxc, hI, hsol⟩
    have hGx : G.eval x ≠ 0 := by
      dsimp only [G]; rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_prod]
      exact mul_ne_zero (sub_ne_zero.mpr hxc) (Finset.prod_ne_zero_iff.mpr fun pq _ => hgx pq.1 pq.2)
    refine ⟨x, ⟨hGx, hI⟩, fun i => ?_⟩
    rw [hWi_eval x hGx i]; exact hsol i
  · rintro ⟨x, ⟨hGx, hI⟩, hsol⟩
    have hxc : x ≠ x_c := fun h0 => hGx (by dsimp only [G]; simp [h0])
    have hgx : ∀ i j, (g i j).eval x ≠ 0 := fun i j => by
      dsimp only [G] at hGx; rw [Polynomial.eval_mul, Polynomial.eval_prod] at hGx
      exact (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hGx)) (i, j) (Finset.mem_univ _)
    refine ⟨x, hgx, hxc, hI, fun i => ?_⟩
    rw [← hWi_eval x hGx i]; exact hsol i

end GlobalRat1WnMaster

/-! ## Section 3: Universal Multivariable Tropical Monomial-Dominance & Hensel-Smooth $W_n$ Engines (Target 4B Foundations) -/

section TropicalAndHenselEngines

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p]

local instance instCharPMvLaurentL3 (k : ℕ) : CharP (MvLaurent k L) p := charP_mvLaurent p k

/-- Standardized predicate: a set `Img : Set (Fin m → Wn p n L)` (up to `WnEq p n`) is a
finite union of affine `ZMod (p^n)`-cosets. -/
def IsFiniteUnionAffineCosetsWn {n m : ℕ} (P : (Fin m → Wn p n L) → Prop) : Prop :=
  ∃ (N : ℕ) (S : Fin N → Submodule (ZMod (p ^ n)) (Fin m → ZMod (p ^ n)))
    (a : Fin N → Fin m → Wn p n L),
    ∀ ξ : Fin m → Wn p n L,
      P ξ ↔ ∃ k : Fin N, ∀ c ∈ S k,
        WnEq p n (wnLinComb p ξ c) (wnLinComb p (a k) c)

/-- Closure of `IsFiniteUnionAffineCosetsWn` under binary union. -/
lemma isFiniteUnionAffineCosetsWn_or {n m : ℕ} {P Q : (Fin m → Wn p n L) → Prop}
    (hP : IsFiniteUnionAffineCosetsWn p P) (hQ : IsFiniteUnionAffineCosetsWn p Q) :
    IsFiniteUnionAffineCosetsWn p (fun ξ => P ξ ∨ Q ξ) := by
  obtain ⟨N₁, S₁, a₁, h₁⟩ := hP
  obtain ⟨N₂, S₂, a₂, h₂⟩ := hQ
  refine ⟨N₁ + N₂,
    fun k => if hk : k.1 < N₁ then S₁ ⟨k.1, hk⟩ else S₂ ⟨k.1 - N₁, by omega⟩,
    fun k => if hk : k.1 < N₁ then a₁ ⟨k.1, hk⟩ else a₂ ⟨k.1 - N₁, by omega⟩,
    fun ξ => ?_⟩
  dsimp only
  rw [h₁ ξ, h₂ ξ]
  constructor
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · refine ⟨⟨k.1, by omega⟩, ?_⟩
      simp only [k.2, ↓reduceDIte]; exact hk
    · refine ⟨⟨N₁ + k.1, by omega⟩, ?_⟩
      have hnot : ¬ N₁ + k.1 < N₁ := by omega
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]; exact hk
  · rintro ⟨k, hk⟩
    by_cases hlt : k.1 < N₁
    · left; refine ⟨⟨k.1, hlt⟩, ?_⟩; simpa only [hlt, ↓reduceDIte] using hk
    · right; refine ⟨⟨k.1 - N₁, by omega⟩, ?_⟩; simpa only [hlt, ↓reduceDIte] using hk

/-- Empty predicate is a finite union of `0` affine cosets. -/
lemma isFiniteUnionAffineCosetsWn_false {n m : ℕ} :
    IsFiniteUnionAffineCosetsWn (L := L) p (fun _ : Fin m → Wn p n L => False) :=
  ⟨0, fun k => k.elim0, fun k => k.elim0, fun _ => by simp⟩

/-- Closure of `IsFiniteUnionAffineCosetsWn` under finite `Finset`-indexed unions. -/
lemma isFiniteUnionAffineCosetsWn_biUnion {n m : ℕ} {ι : Type*} (s : Finset ι)
    (P : ι → (Fin m → Wn p n L) → Prop)
    (hP : ∀ i ∈ s, IsFiniteUnionAffineCosetsWn p (P i)) :
    IsFiniteUnionAffineCosetsWn p (fun ξ => ∃ i ∈ s, P i ξ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have heq : (fun ξ : Fin m → Wn p n L => ∃ i ∈ (∅ : Finset ι), P i ξ) = fun _ => False := by
      ext ξ; simp
    rw [heq]; exact isFiniteUnionAffineCosetsWn_false p
  | insert a s ha ih =>
    have heq : (fun ξ : Fin m → Wn p n L => ∃ i ∈ insert a s, P i ξ) =
        fun ξ => P a ξ ∨ ∃ i ∈ s, P i ξ := by
      ext ξ; simp
    rw [heq]
    exact isFiniteUnionAffineCosetsWn_or p (hP a (Finset.mem_insert_self a s))
      (ih fun i hi => hP i (Finset.mem_insert_of_mem hi))

/-- Evaluation of `Localization.Away H` (`H : MvLaurent k L`) at `x ∈ (Lˣ)^k` where `H(x) ≠ 0`. -/
def mvLaurentLocEvalHom {k : ℕ} {H : MvLaurent k L} (x : Fin k → L) (hx : ∀ j : Fin k, x j ≠ 0)
    (hH : mvLaurentEval x H ≠ 0) : Localization.Away H →+* L :=
  IsLocalization.Away.lift H (isUnit_iff_ne_zero.mpr (show mvLaurentEvalHom x hx H ≠ 0 from hH))

omit [Fact (Nat.Prime p)] [CharP L p] in
lemma mvLaurentLocEvalHom_mk {k : ℕ} {H : MvLaurent k L} (x : Fin k → L) (hx : ∀ j : Fin k, x j ≠ 0)
    (hH : mvLaurentEval x H ≠ 0) (f : MvLaurent k L) (d : ℕ) :
    mvLaurentLocEvalHom x hx hH
      (IsLocalization.mk' (Localization.Away H) f (⟨H ^ d, d, rfl⟩ : Submonoid.powers H)) =
    mvLaurentEval x f / (mvLaurentEval x H) ^ d := by
  have hHd : (mvLaurentEval x H) ^ d ≠ 0 := pow_ne_zero d hH
  rw [eq_div_iff hHd]
  have hspec := IsLocalization.mk'_spec' (Localization.Away H) f (⟨H ^ d, d, rfl⟩ : Submonoid.powers H)
  have h1 := congrArg (mvLaurentLocEvalHom x hx hH) hspec
  rw [map_mul] at h1
  have hlift : ∀ g : MvLaurent k L,
      mvLaurentLocEvalHom x hx hH (algebraMap (MvLaurent k L) (Localization.Away H) g) = mvLaurentEval x g := fun g => by
    dsimp only [mvLaurentLocEvalHom]; rw [IsLocalization.Away.lift_eq]; rfl
  rw [hlift, hlift] at h1
  have hpow : mvLaurentEval x (H ^ d) = (mvLaurentEval x H) ^ d := by
    change mvLaurentEvalHom x hx (H ^ d) = (mvLaurentEvalHom x hx H) ^ d
    exact map_pow (mvLaurentEvalHom x hx) H d
  rw [hpow, mul_comm] at h1
  exact h1

/-- Evaluation of a Witt vector in `Wn p n (Localization.Away H)` at `x ∈ (Lˣ)^k` where `H(x) ≠ 0`. -/
def mvLaurentLocWnEval {n k : ℕ} {H : MvLaurent k L} (W : Wn p n (Localization.Away H))
    {x : Fin k → L} (hx : ∀ j : Fin k, x j ≠ 0) (hH : mvLaurentEval x H ≠ 0) : Wn p n L :=
  wnMap p n (mvLaurentLocEvalHom x hx hH) W

omit [CharP L p] in
lemma coeff_mvLaurentLocWnEval {n k : ℕ} {H : MvLaurent k L} (W : Wn p n (Localization.Away H))
    {x : Fin k → L} (hx : ∀ j : Fin k, x j ≠ 0) (hH : mvLaurentEval x H ≠ 0) (i : Fin n) :
    (mvLaurentLocWnEval p W hx hH).coeff i = mvLaurentLocEvalHom x hx hH (W.coeff i) :=
  coeff_wnMap p n (mvLaurentLocEvalHom x hx hH) W i

/-- Canonical ring homomorphism `MvPolynomial (Fin k) L →+* MvLaurent k L`. -/
def mvPolyToLaurent {k : ℕ} : MvPolynomial (Fin k) L →+* MvLaurent k L :=
  (MvPolynomial.aeval fun j : Fin k =>
    (AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) (1 : L) : MvLaurent k L)).toRingHom

omit [Fact (Nat.Prime p)] [CharP L p] in
lemma mvLaurentEval_mvPolyToLaurent {k : ℕ} (P : MvPolynomial (Fin k) L)
    {x : Fin k → L} (hx : ∀ j : Fin k, x j ≠ 0) :
    mvLaurentEval x (mvPolyToLaurent P) = MvPolynomial.eval x P := by
  change mvLaurentEvalHom x hx (mvPolyToLaurent P) = MvPolynomial.eval x P
  induction P using MvPolynomial.induction_on with
  | C a =>
    dsimp only [mvPolyToLaurent]
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, MvPolynomial.eval_C]
    change mvLaurentEval x (AddMonoidAlgebra.single 0 a) = a
    rw [mvLaurentEval_single]; simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f j hf =>
    rw [map_mul, map_mul, map_mul, hf, MvPolynomial.eval_X]
    congr 1
    dsimp only [mvPolyToLaurent]
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
    change mvLaurentEval x (AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) (1 : L)) = x j
    rw [mvLaurentEval_single, one_mul, Finset.prod_eq_single j]
    · simp
    · intro s _ hsj; simp [Pi.single_eq_of_ne hsj]
    · intro h; exact (h (Finset.mem_univ j)).elim

/-- A Laurent polynomial `H : MvLaurent k L` is **termwise monomially dominated** on `D ⊆ (Lˣ)^k`
by `(cH, qH, Δ)` if `H = single qH cH * (1 + Δ)` with `cH ≠ 0` and every term of `Δ` has strictly
positive valuation at every `x ∈ D`. -/
def IsTermwiseMonomialDom {k : ℕ} (H : MvLaurent k L) (D : Set (Fin k → L)) : Prop :=
  ∃ (cH : L) (qH : Fin k → ℤ) (Δ : MvLaurent k L),
    cH ≠ 0 ∧ H = AddMonoidAlgebra.single qH cH * (1 + Δ) ∧
    ∀ x ∈ D, ∀ q ∈ Δ.coeff.support, 0 < addVal v (Δ.coeff q) + mvLaurentDotR q (fun j => addVal v (x j))

omit [Fact (Nat.Prime p)] [CharP L p] in
lemma isTermwiseMonomialDom_one {k : ℕ} (D : Set (Fin k → L)) :
    IsTermwiseMonomialDom v (1 : MvLaurent k L) D :=
  ⟨1, 0, 0, one_ne_zero, by simp [AddMonoidAlgebra.one_def], fun _ _ q hq => by simp at hq⟩

omit [Fact (Nat.Prime p)] [CharP L p] in
lemma isTermwiseMonomialDom_single {k : ℕ} {c : L} (hc : c ≠ 0) (q : Fin k → ℤ) (D : Set (Fin k → L)) :
    IsTermwiseMonomialDom v (AddMonoidAlgebra.single q c : MvLaurent k L) D :=
  ⟨c, q, 0, hc, by simp, fun _ _ r hr => by simp at hr⟩

omit [Fact (Nat.Prime p)] [CharP L p] in
lemma isTermwiseMonomialDom_mul {k : ℕ} {H₁ H₂ : MvLaurent k L} {D : Set (Fin k → L)}
    (h₁ : IsTermwiseMonomialDom v H₁ D) (h₂ : IsTermwiseMonomialDom v H₂ D) :
    IsTermwiseMonomialDom v (H₁ * H₂) D := by
  classical
  obtain ⟨c₁, q₁, Δ₁, hc₁, hH₁, hΔ₁⟩ := h₁
  obtain ⟨c₂, q₂, Δ₂, hc₂, hH₂, hΔ₂⟩ := h₂
  refine ⟨c₁ * c₂, q₁ + q₂, Δ₁ + Δ₂ + Δ₁ * Δ₂, mul_ne_zero hc₁ hc₂, ?_, ?_⟩
  · rw [hH₁, hH₂]
    have hsing : AddMonoidAlgebra.single (q₁ + q₂) (c₁ * c₂) =
        AddMonoidAlgebra.single q₁ c₁ * AddMonoidAlgebra.single q₂ c₂ :=
      (AddMonoidAlgebra.single_mul_single (m₁ := q₁) (m₂ := q₂) (r₁ := c₁) (r₂ := c₂)).symm
    rw [hsing]; ring
  · intro x hx q hq
    have hdot_add : ∀ a b : Fin k → ℤ,
        mvLaurentDotR (a + b) (fun j => addVal v (x j)) =
        mvLaurentDotR a (fun j => addVal v (x j)) + mvLaurentDotR b (fun j => addVal v (x j)) := fun a b => by
      unfold mvLaurentDotR; rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _; change ((a j + b j : ℤ) : ℝ) * _ = _; push_cast; ring
    have hcoeff_ne : (Δ₁ + Δ₂ + Δ₁ * Δ₂).coeff q ≠ 0 := Finsupp.mem_support_iff.mp hq
    have hgt1 : HasValGt v (Δ₁.coeff q) (-mvLaurentDotR q (fun j => addVal v (x j))) := by
      by_cases hmem : q ∈ Δ₁.coeff.support
      · right; linarith [hΔ₁ x hx q hmem]
      · exact Or.inl (Finsupp.notMem_support_iff.mp hmem)
    have hgt2 : HasValGt v (Δ₂.coeff q) (-mvLaurentDotR q (fun j => addVal v (x j))) := by
      by_cases hmem : q ∈ Δ₂.coeff.support
      · right; linarith [hΔ₂ x hx q hmem]
      · exact Or.inl (Finsupp.notMem_support_iff.mp hmem)
    have hgt12 : HasValGt v ((Δ₁ * Δ₂).coeff q) (-mvLaurentDotR q (fun j => addVal v (x j))) := by
      rw [AddMonoidAlgebra.coeff_mul]; unfold Finsupp.sum
      apply hasValGt_sum; intro a ha; apply hasValGt_sum; intro b hb
      dsimp only
      split_ifs with hab
      · subst hab
        have h1 := hΔ₁ x hx a ha
        have h2 := hΔ₂ x hx b hb
        have ha_ne : Δ₁.coeff a ≠ 0 := Finsupp.mem_support_iff.mp ha
        have hb_ne : Δ₂.coeff b ≠ 0 := Finsupp.mem_support_iff.mp hb
        right; rw [addVal_mul v ha_ne hb_ne, hdot_add a b]; linarith
      · exact hasValGt_zero v _
    have htot : HasValGt v ((Δ₁ + Δ₂ + Δ₁ * Δ₂).coeff q) (-mvLaurentDotR q (fun j => addVal v (x j))) := by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact hasValGt_add v (hasValGt_add v hgt1 hgt2) hgt12
    have hpos := htot.resolve_left hcoeff_ne; linarith

omit [Fact (Nat.Prime p)] [CharP L p] in
lemma isTermwiseMonomialDom_prod {k : ℕ} {ι : Type*} (s : Finset ι) (H : ι → MvLaurent k L)
    {D : Set (Fin k → L)} (hH : ∀ i ∈ s, IsTermwiseMonomialDom v (H i) D) :
    IsTermwiseMonomialDom v (∏ i ∈ s, H i) D := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isTermwiseMonomialDom_one v D
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isTermwiseMonomialDom_mul v (hH a (Finset.mem_insert_self a s))
      (ih fun i hi => hH i (Finset.mem_insert_of_mem hi))

omit [Fact (Nat.Prime p)] [CharP L p] in
lemma mvLaurentEval_one' {k : ℕ} {x : Fin k → L} (hx : ∀ j : Fin k, x j ≠ 0) :
    mvLaurentEval x (1 : MvLaurent k L) = 1 :=
  (mvLaurentEvalHom x hx).map_one

omit [Fact (Nat.Prime p)] [CharP L p] in
lemma mvLaurentEval_ne_zero_of_termwiseDom {k : ℕ} {H : MvLaurent k L} {D : Set (Fin k → L)}
    (hdom : IsTermwiseMonomialDom v H D) {x : Fin k → L} (hxD : x ∈ D) (hx : ∀ j : Fin k, x j ≠ 0) :
    mvLaurentEval x H ≠ 0 := by
  obtain ⟨cH, qH, Δ, hcH, rfl, hΔ⟩ := hdom
  rw [mvLaurentEval_mul hx, mvLaurentEval_single, mvLaurentEval_add, mvLaurentEval_one' hx]
  have hprod_ne : ∏ j : Fin k, x j ^ qH j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hx j)
  have hΔ_gt : HasValGt v (mvLaurentEval x Δ) 0 := by
    unfold mvLaurentEval Finsupp.sum
    apply hasValGt_sum; intro q hq
    have hpos := hΔ x hxD q hq
    have hq_ne : Δ.coeff q ≠ 0 := Finsupp.mem_support_iff.mp hq
    have hp_ne : ∏ j : Fin k, x j ^ q j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hx j)
    have hp_val : addVal v (∏ j : Fin k, x j ^ q j) = mvLaurentDotR q (fun j => addVal v (x j)) := by
      unfold mvLaurentDotR
      have hrec : ∀ s : Finset (Fin k),
          (∏ j ∈ s, x j ^ q j) ≠ 0 ∧
          addVal v (∏ j ∈ s, x j ^ q j) = ∑ j ∈ s, (q j : ℝ) * addVal v (x j) := by
        intro s; induction s using Finset.induction_on with
        | empty => exact ⟨one_ne_zero, by simp [addVal_one]⟩
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha]
          have hpa : x a ^ q a ≠ 0 := zpow_ne_zero (q a) (hx a)
          have hza : addVal v (x a ^ q a) = (q a : ℝ) * addVal v (x a) := by
            cases q a with
            | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast, CoupledAS.addVal_pow v (hx a) m]
            | negSucc m =>
              rw [zpow_negSucc, CoupledAS.addVal_inv v (pow_ne_zero (m + 1) (hx a)),
                CoupledAS.addVal_pow v (hx a) (m + 1)]; push_cast; ring
          exact ⟨mul_ne_zero hpa ih.1, by rw [addVal_mul v hpa ih.1, hza, ih.2]⟩
      exact (hrec Finset.univ).2
    right; rw [addVal_mul v hq_ne hp_ne, hp_val]; exact hpos
  have h1Δ_ne : 1 + mvLaurentEval x Δ ≠ 0 :=
    (addVal_add_eq_of_hasValGt v one_ne_zero (by rw [addVal_one]; exact hΔ_gt)).1
  exact mul_ne_zero (mul_ne_zero hcH hprod_ne) h1Δ_ne

/-! ### 3.1 THEOREM 3A: Universal Multivariable Tropical Monomial-Dominance $W_n$ Engine (ALL `k ≥ 1`, ALL `n ≥ 1`!) -/

/-- **THEOREM 3A (Universal Multivariable Tropical Monomial-Dominance $W_n$ Theorem):**
Over ANY perfect rank-1 characteristic-$p$ valued field `(L, v)` with `hHensel`, `hNontriv`, `hFinRes`
(arbitrary residue field!), for **EVERY** dimension `k`, **EVERY** Witt length `n ≥ 1`, **EVERY**
tuple size `m`, **EVERY** valuation-invariant domain `D ⊆ (Lˣ)^k`, and **EVERY** denominator
`H : MvLaurent k L` that is termwise monomially dominated on `D`:
the joint $W_n$-image of ANY `W : Fin m → Wn p n (Localization.Away H)` on `D` is **ALWAYS** a
**FINITE UNION OF AFFINE `ℤ/p^nℤ`-COSETS**! -/
theorem mvRat_tropical_monomial_dom_finite_union_cosets_Wn [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {n k m : ℕ} (hn : 1 ≤ n)
    {H : MvLaurent k L} (D : Set (Fin k → L))
    (hD_nz : ∀ x ∈ D, ∀ j : Fin k, x j ≠ 0)
    (hD_valInv : ∀ x₀ ∈ D, ∀ x : Fin k → L,
      (∀ j : Fin k, HasValGt v (x j - x₀ j) (addVal v (x₀ j))) → x ∈ D)
    (hdom : IsTermwiseMonomialDom v H D)
    (W : Fin m → Wn p n (Localization.Away H)) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x : Fin k → L) (hxD : x ∈ D),
        ∀ i : Fin m, WnEq p n
          (mvLaurentLocWnEval p (W i) (hD_nz x hxD)
            (mvLaurentEval_ne_zero_of_termwiseDom v hdom hxD (hD_nz x hxD))) (ξ i) := by
  classical
  have : NeZero (p ^ n) := ⟨(pow_pos (Fact.out : p.Prime).pos n).ne'⟩
  -- Handle `D = ∅` and `L = ℘(L)` cleanly first:
  by_cases hD_empty : D = ∅
  · subst hD_empty
    refine ⟨0, fun k => k.elim0, fun k => k.elim0, fun ξ => by simp⟩
  obtain ⟨x_any, hx_any⟩ := Set.nonempty_iff_ne_empty.mpr hD_empty
  by_cases hNotTriv : ∃ α₀ : L, ¬ InWP p α₀
  swap
  · push Not at hNotTriv
    have hAllWn : ∀ (d : ℕ) (z : Wn p d L), InWnWP p d z := by
      intro d; induction d with
      | zero => intro z; have hz0 : z = 0 := by ext j; exact j.elim0
                rw [hz0]; exact inWnWP_zero p 0
      | succ d ih =>
        intro z; obtain ⟨u, hu⟩ := hNotTriv (z.coeff 0)
        let uT := wnTeich p (d + 1) u
        have hz0 : (z - wnWp p (d + 1) uT).coeff ⟨0, Nat.succ_pos d⟩ = 0 := by
          rw [coeff_zero_sub p (Nat.succ_pos d), coeff_zero_wp p (Nat.succ_pos d), coeff_wnTeich]
          simp only [↓reduceIte]; change z.coeff 0 - wp p u = 0; rw [hu, sub_self]
        have hV := wn_eq_VShift_tail_of_zero p (Nat.succ_pos d) (x := z - wnWp p (d + 1) uT)
          (fun j hj => by have hj0 : j = ⟨0, Nat.succ_pos d⟩ := by ext; change j.1 = 0; omega
                          rw [hj0]; exact hz0)
        have ht_in : InWnWP p (d + 1) (z - wnWp p (d + 1) uT) := by
          rw [hV]; exact (inWnWP_VShift_iff p (Nat.succ_pos d) _).mpr (ih _)
        have hrew : z = (z - wnWp p (d + 1) uT) + wnWp p (d + 1) uT := by abel
        rw [hrew]; exact inWnWP_add p ht_in ⟨uT, rfl⟩
    refine ⟨1, fun _ => ⊥, fun _ _ => 0, fun ξ => ?_⟩
    constructor
    · intro _; refine ⟨0, fun c hc => ?_⟩
      have hc0 : c = 0 := hc
      rw [hc0, wnLinComb_zero, wnLinComb_zero]; exact wnEq_refl p 0
    · intro _; exact ⟨x_any, hx_any, fun _ => hAllWn n _⟩
  -- Non-degenerate `L ≠ ℘(L)`: unpack monomial dominance `H = single qH cH * (1 + Δ)`!
  obtain ⟨cH, qH, Δ, hcH, hH_eq, hΔ_dom⟩ := hdom
  have hH_ne : ∀ {x : Fin k → L} (hxD : x ∈ D), mvLaurentEval x H ≠ 0 := fun hxD =>
    mvLaurentEval_ne_zero_of_termwiseDom v ⟨cH, qH, Δ, hcH, hH_eq, hΔ_dom⟩ hxD (hD_nz _ hxD)
  -- Helper: valuation of monomial product `∏ x_j^{q_j}`
  have hprod_val : ∀ {x : Fin k → L} (hx : ∀ j, x j ≠ 0) (q : Fin k → ℤ),
      (∏ j : Fin k, x j ^ q j) ≠ 0 ∧
      addVal v (∏ j : Fin k, x j ^ q j) = mvLaurentDotR q (fun j => addVal v (x j)) := by
    intro x hx q; unfold mvLaurentDotR
    have hrec : ∀ s : Finset (Fin k),
        (∏ j ∈ s, x j ^ q j) ≠ 0 ∧
        addVal v (∏ j ∈ s, x j ^ q j) = ∑ j ∈ s, (q j : ℝ) * addVal v (x j) := by
      intro s; induction s using Finset.induction_on with
      | empty => exact ⟨one_ne_zero, by simp [addVal_one]⟩
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have hpa : x a ^ q a ≠ 0 := zpow_ne_zero (q a) (hx a)
        have hza : addVal v (x a ^ q a) = (q a : ℝ) * addVal v (x a) := by
          cases q a with
          | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast, CoupledAS.addVal_pow v (hx a) m]
          | negSucc m =>
            rw [zpow_negSucc, CoupledAS.addVal_inv v (pow_ne_zero (m + 1) (hx a)),
              CoupledAS.addVal_pow v (hx a) (m + 1)]; push_cast; ring
        exact ⟨mul_ne_zero hpa ih.1, by rw [addVal_mul v hpa ih.1, hza, ih.2]⟩
    exact hrec Finset.univ
  -- Step 1: Represent EVERY `(W i).coeff j` as `mk' (f_num (i, j)) ⟨H^(d_exp (i, j)), _, rfl⟩`!
  have hsurj : ∀ ij : Fin m × Fin n, ∃ (f : MvLaurent k L) (d : ℕ),
      (W ij.1).coeff ij.2 = IsLocalization.mk' (Localization.Away H) f (⟨H ^ d, d, rfl⟩ : Submonoid.powers H) := by
    intro ij
    obtain ⟨⟨f, ⟨_, d, rfl⟩⟩, hfeq⟩ := IsLocalization.surj (Submonoid.powers H) ((W ij.1).coeff ij.2)
    exact ⟨f, d, IsLocalization.eq_mk'_iff_mul_eq.mpr (by simpa using hfeq)⟩
  choose f_num d_exp hf_mk using hsurj
  -- Define ONE `x₀`-independent sequence of multivariable Laurent Witt tuples `L_of : ℕ → Fin m → Wn p n (MvLaurent k L)`!
  let invMon : MvLaurent k L := AddMonoidAlgebra.single (-qH) cH⁻¹
  let inv1 : ℕ → MvLaurent k L := fun M => ∑ s ∈ Finset.range M, (-Δ) ^ s
  let L_of : ℕ → Fin m → Wn p n (MvLaurent k L) := fun M i =>
    TruncatedWittVector.mk p fun j => f_num (i, j) * (invMon * inv1 M) ^ d_exp (i, j)
  -- Step 2: Monotone approximation threshold: for EVERY `x₀ ∈ D`, `∃ M₀ ≥ 1, ∀ M ≥ M₀`,
  -- `L_of M` approximates `W` within `℘_n(W_n(L))` on ALL of `B°(x₀, addVal v x₀)`!
  have hex_thresh : ∀ (x₀ : Fin k → L) (hx₀ : x₀ ∈ D),
      ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ (M : ℕ), M₀ ≤ M →
        ∀ (x : Fin k → L) (hx_ball : ∀ j : Fin k, HasValGt v (x j - x₀ j) (addVal v (x₀ j)))
          (i : Fin m),
          WnEq p n
            (mvLaurentLocWnEval p (W i) (hD_nz x (hD_valInv x₀ hx₀ x hx_ball))
              (hH_ne (hD_valInv x₀ hx₀ x hx_ball)))
            (mvLaurentWnEval p (L_of M i) (hD_nz x (hD_valInv x₀ hx₀ x hx_ball))) := by
    intro x₀ hx₀
    let ρ : Fin k → ℝ := fun j => addVal v (x₀ j)
    let δCands : Finset ℝ :=
      insert 1 (Δ.coeff.support.image fun q => addVal v (Δ.coeff q) + mvLaurentDotR q ρ)
    let δ : ℝ := δCands.min' ⟨1, Finset.mem_insert_self 1 _⟩
    have hδ_pos : 0 < δ := by
      have hmem : δ ∈ δCands := Finset.min'_mem δCands ⟨1, Finset.mem_insert_self 1 _⟩
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · rw [h1]; exact one_pos
      · obtain ⟨q, hq, hqeq⟩ := Finset.mem_image.mp h2
        rw [← hqeq]; exact hΔ_dom x₀ hx₀ q hq
    -- Uniform valuation lower bound `-B_val` for `((W i).coeff j)(x)` across `B°(x₀, ρ)`!
    let valCands : Finset ℝ :=
      insert 0 ((Finset.univ : Finset (Fin m × Fin n)).biUnion fun ij =>
        (f_num ij).coeff.support.image fun q =>
          |addVal v ((f_num ij).coeff q) + mvLaurentDotR q ρ -
            (d_exp ij : ℝ) * (addVal v cH + mvLaurentDotR qH ρ)|)
    let B_val : ℝ := valCands.max' ⟨0, Finset.mem_insert_self 0 _⟩
    have hB_nn : 0 ≤ B_val := Finset.le_max' valCands 0 (Finset.mem_insert_self 0 _)
    obtain ⟨M_wn, hMwn_nn, hMwn_spec⟩ := exists_wn_sub_val_lt_one_bound v p n B_val hB_nn
    obtain ⟨M0_nat, hM0_nat⟩ := exists_nat_gt ((M_wn + B_val) / δ)
    let M₀ : ℕ := max 1 M0_nat
    refine ⟨M₀, le_max_left 1 M0_nat, fun M hM x hx_ball i => ?_⟩
    have hM1 : 1 ≤ M := le_trans (le_max_left 1 M0_nat) hM
    have hMδ : M_wn + B_val < (M : ℝ) * δ := by
      have h1 : M_wn + B_val < (M0_nat : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hM0_nat
      have h2 : (M0_nat : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_trans (le_max_right 1 M0_nat) hM
      nlinarith
    have hxD : x ∈ D := hD_valInv x₀ hx₀ x hx_ball
    have hx_ne : ∀ j : Fin k, x j ≠ 0 := hD_nz x hxD
    have hx_val : ∀ j : Fin k, addVal v (x j) = ρ j := fun j => by
      have hrew : x j = x₀ j + (x j - x₀ j) := by ring
      rw [hrew]; exact (addVal_add_eq_of_hasValGt v (hD_nz x₀ hx₀ j) (hx_ball j)).2
    have hdot_eq : ∀ q : Fin k → ℤ, mvLaurentDotR q (fun j => addVal v (x j)) = mvLaurentDotR q ρ := fun q => by
      unfold mvLaurentDotR; apply Finset.sum_congr rfl; intro j _; dsimp only; rw [hx_val j]
    -- `HasValGe v (mvLaurentEval x Δ) δ`!
    have hΔ_ge : HasValGe v (mvLaurentEval x Δ) δ := by
      unfold mvLaurentEval Finsupp.sum
      apply hasValGe_sum; intro q hq
      have hq_ne : Δ.coeff q ≠ 0 := Finsupp.mem_support_iff.mp hq
      have ⟨hp_ne, hp_val⟩ := hprod_val hx_ne q
      have hle : δ ≤ addVal v (Δ.coeff q) + mvLaurentDotR q ρ := Finset.min'_le δCands _
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q, hq, rfl⟩))
      right; rw [addVal_mul v hq_ne hp_ne, hp_val, hdot_eq q]; exact hle
    have hΔ_gt0 : HasValGt v (mvLaurentEval x Δ) 0 := by
      rcases hΔ_ge with h0 | hval
      · exact Or.inl h0
      · exact Or.inr (lt_of_lt_of_le hδ_pos hval)
    -- `mvLaurentEval x H` has exact valuation `addVal v cH + mvLaurentDotR qH ρ`!
    have hH_val : addVal v (mvLaurentEval x H) = addVal v cH + mvLaurentDotR qH ρ := by
      rw [hH_eq, mvLaurentEval_mul hx_ne, mvLaurentEval_single, mvLaurentEval_add, mvLaurentEval_one' hx_ne]
      have ⟨hp_ne, hp_val⟩ := hprod_val hx_ne qH
      have ⟨h1Δ_ne, h1Δ_val⟩ := addVal_add_eq_of_hasValGt v one_ne_zero (y := mvLaurentEval x Δ)
        (by rw [addVal_one]; exact hΔ_gt0)
      rw [addVal_one] at h1Δ_val
      rw [addVal_mul v (mul_ne_zero hcH hp_ne) h1Δ_ne, addVal_mul v hcH hp_ne, hp_val, hdot_eq qH, h1Δ_val, add_zero]
    -- Uniform lower bound `-B_val` for every `((W i).coeff j)(x)`!
    have hW_ge : ∀ j : Fin n,
        HasValGe v (mvLaurentLocEvalHom x hx_ne (hH_ne hxD) ((W i).coeff j)) (-B_val) := by
      intro j
      rw [hf_mk (i, j), mvLaurentLocEvalHom_mk, div_eq_mul_inv]
      have hHd_inv : HasValGe v ((mvLaurentEval x H ^ d_exp (i, j))⁻¹)
          (-((d_exp (i, j) : ℝ) * (addVal v cH + mvLaurentDotR qH ρ))) := by
        right; rw [CoupledAS.addVal_inv v (pow_ne_zero _ (hH_ne hxD)),
          CoupledAS.addVal_pow v (hH_ne hxD) (d_exp (i, j)), hH_val]
      unfold mvLaurentEval Finsupp.sum
      rw [Finset.sum_mul]
      apply hasValGe_sum; intro q hq
      have hq_ne : (f_num (i, j)).coeff q ≠ 0 := Finsupp.mem_support_iff.mp hq
      have ⟨hp_ne, hp_val⟩ := hprod_val hx_ne q
      have hterm_ge : HasValGe v ((f_num (i, j)).coeff q * ∏ s : Fin k, x s ^ q s)
          (addVal v ((f_num (i, j)).coeff q) + mvLaurentDotR q ρ) :=
        Or.inr (by rw [addVal_mul v hq_ne hp_ne, hp_val, hdot_eq q])
      have hm := CoupledAS.hasValGe_mul v hterm_ge hHd_inv
      have hle : |addVal v ((f_num (i, j)).coeff q) + mvLaurentDotR q ρ -
          (d_exp (i, j) : ℝ) * (addVal v cH + mvLaurentDotR qH ρ)| ≤ B_val :=
        Finset.le_max' valCands _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _,
          Finset.mem_image.mpr ⟨q, hq, rfl⟩⟩))
      exact CoupledAS.hasValGe_mono v (by linarith [neg_abs_le (addVal v ((f_num (i, j)).coeff q) + mvLaurentDotR q ρ -
        (d_exp (i, j) : ℝ) * (addVal v cH + mvLaurentDotR qH ρ))]) hm
    apply inWnWP_of_val_lt_one p v hHensel n
    apply hMwn_spec
    · intro j; rw [coeff_mvLaurentLocWnEval]; exact hW_ge j
    · intro j
      rw [coeff_mvLaurentLocWnEval, coeff_mvLaurentWnEval]
      dsimp only [L_of]; rw [TruncatedWittVector.coeff_mk]
      set δ_val : L := mvLaurentEval x Δ
      have hinvMon_ev : mvLaurentEval x invMon = (cH * ∏ s : Fin k, x s ^ qH s)⁻¹ := by
        dsimp only [invMon]; rw [mvLaurentEval_single, mul_inv]
        congr 1; rw [← Finset.prod_inv_distrib]
        apply Finset.prod_congr rfl; intro s _; rw [Pi.neg_apply, zpow_neg]
      have hinv1_ev : mvLaurentEval x (inv1 M) = ∑ s ∈ Finset.range M, (-δ_val) ^ s := by
        dsimp only [inv1]; rw [mvLaurentEval_sum]
        apply Finset.sum_congr rfl; intro s _
        change mvLaurentEvalHom x hx_ne ((-Δ) ^ s) = _
        rw [map_pow, map_neg]; rfl
      have hgeom : (1 + δ_val) * mvLaurentEval x (inv1 M) = 1 - (-δ_val) ^ M := by
        rw [hinv1_ev]
        have h1 := geom_sum_mul_neg (-δ_val) M
        rw [mul_comm] at h1
        have h1d : 1 + δ_val = 1 - (-δ_val) := by ring
        rwa [h1d]
      have hH_ev : mvLaurentEval x H = (cH * ∏ s : Fin k, x s ^ qH s) * (1 + δ_val) := by
        rw [hH_eq, mvLaurentEval_mul hx_ne, mvLaurentEval_single, mvLaurentEval_add, mvLaurentEval_one' hx_ne]
      have hL_ev : mvLaurentEval x (f_num (i, j) * (invMon * inv1 M) ^ d_exp (i, j)) =
          mvLaurentEval x (f_num (i, j)) * ((mvLaurentEval x invMon * mvLaurentEval x (inv1 M)) ^ d_exp (i, j)) := by
        change mvLaurentEvalHom x hx_ne _ = _
        rw [map_mul, map_pow, map_mul]; rfl
      have hrem : mvLaurentLocEvalHom x hx_ne (hH_ne hxD) ((W i).coeff j) -
          mvLaurentEval x (f_num (i, j) * (invMon * inv1 M) ^ d_exp (i, j)) =
          mvLaurentLocEvalHom x hx_ne (hH_ne hxD) ((W i).coeff j) *
            (1 - (1 - (-δ_val) ^ M) ^ d_exp (i, j)) := by
        rw [hf_mk (i, j), mvLaurentLocEvalHom_mk, hL_ev, hinvMon_ev, ← hgeom]
        have ⟨hp_ne, _⟩ := hprod_val hx_ne qH
        set cm : L := cH * ∏ s : Fin k, x s ^ qH s
        have hcm_ne : cm ≠ 0 := mul_ne_zero hcH hp_ne
        have h1d_ne : 1 + δ_val ≠ 0 :=
          (addVal_add_eq_of_hasValGt v one_ne_zero (by rw [addVal_one]; exact hΔ_gt0)).1
        have hH_ev' : mvLaurentEval x H = cm * (1 + δ_val) := hH_ev
        rw [hH_ev', div_eq_mul_inv, mul_pow cm (1 + δ_val), mul_inv,
          mul_pow (cm⁻¹) (mvLaurentEval x (inv1 M)),
          mul_pow (1 + δ_val) (mvLaurentEval x (inv1 M)), inv_pow]
        have hcancel : ((1 + δ_val) ^ d_exp (i, j))⁻¹ * (1 + δ_val) ^ d_exp (i, j) = 1 :=
          inv_mul_cancel₀ (pow_ne_zero _ h1d_ne)
        calc mvLaurentEval x (f_num (i, j)) * ((cm ^ d_exp (i, j))⁻¹ * ((1 + δ_val) ^ d_exp (i, j))⁻¹) -
              mvLaurentEval x (f_num (i, j)) * ((cm ^ d_exp (i, j))⁻¹ * mvLaurentEval x (inv1 M) ^ d_exp (i, j))
            = mvLaurentEval x (f_num (i, j)) * (cm ^ d_exp (i, j))⁻¹ *
                (((1 + δ_val) ^ d_exp (i, j))⁻¹ - 1 * mvLaurentEval x (inv1 M) ^ d_exp (i, j)) := by ring
          _ = mvLaurentEval x (f_num (i, j)) * (cm ^ d_exp (i, j))⁻¹ *
                (((1 + δ_val) ^ d_exp (i, j))⁻¹ -
                  (((1 + δ_val) ^ d_exp (i, j))⁻¹ * (1 + δ_val) ^ d_exp (i, j)) * mvLaurentEval x (inv1 M) ^ d_exp (i, j)) := by
              rw [hcancel]
          _ = mvLaurentEval x (f_num (i, j)) * ((cm ^ d_exp (i, j))⁻¹ * ((1 + δ_val) ^ d_exp (i, j))⁻¹) *
                (1 - (1 + δ_val) ^ d_exp (i, j) * mvLaurentEval x (inv1 M) ^ d_exp (i, j)) := by ring
      rw [hrem]
      have hδM : HasValGe v ((-δ_val) ^ M) ((M : ℝ) * δ) :=
        CoupledAS.hasValGe_pow v (CoupledAS.hasValGe_neg v hΔ_ge) M
      have hbase_ge : HasValGe v (1 - (-δ_val) ^ M) 0 :=
        CoupledAS.hasValGe_sub v (Or.inr (le_of_eq (addVal_one v).symm))
          (CoupledAS.hasValGe_mono v (by positivity) hδM)
      have hrec : ∀ d : ℕ, HasValGe v (1 - (1 - (-δ_val) ^ M) ^ d) ((M : ℝ) * δ) := by
        intro d; induction d with
        | zero => simp [hasValGe_zero]
        | succ d ihd =>
          have hrew : 1 - (1 - (-δ_val) ^ M) ^ (d + 1) =
              (-δ_val) ^ M * (1 - (-δ_val) ^ M) ^ d + (1 - (1 - (-δ_val) ^ M) ^ d) := by ring
          rw [hrew]
          have hm := CoupledAS.hasValGe_mul v hδM (by simpa using CoupledAS.hasValGe_pow v hbase_ge d)
          rw [add_zero] at hm
          exact CoupledAS.hasValGe_add v hm ihd
      have hm := CoupledAS.hasValGe_mul v (hW_ge j) (hrec (d_exp (i, j)))
      rcases hm with h0 | hval
      · exact Or.inl h0
      · exact Or.inr (by linarith)
  -- Pick threshold `M_of x₀` for every `x₀ ∈ D`!
  choose M_of hM_pos hM_spec using fun x₀ : {x // x ∈ D} => hex_thresh x₀.1 x₀.2
  -- Step 3: Exact shell theorem on `B°(x₀, addVal v x₀)`!
  let V_of : (x₀ : {x // x ∈ D}) → Submodule (ZMod (p ^ n)) (Fin m → ZMod (p ^ n)) := fun x₀ =>
    mvLaurentWnCollapsedSubmodule v p (L_of (M_of x₀)) (fun j => addVal v (x₀.1 j))
  have hshell : ∀ (x₀ : {x // x ∈ D}) (ξ : Fin m → Wn p n L),
      (∃ (x : Fin k → L) (hx_ball : ∀ j : Fin k, HasValGt v (x j - x₀.1 j) (addVal v (x₀.1 j))),
        ∀ i : Fin m, WnEq p n
          (mvLaurentLocWnEval p (W i) (hD_nz x (hD_valInv x₀.1 x₀.2 x hx_ball))
            (hH_ne (hD_valInv x₀.1 x₀.2 x hx_ball))) (ξ i)) ↔
      (∀ c ∈ V_of x₀,
        WnEq p n (wnLinComb p (fun i => mvLaurentLocWnEval p (W i) (hD_nz x₀.1 x₀.2) (hH_ne x₀.2)) c)
                 (wnLinComb p ξ c)) := by
    intro x₀ ξ
    have h0_ball : ∀ j : Fin k, HasValGt v (x₀.1 j - x₀.1 j) (addVal v (x₀.1 j)) := fun j => by
      rw [sub_self]; exact hasValGt_zero v _
    have hW0_L0 : ∀ i : Fin m,
        WnEq p n (mvLaurentLocWnEval p (W i) (hD_nz x₀.1 x₀.2) (hH_ne x₀.2))
                 (mvLaurentWnEval p (L_of (M_of x₀) i) (hD_nz x₀.1 x₀.2)) := fun i =>
      hM_spec x₀ (M_of x₀) le_rfl x₀.1 h0_ball i
    have hL_sh := exact_mvLaurent_shell_Wn_image v p hHensel hNontriv hn (L_of (M_of x₀)) (hD_nz x₀.1 x₀.2) ξ
    constructor
    · rintro ⟨x, hx_ball, hsol⟩ c hc
      have hL_sol : ∀ i, WnEq p n (mvLaurentWnEval p (L_of (M_of x₀) i) (hD_nz x (hD_valInv x₀.1 x₀.2 x hx_ball))) (ξ i) :=
        fun i => wnEq_trans p (wnEq_symm p (hM_spec x₀ (M_of x₀) le_rfl x hx_ball i)) (hsol i)
      have h1 := hL_sh.mp ⟨x, hD_nz x (hD_valInv x₀.1 x₀.2 x hx_ball), hx_ball, hL_sol⟩ c hc
      exact wnEq_trans p (wnEq_linComb p c hW0_L0) h1
    · intro haff
      have hL_aff : ∀ c ∈ V_of x₀,
          WnEq p n (wnLinComb p (fun i => mvLaurentWnEval p (L_of (M_of x₀) i) (hD_nz x₀.1 x₀.2)) c)
                   (wnLinComb p ξ c) := fun c hc =>
        wnEq_trans p (wnEq_symm p (wnEq_linComb p c hW0_L0)) (haff c hc)
      obtain ⟨x, hx_ne, hx_ball, hx_sol⟩ := hL_sh.mpr hL_aff
      refine ⟨x, hx_ball, fun i => ?_⟩
      have h1 := hM_spec x₀ (M_of x₀) le_rfl x hx_ball i
      have hcongr : mvLaurentWnEval p (L_of (M_of x₀) i) (hD_nz x (hD_valInv x₀.1 x₀.2 x hx_ball)) =
          mvLaurentWnEval p (L_of (M_of x₀) i) hx_ne := rfl
      rw [hcongr] at h1
      exact wnEq_trans p h1 (hx_sol i)
  -- Step 4: `M = max(M_of x₁, M_of x₂)` constant-cancellation lemma!
  obtain ⟨S_n, hSn⟩ := exists_finRes_Wn v p hFinRes n
  obtain ⟨s₀_n, hs₀_n_mem, _⟩ := hSn 0 (fun i => by rw [TruncatedWittVector.coeff_zero]; exact hasValGe_zero v _)
  have hpair_diff : ∀ (x₁ x₂ : {x // x ∈ D}) (c : Fin m → ZMod (p ^ n)),
      c ∈ V_of x₁ → c ∈ V_of x₂ →
      ∃ s ∈ S_n, WnEq p n
        (wnLinComb p (fun i => mvLaurentLocWnEval p (W i) (hD_nz x₁.1 x₁.2) (hH_ne x₁.2)) c -
         wnLinComb p (fun i => mvLaurentLocWnEval p (W i) (hD_nz x₂.1 x₂.2) (hH_ne x₂.2)) c) s := by
    intro x₁ x₂ c hc₁ hc₂
    let M : ℕ := max (M_of x₁) (M_of x₂)
    obtain ⟨C_M, R_M, U_M, hRM_red, hRM_c0, hRM_eq⟩ := exists_mvLaurentWnReduce p n (wnLinComb p (L_of M) c)
    have hpt : ∀ (z : {x // x ∈ D}), M_of z ≤ M → c ∈ V_of z →
        ∃ O : Wn p n L, (∀ i : Fin n, HasValGe v (O.coeff i) 0) ∧
          WnEq p n (wnLinComb p (fun i => mvLaurentLocWnEval p (W i) (hD_nz z.1 z.2) (hH_ne z.2)) c) (C_M + O) := by
      intro z hMz hcz
      have h0_ball : ∀ j : Fin k, HasValGt v (z.1 j - z.1 j) (addVal v (z.1 j)) := fun j => by
        rw [sub_self]; exact hasValGt_zero v _
      have hWz_LM : WnEq p n
          (wnLinComb p (fun i => mvLaurentLocWnEval p (W i) (hD_nz z.1 z.2) (hH_ne z.2)) c)
          (mvLaurentWnEval p (wnLinComb p (L_of M) c) (hD_nz z.1 z.2)) := by
        have hlin : mvLaurentWnEval p (wnLinComb p (L_of M) c) (hD_nz z.1 z.2) =
            wnLinComb p (fun i => mvLaurentWnEval p (L_of M i) (hD_nz z.1 z.2)) c := by
          unfold mvLaurentWnEval; rw [wnLinComb_map]
        rw [hlin]
        exact wnEq_linComb p c fun i => hM_spec z M hMz z.1 h0_ball i
      have hLM_col : ∀ (t : Fin k → L) (ht_ne : ∀ j : Fin k, t j ≠ 0),
          (∀ j : Fin k, HasValGt v (t j - z.1 j) (addVal v (z.1 j))) →
          WnEq p n (mvLaurentWnEval p (wnLinComb p (L_of M) c) ht_ne)
                   (mvLaurentWnEval p (wnLinComb p (L_of M) c) (hD_nz z.1 z.2)) := by
        intro t ht_ne ht_ball
        have htD : t ∈ D := hD_valInv z.1 z.2 t ht_ball
        have hWt_LM : WnEq p n
            (wnLinComb p (fun i => mvLaurentLocWnEval p (W i) (hD_nz t htD) (hH_ne htD)) c)
            (mvLaurentWnEval p (wnLinComb p (L_of M) c) ht_ne) := by
          have hlin : mvLaurentWnEval p (wnLinComb p (L_of M) c) ht_ne =
              wnLinComb p (fun i => mvLaurentWnEval p (L_of M i) ht_ne) c := by
            unfold mvLaurentWnEval; rw [wnLinComb_map]
          rw [hlin]
          exact wnEq_linComb p c fun i => hM_spec z M hMz t ht_ball i
        have hW_same : WnEq p n
            (wnLinComb p (fun i => mvLaurentLocWnEval p (W i) (hD_nz z.1 z.2) (hH_ne z.2)) c)
            (wnLinComb p (fun i => mvLaurentLocWnEval p (W i) (hD_nz t htD) (hH_ne htD)) c) :=
          (hshell z (fun i => mvLaurentLocWnEval p (W i) (hD_nz t htD) (hH_ne htD))).mp
            ⟨t, ht_ball, fun _ => wnEq_refl p _⟩ c hcz
        exact wnEq_trans p (wnEq_symm p hWt_LM) (wnEq_trans p (wnEq_symm p hW_same) hWz_LM)
      have hRM_ball := mvLaurent_collapsed_R_in_ball v p hHensel hNontriv hNotTriv
        (wnLinComb p (L_of M) c) C_M R_M U_M hRM_red hRM_c0 hRM_eq (hD_nz z.1 z.2) hLM_col
      refine ⟨mvLaurentWnEval p R_M (hD_nz z.1 z.2), fun i => ?_, ?_⟩
      · rw [coeff_mvLaurentWnEval]
        exact mvLaurentEval_mem_ballSubring_ge v (hD_nz z.1 z.2) (fun _ => rfl) (hRM_ball i)
      · have hLR : WnEq p n (mvLaurentWnEval p (wnLinComb p (L_of M) c) (hD_nz z.1 z.2))
            (C_M + mvLaurentWnEval p R_M (hD_nz z.1 z.2)) := by
          refine ⟨mvLaurentWnEval p U_M (hD_nz z.1 z.2), ?_⟩
          have hm := congrArg (mvLaurentWnEval p · (hD_nz z.1 z.2)) hRM_eq
          rw [mvLaurentWnEval_sub, mvLaurentWnEval_sub, mvLaurentWnEval_const, mvLaurentWnEval_wp] at hm
          rw [← hm]; abel
        exact wnEq_trans p hWz_LM hLR
    obtain ⟨O₁, hO₁_ge, hO₁_eq⟩ := hpt x₁ (le_max_left _ _) hc₁
    obtain ⟨O₂, hO₂_ge, hO₂_eq⟩ := hpt x₂ (le_max_right _ _) hc₂
    have hdiff_eq : WnEq p n
        (wnLinComb p (fun i => mvLaurentLocWnEval p (W i) (hD_nz x₁.1 x₁.2) (hH_ne x₁.2)) c -
         wnLinComb p (fun i => mvLaurentLocWnEval p (W i) (hD_nz x₂.1 x₂.2) (hH_ne x₂.2)) c)
        (O₁ - O₂) := by
      have hsub := wnEq_sub p hO₁_eq hO₂_eq
      have hrew : (C_M + O₁) - (C_M + O₂) = O₁ - O₂ := by abel
      rwa [hrew] at hsub
    obtain ⟨s, hs_mem, hs_eq⟩ := hSn (O₁ - O₂) (wn_sub_hasValGe_zero v p hO₁_ge hO₂_ge)
    exact ⟨s, hs_mem, wnEq_trans p hdiff_eq hs_eq⟩
  -- Step 5: Finite-bucket signature argument (`Kset x₀` + `sigOf x₀ : (Fin m → ZMod (p^n)) → S_n`)!
  let Kset : {x // x ∈ D} → Finset (Fin m → ZMod (p ^ n)) := fun x₀ =>
    Finset.univ.filter fun c => c ∈ V_of x₀
  let HitK : Finset (Finset (Fin m → ZMod (p ^ n))) := Finset.univ.filter fun Ks => ∃ x : {x // x ∈ D}, Kset x = Ks
  choose baseOf hbaseOf using fun Ks : {Ks // Ks ∈ HitK} => (Finset.mem_filter.mp Ks.2).2
  let Sig := Finset (Fin m → ZMod (p ^ n)) × ((Fin m → ZMod (p ^ n)) → {s // s ∈ S_n})
  let sigOf : {x // x ∈ D} → Sig := fun x =>
    let Ks := Kset x
    have hKs : Ks ∈ HitK := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, rfl⟩
    let x₀ := baseOf ⟨Ks, hKs⟩
    (Ks, fun c => if hc : c ∈ V_of x then
      have hc₀ : c ∈ V_of x₀ := by
        have h1 : c ∈ Ks := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
        have hb : Kset x₀ = Ks := hbaseOf ⟨Ks, hKs⟩
        rw [← hb] at h1
        exact (Finset.mem_filter.mp h1).2
      let h := hpair_diff x x₀ c hc hc₀
      ⟨h.choose, h.choose_spec.1⟩
    else ⟨s₀_n, hs₀_n_mem⟩)
  have hImg_fin : (Set.range sigOf).Finite := Set.toFinite _
  let sigFinset : Finset Sig := hImg_fin.toFinset
  choose repOf hrepOf using fun σ : {σ // σ ∈ sigFinset} => (Set.Finite.mem_toFinset hImg_fin).mp σ.2
  let eSig : Fin sigFinset.card ≃ {σ // σ ∈ sigFinset} := (Fintype.equivFinOfCardEq (Fintype.card_coe sigFinset)).symm
  refine ⟨sigFinset.card,
    fun idx => V_of (repOf (eSig idx)),
    fun idx i => mvLaurentLocWnEval p (W i) (hD_nz (repOf (eSig idx)).1 (repOf (eSig idx)).2) (hH_ne (repOf (eSig idx)).2),
    fun ξ => ?_⟩
  constructor
  · rintro ⟨x, hxD, hsol⟩
    let xs : {y // y ∈ D} := ⟨x, hxD⟩
    let σ : Sig := sigOf xs
    have hσ_mem : σ ∈ sigFinset := (Set.Finite.mem_toFinset hImg_fin).mpr ⟨xs, rfl⟩
    let idx : Fin sigFinset.card := eSig.symm ⟨σ, hσ_mem⟩
    refine ⟨idx, fun c hc => ?_⟩
    simp only [idx, Equiv.apply_symm_apply] at hc ⊢
    let xr := repOf ⟨σ, hσ_mem⟩
    have hsig_eq : sigOf xr = sigOf xs := hrepOf ⟨σ, hσ_mem⟩
    have hK_eq : Kset xr = Kset xs := congrArg Prod.fst hsig_eq
    have hKs_mem : Kset xs ∈ HitK := Finset.mem_filter.mpr ⟨Finset.mem_univ _, xs, rfl⟩
    have hKr_mem : Kset xr ∈ HitK := Finset.mem_filter.mpr ⟨Finset.mem_univ _, xr, rfl⟩
    have hbase_eq : baseOf ⟨Kset xr, hKr_mem⟩ = baseOf ⟨Kset xs, hKs_mem⟩ := by
      congr 1; exact Subtype.ext hK_eq
    have hc_xs : c ∈ V_of xs := by
      have h1 : c ∈ Kset xr := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
      rw [hK_eq] at h1; exact (Finset.mem_filter.mp h1).2
    have hval_eq : (sigOf xr).2 c = (sigOf xs).2 c := congrFun (congrArg Prod.snd hsig_eq) c
    have hcr_base : c ∈ V_of (baseOf ⟨Kset xr, hKr_mem⟩) := by
      have h1 : c ∈ Kset xr := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
      have hb : Kset (baseOf ⟨Kset xr, hKr_mem⟩) = Kset xr := hbaseOf ⟨Kset xr, hKr_mem⟩
      rw [← hb] at h1; exact (Finset.mem_filter.mp h1).2
    have hcs_base : c ∈ V_of (baseOf ⟨Kset xs, hKs_mem⟩) := by
      have h1 : c ∈ Kset xs := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc_xs⟩
      have hb : Kset (baseOf ⟨Kset xs, hKs_mem⟩) = Kset xs := hbaseOf ⟨Kset xs, hKs_mem⟩
      rw [← hb] at h1; exact (Finset.mem_filter.mp h1).2
    have hc_xr : c ∈ V_of xr := hc
    have hcr_diff : WnEq p n
        (wnLinComb p (fun i => mvLaurentLocWnEval p (W i) (hD_nz xr.1 xr.2) (hH_ne xr.2)) c -
         wnLinComb p (fun i => mvLaurentLocWnEval p (W i) (hD_nz (baseOf ⟨Kset xr, hKr_mem⟩).1 (baseOf ⟨Kset xr, hKr_mem⟩).2) (hH_ne (baseOf ⟨Kset xr, hKr_mem⟩).2)) c)
        ((sigOf xr).2 c).1 := by
      dsimp only [sigOf]
      split_ifs
      exact (hpair_diff xr (baseOf ⟨Kset xr, hKr_mem⟩) c hc_xr hcr_base).choose_spec.2
    have hcs_diff : WnEq p n
        (wnLinComb p (fun i => mvLaurentLocWnEval p (W i) (hD_nz xs.1 xs.2) (hH_ne xs.2)) c -
         wnLinComb p (fun i => mvLaurentLocWnEval p (W i) (hD_nz (baseOf ⟨Kset xs, hKs_mem⟩).1 (baseOf ⟨Kset xs, hKs_mem⟩).2) (hH_ne (baseOf ⟨Kset xs, hKs_mem⟩).2)) c)
        ((sigOf xs).2 c).1 := by
      dsimp only [sigOf]
      split_ifs
      exact (hpair_diff xs (baseOf ⟨Kset xs, hKs_mem⟩) c hc_xs hcs_base).choose_spec.2
    rw [hbase_eq, hval_eq] at hcr_diff
    have hsame_W : WnEq p n
        (wnLinComb p (fun i => mvLaurentLocWnEval p (W i) (hD_nz xs.1 xs.2) (hH_ne xs.2)) c)
        (wnLinComb p (fun i => mvLaurentLocWnEval p (W i) (hD_nz xr.1 xr.2) (hH_ne xr.2)) c) := by
      have hsub := wnEq_sub p hcs_diff hcr_diff
      have hrew1 : (wnLinComb p (fun i => mvLaurentLocWnEval p (W i) (hD_nz xs.1 xs.2) (hH_ne xs.2)) c -
            wnLinComb p (fun i => mvLaurentLocWnEval p (W i) (hD_nz (baseOf ⟨Kset xs, hKs_mem⟩).1 (baseOf ⟨Kset xs, hKs_mem⟩).2) (hH_ne (baseOf ⟨Kset xs, hKs_mem⟩).2)) c) -
          (wnLinComb p (fun i => mvLaurentLocWnEval p (W i) (hD_nz xr.1 xr.2) (hH_ne xr.2)) c -
            wnLinComb p (fun i => mvLaurentLocWnEval p (W i) (hD_nz (baseOf ⟨Kset xs, hKs_mem⟩).1 (baseOf ⟨Kset xs, hKs_mem⟩).2) (hH_ne (baseOf ⟨Kset xs, hKs_mem⟩).2)) c) =
          wnLinComb p (fun i => mvLaurentLocWnEval p (W i) (hD_nz xs.1 xs.2) (hH_ne xs.2)) c -
          wnLinComb p (fun i => mvLaurentLocWnEval p (W i) (hD_nz xr.1 xr.2) (hH_ne xr.2)) c := by abel
      rw [hrew1, sub_self] at hsub
      unfold WnEq at hsub ⊢; rwa [sub_zero] at hsub
    have hsol' : ∀ i : Fin m, WnEq p n (mvLaurentLocWnEval p (W i) (hD_nz xs.1 xs.2) (hH_ne xs.2)) (ξ i) :=
      fun i => by convert hsol i
    have h1 := wnEq_trans p (wnEq_symm p (wnEq_linComb p c hsol')) hsame_W
    convert h1
    simp
  · rintro ⟨idx, haff⟩
    let xr := repOf (eSig idx)
    have haff' : ∀ c ∈ V_of xr,
        WnEq p n (wnLinComb p (fun i => mvLaurentLocWnEval p (W i) (hD_nz xr.1 xr.2) (hH_ne xr.2)) c)
                 (wnLinComb p ξ c) := fun c hc => wnEq_symm p (haff c hc)
    obtain ⟨x, hx_ball, hx_sol⟩ := (hshell xr ξ).mpr haff'
    exact ⟨x, hD_valInv xr.1 xr.2 x hx_ball, hx_sol⟩

/-- **COROLLARY 3A' (Universal Multivariable Open Tropical-Complement $W_n$ Theorem — ALL `k ≥ 1`, ALL `n ≥ 1`!):**
For **EVERY** dimension `k`, **EVERY** Witt length `n ≥ 1`, **EVERY** nonzero polynomial
`G : MvPolynomial (Fin k) L` (arbitrary degree, smooth, singular, elliptic, wild inseparable, or
hyperplane arrangement!), and **EVERY** rational Witt tuple `W : Fin m → Wn p n (Localization.Away (mvPolyToLaurent G))`:
on the ENTIRE open tropical-complement domain `D_trop(G) ⊆ (Lˣ)^k` where `G` has a unique minimal-valuation
monomial, the joint $W_n$-image of `W` is **ALWAYS** a **FINITE UNION OF AFFINE `ℤ/p^nℤ`-COSETS**! -/
theorem mvRat_tropical_complement_finite_union_cosets_Wn [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {n k m : ℕ} (hn : 1 ≤ n)
    (G : MvPolynomial (Fin k) L)
    (W : Fin m → Wn p n (Localization.Away (mvPolyToLaurent G))) :
    let H : MvLaurent k L := mvPolyToLaurent G
    let D_trop : Set (Fin k → L) :=
      {x : Fin k → L | (∀ j : Fin k, x j ≠ 0) ∧
        ∃ q ∈ H.coeff.support, ∀ q' ∈ H.coeff.support, q' ≠ q →
          addVal v (H.coeff q) + mvLaurentDotR q (fun j => addVal v (x j)) <
          addVal v (H.coeff q') + mvLaurentDotR q' (fun j => addVal v (x j))}
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x : Fin k → L) (hxD : x ∈ D_trop) (hH : mvLaurentEval x H ≠ 0),
        ∀ i : Fin m, WnEq p n (mvLaurentLocWnEval p (W i) hxD.1 hH) (ξ i) := by
  classical
  dsimp only
  let H : MvLaurent k L := mvPolyToLaurent G
  let D_q : (Fin k → ℤ) → Set (Fin k → L) := fun q =>
    {x : Fin k → L | (∀ j : Fin k, x j ≠ 0) ∧
      ∀ q' ∈ H.coeff.support, q' ≠ q →
        addVal v (H.coeff q) + mvLaurentDotR q (fun j => addVal v (x j)) <
        addVal v (H.coeff q') + mvLaurentDotR q' (fun j => addVal v (x j))}
  have hdom_q : ∀ q ∈ H.coeff.support, IsTermwiseMonomialDom v H (D_q q) := by
    intro q hq
    have hcq : H.coeff q ≠ 0 := Finsupp.mem_support_iff.mp hq
    let Δ : MvLaurent k L := AddMonoidAlgebra.single (-q) (H.coeff q)⁻¹ * H - 1
    refine ⟨H.coeff q, q, Δ, hcq, ?_, ?_⟩
    · dsimp only [Δ]
      have hmul : AddMonoidAlgebra.single q (H.coeff q) * AddMonoidAlgebra.single (-q) (H.coeff q)⁻¹ = 1 := by
        rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_inv_cancel₀ hcq]; rfl
      calc H = 1 * H := (one_mul H).symm
        _ = (AddMonoidAlgebra.single q (H.coeff q) * AddMonoidAlgebra.single (-q) (H.coeff q)⁻¹) * H := by rw [hmul]
        _ = AddMonoidAlgebra.single q (H.coeff q) * (1 + (AddMonoidAlgebra.single (-q) (H.coeff q)⁻¹ * H - 1)) := by ring
    · intro x hx r hr
      have hcoeff_Δ : Δ.coeff r = if r = 0 then 0 else (H.coeff q)⁻¹ * H.coeff (r + q) := by
        dsimp only [Δ]
        rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_mul,
          AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
        unfold Finsupp.sum
        have hsum_eq : ∑ b ∈ H.coeff.support, (if -q + b = r then (H.coeff q)⁻¹ * H.coeff b else 0) =
            (H.coeff q)⁻¹ * H.coeff (r + q) := by
          by_cases hmem : r + q ∈ H.coeff.support
          · rw [Finset.sum_eq_single (r + q)]
            · simp [add_comm]
            · intro b _ hbne; split_ifs with heq
              · exfalso; apply hbne; rw [← heq]; abel
              · rfl
            · intro h; exact (h hmem).elim
          · rw [Finsupp.notMem_support_iff.mp hmem, mul_zero]
            apply Finset.sum_eq_zero; intro b hb; split_ifs with heq
            · exfalso; apply hmem; have : b = r + q := by rw [← heq]; abel
              rwa [← this]
            · rfl
        rw [hsum_eq, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
        by_cases hr0 : r = 0
        · subst hr0; simp [inv_mul_cancel₀ hcq]
        · simp [hr0]
      have hr0 : r ≠ 0 := fun h0 => by
        have hne := Finsupp.mem_support_iff.mp hr
        rw [hcoeff_Δ] at hne; simp [h0] at hne
      have hΔr : Δ.coeff r = (H.coeff q)⁻¹ * H.coeff (r + q) := by
        rw [hcoeff_Δ]; simp [hr0]
      have hΔr_ne : (H.coeff q)⁻¹ * H.coeff (r + q) ≠ 0 := by
        rw [← hΔr]; exact Finsupp.mem_support_iff.mp hr
      rw [hΔr]
      have hrq_ne : H.coeff (r + q) ≠ 0 := right_ne_zero_of_mul hΔr_ne
      have hrq_supp : r + q ∈ H.coeff.support := Finsupp.mem_support_iff.mpr hrq_ne
      have hrq_ne_q : r + q ≠ q := fun h => hr0 (by simpa using congrArg (· - q) h)
      have hlt := hx.2 (r + q) hrq_supp hrq_ne_q
      have hdot : mvLaurentDotR (r + q) (fun j => addVal v (x j)) =
          mvLaurentDotR r (fun j => addVal v (x j)) + mvLaurentDotR q (fun j => addVal v (x j)) := by
        unfold mvLaurentDotR; rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _; change ((r j + q j : ℤ) : ℝ) * _ = _; push_cast; ring
      rw [addVal_mul v (inv_ne_zero hcq) hrq_ne, CoupledAS.addVal_inv v hcq]
      linarith
  have hbi := isFiniteUnionAffineCosetsWn_biUnion p H.coeff.support
    (fun q ξ => ∃ (x : Fin k → L) (hxD : x ∈ D_q q) (hH : mvLaurentEval x H ≠ 0),
      ∀ i : Fin m, WnEq p n (mvLaurentLocWnEval p (W i) hxD.1 hH) (ξ i))
    fun q hq => by
      have hvalInv : ∀ x₀ ∈ D_q q, ∀ x : Fin k → L,
          (∀ j : Fin k, HasValGt v (x j - x₀ j) (addVal v (x₀ j))) → x ∈ D_q q := by
        intro x₀ hx₀ x hx_ball
        have hx_info : ∀ j : Fin k, x j ≠ 0 ∧ addVal v (x j) = addVal v (x₀ j) := fun j => by
          have hrew : x j = x₀ j + (x j - x₀ j) := by ring
          rw [hrew]; exact addVal_add_eq_of_hasValGt v (hx₀.1 j) (hx_ball j)
        refine ⟨fun j => (hx_info j).1, fun q' hq' hne => ?_⟩
        have hdot : ∀ r : Fin k → ℤ, mvLaurentDotR r (fun j => addVal v (x j)) =
            mvLaurentDotR r (fun j => addVal v (x₀ j)) := fun r => by
          unfold mvLaurentDotR; apply Finset.sum_congr rfl; intro j _; dsimp only; rw [(hx_info j).2]
        rw [hdot q, hdot q']; exact hx₀.2 q' hq' hne
      have hthm := mvRat_tropical_monomial_dom_finite_union_cosets_Wn v p hHensel hNontriv hFinRes
        hn (D_q q) (fun _ hx => hx.1) hvalInv (hdom_q q hq) W
      obtain ⟨N, S, a, hspec⟩ := hthm
      refine ⟨N, S, a, fun ξ => ?_⟩
      rw [← hspec ξ]
      constructor
      · rintro ⟨x, hxD, hH, hsol⟩
        exact ⟨x, hxD, fun i => by convert hsol i⟩
      · rintro ⟨x, hxD, hsol⟩
        exact ⟨x, hxD, mvLaurentEval_ne_zero_of_termwiseDom v (hdom_q q hq) hxD hxD.1, hsol⟩
  obtain ⟨N, S, a, hspec⟩ := hbi
  refine ⟨N, S, a, fun ξ => ?_⟩
  rw [← hspec ξ]
  constructor
  · rintro ⟨x, ⟨hx_nz, q, hq, hmin⟩, hH, hsol⟩
    exact ⟨q, hq, x, ⟨hx_nz, hmin⟩, hH, hsol⟩
  · rintro ⟨q, hq, x, ⟨hx_nz, hmin⟩, hH, hsol⟩
    exact ⟨x, ⟨hx_nz, q, hq, hmin⟩, hH, hsol⟩

/-! ### 3.2 Abstract Laurent-Approximation Engine & Hensel-Transversal Smooth Curve Ball $W_n$ Engine -/

/-- Congruence closure of `IsFiniteUnionAffineCosetsWn`. -/
lemma isFiniteUnionAffineCosetsWn_congr {n m : ℕ} {P Q : (Fin m → Wn p n L) → Prop}
    (hPQ : ∀ ξ, P ξ ↔ Q ξ) (hP : IsFiniteUnionAffineCosetsWn p P) :
    IsFiniteUnionAffineCosetsWn p Q := by
  obtain ⟨N, S, a, hspec⟩ := hP
  exact ⟨N, S, a, fun ξ => (hPQ ξ).symm.trans (hspec ξ)⟩

/-- Any single point `a₀ : Fin m → Wn p n L` (up to `WnEq p n`) is a single affine `ℤ/p^nℤ`-coset. -/
lemma isFiniteUnionAffineCosetsWn_singleton {n m : ℕ} (a₀ : Fin m → Wn p n L) :
    IsFiniteUnionAffineCosetsWn p (fun ξ => ∀ i : Fin m, WnEq p n (a₀ i) (ξ i)) := by
  classical
  have : NeZero (p ^ n) := ⟨(pow_pos (Fact.out : p.Prime).pos n).ne'⟩
  refine ⟨1, fun _ => ⊤, fun _ => a₀, fun ξ => ?_⟩
  constructor
  · intro h
    refine ⟨0, fun c _ => wnEq_linComb p c fun i => wnEq_symm p (h i)⟩
  · rintro ⟨_, hk⟩ i
    let ei : Fin m → ZMod (p ^ n) := fun j => if j = i then 1 else 0
    have hci := hk ei Submodule.mem_top
    have hsum_e : ∀ g : Fin m → Wn p n L, wnLinComb p g ei = g i := fun g => by
      unfold wnLinComb
      rw [Finset.sum_eq_single i]
      · simp only [ei, ↓reduceIte]
        have h1 := wnZsmul_natCast p n 1 (g i)
        simpa using h1
      · intro j _ hji; simp [ei, hji, wnZsmul_zero]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [hsum_e, hsum_e] at hci
    exact wnEq_symm p hci

omit [Fact (Nat.Prime p)] [CharP L p] in
/-- Helper: finite-residue representative set `hFinResidue` immediately implies `hFinRes` under `hHensel`. -/
lemma hFinResidue_imp_hFinRes
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0) :
    ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s := by
  obtain ⟨R, _, hR⟩ := hFinResidue
  refine ⟨R, fun u hu => ?_⟩
  obtain ⟨r, hr, hgt⟩ := hR u hu
  exact ⟨r, hr, hHensel (u - r) ((val_lt_one_iff_hasValGt_zero v _).mpr hgt)⟩

/-- **ABSTRACT MASTER ENGINE (Universal Laurent-Approximable Family $W_n$ Theorem — ALL `k, n ≥ 1`):**
For ANY valuation-ball-invariant domain `D ⊆ (Lˣ)^k`, ANY map `F : (x : Fin k → L) → x ∈ D → Fin m → Wn p n L`,
and ANY approximating family `L_of : ℕ → Fin m → Wn p n (MvLaurent k L)` that agrees with `F` mod `℘_n`
on every open polydisk `B°(x₀, addVal v x₀)` for all sufficiently large `M ≥ M₀(x₀)`:
the joint $W_n$-image of `F` on `D` is a **FINITE UNION OF AFFINE `ℤ/p^nℤ`-COSETS**! -/
theorem mvLaurent_approx_family_finite_union_cosets_Wn [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {n k m : ℕ} (hn : 1 ≤ n)
    (D : Set (Fin k → L))
    (hD_nz : ∀ x ∈ D, ∀ j : Fin k, x j ≠ 0)
    (hD_valInv : ∀ x₀ ∈ D, ∀ x : Fin k → L,
      (∀ j : Fin k, HasValGt v (x j - x₀ j) (addVal v (x₀ j))) → x ∈ D)
    (F : (x : Fin k → L) → x ∈ D → Fin m → Wn p n L)
    (L_of : ℕ → Fin m → Wn p n (MvLaurent k L))
    (hex_thresh : ∀ (x₀ : Fin k → L) (hx₀ : x₀ ∈ D),
      ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M →
        ∀ (x : Fin k → L) (hx_ball : ∀ j : Fin k, HasValGt v (x j - x₀ j) (addVal v (x₀ j))) (i : Fin m),
          WnEq p n (F x (hD_valInv x₀ hx₀ x hx_ball) i)
                   (mvLaurentWnEval p (L_of M i) (hD_nz x (hD_valInv x₀ hx₀ x hx_ball)))) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x : Fin k → L) (hxD : x ∈ D), ∀ i : Fin m, WnEq p n (F x hxD i) (ξ i) := by
  classical
  have : NeZero (p ^ n) := ⟨(pow_pos (Fact.out : p.Prime).pos n).ne'⟩
  by_cases hD_empty : D = ∅
  · refine ⟨0, fun i => i.elim0, fun i => i.elim0, fun ξ => ?_⟩
    simp [hD_empty]
  obtain ⟨x_any, hx_any⟩ := Set.nonempty_iff_ne_empty.mpr hD_empty
  by_cases hNotTriv : ∃ α₀ : L, ¬ InWP p α₀
  swap
  · push Not at hNotTriv
    have hAllWn : ∀ A : Wn p n L, InWnWP p n A := inWnWP_all_of_inWP_all p hNotTriv n
    refine ⟨1, fun _ => ⊥, fun _ => F x_any hx_any, fun ξ => ?_⟩
    constructor
    · intro _; refine ⟨0, fun c hc => ?_⟩
      have hc0 : c = 0 := by simpa using hc
      rw [hc0, wnLinComb_zero, wnLinComb_zero]; exact wnEq_refl p 0
    · intro _; exact ⟨x_any, hx_any, fun i => hAllWn _⟩
  choose M_of hM_pos hM_spec using fun x₀ : {x // x ∈ D} => hex_thresh x₀.1 x₀.2
  let V_of : (x₀ : {x // x ∈ D}) → Submodule (ZMod (p ^ n)) (Fin m → ZMod (p ^ n)) := fun x₀ =>
    mvLaurentWnCollapsedSubmodule v p (L_of (M_of x₀)) (fun j => addVal v (x₀.1 j))
  have hshell : ∀ (x₀ : {x // x ∈ D}) (ξ : Fin m → Wn p n L),
      (∃ (x : Fin k → L) (hx_ball : ∀ j : Fin k, HasValGt v (x j - x₀.1 j) (addVal v (x₀.1 j))),
        ∀ i : Fin m, WnEq p n (F x (hD_valInv x₀.1 x₀.2 x hx_ball) i) (ξ i)) ↔
      (∀ c ∈ V_of x₀,
        WnEq p n (wnLinComb p (F x₀.1 x₀.2) c) (wnLinComb p ξ c)) := by
    intro x₀ ξ
    have h0_ball : ∀ j : Fin k, HasValGt v (x₀.1 j - x₀.1 j) (addVal v (x₀.1 j)) := fun j => by
      rw [sub_self]; exact hasValGt_zero v _
    have hW0_L0 : ∀ i : Fin m,
        WnEq p n (F x₀.1 x₀.2 i) (mvLaurentWnEval p (L_of (M_of x₀) i) (hD_nz x₀.1 x₀.2)) := fun i =>
      hM_spec x₀ (M_of x₀) le_rfl x₀.1 h0_ball i
    have hL_sh := exact_mvLaurent_shell_Wn_image v p hHensel hNontriv hn (L_of (M_of x₀)) (hD_nz x₀.1 x₀.2) ξ
    constructor
    · rintro ⟨x, hx_ball, hsol⟩ c hc
      have hL_sol : ∀ i, WnEq p n (mvLaurentWnEval p (L_of (M_of x₀) i) (hD_nz x (hD_valInv x₀.1 x₀.2 x hx_ball))) (ξ i) :=
        fun i => wnEq_trans p (wnEq_symm p (hM_spec x₀ (M_of x₀) le_rfl x hx_ball i)) (hsol i)
      have h1 := hL_sh.mp ⟨x, hD_nz x (hD_valInv x₀.1 x₀.2 x hx_ball), hx_ball, hL_sol⟩ c hc
      exact wnEq_trans p (wnEq_linComb p c hW0_L0) h1
    · intro haff
      have hL_aff : ∀ c ∈ V_of x₀,
          WnEq p n (wnLinComb p (fun i => mvLaurentWnEval p (L_of (M_of x₀) i) (hD_nz x₀.1 x₀.2)) c)
                   (wnLinComb p ξ c) := fun c hc =>
        wnEq_trans p (wnEq_symm p (wnEq_linComb p c hW0_L0)) (haff c hc)
      obtain ⟨x, hx_ne, hx_ball, hx_sol⟩ := hL_sh.mpr hL_aff
      refine ⟨x, hx_ball, fun i => ?_⟩
      have h1 := hM_spec x₀ (M_of x₀) le_rfl x hx_ball i
      have hcongr : mvLaurentWnEval p (L_of (M_of x₀) i) (hD_nz x (hD_valInv x₀.1 x₀.2 x hx_ball)) =
          mvLaurentWnEval p (L_of (M_of x₀) i) hx_ne := rfl
      rw [hcongr] at h1
      exact wnEq_trans p h1 (hx_sol i)
  obtain ⟨S_n, hSn⟩ := exists_finRes_Wn v p hFinRes n
  obtain ⟨s₀_n, hs₀_n_mem, _⟩ := hSn 0 (fun i => by rw [TruncatedWittVector.coeff_zero]; exact hasValGe_zero v _)
  have hpair_diff : ∀ (x₁ x₂ : {x // x ∈ D}) (c : Fin m → ZMod (p ^ n)),
      c ∈ V_of x₁ → c ∈ V_of x₂ →
      ∃ s ∈ S_n, WnEq p n (wnLinComb p (F x₁.1 x₁.2) c - wnLinComb p (F x₂.1 x₂.2) c) s := by
    intro x₁ x₂ c hc₁ hc₂
    let M : ℕ := max (M_of x₁) (M_of x₂)
    obtain ⟨C_M, R_M, U_M, hRM_red, hRM_c0, hRM_eq⟩ := exists_mvLaurentWnReduce p n (wnLinComb p (L_of M) c)
    have hpt : ∀ (z : {x // x ∈ D}), M_of z ≤ M → c ∈ V_of z →
        ∃ O : Wn p n L, (∀ i : Fin n, HasValGe v (O.coeff i) 0) ∧
          WnEq p n (wnLinComb p (F z.1 z.2) c) (C_M + O) := by
      intro z hMz hcz
      have h0_ball : ∀ j : Fin k, HasValGt v (z.1 j - z.1 j) (addVal v (z.1 j)) := fun j => by
        rw [sub_self]; exact hasValGt_zero v _
      have hWz_LM : WnEq p n (wnLinComb p (F z.1 z.2) c)
          (mvLaurentWnEval p (wnLinComb p (L_of M) c) (hD_nz z.1 z.2)) := by
        have hlin : mvLaurentWnEval p (wnLinComb p (L_of M) c) (hD_nz z.1 z.2) =
            wnLinComb p (fun i => mvLaurentWnEval p (L_of M i) (hD_nz z.1 z.2)) c := by
          unfold mvLaurentWnEval; rw [wnLinComb_map]
        rw [hlin]
        exact wnEq_linComb p c fun i => hM_spec z M hMz z.1 h0_ball i
      have hLM_col : ∀ (t : Fin k → L) (ht_ne : ∀ j : Fin k, t j ≠ 0),
          (∀ j : Fin k, HasValGt v (t j - z.1 j) (addVal v (z.1 j))) →
          WnEq p n (mvLaurentWnEval p (wnLinComb p (L_of M) c) ht_ne)
                   (mvLaurentWnEval p (wnLinComb p (L_of M) c) (hD_nz z.1 z.2)) := by
        intro t ht_ne ht_ball
        have htD : t ∈ D := hD_valInv z.1 z.2 t ht_ball
        have hWt_LM : WnEq p n (wnLinComb p (F t htD) c)
            (mvLaurentWnEval p (wnLinComb p (L_of M) c) ht_ne) := by
          have hlin : mvLaurentWnEval p (wnLinComb p (L_of M) c) ht_ne =
              wnLinComb p (fun i => mvLaurentWnEval p (L_of M i) ht_ne) c := by
            unfold mvLaurentWnEval; rw [wnLinComb_map]
          rw [hlin]
          exact wnEq_linComb p c fun i => hM_spec z M hMz t ht_ball i
        have hW_same : WnEq p n (wnLinComb p (F z.1 z.2) c) (wnLinComb p (F t htD) c) :=
          (hshell z (F t htD)).mp ⟨t, ht_ball, fun _ => wnEq_refl p _⟩ c hcz
        exact wnEq_trans p (wnEq_symm p hWt_LM) (wnEq_trans p (wnEq_symm p hW_same) hWz_LM)
      have hRM_ball := mvLaurent_collapsed_R_in_ball v p hHensel hNontriv hNotTriv
        (wnLinComb p (L_of M) c) C_M R_M U_M hRM_red hRM_c0 hRM_eq (hD_nz z.1 z.2) hLM_col
      refine ⟨mvLaurentWnEval p R_M (hD_nz z.1 z.2), fun i => ?_, ?_⟩
      · rw [coeff_mvLaurentWnEval]
        exact mvLaurentEval_mem_ballSubring_ge v (hD_nz z.1 z.2) (fun _ => rfl) (hRM_ball i)
      · have hLR : WnEq p n (mvLaurentWnEval p (wnLinComb p (L_of M) c) (hD_nz z.1 z.2))
            (C_M + mvLaurentWnEval p R_M (hD_nz z.1 z.2)) := by
          refine ⟨mvLaurentWnEval p U_M (hD_nz z.1 z.2), ?_⟩
          have hm := congrArg (mvLaurentWnEval p · (hD_nz z.1 z.2)) hRM_eq
          rw [mvLaurentWnEval_sub, mvLaurentWnEval_sub, mvLaurentWnEval_const, mvLaurentWnEval_wp] at hm
          rw [← hm]; abel
        exact wnEq_trans p hWz_LM hLR
    obtain ⟨O₁, hO₁_ge, hO₁_eq⟩ := hpt x₁ (le_max_left _ _) hc₁
    obtain ⟨O₂, hO₂_ge, hO₂_eq⟩ := hpt x₂ (le_max_right _ _) hc₂
    have hdiff_eq : WnEq p n (wnLinComb p (F x₁.1 x₁.2) c - wnLinComb p (F x₂.1 x₂.2) c) (O₁ - O₂) := by
      have hsub := wnEq_sub p hO₁_eq hO₂_eq
      have hrew : (C_M + O₁) - (C_M + O₂) = O₁ - O₂ := by abel
      rwa [hrew] at hsub
    obtain ⟨s, hs_mem, hs_eq⟩ := hSn (O₁ - O₂) (wn_sub_hasValGe_zero v p hO₁_ge hO₂_ge)
    exact ⟨s, hs_mem, wnEq_trans p hdiff_eq hs_eq⟩
  let Kset : {x // x ∈ D} → Finset (Fin m → ZMod (p ^ n)) := fun x₀ =>
    Finset.univ.filter fun c => c ∈ V_of x₀
  have hK_fin : (Set.range Kset).Finite := Set.toFinite _
  let HitK : Finset (Finset (Fin m → ZMod (p ^ n))) := hK_fin.toFinset
  choose baseOf hbaseOf using fun Ks : {Ks // Ks ∈ HitK} => (Set.Finite.mem_toFinset hK_fin).mp Ks.2
  let Sig := Finset (Fin m → ZMod (p ^ n)) × ((Fin m → ZMod (p ^ n)) → {s // s ∈ S_n})
  let sigOf : {x // x ∈ D} → Sig := fun x =>
    let Ks := Kset x
    have hKs : Ks ∈ HitK := (Set.Finite.mem_toFinset hK_fin).mpr ⟨x, rfl⟩
    let x₀ := baseOf ⟨Ks, hKs⟩
    (Ks, fun c => if hc : c ∈ V_of x then
      have hc₀ : c ∈ V_of x₀ := by
        have h1 : c ∈ Ks := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
        have hb : Kset x₀ = Ks := hbaseOf ⟨Ks, hKs⟩
        rw [← hb] at h1; exact (Finset.mem_filter.mp h1).2
      let h := hpair_diff x x₀ c hc hc₀
      ⟨h.choose, h.choose_spec.1⟩
    else ⟨s₀_n, hs₀_n_mem⟩)
  have hImg_fin : (Set.range sigOf).Finite := Set.toFinite _
  let sigFinset : Finset Sig := hImg_fin.toFinset
  choose repOf hrepOf using fun σ : {σ // σ ∈ sigFinset} => (Set.Finite.mem_toFinset hImg_fin).mp σ.2
  let eSig : Fin sigFinset.card ≃ {σ // σ ∈ sigFinset} := (Fintype.equivFinOfCardEq (Fintype.card_coe sigFinset)).symm
  refine ⟨sigFinset.card,
    fun idx => V_of (repOf (eSig idx)),
    fun idx => F (repOf (eSig idx)).1 (repOf (eSig idx)).2,
    fun ξ => ?_⟩
  constructor
  · rintro ⟨x, hxD, hsol⟩
    let xs : {y // y ∈ D} := ⟨x, hxD⟩
    let σ : Sig := sigOf xs
    have hσ_mem : σ ∈ sigFinset := (Set.Finite.mem_toFinset hImg_fin).mpr ⟨xs, rfl⟩
    let idx : Fin sigFinset.card := eSig.symm ⟨σ, hσ_mem⟩
    refine ⟨idx, fun c hc => ?_⟩
    simp only [idx, Equiv.apply_symm_apply] at hc ⊢
    let xr := repOf ⟨σ, hσ_mem⟩
    have hsig_eq : sigOf xr = sigOf xs := hrepOf ⟨σ, hσ_mem⟩
    have hK_eq : Kset xr = Kset xs := congrArg Prod.fst hsig_eq
    have hKs_mem : Kset xs ∈ HitK := (Set.Finite.mem_toFinset hK_fin).mpr ⟨xs, rfl⟩
    have hKr_mem : Kset xr ∈ HitK := (Set.Finite.mem_toFinset hK_fin).mpr ⟨xr, rfl⟩
    have hbase_eq : baseOf ⟨Kset xr, hKr_mem⟩ = baseOf ⟨Kset xs, hKs_mem⟩ := by
      congr 1; exact Subtype.ext hK_eq
    have hc_xs : c ∈ V_of xs := by
      have h1 : c ∈ Kset xr := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
      rw [hK_eq] at h1; exact (Finset.mem_filter.mp h1).2
    have hval_eq : (sigOf xr).2 c = (sigOf xs).2 c := congrFun (congrArg Prod.snd hsig_eq) c
    have hcr_base : c ∈ V_of (baseOf ⟨Kset xr, hKr_mem⟩) := by
      have h1 : c ∈ Kset xr := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
      have hb : Kset (baseOf ⟨Kset xr, hKr_mem⟩) = Kset xr := hbaseOf ⟨Kset xr, hKr_mem⟩
      rw [← hb] at h1; exact (Finset.mem_filter.mp h1).2
    have hcs_base : c ∈ V_of (baseOf ⟨Kset xs, hKs_mem⟩) := by
      have h1 : c ∈ Kset xs := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc_xs⟩
      have hb : Kset (baseOf ⟨Kset xs, hKs_mem⟩) = Kset xs := hbaseOf ⟨Kset xs, hKs_mem⟩
      rw [← hb] at h1; exact (Finset.mem_filter.mp h1).2
    have hc_xr : c ∈ V_of xr := hc
    have hcr_diff : WnEq p n
        (wnLinComb p (F xr.1 xr.2) c -
         wnLinComb p (F (baseOf ⟨Kset xr, hKr_mem⟩).1 (baseOf ⟨Kset xr, hKr_mem⟩).2) c)
        ((sigOf xr).2 c).1 := by
      dsimp only [sigOf]; split_ifs
      exact (hpair_diff xr (baseOf ⟨Kset xr, hKr_mem⟩) c hc_xr hcr_base).choose_spec.2
    have hcs_diff : WnEq p n
        (wnLinComb p (F xs.1 xs.2) c -
         wnLinComb p (F (baseOf ⟨Kset xs, hKs_mem⟩).1 (baseOf ⟨Kset xs, hKs_mem⟩).2) c)
        ((sigOf xs).2 c).1 := by
      dsimp only [sigOf]; split_ifs
      exact (hpair_diff xs (baseOf ⟨Kset xs, hKs_mem⟩) c hc_xs hcs_base).choose_spec.2
    rw [hbase_eq, hval_eq] at hcr_diff
    have hsame_W : WnEq p n (wnLinComb p (F xs.1 xs.2) c) (wnLinComb p (F xr.1 xr.2) c) := by
      have hsub := wnEq_sub p hcs_diff hcr_diff
      have hrew1 : (wnLinComb p (F xs.1 xs.2) c -
            wnLinComb p (F (baseOf ⟨Kset xs, hKs_mem⟩).1 (baseOf ⟨Kset xs, hKs_mem⟩).2) c) -
          (wnLinComb p (F xr.1 xr.2) c -
            wnLinComb p (F (baseOf ⟨Kset xs, hKs_mem⟩).1 (baseOf ⟨Kset xs, hKs_mem⟩).2) c) =
          wnLinComb p (F xs.1 xs.2) c - wnLinComb p (F xr.1 xr.2) c := by abel
      rw [hrew1, sub_self] at hsub
      unfold WnEq at hsub ⊢; rwa [sub_zero] at hsub
    have h1 := wnEq_trans p (wnEq_symm p (wnEq_linComb p c hsol)) hsame_W
    convert h1
    simp
  · rintro ⟨idx, haff⟩
    let xr := repOf (eSig idx)
    have haff' : ∀ c ∈ V_of xr, WnEq p n (wnLinComb p (F xr.1 xr.2) c) (wnLinComb p ξ c) :=
      fun c hc => wnEq_symm p (haff c hc)
    obtain ⟨x, hx_ball, hx_sol⟩ := (hshell xr ξ).mpr haff'
    exact ⟨x, hD_valInv xr.1 xr.2 x hx_ball, hx_sol⟩

/-- Evaluation ring hom `Localization.Away G →+* L` for `G : MvPolynomial (Fin k) L` at `x` with `G(x) ≠ 0`. -/
def mvPolyLocEvalHom {k : ℕ} {G : MvPolynomial (Fin k) L} (x : Fin k → L)
    (hG : MvPolynomial.eval x G ≠ 0) : Localization.Away G →+* L :=
  IsLocalization.Away.lift G (isUnit_iff_ne_zero.mpr (show MvPolynomial.eval x G ≠ 0 from hG))

omit [Fact (Nat.Prime p)] [CharP L p] in
lemma mvPolyLocEvalHom_mk {k : ℕ} {G : MvPolynomial (Fin k) L} (x : Fin k → L)
    (hG : MvPolynomial.eval x G ≠ 0) (f : MvPolynomial (Fin k) L) (d : ℕ) :
    mvPolyLocEvalHom x hG
      (IsLocalization.mk' (Localization.Away G) f (⟨G ^ d, d, rfl⟩ : Submonoid.powers G)) =
    MvPolynomial.eval x f / (MvPolynomial.eval x G) ^ d := by
  have hGd : (MvPolynomial.eval x G) ^ d ≠ 0 := pow_ne_zero d hG
  rw [eq_div_iff hGd]
  have hspec := IsLocalization.mk'_spec' (Localization.Away G) f (⟨G ^ d, d, rfl⟩ : Submonoid.powers G)
  have h1 := congrArg (mvPolyLocEvalHom x hG) hspec
  rw [map_mul] at h1
  have hlift : ∀ P : MvPolynomial (Fin k) L,
      mvPolyLocEvalHom x hG (algebraMap (MvPolynomial (Fin k) L) (Localization.Away G) P) =
      MvPolynomial.eval x P := fun P => by
    dsimp only [mvPolyLocEvalHom]; rw [IsLocalization.Away.lift_eq]
  rw [hlift, hlift, map_pow, mul_comm] at h1
  exact h1

/-- Evaluation of a rational Witt vector `W : Wn p n (Localization.Away G)` at `x : Fin k → L` where `G(x) ≠ 0`. -/
def mvPolyLocWnEval {n k : ℕ} {G : MvPolynomial (Fin k) L} (W : Wn p n (Localization.Away G))
    {x : Fin k → L} (hG : MvPolynomial.eval x G ≠ 0) : Wn p n L :=
  wnMap p n (mvPolyLocEvalHom x hG) W

omit [CharP L p] in
lemma coeff_mvPolyLocWnEval {n k : ℕ} {G : MvPolynomial (Fin k) L} (W : Wn p n (Localization.Away G))
    {x : Fin k → L} (hG : MvPolynomial.eval x G ≠ 0) (i : Fin n) :
    (mvPolyLocWnEval p W hG).coeff i = mvPolyLocEvalHom x hG (W.coeff i) :=
  coeff_wnMap p n (mvPolyLocEvalHom x hG) W i

/-- Canonical localization inclusion `Localization.Away G →+* Localization.Away (A * G)`. -/
def mvPolyLocMapMulLeft {k : ℕ} (A G : MvPolynomial (Fin k) L) :
    Localization.Away G →+* Localization.Away (A * G) :=
  IsLocalization.Away.lift G (show IsUnit (algebraMap (MvPolynomial (Fin k) L) (Localization.Away (A * G)) G) from by
    have hu : IsUnit (algebraMap (MvPolynomial (Fin k) L) (Localization.Away (A * G)) (A * G)) :=
      IsLocalization.Away.algebraMap_isUnit (A * G)
    rw [map_mul] at hu
    exact isUnit_of_mul_isUnit_right hu)

omit [Fact (Nat.Prime p)] [CharP L p] in
lemma mvPolyLocEvalHom_mapMulLeft {k : ℕ} (A G : MvPolynomial (Fin k) L)
    (x : Fin k → L) (hAG : MvPolynomial.eval x (A * G) ≠ 0) (hG : MvPolynomial.eval x G ≠ 0)
    (a : Localization.Away G) :
    mvPolyLocEvalHom x hAG (mvPolyLocMapMulLeft A G a) = mvPolyLocEvalHom x hG a := by
  have hcomp : (mvPolyLocEvalHom x hAG).comp (mvPolyLocMapMulLeft A G) = mvPolyLocEvalHom x hG := by
    apply IsLocalization.ringHom_ext (Submonoid.powers G)
    apply RingHom.ext; intro f
    simp only [RingHom.comp_apply, mvPolyLocMapMulLeft, mvPolyLocEvalHom, IsLocalization.Away.lift_eq]
  exact congrArg (fun φ => φ a) hcomp

/-- Canonical embedding `Localization.Away G →+* Localization.Away (mvPolyToLaurent G)`. -/
def mvPolyLocToLaurent {k : ℕ} (G : MvPolynomial (Fin k) L) :
    Localization.Away G →+* Localization.Away (mvPolyToLaurent G) :=
  IsLocalization.Away.lift G
    (show IsUnit (((algebraMap (MvLaurent k L) (Localization.Away (mvPolyToLaurent G))).comp mvPolyToLaurent) G) from
      IsLocalization.Away.algebraMap_isUnit (mvPolyToLaurent G))

omit [Fact (Nat.Prime p)] [CharP L p] in
lemma mvLaurentLocEvalHom_polyToLaurent {k : ℕ} (G : MvPolynomial (Fin k) L)
    (x : Fin k → L) (hx : ∀ j : Fin k, x j ≠ 0)
    (hG : MvPolynomial.eval x G ≠ 0) (hGL : mvLaurentEval x (mvPolyToLaurent G) ≠ 0)
    (a : Localization.Away G) :
    mvLaurentLocEvalHom x hx hGL (mvPolyLocToLaurent G a) = mvPolyLocEvalHom x hG a := by
  have hcomp : (mvLaurentLocEvalHom x hx hGL).comp (mvPolyLocToLaurent G) = mvPolyLocEvalHom x hG := by
    apply IsLocalization.ringHom_ext (Submonoid.powers G)
    apply RingHom.ext; intro f
    simp only [RingHom.comp_apply, mvPolyLocToLaurent, mvLaurentLocEvalHom, mvPolyLocEvalHom,
      IsLocalization.Away.lift_eq]
    exact mvLaurentEval_mvPolyToLaurent f hx
  exact congrArg (fun φ => φ a) hcomp

/-- Polynomial substitution pullback `Localization.Away G →+* Localization.Away H` when `bind₁ ψ G` divides `H ^ s` (via `Q`). -/
def mvPolyLocPullback {k₁ k₂ : ℕ} (ψ : Fin k₁ → MvPolynomial (Fin k₂) L)
    (G : MvPolynomial (Fin k₁) L) (H Q : MvPolynomial (Fin k₂) L) (s : ℕ)
    (hdiv : MvPolynomial.bind₁ ψ G * Q = H ^ s) :
    Localization.Away G →+* Localization.Away H :=
  IsLocalization.Away.lift G
    (show IsUnit (((algebraMap (MvPolynomial (Fin k₂) L) (Localization.Away H)).comp (MvPolynomial.bind₁ ψ).toRingHom) G) from by
      have hu : IsUnit (algebraMap (MvPolynomial (Fin k₂) L) (Localization.Away H) (H ^ s)) :=
        IsLocalization.map_units (Localization.Away H) (⟨H ^ s, s, rfl⟩ : Submonoid.powers H)
      rw [← hdiv, map_mul] at hu
      exact isUnit_of_mul_isUnit_left hu)

omit [Fact (Nat.Prime p)] [CharP L p] in
lemma mvPolyLocEvalHom_pullback {k₁ k₂ : ℕ} (ψ : Fin k₁ → MvPolynomial (Fin k₂) L)
    (G : MvPolynomial (Fin k₁) L) (H Q : MvPolynomial (Fin k₂) L) (s : ℕ)
    (hdiv : MvPolynomial.bind₁ ψ G * Q = H ^ s)
    (x : Fin k₂ → L) (hH : MvPolynomial.eval x H ≠ 0)
    (hG : MvPolynomial.eval (fun i => MvPolynomial.eval x (ψ i)) G ≠ 0)
    (a : Localization.Away G) :
    mvPolyLocEvalHom x hH (mvPolyLocPullback ψ G H Q s hdiv a) =
      mvPolyLocEvalHom (fun i => MvPolynomial.eval x (ψ i)) hG a := by
  have hcomp : (mvPolyLocEvalHom x hH).comp (mvPolyLocPullback ψ G H Q s hdiv) =
      mvPolyLocEvalHom (fun i => MvPolynomial.eval x (ψ i)) hG := by
    apply IsLocalization.ringHom_ext (Submonoid.powers G)
    apply RingHom.ext; intro f
    simp only [RingHom.comp_apply, mvPolyLocPullback, mvPolyLocEvalHom, IsLocalization.Away.lift_eq]
    change MvPolynomial.eval x (MvPolynomial.bind₁ ψ f) = _
    change MvPolynomial.eval₂Hom (RingHom.id L) x (MvPolynomial.bind₁ ψ f) = _
    rw [MvPolynomial.eval₂Hom_bind₁]; rfl
  exact congrArg (fun φ => φ a) hcomp

/-- Laurent substitution pullback `Localization.Away G →+* Localization.Away H` when `aeval ψ G * Q = H ^ s`. -/
def mvPolyLocPullbackLaurent {k₁ k₂ : ℕ} (ψ : Fin k₁ → MvLaurent k₂ L)
    (G : MvPolynomial (Fin k₁) L) (H Q : MvLaurent k₂ L) (s : ℕ)
    (hdiv : MvPolynomial.aeval ψ G * Q = H ^ s) :
    Localization.Away G →+* Localization.Away H :=
  IsLocalization.Away.lift G
    (show IsUnit (((algebraMap (MvLaurent k₂ L) (Localization.Away H)).comp (MvPolynomial.aeval ψ).toRingHom) G) from by
      have hu : IsUnit (algebraMap (MvLaurent k₂ L) (Localization.Away H) (H ^ s)) :=
        IsLocalization.map_units (Localization.Away H) (⟨H ^ s, s, rfl⟩ : Submonoid.powers H)
      rw [← hdiv, map_mul] at hu
      exact isUnit_of_mul_isUnit_left hu)

omit [Fact (Nat.Prime p)] [CharP L p] in
lemma mvLaurentLocEvalHom_pullbackLaurent {k₁ k₂ : ℕ} (ψ : Fin k₁ → MvLaurent k₂ L)
    (G : MvPolynomial (Fin k₁) L) (H Q : MvLaurent k₂ L) (s : ℕ)
    (hdiv : MvPolynomial.aeval ψ G * Q = H ^ s)
    (x : Fin k₂ → L) (hx : ∀ j : Fin k₂, x j ≠ 0)
    (hH : mvLaurentEval x H ≠ 0)
    (hG : MvPolynomial.eval (fun i => mvLaurentEval x (ψ i)) G ≠ 0)
    (a : Localization.Away G) :
    mvLaurentLocEvalHom x hx hH (mvPolyLocPullbackLaurent ψ G H Q s hdiv a) =
      mvPolyLocEvalHom (fun i => mvLaurentEval x (ψ i)) hG a := by
  have hcomp : (mvLaurentLocEvalHom x hx hH).comp (mvPolyLocPullbackLaurent ψ G H Q s hdiv) =
      mvPolyLocEvalHom (fun i => mvLaurentEval x (ψ i)) hG := by
    apply IsLocalization.ringHom_ext (Submonoid.powers G)
    apply RingHom.ext; intro f
    simp only [RingHom.comp_apply, mvPolyLocPullbackLaurent, mvLaurentLocEvalHom, mvPolyLocEvalHom,
      IsLocalization.Away.lift_eq]
    change mvLaurentEvalHom x hx (MvPolynomial.aeval ψ f) = MvPolynomial.eval (fun i => mvLaurentEval x (ψ i)) f
    induction f using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.aeval_C, MvPolynomial.eval_C]
      change mvLaurentEval x (AddMonoidAlgebra.single 0 a) = a
      rw [mvLaurentEval_single]; simp
    | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
    | mul_X p₁ j h₁ => rw [map_mul, map_mul, map_mul, h₁, MvPolynomial.aeval_X, MvPolynomial.eval_X]; rfl
  exact congrArg (fun φ => φ a) hcomp

end TropicalAndHenselEngines

/-! ### 3.2b Simplified Newton Iteration & Hensel-Transversal Smooth Curve Ball $W_n$ Engine -/

section HenselSmoothEngine

/-- Simplified Newton iteration polynomials `Y_M(X, Z)` inverting `G(X, Y) = Z` near `(0, 0)`
using fixed slope `u₀ = G.coeff (single 1 1) ∈ 𝒪_Lˣ`. -/
noncomputable def smoothNewtonPoly {L : Type*} [Field L]
    (G : MvPolynomial (Fin 2) L) (u₀ : L) : ℕ → MvPolynomial (Fin 2) L
  | 0 => 0
  | M + 1 =>
    let YM := smoothNewtonPoly G u₀ M
    YM - MvPolynomial.C u₀⁻¹ * (MvPolynomial.bind₁ ![MvPolynomial.X 0, YM] G - MvPolynomial.X 1)

private noncomputable def specPolyX {L : Type*} [CommRing L]
    (G : MvPolynomial (Fin 2) L) (x : L) : Polynomial L :=
  MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C x, Polynomial.X] G

private lemma specPolyX_eval {L : Type*} [CommRing L]
    (G : MvPolynomial (Fin 2) L) (x y : L) :
    (specPolyX G x).eval y = MvPolynomial.eval ![x, y] G := by
  unfold specPolyX
  change (Polynomial.evalRingHom y) (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C x, Polynomial.X] G) = _
  rw [← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom]
  have hfn : (fun i => (Polynomial.evalRingHom y) (![Polynomial.C x, Polynomial.X] i)) = ![x, y] := by
    funext i; fin_cases i <;> simp
  have hC : (Polynomial.evalRingHom y).comp Polynomial.C = RingHom.id L := by ext r; simp
  rw [hfn, hC]; rfl

private lemma specPolyX_eq_sum {L : Type*} [CommRing L]
    (G : MvPolynomial (Fin 2) L) (x : L) :
    specPolyX G x =
      ∑ m ∈ G.support, Polynomial.C (G.coeff m * x ^ (m 0)) * Polynomial.X ^ (m 1) := by
  unfold specPolyX
  conv_lhs => rw [G.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
  simp [map_mul, map_pow, mul_assoc]

private lemma specPolyX_coeff {L : Type*} [CommRing L]
    (G : MvPolynomial (Fin 2) L) (x : L) (k : ℕ) :
    (specPolyX G x).coeff k =
      ∑ m ∈ G.support, if m 1 = k then G.coeff m * x ^ (m 0) else 0 := by
  rw [specPolyX_eq_sum, ← Polynomial.lcoeff_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases h : k = m 1
  · subst h; simp
  · have h' : m 1 ≠ k := Ne.symm h
    simp [h, h']

private lemma fin2_finsupp_eq_zero_iff (m : Fin 2 →₀ ℕ) :
    m = 0 ↔ m 0 = 0 ∧ m 1 = 0 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption

private lemma fin2_finsupp_eq_single1_iff (m : Fin 2 →₀ ℕ) :
    m = Finsupp.single 1 1 ↔ m 0 = 0 ∧ m 1 = 1 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> simp [h0, h1]

private lemma specPolyX_coeff_int {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (G : MvPolynomial (Fin 2) L) (hG_int : ∀ m, HasValGe v (G.coeff m) 0)
    {x : L} (hx : HasValGe v x 0) (k : ℕ) :
    HasValGe v ((specPolyX G x).coeff k) 0 := by
  rw [specPolyX_coeff]; apply hasValGe_sum; intro m _
  split_ifs
  · have hp := CoupledAS.hasValGe_pow v hx (m 0); rw [mul_zero] at hp
    have hm := CoupledAS.hasValGe_mul v (hG_int m) hp; rwa [add_zero] at hm
  · exact Or.inl rfl

private lemma specPolyX_coeff_zero_sub_eval0_gt {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (G : MvPolynomial (Fin 2) L) (hG_int : ∀ m, HasValGe v (G.coeff m) 0)
    {x : L} (hx : HasValGt v x 0) :
    HasValGt v ((specPolyX G x).coeff 0 - MvPolynomial.eval 0 G) 0 := by
  have hev0 : MvPolynomial.eval 0 G = G.coeff 0 := by rw [MvPolynomial.eval_zero]; rfl
  rw [hev0, specPolyX_coeff]
  by_cases hmem : (0 : Fin 2 →₀ ℕ) ∈ G.support
  · rw [← Finset.add_sum_erase G.support _ hmem]
    simp only [Finsupp.coe_zero, Pi.zero_apply, ↓reduceIte, pow_zero, mul_one, add_sub_cancel_left]
    apply hasValGt_sum; intro m hm
    have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
    split_ifs with h1
    · have hpos : 1 ≤ m 0 := by
        by_contra hlt; exact hm0 ((fin2_finsupp_eq_zero_iff m).mpr ⟨by omega, h1⟩)
      have hp := hasValGt_pow v hx hpos; rw [mul_zero] at hp
      have hmul := hasValGt_mul_of_ge_gt v (hG_int m) hp; rwa [zero_add] at hmul
    · exact Or.inl rfl
  · have hG0 : G.coeff 0 = 0 := MvPolynomial.notMem_support_iff.mp hmem
    rw [hG0, sub_zero]; apply hasValGt_sum; intro m hm
    have hm0 : m ≠ 0 := fun heq => hmem (heq ▸ hm)
    split_ifs with h1
    · have hpos : 1 ≤ m 0 := by
        by_contra hlt; exact hm0 ((fin2_finsupp_eq_zero_iff m).mpr ⟨by omega, h1⟩)
      have hp := hasValGt_pow v hx hpos; rw [mul_zero] at hp
      have hmul := hasValGt_mul_of_ge_gt v (hG_int m) hp; rwa [zero_add] at hmul
    · exact Or.inl rfl

private lemma specPolyX_coeff_zero_sub_eval0_ge {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (G : MvPolynomial (Fin 2) L) (hG_int : ∀ m, HasValGe v (G.coeff m) 0)
    {x : L} {ε : ℝ} (hε : 0 < ε) (hx : HasValGe v x ε) :
    HasValGe v ((specPolyX G x).coeff 0 - MvPolynomial.eval 0 G) ε := by
  have hev0 : MvPolynomial.eval 0 G = G.coeff 0 := by rw [MvPolynomial.eval_zero]; rfl
  rw [hev0, specPolyX_coeff]
  have hterm : ∀ m : Fin 2 →₀ ℕ, m ≠ 0 →
      HasValGe v (if m 1 = 0 then G.coeff m * x ^ (m 0) else 0) ε := by
    intro m hm0
    split_ifs with h1
    · have hpos : 1 ≤ m 0 := by
        by_contra hlt; exact hm0 ((fin2_finsupp_eq_zero_iff m).mpr ⟨by omega, h1⟩)
      have hp := CoupledAS.hasValGe_pow v hx (m 0)
      have hle : ε ≤ ((m 0 : ℕ) : ℝ) * ε := by
        have hm0' : (1 : ℝ) ≤ ((m 0 : ℕ) : ℝ) := by exact_mod_cast hpos
        nlinarith
      have hmul := CoupledAS.hasValGe_mul v (hG_int m) hp; rw [zero_add] at hmul
      rcases hmul with h0 | hval
      · exact Or.inl h0
      · exact Or.inr (le_trans hle hval)
    · exact Or.inl rfl
  by_cases hmem : (0 : Fin 2 →₀ ℕ) ∈ G.support
  · rw [← Finset.add_sum_erase G.support _ hmem]
    simp only [Finsupp.coe_zero, Pi.zero_apply, ↓reduceIte, pow_zero, mul_one, add_sub_cancel_left]
    apply hasValGe_sum; intro m hm; exact hterm m (Finset.mem_erase.mp hm).1
  · have hG0 : G.coeff 0 = 0 := MvPolynomial.notMem_support_iff.mp hmem
    rw [hG0, sub_zero]; apply hasValGe_sum; intro m hm; exact hterm m (fun heq => hmem (heq ▸ hm))

private lemma specPolyX_coeff_one_sub_u0_gt {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (G : MvPolynomial (Fin 2) L) (hG_int : ∀ m, HasValGe v (G.coeff m) 0)
    {x : L} (hx : HasValGt v x 0) :
    HasValGt v ((specPolyX G x).coeff 1 - G.coeff (Finsupp.single 1 1)) 0 := by
  rw [specPolyX_coeff]
  have hterm : ∀ m : Fin 2 →₀ ℕ, m ≠ Finsupp.single 1 1 →
      HasValGt v (if m 1 = 1 then G.coeff m * x ^ (m 0) else 0) 0 := by
    intro m hm1
    split_ifs with h1
    · have hpos : 1 ≤ m 0 := by
        by_contra hlt; exact hm1 ((fin2_finsupp_eq_single1_iff m).mpr ⟨by omega, h1⟩)
      have hp := hasValGt_pow v hx hpos; rw [mul_zero] at hp
      have hmul := hasValGt_mul_of_ge_gt v (hG_int m) hp; rwa [zero_add] at hmul
    · exact Or.inl rfl
  by_cases hmem : Finsupp.single (1 : Fin 2) 1 ∈ G.support
  · rw [← Finset.add_sum_erase G.support _ hmem]
    simp only [Finsupp.single_eq_same, ↓reduceIte,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), pow_zero, mul_one,
      add_sub_cancel_left]
    apply hasValGt_sum; intro m hm; exact hterm m (Finset.mem_erase.mp hm).1
  · have hu : G.coeff (Finsupp.single 1 1) = 0 := MvPolynomial.notMem_support_iff.mp hmem
    rw [hu, sub_zero]; apply hasValGt_sum; intro m hm; exact hterm m (fun heq => hmem (heq ▸ hm))

private lemma specPolyX_coeff_one_sub_u0_ge {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (G : MvPolynomial (Fin 2) L) (hG_int : ∀ m, HasValGe v (G.coeff m) 0)
    {x : L} {ε : ℝ} (hε : 0 < ε) (hx : HasValGe v x ε) :
    HasValGe v ((specPolyX G x).coeff 1 - G.coeff (Finsupp.single 1 1)) ε := by
  rw [specPolyX_coeff]
  have hterm : ∀ m : Fin 2 →₀ ℕ, m ≠ Finsupp.single 1 1 →
      HasValGe v (if m 1 = 1 then G.coeff m * x ^ (m 0) else 0) ε := by
    intro m hm1
    split_ifs with h1
    · have hpos : 1 ≤ m 0 := by
        by_contra hlt; exact hm1 ((fin2_finsupp_eq_single1_iff m).mpr ⟨by omega, h1⟩)
      have hp := CoupledAS.hasValGe_pow v hx (m 0)
      have hle : ε ≤ ((m 0 : ℕ) : ℝ) * ε := by
        have hm0' : (1 : ℝ) ≤ ((m 0 : ℕ) : ℝ) := by exact_mod_cast hpos
        nlinarith
      have hmul := CoupledAS.hasValGe_mul v (hG_int m) hp; rw [zero_add] at hmul
      rcases hmul with h0 | hval
      · exact Or.inl h0
      · exact Or.inr (le_trans hle hval)
    · exact Or.inl rfl
  by_cases hmem : Finsupp.single (1 : Fin 2) 1 ∈ G.support
  · rw [← Finset.add_sum_erase G.support _ hmem]
    simp only [Finsupp.single_eq_same, ↓reduceIte,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), pow_zero, mul_one,
      add_sub_cancel_left]
    apply hasValGe_sum; intro m hm; exact hterm m (Finset.mem_erase.mp hm).1
  · have hu : G.coeff (Finsupp.single 1 1) = 0 := MvPolynomial.notMem_support_iff.mp hmem
    rw [hu, sub_zero]; apply hasValGe_sum; intro m hm; exact hterm m (fun heq => hmem (heq ▸ hm))

private noncomputable def specPolyXDelta {L : Type*} [CommRing L]
    (G : MvPolynomial (Fin 2) L) (x y₁ y₂ : L) : L :=
  let P := specPolyX G x
  (P.coeff 1 - G.coeff (Finsupp.single 1 1)) +
    ∑ k ∈ P.support.filter (fun k => 2 ≤ k),
      P.coeff k * ∑ j ∈ Finset.range k, y₁ ^ j * y₂ ^ (k - 1 - j)

private lemma specPolyX_eval_sub_eq {L : Type*} [CommRing L]
    (G : MvPolynomial (Fin 2) L) (x y₁ y₂ : L) :
    MvPolynomial.eval ![x, y₁] G - MvPolynomial.eval ![x, y₂] G =
      (y₁ - y₂) * (G.coeff (Finsupp.single 1 1) + specPolyXDelta G x y₁ y₂) := by
  classical
  rw [← specPolyX_eval, ← specPolyX_eval]
  set P := specPolyX G x
  have hsum : P.eval y₁ - P.eval y₂ = ∑ k ∈ P.support, P.coeff k * (y₁ ^ k - y₂ ^ k) := by
    rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsum]
  have hsplit : ∑ k ∈ P.support, P.coeff k * (y₁ ^ k - y₂ ^ k) =
      P.coeff 1 * (y₁ - y₂) +
      ∑ k ∈ P.support.filter (fun k => 2 ≤ k), P.coeff k * (y₁ ^ k - y₂ ^ k) := by
    have hpart := (Finset.sum_filter_add_sum_filter_not P.support (fun k => 2 ≤ k)
      (fun k => P.coeff k * (y₁ ^ k - y₂ ^ k))).symm
    rw [hpart, add_comm]; congr 1
    by_cases h1 : 1 ∈ P.support
    · have h1f : 1 ∈ P.support.filter (fun k => ¬ 2 ≤ k) := Finset.mem_filter.mpr ⟨h1, by omega⟩
      rw [Finset.sum_eq_single 1]
      · simp
      · intro k hk hk1
        have hklt : k < 2 := Nat.lt_of_not_ge (Finset.mem_filter.mp hk).2
        have hk0 : k = 0 := by omega
        subst hk0; simp
      · intro h; exact absurd h1f h
    · have hc1 : P.coeff 1 = 0 := Polynomial.notMem_support_iff.mp h1
      rw [hc1, zero_mul]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hklt : k < 2 := Nat.lt_of_not_ge (Finset.mem_filter.mp hk).2
      have hk0 : k = 0 := by
        by_contra hne; have : k = 1 := by omega
        exact h1 (this ▸ (Finset.mem_filter.mp hk).1)
      subst hk0; simp
  rw [hsplit]
  have hgeom : ∀ k ∈ P.support.filter (fun k => 2 ≤ k),
      P.coeff k * (y₁ ^ k - y₂ ^ k) =
        (y₁ - y₂) * (P.coeff k * ∑ j ∈ Finset.range k, y₁ ^ j * y₂ ^ (k - 1 - j)) := by
    intro k _; have hsub := geom_sum₂_mul y₁ y₂ k; rw [← hsub]; ring
  rw [Finset.sum_congr rfl hgeom, ← Finset.mul_sum]
  dsimp only [specPolyXDelta]; ring

private lemma specPolyXDelta_gt {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (G : MvPolynomial (Fin 2) L) (hG_int : ∀ m, HasValGe v (G.coeff m) 0)
    {x y₁ y₂ : L} (hx : HasValGt v x 0) (hy₁ : HasValGt v y₁ 0) (hy₂ : HasValGt v y₂ 0) :
    HasValGt v (specPolyXDelta G x y₁ y₂) 0 := by
  dsimp only [specPolyXDelta]
  apply hasValGt_add v (specPolyX_coeff_one_sub_u0_gt v G hG_int hx)
  apply hasValGt_sum; intro k hk
  have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
  have hcoeff : HasValGe v ((specPolyX G x).coeff k) 0 :=
    specPolyX_coeff_int v G hG_int (hasValGt_imp_hasValGe v hx) k
  have hinner : HasValGt v (∑ j ∈ Finset.range k, y₁ ^ j * y₂ ^ (k - 1 - j)) 0 := by
    apply hasValGt_sum; intro j hj; rw [Finset.mem_range] at hj
    by_cases hj0 : 1 ≤ j
    · have hp1 := hasValGt_pow v hy₁ hj0; rw [mul_zero] at hp1
      have hp2 := CoupledAS.hasValGe_pow v (hasValGt_imp_hasValGe v hy₂) (k - 1 - j); rw [mul_zero] at hp2
      have hm := hasValGt_mul_of_gt_ge v hp1 hp2; rwa [add_zero] at hm
    · have hpos2 : 1 ≤ k - 1 - j := by omega
      have hp1 := CoupledAS.hasValGe_pow v (hasValGt_imp_hasValGe v hy₁) j; rw [mul_zero] at hp1
      have hp2 := hasValGt_pow v hy₂ hpos2; rw [mul_zero] at hp2
      have hm := hasValGt_mul_of_ge_gt v hp1 hp2; rwa [zero_add] at hm
  have hm := hasValGt_mul_of_ge_gt v hcoeff hinner; rwa [zero_add] at hm

private lemma specPolyXDelta_ge {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (G : MvPolynomial (Fin 2) L) (hG_int : ∀ m, HasValGe v (G.coeff m) 0)
    {x y₁ y₂ : L} {ε : ℝ} (hε : 0 < ε)
    (hx : HasValGe v x ε) (hy₁ : HasValGe v y₁ ε) (hy₂ : HasValGe v y₂ ε) :
    HasValGe v (specPolyXDelta G x y₁ y₂) ε := by
  have hx0 : HasValGe v x 0 := by
    rcases hx with h0 | hval
    · exact Or.inl h0
    · exact Or.inr (le_trans hε.le hval)
  dsimp only [specPolyXDelta]
  apply CoupledAS.hasValGe_add v (specPolyX_coeff_one_sub_u0_ge v G hG_int hε hx)
  apply hasValGe_sum; intro k hk
  have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
  have hcoeff : HasValGe v ((specPolyX G x).coeff k) 0 := specPolyX_coeff_int v G hG_int hx0 k
  have hinner : HasValGe v (∑ j ∈ Finset.range k, y₁ ^ j * y₂ ^ (k - 1 - j)) ε := by
    apply hasValGe_sum; intro j hj; rw [Finset.mem_range] at hj
    have hp1 := CoupledAS.hasValGe_pow v hy₁ j
    have hp2 := CoupledAS.hasValGe_pow v hy₂ (k - 1 - j)
    have hm := CoupledAS.hasValGe_mul v hp1 hp2
    have hge : ε ≤ (j : ℝ) * ε + ((k - 1 - j : ℕ) : ℝ) * ε := by
      have hsum_nat : 1 ≤ j + (k - 1 - j) := by omega
      have hsum_r : (1 : ℝ) ≤ (j : ℝ) + ((k - 1 - j : ℕ) : ℝ) := by exact_mod_cast hsum_nat
      nlinarith
    rcases hm with h0 | hval
    · exact Or.inl h0
    · exact Or.inr (le_trans hge hval)
  have hm := CoupledAS.hasValGe_mul v hcoeff hinner; rwa [zero_add] at hm

/-- Existence & uniqueness of Hensel-smooth root `y ∈ 𝔪_L` solving `G(x, y) = z` for `x, z ∈ 𝔪_L`. -/
theorem hensel_smooth_exists_unique
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (hHenselVal : IsHenselianVal v)
    (G : MvPolynomial (Fin 2) L)
    (hG_int : ∀ m, HasValGe v (G.coeff m) 0)
    (hG_00 : HasValGt v (MvPolynomial.eval 0 G) 0)
    (hu₀ : G.coeff (Finsupp.single 1 1) ≠ 0 ∧ addVal v (G.coeff (Finsupp.single 1 1)) = 0)
    (x z : L) (hx : HasValGt v x 0) (hz : HasValGt v z 0) :
    ∃! y : L, HasValGt v y 0 ∧ MvPolynomial.eval ![x, y] G = z := by
  set u₀ : L := G.coeff (Finsupp.single 1 1)
  have hu₀_inv_ge : HasValGe v u₀⁻¹ 0 :=
    Or.inr (by rw [CoupledAS.addVal_inv v hu₀.1, hu₀.2, neg_zero])
  let P : Polynomial L := specPolyX G x
  let H : Polynomial L := Polynomial.C u₀⁻¹ * (P - Polynomial.C z)
  have hH_int : ∀ k : ℕ, HasValGe v (H.coeff k) 0 := fun k => by
    dsimp only [H]; rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_C]
    have hP_int : HasValGe v (P.coeff k) 0 := specPolyX_coeff_int v G hG_int (hasValGt_imp_hasValGe v hx) k
    have hCz_int : HasValGe v (if k = 0 then z else 0) 0 := by
      split_ifs
      · exact hasValGt_imp_hasValGe v hz
      · exact Or.inl rfl
    have hm := CoupledAS.hasValGe_mul v hu₀_inv_ge (CoupledAS.hasValGe_sub v hP_int hCz_int)
    rwa [zero_add] at hm
  have hH_eval0 : HasValGt v (H.eval 0) 0 := by
    dsimp only [H]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_C,
      ← Polynomial.coeff_zero_eq_eval_zero]
    have hsub_gt : HasValGt v (P.coeff 0 - z) 0 := by
      have hrew : P.coeff 0 - z = (P.coeff 0 - MvPolynomial.eval 0 G) + (MvPolynomial.eval 0 G - z) := by ring
      rw [hrew]
      exact hasValGt_add v (specPolyX_coeff_zero_sub_eval0_gt v G hG_int hx) (hasValGt_sub v hG_00 hz)
    have hm := hasValGt_mul_of_ge_gt v hu₀_inv_ge hsub_gt; rwa [zero_add] at hm
  have hH_deriv0 : HasValGt v ((Polynomial.derivative H).eval 0 - 1) 0 := by
    have hder : (Polynomial.derivative H).eval 0 = H.coeff 1 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp
    rw [hder]; dsimp only [H]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_C]
    simp only [one_ne_zero, ↓reduceIte, sub_zero]
    have hrew : u₀⁻¹ * P.coeff 1 - 1 = u₀⁻¹ * (P.coeff 1 - u₀) := by rw [mul_sub, inv_mul_cancel₀ hu₀.1]
    rw [hrew]
    have hm := hasValGt_mul_of_ge_gt v hu₀_inv_ge (specPolyX_coeff_one_sub_u0_gt v G hG_int hx)
    rwa [zero_add] at hm
  obtain ⟨y, hy_gt, hy_H⟩ := hHenselVal H hH_int hH_eval0 hH_deriv0
  have hy_G : MvPolynomial.eval ![x, y] G = z := by
    dsimp only [H] at hy_H
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_C, specPolyX_eval] at hy_H
    exact sub_eq_zero.mp ((mul_eq_zero.mp hy_H).resolve_left (inv_ne_zero hu₀.1))
  refine ⟨y, ⟨hy_gt, hy_G⟩, ?_⟩
  rintro y' ⟨hy'_gt, hy'_G⟩
  have hdiff : (y' - y) * (u₀ + specPolyXDelta G x y' y) = 0 := by
    rw [← specPolyX_eval_sub_eq G x y' y, hy'_G, hy_G, sub_self]
  have hunit_ne : u₀ + specPolyXDelta G x y' y ≠ 0 := by
    have hΔ := specPolyXDelta_gt v G hG_int hx hy'_gt hy_gt
    exact (addVal_add_eq_of_hasValGt v hu₀.1 (y := specPolyXDelta G x y' y) (by rwa [hu₀.2])).1
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hunit_ne)

/-- Valuation lower bound on the Hensel-smooth root `y`. -/
theorem hensel_smooth_root_val_ge
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (G : MvPolynomial (Fin 2) L)
    (hG_int : ∀ m, HasValGe v (G.coeff m) 0)
    (hu₀ : G.coeff (Finsupp.single 1 1) ≠ 0 ∧ addVal v (G.coeff (Finsupp.single 1 1)) = 0)
    {x y : L} {ε : ℝ} (hε : 0 < ε) (hy_gt0 : HasValGt v y 0)
    (hx : HasValGe v x ε) (h00 : HasValGe v (MvPolynomial.eval 0 G) ε)
    (hz : HasValGe v (MvPolynomial.eval ![x, y] G) ε) :
    HasValGe v y ε := by
  set u₀ : L := G.coeff (Finsupp.single 1 1)
  have hx_gt0 : HasValGt v x 0 := by
    rcases hx with h0 | hval
    · exact Or.inl h0
    · exact Or.inr (lt_of_lt_of_le hε hval)
  have hΔ_gt : HasValGt v (specPolyXDelta G x y 0) 0 :=
    specPolyXDelta_gt v G hG_int hx_gt0 hy_gt0 (Or.inl rfl)
  have ⟨hunit_ne, hunit_val⟩ :=
    addVal_add_eq_of_hasValGt v hu₀.1 (y := specPolyXDelta G x y 0) (by rwa [hu₀.2])
  rw [hu₀.2] at hunit_val
  have hGx0_ge : HasValGe v (MvPolynomial.eval ![x, 0] G) ε := by
    rw [← specPolyX_eval, ← Polynomial.coeff_zero_eq_eval_zero]
    have hrew : (specPolyX G x).coeff 0 =
        ((specPolyX G x).coeff 0 - MvPolynomial.eval 0 G) + MvPolynomial.eval 0 G := by ring
    rw [hrew]
    exact CoupledAS.hasValGe_add v (specPolyX_coeff_zero_sub_eval0_ge v G hG_int hε hx) h00
  have hdiff_ge : HasValGe v (MvPolynomial.eval ![x, y] G - MvPolynomial.eval ![x, 0] G) ε :=
    CoupledAS.hasValGe_sub v hz hGx0_ge
  have hfact := specPolyX_eval_sub_eq G x y 0
  rw [sub_zero] at hfact
  have hy_eq : y = (MvPolynomial.eval ![x, y] G - MvPolynomial.eval ![x, 0] G) *
      (u₀ + specPolyXDelta G x y 0)⁻¹ := by
    rw [hfact, mul_assoc, mul_inv_cancel₀ hunit_ne, mul_one]
  rw [hy_eq]
  have hinv_ge : HasValGe v (u₀ + specPolyXDelta G x y 0)⁻¹ 0 :=
    Or.inr (by rw [CoupledAS.addVal_inv v hunit_ne, hunit_val, neg_zero])
  have hm := CoupledAS.hasValGe_mul v hdiff_ge hinv_ge; rwa [add_zero] at hm

/-- Simplified Newton contraction: `addVal v (Y_M(x, G(x, y)) - y) ≥ (M + 1) * ε`. -/
theorem hensel_smooth_newton_contraction
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (G : MvPolynomial (Fin 2) L)
    (hG_int : ∀ m, HasValGe v (G.coeff m) 0)
    (hu₀ : G.coeff (Finsupp.single 1 1) ≠ 0 ∧ addVal v (G.coeff (Finsupp.single 1 1)) = 0)
    {x y : L} {ε : ℝ} (hε : 0 < ε)
    (hx : HasValGe v x ε) (hy : HasValGe v y ε)
    (M : ℕ) :
    HasValGe v (MvPolynomial.eval ![x, MvPolynomial.eval ![x, y] G]
      (smoothNewtonPoly G (G.coeff (Finsupp.single 1 1)) M) - y) (((M + 1 : ℕ) : ℝ) * ε) := by
  set u₀ : L := G.coeff (Finsupp.single 1 1)
  set z : L := MvPolynomial.eval ![x, y] G
  have hu₀_inv_ge : HasValGe v (-u₀⁻¹) 0 :=
    CoupledAS.hasValGe_neg v (Or.inr (by rw [CoupledAS.addVal_inv v hu₀.1, hu₀.2, neg_zero]))
  induction M with
  | zero =>
    simp only [smoothNewtonPoly, map_zero, zero_sub, Nat.zero_add, Nat.cast_one, one_mul]
    exact CoupledAS.hasValGe_neg v hy
  | succ M ih =>
    set yM : L := MvPolynomial.eval ![x, z] (smoothNewtonPoly G u₀ M)
    have hyM_sub_ge_ε : HasValGe v (yM - y) ε := by
      have hle : ε ≤ ((M + 1 : ℕ) : ℝ) * ε := by
        have h1 : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M
        nlinarith
      rcases ih with h0 | hval
      · exact Or.inl h0
      · exact Or.inr (le_trans hle hval)
    have hyM_ge : HasValGe v yM ε := by
      have hrew : yM = (yM - y) + y := by ring
      rw [hrew]; exact CoupledAS.hasValGe_add v hyM_sub_ge_ε hy
    have hΔ_ge : HasValGe v (specPolyXDelta G x yM y) ε :=
      specPolyXDelta_ge v G hG_int hε hx hyM_ge hy
    have hstep_eval : MvPolynomial.eval ![x, z] (smoothNewtonPoly G u₀ (M + 1)) =
        yM - u₀⁻¹ * (MvPolynomial.eval ![x, yM] G - z) := by
      simp only [smoothNewtonPoly, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      congr 2; congr 1
      change MvPolynomial.eval₂Hom (RingHom.id L) ![x, z]
          (MvPolynomial.bind₁ ![MvPolynomial.X 0, smoothNewtonPoly G u₀ M] G) = _
      rw [MvPolynomial.eval₂Hom_bind₁]
      have hfn : (fun i : Fin 2 =>
          MvPolynomial.eval₂Hom (RingHom.id L) ![x, z]
            (![MvPolynomial.X 0, smoothNewtonPoly G u₀ M] i)) = ![x, yM] := by
        funext i; fin_cases i
        · simp
        · rfl
      rw [hfn]; rfl
    have hdiff_eq : MvPolynomial.eval ![x, z] (smoothNewtonPoly G u₀ (M + 1)) - y =
        (-u₀⁻¹) * ((yM - y) * specPolyXDelta G x yM y) := by
      rw [hstep_eval]
      have hfact : MvPolynomial.eval ![x, yM] G - z = (yM - y) * (u₀ + specPolyXDelta G x yM y) :=
        specPolyX_eval_sub_eq G x yM y
      rw [hfact]
      have hinv : u₀⁻¹ * u₀ = 1 := inv_mul_cancel₀ hu₀.1
      linear_combination -(yM - y) * hinv
    rw [hdiff_eq]
    have hm1 := CoupledAS.hasValGe_mul v ih hΔ_ge
    have hm2 := CoupledAS.hasValGe_mul v hu₀_inv_ge hm1
    have hbound : 0 + (((M + 1 : ℕ) : ℝ) * ε + ε) = ((M + 1 + 1 : ℕ) : ℝ) * ε := by push_cast; ring
    rwa [hbound] at hm2

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p]

private lemma mvPoly2_eval_integral_gt {G : MvPolynomial (Fin 2) L}
    (hG_int : ∀ m, HasValGe v (G.coeff m) 0) (hG_00 : HasValGt v (MvPolynomial.eval 0 G) 0)
    {x y : L} (hx : HasValGt v x 0) (hy : HasValGt v y 0) :
    HasValGt v (MvPolynomial.eval ![x, y] G) 0 := by
  have hsub := specPolyX_eval_sub_eq G x y 0
  rw [sub_zero] at hsub
  have hev_eq : MvPolynomial.eval ![x, y] G =
      MvPolynomial.eval ![x, 0] G + y * (G.coeff (Finsupp.single 1 1) + specPolyXDelta G x y 0) := by
    linear_combination hsub
  rw [hev_eq]
  apply hasValGt_add v
  · rw [← specPolyX_eval, ← Polynomial.coeff_zero_eq_eval_zero]
    have hrew : (specPolyX G x).coeff 0 =
        ((specPolyX G x).coeff 0 - MvPolynomial.eval 0 G) + MvPolynomial.eval 0 G := by ring
    rw [hrew]; exact hasValGt_add v (specPolyX_coeff_zero_sub_eval0_gt v G hG_int hx) hG_00
  · have hge : HasValGe v (G.coeff (Finsupp.single 1 1) + specPolyXDelta G x y 0) 0 :=
      CoupledAS.hasValGe_add v (hG_int _) (hasValGt_imp_hasValGe v (specPolyXDelta_gt v G hG_int hx hy (Or.inl rfl)))
    have hm := hasValGt_mul_of_gt_ge v hy hge; rwa [add_zero] at hm

private lemma mvPoly2_eval_ge_of_bound (P : MvPolynomial (Fin 2) L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x y : L}, HasValGe v x 0 → HasValGe v y 0 →
      HasValGe v (MvPolynomial.eval ![x, y] P) (-C) := by
  classical
  let S : Finset ℝ := insert 0 (P.support.image fun m => |addVal v (P.coeff m)|)
  let C : ℝ := S.max' ⟨0, Finset.mem_insert_self 0 _⟩
  refine ⟨C, Finset.le_max' S 0 (Finset.mem_insert_self 0 _), fun {x y} hx hy => ?_⟩
  rw [MvPolynomial.eval_eq']
  apply hasValGe_sum; intro m hm
  have hc_ge : HasValGe v (P.coeff m) (-C) := by
    have hne : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have hle : |addVal v (P.coeff m)| ≤ C :=
      Finset.le_max' S _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨m, hm, rfl⟩))
    right; linarith [neg_abs_le (addVal v (P.coeff m))]
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hpx : HasValGe v (x ^ m 0) 0 := by simpa using CoupledAS.hasValGe_pow v hx (m 0)
  have hpy : HasValGe v (y ^ m 1) 0 := by simpa using CoupledAS.hasValGe_pow v hy (m 1)
  have hxy := CoupledAS.hasValGe_mul v hpx hpy; rw [add_zero] at hxy
  have htot := CoupledAS.hasValGe_mul v hc_ge hxy; rwa [add_zero] at htot

private lemma mvPoly2_eval_y_diff_ge (P : MvPolynomial (Fin 2) L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x y₁ y₂ : L} {δ : ℝ}, HasValGe v x 0 → HasValGe v y₁ 0 → HasValGe v y₂ 0 →
      HasValGe v (y₁ - y₂) δ →
      HasValGe v (MvPolynomial.eval ![x, y₁] P - MvPolynomial.eval ![x, y₂] P) (δ - C) := by
  classical
  let S : Finset ℝ := insert 0 (P.support.image fun m => |addVal v (P.coeff m)|)
  let C : ℝ := S.max' ⟨0, Finset.mem_insert_self 0 _⟩
  refine ⟨C, Finset.le_max' S 0 (Finset.mem_insert_self 0 _), fun {x y₁ y₂ δ} hx hy₁ hy₂ hdiff => ?_⟩
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', ← Finset.sum_sub_distrib]
  apply hasValGe_sum; intro m hm
  have hc_ge : HasValGe v (P.coeff m) (-C) := by
    have hle : |addVal v (P.coeff m)| ≤ C :=
      Finset.le_max' S _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨m, hm, rfl⟩))
    right; linarith [neg_abs_le (addVal v (P.coeff m))]
  rw [Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hrew : P.coeff m * (x ^ m 0 * y₁ ^ m 1) - P.coeff m * (x ^ m 0 * y₂ ^ m 1) =
      (P.coeff m * x ^ m 0) * (y₁ ^ m 1 - y₂ ^ m 1) := by ring
  rw [hrew]
  have hpow : ∀ d : ℕ, HasValGe v (y₁ ^ d - y₂ ^ d) δ := by
    intro d; induction d with
    | zero => simp [hasValGe_zero]
    | succ d ihd =>
      have hrew2 : y₁ ^ (d + 1) - y₂ ^ (d + 1) = (y₁ - y₂) * y₁ ^ d + y₂ * (y₁ ^ d - y₂ ^ d) := by ring
      rw [hrew2]
      apply CoupledAS.hasValGe_add v
      · have hm1 := CoupledAS.hasValGe_mul v hdiff (by simpa using CoupledAS.hasValGe_pow v hy₁ d)
        rwa [add_zero] at hm1
      · have hm2 := CoupledAS.hasValGe_mul v hy₂ ihd; rwa [zero_add] at hm2
  have hpx : HasValGe v (x ^ m 0) 0 := by simpa using CoupledAS.hasValGe_pow v hx (m 0)
  have hcx := CoupledAS.hasValGe_mul v hc_ge hpx; rw [add_zero] at hcx
  have htot := CoupledAS.hasValGe_mul v hcx (hpow (m 1))
  have hbd : -C + δ = δ - C := by ring
  rwa [hbd] at htot

/-- **THEOREM 3B (Universal Hensel-Transversal Smooth Curve Ball $W_n$ Theorem on `(𝔪_L \ {0}) × 𝔪_L`, ALL `n ≥ 1`!):**
For ANY integral `G ∈ 𝒪_L[X, Y]` with `G(0, 0) ∈ 𝔪_L` and `∂_Y G(0, 0) = G.coeff (single 1 1) ∈ 𝒪_Lˣ`,
and ANY rational Witt tuple `W : Fin m → Wn p n (Localization.Away (X 0 * G))` (allowing poles along
BOTH `X = 0` AND the smooth curve `G(X, Y) = 0`!):
under `PerfectRing L p`, `IsHenselianVal v`, `hHensel`, `hNontriv`, `hFinRes`, the joint $W_n$-image
of `W` on `{(x, y) ∈ (𝔪_L \ {0}) × 𝔪_L | G(x, y) ≠ 0}` is a **FINITE UNION OF AFFINE `ℤ/p^nℤ`-COSETS**! -/
theorem rat2_hensel_smooth_nz_ball_finite_union_cosets_Wn [PerfectRing L p]
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {n m : ℕ} (hn : 1 ≤ n)
    (G : MvPolynomial (Fin 2) L)
    (hG_int : ∀ m, HasValGe v (G.coeff m) 0)
    (hG_00 : HasValGt v (MvPolynomial.eval 0 G) 0)
    (hu₀ : G.coeff (Finsupp.single 1 1) ≠ 0 ∧ addVal v (G.coeff (Finsupp.single 1 1)) = 0)
    (W : Fin m → Wn p n (Localization.Away (MvPolynomial.X 0 * G))) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (hx_ne : x ≠ 0) (_ : HasValGt v x 0) (_ : HasValGt v y 0)
        (hG_ne : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin m, WnEq p n
          (mvPolyLocWnEval p (W i)
            (show MvPolynomial.eval ![x, y] (MvPolynomial.X 0 * G) ≠ 0 by
              rw [map_mul, MvPolynomial.eval_X]; exact mul_ne_zero hx_ne hG_ne)) (ξ i) := by
  classical
  set u₀ : L := G.coeff (Finsupp.single 1 1)
  let D_xz : Set (Fin 2 → L) := {q : Fin 2 → L | q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ HasValGt v (q 0) 0 ∧ HasValGt v (q 1) 0}
  have hD_nz : ∀ q ∈ D_xz, ∀ j : Fin 2, q j ≠ 0 := fun q hq j => by
    fin_cases j
    · exact hq.1
    · exact hq.2.1
  have hD_valInv : ∀ q₀ ∈ D_xz, ∀ q : Fin 2 → L,
      (∀ j : Fin 2, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D_xz := by
    intro q₀ hq₀ q hball
    have hq_info : ∀ j : Fin 2, q j ≠ 0 ∧ addVal v (q j) = addVal v (q₀ j) := fun j => by
      have hrew : q j = q₀ j + (q j - q₀ j) := by ring
      rw [hrew]; exact addVal_add_eq_of_hasValGt v (hD_nz q₀ hq₀ j) (hball j)
    refine ⟨(hq_info 0).1, (hq_info 1).1, ?_, ?_⟩
    · right; rw [(hq_info 0).2]; exact hq₀.2.2.1.resolve_left hq₀.1
    · right; rw [(hq_info 1).2]; exact hq₀.2.2.2.resolve_left hq₀.2.1
  -- Unique Hensel root `yOf q hq` for every `q = ![x, z] ∈ D_xz`!
  have hy_ex : ∀ (q : Fin 2 → L) (hq : q ∈ D_xz),
      ∃ y : L, HasValGt v y 0 ∧ MvPolynomial.eval ![q 0, y] G = q 1 := fun q hq =>
    (hensel_smooth_exists_unique v hHenselVal G hG_int hG_00 hu₀ (q 0) (q 1) hq.2.2.1 hq.2.2.2).exists
  let yOf : (q : Fin 2 → L) → q ∈ D_xz → L := fun q hq => (hy_ex q hq).choose
  have hyOf_gt : ∀ q (hq : q ∈ D_xz), HasValGt v (yOf q hq) 0 := fun q hq => (hy_ex q hq).choose_spec.1
  have hyOf_eq : ∀ q (hq : q ∈ D_xz), MvPolynomial.eval ![q 0, yOf q hq] G = q 1 := fun q hq =>
    (hy_ex q hq).choose_spec.2
  have hXG_ne : ∀ q (hq : q ∈ D_xz), MvPolynomial.eval ![q 0, yOf q hq] (MvPolynomial.X 0 * G) ≠ 0 := fun q hq => by
    rw [map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero, hyOf_eq q hq]
    exact mul_ne_zero hq.1 hq.2.1
  -- Extract numerators & exponents for `(W i).coeff j`!
  have hsurj : ∀ ij : Fin m × Fin n, ∃ (f : MvPolynomial (Fin 2) L) (d : ℕ),
      (W ij.1).coeff ij.2 = IsLocalization.mk' (Localization.Away (MvPolynomial.X 0 * G)) f
        (⟨(MvPolynomial.X 0 * G) ^ d, d, rfl⟩ : Submonoid.powers (MvPolynomial.X 0 * G)) := fun ij => by
    obtain ⟨⟨f, ⟨_, d, rfl⟩⟩, hfeq⟩ := IsLocalization.surj (Submonoid.powers (MvPolynomial.X 0 * G)) ((W ij.1).coeff ij.2)
    refine ⟨f, d, ?_⟩
    exact (IsLocalization.mk'_eq_iff_eq_mul.mpr hfeq.symm).symm
  choose f_num d_exp hf_mk using hsurj
  -- Define approximating Laurent Witt tuple `L_of M` using `smoothNewtonPoly G u₀ M`!
  let L_of : ℕ → Fin m → Wn p n (MvLaurent 2 L) := fun M i =>
    TruncatedWittVector.mk p fun j =>
      mvPolyToLaurent (MvPolynomial.bind₁ ![MvPolynomial.X 0, smoothNewtonPoly G u₀ M] (f_num (i, j))) *
      AddMonoidAlgebra.single (fun _ : Fin 2 => -(d_exp (i, j) : ℤ)) (1 : L)
  let F_map : (q : Fin 2 → L) → q ∈ D_xz → Fin m → Wn p n L := fun q hq i =>
    mvPolyLocWnEval p (W i) (hXG_ne q hq)
  -- Uniform Newton approximation threshold on EVERY open polydisk `B°(q₀, addVal v q₀)`!
  have hex_thresh : ∀ (q₀ : Fin 2 → L) (hq₀ : q₀ ∈ D_xz),
      ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M →
        ∀ (q : Fin 2 → L) (hq_ball : ∀ j : Fin 2, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) (i : Fin m),
          WnEq p n (F_map q (hD_valInv q₀ hq₀ q hq_ball) i)
                   (mvLaurentWnEval p (L_of M i) (hD_nz q (hD_valInv q₀ hq₀ q hq_ball))) := by
    intro q₀ hq₀
    -- Positive uniform radius `ε₀` for `x, z, G(0, 0)` on `B°(q₀, addVal v q₀)`!
    let v00 : ℝ := if MvPolynomial.eval 0 G = 0 then 1 else addVal v (MvPolynomial.eval 0 G)
    have hv00_pos : 0 < v00 := by
      dsimp only [v00]; split_ifs with h0
      · exact zero_lt_one
      · exact hG_00.resolve_left h0
    let ε₀ : ℝ := min (addVal v (q₀ 0)) (min (addVal v (q₀ 1)) v00)
    have hε₀_pos : 0 < ε₀ := lt_min (hq₀.2.2.1.resolve_left hq₀.1) (lt_min (hq₀.2.2.2.resolve_left hq₀.2.1) hv00_pos)
    have h00_ge : HasValGe v (MvPolynomial.eval 0 G) ε₀ := by
      by_cases h0 : MvPolynomial.eval 0 G = 0
      · exact Or.inl h0
      · right; have hle : ε₀ ≤ v00 := le_trans (min_le_right _ _) (min_le_right _ _)
        dsimp only [v00] at hle; simp only [h0, ↓reduceIte] at hle; exact hle
    -- Uniform polynomial evaluation & Lipschitz bounds for `f_num (i, j)`!
    choose Cf_ev hCf_ev_nn hCf_ev using fun ij : Fin m × Fin n => mvPoly2_eval_ge_of_bound v (f_num ij)
    choose Cf_lip hCf_lip_nn hCf_lip using fun ij : Fin m × Fin n => mvPoly2_eval_y_diff_ge v (f_num ij)
    let S_B : Finset ℝ := insert 0 (Finset.univ.image fun ij : Fin m × Fin n =>
      Cf_ev ij + (d_exp ij : ℝ) * (addVal v (q₀ 0) + addVal v (q₀ 1)))
    let B_val : ℝ := S_B.max' ⟨0, Finset.mem_insert_self 0 _⟩
    have hB_nn : 0 ≤ B_val := Finset.le_max' S_B 0 (Finset.mem_insert_self 0 _)
    obtain ⟨M_wn, hMwn_nn, hMwn_spec⟩ := exists_wn_sub_val_lt_one_bound v p n B_val hB_nn
    let S_C : Finset ℝ := insert 0 (Finset.univ.image fun ij : Fin m × Fin n =>
      Cf_lip ij + (d_exp ij : ℝ) * (addVal v (q₀ 0) + addVal v (q₀ 1)))
    let C_lip : ℝ := S_C.max' ⟨0, Finset.mem_insert_self 0 _⟩
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((M_wn + C_lip) / ε₀)
    refine ⟨max 1 M₀, le_max_left _ _, fun M hM q hq_ball i => ?_⟩
    have hqD : q ∈ D_xz := hD_valInv q₀ hq₀ q hq_ball
    have hq_nz : ∀ j : Fin 2, q j ≠ 0 := hD_nz q hqD
    have hq_val : ∀ j : Fin 2, addVal v (q j) = addVal v (q₀ j) := fun j => by
      have hrew : q j = q₀ j + (q j - q₀ j) := by ring
      rw [hrew]; exact (addVal_add_eq_of_hasValGt v (hD_nz q₀ hq₀ j) (hq_ball j)).2
    have hqx_ge : HasValGe v (q 0) ε₀ :=
      Or.inr (by rw [hq_val 0]; exact min_le_left _ _)
    have hqz_ge : HasValGe v (q 1) ε₀ :=
      Or.inr (by rw [hq_val 1]; exact le_trans (min_le_right _ _) (min_le_left _ _))
    have hqy_ge : HasValGe v (yOf q hqD) ε₀ :=
      hensel_smooth_root_val_ge v G hG_int hu₀ hε₀_pos (hyOf_gt q hqD) hqx_ge h00_ge
        (by rw [hyOf_eq q hqD]; exact hqz_ge)
    have hq0_int : HasValGe v (q 0) 0 := CoupledAS.hasValGe_mono v hε₀_pos.le hqx_ge
    have hy_int : HasValGe v (yOf q hqD) 0 := CoupledAS.hasValGe_mono v hε₀_pos.le hqy_ge
    have hcontr : HasValGe v (MvPolynomial.eval ![q 0, q 1] (smoothNewtonPoly G u₀ M) - yOf q hqD)
        (((M + 1 : ℕ) : ℝ) * ε₀) := by
      have h1 := hensel_smooth_newton_contraction v G hG_int hu₀ hε₀_pos hqx_ge hqy_ge M
      rwa [hyOf_eq q hqD] at h1
    have hyM_int : HasValGe v (MvPolynomial.eval ![q 0, q 1] (smoothNewtonPoly G u₀ M)) 0 := by
      have hrew : MvPolynomial.eval ![q 0, q 1] (smoothNewtonPoly G u₀ M) =
          (MvPolynomial.eval ![q 0, q 1] (smoothNewtonPoly G u₀ M) - yOf q hqD) + yOf q hqD := by ring
      rw [hrew]
      exact CoupledAS.hasValGe_add v (CoupledAS.hasValGe_mono v (by positivity) hcontr) hy_int
    have hMε_gt : M_wn + C_lip < ((M + 1 : ℕ) : ℝ) * ε₀ := by
      have hM_ge : (M₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_trans (le_max_right 1 M₀) hM
      have h1 : M_wn + C_lip < (M₀ : ℝ) * ε₀ := (div_lt_iff₀ hε₀_pos).mp hM₀
      push_cast; nlinarith
    apply inWnWP_of_val_lt_one p v hHensel
    apply hMwn_spec
    · intro j
      rw [coeff_mvPolyLocWnEval, hf_mk (i, j), mvPolyLocEvalHom_mk, map_mul, MvPolynomial.eval_X,
        Matrix.cons_val_zero, hyOf_eq q hqD, div_eq_mul_inv]
      have hnum_ge := hCf_ev (i, j) hq0_int hy_int
      have hden_ge : HasValGe v ((q 0 * q 1) ^ d_exp (i, j))⁻¹
          (-((d_exp (i, j) : ℝ) * (addVal v (q₀ 0) + addVal v (q₀ 1)))) := by
        right
        rw [CoupledAS.addVal_inv v (pow_ne_zero _ (mul_ne_zero hqD.1 hqD.2.1)),
          CoupledAS.addVal_pow v (mul_ne_zero hqD.1 hqD.2.1),
          addVal_mul v hqD.1 hqD.2.1, hq_val 0, hq_val 1]
      have hm := CoupledAS.hasValGe_mul v hnum_ge hden_ge
      have hle : Cf_ev (i, j) + (d_exp (i, j) : ℝ) * (addVal v (q₀ 0) + addVal v (q₀ 1)) ≤ B_val :=
        Finset.le_max' S_B _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))
      exact CoupledAS.hasValGe_mono v (by linarith) hm
    · intro j
      rw [coeff_mvPolyLocWnEval, coeff_mvLaurentWnEval]
      dsimp only [L_of]; rw [TruncatedWittVector.coeff_mk, hf_mk (i, j), mvPolyLocEvalHom_mk,
        map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero, hyOf_eq q hqD,
        mvLaurentEval_mul hq_nz, mvLaurentEval_mvPolyToLaurent _ hq_nz, mvLaurentEval_single]
      have hq_eta : q = ![q 0, q 1] := by funext s; fin_cases s <;> rfl
      have hprod_inv : 1 * ∏ s : Fin 2, q s ^ (-(d_exp (i, j) : ℤ)) = ((q 0 * q 1) ^ d_exp (i, j))⁻¹ := by
        rw [one_mul, Fin.prod_univ_two, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, mul_pow, mul_inv]
      have hbind_ev : MvPolynomial.eval q (MvPolynomial.bind₁ ![MvPolynomial.X 0, smoothNewtonPoly G u₀ M] (f_num (i, j))) =
          MvPolynomial.eval ![q 0, MvPolynomial.eval ![q 0, q 1] (smoothNewtonPoly G u₀ M)] (f_num (i, j)) := by
        change MvPolynomial.eval₂Hom (RingHom.id L) q
            (MvPolynomial.bind₁ ![MvPolynomial.X 0, smoothNewtonPoly G u₀ M] (f_num (i, j))) = _
        rw [MvPolynomial.eval₂Hom_bind₁]
        have hfn : (fun s : Fin 2 => MvPolynomial.eval₂Hom (RingHom.id L) q
            (![MvPolynomial.X 0, smoothNewtonPoly G u₀ M] s)) =
            ![q 0, MvPolynomial.eval ![q 0, q 1] (smoothNewtonPoly G u₀ M)] := by
          funext s; fin_cases s
          · simp
          · change MvPolynomial.eval q (smoothNewtonPoly G u₀ M) =
                MvPolynomial.eval ![q 0, q 1] (smoothNewtonPoly G u₀ M)
            rw [← hq_eta]
        rw [hfn]; rfl
      rw [hprod_inv, hbind_ev, div_eq_mul_inv, ← sub_mul]
      have hcontr_sym : HasValGe v (yOf q hqD - MvPolynomial.eval ![q 0, q 1] (smoothNewtonPoly G u₀ M))
          (((M + 1 : ℕ) : ℝ) * ε₀) := by
        have hrew : yOf q hqD - MvPolynomial.eval ![q 0, q 1] (smoothNewtonPoly G u₀ M) =
            -(MvPolynomial.eval ![q 0, q 1] (smoothNewtonPoly G u₀ M) - yOf q hqD) := by ring
        rw [hrew]; exact CoupledAS.hasValGe_neg v hcontr
      have hdiff_ge := hCf_lip (i, j) hq0_int hy_int hyM_int hcontr_sym
      have hden_ge : HasValGe v ((q 0 * q 1) ^ d_exp (i, j))⁻¹
          (-((d_exp (i, j) : ℝ) * (addVal v (q₀ 0) + addVal v (q₀ 1)))) := by
        right
        rw [CoupledAS.addVal_inv v (pow_ne_zero _ (mul_ne_zero hqD.1 hqD.2.1)),
          CoupledAS.addVal_pow v (mul_ne_zero hqD.1 hqD.2.1),
          addVal_mul v hqD.1 hqD.2.1, hq_val 0, hq_val 1]
      have hm := CoupledAS.hasValGe_mul v hdiff_ge hden_ge
      have hle : Cf_lip (i, j) + (d_exp (i, j) : ℝ) * (addVal v (q₀ 0) + addVal v (q₀ 1)) ≤ C_lip :=
        Finset.le_max' S_C _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))
      rcases hm with h0 | hval
      · exact Or.inl h0
      · exact Or.inr (by linarith)
  have hmain := mvLaurent_approx_family_finite_union_cosets_Wn v p hHensel hNontriv hFinRes
    hn D_xz hD_nz hD_valInv F_map L_of hex_thresh
  refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hmain
  constructor
  · rintro ⟨q, hqD, hsol⟩
    refine ⟨q 0, yOf q hqD, hqD.1, hqD.2.2.1, hyOf_gt q hqD, by rw [hyOf_eq q hqD]; exact hqD.2.1, fun i => ?_⟩
    convert hsol i
  · rintro ⟨x, y, hx_ne, hx_gt, hy_gt, hG_ne, hsol⟩
    let q : Fin 2 → L := ![x, MvPolynomial.eval ![x, y] G]
    have hqD : q ∈ D_xz := ⟨hx_ne, hG_ne, hx_gt, mvPoly2_eval_integral_gt v hG_int hG_00 hx_gt hy_gt⟩
    have hy_uniq : yOf q hqD = y :=
      (hensel_smooth_exists_unique v hHenselVal G hG_int hG_00 hu₀ x (MvPolynomial.eval ![x, y] G)
        hx_gt hqD.2.2.2).unique ⟨hyOf_gt q hqD, hyOf_eq q hqD⟩ ⟨hy_gt, rfl⟩
    refine ⟨q, hqD, fun i => ?_⟩
    dsimp only [F_map]
    have hpt : ![q 0, yOf q hqD] = ![x, y] := by simp [q, hy_uniq]
    have hcongr : ∀ (a b : Fin 2 → L) (ha : MvPolynomial.eval a (MvPolynomial.X 0 * G) ≠ 0)
        (hb : MvPolynomial.eval b (MvPolynomial.X 0 * G) ≠ 0), a = b →
        mvPolyLocWnEval p (W i) ha = mvPolyLocWnEval p (W i) hb := by rintro a _ ha hb rfl; rfl
    rw [hcongr _ _ _ _ hpt]; exact hsol i

/-- **THEOREM 3B' (`x = 0` Slice of Hensel-Smooth Curve Ball, ZERO Splitting Field Needed, ALL `n ≥ 1`!):** -/
theorem rat2_hensel_smooth_x0_slice_finite_union_cosets_Wn [PerfectRing L p]
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {n m : ℕ} (hn : 1 ≤ n)
    (G : MvPolynomial (Fin 2) L)
    (hG_int : ∀ m, HasValGe v (G.coeff m) 0)
    (hG_00 : HasValGt v (MvPolynomial.eval 0 G) 0)
    (hu₀ : G.coeff (Finsupp.single 1 1) ≠ 0 ∧ addVal v (G.coeff (Finsupp.single 1 1)) = 0)
    (W : Fin m → Wn p n (Localization.Away G)) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (y : L) (_ : HasValGt v y 0) (hG_ne : MvPolynomial.eval ![0, y] G ≠ 0),
        ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W i) hG_ne) (ξ i) := by
  classical
  set u₀ : L := G.coeff (Finsupp.single 1 1)
  let D_z : Set (Fin 1 → L) := {q : Fin 1 → L | q 0 ≠ 0 ∧ HasValGt v (q 0) 0}
  have hD_nz : ∀ q ∈ D_z, ∀ j : Fin 1, q j ≠ 0 := fun q hq j => by rw [Subsingleton.elim j 0]; exact hq.1
  have hD_valInv : ∀ q₀ ∈ D_z, ∀ q : Fin 1 → L,
      (∀ j : Fin 1, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D_z := by
    intro q₀ hq₀ q hball
    have hrew : q 0 = q₀ 0 + (q 0 - q₀ 0) := by ring
    have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hq₀.1 (hball 0)
    rw [← hrew] at hne hval
    exact ⟨hne, Or.inr (by rw [hval]; exact hq₀.2.resolve_left hq₀.1)⟩
  have hy_ex : ∀ (q : Fin 1 → L) (hq : q ∈ D_z),
      ∃ y : L, HasValGt v y 0 ∧ MvPolynomial.eval ![0, y] G = q 0 := fun q hq =>
    (hensel_smooth_exists_unique v hHenselVal G hG_int hG_00 hu₀ 0 (q 0) (Or.inl rfl) hq.2).exists
  let yOf : (q : Fin 1 → L) → q ∈ D_z → L := fun q hq => (hy_ex q hq).choose
  have hyOf_gt : ∀ q (hq : q ∈ D_z), HasValGt v (yOf q hq) 0 := fun q hq => (hy_ex q hq).choose_spec.1
  have hyOf_eq : ∀ q (hq : q ∈ D_z), MvPolynomial.eval ![0, yOf q hq] G = q 0 := fun q hq =>
    (hy_ex q hq).choose_spec.2
  have hG_ne_of : ∀ q (hq : q ∈ D_z), MvPolynomial.eval ![0, yOf q hq] G ≠ 0 := fun q hq => by
    rw [hyOf_eq q hq]; exact hq.1
  have hsurj : ∀ ij : Fin m × Fin n, ∃ (f : MvPolynomial (Fin 2) L) (d : ℕ),
      (W ij.1).coeff ij.2 = IsLocalization.mk' (Localization.Away G) f
        (⟨G ^ d, d, rfl⟩ : Submonoid.powers G) := fun ij => by
    obtain ⟨⟨f, ⟨_, d, rfl⟩⟩, hfeq⟩ := IsLocalization.surj (Submonoid.powers G) ((W ij.1).coeff ij.2)
    exact ⟨f, d, (IsLocalization.mk'_eq_iff_eq_mul.mpr hfeq.symm).symm⟩
  choose f_num d_exp hf_mk using hsurj
  let L_of : ℕ → Fin m → Wn p n (MvLaurent 1 L) := fun M i =>
    TruncatedWittVector.mk p fun j =>
      mvPolyToLaurent
        (MvPolynomial.bind₁ ![0, MvPolynomial.X (0 : Fin 1)]
          (MvPolynomial.bind₁ ![MvPolynomial.X 0, smoothNewtonPoly G u₀ M] (f_num (i, j)))) *
      AddMonoidAlgebra.single (fun _ : Fin 1 => -(d_exp (i, j) : ℤ)) (1 : L)
  let F_map : (q : Fin 1 → L) → q ∈ D_z → Fin m → Wn p n L := fun q hq i =>
    mvPolyLocWnEval p (W i) (hG_ne_of q hq)
  have hex_thresh : ∀ (q₀ : Fin 1 → L) (hq₀ : q₀ ∈ D_z),
      ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M →
        ∀ (q : Fin 1 → L) (hq_ball : ∀ j : Fin 1, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) (i : Fin m),
          WnEq p n (F_map q (hD_valInv q₀ hq₀ q hq_ball) i)
                   (mvLaurentWnEval p (L_of M i) (hD_nz q (hD_valInv q₀ hq₀ q hq_ball))) := by
    intro q₀ hq₀
    let v00 : ℝ := if MvPolynomial.eval 0 G = 0 then 1 else addVal v (MvPolynomial.eval 0 G)
    have hv00_pos : 0 < v00 := by
      dsimp only [v00]; split_ifs with h0
      · exact zero_lt_one
      · exact hG_00.resolve_left h0
    let ε₀ : ℝ := min (addVal v (q₀ 0)) v00
    have hε₀_pos : 0 < ε₀ := lt_min (hq₀.2.resolve_left hq₀.1) hv00_pos
    have h00_ge : HasValGe v (MvPolynomial.eval 0 G) ε₀ := by
      by_cases h0 : MvPolynomial.eval 0 G = 0
      · exact Or.inl h0
      · right; have hle : ε₀ ≤ v00 := min_le_right _ _
        dsimp only [v00] at hle; simp only [h0, ↓reduceIte] at hle; exact hle
    choose Cf_ev hCf_ev_nn hCf_ev using fun ij : Fin m × Fin n => mvPoly2_eval_ge_of_bound v (f_num ij)
    choose Cf_lip hCf_lip_nn hCf_lip using fun ij : Fin m × Fin n => mvPoly2_eval_y_diff_ge v (f_num ij)
    let S_B : Finset ℝ := insert 0 (Finset.univ.image fun ij : Fin m × Fin n =>
      Cf_ev ij + (d_exp ij : ℝ) * addVal v (q₀ 0))
    let B_val : ℝ := S_B.max' ⟨0, Finset.mem_insert_self 0 _⟩
    have hB_nn : 0 ≤ B_val := Finset.le_max' S_B 0 (Finset.mem_insert_self 0 _)
    obtain ⟨M_wn, hMwn_nn, hMwn_spec⟩ := exists_wn_sub_val_lt_one_bound v p n B_val hB_nn
    let S_C : Finset ℝ := insert 0 (Finset.univ.image fun ij : Fin m × Fin n =>
      Cf_lip ij + (d_exp ij : ℝ) * addVal v (q₀ 0))
    let C_lip : ℝ := S_C.max' ⟨0, Finset.mem_insert_self 0 _⟩
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((M_wn + C_lip) / ε₀)
    refine ⟨max 1 M₀, le_max_left _ _, fun M hM q hq_ball i => ?_⟩
    have hqD : q ∈ D_z := hD_valInv q₀ hq₀ q hq_ball
    have hq_nz : ∀ j : Fin 1, q j ≠ 0 := hD_nz q hqD
    have hq_val : addVal v (q 0) = addVal v (q₀ 0) := by
      have hrew : q 0 = q₀ 0 + (q 0 - q₀ 0) := by ring
      rw [hrew]; exact (addVal_add_eq_of_hasValGt v hq₀.1 (hq_ball 0)).2
    have hqz_ge : HasValGe v (q 0) ε₀ := Or.inr (by rw [hq_val]; exact min_le_left _ _)
    have hqy_ge : HasValGe v (yOf q hqD) ε₀ :=
      hensel_smooth_root_val_ge v G hG_int hu₀ hε₀_pos (hyOf_gt q hqD) (Or.inl rfl) h00_ge
        (by rw [hyOf_eq q hqD]; exact hqz_ge)
    have hy_int : HasValGe v (yOf q hqD) 0 := CoupledAS.hasValGe_mono v hε₀_pos.le hqy_ge
    have hcontr : HasValGe v (MvPolynomial.eval ![0, q 0] (smoothNewtonPoly G u₀ M) - yOf q hqD)
        (((M + 1 : ℕ) : ℝ) * ε₀) := by
      have h1 := hensel_smooth_newton_contraction v G hG_int hu₀ hε₀_pos (Or.inl rfl) hqy_ge M
      rwa [hyOf_eq q hqD] at h1
    have hyM_int : HasValGe v (MvPolynomial.eval ![0, q 0] (smoothNewtonPoly G u₀ M)) 0 := by
      have hrew : MvPolynomial.eval ![0, q 0] (smoothNewtonPoly G u₀ M) =
          (MvPolynomial.eval ![0, q 0] (smoothNewtonPoly G u₀ M) - yOf q hqD) + yOf q hqD := by ring
      rw [hrew]
      exact CoupledAS.hasValGe_add v (CoupledAS.hasValGe_mono v (by positivity) hcontr) hy_int
    have hMε_gt : M_wn + C_lip < ((M + 1 : ℕ) : ℝ) * ε₀ := by
      have hM_ge : (M₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_trans (le_max_right 1 M₀) hM
      have h1 : M_wn + C_lip < (M₀ : ℝ) * ε₀ := (div_lt_iff₀ hε₀_pos).mp hM₀
      push_cast; nlinarith
    apply inWnWP_of_val_lt_one p v hHensel
    apply hMwn_spec
    · intro j
      rw [coeff_mvPolyLocWnEval, hf_mk (i, j), mvPolyLocEvalHom_mk, hyOf_eq q hqD, div_eq_mul_inv]
      have hnum_ge := hCf_ev (i, j) (Or.inl rfl) hy_int
      have hden_ge : HasValGe v ((q 0) ^ d_exp (i, j))⁻¹ (-((d_exp (i, j) : ℝ) * addVal v (q₀ 0))) := by
        right; rw [CoupledAS.addVal_inv v (pow_ne_zero _ hqD.1), CoupledAS.addVal_pow v hqD.1, hq_val]
      have hm := CoupledAS.hasValGe_mul v hnum_ge hden_ge
      have hle : Cf_ev (i, j) + (d_exp (i, j) : ℝ) * addVal v (q₀ 0) ≤ B_val :=
        Finset.le_max' S_B _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))
      exact CoupledAS.hasValGe_mono v (by linarith) hm
    · intro j
      rw [coeff_mvPolyLocWnEval, coeff_mvLaurentWnEval]
      dsimp only [L_of]; rw [TruncatedWittVector.coeff_mk, hf_mk (i, j), mvPolyLocEvalHom_mk, hyOf_eq q hqD,
        mvLaurentEval_mul hq_nz, mvLaurentEval_mvPolyToLaurent _ hq_nz, mvLaurentEval_single]
      have hprod_inv : 1 * ∏ s : Fin 1, q s ^ (-(d_exp (i, j) : ℤ)) = ((q 0) ^ d_exp (i, j))⁻¹ := by
        simp [zpow_neg]
      have hbind_ev : MvPolynomial.eval q (MvPolynomial.bind₁ ![0, MvPolynomial.X (0 : Fin 1)]
            (MvPolynomial.bind₁ ![MvPolynomial.X 0, smoothNewtonPoly G u₀ M] (f_num (i, j)))) =
          MvPolynomial.eval ![0, MvPolynomial.eval ![0, q 0] (smoothNewtonPoly G u₀ M)] (f_num (i, j)) := by
        change MvPolynomial.eval₂Hom (RingHom.id L) q _ = _
        rw [MvPolynomial.eval₂Hom_bind₁]
        have hfn1 : (fun s : Fin 2 => MvPolynomial.eval₂Hom (RingHom.id L) q
            (![(0 : MvPolynomial (Fin 1) L), MvPolynomial.X 0] s)) = ![0, q 0] := by
          funext s; fin_cases s <;> simp
        rw [hfn1, MvPolynomial.eval₂Hom_bind₁]
        have hfn2 : (fun s : Fin 2 => MvPolynomial.eval₂Hom (RingHom.id L) ![0, q 0]
            (![MvPolynomial.X 0, smoothNewtonPoly G u₀ M] s)) =
            ![0, MvPolynomial.eval ![0, q 0] (smoothNewtonPoly G u₀ M)] := by
          funext s; fin_cases s
          · simp
          · rfl
        rw [hfn2]; rfl
      rw [hprod_inv, hbind_ev, div_eq_mul_inv, ← sub_mul]
      have hcontr_sym : HasValGe v (yOf q hqD - MvPolynomial.eval ![0, q 0] (smoothNewtonPoly G u₀ M))
          (((M + 1 : ℕ) : ℝ) * ε₀) := by
        have hrew : yOf q hqD - MvPolynomial.eval ![0, q 0] (smoothNewtonPoly G u₀ M) =
            -(MvPolynomial.eval ![0, q 0] (smoothNewtonPoly G u₀ M) - yOf q hqD) := by ring
        rw [hrew]; exact CoupledAS.hasValGe_neg v hcontr
      have hdiff_ge := hCf_lip (i, j) (Or.inl rfl) hy_int hyM_int hcontr_sym
      have hden_ge : HasValGe v ((q 0) ^ d_exp (i, j))⁻¹ (-((d_exp (i, j) : ℝ) * addVal v (q₀ 0))) := by
        right; rw [CoupledAS.addVal_inv v (pow_ne_zero _ hqD.1), CoupledAS.addVal_pow v hqD.1, hq_val]
      have hm := CoupledAS.hasValGe_mul v hdiff_ge hden_ge
      have hle : Cf_lip (i, j) + (d_exp (i, j) : ℝ) * addVal v (q₀ 0) ≤ C_lip :=
        Finset.le_max' S_C _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))
      rcases hm with h0 | hval
      · exact Or.inl h0
      · exact Or.inr (by linarith)
  have hmain := mvLaurent_approx_family_finite_union_cosets_Wn v p hHensel hNontriv hFinRes
    hn D_z hD_nz hD_valInv F_map L_of hex_thresh
  refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hmain
  constructor
  · rintro ⟨q, hqD, hsol⟩
    exact ⟨yOf q hqD, hyOf_gt q hqD, hG_ne_of q hqD, hsol⟩
  · rintro ⟨y, hy_gt, hG_ne, hsol⟩
    let q : Fin 1 → L := fun _ => MvPolynomial.eval ![0, y] G
    have hqD : q ∈ D_z := ⟨hG_ne, mvPoly2_eval_integral_gt v hG_int hG_00 (Or.inl rfl) hy_gt⟩
    have hy_uniq : yOf q hqD = y :=
      (hensel_smooth_exists_unique v hHenselVal G hG_int hG_00 hu₀ 0 (q 0) (Or.inl rfl) hqD.2).unique
        ⟨hyOf_gt q hqD, hyOf_eq q hqD⟩ ⟨hy_gt, rfl⟩
    refine ⟨q, hqD, fun i => ?_⟩
    dsimp only [F_map]
    have hpt : ![0, yOf q hqD] = ![0, y] := by simp [hy_uniq]
    have hcongr : ∀ (a b : Fin 2 → L) (ha : MvPolynomial.eval a G ≠ 0) (hb : MvPolynomial.eval b G ≠ 0),
        a = b → mvPolyLocWnEval p (W i) ha = mvPolyLocWnEval p (W i) hb := by rintro a _ ha hb rfl; rfl
    rw [hcongr _ _ _ _ hpt]; exact hsol i

/-- **THEOREM 3C (Full Smooth Curve Ball `𝔪_L² \ {G = 0}` $W_n$ Theorem, ALL `n ≥ 1`, ZERO Splitting Field!):** -/
theorem rat2_hensel_smooth_full_ball_finite_union_cosets_Wn [PerfectRing L p]
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {n m : ℕ} (hn : 1 ≤ n)
    (G : MvPolynomial (Fin 2) L)
    (hG_int : ∀ m, HasValGe v (G.coeff m) 0)
    (hG_00 : HasValGt v (MvPolynomial.eval 0 G) 0)
    (hu₀ : G.coeff (Finsupp.single 1 1) ≠ 0 ∧ addVal v (G.coeff (Finsupp.single 1 1)) = 0)
    (W : Fin m → Wn p n (Localization.Away G)) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (_ : HasValGt v x 0) (_ : HasValGt v y 0)
        (hG_ne : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W i) hG_ne) (ξ i) := by
  let W_lift : Fin m → Wn p n (Localization.Away (MvPolynomial.X 0 * G)) := fun i =>
    wnMap p n (mvPolyLocMapMulLeft (MvPolynomial.X 0) G) (W i)
  have hnz := rat2_hensel_smooth_nz_ball_finite_union_cosets_Wn v p hHenselVal hHensel hNontriv hFinRes
    hn G hG_int hG_00 hu₀ W_lift
  have hx0 := rat2_hensel_smooth_x0_slice_finite_union_cosets_Wn v p hHenselVal hHensel hNontriv hFinRes
    hn G hG_int hG_00 hu₀ W
  have hunion := isFiniteUnionAffineCosetsWn_or p hnz hx0
  refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hunion
  have hlift_ev : ∀ (x y : L) (hXG : MvPolynomial.eval ![x, y] (MvPolynomial.X 0 * G) ≠ 0)
      (hG : MvPolynomial.eval ![x, y] G ≠ 0) (i : Fin m),
      mvPolyLocWnEval p (W_lift i) hXG = mvPolyLocWnEval p (W i) hG := fun x y hXG hG i => by
    ext j; rw [coeff_mvPolyLocWnEval, coeff_mvPolyLocWnEval]
    dsimp only [W_lift]; rw [coeff_wnMap]
    exact mvPolyLocEvalHom_mapMulLeft (MvPolynomial.X 0) G ![x, y] hXG hG ((W i).coeff j)
  constructor
  · rintro (⟨x, y, hx_ne, hx_gt, hy_gt, hG_ne, hsol⟩ | ⟨y, hy_gt, hG_ne, hsol⟩)
    · refine ⟨x, y, hx_gt, hy_gt, hG_ne, fun i => ?_⟩
      rw [← hlift_ev x y _ hG_ne i]; exact hsol i
    · exact ⟨0, y, Or.inl rfl, hy_gt, hG_ne, hsol⟩
  · rintro ⟨x, y, hx_gt, hy_gt, hG_ne, hsol⟩
    by_cases hx0_eq : x = 0
    · right; subst hx0_eq; exact ⟨y, hy_gt, hG_ne, hsol⟩
    · left; refine ⟨x, y, hx0_eq, hx_gt, hy_gt, hG_ne, fun i => ?_⟩
      rw [hlift_ev x y _ hG_ne i]; exact hsol i

/-- Symmetric `X ↔ Y` wrapper for `rat2_hensel_smooth_full_ball_finite_union_cosets_Wn` when `∂_X G(0, 0) ∈ 𝒪_Lˣ`. -/
theorem rat2_hensel_smooth_full_ball_swap_finite_union_cosets_Wn [PerfectRing L p]
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {n m : ℕ} (hn : 1 ≤ n)
    (G : MvPolynomial (Fin 2) L)
    (hG_int : ∀ m, HasValGe v (G.coeff m) 0)
    (hG_00 : HasValGt v (MvPolynomial.eval 0 G) 0)
    (hu₀ : G.coeff (Finsupp.single 0 1) ≠ 0 ∧ addVal v (G.coeff (Finsupp.single 0 1)) = 0)
    (W : Fin m → Wn p n (Localization.Away G)) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (_ : HasValGt v x 0) (_ : HasValGt v y 0)
        (hG_ne : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W i) hG_ne) (ξ i) := by
  let swap : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let G' : MvPolynomial (Fin 2) L := MvPolynomial.rename swap G
  have hmap_inv : ∀ d : Fin 2 →₀ ℕ, (d.mapDomain swap).mapDomain swap = d := fun d => by
    rw [← Finsupp.mapDomain_comp]
    have hcomp : (swap : Fin 2 → Fin 2) ∘ swap = id := by
      funext i; fin_cases i <;> simp [swap]
    rw [hcomp, Finsupp.mapDomain_id]
  have hG'_coeff : ∀ d : Fin 2 →₀ ℕ, G'.coeff d = G.coeff (d.mapDomain swap) := fun d => by
    dsimp only [G']
    have h1 := MvPolynomial.coeff_rename_mapDomain swap swap.injective G (d.mapDomain swap)
    rwa [hmap_inv d] at h1
  have hG'_int : ∀ d, HasValGe v (G'.coeff d) 0 := fun d => by rw [hG'_coeff]; exact hG_int _
  have hG'_00 : HasValGt v (MvPolynomial.eval 0 G') 0 := by
    have hev : MvPolynomial.eval 0 G' = MvPolynomial.eval 0 G := by
      dsimp only [G']; rw [MvPolynomial.eval_rename]; rfl
    rwa [hev]
  have hG'_u0 : G'.coeff (Finsupp.single 1 1) ≠ 0 ∧ addVal v (G'.coeff (Finsupp.single 1 1)) = 0 := by
    rw [hG'_coeff, Finsupp.mapDomain_single]
    have hs1 : swap 1 = 0 := by simp [swap]
    rw [hs1]; exact hu₀
  have hbind_gen : ∀ P : MvPolynomial (Fin 2) L,
      MvPolynomial.bind₁ ![MvPolynomial.X 1, MvPolynomial.X 0] P = MvPolynomial.rename swap P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | mul_X p₁ j h₁ =>
      rw [map_mul, map_mul, h₁, MvPolynomial.bind₁_X_right, MvPolynomial.rename_X]
      congr 1; fin_cases j <;> simp [swap]
  have hdiv : MvPolynomial.bind₁ ![MvPolynomial.X 1, MvPolynomial.X 0] G * 1 = G' ^ 1 := by
    rw [mul_one, pow_one]; exact hbind_gen G
  let W' : Fin m → Wn p n (Localization.Away G') := fun i =>
    wnMap p n (mvPolyLocPullback ![MvPolynomial.X 1, MvPolynomial.X 0] G G' 1 1 hdiv) (W i)
  have hmain := rat2_hensel_smooth_full_ball_finite_union_cosets_Wn v p hHenselVal hHensel hNontriv hFinRes
    hn G' hG'_int hG'_00 hG'_u0 W'
  refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hmain
  have hsw_ev : ∀ a b : L, MvPolynomial.eval ![a, b] G' = MvPolynomial.eval ![b, a] G := fun a b => by
    dsimp only [G']; rw [MvPolynomial.eval_rename]
    have hfn : (![a, b] : Fin 2 → L) ∘ swap = ![b, a] := by funext j; fin_cases j <;> simp [swap]
    rw [hfn]
  have hW'_ev : ∀ (a b : L) (hG' : MvPolynomial.eval ![a, b] G' ≠ 0) (hG : MvPolynomial.eval ![b, a] G ≠ 0) (i : Fin m),
      mvPolyLocWnEval p (W' i) hG' = mvPolyLocWnEval p (W i) hG := fun a b hG' hG i => by
    have hfn : (fun s : Fin 2 => MvPolynomial.eval ![a, b] (![MvPolynomial.X 1, MvPolynomial.X 0] s)) = ![b, a] := by
      funext s; fin_cases s <;> simp
    ext j; rw [coeff_mvPolyLocWnEval, coeff_mvPolyLocWnEval]
    dsimp only [W']; rw [coeff_wnMap]
    have h1 := mvPolyLocEvalHom_pullback ![MvPolynomial.X 1, MvPolynomial.X 0] G G' 1 1 hdiv ![a, b] hG'
      (by rwa [hfn]) ((W i).coeff j)
    rw [h1]
    have hcongr : ∀ (u₁ u₂ : Fin 2 → L) (hu₁ : MvPolynomial.eval u₁ G ≠ 0) (hu₂ : MvPolynomial.eval u₂ G ≠ 0),
        u₁ = u₂ → mvPolyLocEvalHom u₁ hu₁ ((W i).coeff j) = mvPolyLocEvalHom u₂ hu₂ ((W i).coeff j) := by
      rintro u₁ _ hu₁ hu₂ rfl; rfl
    exact hcongr _ _ _ _ hfn
  constructor
  · rintro ⟨a, b, ha, hb, hG'_ne, hsol⟩
    have hG_ne : MvPolynomial.eval ![b, a] G ≠ 0 := by rwa [← hsw_ev]
    refine ⟨b, a, hb, ha, hG_ne, fun i => ?_⟩
    rw [← hW'_ev a b hG'_ne hG_ne i]; exact hsol i
  · rintro ⟨x, y, hx, hy, hG_ne, hsol⟩
    have hG'_ne : MvPolynomial.eval ![y, x] G' ≠ 0 := by rwa [hsw_ev]
    refine ⟨y, x, hy, hx, hG'_ne, fun i => ?_⟩
    rw [hW'_ev y x hG'_ne hG_ne i]; exact hsol i

/-- Helper: polynomial `H` over `𝒪_L` with unit constant term `H(0, 0) ∈ 𝒪_Lˣ` is termwise
monomially dominated by `H(0, 0)` on `(𝔪_L \ {0})^k`! -/
lemma isTermwiseMonomialDom_unit_const_ball {k : ℕ}
    (G : MvPolynomial (Fin k) L) (hG_int : ∀ m, HasValGe v (G.coeff m) 0)
    (hG0 : MvPolynomial.eval 0 G ≠ 0 ∧ addVal v (MvPolynomial.eval 0 G) = 0)
    (D : Set (Fin k → L)) (hD_gt : ∀ x ∈ D, ∀ j : Fin k, x j ≠ 0 ∧ HasValGt v (x j) 0) :
    IsTermwiseMonomialDom v (mvPolyToLaurent G) D := by
  classical
  have hGc0 : G.coeff 0 = MvPolynomial.eval 0 G := by rw [MvPolynomial.eval_zero]; rfl
  set c₀ : L := MvPolynomial.eval 0 G
  have hc₀_ne : c₀ ≠ 0 := hG0.1
  have hc₀_val : addVal v c₀ = 0 := hG0.2
  let Δ : MvLaurent k L := AddMonoidAlgebra.single 0 c₀⁻¹ * mvPolyToLaurent G - 1
  refine ⟨c₀, 0, Δ, hc₀_ne, ?_, ?_⟩
  · dsimp only [Δ]
    have hmul : AddMonoidAlgebra.single (0 : Fin k → ℤ) c₀ * AddMonoidAlgebra.single (0 : Fin k → ℤ) c₀⁻¹ = 1 := by
      rw [AddMonoidAlgebra.single_mul_single, add_zero, mul_inv_cancel₀ hc₀_ne, ← AddMonoidAlgebra.one_def]
    calc mvPolyToLaurent G = 1 * mvPolyToLaurent G := (one_mul _).symm
      _ = (AddMonoidAlgebra.single 0 c₀ * AddMonoidAlgebra.single 0 c₀⁻¹) * mvPolyToLaurent G := by rw [hmul]
      _ = AddMonoidAlgebra.single 0 c₀ * (1 + (AddMonoidAlgebra.single 0 c₀⁻¹ * mvPolyToLaurent G - 1)) := by ring
  · -- Compute `(mvPolyToLaurent G).coeff q` for all `q : Fin k → ℤ`!
    have hcoeff_L : ∀ (P : MvPolynomial (Fin k) L) (q : Fin k → ℤ),
        (mvPolyToLaurent P).coeff q =
          if h : ∀ j : Fin k, 0 ≤ q j then P.coeff (Finsupp.equivFunOnFinite.symm fun j => (q j).toNat) else 0 := by
      intro P q
      induction P using MvPolynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ =>
        rw [map_add]
        change (mvPolyToLaurent p₁).coeff q + (mvPolyToLaurent p₂).coeff q = _
        rw [h₁, h₂]
        split_ifs <;> simp [AddMonoidAlgebra.coeff_add]
      | monomial d a =>
        have hmon : mvPolyToLaurent (MvPolynomial.monomial d a) =
            AddMonoidAlgebra.single (fun j : Fin k => (d j : ℤ)) a := by
          rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => by simp), map_prod]
          have hC : mvPolyToLaurent (MvPolynomial.C a : MvPolynomial (Fin k) L) =
              AddMonoidAlgebra.single (0 : Fin k → ℤ) a := by
            dsimp only [mvPolyToLaurent]
            rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]; rfl
          rw [hC]
          have hprod : ∀ s : Finset (Fin k),
              ∏ j ∈ s, mvPolyToLaurent (MvPolynomial.X j ^ d j) =
                AddMonoidAlgebra.single (fun j : Fin k => if j ∈ s then (d j : ℤ) else 0) (1 : L) := by
            intro s; induction s using Finset.induction_on with
            | empty => simp [AddMonoidAlgebra.one_def]; rfl
            | insert i s hi ih =>
              rw [Finset.prod_insert hi, ih, map_pow]
              have hX : mvPolyToLaurent (MvPolynomial.X i : MvPolynomial (Fin k) L) =
                  AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : L) := by
                dsimp only [mvPolyToLaurent]
                rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
              have hXp : (AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : L) : MvLaurent k L) ^ d i =
                  AddMonoidAlgebra.single (Pi.single i (d i : ℤ)) (1 : L) := by
                induction d i with
                | zero => simp [AddMonoidAlgebra.one_def]
                | succ t iht =>
                  rw [pow_succ, iht, AddMonoidAlgebra.single_mul_single, one_mul]
                  congr 1; funext j; by_cases hj : j = i
                  · subst hj; simp
                  · simp [hj]
              rw [hX, hXp, AddMonoidAlgebra.single_mul_single, one_mul]
              congr 1; funext j; by_cases hj : j = i
              · subst hj; simp [hi]
              · simp [hj]
          rw [hprod Finset.univ, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
          congr 1; funext j; simp
        rw [hmon, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, MvPolynomial.coeff_monomial]
        by_cases h1 : (fun j : Fin k => (d j : ℤ)) = q
        · have h2 : ∀ j : Fin k, 0 ≤ q j := fun j => by rw [← h1]; exact Int.natCast_nonneg (d j)
          have h3 : d = Finsupp.equivFunOnFinite.symm (fun j => (q j).toNat) := by
            ext j; change d j = (q j).toNat; have := congrFun h1 j; omega
          rw [ite_eq_left_of_eq_true _ _ (eq_true h1), dite_eq_left_of_eq_true (eq_true h2),
            ite_eq_left_of_eq_true _ _ (eq_true h3)]
        · by_cases h2 : ∀ j : Fin k, 0 ≤ q j
          · have h3 : d ≠ Finsupp.equivFunOnFinite.symm (fun j => (q j).toNat) := fun heq => h1 (by
              funext j
              have h4 : d j = (q j).toNat := congrArg (fun f : Fin k →₀ ℕ => f j) heq
              rw [h4]; exact Int.toNat_of_nonneg (h2 j))
            rw [ite_eq_right_of_eq_false _ _ (eq_false h1), dite_eq_left_of_eq_true (eq_true h2),
              ite_eq_right_of_eq_false _ _ (eq_false h3)]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
    intro x hx q hq
    have hcoeff_Δ : Δ.coeff q = if q = 0 then 0 else c₀⁻¹ * (mvPolyToLaurent G).coeff q := by
      dsimp only [Δ]
      change (AddMonoidAlgebra.single (0 : Fin k → ℤ) c₀⁻¹ * mvPolyToLaurent G).coeff q - (1 : MvLaurent k L).coeff q = _
      rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      have hsmul : (AddMonoidAlgebra.single (0 : Fin k → ℤ) c₀⁻¹ * mvPolyToLaurent G).coeff q =
          c₀⁻¹ * (mvPolyToLaurent G).coeff q := by
        have h1 : AddMonoidAlgebra.single (0 : Fin k → ℤ) c₀⁻¹ * mvPolyToLaurent G =
            c₀⁻¹ • mvPolyToLaurent G := by
          have hs : AddMonoidAlgebra.single (0 : Fin k → ℤ) c₀⁻¹ = c₀⁻¹ • (1 : MvLaurent k L) := by
            rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          rw [hs, smul_mul_assoc, one_mul]
        rw [h1, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
      rw [hsmul]
      by_cases hq0 : q = 0
      · subst hq0
        have h0 : (mvPolyToLaurent G).coeff 0 = c₀ := by
          rw [hcoeff_L G 0]
          have hnn : ∀ j : Fin k, 0 ≤ (0 : Fin k → ℤ) j := fun _ => le_refl 0
          rw [dite_eq_left_of_eq_true (eq_true hnn)]
          have hz : (Finsupp.equivFunOnFinite.symm fun j : Fin k => ((0 : Fin k → ℤ) j).toNat) = 0 := by ext j; simp
          rw [hz, hGc0]
        simp [h0, inv_mul_cancel₀ hc₀_ne]
      · simp [hq0, Ne.symm hq0]
    have hq_ne0 : q ≠ 0 := fun h0 => by
      have hne := Finsupp.mem_support_iff.mp hq
      rw [hcoeff_Δ] at hne; simp only [h0, ↓reduceIte] at hne; exact hne rfl
    have hΔ_eq : Δ.coeff q = c₀⁻¹ * (mvPolyToLaurent G).coeff q := by
      rw [hcoeff_Δ]; simp only [hq_ne0, ↓reduceIte]
    have hΔ_ne : c₀⁻¹ * (mvPolyToLaurent G).coeff q ≠ 0 := by
      rw [← hΔ_eq]; exact Finsupp.mem_support_iff.mp hq
    rw [hΔ_eq]
    have hGL_ne : (mvPolyToLaurent G).coeff q ≠ 0 := right_ne_zero_of_mul hΔ_ne
    have hnn : ∀ j : Fin k, 0 ≤ q j := by
      by_contra hnot; rw [hcoeff_L G q, dite_eq_right_of_eq_false (eq_false hnot)] at hGL_ne; exact hGL_ne rfl
    have hG_ge : HasValGe v ((mvPolyToLaurent G).coeff q) 0 := by
      rw [hcoeff_L G q, dite_eq_left_of_eq_true (eq_true hnn)]; exact hG_int _
    have hc_val : 0 ≤ addVal v (c₀⁻¹ * (mvPolyToLaurent G).coeff q) := by
      rw [addVal_mul v (inv_ne_zero hc₀_ne) hGL_ne, CoupledAS.addVal_inv v hc₀_ne, hc₀_val, neg_zero, zero_add]
      exact hG_ge.resolve_left hGL_ne
    have hex_pos : ∃ j₀ : Fin k, 0 < q j₀ := by
      by_contra hno; push Not at hno; apply hq_ne0; funext j; exact le_antisymm (hno j) (hnn j)
    obtain ⟨j₀, hj₀_pos⟩ := hex_pos
    have hdot_pos : 0 < mvLaurentDotR q (fun j => addVal v (x j)) := by
      unfold mvLaurentDotR
      apply Finset.sum_pos'
      · intro j _
        have hx_pos : 0 < addVal v (x j) := (hD_gt x hx j).2.resolve_left (hD_gt x hx j).1
        have hq_nn : (0 : ℝ) ≤ (q j : ℝ) := by exact_mod_cast hnn j
        exact mul_nonneg hq_nn hx_pos.le
      · refine ⟨j₀, Finset.mem_univ j₀, ?_⟩
        have hx_pos : 0 < addVal v (x j₀) := (hD_gt x hx j₀).2.resolve_left (hD_gt x hx j₀).1
        have hq_p : (0 : ℝ) < (q j₀ : ℝ) := by exact_mod_cast hj₀_pos
        exact mul_pos hq_p hx_pos
    linarith

/-- **THEOREM 3D (Unit-Constant Integral Ball `𝔪_L²` $W_n$ Theorem, ALL `n ≥ 1`):**
For ANY `G ∈ 𝒪_L[X, Y]` with `G(0, 0) ∈ 𝒪_Lˣ`, and ANY `W : Fin m → Wn p n (Localization.Away G)`,
the joint $W_n$-image of `W` on ALL of `𝔪_L²` is a **FINITE UNION OF AFFINE `ℤ/p^nℤ`-COSETS**! -/
theorem rat2_unit_const_ball_finite_union_cosets_Wn [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {n m : ℕ} (hn : 1 ≤ n)
    (G : MvPolynomial (Fin 2) L)
    (hG_int : ∀ m, HasValGe v (G.coeff m) 0)
    (hG0 : MvPolynomial.eval 0 G ≠ 0 ∧ addVal v (MvPolynomial.eval 0 G) = 0)
    (W : Fin m → Wn p n (Localization.Away G)) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (_ : HasValGt v x 0) (_ : HasValGt v y 0) (hG_ne : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W i) hG_ne) (ξ i) := by
  classical
  -- Split `𝔪_L²` into 4 strata: `(x≠0∧y≠0)`, `(x=0∧y≠0)`, `(x≠0∧y=0)`, `(x=0∧y=0)`!
  -- 1. `x ≠ 0 ∧ y ≠ 0`: Tropical Engine `k = 2`!
  let D2 : Set (Fin 2 → L) := {q : Fin 2 → L | q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ HasValGt v (q 0) 0 ∧ HasValGt v (q 1) 0}
  have hD2_nz : ∀ q ∈ D2, ∀ j : Fin 2, q j ≠ 0 := fun q hq j => by fin_cases j <;> [exact hq.1; exact hq.2.1]
  have hD2_gt : ∀ q ∈ D2, ∀ j : Fin 2, q j ≠ 0 ∧ HasValGt v (q j) 0 := fun q hq j => by
    fin_cases j <;> [exact ⟨hq.1, hq.2.2.1⟩; exact ⟨hq.2.1, hq.2.2.2⟩]
  have hD2_valInv : ∀ q₀ ∈ D2, ∀ q : Fin 2 → L,
      (∀ j : Fin 2, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D2 := fun q₀ hq₀ q hb => by
    have hi : ∀ j : Fin 2, q j ≠ 0 ∧ addVal v (q j) = addVal v (q₀ j) := fun j => by
      have hrew : q j = q₀ j + (q j - q₀ j) := by ring
      rw [hrew]; exact addVal_add_eq_of_hasValGt v (hD2_nz q₀ hq₀ j) (hb j)
    exact ⟨(hi 0).1, (hi 1).1, Or.inr (by rw [(hi 0).2]; exact hq₀.2.2.1.resolve_left hq₀.1),
      Or.inr (by rw [(hi 1).2]; exact hq₀.2.2.2.resolve_left hq₀.2.1)⟩
  let W2 : Fin m → Wn p n (Localization.Away (mvPolyToLaurent G)) := fun i =>
    wnMap p n (mvPolyLocToLaurent G) (W i)
  have h2 := mvRat_tropical_monomial_dom_finite_union_cosets_Wn v p hHensel hNontriv hFinRes hn D2 hD2_nz hD2_valInv
    (isTermwiseMonomialDom_unit_const_ball v G hG_int hG0 D2 hD2_gt) W2
  -- 2. `x = 0 ∧ y ≠ 0`: Tropical Engine `k = 1` on `G_0y := bind₁ ![0, X 0] G`!
  let D1 : Set (Fin 1 → L) := {q : Fin 1 → L | q 0 ≠ 0 ∧ HasValGt v (q 0) 0}
  have hD1_nz : ∀ q ∈ D1, ∀ j : Fin 1, q j ≠ 0 := fun q hq j => by rw [Subsingleton.elim j 0]; exact hq.1
  have hD1_gt : ∀ q ∈ D1, ∀ j : Fin 1, q j ≠ 0 ∧ HasValGt v (q j) 0 := fun q hq j => by
    rw [Subsingleton.elim j 0]; exact hq
  have hD1_valInv : ∀ q₀ ∈ D1, ∀ q : Fin 1 → L,
      (∀ j : Fin 1, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D1 := fun q₀ hq₀ q hb => by
    have hrew : q 0 = q₀ 0 + (q 0 - q₀ 0) := by ring
    have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hq₀.1 (hb 0)
    rw [← hrew] at hne hval
    exact ⟨hne, Or.inr (by rw [hval]; exact hq₀.2.resolve_left hq₀.1)⟩
  have hslice_1d : ∀ (ψ : Fin 2 → MvPolynomial (Fin 1) L)
      (hψ0 : ∀ i : Fin 2, MvPolynomial.eval 0 (ψ i) = 0)
      (hψ_int : ∀ (i : Fin 2) (d : Fin 1 →₀ ℕ), HasValGe v ((ψ i).coeff d) 0),
      IsFiniteUnionAffineCosetsWn p fun ξ =>
        ∃ (t : L) (ht_ne : t ≠ 0) (ht_gt : HasValGt v t 0)
          (hG_ne : MvPolynomial.eval (fun i => MvPolynomial.eval ![t] (ψ i)) G ≠ 0),
          ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W i) hG_ne) (ξ i) := by
    intro ψ hψ0 hψ_int
    let G1 : MvPolynomial (Fin 1) L := MvPolynomial.bind₁ ψ G
    have hG1_int : ∀ d : Fin 1 →₀ ℕ, HasValGe v (G1.coeff d) 0 := by
      have hmul_int : ∀ (A B : MvPolynomial (Fin 1) L),
          (∀ d, HasValGe v (A.coeff d) 0) → (∀ d, HasValGe v (B.coeff d) 0) →
          ∀ d, HasValGe v ((A * B).coeff d) 0 := fun A B hA hB d => by
        rw [MvPolynomial.coeff_mul]; apply hasValGe_sum; intro x _
        have hm := CoupledAS.hasValGe_mul v (hA x.1) (hB x.2); rwa [add_zero] at hm
      have hpow_int : ∀ (A : MvPolynomial (Fin 1) L) (k : ℕ),
          (∀ d, HasValGe v (A.coeff d) 0) → ∀ d, HasValGe v ((A ^ k).coeff d) 0 := fun A k hA => by
        induction k with
        | zero =>
          intro d; rw [pow_zero, MvPolynomial.coeff_one]; split_ifs
          · exact Or.inr (le_of_eq (addVal_one v).symm)
          · exact Or.inl rfl
        | succ k ihk => rw [pow_succ]; exact hmul_int _ _ ihk hA
      intro d; dsimp only [G1]; rw [G.as_sum, map_sum, MvPolynomial.coeff_sum]
      apply hasValGe_sum; intro m _
      rw [MvPolynomial.bind₁_monomial, MvPolynomial.coeff_C_mul]
      have hpr : ∀ d', HasValGe v ((m.prod fun i k => ψ i ^ k).coeff d') 0 := by
        rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
        exact hmul_int _ _ (hpow_int _ _ (hψ_int 0)) (hpow_int _ _ (hψ_int 1))
      have hm := CoupledAS.hasValGe_mul v (hG_int m) (hpr d); rwa [add_zero] at hm
    have hG1_0 : MvPolynomial.eval 0 G1 ≠ 0 ∧ addVal v (MvPolynomial.eval 0 G1) = 0 := by
      have hev : MvPolynomial.eval 0 G1 = MvPolynomial.eval 0 G := by
        dsimp only [G1]; change MvPolynomial.eval₂Hom (RingHom.id L) 0 (MvPolynomial.bind₁ ψ G) = _
        rw [MvPolynomial.eval₂Hom_bind₁]
        have hfn : (fun i : Fin 2 => MvPolynomial.eval₂Hom (RingHom.id L) 0 (ψ i)) = 0 := funext hψ0
        rw [hfn]; rfl
      rwa [hev]
    have hdiv : MvPolynomial.bind₁ ψ G * 1 = G1 ^ 1 := by rw [mul_one, pow_one]
    let W1 : Fin m → Wn p n (Localization.Away (mvPolyToLaurent G1)) := fun i =>
      wnMap p n ((mvPolyLocToLaurent G1).comp (mvPolyLocPullback ψ G G1 1 1 hdiv)) (W i)
    have h1 := mvRat_tropical_monomial_dom_finite_union_cosets_Wn v p hHensel hNontriv hFinRes hn D1 hD1_nz hD1_valInv
      (isTermwiseMonomialDom_unit_const_ball v G1 hG1_int hG1_0 D1 hD1_gt) W1
    refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) h1
    have hW1_ev : ∀ (q : Fin 1 → L) (hq : q ∈ D1) (hGL : mvLaurentEval q (mvPolyToLaurent G1) ≠ 0)
        (hG1 : MvPolynomial.eval q G1 ≠ 0)
        (hG_ne : MvPolynomial.eval (fun i => MvPolynomial.eval q (ψ i)) G ≠ 0) (i : Fin m),
        mvLaurentLocWnEval p (W1 i) (hD1_nz q hq) hGL = mvPolyLocWnEval p (W i) hG_ne := fun q hq hGL hG1 hG_ne i => by
      ext j; rw [coeff_mvLaurentLocWnEval, coeff_mvPolyLocWnEval]
      dsimp only [W1]; rw [coeff_wnMap, RingHom.comp_apply,
        mvLaurentLocEvalHom_polyToLaurent G1 q (hD1_nz q hq) hG1 hGL,
        mvPolyLocEvalHom_pullback ψ G G1 1 1 hdiv q hG1 hG_ne]
    constructor
    · rintro ⟨q, hqD, hsol⟩
      have hq_eta : q = ![q 0] := by funext s; rw [Subsingleton.elim s 0]; rfl
      have hGL := mvLaurentEval_ne_zero_of_termwiseDom v
        (isTermwiseMonomialDom_unit_const_ball v G1 hG1_int hG1_0 D1 hD1_gt) hqD (hD1_nz q hqD)
      have hG1_ne : MvPolynomial.eval q G1 ≠ 0 := by rwa [← mvLaurentEval_mvPolyToLaurent G1 (hD1_nz q hqD)]
      have hG_ne' : MvPolynomial.eval (fun i => MvPolynomial.eval q (ψ i)) G ≠ 0 := by
        have hev : MvPolynomial.eval q G1 = MvPolynomial.eval (fun i => MvPolynomial.eval q (ψ i)) G := by
          dsimp only [G1]; change MvPolynomial.eval₂Hom (RingHom.id L) q (MvPolynomial.bind₁ ψ G) = _
          rw [MvPolynomial.eval₂Hom_bind₁]; rfl
        rwa [← hev]
      refine ⟨q 0, hqD.1, hqD.2, by rwa [← hq_eta], fun i => ?_⟩
      have h1 := hW1_ev q hqD hGL hG1_ne hG_ne' i
      have hsol_i := hsol i
      rw [h1] at hsol_i
      have hcongr : ∀ (a b : Fin 2 → L) (ha : MvPolynomial.eval a G ≠ 0) (hb : MvPolynomial.eval b G ≠ 0),
          a = b → mvPolyLocWnEval p (W i) ha = mvPolyLocWnEval p (W i) hb := by rintro a _ ha hb rfl; rfl
      rw [hcongr _ _ _ hG_ne' (by rw [← hq_eta])]; exact hsol_i
    · rintro ⟨t, ht_ne, ht_gt, hG_ne, hsol⟩
      let q : Fin 1 → L := ![t]
      have hqD : q ∈ D1 := ⟨ht_ne, ht_gt⟩
      have hGL := mvLaurentEval_ne_zero_of_termwiseDom v
        (isTermwiseMonomialDom_unit_const_ball v G1 hG1_int hG1_0 D1 hD1_gt) hqD (hD1_nz q hqD)
      have hG1_ne : MvPolynomial.eval q G1 ≠ 0 := by rwa [← mvLaurentEval_mvPolyToLaurent G1 (hD1_nz q hqD)]
      refine ⟨q, hqD, fun i => ?_⟩
      have h1 := hW1_ev q hqD hGL hG1_ne hG_ne i
      convert hsol i using 1
  have h1y := hslice_1d ![0, MvPolynomial.X 0]
    (fun i => by fin_cases i <;> simp)
    (fun i d => by
      fin_cases i
      · simp [HasValGe]
      · change HasValGe v ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) L).coeff d) 0
        rw [MvPolynomial.coeff_X]
        split_ifs
        · exact Or.inr (le_of_eq (addVal_one v).symm)
        · exact Or.inl rfl)
  have h1x := hslice_1d ![MvPolynomial.X 0, 0]
    (fun i => by fin_cases i <;> simp)
    (fun i d => by
      fin_cases i
      · change HasValGe v ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) L).coeff d) 0
        rw [MvPolynomial.coeff_X]
        split_ifs
        · exact Or.inr (le_of_eq (addVal_one v).symm)
        · exact Or.inl rfl
      · simp [HasValGe])
  have h00 : IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W i) (show MvPolynomial.eval ![0, 0] G ≠ 0 by
        have h0 : (![0, 0] : Fin 2 → L) = 0 := by funext j; fin_cases j <;> rfl
        rw [h0]; exact hG0.1)) (ξ i) :=
    isFiniteUnionAffineCosetsWn_singleton p _
  have hunion := isFiniteUnionAffineCosetsWn_or p (isFiniteUnionAffineCosetsWn_or p h2 h1y)
    (isFiniteUnionAffineCosetsWn_or p h1x h00)
  refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hunion
  constructor
  · rintro ((⟨q, hqD, hsol⟩ | ⟨t, _, ht_gt, hG_ne, hsol⟩) | (⟨t, _, ht_gt, hG_ne, hsol⟩ | hsol))
    · have hq_eta : q = ![q 0, q 1] := by funext j; fin_cases j <;> rfl
      have hGL := mvLaurentEval_ne_zero_of_termwiseDom v
        (isTermwiseMonomialDom_unit_const_ball v G hG_int hG0 D2 hD2_gt) hqD (hD2_nz q hqD)
      have hG_ne : MvPolynomial.eval ![q 0, q 1] G ≠ 0 := by
        rw [← hq_eta, ← mvLaurentEval_mvPolyToLaurent G (hD2_nz q hqD)]; exact hGL
      refine ⟨q 0, q 1, hqD.2.2.1, hqD.2.2.2, hG_ne, fun i => ?_⟩
      have h1 : mvLaurentLocWnEval p (W2 i) (hD2_nz q hqD) hGL = mvPolyLocWnEval p (W i) hG_ne := by
        ext j; rw [coeff_mvLaurentLocWnEval, coeff_mvPolyLocWnEval]
        dsimp only [W2]; rw [coeff_wnMap]
        rw [mvLaurentLocEvalHom_polyToLaurent G q (hD2_nz q hqD) (by rwa [hq_eta]) hGL]
        have hcongr : ∀ (a b : Fin 2 → L) (ha : MvPolynomial.eval a G ≠ 0) (hb : MvPolynomial.eval b G ≠ 0),
            a = b → mvPolyLocEvalHom a ha ((W i).coeff j) = mvPolyLocEvalHom b hb ((W i).coeff j) := by
          rintro a _ ha hb rfl; rfl
        exact hcongr _ _ _ _ hq_eta
      rw [← h1]; convert hsol i
    · have hfn : (fun i : Fin 2 => MvPolynomial.eval ![t] (![(0 : MvPolynomial (Fin 1) L), MvPolynomial.X 0] i)) = ![0, t] := by
        funext i; fin_cases i <;> simp
      refine ⟨0, t, Or.inl rfl, ht_gt, by rwa [← hfn], fun i => ?_⟩
      convert hsol i using 1
      have hcongr : ∀ (a b : Fin 2 → L) (ha : MvPolynomial.eval a G ≠ 0) (hb : MvPolynomial.eval b G ≠ 0),
          a = b → mvPolyLocWnEval p (W i) ha = mvPolyLocWnEval p (W i) hb := by rintro a _ ha hb rfl; rfl
      exact hcongr _ _ _ _ hfn.symm
    · have hfn : (fun i : Fin 2 => MvPolynomial.eval ![t] (![MvPolynomial.X 0, (0 : MvPolynomial (Fin 1) L)] i)) = ![t, 0] := by
        funext i; fin_cases i <;> simp
      refine ⟨t, 0, ht_gt, Or.inl rfl, by rwa [← hfn], fun i => ?_⟩
      convert hsol i using 1
      have hcongr : ∀ (a b : Fin 2 → L) (ha : MvPolynomial.eval a G ≠ 0) (hb : MvPolynomial.eval b G ≠ 0),
          a = b → mvPolyLocWnEval p (W i) ha = mvPolyLocWnEval p (W i) hb := by rintro a _ ha hb rfl; rfl
      exact hcongr _ _ _ _ hfn.symm
    · exact ⟨0, 0, Or.inl rfl, Or.inl rfl, _, hsol⟩
  · rintro ⟨x, y, hx, hy, hG_ne, hsol⟩
    by_cases hx0 : x = 0
    · subst hx0
      by_cases hy0 : y = 0
      · subst hy0; exact Or.inr (Or.inr fun i => by convert hsol i)
      · left; right
        have hfn : (fun i : Fin 2 => MvPolynomial.eval ![y] (![(0 : MvPolynomial (Fin 1) L), MvPolynomial.X 0] i)) = ![0, y] := by
          funext i; fin_cases i <;> simp
        refine ⟨y, hy0, hy, by rwa [hfn], fun i => ?_⟩
        have hcongr : ∀ (a b : Fin 2 → L) (ha : MvPolynomial.eval a G ≠ 0) (hb : MvPolynomial.eval b G ≠ 0),
            a = b → mvPolyLocWnEval p (W i) ha = mvPolyLocWnEval p (W i) hb := by rintro a _ ha hb rfl; rfl
        rw [hcongr _ _ _ hG_ne hfn]; exact hsol i
    · by_cases hy0 : y = 0
      · subst hy0; right; left
        have hfn : (fun i : Fin 2 => MvPolynomial.eval ![x] (![MvPolynomial.X 0, (0 : MvPolynomial (Fin 1) L)] i)) = ![x, 0] := by
          funext i; fin_cases i <;> simp
        refine ⟨x, hx0, hx, by rwa [hfn], fun i => ?_⟩
        have hcongr : ∀ (a b : Fin 2 → L) (ha : MvPolynomial.eval a G ≠ 0) (hb : MvPolynomial.eval b G ≠ 0),
            a = b → mvPolyLocWnEval p (W i) ha = mvPolyLocWnEval p (W i) hb := by rintro a _ ha hb rfl; rfl
        rw [hcongr _ _ _ hG_ne hfn]; exact hsol i
      · left; left
        let q : Fin 2 → L := ![x, y]
        have hqD : q ∈ D2 := ⟨hx0, hy0, hx, hy⟩
        have hGL := mvLaurentEval_ne_zero_of_termwiseDom v
          (isTermwiseMonomialDom_unit_const_ball v G hG_int hG0 D2 hD2_gt) hqD (hD2_nz q hqD)
        refine ⟨q, hqD, fun i => ?_⟩
        have h1 : mvLaurentLocWnEval p (W2 i) (hD2_nz q hqD) hGL = mvPolyLocWnEval p (W i) hG_ne := by
          ext j; rw [coeff_mvLaurentLocWnEval, coeff_mvPolyLocWnEval]
          dsimp only [W2]; rw [coeff_wnMap]
          exact mvLaurentLocEvalHom_polyToLaurent G q (hD2_nz q hqD) hG_ne hGL ((W i).coeff j)
        convert hsol i using 1

/-- **THEOREM 3D' (Unit-Constant Integral Ball on `(𝔪_L \ {0}) × 𝔪_L` with `X 0 * G` Denominator, ALL `n ≥ 1`):**
Allows arbitrary poles along `X = 0` while `G ∈ 𝒪_L[X, Y]` has `G(0, 0) ∈ 𝒪_Lˣ` (used on elliptic
and cubic formal groups at infinity off the smooth branch!). -/
theorem rat2_unit_const_xnz_ball_finite_union_cosets_Wn [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {n m : ℕ} (hn : 1 ≤ n)
    (G : MvPolynomial (Fin 2) L)
    (hG_int : ∀ m, HasValGe v (G.coeff m) 0)
    (hG0 : MvPolynomial.eval 0 G ≠ 0 ∧ addVal v (MvPolynomial.eval 0 G) = 0)
    (W : Fin m → Wn p n (Localization.Away (MvPolynomial.X 0 * G))) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (hx_ne : x ≠ 0) (_ : HasValGt v x 0) (_ : HasValGt v y 0)
        (hG_ne : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin m, WnEq p n
          (mvPolyLocWnEval p (W i)
            (show MvPolynomial.eval ![x, y] (MvPolynomial.X 0 * G) ≠ 0 by
              rw [map_mul, MvPolynomial.eval_X]; exact mul_ne_zero hx_ne hG_ne)) (ξ i) := by
  classical
  -- Split into `y ≠ 0` (`k = 2` Tropical Engine) and `y = 0` (`k = 1` Tropical Engine)!
  let D2 : Set (Fin 2 → L) := {q : Fin 2 → L | q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ HasValGt v (q 0) 0 ∧ HasValGt v (q 1) 0}
  have hD2_nz : ∀ q ∈ D2, ∀ j : Fin 2, q j ≠ 0 := fun q hq j => by fin_cases j <;> [exact hq.1; exact hq.2.1]
  have hD2_gt : ∀ q ∈ D2, ∀ j : Fin 2, q j ≠ 0 ∧ HasValGt v (q j) 0 := fun q hq j => by
    fin_cases j <;> [exact ⟨hq.1, hq.2.2.1⟩; exact ⟨hq.2.1, hq.2.2.2⟩]
  have hD2_valInv : ∀ q₀ ∈ D2, ∀ q : Fin 2 → L,
      (∀ j : Fin 2, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D2 := fun q₀ hq₀ q hb => by
    have hi : ∀ j : Fin 2, q j ≠ 0 ∧ addVal v (q j) = addVal v (q₀ j) := fun j => by
      have hrew : q j = q₀ j + (q j - q₀ j) := by ring
      rw [hrew]; exact addVal_add_eq_of_hasValGt v (hD2_nz q₀ hq₀ j) (hb j)
    exact ⟨(hi 0).1, (hi 1).1, Or.inr (by rw [(hi 0).2]; exact hq₀.2.2.1.resolve_left hq₀.1),
      Or.inr (by rw [(hi 1).2]; exact hq₀.2.2.2.resolve_left hq₀.2.1)⟩
  have hdom2 : IsTermwiseMonomialDom v (mvPolyToLaurent (MvPolynomial.X 0 * G)) D2 := by
    rw [map_mul]
    have hX0 : mvPolyToLaurent (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L) =
        AddMonoidAlgebra.single (Pi.single 0 (1 : ℤ)) (1 : L) := by
      dsimp only [mvPolyToLaurent]; rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
    rw [hX0]
    exact isTermwiseMonomialDom_mul v (isTermwiseMonomialDom_single v one_ne_zero _ D2)
      (isTermwiseMonomialDom_unit_const_ball v G hG_int hG0 D2 hD2_gt)
  let W2 : Fin m → Wn p n (Localization.Away (mvPolyToLaurent (MvPolynomial.X 0 * G))) := fun i =>
    wnMap p n (mvPolyLocToLaurent (MvPolynomial.X 0 * G)) (W i)
  have h2 := mvRat_tropical_monomial_dom_finite_union_cosets_Wn v p hHensel hNontriv hFinRes hn D2 hD2_nz hD2_valInv
    hdom2 W2
  -- `y = 0` slice: `ψ := ![X 0, 0]`, `G1 := bind₁ ψ G`, denominator `X 0 * G1`!
  let D1 : Set (Fin 1 → L) := {q : Fin 1 → L | q 0 ≠ 0 ∧ HasValGt v (q 0) 0}
  have hD1_nz : ∀ q ∈ D1, ∀ j : Fin 1, q j ≠ 0 := fun q hq j => by rw [Subsingleton.elim j 0]; exact hq.1
  have hD1_gt : ∀ q ∈ D1, ∀ j : Fin 1, q j ≠ 0 ∧ HasValGt v (q j) 0 := fun q hq j => by
    rw [Subsingleton.elim j 0]; exact hq
  have hD1_valInv : ∀ q₀ ∈ D1, ∀ q : Fin 1 → L,
      (∀ j : Fin 1, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D1 := fun q₀ hq₀ q hb => by
    have hrew : q 0 = q₀ 0 + (q 0 - q₀ 0) := by ring
    have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hq₀.1 (hb 0)
    rw [← hrew] at hne hval
    exact ⟨hne, Or.inr (by rw [hval]; exact hq₀.2.resolve_left hq₀.1)⟩
  let ψ : Fin 2 → MvPolynomial (Fin 1) L := ![MvPolynomial.X 0, 0]
  let G1 : MvPolynomial (Fin 1) L := MvPolynomial.bind₁ ψ G
  have hG1_int : ∀ d : Fin 1 →₀ ℕ, HasValGe v (G1.coeff d) 0 := by
    have hmul_int : ∀ (A B : MvPolynomial (Fin 1) L),
        (∀ d, HasValGe v (A.coeff d) 0) → (∀ d, HasValGe v (B.coeff d) 0) →
        ∀ d, HasValGe v ((A * B).coeff d) 0 := fun A B hA hB d => by
      rw [MvPolynomial.coeff_mul]; apply hasValGe_sum; intro x _
      have hm := CoupledAS.hasValGe_mul v (hA x.1) (hB x.2); rwa [add_zero] at hm
    have hpow_int : ∀ (A : MvPolynomial (Fin 1) L) (k : ℕ),
        (∀ d, HasValGe v (A.coeff d) 0) → ∀ d, HasValGe v ((A ^ k).coeff d) 0 := fun A k hA => by
      induction k with
      | zero =>
        intro d; rw [pow_zero, MvPolynomial.coeff_one]; split_ifs
        · exact Or.inr (le_of_eq (addVal_one v).symm)
        · exact Or.inl rfl
      | succ k ihk => rw [pow_succ]; exact hmul_int _ _ ihk hA
    have hψ_int : ∀ (i : Fin 2) (d : Fin 1 →₀ ℕ), HasValGe v ((ψ i).coeff d) 0 := fun i d => by
      fin_cases i
      · change HasValGe v ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) L).coeff d) 0
        rw [MvPolynomial.coeff_X]; split_ifs
        · exact Or.inr (le_of_eq (addVal_one v).symm)
        · exact Or.inl rfl
      · simp [ψ, HasValGe]
    intro d; dsimp only [G1]; rw [G.as_sum, map_sum, MvPolynomial.coeff_sum]
    apply hasValGe_sum; intro m _
    rw [MvPolynomial.bind₁_monomial, MvPolynomial.coeff_C_mul]
    have hpr : ∀ d', HasValGe v ((m.prod fun i k => ψ i ^ k).coeff d') 0 := by
      rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
      exact hmul_int _ _ (hpow_int _ _ (hψ_int 0)) (hpow_int _ _ (hψ_int 1))
    have hm := CoupledAS.hasValGe_mul v (hG_int m) (hpr d); rwa [add_zero] at hm
  have hG1_0 : MvPolynomial.eval 0 G1 ≠ 0 ∧ addVal v (MvPolynomial.eval 0 G1) = 0 := by
    have hev : MvPolynomial.eval 0 G1 = MvPolynomial.eval 0 G := by
      dsimp only [G1]; change MvPolynomial.eval₂Hom (RingHom.id L) 0 (MvPolynomial.bind₁ ψ G) = _
      rw [MvPolynomial.eval₂Hom_bind₁]
      have hfn : (fun i : Fin 2 => MvPolynomial.eval₂Hom (RingHom.id L) 0 (ψ i)) = 0 := by
        funext i; fin_cases i <;> simp [ψ]
      rw [hfn]; rfl
    rwa [hev]
  have hdom1 : IsTermwiseMonomialDom v (mvPolyToLaurent (MvPolynomial.X 0 * G1)) D1 := by
    rw [map_mul]
    have hX0 : mvPolyToLaurent (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) L) =
        AddMonoidAlgebra.single (Pi.single 0 (1 : ℤ)) (1 : L) := by
      dsimp only [mvPolyToLaurent]; rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
    rw [hX0]
    exact isTermwiseMonomialDom_mul v (isTermwiseMonomialDom_single v one_ne_zero _ D1)
      (isTermwiseMonomialDom_unit_const_ball v G1 hG1_int hG1_0 D1 hD1_gt)
  have hdiv1 : MvPolynomial.bind₁ ψ (MvPolynomial.X 0 * G) * 1 = (MvPolynomial.X 0 * G1) ^ 1 := by
    rw [mul_one, pow_one, map_mul, MvPolynomial.bind₁_X_right]; rfl
  let W1 : Fin m → Wn p n (Localization.Away (mvPolyToLaurent (MvPolynomial.X 0 * G1))) := fun i =>
    wnMap p n ((mvPolyLocToLaurent (MvPolynomial.X 0 * G1)).comp
      (mvPolyLocPullback ψ (MvPolynomial.X 0 * G) (MvPolynomial.X 0 * G1) 1 1 hdiv1)) (W i)
  have h1 := mvRat_tropical_monomial_dom_finite_union_cosets_Wn v p hHensel hNontriv hFinRes hn D1 hD1_nz hD1_valInv
    hdom1 W1
  have hunion := isFiniteUnionAffineCosetsWn_or p h2 h1
  refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hunion
  constructor
  · rintro (⟨q, hqD, hsol⟩ | ⟨q, hqD, hsol⟩)
    · have hq_eta : q = ![q 0, q 1] := by funext j; fin_cases j <;> rfl
      have hGL := mvLaurentEval_ne_zero_of_termwiseDom v hdom2 hqD (hD2_nz q hqD)
      have hXG_ne : MvPolynomial.eval ![q 0, q 1] (MvPolynomial.X 0 * G) ≠ 0 := by
        rw [← hq_eta, ← mvLaurentEval_mvPolyToLaurent _ (hD2_nz q hqD)]; exact hGL
      have hG_ne : MvPolynomial.eval ![q 0, q 1] G ≠ 0 := by
        rw [map_mul, MvPolynomial.eval_X] at hXG_ne; exact right_ne_zero_of_mul hXG_ne
      refine ⟨q 0, q 1, hqD.1, hqD.2.2.1, hqD.2.2.2, hG_ne, fun i => ?_⟩
      have hev : mvLaurentLocWnEval p (W2 i) (hD2_nz q hqD) hGL = mvPolyLocWnEval p (W i) hXG_ne := by
        ext j; rw [coeff_mvLaurentLocWnEval, coeff_mvPolyLocWnEval]
        dsimp only [W2]; rw [coeff_wnMap]
        rw [mvLaurentLocEvalHom_polyToLaurent (MvPolynomial.X 0 * G) q (hD2_nz q hqD) (by rwa [hq_eta]) hGL]
        have hcongr : ∀ (a b : Fin 2 → L) (ha : MvPolynomial.eval a (MvPolynomial.X 0 * G) ≠ 0)
            (hb : MvPolynomial.eval b (MvPolynomial.X 0 * G) ≠ 0), a = b →
            mvPolyLocEvalHom a ha ((W i).coeff j) = mvPolyLocEvalHom b hb ((W i).coeff j) := by
          rintro a _ ha hb rfl; rfl
        exact hcongr _ _ _ _ hq_eta
      rw [← hev]; convert hsol i
    · have hGL := mvLaurentEval_ne_zero_of_termwiseDom v hdom1 hqD (hD1_nz q hqD)
      have hXG1_ne : MvPolynomial.eval q (MvPolynomial.X 0 * G1) ≠ 0 := by
        rwa [← mvLaurentEval_mvPolyToLaurent _ (hD1_nz q hqD)]
      have hfn : (fun s : Fin 2 => MvPolynomial.eval q (ψ s)) = ![q 0, 0] := by
        funext s; fin_cases s <;> simp [ψ]
      have hG_ev : MvPolynomial.eval q G1 = MvPolynomial.eval ![q 0, 0] G := by
        dsimp only [G1]; change MvPolynomial.eval₂Hom (RingHom.id L) q (MvPolynomial.bind₁ ψ G) = _
        rw [MvPolynomial.eval₂Hom_bind₁]
        have hfn' : (fun s : Fin 2 => MvPolynomial.eval₂Hom (RingHom.id L) q (ψ s)) = ![q 0, 0] := hfn
        rw [hfn']; rfl
      have hG_ne : MvPolynomial.eval ![q 0, 0] G ≠ 0 := by
        rw [map_mul, MvPolynomial.eval_X, hG_ev] at hXG1_ne; exact right_ne_zero_of_mul hXG1_ne
      refine ⟨q 0, 0, hqD.1, hqD.2, Or.inl rfl, hG_ne, fun i => ?_⟩
      have hXG_ne : MvPolynomial.eval ![q 0, 0] (MvPolynomial.X 0 * G) ≠ 0 := by
        rw [map_mul, MvPolynomial.eval_X]; exact mul_ne_zero hqD.1 hG_ne
      have hev : mvLaurentLocWnEval p (W1 i) (hD1_nz q hqD) hGL = mvPolyLocWnEval p (W i) hXG_ne := by
        ext j; rw [coeff_mvLaurentLocWnEval, coeff_mvPolyLocWnEval]
        dsimp only [W1]; rw [coeff_wnMap, RingHom.comp_apply,
          mvLaurentLocEvalHom_polyToLaurent (MvPolynomial.X 0 * G1) q (hD1_nz q hqD) hXG1_ne hGL,
          mvPolyLocEvalHom_pullback ψ (MvPolynomial.X 0 * G) (MvPolynomial.X 0 * G1) 1 1 hdiv1 q hXG1_ne
            (by rwa [hfn])]
        have hcongr : ∀ (a b : Fin 2 → L) (ha : MvPolynomial.eval a (MvPolynomial.X 0 * G) ≠ 0)
            (hb : MvPolynomial.eval b (MvPolynomial.X 0 * G) ≠ 0), a = b →
            mvPolyLocEvalHom a ha ((W i).coeff j) = mvPolyLocEvalHom b hb ((W i).coeff j) := by
          rintro a _ ha hb rfl; rfl
        exact hcongr _ _ _ _ hfn
      rw [← hev]; convert hsol i
  · rintro ⟨x, y, hx_ne, hx, hy, hG_ne, hsol⟩
    by_cases hy0 : y = 0
    · subst hy0; right
      let q : Fin 1 → L := ![x]
      have hqD : q ∈ D1 := ⟨hx_ne, hx⟩
      have hGL := mvLaurentEval_ne_zero_of_termwiseDom v hdom1 hqD (hD1_nz q hqD)
      have hXG1_ne : MvPolynomial.eval q (MvPolynomial.X 0 * G1) ≠ 0 := by
        rwa [← mvLaurentEval_mvPolyToLaurent _ (hD1_nz q hqD)]
      have hfn : (fun s : Fin 2 => MvPolynomial.eval q (ψ s)) = ![x, 0] := by
        funext s; fin_cases s <;> simp [ψ, q]
      have hXG_ne : MvPolynomial.eval ![x, 0] (MvPolynomial.X 0 * G) ≠ 0 := by
        rw [map_mul, MvPolynomial.eval_X]; exact mul_ne_zero hx_ne hG_ne
      refine ⟨q, hqD, fun i => ?_⟩
      have hev : mvLaurentLocWnEval p (W1 i) (hD1_nz q hqD) hGL = mvPolyLocWnEval p (W i) hXG_ne := by
        ext j; rw [coeff_mvLaurentLocWnEval, coeff_mvPolyLocWnEval]
        dsimp only [W1]; rw [coeff_wnMap, RingHom.comp_apply,
          mvLaurentLocEvalHom_polyToLaurent (MvPolynomial.X 0 * G1) q (hD1_nz q hqD) hXG1_ne hGL,
          mvPolyLocEvalHom_pullback ψ (MvPolynomial.X 0 * G) (MvPolynomial.X 0 * G1) 1 1 hdiv1 q hXG1_ne
            (by rwa [hfn])]
        have hcongr : ∀ (a b : Fin 2 → L) (ha : MvPolynomial.eval a (MvPolynomial.X 0 * G) ≠ 0)
            (hb : MvPolynomial.eval b (MvPolynomial.X 0 * G) ≠ 0), a = b →
            mvPolyLocEvalHom a ha ((W i).coeff j) = mvPolyLocEvalHom b hb ((W i).coeff j) := by
          rintro a _ ha hb rfl; rfl
        exact hcongr _ _ _ _ hfn
      convert hsol i using 1
    · left
      let q : Fin 2 → L := ![x, y]
      have hqD : q ∈ D2 := ⟨hx_ne, hy0, hx, hy⟩
      have hGL := mvLaurentEval_ne_zero_of_termwiseDom v hdom2 hqD (hD2_nz q hqD)
      have hXG_ne : MvPolynomial.eval ![x, y] (MvPolynomial.X 0 * G) ≠ 0 := by
        rw [map_mul, MvPolynomial.eval_X]; exact mul_ne_zero hx_ne hG_ne
      refine ⟨q, hqD, fun i => ?_⟩
      have hev : mvLaurentLocWnEval p (W2 i) (hD2_nz q hqD) hGL = mvPolyLocWnEval p (W i) hXG_ne := by
        ext j; rw [coeff_mvLaurentLocWnEval, coeff_mvPolyLocWnEval]
        dsimp only [W2]; rw [coeff_wnMap]
        exact mvLaurentLocEvalHom_polyToLaurent (MvPolynomial.X 0 * G) q (hD2_nz q hqD) hXG_ne hGL ((W i).coeff j)
      convert hsol i using 1

/-- Helper: translating an integral 2-var polynomial `G ∈ 𝒪_L[X, Y]` by `(x₀, y₀) ∈ 𝒪_L²` preserves integrality! -/
lemma mvPoly2_shift_int (G : MvPolynomial (Fin 2) L) (hG_int : ∀ m, HasValGe v (G.coeff m) 0)
    {x₀ y₀ : L} (hx₀ : HasValGe v x₀ 0) (hy₀ : HasValGe v y₀ 0) :
    ∀ m : Fin 2 →₀ ℕ, HasValGe v ((MvPolynomial.bind₁
      ![MvPolynomial.C x₀ + MvPolynomial.X (0 : Fin 2),
        MvPolynomial.C y₀ + MvPolynomial.X (1 : Fin 2)] G).coeff m) 0 := by
  have hmul_int : ∀ (A B : MvPolynomial (Fin 2) L),
      (∀ d, HasValGe v (A.coeff d) 0) → (∀ d, HasValGe v (B.coeff d) 0) →
      ∀ d, HasValGe v ((A * B).coeff d) 0 := fun A B hA hB d => by
    rw [MvPolynomial.coeff_mul]; apply hasValGe_sum; intro x _
    have hm := CoupledAS.hasValGe_mul v (hA x.1) (hB x.2); rwa [add_zero] at hm
  have hpow_int : ∀ (A : MvPolynomial (Fin 2) L) (k : ℕ),
      (∀ d, HasValGe v (A.coeff d) 0) → ∀ d, HasValGe v ((A ^ k).coeff d) 0 := fun A k hA => by
    induction k with
    | zero =>
      intro d; rw [pow_zero, MvPolynomial.coeff_one]; split_ifs
      · exact Or.inr (le_of_eq (addVal_one v).symm)
      · exact Or.inl rfl
    | succ k ihk => rw [pow_succ]; exact hmul_int _ _ ihk hA
  have hlin_int : ∀ (c : L) (hc : HasValGe v c 0) (idx : Fin 2) (d : Fin 2 →₀ ℕ),
      HasValGe v ((MvPolynomial.C c + MvPolynomial.X idx).coeff d) 0 := fun c hc idx d => by
    change HasValGe v ((MvPolynomial.C c).coeff d + (MvPolynomial.X idx).coeff d) 0
    rw [MvPolynomial.coeff_C, MvPolynomial.coeff_X]
    apply CoupledAS.hasValGe_add v
    · split_ifs
      · exact hc
      · exact Or.inl rfl
    · split_ifs
      · exact Or.inr (le_of_eq (addVal_one v).symm)
      · exact Or.inl rfl
  intro m; rw [G.as_sum, map_sum, MvPolynomial.coeff_sum]
  apply hasValGe_sum; intro d _
  rw [MvPolynomial.bind₁_monomial, MvPolynomial.coeff_C_mul]
  have hpr_eq : (∏ i ∈ d.support,
      (![MvPolynomial.C x₀ + MvPolynomial.X (0 : Fin 2),
         MvPolynomial.C y₀ + MvPolynomial.X (1 : Fin 2)] i) ^ d i) =
      (MvPolynomial.C x₀ + MvPolynomial.X (0 : Fin 2)) ^ d 0 *
      (MvPolynomial.C y₀ + MvPolynomial.X (1 : Fin 2)) ^ d 1 := by
    change (d.prod fun i k => (![MvPolynomial.C x₀ + MvPolynomial.X (0 : Fin 2),
      MvPolynomial.C y₀ + MvPolynomial.X (1 : Fin 2)] i) ^ k) = _
    rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]; rfl
  rw [hpr_eq]
  have hpr := hmul_int _ _ (hpow_int _ (d 0) (hlin_int x₀ hx₀ 0)) (hpow_int _ (d 1) (hlin_int y₀ hy₀ 1)) m
  have hm := CoupledAS.hasValGe_mul v (hG_int d) hpr; rwa [add_zero] at hm

/-- **THEOREM 3E (SWEEPING INTEGRAL SMOOTH-CURVE BOX $W_n$ THEOREM — ARBITRARY DEGREE `d`, ALL `n ≥ 1`, ALL `p ≥ 2`!):**
For **EVERY** integral polynomial `G ∈ 𝒪_L[X, Y]` of **ARBITRARY** degree/genus that is residually
smooth on `𝒪_L²` (at every residue root `(x₀, y₀) ∈ 𝒪_L²` with `G(x₀, y₀) ∈ 𝔪_L`, either
`∂_Y G(x₀, y₀) ∈ 𝒪_Lˣ` or `∂_X G(x₀, y₀) ∈ 𝒪_Lˣ`), and **EVERY** rational Witt tuple
`W : Fin m → Wn p n (Localization.Away G)`:
under `PerfectRing L p`, `IsHenselianVal v`, `hHensel`, `hNontriv`, `hFinResidue`, the joint
$W_n$-image of `W` on the ENTIRE integral box `{(x, y) ∈ 𝒪_L² | G(x, y) ≠ 0}` is a
**FINITE UNION OF AFFINE `ℤ/p^nℤ`-COSETS**! -/
theorem rat2_smooth_integral_box_finite_union_cosets_Wn [PerfectRing L p]
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n m : ℕ} (hn : 1 ≤ n)
    (G : MvPolynomial (Fin 2) L)
    (hG_int : ∀ m, HasValGe v (G.coeff m) 0)
    (hSmooth : ∀ x₀ y₀ : L, HasValGe v x₀ 0 → HasValGe v y₀ 0 →
      HasValGt v (MvPolynomial.eval ![x₀, y₀] G) 0 →
      let Gs : MvPolynomial (Fin 2) L :=
        MvPolynomial.bind₁ ![MvPolynomial.C x₀ + MvPolynomial.X (0 : Fin 2),
          MvPolynomial.C y₀ + MvPolynomial.X (1 : Fin 2)] G
      (Gs.coeff (Finsupp.single 1 1) ≠ 0 ∧ addVal v (Gs.coeff (Finsupp.single 1 1)) = 0) ∨
      (Gs.coeff (Finsupp.single 0 1) ≠ 0 ∧ addVal v (Gs.coeff (Finsupp.single 0 1)) = 0))
    (W : Fin m → Wn p n (Localization.Away G)) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (_ : HasValGe v x 0) (_ : HasValGe v y 0) (hG_ne : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W i) hG_ne) (ξ i) := by
  classical
  have hFinRes := hFinResidue_imp_hFinRes v p hHensel hFinResidue
  obtain ⟨R, hR_int, hR_cov⟩ := hFinResidue
  have hbox_cell : ∀ ab ∈ R ×ˢ R,
      IsFiniteUnionAffineCosetsWn p fun ξ =>
        ∃ (x y : L) (hx : HasValGt v (x - ab.1) 0) (hy : HasValGt v (y - ab.2) 0)
          (hG_ne : MvPolynomial.eval ![x, y] G ≠ 0),
          ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W i) hG_ne) (ξ i) := by
    intro ab hab
    have ha_int : HasValGe v ab.1 0 := hR_int ab.1 (Finset.mem_product.mp hab).1
    have hb_int : HasValGe v ab.2 0 := hR_int ab.2 (Finset.mem_product.mp hab).2
    let ψ : Fin 2 → MvPolynomial (Fin 2) L :=
      ![MvPolynomial.C ab.1 + MvPolynomial.X (0 : Fin 2), MvPolynomial.C ab.2 + MvPolynomial.X (1 : Fin 2)]
    let Gs : MvPolynomial (Fin 2) L := MvPolynomial.bind₁ ψ G
    have hGs_int : ∀ d, HasValGe v (Gs.coeff d) 0 := mvPoly2_shift_int v G hG_int ha_int hb_int
    have hGs_ev : ∀ u w : L, MvPolynomial.eval ![u, w] Gs = MvPolynomial.eval ![ab.1 + u, ab.2 + w] G := fun u w => by
      dsimp only [Gs]; change MvPolynomial.eval₂Hom (RingHom.id L) ![u, w] (MvPolynomial.bind₁ ψ G) = _
      rw [MvPolynomial.eval₂Hom_bind₁]
      have hfn : (fun s : Fin 2 => MvPolynomial.eval₂Hom (RingHom.id L) ![u, w] (ψ s)) = ![ab.1 + u, ab.2 + w] := by
        funext s; fin_cases s <;> simp [ψ]
      rw [hfn]; rfl
    have hGs_0 : MvPolynomial.eval 0 Gs = MvPolynomial.eval ![ab.1, ab.2] G := by
      have h0 : (0 : Fin 2 → L) = ![0, 0] := by funext s; fin_cases s <;> rfl
      rw [h0, hGs_ev, add_zero, add_zero]
    have hdiv : MvPolynomial.bind₁ ψ G * 1 = Gs ^ 1 := by rw [mul_one, pow_one]
    let Ws : Fin m → Wn p n (Localization.Away Gs) := fun i =>
      wnMap p n (mvPolyLocPullback ψ G Gs 1 1 hdiv) (W i)
    have hball_Gs : IsFiniteUnionAffineCosetsWn p fun ξ =>
        ∃ (u w : L) (hu : HasValGt v u 0) (hw : HasValGt v w 0) (hGs_ne : MvPolynomial.eval ![u, w] Gs ≠ 0),
          ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (Ws i) hGs_ne) (ξ i) := by
      by_cases hroot : HasValGt v (MvPolynomial.eval ![ab.1, ab.2] G) 0
      · rcases hSmooth ab.1 ab.2 ha_int hb_int hroot with hu1 | hu0
        · exact rat2_hensel_smooth_full_ball_finite_union_cosets_Wn v p hHenselVal hHensel hNontriv hFinRes
            hn Gs hGs_int (by rwa [hGs_0]) hu1 Ws
        · exact rat2_hensel_smooth_full_ball_swap_finite_union_cosets_Wn v p hHenselVal hHensel hNontriv hFinRes
            hn Gs hGs_int (by rwa [hGs_0]) hu0 Ws
      · have hne0 : MvPolynomial.eval 0 Gs ≠ 0 := fun h0 => hroot (by rw [← hGs_0]; exact Or.inl h0)
        have hge0 : HasValGe v (MvPolynomial.eval 0 Gs) 0 := by
          rw [MvPolynomial.eval_zero]; exact hGs_int 0
        have hval0 : addVal v (MvPolynomial.eval 0 Gs) = 0 :=
          le_antisymm (not_lt.mp fun hgt => hroot (by rw [← hGs_0]; exact Or.inr hgt)) (hge0.resolve_left hne0)
        exact rat2_unit_const_ball_finite_union_cosets_Wn v p hHensel hNontriv hFinRes hn Gs hGs_int ⟨hne0, hval0⟩ Ws
    refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hball_Gs
    have hWs_ev : ∀ (u w : L) (hGs_ne : MvPolynomial.eval ![u, w] Gs ≠ 0)
        (hG_ne : MvPolynomial.eval ![ab.1 + u, ab.2 + w] G ≠ 0) (i : Fin m),
        mvPolyLocWnEval p (Ws i) hGs_ne = mvPolyLocWnEval p (W i) hG_ne := fun u w hGs_ne hG_ne i => by
      have hfn : (fun s : Fin 2 => MvPolynomial.eval ![u, w] (ψ s)) = ![ab.1 + u, ab.2 + w] := by
        funext s; fin_cases s <;> simp [ψ]
      ext j; rw [coeff_mvPolyLocWnEval, coeff_mvPolyLocWnEval]
      dsimp only [Ws]; rw [coeff_wnMap]
      rw [mvPolyLocEvalHom_pullback ψ G Gs 1 1 hdiv ![u, w] hGs_ne (by rwa [hfn])]
      have hcongr : ∀ (a b : Fin 2 → L) (ha : MvPolynomial.eval a G ≠ 0) (hb : MvPolynomial.eval b G ≠ 0),
          a = b → mvPolyLocEvalHom a ha ((W i).coeff j) = mvPolyLocEvalHom b hb ((W i).coeff j) := by
        rintro a _ ha hb rfl; rfl
      exact hcongr _ _ _ _ hfn
    constructor
    · rintro ⟨u, w, hu, hw, hGs_ne, hsol⟩
      have hG_ne : MvPolynomial.eval ![ab.1 + u, ab.2 + w] G ≠ 0 := by rwa [← hGs_ev]
      refine ⟨ab.1 + u, ab.2 + w, by simpa using hu, by simpa using hw, hG_ne, fun i => ?_⟩
      rw [← hWs_ev u w hGs_ne hG_ne i]; exact hsol i
    · rintro ⟨x, y, hx, hy, hG_ne, hsol⟩
      have hGs_ne : MvPolynomial.eval ![x - ab.1, y - ab.2] Gs ≠ 0 := by
        rw [hGs_ev, add_sub_cancel, add_sub_cancel]; exact hG_ne
      refine ⟨x - ab.1, y - ab.2, hx, hy, hGs_ne, fun i => ?_⟩
      have hG_ne' : MvPolynomial.eval ![ab.1 + (x - ab.1), ab.2 + (y - ab.2)] G ≠ 0 := by
        simpa [add_sub_cancel] using hG_ne
      rw [hWs_ev (x - ab.1) (y - ab.2) hGs_ne hG_ne' i]
      have hcongr : ∀ (a b : Fin 2 → L) (ha : MvPolynomial.eval a G ≠ 0) (hb : MvPolynomial.eval b G ≠ 0),
          a = b → mvPolyLocWnEval p (W i) ha = mvPolyLocWnEval p (W i) hb := by rintro a _ ha hb rfl; rfl
      rw [hcongr _ _ hG_ne' hG_ne (by simp [add_sub_cancel])]; exact hsol i
  have hbi := isFiniteUnionAffineCosetsWn_biUnion p (R ×ˢ R) _ hbox_cell
  refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hbi
  constructor
  · rintro ⟨ab, hab, x, y, hx, hy, hG_ne, hsol⟩
    have hx_ge : HasValGe v x 0 := by
      have hrew : x = ab.1 + (x - ab.1) := by ring
      rw [hrew]; exact CoupledAS.hasValGe_add v (hR_int ab.1 (Finset.mem_product.mp hab).1) (hasValGt_imp_hasValGe v hx)
    have hy_ge : HasValGe v y 0 := by
      have hrew : y = ab.2 + (y - ab.2) := by ring
      rw [hrew]; exact CoupledAS.hasValGe_add v (hR_int ab.2 (Finset.mem_product.mp hab).2) (hasValGt_imp_hasValGe v hy)
    exact ⟨x, y, hx_ge, hy_ge, hG_ne, hsol⟩
  · rintro ⟨x, y, hx, hy, hG_ne, hsol⟩
    obtain ⟨a, ha, hxa⟩ := hR_cov x hx
    obtain ⟨b, hb, hyb⟩ := hR_cov y hy
    exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, x, y, hxa, hyb, hG_ne, hsol⟩

end HenselSmoothEngine

/-! ## Section 4: Sweeping Global 2-Variable Fixed-Denominator Rational $W_n$ Classifications & Sharp Perfect/Imperfect Contrast (Target 4B) -/

section GlobalBivarWn

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p]

/-! ### 4.0 Reusable Laurent-Chart & Monomial-Dominance Toolkit -/

omit [CharP L p] v in
lemma mvPolyLocWnEval_congr {k n : ℕ} {G : MvPolynomial (Fin k) L} (w : Wn p n (Localization.Away G))
    {u₁ u₂ : Fin k → L} (hu₁ : MvPolynomial.eval u₁ G ≠ 0) (hu₂ : MvPolynomial.eval u₂ G ≠ 0)
    (heq : u₁ = u₂) : mvPolyLocWnEval p w hu₁ = mvPolyLocWnEval p w hu₂ := by
  subst heq; rfl

lemma mvLaurent_single_add {k : ℕ} (q : Fin k → ℤ) (a b : L) :
    (AddMonoidAlgebra.single q a : MvLaurent k L) + AddMonoidAlgebra.single q b =
      AddMonoidAlgebra.single q (a + b) := by
  ext r; rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
    AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp

lemma mvLaurent_single_neg {k : ℕ} (q : Fin k → ℤ) (a : L) :
    -(AddMonoidAlgebra.single q a : MvLaurent k L) = AddMonoidAlgebra.single q (-a) := by
  ext r; rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, AddMonoidAlgebra.coeff_single,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp

lemma mvLaurent_single_zero {k : ℕ} (q : Fin k → ℤ) :
    (AddMonoidAlgebra.single q (0 : L) : MvLaurent k L) = 0 := by
  ext r; rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_zero, Finsupp.single_zero, Finsupp.zero_apply]

/-- Exact coefficient of `single q₀ a * f` in `MvLaurent k L`. -/
lemma mvLaurent_coeff_single_mul {k : ℕ} (q₀ : Fin k → ℤ) (a : L) (f : MvLaurent k L) (q : Fin k → ℤ) :
    (AddMonoidAlgebra.single q₀ a * f).coeff q = a * f.coeff (q - q₀) := by
  classical
  by_cases ha : a = 0
  · subst ha
    rw [mvLaurent_single_zero, zero_mul, zero_mul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  · rw [AddMonoidAlgebra.coeff_mul]; unfold Finsupp.sum
    have hsup : (AddMonoidAlgebra.single q₀ a : MvLaurent k L).coeff.support = {q₀} := by
      rw [AddMonoidAlgebra.coeff_single]
      ext r; simp only [Finsupp.mem_support_iff, Finsupp.single_apply, Finset.mem_singleton]
      by_cases hr : q₀ = r
      · subst hr; simp [ha]
      · simp [hr, Ne.symm hr]
    rw [hsup, Finset.sum_singleton, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    dsimp only
    by_cases hmem : q - q₀ ∈ f.coeff.support
    · rw [Finset.sum_eq_single (q - q₀)]
      · have hq : q₀ + (q - q₀) = q := by abel
        simp only [hq, ↓reduceIte]
      · intro r _ hne
        have hne' : q₀ + r ≠ q := fun heq => hne (by rw [← heq]; abel)
        simp only [hne', ↓reduceIte]
      · intro h; exact (h hmem).elim
    · rw [Finsupp.notMem_support_iff.mp hmem, mul_zero]
      apply Finset.sum_eq_zero; intro r _
      have hne' : q₀ + r ≠ q := fun heq => hmem (by
        have : q - q₀ = r := by rw [← heq]; abel
        rwa [this])
      simp only [hne', ↓reduceIte]

/-- **Universal Sum-of-Monomials Dominance Lemma:**
If `c₁ ≠ 0` and EVERY term `(q_s, c_s)` (`s ∈ S`) has `HasValGt v (c_s) (addVal v c₁ + dot q₁ - dot q_s)` on `D`,
then `single q₁ c₁ + ∑ s ∈ S, single q_s c_s` is `IsTermwiseMonomialDom` on `D`! -/
lemma isTermwiseMonomialDom_single_add_sum {k : ℕ} {ι : Type*} (S : Finset ι)
    (c₁ : L) (hc₁ : c₁ ≠ 0) (q₁ : Fin k → ℤ) (c : ι → L) (q : ι → Fin k → ℤ)
    (D : Set (Fin k → L))
    (hgt : ∀ x ∈ D, ∀ s ∈ S,
      HasValGt v (c s) (addVal v c₁ + mvLaurentDotR q₁ (fun j => addVal v (x j)) -
        mvLaurentDotR (q s) (fun j => addVal v (x j)))) :
    IsTermwiseMonomialDom v
      (AddMonoidAlgebra.single q₁ c₁ + ∑ s ∈ S, AddMonoidAlgebra.single (q s) (c s)) D := by
  classical
  let R_sum : MvLaurent k L := ∑ s ∈ S, AddMonoidAlgebra.single (q s) (c s)
  let Δ : MvLaurent k L := AddMonoidAlgebra.single (-q₁) c₁⁻¹ * R_sum
  refine ⟨c₁, q₁, Δ, hc₁, ?_, ?_⟩
  · dsimp only [Δ, R_sum]
    have hmul : AddMonoidAlgebra.single q₁ c₁ * AddMonoidAlgebra.single (-q₁) c₁⁻¹ = (1 : MvLaurent k L) := by
      rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_inv_cancel₀ hc₁, ← AddMonoidAlgebra.one_def]
    calc AddMonoidAlgebra.single q₁ c₁ + ∑ s ∈ S, AddMonoidAlgebra.single (q s) (c s)
        = AddMonoidAlgebra.single q₁ c₁ + 1 * ∑ s ∈ S, AddMonoidAlgebra.single (q s) (c s) := by rw [one_mul]
      _ = AddMonoidAlgebra.single q₁ c₁ +
          (AddMonoidAlgebra.single q₁ c₁ * AddMonoidAlgebra.single (-q₁) c₁⁻¹) *
            ∑ s ∈ S, AddMonoidAlgebra.single (q s) (c s) := by rw [hmul]
      _ = AddMonoidAlgebra.single q₁ c₁ *
          (1 + AddMonoidAlgebra.single (-q₁) c₁⁻¹ * ∑ s ∈ S, AddMonoidAlgebra.single (q s) (c s)) := by ring
  · intro x hx r hr
    have hr_ne : Δ.coeff r ≠ 0 := Finsupp.mem_support_iff.mp hr
    have hΔ_r : Δ.coeff r = c₁⁻¹ * R_sum.coeff (r + q₁) := by
      dsimp only [Δ]
      rw [mvLaurent_coeff_single_mul]; congr 2; abel
    rw [hΔ_r] at hr_ne ⊢
    have hR_ne : R_sum.coeff (r + q₁) ≠ 0 := right_ne_zero_of_mul hr_ne
    have hcoeff_sum : ∀ (T : Finset ι) (g : ι → MvLaurent k L) (e : Fin k → ℤ),
        (∑ s ∈ T, g s).coeff e = ∑ s ∈ T, (g s).coeff e := fun T g e => by
      induction T using Finset.induction_on with
      | empty => simp
      | insert a T ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change (g a).coeff e + (∑ s ∈ T, g s).coeff e = _
        rw [ih]
    have hR_gt : HasValGt v (R_sum.coeff (r + q₁))
        (addVal v c₁ + mvLaurentDotR q₁ (fun j => addVal v (x j)) -
          mvLaurentDotR (r + q₁) (fun j => addVal v (x j))) := by
      dsimp only [R_sum]; rw [hcoeff_sum]
      apply hasValGt_sum; intro s hs
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with heq
      · rw [← heq]; exact hgt x hx s hs
      · exact Or.inl rfl
    have hR_lt := hR_gt.resolve_left hR_ne
    have hdot : mvLaurentDotR (r + q₁) (fun j => addVal v (x j)) =
        mvLaurentDotR r (fun j => addVal v (x j)) + mvLaurentDotR q₁ (fun j => addVal v (x j)) := by
      unfold mvLaurentDotR; rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _; change ((r j + q₁ j : ℤ) : ℝ) * _ = _; push_cast; ring
    rw [addVal_mul v (inv_ne_zero hc₁) hR_ne, CoupledAS.addVal_inv v hc₁]
    linarith

/-- Convenient 2-term binomial specialization of `isTermwiseMonomialDom_single_add_sum`. -/
lemma isTermwiseMonomialDom_binomial {k : ℕ}
    (c₁ : L) (hc₁ : c₁ ≠ 0) (q₁ : Fin k → ℤ) (c₂ : L) (q₂ : Fin k → ℤ)
    (D : Set (Fin k → L))
    (hgt : ∀ x ∈ D,
      HasValGt v c₂ (addVal v c₁ + mvLaurentDotR q₁ (fun j => addVal v (x j)) -
        mvLaurentDotR q₂ (fun j => addVal v (x j)))) :
    IsTermwiseMonomialDom v
      (AddMonoidAlgebra.single q₁ c₁ + AddMonoidAlgebra.single q₂ c₂) D := by
  have h := isTermwiseMonomialDom_single_add_sum v ({()} : Finset Unit) c₁ hc₁ q₁
    (fun _ => c₂) (fun _ => q₂) D (fun x hx _ _ => hgt x hx)
  simpa using h

/-- **Universal Laurent Monomial-Dominated Chart Wrapper (`rat2_laurent_monomial_chart_Wn`):**
Pulls back ANY rational Witt tuple `W : Fin m → Wn p n (Localization.Away G)` along a Laurent
parameterization `ψ : Fin 2 → MvLaurent k L` with `aeval ψ G * Q = H ^ s` where `H` is termwise
monomially dominated on `D ⊆ (Lˣ)^k`, immediately yielding `IsFiniteUnionAffineCosetsWn`! -/
theorem rat2_laurent_monomial_chart_Wn [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {n k m : ℕ} (hn : 1 ≤ n)
    (G : MvPolynomial (Fin 2) L)
    (ψ : Fin 2 → MvLaurent k L) (H Q : MvLaurent k L) (s : ℕ)
    (hdiv : MvPolynomial.aeval ψ G * Q = H ^ s)
    (D : Set (Fin k → L))
    (hD_nz : ∀ q ∈ D, ∀ j : Fin k, q j ≠ 0)
    (hD_valInv : ∀ q₀ ∈ D, ∀ q : Fin k → L,
      (∀ j : Fin k, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D)
    (hdom : IsTermwiseMonomialDom v H D)
    (W : Fin m → Wn p n (Localization.Away G)) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (q : Fin k → L) (_ : q ∈ D) (hG : MvPolynomial.eval (fun i => mvLaurentEval q (ψ i)) G ≠ 0),
        ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  let W_L : Fin m → Wn p n (Localization.Away H) := fun i =>
    wnMap p n (mvPolyLocPullbackLaurent ψ G H Q s hdiv) (W i)
  have hmain := mvRat_tropical_monomial_dom_finite_union_cosets_Wn v p hHensel hNontriv hFinRes
    hn D hD_nz hD_valInv hdom W_L
  refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hmain
  have hG_of_H : ∀ (q : Fin k → L) (hqD : q ∈ D),
      MvPolynomial.eval (fun i => mvLaurentEval q (ψ i)) G ≠ 0 := fun q hqD => by
    have hH_ne := mvLaurentEval_ne_zero_of_termwiseDom v hdom hqD (hD_nz q hqD)
    have h1 := congrArg (mvLaurentEvalHom q (hD_nz q hqD)) hdiv
    rw [map_mul, map_pow] at h1
    have hHs : mvLaurentEvalHom q (hD_nz q hqD) H ^ s ≠ 0 := pow_ne_zero s hH_ne
    have hG_laur : mvLaurentEvalHom q (hD_nz q hqD) (MvPolynomial.aeval ψ G) ≠ 0 :=
      left_ne_zero_of_mul (h1.symm ▸ hHs)
    have hev_eq : ∀ P : MvPolynomial (Fin 2) L, mvLaurentEvalHom q (hD_nz q hqD) (MvPolynomial.aeval ψ P) =
        MvPolynomial.eval (fun i => mvLaurentEval q (ψ i)) P := fun P => by
      induction P using MvPolynomial.induction_on with
      | C a =>
        rw [MvPolynomial.aeval_C, MvPolynomial.eval_C]
        change mvLaurentEval q (AddMonoidAlgebra.single 0 a) = a
        rw [mvLaurentEval_single]; simp
      | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
      | mul_X p₁ j h₁ => rw [map_mul, map_mul, map_mul, h₁, MvPolynomial.aeval_X, MvPolynomial.eval_X]; rfl
    rwa [← hev_eq G]
  have hWL_ev : ∀ (q : Fin k → L) (hqD : q ∈ D) (hH : mvLaurentEval q H ≠ 0)
      (hG : MvPolynomial.eval (fun i => mvLaurentEval q (ψ i)) G ≠ 0) (i : Fin m),
      mvLaurentLocWnEval p (W_L i) (hD_nz q hqD) hH = mvPolyLocWnEval p (W i) hG := fun q hqD hH hG i => by
    ext j; rw [coeff_mvLaurentLocWnEval, coeff_mvPolyLocWnEval]
    dsimp only [W_L]; rw [coeff_wnMap]
    exact mvLaurentLocEvalHom_pullbackLaurent ψ G H Q s hdiv q (hD_nz q hqD) hH hG ((W i).coeff j)
  constructor
  · rintro ⟨q, hqD, hsol⟩
    have hH := mvLaurentEval_ne_zero_of_termwiseDom v hdom hqD (hD_nz q hqD)
    refine ⟨q, hqD, hG_of_H q hqD, fun i => ?_⟩
    rw [← hWL_ev q hqD hH (hG_of_H q hqD) i]; convert hsol i
  · rintro ⟨q, hqD, hG, hsol⟩
    have hH := mvLaurentEval_ne_zero_of_termwiseDom v hdom hqD (hD_nz q hqD)
    refine ⟨q, hqD, fun i => ?_⟩
    rw [hWL_ev q hqD hH hG i]; exact hsol i

/-- Unit-monomial specialization (`aeval ψ G = single q₀ c₀`, `c₀ ≠ 0`) on any valuation-ball-invariant `D ⊆ (Lˣ)^k`. -/
theorem rat2_laurent_unit_chart_Wn [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {n k m : ℕ} (hn : 1 ≤ n)
    (G : MvPolynomial (Fin 2) L)
    (ψ : Fin 2 → MvLaurent k L) (q₀ : Fin k → ℤ) (c₀ : L) (hc₀ : c₀ ≠ 0)
    (hmon : MvPolynomial.aeval ψ G = AddMonoidAlgebra.single q₀ c₀)
    (D : Set (Fin k → L))
    (hD_nz : ∀ q ∈ D, ∀ j : Fin k, q j ≠ 0)
    (hD_valInv : ∀ q₀ ∈ D, ∀ q : Fin k → L,
      (∀ j : Fin k, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D)
    (W : Fin m → Wn p n (Localization.Away G)) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (q : Fin k → L) (_ : q ∈ D) (hG : MvPolynomial.eval (fun i => mvLaurentEval q (ψ i)) G ≠ 0),
        ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  have hdiv : MvPolynomial.aeval ψ G * AddMonoidAlgebra.single (-q₀) c₀⁻¹ = (1 : MvLaurent k L) ^ 1 := by
    rw [hmon, pow_one, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_inv_cancel₀ hc₀,
      ← AddMonoidAlgebra.one_def]
  exact rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ 1
    (AddMonoidAlgebra.single (-q₀) c₀⁻¹) 1 hdiv D hD_nz hD_valInv (isTermwiseMonomialDom_one v D) W

/-! ### 4.1 Arbitrary Polynomial-Graph Curves `G(X, Y) = Y - P(X)` (ALL `n ≥ 1`, ALL `p ≥ 2`!) -/

/-- **THEOREM 4A (Arbitrary Polynomial-Graph Curve `G(X, Y) = Y - P(X)`, ALL `n ≥ 1`, ALL `p ≥ 2`!):**
For ANY 1-variable polynomial `P : Polynomial L` of arbitrary degree, under ONLY `PerfectRing L p`,
`hHensel`, `hNontriv`, `hFinRes` (NO `IsHenselianVal v` and NO `hFinResidue`!), the global
$W_n$-image of ANY rational Witt tuple `W : Fin m → Wn p n (Localization.Away (Y - P(X)))` on
`{(x, y) ∈ L² | y ≠ P(x)}` is a **FINITE UNION OF AFFINE `ℤ/p^nℤ`-COSETS**! -/
theorem rat2_poly_graph_global_finite_union_cosets_Wn [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {n m : ℕ} (hn : 1 ≤ n) (P : Polynomial L)
    (W : Fin m → Wn p n (Localization.Away
      (MvPolynomial.X (1 : Fin 2) - Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) P))) :
    let G : MvPolynomial (Fin 2) L :=
      MvPolynomial.X (1 : Fin 2) - Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) P
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  dsimp only
  let G : MvPolynomial (Fin 2) L :=
    MvPolynomial.X (1 : Fin 2) - Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) P
  -- Chart 1 (`x ≠ 0`, `z := y - P(x) ≠ 0`): `ψ₂ = ![X₀, X₁ + P(X₀)]` on `(Lˣ)²`!
  let lx0 : MvLaurent 2 L := AddMonoidAlgebra.single ![1, 0] 1
  let lx1 : MvLaurent 2 L := AddMonoidAlgebra.single ![0, 1] 1
  let ψ₂ : Fin 2 → MvLaurent 2 L := ![lx0, lx1 + Polynomial.aeval lx0 P]
  have haeval_P : ∀ {k : ℕ} (ψ : Fin 2 → MvLaurent k L) (Q : Polynomial L),
      MvPolynomial.aeval ψ (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) Q) =
      Polynomial.aeval (ψ 0) Q := fun {k} ψ Q => by
    have hcomp : (MvPolynomial.aeval ψ).comp (Polynomial.aeval (R := L) (MvPolynomial.X (0 : Fin 2))) =
        (Polynomial.aeval (R := L) (ψ 0) : Polynomial L →ₐ[L] MvLaurent k L) :=
      Polynomial.algHom_ext (by simp)
    exact AlgHom.congr_fun hcomp Q
  have hmon2 : MvPolynomial.aeval ψ₂ G = AddMonoidAlgebra.single ![0, 1] 1 := by
    dsimp only [G]; rw [map_sub, MvPolynomial.aeval_X, haeval_P]
    simp [ψ₂, lx0, lx1]
  let D2 : Set (Fin 2 → L) := {q : Fin 2 → L | ∀ j : Fin 2, q j ≠ 0}
  have hD2_valInv : ∀ q₀ ∈ D2, ∀ q : Fin 2 → L,
      (∀ j : Fin 2, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D2 := fun q₀ hq₀ q hb j => by
    have hrew : q j = q₀ j + (q j - q₀ j) := by ring
    rw [hrew]; exact (addVal_add_eq_of_hasValGt v (hq₀ j) (hb j)).1
  have hch2 := rat2_laurent_unit_chart_Wn v p hHensel hNontriv hFinRes hn G ψ₂ ![0, 1] 1 one_ne_zero
    hmon2 D2 (fun _ h => h) hD2_valInv W
  -- Chart 2 (`x = 0`, `z := y - P(0) ≠ 0`): `ψ₁ = ![0, X₀ + P(0)]` on `Lˣ`!
  let lz : MvLaurent 1 L := AddMonoidAlgebra.single ![1] 1
  let ψ₁ : Fin 2 → MvLaurent 1 L := ![0, lz + AddMonoidAlgebra.single 0 (P.eval 0)]
  have hmon1 : MvPolynomial.aeval ψ₁ G = AddMonoidAlgebra.single ![1] 1 := by
    dsimp only [G]; rw [map_sub, MvPolynomial.aeval_X, haeval_P]
    have hP0 : ∀ Q : Polynomial L, Polynomial.aeval (0 : MvLaurent 1 L) Q = AddMonoidAlgebra.single 0 (Q.eval 0) := fun Q => by
      induction Q using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => rw [map_add, Polynomial.eval_add, h₁, h₂, mvLaurent_single_add]
      | monomial d a =>
        rw [Polynomial.aeval_monomial, Polynomial.eval_monomial]
        cases d with
        | zero => simp
        | succ d => simp
    simp [ψ₁, hP0 P, lz]
  let D1 : Set (Fin 1 → L) := {q : Fin 1 → L | ∀ j : Fin 1, q j ≠ 0}
  have hD1_valInv : ∀ q₀ ∈ D1, ∀ q : Fin 1 → L,
      (∀ j : Fin 1, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D1 := fun q₀ hq₀ q hb j => by
    have hrew : q j = q₀ j + (q j - q₀ j) := by ring
    rw [hrew]; exact (addVal_add_eq_of_hasValGt v (hq₀ j) (hb j)).1
  have hch1 := rat2_laurent_unit_chart_Wn v p hHensel hNontriv hFinRes hn G ψ₁ ![1] 1 one_ne_zero
    hmon1 D1 (fun _ h => h) hD1_valInv W
  have hunion := isFiniteUnionAffineCosetsWn_or p hch2 hch1
  refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hunion
  have hev_P_laur : ∀ (q : Fin 2 → L) (hq : ∀ j : Fin 2, q j ≠ 0) (Q : Polynomial L),
      mvLaurentEval q (Polynomial.aeval lx0 Q) = Q.eval (q 0) := fun q hq Q => by
    have hlx0 : mvLaurentEval q lx0 = q 0 := by
      dsimp only [lx0]; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
    change mvLaurentEvalHom q hq (Polynomial.aeval lx0 Q) = _
    induction Q using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, Polynomial.eval_add, h₁, h₂]
    | monomial d a =>
      rw [Polynomial.aeval_monomial, map_mul, map_pow, Polynomial.eval_monomial]
      congr 1
      · change mvLaurentEval q (AddMonoidAlgebra.single 0 a) = a; rw [mvLaurentEval_single]; simp
      · change (mvLaurentEval q lx0) ^ d = _; rw [hlx0]
  have hev_G : ∀ x y : L, MvPolynomial.eval ![x, y] G = y - P.eval x := fun x y => by
    dsimp only [G]; rw [map_sub, MvPolynomial.eval_X, Matrix.cons_val_one]
    congr 1
    have hQ : ∀ Q : Polynomial L, MvPolynomial.eval ![x, y] (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) Q) = Q.eval x := fun Q => by
      induction Q using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, Polynomial.eval_add, h₁, h₂]
      | monomial d a => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]
    exact hQ P
  constructor
  · rintro (⟨q, hqD, hG, hsol⟩ | ⟨q, hqD, hG, hsol⟩)
    · have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ₂ i)) = ![q 0, q 1 + P.eval (q 0)] := by
        funext i; fin_cases i
        · change mvLaurentEval q lx0 = q 0
          dsimp only [lx0]; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
        · change mvLaurentEval q (lx1 + Polynomial.aeval lx0 P) = q 1 + P.eval (q 0)
          rw [mvLaurentEval_add, hev_P_laur q hqD P]
          have hlx1 : mvLaurentEval q lx1 = q 1 := by
            dsimp only [lx1]; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
          rw [hlx1]
      refine ⟨q 0, q 1 + P.eval (q 0), by rwa [← hpt], fun i => ?_⟩
      rw [mvPolyLocWnEval_congr p (W i) _ hG hpt.symm]; exact hsol i
    · have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ₁ i)) = ![0, q 0 + P.eval 0] := by
        funext i; fin_cases i
        · change mvLaurentEval q 0 = 0; simp [mvLaurentEval]
        · change mvLaurentEval q (lz + AddMonoidAlgebra.single 0 (P.eval 0)) = q 0 + P.eval 0
          rw [mvLaurentEval_add]
          have hlz : mvLaurentEval q lz = q 0 := by dsimp only [lz]; rw [mvLaurentEval_single]; simp
          have hP0 : mvLaurentEval q (AddMonoidAlgebra.single 0 (P.eval 0)) = P.eval 0 := by
            rw [mvLaurentEval_single]; simp
          rw [hlz, hP0]
      refine ⟨0, q 0 + P.eval 0, by rwa [← hpt], fun i => ?_⟩
      rw [mvPolyLocWnEval_congr p (W i) _ hG hpt.symm]; exact hsol i
  · rintro ⟨x, y, hG, hsol⟩
    have hz_ne : y - P.eval x ≠ 0 := by rwa [hev_G] at hG
    by_cases hx0 : x = 0
    · subst hx0; right
      let q : Fin 1 → L := ![y - P.eval 0]
      have hqD : q ∈ D1 := fun j => by rw [Subsingleton.elim j 0]; exact hz_ne
      have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ₁ i)) = ![0, y] := by
        funext i; fin_cases i
        · change mvLaurentEval q 0 = 0; simp [mvLaurentEval]
        · change mvLaurentEval q (lz + AddMonoidAlgebra.single 0 (P.eval 0)) = y
          rw [mvLaurentEval_add]
          have hlz : mvLaurentEval q lz = y - P.eval 0 := by dsimp only [lz]; rw [mvLaurentEval_single]; simp [q]
          have hP0 : mvLaurentEval q (AddMonoidAlgebra.single 0 (P.eval 0)) = P.eval 0 := by
            rw [mvLaurentEval_single]; simp
          rw [hlz, hP0]; ring
      refine ⟨q, hqD, by rwa [hpt], fun i => ?_⟩
      rw [mvPolyLocWnEval_congr p (W i) _ hG hpt]; exact hsol i
    · left
      let q : Fin 2 → L := ![x, y - P.eval x]
      have hqD : q ∈ D2 := fun j => by fin_cases j <;> [exact hx0; exact hz_ne]
      have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ₂ i)) = ![x, y] := by
        funext i; fin_cases i
        · change mvLaurentEval q lx0 = x
          dsimp only [lx0]; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp [q]
        · change mvLaurentEval q (lx1 + Polynomial.aeval lx0 P) = y
          rw [mvLaurentEval_add, hev_P_laur q hqD P]
          have hlx1 : mvLaurentEval q lx1 = y - P.eval x := by
            dsimp only [lx1]; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp [q]
          rw [hlx1]; simp [q]
      refine ⟨q, hqD, by rwa [hpt], fun i => ?_⟩
      rw [mvPolyLocWnEval_congr p (W i) _ hG hpt]; exact hsol i

/-! ### 4.2 Wild Inseparable Power Lines `G(X, Y) = a Y^{p^k} + b X^{p^k} + c` (ALL `k, n ≥ 1`, ALL `p ≥ 2`!) -/

/-- **THEOREM 4B (Arbitrary Wild Inseparable Power Line `a Y^{p^k} + b X^{p^k} + c`, ALL `k, n ≥ 1`, ALL `p ≥ 2`!):**
Over any perfect `(L, v)` with `hHensel`, `hNontriv`, `hFinRes`, ANY inseparable line
`G(X, Y) = a Y^{p^k} + b X^{p^k} + c` (`a ≠ 0 ∨ b ≠ 0`) factors as a `p^k`-th power of a linear form
via `[PerfectRing L p]`, giving a **FINITE UNION OF AFFINE `ℤ/p^nℤ`-COSETS** for ALL `W_n`! -/
theorem rat2_wild_inseparable_line_global_finite_union_cosets_Wn [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {n m : ℕ} (hn : 1 ≤ n) (k : ℕ) (a b c : L) (hab : a ≠ 0 ∨ b ≠ 0)
    (W : Fin m → Wn p n (Localization.Away
      (MvPolynomial.C a * MvPolynomial.X (1 : Fin 2) ^ (p ^ k) +
       MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) ^ (p ^ k) + MvPolynomial.C c))) :
    let G : MvPolynomial (Fin 2) L :=
      MvPolynomial.C a * MvPolynomial.X (1 : Fin 2) ^ (p ^ k) +
      MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) ^ (p ^ k) + MvPolynomial.C c
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  dsimp only
  let G : MvPolynomial (Fin 2) L :=
    MvPolynomial.C a * MvPolynomial.X (1 : Fin 2) ^ (p ^ k) +
    MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) ^ (p ^ k) + MvPolynomial.C c
  have : CharP (MvPolynomial (Fin 2) L) p := charP_mvPoly p 2
  have hadd_pk : ∀ (A B : MvPolynomial (Fin 2) L) (t : ℕ), (A + B) ^ (p ^ t) = A ^ (p ^ t) + B ^ (p ^ t) := by
    intro A B t; induction t with
    | zero => simp
    | succ t iht => rw [pow_succ, pow_mul, pow_mul, pow_mul, iht, add_pow_char]
  let a' := frobInv p k a
  let b' := frobInv p k b
  let c' := frobInv p k c
  have ha' : a' ^ (p ^ k) = a := frobInv_pow_p_iter p k a
  have hb' : b' ^ (p ^ k) = b := frobInv_pow_p_iter p k b
  have hc' : c' ^ (p ^ k) = c := frobInv_pow_p_iter p k c
  have hG_pow : G = (MvPolynomial.C a' * MvPolynomial.X (1 : Fin 2) +
      MvPolynomial.C b' * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C c') ^ (p ^ k) := by
    rw [hadd_pk, hadd_pk, mul_pow, mul_pow, ← MvPolynomial.C_pow, ← MvPolynomial.C_pow, ← MvPolynomial.C_pow,
      ha', hb', hc']
  rcases hab with ha_ne | hb_ne
  · have ha'_ne : a' ≠ 0 := fun h0 => ha_ne (by rw [← ha', h0, zero_pow (pow_ne_zero k (Fact.out : p.Prime).ne_zero)])
    let P : Polynomial L := Polynomial.C (-b' / a') * Polynomial.X + Polynomial.C (-c' / a')
    let H : MvPolynomial (Fin 2) L := MvPolynomial.X (1 : Fin 2) - Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) P
    have hGH : G = MvPolynomial.C a * H ^ (p ^ k) := by
      have hlin : MvPolynomial.C a' * MvPolynomial.X (1 : Fin 2) +
          MvPolynomial.C b' * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C c' = MvPolynomial.C a' * H := by
        dsimp only [H, P]; simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        have h1 : (MvPolynomial.C a' : MvPolynomial (Fin 2) L) * MvPolynomial.C (-b' / a') = MvPolynomial.C (-b') := by
          rw [← map_mul]; congr 1; field_simp [ha'_ne]
        have h2 : (MvPolynomial.C a' : MvPolynomial (Fin 2) L) * MvPolynomial.C (-c' / a') = MvPolynomial.C (-c') := by
          rw [← map_mul]; congr 1; field_simp [ha'_ne]
        calc MvPolynomial.C a' * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C b' * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C c'
            = MvPolynomial.C a' * MvPolynomial.X (1 : Fin 2) - MvPolynomial.C (-b') * MvPolynomial.X (0 : Fin 2) - MvPolynomial.C (-c') := by
              rw [map_neg, map_neg]; ring
          _ = MvPolynomial.C a' * MvPolynomial.X (1 : Fin 2) -
              (MvPolynomial.C a' * MvPolynomial.C (-b' / a')) * MvPolynomial.X (0 : Fin 2) -
              (MvPolynomial.C a' * MvPolynomial.C (-c' / a')) := by rw [h1, h2]
          _ = MvPolynomial.C a' * (MvPolynomial.X (1 : Fin 2) -
              (MvPolynomial.C (-b' / a') * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (-c' / a'))) := by ring
      rw [hG_pow, hlin, mul_pow, ← MvPolynomial.C_pow, ha']
    have hdiv : MvPolynomial.bind₁ ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2)] G * MvPolynomial.C a⁻¹ =
        H ^ (p ^ k) := by
      have hid : ∀ Q : MvPolynomial (Fin 2) L,
          MvPolynomial.bind₁ ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2)] Q = Q := fun Q => by
        induction Q using MvPolynomial.induction_on with
        | C r => rw [MvPolynomial.bind₁_C_right]
        | add p₁ p₂ h₁ h₂ => rw [map_add, h₁, h₂]
        | mul_X p₁ j h₁ => rw [map_mul, h₁, MvPolynomial.bind₁_X_right]; fin_cases j <;> rfl
      rw [hid G, hGH, mul_comm (MvPolynomial.C a), mul_assoc, ← map_mul, mul_inv_cancel₀ ha_ne, map_one, mul_one]
    let W_H : Fin m → Wn p n (Localization.Away H) := fun i =>
      wnMap p n (mvPolyLocPullback ![MvPolynomial.X 0, MvPolynomial.X 1] G H (MvPolynomial.C a⁻¹) (p ^ k) hdiv) (W i)
    have hmain := rat2_poly_graph_global_finite_union_cosets_Wn v p hHensel hNontriv hFinRes hn P W_H
    refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hmain
    have hev_GH : ∀ x y : L, MvPolynomial.eval ![x, y] G = a * (MvPolynomial.eval ![x, y] H) ^ (p ^ k) := fun x y => by
      rw [hGH, map_mul, MvPolynomial.eval_C, map_pow]
    have hWH_ev : ∀ (x y : L) (hH : MvPolynomial.eval ![x, y] H ≠ 0) (hG : MvPolynomial.eval ![x, y] G ≠ 0) (i : Fin m),
        mvPolyLocWnEval p (W_H i) hH = mvPolyLocWnEval p (W i) hG := fun x y hH hG i => by
      have hfn : (fun s : Fin 2 => MvPolynomial.eval ![x, y] (![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2)] s)) =
          ![x, y] := by funext s; fin_cases s <;> simp
      ext j; rw [coeff_mvPolyLocWnEval, coeff_mvPolyLocWnEval]
      dsimp only [W_H]; rw [coeff_wnMap]
      rw [mvPolyLocEvalHom_pullback ![MvPolynomial.X 0, MvPolynomial.X 1] G H (MvPolynomial.C a⁻¹) (p ^ k) hdiv
        ![x, y] hH (by rwa [hfn])]
      have hcongr : ∀ (u₁ u₂ : Fin 2 → L) (hu₁ : MvPolynomial.eval u₁ G ≠ 0) (hu₂ : MvPolynomial.eval u₂ G ≠ 0),
          u₁ = u₂ → mvPolyLocEvalHom u₁ hu₁ ((W i).coeff j) = mvPolyLocEvalHom u₂ hu₂ ((W i).coeff j) := by
        rintro u₁ _ hu₁ hu₂ rfl; rfl
      exact hcongr _ _ _ _ hfn
    constructor
    · rintro ⟨x, y, hH, hsol⟩
      have hG : MvPolynomial.eval ![x, y] G ≠ 0 := by rw [hev_GH]; exact mul_ne_zero ha_ne (pow_ne_zero _ hH)
      refine ⟨x, y, hG, fun i => ?_⟩; rw [← hWH_ev x y hH hG i]; exact hsol i
    · rintro ⟨x, y, hG, hsol⟩
      have hH : MvPolynomial.eval ![x, y] H ≠ 0 := by
        rw [hev_GH] at hG; exact fun h0 => right_ne_zero_of_mul hG (by rw [h0, zero_pow (pow_ne_zero k (Fact.out : p.Prime).ne_zero)])
      refine ⟨x, y, hH, fun i => ?_⟩; rw [hWH_ev x y hH hG i]; exact hsol i
  · -- Symmetric case `b ≠ 0`: swap `X 0 ↔ X 1` into `X 1 - P(X 0)` via `P := C (-a'/b') * X + C (-c'/b')`!
    have hb'_ne : b' ≠ 0 := fun h0 => hb_ne (by rw [← hb', h0, zero_pow (pow_ne_zero k (Fact.out : p.Prime).ne_zero)])
    let P : Polynomial L := Polynomial.C (-a' / b') * Polynomial.X + Polynomial.C (-c' / b')
    let H : MvPolynomial (Fin 2) L := MvPolynomial.X (1 : Fin 2) - Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) P
    let sw : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.X 1, MvPolynomial.X 0]
    have hsw_G : MvPolynomial.bind₁ sw G = MvPolynomial.C b * H ^ (p ^ k) := by
      rw [hG_pow, map_pow]
      have hlin : MvPolynomial.bind₁ sw
          (MvPolynomial.C a' * MvPolynomial.X (1 : Fin 2) +
           MvPolynomial.C b' * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C c') = MvPolynomial.C b' * H := by
        simp only [sw, map_add, map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        dsimp only [H, P]; simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        have h1 : (MvPolynomial.C b' : MvPolynomial (Fin 2) L) * MvPolynomial.C (-a' / b') = MvPolynomial.C (-a') := by
          rw [← map_mul]; congr 1; field_simp [hb'_ne]
        have h2 : (MvPolynomial.C b' : MvPolynomial (Fin 2) L) * MvPolynomial.C (-c' / b') = MvPolynomial.C (-c') := by
          rw [← map_mul]; congr 1; field_simp [hb'_ne]
        calc MvPolynomial.C a' * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C b' * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C c'
            = MvPolynomial.C b' * MvPolynomial.X (1 : Fin 2) - MvPolynomial.C (-a') * MvPolynomial.X (0 : Fin 2) - MvPolynomial.C (-c') := by
              rw [map_neg, map_neg]; ring
          _ = MvPolynomial.C b' * MvPolynomial.X (1 : Fin 2) -
              (MvPolynomial.C b' * MvPolynomial.C (-a' / b')) * MvPolynomial.X (0 : Fin 2) -
              (MvPolynomial.C b' * MvPolynomial.C (-c' / b')) := by rw [h1, h2]
          _ = MvPolynomial.C b' * (MvPolynomial.X (1 : Fin 2) -
              (MvPolynomial.C (-a' / b') * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (-c' / b'))) := by ring
      rw [hlin, mul_pow, ← MvPolynomial.C_pow, hb']
    have hdiv : MvPolynomial.bind₁ sw G * MvPolynomial.C b⁻¹ = H ^ (p ^ k) := by
      rw [hsw_G, mul_comm (MvPolynomial.C b), mul_assoc, ← map_mul, mul_inv_cancel₀ hb_ne, map_one, mul_one]
    let W_H : Fin m → Wn p n (Localization.Away H) := fun i =>
      wnMap p n (mvPolyLocPullback sw G H (MvPolynomial.C b⁻¹) (p ^ k) hdiv) (W i)
    have hmain := rat2_poly_graph_global_finite_union_cosets_Wn v p hHensel hNontriv hFinRes hn P W_H
    refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hmain
    have hsw_ev : ∀ x y : L, MvPolynomial.eval ![y, x] G = b * (MvPolynomial.eval ![x, y] H) ^ (p ^ k) := fun x y => by
      have h1 := congrArg (MvPolynomial.eval ![x, y]) hsw_G
      rw [map_mul, MvPolynomial.eval_C, map_pow] at h1
      have h2 : MvPolynomial.eval ![x, y] (MvPolynomial.bind₁ sw G) = MvPolynomial.eval ![y, x] G := by
        change MvPolynomial.eval₂Hom (RingHom.id L) ![x, y] (MvPolynomial.bind₁ sw G) = _
        rw [MvPolynomial.eval₂Hom_bind₁]
        have hfn : (fun s : Fin 2 => MvPolynomial.eval₂Hom (RingHom.id L) ![x, y] (sw s)) = ![y, x] := by
          funext s; fin_cases s <;> simp [sw]
        rw [hfn]; rfl
      rwa [h2] at h1
    have hWH_ev : ∀ (x y : L) (hH : MvPolynomial.eval ![x, y] H ≠ 0) (hG : MvPolynomial.eval ![y, x] G ≠ 0) (i : Fin m),
        mvPolyLocWnEval p (W_H i) hH = mvPolyLocWnEval p (W i) hG := fun x y hH hG i => by
      have hfn : (fun s : Fin 2 => MvPolynomial.eval ![x, y] (sw s)) = ![y, x] := by
        funext s; fin_cases s <;> simp [sw]
      ext j; rw [coeff_mvPolyLocWnEval, coeff_mvPolyLocWnEval]
      dsimp only [W_H]; rw [coeff_wnMap]
      rw [mvPolyLocEvalHom_pullback sw G H (MvPolynomial.C b⁻¹) (p ^ k) hdiv ![x, y] hH (by rwa [hfn])]
      have hcongr : ∀ (u₁ u₂ : Fin 2 → L) (hu₁ : MvPolynomial.eval u₁ G ≠ 0) (hu₂ : MvPolynomial.eval u₂ G ≠ 0),
          u₁ = u₂ → mvPolyLocEvalHom u₁ hu₁ ((W i).coeff j) = mvPolyLocEvalHom u₂ hu₂ ((W i).coeff j) := by
        rintro u₁ _ hu₁ hu₂ rfl; rfl
      exact hcongr _ _ _ _ hfn
    constructor
    · rintro ⟨x, y, hH, hsol⟩
      have hG : MvPolynomial.eval ![y, x] G ≠ 0 := by rw [hsw_ev]; exact mul_ne_zero hb_ne (pow_ne_zero _ hH)
      refine ⟨y, x, hG, fun i => ?_⟩; rw [← hWH_ev x y hH hG i]; exact hsol i
    · rintro ⟨x, y, hG, hsol⟩
      have hH : MvPolynomial.eval ![y, x] H ≠ 0 := by
        have h1 := hsw_ev y x; rw [h1] at hG
        exact fun h0 => right_ne_zero_of_mul hG (by rw [h0, zero_pow (pow_ne_zero k (Fact.out : p.Prime).ne_zero)])
      refine ⟨y, x, hH, fun i => ?_⟩; rw [hWH_ev y x hH hG i]; exact hsol i

/-! ### 4.3 Arbitrary `r`-Line Central Hyperplane Arrangements `∏ j, (a_j X + b_j Y)` (ALL `r, n ≥ 1`, ALL `p ≥ 2`!) -/

/-- **THEOREM 4C (Arbitrary `r`-Line Central Hyperplane Arrangement, ALL `r ≥ 0`, ALL `n ≥ 1`, ALL `p ≥ 2`!):**
For ANY `r : ℕ`, ANY `r` lines `a j * X + b j * Y` (`∀ j, a j ≠ 0 ∨ b j ≠ 0`), and ANY rational
Witt tuple `W : Fin m → Wn p n (Localization.Away (∏ j, (a j X + b j Y)))`:
under `PerfectRing L p`, `hHensel`, `hNontriv`, `hFinResidue` (NO `IsHenselianVal v` needed!),
the global $W_n$-image on `{(x, y) ∈ L² | ∀ j, a j * x + b j * y ≠ 0}` is a
**FINITE UNION OF AFFINE `ℤ/p^nℤ`-COSETS**! -/
theorem rat2_central_hyperplane_arr_global_finite_union_cosets_Wn [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {r n m : ℕ} (hn : 1 ≤ n) (a b : Fin r → L) (hab : ∀ j : Fin r, a j ≠ 0 ∨ b j ≠ 0)
    (W : Fin m → Wn p n (Localization.Away
      (∏ j : Fin r, (MvPolynomial.C (a j) * MvPolynomial.X (0 : Fin 2) +
                     MvPolynomial.C (b j) * MvPolynomial.X (1 : Fin 2))))) :
    let G : MvPolynomial (Fin 2) L :=
      ∏ j : Fin r, (MvPolynomial.C (a j) * MvPolynomial.X (0 : Fin 2) +
                    MvPolynomial.C (b j) * MvPolynomial.X (1 : Fin 2))
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  classical
  dsimp only
  have hFinRes := hFinResidue_imp_hFinRes v p hHensel hFinResidue
  obtain ⟨R, hR_int, hR_cov⟩ := hFinResidue
  let G : MvPolynomial (Fin 2) L :=
    ∏ j : Fin r, (MvPolynomial.C (a j) * MvPolynomial.X (0 : Fin 2) +
                  MvPolynomial.C (b j) * MvPolynomial.X (1 : Fin 2))
  have hev_G : ∀ x y : L, MvPolynomial.eval ![x, y] G = ∏ j : Fin r, (a j * x + b j * y) := fun x y => by
    dsimp only [G]; rw [map_prod]; apply Finset.prod_congr rfl; intro j _
    simp
  -- Part 1: Slice `x = 0` (`y ≠ 0`)!
  have hx0_slice : IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (y : L) (hG : MvPolynomial.eval ![0, y] G ≠ 0),
        ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
    by_cases hall_b : ∀ j : Fin r, b j ≠ 0
    · let cB : L := ∏ j : Fin r, b j
      have hcB : cB ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hall_b j
      let ψ₁ : Fin 2 → MvLaurent 1 L := ![0, AddMonoidAlgebra.single ![1] 1]
      have hmon : MvPolynomial.aeval ψ₁ G = AddMonoidAlgebra.single ![(r : ℤ)] cB := by
        dsimp only [G, cB]; rw [map_prod]
        have hfac : ∀ j : Fin r,
            MvPolynomial.aeval ψ₁ (MvPolynomial.C (a j) * MvPolynomial.X (0 : Fin 2) +
              MvPolynomial.C (b j) * MvPolynomial.X (1 : Fin 2)) =
            AddMonoidAlgebra.single ![1] (b j) := fun j => by
          simp only [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, ψ₁,
            Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add]
          change AddMonoidAlgebra.single 0 (b j) * AddMonoidAlgebra.single ![1] 1 = _
          rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
        rw [Finset.prod_congr rfl fun j _ => hfac j]
        have hind : ∀ S : Finset (Fin r),
            ∏ j ∈ S, (AddMonoidAlgebra.single ![(1 : ℤ)] (b j) : MvLaurent 1 L) =
            AddMonoidAlgebra.single ![(S.card : ℤ)] (∏ j ∈ S, b j) := by
          intro S; induction S using Finset.induction_on with
          | empty =>
            simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, AddMonoidAlgebra.one_def]
            congr 1; funext j; rw [Subsingleton.elim j 0]; rfl
          | insert j S hj ih =>
            rw [Finset.prod_insert hj, Finset.prod_insert hj, ih, Finset.card_insert_of_notMem hj,
              AddMonoidAlgebra.single_mul_single]
            congr 1; funext s; rw [Subsingleton.elim s 0]; simp; omega
        rw [hind Finset.univ, Finset.card_univ, Fintype.card_fin]
      let D1 : Set (Fin 1 → L) := {q : Fin 1 → L | ∀ j : Fin 1, q j ≠ 0}
      have hD1_valInv : ∀ q₀ ∈ D1, ∀ q : Fin 1 → L,
          (∀ j : Fin 1, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D1 := fun q₀ hq₀ q hb j => by
        have hrew : q j = q₀ j + (q j - q₀ j) := by ring
        rw [hrew]; exact (addVal_add_eq_of_hasValGt v (hq₀ j) (hb j)).1
      have hch := rat2_laurent_unit_chart_Wn v p hHensel hNontriv hFinRes hn G ψ₁ ![(r : ℤ)] cB hcB hmon
        D1 (fun _ h => h) hD1_valInv W
      have hy0_pt : IsFiniteUnionAffineCosetsWn p fun ξ =>
          ∃ (hG : MvPolynomial.eval ![0, 0] G ≠ 0),
            ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
        by_cases hG0 : MvPolynomial.eval ![0, 0] G ≠ 0
        · refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_)
            (isFiniteUnionAffineCosetsWn_singleton p (fun i => mvPolyLocWnEval p (W i) hG0))
          constructor
          · intro h; exact ⟨hG0, h⟩
          · rintro ⟨_, h⟩; exact h
        · refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_false p)
          simp only [false_iff, not_exists]; intro hG _; exact hG0 hG
      have hun := isFiniteUnionAffineCosetsWn_or p hch hy0_pt
      refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hun
      constructor
      · rintro (⟨q, _, hG, hsol⟩ | ⟨hG, hsol⟩)
        · have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ₁ i)) = ![0, q 0] := by
            funext i; fin_cases i
            · change mvLaurentEval q 0 = 0; simp [mvLaurentEval]
            · change mvLaurentEval q (AddMonoidAlgebra.single ![1] 1) = q 0; rw [mvLaurentEval_single]; simp
          refine ⟨q 0, by rwa [← hpt], fun i => ?_⟩
          rw [mvPolyLocWnEval_congr p (W i) _ hG hpt.symm]; exact hsol i
        · exact ⟨0, hG, hsol⟩
      · rintro ⟨y, hG, hsol⟩
        by_cases hy0 : y = 0
        · subst hy0; right; exact ⟨hG, hsol⟩
        · left
          let q : Fin 1 → L := ![y]
          have hqD : q ∈ D1 := fun j => by rw [Subsingleton.elim j 0]; exact hy0
          have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ₁ i)) = ![0, y] := by
            funext i; fin_cases i
            · change mvLaurentEval q 0 = 0; simp [mvLaurentEval]
            · change mvLaurentEval q (AddMonoidAlgebra.single ![1] 1) = y; rw [mvLaurentEval_single]; simp [q]
          refine ⟨q, hqD, by rwa [hpt], fun i => ?_⟩
          rw [mvPolyLocWnEval_congr p (W i) _ hG hpt]; exact hsol i
    · push Not at hall_b; obtain ⟨j₀, hj₀⟩ := hall_b
      refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_false p)
      simp only [false_iff, not_exists]
      intro y hG _; apply hG; rw [hev_G]
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
  -- Helper: fixed slope `w₀ : L` (`y = x * w₀`, `x ≠ 0`) is a single 1D monomial chart!
  have hfixed_slope : ∀ w₀ : L,
      IsFiniteUnionAffineCosetsWn p fun ξ =>
        ∃ (x : L) (_ : x ≠ 0) (hG : MvPolynomial.eval ![x, x * w₀] G ≠ 0),
          ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := fun w₀ => by
    by_cases hG1 : ∏ j : Fin r, (a j + b j * w₀) ≠ 0
    · let cW : L := ∏ j : Fin r, (a j + b j * w₀)
      let ψ₁ : Fin 2 → MvLaurent 1 L := ![AddMonoidAlgebra.single ![1] 1, AddMonoidAlgebra.single ![1] w₀]
      have hmon : MvPolynomial.aeval ψ₁ G = AddMonoidAlgebra.single ![(r : ℤ)] cW := by
        dsimp only [G, cW]; rw [map_prod]
        have hfac : ∀ j : Fin r,
            MvPolynomial.aeval ψ₁ (MvPolynomial.C (a j) * MvPolynomial.X (0 : Fin 2) +
              MvPolynomial.C (b j) * MvPolynomial.X (1 : Fin 2)) =
            AddMonoidAlgebra.single ![1] (a j + b j * w₀) := fun j => by
          simp only [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, ψ₁,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          change AddMonoidAlgebra.single 0 (a j) * AddMonoidAlgebra.single ![1] 1 +
            AddMonoidAlgebra.single 0 (b j) * AddMonoidAlgebra.single ![1] w₀ = _
          rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, zero_add,
            mul_one, mvLaurent_single_add]
        rw [Finset.prod_congr rfl fun j _ => hfac j]
        have hind : ∀ S : Finset (Fin r),
            ∏ j ∈ S, (AddMonoidAlgebra.single ![(1 : ℤ)] (a j + b j * w₀) : MvLaurent 1 L) =
            AddMonoidAlgebra.single ![(S.card : ℤ)] (∏ j ∈ S, (a j + b j * w₀)) := by
          intro S; induction S using Finset.induction_on with
          | empty =>
            simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, AddMonoidAlgebra.one_def]
            congr 1; funext j; rw [Subsingleton.elim j 0]; rfl
          | insert j S hj ih =>
            rw [Finset.prod_insert hj, Finset.prod_insert hj, ih, Finset.card_insert_of_notMem hj,
              AddMonoidAlgebra.single_mul_single]
            congr 1; funext s; rw [Subsingleton.elim s 0]; simp; omega
        rw [hind Finset.univ, Finset.card_univ, Fintype.card_fin]
      let D1 : Set (Fin 1 → L) := {q : Fin 1 → L | ∀ j : Fin 1, q j ≠ 0}
      have hD1_valInv : ∀ q₀ ∈ D1, ∀ q : Fin 1 → L,
          (∀ j : Fin 1, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D1 := fun q₀ hq₀ q hb j => by
        have hrew : q j = q₀ j + (q j - q₀ j) := by ring
        rw [hrew]; exact (addVal_add_eq_of_hasValGt v (hq₀ j) (hb j)).1
      have hch := rat2_laurent_unit_chart_Wn v p hHensel hNontriv hFinRes hn G ψ₁ ![(r : ℤ)] cW hG1 hmon
        D1 (fun _ h => h) hD1_valInv W
      refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hch
      constructor
      · rintro ⟨q, hqD, hG, hsol⟩
        have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ₁ i)) = ![q 0, q 0 * w₀] := by
          funext i; fin_cases i
          · change mvLaurentEval q (AddMonoidAlgebra.single ![1] 1) = q 0; rw [mvLaurentEval_single]; simp
          · change mvLaurentEval q (AddMonoidAlgebra.single ![1] w₀) = q 0 * w₀; rw [mvLaurentEval_single]; simp [mul_comm]
        refine ⟨q 0, hqD 0, by rwa [← hpt], fun i => ?_⟩
        rw [mvPolyLocWnEval_congr p (W i) _ hG hpt.symm]; exact hsol i
      · rintro ⟨x, hx0, hG, hsol⟩
        let q : Fin 1 → L := ![x]
        have hqD : q ∈ D1 := fun j => by rw [Subsingleton.elim j 0]; exact hx0
        have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ₁ i)) = ![x, x * w₀] := by
          funext i; fin_cases i
          · change mvLaurentEval q (AddMonoidAlgebra.single ![1] 1) = x; rw [mvLaurentEval_single]; simp [q]
          · change mvLaurentEval q (AddMonoidAlgebra.single ![1] w₀) = x * w₀; rw [mvLaurentEval_single]; simp [q, mul_comm]
        refine ⟨q, hqD, by rwa [hpt], fun i => ?_⟩
        rw [mvPolyLocWnEval_congr p (W i) _ hG hpt]; exact hsol i
    · push Not at hG1
      refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_false p)
      simp only [false_iff, not_exists]
      intro x _ hG _; apply hG; rw [hev_G]
      have hfac : (∏ j : Fin r, (a j * x + b j * (x * w₀))) = x ^ r * ∏ j : Fin r, (a j + b j * w₀) := by
        calc (∏ j : Fin r, (a j * x + b j * (x * w₀)))
            = ∏ j : Fin r, (x * (a j + b j * w₀)) := Finset.prod_congr rfl fun j _ => by ring
          _ = (∏ _j : Fin r, x) * ∏ j : Fin r, (a j + b j * w₀) := Finset.prod_mul_distrib
          _ = x ^ r * ∏ j : Fin r, (a j + b j * w₀) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hfac, hG1, mul_zero]
  -- Part 2: `x ≠ 0` (`y = x * w`, `w ∈ L`) via Berkovich partition of `Bnz := {j | b j ≠ 0}`!
  let Bnz : Finset (Fin r) := Finset.univ.filter fun j => b j ≠ 0
  let α : Fin r → L := fun j => -a j / b j
  have hxnz_slice : IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (_ : x ≠ 0) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
    by_cases hBne : Bnz.Nonempty
    swap
    · -- All `b j = 0`: `G(X, Y) = (∏ a j) X^r`, so split `y = 0` (`hfixed_slope 0`) vs `y ≠ 0` (`(Lˣ)²`)!
      have hb0 : ∀ j : Fin r, b j = 0 := fun j => by
        by_contra hne; exact hBne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩⟩
      have ha_nz : ∀ j : Fin r, a j ≠ 0 := fun j => (hab j).resolve_right (not_not.mpr (hb0 j))
      let cA : L := ∏ j : Fin r, a j
      have hcA : cA ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => ha_nz j
      let ψ₂ : Fin 2 → MvLaurent 2 L := ![AddMonoidAlgebra.single ![1, 0] 1, AddMonoidAlgebra.single ![0, 1] 1]
      have hmon : MvPolynomial.aeval ψ₂ G = AddMonoidAlgebra.single ![(r : ℤ), 0] cA := by
        dsimp only [G, cA]; rw [map_prod]
        have hfac : ∀ j : Fin r,
            MvPolynomial.aeval ψ₂ (MvPolynomial.C (a j) * MvPolynomial.X (0 : Fin 2) +
              MvPolynomial.C (b j) * MvPolynomial.X (1 : Fin 2)) =
            AddMonoidAlgebra.single ![1, 0] (a j) := fun j => by
          simp only [hb0 j, map_zero, zero_mul, add_zero, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
            ψ₂, Matrix.cons_val_zero]
          change AddMonoidAlgebra.single 0 (a j) * AddMonoidAlgebra.single ![1, 0] 1 = _
          rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
        rw [Finset.prod_congr rfl fun j _ => hfac j]
        have hind : ∀ S : Finset (Fin r),
            ∏ j ∈ S, (AddMonoidAlgebra.single ![(1 : ℤ), 0] (a j) : MvLaurent 2 L) =
            AddMonoidAlgebra.single ![(S.card : ℤ), 0] (∏ j ∈ S, a j) := by
          intro S; induction S using Finset.induction_on with
          | empty =>
            simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, AddMonoidAlgebra.one_def]
            congr 1; funext j; fin_cases j <;> rfl
          | insert j S hj ih =>
            rw [Finset.prod_insert hj, Finset.prod_insert hj, ih, Finset.card_insert_of_notMem hj,
              AddMonoidAlgebra.single_mul_single]
            congr 1; funext s; fin_cases s <;> simp; omega
        rw [hind Finset.univ, Finset.card_univ, Fintype.card_fin]
      let D2 : Set (Fin 2 → L) := {q : Fin 2 → L | ∀ j : Fin 2, q j ≠ 0}
      have hD2_valInv : ∀ q₀ ∈ D2, ∀ q : Fin 2 → L,
          (∀ j : Fin 2, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D2 := fun q₀ hq₀ q hb j => by
        have hrew : q j = q₀ j + (q j - q₀ j) := by ring
        rw [hrew]; exact (addVal_add_eq_of_hasValGt v (hq₀ j) (hb j)).1
      have hch2 := rat2_laurent_unit_chart_Wn v p hHensel hNontriv hFinRes hn G ψ₂ ![(r : ℤ), 0] cA hcA hmon
        D2 (fun _ h => h) hD2_valInv W
      have hun := isFiniteUnionAffineCosetsWn_or p hch2 (hfixed_slope 0)
      refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hun
      constructor
      · rintro (⟨q, hqD, hG, hsol⟩ | ⟨x, hx0, hG, hsol⟩)
        · have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ₂ i)) = ![q 0, q 1] := by
            funext i; fin_cases i
            · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] 1) = q 0
              rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
            · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 1] 1) = q 1
              rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
          refine ⟨q 0, q 1, hqD 0, by rwa [← hpt], fun i => ?_⟩
          rw [mvPolyLocWnEval_congr p (W i) _ hG hpt.symm]; exact hsol i
        · have hpt : ![x, x * 0] = ![x, (0 : L)] := by simp
          refine ⟨x, 0, hx0, by rwa [← hpt], fun i => ?_⟩
          rw [mvPolyLocWnEval_congr p (W i) _ hG hpt.symm]; exact hsol i
      · rintro ⟨x, y, hx0, hG, hsol⟩
        by_cases hy0 : y = 0
        · subst hy0; right
          have hpt : ![x, x * 0] = ![x, (0 : L)] := by simp
          refine ⟨x, hx0, by rwa [hpt], fun i => ?_⟩
          rw [mvPolyLocWnEval_congr p (W i) _ hG hpt]; exact hsol i
        · left; let q : Fin 2 → L := ![x, y]
          have hqD : q ∈ D2 := fun j => by fin_cases j <;> [exact hx0; exact hy0]
          have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ₂ i)) = ![x, y] := by
            funext i; fin_cases i
            · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] 1) = x
              rw [mvLaurentEval_single, Fin.prod_univ_two]; simp [q]
            · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 1] 1) = y
              rw [mvLaurentEval_single, Fin.prod_univ_two]; simp [q]
          refine ⟨q, hqD, by rwa [hpt], fun i => ?_⟩
          rw [mvPolyLocWnEval_congr p (W i) _ hG hpt]; exact hsol i
    · -- `Bnz.Nonempty`: Berkovich decomposition into finite open annuli + finite vertex-sphere residue balls!
      let NePairs : Finset (Fin r × Fin r) := (Bnz ×ˢ Bnz).filter fun q => α q.1 ≠ α q.2
      let V_P : Finset ℝ := NePairs.image fun q => addVal v (α q.2 - α q.1)
      -- 2a. Open annulus charts indexed by `(j₀, P_in) ∈ Bnz ×ˢ Bnz.powerset`!
      have hann_chart : ∀ pair ∈ Bnz ×ˢ Bnz.powerset,
          IsFiniteUnionAffineCosetsWn p fun ξ =>
            ∃ (x u : L) (_ : x ≠ 0) (_ : u ≠ 0),
              (∀ j ∈ pair.2, HasValGt v (α j - α pair.1) (addVal v u)) ∧
              (∀ j ∈ Bnz, j ∉ pair.2 → α j - α pair.1 ≠ 0 ∧ addVal v (α j - α pair.1) < addVal v u) ∧
              ∃ (hG : MvPolynomial.eval ![x, x * (α pair.1 + u)] G ≠ 0),
                ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
        intro pair hpair
        rcases pair with ⟨j₀, P_in⟩
        let D_ann : Set (Fin 2 → L) := {q : Fin 2 → L | q 0 ≠ 0 ∧ q 1 ≠ 0 ∧
          (∀ j ∈ P_in, HasValGt v (α j - α j₀) (addVal v (q 1))) ∧
          (∀ j ∈ Bnz, j ∉ P_in → α j - α j₀ ≠ 0 ∧ addVal v (α j - α j₀) < addVal v (q 1))}
        by_cases hDne : D_ann.Nonempty
        swap
        · refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_false p)
          simp only [false_iff, not_exists]
          intro x u hx0 hu0 h
          exact hDne ⟨![x, u], hx0, hu0, h.1, h.2.1⟩
        obtain ⟨q_wit, hq_wit⟩ := hDne
        have hD_nz : ∀ q ∈ D_ann, ∀ j : Fin 2, q j ≠ 0 := fun q hq j => by fin_cases j <;> [exact hq.1; exact hq.2.1]
        have hD_valInv : ∀ q₀ ∈ D_ann, ∀ q : Fin 2 → L,
            (∀ j : Fin 2, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D_ann := fun q₀ hq₀ q hb => by
          have hi : ∀ j : Fin 2, q j ≠ 0 ∧ addVal v (q j) = addVal v (q₀ j) := fun j => by
            have hrew : q j = q₀ j + (q j - q₀ j) := by ring
            rw [hrew]; exact addVal_add_eq_of_hasValGt v (hD_nz q₀ hq₀ j) (hb j)
          exact ⟨(hi 0).1, (hi 1).1, fun j hj => by rw [(hi 1).2]; exact hq₀.2.2.1 j hj,
            fun j hj hnot => ⟨(hq₀.2.2.2 j hj hnot).1, by rw [(hi 1).2]; exact (hq₀.2.2.2 j hj hnot).2⟩⟩
        let ψ : Fin 2 → MvLaurent 2 L :=
          ![AddMonoidAlgebra.single ![1, 0] 1,
            AddMonoidAlgebra.single ![1, 0] (α j₀) + AddMonoidAlgebra.single ![1, 1] 1]
        let H : MvLaurent 2 L := MvPolynomial.aeval ψ G
        have hdom : IsTermwiseMonomialDom v H D_ann := by
          dsimp only [H, G]; rw [map_prod]
          apply isTermwiseMonomialDom_prod; intro j _
          simp only [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, ψ,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          have hfac_eq : AddMonoidAlgebra.single (0 : Fin 2 → ℤ) (a j) * AddMonoidAlgebra.single ![1, 0] 1 +
              AddMonoidAlgebra.single 0 (b j) * (AddMonoidAlgebra.single ![1, 0] (α j₀) + AddMonoidAlgebra.single ![1, 1] 1) =
              AddMonoidAlgebra.single ![1, 0] (a j + b j * α j₀) + AddMonoidAlgebra.single ![1, 1] (b j) := by
            rw [mul_add, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
              AddMonoidAlgebra.single_mul_single, zero_add, zero_add, mul_one, mul_one,
              ← add_assoc, mvLaurent_single_add]
          change IsTermwiseMonomialDom v
            (AddMonoidAlgebra.single (0 : Fin 2 → ℤ) (a j) * AddMonoidAlgebra.single ![1, 0] 1 +
             AddMonoidAlgebra.single 0 (b j) * (AddMonoidAlgebra.single ![1, 0] (α j₀) + AddMonoidAlgebra.single ![1, 1] 1)) D_ann
          rw [hfac_eq]
          by_cases hbj : b j = 0
          · have haj : a j ≠ 0 := (hab j).resolve_right (not_not.mpr hbj)
            rw [hbj, zero_mul, add_zero, mvLaurent_single_zero, add_zero]
            exact isTermwiseMonomialDom_single v haj ![1, 0] D_ann
          · have hjB : j ∈ Bnz := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hbj⟩
            have hc_eq : a j + b j * α j₀ = b j * (α j₀ - α j) := by
              dsimp only [α]; field_simp [hbj]; ring
            by_cases hjP : j ∈ P_in
            · rw [add_comm]
              apply isTermwiseMonomialDom_binomial v (b j) hbj ![1, 1] (a j + b j * α j₀) ![1, 0] D_ann
              intro q hq
              have hgt := hq.2.2.1 j hjP
              have hdot1 : mvLaurentDotR ![1, 1] (fun s => addVal v (q s)) = addVal v (q 0) + addVal v (q 1) := by
                unfold mvLaurentDotR; rw [Fin.sum_univ_two]; simp
              have hdot2 : mvLaurentDotR ![1, 0] (fun s => addVal v (q s)) = addVal v (q 0) := by
                unfold mvLaurentDotR; rw [Fin.sum_univ_two]; simp
              rw [hdot1, hdot2, hc_eq]
              have hrew : α j₀ - α j = -(α j - α j₀) := by ring
              rw [hrew]
              have hm := hasValGt_mul_of_ge_gt v (Or.inr (le_refl (addVal v (b j)))) (hasValGt_neg v hgt)
              exact hasValGt_mono v (by linarith) hm
            · have hne_diff : α j₀ - α j ≠ 0 := fun h0 =>
                (hq_wit.2.2.2 j hjB hjP).1 (by linear_combination -h0)
              have hne_c : a j + b j * α j₀ ≠ 0 := by rw [hc_eq]; exact mul_ne_zero hbj hne_diff
              apply isTermwiseMonomialDom_binomial v (a j + b j * α j₀) hne_c ![1, 0] (b j) ![1, 1] D_ann
              intro q hq
              have hlt := (hq.2.2.2 j hjB hjP).2
              have hdot1 : mvLaurentDotR ![1, 0] (fun s => addVal v (q s)) = addVal v (q 0) := by
                unfold mvLaurentDotR; rw [Fin.sum_univ_two]; simp
              have hdot2 : mvLaurentDotR ![1, 1] (fun s => addVal v (q s)) = addVal v (q 0) + addVal v (q 1) := by
                unfold mvLaurentDotR; rw [Fin.sum_univ_two]; simp
              rw [hdot1, hdot2, hc_eq]
              have hrew : α j₀ - α j = -(α j - α j₀) := by ring
              rw [hrew, addVal_mul v hbj (neg_ne_zero.mpr fun h0 => hne_diff (by linear_combination -h0)),
                CoupledAS.addVal_neg]
              right; linarith
        have hdiv : MvPolynomial.aeval ψ G * 1 = H ^ 1 := by rw [mul_one, pow_one]
        have hch := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ H 1 1 hdiv
          D_ann hD_nz hD_valInv hdom W
        refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hch
        have hpt : ∀ q : Fin 2 → L, (fun i : Fin 2 => mvLaurentEval q (ψ i)) = ![q 0, q 0 * (α j₀ + q 1)] := fun q => by
          funext i; fin_cases i
          · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] 1) = q 0
            rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
          · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] (α j₀) + AddMonoidAlgebra.single ![1, 1] 1) = q 0 * (α j₀ + q 1)
            rw [mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single,
              Fin.prod_univ_two, Fin.prod_univ_two]; simp; ring
        constructor
        · rintro ⟨q, hqD, hG, hsol⟩
          refine ⟨q 0, q 1, hqD.1, hqD.2.1, hqD.2.2.1, hqD.2.2.2, by rwa [← hpt q], fun i => ?_⟩
          rw [mvPolyLocWnEval_congr p (W i) _ hG (hpt q).symm]; exact hsol i
        · rintro ⟨x, u, hx0, hu0, hPin, hPout, hG, hsol⟩
          let q : Fin 2 → L := ![x, u]
          have hqD : q ∈ D_ann := ⟨hx0, hu0, hPin, hPout⟩
          refine ⟨q, hqD, by rwa [hpt q], fun i => ?_⟩
          rw [mvPolyLocWnEval_congr p (W i) _ hG (hpt q)]; exact hsol i
      -- 2b. Vertex-sphere residue balls indexed by `(j₀, q, r₀) ∈ Bnz ×ˢ NePairs ×ˢ R`!
      let VTriples := (Bnz ×ˢ NePairs) ×ˢ R
      have hvert_chart : ∀ tr ∈ VTriples,
          IsFiniteUnionAffineCosetsWn p fun ξ =>
            let j₀ := tr.1.1; let π_v := α tr.1.2.2 - α tr.1.2.1; let w₀ := α j₀ + π_v * tr.2
            ∃ (x t : L) (_ : x ≠ 0) (_ : HasValGt v t 0),
              (∀ j ∈ Bnz, w₀ - α j ≠ 0 ∧ addVal v (w₀ - α j) ≤ addVal v π_v) ∧
              ∃ (hG : MvPolynomial.eval ![x, x * (w₀ + π_v * t)] G ≠ 0),
                ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
        intro tr htr
        dsimp only
        let j₀ := tr.1.1
        let π_v := α tr.1.2.2 - α tr.1.2.1
        let w₀ := α j₀ + π_v * tr.2
        have hπ_ne : π_v ≠ 0 := by
          have hq := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp htr).1).2).2
          exact sub_ne_zero.mpr hq.symm
        by_cases hvalid : ∀ j ∈ Bnz, w₀ - α j ≠ 0 ∧ addVal v (w₀ - α j) ≤ addVal v π_v
        · -- Split `t = 0` (`hfixed_slope w₀`) vs `t ∈ 𝔪_L \ {0}` (`k = 2` Tropical Engine)!
          let D_v : Set (Fin 2 → L) := {q : Fin 2 → L | q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ HasValGt v (q 1) 0}
          have hD_nz : ∀ q ∈ D_v, ∀ j : Fin 2, q j ≠ 0 := fun q hq j => by fin_cases j <;> [exact hq.1; exact hq.2.1]
          have hD_valInv : ∀ q₀ ∈ D_v, ∀ q : Fin 2 → L,
              (∀ j : Fin 2, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D_v := fun q₀ hq₀ q hb => by
            have hi : ∀ j : Fin 2, q j ≠ 0 ∧ addVal v (q j) = addVal v (q₀ j) := fun j => by
              have hrew : q j = q₀ j + (q j - q₀ j) := by ring
              rw [hrew]; exact addVal_add_eq_of_hasValGt v (hD_nz q₀ hq₀ j) (hb j)
            exact ⟨(hi 0).1, (hi 1).1, Or.inr (by rw [(hi 1).2]; exact hq₀.2.2.resolve_left hq₀.2.1)⟩
          let ψ : Fin 2 → MvLaurent 2 L :=
            ![AddMonoidAlgebra.single ![1, 0] 1,
              AddMonoidAlgebra.single ![1, 0] w₀ + AddMonoidAlgebra.single ![1, 1] π_v]
          let H : MvLaurent 2 L := MvPolynomial.aeval ψ G
          have hdom : IsTermwiseMonomialDom v H D_v := by
            dsimp only [H, G]; rw [map_prod]
            apply isTermwiseMonomialDom_prod; intro j _
            simp only [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, ψ,
              Matrix.cons_val_zero, Matrix.cons_val_one]
            have hfac_eq : AddMonoidAlgebra.single (0 : Fin 2 → ℤ) (a j) * AddMonoidAlgebra.single ![1, 0] 1 +
                AddMonoidAlgebra.single 0 (b j) * (AddMonoidAlgebra.single ![1, 0] w₀ + AddMonoidAlgebra.single ![1, 1] π_v) =
                AddMonoidAlgebra.single ![1, 0] (a j + b j * w₀) + AddMonoidAlgebra.single ![1, 1] (b j * π_v) := by
              rw [mul_add, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
                AddMonoidAlgebra.single_mul_single, zero_add, zero_add, mul_one,
                ← add_assoc, mvLaurent_single_add]
            change IsTermwiseMonomialDom v
              (AddMonoidAlgebra.single (0 : Fin 2 → ℤ) (a j) * AddMonoidAlgebra.single ![1, 0] 1 +
               AddMonoidAlgebra.single 0 (b j) * (AddMonoidAlgebra.single ![1, 0] w₀ + AddMonoidAlgebra.single ![1, 1] π_v)) D_v
            rw [hfac_eq]
            by_cases hbj : b j = 0
            · have haj : a j ≠ 0 := (hab j).resolve_right (not_not.mpr hbj)
              rw [hbj, zero_mul, zero_mul, add_zero, mvLaurent_single_zero, add_zero]
              exact isTermwiseMonomialDom_single v haj ![1, 0] D_v
            · have hjB : j ∈ Bnz := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hbj⟩
              have hc_eq : a j + b j * w₀ = b j * (w₀ - α j) := by dsimp only [α]; field_simp [hbj]; ring
              have ⟨hw_ne, hw_le⟩ := hvalid j hjB
              have hne_c : a j + b j * w₀ ≠ 0 := by rw [hc_eq]; exact mul_ne_zero hbj hw_ne
              apply isTermwiseMonomialDom_binomial v (a j + b j * w₀) hne_c ![1, 0] (b j * π_v) ![1, 1] D_v
              intro q hq
              have hdot1 : mvLaurentDotR ![1, 0] (fun s => addVal v (q s)) = addVal v (q 0) := by
                unfold mvLaurentDotR; rw [Fin.sum_univ_two]; simp
              have hdot2 : mvLaurentDotR ![1, 1] (fun s => addVal v (q s)) = addVal v (q 0) + addVal v (q 1) := by
                unfold mvLaurentDotR; rw [Fin.sum_univ_two]; simp
              have hq1_pos : 0 < addVal v (q 1) := hq.2.2.resolve_left hq.2.1
              rw [hdot1, hdot2, hc_eq, addVal_mul v hbj hw_ne]
              right; rw [addVal_mul v hbj hπ_ne]; linarith
          have hdiv : MvPolynomial.aeval ψ G * 1 = H ^ 1 := by rw [mul_one, pow_one]
          have hch := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ H 1 1 hdiv
            D_v hD_nz hD_valInv hdom W
          have hun := isFiniteUnionAffineCosetsWn_or p hch (hfixed_slope w₀)
          refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hun
          have hpt : ∀ q : Fin 2 → L, (fun i : Fin 2 => mvLaurentEval q (ψ i)) = ![q 0, q 0 * (w₀ + π_v * q 1)] := fun q => by
            funext i; fin_cases i
            · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] 1) = q 0
              rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
            · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] w₀ + AddMonoidAlgebra.single ![1, 1] π_v) = q 0 * (w₀ + π_v * q 1)
              rw [mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single,
                Fin.prod_univ_two, Fin.prod_univ_two]; simp; ring
          constructor
          · rintro (⟨q, hqD, hG, hsol⟩ | ⟨x, hx0, hG, hsol⟩)
            · refine ⟨q 0, q 1, hqD.1, hqD.2.2, hvalid, by rwa [← hpt q], fun i => ?_⟩
              rw [mvPolyLocWnEval_congr p (W i) _ hG (hpt q).symm]; exact hsol i
            · have hpt0 : ![x, x * (w₀ + π_v * 0)] = ![x, x * w₀] := by simp
              refine ⟨x, 0, hx0, Or.inl rfl, hvalid, by rwa [hpt0], fun i => ?_⟩
              rw [mvPolyLocWnEval_congr p (W i) _ hG hpt0]; exact hsol i
          · rintro ⟨x, t, hx0, ht, _, hG, hsol⟩
            by_cases ht0 : t = 0
            · subst ht0; right
              have hpt0 : ![x, x * (w₀ + π_v * 0)] = ![x, x * w₀] := by simp
              refine ⟨x, hx0, by rwa [← hpt0], fun i => ?_⟩
              rw [mvPolyLocWnEval_congr p (W i) _ hG hpt0.symm]; exact hsol i
            · left; let q : Fin 2 → L := ![x, t]
              have hqD : q ∈ D_v := ⟨hx0, ht0, ht⟩
              refine ⟨q, hqD, by rwa [hpt q], fun i => ?_⟩
              rw [mvPolyLocWnEval_congr p (W i) _ hG (hpt q)]; exact hsol i
        · refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_false p)
          simp only [false_iff, not_exists]; intro _ _ _ _ h; exact hvalid h.1
      have hbi_ann := isFiniteUnionAffineCosetsWn_biUnion p (Bnz ×ˢ Bnz.powerset) _ hann_chart
      have hbi_vert := isFiniteUnionAffineCosetsWn_biUnion p VTriples _ hvert_chart
      have hun := isFiniteUnionAffineCosetsWn_or p hbi_ann hbi_vert
      refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hun
      constructor
      · rintro (⟨pair, _, x, u, hx0, _, _, _, hG, hsol⟩ | ⟨tr, _, x, t, hx0, _, _, hG, hsol⟩)
        · exact ⟨x, x * (α pair.1 + u), hx0, hG, hsol⟩
        · exact ⟨x, x * ((α tr.1.1 + (α tr.1.2.2 - α tr.1.2.1) * tr.2) + (α tr.1.2.2 - α tr.1.2.1) * t), hx0, hG, hsol⟩
      · rintro ⟨x, y, hx0, hG, hsol⟩
        set w : L := y / x
        have hy_eq : y = x * w := by dsimp only [w]; field_simp [hx0]
        have hw_ne_α : ∀ j ∈ Bnz, w - α j ≠ 0 := fun j hj h0 => by
          have hbj : b j ≠ 0 := (Finset.mem_filter.mp hj).2
          apply hG; rw [hev_G]
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by
            have h1 : w = α j := sub_eq_zero.mp h0
            rw [hy_eq, h1]; dsimp only [α]; field_simp [hbj]; ring)
        obtain ⟨j₀, hj₀_B, hj₀_max⟩ := Finset.exists_max_image Bnz (fun j => addVal v (w - α j)) hBne
        set u : L := w - α j₀
        have hu_ne : u ≠ 0 := hw_ne_α j₀ hj₀_B
        by_cases hV : addVal v u ∈ V_P
        · right
          obtain ⟨q_pair, hq_mem, hq_val⟩ := Finset.mem_image.mp hV
          set π_v : L := α q_pair.2 - α q_pair.1
          have hπ_ne : π_v ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hq_mem).2.symm
          have hu_div_ge : HasValGe v (u / π_v) 0 := by
            right; rw [div_eq_mul_inv, addVal_mul v hu_ne (inv_ne_zero hπ_ne),
              CoupledAS.addVal_inv v hπ_ne, ← hq_val, add_neg_cancel]
          obtain ⟨r₀, hr₀_R, hr₀_gt⟩ := hR_cov (u / π_v) hu_div_ge
          set t : L := u / π_v - r₀
          set w₀ : L := α j₀ + π_v * r₀
          have hw_eq : w = w₀ + π_v * t := by dsimp only [w₀, t, u]; field_simp [hπ_ne]; ring
          have hvalid : ∀ j ∈ Bnz, w₀ - α j ≠ 0 ∧ addVal v (w₀ - α j) ≤ addVal v π_v := fun j hj => by
            have hle : addVal v (w - α j) ≤ addVal v π_v := by rw [hq_val]; exact hj₀_max j hj
            have hπt_gt : HasValGt v (-(π_v * t)) (addVal v (w - α j)) := by
              have hm := hasValGt_mul_of_ge_gt v (Or.inr (le_refl (addVal v π_v))) hr₀_gt
              rw [add_zero] at hm
              exact hasValGt_mono v hle (hasValGt_neg v hm)
            have hrew : w₀ - α j = (w - α j) + (-(π_v * t)) := by rw [hw_eq]; ring
            have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v (hw_ne_α j hj) hπt_gt
            rw [← hrew] at hne hval
            exact ⟨hne, by rw [hval]; exact hle⟩
          refine ⟨((j₀, q_pair), r₀),
            Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hj₀_B, hq_mem⟩, hr₀_R⟩,
            x, t, hx0, hr₀_gt, hvalid, ?_, ?_⟩
          · have hpt : ![x, x * (w₀ + π_v * t)] = ![x, y] := by rw [← hw_eq, ← hy_eq]
            rwa [hpt]
          · intro i; convert hsol i using 1
            have hpt : ![x, x * (w₀ + π_v * t)] = ![x, y] := by rw [← hw_eq, ← hy_eq]
            have hcongr : ∀ (u₁ u₂ : Fin 2 → L) (hu₁ : MvPolynomial.eval u₁ G ≠ 0) (hu₂ : MvPolynomial.eval u₂ G ≠ 0),
                u₁ = u₂ → mvPolyLocWnEval p (W i) hu₁ = mvPolyLocWnEval p (W i) hu₂ := by
              rintro u₁ _ hu₁ hu₂ rfl; rfl
            exact hcongr _ _ _ _ hpt
        · left
          let P_in : Finset (Fin r) := Bnz.filter fun j => HasValGt v (α j - α j₀) (addVal v u)
          have hPin_sub : P_in ∈ Bnz.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ Bnz)
          have hPout : ∀ j ∈ Bnz, j ∉ P_in → α j - α j₀ ≠ 0 ∧ addVal v (α j - α j₀) < addVal v u := fun j hj hnot => by
            have hnot_gt : ¬ HasValGt v (α j - α j₀) (addVal v u) := fun h =>
              hnot (Finset.mem_filter.mpr ⟨hj, h⟩)
            have hne_α : α j - α j₀ ≠ 0 := fun h0 => hnot_gt (Or.inl h0)
            have hle : addVal v (α j - α j₀) ≤ addVal v u := not_lt.mp fun hgt => hnot_gt (Or.inr hgt)
            have hmemV : addVal v (α j - α j₀) ∈ V_P :=
              Finset.mem_image.mpr ⟨(j₀, j), Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨hj₀_B, hj⟩, fun heq => hne_α (by rw [heq, sub_self])⟩, rfl⟩
            exact ⟨hne_α, lt_of_le_of_ne hle fun heq => hV (heq ▸ hmemV)⟩
          refine ⟨(j₀, P_in), Finset.mem_product.mpr ⟨hj₀_B, hPin_sub⟩, x, u, hx0, hu_ne,
            fun j hj => (Finset.mem_filter.mp hj).2, hPout, ?_, ?_⟩
          · have hpt : ![x, x * (α j₀ + u)] = ![x, y] := by dsimp only [u]; rw [add_sub_cancel, ← hy_eq]
            rwa [hpt]
          · intro i; convert hsol i using 1
            have hpt : ![x, x * (α j₀ + u)] = ![x, y] := by dsimp only [u]; rw [add_sub_cancel, ← hy_eq]
            have hcongr : ∀ (u₁ u₂ : Fin 2 → L) (hu₁ : MvPolynomial.eval u₁ G ≠ 0) (hu₂ : MvPolynomial.eval u₂ G ≠ 0),
                u₁ = u₂ → mvPolyLocWnEval p (W i) hu₁ = mvPolyLocWnEval p (W i) hu₂ := by
              rintro u₁ _ hu₁ hu₂ rfl; rfl
            exact hcongr _ _ _ _ hpt
  have hun := isFiniteUnionAffineCosetsWn_or p hx0_slice hxnz_slice
  refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hun
  constructor
  · rintro (⟨y, hG, hsol⟩ | ⟨x, y, _, hG, hsol⟩)
    · exact ⟨0, y, hG, hsol⟩
    · exact ⟨x, y, hG, hsol⟩
  · rintro ⟨x, y, hG, hsol⟩
    by_cases hx0 : x = 0
    · left; subst hx0; exact ⟨y, hG, hsol⟩
    · right; exact ⟨x, y, hx0, hG, hsol⟩

/-! ### 4.4 Singular Cuspidal Cubic `G(X, Y) = Y² - X³` (ALL `n ≥ 1`, ALL `p ≥ 2`!) -/

/-- **THEOREM 4D (Singular Cuspidal Cubic `G(X, Y) = Y² - X³`, ALL `n ≥ 1`, ALL `p ≥ 2`!):**
Via the global birational parameterization `X = S⁻² U, Y = S⁻³ U` (`Y² - X³ = S⁻⁶ U² (1 - U)`),
under `PerfectRing L p`, `hHensel`, `hNontriv`, `hFinResidue` (NO `IsHenselianVal v` needed!),
the global $W_n$-image of ANY rational Witt tuple `W : Fin m → Wn p n (Localization.Away (Y² - X³))`
on `{(x, y) ∈ L² | y² ≠ x³}` is a **FINITE UNION OF AFFINE `ℤ/p^nℤ`-COSETS**! -/
theorem rat2_cuspidal_cubic_global_finite_union_cosets_Wn [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n m : ℕ} (hn : 1 ≤ n)
    (W : Fin m → Wn p n (Localization.Away
      (MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.X (0 : Fin 2) ^ 3))) :
    let G : MvPolynomial (Fin 2) L := MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.X (0 : Fin 2) ^ 3
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  classical
  dsimp only
  have hFinRes := hFinResidue_imp_hFinRes v p hHensel hFinResidue
  obtain ⟨R, hR_int, hR_cov⟩ := hFinResidue
  let G : MvPolynomial (Fin 2) L := MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.X (0 : Fin 2) ^ 3
  have hev_G : ∀ x y : L, MvPolynomial.eval ![x, y] G = y ^ 2 - x ^ 3 := fun x y => by
    dsimp only [G]; simp
  let D1 : Set (Fin 1 → L) := {q : Fin 1 → L | ∀ j : Fin 1, q j ≠ 0}
  have hD1_valInv : ∀ q₀ ∈ D1, ∀ q : Fin 1 → L,
      (∀ j : Fin 1, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D1 := fun q₀ hq₀ q hb j => by
    have hrew : q j = q₀ j + (q j - q₀ j) := by ring
    rw [hrew]; exact (addVal_add_eq_of_hasValGt v (hq₀ j) (hb j)).1
  -- 1. Axis `x = 0` (`G(0, y) = y²`):
  let ψx0 : Fin 2 → MvLaurent 1 L := ![0, AddMonoidAlgebra.single ![1] 1]
  have hmon_x0 : MvPolynomial.aeval ψx0 G = AddMonoidAlgebra.single ![2] 1 := by
    dsimp only [G, ψx0]; simp only [map_sub, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_pow (by norm_num : 3 ≠ 0), sub_zero]
    rw [pow_two, AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1; funext j; rw [Subsingleton.elim j 0]; simp
  have hx0 := rat2_laurent_unit_chart_Wn v p hHensel hNontriv hFinRes hn G ψx0 ![2] 1 one_ne_zero hmon_x0
    D1 (fun _ h => h) hD1_valInv W
  -- 2. Axis `y = 0` (`G(x, 0) = -x³`):
  let ψy0 : Fin 2 → MvLaurent 1 L := ![AddMonoidAlgebra.single ![1] 1, 0]
  have hmon_y0 : MvPolynomial.aeval ψy0 G = AddMonoidAlgebra.single ![3] (-1) := by
    dsimp only [G, ψy0]; simp only [map_sub, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_pow (by norm_num : 2 ≠ 0), zero_sub]
    rw [pow_succ, pow_two, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
      mvLaurent_single_neg, one_mul, one_mul]
    congr 1; funext j; rw [Subsingleton.elim j 0]; simp
  have hy0 := rat2_laurent_unit_chart_Wn v p hHensel hNontriv hFinRes hn G ψy0 ![3] (-1) (neg_ne_zero.mpr one_ne_zero)
    hmon_y0 D1 (fun _ h => h) hD1_valInv W
  -- 3. Open tropical complement `2 v(y) ≠ 3 v(x)`:
  let ψ2 : Fin 2 → MvLaurent 2 L := ![AddMonoidAlgebra.single ![1, 0] 1, AddMonoidAlgebra.single ![0, 1] 1]
  have hH2 : MvPolynomial.aeval ψ2 G =
      AddMonoidAlgebra.single ![0, 2] 1 + AddMonoidAlgebra.single ![3, 0] (-1) := by
    dsimp only [G, ψ2]; simp only [map_sub, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [pow_two, pow_succ, pow_two, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, sub_eq_add_neg, mvLaurent_single_neg, one_mul, one_mul]
    congr 1
    · congr 1; funext j; fin_cases j <;> simp
    · congr 1; funext j; fin_cases j <;> simp
  let D_lt : Set (Fin 2 → L) := {q : Fin 2 → L | q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ 2 * addVal v (q 1) < 3 * addVal v (q 0)}
  let D_gt : Set (Fin 2 → L) := {q : Fin 2 → L | q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ 3 * addVal v (q 0) < 2 * addVal v (q 1)}
  have hdom_lt : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ2 G) D_lt := by
    rw [hH2]
    apply isTermwiseMonomialDom_binomial v 1 one_ne_zero ![0, 2] (-1) ![3, 0] D_lt
    intro q hq
    have hd1 : mvLaurentDotR ![0, 2] (fun s => addVal v (q s)) = 2 * addVal v (q 1) := by
      unfold mvLaurentDotR; rw [Fin.sum_univ_two]; simp
    have hd2 : mvLaurentDotR ![3, 0] (fun s => addVal v (q s)) = 3 * addVal v (q 0) := by
      unfold mvLaurentDotR; rw [Fin.sum_univ_two]; simp
    rw [hd1, hd2, addVal_one]; right; rw [CoupledAS.addVal_neg, addVal_one]; linarith [hq.2.2]
  have hdom_gt : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ2 G) D_gt := by
    rw [hH2, add_comm]
    apply isTermwiseMonomialDom_binomial v (-1) (neg_ne_zero.mpr one_ne_zero) ![3, 0] 1 ![0, 2] D_gt
    intro q hq
    have hd1 : mvLaurentDotR ![3, 0] (fun s => addVal v (q s)) = 3 * addVal v (q 0) := by
      unfold mvLaurentDotR; rw [Fin.sum_univ_two]; simp
    have hd2 : mvLaurentDotR ![0, 2] (fun s => addVal v (q s)) = 2 * addVal v (q 1) := by
      unfold mvLaurentDotR; rw [Fin.sum_univ_two]; simp
    rw [hd1, hd2, CoupledAS.addVal_neg, addVal_one]; right; rw [addVal_one]; linarith [hq.2.2]
  have hch_lt := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ2 (MvPolynomial.aeval ψ2 G) 1 1
    (by rw [mul_one, pow_one]) D_lt (fun q hq j => by fin_cases j <;> [exact hq.1; exact hq.2.1])
    (fun q₀ hq₀ q hb => by
      have hi : ∀ j : Fin 2, q j ≠ 0 ∧ addVal v (q j) = addVal v (q₀ j) := fun j => by
        have hrew : q j = q₀ j + (q j - q₀ j) := by ring
        rw [hrew]; exact addVal_add_eq_of_hasValGt v (by fin_cases j <;> [exact hq₀.1; exact hq₀.2.1]) (hb j)
      exact ⟨(hi 0).1, (hi 1).1, by rw [(hi 0).2, (hi 1).2]; exact hq₀.2.2⟩) hdom_lt W
  have hch_gt := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ2 (MvPolynomial.aeval ψ2 G) 1 1
    (by rw [mul_one, pow_one]) D_gt (fun q hq j => by fin_cases j <;> [exact hq.1; exact hq.2.1])
    (fun q₀ hq₀ q hb => by
      have hi : ∀ j : Fin 2, q j ≠ 0 ∧ addVal v (q j) = addVal v (q₀ j) := fun j => by
        have hrew : q j = q₀ j + (q j - q₀ j) := by ring
        rw [hrew]; exact addVal_add_eq_of_hasValGt v (by fin_cases j <;> [exact hq₀.1; exact hq₀.2.1]) (hb j)
      exact ⟨(hi 0).1, (hi 1).1, by rw [(hi 0).2, (hi 1).2]; exact hq₀.2.2⟩) hdom_gt W
  -- 4. Tropical line `2 v(y) = 3 v(x)`: `x = s⁻² u, y = s⁻³ u` (`s = x/y ≠ 0`, `u = x³/y² ∈ 𝒪_Lˣ`, `u ≠ 1`)!
  -- 4a. Near `u = 1`: `u = 1 - z` (`z ∈ 𝔪_L \ {0}`) ⇒ `G = s⁻⁶ (1 - z)² z`!
  let D_near1 : Set (Fin 2 → L) := {q : Fin 2 → L | q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ HasValGt v (q 1) 0}
  let ψ_near1 : Fin 2 → MvLaurent 2 L :=
    ![AddMonoidAlgebra.single ![-2, 0] 1 + AddMonoidAlgebra.single ![-2, 1] (-1),
      AddMonoidAlgebra.single ![-3, 0] 1 + AddMonoidAlgebra.single ![-3, 1] (-1)]
  have hH_near1 : MvPolynomial.aeval ψ_near1 G =
      AddMonoidAlgebra.single ![-6, 1] 1 *
      (AddMonoidAlgebra.single ![0, 0] 1 + AddMonoidAlgebra.single ![0, 1] (-1)) ^ 2 := by
    let S2 : MvLaurent 2 L := AddMonoidAlgebra.single ![-2, 0] 1
    let S3 : MvLaurent 2 L := AddMonoidAlgebra.single ![-3, 0] 1
    let U : MvLaurent 2 L := AddMonoidAlgebra.single ![0, 0] 1 + AddMonoidAlgebra.single ![0, 1] (-1)
    let Z : MvLaurent 2 L := AddMonoidAlgebra.single ![0, 1] 1
    have h1 : ψ_near1 0 = S2 * U := by
      simp only [ψ_near1, S2, U, Matrix.cons_val_zero]
      rw [mul_add, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
        one_mul, one_mul]
      congr 1
      · congr 1; funext j; fin_cases j <;> simp
      · congr 1; funext j; fin_cases j <;> simp
    have h2 : ψ_near1 1 = S3 * U := by
      simp only [ψ_near1, S3, U, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [mul_add, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
        one_mul, one_mul]
      congr 1
      · congr 1; funext j; fin_cases j <;> simp
      · congr 1; funext j; fin_cases j <;> simp
    have hS : S3 ^ 2 = S2 ^ 3 := by
      dsimp only [S3, S2]; rw [pow_two, pow_succ, pow_two, AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, one_mul, one_mul]
      congr 1; funext j; fin_cases j <;> simp
    have hS6Z : S3 ^ 2 * Z = AddMonoidAlgebra.single ![-6, 1] 1 := by
      dsimp only [S3, Z]; rw [pow_two, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
        one_mul, one_mul]
      congr 1; funext j; fin_cases j <;> simp
    have h1mU : (1 : MvLaurent 2 L) - U = Z := by
      dsimp only [U, Z]; rw [AddMonoidAlgebra.one_def]
      have h0 : (0 : Fin 2 → ℤ) = ![0, 0] := by funext j; fin_cases j <;> rfl
      rw [h0, sub_eq_add_neg, neg_add, mvLaurent_single_neg, mvLaurent_single_neg, neg_neg,
        ← add_assoc, mvLaurent_single_add, add_neg_cancel, mvLaurent_single_zero, zero_add]
    dsimp only [G]; simp only [map_sub, map_pow, MvPolynomial.aeval_X]
    rw [h1, h2, mul_pow, mul_pow, ← hS]
    calc S3 ^ 2 * U ^ 2 - S3 ^ 2 * U ^ 3 = (S3 ^ 2 * (1 - U)) * U ^ 2 := by ring
      _ = (S3 ^ 2 * Z) * U ^ 2 := by rw [h1mU]
      _ = AddMonoidAlgebra.single ![-6, 1] 1 * U ^ 2 := by rw [hS6Z]
  have hdom_near1 : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ_near1 G) D_near1 := by
    rw [hH_near1, pow_two]
    have hU : IsTermwiseMonomialDom v (AddMonoidAlgebra.single ![0, 0] 1 + AddMonoidAlgebra.single ![0, 1] (-1)) D_near1 := by
      apply isTermwiseMonomialDom_binomial v 1 one_ne_zero ![0, 0] (-1) ![0, 1] D_near1
      intro q hq
      have hd1 : mvLaurentDotR ![0, 0] (fun s => addVal v (q s)) = 0 := by unfold mvLaurentDotR; rw [Fin.sum_univ_two]; simp
      have hd2 : mvLaurentDotR ![0, 1] (fun s => addVal v (q s)) = addVal v (q 1) := by unfold mvLaurentDotR; rw [Fin.sum_univ_two]; simp
      rw [hd1, hd2, addVal_one]; right; rw [CoupledAS.addVal_neg, addVal_one]; linarith [hq.2.2.resolve_left hq.2.1]
    exact isTermwiseMonomialDom_mul v (isTermwiseMonomialDom_single v one_ne_zero ![-6, 1] D_near1)
      (isTermwiseMonomialDom_mul v hU hU)
  have hch_near1 := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ_near1 (MvPolynomial.aeval ψ_near1 G) 1 1
    (by rw [mul_one, pow_one]) D_near1 (fun q hq j => by fin_cases j <;> [exact hq.1; exact hq.2.1])
    (fun q₀ hq₀ q hb => by
      have hi : ∀ j : Fin 2, q j ≠ 0 ∧ addVal v (q j) = addVal v (q₀ j) := fun j => by
        have hrew : q j = q₀ j + (q j - q₀ j) := by ring
        rw [hrew]; exact addVal_add_eq_of_hasValGt v (by fin_cases j <;> [exact hq₀.1; exact hq₀.2.1]) (hb j)
      exact ⟨(hi 0).1, (hi 1).1, Or.inr (by rw [(hi 1).2]; exact hq₀.2.2.resolve_left hq₀.2.1)⟩) hdom_near1 W
  -- 4b. Away from `u = 0, 1`: residue class `r ∈ R` with `r ∉ 𝔪_L ∧ 1 - r ∉ 𝔪_L`, `u = r + w` (`w ∈ 𝔪_L`)!
  have hoff1_chart : ∀ r₀ ∈ R,
      IsFiniteUnionAffineCosetsWn p fun ξ =>
        ∃ (s w : L) (_ : s ≠ 0) (_ : HasValGt v w 0),
          (r₀ ≠ 0 ∧ addVal v r₀ = 0) ∧ (1 - r₀ ≠ 0 ∧ addVal v (1 - r₀) = 0) ∧
          ∃ (hG : MvPolynomial.eval ![s⁻¹ ^ 2 * (r₀ + w), s⁻¹ ^ 3 * (r₀ + w)] G ≠ 0),
            ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
    intro r₀ _
    by_cases hgood : (r₀ ≠ 0 ∧ addVal v r₀ = 0) ∧ (1 - r₀ ≠ 0 ∧ addVal v (1 - r₀) = 0)
    · -- Split `w = 0` (`k = 1` unit monomial `s⁻⁶ r₀²(1-r₀)`) vs `w ∈ 𝔪_L \ {0}` (`k = 2`)!
      let ψ_w0 : Fin 2 → MvLaurent 1 L :=
        ![AddMonoidAlgebra.single ![-2] r₀, AddMonoidAlgebra.single ![-3] r₀]
      have hmon_w0 : MvPolynomial.aeval ψ_w0 G = AddMonoidAlgebra.single ![-6] (r₀ ^ 2 * (1 - r₀)) := by
        dsimp only [G, ψ_w0]; simp only [map_sub, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [pow_two, pow_succ, pow_two, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
          AddMonoidAlgebra.single_mul_single]
        have heq1 : (![-3] : Fin 1 → ℤ) + ![-3] = ![-6] := by funext j; rw [Subsingleton.elim j 0]; simp
        have heq2 : (![-2] : Fin 1 → ℤ) + ![-2] + ![-2] = ![-6] := by funext j; rw [Subsingleton.elim j 0]; simp
        rw [heq1, heq2, sub_eq_add_neg, mvLaurent_single_neg, mvLaurent_single_add]; congr 1; ring
      have hc_w0 : r₀ ^ 2 * (1 - r₀) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hgood.1.1) hgood.2.1
      have hch_w0 := rat2_laurent_unit_chart_Wn v p hHensel hNontriv hFinRes hn G ψ_w0 ![-6] _ hc_w0 hmon_w0
        D1 (fun _ h => h) hD1_valInv W
      let ψ_wnz : Fin 2 → MvLaurent 2 L :=
        ![AddMonoidAlgebra.single ![-2, 0] r₀ + AddMonoidAlgebra.single ![-2, 1] 1,
          AddMonoidAlgebra.single ![-3, 0] r₀ + AddMonoidAlgebra.single ![-3, 1] 1]
      have hH_wnz : MvPolynomial.aeval ψ_wnz G =
          AddMonoidAlgebra.single ![-6, 0] 1 *
          (AddMonoidAlgebra.single ![0, 0] r₀ + AddMonoidAlgebra.single ![0, 1] 1) ^ 2 *
          (AddMonoidAlgebra.single ![0, 0] (1 - r₀) + AddMonoidAlgebra.single ![0, 1] (-1)) := by
        let S2 : MvLaurent 2 L := AddMonoidAlgebra.single ![-2, 0] 1
        let S3 : MvLaurent 2 L := AddMonoidAlgebra.single ![-3, 0] 1
        let U : MvLaurent 2 L := AddMonoidAlgebra.single ![0, 0] r₀ + AddMonoidAlgebra.single ![0, 1] 1
        have h1 : ψ_wnz 0 = S2 * U := by
          simp only [ψ_wnz, S2, U, Matrix.cons_val_zero]
          rw [mul_add, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
            one_mul, one_mul]
          congr 1
          · congr 1; funext j; fin_cases j <;> simp
          · congr 1; funext j; fin_cases j <;> simp
        have h2 : ψ_wnz 1 = S3 * U := by
          simp only [ψ_wnz, S3, U, Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [mul_add, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
            one_mul, one_mul]
          congr 1
          · congr 1; funext j; fin_cases j <;> simp
          · congr 1; funext j; fin_cases j <;> simp
        have hS : S3 ^ 2 = S2 ^ 3 := by
          dsimp only [S3, S2]; rw [pow_two, pow_succ, pow_two, AddMonoidAlgebra.single_mul_single,
            AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, one_mul, one_mul]
          congr 1; funext j; fin_cases j <;> simp
        have hS6 : S3 ^ 2 = AddMonoidAlgebra.single ![-6, 0] 1 := by
          dsimp only [S3]; rw [pow_two, AddMonoidAlgebra.single_mul_single, one_mul]
          congr 1; funext j; fin_cases j <;> simp
        have h1mU : (1 : MvLaurent 2 L) - U =
            AddMonoidAlgebra.single ![0, 0] (1 - r₀) + AddMonoidAlgebra.single ![0, 1] (-1) := by
          dsimp only [U]; rw [AddMonoidAlgebra.one_def]
          have h0 : (0 : Fin 2 → ℤ) = ![0, 0] := by funext j; fin_cases j <;> rfl
          rw [h0, sub_eq_add_neg, neg_add, mvLaurent_single_neg, mvLaurent_single_neg, ← add_assoc,
            mvLaurent_single_add, sub_eq_add_neg]
        dsimp only [G]; simp only [map_sub, map_pow, MvPolynomial.aeval_X]
        rw [h1, h2, mul_pow, mul_pow, ← hS, ← h1mU, ← hS6]; ring
      have hdom_wnz : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ_wnz G) D_near1 := by
        rw [hH_wnz, pow_two]
        have hU : IsTermwiseMonomialDom v (AddMonoidAlgebra.single ![0, 0] r₀ + AddMonoidAlgebra.single ![0, 1] 1) D_near1 := by
          apply isTermwiseMonomialDom_binomial v r₀ hgood.1.1 ![0, 0] 1 ![0, 1] D_near1
          intro q hq
          have hd1 : mvLaurentDotR ![0, 0] (fun s => addVal v (q s)) = 0 := by unfold mvLaurentDotR; rw [Fin.sum_univ_two]; simp
          have hd2 : mvLaurentDotR ![0, 1] (fun s => addVal v (q s)) = addVal v (q 1) := by unfold mvLaurentDotR; rw [Fin.sum_univ_two]; simp
          rw [hd1, hd2, hgood.1.2]; right; rw [addVal_one]; linarith [hq.2.2.resolve_left hq.2.1]
        have h1mU : IsTermwiseMonomialDom v (AddMonoidAlgebra.single ![0, 0] (1 - r₀) + AddMonoidAlgebra.single ![0, 1] (-1)) D_near1 := by
          apply isTermwiseMonomialDom_binomial v (1 - r₀) hgood.2.1 ![0, 0] (-1) ![0, 1] D_near1
          intro q hq
          have hd1 : mvLaurentDotR ![0, 0] (fun s => addVal v (q s)) = 0 := by unfold mvLaurentDotR; rw [Fin.sum_univ_two]; simp
          have hd2 : mvLaurentDotR ![0, 1] (fun s => addVal v (q s)) = addVal v (q 1) := by unfold mvLaurentDotR; rw [Fin.sum_univ_two]; simp
          rw [hd1, hd2, hgood.2.2]; right; rw [CoupledAS.addVal_neg, addVal_one]; linarith [hq.2.2.resolve_left hq.2.1]
        exact isTermwiseMonomialDom_mul v
          (isTermwiseMonomialDom_mul v (isTermwiseMonomialDom_single v one_ne_zero ![-6, 0] D_near1)
            (isTermwiseMonomialDom_mul v hU hU)) h1mU
      have hch_wnz := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ_wnz (MvPolynomial.aeval ψ_wnz G) 1 1
        (by rw [mul_one, pow_one]) D_near1 (fun q hq j => by fin_cases j <;> [exact hq.1; exact hq.2.1])
        (fun q₀ hq₀ q hb => by
          have hi : ∀ j : Fin 2, q j ≠ 0 ∧ addVal v (q j) = addVal v (q₀ j) := fun j => by
            have hrew : q j = q₀ j + (q j - q₀ j) := by ring
            rw [hrew]; exact addVal_add_eq_of_hasValGt v (by fin_cases j <;> [exact hq₀.1; exact hq₀.2.1]) (hb j)
          exact ⟨(hi 0).1, (hi 1).1, Or.inr (by rw [(hi 1).2]; exact hq₀.2.2.resolve_left hq₀.2.1)⟩) hdom_wnz W
      have hun := isFiniteUnionAffineCosetsWn_or p hch_w0 hch_wnz
      refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hun
      constructor
      · rintro (⟨q, hqD, hG, hsol⟩ | ⟨q, hqD, hG, hsol⟩)
        · have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_w0 i)) = ![(q 0)⁻¹ ^ 2 * r₀, (q 0)⁻¹ ^ 3 * r₀] := by
            funext i; fin_cases i
            · change mvLaurentEval q (AddMonoidAlgebra.single ![-2] r₀) = (q 0)⁻¹ ^ 2 * r₀
              rw [mvLaurentEval_single]; simp [zpow_neg, inv_pow, mul_comm]
            · change mvLaurentEval q (AddMonoidAlgebra.single ![-3] r₀) = (q 0)⁻¹ ^ 3 * r₀
              rw [mvLaurentEval_single]; simp [zpow_neg, inv_pow, mul_comm]
          have hpt0 : ![(q 0)⁻¹ ^ 2 * (r₀ + 0), (q 0)⁻¹ ^ 3 * (r₀ + 0)] =
              (fun i : Fin 2 => mvLaurentEval q (ψ_w0 i)) := by rw [hpt]; simp
          refine ⟨q 0, 0, hqD 0, Or.inl rfl, hgood.1, hgood.2, by rwa [hpt0], fun i => ?_⟩
          rw [mvPolyLocWnEval_congr p (W i) _ hG hpt0]; exact hsol i
        · have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_wnz i)) =
              ![(q 0)⁻¹ ^ 2 * (r₀ + q 1), (q 0)⁻¹ ^ 3 * (r₀ + q 1)] := by
            funext i; fin_cases i
            · change mvLaurentEval q (AddMonoidAlgebra.single ![-2, 0] r₀ + AddMonoidAlgebra.single ![-2, 1] 1) =
                (q 0)⁻¹ ^ 2 * (r₀ + q 1)
              rw [mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single,
                Fin.prod_univ_two, Fin.prod_univ_two]; simp [zpow_neg, inv_pow]; ring
            · change mvLaurentEval q (AddMonoidAlgebra.single ![-3, 0] r₀ + AddMonoidAlgebra.single ![-3, 1] 1) =
                (q 0)⁻¹ ^ 3 * (r₀ + q 1)
              rw [mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single,
                Fin.prod_univ_two, Fin.prod_univ_two]; simp [zpow_neg, inv_pow]; ring
          refine ⟨q 0, q 1, hqD.1, hqD.2.2, hgood.1, hgood.2, by rwa [← hpt], fun i => ?_⟩
          rw [mvPolyLocWnEval_congr p (W i) _ hG hpt.symm]; exact hsol i
      · rintro ⟨s, w, hs0, hw_gt, _, _, hG, hsol⟩
        by_cases hw0 : w = 0
        · subst hw0; left
          let q : Fin 1 → L := ![s]
          have hqD : q ∈ D1 := fun j => by rw [Subsingleton.elim j 0]; exact hs0
          have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_w0 i)) = ![s⁻¹ ^ 2 * (r₀ + 0), s⁻¹ ^ 3 * (r₀ + 0)] := by
            funext i; fin_cases i
            · change mvLaurentEval q (AddMonoidAlgebra.single ![-2] r₀) = s⁻¹ ^ 2 * (r₀ + 0)
              rw [mvLaurentEval_single]; simp [q, zpow_neg, inv_pow, mul_comm]
            · change mvLaurentEval q (AddMonoidAlgebra.single ![-3] r₀) = s⁻¹ ^ 3 * (r₀ + 0)
              rw [mvLaurentEval_single]; simp [q, zpow_neg, inv_pow, mul_comm]
          refine ⟨q, hqD, by rwa [hpt], fun i => ?_⟩
          rw [mvPolyLocWnEval_congr p (W i) _ hG hpt]; exact hsol i
        · right
          let q : Fin 2 → L := ![s, w]
          have hqD : q ∈ D_near1 := ⟨hs0, hw0, hw_gt⟩
          have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_wnz i)) = ![s⁻¹ ^ 2 * (r₀ + w), s⁻¹ ^ 3 * (r₀ + w)] := by
            funext i; fin_cases i
            · change mvLaurentEval q (AddMonoidAlgebra.single ![-2, 0] r₀ + AddMonoidAlgebra.single ![-2, 1] 1) =
                s⁻¹ ^ 2 * (r₀ + w)
              rw [mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single,
                Fin.prod_univ_two, Fin.prod_univ_two]; simp [q, zpow_neg, inv_pow]; ring
            · change mvLaurentEval q (AddMonoidAlgebra.single ![-3, 0] r₀ + AddMonoidAlgebra.single ![-3, 1] 1) =
                s⁻¹ ^ 3 * (r₀ + w)
              rw [mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single,
                Fin.prod_univ_two, Fin.prod_univ_two]; simp [q, zpow_neg, inv_pow]; ring
          refine ⟨q, hqD, by rwa [hpt], fun i => ?_⟩
          rw [mvPolyLocWnEval_congr p (W i) _ hG hpt]; exact hsol i
    · refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_false p)
      simp only [false_iff, not_exists]; intro _ _ _ _ h; exact hgood ⟨h.1, h.2.1⟩
  have hbi_off1 := isFiniteUnionAffineCosetsWn_biUnion p R _ hoff1_chart
  have hun := isFiniteUnionAffineCosetsWn_or p
    (isFiniteUnionAffineCosetsWn_or p hx0 hy0)
    (isFiniteUnionAffineCosetsWn_or p (isFiniteUnionAffineCosetsWn_or p hch_lt hch_gt)
      (isFiniteUnionAffineCosetsWn_or p hch_near1 hbi_off1))
  refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hun
  have hvec2 : ∀ u : Fin 2 → L, ![u 0, u 1] = u := fun u => by funext i; fin_cases i <;> rfl
  constructor
  · rintro ((⟨q, _, hG, hsol⟩ | ⟨q, _, hG, hsol⟩) | ((⟨q, _, hG, hsol⟩ | ⟨q, _, hG, hsol⟩) |
      (⟨q, _, hG, hsol⟩ | ⟨r₀, _, s, w, _, _, _, _, hG, hsol⟩)))
    · have hp := hvec2 (fun i => mvLaurentEval q (ψx0 i))
      refine ⟨mvLaurentEval q (ψx0 0), mvLaurentEval q (ψx0 1), by rwa [hp], fun i => ?_⟩
      rw [mvPolyLocWnEval_congr p (W i) _ hG hp]; exact hsol i
    · have hp := hvec2 (fun i => mvLaurentEval q (ψy0 i))
      refine ⟨mvLaurentEval q (ψy0 0), mvLaurentEval q (ψy0 1), by rwa [hp], fun i => ?_⟩
      rw [mvPolyLocWnEval_congr p (W i) _ hG hp]; exact hsol i
    · have hp := hvec2 (fun i => mvLaurentEval q (ψ2 i))
      refine ⟨mvLaurentEval q (ψ2 0), mvLaurentEval q (ψ2 1), by rwa [hp], fun i => ?_⟩
      rw [mvPolyLocWnEval_congr p (W i) _ hG hp]; exact hsol i
    · have hp := hvec2 (fun i => mvLaurentEval q (ψ2 i))
      refine ⟨mvLaurentEval q (ψ2 0), mvLaurentEval q (ψ2 1), by rwa [hp], fun i => ?_⟩
      rw [mvPolyLocWnEval_congr p (W i) _ hG hp]; exact hsol i
    · have hp := hvec2 (fun i => mvLaurentEval q (ψ_near1 i))
      refine ⟨mvLaurentEval q (ψ_near1 0), mvLaurentEval q (ψ_near1 1), by rwa [hp], fun i => ?_⟩
      rw [mvPolyLocWnEval_congr p (W i) _ hG hp]; exact hsol i
    · exact ⟨s⁻¹ ^ 2 * (r₀ + w), s⁻¹ ^ 3 * (r₀ + w), hG, hsol⟩
  · rintro ⟨x, y, hG, hsol⟩
    by_cases hx_zero : x = 0
    · subst hx_zero; left; left
      have hy_ne : y ≠ 0 := fun h0 => hG (by rw [hev_G, h0]; ring)
      let q : Fin 1 → L := ![y]
      have hqD : q ∈ D1 := fun j => by rw [Subsingleton.elim j 0]; exact hy_ne
      have hpt : (fun i : Fin 2 => mvLaurentEval q (ψx0 i)) = ![0, y] := by
        funext i; fin_cases i
        · change mvLaurentEval q 0 = 0; simp [mvLaurentEval]
        · change mvLaurentEval q (AddMonoidAlgebra.single ![1] 1) = y; rw [mvLaurentEval_single]; simp [q]
      refine ⟨q, hqD, by rwa [hpt], fun i => ?_⟩
      rw [mvPolyLocWnEval_congr p (W i) _ hG hpt]; exact hsol i
    · by_cases hy_zero : y = 0
      · subst hy_zero; left; right
        let q : Fin 1 → L := ![x]
        have hqD : q ∈ D1 := fun j => by rw [Subsingleton.elim j 0]; exact hx_zero
        have hpt : (fun i : Fin 2 => mvLaurentEval q (ψy0 i)) = ![x, 0] := by
          funext i; fin_cases i
          · change mvLaurentEval q (AddMonoidAlgebra.single ![1] 1) = x; rw [mvLaurentEval_single]; simp [q]
          · change mvLaurentEval q 0 = 0; simp [mvLaurentEval]
        refine ⟨q, hqD, by rwa [hpt], fun i => ?_⟩
        rw [mvPolyLocWnEval_congr p (W i) _ hG hpt]; exact hsol i
      · right
        rcases lt_trichotomy (2 * addVal v y) (3 * addVal v x) with hlt | heq | hgt
        · left; left
          let q : Fin 2 → L := ![x, y]
          have hqD : q ∈ D_lt := ⟨hx_zero, hy_zero, hlt⟩
          have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ2 i)) = ![x, y] := by
            funext i; fin_cases i
            · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] 1) = x
              rw [mvLaurentEval_single, Fin.prod_univ_two]; simp [q]
            · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 1] 1) = y
              rw [mvLaurentEval_single, Fin.prod_univ_two]; simp [q]
          refine ⟨q, hqD, by rwa [hpt], fun i => ?_⟩
          rw [mvPolyLocWnEval_congr p (W i) _ hG hpt]; exact hsol i
        · right
          set s : L := x / y
          set u : L := x ^ 3 / y ^ 2
          have hs_ne : s ≠ 0 := div_ne_zero hx_zero hy_zero
          have hu_ne : u ≠ 0 := div_ne_zero (pow_ne_zero 3 hx_zero) (pow_ne_zero 2 hy_zero)
          have hu_val : addVal v u = 0 := by
            dsimp only [u]; rw [div_eq_mul_inv, addVal_mul v (pow_ne_zero 3 hx_zero) (inv_ne_zero (pow_ne_zero 2 hy_zero)),
              CoupledAS.addVal_inv v (pow_ne_zero 2 hy_zero), CoupledAS.addVal_pow v hx_zero 3,
              CoupledAS.addVal_pow v hy_zero 2]; push_cast; linarith
          have hx_su : s⁻¹ ^ 2 * u = x := by dsimp only [s, u]; field_simp [hx_zero, hy_zero]
          have hy_su : s⁻¹ ^ 3 * u = y := by dsimp only [s, u]; field_simp [hx_zero, hy_zero]
          have h1mu_ne : 1 - u ≠ 0 := fun h0 => by
            apply hG; rw [hev_G]
            have h1 : u = 1 := (sub_eq_zero.mp h0).symm
            dsimp only [u] at h1; have h2 := (div_eq_one_iff_eq (pow_ne_zero 2 hy_zero)).mp h1; linear_combination -h2
          by_cases hnear : HasValGt v (1 - u) 0
          · left
            let q : Fin 2 → L := ![s, 1 - u]
            have hqD : q ∈ D_near1 := ⟨hs_ne, h1mu_ne, hnear⟩
            have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_near1 i)) = ![x, y] := by
              funext i; fin_cases i
              · change mvLaurentEval q (AddMonoidAlgebra.single ![-2, 0] 1 + AddMonoidAlgebra.single ![-2, 1] (-1)) = x
                rw [mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single,
                  Fin.prod_univ_two, Fin.prod_univ_two]
                simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, zpow_neg, zpow_ofNat, pow_zero, pow_one,
                  one_mul, mul_one]
                calc (s ^ 2)⁻¹ + -1 * ((s ^ 2)⁻¹ * (1 - u)) = s⁻¹ ^ 2 * u := by rw [inv_pow]; ring
                  _ = x := hx_su
              · change mvLaurentEval q (AddMonoidAlgebra.single ![-3, 0] 1 + AddMonoidAlgebra.single ![-3, 1] (-1)) = y
                rw [mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single,
                  Fin.prod_univ_two, Fin.prod_univ_two]
                simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, zpow_neg, zpow_ofNat, pow_zero, pow_one,
                  one_mul, mul_one]
                calc (s ^ 3)⁻¹ + -1 * ((s ^ 3)⁻¹ * (1 - u)) = s⁻¹ ^ 3 * u := by rw [inv_pow]; ring
                  _ = y := hy_su
            refine ⟨q, hqD, by rwa [hpt], fun i => ?_⟩
            rw [mvPolyLocWnEval_congr p (W i) _ hG hpt]; exact hsol i
          · right
            obtain ⟨r₀, hr₀_R, hr₀_gt⟩ := hR_cov u (Or.inr (le_of_eq hu_val.symm))
            have hr₀_unit : r₀ ≠ 0 ∧ addVal v r₀ = 0 := by
              have hrew : r₀ = u + (-(u - r₀)) := by ring
              have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hu_ne (y := -(u - r₀)) (by rw [hu_val]; exact hasValGt_neg v hr₀_gt)
              rw [← hrew] at hne hval; exact ⟨hne, by rw [hval, hu_val]⟩
            have h1mu_val : addVal v (1 - u) = 0 := by
              have hge := CoupledAS.hasValGe_sub v (Or.inr (le_of_eq (addVal_one v).symm)) (Or.inr (le_of_eq hu_val.symm))
              exact le_antisymm (not_lt.mp fun hgt => hnear (Or.inr hgt)) (hge.resolve_left h1mu_ne)
            have h1mr_unit : 1 - r₀ ≠ 0 ∧ addVal v (1 - r₀) = 0 := by
              have hrew : 1 - r₀ = (1 - u) + (u - r₀) := by ring
              have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v h1mu_ne (y := u - r₀) (by rw [h1mu_val]; exact hr₀_gt)
              rw [← hrew] at hne hval; exact ⟨hne, by rw [hval, h1mu_val]⟩
            refine ⟨r₀, hr₀_R, s, u - r₀, hs_ne, hr₀_gt, hr₀_unit, h1mr_unit, ?_, ?_⟩
            · have hpt : ![s⁻¹ ^ 2 * (r₀ + (u - r₀)), s⁻¹ ^ 3 * (r₀ + (u - r₀))] = ![x, y] := by
                rw [add_sub_cancel, hx_su, hy_su]
              rwa [hpt]
            · intro i
              have hpt : ![s⁻¹ ^ 2 * (r₀ + (u - r₀)), s⁻¹ ^ 3 * (r₀ + (u - r₀))] = ![x, y] := by
                rw [add_sub_cancel, hx_su, hy_su]
              rw [mvPolyLocWnEval_congr p (W i) _ hG hpt]; exact hsol i
        · left; right
          let q : Fin 2 → L := ![x, y]
          have hqD : q ∈ D_gt := ⟨hx_zero, hy_zero, hgt⟩
          have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ2 i)) = ![x, y] := by
            funext i; fin_cases i
            · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] 1) = x
              rw [mvLaurentEval_single, Fin.prod_univ_two]; simp [q]
            · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 1] 1) = y
              rw [mvLaurentEval_single, Fin.prod_univ_two]; simp [q]
          refine ⟨q, hqD, by rwa [hpt], fun i => ?_⟩
          rw [mvPolyLocWnEval_congr p (W i) _ hG hpt]; exact hsol i

/-! ### 4.5 Non-Concurrent 3-Line Triangle Hyperplane Arrangement `X · Y · (X + Y - 1)` (ALL `n ≥ 1`, ALL `p ≥ 2`!) -/

/-- Auxiliary slice lemma for Theorem 4E (`v(x) = 0 ∧ 0 < v(y)` on `X · Y · (X + Y - 1)`),
parameterized on arbitrary `W₀` so it serves both Piece 5 and (`X ↔ Y` swapped) Piece 6. -/
private lemma rat2_triangle_unit_pos_Wn [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n m : ℕ} (hn : 1 ≤ n)
    (W₀ : Fin m → Wn p n (Localization.Away
      (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) *
        (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) - 1)))) :
    let G : MvPolynomial (Fin 2) L :=
      MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) *
        (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) - 1)
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (_ : x ≠ 0) (_ : y ≠ 0) (_ : addVal v x = 0) (_ : 0 < addVal v y)
        (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W₀ i) hG) (ξ i) := by
  classical
  dsimp only
  have hFinRes := hFinResidue_imp_hFinRes v p hHensel hFinResidue
  obtain ⟨R, _, hR_cov⟩ := hFinResidue
  let G : MvPolynomial (Fin 2) L :=
    MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) *
      (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) - 1)
  have hev_G : ∀ x y : L, MvPolynomial.eval ![x, y] G = x * y * (x + y - 1) := fun x y => by
    dsimp only [G]; simp
  have hdom_trinom : ∀ {k : ℕ} (c₁ : L) (hc₁ : c₁ ≠ 0) (q₁ : Fin k → ℤ)
      (c₂ : L) (q₂ : Fin k → ℤ) (c₃ : L) (q₃ : Fin k → ℤ) (D : Set (Fin k → L)),
      (∀ x ∈ D, HasValGt v c₂ (addVal v c₁ + mvLaurentDotR q₁ (fun j => addVal v (x j)) -
        mvLaurentDotR q₂ (fun j => addVal v (x j)))) →
      (∀ x ∈ D, HasValGt v c₃ (addVal v c₁ + mvLaurentDotR q₁ (fun j => addVal v (x j)) -
        mvLaurentDotR q₃ (fun j => addVal v (x j)))) →
      IsTermwiseMonomialDom v
        (AddMonoidAlgebra.single q₁ c₁ + AddMonoidAlgebra.single q₂ c₂ + AddMonoidAlgebra.single q₃ c₃) D := by
    intro k c₁ hc₁ q₁ c₂ q₂ c₃ q₃ D h₂ h₃
    have hrew : (AddMonoidAlgebra.single q₁ c₁ + AddMonoidAlgebra.single q₂ c₂ + AddMonoidAlgebra.single q₃ c₃ : MvLaurent k L) =
        AddMonoidAlgebra.single q₁ c₁ + ∑ s ∈ (Finset.univ : Finset (Fin 2)),
          AddMonoidAlgebra.single (![q₂, q₃] s) (![c₂, c₃] s) := by
      rw [Fin.sum_univ_two]; simp [add_assoc]
    rw [hrew]
    refine isTermwiseMonomialDom_single_add_sum v Finset.univ c₁ hc₁ q₁ ![c₂, c₃] ![q₂, q₃] D fun x hx s _ => ?_
    fin_cases s
    · exact h₂ x hx
    · exact h₃ x hx
  have hdot2_00 : ∀ q : Fin 2 → L, mvLaurentDotR ![0, 0] (fun s => addVal v (q s)) = 0 := fun q => by
    unfold mvLaurentDotR; rw [Fin.sum_univ_two]; simp
  have hdot2_10 : ∀ q : Fin 2 → L, mvLaurentDotR ![1, 0] (fun s => addVal v (q s)) = addVal v (q 0) := fun q => by
    unfold mvLaurentDotR; rw [Fin.sum_univ_two]; simp
  have hdot2_01 : ∀ q : Fin 2 → L, mvLaurentDotR ![0, 1] (fun s => addVal v (q s)) = addVal v (q 1) := fun q => by
    unfold mvLaurentDotR; rw [Fin.sum_univ_two]; simp
  have hdot2_11 : ∀ q : Fin 2 → L, mvLaurentDotR ![1, 1] (fun s => addVal v (q s)) = addVal v (q 0) + addVal v (q 1) := fun q => by
    unfold mvLaurentDotR; rw [Fin.sum_univ_two]; simp
  have hdot1_0 : ∀ q : Fin 1 → L, mvLaurentDotR ![0] (fun s => addVal v (q s)) = 0 := fun q => by
    unfold mvLaurentDotR; simp
  have hdot1_1 : ∀ q : Fin 1 → L, mvLaurentDotR ![1] (fun s => addVal v (q s)) = addVal v (q 0) := fun q => by
    unfold mvLaurentDotR; simp
  have h0_eq2 : (0 : Fin 2 → ℤ) = ![0, 0] := by funext j; fin_cases j <;> rfl
  have h0_eq1 : (0 : Fin 1 → ℤ) = ![0] := by funext j; rw [Subsingleton.elim j 0]; rfl
  have h1_neg2 : -(1 : MvLaurent 2 L) = AddMonoidAlgebra.single ![0, 0] (-1) := by
    rw [AddMonoidAlgebra.one_def, h0_eq2, mvLaurent_single_neg]
  have h1_neg1 : -(1 : MvLaurent 1 L) = AddMonoidAlgebra.single ![0] (-1) := by
    rw [AddMonoidAlgebra.one_def, h0_eq1, mvLaurent_single_neg]
  let D_p1 : Set (Fin 1 → L) := {q | q 0 ≠ 0 ∧ 0 < addVal v (q 0)}
  have hD_p1_inv : ∀ q₀ ∈ D_p1, ∀ q : Fin 1 → L,
      (∀ j : Fin 1, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D_p1 := fun q₀ hq₀ q hb => by
    have hrew : q 0 = q₀ 0 + (q 0 - q₀ 0) := by ring
    have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hq₀.1 (hb 0)
    rw [← hrew] at hne hval; exact ⟨hne, by rw [hval]; exact hq₀.2⟩
  let D_p2 : Set (Fin 2 → L) := {q | q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ 0 < addVal v (q 0) ∧ 0 < addVal v (q 1)}
  have hD_p2_inv : ∀ q₀ ∈ D_p2, ∀ q : Fin 2 → L,
      (∀ j : Fin 2, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D_p2 := fun q₀ hq₀ q hb => by
    have hi : ∀ j : Fin 2, q j ≠ 0 ∧ addVal v (q j) = addVal v (q₀ j) := fun j => by
      have hrew : q j = q₀ j + (q j - q₀ j) := by ring
      rw [hrew]; exact addVal_add_eq_of_hasValGt v (by fin_cases j <;> [exact hq₀.1; exact hq₀.2.1]) (hb j)
    exact ⟨(hi 0).1, (hi 1).1, by rw [(hi 0).2]; exact hq₀.2.2.1, by rw [(hi 1).2]; exact hq₀.2.2.2⟩
  -- 5a: `r₀ ∈ R` with `r₀ ∈ 𝒪_Lˣ ∧ r₀ - 1 ∈ 𝒪_Lˣ`, `x = r₀ + w` (`w ∈ 𝔪_L`), `v(y) > 0`
  have h5a_r : ∀ r₀ ∈ R,
      IsFiniteUnionAffineCosetsWn p fun ξ =>
        ∃ (w y : L) (_ : HasValGt v w 0) (_ : y ≠ 0) (_ : 0 < addVal v y),
          (r₀ ≠ 0 ∧ addVal v r₀ = 0) ∧ (r₀ - 1 ≠ 0 ∧ addVal v (r₀ - 1) = 0) ∧
          ∃ (hG : MvPolynomial.eval ![r₀ + w, y] G ≠ 0),
            ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W₀ i) hG) (ξ i) := by
    intro r₀ _
    by_cases hgood : (r₀ ≠ 0 ∧ addVal v r₀ = 0) ∧ (r₀ - 1 ≠ 0 ∧ addVal v (r₀ - 1) = 0)
    · let ψ_w0 : Fin 2 → MvLaurent 1 L := ![AddMonoidAlgebra.single ![0] r₀, AddMonoidAlgebra.single ![1] 1]
      have haeval_w0 : MvPolynomial.aeval ψ_w0 G =
          AddMonoidAlgebra.single ![0] r₀ * AddMonoidAlgebra.single ![1] 1 *
          (AddMonoidAlgebra.single ![0] (r₀ - 1) + AddMonoidAlgebra.single ![1] 1) := by
        dsimp only [G, ψ_w0]; simp only [map_mul, map_sub, map_add, map_one, MvPolynomial.aeval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        congr 1; rw [sub_eq_add_neg, h1_neg1, sub_eq_add_neg r₀ 1, ← mvLaurent_single_add]; abel
      have hdom_w0 : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ_w0 G) D_p1 := by
        rw [haeval_w0]
        exact isTermwiseMonomialDom_mul v
          (isTermwiseMonomialDom_mul v (isTermwiseMonomialDom_single v hgood.1.1 ![0] D_p1)
            (isTermwiseMonomialDom_single v one_ne_zero ![1] D_p1))
          (isTermwiseMonomialDom_binomial v (r₀ - 1) hgood.2.1 ![0] 1 ![1] D_p1 fun q hq => by
            rw [hdot1_0, hdot1_1, hgood.2.2]; right; rw [addVal_one]; linarith [hq.2])
      have hch_w0 := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ_w0 (MvPolynomial.aeval ψ_w0 G) 1 1
        (by rw [mul_one, pow_one]) D_p1 (fun q h j => by rw [Subsingleton.elim j 0]; exact h.1) hD_p1_inv hdom_w0 W₀
      let ψ_wnz : Fin 2 → MvLaurent 2 L :=
        ![AddMonoidAlgebra.single ![0, 0] r₀ + AddMonoidAlgebra.single ![1, 0] 1, AddMonoidAlgebra.single ![0, 1] 1]
      have haeval_wnz : MvPolynomial.aeval ψ_wnz G =
          (AddMonoidAlgebra.single ![0, 0] r₀ + AddMonoidAlgebra.single ![1, 0] 1) * AddMonoidAlgebra.single ![0, 1] 1 *
          (AddMonoidAlgebra.single ![0, 0] (r₀ - 1) + AddMonoidAlgebra.single ![1, 0] 1 + AddMonoidAlgebra.single ![0, 1] 1) := by
        dsimp only [G, ψ_wnz]; simp only [map_mul, map_sub, map_add, map_one, MvPolynomial.aeval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        congr 1; rw [sub_eq_add_neg, h1_neg2, sub_eq_add_neg r₀ 1, ← mvLaurent_single_add]; abel
      have hdom_wnz : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ_wnz G) D_p2 := by
        rw [haeval_wnz]
        exact isTermwiseMonomialDom_mul v
          (isTermwiseMonomialDom_mul v
            (isTermwiseMonomialDom_binomial v r₀ hgood.1.1 ![0, 0] 1 ![1, 0] D_p2 fun q hq => by
              rw [hdot2_00, hdot2_10, hgood.1.2]; right; rw [addVal_one]; linarith [hq.2.2.1])
            (isTermwiseMonomialDom_single v one_ne_zero ![0, 1] D_p2))
          (hdom_trinom (r₀ - 1) hgood.2.1 ![0, 0] 1 ![1, 0] 1 ![0, 1] D_p2
            (fun q hq => by rw [hdot2_00, hdot2_10, hgood.2.2]; right; rw [addVal_one]; linarith [hq.2.2.1])
            (fun q hq => by rw [hdot2_00, hdot2_01, hgood.2.2]; right; rw [addVal_one]; linarith [hq.2.2.2]))
      have hch_wnz := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ_wnz (MvPolynomial.aeval ψ_wnz G) 1 1
        (by rw [mul_one, pow_one]) D_p2 (fun q h j => by fin_cases j <;> [exact h.1; exact h.2.1]) hD_p2_inv hdom_wnz W₀
      refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_or p hch_w0 hch_wnz)
      constructor
      · rintro (⟨q, hqD, hG, hsol⟩ | ⟨q, hqD, hG, hsol⟩)
        · have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_w0 i)) = ![r₀ + 0, q 0] := by
            funext i; fin_cases i
            · change mvLaurentEval q (AddMonoidAlgebra.single ![0] r₀) = r₀ + 0; rw [mvLaurentEval_single]; simp
            · change mvLaurentEval q (AddMonoidAlgebra.single ![1] 1) = q 0; rw [mvLaurentEval_single]; simp
          refine ⟨0, q 0, Or.inl rfl, hqD.1, hqD.2, hgood.1, hgood.2, by rwa [← hpt], fun i => ?_⟩
          rw [mvPolyLocWnEval_congr p (W₀ i) _ hG hpt.symm]; exact hsol i
        · have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_wnz i)) = ![r₀ + q 0, q 1] := by
            funext i; fin_cases i
            · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 0] r₀ + AddMonoidAlgebra.single ![1, 0] 1) = r₀ + q 0
              rw [mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single, Fin.prod_univ_two, Fin.prod_univ_two]; simp
            · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 1] 1) = q 1; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
          refine ⟨q 0, q 1, Or.inr hqD.2.2.1, hqD.2.1, hqD.2.2.2, hgood.1, hgood.2, by rwa [← hpt], fun i => ?_⟩
          rw [mvPolyLocWnEval_congr p (W₀ i) _ hG hpt.symm]; exact hsol i
      · rintro ⟨w, y, hwgt, hy0, hypos, _, _, hG, hsol⟩
        by_cases hw0 : w = 0
        · subst hw0; left
          let q : Fin 1 → L := ![y]
          have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_w0 i)) = ![r₀ + 0, y] := by
            funext i; fin_cases i
            · change mvLaurentEval q (AddMonoidAlgebra.single ![0] r₀) = r₀ + 0; rw [mvLaurentEval_single]; simp
            · change mvLaurentEval q (AddMonoidAlgebra.single ![1] 1) = y; rw [mvLaurentEval_single]; simp [q]
          refine ⟨q, ⟨hy0, hypos⟩, by rwa [hpt], fun i => ?_⟩
          rw [mvPolyLocWnEval_congr p (W₀ i) _ hG hpt]; exact hsol i
        · right
          let q : Fin 2 → L := ![w, y]
          have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_wnz i)) = ![r₀ + w, y] := by
            funext i; fin_cases i
            · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 0] r₀ + AddMonoidAlgebra.single ![1, 0] 1) = r₀ + w
              rw [mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single, Fin.prod_univ_two, Fin.prod_univ_two]; simp [q]
            · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 1] 1) = y; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp [q]
          refine ⟨q, ⟨hw0, hy0, hwgt.resolve_left hw0, hypos⟩, by rwa [hpt], fun i => ?_⟩
          rw [mvPolyLocWnEval_congr p (W₀ i) _ hG hpt]; exact hsol i
    · refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_false p)
      simp only [false_iff, not_exists]; intro _ _ _ _ _ h; exact hgood ⟨h.1, h.2.1⟩
  -- 5b: `x = 1 + u` (`u ∈ 𝔪_L`), `v(y) > 0`
  have h5b : IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (u y : L) (_ : HasValGt v u 0) (_ : y ≠ 0) (_ : 0 < addVal v y)
        (hG : MvPolynomial.eval ![1 + u, y] G ≠ 0),
        ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W₀ i) hG) (ξ i) := by
    -- 5b-1: `u = 0` (`G(1, y) = y²`)
    let ψ_u0 : Fin 2 → MvLaurent 1 L := ![AddMonoidAlgebra.single ![0] 1, AddMonoidAlgebra.single ![1] 1]
    have hmon_u0 : MvPolynomial.aeval ψ_u0 G = AddMonoidAlgebra.single ![2] 1 := by
      dsimp only [G, ψ_u0]; simp only [map_mul, map_sub, map_add, map_one, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [AddMonoidAlgebra.one_def, h0_eq1]
      have hsub : (AddMonoidAlgebra.single ![(0 : ℤ)] (1 : L) + AddMonoidAlgebra.single ![(1 : ℤ)] 1 -
          AddMonoidAlgebra.single ![(0 : ℤ)] 1 : MvLaurent 1 L) = AddMonoidAlgebra.single ![(1 : ℤ)] 1 := by abel
      rw [hsub, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, one_mul, one_mul]
      congr 1; funext j; rw [Subsingleton.elim j 0]; simp
    have hch_u0 := rat2_laurent_unit_chart_Wn v p hHensel hNontriv hFinRes hn G ψ_u0 ![2] 1 one_ne_zero hmon_u0
      D_p1 (fun q h j => by rw [Subsingleton.elim j 0]; exact h.1) hD_p1_inv W₀
    -- 5b-2 & 5b-3: `u ≠ 0`, `v(u) < v(y)` or `v(y) < v(u)`
    let ψ_uy : Fin 2 → MvLaurent 2 L :=
      ![AddMonoidAlgebra.single ![0, 0] 1 + AddMonoidAlgebra.single ![1, 0] 1, AddMonoidAlgebra.single ![0, 1] 1]
    have haeval_uy : MvPolynomial.aeval ψ_uy G =
        (AddMonoidAlgebra.single ![0, 0] 1 + AddMonoidAlgebra.single ![1, 0] 1) * AddMonoidAlgebra.single ![0, 1] 1 *
        (AddMonoidAlgebra.single ![1, 0] 1 + AddMonoidAlgebra.single ![0, 1] 1) := by
      dsimp only [G, ψ_uy]; simp only [map_mul, map_sub, map_add, map_one, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      congr 1; rw [AddMonoidAlgebra.one_def, h0_eq2]; abel
    let D_ult : Set (Fin 2 → L) := {q | q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ 0 < addVal v (q 0) ∧ addVal v (q 0) < addVal v (q 1)}
    let D_ylt' : Set (Fin 2 → L) := {q | q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ 0 < addVal v (q 1) ∧ addVal v (q 1) < addVal v (q 0)}
    have hch_ult := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ_uy (MvPolynomial.aeval ψ_uy G) 1 1
      (by rw [mul_one, pow_one]) D_ult (fun q h j => by fin_cases j <;> [exact h.1; exact h.2.1])
      (fun q₀ hq₀ q hb => by
        have hi : ∀ j : Fin 2, q j ≠ 0 ∧ addVal v (q j) = addVal v (q₀ j) := fun j => by
          have hrew : q j = q₀ j + (q j - q₀ j) := by ring
          rw [hrew]; exact addVal_add_eq_of_hasValGt v (by fin_cases j <;> [exact hq₀.1; exact hq₀.2.1]) (hb j)
        exact ⟨(hi 0).1, (hi 1).1, by rw [(hi 0).2]; exact hq₀.2.2.1, by rw [(hi 0).2, (hi 1).2]; exact hq₀.2.2.2⟩)
      (by
        rw [haeval_uy]
        exact isTermwiseMonomialDom_mul v
          (isTermwiseMonomialDom_mul v
            (isTermwiseMonomialDom_binomial v 1 one_ne_zero ![0, 0] 1 ![1, 0] D_ult fun q hq => by
              rw [hdot2_00, hdot2_10, addVal_one]; right; rw [addVal_one]; linarith [hq.2.2.1])
            (isTermwiseMonomialDom_single v one_ne_zero ![0, 1] D_ult))
          (isTermwiseMonomialDom_binomial v 1 one_ne_zero ![1, 0] 1 ![0, 1] D_ult fun q hq => by
            rw [hdot2_10, hdot2_01, addVal_one]; right; rw [addVal_one]; linarith [hq.2.2.2])) W₀
    have hch_ylt' := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ_uy (MvPolynomial.aeval ψ_uy G) 1 1
      (by rw [mul_one, pow_one]) D_ylt' (fun q h j => by fin_cases j <;> [exact h.1; exact h.2.1])
      (fun q₀ hq₀ q hb => by
        have hi : ∀ j : Fin 2, q j ≠ 0 ∧ addVal v (q j) = addVal v (q₀ j) := fun j => by
          have hrew : q j = q₀ j + (q j - q₀ j) := by ring
          rw [hrew]; exact addVal_add_eq_of_hasValGt v (by fin_cases j <;> [exact hq₀.1; exact hq₀.2.1]) (hb j)
        exact ⟨(hi 0).1, (hi 1).1, by rw [(hi 1).2]; exact hq₀.2.2.1, by rw [(hi 0).2, (hi 1).2]; exact hq₀.2.2.2⟩)
      (by
        rw [haeval_uy]
        have hsw : (AddMonoidAlgebra.single ![1, 0] (1 : L) + AddMonoidAlgebra.single ![0, 1] 1 : MvLaurent 2 L) =
            AddMonoidAlgebra.single ![0, 1] 1 + AddMonoidAlgebra.single ![1, 0] 1 := add_comm _ _
        rw [hsw]
        exact isTermwiseMonomialDom_mul v
          (isTermwiseMonomialDom_mul v
            (isTermwiseMonomialDom_binomial v 1 one_ne_zero ![0, 0] 1 ![1, 0] D_ylt' fun q hq => by
              rw [hdot2_00, hdot2_10, addVal_one]; right; rw [addVal_one]; linarith [hq.2.2.1, hq.2.2.2])
            (isTermwiseMonomialDom_single v one_ne_zero ![0, 1] D_ylt'))
          (isTermwiseMonomialDom_binomial v 1 one_ne_zero ![0, 1] 1 ![1, 0] D_ylt' fun q hq => by
            rw [hdot2_01, hdot2_10, addVal_one]; right; rw [addVal_one]; linarith [hq.2.2.2])) W₀
    -- 5b-4a: `z = u + y`, `v(z) > v(y) > 0`: `x = 1 - y + z`
    let ψ_yz : Fin 2 → MvLaurent 2 L :=
      ![AddMonoidAlgebra.single ![0, 0] 1 + AddMonoidAlgebra.single ![1, 0] (-1) + AddMonoidAlgebra.single ![0, 1] 1,
        AddMonoidAlgebra.single ![1, 0] 1]
    have haeval_yz : MvPolynomial.aeval ψ_yz G =
        (AddMonoidAlgebra.single ![0, 0] 1 + AddMonoidAlgebra.single ![1, 0] (-1) + AddMonoidAlgebra.single ![0, 1] 1) *
        AddMonoidAlgebra.single ![1, 0] 1 * AddMonoidAlgebra.single ![0, 1] 1 := by
      dsimp only [G, ψ_yz]; simp only [map_mul, map_sub, map_add, map_one, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      congr 1; rw [AddMonoidAlgebra.one_def, h0_eq2]
      have h1m1 : (AddMonoidAlgebra.single ![1, 0] (-1 : L) + AddMonoidAlgebra.single ![1, 0] 1 : MvLaurent 2 L) = 0 := by
        rw [mvLaurent_single_add, neg_add_cancel, mvLaurent_single_zero]
      linear_combination h1m1
    have hch_yz := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ_yz (MvPolynomial.aeval ψ_yz G) 1 1
      (by rw [mul_one, pow_one]) D_ult (fun q h j => by fin_cases j <;> [exact h.1; exact h.2.1])
      (fun q₀ hq₀ q hb => by
        have hi : ∀ j : Fin 2, q j ≠ 0 ∧ addVal v (q j) = addVal v (q₀ j) := fun j => by
          have hrew : q j = q₀ j + (q j - q₀ j) := by ring
          rw [hrew]; exact addVal_add_eq_of_hasValGt v (by fin_cases j <;> [exact hq₀.1; exact hq₀.2.1]) (hb j)
        exact ⟨(hi 0).1, (hi 1).1, by rw [(hi 0).2]; exact hq₀.2.2.1, by rw [(hi 0).2, (hi 1).2]; exact hq₀.2.2.2⟩)
      (by
        rw [haeval_yz]
        exact isTermwiseMonomialDom_mul v
          (isTermwiseMonomialDom_mul v
            (hdom_trinom 1 one_ne_zero ![0, 0] (-1) ![1, 0] 1 ![0, 1] D_ult
              (fun q hq => by rw [hdot2_00, hdot2_10, addVal_one]; right; rw [CoupledAS.addVal_neg, addVal_one]; linarith [hq.2.2.1])
              (fun q hq => by rw [hdot2_00, hdot2_01, addVal_one]; right; rw [addVal_one]; linarith [hq.2.2.1, hq.2.2.2]))
            (isTermwiseMonomialDom_single v one_ne_zero ![1, 0] D_ult))
          (isTermwiseMonomialDom_single v one_ne_zero ![0, 1] D_ult)) W₀
    -- 5b-4b: `u = y * (s + t)` (`s ∈ R`, `s, s + 1 ∈ 𝒪_Lˣ`, `t ∈ 𝔪_L`)
    have h5b4b_s : ∀ s₀ ∈ R,
        IsFiniteUnionAffineCosetsWn p fun ξ =>
          ∃ (y t : L) (_ : y ≠ 0) (_ : 0 < addVal v y) (_ : HasValGt v t 0),
            (s₀ ≠ 0 ∧ addVal v s₀ = 0) ∧ (s₀ + 1 ≠ 0 ∧ addVal v (s₀ + 1) = 0) ∧
            ∃ (hG : MvPolynomial.eval ![1 + y * (s₀ + t), y] G ≠ 0),
              ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W₀ i) hG) (ξ i) := by
      intro s₀ _
      by_cases hgood : (s₀ ≠ 0 ∧ addVal v s₀ = 0) ∧ (s₀ + 1 ≠ 0 ∧ addVal v (s₀ + 1) = 0)
      · let ψ_t0 : Fin 2 → MvLaurent 1 L :=
          ![AddMonoidAlgebra.single ![0] 1 + AddMonoidAlgebra.single ![1] s₀, AddMonoidAlgebra.single ![1] 1]
        have haeval_t0 : MvPolynomial.aeval ψ_t0 G =
            (AddMonoidAlgebra.single ![0] 1 + AddMonoidAlgebra.single ![1] s₀) * AddMonoidAlgebra.single ![1] 1 *
            AddMonoidAlgebra.single ![1] (s₀ + 1) := by
          dsimp only [G, ψ_t0]; simp only [map_mul, map_sub, map_add, map_one, MvPolynomial.aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          congr 1; rw [AddMonoidAlgebra.one_def, h0_eq1]
          calc AddMonoidAlgebra.single ![0] (1 : L) + AddMonoidAlgebra.single ![1] s₀ + AddMonoidAlgebra.single ![1] 1 -
                AddMonoidAlgebra.single ![0] 1
              = AddMonoidAlgebra.single ![1] s₀ + AddMonoidAlgebra.single ![1] 1 := by abel
            _ = AddMonoidAlgebra.single ![1] (s₀ + 1) := mvLaurent_single_add ![1] s₀ 1
        have hch_t0 := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ_t0 (MvPolynomial.aeval ψ_t0 G) 1 1
          (by rw [mul_one, pow_one]) D_p1 (fun q h j => by rw [Subsingleton.elim j 0]; exact h.1) hD_p1_inv
          (by
            rw [haeval_t0]
            exact isTermwiseMonomialDom_mul v
              (isTermwiseMonomialDom_mul v
                (isTermwiseMonomialDom_binomial v 1 one_ne_zero ![0] s₀ ![1] D_p1 fun q hq => by
                  rw [hdot1_0, hdot1_1, addVal_one]; right; rw [hgood.1.2]; linarith [hq.2])
                (isTermwiseMonomialDom_single v one_ne_zero ![1] D_p1))
              (isTermwiseMonomialDom_single v hgood.2.1 ![1] D_p1)) W₀
        let ψ_tnz : Fin 2 → MvLaurent 2 L :=
          ![AddMonoidAlgebra.single ![0, 0] 1 + AddMonoidAlgebra.single ![1, 0] s₀ + AddMonoidAlgebra.single ![1, 1] 1,
            AddMonoidAlgebra.single ![1, 0] 1]
        have haeval_tnz : MvPolynomial.aeval ψ_tnz G =
            (AddMonoidAlgebra.single ![0, 0] 1 + AddMonoidAlgebra.single ![1, 0] s₀ + AddMonoidAlgebra.single ![1, 1] 1) *
            AddMonoidAlgebra.single ![1, 0] 1 *
            (AddMonoidAlgebra.single ![1, 0] (s₀ + 1) + AddMonoidAlgebra.single ![1, 1] 1) := by
          dsimp only [G, ψ_tnz]; simp only [map_mul, map_sub, map_add, map_one, MvPolynomial.aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          congr 1; rw [AddMonoidAlgebra.one_def, h0_eq2, ← mvLaurent_single_add]; abel
        have hch_tnz := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ_tnz (MvPolynomial.aeval ψ_tnz G) 1 1
          (by rw [mul_one, pow_one]) D_p2 (fun q h j => by fin_cases j <;> [exact h.1; exact h.2.1]) hD_p2_inv
          (by
            rw [haeval_tnz]
            exact isTermwiseMonomialDom_mul v
              (isTermwiseMonomialDom_mul v
                (hdom_trinom 1 one_ne_zero ![0, 0] s₀ ![1, 0] 1 ![1, 1] D_p2
                  (fun q hq => by rw [hdot2_00, hdot2_10, addVal_one]; right; rw [hgood.1.2]; linarith [hq.2.2.1])
                  (fun q hq => by rw [hdot2_00, hdot2_11, addVal_one]; right; rw [addVal_one]; linarith [hq.2.2.1, hq.2.2.2]))
                (isTermwiseMonomialDom_single v one_ne_zero ![1, 0] D_p2))
              (isTermwiseMonomialDom_binomial v (s₀ + 1) hgood.2.1 ![1, 0] 1 ![1, 1] D_p2 fun q hq => by
                rw [hdot2_10, hdot2_11, hgood.2.2]; right; rw [addVal_one]; linarith [hq.2.2.2])) W₀
        refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_or p hch_t0 hch_tnz)
        constructor
        · rintro (⟨q, hqD, hG, hsol⟩ | ⟨q, hqD, hG, hsol⟩)
          · have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_t0 i)) = ![1 + q 0 * (s₀ + 0), q 0] := by
              funext i; fin_cases i
              · change mvLaurentEval q (AddMonoidAlgebra.single ![0] 1 + AddMonoidAlgebra.single ![1] s₀) = 1 + q 0 * (s₀ + 0)
                rw [mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single]; simp [mul_comm]
              · change mvLaurentEval q (AddMonoidAlgebra.single ![1] 1) = q 0; rw [mvLaurentEval_single]; simp
            refine ⟨q 0, 0, hqD.1, hqD.2, Or.inl rfl, hgood.1, hgood.2, by rwa [← hpt], fun i => ?_⟩
            rw [mvPolyLocWnEval_congr p (W₀ i) _ hG hpt.symm]; exact hsol i
          · have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_tnz i)) = ![1 + q 0 * (s₀ + q 1), q 0] := by
              funext i; fin_cases i
              · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 0] 1 + AddMonoidAlgebra.single ![1, 0] s₀ +
                  AddMonoidAlgebra.single ![1, 1] 1) = 1 + q 0 * (s₀ + q 1)
                rw [mvLaurentEval_add, mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single, mvLaurentEval_single,
                  Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]; simp; ring
              · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] 1) = q 0; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
            refine ⟨q 0, q 1, hqD.1, hqD.2.2.1, Or.inr hqD.2.2.2, hgood.1, hgood.2, by rwa [← hpt], fun i => ?_⟩
            rw [mvPolyLocWnEval_congr p (W₀ i) _ hG hpt.symm]; exact hsol i
        · rintro ⟨y, t, hy0, hypos, htgt, _, _, hG, hsol⟩
          by_cases ht0 : t = 0
          · subst ht0; left
            let q : Fin 1 → L := ![y]
            have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_t0 i)) = ![1 + y * (s₀ + 0), y] := by
              funext i; fin_cases i
              · change mvLaurentEval q (AddMonoidAlgebra.single ![0] 1 + AddMonoidAlgebra.single ![1] s₀) = 1 + y * (s₀ + 0)
                rw [mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single]; simp [q, mul_comm]
              · change mvLaurentEval q (AddMonoidAlgebra.single ![1] 1) = y; rw [mvLaurentEval_single]; simp [q]
            refine ⟨q, ⟨hy0, hypos⟩, by rwa [hpt], fun i => ?_⟩
            rw [mvPolyLocWnEval_congr p (W₀ i) _ hG hpt]; exact hsol i
          · right
            let q : Fin 2 → L := ![y, t]
            have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_tnz i)) = ![1 + y * (s₀ + t), y] := by
              funext i; fin_cases i
              · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 0] 1 + AddMonoidAlgebra.single ![1, 0] s₀ +
                  AddMonoidAlgebra.single ![1, 1] 1) = 1 + y * (s₀ + t)
                rw [mvLaurentEval_add, mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single, mvLaurentEval_single,
                  Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]; simp [q]; ring
              · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] 1) = y; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp [q]
            refine ⟨q, ⟨hy0, ht0, hypos, htgt.resolve_left ht0⟩, by rwa [hpt], fun i => ?_⟩
            rw [mvPolyLocWnEval_congr p (W₀ i) _ hG hpt]; exact hsol i
      · refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_false p)
        simp only [false_iff, not_exists]; intro _ _ _ _ _ h; exact hgood ⟨h.1, h.2.1⟩
    have hbi_5b4b := isFiniteUnionAffineCosetsWn_biUnion p R _ h5b4b_s
    have hun5b := isFiniteUnionAffineCosetsWn_or p
      (isFiniteUnionAffineCosetsWn_or p hch_u0 hch_ult)
      (isFiniteUnionAffineCosetsWn_or p hch_ylt' (isFiniteUnionAffineCosetsWn_or p hch_yz hbi_5b4b))
    refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hun5b
    constructor
    · rintro ((⟨q, hqD, hG, hsol⟩ | ⟨q, hqD, hG, hsol⟩) | (⟨q, hqD, hG, hsol⟩ | (⟨q, hqD, hG, hsol⟩ |
          ⟨s₀, _, y, t, hy0, hypos, htgt, hs0, _, hG, hsol⟩)))
      · have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_u0 i)) = ![1 + 0, q 0] := by
          funext i; fin_cases i
          · change mvLaurentEval q (AddMonoidAlgebra.single ![0] 1) = 1 + 0; rw [mvLaurentEval_single]; simp
          · change mvLaurentEval q (AddMonoidAlgebra.single ![1] 1) = q 0; rw [mvLaurentEval_single]; simp
        refine ⟨0, q 0, Or.inl rfl, hqD.1, hqD.2, by rwa [← hpt], fun i => ?_⟩
        rw [mvPolyLocWnEval_congr p (W₀ i) _ hG hpt.symm]; exact hsol i
      · have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_uy i)) = ![1 + q 0, q 1] := by
          funext i; fin_cases i
          · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 0] 1 + AddMonoidAlgebra.single ![1, 0] 1) = 1 + q 0
            rw [mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single, Fin.prod_univ_two, Fin.prod_univ_two]; simp
          · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 1] 1) = q 1; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
        refine ⟨q 0, q 1, Or.inr hqD.2.2.1, hqD.2.1, by linarith [hqD.2.2.1, hqD.2.2.2], by rwa [← hpt], fun i => ?_⟩
        rw [mvPolyLocWnEval_congr p (W₀ i) _ hG hpt.symm]; exact hsol i
      · have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_uy i)) = ![1 + q 0, q 1] := by
          funext i; fin_cases i
          · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 0] 1 + AddMonoidAlgebra.single ![1, 0] 1) = 1 + q 0
            rw [mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single, Fin.prod_univ_two, Fin.prod_univ_two]; simp
          · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 1] 1) = q 1; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
        refine ⟨q 0, q 1, Or.inr (by linarith [hqD.2.2.1, hqD.2.2.2]), hqD.2.1, hqD.2.2.1, by rwa [← hpt], fun i => ?_⟩
        rw [mvPolyLocWnEval_congr p (W₀ i) _ hG hpt.symm]; exact hsol i
      · have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_yz i)) = ![1 + (-q 0 + q 1), q 0] := by
          funext i; fin_cases i
          · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 0] 1 + AddMonoidAlgebra.single ![1, 0] (-1) +
              AddMonoidAlgebra.single ![0, 1] 1) = 1 + (-q 0 + q 1)
            rw [mvLaurentEval_add, mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single, mvLaurentEval_single,
              Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]; simp; ring
          · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] 1) = q 0; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
        have hu_gt : HasValGt v (-q 0 + q 1) 0 :=
          hasValGt_add v (hasValGt_neg v (Or.inr hqD.2.2.1)) (Or.inr (by linarith [hqD.2.2.1, hqD.2.2.2]))
        refine ⟨-q 0 + q 1, q 0, hu_gt, hqD.1, hqD.2.2.1, by rwa [← hpt], fun i => ?_⟩
        rw [mvPolyLocWnEval_congr p (W₀ i) _ hG hpt.symm]; exact hsol i
      · have hst_ge : HasValGe v (s₀ + t) 0 :=
          CoupledAS.hasValGe_add v (Or.inr (le_of_eq hs0.2.symm)) (hasValGt_imp_hasValGe v htgt)
        have hu_gt : HasValGt v (y * (s₀ + t)) 0 := by
          have hm := hasValGt_mul_of_ge_gt v hst_ge (Or.inr hypos)
          rw [zero_add, mul_comm] at hm; exact hm
        exact ⟨y * (s₀ + t), y, hu_gt, hy0, hypos, hG, hsol⟩
    · rintro ⟨u, y, hugt, hy0, hypos, hG, hsol⟩
      by_cases hu0 : u = 0
      · subst hu0; left; left
        let q : Fin 1 → L := ![y]
        have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_u0 i)) = ![1 + 0, y] := by
          funext i; fin_cases i
          · change mvLaurentEval q (AddMonoidAlgebra.single ![0] 1) = 1 + 0; rw [mvLaurentEval_single]; simp
          · change mvLaurentEval q (AddMonoidAlgebra.single ![1] 1) = y; rw [mvLaurentEval_single]; simp [q]
        refine ⟨q, ⟨hy0, hypos⟩, by rwa [hpt], fun i => ?_⟩
        rw [mvPolyLocWnEval_congr p (W₀ i) _ hG hpt]; exact hsol i
      · have hupos : 0 < addVal v u := hugt.resolve_left hu0
        rcases lt_trichotomy (addVal v u) (addVal v y) with hlt | heq | hgt
        · left; right
          let q : Fin 2 → L := ![u, y]
          have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_uy i)) = ![1 + u, y] := by
            funext i; fin_cases i
            · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 0] 1 + AddMonoidAlgebra.single ![1, 0] 1) = 1 + u
              rw [mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single, Fin.prod_univ_two, Fin.prod_univ_two]; simp [q]
            · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 1] 1) = y; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp [q]
          refine ⟨q, ⟨hu0, hy0, hupos, hlt⟩, by rwa [hpt], fun i => ?_⟩
          rw [mvPolyLocWnEval_congr p (W₀ i) _ hG hpt]; exact hsol i
        · right; right
          set z : L := u + y
          have hz_ne : z ≠ 0 := by intro h0; apply hG; rw [hev_G]; dsimp only [z] at h0; linear_combination h0 * ((1 + u) * y)
          have hz_ge : addVal v y ≤ addVal v z :=
            (CoupledAS.hasValGe_add v (Or.inr heq.symm.le) (Or.inr (le_refl _))).resolve_left hz_ne
          by_cases hz_gt : addVal v y < addVal v z
          · left
            let q : Fin 2 → L := ![y, z]
            have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_yz i)) = ![1 + u, y] := by
              funext i; fin_cases i
              · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 0] 1 + AddMonoidAlgebra.single ![1, 0] (-1) +
                  AddMonoidAlgebra.single ![0, 1] 1) = 1 + u
                rw [mvLaurentEval_add, mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single, mvLaurentEval_single,
                  Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]; simp [q, z]; ring
              · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] 1) = y; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp [q]
            refine ⟨q, ⟨hy0, hz_ne, hypos, hz_gt⟩, by rwa [hpt], fun i => ?_⟩
            rw [mvPolyLocWnEval_congr p (W₀ i) _ hG hpt]; exact hsol i
          · right
            have hz_eq : addVal v z = addVal v y := le_antisymm (not_lt.mp hz_gt) hz_ge
            set r_uy : L := u / y
            have hruy_ne : r_uy ≠ 0 := div_ne_zero hu0 hy0
            have hruy_val : addVal v r_uy = 0 := by
              dsimp only [r_uy]; rw [div_eq_mul_inv, addVal_mul v hu0 (inv_ne_zero hy0), CoupledAS.addVal_inv v hy0, heq, add_neg_cancel]
            obtain ⟨s₀, hs₀_R, hs₀_gt⟩ := hR_cov r_uy (Or.inr (le_of_eq hruy_val.symm))
            have hs₀_unit : s₀ ≠ 0 ∧ addVal v s₀ = 0 := by
              have hrew : s₀ = r_uy + (-(r_uy - s₀)) := by ring
              have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hruy_ne (y := -(r_uy - s₀)) (by rw [hruy_val]; exact hasValGt_neg v hs₀_gt)
              rw [← hrew] at hne hval; exact ⟨hne, by rw [hval, hruy_val]⟩
            have hruy1_eq : r_uy + 1 = z / y := by dsimp only [r_uy, z]; field_simp [hy0]
            have hruy1_ne : r_uy + 1 ≠ 0 := by rw [hruy1_eq]; exact div_ne_zero hz_ne hy0
            have hruy1_val : addVal v (r_uy + 1) = 0 := by
              rw [hruy1_eq, div_eq_mul_inv, addVal_mul v hz_ne (inv_ne_zero hy0), CoupledAS.addVal_inv v hy0, hz_eq, add_neg_cancel]
            have hs1_unit : s₀ + 1 ≠ 0 ∧ addVal v (s₀ + 1) = 0 := by
              have hrew : s₀ + 1 = (r_uy + 1) + (-(r_uy - s₀)) := by ring
              have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hruy1_ne (y := -(r_uy - s₀)) (by rw [hruy1_val]; exact hasValGt_neg v hs₀_gt)
              rw [← hrew] at hne hval; exact ⟨hne, by rw [hval, hruy1_val]⟩
            have hpt : ![1 + y * (s₀ + (r_uy - s₀)), y] = ![1 + u, y] := by
              rw [add_sub_cancel]; dsimp only [r_uy]; field_simp [hy0]
            refine ⟨s₀, hs₀_R, y, r_uy - s₀, hy0, hypos, hs₀_gt, hs₀_unit, hs1_unit, by rwa [hpt], fun i => ?_⟩
            rw [mvPolyLocWnEval_congr p (W₀ i) _ hG hpt]; exact hsol i
        · right; left
          let q : Fin 2 → L := ![u, y]
          have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_uy i)) = ![1 + u, y] := by
            funext i; fin_cases i
            · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 0] 1 + AddMonoidAlgebra.single ![1, 0] 1) = 1 + u
              rw [mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single, Fin.prod_univ_two, Fin.prod_univ_two]; simp [q]
            · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 1] 1) = y; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp [q]
          refine ⟨q, ⟨hu0, hy0, hypos, hgt⟩, by rwa [hpt], fun i => ?_⟩
          rw [mvPolyLocWnEval_congr p (W₀ i) _ hG hpt]; exact hsol i
  have hbi_5a := isFiniteUnionAffineCosetsWn_biUnion p R _ h5a_r
  refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_or p hbi_5a h5b)
  constructor
  · rintro (⟨r₀, _, w, y, hwgt, hy0, hypos, hr0, _, hG, hsol⟩ | ⟨u, y, hugt, hy0, hypos, hG, hsol⟩)
    · have ⟨hx_ne, hx_val⟩ := addVal_add_eq_of_hasValGt v hr0.1 (y := w) (by rw [hr0.2]; exact hwgt)
      exact ⟨r₀ + w, y, hx_ne, hy0, by rw [hx_val, hr0.2], hypos, hG, hsol⟩
    · have ⟨hx_ne, hx_val⟩ := addVal_add_eq_of_hasValGt v (one_ne_zero (α := L)) (y := u) (by rw [addVal_one]; exact hugt)
      exact ⟨1 + u, y, hx_ne, hy0, by rw [hx_val, addVal_one], hypos, hG, hsol⟩
  · rintro ⟨x, y, hx0, hy0, hxval, hypos, hG, hsol⟩
    by_cases hnear1 : HasValGt v (x - 1) 0
    · right
      have hpt : ![1 + (x - 1), y] = ![x, y] := by simp
      refine ⟨x - 1, y, hnear1, hy0, hypos, by rwa [hpt], fun i => ?_⟩
      rw [mvPolyLocWnEval_congr p (W₀ i) _ hG hpt]; exact hsol i
    · left
      obtain ⟨r₀, hr₀_R, hr₀_gt⟩ := hR_cov x (Or.inr (le_of_eq hxval.symm))
      have hr₀_unit : r₀ ≠ 0 ∧ addVal v r₀ = 0 := by
        have hrew : r₀ = x + (-(x - r₀)) := by ring
        have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hx0 (y := -(x - r₀)) (by rw [hxval]; exact hasValGt_neg v hr₀_gt)
        rw [← hrew] at hne hval; exact ⟨hne, by rw [hval, hxval]⟩
      have hxm1_ne : x - 1 ≠ 0 := fun h0 => hnear1 (Or.inl h0)
      have hxm1_val : addVal v (x - 1) = 0 := by
        have hge := CoupledAS.hasValGe_sub v (Or.inr (le_of_eq hxval.symm)) (Or.inr (le_of_eq (addVal_one v).symm))
        exact le_antisymm (not_lt.mp fun hgt => hnear1 (Or.inr hgt)) (hge.resolve_left hxm1_ne)
      have hrm1_unit : r₀ - 1 ≠ 0 ∧ addVal v (r₀ - 1) = 0 := by
        have hrew : r₀ - 1 = (x - 1) + (-(x - r₀)) := by ring
        have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hxm1_ne (y := -(x - r₀)) (by rw [hxm1_val]; exact hasValGt_neg v hr₀_gt)
        rw [← hrew] at hne hval; exact ⟨hne, by rw [hval, hxm1_val]⟩
      have hpt : ![r₀ + (x - r₀), y] = ![x, y] := by simp
      refine ⟨r₀, hr₀_R, x - r₀, y, hr₀_gt, hy0, hypos, hr₀_unit, hrm1_unit, by rwa [hpt], fun i => ?_⟩
      rw [mvPolyLocWnEval_congr p (W₀ i) _ hG hpt]; exact hsol i

/-- **THEOREM 4E (3-Line Non-Concurrent Triangle Hyperplane Arrangement `G(X, Y) = X · Y · (X + Y - 1)`,
ALL `n ≥ 1`, ALL `p ≥ 2`!):**
Unlike central arrangements (Theorem 4C), `X · Y · (X + Y - 1)` has 3 distinct pairwise intersections
`(0, 0)`, `(1, 0)`, `(0, 1)` plus the line at infinity. Under `PerfectRing L p`, `hHensel`,
`hNontriv`, `hFinResidue` (NO `IsHenselianVal v` needed!), the global $W_n$-image of ANY rational
Witt tuple `W : Fin m → Wn p n (Localization.Away (X · Y · (X + Y - 1)))` is a
**FINITE UNION OF AFFINE `ℤ/p^nℤ`-COSETS**! -/
theorem rat2_triangle_hyperplane_arr_global_finite_union_cosets_Wn [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n m : ℕ} (hn : 1 ≤ n)
    (W : Fin m → Wn p n (Localization.Away
      (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) *
        (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) - 1)))) :
    let G : MvPolynomial (Fin 2) L :=
      MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) *
        (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) - 1)
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  classical
  dsimp only
  have hFinRes := hFinResidue_imp_hFinRes v p hHensel hFinResidue
  obtain ⟨R, hR_int, hR_cov⟩ := hFinResidue
  let G : MvPolynomial (Fin 2) L :=
    MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) *
      (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) - 1)
  have hev_G : ∀ x y : L, MvPolynomial.eval ![x, y] G = x * y * (x + y - 1) := fun x y => by
    dsimp only [G]; simp
  have hvec2 : ∀ u : Fin 2 → L, ![u 0, u 1] = u := fun u => by funext i; fin_cases i <;> rfl
  -- Helper: standard 2-term sum dominance `single q1 c1 + single q2 c2 + single q3 c3`
  have hdom_trinom : ∀ {k : ℕ} (c₁ : L) (hc₁ : c₁ ≠ 0) (q₁ : Fin k → ℤ)
      (c₂ : L) (q₂ : Fin k → ℤ) (c₃ : L) (q₃ : Fin k → ℤ) (D : Set (Fin k → L)),
      (∀ x ∈ D, HasValGt v c₂ (addVal v c₁ + mvLaurentDotR q₁ (fun j => addVal v (x j)) -
        mvLaurentDotR q₂ (fun j => addVal v (x j)))) →
      (∀ x ∈ D, HasValGt v c₃ (addVal v c₁ + mvLaurentDotR q₁ (fun j => addVal v (x j)) -
        mvLaurentDotR q₃ (fun j => addVal v (x j)))) →
      IsTermwiseMonomialDom v
        (AddMonoidAlgebra.single q₁ c₁ + AddMonoidAlgebra.single q₂ c₂ + AddMonoidAlgebra.single q₃ c₃) D := by
    intro k c₁ hc₁ q₁ c₂ q₂ c₃ q₃ D h₂ h₃
    have hrew : (AddMonoidAlgebra.single q₁ c₁ + AddMonoidAlgebra.single q₂ c₂ + AddMonoidAlgebra.single q₃ c₃ : MvLaurent k L) =
        AddMonoidAlgebra.single q₁ c₁ + ∑ s ∈ (Finset.univ : Finset (Fin 2)),
          AddMonoidAlgebra.single (![q₂, q₃] s) (![c₂, c₃] s) := by
      rw [Fin.sum_univ_two]; simp [add_assoc]
    rw [hrew]
    refine isTermwiseMonomialDom_single_add_sum v Finset.univ c₁ hc₁ q₁ ![c₂, c₃] ![q₂, q₃] D fun x hx s _ => ?_
    fin_cases s
    · exact h₂ x hx
    · exact h₃ x hx
  -- Reusable dot-product shorthands on `Fin 2`
  have hdot2_00 : ∀ q : Fin 2 → L, mvLaurentDotR ![0, 0] (fun s => addVal v (q s)) = 0 := fun q => by
    unfold mvLaurentDotR; rw [Fin.sum_univ_two]; simp
  have hdot2_10 : ∀ q : Fin 2 → L, mvLaurentDotR ![1, 0] (fun s => addVal v (q s)) = addVal v (q 0) := fun q => by
    unfold mvLaurentDotR; rw [Fin.sum_univ_two]; simp
  have hdot2_01 : ∀ q : Fin 2 → L, mvLaurentDotR ![0, 1] (fun s => addVal v (q s)) = addVal v (q 1) := fun q => by
    unfold mvLaurentDotR; rw [Fin.sum_univ_two]; simp
  have hdot2_11 : ∀ q : Fin 2 → L, mvLaurentDotR ![1, 1] (fun s => addVal v (q s)) = addVal v (q 0) + addVal v (q 1) := fun q => by
    unfold mvLaurentDotR; rw [Fin.sum_univ_two]; simp
  have hdot1_0 : ∀ q : Fin 1 → L, mvLaurentDotR ![0] (fun s => addVal v (q s)) = 0 := fun q => by
    unfold mvLaurentDotR; simp
  have hdot1_1 : ∀ q : Fin 1 → L, mvLaurentDotR ![1] (fun s => addVal v (q s)) = addVal v (q 0) := fun q => by
    unfold mvLaurentDotR; simp
  have h0_eq2 : (0 : Fin 2 → ℤ) = ![0, 0] := by funext j; fin_cases j <;> rfl
  have h0_eq1 : (0 : Fin 1 → ℤ) = ![0] := by funext j; rw [Subsingleton.elim j 0]; rfl
  have h1_neg2 : -(1 : MvLaurent 2 L) = AddMonoidAlgebra.single ![0, 0] (-1) := by
    rw [AddMonoidAlgebra.one_def, h0_eq2, mvLaurent_single_neg]
  have h1_neg1 : -(1 : MvLaurent 1 L) = AddMonoidAlgebra.single ![0] (-1) := by
    rw [AddMonoidAlgebra.one_def, h0_eq1, mvLaurent_single_neg]
  -- Pieces 1, 2, 3: pure tropical cones (`v(x) < min(v(y), 0)`, `v(y) < min(v(x), 0)`, `v(x) > 0 ∧ v(y) > 0`)
  let ψ_id : Fin 2 → MvLaurent 2 L := ![AddMonoidAlgebra.single ![1, 0] 1, AddMonoidAlgebra.single ![0, 1] 1]
  have haeval_id : MvPolynomial.aeval ψ_id G =
      AddMonoidAlgebra.single ![1, 0] 1 * AddMonoidAlgebra.single ![0, 1] 1 *
      (AddMonoidAlgebra.single ![1, 0] 1 + AddMonoidAlgebra.single ![0, 1] 1 + AddMonoidAlgebra.single ![0, 0] (-1)) := by
    dsimp only [G, ψ_id]; simp only [map_mul, map_sub, map_add, map_one, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [sub_eq_add_neg, h1_neg2]
  have hcone : ∀ (D : Set (Fin 2 → L)),
      (∀ q ∈ D, ∀ j : Fin 2, q j ≠ 0) →
      (∀ q₀ ∈ D, ∀ q : Fin 2 → L, (∀ j : Fin 2, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D) →
      IsTermwiseMonomialDom v
        (AddMonoidAlgebra.single ![1, 0] 1 + AddMonoidAlgebra.single ![0, 1] 1 + AddMonoidAlgebra.single ![0, 0] (-1)) D →
      IsFiniteUnionAffineCosetsWn p fun ξ =>
        ∃ (x y : L) (_ : ![x, y] ∈ D) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
          ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := fun D hD_nz hD_inv hdom3 => by
    have hdom : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ_id G) D := by
      rw [haeval_id]
      exact isTermwiseMonomialDom_mul v
        (isTermwiseMonomialDom_mul v (isTermwiseMonomialDom_single v one_ne_zero ![1, 0] D)
          (isTermwiseMonomialDom_single v one_ne_zero ![0, 1] D)) hdom3
    have hch := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ_id
      (MvPolynomial.aeval ψ_id G) 1 1 (by rw [mul_one, pow_one]) D hD_nz hD_inv hdom W
    refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hch
    have hpt : ∀ q : Fin 2 → L, (fun i : Fin 2 => mvLaurentEval q (ψ_id i)) = ![q 0, q 1] := fun q => by
      funext i; fin_cases i
      · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] 1) = q 0; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
      · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 1] 1) = q 1; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
    constructor
    · rintro ⟨q, hqD, hG, hsol⟩
      have hq' : ![q 0, q 1] ∈ D := by rwa [hvec2]
      refine ⟨q 0, q 1, hq', by rwa [← hpt q], fun i => ?_⟩
      rw [mvPolyLocWnEval_congr p (W i) _ hG (hpt q).symm]; exact hsol i
    · rintro ⟨x, y, hxyD, hG, hsol⟩
      refine ⟨![x, y], hxyD, by rwa [hpt ![x, y]], fun i => ?_⟩
      rw [mvPolyLocWnEval_congr p (W i) _ hG (hpt ![x, y])]; exact hsol i
  -- Piece 1: `v(x) < v(y) ∧ v(x) < 0`
  let D_xlt : Set (Fin 2 → L) := {q | q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ addVal v (q 0) < addVal v (q 1) ∧ addVal v (q 0) < 0}
  have hP1 := hcone D_xlt (fun q h j => by fin_cases j <;> [exact h.1; exact h.2.1])
    (fun q₀ hq₀ q hb => by
      have hi : ∀ j : Fin 2, q j ≠ 0 ∧ addVal v (q j) = addVal v (q₀ j) := fun j => by
        have hrew : q j = q₀ j + (q j - q₀ j) := by ring
        rw [hrew]; exact addVal_add_eq_of_hasValGt v (by fin_cases j <;> [exact hq₀.1; exact hq₀.2.1]) (hb j)
      exact ⟨(hi 0).1, (hi 1).1, by rw [(hi 0).2, (hi 1).2]; exact hq₀.2.2.1, by rw [(hi 0).2]; exact hq₀.2.2.2⟩)
    (hdom_trinom 1 one_ne_zero ![1, 0] 1 ![0, 1] (-1) ![0, 0] D_xlt
      (fun q hq => by rw [hdot2_10, hdot2_01, addVal_one]; right; rw [addVal_one]; linarith [hq.2.2.1])
      (fun q hq => by rw [hdot2_10, hdot2_00, addVal_one]; right; rw [CoupledAS.addVal_neg, addVal_one]; linarith [hq.2.2.2]))
  -- Piece 2: `v(y) < v(x) ∧ v(y) < 0`
  let D_ylt : Set (Fin 2 → L) := {q | q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ addVal v (q 1) < addVal v (q 0) ∧ addVal v (q 1) < 0}
  have hP2 := hcone D_ylt (fun q h j => by fin_cases j <;> [exact h.1; exact h.2.1])
    (fun q₀ hq₀ q hb => by
      have hi : ∀ j : Fin 2, q j ≠ 0 ∧ addVal v (q j) = addVal v (q₀ j) := fun j => by
        have hrew : q j = q₀ j + (q j - q₀ j) := by ring
        rw [hrew]; exact addVal_add_eq_of_hasValGt v (by fin_cases j <;> [exact hq₀.1; exact hq₀.2.1]) (hb j)
      exact ⟨(hi 0).1, (hi 1).1, by rw [(hi 0).2, (hi 1).2]; exact hq₀.2.2.1, by rw [(hi 1).2]; exact hq₀.2.2.2⟩)
    (by
      have hcomm : (AddMonoidAlgebra.single ![1, 0] (1 : L) + AddMonoidAlgebra.single ![0, 1] 1 + AddMonoidAlgebra.single ![0, 0] (-1) : MvLaurent 2 L) =
          AddMonoidAlgebra.single ![0, 1] 1 + AddMonoidAlgebra.single ![1, 0] 1 + AddMonoidAlgebra.single ![0, 0] (-1) := by abel
      rw [hcomm]
      exact hdom_trinom 1 one_ne_zero ![0, 1] 1 ![1, 0] (-1) ![0, 0] D_ylt
        (fun q hq => by rw [hdot2_01, hdot2_10, addVal_one]; right; rw [addVal_one]; linarith [hq.2.2.1])
        (fun q hq => by rw [hdot2_01, hdot2_00, addVal_one]; right; rw [CoupledAS.addVal_neg, addVal_one]; linarith [hq.2.2.2]))
  -- Piece 3: `0 < v(x) ∧ 0 < v(y)`
  let D_pos : Set (Fin 2 → L) := {q | q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ 0 < addVal v (q 0) ∧ 0 < addVal v (q 1)}
  have hP3 := hcone D_pos (fun q h j => by fin_cases j <;> [exact h.1; exact h.2.1])
    (fun q₀ hq₀ q hb => by
      have hi : ∀ j : Fin 2, q j ≠ 0 ∧ addVal v (q j) = addVal v (q₀ j) := fun j => by
        have hrew : q j = q₀ j + (q j - q₀ j) := by ring
        rw [hrew]; exact addVal_add_eq_of_hasValGt v (by fin_cases j <;> [exact hq₀.1; exact hq₀.2.1]) (hb j)
      exact ⟨(hi 0).1, (hi 1).1, by rw [(hi 0).2]; exact hq₀.2.2.1, by rw [(hi 1).2]; exact hq₀.2.2.2⟩)
    (by
      have hcomm : (AddMonoidAlgebra.single ![1, 0] (1 : L) + AddMonoidAlgebra.single ![0, 1] 1 + AddMonoidAlgebra.single ![0, 0] (-1) : MvLaurent 2 L) =
          AddMonoidAlgebra.single ![0, 0] (-1) + AddMonoidAlgebra.single ![1, 0] 1 + AddMonoidAlgebra.single ![0, 1] 1 := by abel
      rw [hcomm]
      exact hdom_trinom (-1) (neg_ne_zero.mpr one_ne_zero) ![0, 0] 1 ![1, 0] 1 ![0, 1] D_pos
        (fun q hq => by rw [hdot2_00, hdot2_10, CoupledAS.addVal_neg, addVal_one]; right; rw [addVal_one]; linarith [hq.2.2.1])
        (fun q hq => by rw [hdot2_00, hdot2_01, CoupledAS.addVal_neg, addVal_one]; right; rw [addVal_one]; linarith [hq.2.2.2]))
  -- Piece 4: `v(x) = v(y) < 0`
  have hP4 : IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (_ : x ≠ 0) (_ : y ≠ 0) (_ : addVal v x = addVal v y) (_ : addVal v x < 0)
        (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
    -- 4a: `u = x + y - 1`, `v(u) > v(x)`: `y = -x + 1 + u`
    let D_4a : Set (Fin 2 → L) := {q | q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ addVal v (q 0) < 0 ∧ addVal v (q 0) < addVal v (q 1)}
    let ψ_4a : Fin 2 → MvLaurent 2 L :=
      ![AddMonoidAlgebra.single ![1, 0] 1,
        AddMonoidAlgebra.single ![1, 0] (-1) + AddMonoidAlgebra.single ![0, 0] 1 + AddMonoidAlgebra.single ![0, 1] 1]
    have haeval_4a : MvPolynomial.aeval ψ_4a G =
        AddMonoidAlgebra.single ![1, 0] 1 *
        (AddMonoidAlgebra.single ![1, 0] (-1) + AddMonoidAlgebra.single ![0, 0] 1 + AddMonoidAlgebra.single ![0, 1] 1) *
        AddMonoidAlgebra.single ![0, 1] 1 := by
      dsimp only [G, ψ_4a]; simp only [map_mul, map_sub, map_add, map_one, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      congr 1
      rw [AddMonoidAlgebra.one_def, h0_eq2]
      have h1m1 : (AddMonoidAlgebra.single ![1, 0] (1 : L) + AddMonoidAlgebra.single ![1, 0] (-1) : MvLaurent 2 L) = 0 := by
        rw [mvLaurent_single_add, add_neg_cancel, mvLaurent_single_zero]
      calc (AddMonoidAlgebra.single ![(1 : ℤ), 0] (1 : L) : MvLaurent 2 L) +
            (AddMonoidAlgebra.single ![(1 : ℤ), 0] (-1) + AddMonoidAlgebra.single ![(0 : ℤ), 0] 1 +
              AddMonoidAlgebra.single ![(0 : ℤ), 1] 1) - AddMonoidAlgebra.single ![(0 : ℤ), 0] 1
          = (AddMonoidAlgebra.single ![(1 : ℤ), 0] (1 : L) + AddMonoidAlgebra.single ![(1 : ℤ), 0] (-1)) +
            AddMonoidAlgebra.single ![(0 : ℤ), 1] 1 := by abel
        _ = AddMonoidAlgebra.single ![(0 : ℤ), 1] 1 := by rw [h1m1, zero_add]
    have hdom_4a : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ_4a G) D_4a := by
      rw [haeval_4a]
      exact isTermwiseMonomialDom_mul v
        (isTermwiseMonomialDom_mul v (isTermwiseMonomialDom_single v one_ne_zero ![1, 0] D_4a)
          (hdom_trinom (-1) (neg_ne_zero.mpr one_ne_zero) ![1, 0] 1 ![0, 0] 1 ![0, 1] D_4a
            (fun q hq => by rw [hdot2_10, hdot2_00, CoupledAS.addVal_neg, addVal_one]; right; rw [addVal_one]; linarith [hq.2.2.1])
            (fun q hq => by rw [hdot2_10, hdot2_01, CoupledAS.addVal_neg, addVal_one]; right; rw [addVal_one]; linarith [hq.2.2.2])))
        (isTermwiseMonomialDom_single v one_ne_zero ![0, 1] D_4a)
    have hch_4a := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ_4a (MvPolynomial.aeval ψ_4a G) 1 1
      (by rw [mul_one, pow_one]) D_4a (fun q h j => by fin_cases j <;> [exact h.1; exact h.2.1])
      (fun q₀ hq₀ q hb => by
        have hi : ∀ j : Fin 2, q j ≠ 0 ∧ addVal v (q j) = addVal v (q₀ j) := fun j => by
          have hrew : q j = q₀ j + (q j - q₀ j) := by ring
          rw [hrew]; exact addVal_add_eq_of_hasValGt v (by fin_cases j <;> [exact hq₀.1; exact hq₀.2.1]) (hb j)
        exact ⟨(hi 0).1, (hi 1).1, by rw [(hi 0).2]; exact hq₀.2.2.1, by rw [(hi 0).2, (hi 1).2]; exact hq₀.2.2.2⟩) hdom_4a W
    -- 4b: `y = x * (r + w)` (`r ∈ R`, `r, r + 1 ∈ 𝒪_Lˣ`, `w ∈ 𝔪_L`, `v(x) < 0`)
    have hch_4b_r : ∀ r₀ ∈ R,
        IsFiniteUnionAffineCosetsWn p fun ξ =>
          ∃ (x w : L) (_ : x ≠ 0) (_ : addVal v x < 0) (_ : HasValGt v w 0),
            (r₀ ≠ 0 ∧ addVal v r₀ = 0) ∧ (r₀ + 1 ≠ 0 ∧ addVal v (r₀ + 1) = 0) ∧
            ∃ (hG : MvPolynomial.eval ![x, x * (r₀ + w)] G ≠ 0),
              ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
      intro r₀ _
      by_cases hgood : (r₀ ≠ 0 ∧ addVal v r₀ = 0) ∧ (r₀ + 1 ≠ 0 ∧ addVal v (r₀ + 1) = 0)
      · let D_n1 : Set (Fin 1 → L) := {q | q 0 ≠ 0 ∧ addVal v (q 0) < 0}
        let ψ_w0 : Fin 2 → MvLaurent 1 L := ![AddMonoidAlgebra.single ![1] 1, AddMonoidAlgebra.single ![1] r₀]
        have haeval_w0 : MvPolynomial.aeval ψ_w0 G =
            AddMonoidAlgebra.single ![1] 1 * AddMonoidAlgebra.single ![1] r₀ *
            (AddMonoidAlgebra.single ![1] (r₀ + 1) + AddMonoidAlgebra.single ![0] (-1)) := by
          dsimp only [G, ψ_w0]; simp only [map_mul, map_sub, map_add, map_one, MvPolynomial.aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [sub_eq_add_neg, h1_neg1, mvLaurent_single_add, add_comm (1 : L) r₀]
        have hdom_w0 : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ_w0 G) D_n1 := by
          rw [haeval_w0]
          exact isTermwiseMonomialDom_mul v
            (isTermwiseMonomialDom_mul v (isTermwiseMonomialDom_single v one_ne_zero ![1] D_n1)
              (isTermwiseMonomialDom_single v hgood.1.1 ![1] D_n1))
            (isTermwiseMonomialDom_binomial v (r₀ + 1) hgood.2.1 ![1] (-1) ![0] D_n1 fun q hq => by
              rw [hdot1_1, hdot1_0, hgood.2.2]; right; rw [CoupledAS.addVal_neg, addVal_one]; linarith [hq.2])
        have hch_w0 := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ_w0 (MvPolynomial.aeval ψ_w0 G) 1 1
          (by rw [mul_one, pow_one]) D_n1 (fun q h j => by rw [Subsingleton.elim j 0]; exact h.1)
          (fun q₀ hq₀ q hb => by
            have hrew : q 0 = q₀ 0 + (q 0 - q₀ 0) := by ring
            have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hq₀.1 (hb 0)
            rw [← hrew] at hne hval; exact ⟨hne, by rw [hval]; exact hq₀.2⟩) hdom_w0 W
        let D_n2 : Set (Fin 2 → L) := {q | q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ addVal v (q 0) < 0 ∧ 0 < addVal v (q 1)}
        let ψ_wnz : Fin 2 → MvLaurent 2 L :=
          ![AddMonoidAlgebra.single ![1, 0] 1, AddMonoidAlgebra.single ![1, 0] r₀ + AddMonoidAlgebra.single ![1, 1] 1]
        have haeval_wnz : MvPolynomial.aeval ψ_wnz G =
            AddMonoidAlgebra.single ![1, 0] 1 *
            (AddMonoidAlgebra.single ![1, 0] r₀ + AddMonoidAlgebra.single ![1, 1] 1) *
            (AddMonoidAlgebra.single ![1, 0] (r₀ + 1) + AddMonoidAlgebra.single ![1, 1] 1 + AddMonoidAlgebra.single ![0, 0] (-1)) := by
          dsimp only [G, ψ_wnz]; simp only [map_mul, map_sub, map_add, map_one, MvPolynomial.aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          congr 1; rw [sub_eq_add_neg, h1_neg2, ← add_assoc, mvLaurent_single_add, add_comm (1 : L) r₀]
        have hdom_wnz : IsTermwiseMonomialDom v (MvPolynomial.aeval ψ_wnz G) D_n2 := by
          rw [haeval_wnz]
          exact isTermwiseMonomialDom_mul v
            (isTermwiseMonomialDom_mul v (isTermwiseMonomialDom_single v one_ne_zero ![1, 0] D_n2)
              (isTermwiseMonomialDom_binomial v r₀ hgood.1.1 ![1, 0] 1 ![1, 1] D_n2 fun q hq => by
                rw [hdot2_10, hdot2_11, hgood.1.2]; right; rw [addVal_one]; linarith [hq.2.2.2]))
            (hdom_trinom (r₀ + 1) hgood.2.1 ![1, 0] 1 ![1, 1] (-1) ![0, 0] D_n2
              (fun q hq => by rw [hdot2_10, hdot2_11, hgood.2.2]; right; rw [addVal_one]; linarith [hq.2.2.2])
              (fun q hq => by rw [hdot2_10, hdot2_00, hgood.2.2]; right; rw [CoupledAS.addVal_neg, addVal_one]; linarith [hq.2.2.1]))
        have hch_wnz := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ_wnz (MvPolynomial.aeval ψ_wnz G) 1 1
          (by rw [mul_one, pow_one]) D_n2 (fun q h j => by fin_cases j <;> [exact h.1; exact h.2.1])
          (fun q₀ hq₀ q hb => by
            have hi : ∀ j : Fin 2, q j ≠ 0 ∧ addVal v (q j) = addVal v (q₀ j) := fun j => by
              have hrew : q j = q₀ j + (q j - q₀ j) := by ring
              rw [hrew]; exact addVal_add_eq_of_hasValGt v (by fin_cases j <;> [exact hq₀.1; exact hq₀.2.1]) (hb j)
            exact ⟨(hi 0).1, (hi 1).1, by rw [(hi 0).2]; exact hq₀.2.2.1, by rw [(hi 1).2]; exact hq₀.2.2.2⟩) hdom_wnz W
        refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_or p hch_w0 hch_wnz)
        constructor
        · rintro (⟨q, hqD, hG, hsol⟩ | ⟨q, hqD, hG, hsol⟩)
          · have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_w0 i)) = ![q 0, q 0 * (r₀ + 0)] := by
              funext i; fin_cases i
              · change mvLaurentEval q (AddMonoidAlgebra.single ![1] 1) = q 0; rw [mvLaurentEval_single]; simp
              · change mvLaurentEval q (AddMonoidAlgebra.single ![1] r₀) = q 0 * (r₀ + 0); rw [mvLaurentEval_single]; simp [mul_comm]
            refine ⟨q 0, 0, hqD.1, hqD.2, Or.inl rfl, hgood.1, hgood.2, by rwa [← hpt], fun i => ?_⟩
            rw [mvPolyLocWnEval_congr p (W i) _ hG hpt.symm]; exact hsol i
          · have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_wnz i)) = ![q 0, q 0 * (r₀ + q 1)] := by
              funext i; fin_cases i
              · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] 1) = q 0; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
              · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] r₀ + AddMonoidAlgebra.single ![1, 1] 1) = q 0 * (r₀ + q 1)
                rw [mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single, Fin.prod_univ_two, Fin.prod_univ_two]; simp; ring
            refine ⟨q 0, q 1, hqD.1, hqD.2.2.1, Or.inr hqD.2.2.2, hgood.1, hgood.2, by rwa [← hpt], fun i => ?_⟩
            rw [mvPolyLocWnEval_congr p (W i) _ hG hpt.symm]; exact hsol i
        · rintro ⟨x, w, hx0, hxneg, hwgt, _, _, hG, hsol⟩
          by_cases hw0 : w = 0
          · subst hw0; left
            let q : Fin 1 → L := ![x]
            have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_w0 i)) = ![x, x * (r₀ + 0)] := by
              funext i; fin_cases i
              · change mvLaurentEval q (AddMonoidAlgebra.single ![1] 1) = x; rw [mvLaurentEval_single]; simp [q]
              · change mvLaurentEval q (AddMonoidAlgebra.single ![1] r₀) = x * (r₀ + 0); rw [mvLaurentEval_single]; simp [q, mul_comm]
            refine ⟨q, ⟨hx0, hxneg⟩, by rwa [hpt], fun i => ?_⟩
            rw [mvPolyLocWnEval_congr p (W i) _ hG hpt]; exact hsol i
          · right
            let q : Fin 2 → L := ![x, w]
            have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_wnz i)) = ![x, x * (r₀ + w)] := by
              funext i; fin_cases i
              · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] 1) = x; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp [q]
              · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] r₀ + AddMonoidAlgebra.single ![1, 1] 1) = x * (r₀ + w)
                rw [mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single, Fin.prod_univ_two, Fin.prod_univ_two]; simp [q]; ring
            refine ⟨q, ⟨hx0, hw0, hxneg, hwgt.resolve_left hw0⟩, by rwa [hpt], fun i => ?_⟩
            rw [mvPolyLocWnEval_congr p (W i) _ hG hpt]; exact hsol i
      · refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_false p)
        simp only [false_iff, not_exists]; intro _ _ _ _ _ h; exact hgood ⟨h.1, h.2.1⟩
    have hbi_4b := isFiniteUnionAffineCosetsWn_biUnion p R _ hch_4b_r
    refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_or p hch_4a hbi_4b)
    constructor
    · rintro (⟨q, hqD, hG, hsol⟩ | ⟨r₀, _, x, w, hx0, hxneg, hwgt, hr0, _, hG, hsol⟩)
      · have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_4a i)) = ![q 0, -q 0 + 1 + q 1] := by
          funext i; fin_cases i
          · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] 1) = q 0; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
          · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] (-1) + AddMonoidAlgebra.single ![0, 0] 1 +
              AddMonoidAlgebra.single ![0, 1] 1) = -q 0 + 1 + q 1
            rw [mvLaurentEval_add, mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single, mvLaurentEval_single,
              Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]; simp
        have h1u_gt : HasValGt v (1 + q 1) (addVal v (q 0)) := by
          have h1 : HasValGt v (1 : L) (addVal v (q 0)) := Or.inr (by rw [addVal_one]; exact hqD.2.2.1)
          have h2 : HasValGt v (q 1) (addVal v (q 0)) := Or.inr hqD.2.2.2
          exact hasValGt_add v h1 h2
        have ⟨hy_ne, hy_val⟩ := addVal_add_eq_of_hasValGt v (neg_ne_zero.mpr hqD.1) (y := 1 + q 1)
          (by rw [CoupledAS.addVal_neg]; exact h1u_gt)
        have hrew : -q 0 + 1 + q 1 = -q 0 + (1 + q 1) := by ring
        rw [← hrew] at hy_ne hy_val
        refine ⟨q 0, -q 0 + 1 + q 1, hqD.1, hy_ne, by rw [hy_val, CoupledAS.addVal_neg], hqD.2.2.1,
          by rwa [← hpt], fun i => ?_⟩
        rw [mvPolyLocWnEval_congr p (W i) _ hG hpt.symm]; exact hsol i
      · have ⟨hrw_ne, hrw_val⟩ := addVal_add_eq_of_hasValGt v hr0.1 (y := w) (by rw [hr0.2]; exact hwgt)
        have hy_ne : x * (r₀ + w) ≠ 0 := mul_ne_zero hx0 hrw_ne
        have hy_val : addVal v (x * (r₀ + w)) = addVal v x := by
          rw [addVal_mul v hx0 hrw_ne, hrw_val, hr0.2, add_zero]
        exact ⟨x, x * (r₀ + w), hx0, hy_ne, hy_val.symm, hxneg, hG, hsol⟩
    · rintro ⟨x, y, hx0, hy0, hxy_eq, hxneg, hG, hsol⟩
      set u : L := x + y - 1
      have hu_ne : u ≠ 0 := by
        intro h0; apply hG; rw [hev_G]; dsimp only [u] at h0; rw [h0, mul_zero]
      have hu_ge : addVal v x ≤ addVal v u := by
        have h1 := CoupledAS.hasValGe_add v (Or.inr (le_refl (addVal v x))) (Or.inr hxy_eq.le)
        have h2 := CoupledAS.hasValGe_sub v h1 (Or.inr (by rw [addVal_one]; linarith))
        exact h2.resolve_left hu_ne
      by_cases hu_gt : addVal v x < addVal v u
      · left
        let q : Fin 2 → L := ![x, u]
        have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_4a i)) = ![x, y] := by
          funext i; fin_cases i
          · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] 1) = x; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp [q]
          · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] (-1) + AddMonoidAlgebra.single ![0, 0] 1 +
              AddMonoidAlgebra.single ![0, 1] 1) = y
            rw [mvLaurentEval_add, mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single, mvLaurentEval_single,
              Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]; simp [q, u]
        refine ⟨q, ⟨hx0, hu_ne, hxneg, hu_gt⟩, by rwa [hpt], fun i => ?_⟩
        rw [mvPolyLocWnEval_congr p (W i) _ hG hpt]; exact hsol i
      · right
        have hu_eq : addVal v u = addVal v x := le_antisymm (not_lt.mp hu_gt) hu_ge
        set t : L := y / x
        have ht_ne : t ≠ 0 := div_ne_zero hy0 hx0
        have ht_val : addVal v t = 0 := by
          dsimp only [t]; rw [div_eq_mul_inv, addVal_mul v hy0 (inv_ne_zero hx0), CoupledAS.addVal_inv v hx0, hxy_eq, add_neg_cancel]
        obtain ⟨r₀, hr₀_R, hr₀_gt⟩ := hR_cov t (Or.inr (le_of_eq ht_val.symm))
        have hr₀_unit : r₀ ≠ 0 ∧ addVal v r₀ = 0 := by
          have hrew : r₀ = t + (-(t - r₀)) := by ring
          have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v ht_ne (y := -(t - r₀)) (by rw [ht_val]; exact hasValGt_neg v hr₀_gt)
          rw [← hrew] at hne hval; exact ⟨hne, by rw [hval, ht_val]⟩
        have ht1_eq : t + 1 = (u + 1) / x := by dsimp only [t, u]; field_simp [hx0]; ring
        have ⟨hu1_ne, hu1_val⟩ := addVal_add_eq_of_hasValGt v hu_ne (y := (1 : L))
          (Or.inr (by rw [addVal_one, hu_eq]; exact hxneg))
        have ht1_ne : t + 1 ≠ 0 := by rw [ht1_eq]; exact div_ne_zero hu1_ne hx0
        have ht1_val : addVal v (t + 1) = 0 := by
          rw [ht1_eq, div_eq_mul_inv, addVal_mul v hu1_ne (inv_ne_zero hx0), CoupledAS.addVal_inv v hx0, hu1_val, hu_eq, add_neg_cancel]
        have hr1_unit : r₀ + 1 ≠ 0 ∧ addVal v (r₀ + 1) = 0 := by
          have hrew : r₀ + 1 = (t + 1) + (-(t - r₀)) := by ring
          have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v ht1_ne (y := -(t - r₀)) (by rw [ht1_val]; exact hasValGt_neg v hr₀_gt)
          rw [← hrew] at hne hval; exact ⟨hne, by rw [hval, ht1_val]⟩
        have hpt : ![x, x * (r₀ + (t - r₀))] = ![x, y] := by
          rw [add_sub_cancel]; dsimp only [t]; field_simp [hx0]
        refine ⟨r₀, hr₀_R, x, t - r₀, hx0, hxneg, hr₀_gt, hr₀_unit, hr1_unit, by rwa [hpt], fun i => ?_⟩
        rw [mvPolyLocWnEval_congr p (W i) _ hG hpt]; exact hsol i
  -- Piece 5 (parameterized on ANY `W₀`, reused for Piece 6 via `X ↔ Y` swap!): `v(x) = 0 ∧ 0 < v(y)`!
  have hP5_gen : ∀ (W₀ : Fin m → Wn p n (Localization.Away G)),
      IsFiniteUnionAffineCosetsWn p fun ξ =>
        ∃ (x y : L) (_ : x ≠ 0) (_ : y ≠ 0) (_ : addVal v x = 0) (_ : 0 < addVal v y)
          (hG : MvPolynomial.eval ![x, y] G ≠ 0),
          ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W₀ i) hG) (ξ i) := fun W₀ =>
    rat2_triangle_unit_pos_Wn v p hHensel hNontriv ⟨R, hR_int, hR_cov⟩ hn W₀
  have hP5 := hP5_gen W
  -- Piece 6 (`v(y) = 0 ∧ 0 < v(x)`): exact `X ↔ Y` swap into `hP5_gen`!
  have hP6 : IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (_ : x ≠ 0) (_ : y ≠ 0) (_ : addVal v y = 0) (_ : 0 < addVal v x)
        (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
    let sw : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.X 1, MvPolynomial.X 0]
    have hsw_G : MvPolynomial.bind₁ sw G * 1 = G ^ 1 := by
      rw [mul_one, pow_one]; dsimp only [G, sw]
      simp only [map_mul, map_sub, map_add, map_one, MvPolynomial.bind₁_X_right,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    let W_sw : Fin m → Wn p n (Localization.Away G) := fun i =>
      wnMap p n (mvPolyLocPullback sw G G 1 1 hsw_G) (W i)
    refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (hP5_gen W_sw)
    have hW_ev : ∀ (a b : L) (hab : MvPolynomial.eval ![a, b] G ≠ 0) (hba : MvPolynomial.eval ![b, a] G ≠ 0) (i : Fin m),
        mvPolyLocWnEval p (W_sw i) hab = mvPolyLocWnEval p (W i) hba := fun a b hab hba i => by
      have hfn : (fun s : Fin 2 => MvPolynomial.eval ![a, b] (sw s)) = ![b, a] := by funext s; fin_cases s <;> simp [sw]
      ext j; rw [coeff_mvPolyLocWnEval, coeff_mvPolyLocWnEval]
      dsimp only [W_sw]; rw [coeff_wnMap, mvPolyLocEvalHom_pullback sw G G 1 1 hsw_G ![a, b] hab (by rwa [hfn])]
      have hcongr : ∀ (u₁ u₂ : Fin 2 → L) (hu₁ : MvPolynomial.eval u₁ G ≠ 0) (hu₂ : MvPolynomial.eval u₂ G ≠ 0),
          u₁ = u₂ → mvPolyLocEvalHom u₁ hu₁ ((W i).coeff j) = mvPolyLocEvalHom u₂ hu₂ ((W i).coeff j) := by
        rintro u₁ _ hu₁ hu₂ rfl; rfl
      exact hcongr _ _ _ _ hfn
    constructor
    · rintro ⟨y, x, hy0, hx0, hyval, hxpos, hG, hsol⟩
      have hG' : MvPolynomial.eval ![x, y] G ≠ 0 := by rw [hev_G]; rw [hev_G] at hG; intro h0; apply hG; linear_combination h0
      refine ⟨x, y, hx0, hy0, hyval, hxpos, hG', fun i => ?_⟩
      rw [← hW_ev y x hG hG' i]; exact hsol i
    · rintro ⟨x, y, hx0, hy0, hyval, hxpos, hG, hsol⟩
      have hG' : MvPolynomial.eval ![y, x] G ≠ 0 := by rw [hev_G]; rw [hev_G] at hG; intro h0; apply hG; linear_combination h0
      refine ⟨y, x, hy0, hx0, hyval, hxpos, hG', fun i => ?_⟩
      rw [hW_ev y x hG' hG i]; exact hsol i
  -- Piece 7: `v(x) = 0 ∧ v(y) = 0` (`(a, b) ∈ R × R` with `a, b ∈ 𝒪_Lˣ`)!
  have hP7_cell : ∀ ab ∈ R ×ˢ R,
      IsFiniteUnionAffineCosetsWn p fun ξ =>
        ∃ (x y : L) (_ : HasValGt v (x - ab.1) 0) (_ : HasValGt v (y - ab.2) 0),
          (ab.1 ≠ 0 ∧ addVal v ab.1 = 0) ∧ (ab.2 ≠ 0 ∧ addVal v ab.2 = 0) ∧
          ∃ (hG : MvPolynomial.eval ![x, y] G ≠ 0),
            ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
    intro ab hab
    by_cases hunit : (ab.1 ≠ 0 ∧ addVal v ab.1 = 0) ∧ (ab.2 ≠ 0 ∧ addVal v ab.2 = 0)
    · by_cases hline : HasValGt v (ab.1 + ab.2 - 1) 0
      · -- Near line `x + y = 1`: `x = a + u, y = (1 - a) - u + z` (`u ∈ 𝔪_L, z ∈ 𝔪_L \ {0}`), `1 - a ∈ 𝒪_Lˣ`!
        have h1ma_unit : 1 - ab.1 ≠ 0 ∧ addVal v (1 - ab.1) = 0 := by
          have hrew : 1 - ab.1 = ab.2 + (-(ab.1 + ab.2 - 1)) := by ring
          have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hunit.2.1 (y := -(ab.1 + ab.2 - 1)) (by rw [hunit.2.2]; exact hasValGt_neg v hline)
          rw [← hrew] at hne hval; exact ⟨hne, by rw [hval, hunit.2.2]⟩
        let D_p1 : Set (Fin 1 → L) := {q | q 0 ≠ 0 ∧ 0 < addVal v (q 0)}
        let D_p2 : Set (Fin 2 → L) := {q | q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ 0 < addVal v (q 0) ∧ 0 < addVal v (q 1)}
        let ψ_u0 : Fin 2 → MvLaurent 1 L :=
          ![AddMonoidAlgebra.single ![0] ab.1, AddMonoidAlgebra.single ![0] (1 - ab.1) + AddMonoidAlgebra.single ![1] 1]
        have haeval_u0 : MvPolynomial.aeval ψ_u0 G =
            AddMonoidAlgebra.single ![0] ab.1 *
            (AddMonoidAlgebra.single ![0] (1 - ab.1) + AddMonoidAlgebra.single ![1] 1) *
            AddMonoidAlgebra.single ![1] 1 := by
          dsimp only [G, ψ_u0]; simp only [map_mul, map_sub, map_add, map_one, MvPolynomial.aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          congr 1; rw [AddMonoidAlgebra.one_def, h0_eq1]
          have h1a : (AddMonoidAlgebra.single ![(0 : ℤ)] ab.1 + AddMonoidAlgebra.single ![(0 : ℤ)] (1 - ab.1) : MvLaurent 1 L) =
              AddMonoidAlgebra.single ![(0 : ℤ)] 1 := by rw [mvLaurent_single_add, add_sub_cancel]
          linear_combination h1a
        have hch_u0 := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ_u0 (MvPolynomial.aeval ψ_u0 G) 1 1
          (by rw [mul_one, pow_one]) D_p1 (fun q h j => by rw [Subsingleton.elim j 0]; exact h.1)
          (fun q₀ hq₀ q hb => by
            have hrew : q 0 = q₀ 0 + (q 0 - q₀ 0) := by ring
            have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hq₀.1 (hb 0)
            rw [← hrew] at hne hval; exact ⟨hne, by rw [hval]; exact hq₀.2⟩)
          (by
            rw [haeval_u0]
            exact isTermwiseMonomialDom_mul v
              (isTermwiseMonomialDom_mul v (isTermwiseMonomialDom_single v hunit.1.1 ![0] D_p1)
                (isTermwiseMonomialDom_binomial v (1 - ab.1) h1ma_unit.1 ![0] 1 ![1] D_p1 fun q hq => by
                  rw [hdot1_0, hdot1_1, h1ma_unit.2]; right; rw [addVal_one]; linarith [hq.2]))
              (isTermwiseMonomialDom_single v one_ne_zero ![1] D_p1)) W
        let ψ_unz : Fin 2 → MvLaurent 2 L :=
          ![AddMonoidAlgebra.single ![0, 0] ab.1 + AddMonoidAlgebra.single ![1, 0] 1,
            AddMonoidAlgebra.single ![0, 0] (1 - ab.1) + AddMonoidAlgebra.single ![1, 0] (-1) + AddMonoidAlgebra.single ![0, 1] 1]
        have haeval_unz : MvPolynomial.aeval ψ_unz G =
            (AddMonoidAlgebra.single ![0, 0] ab.1 + AddMonoidAlgebra.single ![1, 0] 1) *
            (AddMonoidAlgebra.single ![0, 0] (1 - ab.1) + AddMonoidAlgebra.single ![1, 0] (-1) + AddMonoidAlgebra.single ![0, 1] 1) *
            AddMonoidAlgebra.single ![0, 1] 1 := by
          dsimp only [G, ψ_unz]; simp only [map_mul, map_sub, map_add, map_one, MvPolynomial.aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          congr 1; rw [AddMonoidAlgebra.one_def, h0_eq2]
          have h1a : (AddMonoidAlgebra.single ![(0 : ℤ), 0] ab.1 + AddMonoidAlgebra.single ![(0 : ℤ), 0] (1 - ab.1) : MvLaurent 2 L) =
              AddMonoidAlgebra.single ![(0 : ℤ), 0] 1 := by rw [mvLaurent_single_add, add_sub_cancel]
          have h1m1 : (AddMonoidAlgebra.single ![(1 : ℤ), 0] (1 : L) + AddMonoidAlgebra.single ![(1 : ℤ), 0] (-1) : MvLaurent 2 L) = 0 := by
            rw [mvLaurent_single_add, add_neg_cancel, mvLaurent_single_zero]
          linear_combination h1a + h1m1
        have hch_unz := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ_unz (MvPolynomial.aeval ψ_unz G) 1 1
          (by rw [mul_one, pow_one]) D_p2 (fun q h j => by fin_cases j <;> [exact h.1; exact h.2.1])
          (fun q₀ hq₀ q hb => by
            have hi : ∀ j : Fin 2, q j ≠ 0 ∧ addVal v (q j) = addVal v (q₀ j) := fun j => by
              have hrew : q j = q₀ j + (q j - q₀ j) := by ring
              rw [hrew]; exact addVal_add_eq_of_hasValGt v (by fin_cases j <;> [exact hq₀.1; exact hq₀.2.1]) (hb j)
            exact ⟨(hi 0).1, (hi 1).1, by rw [(hi 0).2]; exact hq₀.2.2.1, by rw [(hi 1).2]; exact hq₀.2.2.2⟩)
          (by
            rw [haeval_unz]
            exact isTermwiseMonomialDom_mul v
              (isTermwiseMonomialDom_mul v
                (isTermwiseMonomialDom_binomial v ab.1 hunit.1.1 ![0, 0] 1 ![1, 0] D_p2 fun q hq => by
                  rw [hdot2_00, hdot2_10, hunit.1.2]; right; rw [addVal_one]; linarith [hq.2.2.1])
                (hdom_trinom (1 - ab.1) h1ma_unit.1 ![0, 0] (-1) ![1, 0] 1 ![0, 1] D_p2
                  (fun q hq => by rw [hdot2_00, hdot2_10, h1ma_unit.2]; right; rw [CoupledAS.addVal_neg, addVal_one]; linarith [hq.2.2.1])
                  (fun q hq => by rw [hdot2_00, hdot2_01, h1ma_unit.2]; right; rw [addVal_one]; linarith [hq.2.2.2])))
              (isTermwiseMonomialDom_single v one_ne_zero ![0, 1] D_p2)) W
        refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_or p hch_u0 hch_unz)
        constructor
        · rintro (⟨q, hqD, hG, hsol⟩ | ⟨q, hqD, hG, hsol⟩)
          · have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_u0 i)) = ![ab.1, 1 - ab.1 + q 0] := by
              funext i; fin_cases i
              · change mvLaurentEval q (AddMonoidAlgebra.single ![0] ab.1) = ab.1; rw [mvLaurentEval_single]; simp
              · change mvLaurentEval q (AddMonoidAlgebra.single ![0] (1 - ab.1) + AddMonoidAlgebra.single ![1] 1) = 1 - ab.1 + q 0
                rw [mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single]; simp
            have hyb : HasValGt v (1 - ab.1 + q 0 - ab.2) 0 := by
              have hrew : 1 - ab.1 + q 0 - ab.2 = -(ab.1 + ab.2 - 1) + q 0 := by ring
              rw [hrew]; exact hasValGt_add v (hasValGt_neg v hline) (Or.inr hqD.2)
            refine ⟨ab.1, 1 - ab.1 + q 0, Or.inl (sub_self _), hyb, hunit.1, hunit.2, by rwa [← hpt], fun i => ?_⟩
            rw [mvPolyLocWnEval_congr p (W i) _ hG hpt.symm]; exact hsol i
          · have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_unz i)) = ![ab.1 + q 0, 1 - ab.1 - q 0 + q 1] := by
              funext i; fin_cases i
              · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 0] ab.1 + AddMonoidAlgebra.single ![1, 0] 1) = ab.1 + q 0
                rw [mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single, Fin.prod_univ_two, Fin.prod_univ_two]; simp
              · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 0] (1 - ab.1) + AddMonoidAlgebra.single ![1, 0] (-1) +
                  AddMonoidAlgebra.single ![0, 1] 1) = 1 - ab.1 - q 0 + q 1
                rw [mvLaurentEval_add, mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single, mvLaurentEval_single,
                  Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]; simp; ring
            have hyb : HasValGt v (1 - ab.1 - q 0 + q 1 - ab.2) 0 := by
              have hrew : 1 - ab.1 - q 0 + q 1 - ab.2 = -(ab.1 + ab.2 - 1) + (-q 0 + q 1) := by ring
              rw [hrew]
              exact hasValGt_add v (hasValGt_neg v hline)
                (hasValGt_add v (hasValGt_neg v (Or.inr hqD.2.2.1)) (Or.inr hqD.2.2.2))
            refine ⟨ab.1 + q 0, 1 - ab.1 - q 0 + q 1,
              by rw [add_sub_cancel_left]; exact Or.inr hqD.2.2.1,
              hyb, hunit.1, hunit.2, by rwa [← hpt], fun i => ?_⟩
            rw [mvPolyLocWnEval_congr p (W i) _ hG hpt.symm]; exact hsol i
        · rintro ⟨x, y, hxa, hyb, _, _, hG, hsol⟩
          set u : L := x - ab.1
          set z : L := x + y - 1
          have hz_ne : z ≠ 0 := by intro h0; apply hG; rw [hev_G]; dsimp only [z] at h0; rw [h0, mul_zero]
          have hz_gt : HasValGt v z 0 := by
            have hrew : z = (x - ab.1) + (y - ab.2) + (ab.1 + ab.2 - 1) := by dsimp only [z]; ring
            rw [hrew]; exact hasValGt_add v (hasValGt_add v hxa hyb) hline
          by_cases hu0 : u = 0
          · left
            let q : Fin 1 → L := ![z]
            have hx_eq : x = ab.1 := sub_eq_zero.mp hu0
            have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_u0 i)) = ![x, y] := by
              funext i; fin_cases i
              · change mvLaurentEval q (AddMonoidAlgebra.single ![0] ab.1) = x; rw [mvLaurentEval_single]; simp [hx_eq]
              · change mvLaurentEval q (AddMonoidAlgebra.single ![0] (1 - ab.1) + AddMonoidAlgebra.single ![1] 1) = y
                rw [mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single]; simp [q, z, hx_eq]
            refine ⟨q, ⟨hz_ne, hz_gt.resolve_left hz_ne⟩, by rwa [hpt], fun i => ?_⟩
            rw [mvPolyLocWnEval_congr p (W i) _ hG hpt]; exact hsol i
          · right
            let q : Fin 2 → L := ![u, z]
            have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_unz i)) = ![x, y] := by
              funext i; fin_cases i
              · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 0] ab.1 + AddMonoidAlgebra.single ![1, 0] 1) = x
                rw [mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single, Fin.prod_univ_two, Fin.prod_univ_two]; simp [q, u]
              · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 0] (1 - ab.1) + AddMonoidAlgebra.single ![1, 0] (-1) +
                  AddMonoidAlgebra.single ![0, 1] 1) = y
                rw [mvLaurentEval_add, mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single, mvLaurentEval_single,
                  Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]; simp [q, u, z]
            refine ⟨q, ⟨hu0, hz_ne, hxa.resolve_left hu0, hz_gt.resolve_left hz_ne⟩, by rwa [hpt], fun i => ?_⟩
            rw [mvPolyLocWnEval_congr p (W i) _ hG hpt]; exact hsol i
      · -- Off all 3 lines: `G(a, b) ∈ 𝒪_Lˣ`, single call to `rat2_unit_const_ball_finite_union_cosets_Wn`!
        let ψ_sh : Fin 2 → MvPolynomial (Fin 2) L :=
          ![MvPolynomial.C ab.1 + MvPolynomial.X (0 : Fin 2), MvPolynomial.C ab.2 + MvPolynomial.X (1 : Fin 2)]
        let Gs : MvPolynomial (Fin 2) L := MvPolynomial.bind₁ ψ_sh G
        have hG_int : ∀ d : Fin 2 →₀ ℕ, HasValGe v (G.coeff d) 0 := by
          have hmul_int : ∀ (A B : MvPolynomial (Fin 2) L),
              (∀ d, HasValGe v (A.coeff d) 0) → (∀ d, HasValGe v (B.coeff d) 0) →
              ∀ d, HasValGe v ((A * B).coeff d) 0 := fun A B hA hB d => by
            rw [MvPolynomial.coeff_mul]; apply hasValGe_sum; intro x _
            have hm := CoupledAS.hasValGe_mul v (hA x.1) (hB x.2); rwa [add_zero] at hm
          have hX_int : ∀ idx : Fin 2, ∀ d : Fin 2 →₀ ℕ, HasValGe v ((MvPolynomial.X idx : MvPolynomial (Fin 2) L).coeff d) 0 :=
            fun idx d => by rw [MvPolynomial.coeff_X]; split_ifs; exact Or.inr (le_of_eq (addVal_one v).symm); exact Or.inl rfl
          have h1_int : ∀ d : Fin 2 →₀ ℕ, HasValGe v ((1 : MvPolynomial (Fin 2) L).coeff d) 0 := fun d => by
            rw [MvPolynomial.coeff_one]; split_ifs; exact Or.inr (le_of_eq (addVal_one v).symm); exact Or.inl rfl
          dsimp only [G]
          exact hmul_int _ _ (hmul_int _ _ (hX_int 0) (hX_int 1)) fun d => by
            change HasValGe v (((MvPolynomial.X 0 : MvPolynomial (Fin 2) L).coeff d + (MvPolynomial.X 1).coeff d) -
              (1 : MvPolynomial (Fin 2) L).coeff d) 0
            exact CoupledAS.hasValGe_sub v (CoupledAS.hasValGe_add v (hX_int 0 d) (hX_int 1 d)) (h1_int d)
        have hGs_int : ∀ d, HasValGe v (Gs.coeff d) 0 :=
          mvPoly2_shift_int v G hG_int (hR_int ab.1 (Finset.mem_product.mp hab).1) (hR_int ab.2 (Finset.mem_product.mp hab).2)
        have hGs_ev : ∀ u w : L, MvPolynomial.eval ![u, w] Gs = MvPolynomial.eval ![ab.1 + u, ab.2 + w] G := fun u w => by
          dsimp only [Gs]; change MvPolynomial.eval₂Hom (RingHom.id L) ![u, w] (MvPolynomial.bind₁ ψ_sh G) = _
          rw [MvPolynomial.eval₂Hom_bind₁]
          have hfn : (fun s : Fin 2 => MvPolynomial.eval₂Hom (RingHom.id L) ![u, w] (ψ_sh s)) = ![ab.1 + u, ab.2 + w] := by
            funext s; fin_cases s <;> simp [ψ_sh]
          rw [hfn]; rfl
        have hGs_0 : MvPolynomial.eval 0 Gs ≠ 0 ∧ addVal v (MvPolynomial.eval 0 Gs) = 0 := by
          have h0 : (0 : Fin 2 → L) = ![0, 0] := by funext s; fin_cases s <;> rfl
          rw [h0, hGs_ev, add_zero, add_zero, hev_G]
          have hl_ne : ab.1 + ab.2 - 1 ≠ 0 := fun h0 => hline (Or.inl h0)
          have hl_val : addVal v (ab.1 + ab.2 - 1) = 0 := by
            have hge := CoupledAS.hasValGe_sub v
              (CoupledAS.hasValGe_add v (Or.inr (le_of_eq hunit.1.2.symm)) (Or.inr (le_of_eq hunit.2.2.symm)))
              (Or.inr (le_of_eq (addVal_one v).symm))
            exact le_antisymm (not_lt.mp fun hgt => hline (Or.inr hgt)) (hge.resolve_left hl_ne)
          refine ⟨mul_ne_zero (mul_ne_zero hunit.1.1 hunit.2.1) hl_ne, ?_⟩
          rw [addVal_mul v (mul_ne_zero hunit.1.1 hunit.2.1) hl_ne, addVal_mul v hunit.1.1 hunit.2.1,
            hunit.1.2, hunit.2.2, hl_val, add_zero, add_zero]
        have hdiv : MvPolynomial.bind₁ ψ_sh G * 1 = Gs ^ 1 := by rw [mul_one, pow_one]
        let Ws : Fin m → Wn p n (Localization.Away Gs) := fun i =>
          wnMap p n (mvPolyLocPullback ψ_sh G Gs 1 1 hdiv) (W i)
        have hch := rat2_unit_const_ball_finite_union_cosets_Wn v p hHensel hNontriv hFinRes hn Gs hGs_int hGs_0 Ws
        refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hch
        have hWs_ev : ∀ (u w : L) (hGs_ne : MvPolynomial.eval ![u, w] Gs ≠ 0)
            (hG_ne : MvPolynomial.eval ![ab.1 + u, ab.2 + w] G ≠ 0) (i : Fin m),
            mvPolyLocWnEval p (Ws i) hGs_ne = mvPolyLocWnEval p (W i) hG_ne := fun u w hGs_ne hG_ne i => by
          have hfn : (fun s : Fin 2 => MvPolynomial.eval ![u, w] (ψ_sh s)) = ![ab.1 + u, ab.2 + w] := by
            funext s; fin_cases s <;> simp [ψ_sh]
          ext j; rw [coeff_mvPolyLocWnEval, coeff_mvPolyLocWnEval]
          dsimp only [Ws]; rw [coeff_wnMap, mvPolyLocEvalHom_pullback ψ_sh G Gs 1 1 hdiv ![u, w] hGs_ne (by rwa [hfn])]
          have hcongr : ∀ (u₁ u₂ : Fin 2 → L) (hu₁ : MvPolynomial.eval u₁ G ≠ 0) (hu₂ : MvPolynomial.eval u₂ G ≠ 0),
              u₁ = u₂ → mvPolyLocEvalHom u₁ hu₁ ((W i).coeff j) = mvPolyLocEvalHom u₂ hu₂ ((W i).coeff j) := by
            rintro u₁ _ hu₁ hu₂ rfl; rfl
          exact hcongr _ _ _ _ hfn
        constructor
        · rintro ⟨u, w, hu, hw, hGs_ne, hsol⟩
          have hG_ne : MvPolynomial.eval ![ab.1 + u, ab.2 + w] G ≠ 0 := by rwa [← hGs_ev]
          refine ⟨ab.1 + u, ab.2 + w, by simpa using hu, by simpa using hw, hunit.1, hunit.2, hG_ne, fun i => ?_⟩
          rw [← hWs_ev u w hGs_ne hG_ne i]; exact hsol i
        · rintro ⟨x, y, hx, hy, _, _, hG_ne, hsol⟩
          have hGs_ne : MvPolynomial.eval ![x - ab.1, y - ab.2] Gs ≠ 0 := by
            rw [hGs_ev, add_sub_cancel, add_sub_cancel]; exact hG_ne
          have hpt : ![ab.1 + (x - ab.1), ab.2 + (y - ab.2)] = ![x, y] := by simp
          refine ⟨x - ab.1, y - ab.2, hx, hy, hGs_ne, fun i => ?_⟩
          rw [hWs_ev (x - ab.1) (y - ab.2) hGs_ne (by rwa [hpt]) i, mvPolyLocWnEval_congr p (W i) _ hG_ne hpt]
          exact hsol i
    · refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_false p)
      simp only [false_iff, not_exists]; intro _ _ _ _ h; exact hunit ⟨h.1, h.2.1⟩
  have hP7 := isFiniteUnionAffineCosetsWn_biUnion p (R ×ˢ R) _ hP7_cell
  -- Combine all 7 pieces!
  have hall := isFiniteUnionAffineCosetsWn_or p
    (isFiniteUnionAffineCosetsWn_or p (isFiniteUnionAffineCosetsWn_or p hP1 hP2) (isFiniteUnionAffineCosetsWn_or p hP3 hP4))
    (isFiniteUnionAffineCosetsWn_or p (isFiniteUnionAffineCosetsWn_or p hP5 hP6) hP7)
  refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hall
  constructor
  · rintro (((⟨x, y, _, hG, hsol⟩ | ⟨x, y, _, hG, hsol⟩) | (⟨x, y, _, hG, hsol⟩ | ⟨x, y, _, _, _, _, hG, hsol⟩)) |
      ((⟨x, y, _, _, _, _, hG, hsol⟩ | ⟨x, y, _, _, _, _, hG, hsol⟩) | ⟨_, _, x, y, _, _, _, _, hG, hsol⟩))
    · exact ⟨x, y, hG, hsol⟩
    · exact ⟨x, y, hG, hsol⟩
    · exact ⟨x, y, hG, hsol⟩
    · exact ⟨x, y, hG, hsol⟩
    · exact ⟨x, y, hG, hsol⟩
    · exact ⟨x, y, hG, hsol⟩
    · exact ⟨x, y, hG, hsol⟩
  · rintro ⟨x, y, hG, hsol⟩
    have hx0 : x ≠ 0 := fun h0 => hG (by rw [hev_G, h0]; ring)
    have hy0 : y ≠ 0 := fun h0 => hG (by rw [hev_G, h0]; ring)
    rcases lt_trichotomy (addVal v x) 0 with hxneg | hxzero | hxpos
    · rcases lt_trichotomy (addVal v x) (addVal v y) with hlt | heq | hgt
      · left; left; left; exact ⟨x, y, ⟨hx0, hy0, hlt, hxneg⟩, hG, hsol⟩
      · left; right; right; exact ⟨x, y, hx0, hy0, heq, hxneg, hG, hsol⟩
      · left; left; right; exact ⟨x, y, ⟨hx0, hy0, hgt, by simp; linarith⟩, hG, hsol⟩
    · rcases lt_trichotomy (addVal v y) 0 with hyneg | hyzero | hypos
      · left; left; right; exact ⟨x, y, ⟨hx0, hy0, by simp; linarith, hyneg⟩, hG, hsol⟩
      · right; right
        obtain ⟨a, ha, hxa⟩ := hR_cov x (Or.inr (le_of_eq hxzero.symm))
        obtain ⟨b, hb, hyb⟩ := hR_cov y (Or.inr (le_of_eq hyzero.symm))
        have ha_unit : a ≠ 0 ∧ addVal v a = 0 := by
          have hrew : a = x + (-(x - a)) := by ring
          have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hx0 (y := -(x - a)) (by rw [hxzero]; exact hasValGt_neg v hxa)
          rw [← hrew] at hne hval; exact ⟨hne, by rw [hval, hxzero]⟩
        have hb_unit : b ≠ 0 ∧ addVal v b = 0 := by
          have hrew : b = y + (-(y - b)) := by ring
          have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hy0 (y := -(y - b)) (by rw [hyzero]; exact hasValGt_neg v hyb)
          rw [← hrew] at hne hval; exact ⟨hne, by rw [hval, hyzero]⟩
        exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, x, y, hxa, hyb, ha_unit, hb_unit, hG, hsol⟩
      · right; left; left; exact ⟨x, y, hx0, hy0, hxzero, hypos, hG, hsol⟩
    · rcases lt_trichotomy (addVal v y) 0 with hyneg | hyzero | hypos
      · left; left; right; exact ⟨x, y, ⟨hx0, hy0, by simp; linarith, hyneg⟩, hG, hsol⟩
      · right; left; right; exact ⟨x, y, hx0, hy0, hyzero, hxpos, hG, hsol⟩
      · left; right; left; exact ⟨x, y, ⟨hx0, hy0, hxpos, hypos⟩, hG, hsol⟩

/-! ### 4.6 General 5-Coefficient Weierstrass Cubics & Smooth Elliptic Curves (ALL `n ≥ 1`, ALL `p ≥ 2`!) -/

/-- General 5-coefficient Weierstrass cubic polynomial
`G(X, Y) = Y² + c₁ X Y + c₃ Y - X³ - c₂ X² - c₄ X - c₆`. -/
noncomputable def weierstrassPoly (c₁ c₂ c₃ c₄ c₆ : L) : MvPolynomial (Fin 2) L :=
  MvPolynomial.X (1 : Fin 2) ^ 2 +
  MvPolynomial.C c₁ * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
  MvPolynomial.C c₃ * MvPolynomial.X (1 : Fin 2) -
  MvPolynomial.X (0 : Fin 2) ^ 3 -
  MvPolynomial.C c₂ * MvPolynomial.X (0 : Fin 2) ^ 2 -
  MvPolynomial.C c₄ * MvPolynomial.X (0 : Fin 2) -
  MvPolynomial.C c₆

/-- Infinity-chart transform of `weierstrassPoly c₁ c₂ c₃ c₄ c₆` under `X = S⁻² U, Y = S⁻³ U`:
`G(S⁻² U, S⁻³ U) = S⁻⁶ · weierstrassInfPoly c₁ c₂ c₃ c₄ c₆ (S, U)`. -/
noncomputable def weierstrassInfPoly (c₁ c₂ c₃ c₄ c₆ : L) : MvPolynomial (Fin 2) L :=
  MvPolynomial.X (1 : Fin 2) ^ 2 -
  MvPolynomial.X (1 : Fin 2) ^ 3 +
  MvPolynomial.C c₁ * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) ^ 2 -
  MvPolynomial.C c₂ * MvPolynomial.X (0 : Fin 2) ^ 2 * MvPolynomial.X (1 : Fin 2) ^ 2 +
  MvPolynomial.C c₃ * MvPolynomial.X (0 : Fin 2) ^ 3 * MvPolynomial.X (1 : Fin 2) -
  MvPolynomial.C c₄ * MvPolynomial.X (0 : Fin 2) ^ 4 * MvPolynomial.X (1 : Fin 2) -
  MvPolynomial.C c₆ * MvPolynomial.X (0 : Fin 2) ^ 6

lemma weierstrassPoly_int {c₁ c₂ c₃ c₄ c₆ : L}
    (hc₁ : HasValGe v c₁ 0) (hc₂ : HasValGe v c₂ 0) (hc₃ : HasValGe v c₃ 0)
    (hc₄ : HasValGe v c₄ 0) (hc₆ : HasValGe v c₆ 0) :
    ∀ d : Fin 2 →₀ ℕ, HasValGe v ((weierstrassPoly c₁ c₂ c₃ c₄ c₆).coeff d) 0 := by
  have hmul : ∀ (A B : MvPolynomial (Fin 2) L),
      (∀ d, HasValGe v (A.coeff d) 0) → (∀ d, HasValGe v (B.coeff d) 0) →
      ∀ d, HasValGe v ((A * B).coeff d) 0 := fun A B hA hB d => by
    rw [MvPolynomial.coeff_mul]; apply hasValGe_sum; intro x _
    have hm := CoupledAS.hasValGe_mul v (hA x.1) (hB x.2); rwa [add_zero] at hm
  have hpow : ∀ (A : MvPolynomial (Fin 2) L) (k : ℕ),
      (∀ d, HasValGe v (A.coeff d) 0) → ∀ d, HasValGe v ((A ^ k).coeff d) 0 := fun A k hA => by
    induction k with
    | zero => intro d; rw [pow_zero, MvPolynomial.coeff_one]; split_ifs; exact Or.inr (le_of_eq (addVal_one v).symm); exact Or.inl rfl
    | succ k ih => rw [pow_succ]; exact hmul _ _ ih hA
  have hX : ∀ idx : Fin 2, ∀ d, HasValGe v ((MvPolynomial.X idx : MvPolynomial (Fin 2) L).coeff d) 0 := fun idx d => by
    rw [MvPolynomial.coeff_X]; split_ifs; exact Or.inr (le_of_eq (addVal_one v).symm); exact Or.inl rfl
  have hC : ∀ c : L, HasValGe v c 0 → ∀ d, HasValGe v ((MvPolynomial.C c : MvPolynomial (Fin 2) L).coeff d) 0 := fun c hc d => by
    rw [MvPolynomial.coeff_C]; split_ifs; exact hc; exact Or.inl rfl
  have hadd : ∀ (A B : MvPolynomial (Fin 2) L), (∀ d, HasValGe v (A.coeff d) 0) → (∀ d, HasValGe v (B.coeff d) 0) →
      ∀ d, HasValGe v ((A + B).coeff d) 0 := fun A B hA hB d => by
    change HasValGe v (A.coeff d + B.coeff d) 0; exact CoupledAS.hasValGe_add v (hA d) (hB d)
  have hsub : ∀ (A B : MvPolynomial (Fin 2) L), (∀ d, HasValGe v (A.coeff d) 0) → (∀ d, HasValGe v (B.coeff d) 0) →
      ∀ d, HasValGe v ((A - B).coeff d) 0 := fun A B hA hB d => by
    change HasValGe v (A.coeff d - B.coeff d) 0; exact CoupledAS.hasValGe_sub v (hA d) (hB d)
  dsimp only [weierstrassPoly]
  exact hsub _ _ (hsub _ _ (hsub _ _ (hsub _ _
    (hadd _ _ (hadd _ _ (hpow _ 2 (hX 1)) (hmul _ _ (hmul _ _ (hC c₁ hc₁) (hX 0)) (hX 1)))
      (hmul _ _ (hC c₃ hc₃) (hX 1)))
    (hpow _ 3 (hX 0)))
    (hmul _ _ (hC c₂ hc₂) (hpow _ 2 (hX 0))))
    (hmul _ _ (hC c₄ hc₄) (hX 0)))
    (hC c₆ hc₆)

lemma weierstrassInfPoly_int {c₁ c₂ c₃ c₄ c₆ : L}
    (hc₁ : HasValGe v c₁ 0) (hc₂ : HasValGe v c₂ 0) (hc₃ : HasValGe v c₃ 0)
    (hc₄ : HasValGe v c₄ 0) (hc₆ : HasValGe v c₆ 0) :
    ∀ d : Fin 2 →₀ ℕ, HasValGe v ((weierstrassInfPoly c₁ c₂ c₃ c₄ c₆).coeff d) 0 := by
  have hmul : ∀ (A B : MvPolynomial (Fin 2) L),
      (∀ d, HasValGe v (A.coeff d) 0) → (∀ d, HasValGe v (B.coeff d) 0) →
      ∀ d, HasValGe v ((A * B).coeff d) 0 := fun A B hA hB d => by
    rw [MvPolynomial.coeff_mul]; apply hasValGe_sum; intro x _
    have hm := CoupledAS.hasValGe_mul v (hA x.1) (hB x.2); rwa [add_zero] at hm
  have hpow : ∀ (A : MvPolynomial (Fin 2) L) (k : ℕ),
      (∀ d, HasValGe v (A.coeff d) 0) → ∀ d, HasValGe v ((A ^ k).coeff d) 0 := fun A k hA => by
    induction k with
    | zero => intro d; rw [pow_zero, MvPolynomial.coeff_one]; split_ifs; exact Or.inr (le_of_eq (addVal_one v).symm); exact Or.inl rfl
    | succ k ih => rw [pow_succ]; exact hmul _ _ ih hA
  have hX : ∀ idx : Fin 2, ∀ d, HasValGe v ((MvPolynomial.X idx : MvPolynomial (Fin 2) L).coeff d) 0 := fun idx d => by
    rw [MvPolynomial.coeff_X]; split_ifs; exact Or.inr (le_of_eq (addVal_one v).symm); exact Or.inl rfl
  have hC : ∀ c : L, HasValGe v c 0 → ∀ d, HasValGe v ((MvPolynomial.C c : MvPolynomial (Fin 2) L).coeff d) 0 := fun c hc d => by
    rw [MvPolynomial.coeff_C]; split_ifs; exact hc; exact Or.inl rfl
  have hadd : ∀ (A B : MvPolynomial (Fin 2) L), (∀ d, HasValGe v (A.coeff d) 0) → (∀ d, HasValGe v (B.coeff d) 0) →
      ∀ d, HasValGe v ((A + B).coeff d) 0 := fun A B hA hB d => by
    change HasValGe v (A.coeff d + B.coeff d) 0; exact CoupledAS.hasValGe_add v (hA d) (hB d)
  have hsub : ∀ (A B : MvPolynomial (Fin 2) L), (∀ d, HasValGe v (A.coeff d) 0) → (∀ d, HasValGe v (B.coeff d) 0) →
      ∀ d, HasValGe v ((A - B).coeff d) 0 := fun A B hA hB d => by
    change HasValGe v (A.coeff d - B.coeff d) 0; exact CoupledAS.hasValGe_sub v (hA d) (hB d)
  dsimp only [weierstrassInfPoly]
  exact hsub _ _ (hsub _ _ (hadd _ _ (hsub _ _ (hadd _ _
    (hsub _ _ (hpow _ 2 (hX 1)) (hpow _ 3 (hX 1)))
    (hmul _ _ (hmul _ _ (hC c₁ hc₁) (hX 0)) (hpow _ 2 (hX 1))))
    (hmul _ _ (hmul _ _ (hC c₂ hc₂) (hpow _ 2 (hX 0))) (hpow _ 2 (hX 1))))
    (hmul _ _ (hmul _ _ (hC c₃ hc₃) (hpow _ 3 (hX 0))) (hX 1)))
    (hmul _ _ (hmul _ _ (hC c₄ hc₄) (hpow _ 4 (hX 0))) (hX 1)))
    (hmul _ _ (hC c₆ hc₆) (hpow _ 6 (hX 0)))

/-- Inverse of `S = X 0` inside `Localization.Away (X 0 * weierstrassInfPoly c₁ c₂ c₃ c₄ c₆)`. -/
noncomputable def weierstrassSInv (c₁ c₂ c₃ c₄ c₆ : L) :
    Localization.Away (MvPolynomial.X (0 : Fin 2) * weierstrassInfPoly c₁ c₂ c₃ c₄ c₆) :=
  let hSH := IsLocalization.Away.algebraMap_isUnit
    (R := MvPolynomial (Fin 2) L)
    (S := Localization.Away (MvPolynomial.X (0 : Fin 2) * weierstrassInfPoly c₁ c₂ c₃ c₄ c₆))
    (MvPolynomial.X (0 : Fin 2) * weierstrassInfPoly c₁ c₂ c₃ c₄ c₆)
  ↑((isUnit_of_mul_isUnit_left (by rwa [map_mul] at hSH)).unit⁻¹)

lemma weierstrassSInv_mul (c₁ c₂ c₃ c₄ c₆ : L) :
    algebraMap (MvPolynomial (Fin 2) L)
      (Localization.Away (MvPolynomial.X (0 : Fin 2) * weierstrassInfPoly c₁ c₂ c₃ c₄ c₆))
      (MvPolynomial.X (0 : Fin 2)) * weierstrassSInv c₁ c₂ c₃ c₄ c₆ = 1 := by
  dsimp only [weierstrassSInv]
  let hSH := IsLocalization.Away.algebraMap_isUnit
    (R := MvPolynomial (Fin 2) L)
    (S := Localization.Away (MvPolynomial.X (0 : Fin 2) * weierstrassInfPoly c₁ c₂ c₃ c₄ c₆))
    (MvPolynomial.X (0 : Fin 2) * weierstrassInfPoly c₁ c₂ c₃ c₄ c₆)
  exact (isUnit_of_mul_isUnit_left (by rwa [map_mul] at hSH)).mul_val_inv

/-- Birational infinity pullback `Localization.Away (weierstrassPoly c₁..c₆) →+* Localization.Away (S * weierstrassInfPoly c₁..c₆)`
sending `(X, Y) ↦ (S⁻² U, S⁻³ U)`. -/
noncomputable def mvPolyLocPullbackWeierstrassInf (c₁ c₂ c₃ c₄ c₆ : L) :
    Localization.Away (weierstrassPoly c₁ c₂ c₃ c₄ c₆) →+*
      Localization.Away (MvPolynomial.X (0 : Fin 2) * weierstrassInfPoly c₁ c₂ c₃ c₄ c₆) := by
  let G := weierstrassPoly c₁ c₂ c₃ c₄ c₆
  let H := weierstrassInfPoly c₁ c₂ c₃ c₄ c₆
  let S : MvPolynomial (Fin 2) L := MvPolynomial.X (0 : Fin 2)
  let U : MvPolynomial (Fin 2) L := MvPolynomial.X (1 : Fin 2)
  let Rloc := Localization.Away (S * H)
  let ι : MvPolynomial (Fin 2) L →+* Rloc := algebraMap (MvPolynomial (Fin 2) L) Rloc
  have hSH_unit : IsUnit (ι (S * H)) := IsLocalization.Away.algebraMap_isUnit (S * H)
  have hH_unit : IsUnit (ι H) := isUnit_of_mul_isUnit_right (by rwa [map_mul] at hSH_unit)
  let sInv : Rloc := weierstrassSInv c₁ c₂ c₃ c₄ c₆
  have hs_cancel : ι S * sInv = 1 := weierstrassSInv_mul c₁ c₂ c₃ c₄ c₆
  have hsInv_unit : IsUnit sInv := isUnit_iff_exists_inv.mpr ⟨ι S, by rw [mul_comm, hs_cancel]⟩
  let φ : MvPolynomial (Fin 2) L →+* Rloc :=
    MvPolynomial.eval₂Hom (ι.comp MvPolynomial.C) ![sInv ^ 2 * ι U, sInv ^ 3 * ι U]
  have hφG : φ G = sInv ^ 6 * ι H := by
    dsimp only [G, H, weierstrassPoly, weierstrassInfPoly, φ]
    simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
      RingHom.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hs1 : sInv ^ 5 = sInv ^ 6 * ι S := by
      calc sInv ^ 5 = sInv ^ 5 * (ι S * sInv) := by rw [hs_cancel, mul_one]
        _ = sInv ^ 6 * ι S := by ring
    have hs2 : sInv ^ 4 = sInv ^ 6 * ι S ^ 2 := by
      calc sInv ^ 4 = sInv ^ 4 * (ι S * sInv) ^ 2 := by rw [hs_cancel, one_pow, mul_one]
        _ = sInv ^ 6 * ι S ^ 2 := by ring
    have hs3 : sInv ^ 3 = sInv ^ 6 * ι S ^ 3 := by
      calc sInv ^ 3 = sInv ^ 3 * (ι S * sInv) ^ 3 := by rw [hs_cancel, one_pow, mul_one]
        _ = sInv ^ 6 * ι S ^ 3 := by ring
    have hs4 : sInv ^ 2 = sInv ^ 6 * ι S ^ 4 := by
      calc sInv ^ 2 = sInv ^ 2 * (ι S * sInv) ^ 4 := by rw [hs_cancel, one_pow, mul_one]
        _ = sInv ^ 6 * ι S ^ 4 := by ring
    have hs6 : (1 : Rloc) = sInv ^ 6 * ι S ^ 6 := by
      calc (1 : Rloc) = (ι S * sInv) ^ 6 := by rw [hs_cancel, one_pow]
        _ = sInv ^ 6 * ι S ^ 6 := by ring
    calc (sInv ^ 3 * ι U) ^ 2 + ι (MvPolynomial.C c₁) * (sInv ^ 2 * ι U) * (sInv ^ 3 * ι U) +
          ι (MvPolynomial.C c₃) * (sInv ^ 3 * ι U) - (sInv ^ 2 * ι U) ^ 3 -
          ι (MvPolynomial.C c₂) * (sInv ^ 2 * ι U) ^ 2 - ι (MvPolynomial.C c₄) * (sInv ^ 2 * ι U) -
          ι (MvPolynomial.C c₆)
        = sInv ^ 6 * ι U ^ 2 + ι (MvPolynomial.C c₁) * sInv ^ 5 * ι U ^ 2 +
          ι (MvPolynomial.C c₃) * sInv ^ 3 * ι U - sInv ^ 6 * ι U ^ 3 -
          ι (MvPolynomial.C c₂) * sInv ^ 4 * ι U ^ 2 - ι (MvPolynomial.C c₄) * sInv ^ 2 * ι U -
          ι (MvPolynomial.C c₆) * 1 := by ring
      _ = sInv ^ 6 * (ι U ^ 2 - ι U ^ 3 + ι (MvPolynomial.C c₁) * ι S * ι U ^ 2 -
          ι (MvPolynomial.C c₂) * ι S ^ 2 * ι U ^ 2 + ι (MvPolynomial.C c₃) * ι S ^ 3 * ι U -
          ι (MvPolynomial.C c₄) * ι S ^ 4 * ι U - ι (MvPolynomial.C c₆) * ι S ^ 6) := by
          rw [hs1, hs2, hs3, hs4, hs6]; ring
  have hφG_unit : IsUnit (φ G) := by
    rw [hφG]; exact IsUnit.mul (hsInv_unit.pow 6) hH_unit
  exact IsLocalization.Away.lift G hφG_unit

lemma mvPolyLocEvalHom_pullbackWeierstrassInf (c₁ c₂ c₃ c₄ c₆ : L)
    (s u : L) (hSH : MvPolynomial.eval ![s, u] (MvPolynomial.X (0 : Fin 2) * weierstrassInfPoly c₁ c₂ c₃ c₄ c₆) ≠ 0)
    (hG : MvPolynomial.eval ![s⁻¹ ^ 2 * u, s⁻¹ ^ 3 * u] (weierstrassPoly c₁ c₂ c₃ c₄ c₆) ≠ 0)
    (z : Localization.Away (weierstrassPoly c₁ c₂ c₃ c₄ c₆)) :
    mvPolyLocEvalHom ![s, u] hSH (mvPolyLocPullbackWeierstrassInf c₁ c₂ c₃ c₄ c₆ z) =
      mvPolyLocEvalHom ![s⁻¹ ^ 2 * u, s⁻¹ ^ 3 * u] hG z := by
  have hs_ne : s ≠ 0 := by rw [map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero] at hSH; exact left_ne_zero_of_mul hSH
  suffices hcomp : (mvPolyLocEvalHom ![s, u] hSH).comp (mvPolyLocPullbackWeierstrassInf c₁ c₂ c₃ c₄ c₆) =
      mvPolyLocEvalHom ![s⁻¹ ^ 2 * u, s⁻¹ ^ 3 * u] hG by
    exact RingHom.congr_fun hcomp z
  apply IsLocalization.ringHom_ext (Submonoid.powers (weierstrassPoly c₁ c₂ c₃ c₄ c₆))
  apply RingHom.ext; intro f
  have hsInv_ev : mvPolyLocEvalHom ![s, u] hSH (weierstrassSInv c₁ c₂ c₃ c₄ c₆) = s⁻¹ := by
    have h1 := congrArg (mvPolyLocEvalHom ![s, u] hSH) (weierstrassSInv_mul c₁ c₂ c₃ c₄ c₆)
    rw [map_mul, map_one] at h1
    have hX0 : mvPolyLocEvalHom ![s, u] hSH
        (algebraMap (MvPolynomial (Fin 2) L) _ (MvPolynomial.X (0 : Fin 2))) = s := by
      simp [mvPolyLocEvalHom, IsLocalization.Away.lift_eq]
    rw [hX0] at h1
    exact mul_left_cancel₀ hs_ne (by rw [h1, mul_inv_cancel₀ hs_ne])
  simp only [RingHom.comp_apply]
  have hlhs : mvPolyLocPullbackWeierstrassInf c₁ c₂ c₃ c₄ c₆
      (algebraMap (MvPolynomial (Fin 2) L) _ f) =
      MvPolynomial.eval₂Hom
        ((algebraMap (MvPolynomial (Fin 2) L)
          (Localization.Away (MvPolynomial.X (0 : Fin 2) * weierstrassInfPoly c₁ c₂ c₃ c₄ c₆))).comp MvPolynomial.C)
        ![weierstrassSInv c₁ c₂ c₃ c₄ c₆ ^ 2 *
            algebraMap (MvPolynomial (Fin 2) L)
              (Localization.Away (MvPolynomial.X (0 : Fin 2) * weierstrassInfPoly c₁ c₂ c₃ c₄ c₆))
              (MvPolynomial.X (1 : Fin 2)),
          weierstrassSInv c₁ c₂ c₃ c₄ c₆ ^ 3 *
            algebraMap (MvPolynomial (Fin 2) L)
              (Localization.Away (MvPolynomial.X (0 : Fin 2) * weierstrassInfPoly c₁ c₂ c₃ c₄ c₆))
              (MvPolynomial.X (1 : Fin 2))] f := by
    simp [mvPolyLocPullbackWeierstrassInf, IsLocalization.Away.lift_eq]
  rw [hlhs]
  have hrhs : mvPolyLocEvalHom ![s⁻¹ ^ 2 * u, s⁻¹ ^ 3 * u] hG (algebraMap (MvPolynomial (Fin 2) L) _ f) =
      MvPolynomial.eval ![s⁻¹ ^ 2 * u, s⁻¹ ^ 3 * u] f := by
    simp [mvPolyLocEvalHom, IsLocalization.Away.lift_eq]
  rw [hrhs]
  clear hlhs hrhs
  have hX1 : mvPolyLocEvalHom ![s, u] hSH
      (algebraMap (MvPolynomial (Fin 2) L) _ (MvPolynomial.X (1 : Fin 2))) = u := by
    simp [mvPolyLocEvalHom, IsLocalization.Away.lift_eq]
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.eval_C]
    simp [mvPolyLocEvalHom, IsLocalization.Away.lift_eq]
  | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  | mul_X p₁ j h₁ =>
    rw [map_mul, map_mul, map_mul, h₁, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X]; congr 1
    fin_cases j
    · change mvPolyLocEvalHom ![s, u] hSH
          (weierstrassSInv c₁ c₂ c₃ c₄ c₆ ^ 2 *
            algebraMap (MvPolynomial (Fin 2) L) _ (MvPolynomial.X (1 : Fin 2))) =
        s⁻¹ ^ 2 * u
      rw [map_mul, map_pow, hsInv_ev, hX1]
    · change mvPolyLocEvalHom ![s, u] hSH
          (weierstrassSInv c₁ c₂ c₃ c₄ c₆ ^ 3 *
            algebraMap (MvPolynomial (Fin 2) L) _ (MvPolynomial.X (1 : Fin 2))) =
        s⁻¹ ^ 3 * u
      rw [map_mul, map_pow, hsInv_ev, hX1]

/-- **THEOREM 4F (UNIVERSAL GENERAL WEIERSTRASS CUBIC EXTERIOR $W_n$ THEOREM, ALL `n ≥ 1`, ALL `p ≥ 2`!):**
For **EVERY** integral 5-coefficient Weierstrass cubic
`G(X, Y) = Y² + c₁ X Y + c₃ Y - X³ - c₂ X² - c₄ X - c₆` (`c₁, c₂, c₃, c₄, c₆ ∈ 𝒪_L`)
and **EVERY** rational Witt tuple `W : Fin m → Wn p n (Localization.Away G)`:
under `PerfectRing L p`, `IsHenselianVal v`, `hHensel`, `hNontriv`, `hFinResidue`, the joint $W_n$-image
of `W` on the ENTIRE exterior `{(x, y) ∈ L² | ¬ HasValGe v x 0 ∨ ¬ HasValGe v y 0, G(x, y) ≠ 0}` is a
**FINITE UNION OF AFFINE `ℤ/p^nℤ`-COSETS**! -/
theorem rat2_weierstrass_exterior_finite_union_cosets_Wn [PerfectRing L p]
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n m : ℕ} (hn : 1 ≤ n)
    {c₁ c₂ c₃ c₄ c₆ : L}
    (hc₁ : HasValGe v c₁ 0) (hc₂ : HasValGe v c₂ 0) (hc₃ : HasValGe v c₃ 0)
    (hc₄ : HasValGe v c₄ 0) (hc₆ : HasValGe v c₆ 0)
    (W : Fin m → Wn p n (Localization.Away (weierstrassPoly c₁ c₂ c₃ c₄ c₆))) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (_ : ¬ HasValGe v x 0 ∨ ¬ HasValGe v y 0)
        (hG : MvPolynomial.eval ![x, y] (weierstrassPoly c₁ c₂ c₃ c₄ c₆) ≠ 0),
        ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  classical
  have hFinRes := hFinResidue_imp_hFinRes v p hHensel hFinResidue
  obtain ⟨R, hR_int, hR_cov⟩ := hFinResidue
  let G := weierstrassPoly c₁ c₂ c₃ c₄ c₆
  let H := weierstrassInfPoly c₁ c₂ c₃ c₄ c₆
  have hH_int : ∀ d, HasValGe v (H.coeff d) 0 := weierstrassInfPoly_int v hc₁ hc₂ hc₃ hc₄ hc₆
  have hev_G : ∀ x y : L, MvPolynomial.eval ![x, y] G =
      y ^ 2 + c₁ * x * y + c₃ * y - x ^ 3 - c₂ * x ^ 2 - c₄ * x - c₆ := fun x y => by
    dsimp only [G, weierstrassPoly]; simp
  have hev_H : ∀ s u : L, MvPolynomial.eval ![s, u] H =
      u ^ 2 - u ^ 3 + c₁ * s * u ^ 2 - c₂ * s ^ 2 * u ^ 2 + c₃ * s ^ 3 * u - c₄ * s ^ 4 * u - c₆ * s ^ 6 := fun s u => by
    dsimp only [H, weierstrassInfPoly]; simp
  have hGH_rel : ∀ s u : L, s ≠ 0 → MvPolynomial.eval ![s⁻¹ ^ 2 * u, s⁻¹ ^ 3 * u] G = s⁻¹ ^ 6 * MvPolynomial.eval ![s, u] H :=
    fun s u hs => by rw [hev_G, hev_H]; field_simp [hs]; ring
  have h0_eq1 : (0 : Fin 1 → ℤ) = ![0] := by funext j; rw [Subsingleton.elim j 0]; rfl
  have h0_eq2 : (0 : Fin 2 → ℤ) = ![0, 0] := by funext j; fin_cases j <;> rfl
  have hdot1 : ∀ (a : ℤ) (q : Fin 1 → L), mvLaurentDotR ![a] (fun s => addVal v (q s)) = (a : ℝ) * addVal v (q 0) :=
    fun a q => by unfold mvLaurentDotR; simp
  have hdot2 : ∀ (a b : ℤ) (q : Fin 2 → L),
      mvLaurentDotR ![a, b] (fun s => addVal v (q s)) = (a : ℝ) * addVal v (q 0) + (b : ℝ) * addVal v (q 1) :=
    fun a b q => by unfold mvLaurentDotR; rw [Fin.sum_univ_two]; simp
  -- 1. Axis `x = 0, v(y) < 0`: `Y² + c₃ Y - c₆` dominated by `Y²`!
  let D_neg1 : Set (Fin 1 → L) := {q | q 0 ≠ 0 ∧ addVal v (q 0) < 0}
  have hD_neg1_inv : ∀ q₀ ∈ D_neg1, ∀ q : Fin 1 → L,
      (∀ j : Fin 1, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D_neg1 := fun q₀ hq₀ q hb => by
    have hrew : q 0 = q₀ 0 + (q 0 - q₀ 0) := by ring
    have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hq₀.1 (hb 0)
    rw [← hrew] at hne hval; exact ⟨hne, by rw [hval]; exact hq₀.2⟩
  let ψ_x0 : Fin 2 → MvLaurent 1 L := ![0, AddMonoidAlgebra.single ![1] 1]
  have haeval_x0 : MvPolynomial.aeval ψ_x0 G =
      AddMonoidAlgebra.single ![2] 1 + ∑ s ∈ (Finset.univ : Finset (Fin 2)),
        AddMonoidAlgebra.single (![![1], ![0]] s) (![c₃, -c₆] s) := by
    rw [Fin.sum_univ_two]; dsimp only [G, weierstrassPoly, ψ_x0]
    simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, zero_pow (by norm_num : 3 ≠ 0),
      zero_pow (by norm_num : 2 ≠ 0), add_zero, sub_zero]
    change AddMonoidAlgebra.single ![1] 1 ^ 2 + AddMonoidAlgebra.single 0 c₃ * AddMonoidAlgebra.single ![1] 1 -
      AddMonoidAlgebra.single 0 c₆ = _
    rw [pow_two, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, zero_add, one_mul, mul_one,
      sub_eq_add_neg, mvLaurent_single_neg, h0_eq1, add_assoc]
    congr 1; congr 1; funext j; rw [Subsingleton.elim j 0]; simp
  have hasValGt_of_ge_lt : ∀ {x : L} {a b : ℝ}, HasValGe v x a → b < a → HasValGt v x b :=
    fun hx hlt => hx.elim Or.inl fun h => Or.inr (lt_of_lt_of_le hlt h)
  have hch_x0 := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ_x0 (MvPolynomial.aeval ψ_x0 G) 1 1
    (by rw [mul_one, pow_one]) D_neg1 (fun q h j => by rw [Subsingleton.elim j 0]; exact h.1) hD_neg1_inv
    (by
      rw [haeval_x0]
      refine isTermwiseMonomialDom_single_add_sum v Finset.univ 1 one_ne_zero ![2] ![c₃, -c₆] ![![1], ![0]] D_neg1 fun q hq s _ => ?_
      fin_cases s
      · dsimp only [Fin.zero_eta, Matrix.cons_val_zero]
        rw [hdot1, hdot1, addVal_one]; exact hasValGt_of_ge_lt hc₃ (by push_cast; linarith [hq.2])
      · dsimp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [hdot1, hdot1, addVal_one]; exact hasValGt_of_ge_lt (CoupledAS.hasValGe_neg v hc₆) (by push_cast; linarith [hq.2])) W
  -- 2. Axis `y = 0, v(x) < 0`: `-X³ - c₂ X² - c₄ X - c₆` dominated by `-X³`!
  let ψ_y0 : Fin 2 → MvLaurent 1 L := ![AddMonoidAlgebra.single ![1] 1, 0]
  have haeval_y0 : MvPolynomial.aeval ψ_y0 G =
      AddMonoidAlgebra.single ![3] (-1) + ∑ s ∈ (Finset.univ : Finset (Fin 3)),
        AddMonoidAlgebra.single (![![2], ![1], ![0]] s) (![-c₂, -c₄, -c₆] s) := by
    rw [Fin.sum_univ_three]; dsimp only [G, weierstrassPoly, ψ_y0]
    simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, zero_sub]
    change -(AddMonoidAlgebra.single ![1] 1 ^ 3) - AddMonoidAlgebra.single 0 c₂ * AddMonoidAlgebra.single ![1] 1 ^ 2 -
      AddMonoidAlgebra.single 0 c₄ * AddMonoidAlgebra.single ![1] 1 - AddMonoidAlgebra.single 0 c₆ = _
    rw [pow_succ _ 2, pow_two, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
    simp only [zero_add, mul_one, sub_eq_add_neg, mvLaurent_single_neg]
    rw [h0_eq1]
    have h2 : (![1] : Fin 1 → ℤ) + ![1] = ![2] := by funext j; rw [Subsingleton.elim j 0]; simp
    have h3 : (![2] : Fin 1 → ℤ) + ![1] = ![3] := by funext j; rw [Subsingleton.elim j 0]; simp
    rw [h2, h3]; abel
  have hch_y0 := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ_y0 (MvPolynomial.aeval ψ_y0 G) 1 1
    (by rw [mul_one, pow_one]) D_neg1 (fun q h j => by rw [Subsingleton.elim j 0]; exact h.1) hD_neg1_inv
    (by
      rw [haeval_y0]
      refine isTermwiseMonomialDom_single_add_sum v Finset.univ (-1) (neg_ne_zero.mpr one_ne_zero) ![3]
        ![-c₂, -c₄, -c₆] ![![2], ![1], ![0]] D_neg1 fun q hq s _ => ?_
      fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      · rw [hdot1, hdot1, CoupledAS.addVal_neg, addVal_one]; exact hasValGt_of_ge_lt (CoupledAS.hasValGe_neg v hc₂) (by push_cast; linarith [hq.2])
      · rw [hdot1, hdot1, CoupledAS.addVal_neg, addVal_one]; exact hasValGt_of_ge_lt (CoupledAS.hasValGe_neg v hc₄) (by push_cast; linarith [hq.2])
      · rw [hdot1, hdot1, CoupledAS.addVal_neg, addVal_one]; exact hasValGt_of_ge_lt (CoupledAS.hasValGe_neg v hc₆) (by push_cast; linarith [hq.2])) W
  -- 3 & 4: `x ≠ 0 ∧ y ≠ 0`, `2 v(y) < 3 v(x)` (with `v(y) < 0`) and `3 v(x) < 2 v(y)` (with `v(x) < 0`)!
  let ψ_id : Fin 2 → MvLaurent 2 L := ![AddMonoidAlgebra.single ![1, 0] 1, AddMonoidAlgebra.single ![0, 1] 1]
  have haeval_id_y2 : MvPolynomial.aeval ψ_id G =
      AddMonoidAlgebra.single ![0, 2] 1 + ∑ s ∈ (Finset.univ : Finset (Fin 6)),
        AddMonoidAlgebra.single (![![1, 1], ![0, 1], ![3, 0], ![2, 0], ![1, 0], ![0, 0]] s)
          (![c₁, c₃, -1, -c₂, -c₄, -c₆] s) := by
    rw [Fin.sum_univ_six]; dsimp only [G, weierstrassPoly, ψ_id]
    simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons]
    change AddMonoidAlgebra.single ![0, 1] 1 ^ 2 +
      AddMonoidAlgebra.single 0 c₁ * AddMonoidAlgebra.single ![1, 0] 1 * AddMonoidAlgebra.single ![0, 1] 1 +
      AddMonoidAlgebra.single 0 c₃ * AddMonoidAlgebra.single ![0, 1] 1 -
      AddMonoidAlgebra.single ![1, 0] 1 ^ 3 -
      AddMonoidAlgebra.single 0 c₂ * AddMonoidAlgebra.single ![1, 0] 1 ^ 2 -
      AddMonoidAlgebra.single 0 c₄ * AddMonoidAlgebra.single ![1, 0] 1 -
      AddMonoidAlgebra.single 0 c₆ = _
    rw [pow_succ (AddMonoidAlgebra.single ![1, 0] (1 : L)) 2, pow_two, pow_two,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
    simp only [zero_add, mul_one, sub_eq_add_neg, mvLaurent_single_neg]
    rw [h0_eq2]
    have e1 : (![0, 1] : Fin 2 → ℤ) + ![0, 1] = ![0, 2] := by funext j; fin_cases j <;> simp
    have e2 : (![1, 0] : Fin 2 → ℤ) + ![0, 1] = ![1, 1] := by funext j; fin_cases j <;> simp
    have e3 : (![1, 0] : Fin 2 → ℤ) + ![1, 0] = ![2, 0] := by funext j; fin_cases j <;> simp
    have e4 : (![2, 0] : Fin 2 → ℤ) + ![1, 0] = ![3, 0] := by funext j; fin_cases j <;> simp
    rw [e1, e2, e3, e4]; abel
  let D_ylt : Set (Fin 2 → L) := {q | q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ addVal v (q 1) < 0 ∧ 2 * addVal v (q 1) < 3 * addVal v (q 0)}
  have hch_ylt := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ_id (MvPolynomial.aeval ψ_id G) 1 1
    (by rw [mul_one, pow_one]) D_ylt (fun q h j => by fin_cases j <;> [exact h.1; exact h.2.1])
    (fun q₀ hq₀ q hb => by
      have hi : ∀ j : Fin 2, q j ≠ 0 ∧ addVal v (q j) = addVal v (q₀ j) := fun j => by
        have hrew : q j = q₀ j + (q j - q₀ j) := by ring
        rw [hrew]; exact addVal_add_eq_of_hasValGt v (by fin_cases j <;> [exact hq₀.1; exact hq₀.2.1]) (hb j)
      exact ⟨(hi 0).1, (hi 1).1, by rw [(hi 1).2]; exact hq₀.2.2.1, by rw [(hi 0).2, (hi 1).2]; exact hq₀.2.2.2⟩)
    (by
      rw [haeval_id_y2]
      refine isTermwiseMonomialDom_single_add_sum v Finset.univ 1 one_ne_zero ![0, 2]
        ![c₁, c₃, -1, -c₂, -c₄, -c₆] ![![1, 1], ![0, 1], ![3, 0], ![2, 0], ![1, 0], ![0, 0]] D_ylt fun q hq s _ => ?_
      fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
        Matrix.head_cons, Matrix.tail_cons]
      · rw [hdot2, hdot2, addVal_one]; exact hasValGt_of_ge_lt hc₁ (by push_cast; linarith [hq.2.2.1, hq.2.2.2])
      · rw [hdot2, hdot2, addVal_one]; exact hasValGt_of_ge_lt hc₃ (by push_cast; linarith [hq.2.2.1])
      · rw [hdot2, hdot2, addVal_one]; right; rw [CoupledAS.addVal_neg, addVal_one]; push_cast; linarith [hq.2.2.2]
      · rw [hdot2, hdot2, addVal_one]; exact hasValGt_of_ge_lt (CoupledAS.hasValGe_neg v hc₂) (by push_cast; linarith [hq.2.2.1, hq.2.2.2])
      · rw [hdot2, hdot2, addVal_one]; exact hasValGt_of_ge_lt (CoupledAS.hasValGe_neg v hc₄) (by push_cast; linarith [hq.2.2.1, hq.2.2.2])
      · rw [hdot2, hdot2, addVal_one]; exact hasValGt_of_ge_lt (CoupledAS.hasValGe_neg v hc₆) (by push_cast; linarith [hq.2.2.1])) W
  let D_xlt : Set (Fin 2 → L) := {q | q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ addVal v (q 0) < 0 ∧ 3 * addVal v (q 0) < 2 * addVal v (q 1)}
  have hch_xlt := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ_id (MvPolynomial.aeval ψ_id G) 1 1
    (by rw [mul_one, pow_one]) D_xlt (fun q h j => by fin_cases j <;> [exact h.1; exact h.2.1])
    (fun q₀ hq₀ q hb => by
      have hi : ∀ j : Fin 2, q j ≠ 0 ∧ addVal v (q j) = addVal v (q₀ j) := fun j => by
        have hrew : q j = q₀ j + (q j - q₀ j) := by ring
        rw [hrew]; exact addVal_add_eq_of_hasValGt v (by fin_cases j <;> [exact hq₀.1; exact hq₀.2.1]) (hb j)
      exact ⟨(hi 0).1, (hi 1).1, by rw [(hi 0).2]; exact hq₀.2.2.1, by rw [(hi 0).2, (hi 1).2]; exact hq₀.2.2.2⟩)
    (by
      have haeval_id_x3 : MvPolynomial.aeval ψ_id G =
          AddMonoidAlgebra.single ![3, 0] (-1) + ∑ s ∈ (Finset.univ : Finset (Fin 6)),
            AddMonoidAlgebra.single (![![0, 2], ![1, 1], ![0, 1], ![2, 0], ![1, 0], ![0, 0]] s)
              (![1, c₁, c₃, -c₂, -c₄, -c₆] s) := by
        rw [haeval_id_y2, Fin.sum_univ_six, Fin.sum_univ_six]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
          Matrix.head_cons, Matrix.tail_cons]
        abel
      rw [haeval_id_x3]
      refine isTermwiseMonomialDom_single_add_sum v Finset.univ (-1) (neg_ne_zero.mpr one_ne_zero) ![3, 0]
        ![1, c₁, c₃, -c₂, -c₄, -c₆] ![![0, 2], ![1, 1], ![0, 1], ![2, 0], ![1, 0], ![0, 0]] D_xlt fun q hq s _ => ?_
      fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
        Matrix.head_cons, Matrix.tail_cons]
      · rw [hdot2, hdot2, CoupledAS.addVal_neg, addVal_one]; right; rw [addVal_one]; push_cast; linarith [hq.2.2.2]
      · rw [hdot2, hdot2, CoupledAS.addVal_neg, addVal_one]; exact hasValGt_of_ge_lt hc₁ (by push_cast; linarith [hq.2.2.1, hq.2.2.2])
      · rw [hdot2, hdot2, CoupledAS.addVal_neg, addVal_one]; exact hasValGt_of_ge_lt hc₃ (by push_cast; linarith [hq.2.2.1, hq.2.2.2])
      · rw [hdot2, hdot2, CoupledAS.addVal_neg, addVal_one]; exact hasValGt_of_ge_lt (CoupledAS.hasValGe_neg v hc₂) (by push_cast; linarith [hq.2.2.1])
      · rw [hdot2, hdot2, CoupledAS.addVal_neg, addVal_one]; exact hasValGt_of_ge_lt (CoupledAS.hasValGe_neg v hc₄) (by push_cast; linarith [hq.2.2.1])
      · rw [hdot2, hdot2, CoupledAS.addVal_neg, addVal_one]; exact hasValGt_of_ge_lt (CoupledAS.hasValGe_neg v hc₆) (by push_cast; linarith [hq.2.2.1])) W
  -- 5. Tropical ray `2 v(y) = 3 v(x) < 0` via `mvPolyLocPullbackWeierstrassInf` (`s ∈ 𝔪_L \ {0}, u ∈ 𝒪_Lˣ`)!
  let W_inf : Fin m → Wn p n (Localization.Away (MvPolynomial.X (0 : Fin 2) * H)) := fun i =>
    wnMap p n (mvPolyLocPullbackWeierstrassInf c₁ c₂ c₃ c₄ c₆) (W i)
  -- 5a: Near `u = 1`: `u = 1 + w` (`w ∈ 𝔪_L`), `H₁(0, 0) = 0`, `∂_w H₁(0, 0) = -1 ∈ 𝒪_Lˣ` (ALL `p ≥ 2`!)
  have h5a : IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (s w : L) (_ : s ≠ 0) (_ : HasValGt v s 0) (_ : HasValGt v w 0)
        (hSH : MvPolynomial.eval ![s, 1 + w] (MvPolynomial.X (0 : Fin 2) * H) ≠ 0),
        ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W_inf i) hSH) (ξ i) := by
    let ψ_1 : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.X (0 : Fin 2), MvPolynomial.C 1 + MvPolynomial.X (1 : Fin 2)]
    let H₁ : MvPolynomial (Fin 2) L := MvPolynomial.bind₁ ψ_1 H
    have hH₁_int : ∀ d, HasValGe v (H₁.coeff d) 0 := by
      have hψ_eq : ψ_1 = ![MvPolynomial.C 0 + MvPolynomial.X (0 : Fin 2), MvPolynomial.C 1 + MvPolynomial.X (1 : Fin 2)] := by
        funext j; fin_cases j <;> simp [ψ_1]
      dsimp only [H₁]; rw [hψ_eq]
      exact mvPoly2_shift_int v H hH_int (Or.inl rfl) (Or.inr (le_of_eq (addVal_one v).symm))
    have hH₁_ev : ∀ s w : L, MvPolynomial.eval ![s, w] H₁ = MvPolynomial.eval ![s, 1 + w] H := fun s w => by
      dsimp only [H₁]; change MvPolynomial.eval₂Hom (RingHom.id L) ![s, w] (MvPolynomial.bind₁ ψ_1 H) = _
      rw [MvPolynomial.eval₂Hom_bind₁]
      have hfn : (fun j : Fin 2 => MvPolynomial.eval₂Hom (RingHom.id L) ![s, w] (ψ_1 j)) = ![s, 1 + w] := by
        funext j; fin_cases j <;> simp [ψ_1]
      rw [hfn]; rfl
    have hH₁_0 : HasValGt v (MvPolynomial.eval 0 H₁) 0 := by
      have h0 : (0 : Fin 2 → L) = ![0, 0] := by funext j; fin_cases j <;> rfl
      rw [h0, hH₁_ev, hev_H]; left; ring
    have hH₁_deriv : H₁.coeff (Finsupp.single 1 1) = -1 := by
      have hX0_div : ∀ (P : MvPolynomial (Fin 2) L), (MvPolynomial.X (0 : Fin 2) * P).coeff (Finsupp.single 1 1) = 0 := fun P => by
        induction P using MvPolynomial.induction_on' with
        | add p₁ p₂ h₁ h₂ => rw [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂, add_zero]
        | monomial d a =>
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial]
          have hne : Finsupp.single (0 : Fin 2) 1 + d ≠ Finsupp.single (1 : Fin 2) 1 := fun h => by
            have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at h0
          simp [hne]
      have h1w : H₁ = (1 + MvPolynomial.X (1 : Fin 2)) ^ 2 - (1 + MvPolynomial.X (1 : Fin 2)) ^ 3 +
          MvPolynomial.X (0 : Fin 2) * (MvPolynomial.C c₁ * (1 + MvPolynomial.X 1) ^ 2 -
            MvPolynomial.C c₂ * MvPolynomial.X 0 * (1 + MvPolynomial.X 1) ^ 2 +
            MvPolynomial.C c₃ * MvPolynomial.X 0 ^ 2 * (1 + MvPolynomial.X 1) -
            MvPolynomial.C c₄ * MvPolynomial.X 0 ^ 3 * (1 + MvPolynomial.X 1) -
            MvPolynomial.C c₆ * MvPolynomial.X 0 ^ 5) := by
        dsimp only [H₁, H, weierstrassInfPoly, ψ_1]
        simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right,
          Matrix.cons_val_zero, Matrix.cons_val_one, map_one]; ring
      rw [h1w]
      change ((1 + MvPolynomial.X (1 : Fin 2)) ^ 2 - (1 + MvPolynomial.X (1 : Fin 2)) ^ 3 : MvPolynomial (Fin 2) L).coeff
        (Finsupp.single 1 1) + (MvPolynomial.X (0 : Fin 2) * _).coeff (Finsupp.single 1 1) = -1
      rw [hX0_div, add_zero]
      have hexp : ((1 + MvPolynomial.X (1 : Fin 2)) ^ 2 - (1 + MvPolynomial.X (1 : Fin 2)) ^ 3 : MvPolynomial (Fin 2) L) =
          -(MvPolynomial.X 1) - MvPolynomial.C 2 * MvPolynomial.X 1 ^ 2 - MvPolynomial.X 1 ^ 3 := by
        rw [map_ofNat]; ring
      rw [hexp]
      have hX1_2 : ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L) ^ 2).coeff (Finsupp.single 1 1) = 0 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        have hne : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single (1 : Fin 2) 1 := fun h => by
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
        simp [hne]
      have hX1_3 : ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L) ^ 3).coeff (Finsupp.single 1 1) = 0 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        have hne : Finsupp.single (1 : Fin 2) 3 ≠ Finsupp.single (1 : Fin 2) 1 := fun h => by
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
        simp [hne]
      change -((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L).coeff (Finsupp.single 1 1)) -
        (MvPolynomial.C 2 * MvPolynomial.X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) L).coeff (Finsupp.single 1 1) -
        ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L) ^ 3).coeff (Finsupp.single 1 1) = -1
      rw [MvPolynomial.coeff_X, MvPolynomial.coeff_C_mul, hX1_2, hX1_3]; simp
    have hH₁_unit : H₁.coeff (Finsupp.single 1 1) ≠ 0 ∧ addVal v (H₁.coeff (Finsupp.single 1 1)) = 0 := by
      rw [hH₁_deriv]; exact ⟨neg_ne_zero.mpr one_ne_zero, by rw [CoupledAS.addVal_neg, addVal_one]⟩
    have hdiv : MvPolynomial.bind₁ ψ_1 (MvPolynomial.X (0 : Fin 2) * H) * 1 = (MvPolynomial.X (0 : Fin 2) * H₁) ^ 1 := by
      rw [mul_one, pow_one, map_mul, MvPolynomial.bind₁_X_right]; rfl
    let W₁ : Fin m → Wn p n (Localization.Away (MvPolynomial.X (0 : Fin 2) * H₁)) := fun i =>
      wnMap p n (mvPolyLocPullback ψ_1 (MvPolynomial.X (0 : Fin 2) * H) (MvPolynomial.X (0 : Fin 2) * H₁) 1 1 hdiv) (W_inf i)
    have hch := rat2_hensel_smooth_nz_ball_finite_union_cosets_Wn v p hHenselVal hHensel hNontriv hFinRes
      hn H₁ hH₁_int hH₁_0 hH₁_unit W₁
    refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hch
    have hW₁_ev : ∀ (s w : L) (h1 : MvPolynomial.eval ![s, w] (MvPolynomial.X (0 : Fin 2) * H₁) ≠ 0)
        (h2 : MvPolynomial.eval ![s, 1 + w] (MvPolynomial.X (0 : Fin 2) * H) ≠ 0) (i : Fin m),
        mvPolyLocWnEval p (W₁ i) h1 = mvPolyLocWnEval p (W_inf i) h2 := fun s w h1 h2 i => by
      have hfn : (fun j : Fin 2 => MvPolynomial.eval ![s, w] (ψ_1 j)) = ![s, 1 + w] := by
        funext j; fin_cases j <;> simp [ψ_1]
      ext j; rw [coeff_mvPolyLocWnEval, coeff_mvPolyLocWnEval]
      dsimp only [W₁]; rw [coeff_wnMap, mvPolyLocEvalHom_pullback ψ_1 (MvPolynomial.X 0 * H) (MvPolynomial.X 0 * H₁)
        1 1 hdiv ![s, w] h1 (by rwa [hfn])]
      have hcongr : ∀ (u₁ u₂ : Fin 2 → L) (hu₁ : MvPolynomial.eval u₁ (MvPolynomial.X 0 * H) ≠ 0)
          (hu₂ : MvPolynomial.eval u₂ (MvPolynomial.X 0 * H) ≠ 0),
          u₁ = u₂ → mvPolyLocEvalHom u₁ hu₁ ((W_inf i).coeff j) = mvPolyLocEvalHom u₂ hu₂ ((W_inf i).coeff j) := by
        rintro u₁ _ hu₁ hu₂ rfl; rfl
      exact hcongr _ _ _ _ hfn
    constructor
    · rintro ⟨s, w, hs0, hsgt, hwgt, hH₁_ne, hsol⟩
      have h1 : MvPolynomial.eval ![s, w] (MvPolynomial.X (0 : Fin 2) * H₁) ≠ 0 := by
        rw [map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero]; exact mul_ne_zero hs0 hH₁_ne
      have h2 : MvPolynomial.eval ![s, 1 + w] (MvPolynomial.X (0 : Fin 2) * H) ≠ 0 := by
        rw [map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero, ← hH₁_ev]; exact mul_ne_zero hs0 hH₁_ne
      refine ⟨s, w, hs0, hsgt, hwgt, h2, fun i => ?_⟩
      rw [← hW₁_ev s w h1 h2 i]; exact hsol i
    · rintro ⟨s, w, hs0, hsgt, hwgt, h2, hsol⟩
      have hH₁_ne : MvPolynomial.eval ![s, w] H₁ ≠ 0 := by
        rw [hH₁_ev]; rw [map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero] at h2; exact right_ne_zero_of_mul h2
      have h1 : MvPolynomial.eval ![s, w] (MvPolynomial.X (0 : Fin 2) * H₁) ≠ 0 := by
        rw [map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero]; exact mul_ne_zero hs0 hH₁_ne
      refine ⟨s, w, hs0, hsgt, hwgt, hH₁_ne, fun i => ?_⟩
      rw [hW₁_ev s w h1 h2 i]; exact hsol i
  -- 5b: Away from `u = 0, 1`: `r₀ ∈ R` with `r₀ ∈ 𝒪_Lˣ ∧ 1 - r₀ ∈ 𝒪_Lˣ`, `u = r₀ + w` (`w ∈ 𝔪_L`)!
  have h5b_r : ∀ r₀ ∈ R,
      IsFiniteUnionAffineCosetsWn p fun ξ =>
        ∃ (s w : L) (_ : s ≠ 0) (_ : HasValGt v s 0) (_ : HasValGt v w 0),
          (r₀ ≠ 0 ∧ addVal v r₀ = 0) ∧ (1 - r₀ ≠ 0 ∧ addVal v (1 - r₀) = 0) ∧
          ∃ (hSH : MvPolynomial.eval ![s, r₀ + w] (MvPolynomial.X (0 : Fin 2) * H) ≠ 0),
            ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W_inf i) hSH) (ξ i) := by
    intro r₀ _
    by_cases hgood : (r₀ ≠ 0 ∧ addVal v r₀ = 0) ∧ (1 - r₀ ≠ 0 ∧ addVal v (1 - r₀) = 0)
    · let ψ_r : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.X (0 : Fin 2), MvPolynomial.C r₀ + MvPolynomial.X (1 : Fin 2)]
      let Hr : MvPolynomial (Fin 2) L := MvPolynomial.bind₁ ψ_r H
      have hHr_int : ∀ d, HasValGe v (Hr.coeff d) 0 := by
        have hψ_eq : ψ_r = ![MvPolynomial.C 0 + MvPolynomial.X (0 : Fin 2), MvPolynomial.C r₀ + MvPolynomial.X (1 : Fin 2)] := by
          funext j; fin_cases j <;> simp [ψ_r]
        dsimp only [Hr]; rw [hψ_eq]
        exact mvPoly2_shift_int v H hH_int (Or.inl rfl) (Or.inr (le_of_eq hgood.1.2.symm))
      have hHr_ev : ∀ s w : L, MvPolynomial.eval ![s, w] Hr = MvPolynomial.eval ![s, r₀ + w] H := fun s w => by
        dsimp only [Hr]; change MvPolynomial.eval₂Hom (RingHom.id L) ![s, w] (MvPolynomial.bind₁ ψ_r H) = _
        rw [MvPolynomial.eval₂Hom_bind₁]
        have hfn : (fun j : Fin 2 => MvPolynomial.eval₂Hom (RingHom.id L) ![s, w] (ψ_r j)) = ![s, r₀ + w] := by
          funext j; fin_cases j <;> simp [ψ_r]
        rw [hfn]; rfl
      have hHr_0 : MvPolynomial.eval 0 Hr ≠ 0 ∧ addVal v (MvPolynomial.eval 0 Hr) = 0 := by
        have h0 : (0 : Fin 2 → L) = ![0, 0] := by funext j; fin_cases j <;> rfl
        rw [h0, hHr_ev, add_zero, hev_H]
        have hval_eq : r₀ ^ 2 - r₀ ^ 3 + c₁ * 0 * r₀ ^ 2 - c₂ * 0 ^ 2 * r₀ ^ 2 +
            c₃ * 0 ^ 3 * r₀ - c₄ * 0 ^ 4 * r₀ - c₆ * 0 ^ 6 = r₀ ^ 2 * (1 - r₀) := by ring
        rw [hval_eq]
        refine ⟨mul_ne_zero (pow_ne_zero 2 hgood.1.1) hgood.2.1, ?_⟩
        rw [addVal_mul v (pow_ne_zero 2 hgood.1.1) hgood.2.1, CoupledAS.addVal_pow v hgood.1.1 2,
          hgood.1.2, hgood.2.2]; ring
      have hdiv : MvPolynomial.bind₁ ψ_r (MvPolynomial.X (0 : Fin 2) * H) * 1 = (MvPolynomial.X (0 : Fin 2) * Hr) ^ 1 := by
        rw [mul_one, pow_one, map_mul, MvPolynomial.bind₁_X_right]; rfl
      let Wr : Fin m → Wn p n (Localization.Away (MvPolynomial.X (0 : Fin 2) * Hr)) := fun i =>
        wnMap p n (mvPolyLocPullback ψ_r (MvPolynomial.X (0 : Fin 2) * H) (MvPolynomial.X (0 : Fin 2) * Hr) 1 1 hdiv) (W_inf i)
      have hch := rat2_unit_const_xnz_ball_finite_union_cosets_Wn v p hHensel hNontriv hFinRes hn Hr hHr_int hHr_0 Wr
      refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hch
      have hWr_ev : ∀ (s w : L) (h1 : MvPolynomial.eval ![s, w] (MvPolynomial.X (0 : Fin 2) * Hr) ≠ 0)
          (h2 : MvPolynomial.eval ![s, r₀ + w] (MvPolynomial.X (0 : Fin 2) * H) ≠ 0) (i : Fin m),
          mvPolyLocWnEval p (Wr i) h1 = mvPolyLocWnEval p (W_inf i) h2 := fun s w h1 h2 i => by
        have hfn : (fun j : Fin 2 => MvPolynomial.eval ![s, w] (ψ_r j)) = ![s, r₀ + w] := by
          funext j; fin_cases j <;> simp [ψ_r]
        ext j; rw [coeff_mvPolyLocWnEval, coeff_mvPolyLocWnEval]
        dsimp only [Wr]; rw [coeff_wnMap, mvPolyLocEvalHom_pullback ψ_r (MvPolynomial.X 0 * H) (MvPolynomial.X 0 * Hr)
          1 1 hdiv ![s, w] h1 (by rwa [hfn])]
        have hcongr : ∀ (u₁ u₂ : Fin 2 → L) (hu₁ : MvPolynomial.eval u₁ (MvPolynomial.X 0 * H) ≠ 0)
            (hu₂ : MvPolynomial.eval u₂ (MvPolynomial.X 0 * H) ≠ 0),
            u₁ = u₂ → mvPolyLocEvalHom u₁ hu₁ ((W_inf i).coeff j) = mvPolyLocEvalHom u₂ hu₂ ((W_inf i).coeff j) := by
          rintro u₁ _ hu₁ hu₂ rfl; rfl
        exact hcongr _ _ _ _ hfn
      constructor
      · rintro ⟨s, w, hs0, hsgt, hwgt, hHr_ne, hsol⟩
        have h1 : MvPolynomial.eval ![s, w] (MvPolynomial.X (0 : Fin 2) * Hr) ≠ 0 := by
          rw [map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero]; exact mul_ne_zero hs0 hHr_ne
        have h2 : MvPolynomial.eval ![s, r₀ + w] (MvPolynomial.X (0 : Fin 2) * H) ≠ 0 := by
          rw [map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero, ← hHr_ev]; exact mul_ne_zero hs0 hHr_ne
        refine ⟨s, w, hs0, hsgt, hwgt, hgood.1, hgood.2, h2, fun i => ?_⟩
        rw [← hWr_ev s w h1 h2 i]; exact hsol i
      · rintro ⟨s, w, hs0, hsgt, hwgt, _, _, h2, hsol⟩
        have hHr_ne : MvPolynomial.eval ![s, w] Hr ≠ 0 := by
          rw [hHr_ev]; rw [map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero] at h2; exact right_ne_zero_of_mul h2
        have h1 : MvPolynomial.eval ![s, w] (MvPolynomial.X (0 : Fin 2) * Hr) ≠ 0 := by
          rw [map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero]; exact mul_ne_zero hs0 hHr_ne
        refine ⟨s, w, hs0, hsgt, hwgt, hHr_ne, fun i => ?_⟩
        rw [hWr_ev s w h1 h2 i]; exact hsol i
    · refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_false p)
      simp only [false_iff, not_exists]; intro _ _ _ _ _ h; exact hgood ⟨h.1, h.2.1⟩
  have h5b := isFiniteUnionAffineCosetsWn_biUnion p R _ h5b_r
  -- Combine all 5 exterior charts!
  have hun := isFiniteUnionAffineCosetsWn_or p
    (isFiniteUnionAffineCosetsWn_or p hch_x0 hch_y0)
    (isFiniteUnionAffineCosetsWn_or p (isFiniteUnionAffineCosetsWn_or p hch_ylt hch_xlt)
      (isFiniteUnionAffineCosetsWn_or p h5a h5b))
  refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hun
  have hWinf_ev : ∀ (s u : L) (hSH : MvPolynomial.eval ![s, u] (MvPolynomial.X (0 : Fin 2) * H) ≠ 0)
      (hG : MvPolynomial.eval ![s⁻¹ ^ 2 * u, s⁻¹ ^ 3 * u] G ≠ 0) (i : Fin m),
      mvPolyLocWnEval p (W_inf i) hSH = mvPolyLocWnEval p (W i) hG := fun s u hSH hG i => by
    ext j; rw [coeff_mvPolyLocWnEval, coeff_mvPolyLocWnEval]
    dsimp only [W_inf]; rw [coeff_wnMap]
    exact mvPolyLocEvalHom_pullbackWeierstrassInf c₁ c₂ c₃ c₄ c₆ s u hSH hG ((W i).coeff j)
  constructor
  · rintro ((⟨q, hqD, hG, hsol⟩ | ⟨q, hqD, hG, hsol⟩) | ((⟨q, hqD, hG, hsol⟩ | ⟨q, hqD, hG, hsol⟩) |
        (⟨s, w, hs0, hsgt, _, hSH, hsol⟩ | ⟨r₀, _, s, w, hs0, hsgt, hwgt, hr0, _, hSH, hsol⟩)))
    · have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_x0 i)) = ![0, q 0] := by
        funext i; fin_cases i
        · change mvLaurentEval q 0 = 0; simp [mvLaurentEval]
        · change mvLaurentEval q (AddMonoidAlgebra.single ![1] 1) = q 0; rw [mvLaurentEval_single]; simp
      refine ⟨0, q 0, Or.inr (fun hge => not_lt.mpr (hge.resolve_left hqD.1) hqD.2), by rwa [← hpt], fun i => ?_⟩
      rw [mvPolyLocWnEval_congr p (W i) _ hG hpt.symm]; exact hsol i
    · have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_y0 i)) = ![q 0, 0] := by
        funext i; fin_cases i
        · change mvLaurentEval q (AddMonoidAlgebra.single ![1] 1) = q 0; rw [mvLaurentEval_single]; simp
        · change mvLaurentEval q 0 = 0; simp [mvLaurentEval]
      refine ⟨q 0, 0, Or.inl (fun hge => not_lt.mpr (hge.resolve_left hqD.1) hqD.2), by rwa [← hpt], fun i => ?_⟩
      rw [mvPolyLocWnEval_congr p (W i) _ hG hpt.symm]; exact hsol i
    · have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_id i)) = ![q 0, q 1] := by
        funext i; fin_cases i
        · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] 1) = q 0; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
        · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 1] 1) = q 1; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
      refine ⟨q 0, q 1, Or.inr (fun hge => not_lt.mpr (hge.resolve_left hqD.2.1) hqD.2.2.1), by rwa [← hpt], fun i => ?_⟩
      rw [mvPolyLocWnEval_congr p (W i) _ hG hpt.symm]; exact hsol i
    · have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_id i)) = ![q 0, q 1] := by
        funext i; fin_cases i
        · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] 1) = q 0; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
        · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 1] 1) = q 1; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
      refine ⟨q 0, q 1, Or.inl (fun hge => not_lt.mpr (hge.resolve_left hqD.1) hqD.2.2.1), by rwa [← hpt], fun i => ?_⟩
      rw [mvPolyLocWnEval_congr p (W i) _ hG hpt.symm]; exact hsol i
    · have hH_ne : MvPolynomial.eval ![s, 1 + w] H ≠ 0 := by
        rw [map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero] at hSH; exact right_ne_zero_of_mul hSH
      have hG_ne : MvPolynomial.eval ![s⁻¹ ^ 2 * (1 + w), s⁻¹ ^ 3 * (1 + w)] G ≠ 0 := by
        rw [hGH_rel s (1 + w) hs0]; exact mul_ne_zero (pow_ne_zero 6 (inv_ne_zero hs0)) hH_ne
      have ⟨hu_ne, hu_val⟩ := addVal_add_eq_of_hasValGt v (one_ne_zero (α := L)) (y := w) (by rw [addVal_one]; exact ‹HasValGt v w 0›)
      have hx_neg : ¬ HasValGe v (s⁻¹ ^ 2 * (1 + w)) 0 := fun hge => by
        have hne : s⁻¹ ^ 2 * (1 + w) ≠ 0 := mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hs0)) hu_ne
        have hval := hge.resolve_left hne
        rw [addVal_mul v (pow_ne_zero 2 (inv_ne_zero hs0)) hu_ne, CoupledAS.addVal_pow v (inv_ne_zero hs0) 2,
          CoupledAS.addVal_inv v hs0, hu_val, addVal_one, add_zero] at hval
        push_cast at hval; linarith [hsgt.resolve_left hs0]
      refine ⟨s⁻¹ ^ 2 * (1 + w), s⁻¹ ^ 3 * (1 + w), Or.inl hx_neg, hG_ne, fun i => ?_⟩
      rw [← hWinf_ev s (1 + w) hSH hG_ne i]; exact hsol i
    · have hH_ne : MvPolynomial.eval ![s, r₀ + w] H ≠ 0 := by
        rw [map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero] at hSH; exact right_ne_zero_of_mul hSH
      have hG_ne : MvPolynomial.eval ![s⁻¹ ^ 2 * (r₀ + w), s⁻¹ ^ 3 * (r₀ + w)] G ≠ 0 := by
        rw [hGH_rel s (r₀ + w) hs0]; exact mul_ne_zero (pow_ne_zero 6 (inv_ne_zero hs0)) hH_ne
      have ⟨hu_ne, hu_val⟩ := addVal_add_eq_of_hasValGt v hr0.1 (y := w) (by rw [hr0.2]; exact hwgt)
      have hx_neg : ¬ HasValGe v (s⁻¹ ^ 2 * (r₀ + w)) 0 := fun hge => by
        have hne : s⁻¹ ^ 2 * (r₀ + w) ≠ 0 := mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hs0)) hu_ne
        have hval := hge.resolve_left hne
        rw [addVal_mul v (pow_ne_zero 2 (inv_ne_zero hs0)) hu_ne, CoupledAS.addVal_pow v (inv_ne_zero hs0) 2,
          CoupledAS.addVal_inv v hs0, hu_val, hr0.2, add_zero] at hval
        push_cast at hval; linarith [hsgt.resolve_left hs0]
      refine ⟨s⁻¹ ^ 2 * (r₀ + w), s⁻¹ ^ 3 * (r₀ + w), Or.inl hx_neg, hG_ne, fun i => ?_⟩
      rw [← hWinf_ev s (r₀ + w) hSH hG_ne i]; exact hsol i
  · rintro ⟨x, y, hext, hG, hsol⟩
    by_cases hx0 : x = 0
    · subst hx0; left; left
      have hy_not_ge : ¬ HasValGe v y 0 := hext.resolve_left (not_not.mpr (Or.inl rfl))
      have hy0 : y ≠ 0 := fun h0 => hy_not_ge (Or.inl h0)
      have hyneg : addVal v y < 0 := lt_of_not_ge fun hle => hy_not_ge (Or.inr hle)
      let q : Fin 1 → L := ![y]
      have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_x0 i)) = ![0, y] := by
        funext i; fin_cases i
        · change mvLaurentEval q 0 = 0; simp [mvLaurentEval]
        · change mvLaurentEval q (AddMonoidAlgebra.single ![1] 1) = y; rw [mvLaurentEval_single]; simp [q]
      refine ⟨q, ⟨hy0, hyneg⟩, by rwa [hpt], fun i => ?_⟩
      rw [mvPolyLocWnEval_congr p (W i) _ hG hpt]; exact hsol i
    · by_cases hy0 : y = 0
      · subst hy0; left; right
        have hx_not_ge : ¬ HasValGe v x 0 := hext.resolve_right (not_not.mpr (Or.inl rfl))
        have hxneg : addVal v x < 0 := lt_of_not_ge fun hle => hx_not_ge (Or.inr hle)
        let q : Fin 1 → L := ![x]
        have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_y0 i)) = ![x, 0] := by
          funext i; fin_cases i
          · change mvLaurentEval q (AddMonoidAlgebra.single ![1] 1) = x; rw [mvLaurentEval_single]; simp [q]
          · change mvLaurentEval q 0 = 0; simp [mvLaurentEval]
        refine ⟨q, ⟨hx0, hxneg⟩, by rwa [hpt], fun i => ?_⟩
        rw [mvPolyLocWnEval_congr p (W i) _ hG hpt]; exact hsol i
      · right
        have hneg_or : addVal v x < 0 ∨ addVal v y < 0 := by
          rcases hext with hxng | hyng
          · exact Or.inl (lt_of_not_ge fun hle => hxng (Or.inr hle))
          · exact Or.inr (lt_of_not_ge fun hle => hyng (Or.inr hle))
        rcases lt_trichotomy (2 * addVal v y) (3 * addVal v x) with hlt | heq | hgt
        · left; left
          have hyneg : addVal v y < 0 := by rcases hneg_or with h | h <;> linarith
          let q : Fin 2 → L := ![x, y]
          have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_id i)) = ![x, y] := by
            funext i; fin_cases i
            · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] 1) = x; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp [q]
            · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 1] 1) = y; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp [q]
          refine ⟨q, ⟨hx0, hy0, hyneg, hlt⟩, by rwa [hpt], fun i => ?_⟩
          rw [mvPolyLocWnEval_congr p (W i) _ hG hpt]; exact hsol i
        · right
          have hxneg : addVal v x < 0 := by rcases hneg_or with h | h <;> linarith
          set s : L := x / y
          set u : L := x ^ 3 / y ^ 2
          have hs_ne : s ≠ 0 := div_ne_zero hx0 hy0
          have hu_ne : u ≠ 0 := div_ne_zero (pow_ne_zero 3 hx0) (pow_ne_zero 2 hy0)
          have hs_pos : 0 < addVal v s := by
            dsimp only [s]; rw [div_eq_mul_inv, addVal_mul v hx0 (inv_ne_zero hy0), CoupledAS.addVal_inv v hy0]; linarith
          have hu_val : addVal v u = 0 := by
            dsimp only [u]; rw [div_eq_mul_inv, addVal_mul v (pow_ne_zero 3 hx0) (inv_ne_zero (pow_ne_zero 2 hy0)),
              CoupledAS.addVal_inv v (pow_ne_zero 2 hy0), CoupledAS.addVal_pow v hx0 3,
              CoupledAS.addVal_pow v hy0 2]; push_cast; linarith
          have hx_su : s⁻¹ ^ 2 * u = x := by dsimp only [s, u]; field_simp [hx0, hy0]
          have hy_su : s⁻¹ ^ 3 * u = y := by dsimp only [s, u]; field_simp [hx0, hy0]
          have hSH_ne : MvPolynomial.eval ![s, u] (MvPolynomial.X (0 : Fin 2) * H) ≠ 0 := by
            rw [map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero]
            refine mul_ne_zero hs_ne fun h0 => hG ?_
            have h1 := hGH_rel s u hs_ne
            rw [hx_su, hy_su, h0, mul_zero] at h1; exact h1
          by_cases hnear1 : HasValGt v (u - 1) 0
          · left
            have hpt : ![s, 1 + (u - 1)] = ![s, u] := by simp
            have hptG : ![s⁻¹ ^ 2 * (1 + (u - 1)), s⁻¹ ^ 3 * (1 + (u - 1))] = ![x, y] := by
              rw [add_sub_cancel, hx_su, hy_su]
            refine ⟨s, u - 1, hs_ne, Or.inr hs_pos, hnear1, by rwa [hpt], fun i => ?_⟩
            rw [hWinf_ev s (1 + (u - 1)) _ (by rwa [hptG]) i, mvPolyLocWnEval_congr p (W i) _ hG hptG]
            exact hsol i
          · right
            obtain ⟨r₀, hr₀_R, hr₀_gt⟩ := hR_cov u (Or.inr (le_of_eq hu_val.symm))
            have hr₀_unit : r₀ ≠ 0 ∧ addVal v r₀ = 0 := by
              have hrew : r₀ = u + (-(u - r₀)) := by ring
              have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hu_ne (y := -(u - r₀)) (by rw [hu_val]; exact hasValGt_neg v hr₀_gt)
              rw [← hrew] at hne hval; exact ⟨hne, by rw [hval, hu_val]⟩
            have h1mu_ne : 1 - u ≠ 0 := fun h0 => hnear1 (Or.inl (by linear_combination -h0))
            have h1mu_val : addVal v (1 - u) = 0 := by
              have hge := CoupledAS.hasValGe_sub v (Or.inr (le_of_eq (addVal_one v).symm)) (Or.inr (le_of_eq hu_val.symm))
              exact le_antisymm (not_lt.mp fun hgt => hnear1 (Or.inr (by
                have hneg : u - 1 = -(1 - u) := by ring
                rw [hneg, CoupledAS.addVal_neg]; exact hgt))) (hge.resolve_left h1mu_ne)
            have h1mr_unit : 1 - r₀ ≠ 0 ∧ addVal v (1 - r₀) = 0 := by
              have hrew : 1 - r₀ = (1 - u) + (u - r₀) := by ring
              have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v h1mu_ne (y := u - r₀) (by rw [h1mu_val]; exact hr₀_gt)
              rw [← hrew] at hne hval; exact ⟨hne, by rw [hval, h1mu_val]⟩
            have hpt : ![s, r₀ + (u - r₀)] = ![s, u] := by simp
            have hptG : ![s⁻¹ ^ 2 * (r₀ + (u - r₀)), s⁻¹ ^ 3 * (r₀ + (u - r₀))] = ![x, y] := by
              rw [add_sub_cancel, hx_su, hy_su]
            refine ⟨r₀, hr₀_R, s, u - r₀, hs_ne, Or.inr hs_pos, hr₀_gt, hr₀_unit, h1mr_unit, by rwa [hpt], fun i => ?_⟩
            rw [hWinf_ev s (r₀ + (u - r₀)) _ (by rwa [hptG]) i, mvPolyLocWnEval_congr p (W i) _ hG hptG]
            exact hsol i
        · left; right
          have hxneg : addVal v x < 0 := by rcases hneg_or with h | h <;> linarith
          let q : Fin 2 → L := ![x, y]
          have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_id i)) = ![x, y] := by
            funext i; fin_cases i
            · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] 1) = x; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp [q]
            · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 1] 1) = y; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp [q]
          refine ⟨q, ⟨hx0, hy0, hxneg, hgt⟩, by rwa [hpt], fun i => ?_⟩
          rw [mvPolyLocWnEval_congr p (W i) _ hG hpt]; exact hsol i

/-- **THEOREM 4G (GLOBAL SMOOTH WEIERSTRASS ELLIPTIC CURVE $W_n$ THEOREM — ALL `n ≥ 1`, ALL `p ≥ 2`!):**
For **EVERY** residually smooth integral Weierstrass elliptic curve
`G(X, Y) = Y² + c₁ X Y + c₃ Y - X³ - c₂ X² - c₄ X - c₆` (`c_i ∈ 𝒪_L`) and **EVERY** rational Witt tuple
`W : Fin m → Wn p n (Localization.Away G)`, the **FULL GLOBAL $W_n$-IMAGE** on `{(x, y) ∈ L² | G(x, y) ≠ 0}`
is a **FINITE UNION OF AFFINE `ℤ/p^nℤ`-COSETS**! -/
theorem rat2_weierstrass_smooth_global_finite_union_cosets_Wn [PerfectRing L p]
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n m : ℕ} (hn : 1 ≤ n)
    {c₁ c₂ c₃ c₄ c₆ : L}
    (hc₁ : HasValGe v c₁ 0) (hc₂ : HasValGe v c₂ 0) (hc₃ : HasValGe v c₃ 0)
    (hc₄ : HasValGe v c₄ 0) (hc₆ : HasValGe v c₆ 0)
    (hSmooth : ∀ x₀ y₀ : L, HasValGe v x₀ 0 → HasValGe v y₀ 0 →
      HasValGt v (MvPolynomial.eval ![x₀, y₀] (weierstrassPoly c₁ c₂ c₃ c₄ c₆)) 0 →
      let Gs : MvPolynomial (Fin 2) L :=
        MvPolynomial.bind₁ ![MvPolynomial.C x₀ + MvPolynomial.X (0 : Fin 2),
          MvPolynomial.C y₀ + MvPolynomial.X (1 : Fin 2)] (weierstrassPoly c₁ c₂ c₃ c₄ c₆)
      (Gs.coeff (Finsupp.single 1 1) ≠ 0 ∧ addVal v (Gs.coeff (Finsupp.single 1 1)) = 0) ∨
      (Gs.coeff (Finsupp.single 0 1) ≠ 0 ∧ addVal v (Gs.coeff (Finsupp.single 0 1)) = 0))
    (W : Fin m → Wn p n (Localization.Away (weierstrassPoly c₁ c₂ c₃ c₄ c₆))) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] (weierstrassPoly c₁ c₂ c₃ c₄ c₆) ≠ 0),
        ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  have hbox := rat2_smooth_integral_box_finite_union_cosets_Wn v p hHenselVal hHensel hNontriv hFinResidue
    hn (weierstrassPoly c₁ c₂ c₃ c₄ c₆) (weierstrassPoly_int v hc₁ hc₂ hc₃ hc₄ hc₆) hSmooth W
  have hext := rat2_weierstrass_exterior_finite_union_cosets_Wn v p hHenselVal hHensel hNontriv hFinResidue
    hn hc₁ hc₂ hc₃ hc₄ hc₆ W
  refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_or p hbox hext)
  constructor
  · rintro (⟨x, y, _, _, hG, hsol⟩ | ⟨x, y, _, hG, hsol⟩)
    · exact ⟨x, y, hG, hsol⟩
    · exact ⟨x, y, hG, hsol⟩
  · rintro ⟨x, y, hG, hsol⟩
    by_cases hxy : HasValGe v x 0 ∧ HasValGe v y 0
    · left; exact ⟨x, y, hxy.1, hxy.2, hG, hsol⟩
    · right; rw [not_and_or] at hxy; exact ⟨x, y, hxy, hG, hsol⟩

/-- Helper: in characteristic `p`, any natural number `k` not divisible by `p` is a valuation unit `addVal v (k : L) = 0`. -/
lemma addVal_natCast_eq_zero_of_not_dvd {k : ℕ} (hk : ¬ p ∣ k) :
    (k : L) ≠ 0 ∧ addVal v (k : L) = 0 := by
  have hp : p.Prime := Fact.out
  have hkz : (k : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff k p).not.mpr hk
  have hpow_z : (k : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hkz
  have hpow_L : (k : L) ^ (p - 1) = 1 := by
    have h1 := congrArg (ZMod.castHom (dvd_refl p) L) hpow_z
    simpa [map_pow, map_natCast, map_one] using h1
  have hkL : (k : L) ≠ 0 := fun h0 => by
    rw [h0, zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt)] at hpow_L; exact zero_ne_one hpow_L
  have hval : addVal v (k : L) = 0 := by
    have h2 : addVal v ((k : L) ^ (p - 1)) = addVal v (1 : L) := by rw [hpow_L]
    rw [CoupledAS.addVal_pow v hkL (p - 1), addVal_one] at h2
    have hpos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hp.one_lt
    nlinarith
  exact ⟨hkL, hval⟩

/-- **COROLLARY 4G.1 (Char-2 Supersingular / Ordinary Elliptic Curve `Y² + Y - X³ - a X - b`, ALL `n ≥ 1`!):**
In characteristic `2`, for EVERY `a, b ∈ 𝒪_L`, the elliptic curve `G(X, Y) = Y² + Y - X³ - a X - b`
has `∂_Y G ≡ 1 ∈ 𝒪_Lˣ` identically everywhere, so its full global $W_n$-image is a
**FINITE UNION OF AFFINE `ℤ/2^nℤ`-COSETS** for ALL `n ≥ 1`! -/
theorem rat2_elliptic_char2_global_finite_union_cosets_Wn [PerfectRing L p] (hp2 : p = 2)
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n m : ℕ} (hn : 1 ≤ n) {a b : L} (ha : HasValGe v a 0) (hb : HasValGe v b 0)
    (W : Fin m → Wn p n (Localization.Away (weierstrassPoly 0 0 1 a b))) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] (weierstrassPoly 0 0 1 a b) ≠ 0),
        ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  refine rat2_weierstrass_smooth_global_finite_union_cosets_Wn v p hHenselVal hHensel hNontriv hFinResidue hn
    (Or.inl rfl) (Or.inl rfl) (Or.inr (le_of_eq (addVal_one v).symm)) ha hb ?_ W
  intro x₀ y₀ _ _ _
  left
  have h2zero : (2 : L) = 0 := by
    have h := CharP.cast_eq_zero L p; rw [hp2] at h; exact_mod_cast h
  have hcoeff1 : (MvPolynomial.bind₁ ![MvPolynomial.C x₀ + MvPolynomial.X (0 : Fin 2),
      MvPolynomial.C y₀ + MvPolynomial.X (1 : Fin 2)] (weierstrassPoly 0 0 1 a b)).coeff (Finsupp.single 1 1) = 1 := by
    have hexp : MvPolynomial.bind₁ ![MvPolynomial.C x₀ + MvPolynomial.X (0 : Fin 2),
        MvPolynomial.C y₀ + MvPolynomial.X (1 : Fin 2)] (weierstrassPoly 0 0 1 a b) =
        MvPolynomial.C (y₀ ^ 2 + y₀ - x₀ ^ 3 - a * x₀ - b) +
        MvPolynomial.C (2 * y₀ + 1) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.X (1 : Fin 2) ^ 2 +
        MvPolynomial.C (-(3 * x₀ ^ 2 + a)) * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C (-(3 * x₀)) * MvPolynomial.X (0 : Fin 2) ^ 2 -
        MvPolynomial.X (0 : Fin 2) ^ 3 := by
      dsimp only [weierstrassPoly]
      simp only [map_sub, map_add, map_mul, map_pow, map_zero, map_one, map_neg, map_ofNat,
        MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, one_mul, add_zero, sub_zero]
      ring
    rw [hexp]
    have h0 : ∀ P : MvPolynomial (Fin 2) L, ∀ (k : ℕ), k ≠ 1 →
        ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L) ^ k).coeff (Finsupp.single 1 1) = 0 := fun _ k hk => by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      have hne : Finsupp.single (1 : Fin 2) k ≠ Finsupp.single (1 : Fin 2) 1 := fun h =>
        hk (by have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simpa using this)
      simp [hne]
    have hX0k : ∀ k : ℕ, ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L) ^ k).coeff (Finsupp.single 1 1) = 0 := fun k => by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      have hne : Finsupp.single (0 : Fin 2) k ≠ Finsupp.single (1 : Fin 2) 1 := fun h => by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
      simp [hne]
    have hC0 : ∀ c : L, (MvPolynomial.C c : MvPolynomial (Fin 2) L).coeff (Finsupp.single 1 1) = 0 := fun c => by
      have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (1 : Fin 2) 1 := Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
      rw [MvPolynomial.coeff_C]; simp [hne]
    have hX01 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L).coeff (Finsupp.single 1 1) = 0 := by
      have hne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := fun h => by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
      rw [MvPolynomial.coeff_X]; simp [hne]
    have hX11 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L).coeff (Finsupp.single 1 1) = 1 := by
      rw [MvPolynomial.coeff_X]; simp
    simp only [MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul,
      hC0, hX01, hX11, h0 0 2 (by norm_num), hX0k 2, hX0k 3, mul_zero, mul_one, add_zero, zero_add, sub_zero,
      h2zero]
    ring
  rw [hcoeff1]; exact ⟨one_ne_zero, addVal_one v⟩

/-- **COROLLARY 4G.2 (Odd-Prime Good-Reduction Short Weierstrass Elliptic Curve `Y² - X³ - a X - b`, ALL `n ≥ 1`!):**
For ANY odd prime `p ≥ 3` and ANY `a, b ∈ 𝒪_L` with unit discriminant `4 a³ + 27 b² ∈ 𝒪_Lˣ`,
the short Weierstrass elliptic curve `G(X, Y) = Y² - X³ - a X - b` is residually smooth on `𝒪_L²`
(via the exact resultant identity `4a³ + 27b² = (27x³ - 9ax + 27b)(x³ + ax + b) - (9x⁴ + 3ax² + 18bx - 4a²)(3x² + a)`),
so its FULL GLOBAL $W_n$-IMAGE on `{(x, y) ∈ L² | y² ≠ x³ + a x + b}` is a
**FINITE UNION OF AFFINE `ℤ/p^nℤ`-COSETS** for ALL `n ≥ 1`! -/
theorem rat2_elliptic_odd_good_red_global_finite_union_cosets_Wn [PerfectRing L p] (hp_odd : p ≠ 2)
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n m : ℕ} (hn : 1 ≤ n) {a b : L} (ha : HasValGe v a 0) (hb : HasValGe v b 0)
    (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 ∧ addVal v (4 * a ^ 3 + 27 * b ^ 2) = 0)
    (W : Fin m → Wn p n (Localization.Away (weierstrassPoly 0 0 0 a b))) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] (weierstrassPoly 0 0 0 a b) ≠ 0),
        ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  have hp : p.Prime := Fact.out
  have h2_ndvd : ¬ p ∣ 2 := fun hd => hp_odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  have h2_unit : (2 : L) ≠ 0 ∧ addVal v (2 : L) = 0 := by
    simpa using addVal_natCast_eq_zero_of_not_dvd v p h2_ndvd
  refine rat2_weierstrass_smooth_global_finite_union_cosets_Wn v p hHenselVal hHensel hNontriv hFinResidue hn
    (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) ha hb ?_ W
  intro x₀ y₀ hx₀ hy₀ hroot
  let Gs : MvPolynomial (Fin 2) L :=
    MvPolynomial.bind₁ ![MvPolynomial.C x₀ + MvPolynomial.X (0 : Fin 2),
      MvPolynomial.C y₀ + MvPolynomial.X (1 : Fin 2)] (weierstrassPoly 0 0 0 a b)
  have hexp : Gs =
      MvPolynomial.C (y₀ ^ 2 - x₀ ^ 3 - a * x₀ - b) +
      MvPolynomial.C (2 * y₀) * MvPolynomial.X (1 : Fin 2) +
      MvPolynomial.X (1 : Fin 2) ^ 2 +
      MvPolynomial.C (-(3 * x₀ ^ 2 + a)) * MvPolynomial.X (0 : Fin 2) +
      MvPolynomial.C (-(3 * x₀)) * MvPolynomial.X (0 : Fin 2) ^ 2 -
      MvPolynomial.X (0 : Fin 2) ^ 3 := by
    dsimp only [Gs, weierstrassPoly]
    simp only [map_sub, map_add, map_mul, map_pow, map_zero, map_neg, map_ofNat,
      MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, add_zero, sub_zero]
    ring
  have hcoeff1 : Gs.coeff (Finsupp.single 1 1) = 2 * y₀ := by
    rw [hexp]
    have hC0 : ∀ c : L, (MvPolynomial.C c : MvPolynomial (Fin 2) L).coeff (Finsupp.single 1 1) = 0 := fun c => by
      have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (1 : Fin 2) 1 := Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
      rw [MvPolynomial.coeff_C]; simp [hne]
    have hX01 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L).coeff (Finsupp.single 1 1) = 0 := by
      have hne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := fun h => by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
      rw [MvPolynomial.coeff_X]; simp [hne]
    have hX11 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L).coeff (Finsupp.single 1 1) = 1 := by
      rw [MvPolynomial.coeff_X]; simp
    have hX1_2 : ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L) ^ 2).coeff (Finsupp.single 1 1) = 0 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      have hne : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single (1 : Fin 2) 1 := fun h => by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
      simp [hne]
    have hX0k : ∀ k : ℕ, ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L) ^ k).coeff (Finsupp.single 1 1) = 0 := fun k => by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      have hne : Finsupp.single (0 : Fin 2) k ≠ Finsupp.single (1 : Fin 2) 1 := fun h => by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
      simp [hne]
    simp only [MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul,
      hC0, hX01, hX11, hX1_2, hX0k 2, hX0k 3, mul_zero, mul_one, add_zero, zero_add, sub_zero]
  have hcoeff0 : Gs.coeff (Finsupp.single 0 1) = -(3 * x₀ ^ 2 + a) := by
    rw [hexp]
    have hC0 : ∀ c : L, (MvPolynomial.C c : MvPolynomial (Fin 2) L).coeff (Finsupp.single 0 1) = 0 := fun c => by
      have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (0 : Fin 2) 1 := Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
      rw [MvPolynomial.coeff_C]; simp [hne]
    have hX10 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L).coeff (Finsupp.single 0 1) = 0 := by
      have hne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) 1 := fun h => by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
      rw [MvPolynomial.coeff_X]; simp [hne]
    have hX00 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L).coeff (Finsupp.single 0 1) = 1 := by
      rw [MvPolynomial.coeff_X]; simp
    have hX1k : ∀ k : ℕ, ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L) ^ k).coeff (Finsupp.single 0 1) = 0 := fun k => by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      have hne : Finsupp.single (1 : Fin 2) k ≠ Finsupp.single (0 : Fin 2) 1 := fun h => by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
      simp [hne]
    have hX0k : ∀ k : ℕ, k ≠ 1 →
        ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L) ^ k).coeff (Finsupp.single 0 1) = 0 := fun k hk => by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      have hne : Finsupp.single (0 : Fin 2) k ≠ Finsupp.single (0 : Fin 2) 1 := fun h =>
        hk (by have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simpa using this)
      simp [hne]
    simp only [MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul,
      hC0, hX10, hX00, hX1k 2, hX0k 2 (by norm_num), hX0k 3 (by norm_num), mul_zero, mul_one, add_zero, zero_add, sub_zero]
  by_cases hy0_m : HasValGt v y₀ 0
  · right
    change Gs.coeff (Finsupp.single 0 1) ≠ 0 ∧ addVal v (Gs.coeff (Finsupp.single 0 1)) = 0
    rw [hcoeff0]
    have hnat_int : ∀ k : ℕ, HasValGe v (k : L) 0 := fun k => by
      induction k with
      | zero => exact Or.inl (by simp)
      | succ k ih =>
        rw [Nat.cast_succ]; exact CoupledAS.hasValGe_add v ih (Or.inr (le_of_eq (addVal_one v).symm))
    have hmul_int : ∀ {u w : L}, HasValGe v u 0 → HasValGe v w 0 → HasValGe v (u * w) 0 := fun hu hw => by
      have hm := CoupledAS.hasValGe_mul v hu hw; rwa [add_zero] at hm
    have hdx_ge : HasValGe v (3 * x₀ ^ 2 + a) 0 :=
      CoupledAS.hasValGe_add v (hmul_int (by exact_mod_cast hnat_int 3) (by rw [pow_two]; exact hmul_int hx₀ hx₀)) ha
    have hroot_eq : MvPolynomial.eval ![x₀, y₀] (weierstrassPoly 0 0 0 a b) = y₀ ^ 2 - (x₀ ^ 3 + a * x₀ + b) := by
      dsimp only [weierstrassPoly]; simp; ring
    rw [hroot_eq] at hroot
    have hy2_gt : HasValGt v (y₀ ^ 2) 0 := by
      rw [pow_two]; have hm := hasValGt_mul_of_ge_gt v hy₀ hy0_m; rwa [zero_add] at hm
    have hf_gt : HasValGt v (x₀ ^ 3 + a * x₀ + b) 0 := by
      have hrew : x₀ ^ 3 + a * x₀ + b = y₀ ^ 2 + (-(y₀ ^ 2 - (x₀ ^ 3 + a * x₀ + b))) := by ring
      rw [hrew]; exact hasValGt_add v hy2_gt (hasValGt_neg v hroot)
    have hnot_gt : ¬ HasValGt v (3 * x₀ ^ 2 + a) 0 := fun hdx_gt => by
      have hres : 4 * a ^ 3 + 27 * b ^ 2 =
          (27 * x₀ ^ 3 - 9 * a * x₀ + 27 * b) * (x₀ ^ 3 + a * x₀ + b) -
          (9 * x₀ ^ 4 + 3 * a * x₀ ^ 2 + 18 * b * x₀ - 4 * a ^ 2) * (3 * x₀ ^ 2 + a) := by ring
      have hx2 : HasValGe v (x₀ ^ 2) 0 := by rw [pow_two]; exact hmul_int hx₀ hx₀
      have hx3 : HasValGe v (x₀ ^ 3) 0 := by rw [pow_succ]; exact hmul_int hx2 hx₀
      have hx4 : HasValGe v (x₀ ^ 4) 0 := by rw [pow_succ]; exact hmul_int hx3 hx₀
      have hA_int : HasValGe v (27 * x₀ ^ 3 - 9 * a * x₀ + 27 * b) 0 :=
        CoupledAS.hasValGe_add v
          (CoupledAS.hasValGe_sub v
            (hmul_int (by exact_mod_cast hnat_int 27) hx3)
            (hmul_int (hmul_int (by exact_mod_cast hnat_int 9) ha) hx₀))
          (hmul_int (by exact_mod_cast hnat_int 27) hb)
      have hB_int : HasValGe v (9 * x₀ ^ 4 + 3 * a * x₀ ^ 2 + 18 * b * x₀ - 4 * a ^ 2) 0 :=
        CoupledAS.hasValGe_sub v
          (CoupledAS.hasValGe_add v
            (CoupledAS.hasValGe_add v
              (hmul_int (by exact_mod_cast hnat_int 9) hx4)
              (hmul_int (hmul_int (by exact_mod_cast hnat_int 3) ha) hx2))
            (hmul_int (hmul_int (by exact_mod_cast hnat_int 18) hb) hx₀))
          (hmul_int (by exact_mod_cast hnat_int 4) (by rw [pow_two]; exact hmul_int ha ha))
      have hT1 : HasValGt v ((27 * x₀ ^ 3 - 9 * a * x₀ + 27 * b) * (x₀ ^ 3 + a * x₀ + b)) 0 := by
        have hm := hasValGt_mul_of_ge_gt v hA_int hf_gt; rwa [zero_add] at hm
      have hT2 : HasValGt v ((9 * x₀ ^ 4 + 3 * a * x₀ ^ 2 + 18 * b * x₀ - 4 * a ^ 2) * (3 * x₀ ^ 2 + a)) 0 := by
        have hm := hasValGt_mul_of_ge_gt v hB_int hdx_gt; rwa [zero_add] at hm
      have hdisc_gt : HasValGt v (4 * a ^ 3 + 27 * b ^ 2) 0 := by
        rw [hres, sub_eq_add_neg]; exact hasValGt_add v hT1 (hasValGt_neg v hT2)
      have hpos := hdisc_gt.resolve_left hdisc.1
      linarith [hdisc.2]
    have hdx_ne : 3 * x₀ ^ 2 + a ≠ 0 := fun h0 => hnot_gt (Or.inl h0)
    have hdx_val : addVal v (3 * x₀ ^ 2 + a) = 0 :=
      le_antisymm (not_lt.mp fun hgt => hnot_gt (Or.inr hgt)) (hdx_ge.resolve_left hdx_ne)
    exact ⟨neg_ne_zero.mpr hdx_ne, by rw [CoupledAS.addVal_neg, hdx_val]⟩
  · left
    change Gs.coeff (Finsupp.single 1 1) ≠ 0 ∧ addVal v (Gs.coeff (Finsupp.single 1 1)) = 0
    rw [hcoeff1]
    have hy0_ne : y₀ ≠ 0 := fun h0 => hy0_m (Or.inl h0)
    have hy0_val : addVal v y₀ = 0 :=
      le_antisymm (not_lt.mp fun hgt => hy0_m (Or.inr hgt)) (hy₀.resolve_left hy0_ne)
    exact ⟨mul_ne_zero h2_unit.1 hy0_ne, by rw [addVal_mul v h2_unit.1 hy0_ne, h2_unit.2, hy0_val, add_zero]⟩

/-! ### 4.7 Singular Nodal Cubic `G(X, Y) = Y² - X³ - X²` (ALL `n ≥ 1`, ALL `p ≥ 2`!) -/

/-- **THEOREM 4H (Singular Nodal Cubic `G(X, Y) = Y² - X³ - X²`, ALL `n ≥ 1`, ALL `p ≥ 2`!):**
For EVERY prime `p ≥ 2` and EVERY Witt length `n ≥ 1`, under `PerfectRing L p`, `IsHenselianVal v`,
`hHensel`, `hNontriv`, `hFinResidue`, the global $W_n$-image of ANY rational Witt tuple
`W : Fin m → Wn p n (Localization.Away (Y² - X³ - X²))` on `{(x, y) ∈ L² | y² ≠ x³ + x²}` is a
**FINITE UNION OF AFFINE `ℤ/p^nℤ`-COSETS**!
- When `p = 2`: `(Y + X)² - X³ = Y² - X³ - X²`, reducing directly to Theorem 4D (Cuspidal Cubic).
- When `p ≥ 3`: combines Theorem 4F (Weierstrass exterior), smooth residue cells of `𝒪_L² \ 𝔪_L²`,
  and the explicit blowup `Y = X · T` (`G(X, X·T) = X²(T² - 1 - X)`) resolving the singular node at `(0, 0)`! -/
theorem rat2_nodal_cubic_global_finite_union_cosets_Wn [PerfectRing L p]
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n m : ℕ} (hn : 1 ≤ n)
    (W : Fin m → Wn p n (Localization.Away
      (MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.X (0 : Fin 2) ^ 3 - MvPolynomial.X (0 : Fin 2) ^ 2))) :
    let G : MvPolynomial (Fin 2) L :=
      MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.X (0 : Fin 2) ^ 3 - MvPolynomial.X (0 : Fin 2) ^ 2
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  classical
  dsimp only
  let G : MvPolynomial (Fin 2) L :=
    MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.X (0 : Fin 2) ^ 3 - MvPolynomial.X (0 : Fin 2) ^ 2
  by_cases hp2 : p = 2
  · -- Characteristic `2`: `Y² - X³ - X² = (Y + X)² - X³` → direct reduction to Theorem 4D!
    have h2zero : (2 : L) = 0 := by
      have h := CharP.cast_eq_zero L p; rw [hp2] at h; exact_mod_cast h
    let Gc : MvPolynomial (Fin 2) L := MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.X (0 : Fin 2) ^ 3
    let ψ : Fin 2 → MvPolynomial (Fin 2) L :=
      ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2) + MvPolynomial.X (0 : Fin 2)]
    have hdiv : MvPolynomial.bind₁ ψ G * 1 = Gc ^ 1 := by
      rw [mul_one, pow_one]; dsimp only [G, Gc, ψ]
      simp only [map_sub, map_pow, MvPolynomial.bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h2m : (2 : MvPolynomial (Fin 2) L) = 0 := by
        have h : (2 : MvPolynomial (Fin 2) L) = MvPolynomial.C (2 : L) := (map_ofNat MvPolynomial.C 2).symm
        rw [h, h2zero, map_zero]
      calc (MvPolynomial.X (1 : Fin 2) + MvPolynomial.X 0) ^ 2 - MvPolynomial.X 0 ^ 3 - MvPolynomial.X 0 ^ 2
          = MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 +
              (2 : MvPolynomial (Fin 2) L) * (MvPolynomial.X 0 * MvPolynomial.X 1) := by ring
        _ = MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 := by rw [h2m, zero_mul, add_zero]
    let Wc : Fin m → Wn p n (Localization.Away Gc) := fun i =>
      wnMap p n (mvPolyLocPullback ψ G Gc 1 1 hdiv) (W i)
    have hmain := rat2_cuspidal_cubic_global_finite_union_cosets_Wn v p hHensel hNontriv hFinResidue hn Wc
    refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hmain
    have hev_eq : ∀ x z : L, MvPolynomial.eval ![x, z] Gc = MvPolynomial.eval ![x, z + x] G := fun x z => by
      dsimp only [Gc, G]; simp only [map_sub, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc z ^ 2 - x ^ 3 = (z + x) ^ 2 - x ^ 3 - x ^ 2 - (2 : L) * (x * z) := by ring
        _ = (z + x) ^ 2 - x ^ 3 - x ^ 2 := by rw [h2zero, zero_mul, sub_zero]
    have hWc_ev : ∀ (x z : L) (hGc : MvPolynomial.eval ![x, z] Gc ≠ 0)
        (hG : MvPolynomial.eval ![x, z + x] G ≠ 0) (i : Fin m),
        mvPolyLocWnEval p (Wc i) hGc = mvPolyLocWnEval p (W i) hG := fun x z hGc hG i => by
      have hfn : (fun s : Fin 2 => MvPolynomial.eval ![x, z] (ψ s)) = ![x, z + x] := by
        funext s; fin_cases s <;> simp [ψ]
      ext j; rw [coeff_mvPolyLocWnEval, coeff_mvPolyLocWnEval]
      dsimp only [Wc]; rw [coeff_wnMap, mvPolyLocEvalHom_pullback ψ G Gc 1 1 hdiv ![x, z] hGc (by rwa [hfn])]
      have hcongr : ∀ (u₁ u₂ : Fin 2 → L) (hu₁ : MvPolynomial.eval u₁ G ≠ 0) (hu₂ : MvPolynomial.eval u₂ G ≠ 0),
          u₁ = u₂ → mvPolyLocEvalHom u₁ hu₁ ((W i).coeff j) = mvPolyLocEvalHom u₂ hu₂ ((W i).coeff j) := by
        rintro u₁ _ hu₁ hu₂ rfl; rfl
      exact hcongr _ _ _ _ hfn
    constructor
    · rintro ⟨x, z, hGc, hsol⟩
      have hG : MvPolynomial.eval ![x, z + x] G ≠ 0 := by rwa [← hev_eq]
      refine ⟨x, z + x, hG, fun i => ?_⟩; rw [← hWc_ev x z hGc hG i]; exact hsol i
    · rintro ⟨x, y, hG, hsol⟩
      have hGc : MvPolynomial.eval ![x, y - x] Gc ≠ 0 := by rw [hev_eq, sub_add_cancel]; exact hG
      have hpt : ![x, y - x + x] = ![x, y] := by simp
      refine ⟨x, y - x, hGc, fun i => ?_⟩
      rw [hWc_ev x (y - x) hGc (by rwa [hpt]) i, mvPolyLocWnEval_congr p (W i) _ hG hpt]; exact hsol i
  · -- Odd prime `p ≥ 3`!
    have hp : p.Prime := Fact.out
    have h2_ndvd : ¬ p ∣ 2 := fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
    have h2_unit : (2 : L) ≠ 0 ∧ addVal v (2 : L) = 0 := by
      simpa using addVal_natCast_eq_zero_of_not_dvd v p h2_ndvd
    have hFinRes := hFinResidue_imp_hFinRes v p hHensel hFinResidue
    obtain ⟨R, hR_int, hR_cov⟩ := hFinResidue
    have hG_weier : G = weierstrassPoly 0 1 0 0 0 := by
      dsimp only [G, weierstrassPoly]; simp
    have hG_int : ∀ d, HasValGe v (G.coeff d) 0 := by
      rw [hG_weier]
      exact weierstrassPoly_int v (Or.inl rfl) (Or.inr (le_of_eq (addVal_one v).symm)) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    have hev_G : ∀ x y : L, MvPolynomial.eval ![x, y] G = y ^ 2 - x ^ 3 - x ^ 2 := fun x y => by
      dsimp only [G]; simp
    -- 1. Exterior `¬ HasValGe v x 0 ∨ ¬ HasValGe v y 0`: direct call to Theorem 4F!
    have hext : IsFiniteUnionAffineCosetsWn p fun ξ =>
        ∃ (x y : L) (_ : ¬ HasValGe v x 0 ∨ ¬ HasValGe v y 0) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
          ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
      have hid : MvPolynomial.bind₁ ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2)] G * 1 =
          (weierstrassPoly (0 : L) 1 0 0 0) ^ 1 := by
        rw [mul_one, pow_one, ← hG_weier]
        have hself : ∀ Q : MvPolynomial (Fin 2) L,
            MvPolynomial.bind₁ ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2)] Q = Q := fun Q => by
          induction Q using MvPolynomial.induction_on with
          | C a => rw [MvPolynomial.bind₁_C_right]
          | add p₁ p₂ h₁ h₂ => rw [map_add, h₁, h₂]
          | mul_X p₁ j h₁ => rw [map_mul, h₁, MvPolynomial.bind₁_X_right]; fin_cases j <;> rfl
        exact hself G
      let Ww : Fin m → Wn p n (Localization.Away (weierstrassPoly (0 : L) 1 0 0 0)) := fun i =>
        wnMap p n (mvPolyLocPullback ![MvPolynomial.X 0, MvPolynomial.X 1] G (weierstrassPoly (0 : L) 1 0 0 0) 1 1 hid) (W i)
      have h4F := rat2_weierstrass_exterior_finite_union_cosets_Wn v p hHenselVal hHensel hNontriv
        ⟨R, hR_int, hR_cov⟩ hn (Or.inl rfl) (Or.inr (le_of_eq (addVal_one v).symm)) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) Ww
      refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) h4F
      have hWw_ev : ∀ (x y : L) (h1 : MvPolynomial.eval ![x, y] (weierstrassPoly (0 : L) 1 0 0 0) ≠ 0)
          (h2 : MvPolynomial.eval ![x, y] G ≠ 0) (i : Fin m),
          mvPolyLocWnEval p (Ww i) h1 = mvPolyLocWnEval p (W i) h2 := fun x y h1 h2 i => by
        have hfn : (fun s : Fin 2 => MvPolynomial.eval ![x, y] (![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2)] s)) =
            ![x, y] := by funext s; fin_cases s <;> simp
        ext j; rw [coeff_mvPolyLocWnEval, coeff_mvPolyLocWnEval]
        dsimp only [Ww]; rw [coeff_wnMap, mvPolyLocEvalHom_pullback ![MvPolynomial.X 0, MvPolynomial.X 1] G
          (weierstrassPoly (0 : L) 1 0 0 0) 1 1 hid ![x, y] h1 (by rwa [hfn])]
        have hcongr : ∀ (u₁ u₂ : Fin 2 → L) (hu₁ : MvPolynomial.eval u₁ G ≠ 0) (hu₂ : MvPolynomial.eval u₂ G ≠ 0),
            u₁ = u₂ → mvPolyLocEvalHom u₁ hu₁ ((W i).coeff j) = mvPolyLocEvalHom u₂ hu₂ ((W i).coeff j) := by
          rintro u₁ _ hu₁ hu₂ rfl; rfl
        exact hcongr _ _ _ _ hfn
      constructor
      · rintro ⟨x, y, hneg, h1, hsol⟩
        have h2 : MvPolynomial.eval ![x, y] G ≠ 0 := by rwa [hG_weier]
        refine ⟨x, y, hneg, h2, fun i => ?_⟩; rw [← hWw_ev x y h1 h2 i]; exact hsol i
      · rintro ⟨x, y, hneg, h2, hsol⟩
        have h1 : MvPolynomial.eval ![x, y] (weierstrassPoly (0 : L) 1 0 0 0) ≠ 0 := by rwa [← hG_weier]
        refine ⟨x, y, hneg, h1, fun i => ?_⟩; rw [hWw_ev x y h1 h2 i]; exact hsol i
    -- 2. Smooth residue cells `(a, b) ∈ R × R` with `¬ (HasValGt v a 0 ∧ HasValGt v b 0)`!
    have hnon_node_cell : ∀ ab ∈ R ×ˢ R,
        IsFiniteUnionAffineCosetsWn p fun ξ =>
          ¬ (HasValGt v ab.1 0 ∧ HasValGt v ab.2 0) ∧
          ∃ (x y : L) (_ : HasValGt v (x - ab.1) 0) (_ : HasValGt v (y - ab.2) 0)
            (hG : MvPolynomial.eval ![x, y] G ≠ 0),
            ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
      intro ab hab
      by_cases hnotnode : ¬ (HasValGt v ab.1 0 ∧ HasValGt v ab.2 0)
      · have ha_int : HasValGe v ab.1 0 := hR_int ab.1 (Finset.mem_product.mp hab).1
        have hb_int : HasValGe v ab.2 0 := hR_int ab.2 (Finset.mem_product.mp hab).2
        let ψ_sh : Fin 2 → MvPolynomial (Fin 2) L :=
          ![MvPolynomial.C ab.1 + MvPolynomial.X (0 : Fin 2), MvPolynomial.C ab.2 + MvPolynomial.X (1 : Fin 2)]
        let Gs : MvPolynomial (Fin 2) L := MvPolynomial.bind₁ ψ_sh G
        have hGs_int : ∀ d, HasValGe v (Gs.coeff d) 0 := mvPoly2_shift_int v G hG_int ha_int hb_int
        have hGs_ev : ∀ u w : L, MvPolynomial.eval ![u, w] Gs = MvPolynomial.eval ![ab.1 + u, ab.2 + w] G := fun u w => by
          dsimp only [Gs]; change MvPolynomial.eval₂Hom (RingHom.id L) ![u, w] (MvPolynomial.bind₁ ψ_sh G) = _
          rw [MvPolynomial.eval₂Hom_bind₁]
          have hfn : (fun s : Fin 2 => MvPolynomial.eval₂Hom (RingHom.id L) ![u, w] (ψ_sh s)) = ![ab.1 + u, ab.2 + w] := by
            funext s; fin_cases s <;> simp [ψ_sh]
          rw [hfn]; rfl
        have hGs_0 : MvPolynomial.eval 0 Gs = MvPolynomial.eval ![ab.1, ab.2] G := by
          have h0 : (0 : Fin 2 → L) = ![0, 0] := by funext s; fin_cases s <;> rfl
          rw [h0, hGs_ev, add_zero, add_zero]
        have hdiv : MvPolynomial.bind₁ ψ_sh G * 1 = Gs ^ 1 := by rw [mul_one, pow_one]
        let Ws : Fin m → Wn p n (Localization.Away Gs) := fun i =>
          wnMap p n (mvPolyLocPullback ψ_sh G Gs 1 1 hdiv) (W i)
        have hball : IsFiniteUnionAffineCosetsWn p fun ξ =>
            ∃ (u w : L) (_ : HasValGt v u 0) (_ : HasValGt v w 0) (hGs : MvPolynomial.eval ![u, w] Gs ≠ 0),
              ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (Ws i) hGs) (ξ i) := by
          by_cases hroot : HasValGt v (MvPolynomial.eval ![ab.1, ab.2] G) 0
          · have hexp : Gs =
                MvPolynomial.C (ab.2 ^ 2 - ab.1 ^ 3 - ab.1 ^ 2) +
                MvPolynomial.C (2 * ab.2) * MvPolynomial.X (1 : Fin 2) +
                MvPolynomial.X (1 : Fin 2) ^ 2 +
                MvPolynomial.C (-(3 * ab.1 ^ 2 + 2 * ab.1)) * MvPolynomial.X (0 : Fin 2) +
                MvPolynomial.C (-(3 * ab.1 + 1)) * MvPolynomial.X (0 : Fin 2) ^ 2 -
                MvPolynomial.X (0 : Fin 2) ^ 3 := by
              dsimp only [Gs, G, ψ_sh]
              simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat, map_one,
                MvPolynomial.bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
            by_cases hb_m : HasValGt v ab.2 0
            · have ha_notm : ¬ HasValGt v ab.1 0 := fun ha_m => hnotnode ⟨ha_m, hb_m⟩
              have ha_ne : ab.1 ≠ 0 := fun h0 => ha_notm (Or.inl h0)
              have ha_val : addVal v ab.1 = 0 :=
                le_antisymm (not_lt.mp fun hgt => ha_notm (Or.inr hgt)) (ha_int.resolve_left ha_ne)
              have hcoeff0 : Gs.coeff (Finsupp.single 0 1) = -(3 * ab.1 ^ 2 + 2 * ab.1) := by
                rw [hexp]
                have hC0 : ∀ c : L, (MvPolynomial.C c : MvPolynomial (Fin 2) L).coeff (Finsupp.single 0 1) = 0 := fun c => by
                  have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (0 : Fin 2) 1 := Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
                  rw [MvPolynomial.coeff_C]; simp [hne]
                have hX10 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L).coeff (Finsupp.single 0 1) = 0 := by
                  have hne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) 1 := fun h => by
                    have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
                  rw [MvPolynomial.coeff_X]; simp [hne]
                have hX00 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L).coeff (Finsupp.single 0 1) = 1 := by
                  rw [MvPolynomial.coeff_X]; simp
                have hX1k : ∀ k : ℕ, ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L) ^ k).coeff (Finsupp.single 0 1) = 0 := fun k => by
                  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
                  have hne : Finsupp.single (1 : Fin 2) k ≠ Finsupp.single (0 : Fin 2) 1 := fun h => by
                    have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
                  simp [hne]
                have hX0k : ∀ k : ℕ, k ≠ 1 →
                    ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L) ^ k).coeff (Finsupp.single 0 1) = 0 := fun k hk => by
                  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
                  have hne : Finsupp.single (0 : Fin 2) k ≠ Finsupp.single (0 : Fin 2) 1 := fun h =>
                    hk (by have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simpa using this)
                  simp [hne]
                simp only [MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul,
                  hC0, hX10, hX00, hX1k 2, hX0k 2 (by norm_num), hX0k 3 (by norm_num), mul_zero, mul_one, add_zero, zero_add, sub_zero]
              have ha1_gt : HasValGt v (ab.1 + 1) 0 := by
                rw [hev_G] at hroot
                have hb2_gt : HasValGt v (ab.2 ^ 2) 0 := by
                  rw [pow_two]; have hm := hasValGt_mul_of_ge_gt v hb_int hb_m; rwa [zero_add] at hm
                have ha2a1_gt : HasValGt v (ab.1 ^ 2 * (ab.1 + 1)) 0 := by
                  have hrew : ab.1 ^ 2 * (ab.1 + 1) = ab.2 ^ 2 + (-(ab.2 ^ 2 - ab.1 ^ 3 - ab.1 ^ 2)) := by ring
                  rw [hrew]; exact hasValGt_add v hb2_gt (hasValGt_neg v hroot)
                by_cases h0 : ab.1 + 1 = 0
                · exact Or.inl h0
                · right
                  have hpos := ha2a1_gt.resolve_left (mul_ne_zero (pow_ne_zero 2 ha_ne) h0)
                  rw [addVal_mul v (pow_ne_zero 2 ha_ne) h0, CoupledAS.addVal_pow v ha_ne 2, ha_val] at hpos
                  linarith
              have hdx_unit : Gs.coeff (Finsupp.single 0 1) ≠ 0 ∧ addVal v (Gs.coeff (Finsupp.single 0 1)) = 0 := by
                rw [hcoeff0]
                have hrew : -(3 * ab.1 ^ 2 + 2 * ab.1) = (-1 : L) + (-(3 * ab.1 - 1) * (ab.1 + 1)) := by ring
                have h3a1_int : HasValGe v (-(3 * ab.1 - 1)) 0 := by
                  have h3_int : HasValGe v (3 : L) 0 := by
                    have h1 : HasValGe v (1 : L) 0 := Or.inr (le_of_eq (addVal_one v).symm)
                    have h2 := CoupledAS.hasValGe_add v h1 h1
                    have h3 := CoupledAS.hasValGe_add v h2 h1
                    have : (1 : L) + 1 + 1 = 3 := by ring
                    rwa [this] at h3
                  have hm := CoupledAS.hasValGe_mul v h3_int ha_int; rw [add_zero] at hm
                  exact CoupledAS.hasValGe_neg v (CoupledAS.hasValGe_sub v hm (Or.inr (le_of_eq (addVal_one v).symm)))
                have hpert : HasValGt v (-(3 * ab.1 - 1) * (ab.1 + 1)) 0 := by
                  have hm := hasValGt_mul_of_ge_gt v h3a1_int ha1_gt; rwa [zero_add] at hm
                have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v (neg_ne_zero.mpr (one_ne_zero (α := L)))
                  (y := -(3 * ab.1 - 1) * (ab.1 + 1)) (by rw [CoupledAS.addVal_neg, addVal_one]; exact hpert)
                rw [← hrew] at hne hval
                exact ⟨hne, by rw [hval, CoupledAS.addVal_neg, addVal_one]⟩
              exact rat2_hensel_smooth_full_ball_swap_finite_union_cosets_Wn v p hHenselVal hHensel hNontriv hFinRes
                hn Gs hGs_int (by rwa [hGs_0]) hdx_unit Ws
            · have hb_ne : ab.2 ≠ 0 := fun h0 => hb_m (Or.inl h0)
              have hb_val : addVal v ab.2 = 0 :=
                le_antisymm (not_lt.mp fun hgt => hb_m (Or.inr hgt)) (hb_int.resolve_left hb_ne)
              have hcoeff1 : Gs.coeff (Finsupp.single 1 1) = 2 * ab.2 := by
                rw [hexp]
                have hC0 : ∀ c : L, (MvPolynomial.C c : MvPolynomial (Fin 2) L).coeff (Finsupp.single 1 1) = 0 := fun c => by
                  have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (1 : Fin 2) 1 := Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
                  rw [MvPolynomial.coeff_C]; simp [hne]
                have hX01 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L).coeff (Finsupp.single 1 1) = 0 := by
                  have hne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := fun h => by
                    have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
                  rw [MvPolynomial.coeff_X]; simp [hne]
                have hX11 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L).coeff (Finsupp.single 1 1) = 1 := by
                  rw [MvPolynomial.coeff_X]; simp
                have hX1_2 : ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L) ^ 2).coeff (Finsupp.single 1 1) = 0 := by
                  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
                  have hne : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single (1 : Fin 2) 1 := fun h => by
                    have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
                  simp [hne]
                have hX0k : ∀ k : ℕ, ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L) ^ k).coeff (Finsupp.single 1 1) = 0 := fun k => by
                  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
                  have hne : Finsupp.single (0 : Fin 2) k ≠ Finsupp.single (1 : Fin 2) 1 := fun h => by
                    have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
                  simp [hne]
                simp only [MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul,
                  hC0, hX01, hX11, hX1_2, hX0k 2, hX0k 3, mul_zero, mul_one, add_zero, zero_add, sub_zero]
              have hdy_unit : Gs.coeff (Finsupp.single 1 1) ≠ 0 ∧ addVal v (Gs.coeff (Finsupp.single 1 1)) = 0 := by
                rw [hcoeff1]; exact ⟨mul_ne_zero h2_unit.1 hb_ne, by rw [addVal_mul v h2_unit.1 hb_ne, h2_unit.2, hb_val, add_zero]⟩
              exact rat2_hensel_smooth_full_ball_finite_union_cosets_Wn v p hHenselVal hHensel hNontriv hFinRes
                hn Gs hGs_int (by rwa [hGs_0]) hdy_unit Ws
          · have hne0 : MvPolynomial.eval 0 Gs ≠ 0 := fun h0 => hroot (by rw [← hGs_0]; exact Or.inl h0)
            have hge0 : HasValGe v (MvPolynomial.eval 0 Gs) 0 := by rw [MvPolynomial.eval_zero]; exact hGs_int 0
            have hval0 : addVal v (MvPolynomial.eval 0 Gs) = 0 :=
              le_antisymm (not_lt.mp fun hgt => hroot (by rw [← hGs_0]; exact Or.inr hgt)) (hge0.resolve_left hne0)
            exact rat2_unit_const_ball_finite_union_cosets_Wn v p hHensel hNontriv hFinRes hn Gs hGs_int ⟨hne0, hval0⟩ Ws
        refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hball
        have hWs_ev : ∀ (u w : L) (hGs_ne : MvPolynomial.eval ![u, w] Gs ≠ 0)
            (hG_ne : MvPolynomial.eval ![ab.1 + u, ab.2 + w] G ≠ 0) (i : Fin m),
            mvPolyLocWnEval p (Ws i) hGs_ne = mvPolyLocWnEval p (W i) hG_ne := fun u w hGs_ne hG_ne i => by
          have hfn : (fun s : Fin 2 => MvPolynomial.eval ![u, w] (ψ_sh s)) = ![ab.1 + u, ab.2 + w] := by
            funext s; fin_cases s <;> simp [ψ_sh]
          ext j; rw [coeff_mvPolyLocWnEval, coeff_mvPolyLocWnEval]
          dsimp only [Ws]; rw [coeff_wnMap, mvPolyLocEvalHom_pullback ψ_sh G Gs 1 1 hdiv ![u, w] hGs_ne (by rwa [hfn])]
          have hcongr : ∀ (u₁ u₂ : Fin 2 → L) (hu₁ : MvPolynomial.eval u₁ G ≠ 0) (hu₂ : MvPolynomial.eval u₂ G ≠ 0),
              u₁ = u₂ → mvPolyLocEvalHom u₁ hu₁ ((W i).coeff j) = mvPolyLocEvalHom u₂ hu₂ ((W i).coeff j) := by
            rintro u₁ _ hu₁ hu₂ rfl; rfl
          exact hcongr _ _ _ _ hfn
        constructor
        · rintro ⟨u, w, hu, hw, hGs_ne, hsol⟩
          have hG_ne : MvPolynomial.eval ![ab.1 + u, ab.2 + w] G ≠ 0 := by rwa [← hGs_ev]
          refine ⟨hnotnode, ab.1 + u, ab.2 + w, by simpa using hu, by simpa using hw, hG_ne, fun i => ?_⟩
          rw [← hWs_ev u w hGs_ne hG_ne i]; exact hsol i
        · rintro ⟨_, x, y, hx, hy, hG_ne, hsol⟩
          have hGs_ne : MvPolynomial.eval ![x - ab.1, y - ab.2] Gs ≠ 0 := by
            rw [hGs_ev, add_sub_cancel, add_sub_cancel]; exact hG_ne
          have hpt : ![ab.1 + (x - ab.1), ab.2 + (y - ab.2)] = ![x, y] := by simp
          refine ⟨x - ab.1, y - ab.2, hx, hy, hGs_ne, fun i => ?_⟩
          rw [hWs_ev (x - ab.1) (y - ab.2) hGs_ne (by rwa [hpt]) i, mvPolyLocWnEval_congr p (W i) _ hG_ne hpt]
          exact hsol i
      · refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_false p)
        simp only [false_iff]; intro h; exact hnotnode h.1
    have hnon_node := isFiniteUnionAffineCosetsWn_biUnion p (R ×ˢ R) _ hnon_node_cell
    -- 3. Singular node ball `HasValGt v x 0 ∧ HasValGt v y 0`: blowup `y = x * t`!
    have hnode : IsFiniteUnionAffineCosetsWn p fun ξ =>
        ∃ (x y : L) (_ : HasValGt v x 0) (_ : HasValGt v y 0) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
          ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
      have hdot1 : ∀ (a : ℤ) (q : Fin 1 → L), mvLaurentDotR ![a] (fun s => addVal v (q s)) = (a : ℝ) * addVal v (q 0) :=
        fun a q => by unfold mvLaurentDotR; simp
      have hdot2 : ∀ (a b : ℤ) (q : Fin 2 → L),
          mvLaurentDotR ![a, b] (fun s => addVal v (q s)) = (a : ℝ) * addVal v (q 0) + (b : ℝ) * addVal v (q 1) :=
        fun a b q => by unfold mvLaurentDotR; rw [Fin.sum_univ_two]; simp
      let D_p1 : Set (Fin 1 → L) := {q | q 0 ≠ 0 ∧ 0 < addVal v (q 0)}
      have hD_p1_inv : ∀ q₀ ∈ D_p1, ∀ q : Fin 1 → L,
          (∀ j : Fin 1, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D_p1 := fun q₀ hq₀ q hb => by
        have hrew : q 0 = q₀ 0 + (q 0 - q₀ 0) := by ring
        have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hq₀.1 (hb 0)
        rw [← hrew] at hne hval; exact ⟨hne, by rw [hval]; exact hq₀.2⟩
      -- 3a: `x = 0, y ∈ 𝔪_L \ {0}` (`G(0, y) = y²`)
      let ψ_x0 : Fin 2 → MvLaurent 1 L := ![0, AddMonoidAlgebra.single ![1] 1]
      have hmon_x0 : MvPolynomial.aeval ψ_x0 G = AddMonoidAlgebra.single ![2] 1 := by
        dsimp only [G, ψ_x0]; simp only [map_sub, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 2 ≠ 0), sub_zero]
        rw [pow_two, AddMonoidAlgebra.single_mul_single, one_mul]
        congr 1; funext j; rw [Subsingleton.elim j 0]; simp
      have h3a := rat2_laurent_unit_chart_Wn v p hHensel hNontriv hFinRes hn G ψ_x0 ![2] 1 one_ne_zero hmon_x0
        D_p1 (fun q h j => by rw [Subsingleton.elim j 0]; exact h.1) hD_p1_inv W
      -- 3b: `y = 0, x ∈ 𝔪_L \ {0}` (`G(x, 0) = -x² - x³` dominated by `-x²`)
      let ψ_y0 : Fin 2 → MvLaurent 1 L := ![AddMonoidAlgebra.single ![1] 1, 0]
      have haeval_y0 : MvPolynomial.aeval ψ_y0 G =
          AddMonoidAlgebra.single ![2] (-1) + AddMonoidAlgebra.single ![3] (-1) := by
        dsimp only [G, ψ_y0]; simp only [map_sub, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          zero_pow (by norm_num : 2 ≠ 0), zero_sub]
        rw [pow_succ _ 2, pow_two, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
        simp only [one_mul, sub_eq_add_neg, mvLaurent_single_neg]
        rw [add_comm]
        congr 1
        · congr 1; funext j; rw [Subsingleton.elim j 0]; simp
        · congr 1; funext j; rw [Subsingleton.elim j 0]; simp
      have h3b := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ_y0 (MvPolynomial.aeval ψ_y0 G) 1 1
        (by rw [mul_one, pow_one]) D_p1 (fun q h j => by rw [Subsingleton.elim j 0]; exact h.1) hD_p1_inv
        (by
          rw [haeval_y0]
          exact isTermwiseMonomialDom_binomial v (-1) (neg_ne_zero.mpr one_ne_zero) ![2] (-1) ![3] D_p1 fun q hq => by
            rw [hdot1, hdot1, CoupledAS.addVal_neg, addVal_one]; right; rw [CoupledAS.addVal_neg, addVal_one]; push_cast; linarith [hq.2]) W
      -- 3c & 3d: `x ≠ 0, y ≠ 0`, `0 < v(y) < v(x)` (`y²` dominates) and `0 < v(x) < v(y)` (`-x²` dominates)
      let ψ_id : Fin 2 → MvLaurent 2 L := ![AddMonoidAlgebra.single ![1, 0] 1, AddMonoidAlgebra.single ![0, 1] 1]
      have haeval_id : MvPolynomial.aeval ψ_id G =
          AddMonoidAlgebra.single ![0, 2] 1 + AddMonoidAlgebra.single ![2, 0] (-1) + AddMonoidAlgebra.single ![3, 0] (-1) := by
        dsimp only [G, ψ_id]; simp only [map_sub, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [pow_succ (AddMonoidAlgebra.single ![1, 0] (1 : L)) 2, pow_two, pow_two,
          AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
          one_mul, one_mul, sub_eq_add_neg, sub_eq_add_neg, mvLaurent_single_neg, mvLaurent_single_neg]
        have e1 : (![0, 1] : Fin 2 → ℤ) + ![0, 1] = ![0, 2] := by funext j; fin_cases j <;> simp
        have e2 : (![1, 0] : Fin 2 → ℤ) + ![1, 0] = ![2, 0] := by funext j; fin_cases j <;> simp
        have e3 : (![2, 0] : Fin 2 → ℤ) + ![1, 0] = ![3, 0] := by funext j; fin_cases j <;> simp
        rw [e1, e2, e3]; abel
      let D_ylt : Set (Fin 2 → L) := {q | q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ 0 < addVal v (q 1) ∧ addVal v (q 1) < addVal v (q 0)}
      let D_xlt : Set (Fin 2 → L) := {q | q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ 0 < addVal v (q 0) ∧ addVal v (q 0) < addVal v (q 1)}
      have h3c := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ_id (MvPolynomial.aeval ψ_id G) 1 1
        (by rw [mul_one, pow_one]) D_ylt (fun q h j => by fin_cases j <;> [exact h.1; exact h.2.1])
        (fun q₀ hq₀ q hb => by
          have hi : ∀ j : Fin 2, q j ≠ 0 ∧ addVal v (q j) = addVal v (q₀ j) := fun j => by
            have hrew : q j = q₀ j + (q j - q₀ j) := by ring
            rw [hrew]; exact addVal_add_eq_of_hasValGt v (by fin_cases j <;> [exact hq₀.1; exact hq₀.2.1]) (hb j)
          exact ⟨(hi 0).1, (hi 1).1, by rw [(hi 1).2]; exact hq₀.2.2.1, by rw [(hi 0).2, (hi 1).2]; exact hq₀.2.2.2⟩)
        (by
          rw [haeval_id]
          have hrew : (AddMonoidAlgebra.single ![0, 2] (1 : L) + AddMonoidAlgebra.single ![2, 0] (-1) +
              AddMonoidAlgebra.single ![3, 0] (-1) : MvLaurent 2 L) =
              AddMonoidAlgebra.single ![0, 2] 1 + ∑ s ∈ (Finset.univ : Finset (Fin 2)),
                AddMonoidAlgebra.single (![![2, 0], ![3, 0]] s) (![-1, -1] s) := by
            rw [Fin.sum_univ_two]; simp [add_assoc]
          rw [hrew]
          refine isTermwiseMonomialDom_single_add_sum v Finset.univ 1 one_ne_zero ![0, 2] ![-1, -1] ![![2, 0], ![3, 0]] D_ylt fun q hq s _ => ?_
          fin_cases s <;> dsimp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
          · rw [hdot2, hdot2, addVal_one]; right; rw [CoupledAS.addVal_neg, addVal_one]; push_cast; linarith [hq.2.2.2]
          · rw [hdot2, hdot2, addVal_one]; right; rw [CoupledAS.addVal_neg, addVal_one]; push_cast; linarith [hq.2.2.1, hq.2.2.2]) W
      have h3d := rat2_laurent_monomial_chart_Wn v p hHensel hNontriv hFinRes hn G ψ_id (MvPolynomial.aeval ψ_id G) 1 1
        (by rw [mul_one, pow_one]) D_xlt (fun q h j => by fin_cases j <;> [exact h.1; exact h.2.1])
        (fun q₀ hq₀ q hb => by
          have hi : ∀ j : Fin 2, q j ≠ 0 ∧ addVal v (q j) = addVal v (q₀ j) := fun j => by
            have hrew : q j = q₀ j + (q j - q₀ j) := by ring
            rw [hrew]; exact addVal_add_eq_of_hasValGt v (by fin_cases j <;> [exact hq₀.1; exact hq₀.2.1]) (hb j)
          exact ⟨(hi 0).1, (hi 1).1, by rw [(hi 0).2]; exact hq₀.2.2.1, by rw [(hi 0).2, (hi 1).2]; exact hq₀.2.2.2⟩)
        (by
          rw [haeval_id]
          have hrew : (AddMonoidAlgebra.single ![0, 2] (1 : L) + AddMonoidAlgebra.single ![2, 0] (-1) +
              AddMonoidAlgebra.single ![3, 0] (-1) : MvLaurent 2 L) =
              AddMonoidAlgebra.single ![2, 0] (-1) + ∑ s ∈ (Finset.univ : Finset (Fin 2)),
                AddMonoidAlgebra.single (![![0, 2], ![3, 0]] s) (![1, -1] s) := by
            rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; abel
          rw [hrew]
          refine isTermwiseMonomialDom_single_add_sum v Finset.univ (-1) (neg_ne_zero.mpr one_ne_zero) ![2, 0]
            ![1, -1] ![![0, 2], ![3, 0]] D_xlt fun q hq s _ => ?_
          fin_cases s <;> dsimp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
          · rw [hdot2, hdot2, CoupledAS.addVal_neg, addVal_one]; right; rw [addVal_one]; push_cast; linarith [hq.2.2.2]
          · rw [hdot2, hdot2, CoupledAS.addVal_neg, addVal_one]; right; rw [CoupledAS.addVal_neg, addVal_one]; push_cast; linarith [hq.2.2.1]) W
      -- 3e: `v(x) = v(y) > 0` via blowup `y = x * t` (`t ∈ 𝒪_Lˣ`), `G(X, X*T) = X² * (T² - 1 - X)`!
      let ψ_bl : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)]
      let H_bl : MvPolynomial (Fin 2) L := MvPolynomial.X (1 : Fin 2) ^ 2 - 1 - MvPolynomial.X (0 : Fin 2)
      have hdiv_bl : MvPolynomial.bind₁ ψ_bl G * H_bl = (MvPolynomial.X (0 : Fin 2) * H_bl) ^ 2 := by
        dsimp only [G, H_bl, ψ_bl]
        simp only [map_sub, map_pow, MvPolynomial.bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      let W_bl : Fin m → Wn p n (Localization.Away (MvPolynomial.X (0 : Fin 2) * H_bl)) := fun i =>
        wnMap p n (mvPolyLocPullback ψ_bl G (MvPolynomial.X (0 : Fin 2) * H_bl) H_bl 2 hdiv_bl) (W i)
      have hHbl_int : ∀ d, HasValGe v (H_bl.coeff d) 0 := by
        have hmul : ∀ (A B : MvPolynomial (Fin 2) L), (∀ d, HasValGe v (A.coeff d) 0) → (∀ d, HasValGe v (B.coeff d) 0) →
            ∀ d, HasValGe v ((A * B).coeff d) 0 := fun A B hA hB d => by
          rw [MvPolynomial.coeff_mul]; apply hasValGe_sum; intro x _
          have hm := CoupledAS.hasValGe_mul v (hA x.1) (hB x.2); rwa [add_zero] at hm
        have hX : ∀ idx : Fin 2, ∀ d, HasValGe v ((MvPolynomial.X idx : MvPolynomial (Fin 2) L).coeff d) 0 := fun idx d => by
          rw [MvPolynomial.coeff_X]; split_ifs; exact Or.inr (le_of_eq (addVal_one v).symm); exact Or.inl rfl
        have h1 : ∀ d, HasValGe v ((1 : MvPolynomial (Fin 2) L).coeff d) 0 := fun d => by
          rw [MvPolynomial.coeff_one]; split_ifs; exact Or.inr (le_of_eq (addVal_one v).symm); exact Or.inl rfl
        intro d; dsimp only [H_bl]; rw [pow_two]
        change HasValGe v (((MvPolynomial.X (1 : Fin 2) * MvPolynomial.X 1).coeff d - (1 : MvPolynomial (Fin 2) L).coeff d) -
          (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L).coeff d) 0
        exact CoupledAS.hasValGe_sub v (CoupledAS.hasValGe_sub v (hmul _ _ (hX 1) (hX 1) d) (h1 d)) (hX 0 d)
      have h3e_r : ∀ r₀ ∈ R,
          IsFiniteUnionAffineCosetsWn p fun ξ =>
            ∃ (x w : L) (_ : x ≠ 0) (_ : HasValGt v x 0) (_ : HasValGt v w 0),
              (r₀ ≠ 0 ∧ addVal v r₀ = 0) ∧
              ∃ (hXH : MvPolynomial.eval ![x, r₀ + w] (MvPolynomial.X (0 : Fin 2) * H_bl) ≠ 0),
                ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W_bl i) hXH) (ξ i) := by
        intro r₀ _
        by_cases hr_u : r₀ ≠ 0 ∧ addVal v r₀ = 0
        · let ψ_r : Fin 2 → MvPolynomial (Fin 2) L := ![MvPolynomial.X (0 : Fin 2), MvPolynomial.C r₀ + MvPolynomial.X (1 : Fin 2)]
          let Hr : MvPolynomial (Fin 2) L := MvPolynomial.bind₁ ψ_r H_bl
          have hHr_int : ∀ d, HasValGe v (Hr.coeff d) 0 := by
            have hψ_eq : ψ_r = ![MvPolynomial.C 0 + MvPolynomial.X (0 : Fin 2), MvPolynomial.C r₀ + MvPolynomial.X (1 : Fin 2)] := by
              funext j; fin_cases j <;> simp [ψ_r]
            dsimp only [Hr]; rw [hψ_eq]
            exact mvPoly2_shift_int v H_bl hHbl_int (Or.inl rfl) (Or.inr (le_of_eq hr_u.2.symm))
          have hHr_ev : ∀ x w : L, MvPolynomial.eval ![x, w] Hr = (r₀ + w) ^ 2 - 1 - x := fun x w => by
            dsimp only [Hr, H_bl, ψ_r]; simp
          have hdiv_r : MvPolynomial.bind₁ ψ_r (MvPolynomial.X (0 : Fin 2) * H_bl) * 1 =
              (MvPolynomial.X (0 : Fin 2) * Hr) ^ 1 := by
            rw [mul_one, pow_one, map_mul, MvPolynomial.bind₁_X_right]; rfl
          let Wr : Fin m → Wn p n (Localization.Away (MvPolynomial.X (0 : Fin 2) * Hr)) := fun i =>
            wnMap p n (mvPolyLocPullback ψ_r (MvPolynomial.X 0 * H_bl) (MvPolynomial.X 0 * Hr) 1 1 hdiv_r) (W_bl i)
          have hch_r : IsFiniteUnionAffineCosetsWn p fun ξ =>
              ∃ (x w : L) (hx0 : x ≠ 0) (_ : HasValGt v x 0) (_ : HasValGt v w 0) (hHr : MvPolynomial.eval ![x, w] Hr ≠ 0),
                ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (Wr i) (by
                  show MvPolynomial.eval ![x, w] (MvPolynomial.X (0 : Fin 2) * Hr) ≠ 0
                  simp [hx0, hHr])) (ξ i) := by
            by_cases hroot : HasValGt v (r₀ ^ 2 - 1) 0
            · have hHr_0 : HasValGt v (MvPolynomial.eval 0 Hr) 0 := by
                have h0 : (0 : Fin 2 → L) = ![0, 0] := by funext j; fin_cases j <;> rfl
                rw [h0, hHr_ev]; simpa using hroot
              have hHr_deriv : Hr.coeff (Finsupp.single 1 1) = 2 * r₀ := by
                have hexp : Hr = MvPolynomial.C (r₀ ^ 2 - 1) + MvPolynomial.C (2 * r₀) * MvPolynomial.X (1 : Fin 2) +
                    MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.X (0 : Fin 2) := by
                  dsimp only [Hr, H_bl, ψ_r]
                  simp only [map_sub, map_mul, map_pow, map_one, map_ofNat,
                    MvPolynomial.bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
                rw [hexp]
                have hC0 : ∀ c : L, (MvPolynomial.C c : MvPolynomial (Fin 2) L).coeff (Finsupp.single 1 1) = 0 := fun c => by
                  have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (1 : Fin 2) 1 := Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
                  rw [MvPolynomial.coeff_C]; simp [hne]
                have hX01 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L).coeff (Finsupp.single 1 1) = 0 := by
                  have hne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := fun h => by
                    have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
                  rw [MvPolynomial.coeff_X]; simp [hne]
                have hX11 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L).coeff (Finsupp.single 1 1) = 1 := by
                  rw [MvPolynomial.coeff_X]; simp
                have hX1_2 : ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L) ^ 2).coeff (Finsupp.single 1 1) = 0 := by
                  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
                  have hne : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single (1 : Fin 2) 1 := fun h => by
                    have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
                  simp [hne]
                simp only [MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul,
                  hC0, hX01, hX11, hX1_2, mul_one, add_zero, zero_add, sub_zero]
              have hHr_u : Hr.coeff (Finsupp.single 1 1) ≠ 0 ∧ addVal v (Hr.coeff (Finsupp.single 1 1)) = 0 := by
                rw [hHr_deriv]; exact ⟨mul_ne_zero h2_unit.1 hr_u.1, by rw [addVal_mul v h2_unit.1 hr_u.1, h2_unit.2, hr_u.2, add_zero]⟩
              exact rat2_hensel_smooth_nz_ball_finite_union_cosets_Wn v p hHenselVal hHensel hNontriv hFinRes
                hn Hr hHr_int hHr_0 hHr_u Wr
            · have hHr_0 : MvPolynomial.eval 0 Hr ≠ 0 ∧ addVal v (MvPolynomial.eval 0 Hr) = 0 := by
                have h0 : (0 : Fin 2 → L) = ![0, 0] := by funext j; fin_cases j <;> rfl
                rw [h0, hHr_ev, add_zero, sub_zero]
                have hne : r₀ ^ 2 - 1 ≠ 0 := fun h0 => hroot (Or.inl h0)
                have hge : HasValGe v (r₀ ^ 2 - 1) 0 := by
                  have hr2 : HasValGe v (r₀ ^ 2) 0 := by
                    rw [pow_two]; have hm := CoupledAS.hasValGe_mul v (Or.inr (le_of_eq hr_u.2.symm)) (Or.inr (le_of_eq hr_u.2.symm)); rwa [add_zero] at hm
                  exact CoupledAS.hasValGe_sub v hr2 (Or.inr (le_of_eq (addVal_one v).symm))
                exact ⟨hne, le_antisymm (not_lt.mp fun hgt => hroot (Or.inr hgt)) (hge.resolve_left hne)⟩
              exact rat2_unit_const_xnz_ball_finite_union_cosets_Wn v p hHensel hNontriv hFinRes hn Hr hHr_int hHr_0 Wr
          refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hch_r
          have hWr_ev : ∀ (x w : L) (h1 : MvPolynomial.eval ![x, w] (MvPolynomial.X (0 : Fin 2) * Hr) ≠ 0)
              (h2 : MvPolynomial.eval ![x, r₀ + w] (MvPolynomial.X (0 : Fin 2) * H_bl) ≠ 0) (i : Fin m),
              mvPolyLocWnEval p (Wr i) h1 = mvPolyLocWnEval p (W_bl i) h2 := fun x w h1 h2 i => by
            have hfn : (fun s : Fin 2 => MvPolynomial.eval ![x, w] (ψ_r s)) = ![x, r₀ + w] := by
              funext s; fin_cases s <;> simp [ψ_r]
            ext j; rw [coeff_mvPolyLocWnEval, coeff_mvPolyLocWnEval]
            dsimp only [Wr]; rw [coeff_wnMap, mvPolyLocEvalHom_pullback ψ_r (MvPolynomial.X 0 * H_bl) (MvPolynomial.X 0 * Hr)
              1 1 hdiv_r ![x, w] h1 (by rwa [hfn])]
            have hcongr : ∀ (u₁ u₂ : Fin 2 → L) (hu₁ : MvPolynomial.eval u₁ (MvPolynomial.X 0 * H_bl) ≠ 0)
                (hu₂ : MvPolynomial.eval u₂ (MvPolynomial.X 0 * H_bl) ≠ 0),
                u₁ = u₂ → mvPolyLocEvalHom u₁ hu₁ ((W_bl i).coeff j) = mvPolyLocEvalHom u₂ hu₂ ((W_bl i).coeff j) := by
              rintro u₁ _ hu₁ hu₂ rfl; rfl
            exact hcongr _ _ _ _ hfn
          constructor
          · rintro ⟨x, w, hx0, hxgt, hwgt, hHr, hsol⟩
            have h1 : MvPolynomial.eval ![x, w] (MvPolynomial.X (0 : Fin 2) * Hr) ≠ 0 := by
              rw [map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero]; exact mul_ne_zero hx0 hHr
            have h2 : MvPolynomial.eval ![x, r₀ + w] (MvPolynomial.X (0 : Fin 2) * H_bl) ≠ 0 := by
              rw [map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero]
              refine mul_ne_zero hx0 ?_
              have hHr' := hHr; rw [hHr_ev] at hHr'; dsimp only [H_bl]; simpa using hHr'
            refine ⟨x, w, hx0, hxgt, hwgt, hr_u, h2, fun i => ?_⟩
            rw [← hWr_ev x w h1 h2 i]; exact hsol i
          · rintro ⟨x, w, hx0, hxgt, hwgt, _, h2, hsol⟩
            have hHr : MvPolynomial.eval ![x, w] Hr ≠ 0 := by
              rw [hHr_ev]; rw [map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero] at h2
              have hH := right_ne_zero_of_mul h2; dsimp only [H_bl] at hH; simpa using hH
            have h1 : MvPolynomial.eval ![x, w] (MvPolynomial.X (0 : Fin 2) * Hr) ≠ 0 := by
              rw [map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero]; exact mul_ne_zero hx0 hHr
            refine ⟨x, w, hx0, hxgt, hwgt, hHr, fun i => ?_⟩
            rw [hWr_ev x w h1 h2 i]; exact hsol i
        · refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_false p)
          simp only [false_iff, not_exists]; intro _ _ _ _ _ h; exact hr_u h.1
      have h3e := isFiniteUnionAffineCosetsWn_biUnion p R _ h3e_r
      have hun3 := isFiniteUnionAffineCosetsWn_or p
        (isFiniteUnionAffineCosetsWn_or p h3a h3b)
        (isFiniteUnionAffineCosetsWn_or p (isFiniteUnionAffineCosetsWn_or p h3c h3d) h3e)
      refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hun3
      have hWbl_ev : ∀ (x t : L) (hXH : MvPolynomial.eval ![x, t] (MvPolynomial.X (0 : Fin 2) * H_bl) ≠ 0)
          (hG : MvPolynomial.eval ![x, x * t] G ≠ 0) (i : Fin m),
          mvPolyLocWnEval p (W_bl i) hXH = mvPolyLocWnEval p (W i) hG := fun x t hXH hG i => by
        have hfn : (fun s : Fin 2 => MvPolynomial.eval ![x, t] (ψ_bl s)) = ![x, x * t] := by
          funext s; fin_cases s <;> simp [ψ_bl]
        ext j; rw [coeff_mvPolyLocWnEval, coeff_mvPolyLocWnEval]
        dsimp only [W_bl]; rw [coeff_wnMap, mvPolyLocEvalHom_pullback ψ_bl G (MvPolynomial.X 0 * H_bl) H_bl 2 hdiv_bl
          ![x, t] hXH (by rwa [hfn])]
        have hcongr : ∀ (u₁ u₂ : Fin 2 → L) (hu₁ : MvPolynomial.eval u₁ G ≠ 0) (hu₂ : MvPolynomial.eval u₂ G ≠ 0),
            u₁ = u₂ → mvPolyLocEvalHom u₁ hu₁ ((W i).coeff j) = mvPolyLocEvalHom u₂ hu₂ ((W i).coeff j) := by
          rintro u₁ _ hu₁ hu₂ rfl; rfl
        exact hcongr _ _ _ _ hfn
      constructor
      · rintro ((⟨q, hqD, hG, hsol⟩ | ⟨q, hqD, hG, hsol⟩) | ((⟨q, hqD, hG, hsol⟩ | ⟨q, hqD, hG, hsol⟩) |
            ⟨r₀, _, x, w, hx0, hxgt, hwgt, hr_u, hXH, hsol⟩))
        · have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_x0 i)) = ![0, q 0] := by
            funext i; fin_cases i
            · change mvLaurentEval q 0 = 0; simp [mvLaurentEval]
            · change mvLaurentEval q (AddMonoidAlgebra.single ![1] 1) = q 0; rw [mvLaurentEval_single]; simp
          refine ⟨0, q 0, Or.inl rfl, Or.inr hqD.2, by rwa [← hpt], fun i => ?_⟩
          rw [mvPolyLocWnEval_congr p (W i) _ hG hpt.symm]; exact hsol i
        · have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_y0 i)) = ![q 0, 0] := by
            funext i; fin_cases i
            · change mvLaurentEval q (AddMonoidAlgebra.single ![1] 1) = q 0; rw [mvLaurentEval_single]; simp
            · change mvLaurentEval q 0 = 0; simp [mvLaurentEval]
          refine ⟨q 0, 0, Or.inr hqD.2, Or.inl rfl, by rwa [← hpt], fun i => ?_⟩
          rw [mvPolyLocWnEval_congr p (W i) _ hG hpt.symm]; exact hsol i
        · have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_id i)) = ![q 0, q 1] := by
            funext i; fin_cases i
            · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] 1) = q 0; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
            · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 1] 1) = q 1; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
          refine ⟨q 0, q 1, Or.inr (by linarith [hqD.2.2.1, hqD.2.2.2]), Or.inr hqD.2.2.1, by rwa [← hpt], fun i => ?_⟩
          rw [mvPolyLocWnEval_congr p (W i) _ hG hpt.symm]; exact hsol i
        · have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_id i)) = ![q 0, q 1] := by
            funext i; fin_cases i
            · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] 1) = q 0; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
            · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 1] 1) = q 1; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
          refine ⟨q 0, q 1, Or.inr hqD.2.2.1, Or.inr (by linarith [hqD.2.2.1, hqD.2.2.2]), by rwa [← hpt], fun i => ?_⟩
          rw [mvPolyLocWnEval_congr p (W i) _ hG hpt.symm]; exact hsol i
        · have hG_ne : MvPolynomial.eval ![x, x * (r₀ + w)] G ≠ 0 := by
            rw [hev_G]; rw [map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero] at hXH
            have hH := right_ne_zero_of_mul hXH; dsimp only [H_bl] at hH; simp only [map_sub, map_pow, map_one,
              MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at hH
            have hfac : (x * (r₀ + w)) ^ 2 - x ^ 3 - x ^ 2 = x ^ 2 * ((r₀ + w) ^ 2 - 1 - x) := by ring
            rw [hfac]; exact mul_ne_zero (pow_ne_zero 2 hx0) hH
          have ⟨hrw_ne, hrw_val⟩ := addVal_add_eq_of_hasValGt v hr_u.1 (y := w) (by rw [hr_u.2]; exact hwgt)
          have hy_gt : HasValGt v (x * (r₀ + w)) 0 := by
            right; rw [addVal_mul v hx0 hrw_ne, hrw_val, hr_u.2, add_zero]; exact hxgt.resolve_left hx0
          refine ⟨x, x * (r₀ + w), hxgt, hy_gt, hG_ne, fun i => ?_⟩
          rw [← hWbl_ev x (r₀ + w) hXH hG_ne i]; exact hsol i
      · rintro ⟨x, y, hxgt, hygt, hG, hsol⟩
        by_cases hx0 : x = 0
        · subst hx0; left; left
          have hy0 : y ≠ 0 := fun h0 => hG (by rw [hev_G, h0]; ring)
          let q : Fin 1 → L := ![y]
          have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_x0 i)) = ![0, y] := by
            funext i; fin_cases i
            · change mvLaurentEval q 0 = 0; simp [mvLaurentEval]
            · change mvLaurentEval q (AddMonoidAlgebra.single ![1] 1) = y; rw [mvLaurentEval_single]; simp [q]
          refine ⟨q, ⟨hy0, hygt.resolve_left hy0⟩, by rwa [hpt], fun i => ?_⟩
          rw [mvPolyLocWnEval_congr p (W i) _ hG hpt]; exact hsol i
        · by_cases hy0 : y = 0
          · subst hy0; left; right
            let q : Fin 1 → L := ![x]
            have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_y0 i)) = ![x, 0] := by
              funext i; fin_cases i
              · change mvLaurentEval q (AddMonoidAlgebra.single ![1] 1) = x; rw [mvLaurentEval_single]; simp [q]
              · change mvLaurentEval q 0 = 0; simp [mvLaurentEval]
            refine ⟨q, ⟨hx0, hxgt.resolve_left hx0⟩, by rwa [hpt], fun i => ?_⟩
            rw [mvPolyLocWnEval_congr p (W i) _ hG hpt]; exact hsol i
          · right
            rcases lt_trichotomy (addVal v y) (addVal v x) with hlt | heq | hgt
            · left; left
              let q : Fin 2 → L := ![x, y]
              have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_id i)) = ![x, y] := by
                funext i; fin_cases i
                · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] 1) = x; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp [q]
                · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 1] 1) = y; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp [q]
              refine ⟨q, ⟨hx0, hy0, hygt.resolve_left hy0, hlt⟩, by rwa [hpt], fun i => ?_⟩
              rw [mvPolyLocWnEval_congr p (W i) _ hG hpt]; exact hsol i
            · right
              set t : L := y / x
              have ht_ne : t ≠ 0 := div_ne_zero hy0 hx0
              have ht_val : addVal v t = 0 := by
                dsimp only [t]; rw [div_eq_mul_inv, addVal_mul v hy0 (inv_ne_zero hx0), CoupledAS.addVal_inv v hx0, heq, add_neg_cancel]
              obtain ⟨r₀, hr₀_R, hr₀_gt⟩ := hR_cov t (Or.inr (le_of_eq ht_val.symm))
              have hr₀_u : r₀ ≠ 0 ∧ addVal v r₀ = 0 := by
                have hrew : r₀ = t + (-(t - r₀)) := by ring
                have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v ht_ne (y := -(t - r₀)) (by rw [ht_val]; exact hasValGt_neg v hr₀_gt)
                rw [← hrew] at hne hval; exact ⟨hne, by rw [hval, ht_val]⟩
              have hxt : x * (r₀ + (t - r₀)) = y := by rw [add_sub_cancel]; dsimp only [t]; field_simp [hx0]
              have hXH : MvPolynomial.eval ![x, r₀ + (t - r₀)] (MvPolynomial.X (0 : Fin 2) * H_bl) ≠ 0 := by
                rw [map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero]
                refine mul_ne_zero hx0 fun h0 => hG ?_
                rw [hev_G, ← hxt]
                have hfac : (x * (r₀ + (t - r₀))) ^ 2 - x ^ 3 - x ^ 2 = x ^ 2 * ((r₀ + (t - r₀)) ^ 2 - 1 - x) := by ring
                dsimp only [H_bl] at h0; simp only [map_sub, map_pow, map_one, MvPolynomial.eval_X,
                  Matrix.cons_val_zero, Matrix.cons_val_one] at h0
                rw [hfac, h0, mul_zero]
              have hpt : ![x, x * (r₀ + (t - r₀))] = ![x, y] := by rw [hxt]
              refine ⟨r₀, hr₀_R, x, t - r₀, hx0, hxgt, hr₀_gt, hr₀_u, hXH, fun i => ?_⟩
              rw [hWbl_ev x (r₀ + (t - r₀)) hXH (by rwa [hpt]) i, mvPolyLocWnEval_congr p (W i) _ hG hpt]; exact hsol i
            · left; right
              let q : Fin 2 → L := ![x, y]
              have hpt : (fun i : Fin 2 => mvLaurentEval q (ψ_id i)) = ![x, y] := by
                funext i; fin_cases i
                · change mvLaurentEval q (AddMonoidAlgebra.single ![1, 0] 1) = x; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp [q]
                · change mvLaurentEval q (AddMonoidAlgebra.single ![0, 1] 1) = y; rw [mvLaurentEval_single, Fin.prod_univ_two]; simp [q]
              refine ⟨q, ⟨hx0, hy0, hxgt.resolve_left hx0, hgt⟩, by rwa [hpt], fun i => ?_⟩
              rw [mvPolyLocWnEval_congr p (W i) _ hG hpt]; exact hsol i
    -- Combine exterior + non-node integral cells + node ball!
    have hall := isFiniteUnionAffineCosetsWn_or p hext (isFiniteUnionAffineCosetsWn_or p hnon_node hnode)
    refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hall
    constructor
    · rintro (⟨x, y, _, hG, hsol⟩ | (⟨_, _, _, x, y, _, _, hG, hsol⟩ | ⟨x, y, _, _, hG, hsol⟩))
      · exact ⟨x, y, hG, hsol⟩
      · exact ⟨x, y, hG, hsol⟩
      · exact ⟨x, y, hG, hsol⟩
    · rintro ⟨x, y, hG, hsol⟩
      by_cases hxy : HasValGe v x 0 ∧ HasValGe v y 0
      · right
        by_cases hnd : HasValGt v x 0 ∧ HasValGt v y 0
        · right; exact ⟨x, y, hnd.1, hnd.2, hG, hsol⟩
        · left
          obtain ⟨a, ha, hxa⟩ := hR_cov x hxy.1
          obtain ⟨b, hb, hyb⟩ := hR_cov y hxy.2
          have hnot : ¬ (HasValGt v a 0 ∧ HasValGt v b 0) := fun hab => hnd ⟨by
            have hrew : x = a + (x - a) := by ring
            rw [hrew]; exact hasValGt_add v hab.1 hxa, by
            have hrew : y = b + (y - b) := by ring
            rw [hrew]; exact hasValGt_add v hab.2 hyb⟩
          exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, hnot, x, y, hxa, hyb, hG, hsol⟩
      · left; rw [not_and_or] at hxy; exact ⟨x, y, hxy, hG, hsol⟩

/-! ### 4.8 Sharp Perfection vs. Imperfection Contrast on Bad-Reduction Elliptic Curves (ALL `p ≥ 2`!) -/

/-- **THEOREM 4I.1 (Perfection-Driven Global $W_1$-Surjectivity on Bad-Reduction Elliptic Curve, ALL `p ≥ 2`!):**
Consider the bad-reduction rational pair on `G_π(S, U) = S^p (U^p - U) + π⁻² S^{p+1} - 2 π⁻¹ S^p + 1`
(which in char `2` specializes identically to `S²(U² - U) - π⁻² S³ + 1`):
`F(S, U) = (S / π², S^p / G_π(S, U))`.
Over ANY **perfect** valued field `(L, v)` of char `p ≥ 2` with `hHensel` and nontrivial uniformizer `π ∈ 𝔪_L \ {0}`
(NO `IsHenselianVal v` and NO `hFinRes` needed!), the map `F` is **GLOBALLY SURJECTIVE** onto `(L / ℘(L))²`
via iterated Frobenius root shrinking `frobInv p k`! -/
theorem rat2_bad_red_elliptic_perfection_surjective_W1 [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    {π : L} (hπ_ne : π ≠ 0) (hπ_lt : v π < 1) :
    ∀ ξ₁ ξ₂ : L, ∃ s u : L,
      let G : L := s ^ p * (u ^ p - u) + π⁻¹ ^ 2 * s ^ (p + 1) - 2 * π⁻¹ * s ^ p + 1
      s ≠ 0 ∧ G ≠ 0 ∧ ASEq p (s / π ^ 2) ξ₁ ∧ ASEq p (s ^ p / G) ξ₂ := by
  intro ξ₁ ξ₂
  have hp : p.Prime := Fact.out
  have hγ_pos : 0 < addVal v π := ((val_lt_one_iff_hasValGt_zero v π).mp hπ_lt).resolve_left hπ_ne
  -- Step 1: `frobInv p k a` is always Artin-Schreier equivalent to `a`!
  have hfrob_as : ∀ (k : ℕ) (a : L), ASEq p (frobInv p k a) a := fun k a => by
    induction k with
    | zero =>
      have h0 : frobInv p 0 a = a := by
        have h := frobInv_pow_p_iter p 0 a; simpa using h
      rw [h0]; exact ⟨0, by dsimp only [wp]; simp [zero_pow hp.ne_zero]⟩
    | succ k ih =>
      obtain ⟨z, hz⟩ := ih
      let y := frobInv p (k + 1) a
      have hyp : y ^ p = frobInv p k a := by
        have h1 := frobInv_pow_p_iter p (k + 1) a
        have h2 := frobInv_pow_p_iter p k a
        have h3 : (y ^ p) ^ (p ^ k) = (frobInv p k a) ^ (p ^ k) := by
          rw [← pow_mul, ← pow_succ', h1, h2]
        have hinj : Function.Injective (fun t : L => t ^ (p ^ k)) := by
          have hind : ∀ t : ℕ, Function.Injective (fun x : L => x ^ (p ^ t)) := fun t => by
            induction t with
            | zero => intro x₁ x₂ h; simpa using h
            | succ t iht =>
              intro x₁ x₂ h
              apply iht
              have : (x₁ ^ (p ^ t)) ^ p = (x₂ ^ (p ^ t)) ^ p := by rw [← pow_mul, ← pow_mul, ← pow_succ]; exact h
              exact (frobenius_inj L p) this
          exact hind k
        exact hinj h3
      refine ⟨z - y, ?_⟩
      rw [wp_sub p z y, hz]; dsimp only [wp]; linear_combination -hyp
  -- Step 2: Shrink `c := ξ₁ - π⁻¹` via `frobInv p k` until `HasValGt v η₁ (-addVal v π / 2)`!
  set c : L := ξ₁ - π⁻¹
  have hex_k : ∃ k : ℕ, HasValGt v (frobInv p k c) (-(addVal v π) / 2) := by
    by_cases hc : c = 0
    · refine ⟨0, Or.inl ?_⟩
      have h := frobInv_pow_p_iter p 0 c; rw [pow_zero, pow_one] at h; rw [h, hc]
    · obtain ⟨k, hk⟩ := exists_nat_gt (2 * |addVal v c| / addVal v π)
      refine ⟨k, ?_⟩
      have hfk_ne : frobInv p k c ≠ 0 := fun h0 =>
        hc (by rw [← frobInv_pow_p_iter p k c, h0, zero_pow (pow_ne_zero k hp.ne_zero)])
      right
      have hpow_val : addVal v ((frobInv p k c) ^ (p ^ k)) = addVal v c := by
        rw [frobInv_pow_p_iter p k c]
      rw [CoupledAS.addVal_pow v hfk_ne (p ^ k)] at hpow_val
      have hpk_ge : (k : ℝ) < ((p ^ k : ℕ) : ℝ) := by
        have hlt : k < p ^ k := Nat.lt_pow_self hp.one_lt
        exact_mod_cast hlt
      have hpk_pos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos k
      have hbound : 2 * |addVal v c| / addVal v π < ((p ^ k : ℕ) : ℝ) := lt_trans hk hpk_ge
      have hmul : 2 * |addVal v c| < ((p ^ k : ℕ) : ℝ) * addVal v π := (div_lt_iff₀ hγ_pos).mp hbound
      have habs : -|addVal v c| ≤ addVal v c := neg_abs_le (addVal v c)
      nlinarith
  obtain ⟨k, hk_gt⟩ := hex_k
  set η₁ : L := frobInv p k c
  set ε : L := π ^ 2 * η₁
  set s : L := π + ε
  have hε_gt : HasValGt v ε (3 * addVal v π / 2) := by
    have hπ2 : HasValGe v (π ^ 2) (2 * addVal v π) := by
      right; rw [CoupledAS.addVal_pow v hπ_ne 2]; push_cast; linarith
    have hm := hasValGt_mul_of_ge_gt v hπ2 hk_gt
    exact hasValGt_mono v (by linarith) hm
  have ⟨hs_ne, hs_val⟩ := addVal_add_eq_of_hasValGt v hπ_ne (hasValGt_mono v (by linarith) hε_gt)
  -- Step 3: Verify `s / π² ≡_wp ξ₁` and `(s - π)² / (π² s) ∈ 𝔪_L ⊆ ℘(L)`!
  have hs_div_as : ASEq p (s / π ^ 2) ξ₁ := by
    have heq : s / π ^ 2 - ξ₁ = η₁ - c := by dsimp only [s, ε, c]; field_simp [hπ_ne]; ring
    change InWP p (s / π ^ 2 - ξ₁); rw [heq]; exact hfrob_as k c
  set err : L := (s - π) ^ 2 / (π ^ 2 * s)
  have herr_gt : HasValGt v err 0 := by
    by_cases hε0 : ε = 0
    · left; dsimp only [err, s]; rw [hε0]; ring
    · right
      have hsmp : s - π = ε := by dsimp only [s]; ring
      have hε_val : 3 * addVal v π / 2 < addVal v ε := hε_gt.resolve_left hε0
      have hden_ne : π ^ 2 * s ≠ 0 := mul_ne_zero (pow_ne_zero 2 hπ_ne) hs_ne
      dsimp only [err]; rw [hsmp, div_eq_mul_inv, addVal_mul v (pow_ne_zero 2 hε0) (inv_ne_zero hden_ne),
        CoupledAS.addVal_pow v hε0 2, CoupledAS.addVal_inv v hden_ne,
        addVal_mul v (pow_ne_zero 2 hπ_ne) hs_ne, CoupledAS.addVal_pow v hπ_ne 2, hs_val]
      push_cast; linarith
  have herr_wp : InWP p (-err) :=
    hHensel (-err) ((val_lt_one_iff_hasValGt_zero v (-err)).mpr (hasValGt_neg v herr_gt))
  obtain ⟨z₀, hz₀⟩ := herr_wp
  -- Step 4: Shift `ξ₂` by `z_pole^p - z_pole` so `ξ₂' := ξ₂ + (z_pole^p - z_pole)` has `addVal v ξ₂' < 0`, hence `ξ₂'⁻¹ ∈ 𝔪_L ⊆ ℘(L)`!
  have hex_ξ₂' : ∃ ξ₂' : L, ASEq p ξ₂' ξ₂ ∧ ξ₂' ≠ 0 ∧ addVal v ξ₂' < 0 := by
    obtain ⟨m, hm⟩ := exists_nat_gt ((max (-addVal v ξ₂) 0 + 1) / addVal v π)
    let zp : L := π⁻¹ ^ (m + 1)
    have hzp_ne : zp ≠ 0 := pow_ne_zero (m + 1) (inv_ne_zero hπ_ne)
    have hzp_val : addVal v zp = -((m + 1 : ℕ) : ℝ) * addVal v π := by
      dsimp only [zp]; rw [CoupledAS.addVal_pow v (inv_ne_zero hπ_ne) (m + 1), CoupledAS.addVal_inv v hπ_ne]; ring
    have hzp_neg : addVal v zp < 0 := by
      rw [hzp_val]; have hmp : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      nlinarith
    have hwp_val : zp ^ p - zp ≠ 0 ∧ addVal v (zp ^ p - zp) = (p : ℝ) * addVal v zp := by
      have hgt : HasValGt v (-zp) (addVal v (zp ^ p)) := by
        right; rw [CoupledAS.addVal_neg, CoupledAS.addVal_pow v hzp_ne p]
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        nlinarith
      have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v (pow_ne_zero p hzp_ne) hgt
      rw [← sub_eq_add_neg] at hne hval
      exact ⟨hne, by rw [hval, CoupledAS.addVal_pow v hzp_ne p]⟩
    have hlt_min : addVal v (zp ^ p - zp) < 0 ∧ (ξ₂ ≠ 0 → addVal v (zp ^ p - zp) < addVal v ξ₂) := by
      rw [hwp_val.2, hzp_val]
      have h1 : max (-addVal v ξ₂) 0 + 1 < (m : ℝ) * addVal v π := (div_lt_iff₀ hγ_pos).mp hm
      have h2 : -addVal v ξ₂ ≤ max (-addVal v ξ₂) 0 := le_max_left _ _
      have h3 : (0 : ℝ) ≤ max (-addVal v ξ₂) 0 := le_max_right _ _
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
      have hm1 : (m : ℝ) * addVal v π < ((m + 1 : ℕ) : ℝ) * addVal v π := by push_cast; nlinarith
      constructor
      · nlinarith
      · intro _; nlinarith
    refine ⟨ξ₂ + (zp ^ p - zp), ⟨zp, by dsimp only [wp]; ring⟩, ?_⟩
    by_cases hξ₂ : ξ₂ = 0
    · rw [hξ₂, zero_add]; exact ⟨hwp_val.1, hlt_min.1⟩
    · have hgt : HasValGt v ξ₂ (addVal v (zp ^ p - zp)) := Or.inr (hlt_min.2 hξ₂)
      have ⟨hne, hval⟩ := addVal_add_eq_of_hasValGt v hwp_val.1 hgt
      rw [add_comm] at hne hval
      exact ⟨hne, by rw [hval]; exact hlt_min.1⟩
  obtain ⟨ξ₂', hξ₂'_as, hξ₂'_ne, hξ₂'_neg⟩ := hex_ξ₂'
  have hinv_wp : InWP p ξ₂'⁻¹ :=
    hHensel ξ₂'⁻¹ ((val_lt_one_iff_hasValGt_zero v ξ₂'⁻¹).mpr (Or.inr (by rw [CoupledAS.addVal_inv v hξ₂'_ne]; linarith)))
  obtain ⟨w, hw⟩ := hinv_wp
  -- Step 5: Set `u := z₀ - s⁻¹ + w` and verify `G(s, u) = s^p * ξ₂'⁻¹ ≠ 0`!
  let u : L := z₀ - s⁻¹ + w
  refine ⟨s, u, hs_ne, ?_⟩
  have hG_div : (s ^ p * (u ^ p - u) + π⁻¹ ^ 2 * s ^ (p + 1) - 2 * π⁻¹ * s ^ p + 1) = s ^ p * ξ₂'⁻¹ := by
    have hu_wp : (u + s⁻¹) ^ p - (u + s⁻¹) = -err + ξ₂'⁻¹ := by
      have hrew : u + s⁻¹ = z₀ + w := by dsimp only [u]; ring
      change wp p (u + s⁻¹) = -err + ξ₂'⁻¹
      rw [hrew, wp_add p z₀ w, hz₀, hw]
    have hu_exp : (u + s⁻¹) ^ p - (u + s⁻¹) = (u ^ p - u) + ((s⁻¹) ^ p - s⁻¹) := by
      rw [add_pow_char]; ring
    have hmain : (u ^ p - u) + (s / π ^ 2 - 2 * π⁻¹ + (s ^ p)⁻¹) = ξ₂'⁻¹ := by
      have hid : s / π ^ 2 + s⁻¹ - 2 * π⁻¹ = err := by
        have hs_ne' : s ≠ 0 := hs_ne
        dsimp only [err]; field_simp [hπ_ne, hs_ne']; ring
      rw [← inv_pow]
      linear_combination -hu_exp + hu_wp + hid
    have hsp_ne : s ^ p ≠ 0 := pow_ne_zero p hs_ne
    calc s ^ p * (u ^ p - u) + π⁻¹ ^ 2 * s ^ (p + 1) - 2 * π⁻¹ * s ^ p + 1
        = s ^ p * ((u ^ p - u) + (s / π ^ 2 - 2 * π⁻¹ + (s ^ p)⁻¹)) := by
          rw [pow_succ]; field_simp [hπ_ne, hs_ne, hsp_ne]; ring
      _ = s ^ p * ξ₂'⁻¹ := by rw [hmain]
  have hG_ne : s ^ p * (u ^ p - u) + π⁻¹ ^ 2 * s ^ (p + 1) - 2 * π⁻¹ * s ^ p + 1 ≠ 0 := by
    rw [hG_div]; exact mul_ne_zero (pow_ne_zero p hs_ne) (inv_ne_zero hξ₂'_ne)
  refine ⟨hG_ne, hs_div_as, ?_⟩
  have hquot : s ^ p / (s ^ p * (u ^ p - u) + π⁻¹ ^ 2 * s ^ (p + 1) - 2 * π⁻¹ * s ^ p + 1) = ξ₂' := by
    have hsp_ne : s ^ p ≠ 0 := pow_ne_zero p hs_ne
    rw [hG_div]; field_simp [hsp_ne, hξ₂'_ne]
  rwa [hquot]

/-- **THEOREM 4I.2 (Imperfect Valuation Obstruction on Bad-Reduction Elliptic Curve, ALL `p ≥ 2`!):**
Over ANY **imperfect** valued field `(L, v)` of char `p ≥ 2` with `hHensel` and `ℤ`-discrete valuation
(`∀ x ≠ 0, ∃ k : ℤ, addVal v x = k * addVal v π`, e.g. `L = 𝔽_p((π))`):
for ANY target `a ∈ L` NOT Artin-Schreier equivalent to any element of valuation `≥ -addVal v π`
(such as `a = π⁻ᵐ` for any `m ≥ 2` with `p ∤ m` in `𝔽_p((π))`), NO point `(s, u) ∈ L²` with `s ≠ 0, G_π(s, u) ≠ 0`
can simultaneously achieve `ASEq p (s / π²) a` AND `s^p / G_π(s, u) ∉ 𝒪_L + ℘(L)`!
This proves that `[PerfectRing L p]` is **strictly necessary** for Theorem 4I.1! -/
theorem rat2_bad_red_elliptic_imperfect_obstruction
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    {π : L} (hπ_ne : π ≠ 0) (hπ_lt : v π < 1)
    (hZval : ∀ x : L, x ≠ 0 → ∃ k : ℤ, addVal v x = (k : ℝ) * addVal v π)
    (a : L) (ha_obs : ¬ ∃ b : L, HasValGe v b (-(addVal v π)) ∧ ASEq p a b) :
    ∀ s u : L,
      let G : L := s ^ p * (u ^ p - u) + π⁻¹ ^ 2 * s ^ (p + 1) - 2 * π⁻¹ * s ^ p + 1
      s ≠ 0 → G ≠ 0 → ASEq p (s / π ^ 2) a →
      ∃ o : L, HasValGe v o 0 ∧ ASEq p (s ^ p / G) o := by
  intro s u G hs_ne hG_ne hsa
  have hp : p.Prime := Fact.out
  have hγ_pos : 0 < addVal v π := ((val_lt_one_iff_hasValGt_zero v π).mp hπ_lt).resolve_left hπ_ne
  by_contra hno
  -- `s^p / G ∉ 𝒪_L + ℘(L)` forces `addVal v (s^p / G) < 0`, hence `addVal v (G / s^p) > 0`!
  have hspG_ne : s ^ p / G ≠ 0 := div_ne_zero (pow_ne_zero p hs_ne) hG_ne
  have hspG_neg : addVal v (s ^ p / G) < 0 := by
    by_contra hnot; push Not at hnot
    exact hno ⟨s ^ p / G, Or.inr hnot, ⟨0, by dsimp only [wp]; simp [zero_pow hp.ne_zero]⟩⟩
  have hGsp_ne : G / s ^ p ≠ 0 := div_ne_zero hG_ne (pow_ne_zero p hs_ne)
  have hGsp_pos : 0 < addVal v (G / s ^ p) := by
    have hinv : G / s ^ p = (s ^ p / G)⁻¹ := by field_simp [pow_ne_zero p hs_ne, hG_ne]
    rw [hinv, CoupledAS.addVal_inv v hspG_ne]; linarith
  have hGsp_wp : InWP p (G / s ^ p) :=
    hHensel (G / s ^ p) ((val_lt_one_iff_hasValGt_zero v (G / s ^ p)).mpr (Or.inr hGsp_pos))
  obtain ⟨z, hz⟩ := hGsp_wp
  -- Algebraic identity: `G / s^p = (u + s⁻¹)^p - (u + s⁻¹) + (s / π² + s⁻¹ - 2 * π⁻¹)`!
  have hident : G / s ^ p = wp p (u + s⁻¹) + (s / π ^ 2 - (2 * π⁻¹ - s⁻¹)) := by
    dsimp only [wp, G]
    have h1 : (u + s⁻¹) ^ p = u ^ p + (s⁻¹) ^ p := add_pow_char u s⁻¹ p
    have hsp_ne : s ^ p ≠ 0 := pow_ne_zero p hs_ne
    rw [h1, inv_pow s p, inv_pow π 2, pow_succ]
    field_simp [hπ_ne, hs_ne, hsp_ne]; ring
  have h_as_swap : ASEq p (s / π ^ 2) (2 * π⁻¹ - s⁻¹) := by
    refine ⟨z - (u + s⁻¹), ?_⟩
    rw [wp_sub p z (u + s⁻¹), hz, hident]; ring
  obtain ⟨k, hk⟩ := hZval s hs_ne
  apply ha_obs
  by_cases hk1 : 1 ≤ k
  · refine ⟨s / π ^ 2, ?_, ?_⟩
    · right
      rw [div_eq_mul_inv, addVal_mul v hs_ne (inv_ne_zero (pow_ne_zero 2 hπ_ne)),
        CoupledAS.addVal_inv v (pow_ne_zero 2 hπ_ne), CoupledAS.addVal_pow v hπ_ne 2, hk]
      have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      push_cast; nlinarith
    · obtain ⟨w, hw⟩ := hsa
      refine ⟨-w, ?_⟩
      have hwn : wp p (-w) = -wp p w := by
        have h0 : wp p (0 - w) = wp p 0 - wp p w := wp_sub p 0 w
        have hw0 : wp p (0 : L) = 0 := by dsimp only [wp]; simp [zero_pow hp.ne_zero]
        simpa [hw0] using h0
      rw [hwn, hw]; ring
  · have hk_le1 : k ≤ 1 := by omega
    refine ⟨2 * π⁻¹ - s⁻¹, ?_, ?_⟩
    · have h2_ge : HasValGe v (2 * π⁻¹) (-(addVal v π)) := by
        have h2_int : HasValGe v (2 : L) 0 := by
          have h1 : HasValGe v (1 : L) 0 := Or.inr (le_of_eq (addVal_one v).symm)
          have h2 := CoupledAS.hasValGe_add v h1 h1
          have : (1 : L) + 1 = 2 := by ring
          rwa [this] at h2
        have hπinv : HasValGe v π⁻¹ (-(addVal v π)) :=
          Or.inr (le_of_eq (CoupledAS.addVal_inv v hπ_ne).symm)
        have hm := CoupledAS.hasValGe_mul v h2_int hπinv
        rwa [zero_add] at hm
      have hsinv_ge : HasValGe v s⁻¹ (-(addVal v π)) := by
        right; rw [CoupledAS.addVal_inv v hs_ne, hk]
        have hk_r : (k : ℝ) ≤ (1 : ℝ) := by exact_mod_cast hk_le1
        nlinarith
      exact CoupledAS.hasValGe_sub v h2_ge hsinv_ge
    · obtain ⟨w₁, hw₁⟩ := hsa
      obtain ⟨w₂, hw₂⟩ := h_as_swap
      refine ⟨w₂ - w₁, ?_⟩
      rw [wp_sub p w₂ w₁, hw₁, hw₂]; ring

end GlobalBivarWn

end MVLean.Research.LaurentDecidability.W9PerfectWnGlobalBivar
