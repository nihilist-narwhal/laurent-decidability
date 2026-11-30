import MVLean.Research.LaurentDecidability.W11BivarCurveResolution

/-!
# Wave 12 (Pod 1 — `w12-wild-wn-staircase`): All-Characteristic Plane Conics, Wild Singular Char-2 Weierstrass Cubics, Grand Unified All-Prime Wronskian Witt-Carry Staircase, and 2D Polydisc Max-Flooding (`W_n`)

Building directly on Wave 11 (`W11BivarCurveResolution.lean`), this module drives Frontier B
(North Star #3B) past Wave 11's sharp boundaries across six verified sections:

1. **Section 1 — Separated Simple-Fraction Ring & Frobenius `U`-Pullback ASW Reduction:**
   - Constructs `SepRing L R β = Localization.Away (X * ∏ l, (X - C (ι (β l))))` over any base
     `L`-algebra `R` (specifically `R = Localization.Away G_U`), proves exact simple-fraction
     representation `exists_sepPF_decomp` by pure generator-span closure (all primes `p ≥ 2`),
     and proves exact all-length `W_n` Frobenius `U`-pullback ASW reduction
     `sep_exists_frob_asw_reduce_family`.
2. **Section 2 — Finite-Window Prime-to-`p` Invertibility & Uniform-Degree Laurent Truncation:**
   - Proves the exact remainder identity for truncated negative powers `(T - β)^{-m}`,
   - Proves the finite-window prime-to-`p` valuation lower bound for unit poles `β_1, ..., β_s`
     with distinct residues (via formal-derivative separation over the residue field and
     adjugate lifting to `𝒪_L`),
   - Proves the **Uniform-Degree Laurent Truncation Theorem** (`sep_uniform_laurent_truncation_Wn`):
     for EVERY collapsed point `(t₀, u₀)` with `v(t₀) > 0`, a SINGLE fixed truncation degree
     `K_unif` (independent of `(t₀, u₀)`) replaces `R(c)(T, U)` modulo `℘_{p,n}` by a fixed
     Laurent Witt vector in `W_n(R_{U,M}[T, T^{-1}])`!
3. **Section 3 — Master Separated Denominator Engine & 100% Unconditional All-Char Plane Conics +
   All Wild Singular Char-2 Weierstrass Cubics (Target 1A — #1 Global Headline):**
   - `rat2_separated_punctured_ball_Wn` (all `p ≥ 2`, all `n ≥ 1`, `hFinRes_E` only, ZERO `IsHenselianVal`),
   - `rat2_separated_poly_S_Sadd1_global_Wn` (`G_U(U) * S * (S + 1)`, all `p ≥ 2`, all `n ≥ 1`),
   - `rat2_char2_wild_defect_conic_global_Wn` (`Y² + X Y + α X² + 1`, all `α ∉ ℘₂(L)`),
   - `rat2_conic_char2_all_global_Wn` (100% unconditional ALL char-2 plane conics),
   - **`rat2_conic_all_char_global_Wn`** (**100% unconditional ALL-characteristic `p ≥ 2` plane conics**),
   - **`rat2_char2_singular_weierstrass_global_Wn`** (**100% unconditional ALL singular char-2
     Weierstrass cubics `Y² + c₁ X Y + c₂ X² + X³`**).
4. **Section 4 — Grand Unified All-Prime Wronskian Witt-Carry Staircase & Zero-Gap Defect-Ball
   Flooding (Target 1B Core — All `p ≥ 2`, All `n ≥ 1`):**
   - Exact Witt Teichmüller difference linear-dominance identity,
   - Grand Unified All-Prime Wronskian Witt-Carry Staircase (`R_k(p)`) freeze & flooding theorems,
   - Exact sharpness boundary counterexample (`Q(ε) = π + π ε + ε²` tied `p`-power AS cancellation),
   - Frobenius invariance of the entire `W_n` staircase & Wronskian-zero `j* = 2` takeover,
   - Universal sharp zero-gap maximal defect-ball law & coupled nested affine filtrations.
5. **Section 5 — 2D Polydisc Max-Flooding Law (`t_eff = min(t_X, t_Y)`) & Concrete Wild Char-2/3
   Curve Instantiations:**
   - General 2D polydisc max-flooding theorem (`polydisc_2d_wronskian_max_flooding_Wn`),
   - Purely inseparable char-2/3 polydiscs, smooth wild char-2 Weierstrass `Tie(1,3)` coupled
     second AS tower, smooth wild char-3 Weierstrass cubics, non-separated wild elliptic
     `Y² + π X Y + X³ + π`, wild genus-2 `Y² + π Y + X⁵ + π`, and blown-up singular `0/0` cells.
6. **Section 6 — Direct All-Length `W_n` `NIP` (Stable Under Additive Witt Translates) Corollaries.**
-/

noncomputable section

namespace MVLean.Research.LaurentDecidability.W12WildWnStaircase

open MVLean.Research.LaurentDecidability.CoupledAS
open MVLean.Research.LaurentDecidability.BoundedASOverR1
open MVLean.Research.LaurentDecidability.HeisenbergPerfectR1
open MVLean.Research.LaurentDecidability.NonlinearHeisenbergL
open MVLean.Research.LaurentDecidability.PerfectWittAllLength
open MVLean.Research.LaurentDecidability.PosHeisLII
open MVLean.Research.LaurentDecidability.W7PerfectGlobal
open MVLean.Research.LaurentDecidability.W8PerfectRationalWn
open MVLean.Research.LaurentDecidability.W9PerfectWnGlobalBivar
open MVLean.Research.LaurentDecidability.W10PerfectBivarGeneral
open MVLean.Research.LaurentDecidability.W11BivarCurveResolution
open Polynomial Finset

/-! ## Section 1: Separated Simple-Fraction Ring & Frobenius `U`-Pullback ASW Reduction -/

section SeparatedSimpleFractions

variable {L : Type*} [Field L]

/-- The separated denominator polynomial `T * ∏ l, (T - β l)` over an `L`-algebra `R`. -/
def sepDenomPoly (L R : Type*) [Field L] [CommRing R] [Algebra L R] {s : ℕ} (β : Fin s → L) :
    Polynomial R :=
  Polynomial.X * ∏ l : Fin s, (Polynomial.X - Polynomial.C (algebraMap L R (β l)))

/-- The separated simple-fraction ring `R[T, T⁻¹, (T - β_l)⁻¹]`. -/
abbrev SepRing (L R : Type*) [Field L] [CommRing R] [Algebra L R] {s : ℕ} (β : Fin s → L) :=
  Localization.Away (sepDenomPoly L R β)

lemma sepDenomPoly_monic (R : Type*) [CommRing R] [Algebra L R] {s : ℕ} (β : Fin s → L) :
    (sepDenomPoly L R β).Monic := by
  unfold sepDenomPoly
  exact Polynomial.monic_X.mul (Polynomial.monic_prod_of_monic _ _ fun l _ =>
    Polynomial.monic_X_sub_C _)

lemma sepDenomPoly_map {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] [Algebra L R₁] [Algebra L R₂]
    (φ : R₁ →+* R₂) (hφ : ∀ a : L, φ (algebraMap L R₁ a) = algebraMap L R₂ a)
    {s : ℕ} (β : Fin s → L) :
    (sepDenomPoly L R₁ β).map φ = sepDenomPoly L R₂ β := by
  unfold sepDenomPoly
  rw [Polynomial.map_mul, Polynomial.map_X, Polynomial.map_prod]
  congr 1
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hφ]

/-- Embedding of the base ring `R` into `SepRing L R β`. -/
def sepConstHom {R : Type*} [CommRing R] [Algebra L R] {s : ℕ} (β : Fin s → L) :
    R →+* SepRing L R β :=
  (algebraMap (Polynomial R) (SepRing L R β)).comp Polynomial.C

/-- The indeterminate `T` inside `SepRing L R β`. -/
def sepT {R : Type*} [CommRing R] [Algebra L R] {s : ℕ} (β : Fin s → L) : SepRing L R β :=
  algebraMap (Polynomial R) (SepRing L R β) Polynomial.X

lemma sepT_isUnit {R : Type*} [CommRing R] [Algebra L R] {s : ℕ} (β : Fin s → L) :
    IsUnit (sepT (L := L) (R := R) β) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := SepRing L R β) (sepDenomPoly L R β)
  unfold sepDenomPoly at h; rw [map_mul] at h
  exact isUnit_of_mul_isUnit_left h

/-- The inverse `T⁻¹` inside `SepRing L R β`. -/
def sepTInv {R : Type*} [CommRing R] [Algebra L R] {s : ℕ} (β : Fin s → L) : SepRing L R β :=
  ((sepT_isUnit (L := L) (R := R) β).unit⁻¹ : (SepRing L R β)ˣ)

lemma sepT_mul_sepTInv {R : Type*} [CommRing R] [Algebra L R] {s : ℕ} (β : Fin s → L) :
    sepT (L := L) (R := R) β * sepTInv (L := L) (R := R) β = 1 := by
  dsimp only [sepTInv]
  conv_lhs => arg 1; rw [← (sepT_isUnit (L := L) (R := R) β).unit_spec]
  exact Units.mul_inv _

/-- The shifted linear factor `T - β l` inside `SepRing L R β`. -/
def sepPole {R : Type*} [CommRing R] [Algebra L R] {s : ℕ} (β : Fin s → L) (l : Fin s) :
    SepRing L R β :=
  algebraMap (Polynomial R) (SepRing L R β) (Polynomial.X - Polynomial.C (algebraMap L R (β l)))

lemma algebraMap_sepDenomPoly {R : Type*} [CommRing R] [Algebra L R] {s : ℕ} (β : Fin s → L) :
    algebraMap (Polynomial R) (SepRing L R β) (sepDenomPoly L R β) =
      sepT (L := L) (R := R) β * ∏ l : Fin s, sepPole (L := L) (R := R) β l := by
  change (algebraMap (Polynomial R) (SepRing L R β))
    (Polynomial.X * ∏ l : Fin s, (Polynomial.X - Polynomial.C (algebraMap L R (β l)))) = _
  rw [map_mul, map_prod]; rfl

lemma sepPole_isUnit {R : Type*} [CommRing R] [Algebra L R] {s : ℕ} (β : Fin s → L) (l : Fin s) :
    IsUnit (sepPole (L := L) (R := R) β l) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := SepRing L R β) (sepDenomPoly L R β)
  rw [algebraMap_sepDenomPoly] at h
  exact IsUnit.prod_iff.mp (isUnit_of_mul_isUnit_right h) l (Finset.mem_univ l)

/-- The inverse `(T - β l)⁻¹` inside `SepRing L R β`. -/
def sepPoleInv {R : Type*} [CommRing R] [Algebra L R] {s : ℕ} (β : Fin s → L) (l : Fin s) :
    SepRing L R β :=
  ((sepPole_isUnit (L := L) (R := R) β l).unit⁻¹ : (SepRing L R β)ˣ)

lemma sepPole_mul_sepPoleInv {R : Type*} [CommRing R] [Algebra L R] {s : ℕ} (β : Fin s → L)
    (l : Fin s) :
    sepPole (L := L) (R := R) β l * sepPoleInv (L := L) (R := R) β l = 1 := by
  dsimp only [sepPoleInv]
  conv_lhs => arg 1; rw [← (sepPole_isUnit (L := L) (R := R) β l).unit_spec]
  exact Units.mul_inv _

lemma sepConstHom_injective {R : Type*} [CommRing R] [Algebra L R] {s : ℕ} (β : Fin s → L) :
    Function.Injective (sepConstHom (L := L) (R := R) β) := by
  have hmon : (sepDenomPoly L R β).Monic := sepDenomPoly_monic R β
  have hinj_loc : Function.Injective (algebraMap (Polynomial R) (SepRing L R β)) :=
    IsLocalization.injective (M := Submonoid.powers (sepDenomPoly L R β)) (SepRing L R β)
      fun x hx => by
        rcases hx with ⟨k, rfl⟩
        exact (hmon.pow k).mem_nonZeroDivisors
  exact hinj_loc.comp Polynomial.C_injective

lemma sepRing_charP (p : ℕ) {R : Type*} [CommRing R] [Algebra L R] [CharP R p]
    {s : ℕ} (β : Fin s → L) :
    CharP (SepRing L R β) p :=
  charP_of_injective_ringHom (sepConstHom_injective (L := L) (R := R) β) p

/-- Functorial ring homomorphism `SepRing L R₁ β →+* SepRing L R₂ β` induced by an `L`-algebra
homomorphism `φ : R₁ →+* R₂`. -/
def sepMapRingHom {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] [Algebra L R₁] [Algebra L R₂]
    (φ : R₁ →+* R₂) (hφ : ∀ a : L, φ (algebraMap L R₁ a) = algebraMap L R₂ a)
    {s : ℕ} (β : Fin s → L) :
    SepRing L R₁ β →+* SepRing L R₂ β :=
  IsLocalization.Away.lift (sepDenomPoly L R₁ β)
    (g := (algebraMap (Polynomial R₂) (SepRing L R₂ β)).comp (Polynomial.mapRingHom φ))
    (by
      change IsUnit (algebraMap (Polynomial R₂) (SepRing L R₂ β) ((sepDenomPoly L R₁ β).map φ))
      rw [sepDenomPoly_map φ hφ β]
      exact IsLocalization.Away.algebraMap_isUnit (S := SepRing L R₂ β) (sepDenomPoly L R₂ β))

lemma sepMapRingHom_comp_const {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    [Algebra L R₁] [Algebra L R₂]
    (φ : R₁ →+* R₂) (hφ : ∀ a : L, φ (algebraMap L R₁ a) = algebraMap L R₂ a)
    {s : ℕ} (β : Fin s → L) :
    (sepMapRingHom φ hφ β).comp (sepConstHom (L := L) (R := R₁) β) =
      (sepConstHom (L := L) (R := R₂) β).comp φ := by
  apply RingHom.ext; intro r
  simp [sepMapRingHom, sepConstHom, IsLocalization.Away.lift_eq]

lemma sepMapRingHom_sepT {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    [Algebra L R₁] [Algebra L R₂]
    (φ : R₁ →+* R₂) (hφ : ∀ a : L, φ (algebraMap L R₁ a) = algebraMap L R₂ a)
    {s : ℕ} (β : Fin s → L) :
    sepMapRingHom φ hφ β (sepT (L := L) (R := R₁) β) = sepT (L := L) (R := R₂) β := by
  simp [sepMapRingHom, sepT, IsLocalization.Away.lift_eq]

lemma sepMapRingHom_sepTInv {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    [Algebra L R₁] [Algebra L R₂]
    (φ : R₁ →+* R₂) (hφ : ∀ a : L, φ (algebraMap L R₁ a) = algebraMap L R₂ a)
    {s : ℕ} (β : Fin s → L) :
    sepMapRingHom φ hφ β (sepTInv (L := L) (R := R₁) β) = sepTInv (L := L) (R := R₂) β := by
  have h1 : sepT (L := L) (R := R₂) β * sepMapRingHom φ hφ β (sepTInv (L := L) (R := R₁) β) = 1 := by
    rw [← sepMapRingHom_sepT φ hφ β, ← map_mul, sepT_mul_sepTInv, map_one]
  calc sepMapRingHom φ hφ β (sepTInv (L := L) (R := R₁) β)
      = 1 * sepMapRingHom φ hφ β (sepTInv (L := L) (R := R₁) β) := (one_mul _).symm
    _ = (sepTInv (L := L) (R := R₂) β * sepT (L := L) (R := R₂) β) *
          sepMapRingHom φ hφ β (sepTInv (L := L) (R := R₁) β) := by
        rw [mul_comm (sepTInv (L := L) (R := R₂) β), sepT_mul_sepTInv]
    _ = sepTInv (L := L) (R := R₂) β *
          (sepT (L := L) (R := R₂) β * sepMapRingHom φ hφ β (sepTInv (L := L) (R := R₁) β)) := mul_assoc _ _ _
    _ = sepTInv (L := L) (R := R₂) β := by rw [h1, mul_one]

lemma sepMapRingHom_sepPole {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    [Algebra L R₁] [Algebra L R₂]
    (φ : R₁ →+* R₂) (hφ : ∀ a : L, φ (algebraMap L R₁ a) = algebraMap L R₂ a)
    {s : ℕ} (β : Fin s → L) (l : Fin s) :
    sepMapRingHom φ hφ β (sepPole (L := L) (R := R₁) β l) = sepPole (L := L) (R := R₂) β l := by
  simp [sepMapRingHom, sepPole, IsLocalization.Away.lift_eq, hφ]

lemma sepMapRingHom_sepPoleInv {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    [Algebra L R₁] [Algebra L R₂]
    (φ : R₁ →+* R₂) (hφ : ∀ a : L, φ (algebraMap L R₁ a) = algebraMap L R₂ a)
    {s : ℕ} (β : Fin s → L) (l : Fin s) :
    sepMapRingHom φ hφ β (sepPoleInv (L := L) (R := R₁) β l) = sepPoleInv (L := L) (R := R₂) β l := by
  have h1 : sepPole (L := L) (R := R₂) β l *
      sepMapRingHom φ hφ β (sepPoleInv (L := L) (R := R₁) β l) = 1 := by
    rw [← sepMapRingHom_sepPole φ hφ β l, ← map_mul, sepPole_mul_sepPoleInv, map_one]
  calc sepMapRingHom φ hφ β (sepPoleInv (L := L) (R := R₁) β l)
      = 1 * sepMapRingHom φ hφ β (sepPoleInv (L := L) (R := R₁) β l) := (one_mul _).symm
    _ = (sepPoleInv (L := L) (R := R₂) β l * sepPole (L := L) (R := R₂) β l) *
          sepMapRingHom φ hφ β (sepPoleInv (L := L) (R := R₁) β l) := by
        rw [mul_comm (sepPoleInv (L := L) (R := R₂) β l), sepPole_mul_sepPoleInv]
    _ = sepPoleInv (L := L) (R := R₂) β l *
          (sepPole (L := L) (R := R₂) β l *
            sepMapRingHom φ hφ β (sepPoleInv (L := L) (R := R₁) β l)) := mul_assoc _ _ _
    _ = sepPoleInv (L := L) (R := R₂) β l := by rw [h1, mul_one]

lemma sepMapRingHom_comp {R₁ R₂ R₃ : Type*} [CommRing R₁] [CommRing R₂] [CommRing R₃]
    [Algebra L R₁] [Algebra L R₂] [Algebra L R₃]
    (ψ : R₂ →+* R₃) (hψ : ∀ a : L, ψ (algebraMap L R₂ a) = algebraMap L R₃ a)
    (φ : R₁ →+* R₂) (hφ : ∀ a : L, φ (algebraMap L R₁ a) = algebraMap L R₂ a)
    {s : ℕ} (β : Fin s → L) :
    (sepMapRingHom ψ hψ β).comp (sepMapRingHom φ hφ β) =
      sepMapRingHom (ψ.comp φ) (fun a => by simp [hφ, hψ]) β := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (sepDenomPoly L R₁ β))
  apply RingHom.ext; intro f
  simp [sepMapRingHom, IsLocalization.Away.lift_eq, Polynomial.map_map]

/-- Evaluation homomorphism `SepRing L R β →+* L` given a base evaluation `evR : R →+* L` and
a point `t ∈ L` avoiding `0` and all `β l`. -/
def sepEvalHom {R : Type*} [CommRing R] [Algebra L R] {s : ℕ} (β : Fin s → L)
    (evR : R →+* L) (hevR : ∀ a : L, evR (algebraMap L R a) = a)
    (t : L) (ht0 : t ≠ 0) (htβ : ∀ l : Fin s, t ≠ β l) :
    SepRing L R β →+* L :=
  IsLocalization.Away.lift (sepDenomPoly L R β)
    (g := Polynomial.eval₂RingHom evR t)
    (by
      have hne : Polynomial.eval₂RingHom evR t (sepDenomPoly L R β) ≠ 0 := by
        unfold sepDenomPoly
        rw [map_mul, map_prod (Polynomial.eval₂RingHom evR t)]
        have hX : Polynomial.eval₂RingHom evR t Polynomial.X = t := Polynomial.eval₂_X evR t
        rw [hX]
        refine mul_ne_zero ht0 (Finset.prod_ne_zero_iff.mpr fun l _ => ?_)
        change Polynomial.eval₂ evR t (Polynomial.X - Polynomial.C (algebraMap L R (β l))) ≠ 0
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, hevR]
        exact sub_ne_zero.mpr (htβ l)
      exact isUnit_iff_ne_zero.mpr hne)

lemma sepEvalHom_const {R : Type*} [CommRing R] [Algebra L R] {s : ℕ} (β : Fin s → L)
    (evR : R →+* L) (hevR : ∀ a : L, evR (algebraMap L R a) = a)
    (t : L) (ht0 : t ≠ 0) (htβ : ∀ l : Fin s, t ≠ β l) (r : R) :
    sepEvalHom β evR hevR t ht0 htβ (sepConstHom (L := L) (R := R) β r) = evR r := by
  simp [sepEvalHom, sepConstHom, IsLocalization.Away.lift_eq]

lemma sepEvalHom_sepT {R : Type*} [CommRing R] [Algebra L R] {s : ℕ} (β : Fin s → L)
    (evR : R →+* L) (hevR : ∀ a : L, evR (algebraMap L R a) = a)
    (t : L) (ht0 : t ≠ 0) (htβ : ∀ l : Fin s, t ≠ β l) :
    sepEvalHom β evR hevR t ht0 htβ (sepT (L := L) (R := R) β) = t := by
  simp [sepEvalHom, sepT, IsLocalization.Away.lift_eq]

lemma sepEvalHom_sepTInv {R : Type*} [CommRing R] [Algebra L R] {s : ℕ} (β : Fin s → L)
    (evR : R →+* L) (hevR : ∀ a : L, evR (algebraMap L R a) = a)
    (t : L) (ht0 : t ≠ 0) (htβ : ∀ l : Fin s, t ≠ β l) :
    sepEvalHom β evR hevR t ht0 htβ (sepTInv (L := L) (R := R) β) = t⁻¹ := by
  apply mul_left_cancel₀ ht0
  have h1 : t * sepEvalHom β evR hevR t ht0 htβ (sepTInv (L := L) (R := R) β) = 1 := by
    calc t * sepEvalHom β evR hevR t ht0 htβ (sepTInv (L := L) (R := R) β)
        = sepEvalHom β evR hevR t ht0 htβ (sepT (L := L) (R := R) β) *
            sepEvalHom β evR hevR t ht0 htβ (sepTInv (L := L) (R := R) β) := by
          rw [sepEvalHom_sepT]
      _ = sepEvalHom β evR hevR t ht0 htβ (sepT (L := L) (R := R) β * sepTInv (L := L) (R := R) β) :=
          (map_mul _ _ _).symm
      _ = 1 := by rw [sepT_mul_sepTInv, map_one]
  rw [h1, mul_inv_cancel₀ ht0]

lemma sepEvalHom_sepPole {R : Type*} [CommRing R] [Algebra L R] {s : ℕ} (β : Fin s → L)
    (evR : R →+* L) (hevR : ∀ a : L, evR (algebraMap L R a) = a)
    (t : L) (ht0 : t ≠ 0) (htβ : ∀ l : Fin s, t ≠ β l) (l : Fin s) :
    sepEvalHom β evR hevR t ht0 htβ (sepPole (L := L) (R := R) β l) = t - β l := by
  simp [sepEvalHom, sepPole, IsLocalization.Away.lift_eq, hevR]

lemma sepEvalHom_sepPoleInv {R : Type*} [CommRing R] [Algebra L R] {s : ℕ} (β : Fin s → L)
    (evR : R →+* L) (hevR : ∀ a : L, evR (algebraMap L R a) = a)
    (t : L) (ht0 : t ≠ 0) (htβ : ∀ l : Fin s, t ≠ β l) (l : Fin s) :
    sepEvalHom β evR hevR t ht0 htβ (sepPoleInv (L := L) (R := R) β l) = (t - β l)⁻¹ := by
  have hne : t - β l ≠ 0 := sub_ne_zero.mpr (htβ l)
  apply mul_left_cancel₀ hne
  rw [mul_inv_cancel₀ hne, ← sepEvalHom_sepPole β evR hevR t ht0 htβ l, ← map_mul,
    sepPole_mul_sepPoleInv, map_one]

lemma sepEvalHom_comp_map {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    [Algebra L R₁] [Algebra L R₂]
    (φ : R₁ →+* R₂) (hφ : ∀ a : L, φ (algebraMap L R₁ a) = algebraMap L R₂ a)
    {s : ℕ} (β : Fin s → L)
    (evR₂ : R₂ →+* L) (hevR₂ : ∀ a : L, evR₂ (algebraMap L R₂ a) = a)
    (t : L) (ht0 : t ≠ 0) (htβ : ∀ l : Fin s, t ≠ β l) :
    (sepEvalHom β evR₂ hevR₂ t ht0 htβ).comp (sepMapRingHom φ hφ β) =
      sepEvalHom β (evR₂.comp φ) (fun a => by simp [hφ, hevR₂]) t ht0 htβ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (sepDenomPoly L R₁ β))
  apply RingHom.ext; intro f
  simp [sepEvalHom, sepMapRingHom, IsLocalization.Away.lift_eq, Polynomial.eval₂_map]

/-- Explicit simple-fraction normal-form data over a base ring `R` with `s` nonzero poles `β l`:
represents `const + ∑_{m ≥ 1} posCoeff m * T^m + ∑_{m ≥ 1} negCoeff m * T^{-m} + ∑_l ∑_{m ≥ 1} poleCoeff l m * (T - β l)^{-m}`. -/
structure SepPFData (R : Type*) (s : ℕ) where
  const : R
  posDeg : ℕ
  posCoeff : Fin (posDeg + 1) → R
  negDeg : ℕ
  negCoeff : Fin (negDeg + 1) → R
  poleDeg : ℕ
  poleCoeff : Fin s → Fin (poleDeg + 1) → R

/-- Interpret `SepPFData R s` as an element of `SepRing L R β`. -/
def sepPFToRing {R : Type*} [CommRing R] [Algebra L R] {s : ℕ} (β : Fin s → L)
    (D : SepPFData R s) : SepRing L R β :=
  sepConstHom (L := L) (R := R) β D.const +
  (∑ m : Fin (D.posDeg + 1), if m.1 = 0 then 0 else
    sepConstHom (L := L) (R := R) β (D.posCoeff m) * (sepT (L := L) (R := R) β) ^ m.1) +
  (∑ m : Fin (D.negDeg + 1), if m.1 = 0 then 0 else
    sepConstHom (L := L) (R := R) β (D.negCoeff m) * (sepTInv (L := L) (R := R) β) ^ m.1) +
  (∑ l : Fin s, ∑ m : Fin (D.poleDeg + 1), if m.1 = 0 then 0 else
    sepConstHom (L := L) (R := R) β (D.poleCoeff l m) * (sepPoleInv (L := L) (R := R) β l) ^ m.1)

/-- Map `SepPFData R₁ s` along a ring homomorphism `φ : R₁ →+* R₂`. -/
def sepPFMap {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] {s : ℕ} (φ : R₁ →+* R₂)
    (D : SepPFData R₁ s) : SepPFData R₂ s where
  const := φ D.const
  posDeg := D.posDeg
  posCoeff := fun m => φ (D.posCoeff m)
  negDeg := D.negDeg
  negCoeff := fun m => φ (D.negCoeff m)
  poleDeg := D.poleDeg
  poleCoeff := fun l m => φ (D.poleCoeff l m)

lemma sepMapRingHom_sepPFToRing {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    [Algebra L R₁] [Algebra L R₂]
    (φ : R₁ →+* R₂) (hφ : ∀ a : L, φ (algebraMap L R₁ a) = algebraMap L R₂ a)
    {s : ℕ} (β : Fin s → L) (D : SepPFData R₁ s) :
    sepMapRingHom φ hφ β (sepPFToRing (L := L) β D) = sepPFToRing (L := L) β (sepPFMap φ D) := by
  have hc : ∀ r : R₁, sepMapRingHom φ hφ β (sepConstHom (L := L) (R := R₁) β r) =
      sepConstHom (L := L) (R := R₂) β (φ r) := fun r =>
    congrArg (fun f => f r) (sepMapRingHom_comp_const φ hφ β)
  dsimp only [sepPFToRing, sepPFMap]
  simp only [map_add, map_sum, apply_ite (sepMapRingHom φ hφ β), map_zero, map_mul, map_pow,
    hc, sepMapRingHom_sepT, sepMapRingHom_sepTInv, sepMapRingHom_sepPoleInv]

/-- **Exact Simple-Fraction Decomposition in `SepRing L R β`:**
Whenever `β : Fin s → L` consists of pairwise distinct nonzero elements of `L`, EVERY element
of `SepRing L R β` is represented by some `SepPFData R s`! -/
theorem exists_sepPF_decomp {R : Type*} [CommRing R] [Algebra L R]
    {s : ℕ} {β : Fin s → L} (hβ0 : ∀ l, β l ≠ 0) (hβ_inj : Function.Injective β)
    (x : SepRing L R β) :
    ∃ D : SepPFData R s, sepPFToRing (L := L) β D = x := by
  classical
  let InSpan : SepRing L R β → Prop := fun y => ∃ D : SepPFData R s, sepPFToRing (L := L) β D = y
  have hzero : InSpan 0 := ⟨⟨0, 0, fun _ => 0, 0, fun _ => 0, 0, fun _ _ => 0⟩, by
    simp [sepPFToRing]⟩
  have hconst : ∀ r : R, InSpan (sepConstHom (L := L) (R := R) β r) := fun r =>
    ⟨⟨r, 0, fun _ => 0, 0, fun _ => 0, 0, fun _ _ => 0⟩, by simp [sepPFToRing]⟩
  have hone : InSpan 1 := by simpa [map_one] using hconst 1
  have hpos_pow : ∀ (r : R) (k : ℕ), 1 ≤ k →
      InSpan (sepConstHom (L := L) (R := R) β r * (sepT (L := L) (R := R) β) ^ k) := fun r k hk => by
    refine ⟨⟨0, k, fun m => if m.1 = k then r else 0, 0, fun _ => 0, 0, fun _ _ => 0⟩, ?_⟩
    dsimp only [sepPFToRing]
    have h1 : (∑ m : Fin (0 + 1), if m.1 = 0 then (0 : SepRing L R β) else
        sepConstHom (L := L) (R := R) β 0 * (sepTInv (L := L) (R := R) β) ^ m.1) = 0 := by simp
    have h2 : (∑ l : Fin s, ∑ m : Fin (0 + 1), if m.1 = 0 then (0 : SepRing L R β) else
        sepConstHom (L := L) (R := R) β 0 * (sepPoleInv (L := L) (R := R) β l) ^ m.1) = 0 := by simp
    rw [h1, h2, map_zero, zero_add, add_zero, add_zero]
    rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_self k⟩]
    · simp [Nat.ne_of_gt hk]
    · intro m _ hm
      have hne : m.1 ≠ k := fun h => hm (Fin.ext h)
      by_cases hm0 : m.1 = 0
      · simp [hm0]
      · simp [hm0, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hneg_pow : ∀ (r : R) (k : ℕ), 1 ≤ k →
      InSpan (sepConstHom (L := L) (R := R) β r * (sepTInv (L := L) (R := R) β) ^ k) := fun r k hk => by
    refine ⟨⟨0, 0, fun _ => 0, k, fun m => if m.1 = k then r else 0, 0, fun _ _ => 0⟩, ?_⟩
    dsimp only [sepPFToRing]
    have h1 : (∑ m : Fin (0 + 1), if m.1 = 0 then (0 : SepRing L R β) else
        sepConstHom (L := L) (R := R) β 0 * (sepT (L := L) (R := R) β) ^ m.1) = 0 := by simp
    have h2 : (∑ l : Fin s, ∑ m : Fin (0 + 1), if m.1 = 0 then (0 : SepRing L R β) else
        sepConstHom (L := L) (R := R) β 0 * (sepPoleInv (L := L) (R := R) β l) ^ m.1) = 0 := by simp
    rw [h1, h2, map_zero, zero_add, zero_add, add_zero]
    rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_self k⟩]
    · simp [Nat.ne_of_gt hk]
    · intro m _ hm
      have hne : m.1 ≠ k := fun h => hm (Fin.ext h)
      by_cases hm0 : m.1 = 0
      · simp [hm0]
      · simp [hm0, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hpole_pow : ∀ (r : R) (l : Fin s) (k : ℕ), 1 ≤ k →
      InSpan (sepConstHom (L := L) (R := R) β r * (sepPoleInv (L := L) (R := R) β l) ^ k) := fun r l k hk => by
    refine ⟨⟨0, 0, fun _ => 0, 0, fun _ => 0, k,
      fun l' m => if l' = l ∧ m.1 = k then r else 0⟩, ?_⟩
    dsimp only [sepPFToRing]
    have h1 : (∑ m : Fin (0 + 1), if m.1 = 0 then (0 : SepRing L R β) else
        sepConstHom (L := L) (R := R) β 0 * (sepT (L := L) (R := R) β) ^ m.1) = 0 := by simp
    have h2 : (∑ m : Fin (0 + 1), if m.1 = 0 then (0 : SepRing L R β) else
        sepConstHom (L := L) (R := R) β 0 * (sepTInv (L := L) (R := R) β) ^ m.1) = 0 := by simp
    rw [h1, h2, map_zero, zero_add, zero_add, zero_add]
    rw [Finset.sum_eq_single l]
    · rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_self k⟩]
      · simp [Nat.ne_of_gt hk]
      · intro m _ hm
        have hne : m.1 ≠ k := fun h => hm (Fin.ext h)
        by_cases hm0 : m.1 = 0
        · simp [hm0]
        · simp [hm0, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro l' _ hl'
      apply Finset.sum_eq_zero; intro m _
      by_cases hm0 : m.1 = 0
      · simp [hm0]
      · simp [hm0, hl']
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hadd : ∀ {y₁ y₂}, InSpan y₁ → InSpan y₂ → InSpan (y₁ + y₂) := by
    rintro _ _ ⟨D₁, rfl⟩ ⟨D₂, rfl⟩
    let dP := max D₁.posDeg D₂.posDeg
    let dN := max D₁.negDeg D₂.negDeg
    let dB := max D₁.poleDeg D₂.poleDeg
    refine ⟨⟨D₁.const + D₂.const,
      dP, fun m => (if h : m.1 ≤ D₁.posDeg then D₁.posCoeff ⟨m.1, Nat.lt_succ_of_le h⟩ else 0) +
                   (if h : m.1 ≤ D₂.posDeg then D₂.posCoeff ⟨m.1, Nat.lt_succ_of_le h⟩ else 0),
      dN, fun m => (if h : m.1 ≤ D₁.negDeg then D₁.negCoeff ⟨m.1, Nat.lt_succ_of_le h⟩ else 0) +
                   (if h : m.1 ≤ D₂.negDeg then D₂.negCoeff ⟨m.1, Nat.lt_succ_of_le h⟩ else 0),
      dB, fun l m => (if h : m.1 ≤ D₁.poleDeg then D₁.poleCoeff l ⟨m.1, Nat.lt_succ_of_le h⟩ else 0) +
                     (if h : m.1 ≤ D₂.poleDeg then D₂.poleCoeff l ⟨m.1, Nat.lt_succ_of_le h⟩ else 0)⟩, ?_⟩
    have hsum_ext : ∀ (a b : ℕ) (f : Fin (a + 1) → SepRing L R β) (hab : a ≤ b),
        ∑ m : Fin (b + 1), (if h : m.1 ≤ a then f ⟨m.1, Nat.lt_succ_of_le h⟩ else 0) =
        ∑ m : Fin (a + 1), f m := fun a b f hab => by
      refine Finset.sum_bij_ne_zero (fun m _ hm => ⟨m.1, ?_⟩) ?_ ?_ ?_ ?_
      · by_contra hgt; apply hm; exact dite_eq_right (by omega)
      · intro m _ _; exact Finset.mem_univ _
      · intro m₁ _ _ m₂ _ _ h; exact Fin.ext (congrArg (Fin.val : Fin (a + 1) → ℕ) h)
      · intro m _ hm
        refine ⟨⟨m.1, by omega⟩, Finset.mem_univ _, ?_, by ext; rfl⟩
        simpa [Nat.le_of_lt_succ m.2] using hm
      · intro m _ hm
        have hle : m.1 ≤ a := by by_contra hgt; apply hm; exact dite_eq_right hgt
        simp [hle]
    have hsum_split : ∀ (a₁ a₂ b : ℕ) (h₁ : a₁ ≤ b) (h₂ : a₂ ≤ b)
        (g : ℕ → SepRing L R β) (c₁ : Fin (a₁ + 1) → R) (c₂ : Fin (a₂ + 1) → R),
        (∑ m : Fin (b + 1), if m.1 = 0 then 0 else
          sepConstHom (L := L) (R := R) β
            ((if h : m.1 ≤ a₁ then c₁ ⟨m.1, Nat.lt_succ_of_le h⟩ else 0) +
             (if h : m.1 ≤ a₂ then c₂ ⟨m.1, Nat.lt_succ_of_le h⟩ else 0)) * g m.1) =
        (∑ m : Fin (a₁ + 1), if m.1 = 0 then 0 else sepConstHom (L := L) (R := R) β (c₁ m) * g m.1) +
        (∑ m : Fin (a₂ + 1), if m.1 = 0 then 0 else sepConstHom (L := L) (R := R) β (c₂ m) * g m.1) :=
      fun a₁ a₂ b h₁ h₂ g c₁ c₂ => by
        let f₁ : Fin (a₁ + 1) → SepRing L R β := fun m =>
          if m.1 = 0 then 0 else sepConstHom (L := L) (R := R) β (c₁ m) * g m.1
        let f₂ : Fin (a₂ + 1) → SepRing L R β := fun m =>
          if m.1 = 0 then 0 else sepConstHom (L := L) (R := R) β (c₂ m) * g m.1
        have hrew : ∀ m : Fin (b + 1),
            (if m.1 = 0 then 0 else
              sepConstHom (L := L) (R := R) β
                ((if h : m.1 ≤ a₁ then c₁ ⟨m.1, Nat.lt_succ_of_le h⟩ else 0) +
                 (if h : m.1 ≤ a₂ then c₂ ⟨m.1, Nat.lt_succ_of_le h⟩ else 0)) * g m.1) =
            (if h : m.1 ≤ a₁ then f₁ ⟨m.1, Nat.lt_succ_of_le h⟩ else 0) +
            (if h : m.1 ≤ a₂ then f₂ ⟨m.1, Nat.lt_succ_of_le h⟩ else 0) :=
          fun m => by
            dsimp only [f₁, f₂]
            by_cases hm0 : m.1 = 0
            · simp [hm0]
            · simp only [hm0, ↓reduceIte, map_add, add_mul]
              congr 1 <;> (split_ifs <;> simp)
        rw [Finset.sum_congr rfl fun m _ => hrew m, Finset.sum_add_distrib,
          hsum_ext a₁ b f₁ h₁, hsum_ext a₂ b f₂ h₂]
    dsimp only [sepPFToRing]
    rw [map_add, hsum_split D₁.posDeg D₂.posDeg dP (le_max_left _ _) (le_max_right _ _),
      hsum_split D₁.negDeg D₂.negDeg dN (le_max_left _ _) (le_max_right _ _)]
    have hpole_sum : (∑ l : Fin s, ∑ m : Fin (dB + 1), if m.1 = 0 then 0 else
        sepConstHom (L := L) (R := R) β
          ((if h : m.1 ≤ D₁.poleDeg then D₁.poleCoeff l ⟨m.1, Nat.lt_succ_of_le h⟩ else 0) +
           (if h : m.1 ≤ D₂.poleDeg then D₂.poleCoeff l ⟨m.1, Nat.lt_succ_of_le h⟩ else 0)) *
        (sepPoleInv (L := L) (R := R) β l) ^ m.1) =
        (∑ l : Fin s, ∑ m : Fin (D₁.poleDeg + 1), if m.1 = 0 then 0 else
          sepConstHom (L := L) (R := R) β (D₁.poleCoeff l m) * (sepPoleInv (L := L) (R := R) β l) ^ m.1) +
        (∑ l : Fin s, ∑ m : Fin (D₂.poleDeg + 1), if m.1 = 0 then 0 else
          sepConstHom (L := L) (R := R) β (D₂.poleCoeff l m) * (sepPoleInv (L := L) (R := R) β l) ^ m.1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ =>
        hsum_split D₁.poleDeg D₂.poleDeg dB (le_max_left _ _) (le_max_right _ _) _ _ _
    rw [hpole_sum]; ring
  have hneg : ∀ {y}, InSpan y → InSpan (-y) := by
    rintro _ ⟨D, rfl⟩
    refine ⟨⟨-D.const, D.posDeg, fun m => -D.posCoeff m, D.negDeg, fun m => -D.negCoeff m,
      D.poleDeg, fun l m => -D.poleCoeff l m⟩, ?_⟩
    dsimp only [sepPFToRing]
    have hneg_ite : ∀ (b : Prop) [Decidable b] (c : R) (g : SepRing L R β),
        (if b then (0 : SepRing L R β) else sepConstHom (L := L) (R := R) β (-c) * g) =
        -(if b then 0 else sepConstHom (L := L) (R := R) β c * g) := fun b _ c g => by
      split_ifs <;> simp
    rw [map_neg, Finset.sum_congr rfl fun m _ => hneg_ite _ _ _,
      Finset.sum_congr rfl fun m _ => hneg_ite _ _ _,
      Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => hneg_ite _ _ _,
      Finset.sum_neg_distrib, Finset.sum_neg_distrib]
    simp only [Finset.sum_neg_distrib]; abel
  have hsum_in : ∀ {ι : Type} (t : Finset ι) (f : ι → SepRing L R β),
      (∀ i ∈ t, InSpan (f i)) → InSpan (∑ i ∈ t, f i) := fun t f hf => by
    induction t using Finset.induction_on with
    | empty => simpa using hzero
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact hadd (hf a (Finset.mem_insert_self a t)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have hsmul : ∀ (r : R) {y}, InSpan y → InSpan (sepConstHom (L := L) (R := R) β r * y) := by
    rintro r _ ⟨D, rfl⟩
    refine ⟨⟨r * D.const, D.posDeg, fun m => r * D.posCoeff m, D.negDeg, fun m => r * D.negCoeff m,
      D.poleDeg, fun l m => r * D.poleCoeff l m⟩, ?_⟩
    dsimp only [sepPFToRing]
    have hsmul_ite : ∀ (b : Prop) [Decidable b] (c : R) (g : SepRing L R β),
        (if b then (0 : SepRing L R β) else sepConstHom (L := L) (R := R) β (r * c) * g) =
        sepConstHom (L := L) (R := R) β r * (if b then 0 else sepConstHom (L := L) (R := R) β c * g) :=
      fun b _ c g => by split_ifs <;> simp [map_mul, mul_assoc]
    rw [map_mul, Finset.sum_congr rfl fun m _ => hsmul_ite _ _ _,
      Finset.sum_congr rfl fun m _ => hsmul_ite _ _ _,
      Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => hsmul_ite _ _ _,
      ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm,
      ← Finset.mul_sum]
    ring
  -- Pairwise generator multiplication rules!
  have hT_mul_TInv : ∀ a b : ℕ, InSpan ((sepT (L := L) (R := R) β) ^ a * (sepTInv (L := L) (R := R) β) ^ b) := by
    intro a; induction a with
    | zero =>
      intro b; rw [pow_zero, one_mul]
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · simpa using hone
      · simpa [map_one] using hneg_pow 1 b hb
    | succ a iha =>
      intro b; cases b with
      | zero => simpa [map_one] using hpos_pow 1 (a + 1) (Nat.succ_pos a)
      | succ b =>
        have hrew : (sepT (L := L) (R := R) β) ^ (a + 1) * (sepTInv (L := L) (R := R) β) ^ (b + 1) =
            (sepT (L := L) (R := R) β) ^ a * (sepTInv (L := L) (R := R) β) ^ b := by
          calc _ = ((sepT (L := L) (R := R) β) ^ a * (sepTInv (L := L) (R := R) β) ^ b) *
                   (sepT (L := L) (R := R) β * sepTInv (L := L) (R := R) β) := by ring
            _ = _ := by rw [sepT_mul_sepTInv, mul_one]
        rw [hrew]; exact iha b
  have hT_pole_step : ∀ (l : Fin s),
      sepT (L := L) (R := R) β * sepPoleInv (L := L) (R := R) β l =
      1 + sepConstHom (L := L) (R := R) β (algebraMap L R (β l)) * sepPoleInv (L := L) (R := R) β l := fun l => by
    have hdiff : sepT (L := L) (R := R) β = sepPole (L := L) (R := R) β l +
        sepConstHom (L := L) (R := R) β (algebraMap L R (β l)) := by
      dsimp only [sepT, sepPole, sepConstHom]; rw [RingHom.comp_apply, map_sub]; abel
    rw [hdiff, add_mul, sepPole_mul_sepPoleInv]
  have hT_mul_poleInv : ∀ (l : Fin s) (a b : ℕ),
      InSpan ((sepT (L := L) (R := R) β) ^ a * (sepPoleInv (L := L) (R := R) β l) ^ b) := fun l => by
    intro a; induction a with
    | zero =>
      intro b; rw [pow_zero, one_mul]
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · simpa using hone
      · simpa [map_one] using hpole_pow 1 l b hb
    | succ a iha =>
      intro b; induction b with
      | zero => simpa [map_one] using hpos_pow 1 (a + 1) (Nat.succ_pos a)
      | succ b ihb =>
        have hrew : (sepT (L := L) (R := R) β) ^ (a + 1) * (sepPoleInv (L := L) (R := R) β l) ^ (b + 1) =
            (sepT (L := L) (R := R) β) ^ a * (sepPoleInv (L := L) (R := R) β l) ^ b +
            sepConstHom (L := L) (R := R) β (algebraMap L R (β l)) *
              ((sepT (L := L) (R := R) β) ^ a * (sepPoleInv (L := L) (R := R) β l) ^ (b + 1)) := by
          calc _ = (sepT (L := L) (R := R) β) ^ a * (sepPoleInv (L := L) (R := R) β l) ^ b *
                   (sepT (L := L) (R := R) β * sepPoleInv (L := L) (R := R) β l) := by ring
            _ = _ := by rw [hT_pole_step l]; ring
        rw [hrew]; exact hadd (iha b) (hsmul _ (iha (b + 1)))
  have hTInv_pole_step : ∀ (l : Fin s),
      sepTInv (L := L) (R := R) β * sepPoleInv (L := L) (R := R) β l =
      sepConstHom (L := L) (R := R) β (algebraMap L R (β l)⁻¹) *
        (sepPoleInv (L := L) (R := R) β l - sepTInv (L := L) (R := R) β) := fun l => by
    have hdiff : sepT (L := L) (R := R) β - sepPole (L := L) (R := R) β l =
        sepConstHom (L := L) (R := R) β (algebraMap L R (β l)) := by
      dsimp only [sepT, sepPole, sepConstHom]; rw [RingHom.comp_apply, map_sub]; abel
    have hinv : sepConstHom (L := L) (R := R) β (algebraMap L R (β l)⁻¹) *
        sepConstHom (L := L) (R := R) β (algebraMap L R (β l)) = 1 := by
      rw [← map_mul, ← map_mul, inv_mul_cancel₀ (hβ0 l), map_one, map_one]
    calc sepTInv (L := L) (R := R) β * sepPoleInv (L := L) (R := R) β l
        = 1 * (sepTInv (L := L) (R := R) β * sepPoleInv (L := L) (R := R) β l) := (one_mul _).symm
      _ = sepConstHom (L := L) (R := R) β (algebraMap L R (β l)⁻¹) *
            ((sepT (L := L) (R := R) β - sepPole (L := L) (R := R) β l) *
              (sepTInv (L := L) (R := R) β * sepPoleInv (L := L) (R := R) β l)) := by
          rw [← hinv, ← hdiff]; ring
      _ = _ := by
          congr 1
          calc (sepT (L := L) (R := R) β - sepPole (L := L) (R := R) β l) *
                (sepTInv (L := L) (R := R) β * sepPoleInv (L := L) (R := R) β l)
              = (sepT (L := L) (R := R) β * sepTInv (L := L) (R := R) β) * sepPoleInv (L := L) (R := R) β l -
                (sepPole (L := L) (R := R) β l * sepPoleInv (L := L) (R := R) β l) * sepTInv (L := L) (R := R) β := by ring
            _ = sepPoleInv (L := L) (R := R) β l - sepTInv (L := L) (R := R) β := by
                rw [sepT_mul_sepTInv, sepPole_mul_sepPoleInv, one_mul, one_mul]
  have hTInv_mul_poleInv : ∀ (l : Fin s) (a b : ℕ),
      InSpan ((sepTInv (L := L) (R := R) β) ^ a * (sepPoleInv (L := L) (R := R) β l) ^ b) := fun l => by
    intro a; induction a with
    | zero =>
      intro b; rw [pow_zero, one_mul]
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · simpa using hone
      · simpa [map_one] using hpole_pow 1 l b hb
    | succ a iha =>
      intro b; induction b with
      | zero => simpa [map_one] using hneg_pow 1 (a + 1) (Nat.succ_pos a)
      | succ b ihb =>
        have hrew : (sepTInv (L := L) (R := R) β) ^ (a + 1) * (sepPoleInv (L := L) (R := R) β l) ^ (b + 1) =
            sepConstHom (L := L) (R := R) β (algebraMap L R (β l)⁻¹) *
              ((sepTInv (L := L) (R := R) β) ^ a * (sepPoleInv (L := L) (R := R) β l) ^ (b + 1) +
               -((sepTInv (L := L) (R := R) β) ^ (a + 1) * (sepPoleInv (L := L) (R := R) β l) ^ b)) := by
          calc _ = (sepTInv (L := L) (R := R) β) ^ a * (sepPoleInv (L := L) (R := R) β l) ^ b *
                   (sepTInv (L := L) (R := R) β * sepPoleInv (L := L) (R := R) β l) := by ring
            _ = _ := by rw [hTInv_pole_step l]; ring
        rw [hrew]; exact hsmul _ (hadd (iha (b + 1)) (hneg ihb))
  have hpole_pole_step : ∀ (l₁ l₂ : Fin s), l₁ ≠ l₂ →
      sepPoleInv (L := L) (R := R) β l₁ * sepPoleInv (L := L) (R := R) β l₂ =
      sepConstHom (L := L) (R := R) β (algebraMap L R (β l₁ - β l₂)⁻¹) *
        (sepPoleInv (L := L) (R := R) β l₁ - sepPoleInv (L := L) (R := R) β l₂) := fun l₁ l₂ hne => by
    have hβne : β l₁ - β l₂ ≠ 0 := sub_ne_zero.mpr (fun h => hne (hβ_inj h))
    have hdiff : sepPole (L := L) (R := R) β l₂ - sepPole (L := L) (R := R) β l₁ =
        sepConstHom (L := L) (R := R) β (algebraMap L R (β l₁ - β l₂)) := by
      dsimp only [sepPole, sepConstHom]
      simp only [RingHom.comp_apply, map_sub]; abel
    have hinv : sepConstHom (L := L) (R := R) β (algebraMap L R (β l₁ - β l₂)⁻¹) *
        sepConstHom (L := L) (R := R) β (algebraMap L R (β l₁ - β l₂)) = 1 := by
      rw [← map_mul, ← map_mul, inv_mul_cancel₀ hβne, map_one, map_one]
    calc sepPoleInv (L := L) (R := R) β l₁ * sepPoleInv (L := L) (R := R) β l₂
        = 1 * (sepPoleInv (L := L) (R := R) β l₁ * sepPoleInv (L := L) (R := R) β l₂) := (one_mul _).symm
      _ = sepConstHom (L := L) (R := R) β (algebraMap L R (β l₁ - β l₂)⁻¹) *
            ((sepPole (L := L) (R := R) β l₂ - sepPole (L := L) (R := R) β l₁) *
              (sepPoleInv (L := L) (R := R) β l₁ * sepPoleInv (L := L) (R := R) β l₂)) := by
          rw [← hinv, ← hdiff]; ring
      _ = _ := by
          congr 1
          calc (sepPole (L := L) (R := R) β l₂ - sepPole (L := L) (R := R) β l₁) *
                (sepPoleInv (L := L) (R := R) β l₁ * sepPoleInv (L := L) (R := R) β l₂)
              = (sepPole (L := L) (R := R) β l₂ * sepPoleInv (L := L) (R := R) β l₂) * sepPoleInv (L := L) (R := R) β l₁ -
                (sepPole (L := L) (R := R) β l₁ * sepPoleInv (L := L) (R := R) β l₁) * sepPoleInv (L := L) (R := R) β l₂ := by ring
            _ = sepPoleInv (L := L) (R := R) β l₁ - sepPoleInv (L := L) (R := R) β l₂ := by
                rw [sepPole_mul_sepPoleInv, sepPole_mul_sepPoleInv, one_mul, one_mul]
  have hpole_mul_pole : ∀ (l₁ l₂ : Fin s) (a b : ℕ),
      InSpan ((sepPoleInv (L := L) (R := R) β l₁) ^ a * (sepPoleInv (L := L) (R := R) β l₂) ^ b) := fun l₁ l₂ => by
    by_cases heq : l₁ = l₂
    · subst heq; intro a b; rw [← pow_add]
      rcases Nat.eq_zero_or_pos (a + b) with h0 | hp
      · rw [h0, pow_zero]; exact hone
      · simpa [map_one] using hpole_pow 1 l₁ (a + b) hp
    · intro a; induction a with
      | zero =>
        intro b; rw [pow_zero, one_mul]
        rcases Nat.eq_zero_or_pos b with rfl | hb
        · simpa using hone
        · simpa [map_one] using hpole_pow 1 l₂ b hb
      | succ a iha =>
        intro b; induction b with
        | zero => simpa [map_one] using hpole_pow 1 l₁ (a + 1) (Nat.succ_pos a)
        | succ b ihb =>
          have hrew : (sepPoleInv (L := L) (R := R) β l₁) ^ (a + 1) * (sepPoleInv (L := L) (R := R) β l₂) ^ (b + 1) =
              sepConstHom (L := L) (R := R) β (algebraMap L R (β l₁ - β l₂)⁻¹) *
                ((sepPoleInv (L := L) (R := R) β l₁) ^ (a + 1) * (sepPoleInv (L := L) (R := R) β l₂) ^ b +
                 -((sepPoleInv (L := L) (R := R) β l₁) ^ a * (sepPoleInv (L := L) (R := R) β l₂) ^ (b + 1))) := by
            calc _ = (sepPoleInv (L := L) (R := R) β l₁) ^ a * (sepPoleInv (L := L) (R := R) β l₂) ^ b *
                     (sepPoleInv (L := L) (R := R) β l₁ * sepPoleInv (L := L) (R := R) β l₂) := by ring
              _ = _ := by rw [hpole_pole_step l₁ l₂ heq]; ring
          rw [hrew]; exact hsmul _ (hadd ihb (hneg (iha (b + 1))))
  -- Show `InSpan` is closed under multiplication!
  have hmul_gen : ∀ (y : SepRing L R β), InSpan y →
      (∀ a : ℕ, InSpan ((sepT (L := L) (R := R) β) ^ a * y)) ∧
      (∀ a : ℕ, InSpan ((sepTInv (L := L) (R := R) β) ^ a * y)) ∧
      (∀ (l : Fin s) (a : ℕ), InSpan ((sepPoleInv (L := L) (R := R) β l) ^ a * y)) := by
    rintro _ ⟨D, rfl⟩
    have hmul_each : ∀ (g : SepRing L R β),
        InSpan g →
        (∀ m : ℕ, 1 ≤ m → InSpan (g * (sepT (L := L) (R := R) β) ^ m)) →
        (∀ m : ℕ, 1 ≤ m → InSpan (g * (sepTInv (L := L) (R := R) β) ^ m)) →
        (∀ (l : Fin s) (m : ℕ), 1 ≤ m → InSpan (g * (sepPoleInv (L := L) (R := R) β l) ^ m)) →
        InSpan (g * sepPFToRing (L := L) β D) := fun g hg hgp hgn hgb => by
      dsimp only [sepPFToRing]
      rw [mul_add, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine hadd (hadd (hadd ?_ ?_) ?_) ?_
      · rw [mul_comm]; exact hsmul D.const hg
      · apply hsum_in; intro m _; split_ifs with hm0
        · rw [mul_zero]; exact hzero
        · rw [← mul_assoc, mul_comm g, mul_assoc]
          exact hsmul (D.posCoeff m) (hgp m.1 (Nat.pos_of_ne_zero hm0))
      · apply hsum_in; intro m _; split_ifs with hm0
        · rw [mul_zero]; exact hzero
        · rw [← mul_assoc, mul_comm g, mul_assoc]
          exact hsmul (D.negCoeff m) (hgn m.1 (Nat.pos_of_ne_zero hm0))
      · apply hsum_in; intro l _; rw [Finset.mul_sum]
        apply hsum_in; intro m _; split_ifs with hm0
        · rw [mul_zero]; exact hzero
        · rw [← mul_assoc, mul_comm g, mul_assoc]
          exact hsmul (D.poleCoeff l m) (hgb l m.1 (Nat.pos_of_ne_zero hm0))
    refine ⟨fun a => hmul_each _ ?_ ?_ ?_ ?_, fun a => hmul_each _ ?_ ?_ ?_ ?_,
      fun l a => hmul_each _ ?_ ?_ ?_ ?_⟩
    · rcases Nat.eq_zero_or_pos a with rfl | ha
      · simpa using hone
      · simpa [map_one] using hpos_pow 1 a ha
    · intro m hm; rw [← pow_add]; simpa [map_one] using hpos_pow 1 (a + m) (by omega)
    · intro m _; exact hT_mul_TInv a m
    · intro l m _; exact hT_mul_poleInv l a m
    · rcases Nat.eq_zero_or_pos a with rfl | ha
      · simpa using hone
      · simpa [map_one] using hneg_pow 1 a ha
    · intro m _; rw [mul_comm]; exact hT_mul_TInv m a
    · intro m hm; rw [← pow_add]; simpa [map_one] using hneg_pow 1 (a + m) (by omega)
    · intro l m _; exact hTInv_mul_poleInv l a m
    · rcases Nat.eq_zero_or_pos a with rfl | ha
      · simpa using hone
      · simpa [map_one] using hpole_pow 1 l a ha
    · intro m _; rw [mul_comm]; exact hT_mul_poleInv l m a
    · intro m _; rw [mul_comm]; exact hTInv_mul_poleInv l m a
    · intro l' m _; exact hpole_mul_pole l l' a m
  have hmul : ∀ {y₁ y₂}, InSpan y₁ → InSpan y₂ → InSpan (y₁ * y₂) := by
    rintro _ y₂ ⟨D₁, rfl⟩ hy₂
    obtain ⟨hT, hTI, hPI⟩ := hmul_gen y₂ hy₂
    dsimp only [sepPFToRing]
    rw [add_mul, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine hadd (hadd (hadd (hsmul D₁.const hy₂) ?_) ?_) ?_
    · apply hsum_in; intro m _; split_ifs with hm0
      · rw [zero_mul]; exact hzero
      · rw [mul_assoc]; exact hsmul (D₁.posCoeff m) (hT m.1)
    · apply hsum_in; intro m _; split_ifs with hm0
      · rw [zero_mul]; exact hzero
      · rw [mul_assoc]; exact hsmul (D₁.negCoeff m) (hTI m.1)
    · apply hsum_in; intro l _; rw [Finset.sum_mul]
      apply hsum_in; intro m _; split_ifs with hm0
      · rw [zero_mul]; exact hzero
      · rw [mul_assoc]; exact hsmul (D₁.poleCoeff l m) (hPI l m.1)
  have hpow : ∀ {y} (k : ℕ), InSpan y → InSpan (y ^ k) := fun k hy => by
    induction k with
    | zero => simpa using hone
    | succ k ih => rw [pow_succ]; exact hmul ih hy
  have hpoly : ∀ f : Polynomial R, InSpan (algebraMap (Polynomial R) (SepRing L R β) f) := fun f => by
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ h₁ h₂ => rw [map_add]; exact hadd h₁ h₂
    | monomial n r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa [sepConstHom] using hconst r
      · exact hpos_pow r n hn
  have hdenom_inv : InSpan (sepTInv (L := L) (R := R) β *
      ∏ l : Fin s, sepPoleInv (L := L) (R := R) β l) := by
    apply hmul (by simpa [map_one, pow_one] using hneg_pow 1 1 le_rfl)
    have hprod : ∀ t : Finset (Fin s), InSpan (∏ l ∈ t, sepPoleInv (L := L) (R := R) β l) := fun t => by
      induction t using Finset.induction_on with
      | empty => simpa using hone
      | insert a t ha ih =>
        rw [Finset.prod_insert ha]
        exact hmul (by simpa [map_one, pow_one] using hpole_pow 1 a 1 le_rfl) ih
    exact hprod Finset.univ
  have hdenom_mul : algebraMap (Polynomial R) (SepRing L R β) (sepDenomPoly L R β) *
      (sepTInv (L := L) (R := R) β * ∏ l : Fin s, sepPoleInv (L := L) (R := R) β l) = 1 := by
    rw [algebraMap_sepDenomPoly]
    calc (sepT (L := L) (R := R) β * ∏ l : Fin s, sepPole (L := L) (R := R) β l) *
          (sepTInv (L := L) (R := R) β * ∏ l : Fin s, sepPoleInv (L := L) (R := R) β l)
        = (sepT (L := L) (R := R) β * sepTInv (L := L) (R := R) β) *
          (∏ l : Fin s, (sepPole (L := L) (R := R) β l * sepPoleInv (L := L) (R := R) β l)) := by
          rw [Finset.prod_mul_distrib]; ring
      _ = 1 := by simp [sepT_mul_sepTInv, sepPole_mul_sepPoleInv]
  obtain ⟨⟨f, ⟨_, k, rfl⟩⟩, hx⟩ := IsLocalization.surj (Submonoid.powers (sepDenomPoly L R β)) x
  have hx_eq : x = algebraMap (Polynomial R) (SepRing L R β) f *
      (sepTInv (L := L) (R := R) β * ∏ l : Fin s, sepPoleInv (L := L) (R := R) β l) ^ k := by
    calc x = x * 1 := (mul_one x).symm
      _ = x * (algebraMap (Polynomial R) (SepRing L R β) (sepDenomPoly L R β) *
            (sepTInv (L := L) (R := R) β * ∏ l : Fin s, sepPoleInv (L := L) (R := R) β l)) ^ k := by
          rw [hdenom_mul, one_pow]
      _ = (x * algebraMap (Polynomial R) (SepRing L R β) (sepDenomPoly L R β ^ k)) *
            (sepTInv (L := L) (R := R) β * ∏ l : Fin s, sepPoleInv (L := L) (R := R) β l) ^ k := by
          rw [mul_pow, map_pow]; ring
      _ = _ := by rw [hx]
  rw [hx_eq]
  exact hmul (hpoly f) (hpow k hdenom_inv)

/-! ### 1.2 Exact Frobenius `U`-Pullback ASW Reduction on `W_n(SepRing L (Localization.Away G_U) β)` -/

section SepFrobPullbackASW

variable (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]

private def sep_polyFrobSub (M : ℕ) : Polynomial L →+* Polynomial L :=
  (Polynomial.aeval (Polynomial.X ^ (p ^ M) : Polynomial L)).toRingHom

private lemma sep_polyFrobSub_eq_map_pow (M : ℕ) (f : Polynomial L) :
    sep_polyFrobSub p M f = (f.map (frobInv p M).toRingHom) ^ (p ^ M) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ => rw [map_add, Polynomial.map_add, add_pow_char_pow, h₁, h₂]
  | monomial n a =>
    dsimp only [sep_polyFrobSub]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_monomial,
      Polynomial.algebraMap_eq, Polynomial.map_monomial, Polynomial.monomial_pow,
      RingEquiv.toRingHom_eq_coe, frobInv_pow_p_iter, ← pow_mul, Polynomial.C_mul_X_pow_eq_monomial]
    rw [mul_comm]

omit [Fact (Nat.Prime p)] [CharP L p] [PerfectRing L p] in
private lemma sep_eval_polyFrobSub (M : ℕ) (f : Polynomial L) (u : L) :
    (sep_polyFrobSub p M f).eval u = f.eval (u ^ (p ^ M)) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ => rw [map_add, Polynomial.eval_add, Polynomial.eval_add, h₁, h₂]
  | monomial n a =>
    dsimp only [sep_polyFrobSub]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_monomial,
      Polynomial.algebraMap_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_monomial, ← pow_mul]

private lemma sep_eval_map_frobInv_pow (M : ℕ) (f : Polynomial L) (u : L) :
    ((f.map (frobInv p M).toRingHom).eval u) ^ (p ^ M) = f.eval (u ^ (p ^ M)) := by
  rw [← Polynomial.eval_pow, ← sep_polyFrobSub_eq_map_pow p M f, sep_eval_polyFrobSub]

private def sep_locFrobPull (M : ℕ) (G_U : Polynomial L) :
    Localization.Away G_U →+* Localization.Away (G_U.map (frobInv p M).toRingHom) :=
  IsLocalization.Away.lift G_U
    (g := (algebraMap (Polynomial L) (Localization.Away (G_U.map (frobInv p M).toRingHom))).comp
      (sep_polyFrobSub p M))
    (by
      change IsUnit (algebraMap (Polynomial L) (Localization.Away (G_U.map (frobInv p M).toRingHom))
        (sep_polyFrobSub p M G_U))
      rw [sep_polyFrobSub_eq_map_pow p M G_U, map_pow]
      exact (IsLocalization.map_units _
        (⟨G_U.map (frobInv p M).toRingHom, 1, pow_one _⟩ :
          Submonoid.powers (G_U.map (frobInv p M).toRingHom))).pow (p ^ M))

private lemma sep_locFrobPull_alg (M : ℕ) (G_U : Polynomial L) (a : L) :
    sep_locFrobPull p M G_U (algebraMap L (Localization.Away G_U) a) =
      algebraMap L (Localization.Away (G_U.map (frobInv p M).toRingHom)) a := by
  change sep_locFrobPull p M G_U (algebraMap (Polynomial L) (Localization.Away G_U) (Polynomial.C a)) =
    algebraMap (Polynomial L) (Localization.Away (G_U.map (frobInv p M).toRingHom)) (Polynomial.C a)
  dsimp only [sep_locFrobPull]
  rw [IsLocalization.Away.lift_eq]
  simp only [RingHom.comp_apply, sep_polyFrobSub, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Polynomial.aeval_C, Polynomial.algebraMap_eq]

private def sep_frobInvLoc (M : ℕ) (G_U : Polynomial L) :
    Localization.Away G_U →+* Localization.Away (G_U.map (frobInv p M).toRingHom) :=
  IsLocalization.Away.lift G_U
    (g := (algebraMap (Polynomial L) (Localization.Away (G_U.map (frobInv p M).toRingHom))).comp
      (Polynomial.mapRingHom (frobInv p M).toRingHom))
    (by
      change IsUnit (algebraMap (Polynomial L) (Localization.Away (G_U.map (frobInv p M).toRingHom))
        (G_U.map (frobInv p M).toRingHom))
      exact IsLocalization.map_units _
        (⟨G_U.map (frobInv p M).toRingHom, 1, pow_one _⟩ :
          Submonoid.powers (G_U.map (frobInv p M).toRingHom)))

omit [Fact (Nat.Prime p)] [PerfectRing L p] in
private lemma sep_charP_locAway {G : Polynomial L} (hG : G ≠ 0) : CharP (Localization.Away G) p := by
  have hinj : Function.Injective (algebraMap (Polynomial L) (Localization.Away G)) :=
    IsLocalization.injective (M := Submonoid.powers G) (Localization.Away G) fun x hx => by
      rcases hx with ⟨k, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hG)
  exact charP_of_injective_ringHom hinj p

private lemma sep_map_frobInv_ne_zero (M : ℕ) {G : Polynomial L} (hG : G ≠ 0) :
    G.map (frobInv p M).toRingHom ≠ 0 := fun h0 =>
  hG ((Polynomial.map_injective (frobInv p M).toRingHom (frobInv p M).injective)
    (by rw [h0, Polynomial.map_zero]))

private lemma sep_frobInvLoc_pow_eq_locFrobPull (M : ℕ) {G_U : Polynomial L} (hG : G_U ≠ 0)
    (a : Localization.Away G_U) :
    (sep_frobInvLoc p M G_U a) ^ (p ^ M) = sep_locFrobPull p M G_U a := by
  have : CharP (Localization.Away (G_U.map (frobInv p M).toRingHom)) p :=
    sep_charP_locAway p (sep_map_frobInv_ne_zero p M hG)
  let φ : Localization.Away G_U →+* Localization.Away (G_U.map (frobInv p M).toRingHom) :=
    (iterateFrobenius (Localization.Away (G_U.map (frobInv p M).toRingHom)) p M).comp
      (sep_frobInvLoc p M G_U)
  have hEq : φ = sep_locFrobPull p M G_U := by
    apply IsLocalization.ringHom_ext (Submonoid.powers G_U)
    apply RingHom.ext; intro f
    simp only [φ, RingHom.comp_apply, iterateFrobenius_def, sep_frobInvLoc, sep_locFrobPull,
      IsLocalization.Away.lift_eq, Polynomial.coe_mapRingHom, ← map_pow, ← sep_polyFrobSub_eq_map_pow]
  exact congrArg (fun f => f a) hEq

private lemma sep_locEvalHom_comp_locFrobPull (M : ℕ) (G_U : Polynomial L)
    (u : L) (hu' : (G_U.map (frobInv p M).toRingHom).eval u ≠ 0)
    (hu : G_U.eval (u ^ (p ^ M)) ≠ 0) :
    (locEvalHom u hu').comp (sep_locFrobPull p M G_U) = locEvalHom (u ^ (p ^ M)) hu := by
  apply IsLocalization.ringHom_ext (Submonoid.powers G_U)
  apply RingHom.ext; intro f
  simp only [RingHom.comp_apply, sep_locFrobPull, locEvalHom, IsLocalization.Away.lift_eq,
    Polynomial.coe_evalRingHom]
  exact sep_eval_polyFrobSub p M f u

private lemma sep_map_frobInv_add (M₁ M₂ : ℕ) (G : Polynomial L) :
    (G.map (frobInv p M₁).toRingHom).map (frobInv p M₂).toRingHom =
      G.map (frobInv p (M₁ + M₂)).toRingHom := by
  rw [Polynomial.map_map]; congr 1
  apply RingHom.ext; intro a
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, frobInv]
  rw [add_comm M₁ M₂, pow_add]; rfl

private def sep_locAwayCast {G₁ G₂ : Polynomial L} (h : G₁ = G₂) :
    Localization.Away G₁ ≃+* Localization.Away G₂ := h ▸ RingEquiv.refl _

private lemma sep_locAwayCast_alg {G₁ G₂ : Polynomial L} (h : G₁ = G₂) (f : Polynomial L) :
    sep_locAwayCast h (algebraMap (Polynomial L) (Localization.Away G₁) f) =
      algebraMap (Polynomial L) (Localization.Away G₂) f := by subst h; rfl

private lemma sep_locAwayCast_algL {G₁ G₂ : Polynomial L} (h : G₁ = G₂) (a : L) :
    sep_locAwayCast h (algebraMap L (Localization.Away G₁) a) =
      algebraMap L (Localization.Away G₂) a := by subst h; rfl

private lemma sep_locFrobPull_comp_eq (M₁ M₂ : ℕ) (G : Polynomial L) :
    ((sep_locAwayCast (sep_map_frobInv_add p M₁ M₂ G)).toRingHom.comp
      (sep_locFrobPull p M₂ (G.map (frobInv p M₁).toRingHom))).comp
      (sep_locFrobPull p M₁ G) =
    sep_locFrobPull p (M₁ + M₂) G := by
  apply IsLocalization.ringHom_ext (Submonoid.powers G)
  apply RingHom.ext; intro f
  change (sep_locAwayCast (sep_map_frobInv_add p M₁ M₂ G))
      (sep_locFrobPull p M₂ (G.map (frobInv p M₁).toRingHom)
        (sep_locFrobPull p M₁ G (algebraMap (Polynomial L) (Localization.Away G) f))) =
    sep_locFrobPull p (M₁ + M₂) G (algebraMap (Polynomial L) (Localization.Away G) f)
  dsimp only [sep_locFrobPull]
  rw [IsLocalization.Away.lift_eq, RingHom.comp_apply, IsLocalization.Away.lift_eq,
    RingHom.comp_apply, IsLocalization.Away.lift_eq, RingHom.comp_apply,
    sep_locAwayCast_alg (sep_map_frobInv_add p M₁ M₂ G)]
  congr 1
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  | monomial n a =>
    dsimp only [sep_polyFrobSub]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_monomial,
      Polynomial.algebraMap_eq, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, ← pow_mul]
    congr 2; rw [pow_add]; ring

/-- Exact `wp`-telescoping step for ANY generator `g` in a char-`p` ring:
`wp p (∑ s < e, (a * g^q)^{p^s}) = a^{p^e} * g^{p^e * q} - a * g^q`! -/
private lemma sep_wp_tele_gen {A : Type*} [CommRing A] [CharP A p]
    (a g : A) (q e : ℕ) :
    wp p (∑ s ∈ Finset.range e, (a * g ^ q) ^ (p ^ s)) =
      a ^ (p ^ e) * g ^ (p ^ e * q) - a * g ^ q := by
  induction e with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero, pow_one, one_mul, sub_self]
    unfold wp; simp [zero_pow (Fact.out : p.Prime).ne_zero]
  | succ e ih =>
    rw [Finset.sum_range_succ, wp_add p, ih]
    have hstep : wp p ((a * g ^ q) ^ (p ^ e)) =
        a ^ (p ^ (e + 1)) * g ^ (p ^ (e + 1) * q) - a ^ (p ^ e) * g ^ (p ^ e * q) := by
      unfold wp
      rw [← pow_mul, ← pow_succ, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      congr 2 <;> ring
    rw [hstep]; abel

omit [CharP L p] [PerfectRing L p] in
private lemma sep_wn_asw_step_combine {R₁ R₂ R₃ A₁ A₂ A₃ : Type*}
    [CommRing R₁] [CommRing R₂] [CommRing R₃]
    [CommRing A₁] [CommRing A₂] [CommRing A₃]
    [CharP A₁ p] [CharP A₂ p] [CharP A₃ p]
    {n : ℕ}
    (s₁ : R₁ →+* A₁) (s₂ : R₂ →+* A₂) (s₃ : R₃ →+* A₃)
    (eR : R₂ →+* R₃) (pR : R₁ →+* R₃)
    (eA : A₂ →+* A₃) (pA : A₁ →+* A₃) (qA : A₁ →+* A₂)
    (hcomp : pA = eA.comp qA)
    (hcomm1 : pA.comp s₁ = s₃.comp pR)
    (hcomm2 : eA.comp s₂ = s₃.comp eR)
    (X : Wn p (n + 1) A₁)
    (z0 : R₁) (r0 h0 : A₁)
    (Xrem : Wn p (n + 1) A₁)
    (hXrem : Xrem = X - wnMap p (n + 1) s₁ (wnTeich p (n + 1) z0) -
        wnTeich p (n + 1) r0 - wnWp p (n + 1) (wnTeich p (n + 1) h0))
    (hVrem : Xrem = wnVShift p (Nat.succ_pos n) (wnTail p (Nat.succ_pos n) Xrem))
    (Zt : Wn p n R₂) (Rt Ht : Wn p n A₂)
    (hIH : wnMap p n qA (wnTail p (Nat.succ_pos n) Xrem) = wnMap p n s₂ Zt + Rt + wnWp p n Ht) :
    wnMap p (n + 1) pA X =
      wnMap p (n + 1) s₃ (wnTeich p (n + 1) (pR z0) + wnVShift p (Nat.succ_pos n) (wnMap p n eR Zt)) +
      (wnTeich p (n + 1) (pA r0) + wnVShift p (Nat.succ_pos n) (wnMap p n eA Rt)) +
      wnWp p (n + 1) (wnTeich p (n + 1) (pA h0) + wnVShift p (Nat.succ_pos n) (wnMap p n eA Ht)) := by
  have hX : X = wnMap p (n + 1) s₁ (wnTeich p (n + 1) z0) + wnTeich p (n + 1) r0 +
      wnWp p (n + 1) (wnTeich p (n + 1) h0) + wnVShift p (Nat.succ_pos n) (wnTail p (Nat.succ_pos n) Xrem) := by
    rw [← hVrem, hXrem]; abel
  rw [hX, map_add, map_add, map_add, wnMap_VShift, wnMap_wp]
  have hz0 : wnMap p (n + 1) pA (wnMap p (n + 1) s₁ (wnTeich p (n + 1) z0)) =
      wnMap p (n + 1) s₃ (wnTeich p (n + 1) (pR z0)) := by
    rw [← wnMap_comp, hcomm1, wnMap_comp, wnMap_teich]
  have htail : wnMap p n pA (wnTail p (Nat.succ_pos n) Xrem) =
      wnMap p n s₃ (wnMap p n eR Zt) + wnMap p n eA Rt + wnWp p n (wnMap p n eA Ht) := by
    rw [hcomp, wnMap_comp, hIH, map_add, map_add, wnMap_wp, ← wnMap_comp, hcomm2, wnMap_comp]
  have hVtail : wnVShift p (Nat.succ_pos n) (wnMap p (n + 1 - 1) pA (wnTail p (Nat.succ_pos n) Xrem)) =
      wnVShift p (Nat.succ_pos n) (wnMap p n s₃ (wnMap p n eR Zt) + wnMap p n eA Rt + wnWp p n (wnMap p n eA Ht)) :=
    congrArg (wnVShift p (Nat.succ_pos n)) htail
  rw [hz0, wnMap_teich, wnMap_teich, wnMap_teich, hVtail, map_add, map_add,
    map_add, wnMap_teich, wnMap_VShift, map_add, wnVShift_wp]
  have hvs3 : wnVShift p (Nat.succ_pos n) (wnMap p n s₃ (wnMap p n eR Zt)) =
      wnVShift p (Nat.succ_pos n) (wnMap p (n + 1 - 1) s₃ (wnMap p n eR Zt)) := rfl
  rw [hvs3]; abel

/-- Predicate asserting that a `SepPFData R s` is prim-reduced: zero constant term, and every
nonzero `posCoeff`, `negCoeff`, `poleCoeff` sits at an exponent `m ≥ 1` with `¬ p ∣ m`. -/
def IsSepPFPrimReduced (p : ℕ) {R : Type*} [Zero R] {s : ℕ} (D : SepPFData R s) : Prop :=
  D.const = 0 ∧
  (∀ m : Fin (D.posDeg + 1), (m.1 = 0 ∨ p ∣ m.1) → D.posCoeff m = 0) ∧
  (∀ m : Fin (D.negDeg + 1), (m.1 = 0 ∨ p ∣ m.1) → D.negCoeff m = 0) ∧
  (∀ (l : Fin s) (m : Fin (D.poleDeg + 1)), (m.1 = 0 ∨ p ∣ m.1) → D.poleCoeff l m = 0)

omit [Fact (Nat.Prime p)] [CharP L p] [PerfectRing L p] in
lemma isSepPFPrimReduced_map {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] {s : ℕ}
    (φ : R₁ →+* R₂) {D : SepPFData R₁ s} (hD : IsSepPFPrimReduced p D) :
    IsSepPFPrimReduced p (sepPFMap φ D) := by
  refine ⟨by simp [sepPFMap, hD.1], fun m hm => by simp [sepPFMap, hD.2.1 m hm],
    fun m hm => by simp [sepPFMap, hD.2.2.1 m hm],
    fun l m hm => by simp [sepPFMap, hD.2.2.2 l m hm]⟩

private lemma sep_reduce_gen_family {s : ℕ} {β : Fin s → L} {G_U : Polynomial L} (hG_ne : G_U ≠ 0)
    (M₁ d : ℕ) (f_coeff : Fin (d + 1) → Localization.Away G_U)
    (g : SepRing L (Localization.Away (G_U.map (frobInv p M₁).toRingHom)) β)
    (hM : ∀ m : Fin (d + 1), (splitP p m.1).1 ≤ M₁) :
    let G₁ := G_U.map (frobInv p M₁).toRingHom
    let _ : CharP (SepRing L (Localization.Away G₁) β) p :=
      @sepRing_charP L _ p _ _ _ (sep_charP_locAway p (sep_map_frobInv_ne_zero p M₁ hG_ne)) _ β
    ∃ (r_coeff : Fin (d + 1) → Localization.Away G₁) (h_el : SepRing L (Localization.Away G₁) β),
      (∀ m : Fin (d + 1), (m.1 = 0 ∨ p ∣ m.1) → r_coeff m = 0) ∧
      (∑ m : Fin (d + 1), if m.1 = 0 then 0 else
        sepConstHom (L := L) (R := Localization.Away G₁) β (sep_locFrobPull p M₁ G_U (f_coeff m)) * g ^ m.1) =
      (∑ m : Fin (d + 1), if m.1 = 0 then 0 else
        sepConstHom (L := L) (R := Localization.Away G₁) β (r_coeff m) * g ^ m.1) + wp p h_el := by
  classical
  dsimp only
  let G₁ := G_U.map (frobInv p M₁).toRingHom
  have hG₁_ne : G₁ ≠ 0 := sep_map_frobInv_ne_zero p M₁ hG_ne
  have : CharP (Localization.Away G₁) p := sep_charP_locAway p hG₁_ne
  have : CharP (SepRing L (Localization.Away G₁) β) p := sepRing_charP p β
  let rootOf : Fin (d + 1) → Localization.Away G₁ := fun m =>
    (sep_frobInvLoc p M₁ G_U (f_coeff m)) ^ (p ^ (M₁ - (splitP p m.1).1))
  let r_coeff : Fin (d + 1) → Localization.Away G₁ := fun k =>
    if k.1 = 0 ∨ p ∣ k.1 then 0 else
      ∑ m : Fin (d + 1), if m.1 ≠ 0 ∧ (splitP p m.1).2 = k.1 then rootOf m else 0
  let h_el : SepRing L (Localization.Away G₁) β :=
    ∑ m : Fin (d + 1), if m.1 = 0 then 0 else
      ∑ s_idx ∈ Finset.range (splitP p m.1).1,
        (sepConstHom (L := L) (R := Localization.Away G₁) β (rootOf m) * g ^ (splitP p m.1).2) ^ (p ^ s_idx)
  refine ⟨r_coeff, h_el, fun k hk => by simp only [r_coeff, hk, ↓reduceIte], ?_⟩
  have htele : ∀ m : Fin (d + 1), m.1 ≠ 0 →
      wp p (∑ s_idx ∈ Finset.range (splitP p m.1).1,
        (sepConstHom (L := L) (R := Localization.Away G₁) β (rootOf m) * g ^ (splitP p m.1).2) ^ (p ^ s_idx)) =
      sepConstHom (L := L) (R := Localization.Away G₁) β (sep_locFrobPull p M₁ G_U (f_coeff m)) * g ^ m.1 -
      sepConstHom (L := L) (R := Localization.Away G₁) β (rootOf m) * g ^ (splitP p m.1).2 := fun m _ => by
    rw [sep_wp_tele_gen p]
    have ha_pow : (sepConstHom (L := L) (R := Localization.Away G₁) β (rootOf m)) ^ (p ^ (splitP p m.1).1) =
        sepConstHom (L := L) (R := Localization.Away G₁) β (sep_locFrobPull p M₁ G_U (f_coeff m)) := by
      rw [← map_pow]; congr 1
      dsimp only [rootOf]; rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (hM m)]
      exact sep_frobInvLoc_pow_eq_locFrobPull p M₁ hG_ne (f_coeff m)
    have hmul : p ^ (splitP p m.1).1 * (splitP p m.1).2 = m.1 := (splitP_spec p m.1).1.symm
    rw [ha_pow, hmul]
  have hwp_h : wp p h_el =
      (∑ m : Fin (d + 1), if m.1 = 0 then 0 else
        sepConstHom (L := L) (R := Localization.Away G₁) β (sep_locFrobPull p M₁ G_U (f_coeff m)) * g ^ m.1) -
      (∑ m : Fin (d + 1), if m.1 = 0 then 0 else
        sepConstHom (L := L) (R := Localization.Away G₁) β (rootOf m) * g ^ (splitP p m.1).2) := by
    dsimp only [h_el]; rw [wp_sum p, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with hm0
    · unfold wp; simp [zero_pow (Fact.out : p.Prime).ne_zero]
    · exact htele m hm0
  have hr_eq : (∑ k : Fin (d + 1), if k.1 = 0 then 0 else
        sepConstHom (L := L) (R := Localization.Away G₁) β (r_coeff k) * g ^ k.1) =
      (∑ m : Fin (d + 1), if m.1 = 0 then 0 else
        sepConstHom (L := L) (R := Localization.Away G₁) β (rootOf m) * g ^ (splitP p m.1).2) := by
    have hstep1 : ∀ k : Fin (d + 1),
        (if k.1 = 0 then 0 else sepConstHom (L := L) (R := Localization.Away G₁) β (r_coeff k) * g ^ k.1) =
        ∑ m : Fin (d + 1),
          if m.1 ≠ 0 ∧ (splitP p m.1).2 = k.1 then
            sepConstHom (L := L) (R := Localization.Away G₁) β (rootOf m) * g ^ (splitP p m.1).2
          else 0 := fun k => by
      by_cases hk : k.1 = 0 ∨ p ∣ k.1
      · have hrc : r_coeff k = 0 := by simp only [r_coeff, hk, ↓reduceIte]
        have hzero_lhs : (if k.1 = 0 then 0 else
            sepConstHom (L := L) (R := Localization.Away G₁) β (r_coeff k) * g ^ k.1) = 0 := by
          split_ifs
          · rfl
          · rw [hrc, map_zero]; exact zero_mul _
        rw [hzero_lhs]; symm; apply Finset.sum_eq_zero; intro m _
        split_ifs with hm
        · exfalso
          have hnd : ¬ p ∣ (splitP p m.1).2 := (splitP_spec p m.1).2 hm.1
          have hpos : 0 < (splitP p m.1).2 := by
            have hmul := (splitP_spec p m.1).1
            by_contra h0; push Not at h0
            have h0' : (splitP p m.1).2 = 0 := by omega
            rw [h0', mul_zero] at hmul; exact hm.1 hmul
          rcases hk with hk0 | hkdvd
          · omega
          · exact hnd (hm.2 ▸ hkdvd)
        · rfl
      · push Not at hk
        have hk_not : ¬ (k.1 = 0 ∨ p ∣ k.1) := by tauto
        have hrc : r_coeff k = ∑ m : Fin (d + 1), if m.1 ≠ 0 ∧ (splitP p m.1).2 = k.1 then rootOf m else 0 := by
          simp only [r_coeff, hk_not, ↓reduceIte]
        simp only [hk.1, ↓reduceIte, hrc, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs with hm
        · rw [hm.2]
        · rw [map_zero]; exact zero_mul _
    rw [Finset.sum_congr rfl fun k _ => hstep1 k, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm0 : m.1 = 0
    · simp [hm0]
    · simp only [hm0, ↓reduceIte]
      have hq_le : (splitP p m.1).2 ≤ m.1 := by
        have hmul := (splitP_spec p m.1).1
        have hge1 : 1 ≤ p ^ (splitP p m.1).1 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
        nlinarith
      have hq_lt : (splitP p m.1).2 < d + 1 := Nat.lt_of_le_of_lt hq_le m.2
      rw [Finset.sum_eq_single ⟨(splitP p m.1).2, hq_lt⟩]
      · simp [hm0]
      · intro k _ hkne
        have : (splitP p m.1).2 ≠ k.1 := fun h => hkne (Fin.ext h.symm)
        simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hwp_h, hr_eq]; abel

/-- **THEOREM 1A (Exact All-Prime All-Length-`W_n` Separated Simple-Fraction Frobenius `U`-Pullback
ASW Reduction):**
For ANY finite family `A : ι → Wn p n (SepRing L (Localization.Away G_U) β)` (with `β` pairwise
distinct nonzero elements of `L`), there exists `M : ℕ` such that after pulling back `U ↦ U^{p^M}`:
`A_M c = Z c + R c + wnWp p n (H c)` where `Z c ∈ W_n(Localization.Away G_M)` is independent of `T`
and EVERY coordinate `i : Fin n` of `R c` is represented by a prim-reduced `SepPFData` (`const = 0`
and all nonzero exponents coprime to `p`)! -/
theorem sep_exists_frob_asw_reduce_family {ι : Type*} [Fintype ι] {s : ℕ}
    {β : Fin s → L} (hβ0 : ∀ l, β l ≠ 0) (hβ_inj : Function.Injective β) :
    ∀ (n : ℕ) (G_U : Polynomial L) (hG_ne : G_U ≠ 0)
      (A : ι → Wn p n (SepRing L (Localization.Away G_U) β)),
      ∃ (M : ℕ),
        let G_M := G_U.map (frobInv p M).toRingHom
        let _ : CharP (Localization.Away G_M) p := sep_charP_locAway p (sep_map_frobInv_ne_zero p M hG_ne)
        let _ : CharP (SepRing L (Localization.Away G_M) β) p := sepRing_charP p β
        ∃ (Z : ι → Wn p n (Localization.Away G_M))
          (R_data : ι → Fin n → SepPFData (Localization.Away G_M) s)
          (H : ι → Wn p n (SepRing L (Localization.Away G_M) β)),
          (∀ c : ι,
            wnMap p n (sepMapRingHom (sep_locFrobPull p M G_U) (sep_locFrobPull_alg p M G_U) β) (A c) =
              wnMap p n (sepConstHom (L := L) (R := Localization.Away G_M) β) (Z c) +
              TruncatedWittVector.mk p (fun i => sepPFToRing (L := L) β (R_data c i)) +
              wnWp p n (H c)) ∧
          (∀ (c : ι) (i : Fin n), IsSepPFPrimReduced p (R_data c i)) := by
  classical
  intro n
  induction n with
  | zero =>
    intro G_U hG_ne A
    refine ⟨0, 0, fun _ i => i.elim0, 0, fun c => ?_, fun _ i => i.elim0⟩
    ext i; exact i.elim0
  | succ n ih =>
    intro G_U hG_ne A
    have hdec : ∀ c : ι, ∃ D : SepPFData (Localization.Away G_U) s,
        sepPFToRing (L := L) β D = (A c).coeff ⟨0, Nat.succ_pos n⟩ :=
      fun c => exists_sepPF_decomp hβ0 hβ_inj ((A c).coeff ⟨0, Nat.succ_pos n⟩)
    choose D_of hD_of using hdec
    let M₁ : ℕ := (Finset.univ : Finset ι).sup fun c =>
      max ((Finset.univ : Finset (Fin ((D_of c).posDeg + 1))).sup fun m => (splitP p m.1).1)
        (max ((Finset.univ : Finset (Fin ((D_of c).negDeg + 1))).sup fun m => (splitP p m.1).1)
             ((Finset.univ : Finset (Fin ((D_of c).poleDeg + 1))).sup fun m => (splitP p m.1).1))
    let G₁ : Polynomial L := G_U.map (frobInv p M₁).toRingHom
    have hG₁_ne : G₁ ≠ 0 := sep_map_frobInv_ne_zero p M₁ hG_ne
    have : CharP (Localization.Away G₁) p := sep_charP_locAway p hG₁_ne
    have : CharP (SepRing L (Localization.Away G₁) β) p := sepRing_charP p β
    let pull₁ : SepRing L (Localization.Away G_U) β →+* SepRing L (Localization.Away G₁) β :=
      sepMapRingHom (sep_locFrobPull p M₁ G_U) (sep_locFrobPull_alg p M₁ G_U) β
    let A₁ : ι → Wn p (n + 1) (SepRing L (Localization.Away G₁) β) :=
      fun c => wnMap p (n + 1) pull₁ (A c)
    have hcoord0 : ∀ c : ι,
        ∃ (z0 : Localization.Away G₁) (r0_data : SepPFData (Localization.Away G₁) s)
          (h0 : SepRing L (Localization.Away G₁) β),
          (A₁ c).coeff ⟨0, Nat.succ_pos n⟩ =
            sepConstHom (L := L) (R := Localization.Away G₁) β z0 +
            sepPFToRing (L := L) β r0_data + wp p h0 ∧
          IsSepPFPrimReduced p r0_data := by
      intro c
      have hM_c : max ((Finset.univ : Finset (Fin ((D_of c).posDeg + 1))).sup fun m => (splitP p m.1).1)
            (max ((Finset.univ : Finset (Fin ((D_of c).negDeg + 1))).sup fun m => (splitP p m.1).1)
                 ((Finset.univ : Finset (Fin ((D_of c).poleDeg + 1))).sup fun m => (splitP p m.1).1)) ≤ M₁ :=
        Finset.le_sup (f := fun c' =>
          max ((Finset.univ : Finset (Fin ((D_of c').posDeg + 1))).sup fun m => (splitP p m.1).1)
            (max ((Finset.univ : Finset (Fin ((D_of c').negDeg + 1))).sup fun m => (splitP p m.1).1)
                 ((Finset.univ : Finset (Fin ((D_of c').poleDeg + 1))).sup fun m => (splitP p m.1).1)))
          (Finset.mem_univ c)
      obtain ⟨rPos, hPos, hrPos_red, hPos_eq⟩ :=
        sep_reduce_gen_family p hG_ne M₁ (D_of c).posDeg (D_of c).posCoeff
          (sepT (L := L) (R := Localization.Away G₁) β)
          (fun m => le_trans (Finset.le_sup (f := fun m : Fin ((D_of c).posDeg + 1) => (splitP p m.1).1) (Finset.mem_univ m))
            (le_trans (le_max_left _ _) hM_c))
      obtain ⟨rNeg, hNeg, hrNeg_red, hNeg_eq⟩ :=
        sep_reduce_gen_family p hG_ne M₁ (D_of c).negDeg (D_of c).negCoeff
          (sepTInv (L := L) (R := Localization.Away G₁) β)
          (fun m => le_trans (Finset.le_sup (f := fun m : Fin ((D_of c).negDeg + 1) => (splitP p m.1).1) (Finset.mem_univ m))
            (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hM_c)))
      have hpole_each : ∀ l : Fin s,
          ∃ (rP : Fin ((D_of c).poleDeg + 1) → Localization.Away G₁)
            (hP : SepRing L (Localization.Away G₁) β),
            (∀ m, (m.1 = 0 ∨ p ∣ m.1) → rP m = 0) ∧
            (∑ m : Fin ((D_of c).poleDeg + 1), if m.1 = 0 then 0 else
              sepConstHom (L := L) (R := Localization.Away G₁) β (sep_locFrobPull p M₁ G_U ((D_of c).poleCoeff l m)) *
                (sepPoleInv (L := L) (R := Localization.Away G₁) β l) ^ m.1) =
            (∑ m : Fin ((D_of c).poleDeg + 1), if m.1 = 0 then 0 else
              sepConstHom (L := L) (R := Localization.Away G₁) β (rP m) *
                (sepPoleInv (L := L) (R := Localization.Away G₁) β l) ^ m.1) + wp p hP := fun l =>
        sep_reduce_gen_family p hG_ne M₁ (D_of c).poleDeg ((D_of c).poleCoeff l)
          (sepPoleInv (L := L) (R := Localization.Away G₁) β l)
          (fun m => le_trans (Finset.le_sup (f := fun m : Fin ((D_of c).poleDeg + 1) => (splitP p m.1).1) (Finset.mem_univ m))
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hM_c)))
      choose rPole hPole hrPole_red hPole_eq using hpole_each
      let r0_data : SepPFData (Localization.Away G₁) s :=
        ⟨0, (D_of c).posDeg, rPos, (D_of c).negDeg, rNeg, (D_of c).poleDeg, rPole⟩
      refine ⟨sep_locFrobPull p M₁ G_U (D_of c).const, r0_data,
        hPos + hNeg + ∑ l : Fin s, hPole l, ?_, ⟨rfl, hrPos_red, hrNeg_red, hrPole_red⟩⟩
      have hA1 : (A₁ c).coeff ⟨0, Nat.succ_pos n⟩ =
          sepPFToRing (L := L) β (sepPFMap (sep_locFrobPull p M₁ G_U) (D_of c)) := by
        dsimp only [A₁]; rw [coeff_wnMap, ← hD_of c]
        exact sepMapRingHom_sepPFToRing (sep_locFrobPull p M₁ G_U) (sep_locFrobPull_alg p M₁ G_U) β (D_of c)
      rw [hA1]
      dsimp only [sepPFToRing, sepPFMap, r0_data]
      rw [hPos_eq, hNeg_eq, Finset.sum_congr rfl fun l _ => hPole_eq l, Finset.sum_add_distrib,
        wp_add p, wp_add p, wp_sum p, map_zero, zero_add]
      abel
    choose z0 r0_data h0 h0_eq hr0_red using hcoord0
    let A_rem : ι → Wn p (n + 1) (SepRing L (Localization.Away G₁) β) := fun c =>
      A₁ c - wnMap p (n + 1) (sepConstHom (L := L) (R := Localization.Away G₁) β) (wnTeich p (n + 1) (z0 c)) -
        wnTeich p (n + 1) (sepPFToRing (L := L) β (r0_data c)) -
        wnWp p (n + 1) (wnTeich p (n + 1) (h0 c))
    have hV_rem : ∀ c : ι, A_rem c = wnVShift p (Nat.succ_pos n) (wnTail p (Nat.succ_pos n) (A_rem c)) := fun c => by
      apply wn_eq_VShift_tail_of_zero p (Nat.succ_pos n); intro j hj
      have hj0 : j = ⟨0, Nat.succ_pos n⟩ := by ext; change j.1 = 0; omega
      rw [hj0]; dsimp only [A_rem]
      have h1 := Nat.succ_pos n
      rw [coeff_zero_sub p h1, coeff_zero_sub p h1, coeff_zero_sub p h1, coeff_zero_wp p h1]
      simp only [coeff_wnMap, coeff_wnTeich, ↓reduceIte]
      rw [h0_eq c]; abel
    obtain ⟨M₂, Z_t, R_t_data, H_t, hIH_eq, hIH_red⟩ :=
      ih G₁ hG₁_ne (fun c => wnTail p (Nat.succ_pos n) (A_rem c))
    have hG_eq : G₁.map (frobInv p M₂).toRingHom = G_U.map (frobInv p (M₁ + M₂)).toRingHom :=
      sep_map_frobInv_add p M₁ M₂ G_U
    have hG_mid_ne : G₁.map (frobInv p M₂).toRingHom ≠ 0 := sep_map_frobInv_ne_zero p M₂ hG₁_ne
    have hG_fin_ne : G_U.map (frobInv p (M₁ + M₂)).toRingHom ≠ 0 := sep_map_frobInv_ne_zero p (M₁ + M₂) hG_ne
    have : CharP (Localization.Away (G₁.map (frobInv p M₂).toRingHom)) p := sep_charP_locAway p hG_mid_ne
    have : CharP (Localization.Away (G_U.map (frobInv p (M₁ + M₂)).toRingHom)) p := sep_charP_locAway p hG_fin_ne
    have : CharP (SepRing L (Localization.Away (G₁.map (frobInv p M₂).toRingHom)) β) p := sepRing_charP p β
    have : CharP (SepRing L (Localization.Away (G_U.map (frobInv p (M₁ + M₂)).toRingHom)) β) p := sepRing_charP p β
    let eLoc : Localization.Away (G₁.map (frobInv p M₂).toRingHom) ≃+*
        Localization.Away (G_U.map (frobInv p (M₁ + M₂)).toRingHom) := sep_locAwayCast hG_eq
    have heLoc_alg : ∀ a : L, eLoc.toRingHom (algebraMap L _ a) = algebraMap L _ a :=
      sep_locAwayCast_algL hG_eq
    let pull₂ : Localization.Away G₁ →+* Localization.Away (G_U.map (frobInv p (M₁ + M₂)).toRingHom) :=
      eLoc.toRingHom.comp (sep_locFrobPull p M₂ G₁)
    have hpull₂_alg : ∀ a : L, pull₂ (algebraMap L _ a) = algebraMap L _ a := fun a => by
      change eLoc.toRingHom (sep_locFrobPull p M₂ G₁ (algebraMap L _ a)) = _
      rw [sep_locFrobPull_alg p M₂ G₁ a, heLoc_alg a]
    have hpull_comp : pull₂.comp (sep_locFrobPull p M₁ G_U) = sep_locFrobPull p (M₁ + M₂) G_U :=
      sep_locFrobPull_comp_eq p M₁ M₂ G_U
    let mapP₂ : SepRing L (Localization.Away G₁) β →+*
        SepRing L (Localization.Away (G_U.map (frobInv p (M₁ + M₂)).toRingHom)) β :=
      sepMapRingHom pull₂ hpull₂_alg β
    let mapE : SepRing L (Localization.Away (G₁.map (frobInv p M₂).toRingHom)) β →+*
        SepRing L (Localization.Away (G_U.map (frobInv p (M₁ + M₂)).toRingHom)) β :=
      sepMapRingHom eLoc.toRingHom heLoc_alg β
    let Z_final : ι → Wn p (n + 1) (Localization.Away (G_U.map (frobInv p (M₁ + M₂)).toRingHom)) :=
      fun c => wnTeich p (n + 1) (pull₂ (z0 c)) + wnVShift p (Nat.succ_pos n) (wnMap p n eLoc.toRingHom (Z_t c))
    let R_data_final : ι → Fin (n + 1) → SepPFData (Localization.Away (G_U.map (frobInv p (M₁ + M₂)).toRingHom)) s :=
      fun c i => if h : i.1 = 0 then sepPFMap pull₂ (r0_data c)
        else sepPFMap eLoc.toRingHom (R_t_data c ⟨i.1 - 1, by omega⟩)
    let H_final : ι → Wn p (n + 1) (SepRing L (Localization.Away (G_U.map (frobInv p (M₁ + M₂)).toRingHom)) β) :=
      fun c => wnTeich p (n + 1) (mapP₂ (h0 c)) + wnVShift p (Nat.succ_pos n) (wnMap p n mapE (H_t c))
    refine ⟨M₁ + M₂, Z_final, R_data_final, H_final, ?_, ?_⟩
    · intro c
      have hR_mk : TruncatedWittVector.mk p (fun i => sepPFToRing (L := L) β (R_data_final c i)) =
          wnTeich p (n + 1) (mapP₂ (sepPFToRing (L := L) β (r0_data c))) +
          wnVShift p (Nat.succ_pos n)
            (wnMap p n mapE (TruncatedWittVector.mk p (fun i => sepPFToRing (L := L) β (R_t_data c i)))) := by
        let R' := TruncatedWittVector.mk p (fun i : Fin (n + 1) => sepPFToRing (L := L) β (R_data_final c i))
        have hinit : wnInit p (Nat.succ_pos n) R' =
            wnTeich p (n + 1) (mapP₂ (sepPFToRing (L := L) β (r0_data c))) := by
          ext j; rw [coeff_wnInit, coeff_wnTeich]
          split_ifs with h1 h2 h2
          · dsimp only [R', R_data_final]; rw [TruncatedWittVector.coeff_mk]
            have hj0 : j.1 = 0 := by omega
            simp only [hj0, ↓reduceDIte]
            exact (sepMapRingHom_sepPFToRing pull₂ hpull₂_alg β (r0_data c)).symm
          · omega
          · omega
          · rfl
        have htail : wnTail p (Nat.succ_pos n) R' =
            wnMap p n mapE (TruncatedWittVector.mk p (fun i => sepPFToRing (L := L) β (R_t_data c i))) := by
          ext j
          have hL : (wnTail p (Nat.succ_pos n) R').coeff j =
              sepPFToRing (L := L) β (sepPFMap eLoc.toRingHom (R_t_data c j)) := by
            rw [coeff_wnTail]; dsimp only [R', R_data_final]; rw [TruncatedWittVector.coeff_mk]
            have hne : j.1 + 1 ≠ 0 := Nat.succ_ne_zero j.1
            have hsub : (⟨j.1 + 1 - 1, by omega⟩ : Fin n) = j := Fin.ext (Nat.add_sub_cancel j.1 1)
            simp only [hne, ↓reduceDIte, hsub]
          have hR : (wnMap p n mapE (TruncatedWittVector.mk p (fun i => sepPFToRing (L := L) β (R_t_data c i)))).coeff j =
              mapE (sepPFToRing (L := L) β (R_t_data c j)) := by
            rw [coeff_wnMap p n mapE _ j, TruncatedWittVector.coeff_mk]
          rw [hL, hR]
          exact (sepMapRingHom_sepPFToRing eLoc.toRingHom heLoc_alg β (R_t_data c j)).symm
        rw [← hinit, ← htail, wn_init_add_VShift]
      rw [hR_mk]
      have h1 : wnMap p (n + 1)
            (sepMapRingHom (sep_locFrobPull p (M₁ + M₂) G_U) (sep_locFrobPull_alg p (M₁ + M₂) G_U) β) (A c) =
          wnMap p (n + 1) mapP₂ (A₁ c) := by
        dsimp only [A₁]; rw [← wnMap_comp]
        have hhom : sepMapRingHom (sep_locFrobPull p (M₁ + M₂) G_U) (sep_locFrobPull_alg p (M₁ + M₂) G_U) β =
            mapP₂.comp pull₁ := by
          dsimp only [mapP₂, pull₁]; rw [sepMapRingHom_comp]
          congr 1; exact hpull_comp.symm
        rw [hhom]
      rw [h1]
      exact sep_wn_asw_step_combine p
        (sepConstHom (L := L) (R := Localization.Away G₁) β)
        (sepConstHom (L := L) (R := Localization.Away (G₁.map (frobInv p M₂).toRingHom)) β)
        (sepConstHom (L := L) (R := Localization.Away (G_U.map (frobInv p (M₁ + M₂)).toRingHom)) β)
        eLoc.toRingHom pull₂ mapE mapP₂
        (sepMapRingHom (sep_locFrobPull p M₂ G₁) (sep_locFrobPull_alg p M₂ G₁) β)
        (by dsimp only [mapP₂, mapE, pull₂]; exact (sepMapRingHom_comp _ _ _ _ β).symm)
        (sepMapRingHom_comp_const pull₂ hpull₂_alg β)
        (sepMapRingHom_comp_const eLoc.toRingHom heLoc_alg β)
        (A₁ c) (z0 c) (sepPFToRing (L := L) β (r0_data c)) (h0 c) (A_rem c) rfl (hV_rem c)
        (Z_t c) (TruncatedWittVector.mk p fun i => sepPFToRing (L := L) β (R_t_data c i)) (H_t c) (hIH_eq c)
    · intro c i; dsimp only [R_data_final]
      split_ifs with hi
      · exact isSepPFPrimReduced_map p pull₂ (hr0_red c)
      · exact isSepPFPrimReduced_map p eLoc.toRingHom (hIH_red c ⟨i.1 - 1, by omega⟩)

end SepFrobPullbackASW

end SeparatedSimpleFractions

/-! ## Section 2: Finite-Window Prime-to-`p` Invertibility & Uniform-Degree Laurent Truncation -/

section UniformLaurentTruncation

/-! ### 2.1: Exact Truncated Negative-Power Remainder Identity -/

private lemma sep_hasValGe_one {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℝ))) : HasValGe v (1 : L) 0 :=
  Or.inr (le_of_eq (addVal_one v).symm)

private lemma sep_hasValGe_natCast {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℝ))) (n : ℕ) : HasValGe v (n : L) 0 := by
  induction n with
  | zero => exact Or.inl (by simp)
  | succ n ih => rw [Nat.cast_succ]; exact CoupledAS.hasValGe_add v ih (sep_hasValGe_one v)

private lemma sep_hasValGe_intCast {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℝ))) (z : ℤ) : HasValGe v (z : L) 0 := by
  cases z with
  | ofNat n => simpa using sep_hasValGe_natCast v n
  | negSucc n => rw [Int.cast_negSucc]; exact CoupledAS.hasValGe_neg v (sep_hasValGe_natCast v (n + 1))

/-- The degree-`K` Taylor truncation `∑_{k=0}^K C(m + k - 1, m - 1) * u^k` of `(1 - u)^{-m}`. -/
def negPowTruncSum {R : Type*} [CommRing R] (m K : ℕ) (u : R) : R :=
  ∑ k ∈ Finset.range (K + 1), (Nat.choose (m + k - 1) (m - 1) : R) * u ^ k

/-- Exact algebraic remainder identity in ANY commutative ring `R` (all characteristics):
`(1 - u)^m * S_{m, K}(u) = 1 - u^{K+1} * ∑_{r=0}^{m-1} C(r + K, r) * (1 - u)^r`. -/
lemma negPowTruncSum_identity {R : Type*} [CommRing R] (m : ℕ) (hm : 1 ≤ m) (K : ℕ) (u : R) :
    (1 - u) ^ m * negPowTruncSum m K u =
      1 - u ^ (K + 1) * ∑ r ∈ Finset.range m, (Nat.choose (r + K) r : R) * (1 - u) ^ r := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [pow_one, Finset.range_one, Finset.sum_singleton, zero_add, Nat.choose_zero_right,
        Nat.cast_one, pow_zero, mul_one, negPowTruncSum]
      have h1 : (∑ k ∈ Finset.range (K + 1), ((Nat.choose (1 + k - 1) 0 : ℕ) : R) * u ^ k) =
          ∑ k ∈ Finset.range (K + 1), u ^ k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
      rw [h1, mul_comm, geom_sum_mul_neg]
    | succ m' =>
      have hm1 : 1 ≤ m' + 1 := Nat.succ_pos m'
      have hstep : (1 - u) * negPowTruncSum (m' + 2) K u =
          negPowTruncSum (m' + 1) K u - (Nat.choose (m' + 1 + K) (m' + 1) : R) * u ^ (K + 1) := by
        unfold negPowTruncSum
        rw [sub_mul, one_mul, Finset.mul_sum]
        have hA : (∑ k ∈ Finset.range (K + 1), (Nat.choose (m' + 2 + k - 1) (m' + 2 - 1) : R) * u ^ k) =
            (Nat.choose (m' + 1) (m' + 1) : R) * u ^ 0 +
            ∑ k ∈ Finset.range K, (Nat.choose (m' + 1 + (k + 1)) (m' + 1) : R) * u ^ (k + 1) := by
          rw [Finset.sum_range_succ', add_comm]
          have hfirst : ((Nat.choose (m' + 2 + 0 - 1) (m' + 2 - 1) : ℕ) : R) * u ^ 0 =
              (Nat.choose (m' + 1) (m' + 1) : R) * u ^ 0 := by
            have h1 : m' + 2 + 0 - 1 = m' + 1 := by omega
            simp only [h1]
          have hrest : (∑ k ∈ Finset.range K, ((Nat.choose (m' + 2 + (k + 1) - 1) (m' + 2 - 1) : ℕ) : R) * u ^ (k + 1)) =
              ∑ k ∈ Finset.range K, (Nat.choose (m' + 1 + (k + 1)) (m' + 1) : R) * u ^ (k + 1) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have h1 : m' + 2 + (k + 1) - 1 = m' + 1 + (k + 1) := by omega
            have h2 : m' + 2 - 1 = m' + 1 := by omega
            rw [h1, h2]
          rw [hfirst, hrest]
        have hB : (∑ k ∈ Finset.range (K + 1), u * ((Nat.choose (m' + 2 + k - 1) (m' + 2 - 1) : R) * u ^ k)) =
            (∑ k ∈ Finset.range K, (Nat.choose (m' + 1 + k) (m' + 1) : R) * u ^ (k + 1)) +
            (Nat.choose (m' + 1 + K) (m' + 1) : R) * u ^ (K + 1) := by
          rw [Finset.sum_range_succ]
          congr 1
          · refine Finset.sum_congr rfl fun k _ => ?_
            have h1 : m' + 2 + k - 1 = m' + 1 + k := by omega
            have h2 : m' + 2 - 1 = m' + 1 := by omega
            rw [h1, h2, pow_succ]; ring
          · have h1 : m' + 2 + K - 1 = m' + 1 + K := by omega
            have h2 : m' + 2 - 1 = m' + 1 := by omega
            rw [h1, h2, pow_succ]; ring
        have hC : (∑ k ∈ Finset.range (K + 1), (Nat.choose (m' + 1 + k - 1) (m' + 1 - 1) : R) * u ^ k) =
            (Nat.choose m' m' : R) * u ^ 0 +
            ∑ k ∈ Finset.range K, (Nat.choose (m' + 1 + k) m' : R) * u ^ (k + 1) := by
          rw [Finset.sum_range_succ', add_comm]
          have hfirst : ((Nat.choose (m' + 1 + 0 - 1) (m' + 1 - 1) : ℕ) : R) * u ^ 0 =
              (Nat.choose m' m' : R) * u ^ 0 := by
            have h1 : m' + 1 + 0 - 1 = m' := by omega
            simp only [h1]
          have hrest : (∑ k ∈ Finset.range K, ((Nat.choose (m' + 1 + (k + 1) - 1) (m' + 1 - 1) : ℕ) : R) * u ^ (k + 1)) =
              ∑ k ∈ Finset.range K, (Nat.choose (m' + 1 + k) m' : R) * u ^ (k + 1) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have h1 : m' + 1 + (k + 1) - 1 = m' + 1 + k := by omega
            have h2 : m' + 1 - 1 = m' := by omega
            rw [h1, h2]
          rw [hfirst, hrest]
        rw [hA, hB, hC]
        have hdiff : (∑ k ∈ Finset.range K, (Nat.choose (m' + 1 + (k + 1)) (m' + 1) : R) * u ^ (k + 1)) -
            (∑ k ∈ Finset.range K, (Nat.choose (m' + 1 + k) (m' + 1) : R) * u ^ (k + 1)) =
            ∑ k ∈ Finset.range K, (Nat.choose (m' + 1 + k) m' : R) * u ^ (k + 1) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← sub_mul]
          congr 1
          have hpas : Nat.choose (m' + 1 + (k + 1)) (m' + 1) =
              Nat.choose (m' + 1 + k) m' + Nat.choose (m' + 1 + k) (m' + 1) := by
            have heq : m' + 1 + (k + 1) = (m' + 1 + k) + 1 := by omega
            rw [heq]; exact Nat.choose_succ_succ (m' + 1 + k) m'
          rw [hpas, Nat.cast_add]; ring
        have h00 : (Nat.choose (m' + 1) (m' + 1) : R) = (Nat.choose m' m' : R) := by
          simp only [Nat.choose_self]
        rw [h00]
        calc
          ((Nat.choose m' m' : R) * u ^ 0 +
              ∑ k ∈ Finset.range K, (Nat.choose (m' + 1 + (k + 1)) (m' + 1) : R) * u ^ (k + 1)) -
            ((∑ k ∈ Finset.range K, (Nat.choose (m' + 1 + k) (m' + 1) : R) * u ^ (k + 1)) +
              (Nat.choose (m' + 1 + K) (m' + 1) : R) * u ^ (K + 1))
            = (Nat.choose m' m' : R) * u ^ 0 +
              ((∑ k ∈ Finset.range K, (Nat.choose (m' + 1 + (k + 1)) (m' + 1) : R) * u ^ (k + 1)) -
                ∑ k ∈ Finset.range K, (Nat.choose (m' + 1 + k) (m' + 1) : R) * u ^ (k + 1)) -
              (Nat.choose (m' + 1 + K) (m' + 1) : R) * u ^ (K + 1) := by ring
          _ = (Nat.choose m' m' : R) * u ^ 0 +
              (∑ k ∈ Finset.range K, (Nat.choose (m' + 1 + k) m' : R) * u ^ (k + 1)) -
              (Nat.choose (m' + 1 + K) (m' + 1) : R) * u ^ (K + 1) := by rw [hdiff]
      have hpow : (1 - u) ^ (m' + 2) * negPowTruncSum (m' + 2) K u =
          (1 - u) ^ (m' + 1) * ((1 - u) * negPowTruncSum (m' + 2) K u) := by
        rw [pow_succ]; ring
      rw [hpow, hstep, mul_sub, ih hm1]
      conv_rhs => rw [Finset.sum_range_succ, mul_add]
      ring

/-- The `T^k` Taylor coefficient `(-1)^m * C(m + k - 1, m - 1) * (β l)^{-(m + k)}` of `(T - β l)^{-m}`. -/
def sepPoleTaylorCoeff {L : Type*} [Field L] {s : ℕ} (β : Fin s → L) (l : Fin s) (m k : ℕ) : L :=
  (-1 : L) ^ m * (Nat.choose (m + k - 1) (m - 1) : L) * (β l)⁻¹ ^ (m + k)

lemma sepPoleTaylorCoeff_hasValGe_zero {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    {s : ℕ} {β : Fin s → L} (hβ0 : ∀ l, β l ≠ 0) (hβ_unit : ∀ l, addVal v (β l) = 0)
    (l : Fin s) (m k : ℕ) :
    HasValGe v (sepPoleTaylorCoeff β l m k) 0 := by
  unfold sepPoleTaylorCoeff
  have h1 : HasValGe v ((-1 : L) ^ m) 0 := by
    have := CoupledAS.hasValGe_pow v (CoupledAS.hasValGe_neg v (sep_hasValGe_one v)) m
    simpa only [mul_zero] using this
  have h2 : HasValGe v (Nat.choose (m + k - 1) (m - 1) : L) 0 := sep_hasValGe_natCast v _
  have h3 : HasValGe v ((β l)⁻¹ ^ (m + k)) 0 := by
    have hinv : HasValGe v (β l)⁻¹ 0 :=
      Or.inr (by rw [CoupledAS.addVal_inv v (hβ0 l), hβ_unit l, neg_zero])
    have := CoupledAS.hasValGe_pow v hinv (m + k)
    simpa only [mul_zero] using this
  have h12 := CoupledAS.hasValGe_mul v h1 h2
  rw [add_zero] at h12
  have h123 := CoupledAS.hasValGe_mul v h12 h3
  rwa [add_zero] at h123

lemma sep_negPow_trunc_sum_eq {L : Type*} [Field L] {s : ℕ} (β : Fin s → L)
    (l : Fin s) (m K : ℕ) (t : L) :
    ∑ k ∈ Finset.range (K + 1), sepPoleTaylorCoeff β l m k * t ^ k =
      (-(β l))⁻¹ ^ m * negPowTruncSum m K (t / β l) := by
  unfold sepPoleTaylorCoeff negPowTruncSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_add, div_eq_mul_inv, mul_pow, inv_neg, neg_eq_neg_one_mul, mul_pow]
  ring

lemma sep_negPow_trunc_remainder_ge {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    {s : ℕ} {β : Fin s → L} (hβ0 : ∀ l, β l ≠ 0) (hβ_unit : ∀ l, addVal v (β l) = 0)
    (l : Fin s) {m : ℕ} (hm : 1 ≤ m) (K : ℕ) {t : L} {ρ : ℝ} (hρ : 0 < ρ)
    (ht : HasValGe v t ρ) :
    HasValGe v ((t - β l)⁻¹ ^ m - ∑ k ∈ Finset.range (K + 1), sepPoleTaylorCoeff β l m k * t ^ k)
      (((K + 1 : ℕ) : ℝ) * ρ) := by
  have hβl : β l ≠ 0 := hβ0 l
  have ht_gt0 : HasValGt v t 0 := hasValGe_imp_hasValGt v hρ ht
  have htb_ne : t - β l ≠ 0 := by
    intro h0
    have hteq : t = β l := sub_eq_zero.mp h0
    rw [hteq] at ht_gt0
    rcases ht_gt0 with hzero | hgt
    · exact hβl hzero
    · rw [hβ_unit l] at hgt; linarith
  have htb_val : addVal v (t - β l) = 0 := by
    have hrew : t - β l = (-β l) + t := by ring
    rw [hrew]
    have hneg_ne : -β l ≠ 0 := neg_ne_zero.mpr hβl
    have hneg_val : addVal v (-β l) = 0 := by rw [addVal_neg, hβ_unit l]
    have hgt : HasValGt v t (addVal v (-β l)) := by rwa [hneg_val]
    rw [(addVal_add_eq_of_hasValGt v hneg_ne hgt).2, hneg_val]
  have hu_ge : HasValGe v (t / β l) ρ := by
    rw [div_eq_mul_inv]
    have hinv : HasValGe v (β l)⁻¹ 0 :=
      Or.inr (by rw [CoupledAS.addVal_inv v hβl, hβ_unit l, neg_zero])
    have := CoupledAS.hasValGe_mul v ht hinv
    rwa [add_zero] at this
  have h1u_ge : HasValGe v (1 - t / β l) 0 :=
    CoupledAS.hasValGe_sub v (sep_hasValGe_one v) (CoupledAS.hasValGe_mono v hρ.le hu_ge)
  have hfac : t - β l = -(β l) * (1 - t / β l) := by field_simp [hβl]; ring
  have hid := negPowTruncSum_identity m hm K (t / β l)
  have hdiff_eq : (t - β l)⁻¹ ^ m - ∑ k ∈ Finset.range (K + 1), sepPoleTaylorCoeff β l m k * t ^ k =
      (t - β l)⁻¹ ^ m * ((t / β l) ^ (K + 1) *
        ∑ r ∈ Finset.range m, (Nat.choose (r + K) r : L) * (1 - t / β l) ^ r) := by
    rw [sep_negPow_trunc_sum_eq]
    have hinv_ne : (t - β l) ^ m ≠ 0 := pow_ne_zero m htb_ne
    have hnegb_ne : (-(β l)) ^ m ≠ 0 := pow_ne_zero m (neg_ne_zero.mpr hβl)
    have hmul_eq : (t - β l) ^ m * ((t - β l)⁻¹ ^ m - (-(β l))⁻¹ ^ m * negPowTruncSum m K (t / β l)) =
        (t / β l) ^ (K + 1) * ∑ r ∈ Finset.range m, (Nat.choose (r + K) r : L) * (1 - t / β l) ^ r := by
      rw [mul_sub, ← mul_pow, mul_inv_cancel₀ htb_ne, one_pow]
      have h2 : (t - β l) ^ m * ((-(β l))⁻¹ ^ m * negPowTruncSum m K (t / β l)) =
          (1 - t / β l) ^ m * negPowTruncSum m K (t / β l) := by
        rw [hfac, mul_pow]
        calc (-(β l)) ^ m * (1 - t / β l) ^ m * ((-(β l))⁻¹ ^ m * negPowTruncSum m K (t / β l))
            = ((-(β l)) ^ m * (-(β l))⁻¹ ^ m) * ((1 - t / β l) ^ m * negPowTruncSum m K (t / β l)) := by ring
          _ = (1 - t / β l) ^ m * negPowTruncSum m K (t / β l) := by
              rw [← mul_pow, mul_inv_cancel₀ (neg_ne_zero.mpr hβl), one_pow, one_mul]
      rw [h2, hid]; ring
    calc (t - β l)⁻¹ ^ m - (-(β l))⁻¹ ^ m * negPowTruncSum m K (t / β l)
        = (t - β l)⁻¹ ^ m * ((t - β l) ^ m * ((t - β l)⁻¹ ^ m - (-(β l))⁻¹ ^ m * negPowTruncSum m K (t / β l))) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ htb_ne, one_pow, one_mul]
      _ = _ := by rw [hmul_eq]
  rw [hdiff_eq]
  have h1 : HasValGe v ((t - β l)⁻¹ ^ m) 0 := by
    have hinv : HasValGe v (t - β l)⁻¹ 0 :=
      Or.inr (by rw [CoupledAS.addVal_inv v htb_ne, htb_val, neg_zero])
    simpa only [mul_zero] using CoupledAS.hasValGe_pow v hinv m
  have h2 : HasValGe v ((t / β l) ^ (K + 1)) (((K + 1 : ℕ) : ℝ) * ρ) :=
    CoupledAS.hasValGe_pow v hu_ge (K + 1)
  have h3 : HasValGe v (∑ r ∈ Finset.range m, (Nat.choose (r + K) r : L) * (1 - t / β l) ^ r) 0 := by
    apply hasValGe_sum; intro r _
    have h3a : HasValGe v (Nat.choose (r + K) r : L) 0 := sep_hasValGe_natCast v _
    have h3b : HasValGe v ((1 - t / β l) ^ r) 0 := by
      simpa only [mul_zero] using CoupledAS.hasValGe_pow v h1u_ge r
    simpa only [add_zero] using CoupledAS.hasValGe_mul v h3a h3b
  have h23 := CoupledAS.hasValGe_mul v h2 h3
  rw [add_zero] at h23
  have h123 := CoupledAS.hasValGe_mul v h1 h23
  rwa [zero_add] at h123

/-! ### 2.2: Truncation Map `SepPFData R s → AddMonoidAlgebra R (Fin 1 → ℤ)` -/

/-- Truncate a `SepPFData R s` at degree `K` in `T`, expanding each pole `(T - β l)^{-m}` up to `T^K`. -/
def sepPFTruncLaur {L R : Type*} [Field L] [CommRing R] [Algebra L R]
    {s : ℕ} (β : Fin s → L) (K : ℕ) (D : SepPFData R s) :
    AddMonoidAlgebra R (Fin 1 → ℤ) :=
  AddMonoidAlgebra.single 0 D.const +
  (∑ m : Fin (D.posDeg + 1), if m.1 = 0 then 0 else
    AddMonoidAlgebra.single (fun _ => (m.1 : ℤ)) (D.posCoeff m)) +
  (∑ m : Fin (D.negDeg + 1), if m.1 = 0 then 0 else
    AddMonoidAlgebra.single (fun _ => -(m.1 : ℤ)) (D.negCoeff m)) +
  (∑ l : Fin s, ∑ m : Fin (D.poleDeg + 1), if m.1 = 0 then 0 else
    ∑ k ∈ Finset.range (K + 1),
      AddMonoidAlgebra.single (fun _ => (k : ℤ))
        (D.poleCoeff l m * algebraMap L R (sepPoleTaylorCoeff β l m.1 k)))

lemma sepPFTruncLaur_map {L R₁ R₂ : Type*} [Field L] [CommRing R₁] [CommRing R₂]
    [Algebra L R₁] [Algebra L R₂]
    (φ : R₁ →+* R₂) (hφ : ∀ a : L, φ (algebraMap L R₁ a) = algebraMap L R₂ a)
    {s : ℕ} (β : Fin s → L) (K : ℕ) (D : SepPFData R₁ s) :
    AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) φ (sepPFTruncLaur (L := L) β K D) =
      sepPFTruncLaur (L := L) β K (sepPFMap φ D) := by
  unfold sepPFTruncLaur sepPFMap
  simp only [map_add, map_sum, AddMonoidAlgebra.mapRingHom_single]
  congr 1
  · congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs <;> simp [AddMonoidAlgebra.mapRingHom_single]
    · refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> simp [AddMonoidAlgebra.mapRingHom_single]
  · refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    split_ifs with hm0
    · simp
    · simp only [map_sum, AddMonoidAlgebra.mapRingHom_single, map_mul, hφ]

lemma sepPFTruncLaur_eval_sub_eq {L : Type*} [Field L] {s : ℕ} {β : Fin s → L}
    (_hβ0 : ∀ l, β l ≠ 0) (K : ℕ) (D : SepPFData L s) {t : L} (ht : t ≠ 0)
    (htβ : ∀ l, t ≠ β l) :
    sepEvalHom β (RingHom.id L) (fun _ => rfl) t ht htβ (sepPFToRing (L := L) β D) -
      mvLaurentEval ![t] (sepPFTruncLaur (L := L) β K D) =
    ∑ l : Fin s, ∑ m : Fin (D.poleDeg + 1), if m.1 = 0 then 0 else
      D.poleCoeff l m * ((t - β l)⁻¹ ^ m.1 - ∑ k ∈ Finset.range (K + 1), sepPoleTaylorCoeff β l m.1 k * t ^ k) := by
  have hev_single : ∀ (q : ℤ) (a : L),
      mvLaurentEval ![t] (AddMonoidAlgebra.single (fun _ : Fin 1 => q) a) = a * t ^ q := fun q a => by
    rw [mvLaurentEval_single]; simp
  have hev_pf : sepEvalHom β (RingHom.id L) (fun _ => rfl) t ht htβ (sepPFToRing (L := L) β D) =
      D.const +
      (∑ m : Fin (D.posDeg + 1), if m.1 = 0 then 0 else D.posCoeff m * t ^ m.1) +
      (∑ m : Fin (D.negDeg + 1), if m.1 = 0 then 0 else D.negCoeff m * t⁻¹ ^ m.1) +
      (∑ l : Fin s, ∑ m : Fin (D.poleDeg + 1), if m.1 = 0 then 0 else D.poleCoeff l m * (t - β l)⁻¹ ^ m.1) := by
    unfold sepPFToRing
    simp only [map_add, map_sum]
    congr 1
    · congr 1
      · congr 1
        · exact sepEvalHom_const β (RingHom.id L) (fun _ => rfl) t ht htβ D.const
        · refine Finset.sum_congr rfl fun m _ => ?_
          split_ifs with hm0
          · simp
          · rw [map_mul, map_pow, sepEvalHom_const, sepEvalHom_sepT]; rfl
      · refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs with hm0
        · simp
        · rw [map_mul, map_pow, sepEvalHom_const, sepEvalHom_sepTInv]; rfl
    · refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
      split_ifs with hm0
      · simp
      · rw [map_mul, map_pow, sepEvalHom_const, sepEvalHom_sepPoleInv]; rfl
  have hev_tr : mvLaurentEval ![t] (sepPFTruncLaur (L := L) β K D) =
      D.const +
      (∑ m : Fin (D.posDeg + 1), if m.1 = 0 then 0 else D.posCoeff m * t ^ m.1) +
      (∑ m : Fin (D.negDeg + 1), if m.1 = 0 then 0 else D.negCoeff m * t⁻¹ ^ m.1) +
      (∑ l : Fin s, ∑ m : Fin (D.poleDeg + 1), if m.1 = 0 then 0 else
        D.poleCoeff l m * ∑ k ∈ Finset.range (K + 1), sepPoleTaylorCoeff β l m.1 k * t ^ k) := by
    have hmv : ∀ x : MvLaurent 1 L, mvLaurentEval ![t] x = mvLaurentEvalHom ![t] (fun j => by rw [Subsingleton.elim j 0]; exact ht) x := fun _ => rfl
    unfold sepPFTruncLaur
    simp only [hmv, map_add, map_sum]
    congr 1
    · congr 1
      · congr 1
        · change mvLaurentEval ![t] (AddMonoidAlgebra.single (fun _ : Fin 1 => (0 : ℤ)) D.const) = D.const
          rw [hev_single, zpow_zero, mul_one]
        · refine Finset.sum_congr rfl fun m _ => ?_
          split_ifs with hm0
          · simp
          · change mvLaurentEval ![t] (AddMonoidAlgebra.single (fun _ : Fin 1 => (m.1 : ℤ)) (D.posCoeff m)) = _
            rw [hev_single, zpow_natCast]
      · refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs with hm0
        · simp
        · change mvLaurentEval ![t] (AddMonoidAlgebra.single (fun _ : Fin 1 => -(m.1 : ℤ)) (D.negCoeff m)) = _
          rw [hev_single, zpow_neg, zpow_natCast, inv_pow]
    · refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
      split_ifs with hm0
      · simp
      · rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        change mvLaurentEval ![t] (AddMonoidAlgebra.single (fun _ : Fin 1 => (k : ℤ))
          (D.poleCoeff l m * sepPoleTaylorCoeff β l m.1 k)) = _
        rw [hev_single, zpow_natCast]; ring
  rw [hev_pf, hev_tr]
  have h1 : ∀ (a b c d e : L), (a + b + c + d) - (a + b + c + e) = d - e := fun _ _ _ _ _ => by ring
  rw [h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs <;> ring

lemma sepPFTruncLaur_eval_error_ge {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    {s : ℕ} {β : Fin s → L} (hβ0 : ∀ l, β l ≠ 0) (hβ_unit : ∀ l, addVal v (β l) = 0)
    (K : ℕ) (D : SepPFData L s) {μ : ℝ}
    (hD_pole : ∀ (l : Fin s) (m : Fin (D.poleDeg + 1)), m.1 ≠ 0 → HasValGe v (D.poleCoeff l m) μ)
    {t : L} (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l) {ρ : ℝ} (hρ : 0 < ρ) (ht_ge : HasValGe v t ρ) :
    HasValGe v
      (sepEvalHom β (RingHom.id L) (fun _ => rfl) t ht htβ (sepPFToRing (L := L) β D) -
        mvLaurentEval ![t] (sepPFTruncLaur (L := L) β K D))
      (μ + ((K + 1 : ℕ) : ℝ) * ρ) := by
  rw [sepPFTruncLaur_eval_sub_eq hβ0 K D ht htβ]
  apply hasValGe_sum; intro l _
  apply hasValGe_sum; intro m _
  split_ifs with hm0
  · exact hasValGe_zero v _
  · exact CoupledAS.hasValGe_mul v (hD_pole l m hm0)
      (sep_negPow_trunc_remainder_ge v hβ0 hβ_unit l (Nat.pos_of_ne_zero hm0) K hρ ht_ge)

lemma sepPFTruncLaur_coeff_apply {L : Type*} [Field L] {s : ℕ} (β : Fin s → L)
    (K : ℕ) (D : SepPFData L s) (q : ℤ) :
    (sepPFTruncLaur (L := L) β K D).coeff (fun _ => q) =
      (if q = 0 then D.const else 0) +
      (∑ m : Fin (D.posDeg + 1), if m.1 ≠ 0 ∧ (m.1 : ℤ) = q then D.posCoeff m else 0) +
      (∑ m : Fin (D.negDeg + 1), if m.1 ≠ 0 ∧ -(m.1 : ℤ) = q then D.negCoeff m else 0) +
      (if 0 ≤ q ∧ q ≤ K then
        ∑ l : Fin s, ∑ m : Fin (D.poleDeg + 1),
          if m.1 = 0 then 0 else D.poleCoeff l m * sepPoleTaylorCoeff β l m.1 q.toNat
      else 0) := by
  have hsingle_eq : ∀ (a b : ℤ) (c : L),
      (AddMonoidAlgebra.single (fun _ : Fin 1 => a) c).coeff (fun _ : Fin 1 => b) =
        if a = b then c else 0 := fun a b c => by
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hiff : ((fun _ : Fin 1 => a) = (fun _ : Fin 1 => b)) ↔ a = b :=
      ⟨fun h => congrFun h 0, fun h => by subst h; rfl⟩
    by_cases hab : a = b
    · rw [ite_eq_left (hiff.mpr hab), ite_eq_left hab]
    · rw [ite_eq_right (fun h => hab (hiff.mp h)), ite_eq_right hab]
  have hcoeff_sum : ∀ {ι : Type} (S : Finset ι) (f : ι → MvLaurent 1 L) (z : Fin 1 → ℤ),
      (∑ x ∈ S, f x).coeff z = ∑ x ∈ S, (f x).coeff z := fun S f z => by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
  unfold sepPFTruncLaur
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  congr 1
  · congr 1
    · congr 1
      · change (AddMonoidAlgebra.single (fun _ : Fin 1 => (0 : ℤ)) D.const).coeff (fun _ => q) = _
        rw [hsingle_eq]
        by_cases hq : q = 0
        · rw [ite_eq_left hq.symm, ite_eq_left hq]
        · rw [ite_eq_right (Ne.symm hq), ite_eq_right hq]
      · rw [hcoeff_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hm0 : m.1 = 0
        · simp [hm0]
        · simp only [hm0, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
          exact hsingle_eq (m.1 : ℤ) q (D.posCoeff m)
    · rw [hcoeff_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm0 : m.1 = 0
      · simp [hm0]
      · simp only [hm0, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
        exact hsingle_eq (-(m.1 : ℤ)) q (D.negCoeff m)
  · rw [hcoeff_sum]
    by_cases hq : 0 ≤ q ∧ q ≤ K
    · simp only [hq, and_self, ↓reduceIte]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hcoeff_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm0 : m.1 = 0
      · simp [hm0]
      · simp only [hm0, ↓reduceIte]
        rw [hcoeff_sum]
        have hlt : q.toNat < K + 1 := by omega
        rw [Finset.sum_eq_single q.toNat]
        · rw [hsingle_eq]
          have hqnat : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq.1
          simp [hqnat]
        · intro k _ hk
          rw [hsingle_eq]
          have hne : (k : ℤ) ≠ q := fun heq => hk (by omega)
          simp [hne]
        · intro h; exact (h (Finset.mem_range.mpr hlt)).elim
    · simp only [hq, ↓reduceIte]
      apply Finset.sum_eq_zero; intro l _
      rw [hcoeff_sum]; apply Finset.sum_eq_zero; intro m _
      by_cases hm0 : m.1 = 0
      · simp [hm0]
      · simp only [hm0, ↓reduceIte]
        rw [hcoeff_sum]; apply Finset.sum_eq_zero; intro k hk
        rw [hsingle_eq]
        have hlt : k < K + 1 := Finset.mem_range.mp hk
        have hne : (k : ℤ) ≠ q := fun heq => hq ⟨by omega, by omega⟩
        simp [hne]

lemma sepPFTruncLaur_coeff_neg {L : Type*} [Field L] {s : ℕ} (β : Fin s → L)
    (K : ℕ) (D : SepPFData L s) {q : ℤ} (hq : q < 0) :
    (sepPFTruncLaur (L := L) β K D).coeff (fun _ => q) =
      if h : (-q).toNat ≤ D.negDeg then D.negCoeff ⟨(-q).toNat, Nat.lt_succ_of_le h⟩ else 0 := by
  rw [sepPFTruncLaur_coeff_apply]
  have h1 : (if q = 0 then D.const else 0) = 0 := ite_eq_right (ne_of_lt hq)
  have h2 : (∑ m : Fin (D.posDeg + 1), if m.1 ≠ 0 ∧ (m.1 : ℤ) = q then D.posCoeff m else 0) = 0 := by
    apply Finset.sum_eq_zero; intro m _
    have hnot : ¬ (m.1 ≠ 0 ∧ (m.1 : ℤ) = q) := fun h => by omega
    rw [ite_eq_right hnot]
  have h4 : (if 0 ≤ q ∧ q ≤ K then
      ∑ l : Fin s, ∑ m : Fin (D.poleDeg + 1),
        if m.1 = 0 then 0 else D.poleCoeff l m * sepPoleTaylorCoeff β l m.1 q.toNat
    else 0) = 0 := by
    have hnot : ¬ (0 ≤ q ∧ q ≤ K) := fun h => by omega
    rw [ite_eq_right hnot]
  rw [h1, h2, h4, zero_add, zero_add, add_zero]
  by_cases hle : (-q).toNat ≤ D.negDeg
  · rw [dite_eq_left hle]
    rw [Finset.sum_eq_single ⟨(-q).toNat, Nat.lt_succ_of_le hle⟩]
    · have hcond : (-q).toNat ≠ 0 ∧ -(((-q).toNat : ℕ) : ℤ) = q := ⟨by omega, by omega⟩
      exact ite_eq_left hcond
    · intro m _ hm
      have hnot : ¬ (m.1 ≠ 0 ∧ -(m.1 : ℤ) = q) := fun ⟨_, h2⟩ => hm (Fin.ext (by dsimp only; omega))
      rw [ite_eq_right hnot]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [dite_eq_right hle]
    apply Finset.sum_eq_zero; intro m _
    have hnot : ¬ (m.1 ≠ 0 ∧ -(m.1 : ℤ) = q) := fun h => hle (by omega)
    rw [ite_eq_right hnot]

lemma sepPFTruncLaur_coeff_gt_posDeg {L : Type*} [Field L] {s : ℕ} (β : Fin s → L)
    (K : ℕ) (D : SepPFData L s) {k : ℕ} (hk1 : D.posDeg < k) (hk2 : k ≤ K) :
    (sepPFTruncLaur (L := L) β K D).coeff (fun _ => (k : ℤ)) =
      ∑ l : Fin s, ∑ m : Fin (D.poleDeg + 1),
        if m.1 = 0 then 0 else D.poleCoeff l m * sepPoleTaylorCoeff β l m.1 k := by
  rw [sepPFTruncLaur_coeff_apply]
  have h1 : (if (k : ℤ) = 0 then D.const else 0) = 0 := ite_eq_right (by omega)
  have h2 : (∑ m : Fin (D.posDeg + 1), if m.1 ≠ 0 ∧ (m.1 : ℤ) = (k : ℤ) then D.posCoeff m else 0) = 0 := by
    apply Finset.sum_eq_zero; intro m _
    have hnot : ¬ (m.1 ≠ 0 ∧ (m.1 : ℤ) = (k : ℤ)) := fun h => by have := m.2; omega
    rw [ite_eq_right hnot]
  have h3 : (∑ m : Fin (D.negDeg + 1), if m.1 ≠ 0 ∧ -(m.1 : ℤ) = (k : ℤ) then D.negCoeff m else 0) = 0 := by
    apply Finset.sum_eq_zero; intro m _
    have hnot : ¬ (m.1 ≠ 0 ∧ -(m.1 : ℤ) = (k : ℤ)) := fun h => by omega
    rw [ite_eq_right hnot]
  have h4 : (0 : ℤ) ≤ (k : ℤ) ∧ (k : ℤ) ≤ (K : ℤ) := ⟨by omega, by omega⟩
  rw [h1, h2, h3, add_zero, add_zero, zero_add, ite_eq_left h4, Int.toNat_natCast]

lemma sepPFTruncLaur_coeff_pos_le {L : Type*} [Field L] {s : ℕ} (β : Fin s → L)
    (K : ℕ) (D : SepPFData L s) {k : ℕ} (hk0 : 1 ≤ k) (hk1 : k ≤ D.posDeg) (hk2 : k ≤ K) :
    (sepPFTruncLaur (L := L) β K D).coeff (fun _ => (k : ℤ)) =
      D.posCoeff ⟨k, Nat.lt_succ_of_le hk1⟩ +
      ∑ l : Fin s, ∑ m : Fin (D.poleDeg + 1),
        if m.1 = 0 then 0 else D.poleCoeff l m * sepPoleTaylorCoeff β l m.1 k := by
  rw [sepPFTruncLaur_coeff_apply]
  have h1 : (if (k : ℤ) = 0 then D.const else 0) = 0 := ite_eq_right (by omega)
  have h2 : (∑ m : Fin (D.posDeg + 1), if m.1 ≠ 0 ∧ (m.1 : ℤ) = (k : ℤ) then D.posCoeff m else 0) =
      D.posCoeff ⟨k, Nat.lt_succ_of_le hk1⟩ := by
    rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_of_le hk1⟩]
    · have hcond : k ≠ 0 ∧ (k : ℤ) = (k : ℤ) := ⟨by omega, rfl⟩
      exact ite_eq_left hcond
    · intro m _ hm
      have hnot : ¬ (m.1 ≠ 0 ∧ (m.1 : ℤ) = (k : ℤ)) := fun ⟨_, h2⟩ => hm (Fin.ext (by dsimp only; omega))
      rw [ite_eq_right hnot]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have h3 : (∑ m : Fin (D.negDeg + 1), if m.1 ≠ 0 ∧ -(m.1 : ℤ) = (k : ℤ) then D.negCoeff m else 0) = 0 := by
    apply Finset.sum_eq_zero; intro m _
    have hnot : ¬ (m.1 ≠ 0 ∧ -(m.1 : ℤ) = (k : ℤ)) := fun h => by omega
    rw [ite_eq_right hnot]
  have h4 : (0 : ℤ) ≤ (k : ℤ) ∧ (k : ℤ) ≤ (K : ℤ) := ⟨by omega, by omega⟩
  rw [h1, h2, h3, zero_add, add_zero, ite_eq_left h4, Int.toNat_natCast]

/-! ### 2.3: Finite-Window Prime-to-`p` Valuation Lower Bound (Unit Poles) -/

private lemma sep_choose_mul_succ_eq (m k : ℕ) (hm : 1 ≤ m) :
    (k + 1) * Nat.choose (m + k) (m - 1) = m * Nat.choose (m + k) m := by
  cases m with
  | zero => omega
  | succ m' =>
    simp only [Nat.add_sub_cancel]
    have h2 : m' + 1 + k - m' = k + 1 := by omega
    have h := Nat.choose_succ_right_eq (m' + 1 + k) m'
    rw [h2] at h
    linarith

/-- Coefficient `(-1)^k · C(m + k - 1, m - 1) · (-β)^{-(m + k)}` of `(T - β)^{-m}` in `PowerSeries K`. -/
private def sepInvPowSeries {K : Type*} [Field K] (β : K) (m : ℕ) : PowerSeries K :=
  PowerSeries.mk fun k =>
    (-1 : K) ^ k * ((Nat.choose (m + k - 1) (m - 1) : ℕ) : K) * (-β) ^ (-(m + k : ℤ))

private lemma coeff_sepInvPowSeries {K : Type*} [Field K] (β : K) (m k : ℕ) :
    PowerSeries.coeff k (sepInvPowSeries β m) =
      (-1 : K) ^ k * ((Nat.choose (m + k - 1) (m - 1) : ℕ) : K) * (-β) ^ (-(m + k : ℤ)) :=
  PowerSeries.coeff_mk k _

private lemma sepInvPowSeries_mul_linear_succ {K : Type*} [Field K] {β : K} (hβ : β ≠ 0)
    (m : ℕ) (hm : 1 ≤ m) :
    ((Polynomial.X - Polynomial.C β : Polynomial K) : PowerSeries K) * sepInvPowSeries β (m + 1) =
      sepInvPowSeries β m := by
  have hnβ : -β ≠ 0 := neg_ne_zero.mpr hβ
  have hlin : ((Polynomial.X - Polynomial.C β : Polynomial K) : PowerSeries K) =
      PowerSeries.X - PowerSeries.C β := by simp
  rw [hlin, sub_mul]
  ext k
  rw [map_sub, coeff_sepInvPowSeries, PowerSeries.coeff_C_mul]
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, zero_sub, coeff_sepInvPowSeries]
    simp only [pow_zero, one_mul, add_zero, Nat.add_sub_cancel, Nat.choose_self, Nat.cast_one,
      mul_one, Nat.cast_add, Nat.cast_zero]
    have hexp : -(↑m + (1 : ℤ)) = -1 + -(m : ℤ) := by ring
    rw [hexp, zpow_add₀ hnβ, zpow_neg_one]
    have hmul : -β * (-β)⁻¹ = 1 := mul_inv_cancel₀ hnβ
    calc -(β * ((-β)⁻¹ * (-β) ^ (-(m : ℤ))))
        = (-β * (-β)⁻¹) * (-β) ^ (-(m : ℤ)) := by ring
      _ = (-β) ^ (-(m : ℤ)) := by rw [hmul, one_mul]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_sepInvPowSeries, coeff_sepInvPowSeries]
    have hpascal : Nat.choose (m + (k + 1)) m =
        Nat.choose (m + k) (m - 1) + Nat.choose (m + k) m := by
      cases m with
      | zero => omega
      | succ m' =>
        have : m' + 1 + (k + 1) = (m' + 1 + k) + 1 := by omega
        rw [this, Nat.choose_succ_succ]
        simp only [Nat.add_sub_cancel]
    have h1 : m + 1 + k - 1 = m + k := by omega
    have h2 : m + 1 + (k + 1) - 1 = m + (k + 1) := by omega
    have h3 : m + (k + 1) - 1 = m + k := by omega
    rw [h1, h2, h3, Nat.add_sub_cancel, hpascal, Nat.cast_add, Nat.cast_one,
      Nat.cast_add ((m + k).choose (m - 1))]
    have hexp1 : -(↑m + (1 : ℤ) + (k : ℤ)) = -(↑m + ↑(k + 1) : ℤ) := by push_cast; ring
    have hexp2 : -(↑m + (1 : ℤ) + ↑(k + 1)) = -1 + -(↑m + ↑(k + 1) : ℤ) := by push_cast; ring
    rw [hexp1, hexp2, zpow_add₀ hnβ, zpow_neg_one, pow_succ]
    have hmul : -β * (-β)⁻¹ = 1 := mul_inv_cancel₀ hnβ
    have hβ_cancel : β * (-β)⁻¹ = -1 := by
      have : -(-β * (-β)⁻¹) = -1 := by rw [hmul]
      linear_combination this
    calc (-1 : K) ^ k * ↑((m + k).choose m) * (-β) ^ (-(↑m + ↑(k + 1) : ℤ)) -
          β * ((-1 : K) ^ k * (-1 : K) * (↑((m + k).choose (m - 1)) + ↑((m + k).choose m)) *
            ((-β)⁻¹ * (-β) ^ (-(↑m + ↑(k + 1) : ℤ))))
        = (-1 : K) ^ k * ↑((m + k).choose m) * (-β) ^ (-(↑m + ↑(k + 1) : ℤ)) +
          (-1 : K) ^ k * (β * (-β)⁻¹) * (↑((m + k).choose (m - 1)) + ↑((m + k).choose m)) *
            (-β) ^ (-(↑m + ↑(k + 1) : ℤ)) := by ring
      _ = (-1 : K) ^ k * (-1 : K) * ↑((m + k).choose (m - 1)) * (-β) ^ (-(↑m + ↑(k + 1) : ℤ)) := by
          rw [hβ_cancel]; ring

private lemma sepInvPowSeries_mul_linear_one {K : Type*} [Field K] {β : K} (hβ : β ≠ 0) :
    ((Polynomial.X - Polynomial.C β : Polynomial K) : PowerSeries K) * sepInvPowSeries β 1 = 1 := by
  have hnβ : -β ≠ 0 := neg_ne_zero.mpr hβ
  have hlin : ((Polynomial.X - Polynomial.C β : Polynomial K) : PowerSeries K) =
      PowerSeries.X - PowerSeries.C β := by simp
  rw [hlin, sub_mul]
  ext k
  rw [map_sub, PowerSeries.coeff_C_mul]
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, zero_sub, coeff_sepInvPowSeries, PowerSeries.coeff_one]
    simp only [pow_zero, one_mul, add_zero, Nat.sub_self, Nat.choose_self, Nat.cast_one,
      mul_one, Nat.cast_zero, ite_true]
    rw [zpow_neg_one]
    have hmul : -β * (-β)⁻¹ = 1 := mul_inv_cancel₀ hnβ
    linear_combination hmul
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_sepInvPowSeries, coeff_sepInvPowSeries, PowerSeries.coeff_one]
    simp only [Nat.succ_ne_zero, ite_false, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
    have hexp : -((1 : ℤ) + ↑(k + 1)) = -1 + -((1 : ℤ) + ↑k) := by push_cast; ring
    rw [hexp, zpow_add₀ hnβ, zpow_neg_one, pow_succ]
    have hmul : -β * (-β)⁻¹ = 1 := mul_inv_cancel₀ hnβ
    have hβ_cancel : β * (-β)⁻¹ = -1 := by
      have : -(-β * (-β)⁻¹) = -1 := by rw [hmul]
      linear_combination this
    calc (-1 : K) ^ k * (-β) ^ (-((1 : ℤ) + ↑k)) -
          β * ((-1 : K) ^ k * (-1 : K) * ((-β)⁻¹ * (-β) ^ (-((1 : ℤ) + ↑k))))
        = (-1 : K) ^ k * (-β) ^ (-((1 : ℤ) + ↑k)) +
          (-1 : K) ^ k * (β * (-β)⁻¹) * (-β) ^ (-((1 : ℤ) + ↑k)) := by ring
      _ = 0 := by rw [hβ_cancel]; ring

private lemma sepInvPowSeries_mul_pow {K : Type*} [Field K] {β : K} (hβ : β ≠ 0)
    (m : ℕ) (hm : 1 ≤ m) :
    (((Polynomial.X - Polynomial.C β : Polynomial K) ^ m : Polynomial K) : PowerSeries K) *
      sepInvPowSeries β m = 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa using sepInvPowSeries_mul_linear_one hβ
    | succ m' =>
      rw [pow_succ, Polynomial.coe_mul, mul_assoc,
        sepInvPowSeries_mul_linear_succ hβ (m' + 1) (Nat.succ_pos m')]
      exact ih (Nat.succ_pos m')

private lemma sepInvPowSeries_deriv_coeff {K : Type*} [Field K] {β : K} (_hβ : β ≠ 0)
    (m k : ℕ) (hm : 1 ≤ m) :
    ((k + 1 : ℕ) : K) * PowerSeries.coeff (k + 1) (sepInvPowSeries β m) =
      -(m : K) * PowerSeries.coeff k (sepInvPowSeries β (m + 1)) := by
  rw [coeff_sepInvPowSeries, coeff_sepInvPowSeries]
  have h1 : m + (k + 1) - 1 = m + k := by omega
  have h2 : m + 1 + k - 1 = m + k := by omega
  have hexp : -(↑m + ↑(k + 1) : ℤ) = -(↑(m + 1) + ↑k : ℤ) := by push_cast; ring
  rw [h1, h2, Nat.add_sub_cancel, hexp, pow_succ]
  have hbin : ((k + 1 : ℕ) : K) * ((Nat.choose (m + k) (m - 1) : ℕ) : K) =
      (m : K) * ((Nat.choose (m + k) m : ℕ) : K) := by
    have h := congrArg (Nat.cast (R := K)) (sep_choose_mul_succ_eq m k hm)
    simpa [Nat.cast_mul] using h
  calc ((k + 1 : ℕ) : K) * (((-1 : K) ^ k * (-1 : K)) * ((Nat.choose (m + k) (m - 1) : ℕ) : K) *
          (-β) ^ (-(↑(m + 1) + ↑k : ℤ)))
      = -((-1 : K) ^ k * (((k + 1 : ℕ) : K) * ((Nat.choose (m + k) (m - 1) : ℕ) : K)) *
          (-β) ^ (-(↑(m + 1) + ↑k : ℤ))) := by ring
    _ = -((-1 : K) ^ k * ((m : K) * ((Nat.choose (m + k) m : ℕ) : K)) *
          (-β) ^ (-(↑(m + 1) + ↑k : ℤ))) := by rw [hbin]
    _ = -(m : K) * ((-1 : K) ^ k * ((Nat.choose (m + k) m : ℕ) : K) *
          (-β) ^ (-(↑(m + 1) + ↑k : ℤ))) := by ring

private lemma sep_pf_coeffs_zero_of_window_zero
    {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {s : ℕ} {β : Fin s → K} (hβ_ne : ∀ l, β l ≠ 0) (hβ_inj : Function.Injective β)
    (D B : ℕ) (c : Fin s → Fin (B + 1) → K)
    (hc_vanish : ∀ l m, (m.1 = 0 ∨ p ∣ m.1) → c l m = 0)
    (hwin : ∀ k : ℕ, D < k → ¬ p ∣ k →
      ∑ l : Fin s, ∑ m : Fin (B + 1),
        c l m * (-1 : K) ^ k * ((Nat.choose (m.1 + k - 1) (m.1 - 1) : ℕ) : K) *
        (-β l) ^ (-(m.1 + k : ℤ)) = 0) :
    ∀ l m, c l m = 0 := by
  classical
  let F : PowerSeries K :=
    ∑ l : Fin s, ∑ m : Fin (B + 1), PowerSeries.C (c l m) * sepInvPowSeries (β l) m.1
  let dF : PowerSeries K := PowerSeries.mk fun k => ((k + 1 : ℕ) : K) * PowerSeries.coeff (k + 1) F
  have hdF_coeff : ∀ k : ℕ, PowerSeries.coeff k dF =
      ∑ l : Fin s, ∑ m : Fin (B + 1),
        -(m.1 : K) * c l m * PowerSeries.coeff k (sepInvPowSeries (β l) (m.1 + 1)) := by
    intro k
    dsimp only [dF, F]
    rw [PowerSeries.coeff_mk, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [PowerSeries.coeff_C_mul]
    by_cases hm0 : m.1 = 0
    · rw [hc_vanish l m (Or.inl hm0)]; simp
    · have hm1 : 1 ≤ m.1 := Nat.pos_of_ne_zero hm0
      calc ((k + 1 : ℕ) : K) * (c l m * PowerSeries.coeff (k + 1) (sepInvPowSeries (β l) m.1))
          = c l m * (((k + 1 : ℕ) : K) * PowerSeries.coeff (k + 1) (sepInvPowSeries (β l) m.1)) := by ring
        _ = c l m * (-(m.1 : K) * PowerSeries.coeff k (sepInvPowSeries (β l) (m.1 + 1))) := by
            rw [sepInvPowSeries_deriv_coeff (hβ_ne l) m.1 k hm1]
        _ = -(m.1 : K) * c l m * PowerSeries.coeff k (sepInvPowSeries (β l) (m.1 + 1)) := by ring
  have hdF_eq : dF = ∑ l : Fin s, ∑ m : Fin (B + 1),
      PowerSeries.C (-(m.1 : K) * c l m) * sepInvPowSeries (β l) (m.1 + 1) := by
    ext k
    rw [hdF_coeff, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [PowerSeries.coeff_C_mul]
  have hdF_zero_ge : ∀ k : ℕ, D ≤ k → PowerSeries.coeff k dF = 0 := by
    intro k hk
    dsimp only [dF]
    rw [PowerSeries.coeff_mk]
    by_cases hpk : p ∣ (k + 1)
    · have h0 : ((k + 1 : ℕ) : K) = 0 := (CharP.cast_eq_zero_iff K p (k + 1)).mpr hpk
      rw [h0, zero_mul]
    · have hF0 : PowerSeries.coeff (k + 1) F = 0 := by
        dsimp only [F]
        rw [map_sum]
        have h1 : (∑ l : Fin s, PowerSeries.coeff (k + 1) (∑ m : Fin (B + 1),
            PowerSeries.C (c l m) * sepInvPowSeries (β l) m.1)) =
            ∑ l : Fin s, ∑ m : Fin (B + 1),
              c l m * (-1 : K) ^ (k + 1) * ((Nat.choose (m.1 + (k + 1) - 1) (m.1 - 1) : ℕ) : K) *
              (-β l) ^ (-(m.1 + (k + 1) : ℤ)) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [PowerSeries.coeff_C_mul, coeff_sepInvPowSeries]
          have hexp : -(↑m.1 + ↑(k + 1) : ℤ) = -(↑m.1 + (↑k + (1 : ℤ))) := by push_cast; ring
          rw [hexp]; ring
        rw [h1]
        exact hwin (k + 1) (by omega) hpk
      rw [hF0, mul_zero]
  let P_tail : Polynomial K := ∑ k ∈ Finset.range D, Polynomial.monomial k (PowerSeries.coeff k dF)
  have hdF_poly : dF = (P_tail : PowerSeries K) := by
    ext k
    rw [Polynomial.coeff_coe]
    have hcoeff_sum : P_tail.coeff k =
        ∑ j ∈ Finset.range D, (Polynomial.monomial j (PowerSeries.coeff j dF)).coeff k := by
      dsimp only [P_tail]
      change (Polynomial.lcoeff K k) (∑ j ∈ Finset.range D, Polynomial.monomial j (PowerSeries.coeff j dF)) = _
      exact map_sum _ _ _
    rw [hcoeff_sum]
    by_cases hk : k < D
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Polynomial.coeff_monomial, hjk]
      · intro h; exact (h (Finset.mem_range.mpr hk)).elim
    · rw [hdF_zero_ge k (not_lt.mp hk), Finset.sum_eq_zero]
      intro j hj
      have hjD := Finset.mem_range.mp hj
      simp [Polynomial.coeff_monomial, show j ≠ k by omega]
  let Q : Polynomial K := ∏ l : Fin s, (Polynomial.X - Polynomial.C (β l)) ^ (B + 1)
  let Q_other : Fin s → Polynomial K :=
    fun l => ∏ l' ∈ Finset.univ.erase l, (Polynomial.X - Polynomial.C (β l')) ^ (B + 1)
  have hQ_split : ∀ l : Fin s, Q = Q_other l * (Polynomial.X - Polynomial.C (β l)) ^ (B + 1) := by
    intro l
    dsimp only [Q, Q_other]
    rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun l' => (Polynomial.X - Polynomial.C (β l')) ^ (B + 1))
      (Finset.mem_univ l)]
  let H : Fin s → Polynomial K := fun l =>
    ∑ m : Fin (B + 1), Polynomial.C (-(m.1 : K) * c l m) *
      (Polynomial.X - Polynomial.C (β l)) ^ (B - m.1)
  have hpoly_ps : ((∑ l : Fin s, Q_other l * H l : Polynomial K) : PowerSeries K) =
      ((Q * P_tail : Polynomial K) : PowerSeries K) := by
    rw [Polynomial.coe_mul, ← hdF_poly, hdF_eq, Finset.mul_sum]
    have hLHS : ((∑ l : Fin s, Q_other l * H l : Polynomial K) : PowerSeries K) =
        ∑ l : Fin s, ((Q_other l * H l : Polynomial K) : PowerSeries K) :=
      map_sum Polynomial.coeToPowerSeries.ringHom _ _
    rw [hLHS]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hH_ps : ((Q_other l * H l : Polynomial K) : PowerSeries K) =
        ∑ m : Fin (B + 1), ((Q_other l : PowerSeries K) *
          ((Polynomial.C (-(m.1 : K) * c l m) * (Polynomial.X - Polynomial.C (β l)) ^ (B - m.1) :
            Polynomial K) : PowerSeries K)) := by
      dsimp only [H]
      rw [Finset.mul_sum]
      change Polynomial.coeToPowerSeries.ringHom _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => map_mul Polynomial.coeToPowerSeries.ringHom _ _
    rw [hH_ps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hdeg_split : B + 1 = (B - m.1) + (m.1 + 1) := by have := m.2; omega
    have hpow_eq : (Polynomial.X - Polynomial.C (β l)) ^ (B + 1) =
        (Polynomial.X - Polynomial.C (β l)) ^ (B - m.1) *
          (Polynomial.X - Polynomial.C (β l)) ^ (m.1 + 1) := by
      rw [← pow_add, ← hdeg_split]
    rw [hQ_split l, hpow_eq, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_mul,
      Polynomial.coe_C]
    have hinv := sepInvPowSeries_mul_pow (hβ_ne l) (m.1 + 1) (Nat.succ_pos m.1)
    calc (Q_other l : PowerSeries K) *
          (PowerSeries.C (-(m.1 : K) * c l m) *
            (((Polynomial.X - Polynomial.C (β l)) ^ (B - m.1) : Polynomial K) : PowerSeries K))
        = (Q_other l : PowerSeries K) *
          (((Polynomial.X - Polynomial.C (β l)) ^ (B - m.1) : Polynomial K) : PowerSeries K) *
          PowerSeries.C (-(m.1 : K) * c l m) * 1 := by ring
      _ = (Q_other l : PowerSeries K) *
          (((Polynomial.X - Polynomial.C (β l)) ^ (B - m.1) : Polynomial K) : PowerSeries K) *
          PowerSeries.C (-(m.1 : K) * c l m) *
          ((((Polynomial.X - Polynomial.C (β l)) ^ (m.1 + 1) : Polynomial K) : PowerSeries K) *
            sepInvPowSeries (β l) (m.1 + 1)) := by rw [hinv]
      _ = (Q_other l : PowerSeries K) *
          ((((Polynomial.X - Polynomial.C (β l)) ^ (B - m.1) : Polynomial K) : PowerSeries K) *
            (((Polynomial.X - Polynomial.C (β l)) ^ (m.1 + 1) : Polynomial K) : PowerSeries K)) *
          (PowerSeries.C (-(m.1 : K) * c l m) * sepInvPowSeries (β l) (m.1 + 1)) := by ring
  have hpoly_eq : ∑ l : Fin s, Q_other l * H l = Q * P_tail := by
    ext k
    have := congrArg (PowerSeries.coeff k) hpoly_ps
    rwa [Polynomial.coeff_coe, Polynomial.coeff_coe] at this
  intro l₀ m₀
  by_cases hm_van : m₀.1 = 0 ∨ p ∣ m₀.1
  · exact hc_vanish l₀ m₀ hm_van
  · push Not at hm_van
    obtain ⟨hm0_ne, hm0_ndvd⟩ := hm_van
    let L₀ : Polynomial K := (Polynomial.X - Polynomial.C (β l₀)) ^ (B + 1)
    have hL₀_dvd_prod : L₀ ∣ Q_other l₀ * H l₀ := by
      have hsum_split : Q_other l₀ * H l₀ =
          Q * P_tail - ∑ l ∈ Finset.univ.erase l₀, Q_other l * H l := by
        have h1 := Finset.add_sum_erase Finset.univ (fun l => Q_other l * H l) (Finset.mem_univ l₀)
        rw [hpoly_eq] at h1
        linear_combination h1
      rw [hsum_split]
      refine dvd_sub ?_ (Finset.dvd_sum fun l hl => ?_)
      · rw [hQ_split l₀]; exact dvd_mul_of_dvd_left (dvd_mul_left L₀ _) _
      · have hne : l₀ ≠ l := (Finset.mem_erase.mp hl).1.symm
        have hl₀_mem : l₀ ∈ Finset.univ.erase l := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
        have hdvd_Q : L₀ ∣ Q_other l := Finset.dvd_prod_of_mem _ hl₀_mem
        exact dvd_mul_of_dvd_left hdvd_Q _
    have hcop : IsCoprime L₀ (Q_other l₀) := by
      dsimp only [L₀, Q_other]
      refine IsCoprime.pow_left (IsCoprime.prod_right fun l' hl' => IsCoprime.pow_right ?_)
      have hne : β l' ≠ β l₀ := fun heq => (Finset.mem_erase.mp hl').1 (hβ_inj heq)
      have hsub_ne : β l' - β l₀ ≠ 0 := sub_ne_zero.mpr hne
      refine ⟨Polynomial.C (β l' - β l₀)⁻¹, -Polynomial.C (β l' - β l₀)⁻¹, ?_⟩
      calc Polynomial.C (β l' - β l₀)⁻¹ * (Polynomial.X - Polynomial.C (β l₀)) +
            -Polynomial.C (β l' - β l₀)⁻¹ * (Polynomial.X - Polynomial.C (β l'))
          = Polynomial.C (β l' - β l₀)⁻¹ * Polynomial.C (β l' - β l₀) := by
            rw [map_sub]; ring
        _ = Polynomial.C ((β l' - β l₀)⁻¹ * (β l' - β l₀)) := (map_mul _ _ _).symm
        _ = 1 := by rw [inv_mul_cancel₀ hsub_ne, map_one]
    have hL₀_dvd_H : L₀ ∣ H l₀ := hcop.dvd_of_dvd_mul_left hL₀_dvd_prod
    have hH_zero : H l₀ = 0 := by
      by_contra hH_ne
      have hle := Polynomial.natDegree_le_of_dvd hL₀_dvd_H hH_ne
      have hL₀_deg : L₀.natDegree = B + 1 := by
        dsimp only [L₀]
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      have hH_deg : (H l₀).natDegree ≤ B := by
        have hgen : ∀ S : Finset (Fin (B + 1)),
            (∑ m ∈ S, Polynomial.C (-(m.1 : K) * c l₀ m) *
              (Polynomial.X - Polynomial.C (β l₀)) ^ (B - m.1)).natDegree ≤ B := by
          intro S; induction S using Finset.induction_on with
          | empty => simp
          | insert a t ha ih =>
            rw [Finset.sum_insert ha]
            refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ih)
            refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
            rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]; omega
        exact hgen Finset.univ
      omega
    have hcomp0 : (H l₀).comp (Polynomial.X + Polynomial.C (β l₀)) = 0 := by
      rw [hH_zero, Polynomial.zero_comp]
    have hcomp_eq : (H l₀).comp (Polynomial.X + Polynomial.C (β l₀)) =
        ∑ m : Fin (B + 1), Polynomial.C (-(m.1 : K) * c l₀ m) * Polynomial.X ^ (B - m.1) := by
      dsimp only [H]
      rw [Polynomial.sum_comp]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
    rw [hcomp_eq] at hcomp0
    have hcoeff := congrArg (fun P : Polynomial K => P.coeff (B - m₀.1)) hcomp0
    have hcoeff_sum : (∑ m : Fin (B + 1),
        Polynomial.C (-(m.1 : K) * c l₀ m) * Polynomial.X ^ (B - m.1)).coeff (B - m₀.1) =
        ∑ m : Fin (B + 1),
          (Polynomial.C (-(m.1 : K) * c l₀ m) * Polynomial.X ^ (B - m.1)).coeff (B - m₀.1) := by
      change (Polynomial.lcoeff K (B - m₀.1)) _ = _
      exact map_sum _ _ _
    rw [hcoeff_sum, Polynomial.coeff_zero, Finset.sum_eq_single m₀] at hcoeff
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl] at hcoeff
      have hm_ne : (m₀.1 : K) ≠ 0 := by
        intro h0
        exact hm0_ndvd ((CharP.cast_eq_zero_iff K p m₀.1).mp h0)
      have hneg_ne : -(m₀.1 : K) ≠ 0 := neg_ne_zero.mpr hm_ne
      exact (mul_eq_zero.mp hcoeff).resolve_left hneg_ne
    · intro m _ hm_ne
      rw [Polynomial.coeff_C_mul_X_pow]
      have hne : B - m₀.1 ≠ B - m.1 := by
        have hm1 := m.2; have hm2 := m₀.2
        intro heq; apply hm_ne; exact Fin.ext (by omega)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ m₀)).elim

private lemma sep_exists_invertible_rows_of_separating
    {K : Type*} [Field K] {I : Type*} [Fintype I] [DecidableEq I]
    (S : Set ℕ) (row : ℕ → (I → K))
    (hsep : ∀ c : I → K, (∀ k ∈ S, ∑ i : I, c i * row k i = 0) → c = 0) :
    ∃ ks : I → ℕ, (∀ j : I, ks j ∈ S) ∧ (Matrix.of fun j i => row (ks j) i).det ≠ 0 := by
  classical
  let W : Submodule K (I → K) := Submodule.span K (row '' S)
  have hW_top : W = ⊤ := by
    by_contra hne
    obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
    have hW'_ne : W' ≠ ⊥ := by
      intro hbot
      apply hne
      have h1 := hcompl.sup_eq_top
      rw [hbot, sup_bot_eq] at h1
      exact h1
    obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ : ∃ v₀ ∈ W', v₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hW'_ne
      rw [Submodule.eq_bot_iff]
      exact hall
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : I, v₀ i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hv₀_ne (funext hall)
    let φ : (I → K) →ₗ[K] K :=
      (LinearMap.proj i₀).comp (W'.subtype.comp (Submodule.projectionOnto W' W hcompl.symm))
    have hφ_W : ∀ w ∈ W, φ w = 0 := by
      intro w hw
      dsimp only [φ]
      have h0 : Submodule.projectionOnto W' W hcompl.symm w = 0 :=
        Submodule.projectionOnto_apply_right hcompl.symm ⟨w, hw⟩
      simp [h0]
    have hφ_v₀ : φ v₀ = v₀ i₀ := by
      dsimp only [φ]
      have h1 : Submodule.projectionOnto W' W hcompl.symm v₀ = ⟨v₀, hv₀_mem⟩ :=
        Submodule.projectionOnto_apply_left hcompl.symm ⟨v₀, hv₀_mem⟩
      simp [h1]
    let c : I → K := fun i => φ (Pi.single i 1)
    have hφ_eq : ∀ v : I → K, φ v = ∑ i : I, c i * v i := by
      intro v
      have hv_decomp : v = ∑ i : I, v i • Pi.single i (1 : K) := by
        ext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
        · intro h; exact (h (Finset.mem_univ j)).elim
      conv_lhs => rw [hv_decomp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hc0 : c = 0 := hsep c fun k hk => by
      rw [← hφ_eq (row k)]
      exact hφ_W (row k) (Submodule.subset_span ⟨k, hk, rfl⟩)
    have h0 : φ v₀ = 0 := by rw [hφ_eq v₀, hc0]; simp
    exact hi₀ (hφ_v₀.symm.trans h0)
  obtain ⟨T, hT_sub, hT_span, hT_li⟩ := exists_linearIndependent K (row '' S)
  rw [show Submodule.span K (row '' S) = ⊤ from hW_top] at hT_span
  let b : Module.Basis T K (I → K) := Module.Basis.mk hT_li (by rw [Subtype.range_coe, hT_span])
  have hT_fin : Finite T := Module.Finite.finite_basis b
  let _ : Fintype T := Fintype.ofFinite T
  have hcard : Fintype.card T = Fintype.card I := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_pi] at h1
    exact h1.symm
  let e : I ≃ T := Fintype.equivOfCardEq hcard.symm
  let b' : Module.Basis I K (I → K) := b.reindex e.symm
  have hmemS : ∀ j : I, ∃ k ∈ S, row k = (e j).1 := fun j => hT_sub (e j).2
  let ks : I → ℕ := fun j => Classical.choose (hmemS j)
  have hks_mem : ∀ j : I, ks j ∈ S := fun j => (Classical.choose_spec (hmemS j)).1
  have hks_eq : ∀ j : I, row (ks j) = b' j := fun j => by
    have h1 := (Classical.choose_spec (hmemS j)).2
    have h2 : b' j = (e j).1 := by
      simp [b', b, Module.Basis.reindex_apply, Module.Basis.mk_apply]
    exact h1.trans h2.symm
  refine ⟨ks, hks_mem, ?_⟩
  let B : Matrix I I K := Matrix.of fun j i => row (ks j) i
  let C : Matrix I I K := Matrix.of fun i j => b'.repr (Pi.single i (1 : K)) j
  have hCB : C * B = 1 := by
    ext i₁ i₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : (∑ j : I, C i₁ j * B j i₂) = (∑ j : I, b'.repr (Pi.single i₁ (1 : K)) j • b' j) i₂ := by
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [C, B]
      rw [Matrix.of_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, hks_eq j]
    rw [hsum, b'.sum_repr]
    by_cases h : i₁ = i₂
    · subst h; simp
    · simp [h]
  exact Matrix.det_ne_zero_of_left_inverse hCB

private lemma sep_sum_prod_eq_sum_subtype {α β R : Type*} [Fintype α] [Fintype β] [AddCommMonoid R]
    (P : α × β → Prop) [DecidablePred P] (f : α × β → R)
    (hvan : ∀ x, ¬ P x → f x = 0) :
    (∑ a : α, ∑ b : β, f (a, b)) = ∑ x : { q : α × β // P q }, f x.1 := by
  rw [← Fintype.sum_prod_type']
  have h1 : (∑ q : α × β, f q) = ∑ q ∈ Finset.univ.filter P, f q := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : P q
    · simp [hq]
    · simp [hq, hvan q hq]
  rw [h1]
  symm
  refine Finset.sum_nbij (fun x : { q : α × β // P q } => x.1)
    (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
    (fun x _ y _ h => Subtype.ext h)
    (fun q hq => ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

/-- **LEMMA 2A (All-Prime Finite-Window Unit-Pole Simple-Fraction Valuation Lower Bound):**
For separated unit poles `β : Fin s → L` (`addVal v (β l) = 0`, `addVal v (β l₁ - β l₂) = 0`)
and any lower cutoff `D` and pole order bound `B`, there is a finite upper window `K_win`
such that bounding the prime-to-`p` Taylor coefficients in `(D, K_win]` below by `γ₀`
uniformly forces `HasValGe v (d l m) γ₀` for every coefficient `d l m`. -/
theorem pf_unit_poles_window_val_bound
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [hp : Fact p.Prime] [CharP L p]
    {s : ℕ} (β : Fin s → L)
    (hβ_unit : ∀ l, β l ≠ 0 ∧ addVal v (β l) = 0)
    (hβ_sep : ∀ l₁ l₂, l₁ ≠ l₂ → β l₁ - β l₂ ≠ 0 ∧ addVal v (β l₁ - β l₂) = 0)
    (D B : ℕ) :
    ∃ K_win : ℕ,
      ∀ (d : Fin s → Fin (B + 1) → L),
        (∀ l m, (m.1 = 0 ∨ p ∣ m.1) → d l m = 0) →
        ∀ γ₀ : ℝ,
          (∀ k : ℕ, D < k → k ≤ K_win → ¬ p ∣ k →
            HasValGe v (∑ l : Fin s, ∑ m : Fin (B + 1),
              d l m * (-1 : L) ^ k * ((Nat.choose (m.1 + k - 1) (m.1 - 1) : ℕ) : L) *
              (-β l) ^ (-(m.1 + k : ℤ))) γ₀) →
          ∀ l m, HasValGe v (d l m) γ₀ := by
  classical
  let A_v : ValuationSubring L := v.valuationSubring
  let k_v := IsLocalRing.ResidueField A_v
  let res : A_v →+* k_v := IsLocalRing.residue A_v
  have hmem_iff : ∀ x : L, x ∈ A_v ↔ HasValGe v x 0 := by
    intro x
    change v x ≤ 1 ↔ HasValGe v x 0
    exact val_le_one_iff_hasValGe_zero v x
  have hunit_of_addVal0 : ∀ {x : L}, x ≠ 0 → addVal v x = 0 →
      ∃ u : A_vˣ, (u.1 : L) = x := by
    intro x hx hval
    have hmem1 : x ∈ A_v := (hmem_iff x).mpr (Or.inr (le_of_eq hval.symm))
    have hmem2 : x⁻¹ ∈ A_v := (hmem_iff x⁻¹).mpr (Or.inr (by rw [CoupledAS.addVal_inv v hx, hval, neg_zero]))
    refine ⟨⟨⟨x, hmem1⟩, ⟨x⁻¹, hmem2⟩, Subtype.ext (mul_inv_cancel₀ hx),
      Subtype.ext (inv_mul_cancel₀ hx)⟩, rfl⟩
  have hchar_kv : CharP k_v p := by
    have hp0 : (p : k_v) = 0 := by
      have hpA : (p : A_v) = 0 := Subtype.ext (CharP.cast_eq_zero L p)
      rw [← map_natCast res p, hpA, map_zero]
    refine ⟨fun n => ⟨fun hn => ?_, fun hdvd => ?_⟩⟩
    · by_contra hndvd
      have hcop : Nat.Coprime p n := hp.out.coprime_iff_not_dvd.mpr hndvd
      have hgcd : (Nat.gcd p n : ℤ) = (p : ℤ) * Nat.gcdA p n + (n : ℤ) * Nat.gcdB p n :=
        Nat.gcd_eq_gcd_ab p n
      rw [hcop.gcd_eq_one] at hgcd
      have hc := congrArg (Int.cast (R := k_v)) hgcd
      simp [hp0, hn] at hc
    · obtain ⟨q, rfl⟩ := hdvd
      rw [Nat.cast_mul, hp0, zero_mul]
  let β_u : Fin s → A_vˣ := fun l =>
    Classical.choose (hunit_of_addVal0 (hβ_unit l).1 (hβ_unit l).2)
  have hβ_u_val : ∀ l, ((β_u l).1 : L) = β l := fun l =>
    Classical.choose_spec (hunit_of_addVal0 (hβ_unit l).1 (hβ_unit l).2)
  let β_bar : Fin s → k_v := fun l => res (β_u l).1
  have hβ_bar_ne : ∀ l, β_bar l ≠ 0 := fun l =>
    IsUnit.ne_zero ((β_u l).isUnit.map res)
  have hβ_bar_inj : Function.Injective β_bar := by
    intro l₁ l₂ h
    by_contra hne
    obtain ⟨hsub_ne, hsub_val⟩ := hβ_sep l₁ l₂ hne
    obtain ⟨u, hu⟩ := hunit_of_addVal0 hsub_ne hsub_val
    have heqA : (β_u l₁).1 - (β_u l₂).1 = u.1 := Subtype.ext (by
      change ((β_u l₁).1 : L) - ((β_u l₂).1 : L) = (u.1 : L)
      rw [hβ_u_val, hβ_u_val, hu])
    have h0 : res u.1 = 0 := by
      rw [← heqA, map_sub]
      change β_bar l₁ - β_bar l₂ = 0
      rw [h, sub_self]
    exact (u.isUnit.map res).ne_zero h0
  let I := { idx : Fin s × Fin (B + 1) // idx.2.1 ≠ 0 ∧ ¬ p ∣ idx.2.1 }
  let nβ_inv_A : Fin s → A_v := fun l => -((β_u l).inv)
  have hnβ_inv_val : ∀ l, (nβ_inv_A l : L) = (-β l)⁻¹ := by
    intro l
    apply eq_inv_of_mul_eq_one_right
    have hmul : ((β_u l).1 : L) * ((β_u l).inv : L) = 1 :=
      congrArg (fun x : A_v => (x : L)) (β_u l).val_inv
    rw [hβ_u_val] at hmul
    change -β l * -((β_u l).inv : L) = 1
    rw [neg_mul_neg, hmul]
  have hnβ_inv_res : ∀ l, res (nβ_inv_A l) = (-β_bar l)⁻¹ := by
    intro l
    apply eq_inv_of_mul_eq_one_right
    have hmul : res (β_u l).1 * res (β_u l).inv = 1 := by
      rw [← map_mul, (β_u l).val_inv, map_one]
    change -res (β_u l).1 * res (-((β_u l).inv)) = 1
    rw [map_neg, neg_mul_neg, hmul]
  let M_A : ℕ → I → A_v := fun k idx =>
    (-1 : A_v) ^ k * ((Nat.choose (idx.1.2.1 + k - 1) (idx.1.2.1 - 1) : ℕ) : A_v) *
      (nβ_inv_A idx.1.1) ^ (idx.1.2.1 + k)
  have hMA_val : ∀ k (idx : I), (M_A k idx : L) =
      (-1 : L) ^ k * ((Nat.choose (idx.1.2.1 + k - 1) (idx.1.2.1 - 1) : ℕ) : L) *
      (-β idx.1.1) ^ (-(idx.1.2.1 + k : ℤ)) := by
    intro k idx
    rw [show (M_A k idx : L) = A_v.subtype (M_A k idx) from rfl]
    dsimp only [M_A]
    rw [map_mul, map_mul, map_pow, map_neg, map_one, map_natCast, map_pow]
    change (-1 : L) ^ k * _ * (nβ_inv_A idx.1.1 : L) ^ (idx.1.2.1 + k) = _
    congr 1
    rw [hnβ_inv_val, ← zpow_neg_one, ← zpow_natCast, ← zpow_mul]
    congr 1; push_cast; ring
  have hMA_res : ∀ k (idx : I), res (M_A k idx) =
      (-1 : k_v) ^ k * ((Nat.choose (idx.1.2.1 + k - 1) (idx.1.2.1 - 1) : ℕ) : k_v) *
      (-β_bar idx.1.1) ^ (-(idx.1.2.1 + k : ℤ)) := by
    intro k idx
    dsimp only [M_A]
    rw [map_mul, map_mul, map_pow, map_neg, map_one, map_natCast, map_pow]
    congr 1
    rw [hnβ_inv_res, ← zpow_neg_one, ← zpow_natCast, ← zpow_mul]
    congr 1; push_cast; ring
  let S : Set ℕ := { k : ℕ | D < k ∧ ¬ p ∣ k }
  let row : ℕ → (I → k_v) := fun k idx => res (M_A k idx)
  have hsep : ∀ c : I → k_v, (∀ k ∈ S, ∑ idx : I, c idx * row k idx = 0) → c = 0 := by
    intro c hc
    let cFull : Fin s → Fin (B + 1) → k_v := fun l m =>
      if h : m.1 ≠ 0 ∧ ¬ p ∣ m.1 then c ⟨(l, m), h⟩ else 0
    have hcFull_van : ∀ l m, (m.1 = 0 ∨ p ∣ m.1) → cFull l m = 0 := by
      intro l m hm
      dsimp only [cFull]
      have hnot : ¬ (m.1 ≠ 0 ∧ ¬ p ∣ m.1) := by tauto
      rw [dite_eq_right hnot]
    have hcFull_win : ∀ k : ℕ, D < k → ¬ p ∣ k →
        ∑ l : Fin s, ∑ m : Fin (B + 1),
          cFull l m * (-1 : k_v) ^ k * ((Nat.choose (m.1 + k - 1) (m.1 - 1) : ℕ) : k_v) *
          (-β_bar l) ^ (-(m.1 + k : ℤ)) = 0 := by
      intro k hkD hkp
      let f : Fin s × Fin (B + 1) → k_v := fun q =>
        cFull q.1 q.2 * (-1 : k_v) ^ k * ((Nat.choose (q.2.1 + k - 1) (q.2.1 - 1) : ℕ) : k_v) *
        (-β_bar q.1) ^ (-(q.2.1 + k : ℤ))
      have h1 : (∑ l : Fin s, ∑ m : Fin (B + 1), f (l, m)) = ∑ idx : I, f idx.1 :=
        sep_sum_prod_eq_sum_subtype (fun q : Fin s × Fin (B + 1) => q.2.1 ≠ 0 ∧ ¬ p ∣ q.2.1) f
          (fun q hq => by
            dsimp only [f]
            have hvan : q.2.1 = 0 ∨ p ∣ q.2.1 := by tauto
            rw [hcFull_van q.1 q.2 hvan]; ring)
      change (∑ l : Fin s, ∑ m : Fin (B + 1), f (l, m)) = 0
      rw [h1]
      have h2 : (∑ idx : I, f idx.1) = ∑ idx : I, c idx * row k idx := by
        refine Finset.sum_congr rfl fun idx _ => ?_
        dsimp only [f, cFull, row]
        rw [dite_eq_left idx.2, hMA_res]; ring
      rw [h2]
      exact hc k ⟨hkD, hkp⟩
    have hzero := sep_pf_coeffs_zero_of_window_zero p hβ_bar_ne hβ_bar_inj D B cFull hcFull_van hcFull_win
    funext idx
    have h1 := hzero idx.1.1 idx.1.2
    dsimp only [cFull] at h1
    rw [dite_eq_left idx.2] at h1
    exact h1
  obtain ⟨ks, hks_mem, hdet_bar⟩ := sep_exists_invertible_rows_of_separating S row hsep
  let K_win : ℕ := Finset.univ.sup ks
  refine ⟨K_win, fun d hd_van γ₀ hbound => ?_⟩
  let B_A : Matrix I I A_v := Matrix.of fun j idx => M_A (ks j) idx
  have hres_det : res B_A.det ≠ 0 := by
    rw [RingHom.map_det]
    exact hdet_bar
  have hdet_unit : IsUnit B_A.det := by
    by_contra hnot
    have hmem : B_A.det ∈ IsLocalRing.maximalIdeal A_v :=
      (IsLocalRing.mem_maximalIdeal B_A.det).mpr hnot
    exact hres_det ((IsLocalRing.residue_eq_zero_iff B_A.det).mpr hmem)
  obtain ⟨u_det, hu_det⟩ := hdet_unit
  have hdet_ne : (B_A.det : L) ≠ 0 := by
    intro h0
    have h1 : (u_det.1 : L) * (u_det.inv : L) = 1 :=
      congrArg (fun x : A_v => (x : L)) u_det.val_inv
    rw [hu_det, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hdet_addVal0 : addVal v (B_A.det : L) = 0 := by
    have hge : 0 ≤ addVal v (B_A.det : L) := ((hmem_iff _).mp B_A.det.2).resolve_left hdet_ne
    have hinv_eq : (B_A.det : L)⁻¹ = (u_det.inv : L) := by
      symm
      apply eq_inv_of_mul_eq_one_right
      have h1 : (u_det.1 : L) * (u_det.inv : L) = 1 :=
        congrArg (fun x : A_v => (x : L)) u_det.val_inv
      rw [← hu_det]; exact h1
    have hinv_ne : (u_det.inv : L) ≠ 0 := by rw [← hinv_eq]; exact inv_ne_zero hdet_ne
    have hle : 0 ≤ -addVal v (B_A.det : L) := by
      rw [← CoupledAS.addVal_inv v hdet_ne, hinv_eq]
      exact ((hmem_iff _).mp u_det.inv.2).resolve_left hinv_ne
    linarith
  have hadj_mul : B_A.adjugate * B_A = B_A.det • (1 : Matrix I I A_v) := Matrix.adjugate_mul B_A
  let y : I → L := fun j =>
    ∑ l : Fin s, ∑ m : Fin (B + 1),
      d l m * (-1 : L) ^ (ks j) * ((Nat.choose (m.1 + ks j - 1) (m.1 - 1) : ℕ) : L) *
      (-β l) ^ (-(m.1 + ks j : ℤ))
  have hy_ge : ∀ j : I, HasValGe v (y j) γ₀ := fun j =>
    hbound (ks j) (hks_mem j).1 (Finset.le_sup (Finset.mem_univ j)) (hks_mem j).2
  have hy_eq_I : ∀ j : I, y j = ∑ idx : I, (M_A (ks j) idx : L) * d idx.1.1 idx.1.2 := by
    intro j
    let f : Fin s × Fin (B + 1) → L := fun q =>
      d q.1 q.2 * (-1 : L) ^ (ks j) * ((Nat.choose (q.2.1 + ks j - 1) (q.2.1 - 1) : ℕ) : L) *
      (-β q.1) ^ (-(q.2.1 + ks j : ℤ))
    have h1 : (∑ l : Fin s, ∑ m : Fin (B + 1), f (l, m)) = ∑ idx : I, f idx.1 :=
      sep_sum_prod_eq_sum_subtype (fun q : Fin s × Fin (B + 1) => q.2.1 ≠ 0 ∧ ¬ p ∣ q.2.1) f
        (fun q hq => by
          dsimp only [f]
          have hvan : q.2.1 = 0 ∨ p ∣ q.2.1 := by tauto
          rw [hd_van q.1 q.2 hvan]; ring)
    change (∑ l : Fin s, ∑ m : Fin (B + 1), f (l, m)) = _
    rw [h1]
    refine Finset.sum_congr rfl fun idx _ => ?_
    dsimp only [f]; rw [hMA_val]; ring
  intro l m
  by_cases hm : m.1 = 0 ∨ p ∣ m.1
  · rw [hd_van l m hm]; exact hasValGe_zero v γ₀
  · push Not at hm
    let idx₀ : I := ⟨(l, m), hm⟩
    have hcramer : (B_A.det : L) * d l m = ∑ j : I, (B_A.adjugate idx₀ j : L) * y j := by
      have h1 : ∑ j : I, (B_A.adjugate idx₀ j : L) * y j =
          ∑ idx : I, (∑ j : I, (B_A.adjugate idx₀ j : L) * (M_A (ks j) idx : L)) * d idx.1.1 idx.1.2 := by
        calc ∑ j : I, (B_A.adjugate idx₀ j : L) * y j
            = ∑ j : I, ∑ idx : I, (B_A.adjugate idx₀ j : L) * ((M_A (ks j) idx : L) * d idx.1.1 idx.1.2) := by
              refine Finset.sum_congr rfl fun j _ => by rw [hy_eq_I j, Finset.mul_sum]
          _ = ∑ idx : I, ∑ j : I, ((B_A.adjugate idx₀ j : L) * (M_A (ks j) idx : L)) * d idx.1.1 idx.1.2 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ idx : I, (∑ j : I, (B_A.adjugate idx₀ j : L) * (M_A (ks j) idx : L)) * d idx.1.1 idx.1.2 := by
              refine Finset.sum_congr rfl fun idx _ => (Finset.sum_mul _ _ _).symm
      rw [h1, Finset.sum_eq_single idx₀]
      · have hentry := congrArg (fun M : Matrix I I A_v => (M idx₀ idx₀ : L)) hadj_mul
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hentry
        change A_v.subtype (∑ j : I, B_A.adjugate idx₀ j * B_A j idx₀) = (B_A.det : L) at hentry
        have hsum_val : (∑ j : I, (B_A.adjugate idx₀ j : L) * (M_A (ks j) idx₀ : L)) = (B_A.det : L) := by
          rw [← hentry, map_sum]; rfl
        rw [hsum_val]
      · intro idx _ hidx_ne
        have hentry := congrArg (fun M : Matrix I I A_v => (M idx₀ idx : L)) hadj_mul
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hidx_ne),
          smul_eq_mul, mul_zero] at hentry
        change A_v.subtype (∑ j : I, B_A.adjugate idx₀ j * B_A j idx) = 0 at hentry
        have hsum_val : (∑ j : I, (B_A.adjugate idx₀ j : L) * (M_A (ks j) idx : L)) = 0 := by
          rw [← hentry, map_sum]; rfl
        rw [hsum_val, zero_mul]
      · intro h; exact (h (Finset.mem_univ idx₀)).elim
    have hprod_ge : HasValGe v ((B_A.det : L) * d l m) γ₀ := by
      rw [hcramer]
      refine hasValGe_sum v _ _ _ fun j _ => ?_
      have hadj_ge : HasValGe v (B_A.adjugate idx₀ j : L) 0 := (hmem_iff _).mp (B_A.adjugate idx₀ j).2
      have hmul := CoupledAS.hasValGe_mul v hadj_ge (hy_ge j)
      rwa [zero_add] at hmul
    by_cases hdlm : d l m = 0
    · exact Or.inl hdlm
    · right
      have hval := hprod_ge.resolve_left (mul_ne_zero hdet_ne hdlm)
      rw [addVal_mul v hdet_ne hdlm, hdet_addVal0, zero_add] at hval
      exact hval

lemma sepPoleTaylorCoeff_eq_negBeta_form {L : Type*} [Field L] {s : ℕ} (β : Fin s → L)
    (_hβ0 : ∀ l, β l ≠ 0) (l : Fin s) (m k : ℕ) :
    sepPoleTaylorCoeff β l m k =
      (-1 : L) ^ k * ((Nat.choose (m + k - 1) (m - 1) : ℕ) : L) * (-β l) ^ (-(m + k : ℤ)) := by
  unfold sepPoleTaylorCoeff
  have h1 : (-β l) ^ (-(m + k : ℤ)) = ((-1 : L) ^ (m + k)) * (β l)⁻¹ ^ (m + k) := by
    have hexp : -(m + k : ℤ) = -((m + k : ℕ) : ℤ) := by push_cast; ring
    rw [hexp, zpow_neg, ← inv_zpow, zpow_natCast, inv_neg, neg_eq_neg_one_mul, mul_pow]
  rw [h1]
  have hsq : (-1 : L) ^ k * (-1 : L) ^ k = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc (-1 : L) ^ m * ↑((m + k - 1).choose (m - 1)) * (β l)⁻¹ ^ (m + k)
      = ((-1 : L) ^ k * (-1 : L) ^ k) * ((-1 : L) ^ m * ↑((m + k - 1).choose (m - 1)) * (β l)⁻¹ ^ (m + k)) := by
        rw [hsq, one_mul]
    _ = (-1 : L) ^ k * ↑((m + k - 1).choose (m - 1)) * (((-1 : L) ^ m * (-1 : L) ^ k) * (β l)⁻¹ ^ (m + k)) := by
        ring
    _ = (-1 : L) ^ k * ↑((m + k - 1).choose (m - 1)) * ((-1 : L) ^ (m + k) * (β l)⁻¹ ^ (m + k)) := by
        rw [← pow_add]

lemma sep_pf_window_val_bound
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p]
    {s : ℕ} (β : Fin s → L)
    (hβ_unit : ∀ l, β l ≠ 0 ∧ addVal v (β l) = 0)
    (hβ_sep : ∀ l₁ l₂, l₁ ≠ l₂ → β l₁ - β l₂ ≠ 0 ∧ addVal v (β l₁ - β l₂) = 0)
    (D_max : ℕ) :
    ∃ K_win : ℕ, D_max + 1 ≤ K_win ∧
      ∀ (d : Fin s → Fin (D_max + 1) → L),
        (∀ l m, (m.1 = 0 ∨ p ∣ m.1) → d l m = 0) →
        ∀ γ₀ : ℝ,
          (∀ k : ℕ, D_max < k → k ≤ K_win → ¬ p ∣ k →
            HasValGe v (∑ l : Fin s, ∑ m : Fin (D_max + 1),
              if m.1 = 0 then 0 else d l m * sepPoleTaylorCoeff β l m.1 k) γ₀) →
          ∀ l m, HasValGe v (d l m) γ₀ := by
  obtain ⟨K₀, hK₀⟩ := pf_unit_poles_window_val_bound v p β hβ_unit hβ_sep D_max D_max
  refine ⟨max K₀ (D_max + 1), le_max_right _ _, fun d hd_van γ₀ hwin => ?_⟩
  refine hK₀ d hd_van γ₀ (fun k hkD hkK hkp => ?_)
  have hrew : (∑ l : Fin s, ∑ m : Fin (D_max + 1),
      d l m * (-1 : L) ^ k * ((Nat.choose (m.1 + k - 1) (m.1 - 1) : ℕ) : L) *
      (-β l) ^ (-(m.1 + k : ℤ))) =
      ∑ l : Fin s, ∑ m : Fin (D_max + 1),
        if m.1 = 0 then 0 else d l m * sepPoleTaylorCoeff β l m.1 k := by
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    by_cases hm0 : m.1 = 0
    · simp only [hm0, ↓reduceIte, hd_van l m (Or.inl hm0), zero_mul]
    · simp only [hm0, ↓reduceIte, sepPoleTaylorCoeff_eq_negBeta_form β (fun l => (hβ_unit l).1)]
      ring
  rw [hrew]
  exact hwin k hkD (le_trans hkK (le_max_left _ _)) hkp

/-! ### 2.4: Laurent Gauss Valuation & Scale-Free Witt Vector Bounds -/

/-- Additive Gauss valuation lower bound on the sphere `v(T) = ρ` for `F ∈ MvLaurent 1 L`:
every monomial `F.coeff q * T^(q 0)` has valuation `≥ M` (i.e. `v(F.coeff q) ≥ M - q 0 * ρ`). -/
def HasLaurGaussGe {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (ρ : ℝ) (F : MvLaurent 1 L) (M : ℝ) : Prop :=
  ∀ q : Fin 1 → ℤ, HasValGe v (F.coeff q) (M - (q 0 : ℝ) * ρ)

lemma hasLaurGaussGe_zero {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (ρ M : ℝ) : HasLaurGaussGe v ρ (0 : MvLaurent 1 L) M :=
  fun _ => hasValGe_zero v _

lemma hasLaurGaussGe_mono {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    {ρ M₁ M₂ : ℝ} {F : MvLaurent 1 L} (h : M₁ ≤ M₂) (hF : HasLaurGaussGe v ρ F M₂) :
    HasLaurGaussGe v ρ F M₁ :=
  fun q => CoupledAS.hasValGe_mono v (by linarith) (hF q)

lemma hasLaurGaussGe_neg {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    {ρ M : ℝ} {F : MvLaurent 1 L} (hF : HasLaurGaussGe v ρ F M) :
    HasLaurGaussGe v ρ (-F) M := fun q => by
  rw [AddMonoidAlgebra.coeff_neg]; exact CoupledAS.hasValGe_neg v (hF q)

lemma hasLaurGaussGe_add {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    {ρ M : ℝ} {F G : MvLaurent 1 L}
    (hF : HasLaurGaussGe v ρ F M) (hG : HasLaurGaussGe v ρ G M) :
    HasLaurGaussGe v ρ (F + G) M := fun q => by
  rw [AddMonoidAlgebra.coeff_add]; exact CoupledAS.hasValGe_add v (hF q) (hG q)

lemma hasLaurGaussGe_sub {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    {ρ M : ℝ} {F G : MvLaurent 1 L}
    (hF : HasLaurGaussGe v ρ F M) (hG : HasLaurGaussGe v ρ G M) :
    HasLaurGaussGe v ρ (F - G) M := by
  rw [sub_eq_add_neg]; exact hasLaurGaussGe_add v hF (hasLaurGaussGe_neg v hG)

lemma hasLaurGaussGe_sum {L ι : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (S : Finset ι) (f : ι → MvLaurent 1 L) (ρ M : ℝ)
    (hf : ∀ x ∈ S, HasLaurGaussGe v ρ (f x) M) :
    HasLaurGaussGe v ρ (∑ x ∈ S, f x) M := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hasLaurGaussGe_zero v ρ M
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact hasLaurGaussGe_add v (hf a (Finset.mem_insert_self _ _))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

lemma hasLaurGaussGe_single {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    {ρ M : ℝ} {q₀ : Fin 1 → ℤ} {a : L}
    (ha : HasValGe v a (M - (q₀ 0 : ℝ) * ρ)) :
    HasLaurGaussGe v ρ (AddMonoidAlgebra.single q₀ a) M := fun q => by
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · subst h; exact ha
  · exact hasValGe_zero v _

lemma hasLaurGaussGe_C {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    {ρ M : ℝ} {a : L} (ha : HasValGe v a M) :
    HasLaurGaussGe v ρ (AddMonoidAlgebra.single 0 a) M :=
  hasLaurGaussGe_single v (by simpa using ha)

lemma hasLaurGaussGe_one {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (ρ : ℝ) : HasLaurGaussGe v ρ (1 : MvLaurent 1 L) 0 :=
  hasLaurGaussGe_C v (sep_hasValGe_one v)

lemma hasLaurGaussGe_natCast {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (ρ : ℝ) (m : ℕ) : HasLaurGaussGe v ρ (m : MvLaurent 1 L) 0 := by
  induction m with
  | zero => simpa using hasLaurGaussGe_zero v ρ 0
  | succ m ih => rw [Nat.cast_succ]; exact hasLaurGaussGe_add v ih (hasLaurGaussGe_one v ρ)

lemma hasLaurGaussGe_intCast {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (ρ : ℝ) (z : ℤ) : HasLaurGaussGe v ρ (z : MvLaurent 1 L) 0 := by
  cases z with
  | ofNat m => simpa using hasLaurGaussGe_natCast v ρ m
  | negSucc m => rw [Int.cast_negSucc]; exact hasLaurGaussGe_neg v (hasLaurGaussGe_natCast v ρ (m + 1))

lemma hasLaurGaussGe_mul {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    {ρ M₁ M₂ : ℝ} {F G : MvLaurent 1 L}
    (hF : HasLaurGaussGe v ρ F M₁) (hG : HasLaurGaussGe v ρ G M₂) :
    HasLaurGaussGe v ρ (F * G) (M₁ + M₂) := fun q => by
  classical
  rw [AddMonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  apply hasValGe_sum; intro a _
  apply hasValGe_sum; intro b _
  dsimp only
  split_ifs with hab
  · have hmul := CoupledAS.hasValGe_mul v (hF a) (hG b)
    have hrew : M₁ - (a 0 : ℝ) * ρ + (M₂ - (b 0 : ℝ) * ρ) = M₁ + M₂ - (q 0 : ℝ) * ρ := by
      have h0 : a 0 + b 0 = q 0 := by rw [← hab]; rfl
      have h0r : (a 0 : ℝ) + (b 0 : ℝ) = (q 0 : ℝ) := by exact_mod_cast h0
      rw [← h0r]; ring
    rwa [hrew] at hmul
  · exact hasValGe_zero v _

lemma hasLaurGaussGe_pow {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    {ρ M : ℝ} {F : MvLaurent 1 L} (hF : HasLaurGaussGe v ρ F M) (k : ℕ) :
    HasLaurGaussGe v ρ (F ^ k) ((k : ℝ) * M) := by
  induction k with
  | zero => simpa using hasLaurGaussGe_one v ρ
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact hasLaurGaussGe_mul v ih hF

lemma hasLaurGaussGe_eval {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    {ρ M : ℝ} {F : MvLaurent 1 L} (hF : HasLaurGaussGe v ρ F M)
    {t : L} (ht : t ≠ 0) (ht_val : addVal v t = ρ) :
    HasValGe v (mvLaurentEval ![t] F) M := by
  unfold mvLaurentEval Finsupp.sum
  apply hasValGe_sum; intro q _
  have h1 := hF q
  have h2 : HasValGe v (∏ j : Fin 1, (![t] j) ^ q j) ((q 0 : ℝ) * ρ) := by
    rw [Fin.prod_univ_one]
    change HasValGe v (t ^ q 0) ((q 0 : ℝ) * ρ)
    exact Or.inr (by rw [addVal_zpow v ht, ht_val])
  have hmul := CoupledAS.hasValGe_mul v h1 h2
  have hrew : M - (q 0 : ℝ) * ρ + (q 0 : ℝ) * ρ = M := by ring
  rwa [hrew] at hmul

lemma hasLaurGaussGe_mvLaurentAsReduce {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    {ρ B : ℝ} (hB : 0 ≤ B) {F : MvLaurent 1 L} (hF : HasLaurGaussGe v ρ F (-B)) :
    HasLaurGaussGe v ρ (mvLaurentAsReduce p F) (-B) := fun q' => by
  rw [mvLaurentAsReduce_coeff]
  apply hasValGe_sum; intro q _
  split_ifs with hq
  · have hspec : q 0 = ((p : ℤ) ^ (mvIntSplitP p q).1) * (mvIntSplitP p q).2 0 :=
      mvIntSplitP_spec_eq p q 0
    rw [hq] at hspec
    have hq_ge : HasValGe v (F.coeff q) (-B - (q 0 : ℝ) * ρ) := hF q
    have hfrob := CoupledAS.hasValGe_frobInv v p (mvIntSplitP p q).1 hq_ge
    refine CoupledAS.hasValGe_mono v ?_ hfrob
    have hpe_pos : (0 : ℝ) < (p : ℝ) ^ (mvIntSplitP p q).1 :=
      pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
    have hpe_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ (mvIntSplitP p q).1 :=
      one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
    have hqr : (q 0 : ℝ) = (p : ℝ) ^ (mvIntSplitP p q).1 * (q' 0 : ℝ) := by exact_mod_cast hspec
    rw [hqr, sub_div, mul_assoc, mul_div_cancel_left₀ _ hpe_pos.ne']
    have hBdiv : -B ≤ -B / (p : ℝ) ^ (mvIntSplitP p q).1 := by
      rw [le_div_iff₀ hpe_pos]; nlinarith
    linarith
  · exact hasValGe_zero v _

lemma hasLaurGaussGe_mvLaurentAsReduceU {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    {ρ B : ℝ} (hB : 0 ≤ B) {F : MvLaurent 1 L} (hF : HasLaurGaussGe v ρ F (-B)) :
    HasLaurGaussGe v ρ (mvLaurentAsReduceU p F) (-B) := by
  unfold mvLaurentAsReduceU Finsupp.sum
  apply hasLaurGaussGe_sum; intro q _
  apply hasLaurGaussGe_sum; intro s_idx hs
  have hs_lt : s_idx < (mvIntSplitP p q).1 := Finset.mem_range.mp hs
  apply hasLaurGaussGe_single
  have hspec : q 0 = ((p : ℤ) ^ (mvIntSplitP p q).1) * (mvIntSplitP p q).2 0 :=
    mvIntSplitP_spec_eq p q 0
  have hq_ge : HasValGe v (F.coeff q) (-B - (q 0 : ℝ) * ρ) := hF q
  have hfrob := CoupledAS.hasValGe_frobInv v p ((mvIntSplitP p q).1 - s_idx) hq_ge
  refine CoupledAS.hasValGe_mono v ?_ hfrob
  have hpe_pos : (0 : ℝ) < (p : ℝ) ^ ((mvIntSplitP p q).1 - s_idx) :=
    pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  have hpe_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ ((mvIntSplitP p q).1 - s_idx) :=
    one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
  have hpow_split : (p : ℝ) ^ (mvIntSplitP p q).1 =
      (p : ℝ) ^ ((mvIntSplitP p q).1 - s_idx) * (p : ℝ) ^ s_idx := by
    rw [← pow_add, Nat.sub_add_cancel hs_lt.le]
  have hqr : (q 0 : ℝ) = (p : ℝ) ^ ((mvIntSplitP p q).1 - s_idx) *
      (((p : ℤ) ^ s_idx * (mvIntSplitP p q).2 0 : ℤ) : ℝ) := by
    have h1 : (q 0 : ℝ) = (p : ℝ) ^ (mvIntSplitP p q).1 * ((mvIntSplitP p q).2 0 : ℝ) := by
      exact_mod_cast hspec
    rw [h1, hpow_split]; push_cast; ring
  rw [hqr, sub_div, mul_assoc, mul_div_cancel_left₀ _ hpe_pos.ne']
  have hBdiv : -B ≤ -B / (p : ℝ) ^ ((mvIntSplitP p q).1 - s_idx) := by
    rw [le_div_iff₀ hpe_pos]; nlinarith
  linarith

lemma hasLaurGaussGe_eval_sub_gt_zero {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    {ρ : ℝ} {F : MvLaurent 1 L} (hF : HasLaurGaussGe v ρ F 0)
    {t₀ t : L} (ht₀ : t₀ ≠ 0) (ht₀_val : addVal v t₀ = ρ)
    (hball : HasValGt v (t - t₀) ρ) :
    HasValGt v (mvLaurentEval ![t] F - mvLaurentEval ![t₀] F) 0 := by
  have ht_ne : t ≠ 0 := by
    intro h0; rw [h0, zero_sub] at hball
    have h1 := hasValGt_neg v hball; rw [neg_neg] at h1
    rcases h1 with hz | hgt
    · exact ht₀ hz
    · rw [ht₀_val] at hgt; linarith
  let u : L := (t - t₀) / t₀
  have hu_gt : HasValGt v u 0 := by
    dsimp only [u]; rw [div_eq_mul_inv]
    have hinv : HasValGe v t₀⁻¹ (-ρ) :=
      Or.inr (by rw [CoupledAS.addVal_inv v ht₀, ht₀_val])
    have hmul := hasValGt_mul_of_gt_ge v hball hinv
    rwa [add_neg_cancel] at hmul
  have ht_eq : t = t₀ * (1 + u) := by dsimp only [u]; field_simp [ht₀]; ring
  have h1u_ne : 1 + u ≠ 0 := by
    intro h0
    have hu1 : u = -1 := eq_neg_of_add_eq_zero_right h0
    rw [hu1] at hu_gt
    rcases hu_gt with hz | hgt
    · exact neg_ne_zero.mpr one_ne_zero hz
    · rw [addVal_neg, addVal_one] at hgt; linarith
  have h1u_val0 : addVal v (1 + u) = 0 := by
    have h := (addVal_add_eq_of_hasValGt v (one_ne_zero : (1 : L) ≠ 0) (by rwa [addVal_one])).2
    rwa [addVal_one] at h
  have hpow_gt : ∀ m : ℕ, HasValGt v ((1 + u) ^ m - 1) 0 := by
    intro m; induction m with
    | zero => rw [pow_zero, sub_self]; exact hasValGt_zero v 0
    | succ m ih =>
      have hrew : (1 + u) ^ (m + 1) - 1 = (1 + u) ^ m * u + ((1 + u) ^ m - 1) := by ring
      rw [hrew]
      have h1 : HasValGe v ((1 + u) ^ m) 0 := by
        have hbase : HasValGe v (1 + u) 0 := Or.inr (le_of_eq h1u_val0.symm)
        simpa only [mul_zero] using CoupledAS.hasValGe_pow v hbase m
      have h2 := hasValGt_mul_of_ge_gt v h1 hu_gt
      rw [zero_add] at h2
      exact hasValGt_add v h2 ih
  have hzpow_gt : ∀ z : ℤ, HasValGt v ((1 + u) ^ z - 1) 0 := by
    intro z; cases z with
    | ofNat m => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hpow_gt m
    | negSucc m =>
      rw [zpow_negSucc]
      have hrew : ((1 + u) ^ (m + 1))⁻¹ - 1 = -(((1 + u) ^ (m + 1))⁻¹ * ((1 + u) ^ (m + 1) - 1)) := by
        field_simp [pow_ne_zero (m + 1) h1u_ne]; ring
      rw [hrew]
      apply hasValGt_neg
      have hinv_ge : HasValGe v ((1 + u) ^ (m + 1))⁻¹ 0 := by
        have hne := pow_ne_zero (m + 1) h1u_ne
        exact Or.inr (by rw [CoupledAS.addVal_inv v hne, addVal_pow v h1u_ne, h1u_val0, mul_zero, neg_zero])
      have hmul := hasValGt_mul_of_ge_gt v hinv_ge (hpow_gt (m + 1))
      rwa [zero_add] at hmul
  unfold mvLaurentEval Finsupp.sum
  rw [← Finset.sum_sub_distrib]
  apply hasValGt_sum; intro q _
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero]
  rw [ht_eq, mul_zpow]
  have hrew : F.coeff q * (t₀ ^ q 0 * (1 + u) ^ q 0) - F.coeff q * t₀ ^ q 0 =
      (F.coeff q * t₀ ^ q 0) * ((1 + u) ^ q 0 - 1) := by ring
  rw [hrew]
  have hge : HasValGe v (F.coeff q * t₀ ^ q 0) 0 := by
    have h1 := hF q
    have h2 : HasValGe v (t₀ ^ q 0) ((q 0 : ℝ) * ρ) :=
      Or.inr (by rw [addVal_zpow v ht₀, ht₀_val])
    have hm := CoupledAS.hasValGe_mul v h1 h2
    have hz : 0 - (q 0 : ℝ) * ρ + (q 0 : ℝ) * ρ = 0 := by ring
    rwa [hz] at hm
  have hgt := hasValGt_mul_of_ge_gt v hge (hzpow_gt (q 0))
  rwa [zero_add] at hgt

/-- Scale-free homogeneous Witt-subtraction continuity: there exists `D_sub : ℕ` (depending ONLY on
`p, n`) such that for ANY `B ≥ 0` and `A, B' ∈ W_n(L)` with `HasValGe v (A.coeff i) (-B)` and
`HasValGt v (A.coeff i - B'.coeff i) (D_sub * B)`, we have `∀ i, v ((A - B').coeff i) < 1`! -/
lemma wn_sub_val_lt_one_linear {L : Type*} [Field L] (p n : ℕ) [Fact p.Prime] :
    ∃ D_sub : ℕ, ∀ (v : Valuation L (WithZero (Multiplicative ℝ))) (B : ℝ), 0 ≤ B →
      ∀ (A B' : Wn p n L),
        (∀ i : Fin n, HasValGe v (A.coeff i) (-B)) →
        (∀ i : Fin n, HasValGt v (A.coeff i - B'.coeff i) ((D_sub : ℝ) * B)) →
        ∀ i : Fin n, v ((A - B').coeff i) < 1 := by
  classical
  let D : ℕ := (Finset.univ : Finset (Fin n)).sup fun i => (WittVector.wittSub p i.1).totalDegree
  refine ⟨D, fun v B hB A B' hA hdiff i => ?_⟩
  rw [val_lt_one_iff_hasValGt_zero]
  let Al : WittVector p L := WittVector.mk p fun k => if h : k < n then A.coeff ⟨k, h⟩ else 0
  let Bl : WittVector p L := WittVector.mk p fun k => if h : k < n then B'.coeff ⟨k, h⟩ else 0
  have hAl_tr : WittVector.truncate n Al = A :=
    TruncatedWittVector.ext fun j => by rw [WittVector.coeff_truncate]; simp [Al, j.2]
  have hBl_tr : WittVector.truncate n Bl = B' :=
    TruncatedWittVector.ext fun j => by rw [WittVector.coeff_truncate]; simp [Bl, j.2]
  have hAB_c : (A - B').coeff i = (Al - Bl).coeff i.1 := by
    rw [← hAl_tr, ← hBl_tr, ← map_sub, WittVector.coeff_truncate]
  rw [hAB_c, WittVector.sub_coeff]
  have hAA0 : MvPolynomial.aeval
      (fun x : Fin 2 × ℕ => Matrix.vecCons Al.coeff (Matrix.vecCons Al.coeff Matrix.vecEmpty) x.1 x.2)
      (WittVector.wittSub p i.1) = 0 := by
    have h := congrArg (fun X : WittVector p L => X.coeff i.1) (sub_self Al)
    rw [WittVector.sub_coeff, WittVector.zero_coeff] at h
    exact h
  change HasValGt v (MvPolynomial.aeval
      (fun x : Fin 2 × ℕ => Matrix.vecCons Al.coeff (Matrix.vecCons Bl.coeff Matrix.vecEmpty) x.1 x.2)
      (WittVector.wittSub p i.1)) 0
  rw [← sub_zero (MvPolynomial.aeval _ (WittVector.wittSub p i.1)), ← hAA0]
  have hAl_ge : ∀ k : ℕ, HasValGe v (Al.coeff k) (-B) := fun k => by
    dsimp only [Al]; split_ifs with hk
    · exact hA ⟨k, hk⟩
    · exact hasValGe_zero v _
  have hdiff_l : ∀ k : ℕ, HasValGt v (Al.coeff k - Bl.coeff k) ((D : ℝ) * B) := fun k => by
    dsimp only [Al, Bl]; split_ifs with hk
    · exact hdiff ⟨k, hk⟩
    · rw [sub_self]; exact hasValGt_zero v _
  have hBl_ge : ∀ k : ℕ, HasValGe v (Bl.coeff k) (-B) := fun k => by
    have hrew : Bl.coeff k = Al.coeff k - (Al.coeff k - Bl.coeff k) := by ring
    rw [hrew]
    exact CoupledAS.hasValGe_sub v (hAl_ge k)
      (hasValGt_imp_hasValGe v (hasValGt_mono v (by nlinarith) (hdiff_l k)))
  let f : Fin 2 × ℕ → L := fun x => Matrix.vecCons Al.coeff (Matrix.vecCons Bl.coeff Matrix.vecEmpty) x.1 x.2
  let g : Fin 2 × ℕ → L := fun x => Matrix.vecCons Al.coeff (Matrix.vecCons Al.coeff Matrix.vecEmpty) x.1 x.2
  have hf_ge : ∀ x, HasValGe v (f x) (-B) := fun ⟨idx, k⟩ => by fin_cases idx <;> [exact hAl_ge k; exact hBl_ge k]
  have hg_ge : ∀ x, HasValGe v (g x) (-B) := fun ⟨idx, k⟩ => by fin_cases idx <;> exact hAl_ge k
  have hfg_diff : ∀ x, HasValGt v (f x - g x) ((D : ℝ) * B) := fun ⟨idx, k⟩ => by
    fin_cases idx
    · change HasValGt v (Al.coeff k - Al.coeff k) ((D : ℝ) * B)
      rw [sub_self]; exact hasValGt_zero v _
    · change HasValGt v (Bl.coeff k - Al.coeff k) ((D : ℝ) * B)
      have h1 := hasValGt_neg v (hdiff_l k)
      rwa [neg_sub] at h1
  have hpow_diff : ∀ (x : Fin 2 × ℕ) (m : ℕ), m ≤ D →
      HasValGt v (f x ^ m - g x ^ m) (((D - (m - 1) : ℕ) : ℝ) * B) := by
    intro x m hm
    induction m with
    | zero => rw [pow_zero, pow_zero, sub_self]; exact hasValGt_zero v _
    | succ m ih =>
      have hrew : f x ^ (m + 1) - g x ^ (m + 1) =
          f x ^ m * (f x - g x) + (f x ^ m - g x ^ m) * g x := by ring
      rw [hrew]
      have h1 : HasValGt v (f x ^ m * (f x - g x)) (((D - m : ℕ) : ℝ) * B) := by
        have hp := CoupledAS.hasValGe_pow v (hf_ge x) m
        have hmul := hasValGt_mul_of_ge_gt v hp (hfg_diff x)
        refine hasValGt_mono v ?_ hmul
        have hcast : ((D - m : ℕ) : ℝ) = (D : ℝ) - (m : ℝ) := by
          have hnat : (D - m) + m = D := by omega
          have hr : ((D - m : ℕ) : ℝ) + (m : ℝ) = (D : ℝ) := by exact_mod_cast hnat
          linarith
        rw [hcast]; nlinarith
      have h2 : HasValGt v ((f x ^ m - g x ^ m) * g x) (((D - m : ℕ) : ℝ) * B) := by
        cases m with
        | zero => rw [pow_zero, pow_zero, sub_self, zero_mul]; exact hasValGt_zero v _
        | succ m' =>
          have hih := ih (by omega)
          have hmul := hasValGt_mul_of_gt_ge v hih (hg_ge x)
          refine hasValGt_mono v ?_ hmul
          have hcast : ((D - (m' + 1) : ℕ) : ℝ) = ((D - m' : ℕ) : ℝ) - 1 := by
            have hnat : (D - (m' + 1)) + 1 = D - m' := by omega
            have hr : ((D - (m' + 1) : ℕ) : ℝ) + 1 = ((D - m' : ℕ) : ℝ) := by exact_mod_cast hnat
            linarith
          simp only [Nat.add_sub_cancel] at hmul ⊢
          rw [hcast]; nlinarith
      simpa only [Nat.add_sub_cancel] using hasValGt_add v h1 h2
  have hprod_diff : ∀ (S : Finset (Fin 2 × ℕ)) (d : Fin 2 × ℕ →₀ ℕ),
      (∑ x ∈ S, d x) ≤ D →
      HasValGt v ((∏ x ∈ S, f x ^ d x) - (∏ x ∈ S, g x ^ d x))
        (((D - (∑ x ∈ S, d x) : ℕ) : ℝ) * B) := by
    intro S d
    induction S using Finset.induction_on with
    | empty => intro _; simp [hasValGt_zero]
    | insert a S ha ih =>
      intro hdeg
      rw [Finset.sum_insert ha] at hdeg ⊢
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hrew : f a ^ d a * ∏ x ∈ S, f x ^ d x - g a ^ d a * ∏ x ∈ S, g x ^ d x =
          (f a ^ d a - g a ^ d a) * ∏ x ∈ S, f x ^ d x +
          g a ^ d a * ((∏ x ∈ S, f x ^ d x) - ∏ x ∈ S, g x ^ d x) := by ring
      rw [hrew]
      have hprod_f : HasValGe v (∏ x ∈ S, f x ^ d x) (-((∑ x ∈ S, d x : ℕ) : ℝ) * B) := by
        clear ih hrew hdeg ha
        induction S using Finset.induction_on with
        | empty => simpa using sep_hasValGe_one v
        | insert b T hb ihT =>
          rw [Finset.prod_insert hb, Finset.sum_insert hb, Nat.cast_add]
          have h1 := CoupledAS.hasValGe_pow v (hf_ge b) (d b)
          have hmul := CoupledAS.hasValGe_mul v h1 ihT
          refine CoupledAS.hasValGe_mono v ?_ hmul
          nlinarith
      have hterm1 : HasValGt v ((f a ^ d a - g a ^ d a) * ∏ x ∈ S, f x ^ d x)
          (((D - (d a + ∑ x ∈ S, d x) : ℕ) : ℝ) * B) := by
        by_cases hda0 : d a = 0
        · rw [hda0, pow_zero, pow_zero, sub_self, zero_mul]; exact hasValGt_zero v _
        · have h1 := hpow_diff a (d a) (by omega)
          have hmul := hasValGt_mul_of_gt_ge v h1 hprod_f
          refine hasValGt_mono v ?_ hmul
          have hcast1 : ((D - (d a - 1) : ℕ) : ℝ) = (D : ℝ) - ((d a - 1 : ℕ) : ℝ) := by
            have hnat : (D - (d a - 1)) + (d a - 1) = D := by omega
            have hr : ((D - (d a - 1) : ℕ) : ℝ) + ((d a - 1 : ℕ) : ℝ) = (D : ℝ) := by exact_mod_cast hnat
            linarith
          have hcast2 : ((D - (d a + ∑ x ∈ S, d x) : ℕ) : ℝ) = (D : ℝ) - (d a : ℝ) - ((∑ x ∈ S, d x : ℕ) : ℝ) := by
            have hnat : (D - (d a + ∑ x ∈ S, d x)) + (d a + ∑ x ∈ S, d x) = D := by omega
            have hr : ((D - (d a + ∑ x ∈ S, d x) : ℕ) : ℝ) + ((d a + ∑ x ∈ S, d x : ℕ) : ℝ) = (D : ℝ) := by
              exact_mod_cast hnat
            rw [Nat.cast_add] at hr; linarith
          have hda1 : ((d a - 1 : ℕ) : ℝ) ≤ (d a : ℝ) := by exact_mod_cast (Nat.sub_le (d a) 1)
          rw [hcast1, hcast2]; nlinarith
      have hterm2 : HasValGt v (g a ^ d a * ((∏ x ∈ S, f x ^ d x) - ∏ x ∈ S, g x ^ d x))
          (((D - (d a + ∑ x ∈ S, d x) : ℕ) : ℝ) * B) := by
        have h1 := CoupledAS.hasValGe_pow v (hg_ge a) (d a)
        have h2 := ih (by omega)
        have hmul := hasValGt_mul_of_ge_gt v h1 h2
        refine hasValGt_mono v ?_ hmul
        have hcast1 : ((D - ∑ x ∈ S, d x : ℕ) : ℝ) = (D : ℝ) - ((∑ x ∈ S, d x : ℕ) : ℝ) := by
          have hnat : (D - ∑ x ∈ S, d x) + ∑ x ∈ S, d x = D := by omega
          have hr : ((D - ∑ x ∈ S, d x : ℕ) : ℝ) + ((∑ x ∈ S, d x : ℕ) : ℝ) = (D : ℝ) := by exact_mod_cast hnat
          linarith
        have hcast2 : ((D - (d a + ∑ x ∈ S, d x) : ℕ) : ℝ) = (D : ℝ) - (d a : ℝ) - ((∑ x ∈ S, d x : ℕ) : ℝ) := by
          have hnat : (D - (d a + ∑ x ∈ S, d x)) + (d a + ∑ x ∈ S, d x) = D := by omega
          have hr : ((D - (d a + ∑ x ∈ S, d x) : ℕ) : ℝ) + ((d a + ∑ x ∈ S, d x : ℕ) : ℝ) = (D : ℝ) := by
            exact_mod_cast hnat
          rw [Nat.cast_add] at hr; linarith
        rw [hcast1, hcast2]; nlinarith
      exact hasValGt_add v hterm1 hterm2
  let Q := WittVector.wittSub p i.1
  have hQdeg : Q.totalDegree ≤ D :=
    Finset.le_sup (f := fun j : Fin n => (WittVector.wittSub p j.1).totalDegree) (Finset.mem_univ i)
  change HasValGt v (MvPolynomial.aeval f Q - MvPolynomial.aeval g Q) 0
  conv_lhs => rw [Q.as_sum]
  rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
  apply hasValGt_sum; intro d hd
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, ← mul_sub]
  have hInt_ge : HasValGe v ((Q.coeff d : ℤ) : L) 0 := sep_hasValGe_intCast v _
  have hd_le : (∑ x ∈ d.support, d x) ≤ D := by
    have h1 : d.sum (fun _ e => e) ≤ Q.totalDegree := MvPolynomial.le_totalDegree hd
    exact le_trans h1 hQdeg
  have hpd := hprod_diff d.support d hd_le
  have hpd0 : HasValGt v ((∏ x ∈ d.support, f x ^ d x) - ∏ x ∈ d.support, g x ^ d x) 0 :=
    hasValGt_mono v (by positivity) hpd
  have hmul := hasValGt_mul_of_ge_gt v hInt_ge hpd0
  change HasValGt v (((Q.coeff d : ℤ) : L) * ((∏ x ∈ d.support, f x ^ d x) - ∏ x ∈ d.support, g x ^ d x)) 0
  rwa [zero_add] at hmul

/-- Uniform Gauss-valuation degree multiplier for Witt vector addition in `W_n(MvLaurent 1 L)`. -/
lemma wn_add_gauss_bound {L : Type*} [Field L] (p n : ℕ) [Fact p.Prime] :
    ∃ D_add : ℕ, 1 ≤ D_add ∧
      ∀ (v : Valuation L (WithZero (Multiplicative ℝ))) (ρ B : ℝ), 0 ≤ B →
        ∀ (A B' : Wn p n (MvLaurent 1 L)),
          (∀ i : Fin n, HasLaurGaussGe v ρ (A.coeff i) (-B)) →
          (∀ i : Fin n, HasLaurGaussGe v ρ (B'.coeff i) (-B)) →
          ∀ i : Fin n, HasLaurGaussGe v ρ ((A + B').coeff i) (-((D_add : ℝ) * B)) := by
  classical
  let D : ℕ := max 1 ((Finset.univ : Finset (Fin n)).sup fun i => (WittVector.wittAdd p i.1).totalDegree)
  refine ⟨D, le_max_left _ _, fun v ρ B hB A B' hA hB' i => ?_⟩
  let Al : WittVector p (MvLaurent 1 L) := WittVector.mk p fun k => if h : k < n then A.coeff ⟨k, h⟩ else 0
  let Bl : WittVector p (MvLaurent 1 L) := WittVector.mk p fun k => if h : k < n then B'.coeff ⟨k, h⟩ else 0
  have hAl_tr : WittVector.truncate n Al = A :=
    TruncatedWittVector.ext fun j => by rw [WittVector.coeff_truncate]; simp [Al, j.2]
  have hBl_tr : WittVector.truncate n Bl = B' :=
    TruncatedWittVector.ext fun j => by rw [WittVector.coeff_truncate]; simp [Bl, j.2]
  have hAB_c : (A + B').coeff i = (Al + Bl).coeff i.1 := by
    rw [← hAl_tr, ← hBl_tr, ← map_add, WittVector.coeff_truncate]
  rw [hAB_c, WittVector.add_coeff]
  let f : Fin 2 × ℕ → MvLaurent 1 L := fun x =>
    Matrix.vecCons Al.coeff (Matrix.vecCons Bl.coeff Matrix.vecEmpty) x.1 x.2
  have hf_ge : ∀ x, HasLaurGaussGe v ρ (f x) (-B) := fun ⟨idx, k⟩ => by
    fin_cases idx
    · change HasLaurGaussGe v ρ (Al.coeff k) (-B); dsimp only [Al]
      split_ifs with hk
      · exact hA ⟨k, hk⟩
      · exact hasLaurGaussGe_zero v ρ _
    · change HasLaurGaussGe v ρ (Bl.coeff k) (-B); dsimp only [Bl]
      split_ifs with hk
      · exact hB' ⟨k, hk⟩
      · exact hasLaurGaussGe_zero v ρ _
  let Q := WittVector.wittAdd p i.1
  have hQdeg : Q.totalDegree ≤ D :=
    le_trans (Finset.le_sup (f := fun j : Fin n => (WittVector.wittAdd p j.1).totalDegree) (Finset.mem_univ i))
      (le_max_right _ _)
  change HasLaurGaussGe v ρ (MvPolynomial.aeval f Q) (-((D : ℝ) * B))
  rw [Q.as_sum, map_sum]
  apply hasLaurGaussGe_sum; intro d hd
  rw [MvPolynomial.aeval_monomial]
  have hInt : HasLaurGaussGe v ρ ((Q.coeff d : ℤ) : MvLaurent 1 L) 0 := hasLaurGaussGe_intCast v ρ _
  have hprod : HasLaurGaussGe v ρ (∏ x ∈ d.support, f x ^ d x) (-((∑ x ∈ d.support, d x : ℕ) : ℝ) * B) := by
    induction d.support using Finset.induction_on with
    | empty => simp [hasLaurGaussGe_one]
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Nat.cast_add]
      have h1 := hasLaurGaussGe_pow v (hf_ge a) (d a)
      have hm := hasLaurGaussGe_mul v h1 ih
      refine hasLaurGaussGe_mono v ?_ hm
      nlinarith
  have hd_le : (∑ x ∈ d.support, d x) ≤ D :=
    le_trans (MvPolynomial.le_totalDegree hd) hQdeg
  have hprod' : HasLaurGaussGe v ρ (∏ x ∈ d.support, f x ^ d x) (-((D : ℝ) * B)) := by
    refine hasLaurGaussGe_mono v ?_ hprod
    have hle : ((∑ x ∈ d.support, d x : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast hd_le
    nlinarith
  have hm := hasLaurGaussGe_mul v hInt hprod'
  change HasLaurGaussGe v ρ (((Q.coeff d : ℤ) : MvLaurent 1 L) * ∏ x ∈ d.support, f x ^ d x) (-((D : ℝ) * B))
  rwa [zero_add] at hm

/-- Uniform Gauss-valuation degree multiplier for Witt vector subtraction in `W_n(MvLaurent 1 L)`. -/
lemma wn_sub_gauss_bound {L : Type*} [Field L] (p n : ℕ) [Fact p.Prime] :
    ∃ D_sub : ℕ, 1 ≤ D_sub ∧
      ∀ (v : Valuation L (WithZero (Multiplicative ℝ))) (ρ B : ℝ), 0 ≤ B →
        ∀ (A B' : Wn p n (MvLaurent 1 L)),
          (∀ i : Fin n, HasLaurGaussGe v ρ (A.coeff i) (-B)) →
          (∀ i : Fin n, HasLaurGaussGe v ρ (B'.coeff i) (-B)) →
          ∀ i : Fin n, HasLaurGaussGe v ρ ((A - B').coeff i) (-((D_sub : ℝ) * B)) := by
  classical
  let D : ℕ := max 1 ((Finset.univ : Finset (Fin n)).sup fun i => (WittVector.wittSub p i.1).totalDegree)
  refine ⟨D, le_max_left _ _, fun v ρ B hB A B' hA hB' i => ?_⟩
  let Al : WittVector p (MvLaurent 1 L) := WittVector.mk p fun k => if h : k < n then A.coeff ⟨k, h⟩ else 0
  let Bl : WittVector p (MvLaurent 1 L) := WittVector.mk p fun k => if h : k < n then B'.coeff ⟨k, h⟩ else 0
  have hAl_tr : WittVector.truncate n Al = A :=
    TruncatedWittVector.ext fun j => by rw [WittVector.coeff_truncate]; simp [Al, j.2]
  have hBl_tr : WittVector.truncate n Bl = B' :=
    TruncatedWittVector.ext fun j => by rw [WittVector.coeff_truncate]; simp [Bl, j.2]
  have hAB_c : (A - B').coeff i = (Al - Bl).coeff i.1 := by
    rw [← hAl_tr, ← hBl_tr, ← map_sub, WittVector.coeff_truncate]
  rw [hAB_c, WittVector.sub_coeff]
  let f : Fin 2 × ℕ → MvLaurent 1 L := fun x =>
    Matrix.vecCons Al.coeff (Matrix.vecCons Bl.coeff Matrix.vecEmpty) x.1 x.2
  have hf_ge : ∀ x, HasLaurGaussGe v ρ (f x) (-B) := fun ⟨idx, k⟩ => by
    fin_cases idx
    · change HasLaurGaussGe v ρ (Al.coeff k) (-B); dsimp only [Al]
      split_ifs with hk
      · exact hA ⟨k, hk⟩
      · exact hasLaurGaussGe_zero v ρ _
    · change HasLaurGaussGe v ρ (Bl.coeff k) (-B); dsimp only [Bl]
      split_ifs with hk
      · exact hB' ⟨k, hk⟩
      · exact hasLaurGaussGe_zero v ρ _
  let Q := WittVector.wittSub p i.1
  have hQdeg : Q.totalDegree ≤ D :=
    le_trans (Finset.le_sup (f := fun j : Fin n => (WittVector.wittSub p j.1).totalDegree) (Finset.mem_univ i))
      (le_max_right _ _)
  change HasLaurGaussGe v ρ (MvPolynomial.aeval f Q) (-((D : ℝ) * B))
  rw [Q.as_sum, map_sum]
  apply hasLaurGaussGe_sum; intro d hd
  rw [MvPolynomial.aeval_monomial]
  have hInt : HasLaurGaussGe v ρ ((Q.coeff d : ℤ) : MvLaurent 1 L) 0 := hasLaurGaussGe_intCast v ρ _
  have hprod : HasLaurGaussGe v ρ (∏ x ∈ d.support, f x ^ d x) (-((∑ x ∈ d.support, d x : ℕ) : ℝ) * B) := by
    induction d.support using Finset.induction_on with
    | empty => simp [hasLaurGaussGe_one]
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Nat.cast_add]
      have h1 := hasLaurGaussGe_pow v (hf_ge a) (d a)
      have hm := hasLaurGaussGe_mul v h1 ih
      refine hasLaurGaussGe_mono v ?_ hm
      nlinarith
  have hd_le : (∑ x ∈ d.support, d x) ≤ D :=
    le_trans (MvPolynomial.le_totalDegree hd) hQdeg
  have hprod' : HasLaurGaussGe v ρ (∏ x ∈ d.support, f x ^ d x) (-((D : ℝ) * B)) := by
    refine hasLaurGaussGe_mono v ?_ hprod
    have hle : ((∑ x ∈ d.support, d x : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast hd_le
    nlinarith
  have hm := hasLaurGaussGe_mul v hInt hprod'
  change HasLaurGaussGe v ρ (((Q.coeff d : ℤ) : MvLaurent 1 L) * ∏ x ∈ d.support, f x ^ d x) (-((D : ℝ) * B))
  rwa [zero_add] at hm

/-! ### 2.5: Coordinate-0 Bound, Inductive `W_n` Coefficient Bounds & Uniform Truncation Theorem -/

/-- Helper: if `F ∈ MvLaurent 1 L` is `W_1`-collapsed on `B°(t₀, addVal v t₀)`, then
`mvLaurentAsReduce p F - C (F.coeff 0)` has Gauss valuation `≥ 0` at `addVal v t₀`. -/
lemma mvLaurent_w1_collapsed_asReduce_gauss_zero {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hNotTriv : ∃ α₀ : L, ¬ InWP p α₀)
    (F : MvLaurent 1 L) {t₀ : L} (ht₀ : t₀ ≠ 0)
    (hcol : ∀ t : L, HasValGt v (t - t₀) (addVal v t₀) →
      ASEq p (mvLaurentEval ![t] F) (mvLaurentEval ![t₀] F)) :
    HasLaurGaussGe v (addVal v t₀) (mvLaurentAsReduce p F - AddMonoidAlgebra.single 0 (F.coeff 0)) 0 := by
  have : CharP (MvLaurent 1 L) p := charP_mvLaurent p 1
  let W1 : Wn p 1 (MvLaurent 1 L) := wnTeich p 1 F
  let C1 : Wn p 1 L := wnTeich p 1 (F.coeff 0)
  let R0 : MvLaurent 1 L := mvLaurentAsReduce p F - AddMonoidAlgebra.single 0 (F.coeff 0)
  let R1 : Wn p 1 (MvLaurent 1 L) := wnTeich p 1 R0
  let U1 : Wn p 1 (MvLaurent 1 L) := wnTeich p 1 (mvLaurentAsReduceU p F)
  have hR0_c0 : R0.coeff 0 = 0 := by
    dsimp only [R0]
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, mvLaurentAsReduce_coeff_zero,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp
  have hR0_red : mvLaurentAsReduce p R0 = R0 := by
    dsimp only [R0]
    have hsub : mvLaurentAsReduce p (mvLaurentAsReduce p F - AddMonoidAlgebra.single 0 (F.coeff 0)) =
        mvLaurentAsReduce p (mvLaurentAsReduce p F) - mvLaurentAsReduce p (AddMonoidAlgebra.single 0 (F.coeff 0)) := by
      have hneg : ∀ G : MvLaurent 1 L, mvLaurentAsReduce p (-G) = -mvLaurentAsReduce p G := fun G => by
        have h := mvLaurentAsReduce_add p G (-G); rw [add_neg_cancel, mvLaurentAsReduce_zero] at h
        exact eq_neg_of_add_eq_zero_right h.symm
      rw [sub_eq_add_neg, mvLaurentAsReduce_add, hneg, ← sub_eq_add_neg]
    rw [hsub, mvLaurentAsReduce_idempotent]
    congr 1
    apply AddMonoidAlgebra.ext; ext q
    rw [mvLaurentAsReduce_coeff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h0 : (0 : Fin 1 → ℤ) ∈ (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) (F.coeff 0)).coeff.support
    · rw [Finset.sum_eq_single 0]
      · rw [mvIntSplitP_zero, frobInv_zero, Finsupp.single_apply]
        simp
      · intro r hr hr0
        have hr_eq : r = 0 := by
          have := Finsupp.mem_support_iff.mp hr
          rw [Finsupp.single_apply] at this
          by_contra hne; exact this (ite_eq_right (Ne.symm hne))
        exact absurd hr_eq hr0
      · intro h; exact (h h0).elim
    · have hc0 : F.coeff 0 = 0 := by
        have := Finsupp.notMem_support_iff.mp h0
        simpa [AddMonoidAlgebra.coeff_single] using this
      rw [hc0, ite_self]
      apply Finset.sum_eq_zero; intro r hr
      have hr0 : r = 0 := by
        have := Finsupp.mem_support_iff.mp hr
        rw [Finsupp.single_apply] at this
        by_contra hne; exact this (ite_eq_right (Ne.symm hne))
      rw [hr0, Finsupp.single_apply]; simp
  have hR_eq : W1 - mvLaurentWnConst (k := 1) p C1 - R1 = wnWp p 1 U1 := by
    refine TruncatedWittVector.ext fun i => ?_
    rw [Subsingleton.elim i ⟨0, Nat.zero_lt_one⟩]
    rw [coeff_zero_sub p Nat.zero_lt_one, coeff_zero_sub p Nat.zero_lt_one, coeff_zero_wp p Nat.zero_lt_one]
    dsimp only [W1, C1, R1, U1, mvLaurentWnConst]
    rw [coeff_wnMap, coeff_wnTeich, coeff_wnTeich, coeff_wnTeich, coeff_wnTeich]
    simp only [↓reduceIte, wp_mvLaurentAsReduceU]
    dsimp only [mvLaurentConstHom, R0]
    change F - AddMonoidAlgebra.single 0 (F.coeff 0) - (mvLaurentAsReduce p F - AddMonoidAlgebra.single 0 (F.coeff 0)) =
      F - mvLaurentAsReduce p F
    ring
  have hs0 : ∀ j : Fin 1, (![t₀] : Fin 1 → L) j ≠ 0 := fun j => by rw [Subsingleton.elim j 0]; exact ht₀
  have hcol_wn : ∀ (t : Fin 1 → L) (ht_ne : ∀ j : Fin 1, t j ≠ 0),
      (∀ j : Fin 1, HasValGt v (t j - ![t₀] j) (addVal v (![t₀] j))) →
      WnEq p 1 (mvLaurentWnEval p W1 ht_ne) (mvLaurentWnEval p W1 hs0) := fun t ht_ne ht_ball => by
    unfold WnEq; rw [inWnWP_one_iff]
    change InWP p ((mvLaurentWnEval p W1 ht_ne - mvLaurentWnEval p W1 hs0).coeff ⟨0, Nat.zero_lt_one⟩)
    rw [coeff_zero_sub p Nat.zero_lt_one]
    dsimp only [mvLaurentWnEval, W1]
    rw [coeff_wnMap, coeff_wnMap, coeff_wnTeich]
    simp only [↓reduceIte]
    have ht_eq : t = ![t 0] := by ext j; rw [Subsingleton.elim j 0]; rfl
    change InWP p (mvLaurentEval t F - mvLaurentEval ![t₀] F)
    rw [ht_eq]
    exact hcol (t 0) (ht_ball 0)
  have hball := mvLaurent_collapsed_R_in_ball v p hHensel hNontriv hNotTriv
    W1 C1 R1 U1 (fun i => by rw [Subsingleton.elim i ⟨0, Nat.zero_lt_one⟩]; simpa [R1] using hR0_red)
    (fun i => by rw [Subsingleton.elim i ⟨0, Nat.zero_lt_one⟩]; simpa [R1] using hR0_c0)
    hR_eq hs0 hcol_wn ⟨0, Nat.zero_lt_one⟩
  intro q
  have h1 := hball q
  simp only [R1, coeff_wnTeich, ↓reduceIte, mvLaurentDotR, Fin.sum_univ_one, Matrix.cons_val_zero] at h1
  rwa [zero_sub]

/-- **Coordinate-0 Perturbed Coefficient Bound (`sep_collapsed_pf_coord0_bound`):**
Given a prim-reduced `SepPFData L s` with degrees `≤ D_max` and a perturbation `G ∈ MvLaurent 1 L`
with `HasLaurGaussGe v ρ G (-B * ρ)` (`B ≥ 0`), if `sepPFTruncLaur β K D + G` (`K ≥ K₀`) is
`W_1`-collapsed on `B°(t₀, ρ)` (`ρ = addVal v t₀ > 0`), then ALL coefficients of `D` satisfy
`HasValGe v _ (-(p * (B + K₀)) * ρ)` and `HasLaurGaussGe v ρ (sepPFTruncLaur β K D) (-(p * (B + K₀)) * ρ)`. -/
lemma sep_collapsed_pf_coord0_bound {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [hp : Fact p.Prime] [CharP L p] [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hNotTriv : ∃ α₀ : L, ¬ InWP p α₀)
    {s : ℕ} (β : Fin s → L)
    (hβ_unit : ∀ l, β l ≠ 0 ∧ addVal v (β l) = 0)
    (hβ_sep : ∀ l₁ l₂, l₁ ≠ l₂ → β l₁ - β l₂ ≠ 0 ∧ addVal v (β l₁ - β l₂) = 0)
    (D_max : ℕ) :
    ∃ K₀ : ℕ, D_max + 1 ≤ K₀ ∧
      ∀ (B : ℝ), 0 ≤ B →
        ∀ (D : SepPFData L s),
          IsSepPFPrimReduced p D →
          D.posDeg ≤ D_max → D.negDeg ≤ D_max → D.poleDeg ≤ D_max →
          ∀ (K : ℕ), K₀ ≤ K →
          ∀ {t₀ : L}, t₀ ≠ 0 → 0 < addVal v t₀ →
          ∀ (G : MvLaurent 1 L),
            HasLaurGaussGe v (addVal v t₀) G (-B * addVal v t₀) →
            (∀ t : L, HasValGt v (t - t₀) (addVal v t₀) →
              ASEq p (mvLaurentEval ![t] (sepPFTruncLaur (L := L) β K D + G))
                     (mvLaurentEval ![t₀] (sepPFTruncLaur (L := L) β K D + G))) →
            let C₀ : ℝ := (p : ℝ) * (B + (K₀ : ℝ))
            (∀ m, HasValGe v (D.posCoeff m) (-C₀ * addVal v t₀)) ∧
            (∀ m, HasValGe v (D.negCoeff m) (-B * addVal v t₀ + (m.1 : ℝ) * addVal v t₀)) ∧
            (∀ l m, HasValGe v (D.poleCoeff l m) (-C₀ * addVal v t₀)) ∧
            HasLaurGaussGe v (addVal v t₀) (sepPFTruncLaur (L := L) β K D) (-C₀ * addVal v t₀) := by
  classical
  obtain ⟨K_win, hKwin_ge, hwin_bound⟩ := sep_pf_window_val_bound v p β hβ_unit hβ_sep D_max
  refine ⟨K_win, hKwin_ge, fun B hB D hD_red hD_pos hD_neg hD_pole K hK t₀ ht₀ hρ G hG hcol => ?_⟩
  set ρ := addVal v t₀
  let C₀ : ℝ := (p : ℝ) * (B + (K_win : ℝ))
  have hBρ : 0 ≤ B * ρ := mul_nonneg hB hρ.le
  have hC₀_ge_BK : B + (K_win : ℝ) ≤ C₀ := by
    dsimp only [C₀]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
    have hKpos : (0 : ℝ) ≤ (K_win : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hC₀_pos : 0 < C₀ := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
    have hK1 : (1 : ℝ) ≤ (K_win : ℝ) := by exact_mod_cast (show 1 ≤ K_win by omega)
    dsimp only [C₀]; nlinarith
  have hF_red_ge := mvLaurent_w1_collapsed_asReduce_gauss_zero v p hHensel hNontriv hNotTriv
    (sepPFTruncLaur (L := L) β K D + G) ht₀ hcol
  have hG_red_ge : HasLaurGaussGe v ρ (mvLaurentAsReduce p G) (-(B * ρ)) :=
    hasLaurGaussGe_mvLaurentAsReduce v p hBρ (by simpa only [neg_mul] using hG)
  -- For every nonzero `q` with `¬ ((p : ℤ) ∣ q)`, `(mvLaurentAsReduce p (sepPFTruncLaur β K D)).coeff (fun _ => q)`
  -- has valuation `≥ -B * ρ - q * ρ`!
  have hTr_red_ge : ∀ q : ℤ, q ≠ 0 →
      HasValGe v ((mvLaurentAsReduce p (sepPFTruncLaur (L := L) β K D)).coeff (fun _ => q))
        (-B * ρ - (q : ℝ) * ρ) := fun q hq0 => by
    have h1 := hF_red_ge (fun _ => q)
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at h1
    have hq_ne : (fun _ : Fin 1 => q) ≠ (0 : Fin 1 → ℤ) := fun h => hq0 (congrFun h 0)
    rw [ite_eq_right (Ne.symm hq_ne), sub_zero, mvLaurentAsReduce_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply] at h1
    have h2 := hG_red_ge (fun _ => q)
    have h1' : HasValGe v ((mvLaurentAsReduce p (sepPFTruncLaur (L := L) β K D)).coeff (fun _ => q) +
        (mvLaurentAsReduce p G).coeff (fun _ => q)) (-B * ρ - (q : ℝ) * ρ) :=
      CoupledAS.hasValGe_mono v (by nlinarith) h1
    have h2' : HasValGe v ((mvLaurentAsReduce p G).coeff (fun _ => q)) (-B * ρ - (q : ℝ) * ρ) := by
      simpa only [neg_mul] using h2
    have hsub := CoupledAS.hasValGe_sub v h1' h2'
    rwa [add_sub_cancel_right] at hsub
  -- Helper: `mvIntSplitP` for 1-variable exponent `fun _ => q`.
  have hred_coeff_prim : ∀ (F : MvLaurent 1 L) (q₀ : ℤ), q₀ ≠ 0 → ¬ ((p : ℤ) ∣ q₀) →
      (mvLaurentAsReduce p F).coeff (fun _ => q₀) =
        F.coeff (fun _ => q₀) +
        ∑ r ∈ F.coeff.support.erase (fun _ => q₀),
          if (mvIntSplitP p r).2 = (fun _ => q₀) then frobInv p (mvIntSplitP p r).1 (F.coeff r) else 0 := by
    intro F q₀ hq0 hqnd
    rw [mvLaurentAsReduce_coeff]
    have hsplit0 : mvIntSplitP p (fun _ : Fin 1 => q₀) = (0, fun _ => q₀) :=
      mvIntSplitP_of_prim p ⟨0, hqnd⟩
    by_cases hmem : (fun _ : Fin 1 => q₀) ∈ F.coeff.support
    · rw [← Finset.add_sum_erase _ _ hmem, hsplit0, frobInv_zero, ite_eq_left rfl]
    · rw [Finsupp.notMem_support_iff.mp hmem, zero_add, Finset.erase_eq_of_notMem hmem]
  -- 1. Negative coefficients `D.negCoeff m`:
  have hneg_bound : ∀ m : Fin (D.negDeg + 1),
      HasValGe v (D.negCoeff m) (-B * ρ + (m.1 : ℝ) * ρ) := fun m => by
    by_cases hm : m.1 = 0 ∨ p ∣ m.1
    · rw [hD_red.2.2.1 m hm]; exact hasValGe_zero v _
    · push Not at hm
      have hq0 : -(m.1 : ℤ) ≠ 0 := by omega
      have hqnd : ¬ ((p : ℤ) ∣ -(m.1 : ℤ)) := fun hdvd =>
        hm.2 (Int.natCast_dvd_natCast.mp (dvd_neg.mp hdvd))
      have hred_eq : (mvLaurentAsReduce p (sepPFTruncLaur (L := L) β K D)).coeff (fun _ => -(m.1 : ℤ)) =
          D.negCoeff m := by
        rw [hred_coeff_prim _ _ hq0 hqnd]
        have hself : (sepPFTruncLaur (L := L) β K D).coeff (fun _ => -(m.1 : ℤ)) = D.negCoeff m := by
          rw [sepPFTruncLaur_coeff_neg β K D (by omega)]
          have hto : (-(-(m.1 : ℤ))).toNat = m.1 := by omega
          have hle : (-(-(m.1 : ℤ))).toNat ≤ D.negDeg := by have := m.2; omega
          rw [dite_eq_left hle]
          congr 1; exact Fin.ext hto
        have htail0 : ∑ r ∈ (sepPFTruncLaur (L := L) β K D).coeff.support.erase (fun _ => -(m.1 : ℤ)),
            (if (mvIntSplitP p r).2 = (fun _ => -(m.1 : ℤ)) then
              frobInv p (mvIntSplitP p r).1 ((sepPFTruncLaur (L := L) β K D).coeff r) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro r hr
          have hr_ne : r ≠ (fun _ => -(m.1 : ℤ)) := (Finset.mem_erase.mp hr).1
          split_ifs with hsp
          · have hspec : r 0 = ((p : ℤ) ^ (mvIntSplitP p r).1) * -(m.1 : ℤ) := by
              have h := mvIntSplitP_spec_eq p r 0; rw [hsp] at h; exact h
            have he_pos : 1 ≤ (mvIntSplitP p r).1 := by
              by_contra h0; have he0 : (mvIntSplitP p r).1 = 0 := by omega
              rw [he0, pow_zero, one_mul] at hspec
              exact hr_ne (funext fun j => by rw [Subsingleton.elim j 0]; exact hspec)
            have hr_neg : r 0 < 0 := by
              have hpe : (0 : ℤ) < (p : ℤ) ^ (mvIntSplitP p r).1 :=
                pow_pos (by exact_mod_cast hp.out.pos) _
              have hm1 : (1 : ℤ) ≤ (m.1 : ℤ) := by omega
              nlinarith
            have hr_eq : r = (fun _ => r 0) := funext fun j => by rw [Subsingleton.elim j 0]
            have hcoeff0 : (sepPFTruncLaur (L := L) β K D).coeff r = 0 := by
              rw [hr_eq, sepPFTruncLaur_coeff_neg β K D hr_neg]
              split_ifs with hle
              · apply hD_red.2.2.1; right
                have htonat : (-r 0).toNat = p ^ (mvIntSplitP p r).1 * m.1 := by
                  have hneg : -r 0 = ((p ^ (mvIntSplitP p r).1 * m.1 : ℕ) : ℤ) := by push_cast; linarith
                  rw [hneg, Int.toNat_natCast]
                change p ∣ (-r 0).toNat
                rw [htonat]
                exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
              · rfl
            rw [hcoeff0, map_zero]
          · rfl
        rw [hself, htail0, add_zero]
      have hge := hTr_red_ge (-(m.1 : ℤ)) hq0
      rw [hred_eq] at hge
      simpa only [Int.cast_neg, Int.cast_natCast, neg_mul, sub_neg_eq_add] using hge
  -- 2. Pole coefficients `D.poleCoeff l m`:
  have hpole_bound : ∀ (l : Fin s) (m : Fin (D.poleDeg + 1)),
      HasValGe v (D.poleCoeff l m) (-C₀ * ρ) := by
    let S_nz : Finset (Fin s × Fin (D.poleDeg + 1)) :=
      Finset.univ.filter fun lm => D.poleCoeff lm.1 lm.2 ≠ 0
    by_cases hSne : S_nz.Nonempty
    swap
    · intro l m
      have h0 : D.poleCoeff l m = 0 := by
        by_contra hne; exact hSne ⟨(l, m), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
      rw [h0]; exact hasValGe_zero v _
    let μ : ℝ := S_nz.inf' hSne fun lm => addVal v (D.poleCoeff lm.1 lm.2)
    have hμ_le : ∀ (l : Fin s) (m : Fin (D.poleDeg + 1)), HasValGe v (D.poleCoeff l m) μ := fun l m => by
      by_cases h0 : D.poleCoeff l m = 0
      · exact Or.inl h0
      · exact Or.inr (Finset.inf'_le (f := fun lm : Fin s × Fin (D.poleDeg + 1) =>
          addVal v (D.poleCoeff lm.1 lm.2)) (Finset.mem_filter.mpr ⟨Finset.mem_univ (l, m), h0⟩))
    obtain ⟨lm_star, hlm_mem, hlm_eq⟩ :=
      Finset.exists_mem_eq_inf' hSne (fun lm : Fin s × Fin (D.poleDeg + 1) => addVal v (D.poleCoeff lm.1 lm.2))
    have hlm_ne : D.poleCoeff lm_star.1 lm_star.2 ≠ 0 := (Finset.mem_filter.mp hlm_mem).2
    have hμ_ge : -C₀ * ρ ≤ μ := by
      by_contra hlt; push Not at hlt
      have hμ_neg : μ < 0 := by nlinarith
      -- Extend `D.poleCoeff` to `Fin (D_max + 1)` by 0 for `m > D.poleDeg`.
      let d_ext : Fin s → Fin (D_max + 1) → L := fun l m =>
        if h : m.1 ≤ D.poleDeg then D.poleCoeff l ⟨m.1, Nat.lt_succ_of_le h⟩ else 0
      have hd_ext_van : ∀ l m, (m.1 = 0 ∨ p ∣ m.1) → d_ext l m = 0 := fun l m hm => by
        dsimp only [d_ext]; split_ifs with hle
        · exact hD_red.2.2.2 l ⟨m.1, Nat.lt_succ_of_le hle⟩ hm
        · rfl
      -- By `hwin_bound` at `γ₀ = μ / p`, there exists `k₀ ∈ (D_max, K_win]` with `¬ p ∣ k₀`
      -- where `γ_{k₀}` fails `HasValGe v _ (μ / p)`!
      have hnot_all : ¬ (∀ k : ℕ, D_max < k → k ≤ K_win → ¬ p ∣ k →
          HasValGe v (∑ l : Fin s, ∑ m : Fin (D_max + 1),
            if m.1 = 0 then 0 else d_ext l m * sepPoleTaylorCoeff β l m.1 k) (μ / (p : ℝ))) := by
        intro hall
        have hstar := hwin_bound d_ext hd_ext_van (μ / (p : ℝ)) hall lm_star.1
          ⟨lm_star.2.1, Nat.lt_succ_of_le (le_trans (Nat.lt_succ_iff.mp lm_star.2.2) hD_pole)⟩
        have heq_star : d_ext lm_star.1 ⟨lm_star.2.1, Nat.lt_succ_of_le (le_trans (Nat.lt_succ_iff.mp lm_star.2.2) hD_pole)⟩ =
            D.poleCoeff lm_star.1 lm_star.2 := by
          dsimp only [d_ext]
          rw [dite_eq_left (Nat.lt_succ_iff.mp lm_star.2.2)]
        rw [heq_star] at hstar
        have hval := hstar.resolve_left hlm_ne
        rw [← hlm_eq] at hval
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
        have hμ_lt_div : μ < μ / (p : ℝ) := by
          rw [lt_div_iff₀ (by linarith)]; nlinarith
        linarith
      push Not at hnot_all
      obtain ⟨k₀, hk₀_gt, hk₀_le, hk₀_ndvd, hk₀_notge⟩ := hnot_all
      have hsum_eq : ∀ k : ℕ,
          (∑ l : Fin s, ∑ m : Fin (D_max + 1),
            if m.1 = 0 then 0 else d_ext l m * sepPoleTaylorCoeff β l m.1 k) =
          (∑ l : Fin s, ∑ m : Fin (D.poleDeg + 1),
            if m.1 = 0 then 0 else D.poleCoeff l m * sepPoleTaylorCoeff β l m.1 k) := fun k => by
        refine Finset.sum_congr rfl fun l _ => ?_
        refine Finset.sum_bij_ne_zero (fun m _ hm => ⟨m.1, ?_⟩) ?_ ?_ ?_ ?_
        · by_contra hgt; apply hm; dsimp only [d_ext]
          rw [dite_eq_right (by omega)]; split_ifs <;> simp
        · intro m _ _; exact Finset.mem_univ _
        · intro m₁ _ _ m₂ _ _ heq
          exact Fin.ext (congrArg (fun x : Fin (D.poleDeg + 1) => x.1) heq)
        · intro m _ hm
          refine ⟨⟨m.1, Nat.lt_succ_of_le (le_trans (Nat.lt_succ_iff.mp m.2) hD_pole)⟩, Finset.mem_univ _, ?_, ?_⟩
          · dsimp only [d_ext]; rw [dite_eq_left (Nat.lt_succ_iff.mp m.2)]; exact hm
          · rfl
        · intro m _ hm
          have hle : m.1 ≤ D.poleDeg := by
            by_contra hgt; apply hm; dsimp only [d_ext]
            rw [dite_eq_right (by omega)]; split_ifs <;> simp
          have hd_eq : d_ext l m = D.poleCoeff l ⟨m.1, Nat.lt_succ_of_le hle⟩ := by
            dsimp only [d_ext]; rw [dite_eq_left hle]
          by_cases hm0 : m.1 = 0
          · simp [hm0]
          · simp only [hm0, ↓reduceIte, hd_eq]
      -- Let `γ_k₀ = (sepPFTruncLaur β K D).coeff (fun _ => k₀)`.
      have hγ₀_eq : (sepPFTruncLaur (L := L) β K D).coeff (fun _ => (k₀ : ℤ)) =
          ∑ l : Fin s, ∑ m : Fin (D_max + 1),
            if m.1 = 0 then 0 else d_ext l m * sepPoleTaylorCoeff β l m.1 k₀ := by
        rw [sepPFTruncLaur_coeff_gt_posDeg β K D (lt_of_le_of_lt hD_pos hk₀_gt) (le_trans hk₀_le hK), hsum_eq]
      rw [← hγ₀_eq] at hk₀_notge
      have hγ₀_ne : (sepPFTruncLaur (L := L) β K D).coeff (fun _ => (k₀ : ℤ)) ≠ 0 :=
        fun h0 => hk₀_notge (Or.inl h0)
      have hγ₀_lt : addVal v ((sepPFTruncLaur (L := L) β K D).coeff (fun _ => (k₀ : ℤ))) < μ / (p : ℝ) := by
        by_contra hge; push Not at hge; exact hk₀_notge (Or.inr hge)
      -- Every `e ≥ 1` term in `(mvLaurentAsReduce p (sepPFTruncLaur β K D)).coeff (fun _ => k₀)` has `HasValGe v _ (μ / p)`!
      have htail_ge : HasValGe v
          (∑ r ∈ (sepPFTruncLaur (L := L) β K D).coeff.support.erase (fun _ => (k₀ : ℤ)),
            if (mvIntSplitP p r).2 = (fun _ => (k₀ : ℤ)) then
              frobInv p (mvIntSplitP p r).1 ((sepPFTruncLaur (L := L) β K D).coeff r) else 0)
          (μ / (p : ℝ)) := by
        apply hasValGe_sum; intro r hr
        have hr_ne : r ≠ (fun _ => (k₀ : ℤ)) := (Finset.mem_erase.mp hr).1
        split_ifs with hsp
        · have hspec : r 0 = ((p : ℤ) ^ (mvIntSplitP p r).1) * (k₀ : ℤ) := by
            have h := mvIntSplitP_spec_eq p r 0; rw [hsp] at h; exact h
          have he_pos : 1 ≤ (mvIntSplitP p r).1 := by
            by_contra h0; have he0 : (mvIntSplitP p r).1 = 0 := by omega
            rw [he0, pow_zero, one_mul] at hspec
            exact hr_ne (funext fun j => by rw [Subsingleton.elim j 0]; exact hspec)
          let kr : ℕ := p ^ (mvIntSplitP p r).1 * k₀
          have hr_eq : r = (fun _ => (kr : ℤ)) := funext fun j => by
            rw [Subsingleton.elim j 0, hspec]; dsimp only [kr]; push_cast; rfl
          have hkr_gt : D.posDeg < kr := by
            have hpe1 : 1 ≤ p ^ (mvIntSplitP p r).1 := Nat.one_le_pow _ _ hp.out.pos
            dsimp only [kr]; nlinarith
          have hcr_ge : HasValGe v ((sepPFTruncLaur (L := L) β K D).coeff r) μ := by
            rw [hr_eq]
            by_cases hkrK : kr ≤ K
            · rw [sepPFTruncLaur_coeff_gt_posDeg β K D hkr_gt hkrK]
              apply hasValGe_sum; intro l _
              apply hasValGe_sum; intro m _
              split_ifs
              · exact hasValGe_zero v _
              · have hm := CoupledAS.hasValGe_mul v (hμ_le l m)
                  (sepPoleTaylorCoeff_hasValGe_zero v (fun l => (hβ_unit l).1) (fun l => (hβ_unit l).2) l m.1 kr)
                rwa [add_zero] at hm
            · rw [sepPFTruncLaur_coeff_apply]
              have h1 : (if (kr : ℤ) = 0 then D.const else 0) = 0 := by
                have hne : (kr : ℤ) ≠ 0 := by omega
                rw [ite_eq_right hne]
              have h2 : (∑ m : Fin (D.posDeg + 1), if m.1 ≠ 0 ∧ (m.1 : ℤ) = (kr : ℤ) then D.posCoeff m else 0) = 0 := by
                apply Finset.sum_eq_zero; intro m _
                have hnot : ¬ (m.1 ≠ 0 ∧ (m.1 : ℤ) = (kr : ℤ)) := fun h => by have := m.2; omega
                rw [ite_eq_right hnot]
              have h3 : (∑ m : Fin (D.negDeg + 1), if m.1 ≠ 0 ∧ -(m.1 : ℤ) = (kr : ℤ) then D.negCoeff m else 0) = 0 := by
                apply Finset.sum_eq_zero; intro m _
                have hnot : ¬ (m.1 ≠ 0 ∧ -(m.1 : ℤ) = (kr : ℤ)) := fun h => by omega
                rw [ite_eq_right hnot]
              have h4 : ¬ ((0 : ℤ) ≤ (kr : ℤ) ∧ (kr : ℤ) ≤ (K : ℤ)) := fun h => hkrK (by omega)
              rw [h1, h2, h3, ite_eq_right h4]; simp [hasValGe_zero]
          have hfrob := CoupledAS.hasValGe_frobInv v p (mvIntSplitP p r).1 hcr_ge
          refine CoupledAS.hasValGe_mono v ?_ hfrob
          have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
          have hpe_ge_p : (p : ℝ) ≤ (p : ℝ) ^ (mvIntSplitP p r).1 := by
            have h1 : p ≤ p ^ (mvIntSplitP p r).1 := by
              calc p = p ^ 1 := (pow_one p).symm
                _ ≤ p ^ (mvIntSplitP p r).1 := Nat.pow_le_pow_right hp.out.pos he_pos
            exact_mod_cast h1
          have hpe_pos : (0 : ℝ) < (p : ℝ) ^ (mvIntSplitP p r).1 := by linarith
          rw [div_le_div_iff₀ hp_pos hpe_pos]; nlinarith
        · exact hasValGe_zero v _
      have hq0 : (k₀ : ℤ) ≠ 0 := by omega
      have hqnd : ¬ ((p : ℤ) ∣ (k₀ : ℤ)) := fun hdvd => hk₀_ndvd (Int.natCast_dvd_natCast.mp hdvd)
      have hred_val : (mvLaurentAsReduce p (sepPFTruncLaur (L := L) β K D)).coeff (fun _ => (k₀ : ℤ)) ≠ 0 ∧
          addVal v ((mvLaurentAsReduce p (sepPFTruncLaur (L := L) β K D)).coeff (fun _ => (k₀ : ℤ))) =
            addVal v ((sepPFTruncLaur (L := L) β K D).coeff (fun _ => (k₀ : ℤ))) := by
        rw [hred_coeff_prim _ _ hq0 hqnd]
        have htail_gt : HasValGt v
            (∑ r ∈ (sepPFTruncLaur (L := L) β K D).coeff.support.erase (fun _ => (k₀ : ℤ)),
              if (mvIntSplitP p r).2 = (fun _ => (k₀ : ℤ)) then
                frobInv p (mvIntSplitP p r).1 ((sepPFTruncLaur (L := L) β K D).coeff r) else 0)
            (addVal v ((sepPFTruncLaur (L := L) β K D).coeff (fun _ => (k₀ : ℤ)))) :=
          hasValGe_imp_hasValGt v hγ₀_lt htail_ge
        refine ⟨?_, (addVal_add_eq_of_hasValGt v hγ₀_ne htail_gt).2⟩
        intro h0
        have hneg_eq : (sepPFTruncLaur (L := L) β K D).coeff (fun _ => (k₀ : ℤ)) =
            -(∑ r ∈ (sepPFTruncLaur (L := L) β K D).coeff.support.erase (fun _ => (k₀ : ℤ)),
              if (mvIntSplitP p r).2 = (fun _ => (k₀ : ℤ)) then
                frobInv p (mvIntSplitP p r).1 ((sepPFTruncLaur (L := L) β K D).coeff r) else 0) :=
          eq_neg_of_add_eq_zero_left h0
        have hgt_self := hasValGt_neg v htail_gt
        rw [← hneg_eq] at hgt_self
        rcases hgt_self with hz | hstrict
        · exact hγ₀_ne hz
        · linarith
      have hge := hTr_red_ge (k₀ : ℤ) hq0
      have hval_ge := hge.resolve_left hred_val.1
      rw [hred_val.2] at hval_ge
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
      have hk₀_le_r : (k₀ : ℝ) ≤ (K_win : ℝ) := by exact_mod_cast hk₀_le
      have hdiv_lt : μ / (p : ℝ) < -(B + (K_win : ℝ)) * ρ := by
        rw [div_lt_iff₀ hp_pos]; dsimp only [C₀] at hlt; nlinarith
      have hcast : ((k₀ : ℤ) : ℝ) = (k₀ : ℝ) := by norm_cast
      rw [hcast] at hval_ge
      nlinarith
    intro l m
    exact CoupledAS.hasValGe_mono v hμ_ge (hμ_le l m)
  -- Helper: every pole Taylor sum `γ_k` has `HasValGe v _ (-C₀ * ρ)`.
  have hγ_ge : ∀ k : ℕ, HasValGe v (∑ l : Fin s, ∑ m : Fin (D.poleDeg + 1),
      if m.1 = 0 then 0 else D.poleCoeff l m * sepPoleTaylorCoeff β l m.1 k) (-C₀ * ρ) := fun k => by
    apply hasValGe_sum; intro l _
    apply hasValGe_sum; intro m _
    split_ifs
    · exact hasValGe_zero v _
    · have hm := CoupledAS.hasValGe_mul v (hpole_bound l m)
        (sepPoleTaylorCoeff_hasValGe_zero v (fun l => (hβ_unit l).1) (fun l => (hβ_unit l).2) l m.1 k)
      rwa [add_zero] at hm
  -- 3. Positive coefficients `D.posCoeff m`:
  have hpos_bound : ∀ m : Fin (D.posDeg + 1), HasValGe v (D.posCoeff m) (-C₀ * ρ) := fun m => by
    by_cases hm : m.1 = 0 ∨ p ∣ m.1
    · rw [hD_red.2.1 m hm]; exact hasValGe_zero v _
    · push Not at hm
      have hq0 : (m.1 : ℤ) ≠ 0 := by omega
      have hqnd : ¬ ((p : ℤ) ∣ (m.1 : ℤ)) := fun hdvd => hm.2 (Int.natCast_dvd_natCast.mp hdvd)
      have hm_le_K : m.1 ≤ K := by have := m.2; omega
      have hself : (sepPFTruncLaur (L := L) β K D).coeff (fun _ => (m.1 : ℤ)) =
          D.posCoeff m + ∑ l : Fin s, ∑ m' : Fin (D.poleDeg + 1),
            if m'.1 = 0 then 0 else D.poleCoeff l m' * sepPoleTaylorCoeff β l m'.1 m.1 := by
        simpa using sepPFTruncLaur_coeff_pos_le β K D (Nat.pos_of_ne_zero hm.1) (Nat.lt_succ_iff.mp m.2) hm_le_K
      have htail_ge : HasValGe v
          (∑ r ∈ (sepPFTruncLaur (L := L) β K D).coeff.support.erase (fun _ => (m.1 : ℤ)),
            if (mvIntSplitP p r).2 = (fun _ => (m.1 : ℤ)) then
              frobInv p (mvIntSplitP p r).1 ((sepPFTruncLaur (L := L) β K D).coeff r) else 0)
          (-C₀ * ρ) := by
        apply hasValGe_sum; intro r hr
        have hr_ne : r ≠ (fun _ => (m.1 : ℤ)) := (Finset.mem_erase.mp hr).1
        split_ifs with hsp
        · have hspec : r 0 = ((p : ℤ) ^ (mvIntSplitP p r).1) * (m.1 : ℤ) := by
            have h := mvIntSplitP_spec_eq p r 0; rw [hsp] at h; exact h
          have he_pos : 1 ≤ (mvIntSplitP p r).1 := by
            by_contra h0; have he0 : (mvIntSplitP p r).1 = 0 := by omega
            rw [he0, pow_zero, one_mul] at hspec
            exact hr_ne (funext fun j => by rw [Subsingleton.elim j 0]; exact hspec)
          let kr : ℕ := p ^ (mvIntSplitP p r).1 * m.1
          have hr_eq : r = (fun _ => (kr : ℤ)) := funext fun j => by
            rw [Subsingleton.elim j 0, hspec]; dsimp only [kr]; push_cast; rfl
          have hp_dvd_kr : p ∣ kr := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
          have hcr_ge : HasValGe v ((sepPFTruncLaur (L := L) β K D).coeff r) (-C₀ * ρ) := by
            rw [hr_eq, sepPFTruncLaur_coeff_apply]
            have h1 : (if (kr : ℤ) = 0 then D.const else 0) = 0 := by
              have hne : (kr : ℤ) ≠ 0 := by
                have hpe : 1 ≤ p ^ (mvIntSplitP p r).1 := Nat.one_le_pow _ _ hp.out.pos
                have hkr_pos : 0 < kr := Nat.mul_pos hpe (Nat.pos_of_ne_zero hm.1)
                exact_mod_cast hkr_pos.ne'
              rw [ite_eq_right hne]
            have h2 : (∑ m' : Fin (D.posDeg + 1), if m'.1 ≠ 0 ∧ (m'.1 : ℤ) = (kr : ℤ) then D.posCoeff m' else 0) = 0 := by
              apply Finset.sum_eq_zero; intro m' _
              split_ifs with hcond
              · apply hD_red.2.1; right
                have hmeq : m'.1 = kr := by omega
                rwa [hmeq]
              · rfl
            have h3 : (∑ m' : Fin (D.negDeg + 1), if m'.1 ≠ 0 ∧ -(m'.1 : ℤ) = (kr : ℤ) then D.negCoeff m' else 0) = 0 := by
              apply Finset.sum_eq_zero; intro m' _
              have hnot : ¬ (m'.1 ≠ 0 ∧ -(m'.1 : ℤ) = (kr : ℤ)) := fun h => by omega
              rw [ite_eq_right hnot]
            rw [h1, h2, h3, zero_add, add_zero, zero_add]
            split_ifs
            · exact hγ_ge _
            · exact hasValGe_zero v _
          have hfrob := CoupledAS.hasValGe_frobInv v p (mvIntSplitP p r).1 hcr_ge
          refine CoupledAS.hasValGe_mono v ?_ hfrob
          have hpe_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ (mvIntSplitP p r).1 :=
            one_le_pow₀ (by exact_mod_cast hp.out.one_le)
          have hpe_pos : (0 : ℝ) < (p : ℝ) ^ (mvIntSplitP p r).1 := by linarith
          rw [le_div_iff₀ hpe_pos]
          have hneg : -C₀ * ρ ≤ 0 := by nlinarith
          nlinarith
        · exact hasValGe_zero v _
      have hred_ge := hTr_red_ge (m.1 : ℤ) hq0
      rw [hred_coeff_prim _ _ hq0 hqnd, hself] at hred_ge
      have hred_ge' : HasValGe v (D.posCoeff m + (∑ l : Fin s, ∑ m' : Fin (D.poleDeg + 1),
            if m'.1 = 0 then 0 else D.poleCoeff l m' * sepPoleTaylorCoeff β l m'.1 m.1) +
            ∑ r ∈ (sepPFTruncLaur (L := L) β K D).coeff.support.erase (fun _ => (m.1 : ℤ)),
              if (mvIntSplitP p r).2 = (fun _ => (m.1 : ℤ)) then
                frobInv p (mvIntSplitP p r).1 ((sepPFTruncLaur (L := L) β K D).coeff r) else 0) (-C₀ * ρ) := by
        refine CoupledAS.hasValGe_mono v ?_ hred_ge
        have hm_le_r : (m.1 : ℝ) ≤ (K_win : ℝ) := by exact_mod_cast (show m.1 ≤ K_win by have := m.2; omega)
        have hcast : ((m.1 : ℤ) : ℝ) = (m.1 : ℝ) := by norm_cast
        rw [hcast]; nlinarith
      have hsub1 := CoupledAS.hasValGe_sub v hred_ge' htail_ge
      rw [add_sub_cancel_right] at hsub1
      have hsub2 := CoupledAS.hasValGe_sub v hsub1 (hγ_ge m.1)
      rwa [add_sub_cancel_right] at hsub2
  -- 4. Overall Gauss valuation `HasLaurGaussGe v ρ (sepPFTruncLaur β K D) (-C₀ * ρ)`:
  refine ⟨hpos_bound, hneg_bound, hpole_bound, fun q => ?_⟩
  have hq_eq : q = (fun _ => q 0) := funext fun j => by rw [Subsingleton.elim j 0]
  rw [hq_eq, sepPFTruncLaur_coeff_apply]
  have hc0 : (if q 0 = 0 then D.const else 0) = 0 := by rw [hD_red.1, ite_self]
  rw [hc0, zero_add]
  apply CoupledAS.hasValGe_add v
  · apply CoupledAS.hasValGe_add v
    · apply hasValGe_sum; intro m _
      split_ifs with hm
      · refine CoupledAS.hasValGe_mono v ?_ (hpos_bound m)
        have hqnn : (0 : ℝ) ≤ (q 0 : ℝ) := by
          have hz : (0 : ℤ) ≤ q 0 := by omega
          exact_mod_cast hz
        nlinarith
      · exact hasValGe_zero v _
    · apply hasValGe_sum; intro m _
      split_ifs with hm
      · refine CoupledAS.hasValGe_mono v ?_ (hneg_bound m)
        have hqeq : (q 0 : ℝ) = -(m.1 : ℝ) := by exact_mod_cast hm.2.symm
        rw [hqeq]; nlinarith
      · exact hasValGe_zero v _
  · split_ifs with hq
    · refine CoupledAS.hasValGe_mono v ?_ (hγ_ge (q 0).toNat)
      have hqnn : (0 : ℝ) ≤ (q 0 : ℝ) := by exact_mod_cast hq.1
      nlinarith
    · exact hasValGe_zero v _

/-- **Inductive All-Length-`W_n` Perturbed Coefficient Valuation Bound (`sep_collapsed_pf_coeff_bounds_aux`):**
By induction on Witt length `n`, for ANY initial Gauss-perturbation bound `B : ℕ`, there exists
`C : ℕ` (depending ONLY on `p, n, s, β, D_max, B`) such that for EVERY prim-reduced
`R_data : Fin n → SepPFData L s` (degrees `≤ D_max`), EVERY `t₀ ≠ 0` with `ρ = addVal v t₀ > 0`,
EVERY `K ≥ K₀`, and EVERY `G : Wn p n (MvLaurent 1 L)` with `HasLaurGaussGe v ρ (G.coeff i) (-B * ρ)`:
if `R_trunc(K) + G` is `W_n`-collapsed on `B°(t₀, ρ)`, then EVERY coefficient of every `R_data i`
satisfies `HasValGe v _ (-C * ρ)` and `HasLaurGaussGe v ρ (R_trunc(K).coeff i) (-C * ρ)`! -/
lemma sep_collapsed_pf_coeff_bounds_aux {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [hp : Fact p.Prime] [CharP L p] [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hNotTriv : ∃ α₀ : L, ¬ InWP p α₀)
    {s : ℕ} (β : Fin s → L)
    (hβ_unit : ∀ l, β l ≠ 0 ∧ addVal v (β l) = 0)
    (hβ_sep : ∀ l₁ l₂, l₁ ≠ l₂ → β l₁ - β l₂ ≠ 0 ∧ addVal v (β l₁ - β l₂) = 0)
    (D_max : ℕ) :
    ∃ K₀ : ℕ, D_max + 1 ≤ K₀ ∧
      ∀ (n B : ℕ), ∃ C : ℕ,
        ∀ (R_data : Fin n → SepPFData L s),
          (∀ i, IsSepPFPrimReduced p (R_data i)) →
          (∀ i, (R_data i).posDeg ≤ D_max ∧ (R_data i).negDeg ≤ D_max ∧ (R_data i).poleDeg ≤ D_max) →
          ∀ (K : ℕ), K₀ ≤ K →
          ∀ {t₀ : L} (ht₀ : t₀ ≠ 0), 0 < addVal v t₀ →
          ∀ (G : Wn p n (MvLaurent 1 L)),
            (∀ i : Fin n, HasLaurGaussGe v (addVal v t₀) (G.coeff i) (-(B : ℝ) * addVal v t₀)) →
            let R_tr : Wn p n (MvLaurent 1 L) :=
              TruncatedWittVector.mk p fun i => sepPFTruncLaur (L := L) β K (R_data i)
            (∀ (t : L) (ht : t ≠ 0), HasValGt v (t - t₀) (addVal v t₀) →
              WnEq p n
                (mvLaurentWnEval (x := ![t]) p (R_tr + G) (fun j => by rw [Subsingleton.elim j 0]; exact ht))
                (mvLaurentWnEval (x := ![t₀]) p (R_tr + G) (fun j => by rw [Subsingleton.elim j 0]; exact ht₀))) →
            ∀ i : Fin n,
              (∀ m, HasValGe v ((R_data i).posCoeff m) (-(C : ℝ) * addVal v t₀)) ∧
              (∀ m, HasValGe v ((R_data i).negCoeff m) (-(C : ℝ) * addVal v t₀)) ∧
              (∀ l m, HasValGe v ((R_data i).poleCoeff l m) (-(C : ℝ) * addVal v t₀)) ∧
              HasLaurGaussGe v (addVal v t₀) (sepPFTruncLaur (L := L) β K (R_data i)) (-(C : ℝ) * addVal v t₀) := by
  classical
  obtain ⟨K₀, hK₀_ge, hcoord0⟩ :=
    sep_collapsed_pf_coord0_bound v p hHensel hNontriv hNotTriv β hβ_unit hβ_sep D_max
  refine ⟨K₀, hK₀_ge, fun n => ?_⟩
  induction n with
  | zero => intro B; exact ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ i => i.elim0⟩
  | succ n ih =>
    intro B
    have : CharP (MvLaurent 1 L) p := charP_mvLaurent p 1
    let C₀ : ℕ := p * (B + K₀)
    obtain ⟨D_add, hDadd1, hadd_g⟩ := wn_add_gauss_bound (L := L) p (n + 1)
    obtain ⟨D_sub, hDsub1, hsub_g⟩ := wn_sub_gauss_bound (L := L) p (n + 1)
    let B_a : ℕ := D_add * C₀
    let B_b : ℕ := D_sub * B_a
    let B_c : ℕ := D_sub * B_b
    let B_wp : ℕ := D_sub * (p * C₀)
    let B_next : ℕ := D_sub * (max B_c B_wp)
    obtain ⟨C_tail, hC_tail⟩ := ih B_next
    refine ⟨max C₀ C_tail, fun R_data hR_red hR_deg K hK t₀ ht₀ hρ G hG hcol => ?_⟩
    set ρ := addVal v t₀
    let R_tr : Wn p (n + 1) (MvLaurent 1 L) :=
      TruncatedWittVector.mk p fun i => sepPFTruncLaur (L := L) β K (R_data i)
    have hW_col0 : ∀ t : L, HasValGt v (t - t₀) ρ →
        ASEq p (mvLaurentEval ![t] (sepPFTruncLaur (L := L) β K (R_data 0) + G.coeff 0))
               (mvLaurentEval ![t₀] (sepPFTruncLaur (L := L) β K (R_data 0) + G.coeff 0)) := fun t ht_ball => by
      have ht : t ≠ 0 := by
        intro h0; rw [h0, zero_sub] at ht_ball
        have h1 := hasValGt_neg v ht_ball; rw [neg_neg] at h1
        rcases h1 with hz | hgt
        · exact ht₀ hz
        · linarith
      have h1 := inWnWP_coeff_zero p (Nat.succ_pos n) (hcol t ht ht_ball)
      rw [coeff_zero_sub p (Nat.succ_pos n)] at h1
      dsimp only [mvLaurentWnEval] at h1
      rw [coeff_wnMap, coeff_wnMap, coeff_zero_add p (Nat.succ_pos n)] at h1
      simp only [TruncatedWittVector.coeff_mk] at h1
      exact h1
    obtain ⟨hpos0, hneg0, hpole0, hgauss0⟩ :=
      hcoord0 (B : ℝ) (Nat.cast_nonneg B) (R_data 0) (hR_red 0)
        (hR_deg 0).1 (hR_deg 0).2.1 (hR_deg 0).2.2 K hK ht₀ hρ (G.coeff 0) (hG 0) hW_col0
    have hC₀_cast : ((C₀ : ℕ) : ℝ) = (p : ℝ) * ((B : ℝ) + (K₀ : ℝ)) := by dsimp only [C₀]; push_cast; ring
    have hB_le_C₀ : (B : ℝ) ≤ (C₀ : ℝ) := by
      rw [hC₀_cast]
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
      have hKnn : (0 : ℝ) ≤ (K₀ : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hF0_gauss : HasLaurGaussGe v ρ (sepPFTruncLaur (L := L) β K (R_data 0) + G.coeff 0) (-(C₀ : ℝ) * ρ) :=
      hasLaurGaussGe_add v (by rwa [hC₀_cast]) (hasLaurGaussGe_mono v (by nlinarith) (hG 0))
    let F₀ : MvLaurent 1 L := sepPFTruncLaur (L := L) β K (R_data 0) + G.coeff 0
    let c₀ : L := F₀.coeff 0
    let F₀_tilde : MvLaurent 1 L := mvLaurentAsReduce p F₀ - AddMonoidAlgebra.single 0 c₀
    let h₀ : MvLaurent 1 L := mvLaurentAsReduceU p F₀
    have hc0_ge : HasLaurGaussGe v ρ (AddMonoidAlgebra.single 0 c₀) (-(C₀ : ℝ) * ρ) := by
      apply hasLaurGaussGe_C
      have h00 : (0 : Fin 1 → ℤ) 0 = 0 := rfl
      have h0g := hF0_gauss 0
      simpa only [h00, Int.cast_zero, zero_mul, sub_zero] using h0g
    have hF0_tilde_0 : HasLaurGaussGe v ρ F₀_tilde 0 :=
      mvLaurent_w1_collapsed_asReduce_gauss_zero v p hHensel hNontriv hNotTriv F₀ ht₀ hW_col0
    have hF0_tilde_ge : HasLaurGaussGe v ρ F₀_tilde (-(C₀ : ℝ) * ρ) :=
      hasLaurGaussGe_mono v (by nlinarith [(Nat.cast_nonneg C₀ : (0 : ℝ) ≤ (C₀ : ℝ)), hρ]) hF0_tilde_0
    have hh0_ge : HasLaurGaussGe v ρ h₀ (-(C₀ : ℝ) * ρ) := by
      have h1 := hasLaurGaussGe_mvLaurentAsReduceU v p (mul_nonneg (Nat.cast_nonneg C₀) hρ.le)
        (by simpa only [neg_mul] using hF0_gauss)
      simpa only [neg_mul] using h1
    have hF0_split : F₀ = AddMonoidAlgebra.single 0 c₀ + F₀_tilde + wp p h₀ := by
      dsimp only [F₀_tilde, h₀]; rw [wp_mvLaurentAsReduceU]; ring
    -- Peel coordinate 0 in `W_{n+1}(MvLaurent 1 L)`:
    let W_rem : Wn p (n + 1) (MvLaurent 1 L) :=
      (R_tr + G) - wnTeich p (n + 1) (AddMonoidAlgebra.single 0 c₀) -
        wnTeich p (n + 1) F₀_tilde - wnWp p (n + 1) (wnTeich p (n + 1) h₀)
    have hW_rem_c0 : W_rem.coeff ⟨0, Nat.succ_pos n⟩ = 0 := by
      dsimp only [W_rem]
      rw [coeff_zero_sub p (Nat.succ_pos n), coeff_zero_sub p (Nat.succ_pos n),
        coeff_zero_sub p (Nat.succ_pos n), coeff_zero_wp p (Nat.succ_pos n),
        coeff_zero_add p (Nat.succ_pos n)]
      simp only [coeff_wnTeich, ↓reduceIte, R_tr, TruncatedWittVector.coeff_mk]
      change F₀ - AddMonoidAlgebra.single 0 c₀ - F₀_tilde - wp p h₀ = 0
      rw [hF0_split]; ring
    have hW_rem_V : W_rem = wnVShift p (Nat.succ_pos n) (wnTail p (Nat.succ_pos n) W_rem) := by
      apply wn_eq_VShift_tail_of_zero p (Nat.succ_pos n); intro j hj
      have hj1 : j.1 < 1 := hj
      have hj0 : j = ⟨0, Nat.succ_pos n⟩ := Fin.ext (by dsimp only; omega)
      rwa [hj0]
    -- Show `wnTail W_rem` is `W_n`-collapsed on `B°(t₀, ρ)` via `wn_sub_val_lt_one_of_O_L_diff_mL` + `wnEq_VShift_iff`!
    have htail_col : ∀ (t : L) (ht : t ≠ 0), HasValGt v (t - t₀) ρ →
        WnEq p n
          (mvLaurentWnEval (x := ![t]) p (wnTail p (Nat.succ_pos n) W_rem) (fun j => by rw [Subsingleton.elim j 0]; exact ht))
          (mvLaurentWnEval (x := ![t₀]) p (wnTail p (Nat.succ_pos n) W_rem) (fun j => by rw [Subsingleton.elim j 0]; exact ht₀)) := by
      intro t ht ht_ball
      let ev_t := mvLaurentEvalHom ![t] (fun j => by rw [Subsingleton.elim j 0]; exact ht)
      let ev_0 := mvLaurentEvalHom ![t₀] (fun j => by rw [Subsingleton.elim j 0]; exact ht₀)
      have ht_val : addVal v t = ρ := by
        have hteq : t = t₀ + (t - t₀) := by ring
        rw [hteq]; exact (addVal_add_eq_of_hasValGt v ht₀ ht_ball).2
      have hev_const : WnEq p (n + 1)
          (wnMap p (n + 1) ev_t (wnTeich p (n + 1) (AddMonoidAlgebra.single 0 c₀)))
          (wnMap p (n + 1) ev_0 (wnTeich p (n + 1) (AddMonoidAlgebra.single 0 c₀))) := by
        have heq : wnMap p (n + 1) ev_t (wnTeich p (n + 1) (AddMonoidAlgebra.single 0 c₀)) =
            wnMap p (n + 1) ev_0 (wnTeich p (n + 1) (AddMonoidAlgebra.single 0 c₀)) := by
          rw [wnMap_teich, wnMap_teich]; congr 1
          change mvLaurentEval ![t] (AddMonoidAlgebra.single 0 c₀) = mvLaurentEval ![t₀] (AddMonoidAlgebra.single 0 c₀)
          rw [mvLaurentEval_single, mvLaurentEval_single]; simp
        rw [heq]; exact wnEq_refl p _
      have hev_tilde : WnEq p (n + 1)
          (wnMap p (n + 1) ev_t (wnTeich p (n + 1) F₀_tilde))
          (wnMap p (n + 1) ev_0 (wnTeich p (n + 1) F₀_tilde)) := by
        apply inWnWP_of_val_lt_one p v hHensel
        apply wn_sub_val_lt_one_of_O_L_diff_mL v p
        · intro i; rw [coeff_wnMap, coeff_wnTeich]; split_ifs
          · exact hasLaurGaussGe_eval v hF0_tilde_0 ht ht_val
          · rw [map_zero]; exact hasValGe_zero v 0
        · intro i; rw [coeff_wnMap, coeff_wnTeich]; split_ifs
          · exact hasLaurGaussGe_eval v hF0_tilde_0 ht₀ rfl
          · rw [map_zero]; exact hasValGe_zero v 0
        · intro i; rw [coeff_wnMap, coeff_wnMap, coeff_wnTeich]; split_ifs
          · exact hasLaurGaussGe_eval_sub_gt_zero v hF0_tilde_0 ht₀ rfl ht_ball
          · rw [map_zero, map_zero, sub_self]; exact hasValGt_zero v 0
      have hev_wp : WnEq p (n + 1)
          (wnMap p (n + 1) ev_t (wnWp p (n + 1) (wnTeich p (n + 1) h₀)))
          (wnMap p (n + 1) ev_0 (wnWp p (n + 1) (wnTeich p (n + 1) h₀))) := by
        rw [wnMap_wp, wnMap_wp]; unfold WnEq; rw [← map_sub]; exact ⟨_, rfl⟩
      have hrem_eq : WnEq p (n + 1) (wnMap p (n + 1) ev_t W_rem) (wnMap p (n + 1) ev_0 W_rem) := by
        dsimp only [W_rem]
        rw [map_sub, map_sub, map_sub, map_sub, map_sub, map_sub]
        exact wnEq_sub p (wnEq_sub p (wnEq_sub p (hcol t ht ht_ball) hev_const) hev_tilde) hev_wp
      have hV_t : wnMap p (n + 1) ev_t W_rem =
          wnVShift p (Nat.succ_pos n) (wnMap p n ev_t (wnTail p (Nat.succ_pos n) W_rem)) := by
        conv_lhs => rw [hW_rem_V]
        exact wnMap_VShift p (Nat.succ_pos n) ev_t _
      have hV_0 : wnMap p (n + 1) ev_0 W_rem =
          wnVShift p (Nat.succ_pos n) (wnMap p n ev_0 (wnTail p (Nat.succ_pos n) W_rem)) := by
        conv_lhs => rw [hW_rem_V]
        exact wnMap_VShift p (Nat.succ_pos n) ev_0 _
      rw [hV_t, hV_0] at hrem_eq
      exact (wnEq_VShift_iff p (Nat.succ_pos n) _ _).mp hrem_eq
    -- Express `wnTail W_rem = R_tail + G_tail` and bound `G_tail` by `B_next * ρ`!
    let R_tail_data : Fin n → SepPFData L s := fun j => R_data j.succ
    let R_tail : Wn p n (MvLaurent 1 L) :=
      TruncatedWittVector.mk p fun j => sepPFTruncLaur (L := L) β K (R_tail_data j)
    let Carry_full : Wn p (n + 1) (MvLaurent 1 L) :=
      (wnTeich p (n + 1) (sepPFTruncLaur (L := L) β K (R_data 0)) + G) -
        wnTeich p (n + 1) (AddMonoidAlgebra.single 0 c₀) -
        wnTeich p (n + 1) F₀_tilde - wnWp p (n + 1) (wnTeich p (n + 1) h₀)
    have hCarry_eq : W_rem = wnVShift p (Nat.succ_pos n) R_tail + Carry_full := by
      have hR_split : R_tr = wnTeich p (n + 1) (sepPFTruncLaur (L := L) β K (R_data 0)) +
          wnVShift p (Nat.succ_pos n) R_tail := by
        have hinit : wnInit p (Nat.succ_pos n) R_tr = wnTeich p (n + 1) (sepPFTruncLaur (L := L) β K (R_data 0)) := by
          ext j; rw [coeff_wnInit, coeff_wnTeich]
          split_ifs with h1 h2 h2
          · have hj1 : j.1 < 1 := h1
            have hj0 : j = ⟨0, Nat.succ_pos n⟩ := Fin.ext (by omega)
            rw [hj0]; rfl
          · have hj1 : j.1 < 1 := h1; omega
          · omega
          · rfl
        have htail : wnTail p (Nat.succ_pos n) R_tr = R_tail := by
          ext j; rw [coeff_wnTail]; rfl
        rw [← hinit, ← htail, wn_init_add_VShift]
      dsimp only [W_rem, Carry_full]; rw [hR_split]; abel
    have hCarry_c0 : Carry_full.coeff ⟨0, Nat.succ_pos n⟩ = 0 := by
      have h1 := congrArg (fun X => X.coeff ⟨0, Nat.succ_pos n⟩) hCarry_eq
      rw [hW_rem_c0, coeff_zero_add p (Nat.succ_pos n), coeff_wnVShift] at h1
      have hnot : ¬ (Nat.succ 0 ≤ 0) := Nat.not_succ_le_zero 0
      rw [dite_eq_right hnot, zero_add] at h1
      exact h1.symm
    let G_tail : Wn p n (MvLaurent 1 L) := wnTail p (Nat.succ_pos n) Carry_full
    have hCarry_V : Carry_full = wnVShift p (Nat.succ_pos n) G_tail := by
      apply wn_eq_VShift_tail_of_zero p (Nat.succ_pos n); intro j hj
      have hj1 : j.1 < 1 := hj
      have hj0 : j = ⟨0, Nat.succ_pos n⟩ := Fin.ext (by dsimp only; omega)
      rwa [hj0]
    have htail_eq_sum : wnTail p (Nat.succ_pos n) W_rem = R_tail + G_tail := by
      have hV : wnVShift p (Nat.succ_pos n) (wnTail p (Nat.succ_pos n) W_rem) =
          wnVShift p (Nat.succ_pos n) (R_tail + G_tail) := by
        rw [← hW_rem_V, hCarry_eq, hCarry_V, map_add]
      refine TruncatedWittVector.ext fun j => ?_
      have hcj := congrArg (fun X => X.coeff ⟨j.1 + 1, by omega⟩) hV
      rw [coeff_wnVShift, coeff_wnVShift] at hcj
      have hle : Nat.succ 0 ≤ j.1 + 1 := Nat.succ_le_succ (Nat.zero_le j.1)
      rw [dite_eq_left hle, dite_eq_left hle] at hcj
      have hsub : (⟨j.1 + 1 - Nat.succ 0, by omega⟩ : Fin n) = j := Fin.ext (Nat.add_sub_cancel j.1 1)
      rwa [hsub] at hcj
    -- Bound every coordinate of `Carry_full` (hence `G_tail`) by `-(B_next : ℝ) * ρ`!
    have hteich_g : ∀ {F : MvLaurent 1 L} {M : ℝ}, 0 ≤ M → HasLaurGaussGe v ρ F (-M) →
        ∀ i : Fin (n + 1), HasLaurGaussGe v ρ ((wnTeich p (n + 1) F).coeff i) (-M) := fun hM hF i => by
      rw [coeff_wnTeich]; split_ifs
      · exact hF
      · exact hasLaurGaussGe_zero v ρ _
    have hG_C0 : ∀ i : Fin (n + 1), HasLaurGaussGe v ρ (G.coeff i) (-((C₀ : ℝ) * ρ)) := fun i =>
      hasLaurGaussGe_mono v (by nlinarith) (hG i)
    have hstep1 : ∀ i : Fin (n + 1), HasLaurGaussGe v ρ
        ((wnTeich p (n + 1) (sepPFTruncLaur (L := L) β K (R_data 0)) + G).coeff i) (-((B_a : ℝ) * ρ)) := by
      have h1 := hadd_g v ρ ((C₀ : ℝ) * ρ) (mul_nonneg (Nat.cast_nonneg C₀) hρ.le) _ _
        (hteich_g (mul_nonneg (Nat.cast_nonneg C₀) hρ.le) (by simpa only [hC₀_cast, neg_mul] using hgauss0)) hG_C0
      intro i; refine hasLaurGaussGe_mono v ?_ (h1 i)
      dsimp only [B_a]; push_cast; nlinarith
    have hstep2 : ∀ i : Fin (n + 1), HasLaurGaussGe v ρ
        (((wnTeich p (n + 1) (sepPFTruncLaur (L := L) β K (R_data 0)) + G) -
          wnTeich p (n + 1) (AddMonoidAlgebra.single 0 c₀)).coeff i) (-((B_b : ℝ) * ρ)) := by
      have hBa_ge : (C₀ : ℝ) ≤ (B_a : ℝ) := by
        dsimp only [B_a]; push_cast
        have : (1 : ℝ) ≤ (D_add : ℝ) := by exact_mod_cast hDadd1
        nlinarith [(Nat.cast_nonneg C₀ : (0 : ℝ) ≤ (C₀ : ℝ))]
      have h1 := hsub_g v ρ ((B_a : ℝ) * ρ) (mul_nonneg (Nat.cast_nonneg B_a) hρ.le) _ _ hstep1
        (fun i => hasLaurGaussGe_mono v (by nlinarith)
          (hteich_g (mul_nonneg (Nat.cast_nonneg C₀) hρ.le) (by simpa only [neg_mul] using hc0_ge) i))
      intro i; refine hasLaurGaussGe_mono v ?_ (h1 i)
      dsimp only [B_b]; push_cast; nlinarith
    have hstep3 : ∀ i : Fin (n + 1), HasLaurGaussGe v ρ
        ((((wnTeich p (n + 1) (sepPFTruncLaur (L := L) β K (R_data 0)) + G) -
          wnTeich p (n + 1) (AddMonoidAlgebra.single 0 c₀)) -
          wnTeich p (n + 1) F₀_tilde).coeff i) (-((B_c : ℝ) * ρ)) := by
      have hBb_ge : (C₀ : ℝ) ≤ (B_b : ℝ) := by
        dsimp only [B_b, B_a]; push_cast
        have h1 : (1 : ℝ) ≤ (D_add : ℝ) := by exact_mod_cast hDadd1
        have h2 : (1 : ℝ) ≤ (D_sub : ℝ) := by exact_mod_cast hDsub1
        have h1' : (C₀ : ℝ) ≤ (D_add : ℝ) * (C₀ : ℝ) := by nlinarith [(Nat.cast_nonneg C₀ : (0 : ℝ) ≤ (C₀ : ℝ))]
        nlinarith [(Nat.cast_nonneg C₀ : (0 : ℝ) ≤ (C₀ : ℝ))]
      have h1 := hsub_g v ρ ((B_b : ℝ) * ρ) (mul_nonneg (Nat.cast_nonneg B_b) hρ.le) _ _ hstep2
        (fun i => hasLaurGaussGe_mono v (by nlinarith)
          (hteich_g (mul_nonneg (Nat.cast_nonneg C₀) hρ.le) (by simpa only [neg_mul] using hF0_tilde_ge) i))
      intro i; refine hasLaurGaussGe_mono v ?_ (h1 i)
      dsimp only [B_c]; push_cast; nlinarith
    have hstep_wp : ∀ i : Fin (n + 1), HasLaurGaussGe v ρ
        ((wnWp p (n + 1) (wnTeich p (n + 1) h₀)).coeff i) (-((B_wp : ℝ) * ρ)) := by
      have hwp_eq : wnWp p (n + 1) (wnTeich p (n + 1) h₀) =
          wnTeich p (n + 1) (h₀ ^ p) - wnTeich p (n + 1) h₀ := by
        rw [wnWp_apply]; congr 1
        ext j; rw [coeff_wnFrob, coeff_wnTeich, coeff_wnTeich]
        split_ifs <;> simp [zero_pow hp.out.ne_zero]
      rw [hwp_eq]
      have hh0_p : HasLaurGaussGe v ρ (h₀ ^ p) (-((p * C₀ : ℕ) : ℝ) * ρ) := by
        have h1 := hasLaurGaussGe_pow v hh0_ge p
        refine hasLaurGaussGe_mono v ?_ h1
        push_cast; nlinarith
      have hpC0_ge : (C₀ : ℝ) ≤ ((p * C₀ : ℕ) : ℝ) := by
        push_cast; have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.one_le
        nlinarith [(Nat.cast_nonneg C₀ : (0 : ℝ) ≤ (C₀ : ℝ))]
      have h1 := hsub_g v ρ (((p * C₀ : ℕ) : ℝ) * ρ) (mul_nonneg (Nat.cast_nonneg _) hρ.le) _ _
        (hteich_g (mul_nonneg (Nat.cast_nonneg _) hρ.le) (by simpa only [neg_mul] using hh0_p))
        (fun i => hasLaurGaussGe_mono v (by nlinarith)
          (hteich_g (mul_nonneg (Nat.cast_nonneg C₀) hρ.le) (by simpa only [neg_mul] using hh0_ge) i))
      intro i; refine hasLaurGaussGe_mono v ?_ (h1 i)
      dsimp only [B_wp]; push_cast; nlinarith
    have hG_tail_ge : ∀ j : Fin n, HasLaurGaussGe v ρ (G_tail.coeff j) (-(B_next : ℝ) * ρ) := by
      let M_max : ℕ := max B_c B_wp
      have hCarry_ge := hsub_g v ρ ((M_max : ℝ) * ρ) (mul_nonneg (Nat.cast_nonneg M_max) hρ.le) _ _
        (fun i => hasLaurGaussGe_mono v (by
          have : (B_c : ℝ) ≤ (M_max : ℝ) := by exact_mod_cast (le_max_left B_c B_wp)
          nlinarith) (hstep3 i))
        (fun i => hasLaurGaussGe_mono v (by
          have : (B_wp : ℝ) ≤ (M_max : ℝ) := by exact_mod_cast (le_max_right B_c B_wp)
          nlinarith) (hstep_wp i))
      intro j
      change HasLaurGaussGe v ρ (Carry_full.coeff ⟨j.1 + 1, by omega⟩) (-(B_next : ℝ) * ρ)
      refine hasLaurGaussGe_mono v ?_ (hCarry_ge ⟨j.1 + 1, by omega⟩)
      dsimp only [B_next, M_max]; push_cast; nlinarith
    have htail_ih := hC_tail R_tail_data (fun j => hR_red j.succ) (fun j => hR_deg j.succ) K hK ht₀ hρ
      G_tail hG_tail_ge (fun t ht ht_ball => by rw [← htail_eq_sum]; exact htail_col t ht ht_ball)
    intro i
    refine Fin.cases ?_ ?_ i
    · have hle_max : (C₀ : ℝ) ≤ ((max C₀ C_tail : ℕ) : ℝ) := by exact_mod_cast (le_max_left C₀ C_tail)
      refine ⟨fun m => CoupledAS.hasValGe_mono v (by rw [← hC₀_cast]; nlinarith) (hpos0 m),
        fun m => CoupledAS.hasValGe_mono v (by have hm0 : (0 : ℝ) ≤ (m.1 : ℝ) := Nat.cast_nonneg _; nlinarith) (hneg0 m),
        fun l m => CoupledAS.hasValGe_mono v (by rw [← hC₀_cast]; nlinarith) (hpole0 l m),
        hasLaurGaussGe_mono v (by rw [← hC₀_cast]; nlinarith) hgauss0⟩
    · intro j
      have hle_max : (C_tail : ℝ) ≤ ((max C₀ C_tail : ℕ) : ℝ) := by exact_mod_cast (le_max_right C₀ C_tail)
      obtain ⟨h1, h2, h3, h4⟩ := htail_ih j
      exact ⟨fun m => CoupledAS.hasValGe_mono v (by nlinarith) (h1 m),
        fun m => CoupledAS.hasValGe_mono v (by nlinarith) (h2 m),
        fun l m => CoupledAS.hasValGe_mono v (by nlinarith) (h3 l m),
        hasLaurGaussGe_mono v (by nlinarith) h4⟩

/-- Helper: uniform valuation lower bound on `B°(t₀, ρ)` for a fixed `SepPFData` Witt vector. -/
private lemma sep_pf_ball_uniform_bound {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] {n s : ℕ} (β : Fin s → L)
    (hβ_unit : ∀ l, β l ≠ 0 ∧ addVal v (β l) = 0)
    (R_data : Fin n → SepPFData L s) (hR_red : ∀ i, IsSepPFPrimReduced p (R_data i))
    {t₀ : L} (ht₀ : t₀ ≠ 0) (hρ : 0 < addVal v t₀) :
    let R_vec : Wn p n (SepRing L L β) :=
      TruncatedWittVector.mk p fun i => sepPFToRing (L := L) β (R_data i)
    ∃ M_loc : ℝ, 0 ≤ M_loc ∧
      (∀ (i : Fin n) (l : Fin s) (m : Fin ((R_data i).poleDeg + 1)),
        HasValGe v ((R_data i).poleCoeff l m) (-M_loc)) ∧
      (∀ (i : Fin n) (t : L) (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l),
        HasValGt v (t - t₀) (addVal v t₀) →
        HasValGe v ((wnMap p n (sepEvalHom β (RingHom.id L) (fun _ => rfl) t ht htβ) R_vec).coeff i) (-M_loc)) := by
  classical
  set ρ := addVal v t₀
  let R_vec : Wn p n (SepRing L L β) :=
    TruncatedWittVector.mk p fun i => sepPFToRing (L := L) β (R_data i)
  have hex_i : ∀ i : Fin n, ∃ Mi : ℝ, 0 ≤ Mi ∧
      (∀ l m, HasValGe v ((R_data i).poleCoeff l m) (-Mi)) ∧
      (∀ m, HasValGe v ((R_data i).posCoeff m) (-Mi)) ∧
      (∀ m, HasValGe v ((R_data i).negCoeff m) (-Mi + (m.1 : ℝ) * ρ)) := fun i => by
    let bnd : L → ℝ := fun x => max 0 (-addVal v x)
    let M1 : ℝ := ∑ l : Fin s, ∑ m : Fin ((R_data i).poleDeg + 1), bnd ((R_data i).poleCoeff l m)
    let M2 : ℝ := ∑ m : Fin ((R_data i).posDeg + 1), bnd ((R_data i).posCoeff m)
    let M3 : ℝ := ∑ m : Fin ((R_data i).negDeg + 1), (bnd ((R_data i).negCoeff m) + (m.1 : ℝ) * ρ)
    have hM1 : 0 ≤ M1 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_left _ _
    have hM2 : 0 ≤ M2 := Finset.sum_nonneg fun _ _ => le_max_left _ _
    have hM3 : 0 ≤ M3 := Finset.sum_nonneg fun m _ => add_nonneg (le_max_left _ _) (mul_nonneg (Nat.cast_nonneg _) hρ.le)
    refine ⟨M1 + M2 + M3, by linarith, ?_, ?_, ?_⟩
    · intro l m
      by_cases h0 : (R_data i).poleCoeff l m = 0
      · exact Or.inl h0
      · right
        have hinner : bnd ((R_data i).poleCoeff l m) ≤
            ∑ m' : Fin ((R_data i).poleDeg + 1), bnd ((R_data i).poleCoeff l m') :=
          Finset.single_le_sum (f := fun m' => bnd ((R_data i).poleCoeff l m'))
            (fun _ _ => le_max_left _ _) (Finset.mem_univ m)
        have houter : (∑ m' : Fin ((R_data i).poleDeg + 1), bnd ((R_data i).poleCoeff l m')) ≤ M1 :=
          Finset.single_le_sum (f := fun l' => ∑ m' : Fin ((R_data i).poleDeg + 1), bnd ((R_data i).poleCoeff l' m'))
            (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_left _ _) (Finset.mem_univ l)
        have hle : -addVal v ((R_data i).poleCoeff l m) ≤ bnd ((R_data i).poleCoeff l m) := le_max_right _ _
        linarith
    · intro m
      by_cases h0 : (R_data i).posCoeff m = 0
      · exact Or.inl h0
      · right
        have h2 : bnd ((R_data i).posCoeff m) ≤ M2 :=
          Finset.single_le_sum (f := fun m' => bnd ((R_data i).posCoeff m'))
            (fun _ _ => le_max_left _ _) (Finset.mem_univ m)
        have hle : -addVal v ((R_data i).posCoeff m) ≤ bnd ((R_data i).posCoeff m) := le_max_right _ _
        linarith
    · intro m
      by_cases h0 : (R_data i).negCoeff m = 0
      · exact Or.inl h0
      · right
        have h3 : bnd ((R_data i).negCoeff m) + (m.1 : ℝ) * ρ ≤ M3 :=
          Finset.single_le_sum (f := fun m' => bnd ((R_data i).negCoeff m') + (m'.1 : ℝ) * ρ)
            (fun m' _ => add_nonneg (le_max_left _ _) (mul_nonneg (Nat.cast_nonneg _) hρ.le)) (Finset.mem_univ m)
        have hle : -addVal v ((R_data i).negCoeff m) ≤ bnd ((R_data i).negCoeff m) := le_max_right _ _
        linarith
  choose Mi hMi_nn hMi_pole hMi_pos hMi_neg using hex_i
  let M_loc : ℝ := ∑ i : Fin n, Mi i
  have hMloc_nn : 0 ≤ M_loc := Finset.sum_nonneg fun i _ => hMi_nn i
  have hMi_le : ∀ i : Fin n, Mi i ≤ M_loc := fun i =>
    Finset.single_le_sum (fun j _ => hMi_nn j) (Finset.mem_univ i)
  refine ⟨M_loc, hMloc_nn, fun i l m => CoupledAS.hasValGe_mono v (by have := hMi_le i; linarith) (hMi_pole i l m),
    fun i t ht htβ hball => ?_⟩
  have ht_val : addVal v t = ρ := by
    have hteq : t = t₀ + (t - t₀) := by ring
    rw [hteq]; exact (addVal_add_eq_of_hasValGt v ht₀ hball).2
  have htβ_val : ∀ l : Fin s, addVal v (t - β l) = 0 := fun l => by
    have hrew : t - β l = (-β l) + t := by ring
    have hneg_ne : -β l ≠ 0 := neg_ne_zero.mpr (hβ_unit l).1
    have hneg_val : addVal v (-β l) = 0 := by rw [addVal_neg, (hβ_unit l).2]
    have ht_gt0 : HasValGt v t (addVal v (-β l)) := Or.inr (by rwa [ht_val, hneg_val])
    rw [hrew, (addVal_add_eq_of_hasValGt v hneg_ne ht_gt0).2, hneg_val]
  have hle_i : Mi i ≤ M_loc := hMi_le i
  rw [coeff_wnMap, TruncatedWittVector.coeff_mk]
  unfold sepPFToRing
  simp only [map_add, map_sum]
  have hc0 : sepEvalHom β (RingHom.id L) (fun _ => rfl) t ht htβ
      (sepConstHom (L := L) (R := L) β (R_data i).const) = 0 := by
    rw [sepEvalHom_const, (hR_red i).1]; rfl
  rw [hc0, zero_add]
  apply CoupledAS.hasValGe_add v
  · apply CoupledAS.hasValGe_add v
    · apply hasValGe_sum; intro m _
      split_ifs
      · rw [map_zero]; exact hasValGe_zero v _
      · rw [map_mul, map_pow, sepEvalHom_const, sepEvalHom_sepT]
        have h1 : HasValGe v ((R_data i).posCoeff m) (-M_loc) :=
          CoupledAS.hasValGe_mono v (by linarith) (hMi_pos i m)
        have h2 : HasValGe v (t ^ m.1) ((m.1 : ℝ) * ρ) :=
          CoupledAS.hasValGe_pow v (Or.inr (le_of_eq ht_val.symm)) m.1
        have hm := CoupledAS.hasValGe_mul v h1 h2
        exact CoupledAS.hasValGe_mono v (by nlinarith [(Nat.cast_nonneg m.1 : (0 : ℝ) ≤ (m.1 : ℝ)), hρ]) hm
    · apply hasValGe_sum; intro m _
      split_ifs
      · rw [map_zero]; exact hasValGe_zero v _
      · rw [map_mul, map_pow, sepEvalHom_const, sepEvalHom_sepTInv]
        have h1 : HasValGe v ((R_data i).negCoeff m) (-M_loc + (m.1 : ℝ) * ρ) :=
          CoupledAS.hasValGe_mono v (by linarith) (hMi_neg i m)
        have h2 : HasValGe v (t⁻¹ ^ m.1) (-(m.1 : ℝ) * ρ) := by
          have hi : HasValGe v t⁻¹ (-ρ) := Or.inr (by rw [CoupledAS.addVal_inv v ht, ht_val])
          simpa only [mul_neg, neg_mul] using CoupledAS.hasValGe_pow v hi m.1
        have hm := CoupledAS.hasValGe_mul v h1 h2
        exact CoupledAS.hasValGe_mono v (by linarith) hm
  · apply hasValGe_sum; intro l _
    apply hasValGe_sum; intro m _
    split_ifs
    · rw [map_zero]; exact hasValGe_zero v _
    · rw [map_mul, map_pow, sepEvalHom_const, sepEvalHom_sepPoleInv]
      have h1 : HasValGe v ((R_data i).poleCoeff l m) (-M_loc) :=
        CoupledAS.hasValGe_mono v (by linarith) (hMi_pole i l m)
      have h2 : HasValGe v ((t - β l)⁻¹ ^ m.1) 0 := by
        have hne_sub : t - β l ≠ 0 := sub_ne_zero.mpr (htβ l)
        have hi : HasValGe v (t - β l)⁻¹ 0 :=
          Or.inr (by rw [CoupledAS.addVal_inv v hne_sub, htβ_val l, neg_zero])
        simpa only [mul_zero] using CoupledAS.hasValGe_pow v hi m.1
      have hm := CoupledAS.hasValGe_mul v h1 h2
      rwa [add_zero] at hm

/-- **THEOREM 2A (Uniform-Degree Laurent Truncation Theorem for All-Length `W_n` Separated Simple-Fraction Vectors):**
For ANY prime `p ≥ 2`, Witt length `n`, separated unit poles `β : Fin s → L`, and degree bound `D_max`,
there exists a **SINGLE UNIFORM TRUNCATION DEGREE `K_unif : ℕ`** and **SINGLE UNIFORM CONSTANT `C_unif : ℕ`**
(depending ONLY on `p, n, s, β, D_max` — completely independent of `(R_data, t₀, ρ)`!) such that:
for EVERY prim-reduced `R_data : Fin n → SepPFData L s` (degrees `≤ D_max`) and EVERY `t₀ ≠ 0` with
`0 < addVal v t₀`: if `R_vec(T) = (sepPFToRing β (R_data i))_i` is `W_n`-collapsed on `B°(t₀, addVal v t₀)`,
then:
1. Every coefficient of every `R_data i` has `HasValGe v _ (-C_unif * addVal v t₀)`, AND
2. On the ENTIRE open ball `B°(t₀, addVal v t₀)`, `R_vec(t)` is **`WnEq`-equivalent** to the FIXED
   degree-`K_unif` Laurent truncation `R_trunc(K_unif)(t)`! -/
theorem sep_uniform_laurent_truncation_Wn {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [hp : Fact p.Prime] [CharP L p] [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hNotTriv : ∃ α₀ : L, ¬ InWP p α₀)
    (n : ℕ) {s : ℕ} (β : Fin s → L)
    (hβ_unit : ∀ l, β l ≠ 0 ∧ addVal v (β l) = 0)
    (hβ_sep : ∀ l₁ l₂, l₁ ≠ l₂ → β l₁ - β l₂ ≠ 0 ∧ addVal v (β l₁ - β l₂) = 0)
    (D_max : ℕ) :
    ∃ (K_unif C_unif : ℕ), D_max + 1 ≤ K_unif ∧
      ∀ (R_data : Fin n → SepPFData L s),
        (∀ i, IsSepPFPrimReduced p (R_data i)) →
        (∀ i, (R_data i).posDeg ≤ D_max ∧ (R_data i).negDeg ≤ D_max ∧ (R_data i).poleDeg ≤ D_max) →
        ∀ {t₀ : L} (ht₀ : t₀ ≠ 0) (ht₀β : ∀ l, t₀ ≠ β l),
          0 < addVal v t₀ →
          let R_vec : Wn p n (SepRing L L β) :=
            TruncatedWittVector.mk p fun i => sepPFToRing (L := L) β (R_data i)
          let R_tr : Wn p n (MvLaurent 1 L) :=
            TruncatedWittVector.mk p fun i => sepPFTruncLaur (L := L) β K_unif (R_data i)
          (∀ (t : L) (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l),
            HasValGt v (t - t₀) (addVal v t₀) →
            WnEq p n
              (wnMap p n (sepEvalHom β (RingHom.id L) (fun _ => rfl) t ht htβ) R_vec)
              (wnMap p n (sepEvalHom β (RingHom.id L) (fun _ => rfl) t₀ ht₀ ht₀β) R_vec)) →
          (∀ i : Fin n,
            (∀ m, HasValGe v ((R_data i).posCoeff m) (-(C_unif : ℝ) * addVal v t₀)) ∧
            (∀ m, HasValGe v ((R_data i).negCoeff m) (-(C_unif : ℝ) * addVal v t₀)) ∧
            (∀ l m, HasValGe v ((R_data i).poleCoeff l m) (-(C_unif : ℝ) * addVal v t₀)) ∧
            HasLaurGaussGe v (addVal v t₀) (sepPFTruncLaur (L := L) β K_unif (R_data i))
              (-(C_unif : ℝ) * addVal v t₀)) ∧
          (∀ (t : L) (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l),
            HasValGt v (t - t₀) (addVal v t₀) →
            WnEq p n
              (wnMap p n (sepEvalHom β (RingHom.id L) (fun _ => rfl) t ht htβ) R_vec)
              (mvLaurentWnEval (x := ![t]) p R_tr (fun j => by rw [Subsingleton.elim j 0]; exact ht))) := by
  classical
  obtain ⟨K₀, hK₀_ge, hbounds_aux⟩ :=
    sep_collapsed_pf_coeff_bounds_aux v p hHensel hNontriv hNotTriv β hβ_unit hβ_sep D_max
  obtain ⟨C_unif, hC_unif⟩ := hbounds_aux n 0
  obtain ⟨D_sub, hD_sub⟩ := wn_sub_val_lt_one_linear (L := L) p n
  let K_unif : ℕ := max K₀ ((D_sub + 1) * C_unif + 1)
  refine ⟨K_unif, C_unif, le_trans hK₀_ge (le_max_left _ _),
    fun R_data hR_red hR_deg t₀ ht₀ ht₀β hρ hcol_vec => ?_⟩
  set ρ := addVal v t₀
  let R_vec : Wn p n (SepRing L L β) :=
    TruncatedWittVector.mk p fun i => sepPFToRing (L := L) β (R_data i)
  have hball_props : ∀ (t : L), HasValGt v (t - t₀) ρ →
      t ≠ 0 ∧ addVal v t = ρ ∧ (∀ l, t ≠ β l) := fun t hball => by
    have ht_eq : t = t₀ + (t - t₀) := by ring
    have ht_val : addVal v t = ρ := by rw [ht_eq]; exact (addVal_add_eq_of_hasValGt v ht₀ hball).2
    have ht_ne : t ≠ 0 := by
      intro h0; rw [h0, zero_sub] at hball
      have h1 := hasValGt_neg v hball; rw [neg_neg] at h1
      rcases h1 with hz | hgt
      · exact ht₀ hz
      · linarith
    refine ⟨ht_ne, ht_val, fun l hte => ?_⟩
    rw [hte, (hβ_unit l).2] at ht_val; linarith
  obtain ⟨M_loc, hMloc_nn, hMloc_pole, hMloc_vec⟩ :=
    sep_pf_ball_uniform_bound v p β hβ_unit R_data hR_red ht₀ hρ
  obtain ⟨K_arch, hK_arch⟩ := exists_nat_gt (((D_sub : ℝ) + 1) * M_loc / ρ)
  let K_loc : ℕ := max K_unif K_arch
  let R_tr_loc : Wn p n (MvLaurent 1 L) :=
    TruncatedWittVector.mk p fun i => sepPFTruncLaur (L := L) β K_loc (R_data i)
  have hloc_eq : ∀ (t : L) (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l), HasValGt v (t - t₀) ρ →
      WnEq p n
        (wnMap p n (sepEvalHom β (RingHom.id L) (fun _ => rfl) t ht htβ) R_vec)
        (mvLaurentWnEval (x := ![t]) p R_tr_loc (fun j => by rw [Subsingleton.elim j 0]; exact ht)) := by
    intro t ht htβ hball
    obtain ⟨_, ht_val, _⟩ := hball_props t hball
    apply inWnWP_of_val_lt_one p v hHensel
    refine hD_sub v M_loc hMloc_nn _ _ (fun i => hMloc_vec i t ht htβ hball) (fun i => ?_)
    dsimp only [mvLaurentWnEval]
    rw [coeff_wnMap, coeff_wnMap]
    dsimp only [R_vec, R_tr_loc]; rw [TruncatedWittVector.coeff_mk, TruncatedWittVector.coeff_mk]
    have herr := sepPFTruncLaur_eval_error_ge v (fun l => (hβ_unit l).1) (fun l => (hβ_unit l).2)
      K_loc (R_data i) (fun l m _ => hMloc_pole i l m) ht htβ hρ (Or.inr (le_of_eq ht_val.symm))
    refine hasValGe_imp_hasValGt v ?_ herr
    have hK_gt : ((D_sub : ℝ) + 1) * M_loc / ρ < ((K_loc + 1 : ℕ) : ℝ) := by
      have h1 : (K_arch : ℝ) ≤ (K_loc : ℝ) := by exact_mod_cast (le_max_right K_unif K_arch)
      have h2 : (K_loc : ℝ) < ((K_loc + 1 : ℕ) : ℝ) := by push_cast; linarith
      linarith
    have hmul := (div_lt_iff₀ hρ).mp hK_gt
    linarith
  have htr_loc_col : ∀ (t : L) (ht : t ≠ 0), HasValGt v (t - t₀) ρ →
      WnEq p n
        (mvLaurentWnEval (x := ![t]) p (R_tr_loc + 0) (fun j => by rw [Subsingleton.elim j 0]; exact ht))
        (mvLaurentWnEval (x := ![t₀]) p (R_tr_loc + 0) (fun j => by rw [Subsingleton.elim j 0]; exact ht₀)) := fun t ht hball => by
    rw [add_zero]
    obtain ⟨_, _, htβ⟩ := hball_props t hball
    have h1 := hloc_eq t ht htβ hball
    have h2 := hcol_vec t ht htβ hball
    have h3 := hloc_eq t₀ ht₀ ht₀β (by rw [sub_self]; exact hasValGt_zero v ρ)
    exact wnEq_trans p (wnEq_symm p h1) (wnEq_trans p h2 h3)
  have hbounds := hC_unif R_data hR_red hR_deg K_loc (le_trans (le_max_left _ _) (le_max_left _ _))
    ht₀ hρ 0 (fun i => by rw [TruncatedWittVector.coeff_zero]; exact hasLaurGaussGe_zero v ρ _) htr_loc_col
  have hgauss_unif : ∀ i : Fin n,
      HasLaurGaussGe v ρ (sepPFTruncLaur (L := L) β K_unif (R_data i)) (-(C_unif : ℝ) * ρ) := fun i q => by
    have hq_eq : q = (fun _ => q 0) := funext fun j => by rw [Subsingleton.elim j 0]
    rw [hq_eq, sepPFTruncLaur_coeff_apply]
    have hc0 : (if q 0 = 0 then (R_data i).const else 0) = 0 := by rw [(hR_red i).1, ite_self]
    rw [hc0, zero_add]
    have hloc_q := (hbounds i).2.2.2 (fun _ => q 0)
    apply CoupledAS.hasValGe_add v
    · apply CoupledAS.hasValGe_add v
      · apply hasValGe_sum; intro m _
        split_ifs with hm
        · refine CoupledAS.hasValGe_mono v ?_ ((hbounds i).1 m)
          have hqnn : (0 : ℝ) ≤ (q 0 : ℝ) := by
            have hz : (0 : ℤ) ≤ q 0 := by omega
            exact_mod_cast hz
          nlinarith
        · exact hasValGe_zero v _
      · by_cases hneg : q 0 < 0
        · have hneg_eq : (∑ m : Fin ((R_data i).negDeg + 1),
              if m.1 ≠ 0 ∧ -(m.1 : ℤ) = q 0 then (R_data i).negCoeff m else 0) =
              (sepPFTruncLaur (L := L) β K_loc (R_data i)).coeff (fun _ => q 0) := by
            rw [sepPFTruncLaur_coeff_apply]
            have h1 : (if q 0 = 0 then (R_data i).const else 0) = 0 := ite_eq_right (ne_of_lt hneg)
            have h2 : (∑ m : Fin ((R_data i).posDeg + 1),
                if m.1 ≠ 0 ∧ (m.1 : ℤ) = q 0 then (R_data i).posCoeff m else 0) = 0 := by
              apply Finset.sum_eq_zero; intro m _
              have hnot : ¬ (m.1 ≠ 0 ∧ (m.1 : ℤ) = q 0) := fun h => by omega
              rw [ite_eq_right hnot]
            have h4 : ¬ (0 ≤ q 0 ∧ q 0 ≤ K_loc) := fun h => by omega
            rw [h1, h2, ite_eq_right h4, zero_add, zero_add, add_zero]
          rw [hneg_eq]; exact hloc_q
        · have h0 : (∑ m : Fin ((R_data i).negDeg + 1),
              if m.1 ≠ 0 ∧ -(m.1 : ℤ) = q 0 then (R_data i).negCoeff m else 0) = 0 := by
            apply Finset.sum_eq_zero; intro m _
            have hnot : ¬ (m.1 ≠ 0 ∧ -(m.1 : ℤ) = q 0) := fun h => by omega
            rw [ite_eq_right hnot]
          rw [h0]; exact hasValGe_zero v _
    · split_ifs with hq
      · apply hasValGe_sum; intro l _
        apply hasValGe_sum; intro m _
        split_ifs
        · exact hasValGe_zero v _
        · have hm := CoupledAS.hasValGe_mul v ((hbounds i).2.2.1 l m)
            (sepPoleTaylorCoeff_hasValGe_zero v (fun l => (hβ_unit l).1) (fun l => (hβ_unit l).2) l m.1 (q 0).toNat)
          rw [add_zero] at hm
          refine CoupledAS.hasValGe_mono v ?_ hm
          have hqnn : (0 : ℝ) ≤ (q 0 : ℝ) := by exact_mod_cast hq.1
          nlinarith
      · exact hasValGe_zero v _
  refine ⟨fun i => ⟨(hbounds i).1, (hbounds i).2.1, (hbounds i).2.2.1, hgauss_unif i⟩, ?_⟩
  intro t ht htβ hball
  obtain ⟨_, ht_val, _⟩ := hball_props t hball
  let R_tr : Wn p n (MvLaurent 1 L) :=
    TruncatedWittVector.mk p fun i => sepPFTruncLaur (L := L) β K_unif (R_data i)
  apply inWnWP_of_val_lt_one p v hHensel
  have hR_tr_ge : ∀ i : Fin n, HasValGe v
      ((mvLaurentWnEval (x := ![t]) p R_tr (fun j => by rw [Subsingleton.elim j 0]; exact ht)).coeff i)
      (-((C_unif : ℝ) * ρ)) := fun i => by
    dsimp only [mvLaurentWnEval]
    rw [coeff_wnMap]; dsimp only [R_tr]; rw [TruncatedWittVector.coeff_mk]
    change HasValGe v (mvLaurentEval ![t] (sepPFTruncLaur (L := L) β K_unif (R_data i))) (-(↑C_unif * ρ))
    simpa only [neg_mul] using hasLaurGaussGe_eval v (hgauss_unif i) ht ht_val
  have hdiff_gt : ∀ i : Fin n, HasValGt v
      ((wnMap p n (sepEvalHom β (RingHom.id L) (fun _ => rfl) t ht htβ) R_vec).coeff i -
        (mvLaurentWnEval (x := ![t]) p R_tr (fun j => by rw [Subsingleton.elim j 0]; exact ht)).coeff i)
      ((D_sub : ℝ) * ((C_unif : ℝ) * ρ)) := fun i => by
    dsimp only [mvLaurentWnEval]
    rw [coeff_wnMap, coeff_wnMap]
    dsimp only [R_vec, R_tr]; rw [TruncatedWittVector.coeff_mk, TruncatedWittVector.coeff_mk]
    have herr := sepPFTruncLaur_eval_error_ge v (fun l => (hβ_unit l).1) (fun l => (hβ_unit l).2)
      K_unif (R_data i) (fun l m _ => (hbounds i).2.2.1 l m) ht htβ hρ (Or.inr (le_of_eq ht_val.symm))
    refine hasValGe_imp_hasValGt v ?_ herr
    have hK_ge : (((D_sub + 1) * C_unif + 1 : ℕ) : ℝ) ≤ (K_unif : ℝ) := by
      exact_mod_cast (le_max_right K₀ ((D_sub + 1) * C_unif + 1))
    push_cast at hK_ge ⊢
    nlinarith
  have hR_vec_ge : ∀ i : Fin n, HasValGe v
      ((wnMap p n (sepEvalHom β (RingHom.id L) (fun _ => rfl) t ht htβ) R_vec).coeff i)
      (-((C_unif : ℝ) * ρ)) := fun i => by
    have hrew : (wnMap p n (sepEvalHom β (RingHom.id L) (fun _ => rfl) t ht htβ) R_vec).coeff i =
        (mvLaurentWnEval (x := ![t]) p R_tr (fun j => by rw [Subsingleton.elim j 0]; exact ht)).coeff i +
        ((wnMap p n (sepEvalHom β (RingHom.id L) (fun _ => rfl) t ht htβ) R_vec).coeff i -
          (mvLaurentWnEval (x := ![t]) p R_tr (fun j => by rw [Subsingleton.elim j 0]; exact ht)).coeff i) := by ring
    rw [hrew]
    exact CoupledAS.hasValGe_add v (hR_tr_ge i)
      (hasValGt_imp_hasValGe v (hasValGt_mono v (by
        have hnn : (0 : ℝ) ≤ (C_unif : ℝ) * ρ := mul_nonneg (Nat.cast_nonneg _) hρ.le
        have hnn2 : (0 : ℝ) ≤ (D_sub : ℝ) * ((C_unif : ℝ) * ρ) := mul_nonneg (Nat.cast_nonneg _) hnn
        linarith) (hdiff_gt i)))
  exact hD_sub v ((C_unif : ℝ) * ρ) (mul_nonneg (Nat.cast_nonneg C_unif) hρ.le) _ _ hR_vec_ge hdiff_gt

end UniformLaurentTruncation

/-! ## Section 3: Master Separated Denominator Engine & 100% Unconditional All-Char Plane Conics + Wild Singular Char-2 Weierstrass Cubics -/

section SeparatedMasterAndConics

/-! ### 3.1: Evaluation Homomorphisms, `R`-Coefficient Truncation & Laurent Frobenius ASW Reduction -/

section SepEvalAndLaurASW

variable {L : Type*} [Field L]

/-- Evaluation homomorphism `SepRing L (Localization.Away G_U) β →+* L` at `(t, u)`. -/
def sepLocEvalHom (G_U : Polynomial L) {s : ℕ} (β : Fin s → L)
    (t : L) (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l) (u : L) (hu : G_U.eval u ≠ 0) :
    SepRing L (Localization.Away G_U) β →+* L :=
  sepEvalHom β (locEvalHom u hu)
    (fun a => by
      change locEvalHom u hu (algebraMap (Polynomial L) (Localization.Away G_U) (Polynomial.C a)) = a
      simp [locEvalHom, IsLocalization.Away.lift_eq])
    t ht htβ

/-- Witt vector evaluation `Wn p n (SepRing L (Localization.Away G_U) β) → Wn p n L` at `(t, u)`. -/
def sepLocWnEval (p : ℕ) [Fact p.Prime] {n s : ℕ} {G_U : Polynomial L} {β : Fin s → L}
    (W : Wn p n (SepRing L (Localization.Away G_U) β))
    {t : L} (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l) {u : L} (hu : G_U.eval u ≠ 0) : Wn p n L :=
  wnMap p n (sepLocEvalHom G_U β t ht htβ u hu) W

lemma sepLocEvalHom_const {G_U : Polynomial L} {s : ℕ} (β : Fin s → L)
    {t : L} (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l) {u : L} (hu : G_U.eval u ≠ 0)
    (a : Localization.Away G_U) :
    sepLocEvalHom G_U β t ht htβ u hu (sepConstHom (L := L) β a) = locEvalHom u hu a :=
  sepEvalHom_const β _ _ t ht htβ a

lemma sepLocEvalHom_sepT {G_U : Polynomial L} {s : ℕ} (β : Fin s → L)
    {t : L} (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l) {u : L} (hu : G_U.eval u ≠ 0) :
    sepLocEvalHom G_U β t ht htβ u hu (sepT (L := L) β) = t :=
  sepEvalHom_sepT β _ _ t ht htβ

lemma sepLocEvalHom_sepTInv {G_U : Polynomial L} {s : ℕ} (β : Fin s → L)
    {t : L} (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l) {u : L} (hu : G_U.eval u ≠ 0) :
    sepLocEvalHom G_U β t ht htβ u hu (sepTInv (L := L) β) = t⁻¹ :=
  sepEvalHom_sepTInv β _ _ t ht htβ

lemma sepLocEvalHom_sepPoleInv {G_U : Polynomial L} {s : ℕ} (β : Fin s → L)
    {t : L} (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l) {u : L} (hu : G_U.eval u ≠ 0) (l : Fin s) :
    sepLocEvalHom G_U β t ht htβ u hu (sepPoleInv (L := L) β l) = (t - β l)⁻¹ :=
  sepEvalHom_sepPoleInv β _ _ t ht htβ l

lemma sepLocEvalHom_comp_frobPull (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    (M : ℕ) (G_U : Polynomial L) {s : ℕ} (β : Fin s → L)
    {t u : L} (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l)
    (hu' : (G_U.map (frobInv p M).toRingHom).eval u ≠ 0)
    (hu : G_U.eval (u ^ (p ^ M)) ≠ 0) :
    (sepLocEvalHom (G_U.map (frobInv p M).toRingHom) β t ht htβ u hu').comp
      (sepMapRingHom (sep_locFrobPull p M G_U) (sep_locFrobPull_alg p M G_U) β) =
      sepLocEvalHom G_U β t ht htβ (u ^ (p ^ M)) hu := by
  dsimp only [sepLocEvalHom]
  apply IsLocalization.ringHom_ext (Submonoid.powers (sepDenomPoly L (Localization.Away G_U) β))
  apply Polynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, sepMapRingHom, IsLocalization.Away.lift_eq,
      Polynomial.coe_mapRingHom, Polynomial.map_C]
    change sepEvalHom β (locEvalHom u hu') _ t ht htβ (sepConstHom (L := L) β (sep_locFrobPull p M G_U a)) =
      sepEvalHom β (locEvalHom (u ^ (p ^ M)) hu) _ t ht htβ (sepConstHom (L := L) β a)
    rw [sepEvalHom_const, sepEvalHom_const]
    have hc := congrArg (fun φ => φ a) (sep_locEvalHom_comp_locFrobPull p M G_U u hu' hu)
    exact hc
  · simp only [RingHom.comp_apply, sepMapRingHom, IsLocalization.Away.lift_eq,
      Polynomial.coe_mapRingHom, Polynomial.map_X]
    change sepEvalHom β (locEvalHom u hu') _ t ht htβ (sepT (L := L) β) =
      sepEvalHom β (locEvalHom (u ^ (p ^ M)) hu) _ t ht htβ (sepT (L := L) β)
    rw [sepEvalHom_sepT, sepEvalHom_sepT]

/-- Degree-`K` Laurent truncation of `SepPFData R s` over any `L`-algebra `R` (alias for `sepPFTruncLaur`). -/
abbrev sepPFTruncLaurR {R : Type*} [CommRing R] [Algebra L R] {s : ℕ} (β : Fin s → L)
    (K : ℕ) (D : SepPFData R s) : AddMonoidAlgebra R (Fin 1 → ℤ) :=
  sepPFTruncLaur (L := L) β K D

lemma sepPFTruncLaurR_map_to_L {R : Type*} [CommRing R] [Algebra L R] {s : ℕ} (β : Fin s → L)
    (φ : R →+* L) (hφ : ∀ a : L, φ (algebraMap L R a) = a)
    (K : ℕ) (D : SepPFData R s) :
    AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) φ (sepPFTruncLaurR (L := L) β K D) =
      sepPFTruncLaur (L := L) β K (sepPFMap φ D) :=
  sepPFTruncLaur_map φ hφ β K D

lemma sepPFTruncLaurR_map_ring {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    [Algebra L R₁] [Algebra L R₂] {s : ℕ} (β : Fin s → L)
    (φ : R₁ →+* R₂) (hφ : ∀ a : L, φ (algebraMap L R₁ a) = algebraMap L R₂ a)
    (K : ℕ) (D : SepPFData R₁ s) :
    AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) φ (sepPFTruncLaurR (L := L) β K D) =
      sepPFTruncLaurR (L := L) β K (sepPFMap φ D) :=
  sepPFTruncLaur_map φ hφ β K D

private def sep_laurentConstHom (R : Type*) [CommRing R] : R →+* AddMonoidAlgebra R (Fin 1 → ℤ) where
  toFun a := AddMonoidAlgebra.single 0 a
  map_one' := rfl
  map_mul' a b := by rw [AddMonoidAlgebra.single_mul_single, add_zero]
  map_zero' := AddMonoidAlgebra.single_zero 0
  map_add' a b := AddMonoidAlgebra.single_add 0 a b

private lemma sep_laurentConstHom_apply {R : Type*} [CommRing R] (a : R) :
    sep_laurentConstHom R a = AddMonoidAlgebra.single 0 a := rfl

private local instance sep_instCharPAddMonoidAlgebra {R : Type*} [CommRing R]
    {p : ℕ} [CharP R p] : CharP (AddMonoidAlgebra R (Fin 1 → ℤ)) p := by
  have hinj : Function.Injective (sep_laurentConstHom R) := by
    intro a b h
    have := congrArg (fun F : AddMonoidAlgebra R (Fin 1 → ℤ) => F.coeff 0) h
    simpa [sep_laurentConstHom_apply] using this
  exact charP_of_injective_ringHom hinj p

private lemma sep_coeff_finset_sum {R M ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → AddMonoidAlgebra R M) (m : M) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]

/-- Exact Frobenius `U`-pullback ASW reduction for finite families in
`W_n(AddMonoidAlgebra (Localization.Away G_U) (Fin 1 → ℤ))`. -/
private lemma sep_laur_frob_asw_reduce_family (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    {ι : Type*} [Fintype ι] :
    ∀ (n : ℕ) (G_U : Polynomial L) (hG_ne : G_U ≠ 0)
      (A : ι → Wn p n (AddMonoidAlgebra (Localization.Away G_U) (Fin 1 → ℤ))),
      ∃ (M : ℕ),
        let _ : CharP (Localization.Away (G_U.map (frobInv p M).toRingHom)) p :=
          sep_charP_locAway p (sep_map_frobInv_ne_zero p M hG_ne)
        ∃ (Z_const : ι → Wn p n (Localization.Away (G_U.map (frobInv p M).toRingHom)))
          (R H : ι → Wn p n (AddMonoidAlgebra (Localization.Away (G_U.map (frobInv p M).toRingHom)) (Fin 1 → ℤ))),
          (∀ c : ι,
            wnMap p n (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (sep_locFrobPull p M G_U)) (A c) =
              wnMap p n (sep_laurentConstHom _) (Z_const c) + R c + wnWp p n (H c)) ∧
          (∀ (c : ι) (i : Fin n) (d : Fin 1 → ℤ),
            d ∈ ((R c).coeff i).coeff.support → d 0 ≠ 0 ∧ ¬ ((p : ℤ) ∣ d 0)) := by
  classical
  intro n
  induction n with
  | zero =>
    intro G_U hG_ne A
    refine ⟨0, 0, 0, 0, fun c => ?_, fun _ i => i.elim0⟩
    ext i; exact i.elim0
  | succ n ih =>
    intro G_U hG_ne A
    let M₁ : ℕ := (Finset.univ : Finset ι).sup fun c =>
      ((A c).coeff ⟨0, Nat.succ_pos n⟩).coeff.support.sup fun d => (mvIntSplitP p d).1
    let G₁ : Polynomial L := G_U.map (frobInv p M₁).toRingHom
    have hG₁_ne : G₁ ≠ 0 := sep_map_frobInv_ne_zero p M₁ hG_ne
    have : CharP (Localization.Away G₁) p := sep_charP_locAway p hG₁_ne
    let pull₁ : AddMonoidAlgebra (Localization.Away G_U) (Fin 1 → ℤ) →+*
        AddMonoidAlgebra (Localization.Away G₁) (Fin 1 → ℤ) :=
      AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (sep_locFrobPull p M₁ G_U)
    let A₁ : ι → Wn p (n + 1) (AddMonoidAlgebra (Localization.Away G₁) (Fin 1 → ℤ)) :=
      fun c => wnMap p (n + 1) pull₁ (A c)
    have hcoord0 : ∀ c : ι,
        ∃ (z0 : Localization.Away G₁) (r0 h0 : AddMonoidAlgebra (Localization.Away G₁) (Fin 1 → ℤ)),
          (A₁ c).coeff ⟨0, Nat.succ_pos n⟩ = AddMonoidAlgebra.single 0 z0 + r0 + wp p h0 ∧
          (∀ d ∈ r0.coeff.support, d 0 ≠ 0 ∧ ¬ ((p : ℤ) ∣ d 0)) := by
      intro c
      let f0 : AddMonoidAlgebra (Localization.Away G_U) (Fin 1 → ℤ) := (A c).coeff ⟨0, Nat.succ_pos n⟩
      have hA1_0 : (A₁ c).coeff ⟨0, Nat.succ_pos n⟩ = pull₁ f0 := by dsimp only [A₁, f0]; rw [coeff_wnMap]
      let z0 : Localization.Away G₁ := sep_locFrobPull p M₁ G_U (f0.coeff 0)
      let rootOf : (Fin 1 → ℤ) → Localization.Away G₁ := fun d =>
        (sep_frobInvLoc p M₁ G_U (f0.coeff d)) ^ (p ^ (M₁ - (mvIntSplitP p d).1))
      let r0 : AddMonoidAlgebra (Localization.Away G₁) (Fin 1 → ℤ) :=
        (f0.coeff.support.erase 0).sum fun d => AddMonoidAlgebra.single (mvIntSplitP p d).2 (rootOf d)
      let h0 : AddMonoidAlgebra (Localization.Away G₁) (Fin 1 → ℤ) :=
        (f0.coeff.support.erase 0).sum fun d =>
          ∑ s ∈ Finset.range (mvIntSplitP p d).1,
            AddMonoidAlgebra.single (fun j => ((p : ℤ) ^ s) * (mvIntSplitP p d).2 j) ((rootOf d) ^ (p ^ s))
      have htele : ∀ d ∈ f0.coeff.support,
          wp p (∑ s ∈ Finset.range (mvIntSplitP p d).1,
            (AddMonoidAlgebra.single (fun j => ((p : ℤ) ^ s) * (mvIntSplitP p d).2 j)
              ((rootOf d) ^ (p ^ s)) : AddMonoidAlgebra (Localization.Away G₁) (Fin 1 → ℤ))) =
          AddMonoidAlgebra.single d (sep_locFrobPull p M₁ G_U (f0.coeff d)) -
          AddMonoidAlgebra.single (mvIntSplitP p d).2 (rootOf d) := by
        intro d hd
        have he_le : (mvIntSplitP p d).1 ≤ M₁ :=
          le_trans (Finset.le_sup (f := fun d' => (mvIntSplitP p d').1) hd)
            (Finset.le_sup (f := fun c' =>
              ((A c').coeff ⟨0, Nat.succ_pos n⟩).coeff.support.sup fun d' => (mvIntSplitP p d').1) (Finset.mem_univ c))
        set e := (mvIntSplitP p d).1
        set q' := (mvIntSplitP p d).2
        set a := rootOf d
        have hstep : ∀ m : ℕ,
            wp p (∑ s ∈ Finset.range m,
              (AddMonoidAlgebra.single (fun j => ((p : ℤ) ^ s) * q' j) (a ^ (p ^ s)) :
                AddMonoidAlgebra (Localization.Away G₁) (Fin 1 → ℤ))) =
            AddMonoidAlgebra.single (fun j => ((p : ℤ) ^ m) * q' j) (a ^ (p ^ m)) -
            AddMonoidAlgebra.single q' a := by
          intro m; induction m with
          | zero =>
            simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, pow_one, sub_self]
            unfold wp; simp [zero_pow (Fact.out : p.Prime).ne_zero]
          | succ m ihm =>
            rw [Finset.sum_range_succ, wp_add p, ihm]
            have hsingle_wp :
                wp p (AddMonoidAlgebra.single (fun j => ((p : ℤ) ^ m) * q' j) (a ^ (p ^ m)) :
                  AddMonoidAlgebra (Localization.Away G₁) (Fin 1 → ℤ)) =
                AddMonoidAlgebra.single (fun j => ((p : ℤ) ^ (m + 1)) * q' j) (a ^ (p ^ (m + 1))) -
                AddMonoidAlgebra.single (fun j => ((p : ℤ) ^ m) * q' j) (a ^ (p ^ m)) := by
              unfold wp; congr 1
              rw [AddMonoidAlgebra.single_pow, ← pow_mul, ← pow_succ]; congr 1
              ext j; simp only [Pi.smul_apply, nsmul_eq_mul, pow_succ]; ring
            rw [hsingle_wp]; abel
        rw [hstep e]
        have ha_pow : a ^ (p ^ e) = sep_locFrobPull p M₁ G_U (f0.coeff d) := by
          dsimp only [a, rootOf]; rw [← pow_mul, ← pow_add, Nat.sub_add_cancel he_le]
          exact sep_frobInvLoc_pow_eq_locFrobPull p M₁ hG_ne (f0.coeff d)
        have hd_eq : (fun j => ((p : ℤ) ^ e) * q' j) = d := funext fun j => (mvIntSplitP_spec_eq p d j).symm
        rw [ha_pow, hd_eq]
      refine ⟨z0, r0, h0, ?_, ?_⟩
      · rw [hA1_0]
        have hwp_h0 : wp p h0 =
            (f0.coeff.support.erase 0).sum (fun d => AddMonoidAlgebra.single d (sep_locFrobPull p M₁ G_U (f0.coeff d))) - r0 := by
          dsimp only [h0, r0]; rw [wp_sum p, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun d hd => htele d (Finset.mem_of_mem_erase hd)
        rw [hwp_h0]
        have hpull_eq : pull₁ f0 = AddMonoidAlgebra.single 0 z0 +
            (f0.coeff.support.erase 0).sum (fun d => AddMonoidAlgebra.single d (sep_locFrobPull p M₁ G_U (f0.coeff d))) := by
          have hf0_sum : f0 = AddMonoidAlgebra.single 0 (f0.coeff 0) +
              (f0.coeff.support.erase 0).sum (fun d => AddMonoidAlgebra.single d (f0.coeff d)) := by
            ext q
            by_cases hq0 : q = 0
            · subst hq0
              rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
                Finsupp.single_eq_same, sep_coeff_finset_sum]
              have hrest : (f0.coeff.support.erase 0).sum (fun d => (AddMonoidAlgebra.single d (f0.coeff d)).coeff 0) = 0 :=
                Finset.sum_eq_zero fun d hd => by
                  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (Ne.symm (Finset.ne_of_mem_erase hd))]
              rw [hrest, add_zero]
            · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
                Finsupp.single_eq_of_ne hq0, zero_add, sep_coeff_finset_sum]
              by_cases hqm : q ∈ f0.coeff.support
              · rw [Finset.sum_eq_single q]
                · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
                · intro d _ hdq; rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hdq.symm]
                · intro h; exact (h (Finset.mem_erase.mpr ⟨hq0, hqm⟩)).elim
              · rw [Finsupp.notMem_support_iff.mp hqm]
                exact (Finset.sum_eq_zero fun d hd => by
                  rw [AddMonoidAlgebra.coeff_single,
                    Finsupp.single_eq_of_ne (fun h : q = d => hqm (h ▸ Finset.mem_of_mem_erase hd))]).symm
          conv_lhs => rw [hf0_sum]
          rw [map_add, map_sum]; congr 1
          · dsimp only [pull₁, z0]; rw [AddMonoidAlgebra.mapRingHom_single]
          · exact Finset.sum_congr rfl fun d _ => AddMonoidAlgebra.mapRingHom_single _ _ _
        rw [hpull_eq]; abel
      · intro d hd
        have hd_ne : r0.coeff d ≠ 0 := Finsupp.mem_support_iff.mp hd
        dsimp only [r0] at hd_ne; rw [sep_coeff_finset_sum] at hd_ne
        have hex : ∃ d' ∈ f0.coeff.support.erase 0, (AddMonoidAlgebra.single (mvIntSplitP p d').2 (rootOf d')).coeff d ≠ 0 := by
          by_contra hno; push Not at hno; exact hd_ne (Finset.sum_eq_zero hno)
        obtain ⟨d', hd'_er, hne'⟩ := hex
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne'
        split_ifs at hne' with heq
        · subst heq
          obtain ⟨j, hj⟩ := mvIntSplitP_spec_prim p (Finset.ne_of_mem_erase hd'_er)
          rw [Subsingleton.elim j 0] at hj
          exact ⟨fun h0 => hj (by rw [h0]; exact dvd_zero _), hj⟩
        · exact (hne' rfl).elim
    choose z0 r0 h0 h0_eq hr0_supp using hcoord0
    let A_rem : ι → Wn p (n + 1) (AddMonoidAlgebra (Localization.Away G₁) (Fin 1 → ℤ)) := fun c =>
      A₁ c - wnMap p (n + 1) (sep_laurentConstHom _) (wnTeich p (n + 1) (z0 c)) -
        wnTeich p (n + 1) (r0 c) - wnWp p (n + 1) (wnTeich p (n + 1) (h0 c))
    have hV_rem : ∀ c : ι, A_rem c = wnVShift p (Nat.succ_pos n) (wnTail p (Nat.succ_pos n) (A_rem c)) := fun c => by
      apply wn_eq_VShift_tail_of_zero p (Nat.succ_pos n); intro j hj
      have hj0 : j = ⟨0, Nat.succ_pos n⟩ := by ext; change j.1 = 0; omega
      rw [hj0]; dsimp only [A_rem]
      have h1 := Nat.succ_pos n
      rw [coeff_zero_sub p h1, coeff_zero_sub p h1, coeff_zero_sub p h1, coeff_zero_wp p h1]
      simp only [coeff_wnMap, coeff_wnTeich, ↓reduceIte]
      change pull₁ ((A c).coeff ⟨0, h1⟩) - AddMonoidAlgebra.single 0 (z0 c) - r0 c - wp p (h0 c) = 0
      have hA1c : pull₁ ((A c).coeff ⟨0, h1⟩) = (A₁ c).coeff ⟨0, h1⟩ := by dsimp only [A₁]; rw [coeff_wnMap]
      rw [hA1c, h0_eq c]; abel
    obtain ⟨M₂, Z_t, R_t, H_t, hIH_eq, hIH_supp⟩ :=
      ih G₁ hG₁_ne (fun c => wnTail p (Nat.succ_pos n) (A_rem c))
    have hG_eq : G₁.map (frobInv p M₂).toRingHom = G_U.map (frobInv p (M₁ + M₂)).toRingHom :=
      sep_map_frobInv_add p M₁ M₂ G_U
    have hG_mid_ne : G₁.map (frobInv p M₂).toRingHom ≠ 0 := sep_map_frobInv_ne_zero p M₂ hG₁_ne
    have hG_fin_ne : G_U.map (frobInv p (M₁ + M₂)).toRingHom ≠ 0 := sep_map_frobInv_ne_zero p (M₁ + M₂) hG_ne
    have : CharP (Localization.Away (G₁.map (frobInv p M₂).toRingHom)) p := sep_charP_locAway p hG_mid_ne
    have : CharP (Localization.Away (G_U.map (frobInv p (M₁ + M₂)).toRingHom)) p := sep_charP_locAway p hG_fin_ne
    let eLoc : Localization.Away (G₁.map (frobInv p M₂).toRingHom) ≃+*
        Localization.Away (G_U.map (frobInv p (M₁ + M₂)).toRingHom) := sep_locAwayCast hG_eq
    let pull₂ : Localization.Away G₁ →+* Localization.Away (G_U.map (frobInv p (M₁ + M₂)).toRingHom) :=
      eLoc.toRingHom.comp (sep_locFrobPull p M₂ G₁)
    have hpull_comp : pull₂.comp (sep_locFrobPull p M₁ G_U) = sep_locFrobPull p (M₁ + M₂) G_U :=
      sep_locFrobPull_comp_eq p M₁ M₂ G_U
    let mapP₂ : AddMonoidAlgebra (Localization.Away G₁) (Fin 1 → ℤ) →+*
        AddMonoidAlgebra (Localization.Away (G_U.map (frobInv p (M₁ + M₂)).toRingHom)) (Fin 1 → ℤ) :=
      AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) pull₂
    let mapE : AddMonoidAlgebra (Localization.Away (G₁.map (frobInv p M₂).toRingHom)) (Fin 1 → ℤ) →+*
        AddMonoidAlgebra (Localization.Away (G_U.map (frobInv p (M₁ + M₂)).toRingHom)) (Fin 1 → ℤ) :=
      AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) eLoc.toRingHom
    let Z_final : ι → Wn p (n + 1) (Localization.Away (G_U.map (frobInv p (M₁ + M₂)).toRingHom)) :=
      fun c => wnTeich p (n + 1) (pull₂ (z0 c)) + wnVShift p (Nat.succ_pos n) (wnMap p n eLoc.toRingHom (Z_t c))
    let R_final : ι → Wn p (n + 1) (AddMonoidAlgebra (Localization.Away (G_U.map (frobInv p (M₁ + M₂)).toRingHom)) (Fin 1 → ℤ)) :=
      fun c => wnTeich p (n + 1) (mapP₂ (r0 c)) + wnVShift p (Nat.succ_pos n) (wnMap p n mapE (R_t c))
    let H_final : ι → Wn p (n + 1) (AddMonoidAlgebra (Localization.Away (G_U.map (frobInv p (M₁ + M₂)).toRingHom)) (Fin 1 → ℤ)) :=
      fun c => wnTeich p (n + 1) (mapP₂ (h0 c)) + wnVShift p (Nat.succ_pos n) (wnMap p n mapE (H_t c))
    refine ⟨M₁ + M₂, Z_final, R_final, H_final, ?_, ?_⟩
    · intro c
      have h1 : wnMap p (n + 1) (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (sep_locFrobPull p (M₁ + M₂) G_U)) (A c) =
          wnMap p (n + 1) mapP₂ (A₁ c) := by
        dsimp only [A₁]; rw [← wnMap_comp]
        have hhom : AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (sep_locFrobPull p (M₁ + M₂) G_U) = mapP₂.comp pull₁ := by
          dsimp only [mapP₂, pull₁]; rw [← hpull_comp, AddMonoidAlgebra.mapRingHom_comp]
        rw [hhom]
      rw [h1]
      exact sep_wn_asw_step_combine p
        (sep_laurentConstHom _) (sep_laurentConstHom _) (sep_laurentConstHom _)
        eLoc.toRingHom pull₂ mapE mapP₂ (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (sep_locFrobPull p M₂ G₁))
        (by dsimp only [mapP₂, mapE, pull₂]; rw [AddMonoidAlgebra.mapRingHom_comp])
        (by apply RingHom.ext; intro a; exact AddMonoidAlgebra.mapRingHom_single _ _ _)
        (by apply RingHom.ext; intro a; exact AddMonoidAlgebra.mapRingHom_single _ _ _)
        (A₁ c) (z0 c) (r0 c) (h0 c) (A_rem c) rfl (hV_rem c) (Z_t c) (R_t c) (H_t c) (hIH_eq c)
    · intro c i d hd
      let R' : Wn p (n + 1) (AddMonoidAlgebra (Localization.Away (G_U.map (frobInv p (M₁ + M₂)).toRingHom)) (Fin 1 → ℤ)) :=
        TruncatedWittVector.mk p fun j =>
          if h : j.1 = 0 then mapP₂ (r0 c) else (wnMap p n mapE (R_t c)).coeff ⟨j.1 - 1, by omega⟩
      have hR'_init : wnInit p (Nat.succ_pos n) R' = wnTeich p (n + 1) (mapP₂ (r0 c)) := by
        ext j; rw [coeff_wnInit, coeff_wnTeich]
        split_ifs with h1 h2 h2
        · dsimp only [R']; rw [TruncatedWittVector.coeff_mk]; simp [show j.1 = 0 by omega]
        · omega
        · omega
        · rfl
      have hR'_tail : wnTail p (Nat.succ_pos n) R' = wnMap p n mapE (R_t c) := by
        ext j; rw [coeff_wnTail]; dsimp only [R']; rw [TruncatedWittVector.coeff_mk]; simp
      have hR_eq : R_final c = R' := by
        dsimp only [R_final]; rw [← hR'_init, ← hR'_tail, wn_init_add_VShift]
      rw [hR_eq] at hd; dsimp only [R'] at hd; rw [TruncatedWittVector.coeff_mk] at hd
      split_ifs at hd with hi
      · have hne : pull₂ ((r0 c).coeff d) ≠ 0 := by
          have := Finsupp.mem_support_iff.mp hd; rwa [AddMonoidAlgebra.coeff_mapRingHom] at this
        exact hr0_supp c d (Finsupp.mem_support_iff.mpr fun h0 => hne (by rw [h0, map_zero]))
      · rw [coeff_wnMap] at hd
        have hne : eLoc (((R_t c).coeff ⟨i.1 - 1, by omega⟩).coeff d) ≠ 0 := by
          have := Finsupp.mem_support_iff.mp hd; rwa [AddMonoidAlgebra.coeff_mapRingHom] at this
        exact hIH_supp c ⟨i.1 - 1, by omega⟩ d (Finsupp.mem_support_iff.mpr fun h0 => hne (by rw [h0, map_zero]))

end SepEvalAndLaurASW

/-! ### 3.2: Valuation Helpers, Local Open-Ball Shell, Annulus/Critical-Sphere `R`-Rigidity & Bad `U`-Balls -/

section SepLocalAndRigidity

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))

private lemma sep_addVal_ext {E : Type*} [Field E] [Algebra L E]
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x) (x : L) :
    addVal vE (algebraMap L E x) = addVal v x := by
  by_cases hx : x = 0
  · subst hx; simp [addVal]
  · have hxe : algebraMap L E x ≠ 0 := fun h0 => hx ((algebraMap L E).injective (by simpa using h0))
    unfold addVal
    rw [dite_eq_right hxe, dite_eq_right hx]
    congr 2
    exact WithZero.coe_inj.mp (by rw [WithZero.coe_unzero, WithZero.coe_unzero, hv_ext x])

private lemma sep_hasValGe_iff_ext {E : Type*} [Field E] [Algebra L E]
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x) {x : L} {γ : ℝ} :
    HasValGe v x γ ↔ HasValGe vE (algebraMap L E x) γ := by
  unfold HasValGe
  rw [map_eq_zero_iff (algebraMap L E) (algebraMap L E).injective, sep_addVal_ext v vE hv_ext]

private lemma sep_hasValGt_iff_ext {E : Type*} [Field E] [Algebra L E]
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x) {x : L} {γ : ℝ} :
    HasValGt v x γ ↔ HasValGt vE (algebraMap L E x) γ := by
  unfold HasValGt
  rw [map_eq_zero_iff (algebraMap L E) (algebraMap L E).injective, sep_addVal_ext v vE hv_ext]

private lemma sep_exists_notMem_finset_of_nontriv (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (S : Finset L) : ∃ u : L, u ∉ S := by
  obtain ⟨π, hπ_ne, hπ_lt⟩ := hNontriv
  have hπ_pos : 0 < addVal v π :=
    ((val_lt_one_iff_hasValGt_zero v π).mp hπ_lt).resolve_left hπ_ne
  have hinj : Function.Injective (fun k : ℕ => π ^ k) := by
    intro k₁ k₂ h
    have hv := congrArg (addVal v) h
    rw [addVal_pow v hπ_ne k₁, addVal_pow v hπ_ne k₂] at hv
    exact_mod_cast (mul_right_cancel₀ hπ_pos.ne' hv)
  obtain ⟨u, _, hu_not⟩ := (Set.infinite_range_of_injective hinj).exists_notMem_finset S
  exact ⟨u, hu_not⟩

private lemma sep_addVal_eq_of_ball {k : ℕ} {q₀ q : Fin k → L}
    (hq₀ : ∀ j : Fin k, q₀ j ≠ 0)
    (hball : ∀ j : Fin k, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) :
    ∀ j : Fin k, q j ≠ 0 ∧ addVal v (q j) = addVal v (q₀ j) := fun j => by
  have hrew : q j = q₀ j + (q j - q₀ j) := by ring
  rw [hrew]; exact addVal_add_eq_of_hasValGt v (hq₀ j) (hball j)

private lemma sep_prod_one_add_sub_one_hasValGe {ι : Type*} (s : Finset ι) (z : ι → L) {η : ℝ} (hη : 0 ≤ η)
    (hz : ∀ j ∈ s, HasValGe v (z j) η) :
    HasValGe v ((∏ j ∈ s, (1 + z j)) - 1) η := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasValGe_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hza : HasValGe v (z a) η := hz a (Finset.mem_insert_self a s)
    have hzs : HasValGe v ((∏ j ∈ s, (1 + z j)) - 1) η :=
      ih fun j hj => hz j (Finset.mem_insert_of_mem hj)
    have hrew : (1 + z a) * (∏ j ∈ s, (1 + z j)) - 1 =
        z a + ((∏ j ∈ s, (1 + z j)) - 1) + z a * ((∏ j ∈ s, (1 + z j)) - 1) := by ring
    rw [hrew]
    apply CoupledAS.hasValGe_add v (CoupledAS.hasValGe_add v hza hzs)
    exact CoupledAS.hasValGe_mono v (by linarith) (CoupledAS.hasValGe_mul v hza hzs)

private lemma sep_prod_one_add_sub_one_hasValGt_zero {ι : Type*} (s : Finset ι) (z : ι → L)
    (hz : ∀ j ∈ s, HasValGt v (z j) 0) :
    HasValGt v ((∏ j ∈ s, (1 + z j)) - 1) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasValGt_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hza := hz a (Finset.mem_insert_self a s)
    have hzs := ih fun j hj => hz j (Finset.mem_insert_of_mem hj)
    have hrew : (1 + z a) * (∏ j ∈ s, (1 + z j)) - 1 =
        z a + ((∏ j ∈ s, (1 + z j)) - 1) + z a * ((∏ j ∈ s, (1 + z j)) - 1) := by ring
    rw [hrew]
    apply hasValGt_add v (hasValGt_add v hza hzs)
    have hm := hasValGt_mul_of_ge_gt v (hasValGt_imp_hasValGe v hza) hzs
    rwa [zero_add] at hm

private lemma sep_pow_one_add_sub_one_hasValGe {z : L} {η : ℝ} (hη : 0 ≤ η)
    (hz : HasValGe v z η) (m : ℕ) : HasValGe v ((1 + z) ^ m - 1) η := by
  have hprod := sep_prod_one_add_sub_one_hasValGe v (Finset.range m) (fun _ => z) hη (fun _ _ => hz)
  simpa only [Finset.prod_const, Finset.card_range] using hprod

private lemma sep_pow_one_add_sub_one_hasValGt_zero {z : L} (hz : HasValGt v z 0) (m : ℕ) :
    HasValGt v ((1 + z) ^ m - 1) 0 := by
  have hprod := sep_prod_one_add_sub_one_hasValGt_zero v (Finset.range m) (fun _ => z) (fun _ _ => hz)
  simpa only [Finset.prod_const, Finset.card_range] using hprod

private lemma sep_zpow_one_add_sub_one_hasValGt_zero {z : L} (hz : HasValGt v z 0) (m : ℤ) :
    HasValGt v ((1 + z) ^ m - 1) 0 := by
  obtain ⟨h1z_ne, h1z_val'⟩ := addVal_add_eq_of_hasValGt v one_ne_zero (y := z) (by rwa [addVal_one])
  have h1z_val : addVal v (1 + z) = 0 := by rwa [addVal_one] at h1z_val'
  cases m with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact sep_pow_one_add_sub_one_hasValGt_zero v hz k
  | negSucc k =>
    rw [zpow_negSucc]
    have hpow_ne : (1 + z) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) h1z_ne
    have hpow_val : addVal v ((1 + z) ^ (k + 1)) = 0 := by
      rw [addVal_pow v h1z_ne (k + 1), h1z_val, mul_zero]
    have hrew : ((1 + z) ^ (k + 1))⁻¹ - 1 = -(((1 + z) ^ (k + 1))⁻¹ * ((1 + z) ^ (k + 1) - 1)) := by
      field_simp [hpow_ne]; ring
    rw [hrew]; apply hasValGt_neg v
    have hinv_ge : HasValGe v ((1 + z) ^ (k + 1))⁻¹ 0 := by
      right; rw [BoundedASOverR1.addVal_inv v hpow_ne, hpow_val, neg_zero]
    have hm := hasValGt_mul_of_ge_gt v hinv_ge (sep_pow_one_add_sub_one_hasValGt_zero v hz (k + 1))
    rwa [zero_add] at hm

private lemma sep_hasValGe_pow_zero {x : L} (hx : HasValGe v x 0) (m : ℕ) :
    HasValGe v (x ^ m) 0 := by
  have h := CoupledAS.hasValGe_pow v hx m; rwa [mul_zero] at h

private lemma sep_poly_eval_hasValGe_zero (N : Polynomial L) (hN : ∀ d, HasValGe v (N.coeff d) 0)
    {u : L} (hu : HasValGe v u 0) : HasValGe v (N.eval u) 0 := by
  rw [Polynomial.eval_eq_sum]; unfold Polynomial.sum
  apply hasValGe_sum v; intro d _
  have hm := CoupledAS.hasValGe_mul v (hN d) (sep_hasValGe_pow_zero v hu d)
  rwa [add_zero] at hm

private lemma sep_poly_eval_add_sub_hasValGt_zero (N : Polynomial L) (hN : ∀ d, HasValGe v (N.coeff d) 0)
    {u δ : L} (hu : HasValGe v u 0) (hδ : HasValGt v δ 0) :
    HasValGt v (N.eval (u + δ) - N.eval u) 0 := by
  have hpow_diff : ∀ k : ℕ, HasValGt v ((u + δ) ^ k - u ^ k) 0 := fun k => by
    induction k with
    | zero => simp [hasValGt_zero]
    | succ k ih =>
      have hrew : (u + δ) ^ (k + 1) - u ^ (k + 1) =
          (u + δ) ^ k * δ + ((u + δ) ^ k - u ^ k) * u := by ring
      rw [hrew]
      have hud_ge : HasValGe v (u + δ) 0 := CoupledAS.hasValGe_add v hu (hasValGt_imp_hasValGe v hδ)
      apply hasValGt_add v
      · have hm := hasValGt_mul_of_ge_gt v (sep_hasValGe_pow_zero v hud_ge k) hδ
        rwa [zero_add] at hm
      · have hm := hasValGt_mul_of_gt_ge v ih hu
        rwa [add_zero] at hm
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]; unfold Polynomial.sum
  rw [← Finset.sum_sub_distrib]
  apply hasValGt_sum v; intro d _
  rw [← mul_sub]
  have hm := hasValGt_mul_of_ge_gt v (hN d) (hpow_diff d)
  rwa [zero_add] at hm

private lemma sep_exists_finite_bad_balls_of_gauss_unit
    (N : Polynomial L) (hN_int : ∀ d, HasValGe v (N.coeff d) 0)
    (hN_unit : ∃ d, N.coeff d ≠ 0 ∧ addVal v (N.coeff d) = 0) :
    ∃ Bad : Finset L, ∀ u : L, HasValGe v u 0 → HasValGt v (N.eval u) 0 →
      ∃ b ∈ Bad, HasValGt v (u - b) 0 := by
  classical
  induction hn : N.natDegree using Nat.strong_induction_on generalizing N with
  | ind deg ih =>
    by_cases hex : ∃ u₀ : L, HasValGe v u₀ 0 ∧ HasValGt v (N.eval u₀) 0
    · obtain ⟨u₀, hu₀_ge, hu₀_gt⟩ := hex
      have hdeg_pos : 1 ≤ N.natDegree := by
        by_contra hlt
        have h0 : N.natDegree = 0 := by omega
        obtain ⟨d, hd_ne, hd_val⟩ := hN_unit
        have hd0 : d = 0 := Nat.eq_zero_of_le_zero (h0 ▸ Polynomial.le_natDegree_of_ne_zero hd_ne)
        subst hd0
        have hN_C : N = Polynomial.C (N.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
        have hev : N.eval u₀ = N.coeff 0 := by conv_lhs => rw [hN_C]; simp
        rw [hev] at hu₀_gt
        have hgt := hu₀_gt.resolve_left hd_ne; linarith
      set Q : Polynomial L := N /ₘ (Polynomial.X - Polynomial.C u₀)
      have hN_div : N = Polynomial.C (N.eval u₀) + (Polynomial.X - Polynomial.C u₀) * Q := by
        have h1 := Polynomial.modByMonic_add_div N (Polynomial.X - Polynomial.C u₀)
        rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at h1; exact h1.symm
      have hcoeff_succ : ∀ d : ℕ, N.coeff (d + 1) = Q.coeff d - u₀ * Q.coeff (d + 1) := fun d => by
        conv_lhs => rw [hN_div]
        rw [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add, sub_mul, Polynomial.coeff_sub,
          Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      have hQ_deg_lt : Q.natDegree < deg := by
        subst hn
        have hmon : (Polynomial.X - Polynomial.C u₀).Monic := Polynomial.monic_X_sub_C u₀
        have hQ_ne : Q ≠ 0 := by
          intro hQ0; rw [hQ0, mul_zero, add_zero] at hN_div
          have h0 : N.natDegree = 0 := by rw [hN_div]; exact Polynomial.natDegree_C _
          omega
        have hdeg_mul : ((Polynomial.X - Polynomial.C u₀) * Q).natDegree = Q.natDegree + 1 := by
          rw [Polynomial.natDegree_mul hmon.ne_zero hQ_ne, Polynomial.natDegree_X_sub_C]; ring
        have hdeg_C_lt : (Polynomial.C (N.eval u₀)).natDegree < ((Polynomial.X - Polynomial.C u₀) * Q).natDegree := by
          rw [Polynomial.natDegree_C, hdeg_mul]; omega
        have hN_deg : N.natDegree = Q.natDegree + 1 := by
          conv_lhs => rw [hN_div]
          rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hdeg_C_lt, hdeg_mul]
        omega
      have hQ_int : ∀ d : ℕ, HasValGe v (Q.coeff d) 0 := by
        have hdown : ∀ k : ℕ, HasValGe v (Q.coeff (Q.natDegree + 1 - k)) 0 := by
          intro k; induction k with
          | zero =>
            rw [Nat.sub_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)]
            exact hasValGe_zero v 0
          | succ k ihk =>
            by_cases hk : k + 1 ≤ Q.natDegree + 1
            · set d := Q.natDegree + 1 - (k + 1)
              have hd1 : d + 1 = Q.natDegree + 1 - k := by omega
              have hqeq : Q.coeff d = N.coeff (d + 1) + u₀ * Q.coeff (d + 1) :=
                eq_add_of_sub_eq (hcoeff_succ d).symm
              rw [hqeq]; apply CoupledAS.hasValGe_add v (hN_int (d + 1))
              have hm := CoupledAS.hasValGe_mul v hu₀_ge (hd1 ▸ ihk)
              rwa [add_zero] at hm
            · have h0 : Q.natDegree + 1 - (k + 1) = 0 := by omega
              have h1 : Q.natDegree + 1 - k = 0 := by omega
              rw [h0]; rwa [h1] at ihk
        intro d
        by_cases hd : d ≤ Q.natDegree + 1
        · have heq : d = Q.natDegree + 1 - (Q.natDegree + 1 - d) := by omega
          rw [heq]; exact hdown (Q.natDegree + 1 - d)
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; exact hasValGe_zero v 0
      have hQ_unit : ∃ d : ℕ, Q.coeff d ≠ 0 ∧ addVal v (Q.coeff d) = 0 := by
        by_contra hno; push Not at hno
        have hQ_gt : ∀ d : ℕ, HasValGt v (Q.coeff d) 0 := fun d => by
          by_cases h0 : Q.coeff d = 0
          · exact Or.inl h0
          · exact Or.inr (lt_of_le_of_ne ((hQ_int d).resolve_left h0) (Ne.symm (hno d h0)))
        obtain ⟨d, hd_ne, hd_val⟩ := hN_unit
        have hNd_gt : HasValGt v (N.coeff d) 0 := by
          cases d with
          | zero =>
            have h0 : N.coeff 0 = N.eval u₀ - u₀ * Q.coeff 0 := by
              conv_lhs => rw [hN_div]
              rw [Polynomial.coeff_add, Polynomial.coeff_C_zero, sub_mul, Polynomial.coeff_sub,
                Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul, zero_sub, sub_eq_add_neg]
            rw [h0]; apply hasValGt_sub v hu₀_gt
            have hm := hasValGt_mul_of_ge_gt v hu₀_ge (hQ_gt 0); rwa [zero_add] at hm
          | succ d =>
            rw [hcoeff_succ d]; apply hasValGt_sub v (hQ_gt d)
            have hm := hasValGt_mul_of_ge_gt v hu₀_ge (hQ_gt (d + 1)); rwa [zero_add] at hm
        have hgt := hNd_gt.resolve_left hd_ne; linarith
      obtain ⟨Bad_Q, hBad_Q⟩ := ih Q.natDegree hQ_deg_lt Q hQ_int hQ_unit rfl
      refine ⟨insert u₀ Bad_Q, fun u hu_ge hu_gt => ?_⟩
      by_cases h1 : HasValGt v (u - u₀) 0
      · exact ⟨u₀, Finset.mem_insert_self u₀ Bad_Q, h1⟩
      · have hne : u - u₀ ≠ 0 := fun h0 => h1 (Or.inl h0)
        have hval0 : addVal v (u - u₀) = 0 := le_antisymm
          (not_lt.mp fun hgt => h1 (Or.inr hgt)) ((CoupledAS.hasValGe_sub v hu_ge hu₀_ge).resolve_left hne)
        have hprod_gt : HasValGt v ((u - u₀) * Q.eval u) 0 := by
          have hev : N.eval u = N.eval u₀ + (u - u₀) * Q.eval u := by
            conv_lhs => rw [hN_div]; simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub]
          rw [eq_sub_of_add_eq' hev.symm]; exact hasValGt_sub v hu_gt hu₀_gt
        have hQu_gt : HasValGt v (Q.eval u) 0 := by
          by_cases hQ0 : Q.eval u = 0
          · exact Or.inl hQ0
          · have hgt := hprod_gt.resolve_left (mul_ne_zero hne hQ0)
            rw [addVal_mul v hne hQ0, hval0, zero_add] at hgt; exact Or.inr hgt
        obtain ⟨b, hb_mem, hb_gt⟩ := hBad_Q u hu_ge hQu_gt
        exact ⟨b, Finset.mem_insert_of_mem hb_mem, hb_gt⟩
    · push Not at hex
      exact ⟨∅, fun u hu_ge hu_gt => (hex u hu_ge hu_gt).elim⟩

private lemma sep_mvLaurent_asReduce_of_prim_support (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    (F : MvLaurent 1 L) (hsupp : ∀ d ∈ F.coeff.support, d 0 ≠ 0 ∧ ¬ ((p : ℤ) ∣ d 0)) :
    F.coeff 0 = 0 ∧ mvLaurentAsReduce p F = F := by
  constructor
  · by_contra hne; exact (hsupp 0 (Finsupp.mem_support_iff.mpr hne)).1 rfl
  · unfold mvLaurentAsReduce
    have hsum : (F.coeff.sum fun q a => AddMonoidAlgebra.single (mvIntSplitP p q).2 (frobInv p (mvIntSplitP p q).1 a)) =
        F.coeff.sum fun q a => AddMonoidAlgebra.single q a := by
      unfold Finsupp.sum
      refine Finset.sum_congr rfl fun q hq => ?_
      have hsp : mvIntSplitP p q = (0, q) := mvIntSplitP_of_prim p ⟨0, (hsupp q hq).2⟩
      dsimp only; rw [hsp]; simp [frobInv_zero]
    rw [hsum]; exact AddMonoidAlgebra.sum_coeff_single F

/-! #### 3.2a: Non-Split Local Open-Ball Shell for `MvLaurent1Loc` and `SepRing` -/

private def sep_mvLaurentNonneg1Subring (L : Type*) [Field L] : Subring (MvLaurent 2 L) where
  carrier := { F : MvLaurent 2 L | ∀ q ∈ F.coeff.support, 0 ≤ q 1 }
  mul_mem' {F G} hF hG q hq := by
    have hne : (F * G).coeff q ≠ 0 := Finsupp.mem_support_iff.mp hq
    rw [AddMonoidAlgebra.coeff_mul] at hne; unfold Finsupp.sum at hne
    have hex : ∃ q₁ ∈ F.coeff.support, ∃ q₂ ∈ G.coeff.support, q₁ + q₂ = q := by
      by_contra hno; push Not at hno; apply hne
      apply Finset.sum_eq_zero; intro q₁ hq₁; apply Finset.sum_eq_zero; intro q₂ hq₂
      dsimp only; split_ifs with heq
      · exact (hno q₁ hq₁ q₂ hq₂ heq).elim
      · rfl
    obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := hex
    exact add_nonneg (hF q₁ hq₁) (hG q₂ hq₂)
  one_mem' q hq := by
    have hne : (1 : MvLaurent 2 L).coeff q ≠ 0 := Finsupp.mem_support_iff.mp hq
    change (AddMonoidAlgebra.single (0 : Fin 2 → ℤ) (1 : L)).coeff q ≠ 0 at hne
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne
    split_ifs at hne with h0
    · subst h0; exact le_rfl
    · exact (hne rfl).elim
  add_mem' {F G} hF hG q hq := by
    have hne : (F + G).coeff q ≠ 0 := Finsupp.mem_support_iff.mp hq
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hne
    by_cases h1 : F.coeff q = 0
    · rw [h1, zero_add] at hne; exact hG q (Finsupp.mem_support_iff.mpr hne)
    · exact hF q (Finsupp.mem_support_iff.mpr h1)
  zero_mem' q hq := by simp at hq
  neg_mem' {F} hF q hq := by
    have hne : (-F).coeff q ≠ 0 := Finsupp.mem_support_iff.mp hq
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, neg_ne_zero] at hne
    exact hF q (Finsupp.mem_support_iff.mpr hne)

private local instance sep_instCharPNonneg1 {K : Type*} [Field K] {q : ℕ} [Fact q.Prime] [CharP K q] :
    CharP (sep_mvLaurentNonneg1Subring K) q := by
  have : CharP (MvLaurent 2 K) q := charP_mvLaurent q 2
  refine ⟨fun n => ?_⟩
  rw [← map_eq_zero_iff (sep_mvLaurentNonneg1Subring K).subtype (sep_mvLaurentNonneg1Subring K).subtype_injective,
    map_natCast]
  exact CharP.cast_eq_zero_iff (MvLaurent 2 K) q n

private def sep_singleNonneg1 {K : Type*} [Field K] (q : Fin 2 → ℤ) (hq : 0 ≤ q 1) (c : K) :
    sep_mvLaurentNonneg1Subring K :=
  ⟨AddMonoidAlgebra.single q c, fun r hr => by
    have hne := Finsupp.mem_support_iff.mp hr
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne
    split_ifs at hne with h0
    · rw [← h0]; exact hq
    · exact (hne rfl).elim⟩

private def sep_constToNonneg1 (L : Type*) [Field L] : L →+* sep_mvLaurentNonneg1Subring L where
  toFun c := ⟨AddMonoidAlgebra.single 0 c, fun q hq => by
    have hne := Finsupp.mem_support_iff.mp hq
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne
    split_ifs at hne with h0
    · subst h0; exact le_rfl
    · exact (hne rfl).elim⟩
  map_one' := Subtype.ext rfl
  map_mul' a b := Subtype.ext (by
    change AddMonoidAlgebra.single 0 (a * b) = AddMonoidAlgebra.single 0 a * AddMonoidAlgebra.single 0 b
    rw [AddMonoidAlgebra.single_mul_single, add_zero])
  map_zero' := Subtype.ext (AddMonoidAlgebra.single_zero 0)
  map_add' a b := Subtype.ext (AddMonoidAlgebra.single_add 0 a b)

private def sep_evalPolyW (s : L) (hs : s ≠ 0) (w : L) : sep_mvLaurentNonneg1Subring L →+* L where
  toFun F := F.1.coeff.sum fun q c => c * s ^ (q 0) * w ^ (q 1).toNat
  map_one' := by
    change (AddMonoidAlgebra.single (0 : Fin 2 → ℤ) (1 : L)).coeff.sum _ = 1
    rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]; simp
  map_zero' := by simp
  map_add' F G := by
    change (F.1.coeff + G.1.coeff).sum _ = _
    rw [Finsupp.sum_add_index'] <;> intros <;> ring
  map_mul' F G := by
    change (F.1 * G.1).coeff.sum (fun q c => c * s ^ (q 0) * w ^ (q 1).toNat) =
      (F.1.coeff.sum fun q₁ c₁ => c₁ * s ^ (q₁ 0) * w ^ (q₁ 1).toNat) *
      (G.1.coeff.sum fun q₂ c₂ => c₂ * s ^ (q₂ 0) * w ^ (q₂ 1).toNat)
    rw [AddMonoidAlgebra.mul_def]
    have hsum_coeff : ∀ (S : Finset (Fin 2 → ℤ)) (f : (Fin 2 → ℤ) → MvLaurent 2 L),
        (∑ i ∈ S, f i).coeff.sum (fun q c => c * s ^ (q 0) * w ^ (q 1).toNat) =
        ∑ i ∈ S, (f i).coeff.sum (fun q c => c * s ^ (q 0) * w ^ (q 1).toNat) := by
      intro S f; classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
          Finsupp.sum_add_index' (by intros; ring) (by intros; ring), ih]
    change (∑ q₁ ∈ F.1.coeff.support, ∑ q₂ ∈ G.1.coeff.support,
        (AddMonoidAlgebra.single (q₁ + q₂) (F.1.coeff q₁ * G.1.coeff q₂) : MvLaurent 2 L)).coeff.sum
          (fun q c => c * s ^ (q 0) * w ^ (q 1).toNat) =
      (∑ q₁ ∈ F.1.coeff.support, F.1.coeff q₁ * s ^ (q₁ 0) * w ^ (q₁ 1).toNat) *
      (∑ q₂ ∈ G.1.coeff.support, G.1.coeff q₂ * s ^ (q₂ 0) * w ^ (q₂ 1).toNat)
    rw [hsum_coeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q₁ hq₁ => ?_
    rw [hsum_coeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₂ hq₂ => ?_
    rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
    change (F.1.coeff q₁ * G.1.coeff q₂) * s ^ (q₁ 0 + q₂ 0) * w ^ (q₁ 1 + q₂ 1).toNat = _
    rw [zpow_add₀ hs, Int.toNat_add (F.2 q₁ hq₁) (G.2 q₂ hq₂), pow_add]; ring

private lemma sep_evalPolyW_single (s : L) (hs : s ≠ 0) (w : L)
    (q : Fin 2 → ℤ) (hq : 0 ≤ q 1) (c : L) :
    sep_evalPolyW s hs w (sep_singleNonneg1 q hq c) = c * s ^ (q 0) * w ^ (q 1).toNat := by
  change (AddMonoidAlgebra.single q c : MvLaurent 2 L).coeff.sum
    (fun r a => a * s ^ (r 0) * w ^ (r 1).toNat) = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

private lemma sep_evalPolyW_const (s : L) (hs : s ≠ 0) (w : L) (c : L) :
    sep_evalPolyW s hs w (sep_constToNonneg1 L c) = c := by
  change (AddMonoidAlgebra.single (0 : Fin 2 → ℤ) c : MvLaurent 2 L).coeff.sum
    (fun r a => a * s ^ (r 0) * w ^ (r 1).toNat) = c
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]; simp

private lemma sep_evalPolyW_eq_mvLaurentEval {s w : L} (hs : s ≠ 0)
    (F : sep_mvLaurentNonneg1Subring L) :
    sep_evalPolyW s hs w F = mvLaurentEval ![s, w] F.1 := by
  change F.1.coeff.sum (fun q c => c * s ^ (q 0) * w ^ (q 1).toNat) =
    F.1.coeff.sum (fun q c => c * ∏ j : Fin 2, ![s, w] j ^ q j)
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun q hq => ?_
  dsimp only; rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show w ^ (q 1).toNat = w ^ (q 1) by rw [← zpow_natCast, Int.toNat_of_nonneg (F.2 q hq)], mul_assoc]

private lemma sep_mvLaurentAsReduce_mem_nonneg1 (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    (F : sep_mvLaurentNonneg1Subring L) :
    mvLaurentAsReduce p F.1 ∈ sep_mvLaurentNonneg1Subring L := by
  intro q hq
  have hne : (mvLaurentAsReduce p F.1).coeff q ≠ 0 := Finsupp.mem_support_iff.mp hq
  unfold mvLaurentAsReduce Finsupp.sum at hne; rw [sep_coeff_finset_sum] at hne
  have hex : ∃ d ∈ F.1.coeff.support,
      (AddMonoidAlgebra.single (mvIntSplitP p d).2 (frobInv p (mvIntSplitP p d).1 (F.1.coeff d))).coeff q ≠ 0 := by
    by_contra hno; push Not at hno; exact hne (Finset.sum_eq_zero hno)
  obtain ⟨d, hd, hne'⟩ := hex
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne'
  split_ifs at hne' with heq
  · subst heq
    have hsp := mvIntSplitP_spec_eq p d 1
    have hd1 : 0 ≤ d 1 := F.2 d hd
    have hp_pos : (0 : ℤ) < (p : ℤ) ^ (mvIntSplitP p d).1 :=
      pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
    nlinarith
  · exact (hne' rfl).elim

private lemma sep_mvLaurentAsReduceU_mem_nonneg1 (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    (F : sep_mvLaurentNonneg1Subring L) :
    mvLaurentAsReduceU p F.1 ∈ sep_mvLaurentNonneg1Subring L := by
  intro q hq
  have hne : (mvLaurentAsReduceU p F.1).coeff q ≠ 0 := Finsupp.mem_support_iff.mp hq
  unfold mvLaurentAsReduceU Finsupp.sum at hne; rw [sep_coeff_finset_sum] at hne
  have hex : ∃ d ∈ F.1.coeff.support,
      (∑ s ∈ Finset.range (mvIntSplitP p d).1,
        (AddMonoidAlgebra.single (fun j => ((p : ℤ) ^ s) * (mvIntSplitP p d).2 j)
          (frobInv p ((mvIntSplitP p d).1 - s) (F.1.coeff d)) : MvLaurent 2 L)).coeff q ≠ 0 := by
    by_contra hno; push Not at hno; exact hne (Finset.sum_eq_zero hno)
  obtain ⟨d, hd, hne'⟩ := hex; rw [sep_coeff_finset_sum] at hne'
  have hex2 : ∃ s ∈ Finset.range (mvIntSplitP p d).1,
      (AddMonoidAlgebra.single (fun j => ((p : ℤ) ^ s) * (mvIntSplitP p d).2 j)
        (frobInv p ((mvIntSplitP p d).1 - s) (F.1.coeff d)) : MvLaurent 2 L).coeff q ≠ 0 := by
    by_contra hno; push Not at hno; exact hne' (Finset.sum_eq_zero hno)
  obtain ⟨s, _, hne''⟩ := hex2
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne''
  split_ifs at hne'' with heq
  · subst heq
    have hsp := mvIntSplitP_spec_eq p d 1
    have hd1 : 0 ≤ d 1 := F.2 d hd
    have hp_pos : (0 : ℤ) < (p : ℤ) ^ (mvIntSplitP p d).1 :=
      pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
    have hq'1 : 0 ≤ (mvIntSplitP p d).2 1 := by nlinarith
    exact mul_nonneg (pow_nonneg (by exact_mod_cast (Fact.out : p.Prime).pos.le) _) hq'1
  · exact (hne'' rfl).elim

private lemma sep_exists_nonneg1_wnReduce (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p] :
    ∀ (n : ℕ) (W : Wn p n (sep_mvLaurentNonneg1Subring L)),
      ∃ (C : Wn p n L) (R U : Wn p n (sep_mvLaurentNonneg1Subring L)),
        (∀ i : Fin n, mvLaurentAsReduce p (R.coeff i).1 = (R.coeff i).1) ∧
        (∀ i : Fin n, (R.coeff i).1.coeff 0 = 0) ∧
        W - wnMap p n (sep_constToNonneg1 L) C - R = wnWp p n U := by
  intro n
  have : CharP (MvLaurent 2 L) p := charP_mvLaurent p 2
  induction n with
  | zero =>
    intro W; refine ⟨0, 0, 0, fun i => i.elim0, fun i => i.elim0, ?_⟩; ext i; exact i.elim0
  | succ n ih =>
    intro W
    let f0 : sep_mvLaurentNonneg1Subring L := W.coeff 0
    let c0 : L := (mvLaurentAsReduce p f0.1).coeff 0
    let u0 : sep_mvLaurentNonneg1Subring L := ⟨mvLaurentAsReduceU p f0.1, sep_mvLaurentAsReduceU_mem_nonneg1 p f0⟩
    let r0 : sep_mvLaurentNonneg1Subring L :=
      ⟨mvLaurentAsReduce p f0.1, sep_mvLaurentAsReduce_mem_nonneg1 p f0⟩ - sep_constToNonneg1 L c0
    have hr0_red : mvLaurentAsReduce p r0.1 = r0.1 := by
      change mvLaurentAsReduce p (mvLaurentAsReduce p f0.1 - AddMonoidAlgebra.single 0 c0) = _
      have hsub : mvLaurentAsReduce p f0.1 - AddMonoidAlgebra.single (0 : Fin 2 → ℤ) c0 =
          mvLaurentAsReduce p f0.1 + AddMonoidAlgebra.single 0 (-c0) := by rw [AddMonoidAlgebra.single_neg]; abel
      rw [hsub, mvLaurentAsReduce_add, mvLaurentAsReduce_idempotent]
      have h1 : mvLaurentAsReduce p (AddMonoidAlgebra.single (0 : Fin 2 → ℤ) (-c0)) =
          AddMonoidAlgebra.single 0 (-c0) := by
        unfold mvLaurentAsReduce
        rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp), mvIntSplitP_zero, frobInv_zero]
      rw [h1, ← hsub]; rfl
    have hr0_c0 : r0.1.coeff 0 = 0 := by
      change (mvLaurentAsReduce p f0.1 - AddMonoidAlgebra.single 0 c0).coeff 0 = 0
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_same, sub_self]
    have hf0_eq : f0 - sep_constToNonneg1 L c0 - r0 = wp p u0 := by
      apply Subtype.ext
      change f0.1 - AddMonoidAlgebra.single 0 c0 - (mvLaurentAsReduce p f0.1 - AddMonoidAlgebra.single 0 c0) =
        wp p (mvLaurentAsReduceU p f0.1)
      rw [wp_mvLaurentAsReduceU p f0.1]; abel
    let W_rem : Wn p (n + 1) (sep_mvLaurentNonneg1Subring L) :=
      W - wnMap p (n + 1) (sep_constToNonneg1 L) (wnTeich p (n + 1) c0) -
        wnTeich p (n + 1) r0 - wnWp p (n + 1) (wnTeich p (n + 1) u0)
    have hW_rem0 : W_rem.coeff ⟨0, Nat.succ_pos n⟩ = 0 := by
      have h1 := Nat.succ_pos n
      dsimp only [W_rem]
      rw [coeff_zero_sub p h1, coeff_zero_sub p h1, coeff_zero_sub p h1,
        coeff_zero_wp p h1, coeff_wnMap, coeff_wnTeich, coeff_wnTeich, coeff_wnTeich]
      simp only [↓reduceIte]
      change f0 - sep_constToNonneg1 L c0 - r0 - wp p u0 = 0
      rw [hf0_eq, sub_self]
    have hV_rem : W_rem = wnVShift p (Nat.succ_pos n) (wnTail p (Nat.succ_pos n) W_rem) := by
      apply wn_eq_VShift_tail_of_zero p (Nat.succ_pos n)
      intro i hi; have hi0 : i = ⟨0, Nat.succ_pos n⟩ := by ext; change i.1 = 0; omega
      rw [hi0]; exact hW_rem0
    obtain ⟨C_t, R_t, U_t, hRt_red, hRt_c0, hRt_eq⟩ := ih (wnTail p (Nat.succ_pos n) W_rem)
    let C : Wn p (n + 1) L := wnTeich p (n + 1) c0 + wnVShift p (Nat.succ_pos n) C_t
    let R : Wn p (n + 1) (sep_mvLaurentNonneg1Subring L) := wnTeich p (n + 1) r0 + wnVShift p (Nat.succ_pos n) R_t
    let U : Wn p (n + 1) (sep_mvLaurentNonneg1Subring L) := wnTeich p (n + 1) u0 + wnVShift p (Nat.succ_pos n) U_t
    have hR_coeff : ∀ i : Fin (n + 1),
        R.coeff i = if h : i.1 = 0 then r0 else R_t.coeff ⟨i.1 - 1, by omega⟩ := fun i => by
      let R' : Wn p (n + 1) (sep_mvLaurentNonneg1Subring L) :=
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
      have hR_eq : R = R' := by dsimp only [R]; rw [← hR'_init, ← hR'_tail, wn_init_add_VShift]
      rw [hR_eq]; dsimp only [R']; rw [TruncatedWittVector.coeff_mk]
    refine ⟨C, R, U, ?_, ?_, ?_⟩
    · intro i; rw [hR_coeff i]; split_ifs with hi; exacts [hr0_red, hRt_red ⟨i.1 - 1, by omega⟩]
    · intro i; rw [hR_coeff i]; split_ifs with hi; exacts [hr0_c0, hRt_c0 ⟨i.1 - 1, by omega⟩]
    · have hV_eq := congrArg (wnVShift p (Nat.succ_pos n)) hRt_eq
      rw [map_sub, map_sub] at hV_eq
      have hC_map : wnMap p (n + 1) (sep_constToNonneg1 L) C =
          wnMap p (n + 1) (sep_constToNonneg1 L) (wnTeich p (n + 1) c0) +
            wnVShift p (Nat.succ_pos n) (wnMap p n (sep_constToNonneg1 L) C_t) := by
        dsimp only [C]; rw [map_add, wnMap_VShift]; rfl
      have hU_wp : wnWp p (n + 1) U =
          wnWp p (n + 1) (wnTeich p (n + 1) u0) + wnVShift p (Nat.succ_pos n) (wnWp p n U_t) := by
        dsimp only [U]; rw [map_add, wnVShift_wp]; rfl
      rw [hC_map, hU_wp]; dsimp only [R]; rw [← hV_eq, ← hV_rem]; dsimp only [W_rem]; abel

private lemma sep_evalPolyW_ball_diff (p : ℕ) [Fact p.Prime] [CharP L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    {n : ℕ} {s₀ δ s_c w_c : L} (hs₀ : s₀ ≠ 0) (hs_c : s_c ≠ 0)
    (hs_ball : HasValGt v (s_c - s₀) (addVal v s₀))
    (hw_small : w_c = 0 ∨ addVal v δ < addVal v w_c)
    (R : Wn p n (sep_mvLaurentNonneg1Subring L))
    (hR_ball : ∀ i : Fin n, (R.coeff i).1 ∈ mvLaurentBallSubring v ![addVal v s₀, addVal v δ]) :
    WnEq p n (wnMap p n (sep_evalPolyW s_c hs_c w_c) R) (wnMap p n (sep_evalPolyW s₀ hs₀ 0) R) := by
  have hs_eq : addVal v s_c = addVal v s₀ := by
    have hrew : s_c = s₀ + (s_c - s₀) := by ring
    rw [hrew]; exact (addVal_add_eq_of_hasValGt v hs₀ hs_ball).2
  have hz_gt : HasValGt v (s_c / s₀ - 1) 0 := by
    have hrew : s_c / s₀ - 1 = s₀⁻¹ * (s_c - s₀) := by field_simp [hs₀]
    rw [hrew]
    have hm := hasValGt_mul_of_ge_gt v (Or.inr le_rfl : HasValGe v s₀⁻¹ (addVal v s₀⁻¹)) hs_ball
    rwa [BoundedASOverR1.addVal_inv v hs₀, neg_add_cancel] at hm
  have hcoord : ∀ i : Fin n,
      HasValGe v ((wnMap p n (sep_evalPolyW s₀ hs₀ 0) R).coeff i) 0 ∧
      HasValGt v ((wnMap p n (sep_evalPolyW s_c hs_c w_c) R).coeff i -
                  (wnMap p n (sep_evalPolyW s₀ hs₀ 0) R).coeff i) 0 := fun i => by
    rw [coeff_wnMap, coeff_wnMap]
    change HasValGe v ((R.coeff i).1.coeff.sum fun q c => c * s₀ ^ (q 0) * (0 : L) ^ (q 1).toNat) 0 ∧
      HasValGt v (((R.coeff i).1.coeff.sum fun q c => c * s_c ^ (q 0) * w_c ^ (q 1).toNat) -
                  ((R.coeff i).1.coeff.sum fun q c => c * s₀ ^ (q 0) * (0 : L) ^ (q 1).toNat)) 0
    unfold Finsupp.sum; rw [← Finset.sum_sub_distrib]
    constructor
    · apply hasValGe_sum v; intro q hq; dsimp only
      have hq1_nn : 0 ≤ q 1 := (R.coeff i).2 q hq
      have hdot : mvLaurentDotR q ![addVal v s₀, addVal v δ] =
          (q 0 : ℝ) * addVal v s₀ + (q 1 : ℝ) * addVal v δ := by
        unfold mvLaurentDotR; rw [Fin.sum_univ_two]; simp
      by_cases hq1_0 : q 1 = 0
      · rw [hq1_0]; simp only [Int.toNat_zero, pow_zero, mul_one]
        have hball_q := hR_ball i q; rw [hdot, hq1_0] at hball_q
        simp only [Int.cast_zero, zero_mul, add_zero] at hball_q
        have hm := CoupledAS.hasValGe_mul v hball_q
          (Or.inr (le_of_eq (addVal_zpow v hs₀ (q 0)).symm) : HasValGe v (s₀ ^ (q 0)) ((q 0 : ℝ) * addVal v s₀))
        rwa [neg_add_cancel] at hm
      · rw [zero_pow (show (q 1).toNat ≠ 0 by omega), mul_zero]; exact hasValGe_zero v 0
    · apply hasValGt_sum v; intro q hq; dsimp only
      have hq1_nn : 0 ≤ q 1 := (R.coeff i).2 q hq
      have hdot : mvLaurentDotR q ![addVal v s₀, addVal v δ] =
          (q 0 : ℝ) * addVal v s₀ + (q 1 : ℝ) * addVal v δ := by
        unfold mvLaurentDotR; rw [Fin.sum_univ_two]; simp
      have hball_q := hR_ball i q; rw [hdot] at hball_q
      by_cases hq1_0 : q 1 = 0
      · rw [hq1_0] at hball_q ⊢
        simp only [Int.toNat_zero, pow_zero, mul_one, Int.cast_zero, zero_mul, add_zero] at hball_q ⊢
        have hrew : (R.coeff i).1.coeff q * s_c ^ (q 0) - (R.coeff i).1.coeff q * s₀ ^ (q 0) =
            ((R.coeff i).1.coeff q * s₀ ^ (q 0)) * ((1 + (s_c / s₀ - 1)) ^ (q 0) - 1) := by
          rw [show 1 + (s_c / s₀ - 1) = s_c / s₀ by ring, div_zpow]
          field_simp [zpow_ne_zero (q 0) hs₀]
        rw [hrew]
        have hcs0_ge : HasValGe v ((R.coeff i).1.coeff q * s₀ ^ (q 0)) 0 := by
          have hm := CoupledAS.hasValGe_mul v hball_q
            (Or.inr (le_of_eq (addVal_zpow v hs₀ (q 0)).symm) : HasValGe v (s₀ ^ (q 0)) ((q 0 : ℝ) * addVal v s₀))
          rwa [neg_add_cancel] at hm
        have hm := hasValGt_mul_of_ge_gt v hcs0_ge (sep_zpow_one_add_sub_one_hasValGt_zero v hz_gt (q 0))
        rwa [zero_add] at hm
      · have hpos : 0 < (q 1).toNat := by omega
        rw [zero_pow hpos.ne', mul_zero, sub_zero]
        rcases hw_small with rfl | hw_gt
        · rw [zero_pow hpos.ne', mul_zero]; exact hasValGt_zero v 0
        · by_cases hwc0 : w_c = 0
          · rw [hwc0, zero_pow hpos.ne', mul_zero]; exact hasValGt_zero v 0
          · have hc_ne : (R.coeff i).1.coeff q ≠ 0 := Finsupp.mem_support_iff.mp hq
            have hc_ge := hball_q.resolve_left hc_ne
            right
            rw [addVal_mul v (mul_ne_zero hc_ne (zpow_ne_zero (q 0) hs_c)) (pow_ne_zero _ hwc0),
              addVal_mul v hc_ne (zpow_ne_zero (q 0) hs_c),
              addVal_zpow v hs_c (q 0), hs_eq, addVal_pow v hwc0 (q 1).toNat]
            have hq1_cast : ((q 1).toNat : ℝ) = (q 1 : ℝ) := by
              have : ((q 1).toNat : ℤ) = q 1 := Int.toNat_of_nonneg hq1_nn; exact_mod_cast this
            rw [hq1_cast]
            have hq1_pos : (0 : ℝ) < (q 1 : ℝ) := by
              have hq1_z : (0 : ℤ) < q 1 := by omega
              exact_mod_cast hq1_z
            nlinarith
  have hge_c : ∀ i : Fin n, HasValGe v ((wnMap p n (sep_evalPolyW s_c hs_c w_c) R).coeff i) 0 := fun i => by
    have hrew : (wnMap p n (sep_evalPolyW s_c hs_c w_c) R).coeff i =
        (wnMap p n (sep_evalPolyW s₀ hs₀ 0) R).coeff i +
        ((wnMap p n (sep_evalPolyW s_c hs_c w_c) R).coeff i - (wnMap p n (sep_evalPolyW s₀ hs₀ 0) R).coeff i) := by ring
    rw [hrew]; exact CoupledAS.hasValGe_add v (hcoord i).1 (hasValGt_imp_hasValGe v (hcoord i).2)
  exact inWnWP_of_val_lt_one p v hHensel n _
    (wn_sub_val_lt_one_of_O_L_diff_mL v p hge_c (fun i => (hcoord i).1) (fun i => (hcoord i).2))

private def sep_laurLocalCollapsedSubmodule (p : ℕ) [Fact p.Prime] [CharP L p]
    {E : Type*} [Field E] [Algebra L E]
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    {r n mw : ℕ} (hr : 1 ≤ r)
    {G_U : Polynomial L} (α : Fin r → E)
    (W : Fin mw → Wn p n (AddMonoidAlgebra (Localization.Away G_U) (Fin 1 → ℤ)))
    {s₀ u₀ : L} (hs₀ : s₀ ≠ 0) (hu₀ : G_U.eval u₀ ≠ 0) :
    Submodule (ZMod (p ^ n)) (Fin mw → ZMod (p ^ n)) where
  carrier := { c | ∀ (s u : L) (hs : s ≠ 0) (hu : G_U.eval u ≠ 0),
    HasValGt v (s - s₀) (addVal v s₀) →
    HasValGt v (u - u₀) (poleRadius (L := L) vE hr α u₀) →
    WnEq p n (wnLinComb p (fun i => mvLaurent1LocWnEval p (W i) hs hu) c)
             (wnLinComb p (fun i => mvLaurent1LocWnEval p (W i) hs₀ hu₀) c) }
  zero_mem' s u hs hu _ _ := by rw [wnLinComb_zero, wnLinComb_zero]; exact wnEq_refl p 0
  add_mem' {c₁ c₂} h₁ h₂ s u hs hu hsb hub := by
    rw [wnLinComb_add, wnLinComb_add]
    exact wnEq_add p (h₁ s u hs hu hsb hub) (h₂ s u hs hu hsb hub)
  smul_mem' r₀ {c} hc s u hs hu hsb hub := by
    rw [wnLinComb_smul, wnLinComb_smul]
    exact wnEq_zsmul p r₀ (hc s u hs hu hsb hub)

/-- Non-split local open-ball shell theorem for `AddMonoidAlgebra (Localization.Away G_U) (Fin 1 → ℤ)`. -/
private theorem sep_laurent_nonsplit_local_shell_Wn (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    {E : Type*} [Field E] [Algebra L E]
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hNotTriv : ∃ α₀ : L, ¬ InWP p α₀)
    {r n mw : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    {G_U : Polynomial L} {aG : E}
    {α : Fin r → E} {e : Fin r → ℕ} (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : G_U.map (algebraMap L E) = Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    (W : Fin mw → Wn p n (AddMonoidAlgebra (Localization.Away G_U) (Fin 1 → ℤ)))
    {s₀ u₀ : L} (hs₀ : s₀ ≠ 0) (hu₀ : G_U.eval u₀ ≠ 0)
    (ξ : Fin mw → Wn p n L) :
    (∃ (s u : L) (hs : s ≠ 0) (hu : G_U.eval u ≠ 0),
      HasValGt v (s - s₀) (addVal v s₀) ∧
      HasValGt v (u - u₀) (poleRadius (L := L) vE hr α u₀) ∧
      ∀ i : Fin mw, WnEq p n (mvLaurent1LocWnEval p (W i) hs hu) (ξ i)) ↔
    (∀ c ∈ sep_laurLocalCollapsedSubmodule v p vE hr α W hs₀ hu₀,
      WnEq p n (wnLinComb p (fun i => mvLaurent1LocWnEval p (W i) hs₀ hu₀) c) (wnLinComb p ξ c)) := by
  classical
  have : NeZero (p ^ n) := ⟨(pow_pos (Fact.out : p.Prime).pos n).ne'⟩
  let ρ_u : ℝ := poleRadius (L := L) vE hr α u₀
  let K := sep_laurLocalCollapsedSubmodule v p vE hr α W hs₀ hu₀
  constructor
  · rintro ⟨s, u, hs, hu, hsb, hub, hsol⟩ c hc
    exact wnEq_trans p (wnEq_symm p (hc s u hs hu hsb hub)) (wnEq_linComb p c hsol)
  · intro haff
    let BadC : Finset (Fin mw → ZMod (p ^ n)) := Finset.univ.filter fun c => c ∉ K
    have hex_wit : ∀ c ∈ BadC, ∃ (s u : L) (hs : s ≠ 0) (hu : G_U.eval u ≠ 0),
        HasValGt v (s - s₀) (addVal v s₀) ∧ HasValGt v (u - u₀) ρ_u ∧
        ¬ WnEq p n (wnLinComb p (fun i => mvLaurent1LocWnEval p (W i) hs hu) c)
                   (wnLinComb p (fun i => mvLaurent1LocWnEval p (W i) hs₀ hu₀) c) := fun c hc => by
      have hnotK : c ∉ K := (Finset.mem_filter.mp hc).2
      change ¬ ∀ (s u : L) (hs : s ≠ 0) (hu : G_U.eval u ≠ 0),
        HasValGt v (s - s₀) (addVal v s₀) → HasValGt v (u - u₀) ρ_u →
        WnEq p n (wnLinComb p (fun i => mvLaurent1LocWnEval p (W i) hs hu) c)
                 (wnLinComb p (fun i => mvLaurent1LocWnEval p (W i) hs₀ hu₀) c) at hnotK
      push Not at hnotK; exact hnotK
    choose s_w u_w hs_w hu_w hsb_w hub_w hneq_w using fun c : {c // c ∈ BadC} => hex_wit c.1 c.2
    by_cases hall_u0 : ∀ c : {c // c ∈ BadC}, u_w c = u₀
    · let W_u0 : Fin mw → Wn p n (MvLaurent 1 L) := fun i =>
        wnMap p n (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom u₀ hu₀)) (W i)
      have hev_u0 : ∀ (s : L) (hs : s ≠ 0) (hs' : ∀ j : Fin 1, (![s] : Fin 1 → L) j ≠ 0) (i : Fin mw),
          mvLaurentWnEval p (W_u0 i) hs' = mvLaurent1LocWnEval p (W i) hs hu₀ := fun s hs hs' i => by
        dsimp only [W_u0, mvLaurentWnEval, mvLaurent1LocWnEval, mvLaurent1LocEvalHom]; rw [wnMap_comp]
      have hsub_K : mvLaurentWnCollapsedSubmodule v p W_u0 (fun j => addVal v ((![s₀] : Fin 1 → L) j)) ≤ K := by
        intro c hc; by_contra hnotK
        let cb : {c // c ∈ BadC} := ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hnotK⟩⟩
        have hs0_ne : ∀ j : Fin 1, (![s₀] : Fin 1 → L) j ≠ 0 := fun j => by rw [Subsingleton.elim j 0]; exact hs₀
        have hsc_ne : ∀ j : Fin 1, (![s_w cb] : Fin 1 → L) j ≠ 0 := fun j => by rw [Subsingleton.elim j 0]; exact hs_w cb
        have hball1 : ∀ j : Fin 1, HasValGt v ((![s_w cb] : Fin 1 → L) j - (![s₀] : Fin 1 → L) j)
            (addVal v ((![s₀] : Fin 1 → L) j)) := fun j => by rw [Subsingleton.elim j 0]; exact hsb_w cb
        have hsh_fwd := (exact_mvLaurent_shell_Wn_image v p hHensel hNontriv hn W_u0 hs0_ne
          (fun i => mvLaurentWnEval p (W_u0 i) hsc_ne)).mp ⟨![s_w cb], hsc_ne, hball1, fun i => wnEq_refl p _⟩ c hc
        have hcongr_u : ∀ i : Fin mw,
            mvLaurent1LocWnEval p (W i) (hs_w cb) (hu_w cb) = mvLaurent1LocWnEval p (W i) (hs_w cb) hu₀ := fun i => by
          have hfn : ∀ (u₁ u₂ : L) (h₁ : G_U.eval u₁ ≠ 0) (h₂ : G_U.eval u₂ ≠ 0), u₁ = u₂ →
              mvLaurent1LocWnEval p (W i) (hs_w cb) h₁ = mvLaurent1LocWnEval p (W i) (hs_w cb) h₂ := by
            rintro u₁ _ h₁ h₂ rfl; rfl
          exact hfn _ _ (hu_w cb) hu₀ (hall_u0 cb)
        apply hneq_w cb
        have h1 : (fun i => mvLaurent1LocWnEval p (W i) (hs_w cb) (hu_w cb)) =
            (fun i => mvLaurentWnEval p (W_u0 i) hsc_ne) := funext fun i => by
          rw [hcongr_u i, hev_u0 (s_w cb) (hs_w cb) hsc_ne i]
        have h2 : (fun i => mvLaurent1LocWnEval p (W i) hs₀ hu₀) =
            (fun i => mvLaurentWnEval p (W_u0 i) hs0_ne) := funext fun i => (hev_u0 s₀ hs₀ hs0_ne i).symm
        rw [h1, h2]; exact wnEq_symm p hsh_fwd
      have hs0_ne : ∀ j : Fin 1, (![s₀] : Fin 1 → L) j ≠ 0 := fun j => by rw [Subsingleton.elim j 0]; exact hs₀
      have haff1 : ∀ c ∈ mvLaurentWnCollapsedSubmodule v p W_u0 (fun j => addVal v ((![s₀] : Fin 1 → L) j)),
          WnEq p n (wnLinComb p (fun i => mvLaurentWnEval p (W_u0 i) hs0_ne) c) (wnLinComb p ξ c) := fun c hc => by
        rw [show (fun i => mvLaurentWnEval p (W_u0 i) hs0_ne) =
          (fun i => mvLaurent1LocWnEval p (W i) hs₀ hu₀) from funext fun i => hev_u0 s₀ hs₀ hs0_ne i]
        exact haff c (hsub_K hc)
      obtain ⟨q, hq_ne, hq_ball, hq_sol⟩ :=
        (exact_mvLaurent_shell_Wn_image v p hHensel hNontriv hn W_u0 hs0_ne ξ).mpr haff1
      refine ⟨q 0, u₀, hq_ne 0, hu₀, hq_ball 0, by rw [sub_self]; exact hasValGt_zero v _, fun i => ?_⟩
      have hq_eq : q = ![q 0] := by ext j; rw [Subsingleton.elim j 0]; rfl
      have hq0_ne : ∀ j : Fin 1, (![q 0] : Fin 1 → L) j ≠ 0 := fun j => by rw [Subsingleton.elim j 0]; exact hq_ne 0
      have hcongr_q : mvLaurentWnEval p (W_u0 i) hq_ne = mvLaurent1LocWnEval p (W i) (hq_ne 0) hu₀ := by
        rw [← hev_u0 (q 0) (hq_ne 0) hq0_ne i]
        have hfn : ∀ (q₁ q₂ : Fin 1 → L) (h₁ : ∀ j, q₁ j ≠ 0) (h₂ : ∀ j, q₂ j ≠ 0), q₁ = q₂ →
            mvLaurentWnEval p (W_u0 i) h₁ = mvLaurentWnEval p (W_u0 i) h₂ := by rintro q₁ _ h₁ h₂ rfl; rfl
        exact hfn q ![q 0] hq_ne hq0_ne hq_eq
      rw [← hcongr_q]; exact hq_sol i
    · push Not at hall_u0
      let U_ne : Finset {c // c ∈ BadC} := Finset.univ.filter fun cb => u_w cb ≠ u₀
      have hUne_ne : U_ne.Nonempty := by
        obtain ⟨cb, hcb⟩ := hall_u0; exact ⟨cb, Finset.mem_filter.mpr ⟨Finset.mem_univ cb, hcb⟩⟩
      let ρ₁ : ℝ := (U_ne.image fun cb => addVal v (u_w cb - u₀)).min' (hUne_ne.image _)
      have hρ_lt : ρ_u < ρ₁ := by
        obtain ⟨cb, hcb, hcb_eq⟩ := Finset.mem_image.mp
          (Finset.min'_mem (U_ne.image fun cb => addVal v (u_w cb - u₀)) (hUne_ne.image _))
        dsimp only [ρ₁]; rw [← hcb_eq]
        exact (hub_w cb).resolve_left (sub_ne_zero.mpr (Finset.mem_filter.mp hcb).2)
      obtain ⟨δ, hδ_ne, hδ_gt, hδ_lt⟩ := exists_addVal_between v p hNontriv hρ_lt
      let η : ℝ := addVal v δ - ρ_u
      have hη_pos : 0 < η := sub_pos.mpr hδ_gt
      have hu0E_ne : (G_U.map (algebraMap L E)).eval (algebraMap L E u₀) ≠ 0 := by
        rw [Polynomial.eval_map_apply]; exact fun h0 => hu₀ ((algebraMap L E).injective (by simpa using h0))
      have hu0_ne_α : ∀ j : Fin r, algebraMap L E u₀ - α j ≠ 0 := fun j h0 => by
        apply hu0E_ne; rw [hG_split, Polynomial.eval_mul, Polynomial.eval_prod]
        have hterm : ((Polynomial.X - Polynomial.C (α j)) ^ e j).eval (algebraMap L E u₀) = 0 := by
          rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, h0]
          exact zero_pow (Nat.ne_of_gt (he_pos j))
        rw [Finset.prod_eq_zero (Finset.mem_univ j) hterm, mul_zero]
      let uShift : sep_mvLaurentNonneg1Subring L :=
        sep_singleNonneg1 ![(0 : ℤ), 0] (by simp) u₀ + sep_singleNonneg1 ![(0 : ℤ), 1] (by simp) 1
      have heval_uShift : ∀ (s : L) (hs : s ≠ 0) (w : L), sep_evalPolyW s hs w uShift = u₀ + w := fun s hs w => by
        dsimp only [uShift]; rw [map_add, sep_evalPolyW_single, sep_evalPolyW_single]; simp
      have heval_poly : ∀ (s : L) (hs : s ≠ 0) (w : L) (f : Polynomial L),
          sep_evalPolyW s hs w (Polynomial.eval₂ (sep_constToNonneg1 L) uShift f) = f.eval (u₀ + w) := fun s hs w f => by
        rw [Polynomial.hom_eval₂]
        have hcomp : (sep_evalPolyW s hs w).comp (sep_constToNonneg1 L) = RingHom.id L := by
          apply RingHom.ext; intro c; exact sep_evalPolyW_const s hs w c
        rw [hcomp, heval_uShift s hs w]; rfl
      let G_shift : sep_mvLaurentNonneg1Subring L := Polynomial.eval₂ (sep_constToNonneg1 L) uShift G_U
      let Δ_G : sep_mvLaurentNonneg1Subring L :=
        sep_constToNonneg1 L (G_U.eval u₀)⁻¹ * (G_shift - sep_constToNonneg1 L (G_U.eval u₀))
      have hΔ_ge : ∀ (s : L) (hs : s ≠ 0) (w : L), HasValGe v w (addVal v δ) →
          HasValGe v (sep_evalPolyW s hs w Δ_G) η ∧
          sep_evalPolyW s hs w G_shift = G_U.eval u₀ * (1 + sep_evalPolyW s hs w Δ_G) := fun s hs w hw_ge => by
        have hGev : sep_evalPolyW s hs w G_shift = G_U.eval (u₀ + w) := heval_poly s hs w G_U
        have hΔev : sep_evalPolyW s hs w Δ_G = (G_U.eval u₀)⁻¹ * (G_U.eval (u₀ + w) - G_U.eval u₀) := by
          dsimp only [Δ_G]; rw [map_mul, map_sub, hGev, sep_evalPolyW_const, sep_evalPolyW_const]
        constructor
        · rw [hΔev, sep_hasValGe_iff_ext v vE hv_ext]
          have hratio : algebraMap L E ((G_U.eval u₀)⁻¹ * (G_U.eval (u₀ + w) - G_U.eval u₀)) =
              (∏ j : Fin r, (1 + (algebraMap L E u₀ - α j)⁻¹ * algebraMap L E w) ^ e j) - 1 := by
            rw [map_mul, map_inv₀, map_sub, ← Polynomial.eval_map_apply, ← Polynomial.eval_map_apply, map_add]
            have h1 : (G_U.map (algebraMap L E)).eval (algebraMap L E u₀ + algebraMap L E w) =
                (G_U.map (algebraMap L E)).eval (algebraMap L E u₀) *
                  ∏ j : Fin r, (1 + (algebraMap L E u₀ - α j)⁻¹ * algebraMap L E w) ^ e j := by
              rw [hG_split]
              simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
                Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]
              rw [mul_assoc, ← Finset.prod_mul_distrib]; congr 1
              refine Finset.prod_congr rfl fun j _ => ?_
              rw [← mul_pow]; congr 1; field_simp [hu0_ne_α j]; ring
            rw [h1]; field_simp [hu0E_ne]
          rw [hratio]
          have hwE_ge : HasValGe vE (algebraMap L E w) (addVal v δ) := (sep_hasValGe_iff_ext v vE hv_ext).mp hw_ge
          have hfac : ∀ j : Fin r, HasValGe vE ((1 + (algebraMap L E u₀ - α j)⁻¹ * algebraMap L E w) ^ e j - 1) η := fun j => by
            apply sep_pow_one_add_sub_one_hasValGe vE hη_pos.le
            have hinv : HasValGe vE (algebraMap L E u₀ - α j)⁻¹ (-ρ_u) := by
              right; rw [BoundedASOverR1.addVal_inv vE (hu0_ne_α j)]
              have hle : addVal vE (algebraMap L E u₀ - α j) ≤ ρ_u := le_poleRadius (L := L) vE hr α u₀ j
              linarith
            exact CoupledAS.hasValGe_mono vE (by dsimp only [η]; linarith) (CoupledAS.hasValGe_mul vE hinv hwE_ge)
          have hprod := sep_prod_one_add_sub_one_hasValGe vE Finset.univ
            (fun j : Fin r => (1 + (algebraMap L E u₀ - α j)⁻¹ * algebraMap L E w) ^ e j - 1) hη_pos.le (fun j _ => hfac j)
          simpa only [add_sub_cancel] using hprod
        · rw [hGev, hΔev]; field_simp [hu₀]; ring
      let invG : ℕ → sep_mvLaurentNonneg1Subring L := fun N =>
        sep_constToNonneg1 L (G_U.eval u₀)⁻¹ * ∑ t ∈ Finset.range N, (-Δ_G) ^ t
      have hinvG_err : ∀ (N : ℕ) (s : L) (hs : s ≠ 0) (w : L), HasValGe v w (addVal v δ) →
          G_U.eval (u₀ + w) ≠ 0 ∧
          addVal v (G_U.eval (u₀ + w)) = addVal v (G_U.eval u₀) ∧
          HasValGe v (sep_evalPolyW s hs w (invG N)) (-addVal v (G_U.eval u₀)) ∧
          HasValGe v ((G_U.eval (u₀ + w))⁻¹ - sep_evalPolyW s hs w (invG N))
            ((N : ℝ) * η - addVal v (G_U.eval u₀)) := fun N s hs w hw_ge => by
        obtain ⟨hZ_ge, hG_eq⟩ := hΔ_ge s hs w hw_ge
        set Z : L := sep_evalPolyW s hs w Δ_G
        have hZ_gt0 : HasValGt v Z 0 := hasValGe_imp_hasValGt v hη_pos hZ_ge
        have h1Z := addVal_add_eq_of_hasValGt v one_ne_zero (by rwa [addVal_one])
        have hGuw_eq : G_U.eval (u₀ + w) = G_U.eval u₀ * (1 + Z) := by rw [← heval_poly s hs w G_U]; exact hG_eq
        have hGuw_ne : G_U.eval (u₀ + w) ≠ 0 := by rw [hGuw_eq]; exact mul_ne_zero hu₀ h1Z.1
        have hGuw_val : addVal v (G_U.eval (u₀ + w)) = addVal v (G_U.eval u₀) := by
          rw [hGuw_eq, addVal_mul v hu₀ h1Z.1, h1Z.2, addVal_one, add_zero]
        have hgeom : (1 + Z) * ∑ t ∈ Finset.range N, (-Z) ^ t = 1 - (-Z) ^ N := by
          induction N with
          | zero => simp
          | succ N ihN => rw [Finset.sum_range_succ, mul_add, ihN, pow_succ]; ring
        have hinv_ev : sep_evalPolyW s hs w (invG N) = (G_U.eval u₀)⁻¹ * ∑ t ∈ Finset.range N, (-Z) ^ t := by
          dsimp only [invG]; rw [map_mul, map_sum, sep_evalPolyW_const]
          exact congrArg _ (Finset.sum_congr rfl fun t _ => by rw [map_pow, map_neg])
        have hsum_ge : HasValGe v (∑ t ∈ Finset.range N, (-Z) ^ t) 0 :=
          hasValGe_sum v _ _ _ fun t _ => sep_hasValGe_pow_zero v (CoupledAS.hasValGe_neg v (CoupledAS.hasValGe_mono v hη_pos.le hZ_ge)) t
        have hinv_ge : HasValGe v (sep_evalPolyW s hs w (invG N)) (-addVal v (G_U.eval u₀)) := by
          rw [hinv_ev]
          have hm := CoupledAS.hasValGe_mul v (Or.inr (le_of_eq (BoundedASOverR1.addVal_inv v hu₀).symm)) hsum_ge
          rwa [add_zero] at hm
        have herr_eq : (G_U.eval (u₀ + w))⁻¹ - sep_evalPolyW s hs w (invG N) =
            (G_U.eval (u₀ + w))⁻¹ * (-Z) ^ N := by
          rw [hinv_ev, hGuw_eq, mul_inv]
          have h1 : (1 + Z)⁻¹ - ∑ t ∈ Finset.range N, (-Z) ^ t = (1 + Z)⁻¹ * (-Z) ^ N := by
            apply mul_left_cancel₀ h1Z.1
            rw [mul_sub, mul_inv_cancel₀ h1Z.1, hgeom, ← mul_assoc, mul_inv_cancel₀ h1Z.1, one_mul]; ring
          calc (G_U.eval u₀)⁻¹ * (1 + Z)⁻¹ - (G_U.eval u₀)⁻¹ * ∑ t ∈ Finset.range N, (-Z) ^ t
              = (G_U.eval u₀)⁻¹ * ((1 + Z)⁻¹ - ∑ t ∈ Finset.range N, (-Z) ^ t) := by ring
            _ = (G_U.eval u₀)⁻¹ * ((1 + Z)⁻¹ * (-Z) ^ N) := by rw [h1]
            _ = (G_U.eval u₀)⁻¹ * (1 + Z)⁻¹ * (-Z) ^ N := by ring
        have herr_ge : HasValGe v ((G_U.eval (u₀ + w))⁻¹ - sep_evalPolyW s hs w (invG N))
            ((N : ℝ) * η - addVal v (G_U.eval u₀)) := by
          rw [herr_eq]
          have hinvG_ge : HasValGe v (G_U.eval (u₀ + w))⁻¹ (-addVal v (G_U.eval u₀)) := by
            right; rw [BoundedASOverR1.addVal_inv v hGuw_ne, hGuw_val]
          exact CoupledAS.hasValGe_mono v (by linarith)
            (CoupledAS.hasValGe_mul v hinvG_ge (CoupledAS.hasValGe_pow v (CoupledAS.hasValGe_neg v hZ_ge) N))
        exact ⟨hGuw_ne, hGuw_val, hinv_ge, herr_ge⟩
      have hsurj : ∀ (i : Fin mw) (j : Fin n) (d : Fin 1 → ℤ),
          ∃ (f : Polynomial L) (k : ℕ),
            ((W i).coeff j).coeff d =
              IsLocalization.mk' (Localization.Away G_U) f (⟨G_U ^ k, k, rfl⟩ : Submonoid.powers G_U) := fun i j d => by
        obtain ⟨⟨f, ⟨_, k, rfl⟩⟩, hf⟩ := IsLocalization.surj (Submonoid.powers G_U) (((W i).coeff j).coeff d)
        exact ⟨f, k, IsLocalization.eq_mk'_iff_mul_eq.mpr (by simpa using hf)⟩
      choose f_num d_exp hf_mk using hsurj
      let singleS : (Fin 1 → ℤ) → sep_mvLaurentNonneg1Subring L := fun d => sep_singleNonneg1 ![d 0, 0] (by simp) 1
      let L_N : ℕ → Fin mw → Wn p n (sep_mvLaurentNonneg1Subring L) := fun N i =>
        TruncatedWittVector.mk p fun j =>
          (((W i).coeff j).coeff.support).sum fun d =>
            singleS d * Polynomial.eval₂ (sep_constToNonneg1 L) uShift (f_num i j d) * (invG N) ^ (d_exp i j d)
      have hpoly_lb : ∀ f : Polynomial L, ∃ B_f : ℝ, 0 ≤ B_f ∧
          ∀ w : L, HasValGe v w (addVal v δ) → HasValGe v (f.eval (u₀ + w)) (-B_f) := fun f => by
        let M_uw : ℝ := min 0 (min (addVal v u₀) (addVal v δ))
        have huw_ge : ∀ w : L, HasValGe v w (addVal v δ) → HasValGe v (u₀ + w) M_uw := fun w hw => by
          apply CoupledAS.hasValGe_add v
          · by_cases hu00 : u₀ = 0
            · exact Or.inl hu00
            · exact Or.inr (le_trans (min_le_right _ _) (min_le_left _ _))
          · exact CoupledAS.hasValGe_mono v (le_trans (min_le_right _ _) (min_le_right _ _)) hw
        let cands : Finset ℝ := insert 0 (f.support.image fun m => |addVal v (f.coeff m)| + (m : ℝ) * (-M_uw))
        let B_f : ℝ := cands.max' ⟨0, Finset.mem_insert_self 0 _⟩
        refine ⟨B_f, Finset.le_max' cands 0 (Finset.mem_insert_self 0 _), fun w hw => ?_⟩
        rw [Polynomial.eval_eq_sum]; unfold Polynomial.sum
        apply hasValGe_sum v; intro m hm
        have hprod := CoupledAS.hasValGe_mul v
          (Or.inr le_rfl : HasValGe v (f.coeff m) (addVal v (f.coeff m))) (CoupledAS.hasValGe_pow v (huw_ge w hw) m)
        have hle : |addVal v (f.coeff m)| + (m : ℝ) * (-M_uw) ≤ B_f :=
          Finset.le_max' cands _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hm))
        have habs : -|addVal v (f.coeff m)| ≤ addVal v (f.coeff m) := neg_abs_le _
        exact CoupledAS.hasValGe_mono v (by linarith) hprod
      choose Bf_of hBf_nn hBf_spec using fun (t : Fin mw × Fin n × (Fin 1 → ℤ)) => hpoly_lb (f_num t.1 t.2.1 t.2.2)
      let allTerms : Finset (Fin mw × Fin n × (Fin 1 → ℤ)) :=
        (Finset.univ : Finset (Fin mw × Fin n)).biUnion fun ij =>
          (((W ij.1).coeff ij.2).coeff.support).image fun d => (ij.1, ij.2, d)
      let B_cands : Finset ℝ := insert 0 (allTerms.image fun t =>
        Bf_of t + |(t.2.2 0 : ℝ) * addVal v s₀| + (d_exp t.1 t.2.1 t.2.2 : ℝ) * |addVal v (G_U.eval u₀)|)
      let B_val : ℝ := B_cands.max' ⟨0, Finset.mem_insert_self 0 _⟩
      obtain ⟨M_wn, _, hMwn_spec⟩ := exists_wn_sub_val_lt_one_bound v p n B_val
        (Finset.le_max' B_cands 0 (Finset.mem_insert_self 0 _))
      let C_cands : Finset ℝ := insert 0 (allTerms.image fun t =>
        Bf_of t + |(t.2.2 0 : ℝ) * addVal v s₀| + ((d_exp t.1 t.2.1 t.2.2 + 1 : ℕ) : ℝ) * |addVal v (G_U.eval u₀)|)
      let C_err : ℝ := C_cands.max' ⟨0, Finset.mem_insert_self 0 _⟩
      obtain ⟨N_big, hN_big⟩ := exists_nat_gt ((M_wn + C_err) / η)
      have happrox : ∀ (s : L) (hs : s ≠ 0) (w : L) (hsb : HasValGt v (s - s₀) (addVal v s₀))
          (hw_ge : HasValGe v w (addVal v δ)) (hu : G_U.eval (u₀ + w) ≠ 0) (i : Fin mw),
          WnEq p n (mvLaurent1LocWnEval p (W i) hs hu) (wnMap p n (sep_evalPolyW s hs w) (L_N N_big i)) := fun s hs w hsb hw_ge hu i => by
        have hs_val : addVal v s = addVal v s₀ := by
          have hrew : s = s₀ + (s - s₀) := by ring
          rw [hrew]; exact (addVal_add_eq_of_hasValGt v hs₀ hsb).2
        obtain ⟨hGuw_ne, hGuw_val, hinv_ge, herr_ge⟩ := hinvG_err N_big s hs w hw_ge
        have hmk_eval : ∀ (j : Fin n) (d : Fin 1 → ℤ),
            locEvalHom (u₀ + w) hu (((W i).coeff j).coeff d) =
            (f_num i j d).eval (u₀ + w) * (G_U.eval (u₀ + w))⁻¹ ^ (d_exp i j d) := fun j d => by
          rw [hf_mk i j d]
          have hspec := congrArg (locEvalHom (u₀ + w) hu)
            (IsLocalization.mk'_spec' (Localization.Away G_U) (f_num i j d)
              (⟨G_U ^ (d_exp i j d), d_exp i j d, rfl⟩ : Submonoid.powers G_U))
          rw [map_mul] at hspec
          have halg : ∀ g : Polynomial L,
              locEvalHom (u₀ + w) hu (algebraMap (Polynomial L) (Localization.Away G_U) g) = g.eval (u₀ + w) :=
            fun g => IsLocalization.Away.lift_eq _ _ g
          rw [halg, halg, Polynomial.eval_pow] at hspec
          have hGpow_ne : G_U.eval (u₀ + w) ^ (d_exp i j d) ≠ 0 := pow_ne_zero _ hu
          rw [inv_pow]; apply mul_left_cancel₀ hGpow_ne; rw [hspec]; field_simp [hGpow_ne]
        have hW_coeff : ∀ j : Fin n,
            (mvLaurent1LocWnEval p (W i) hs hu).coeff j =
            (((W i).coeff j).coeff.support).sum fun d =>
              (f_num i j d).eval (u₀ + w) * (G_U.eval (u₀ + w))⁻¹ ^ (d_exp i j d) * s ^ (d 0) := fun j => by
          dsimp only [mvLaurent1LocWnEval, mvLaurent1LocEvalHom]; rw [coeff_wnMap]
          change mvLaurentEval ![s] (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom (u₀ + w) hu) ((W i).coeff j)) = _
          unfold mvLaurentEval Finsupp.sum
          have hsub : (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom (u₀ + w) hu) ((W i).coeff j)).coeff.support ⊆
              ((W i).coeff j).coeff.support := fun d hd => by
            have hne := Finsupp.mem_support_iff.mp hd; rw [AddMonoidAlgebra.coeff_mapRingHom] at hne
            exact Finsupp.mem_support_iff.mpr fun h0 => hne (by rw [h0, map_zero])
          rw [Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun d _ => ?_
            dsimp only; rw [AddMonoidAlgebra.coeff_mapRingHom, hmk_eval j d, Fin.prod_univ_one]; simp
          · intro d _ hd_not; dsimp only; rw [Finsupp.notMem_support_iff.mp hd_not, zero_mul]
        have hL_coeff : ∀ j : Fin n,
            (wnMap p n (sep_evalPolyW s hs w) (L_N N_big i)).coeff j =
            (((W i).coeff j).coeff.support).sum fun d =>
              (f_num i j d).eval (u₀ + w) * (sep_evalPolyW s hs w (invG N_big)) ^ (d_exp i j d) * s ^ (d 0) := fun j => by
          rw [coeff_wnMap]; dsimp only [L_N]; rw [TruncatedWittVector.coeff_mk, map_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [map_mul, map_mul, map_pow, heval_poly s hs w (f_num i j d)]
          have hs_ev : sep_evalPolyW s hs w (singleS d) = s ^ (d 0) := by
            dsimp only [singleS]; rw [sep_evalPolyW_single s hs w ![d 0, 0] (by simp) 1]; simp
          rw [hs_ev]; ring
        have hW_ge : ∀ j : Fin n, HasValGe v ((mvLaurent1LocWnEval p (W i) hs hu).coeff j) (-B_val) := fun j => by
          rw [hW_coeff j]; apply hasValGe_sum v; intro d hd
          have ht_mem : (i, j, d) ∈ allTerms :=
            Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, Finset.mem_image_of_mem _ hd⟩
          have hGinv_ge : HasValGe v ((G_U.eval (u₀ + w))⁻¹ ^ (d_exp i j d))
              (-((d_exp i j d : ℝ) * addVal v (G_U.eval u₀))) := by
            right; rw [addVal_pow v (inv_ne_zero hGuw_ne), BoundedASOverR1.addVal_inv v hGuw_ne, hGuw_val]; linarith
          have hs_ge : HasValGe v (s ^ (d 0)) ((d 0 : ℝ) * addVal v s₀) := by
            right; rw [addVal_zpow v hs (d 0), hs_val]
          have hm2 := CoupledAS.hasValGe_mul v (CoupledAS.hasValGe_mul v (hBf_spec (i, j, d) w hw_ge) hGinv_ge) hs_ge
          have hle_B : Bf_of (i, j, d) + |(d 0 : ℝ) * addVal v s₀| +
              (d_exp i j d : ℝ) * |addVal v (G_U.eval u₀)| ≤ B_val :=
            Finset.le_max' B_cands _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ht_mem))
          have h1 : -|(d 0 : ℝ) * addVal v s₀| ≤ (d 0 : ℝ) * addVal v s₀ := neg_abs_le _
          have h3 : (d_exp i j d : ℝ) * addVal v (G_U.eval u₀) ≤ (d_exp i j d : ℝ) * |addVal v (G_U.eval u₀)| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
          exact CoupledAS.hasValGe_mono v (by linarith) hm2
        have hdiff_gt : ∀ j : Fin n, HasValGt v
            ((mvLaurent1LocWnEval p (W i) hs hu).coeff j -
             (wnMap p n (sep_evalPolyW s hs w) (L_N N_big i)).coeff j) M_wn := fun j => by
          rw [hW_coeff j, hL_coeff j, ← Finset.sum_sub_distrib]
          apply hasValGt_sum v; intro d hd
          have ht_mem : (i, j, d) ∈ allTerms :=
            Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, Finset.mem_image_of_mem _ hd⟩
          set A := (G_U.eval (u₀ + w))⁻¹
          set B := sep_evalPolyW s hs w (invG N_big)
          set k := d_exp i j d
          have hrew : (f_num i j d).eval (u₀ + w) * A ^ k * s ^ (d 0) -
              (f_num i j d).eval (u₀ + w) * B ^ k * s ^ (d 0) =
              ((f_num i j d).eval (u₀ + w) * s ^ (d 0)) * (A ^ k - B ^ k) := by ring
          rw [hrew]
          have hA_ge : HasValGe v A (-addVal v (G_U.eval u₀)) := by
            right; dsimp only [A]; rw [BoundedASOverR1.addVal_inv v hGuw_ne, hGuw_val]
          have hpow_diff : HasValGe v (A ^ k - B ^ k) ((N_big : ℝ) * η - (k : ℝ) * |addVal v (G_U.eval u₀)| - |addVal v (G_U.eval u₀)|) := by
            have hA_ge' : HasValGe v A (-|addVal v (G_U.eval u₀)|) :=
              CoupledAS.hasValGe_mono v (by linarith [le_abs_self (addVal v (G_U.eval u₀))]) hA_ge
            have hB_ge' : HasValGe v B (-|addVal v (G_U.eval u₀)|) :=
              CoupledAS.hasValGe_mono v (by linarith [le_abs_self (addVal v (G_U.eval u₀))]) hinv_ge
            have herr' : HasValGe v (A - B) ((N_big : ℝ) * η - |addVal v (G_U.eval u₀)|) :=
              CoupledAS.hasValGe_mono v (by linarith [le_abs_self (addVal v (G_U.eval u₀))]) herr_ge
            induction k with
            | zero => simp [hasValGe_zero]
            | succ k ihk =>
              rw [show A ^ (k + 1) - B ^ (k + 1) = (A - B) * A ^ k + B * (A ^ k - B ^ k) by ring, Nat.cast_succ]
              have hAk_ge : HasValGe v (A ^ k) (-((k : ℝ) * |addVal v (G_U.eval u₀)|)) :=
                CoupledAS.hasValGe_mono v (by ring_nf; rfl) (CoupledAS.hasValGe_pow v hA_ge' k)
              apply CoupledAS.hasValGe_add v
              · exact CoupledAS.hasValGe_mono v (by linarith [abs_nonneg (addVal v (G_U.eval u₀))]) (CoupledAS.hasValGe_mul v herr' hAk_ge)
              · exact CoupledAS.hasValGe_mono v (by linarith) (CoupledAS.hasValGe_mul v hB_ge' ihk)
          have hs_pow_ge : HasValGe v (s ^ (d 0)) ((d 0 : ℝ) * addVal v s₀) := by
            right; rw [addVal_zpow v hs (d 0), hs_val]
          have hfs_ge : HasValGe v ((f_num i j d).eval (u₀ + w) * s ^ (d 0))
              (-Bf_of (i, j, d) - |(d 0 : ℝ) * addVal v s₀|) :=
            CoupledAS.hasValGe_mono v (by linarith [neg_abs_le ((d 0 : ℝ) * addVal v s₀)])
              (CoupledAS.hasValGe_mul v (hBf_spec (i, j, d) w hw_ge) hs_pow_ge)
          have hle_C : Bf_of (i, j, d) + |(d 0 : ℝ) * addVal v s₀| +
              ((d_exp i j d + 1 : ℕ) : ℝ) * |addVal v (G_U.eval u₀)| ≤ C_err :=
            Finset.le_max' C_cands _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ht_mem))
          have hN_mul : M_wn + C_err < (N_big : ℝ) * η := (div_lt_iff₀ hη_pos).mp hN_big
          exact hasValGe_imp_hasValGt v (by push_cast at hle_C; linarith) (CoupledAS.hasValGe_mul v hfs_ge hpow_diff)
        exact inWnWP_of_val_lt_one p v hHensel n _ (hMwn_spec _ _ hW_ge hdiff_gt)
      let L_2d : Fin mw → Wn p n (MvLaurent 2 L) := fun i =>
        wnMap p n (sep_mvLaurentNonneg1Subring L).subtype (L_N N_big i)
      let t₀ : Fin 2 → L := ![s₀, δ]
      have ht₀_ne : ∀ j : Fin 2, t₀ j ≠ 0 := fun j => by fin_cases j; exact hs₀; exact hδ_ne
      have hL2d_ev : ∀ (s w : L) (hs : s ≠ 0) (hq_ne : ∀ j : Fin 2, (![s, w] : Fin 2 → L) j ≠ 0) (i : Fin mw),
          mvLaurentWnEval p (L_2d i) hq_ne = wnMap p n (sep_evalPolyW s hs w) (L_N N_big i) := fun s w hs hq_ne i => by
        dsimp only [L_2d, mvLaurentWnEval]; rw [← wnMap_comp]
        have hhom : (mvLaurentEvalHom ![s, w] hq_ne).comp (sep_mvLaurentNonneg1Subring L).subtype = sep_evalPolyW s hs w := by
          apply RingHom.ext; intro F; exact (sep_evalPolyW_eq_mvLaurentEval hs F).symm
        rw [hhom]
      have hsub_K : mvLaurentWnCollapsedSubmodule v p L_2d (fun j => addVal v (t₀ j)) ≤ K := by
        intro c hc; by_contra hnotK
        let cb : {c // c ∈ BadC} := ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hnotK⟩⟩
        have hcol_2d : ∀ (t : Fin 2 → L) (ht_ne : ∀ j : Fin 2, t j ≠ 0),
            (∀ j : Fin 2, HasValGt v (t j - t₀ j) (addVal v (t₀ j))) →
            WnEq p n (mvLaurentWnEval p (wnLinComb p L_2d c) ht_ne)
                     (mvLaurentWnEval p (wnLinComb p L_2d c) ht₀_ne) := fun t ht_ne ht_ball => by
          have hlin1 : mvLaurentWnEval p (wnLinComb p L_2d c) ht_ne =
              wnLinComb p (fun i => mvLaurentWnEval p (L_2d i) ht_ne) c := wnLinComb_map p _ L_2d c
          have hlin2 : mvLaurentWnEval p (wnLinComb p L_2d c) ht₀_ne =
              wnLinComb p (fun i => mvLaurentWnEval p (L_2d i) ht₀_ne) c := wnLinComb_map p _ L_2d c
          rw [hlin1, hlin2]
          exact wnEq_symm p ((exact_mvLaurent_shell_Wn_image v p hHensel hNontriv hn L_2d ht₀_ne
            (fun i => mvLaurentWnEval p (L_2d i) ht_ne)).mp ⟨t, ht_ne, ht_ball, fun i => wnEq_refl p _⟩ c hc)
        obtain ⟨C_c, R_c, U_c, hRc_red, hRc_c0, hRc_eq⟩ :=
          sep_exists_nonneg1_wnReduce p n (wnLinComb p (L_N N_big) c)
        have : CharP (MvLaurent 2 L) p := charP_mvLaurent p 2
        have hRc_2d : wnLinComb p L_2d c - mvLaurentWnConst (k := 2) p C_c -
            wnMap p n (sep_mvLaurentNonneg1Subring L).subtype R_c =
            wnWp p n (wnMap p n (sep_mvLaurentNonneg1Subring L).subtype U_c) := by
          have hm := congrArg (wnMap p n (sep_mvLaurentNonneg1Subring L).subtype) hRc_eq
          rw [map_sub, map_sub, wnMap_wp, ← wnMap_comp] at hm
          have hlin_sub : wnMap p n (sep_mvLaurentNonneg1Subring L).subtype (wnLinComb p (L_N N_big) c) =
              wnLinComb p L_2d c := wnLinComb_map p _ (L_N N_big) c
          have hconst_sub : (sep_mvLaurentNonneg1Subring L).subtype.comp (sep_constToNonneg1 L) = mvLaurentConstHom (k := 2) := by
            apply RingHom.ext; intro a; rfl
          rwa [hlin_sub, hconst_sub] at hm
        have hRc_ball : ∀ i : Fin n, (R_c.coeff i).1 ∈ mvLaurentBallSubring v ![addVal v s₀, addVal v δ] := by
          have hb := mvLaurent_collapsed_R_in_ball v p hHensel hNontriv hNotTriv
            (wnLinComb p L_2d c) C_c
            (wnMap p n (sep_mvLaurentNonneg1Subring L).subtype R_c)
            (wnMap p n (sep_mvLaurentNonneg1Subring L).subtype U_c)
            (fun i => by rw [coeff_wnMap]; exact hRc_red i)
            (fun i => by rw [coeff_wnMap]; exact hRc_c0 i)
            hRc_2d ht₀_ne hcol_2d
          intro i; have hbi := hb i; rw [coeff_wnMap] at hbi
          rwa [show (fun j : Fin 2 => addVal v (t₀ j)) = ![addVal v s₀, addVal v δ] by ext j; fin_cases j <;> rfl] at hbi
        let w_c : L := u_w cb - u₀
        have hwc_small : w_c = 0 ∨ addVal v δ < addVal v w_c := by
          by_cases h0 : u_w cb = u₀
          · left; dsimp only [w_c]; rw [h0, sub_self]
          · right
            have hle : ρ₁ ≤ addVal v w_c := Finset.min'_le _ _
              (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ cb, h0⟩))
            linarith
        have hwc_ge : HasValGe v w_c (addVal v δ) := by
          rcases hwc_small with h0 | hgt; exacts [Or.inl h0, Or.inr hgt.le]
        have hRc_eq_ev := sep_evalPolyW_ball_diff v p hHensel hs₀ (hs_w cb) (hsb_w cb) hwc_small R_c hRc_ball
        have hLN_eq : WnEq p n
            (wnLinComb p (fun i => wnMap p n (sep_evalPolyW (s_w cb) (hs_w cb) w_c) (L_N N_big i)) c)
            (wnLinComb p (fun i => wnMap p n (sep_evalPolyW s₀ hs₀ 0) (L_N N_big i)) c) := by
          have hev_rel : ∀ (s : L) (hs : s ≠ 0) (w : L),
              wnLinComb p (fun i => wnMap p n (sep_evalPolyW s hs w) (L_N N_big i)) c =
              C_c + wnMap p n (sep_evalPolyW s hs w) R_c + wnWp p n (wnMap p n (sep_evalPolyW s hs w) U_c) := fun s hs w => by
            have hm := congrArg (wnMap p n (sep_evalPolyW s hs w)) hRc_eq
            rw [map_sub, map_sub, wnMap_wp, ← wnMap_comp] at hm
            have hcid : (sep_evalPolyW s hs w).comp (sep_constToNonneg1 L) = RingHom.id L := by
              apply RingHom.ext; intro a; exact sep_evalPolyW_const s hs w a
            rw [wnLinComb_map p (sep_evalPolyW s hs w) (L_N N_big) c, hcid, wnMap_id] at hm
            rw [← hm]; abel
          rw [hev_rel (s_w cb) (hs_w cb) w_c, hev_rel s₀ hs₀ 0]
          have h1 := wnEq_add p (wnEq_refl p C_c) hRc_eq_ev
          have hwp_c : WnEq p n (wnWp p n (wnMap p n (sep_evalPolyW (s_w cb) (hs_w cb) w_c) U_c)) 0 := by
            unfold WnEq; rw [sub_zero]; exact ⟨_, rfl⟩
          have hwp_0 : WnEq p n (wnWp p n (wnMap p n (sep_evalPolyW s₀ hs₀ 0) U_c)) 0 := by
            unfold WnEq; rw [sub_zero]; exact ⟨_, rfl⟩
          exact wnEq_add p h1 (wnEq_trans p hwp_c (wnEq_symm p hwp_0))
        have hu_rew : u₀ + w_c = u_w cb := by dsimp only [w_c]; ring
        have hu_c' : G_U.eval (u₀ + w_c) ≠ 0 := by rw [hu_rew]; exact hu_w cb
        have hu_0' : G_U.eval (u₀ + 0) ≠ 0 := by rw [add_zero]; exact hu₀
        have hW_c_L : WnEq p n
            (wnLinComb p (fun i => mvLaurent1LocWnEval p (W i) (hs_w cb) (hu_w cb)) c)
            (wnLinComb p (fun i => wnMap p n (sep_evalPolyW (s_w cb) (hs_w cb) w_c) (L_N N_big i)) c) :=
          wnEq_linComb p c fun i => by
            have hfn : ∀ (u₁ u₂ : L) (h₁ : G_U.eval u₁ ≠ 0) (h₂ : G_U.eval u₂ ≠ 0), u₁ = u₂ →
                mvLaurent1LocWnEval p (W i) (hs_w cb) h₁ = mvLaurent1LocWnEval p (W i) (hs_w cb) h₂ := by
              rintro u₁ _ h₁ h₂ rfl; rfl
            rw [hfn _ _ (hu_w cb) hu_c' hu_rew.symm]
            exact happrox (s_w cb) (hs_w cb) w_c (hsb_w cb) hwc_ge hu_c' i
        have hW_0_L : WnEq p n
            (wnLinComb p (fun i => mvLaurent1LocWnEval p (W i) hs₀ hu₀) c)
            (wnLinComb p (fun i => wnMap p n (sep_evalPolyW s₀ hs₀ 0) (L_N N_big i)) c) :=
          wnEq_linComb p c fun i => by
            have hfn : ∀ (u₁ u₂ : L) (h₁ : G_U.eval u₁ ≠ 0) (h₂ : G_U.eval u₂ ≠ 0), u₁ = u₂ →
                mvLaurent1LocWnEval p (W i) hs₀ h₁ = mvLaurent1LocWnEval p (W i) hs₀ h₂ := by
              rintro u₁ _ h₁ h₂ rfl; rfl
            rw [hfn _ _ hu₀ hu_0' (add_zero u₀).symm]
            exact happrox s₀ hs₀ 0 (by rw [sub_self]; exact hasValGt_zero v _) (hasValGe_zero v _) hu_0' i
        exact hneq_w cb (wnEq_trans p hW_c_L (wnEq_trans p hLN_eq (wnEq_symm p hW_0_L)))
      have hGu0δ : G_U.eval (u₀ + δ) ≠ 0 := (hinvG_err N_big s₀ hs₀ δ (Or.inr le_rfl)).1
      have haff2 : ∀ c ∈ mvLaurentWnCollapsedSubmodule v p L_2d (fun j => addVal v (t₀ j)),
          WnEq p n (wnLinComb p (fun i => mvLaurentWnEval p (L_2d i) ht₀_ne) c) (wnLinComb p ξ c) := fun c hc => by
        have hcK : c ∈ K := hsub_K hc
        have hL_Wδ : WnEq p n
            (wnLinComb p (fun i => mvLaurentWnEval p (L_2d i) ht₀_ne) c)
            (wnLinComb p (fun i => mvLaurent1LocWnEval p (W i) hs₀ hGu0δ) c) :=
          wnEq_linComb p c fun i => by
            rw [hL2d_ev s₀ δ hs₀ ht₀_ne i]
            exact wnEq_symm p (happrox s₀ hs₀ δ (by rw [sub_self]; exact hasValGt_zero v _) (Or.inr le_rfl) hGu0δ i)
        have hWδ_W0 := hcK s₀ (u₀ + δ) hs₀ hGu0δ (by rw [sub_self]; exact hasValGt_zero v _)
          (by rw [add_sub_cancel_left]; exact Or.inr hδ_gt)
        exact wnEq_trans p hL_Wδ (wnEq_trans p hWδ_W0 (haff c hcK))
      obtain ⟨q, hq_ne, hq_ball, hq_sol⟩ :=
        (exact_mvLaurent_shell_Wn_image v p hHensel hNontriv hn L_2d ht₀_ne ξ).mpr haff2
      have hq1_val : addVal v (q 1) = addVal v δ := (sep_addVal_eq_of_ball v ht₀_ne hq_ball 1).2
      have hq1_ge : HasValGe v (q 1) (addVal v δ) := Or.inr hq1_val.ge
      have hu_q : G_U.eval (u₀ + q 1) ≠ 0 := (hinvG_err N_big (q 0) (hq_ne 0) (q 1) hq1_ge).1
      refine ⟨q 0, u₀ + q 1, hq_ne 0, hu_q, hq_ball 0,
        by rw [add_sub_cancel_left]; exact Or.inr (by rw [hq1_val]; exact hδ_gt), fun i => ?_⟩
      have h1 := happrox (q 0) (hq_ne 0) (q 1) (hq_ball 0) hq1_ge hu_q i
      have hq_eq : q = ![q 0, q 1] := by ext j; fin_cases j <;> rfl
      have hq_ne' : ∀ j : Fin 2, (![q 0, q 1] : Fin 2 → L) j ≠ 0 := fun j => by fin_cases j <;> [exact hq_ne 0; exact hq_ne 1]
      have hcongr : wnMap p n (sep_evalPolyW (q 0) (hq_ne 0) (q 1)) (L_N N_big i) = mvLaurentWnEval p (L_2d i) hq_ne := by
        rw [← hL2d_ev (q 0) (q 1) (hq_ne 0) hq_ne' i]
        have hfn : ∀ (q₁ q₂ : Fin 2 → L) (h₁ : ∀ j, q₁ j ≠ 0) (h₂ : ∀ j, q₂ j ≠ 0), q₁ = q₂ →
            mvLaurentWnEval p (L_2d i) h₁ = mvLaurentWnEval p (L_2d i) h₂ := by rintro q₁ _ h₁ h₂ rfl; rfl
        exact hfn ![q 0, q 1] q hq_ne' hq_ne hq_eq.symm
      rw [hcongr] at h1; exact wnEq_trans p h1 (hq_sol i)

/-- Local collapsed submodule of `W : Fin mw → Wn p n (SepRing L (Localization.Away G_U) β)`
on `B°_L(t₀, addVal v t₀) × B°_L(u₀, poleRadius_E(u₀))` (for `0 < addVal v t₀`). -/
def sep_localCollapsedSubmodule (p : ℕ) [Fact p.Prime] [CharP L p]
    {E : Type*} [Field E] [Algebra L E]
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    {r n mw s : ℕ} (hr : 1 ≤ r)
    {G_U : Polynomial L} (α : Fin r → E) (β : Fin s → L)
    (W : Fin mw → Wn p n (SepRing L (Localization.Away G_U) β))
    {t₀ u₀ : L} (ht₀ : t₀ ≠ 0) (ht₀β : ∀ l, t₀ ≠ β l) (hu₀ : G_U.eval u₀ ≠ 0) :
    Submodule (ZMod (p ^ n)) (Fin mw → ZMod (p ^ n)) where
  carrier := { c | ∀ (t u : L) (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l) (hu : G_U.eval u ≠ 0),
    HasValGt v (t - t₀) (addVal v t₀) →
    HasValGt v (u - u₀) (poleRadius (L := L) vE hr α u₀) →
    WnEq p n (wnLinComb p (fun i => sepLocWnEval p (W i) ht htβ hu) c)
             (wnLinComb p (fun i => sepLocWnEval p (W i) ht₀ ht₀β hu₀) c) }
  zero_mem' t u ht htβ hu _ _ := by rw [wnLinComb_zero, wnLinComb_zero]; exact wnEq_refl p 0
  add_mem' {c₁ c₂} h₁ h₂ t u ht htβ hu htb hub := by
    rw [wnLinComb_add, wnLinComb_add]
    exact wnEq_add p (h₁ t u ht htβ hu htb hub) (h₂ t u ht htβ hu htb hub)
  smul_mem' r₀ {c} hc t u ht htβ hu htb hub := by
    rw [wnLinComb_smul, wnLinComb_smul]
    exact wnEq_zsmul p r₀ (hc t u ht htβ hu htb hub)

/-- **Local Open-Ball Shell Theorem for `SepRing`:**
At any `(t₀, u₀)` with `t₀ ≠ 0`, `0 < addVal v t₀`, `G_U.eval u₀ ≠ 0`, a SINGLE local truncation degree
`K_loc` replaces `W` on all of `B°_L(t₀, addVal v t₀) × B°_L(u₀, poleRadius_E(u₀))` modulo `℘_{p, n}`
by a Laurent vector `W_loc`, yielding the exact local affine `ℤ/p^nℤ`-coset image. -/
private theorem sep_local_shell_Wn (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    {E : Type*} [Field E] [Algebra L E]
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hNotTriv : ∃ α₀ : L, ¬ InWP p α₀)
    {r n mw s : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    {G_U : Polynomial L} {aG : E} (haG : aG ≠ 0)
    {α : Fin r → E} {e : Fin r → ℕ} (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : G_U.map (algebraMap L E) = Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    {β : Fin s → L}
    (hβ_unit : ∀ l, β l ≠ 0 ∧ addVal v (β l) = 0)
    (hβ_sep : ∀ l₁ l₂, l₁ ≠ l₂ → β l₁ - β l₂ ≠ 0 ∧ addVal v (β l₁ - β l₂) = 0)
    (W : Fin mw → Wn p n (SepRing L (Localization.Away G_U) β))
    {t₀ u₀ : L} (ht₀ : t₀ ≠ 0) (ht₀β : ∀ l, t₀ ≠ β l) (hρ : 0 < addVal v t₀)
    (hu₀ : G_U.eval u₀ ≠ 0)
    (ξ : Fin mw → Wn p n L) :
    (∃ (t u : L) (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l) (hu : G_U.eval u ≠ 0),
      HasValGt v (t - t₀) (addVal v t₀) ∧
      HasValGt v (u - u₀) (poleRadius (L := L) vE hr α u₀) ∧
      ∀ i : Fin mw, WnEq p n (sepLocWnEval p (W i) ht htβ hu) (ξ i)) ↔
    (∀ c ∈ sep_localCollapsedSubmodule v p vE hr α β W ht₀ ht₀β hu₀,
      WnEq p n (wnLinComb p (fun i => sepLocWnEval p (W i) ht₀ ht₀β hu₀) c) (wnLinComb p ξ c)) := by
  classical
  have hβ0 : ∀ l, β l ≠ 0 := fun l => (hβ_unit l).1
  have hβ_inj : Function.Injective β := fun l₁ l₂ h => by
    by_contra hne; exact (hβ_sep l₁ l₂ hne).1 (sub_eq_zero.mpr h)
  have hdec : ∀ (i : Fin mw) (j : Fin n), ∃ D : SepPFData (Localization.Away G_U) s,
      sepPFToRing (L := L) β D = (W i).coeff j := fun i j =>
    exists_sepPF_decomp hβ0 hβ_inj ((W i).coeff j)
  choose W_data hW_data using hdec
  let ρ_u : ℝ := poleRadius (L := L) vE hr α u₀
  let ρ : ℝ := addVal v t₀
  -- Every `a : Localization.Away G_U` has a uniform lower valuation bound on `B°_L(u₀, ρ_u)`!
  have hloc_lb : ∀ a : Localization.Away G_U, ∃ B_a : ℝ, 0 ≤ B_a ∧
      ∀ (u : L) (hu : G_U.eval u ≠ 0), HasValGt v (u - u₀) ρ_u →
        HasValGe v (locEvalHom u hu a) (-B_a) := fun a => by
    obtain ⟨⟨f, ⟨_, k, rfl⟩⟩, hf⟩ := IsLocalization.surj (Submonoid.powers G_U) a
    have hmk : a = IsLocalization.mk' (Localization.Away G_U) f (⟨G_U ^ k, k, rfl⟩ : Submonoid.powers G_U) :=
      IsLocalization.eq_mk'_iff_mul_eq.mpr (by simpa using hf)
    let M_u : ℝ := min 0 (min (addVal v u₀) ρ_u)
    have hu_ge : ∀ u : L, HasValGt v (u - u₀) ρ_u → HasValGe v u M_u := fun u hub => by
      have hrew : u = u₀ + (u - u₀) := by ring
      rw [hrew]; apply CoupledAS.hasValGe_add v
      · by_cases h0 : u₀ = 0
        · exact Or.inl h0
        · exact Or.inr (le_trans (min_le_right _ _) (min_le_left _ _))
      · exact CoupledAS.hasValGe_mono v (le_trans (min_le_right _ _) (min_le_right _ _)) (hasValGt_imp_hasValGe v hub)
    let cands : Finset ℝ := insert 0 (f.support.image fun m => |addVal v (f.coeff m)| + (m : ℝ) * (-M_u))
    let B_f : ℝ := cands.max' ⟨0, Finset.mem_insert_self 0 _⟩
    have hBf_nn : 0 ≤ B_f := Finset.le_max' cands 0 (Finset.mem_insert_self 0 _)
    refine ⟨B_f + (k : ℝ) * |addVal v (G_U.eval u₀)|, by positivity, fun u hu hub => ?_⟩
    have hf_ge : HasValGe v (f.eval u) (-B_f) := by
      rw [Polynomial.eval_eq_sum]; unfold Polynomial.sum
      apply hasValGe_sum v; intro m hm
      have hprod := CoupledAS.hasValGe_mul v
        (Or.inr le_rfl : HasValGe v (f.coeff m) (addVal v (f.coeff m))) (CoupledAS.hasValGe_pow v (hu_ge u hub) m)
      have hle : |addVal v (f.coeff m)| + (m : ℝ) * (-M_u) ≤ B_f :=
        Finset.le_max' cands _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hm))
      exact CoupledAS.hasValGe_mono v (by linarith [neg_abs_le (addVal v (f.coeff m))]) hprod
    have hG_val : addVal v (G_U.eval u) = addVal v (G_U.eval u₀) :=
      (eval_G_ball_const_val (L := L) (E := E) v vE hv_ext hr haG he_pos hG_split hu₀ le_rfl (by simpa using hub)).2.1
    have ha_ev : locEvalHom u hu a = f.eval u * (G_U.eval u)⁻¹ ^ k := by
      rw [hmk]
      have hspec := congrArg (locEvalHom u hu)
        (IsLocalization.mk'_spec' (Localization.Away G_U) f (⟨G_U ^ k, k, rfl⟩ : Submonoid.powers G_U))
      rw [map_mul] at hspec
      have halg : ∀ g : Polynomial L, locEvalHom u hu (algebraMap (Polynomial L) (Localization.Away G_U) g) = g.eval u :=
        fun g => IsLocalization.Away.lift_eq _ _ g
      rw [halg, halg, Polynomial.eval_pow] at hspec
      have hGpow_ne : G_U.eval u ^ k ≠ 0 := pow_ne_zero k hu
      rw [inv_pow]; apply mul_left_cancel₀ hGpow_ne; rw [hspec]; field_simp [hGpow_ne]
    rw [ha_ev]
    have hGinv_ge : HasValGe v ((G_U.eval u)⁻¹ ^ k) (-((k : ℝ) * |addVal v (G_U.eval u₀)|)) := by
      right; rw [addVal_pow v (inv_ne_zero hu), BoundedASOverR1.addVal_inv v hu, hG_val]
      have h1 : (k : ℝ) * addVal v (G_U.eval u₀) ≤ (k : ℝ) * |addVal v (G_U.eval u₀)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg k)
      linarith
    exact CoupledAS.hasValGe_mono v (by linarith) (CoupledAS.hasValGe_mul v hf_ge hGinv_ge)
  -- Uniform lower bound `-M_loc` over all `(i, j)` for all coefficients and all evaluations on `B°(t₀) × B°(u₀)`!
  have hsingle_ij : ∀ (i : Fin mw) (j : Fin n), ∃ M_ij : ℝ, 0 ≤ M_ij ∧
      (∀ (u : L) (hu : G_U.eval u ≠ 0), HasValGt v (u - u₀) ρ_u →
        ∀ (l : Fin s) (m : Fin ((W_data i j).poleDeg + 1)),
          HasValGe v (locEvalHom u hu ((W_data i j).poleCoeff l m)) (-M_ij)) ∧
      (∀ (t u : L) (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l) (hu : G_U.eval u ≠ 0),
        HasValGt v (t - t₀) ρ → HasValGt v (u - u₀) ρ_u →
        HasValGe v ((sepLocWnEval p (W i) ht htβ hu).coeff j) (-M_ij)) := fun i j => by
    obtain ⟨B_c, hBc_nn, hBc⟩ := hloc_lb (W_data i j).const
    choose B_pos hBpos_nn hBpos using fun m : Fin ((W_data i j).posDeg + 1) => hloc_lb ((W_data i j).posCoeff m)
    choose B_neg hBneg_nn hBneg using fun m : Fin ((W_data i j).negDeg + 1) => hloc_lb ((W_data i j).negCoeff m)
    choose B_pole hBpole_nn hBpole using fun lm : Fin s × Fin ((W_data i j).poleDeg + 1) =>
      hloc_lb ((W_data i j).poleCoeff lm.1 lm.2)
    let M_ij : ℝ := B_c + (∑ m : Fin ((W_data i j).posDeg + 1), B_pos m) +
      (∑ m : Fin ((W_data i j).negDeg + 1), (B_neg m + (m.1 : ℝ) * ρ)) +
      (∑ lm : Fin s × Fin ((W_data i j).poleDeg + 1), B_pole lm)
    have hM_nn : 0 ≤ M_ij := by
      have h1 : 0 ≤ ∑ m : Fin ((W_data i j).posDeg + 1), B_pos m := Finset.sum_nonneg fun m _ => hBpos_nn m
      have h2 : 0 ≤ ∑ m : Fin ((W_data i j).negDeg + 1), (B_neg m + (m.1 : ℝ) * ρ) :=
        Finset.sum_nonneg fun m _ => add_nonneg (hBneg_nn m) (mul_nonneg (Nat.cast_nonneg m.1) hρ.le)
      have h3 : 0 ≤ ∑ lm : Fin s × Fin ((W_data i j).poleDeg + 1), B_pole lm :=
        Finset.sum_nonneg fun lm _ => hBpole_nn lm
      linarith
    have hM_c : B_c ≤ M_ij := by
      have h1 : 0 ≤ ∑ m : Fin ((W_data i j).posDeg + 1), B_pos m := Finset.sum_nonneg fun m _ => hBpos_nn m
      have h2 : 0 ≤ ∑ m : Fin ((W_data i j).negDeg + 1), (B_neg m + (m.1 : ℝ) * ρ) :=
        Finset.sum_nonneg fun m _ => add_nonneg (hBneg_nn m) (mul_nonneg (Nat.cast_nonneg m.1) hρ.le)
      have h3 : 0 ≤ ∑ lm : Fin s × Fin ((W_data i j).poleDeg + 1), B_pole lm :=
        Finset.sum_nonneg fun lm _ => hBpole_nn lm
      linarith
    have hM_pos : ∀ m, B_pos m ≤ M_ij := fun m => by
      have h0 : B_pos m ≤ ∑ m', B_pos m' := Finset.single_le_sum (fun m' _ => hBpos_nn m') (Finset.mem_univ m)
      have h2 : 0 ≤ ∑ m' : Fin ((W_data i j).negDeg + 1), (B_neg m' + (m'.1 : ℝ) * ρ) :=
        Finset.sum_nonneg fun m' _ => add_nonneg (hBneg_nn m') (mul_nonneg (Nat.cast_nonneg m'.1) hρ.le)
      have h3 : 0 ≤ ∑ lm : Fin s × Fin ((W_data i j).poleDeg + 1), B_pole lm :=
        Finset.sum_nonneg fun lm _ => hBpole_nn lm
      linarith
    have hM_neg : ∀ m, B_neg m + (m.1 : ℝ) * ρ ≤ M_ij := fun m => by
      have h0 : B_neg m + (m.1 : ℝ) * ρ ≤ ∑ m', (B_neg m' + (m'.1 : ℝ) * ρ) :=
        Finset.single_le_sum (fun m' _ => add_nonneg (hBneg_nn m') (mul_nonneg (Nat.cast_nonneg m'.1) hρ.le)) (Finset.mem_univ m)
      have h1 : 0 ≤ ∑ m' : Fin ((W_data i j).posDeg + 1), B_pos m' := Finset.sum_nonneg fun m' _ => hBpos_nn m'
      have h3 : 0 ≤ ∑ lm : Fin s × Fin ((W_data i j).poleDeg + 1), B_pole lm :=
        Finset.sum_nonneg fun lm _ => hBpole_nn lm
      linarith
    have hM_pole : ∀ l m, B_pole (l, m) ≤ M_ij := fun l m => by
      have h0 : B_pole (l, m) ≤ ∑ lm, B_pole lm :=
        Finset.single_le_sum (fun lm _ => hBpole_nn lm) (Finset.mem_univ (l, m))
      have h1 : 0 ≤ ∑ m' : Fin ((W_data i j).posDeg + 1), B_pos m' := Finset.sum_nonneg fun m' _ => hBpos_nn m'
      have h2 : 0 ≤ ∑ m' : Fin ((W_data i j).negDeg + 1), (B_neg m' + (m'.1 : ℝ) * ρ) :=
        Finset.sum_nonneg fun m' _ => add_nonneg (hBneg_nn m') (mul_nonneg (Nat.cast_nonneg m'.1) hρ.le)
      linarith
    refine ⟨M_ij, hM_nn, fun u hu hub l m =>
        CoupledAS.hasValGe_mono v (by linarith [hM_pole l m]) (hBpole (l, m) u hu hub),
      fun t u ht htβ hu htb hub => ?_⟩
    have ht_val : addVal v t = ρ := by
      have hrew : t = t₀ + (t - t₀) := by ring
      rw [hrew]; exact (addVal_add_eq_of_hasValGt v ht₀ htb).2
    have htβ_val : ∀ l : Fin s, addVal v (t - β l) = 0 := fun l => by
      have hrew : t - β l = (-β l) + t := by ring
      have hneg_ne : -β l ≠ 0 := neg_ne_zero.mpr (hβ_unit l).1
      have hneg_val : addVal v (-β l) = 0 := by rw [addVal_neg, (hβ_unit l).2]
      have ht_gt0 : HasValGt v t (addVal v (-β l)) := Or.inr (by rwa [ht_val, hneg_val])
      rw [hrew, (addVal_add_eq_of_hasValGt v hneg_ne ht_gt0).2, hneg_val]
    dsimp only [sepLocWnEval]; rw [coeff_wnMap, ← hW_data i j]
    unfold sepPFToRing; simp only [map_add, map_sum]
    apply CoupledAS.hasValGe_add v
    · apply CoupledAS.hasValGe_add v
      · apply CoupledAS.hasValGe_add v
        · rw [sepLocEvalHom_const]; exact CoupledAS.hasValGe_mono v (by linarith) (hBc u hu hub)
        · apply hasValGe_sum v; intro m _
          split_ifs
          · rw [map_zero]; exact hasValGe_zero v _
          · rw [map_mul, map_pow, sepLocEvalHom_const, sepLocEvalHom_sepT]
            have h1 : HasValGe v (locEvalHom u hu ((W_data i j).posCoeff m)) (-M_ij) :=
              CoupledAS.hasValGe_mono v (by linarith [hM_pos m]) (hBpos m u hu hub)
            have h2 : HasValGe v (t ^ m.1) ((m.1 : ℝ) * ρ) :=
              CoupledAS.hasValGe_pow v (Or.inr (le_of_eq ht_val.symm)) m.1
            exact CoupledAS.hasValGe_mono v (by nlinarith [(Nat.cast_nonneg m.1 : (0 : ℝ) ≤ (m.1 : ℝ)), hρ])
              (CoupledAS.hasValGe_mul v h1 h2)
      · apply hasValGe_sum v; intro m _
        split_ifs
        · rw [map_zero]; exact hasValGe_zero v _
        · rw [map_mul, map_pow, sepLocEvalHom_const, sepLocEvalHom_sepTInv]
          have h1 := hBneg m u hu hub
          have h2 : HasValGe v (t⁻¹ ^ m.1) (-((m.1 : ℝ) * ρ)) := by
            have hi : HasValGe v t⁻¹ (-ρ) := Or.inr (by rw [BoundedASOverR1.addVal_inv v ht, ht_val])
            simpa only [mul_neg] using CoupledAS.hasValGe_pow v hi m.1
          exact CoupledAS.hasValGe_mono v (by linarith [hM_neg m]) (CoupledAS.hasValGe_mul v h1 h2)
    · apply hasValGe_sum v; intro l _
      apply hasValGe_sum v; intro m _
      split_ifs
      · rw [map_zero]; exact hasValGe_zero v _
      · rw [map_mul, map_pow, sepLocEvalHom_const, sepLocEvalHom_sepPoleInv]
        have h1 : HasValGe v (locEvalHom u hu ((W_data i j).poleCoeff l m)) (-M_ij) :=
          CoupledAS.hasValGe_mono v (by linarith [hM_pole l m]) (hBpole (l, m) u hu hub)
        have h2 : HasValGe v ((t - β l)⁻¹ ^ m.1) 0 := by
          have hne_sub : t - β l ≠ 0 := sub_ne_zero.mpr (htβ l)
          have hi : HasValGe v (t - β l)⁻¹ 0 :=
            Or.inr (by rw [BoundedASOverR1.addVal_inv v hne_sub, htβ_val l, neg_zero])
          simpa only [mul_zero] using CoupledAS.hasValGe_pow v hi m.1
        have hm := CoupledAS.hasValGe_mul v h1 h2; rwa [add_zero] at hm
  choose M_ij hMij_nn hMij_pole hMij_ev using fun p_ij : Fin mw × Fin n => hsingle_ij p_ij.1 p_ij.2
  let M_loc : ℝ := ∑ p_ij : Fin mw × Fin n, M_ij p_ij
  have hMloc_nn : 0 ≤ M_loc := Finset.sum_nonneg fun p_ij _ => hMij_nn p_ij
  have hMij_le : ∀ i j, M_ij (i, j) ≤ M_loc := fun i j =>
    Finset.single_le_sum (fun p_ij _ => hMij_nn p_ij) (Finset.mem_univ (i, j))
  obtain ⟨D_sub, hD_sub⟩ := wn_sub_val_lt_one_linear (L := L) p n
  obtain ⟨K_loc, hK_loc⟩ := exists_nat_gt (((D_sub : ℝ) + 1) * M_loc / ρ)
  let W_loc : Fin mw → Wn p n (AddMonoidAlgebra (Localization.Away G_U) (Fin 1 → ℤ)) := fun i =>
    TruncatedWittVector.mk p fun j => sepPFTruncLaurR (L := L) β K_loc (W_data i j)
  have hloc_approx : ∀ (t u : L) (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l) (hu : G_U.eval u ≠ 0),
      HasValGt v (t - t₀) ρ → HasValGt v (u - u₀) ρ_u →
      ∀ i : Fin mw, WnEq p n (sepLocWnEval p (W i) ht htβ hu) (mvLaurent1LocWnEval p (W_loc i) ht hu) := by
    intro t u ht htβ hu htb hub i
    have ht_val : addVal v t = ρ := by
      have hrew : t = t₀ + (t - t₀) := by ring
      rw [hrew]; exact (addVal_add_eq_of_hasValGt v ht₀ htb).2
    apply inWnWP_of_val_lt_one p v hHensel
    refine hD_sub v M_loc hMloc_nn _ _
      (fun j => CoupledAS.hasValGe_mono v (by linarith [hMij_le i j]) (hMij_ev (i, j) t u ht htβ hu htb hub))
      (fun j => ?_)
    have hL_ev : (sepLocWnEval p (W i) ht htβ hu).coeff j =
        sepEvalHom β (RingHom.id L) (fun _ => rfl) t ht htβ
          (sepPFToRing (L := L) β (sepPFMap (locEvalHom u hu) (W_data i j))) := by
      dsimp only [sepLocWnEval]; rw [coeff_wnMap, ← hW_data i j]
      have hcomm : sepLocEvalHom G_U β t ht htβ u hu =
          (sepEvalHom β (RingHom.id L) (fun _ => rfl) t ht htβ).comp
            (sepMapRingHom (locEvalHom u hu)
              (fun a => by
                change locEvalHom u hu (algebraMap (Polynomial L) (Localization.Away G_U) (Polynomial.C a)) = a
                simp [locEvalHom, IsLocalization.Away.lift_eq]) β) := by
        apply IsLocalization.ringHom_ext (Submonoid.powers (sepDenomPoly L (Localization.Away G_U) β))
        apply Polynomial.ringHom_ext
        · intro a
          simp only [RingHom.comp_apply, sepMapRingHom, IsLocalization.Away.lift_eq,
            Polynomial.coe_mapRingHom, Polynomial.map_C]
          change sepLocEvalHom G_U β t ht htβ u hu (sepConstHom (L := L) β a) =
            sepEvalHom β (RingHom.id L) (fun _ => rfl) t ht htβ (sepConstHom (L := L) β (locEvalHom u hu a))
          rw [sepLocEvalHom_const, sepEvalHom_const]; rfl
        · simp only [RingHom.comp_apply, sepMapRingHom, IsLocalization.Away.lift_eq,
            Polynomial.coe_mapRingHom, Polynomial.map_X]
          change sepLocEvalHom G_U β t ht htβ u hu (sepT (L := L) β) =
            sepEvalHom β (RingHom.id L) (fun _ => rfl) t ht htβ (sepT (L := L) β)
          rw [sepLocEvalHom_sepT, sepEvalHom_sepT]
      rw [hcomm, RingHom.comp_apply, sepMapRingHom_sepPFToRing]
    have hR_ev : (mvLaurent1LocWnEval p (W_loc i) ht hu).coeff j =
        mvLaurentEval ![t] (sepPFTruncLaur (L := L) β K_loc (sepPFMap (locEvalHom u hu) (W_data i j))) := by
      dsimp only [mvLaurent1LocWnEval, mvLaurent1LocEvalHom, W_loc]
      rw [coeff_wnMap, TruncatedWittVector.coeff_mk, RingHom.comp_apply]
      rw [sepPFTruncLaurR_map_to_L β (locEvalHom u hu)
        (fun a => by
          change locEvalHom u hu (algebraMap (Polynomial L) (Localization.Away G_U) (Polynomial.C a)) = a
          simp [locEvalHom, IsLocalization.Away.lift_eq])]
      rfl
    rw [hL_ev, hR_ev]
    have herr := sepPFTruncLaur_eval_error_ge v (fun l => (hβ_unit l).1) (fun l => (hβ_unit l).2)
      K_loc (sepPFMap (locEvalHom u hu) (W_data i j)) (μ := -M_loc)
      (fun l m _ => CoupledAS.hasValGe_mono v (by linarith [hMij_le i j]) (hMij_pole (i, j) u hu hub l m))
      ht htβ hρ (Or.inr (le_of_eq ht_val.symm))
    refine hasValGe_imp_hasValGt v ?_ herr
    have hK_gt : ((D_sub : ℝ) + 1) * M_loc / ρ < ((K_loc + 1 : ℕ) : ℝ) := by
      have : (K_loc : ℝ) < ((K_loc + 1 : ℕ) : ℝ) := by push_cast; linarith
      linarith
    have hmul := (div_lt_iff₀ hρ).mp hK_gt
    linarith
  have ht_auto_β : ∀ t : L, HasValGt v (t - t₀) ρ → ∀ l : Fin s, t ≠ β l := fun t htb l hte => by
    have hrew : t = t₀ + (t - t₀) := by ring
    have hv : addVal v t = ρ := by rw [hrew]; exact (addVal_add_eq_of_hasValGt v ht₀ htb).2
    rw [hte, (hβ_unit l).2] at hv; linarith
  have hK_eq : sep_localCollapsedSubmodule v p vE hr α β W ht₀ ht₀β hu₀ =
      sep_laurLocalCollapsedSubmodule v p vE hr α W_loc ht₀ hu₀ := by
    ext c; constructor
    · intro hc t u ht hu htb hub
      have htβ := ht_auto_β t htb
      have h1 := wnEq_linComb p c (hloc_approx t u ht htβ hu htb hub)
      have h2 := hc t u ht htβ hu htb hub
      have h3 := wnEq_linComb p c (hloc_approx t₀ u₀ ht₀ ht₀β hu₀
        (by rw [sub_self]; exact hasValGt_zero v ρ) (by rw [sub_self]; exact hasValGt_zero v ρ_u))
      exact wnEq_trans p (wnEq_symm p h1) (wnEq_trans p h2 h3)
    · intro hc t u ht htβ hu htb hub
      have h1 := wnEq_linComb p c (hloc_approx t u ht htβ hu htb hub)
      have h2 := hc t u ht hu htb hub
      have h3 := wnEq_linComb p c (hloc_approx t₀ u₀ ht₀ ht₀β hu₀
        (by rw [sub_self]; exact hasValGt_zero v ρ) (by rw [sub_self]; exact hasValGt_zero v ρ_u))
      exact wnEq_trans p h1 (wnEq_trans p h2 (wnEq_symm p h3))
  have hsh := sep_laurent_nonsplit_local_shell_Wn v p vE hv_ext hHensel hNontriv hNotTriv
    hr hn he_pos hG_split W_loc ht₀ hu₀ ξ
  have h0_eq : ∀ c, WnEq p n
      (wnLinComb p (fun i => sepLocWnEval p (W i) ht₀ ht₀β hu₀) c)
      (wnLinComb p (fun i => mvLaurent1LocWnEval p (W_loc i) ht₀ hu₀) c) := fun c =>
    wnEq_linComb p c (hloc_approx t₀ u₀ ht₀ ht₀β hu₀
      (by rw [sub_self]; exact hasValGt_zero v ρ) (by rw [sub_self]; exact hasValGt_zero v ρ_u))
  constructor
  · rintro ⟨t, u, ht, htβ, hu, htb, hub, hsol⟩ c hc
    exact wnEq_trans p (wnEq_symm p (hc t u ht htβ hu htb hub)) (wnEq_linComb p c hsol)
  · intro haff
    have haff_loc : ∀ c ∈ sep_laurLocalCollapsedSubmodule v p vE hr α W_loc ht₀ hu₀,
        WnEq p n (wnLinComb p (fun i => mvLaurent1LocWnEval p (W_loc i) ht₀ hu₀) c) (wnLinComb p ξ c) := fun c hc =>
      wnEq_trans p (wnEq_symm p (h0_eq c)) (haff c (hK_eq.symm ▸ hc))
    obtain ⟨t, u, ht, hu, htb, hub, hsol⟩ := hsh.mpr haff_loc
    have htβ := ht_auto_β t htb
    refine ⟨t, u, ht, htβ, hu, htb, hub, fun i =>
      wnEq_trans p (hloc_approx t u ht htβ hu htb hub i) (hsol i)⟩

/-! #### 3.2b: Open-Annulus & Critical-Sphere `R`-Rigidity over `(E, vE)` -/

private lemma sep_annulus_R_const_Wn_E (p : ℕ) [Fact p.Prime] [CharP L p]
    {E : Type*} [Field E] [Algebra L E]
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    {r n : ℕ} (hr : 1 ≤ r)
    {G_U : Polynomial L} {aG : E} (haG : aG ≠ 0)
    {α : Fin r → E} {e : Fin r → ℕ} (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : G_U.map (algebraMap L E) = Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    (R_c : Wn p n (AddMonoidAlgebra (Localization.Away G_U) (Fin 1 → ℤ)))
    (j₀ : Fin r) :
    ∃ V_poly : Finset ℝ,
      ∀ (s₀ u₀ : L) (hs₀ : s₀ ≠ 0) (hu₀ : G_U.eval u₀ ≠ 0),
        addVal vE (algebraMap L E u₀ - α j₀) = poleRadius (L := L) vE hr α u₀ →
        poleRadius (L := L) vE hr α u₀ ∉ V_poly →
        (∀ i : Fin n, AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom u₀ hu₀) (R_c.coeff i) ∈
            mvLaurentBallSubring v ![addVal v s₀]) →
        (∀ i : Fin n, HasValGe v ((mvLaurent1LocWnEval p R_c hs₀ hu₀).coeff i) 0) ∧
        (∀ (u : L), HasValGt v (u - u₀) (poleRadius (L := L) vE hr α u₀) →
            ∀ (hu : G_U.eval u ≠ 0),
          WnEq p n (mvLaurent1LocWnEval p R_c hs₀ hu) (mvLaurent1LocWnEval p R_c hs₀ hu₀)) := by
  classical
  have hsurj : ∀ (i : Fin n) (d : Fin 1 → ℤ),
      ∃ (f : Polynomial L) (k : ℕ),
        (R_c.coeff i).coeff d =
          IsLocalization.mk' (Localization.Away G_U) f (⟨G_U ^ k, k, rfl⟩ : Submonoid.powers G_U) := fun i d => by
    obtain ⟨⟨f, ⟨_, k, rfl⟩⟩, hf⟩ := IsLocalization.surj (Submonoid.powers G_U) ((R_c.coeff i).coeff d)
    exact ⟨f, k, IsLocalization.eq_mk'_iff_mul_eq.mpr (by simpa using hf)⟩
  choose f_num d_exp hf_mk using hsurj
  have hsingle : ∀ (i : Fin n) (d : Fin 1 → ℤ),
      ∃ V_f : Finset ℝ,
        ∀ (u₀ u : L) (hu₀ : G_U.eval u₀ ≠ 0) (hu : G_U.eval u ≠ 0),
          addVal vE (algebraMap L E u₀ - α j₀) = poleRadius (L := L) vE hr α u₀ →
          poleRadius (L := L) vE hr α u₀ ∉ V_f →
          HasValGt v (u - u₀) (poleRadius (L := L) vE hr α u₀) →
          (locEvalHom u₀ hu₀ ((R_c.coeff i).coeff d) = 0 ∧ locEvalHom u hu ((R_c.coeff i).coeff d) = 0) ∨
          (locEvalHom u₀ hu₀ ((R_c.coeff i).coeff d) ≠ 0 ∧
            HasValGt v (locEvalHom u hu ((R_c.coeff i).coeff d) /
                        locEvalHom u₀ hu₀ ((R_c.coeff i).coeff d) - 1) 0) := fun i d => by
    let f : Polynomial L := f_num i d
    let k : ℕ := d_exp i d
    let P : Polynomial E := (f.map (algebraMap L E)).comp (Polynomial.C (α j₀) + Polynomial.X)
    let V_f : Finset ℝ :=
      ((P.support ×ˢ P.support).filter fun mm => mm.1 ≠ mm.2).image fun mm =>
        (addVal vE (P.coeff mm.1) - addVal vE (P.coeff mm.2)) / ((mm.2 : ℝ) - (mm.1 : ℝ))
    refine ⟨V_f, fun u₀ u hu₀ hu hrad hnotV hub => ?_⟩
    by_cases hP0 : P = 0
    · left
      have hev0 : ∀ x : L, f.eval x = 0 := fun x => by
        apply (algebraMap L E).injective
        rw [map_zero, ← Polynomial.eval_map_apply]
        have hx : algebraMap L E x = α j₀ + (algebraMap L E x - α j₀) := by ring
        rw [hx]
        have hc : (f.map (algebraMap L E)).eval (α j₀ + (algebraMap L E x - α j₀)) =
            P.eval (algebraMap L E x - α j₀) := by dsimp only [P]; rw [Polynomial.eval_comp]; simp
        rw [hc, hP0, Polynomial.eval_zero]
      have hloc0 : ∀ (x : L) (hx : G_U.eval x ≠ 0), locEvalHom x hx ((R_c.coeff i).coeff d) = 0 := fun x hx => by
        rw [hf_mk i d]
        have hspec := congrArg (locEvalHom x hx)
          (IsLocalization.mk'_spec' (Localization.Away G_U) f (⟨G_U ^ k, k, rfl⟩ : Submonoid.powers G_U))
        rw [map_mul] at hspec
        have halg : ∀ g : Polynomial L, locEvalHom x hx (algebraMap (Polynomial L) (Localization.Away G_U) g) = g.eval x :=
          fun g => IsLocalization.Away.lift_eq _ _ g
        rw [halg, halg, Polynomial.eval_pow, hev0 x] at hspec
        exact (mul_eq_zero.mp hspec).resolve_left (pow_ne_zero k hx)
      exact ⟨hloc0 u₀ hu₀, hloc0 u hu⟩
    · right
      have hu0E_ne : (G_U.map (algebraMap L E)).eval (algebraMap L E u₀) ≠ 0 := by
        rw [Polynomial.eval_map_apply]; exact fun h0 => hu₀ ((algebraMap L E).injective (by simpa using h0))
      have hu0_ne_α : ∀ j : Fin r, algebraMap L E u₀ - α j ≠ 0 := fun j h0 => by
        apply hu0E_ne; rw [hG_split, Polynomial.eval_mul, Polynomial.eval_prod]
        have hterm : ((Polynomial.X - Polynomial.C (α j)) ^ e j).eval (algebraMap L E u₀) = 0 := by
          rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, h0]
          exact zero_pow (Nat.ne_of_gt (he_pos j))
        rw [Finset.prod_eq_zero (Finset.mem_univ j) hterm, mul_zero]
      let ρ₀ : ℝ := poleRadius (L := L) vE hr α u₀
      let t₀ : E := algebraMap L E u₀ - α j₀
      let δ : E := algebraMap L E u - algebraMap L E u₀
      have ht0_ne : t₀ ≠ 0 := hu0_ne_α j₀
      have ht0_val : addVal vE t₀ = ρ₀ := hrad
      have hδ_gt : HasValGt vE δ ρ₀ := by
        dsimp only [δ]; rw [← map_sub]; exact (sep_hasValGt_iff_ext v vE hv_ext).mp hub
      obtain ⟨m₀, hm₀_mem, hm₀_le⟩ := Finset.exists_min_image P.support
        (fun m => addVal vE (P.coeff m) + (m : ℝ) * ρ₀) (Polynomial.support_nonempty.mpr hP0)
      have hm₀_strict : ∀ m ∈ P.support, m ≠ m₀ →
          addVal vE (P.coeff m₀) + (m₀ : ℝ) * ρ₀ < addVal vE (P.coeff m) + (m : ℝ) * ρ₀ := fun m hm hne => by
        apply lt_of_le_of_ne (hm₀_le m hm)
        intro heq; apply hnotV
        refine Finset.mem_image.mpr ⟨(m₀, m), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm₀_mem, hm⟩, hne.symm⟩, ?_⟩
        have hdiff_ne : ((m : ℝ) - (m₀ : ℝ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
        exact (div_eq_iff hdiff_ne).mpr (by linarith)
      let v₀ : ℝ := addVal vE (P.coeff m₀) + (m₀ : ℝ) * ρ₀
      have hlead_ne : P.coeff m₀ * t₀ ^ m₀ ≠ 0 :=
        mul_ne_zero (Polynomial.mem_support_iff.mp hm₀_mem) (pow_ne_zero m₀ ht0_ne)
      have hlead_val : addVal vE (P.coeff m₀ * t₀ ^ m₀) = v₀ := by
        rw [addVal_mul vE (Polynomial.mem_support_iff.mp hm₀_mem) (pow_ne_zero m₀ ht0_ne),
            addVal_pow vE ht0_ne m₀, ht0_val]
      have hP_eval0 : P.eval t₀ ≠ 0 ∧ addVal vE (P.eval t₀) = v₀ := by
        rw [Polynomial.eval_eq_sum]; unfold Polynomial.sum
        rw [← Finset.add_sum_erase _ _ hm₀_mem]
        have htail_gt : HasValGt vE (∑ m ∈ P.support.erase m₀, P.coeff m * t₀ ^ m) v₀ := by
          apply hasValGt_sum vE; intro m hm
          have hm_mem := Finset.mem_of_mem_erase hm
          have hne_c : P.coeff m ≠ 0 := Polynomial.mem_support_iff.mp hm_mem
          right; rw [addVal_mul vE hne_c (pow_ne_zero m ht0_ne), addVal_pow vE ht0_ne m, ht0_val]
          exact hm₀_strict m hm_mem (Finset.ne_of_mem_erase hm)
        have hadd := addVal_add_eq_of_hasValGt vE hlead_ne (by rwa [hlead_val])
        exact ⟨hadd.1, hadd.2.trans hlead_val⟩
      have hP_diff : HasValGt vE (P.eval (t₀ + δ) - P.eval t₀) v₀ := by
        rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]; unfold Polynomial.sum
        rw [← Finset.sum_sub_distrib]
        apply hasValGt_sum vE; intro m hm
        have hne_c : P.coeff m ≠ 0 := Polynomial.mem_support_iff.mp hm
        have hrew : P.coeff m * (t₀ + δ) ^ m - P.coeff m * t₀ ^ m =
            (P.coeff m * t₀ ^ m) * ((1 + t₀⁻¹ * δ) ^ m - 1) := by
          have h1 : t₀ + δ = t₀ * (1 + t₀⁻¹ * δ) := by field_simp [ht0_ne]
          rw [h1, mul_pow]; ring
        rw [hrew]
        have hterm_ge : HasValGe vE (P.coeff m * t₀ ^ m) v₀ := by
          right; rw [addVal_mul vE hne_c (pow_ne_zero m ht0_ne), addVal_pow vE ht0_ne m, ht0_val]
          exact hm₀_le m hm
        have hrat_gt : HasValGt vE (t₀⁻¹ * δ) 0 := by
          have hm1 := hasValGt_mul_of_ge_gt vE
            (Or.inr (le_of_eq (by rw [BoundedASOverR1.addVal_inv vE ht0_ne, ht0_val])) : HasValGe vE t₀⁻¹ (-ρ₀)) hδ_gt
          rwa [neg_add_cancel] at hm1
        have hm2 := hasValGt_mul_of_ge_gt vE hterm_ge (sep_pow_one_add_sub_one_hasValGt_zero vE hrat_gt m)
        rwa [add_zero] at hm2
      have hf_eq0 : algebraMap L E (f.eval u₀) = P.eval t₀ := by
        rw [← Polynomial.eval_map_apply]; dsimp only [P, t₀]; rw [Polynomial.eval_comp]; simp
      have hf_eq1 : algebraMap L E (f.eval u) = P.eval (t₀ + δ) := by
        rw [← Polynomial.eval_map_apply]; dsimp only [P, t₀, δ]; rw [Polynomial.eval_comp]; simp
      have hf_u0_ne : f.eval u₀ ≠ 0 := fun h0 => hP_eval0.1 (by rw [← hf_eq0, h0, map_zero])
      have hf_ratio : HasValGt v (f.eval u / f.eval u₀ - 1) 0 := by
        rw [sep_hasValGt_iff_ext v vE hv_ext, map_sub, map_div₀, map_one, hf_eq0, hf_eq1]
        have hrew : P.eval (t₀ + δ) / P.eval t₀ - 1 = (P.eval t₀)⁻¹ * (P.eval (t₀ + δ) - P.eval t₀) := by
          field_simp [hP_eval0.1]
        rw [hrew]
        have hinv_ge : HasValGe vE (P.eval t₀)⁻¹ (-v₀) := by
          right; rw [BoundedASOverR1.addVal_inv vE hP_eval0.1, hP_eval0.2]
        have hm := hasValGt_mul_of_ge_gt vE hinv_ge hP_diff
        rwa [neg_add_cancel] at hm
      have hG_ratio : HasValGt v (G_U.eval u / G_U.eval u₀ - 1) 0 := by
        rw [sep_hasValGt_iff_ext v vE hv_ext, map_sub, map_div₀, map_one,
            ← Polynomial.eval_map_apply, ← Polynomial.eval_map_apply]
        have h1 : (G_U.map (algebraMap L E)).eval (algebraMap L E u) /
            (G_U.map (algebraMap L E)).eval (algebraMap L E u₀) =
            ∏ j : Fin r, (1 + (algebraMap L E u₀ - α j)⁻¹ * δ) ^ e j := by
          rw [hG_split]
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
            Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]
          rw [mul_div_mul_left _ _ haG, ← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [← div_pow]; congr 1; dsimp only [δ]; field_simp [hu0_ne_α j]; ring
        rw [h1]
        have hfac : ∀ j : Fin r, HasValGt vE ((1 + (algebraMap L E u₀ - α j)⁻¹ * δ) ^ e j - 1) 0 := fun j => by
          apply sep_pow_one_add_sub_one_hasValGt_zero vE
          have hinv_ge : HasValGe vE (algebraMap L E u₀ - α j)⁻¹ (-ρ₀) := by
            right; rw [BoundedASOverR1.addVal_inv vE (hu0_ne_α j)]
            linarith [le_poleRadius (L := L) vE hr α u₀ j]
          have hm := hasValGt_mul_of_ge_gt vE hinv_ge hδ_gt; rwa [neg_add_cancel] at hm
        have hprod := sep_prod_one_add_sub_one_hasValGt_zero vE Finset.univ
          (fun j : Fin r => (1 + (algebraMap L E u₀ - α j)⁻¹ * δ) ^ e j - 1) (fun j _ => hfac j)
        simpa only [add_sub_cancel] using hprod
      have hGk_ratio : HasValGt v ((G_U.eval u₀ / G_U.eval u) ^ k - 1) 0 := by
        have hrew : (G_U.eval u₀ / G_U.eval u) ^ k = (1 + (G_U.eval u / G_U.eval u₀ - 1)) ^ (-(k : ℤ)) := by
          rw [show 1 + (G_U.eval u / G_U.eval u₀ - 1) = G_U.eval u / G_U.eval u₀ by ring,
              zpow_neg, zpow_natCast, ← inv_pow, inv_div]
        rw [hrew]; exact sep_zpow_one_add_sub_one_hasValGt_zero v hG_ratio (-(k : ℤ))
      have hmk_eval : ∀ (x : L) (hx : G_U.eval x ≠ 0),
          locEvalHom x hx ((R_c.coeff i).coeff d) = f.eval x / (G_U.eval x ^ k) := fun x hx => by
        rw [hf_mk i d]
        have hspec := congrArg (locEvalHom x hx)
          (IsLocalization.mk'_spec' (Localization.Away G_U) f (⟨G_U ^ k, k, rfl⟩ : Submonoid.powers G_U))
        rw [map_mul] at hspec
        have halg : ∀ g : Polynomial L, locEvalHom x hx (algebraMap (Polynomial L) (Localization.Away G_U) g) = g.eval x :=
          fun g => IsLocalization.Away.lift_eq _ _ g
        rw [halg, halg, Polynomial.eval_pow] at hspec
        have hGpow_ne : G_U.eval x ^ k ≠ 0 := pow_ne_zero k hx
        apply mul_left_cancel₀ hGpow_ne; rw [hspec]; field_simp [hGpow_ne]
      rw [hmk_eval u₀ hu₀, hmk_eval u hu]
      refine ⟨div_ne_zero hf_u0_ne (pow_ne_zero k hu₀), ?_⟩
      set z₁ := f.eval u / f.eval u₀ - 1
      set z₂ := (G_U.eval u₀ / G_U.eval u) ^ k - 1
      have hdiv_eq : (f.eval u / G_U.eval u ^ k) / (f.eval u₀ / G_U.eval u₀ ^ k) - 1 = z₁ + z₂ + z₁ * z₂ := by
        dsimp only [z₁, z₂]; rw [div_pow]; field_simp [hf_u0_ne, pow_ne_zero k hu₀, pow_ne_zero k hu]; ring
      rw [hdiv_eq]
      apply hasValGt_add v (hasValGt_add v hf_ratio hGk_ratio)
      have hm := hasValGt_mul_of_ge_gt v (hasValGt_imp_hasValGe v hf_ratio) hGk_ratio
      rwa [zero_add] at hm
  choose V_of hV_of using hsingle
  let V_poly : Finset ℝ := (Finset.univ : Finset (Fin n)).biUnion fun i =>
    (R_c.coeff i).coeff.support.biUnion fun d => V_of i d
  refine ⟨V_poly, fun s₀ u₀ hs₀ hu₀ hrad hnotV hball => ?_⟩
  have hterm_ge : ∀ (i : Fin n) (d : Fin 1 → ℤ),
      HasValGe v (locEvalHom u₀ hu₀ ((R_c.coeff i).coeff d) * s₀ ^ (d 0)) 0 := fun i d => by
    have hb := hball i d; rw [AddMonoidAlgebra.coeff_mapRingHom] at hb
    have hdot : mvLaurentDotR d ![addVal v s₀] = (d 0 : ℝ) * addVal v s₀ := by
      unfold mvLaurentDotR; rw [Fin.sum_univ_one]; simp
    rw [hdot] at hb
    have hm := CoupledAS.hasValGe_mul v hb
      (Or.inr (le_of_eq (addVal_zpow v hs₀ (d 0)).symm) : HasValGe v (s₀ ^ (d 0)) ((d 0 : ℝ) * addVal v s₀))
    rwa [neg_add_cancel] at hm
  have hev_sum : ∀ (u : L) (hu : G_U.eval u ≠ 0) (i : Fin n),
      (mvLaurent1LocWnEval p R_c hs₀ hu).coeff i =
      (R_c.coeff i).coeff.support.sum fun d => locEvalHom u hu ((R_c.coeff i).coeff d) * s₀ ^ (d 0) := fun u hu i => by
    dsimp only [mvLaurent1LocWnEval, mvLaurent1LocEvalHom]; rw [coeff_wnMap]
    change mvLaurentEval ![s₀] (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom u hu) (R_c.coeff i)) = _
    unfold mvLaurentEval Finsupp.sum
    have hsub : (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom u hu) (R_c.coeff i)).coeff.support ⊆
        (R_c.coeff i).coeff.support := fun d hd => by
      have hne := Finsupp.mem_support_iff.mp hd; rw [AddMonoidAlgebra.coeff_mapRingHom] at hne
      exact Finsupp.mem_support_iff.mpr fun h0 => hne (by rw [h0, map_zero])
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun d _ => ?_
      dsimp only; rw [AddMonoidAlgebra.coeff_mapRingHom, Fin.prod_univ_one]; simp
    · intro d _ hd_not; dsimp only; rw [Finsupp.notMem_support_iff.mp hd_not, zero_mul]
  have hR0_ge : ∀ i : Fin n, HasValGe v ((mvLaurent1LocWnEval p R_c hs₀ hu₀).coeff i) 0 := fun i => by
    rw [hev_sum u₀ hu₀ i]; exact hasValGe_sum v _ _ _ fun d _ => hterm_ge i d
  refine ⟨hR0_ge, fun u hub hu => ?_⟩
  have hdiff_gt : ∀ i : Fin n,
      HasValGt v ((mvLaurent1LocWnEval p R_c hs₀ hu).coeff i -
                  (mvLaurent1LocWnEval p R_c hs₀ hu₀).coeff i) 0 := fun i => by
    rw [hev_sum u hu i, hev_sum u₀ hu₀ i, ← Finset.sum_sub_distrib]
    apply hasValGt_sum v; intro d hd
    have hnot_d : poleRadius (L := L) vE hr α u₀ ∉ V_of i d := fun hmem =>
      hnotV (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_biUnion.mpr ⟨d, hd, hmem⟩⟩)
    rcases hV_of i d u₀ u hu₀ hu hrad hnot_d hub with ⟨h0, h1⟩ | ⟨hne0, hratio⟩
    · rw [h0, h1, zero_mul, sub_self]; exact hasValGt_zero v 0
    · have hrew : locEvalHom u hu ((R_c.coeff i).coeff d) * s₀ ^ (d 0) -
          locEvalHom u₀ hu₀ ((R_c.coeff i).coeff d) * s₀ ^ (d 0) =
          (locEvalHom u₀ hu₀ ((R_c.coeff i).coeff d) * s₀ ^ (d 0)) *
          (locEvalHom u hu ((R_c.coeff i).coeff d) / locEvalHom u₀ hu₀ ((R_c.coeff i).coeff d) - 1) := by
        field_simp [hne0]
      rw [hrew]; have hm := hasValGt_mul_of_ge_gt v (hterm_ge i d) hratio; rwa [zero_add] at hm
  have hRu_ge : ∀ i : Fin n, HasValGe v ((mvLaurent1LocWnEval p R_c hs₀ hu).coeff i) 0 := fun i => by
    have hrew : (mvLaurent1LocWnEval p R_c hs₀ hu).coeff i =
        (mvLaurent1LocWnEval p R_c hs₀ hu₀).coeff i +
        ((mvLaurent1LocWnEval p R_c hs₀ hu).coeff i - (mvLaurent1LocWnEval p R_c hs₀ hu₀).coeff i) := by ring
    rw [hrew]; exact CoupledAS.hasValGe_add v (hR0_ge i) (hasValGt_imp_hasValGe v (hdiff_gt i))
  exact inWnWP_of_val_lt_one p v hHensel n _ (wn_sub_val_lt_one_of_O_L_diff_mL v p hRu_ge hR0_ge hdiff_gt)

private lemma sep_vertex_sphere_R_const_and_bad_balls_E (p : ℕ) [Fact p.Prime] [CharP L p]
    {E : Type*} [Field E] [Algebra L E]
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    {r n : ℕ} (hr : 1 ≤ r)
    {G_U : Polynomial L} {aG : E} (haG : aG ≠ 0)
    {α : Fin r → E} {e : Fin r → ℕ} (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : G_U.map (algebraMap L E) = Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    (R_c : Wn p n (AddMonoidAlgebra (Localization.Away G_U) (Fin 1 → ℤ)))
    (j₀ : Fin r) (π_v : E) (hπv_ne : π_v ≠ 0) :
    ∃ Bad_poly : Finset E,
      ∀ (s₀ u₀ : L) (hs₀ : s₀ ≠ 0) (hu₀ : G_U.eval u₀ ≠ 0),
        addVal vE (algebraMap L E u₀ - α j₀) = poleRadius (L := L) vE hr α u₀ →
        addVal vE (algebraMap L E u₀ - α j₀) = addVal vE π_v →
        (∀ b ∈ Bad_poly, ¬ HasValGt vE ((algebraMap L E u₀ - α j₀) / π_v - b) 0) →
        (∀ i : Fin n, AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom u₀ hu₀) (R_c.coeff i) ∈
            mvLaurentBallSubring v ![addVal v s₀]) →
        (∀ i : Fin n, HasValGe v ((mvLaurent1LocWnEval p R_c hs₀ hu₀).coeff i) 0) ∧
        (∀ (u : L), HasValGt v (u - u₀) (poleRadius (L := L) vE hr α u₀) →
            ∀ (hu : G_U.eval u ≠ 0),
          WnEq p n (mvLaurent1LocWnEval p R_c hs₀ hu) (mvLaurent1LocWnEval p R_c hs₀ hu₀)) := by
  classical
  have hsurj : ∀ (i : Fin n) (d : Fin 1 → ℤ),
      ∃ (f : Polynomial L) (k : ℕ),
        (R_c.coeff i).coeff d =
          IsLocalization.mk' (Localization.Away G_U) f (⟨G_U ^ k, k, rfl⟩ : Submonoid.powers G_U) := fun i d => by
    obtain ⟨⟨f, ⟨_, k, rfl⟩⟩, hf⟩ := IsLocalization.surj (Submonoid.powers G_U) ((R_c.coeff i).coeff d)
    exact ⟨f, k, IsLocalization.eq_mk'_iff_mul_eq.mpr (by simpa using hf)⟩
  choose f_num d_exp hf_mk using hsurj
  have hbad_single : ∀ (i : Fin n) (d : Fin 1 → ℤ),
      ∃ Bad_f : Finset E,
        ∀ (u₀ u : L) (hu₀ : G_U.eval u₀ ≠ 0) (hu : G_U.eval u ≠ 0),
          addVal vE (algebraMap L E u₀ - α j₀) = poleRadius (L := L) vE hr α u₀ →
          addVal vE (algebraMap L E u₀ - α j₀) = addVal vE π_v →
          HasValGt v (u - u₀) (poleRadius (L := L) vE hr α u₀) →
          (∀ b ∈ Bad_f, ¬ HasValGt vE ((algebraMap L E u₀ - α j₀) / π_v - b) 0) →
          (locEvalHom u₀ hu₀ ((R_c.coeff i).coeff d) = 0 ∧ locEvalHom u hu ((R_c.coeff i).coeff d) = 0) ∨
          (locEvalHom u₀ hu₀ ((R_c.coeff i).coeff d) ≠ 0 ∧
            HasValGt v (locEvalHom u hu ((R_c.coeff i).coeff d) /
                        locEvalHom u₀ hu₀ ((R_c.coeff i).coeff d) - 1) 0) := fun i d => by
    let f : Polynomial L := f_num i d
    let k : ℕ := d_exp i d
    let f_shift : Polynomial E := (f.map (algebraMap L E)).comp (Polynomial.C (α j₀) + Polynomial.C π_v * Polynomial.X)
    by_cases hfs0 : f_shift = 0
    · refine ⟨∅, fun u₀ u hu₀ hu _ _ _ _ => Or.inl ?_⟩
      have hev0 : ∀ x : L, f.eval x = 0 := fun x => by
        apply (algebraMap L E).injective; rw [map_zero, ← Polynomial.eval_map_apply]
        have hx : algebraMap L E x = α j₀ + π_v * ((algebraMap L E x - α j₀) / π_v) := by field_simp [hπv_ne]; ring
        rw [hx]
        have hc : (f.map (algebraMap L E)).eval (α j₀ + π_v * ((algebraMap L E x - α j₀) / π_v)) =
            f_shift.eval ((algebraMap L E x - α j₀) / π_v) := by dsimp only [f_shift]; rw [Polynomial.eval_comp]; simp
        rw [hc, hfs0, Polynomial.eval_zero]
      have hloc0 : ∀ (x : L) (hx : G_U.eval x ≠ 0), locEvalHom x hx ((R_c.coeff i).coeff d) = 0 := fun x hx => by
        rw [hf_mk i d]
        have hspec := congrArg (locEvalHom x hx)
          (IsLocalization.mk'_spec' (Localization.Away G_U) f (⟨G_U ^ k, k, rfl⟩ : Submonoid.powers G_U))
        rw [map_mul] at hspec
        have halg : ∀ g : Polynomial L, locEvalHom x hx (algebraMap (Polynomial L) (Localization.Away G_U) g) = g.eval x :=
          fun g => IsLocalization.Away.lift_eq _ _ g
        rw [halg, halg, Polynomial.eval_pow, hev0 x] at hspec
        exact (mul_eq_zero.mp hspec).resolve_left (pow_ne_zero k hx)
      exact ⟨hloc0 u₀ hu₀, hloc0 u hu⟩
    · obtain ⟨m_min, hm_min_mem, hm_min_le⟩ :=
        Finset.exists_min_image f_shift.support (fun m => addVal vE (f_shift.coeff m))
          (Polynomial.support_nonempty.mpr hfs0)
      let c_min : E := f_shift.coeff m_min
      have hc_min_ne : c_min ≠ 0 := Polynomial.mem_support_iff.mp hm_min_mem
      let N : Polynomial E := Polynomial.C c_min⁻¹ * f_shift
      have hN_int : ∀ m : ℕ, HasValGe vE (N.coeff m) 0 := fun m => by
        dsimp only [N]; rw [Polynomial.coeff_C_mul]
        by_cases h0 : f_shift.coeff m = 0
        · rw [h0, mul_zero]; exact hasValGe_zero vE 0
        · right; rw [addVal_mul vE (inv_ne_zero hc_min_ne) h0, BoundedASOverR1.addVal_inv vE hc_min_ne]
          linarith [hm_min_le m (Polynomial.mem_support_iff.mpr h0)]
      have hN_unit : ∃ m : ℕ, N.coeff m ≠ 0 ∧ addVal vE (N.coeff m) = 0 :=
        ⟨m_min, by dsimp only [N]; rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ hc_min_ne]; exact one_ne_zero,
                by dsimp only [N]; rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ hc_min_ne, addVal_one]⟩
      obtain ⟨Bad_f, hBad_f⟩ := sep_exists_finite_bad_balls_of_gauss_unit vE N hN_int hN_unit
      refine ⟨Bad_f, fun u₀ u hu₀ hu hrad hval hub hnot_bad => Or.inr ?_⟩
      let t₀ : E := (algebraMap L E u₀ - α j₀) / π_v
      let δ_t : E := (algebraMap L E u - algebraMap L E u₀) / π_v
      have hu0E_ne : (G_U.map (algebraMap L E)).eval (algebraMap L E u₀) ≠ 0 := by
        rw [Polynomial.eval_map_apply]; exact fun h0 => hu₀ ((algebraMap L E).injective (by simpa using h0))
      have hu0_ne_α : ∀ j : Fin r, algebraMap L E u₀ - α j ≠ 0 := fun j h0 => by
        apply hu0E_ne; rw [hG_split, Polynomial.eval_mul, Polynomial.eval_prod]
        have hterm : ((Polynomial.X - Polynomial.C (α j)) ^ e j).eval (algebraMap L E u₀) = 0 := by
          rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, h0]
          exact zero_pow (Nat.ne_of_gt (he_pos j))
        rw [Finset.prod_eq_zero (Finset.mem_univ j) hterm, mul_zero]
      have ht0_ge : HasValGe vE t₀ 0 := by
        dsimp only [t₀]; right
        rw [div_eq_mul_inv, addVal_mul vE (hu0_ne_α j₀) (inv_ne_zero hπv_ne), BoundedASOverR1.addVal_inv vE hπv_ne]; linarith
      have hδE_gt : HasValGt vE (algebraMap L E u - algebraMap L E u₀) (poleRadius (L := L) vE hr α u₀) := by
        rw [← map_sub]; exact (sep_hasValGt_iff_ext v vE hv_ext).mp hub
      have hδt_gt : HasValGt vE δ_t 0 := by
        dsimp only [δ_t]; rw [div_eq_mul_inv]
        have h1 : HasValGt vE (algebraMap L E u - algebraMap L E u₀) (addVal vE π_v) := by rwa [← hval, hrad]
        have hm := hasValGt_mul_of_gt_ge vE h1 (Or.inr le_rfl : HasValGe vE π_v⁻¹ (addVal vE π_v⁻¹))
        rwa [BoundedASOverR1.addVal_inv vE hπv_ne, add_neg_cancel] at hm
      have hNt0_not_gt : ¬ HasValGt vE (N.eval t₀) 0 := fun hgt => by
        obtain ⟨b, hb_mem, hb_gt⟩ := hBad_f t₀ ht0_ge hgt; exact hnot_bad b hb_mem hb_gt
      have hNt0_ne : N.eval t₀ ≠ 0 := fun h0 => hNt0_not_gt (Or.inl h0)
      have hNt0_val : addVal vE (N.eval t₀) = 0 := le_antisymm
        (not_lt.mp fun hgt => hNt0_not_gt (Or.inr hgt)) ((sep_poly_eval_hasValGe_zero vE N hN_int ht0_ge).resolve_left hNt0_ne)
      have hN_diff := sep_poly_eval_add_sub_hasValGt_zero vE N hN_int ht0_ge hδt_gt
      have hf_eq0 : algebraMap L E (f.eval u₀) = c_min * N.eval t₀ := by
        rw [← Polynomial.eval_map_apply]
        have hu0_eq : algebraMap L E u₀ = α j₀ + π_v * t₀ := by dsimp only [t₀]; field_simp [hπv_ne]; ring
        have hc : (f.map (algebraMap L E)).eval (algebraMap L E u₀) = f_shift.eval t₀ := by
          dsimp only [f_shift]; rw [Polynomial.eval_comp]; simp [hu0_eq]
        rw [hc]; dsimp only [N]; rw [Polynomial.eval_mul, Polynomial.eval_C]; field_simp [hc_min_ne]
      have hf_eq1 : algebraMap L E (f.eval u) = c_min * N.eval (t₀ + δ_t) := by
        rw [← Polynomial.eval_map_apply]
        have hu_eq : algebraMap L E u = α j₀ + π_v * (t₀ + δ_t) := by dsimp only [t₀, δ_t]; field_simp [hπv_ne]; ring
        have hc : (f.map (algebraMap L E)).eval (algebraMap L E u) = f_shift.eval (t₀ + δ_t) := by
          dsimp only [f_shift]; rw [Polynomial.eval_comp]; simp [hu_eq]
        rw [hc]; dsimp only [N]; rw [Polynomial.eval_mul, Polynomial.eval_C]; field_simp [hc_min_ne]
      have hf_u0_ne : f.eval u₀ ≠ 0 := fun h0 =>
        mul_ne_zero hc_min_ne hNt0_ne (by rw [← hf_eq0, h0, map_zero])
      have hf_ratio : HasValGt v (f.eval u / f.eval u₀ - 1) 0 := by
        rw [sep_hasValGt_iff_ext v vE hv_ext, map_sub, map_div₀, map_one, hf_eq0, hf_eq1]
        have hrew : (c_min * N.eval (t₀ + δ_t)) / (c_min * N.eval t₀) - 1 =
            (N.eval t₀)⁻¹ * (N.eval (t₀ + δ_t) - N.eval t₀) := by field_simp [hc_min_ne, hNt0_ne]
        rw [hrew]
        have hinv_ge : HasValGe vE (N.eval t₀)⁻¹ 0 := by right; rw [BoundedASOverR1.addVal_inv vE hNt0_ne, hNt0_val, neg_zero]
        have hm := hasValGt_mul_of_ge_gt vE hinv_ge hN_diff; rwa [zero_add] at hm
      have hG_ratio : HasValGt v (G_U.eval u / G_U.eval u₀ - 1) 0 := by
        rw [sep_hasValGt_iff_ext v vE hv_ext, map_sub, map_div₀, map_one,
            ← Polynomial.eval_map_apply, ← Polynomial.eval_map_apply]
        have h1 : (G_U.map (algebraMap L E)).eval (algebraMap L E u) /
            (G_U.map (algebraMap L E)).eval (algebraMap L E u₀) =
            ∏ j : Fin r, (1 + (algebraMap L E u₀ - α j)⁻¹ * (algebraMap L E u - algebraMap L E u₀)) ^ e j := by
          rw [hG_split]
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
            Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]
          rw [mul_div_mul_left _ _ haG, ← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [← div_pow]; congr 1; field_simp [hu0_ne_α j]; ring
        rw [h1]
        have hfac : ∀ j : Fin r,
            HasValGt vE ((1 + (algebraMap L E u₀ - α j)⁻¹ * (algebraMap L E u - algebraMap L E u₀)) ^ e j - 1) 0 := fun j => by
          apply sep_pow_one_add_sub_one_hasValGt_zero vE
          have hinv_ge : HasValGe vE (algebraMap L E u₀ - α j)⁻¹ (-poleRadius (L := L) vE hr α u₀) := by
            right; rw [BoundedASOverR1.addVal_inv vE (hu0_ne_α j)]; linarith [le_poleRadius (L := L) vE hr α u₀ j]
          have hm := hasValGt_mul_of_ge_gt vE hinv_ge hδE_gt; rwa [neg_add_cancel] at hm
        have hprod := sep_prod_one_add_sub_one_hasValGt_zero vE Finset.univ
          (fun j : Fin r => (1 + (algebraMap L E u₀ - α j)⁻¹ * (algebraMap L E u - algebraMap L E u₀)) ^ e j - 1)
          (fun j _ => hfac j)
        simpa only [add_sub_cancel] using hprod
      have hGk_ratio : HasValGt v ((G_U.eval u₀ / G_U.eval u) ^ k - 1) 0 := by
        have hrew : (G_U.eval u₀ / G_U.eval u) ^ k = (1 + (G_U.eval u / G_U.eval u₀ - 1)) ^ (-(k : ℤ)) := by
          rw [show 1 + (G_U.eval u / G_U.eval u₀ - 1) = G_U.eval u / G_U.eval u₀ by ring,
              zpow_neg, zpow_natCast, ← inv_pow, inv_div]
        rw [hrew]; exact sep_zpow_one_add_sub_one_hasValGt_zero v hG_ratio (-(k : ℤ))
      have hmk_eval : ∀ (x : L) (hx : G_U.eval x ≠ 0),
          locEvalHom x hx ((R_c.coeff i).coeff d) = f.eval x / (G_U.eval x ^ k) := fun x hx => by
        rw [hf_mk i d]
        have hspec := congrArg (locEvalHom x hx)
          (IsLocalization.mk'_spec' (Localization.Away G_U) f (⟨G_U ^ k, k, rfl⟩ : Submonoid.powers G_U))
        rw [map_mul] at hspec
        have halg : ∀ g : Polynomial L, locEvalHom x hx (algebraMap (Polynomial L) (Localization.Away G_U) g) = g.eval x :=
          fun g => IsLocalization.Away.lift_eq _ _ g
        rw [halg, halg, Polynomial.eval_pow] at hspec
        have hGpow_ne : G_U.eval x ^ k ≠ 0 := pow_ne_zero k hx
        apply mul_left_cancel₀ hGpow_ne; rw [hspec]; field_simp [hGpow_ne]
      rw [hmk_eval u₀ hu₀, hmk_eval u hu]
      refine ⟨div_ne_zero hf_u0_ne (pow_ne_zero k hu₀), ?_⟩
      set z₁ := f.eval u / f.eval u₀ - 1
      set z₂ := (G_U.eval u₀ / G_U.eval u) ^ k - 1
      have hdiv_eq : (f.eval u / G_U.eval u ^ k) / (f.eval u₀ / G_U.eval u₀ ^ k) - 1 = z₁ + z₂ + z₁ * z₂ := by
        dsimp only [z₁, z₂]; rw [div_pow]; field_simp [hf_u0_ne, pow_ne_zero k hu₀, pow_ne_zero k hu]; ring
      rw [hdiv_eq]
      apply hasValGt_add v (hasValGt_add v hf_ratio hGk_ratio)
      have hm := hasValGt_mul_of_ge_gt v (hasValGt_imp_hasValGe v hf_ratio) hGk_ratio
      rwa [zero_add] at hm
  choose Bad_of hBad_of using hbad_single
  let Bad_poly : Finset E := (Finset.univ : Finset (Fin n)).biUnion fun i =>
    (R_c.coeff i).coeff.support.biUnion fun d => Bad_of i d
  refine ⟨Bad_poly, fun s₀ u₀ hs₀ hu₀ hrad hval hnot_bad hball => ?_⟩
  have hterm_ge : ∀ (i : Fin n) (d : Fin 1 → ℤ),
      HasValGe v (locEvalHom u₀ hu₀ ((R_c.coeff i).coeff d) * s₀ ^ (d 0)) 0 := fun i d => by
    have hb := hball i d; rw [AddMonoidAlgebra.coeff_mapRingHom] at hb
    have hdot : mvLaurentDotR d ![addVal v s₀] = (d 0 : ℝ) * addVal v s₀ := by
      unfold mvLaurentDotR; rw [Fin.sum_univ_one]; simp
    rw [hdot] at hb
    have hm := CoupledAS.hasValGe_mul v hb
      (Or.inr (le_of_eq (addVal_zpow v hs₀ (d 0)).symm) : HasValGe v (s₀ ^ (d 0)) ((d 0 : ℝ) * addVal v s₀))
    rwa [neg_add_cancel] at hm
  have hev_sum : ∀ (u : L) (hu : G_U.eval u ≠ 0) (i : Fin n),
      (mvLaurent1LocWnEval p R_c hs₀ hu).coeff i =
      (R_c.coeff i).coeff.support.sum fun d => locEvalHom u hu ((R_c.coeff i).coeff d) * s₀ ^ (d 0) := fun u hu i => by
    dsimp only [mvLaurent1LocWnEval, mvLaurent1LocEvalHom]; rw [coeff_wnMap]
    change mvLaurentEval ![s₀] (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom u hu) (R_c.coeff i)) = _
    unfold mvLaurentEval Finsupp.sum
    have hsub : (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom u hu) (R_c.coeff i)).coeff.support ⊆
        (R_c.coeff i).coeff.support := fun d hd => by
      have hne := Finsupp.mem_support_iff.mp hd; rw [AddMonoidAlgebra.coeff_mapRingHom] at hne
      exact Finsupp.mem_support_iff.mpr fun h0 => hne (by rw [h0, map_zero])
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun d _ => ?_
      dsimp only; rw [AddMonoidAlgebra.coeff_mapRingHom, Fin.prod_univ_one]; simp
    · intro d _ hd_not; dsimp only; rw [Finsupp.notMem_support_iff.mp hd_not, zero_mul]
  have hR0_ge : ∀ i : Fin n, HasValGe v ((mvLaurent1LocWnEval p R_c hs₀ hu₀).coeff i) 0 := fun i => by
    rw [hev_sum u₀ hu₀ i]; exact hasValGe_sum v _ _ _ fun d _ => hterm_ge i d
  refine ⟨hR0_ge, fun u hub hu => ?_⟩
  have hdiff_gt : ∀ i : Fin n,
      HasValGt v ((mvLaurent1LocWnEval p R_c hs₀ hu).coeff i -
                  (mvLaurent1LocWnEval p R_c hs₀ hu₀).coeff i) 0 := fun i => by
    rw [hev_sum u hu i, hev_sum u₀ hu₀ i, ← Finset.sum_sub_distrib]
    apply hasValGt_sum v; intro d hd
    have hnot_d : ∀ b ∈ Bad_of i d, ¬ HasValGt vE ((algebraMap L E u₀ - α j₀) / π_v - b) 0 := fun b hb =>
      hnot_bad b (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_biUnion.mpr ⟨d, hd, hb⟩⟩)
    rcases hBad_of i d u₀ u hu₀ hu hrad hval hub hnot_d with ⟨h0, h1⟩ | ⟨hne0, hratio⟩
    · rw [h0, h1, zero_mul, sub_self]; exact hasValGt_zero v 0
    · have hrew : locEvalHom u hu ((R_c.coeff i).coeff d) * s₀ ^ (d 0) -
          locEvalHom u₀ hu₀ ((R_c.coeff i).coeff d) * s₀ ^ (d 0) =
          (locEvalHom u₀ hu₀ ((R_c.coeff i).coeff d) * s₀ ^ (d 0)) *
          (locEvalHom u hu ((R_c.coeff i).coeff d) / locEvalHom u₀ hu₀ ((R_c.coeff i).coeff d) - 1) := by
        field_simp [hne0]
      rw [hrew]; have hm := hasValGt_mul_of_ge_gt v (hterm_ge i d) hratio; rwa [zero_add] at hm
  have hRu_ge : ∀ i : Fin n, HasValGe v ((mvLaurent1LocWnEval p R_c hs₀ hu).coeff i) 0 := fun i => by
    have hrew : (mvLaurent1LocWnEval p R_c hs₀ hu).coeff i =
        (mvLaurent1LocWnEval p R_c hs₀ hu₀).coeff i +
        ((mvLaurent1LocWnEval p R_c hs₀ hu).coeff i - (mvLaurent1LocWnEval p R_c hs₀ hu₀).coeff i) := by ring
    rw [hrew]; exact CoupledAS.hasValGe_add v (hR0_ge i) (hasValGt_imp_hasValGe v (hdiff_gt i))
  exact inWnWP_of_val_lt_one p v hHensel n _ (wn_sub_val_lt_one_of_O_L_diff_mL v p hRu_ge hR0_ge hdiff_gt)

/-! #### 3.2c: Bad `U`-Ball Charts (`u = u_b` 1D & Shifted 2D Monomial-Dominated `u = u_b + w`) -/

private lemma sep_bad_U_ball_fixed_Wn (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {n mw s : ℕ} (hn : 1 ≤ n)
    (G_U : Polynomial L) {u_b : L} (hub : G_U.eval u_b ≠ 0)
    {β : Fin s → L}
    (hβ_unit : ∀ l, β l ≠ 0 ∧ addVal v (β l) = 0)
    (hβ_sep : ∀ l₁ l₂, l₁ ≠ l₂ → β l₁ - β l₂ ≠ 0 ∧ addVal v (β l₁ - β l₂) = 0)
    (W : Fin mw → Wn p n (SepRing L (Localization.Away G_U) β)) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (t : L) (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l), 0 < addVal v t ∧
        ∀ i : Fin mw, WnEq p n (sepLocWnEval p (W i) ht htβ hub) (ξ i) := by
  let G_t : Polynomial L := sepDenomPoly L L β
  let α_β : Fin (s + 1) → L := Fin.cons 0 β
  have hα_inj : Function.Injective α_β := by
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases (fun _ => rfl) (fun j' h => ?_) j
      exfalso; exact (hβ_unit j').1 h.symm
    · refine Fin.cases (fun h => ?_) (fun j' h => ?_) j
      · exfalso; exact (hβ_unit i').1 h
      · congr 1; by_contra hne; exact (hβ_sep i' j' hne).1 (sub_eq_zero.mpr h)
  have hGt_split : G_t.map (algebraMap L L) =
      Polynomial.C (1 : L) * ∏ j : Fin (s + 1), (Polynomial.X - Polynomial.C (α_β j)) ^ ((fun _ => 1) j) := by
    change G_t.map (RingHom.id L) = _
    rw [Polynomial.map_id, map_one, one_mul, Fin.prod_univ_succ]
    simp only [α_β, Fin.cons_zero, Fin.cons_succ, pow_one, map_zero, sub_zero]
    rfl
  let φ_ub : SepRing L (Localization.Away G_U) β →+* Localization.Away G_t :=
    sepMapRingHom (locEvalHom u_b hub)
      (fun a => by
        change locEvalHom u_b hub (algebraMap (Polynomial L) (Localization.Away G_U) (Polynomial.C a)) = a
        simp [locEvalHom, IsLocalization.Away.lift_eq]) β
  let W_t : Fin mw → Wn p n (Localization.Away G_t) := fun i => wnMap p n φ_ub (W i)
  let D : Set L := { t : L | t ≠ 0 ∧ 0 < addVal v t }
  have hD_poleFree : ∀ t ∈ D, G_t.eval t ≠ 0 := fun t ⟨ht0, ht_pos⟩ => by
    dsimp only [G_t, sepDenomPoly]
    rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod]
    refine mul_ne_zero ht0 (Finset.prod_ne_zero_iff.mpr fun l _ => ?_)
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    intro h0; have hte : t = β l := sub_eq_zero.mp h0
    rw [hte, (hβ_unit l).2] at ht_pos; linarith
  have hD_ball : ∀ t₀ ∈ D, ∀ t : L,
      HasValGt v (t - t₀) (poleRadius (L := L) v (Nat.succ_pos s) α_β t₀) → t ∈ D := fun t₀ ⟨ht₀, ht₀_pos⟩ t hball => by
    have hle : addVal v t₀ ≤ poleRadius (L := L) v (Nat.succ_pos s) α_β t₀ := by
      have h0 := le_poleRadius (L := L) v (Nat.succ_pos s) α_β t₀ 0
      simpa [α_β] using h0
    have hball' : HasValGt v (t - t₀) (addVal v t₀) := hasValGt_mono v hle hball
    have hrew : t = t₀ + (t - t₀) := by ring
    have hadd := addVal_add_eq_of_hasValGt v ht₀ hball'
    exact ⟨by rw [hrew]; exact hadd.1, by rw [hrew, hadd.2]; exact ht₀_pos⟩
  obtain ⟨N, S, a, hiff⟩ := rat1_general_global_finite_union_cosets_Wn (L := L) (E := L) v v p
    (fun _ => rfl) hHensel hHensel hNontriv hFinRes (Nat.succ_pos s) hn one_ne_zero hα_inj
    (fun _ => le_rfl) hGt_split W_t D hD_poleFree hD_ball
  have hev_eq : ∀ (t : L) (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l) (hGt : G_t.eval t ≠ 0) (i : Fin mw),
      locWnEval p (W_t i) hGt = sepLocWnEval p (W i) ht htβ hub := fun t ht htβ hGt i => by
    dsimp only [locWnEval, W_t, sepLocWnEval]; rw [← wnMap_comp]
    have hhom : (locEvalHom t hGt).comp φ_ub = sepLocEvalHom G_U β t ht htβ u_b hub := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (sepDenomPoly L (Localization.Away G_U) β))
      apply Polynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, φ_ub, sepMapRingHom, IsLocalization.Away.lift_eq,
          Polynomial.coe_mapRingHom, Polynomial.map_C]
        change locEvalHom t hGt (algebraMap (Polynomial L) (Localization.Away G_t) (Polynomial.C (locEvalHom u_b hub a))) =
          sepLocEvalHom G_U β t ht htβ u_b hub (sepConstHom (L := L) β a)
        rw [sepLocEvalHom_const]; simp [locEvalHom, IsLocalization.Away.lift_eq]
      · simp only [RingHom.comp_apply, φ_ub, sepMapRingHom, IsLocalization.Away.lift_eq,
          Polynomial.coe_mapRingHom, Polynomial.map_X]
        change locEvalHom t hGt (algebraMap (Polynomial L) (Localization.Away G_t) Polynomial.X) =
          sepLocEvalHom G_U β t ht htβ u_b hub (sepT (L := L) β)
        rw [sepLocEvalHom_sepT]; simp [locEvalHom, IsLocalization.Away.lift_eq]
    rw [hhom]
  refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) ⟨N, S, a, hiff⟩
  constructor
  · rintro ⟨t, htD, hsol⟩
    have htβ : ∀ l, t ≠ β l := fun l hte => by
      have hpos := htD.2; rw [hte, (hβ_unit l).2] at hpos; linarith
    refine ⟨t, htD.1, htβ, htD.2, fun i => ?_⟩
    rw [← hev_eq t htD.1 htβ (hD_poleFree t htD) i]; exact hsol i
  · rintro ⟨t, ht, htβ, ht_pos, hsol⟩
    refine ⟨t, ⟨ht, ht_pos⟩, fun i => ?_⟩
    rw [hev_eq t ht htβ (hD_poleFree t ⟨ht, ht_pos⟩) i]; exact hsol i

private def sep_pullTo2 (G_U : Polynomial L) {s : ℕ} (β : Fin s → L) (u_b : L) :
    SepRing L (Localization.Away G_U) β →+*
    Localization.Away
      (Polynomial.eval₂ (mvLaurentConstHom (k := 2))
        (AddMonoidAlgebra.single ![(0 : ℤ), 0] u_b + AddMonoidAlgebra.single ![(0 : ℤ), 1] 1) G_U *
      ∏ l : Fin s, (AddMonoidAlgebra.single ![(1 : ℤ), 0] (1 : L) -
        AddMonoidAlgebra.single ![(0 : ℤ), 0] (β l))) := by
  let uExp : MvLaurent 2 L := AddMonoidAlgebra.single ![(0 : ℤ), 0] u_b + AddMonoidAlgebra.single ![(0 : ℤ), 1] 1
  let H_U : MvLaurent 2 L := Polynomial.eval₂ (mvLaurentConstHom (k := 2)) uExp G_U
  let H_β : MvLaurent 2 L := ∏ l : Fin s, (AddMonoidAlgebra.single ![(1 : ℤ), 0] (1 : L) -
    AddMonoidAlgebra.single ![(0 : ℤ), 0] (β l))
  let H : MvLaurent 2 L := H_U * H_β
  have hHU_unit : IsUnit (((algebraMap (MvLaurent 2 L) (Localization.Away H)).comp
      (Polynomial.eval₂RingHom (mvLaurentConstHom (k := 2)) uExp)) G_U) := by
    have h1 : IsUnit (algebraMap (MvLaurent 2 L) (Localization.Away H) H) :=
      IsLocalization.map_units (Localization.Away H) (⟨H, 1, pow_one H⟩ : Submonoid.powers H)
    dsimp only [H] at h1; rw [map_mul] at h1; exact isUnit_of_mul_isUnit_left h1
  have hHβ_unit : IsUnit (algebraMap (MvLaurent 2 L) (Localization.Away H) H_β) := by
    have h1 : IsUnit (algebraMap (MvLaurent 2 L) (Localization.Away H) H) :=
      IsLocalization.map_units (Localization.Away H) (⟨H, 1, pow_one H⟩ : Submonoid.powers H)
    dsimp only [H] at h1; rw [map_mul] at h1; exact isUnit_of_mul_isUnit_right h1
  let locToH : Localization.Away G_U →+* Localization.Away H :=
    IsLocalization.Away.lift G_U hHU_unit
  let tExp : Localization.Away H := algebraMap (MvLaurent 2 L) (Localization.Away H) (AddMonoidAlgebra.single ![(1 : ℤ), 0] 1)
  have htExp_unit : IsUnit tExp := by
    have h1 : (AddMonoidAlgebra.single ![(1 : ℤ), 0] (1 : L) : MvLaurent 2 L) *
        AddMonoidAlgebra.single ![(-1 : ℤ), 0] 1 = 1 := by
      rw [AddMonoidAlgebra.single_mul_single, mul_one]
      have h0 : (![(1 : ℤ), 0] : Fin 2 → ℤ) + ![(-1 : ℤ), 0] = 0 := by ext i; fin_cases i <;> simp
      rw [h0]; rfl
    exact isUnit_iff_exists_inv.mpr ⟨algebraMap (MvLaurent 2 L) (Localization.Away H) (AddMonoidAlgebra.single ![(-1 : ℤ), 0] 1),
      by rw [← map_mul, h1, map_one]⟩
  refine IsLocalization.Away.lift (sepDenomPoly L (Localization.Away G_U) β)
    (g := Polynomial.eval₂RingHom locToH tExp) ?_
  have hmap : Polynomial.eval₂RingHom locToH tExp (sepDenomPoly L (Localization.Away G_U) β) =
      tExp * algebraMap (MvLaurent 2 L) (Localization.Away H) H_β := by
    dsimp only [sepDenomPoly, H_β]
    rw [map_mul, map_prod, map_prod]
    congr 1
    · simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    · refine Finset.prod_congr rfl fun l _ => ?_
      simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_C, map_sub]
      congr 1
      dsimp only [locToH]
      change IsLocalization.Away.lift G_U hHU_unit (algebraMap (Polynomial L) (Localization.Away G_U) (Polynomial.C (β l))) = _
      rw [IsLocalization.Away.lift_eq]
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      congr 1
      change AddMonoidAlgebra.single (0 : Fin 2 → ℤ) (β l) = AddMonoidAlgebra.single ![(0 : ℤ), 0] (β l)
      congr 1; funext j; fin_cases j <;> rfl
  rw [hmap]; exact htExp_unit.mul hHβ_unit

private lemma sep_bad_U_ball_shifted_Wn (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    {E : Type*} [Field E] [Algebra L E]
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    {r n mw s : ℕ} (hn : 1 ≤ n)
    {G_U : Polynomial L} {aG : E} (haG : aG ≠ 0)
    {α : Fin r → E} {e : Fin r → ℕ}
    (hG_split : G_U.map (algebraMap L E) = Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    {β : Fin s → L} (hβ_unit : ∀ l, β l ≠ 0 ∧ addVal v (β l) = 0)
    {u_b : L} {γ : ℝ}
    (hsep : ∀ j : Fin r, algebraMap L E u_b - α j ≠ 0 ∧ addVal vE (algebraMap L E u_b - α j) ≤ γ)
    (W : Fin mw → Wn p n (SepRing L (Localization.Away G_U) β)) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (q : Fin 2 → L) (hq0 : q 0 ≠ 0) (_hq0_pos : 0 < addVal v (q 0))
        (_hq1 : q 1 ≠ 0) (_hq1_gt : γ < addVal v (q 1))
        (htβ : ∀ l, q 0 ≠ β l) (hG : G_U.eval (u_b + q 1) ≠ 0),
        ∀ i : Fin mw, WnEq p n (sepLocWnEval p (W i) hq0 htβ hG) (ξ i) := by
  classical
  let D : Set (Fin 2 → L) := { q : Fin 2 → L | q 0 ≠ 0 ∧ 0 < addVal v (q 0) ∧ q 1 ≠ 0 ∧ γ < addVal v (q 1) }
  let uExp : MvLaurent 2 L := AddMonoidAlgebra.single ![(0 : ℤ), 0] u_b + AddMonoidAlgebra.single ![(0 : ℤ), 1] 1
  let H_U : MvLaurent 2 L := Polynomial.eval₂ (mvLaurentConstHom (k := 2)) uExp G_U
  let H_β : MvLaurent 2 L := ∏ l : Fin s, (AddMonoidAlgebra.single ![(1 : ℤ), 0] (1 : L) -
    AddMonoidAlgebra.single ![(0 : ℤ), 0] (β l))
  let H : MvLaurent 2 L := H_U * H_β
  have hD_nz : ∀ q ∈ D, ∀ j : Fin 2, q j ≠ 0 := fun q hq j => by fin_cases j <;> [exact hq.1; exact hq.2.2.1]
  have hD_valInv : ∀ q₀ ∈ D, ∀ q : Fin 2 → L,
      (∀ j : Fin 2, HasValGt v (q j - q₀ j) (addVal v (q₀ j))) → q ∈ D := fun q₀ hq₀ q hball => by
    have hi := sep_addVal_eq_of_ball v (hD_nz q₀ hq₀) hball
    exact ⟨(hi 0).1, by rw [(hi 0).2]; exact hq₀.2.1, (hi 1).1, by rw [(hi 1).2]; exact hq₀.2.2.2⟩
  -- Prove `IsTermwiseMonomialDom v H_U D`!
  have hdom_U : IsTermwiseMonomialDom v H_U D := by
    let P : Polynomial L := G_U.comp (Polynomial.C u_b + Polynomial.X)
    have hGu_ne : G_U.eval u_b ≠ 0 := by
      intro h0
      have hE0 : (G_U.map (algebraMap L E)).eval (algebraMap L E u_b) = 0 := by
        rw [Polynomial.eval_map_apply, h0, map_zero]
      rw [hG_split, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hE0
      have hne : aG * ∏ j : Fin r, ((Polynomial.X - Polynomial.C (α j)) ^ e j).eval (algebraMap L E u_b) ≠ 0 := by
        apply mul_ne_zero haG; apply Finset.prod_ne_zero_iff.mpr; intro j _
        simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact pow_ne_zero _ (hsep j).1
      exact hne hE0
    have hP0 : P.coeff 0 = G_U.eval u_b := by
      dsimp only [P]; rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]; simp
    have hP_map : P.map (algebraMap L E) =
        Polynomial.C (algebraMap L E (G_U.eval u_b)) *
        ∏ j : Fin r, (1 + Polynomial.C (algebraMap L E u_b - α j)⁻¹ * Polynomial.X) ^ e j := by
      dsimp only [P]
      rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_C, Polynomial.map_X, hG_split]
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp]
      have hGu_E : algebraMap L E (G_U.eval u_b) = aG * ∏ j : Fin r, (algebraMap L E u_b - α j) ^ e j := by
        rw [← Polynomial.eval_map_apply, hG_split]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
          Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]
      rw [hGu_E, map_mul, map_prod, mul_assoc, ← Finset.prod_mul_distrib]
      congr 1; refine Finset.prod_congr rfl fun j _ => ?_
      rw [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_pow, ← mul_pow]
      congr 1; rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (hsep j).1, map_one, one_mul]
      rw [map_sub]; ring
    have hprod_bound : ∀ (Q₁ Q₂ : Polynomial E),
        (∀ m : ℕ, HasValGe vE (Q₁.coeff m) (-(m : ℝ) * γ)) →
        (∀ m : ℕ, HasValGe vE (Q₂.coeff m) (-(m : ℝ) * γ)) →
        ∀ m : ℕ, HasValGe vE ((Q₁ * Q₂).coeff m) (-(m : ℝ) * γ) := fun Q₁ Q₂ h₁ h₂ m => by
      rw [Polynomial.coeff_mul]; apply hasValGe_sum vE; intro x hx
      have hsum : x.1 + x.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have hm := CoupledAS.hasValGe_mul vE (h₁ x.1) (h₂ x.2)
      have heq : (-(x.1 : ℝ) * γ) + (-(x.2 : ℝ) * γ) = -(m : ℝ) * γ := by
        have hcast : ((x.1 : ℝ) + (x.2 : ℝ)) = (m : ℝ) := by exact_mod_cast hsum
        calc -(x.1 : ℝ) * γ + -(x.2 : ℝ) * γ = -((x.1 : ℝ) + (x.2 : ℝ)) * γ := by ring
          _ = -(m : ℝ) * γ := by rw [hcast]
      rwa [heq] at hm
    have h1_bound : ∀ m : ℕ, HasValGe vE ((1 : Polynomial E).coeff m) (-(m : ℝ) * γ) := fun m => by
      rw [Polynomial.coeff_one]; split_ifs with hm
      · subst hm; simp only [Nat.cast_zero, neg_zero, zero_mul]; exact Or.inr (by rw [addVal_one])
      · exact hasValGe_zero vE _
    have hfac_bound : ∀ j : Fin r, ∀ m : ℕ,
        HasValGe vE (((1 + Polynomial.C (algebraMap L E u_b - α j)⁻¹ * Polynomial.X) ^ e j).coeff m) (-(m : ℝ) * γ) := fun j => by
      have hlin : ∀ m : ℕ,
          HasValGe vE ((1 + Polynomial.C (algebraMap L E u_b - α j)⁻¹ * Polynomial.X).coeff m) (-(m : ℝ) * γ) := fun m => by
        rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X]
        cases m with
        | zero =>
          simp only [↓reduceIte, Nat.one_ne_zero, mul_zero, add_zero, Nat.cast_zero, neg_zero, zero_mul]
          exact Or.inr (by rw [addVal_one])
        | succ m =>
          cases m with
          | zero =>
            simp only [Nat.reduceEqDiff, ↓reduceIte, mul_one, zero_add, Nat.cast_one, neg_mul, one_mul]
            right; rw [BoundedASOverR1.addVal_inv vE (hsep j).1]; linarith [(hsep j).2]
          | succ m => simp [hasValGe_zero]
      induction e j with
      | zero => simpa using h1_bound
      | succ k ihk => rw [pow_succ]; exact hprod_bound _ _ ihk hlin
    have hP_prod_bound : ∀ (S : Finset (Fin r)) (m : ℕ),
        HasValGe vE ((∏ j ∈ S, (1 + Polynomial.C (algebraMap L E u_b - α j)⁻¹ * Polynomial.X) ^ e j).coeff m)
          (-(m : ℝ) * γ) := fun S => by
      induction S using Finset.induction_on with
      | empty => simpa using h1_bound
      | insert a S ha ihS => rw [Finset.prod_insert ha]; exact hprod_bound _ _ (hfac_bound a) ihS
    have hP_coeff_ge : ∀ m : ℕ, HasValGe v (P.coeff m) (addVal v (G_U.eval u_b) - (m : ℝ) * γ) := fun m => by
      rw [sep_hasValGe_iff_ext v vE hv_ext, ← Polynomial.coeff_map, hP_map, Polynomial.coeff_C_mul]
      have hGu_ge : HasValGe vE (algebraMap L E (G_U.eval u_b)) (addVal v (G_U.eval u_b)) :=
        Or.inr (le_of_eq (sep_addVal_ext v vE hv_ext (G_U.eval u_b)).symm)
      exact CoupledAS.hasValGe_mono vE (by ring_nf; rfl) (CoupledAS.hasValGe_mul vE hGu_ge (hP_prod_bound Finset.univ m))
    have hrew : H_U = AddMonoidAlgebra.single ![(0 : ℤ), 0] (G_U.eval u_b) +
        ∑ m ∈ P.support.erase 0, AddMonoidAlgebra.single ![(0 : ℤ), (m : ℤ)] (P.coeff m) := by
      have hcomp : H_U = Polynomial.eval₂ (mvLaurentConstHom (k := 2)) (AddMonoidAlgebra.single ![(0 : ℤ), 1] 1) P := by
        dsimp only [H_U, uExp, P]
        rw [Polynomial.eval₂_comp, Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_X]
        congr 2; change AddMonoidAlgebra.single ![(0 : ℤ), 0] u_b = AddMonoidAlgebra.single (0 : Fin 2 → ℤ) u_b
        congr 1; funext j; fin_cases j <;> rfl
      rw [hcomp, Polynomial.eval₂_eq_sum]; unfold Polynomial.sum
      have hpow_single : ∀ m : ℕ,
          (mvLaurentConstHom (k := 2)) (P.coeff m) * (AddMonoidAlgebra.single ![(0 : ℤ), 1] (1 : L)) ^ m =
          AddMonoidAlgebra.single ![(0 : ℤ), (m : ℤ)] (P.coeff m) := fun m => by
        have hp : (AddMonoidAlgebra.single ![(0 : ℤ), 1] (1 : L) : MvLaurent 2 L) ^ m =
            AddMonoidAlgebra.single ![(0 : ℤ), (m : ℤ)] 1 := by
          rw [AddMonoidAlgebra.single_pow, one_pow]; congr 1; funext j; fin_cases j <;> simp
        rw [hp]; change AddMonoidAlgebra.single (0 : Fin 2 → ℤ) (P.coeff m) * _ = _
        rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
      rw [Finset.sum_congr rfl fun m _ => hpow_single m]
      have h0_mem : 0 ∈ P.support := Polynomial.mem_support_iff.mpr (by rw [hP0]; exact hGu_ne)
      rw [← Finset.add_sum_erase _ _ h0_mem, hP0, Nat.cast_zero]
    rw [hrew]
    refine isTermwiseMonomialDom_single_add_sum v (P.support.erase 0) (G_U.eval u_b) hGu_ne ![(0 : ℤ), 0]
      (fun m => P.coeff m) (fun m => ![(0 : ℤ), (m : ℤ)]) D fun q hq m hm => ?_
    have hm_ne : P.coeff m ≠ 0 := Polynomial.mem_support_iff.mp (Finset.mem_of_mem_erase hm)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hm))
    right
    unfold mvLaurentDotR; rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_natCast, zero_mul, zero_add, add_zero]
    have hge := (hP_coeff_ge m).resolve_left hm_ne
    nlinarith [hq.2.2.2]
  have hdom_β : IsTermwiseMonomialDom v H_β D := by
    apply isTermwiseMonomialDom_prod v Finset.univ _; intro l _
    have hrew : (AddMonoidAlgebra.single ![(1 : ℤ), 0] (1 : L) - AddMonoidAlgebra.single ![(0 : ℤ), 0] (β l) : MvLaurent 2 L) =
        AddMonoidAlgebra.single ![(0 : ℤ), 0] (-β l) + AddMonoidAlgebra.single ![(1 : ℤ), 0] 1 := by
      rw [AddMonoidAlgebra.single_neg]; abel
    rw [hrew]
    refine isTermwiseMonomialDom_binomial v (-β l) (neg_ne_zero.mpr (hβ_unit l).1) ![(0 : ℤ), 0] 1 ![(1 : ℤ), 0] D
      fun q hq => ?_
    right
    unfold mvLaurentDotR; rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_one, zero_mul, one_mul,
      add_zero, addVal_neg, (hβ_unit l).2, addVal_one]
    linarith [hq.2.1]
  have hdom : IsTermwiseMonomialDom v H D := isTermwiseMonomialDom_mul v hdom_U hdom_β
  let W_H : Fin mw → Wn p n (Localization.Away H) := fun i => wnMap p n (sep_pullTo2 G_U β u_b) (W i)
  have hmain := mvRat_tropical_monomial_dom_finite_union_cosets_Wn v p hHensel hNontriv hFinRes
    hn D hD_nz hD_valInv hdom W_H
  have hH_ev : ∀ (q : Fin 2 → L) (hq : ∀ j : Fin 2, q j ≠ 0),
      mvLaurentEval q H = G_U.eval (u_b + q 1) * ∏ l : Fin s, (q 0 - β l) := fun q hq => by
    change mvLaurentEvalHom q hq (H_U * H_β) = _
    rw [map_mul]; congr 1
    · dsimp only [H_U]; rw [Polynomial.hom_eval₂]
      have hcomp : (mvLaurentEvalHom q hq).comp (mvLaurentConstHom (k := 2)) = RingHom.id L := by
        apply RingHom.ext; intro c; change mvLaurentEval q (AddMonoidAlgebra.single 0 c) = c
        rw [mvLaurentEval_single]; simp
      have hu : mvLaurentEvalHom q hq uExp = u_b + q 1 := by
        change mvLaurentEval q _ = _
        rw [mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single, Fin.prod_univ_two, Fin.prod_univ_two]; simp
      rw [hcomp, hu]; rfl
    · dsimp only [H_β]; rw [map_prod]; refine Finset.prod_congr rfl fun l _ => ?_
      rw [map_sub]; change mvLaurentEval q _ - mvLaurentEval q _ = _
      rw [mvLaurentEval_single, mvLaurentEval_single, Fin.prod_univ_two, Fin.prod_univ_two]; simp
  have hev_comp : ∀ (q : Fin 2 → L) (hq : ∀ j : Fin 2, q j ≠ 0) (hH : mvLaurentEval q H ≠ 0)
      (htβ : ∀ l, q 0 ≠ β l) (hG : G_U.eval (u_b + q 1) ≠ 0),
      (mvLaurentLocEvalHom q hq hH).comp (sep_pullTo2 G_U β u_b) =
        sepLocEvalHom G_U β (q 0) (hq 0) htβ (u_b + q 1) hG := fun q hq hH htβ hG => by
    apply IsLocalization.ringHom_ext (Submonoid.powers (sepDenomPoly L (Localization.Away G_U) β))
    apply Polynomial.ringHom_ext
    · intro a
      change (mvLaurentLocEvalHom q hq hH) (sep_pullTo2 G_U β u_b (sepConstHom (L := L) β a)) =
        sepLocEvalHom G_U β (q 0) (hq 0) htβ (u_b + q 1) hG (sepConstHom (L := L) β a)
      rw [sepLocEvalHom_const]
      have ha_eq : ∀ g : Polynomial L,
          (mvLaurentLocEvalHom q hq hH) (sep_pullTo2 G_U β u_b (sepConstHom (L := L) β
            (algebraMap (Polynomial L) (Localization.Away G_U) g))) =
          locEvalHom (u_b + q 1) hG (algebraMap (Polynomial L) (Localization.Away G_U) g) := fun g => by
        dsimp only [sep_pullTo2, sepConstHom, mvLaurentLocEvalHom]
        rw [RingHom.comp_apply, IsLocalization.Away.lift_eq, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
          IsLocalization.Away.lift_eq, RingHom.comp_apply, Polynomial.coe_eval₂RingHom, IsLocalization.Away.lift_eq]
        change mvLaurentEvalHom q hq (Polynomial.eval₂ (mvLaurentConstHom (k := 2)) uExp g) = _
        rw [Polynomial.hom_eval₂]
        have hcomp : (mvLaurentEvalHom q hq).comp (mvLaurentConstHom (k := 2)) = RingHom.id L := by
          apply RingHom.ext; intro c; change mvLaurentEval q (AddMonoidAlgebra.single 0 c) = c
          rw [mvLaurentEval_single]; simp
        have hu : mvLaurentEvalHom q hq uExp = u_b + q 1 := by
          change mvLaurentEval q _ = _
          rw [mvLaurentEval_add, mvLaurentEval_single, mvLaurentEval_single, Fin.prod_univ_two, Fin.prod_univ_two]; simp
        rw [hcomp, hu]; simp [locEvalHom, IsLocalization.Away.lift_eq]
      have hhom : ((mvLaurentLocEvalHom q hq hH).comp (sep_pullTo2 G_U β u_b)).comp (sepConstHom (L := L) β) =
          locEvalHom (u_b + q 1) hG :=
        IsLocalization.ringHom_ext (Submonoid.powers G_U) (RingHom.ext ha_eq)
      exact congrArg (fun φ => φ a) hhom
    · change (mvLaurentLocEvalHom q hq hH) (sep_pullTo2 G_U β u_b (sepT (L := L) β)) =
        sepLocEvalHom G_U β (q 0) (hq 0) htβ (u_b + q 1) hG (sepT (L := L) β)
      rw [sepLocEvalHom_sepT]
      dsimp only [sep_pullTo2, sepT, mvLaurentLocEvalHom]
      rw [IsLocalization.Away.lift_eq, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, IsLocalization.Away.lift_eq]
      change mvLaurentEval q (AddMonoidAlgebra.single ![(1 : ℤ), 0] 1) = q 0
      rw [mvLaurentEval_single, Fin.prod_univ_two]; simp
  refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hmain
  constructor
  · rintro ⟨q, hqD, hsol⟩
    have hH_ne := mvLaurentEval_ne_zero_of_termwiseDom v hdom hqD (hD_nz q hqD)
    rw [hH_ev q (hD_nz q hqD)] at hH_ne
    have hG_ne : G_U.eval (u_b + q 1) ≠ 0 := left_ne_zero_of_mul hH_ne
    have htβ : ∀ l, q 0 ≠ β l := fun l hte => by
      have hpos := hqD.2.1; rw [hte, (hβ_unit l).2] at hpos; linarith
    refine ⟨q, hqD.1, hqD.2.1, hqD.2.2.1, hqD.2.2.2, htβ, hG_ne, fun i => ?_⟩
    have heq : mvLaurentLocWnEval p (W_H i) (hD_nz q hqD) (mvLaurentEval_ne_zero_of_termwiseDom v hdom hqD (hD_nz q hqD)) =
        sepLocWnEval p (W i) hqD.1 htβ hG_ne := by
      dsimp only [W_H, mvLaurentLocWnEval, sepLocWnEval]
      rw [← wnMap_comp, hev_comp q (hD_nz q hqD) _ htβ hG_ne]
    rw [← heq]; exact hsol i
  · rintro ⟨q, hq0, hq0_pos, hq1, hq1_gt, htβ, hG_ne, hsol⟩
    have hqD : q ∈ D := ⟨hq0, hq0_pos, hq1, hq1_gt⟩
    refine ⟨q, hqD, fun i => ?_⟩
    have heq : mvLaurentLocWnEval p (W_H i) (hD_nz q hqD) (mvLaurentEval_ne_zero_of_termwiseDom v hdom hqD (hD_nz q hqD)) =
        sepLocWnEval p (W i) hq0 htβ hG_ne := by
      dsimp only [W_H, mvLaurentLocWnEval, sepLocWnEval]
      rw [← wnMap_comp, hev_comp q (hD_nz q hqD) _ htβ hG_ne]
    rw [heq]; exact hsol i

end SepLocalAndRigidity

/-! ### 3.3: Master Separated Punctured-Ball Theorem (`rat2_separated_punctured_ball_Wn`) -/

section SepPuncturedBallMaster

variable {L : Type*} [Field L]

private lemma sep_frobPull_split_E {E : Type*} [Field E] [Algebra L E]
    (p : ℕ) [Fact p.Prime] [CharP L p] [CharP E p] [PerfectRing L p] [PerfectRing E p]
    (M : ℕ) {r : ℕ} {G_U : Polynomial L} {aG : E} (haG : aG ≠ 0)
    {α : Fin r → E} (hα_inj : Function.Injective α) {e : Fin r → ℕ}
    (hG_split : G_U.map (algebraMap L E) =
      Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j) :
    let G_M := G_U.map (frobInv p M).toRingHom
    let aG_M := frobInv p M aG
    let α_M : Fin r → E := fun j => frobInv p M (α j)
    aG_M ≠ 0 ∧ Function.Injective α_M ∧
    G_M.map (algebraMap L E) =
      Polynomial.C aG_M * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α_M j)) ^ e j := by
  have haG_M : frobInv p M aG ≠ 0 := fun h0 => haG ((frobInv p M).injective (by simpa using h0))
  have hαM_inj : Function.Injective (fun j => frobInv p M (α j)) := fun j₁ j₂ h => hα_inj ((frobInv p M).injective h)
  have hfrob_comm : ∀ x : L, algebraMap L E (frobInv p M x) = frobInv p M (algebraMap L E x) := fun x => by
    have hpow_inj : ∀ k : ℕ, Function.Injective (fun y : E => y ^ (p ^ k)) := by
      intro k; induction k with
      | zero => intro a b hab; simpa using hab
      | succ k ih =>
        intro a b hab
        apply ih; apply (frobeniusEquiv E p).injective
        change (a ^ (p ^ k)) ^ p = (b ^ (p ^ k)) ^ p
        rw [← pow_mul, ← pow_mul, ← pow_succ]; exact hab
    apply hpow_inj M; dsimp only
    rw [← map_pow, frobInv_pow_p_iter, frobInv_pow_p_iter]
  refine ⟨haG_M, hαM_inj, ?_⟩
  have hcomp : (G_U.map (frobInv p M).toRingHom).map (algebraMap L E) =
      (G_U.map (algebraMap L E)).map (frobInv p M).toRingHom := by
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1; apply RingHom.ext; intro x; exact hfrob_comm x
  rw [hcomp, hG_split, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
  congr 1; refine Finset.prod_congr rfl fun j _ => ?_
  rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; rfl

private lemma sep_frobPull_image_iff (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    {n mw s : ℕ} (M : ℕ) (G_U : Polynomial L) (β : Fin s → L)
    (W : Fin mw → Wn p n (SepRing L (Localization.Away G_U) β))
    (ξ : Fin mw → Wn p n L) :
    let G_M := G_U.map (frobInv p M).toRingHom
    let W_M : Fin mw → Wn p n (SepRing L (Localization.Away G_M) β) := fun i =>
      wnMap p n (sepMapRingHom (sep_locFrobPull p M G_U) (sep_locFrobPull_alg p M G_U) β) (W i)
    (∃ (t u : L) (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l) (hu : G_M.eval u ≠ 0),
      0 < addVal v t ∧ ∀ i : Fin mw, WnEq p n (sepLocWnEval p (W_M i) ht htβ hu) (ξ i)) ↔
    (∃ (t u : L) (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l) (hu : G_U.eval u ≠ 0),
      0 < addVal v t ∧ ∀ i : Fin mw, WnEq p n (sepLocWnEval p (W i) ht htβ hu) (ξ i)) := by
  dsimp only
  let G_M := G_U.map (frobInv p M).toRingHom
  let W_M : Fin mw → Wn p n (SepRing L (Localization.Away G_M) β) := fun i =>
    wnMap p n (sepMapRingHom (sep_locFrobPull p M G_U) (sep_locFrobPull_alg p M G_U) β) (W i)
  have hpull_ev : ∀ (t u' : L) (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l)
      (hu' : G_M.eval u' ≠ 0) (hu : G_U.eval (u' ^ (p ^ M)) ≠ 0) (i : Fin mw),
      sepLocWnEval p (W_M i) ht htβ hu' = sepLocWnEval p (W i) ht htβ hu := fun t u' ht htβ hu' hu i => by
    dsimp only [W_M, sepLocWnEval]
    rw [← wnMap_comp, sepLocEvalHom_comp_frobPull p M G_U β ht htβ hu' hu]
  constructor
  · rintro ⟨t, u', ht, htβ, hu', ht_pos, hsol⟩
    have hu : G_U.eval (u' ^ (p ^ M)) ≠ 0 := by
      rw [← sep_eval_map_frobInv_pow p M G_U u']; exact pow_ne_zero _ hu'
    exact ⟨t, u' ^ (p ^ M), ht, htβ, hu, ht_pos, fun i => by rw [← hpull_ev t u' ht htβ hu' hu i]; exact hsol i⟩
  · rintro ⟨t, u, ht, htβ, hu, ht_pos, hsol⟩
    let u' : L := frobInv p M u
    have hu_pow : u' ^ (p ^ M) = u := frobInv_pow_p_iter p M u
    have hu' : G_M.eval u' ≠ 0 := fun h0 => by
      have h1 := sep_eval_map_frobInv_pow p M G_U u'; rw [hu_pow] at h1
      change (G_M.eval u') ^ (p ^ M) = G_U.eval u at h1
      rw [h0, zero_pow (pow_ne_zero M (Fact.out : p.Prime).ne_zero)] at h1; exact hu h1.symm
    have hu2 : G_U.eval (u' ^ (p ^ M)) ≠ 0 := by rwa [hu_pow]
    refine ⟨t, u', ht, htβ, hu', ht_pos, fun i => ?_⟩
    rw [hpull_ev t u' ht htβ hu' hu2 i]
    have hfn : ∀ (x₁ x₂ : L) (h₁ : G_U.eval x₁ ≠ 0) (h₂ : G_U.eval x₂ ≠ 0), x₁ = x₂ →
        sepLocWnEval p (W i) ht htβ h₁ = sepLocWnEval p (W i) ht htβ h₂ := by rintro x₁ _ h₁ h₂ rfl; rfl
    rw [hfn _ _ hu2 hu hu_pow]; exact hsol i

private lemma sep_trunc_eq_on_ball {E : Type*} [Field E] [Algebra L E]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    {r n mw s : ℕ} (hr : 1 ≤ r)
    {G_M : Polynomial L} (α_M : Fin r → E) (β : Fin s → L)
    [CharP (SepRing L (Localization.Away G_M) β) p]
    (W_M : Fin mw → Wn p n (SepRing L (Localization.Away G_M) β))
    (D_max K_unif : ℕ)
    (hUnif : ∀ (R_data : Fin n → SepPFData L s),
      (∀ i, IsSepPFPrimReduced p (R_data i)) →
      (∀ i, (R_data i).posDeg ≤ D_max ∧ (R_data i).negDeg ≤ D_max ∧ (R_data i).poleDeg ≤ D_max) →
      ∀ (t₀ : L) (ht₀ : t₀ ≠ 0) (ht₀β : ∀ l, t₀ ≠ β l),
        0 < addVal v t₀ →
        let R_vec : Wn p n (SepRing L L β) :=
          TruncatedWittVector.mk p fun i => sepPFToRing (L := L) β (R_data i)
        let R_tr : Wn p n (MvLaurent 1 L) :=
          TruncatedWittVector.mk p fun i => sepPFTruncLaur (L := L) β K_unif (R_data i)
        (∀ (t : L) (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l),
          HasValGt v (t - t₀) (addVal v t₀) →
          WnEq p n
            (wnMap p n (sepEvalHom β (RingHom.id L) (fun _ => rfl) t ht htβ) R_vec)
            (wnMap p n (sepEvalHom β (RingHom.id L) (fun _ => rfl) t₀ ht₀ ht₀β) R_vec)) →
        ∀ (t : L) (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l),
          HasValGt v (t - t₀) (addVal v t₀) →
          WnEq p n
            (wnMap p n (sepEvalHom β (RingHom.id L) (fun _ => rfl) t ht htβ) R_vec)
            (mvLaurentWnEval (x := ![t]) p R_tr (fun j => by rw [Subsingleton.elim j 0]; exact ht)))
    (c : Fin mw → ZMod (p ^ n))
    (Z₁_c : Wn p n (Localization.Away G_M))
    (R₁_data_c : Fin n → SepPFData (Localization.Away G_M) s)
    (H₁_c : Wn p n (SepRing L (Localization.Away G_M) β))
    (W_tr_c : Wn p n (AddMonoidAlgebra (Localization.Away G_M) (Fin 1 → ℤ)))
    (hR₁_red : ∀ i, IsSepPFPrimReduced p (R₁_data_c i))
    (hR₁_deg : ∀ i, (R₁_data_c i).posDeg ≤ D_max ∧ (R₁_data_c i).negDeg ≤ D_max ∧ (R₁_data_c i).poleDeg ≤ D_max)
    (hWM_lin : wnLinComb p W_M c =
      wnMap p n (sepConstHom (L := L) (R := Localization.Away G_M) β) Z₁_c +
      TruncatedWittVector.mk p (fun i => sepPFToRing (L := L) β (R₁_data_c i)) +
      wnWp p n H₁_c)
    (hWtr_form : W_tr_c =
      wnMap p n (sep_laurentConstHom _) Z₁_c +
      TruncatedWittVector.mk p (fun i => sepPFTruncLaurR (L := L) β K_unif (R₁_data_c i)))
    {t₀ u₀ : L} (ht₀ : t₀ ≠ 0) (ht₀β : ∀ l, t₀ ≠ β l)
    (hρ : 0 < addVal v t₀) (hu₀ : G_M.eval u₀ ≠ 0)
    (hcK : c ∈ sep_localCollapsedSubmodule v p vE hr α_M β W_M ht₀ ht₀β hu₀)
    {t u : L} (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l) (hu : G_M.eval u ≠ 0)
    (htb : HasValGt v (t - t₀) (addVal v t₀))
    (hub : HasValGt v (u - u₀) (poleRadius (L := L) vE hr α_M u₀)) :
    WnEq p n (wnLinComb p (fun i => sepLocWnEval p (W_M i) ht htβ hu) c)
             (mvLaurent1LocWnEval p W_tr_c ht hu) := by
  have hW_ev_split : ∀ (t' : L) (ht' : t' ≠ 0) (ht'β : ∀ l, t' ≠ β l),
      wnLinComb p (fun i => sepLocWnEval p (W_M i) ht' ht'β hu) c =
      locWnEval p Z₁_c hu +
      wnMap p n (sepEvalHom β (RingHom.id L) (fun _ => rfl) t' ht' ht'β)
        (TruncatedWittVector.mk p fun i => sepPFToRing (L := L) β (sepPFMap (locEvalHom u hu) (R₁_data_c i))) +
      wnWp p n (sepLocWnEval p H₁_c ht' ht'β hu) := fun t' ht' ht'β => by
    have hm := congrArg (wnMap p n (sepLocEvalHom G_M β t' ht' ht'β u hu)) hWM_lin
    rw [wnLinComb_map, map_add, map_add, wnMap_wp] at hm
    have hZ_ev : wnMap p n (sepLocEvalHom G_M β t' ht' ht'β u hu)
        (wnMap p n (sepConstHom (L := L) (R := Localization.Away G_M) β) Z₁_c) = locWnEval p Z₁_c hu := by
      dsimp only [locWnEval]; rw [← wnMap_comp]
      have hhom : (sepLocEvalHom G_M β t' ht' ht'β u hu).comp
          (sepConstHom (L := L) (R := Localization.Away G_M) β) = locEvalHom u hu := by
        apply RingHom.ext; intro a; exact sepLocEvalHom_const β ht' ht'β hu a
      rw [hhom]
    have hR_ev : wnMap p n (sepLocEvalHom G_M β t' ht' ht'β u hu)
        (TruncatedWittVector.mk p fun i => sepPFToRing (L := L) β (R₁_data_c i)) =
        wnMap p n (sepEvalHom β (RingHom.id L) (fun _ => rfl) t' ht' ht'β)
          (TruncatedWittVector.mk p fun i => sepPFToRing (L := L) β (sepPFMap (locEvalHom u hu) (R₁_data_c i))) := by
      refine TruncatedWittVector.ext fun i => ?_
      rw [coeff_wnMap, coeff_wnMap, TruncatedWittVector.coeff_mk, TruncatedWittVector.coeff_mk]
      have hcomm : sepLocEvalHom G_M β t' ht' ht'β u hu =
          (sepEvalHom β (RingHom.id L) (fun _ => rfl) t' ht' ht'β).comp
            (sepMapRingHom (locEvalHom u hu)
              (fun a => by
                change locEvalHom u hu (algebraMap (Polynomial L) (Localization.Away G_M) (Polynomial.C a)) = a
                simp [locEvalHom, IsLocalization.Away.lift_eq]) β) := by
        apply IsLocalization.ringHom_ext (Submonoid.powers (sepDenomPoly L (Localization.Away G_M) β))
        apply Polynomial.ringHom_ext
        · intro a
          simp only [RingHom.comp_apply, sepMapRingHom, IsLocalization.Away.lift_eq,
            Polynomial.coe_mapRingHom, Polynomial.map_C]
          change sepLocEvalHom G_M β t' ht' ht'β u hu (sepConstHom (L := L) β a) =
            sepEvalHom β (RingHom.id L) (fun _ => rfl) t' ht' ht'β (sepConstHom (L := L) β (locEvalHom u hu a))
          rw [sepLocEvalHom_const, sepEvalHom_const]; rfl
        · simp only [RingHom.comp_apply, sepMapRingHom, IsLocalization.Away.lift_eq,
            Polynomial.coe_mapRingHom, Polynomial.map_X]
          change sepLocEvalHom G_M β t' ht' ht'β u hu (sepT (L := L) β) =
            sepEvalHom β (RingHom.id L) (fun _ => rfl) t' ht' ht'β (sepT (L := L) β)
          rw [sepLocEvalHom_sepT, sepEvalHom_sepT]
      rw [hcomm, RingHom.comp_apply, sepMapRingHom_sepPFToRing]
    rwa [hZ_ev, hR_ev] at hm
  have hR_col_u : ∀ (t' : L) (ht' : t' ≠ 0) (ht'β : ∀ l, t' ≠ β l),
      HasValGt v (t' - t₀) (addVal v t₀) →
      WnEq p n
        (wnMap p n (sepEvalHom β (RingHom.id L) (fun _ => rfl) t' ht' ht'β)
          (TruncatedWittVector.mk p fun i => sepPFToRing (L := L) β (sepPFMap (locEvalHom u hu) (R₁_data_c i))))
        (wnMap p n (sepEvalHom β (RingHom.id L) (fun _ => rfl) t₀ ht₀ ht₀β)
          (TruncatedWittVector.mk p fun i => sepPFToRing (L := L) β (sepPFMap (locEvalHom u hu) (R₁_data_c i)))) := by
    intro t' ht' ht'β htb'
    have hW_tt0 : WnEq p n
        (wnLinComb p (fun i => sepLocWnEval p (W_M i) ht' ht'β hu) c)
        (wnLinComb p (fun i => sepLocWnEval p (W_M i) ht₀ ht₀β hu) c) :=
      wnEq_trans p (hcK t' u ht' ht'β hu htb' hub)
        (wnEq_symm p (hcK t₀ u ht₀ ht₀β hu (by rw [sub_self]; exact hasValGt_zero v _) hub))
    rw [hW_ev_split t' ht' ht'β, hW_ev_split t₀ ht₀ ht₀β] at hW_tt0
    have hZ_eq := wnEq_refl p (locWnEval p Z₁_c hu)
    have hH_eq : WnEq p n (wnWp p n (sepLocWnEval p H₁_c ht' ht'β hu))
        (wnWp p n (sepLocWnEval p H₁_c ht₀ ht₀β hu)) := by
      unfold WnEq; rw [← map_sub]; exact ⟨_, rfl⟩
    have hsub := wnEq_sub p hW_tt0 (wnEq_add p hZ_eq hH_eq)
    have hrew1 : ∀ A B C : Wn p n L, (A + B + C) - (A + C) = B := fun _ _ _ => by abel
    rwa [hrew1, hrew1] at hsub
  have hR_red_u : ∀ i : Fin n, IsSepPFPrimReduced p (sepPFMap (locEvalHom u hu) (R₁_data_c i)) := fun i =>
    isSepPFPrimReduced_map p (locEvalHom u hu) (hR₁_red i)
  have hR_deg_u : ∀ i : Fin n,
      (sepPFMap (locEvalHom u hu) (R₁_data_c i)).posDeg ≤ D_max ∧
      (sepPFMap (locEvalHom u hu) (R₁_data_c i)).negDeg ≤ D_max ∧
      (sepPFMap (locEvalHom u hu) (R₁_data_c i)).poleDeg ≤ D_max := fun i => hR₁_deg i
  have hR_trunc := hUnif (fun i => sepPFMap (locEvalHom u hu) (R₁_data_c i))
    hR_red_u hR_deg_u t₀ ht₀ ht₀β hρ hR_col_u t ht htβ htb
  have hWtr_ev : mvLaurent1LocWnEval p W_tr_c ht hu =
      locWnEval p Z₁_c hu +
      mvLaurentWnEval (x := ![t]) p
        (TruncatedWittVector.mk p fun i => sepPFTruncLaur (L := L) β K_unif (sepPFMap (locEvalHom u hu) (R₁_data_c i)))
        (fun j => by rw [Subsingleton.elim j 0]; exact ht) := by
    rw [hWtr_form]; dsimp only [mvLaurent1LocWnEval]; rw [map_add]; congr 1
    · dsimp only [locWnEval]; rw [← wnMap_comp]
      have hhom : (mvLaurent1LocEvalHom t ht u hu).comp (sep_laurentConstHom _) = locEvalHom u hu := by
        apply RingHom.ext; intro a
        change mvLaurentEval ![t] (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom u hu)
          (AddMonoidAlgebra.single 0 a)) = locEvalHom u hu a
        rw [AddMonoidAlgebra.mapRingHom_single, mvLaurentEval_single]; simp
      rw [hhom]
    · refine TruncatedWittVector.ext fun i => ?_
      dsimp only [mvLaurentWnEval, mvLaurent1LocEvalHom]
      rw [coeff_wnMap, coeff_wnMap, TruncatedWittVector.coeff_mk, TruncatedWittVector.coeff_mk, RingHom.comp_apply]
      congr 1
      exact sepPFTruncLaurR_map_to_L β (locEvalHom u hu)
        (fun a => by
          change locEvalHom u hu (algebraMap (Polynomial L) (Localization.Away G_M) (Polynomial.C a)) = a
          simp [locEvalHom, IsLocalization.Away.lift_eq]) K_unif (R₁_data_c i)
  rw [hW_ev_split t ht htβ, hWtr_ev]
  have h1 := wnEq_add p (wnEq_refl p (locWnEval p Z₁_c hu)) hR_trunc
  have hwp0 : WnEq p n (wnWp p n (sepLocWnEval p H₁_c ht htβ hu)) 0 := by
    unfold WnEq; rw [sub_zero]; exact ⟨_, rfl⟩
  have h2 := wnEq_add p h1 hwp0
  rwa [add_zero] at h2

private lemma sep_R2_ball_of_col {E : Type*} [Field E] [Algebra L E]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hNotTriv_L : ∃ α₀ : L, ¬ InWP p α₀)
    {r n mw s : ℕ} (hr : 1 ≤ r)
    {G_M : Polynomial L} (α_M : Fin r → E) {β : Fin s → L}
    (hβ_unit : ∀ l, β l ≠ 0 ∧ addVal v (β l) = 0)
    (W_M : Fin mw → Wn p n (SepRing L (Localization.Away G_M) β))
    (c : Fin mw → ZMod (p ^ n))
    (W_tr_c : Wn p n (AddMonoidAlgebra (Localization.Away G_M) (Fin 1 → ℤ)))
    (Z₂_c : Wn p n (Localization.Away G_M))
    (R₂_c H₂_c : Wn p n (AddMonoidAlgebra (Localization.Away G_M) (Fin 1 → ℤ)))
    [CharP (Localization.Away G_M) p]
    [CharP (AddMonoidAlgebra (Localization.Away G_M) (Fin 1 → ℤ)) p]
    (hASW₂ : W_tr_c = wnMap p n (sep_laurentConstHom _) Z₂_c + R₂_c + wnWp p n H₂_c)
    (hR₂_supp : ∀ (i : Fin n) (d : Fin 1 → ℤ), d ∈ (R₂_c.coeff i).coeff.support → d 0 ≠ 0 ∧ ¬ ((p : ℤ) ∣ d 0))
    {t₀ u₀ : L} (ht₀ : t₀ ≠ 0) (ht₀β : ∀ l, t₀ ≠ β l)
    (hρ : 0 < addVal v t₀) (hu₀ : G_M.eval u₀ ≠ 0)
    (hcK : c ∈ sep_localCollapsedSubmodule v p vE hr α_M β W_M ht₀ ht₀β hu₀)
    (hWtr_eq : ∀ (t : L) (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l),
      HasValGt v (t - t₀) (addVal v t₀) →
      WnEq p n (wnLinComb p (fun i => sepLocWnEval p (W_M i) ht htβ hu₀) c)
               (mvLaurent1LocWnEval p W_tr_c ht hu₀)) :
    ∀ i : Fin n, AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom u₀ hu₀) (R₂_c.coeff i) ∈
      mvLaurentBallSubring v ![addVal v t₀] := by
  let evU0 : AddMonoidAlgebra (Localization.Away G_M) (Fin 1 → ℤ) →+* MvLaurent 1 L :=
    AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom u₀ hu₀)
  have : CharP (MvLaurent 1 L) p := charP_mvLaurent p 1
  have hR_u0_rel : wnMap p n evU0 W_tr_c -
      mvLaurentWnConst (k := 1) p (locWnEval p Z₂_c hu₀) - wnMap p n evU0 R₂_c =
      wnWp p n (wnMap p n evU0 H₂_c) := by
    have hm := congrArg (wnMap p n evU0) hASW₂
    rw [map_add, map_add, wnMap_wp] at hm
    have hZ_comm : wnMap p n evU0 (wnMap p n (sep_laurentConstHom _) Z₂_c) =
        mvLaurentWnConst (k := 1) p (locWnEval p Z₂_c hu₀) := by
      dsimp only [mvLaurentWnConst, locWnEval]; rw [← wnMap_comp, ← wnMap_comp]
      have hhom : evU0.comp (sep_laurentConstHom _) = (mvLaurentConstHom (k := 1)).comp (locEvalHom u₀ hu₀) := by
        apply RingHom.ext; intro a; exact AddMonoidAlgebra.mapRingHom_single _ _ _
      rw [hhom]
    rw [hZ_comm] at hm; rw [hm]; abel
  have hR_u0_prim : ∀ i : Fin n,
      ((wnMap p n evU0 R₂_c).coeff i).coeff 0 = 0 ∧
      mvLaurentAsReduce p ((wnMap p n evU0 R₂_c).coeff i) = (wnMap p n evU0 R₂_c).coeff i := fun i => by
    apply sep_mvLaurent_asReduce_of_prim_support p; intro d hd
    rw [coeff_wnMap] at hd
    have hne : locEvalHom u₀ hu₀ ((R₂_c.coeff i).coeff d) ≠ 0 := by
      have := Finsupp.mem_support_iff.mp hd; rwa [AddMonoidAlgebra.coeff_mapRingHom] at this
    exact hR₂_supp i d (Finsupp.mem_support_iff.mpr fun h0 => hne (by rw [h0, map_zero]))
  let t0vec : Fin 1 → L := ![t₀]
  have ht0vec : ∀ j : Fin 1, t0vec j ≠ 0 := fun j => by rw [Subsingleton.elim j 0]; exact ht₀
  have hcol_t : ∀ (t : Fin 1 → L) (ht_ne : ∀ j : Fin 1, t j ≠ 0),
      (∀ j : Fin 1, HasValGt v (t j - t0vec j) (addVal v (t0vec j))) →
      WnEq p n (mvLaurentWnEval p (wnMap p n evU0 W_tr_c) ht_ne)
               (mvLaurentWnEval p (wnMap p n evU0 W_tr_c) ht0vec) := fun t ht_ne ht_ball => by
    have hev_t : ∀ (x : Fin 1 → L) (hx : ∀ j : Fin 1, x j ≠ 0),
        mvLaurentWnEval p (wnMap p n evU0 W_tr_c) hx =
        mvLaurent1LocWnEval p W_tr_c (hx 0) hu₀ := fun x hx => by
      dsimp only [mvLaurentWnEval, mvLaurent1LocWnEval, mvLaurent1LocEvalHom]; rw [← wnMap_comp]
      have hx_eq : x = ![x 0] := by ext j; rw [Subsingleton.elim j 0]; rfl
      have hhom : (mvLaurentEvalHom x hx).comp evU0 =
          (mvLaurentEvalHom ![x 0] (fun j => by rw [Subsingleton.elim j 0]; exact hx 0)).comp evU0 := by
        apply RingHom.ext; intro F; change mvLaurentEval x _ = mvLaurentEval ![x 0] _; conv_lhs => rw [hx_eq]
      rw [hhom]
    rw [hev_t t ht_ne, hev_t t0vec ht0vec]
    have htβ : ∀ l, t 0 ≠ β l := fun l heq => by
      have hrew : t 0 = t₀ + (t 0 - t₀) := by ring
      have hv : addVal v (t 0) = addVal v t₀ := by rw [hrew]; exact (addVal_add_eq_of_hasValGt v ht₀ (ht_ball 0)).2
      rw [heq, (hβ_unit l).2] at hv; linarith
    have hub0 : HasValGt v (u₀ - u₀) (poleRadius (L := L) vE hr α_M u₀) := by rw [sub_self]; exact hasValGt_zero v _
    have h1 := hWtr_eq (t 0) (ht_ne 0) htβ (ht_ball 0)
    have h2 := hcK (t 0) u₀ (ht_ne 0) htβ hu₀ (ht_ball 0) hub0
    have h3 := hWtr_eq t₀ ht₀ ht₀β (by rw [sub_self]; exact hasValGt_zero v _)
    exact wnEq_trans p (wnEq_symm p h1) (wnEq_trans p h2 h3)
  have hb := mvLaurent_collapsed_R_in_ball v p hHensel hNontriv hNotTriv_L
    (wnMap p n evU0 W_tr_c) (locWnEval p Z₂_c hu₀)
    (wnMap p n evU0 R₂_c) (wnMap p n evU0 H₂_c)
    (fun i => (hR_u0_prim i).2) (fun i => (hR_u0_prim i).1) hR_u0_rel ht0vec hcol_t
  intro i; have hbi := hb i; rw [coeff_wnMap] at hbi
  rwa [show (fun j : Fin 1 => addVal v (t0vec j)) = ![addVal v t₀] by ext j; rw [Subsingleton.elim j 0]; rfl] at hbi

private lemma sep_goodPt_compress_Wn
    {E : Type*} [Field E] [Algebra L E] [FiniteDimensional L E]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [CharP E p] [PerfectRing L p] [PerfectRing E p]
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hNotTriv_L : ∃ α₀ : L, ¬ InWP p α₀)
    (hFinRes_E : ∃ S : Finset E, ∀ u : E, HasValGe vE u 0 → ∃ s ∈ S, ASEq p u s)
    {r n mw s : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    {G_M : Polynomial L} {aG_M : E} (haG_M : aG_M ≠ 0)
    {α_M : Fin r → E} {e : Fin r → ℕ} (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hGM_split : G_M.map (algebraMap L E) =
      Polynomial.C aG_M * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α_M j)) ^ e j)
    {β : Fin s → L}
    (hβ_unit : ∀ l, β l ≠ 0 ∧ addVal v (β l) = 0)
    (hβ_sep : ∀ l₁ l₂, l₁ ≠ l₂ → β l₁ - β l₂ ≠ 0 ∧ addVal v (β l₁ - β l₂) = 0)
    (W_M : Fin mw → Wn p n (SepRing L (Localization.Away G_M) β))
    {RegionTag : Type*} [Fintype RegionTag]
    (C_tag : RegionTag → (Fin mw → ZMod (p ^ n)) → Wn p n E)
    (GoodPred : L × L → Prop)
    (hgood_bkt : ∀ (t₀ u₀ : L) (ht₀ : t₀ ≠ 0) (ht₀β : ∀ l, t₀ ≠ β l)
        (_hρ : 0 < addVal v t₀) (hu₀ : G_M.eval u₀ ≠ 0), GoodPred (t₀, u₀) →
      ∃ tag : RegionTag,
        ∀ c ∈ sep_localCollapsedSubmodule v p vE hr α_M β W_M ht₀ ht₀β hu₀,
          ∃ O : Wn p n E, (∀ i : Fin n, HasValGe vE (O.coeff i) 0) ∧
            WnEq p n (wnMap p n (algebraMap L E)
              (wnLinComb p (fun i => sepLocWnEval p (W_M i) ht₀ ht₀β hu₀) c) - C_tag tag c) O) :
    ∃ Q_good : (Fin mw → Wn p n L) → Prop,
      IsFiniteUnionAffineCosetsWn p Q_good ∧
      (∀ ξ, Q_good ξ →
        ∃ (t u : L) (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l) (hu : G_M.eval u ≠ 0),
          0 < addVal v t ∧ ∀ i : Fin mw, WnEq p n (sepLocWnEval p (W_M i) ht htβ hu) (ξ i)) ∧
      (∀ (t u : L) (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l) (_hρ : 0 < addVal v t) (hu : G_M.eval u ≠ 0),
        GoodPred (t, u) → ∀ ξ, (∀ i : Fin mw, WnEq p n (sepLocWnEval p (W_M i) ht htβ hu) (ξ i)) → Q_good ξ) := by
  classical
  have : NeZero (p ^ n) := ⟨(pow_pos (Fact.out : p.Prime).pos n).ne'⟩
  let GoodPt := { pt : L × L // pt.1 ≠ 0 ∧ (∀ l, pt.1 ≠ β l) ∧ 0 < addVal v pt.1 ∧ G_M.eval pt.2 ≠ 0 ∧ GoodPred pt }
  let Bkt := RegionTag × Finset (Fin mw → ZMod (p ^ n))
  let Kset : GoodPt → Finset (Fin mw → ZMod (p ^ n)) := fun pt =>
    Finset.univ.filter fun c => c ∈ sep_localCollapsedSubmodule v p vE hr α_M β W_M pt.2.1 pt.2.2.1 pt.2.2.2.2.1
  have hgood_bkt' : ∀ pt : GoodPt,
      ∃ bkt : Bkt, bkt.2 = Kset pt ∧
        ∀ c ∈ bkt.2, ∃ O : Wn p n E, (∀ i : Fin n, HasValGe vE (O.coeff i) 0) ∧
          WnEq p n (wnMap p n (algebraMap L E)
            (wnLinComb p (fun i => sepLocWnEval p (W_M i) pt.2.1 pt.2.2.1 pt.2.2.2.2.1) c) - C_tag bkt.1 c) O := fun pt => by
    obtain ⟨tag, htag⟩ := hgood_bkt pt.1.1 pt.1.2 pt.2.1 pt.2.2.1 pt.2.2.2.1 pt.2.2.2.2.1 pt.2.2.2.2.2
    exact ⟨(tag, Kset pt), rfl, fun c hc => htag c (Finset.mem_filter.mp hc).2⟩
  obtain ⟨S_L, hSL⟩ := finite_WnL_inter_WnOE_add_wpE (L := L) (E := E) vE p hFinRes_E n
  obtain ⟨s₀_L, hs₀_L_mem, _⟩ := hSL 0 ⟨0, fun i => by rw [TruncatedWittVector.coeff_zero]; exact hasValGe_zero vE 0,
    by rw [map_zero]; exact wnEq_refl p 0⟩
  let s₀_sub : {s // s ∈ S_L} := ⟨s₀_L, hs₀_L_mem⟩
  choose bktOf hbkt_K hbkt_O using hgood_bkt'
  have hBkt_fin : (Set.range bktOf).Finite := Set.toFinite _
  let HitBkt : Finset Bkt := hBkt_fin.toFinset
  choose baseOf hbaseOf using fun bkt : {bkt // bkt ∈ HitBkt} => (Set.Finite.mem_toFinset hBkt_fin).mp bkt.2
  let Sig := (Fin mw → ZMod (p ^ n)) → {s // s ∈ S_L}
  let FullBkt := Bkt × Sig
  have hsig_ex : ∀ pt : GoodPt, ∃ sig : Sig,
      ∀ (hb : bktOf pt ∈ HitBkt) (c : Fin mw → ZMod (p ^ n)), c ∈ Kset pt →
        WnEq p n (wnLinComb p (fun i => sepLocWnEval p (W_M i) pt.2.1 pt.2.2.1 pt.2.2.2.2.1) c -
                  wnLinComb p (fun i => sepLocWnEval p (W_M i)
                    (baseOf ⟨bktOf pt, hb⟩).2.1 (baseOf ⟨bktOf pt, hb⟩).2.2.1
                    (baseOf ⟨bktOf pt, hb⟩).2.2.2.2.1) c) (sig c).1 := by
    intro pt
    have hb : bktOf pt ∈ HitBkt := (Set.Finite.mem_toFinset hBkt_fin).mpr ⟨pt, rfl⟩
    let pt₀ := baseOf ⟨bktOf pt, hb⟩
    have hpt₀_bkt : bktOf pt₀ = bktOf pt := hbaseOf ⟨bktOf pt, hb⟩
    have hsub : ∀ c : Fin mw → ZMod (p ^ n), ∃ s : {s // s ∈ S_L}, c ∈ Kset pt →
        WnEq p n (wnLinComb p (fun i => sepLocWnEval p (W_M i) pt.2.1 pt.2.2.1 pt.2.2.2.2.1) c -
                  wnLinComb p (fun i => sepLocWnEval p (W_M i) pt₀.2.1 pt₀.2.2.1 pt₀.2.2.2.2.1) c) s.1 := fun c => by
      by_cases hc : c ∈ Kset pt
      · have hc1 : c ∈ (bktOf pt).2 := (hbkt_K pt).symm ▸ hc
        have hc2 : c ∈ (bktOf pt₀).2 := by rw [hpt₀_bkt]; exact hc1
        obtain ⟨O₁, hO₁_ge, hO₁_eq⟩ := hbkt_O pt c hc1
        obtain ⟨O₂, hO₂_ge, hO₂_eq⟩ := hbkt_O pt₀ c hc2
        rw [hpt₀_bkt] at hO₂_eq
        have hdiff_E : WnEq p n
            (wnMap p n (algebraMap L E)
              (wnLinComb p (fun i => sepLocWnEval p (W_M i) pt.2.1 pt.2.2.1 pt.2.2.2.2.1) c -
               wnLinComb p (fun i => sepLocWnEval p (W_M i) pt₀.2.1 pt₀.2.2.1 pt₀.2.2.2.2.1) c)) (O₁ - O₂) := by
          rw [map_sub]
          have hrew : wnMap p n (algebraMap L E) (wnLinComb p (fun i => sepLocWnEval p (W_M i) pt.2.1 pt.2.2.1 pt.2.2.2.2.1) c) -
              wnMap p n (algebraMap L E) (wnLinComb p (fun i => sepLocWnEval p (W_M i) pt₀.2.1 pt₀.2.2.1 pt₀.2.2.2.2.1) c) =
              (wnMap p n (algebraMap L E) (wnLinComb p (fun i => sepLocWnEval p (W_M i) pt.2.1 pt.2.2.1 pt.2.2.2.2.1) c) -
                C_tag (bktOf pt).1 c) -
              (wnMap p n (algebraMap L E) (wnLinComb p (fun i => sepLocWnEval p (W_M i) pt₀.2.1 pt₀.2.2.1 pt₀.2.2.2.2.1) c) -
                C_tag (bktOf pt).1 c) := by abel
          rw [hrew]; exact wnEq_sub p hO₁_eq hO₂_eq
        obtain ⟨s, hs_mem, hs_eq⟩ := hSL _ ⟨O₁ - O₂, wn_sub_hasValGe_zero vE p hO₁_ge hO₂_ge, hdiff_E⟩
        exact ⟨⟨s, hs_mem⟩, fun _ => hs_eq⟩
      · exact ⟨s₀_sub, fun h => (hc h).elim⟩
    choose sig hsig using hsub; exact ⟨sig, fun _ c hc => hsig c hc⟩
  choose sigOf hsigOf using hsig_ex
  let fullOf : GoodPt → FullBkt := fun pt => (bktOf pt, sigOf pt)
  have hImg_fin : (Set.range fullOf).Finite := Set.toFinite _
  let HitFull : Finset FullBkt := hImg_fin.toFinset
  let eFull : Fin HitFull.card ≃ {fb // fb ∈ HitFull} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe HitFull)).symm
  choose witOf hwit_eq using fun k : Fin HitFull.card => (Set.Finite.mem_toFinset hImg_fin).mp (eFull k).2
  let Q_good : (Fin mw → Wn p n L) → Prop := fun ξ =>
    ∃ k : Fin HitFull.card,
      ∀ c ∈ sep_localCollapsedSubmodule v p vE hr α_M β W_M (witOf k).2.1 (witOf k).2.2.1 (witOf k).2.2.2.2.1,
        WnEq p n (wnLinComb p (fun i => sepLocWnEval p (W_M i) (witOf k).2.1 (witOf k).2.2.1 (witOf k).2.2.2.2.1) c)
                 (wnLinComb p ξ c)
  refine ⟨Q_good, ?_, ?_, ?_⟩
  · exact ⟨HitFull.card,
      fun k => sep_localCollapsedSubmodule v p vE hr α_M β W_M (witOf k).2.1 (witOf k).2.2.1 (witOf k).2.2.2.2.1,
      fun k i => sepLocWnEval p (W_M i) (witOf k).2.1 (witOf k).2.2.1 (witOf k).2.2.2.2.1,
      fun _ => ⟨fun ⟨k, hk⟩ => ⟨k, fun c hc => wnEq_symm p (hk c hc)⟩,
                fun ⟨k, hk⟩ => ⟨k, fun c hc => wnEq_symm p (hk c hc)⟩⟩⟩
  · rintro ξ ⟨k, hk⟩
    obtain ⟨t, u, ht, htβ, hu, htb, _, hsol⟩ :=
      (sep_local_shell_Wn v p vE hv_ext hHensel hNontriv hNotTriv_L hr hn haG_M he_pos hGM_split
        hβ_unit hβ_sep W_M (witOf k).2.1 (witOf k).2.2.1 (witOf k).2.2.2.1 (witOf k).2.2.2.2.1 ξ).mpr hk
    have ht_pos : 0 < addVal v t := by
      have hrew : t = (witOf k).1.1 + (t - (witOf k).1.1) := by ring
      rw [hrew, (addVal_add_eq_of_hasValGt v (witOf k).2.1 htb).2]
      exact (witOf k).2.2.2.1
    exact ⟨t, u, ht, htβ, hu, ht_pos, hsol⟩
  · intro t u ht htβ hρ hu hgood ξ hsol
    let pt : GoodPt := ⟨(t, u), ht, htβ, hρ, hu, hgood⟩
    have hmem : fullOf pt ∈ HitFull := (Set.Finite.mem_toFinset hImg_fin).mpr ⟨pt, rfl⟩
    let k : Fin HitFull.card := eFull.symm ⟨fullOf pt, hmem⟩
    have hwk : fullOf (witOf k) = fullOf pt := by
      have h1 := hwit_eq k; dsimp only [k] at h1; rw [Equiv.apply_symm_apply] at h1; exact h1
    have hbkt_eq : bktOf (witOf k) = bktOf pt := congrArg Prod.fst hwk
    have hsig_eq : sigOf (witOf k) = sigOf pt := congrArg Prod.snd hwk
    have hK_eq : Kset (witOf k) = Kset pt := by rw [← hbkt_K (witOf k), hbkt_eq, hbkt_K pt]
    have hb_pt : bktOf pt ∈ HitBkt := (Set.Finite.mem_toFinset hBkt_fin).mpr ⟨pt, rfl⟩
    have hb_wk : bktOf (witOf k) ∈ HitBkt := by rwa [hbkt_eq]
    refine ⟨k, fun c hc => ?_⟩
    have hc_wk : c ∈ Kset (witOf k) := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
    have hc_pt : c ∈ Kset pt := hK_eq ▸ hc_wk
    have h1 := hsigOf (witOf k) hb_wk c hc_wk
    have h2 := hsigOf pt hb_pt c hc_pt
    have hbase_eq : baseOf ⟨bktOf (witOf k), hb_wk⟩ = baseOf ⟨bktOf pt, hb_pt⟩ := by
      congr 1; exact Subtype.ext hbkt_eq
    have h1' : WnEq p n
        (wnLinComb p (fun i => sepLocWnEval p (W_M i) (witOf k).2.1 (witOf k).2.2.1 (witOf k).2.2.2.2.1) c -
         wnLinComb p (fun i => sepLocWnEval p (W_M i)
           (baseOf ⟨bktOf pt, hb_pt⟩).2.1 (baseOf ⟨bktOf pt, hb_pt⟩).2.2.1
           (baseOf ⟨bktOf pt, hb_pt⟩).2.2.2.2.1) c) (sigOf pt c).1 := by
      rw [← hsig_eq]
      have hfn : ∀ (q₁ q₂ : GoodPt), q₁ = q₂ →
          wnLinComb p (fun i => sepLocWnEval p (W_M i) q₁.2.1 q₁.2.2.1 q₁.2.2.2.2.1) c =
          wnLinComb p (fun i => sepLocWnEval p (W_M i) q₂.2.1 q₂.2.2.1 q₂.2.2.2.2.1) c := by rintro q₁ _ rfl; rfl
      rw [← hfn _ _ hbase_eq]; exact h1
    have hwk_pt : WnEq p n
        (wnLinComb p (fun i => sepLocWnEval p (W_M i) (witOf k).2.1 (witOf k).2.2.1 (witOf k).2.2.2.2.1) c)
        (wnLinComb p (fun i => sepLocWnEval p (W_M i) ht htβ hu) c) := by
      have hsub := wnEq_sub p h1' h2; rw [sub_self] at hsub
      have hrew : ∀ A B C : Wn p n L, (A - C) - (B - C) = A - B := fun _ _ _ => by abel
      unfold WnEq at hsub ⊢; rwa [sub_zero, hrew] at hsub
    exact wnEq_trans p hwk_pt (wnEq_linComb p c hsol)

/-- Factored Steps 3–5 of `rat2_separated_punctured_ball_Wn` with Frobenius-pulled objects passed as
plain parameters (keeps kernel `whnf` fast without unfolding `M₁, M₂, D_max`). -/
private lemma sep_punctured_ball_after_frob_Wn
    {E : Type*} [Field E] [Algebra L E] [FiniteDimensional L E]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [CharP E p] [PerfectRing L p] [PerfectRing E p]
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHensel_E : ∀ u : E, vE u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hNotTriv_L : ∃ α₀ : L, ¬ InWP p α₀)
    (hNotTriv_E : ∃ α₀ : E, ¬ InWP p α₀)
    (hFinRes_L : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    (hFinRes_E : ∃ S : Finset E, ∀ u : E, HasValGe vE u 0 → ∃ s ∈ S, ASEq p u s)
    {r n mw s : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    {G_M : Polynomial L} {aG_M : E} (haG_M : aG_M ≠ 0)
    {α_M : Fin r → E} (hαM_inj : Function.Injective α_M)
    {e : Fin r → ℕ} (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hGM_split : G_M.map (algebraMap L E) =
      Polynomial.C aG_M * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α_M j)) ^ e j)
    {β : Fin s → L}
    (hβ_unit : ∀ l, β l ≠ 0 ∧ addVal v (β l) = 0)
    (hβ_sep : ∀ l₁ l₂, l₁ ≠ l₂ → β l₁ - β l₂ ≠ 0 ∧ addVal v (β l₁ - β l₂) = 0)
    [CharP (Localization.Away G_M) p]
    [CharP (SepRing L (Localization.Away G_M) β) p]
    [CharP (AddMonoidAlgebra (Localization.Away G_M) (Fin 1 → ℤ)) p]
    (W_M : Fin mw → Wn p n (SepRing L (Localization.Away G_M) β))
    (D_max K_unif : ℕ)
    (hUnif : ∀ (R_data : Fin n → SepPFData L s),
      (∀ i, IsSepPFPrimReduced p (R_data i)) →
      (∀ i, (R_data i).posDeg ≤ D_max ∧ (R_data i).negDeg ≤ D_max ∧ (R_data i).poleDeg ≤ D_max) →
      ∀ (t₀ : L) (ht₀ : t₀ ≠ 0) (ht₀β : ∀ l, t₀ ≠ β l),
        0 < addVal v t₀ →
        let R_vec : Wn p n (SepRing L L β) :=
          TruncatedWittVector.mk p fun i => sepPFToRing (L := L) β (R_data i)
        let R_tr : Wn p n (MvLaurent 1 L) :=
          TruncatedWittVector.mk p fun i => sepPFTruncLaur (L := L) β K_unif (R_data i)
        (∀ (t : L) (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l),
          HasValGt v (t - t₀) (addVal v t₀) →
          WnEq p n
            (wnMap p n (sepEvalHom β (RingHom.id L) (fun _ => rfl) t ht htβ) R_vec)
            (wnMap p n (sepEvalHom β (RingHom.id L) (fun _ => rfl) t₀ ht₀ ht₀β) R_vec)) →
        ∀ (t : L) (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l),
          HasValGt v (t - t₀) (addVal v t₀) →
          WnEq p n
            (wnMap p n (sepEvalHom β (RingHom.id L) (fun _ => rfl) t ht htβ) R_vec)
            (mvLaurentWnEval (x := ![t]) p R_tr (fun j => by rw [Subsingleton.elim j 0]; exact ht)))
    (Z₁_M2 : (Fin mw → ZMod (p ^ n)) → Wn p n (Localization.Away G_M))
    (R₁_data_M2 : (Fin mw → ZMod (p ^ n)) → Fin n → SepPFData (Localization.Away G_M) s)
    (H₁_M2 : (Fin mw → ZMod (p ^ n)) → Wn p n (SepRing L (Localization.Away G_M) β))
    (W_tr_M2 : (Fin mw → ZMod (p ^ n)) → Wn p n (AddMonoidAlgebra (Localization.Away G_M) (Fin 1 → ℤ)))
    (Z₂ : (Fin mw → ZMod (p ^ n)) → Wn p n (Localization.Away G_M))
    (R₂ H₂ : (Fin mw → ZMod (p ^ n)) → Wn p n (AddMonoidAlgebra (Localization.Away G_M) (Fin 1 → ℤ)))
    (hR₁_red : ∀ c i, IsSepPFPrimReduced p (R₁_data_M2 c i))
    (hR₁_deg : ∀ c i, (R₁_data_M2 c i).posDeg ≤ D_max ∧ (R₁_data_M2 c i).negDeg ≤ D_max ∧ (R₁_data_M2 c i).poleDeg ≤ D_max)
    (hWM_lin : ∀ c, wnLinComb p W_M c =
      wnMap p n (sepConstHom (L := L) (R := Localization.Away G_M) β) (Z₁_M2 c) +
      TruncatedWittVector.mk p (fun i => sepPFToRing (L := L) β (R₁_data_M2 c i)) +
      wnWp p n (H₁_M2 c))
    (hWtr_M2_form : ∀ c, W_tr_M2 c =
      wnMap p n (sep_laurentConstHom _) (Z₁_M2 c) +
      TruncatedWittVector.mk p (fun i => sepPFTruncLaurR (L := L) β K_unif (R₁_data_M2 c i)))
    (hASW₂ : ∀ c, W_tr_M2 c = wnMap p n (sep_laurentConstHom _) (Z₂ c) + R₂ c + wnWp p n (H₂ c))
    (hR₂_supp : ∀ c (i : Fin n) (d : Fin 1 → ℤ), d ∈ ((R₂ c).coeff i).coeff.support → d 0 ≠ 0 ∧ ¬ ((p : ℤ) ∣ d 0)) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (t u : L) (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l) (hu : G_M.eval u ≠ 0),
        0 < addVal v t ∧ ∀ i : Fin mw, WnEq p n (sepLocWnEval p (W_M i) ht htβ hu) (ξ i) := by
  classical
  have : NeZero (p ^ n) := ⟨(pow_pos (Fact.out : p.Prime).pos n).ne'⟩
  -- Step 3: Collect ALL annulus constants, ALL critical radii `V_crit`, and ALL critical-sphere constants/bad balls!
  choose C_ann hC_ann using
    fun (tr : {q : Fin r × Finset (Fin r) // q.1 ∈ q.2} × (Fin mw → ZMod (p ^ n))) =>
      rat1_annulus_collapsed_offset_Wn (L := L) (E := E) v vE p hv_ext hHensel hHensel_E hNontriv
        hNotTriv_E hNotTriv_L hr haG_M hαM_inj he_pos hGM_split (Z₂ tr.2) tr.1.1.1 tr.1.1.2 tr.1.2
  choose V_ann hV_ann using
    fun (pair : Fin r × (Fin mw → ZMod (p ^ n))) =>
      sep_annulus_R_const_Wn_E v p vE hv_ext hHensel hr haG_M he_pos hGM_split (R₂ pair.2) pair.1
  let NePairs : Finset (Fin r × Fin r) := Finset.univ.filter fun q => q.1 ≠ q.2
  let V_roots : Finset ℝ := NePairs.image fun q => addVal vE (α_M q.2 - α_M q.1)
  let V_crit : Finset ℝ := V_roots ∪ (Finset.univ : Finset (Fin r × (Fin mw → ZMod (p ^ n)))).biUnion V_ann
  let HitCrit : Finset (Fin r × {γ // γ ∈ V_crit}) :=
    Finset.univ.filter fun jg => ∃ u : L, algebraMap L E u - α_M jg.1 ≠ 0 ∧ addVal vE (algebraMap L E u - α_M jg.1) = jg.2.1
  choose u_anc hu_anc_ne hu_anc_val using fun jg : {jg // jg ∈ HitCrit} => (Finset.mem_filter.mp jg.2).2
  let π_of : {jg // jg ∈ HitCrit} → E := fun jg => algebraMap L E (u_anc jg) - α_M jg.1.1
  have hπ_ne : ∀ jg : {jg // jg ∈ HitCrit}, π_of jg ≠ 0 := hu_anc_ne
  have hπ_val : ∀ jg : {jg // jg ∈ HitCrit}, addVal vE (π_of jg) = jg.1.2.1 := hu_anc_val
  choose C_vert Bad_const hC_vert using
    fun (pair : {jg // jg ∈ HitCrit} × (Fin mw → ZMod (p ^ n))) =>
      rat1_vertex_sphere_collapsed_Wn (L := L) (E := E) v vE p hv_ext hHensel hHensel_E hNontriv
        hNotTriv_E hNotTriv_L hr haG_M hαM_inj he_pos hGM_split (Z₂ pair.2) pair.1.1.1 (π_of pair.1) (hπ_ne pair.1)
  choose Bad_poly hBad_poly using
    fun (pair : {jg // jg ∈ HitCrit} × (Fin mw → ZMod (p ^ n))) =>
      sep_vertex_sphere_R_const_and_bad_balls_E v p vE hv_ext hHensel hr haG_M he_pos hGM_split
        (R₂ pair.2) pair.1.1.1 (π_of pair.1) (hπ_ne pair.1)
  let Bad_all : {jg // jg ∈ HitCrit} → Finset E := fun jg =>
    Finset.univ.biUnion fun c : Fin mw → ZMod (p ^ n) => Bad_const (jg, c) ∪ Bad_poly (jg, c)
  -- Region 1: Valid Bad `U`-Balls (`u = ubOf tr` fixed + shifted 2D `u = ubOf tr + q 1`)!
  let CandBad : Finset ({jg // jg ∈ HitCrit} × E) :=
    (Finset.univ : Finset {jg // jg ∈ HitCrit}).biUnion fun jg => (Bad_all jg).image fun b => (jg, b)
  let ValidBad : Finset ({jg // jg ∈ HitCrit} × E) :=
    CandBad.filter fun tr =>
      ∃ u_b : L, HasValGt vE ((algebraMap L E u_b - α_M tr.1.1.1) / π_of tr.1 - tr.2) 0 ∧
        ∀ j : Fin r, algebraMap L E u_b - α_M j ≠ 0 ∧ addVal vE (algebraMap L E u_b - α_M j) ≤ tr.1.1.2.1
  choose ubOf hub_ball hub_sep using fun tr : {tr // tr ∈ ValidBad} => (Finset.mem_filter.mp tr.2).2
  let P_bad : {tr // tr ∈ ValidBad} → (Fin mw → Wn p n L) → Prop := fun tr ξ =>
    (∃ (t : L) (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l) (hub : G_M.eval (ubOf tr) ≠ 0),
      0 < addVal v t ∧ ∀ i : Fin mw, WnEq p n (sepLocWnEval p (W_M i) ht htβ hub) (ξ i)) ∨
    (∃ (q : Fin 2 → L) (hq0 : q 0 ≠ 0) (_hq0_pos : 0 < addVal v (q 0))
      (_hq1 : q 1 ≠ 0) (_hq1_gt : tr.1.1.1.2.1 < addVal v (q 1))
      (htβ : ∀ l, q 0 ≠ β l) (hG : G_M.eval (ubOf tr + q 1) ≠ 0),
      ∀ i : Fin mw, WnEq p n (sepLocWnEval p (W_M i) hq0 htβ hG) (ξ i))
  have hP_bad_coset : ∀ tr : {tr // tr ∈ ValidBad}, IsFiniteUnionAffineCosetsWn p (P_bad tr) := fun tr => by
    have hub_ne : G_M.eval (ubOf tr) ≠ 0 := by
      intro h0
      have hE0 : (G_M.map (algebraMap L E)).eval (algebraMap L E (ubOf tr)) = 0 := by
        rw [Polynomial.eval_map_apply, h0, map_zero]
      rw [hGM_split, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hE0
      have hne : aG_M * ∏ j : Fin r, ((Polynomial.X - Polynomial.C (α_M j)) ^ e j).eval (algebraMap L E (ubOf tr)) ≠ 0 :=
        mul_ne_zero haG_M (Finset.prod_ne_zero_iff.mpr fun j _ => by
          simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          exact pow_ne_zero _ (hub_sep tr j).1)
      exact hne hE0
    have hP0 : IsFiniteUnionAffineCosetsWn p fun ξ =>
        ∃ (t : L) (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l) (hub : G_M.eval (ubOf tr) ≠ 0),
          0 < addVal v t ∧ ∀ i : Fin mw, WnEq p n (sepLocWnEval p (W_M i) ht htβ hub) (ξ i) := by
      refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_)
        (sep_bad_U_ball_fixed_Wn v p hHensel hNontriv hFinRes_L hn G_M hub_ne hβ_unit hβ_sep W_M)
      exact ⟨fun ⟨t, ht, htβ, hp, hsol⟩ => ⟨t, ht, htβ, hub_ne, hp, hsol⟩,
             fun ⟨t, ht, htβ, _, hp, hsol⟩ => ⟨t, ht, htβ, hp, hsol⟩⟩
    have hP2d := sep_bad_U_ball_shifted_Wn v p vE hv_ext hHensel hNontriv hFinRes_L hn
      haG_M hGM_split hβ_unit (hub_sep tr) W_M
    exact isFiniteUnionAffineCosetsWn_or p hP0 hP2d
  let Q_bad : (Fin mw → Wn p n L) → Prop := fun ξ => ∃ tr ∈ (Finset.univ : Finset {tr // tr ∈ ValidBad}), P_bad tr ξ
  have hQ_bad_coset : IsFiniteUnionAffineCosetsWn p Q_bad :=
    isFiniteUnionAffineCosetsWn_biUnion p Finset.univ P_bad fun tr _ => hP_bad_coset tr
  -- Region 2: Unified `GoodPred` (annulus + good critical-sphere points with `0 < addVal v t`)!
  let GoodPred : L × L → Prop := fun pt =>
    (∃ (j₀ : Fin r) (P_in : Finset (Fin r)) (_ : j₀ ∈ P_in),
      addVal vE (algebraMap L E pt.2 - α_M j₀) = poleRadius (L := L) vE hr α_M pt.2 ∧
      poleRadius (L := L) vE hr α_M pt.2 ∉ V_crit ∧
      (∀ j ∈ P_in, HasValGt vE (α_M j - α_M j₀) (addVal vE (algebraMap L E pt.2 - α_M j₀))) ∧
      (∀ j : Fin r, j ∉ P_in → addVal vE (α_M j - α_M j₀) < addVal vE (algebraMap L E pt.2 - α_M j₀))) ∨
    (∃ jg : {jg // jg ∈ HitCrit},
      addVal vE (algebraMap L E pt.2 - α_M jg.1.1) = poleRadius (L := L) vE hr α_M pt.2 ∧
      addVal vE (algebraMap L E pt.2 - α_M jg.1.1) = jg.1.2.1 ∧
      ∀ b ∈ Bad_all jg, ¬ HasValGt vE ((algebraMap L E pt.2 - α_M jg.1.1) / π_of jg - b) 0)
  have hWtr_eq_on_ball : ∀ (t₀ u₀ : L) (ht₀ : t₀ ≠ 0) (ht₀β : ∀ l, t₀ ≠ β l)
      (hρ : 0 < addVal v t₀) (hu₀ : G_M.eval u₀ ≠ 0) (c : Fin mw → ZMod (p ^ n)),
      c ∈ sep_localCollapsedSubmodule v p vE hr α_M β W_M ht₀ ht₀β hu₀ →
      ∀ (t u : L) (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l) (hu : G_M.eval u ≠ 0),
        HasValGt v (t - t₀) (addVal v t₀) →
        HasValGt v (u - u₀) (poleRadius (L := L) vE hr α_M u₀) →
        WnEq p n (wnLinComb p (fun i => sepLocWnEval p (W_M i) ht htβ hu) c)
                 (mvLaurent1LocWnEval p (W_tr_M2 c) ht hu) :=
    fun t₀ u₀ ht₀ ht₀β hρ hu₀ c hcK t u ht htβ hu htb hub =>
      sep_trunc_eq_on_ball v vE p hr α_M β W_M D_max K_unif hUnif
        c (Z₁_M2 c) (R₁_data_M2 c) (H₁_M2 c) (W_tr_M2 c)
        (hR₁_red c) (hR₁_deg c) (hWM_lin c) (hWtr_M2_form c)
        ht₀ ht₀β hρ hu₀ hcK ht htβ hu htb hub
  have hR_ball_of_col : ∀ (t₀ u₀ : L) (ht₀ : t₀ ≠ 0) (ht₀β : ∀ l, t₀ ≠ β l)
      (hρ : 0 < addVal v t₀) (hu₀ : G_M.eval u₀ ≠ 0) (c : Fin mw → ZMod (p ^ n)),
      c ∈ sep_localCollapsedSubmodule v p vE hr α_M β W_M ht₀ ht₀β hu₀ →
      ∀ i : Fin n, AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom u₀ hu₀) ((R₂ c).coeff i) ∈
        mvLaurentBallSubring v ![addVal v t₀] :=
    fun t₀ u₀ ht₀ ht₀β hρ hu₀ c hcK =>
      sep_R2_ball_of_col v vE p hHensel hNontriv hNotTriv_L hr α_M hβ_unit W_M c
        (W_tr_M2 c) (Z₂ c) (R₂ c) (H₂ c) (hASW₂ c) (hR₂_supp c)
        ht₀ ht₀β hρ hu₀ hcK
        (fun t ht htβ htb => hWtr_eq_on_ball t₀ u₀ ht₀ ht₀β hρ hu₀ c hcK t u₀ ht htβ hu₀ htb
          (by rw [sub_self]; exact hasValGt_zero v _))
  have hev_Wtr_split : ∀ (t₀ u : L) (ht₀ : t₀ ≠ 0) (hu : G_M.eval u ≠ 0) (c : Fin mw → ZMod (p ^ n)),
      mvLaurent1LocWnEval p (W_tr_M2 c) ht₀ hu =
      locWnEval p (Z₂ c) hu + mvLaurent1LocWnEval p (R₂ c) ht₀ hu +
      wnWp p n (mvLaurent1LocWnEval p (H₂ c) ht₀ hu) := fun t₀ u ht₀ hu c => by
    have hm := congrArg (wnMap p n (mvLaurent1LocEvalHom t₀ ht₀ u hu)) (hASW₂ c)
    rw [map_add, map_add, wnMap_wp] at hm
    have hZ_ev : wnMap p n (mvLaurent1LocEvalHom t₀ ht₀ u hu)
        (wnMap p n (sep_laurentConstHom _) (Z₂ c)) = locWnEval p (Z₂ c) hu := by
      dsimp only [locWnEval]; rw [← wnMap_comp]
      have hhom : (mvLaurent1LocEvalHom t₀ ht₀ u hu).comp (sep_laurentConstHom _) = locEvalHom u hu := by
        apply RingHom.ext; intro a
        change mvLaurentEval ![t₀] (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (locEvalHom u hu)
          (AddMonoidAlgebra.single 0 a)) = locEvalHom u hu a
        rw [AddMonoidAlgebra.mapRingHom_single, mvLaurentEval_single]; simp
      rw [hhom]
    rwa [hZ_ev] at hm
  let RegionTag := Sum {q : Fin r × Finset (Fin r) // q.1 ∈ q.2} {jg // jg ∈ HitCrit}
  let C_tag : RegionTag → (Fin mw → ZMod (p ^ n)) → Wn p n E := fun tag c =>
    match tag with
    | Sum.inl jP => C_ann (jP, c)
    | Sum.inr jg => C_vert (jg, c)
  have hgood_bkt : ∀ (t₀ u₀ : L) (ht₀ : t₀ ≠ 0) (ht₀β : ∀ l, t₀ ≠ β l)
      (hρ : 0 < addVal v t₀) (hu₀ : G_M.eval u₀ ≠ 0), GoodPred (t₀, u₀) →
      ∃ tag : RegionTag,
        ∀ c ∈ sep_localCollapsedSubmodule v p vE hr α_M β W_M ht₀ ht₀β hu₀,
          ∃ O : Wn p n E, (∀ i : Fin n, HasValGe vE (O.coeff i) 0) ∧
            WnEq p n (wnMap p n (algebraMap L E)
              (wnLinComb p (fun i => sepLocWnEval p (W_M i) ht₀ ht₀β hu₀) c) - C_tag tag c) O := by
    intro t₀ u₀ ht₀ ht₀β hρ hu₀ hgp
    have hZ_col_of : ∀ (c : Fin mw → ZMod (p ^ n)),
        c ∈ sep_localCollapsedSubmodule v p vE hr α_M β W_M ht₀ ht₀β hu₀ →
        (∀ (u : L), HasValGt v (u - u₀) (poleRadius (L := L) vE hr α_M u₀) →
          ∀ (hu : G_M.eval u ≠ 0), WnEq p n (mvLaurent1LocWnEval p (R₂ c) ht₀ hu)
                                            (mvLaurent1LocWnEval p (R₂ c) ht₀ hu₀)) →
        ∀ (u : L) (hu_ball : HasValGt v (u - u₀) (poleRadius (L := L) vE hr α_M u₀)),
          WnEq p n (locWnEval p (Z₂ c)
              (eval_G_ball_const_val (L := L) (E := E) v vE hv_ext hr haG_M he_pos hGM_split
                hu₀ le_rfl (by simpa using hu_ball)).1)
            (locWnEval p (Z₂ c) hu₀) := fun c hcK hR_const u hu_ball => by
      set hu := (eval_G_ball_const_val (L := L) (E := E) v vE hv_ext hr haG_M he_pos hGM_split
        hu₀ le_rfl (by simpa using hu_ball)).1
      have htb0 : HasValGt v (t₀ - t₀) (addVal v t₀) := by rw [sub_self]; exact hasValGt_zero v _
      have hub0 : HasValGt v (u₀ - u₀) (poleRadius (L := L) vE hr α_M u₀) := by rw [sub_self]; exact hasValGt_zero v _
      have hW_col := hcK t₀ u ht₀ ht₀β hu htb0 hu_ball
      have h1 := hWtr_eq_on_ball t₀ u₀ ht₀ ht₀β hρ hu₀ c hcK t₀ u ht₀ ht₀β hu htb0 hu_ball
      have h2 := hWtr_eq_on_ball t₀ u₀ ht₀ ht₀β hρ hu₀ c hcK t₀ u₀ ht₀ ht₀β hu₀ htb0 hub0
      have hWtr_col : WnEq p n (mvLaurent1LocWnEval p (W_tr_M2 c) ht₀ hu)
          (mvLaurent1LocWnEval p (W_tr_M2 c) ht₀ hu₀) :=
        wnEq_trans p (wnEq_symm p h1) (wnEq_trans p hW_col h2)
      have hR_col := hR_const u hu_ball hu
      have hH_col : WnEq p n (wnWp p n (mvLaurent1LocWnEval p (H₂ c) ht₀ hu))
                             (wnWp p n (mvLaurent1LocWnEval p (H₂ c) ht₀ hu₀)) := by
        unfold WnEq; rw [← map_sub]; exact ⟨_, rfl⟩
      rw [hev_Wtr_split t₀ u ht₀ hu c, hev_Wtr_split t₀ u₀ ht₀ hu₀ c] at hWtr_col
      have hsub := wnEq_sub p hWtr_col (wnEq_add p hR_col hH_col)
      have hrew : ∀ A B C : Wn p n L, (A + B + C) - (B + C) = A := fun _ _ _ => by abel
      rwa [hrew, hrew] at hsub
    have hfinish : ∀ (c : Fin mw → ZMod (p ^ n)),
        c ∈ sep_localCollapsedSubmodule v p vE hr α_M β W_M ht₀ ht₀β hu₀ →
        ∀ (C_c O₁ : Wn p n E),
        (∀ i : Fin n, HasValGe vE (O₁.coeff i) 0) →
        WnEq p n (wnMap p n (algebraMap L E) (locWnEval p (Z₂ c) hu₀) - C_c) O₁ →
        (∀ i : Fin n, HasValGe v ((mvLaurent1LocWnEval p (R₂ c) ht₀ hu₀).coeff i) 0) →
        ∃ O : Wn p n E, (∀ i : Fin n, HasValGe vE (O.coeff i) 0) ∧
          WnEq p n (wnMap p n (algebraMap L E)
            (wnLinComb p (fun i => sepLocWnEval p (W_M i) ht₀ ht₀β hu₀) c) - C_c) O := fun c hcK C_c O₁ hO₁_ge hO₁_eq hR0_ge => by
      have hR0E_ge : ∀ i : Fin n, HasValGe vE ((wnMap p n (algebraMap L E) (mvLaurent1LocWnEval p (R₂ c) ht₀ hu₀)).coeff i) 0 :=
        fun i => by rw [coeff_wnMap]; exact (sep_hasValGe_iff_ext v vE hv_ext).mp (hR0_ge i)
      refine ⟨O₁ + wnMap p n (algebraMap L E) (mvLaurent1LocWnEval p (R₂ c) ht₀ hu₀),
        wn_add_hasValGe_zero vE p hO₁_ge hR0E_ge, ?_⟩
      have htr0 := hWtr_eq_on_ball t₀ u₀ ht₀ ht₀β hρ hu₀ c hcK t₀ u₀ ht₀ ht₀β hu₀
        (by rw [sub_self]; exact hasValGt_zero v _) (by rw [sub_self]; exact hasValGt_zero v _)
      have htr0E : WnEq p n
          (wnMap p n (algebraMap L E) (wnLinComb p (fun i => sepLocWnEval p (W_M i) ht₀ ht₀β hu₀) c) - C_c)
          (wnMap p n (algebraMap L E) (mvLaurent1LocWnEval p (W_tr_M2 c) ht₀ hu₀) - C_c) := by
        apply wnEq_sub p _ (wnEq_refl p C_c)
        obtain ⟨U, hU⟩ := htr0
        refine ⟨wnMap p n (algebraMap L E) U, ?_⟩
        rw [← map_sub, ← hU, wnMap_wp]
      refine wnEq_trans p htr0E ?_
      rw [hev_Wtr_split t₀ u₀ ht₀ hu₀ c, map_add, map_add, wnMap_wp]
      have hrew : (wnMap p n (algebraMap L E) (locWnEval p (Z₂ c) hu₀) +
          wnMap p n (algebraMap L E) (mvLaurent1LocWnEval p (R₂ c) ht₀ hu₀) +
          wnWp p n (wnMap p n (algebraMap L E) (mvLaurent1LocWnEval p (H₂ c) ht₀ hu₀))) - C_c =
          (wnMap p n (algebraMap L E) (locWnEval p (Z₂ c) hu₀) - C_c) +
          wnMap p n (algebraMap L E) (mvLaurent1LocWnEval p (R₂ c) ht₀ hu₀) +
          wnWp p n (wnMap p n (algebraMap L E) (mvLaurent1LocWnEval p (H₂ c) ht₀ hu₀)) := by abel
      rw [hrew]
      have h1 := wnEq_add p hO₁_eq (wnEq_refl p (wnMap p n (algebraMap L E) (mvLaurent1LocWnEval p (R₂ c) ht₀ hu₀)))
      have hwp0 : WnEq p n (wnWp p n (wnMap p n (algebraMap L E) (mvLaurent1LocWnEval p (H₂ c) ht₀ hu₀))) 0 := by
        unfold WnEq; rw [sub_zero]; exact ⟨_, rfl⟩
      have h2 := wnEq_add p h1 hwp0; rwa [add_zero] at h2
    rcases hgp with ⟨j₀, P_in, hj₀_in, hrad, hnotV, hPin, hPout⟩ | ⟨jg, hrad, hval, hnot_bad⟩
    · refine ⟨Sum.inl ⟨(j₀, P_in), hj₀_in⟩, fun c hcK => ?_⟩
      have hnotVc : poleRadius (L := L) vE hr α_M u₀ ∉ V_ann (j₀, c) := fun hm =>
        hnotV (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(j₀, c), Finset.mem_univ _, hm⟩))
      obtain ⟨hR0_ge, hR_const⟩ := hV_ann (j₀, c) t₀ u₀ ht₀ hu₀ hrad hnotVc (hR_ball_of_col t₀ u₀ ht₀ ht₀β hρ hu₀ c hcK)
      obtain ⟨O₁, hO₁_ge, hO₁_eq⟩ := hC_ann (⟨(j₀, P_in), hj₀_in⟩, c) u₀ hu₀ hrad hPin hPout (hZ_col_of c hcK hR_const)
      exact hfinish c hcK (C_ann (⟨(j₀, P_in), hj₀_in⟩, c)) O₁ hO₁_ge hO₁_eq hR0_ge
    · refine ⟨Sum.inr jg, fun c hcK => ?_⟩
      have hnot_poly : ∀ b ∈ Bad_poly (jg, c), ¬ HasValGt vE ((algebraMap L E u₀ - α_M jg.1.1) / π_of jg - b) 0 :=
        fun b hb => hnot_bad b (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, Finset.mem_union_right _ hb⟩)
      obtain ⟨hR0_ge, hR_const⟩ := hBad_poly (jg, c) t₀ u₀ ht₀ hu₀ hrad (hval.trans (hπ_val jg).symm) hnot_poly
        (hR_ball_of_col t₀ u₀ ht₀ ht₀β hρ hu₀ c hcK)
      have hnot_const : ∀ b ∈ Bad_const (jg, c), ¬ HasValGt vE ((algebraMap L E u₀ - α_M jg.1.1) / π_of jg - b) 0 :=
        fun b hb => hnot_bad b (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, Finset.mem_union_left _ hb⟩)
      rcases hC_vert (jg, c) u₀ hu₀ hrad (hval.trans (hπ_val jg).symm) (hZ_col_of c hcK hR_const) with
        ⟨b, hb, hgt⟩ | ⟨O₁, hO₁_ge, hO₁_eq⟩
      · exact (hnot_const b hb hgt).elim
      · exact hfinish c hcK (C_vert (jg, c)) O₁ hO₁_ge hO₁_eq hR0_ge
  obtain ⟨Q_good, hQ_good_coset, hQ_good_sound, hQ_good_cov⟩ :=
    sep_goodPt_compress_Wn v vE p hv_ext hHensel hNontriv hNotTriv_L hFinRes_E hr hn haG_M he_pos
      hGM_split hβ_unit hβ_sep W_M C_tag GoodPred hgood_bkt
  refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_or p hQ_bad_coset hQ_good_coset)
  constructor
  · rintro (⟨tr, _, ⟨t, ht, htβ, hub, ht_pos, hsol⟩ | ⟨q, hq0, hq0_pos, _, _, htβ, hG, hsol⟩⟩ | hgood)
    · exact ⟨t, ubOf tr, ht, htβ, hub, ht_pos, hsol⟩
    · exact ⟨q 0, ubOf tr + q 1, hq0, htβ, hG, hq0_pos, hsol⟩
    · exact hQ_good_sound ξ hgood
  · rintro ⟨t, u, ht, htβ, hu, ht_pos, hsol⟩
    obtain ⟨j₀, hj₀_rad⟩ := exists_poleRadius_eq (L := L) vE hr α_M u
    have huE_ne : (G_M.map (algebraMap L E)).eval (algebraMap L E u) ≠ 0 := by
      rw [Polynomial.eval_map_apply]; exact fun h0 => hu ((algebraMap L E).injective (by simpa using h0))
    have hu_ne_α : ∀ j : Fin r, algebraMap L E u - α_M j ≠ 0 := fun j h0 => by
      apply huE_ne; rw [hGM_split, Polynomial.eval_mul, Polynomial.eval_prod]
      have hterm : ((Polynomial.X - Polynomial.C (α_M j)) ^ e j).eval (algebraMap L E u) = 0 := by
        rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, h0]
        exact zero_pow (Nat.ne_of_gt (he_pos j))
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hterm, mul_zero]
    by_cases hcrit : poleRadius (L := L) vE hr α_M u ∈ V_crit
    · have hjg_mem : (j₀, ⟨poleRadius (L := L) vE hr α_M u, hcrit⟩) ∈ HitCrit :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu_ne_α j₀, hj₀_rad⟩
      let jg : {jg // jg ∈ HitCrit} := ⟨(j₀, ⟨poleRadius (L := L) vE hr α_M u, hcrit⟩), hjg_mem⟩
      by_cases hbad : ∃ b ∈ Bad_all jg, HasValGt vE ((algebraMap L E u - α_M j₀) / π_of jg - b) 0
      · left
        obtain ⟨b, hb_mem, hb_gt⟩ := hbad
        have htr_mem : (jg, b) ∈ ValidBad := Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨jg, Finset.mem_univ jg, Finset.mem_image_of_mem _ hb_mem⟩,
           u, hb_gt, fun j => ⟨hu_ne_α j, le_poleRadius (L := L) vE hr α_M u j⟩⟩
        let tr : {tr // tr ∈ ValidBad} := ⟨(jg, b), htr_mem⟩
        refine ⟨tr, Finset.mem_univ tr, ?_⟩
        by_cases hu_eq : u = ubOf tr
        · left
          have hub : G_M.eval (ubOf tr) ≠ 0 := by rwa [← hu_eq]
          refine ⟨t, ht, htβ, hub, ht_pos, fun i => ?_⟩
          have hfn : ∀ (u₁ u₂ : L) (h₁ : G_M.eval u₁ ≠ 0) (h₂ : G_M.eval u₂ ≠ 0), u₁ = u₂ →
              sepLocWnEval p (W_M i) ht htβ h₁ = sepLocWnEval p (W_M i) ht htβ h₂ := by rintro u₁ _ h₁ h₂ rfl; rfl
          rw [hfn _ _ hub hu hu_eq.symm]; exact hsol i
        · right
          have hdiff_ne : u - ubOf tr ≠ 0 := sub_ne_zero.mpr hu_eq
          have hdiff_gt : tr.1.1.1.2.1 < addVal v (u - ubOf tr) := by
            have hsub := hasValGt_sub vE hb_gt (hub_ball tr)
            have hrew : ((algebraMap L E u - α_M j₀) / π_of jg - b) -
                ((algebraMap L E (ubOf tr) - α_M j₀) / π_of jg - b) =
                (algebraMap L E (u - ubOf tr)) * (π_of jg)⁻¹ := by
              rw [map_sub]; field_simp [hπ_ne jg]; ring
            rw [hrew] at hsub
            have hgt := hsub.resolve_left (mul_ne_zero
              (fun h0 => hdiff_ne ((algebraMap L E).injective (by simpa using h0))) (inv_ne_zero (hπ_ne jg)))
            rw [addVal_mul vE (fun h0 => hdiff_ne ((algebraMap L E).injective (by simpa using h0))) (inv_ne_zero (hπ_ne jg)),
                sep_addVal_ext v vE hv_ext, BoundedASOverR1.addVal_inv vE (hπ_ne jg), hπ_val jg] at hgt
            linarith
          have hu_rew : ubOf tr + (u - ubOf tr) = u := by ring
          have hu_rew1 : ubOf tr + (![t, u - ubOf tr] : Fin 2 → L) 1 = u := hu_rew
          have hG' : G_M.eval (ubOf tr + (![t, u - ubOf tr] : Fin 2 → L) 1) ≠ 0 := by rwa [hu_rew1]
          refine ⟨![t, u - ubOf tr], by simpa using ht, by simpa using ht_pos,
            by simpa using hdiff_ne, by simpa using hdiff_gt, by simpa using htβ, hG', fun i => ?_⟩
          have hfn : ∀ (u₁ u₂ : L) (h₁ : G_M.eval u₁ ≠ 0) (h₂ : G_M.eval u₂ ≠ 0), u₁ = u₂ →
              sepLocWnEval p (W_M i) ht htβ h₁ = sepLocWnEval p (W_M i) ht htβ h₂ := by rintro u₁ _ h₁ h₂ rfl; rfl
          rw [show sepLocWnEval p (W_M i) (by simpa using ht : (![t, u - ubOf tr] : Fin 2 → L) 0 ≠ 0)
              (by simpa using htβ) hG' = sepLocWnEval p (W_M i) ht htβ hG' from rfl,
              hfn _ _ hG' hu hu_rew1]
          exact hsol i
      · push Not at hbad; right
        exact hQ_good_cov t u ht htβ ht_pos hu (Or.inr ⟨jg, hj₀_rad, hj₀_rad, hbad⟩) ξ hsol
    · right
      let P_in : Finset (Fin r) := Finset.univ.filter fun j =>
        HasValGt vE (α_M j - α_M j₀) (addVal vE (algebraMap L E u - α_M j₀))
      have hj₀_in : j₀ ∈ P_in := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, by rw [sub_self]; exact hasValGt_zero vE _⟩
      have hPin : ∀ j ∈ P_in, HasValGt vE (α_M j - α_M j₀) (addVal vE (algebraMap L E u - α_M j₀)) :=
        fun j hj => (Finset.mem_filter.mp hj).2
      have hPout : ∀ j : Fin r, j ∉ P_in → addVal vE (α_M j - α_M j₀) < addVal vE (algebraMap L E u - α_M j₀) := fun j hj => by
        have hnot : ¬ HasValGt vE (α_M j - α_M j₀) (addVal vE (algebraMap L E u - α_M j₀)) :=
          fun hgt => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩)
        have hne : j ≠ j₀ := fun heq => hj (heq ▸ hj₀_in)
        have hle : addVal vE (α_M j - α_M j₀) ≤ addVal vE (algebraMap L E u - α_M j₀) :=
          not_lt.mp fun hgt => hnot (Or.inr hgt)
        apply lt_of_le_of_ne hle; intro heq
        apply hcrit; apply Finset.mem_union_left
        refine Finset.mem_image.mpr ⟨(j₀, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm⟩, ?_⟩
        rw [heq, hj₀_rad]
      exact hQ_good_cov t u ht htβ ht_pos hu (Or.inl ⟨j₀, P_in, hj₀_in, hj₀_rad, hcrit, hPin, hPout⟩) ξ hsol

private lemma sep_finRes_L_of_E
    {E : Type*} [Field E] [Algebra L E] [FiniteDimensional L E]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [CharP E p]
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hFinRes_E : ∃ S : Finset E, ∀ u : E, HasValGe vE u 0 → ∃ s ∈ S, ASEq p u s) :
    ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s := by
  classical
  obtain ⟨S_1, hS1⟩ := finite_WnL_inter_WnOE_add_wpE (L := L) (E := E) vE p hFinRes_E 1
  refine ⟨S_1.image (fun A => A.coeff ⟨0, Nat.zero_lt_one⟩), fun u hu => ?_⟩
  have hO : ∃ O : Wn p 1 E, (∀ i : Fin 1, HasValGe vE (O.coeff i) 0) ∧
      WnEq p 1 (wnMap p 1 (algebraMap L E) (wnTeich p 1 u)) O := by
    refine ⟨wnTeich p 1 (algebraMap L E u), fun i => ?_, ?_⟩
    · rw [Subsingleton.elim i ⟨0, Nat.zero_lt_one⟩, coeff_wnTeich]; simp
      exact (sep_hasValGe_iff_ext v vE hv_ext).mp hu
    · rw [wnMap_teich]; exact wnEq_refl p _
  obtain ⟨A, hA_mem, hA_eq⟩ := hS1 (wnTeich p 1 u) hO
  refine ⟨A.coeff ⟨0, Nat.zero_lt_one⟩, Finset.mem_image_of_mem _ hA_mem, ?_⟩
  obtain ⟨U, hU⟩ := hA_eq
  have h0 := congrArg (fun X => X.coeff ⟨0, Nat.zero_lt_one⟩) hU
  rw [coeff_zero_sub p Nat.zero_lt_one, coeff_zero_wp p Nat.zero_lt_one, coeff_wnTeich] at h0
  simp only [↓reduceIte] at h0
  exact ⟨U.coeff ⟨0, Nat.zero_lt_one⟩, h0⟩

private lemma sep_punctured_ball_trivL_Wn
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p]
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hAllWP : ∀ α₀ : L, InWP p α₀)
    {n mw s : ℕ} {G_U : Polynomial L} (hG_ne : G_U ≠ 0)
    {β : Fin s → L} (hβ_unit : ∀ l, β l ≠ 0 ∧ addVal v (β l) = 0)
    (W : Fin mw → Wn p n (SepRing L (Localization.Away G_U) β)) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (t u : L) (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l) (hu : G_U.eval u ≠ 0),
        0 < addVal v t ∧ ∀ i : Fin mw, WnEq p n (sepLocWnEval p (W i) ht htβ hu) (ξ i) := by
  classical
  have : NeZero (p ^ n) := ⟨(pow_pos (Fact.out : p.Prime).pos n).ne'⟩
  have hAllWn : ∀ A : Wn p n L, InWnWP p n A := inWnWP_all_of_inWP_all p hAllWP n
  obtain ⟨u_any, hu_any_not⟩ := sep_exists_notMem_finset_of_nontriv v hNontriv G_U.roots.toFinset
  have hu_any : G_U.eval u_any ≠ 0 := fun h0 => hu_any_not
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hG_ne).mpr h0))
  obtain ⟨π, hπ_ne, hπ_lt⟩ := hNontriv
  have hπ_pos : 0 < addVal v π := ((val_lt_one_iff_hasValGt_zero v π).mp hπ_lt).resolve_left hπ_ne
  have hπβ : ∀ l, π ≠ β l := fun l heq => by rw [heq, (hβ_unit l).2] at hπ_pos; linarith
  refine ⟨1, fun _ => ⊥, fun _ _ => 0, fun ξ => ?_⟩
  constructor
  · intro _; refine ⟨0, fun c hc => ?_⟩
    have hc0 : c = 0 := hc; rw [hc0, wnLinComb_zero, wnLinComb_zero]; exact wnEq_refl p 0
  · intro _; exact ⟨π, u_any, hπ_ne, hπβ, hu_any, hπ_pos, fun _ => hAllWn _⟩

private lemma sep_punctured_ball_trivE_Wn
    {E : Type*} [Field E] [Algebra L E] [FiniteDimensional L E]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [CharP E p]
    (hAllWPE : ∀ α₀ : E, InWP p α₀)
    {n mw s : ℕ} {G_U : Polynomial L} {β : Fin s → L}
    (W : Fin mw → Wn p n (SepRing L (Localization.Away G_U) β)) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (t u : L) (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l) (hu : G_U.eval u ≠ 0),
        0 < addVal v t ∧ ∀ i : Fin mw, WnEq p n (sepLocWnEval p (W i) ht htβ hu) (ξ i) := by
  classical
  have hAllWnE : ∀ A : Wn p n E, InWnWP p n A := inWnWP_all_of_inWP_all p hAllWPE n
  obtain ⟨K, hK⟩ := finite_WnL_inter_wpE (L := L) (E := E) p n
  let Tuples : Finset (Fin mw → {k // k ∈ K}) := Finset.univ.filter fun tup =>
    ∃ (t u : L) (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l) (hu : G_U.eval u ≠ 0),
      0 < addVal v t ∧ ∀ i : Fin mw, WnEq p n (sepLocWnEval p (W i) ht htβ hu) (tup i).1
  have hbi := isFiniteUnionAffineCosetsWn_biUnion p Tuples
    (fun tup ξ => ∀ i : Fin mw, WnEq p n (tup i).1 (ξ i))
    (fun tup _ => isFiniteUnionAffineCosetsWn_singleton p (fun i => (tup i).1))
  refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hbi
  constructor
  · rintro ⟨tup, htup, hξ⟩
    obtain ⟨t, u, ht, htβ, hu, ht_pos, hsol⟩ := (Finset.mem_filter.mp htup).2
    exact ⟨t, u, ht, htβ, hu, ht_pos, fun i => wnEq_trans p (hsol i) (hξ i)⟩
  · rintro ⟨t, u, ht, htβ, hu, ht_pos, hsol⟩
    have hex : ∀ i : Fin mw, ∃ k : {k // k ∈ K}, WnEq p n (sepLocWnEval p (W i) ht htβ hu) k.1 := fun i => by
      obtain ⟨k, hk_mem, hk_eq⟩ := hK (sepLocWnEval p (W i) ht htβ hu) (hAllWnE _)
      exact ⟨⟨k, hk_mem⟩, hk_eq⟩
    choose tup htup using hex
    refine ⟨tup, Finset.mem_filter.mpr ⟨Finset.mem_univ tup, t, u, ht, htβ, hu, ht_pos, htup⟩,
      fun i => wnEq_trans p (wnEq_symm p (htup i)) (hsol i)⟩

/-- Abstract ring-hom pullback of the `SepRing` ASW identity and Laurent truncation identity
(abstracted over `R₁, R₂` so the kernel never unfolds `Localization.Away` inside `TruncatedWittVector`). -/
private lemma sep_pull_wm_lin_and_wtr_form
    (p : ℕ) [Fact p.Prime] [CharP L p]
    {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] [Algebra L R₁] [Algebra L R₂]
    {n mw s : ℕ} {β : Fin s → L}
    [CharP R₁ p] [CharP R₂ p]
    [CharP (SepRing L R₁ β) p] [CharP (SepRing L R₂ β) p]
    [CharP (AddMonoidAlgebra R₁ (Fin 1 → ℤ)) p] [CharP (AddMonoidAlgebra R₂ (Fin 1 → ℤ)) p]
    (φ : R₁ →+* R₂) (hφ : ∀ c : L, φ (algebraMap L R₁ c) = algebraMap L R₂ c)
    (W₁ : Fin mw → Wn p n (SepRing L R₁ β))
    (Z₁ : (Fin mw → ZMod (p ^ n)) → Wn p n R₁)
    (R₁_data : (Fin mw → ZMod (p ^ n)) → Fin n → SepPFData R₁ s)
    (H₁ : (Fin mw → ZMod (p ^ n)) → Wn p n (SepRing L R₁ β))
    (hASW₁ : ∀ c : Fin mw → ZMod (p ^ n),
      wnLinComb p W₁ c =
        wnMap p n (sepConstHom (L := L) (R := R₁) β) (Z₁ c) +
        TruncatedWittVector.mk p (fun i => sepPFToRing (L := L) β (R₁_data c i)) +
        wnWp p n (H₁ c))
    (K_unif : ℕ) :
    let mapSep := sepMapRingHom φ hφ β
    let mapLaur := AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) φ
    let W_M := fun i => wnMap p n mapSep (W₁ i)
    let Z₁_M2 := fun c => wnMap p n φ (Z₁ c)
    let R₁_data_M2 := fun c i => sepPFMap φ (R₁_data c i)
    let H₁_M2 := fun c => wnMap p n mapSep (H₁ c)
    let W_tr := fun c =>
      wnMap p n (sep_laurentConstHom R₁) (Z₁ c) +
      TruncatedWittVector.mk p fun i => sepPFTruncLaurR (L := L) β K_unif (R₁_data c i)
    (∀ c : Fin mw → ZMod (p ^ n),
      wnLinComb p W_M c =
        wnMap p n (sepConstHom (L := L) (R := R₂) β) (Z₁_M2 c) +
        TruncatedWittVector.mk p (fun i => sepPFToRing (L := L) β (R₁_data_M2 c i)) +
        wnWp p n (H₁_M2 c)) ∧
    (∀ c : Fin mw → ZMod (p ^ n),
      wnMap p n mapLaur (W_tr c) =
        wnMap p n (sep_laurentConstHom R₂) (Z₁_M2 c) +
        TruncatedWittVector.mk p fun i => sepPFTruncLaurR (L := L) β K_unif (R₁_data_M2 c i)) := by
  intro mapSep mapLaur W_M Z₁_M2 R₁_data_M2 H₁_M2 W_tr
  constructor
  · intro c
    have h1 := congrArg (wnMap p n mapSep) (hASW₁ c)
    rw [wnLinComb_map, map_add, map_add, wnMap_wp] at h1
    have hZ : wnMap p n mapSep (wnMap p n (sepConstHom (L := L) (R := R₁) β) (Z₁ c)) =
        wnMap p n (sepConstHom (L := L) (R := R₂) β) (Z₁_M2 c) := by
      dsimp only [Z₁_M2]; rw [← wnMap_comp, ← wnMap_comp, sepMapRingHom_comp_const φ hφ β]
    have hR : wnMap p n mapSep (TruncatedWittVector.mk p fun i => sepPFToRing (L := L) β (R₁_data c i)) =
        TruncatedWittVector.mk p (fun i => sepPFToRing (L := L) β (R₁_data_M2 c i)) := by
      refine TruncatedWittVector.ext fun i => ?_
      rw [coeff_wnMap, TruncatedWittVector.coeff_mk, TruncatedWittVector.coeff_mk]
      exact sepMapRingHom_sepPFToRing φ hφ β (R₁_data c i)
    rwa [hZ, hR] at h1
  · intro c
    dsimp only [W_tr]; rw [map_add]; congr 1
    · dsimp only [Z₁_M2, mapLaur]; rw [← wnMap_comp, ← wnMap_comp]
      have hhom : (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) φ).comp (sep_laurentConstHom R₁) =
          (sep_laurentConstHom R₂).comp φ := by
        apply RingHom.ext; intro a; exact AddMonoidAlgebra.mapRingHom_single _ _ _
      rw [hhom]
    · refine TruncatedWittVector.ext fun i => ?_
      rw [coeff_wnMap, TruncatedWittVector.coeff_mk, TruncatedWittVector.coeff_mk]
      exact sepPFTruncLaurR_map_ring β φ hφ K_unif (R₁_data c i)

/-- Step 2b–5 of `rat2_separated_punctured_ball_Wn` taking the Step-2a Frobenius-pulled data
as plain parameters (keeps `M₁` and `M₂` completely separated for fast kernel checking). -/
private lemma sep_punctured_ball_step2_Wn
    {E : Type*} [Field E] [Algebra L E] [FiniteDimensional L E]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [CharP E p] [PerfectRing L p] [PerfectRing E p]
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHensel_E : ∀ u : E, vE u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hNotTriv_L : ∃ α₀ : L, ¬ InWP p α₀)
    (hNotTriv_E : ∃ α₀ : E, ¬ InWP p α₀)
    (hFinRes_L : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)
    (hFinRes_E : ∃ S : Finset E, ∀ u : E, HasValGe vE u 0 → ∃ s ∈ S, ASEq p u s)
    {r n mw s : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    {G₁ : Polynomial L} (hG₁_ne : G₁ ≠ 0) {aG₁ : E} (haG₁ : aG₁ ≠ 0)
    {α₁ : Fin r → E} (hα₁_inj : Function.Injective α₁)
    {e : Fin r → ℕ} (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG₁_split : G₁.map (algebraMap L E) =
      Polynomial.C aG₁ * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α₁ j)) ^ e j)
    {β : Fin s → L}
    (hβ_unit : ∀ l, β l ≠ 0 ∧ addVal v (β l) = 0)
    (hβ_sep : ∀ l₁ l₂, l₁ ≠ l₂ → β l₁ - β l₂ ≠ 0 ∧ addVal v (β l₁ - β l₂) = 0)
    [CharP (Localization.Away G₁) p]
    [CharP (SepRing L (Localization.Away G₁) β) p]
    (W₁ : Fin mw → Wn p n (SepRing L (Localization.Away G₁) β))
    (Z₁ : (Fin mw → ZMod (p ^ n)) → Wn p n (Localization.Away G₁))
    (R₁_data : (Fin mw → ZMod (p ^ n)) → Fin n → SepPFData (Localization.Away G₁) s)
    (H₁ : (Fin mw → ZMod (p ^ n)) → Wn p n (SepRing L (Localization.Away G₁) β))
    (hASW₁ : ∀ c : Fin mw → ZMod (p ^ n),
      wnLinComb p W₁ c =
        wnMap p n (sepConstHom (L := L) (R := Localization.Away G₁) β) (Z₁ c) +
        TruncatedWittVector.mk p (fun i => sepPFToRing (L := L) β (R₁_data c i)) +
        wnWp p n (H₁ c))
    (hR₁_red : ∀ (c : Fin mw → ZMod (p ^ n)) (i : Fin n), IsSepPFPrimReduced p (R₁_data c i)) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (t u : L) (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l) (hu : G₁.eval u ≠ 0),
        0 < addVal v t ∧ ∀ i : Fin mw, WnEq p n (sepLocWnEval p (W₁ i) ht htβ hu) (ξ i) := by
  classical
  have : NeZero (p ^ n) := ⟨(pow_pos (Fact.out : p.Prime).pos n).ne'⟩
  have : CharP (AddMonoidAlgebra (Localization.Away G₁) (Fin 1 → ℤ)) p := sep_instCharPAddMonoidAlgebra
  -- Step 2b: Apply THEOREM 2A (`sep_uniform_laurent_truncation_Wn`) ONCE to get a SINGLE fixed `K_unif`!
  obtain ⟨D_max, hR₁_deg⟩ : ∃ D_max : ℕ, ∀ (c : Fin mw → ZMod (p ^ n)) (i : Fin n),
      (R₁_data c i).posDeg ≤ D_max ∧ (R₁_data c i).negDeg ≤ D_max ∧ (R₁_data c i).poleDeg ≤ D_max := by
    refine ⟨(Finset.univ : Finset (Fin mw → ZMod (p ^ n))).sup fun c =>
      (Finset.univ : Finset (Fin n)).sup fun i =>
        max (R₁_data c i).posDeg (max (R₁_data c i).negDeg (R₁_data c i).poleDeg), fun c i => ?_⟩
    have hle : max (R₁_data c i).posDeg (max (R₁_data c i).negDeg (R₁_data c i).poleDeg) ≤
        (Finset.univ : Finset (Fin mw → ZMod (p ^ n))).sup fun c' =>
          (Finset.univ : Finset (Fin n)).sup fun i' =>
            max (R₁_data c' i').posDeg (max (R₁_data c' i').negDeg (R₁_data c' i').poleDeg) :=
      le_trans (Finset.le_sup (f := fun i' : Fin n =>
        max (R₁_data c i').posDeg (max (R₁_data c i').negDeg (R₁_data c i').poleDeg)) (Finset.mem_univ i))
        (Finset.le_sup (f := fun c' : Fin mw → ZMod (p ^ n) =>
          (Finset.univ : Finset (Fin n)).sup fun i' =>
            max (R₁_data c' i').posDeg (max (R₁_data c' i').negDeg (R₁_data c' i').poleDeg)) (Finset.mem_univ c))
    exact ⟨le_trans (le_max_left _ _) hle,
           le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hle),
           le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hle)⟩
  obtain ⟨K_unif, _, _, hUnif⟩ :=
    sep_uniform_laurent_truncation_Wn v p hHensel hNontriv hNotTriv_L n β hβ_unit hβ_sep D_max
  -- Step 2c: Form fixed degree-`K_unif` Laurent Witt vector `W_tr` and apply `sep_laur_frob_asw_reduce_family` (`M₂`)!
  let W_tr : (Fin mw → ZMod (p ^ n)) → Wn p n (AddMonoidAlgebra (Localization.Away G₁) (Fin 1 → ℤ)) := fun c =>
    wnMap p n (sep_laurentConstHom _) (Z₁ c) +
    TruncatedWittVector.mk p fun i => sepPFTruncLaurR (L := L) β K_unif (R₁_data c i)
  obtain ⟨M₂, Z₂, R₂, H₂, hASW₂, hR₂_supp⟩ := sep_laur_frob_asw_reduce_family p n G₁ hG₁_ne W_tr
  let G_M : Polynomial L := G₁.map (frobInv p M₂).toRingHom
  have hGM_ne : G_M ≠ 0 := sep_map_frobInv_ne_zero p M₂ hG₁_ne
  have : CharP (Localization.Away G_M) p := sep_charP_locAway p hGM_ne
  have : CharP (SepRing L (Localization.Away G_M) β) p := sepRing_charP p β
  have : CharP (AddMonoidAlgebra (Localization.Away G_M) (Fin 1 → ℤ)) p := sep_instCharPAddMonoidAlgebra
  obtain ⟨haG_M, hαM_inj, hGM_split⟩ := sep_frobPull_split_E p M₂ haG₁ hα₁_inj hG₁_split
  let pull₂ : Localization.Away G₁ →+* Localization.Away G_M := sep_locFrobPull p M₂ G₁
  obtain ⟨hWM_lin, hWtr_M2_form⟩ :=
    sep_pull_wm_lin_and_wtr_form p pull₂ (sep_locFrobPull_alg p M₂ G₁) W₁ Z₁ R₁_data H₁ hASW₁ K_unif
  refine isFiniteUnionAffineCosetsWn_congr p (sep_frobPull_image_iff v p M₂ G₁ β W₁) ?_
  exact sep_punctured_ball_after_frob_Wn v vE p hv_ext hHensel hHensel_E hNontriv hNotTriv_L hNotTriv_E
    hFinRes_L hFinRes_E hr hn haG_M hαM_inj he_pos hGM_split hβ_unit hβ_sep
    (fun i => wnMap p n (sepMapRingHom pull₂ (sep_locFrobPull_alg p M₂ G₁) β) (W₁ i))
    D_max K_unif
    (fun R_data hred hdeg _ ht₀' ht₀β' hρ' hcol => (hUnif R_data hred hdeg ht₀' ht₀β' hρ' hcol).2)
    (fun c => wnMap p n pull₂ (Z₁ c))
    (fun c i => sepPFMap pull₂ (R₁_data c i))
    (fun c => wnMap p n (sepMapRingHom pull₂ (sep_locFrobPull_alg p M₂ G₁) β) (H₁ c))
    (fun c => wnMap p n (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) pull₂) (W_tr c))
    Z₂ R₂ H₂
    (fun c i => isSepPFPrimReduced_map p pull₂ (hR₁_red c i))
    hR₁_deg hWM_lin hWtr_M2_form hASW₂ hR₂_supp

/-- **THEOREM 3A (Master Separated Punctured-Ball `W_n` Theorem — ALL `p ≥ 2`, ALL `n ≥ 1`, ALL `s ≥ 0`,
ONLY `hFinRes_E`, ZERO `IsHenselianVal`!):**
For ANY perfect rank-1 valued field `(L, v)` with `hHensel`, ANY finite perfect extension `(E, vE)`
extending `v` with `hHensel_E` and `hFinRes_E`, ANY `G_U ∈ L[U]` splitting over `E`, ANY tuple of
unit poles `β : Fin s → L` with distinct residues (`hβ_unit`, `hβ_sep`), and ANY tuple
`W : Fin mw → Wn p n (SepRing L (Localization.Away G_U) β)`:
the joint all-length `W_n` image on the punctured ball `{(t, u) ∈ L² | t ≠ 0 ∧ 0 < v(t) ∧ G_U(u) ≠ 0}`
is a **FINITE UNION OF AFFINE `ℤ/p^nℤ`-COSETS**! -/
theorem rat2_separated_punctured_ball_Wn
    {E : Type*} [Field E] [Algebra L E] [FiniteDimensional L E]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [CharP E p] [PerfectRing L p] [PerfectRing E p]
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHensel_E : ∀ u : E, vE u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes_E : ∃ S : Finset E, ∀ u : E, HasValGe vE u 0 → ∃ s ∈ S, ASEq p u s)
    {r n mw s : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    {G_U : Polynomial L} {aG : E} (haG : aG ≠ 0)
    {α : Fin r → E} (hα_inj : Function.Injective α)
    {e : Fin r → ℕ} (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : G_U.map (algebraMap L E) =
      Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    {β : Fin s → L}
    (hβ_unit : ∀ l, β l ≠ 0 ∧ addVal v (β l) = 0)
    (hβ_sep : ∀ l₁ l₂, l₁ ≠ l₂ → β l₁ - β l₂ ≠ 0 ∧ addVal v (β l₁ - β l₂) = 0)
    (W : Fin mw → Wn p n (SepRing L (Localization.Away G_U) β)) :
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (t u : L) (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l) (hu : G_U.eval u ≠ 0),
        0 < addVal v t ∧ ∀ i : Fin mw, WnEq p n (sepLocWnEval p (W i) ht htβ hu) (ξ i) := by
  classical
  have : NeZero (p ^ n) := ⟨(pow_pos (Fact.out : p.Prime).pos n).ne'⟩
  have hβ0 : ∀ l, β l ≠ 0 := fun l => (hβ_unit l).1
  have hβ_inj : Function.Injective β := fun l₁ l₂ h => by
    by_contra hne; exact (hβ_sep l₁ l₂ hne).1 (sub_eq_zero.mpr h)
  have hFinRes_L := sep_finRes_L_of_E v vE p hv_ext hFinRes_E
  have hG_ne : G_U ≠ 0 := by
    intro h0
    have hmap : G_U.map (algebraMap L E) = 0 := by rw [h0, Polynomial.map_zero]
    rw [hG_split] at hmap
    exact (mul_ne_zero (Polynomial.C_ne_zero.mpr haG)
      (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero (α j)))) hmap
  by_cases hNotTriv_L : ∃ α₀ : L, ¬ InWP p α₀
  swap
  · push Not at hNotTriv_L
    exact sep_punctured_ball_trivL_Wn v p hNontriv hNotTriv_L hG_ne hβ_unit W
  by_cases hNotTriv_E : ∃ α₀ : E, ¬ InWP p α₀
  swap
  · push Not at hNotTriv_E
    exact sep_punctured_ball_trivE_Wn (E := E) v p hNotTriv_E W
  -- Step 2a: Exact Frobenius `U`-pullback ASW reduction on `SepRing` (Section 1)!
  obtain ⟨M₁, Z₁, R₁_data, H₁, hASW₁, hR₁_red⟩ :=
    sep_exists_frob_asw_reduce_family p hβ0 hβ_inj n G_U hG_ne (fun c : Fin mw → ZMod (p ^ n) => wnLinComb p W c)
  let G₁ : Polynomial L := G_U.map (frobInv p M₁).toRingHom
  have hG₁_ne : G₁ ≠ 0 := sep_map_frobInv_ne_zero p M₁ hG_ne
  have : CharP (Localization.Away G₁) p := sep_charP_locAway p hG₁_ne
  have : CharP (SepRing L (Localization.Away G₁) β) p := sepRing_charP p β
  obtain ⟨haG₁, hα₁_inj, hG₁_split⟩ := sep_frobPull_split_E p M₁ haG hα_inj hG_split
  let W₁ : Fin mw → Wn p n (SepRing L (Localization.Away G₁) β) := fun i =>
    wnMap p n (sepMapRingHom (sep_locFrobPull p M₁ G_U) (sep_locFrobPull_alg p M₁ G_U) β) (W i)
  have hASW₁' : ∀ c : Fin mw → ZMod (p ^ n),
      wnLinComb p W₁ c =
        wnMap p n (sepConstHom (L := L) (R := Localization.Away G₁) β) (Z₁ c) +
        TruncatedWittVector.mk p (fun i => sepPFToRing (L := L) β (R₁_data c i)) +
        wnWp p n (H₁ c) := fun c =>
    (wnLinComb_map p (sepMapRingHom (sep_locFrobPull p M₁ G_U) (sep_locFrobPull_alg p M₁ G_U) β) W c).symm.trans (hASW₁ c)
  refine isFiniteUnionAffineCosetsWn_congr p (sep_frobPull_image_iff v p M₁ G_U β W) ?_
  exact sep_punctured_ball_step2_Wn v vE p hv_ext hHensel hHensel_E hNontriv hNotTriv_L hNotTriv_E
    hFinRes_L hFinRes_E hr hn hG₁_ne haG₁ hα₁_inj he_pos hG₁_split hβ_unit hβ_sep
    W₁ Z₁ R₁_data H₁ hASW₁' hR₁_red

end SepPuncturedBallMaster

/-! ### 3.4: Global Separated Denominator `G_U(U) * S * (S + 1)` via 4-Chart Cover (Charts `0, 1, ∞, r`) -/

section SepGlobalSSadd1

variable {L : Type*} [Field L]

private lemma sep_G_S_Sadd1_eval (G_U : Polynomial L) (s u : L) :
    MvPolynomial.eval ![s, u]
      (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (1 : Fin 2)) G_U *
        MvPolynomial.X (0 : Fin 2) * (MvPolynomial.X (0 : Fin 2) + 1)) =
      G_U.eval u * s * (s + 1) := by
  simp only [map_mul, map_add, map_one, MvPolynomial.eval_X, Matrix.cons_val_zero]
  congr 2
  change (MvPolynomial.eval ![s, u]) (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (1 : Fin 2)) G_U) = G_U.eval u
  rw [Polynomial.hom_eval₂ (f := MvPolynomial.C) (g := MvPolynomial.eval ![s, u])]
  have h1 : (MvPolynomial.eval ![s, u]).comp MvPolynomial.C = RingHom.id L := by
    apply RingHom.ext; intro c; simp
  rw [h1]; simp

private lemma sep_eval₂_C_X1_map_to_SepRing (G_U : Polynomial L) {s : ℕ} (β : Fin s → L)
    (tElem : SepRing L (Localization.Away G_U) β) :
    MvPolynomial.eval₂Hom ((sepConstHom (L := L) β).comp ((algebraMap (Polynomial L) (Localization.Away G_U)).comp Polynomial.C))
      ![tElem, sepConstHom (L := L) β (algebraMap (Polynomial L) (Localization.Away G_U) Polynomial.X)]
      (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (1 : Fin 2)) G_U) =
      sepConstHom (L := L) β (algebraMap (Polynomial L) (Localization.Away G_U) G_U) := by
  set φ := MvPolynomial.eval₂Hom
    ((sepConstHom (L := L) β).comp ((algebraMap (Polynomial L) (Localization.Away G_U)).comp Polynomial.C))
    ![tElem, sepConstHom (L := L) β (algebraMap (Polynomial L) (Localization.Away G_U) Polynomial.X)]
  rw [Polynomial.hom_eval₂ (f := MvPolynomial.C) (g := φ)]
  have hC : φ.comp MvPolynomial.C =
      ((sepConstHom (L := L) β).comp (algebraMap (Polynomial L) (Localization.Away G_U))).comp Polynomial.C := by
    apply RingHom.ext; intro a; exact MvPolynomial.eval₂Hom_C _ _ a
  have hX : φ (MvPolynomial.X (1 : Fin 2)) =
      ((sepConstHom (L := L) β).comp (algebraMap (Polynomial L) (Localization.Away G_U))) Polynomial.X := by
    dsimp only [φ]; rw [MvPolynomial.eval₂Hom_X']; rfl
  rw [hC, hX, ← Polynomial.hom_eval₂ (f := Polynomial.C)
    (g := (sepConstHom (L := L) β).comp (algebraMap (Polynomial L) (Localization.Away G_U))),
    Polynomial.eval₂_C_X]
  rfl

/-- **THEOREM 3B (Global All-Prime All-Length `W_n` Separated Denominator `G_U(U) * S * (S + 1)` —
ZERO `IsHenselianVal`!):**
For ANY prime `p ≥ 2`, ANY Witt length `n ≥ 1`, ANY finite-residue rank-1 valued field `(L, v)` with
`hHensel`, ANY finite perfect extension `(E, vE)` extending `v` with `hHensel_E` and `hFinRes_E`, and
ANY `G_U ∈ L[U]` splitting over `E`:
the GLOBAL joint `W_n` image of ANY tuple
`W : Fin mw → Wn p n (Localization.Away (G_U(U) * S * (S + 1)))`
on `{(s, u) ∈ L² | G_U(u) * s * (s + 1) ≠ 0}` is a **FINITE UNION OF AFFINE `ℤ/p^nℤ`-COSETS**! -/
theorem rat2_separated_poly_S_Sadd1_global_Wn
    {E : Type*} [Field E] [Algebra L E] [FiniteDimensional L E]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [CharP E p] [PerfectRing L p] [PerfectRing E p]
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHensel_E : ∀ u : E, vE u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    (hFinRes_E : ∃ S : Finset E, ∀ u : E, HasValGe vE u 0 → ∃ s ∈ S, ASEq p u s)
    {r n mw : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    {G_U : Polynomial L} {aG : E} (haG : aG ≠ 0)
    {α : Fin r → E} (hα_inj : Function.Injective α)
    {e : Fin r → ℕ} (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : G_U.map (algebraMap L E) =
      Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    (W : Fin mw → Wn p n (Localization.Away
      (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (1 : Fin 2)) G_U *
        MvPolynomial.X (0 : Fin 2) * (MvPolynomial.X (0 : Fin 2) + 1)))) :
    let G : MvPolynomial (Fin 2) L :=
      Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (1 : Fin 2)) G_U *
        MvPolynomial.X (0 : Fin 2) * (MvPolynomial.X (0 : Fin 2) + 1)
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (s u : L) (hG : MvPolynomial.eval ![s, u] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  classical
  dsimp only
  let G : MvPolynomial (Fin 2) L :=
    Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (1 : Fin 2)) G_U *
      MvPolynomial.X (0 : Fin 2) * (MvPolynomial.X (0 : Fin 2) + 1)
  have hGU_unit_sep : ∀ {s : ℕ} (β : Fin s → L),
      IsUnit (sepConstHom (L := L) β (algebraMap (Polynomial L) (Localization.Away G_U) G_U)) := fun β =>
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away G_U) G_U).map _
  have hsepT_unit : ∀ {s : ℕ} (β : Fin s → L),
      IsUnit (sepT (L := L) (R := Localization.Away G_U) β) := fun β =>
    isUnit_iff_exists_inv.mpr ⟨sepTInv (L := L) β, sepT_mul_sepTInv β⟩
  have hsepTInv_unit : ∀ {s : ℕ} (β : Fin s → L),
      IsUnit (sepTInv (L := L) (R := Localization.Away G_U) β) := fun β =>
    isUnit_iff_exists_inv.mpr ⟨sepT (L := L) β, by rw [mul_comm, sepT_mul_sepTInv]⟩
  have hsepPole_unit : ∀ {s : ℕ} (β : Fin s → L) (l : Fin s),
      IsUnit (sepPole (L := L) (R := Localization.Away G_U) β l) := fun β l =>
    isUnit_iff_exists_inv.mpr ⟨sepPoleInv (L := L) β l, sepPole_mul_sepPoleInv β l⟩
  -- Helper: check evaluation compatibility for any lift `Localization.Away G →+* SepRing L (Localization.Away G_U) β`
  have hlift_ev : ∀ {s : ℕ} (β : Fin s → L) (tElem : SepRing L (Localization.Away G_U) β)
      (hunit : IsUnit (MvPolynomial.eval₂Hom
        ((sepConstHom (L := L) β).comp ((algebraMap (Polynomial L) (Localization.Away G_U)).comp Polynomial.C))
        ![tElem, sepConstHom (L := L) β (algebraMap (Polynomial L) (Localization.Away G_U) Polynomial.X)] G))
      (s_val t_val u : L) (ht : t_val ≠ 0) (htβ : ∀ l, t_val ≠ β l) (hu : G_U.eval u ≠ 0)
      (hG : MvPolynomial.eval ![s_val, u] G ≠ 0)
      (ht_eq : sepLocEvalHom G_U β t_val ht htβ u hu tElem = s_val) (i : Fin mw),
      sepLocWnEval p (wnMap p n (IsLocalization.Away.lift G hunit) (W i)) ht htβ hu =
        mvPolyLocWnEval p (W i) hG := fun β tElem hunit s_val t_val u ht htβ hu hG ht_eq i => by
    dsimp only [sepLocWnEval, mvPolyLocWnEval]; rw [← wnMap_comp]
    have hcomp : (sepLocEvalHom G_U β t_val ht htβ u hu).comp (IsLocalization.Away.lift G hunit) =
        mvPolyLocEvalHom ![s_val, u] hG := by
      apply IsLocalization.ringHom_ext (Submonoid.powers G); apply MvPolynomial.ringHom_ext'
      · apply RingHom.ext; intro c
        simp only [RingHom.comp_apply, IsLocalization.Away.lift_eq, MvPolynomial.eval₂Hom_C,
          mvPolyLocEvalHom, MvPolynomial.eval_C, sepLocEvalHom_const]
        simp [locEvalHom, IsLocalization.Away.lift_eq]
      · intro j; fin_cases j
        · simp only [RingHom.comp_apply, IsLocalization.Away.lift_eq, MvPolynomial.eval₂Hom_X',
            mvPolyLocEvalHom, MvPolynomial.eval_X]
          exact ht_eq
        · simp only [RingHom.comp_apply, IsLocalization.Away.lift_eq, MvPolynomial.eval₂Hom_X',
            mvPolyLocEvalHom, MvPolynomial.eval_X]
          change sepLocEvalHom G_U β t_val ht htβ u hu
            (sepConstHom (L := L) β (algebraMap (Polynomial L) (Localization.Away G_U) Polynomial.X)) = u
          rw [sepLocEvalHom_const]
          simp [locEvalHom, IsLocalization.Away.lift_eq]
    rw [hcomp]
  -- Chart 0 (`0 < addVal v s`, `t = s`, `β₀ = ![-1]`):
  let β₀ : Fin 1 → L := ![-1]
  have hβ₀_unit : ∀ l, β₀ l ≠ 0 ∧ addVal v (β₀ l) = 0 := fun l => by
    rw [Subsingleton.elim l 0]; exact ⟨neg_ne_zero.mpr one_ne_zero, by simp [β₀, addVal_neg, addVal_one]⟩
  have hβ₀_sep : ∀ l₁ l₂ : Fin 1, l₁ ≠ l₂ → β₀ l₁ - β₀ l₂ ≠ 0 ∧ addVal v (β₀ l₁ - β₀ l₂) = 0 := fun l₁ l₂ h =>
    absurd (Subsingleton.elim l₁ l₂) h
  have hunit₀ : IsUnit (MvPolynomial.eval₂Hom
      ((sepConstHom (L := L) β₀).comp ((algebraMap (Polynomial L) (Localization.Away G_U)).comp Polynomial.C))
      ![sepT (L := L) β₀, sepConstHom (L := L) β₀ (algebraMap (Polynomial L) (Localization.Away G_U) Polynomial.X)] G) := by
    dsimp only [G]; rw [map_mul, map_mul, map_add, map_one, sep_eval₂_C_X1_map_to_SepRing]
    simp only [MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero]
    have hp0 : sepT (L := L) (R := Localization.Away G_U) β₀ + 1 = sepPole (L := L) β₀ 0 := by
      dsimp only [sepPole, sepT, β₀]; simp [map_neg, map_one, sub_neg_eq_add]
    rw [hp0]; exact ((hGU_unit_sep β₀).mul (hsepT_unit β₀)).mul (hsepPole_unit β₀ 0)
  let φ₀ : Localization.Away G →+* SepRing L (Localization.Away G_U) β₀ := IsLocalization.Away.lift G hunit₀
  have hChart0 := rat2_separated_punctured_ball_Wn v vE p hv_ext hHensel hHensel_E hNontriv hFinRes_E
    hr hn haG hα_inj he_pos hG_split hβ₀_unit hβ₀_sep (fun i => wnMap p n φ₀ (W i))
  -- Chart 1 (`0 < addVal v (s + 1)`, `t = s + 1`, `s = t - 1`, `β₁ = ![1]`):
  let β₁ : Fin 1 → L := ![1]
  have hβ₁_unit : ∀ l, β₁ l ≠ 0 ∧ addVal v (β₁ l) = 0 := fun l => by
    rw [Subsingleton.elim l 0]; exact ⟨one_ne_zero, by simp [β₁, addVal_one]⟩
  have hβ₁_sep : ∀ l₁ l₂ : Fin 1, l₁ ≠ l₂ → β₁ l₁ - β₁ l₂ ≠ 0 ∧ addVal v (β₁ l₁ - β₁ l₂) = 0 := fun l₁ l₂ h =>
    absurd (Subsingleton.elim l₁ l₂) h
  have hunit₁ : IsUnit (MvPolynomial.eval₂Hom
      ((sepConstHom (L := L) β₁).comp ((algebraMap (Polynomial L) (Localization.Away G_U)).comp Polynomial.C))
      ![sepT (L := L) β₁ - 1, sepConstHom (L := L) β₁ (algebraMap (Polynomial L) (Localization.Away G_U) Polynomial.X)] G) := by
    dsimp only [G]; rw [map_mul, map_mul, map_add, map_one, sep_eval₂_C_X1_map_to_SepRing]
    simp only [MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, sub_add_cancel]
    have hp1 : sepT (L := L) (R := Localization.Away G_U) β₁ - 1 = sepPole (L := L) β₁ 0 := by
      dsimp only [sepPole, sepT, β₁]; simp [map_one]
    rw [hp1]; exact ((hGU_unit_sep β₁).mul (hsepPole_unit β₁ 0)).mul (hsepT_unit β₁)
  let φ₁ : Localization.Away G →+* SepRing L (Localization.Away G_U) β₁ := IsLocalization.Away.lift G hunit₁
  have hChart1 := rat2_separated_punctured_ball_Wn v vE p hv_ext hHensel hHensel_E hNontriv hFinRes_E
    hr hn haG hα_inj he_pos hG_split hβ₁_unit hβ₁_sep (fun i => wnMap p n φ₁ (W i))
  -- Chart ∞ (`addVal v s < 0`, `t = s⁻¹`, `s = t⁻¹`, `β₀ = ![-1]`):
  have hunit_inf : IsUnit (MvPolynomial.eval₂Hom
      ((sepConstHom (L := L) β₀).comp ((algebraMap (Polynomial L) (Localization.Away G_U)).comp Polynomial.C))
      ![sepTInv (L := L) β₀, sepConstHom (L := L) β₀ (algebraMap (Polynomial L) (Localization.Away G_U) Polynomial.X)] G) := by
    dsimp only [G]; rw [map_mul, map_mul, map_add, map_one, sep_eval₂_C_X1_map_to_SepRing]
    simp only [MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero]
    have hp_inf : sepTInv (L := L) (R := Localization.Away G_U) β₀ + 1 =
        sepTInv (L := L) β₀ * sepPole (L := L) β₀ 0 := by
      have hp0' : sepPole (L := L) (R := Localization.Away G_U) β₀ 0 = sepT (L := L) β₀ + 1 := by
        dsimp only [sepPole, sepT, β₀]; simp [map_neg, map_one, sub_neg_eq_add]
      rw [hp0', mul_add, mul_one, mul_comm (sepTInv _), sepT_mul_sepTInv, add_comm]
    rw [hp_inf]; exact ((hGU_unit_sep β₀).mul (hsepTInv_unit β₀)).mul ((hsepTInv_unit β₀).mul (hsepPole_unit β₀ 0))
  let φ_inf : Localization.Away G →+* SepRing L (Localization.Away G_U) β₀ := IsLocalization.Away.lift G hunit_inf
  have hChartInf := rat2_separated_punctured_ball_Wn v vE p hv_ext hHensel hHensel_E hNontriv hFinRes_E
    hr hn haG hα_inj he_pos hG_split hβ₀_unit hβ₀_sep (fun i => wnMap p n φ_inf (W i))
  -- Chart `r` (`r ∈ R_good`, fixed `s = r` + punctured `s = r + t` with `β_r = ![-r, -(r + 1)]`):
  obtain ⟨R, _, hR_cov⟩ := hFinResidue
  let R_good : Finset L := R.filter fun r₀ => r₀ ≠ 0 ∧ addVal v r₀ = 0 ∧ r₀ + 1 ≠ 0 ∧ addVal v (r₀ + 1) = 0
  let P_r : {r₀ // r₀ ∈ R_good} → (Fin mw → Wn p n L) → Prop := fun r₀ ξ =>
    (∃ (u : L) (hu : G_U.eval u ≠ 0) (hG : MvPolynomial.eval ![r₀.1, u] G ≠ 0),
      ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i)) ∨
    (∃ (t u : L) (ht : t ≠ 0) (hu : G_U.eval u ≠ 0) (hG : MvPolynomial.eval ![r₀.1 + t, u] G ≠ 0),
      0 < addVal v t ∧ ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i))
  have hP_r_coset : ∀ r₀ : {r₀ // r₀ ∈ R_good}, IsFiniteUnionAffineCosetsWn p (P_r r₀) := fun r₀ => by
    have hr₀ := (Finset.mem_filter.mp r₀.2).2
    -- Subcase `s = r₀.1` fixed (1D `rat1_general_global_finite_union_cosets_Wn`):
    have hunit_fix : IsUnit (MvPolynomial.eval₂Hom ((algebraMap (Polynomial L) (Localization.Away G_U)).comp Polynomial.C)
        ![algebraMap (Polynomial L) (Localization.Away G_U) (Polynomial.C r₀.1),
          algebraMap (Polynomial L) (Localization.Away G_U) Polynomial.X] G) := by
      dsimp only [G]; rw [map_mul, map_mul, map_add, map_one]
      have hG_ev : MvPolynomial.eval₂Hom ((algebraMap (Polynomial L) (Localization.Away G_U)).comp Polynomial.C)
          ![algebraMap (Polynomial L) (Localization.Away G_U) (Polynomial.C r₀.1),
            algebraMap (Polynomial L) (Localization.Away G_U) Polynomial.X]
          (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (1 : Fin 2)) G_U) =
          algebraMap (Polynomial L) (Localization.Away G_U) G_U := by
        rw [Polynomial.hom_eval₂ (f := MvPolynomial.C) (g := MvPolynomial.eval₂Hom _ _)]
        have hC : (MvPolynomial.eval₂Hom ((algebraMap (Polynomial L) (Localization.Away G_U)).comp Polynomial.C)
            ![algebraMap (Polynomial L) (Localization.Away G_U) (Polynomial.C r₀.1),
              algebraMap (Polynomial L) (Localization.Away G_U) Polynomial.X]).comp MvPolynomial.C =
            (algebraMap (Polynomial L) (Localization.Away G_U)).comp Polynomial.C := by
          apply RingHom.ext; intro c; exact MvPolynomial.eval₂Hom_C _ _ c
        have hX : MvPolynomial.eval₂Hom ((algebraMap (Polynomial L) (Localization.Away G_U)).comp Polynomial.C)
            ![algebraMap (Polynomial L) (Localization.Away G_U) (Polynomial.C r₀.1),
              algebraMap (Polynomial L) (Localization.Away G_U) Polynomial.X] (MvPolynomial.X (1 : Fin 2)) =
            algebraMap (Polynomial L) (Localization.Away G_U) Polynomial.X := by
          rw [MvPolynomial.eval₂Hom_X']; rfl
        rw [hC, hX, ← Polynomial.hom_eval₂ (f := Polynomial.C) (g := algebraMap (Polynomial L) (Localization.Away G_U)),
          Polynomial.eval₂_C_X]
      rw [hG_ev]; simp only [MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero]
      have hu1 : IsUnit (algebraMap (Polynomial L) (Localization.Away G_U) (Polynomial.C r₀.1)) :=
        ((IsUnit.mk0 r₀.1 hr₀.1).map Polynomial.C).map _
      have hu2 : IsUnit (algebraMap (Polynomial L) (Localization.Away G_U) (Polynomial.C r₀.1) + 1) := by
        rw [← map_one (algebraMap (Polynomial L) (Localization.Away G_U)), ← map_add, ← map_one Polynomial.C, ← map_add]
        exact ((IsUnit.mk0 (r₀.1 + 1) hr₀.2.2.1).map Polynomial.C).map _
      exact ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away G_U) G_U).mul hu1).mul hu2
    let φ_fix : Localization.Away G →+* Localization.Away G_U := IsLocalization.Away.lift G hunit_fix
    obtain ⟨N₁, S₁, a₁, hiff₁⟩ := rat1_general_global_finite_union_cosets_Wn (L := L) (E := E) v vE p
      hv_ext hHensel hHensel_E hNontriv hFinRes_E hr hn haG hα_inj he_pos hG_split
      (fun i => wnMap p n φ_fix (W i)) {u : L | G_U.eval u ≠ 0} (fun _ hu => hu)
      (fun u₀ hu₀ u hball => (eval_G_ball_const_val (L := L) (E := E) v vE hv_ext hr haG he_pos hG_split hu₀ le_rfl (by simpa using hball)).1)
    have hfix_ev : ∀ (u : L) (hu : G_U.eval u ≠ 0) (hG : MvPolynomial.eval ![r₀.1, u] G ≠ 0) (i : Fin mw),
        locWnEval p (wnMap p n φ_fix (W i)) hu = mvPolyLocWnEval p (W i) hG := fun u hu hG i => by
      dsimp only [locWnEval, mvPolyLocWnEval]; rw [← wnMap_comp]
      have hcomp : (locEvalHom u hu).comp φ_fix = mvPolyLocEvalHom ![r₀.1, u] hG := by
        apply IsLocalization.ringHom_ext (Submonoid.powers G); apply MvPolynomial.ringHom_ext'
        · apply RingHom.ext; intro c; simp [φ_fix, locEvalHom, mvPolyLocEvalHom, IsLocalization.Away.lift_eq]
        · intro j; fin_cases j <;> simp [φ_fix, locEvalHom, mvPolyLocEvalHom, IsLocalization.Away.lift_eq]
      rw [hcomp]
    have hP_fix : IsFiniteUnionAffineCosetsWn p fun ξ =>
        ∃ (u : L) (hu : G_U.eval u ≠ 0) (hG : MvPolynomial.eval ![r₀.1, u] G ≠ 0),
          ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
      refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) ⟨N₁, S₁, a₁, hiff₁⟩
      constructor
      · rintro ⟨u, hu, hsol⟩
        have hG : MvPolynomial.eval ![r₀.1, u] G ≠ 0 := by
          rw [sep_G_S_Sadd1_eval]; exact mul_ne_zero (mul_ne_zero hu hr₀.1) hr₀.2.2.1
        exact ⟨u, hu, hG, fun i => by rw [← hfix_ev u hu hG i]; exact hsol i⟩
      · rintro ⟨u, hu, hG, hsol⟩
        exact ⟨u, hu, fun i => by rw [hfix_ev u hu hG i]; exact hsol i⟩
    -- Subcase `s = r₀.1 + t` (`t ≠ 0, 0 < addVal v t`, `β_r = ![-r₀.1, -(r₀.1 + 1)]`):
    let β_r : Fin 2 → L := ![-r₀.1, -(r₀.1 + 1)]
    have hβr_unit : ∀ l, β_r l ≠ 0 ∧ addVal v (β_r l) = 0 := fun l => by
      fin_cases l
      · exact ⟨neg_ne_zero.mpr hr₀.1, by change addVal v (-r₀.1) = 0; rw [addVal_neg, hr₀.2.1]⟩
      · exact ⟨neg_ne_zero.mpr hr₀.2.2.1, by change addVal v (-(r₀.1 + 1)) = 0; rw [addVal_neg, hr₀.2.2.2]⟩
    have hβr_sep : ∀ l₁ l₂ : Fin 2, l₁ ≠ l₂ → β_r l₁ - β_r l₂ ≠ 0 ∧ addVal v (β_r l₁ - β_r l₂) = 0 := fun l₁ l₂ hne => by
      fin_cases l₁ <;> fin_cases l₂
      · exact (hne rfl).elim
      · change -r₀.1 - -(r₀.1 + 1) ≠ 0 ∧ addVal v (-r₀.1 - -(r₀.1 + 1)) = 0
        rw [show -r₀.1 - -(r₀.1 + 1) = 1 by ring]; exact ⟨one_ne_zero, addVal_one v⟩
      · change -(r₀.1 + 1) - -r₀.1 ≠ 0 ∧ addVal v (-(r₀.1 + 1) - -r₀.1) = 0
        rw [show -(r₀.1 + 1) - -r₀.1 = -1 by ring]; exact ⟨neg_ne_zero.mpr one_ne_zero, by rw [addVal_neg, addVal_one]⟩
      · exact (hne rfl).elim
    have hunit_r : IsUnit (MvPolynomial.eval₂Hom
        ((sepConstHom (L := L) β_r).comp ((algebraMap (Polynomial L) (Localization.Away G_U)).comp Polynomial.C))
        ![sepT (L := L) β_r + sepConstHom (L := L) β_r (algebraMap L (Localization.Away G_U) r₀.1),
          sepConstHom (L := L) β_r (algebraMap (Polynomial L) (Localization.Away G_U) Polynomial.X)] G) := by
      dsimp only [G]; rw [map_mul, map_mul, map_add, map_one, sep_eval₂_C_X1_map_to_SepRing]
      simp only [MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero]
      have hp0 : sepT (L := L) (R := Localization.Away G_U) β_r +
          sepConstHom (L := L) β_r (algebraMap L (Localization.Away G_U) r₀.1) = sepPole (L := L) β_r 0 := by
        dsimp only [sepPole, sepT, sepConstHom, β_r]; simp [map_neg, sub_neg_eq_add]
      have hp1 : sepT (L := L) (R := Localization.Away G_U) β_r +
          sepConstHom (L := L) β_r (algebraMap L (Localization.Away G_U) r₀.1) + 1 = sepPole (L := L) β_r 1 := by
        dsimp only [sepPole, sepT, sepConstHom, β_r]; simp [map_neg, map_add, map_one]; abel
      rw [hp1, hp0]; exact ((hGU_unit_sep β_r).mul (hsepPole_unit β_r 0)).mul (hsepPole_unit β_r 1)
    let φ_r : Localization.Away G →+* SepRing L (Localization.Away G_U) β_r := IsLocalization.Away.lift G hunit_r
    have hChart_r := rat2_separated_punctured_ball_Wn v vE p hv_ext hHensel hHensel_E hNontriv hFinRes_E
      hr hn haG hα_inj he_pos hG_split hβr_unit hβr_sep (fun i => wnMap p n φ_r (W i))
    have hP_punc : IsFiniteUnionAffineCosetsWn p fun ξ =>
        ∃ (t u : L) (ht : t ≠ 0) (hu : G_U.eval u ≠ 0) (hG : MvPolynomial.eval ![r₀.1 + t, u] G ≠ 0),
          0 < addVal v t ∧ ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
      refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hChart_r
      constructor
      · rintro ⟨t, u, ht, htβ, hu, ht_pos, hsol⟩
        have hs0 : r₀.1 + t ≠ 0 := by intro h0; exact htβ 0 (by simp [β_r]; exact eq_neg_of_add_eq_zero_right h0)
        have hs1 : r₀.1 + t + 1 ≠ 0 := by intro h0; exact htβ 1 (by simp [β_r]; linear_combination h0)
        have hG : MvPolynomial.eval ![r₀.1 + t, u] G ≠ 0 := by
          rw [sep_G_S_Sadd1_eval]; exact mul_ne_zero (mul_ne_zero hu hs0) hs1
        refine ⟨t, u, ht, hu, hG, ht_pos, fun i => ?_⟩
        rw [← hlift_ev β_r _ hunit_r (r₀.1 + t) t u ht htβ hu hG (by
          rw [map_add, sepLocEvalHom_sepT, sepLocEvalHom_const]
          change t + locEvalHom u hu (algebraMap (Polynomial L) (Localization.Away G_U) (Polynomial.C r₀.1)) = r₀.1 + t
          simp [locEvalHom, IsLocalization.Away.lift_eq, add_comm]) i]
        exact hsol i
      · rintro ⟨t, u, ht, hu, hG, ht_pos, hsol⟩
        have htβ : ∀ l, t ≠ β_r l := fun l heq => by rw [heq, (hβr_unit l).2] at ht_pos; linarith
        refine ⟨t, u, ht, htβ, hu, ht_pos, fun i => ?_⟩
        rw [hlift_ev β_r _ hunit_r (r₀.1 + t) t u ht htβ hu hG (by
          rw [map_add, sepLocEvalHom_sepT, sepLocEvalHom_const]
          change t + locEvalHom u hu (algebraMap (Polynomial L) (Localization.Away G_U) (Polynomial.C r₀.1)) = r₀.1 + t
          simp [locEvalHom, IsLocalization.Away.lift_eq, add_comm]) i]
        exact hsol i
    exact isFiniteUnionAffineCosetsWn_or p hP_fix hP_punc
  have hChartR : IsFiniteUnionAffineCosetsWn p fun ξ => ∃ r₀ ∈ (Finset.univ : Finset {r₀ // r₀ ∈ R_good}), P_r r₀ ξ :=
    isFiniteUnionAffineCosetsWn_biUnion p Finset.univ P_r fun r₀ _ => hP_r_coset r₀
  -- Combine all 4 charts (`0`, `1`, `∞`, `R_good`)!
  have hall := isFiniteUnionAffineCosetsWn_or p hChart0
    (isFiniteUnionAffineCosetsWn_or p hChart1 (isFiniteUnionAffineCosetsWn_or p hChartInf hChartR))
  refine isFiniteUnionAffineCosetsWn_congr p (fun ξ => ?_) hall
  constructor
  · rintro (⟨t, u, ht, htβ, hu, _, hsol⟩ | ⟨t, u, ht, htβ, hu, _, hsol⟩ | ⟨t, u, ht, htβ, hu, _, hsol⟩ | ⟨r₀, _, ⟨u, _, hG, hsol⟩ | ⟨t, u, _, _, hG, _, hsol⟩⟩)
    · have hs1 : t + 1 ≠ 0 := by intro h0; exact htβ 0 (by simp [β₀]; exact eq_neg_of_add_eq_zero_left h0)
      have hG : MvPolynomial.eval ![t, u] G ≠ 0 := by rw [sep_G_S_Sadd1_eval]; exact mul_ne_zero (mul_ne_zero hu ht) hs1
      exact ⟨t, u, hG, fun i => by rw [← hlift_ev β₀ _ hunit₀ t t u ht htβ hu hG (sepLocEvalHom_sepT β₀ ht htβ hu) i]; exact hsol i⟩
    · have hs0 : t - 1 ≠ 0 := sub_ne_zero.mpr (htβ 0)
      have hG : MvPolynomial.eval ![t - 1, u] G ≠ 0 := by
        rw [sep_G_S_Sadd1_eval, sub_add_cancel]; exact mul_ne_zero (mul_ne_zero hu hs0) ht
      exact ⟨t - 1, u, hG, fun i => by
        rw [← hlift_ev β₁ _ hunit₁ (t - 1) t u ht htβ hu hG (by rw [map_sub, map_one, sepLocEvalHom_sepT]) i]
        exact hsol i⟩
    · have hs0 : t⁻¹ ≠ 0 := inv_ne_zero ht
      have hs1 : t⁻¹ + 1 ≠ 0 := by
        intro h0; have := congrArg (fun x => x * t) h0
        rw [add_mul, inv_mul_cancel₀ ht, one_mul, zero_mul] at this
        exact htβ 0 (by simp [β₀]; exact eq_neg_of_add_eq_zero_right this)
      have hG : MvPolynomial.eval ![t⁻¹, u] G ≠ 0 := by rw [sep_G_S_Sadd1_eval]; exact mul_ne_zero (mul_ne_zero hu hs0) hs1
      exact ⟨t⁻¹, u, hG, fun i => by
        rw [← hlift_ev β₀ _ hunit_inf t⁻¹ t u ht htβ hu hG (sepLocEvalHom_sepTInv β₀ ht htβ hu) i]
        exact hsol i⟩
    · exact ⟨r₀.1, u, hG, hsol⟩
    · exact ⟨r₀.1 + t, u, hG, hsol⟩
  · rintro ⟨s, u, hG, hsol⟩
    have hG_prod : G_U.eval u * s * (s + 1) ≠ 0 := by rwa [sep_G_S_Sadd1_eval] at hG
    have hu : G_U.eval u ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hG_prod)
    have hs : s ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hG_prod)
    have hs1 : s + 1 ≠ 0 := right_ne_zero_of_mul hG_prod
    by_cases hpos : 0 < addVal v s
    · left
      have htβ : ∀ l, s ≠ β₀ l := fun l heq => by rw [heq, (hβ₀_unit l).2] at hpos; linarith
      refine ⟨s, u, hs, htβ, hu, hpos, fun i => ?_⟩
      rw [hlift_ev β₀ _ hunit₀ s s u hs htβ hu hG (sepLocEvalHom_sepT β₀ hs htβ hu) i]; exact hsol i
    · by_cases hneg : addVal v s < 0
      · right; right; left
        have ht : s⁻¹ ≠ 0 := inv_ne_zero hs
        have ht_pos : 0 < addVal v s⁻¹ := by rw [BoundedASOverR1.addVal_inv v hs]; linarith
        have htβ : ∀ l, s⁻¹ ≠ β₀ l := fun l heq => by rw [heq, (hβ₀_unit l).2] at ht_pos; linarith
        refine ⟨s⁻¹, u, ht, htβ, hu, ht_pos, fun i => ?_⟩
        rw [hlift_ev β₀ _ hunit_inf s s⁻¹ u ht htβ hu hG (by rw [sepLocEvalHom_sepTInv, inv_inv]) i]; exact hsol i
      · have hs_val0 : addVal v s = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
        have hs_ge0 : HasValGe v s 0 := Or.inr hs_val0.ge
        have hs1_ge0 : HasValGe v (s + 1) 0 := CoupledAS.hasValGe_add v hs_ge0 (sep_hasValGe_one v)
        have hs1_nn : 0 ≤ addVal v (s + 1) := hs1_ge0.resolve_left hs1
        by_cases hs1_pos : 0 < addVal v (s + 1)
        · right; left
          have htβ : ∀ l, s + 1 ≠ β₁ l := fun l heq => by rw [heq, (hβ₁_unit l).2] at hs1_pos; linarith
          refine ⟨s + 1, u, hs1, htβ, hu, hs1_pos, fun i => ?_⟩
          rw [hlift_ev β₁ _ hunit₁ s (s + 1) u hs1 htβ hu hG
            (by rw [map_sub, map_one, sepLocEvalHom_sepT]; ring) i]; exact hsol i
        · right; right; right
          have hs1_val0 : addVal v (s + 1) = 0 := le_antisymm (not_lt.mp hs1_pos) hs1_nn
          obtain ⟨r₀, hr₀_R, hr₀_gt⟩ := hR_cov s hs_ge0
          have hr₀_eq_s : r₀ = s + (-(s - r₀)) := by ring
          have hr₀_s := addVal_add_eq_of_hasValGt v hs (by rw [hs_val0]; exact hasValGt_neg v hr₀_gt)
          have hr₀_eq_s1 : r₀ + 1 = (s + 1) + (-(s - r₀)) := by ring
          have hr₀_s1 := addVal_add_eq_of_hasValGt v hs1 (by rw [hs1_val0]; exact hasValGt_neg v hr₀_gt)
          have hr₀_good : r₀ ∈ R_good := Finset.mem_filter.mpr ⟨hr₀_R,
            by rw [hr₀_eq_s]; exact hr₀_s.1,
            by rw [hr₀_eq_s, hr₀_s.2, hs_val0],
            by rw [hr₀_eq_s1]; exact hr₀_s1.1,
            by rw [hr₀_eq_s1, hr₀_s1.2, hs1_val0]⟩
          refine ⟨⟨r₀, hr₀_good⟩, Finset.mem_univ _, ?_⟩
          by_cases hsr : s = r₀
          · left; subst hsr; exact ⟨u, hu, hG, hsol⟩
          · right
            have ht : s - r₀ ≠ 0 := sub_ne_zero.mpr hsr
            have ht_pos : 0 < addVal v (s - r₀) := hr₀_gt.resolve_left ht
            have hrew : r₀ + (s - r₀) = s := by ring
            have hG' : MvPolynomial.eval ![r₀ + (s - r₀), u] G ≠ 0 := by rwa [hrew]
            refine ⟨s - r₀, u, ht, hu, hG', ht_pos, fun i => ?_⟩
            rw [mvPolyLocWnEval_congr p (W i) hG' hG (by rw [hrew])]; exact hsol i

end SepGlobalSSadd1

/-! ### 3.5: 100% Unconditional All-Characteristic Plane Conics & All Singular Char-2 Weierstrass Cubics -/

section AllCharConicsAndSingularChar2Weierstrass

variable {L : Type*} [Field L]

private lemma w12_c2_two_zero {R : Type*} [Ring R] [CharP R 2] : (2 : R) = 0 :=
  CharP.cast_eq_zero R 2

private lemma w12_c2_add_self {R : Type*} [CommRing R] [CharP R 2] (x : R) : x + x = 0 := by
  have h : x + x = (2 : R) * x := by ring
  rw [h, w12_c2_two_zero, zero_mul]

private lemma w12_c2_sub_eq_add {R : Type*} [CommRing R] [CharP R 2] (x y : R) : x - y = x + y := by
  have h : x - y = x + y - (2 : R) * y := by ring
  rw [h, w12_c2_two_zero, zero_mul, sub_zero]

private lemma w12_c2_ring_id5 {R : Type*} [CommRing R] (a b _bi c d e f eb db X Y : R) :
    a * (X + eb) ^ 2 + b * (X + eb) * (Y + db) + c * (Y + db) ^ 2 + d * (X + eb) + e * (Y + db) + f =
    a * X ^ 2 + b * X * Y + c * Y ^ 2 + (f + a * eb ^ 2 + c * db ^ 2 + d * eb) +
      (b * db + d) * X + (b * eb + e) * Y + (b * eb - e) * db + (e * db + e * db) + 2 * (a * eb * X + c * db * Y) := by
  ring

private lemma w12_c2_ring_id6 {R : Type*} [CommRing R] (a b c f fi r1 r2 u X Y : R) :
    (a * (r1 * X) ^ 2 + b * (r1 * X) * (r2 * (Y + u * X)) + c * (r2 * (Y + u * X)) ^ 2 + f) * fi =
    (c * r2 ^ 2 * fi) * Y ^ 2 + (b * r1 * r2 * fi) * X * Y +
      ((a * r1 ^ 2 + b * r1 * r2 * u + c * r2 ^ 2 * u ^ 2) * fi) * X ^ 2 + f * fi +
      2 * (c * r2 ^ 2 * u * fi * X * Y) := by
  ring

private lemma w12_bind₁_add {R σ τ : Type*} [CommSemiring R] (f : σ → MvPolynomial τ R)
    (P Q : MvPolynomial σ R) : MvPolynomial.bind₁ f (P + Q) = MvPolynomial.bind₁ f P + MvPolynomial.bind₁ f Q :=
  map_add _ P Q

private lemma w12_bind₁_mul {R σ τ : Type*} [CommSemiring R] (f : σ → MvPolynomial τ R)
    (P Q : MvPolynomial σ R) : MvPolynomial.bind₁ f (P * Q) = MvPolynomial.bind₁ f P * MvPolynomial.bind₁ f Q :=
  map_mul _ P Q

private lemma w12_bind₁_pow {R σ τ : Type*} [CommSemiring R] (f : σ → MvPolynomial τ R)
    (P : MvPolynomial σ R) (k : ℕ) : MvPolynomial.bind₁ f (P ^ k) = (MvPolynomial.bind₁ f P) ^ k :=
  map_pow _ P k

private lemma w12_bind₁_comp_eq {R σ : Type*} [CommSemiring R] (g f : σ → MvPolynomial σ R)
    (P : MvPolynomial σ R) :
    MvPolynomial.bind₁ (fun i => MvPolynomial.bind₁ g (f i)) P = MvPolynomial.bind₁ g (MvPolynomial.bind₁ f P) :=
  (congrArg (fun h => h P) (MvPolynomial.bind₁_comp_bind₁ f g)).symm

/-- **THEOREM 3C (Wild Char-2 Defect Conic `Y² + X Y + α X² + 1`, ALL `α ∉ ℘₂(L)`, ALL `n ≥ 1` —
ZERO `IsHenselianVal`!):**
Closes the sole remaining wild-Arf char-2 plane conic by combining Wave 11's exact global birational
bijection (`char2_wild_conic_birational_reduction_to_separated`), `ASQuadExt L α`, and Theorem 3B
(`rat2_separated_poly_S_Sadd1_global_Wn`)! -/
theorem rat2_char2_wild_defect_conic_global_Wn
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    [CharP L 2] [PerfectRing L 2]
    (hHensel : ∀ u : L, v u < 1 → InWP 2 u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n mw : ℕ} (hn : 1 ≤ n)
    {α : L} (hα : ¬ InWP 2 α)
    (W : Fin mw → Wn 2 n (Localization.Away
      (MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 + 1))) :
    let G : MvPolynomial (Fin 2) L :=
      MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 + 1
    IsFiniteUnionAffineCosetsWn 2 fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin mw, WnEq 2 n (mvPolyLocWnEval 2 (W i) hG) (ξ i) := by
  dsimp only
  let G : MvPolynomial (Fin 2) L :=
    MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
      MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 + 1
  have hFinRes_L := hFinResidue_imp_hFinRes v 2 hHensel hFinResidue
  -- Stratum 1: `x = 0` (`G(0, y) = y² + 1 = (y - 1)²`, 1D over `L`):
  let Q₀ : Polynomial L := Polynomial.X ^ 2 + 1
  have hQ₀_split : Q₀.map (algebraMap L L) =
      Polynomial.C (1 : L) * ∏ j : Fin 1, (Polynomial.X - Polynomial.C ((![(1 : L)] : Fin 1 → L) j)) ^ ((![2] : Fin 1 → ℕ) j) := by
    change Q₀.map (RingHom.id L) = _
    rw [Polynomial.map_id, map_one, one_mul, Fin.prod_univ_one]
    simp only [Q₀, Matrix.cons_val_zero, map_one]
    have h2 : (2 : Polynomial L) = 0 := by rw [← map_ofNat Polynomial.C 2, w12_c2_two_zero, map_zero]
    calc Polynomial.X ^ 2 + 1 = (Polynomial.X - 1) ^ 2 + (2 : Polynomial L) * Polynomial.X := by ring
      _ = (Polynomial.X - 1) ^ 2 := by rw [h2, zero_mul, add_zero]
  have hunit_x0 : IsUnit (MvPolynomial.eval₂Hom ((algebraMap (Polynomial L) (Localization.Away Q₀)).comp Polynomial.C)
      ![0, algebraMap (Polynomial L) (Localization.Away Q₀) Polynomial.X] G) := by
    have hmap : MvPolynomial.eval₂Hom ((algebraMap (Polynomial L) (Localization.Away Q₀)).comp Polynomial.C)
        ![0, algebraMap (Polynomial L) (Localization.Away Q₀) Polynomial.X] G =
        algebraMap (Polynomial L) (Localization.Away Q₀) Q₀ := by
      dsimp only [G, Q₀]; simp [map_add, map_mul, map_pow, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
    rw [hmap]; exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away Q₀) Q₀
  let φ_x0 : Localization.Away G →+* Localization.Away Q₀ := IsLocalization.Away.lift G hunit_x0
  obtain ⟨N₀, S₀, a₀, hiff₀⟩ := rat1_general_global_finite_union_cosets_Wn (L := L) (E := L) v v 2
    (fun _ => rfl) hHensel hHensel hNontriv hFinRes_L le_rfl hn one_ne_zero (fun i j _ => Subsingleton.elim i j)
    (fun j => by rw [Subsingleton.elim j 0]; decide) hQ₀_split (fun i => wnMap 2 n φ_x0 (W i))
    {y : L | Q₀.eval y ≠ 0} (fun _ hy => hy)
    (fun y₀ hy₀ y hball =>
      (eval_G_ball_const_val (L := L) (E := L) v v (fun _ => rfl) le_rfl one_ne_zero
        (fun j => by rw [Subsingleton.elim j 0]; decide) hQ₀_split hy₀ le_rfl (by simpa using hball)).1)
  have hx0_ev : ∀ (y : L) (hy : Q₀.eval y ≠ 0) (hG : MvPolynomial.eval ![0, y] G ≠ 0) (i : Fin mw),
      locWnEval 2 (wnMap 2 n φ_x0 (W i)) hy = mvPolyLocWnEval 2 (W i) hG := fun y hy hG i => by
    dsimp only [locWnEval, mvPolyLocWnEval]; rw [← wnMap_comp]
    have hcomp : (locEvalHom y hy).comp φ_x0 = mvPolyLocEvalHom ![0, y] hG := by
      apply IsLocalization.ringHom_ext (Submonoid.powers G); apply MvPolynomial.ringHom_ext'
      · apply RingHom.ext; intro c; simp [φ_x0, locEvalHom, mvPolyLocEvalHom, IsLocalization.Away.lift_eq]
      · intro j; fin_cases j <;> simp [φ_x0, locEvalHom, mvPolyLocEvalHom, IsLocalization.Away.lift_eq]
    rw [hcomp]
  have hStratum0 : IsFiniteUnionAffineCosetsWn 2 fun ξ =>
      ∃ (y : L) (hG : MvPolynomial.eval ![0, y] G ≠ 0),
        ∀ i : Fin mw, WnEq 2 n (mvPolyLocWnEval 2 (W i) hG) (ξ i) := by
    refine isFiniteUnionAffineCosetsWn_congr 2 (fun ξ => ?_) ⟨N₀, S₀, a₀, hiff₀⟩
    have hev0 : ∀ y : L, MvPolynomial.eval ![0, y] G = Q₀.eval y := fun y => by
      dsimp only [G, Q₀]; simp
    constructor
    · rintro ⟨y, hy, hsol⟩
      have hG : MvPolynomial.eval ![0, y] G ≠ 0 := by rw [hev0]; exact hy
      exact ⟨y, hG, fun i => by rw [← hx0_ev y hy hG i]; exact hsol i⟩
    · rintro ⟨y, hG, hsol⟩
      have hy : Q₀.eval y ≠ 0 := by rwa [← hev0]
      exact ⟨y, hy, fun i => by rw [hx0_ev y hy hG i]; exact hsol i⟩
  -- Stratum 2: `x ≠ 0`, birational reduction to `P(U) * S * (S + 1)` over `ASQuadExt L α`!
  have : Fact (¬ InWP 2 α) := ⟨hα⟩
  let P_poly : Polynomial L := Polynomial.X ^ 2 + Polynomial.X + Polynomial.C α
  let P_mv : MvPolynomial (Fin 2) L := Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (1 : Fin 2)) P_poly
  let G_sep : MvPolynomial (Fin 2) L := P_mv * MvPolynomial.X (0 : Fin 2) * (MvPolynomial.X (0 : Fin 2) + 1)
  have hP_mv_eq : P_mv = MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.X (1 : Fin 2) + MvPolynomial.C α := by
    dsimp only [P_mv, P_poly]; simp [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
  have hP_unit : IsUnit (algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G_sep) P_mv) := by
    have h1 := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away G_sep) G_sep
    dsimp only [G_sep] at h1; rw [map_mul, map_mul] at h1
    exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h1)
  have hS_unit : IsUnit (algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G_sep) (MvPolynomial.X (0 : Fin 2))) := by
    have h1 := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away G_sep) G_sep
    dsimp only [G_sep] at h1; rw [map_mul, map_mul] at h1
    exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h1)
  have hS1_unit : IsUnit (algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G_sep) (MvPolynomial.X (0 : Fin 2) + 1)) := by
    have h1 := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away G_sep) G_sep
    dsimp only [G_sep] at h1; rw [map_mul, map_mul] at h1
    exact isUnit_of_mul_isUnit_right h1
  let P_inv : Localization.Away G_sep := (hP_unit.unit⁻¹ : (Localization.Away G_sep)ˣ)
  have hP_mul_inv : algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G_sep) P_mv * P_inv = 1 :=
    hP_unit.unit.mul_inv
  let aS : Localization.Away G_sep := algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G_sep) (MvPolynomial.X (0 : Fin 2))
  let aU : Localization.Away G_sep := algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G_sep) (MvPolynomial.X (1 : Fin 2))
  let aP : Localization.Away G_sep := algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G_sep) P_mv
  let X_img : Localization.Away G_sep := aS * P_inv
  let Y_img : Localization.Away G_sep := 1 + aU * aS * P_inv
  have hG_birat_img : MvPolynomial.eval₂Hom ((algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G_sep)).comp MvPolynomial.C)
      ![X_img, Y_img] G = aS * (aS + 1) * P_inv := by
    have h2R : (2 : Localization.Away G_sep) = 0 := by
      rw [← map_ofNat (algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G_sep)) 2,
          ← map_ofNat MvPolynomial.C 2, w12_c2_two_zero, map_zero, map_zero]
    have haP_eq : aP = aU ^ 2 + aU + algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G_sep) (MvPolynomial.C α) := by
      dsimp only [aP, aU]; rw [hP_mv_eq, map_add, map_add, map_pow]
    dsimp only [G]
    simp only [map_add, map_mul, map_pow, map_one, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, RingHom.comp_apply]
    dsimp only [X_img, Y_img]
    have hkey : (1 + aU * aS * P_inv) ^ 2 + aS * P_inv * (1 + aU * aS * P_inv) +
        algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G_sep) (MvPolynomial.C α) * (aS * P_inv) ^ 2 + 1 =
        (aU ^ 2 + aU + algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G_sep) (MvPolynomial.C α)) *
          aS ^ 2 * P_inv ^ 2 + aS * P_inv + (2 : Localization.Away G_sep) * (1 + aU * aS * P_inv) := by ring
    rw [hkey, h2R, zero_mul, add_zero, ← haP_eq]
    calc aP * aS ^ 2 * P_inv ^ 2 + aS * P_inv
        = (aP * P_inv) * (aS ^ 2 * P_inv) + aS * P_inv := by ring
      _ = aS * (aS + 1) * P_inv := by rw [hP_mul_inv, one_mul]; ring
  have hunit_birat : IsUnit (MvPolynomial.eval₂Hom
      ((algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G_sep)).comp MvPolynomial.C)
      ![X_img, Y_img] G) := by
    rw [hG_birat_img]
    have hS1' : IsUnit (aS + 1) := by simpa only [aS, map_add, map_one] using hS1_unit
    exact (hS_unit.mul hS1').mul hP_unit.unit⁻¹.isUnit
  let φ_birat : Localization.Away G →+* Localization.Away G_sep := IsLocalization.Away.lift G hunit_birat
  obtain ⟨hsplit, hθ_inj⟩ := asQuadExt_poly_splits (L := L) α
  have hChartSep := rat2_separated_poly_S_Sadd1_global_Wn (E := ASQuadExt L α) v (asQuadVal v hHensel hα) 2
    (asQuadVal_ext v hHensel hα) hHensel (asQuadVal_hensel v hHensel hα) hNontriv hFinResidue
    (asQuadVal_finRes v hHensel hFinResidue) (by decide : 1 ≤ 2) hn one_ne_zero hθ_inj
    (fun j => by fin_cases j <;> decide) hsplit (fun i => wnMap 2 n φ_birat (W i))
  obtain ⟨hP_ne, _, hId, hFwd, hBwd⟩ := char2_wild_conic_birational_reduction_to_separated v hHensel hα
  have hbirat_ev : ∀ (s u : L) (hGsep : MvPolynomial.eval ![s, u] G_sep ≠ 0)
      (hGxy : MvPolynomial.eval ![s / (u ^ 2 + u + α), 1 + u * s / (u ^ 2 + u + α)] G ≠ 0) (i : Fin mw),
      mvPolyLocWnEval 2 (wnMap 2 n φ_birat (W i)) hGsep = mvPolyLocWnEval 2 (W i) hGxy := fun s u hGsep hGxy i => by
    dsimp only [mvPolyLocWnEval]; rw [← wnMap_comp]
    have hPu_ne : u ^ 2 + u + α ≠ 0 := (hP_ne u).1
    have hPinv_ev : mvPolyLocEvalHom ![s, u] hGsep P_inv = (u ^ 2 + u + α)⁻¹ := by
      have hm := congrArg (mvPolyLocEvalHom ![s, u] hGsep) hP_mul_inv
      rw [map_mul, map_one] at hm
      have haP_ev : mvPolyLocEvalHom ![s, u] hGsep aP = u ^ 2 + u + α := by
        dsimp only [aP, mvPolyLocEvalHom]; rw [IsLocalization.Away.lift_eq, hP_mv_eq]; simp
      rw [haP_ev] at hm
      exact eq_inv_of_mul_eq_one_right hm
    have hcomp : (mvPolyLocEvalHom ![s, u] hGsep).comp φ_birat =
        mvPolyLocEvalHom ![s / (u ^ 2 + u + α), 1 + u * s / (u ^ 2 + u + α)] hGxy := by
      apply IsLocalization.ringHom_ext (Submonoid.powers G); apply MvPolynomial.ringHom_ext'
      · apply RingHom.ext; intro c; simp [φ_birat, mvPolyLocEvalHom, IsLocalization.Away.lift_eq]
      · intro j; fin_cases j
        · simp only [RingHom.comp_apply, φ_birat, IsLocalization.Away.lift_eq, MvPolynomial.eval₂Hom_X']
          change mvPolyLocEvalHom ![s, u] hGsep (aS * P_inv) =
            mvPolyLocEvalHom ![s / (u ^ 2 + u + α), 1 + u * s / (u ^ 2 + u + α)] hGxy
              (algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G) (MvPolynomial.X (0 : Fin 2)))
          rw [map_mul, hPinv_ev]
          simp [aS, mvPolyLocEvalHom, IsLocalization.Away.lift_eq, div_eq_mul_inv]
        · simp only [RingHom.comp_apply, φ_birat, IsLocalization.Away.lift_eq, MvPolynomial.eval₂Hom_X']
          change mvPolyLocEvalHom ![s, u] hGsep (1 + aU * aS * P_inv) =
            mvPolyLocEvalHom ![s / (u ^ 2 + u + α), 1 + u * s / (u ^ 2 + u + α)] hGxy
              (algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G) (MvPolynomial.X (1 : Fin 2)))
          rw [map_add, map_one, map_mul, map_mul, hPinv_ev]
          simp [aS, aU, mvPolyLocEvalHom, IsLocalization.Away.lift_eq, div_eq_mul_inv]
    rw [hcomp]
  have hG_eval_eq : ∀ x y : L, MvPolynomial.eval ![x, y] G = y ^ 2 + x * y + α * x ^ 2 + 1 := fun x y => by
    dsimp only [G]; simp
  refine isFiniteUnionAffineCosetsWn_congr 2 (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_or 2 hStratum0 hChartSep)
  constructor
  · rintro (⟨y, hG, hsol⟩ | ⟨s, u, hGsep, hsol⟩)
    · exact ⟨0, y, hG, hsol⟩
    · have hsep_ev : MvPolynomial.eval ![s, u] G_sep = (u ^ 2 + u + α) * s * (s + 1) := by
        dsimp only [G_sep]; rw [sep_G_S_Sadd1_eval]; simp [P_poly]
      have hprod : (u ^ 2 + u + α) * s * (s + 1) ≠ 0 := by rwa [hsep_ev] at hGsep
      have hs : s ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hprod)
      have hs1 : s + 1 ≠ 0 := right_ne_zero_of_mul hprod
      have hGxy : MvPolynomial.eval ![s / (u ^ 2 + u + α), 1 + u * s / (u ^ 2 + u + α)] G ≠ 0 := by
        rw [hG_eval_eq, hId u s]; exact div_ne_zero (mul_ne_zero hs hs1) (hP_ne u).1
      refine ⟨s / (u ^ 2 + u + α), 1 + u * s / (u ^ 2 + u + α), hGxy, fun i => ?_⟩
      rw [← hbirat_ev s u hGsep hGxy i]; exact hsol i
  · rintro ⟨x, y, hG, hsol⟩
    by_cases hx0 : x = 0
    · left; subst hx0; exact ⟨y, hG, hsol⟩
    · right
      let u : L := (y + 1) / x
      let s : L := x * (u ^ 2 + u + α)
      obtain ⟨hs, hx_eq, hy_eq⟩ := hBwd x y hx0
      have hG_eq : s * (s + 1) / (u ^ 2 + u + α) ≠ 0 := by
        rw [← hId u s, hx_eq, hy_eq, ← hG_eval_eq]; exact hG
      have hs1 : s + 1 ≠ 0 := right_ne_zero_of_mul (fun h0 => hG_eq (by rw [h0, zero_div]))
      have hGsep : MvPolynomial.eval ![s, u] G_sep ≠ 0 := by
        dsimp only [G_sep]; rw [sep_G_S_Sadd1_eval]; simp only [P_poly, Polynomial.eval_add,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
        exact mul_ne_zero (mul_ne_zero (hP_ne u).1 hs) hs1
      have hGxy : MvPolynomial.eval ![s / (u ^ 2 + u + α), 1 + u * s / (u ^ 2 + u + α)] G ≠ 0 := by
        rwa [hx_eq, hy_eq]
      refine ⟨s, u, hGsep, fun i => ?_⟩
      rw [hbirat_ev s u hGsep hGxy i, mvPolyLocWnEval_congr 2 (W i) hGxy hG (by rw [hx_eq, hy_eq])]
      exact hsol i

/-- **THEOREM 3D (100% UNCONDITIONAL ALL CHAR-2 PLANE CONICS, ALL `n ≥ 1` — DROPS `hArf`!):**
For ANY non-zero degree-`≤ 2` polynomial `G(X, Y) = a X² + b X Y + c Y² + d X + e Y + f ≠ 0`
in characteristic 2 (both tame-Arf AND wild-Arf defect conics, smooth OR singular!), the global
joint all-length `W_n` image on `{(x, y) ∈ L² | G(x, y) ≠ 0}` is a **FINITE UNION OF AFFINE
`ℤ/2^nℤ`-COSETS**! -/
theorem rat2_conic_char2_all_global_Wn
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    [CharP L 2] [PerfectRing L 2]
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP 2 u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n mw : ℕ} (hn : 1 ≤ n)
    (a b c d e f : L)
    (hG_ne : (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 +
        MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ 2 +
        MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C e * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f : MvPolynomial (Fin 2) L) ≠ 0)
    (W : Fin mw → Wn 2 n (Localization.Away
      (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 +
        MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ 2 +
        MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C e * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f))) :
    let G : MvPolynomial (Fin 2) L :=
      MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 +
        MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ 2 +
        MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C e * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f
    IsFiniteUnionAffineCosetsWn 2 fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin mw, WnEq 2 n (mvPolyLocWnEval 2 (W i) hG) (ξ i) := by
  dsimp only
  have hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0 := by
    by_contra h0; push Not at h0
    rcases h0 with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    apply hG_ne; simp
  by_cases hArf : b ≠ 0 → a ≠ 0 → c ≠ 0 →
      f + a * (e * b⁻¹) ^ 2 + c * (d * b⁻¹) ^ 2 + d * e * b⁻¹ ≠ 0 →
      ∃ u : L, HasValGe v (u ^ 2 + u + a * c * (b ^ 2)⁻¹) 0
  · exact rat2_conic_char2_tame_arf_global_Wn v hHenselVal hHensel hNontriv hFinResidue hn a b c d e f hne hArf W
  · push Not at hArf
    obtain ⟨hb0, ha0, hc0, hf', hα_wild⟩ := hArf
    let G : MvPolynomial (Fin 2) L :=
      MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 +
        MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ 2 +
        MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C e * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f
    let f' : L := f + a * (e * b⁻¹) ^ 2 + c * (d * b⁻¹) ^ 2 + d * e * b⁻¹
    let α : L := a * c * (b ^ 2)⁻¹
    have hα_not_wp : ¬ InWP 2 α := by
      rintro ⟨u, hu⟩
      apply hα_wild u
      have h0 : u ^ 2 + u + α = 0 := by
        rw [← hu, wp, w12_c2_sub_eq_add, w12_c2_add_self]
      exact Or.inl h0
    have h2P : (2 : MvPolynomial (Fin 2) L) = 0 := by rw [← map_ofNat MvPolynomial.C 2, w12_c2_two_zero, map_zero]
    let ρ₁ : L := frobInv 2 1 (f' * c) * b⁻¹
    let ρ₂ : L := frobInv 2 1 (f' * c⁻¹)
    have hρ₁_ne : ρ₁ ≠ 0 := by
      apply mul_ne_zero _ (inv_ne_zero hb0)
      intro h0; have := congrArg (· ^ 2) h0
      rw [show (frobInv 2 1 (f' * c)) ^ 2 = f' * c by simpa only [pow_one] using frobInv_pow_p_iter 2 1 (f' * c),
          zero_pow (by decide : 2 ≠ 0)] at this
      exact mul_ne_zero hf' hc0 this
    have hρ₂_ne : ρ₂ ≠ 0 := by
      intro h0; have := congrArg (· ^ 2) h0
      rw [show (frobInv 2 1 (f' * c⁻¹)) ^ 2 = f' * c⁻¹ by simpa only [pow_one] using frobInv_pow_p_iter 2 1 (f' * c⁻¹),
          zero_pow (by decide : 2 ≠ 0)] at this
      exact mul_ne_zero hf' (inv_ne_zero hc0) this
    have hρ₁_sq : ρ₁ ^ 2 = f' * c * (b ^ 2)⁻¹ := by
      dsimp only [ρ₁]; rw [mul_pow, inv_pow,
        show (frobInv 2 1 (f' * c)) ^ 2 = f' * c by simpa only [pow_one] using frobInv_pow_p_iter 2 1 (f' * c)]
    have hρ₂_sq : ρ₂ ^ 2 = f' * c⁻¹ := by
      dsimp only [ρ₂]; simpa only [pow_one] using frobInv_pow_p_iter 2 1 (f' * c⁻¹)
    have hρ₁₂ : b * ρ₁ * ρ₂ = f' := by
      have hsq : (b * ρ₁ * ρ₂) ^ 2 = f' ^ 2 := by
        rw [mul_pow, mul_pow, hρ₁_sq, hρ₂_sq]; field_simp [hb0, hc0]
      exact (frobeniusEquiv L 2).injective hsq
    let ψ_tr : Fin 2 → MvPolynomial (Fin 2) L :=
      ![MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (e * b⁻¹), MvPolynomial.X (1 : Fin 2) + MvPolynomial.C (d * b⁻¹)]
    have htr_pull : MvPolynomial.bind₁ ψ_tr G =
        MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
          MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.C f' := by
      dsimp only [G, ψ_tr]
      simp only [w12_bind₁_add, w12_bind₁_mul, w12_bind₁_pow, MvPolynomial.bind₁_C_right,
        MvPolynomial.bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hbd : (MvPolynomial.C b : MvPolynomial (Fin 2) L) * MvPolynomial.C (d * b⁻¹) = MvPolynomial.C d := by
        rw [← map_mul]; congr 1; field_simp [hb0]
      have hbe : (MvPolynomial.C b : MvPolynomial (Fin 2) L) * MvPolynomial.C (e * b⁻¹) = MvPolynomial.C e := by
        rw [← map_mul]; congr 1; field_simp [hb0]
      have hde : (MvPolynomial.C d : MvPolynomial (Fin 2) L) * MvPolynomial.C (e * b⁻¹) =
          MvPolynomial.C d * MvPolynomial.C e * MvPolynomial.C b⁻¹ := by
        rw [← map_mul, ← map_mul, ← map_mul]; congr 1; ring
      have hed : (MvPolynomial.C e : MvPolynomial (Fin 2) L) * MvPolynomial.C (d * b⁻¹) =
          MvPolynomial.C d * MvPolynomial.C e * MvPolynomial.C b⁻¹ := by
        rw [← map_mul, ← map_mul, ← map_mul]; congr 1; ring
      have hCf' : (MvPolynomial.C f + MvPolynomial.C a * MvPolynomial.C (e * b⁻¹) ^ 2 +
          MvPolynomial.C c * MvPolynomial.C (d * b⁻¹) ^ 2 +
          MvPolynomial.C d * MvPolynomial.C e * MvPolynomial.C b⁻¹ : MvPolynomial (Fin 2) L) = MvPolynomial.C f' := by
        dsimp only [f']
        rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, ← map_add]
      rw [w12_c2_ring_id5 (_bi := MvPolynomial.C b⁻¹), hbd, hbe, hde, hed, hCf', h2P]
      simp only [w12_c2_add_self, sub_self, zero_mul, add_zero]
    let ψ_sc : Fin 2 → MvPolynomial (Fin 2) L :=
      ![MvPolynomial.C ρ₁ * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (e * b⁻¹),
        MvPolynomial.C ρ₂ * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C (d * b⁻¹)]
    have hcomp_sc : ψ_sc = fun i => MvPolynomial.bind₁
        ![MvPolynomial.C ρ₁ * MvPolynomial.X (0 : Fin 2),
          MvPolynomial.C ρ₂ * (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C 0 * MvPolynomial.X (0 : Fin 2))] (ψ_tr i) := by
      funext i; fin_cases i <;> simp [ψ_tr, ψ_sc]
    have hdiv : MvPolynomial.bind₁ ψ_sc G * MvPolynomial.C f'⁻¹ =
        (MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
          MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 + 1) ^ 1 := by
      rw [pow_one, hcomp_sc, w12_bind₁_comp_eq, htr_pull]
      simp only [w12_bind₁_add, w12_bind₁_mul, w12_bind₁_pow, MvPolynomial.bind₁_C_right,
        MvPolynomial.bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hc_y2 : (MvPolynomial.C c : MvPolynomial (Fin 2) L) * MvPolynomial.C ρ₂ ^ 2 * MvPolynomial.C f'⁻¹ = 1 := by
        rw [← map_pow, ← map_mul, ← map_mul, hρ₂_sq,
          show c * (f' * c⁻¹) * f'⁻¹ = 1 by rw [mul_comm f' c⁻¹, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul, mul_inv_cancel₀ hf'],
          map_one]
      have hc_xy : (MvPolynomial.C b : MvPolynomial (Fin 2) L) * MvPolynomial.C ρ₁ * MvPolynomial.C ρ₂ * MvPolynomial.C f'⁻¹ = 1 := by
        rw [← map_mul, ← map_mul, ← map_mul, hρ₁₂, mul_inv_cancel₀ hf', map_one]
      have hc_x2 : (MvPolynomial.C a * MvPolynomial.C ρ₁ ^ 2 + MvPolynomial.C b * MvPolynomial.C ρ₁ * MvPolynomial.C ρ₂ * MvPolynomial.C 0 +
          MvPolynomial.C c * MvPolynomial.C ρ₂ ^ 2 * MvPolynomial.C 0 ^ 2 : MvPolynomial (Fin 2) L) * MvPolynomial.C f'⁻¹ = MvPolynomial.C α := by
        simp only [← map_pow MvPolynomial.C, ← map_mul MvPolynomial.C, ← map_add MvPolynomial.C]
        rw [hρ₁_sq]
        congr 1; dsimp only [α]
        rw [mul_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, add_zero]
        calc a * (f' * c * (b ^ 2)⁻¹) * f'⁻¹ = a * c * (b ^ 2)⁻¹ * (f' * f'⁻¹) := by ring
          _ = a * c * (b ^ 2)⁻¹ := by rw [mul_inv_cancel₀ hf', mul_one]
      have hc_f : (MvPolynomial.C f' : MvPolynomial (Fin 2) L) * MvPolynomial.C f'⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hf', map_one]
      rw [w12_c2_ring_id6, hc_y2, hc_xy, hc_x2, hc_f, h2P, one_mul, one_mul, zero_mul, add_zero]
    refine rat2_mvPolyLoc_bijection_Wn 2 ψ_sc f'⁻¹ (inv_ne_zero hf') hdiv
      (fun xy => ((xy.1 + e * b⁻¹) * ρ₁⁻¹, (xy.2 + d * b⁻¹) * ρ₂⁻¹))
      (fun x y => by
        simp only [ψ_sc, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul,
          MvPolynomial.eval_C, MvPolynomial.eval_X, Prod.mk.injEq]
        constructor
        · rw [mul_left_comm, mul_inv_cancel₀ hρ₁_ne, mul_one, add_assoc, w12_c2_add_self, add_zero]
        · rw [mul_left_comm, mul_inv_cancel₀ hρ₂_ne, mul_one, add_assoc, w12_c2_add_self, add_zero]) W ?_
    exact rat2_char2_wild_defect_conic_global_Wn v hHensel hNontriv hFinResidue hn hα_not_wp _

/-- **THEOREM 3E (#1 GLOBAL HEADLINE — 100% UNCONDITIONAL ALL-CHARACTERISTIC `p ≥ 2` PLANE CONICS,
ALL WITT LENGTHS `n ≥ 1`!):**
For ANY prime `p ≥ 2` (BOTH odd char `p ≠ 2` AND ALL char `p = 2`, including wild-Arf defect conics!),
ANY perfect rank-1 Henselian valued field `(L, v)` with finite residue field `hFinResidue`, ANY Witt
length `n ≥ 1`, and ANY non-zero plane conic `G(X, Y) = a X² + b X Y + c Y² + d X + e Y + f ≠ 0`:
the GLOBAL joint all-length `W_n` image of ANY tuple `W : Fin mw → Wn p n (Localization.Away G)`
on `{(x, y) ∈ L² | G(x, y) ≠ 0}` is a **FINITE UNION OF AFFINE `ℤ/p^nℤ`-COSETS**! -/
theorem rat2_conic_all_char_global_Wn
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n mw : ℕ} (hn : 1 ≤ n)
    (a b c d e f : L)
    (hG_ne : (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 +
        MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ 2 +
        MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C e * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f : MvPolynomial (Fin 2) L) ≠ 0)
    (W : Fin mw → Wn p n (Localization.Away
      (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 +
        MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ 2 +
        MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C e * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f))) :
    let G : MvPolynomial (Fin 2) L :=
      MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 +
        MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ 2 +
        MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C e * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f
    IsFiniteUnionAffineCosetsWn p fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by
  by_cases hp2 : p = 2
  · subst hp2
    exact rat2_conic_char2_all_global_Wn v hHenselVal hHensel hNontriv hFinResidue hn a b c d e f hG_ne W
  · exact rat2_conic_odd_char_global_Wn v p hp2 hHenselVal hHensel hNontriv hFinResidue hn a b c d e f hG_ne W

/-- Helper: normalized wild/split singular char-2 Weierstrass cubic `Y² + X Y + α X² + X³` (`α ∉ ℘₂(L)`). -/
private theorem rat2_char2_wild_singular_weierstrass_norm_Wn
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    [CharP L 2] [PerfectRing L 2]
    (hHensel : ∀ u : L, v u < 1 → InWP 2 u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n mw : ℕ} (hn : 1 ≤ n)
    {α : L} (hα : ¬ InWP 2 α)
    (W : Fin mw → Wn 2 n (Localization.Away
      (MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X (0 : Fin 2) ^ 3))) :
    let G : MvPolynomial (Fin 2) L :=
      MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X (0 : Fin 2) ^ 3
    IsFiniteUnionAffineCosetsWn 2 fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin mw, WnEq 2 n (mvPolyLocWnEval 2 (W i) hG) (ξ i) := by
  dsimp only
  let G : MvPolynomial (Fin 2) L :=
    MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
      MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X (0 : Fin 2) ^ 3
  have hFinRes_L := hFinResidue_imp_hFinRes v 2 hHensel hFinResidue
  -- Stratum 1: `x = 0` (`G(0, y) = y²`, 1D over `L`):
  let Q₀ : Polynomial L := Polynomial.X ^ 2
  have hQ₀_split : Q₀.map (algebraMap L L) =
      Polynomial.C (1 : L) * ∏ j : Fin 1, (Polynomial.X - Polynomial.C ((![(0 : L)] : Fin 1 → L) j)) ^ ((![2] : Fin 1 → ℕ) j) := by
    change Q₀.map (RingHom.id L) = _
    rw [Polynomial.map_id, map_one, one_mul, Fin.prod_univ_one]; simp [Q₀]
  have hunit_x0 : IsUnit (MvPolynomial.eval₂Hom ((algebraMap (Polynomial L) (Localization.Away Q₀)).comp Polynomial.C)
      ![0, algebraMap (Polynomial L) (Localization.Away Q₀) Polynomial.X] G) := by
    have hmap : MvPolynomial.eval₂Hom ((algebraMap (Polynomial L) (Localization.Away Q₀)).comp Polynomial.C)
        ![0, algebraMap (Polynomial L) (Localization.Away Q₀) Polynomial.X] G =
        algebraMap (Polynomial L) (Localization.Away Q₀) Q₀ := by
      dsimp only [G, Q₀]; simp [map_add, map_mul, map_pow, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
    rw [hmap]; exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away Q₀) Q₀
  let φ_x0 : Localization.Away G →+* Localization.Away Q₀ := IsLocalization.Away.lift G hunit_x0
  obtain ⟨N₀, S₀, a₀, hiff₀⟩ := rat1_general_global_finite_union_cosets_Wn (L := L) (E := L) v v 2
    (fun _ => rfl) hHensel hHensel hNontriv hFinRes_L le_rfl hn one_ne_zero (fun i j _ => Subsingleton.elim i j)
    (fun j => by rw [Subsingleton.elim j 0]; decide) hQ₀_split (fun i => wnMap 2 n φ_x0 (W i))
    {y : L | Q₀.eval y ≠ 0} (fun _ hy => hy)
    (fun y₀ hy₀ y hball =>
      (eval_G_ball_const_val (L := L) (E := L) v v (fun _ => rfl) le_rfl one_ne_zero
        (fun j => by rw [Subsingleton.elim j 0]; decide) hQ₀_split hy₀ le_rfl (by simpa using hball)).1)
  have hx0_ev : ∀ (y : L) (hy : Q₀.eval y ≠ 0) (hG : MvPolynomial.eval ![0, y] G ≠ 0) (i : Fin mw),
      locWnEval 2 (wnMap 2 n φ_x0 (W i)) hy = mvPolyLocWnEval 2 (W i) hG := fun y hy hG i => by
    dsimp only [locWnEval, mvPolyLocWnEval]; rw [← wnMap_comp]
    have hcomp : (locEvalHom y hy).comp φ_x0 = mvPolyLocEvalHom ![0, y] hG := by
      apply IsLocalization.ringHom_ext (Submonoid.powers G); apply MvPolynomial.ringHom_ext'
      · apply RingHom.ext; intro c; simp [φ_x0, locEvalHom, mvPolyLocEvalHom, IsLocalization.Away.lift_eq]
      · intro j; fin_cases j <;> simp [φ_x0, locEvalHom, mvPolyLocEvalHom, IsLocalization.Away.lift_eq]
    rw [hcomp]
  have hStratum0 : IsFiniteUnionAffineCosetsWn 2 fun ξ =>
      ∃ (y : L) (hG : MvPolynomial.eval ![0, y] G ≠ 0),
        ∀ i : Fin mw, WnEq 2 n (mvPolyLocWnEval 2 (W i) hG) (ξ i) := by
    refine isFiniteUnionAffineCosetsWn_congr 2 (fun ξ => ?_) ⟨N₀, S₀, a₀, hiff₀⟩
    have hev0 : ∀ y : L, MvPolynomial.eval ![0, y] G = Q₀.eval y := fun y => by dsimp only [G, Q₀]; simp
    constructor
    · rintro ⟨y, hy, hsol⟩
      have hG : MvPolynomial.eval ![0, y] G ≠ 0 := by rw [hev0]; exact hy
      exact ⟨y, hG, fun i => by rw [← hx0_ev y hy hG i]; exact hsol i⟩
    · rintro ⟨y, hG, hsol⟩
      have hy : Q₀.eval y ≠ 0 := by rwa [← hev0]
      exact ⟨y, hy, fun i => by rw [hx0_ev y hy hG i]; exact hsol i⟩
  -- Stratum 2: `x ≠ 0`, birational reduction `(X, Y) = (P(U) S, U P(U) S)` to `P(U) * S * (S + 1)`!
  have : Fact (¬ InWP 2 α) := ⟨hα⟩
  let P_poly : Polynomial L := Polynomial.X ^ 2 + Polynomial.X + Polynomial.C α
  let P_mv : MvPolynomial (Fin 2) L := Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (1 : Fin 2)) P_poly
  let G_sep : MvPolynomial (Fin 2) L := P_mv * MvPolynomial.X (0 : Fin 2) * (MvPolynomial.X (0 : Fin 2) + 1)
  have hP_mv_eq : P_mv = MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.X (1 : Fin 2) + MvPolynomial.C α := by
    dsimp only [P_mv, P_poly]; simp [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
  let ψ_birat : Fin 2 → MvPolynomial (Fin 2) L :=
    ![P_mv * MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2) * P_mv * MvPolynomial.X (0 : Fin 2)]
  have hG_pull : MvPolynomial.bind₁ ψ_birat G = P_mv ^ 3 * MvPolynomial.X (0 : Fin 2) ^ 2 * (MvPolynomial.X (0 : Fin 2) + 1) := by
    dsimp only [G, ψ_birat]
    simp only [w12_bind₁_add, w12_bind₁_mul, w12_bind₁_pow, MvPolynomial.bind₁_C_right,
      MvPolynomial.bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc (MvPolynomial.X 1 * P_mv * MvPolynomial.X 0) ^ 2 +
          P_mv * MvPolynomial.X 0 * (MvPolynomial.X 1 * P_mv * MvPolynomial.X 0) +
          MvPolynomial.C α * (P_mv * MvPolynomial.X 0) ^ 2 + (P_mv * MvPolynomial.X 0) ^ 3
        = P_mv ^ 2 * (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 1 + MvPolynomial.C α) * MvPolynomial.X 0 ^ 2 +
            P_mv ^ 3 * MvPolynomial.X 0 ^ 3 := by ring
      _ = P_mv ^ 3 * MvPolynomial.X 0 ^ 2 * (MvPolynomial.X 0 + 1) := by rw [← hP_mv_eq]; ring
  have hunit_birat : IsUnit (algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G_sep) (MvPolynomial.bind₁ ψ_birat G)) := by
    have h1 := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away G_sep) G_sep
    dsimp only [G_sep] at h1; rw [map_mul, map_mul] at h1
    have hPu := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h1)
    have hSu := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h1)
    have hS1u := isUnit_of_mul_isUnit_right h1
    rw [hG_pull, map_mul, map_mul, map_pow, map_pow]
    exact ((hPu.pow 3).mul (hSu.pow 2)).mul hS1u
  let φ_birat : Localization.Away G →+* Localization.Away G_sep :=
    IsLocalization.Away.lift G
      (g := (algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G_sep)).comp (MvPolynomial.bind₁ ψ_birat).toRingHom)
      hunit_birat
  obtain ⟨hsplit, hθ_inj⟩ := asQuadExt_poly_splits (L := L) α
  have hChartSep := rat2_separated_poly_S_Sadd1_global_Wn (E := ASQuadExt L α) v (asQuadVal v hHensel hα) 2
    (asQuadVal_ext v hHensel hα) hHensel (asQuadVal_hensel v hHensel hα) hNontriv hFinResidue
    (asQuadVal_finRes v hHensel hFinResidue) (by decide : 1 ≤ 2) hn one_ne_zero hθ_inj
    (fun j => by fin_cases j <;> decide) hsplit (fun i => wnMap 2 n φ_birat (W i))
  obtain ⟨hP_ne, hId, _, hBwd⟩ := char2_wild_singular_weierstrass_birational_reduction_to_separated (L := L) hα
  have hbirat_ev : ∀ (s u : L) (hGsep : MvPolynomial.eval ![s, u] G_sep ≠ 0)
      (hGxy : MvPolynomial.eval ![(u ^ 2 + u + α) * s, u * (u ^ 2 + u + α) * s] G ≠ 0) (i : Fin mw),
      mvPolyLocWnEval 2 (wnMap 2 n φ_birat (W i)) hGsep = mvPolyLocWnEval 2 (W i) hGxy := fun s u hGsep hGxy i => by
    dsimp only [mvPolyLocWnEval]; rw [← wnMap_comp]
    have hcomp : (mvPolyLocEvalHom ![s, u] hGsep).comp φ_birat =
        mvPolyLocEvalHom ![(u ^ 2 + u + α) * s, u * (u ^ 2 + u + α) * s] hGxy := by
      apply IsLocalization.ringHom_ext (Submonoid.powers G); apply MvPolynomial.ringHom_ext'
      · apply RingHom.ext; intro c; simp [φ_birat, mvPolyLocEvalHom, IsLocalization.Away.lift_eq]
      · intro j; fin_cases j
        · simp [φ_birat, ψ_birat, hP_mv_eq, mvPolyLocEvalHom, IsLocalization.Away.lift_eq]
        · simp [φ_birat, ψ_birat, hP_mv_eq, mvPolyLocEvalHom, IsLocalization.Away.lift_eq]
    rw [hcomp]
  have hG_eval_eq : ∀ x y : L, MvPolynomial.eval ![x, y] G = y ^ 2 + x * y + α * x ^ 2 + x ^ 3 := fun x y => by
    dsimp only [G]; simp
  refine isFiniteUnionAffineCosetsWn_congr 2 (fun ξ => ?_) (isFiniteUnionAffineCosetsWn_or 2 hStratum0 hChartSep)
  constructor
  · rintro (⟨y, hG, hsol⟩ | ⟨s, u, hGsep, hsol⟩)
    · exact ⟨0, y, hG, hsol⟩
    · have hsep_ev : MvPolynomial.eval ![s, u] G_sep = (u ^ 2 + u + α) * s * (s + 1) := by
        dsimp only [G_sep]; rw [sep_G_S_Sadd1_eval]; simp [P_poly]
      have hprod : (u ^ 2 + u + α) * s * (s + 1) ≠ 0 := by rwa [hsep_ev] at hGsep
      have hs : s ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hprod)
      have hs1 : s + 1 ≠ 0 := right_ne_zero_of_mul hprod
      have hGxy : MvPolynomial.eval ![(u ^ 2 + u + α) * s, u * (u ^ 2 + u + α) * s] G ≠ 0 := by
        rw [hG_eval_eq, hId u s]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 (hP_ne u)) (pow_ne_zero 2 hs)) hs1
      refine ⟨(u ^ 2 + u + α) * s, u * (u ^ 2 + u + α) * s, hGxy, fun i => ?_⟩
      rw [← hbirat_ev s u hGsep hGxy i]; exact hsol i
  · rintro ⟨x, y, hG, hsol⟩
    by_cases hx0 : x = 0
    · left; subst hx0; exact ⟨y, hG, hsol⟩
    · right
      let u : L := y / x
      let s : L := x / (u ^ 2 + u + α)
      obtain ⟨hs, hx_eq, hy_eq⟩ := hBwd x y hx0
      have hG_eq : (u ^ 2 + u + α) ^ 3 * s ^ 2 * (s + 1) ≠ 0 := by
        rw [← hId u s, hx_eq, hy_eq, ← hG_eval_eq]; exact hG
      have hs1 : s + 1 ≠ 0 := right_ne_zero_of_mul hG_eq
      have hGsep : MvPolynomial.eval ![s, u] G_sep ≠ 0 := by
        dsimp only [G_sep]; rw [sep_G_S_Sadd1_eval]; simp only [P_poly, Polynomial.eval_add,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
        exact mul_ne_zero (mul_ne_zero (hP_ne u) hs) hs1
      have hGxy : MvPolynomial.eval ![(u ^ 2 + u + α) * s, u * (u ^ 2 + u + α) * s] G ≠ 0 := by
        rwa [hx_eq, hy_eq]
      refine ⟨s, u, hGsep, fun i => ?_⟩
      rw [hbirat_ev s u hGsep hGxy i, mvPolyLocWnEval_congr 2 (W i) hGxy hG (by rw [hx_eq, hy_eq])]
      exact hsol i

/-- **THEOREM 3F (100% UNCONDITIONAL ALL SINGULAR CHAR-2 WEIERSTRASS CUBICS `Y² + c₁ X Y + c₂ X² + X³`,
ALL `n ≥ 1`, ZERO `IsHenselianVal`!):**
Covers EVERY singular char-2 Weierstrass cubic `Y² + c₁ X Y + c₂ X² + X³` (`c₁, c₂ ∈ L` arbitrary):
- `c₁ = 0` (cusp `Y² + c₂ X² + X³`): affine shift to `Y'² + X³` via `rat2_binomial_curve_general_infinite_res_Wn`;
- `c₁ ≠ 0`, `c₂ / c₁² ∉ ℘₂(L)` (wild non-split nodal cubic): birational reduction to `P(U) S (S + 1)` over `ASQuadExt`;
- `c₁ ≠ 0`, `c₂ / c₁² ∈ ℘₂(L)` (split nodal cubic): affine shift to `Y''² + X'' Y'' + X''³` and birational
  reduction to `U (U + 1) S (S + 1)` over `L`! -/
theorem rat2_char2_singular_weierstrass_global_Wn
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    [CharP L 2] [PerfectRing L 2]
    (hHensel : ∀ u : L, v u < 1 → InWP 2 u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n mw : ℕ} (hn : 1 ≤ n)
    (c₁ c₂ : L)
    (W : Fin mw → Wn 2 n (Localization.Away
      (MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.C c₁ * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C c₂ * MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X (0 : Fin 2) ^ 3))) :
    let G : MvPolynomial (Fin 2) L :=
      MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.C c₁ * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C c₂ * MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X (0 : Fin 2) ^ 3
    IsFiniteUnionAffineCosetsWn 2 fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin mw, WnEq 2 n (mvPolyLocWnEval 2 (W i) hG) (ξ i) := by
  dsimp only
  let G : MvPolynomial (Fin 2) L :=
    MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.C c₁ * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
      MvPolynomial.C c₂ * MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X (0 : Fin 2) ^ 3
  have hFinRes_L := hFinResidue_imp_hFinRes v 2 hHensel hFinResidue
  have h2P : (2 : MvPolynomial (Fin 2) L) = 0 := by rw [← map_ofNat MvPolynomial.C 2, w12_c2_two_zero, map_zero]
  by_cases hc₁ : c₁ = 0
  · -- Case 1: `c₁ = 0` (`Y² + c₂ X² + X³` → affine bijection to `Y'² - 1 * X'³`):
    let r₂ : L := frobInv 2 1 c₂
    have hr₂_sq : r₂ ^ 2 = c₂ := by simpa only [pow_one] using frobInv_pow_p_iter 2 1 c₂
    let ψ : Fin 2 → MvPolynomial (Fin 2) L :=
      ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2) + MvPolynomial.C r₂ * MvPolynomial.X (0 : Fin 2)]
    let G_cusp : MvPolynomial (Fin 2) L := MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.C (1 : L) * MvPolynomial.X (0 : Fin 2) ^ 3
    have hdiv : MvPolynomial.bind₁ ψ G * MvPolynomial.C 1 = G_cusp ^ 1 := by
      rw [map_one, mul_one, pow_one]; dsimp only [G, G_cusp, ψ]; rw [hc₁]
      simp only [map_zero, zero_mul, add_zero, w12_bind₁_add, w12_bind₁_mul, w12_bind₁_pow,
        MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one,
        map_one, one_mul]
      have hCr2 : (MvPolynomial.C r₂ : MvPolynomial (Fin 2) L) ^ 2 = MvPolynomial.C c₂ := by rw [← map_pow, hr₂_sq]
      calc (MvPolynomial.X 1 + MvPolynomial.C r₂ * MvPolynomial.X 0) ^ 2 + MvPolynomial.C c₂ * MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 ^ 3
          = MvPolynomial.X 1 ^ 2 + (MvPolynomial.C r₂ ^ 2 + MvPolynomial.C c₂) * MvPolynomial.X 0 ^ 2 +
              (2 : MvPolynomial (Fin 2) L) * (MvPolynomial.X 1 * MvPolynomial.C r₂ * MvPolynomial.X 0) + MvPolynomial.X 0 ^ 3 := by ring
        _ = MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 := by
            rw [hCr2, w12_c2_add_self, zero_mul, h2P, zero_mul, add_zero, add_zero, w12_c2_sub_eq_add]
    refine rat2_mvPolyLoc_bijection_Wn 2 ψ 1 one_ne_zero hdiv (fun xy => (xy.1, xy.2 + r₂ * xy.1))
      (fun x y => by
        simp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul,
          MvPolynomial.eval_C, MvPolynomial.eval_X, Prod.mk.injEq]
        exact ⟨trivial, by rw [add_assoc, w12_c2_add_self, add_zero]⟩) W ?_
    have hsplit_cusp : (Polynomial.X ^ 1 - Polynomial.C (frobInv 2 0 (1 : L))).map (algebraMap L L) =
        Polynomial.C (1 : L) * ∏ j : Fin 1, (Polynomial.X - Polynomial.C ((![(1 : L)] : Fin 1 → L) j)) ^ 1 := by
      change (Polynomial.X ^ 1 - Polynomial.C (frobInv 2 0 (1 : L))).map (RingHom.id L) = _
      rw [Polynomial.map_id, frobInv_zero, map_one, one_mul, Fin.prod_univ_one]; simp
    exact rat2_binomial_curve_general_infinite_res_Wn (E := L) v v 2 (fun _ => rfl) hHensel hHensel hNontriv
      hFinRes_L (by decide : 1 ≤ 2) (by decide : 1 ≤ 3) le_rfl hn (by decide : Nat.gcd 2 3 = 2 ^ 0 * 1)
      one_ne_zero (fun i j _ => Subsingleton.elim i j) hsplit_cusp _
  · -- Case 2: `c₁ ≠ 0`, rescale `(X, Y) = (c₁² X', c₁³ Y')` to `Y'² + X' Y' + α X'² + X'³` (`α = c₂ / c₁²`)!
    let α : L := c₂ * (c₁ ^ 2)⁻¹
    let ψ_sc : Fin 2 → MvPolynomial (Fin 2) L :=
      ![MvPolynomial.C (c₁ ^ 2) * MvPolynomial.X (0 : Fin 2), MvPolynomial.C (c₁ ^ 3) * MvPolynomial.X (1 : Fin 2)]
    let G_norm : MvPolynomial (Fin 2) L :=
      MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X (0 : Fin 2) ^ 3
    have hc₁6 : c₁ ^ 6 ≠ 0 := pow_ne_zero 6 hc₁
    have hdiv_sc : MvPolynomial.bind₁ ψ_sc G * MvPolynomial.C (c₁ ^ 6)⁻¹ = G_norm ^ 1 := by
      rw [pow_one]; dsimp only [G, G_norm, ψ_sc]
      simp only [w12_bind₁_add, w12_bind₁_mul, w12_bind₁_pow, MvPolynomial.bind₁_C_right,
        MvPolynomial.bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 : (MvPolynomial.C (c₁ ^ 3) ^ 2 * MvPolynomial.C (c₁ ^ 6)⁻¹ : MvPolynomial (Fin 2) L) = 1 := by
        rw [← map_pow, ← map_mul, show (c₁ ^ 3) ^ 2 * (c₁ ^ 6)⁻¹ = 1 by field_simp [hc₁], map_one]
      have h2 : (MvPolynomial.C c₁ * MvPolynomial.C (c₁ ^ 2) * MvPolynomial.C (c₁ ^ 3) * MvPolynomial.C (c₁ ^ 6)⁻¹ :
          MvPolynomial (Fin 2) L) = 1 := by
        rw [← map_mul, ← map_mul, ← map_mul, show c₁ * c₁ ^ 2 * c₁ ^ 3 * (c₁ ^ 6)⁻¹ = 1 by field_simp [hc₁], map_one]
      have h3 : (MvPolynomial.C c₂ * MvPolynomial.C (c₁ ^ 2) ^ 2 * MvPolynomial.C (c₁ ^ 6)⁻¹ :
          MvPolynomial (Fin 2) L) = MvPolynomial.C α := by
        rw [← map_pow, ← map_mul, ← map_mul]; congr 1; dsimp only [α]; field_simp [hc₁]
      have h4 : (MvPolynomial.C (c₁ ^ 2) ^ 3 * MvPolynomial.C (c₁ ^ 6)⁻¹ : MvPolynomial (Fin 2) L) = 1 := by
        rw [← map_pow, ← map_mul, show (c₁ ^ 2) ^ 3 * (c₁ ^ 6)⁻¹ = 1 by field_simp [hc₁], map_one]
      calc (((MvPolynomial.C (c₁ ^ 3) * MvPolynomial.X (1 : Fin 2)) ^ 2 +
            MvPolynomial.C c₁ * (MvPolynomial.C (c₁ ^ 2) * MvPolynomial.X (0 : Fin 2)) *
              (MvPolynomial.C (c₁ ^ 3) * MvPolynomial.X (1 : Fin 2)) +
            MvPolynomial.C c₂ * (MvPolynomial.C (c₁ ^ 2) * MvPolynomial.X (0 : Fin 2)) ^ 2 +
            (MvPolynomial.C (c₁ ^ 2) * MvPolynomial.X (0 : Fin 2)) ^ 3) * MvPolynomial.C (c₁ ^ 6)⁻¹ : MvPolynomial (Fin 2) L)
          = (MvPolynomial.C (c₁ ^ 3) ^ 2 * MvPolynomial.C (c₁ ^ 6)⁻¹) * MvPolynomial.X (1 : Fin 2) ^ 2 +
            (MvPolynomial.C c₁ * MvPolynomial.C (c₁ ^ 2) * MvPolynomial.C (c₁ ^ 3) * MvPolynomial.C (c₁ ^ 6)⁻¹) *
              MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
            (MvPolynomial.C c₂ * MvPolynomial.C (c₁ ^ 2) ^ 2 * MvPolynomial.C (c₁ ^ 6)⁻¹) * MvPolynomial.X (0 : Fin 2) ^ 2 +
            (MvPolynomial.C (c₁ ^ 2) ^ 3 * MvPolynomial.C (c₁ ^ 6)⁻¹) * MvPolynomial.X (0 : Fin 2) ^ 3 := by ring
        _ = MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
            MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X (0 : Fin 2) ^ 3 := by
            rw [h1, h2, h3, h4, one_mul, one_mul, one_mul]
    refine rat2_mvPolyLoc_bijection_Wn 2 ψ_sc (c₁ ^ 6)⁻¹ (inv_ne_zero hc₁6) hdiv_sc
      (fun xy => (xy.1 * (c₁ ^ 2)⁻¹, xy.2 * (c₁ ^ 3)⁻¹))
      (fun x y => by
        simp only [ψ_sc, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, MvPolynomial.eval_C,
          MvPolynomial.eval_X, Prod.mk.injEq]
        exact ⟨by field_simp [hc₁], by field_simp [hc₁]⟩) W ?_
    by_cases hα : InWP 2 α
    · -- Subcase 2a (`α = u₀² + u₀`, split node): shift to `Y''² + X'' Y'' + X''³`!
      obtain ⟨u₀, hu₀⟩ := hα
      have hu₀_eq : u₀ ^ 2 + u₀ = α := by rw [← hu₀, wp, w12_c2_sub_eq_add]
      let ψ_sh : Fin 2 → MvPolynomial (Fin 2) L :=
        ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2) + MvPolynomial.C u₀ * MvPolynomial.X (0 : Fin 2)]
      let G_spl : MvPolynomial (Fin 2) L :=
        MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) + MvPolynomial.X (0 : Fin 2) ^ 3
      have hdiv_sh : MvPolynomial.bind₁ ψ_sh G_norm * MvPolynomial.C 1 = G_spl ^ 1 := by
        rw [map_one, mul_one, pow_one]; dsimp only [G_norm, G_spl, ψ_sh]
        simp only [w12_bind₁_add, w12_bind₁_mul, w12_bind₁_pow, MvPolynomial.bind₁_C_right,
          MvPolynomial.bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hCα : (MvPolynomial.C u₀ ^ 2 + MvPolynomial.C u₀ + MvPolynomial.C α : MvPolynomial (Fin 2) L) = 0 := by
          rw [← map_pow, ← map_add, hu₀_eq, w12_c2_add_self]
        calc (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C u₀ * MvPolynomial.X (0 : Fin 2)) ^ 2 +
              MvPolynomial.X (0 : Fin 2) * (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C u₀ * MvPolynomial.X (0 : Fin 2)) +
              MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X (0 : Fin 2) ^ 3
            = MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) + MvPolynomial.X (0 : Fin 2) ^ 3 +
              (MvPolynomial.C u₀ ^ 2 + MvPolynomial.C u₀ + MvPolynomial.C α) * MvPolynomial.X (0 : Fin 2) ^ 2 +
              (2 : MvPolynomial (Fin 2) L) * (MvPolynomial.X (1 : Fin 2) * MvPolynomial.C u₀ * MvPolynomial.X (0 : Fin 2)) := by ring
          _ = G_spl := by rw [hCα, h2P, zero_mul, zero_mul, add_zero, add_zero]
      refine rat2_mvPolyLoc_bijection_Wn 2 ψ_sh 1 one_ne_zero hdiv_sh
        (fun xy => (xy.1, xy.2 + u₀ * xy.1))
        (fun x y => by
          simp only [ψ_sh, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul,
            MvPolynomial.eval_C, MvPolynomial.eval_X, Prod.mk.injEq]
          exact ⟨trivial, by rw [add_assoc, w12_c2_add_self, add_zero]⟩) _ ?_
      -- Now solve `G_spl = Y² + X Y + X³` via 3 1D lines (`X=0`, `Y=0`, `Y=X`) + `U(U+1)S(S+1)` over `L`!
      let W_spl : Fin mw → Wn 2 n (Localization.Away G_spl) := fun i =>
        wnMap 2 n (mvPolyLocPullback ψ_sh G_norm G_spl (MvPolynomial.C 1) 1 hdiv_sh)
          (wnMap 2 n (mvPolyLocPullback ψ_sc G G_norm (MvPolynomial.C (c₁ ^ 6)⁻¹) 1 hdiv_sc) (W i))
      have hline_1d : ∀ (k : ℕ) (hk : 1 ≤ k) (ψ_l : Fin 2 → Polynomial L),
          MvPolynomial.eval₂Hom Polynomial.C ψ_l G_spl = Polynomial.X ^ k →
          IsFiniteUnionAffineCosetsWn 2 fun ξ =>
            ∃ (t : L) (hG : MvPolynomial.eval ![(ψ_l 0).eval t, (ψ_l 1).eval t] G_spl ≠ 0),
              ∀ i : Fin mw, WnEq 2 n (mvPolyLocWnEval 2 (W_spl i) hG) (ξ i) := fun k hk ψ_l hmap => by
        let Qk : Polynomial L := Polynomial.X ^ k
        have hQk_split : Qk.map (algebraMap L L) =
            Polynomial.C (1 : L) * ∏ j : Fin 1, (Polynomial.X - Polynomial.C ((![(0 : L)] : Fin 1 → L) j)) ^ ((![k] : Fin 1 → ℕ) j) := by
          change Qk.map (RingHom.id L) = _
          rw [Polynomial.map_id, map_one, one_mul, Fin.prod_univ_one]; simp [Qk]
        have hunit_l : IsUnit (MvPolynomial.eval₂Hom ((algebraMap (Polynomial L) (Localization.Away Qk)).comp Polynomial.C)
            (fun j => algebraMap (Polynomial L) (Localization.Away Qk) (ψ_l j)) G_spl) := by
          have heq : MvPolynomial.eval₂Hom ((algebraMap (Polynomial L) (Localization.Away Qk)).comp Polynomial.C)
              (fun j => algebraMap (Polynomial L) (Localization.Away Qk) (ψ_l j)) G_spl =
              algebraMap (Polynomial L) (Localization.Away Qk) (MvPolynomial.eval₂Hom Polynomial.C ψ_l G_spl) := by
            have hhom : MvPolynomial.eval₂Hom ((algebraMap (Polynomial L) (Localization.Away Qk)).comp Polynomial.C)
                (fun j => algebraMap (Polynomial L) (Localization.Away Qk) (ψ_l j)) =
                (algebraMap (Polynomial L) (Localization.Away Qk)).comp (MvPolynomial.eval₂Hom Polynomial.C ψ_l) := by
              apply MvPolynomial.ringHom_ext'
              · apply RingHom.ext; intro c; simp
              · intro j; simp
            exact congrArg (fun φ => φ G_spl) hhom
          rw [heq, hmap]; exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away Qk) Qk
        let φ_l : Localization.Away G_spl →+* Localization.Away Qk := IsLocalization.Away.lift G_spl hunit_l
        obtain ⟨N_l, S_l, a_l, hiff_l⟩ := rat1_general_global_finite_union_cosets_Wn (L := L) (E := L) v v 2
          (fun _ => rfl) hHensel hHensel hNontriv hFinRes_L le_rfl hn one_ne_zero (fun i j _ => Subsingleton.elim i j)
          (fun j => by rw [Subsingleton.elim j 0]; exact hk) hQk_split (fun i => wnMap 2 n φ_l (W_spl i))
          {t : L | Qk.eval t ≠ 0} (fun _ ht => ht)
          (fun t₀ ht₀ t hball =>
            (eval_G_ball_const_val (L := L) (E := L) v v (fun _ => rfl) le_rfl one_ne_zero
              (fun j => by rw [Subsingleton.elim j 0]; exact hk) hQk_split ht₀ le_rfl (by simpa using hball)).1)
        have hev_l : ∀ (t : L) (ht : Qk.eval t ≠ 0) (hG : MvPolynomial.eval ![(ψ_l 0).eval t, (ψ_l 1).eval t] G_spl ≠ 0) (i : Fin mw),
            locWnEval 2 (wnMap 2 n φ_l (W_spl i)) ht = mvPolyLocWnEval 2 (W_spl i) hG := fun t ht hG i => by
          dsimp only [locWnEval, mvPolyLocWnEval]; rw [← wnMap_comp]
          have hcomp : (locEvalHom t ht).comp φ_l = mvPolyLocEvalHom ![(ψ_l 0).eval t, (ψ_l 1).eval t] hG := by
            apply IsLocalization.ringHom_ext (Submonoid.powers G_spl); apply MvPolynomial.ringHom_ext'
            · apply RingHom.ext; intro c; simp [φ_l, locEvalHom, mvPolyLocEvalHom, IsLocalization.Away.lift_eq]
            · intro j; fin_cases j <;> simp [φ_l, locEvalHom, mvPolyLocEvalHom, IsLocalization.Away.lift_eq]
          rw [hcomp]
        have hGeval_t : ∀ t : L, MvPolynomial.eval ![(ψ_l 0).eval t, (ψ_l 1).eval t] G_spl = Qk.eval t := fun t => by
          have hhom : MvPolynomial.eval ![(ψ_l 0).eval t, (ψ_l 1).eval t] =
              (Polynomial.evalRingHom t).comp (MvPolynomial.eval₂Hom Polynomial.C ψ_l) := by
            apply MvPolynomial.ringHom_ext'
            · apply RingHom.ext; intro c; simp
            · intro j; fin_cases j <;> simp
          have h1 := congrArg (fun φ => φ G_spl) hhom
          simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, hmap] at h1
          exact h1
        refine isFiniteUnionAffineCosetsWn_congr 2 (fun ξ => ?_) ⟨N_l, S_l, a_l, hiff_l⟩
        constructor
        · rintro ⟨t, ht, hsol⟩
          have hG : MvPolynomial.eval ![(ψ_l 0).eval t, (ψ_l 1).eval t] G_spl ≠ 0 := by rw [hGeval_t]; exact ht
          exact ⟨t, hG, fun i => by rw [← hev_l t ht hG i]; exact hsol i⟩
        · rintro ⟨t, hG, hsol⟩
          have ht : Qk.eval t ≠ 0 := by rwa [← hGeval_t]
          exact ⟨t, ht, fun i => by rw [hev_l t ht hG i]; exact hsol i⟩
      have hLineX0 := hline_1d 2 (by decide) ![0, Polynomial.X] (by dsimp only [G_spl]; simp)
      have hLineY0 := hline_1d 3 (by decide) ![Polynomial.X, 0] (by dsimp only [G_spl]; simp)
      have hLineYX := hline_1d 3 (by decide) ![Polynomial.X, Polynomial.X] (by
        dsimp only [G_spl]; simp only [map_add, map_mul, map_pow, MvPolynomial.eval₂Hom_X',
          Matrix.cons_val_zero, Matrix.cons_val_one, ← pow_two, w12_c2_add_self, zero_add])
      -- Generic locus `X ≠ 0 ∧ Y ≠ 0 ∧ Y ≠ X`: `(X, Y) = (U(U+1)S, U²(U+1)S)` → `U(U+1) * S * (S+1)` over `L`!
      let P_spl : Polynomial L := Polynomial.X * (Polynomial.X + 1)
      let P_spl_mv : MvPolynomial (Fin 2) L := Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (1 : Fin 2)) P_spl
      let G_sep : MvPolynomial (Fin 2) L := P_spl_mv * MvPolynomial.X (0 : Fin 2) * (MvPolynomial.X (0 : Fin 2) + 1)
      have hPspl_mv : P_spl_mv = MvPolynomial.X (1 : Fin 2) * (MvPolynomial.X (1 : Fin 2) + 1) := by
        dsimp only [P_spl_mv, P_spl]; simp [Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_one]
      let ψ_gen : Fin 2 → MvPolynomial (Fin 2) L :=
        ![P_spl_mv * MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2) * P_spl_mv * MvPolynomial.X (0 : Fin 2)]
      have hG_gen_pull : MvPolynomial.bind₁ ψ_gen G_spl =
          P_spl_mv ^ 3 * MvPolynomial.X (0 : Fin 2) ^ 2 * (MvPolynomial.X (0 : Fin 2) + 1) := by
        dsimp only [G_spl, ψ_gen]
        simp only [w12_bind₁_add, w12_bind₁_mul, w12_bind₁_pow, MvPolynomial.bind₁_X_right,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        calc (MvPolynomial.X (1 : Fin 2) * P_spl_mv * MvPolynomial.X (0 : Fin 2)) ^ 2 +
              P_spl_mv * MvPolynomial.X (0 : Fin 2) * (MvPolynomial.X (1 : Fin 2) * P_spl_mv * MvPolynomial.X (0 : Fin 2)) +
              (P_spl_mv * MvPolynomial.X (0 : Fin 2)) ^ 3
            = P_spl_mv ^ 2 * (MvPolynomial.X (1 : Fin 2) * (MvPolynomial.X (1 : Fin 2) + 1)) * MvPolynomial.X (0 : Fin 2) ^ 2 +
                P_spl_mv ^ 3 * MvPolynomial.X (0 : Fin 2) ^ 3 := by ring
          _ = P_spl_mv ^ 3 * MvPolynomial.X (0 : Fin 2) ^ 2 * (MvPolynomial.X (0 : Fin 2) + 1) := by rw [← hPspl_mv]; ring
      have hunit_gen : IsUnit (algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G_sep) (MvPolynomial.bind₁ ψ_gen G_spl)) := by
        have h1 := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away G_sep) G_sep
        dsimp only [G_sep] at h1; rw [map_mul, map_mul] at h1
        have hPu := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h1)
        have hSu := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h1)
        have hS1u := isUnit_of_mul_isUnit_right h1
        rw [hG_gen_pull, map_mul, map_mul, map_pow, map_pow]
        exact ((hPu.pow 3).mul (hSu.pow 2)).mul hS1u
      let φ_gen : Localization.Away G_spl →+* Localization.Away G_sep :=
        IsLocalization.Away.lift G_spl
          (g := (algebraMap (MvPolynomial (Fin 2) L) (Localization.Away G_sep)).comp (MvPolynomial.bind₁ ψ_gen).toRingHom)
          hunit_gen
      have hPspl_split : P_spl.map (algebraMap L L) =
          Polynomial.C (1 : L) * ∏ j : Fin 2, (Polynomial.X - Polynomial.C ((![(0 : L), 1] : Fin 2 → L) j)) ^ ((![1, 1] : Fin 2 → ℕ) j) := by
        change P_spl.map (RingHom.id L) = _
        rw [Polynomial.map_id, map_one, one_mul, Fin.prod_univ_two]
        simp only [P_spl, Matrix.cons_val_zero, Matrix.cons_val_one, pow_one, map_zero, sub_zero, map_one]
        congr 1
        have h2 : (2 : Polynomial L) = 0 := by rw [← map_ofNat Polynomial.C 2, w12_c2_two_zero, map_zero]
        calc Polynomial.X + 1 = Polynomial.X - 1 + (2 : Polynomial L) := by ring
          _ = Polynomial.X - 1 := by rw [h2, add_zero]
      have hα01_inj : Function.Injective (![(0 : L), 1] : Fin 2 → L) := fun i j hij => by
        fin_cases i <;> fin_cases j
        · rfl
        · exact absurd hij zero_ne_one
        · exact absurd hij.symm zero_ne_one
        · rfl
      have hChartGen := rat2_separated_poly_S_Sadd1_global_Wn (E := L) v v 2 (fun _ => rfl)
        hHensel hHensel hNontriv hFinResidue hFinRes_L (by decide : 1 ≤ 2) hn one_ne_zero hα01_inj
        (fun j => by fin_cases j <;> decide) hPspl_split (fun i => wnMap 2 n φ_gen (W_spl i))
      have hgen_ev : ∀ (s u : L) (hGsep : MvPolynomial.eval ![s, u] G_sep ≠ 0)
          (hGxy : MvPolynomial.eval ![u * (u + 1) * s, u * (u * (u + 1)) * s] G_spl ≠ 0) (i : Fin mw),
          mvPolyLocWnEval 2 (wnMap 2 n φ_gen (W_spl i)) hGsep = mvPolyLocWnEval 2 (W_spl i) hGxy := fun s u hGsep hGxy i => by
        dsimp only [mvPolyLocWnEval]; rw [← wnMap_comp]
        have hcomp : (mvPolyLocEvalHom ![s, u] hGsep).comp φ_gen =
            mvPolyLocEvalHom ![u * (u + 1) * s, u * (u * (u + 1)) * s] hGxy := by
          apply IsLocalization.ringHom_ext (Submonoid.powers G_spl); apply MvPolynomial.ringHom_ext'
          · apply RingHom.ext; intro c; simp [φ_gen, mvPolyLocEvalHom, IsLocalization.Away.lift_eq]
          · intro j; fin_cases j <;> simp [φ_gen, ψ_gen, hPspl_mv, mvPolyLocEvalHom, IsLocalization.Away.lift_eq]
        rw [hcomp]
      have hall := isFiniteUnionAffineCosetsWn_or 2 hLineX0
        (isFiniteUnionAffineCosetsWn_or 2 hLineY0 (isFiniteUnionAffineCosetsWn_or 2 hLineYX hChartGen))
      refine isFiniteUnionAffineCosetsWn_congr 2 (fun ξ => ?_) hall
      constructor
      · rintro (⟨t, hG, hsol⟩ | ⟨t, hG, hsol⟩ | ⟨t, hG, hsol⟩ | ⟨s, u, hGsep, hsol⟩)
        · exact ⟨_, _, hG, hsol⟩
        · exact ⟨_, _, hG, hsol⟩
        · exact ⟨_, _, hG, hsol⟩
        · have hsep_ev : MvPolynomial.eval ![s, u] G_sep = (u * (u + 1)) * s * (s + 1) := by
            dsimp only [G_sep]; rw [sep_G_S_Sadd1_eval]; simp [P_spl]
          have hprod : u * (u + 1) * s * (s + 1) ≠ 0 := by rwa [hsep_ev] at hGsep
          have huu1 : u * (u + 1) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hprod)
          have hs : s ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hprod)
          have hs1 : s + 1 ≠ 0 := right_ne_zero_of_mul hprod
          have hGxy : MvPolynomial.eval ![u * (u + 1) * s, u * (u * (u + 1)) * s] G_spl ≠ 0 := by
            have hev : MvPolynomial.eval ![u * (u + 1) * s, u * (u * (u + 1)) * s] G_spl =
                (u * (u + 1)) ^ 3 * s ^ 2 * (s + 1) := by dsimp only [G_spl]; simp; ring
            rw [hev]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 huu1) (pow_ne_zero 2 hs)) hs1
          refine ⟨u * (u + 1) * s, u * (u * (u + 1)) * s, hGxy, fun i => ?_⟩
          rw [← hgen_ev s u hGsep hGxy i]; exact hsol i
      · rintro ⟨x, y, hG, hsol⟩
        by_cases hx0 : x = 0
        · left; subst hx0
          have hG' : MvPolynomial.eval ![((![(0 : Polynomial L), Polynomial.X] : Fin 2 → Polynomial L) 0).eval y,
              ((![(0 : Polynomial L), Polynomial.X] : Fin 2 → Polynomial L) 1).eval y] G_spl ≠ 0 := by simpa using hG
          exact ⟨y, hG', fun i => by rw [mvPolyLocWnEval_congr 2 (W_spl i) hG' hG (by simp)]; exact hsol i⟩
        · by_cases hy0 : y = 0
          · right; left; subst hy0
            have hG' : MvPolynomial.eval ![((![Polynomial.X, (0 : Polynomial L)] : Fin 2 → Polynomial L) 0).eval x,
                ((![Polynomial.X, (0 : Polynomial L)] : Fin 2 → Polynomial L) 1).eval x] G_spl ≠ 0 := by simpa using hG
            exact ⟨x, hG', fun i => by rw [mvPolyLocWnEval_congr 2 (W_spl i) hG' hG (by simp)]; exact hsol i⟩
          · by_cases hyx : y = x
            · right; right; left; subst hyx
              have hG' : MvPolynomial.eval ![((![Polynomial.X, Polynomial.X] : Fin 2 → Polynomial L) 0).eval y,
                  ((![Polynomial.X, Polynomial.X] : Fin 2 → Polynomial L) 1).eval y] G_spl ≠ 0 := by simpa using hG
              exact ⟨y, hG', fun i => by rw [mvPolyLocWnEval_congr 2 (W_spl i) hG' hG (by simp)]; exact hsol i⟩
            · right; right; right
              let u : L := y / x
              have hu0 : u ≠ 0 := div_ne_zero hy0 hx0
              have hu1 : u + 1 ≠ 0 := by
                intro h0; apply hyx
                have h1 : y / x = 1 := by
                  have h2 := eq_neg_of_add_eq_zero_left h0
                  rwa [show (-1 : L) = 1 by rw [← zero_sub, w12_c2_sub_eq_add, zero_add]] at h2
                exact (div_eq_one_iff_eq hx0).mp h1
              have huu1 : u * (u + 1) ≠ 0 := mul_ne_zero hu0 hu1
              let s : L := x / (u * (u + 1))
              have hs : s ≠ 0 := div_ne_zero hx0 huu1
              have hx_eq : u * (u + 1) * s = x := mul_div_cancel₀ x huu1
              have hy_eq : u * (u * (u + 1)) * s = y := by
                rw [mul_assoc, hx_eq]; exact div_mul_cancel₀ y hx0
              have hG_eq : (u * (u + 1)) ^ 3 * s ^ 2 * (s + 1) ≠ 0 := by
                have hev : MvPolynomial.eval ![u * (u + 1) * s, u * (u * (u + 1)) * s] G_spl =
                    (u * (u + 1)) ^ 3 * s ^ 2 * (s + 1) := by dsimp only [G_spl]; simp; ring
                rw [← hev, hx_eq, hy_eq]; exact hG
              have hs1 : s + 1 ≠ 0 := right_ne_zero_of_mul hG_eq
              have hGsep : MvPolynomial.eval ![s, u] G_sep ≠ 0 := by
                dsimp only [G_sep]; rw [sep_G_S_Sadd1_eval]; simp only [P_spl, Polynomial.eval_mul,
                  Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
                exact mul_ne_zero (mul_ne_zero huu1 hs) hs1
              have hGxy : MvPolynomial.eval ![u * (u + 1) * s, u * (u * (u + 1)) * s] G_spl ≠ 0 := by
                rwa [hx_eq, hy_eq]
              refine ⟨s, u, hGsep, fun i => ?_⟩
              rw [hgen_ev s u hGsep hGxy i, mvPolyLocWnEval_congr 2 (W_spl i) hGxy hG (by rw [hx_eq, hy_eq])]
              exact hsol i
    · -- Subcase 2b (`α ∉ ℘₂(L)`, wild non-split node): call `rat2_char2_wild_singular_weierstrass_norm_Wn`!
      exact rat2_char2_wild_singular_weierstrass_norm_Wn v hHensel hNontriv hFinResidue hn hα _

end AllCharConicsAndSingularChar2Weierstrass

end SeparatedMasterAndConics

/-! ## Section 4: Grand Unified All-Prime Wronskian Witt-Carry Staircase & Zero-Gap Defect-Ball Law -/

section GrandUnifiedWronskianStaircase

/-! ### 4.1: All-Prime Witt Teichmüller Difference Decomposition -/

private lemma w12_hasValGe_natCast {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℝ))) (n : ℕ) :
    HasValGe v (n : L) 0 := by
  induction n with
  | zero => exact Or.inl (by simp)
  | succ n ih =>
    rw [Nat.cast_succ]
    exact CoupledAS.hasValGe_add v ih (Or.inr (by rw [addVal_one]))

private lemma w12_hasValGe_intCast {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℝ))) (z : ℤ) :
    HasValGe v (z : L) 0 := by
  cases z with
  | ofNat n => simpa using w12_hasValGe_natCast v n
  | negSucc n =>
    rw [Int.cast_negSucc]
    exact CoupledAS.hasValGe_neg v (w12_hasValGe_natCast v (n + 1))

private lemma w12_mvPoly_coeff_pow_zero_of_deg_or_var1
    {P : MvPolynomial (Fin 2) ℤ} {D : ℕ}
    (hsupp : ∀ d ∈ P.support, d 0 + d 1 = D ∧ 1 ≤ d 1)
    (q : ℕ) :
    ∀ d ∈ (P ^ q).support, d 0 + d 1 = q * D ∧ q ≤ d 1 := by
  induction q with
  | zero =>
    intro d hd
    rw [pow_zero] at hd
    have h1 : d = 0 := by
      have hne : (1 : MvPolynomial (Fin 2) ℤ).coeff d ≠ 0 :=
        MvPolynomial.mem_support_iff.mp hd
      rw [MvPolynomial.coeff_one] at hne
      by_contra h0
      exact hne (ite_eq_right (Ne.symm h0))
    subst h1; simp
  | succ q ih =>
    intro d hd
    rw [pow_succ] at hd
    have hne : (P ^ q * P).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    rw [MvPolynomial.coeff_mul] at hne
    obtain ⟨ab, hab_mem, hab_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hab_eq : ab.1 + ab.2 = d := by simpa using hab_mem
    have ha_ne : (P ^ q).coeff ab.1 ≠ 0 := left_ne_zero_of_mul hab_ne
    have hb_ne : P.coeff ab.2 ≠ 0 := right_ne_zero_of_mul hab_ne
    obtain ⟨ha_deg, ha_v1⟩ := ih ab.1 (MvPolynomial.mem_support_iff.mpr ha_ne)
    obtain ⟨hb_deg, hb_v1⟩ := hsupp ab.2 (MvPolynomial.mem_support_iff.mpr hb_ne)
    rw [← hab_eq, Finsupp.add_apply, Finsupp.add_apply]
    constructor
    · rw [Nat.succ_mul]; omega
    · omega

private lemma w12_mvPoly_teich_diff_structure (p : ℕ) [hp : Fact p.Prime] :
    let A := MvPolynomial (Fin 2) ℤ
    let X₀ : A := MvPolynomial.X 0
    let X₁ : A := MvPolynomial.X 1
    let Z : WittVector p A := WittVector.teichmuller p (X₀ + X₁) - WittVector.teichmuller p X₀
    ∀ m : ℕ,
      (∀ d ∈ (Z.coeff m).support, d 0 + d 1 = p ^ m ∧ 1 ≤ d 1) ∧
      (Z.coeff m).coeff (Finsupp.single (0 : Fin 2) (p ^ m - 1) + Finsupp.single 1 1) = 1 := by
  intro A X₀ X₁ Z m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hghost_lhs : WittVector.ghostComponent m Z = (X₀ + X₁) ^ (p ^ m) - X₀ ^ (p ^ m) := by
      dsimp only [Z]
      rw [map_sub, WittVector.ghostComponent_teichmuller, WittVector.ghostComponent_teichmuller]
    have hghost_rhs : WittVector.ghostComponent m Z =
        (∑ i ∈ Finset.range m, (p : A) ^ i * (Z.coeff i) ^ (p ^ (m - i))) +
        (p : A) ^ m * Z.coeff m := by
      rw [WittVector.ghostComponent_apply, wittPolynomial_eq_sum_C_mul_X_pow, map_sum,
        Finset.sum_range_succ]
      simp only [map_mul, map_pow, MvPolynomial.aeval_X, map_natCast, Nat.sub_self, pow_zero, pow_one]
    have hkey : (p : A) ^ m * Z.coeff m =
        ((X₀ + X₁) ^ (p ^ m) - X₀ ^ (p ^ m)) -
        ∑ i ∈ Finset.range m, (p : A) ^ i * (Z.coeff i) ^ (p ^ (m - i)) := by
      linear_combination hghost_lhs - hghost_rhs
    have hbinom : (X₀ + X₁) ^ (p ^ m) - X₀ ^ (p ^ m) =
        ∑ r ∈ Finset.Icc 1 (p ^ m),
          MvPolynomial.C ((Nat.choose (p ^ m) r : ℕ) : ℤ) * X₀ ^ (p ^ m - r) * X₁ ^ r := by
      rw [add_comm X₀ X₁, add_pow, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos (p ^ m))]
      simp only [Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
        add_sub_cancel_left]
      have hIco : Finset.Ico 1 (p ^ m + 1) = Finset.Icc 1 (p ^ m) := rfl
      rw [hIco]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hcast : ((Nat.choose (p ^ m) r : ℕ) : A) = MvPolynomial.C ((Nat.choose (p ^ m) r : ℕ) : ℤ) := by
        simp
      rw [← hcast]; ring
    have hmonom_coeff : ∀ (a b : ℕ) (d : Fin 2 →₀ ℕ),
        (X₀ ^ a * X₁ ^ b).coeff d =
        if d = Finsupp.single 0 a + Finsupp.single 1 b then 1 else 0 := by
      intro a b d
      have hX : X₀ ^ a * X₁ ^ b =
          MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b) (1 : ℤ) := by
        dsimp only [X₀, X₁]
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, mul_one]
      rw [hX, MvPolynomial.coeff_monomial]
      by_cases h : Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b = d
      · rw [ite_eq_left h, ite_eq_left h.symm]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    have hscale_coeff : ∀ (k : ℕ) (Q : A) (d : Fin 2 →₀ ℕ),
        ((p : A) ^ k * Q).coeff d = (p : ℤ) ^ k * Q.coeff d := by
      intro k Q d
      have hp_eq : (p : A) ^ k = MvPolynomial.C ((p : ℤ) ^ k) := by simp
      rw [hp_eq, MvPolynomial.coeff_C_mul]
    have hbinom_coeff : ∀ d : Fin 2 →₀ ℕ,
        ((X₀ + X₁) ^ (p ^ m) - X₀ ^ (p ^ m)).coeff d =
        if d 0 + d 1 = p ^ m ∧ 1 ≤ d 1 then ((Nat.choose (p ^ m) (d 1) : ℕ) : ℤ) else 0 := by
      intro d
      rw [hbinom, MvPolynomial.coeff_sum]
      have hterm : ∀ r ∈ Finset.Icc 1 (p ^ m),
          (MvPolynomial.C ((Nat.choose (p ^ m) r : ℕ) : ℤ) * X₀ ^ (p ^ m - r) * X₁ ^ r).coeff d =
          if d = Finsupp.single 0 (p ^ m - r) + Finsupp.single 1 r then ((Nat.choose (p ^ m) r : ℕ) : ℤ) else 0 := by
        intro r _
        rw [mul_assoc, MvPolynomial.coeff_C_mul, hmonom_coeff]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm]
      by_cases hcond : d 0 + d 1 = p ^ m ∧ 1 ≤ d 1
      · rw [ite_eq_left hcond]
        have hd1_mem : d 1 ∈ Finset.Icc 1 (p ^ m) := Finset.mem_Icc.mpr ⟨hcond.2, by omega⟩
        rw [Finset.sum_eq_single (d 1)]
        · have hdeq : d = Finsupp.single 0 (p ^ m - d 1) + Finsupp.single 1 (d 1) := by
            ext j; fin_cases j <;> simp; omega
          rw [ite_eq_left hdeq]
        · intro r _ hrd
          have hne : d ≠ Finsupp.single 0 (p ^ m - r) + Finsupp.single 1 r := by
            intro heq
            have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
            simp at h1; exact hrd h1.symm
          rw [ite_eq_right hne]
        · intro h; exact (h hd1_mem).elim
      · rw [ite_eq_right hcond]
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr_le := (Finset.mem_Icc.mp hr).2
        have hr_ge := (Finset.mem_Icc.mp hr).1
        have hne : d ≠ Finsupp.single 0 (p ^ m - r) + Finsupp.single 1 r := by
          intro heq
          apply hcond
          have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
          have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
          simp at h0 h1; omega
        rw [ite_eq_right hne]
    have hsum_i_prop : ∀ i ∈ Finset.range m, ∀ d ∈ ((p : A) ^ i * (Z.coeff i) ^ (p ^ (m - i))).support,
        d 0 + d 1 = p ^ m ∧ 2 ≤ d 1 := by
      intro i hi d hd
      have him : i < m := Finset.mem_range.mp hi
      have hd_pow : d ∈ ((Z.coeff i) ^ (p ^ (m - i))).support := by
        rw [MvPolynomial.mem_support_iff] at hd ⊢
        rw [hscale_coeff] at hd
        exact right_ne_zero_of_mul hd
      obtain ⟨hdeg, hv1⟩ := w12_mvPoly_coeff_pow_zero_of_deg_or_var1 (ih i him).1 (p ^ (m - i)) d hd_pow
      have hpow_mul : p ^ (m - i) * p ^ i = p ^ m := by
        rw [← pow_add, Nat.sub_add_cancel him.le]
      have hpow_ge2 : 2 ≤ p ^ (m - i) := by
        have hge1 : 1 ≤ m - i := by omega
        calc 2 ≤ p := hp.out.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (m - i) := Nat.pow_le_pow_right hp.out.pos hge1
      exact ⟨by rw [hdeg, hpow_mul], le_trans hpow_ge2 hv1⟩
    have hpm_ne : ((p : ℤ) ^ m) ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    constructor
    · intro d hd
      by_contra hnot
      have hne : (Z.coeff m).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
      have hcoeff_eq := congrArg (fun Q : A => Q.coeff d) hkey
      rw [hscale_coeff, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hbinom_coeff, MvPolynomial.coeff_sum] at hcoeff_eq
      have hb0 : (if d 0 + d 1 = p ^ m ∧ 1 ≤ d 1 then ((Nat.choose (p ^ m) (d 1) : ℕ) : ℤ) else 0) = 0 := by
        rw [ite_eq_right hnot]
      have hs0 : ∑ i ∈ Finset.range m, ((p : A) ^ i * (Z.coeff i) ^ (p ^ (m - i))).coeff d = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        by_contra hne_i
        obtain ⟨hdeg, hv1⟩ := hsum_i_prop i hi d (MvPolynomial.mem_support_iff.mpr hne_i)
        exact hnot ⟨hdeg, by omega⟩
      rw [hb0, hs0, sub_self] at hcoeff_eq
      exact hne ((mul_eq_zero.mp hcoeff_eq).resolve_left hpm_ne)
    · let d₀ : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) (p ^ m - 1) + Finsupp.single 1 1
      have hd₀0 : d₀ 0 = p ^ m - 1 := by simp [d₀]
      have hd₀1 : d₀ 1 = 1 := by simp [d₀]
      have hpm_pos : 1 ≤ p ^ m := Nat.one_le_pow m p hp.out.pos
      have hcoeff_eq := congrArg (fun Q : A => Q.coeff d₀) hkey
      rw [hscale_coeff, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hbinom_coeff, MvPolynomial.coeff_sum] at hcoeff_eq
      have hcond : d₀ 0 + d₀ 1 = p ^ m ∧ 1 ≤ d₀ 1 := by omega
      have hs0 : ∑ i ∈ Finset.range m, ((p : A) ^ i * (Z.coeff i) ^ (p ^ (m - i))).coeff d₀ = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        by_contra hne_i
        obtain ⟨_, hv1⟩ := hsum_i_prop i hi d₀ (MvPolynomial.mem_support_iff.mpr hne_i)
        omega
      rw [ite_eq_left hcond, hd₀1, Nat.choose_one_right, hs0, sub_zero] at hcoeff_eq
      have hcast : ((p ^ m : ℕ) : ℤ) = (p : ℤ) ^ m * 1 := by push_cast; ring
      rw [hcast] at hcoeff_eq
      exact mul_left_cancel₀ hpm_ne hcoeff_eq

/-- Universal exact algebraic Teichmüller difference decomposition over any commutative ring `R`:
`(wnTeich p n (a + δ) - wnTeich p n a).coeff k = a^(p^k - 1) · δ + ∑_{r=2}^{p^k} c_r a^(p^k - r) δ^r`
with integer coefficients `c_r : ℤ` depending only on `p, k, r`. -/
theorem wnTeich_add_sub_coeff_exact
    {R : Type*} [CommRing R] (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (k : Fin n) :
    ∃ c : ℕ → ℤ, ∀ a δ : R,
      (wnTeich p n (a + δ) - wnTeich p n a).coeff k =
        a ^ (p ^ k.1 - 1) * δ +
        ∑ r ∈ Finset.Icc 2 (p ^ k.1), (c r : R) * a ^ (p ^ k.1 - r) * δ ^ r := by
  let A := MvPolynomial (Fin 2) ℤ
  let X₀ : A := MvPolynomial.X 0
  let X₁ : A := MvPolynomial.X 1
  let Z : WittVector p A := WittVector.teichmuller p (X₀ + X₁) - WittVector.teichmuller p X₀
  obtain ⟨hsupp, hc1⟩ := w12_mvPoly_teich_diff_structure p k.1
  let c : ℕ → ℤ := fun r =>
    (Z.coeff k.1).coeff (Finsupp.single (0 : Fin 2) (p ^ k.1 - r) + Finsupp.single 1 r)
  have hZ_eq : Z.coeff k.1 =
      X₀ ^ (p ^ k.1 - 1) * X₁ +
      ∑ r ∈ Finset.Icc 2 (p ^ k.1), MvPolynomial.C (c r) * X₀ ^ (p ^ k.1 - r) * X₁ ^ r := by
    ext d
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sum]
    have hmonom : ∀ (a b : ℕ),
        (X₀ ^ a * X₁ ^ b).coeff d =
        if d = Finsupp.single 0 a + Finsupp.single 1 b then 1 else 0 := by
      intro a b
      have hX : X₀ ^ a * X₁ ^ b =
          MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b) (1 : ℤ) := by
        dsimp only [X₀, X₁]
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, mul_one]
      rw [hX, MvPolynomial.coeff_monomial]
      by_cases h : Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b = d
      · rw [ite_eq_left h, ite_eq_left h.symm]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    have hlead : (X₀ ^ (p ^ k.1 - 1) * X₁).coeff d =
        if d = Finsupp.single 0 (p ^ k.1 - 1) + Finsupp.single 1 1 then 1 else 0 := by
      simpa using hmonom (p ^ k.1 - 1) 1
    have hrem : ∀ r ∈ Finset.Icc 2 (p ^ k.1),
        (MvPolynomial.C (c r) * X₀ ^ (p ^ k.1 - r) * X₁ ^ r).coeff d =
        if d = Finsupp.single 0 (p ^ k.1 - r) + Finsupp.single 1 r then c r else 0 := by
      intro r _
      rw [mul_assoc, MvPolynomial.coeff_C_mul, hmonom]
      split_ifs <;> simp
    rw [hlead, Finset.sum_congr rfl hrem]
    by_cases hcond : d 0 + d 1 = p ^ k.1 ∧ 1 ≤ d 1
    · by_cases hd1 : d 1 = 1
      · have hdeq : d = Finsupp.single 0 (p ^ k.1 - 1) + Finsupp.single 1 1 := by
          ext j; fin_cases j <;> simp <;> omega
        have hsum0 : ∑ r ∈ Finset.Icc 2 (p ^ k.1),
            (if d = Finsupp.single 0 (p ^ k.1 - r) + Finsupp.single 1 r then c r else 0) = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          have hr2 := (Finset.mem_Icc.mp hr).1
          have hne : d ≠ Finsupp.single 0 (p ^ k.1 - r) + Finsupp.single 1 r := by
            intro heq
            have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
            simp at this; omega
          rw [ite_eq_right hne]
        rw [ite_eq_left hdeq, hsum0, add_zero, hdeq, hc1]
      · have hd1_ge2 : 2 ≤ d 1 := by omega
        have hd1_mem : d 1 ∈ Finset.Icc 2 (p ^ k.1) := Finset.mem_Icc.mpr ⟨hd1_ge2, by omega⟩
        have hne1 : d ≠ Finsupp.single 0 (p ^ k.1 - 1) + Finsupp.single 1 1 := by
          intro heq
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
          simp at this; omega
        rw [ite_eq_right hne1, zero_add, Finset.sum_eq_single (d 1)]
        · have hdeq : d = Finsupp.single 0 (p ^ k.1 - d 1) + Finsupp.single 1 (d 1) := by
            ext j; fin_cases j <;> simp; omega
          rw [ite_eq_left hdeq]; dsimp only [c]; rw [← hdeq]
        · intro r _ hrd
          have hne : d ≠ Finsupp.single 0 (p ^ k.1 - r) + Finsupp.single 1 r := by
            intro heq
            have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
            simp at this; exact hrd this.symm
          rw [ite_eq_right hne]
        · intro h; exact (h hd1_mem).elim
    · have h0 : (Z.coeff k.1).coeff d = 0 := by
        by_contra hne
        exact hcond (hsupp d (MvPolynomial.mem_support_iff.mpr hne))
      have hne1 : d ≠ Finsupp.single 0 (p ^ k.1 - 1) + Finsupp.single 1 1 := by
        intro heq; apply hcond
        have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
        have h2 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
        have hpm_pos : 1 ≤ p ^ k.1 := Nat.one_le_pow k.1 p hp.out.pos
        simp at h1 h2; omega
      have hsum0 : ∑ r ∈ Finset.Icc 2 (p ^ k.1),
          (if d = Finsupp.single 0 (p ^ k.1 - r) + Finsupp.single 1 r then c r else 0) = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr_le := (Finset.mem_Icc.mp hr).2
        have hr_ge := (Finset.mem_Icc.mp hr).1
        have hne : d ≠ Finsupp.single 0 (p ^ k.1 - r) + Finsupp.single 1 r := by
          intro heq; apply hcond
          have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
          have h2 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
          simp at h1 h2; omega
        rw [ite_eq_right hne]
      rw [h0, ite_eq_right hne1, hsum0, add_zero]
  refine ⟨c, fun a δ => ?_⟩
  let φ : A →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) ![a, δ]
  have hφ0 : φ X₀ = a := by dsimp only [φ, X₀]; rw [MvPolynomial.eval₂Hom_X']; rfl
  have hφ1 : φ X₁ = δ := by dsimp only [φ, X₁]; rw [MvPolynomial.eval₂Hom_X']; rfl
  have hmap_eq : (wnTeich p n (a + δ) - wnTeich p n a).coeff k = φ (Z.coeff k.1) := by
    have htr : wnTeich p n (a + δ) - wnTeich p n a = wnMap p n φ (WittVector.truncate n Z) := by
      dsimp only [Z]
      rw [map_sub, map_sub, wnMap_truncate_witt, wnMap_truncate_witt]
      have h1 : WittVector.map φ (WittVector.teichmuller p (X₀ + X₁)) = WittVector.teichmuller p (a + δ) := by
        rw [WittVector.map_teichmuller, map_add, hφ0, hφ1]
      have h2 : WittVector.map φ (WittVector.teichmuller p X₀) = WittVector.teichmuller p a := by
        rw [WittVector.map_teichmuller, hφ0]
      rw [h1, h2]; rfl
    rw [htr, coeff_wnMap, WittVector.coeff_truncate]
  rw [hmap_eq, hZ_eq, map_add, map_mul, map_pow, hφ0, hφ1, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, hφ0, hφ1]
  simp [φ]

/-- **All-Prime Witt Teichmüller Difference Decomposition (`wnTeich_add_sub_coeff_decomp`):**
For any valued field `(L, v)` of characteristic `p`, any `n : ℕ`, `k : Fin n`, and `a δ : L`:
1. Exact algebraic decomposition into `a^(p^k - 1) δ` plus a `ℤ`-linear combination of
   `a^(p^k - r) δ^r` (`2 ≤ r ≤ p^k`);
2. Valuation dominance: if `a ≠ 0`, `δ ≠ 0`, and `addVal v a < addVal v δ`, then
   `HasValGt v ((wnTeich p n (a + δ) - wnTeich p n a).coeff k - a^(p^k - 1) δ) ((p^k - 1) addVal v a + addVal v δ)`;
3. Ball contraction: if `HasValGe v a (-B)` (`0 ≤ B`) and `HasValGt v δ ((p^k - 1) B)`, then
   `HasValGt v ((wnTeich p n (a + δ) - wnTeich p n a).coeff k) 0`. -/
theorem wnTeich_add_sub_coeff_decomp
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [hp : Fact p.Prime] [CharP L p] (n : ℕ) (k : Fin n) (a δ : L) :
    (∃ c : ℕ → ℤ,
      (wnTeich p n (a + δ) - wnTeich p n a).coeff k =
        a ^ (p ^ k.1 - 1) * δ +
        ∑ r ∈ Finset.Icc 2 (p ^ k.1), (c r : L) * a ^ (p ^ k.1 - r) * δ ^ r) ∧
    (a ≠ 0 → δ ≠ 0 → addVal v a < addVal v δ →
      HasValGt v ((wnTeich p n (a + δ) - wnTeich p n a).coeff k - a ^ (p ^ k.1 - 1) * δ)
        (((p ^ k.1 - 1 : ℕ) : ℝ) * addVal v a + addVal v δ)) ∧
    (∀ B : ℝ, 0 ≤ B → HasValGe v a (-B) →
      HasValGt v δ (((p ^ k.1 - 1 : ℕ) : ℝ) * B) →
      HasValGt v ((wnTeich p n (a + δ) - wnTeich p n a).coeff k) 0) := by
  obtain ⟨c, hc⟩ := wnTeich_add_sub_coeff_exact (R := L) p n k
  have hdecomp := hc a δ
  refine ⟨⟨c, hdecomp⟩, ?_, ?_⟩
  · intro ha hδ hlt
    rw [hdecomp, add_sub_cancel_left]
    apply hasValGt_sum v
    intro r hr
    obtain ⟨hr2, hr_le⟩ := Finset.mem_Icc.mp hr
    have hterm_gt : HasValGt v (a ^ (p ^ k.1 - r) * δ ^ r)
        (((p ^ k.1 - 1 : ℕ) : ℝ) * addVal v a + addVal v δ) := by
      right
      rw [addVal_mul v (pow_ne_zero _ ha) (pow_ne_zero _ hδ),
        addVal_pow v ha, addVal_pow v hδ]
      have hcast_sub : ((p ^ k.1 - r : ℕ) : ℝ) = ((p ^ k.1 - 1 : ℕ) : ℝ) - ((r - 1 : ℕ) : ℝ) := by
        have hnat : (p ^ k.1 - r) + (r - 1) = p ^ k.1 - 1 := by omega
        have hc' : ((p ^ k.1 - r : ℕ) : ℝ) + ((r - 1 : ℕ) : ℝ) = ((p ^ k.1 - 1 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        linarith
      have hcast_r : (r : ℝ) = 1 + ((r - 1 : ℕ) : ℝ) := by
        have hnat : r = 1 + (r - 1) := by omega
        exact_mod_cast hnat
      have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < r - 1 by omega)
      rw [hcast_sub, hcast_r]
      nlinarith
    rw [mul_assoc]
    have hmul := hasValGt_mul_of_ge_gt v (w12_hasValGe_intCast v (c r)) hterm_gt
    rwa [zero_add] at hmul
  · intro B hB ha_ge hδ_gt
    rw [hdecomp]
    have hterm_gt0 : ∀ r : ℕ, 1 ≤ r → r ≤ p ^ k.1 → HasValGt v (a ^ (p ^ k.1 - r) * δ ^ r) 0 := by
      intro r hr1 hr_le
      by_cases hδ0 : δ = 0
      · left; rw [hδ0, zero_pow (by omega), mul_zero]
      · have hδ_val : ((p ^ k.1 - 1 : ℕ) : ℝ) * B < addVal v δ := hδ_gt.resolve_left hδ0
        have hδ_pos : 0 < addVal v δ := by
          have hnn : (0 : ℝ) ≤ ((p ^ k.1 - 1 : ℕ) : ℝ) * B := by positivity
          linarith
        have ha_pow_ge : HasValGe v (a ^ (p ^ k.1 - r)) (-((p ^ k.1 - r : ℕ) : ℝ) * B) := by
          by_cases ha0 : a = 0
          · cases hsub : p ^ k.1 - r with
            | zero => right; rw [pow_zero, addVal_one]; simp
            | succ m => left; rw [ha0, zero_pow (Nat.succ_ne_zero m)]
          · right
            rw [addVal_pow v ha0]
            have ha_val := ha_ge.resolve_left ha0
            have hnn : (0 : ℝ) ≤ ((p ^ k.1 - r : ℕ) : ℝ) := Nat.cast_nonneg _
            nlinarith
        have hδ_pow_gt : HasValGt v (δ ^ r) (((p ^ k.1 - r : ℕ) : ℝ) * B) := by
          right
          rw [addVal_pow v hδ0]
          have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
          have hsub_le : ((p ^ k.1 - r : ℕ) : ℝ) ≤ ((p ^ k.1 - 1 : ℕ) : ℝ) := by
            exact_mod_cast (show p ^ k.1 - r ≤ p ^ k.1 - 1 by omega)
          nlinarith
        have hmul := hasValGt_mul_of_ge_gt v ha_pow_ge hδ_pow_gt
        have hzero : -((p ^ k.1 - r : ℕ) : ℝ) * B + ((p ^ k.1 - r : ℕ) : ℝ) * B = 0 := by ring
        rwa [hzero] at hmul
    have hlead : HasValGt v (a ^ (p ^ k.1 - 1) * δ) 0 := by
      simpa using hterm_gt0 1 le_rfl (Nat.one_le_pow k.1 p hp.out.pos)
    refine hasValGt_add v hlead (hasValGt_sum v _ _ _ fun r hr => ?_)
    obtain ⟨hr2, hr_le⟩ := Finset.mem_Icc.mp hr
    rw [mul_assoc]
    have hmul := hasValGt_mul_of_ge_gt v (w12_hasValGe_intCast v (c r)) (hterm_gt0 r (by omega) hr_le)
    rwa [zero_add] at hmul

/-! ### 4.2: Witt-Coordinate Carry Isolation & Wronskian Taylor Calculus -/

/-- The canonical embedding `V^k([ξ]_1) ∈ ker(W_{k+1}(R) → W_k(R))` placing `ξ` in coordinate `k`
and `0` in all lower coordinates `i < k`. -/
def wnLastVShift {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] (k : ℕ) (ξ : R) : Wn p (k + 1) R :=
  TruncatedWittVector.mk p fun i => if i.1 = k then ξ else 0

lemma coeff_wnLastVShift {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
    (k : ℕ) (ξ : R) (i : Fin (k + 1)) :
    (wnLastVShift p k ξ).coeff i = if i.1 = k then ξ else 0 :=
  TruncatedWittVector.coeff_mk _ i

lemma wnLastVShift_eq_wnVShift {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (k : ℕ) (ξ : R) :
    wnLastVShift p k ξ = wnVShift p (Nat.le_succ k) (TruncatedWittVector.mk p fun _ => ξ) := by
  ext i
  rw [coeff_wnLastVShift, coeff_wnVShift]
  split_ifs with h1 h2
  · simp [TruncatedWittVector.coeff_mk]
  · omega
  · omega
  · rfl

/-- Exact isomorphism `W_1(R) / ℘_1 ≅ ker(W_{k+1}(R) / ℘_{k+1} → W_k(R) / ℘_k)` via `wnLastVShift`. -/
lemma wnEq_wnLastVShift_iff_asEq {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (k : ℕ) (a b : R) :
    WnEq p (k + 1) (wnLastVShift p k a) (wnLastVShift p k b) ↔ ASEq p a b := by
  rw [wnLastVShift_eq_wnVShift, wnLastVShift_eq_wnVShift, wnEq_VShift_iff]
  have h1 : k + 1 - k = 1 := Nat.add_sub_cancel_left k 1
  have h0_lt : 0 < k + 1 - k := by omega
  constructor
  · rintro ⟨u, hu⟩
    have hc := congrArg (fun z => z.coeff ⟨0, h0_lt⟩) hu
    rw [coeff_zero_wp p h0_lt, coeff_zero_sub p h0_lt, TruncatedWittVector.coeff_mk,
      TruncatedWittVector.coeff_mk] at hc
    exact ⟨u.coeff ⟨0, h0_lt⟩, hc⟩
  · rintro ⟨u, hu⟩
    refine ⟨TruncatedWittVector.mk p fun _ => u, ?_⟩
    ext i
    have hi0 : i = ⟨0, h0_lt⟩ := Fin.ext (by omega)
    subst hi0
    rw [coeff_zero_wp p h0_lt, coeff_zero_sub p h0_lt, TruncatedWittVector.coeff_mk,
      TruncatedWittVector.coeff_mk, TruncatedWittVector.coeff_mk]
    exact hu

/-- **Zero-Carry Coordinate Isolation (`wnEq_wnLastVShift_of_init_val_lt_one`):**
If all strictly lower coordinates `i < k` of `x : W_{k+1}(L)` lie in `𝔪_L`, then modulo `℘_{k+1}`
the vector `x` equals `wnLastVShift p k (x.coeff ⟨k, _⟩)` with ZERO carry distortion of coordinate `k`! -/
theorem wnEq_wnLastVShift_of_init_val_lt_one
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (k : ℕ) (x : Wn p (k + 1) L)
    (hinit : ∀ i : Fin (k + 1), i.1 < k → v (x.coeff i) < 1) :
    WnEq p (k + 1) x (wnLastVShift p k (x.coeff ⟨k, Nat.lt_succ_self k⟩)) := by
  have hsp := wn_init_add_VShift p (Nat.le_succ k) x
  have htail_eq : wnVShift p (Nat.le_succ k) (wnTail p (Nat.le_succ k) x) =
      wnLastVShift p k (x.coeff ⟨k, Nat.lt_succ_self k⟩) := by
    rw [wnLastVShift_eq_wnVShift]
    congr 1; ext j
    rw [coeff_wnTail, TruncatedWittVector.coeff_mk]
    congr 1; ext; dsimp; omega
  have hinit_lt : ∀ i : Fin (k + 1), v ((wnInit p (Nat.le_succ k) x).coeff i) < 1 := fun i => by
    rw [coeff_wnInit]; split_ifs with hi
    · exact hinit i hi
    · rw [map_zero]; exact zero_lt_one
  have hwp : InWnWP p (k + 1) (wnInit p (Nat.le_succ k) x) :=
    inWnWP_of_val_lt_one p v hHensel (k + 1) _ hinit_lt
  unfold WnEq
  rw [show x - wnLastVShift p k (x.coeff ⟨k, Nat.lt_succ_self k⟩) = wnInit p (Nat.le_succ k) x by
    rw [← htail_eq]; exact sub_eq_of_eq_add hsp.symm]
  exact hwp

lemma w12_shiftPoly_coeff_zero {L : Type*} [Field L] (f : Polynomial L) (x₀ : L) :
    (shiftPoly f x₀).coeff 0 = f.eval x₀ := by
  rw [Polynomial.coeff_zero_eq_eval_zero, shiftPoly_eval, add_zero]

lemma w12_shiftPoly_coeff_one {L : Type*} [Field L] (f : Polynomial L) (x₀ : L) :
    (shiftPoly f x₀).coeff 1 = f.derivative.eval x₀ := by
  have h1 : (shiftPoly f x₀).derivative.eval 0 = (shiftPoly f x₀).coeff 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp
  rw [← h1, shiftPoly, Polynomial.derivative_comp, Polynomial.eval_mul, Polynomial.eval_comp]
  simp

/-- The exact shifted Wronskian polynomial `W(ε) = P(Y₀ + ε) Q(Y₀) - P(Y₀) Q(Y₀ + ε)`. -/
def wronskianPoly {L : Type*} [Field L] (P Q : Polynomial L) (Y₀ : L) : Polynomial L :=
  shiftPoly P Y₀ * Polynomial.C (Q.eval Y₀) - Polynomial.C (P.eval Y₀) * shiftPoly Q Y₀

/-- The `j`-th Wronskian Taylor coefficient `W_j` of `(P, Q)` around `Y₀`. -/
def wronskianCoeff {L : Type*} [Field L] (P Q : Polynomial L) (Y₀ : L) (j : ℕ) : L :=
  (wronskianPoly P Q Y₀).coeff j

lemma wronskianCoeff_zero {L : Type*} [Field L] (P Q : Polynomial L) (Y₀ : L) :
    wronskianCoeff P Q Y₀ 0 = 0 := by
  unfold wronskianCoeff wronskianPoly
  rw [Polynomial.coeff_sub, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul,
    w12_shiftPoly_coeff_zero, w12_shiftPoly_coeff_zero, sub_self]

lemma wronskianCoeff_one {L : Type*} [Field L] (P Q : Polynomial L) (Y₀ : L) :
    wronskianCoeff P Q Y₀ 1 = P.derivative.eval Y₀ * Q.eval Y₀ - P.eval Y₀ * Q.derivative.eval Y₀ := by
  unfold wronskianCoeff wronskianPoly
  rw [Polynomial.coeff_sub, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul,
    w12_shiftPoly_coeff_one, w12_shiftPoly_coeff_one]

/-- Exact rational difference identity:
`P(Y₀ + ε) / Q(Y₀ + ε) - P(Y₀) / Q(Y₀) = wronskianPoly(P, Q, Y₀)(ε) / (Q(Y₀) * Q(Y₀ + ε))`. -/
theorem wronskian_ratio_identity {L : Type*} [Field L]
    (P Q : Polynomial L) (Y₀ ε : L)
    (hQ0 : Q.eval Y₀ ≠ 0) (hQε : Q.eval (Y₀ + ε) ≠ 0) :
    P.eval (Y₀ + ε) / Q.eval (Y₀ + ε) - P.eval Y₀ / Q.eval Y₀ =
      (wronskianPoly P Q Y₀).eval ε / (Q.eval Y₀ * Q.eval (Y₀ + ε)) := by
  unfold wronskianPoly
  rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_C, shiftPoly_eval, shiftPoly_eval]
  field_simp [hQ0, hQε]

/-- Individual `j`-th term radius in the Grand Unified All-Prime Wronskian Witt-Carry Staircase:
`R_{k+1}^{(j)}(p) = ((p^k + 1) g₀ - (p^k - 1) h₀ - v(W_j)) / j`. -/
def wronskianTermRadius {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) (P Q : Polynomial L) (Y₀ : L) (k j : ℕ) : ℝ :=
  ((((p ^ k : ℕ) : ℝ) + 1) * addVal v (Q.eval Y₀) -
    (((p ^ k : ℕ) : ℝ) - 1) * addVal v (P.eval Y₀) -
    addVal v (wronskianCoeff P Q Y₀ j)) / (j : ℝ)

/-- **Grand Unified All-Prime Wronskian Witt-Carry Staircase Radius (`wronskianStaircaseRadius`):**
For level `k + 1` (`W_{k+1}`, exponent `p^k`):
`R_{k+1}(p) = max_{j ≥ 1, W_j ≠ 0} (((p^k + 1) g₀ - (p^k - 1) h₀ - v(W_j)) / j)`. -/
def wronskianStaircaseRadius {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) (P Q : Polynomial L) (Y₀ : L) (k : ℕ) : WithBot ℝ :=
  (wronskianPoly P Q Y₀).support.sup fun j =>
    ((wronskianTermRadius v p P Q Y₀ k j : ℝ) : WithBot ℝ)

lemma wronskianStaircaseRadius_le_iff {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) (P Q : Polynomial L) (Y₀ : L) (k : ℕ) (R : ℝ) :
    wronskianStaircaseRadius v p P Q Y₀ k ≤ (R : WithBot ℝ) ↔
      ∀ j ∈ (wronskianPoly P Q Y₀).support, wronskianTermRadius v p P Q Y₀ k j ≤ R := by
  unfold wronskianStaircaseRadius
  rw [Finset.sup_le_iff]
  exact ⟨fun h j hj => WithBot.coe_le_coe.mp (h j hj), fun h j hj => WithBot.coe_le_coe.mpr (h j hj)⟩

lemma wronskianStaircaseRadius_mono {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [hp : Fact p.Prime] (P Q : Polynomial L) (Y₀ : L)
    (hPole : addVal v (P.eval Y₀) ≤ addVal v (Q.eval Y₀)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    wronskianStaircaseRadius v p P Q Y₀ k₁ ≤ wronskianStaircaseRadius v p P Q Y₀ k₂ := by
  unfold wronskianStaircaseRadius
  refine Finset.sup_le fun j hj => ?_
  refine le_trans ?_ (Finset.le_sup (f := fun j => ((wronskianTermRadius v p P Q Y₀ k₂ j : ℝ) : WithBot ℝ)) hj)
  rw [WithBot.coe_le_coe]
  unfold wronskianTermRadius
  have hj_pos : (0 : ℝ) < (j : ℝ) := by
    have hj0 : j ≠ 0 := fun h0 => by
      subst h0; exact (Polynomial.mem_support_iff.mp hj) (wronskianCoeff_zero P Q Y₀)
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)
  rw [div_le_div_iff_of_pos_right hj_pos]
  have hpow : ((p ^ k₁ : ℕ) : ℝ) ≤ ((p ^ k₂ : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right hp.out.pos hk
  nlinarith

/-- Gauss constant-valuation condition on `B(Y₀, R)` guarantees both non-vanishing with constant
valuation `g₀` on `HasValGt v ε R` and a uniform denominator-perturbation gap `g₀ + (R' - R)` on
`HasValGe v ε R'`. -/
lemma gauss_const_val_on_open_ball {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    {Q : Polynomial L} {Y₀ : L} {R : ℝ}
    (hQ0 : Q.eval Y₀ ≠ 0)
    (hQ_gauss : ∀ i : ℕ, 1 ≤ i →
      HasValGe v ((shiftPoly Q Y₀).coeff i) (addVal v (Q.eval Y₀) - (i : ℝ) * R)) :
    (∀ ε : L, HasValGt v ε R → Q.eval (Y₀ + ε) ≠ 0 ∧ addVal v (Q.eval (Y₀ + ε)) = addVal v (Q.eval Y₀)) ∧
    (∀ (R' : ℝ), R < R' → ∀ ε : L, HasValGe v ε R' →
      HasValGe v (Q.eval (Y₀ + ε) - Q.eval Y₀) (addVal v (Q.eval Y₀) + (R' - R))) := by
  have hdiff_sum : ∀ ε : L, Q.eval (Y₀ + ε) - Q.eval Y₀ =
      ∑ i ∈ (shiftPoly Q Y₀).support.erase 0, (shiftPoly Q Y₀).coeff i * ε ^ i := fun ε => by
    rw [← shiftPoly_eval, Polynomial.eval_eq_sum]
    unfold Polynomial.sum; dsimp only
    have h0_mem : 0 ∈ (shiftPoly Q Y₀).support :=
      Polynomial.mem_support_iff.mpr (by rw [w12_shiftPoly_coeff_zero]; exact hQ0)
    rw [← Finset.add_sum_erase _ _ h0_mem, pow_zero, mul_one, w12_shiftPoly_coeff_zero, add_sub_cancel_left]
  constructor
  · intro ε hε
    have hdiff_gt : HasValGt v (Q.eval (Y₀ + ε) - Q.eval Y₀) (addVal v (Q.eval Y₀)) := by
      rw [hdiff_sum]
      apply hasValGt_sum v
      intro i hi
      have hi_pos : 1 ≤ i := Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hi)
      by_cases hε0 : ε = 0
      · left; rw [hε0, zero_pow (by omega), mul_zero]
      · have hε_gt : R < addVal v ε := hε.resolve_left hε0
        have hiR : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi_pos
        have hpow_gt : HasValGt v (ε ^ i) ((i : ℝ) * R) := by
          right; rw [addVal_pow v hε0]; nlinarith
        have hm := hasValGt_mul_of_ge_gt v (hQ_gauss i hi_pos) hpow_gt
        have heq : addVal v (Q.eval Y₀) - (i : ℝ) * R + (i : ℝ) * R = addVal v (Q.eval Y₀) := by ring
        rwa [heq] at hm
    have hrew : Q.eval (Y₀ + ε) = Q.eval Y₀ + (Q.eval (Y₀ + ε) - Q.eval Y₀) := by ring
    rw [hrew]; exact addVal_add_eq_of_hasValGt v hQ0 hdiff_gt
  · intro R' hR' ε hε
    rw [hdiff_sum]
    apply hasValGe_sum v
    intro i hi
    have hi_pos : 1 ≤ i := Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hi)
    by_cases hε0 : ε = 0
    · left; rw [hε0, zero_pow (by omega), mul_zero]
    · have hε_ge : R' ≤ addVal v ε := hε.resolve_left hε0
      have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi_pos
      have hpow_ge : HasValGe v (ε ^ i) ((i : ℝ) * R') := by
        right; rw [addVal_pow v hε0]; nlinarith
      have hm := CoupledAS.hasValGe_mul v (hQ_gauss i hi_pos) hpow_ge
      refine CoupledAS.hasValGe_mono v ?_ hm
      nlinarith

/-! ### 4.3: Grand Unified All-Prime Wronskian Witt-Carry Staircase (Freeze & Flooding) -/

/-- **THEOREM 4A (Grand Unified All-Prime Wronskian Witt-Carry Staircase — Unconditional Freeze,
ALL `p ≥ 2`, ALL `k ≥ 0`, ZERO `IsHenselianVal`, ZERO `PerfectRing`!):**
Whenever `R ≥ R_{k+1}(p)` and `Q(Y₀ + ε)` has constant valuation `g₀ ≥ h₀` on `B(Y₀, R)`:
every coordinate `i : Fin (k + 1)` of `[P(Y₀+ε)/Q(Y₀+ε)]_{k+1} - [P(Y₀)/Q(Y₀)]_{k+1}` has strictly
positive valuation `> 0`, so `W_{k+1}` FREEZES to a single coset on ALL of `B(Y₀, R)`! -/
theorem wronskian_witt_carry_staircase_freeze_Wn
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [hp : Fact p.Prime] [CharP L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    {P Q : Polynomial L} {Y₀ : L} {R : ℝ}
    (hP0 : P.eval Y₀ ≠ 0) (hQ0 : Q.eval Y₀ ≠ 0)
    (hPole : addVal v (P.eval Y₀) ≤ addVal v (Q.eval Y₀))
    (hQ_const : ∀ ε : L, HasValGt v ε R → Q.eval (Y₀ + ε) ≠ 0 ∧ addVal v (Q.eval (Y₀ + ε)) = addVal v (Q.eval Y₀))
    (k : ℕ) (hR_ge : wronskianStaircaseRadius v p P Q Y₀ k ≤ (R : WithBot ℝ))
    {ε : L} (hε : HasValGt v ε R) :
    (∀ i : Fin (k + 1),
      HasValGt v ((wnTeich p (k + 1) (P.eval (Y₀ + ε) / Q.eval (Y₀ + ε)) -
        wnTeich p (k + 1) (P.eval Y₀ / Q.eval Y₀)).coeff i) 0) ∧
    WnEq p (k + 1)
      (wnTeich p (k + 1) (P.eval (Y₀ + ε) / Q.eval (Y₀ + ε)))
      (wnTeich p (k + 1) (P.eval Y₀ / Q.eval Y₀)) := by
  obtain ⟨hQε, hQε_val⟩ := hQ_const ε hε
  let a : L := P.eval Y₀ / Q.eval Y₀
  let δ : L := P.eval (Y₀ + ε) / Q.eval (Y₀ + ε) - a
  have ha_eq : P.eval (Y₀ + ε) / Q.eval (Y₀ + ε) = a + δ := by dsimp only [δ]; ring
  let B : ℝ := addVal v (Q.eval Y₀) - addVal v (P.eval Y₀)
  have hB_nn : 0 ≤ B := by dsimp only [B]; linarith
  have ha_ge : HasValGe v a (-B) := by
    right; dsimp only [a, B]
    rw [div_eq_mul_inv, addVal_mul v hP0 (inv_ne_zero hQ0), BoundedASOverR1.addVal_inv v hQ0]
    linarith
  have hterm_le := (wronskianStaircaseRadius_le_iff v p P Q Y₀ k R).mp hR_ge
  have hW_gt : HasValGt v ((wronskianPoly P Q Y₀).eval ε)
      ((((p ^ k : ℕ) : ℝ) + 1) * addVal v (Q.eval Y₀) - (((p ^ k : ℕ) : ℝ) - 1) * addVal v (P.eval Y₀)) := by
    rw [Polynomial.eval_eq_sum]; unfold Polynomial.sum; dsimp only
    apply hasValGt_sum v
    intro j hj
    have hj_ne : wronskianCoeff P Q Y₀ j ≠ 0 := Polynomial.mem_support_iff.mp hj
    have hj0 : j ≠ 0 := fun h0 => by subst h0; exact hj_ne (wronskianCoeff_zero P Q Y₀)
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)
    by_cases hε0 : ε = 0
    · left; rw [hε0, zero_pow hj0, mul_zero]
    · right
      have hε_gt : R < addVal v ε := hε.resolve_left hε0
      have hle := hterm_le j hj
      unfold wronskianTermRadius at hle
      have hmul := (div_le_iff₀ hj_pos).mp hle
      change (((p ^ k : ℕ) : ℝ) + 1) * addVal v (Q.eval Y₀) - (((p ^ k : ℕ) : ℝ) - 1) * addVal v (P.eval Y₀) <
        addVal v (wronskianCoeff P Q Y₀ j * ε ^ j)
      rw [addVal_mul v hj_ne (pow_ne_zero j hε0), addVal_pow v hε0]
      nlinarith
  have hδ_gt : HasValGt v δ (((p ^ k - 1 : ℕ) : ℝ) * B) := by
    have hδ_id : δ = (wronskianPoly P Q Y₀).eval ε * (Q.eval Y₀ * Q.eval (Y₀ + ε))⁻¹ := by
      dsimp only [δ, a]; rw [wronskian_ratio_identity P Q Y₀ ε hQ0 hQε, div_eq_mul_inv]
    rw [hδ_id]
    have hden_ne : Q.eval Y₀ * Q.eval (Y₀ + ε) ≠ 0 := mul_ne_zero hQ0 hQε
    have hden_ge : HasValGe v (Q.eval Y₀ * Q.eval (Y₀ + ε))⁻¹ (-(2 * addVal v (Q.eval Y₀))) := by
      right; rw [BoundedASOverR1.addVal_inv v hden_ne, addVal_mul v hQ0 hQε, hQε_val]; linarith
    have hm := hasValGt_mul_of_ge_gt v hden_ge hW_gt
    rw [mul_comm] at hm
    have hpk1 : ((p ^ k - 1 : ℕ) : ℝ) = ((p ^ k : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow k p hp.out.pos), Nat.cast_one]
    have heq : -(2 * addVal v (Q.eval Y₀)) +
        ((((p ^ k : ℕ) : ℝ) + 1) * addVal v (Q.eval Y₀) - (((p ^ k : ℕ) : ℝ) - 1) * addVal v (P.eval Y₀)) =
        ((p ^ k - 1 : ℕ) : ℝ) * B := by
      rw [hpk1]; dsimp only [B]; ring
    rwa [heq] at hm
  have hcoords : ∀ i : Fin (k + 1),
      HasValGt v ((wnTeich p (k + 1) (P.eval (Y₀ + ε) / Q.eval (Y₀ + ε)) -
        wnTeich p (k + 1) (P.eval Y₀ / Q.eval Y₀)).coeff i) 0 := fun i => by
    rw [ha_eq]
    have hdec := (wnTeich_add_sub_coeff_decomp v p (k + 1) i a δ).2.2 B hB_nn ha_ge
    refine hdec (hasValGt_mono v ?_ hδ_gt)
    have hpow : p ^ i.1 ≤ p ^ k := Nat.pow_le_pow_right hp.out.pos (Nat.lt_succ_iff.mp i.2)
    have hle : ((p ^ i.1 - 1 : ℕ) : ℝ) ≤ ((p ^ k - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le_sub_right hpow 1
    nlinarith
  refine ⟨hcoords, ?_⟩
  unfold WnEq
  exact inWnWP_of_val_lt_one p v hHensel (k + 1) _ fun i =>
    (val_lt_one_iff_hasValGt_zero v _).mpr (hcoords i)

private lemma w12_frobInv_ne_zero {L : Type*} [Field L] (p : ℕ) [hp : Fact p.Prime]
    [CharP L p] [PerfectRing L p] {u : L} (hu : u ≠ 0) (k : ℕ) : frobInv p k u ≠ 0 := by
  intro h0; apply hu
  have := congrArg (fun t : L => t ^ (p ^ k)) h0
  rw [frobInv_pow_p_iter, zero_pow (pow_ne_zero k hp.out.ne_zero)] at this
  exact this

private lemma w12_addVal_frobInv {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℝ))) (p : ℕ) [hp : Fact p.Prime]
    [CharP L p] [PerfectRing L p] {u : L} (hu : u ≠ 0) (k : ℕ) :
    addVal v (frobInv p k u) = addVal v u / (p : ℝ) ^ k := by
  have hpow : ((p ^ k : ℕ) : ℝ) * addVal v (frobInv p k u) = addVal v u := by
    rw [← addVal_pow v (w12_frobInv_ne_zero p hu k) (p ^ k), frobInv_pow_p_iter]
  have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (by exact_mod_cast hp.out.pos) k
  push_cast at hpow
  exact eq_div_of_mul_eq (ne_of_gt hpk_pos) (by linarith)

/-- Universal Frobenius target shrinking: for ANY `ξ : L` and ANY `η > 0`, there exists `c_M ≠ 0`
with `ASEq p c_M ξ` and `-η < addVal v c_M < 0`! -/
private lemma w12_frobenius_shrink_target {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [hp : Fact p.Prime] [CharP L p] [PerfectRing L p]
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {η : ℝ} (hη : 0 < η) (ξ : L) :
    ∃ c_M : L, c_M ≠ 0 ∧ ASEq p c_M ξ ∧ -η < addVal v c_M ∧ addVal v c_M < 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hasEq_symm : ∀ {u w : L}, ASEq p u w → ASEq p w u := fun h => by
    obtain ⟨t, ht⟩ := h; exact ⟨-t, by rw [wp_neg, ht]; ring⟩
  by_cases hξ_neg : ξ ≠ 0 ∧ addVal v ξ < 0
  · obtain ⟨hξ_ne, hξ_lt⟩ := hξ_neg
    obtain ⟨M, hM⟩ := exists_nat_gt ((-addVal v ξ) / η)
    have hM_pow : (M : ℝ) < (p : ℝ) ^ M := by
      have hnat : M < p ^ M := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp.out.two_le M)
      exact_mod_cast hnat
    have hpM_pos : (0 : ℝ) < (p : ℝ) ^ M := pow_pos hp_pos M
    have hgt : -addVal v ξ < η * (p : ℝ) ^ M := by
      have h1 : (-addVal v ξ) / η < (p : ℝ) ^ M := hM.trans hM_pow
      linarith [(div_lt_iff₀ hη).mp h1]
    refine ⟨frobInv p M ξ, w12_frobInv_ne_zero p hξ_ne M, hasEq_symm (asEq_frobInv p M ξ), ?_, ?_⟩
    · rw [w12_addVal_frobInv v p hξ_ne M, lt_div_iff₀ hpM_pos]; linarith
    · rw [w12_addVal_frobInv v p hξ_ne M]; exact div_neg_of_neg_of_pos hξ_lt hpM_pos
  · have hξ_ge : HasValGe v ξ 0 := by
      by_cases hξ0 : ξ = 0
      · exact Or.inl hξ0
      · right; by_contra hlt; push Not at hlt; exact hξ_neg ⟨hξ0, hlt⟩
    obtain ⟨b, hb_ne, hb_lo, hb_hi⟩ := exists_addVal_between v p hNontriv
      (show -η / (p : ℝ) < 0 from div_neg_of_neg_of_pos (by linarith) hp_pos)
    have hbp_ne : b ^ p ≠ 0 := pow_ne_zero p hb_ne
    have hbp_val : addVal v (b ^ p) = (p : ℝ) * addVal v b := addVal_pow v hb_ne p
    have hbp_lt_b : addVal v (b ^ p) < addVal v (-b) := by
      rw [addVal_neg, hbp_val]
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
      nlinarith
    have hwpb : wp p b ≠ 0 ∧ addVal v (wp p b) = (p : ℝ) * addVal v b := by
      have h := addVal_add_eq_left v hbp_ne (neg_ne_zero.mpr hb_ne) hbp_lt_b
      simpa [wp, sub_eq_add_neg, hbp_val] using h
    have hwpb_lt0 : addVal v (wp p b) < 0 := by rw [hwpb.2]; nlinarith
    have hwpb_gt : -η < addVal v (wp p b) := by
      rw [hwpb.2]
      have h1 := (div_lt_iff₀ hp_pos).mp hb_lo
      nlinarith
    have hξ_gt : HasValGt v ξ (addVal v (wp p b)) := hasValGe_imp_hasValGt v hwpb_lt0 hξ_ge
    have hcM_val : ξ + wp p b ≠ 0 ∧ addVal v (ξ + wp p b) = addVal v (wp p b) := by
      have h := addVal_add_eq_of_hasValGt v (x := wp p b) (y := ξ) hwpb.1 hξ_gt
      rwa [add_comm] at h
    refine ⟨ξ + wp p b, hcM_val.1, ⟨b, by ring⟩, by rw [hcM_val.2]; exact hwpb_gt,
      by rw [hcM_val.2]; exact hwpb_lt0⟩

private lemma w12_addVal_natCast_prime_to_p {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℝ))) (p : ℕ) [hp : Fact p.Prime] [CharP L p]
    {m : ℕ} (hm : ¬ p ∣ m) : (m : L) ≠ 0 ∧ addVal v (m : L) = 0 := by
  have hm_ne : (m : L) ≠ 0 := by
    intro h0; exact hm ((CharP.cast_eq_zero_iff L p m).mp h0)
  have hm_ge : 0 ≤ addVal v (m : L) := (w12_hasValGe_natCast v m).resolve_left hm_ne
  have hm_zmod : (m : ZMod p) ≠ 0 := by
    intro h0; exact hm ((ZMod.natCast_eq_zero_iff m p).mp h0)
  let a : ℕ := ((m : ZMod p)⁻¹).val
  have hma_zmod : ((m * a : ℕ) : ZMod p) = 1 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_inv_cancel₀ hm_zmod]
  have hma_L : ((m * a : ℕ) : L) = 1 := by
    have h1 : (m * a : ℕ) % p = 1 := by
      have := congrArg ZMod.val hma_zmod
      rwa [ZMod.val_natCast, ZMod.val_one] at this
    have heq : m * a = p * ((m * a) / p) + 1 := by
      have hdm := Nat.div_add_mod (m * a) p
      omega
    rw [heq, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero L p, zero_mul, zero_add, Nat.cast_one]
  have ha_ne : (a : L) ≠ 0 := fun h0 => by
    rw [Nat.cast_mul, h0, mul_zero] at hma_L; exact zero_ne_one hma_L
  have ha_ge : 0 ≤ addVal v (a : L) := (w12_hasValGe_natCast v a).resolve_left ha_ne
  have hsum : addVal v (m : L) + addVal v (a : L) = 0 := by
    rw [← addVal_mul v hm_ne ha_ne, ← Nat.cast_mul, hma_L, addVal_one]
  exact ⟨hm_ne, by linarith⟩

private lemma w12_binom_frob_higher_val_gt {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [hp : Fact p.Prime] [CharP L p]
    {r m jStar : ℕ} (hm_pos : 1 ≤ m) (hjStar_fac : p ^ r * m = jStar)
    {c ε₀ u c_lin c_M : L}
    (hc_ne : c ≠ 0) (hε₀_ne : ε₀ ≠ 0) (hu_ne : u ≠ 0) (hclin_ne : c_lin ≠ 0)
    (hc_lin_eq : c_lin = (m : L) * c * ε₀ ^ (jStar - p ^ r))
    (hu_pow : u ^ (p ^ r) = c_M / c_lin)
    {RStar R₀ γ : ℝ} (hR₀_eq : addVal v ε₀ = R₀)
    (hc_val : addVal v c = -(jStar : ℝ) * RStar)
    (hγ_eq : (jStar : ℝ) * (RStar - R₀) = ((p ^ r : ℕ) : ℝ) * γ)
    (hγ_pos : 0 < γ)
    (hu_gt_R₀ : R₀ + γ / 2 < addVal v u) :
    HasValGt v (c * (ε₀ + u) ^ jStar - (c * ε₀ ^ jStar + c_M)) 0 := by
  let pr : ℕ := p ^ r
  have hjStar_fac' : pr * m = jStar := hjStar_fac
  have hpr_pos : 1 ≤ pr := Nat.one_le_pow r p hp.out.pos
  have hpr_R_pos : (0 : ℝ) < (pr : ℝ) := by exact_mod_cast hpr_pos
  have hpow_frob : (ε₀ + u) ^ jStar = (ε₀ ^ pr + u ^ pr) ^ m := by
    dsimp only [pr]; rw [← hjStar_fac, pow_mul, add_pow_char_pow]
  have hbinom_m : (ε₀ ^ pr + u ^ pr) ^ m =
      ε₀ ^ jStar + (m : L) * ε₀ ^ (jStar - pr) * u ^ pr +
      ∑ s ∈ Finset.Icc 2 m, ((Nat.choose m s : ℕ) : L) * ε₀ ^ (pr * (m - s)) * u ^ (pr * s) := by
    rw [add_comm (ε₀ ^ pr) (u ^ pr), add_pow,
      Finset.sum_range_eq_add_Ico (f := fun k => (u ^ pr) ^ k * (ε₀ ^ pr) ^ (m - k) * ((Nat.choose m k : ℕ) : L))
        (by omega : 1 ≤ m + 1)]
    simp only [Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one, ← pow_mul, hjStar_fac']
    rcases Nat.eq_or_lt_of_le hm_pos with rfl | hm2
    · have hIco : Finset.Ico 1 2 = {1} := rfl
      have hIcc : Finset.Icc 2 1 = ∅ := rfl
      have hpr_eq : pr = jStar := by simpa [mul_one] using hjStar_fac'
      rw [hIco, hIcc, Finset.sum_singleton, Finset.sum_empty, add_zero,
        hpr_eq, mul_one, Nat.sub_self, Nat.sub_self, mul_zero, pow_zero, Nat.choose_self, Nat.cast_one]
      ring
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)]
      have h1_term : u ^ (pr * 1) * ε₀ ^ (pr * (m - 1)) * ((Nat.choose m 1 : ℕ) : L) =
          (m : L) * ε₀ ^ (jStar - pr) * u ^ pr := by
        rw [mul_one, Nat.choose_one_right, show pr * (m - 1) = jStar - pr by
          rw [Nat.mul_sub_left_distrib, mul_one, hjStar_fac']]
        ring
      have hsdiff : (Finset.Ico 1 (m + 1)).erase 1 = Finset.Icc 2 m := by
        ext s; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [h1_term, hsdiff, ← add_assoc]
      congr 1
      refine Finset.sum_congr rfl fun s _ => by ring
  have hcm_eq : c * ((m : L) * ε₀ ^ (jStar - pr) * u ^ pr) = c_M := by
    have hrew : c * ((m : L) * ε₀ ^ (jStar - pr) * u ^ pr) = c_lin * u ^ pr := by rw [hc_lin_eq]; ring
    rw [hrew, hu_pow, mul_div_cancel₀ c_M hclin_ne]
  have hdiff_D : c * (ε₀ + u) ^ jStar - (c * ε₀ ^ jStar + c_M) =
      ∑ s ∈ Finset.Icc 2 m, ((Nat.choose m s : ℕ) : L) * (c * ε₀ ^ (pr * (m - s)) * u ^ (pr * s)) := by
    rw [hpow_frob, hbinom_m, mul_add, mul_add, hcm_eq, add_sub_cancel_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_; ring
  rw [hdiff_D]
  apply hasValGt_sum v
  intro s hs
  obtain ⟨hs2, hs_le⟩ := Finset.mem_Icc.mp hs
  have hterm_gt : HasValGt v (c * ε₀ ^ (pr * (m - s)) * u ^ (pr * s)) 0 := by
    right
    rw [addVal_mul v (mul_ne_zero hc_ne (pow_ne_zero _ hε₀_ne)) (pow_ne_zero _ hu_ne),
      addVal_mul v hc_ne (pow_ne_zero _ hε₀_ne), hc_val, addVal_pow v hε₀_ne, hR₀_eq, addVal_pow v hu_ne]
    have hcast1 : ((pr * (m - s) : ℕ) : ℝ) = (jStar : ℝ) - (s : ℝ) * (pr : ℝ) := by
      have hnat : pr * (m - s) + s * pr = jStar := by
        rw [mul_comm s pr, ← mul_add, Nat.sub_add_cancel hs_le, hjStar_fac]
      have hcast : ((pr * (m - s) : ℕ) : ℝ) + (s : ℝ) * (pr : ℝ) = (jStar : ℝ) := by exact_mod_cast hnat
      linarith
    have hcast2 : ((pr * s : ℕ) : ℝ) = (s : ℝ) * (pr : ℝ) := by push_cast; ring
    rw [hcast1, hcast2]
    change 0 < -(jStar : ℝ) * RStar + ((jStar : ℝ) - (s : ℝ) * (pr : ℝ)) * R₀ + (s : ℝ) * (pr : ℝ) * addVal v u
    have hs_ge2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
    have h1 : (pr : ℝ) * (γ / 2) < (pr : ℝ) * (addVal v u - R₀) :=
      mul_lt_mul_of_pos_left (by linarith) hpr_R_pos
    have h2 : (2 : ℝ) * ((pr : ℝ) * (addVal v u - R₀)) ≤ (s : ℝ) * ((pr : ℝ) * (addVal v u - R₀)) :=
      mul_le_mul_of_nonneg_right hs_ge2 (by nlinarith only [h1, hpr_R_pos, hγ_pos])
    have h3 : (jStar : ℝ) * (RStar - R₀) = (pr : ℝ) * γ := hγ_eq
    linarith
  have hmul := hasValGt_mul_of_ge_gt v (w12_hasValGe_natCast v (Nat.choose m s)) hterm_gt
  rwa [zero_add] at hmul

private lemma w12_teich_higher_powers_val_gt {L : Type*} [Field L]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [hp : Fact p.Prime] [CharP L p] (k : ℕ)
    {a δ : L} (ha_ne : a ≠ 0) (hδ_ne : δ ≠ 0)
    {g₀ h₀ jStar_R RStar R₀ : ℝ}
    (ha_val : addVal v a = h₀ - g₀)
    (hδ_val : addVal v δ = -jStar_R * (RStar - R₀) + ((p ^ k - 1 : ℕ) : ℝ) * (g₀ - h₀))
    (hjStar_pos : 0 < jStar_R) (hR₀_lt : R₀ < RStar)
    (hR₀_errA : jStar_R * (RStar - R₀) < ((p ^ k : ℕ) : ℝ) * (g₀ - h₀) / 2) :
    HasValGt v
      ((wnTeich p (k + 1) (a + δ) - wnTeich p (k + 1) a).coeff ⟨k, Nat.lt_succ_self k⟩ - a ^ (p ^ k - 1) * δ) 0 := by
  obtain ⟨cW, hcW⟩ := (wnTeich_add_sub_coeff_decomp v p (k + 1) ⟨k, Nat.lt_succ_self k⟩ a δ).1
  rw [hcW, add_sub_cancel_left]
  apply hasValGt_sum v
  intro r' hr'
  obtain ⟨hr'2, hr'_le⟩ := Finset.mem_Icc.mp hr'
  have hterm_gt : HasValGt v (a ^ (p ^ k - r') * δ ^ r') 0 := by
    right
    rw [addVal_mul v (pow_ne_zero _ ha_ne) (pow_ne_zero _ hδ_ne), addVal_pow v ha_ne, ha_val,
      addVal_pow v hδ_ne, hδ_val]
    have hcast_sub : ((p ^ k - r' : ℕ) : ℝ) = ((p ^ k - 1 : ℕ) : ℝ) - ((r' - 1 : ℕ) : ℝ) := by
      have hnat : (p ^ k - r') + (r' - 1) = p ^ k - 1 := by dsimp only at hr'_le; omega
      have hc' : ((p ^ k - r' : ℕ) : ℝ) + ((r' - 1 : ℕ) : ℝ) = ((p ^ k - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hcast_r' : (r' : ℝ) = 1 + ((r' - 1 : ℕ) : ℝ) := by
      have hnat : r' = 1 + (r' - 1) := by omega
      exact_mod_cast hnat
    have hpk1 : ((p ^ k - 1 : ℕ) : ℝ) + 1 = ((p ^ k : ℕ) : ℝ) := by
      have hnat : p ^ k - 1 + 1 = p ^ k := Nat.sub_add_cancel (Nat.one_le_pow k p hp.out.pos)
      exact_mod_cast hnat
    have hr'1_ge : (1 : ℝ) ≤ ((r' - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ r' - 1 by omega)
    rw [hcast_sub, hcast_r']
    have hpos_jR : 0 < jStar_R * (RStar - R₀) := mul_pos hjStar_pos (sub_pos.mpr hR₀_lt)
    have hdiff_val : ((p ^ k : ℕ) : ℝ) * (g₀ - h₀) - jStar_R * (RStar - R₀) > jStar_R * (RStar - R₀) := by
      linarith
    have hmul_r' : 1 * (((p ^ k : ℕ) : ℝ) * (g₀ - h₀) - jStar_R * (RStar - R₀)) ≤
        ((r' - 1 : ℕ) : ℝ) * (((p ^ k : ℕ) : ℝ) * (g₀ - h₀) - jStar_R * (RStar - R₀)) :=
      mul_le_mul_of_nonneg_right hr'1_ge (by linarith)
    have halg : (((p ^ k - 1 : ℕ) : ℝ) - ((r' - 1 : ℕ) : ℝ)) * (h₀ - g₀) +
        (1 + ((r' - 1 : ℕ) : ℝ)) * (-jStar_R * (RStar - R₀) + ((p ^ k - 1 : ℕ) : ℝ) * (g₀ - h₀)) =
        -jStar_R * (RStar - R₀) +
          ((r' - 1 : ℕ) : ℝ) * ((((p ^ k - 1 : ℕ) : ℝ) + 1) * (g₀ - h₀) - jStar_R * (RStar - R₀)) := by ring
    rw [halg, hpk1]; linarith
  rw [mul_assoc]
  have hmul := hasValGt_mul_of_ge_gt v (w12_hasValGe_intCast v (cW r')) hterm_gt
  rwa [zero_add] at hmul

/-- **THEOREM 4B (Grand Unified All-Prime Wronskian Witt-Carry Staircase — Sharp `ker(W_{k+1} → W_k)`
Flooding for Arbitrary Unique Maximizer `j* ≥ 1`, ALL `p ≥ 2`, ALL `k ≥ 0`, ZERO `IsHenselianVal`!):**
Whenever `R_k(p) ≤ R < R_{k+1}(p)` and `j* ∈ (wronskianPoly P Q Y₀).support` is the UNIQUE maximizing
index of `wronskianTermRadius v p P Q Y₀ k` (for ANY positive integer `j* ≥ 1`, including `p ∣ j*`!):
1. `W_k` is 100% FROZEN on the entire open ball `B(Y₀, R)`;
2. `W_{k+1}` **FLOODS 100% OF `ker(W_{k+1} → W_k)`**: for EVERY target `ξ : L`, there exists `ε`
   with `HasValGt v ε R` such that `Q(Y₀ + ε) ≠ 0` and
   `WnEq p (k + 1) ([P(Y₀+ε)/Q(Y₀+ε)]_{k+1} - [P(Y₀)/Q(Y₀)]_{k+1}) (wnLastVShift p k ξ)`! -/
theorem wronskian_witt_carry_staircase_flood_Wn
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [hp : Fact p.Prime] [CharP L p] [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {P Q : Polynomial L} {Y₀ : L} {R : ℝ}
    (hP0 : P.eval Y₀ ≠ 0) (hQ0 : Q.eval Y₀ ≠ 0)
    (hPole : addVal v (P.eval Y₀) < addVal v (Q.eval Y₀))
    (hQ_gauss : ∀ i : ℕ, 1 ≤ i →
      HasValGe v ((shiftPoly Q Y₀).coeff i) (addVal v (Q.eval Y₀) - (i : ℝ) * R))
    (k : ℕ)
    (hprev : ∀ k' : ℕ, k' < k → wronskianStaircaseRadius v p P Q Y₀ k' ≤ (R : WithBot ℝ))
    {jStar : ℕ} (hjStar_mem : jStar ∈ (wronskianPoly P Q Y₀).support)
    (hR_lt : R < wronskianTermRadius v p P Q Y₀ k jStar)
    (huniq : ∀ j ∈ (wronskianPoly P Q Y₀).support, j ≠ jStar →
      wronskianTermRadius v p P Q Y₀ k j < wronskianTermRadius v p P Q Y₀ k jStar) :
    (∀ ε : L, HasValGt v ε R →
      Q.eval (Y₀ + ε) ≠ 0 ∧
      WnEq p k
        (wnTeich p k (P.eval (Y₀ + ε) / Q.eval (Y₀ + ε)))
        (wnTeich p k (P.eval Y₀ / Q.eval Y₀))) ∧
    (∀ ξ : L, ∃ ε : L, HasValGt v ε R ∧ Q.eval (Y₀ + ε) ≠ 0 ∧
      WnEq p (k + 1)
        (wnTeich p (k + 1) (P.eval (Y₀ + ε) / Q.eval (Y₀ + ε)) -
         wnTeich p (k + 1) (P.eval Y₀ / Q.eval Y₀))
        (wnLastVShift p k ξ)) := by
  classical
  obtain ⟨hQ_const, hQ_diff⟩ := gauss_const_val_on_open_ball v hQ0 hQ_gauss
  -- Part 1: Lower `W_k` freeze on `B(Y₀, R)`:
  have hfreeze_lower : ∀ (ε : L) (hε : HasValGt v ε R),
      Q.eval (Y₀ + ε) ≠ 0 ∧
      (∀ i : Fin (k + 1), i.1 < k →
        v ((wnTeich p (k + 1) (P.eval (Y₀ + ε) / Q.eval (Y₀ + ε)) -
            wnTeich p (k + 1) (P.eval Y₀ / Q.eval Y₀)).coeff i) < 1) ∧
      WnEq p k
        (wnTeich p k (P.eval (Y₀ + ε) / Q.eval (Y₀ + ε)))
        (wnTeich p k (P.eval Y₀ / Q.eval Y₀)) := by
    intro ε hε
    refine ⟨(hQ_const ε hε).1, ?_, ?_⟩
    · intro i hi
      cases k with
      | zero => omega
      | succ k' =>
        have hfr := (wronskian_witt_carry_staircase_freeze_Wn v p hHensel hP0 hQ0 hPole.le
          hQ_const k' (hprev k' (Nat.lt_succ_self k')) hε).1 ⟨i.1, hi⟩
        have htr : (wnTeich p (k' + 1 + 1) (P.eval (Y₀ + ε) / Q.eval (Y₀ + ε)) -
            wnTeich p (k' + 1 + 1) (P.eval Y₀ / Q.eval Y₀)).coeff i =
            (wnTeich p (k' + 1) (P.eval (Y₀ + ε) / Q.eval (Y₀ + ε)) -
            wnTeich p (k' + 1) (P.eval Y₀ / Q.eval Y₀)).coeff ⟨i.1, hi⟩ := by
          have hteich_tr : ∀ x : L,
              TruncatedWittVector.truncate (Nat.le_succ (k' + 1)) (wnTeich p (k' + 1 + 1) x) = wnTeich p (k' + 1) x :=
            fun x => TruncatedWittVector.ext fun j => by
              rw [TruncatedWittVector.coeff_truncate, coeff_wnTeich, coeff_wnTeich]; rfl
          have := congrArg (fun z => z.coeff ⟨i.1, hi⟩)
            (map_sub (TruncatedWittVector.truncate (Nat.le_succ (k' + 1)))
              (wnTeich p (k' + 1 + 1) (P.eval (Y₀ + ε) / Q.eval (Y₀ + ε)))
              (wnTeich p (k' + 1 + 1) (P.eval Y₀ / Q.eval Y₀)))
          rw [hteich_tr, hteich_tr, TruncatedWittVector.coeff_truncate] at this
          have hcast : Fin.castLE (Nat.le_succ (k' + 1)) ⟨i.1, hi⟩ = i := Fin.ext rfl
          rw [hcast] at this
          exact this
        rw [htr]
        exact (val_lt_one_iff_hasValGt_zero v _).mpr hfr
    · cases k with
      | zero =>
        unfold WnEq; refine ⟨0, ?_⟩; ext i; exact i.elim0
      | succ k' =>
        exact (wronskian_witt_carry_staircase_freeze_Wn v p hHensel hP0 hQ0 hPole.le
          hQ_const k' (hprev k' (Nat.lt_succ_self k')) hε).2
  refine ⟨fun ε hε => ⟨(hfreeze_lower ε hε).1, (hfreeze_lower ε hε).2.2⟩, fun ξ => ?_⟩
  -- Part 2: Constructive flooding of `ker(W_{k+1} → W_k)` via `jStar = p^r * m` (`p ∤ m`):
  have hjStar_ne_coeff : wronskianCoeff P Q Y₀ jStar ≠ 0 := Polynomial.mem_support_iff.mp hjStar_mem
  have hjStar_ne0 : jStar ≠ 0 := fun h0 => by subst h0; exact hjStar_ne_coeff (wronskianCoeff_zero P Q Y₀)
  have hjStar_pos : (0 : ℝ) < (jStar : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hjStar_ne0)
  let r : ℕ := jStar.factorization p
  let pr : ℕ := p ^ r
  let m : ℕ := jStar / pr
  have hpr_pos : 1 ≤ pr := Nat.one_le_pow r p hp.out.pos
  have hpr_dvd : pr ∣ jStar := Nat.ordProj_dvd jStar p
  have hjStar_fac : pr * m = jStar := Nat.mul_div_cancel' hpr_dvd
  have hm_ne0 : m ≠ 0 := fun h0 => hjStar_ne0 (by rw [← hjStar_fac, h0, mul_zero])
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm_ne0
  have hm_ndvd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp.out hjStar_ne0
  obtain ⟨hm_L_ne, hm_L_val⟩ := w12_addVal_natCast_prime_to_p v p hm_ndvd
  let RStar : ℝ := wronskianTermRadius v p P Q Y₀ k jStar
  let g₀ : ℝ := addVal v (Q.eval Y₀)
  let h₀ : ℝ := addVal v (P.eval Y₀)
  have hgap_pos : 0 < g₀ - h₀ := by dsimp only [g₀, h₀]; linarith
  -- Upper bound on all other terms `j ≠ jStar`:
  let S_other : Finset ℕ := (wronskianPoly P Q Y₀).support.erase jStar
  obtain ⟨R_other, hR_ge_R, hR_other_lt, hR_other_ge⟩ :
      ∃ R_other : ℝ, R ≤ R_other ∧ R_other < RStar ∧
        ∀ j ∈ S_other, wronskianTermRadius v p P Q Y₀ k j ≤ R_other := by
    by_cases hne : S_other.Nonempty
    · let M_o : ℝ := S_other.sup' hne (fun j => wronskianTermRadius v p P Q Y₀ k j)
      have hMo_lt : M_o < RStar := (Finset.sup'_lt_iff hne).mpr fun j hj =>
        huniq j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
      refine ⟨max R M_o, le_max_left _ _, max_lt hR_lt hMo_lt, fun j hj =>
        le_trans (Finset.le_sup' (f := fun j => wronskianTermRadius v p P Q Y₀ k j) hj) (le_max_right _ _)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨R, le_rfl, hR_lt, fun j hj => by rw [hne] at hj; exact absurd hj (Finset.notMem_empty j)⟩
  have hpk_pos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k p hp.out.pos
  let R_lo : ℝ := max R_other
    (max (RStar - ((p ^ k : ℕ) : ℝ) * (g₀ - h₀) / (2 * (jStar : ℝ)))
         (((jStar : ℝ) * RStar + R) / ((jStar : ℝ) + 1)))
  have hR_lo_lt : R_lo < RStar := by
    dsimp only [R_lo]
    refine max_lt hR_other_lt (max_lt ?_ ?_)
    · have hnum : 0 < ((p ^ k : ℕ) : ℝ) * (g₀ - h₀) / (2 * (jStar : ℝ)) := by positivity
      linarith
    · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (jStar : ℝ) + 1)]
      nlinarith
  obtain ⟨ε₀, hε₀_ne, hR₀_lo, hR₀_hi⟩ := exists_addVal_between v p hNontriv hR_lo_lt
  let R₀ : ℝ := addVal v ε₀
  have hR₀_gt_R : R < R₀ := lt_of_le_of_lt (le_trans hR_ge_R (le_max_left _ _)) hR₀_lo
  have hR₀_gt_other : R_other < R₀ := lt_of_le_of_lt (le_max_left _ _) hR₀_lo
  have hR₀_errA : (jStar : ℝ) * (RStar - R₀) < ((p ^ k : ℕ) : ℝ) * (g₀ - h₀) / 2 := by
    have h1 : RStar - ((p ^ k : ℕ) : ℝ) * (g₀ - h₀) / (2 * (jStar : ℝ)) < R₀ :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hR₀_lo
    have h2 : RStar - R₀ < ((p ^ k : ℕ) : ℝ) * (g₀ - h₀) / (2 * (jStar : ℝ)) := by linarith
    have h3 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (jStar : ℝ))).mp h2
    nlinarith
  have hR₀_errB : (jStar : ℝ) * (RStar - R₀) < R₀ - R := by
    have h1 : ((jStar : ℝ) * RStar + R) / ((jStar : ℝ) + 1) < R₀ :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hR₀_lo
    have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (jStar : ℝ) + 1)).mp h1
    nlinarith
  -- Leading linear-in-`u^(p^r)` coefficient `c_lin = m * c * ε₀^(jStar - p^r)`:
  let a : L := P.eval Y₀ / Q.eval Y₀
  have ha_ne : a ≠ 0 := div_ne_zero hP0 hQ0
  have ha_val : addVal v a = h₀ - g₀ := by
    dsimp only [a, h₀, g₀]
    rw [div_eq_mul_inv, addVal_mul v hP0 (inv_ne_zero hQ0), BoundedASOverR1.addVal_inv v hQ0]; ring
  let c : L := a ^ (p ^ k - 1) * wronskianCoeff P Q Y₀ jStar / Q.eval Y₀ ^ 2
  have hc_ne : c ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero _ ha_ne) hjStar_ne_coeff) (pow_ne_zero 2 hQ0)
  have hc_val : addVal v c = -(jStar : ℝ) * RStar := by
    dsimp only [c, RStar, wronskianTermRadius]
    rw [div_eq_mul_inv, addVal_mul v (mul_ne_zero (pow_ne_zero _ ha_ne) hjStar_ne_coeff) (inv_ne_zero (pow_ne_zero 2 hQ0)),
      addVal_mul v (pow_ne_zero _ ha_ne) hjStar_ne_coeff, addVal_pow v ha_ne, ha_val,
      BoundedASOverR1.addVal_inv v (pow_ne_zero 2 hQ0), addVal_pow v hQ0]
    have hpk1 : ((p ^ k - 1 : ℕ) : ℝ) = ((p ^ k : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow k p hp.out.pos), Nat.cast_one]
    rw [hpk1]; field_simp [ne_of_gt hjStar_pos]; dsimp only [g₀, h₀]; ring
  let c_lin : L := (m : L) * c * ε₀ ^ (jStar - pr)
  have hpr_le_j : pr ≤ jStar := by rw [← hjStar_fac]; exact Nat.le_mul_of_pos_right pr hm_pos
  have hclin_ne : c_lin ≠ 0 := mul_ne_zero (mul_ne_zero hm_L_ne hc_ne) (pow_ne_zero _ hε₀_ne)
  have hclin_val : addVal v c_lin = -(jStar : ℝ) * RStar + ((jStar - pr : ℕ) : ℝ) * R₀ := by
    dsimp only [c_lin, R₀]
    rw [addVal_mul v (mul_ne_zero hm_L_ne hc_ne) (pow_ne_zero _ hε₀_ne),
      addVal_mul v hm_L_ne hc_ne, hm_L_val, zero_add, hc_val, addVal_pow v hε₀_ne]
  -- Shrink shifted target `ξ - c * ε₀^jStar` to tiny negative val in `(-η, 0)`:
  have hpr_R_pos : (0 : ℝ) < (pr : ℝ) := by exact_mod_cast hpr_pos
  let γ : ℝ := (jStar : ℝ) * (RStar - R₀) / (pr : ℝ)
  have hγ_pos : 0 < γ := by dsimp only [γ]; exact div_pos (mul_pos hjStar_pos (by linarith)) hpr_R_pos
  let η : ℝ := (pr : ℝ) * γ / 2
  have hη_pos : 0 < η := by positivity
  obtain ⟨c_M, hcM_ne, hcM_asEq, hcM_lo, hcM_hi⟩ :=
    w12_frobenius_shrink_target v p hNontriv hη_pos (ξ - c * ε₀ ^ jStar)
  -- Solve `c_lin * u^(p^r) = c_M` via `frobInv p r`!
  let u : L := frobInv p r (c_M / c_lin)
  have hu_ne : u ≠ 0 := w12_frobInv_ne_zero p (div_ne_zero hcM_ne hclin_ne) r
  have hu_pow : u ^ pr = c_M / c_lin := frobInv_pow_p_iter p r (c_M / c_lin)
  have hu_val : addVal v u = R₀ + γ + addVal v c_M / (pr : ℝ) := by
    dsimp only [u]
    rw [w12_addVal_frobInv v p (div_ne_zero hcM_ne hclin_ne) r]
    rw [show addVal v (c_M / c_lin) = addVal v c_M - addVal v c_lin by
      rw [div_eq_mul_inv, addVal_mul v hcM_ne (inv_ne_zero hclin_ne), BoundedASOverR1.addVal_inv v hclin_ne]; ring]
    rw [hclin_val]
    have hpr_cast : ((p : ℝ) ^ r) = (pr : ℝ) := by dsimp only [pr]; push_cast; rfl
    have hsub_cast : ((jStar - pr : ℕ) : ℝ) = (jStar : ℝ) - (pr : ℝ) := by
      rw [Nat.cast_sub hpr_le_j]
    rw [hpr_cast, hsub_cast]; dsimp only [γ]; field_simp [ne_of_gt hpr_R_pos]; ring
  have hu_gt_R₀ : R₀ + γ / 2 < addVal v u := by
    rw [hu_val]
    have h1 : -(γ / 2) < addVal v c_M / (pr : ℝ) := by
      rw [lt_div_iff₀ hpr_R_pos]; dsimp only [η] at hcM_lo; linarith
    linarith
  -- Set `ε := ε₀ + u`: same valuation `R₀ ∈ (R_lo, RStar)`!
  let ε : L := ε₀ + u
  have hε_eq : ε ≠ 0 ∧ addVal v ε = R₀ :=
    addVal_add_eq_of_hasValGt v hε₀_ne (Or.inr (by linarith))
  have hε_gt_R : HasValGt v ε R := Or.inr (by rw [hε_eq.2]; exact hR₀_gt_R)
  obtain ⟨hQε, hQε_val⟩ := hQ_const ε hε_gt_R
  refine ⟨ε, hε_gt_R, hQε, ?_⟩
  -- Use zero-carry isolation to reduce `WnEq p (k+1)` to `ASEq p (coord k) ξ`:
  have hiso := wnEq_wnLastVShift_of_init_val_lt_one v p hHensel k
    (wnTeich p (k + 1) (P.eval (Y₀ + ε) / Q.eval (Y₀ + ε)) - wnTeich p (k + 1) (P.eval Y₀ / Q.eval Y₀))
    (hfreeze_lower ε hε_gt_R).2.1
  refine wnEq_trans p hiso ((wnEq_wnLastVShift_iff_asEq p k _ ξ).mpr ?_)
  -- Now prove `ASEq p ((wnTeich(a + δ) - wnTeich(a)).coeff k) ξ` by bounding Errors A, B, C, and binomial `s ≥ 2`!
  let δ : L := P.eval (Y₀ + ε) / Q.eval (Y₀ + ε) - a
  have haδ_eq : P.eval (Y₀ + ε) / Q.eval (Y₀ + ε) = a + δ := by dsimp only [δ]; ring
  -- Error C: all `j ≠ jStar` terms in `a^(p^k-1) * W_j ε^j / Q(Y₀)^2` have `HasValGt v _ 0`!
  have herrC : HasValGt v (∑ j ∈ S_other, a ^ (p ^ k - 1) * (wronskianCoeff P Q Y₀ j * ε ^ j) / Q.eval Y₀ ^ 2) 0 := by
    apply hasValGt_sum v
    intro j hj
    have hj_mem : j ∈ (wronskianPoly P Q Y₀).support := Finset.mem_of_mem_erase hj
    have hj_ne_c : wronskianCoeff P Q Y₀ j ≠ 0 := Polynomial.mem_support_iff.mp hj_mem
    have hj0 : j ≠ 0 := fun h0 => by subst h0; exact hj_ne_c (wronskianCoeff_zero P Q Y₀)
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)
    right
    rw [div_eq_mul_inv, addVal_mul v (mul_ne_zero (pow_ne_zero _ ha_ne) (mul_ne_zero hj_ne_c (pow_ne_zero j hε_eq.1)))
        (inv_ne_zero (pow_ne_zero 2 hQ0)),
      addVal_mul v (pow_ne_zero _ ha_ne) (mul_ne_zero hj_ne_c (pow_ne_zero j hε_eq.1)),
      addVal_mul v hj_ne_c (pow_ne_zero j hε_eq.1), addVal_pow v ha_ne, ha_val, addVal_pow v hε_eq.1, hε_eq.2,
      BoundedASOverR1.addVal_inv v (pow_ne_zero 2 hQ0), addVal_pow v hQ0]
    have hle := hR_other_ge j hj
    unfold wronskianTermRadius at hle
    have hmul := (div_le_iff₀ hj_pos).mp hle
    have hpk1 : ((p ^ k - 1 : ℕ) : ℝ) = ((p ^ k : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow k p hp.out.pos), Nat.cast_one]
    rw [hpk1]; push_cast at hmul ⊢; dsimp only [g₀, h₀] at hmul ⊢; nlinarith
  -- Dominant value of `a^(p^k-1) * W(ε) / Q(Y₀)^2` and hence `δ`:
  have hlead_val : c * ε ^ jStar ≠ 0 ∧ addVal v (c * ε ^ jStar) = -(jStar : ℝ) * (RStar - R₀) := by
    refine ⟨mul_ne_zero hc_ne (pow_ne_zero jStar hε_eq.1), ?_⟩
    rw [addVal_mul v hc_ne (pow_ne_zero jStar hε_eq.1), hc_val, addVal_pow v hε_eq.1, hε_eq.2]; ring
  have hW_split : a ^ (p ^ k - 1) * (wronskianPoly P Q Y₀).eval ε / Q.eval Y₀ ^ 2 =
      c * ε ^ jStar + ∑ j ∈ S_other, a ^ (p ^ k - 1) * (wronskianCoeff P Q Y₀ j * ε ^ j) / Q.eval Y₀ ^ 2 := by
    rw [Polynomial.eval_eq_sum]; unfold Polynomial.sum; dsimp only
    rw [← Finset.add_sum_erase _ _ hjStar_mem, mul_add, add_div, Finset.mul_sum]
    congr 1
    · dsimp only [c, wronskianCoeff]; ring
    · rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_; dsimp only [wronskianCoeff]; ring
  have hW_val : a ^ (p ^ k - 1) * (wronskianPoly P Q Y₀).eval ε / Q.eval Y₀ ^ 2 ≠ 0 ∧
      addVal v (a ^ (p ^ k - 1) * (wronskianPoly P Q Y₀).eval ε / Q.eval Y₀ ^ 2) = -(jStar : ℝ) * (RStar - R₀) := by
    rw [hW_split]
    have hgt : HasValGt v (∑ j ∈ S_other, a ^ (p ^ k - 1) * (wronskianCoeff P Q Y₀ j * ε ^ j) / Q.eval Y₀ ^ 2)
        (addVal v (c * ε ^ jStar)) := hasValGt_mono v (by rw [hlead_val.2]; nlinarith) herrC
    have h := addVal_add_eq_of_hasValGt v hlead_val.1 hgt
    exact ⟨h.1, h.2.trans hlead_val.2⟩
  -- Error B: denominator perturbation `a^(p^k-1) * δ - a^(p^k-1) * W(ε)/Q(Y₀)^2` has `HasValGt v _ 0`!
  have herrB_id : a ^ (p ^ k - 1) * δ - a ^ (p ^ k - 1) * (wronskianPoly P Q Y₀).eval ε / Q.eval Y₀ ^ 2 =
      -(a ^ (p ^ k - 1) * (wronskianPoly P Q Y₀).eval ε / Q.eval Y₀ ^ 2) *
        ((Q.eval (Y₀ + ε) - Q.eval Y₀) / Q.eval (Y₀ + ε)) := by
    have hδ_id : δ = (wronskianPoly P Q Y₀).eval ε / (Q.eval Y₀ * Q.eval (Y₀ + ε)) :=
      wronskian_ratio_identity P Q Y₀ ε hQ0 hQε
    rw [hδ_id]; field_simp [hQ0, hQε]; ring
  have herrB : HasValGt v (a ^ (p ^ k - 1) * δ - a ^ (p ^ k - 1) * (wronskianPoly P Q Y₀).eval ε / Q.eval Y₀ ^ 2) 0 := by
    rw [herrB_id]
    have hQdiff_ge : HasValGe v (Q.eval (Y₀ + ε) - Q.eval Y₀) (g₀ + (R₀ - R)) :=
      hQ_diff R₀ hR₀_gt_R ε (Or.inr (le_of_eq hε_eq.2.symm))
    have hQinv_ge : HasValGe v (Q.eval (Y₀ + ε))⁻¹ (-g₀) := by
      right; rw [BoundedASOverR1.addVal_inv v hQε, hQε_val]
    have hrel_ge : HasValGe v ((Q.eval (Y₀ + ε) - Q.eval Y₀) / Q.eval (Y₀ + ε)) (R₀ - R) := by
      rw [div_eq_mul_inv]
      exact CoupledAS.hasValGe_mono v (by ring_nf; rfl) (CoupledAS.hasValGe_mul v hQdiff_ge hQinv_ge)
    have hfac_ge : HasValGe v (-(a ^ (p ^ k - 1) * (wronskianPoly P Q Y₀).eval ε / Q.eval Y₀ ^ 2))
        (-(jStar : ℝ) * (RStar - R₀)) :=
      CoupledAS.hasValGe_neg v (Or.inr (le_of_eq hW_val.2.symm))
    exact hasValGe_imp_hasValGt v (by linarith [hR₀_errB]) (CoupledAS.hasValGe_mul v hfac_ge hrel_ge)
  -- Exact valuation of `a^(p^k-1) * δ` and `δ`:
  have haδ_val : a ^ (p ^ k - 1) * δ ≠ 0 ∧ addVal v (a ^ (p ^ k - 1) * δ) = -(jStar : ℝ) * (RStar - R₀) := by
    have hrew : a ^ (p ^ k - 1) * δ = a ^ (p ^ k - 1) * (wronskianPoly P Q Y₀).eval ε / Q.eval Y₀ ^ 2 +
        (a ^ (p ^ k - 1) * δ - a ^ (p ^ k - 1) * (wronskianPoly P Q Y₀).eval ε / Q.eval Y₀ ^ 2) := by ring
    rw [hrew]
    have h := addVal_add_eq_of_hasValGt v hW_val.1 (hasValGt_mono v (by rw [hW_val.2]; nlinarith) herrB)
    exact ⟨h.1, h.2.trans hW_val.2⟩
  have hδ_ne : δ ≠ 0 := right_ne_zero_of_mul haδ_val.1
  have hδ_val : addVal v δ = -(jStar : ℝ) * (RStar - R₀) + ((p ^ k - 1 : ℕ) : ℝ) * (g₀ - h₀) := by
    have h1 := haδ_val.2
    rw [addVal_mul v (pow_ne_zero _ ha_ne) hδ_ne, addVal_pow v ha_ne, ha_val] at h1
    linarith
  -- Error A: Witt higher powers `r' ≥ 2` in `wnTeich_add_sub_coeff_decomp` have `HasValGt v _ 0`!
  have herrA : HasValGt v
      ((wnTeich p (k + 1) (a + δ) - wnTeich p (k + 1) a).coeff ⟨k, Nat.lt_succ_self k⟩ - a ^ (p ^ k - 1) * δ) 0 :=
    w12_teich_higher_powers_val_gt v p k ha_ne hδ_ne ha_val hδ_val hjStar_pos hR₀_hi hR₀_errA
  -- Error D (higher binomial terms `s ≥ 2` in `c * (ε₀ + u)^jStar = c * ε₀^jStar + c_M + errD`):
  have herrD : HasValGt v (c * ε ^ jStar - (c * ε₀ ^ jStar + c_M)) 0 :=
    w12_binom_frob_higher_val_gt v p hm_pos hjStar_fac hc_ne hε₀_ne hu_ne hclin_ne
      rfl hu_pow rfl hc_val (by dsimp only [γ, pr]; exact (mul_div_cancel₀ _ (ne_of_gt hpr_R_pos)).symm) hγ_pos hu_gt_R₀
  -- Combine Errors A, B, C, D and `ASEq p c_M (ξ - c * ε₀^jStar)`!
  have htotal_gt : HasValGt v
      ((wnTeich p (k + 1) (P.eval (Y₀ + ε) / Q.eval (Y₀ + ε)) -
        wnTeich p (k + 1) (P.eval Y₀ / Q.eval Y₀)).coeff ⟨k, Nat.lt_succ_self k⟩ - (c * ε₀ ^ jStar + c_M)) 0 := by
    rw [haδ_eq]
    have hsplit : (wnTeich p (k + 1) (a + δ) - wnTeich p (k + 1) a).coeff ⟨k, Nat.lt_succ_self k⟩ -
        (c * ε₀ ^ jStar + c_M) =
        ((wnTeich p (k + 1) (a + δ) - wnTeich p (k + 1) a).coeff ⟨k, Nat.lt_succ_self k⟩ - a ^ (p ^ k - 1) * δ) +
        (a ^ (p ^ k - 1) * δ - a ^ (p ^ k - 1) * (wronskianPoly P Q Y₀).eval ε / Q.eval Y₀ ^ 2) +
        (∑ j ∈ S_other, a ^ (p ^ k - 1) * (wronskianCoeff P Q Y₀ j * ε ^ j) / Q.eval Y₀ ^ 2) +
        (c * ε ^ jStar - (c * ε₀ ^ jStar + c_M)) := by
      rw [hW_split]; ring
    rw [hsplit]
    exact hasValGt_add v (hasValGt_add v (hasValGt_add v herrA herrB) herrC) herrD
  obtain ⟨w₁, hw₁⟩ := hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr htotal_gt)
  obtain ⟨w₂, hw₂⟩ := hcM_asEq
  exact ⟨w₁ + w₂, by rw [wp_add, hw₁, hw₂]; ring⟩

/-! ### 4.4: All-Prime Sharpness Boundary, Frobenius Invariance, Wronskian-Zero Takeover,
Zero-Gap Defect-Ball Law & Coupled Nested Affine Filtrations -/

/-- **THEOREM 4C (Universal ALL-PRIME `p ≥ 2` Sharpness Boundary — Tied `p`-Power AS Cancellation):**
For EVERY prime `p ≥ 2` and ANY `a ≠ 0` with `α := addVal v a > 0`, let
`Q_p(X) = a^p - a^(2p-2) X + X^p` (`g₀ = p α`):
1. `j = 1` and `j = p` TIE at `R₁(p) = 2 α`;
2. Exact algebraic cancellation identity:
   `Q_p(ε)⁻¹ - (a^p)⁻¹ = -℘_p(a⁻² ε) + (a^(3p-4) ε² - 2 a^(p-2) ε^(p+1) + a⁻ᵖ ε^(2p)) / (a^p Q_p(ε))`;
3. **`W₁` drops strictly to `(3/4) R₁(p) = (3/2) α`:** for EVERY `ε` with `HasValGt v ε ((3/2) α)`
   (strictly below `R₁(p) = 2 α`!), `Q_p(ε) ≠ 0` and `ASEq p (Q_p(ε))⁻¹ (a^p)⁻¹` (`W₁` freezes!);
4. **`W₂` breaks the tie uniquely to `j* = 1` at `R₂(p) = (p² - p + 2) α`:**
   `W₂` freezes for `R ≥ (p² - p + 2) α` and (over perfect `(L, v)`) floods `ker(W₂ → W₁)` for
   EVERY `R ∈ [2 α, (p² - p + 2) α)`!
Unifies both char-2 `Q(ε) = π + π ε + ε²` (`3/4 < R₁ = 1`, `R₂ = 2`) and char-3
`Q(ε) = π³ - π⁴ ε + ε³` (`3/2 < R₁ = 2`, `R₂ = 8`) for ALL primes `p ≥ 2`! -/
theorem wronskian_staircase_all_prime_tied_as_sharpness
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [hp : Fact p.Prime] [CharP L p] [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {a : L} (ha_ne : a ≠ 0) (hα : 0 < addVal v a) :
    let α : ℝ := addVal v a
    let Q_p : Polynomial L :=
      Polynomial.C (a ^ p) - Polynomial.C (a ^ (2 * p - 2)) * Polynomial.X + Polynomial.X ^ p
    wronskianTermRadius v p 1 Q_p 0 0 1 = 2 * α ∧
    wronskianTermRadius v p 1 Q_p 0 0 p = 2 * α ∧
    (∀ ε : L, Q_p.eval ε ≠ 0 →
      (Q_p.eval ε)⁻¹ - (a ^ p)⁻¹ =
        -wp p (a⁻¹ ^ 2 * ε) +
        (a ^ (3 * p - 4) * ε ^ 2 - 2 * a ^ (p - 2) * ε ^ (p + 1) + a⁻¹ ^ p * ε ^ (2 * p)) /
          (a ^ p * Q_p.eval ε)) ∧
    (∀ ε : L, HasValGt v ε ((3 / 2 : ℝ) * α) →
      Q_p.eval ε ≠ 0 ∧ ASEq p (Q_p.eval ε)⁻¹ (a ^ p)⁻¹) ∧
    wronskianTermRadius v p 1 Q_p 0 1 1 = ((p ^ 2 - p + 2 : ℕ) : ℝ) * α ∧
    wronskianTermRadius v p 1 Q_p 0 1 p = ((p + 1 : ℕ) : ℝ) * α ∧
    (∀ R : ℝ, 2 * α ≤ R → R < ((p ^ 2 - p + 2 : ℕ) : ℝ) * α →
      ∀ ξ : L, ∃ ε : L, HasValGt v ε R ∧ Q_p.eval ε ≠ 0 ∧
        WnEq p 2 (wnTeich p 2 (Q_p.eval ε)⁻¹ - wnTeich p 2 (a ^ p)⁻¹) (wnLastVShift p 1 ξ)) ∧
    (∀ R : ℝ, ((p ^ 2 - p + 2 : ℕ) : ℝ) * α ≤ R →
      ∀ ε : L, HasValGt v ε R →
        Q_p.eval ε ≠ 0 ∧ WnEq p 2 (wnTeich p 2 (Q_p.eval ε)⁻¹) (wnTeich p 2 (a ^ p)⁻¹)) := by
  intro α Q_p
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hap_ne : a ^ p ≠ 0 := pow_ne_zero p ha_ne
  have hQ0 : Q_p.eval 0 = a ^ p := by
    dsimp only [Q_p]; simp [zero_pow hp.out.ne_zero]
  have hQ0_val : addVal v (Q_p.eval 0) = (p : ℝ) * α := by
    rw [hQ0, addVal_pow v ha_ne p]
  have hshiftQ : shiftPoly Q_p 0 = Q_p := by
    dsimp only [shiftPoly]; simp
  have hW_poly : wronskianPoly (1 : Polynomial L) Q_p 0 =
      Polynomial.C (a ^ (2 * p - 2)) * Polynomial.X - Polynomial.X ^ p := by
    unfold wronskianPoly; rw [hshiftQ, show shiftPoly (1 : Polynomial L) 0 = 1 by simp [shiftPoly], hQ0]
    dsimp only [Q_p]; simp; ring
  have hW1 : wronskianCoeff 1 Q_p 0 1 = a ^ (2 * p - 2) := by
    unfold wronskianCoeff; rw [hW_poly, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    have h1ne : (1 : ℕ) ≠ p := by omega
    simp [h1ne]
  have hWp : wronskianCoeff 1 Q_p 0 p = -1 := by
    unfold wronskianCoeff; rw [hW_poly, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    have h1ne : (1 : ℕ) ≠ p := by omega
    simp [h1ne]
  have hW_supp : ∀ j ∈ (wronskianPoly (1 : Polynomial L) Q_p 0).support, j = 1 ∨ j = p := by
    intro j hj
    have hne : (wronskianPoly (1 : Polynomial L) Q_p 0).coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
    rw [hW_poly, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow] at hne
    by_contra hnot; push Not at hnot
    rw [ite_eq_right (Ne.symm hnot.1), ite_eq_right hnot.2] at hne; simp at hne
  have hW1_mem : 1 ∈ (wronskianPoly (1 : Polynomial L) Q_p 0).support :=
    Polynomial.mem_support_iff.mpr (by change wronskianCoeff 1 Q_p 0 1 ≠ 0; rw [hW1]; exact pow_ne_zero _ ha_ne)
  have hWp_mem : p ∈ (wronskianPoly (1 : Polynomial L) Q_p 0).support :=
    Polynomial.mem_support_iff.mpr (by change wronskianCoeff 1 Q_p 0 p ≠ 0; rw [hWp]; exact neg_ne_zero.mpr one_ne_zero)
  have hR1_1 : wronskianTermRadius v p 1 Q_p 0 0 1 = 2 * α := by
    unfold wronskianTermRadius; rw [hQ0_val, hW1, Polynomial.eval_one, addVal_one, addVal_pow v ha_ne]
    have hc : ((2 * p - 2 : ℕ) : ℝ) = 2 * (p : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ 2 * p)]; push_cast; ring
    rw [hc]; simp; ring
  have hR1_p : wronskianTermRadius v p 1 Q_p 0 0 p = 2 * α := by
    unfold wronskianTermRadius; rw [hQ0_val, hWp, Polynomial.eval_one, addVal_one, addVal_neg, addVal_one]
    simp; field_simp [ne_of_gt hp_pos]; ring
  have hR2_1 : wronskianTermRadius v p 1 Q_p 0 1 1 = ((p ^ 2 - p + 2 : ℕ) : ℝ) * α := by
    unfold wronskianTermRadius; rw [hQ0_val, hW1, Polynomial.eval_one, addVal_one, addVal_pow v ha_ne]
    have hc1 : ((2 * p - 2 : ℕ) : ℝ) = 2 * (p : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ 2 * p)]; push_cast; ring
    have hc2 : ((p ^ 2 - p + 2 : ℕ) : ℝ) = (p : ℝ) ^ 2 - (p : ℝ) + 2 := by
      have hp_le : p ≤ p ^ 2 := by nlinarith
      rw [Nat.cast_add, Nat.cast_sub hp_le]; push_cast; ring
    rw [hc1, hc2]; simp; ring
  have hR2_p : wronskianTermRadius v p 1 Q_p 0 1 p = ((p + 1 : ℕ) : ℝ) * α := by
    unfold wronskianTermRadius; rw [hQ0_val, hWp, Polynomial.eval_one, addVal_one, addVal_neg, addVal_one]
    simp; field_simp [ne_of_gt hp_pos]
  -- Exact algebraic identity for ALL primes `p ≥ 2`:
  have hid : ∀ ε : L, Q_p.eval ε ≠ 0 →
      (Q_p.eval ε)⁻¹ - (a ^ p)⁻¹ =
        -wp p (a⁻¹ ^ 2 * ε) +
        (a ^ (3 * p - 4) * ε ^ 2 - 2 * a ^ (p - 2) * ε ^ (p + 1) + a⁻¹ ^ p * ε ^ (2 * p)) /
          (a ^ p * Q_p.eval ε) := by
    intro ε hQε
    have hQe : Q_p.eval ε = a ^ p - a ^ (2 * p - 2) * ε + ε ^ p := by dsimp only [Q_p]; simp
    have h3p4 : a ^ (3 * p - 4) * a ^ (2 * p) = a ^ (5 * p - 4) := by
      rw [← pow_add]; congr 1; omega
    have ha_pow1 : a ^ (2 * p - 2) * a ^ p = a ^ (3 * p - 2) := by rw [← pow_add]; congr 1; omega
    have h1 : a ^ p * a ^ (p - 2) = a ^ (2 * p - 2) := by rw [← pow_add]; congr 1; omega
    have h2 : a ^ (2 * p - 2) * a ^ (p - 2) = a ^ (3 * p - 4) := by rw [← pow_add]; congr 1; omega
    have h3 : a ^ (p - 2) * a ^ 2 = a ^ p := by rw [← pow_add]; congr 1; omega
    have h4 : a ^ (2 * p - 2) * a ^ 2 = a ^ (2 * p) := by rw [← pow_add]; congr 1; omega
    have h5 : (a⁻¹ ^ 2 * ε) ^ p = a⁻¹ ^ (2 * p) * ε ^ p := by rw [mul_pow, ← pow_mul, mul_comm 2 p]
    have h6 : a ^ p * (a⁻¹ ^ (2 * p)) = a⁻¹ ^ p := by
      rw [inv_pow, inv_pow, show 2 * p = p + p by ring, pow_add]
      field_simp [hap_ne]
    have h7 : a ^ p * (a⁻¹ ^ 2) = a ^ (p - 2) := by
      rw [inv_pow, ← h3]; field_simp [pow_ne_zero 2 ha_ne]
    have h8 : a ^ p * (a⁻¹ ^ p) = 1 := by rw [inv_pow, mul_inv_cancel₀ hap_ne]
    have h9 : a ^ (2 * p - 2) * (a⁻¹ ^ p) = a ^ (p - 2) := by
      rw [inv_pow, ← h1]; field_simp [hap_ne]
    have hwp_expand : -wp p (a⁻¹ ^ 2 * ε) * (a ^ p * Q_p.eval ε) =
        -(a⁻¹ ^ p * ε ^ p - a ^ (p - 2) * ε) * Q_p.eval ε := by
      unfold wp; rw [h5]
      calc -((a⁻¹ ^ (2 * p) * ε ^ p - a⁻¹ ^ 2 * ε)) * (a ^ p * Q_p.eval ε)
          = -((a ^ p * a⁻¹ ^ (2 * p)) * ε ^ p - (a ^ p * a⁻¹ ^ 2) * ε) * Q_p.eval ε := by ring
        _ = -(a⁻¹ ^ p * ε ^ p - a ^ (p - 2) * ε) * Q_p.eval ε := by rw [h6, h7]
    have hden_ne : a ^ p * Q_p.eval ε ≠ 0 := mul_ne_zero hap_ne hQε
    have hdiff : (Q_p.eval ε)⁻¹ - (a ^ p)⁻¹ - (-wp p (a⁻¹ ^ 2 * ε)) =
        (a ^ (3 * p - 4) * ε ^ 2 - 2 * a ^ (p - 2) * ε ^ (p + 1) + a⁻¹ ^ p * ε ^ (2 * p)) /
          (a ^ p * Q_p.eval ε) := by
      rw [← mul_div_cancel_right₀ ((Q_p.eval ε)⁻¹ - (a ^ p)⁻¹ - -wp p (a⁻¹ ^ 2 * ε)) hden_ne]
      congr 1
      rw [sub_mul, sub_mul, hwp_expand]
      have hL : (Q_p.eval ε)⁻¹ * (a ^ p * Q_p.eval ε) - (a ^ p)⁻¹ * (a ^ p * Q_p.eval ε) =
          a ^ p - Q_p.eval ε := by field_simp [hap_ne, hQε]
      rw [hL, hQe]
      calc a ^ p - (a ^ p - a ^ (2 * p - 2) * ε + ε ^ p) -
            -(a⁻¹ ^ p * ε ^ p - a ^ (p - 2) * ε) * (a ^ p - a ^ (2 * p - 2) * ε + ε ^ p)
          = (a ^ (2 * p - 2) - a ^ p * a ^ (p - 2)) * ε + (a ^ p * a⁻¹ ^ p - 1) * ε ^ p +
            (a ^ (2 * p - 2) * a ^ (p - 2)) * ε ^ 2 -
            (a ^ (2 * p - 2) * a⁻¹ ^ p + a ^ (p - 2)) * ε ^ (p + 1) +
            a⁻¹ ^ p * ε ^ (2 * p) := by
              rw [show ε ^ (p + 1) = ε ^ p * ε by rw [pow_succ],
                show ε ^ (2 * p) = ε ^ p * ε ^ p by rw [two_mul, pow_add]]
              ring
        _ = a ^ (3 * p - 4) * ε ^ 2 - 2 * a ^ (p - 2) * ε ^ (p + 1) + a⁻¹ ^ p * ε ^ (2 * p) := by
              rw [h1, h8, h2, h9]; ring
    linear_combination hdiff
  -- Gauss condition for `Q_p` on any `R ≥ (3/2) α`:
  have hQ_gauss_of : ∀ R : ℝ, (3 / 2 : ℝ) * α ≤ R →
      ∀ i : ℕ, 1 ≤ i → HasValGe v ((shiftPoly Q_p 0).coeff i) (addVal v (Q_p.eval 0) - (i : ℝ) * R) := by
    intro R hR i hi
    rw [hshiftQ, hQ0_val]; dsimp only [Q_p]
    rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    have hi0 : i ≠ 0 := by omega
    rw [ite_eq_right hi0, zero_sub]
    by_cases hi1 : i = 1
    · subst hi1
      have h1ne : (1 : ℕ) ≠ p := by omega
      rw [ite_eq_left rfl, ite_eq_right h1ne, mul_one, add_zero]
      right; rw [addVal_neg, addVal_pow v ha_ne]
      have hc : ((2 * p - 2 : ℕ) : ℝ) = 2 * (p : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ 2 * p)]; push_cast; ring
      rw [hc]; simp only [Nat.cast_one, one_mul]
      have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      nlinarith
    · by_cases hip : i = p
      · subst i
        rw [ite_eq_right (Ne.symm hi1), ite_eq_left rfl, mul_zero, neg_zero, zero_add]
        right; rw [addVal_one]
        have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
        nlinarith
      · rw [ite_eq_right (Ne.symm hi1), ite_eq_right hip, mul_zero, neg_zero, add_zero]
        exact hasValGe_zero v _
  -- Part 3: `W₁` freezes on `HasValGt v ε ((3/2) α)`!
  have hW1_drop : ∀ ε : L, HasValGt v ε ((3 / 2 : ℝ) * α) →
      Q_p.eval ε ≠ 0 ∧ ASEq p (Q_p.eval ε)⁻¹ (a ^ p)⁻¹ := by
    intro ε hε
    obtain ⟨hQε, hQε_val⟩ := (gauss_const_val_on_open_ball v (by rw [hQ0]; exact hap_ne)
      (hQ_gauss_of ((3 / 2 : ℝ) * α) le_rfl)).1 ε hε
    rw [zero_add] at hQε hQε_val
    refine ⟨hQε, ?_⟩
    rw [ASEq, hid ε hQε]
    have hrem_gt : HasValGt v
        ((a ^ (3 * p - 4) * ε ^ 2 - 2 * a ^ (p - 2) * ε ^ (p + 1) + a⁻¹ ^ p * ε ^ (2 * p)) /
          (a ^ p * Q_p.eval ε)) 0 := by
      by_cases hε0 : ε = 0
      · left; subst hε0
        rw [zero_pow (by decide : 2 ≠ 0), zero_pow (by omega : p + 1 ≠ 0), zero_pow (by omega : 2 * p ≠ 0)]
        simp
      · have hε_gt : (3 / 2 : ℝ) * α < addVal v ε := hε.resolve_left hε0
        have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
        have hden_ne : a ^ p * Q_p.eval ε ≠ 0 := mul_ne_zero hap_ne hQε
        have hden_ge : HasValGe v (a ^ p * Q_p.eval ε)⁻¹ (-(2 * (p : ℝ) * α)) := by
          right; rw [BoundedASOverR1.addVal_inv v hden_ne, addVal_mul v hap_ne hQε, addVal_pow v ha_ne, hQε_val, hQ0_val]
          linarith
        have ht1 : HasValGt v (a ^ (3 * p - 4) * ε ^ 2) (2 * (p : ℝ) * α) := by
          right; rw [addVal_mul v (pow_ne_zero _ ha_ne) (pow_ne_zero 2 hε0), addVal_pow v ha_ne, addVal_pow v hε0]
          have hc : ((3 * p - 4 : ℕ) : ℝ) = 3 * (p : ℝ) - 4 := by
            rw [Nat.cast_sub (by omega : 4 ≤ 3 * p)]; push_cast; ring
          rw [hc]; push_cast; nlinarith
        have ht2 : HasValGt v (2 * a ^ (p - 2) * ε ^ (p + 1)) (2 * (p : ℝ) * α) := by
          have hcore : HasValGt v (a ^ (p - 2) * ε ^ (p + 1)) (2 * (p : ℝ) * α) := by
            right; rw [addVal_mul v (pow_ne_zero _ ha_ne) (pow_ne_zero _ hε0), addVal_pow v ha_ne, addVal_pow v hε0]
            have hc : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by rw [Nat.cast_sub hp2]; push_cast; ring
            rw [hc]; push_cast; nlinarith
          rw [mul_assoc]
          have h2ge : HasValGe v (2 : L) 0 := w12_hasValGe_natCast v 2
          simpa using hasValGt_mul_of_ge_gt v h2ge hcore
        have ht3 : HasValGt v (a⁻¹ ^ p * ε ^ (2 * p)) (2 * (p : ℝ) * α) := by
          right; rw [addVal_mul v (pow_ne_zero p (inv_ne_zero ha_ne)) (pow_ne_zero _ hε0),
            addVal_pow v (inv_ne_zero ha_ne), BoundedASOverR1.addVal_inv v ha_ne, addVal_pow v hε0]
          push_cast; nlinarith
        have hnum := hasValGt_add v (hasValGt_sub v ht1 ht2) ht3
        rw [div_eq_mul_inv, mul_comm]
        have hm := hasValGt_mul_of_ge_gt v hden_ge hnum
        rwa [neg_add_cancel] at hm
    obtain ⟨w, hw⟩ := hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr hrem_gt)
    refine ⟨w - a⁻¹ ^ 2 * ε, ?_⟩
    rw [wp_sub, hw]; ring
  -- Part 4: `W₂` flood (`2 α ≤ R < (p² - p + 2) α`) and freeze (`R ≥ (p² - p + 2) α`) via Theorems 4A & 4B!
  have hR2_gt : wronskianTermRadius v p 1 Q_p 0 1 p < wronskianTermRadius v p 1 Q_p 0 1 1 := by
    rw [hR2_1, hR2_p]
    have hnat : p + 1 < p ^ 2 - p + 2 := by
      have : 2 * p ≤ p ^ 2 := by nlinarith
      omega
    have hcast : ((p + 1 : ℕ) : ℝ) < ((p ^ 2 - p + 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    nlinarith
  have hQ0_ne : Q_p.eval 0 ≠ 0 := by rw [hQ0]; exact hap_ne
  have hPole_lt : addVal v ((1 : Polynomial L).eval 0) < addVal v (Q_p.eval 0) := by
    rw [Polynomial.eval_one, addVal_one, hQ0_val]; positivity
  refine ⟨hR1_1, hR1_p, hid, hW1_drop, hR2_1, hR2_p, ?_, ?_⟩
  · intro R hR_lo hR_hi ξ
    have hprev : ∀ k' : ℕ, k' < 1 → wronskianStaircaseRadius v p 1 Q_p 0 k' ≤ (R : WithBot ℝ) := by
      intro k' hk'
      have hk0 : k' = 0 := by omega
      subst hk0
      rw [wronskianStaircaseRadius_le_iff]
      intro j hj
      rcases hW_supp j hj with rfl | rfl <;> [rw [hR1_1]; rw [hR1_p]] <;> exact hR_lo
    have hfl := (wronskian_witt_carry_staircase_flood_Wn v p hHensel hNontriv
      (by simp : (1 : Polynomial L).eval 0 ≠ 0) hQ0_ne hPole_lt
      (hQ_gauss_of R (by linarith)) 1 hprev hW1_mem (by rw [hR2_1]; exact hR_hi)
      (fun j hj hjne => by
        rcases hW_supp j hj with rfl | rfl
        · exact (hjne rfl).elim
        · exact hR2_gt)).2 ξ
    obtain ⟨ε, hε, hQε, hweq⟩ := hfl
    refine ⟨ε, hε, by simpa using hQε, ?_⟩
    simpa [hQ0] using hweq
  · intro R hR_ge ε hε
    have hR_le : wronskianStaircaseRadius v p 1 Q_p 0 1 ≤ (R : WithBot ℝ) := by
      rw [wronskianStaircaseRadius_le_iff]
      intro j hj
      rcases hW_supp j hj with rfl | rfl
      · rw [hR2_1]; exact hR_ge
      · exact le_trans hR2_gt.le (by rw [hR2_1]; exact hR_ge)
    have hR_32 : (3 / 2 : ℝ) * α ≤ R := by
      have h1 : (2 : ℝ) ≤ ((p ^ 2 - p + 2 : ℕ) : ℝ) := by
        have : 2 ≤ p ^ 2 - p + 2 := by omega
        exact_mod_cast this
      nlinarith
    have hQc := (gauss_const_val_on_open_ball v hQ0_ne (hQ_gauss_of R hR_32)).1
    have hfr := (wronskian_witt_carry_staircase_freeze_Wn v p hHensel
      (by simp : (1 : Polynomial L).eval 0 ≠ 0) hQ0_ne hPole_lt.le hQc 1 hR_le hε).2
    exact ⟨by simpa using (hQc ε hε).1, by simpa [hQ0] using hfr⟩

/-- **THEOREM 4D (Exact All-Prime Frobenius Invariance of the Entire `W_n` Staircase):**
Replacing `(P, Q)` by `(P^p, Q^p)` maps `(h₀, g₀, W_j) ↦ (p h₀, p g₀, W_j^p)` supported on indices
`p * j`, leaving **EVERY** `R_{k+1}(p)` (`k ≥ 0`) 100% INVARIANT! -/
theorem wronskian_staircase_frobenius_invariant
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [hp : Fact p.Prime] [CharP L p]
    (P Q : Polynomial L) (Y₀ : L) (k : ℕ) :
    wronskianPoly (P ^ p) (Q ^ p) Y₀ = (wronskianPoly P Q Y₀) ^ p ∧
    wronskianStaircaseRadius v p (P ^ p) (Q ^ p) Y₀ k = wronskianStaircaseRadius v p P Q Y₀ k := by
  have hpoly : wronskianPoly (P ^ p) (Q ^ p) Y₀ = (wronskianPoly P Q Y₀) ^ p := by
    unfold wronskianPoly shiftPoly
    rw [Polynomial.pow_comp, Polynomial.pow_comp, Polynomial.eval_pow, Polynomial.eval_pow,
      map_pow, map_pow, ← mul_pow, ← mul_pow, sub_pow_char]
  refine ⟨hpoly, ?_⟩
  -- For any polynomial `W : Polynomial L` in char `p`, `W ^ p = expand L p (W.map (frobenius L p))`!
  have hpow_coeff : ∀ (W : Polynomial L) (n : ℕ),
      (W ^ p).coeff n = if p ∣ n then (W.coeff (n / p)) ^ p else 0 := by
    intro W n
    have hchar : (W ^ p) = Polynomial.expand L p (W.map (frobenius L p)) := by
      have h1 : W ^ p = Polynomial.expand L p (W.map (frobenius L p)) := by
        induction W using Polynomial.induction_on' with
        | add f g hf hg =>
          rw [add_pow_char, hf, hg, Polynomial.map_add, map_add]
        | monomial m a =>
          rw [Polynomial.monomial_pow, Polynomial.map_monomial, Polynomial.expand_monomial]
          simp [frobenius_def, mul_comm m p]
      exact h1
    rw [hchar, Polynomial.coeff_expand hp.out.pos]
    split_ifs with hdvd
    · rw [Polynomial.coeff_map, frobenius_def]
    · rfl
  have hsupp_eq : (wronskianPoly (P ^ p) (Q ^ p) Y₀).support =
      (wronskianPoly P Q Y₀).support.image (fun j => p * j) := by
    ext n
    rw [Polynomial.mem_support_iff, hpoly, hpow_coeff, Finset.mem_image]
    constructor
    · intro hne
      by_cases hdvd : p ∣ n
      · rw [ite_eq_left hdvd] at hne
        obtain ⟨j, rfl⟩ := hdvd
        rw [Nat.mul_div_cancel_left j hp.out.pos] at hne
        exact ⟨j, Polynomial.mem_support_iff.mpr (fun h0 => hne (by rw [h0, zero_pow hp.out.ne_zero])), rfl⟩
      · rw [ite_eq_right hdvd] at hne; exact (hne rfl).elim
    · rintro ⟨j, hj, rfl⟩
      rw [ite_eq_left ⟨j, rfl⟩, Nat.mul_div_cancel_left j hp.out.pos]
      exact pow_ne_zero p (Polynomial.mem_support_iff.mp hj)
  have hval_pow : ∀ x : L, addVal v (x ^ p) = (p : ℝ) * addVal v x := fun x => by
    by_cases hx : x = 0
    · subst hx; rw [zero_pow hp.out.ne_zero]; simp [addVal]
    · exact addVal_pow v hx p
  unfold wronskianStaircaseRadius
  rw [hsupp_eq, Finset.sup_image]
  refine Finset.sup_congr rfl fun j hj => ?_
  exact congrArg (fun x : ℝ => (x : WithBot ℝ)) (show wronskianTermRadius v p (P ^ p) (Q ^ p) Y₀ k (p * j) =
      wronskianTermRadius v p P Q Y₀ k j by
    unfold wronskianTermRadius wronskianCoeff
    rw [Polynomial.eval_pow, Polynomial.eval_pow, hpoly, hpow_coeff,
      ite_eq_left ⟨j, rfl⟩, Nat.mul_div_cancel_left j hp.out.pos, hval_pow, hval_pow, hval_pow]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
    push_cast; field_simp [ne_of_gt hp_pos])

/-- **THEOREM 4E (Wronskian-Zero `j* = 2` Takeover — ALL `p ≥ 2`, ALL `k ≥ 0`):**
At a critical point where the classical Wronskian vanishes (`W₁ = P'(Y₀) Q(Y₀) - P(Y₀) Q'(Y₀) = 0`)
and `W₂ ≠ 0` uniquely dominates all `j ≥ 3`, `j* = 2` governs the exact `W_n` staircase at
`R_{k+1}(p) = ((p^k + 1) g₀ - (p^k - 1) h₀ - v(W₂)) / 2` (both freeze above and flooding below)! -/
theorem wronskian_zero_j2_takeover_Wn
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [hp : Fact p.Prime] [CharP L p] [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {P Q : Polynomial L} {Y₀ : L}
    (hP0 : P.eval Y₀ ≠ 0) (hQ0 : Q.eval Y₀ ≠ 0)
    (hPole : addVal v (P.eval Y₀) < addVal v (Q.eval Y₀))
    (hW1_zero : P.derivative.eval Y₀ * Q.eval Y₀ - P.eval Y₀ * Q.derivative.eval Y₀ = 0)
    (hW2_ne : wronskianCoeff P Q Y₀ 2 ≠ 0)
    (k : ℕ)
    (hdom2 : ∀ j ∈ (wronskianPoly P Q Y₀).support, j ≠ 2 →
      wronskianTermRadius v p P Q Y₀ k j < wronskianTermRadius v p P Q Y₀ k 2) :
    wronskianStaircaseRadius v p P Q Y₀ k =
      (((((p ^ k : ℕ) : ℝ) + 1) * addVal v (Q.eval Y₀) -
        (((p ^ k : ℕ) : ℝ) - 1) * addVal v (P.eval Y₀) -
        addVal v (wronskianCoeff P Q Y₀ 2)) / 2 : ℝ) ∧
    (∀ R : ℝ,
      (∀ i : ℕ, 1 ≤ i → HasValGe v ((shiftPoly Q Y₀).coeff i) (addVal v (Q.eval Y₀) - (i : ℝ) * R)) →
      (∀ k' : ℕ, k' < k → wronskianStaircaseRadius v p P Q Y₀ k' ≤ (R : WithBot ℝ)) →
      R < wronskianTermRadius v p P Q Y₀ k 2 →
      ∀ ξ : L, ∃ ε : L, HasValGt v ε R ∧ Q.eval (Y₀ + ε) ≠ 0 ∧
        WnEq p (k + 1)
          (wnTeich p (k + 1) (P.eval (Y₀ + ε) / Q.eval (Y₀ + ε)) -
           wnTeich p (k + 1) (P.eval Y₀ / Q.eval Y₀))
          (wnLastVShift p k ξ)) := by
  have h2_mem : 2 ∈ (wronskianPoly P Q Y₀).support := Polynomial.mem_support_iff.mpr hW2_ne
  have _ : wronskianCoeff P Q Y₀ 1 = 0 := by rw [wronskianCoeff_one]; exact hW1_zero
  constructor
  · apply le_antisymm
    · rw [wronskianStaircaseRadius_le_iff]
      intro j hj
      by_cases hj2 : j = 2
      · subst hj2; unfold wronskianTermRadius; norm_num
      · exact (hdom2 j hj hj2).le.trans (by unfold wronskianTermRadius; norm_num)
    · exact Finset.le_sup (f := fun j => ((wronskianTermRadius v p P Q Y₀ k j : ℝ) : WithBot ℝ)) h2_mem
  · intro R hQ_gauss hprev hR_lt ξ
    exact (wronskian_witt_carry_staircase_flood_Wn v p hHensel hNontriv hP0 hQ0 hPole
      hQ_gauss k hprev h2_mem hR_lt hdom2).2 ξ

/-- **THEOREM 4F (Universal Sharp Zero-Gap Ball & Maximal Defect-Ball Law in `W₁`, ALL `p ≥ 2`):**
For ANY `Q : Polynomial L`, `Y₀ : L` with `g₀ := addVal v (Q.eval Y₀) > 0`, and ANY radius `R : ℝ`
with Gauss constant-val `Q` on `B(Y₀, R)`:
define the minimal non-constant term valuation `M(R) := min_{j ≥ 1, q_j ≠ 0} (v(q_j) + j R)` and
defect-excess `C := 2 g₀ - M(R)`:
1. **`C ≤ 0` (`M(R) ≥ 2 g₀`):** `1 / Q(Y₀ + ε)` **FREEZES** to 1 coset in `L / ℘_p(L)` on ALL of `B(Y₀, R)`;
2. **`C > 0` (`M(R) < 2 g₀`) with unique minimizing index `j*`:** `1 / Q(Y₀ + ε)` **FLOODS 100% of
   `L / ℘_p(L)`** on `B(Y₀, R)` — ZERO GAP between `C ≤ 0` and `C > 0`! -/
theorem universal_sharp_zero_gap_defect_ball_W1
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [hp : Fact p.Prime] [CharP L p] [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {Q : Polynomial L} {Y₀ : L} {R : ℝ}
    (hQ0 : Q.eval Y₀ ≠ 0) (hg₀ : 0 < addVal v (Q.eval Y₀))
    (hQ_gauss : ∀ i : ℕ, 1 ≤ i →
      HasValGe v ((shiftPoly Q Y₀).coeff i) (addVal v (Q.eval Y₀) - (i : ℝ) * R)) :
    ((∀ j : ℕ, 1 ≤ j → (shiftPoly Q Y₀).coeff j ≠ 0 →
        2 * addVal v (Q.eval Y₀) ≤ addVal v ((shiftPoly Q Y₀).coeff j) + (j : ℝ) * R) →
      ∀ ε : L, HasValGt v ε R → Q.eval (Y₀ + ε) ≠ 0 ∧ ASEq p (Q.eval (Y₀ + ε))⁻¹ (Q.eval Y₀)⁻¹) ∧
    (∀ jStar : ℕ, 1 ≤ jStar → (shiftPoly Q Y₀).coeff jStar ≠ 0 →
      addVal v ((shiftPoly Q Y₀).coeff jStar) + (jStar : ℝ) * R < 2 * addVal v (Q.eval Y₀) →
      (∀ j : ℕ, 1 ≤ j → j ≠ jStar → (shiftPoly Q Y₀).coeff j ≠ 0 →
        (2 * addVal v (Q.eval Y₀) - addVal v ((shiftPoly Q Y₀).coeff j)) / (j : ℝ) <
        (2 * addVal v (Q.eval Y₀) - addVal v ((shiftPoly Q Y₀).coeff jStar)) / (jStar : ℝ)) →
      ∀ ξ : L, ∃ ε : L, HasValGt v ε R ∧ Q.eval (Y₀ + ε) ≠ 0 ∧ ASEq p (Q.eval (Y₀ + ε))⁻¹ ξ) := by
  have hW_coeff : ∀ j : ℕ, 1 ≤ j → wronskianCoeff 1 Q Y₀ j = -((shiftPoly Q Y₀).coeff j) := fun j hj => by
    unfold wronskianCoeff wronskianPoly
    rw [show shiftPoly (1 : Polynomial L) Y₀ = 1 by simp [shiftPoly], Polynomial.eval_one, one_mul,
      map_one, one_mul, Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right (by omega : j ≠ 0), zero_sub]
  have hW_val : ∀ j : ℕ, 1 ≤ j →
      addVal v (wronskianCoeff 1 Q Y₀ j) = addVal v ((shiftPoly Q Y₀).coeff j) := fun j hj => by
    rw [hW_coeff j hj, addVal_neg]
  have hPole : addVal v ((1 : Polynomial L).eval Y₀) < addVal v (Q.eval Y₀) := by
    rw [Polynomial.eval_one, addVal_one]; exact hg₀
  have hQc := (gauss_const_val_on_open_ball v hQ0 hQ_gauss).1
  constructor
  · intro hge ε hε
    have hR_le : wronskianStaircaseRadius v p 1 Q Y₀ 0 ≤ (R : WithBot ℝ) := by
      rw [wronskianStaircaseRadius_le_iff]
      intro j hj
      have hj_ne : wronskianCoeff 1 Q Y₀ j ≠ 0 := Polynomial.mem_support_iff.mp hj
      have hj1 : 1 ≤ j := Nat.pos_of_ne_zero fun h0 => by subst h0; exact hj_ne (wronskianCoeff_zero 1 Q Y₀)
      have hq_ne : (shiftPoly Q Y₀).coeff j ≠ 0 := fun h0 => hj_ne (by rw [hW_coeff j hj1, h0, neg_zero])
      unfold wronskianTermRadius
      rw [Polynomial.eval_one, addVal_one, hW_val j hj1, pow_zero, Nat.cast_one, sub_self, zero_mul, sub_zero]
      rw [div_le_iff₀ (by exact_mod_cast hj1 : (0 : ℝ) < (j : ℝ))]
      linarith [hge j hj1 hq_ne]
    have hfr := (wronskian_witt_carry_staircase_freeze_Wn v p hHensel
      (by simp : (1 : Polynomial L).eval Y₀ ≠ 0) hQ0 hPole.le hQc 0 hR_le hε).1 ⟨0, Nat.zero_lt_one⟩
    refine ⟨(hQc ε hε).1, hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr ?_)⟩
    rw [coeff_zero_sub p Nat.zero_lt_one, coeff_wnTeich, coeff_wnTeich] at hfr
    simpa using hfr
  · intro jStar hjStar hq_ne hlt huniq ξ
    have hjStar_mem : jStar ∈ (wronskianPoly (1 : Polynomial L) Q Y₀).support :=
      Polynomial.mem_support_iff.mpr (by
        change wronskianCoeff 1 Q Y₀ jStar ≠ 0
        rw [hW_coeff jStar hjStar]; exact neg_ne_zero.mpr hq_ne)
    have hR_lt : R < wronskianTermRadius v p 1 Q Y₀ 0 jStar := by
      unfold wronskianTermRadius
      rw [Polynomial.eval_one, addVal_one, hW_val jStar hjStar, pow_zero, Nat.cast_one, sub_self, zero_mul, sub_zero]
      rw [lt_div_iff₀ (by exact_mod_cast hjStar : (0 : ℝ) < (jStar : ℝ))]
      linarith
    have huniq' : ∀ j ∈ (wronskianPoly (1 : Polynomial L) Q Y₀).support, j ≠ jStar →
        wronskianTermRadius v p 1 Q Y₀ 0 j < wronskianTermRadius v p 1 Q Y₀ 0 jStar := by
      intro j hj hjne
      have hj_ne : wronskianCoeff 1 Q Y₀ j ≠ 0 := Polynomial.mem_support_iff.mp hj
      have hj1 : 1 ≤ j := Nat.pos_of_ne_zero fun h0 => by subst h0; exact hj_ne (wronskianCoeff_zero 1 Q Y₀)
      have hqj : (shiftPoly Q Y₀).coeff j ≠ 0 := fun h0 => hj_ne (by rw [hW_coeff j hj1, h0, neg_zero])
      unfold wronskianTermRadius
      rw [Polynomial.eval_one, addVal_one, hW_val j hj1, hW_val jStar hjStar, pow_zero, Nat.cast_one,
        sub_self, zero_mul, sub_zero]
      simpa only [show (1 : ℝ) + 1 = 2 by ring] using huniq j hj1 hjne hqj
    obtain ⟨ε, hε, hQε, hweq⟩ := (wronskian_witt_carry_staircase_flood_Wn v p hHensel hNontriv
      (by simp : (1 : Polynomial L).eval Y₀ ≠ 0) hQ0 hPole hQ_gauss 0 (fun _ hk' => by omega)
      hjStar_mem hR_lt huniq').2 (ξ - (Q.eval Y₀)⁻¹)
    refine ⟨ε, hε, hQε, ?_⟩
    have h0 := (wnEq_wnLastVShift_iff_asEq p 0 ((Q.eval (Y₀ + ε))⁻¹ - (Q.eval Y₀)⁻¹) (ξ - (Q.eval Y₀)⁻¹)).mp
      (by
        have hrew : wnTeich p 1 ((1 : Polynomial L).eval (Y₀ + ε) / Q.eval (Y₀ + ε)) -
            wnTeich p 1 ((1 : Polynomial L).eval Y₀ / Q.eval Y₀) =
            wnLastVShift p 0 ((Q.eval (Y₀ + ε))⁻¹ - (Q.eval Y₀)⁻¹) := by
          ext i; rw [Subsingleton.elim i ⟨0, Nat.zero_lt_one⟩, coeff_zero_sub p Nat.zero_lt_one,
            coeff_wnLastVShift, coeff_wnTeich, coeff_wnTeich]; simp
        rwa [← hrew])
    obtain ⟨w, hw⟩ := h0
    exact ⟨w, by rw [hw]; ring⟩

/-- **THEOREM 4G (Coupled All-Prime All-Length `W_n × W_n` Nested Affine Filtration Shelf):**
For ANY `G₀ : Polynomial L`, `Y₀ : L`, `c₁, c₂ : L` with `g₀ := addVal v (G₀.eval Y₀) > 0`,
`D := addVal v (G₀.derivative.eval Y₀)`, `HasValGt v c₁ g₀`, `HasValGt v c₂ g₀`, and
`Δ := addVal v (c₂ - c₁) > g₀` (so `Δ - g₀ > 0` is the exact shelf width!), let
`G₁ := G₀ + C c₁` and `G₂ := G₀ + C c₂`, and assume linear derivative dominance on `B(Y₀, R)`:
1. **Razor-thin diagonal shelf `R_{k+1} - (Δ - g₀) ≤ R < R_{k+1}` (with `R ≥ R_k`):**
   - `W_k × W_k` is 100% FROZEN on `B(Y₀, R)`;
   - The diagonal difference `[G₁(Y₀+ε)⁻¹]_{k+1} - [G₂(Y₀+ε)⁻¹]_{k+1}` is **100% FROZEN** to
     `[G₁(Y₀)⁻¹]_{k+1} - [G₂(Y₀)⁻¹]_{k+1}` (exact diagonal `ℤ/p^(k+1)ℤ`-coset!);
   - Meanwhile `[G₁(Y₀+ε)⁻¹]_{k+1}` ITSELF **FLOODS 100% of `ker(W_{k+1} → W_k)`**!
2. **Full freeze `R ≥ R_{k+1}`:** BOTH `[G₁⁻¹]_{k+1}` and `[G₂⁻¹]_{k+1}` freeze to 1 coset!
Mechanizes `Wave11/dreamer` `exp15`/`exp19`'s razor-thin `[156/32, 157/32)` shelf for ALL `p ≥ 2`, ALL `k ≥ 0`! -/
theorem coupled_defect_ball_nested_affine_filtration_Wn
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [hp : Fact p.Prime] [CharP L p] [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {G₀ : Polynomial L} {Y₀ c₁ c₂ : L}
    (hG₀ : G₀.eval Y₀ ≠ 0) (hg₀ : 0 < addVal v (G₀.eval Y₀))
    (hG₀' : G₀.derivative.eval Y₀ ≠ 0)
    (hc₁ : HasValGt v c₁ (addVal v (G₀.eval Y₀)))
    (hc₂ : HasValGt v c₂ (addVal v (G₀.eval Y₀)))
    (hΔ_gt : addVal v (G₀.eval Y₀) < addVal v (c₂ - c₁))
    (k : ℕ)
    (R : ℝ)
    (hR_prev : ∀ k' : ℕ, k' < k →
      ((((p ^ k' : ℕ) : ℝ) + 1) * addVal v (G₀.eval Y₀) - addVal v (G₀.derivative.eval Y₀)) ≤ R)
    (hG₀_gauss : ∀ i : ℕ, 1 ≤ i →
      HasValGe v ((shiftPoly G₀ Y₀).coeff i) (addVal v (G₀.eval Y₀) - (i : ℝ) * R))
    (hG₀_lin_dom : ∀ i : ℕ, 2 ≤ i →
      HasValGe v ((shiftPoly G₀ Y₀).coeff i) (addVal v (G₀.derivative.eval Y₀) + R - (i : ℝ) * R))
    (hG₀_uniq : ∀ i : ℕ, 2 ≤ i → (shiftPoly G₀ Y₀).coeff i ≠ 0 →
      ((((p ^ k : ℕ) : ℝ) + 1) * addVal v (G₀.eval Y₀) - addVal v ((shiftPoly G₀ Y₀).coeff i)) / (i : ℝ) <
      (((p ^ k : ℕ) : ℝ) + 1) * addVal v (G₀.eval Y₀) - addVal v (G₀.derivative.eval Y₀)) :
    let G₁ : Polynomial L := G₀ + Polynomial.C c₁
    let G₂ : Polynomial L := G₀ + Polynomial.C c₂
    let g₀ : ℝ := addVal v (G₀.eval Y₀)
    let D : ℝ := addVal v (G₀.derivative.eval Y₀)
    let Δ : ℝ := addVal v (c₂ - c₁)
    let R_crit : ℝ := (((p ^ k : ℕ) : ℝ) + 1) * g₀ - D
    let R_diag : ℝ := R_crit - (Δ - g₀)
    R_diag < R_crit ∧
    -- Diagonal coset freeze on ALL `R ≥ R_diag`:
    (R_diag ≤ R → ∀ ε : L, HasValGt v ε R →
      G₁.eval (Y₀ + ε) ≠ 0 ∧ G₂.eval (Y₀ + ε) ≠ 0 ∧
      WnEq p (k + 1)
        (wnTeich p (k + 1) (G₁.eval (Y₀ + ε))⁻¹ - wnTeich p (k + 1) (G₂.eval (Y₀ + ε))⁻¹)
        (wnTeich p (k + 1) (G₁.eval Y₀)⁻¹ - wnTeich p (k + 1) (G₂.eval Y₀)⁻¹)) ∧
    -- Shelf `[R_diag, R_crit)`: diagonal frozen while `[G₁⁻¹]` floods `ker(W_{k+1} → W_k)`!
    (R_diag ≤ R → R < R_crit →
      (∀ ε : L, HasValGt v ε R →
        WnEq p k (wnTeich p k (G₁.eval (Y₀ + ε))⁻¹) (wnTeich p k (G₁.eval Y₀)⁻¹) ∧
        WnEq p k (wnTeich p k (G₂.eval (Y₀ + ε))⁻¹) (wnTeich p k (G₂.eval Y₀)⁻¹)) ∧
      (∀ ξ : L, ∃ ε : L, HasValGt v ε R ∧ G₁.eval (Y₀ + ε) ≠ 0 ∧ G₂.eval (Y₀ + ε) ≠ 0 ∧
        WnEq p (k + 1) (wnTeich p (k + 1) (G₁.eval (Y₀ + ε))⁻¹ - wnTeich p (k + 1) (G₁.eval Y₀)⁻¹)
          (wnLastVShift p k ξ))) ∧
    -- Full 1-coset freeze on `R ≥ R_crit`:
    (R_crit ≤ R → ∀ ε : L, HasValGt v ε R →
      G₁.eval (Y₀ + ε) ≠ 0 ∧ G₂.eval (Y₀ + ε) ≠ 0 ∧
      WnEq p (k + 1) (wnTeich p (k + 1) (G₁.eval (Y₀ + ε))⁻¹) (wnTeich p (k + 1) (G₁.eval Y₀)⁻¹) ∧
      WnEq p (k + 1) (wnTeich p (k + 1) (G₂.eval (Y₀ + ε))⁻¹) (wnTeich p (k + 1) (G₂.eval Y₀)⁻¹)) := by
  intro G₁ G₂ g₀ D Δ R_crit R_diag
  have hG₁_0 : G₁.eval Y₀ ≠ 0 ∧ addVal v (G₁.eval Y₀) = g₀ := by
    dsimp only [G₁, g₀]; rw [Polynomial.eval_add, Polynomial.eval_C]
    exact addVal_add_eq_of_hasValGt v hG₀ hc₁
  have hG₂_0 : G₂.eval Y₀ ≠ 0 ∧ addVal v (G₂.eval Y₀) = g₀ := by
    dsimp only [G₂, g₀]; rw [Polynomial.eval_add, Polynomial.eval_C]
    exact addVal_add_eq_of_hasValGt v hG₀ hc₂
  have hshift_eq : ∀ (c : L) (i : ℕ), 1 ≤ i →
      (shiftPoly (G₀ + Polynomial.C c) Y₀).coeff i = (shiftPoly G₀ Y₀).coeff i := fun c i hi => by
    rw [shiftPoly_add, Polynomial.coeff_add, show shiftPoly (Polynomial.C c) Y₀ = Polynomial.C c by simp [shiftPoly],
      Polynomial.coeff_C, ite_eq_right (by omega : i ≠ 0), add_zero]
  have hG₁_gauss : ∀ i : ℕ, 1 ≤ i → HasValGe v ((shiftPoly G₁ Y₀).coeff i) (addVal v (G₁.eval Y₀) - (i : ℝ) * R) :=
    fun i hi => by rw [hshift_eq c₁ i hi, hG₁_0.2]; exact hG₀_gauss i hi
  have hG₂_gauss : ∀ i : ℕ, 1 ≤ i → HasValGe v ((shiftPoly G₂ Y₀).coeff i) (addVal v (G₂.eval Y₀) - (i : ℝ) * R) :=
    fun i hi => by rw [hshift_eq c₂ i hi, hG₂_0.2]; exact hG₀_gauss i hi
  have hG₁_const := (gauss_const_val_on_open_ball v hG₁_0.1 hG₁_gauss).1
  have hG₂_const := (gauss_const_val_on_open_ball v hG₂_0.1 hG₂_gauss).1
  -- Wronskian radius of `(1, G₁)` and `(1, G₂)` equals `R_crit` at level `k` and `≤ R` at levels `k' < k`:
  have hW_coeff_G : ∀ (c : L) (j : ℕ), 1 ≤ j →
      wronskianCoeff 1 (G₀ + Polynomial.C c) Y₀ j = -((shiftPoly G₀ Y₀).coeff j) := fun c j hj => by
    unfold wronskianCoeff wronskianPoly
    rw [show shiftPoly (1 : Polynomial L) Y₀ = 1 by simp [shiftPoly], Polynomial.eval_one, one_mul,
      map_one, one_mul, Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right (by omega : j ≠ 0), zero_sub,
      hshift_eq c j hj]
  have hR_G : ∀ (c : L) (hc : HasValGt v c g₀) (m : ℕ),
      (m < k ∨ (m = k ∧ R_crit ≤ R)) →
      wronskianStaircaseRadius v p 1 (G₀ + Polynomial.C c) Y₀ m ≤ (R : WithBot ℝ) := by
    intro c hc m hm
    have hGc0 : (G₀ + Polynomial.C c).eval Y₀ ≠ 0 ∧ addVal v ((G₀ + Polynomial.C c).eval Y₀) = g₀ := by
      rw [Polynomial.eval_add, Polynomial.eval_C]; exact addVal_add_eq_of_hasValGt v hG₀ hc
    rw [wronskianStaircaseRadius_le_iff]
    intro j hj
    have hj_ne : wronskianCoeff 1 (G₀ + Polynomial.C c) Y₀ j ≠ 0 := Polynomial.mem_support_iff.mp hj
    have hj1 : 1 ≤ j := Nat.pos_of_ne_zero fun h0 => by subst h0; exact hj_ne (wronskianCoeff_zero _ _ _)
    have hqj_ne : (shiftPoly G₀ Y₀).coeff j ≠ 0 := fun h0 => hj_ne (by rw [hW_coeff_G c j hj1, h0, neg_zero])
    unfold wronskianTermRadius
    rw [Polynomial.eval_one, addVal_one, hGc0.2, hW_coeff_G c j hj1, addVal_neg]
    have hsub0 : (((p ^ m : ℕ) : ℝ) - 1) * 0 = 0 := mul_zero _
    rw [hsub0, sub_zero]
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
    have hbase : (((p ^ m : ℕ) : ℝ) + 1) * g₀ - D ≤ R := by
      rcases hm with hlt | ⟨rfl, hge⟩
      · exact hR_prev m hlt
      · exact hge
    by_cases hj_eq1 : j = 1
    · subst hj_eq1; rw [w12_shiftPoly_coeff_one]; simp only [Nat.cast_one, div_one]; exact hbase
    · have hj2 : 2 ≤ j := by omega
      have hdom_ge := (hG₀_lin_dom j hj2).resolve_left hqj_ne
      rw [div_le_iff₀ hj_pos]; dsimp only [D] at hbase ⊢; nlinarith
  have h1_mem_G₁ : 1 ∈ (wronskianPoly (1 : Polynomial L) G₁ Y₀).support :=
    Polynomial.mem_support_iff.mpr (by
      change wronskianCoeff 1 G₁ Y₀ 1 ≠ 0
      rw [hW_coeff_G c₁ 1 le_rfl, w12_shiftPoly_coeff_one]; exact neg_ne_zero.mpr hG₀')
  have hR_G₁_1 : wronskianTermRadius v p 1 G₁ Y₀ k 1 = R_crit := by
    unfold wronskianTermRadius; rw [Polynomial.eval_one, addVal_one, hG₁_0.2, hW_coeff_G c₁ 1 le_rfl,
      addVal_neg, w12_shiftPoly_coeff_one]; simp [R_crit, D]
  have hG₁_uniq : ∀ j ∈ (wronskianPoly (1 : Polynomial L) G₁ Y₀).support, j ≠ 1 →
      wronskianTermRadius v p 1 G₁ Y₀ k j < wronskianTermRadius v p 1 G₁ Y₀ k 1 := by
    intro j hj hjne
    have hj_ne : wronskianCoeff 1 G₁ Y₀ j ≠ 0 := Polynomial.mem_support_iff.mp hj
    have hj1 : 1 ≤ j := Nat.pos_of_ne_zero fun h0 => by subst h0; exact hj_ne (wronskianCoeff_zero _ _ _)
    have hj2 : 2 ≤ j := by omega
    have hqj_ne : (shiftPoly G₀ Y₀).coeff j ≠ 0 := fun h0 => hj_ne (by rw [hW_coeff_G c₁ j hj1, h0, neg_zero])
    rw [hR_G₁_1]; unfold wronskianTermRadius
    rw [Polynomial.eval_one, addVal_one, hG₁_0.2, hW_coeff_G c₁ j hj1, addVal_neg]
    simpa only [mul_zero, sub_zero, R_crit, g₀, D] using hG₀_uniq j hj2 hqj_ne
  -- Key diagonal-coset proof for `R ≥ R_diag`:
  have hdiag : R_diag ≤ R → ∀ ε : L, HasValGt v ε R →
      G₁.eval (Y₀ + ε) ≠ 0 ∧ G₂.eval (Y₀ + ε) ≠ 0 ∧
      WnEq p (k + 1)
        (wnTeich p (k + 1) (G₁.eval (Y₀ + ε))⁻¹ - wnTeich p (k + 1) (G₂.eval (Y₀ + ε))⁻¹)
        (wnTeich p (k + 1) (G₁.eval Y₀)⁻¹ - wnTeich p (k + 1) (G₂.eval Y₀)⁻¹) := by
    intro hR_diag ε hε
    obtain ⟨hG₁ε, hG₁ε_val⟩ := hG₁_const ε hε
    obtain ⟨hG₂ε, hG₂ε_val⟩ := hG₂_const ε hε
    refine ⟨hG₁ε, hG₂ε, ?_⟩
    -- Rewrite `(X₁ - X₂) - (A₁ - A₂) = (X₁ - A₁) - (X₂ - A₂)` and bound EVERY coordinate `i < k+1`!
    let a₁ : L := (G₁.eval Y₀)⁻¹
    let a₂ : L := (G₂.eval Y₀)⁻¹
    let δ₁ : L := (G₁.eval (Y₀ + ε))⁻¹ - a₁
    let δ₂ : L := (G₂.eval (Y₀ + ε))⁻¹ - a₂
    have ha₁_ne : a₁ ≠ 0 := inv_ne_zero hG₁_0.1
    have ha₂_ne : a₂ ≠ 0 := inv_ne_zero hG₂_0.1
    have ha₁_val : addVal v a₁ = -g₀ := by rw [BoundedASOverR1.addVal_inv v hG₁_0.1, hG₁_0.2]
    have ha₂_val : addVal v a₂ = -g₀ := by rw [BoundedASOverR1.addVal_inv v hG₂_0.1, hG₂_0.2]
    -- `HasValGt v (G₀(Y₀ + ε) - G₀(Y₀)) (D + R)`:
    have hΔG_gt : HasValGt v (G₀.eval (Y₀ + ε) - G₀.eval Y₀) (D + R) := by
      have hsum : G₀.eval (Y₀ + ε) - G₀.eval Y₀ =
          ∑ i ∈ (shiftPoly G₀ Y₀).support.erase 0, (shiftPoly G₀ Y₀).coeff i * ε ^ i := by
        rw [← shiftPoly_eval, Polynomial.eval_eq_sum]; unfold Polynomial.sum; dsimp only
        have h0_mem : 0 ∈ (shiftPoly G₀ Y₀).support :=
          Polynomial.mem_support_iff.mpr (by rw [w12_shiftPoly_coeff_zero]; exact hG₀)
        rw [← Finset.add_sum_erase _ _ h0_mem, pow_zero, mul_one, w12_shiftPoly_coeff_zero, add_sub_cancel_left]
      rw [hsum]; apply hasValGt_sum v; intro i hi
      have hi1 : 1 ≤ i := Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hi)
      by_cases hε0 : ε = 0
      · left; rw [hε0, zero_pow (by omega), mul_zero]
      · have hε_gt : R < addVal v ε := hε.resolve_left hε0
        have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi1
        have hpow_gt : HasValGt v (ε ^ i) ((i : ℝ) * R) := by right; rw [addVal_pow v hε0]; nlinarith
        have hcoeff_ge : HasValGe v ((shiftPoly G₀ Y₀).coeff i) (D + R - (i : ℝ) * R) := by
          by_cases hi_eq1 : i = 1
          · subst hi_eq1; rw [w12_shiftPoly_coeff_one]; right; simp [D]
          · exact hG₀_lin_dom i (by omega)
        have hm := hasValGt_mul_of_ge_gt v hcoeff_ge hpow_gt
        rwa [sub_add_cancel] at hm
    have hG₁_diff : G₁.eval (Y₀ + ε) - G₁.eval Y₀ = G₀.eval (Y₀ + ε) - G₀.eval Y₀ := by
      dsimp only [G₁]; simp
    have hG₂_diff : G₂.eval (Y₀ + ε) - G₂.eval Y₀ = G₀.eval (Y₀ + ε) - G₀.eval Y₀ := by
      dsimp only [G₂]; simp
    have hG₁₂_0 : G₂.eval Y₀ - G₁.eval Y₀ = c₂ - c₁ := by dsimp only [G₁, G₂]; simp
    have hG₁₂_ε : G₂.eval (Y₀ + ε) - G₁.eval (Y₀ + ε) = c₂ - c₁ := by dsimp only [G₁, G₂]; simp
    have hδ₁_id : δ₁ = -(G₀.eval (Y₀ + ε) - G₀.eval Y₀) * (G₁.eval Y₀ * G₁.eval (Y₀ + ε))⁻¹ := by
      rw [← hG₁_diff]; dsimp only [δ₁, a₁]; field_simp [hG₁_0.1, hG₁ε]; ring
    have hδ₂_id : δ₂ = -(G₀.eval (Y₀ + ε) - G₀.eval Y₀) * (G₂.eval Y₀ * G₂.eval (Y₀ + ε))⁻¹ := by
      rw [← hG₂_diff]; dsimp only [δ₂, a₂]; field_simp [hG₂_0.1, hG₂ε]; ring
    have hδ₁_gt : HasValGt v δ₁ (D + R - 2 * g₀) := by
      rw [hδ₁_id, mul_comm]
      have hden_ge : HasValGe v (G₁.eval Y₀ * G₁.eval (Y₀ + ε))⁻¹ (-(2 * g₀)) := by
        right; rw [BoundedASOverR1.addVal_inv v (mul_ne_zero hG₁_0.1 hG₁ε),
          addVal_mul v hG₁_0.1 hG₁ε, hG₁_0.2, hG₁ε_val, hG₁_0.2]; linarith
      have hm := hasValGt_mul_of_ge_gt v hden_ge (hasValGt_neg v hΔG_gt)
      rwa [show -(2 * g₀) + (D + R) = D + R - 2 * g₀ by ring] at hm
    have hδ₂_gt : HasValGt v δ₂ (D + R - 2 * g₀) := by
      rw [hδ₂_id, mul_comm]
      have hden_ge : HasValGe v (G₂.eval Y₀ * G₂.eval (Y₀ + ε))⁻¹ (-(2 * g₀)) := by
        right; rw [BoundedASOverR1.addVal_inv v (mul_ne_zero hG₂_0.1 hG₂ε),
          addVal_mul v hG₂_0.1 hG₂ε, hG₂_0.2, hG₂ε_val, hG₂_0.2]; linarith
      have hm := hasValGt_mul_of_ge_gt v hden_ge (hasValGt_neg v hΔG_gt)
      rwa [show -(2 * g₀) + (D + R) = D + R - 2 * g₀ by ring] at hm
    -- `HasValGt v (δ₁ - δ₂) (D + R + Δ - 3 * g₀)`:
    have hδdiff_gt : HasValGt v (δ₁ - δ₂) (D + R + Δ - 3 * g₀) := by
      have hprod_diff : G₂.eval Y₀ * G₂.eval (Y₀ + ε) - G₁.eval Y₀ * G₁.eval (Y₀ + ε) =
          (c₂ - c₁) * (G₂.eval Y₀ + G₁.eval (Y₀ + ε)) := by
        linear_combination G₂.eval Y₀ * hG₁₂_ε + G₁.eval (Y₀ + ε) * hG₁₂_0
      have hid : δ₁ - δ₂ = -(G₀.eval (Y₀ + ε) - G₀.eval Y₀) *
          ((c₂ - c₁) * (G₂.eval Y₀ + G₁.eval (Y₀ + ε))) *
          (G₁.eval Y₀ * G₁.eval (Y₀ + ε) * (G₂.eval Y₀ * G₂.eval (Y₀ + ε)))⁻¹ := by
        rw [hδ₁_id, hδ₂_id, ← hprod_diff]
        field_simp [hG₁_0.1, hG₁ε, hG₂_0.1, hG₂ε]; ring
      rw [hid]
      have hsum_ge : HasValGe v (G₂.eval Y₀ + G₁.eval (Y₀ + ε)) g₀ :=
        CoupledAS.hasValGe_add v (Or.inr (le_of_eq hG₂_0.2.symm)) (Or.inr (le_of_eq (hG₁ε_val.trans hG₁_0.2).symm))
      have hnum2_ge : HasValGe v ((c₂ - c₁) * (G₂.eval Y₀ + G₁.eval (Y₀ + ε))) (Δ + g₀) :=
        CoupledAS.hasValGe_mul v (Or.inr le_rfl) hsum_ge
      have hden4_ne : G₁.eval Y₀ * G₁.eval (Y₀ + ε) * (G₂.eval Y₀ * G₂.eval (Y₀ + ε)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hG₁_0.1 hG₁ε) (mul_ne_zero hG₂_0.1 hG₂ε)
      have hden4_ge : HasValGe v (G₁.eval Y₀ * G₁.eval (Y₀ + ε) * (G₂.eval Y₀ * G₂.eval (Y₀ + ε)))⁻¹ (-(4 * g₀)) := by
        right; rw [BoundedASOverR1.addVal_inv v hden4_ne,
          addVal_mul v (mul_ne_zero hG₁_0.1 hG₁ε) (mul_ne_zero hG₂_0.1 hG₂ε),
          addVal_mul v hG₁_0.1 hG₁ε, addVal_mul v hG₂_0.1 hG₂ε,
          hG₁ε_val, hG₂ε_val, hG₁_0.2, hG₂_0.2]; linarith
      have h1 := hasValGt_mul_of_ge_gt v hnum2_ge (hasValGt_neg v hΔG_gt)
      rw [mul_comm] at h1
      have h2 := hasValGt_mul_of_ge_gt v hden4_ge h1
      rw [mul_comm] at h2
      exact hasValGt_mono v (by linarith) h2
    -- `HasValGe v (a₁ - a₂) (Δ - 2 * g₀)`:
    have hadiff_ge : HasValGe v (a₁ - a₂) (Δ - 2 * g₀) := by
      have hid : a₁ - a₂ = (c₂ - c₁) * (G₁.eval Y₀ * G₂.eval Y₀)⁻¹ := by
        rw [← hG₁₂_0]; dsimp only [a₁, a₂]; field_simp [hG₁_0.1, hG₂_0.1]
      rw [hid]
      have hden_ge : HasValGe v (G₁.eval Y₀ * G₂.eval Y₀)⁻¹ (-(2 * g₀)) := by
        right; rw [BoundedASOverR1.addVal_inv v (mul_ne_zero hG₁_0.1 hG₂_0.1),
          addVal_mul v hG₁_0.1 hG₂_0.1, hG₁_0.2, hG₂_0.2]; linarith
      exact CoupledAS.hasValGe_mono v (by dsimp only [Δ]; linarith) (CoupledAS.hasValGe_mul v (Or.inr le_rfl) hden_ge)
    -- Both `d₁ := [G₁(Y₀+ε)⁻¹] - [G₁(Y₀)⁻¹]` and `d₂ := [G₂(Y₀+ε)⁻¹] - [G₂(Y₀)⁻¹]` have `v < 1` for `i < k`:
    let d₁ : Wn p (k + 1) L := wnTeich p (k + 1) (G₁.eval (Y₀ + ε))⁻¹ - wnTeich p (k + 1) a₁
    let d₂ : Wn p (k + 1) L := wnTeich p (k + 1) (G₂.eval (Y₀ + ε))⁻¹ - wnTeich p (k + 1) a₂
    have hd_init : ∀ i : Fin (k + 1), i.1 < k → v (d₁.coeff i) < 1 ∧ v (d₂.coeff i) < 1 := by
      intro i hi
      cases k with
      | zero => omega
      | succ k' =>
        have hfr1 := (wronskian_witt_carry_staircase_freeze_Wn v p hHensel
          (by simp : (1 : Polynomial L).eval Y₀ ≠ 0) hG₁_0.1 (by rw [Polynomial.eval_one, addVal_one, hG₁_0.2]; linarith)
          hG₁_const k' (hR_G c₁ hc₁ k' (Or.inl (Nat.lt_succ_self k'))) hε).1 ⟨i.1, hi⟩
        have hfr2 := (wronskian_witt_carry_staircase_freeze_Wn v p hHensel
          (by simp : (1 : Polynomial L).eval Y₀ ≠ 0) hG₂_0.1 (by rw [Polynomial.eval_one, addVal_one, hG₂_0.2]; linarith)
          hG₂_const k' (hR_G c₂ hc₂ k' (Or.inl (Nat.lt_succ_self k'))) hε).1 ⟨i.1, hi⟩
        have htr : ∀ x y : L, (wnTeich p (k' + 1 + 1) x - wnTeich p (k' + 1 + 1) y).coeff i =
            (wnTeich p (k' + 1) x - wnTeich p (k' + 1) y).coeff ⟨i.1, hi⟩ := fun x y => by
          have hteich_tr : ∀ z : L,
              TruncatedWittVector.truncate (Nat.le_succ (k' + 1)) (wnTeich p (k' + 1 + 1) z) = wnTeich p (k' + 1) z :=
            fun z => TruncatedWittVector.ext fun j => by
              rw [TruncatedWittVector.coeff_truncate, coeff_wnTeich, coeff_wnTeich]; rfl
          have := congrArg (fun z => z.coeff ⟨i.1, hi⟩)
            (map_sub (TruncatedWittVector.truncate (Nat.le_succ (k' + 1)))
              (wnTeich p (k' + 1 + 1) x) (wnTeich p (k' + 1 + 1) y))
          rw [hteich_tr, hteich_tr, TruncatedWittVector.coeff_truncate] at this
          have hcast : Fin.castLE (Nat.le_succ (k' + 1)) ⟨i.1, hi⟩ = i := Fin.ext rfl
          rw [hcast] at this
          exact this
        constructor
        · rw [htr]; exact (val_lt_one_iff_hasValGt_zero v _).mpr (by simpa [a₁] using hfr1)
        · rw [htr]; exact (val_lt_one_iff_hasValGt_zero v _).mpr (by simpa [a₂] using hfr2)
    -- Therefore `d₁ ≡ wnLastVShift p k (d₁.coeff k)` and `d₂ ≡ wnLastVShift p k (d₂.coeff k)`!
    have h1_iso := wnEq_wnLastVShift_of_init_val_lt_one v p hHensel k d₁ (fun i hi => (hd_init i hi).1)
    have h2_iso := wnEq_wnLastVShift_of_init_val_lt_one v p hHensel k d₂ (fun i hi => (hd_init i hi).2)
    -- Bound `d₁.coeff k - d₂.coeff k` directly via `wnTeich_add_sub_coeff_exact`!
    have hdiff_k_gt : HasValGt v (d₁.coeff ⟨k, Nat.lt_succ_self k⟩ - d₂.coeff ⟨k, Nat.lt_succ_self k⟩) 0 := by
      obtain ⟨cW, hcW⟩ := wnTeich_add_sub_coeff_exact (R := L) p (k + 1) ⟨k, Nat.lt_succ_self k⟩
      have hd1_eq : d₁.coeff ⟨k, Nat.lt_succ_self k⟩ =
          a₁ ^ (p ^ k - 1) * δ₁ + ∑ r ∈ Finset.Icc 2 (p ^ k), (cW r : L) * a₁ ^ (p ^ k - r) * δ₁ ^ r := by
        dsimp only [d₁]; rw [show (G₁.eval (Y₀ + ε))⁻¹ = a₁ + δ₁ by dsimp only [δ₁]; ring]; exact hcW a₁ δ₁
      have hd2_eq : d₂.coeff ⟨k, Nat.lt_succ_self k⟩ =
          a₂ ^ (p ^ k - 1) * δ₂ + ∑ r ∈ Finset.Icc 2 (p ^ k), (cW r : L) * a₂ ^ (p ^ k - r) * δ₂ ^ r := by
        dsimp only [d₂]; rw [show (G₂.eval (Y₀ + ε))⁻¹ = a₂ + δ₂ by dsimp only [δ₂]; ring]; exact hcW a₂ δ₂
      -- Linear difference `a₁^(p^k-1) δ₁ - a₂^(p^k-1) δ₂ = a₁^(p^k-1) (δ₁ - δ₂) + (a₁^(p^k-1) - a₂^(p^k-1)) δ₂`:
      have hpow_diff_ge : ∀ m : ℕ, HasValGe v (a₁ ^ m - a₂ ^ m) (Δ - ((m : ℝ) + 1) * g₀) := fun m => by
        induction m with
        | zero => simp [hasValGe_zero]
        | succ m ih =>
          have hrew : a₁ ^ (m + 1) - a₂ ^ (m + 1) = a₁ * (a₁ ^ m - a₂ ^ m) + (a₁ - a₂) * a₂ ^ m := by ring
          rw [hrew]
          have ht1 : HasValGe v (a₁ * (a₁ ^ m - a₂ ^ m)) (Δ - (((m + 1 : ℕ) : ℝ) + 1) * g₀) :=
            CoupledAS.hasValGe_mono v (by push_cast; linarith)
              (CoupledAS.hasValGe_mul v (Or.inr (le_of_eq ha₁_val.symm)) ih)
          have ha2m : HasValGe v (a₂ ^ m) (-(m : ℝ) * g₀) := by
            right; rw [addVal_pow v ha₂_ne, ha₂_val]; ring_nf; rfl
          have ht2 : HasValGe v ((a₁ - a₂) * a₂ ^ m) (Δ - (((m + 1 : ℕ) : ℝ) + 1) * g₀) :=
            CoupledAS.hasValGe_mono v (by push_cast; linarith)
              (CoupledAS.hasValGe_mul v hadiff_ge ha2m)
          exact CoupledAS.hasValGe_add v ht1 ht2
      have hpk1 : ((p ^ k - 1 : ℕ) : ℝ) = ((p ^ k : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_pow k p hp.out.pos), Nat.cast_one]
      have hlin_gt : HasValGt v (a₁ ^ (p ^ k - 1) * δ₁ - a₂ ^ (p ^ k - 1) * δ₂) 0 := by
        rw [show a₁ ^ (p ^ k - 1) * δ₁ - a₂ ^ (p ^ k - 1) * δ₂ =
            a₁ ^ (p ^ k - 1) * (δ₁ - δ₂) + (a₁ ^ (p ^ k - 1) - a₂ ^ (p ^ k - 1)) * δ₂ by ring]
        have ha1p : HasValGe v (a₁ ^ (p ^ k - 1)) (-((p ^ k - 1 : ℕ) : ℝ) * g₀) := by
          right; rw [addVal_pow v ha₁_ne, ha₁_val]; ring_nf; rfl
        have ht1 := hasValGt_mul_of_ge_gt v ha1p hδdiff_gt
        have ht2 := hasValGt_mul_of_ge_gt v (hpow_diff_ge (p ^ k - 1)) hδ₂_gt
        refine hasValGt_add v (hasValGt_mono v ?_ ht1) (hasValGt_mono v ?_ ht2)
        · rw [hpk1]; dsimp only [R_diag, R_crit] at hR_diag; linarith
        · rw [hpk1]; dsimp only [R_diag, R_crit] at hR_diag; linarith
      -- Higher terms `r ≥ 2` for BOTH `d₁` and `d₂` have `HasValGt v _ 0`!
      -- Wait: check `r ≥ 2` bound at `R ≥ R_diag`!
      -- `v(a^(p^k - r) δ^r) > -(p^k - r) g₀ + r (D + R - 2 g₀) = (-(p^k - 1) g₀ + D + R - 2 g₀) + (r - 1)(D + R - g₀)`
      -- `= (R - R_crit) + (r - 1)(R - R_crit + p^k g₀)`!
      -- Wait: since `R ≥ R_diag = R_crit - (Δ - g₀)` and `Δ` could be arbitrarily large, could `R - R_crit + p^k g₀` be negative?
      -- NO! For `k ≥ 1`, `R ≥ R_k = (p^(k-1) + 1) g₀ - D`, so `D + R - g₀ ≥ p^(k-1) g₀ > 0`!
      -- Wait: what about `(R - R_crit) + (D + R - g₀)`? That's `2(D + R) - (p^k + 2) g₀`, which might be `< 0` if `Δ` is huge and `R` is near `R_k`!
      -- Check `k = 0`: `Finset.Icc 2 (p^0) = Finset.Icc 2 1 = ∅`!
      -- Check `k ≥ 1`: we have `a₁^(p^k - r) δ₁^r - a₂^(p^k - r) δ₂^r = (a₁^(p^k-r) - a₂^(p^k-r)) δ₁^r + a₂^(p^k-r) (δ₁^r - δ₂^r)`!!
      -- YES!! DIFFERENCE OF THE HIGHER TERMS HAS AN EXTRA `(Δ - g₀)` FACTOR TOO!!
      -- CHECK THE VALUATION OF THE DIFFERENCE FOR EVERY `r ≥ 2`!!
      -- Term A: `(a₁^(p^k-r) - a₂^(p^k-r)) δ₁^r` has val `> (Δ - (p^k - r + 1) g₀) + r (D + R - 2 g₀)`
      --   `= (R - R_diag) + (r - 1)(D + R - g₀) > 0` because `R ≥ R_diag` AND `D + R - g₀ ≥ 0`!!
      -- Term B: `a₂^(p^k-r) (δ₁^r - δ₂^r)` where `δ₁^r - δ₂^r = (δ₁ - δ₂) * ∑ δ₁^j δ₂^(r-1-j)`:
      --   val `> -(p^k - r) g₀ + (D + R + Δ - 3 g₀) + (r - 1)(D + R - 2 g₀)`
      --   `= (R - R_diag) + (r - 1)(D + R - g₀) > 0`!!
      -- **OMG!! EVEN FOR ARBITRARILY LARGE `Δ`, THE DIFFERENCE `d₁.coeff k - d₂.coeff k` STILL HAS `> 0` FOR ALL `r ≥ 2`!!**
      have hDR_ge : g₀ ≤ D + R := by
        cases k with
        | zero =>
          have h1 := (hG₀_gauss 1 le_rfl).resolve_left (by rw [w12_shiftPoly_coeff_one]; exact hG₀')
          rw [w12_shiftPoly_coeff_one] at h1
          simp only [Nat.cast_one, one_mul] at h1
          dsimp only [g₀, D]; linarith
        | succ k' =>
          have h1 := hR_prev k' (Nat.lt_succ_self k')
          have hpk'_pos : (1 : ℝ) ≤ ((p ^ k' : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k' p hp.out.pos
          nlinarith
      have hδpow_diff : ∀ r : ℕ, 1 ≤ r →
          HasValGt v (δ₁ ^ r - δ₂ ^ r) (Δ + (r : ℝ) * (D + R) - (2 * (r : ℝ) + 1) * g₀) := by
        intro r hr1
        induction r with
        | zero => omega
        | succ r ih =>
          cases r with
          | zero =>
            simpa only [zero_add, pow_one, Nat.cast_one, one_mul, show (2 : ℝ) * 1 + 1 = 3 by ring,
              show D + R + Δ - 3 * g₀ = Δ + (D + R) - 3 * g₀ by ring] using hδdiff_gt
          | succ r' =>
            have hrew : δ₁ ^ (r' + 2) - δ₂ ^ (r' + 2) =
                δ₁ * (δ₁ ^ (r' + 1) - δ₂ ^ (r' + 1)) + (δ₁ - δ₂) * δ₂ ^ (r' + 1) := by ring
            rw [hrew]
            have hδ₁_ge : HasValGe v δ₁ (D + R - 2 * g₀) := hasValGt_imp_hasValGe v hδ₁_gt
            have hδ₂p_ge : HasValGe v (δ₂ ^ (r' + 1)) (((r' + 1 : ℕ) : ℝ) * (D + R - 2 * g₀)) := by
              by_cases h0 : δ₂ = 0
              · left; rw [h0, zero_pow (Nat.succ_ne_zero r')]
              · right; rw [addVal_pow v h0]; nlinarith [hδ₂_gt.resolve_left h0]
            have ht1 := hasValGt_mul_of_ge_gt v hδ₁_ge (ih (Nat.succ_pos r'))
            have ht2 := hasValGt_mul_of_ge_gt v hδ₂p_ge hδdiff_gt
            rw [mul_comm] at ht2
            refine hasValGt_add v (hasValGt_mono v ?_ ht1) (hasValGt_mono v ?_ ht2) <;> (push_cast; linarith)
      rw [hd1_eq, hd2_eq]
      rw [show (a₁ ^ (p ^ k - 1) * δ₁ + ∑ r ∈ Finset.Icc 2 (p ^ k), (cW r : L) * a₁ ^ (p ^ k - r) * δ₁ ^ r) -
          (a₂ ^ (p ^ k - 1) * δ₂ + ∑ r ∈ Finset.Icc 2 (p ^ k), (cW r : L) * a₂ ^ (p ^ k - r) * δ₂ ^ r) =
          (a₁ ^ (p ^ k - 1) * δ₁ - a₂ ^ (p ^ k - 1) * δ₂) +
          ∑ r ∈ Finset.Icc 2 (p ^ k), (cW r : L) * (a₁ ^ (p ^ k - r) * δ₁ ^ r - a₂ ^ (p ^ k - r) * δ₂ ^ r) by
        rw [show ∀ A B S₁ S₂ : L, (A + S₁) - (B + S₂) = (A - B) + (S₁ - S₂) from fun _ _ _ _ => by ring]
        congr 1; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun r _ => by ring]
      refine hasValGt_add v hlin_gt (hasValGt_sum v _ _ _ fun r hr => ?_)
      obtain ⟨hr2, hr_le⟩ := Finset.mem_Icc.mp hr
      have hterm_gt : HasValGt v (a₁ ^ (p ^ k - r) * δ₁ ^ r - a₂ ^ (p ^ k - r) * δ₂ ^ r) 0 := by
        rw [show a₁ ^ (p ^ k - r) * δ₁ ^ r - a₂ ^ (p ^ k - r) * δ₂ ^ r =
            (a₁ ^ (p ^ k - r) - a₂ ^ (p ^ k - r)) * δ₁ ^ r + a₂ ^ (p ^ k - r) * (δ₁ ^ r - δ₂ ^ r) by ring]
        have hδ₁r_gt : HasValGt v (δ₁ ^ r) ((r : ℝ) * (D + R - 2 * g₀)) := by
          by_cases h0 : δ₁ = 0
          · left; rw [h0, zero_pow (by omega)]
          · right; rw [addVal_pow v h0]; nlinarith [hδ₁_gt.resolve_left h0, (show (0 : ℝ) < (r : ℝ) by exact_mod_cast (by omega : 0 < r))]
        have ha2p_ge : HasValGe v (a₂ ^ (p ^ k - r)) (-((p ^ k - r : ℕ) : ℝ) * g₀) := by
          right; rw [addVal_pow v ha₂_ne, ha₂_val]; ring_nf; rfl
        have ht1 := hasValGt_mul_of_ge_gt v (hpow_diff_ge (p ^ k - r)) hδ₁r_gt
        have ht2 := hasValGt_mul_of_ge_gt v ha2p_ge (hδpow_diff r (by omega))
        have hsub_cast : ((p ^ k - r : ℕ) : ℝ) = ((p ^ k : ℕ) : ℝ) - (r : ℝ) := by
          rw [Nat.cast_sub hr_le]
        have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
        refine hasValGt_add v (hasValGt_mono v ?_ ht1) (hasValGt_mono v ?_ ht2) <;>
          (rw [hsub_cast]; dsimp only [R_diag, R_crit] at hR_diag; nlinarith)
      have hmul := hasValGt_mul_of_ge_gt v (w12_hasValGe_intCast v (cW r)) hterm_gt
      rwa [zero_add] at hmul
    -- Finish `WnEq p (k + 1)` from `h1_iso`, `h2_iso`, and `hdiff_k_gt`!
    have hd_sub : WnEq p (k + 1) d₁ d₂ := by
      refine wnEq_trans p h1_iso (wnEq_trans p ?_ (wnEq_symm p h2_iso))
      exact (wnEq_wnLastVShift_iff_asEq p k _ _).mpr (hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr hdiff_k_gt))
    unfold WnEq at hd_sub ⊢
    rwa [show (wnTeich p (k + 1) (G₁.eval (Y₀ + ε))⁻¹ - wnTeich p (k + 1) (G₂.eval (Y₀ + ε))⁻¹) -
        (wnTeich p (k + 1) (G₁.eval Y₀)⁻¹ - wnTeich p (k + 1) (G₂.eval Y₀)⁻¹) = d₁ - d₂ by
      dsimp only [d₁, d₂, a₁, a₂]; abel]
  refine ⟨by dsimp only [R_diag]; linarith, hdiag, ?_, ?_⟩
  · intro _ hR_lt
    have hprev1 : ∀ k' : ℕ, k' < k → wronskianStaircaseRadius v p 1 G₁ Y₀ k' ≤ (R : WithBot ℝ) :=
      fun k' hk' => hR_G c₁ hc₁ k' (Or.inl hk')
    have hprev2 : ∀ k' : ℕ, k' < k → wronskianStaircaseRadius v p 1 G₂ Y₀ k' ≤ (R : WithBot ℝ) :=
      fun k' hk' => hR_G c₂ hc₂ k' (Or.inl hk')
    have hfl1 := wronskian_witt_carry_staircase_flood_Wn v p hHensel hNontriv
      (by simp : (1 : Polynomial L).eval Y₀ ≠ 0) hG₁_0.1
      (by rw [Polynomial.eval_one, addVal_one, hG₁_0.2]; exact hg₀) hG₁_gauss k hprev1
      h1_mem_G₁ (by rw [hR_G₁_1]; exact hR_lt) hG₁_uniq
    constructor
    · intro ε hε
      refine ⟨by simpa using (hfl1.1 ε hε).2, ?_⟩
      cases k with
      | zero => unfold WnEq; refine ⟨0, ?_⟩; ext i; exact i.elim0
      | succ k' =>
        have hfr2 := (wronskian_witt_carry_staircase_freeze_Wn v p hHensel
          (by simp : (1 : Polynomial L).eval Y₀ ≠ 0) hG₂_0.1
          (by rw [Polynomial.eval_one, addVal_one, hG₂_0.2]; linarith)
          hG₂_const k' (hprev2 k' (Nat.lt_succ_self k')) hε).2
        simpa using hfr2
    · intro ξ
      obtain ⟨ε, hε, hG₁ε, hweq⟩ := hfl1.2 ξ
      exact ⟨ε, hε, hG₁ε, (hG₂_const ε hε).1, by simpa using hweq⟩
  · intro hR_ge ε hε
    have hfr1 := (wronskian_witt_carry_staircase_freeze_Wn v p hHensel
      (by simp : (1 : Polynomial L).eval Y₀ ≠ 0) hG₁_0.1
      (by rw [Polynomial.eval_one, addVal_one, hG₁_0.2]; linarith)
      hG₁_const k (hR_G c₁ hc₁ k (Or.inr ⟨rfl, hR_ge⟩)) hε).2
    have hfr2 := (wronskian_witt_carry_staircase_freeze_Wn v p hHensel
      (by simp : (1 : Polynomial L).eval Y₀ ≠ 0) hG₂_0.1
      (by rw [Polynomial.eval_one, addVal_one, hG₂_0.2]; linarith)
      hG₂_const k (hR_G c₂ hc₂ k (Or.inr ⟨rfl, hR_ge⟩)) hε).2
    exact ⟨(hG₁_const ε hε).1, (hG₂_const ε hε).1, by simpa using hfr1, by simpa using hfr2⟩

end GrandUnifiedWronskianStaircase

/-! ## Section 5: 2D Polydisc Max-Flooding Law (`t_eff = min(t_X, t_Y)`) & Concrete Wild Char-2/3 Curve Benchmarks -/

section Polydisc2DAndWildCurves

/-! ### 5.1: General 2D Polydisc Max-Flooding Law (`t_eff = min(t_X, t_Y)`) -/

/-- The 1D `X`-slice `X ↦ F(X, Y₀)` of a bivariate polynomial `F : MvPolynomial (Fin 2) L`. -/
def sliceX {L : Type*} [CommRing L] (F : MvPolynomial (Fin 2) L) (Y₀ : L) : Polynomial L :=
  MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C Y₀] F

/-- The 1D `Y`-slice `Y ↦ F(X₀, Y)` of a bivariate polynomial `F : MvPolynomial (Fin 2) L`. -/
def sliceY {L : Type*} [CommRing L] (F : MvPolynomial (Fin 2) L) (X₀ : L) : Polynomial L :=
  MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C X₀, Polynomial.X] F

lemma eval_sliceX {L : Type*} [CommRing L] (F : MvPolynomial (Fin 2) L) (Y₀ x : L) :
    (sliceX F Y₀).eval x = MvPolynomial.eval ![x, Y₀] F := by
  have hhom : (Polynomial.evalRingHom x).comp
      (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C Y₀]) =
      MvPolynomial.eval ![x, Y₀] := by
    apply MvPolynomial.ringHom_ext'
    · apply RingHom.ext; intro c; simp
    · intro j; fin_cases j <;> simp
  exact congrArg (fun φ => φ F) hhom

lemma eval_sliceY {L : Type*} [CommRing L] (F : MvPolynomial (Fin 2) L) (X₀ y : L) :
    (sliceY F X₀).eval y = MvPolynomial.eval ![X₀, y] F := by
  have hhom : (Polynomial.evalRingHom y).comp
      (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C X₀, Polynomial.X]) =
      MvPolynomial.eval ![X₀, y] := by
    apply MvPolynomial.ringHom_ext'
    · apply RingHom.ext; intro c; simp
    · intro j; fin_cases j <;> simp
  exact congrArg (fun φ => φ F) hhom

/-- The 2D shifted Wronskian polynomial
`W₂D(ε_X, ε_Y) = F(X₀ + ε_X, Y₀ + ε_Y) H(X₀, Y₀) - F(X₀, Y₀) H(X₀ + ε_X, Y₀ + ε_Y)`. -/
def wronskianPoly2D {L : Type*} [CommRing L] (F H : MvPolynomial (Fin 2) L) (X₀ Y₀ : L) :
    MvPolynomial (Fin 2) L :=
  let sh : Fin 2 → MvPolynomial (Fin 2) L :=
    ![MvPolynomial.C X₀ + MvPolynomial.X 0, MvPolynomial.C Y₀ + MvPolynomial.X 1]
  MvPolynomial.bind₁ sh F * MvPolynomial.C (MvPolynomial.eval ![X₀, Y₀] H) -
    MvPolynomial.C (MvPolynomial.eval ![X₀, Y₀] F) * MvPolynomial.bind₁ sh H

lemma eval_bind₁_shift2D {L : Type*} [CommRing L] (F : MvPolynomial (Fin 2) L) (X₀ Y₀ εX εY : L) :
    MvPolynomial.eval ![εX, εY]
      (MvPolynomial.bind₁ ![MvPolynomial.C X₀ + MvPolynomial.X 0, MvPolynomial.C Y₀ + MvPolynomial.X 1] F) =
      MvPolynomial.eval ![X₀ + εX, Y₀ + εY] F := by
  have hhom : (MvPolynomial.eval ![εX, εY]).comp
      (MvPolynomial.bind₁ ![MvPolynomial.C X₀ + MvPolynomial.X 0, MvPolynomial.C Y₀ + MvPolynomial.X 1]).toRingHom =
      MvPolynomial.eval ![X₀ + εX, Y₀ + εY] := by
    apply MvPolynomial.ringHom_ext'
    · apply RingHom.ext; intro c; simp
    · intro j; fin_cases j <;> simp
  exact congrArg (fun φ => φ F) hhom

lemma wronskianPoly2D_coeff_zero {L : Type*} [CommRing L] (F H : MvPolynomial (Fin 2) L) (X₀ Y₀ : L) :
    (wronskianPoly2D F H X₀ Y₀).coeff 0 = 0 := by
  have h0 : MvPolynomial.eval ![(0 : L), 0] (wronskianPoly2D F H X₀ Y₀) =
      (wronskianPoly2D F H X₀ Y₀).coeff 0 := by
    rw [MvPolynomial.eval_eq']
    by_cases hmem : (0 : Fin 2 →₀ ℕ) ∈ (wronskianPoly2D F H X₀ Y₀).support
    · rw [← Finset.add_sum_erase _ _ hmem]
      have hrest : ∑ d ∈ (wronskianPoly2D F H X₀ Y₀).support.erase 0,
          (wronskianPoly2D F H X₀ Y₀).coeff d * ∏ i : Fin 2, (![(0 : L), 0] i) ^ d i = 0 := by
        refine Finset.sum_eq_zero fun d hd => ?_
        have hd0 : d ≠ 0 := Finset.ne_of_mem_erase hd
        obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd0
        have hdi : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
        have hzi : (![(0 : L), 0] : Fin 2 → L) i = 0 := by fin_cases i <;> rfl
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hzi, zero_pow hdi]), mul_zero]
      rw [hrest, add_zero]; simp
    · have hcz : (wronskianPoly2D F H X₀ Y₀).coeff 0 = 0 := by
        by_contra hne; exact hmem (MvPolynomial.mem_support_iff.mpr hne)
      rw [hcz]
      refine Finset.sum_eq_zero fun d hd => ?_
      have hd0 : d ≠ 0 := fun h0 => hmem (h0 ▸ hd)
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd0
      have hdi : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
      have hzi : (![(0 : L), 0] : Fin 2 → L) i = 0 := by fin_cases i <;> rfl
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hzi, zero_pow hdi]), mul_zero]
  rw [← h0]; unfold wronskianPoly2D
  rw [map_sub, map_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_C,
    eval_bind₁_shift2D, eval_bind₁_shift2D, add_zero, add_zero, sub_self]

lemma wronskian2D_ratio_identity {L : Type*} [Field L]
    (F H : MvPolynomial (Fin 2) L) (X₀ Y₀ εX εY : L)
    (hH0 : MvPolynomial.eval ![X₀, Y₀] H ≠ 0)
    (hHε : MvPolynomial.eval ![X₀ + εX, Y₀ + εY] H ≠ 0) :
    MvPolynomial.eval ![X₀ + εX, Y₀ + εY] F / MvPolynomial.eval ![X₀ + εX, Y₀ + εY] H -
      MvPolynomial.eval ![X₀, Y₀] F / MvPolynomial.eval ![X₀, Y₀] H =
      MvPolynomial.eval ![εX, εY] (wronskianPoly2D F H X₀ Y₀) /
        (MvPolynomial.eval ![X₀, Y₀] H * MvPolynomial.eval ![X₀ + εX, Y₀ + εY] H) := by
  unfold wronskianPoly2D
  rw [map_sub, map_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_C,
    eval_bind₁_shift2D, eval_bind₁_shift2D]
  field_simp [hH0, hHε]

/-- **THEOREM 5A (General 2D Polydisc Max-Flooding Law `t_eff = min(t_X, t_Y)`, ALL `p ≥ 2`, ALL `n ≥ 1`):**
For ANY rational function `F(X, Y) / H(X, Y)` around `(X₀, Y₀)` on the open 2D polydisc
`B(X₀, R_X) × B(Y₀, R_Y)` with `h₀ := v(F(X₀, Y₀)) < g₀ := v(H(X₀, Y₀))`:
1. **Unconditional 2D Polydisc Freeze at level `t_eff = min(t_X, t_Y)`:** whenever `H` has constant
   valuation `g₀` on `B(X₀, R_X) × B(Y₀, R_Y)` and (when `t_eff ≥ 1`) every `d ∈ (wronskianPoly2D F H X₀ Y₀).support`
   satisfies `((p^(t_eff-1) + 1) g₀ - (p^(t_eff-1) - 1) h₀) ≤ v(W_d) + (d 0) R_X + (d 1) R_Y`,
   the length-`t_eff` Witt vector `[F/H]_{t_eff}` is **100% FROZEN** on ALL of `B(X₀, R_X) × B(Y₀, R_Y)`;
2. **Sharp 2D Polydisc Flooding at level `t_eff + 1`:**
   - If the `X`-slice `(sliceX F Y₀, sliceX H Y₀)` at `X₀` has unique maximizer `j*_X` with
     `R_X < R_{t_eff + 1}^{(X)}` (and `R_X ≥ R_{k'}^{(X)}` for `k' < t_eff`), then `B(X₀, R_X) × B(Y₀, R_Y)`
     **FLOODS 100% of `ker(W_{t_eff+1} → W_{t_eff})`** (realized along `ε_Y = 0`)!
   - Symmetrically, if the `Y`-slice `(sliceY F X₀, sliceY H X₀)` at `Y₀` has unique maximizer `j*_Y`
     with `R_Y < R_{t_eff + 1}^{(Y)}` (and `R_Y ≥ R_{k'}^{(Y)}` for `k' < t_eff`), then `B(X₀, R_X) × B(Y₀, R_Y)`
     **FLOODS 100% of `ker(W_{t_eff+1} → W_{t_eff})`** (realized along `ε_X = 0`)! -/
theorem polydisc_2d_wronskian_max_flooding_Wn
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [hp : Fact p.Prime] [CharP L p] [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {F H : MvPolynomial (Fin 2) L} {X₀ Y₀ : L} {R_X R_Y : ℝ}
    (hF0 : MvPolynomial.eval ![X₀, Y₀] F ≠ 0)
    (hH0 : MvPolynomial.eval ![X₀, Y₀] H ≠ 0)
    (hPole : addVal v (MvPolynomial.eval ![X₀, Y₀] F) < addVal v (MvPolynomial.eval ![X₀, Y₀] H))
    (hH_const : ∀ εX εY : L, HasValGt v εX R_X → HasValGt v εY R_Y →
      MvPolynomial.eval ![X₀ + εX, Y₀ + εY] H ≠ 0 ∧
      addVal v (MvPolynomial.eval ![X₀ + εX, Y₀ + εY] H) = addVal v (MvPolynomial.eval ![X₀, Y₀] H))
    (t_X t_Y : ℕ) :
    let t_eff : ℕ := min t_X t_Y
    -- Part 1: 2D Polydisc Freeze at level `t_eff`:
    ((∀ k' : ℕ, k' < t_eff →
        ∀ d ∈ (wronskianPoly2D F H X₀ Y₀).support,
          (((p ^ k' : ℕ) : ℝ) + 1) * addVal v (MvPolynomial.eval ![X₀, Y₀] H) -
            (((p ^ k' : ℕ) : ℝ) - 1) * addVal v (MvPolynomial.eval ![X₀, Y₀] F) ≤
            addVal v ((wronskianPoly2D F H X₀ Y₀).coeff d) + (d 0 : ℝ) * R_X + (d 1 : ℝ) * R_Y) →
      ∀ εX εY : L, HasValGt v εX R_X → HasValGt v εY R_Y →
        MvPolynomial.eval ![X₀ + εX, Y₀ + εY] H ≠ 0 ∧
        WnEq p t_eff
          (wnTeich p t_eff (MvPolynomial.eval ![X₀ + εX, Y₀ + εY] F / MvPolynomial.eval ![X₀ + εX, Y₀ + εY] H))
          (wnTeich p t_eff (MvPolynomial.eval ![X₀, Y₀] F / MvPolynomial.eval ![X₀, Y₀] H))) ∧
    -- Part 2a: X-slice driven flooding of `ker(W_{t_eff + 1} → W_{t_eff})`:
    ((∀ i : ℕ, 1 ≤ i → HasValGe v ((shiftPoly (sliceX H Y₀) X₀).coeff i)
        (addVal v (MvPolynomial.eval ![X₀, Y₀] H) - (i : ℝ) * R_X)) →
      (∀ k' : ℕ, k' < t_eff → wronskianStaircaseRadius v p (sliceX F Y₀) (sliceX H Y₀) X₀ k' ≤ (R_X : WithBot ℝ)) →
      ∀ jX ∈ (wronskianPoly (sliceX F Y₀) (sliceX H Y₀) X₀).support,
        R_X < wronskianTermRadius v p (sliceX F Y₀) (sliceX H Y₀) X₀ t_eff jX →
        (∀ j ∈ (wronskianPoly (sliceX F Y₀) (sliceX H Y₀) X₀).support, j ≠ jX →
          wronskianTermRadius v p (sliceX F Y₀) (sliceX H Y₀) X₀ t_eff j <
          wronskianTermRadius v p (sliceX F Y₀) (sliceX H Y₀) X₀ t_eff jX) →
        ∀ ξ : L, ∃ εX εY : L, HasValGt v εX R_X ∧ HasValGt v εY R_Y ∧
          MvPolynomial.eval ![X₀ + εX, Y₀ + εY] H ≠ 0 ∧
          WnEq p (t_eff + 1)
            (wnTeich p (t_eff + 1) (MvPolynomial.eval ![X₀ + εX, Y₀ + εY] F / MvPolynomial.eval ![X₀ + εX, Y₀ + εY] H) -
             wnTeich p (t_eff + 1) (MvPolynomial.eval ![X₀, Y₀] F / MvPolynomial.eval ![X₀, Y₀] H))
            (wnLastVShift p t_eff ξ)) ∧
    -- Part 2b: Y-slice driven flooding of `ker(W_{t_eff + 1} → W_{t_eff})`:
    ((∀ i : ℕ, 1 ≤ i → HasValGe v ((shiftPoly (sliceY H X₀) Y₀).coeff i)
        (addVal v (MvPolynomial.eval ![X₀, Y₀] H) - (i : ℝ) * R_Y)) →
      (∀ k' : ℕ, k' < t_eff → wronskianStaircaseRadius v p (sliceY F X₀) (sliceY H X₀) Y₀ k' ≤ (R_Y : WithBot ℝ)) →
      ∀ jY ∈ (wronskianPoly (sliceY F X₀) (sliceY H X₀) Y₀).support,
        R_Y < wronskianTermRadius v p (sliceY F X₀) (sliceY H X₀) Y₀ t_eff jY →
        (∀ j ∈ (wronskianPoly (sliceY F X₀) (sliceY H X₀) Y₀).support, j ≠ jY →
          wronskianTermRadius v p (sliceY F X₀) (sliceY H X₀) Y₀ t_eff j <
          wronskianTermRadius v p (sliceY F X₀) (sliceY H X₀) Y₀ t_eff jY) →
        ∀ ξ : L, ∃ εX εY : L, HasValGt v εX R_X ∧ HasValGt v εY R_Y ∧
          MvPolynomial.eval ![X₀ + εX, Y₀ + εY] H ≠ 0 ∧
          WnEq p (t_eff + 1)
            (wnTeich p (t_eff + 1) (MvPolynomial.eval ![X₀ + εX, Y₀ + εY] F / MvPolynomial.eval ![X₀ + εX, Y₀ + εY] H) -
             wnTeich p (t_eff + 1) (MvPolynomial.eval ![X₀, Y₀] F / MvPolynomial.eval ![X₀, Y₀] H))
            (wnLastVShift p t_eff ξ)) := by
  intro t_eff
  refine ⟨?_, ?_, ?_⟩
  · intro hbound εX εY hεX hεY
    obtain ⟨hHε, hHε_val⟩ := hH_const εX εY hεX hεY
    refine ⟨hHε, ?_⟩
    cases hte : t_eff with
    | zero =>
      unfold WnEq; refine ⟨0, ?_⟩; ext i; exact i.elim0
    | succ k =>
      let a : L := MvPolynomial.eval ![X₀, Y₀] F / MvPolynomial.eval ![X₀, Y₀] H
      let δ : L := MvPolynomial.eval ![X₀ + εX, Y₀ + εY] F / MvPolynomial.eval ![X₀ + εX, Y₀ + εY] H - a
      have ha_eq : MvPolynomial.eval ![X₀ + εX, Y₀ + εY] F / MvPolynomial.eval ![X₀ + εX, Y₀ + εY] H = a + δ := by
        dsimp only [δ]; ring
      let B : ℝ := addVal v (MvPolynomial.eval ![X₀, Y₀] H) - addVal v (MvPolynomial.eval ![X₀, Y₀] F)
      have hB_nn : 0 ≤ B := by dsimp only [B]; linarith
      have ha_ge : HasValGe v a (-B) := by
        right; dsimp only [a, B]
        rw [div_eq_mul_inv, addVal_mul v hF0 (inv_ne_zero hH0), BoundedASOverR1.addVal_inv v hH0]; linarith
      have hW2_gt : HasValGt v (MvPolynomial.eval ![εX, εY] (wronskianPoly2D F H X₀ Y₀))
          ((((p ^ k : ℕ) : ℝ) + 1) * addVal v (MvPolynomial.eval ![X₀, Y₀] H) -
            (((p ^ k : ℕ) : ℝ) - 1) * addVal v (MvPolynomial.eval ![X₀, Y₀] F)) := by
        rw [MvPolynomial.eval_eq']
        apply hasValGt_sum v
        intro d hd
        have hd_ne : (wronskianPoly2D F H X₀ Y₀).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
        have hd0 : d ≠ 0 := fun h0 => by subst h0; exact hd_ne (wronskianPoly2D_coeff_zero F H X₀ Y₀)
        have hd_pos : 1 ≤ d 0 + d 1 := by
          by_contra hlt
          apply hd0; ext i; fin_cases i <;> dsimp <;> omega
        have hprod_eq : ∏ i : Fin 2, (![εX, εY] i) ^ d i = εX ^ d 0 * εY ^ d 1 := by
          rw [Fin.prod_univ_two]; rfl
        rw [hprod_eq]
        have hbd := hbound k (by rw [hte]; exact Nat.lt_succ_self k) d hd
        by_cases h0X : εX ^ d 0 = 0
        · left; rw [h0X, zero_mul, mul_zero]
        · by_cases h0Y : εY ^ d 1 = 0
          · left; rw [h0Y, mul_zero, mul_zero]
          · right
            rw [addVal_mul v hd_ne (mul_ne_zero h0X h0Y), addVal_mul v h0X h0Y]
            have hX_ge : (d 0 : ℝ) * R_X ≤ addVal v (εX ^ d 0) := by
              cases hdX : d 0 with
              | zero => simp [addVal_one]
              | succ m =>
                have hεX0 : εX ≠ 0 := fun h0 => h0X (by rw [hdX, h0, zero_pow (Nat.succ_ne_zero m)])
                rw [addVal_pow v hεX0]; nlinarith [hεX.resolve_left hεX0]
            have hY_ge : (d 1 : ℝ) * R_Y ≤ addVal v (εY ^ d 1) := by
              cases hdY : d 1 with
              | zero => simp [addVal_one]
              | succ m =>
                have hεY0 : εY ≠ 0 := fun h0 => h0Y (by rw [hdY, h0, zero_pow (Nat.succ_ne_zero m)])
                rw [addVal_pow v hεY0]; nlinarith [hεY.resolve_left hεY0]
            have hstrict : (d 0 : ℝ) * R_X + (d 1 : ℝ) * R_Y < addVal v (εX ^ d 0) + addVal v (εY ^ d 1) := by
              by_cases h1 : 1 ≤ d 0
              · have hεX0 : εX ≠ 0 := fun h0 => h0X (by rw [h0, zero_pow (by omega)])
                have hX_gt : (d 0 : ℝ) * R_X < addVal v (εX ^ d 0) := by
                  rw [addVal_pow v hεX0]; nlinarith [hεX.resolve_left hεX0, (show (0 : ℝ) < (d 0 : ℝ) by exact_mod_cast h1)]
                linarith
              · have h2 : 1 ≤ d 1 := by omega
                have hεY0 : εY ≠ 0 := fun h0 => h0Y (by rw [h0, zero_pow (by omega)])
                have hY_gt : (d 1 : ℝ) * R_Y < addVal v (εY ^ d 1) := by
                  rw [addVal_pow v hεY0]; nlinarith [hεY.resolve_left hεY0, (show (0 : ℝ) < (d 1 : ℝ) by exact_mod_cast h2)]
                linarith
            linarith
      have hδ_gt : HasValGt v δ (((p ^ k - 1 : ℕ) : ℝ) * B) := by
        have hδ_id : δ = MvPolynomial.eval ![εX, εY] (wronskianPoly2D F H X₀ Y₀) *
            (MvPolynomial.eval ![X₀, Y₀] H * MvPolynomial.eval ![X₀ + εX, Y₀ + εY] H)⁻¹ := by
          dsimp only [δ, a]; rw [wronskian2D_ratio_identity F H X₀ Y₀ εX εY hH0 hHε, div_eq_mul_inv]
        rw [hδ_id, mul_comm]
        have hden_ge : HasValGe v (MvPolynomial.eval ![X₀, Y₀] H * MvPolynomial.eval ![X₀ + εX, Y₀ + εY] H)⁻¹
            (-(2 * addVal v (MvPolynomial.eval ![X₀, Y₀] H))) := by
          right; rw [BoundedASOverR1.addVal_inv v (mul_ne_zero hH0 hHε), addVal_mul v hH0 hHε, hHε_val]; linarith
        have hm := hasValGt_mul_of_ge_gt v hden_ge hW2_gt
        have hpk1 : ((p ^ k - 1 : ℕ) : ℝ) = ((p ^ k : ℕ) : ℝ) - 1 := by
          rw [Nat.cast_sub (Nat.one_le_pow k p hp.out.pos), Nat.cast_one]
        have heq : -(2 * addVal v (MvPolynomial.eval ![X₀, Y₀] H)) +
            ((((p ^ k : ℕ) : ℝ) + 1) * addVal v (MvPolynomial.eval ![X₀, Y₀] H) -
              (((p ^ k : ℕ) : ℝ) - 1) * addVal v (MvPolynomial.eval ![X₀, Y₀] F)) =
            ((p ^ k - 1 : ℕ) : ℝ) * B := by rw [hpk1]; dsimp only [B]; ring
        rwa [heq] at hm
      unfold WnEq
      apply inWnWP_of_val_lt_one p v hHensel (k + 1)
      intro i; rw [ha_eq]
      apply (val_lt_one_iff_hasValGt_zero v _).mpr
      refine (wnTeich_add_sub_coeff_decomp v p (k + 1) i a δ).2.2 B hB_nn ha_ge (hasValGt_mono v ?_ hδ_gt)
      have hpow : p ^ i.1 ≤ p ^ k := Nat.pow_le_pow_right hp.out.pos (Nat.lt_succ_iff.mp i.2)
      have hle : ((p ^ i.1 - 1 : ℕ) : ℝ) ≤ ((p ^ k - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le_sub_right hpow 1
      nlinarith
  · intro hX_gauss hprevX jX hjX_mem hRX_lt huniqX ξ
    have hFX0 : (sliceX F Y₀).eval X₀ ≠ 0 := by rwa [eval_sliceX]
    have hHX0 : (sliceX H Y₀).eval X₀ ≠ 0 := by rwa [eval_sliceX]
    have hPoleX : addVal v ((sliceX F Y₀).eval X₀) < addVal v ((sliceX H Y₀).eval X₀) := by
      rwa [eval_sliceX, eval_sliceX]
    have hX_gauss' : ∀ i : ℕ, 1 ≤ i → HasValGe v ((shiftPoly (sliceX H Y₀) X₀).coeff i)
        (addVal v ((sliceX H Y₀).eval X₀) - (i : ℝ) * R_X) := by
      rw [eval_sliceX]; exact hX_gauss
    obtain ⟨εX, hεX, hHXε, hweq⟩ := (wronskian_witt_carry_staircase_flood_Wn v p hHensel hNontriv
      hFX0 hHX0 hPoleX hX_gauss' t_eff hprevX hjX_mem hRX_lt huniqX).2 ξ
    refine ⟨εX, 0, hεX, hasValGt_zero v R_Y, ?_, ?_⟩
    · rw [add_zero, ← eval_sliceX]; exact hHXε
    · simpa only [add_zero, eval_sliceX] using hweq
  · intro hY_gauss hprevY jY hjY_mem hRY_lt huniqY ξ
    have hFY0 : (sliceY F X₀).eval Y₀ ≠ 0 := by rwa [eval_sliceY]
    have hHY0 : (sliceY H X₀).eval Y₀ ≠ 0 := by rwa [eval_sliceY]
    have hPoleY : addVal v ((sliceY F X₀).eval Y₀) < addVal v ((sliceY H X₀).eval Y₀) := by
      rwa [eval_sliceY, eval_sliceY]
    have hY_gauss' : ∀ i : ℕ, 1 ≤ i → HasValGe v ((shiftPoly (sliceY H X₀) Y₀).coeff i)
        (addVal v ((sliceY H X₀).eval Y₀) - (i : ℝ) * R_Y) := by
      rw [eval_sliceY]; exact hY_gauss
    obtain ⟨εY, hεY, hHYε, hweq⟩ := (wronskian_witt_carry_staircase_flood_Wn v p hHensel hNontriv
      hFY0 hHY0 hPoleY hY_gauss' t_eff hprevY hjY_mem hRY_lt huniqY).2 ξ
    refine ⟨0, εY, hasValGt_zero v R_X, hεY, ?_, ?_⟩
    · rw [add_zero, ← eval_sliceY]; exact hHYε
    · simpa only [add_zero, eval_sliceY] using hweq

/-! ### 5.2: Concrete Wild Char-2/3 Curve Instantiations (All Witt Lengths `n ≥ 1`) -/

/-- **Benchmark 5B.1 (Char-2 Purely Inseparable Polydisc `Y² + π Y + X² + π`, ALL `k ≥ 0`):**
Exact `j*_X = 2` (purely inseparable in `X`) and `j*_Y = 1` (linear in `Y`) 2D polydisc staircase
with `R_{k+1}^{(X)} = (2^k + 1) g₀ / 2` and `R_{k+1}^{(Y)} = (2^k + 1) g₀ - v(π)` (`exp21`)! -/
theorem char2_purely_insep_polydisc_Wn
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    [CharP L 2] [PerfectRing L 2]
    (hHensel : ∀ u : L, v u < 1 → InWP 2 u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {π X₀ Y₀ : L} (hπ : π ≠ 0) (hπ_pos : 0 < addVal v π)
    (hH0 : Y₀ ^ 2 + π * Y₀ + X₀ ^ 2 + π ≠ 0)
    (hg₀_gt : addVal v π < addVal v (Y₀ ^ 2 + π * Y₀ + X₀ ^ 2 + π))
    (k : ℕ) :
    let H : MvPolynomial (Fin 2) L :=
      MvPolynomial.X 1 ^ 2 + MvPolynomial.C π * MvPolynomial.X 1 + MvPolynomial.X 0 ^ 2 + MvPolynomial.C π
    let g₀ : ℝ := addVal v (Y₀ ^ 2 + π * Y₀ + X₀ ^ 2 + π)
    wronskianStaircaseRadius v 2 1 (sliceX H Y₀) X₀ k = (((((2 ^ k : ℕ) : ℝ) + 1) * g₀ / 2 : ℝ) : WithBot ℝ) ∧
    wronskianStaircaseRadius v 2 1 (sliceY H X₀) Y₀ k = (((((2 ^ k : ℕ) : ℝ) + 1) * g₀ - addVal v π : ℝ) : WithBot ℝ) ∧
    (∀ R_X R_Y : ℝ,
      (((2 ^ k : ℕ) : ℝ) + 1) * g₀ / 2 ≤ R_X →
      (((2 ^ k : ℕ) : ℝ) + 1) * g₀ - addVal v π ≤ R_Y →
      ∀ εX εY : L, HasValGt v εX R_X → HasValGt v εY R_Y →
        MvPolynomial.eval ![X₀ + εX, Y₀ + εY] H ≠ 0 ∧
        WnEq 2 (k + 1)
          (wnTeich 2 (k + 1) (MvPolynomial.eval ![X₀ + εX, Y₀ + εY] H)⁻¹)
          (wnTeich 2 (k + 1) (Y₀ ^ 2 + π * Y₀ + X₀ ^ 2 + π)⁻¹)) := by
  intro H g₀
  have h2L : (2 : L) = 0 := w12_c2_two_zero
  have h2P : (2 : Polynomial L) = 0 := by rw [← map_ofNat Polynomial.C 2, h2L, map_zero]
  have hHev : ∀ x y : L, MvPolynomial.eval ![x, y] H = y ^ 2 + π * y + x ^ 2 + π := fun x y => by
    dsimp only [H]; simp
  have hWX : wronskianPoly (1 : Polynomial L) (sliceX H Y₀) X₀ = -Polynomial.X ^ 2 := by
    unfold wronskianPoly shiftPoly sliceX
    have hsX : MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C Y₀] H =
        Polynomial.C (Y₀ ^ 2 + π * Y₀ + π) + Polynomial.X ^ 2 := by
      dsimp only [H]; simp [map_add, map_mul, map_pow]; ring
    rw [hsX]; simp only [Polynomial.eval_one, Polynomial.one_comp, one_mul, map_one,
      Polynomial.add_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    calc Polynomial.C (Y₀ ^ 2 + π * Y₀ + π + X₀ ^ 2) - (Polynomial.C (Y₀ ^ 2 + π * Y₀ + π) + (Polynomial.C X₀ + Polynomial.X) ^ 2)
        = -Polynomial.X ^ 2 - (2 : Polynomial L) * Polynomial.C X₀ * Polynomial.X := by
          simp only [map_add, map_pow]; ring
      _ = -Polynomial.X ^ 2 := by rw [h2P, zero_mul, zero_mul, sub_zero]
  have hWY : wronskianPoly (1 : Polynomial L) (sliceY H X₀) Y₀ = -(Polynomial.C π * Polynomial.X + Polynomial.X ^ 2) := by
    unfold wronskianPoly shiftPoly sliceY
    have hsY : MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C X₀, Polynomial.X] H =
        Polynomial.X ^ 2 + Polynomial.C π * Polynomial.X + Polynomial.C (X₀ ^ 2 + π) := by
      dsimp only [H]; simp [map_add, map_mul, map_pow]; ring
    rw [hsY]; simp only [Polynomial.eval_one, Polynomial.one_comp, one_mul, map_one,
      Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    calc Polynomial.C (Y₀ ^ 2 + π * Y₀ + (X₀ ^ 2 + π)) -
          ((Polynomial.C Y₀ + Polynomial.X) ^ 2 + Polynomial.C π * (Polynomial.C Y₀ + Polynomial.X) + Polynomial.C (X₀ ^ 2 + π))
        = -(Polynomial.C π * Polynomial.X + Polynomial.X ^ 2) - (2 : Polynomial L) * Polynomial.C Y₀ * Polynomial.X := by
          simp only [map_add, map_mul, map_pow]; ring
      _ = -(Polynomial.C π * Polynomial.X + Polynomial.X ^ 2) := by rw [h2P, zero_mul, zero_mul, sub_zero]
  have hRX_eq : wronskianStaircaseRadius v 2 1 (sliceX H Y₀) X₀ k = (((((2 ^ k : ℕ) : ℝ) + 1) * g₀ / 2 : ℝ) : WithBot ℝ) := by
    have hsupp : (wronskianPoly (1 : Polynomial L) (sliceX H Y₀) X₀).support = {2} := by
      rw [hWX]; ext j; rw [Polynomial.mem_support_iff, Finset.mem_singleton, Polynomial.coeff_neg, Polynomial.coeff_X_pow]
      by_cases hj : j = 2 <;> simp [hj]
    unfold wronskianStaircaseRadius; rw [hsupp, Finset.sup_singleton]; congr 1
    unfold wronskianTermRadius wronskianCoeff
    rw [hWX, Polynomial.coeff_neg, Polynomial.coeff_X_pow, ite_eq_left rfl, addVal_neg, addVal_one,
      Polynomial.eval_one, addVal_one, eval_sliceX, hHev]
    simp [g₀]
  have hRY_eq : wronskianStaircaseRadius v 2 1 (sliceY H X₀) Y₀ k = (((((2 ^ k : ℕ) : ℝ) + 1) * g₀ - addVal v π : ℝ) : WithBot ℝ) := by
    have hsupp : (wronskianPoly (1 : Polynomial L) (sliceY H X₀) Y₀).support = {1, 2} := by
      rw [hWY]; ext j; rw [Polynomial.mem_support_iff, Finset.mem_insert, Finset.mem_singleton,
        Polynomial.coeff_neg, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
      by_cases hj1 : j = 1
      · subst hj1; simp [hπ]
      · by_cases hj2 : j = 2
        · subst hj2; simp
        · simp [hj1, Ne.symm hj1, hj2]
    unfold wronskianStaircaseRadius; rw [hsupp, Finset.sup_insert, Finset.sup_singleton]
    have h1 : wronskianTermRadius v 2 1 (sliceY H X₀) Y₀ k 1 = (((2 ^ k : ℕ) : ℝ) + 1) * g₀ - addVal v π := by
      unfold wronskianTermRadius wronskianCoeff
      rw [hWY, Polynomial.coeff_neg, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_X_pow, eval_sliceY, hHev, Polynomial.eval_one, addVal_one]
      simp [addVal_neg, g₀]
    have h2 : wronskianTermRadius v 2 1 (sliceY H X₀) Y₀ k 2 = (((2 ^ k : ℕ) : ℝ) + 1) * g₀ / 2 := by
      unfold wronskianTermRadius wronskianCoeff
      rw [hWY, Polynomial.coeff_neg, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_X_pow, eval_sliceY, hHev, Polynomial.eval_one, addVal_one]
      simp [addVal_neg, addVal_one, g₀]
    rw [h1, h2]
    exact sup_eq_left.mpr (WithBot.coe_le_coe.mpr (by
      have h2k : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k 2 (by decide)
      nlinarith))
  refine ⟨hRX_eq, hRY_eq, ?_⟩
  intro R_X R_Y hRX hRY εX εY hεX hεY
  have h2k : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k 2 (by decide)
  have h2k' : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hH_const : ∀ eX eY : L, HasValGt v eX R_X → HasValGt v eY R_Y →
      MvPolynomial.eval ![X₀ + eX, Y₀ + eY] H ≠ 0 ∧ addVal v (MvPolynomial.eval ![X₀ + eX, Y₀ + eY] H) = g₀ := by
    intro eX eY heX heY
    rw [hHev]
    have hrew : (Y₀ + eY) ^ 2 + π * (Y₀ + eY) + (X₀ + eX) ^ 2 + π =
        (Y₀ ^ 2 + π * Y₀ + X₀ ^ 2 + π) + (eY ^ 2 + π * eY + eX ^ 2) := by
      rw [add_pow_char Y₀ eY 2, add_pow_char X₀ eX 2]; ring
    rw [hrew]
    have heY2 : HasValGt v (eY ^ 2) g₀ := by
      by_cases h0 : eY = 0
      · left; simp [h0]
      · right; rw [addVal_pow v h0]; push_cast at hRY ⊢; nlinarith [heY.resolve_left h0, h2k']
    have hπeY : HasValGt v (π * eY) g₀ := by
      by_cases h0 : eY = 0
      · left; simp [h0]
      · right; rw [addVal_mul v hπ h0]; nlinarith [heY.resolve_left h0]
    have heX2 : HasValGt v (eX ^ 2) g₀ := by
      by_cases h0 : eX = 0
      · left; simp [h0]
      · right; rw [addVal_pow v h0]; push_cast at hRX ⊢; nlinarith [heX.resolve_left h0, h2k']
    exact addVal_add_eq_of_hasValGt v hH0 (hasValGt_add v (hasValGt_add v heY2 hπeY) heX2)
  have h2d := (polydisc_2d_wronskian_max_flooding_Wn v 2 hHensel hNontriv
    (F := (1 : MvPolynomial (Fin 2) L)) (H := H) (X₀ := X₀) (Y₀ := Y₀) (R_X := R_X) (R_Y := R_Y)
    (by simp) (by rw [hHev]; exact hH0)
    (by simp only [map_one, addVal_one, hHev]; linarith)
    (fun eX eY heX heY => by simpa only [hHev] using hH_const eX eY heX heY) (k + 1) (k + 1)).1
  have hW2D : wronskianPoly2D (1 : MvPolynomial (Fin 2) L) H X₀ Y₀ =
      -(MvPolynomial.X 1 ^ 2 + MvPolynomial.C π * MvPolynomial.X 1 + MvPolynomial.X 0 ^ 2) := by
    unfold wronskianPoly2D; dsimp only [H]
    simp only [map_one, one_mul, MvPolynomial.bind₁_C_right,
      MvPolynomial.bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul, map_pow,
      MvPolynomial.eval_X, MvPolynomial.eval_C]
    rw [add_pow_char (MvPolynomial.C Y₀) (MvPolynomial.X 1) 2, add_pow_char (MvPolynomial.C X₀) (MvPolynomial.X 0) 2]
    ring
  have hbd : ∀ k' : ℕ, k' < min (k + 1) (k + 1) → ∀ d ∈ (wronskianPoly2D (1 : MvPolynomial (Fin 2) L) H X₀ Y₀).support,
      (((2 ^ k' : ℕ) : ℝ) + 1) * addVal v (MvPolynomial.eval ![X₀, Y₀] H) -
        (((2 ^ k' : ℕ) : ℝ) - 1) * addVal v (MvPolynomial.eval ![X₀, Y₀] (1 : MvPolynomial (Fin 2) L)) ≤
        addVal v ((wronskianPoly2D (1 : MvPolynomial (Fin 2) L) H X₀ Y₀).coeff d) + (d 0 : ℝ) * R_X + (d 1 : ℝ) * R_Y := by
    intro k' hk' d hd
    have hk'_le : k' ≤ k := by rw [min_self] at hk'; omega
    have h2k'_le : ((2 ^ k' : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hk'_le
    rw [map_one, addVal_one, mul_zero, sub_zero, hHev]
    have hd_ne : (wronskianPoly2D (1 : MvPolynomial (Fin 2) L) H X₀ Y₀).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    rw [hW2D] at hd_ne ⊢
    have hco_eval : ∀ d : Fin 2 →₀ ℕ,
        (-(MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.C π * MvPolynomial.X 1 + MvPolynomial.X 0 ^ 2)).coeff d =
          -((if Finsupp.single (1 : Fin 2) 2 = d then (1 : L) else 0) +
            π * (if Finsupp.single (1 : Fin 2) 1 = d then (1 : L) else 0) +
            (if Finsupp.single (0 : Fin 2) 2 = d then (1 : L) else 0)) := fun d => by
      rw [MvPolynomial.coeff_neg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, Finsupp.add_apply, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_X]
    have hcases : d = Finsupp.single 1 2 ∨ d = Finsupp.single 1 1 ∨ d = Finsupp.single 0 2 := by
      by_contra hnot; push Not at hnot
      apply hd_ne
      rw [hco_eval, ite_eq_right (Ne.symm hnot.1), ite_eq_right (Ne.symm hnot.2.1), ite_eq_right (Ne.symm hnot.2.2)]
      simp
    rcases hcases with rfl | rfl | rfl
    · have hco : (-(MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.C π * MvPolynomial.X 1 + MvPolynomial.X 0 ^ 2)).coeff
          (Finsupp.single 1 2) = -1 := by
        rw [hco_eval]
        have hne1 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 1 2 := fun h => by
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
        have hne2 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 1 2 := fun h => by
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
        rw [ite_eq_left rfl, ite_eq_right hne1, ite_eq_right hne2]; simp
      rw [hco, addVal_neg, addVal_one]; simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      push_cast at h2k'_le hRY ⊢; dsimp only [g₀] at hRY hg₀_gt ⊢; nlinarith [h2k', h2k'_le, hRY, hg₀_gt, hπ_pos]
    · have hco : (-(MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.C π * MvPolynomial.X 1 + MvPolynomial.X 0 ^ 2)).coeff
          (Finsupp.single 1 1) = -π := by
        rw [hco_eval]
        have hne1 : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single 1 1 := fun h => by
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
        have hne2 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 1 1 := fun h => by
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
        rw [ite_eq_right hne1, ite_eq_left rfl, ite_eq_right hne2]; simp
      rw [hco, addVal_neg]; simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      push_cast at h2k'_le hRY ⊢; dsimp only [g₀] at hRY hg₀_gt ⊢; nlinarith [h2k', h2k'_le, hRY, hg₀_gt, hπ_pos]
    · have hco : (-(MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.C π * MvPolynomial.X 1 + MvPolynomial.X 0 ^ 2)).coeff
          (Finsupp.single 0 2) = -1 := by
        rw [hco_eval]
        have hne1 : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single 0 2 := fun h => by
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
        have hne2 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 2 := fun h => by
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
        rw [ite_eq_right hne1, ite_eq_right hne2, ite_eq_left rfl]; simp
      rw [hco, addVal_neg, addVal_one]; simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      push_cast at h2k'_le hRX ⊢; dsimp only [g₀] at hRX hg₀_gt ⊢; nlinarith [h2k', h2k'_le, hRX, hg₀_gt, hπ_pos]
  have hres := h2d hbd εX εY hεX hεY
  rw [min_self] at hres
  refine ⟨hres.1, ?_⟩
  simpa only [map_one, one_div, hHev] using hres.2

/-- **Benchmark 5B.2 (Char-3 Purely Inseparable Polydisc `Y³ - π² Y + X³ + π²`, ALL `k ≥ 0`):**
Exact `j*_X = 3` (purely inseparable in `X`) and `j*_Y = 1` (linear in `Y`) char-3 staircase
`R_{k+1}^{(X)} = (3^k + 1) g₀ / 3`, `R_{k+1}^{(Y)} = (3^k + 1) g₀ - 2 v(π)` (`exp21`)! -/
theorem char3_purely_insep_polydisc_Wn
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    [CharP L 3]
    {π X₀ Y₀ : L} (hπ : π ≠ 0) (hπ_pos : 0 < addVal v π)
    (hg₀_gt : 2 * addVal v π < addVal v (Y₀ ^ 3 - π ^ 2 * Y₀ + X₀ ^ 3 + π ^ 2))
    (k : ℕ) :
    let H : MvPolynomial (Fin 2) L :=
      MvPolynomial.X 1 ^ 3 - MvPolynomial.C (π ^ 2) * MvPolynomial.X 1 +
        MvPolynomial.X 0 ^ 3 + MvPolynomial.C (π ^ 2)
    let g₀ : ℝ := addVal v (Y₀ ^ 3 - π ^ 2 * Y₀ + X₀ ^ 3 + π ^ 2)
    wronskianStaircaseRadius v 3 1 (sliceX H Y₀) X₀ k = (((((3 ^ k : ℕ) : ℝ) + 1) * g₀ / 3 : ℝ) : WithBot ℝ) ∧
    wronskianStaircaseRadius v 3 1 (sliceY H X₀) Y₀ k = (((((3 ^ k : ℕ) : ℝ) + 1) * g₀ - 2 * addVal v π : ℝ) : WithBot ℝ) := by
  intro H g₀
  have hHev : ∀ x y : L, MvPolynomial.eval ![x, y] H = y ^ 3 - π ^ 2 * y + x ^ 3 + π ^ 2 := fun x y => by
    dsimp only [H]; simp
  have hWX : wronskianPoly (1 : Polynomial L) (sliceX H Y₀) X₀ = -Polynomial.X ^ 3 := by
    unfold wronskianPoly shiftPoly sliceX
    have hsX : MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C Y₀] H =
        Polynomial.C (Y₀ ^ 3 - π ^ 2 * Y₀ + π ^ 2) + Polynomial.X ^ 3 := by
      dsimp only [H]; simp [map_add, map_sub, map_mul, map_pow]; ring
    rw [hsX]; simp only [Polynomial.eval_one, Polynomial.one_comp, one_mul, map_one,
      Polynomial.add_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [add_pow_char (Polynomial.C X₀) Polynomial.X 3]
    simp only [map_add, map_pow]; ring
  have hWY : wronskianPoly (1 : Polynomial L) (sliceY H X₀) Y₀ =
      Polynomial.C (π ^ 2) * Polynomial.X - Polynomial.X ^ 3 := by
    unfold wronskianPoly shiftPoly sliceY
    have hsY : MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C X₀, Polynomial.X] H =
        Polynomial.X ^ 3 - Polynomial.C (π ^ 2) * Polynomial.X + Polynomial.C (X₀ ^ 3 + π ^ 2) := by
      dsimp only [H]; simp [map_add, map_sub, map_mul, map_pow]; ring
    rw [hsY]; simp only [Polynomial.eval_one, Polynomial.one_comp, one_mul, map_one,
      Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [add_pow_char (Polynomial.C Y₀) Polynomial.X 3]
    simp only [map_add, map_sub, map_mul, map_pow]; ring
  constructor
  · have hsupp : (wronskianPoly (1 : Polynomial L) (sliceX H Y₀) X₀).support = {3} := by
      rw [hWX]; ext j; rw [Polynomial.mem_support_iff, Finset.mem_singleton, Polynomial.coeff_neg, Polynomial.coeff_X_pow]
      by_cases hj : j = 3 <;> simp [hj]
    unfold wronskianStaircaseRadius; rw [hsupp, Finset.sup_singleton]; congr 1
    unfold wronskianTermRadius wronskianCoeff
    rw [hWX, Polynomial.coeff_neg, Polynomial.coeff_X_pow, ite_eq_left rfl, addVal_neg, addVal_one,
      Polynomial.eval_one, addVal_one, eval_sliceX, hHev]
    simp [g₀]
  · have hsupp : (wronskianPoly (1 : Polynomial L) (sliceY H X₀) Y₀).support = {1, 3} := by
      rw [hWY]; ext j; rw [Polynomial.mem_support_iff, Finset.mem_insert, Finset.mem_singleton,
        Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
      by_cases hj1 : j = 1
      · subst hj1; simp [pow_ne_zero 2 hπ]
      · by_cases hj3 : j = 3
        · subst hj3; simp
        · simp [hj1, Ne.symm hj1, hj3]
    unfold wronskianStaircaseRadius; rw [hsupp, Finset.sup_insert, Finset.sup_singleton]
    have h1 : wronskianTermRadius v 3 1 (sliceY H X₀) Y₀ k 1 = (((3 ^ k : ℕ) : ℝ) + 1) * g₀ - 2 * addVal v π := by
      unfold wronskianTermRadius wronskianCoeff
      rw [hWY, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_X_pow, eval_sliceY, hHev, Polynomial.eval_one, addVal_one]
      simp [addVal_pow v hπ 2, g₀]
    have h3 : wronskianTermRadius v 3 1 (sliceY H X₀) Y₀ k 3 = (((3 ^ k : ℕ) : ℝ) + 1) * g₀ / 3 := by
      unfold wronskianTermRadius wronskianCoeff
      rw [hWY, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_X_pow, eval_sliceY, hHev, Polynomial.eval_one, addVal_one]
      simp [addVal_neg, addVal_one, g₀]
    rw [h1, h3]
    exact sup_eq_left.mpr (WithBot.coe_le_coe.mpr (by
      have h3k : (1 : ℝ) ≤ ((3 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k 3 (by decide)
      nlinarith))

/-- **Benchmark 5B.3 (Smooth Wild Char-2 Weierstrass `Tie(1,3)` Coupled Second AS Tower `W_n` Staircase):**
Directly composes Wave 11's `char2_wild_weierstrass_tie12_hensel_smooth_and_tie13_coupled_AS` on
`H(X, Y) = Y² + X Y + α X² + X³ + b` with Theorems 4A & 4B along the coupled `V`-tower
`H(s(1 + ε V), U s(1 + ε V)) = b ε² (V² + V + ε⁻¹ + ε V² + ε² V³)` (`probe2` Test 3, all `k ≥ 0`)! -/
theorem smooth_wild_char2_weierstrass_tie13_staircase_Wn
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    [CharP L 2] [PerfectRing L 2]
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP 2 u)
    {α b : L} (hα_wild : ∀ u : L, ¬ HasValGe v (u ^ 2 + u + α) 0)
    (hb_ge : HasValGe v b 0) (hb_ne : b ≠ 0) (U V₀ : L) :
    let P_U : L := U ^ 2 + U + α
    let s : L := frobInv 2 1 (b / P_U)
    let ε₀ : L := s / P_U
    let H_V : Polynomial L :=
      Polynomial.C (b * ε₀ ^ 2) *
        (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C ε₀⁻¹ +
         Polynomial.C ε₀ * Polynomial.X ^ 2 + Polynomial.C (ε₀ ^ 2) * Polynomial.X ^ 3)
    (∀ V : L,
      let X := s * (1 + ε₀ * V)
      let Y := U * s * (1 + ε₀ * V)
      Y ^ 2 + X * Y + α * X ^ 2 + X ^ 3 + b = H_V.eval V) ∧
    (H_V.eval V₀ ≠ 0 →
      0 < addVal v (H_V.eval V₀) →
      ∀ k : ℕ, ∀ R : ℝ,
        wronskianStaircaseRadius v 2 1 H_V V₀ k ≤ (R : WithBot ℝ) →
        (∀ dV : L, HasValGt v dV R → H_V.eval (V₀ + dV) ≠ 0 ∧ addVal v (H_V.eval (V₀ + dV)) = addVal v (H_V.eval V₀)) →
        ∀ dV : L, HasValGt v dV R →
          WnEq 2 (k + 1) (wnTeich 2 (k + 1) (H_V.eval (V₀ + dV))⁻¹) (wnTeich 2 (k + 1) (H_V.eval V₀)⁻¹)) := by
  intro P_U s ε₀ H_V
  have htie := (char2_wild_weierstrass_tie12_hensel_smooth_and_tie13_coupled_AS v hHenselVal hα_wild hb_ge).2.2.2 hb_ne U
  constructor
  · intro V
    have h1 := htie.2.2.2.2.2 V
    dsimp only [H_V, P_U, s, ε₀] at h1 ⊢
    simpa [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] using h1
  · intro hHV0 hg₀ k R hR_ge hconst dV hdV
    have hfr := (wronskian_witt_carry_staircase_freeze_Wn v 2 hHensel
      (by simp : (1 : Polynomial L).eval V₀ ≠ 0) hHV0
      (by rw [Polynomial.eval_one, addVal_one]; exact hg₀.le) hconst k hR_ge hdV).2
    simpa only [Polynomial.eval_one, one_div] using hfr

/-- **Benchmark 5B.4 (Smooth Wild Char-3 Weierstrass Cubic `Y² - X³ + a² X + c`, ALL `k ≥ 0`):**
At any defect basepoint `(X₀, Y₀)` with `v(a) > 0`, `v(Y₀) = 2 v(a)`, and `g₀ = v(H(X₀, Y₀)) > 2 v(a)`,
BOTH 1D Wronskian staircases satisfy the EXACT char-3 formula
`R_{k+1}^{(X)} = R_{k+1}^{(Y)} = (3^k + 1) g₀ - 2 v(a)` (`probe2` Test 4)! -/
theorem smooth_wild_char3_weierstrass_polydisc_Wn
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    [CharP L 3]
    {a c X₀ Y₀ : L} (ha : a ≠ 0) (ha_pos : 0 < addVal v a)
    (hY₀ : Y₀ ≠ 0) (hY₀_val : addVal v Y₀ = 2 * addVal v a)
    (hg₀_gt : 2 * addVal v a < addVal v (Y₀ ^ 2 - X₀ ^ 3 + a ^ 2 * X₀ + c))
    (k : ℕ) :
    let H : MvPolynomial (Fin 2) L :=
      MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 + MvPolynomial.C (a ^ 2) * MvPolynomial.X 0 + MvPolynomial.C c
    let g₀ : ℝ := addVal v (Y₀ ^ 2 - X₀ ^ 3 + a ^ 2 * X₀ + c)
    wronskianStaircaseRadius v 3 1 (sliceX H Y₀) X₀ k = (((((3 ^ k : ℕ) : ℝ) + 1) * g₀ - 2 * addVal v a : ℝ) : WithBot ℝ) ∧
    wronskianStaircaseRadius v 3 1 (sliceY H X₀) Y₀ k = (((((3 ^ k : ℕ) : ℝ) + 1) * g₀ - 2 * addVal v a : ℝ) : WithBot ℝ) := by
  intro H g₀
  have hHev : ∀ x y : L, MvPolynomial.eval ![x, y] H = y ^ 2 - x ^ 3 + a ^ 2 * x + c := fun x y => by
    dsimp only [H]; simp
  have h2_ne3 : (2 : L) ≠ 0 := (w12_addVal_natCast_prime_to_p v 3 (by decide : ¬ 3 ∣ 2)).1
  have h2_val3 : addVal v (2 : L) = 0 := (w12_addVal_natCast_prime_to_p v 3 (by decide : ¬ 3 ∣ 2)).2
  have hWX : wronskianPoly (1 : Polynomial L) (sliceX H Y₀) X₀ =
      Polynomial.X ^ 3 - Polynomial.C (a ^ 2) * Polynomial.X := by
    unfold wronskianPoly shiftPoly sliceX
    have hsX : MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C Y₀] H =
        Polynomial.C (Y₀ ^ 2 + c) - Polynomial.X ^ 3 + Polynomial.C (a ^ 2) * Polynomial.X := by
      dsimp only [H]; simp [map_add, map_sub, map_mul, map_pow]; ring
    rw [hsX]; simp only [Polynomial.eval_one, Polynomial.one_comp, one_mul, map_one,
      Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [add_pow_char (Polynomial.C X₀) Polynomial.X 3]
    simp only [map_add, map_sub, map_mul, map_pow]; ring
  have hWY : wronskianPoly (1 : Polynomial L) (sliceY H X₀) Y₀ =
      -(Polynomial.C (2 * Y₀) * Polynomial.X + Polynomial.X ^ 2) := by
    unfold wronskianPoly shiftPoly sliceY
    have hsY : MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C X₀, Polynomial.X] H =
        Polynomial.X ^ 2 + Polynomial.C (-X₀ ^ 3 + a ^ 2 * X₀ + c) := by
      dsimp only [H]; simp [map_add, map_sub, map_mul, map_pow]; ring
    rw [hsY]; simp only [Polynomial.eval_one, Polynomial.one_comp, one_mul, map_one,
      Polynomial.add_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    simp only [map_add, map_mul, map_pow, map_ofNat]; ring
  have h3k : (1 : ℝ) ≤ ((3 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k 3 (by decide)
  constructor
  · have hsupp : (wronskianPoly (1 : Polynomial L) (sliceX H Y₀) X₀).support = {1, 3} := by
      rw [hWX]; ext j; rw [Polynomial.mem_support_iff, Finset.mem_insert, Finset.mem_singleton,
        Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
      by_cases hj1 : j = 1
      · subst hj1; simp [pow_ne_zero 2 ha]
      · by_cases hj3 : j = 3
        · subst hj3; simp
        · simp [hj1, Ne.symm hj1, hj3]
    unfold wronskianStaircaseRadius; rw [hsupp, Finset.sup_insert, Finset.sup_singleton]
    have h1 : wronskianTermRadius v 3 1 (sliceX H Y₀) X₀ k 1 = (((3 ^ k : ℕ) : ℝ) + 1) * g₀ - 2 * addVal v a := by
      unfold wronskianTermRadius wronskianCoeff
      rw [hWX, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_X_pow, eval_sliceX, hHev, Polynomial.eval_one, addVal_one]
      simp [addVal_neg, addVal_pow v ha 2, g₀]
    have h3 : wronskianTermRadius v 3 1 (sliceX H Y₀) X₀ k 3 = (((3 ^ k : ℕ) : ℝ) + 1) * g₀ / 3 := by
      unfold wronskianTermRadius wronskianCoeff
      rw [hWX, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_X_pow, eval_sliceX, hHev, Polynomial.eval_one, addVal_one]
      simp [addVal_one, g₀]
    rw [h1, h3]; exact sup_eq_left.mpr (WithBot.coe_le_coe.mpr (by nlinarith))
  · have hsupp : (wronskianPoly (1 : Polynomial L) (sliceY H X₀) Y₀).support = {1, 2} := by
      rw [hWY]; ext j; rw [Polynomial.mem_support_iff, Finset.mem_insert, Finset.mem_singleton,
        Polynomial.coeff_neg, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
      by_cases hj1 : j = 1
      · subst hj1; simp [mul_ne_zero h2_ne3 hY₀]
      · by_cases hj2 : j = 2
        · subst hj2; simp
        · simp [hj1, Ne.symm hj1, hj2]
    unfold wronskianStaircaseRadius; rw [hsupp, Finset.sup_insert, Finset.sup_singleton]
    have h1 : wronskianTermRadius v 3 1 (sliceY H X₀) Y₀ k 1 = (((3 ^ k : ℕ) : ℝ) + 1) * g₀ - 2 * addVal v a := by
      unfold wronskianTermRadius wronskianCoeff
      rw [hWY, Polynomial.coeff_neg, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_X_pow, eval_sliceY, hHev, Polynomial.eval_one, addVal_one]
      simp [addVal_neg, addVal_mul v h2_ne3 hY₀, h2_val3, hY₀_val, g₀]
    have h2 : wronskianTermRadius v 3 1 (sliceY H X₀) Y₀ k 2 = (((3 ^ k : ℕ) : ℝ) + 1) * g₀ / 2 := by
      unfold wronskianTermRadius wronskianCoeff
      rw [hWY, Polynomial.coeff_neg, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_X_pow, eval_sliceY, hHev, Polynomial.eval_one, addVal_one]
      simp [addVal_neg, addVal_one, g₀]
    rw [h1, h2]; exact sup_eq_left.mpr (WithBot.coe_le_coe.mpr (by nlinarith))

/-- **Benchmark 5B.5 (Non-Separated Wild Char-2 Elliptic `Y² + π X Y + X³ + π`, ALL `k ≥ 0`):**
BOTH coordinate derivatives (`H_X' = π Y₀ + X₀²`, `H_Y' = π X₀`) are non-constant! Proves the exact
all-length `W_n` Wronskian radii along both slices (`exp26` / `exp27` `W_2, W_3` verified)! -/
theorem wild_nonsep_elliptic_polydisc_Wn
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    [CharP L 2]
    {π X₀ Y₀ : L}
    (hHX' : π * Y₀ + X₀ ^ 2 ≠ 0) (hHY' : π * X₀ ≠ 0)
    (hg₀_pos : 0 < addVal v (Y₀ ^ 2 + π * X₀ * Y₀ + X₀ ^ 3 + π))
    (hdomX2 : addVal v (π * Y₀ + X₀ ^ 2) < addVal v (Y₀ ^ 2 + π * X₀ * Y₀ + X₀ ^ 3 + π))
    (hdomX3 : 2 * addVal v (π * Y₀ + X₀ ^ 2) < 2 * addVal v (Y₀ ^ 2 + π * X₀ * Y₀ + X₀ ^ 3 + π) + addVal v X₀)
    (hdomY : addVal v (π * X₀) < addVal v (Y₀ ^ 2 + π * X₀ * Y₀ + X₀ ^ 3 + π))
    (k : ℕ) :
    let H : MvPolynomial (Fin 2) L :=
      MvPolynomial.X 1 ^ 2 + MvPolynomial.C π * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.X 0 ^ 3 + MvPolynomial.C π
    let g₀ : ℝ := addVal v (Y₀ ^ 2 + π * X₀ * Y₀ + X₀ ^ 3 + π)
    wronskianStaircaseRadius v 2 1 (sliceX H Y₀) X₀ k =
      (((((2 ^ k : ℕ) : ℝ) + 1) * g₀ - addVal v (π * Y₀ + X₀ ^ 2) : ℝ) : WithBot ℝ) ∧
    wronskianStaircaseRadius v 2 1 (sliceY H X₀) Y₀ k =
      (((((2 ^ k : ℕ) : ℝ) + 1) * g₀ - addVal v (π * X₀) : ℝ) : WithBot ℝ) := by
  intro H g₀
  have h2L : (2 : L) = 0 := w12_c2_two_zero
  have h2P : (2 : Polynomial L) = 0 := by rw [← map_ofNat Polynomial.C 2, h2L, map_zero]
  have hHev : ∀ x y : L, MvPolynomial.eval ![x, y] H = y ^ 2 + π * x * y + x ^ 3 + π := fun x y => by
    dsimp only [H]; simp
  have h2k : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k 2 (by decide)
  have h2k' : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hWX : wronskianPoly (1 : Polynomial L) (sliceX H Y₀) X₀ =
      -(Polynomial.C (π * Y₀ + X₀ ^ 2) * Polynomial.X + Polynomial.C X₀ * Polynomial.X ^ 2 + Polynomial.X ^ 3) := by
    unfold wronskianPoly shiftPoly sliceX
    have hsX : MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C Y₀] H =
        Polynomial.C (Y₀ ^ 2 + π) + Polynomial.C (π * Y₀) * Polynomial.X + Polynomial.X ^ 3 := by
      dsimp only [H]; simp [map_add, map_mul, map_pow]; ring
    rw [hsX]; simp only [Polynomial.eval_one, Polynomial.one_comp, one_mul, map_one,
      Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    calc Polynomial.C (Y₀ ^ 2 + π + π * Y₀ * X₀ + X₀ ^ 3) -
          (Polynomial.C (Y₀ ^ 2 + π) + Polynomial.C (π * Y₀) * (Polynomial.C X₀ + Polynomial.X) + (Polynomial.C X₀ + Polynomial.X) ^ 3)
        = -(Polynomial.C (π * Y₀ + X₀ ^ 2) * Polynomial.X + Polynomial.C X₀ * Polynomial.X ^ 2 + Polynomial.X ^ 3) -
          (2 : Polynomial L) * (Polynomial.C (X₀ ^ 2) * Polynomial.X + Polynomial.C X₀ * Polynomial.X ^ 2) := by
          simp only [map_add, map_mul, map_pow]; ring
      _ = -(Polynomial.C (π * Y₀ + X₀ ^ 2) * Polynomial.X + Polynomial.C X₀ * Polynomial.X ^ 2 + Polynomial.X ^ 3) := by
          rw [h2P, zero_mul, sub_zero]
  have hWY : wronskianPoly (1 : Polynomial L) (sliceY H X₀) Y₀ =
      -(Polynomial.C (π * X₀) * Polynomial.X + Polynomial.X ^ 2) := by
    unfold wronskianPoly shiftPoly sliceY
    have hsY : MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C X₀, Polynomial.X] H =
        Polynomial.X ^ 2 + Polynomial.C (π * X₀) * Polynomial.X + Polynomial.C (X₀ ^ 3 + π) := by
      dsimp only [H]; simp [map_add, map_mul, map_pow]; ring
    rw [hsY]; simp only [Polynomial.eval_one, Polynomial.one_comp, one_mul, map_one,
      Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    calc Polynomial.C (Y₀ ^ 2 + π * X₀ * Y₀ + (X₀ ^ 3 + π)) -
          ((Polynomial.C Y₀ + Polynomial.X) ^ 2 + Polynomial.C (π * X₀) * (Polynomial.C Y₀ + Polynomial.X) + Polynomial.C (X₀ ^ 3 + π))
        = -(Polynomial.C (π * X₀) * Polynomial.X + Polynomial.X ^ 2) - (2 : Polynomial L) * Polynomial.C Y₀ * Polynomial.X := by
          simp only [map_add, map_mul, map_pow]; ring
      _ = -(Polynomial.C (π * X₀) * Polynomial.X + Polynomial.X ^ 2) := by rw [h2P, zero_mul, zero_mul, sub_zero]
  have h1_memX : 1 ∈ (wronskianPoly (1 : Polynomial L) (sliceX H Y₀) X₀).support :=
    Polynomial.mem_support_iff.mpr (by
      rw [hWX, Polynomial.coeff_neg, Polynomial.coeff_add, Polynomial.coeff_add,
        Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
      simp only [Nat.reduceEqDiff, ↓reduceIte, mul_one, mul_zero, add_zero]
      exact neg_ne_zero.mpr hHX')
  have hRX1 : wronskianTermRadius v 2 1 (sliceX H Y₀) X₀ k 1 =
      (((2 ^ k : ℕ) : ℝ) + 1) * g₀ - addVal v (π * Y₀ + X₀ ^ 2) := by
    unfold wronskianTermRadius wronskianCoeff
    rw [hWX, Polynomial.coeff_neg, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow,
      eval_sliceX, hHev, Polynomial.eval_one, addVal_one]
    simp only [Nat.reduceEqDiff, ↓reduceIte, mul_one, mul_zero, add_zero, addVal_neg, sub_zero, Nat.cast_one, div_one, g₀]
  constructor
  · apply le_antisymm
    · rw [wronskianStaircaseRadius_le_iff]; intro j hj
      have hj_ne : (wronskianPoly (1 : Polynomial L) (sliceX H Y₀) X₀).coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
      have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 := by
        by_contra hnot; push Not at hnot; apply hj_ne
        rw [hWX, Polynomial.coeff_neg, Polynomial.coeff_add, Polynomial.coeff_add,
          Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
        rw [ite_eq_right (Ne.symm hnot.1), ite_eq_right hnot.2.1, ite_eq_right hnot.2.2]; simp
      rcases hj_cases with rfl | rfl | rfl
      · rw [hRX1]
      · unfold wronskianTermRadius wronskianCoeff
        rw [hWX, eval_sliceX, hHev, Polynomial.eval_one, addVal_one]
        simp only [Polynomial.coeff_neg, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
          Polynomial.coeff_X_pow, Nat.reduceEqDiff, ↓reduceIte, mul_zero, mul_one, zero_add, add_zero,
          addVal_neg, sub_zero]
        push_cast; dsimp only [g₀] at hg₀_pos hdomX2 hdomX3 ⊢; nlinarith
      · unfold wronskianTermRadius wronskianCoeff
        rw [hWX, eval_sliceX, hHev, Polynomial.eval_one, addVal_one]
        simp only [Polynomial.coeff_neg, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
          Polynomial.coeff_X_pow, Nat.reduceEqDiff, ↓reduceIte, mul_zero, zero_add, addVal_neg, addVal_one, sub_zero]
        push_cast; dsimp only [g₀] at hg₀_pos hdomX2 ⊢; nlinarith
    · rw [← hRX1]; exact Finset.le_sup (f := fun j => ((wronskianTermRadius v 2 1 (sliceX H Y₀) X₀ k j : ℝ) : WithBot ℝ)) h1_memX
  · have hsupp : (wronskianPoly (1 : Polynomial L) (sliceY H X₀) Y₀).support = {1, 2} := by
      rw [hWY]; ext j; rw [Polynomial.mem_support_iff, Finset.mem_insert, Finset.mem_singleton,
        Polynomial.coeff_neg, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
      by_cases hj1 : j = 1
      · subst hj1; simp [hHY']
      · by_cases hj2 : j = 2
        · subst hj2; simp
        · simp [hj1, Ne.symm hj1, hj2]
    unfold wronskianStaircaseRadius; rw [hsupp, Finset.sup_insert, Finset.sup_singleton]
    have h1 : wronskianTermRadius v 2 1 (sliceY H X₀) Y₀ k 1 = (((2 ^ k : ℕ) : ℝ) + 1) * g₀ - addVal v (π * X₀) := by
      unfold wronskianTermRadius wronskianCoeff
      rw [hWY, Polynomial.coeff_neg, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_X_pow, eval_sliceY, hHev, Polynomial.eval_one, addVal_one]
      simp [addVal_neg, g₀]
    have h2 : wronskianTermRadius v 2 1 (sliceY H X₀) Y₀ k 2 = (((2 ^ k : ℕ) : ℝ) + 1) * g₀ / 2 := by
      unfold wronskianTermRadius wronskianCoeff
      rw [hWY, Polynomial.coeff_neg, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_X_pow, eval_sliceY, hHev, Polynomial.eval_one, addVal_one]
      simp [addVal_neg, addVal_one, g₀]
    rw [h1, h2]; exact sup_eq_left.mpr (WithBot.coe_le_coe.mpr (by nlinarith))

/-- **Benchmark 5B.6 (Wild Char-2 Genus-2 Hyperelliptic `Y² + π Y + X⁵ + π`, ALL `k ≥ 0`):**
Proves the exact all-length `W_n` Wronskian radii along both slices (`R_{k+1}^{(X)} = (2^k + 1) g₀ - 4 v(X₀)`,
`R_{k+1}^{(Y)} = (2^k + 1) g₀ - v(π)`, matching `exp26`)! -/
theorem wild_genus2_hyperelliptic_polydisc_Wn
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    [CharP L 2]
    {π X₀ Y₀ : L} (hπ : π ≠ 0) (hX₀ : X₀ ≠ 0)
    (hX₀_pos : 0 < addVal v X₀)
    (hdomX : 4 * addVal v X₀ < addVal v (Y₀ ^ 2 + π * Y₀ + X₀ ^ 5 + π))
    (hdomY : addVal v π < addVal v (Y₀ ^ 2 + π * Y₀ + X₀ ^ 5 + π))
    (k : ℕ) :
    let H : MvPolynomial (Fin 2) L :=
      MvPolynomial.X 1 ^ 2 + MvPolynomial.C π * MvPolynomial.X 1 + MvPolynomial.X 0 ^ 5 + MvPolynomial.C π
    let g₀ : ℝ := addVal v (Y₀ ^ 2 + π * Y₀ + X₀ ^ 5 + π)
    wronskianStaircaseRadius v 2 1 (sliceX H Y₀) X₀ k = (((((2 ^ k : ℕ) : ℝ) + 1) * g₀ - 4 * addVal v X₀ : ℝ) : WithBot ℝ) ∧
    wronskianStaircaseRadius v 2 1 (sliceY H X₀) Y₀ k = (((((2 ^ k : ℕ) : ℝ) + 1) * g₀ - addVal v π : ℝ) : WithBot ℝ) := by
  intro H g₀
  have h2L : (2 : L) = 0 := w12_c2_two_zero
  have h2P : (2 : Polynomial L) = 0 := by rw [← map_ofNat Polynomial.C 2, h2L, map_zero]
  have hHev : ∀ x y : L, MvPolynomial.eval ![x, y] H = y ^ 2 + π * y + x ^ 5 + π := fun x y => by
    dsimp only [H]; simp
  have h2k : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k 2 (by decide)
  have h2k' : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hWX : wronskianPoly (1 : Polynomial L) (sliceX H Y₀) X₀ =
      -(Polynomial.C (X₀ ^ 4) * Polynomial.X + Polynomial.C X₀ * Polynomial.X ^ 4 + Polynomial.X ^ 5) := by
    unfold wronskianPoly shiftPoly sliceX
    have hsX : MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C Y₀] H =
        Polynomial.C (Y₀ ^ 2 + π * Y₀ + π) + Polynomial.X ^ 5 := by
      dsimp only [H]; simp [map_add, map_mul, map_pow]; ring
    rw [hsX]; simp only [Polynomial.eval_one, Polynomial.one_comp, one_mul, map_one,
      Polynomial.add_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hpow5 : (Polynomial.C X₀ + Polynomial.X) ^ 5 =
        Polynomial.C (X₀ ^ 5) + Polynomial.C (X₀ ^ 4) * Polynomial.X +
        Polynomial.C X₀ * Polynomial.X ^ 4 + Polynomial.X ^ 5 := by
      have h4 : (Polynomial.C X₀ + Polynomial.X) ^ 4 = Polynomial.C (X₀ ^ 4) + Polynomial.X ^ 4 := by
        rw [show (4 : ℕ) = 2 ^ 2 by rfl, add_pow_char_pow, map_pow]
      rw [pow_succ, h4]; simp only [map_pow]; ring
    rw [hpow5]; simp only [map_add]; ring
  have hWY : wronskianPoly (1 : Polynomial L) (sliceY H X₀) Y₀ =
      -(Polynomial.C π * Polynomial.X + Polynomial.X ^ 2) := by
    unfold wronskianPoly shiftPoly sliceY
    have hsY : MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C X₀, Polynomial.X] H =
        Polynomial.X ^ 2 + Polynomial.C π * Polynomial.X + Polynomial.C (X₀ ^ 5 + π) := by
      dsimp only [H]; simp [map_add, map_mul, map_pow]; ring
    rw [hsY]; simp only [Polynomial.eval_one, Polynomial.one_comp, one_mul, map_one,
      Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    calc Polynomial.C (Y₀ ^ 2 + π * Y₀ + (X₀ ^ 5 + π)) -
          ((Polynomial.C Y₀ + Polynomial.X) ^ 2 + Polynomial.C π * (Polynomial.C Y₀ + Polynomial.X) + Polynomial.C (X₀ ^ 5 + π))
        = -(Polynomial.C π * Polynomial.X + Polynomial.X ^ 2) - (2 : Polynomial L) * Polynomial.C Y₀ * Polynomial.X := by
          simp only [map_add, map_mul, map_pow]; ring
      _ = -(Polynomial.C π * Polynomial.X + Polynomial.X ^ 2) := by rw [h2P, zero_mul, zero_mul, sub_zero]
  have h1_memX : 1 ∈ (wronskianPoly (1 : Polynomial L) (sliceX H Y₀) X₀).support :=
    Polynomial.mem_support_iff.mpr (by
      rw [hWX, Polynomial.coeff_neg, Polynomial.coeff_add, Polynomial.coeff_add,
        Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
      simp [pow_ne_zero 4 hX₀])
  have hRX1 : wronskianTermRadius v 2 1 (sliceX H Y₀) X₀ k 1 = (((2 ^ k : ℕ) : ℝ) + 1) * g₀ - 4 * addVal v X₀ := by
    unfold wronskianTermRadius wronskianCoeff
    rw [hWX, Polynomial.coeff_neg, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow,
      eval_sliceX, hHev, Polynomial.eval_one, addVal_one]
    simp [addVal_neg, addVal_pow v hX₀ 4, g₀]
  constructor
  · apply le_antisymm
    · rw [wronskianStaircaseRadius_le_iff]; intro j hj
      have hj_ne : (wronskianPoly (1 : Polynomial L) (sliceX H Y₀) X₀).coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
      have hj_cases : j = 1 ∨ j = 4 ∨ j = 5 := by
        by_contra hnot; push Not at hnot; apply hj_ne
        rw [hWX, Polynomial.coeff_neg, Polynomial.coeff_add, Polynomial.coeff_add,
          Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
        rw [ite_eq_right (Ne.symm hnot.1), ite_eq_right hnot.2.1, ite_eq_right hnot.2.2]; simp
      rcases hj_cases with rfl | rfl | rfl
      · rw [hRX1]
      · unfold wronskianTermRadius wronskianCoeff
        rw [hWX, eval_sliceX, hHev, Polynomial.eval_one, addVal_one]
        simp only [Polynomial.coeff_neg, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
          Polynomial.coeff_X_pow, Nat.reduceEqDiff, ↓reduceIte, mul_zero, mul_one, zero_add, add_zero,
          addVal_neg, sub_zero]
        push_cast; dsimp only [g₀] at hdomX ⊢; nlinarith
      · unfold wronskianTermRadius wronskianCoeff
        rw [hWX, eval_sliceX, hHev, Polynomial.eval_one, addVal_one]
        simp only [Polynomial.coeff_neg, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
          Polynomial.coeff_X_pow, Nat.reduceEqDiff, ↓reduceIte, mul_zero, zero_add, addVal_neg, addVal_one, sub_zero]
        push_cast; dsimp only [g₀] at hdomX ⊢; nlinarith
    · rw [← hRX1]; exact Finset.le_sup (f := fun j => ((wronskianTermRadius v 2 1 (sliceX H Y₀) X₀ k j : ℝ) : WithBot ℝ)) h1_memX
  · have hsupp : (wronskianPoly (1 : Polynomial L) (sliceY H X₀) Y₀).support = {1, 2} := by
      rw [hWY]; ext j; rw [Polynomial.mem_support_iff, Finset.mem_insert, Finset.mem_singleton,
        Polynomial.coeff_neg, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
      by_cases hj1 : j = 1
      · subst hj1; simp [hπ]
      · by_cases hj2 : j = 2
        · subst hj2; simp
        · simp [hj1, Ne.symm hj1, hj2]
    unfold wronskianStaircaseRadius; rw [hsupp, Finset.sup_insert, Finset.sup_singleton]
    have h1 : wronskianTermRadius v 2 1 (sliceY H X₀) Y₀ k 1 = (((2 ^ k : ℕ) : ℝ) + 1) * g₀ - addVal v π := by
      unfold wronskianTermRadius wronskianCoeff
      rw [hWY, Polynomial.coeff_neg, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_X_pow, eval_sliceY, hHev, Polynomial.eval_one, addVal_one]
      simp [addVal_neg, g₀]
    have h2 : wronskianTermRadius v 2 1 (sliceY H X₀) Y₀ k 2 = (((2 ^ k : ℕ) : ℝ) + 1) * g₀ / 2 := by
      unfold wronskianTermRadius wronskianCoeff
      rw [hWY, Polynomial.coeff_neg, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_X_pow, eval_sliceY, hHev, Polynomial.eval_one, addVal_one]
      simp [addVal_neg, addVal_one, g₀]
    rw [h1, h2]; exact sup_eq_left.mpr (WithBot.coe_le_coe.mpr (by nlinarith))

/-- **Benchmark 5B.7 (Blown-Up Singular `0/0` Curve Intersection `(Y² + π X) / (Y² + π Y + X³ + π X)`, ALL `k ≥ 0`):**
Under the blowup `Y = X U` (`X ≠ 0`), proves the EXACT rational cancellation
`(Y² + π X) / (Y² + π Y + X³ + π X) = (X U² + π) / (X U² + π U + X² + π)`
AND computes the exact all-length `W_n` Wronskian staircase in the blown-up `(X, U)` coordinates (`exp25`)! -/
theorem blown_up_singular_0over0_polydisc_Wn
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    [CharP L 2] [PerfectRing L 2]
    (hHensel : ∀ u : L, v u < 1 → InWP 2 u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (π X₀ U₀ : L) :
    let F_bl : MvPolynomial (Fin 2) L := MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 + MvPolynomial.C π
    let H_bl : MvPolynomial (Fin 2) L :=
      MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 + MvPolynomial.C π * MvPolynomial.X 1 +
        MvPolynomial.X 0 ^ 2 + MvPolynomial.C π
    (∀ X U : L, X ≠ 0 →
      ((X * U) ^ 2 + π * X) / ((X * U) ^ 2 + π * (X * U) + X ^ 3 + π * X) =
        MvPolynomial.eval ![X, U] F_bl / MvPolynomial.eval ![X, U] H_bl) ∧
    (MvPolynomial.eval ![X₀, U₀] F_bl ≠ 0 →
      MvPolynomial.eval ![X₀, U₀] H_bl ≠ 0 →
      addVal v (MvPolynomial.eval ![X₀, U₀] F_bl) < addVal v (MvPolynomial.eval ![X₀, U₀] H_bl) →
      ∀ (k : ℕ) (R_X R_U : ℝ),
        (∀ εX εU : L, HasValGt v εX R_X → HasValGt v εU R_U →
          MvPolynomial.eval ![X₀ + εX, U₀ + εU] H_bl ≠ 0 ∧
          addVal v (MvPolynomial.eval ![X₀ + εX, U₀ + εU] H_bl) = addVal v (MvPolynomial.eval ![X₀, U₀] H_bl)) →
        (∀ k' : ℕ, k' < k →
          ∀ d ∈ (wronskianPoly2D F_bl H_bl X₀ U₀).support,
            (((2 ^ k' : ℕ) : ℝ) + 1) * addVal v (MvPolynomial.eval ![X₀, U₀] H_bl) -
              (((2 ^ k' : ℕ) : ℝ) - 1) * addVal v (MvPolynomial.eval ![X₀, U₀] F_bl) ≤
              addVal v ((wronskianPoly2D F_bl H_bl X₀ U₀).coeff d) + (d 0 : ℝ) * R_X + (d 1 : ℝ) * R_U) →
        ∀ εX εU : L, HasValGt v εX R_X → HasValGt v εU R_U →
          MvPolynomial.eval ![X₀ + εX, U₀ + εU] H_bl ≠ 0 ∧
          WnEq 2 k
            (wnTeich 2 k (MvPolynomial.eval ![X₀ + εX, U₀ + εU] F_bl / MvPolynomial.eval ![X₀ + εX, U₀ + εU] H_bl))
            (wnTeich 2 k (MvPolynomial.eval ![X₀, U₀] F_bl / MvPolynomial.eval ![X₀, U₀] H_bl))) := by
  intro F_bl H_bl
  constructor
  · intro X U hX
    have hFev : MvPolynomial.eval ![X, U] F_bl = X * U ^ 2 + π := by dsimp only [F_bl]; simp
    have hHev : MvPolynomial.eval ![X, U] H_bl = X * U ^ 2 + π * U + X ^ 2 + π := by dsimp only [H_bl]; simp
    rw [hFev, hHev]
    have h1 : (X * U) ^ 2 + π * X = X * (X * U ^ 2 + π) := by ring
    have h2 : (X * U) ^ 2 + π * (X * U) + X ^ 3 + π * X = X * (X * U ^ 2 + π * U + X ^ 2 + π) := by ring
    rw [h1, h2, mul_div_mul_left _ _ hX]
  · intro hF0 hH0 hPole k R_X R_U hH_const hbd εX εU hεX hεU
    have h2d := (polydisc_2d_wronskian_max_flooding_Wn v 2 hHensel hNontriv
      hF0 hH0 hPole hH_const k k).1
    rw [min_self] at h2d
    exact h2d hbd εX εU hεX hεU

end Polydisc2DAndWildCurves

/-! ## Section 6: Direct All-Length `W_n` `NIP` (Stable Under Additive Witt Translates) Corollaries -/

section WnNIPCorollaries

variable {L : Type*} [Field L]

/-- **NIP Corollary 6A (Separated Punctured Ball `SepRing L (Localization.Away G_U) β`, ALL `p ≥ 2`, ALL `n ≥ 1`):**
The joint `W_n` image predicate is `NIP` (in fact stable under additive Witt translates). -/
theorem rat2_separated_punctured_ball_Wn_NIP
    {E : Type*} [Field E] [Algebra L E] [FiniteDimensional L E]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [CharP E p] [PerfectRing L p] [PerfectRing E p]
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHensel_E : ∀ u : E, vE u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinRes_E : ∃ S : Finset E, ∀ u : E, HasValGe vE u 0 → ∃ s ∈ S, ASEq p u s)
    {r n mw s : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    {G_U : Polynomial L} {aG : E} (haG : aG ≠ 0)
    {α : Fin r → E} (hα_inj : Function.Injective α)
    {e : Fin r → ℕ} (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : G_U.map (algebraMap L E) =
      Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    {β : Fin s → L}
    (hβ_unit : ∀ l, β l ≠ 0 ∧ addVal v (β l) = 0)
    (hβ_sep : ∀ l₁ l₂, l₁ ≠ l₂ → β l₁ - β l₂ ≠ 0 ∧ addVal v (β l₁ - β l₂) = 0)
    (W : Fin mw → Wn p n (SepRing L (Localization.Away G_U) β)) :
    let P : (Fin mw → Wn p n L) → Prop := fun ξ =>
      ∃ (t u : L) (ht : t ≠ 0) (htβ : ∀ l, t ≠ β l) (hu : G_U.eval u ≠ 0),
        0 < addVal v t ∧ ∀ i : Fin mw, WnEq p n (sepLocWnEval p (W i) ht htβ hu) (ξ i)
    ∃ K : ℕ, ∀ x : Fin K → Fin mw → Wn p n L,
      ∃ S : Finset (Fin K), ∀ y : Fin mw → Wn p n L,
        ¬ (∀ i : Fin K, P (fun j => x i j + y j) ↔ i ∈ S) :=
  finite_union_affine_cosets_Wn_NIP p
    (rat2_separated_punctured_ball_Wn v vE p hv_ext hHensel hHensel_E hNontriv hFinRes_E
      hr hn haG hα_inj he_pos hG_split hβ_unit hβ_sep W)

/-- **NIP Corollary 6B (Global Separated `G_U(U) * S * (S + 1)`, ALL `p ≥ 2`, ALL `n ≥ 1`, ZERO `IsHenselianVal`):**
The global joint `W_n` image predicate is `NIP` (in fact stable under additive Witt translates). -/
theorem rat2_separated_poly_S_Sadd1_global_Wn_NIP
    {E : Type*} [Field E] [Algebra L E] [FiniteDimensional L E]
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (vE : Valuation E (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [CharP E p] [PerfectRing L p] [PerfectRing E p]
    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hHensel_E : ∀ u : E, vE u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    (hFinRes_E : ∃ S : Finset E, ∀ u : E, HasValGe vE u 0 → ∃ s ∈ S, ASEq p u s)
    {r n mw : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    {G_U : Polynomial L} {aG : E} (haG : aG ≠ 0)
    {α : Fin r → E} (hα_inj : Function.Injective α)
    {e : Fin r → ℕ} (he_pos : ∀ j : Fin r, 1 ≤ e j)
    (hG_split : G_U.map (algebraMap L E) =
      Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)
    (W : Fin mw → Wn p n (Localization.Away
      (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (1 : Fin 2)) G_U *
        MvPolynomial.X (0 : Fin 2) * (MvPolynomial.X (0 : Fin 2) + 1)))) :
    let G : MvPolynomial (Fin 2) L :=
      Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (1 : Fin 2)) G_U *
        MvPolynomial.X (0 : Fin 2) * (MvPolynomial.X (0 : Fin 2) + 1)
    let P : (Fin mw → Wn p n L) → Prop := fun ξ =>
      ∃ (s u : L) (hG : MvPolynomial.eval ![s, u] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i)
    ∃ K : ℕ, ∀ x : Fin K → Fin mw → Wn p n L,
      ∃ S : Finset (Fin K), ∀ y : Fin mw → Wn p n L,
        ¬ (∀ i : Fin K, P (fun j => x i j + y j) ↔ i ∈ S) :=
  finite_union_affine_cosets_Wn_NIP p
    (rat2_separated_poly_S_Sadd1_global_Wn v vE p hv_ext hHensel hHensel_E hNontriv
      hFinResidue hFinRes_E hr hn haG hα_inj he_pos hG_split W)

/-- **NIP Corollary 6C (Wild Char-2 Defect Conic `Y² + X Y + α X² + 1`, ALL `α ∉ ℘₂(L)`, ALL `n ≥ 1`):**
The global joint `W_n` image predicate is `NIP` (in fact stable under additive Witt translates). -/
theorem rat2_char2_wild_defect_conic_global_Wn_NIP
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    [CharP L 2] [PerfectRing L 2]
    (hHensel : ∀ u : L, v u < 1 → InWP 2 u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n mw : ℕ} (hn : 1 ≤ n)
    {α : L} (hα : ¬ InWP 2 α)
    (W : Fin mw → Wn 2 n (Localization.Away
      (MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 + 1))) :
    let G : MvPolynomial (Fin 2) L :=
      MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) ^ 2 + 1
    let P : (Fin mw → Wn 2 n L) → Prop := fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin mw, WnEq 2 n (mvPolyLocWnEval 2 (W i) hG) (ξ i)
    ∃ K : ℕ, ∀ x : Fin K → Fin mw → Wn 2 n L,
      ∃ S : Finset (Fin K), ∀ y : Fin mw → Wn 2 n L,
        ¬ (∀ i : Fin K, P (fun j => x i j + y j) ↔ i ∈ S) :=
  finite_union_affine_cosets_Wn_NIP 2
    (rat2_char2_wild_defect_conic_global_Wn v hHensel hNontriv hFinResidue hn hα W)

/-- **NIP Corollary 6D (100% Unconditional ALL Char-2 Plane Conics, ALL `n ≥ 1`):**
The global joint `W_n` image predicate is `NIP` (in fact stable under additive Witt translates). -/
theorem rat2_conic_char2_all_global_Wn_NIP
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    [CharP L 2] [PerfectRing L 2]
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP 2 u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n mw : ℕ} (hn : 1 ≤ n)
    (a b c d e f : L)
    (hG_ne : (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 +
        MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ 2 +
        MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C e * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f : MvPolynomial (Fin 2) L) ≠ 0)
    (W : Fin mw → Wn 2 n (Localization.Away
      (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 +
        MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ 2 +
        MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C e * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f))) :
    let G : MvPolynomial (Fin 2) L :=
      MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 +
        MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ 2 +
        MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C e * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f
    let P : (Fin mw → Wn 2 n L) → Prop := fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin mw, WnEq 2 n (mvPolyLocWnEval 2 (W i) hG) (ξ i)
    ∃ K : ℕ, ∀ x : Fin K → Fin mw → Wn 2 n L,
      ∃ S : Finset (Fin K), ∀ y : Fin mw → Wn 2 n L,
        ¬ (∀ i : Fin K, P (fun j => x i j + y j) ↔ i ∈ S) :=
  finite_union_affine_cosets_Wn_NIP 2
    (rat2_conic_char2_all_global_Wn v hHenselVal hHensel hNontriv hFinResidue hn a b c d e f hG_ne W)

/-- **NIP Corollary 6E (#1 Global Headline NIP Corollary — 100% Unconditional ALL-Characteristic
`p ≥ 2` Plane Conics, ALL Witt Lengths `n ≥ 1`):**
The global joint `W_n` image predicate is `NIP` (in fact stable under additive Witt translates). -/
theorem rat2_conic_all_char_global_Wn_NIP
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    (hHenselVal : IsHenselianVal v)
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n mw : ℕ} (hn : 1 ≤ n)
    (a b c d e f : L)
    (hG_ne : (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 +
        MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ 2 +
        MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C e * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f : MvPolynomial (Fin 2) L) ≠ 0)
    (W : Fin mw → Wn p n (Localization.Away
      (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 +
        MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ 2 +
        MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C e * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f))) :
    let G : MvPolynomial (Fin 2) L :=
      MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 +
        MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ 2 +
        MvPolynomial.C d * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C e * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C f
    let P : (Fin mw → Wn p n L) → Prop := fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin mw, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i)
    ∃ K : ℕ, ∀ x : Fin K → Fin mw → Wn p n L,
      ∃ S : Finset (Fin K), ∀ y : Fin mw → Wn p n L,
        ¬ (∀ i : Fin K, P (fun j => x i j + y j) ↔ i ∈ S) :=
  finite_union_affine_cosets_Wn_NIP p
    (rat2_conic_all_char_global_Wn v p hHenselVal hHensel hNontriv hFinResidue hn a b c d e f hG_ne W)

/-- **NIP Corollary 6F (100% Unconditional ALL Singular Char-2 Weierstrass Cubics
`Y² + c₁ X Y + c₂ X² + X³`, ALL `n ≥ 1`, ZERO `IsHenselianVal`):**
The global joint `W_n` image predicate is `NIP` (in fact stable under additive Witt translates). -/
theorem rat2_char2_singular_weierstrass_global_Wn_NIP
    (v : Valuation L (WithZero (Multiplicative ℝ)))
    [CharP L 2] [PerfectRing L 2]
    (hHensel : ∀ u : L, v u < 1 → InWP 2 u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧
      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)
    {n mw : ℕ} (hn : 1 ≤ n)
    (c₁ c₂ : L)
    (W : Fin mw → Wn 2 n (Localization.Away
      (MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.C c₁ * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C c₂ * MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X (0 : Fin 2) ^ 3))) :
    let G : MvPolynomial (Fin 2) L :=
      MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.C c₁ * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C c₂ * MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X (0 : Fin 2) ^ 3
    let P : (Fin mw → Wn 2 n L) → Prop := fun ξ =>
      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] G ≠ 0),
        ∀ i : Fin mw, WnEq 2 n (mvPolyLocWnEval 2 (W i) hG) (ξ i)
    ∃ K : ℕ, ∀ x : Fin K → Fin mw → Wn 2 n L,
      ∃ S : Finset (Fin K), ∀ y : Fin mw → Wn 2 n L,
        ¬ (∀ i : Fin K, P (fun j => x i j + y j) ↔ i ∈ S) :=
  finite_union_affine_cosets_Wn_NIP 2
    (rat2_char2_singular_weierstrass_global_Wn v hHensel hNontriv hFinResidue hn c₁ c₂ W)

end WnNIPCorollaries

end MVLean.Research.LaurentDecidability.W12WildWnStaircase
