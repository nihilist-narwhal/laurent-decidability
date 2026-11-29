import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.Valuation.ValuationSubring
import MVLean.Research.LaurentDecidability.CoupledArtinSchreier
import MVLean.Research.LaurentDecidability.PerfectWittLengthTwo

/-!
# Exact Coupled All-Length Artin–Schreier–Witt Images over Perfect Rank-1 Valued Fields

This module lifts Wave 3's flagship Theorem 1.1 (`PerfectWittLengthTwo.exact_coupled_W2_image`)
from Witt length `n = 2` to **ARBITRARY finite Witt length `n ≥ 1`** over ANY perfect rank-1
valued field `(L, v)` of characteristic `p` with nontrivial valuation and `𝔪_L ⊆ ℘_1(L)`
(zero completeness hypothesis — covering both the Henselian perfection `𝔽_q((t))^perf` and its
completion `\widehat{𝔽_q((t))^perf}`).

## Main Results (all unconditional, zero `sorry`, standard axioms only)
1. **Exact Length-`n` Witt Algebra, `ZMod (p^n)`-Action & Open-Ball Triviality**
   (`wn_init_add_VShift`, `wn_p_pow_nsmul`, `inWnWP_VShift_iff`, `wnEq_p_pow_zsmul`,
    `wn_exact_seq_truncate`, `inWnWP_of_val_lt_one`, `toW2_add`, `toW2_wp`):
   Built cleanly on Mathlib's `TruncatedWittVector p n R`, with exact zero-carry decomposition,
   exact Witt sequence `0 → W_{n-k}/℘_{n-k} → W_n/℘_n → W_k/℘_k → 0`, and open-ball triviality
   `𝔪_L^n ⊆ ℘_n(W_n(L))` proved conceptually via `v.valuationSubring` and residue-field functoriality.
2. **Smith Normal Form Splitting over `ZMod (p^n)` (`zmod_ppow_submodule_split`)**:
   Every submodule `V ≤ (Fin m → ZMod (p^n))` admits a `ZMod (p^n)`-basis `(e_1, ..., e_m)`
   and exponents `a_1, ..., a_m ∈ {0, ..., n}` with exact membership criterion
   `∑ c_i • e_i ∈ V ↔ ∀ i, (p ^ a_i : ZMod (p^n)) ∣ c_i`.
3. **Canonical Sequential Polynomial `W_n`-Reduction & Subring-Functorial Collapse Submodule**
   (`wnReduce`, `IsWnCollapsedAt`, `isWnCollapsedAt_add`, `isWnCollapsedAt_VShift_iff`,
    `isWnCollapsedAt_p_pow_zsmul_iff`, `wnCollapsedSubmodule`, `coupled_Wn_submodule_constraint`):
   Closure of `IsWnCollapsedAt` under Witt addition and `ZMod (p^n)`-scaling holds for ALL `n ≥ 1`
   via subring functoriality of `TruncatedWittVector p n` on the ball-bounded polynomial subring
   `𝒪_{L[X], r}`.
4. **Exact Coupled All-Length `W_n` Image Theorem (`exact_coupled_Wn_image`)**:
   By strong induction on total Witt length `N = ∑ ℓ_i` over mixed-length systems (`ℓ_i ≥ 1`),
   combining length-flag shearing with Wave 3's `w2_demotion_not_collapsed` on the first two
   coordinates of each demoted row (`k → k - 1`), the joint image of `m` arbitrary polynomial
   `W_n`-rows on `B°(x₀, r)` in `(W_n(L) / ℘_n(W_n(L)))^m` is **EXACTLY** the coset of the
   `ℤ/p^nℤ`-submodule `wnCollapsedSubmodule v p (shift W x₀) r`.
5. **Single-Row `(n + 1)`-Way Trichotomy, Shifted Critical Radii & Mixed Boolean Reduction**
   (`single_row_Wn_trichotomy`, `single_row_Wn_shifted_radii`, `exact_coupled_Wn_mixed_boolean_iff`):
   At `m = 1`, exact monotone shifted critical radii `ρ_1 ≤ ρ_2 ≤ ... ≤ ρ_n` in `WithBot ℝ`
   govern all `n + 1` image regimes (Full / `V^1`-coset / ... / `V^{n-1}`-coset / Singleton).
   Whenever `L / ℘_1(L)` is infinite, arbitrary conjunctions of positive and negative coupled
   polynomial `W_n`-conditions on `B°(x₀, r)` reduce via B. H. Neumann's lemma to finitely many
   effective `ℤ/p^nℤ`-linear consistency checks.
-/

noncomputable section

namespace MVLean.Research.LaurentDecidability.PerfectWittAllLength

open Polynomial Finset
open MVLean.Research.LaurentDecidability.CoupledAS
open MVLean.Research.LaurentDecidability.PerfectWittLengthTwo

/-! ### Section 1: Exact Length-`n` Witt Algebra, `ZMod (p^n)`-Action & Open-Ball Triviality -/

section WittAllLengthCore

/-- Truncated Witt vectors of length `n` over `R` at prime `p`. -/
abbrev Wn (p n : ℕ) (R : Type*) := TruncatedWittVector p n R

variable (p : ℕ) [Fact p.Prime]

section RingMaps

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Functorial ring homomorphism `W_n(R) →+* W_n(S)` induced by `φ : R →+* S`. -/
def wnMap (n : ℕ) (φ : R →+* S) : Wn p n R →+* Wn p n S :=
  RingHom.liftOfRightInverse (WittVector.truncate n) TruncatedWittVector.out
    TruncatedWittVector.truncateFun_out
    ⟨(WittVector.truncate n).comp (WittVector.map φ), by
      intro x hx
      rw [WittVector.mem_ker_truncate] at hx
      rw [RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker, WittVector.mem_ker_truncate]
      intro i hi
      rw [WittVector.map_coeff, hx i hi, map_zero]⟩

private theorem truncate_out_eq (n : ℕ) (x : Wn p n R) :
    WittVector.truncate n x.out = x :=
  TruncatedWittVector.truncateFun_out x

@[simp]
theorem wnMap_truncate_witt (n : ℕ) (φ : R →+* S) (x : WittVector p R) :
    wnMap p n φ (WittVector.truncate n x) = WittVector.truncate n (WittVector.map φ x) :=
  RingHom.liftOfRightInverse_comp_apply _ _ _ _ _

@[simp]
theorem coeff_wnMap (n : ℕ) (φ : R →+* S) (x : Wn p n R) (i : Fin n) :
    (wnMap p n φ x).coeff i = φ (x.coeff i) := by
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p n R x
  rw [wnMap_truncate_witt, WittVector.coeff_truncate, WittVector.coeff_truncate,
    WittVector.map_coeff]

theorem wnMap_id (n : ℕ) (x : Wn p n R) : wnMap p n (RingHom.id R) x = x := by
  ext i; simp

theorem wnMap_comp (n : ℕ) (ψ : S →+* T) (φ : R →+* S) (x : Wn p n R) :
    wnMap p n (ψ.comp φ) x = wnMap p n ψ (wnMap p n φ x) := by
  ext i; simp

theorem wnMap_truncate {n m : ℕ} (hm : n ≤ m) (φ : R →+* S) (x : Wn p m R) :
    TruncatedWittVector.truncate hm (wnMap p m φ x) = wnMap p n φ (TruncatedWittVector.truncate hm x) := by
  ext i; simp

theorem wnMap_injective (n : ℕ) {φ : R →+* S} (hφ : Function.Injective φ) :
    Function.Injective (wnMap p n φ) := by
  intro x y h
  ext i
  exact hφ (by simpa using congrArg (fun z => z.coeff i) h)

/-- Teichmüller lift `a ↦ (a, 0, ..., 0)` into `W_n(R)`. -/
def wnTeich (n : ℕ) (a : R) : Wn p n R :=
  WittVector.truncate n (WittVector.teichmuller p a)

@[simp]
theorem coeff_wnTeich (n : ℕ) (a : R) (i : Fin n) :
    (wnTeich p n a).coeff i = if i.1 = 0 then a else 0 := by
  unfold wnTeich
  rw [WittVector.coeff_truncate]
  rcases Nat.eq_zero_or_pos i.1 with h0 | hpos
  · rw [h0, ite_eq_left_iff.mpr (fun h => absurd rfl h), WittVector.teichmuller_coeff_zero]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hpos.ne'), WittVector.teichmuller_coeff_pos _ _ _ hpos]

@[simp]
theorem wnTeich_zero (n : ℕ) : wnTeich p n (0 : R) = 0 := by
  ext i; simp

@[simp]
theorem wnMap_teich (n : ℕ) (φ : R →+* S) (a : R) :
    wnMap p n φ (wnTeich p n a) = wnTeich p n (φ a) := by
  ext i; simp only [coeff_wnMap, coeff_wnTeich]; split_ifs <;> simp

@[simp]
theorem truncate_wnTeich {n m : ℕ} (hm : n ≤ m) (a : R) :
    TruncatedWittVector.truncate hm (wnTeich p m a) = wnTeich p n a := by
  ext i; simp

/-- Iterated Verschiebung additive embedding `V^k : W_{n - k}(R) →+ W_n(R)` for `k ≤ n`. -/
def wnVShift {n k : ℕ} (_hk : k ≤ n) : Wn p (n - k) R →+ Wn p n R where
  toFun x := WittVector.truncate n (WittVector.verschiebung^[k] x.out)
  map_zero' := by
    have hout : (0 : Wn p (n - k) R).out = 0 := by
      ext i; unfold TruncatedWittVector.out; dsimp only; split_ifs <;> simp
    rw [hout]
    have hiter : ∀ m : ℕ, (WittVector.verschiebung (p := p) (R := R))^[m] 0 = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]
    rw [hiter k, map_zero]
  map_add' x y := by
    have hiter_add : ∀ (k : ℕ) (a b : WittVector p R),
        WittVector.verschiebung^[k] (a + b) =
          WittVector.verschiebung^[k] a + WittVector.verschiebung^[k] b := by
      intro k a b
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ih, map_add]
    have hinit : WittVector.truncate n (WittVector.verschiebung^[k] (x + y).out) =
        WittVector.truncate n (WittVector.verschiebung^[k] (x.out + y.out)) := by
      ext i
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      by_cases hi : i.1 < k
      · rw [WittVector.iterate_verschiebung_coeff_eq_zero _ hi,
          WittVector.iterate_verschiebung_coeff_eq_zero _ hi]
      · have hge : k ≤ i.1 := Nat.le_of_not_lt hi
        have heq : i.1 = (i.1 - k) + k := (Nat.sub_add_cancel hge).symm
        rw [heq, WittVector.iterate_verschiebung_coeff, WittVector.iterate_verschiebung_coeff]
        have hlt : i.1 - k < n - k := by omega
        have hc1 : (x + y).out.coeff (i.1 - k) = (x + y).coeff ⟨i.1 - k, hlt⟩ :=
          TruncatedWittVector.coeff_out (x + y) ⟨i.1 - k, hlt⟩
        rw [hc1]
        change (WittVector.truncate (n - k) (x.out + y.out)).coeff ⟨i.1 - k, hlt⟩ = _
        rw [WittVector.coeff_truncate]
    rw [hinit, hiter_add, map_add]

theorem coeff_wnVShift {n k : ℕ} (hk : k ≤ n) (x : Wn p (n - k) R) (i : Fin n) :
    (wnVShift p hk x).coeff i =
      if h : k ≤ i.1 then x.coeff ⟨i.1 - k, by omega⟩ else 0 := by
  change (WittVector.truncate n (WittVector.verschiebung^[k] x.out)).coeff i = _
  rw [WittVector.coeff_truncate]
  split_ifs with h
  · have heq : i.1 = (i.1 - k) + k := (Nat.sub_add_cancel h).symm
    conv_lhs => rw [heq]
    rw [WittVector.iterate_verschiebung_coeff]
    exact TruncatedWittVector.coeff_out x ⟨i.1 - k, by omega⟩
  · exact WittVector.iterate_verschiebung_coeff_eq_zero _ (Nat.lt_of_not_ge h)

theorem wnVShift_injective {n k : ℕ} (hk : k ≤ n) :
    Function.Injective (wnVShift p (R := R) hk) := by
  intro x y h
  ext j
  have hi : j.1 + k < n := by omega
  have h1 := congrArg (fun z => z.coeff ⟨j.1 + k, hi⟩) h
  rw [coeff_wnVShift, coeff_wnVShift] at h1
  simp only [Nat.le_add_left, ↓reduceDIte, Nat.add_sub_cancel] at h1
  exact h1

theorem wnMap_VShift {n k : ℕ} (hk : k ≤ n) (φ : R →+* S) (x : Wn p (n - k) R) :
    wnMap p n φ (wnVShift p hk x) = wnVShift p hk (wnMap p (n - k) φ x) := by
  ext i
  rw [coeff_wnMap, coeff_wnVShift, coeff_wnVShift]
  split_ifs with h
  · rw [coeff_wnMap]
  · exact map_zero φ

theorem wnVShift_zero_eq {n : ℕ} (x : Wn p (n - 0) R) :
    wnVShift p (Nat.zero_le n) x = x := by
  ext i
  rw [coeff_wnVShift]
  simp only [Nat.zero_le, ↓reduceDIte, Nat.sub_zero]

/-- Prefix `wnInit p hk x = (x_0, ..., x_{k-1}, 0, ..., 0)` in `W_n(R)`. -/
def wnInit {n k : ℕ} (_hk : k ≤ n) (x : Wn p n R) : Wn p n R :=
  WittVector.truncate n (WittVector.init k x.out)

/-- Suffix `wnTail p hk x = (x_k, ..., x_{n-1})` in `W_{n - k}(R)`. -/
def wnTail {n k : ℕ} (_hk : k ≤ n) (x : Wn p n R) : Wn p (n - k) R :=
  TruncatedWittVector.mk p fun j => x.coeff ⟨j.1 + k, by omega⟩

@[simp]
theorem coeff_wnInit {n k : ℕ} (hk : k ≤ n) (x : Wn p n R) (i : Fin n) :
    (wnInit p hk x).coeff i = if i.1 < k then x.coeff i else 0 := by
  unfold wnInit
  rw [WittVector.coeff_truncate]
  unfold WittVector.init WittVector.select
  rw [WittVector.coeff_mk]
  split_ifs with hi
  · exact TruncatedWittVector.coeff_out x i
  · rfl

omit [Fact p.Prime] [CommRing R] in
@[simp]
theorem coeff_wnTail {n k : ℕ} (hk : k ≤ n) (x : Wn p n R) (j : Fin (n - k)) :
    (wnTail p hk x).coeff j = x.coeff ⟨j.1 + k, by omega⟩ := rfl

/-- **Exact Zero-Carry Split in `W_n(R)` (`wn_init_add_VShift`):**
For EVERY `k ≤ n` and EVERY `x : W_n(R)`, `x = wnInit k x + V^k (wnTail k x)` identically! -/
theorem wn_init_add_VShift {n k : ℕ} (hk : k ≤ n) (x : Wn p n R) :
    wnInit p hk x + wnVShift p hk (wnTail p hk x) = x := by
  have htail : WittVector.truncate n (WittVector.tail k x.out) =
      wnVShift p hk (wnTail p hk x) := by
    ext i
    rw [WittVector.coeff_truncate, coeff_wnVShift]
    unfold WittVector.tail WittVector.select
    rw [WittVector.coeff_mk]
    split_ifs with hi
    · rw [coeff_wnTail]
      have h1 : (⟨i.1 - k + k, by omega⟩ : Fin n) = i := Fin.ext (Nat.sub_add_cancel hi)
      rw [h1]
      exact TruncatedWittVector.coeff_out x i
    · rfl
  rw [← htail, wnInit, ← map_add, WittVector.init_add_tail, truncate_out_eq]

/-- If the first `k` coordinates of `x : W_n(R)` vanish, then `x = V^k (wnTail k x)`. -/
theorem wn_eq_VShift_tail_of_zero {n k : ℕ} (hk : k ≤ n) {x : Wn p n R}
    (hx : ∀ i : Fin n, i.1 < k → x.coeff i = 0) :
    x = wnVShift p hk (wnTail p hk x) := by
  have hinit0 : wnInit p hk x = 0 := by
    ext i; rw [coeff_wnInit, TruncatedWittVector.coeff_zero]
    split_ifs with hi
    · exact hx i hi
    · rfl
  have hsp := wn_init_add_VShift p hk x
  rw [hinit0, zero_add] at hsp
  exact hsp.symm

end RingMaps

section CharPOps

variable {R S : Type*} [CommRing R] [CharP R p] [CommRing S] [CharP S p]

/-- Witt Frobenius endomorphism `F : W_n(R) →+* W_n(R)` in char `p`, acting by `a_i ↦ a_i^p`. -/
def wnFrob (n : ℕ) : Wn p n R →+* Wn p n R :=
  wnMap p n (frobenius R p)

@[simp]
theorem coeff_wnFrob (n : ℕ) (x : Wn p n R) (i : Fin n) :
    (wnFrob p n x).coeff i = (x.coeff i) ^ p := by
  unfold wnFrob; rw [coeff_wnMap]; rfl

theorem wnFrob_truncate_witt (n : ℕ) (x : WittVector p R) :
    wnFrob p n (WittVector.truncate n x) = WittVector.truncate n (WittVector.frobenius x) := by
  ext i; simp

theorem wnFrob_truncate {n m : ℕ} (hm : n ≤ m) (x : Wn p m R) :
    TruncatedWittVector.truncate hm (wnFrob p m x) = wnFrob p n (TruncatedWittVector.truncate hm x) := by
  ext i; simp

theorem wnMap_frob (n : ℕ) (φ : R →+* S) (x : Wn p n R) :
    wnMap p n φ (wnFrob p n x) = wnFrob p n (wnMap p n φ x) := by
  ext i; simp

theorem wnVShift_frob {n k : ℕ} (hk : k ≤ n) (x : Wn p (n - k) R) :
    wnFrob p n (wnVShift p hk x) = wnVShift p hk (wnFrob p (n - k) x) := by
  ext i
  rw [coeff_wnFrob, coeff_wnVShift, coeff_wnVShift]
  split_ifs with h
  · rw [coeff_wnFrob]
  · exact zero_pow (Fact.out : p.Prime).ne_zero

/-- Artin–Schreier–Witt operator `℘_n(x) = F(x) - x` as an additive endomorphism of `W_n(R)`. -/
def wnWp (n : ℕ) : Wn p n R →+ Wn p n R where
  toFun x := wnFrob p n x - x
  map_zero' := by simp
  map_add' x y := by rw [map_add]; abel

theorem wnWp_apply (n : ℕ) (x : Wn p n R) : wnWp p n x = wnFrob p n x - x := rfl

theorem wnWp_truncate {n m : ℕ} (hm : n ≤ m) (x : Wn p m R) :
    TruncatedWittVector.truncate hm (wnWp p m x) = wnWp p n (TruncatedWittVector.truncate hm x) := by
  rw [wnWp_apply, wnWp_apply, map_sub, wnFrob_truncate]

theorem wnMap_wp (n : ℕ) (φ : R →+* S) (x : Wn p n R) :
    wnMap p n φ (wnWp p n x) = wnWp p n (wnMap p n φ x) := by
  rw [wnWp_apply, wnWp_apply, map_sub, wnMap_frob]

theorem wnVShift_wp {n k : ℕ} (hk : k ≤ n) (x : Wn p (n - k) R) :
    wnWp p n (wnVShift p hk x) = wnVShift p hk (wnWp p (n - k) x) := by
  rw [wnWp_apply, wnWp_apply, map_sub, wnVShift_frob]

/-- Membership in `℘_n(W_n(R))`. -/
def InWnWP (n : ℕ) (x : Wn p n R) : Prop :=
  ∃ u : Wn p n R, wnWp p n u = x

/-- Congruence modulo `℘_n(W_n(R))`. -/
def WnEq (n : ℕ) (x y : Wn p n R) : Prop :=
  InWnWP p n (x - y)

theorem inWnWP_zero (n : ℕ) : InWnWP p n (0 : Wn p n R) := ⟨0, map_zero _⟩

theorem inWnWP_add {n : ℕ} {x y : Wn p n R} (hx : InWnWP p n x) (hy : InWnWP p n y) :
    InWnWP p n (x + y) := by
  rcases hx with ⟨u, rfl⟩; rcases hy with ⟨w, rfl⟩; exact ⟨u + w, map_add _ u w⟩

theorem inWnWP_neg {n : ℕ} {x : Wn p n R} (hx : InWnWP p n x) : InWnWP p n (-x) := by
  rcases hx with ⟨u, rfl⟩; exact ⟨-u, map_neg _ u⟩

theorem inWnWP_sub {n : ℕ} {x y : Wn p n R} (hx : InWnWP p n x) (hy : InWnWP p n y) :
    InWnWP p n (x - y) := by
  rcases hx with ⟨u, rfl⟩; rcases hy with ⟨w, rfl⟩; exact ⟨u - w, map_sub _ u w⟩

theorem inWnWP_nsmul {n : ℕ} (k : ℕ) {x : Wn p n R} (hx : InWnWP p n x) :
    InWnWP p n (k • x) := by
  rcases hx with ⟨u, rfl⟩; exact ⟨k • u, map_nsmul _ k u⟩

theorem inWnWP_map {n : ℕ} (φ : R →+* S) {x : Wn p n R} (hx : InWnWP p n x) :
    InWnWP p n (wnMap p n φ x) := by
  rcases hx with ⟨u, rfl⟩; exact ⟨wnMap p n φ u, (wnMap_wp p n φ u).symm⟩

theorem inWnWP_truncate {n m : ℕ} (hm : n ≤ m) {x : Wn p m R} (hx : InWnWP p m x) :
    InWnWP p n (TruncatedWittVector.truncate hm x) := by
  rcases hx with ⟨u, rfl⟩; exact ⟨TruncatedWittVector.truncate hm u, (wnWp_truncate p hm u).symm⟩

theorem wnEq_refl {n : ℕ} (x : Wn p n R) : WnEq p n x x := by
  unfold WnEq; rw [sub_self]; exact inWnWP_zero p n

theorem wnEq_symm {n : ℕ} {x y : Wn p n R} (h : WnEq p n x y) : WnEq p n y x := by
  unfold WnEq at *; rw [← neg_sub]; exact inWnWP_neg p h

theorem wnEq_trans {n : ℕ} {x y z : Wn p n R} (h1 : WnEq p n x y) (h2 : WnEq p n y z) :
    WnEq p n x z := by
  unfold WnEq at *; rw [show x - z = (x - y) + (y - z) by abel]; exact inWnWP_add p h1 h2

theorem wnEq_add {n : ℕ} {x₁ y₁ x₂ y₂ : Wn p n R} (h1 : WnEq p n x₁ y₁) (h2 : WnEq p n x₂ y₂) :
    WnEq p n (x₁ + x₂) (y₁ + y₂) := by
  unfold WnEq at *; rw [show (x₁ + x₂) - (y₁ + y₂) = (x₁ - y₁) + (x₂ - y₂) by abel]
  exact inWnWP_add p h1 h2

theorem wnEq_neg {n : ℕ} {x y : Wn p n R} (h : WnEq p n x y) : WnEq p n (-x) (-y) := by
  unfold WnEq at *; rw [show -x - -y = -(x - y) by abel]; exact inWnWP_neg p h

theorem wnEq_sub {n : ℕ} {x₁ y₁ x₂ y₂ : Wn p n R} (h1 : WnEq p n x₁ y₁) (h2 : WnEq p n x₂ y₂) :
    WnEq p n (x₁ - x₂) (y₁ - y₂) := by
  unfold WnEq at *; rw [show (x₁ - x₂) - (y₁ - y₂) = (x₁ - y₁) - (x₂ - y₂) by abel]
  exact inWnWP_sub p h1 h2

theorem wnEq_nsmul {n : ℕ} (k : ℕ) {x y : Wn p n R} (h : WnEq p n x y) :
    WnEq p n (k • x) (k • y) := by
  unfold WnEq at *; rw [← smul_sub]; exact inWnWP_nsmul p k h

theorem wnEq_map {n : ℕ} (φ : R →+* S) {x y : Wn p n R} (h : WnEq p n x y) :
    WnEq p n (wnMap p n φ x) (wnMap p n φ y) := by
  unfold WnEq at *; rw [← map_sub]; exact inWnWP_map p φ h

theorem wnEq_truncate {n m : ℕ} (hm : n ≤ m) {x y : Wn p m R} (h : WnEq p m x y) :
    WnEq p n (TruncatedWittVector.truncate hm x) (TruncatedWittVector.truncate hm y) := by
  unfold WnEq at *; rw [← map_sub]; exact inWnWP_truncate p hm h

theorem wnEq_frob {n : ℕ} (x : Wn p n R) : WnEq p n (wnFrob p n x) x := ⟨x, rfl⟩

theorem wnEq_frob_iter {n : ℕ} (k : ℕ) (x : Wn p n R) :
    WnEq p n ((wnFrob p n)^[k] x) x := by
  induction k with
  | zero => exact wnEq_refl p x
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact wnEq_trans p (wnEq_frob p _) ih

/-- **Exact `p^k`-Multiplication Identity in `W_n(R)` (`wn_p_pow_nsmul`):**
In char `p`, `(p^k) • x = V^k (F^k (truncate_{n - k} x))` for every `k ≤ n`! -/
theorem wn_p_pow_nsmul {n k : ℕ} (hk : k ≤ n) (x : Wn p n R) :
    (p ^ k : ℕ) • x =
      wnVShift p hk ((wnFrob p (n - k))^[k] (TruncatedWittVector.truncate (Nat.sub_le n k) x)) := by
  have h1 : (p ^ k : ℕ) • x = WittVector.truncate n (x.out * (p : WittVector p R) ^ k) := by
    rw [map_mul, map_pow, map_natCast, truncate_out_eq, mul_comm,
      nsmul_eq_mul, Nat.cast_pow]
  rw [h1, ← WittVector.iterate_verschiebung_iterate_frobenius]
  ext i
  rw [WittVector.coeff_truncate, coeff_wnVShift]
  split_ifs with hi
  · have heq : i.1 = (i.1 - k) + k := (Nat.sub_add_cancel hi).symm
    conv_lhs => rw [heq]
    rw [WittVector.iterate_verschiebung_coeff, WittVector.iterate_frobenius_coeff]
    have hiter_frob : ∀ (s : ℕ) (z : Wn p (n - k) R) (j : Fin (n - k)),
        ((wnFrob p (n - k))^[s] z).coeff j = (z.coeff j) ^ (p ^ s) := by
      intro s z j
      induction s with
      | zero => simp
      | succ s ih =>
        rw [Function.iterate_succ_apply', coeff_wnFrob, ih, ← pow_mul, ← pow_succ]
    rw [hiter_frob, TruncatedWittVector.coeff_truncate]
    have hlt : i.1 - k < n - k := by omega
    have hlt' : i.1 - k < n := by omega
    rw [show x.out.coeff (i.1 - k) = x.coeff ⟨i.1 - k, hlt'⟩ from
      TruncatedWittVector.coeff_out x ⟨i.1 - k, hlt'⟩]
    rfl
  · exact WittVector.iterate_verschiebung_coeff_eq_zero _ (Nat.lt_of_not_ge hi)

/-- `p^n • x = 0` in `W_n(R)` over any char-`p` ring `R`! -/
theorem wn_p_pow_eq_zero (n : ℕ) (x : Wn p n R) : (p ^ n : ℕ) • x = 0 := by
  rw [wn_p_pow_nsmul p le_rfl]
  ext i
  rw [coeff_wnVShift, TruncatedWittVector.coeff_zero]
  exact dite_eq_right (Nat.not_le.mpr i.2)

/-- `ZMod (p^n)`-scalar action on `W_n(R)` in characteristic `p`. -/
def wnZsmul (n : ℕ) (c : ZMod (p ^ n)) (x : Wn p n R) : Wn p n R :=
  c.val • x

theorem wnZsmul_natCast (n : ℕ) (k : ℕ) (x : Wn p n R) :
    wnZsmul p n (k : ZMod (p ^ n)) x = k • x := by
  unfold wnZsmul
  have hpos : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have : NeZero (p ^ n) := ⟨hpos.ne'⟩
  rw [ZMod.val_natCast]
  have hdiv := (Nat.div_add_mod k (p ^ n)).symm
  conv_rhs => rw [hdiv, add_smul, mul_comm, mul_smul, wn_p_pow_eq_zero, smul_zero, zero_add]

theorem wnZsmul_zero (n : ℕ) (x : Wn p n R) : wnZsmul p n 0 x = 0 := by
  simpa using wnZsmul_natCast p n 0 x

theorem wnZsmul_one (n : ℕ) (x : Wn p n R) : wnZsmul p n 1 x = x := by
  simpa using wnZsmul_natCast p n 1 x

omit [CharP R p] in
theorem wnZsmul_zero_el (n : ℕ) (c : ZMod (p ^ n)) : wnZsmul p n c (0 : Wn p n R) = 0 := by
  unfold wnZsmul; exact smul_zero _

theorem wnZsmul_add_scalar (n : ℕ) (c d : ZMod (p ^ n)) (x : Wn p n R) :
    wnZsmul p n (c + d) x = wnZsmul p n c x + wnZsmul p n d x := by
  have : NeZero (p ^ n) := ⟨(pow_pos (Fact.out : p.Prime).pos n).ne'⟩
  rw [← ZMod.natCast_zmod_val c, ← ZMod.natCast_zmod_val d, ← Nat.cast_add,
    wnZsmul_natCast, wnZsmul_natCast, wnZsmul_natCast, add_smul]

theorem wnZsmul_mul_scalar (n : ℕ) (c d : ZMod (p ^ n)) (x : Wn p n R) :
    wnZsmul p n (c * d) x = wnZsmul p n c (wnZsmul p n d x) := by
  have : NeZero (p ^ n) := ⟨(pow_pos (Fact.out : p.Prime).pos n).ne'⟩
  rw [← ZMod.natCast_zmod_val c, ← ZMod.natCast_zmod_val d, ← Nat.cast_mul,
    wnZsmul_natCast, wnZsmul_natCast, wnZsmul_natCast, mul_smul]

omit [CharP R p] in
theorem wnZsmul_add (n : ℕ) (c : ZMod (p ^ n)) (x y : Wn p n R) :
    wnZsmul p n c (x + y) = wnZsmul p n c x + wnZsmul p n c y := by
  unfold wnZsmul; exact smul_add _ _ _

omit [CharP R p] in
theorem wnZsmul_sub (n : ℕ) (c : ZMod (p ^ n)) (x y : Wn p n R) :
    wnZsmul p n c (x - y) = wnZsmul p n c x - wnZsmul p n c y := by
  unfold wnZsmul; exact smul_sub _ _ _

omit [CharP R p] in
theorem wnZsmul_neg (n : ℕ) (c : ZMod (p ^ n)) (x : Wn p n R) :
    wnZsmul p n c (-x) = -wnZsmul p n c x := by
  unfold wnZsmul; exact smul_neg _ _

omit [CharP R p] [CharP S p] in
theorem wnMap_zsmul (n : ℕ) (φ : R →+* S) (c : ZMod (p ^ n)) (x : Wn p n R) :
    wnMap p n φ (wnZsmul p n c x) = wnZsmul p n c (wnMap p n φ x) := by
  unfold wnZsmul; exact map_nsmul _ _ _

theorem wnEq_zsmul {n : ℕ} (c : ZMod (p ^ n)) {x y : Wn p n R} (h : WnEq p n x y) :
    WnEq p n (wnZsmul p n c x) (wnZsmul p n c y) :=
  wnEq_nsmul p c.val h

theorem wnZsmul_p_pow {n k : ℕ} (hk : k ≤ n) (x : Wn p n R) :
    wnZsmul p n ((p : ZMod (p ^ n)) ^ k) x =
      wnVShift p hk ((wnFrob p (n - k))^[k] (TruncatedWittVector.truncate (Nat.sub_le n k) x)) := by
  rw [← Nat.cast_pow, wnZsmul_natCast, wn_p_pow_nsmul p hk]

/-- **Exact `p^k`-Action Modulo `℘_n` (`wnEq_p_pow_zsmul`):**
`p^k • [x] = [V^k (truncate_{n - k} x)]` in `W_n(R) / ℘_n(W_n(R))`! -/
theorem wnEq_p_pow_zsmul {n k : ℕ} (hk : k ≤ n) (x : Wn p n R) :
    WnEq p n (wnZsmul p n ((p : ZMod (p ^ n)) ^ k) x)
      (wnVShift p hk (TruncatedWittVector.truncate (Nat.sub_le n k) x)) := by
  rw [wnZsmul_p_pow p hk]
  have hf := wnEq_frob_iter p k (TruncatedWittVector.truncate (Nat.sub_le n k) x)
  rcases hf with ⟨u, hu⟩
  refine ⟨wnVShift p hk u, ?_⟩
  rw [wnVShift_wp, hu, map_sub]

/-- **Exact Injectivity of `V^k` on `W_{n - k}(R) / ℘_{n - k} → W_n(R) / ℘_n` (`inWnWP_VShift_iff`):**
Works over EVERY char-`p` commutative ring `R` via the zero-carry split `init + tail`! -/
theorem inWnWP_VShift_iff {n k : ℕ} (hk : k ≤ n) (x : Wn p (n - k) R) :
    InWnWP p n (wnVShift p hk x) ↔ InWnWP p (n - k) x := by
  constructor
  · rintro ⟨u, hu⟩
    -- Look at the first `k` coordinates of `F(u) - u = V^k(x)`: they are 0!
    -- Therefore `F(init k u) = init k u`, so `℘_n(init k u) = 0`!
    have hinit_fix : wnFrob p n (wnInit p hk u) = wnInit p hk u := by
      -- Since `TruncatedWittVector.truncate hk (wnWp p n u) = 0`, we have `F(trunc u) = trunc u`!
      have htr0 : TruncatedWittVector.truncate hk (wnWp p n u) = 0 := by
        rw [hu]
        ext j
        rw [TruncatedWittVector.coeff_truncate, coeff_wnVShift, TruncatedWittVector.coeff_zero]
        exact dite_eq_right (Nat.not_le.mpr j.2)
      rw [wnWp_truncate, wnWp_apply, sub_eq_zero] at htr0
      ext i
      rw [coeff_wnFrob, coeff_wnInit]
      split_ifs with hi
      · have hj := congrArg (fun z => z.coeff ⟨i.1, hi⟩) htr0
        simp only [coeff_wnFrob, TruncatedWittVector.coeff_truncate] at hj
        exact hj
      · exact zero_pow (Fact.out : p.Prime).ne_zero
    have hwp_init : wnWp p n (wnInit p hk u) = 0 := by
      rw [wnWp_apply, hinit_fix, sub_self]
    have hsp := wn_init_add_VShift p hk u
    have hwp_tail : wnVShift p hk (wnWp p (n - k) (wnTail p hk u)) = wnVShift p hk x := by
      rw [← wnVShift_wp]
      have h2 := congrArg (wnWp p n) hsp
      rw [map_add, hwp_init, zero_add, hu] at h2
      exact h2
    exact ⟨wnTail p hk u, wnVShift_injective p hk hwp_tail⟩
  · rintro ⟨u, rfl⟩
    exact ⟨wnVShift p hk u, wnVShift_wp p hk u⟩

theorem wnEq_VShift_iff {n k : ℕ} (hk : k ≤ n) (x y : Wn p (n - k) R) :
    WnEq p n (wnVShift p hk x) (wnVShift p hk y) ↔ WnEq p (n - k) x y := by
  unfold WnEq; rw [← map_sub]; exact inWnWP_VShift_iff p hk (x - y)

/-- **Exact Witt Sequence at Level `k ≤ n` (`wn_exact_seq_truncate`):**
`truncate k x ∈ ℘_k(W_k(R)) ↔ ∃ y ∈ W_{n - k}(R), x ≡_{℘_n} V^k(y)`! -/
theorem wn_exact_seq_truncate {n k : ℕ} (hk : k ≤ n) (x : Wn p n R) :
    InWnWP p k (TruncatedWittVector.truncate hk x) ↔
      ∃ y : Wn p (n - k) R, WnEq p n x (wnVShift p hk y) := by
  constructor
  · rintro ⟨u, hu⟩
    let u_lift : Wn p n R := WittVector.truncate n u.out
    have htr_u : TruncatedWittVector.truncate hk u_lift = u := by
      ext i
      simp only [u_lift, TruncatedWittVector.coeff_truncate, WittVector.coeff_truncate]
      exact TruncatedWittVector.coeff_out u i
    let d := x - wnWp p n u_lift
    have hd_zero : ∀ i : Fin n, i.1 < k → d.coeff i = 0 := by
      intro i hi
      have htr_d : TruncatedWittVector.truncate hk d = 0 := by
        dsimp only [d]
        rw [map_sub, wnWp_truncate, htr_u, hu, sub_self]
      have h := congrArg (fun z => z.coeff ⟨i.1, hi⟩) htr_d
      rw [TruncatedWittVector.coeff_truncate, TruncatedWittVector.coeff_zero] at h
      have hfi : Fin.castLE hk ⟨i.1, hi⟩ = i := Fin.ext rfl
      rwa [hfi] at h
    refine ⟨wnTail p hk d, ⟨u_lift, ?_⟩⟩
    have hd_eq := wn_eq_VShift_tail_of_zero p hk hd_zero
    rw [← hd_eq]; dsimp only [d]; abel
  · rintro ⟨y, hy⟩
    have htr := inWnWP_truncate p hk hy
    rw [map_sub] at htr
    have hVy0 : TruncatedWittVector.truncate hk (wnVShift p hk y) = 0 := by
      ext i
      rw [TruncatedWittVector.coeff_truncate, coeff_wnVShift, TruncatedWittVector.coeff_zero]
      exact dite_eq_right (Nat.not_le.mpr i.2)
    rwa [hVy0, sub_zero] at htr

omit [CharP R p] in
/-- Coordinate-0 projection `W_n(R) →+* R` for `n ≥ 1`. -/
theorem coeff_zero_add {n : ℕ} (hn : 1 ≤ n) (x y : Wn p n R) :
    (x + y).coeff ⟨0, hn⟩ = x.coeff ⟨0, hn⟩ + y.coeff ⟨0, hn⟩ := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p n R x
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p n R y
  rw [← map_add, WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate]
  exact WittVector.add_coeff_zero x y

omit [CharP R p] in
theorem coeff_zero_sub {n : ℕ} (hn : 1 ≤ n) (x y : Wn p n R) :
    (x - y).coeff ⟨0, hn⟩ = x.coeff ⟨0, hn⟩ - y.coeff ⟨0, hn⟩ := by
  have h := coeff_zero_add p hn (x - y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem coeff_zero_wp {n : ℕ} (hn : 1 ≤ n) (x : Wn p n R) :
    (wnWp p n x).coeff ⟨0, hn⟩ = wp p (x.coeff ⟨0, hn⟩) := by
  rw [wnWp_apply, coeff_zero_sub p hn, coeff_wnFrob]; rfl

theorem inWnWP_coeff_zero {n : ℕ} (hn : 1 ≤ n) {x : Wn p n R} (hx : InWnWP p n x) :
    InWP p (x.coeff ⟨0, hn⟩) := by
  rcases hx with ⟨u, rfl⟩; exact ⟨u.coeff ⟨0, hn⟩, (coeff_zero_wp p hn u).symm⟩

theorem wnEq_coeff_zero {n : ℕ} (hn : 1 ≤ n) {x y : Wn p n R} (h : WnEq p n x y) :
    ASEq p (x.coeff ⟨0, hn⟩) (y.coeff ⟨0, hn⟩) := by
  have h1 := inWnWP_coeff_zero p hn h
  rwa [coeff_zero_sub p hn] at h1

theorem inWnWP_one_iff (x : Wn p 1 R) : InWnWP p 1 x ↔ InWP p (x.coeff 0) := by
  constructor
  · exact inWnWP_coeff_zero p le_rfl
  · rintro ⟨u, hu⟩
    refine ⟨wnTeich p 1 u, ?_⟩
    ext i; fin_cases i
    rw [coeff_zero_wp p le_rfl, coeff_wnTeich]
    exact hu

theorem wnEq_one_iff (x y : Wn p 1 R) : WnEq p 1 x y ↔ ASEq p (x.coeff 0) (y.coeff 0) := by
  unfold WnEq
  rw [inWnWP_one_iff]
  change InWP p ((x - y).coeff ⟨0, Nat.zero_lt_one⟩) ↔ _
  rw [coeff_zero_sub p le_rfl]; rfl

/-- `ZMod (p^n)`-linear combination of `m` truncated Witt vectors. -/
def wnLinComb {n m : ℕ} (W : Fin m → Wn p n R) (c : Fin m → ZMod (p ^ n)) : Wn p n R :=
  ∑ i : Fin m, wnZsmul p n (c i) (W i)

theorem wnLinComb_zero {n m : ℕ} (W : Fin m → Wn p n R) :
    wnLinComb p W 0 = 0 := by
  unfold wnLinComb; exact Finset.sum_eq_zero fun i _ => wnZsmul_zero p n (W i)

theorem wnLinComb_add {n m : ℕ} (W : Fin m → Wn p n R) (c d : Fin m → ZMod (p ^ n)) :
    wnLinComb p W (c + d) = wnLinComb p W c + wnLinComb p W d := by
  unfold wnLinComb
  simp only [Pi.add_apply, wnZsmul_add_scalar, Finset.sum_add_distrib]

theorem wnLinComb_smul {n m : ℕ} (W : Fin m → Wn p n R) (a : ZMod (p ^ n))
    (c : Fin m → ZMod (p ^ n)) :
    wnLinComb p W (a • c) = wnZsmul p n a (wnLinComb p W c) := by
  unfold wnLinComb
  have hpush : ∀ (s : Finset (Fin m)) (g : Fin m → Wn p n R),
      wnZsmul p n a (∑ i ∈ s, g i) = ∑ i ∈ s, wnZsmul p n a (g i) := by
    intro s g; unfold wnZsmul; exact Finset.smul_sum
  rw [hpush]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, wnZsmul_mul_scalar]

omit [CharP R p] [CharP S p] in
theorem wnLinComb_map {n m : ℕ} (φ : R →+* S) (W : Fin m → Wn p n R)
    (c : Fin m → ZMod (p ^ n)) :
    wnMap p n φ (wnLinComb p W c) = wnLinComb p (fun i => wnMap p n φ (W i)) c := by
  unfold wnLinComb
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => wnMap_zsmul p n φ (c i) (W i)

theorem wnLinComb_comp_sum {n m k : ℕ} (W : Fin m → Wn p n R)
    (v : Fin k → (Fin m → ZMod (p ^ n))) (c : Fin k → ZMod (p ^ n)) :
    wnLinComb p (fun j => wnLinComb p W (v j)) c =
      wnLinComb p W (∑ j : Fin k, c j • v j) := by
  have hind : ∀ (s : Finset (Fin k)),
      (∑ j ∈ s, wnZsmul p n (c j) (wnLinComb p W (v j))) =
        wnLinComb p W (∑ j ∈ s, c j • v j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [wnLinComb_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, wnLinComb_add, wnLinComb_smul]
  exact hind Finset.univ

theorem wnEq_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f g : ι → Wn p n R)
    (h : ∀ i ∈ s, WnEq p n (f i) (g i)) :
    WnEq p n (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wnEq_refl p (0 : Wn p n R)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact wnEq_add p (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem wnEq_linComb {n m : ℕ} {f g : Fin m → Wn p n R} (c : Fin m → ZMod (p ^ n))
    (h : ∀ i, WnEq p n (f i) (g i)) :
    WnEq p n (wnLinComb p f c) (wnLinComb p g c) :=
  wnEq_sum p Finset.univ _ _ fun i _ => wnEq_zsmul p (c i) (h i)

omit [CharP R p] in
theorem coeff_zero_wnZsmul {n : ℕ} (hn : 1 ≤ n) (c : ZMod (p ^ n)) (x : Wn p n R) :
    (wnZsmul p n c x).coeff ⟨0, hn⟩ = (c.val : R) * x.coeff ⟨0, hn⟩ := by
  unfold wnZsmul
  induction c.val with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, coeff_zero_add p hn, ih, Nat.cast_succ, add_mul, one_mul]

/-- Exact projection `ZMod (p ^ n) →+* ZMod p` for `n ≥ 1`. -/
abbrev modPn {n : ℕ} (hn : 1 ≤ n) : ZMod (p ^ n) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by omega : n ≠ 0)) (ZMod p)

/-- Canonical section `ZMod p → ZMod (p ^ n)` sending `c ↦ (c.val : ZMod (p ^ n))`. -/
def liftPn (n : ℕ) (c : ZMod p) : ZMod (p ^ n) := (c.val : ZMod (p ^ n))

theorem modPn_liftPn {n : ℕ} (hn : 1 ≤ n) (c : ZMod p) : modPn p hn (liftPn p n c) = c := by
  unfold liftPn modPn; rw [map_natCast, ZMod.natCast_zmod_val]

theorem coeff_zero_wnZsmul_zcast {n : ℕ} (hn : 1 ≤ n) (c : ZMod (p ^ n)) (x : Wn p n R) :
    (wnZsmul p n c x).coeff ⟨0, hn⟩ = zcast p (modPn p hn c) * x.coeff ⟨0, hn⟩ := by
  rw [coeff_zero_wnZsmul p hn]
  congr 1
  have : NeZero (p ^ n) := ⟨(pow_pos (Fact.out : p.Prime).pos n).ne'⟩
  have hmod : modPn p hn c = (c.val : ZMod p) := by
    have h := congrArg (modPn p hn) (ZMod.natCast_zmod_val c).symm
    simp only [modPn, map_natCast] at h; exact h
  rw [hmod, zcast_natCast]

theorem wnZsmul_VShift_top {n : ℕ} (hn : 1 ≤ n) (c : ZMod (p ^ n)) (a : R) :
    wnZsmul p n c (wnVShift p (Nat.sub_le n 1) (wnTeich p (n - (n - 1)) a)) =
      wnVShift p (Nat.sub_le n 1) (wnTeich p (n - (n - 1)) (zcast p (modPn p hn c) * a)) := by
  have h1 : n - (n - 1) = 1 := by omega
  unfold wnZsmul
  have hns : ∀ k : ℕ, k • wnVShift p (Nat.sub_le n 1) (wnTeich p (n - (n - 1)) a) =
      wnVShift p (Nat.sub_le n 1) (wnTeich p (n - (n - 1)) ((k : R) * a)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul, ih, ← map_add]
      congr 1
      ext j
      have hj0 : j.1 = 0 := by omega
      have hadd := coeff_zero_add p (show 1 ≤ n - (n - 1) by omega)
        (wnTeich p (n - (n - 1)) ((k : R) * a)) (wnTeich p (n - (n - 1)) a)
      have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hj_eq, hadd, coeff_wnTeich, coeff_wnTeich, coeff_wnTeich]
      simp only [↓reduceIte, Nat.cast_succ, add_mul, one_mul]
  rw [hns]
  congr 2
  have : NeZero (p ^ n) := ⟨(pow_pos (Fact.out : p.Prime).pos n).ne'⟩
  have hmod : modPn p hn c = (c.val : ZMod p) := by
    have h := congrArg (modPn p hn) (ZMod.natCast_zmod_val c).symm
    simp only [modPn, map_natCast] at h; exact h
  rw [hmod, zcast_natCast]

end CharPOps

/-! #### Exact Bridge Between `Wn p 2 R = TruncatedWittVector p 2 R` and `PerfectWittLengthTwo.W2 R` -/

section BridgeW2

variable {R : Type*} [CommRing R] [CharP R p]

/-- Exact formula for `wittAdd p 1` over `ℤ`:
`p * wittAdd p 1 = p * X(0,1) + p * X(1,1) - ∑_{k=1}^{p-1} C(p,k) * X(0,0)^k * X(1,0)^{p-k}`. -/
private lemma wittAdd_one_eval (x y : WittVector p R) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + wittS1 p (x.coeff 0) (y.coeff 0) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  let rhsZ : MvPolynomial (Fin 2 × ℕ) ℤ :=
    MvPolynomial.X (0, 1) + MvPolynomial.X (1, 1) -
      ∑ k ∈ Finset.Ico 1 p,
        MvPolynomial.C ((Nat.choose p k / p : ℕ) : ℤ) *
          MvPolynomial.X (0, 0) ^ k * MvPolynomial.X (1, 0) ^ (p - k)
  have hpoly : WittVector.wittAdd p 1 = rhsZ := by
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    have hrec := wittStructureRat_rec_aux p
      (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) 1
    have hmap : MvPolynomial.map (Int.castRingHom ℚ) (WittVector.wittAdd p 1) =
        wittStructureRat p (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1) 1 := by
      unfold WittVector.wittAdd
      rw [map_wittStructureInt]
      simp [map_add, MvPolynomial.map_X]
    have hC_ne : (MvPolynomial.C (p : ℚ) : MvPolynomial (Fin 2 × ℕ) ℚ) ≠ 0 := by
      intro h; exact hp_ne (MvPolynomial.C_injective (Fin 2 × ℕ) ℚ (h.trans MvPolynomial.C_0.symm))
    apply mul_right_cancel₀ hC_ne
    rw [hmap, show (MvPolynomial.C (p : ℚ) : MvPolynomial (Fin 2 × ℕ) ℚ) = MvPolynomial.C ((p : ℚ) ^ 1) by simp]
    rw [hrec]
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, pow_one, tsub_zero,
      MvPolynomial.C_1, one_mul, map_add, MvPolynomial.bind₁_X_right]
    have hw0 : wittStructureRat p (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1) 0 =
        MvPolynomial.X (0, 0) + MvPolynomial.X (1, 0) := by
      have := map_wittStructureInt p
        (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) 0
      have h0 : WittVector.wittAdd p 0 = MvPolynomial.X (0, 0) + MvPolynomial.X (1, 0) :=
        WittVector.wittAdd_zero p
      unfold WittVector.wittAdd at h0
      rw [h0] at this
      simpa [map_add, MvPolynomial.map_X] using this.symm
    rw [hw0]
    have hwp1 : wittPolynomial p ℚ 1 =
        MvPolynomial.X 0 ^ p + MvPolynomial.C (p : ℚ) * MvPolynomial.X 1 := by
      rw [wittPolynomial_eq_sum_C_mul_X_pow, Finset.sum_range_succ, Finset.sum_range_one]
      simp
    rw [hwp1]
    simp only [map_add, map_sub, map_sum, map_pow, map_mul, map_natCast, MvPolynomial.rename_X,
      MvPolynomial.map_X, rhsZ]
    have hsum_ico :
        ∑ k ∈ Finset.range (p - 1),
          MvPolynomial.X (0, 0) ^ (k + 1) * MvPolynomial.X (1, 0) ^ (p - (k + 1)) *
            ((p.choose (k + 1) : ℕ) : MvPolynomial (Fin 2 × ℕ) ℚ) =
        ∑ k ∈ Finset.Ico 1 p,
          MvPolynomial.C ((Nat.choose p k / p : ℕ) : ℚ) *
            MvPolynomial.X (0, 0) ^ k * MvPolynomial.X (1, 0) ^ (p - k) *
              MvPolynomial.C (p : ℚ) := by
      refine Finset.sum_bij (fun k _ => k + 1)
        (fun k hk => Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩)
        (fun _ _ _ _ h => by omega)
        (fun k hk => ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hk; omega), by
          rw [Finset.mem_Ico] at hk; omega⟩)
        (fun k hk => ?_)
      rw [Finset.mem_range] at hk
      have hp : p.Prime := Fact.out
      have hdvd : p ∣ p.choose (k + 1) := by
        have hnd_fact : ∀ m : ℕ, m < p → ¬ (p ∣ m.factorial) := by
          intro m
          induction m with
          | zero => intro _ hd; exact hp.not_dvd_one hd
          | succ r ih =>
            intro hlt hd
            rw [Nat.factorial_succ] at hd
            rcases hp.dvd_mul.mp hd with h1 | h2
            · exact absurd (Nat.le_of_dvd (Nat.succ_pos r) h1) (by omega)
            · exact ih (by omega) h2
        have hfact := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ p by omega)
        have hdvd_lhs : p ∣ p.choose (k + 1) * (k + 1).factorial * (p - (k + 1)).factorial := by
          rw [hfact]; exact Nat.dvd_factorial hp.pos le_rfl
        exact (hp.dvd_mul.mp ((hp.dvd_mul.mp hdvd_lhs).resolve_right
          (hnd_fact (p - (k + 1)) (by omega)))).resolve_right (hnd_fact (k + 1) (by omega))
      have hmul : (Nat.choose p (k + 1) / p : ℕ) * p = Nat.choose p (k + 1) :=
        Nat.div_mul_cancel hdvd
      have hCeq : (MvPolynomial.C ((Nat.choose p (k + 1) / p : ℕ) : ℚ) *
          MvPolynomial.C (p : ℚ) : MvPolynomial (Fin 2 × ℕ) ℚ) =
          ((p.choose (k + 1) : ℕ) : MvPolynomial (Fin 2 × ℕ) ℚ) := by
        rw [← map_mul, ← Nat.cast_mul, hmul]; simp
      calc MvPolynomial.X (0, 0) ^ (k + 1) * MvPolynomial.X (1, 0) ^ (p - (k + 1)) *
            ((p.choose (k + 1) : ℕ) : MvPolynomial (Fin 2 × ℕ) ℚ)
          = MvPolynomial.X (0, 0) ^ (k + 1) * MvPolynomial.X (1, 0) ^ (p - (k + 1)) *
            (MvPolynomial.C ((Nat.choose p (k + 1) / p : ℕ) : ℚ) * MvPolynomial.C (p : ℚ)) := by
              rw [hCeq]
        _ = MvPolynomial.C ((Nat.choose p (k + 1) / p : ℕ) : ℚ) *
            MvPolynomial.X (0, 0) ^ (k + 1) * MvPolynomial.X (1, 0) ^ (p - (k + 1)) *
            MvPolynomial.C (p : ℚ) := by ring
    have hsum_split : ∑ k ∈ Finset.range p,
        MvPolynomial.X (0, 0) ^ k * MvPolynomial.X (1, 0) ^ (p - k) * (p.choose k : MvPolynomial (Fin 2 × ℕ) ℚ) =
        MvPolynomial.X (1, 0) ^ p +
          ∑ k ∈ Finset.range (p - 1),
            MvPolynomial.X (0, 0) ^ (k + 1) * MvPolynomial.X (1, 0) ^ (p - (k + 1)) *
              (p.choose (k + 1) : MvPolynomial (Fin 2 × ℕ) ℚ) := by
      have hrange : Finset.range p = Finset.range ((p - 1) + 1) := by rw [Nat.sub_add_cancel hp_pos]
      rw [hrange, Finset.sum_range_succ']
      simp [Nat.choose_zero_right, add_comm]
    have hexp_pow : (MvPolynomial.X (0, 0) + MvPolynomial.X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℚ) ^ p =
        MvPolynomial.X (0, 0) ^ p + MvPolynomial.X (1, 0) ^ p +
          ∑ k ∈ Finset.Ico 1 p,
            MvPolynomial.C ((Nat.choose p k / p : ℕ) : ℚ) *
              MvPolynomial.X (0, 0) ^ k * MvPolynomial.X (1, 0) ^ (p - k) * MvPolynomial.C (p : ℚ) := by
      rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one, tsub_self,
        pow_zero, mul_one, hsum_split, hsum_ico]
      ring
    have hC_sum : (∑ k ∈ Finset.Ico 1 p,
        MvPolynomial.C ((Nat.choose p k / p : ℕ) : ℚ) *
          MvPolynomial.X (0, 0) ^ k * MvPolynomial.X (1, 0) ^ (p - k)) * MvPolynomial.C (p : ℚ) =
        ∑ k ∈ Finset.Ico 1 p,
          MvPolynomial.C ((Nat.choose p k / p : ℕ) : ℚ) *
            MvPolynomial.X (0, 0) ^ k * MvPolynomial.X (1, 0) ^ (p - k) * MvPolynomial.C (p : ℚ) :=
      Finset.sum_mul _ _ _
    have hcast_eq : (∑ k ∈ Finset.Ico 1 p,
        ((p.choose k / p : ℕ) : MvPolynomial (Fin 2 × ℕ) ℚ) *
          MvPolynomial.X (0, 0) ^ k * MvPolynomial.X (1, 0) ^ (p - k)) =
        ∑ k ∈ Finset.Ico 1 p,
          MvPolynomial.C ((Nat.choose p k / p : ℕ) : ℚ) *
            MvPolynomial.X (0, 0) ^ k * MvPolynomial.X (1, 0) ^ (p - k) := by
      refine Finset.sum_congr rfl fun k _ => by simp
    have hCp : ((p : ℕ) : MvPolynomial (Fin 2 × ℕ) ℚ) = MvPolynomial.C (p : ℚ) := by simp
    rw [hcast_eq, hexp_pow, sub_mul, hCp, Finset.sum_mul]
    ring
  rw [WittVector.add_coeff, hpoly]
  unfold WittVector.peval wittS1 wittCarryCoeff
  dsimp only [rhsZ]
  simp only [map_sub, map_add, map_sum, map_mul, map_pow, MvPolynomial.aeval_X,
    map_natCast, Function.uncurry,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [zcast_neg, zcast_natCast]; ring

/-- Canonical conversion `Wn p 2 R → W2 R` identifying Mathlib's `TruncatedWittVector p 2 R`
with `PerfectWittLengthTwo.W2 R`. -/
def toW2 (x : Wn p 2 R) : W2 R := (x.coeff 0, x.coeff 1)

omit [CharP R p] in
theorem toW2_zero : toW2 p (0 : Wn p 2 R) = (0, 0) := by
  ext <;> simp [toW2]

omit [CharP R p] in
theorem toW2_teich (a : R) : toW2 p (wnTeich p 2 a) = (a, 0) := by
  apply Prod.ext <;> simp [toW2]

theorem toW2_add (x y : Wn p 2 R) : toW2 p (x + y) = w2Add p (toW2 p x) (toW2 p y) := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p 2 R x
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p 2 R y
  rw [← map_add]
  apply Prod.ext
  · dsimp only [toW2, w2Add]
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact WittVector.add_coeff_zero x y
  · dsimp only [toW2, w2Add]
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate,
      WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact wittAdd_one_eval p x y

theorem toW2_neg (x : Wn p 2 R) : toW2 p (-x) = w2Neg p (toW2 p x) := by
  apply w2Add_left_cancel p (z := toW2 p x)
  rw [← toW2_add, add_neg_cancel, toW2_zero, w2Add_neg]

theorem toW2_sub (x y : Wn p 2 R) : toW2 p (x - y) = w2Sub p (toW2 p x) (toW2 p y) := by
  rw [sub_eq_add_neg, toW2_add, toW2_neg]; rfl

theorem toW2_frob (x : Wn p 2 R) : toW2 p (wnFrob p 2 x) = w2Frob p (toW2 p x) := by
  apply Prod.ext <;> simp [toW2, w2Frob]

theorem toW2_wp (x : Wn p 2 R) : toW2 p (wnWp p 2 x) = w2Wp p (toW2 p x) := by
  rw [wnWp_apply, toW2_sub, toW2_frob]; rfl

theorem toW2_nsmul (k : ℕ) (x : Wn p 2 R) : toW2 p (k • x) = w2Nsmul p k (toW2 p x) := by
  induction k with
  | zero => simp [toW2_zero, w2Nsmul]
  | succ k ih => rw [succ_nsmul, toW2_add, ih, w2Nsmul]

theorem toW2_zsmul (c : ZMod (p ^ 2)) (x : Wn p 2 R) :
    toW2 p (wnZsmul p 2 c x) = w2Zsmul p c (toW2 p x) :=
  toW2_nsmul p c.val x

end BridgeW2

/-! #### Open-Ball Triviality `𝔪_L^n ⊆ ℘_n(W_n(L))` via Valuation-Subring Functoriality -/

section OpenBallTriviality

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable [CharP L p]

omit [CharP L p] in
/-- Closure of the open maximal ideal `𝔪_L^n = {x ∈ W_n(L) | ∀ i, v(x_i) < 1}` under Witt
subtraction, proved conceptually via `ker (wnMap (v.valuationSubring →+* residueField))`! -/
theorem val_sub_lt_one_of_all_lt_one {n : ℕ} {x y : Wn p n L}
    (hx : ∀ i : Fin n, v (x.coeff i) < 1) (hy : ∀ i : Fin n, v (y.coeff i) < 1) :
    ∀ i : Fin n, v ((x - y).coeff i) < 1 := by
  let A := v.valuationSubring
  let ι : A →+* L := A.subtype
  let q : A →+* A ⧸ IsLocalRing.maximalIdeal A := Ideal.Quotient.mk (IsLocalRing.maximalIdeal A)
  have hxA (i : Fin n) : x.coeff i ∈ A := le_of_lt (hx i)
  have hyA (i : Fin n) : y.coeff i ∈ A := le_of_lt (hy i)
  let xA : Wn p n A := TruncatedWittVector.mk p fun i => ⟨x.coeff i, hxA i⟩
  let yA : Wn p n A := TruncatedWittVector.mk p fun i => ⟨y.coeff i, hyA i⟩
  have hx_eq : wnMap p n ι xA = x := by ext i; simp [xA, ι]
  have hy_eq : wnMap p n ι yA = y := by ext i; simp [yA, ι]
  have hqx : wnMap p n q xA = 0 := by
    ext i
    rw [coeff_wnMap, TruncatedWittVector.coeff_zero]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr ((Valuation.mem_maximalIdeal_iff (v := v)).mpr (hx i))
  have hqy : wnMap p n q yA = 0 := by
    ext i
    rw [coeff_wnMap, TruncatedWittVector.coeff_zero]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr ((Valuation.mem_maximalIdeal_iff (v := v)).mpr (hy i))
  have hqsub : wnMap p n q (xA - yA) = 0 := by rw [map_sub, hqx, hqy, sub_self]
  intro i
  have hi_eq : (x - y).coeff i = A.subtype ((xA - yA).coeff i) := by
    rw [← hx_eq, ← hy_eq, ← map_sub, coeff_wnMap]
  rw [hi_eq]
  have hmem : (xA - yA).coeff i ∈ IsLocalRing.maximalIdeal A := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have h := congrArg (fun z => z.coeff i) hqsub
    simpa only [coeff_wnMap, TruncatedWittVector.coeff_zero] using h
  exact (Valuation.mem_maximalIdeal_iff (v := v)).mp hmem

/-- **Open-Ball Triviality for ALL Witt Lengths `n` (`inWnWP_of_val_lt_one`):**
If `𝔪_L ⊆ ℘_1(L)` and every coordinate of `x : W_n(L)` satisfies `v (x_i) < 1`, then
`x ∈ ℘_n(W_n(L))`! -/
theorem inWnWP_of_val_lt_one
    (hHensel : ∀ u : L, v u < 1 → InWP p u) :
    ∀ (n : ℕ) (x : Wn p n L), (∀ i : Fin n, v (x.coeff i) < 1) → InWnWP p n x := by
  intro n
  induction n with
  | zero =>
    intro x _
    have hx0 : x = 0 := by ext i; exact i.elim0
    rw [hx0]; exact inWnWP_zero p 0
  | succ n ih =>
    intro x hx
    obtain ⟨u, hu_wp, hu_lt⟩ := exists_wp_val_lt_one p v hHensel (hx 0)
    let uT : Wn p (n + 1) L := wnTeich p (n + 1) u
    have huT_lt : ∀ i : Fin (n + 1), v (uT.coeff i) < 1 := by
      intro i; rw [coeff_wnTeich]; split_ifs
      · exact hu_lt
      · rw [map_zero]; exact zero_lt_one
    have hFuT_lt : ∀ i : Fin (n + 1), v ((wnFrob p (n + 1) uT).coeff i) < 1 := by
      intro i; rw [coeff_wnFrob, map_pow]
      exact pow_lt_one₀ zero_le (huT_lt i) (Fact.out : p.Prime).ne_zero
    have hwp_lt : ∀ i : Fin (n + 1), v ((wnWp p (n + 1) uT).coeff i) < 1 := by
      rw [wnWp_apply]; exact val_sub_lt_one_of_all_lt_one p v hFuT_lt huT_lt
    let y : Wn p (n + 1) L := x - wnWp p (n + 1) uT
    have hy_lt : ∀ i : Fin (n + 1), v (y.coeff i) < 1 :=
      val_sub_lt_one_of_all_lt_one p v hx hwp_lt
    have hy0 : y.coeff 0 = 0 := by
      change (x - wnWp p (n + 1) uT).coeff ⟨0, Nat.succ_pos n⟩ = 0
      rw [coeff_zero_sub p (Nat.succ_pos n), coeff_zero_wp p (Nat.succ_pos n)]
      dsimp only [uT]; rw [coeff_wnTeich]; simp only [↓reduceIte]
      exact sub_eq_zero.mpr hu_wp.symm
    have hy_eq : y = wnVShift p (Nat.succ_pos n) (wnTail p (Nat.succ_pos n) y) :=
      wn_eq_VShift_tail_of_zero p (Nat.succ_pos n) fun i hi => by
        have hi0 : i = 0 := Fin.ext (show i.1 = 0 by omega)
        subst hi0; exact hy0
    have htail_lt : ∀ j : Fin (n + 1 - 1), v ((wnTail p (Nat.succ_pos n) y).coeff j) < 1 :=
      fun j => hy_lt ⟨j.1 + 1, by omega⟩
    have htail_in : InWnWP p (n + 1 - 1) (wnTail p (Nat.succ_pos n) y) :=
      ih (wnTail p (Nat.succ_pos n) y) htail_lt
    have hy_in : InWnWP p (n + 1) y := by
      rw [hy_eq]; exact (inWnWP_VShift_iff p (Nat.succ_pos n) _).mpr htail_in
    have hx_eq : x = y + wnWp p (n + 1) uT := by dsimp only [y]; abel
    rw [hx_eq]
    exact inWnWP_add p hy_in ⟨uT, rfl⟩

/-- If the first `k` coordinates of `x : W_n(L)` have valuation `< 1`, then
`x ≡_{℘_n} V^k (wnTail k x)`! -/
theorem wnEq_VShift_tail_of_init_lt_one
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    {n k : ℕ} (hk : k ≤ n) {x : Wn p n L}
    (hx : ∀ i : Fin n, i.1 < k → v (x.coeff i) < 1) :
    WnEq p n x (wnVShift p hk (wnTail p hk x)) := by
  have hsp := wn_init_add_VShift p hk x
  have hdiff : x - wnVShift p hk (wnTail p hk x) = wnInit p hk x :=
    sub_eq_of_eq_add hsp.symm
  unfold WnEq; rw [hdiff]
  apply inWnWP_of_val_lt_one p v hHensel
  intro i; rw [coeff_wnInit]
  split_ifs with hi
  · exact hx i hi
  · rw [map_zero]; exact zero_lt_one

end OpenBallTriviality

end WittAllLengthCore

/-! ### Section 2: Smith Normal Form Splitting over `ZMod (p^n)` (`zmod_ppow_submodule_split`) -/

section ZModPPowSNF

variable (p : ℕ) [Fact p.Prime]

/-- Exact divisibility characterization by `p^k` in `ZMod (p^n)` (`k ≤ n`). -/
lemma zmod_ppow_dvd_iff {n k : ℕ} (hk : k ≤ n) (c : ZMod (p ^ n)) :
    ((p : ZMod (p ^ n)) ^ k) ∣ c ↔ p ^ k ∣ c.val := by
  have : NeZero (p ^ n) := ⟨(pow_pos (Fact.out : p.Prime).pos n).ne'⟩
  constructor
  · rintro ⟨d, hd⟩
    have hnat : ((p ^ k * d.val : ℕ) : ZMod (p ^ n)) = (c.val : ZMod (p ^ n)) := by
      rw [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hd]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hnat
    have hpk_pn : p ^ k ∣ p ^ n := pow_dvd_pow p hk
    have h2 : (p ^ k * d.val) % p ^ k = c.val % p ^ k := by
      have hm1 := Nat.mod_mod_of_dvd (p ^ k * d.val) hpk_pn
      have hm2 := Nat.mod_mod_of_dvd c.val hpk_pn
      rw [← hm1, ← hm2, hmod]
    rw [Nat.mul_mod_right] at h2
    exact Nat.dvd_of_mod_eq_zero h2.symm
  · rintro ⟨q, hq⟩
    refine ⟨(q : ZMod (p ^ n)), ?_⟩
    rw [← Nat.cast_pow, ← Nat.cast_mul, ← hq, ZMod.natCast_zmod_val]

/-- Every nonzero element `c : ZMod (p^n)` factors uniquely as `p^t * d` with `t < n` and
`modPn c_d ≠ 0`. -/
lemma zmod_ppow_factor {n : ℕ} (hn : 1 ≤ n) {c : ZMod (p ^ n)} (hc : c ≠ 0) :
    ∃ (t : ℕ) (d : ZMod (p ^ n)), t < n ∧ modPn p hn d ≠ 0 ∧
      c = (p : ZMod (p ^ n)) ^ t * d := by
  have : NeZero (p ^ n) := ⟨(pow_pos (Fact.out : p.Prime).pos n).ne'⟩
  have hc_pos : 0 < c.val := by
    by_contra h0
    have hval0 : c.val = 0 := by omega
    apply hc; rw [← ZMod.natCast_zmod_val c, hval0, Nat.cast_zero]
  obtain ⟨hspec, hnd⟩ := splitP_spec p c.val
  let t := (splitP p c.val).1
  let k := (splitP p c.val).2
  have ht_lt : t < n := by
    by_contra hge
    have hle : n ≤ t := Nat.le_of_not_lt hge
    have hdvd : p ^ n ∣ c.val := dvd_trans (pow_dvd_pow p hle) (hspec ▸ dvd_mul_right _ _)
    have hlt : c.val < p ^ n := c.val_lt
    have h0 : c.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega
  refine ⟨t, (k : ZMod (p ^ n)), ht_lt, ?_, ?_⟩
  · intro h0
    have hk0 : (k : ZMod p) = 0 := by simpa [modPn] using h0
    exact hnd (by omega) ((ZMod.natCast_eq_zero_iff k p).mp hk0)
  · rw [← Nat.cast_pow, ← Nat.cast_mul, ← hspec, ZMod.natCast_zmod_val]

/-- **Flag Basis Lemma over `𝔽_p^m`:**
Given a monotone chain `U : ℕ → Submodule (ZMod p) (Fin m → ZMod p)` with `U n = ⊤`,
there exists a basis `(u : Fin m → (Fin m → ZMod p))` of `𝔽_p^m` and levels `a : Fin m → ℕ`
(`∀ i, a i ≤ n`) such that:
1. `∀ i, u i ∈ U (a i)`,
2. `u` spans `𝔽_p^m`, AND
3. For every `t ≤ n`, any combination `∑ c_i • u_i ∈ U t` has `c_i = 0` whenever `t < a i`! -/
theorem fp_flag_basis_split :
    ∀ (n m : ℕ) (U : ℕ → Submodule (ZMod p) (Fin m → ZMod p)),
      (∀ k, k < n → U k ≤ U (k + 1)) →
      U n = ⊤ →
      ∃ (u : Fin m → (Fin m → ZMod p)) (a : Fin m → ℕ),
        (∀ i : Fin m, a i ≤ n) ∧
        (∀ i : Fin m, u i ∈ U (a i)) ∧
        (∀ x : Fin m → ZMod p, ∃ c : Fin m → ZMod p, x = ∑ i : Fin m, c i • u i) ∧
        (∀ (t : ℕ), t ≤ n → ∀ (c : Fin m → ZMod p),
          (∑ i : Fin m, c i • u i) ∈ U t → ∀ i : Fin m, t < a i → c i = 0) := by
  intro n
  induction n with
  | zero =>
    intro m U _ htop
    refine ⟨fun i j => if j = i then 1 else 0, fun _ => 0,
      fun _ => le_rfl, fun _ => by rw [htop]; trivial, ?_, fun t ht c _ i hi => by
        dsimp only at hi; omega⟩
    intro x
    refine ⟨x, ?_⟩
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Ne.symm hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  | succ n ih =>
    intro m U hmono htop
    classical
    have hU_le : ∀ {s t : ℕ}, s ≤ t → t ≤ n + 1 → U s ≤ U t := by
      intro s t hst ht
      induction hst with
      | refl => exact le_rfl
      | @step k hsk ihk => exact (ihk (by omega)).trans (hmono k (by omega))
    obtain ⟨d₁, d₂, b₁, b₂, hdim, hb₁_mem, _, hb₂_out, hspan_n, _⟩ :=
      submodule_finBasis_split p (U n)
    let U' : ℕ → Submodule (ZMod p) (Fin d₁ → ZMod p) := fun k =>
      { carrier := { c | (∑ r : Fin d₁, c r • b₁ r) ∈ U k }
        zero_mem' := by simp [(U k).zero_mem]
        add_mem' := by
          intro c₁ c₂ hc₁ hc₂
          change (∑ r : Fin d₁, (c₁ + c₂) r • b₁ r) ∈ U k
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
          exact (U k).add_mem hc₁ hc₂
        smul_mem' := by
          intro t c hc
          change (∑ r : Fin d₁, (t • c) r • b₁ r) ∈ U k
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
          exact (U k).smul_mem t hc }
    have hU'_mono : ∀ k, k < n → U' k ≤ U' (k + 1) :=
      fun k hk c hc => hmono k (Nat.lt_succ_of_lt hk) hc
    have hU'_top : U' n = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro c; exact (U n).sum_mem fun r _ => (U n).smul_mem _ (hb₁_mem r)
    obtain ⟨u', a', ha'_le, hu'_mem, hu'_span, hu'_ind⟩ := ih d₁ U' hU'_mono hU'_top
    -- Lift `u' : Fin d₁ → (Fin d₁ → ZMod p)` into `Fin m → ZMod p` via `b₁`, and combine with `b₂`!
    let eFin : Fin m ≃ Fin (d₁ + d₂) := finCongr hdim.symm
    let uRaw : Fin (d₁ + d₂) → (Fin m → ZMod p) :=
      Fin.append (fun i => ∑ r : Fin d₁, u' i r • b₁ r) b₂
    let aRaw : Fin (d₁ + d₂) → ℕ :=
      Fin.append a' (fun _ => n + 1)
    let u : Fin m → (Fin m → ZMod p) := fun i => uRaw (eFin i)
    let a : Fin m → ℕ := fun i => aRaw (eFin i)
    have hsum_push (c : Fin d₁ → ZMod p) :
        (∑ i : Fin d₁, c i • ∑ r : Fin d₁, u' i r • b₁ r) =
          ∑ r : Fin d₁, (∑ i : Fin d₁, c i • u' i) r • b₁ r := by
      simp_rw [Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]
    refine ⟨u, a, ?_, ?_, ?_, ?_⟩
    · intro i
      dsimp only [a, aRaw]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) (eFin i)
      · simp only [Fin.append_left]; exact Nat.le_succ_of_le (ha'_le j)
      · simp only [Fin.append_right]; exact le_rfl
    · intro i
      dsimp only [u, a, uRaw, aRaw]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) (eFin i)
      · simp only [Fin.append_left]; exact hu'_mem j
      · simp only [Fin.append_right]; rw [htop]; trivial
    · intro x
      obtain ⟨c₁, c₂, hx⟩ := hspan_n x
      obtain ⟨α, hα⟩ := hu'_span c₁
      let cRaw : Fin (d₁ + d₂) → ZMod p := Fin.append α c₂
      refine ⟨fun i => cRaw (eFin i), ?_⟩
      have hre : (∑ i : Fin m, cRaw (eFin i) • uRaw (eFin i)) =
          ∑ k : Fin (d₁ + d₂), cRaw k • uRaw k :=
        Fintype.sum_equiv eFin _ _ fun _ => rfl
      rw [hre, Fin.sum_univ_add]
      simp only [cRaw, uRaw, Fin.append_left, Fin.append_right]
      rw [hsum_push, ← hα]; exact hx
    · intro t ht c hmem i hti
      let cRaw : Fin (d₁ + d₂) → ZMod p := fun k => c (eFin.symm k)
      have hre : (∑ j : Fin m, c j • u j) = ∑ k : Fin (d₁ + d₂), cRaw k • uRaw k :=
        Fintype.sum_equiv eFin _ _ fun j => by simp [cRaw, u]
      rw [hre, Fin.sum_univ_add] at hmem
      let c₁ : Fin d₁ → ZMod p := fun j => cRaw (Fin.castAdd d₂ j)
      let c₂ : Fin d₂ → ZMod p := fun j => cRaw (Fin.natAdd d₁ j)
      have hsplit : (∑ k : Fin d₁, c₁ k • ∑ r : Fin d₁, u' k r • b₁ r) +
          (∑ k : Fin d₂, c₂ k • b₂ k) ∈ U t := by
        simpa only [uRaw, Fin.append_left, Fin.append_right, c₁, c₂] using hmem
      have h1_in_Un : (∑ k : Fin d₁, c₁ k • ∑ r : Fin d₁, u' k r • b₁ r) ∈ U n := by
        rw [hsum_push]
        exact (U n).sum_mem fun r _ => (U n).smul_mem _ (hb₁_mem r)
      have ht_le_n : t ≤ n := by
        have ha_le : a i ≤ n + 1 := by
          dsimp only [a, aRaw]
          refine Fin.addCases (fun j => by simp only [Fin.append_left]; exact Nat.le_succ_of_le (ha'_le j))
            (fun j => by simp only [Fin.append_right]; exact le_rfl) (eFin i)
        omega
      have hboth_Un : (∑ k : Fin d₁, c₁ k • ∑ r : Fin d₁, u' k r • b₁ r) +
          (∑ k : Fin d₂, c₂ k • b₂ k) ∈ U n :=
        hU_le ht_le_n (Nat.le_succ n) hsplit
      have h2_in_Un : (∑ k : Fin d₂, c₂ k • b₂ k) ∈ U n := by
        have := (U n).sub_mem hboth_Un h1_in_Un
        simpa using this
      have hc₂0 : c₂ = 0 := by by_contra hne; exact hb₂_out c₂ hne h2_in_Un
      have hc₁_in : (∑ k : Fin d₁, c₁ k • u' k) ∈ U' t := by
        change (∑ r : Fin d₁, (∑ k : Fin d₁, c₁ k • u' k) r • b₁ r) ∈ U t
        rw [← hsum_push]
        rw [hc₂0] at hsplit
        simpa only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] using hsplit
      have hi_eq : c i = cRaw (eFin i) := by simp [cRaw]
      rw [hi_eq]
      dsimp only [a, aRaw] at hti
      revert hti
      refine Fin.addCases (fun j => ?_) (fun j => ?_) (eFin i)
      · intro hlt
        simp only [Fin.append_left] at hlt
        exact hu'_ind t ht_le_n c₁ hc₁_in j hlt
      · intro _
        exact congrFun hc₂0 j

/-- **Smith Normal Form Splitting over `ZMod (p^n)` (`zmod_ppow_submodule_split`):**
For EVERY `n ≥ 1`, EVERY `m : ℕ`, and EVERY submodule `V ≤ (Fin m → ZMod (p^n))`, there exists
a `ZMod (p^n)`-basis `(e : Fin m → (Fin m → ZMod (p^n)))` and exponents `a : Fin m → ℕ`
(`∀ i, a i ≤ n`) such that:
1. `∀ i, ((p : ZMod (p^n)) ^ (a i)) • e i ∈ V`,
2. Every `x : Fin m → ZMod (p^n)` decomposes as `x = ∑ i, c i • e i`, AND
3. `(∑ i, c i • e i) ∈ V ↔ ∀ i, ((p : ZMod (p^n)) ^ (a i)) ∣ c i`! -/
theorem zmod_ppow_submodule_split {n m : ℕ} (hn : 1 ≤ n)
    (V : Submodule (ZMod (p ^ n)) (Fin m → ZMod (p ^ n))) :
    ∃ (e : Fin m → (Fin m → ZMod (p ^ n))) (a : Fin m → ℕ),
      (∀ i : Fin m, a i ≤ n) ∧
      (∀ i : Fin m, ((p : ZMod (p ^ n)) ^ (a i)) • e i ∈ V) ∧
      (∀ x : Fin m → ZMod (p ^ n), ∃ c : Fin m → ZMod (p ^ n), x = ∑ i : Fin m, c i • e i) ∧
      (∀ c : Fin m → ZMod (p ^ n),
        (∑ i : Fin m, c i • e i) ∈ V ↔ ∀ i : Fin m, ((p : ZMod (p ^ n)) ^ (a i)) ∣ c i) := by
  classical
  have : NeZero (p ^ n) := ⟨(pow_pos (Fact.out : p.Prime).pos n).ne'⟩
  let π : (Fin m → ZMod (p ^ n)) → (Fin m → ZMod p) := fun x j => modPn p hn (x j)
  have hπ_add (x y : Fin m → ZMod (p ^ n)) : π (x + y) = π x + π y := by
    ext j; exact map_add (modPn p hn) (x j) (y j)
  have hπ_smul (c : ZMod (p ^ n)) (x : Fin m → ZMod (p ^ n)) : π (c • x) = modPn p hn c • π x := by
    ext j; exact map_mul (modPn p hn) c (x j)
  have hπ_sum (f : Fin m → (Fin m → ZMod (p ^ n))) : π (∑ i : Fin m, f i) = ∑ i : Fin m, π (f i) := by
    ext j; dsimp only [π]; rw [Finset.sum_apply, Finset.sum_apply, map_sum]
  -- Define monotone chain `U k = { u ∈ 𝔽_p^m | ∃ v ∈ (ZMod (p^n))^m, π v = u ∧ p^k • v ∈ V }`!
  let U : ℕ → Submodule (ZMod p) (Fin m → ZMod p) := fun k =>
    { carrier := { u | ∃ v : Fin m → ZMod (p ^ n), π v = u ∧ ((p : ZMod (p ^ n)) ^ k) • v ∈ V }
      zero_mem' := ⟨0, by ext j; exact map_zero (modPn p hn), by rw [smul_zero]; exact V.zero_mem⟩
      add_mem' := by
        rintro _ _ ⟨v₁, rfl, hv₁⟩ ⟨v₂, rfl, hv₂⟩
        exact ⟨v₁ + v₂, hπ_add v₁ v₂, by rw [smul_add]; exact V.add_mem hv₁ hv₂⟩
      smul_mem' := by
        rintro c _ ⟨v, rfl, hv⟩
        refine ⟨liftPn p n c • v, ?_, ?_⟩
        · rw [hπ_smul, modPn_liftPn]
        · rw [smul_comm]; exact V.smul_mem _ hv }
  have hU_mono : ∀ k, k < n → U k ≤ U (k + 1) := by
    rintro k _ u ⟨v, rfl, hv⟩
    refine ⟨v, rfl, ?_⟩
    rw [pow_succ', mul_smul]
    exact V.smul_mem _ hv
  have hU_top : U n = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro u
    refine ⟨fun j => liftPn p n (u j), ?_, ?_⟩
    · ext j; exact modPn_liftPn p hn (u j)
    · have hpn : (p : ZMod (p ^ n)) ^ n = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
      rw [hpn, zero_smul]; exact V.zero_mem
  obtain ⟨u, a, ha_le, hu_mem, hu_span, hu_ind⟩ := fp_flag_basis_split p n m U hU_mono hU_top
  choose e he_π he_V using hu_mem
  -- Spanning of `e` in `(Fin m → ZMod (p^n))` by `p`-adic lifting (induction on `s ≤ n`)!
  have hspan_lift : ∀ s : ℕ, ∀ x : Fin m → ZMod (p ^ n),
      ∃ c : Fin m → ZMod (p ^ n), ∀ j : Fin m, ((p : ZMod (p ^ n)) ^ s) ∣ (x - ∑ i, c i • e i) j := by
    intro s
    induction s with
    | zero =>
      intro x; exact ⟨0, fun j => by simp⟩
    | succ s ih =>
      intro x
      obtain ⟨c₀, hc₀⟩ := ih x
      let r := x - ∑ i : Fin m, c₀ i • e i
      choose q hq using hc₀
      obtain ⟨α, hα⟩ := hu_span (π q)
      refine ⟨fun i => c₀ i + (p : ZMod (p ^ n)) ^ s * liftPn p n (α i), fun j => ?_⟩
      have hdiff : x - ∑ i : Fin m, (c₀ i + (p : ZMod (p ^ n)) ^ s * liftPn p n (α i)) • e i =
          r - (p : ZMod (p ^ n)) ^ s • ∑ i : Fin m, liftPn p n (α i) • e i := by
        dsimp only [r]
        simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
        abel
      rw [hdiff]
      have hj_mod : modPn p hn (q j - (∑ i : Fin m, liftPn p n (α i) • e i) j) = 0 := by
        rw [map_sub]
        have h1 : modPn p hn ((∑ i : Fin m, liftPn p n (α i) • e i) j) = π q j := by
          have hπ_sum_eq : π (∑ i : Fin m, liftPn p n (α i) • e i) = π q := by
            rw [hπ_sum, hα]
            refine Finset.sum_congr rfl fun i _ => by rw [hπ_smul, modPn_liftPn, he_π]
          exact congrFun hπ_sum_eq j
        rw [h1]; exact sub_self _
      have hdvd_p : (p : ZMod (p ^ n)) ∣ q j - (∑ i : Fin m, liftPn p n (α i) • e i) j := by
        rw [show (p : ZMod (p ^ n)) = (p : ZMod (p ^ n)) ^ 1 by simp, zmod_ppow_dvd_iff p hn]
        have hval := congrArg (modPn p hn)
          (ZMod.natCast_zmod_val (q j - (∑ i : Fin m, liftPn p n (α i) • e i) j))
        rw [hj_mod, map_natCast] at hval
        simpa using (ZMod.natCast_eq_zero_iff _ p).mp hval
      rcases hdvd_p with ⟨w, hw⟩
      refine ⟨w, ?_⟩
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      change (x - ∑ i : Fin m, c₀ i • e i) j - _ = _
      rw [hq j, ← mul_sub, hw, pow_succ, mul_assoc]
  have hspan_full : ∀ x : Fin m → ZMod (p ^ n), ∃ c : Fin m → ZMod (p ^ n), x = ∑ i, c i • e i := by
    intro x
    obtain ⟨c, hc⟩ := hspan_lift n x
    refine ⟨c, ?_⟩
    ext j
    rcases hc j with ⟨w, hw⟩
    have hpn : (p : ZMod (p ^ n)) ^ n = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [hpn, zero_mul] at hw
    exact sub_eq_zero.mp hw
  refine ⟨e, a, ha_le, he_V, hspan_full, ?_⟩
  intro c
  constructor
  · intro hmem
    by_contra hnot
    push Not at hnot
    let S : Finset (Fin m) := Finset.univ.filter fun i => ¬ ((p : ZMod (p ^ n)) ^ (a i) ∣ c i)
    have hS_ne : S.Nonempty := by
      rcases hnot with ⟨i₀, hi₀⟩
      exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
    have hS_cne : ∀ i ∈ S, c i ≠ 0 := by
      intro i hi h0
      exact (Finset.mem_filter.mp hi).2 (h0 ▸ dvd_zero _)
    have hex_fac : ∀ i : Fin m, ∃ (t : ℕ) (d : ZMod (p ^ n)),
        t < n ∧ modPn p hn d ≠ 0 ∧ (i ∈ S → c i = (p : ZMod (p ^ n)) ^ t * d) := by
      intro i
      by_cases h : i ∈ S
      · obtain ⟨t, d, ht, hd, hceq⟩ := zmod_ppow_factor p hn (hS_cne i h)
        exact ⟨t, d, ht, hd, fun _ => hceq⟩
      · exact ⟨0, 1, hn, by rw [map_one]; exact one_ne_zero, fun hi => absurd hi h⟩
    choose tf df htf_lt hdf_mod hcf_eq using hex_fac
    have htf_lt_a : ∀ i ∈ S, tf i < a i := by
      intro i hi
      by_contra hge
      have hale : a i ≤ tf i := Nat.le_of_not_lt hge
      apply (Finset.mem_filter.mp hi).2
      rw [hcf_eq i hi]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ hale) _
    obtain ⟨i₀, hi₀_S, hi₀_min⟩ := Finset.exists_min_image S tf hS_ne
    let t := tf i₀
    have ht_lt : t < n := lt_of_lt_of_le (htf_lt_a i₀ hi₀_S) (ha_le i₀)
    have hS_in_V : (∑ i ∈ S, c i • e i) ∈ V := by
      have hcompl : (∑ i ∈ Finset.univ.filter (fun i => i ∉ S), c i • e i) ∈ V := by
        apply V.sum_mem; intro i hi
        have hnotS : i ∉ S := (Finset.mem_filter.mp hi).2
        have hdvd : ((p : ZMod (p ^ n)) ^ (a i)) ∣ c i := by
          by_contra hnd; exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnd⟩)
        rcases hdvd with ⟨q, hq⟩
        rw [hq, mul_comm, mul_smul]
        exact V.smul_mem q (he_V i)
      have hsplit : (∑ i : Fin m, c i • e i) =
          (∑ i ∈ S, c i • e i) + ∑ i ∈ Finset.univ.filter (fun i => i ∉ S), c i • e i := by
        have := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
          (p := fun i => i ∈ S) (f := fun i => c i • e i)).symm
        simpa only [Finset.filter_mem_eq_inter, Finset.univ_inter] using this
      rw [hsplit] at hmem
      have hsub := V.sub_mem hmem hcompl
      simpa using hsub
    let d' : Fin m → ZMod (p ^ n) := fun i =>
      if i ∈ S then (p : ZMod (p ^ n)) ^ (tf i - t) * df i else 0
    have hpt_w : ((p : ZMod (p ^ n)) ^ t) • (∑ i : Fin m, d' i • e i) = ∑ i ∈ S, c i • e i := by
      rw [Finset.smul_sum]
      have hrew : (∑ i : Fin m, (p : ZMod (p ^ n)) ^ t • d' i • e i) =
          ∑ i ∈ Finset.univ.filter (fun i => i ∈ S), (p : ZMod (p ^ n)) ^ t • d' i • e i := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [d']
        split_ifs <;> simp
      rw [hrew, show Finset.univ.filter (fun i => i ∈ S) = S by ext i; simp]
      refine Finset.sum_congr rfl fun i hi => ?_
      dsimp only [d']
      rw [ite_eq_left hi, ← mul_smul, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (hi₀_min i hi),
        ← hcf_eq i hi]
    have hπw_in_Ut : π (∑ i : Fin m, d' i • e i) ∈ U t :=
      ⟨∑ i : Fin m, d' i • e i, rfl, hpt_w.symm ▸ hS_in_V⟩
    have hπw_eq : π (∑ i : Fin m, d' i • e i) = ∑ i : Fin m, modPn p hn (d' i) • u i := by
      rw [hπ_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [hπ_smul, he_π]
    rw [hπw_eq] at hπw_in_Ut
    have h0 := hu_ind t ht_lt.le (fun i => modPn p hn (d' i)) hπw_in_Ut i₀ (htf_lt_a i₀ hi₀_S)
    dsimp only [d'] at h0
    rw [ite_eq_left hi₀_S, Nat.sub_self, pow_zero, one_mul] at h0
    exact hdf_mod i₀ h0
  · intro hdvd
    apply V.sum_mem; intro i _
    rcases hdvd i with ⟨q, hq⟩
    rw [hq, mul_comm, mul_smul]
    exact V.smul_mem q (he_V i)

end ZModPPowSNF

/-! ### Section 3: Canonical Polynomial `W_n`-Reduction & `W_n`-Collapsed Submodule `V^(n)(x₀, r)` -/

section WnPolyCollapse

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]

/-- Evaluate a polynomial Witt vector `W : Wn p n (Polynomial L)` at `x : L`. -/
def wnEval {n : ℕ} (W : Wn p n (Polynomial L)) (x : L) : Wn p n L :=
  wnMap p n (Polynomial.evalRingHom x) W

/-- Constant polynomial Witt vector `C(y)` for `y : Wn p n L`. -/
def wnConst {n : ℕ} (y : Wn p n L) : Wn p n (Polynomial L) :=
  wnMap p n Polynomial.C y

/-- Shift a polynomial Witt vector `W(X)` by `x₀ : L`, producing `W(x₀ + X)`. -/
def wnShift {n : ℕ} (W : Wn p n (Polynomial L)) (x₀ : L) : Wn p n (Polynomial L) :=
  wnMap p n (Polynomial.compRingHom (Polynomial.X + Polynomial.C x₀)) W

omit [CharP L p] [PerfectRing L p] in
@[simp]
theorem coeff_wnEval {n : ℕ} (W : Wn p n (Polynomial L)) (x : L) (i : Fin n) :
    (wnEval p W x).coeff i = (W.coeff i).eval x :=
  coeff_wnMap p n (Polynomial.evalRingHom x) W i

omit [CharP L p] [PerfectRing L p] in
@[simp]
theorem coeff_wnConst {n : ℕ} (y : Wn p n L) (i : Fin n) :
    (wnConst p y).coeff i = Polynomial.C (y.coeff i) :=
  coeff_wnMap p n Polynomial.C y i

omit [CharP L p] [PerfectRing L p] in
@[simp]
theorem coeff_wnShift {n : ℕ} (W : Wn p n (Polynomial L)) (x₀ : L) (i : Fin n) :
    (wnShift p W x₀).coeff i = shiftPoly (W.coeff i) x₀ := by
  unfold wnShift shiftPoly
  rw [coeff_wnMap]
  change (W.coeff i).comp (Polynomial.X + Polynomial.C x₀) = (W.coeff i).comp (Polynomial.C x₀ + Polynomial.X)
  rw [add_comm]

omit [CharP L p] [PerfectRing L p] in
@[simp]
theorem wnEval_const {n : ℕ} (y : Wn p n L) (x : L) :
    wnEval p (wnConst p y) x = y := by
  ext i; simp

omit [CharP L p] [PerfectRing L p] in
@[simp]
theorem wnEval_shift {n : ℕ} (W : Wn p n (Polynomial L)) (x₀ z : L) :
    wnEval p (wnShift p W x₀) z = wnEval p W (x₀ + z) := by
  ext i; simp [shiftPoly_eval]

omit [CharP L p] [PerfectRing L p] in
theorem wnShift_zero {n : ℕ} (W : Wn p n (Polynomial L)) : wnShift p W 0 = W := by
  apply TruncatedWittVector.ext; intro i; simp [shiftPoly]

omit [CharP L p] [PerfectRing L p] in
theorem wnShift_add {n : ℕ} (W₁ W₂ : Wn p n (Polynomial L)) (x₀ : L) :
    wnShift p (W₁ + W₂) x₀ = wnShift p W₁ x₀ + wnShift p W₂ x₀ :=
  map_add _ _ _

omit [CharP L p] [PerfectRing L p] in
theorem wnShift_sub {n : ℕ} (W₁ W₂ : Wn p n (Polynomial L)) (x₀ : L) :
    wnShift p (W₁ - W₂) x₀ = wnShift p W₁ x₀ - wnShift p W₂ x₀ :=
  map_sub _ _ _

omit [CharP L p] [PerfectRing L p] in
theorem wnShift_zsmul {n : ℕ} (c : ZMod (p ^ n)) (W : Wn p n (Polynomial L)) (x₀ : L) :
    wnShift p (wnZsmul p n c W) x₀ = wnZsmul p n c (wnShift p W x₀) :=
  wnMap_zsmul p n _ c W

omit [CharP L p] [PerfectRing L p] in
theorem wnShift_linComb {n m : ℕ} (W : Fin m → Wn p n (Polynomial L))
    (c : Fin m → ZMod (p ^ n)) (x₀ : L) :
    wnShift p (wnLinComb p W c) x₀ = wnLinComb p (fun i => wnShift p (W i) x₀) c :=
  wnLinComb_map p _ W c

/-- Single-step polynomial Artin–Schreier reduction at Witt coordinate `k < n`:
subtracts `℘_n(V^k ([asReduceU (W_k)]_{n - k}))`, turning coordinate `k` into `asReduce (W_k)`
while leaving coordinates `< k` untouched! -/
def wnReduceStep {n : ℕ} (k : ℕ) (hk : k < n) (W : Wn p n (Polynomial L)) :
    Wn p n (Polynomial L) :=
  W - wnWp p n (wnVShift p hk.le (wnTeich p (n - k) (asReduceU p (W.coeff ⟨k, hk⟩))))

/-- Sequential polynomial reduction of coordinates `0, 1, ..., j - 1` (`j ≤ n`). -/
def wnReduceAux {n : ℕ} : (j : ℕ) → j ≤ n → Wn p n (Polynomial L) → Wn p n (Polynomial L)
  | 0, _, W => W
  | j + 1, hj, W => wnReduceStep p j hj (wnReduceAux j (Nat.le_of_succ_le hj) W)

/-- **Canonical Sequential Polynomial `W_n`-Reduction (`wnReduce`):**
Subtracts the constant `W(0)` and sequentially reduces every coordinate `0, 1, ..., n - 1`
modulo `℘_n(W_n(L[X]))`! -/
def wnReduce {n : ℕ} (W : Wn p n (Polynomial L)) : Wn p n (Polynomial L) :=
  wnReduceAux p n le_rfl (W - wnConst p (wnEval p W 0))

theorem wnReduceStep_coeff_lt {n k : ℕ} (hk : k < n) (W : Wn p n (Polynomial L))
    (i : Fin n) (hi : i.1 < k) :
    (wnReduceStep p k hk W).coeff i = W.coeff i := by
  unfold wnReduceStep
  have htr : TruncatedWittVector.truncate hk.le
      (W - wnWp p n (wnVShift p hk.le (wnTeich p (n - k) (asReduceU p (W.coeff ⟨k, hk⟩))))) =
      TruncatedWittVector.truncate hk.le W := by
    rw [map_sub, wnVShift_wp]
    have h0 : TruncatedWittVector.truncate hk.le
        (wnVShift p hk.le (wnWp p (n - k) (wnTeich p (n - k) (asReduceU p (W.coeff ⟨k, hk⟩))))) = 0 := by
      apply TruncatedWittVector.ext; intro j
      rw [TruncatedWittVector.coeff_truncate, coeff_wnVShift, TruncatedWittVector.coeff_zero]
      exact dite_eq_right (Nat.not_le.mpr j.2)
    rw [h0, sub_zero]
  have h := congrArg (fun z => z.coeff ⟨i.1, hi⟩) htr
  rw [TruncatedWittVector.coeff_truncate, TruncatedWittVector.coeff_truncate] at h
  have hfi : Fin.castLE hk.le ⟨i.1, hi⟩ = i := Fin.ext rfl
  rwa [hfi] at h

theorem wnReduceStep_coeff_eq {n k : ℕ} (hk : k < n) (W : Wn p n (Polynomial L)) :
    (wnReduceStep p k hk W).coeff ⟨k, hk⟩ = asReduce p (W.coeff ⟨k, hk⟩) := by
  unfold wnReduceStep
  set T : Wn p (n - k) (Polynomial L) :=
    wnWp p (n - k) (wnTeich p (n - k) (asReduceU p (W.coeff ⟨k, hk⟩)))
  set A : Wn p n (Polynomial L) := wnInit p hk.le W
  set B : Wn p n (Polynomial L) := wnVShift p hk.le (wnTail p hk.le W - T)
  have hwpU : wnWp p n (wnVShift p hk.le (wnTeich p (n - k) (asReduceU p (W.coeff ⟨k, hk⟩)))) =
      wnVShift p hk.le T := wnVShift_wp p hk.le _
  have hsub : W - wnWp p n (wnVShift p hk.le (wnTeich p (n - k) (asReduceU p (W.coeff ⟨k, hk⟩)))) =
      A + B := by
    rw [hwpU]
    have hsp : A + wnVShift p hk.le (wnTail p hk.le W) = W := wn_init_add_VShift p hk.le W
    have hB : B = wnVShift p hk.le (wnTail p hk.le W) - wnVShift p hk.le T := map_sub _ _ _
    conv_lhs => rw [← hsp]
    rw [hB, add_sub_assoc]
  have hcoeff_add : (A + B).coeff ⟨k, hk⟩ = A.coeff ⟨k, hk⟩ + B.coeff ⟨k, hk⟩ := by
    change (WittVector.truncate n (A.out + B.out)).coeff ⟨k, hk⟩ = _
    rw [WittVector.coeff_truncate, WittVector.coeff_add_of_disjoint k A.out B.out]
    · rw [show A.out.coeff k = A.coeff ⟨k, hk⟩ from TruncatedWittVector.coeff_out A ⟨k, hk⟩,
        show B.out.coeff k = B.coeff ⟨k, hk⟩ from TruncatedWittVector.coeff_out B ⟨k, hk⟩]
    · intro m
      by_cases hmn : m < n
      · rw [show A.out.coeff m = A.coeff ⟨m, hmn⟩ from TruncatedWittVector.coeff_out A ⟨m, hmn⟩,
          show B.out.coeff m = B.coeff ⟨m, hmn⟩ from TruncatedWittVector.coeff_out B ⟨m, hmn⟩]
        by_cases hmk : m < k
        · right; dsimp only [B]; rw [coeff_wnVShift]; exact dite_eq_right (Nat.not_le.mpr hmk)
        · left; dsimp only [A]; rw [coeff_wnInit]; exact ite_eq_right hmk
      · left; unfold TruncatedWittVector.out; dsimp only; exact dite_eq_right hmn
  rw [hsub, hcoeff_add]
  have hA0 : A.coeff ⟨k, hk⟩ = 0 := by dsimp only [A]; rw [coeff_wnInit]; simp
  have hBk : B.coeff ⟨k, hk⟩ = (wnTail p hk.le W - T).coeff ⟨0, by omega⟩ := by
    dsimp only [B]; rw [coeff_wnVShift]; simp
  rw [hA0, zero_add, hBk, coeff_zero_sub p (by omega : 1 ≤ n - k)]
  dsimp only [T]
  rw [coeff_zero_wp p (by omega : 1 ≤ n - k), coeff_wnTail, coeff_wnTeich]
  simp only [Nat.zero_add, ↓reduceIte, wp_asReduceU]
  ring

theorem wnReduceStep_eval_zero {n k : ℕ} (hk : k < n) {W : Wn p n (Polynomial L)}
    (hW0 : wnEval p W 0 = 0) :
    wnEval p (wnReduceStep p k hk W) 0 = 0 := by
  unfold wnReduceStep wnEval
  rw [map_sub, wnMap_wp, wnMap_VShift, wnMap_teich]
  have hu0 : Polynomial.evalRingHom (0 : L) (asReduceU p (W.coeff ⟨k, hk⟩)) = 0 :=
    asReduceU_eval_zero p _
  rw [hu0, wnTeich_zero, map_zero, map_zero, sub_zero]
  exact hW0

theorem wnReduceStep_sub_inWnWP {n k : ℕ} (hk : k < n) (W : Wn p n (Polynomial L)) :
    ∃ U : Wn p n (Polynomial L), wnEval p U 0 = 0 ∧ W - wnReduceStep p k hk W = wnWp p n U := by
  refine ⟨wnVShift p hk.le (wnTeich p (n - k) (asReduceU p (W.coeff ⟨k, hk⟩))), ?_, ?_⟩
  · unfold wnEval; rw [wnMap_VShift, wnMap_teich]
    have hu0 : Polynomial.evalRingHom (0 : L) (asReduceU p (W.coeff ⟨k, hk⟩)) = 0 :=
      asReduceU_eval_zero p _
    rw [hu0, wnTeich_zero, map_zero]
  · set R := wnWp p n (wnVShift p hk.le (wnTeich p (n - k) (asReduceU p (W.coeff ⟨k, hk⟩))))
    change W - (W - R) = R; abel

theorem wnReduceAux_spec {n : ℕ} :
    ∀ (j : ℕ) (hj : j ≤ n) (W : Wn p n (Polynomial L)),
      wnEval p W 0 = 0 →
      wnEval p (wnReduceAux p j hj W) 0 = 0 ∧
      (∃ U : Wn p n (Polynomial L), wnEval p U 0 = 0 ∧ W - wnReduceAux p j hj W = wnWp p n U) ∧
      (∀ i : Fin n, i.1 < j → asReduce p ((wnReduceAux p j hj W).coeff i) = (wnReduceAux p j hj W).coeff i) := by
  intro j
  induction j with
  | zero =>
    intro hj W hW0
    refine ⟨hW0, ⟨0, map_zero _, ?_⟩, fun i hi => by omega⟩
    change W - W = wnWp p n 0; rw [sub_self, map_zero]
  | succ j ih =>
    intro hj W hW0
    set prev := wnReduceAux p j (Nat.le_of_succ_le hj) W
    obtain ⟨h0_prev, ⟨U₁, hU₁0, hwp₁⟩, hred_prev⟩ := ih (Nat.le_of_succ_le hj) W hW0
    obtain ⟨U₂, hU₂0, hwp₂⟩ := wnReduceStep_sub_inWnWP p hj prev
    change wnEval p (wnReduceStep p j hj prev) 0 = 0 ∧
      (∃ U, wnEval p U 0 = 0 ∧ W - wnReduceStep p j hj prev = wnWp p n U) ∧
      (∀ i : Fin n, i.1 < j + 1 →
        asReduce p ((wnReduceStep p j hj prev).coeff i) = (wnReduceStep p j hj prev).coeff i)
    refine ⟨wnReduceStep_eval_zero p hj h0_prev, ⟨U₁ + U₂, ?_, ?_⟩, ?_⟩
    · unfold wnEval at hU₁0 hU₂0 ⊢; rw [map_add, hU₁0, hU₂0, add_zero]
    · rw [map_add, ← hwp₁, ← hwp₂]; abel
    · intro i hi
      by_cases hij : i.1 < j
      · rw [wnReduceStep_coeff_lt p hj _ i hij]; exact hred_prev i hij
      · have hieq : i = ⟨j, hj⟩ := Fin.ext (show i.1 = j by omega)
        rw [hieq, wnReduceStep_coeff_eq p hj]
        exact asReduce_idempotent p _

theorem wnReduce_eval_zero {n : ℕ} (W : Wn p n (Polynomial L)) :
    wnEval p (wnReduce p W) 0 = 0 := by
  unfold wnReduce
  have h0 : wnEval p (W - wnConst p (wnEval p W 0)) 0 = 0 := by
    unfold wnEval; rw [map_sub]; change wnEval p W 0 - wnEval p (wnConst p (wnEval p W 0)) 0 = 0
    rw [wnEval_const, sub_self]
  exact (wnReduceAux_spec p n le_rfl _ h0).1

theorem wnReduce_sub_inWnWP {n : ℕ} (W : Wn p n (Polynomial L)) :
    ∃ U : Wn p n (Polynomial L), wnEval p U 0 = 0 ∧
      (W - wnConst p (wnEval p W 0)) - wnReduce p W = wnWp p n U := by
  unfold wnReduce
  have h0 : wnEval p (W - wnConst p (wnEval p W 0)) 0 = 0 := by
    unfold wnEval; rw [map_sub]; change wnEval p W 0 - wnEval p (wnConst p (wnEval p W 0)) 0 = 0
    rw [wnEval_const, sub_self]
  exact (wnReduceAux_spec p n le_rfl _ h0).2.1

theorem wnReduce_coord_reduced {n : ℕ} (W : Wn p n (Polynomial L)) (i : Fin n) :
    asReduce p ((wnReduce p W).coeff i) = (wnReduce p W).coeff i := by
  unfold wnReduce
  have h0 : wnEval p (W - wnConst p (wnEval p W 0)) 0 = 0 := by
    unfold wnEval; rw [map_sub]; change wnEval p W 0 - wnEval p (wnConst p (wnEval p W 0)) 0 = 0
    rw [wnEval_const, sub_self]
  exact (wnReduceAux_spec p n le_rfl _ h0).2.2 i i.2

/-- **Uniqueness of `wnReduce` modulo `℘_n` with `U(0) = 0` (`wnReduce_unique`):**
If `R₁, R₂ ∈ W_n(L[X])` both vanish at `0`, have every coordinate `W_1`-reduced, and satisfy
`R₁ - R₂ = ℘_n(U)` with `U(0) = 0`, then `R₁ = R₂` and `U = 0`! -/
theorem wnReduce_unique {n : ℕ} {R₁ R₂ U : Wn p n (Polynomial L)}
    (_hR₁0 : wnEval p R₁ 0 = 0) (_hR₂0 : wnEval p R₂ 0 = 0)
    (hR₁_red : ∀ i : Fin n, asReduce p (R₁.coeff i) = R₁.coeff i)
    (hR₂_red : ∀ i : Fin n, asReduce p (R₂.coeff i) = R₂.coeff i)
    (hU0 : wnEval p U 0 = 0) (hdiff : R₁ - R₂ = wnWp p n U) :
    R₁ = R₂ ∧ U = 0 := by
  have hstep : ∀ k : ℕ, k ≤ n →
      (∀ i : Fin n, i.1 < k → R₁.coeff i = R₂.coeff i ∧ U.coeff i = 0) := by
    intro k
    induction k with
    | zero => intro _ i hi; omega
    | succ k ih =>
      intro hk
      have hprev := ih (Nat.le_of_succ_le hk)
      have hU_lt : ∀ i : Fin n, i.1 < k → U.coeff i = 0 := fun i hi => (hprev i hi).2
      have hU_V : U = wnVShift p (Nat.le_of_succ_le hk) (wnTail p (Nat.le_of_succ_le hk) U) :=
        wn_eq_VShift_tail_of_zero p (Nat.le_of_succ_le hk) hU_lt
      have hR1_eq_R2_lt : wnInit p (Nat.le_of_succ_le hk) R₁ = wnInit p (Nat.le_of_succ_le hk) R₂ := by
        apply TruncatedWittVector.ext; intro i; rw [coeff_wnInit, coeff_wnInit]
        split_ifs with hi
        · exact (hprev i hi).1
        · rfl
      have hR_tail_diff : wnTail p (Nat.le_of_succ_le hk) R₁ - wnTail p (Nat.le_of_succ_le hk) R₂ =
          wnWp p (n - k) (wnTail p (Nat.le_of_succ_le hk) U) := by
        apply wnVShift_injective p (Nat.le_of_succ_le hk)
        rw [map_sub, ← wnVShift_wp, ← hU_V, ← hdiff]
        set I := wnInit p (Nat.le_of_succ_le hk) R₁
        set T₁ := wnVShift p (Nat.le_of_succ_le hk) (wnTail p (Nat.le_of_succ_le hk) R₁)
        set T₂ := wnVShift p (Nat.le_of_succ_le hk) (wnTail p (Nat.le_of_succ_le hk) R₂)
        have h1 : I + T₁ = R₁ := wn_init_add_VShift p (Nat.le_of_succ_le hk) R₁
        have h2 : I + T₂ = R₂ := by rw [hR1_eq_R2_lt]; exact wn_init_add_VShift p (Nat.le_of_succ_le hk) R₂
        rw [← h1, ← h2]; abel
      have hk_diff := congrArg (fun z => z.coeff ⟨0, by omega⟩) hR_tail_diff
      rw [coeff_zero_sub p (by omega : 1 ≤ n - k), coeff_zero_wp p (by omega : 1 ≤ n - k),
        coeff_wnTail, coeff_wnTail, coeff_wnTail] at hk_diff
      simp only [Nat.zero_add] at hk_diff
      have hUk0 : (U.coeff ⟨k, hk⟩).coeff 0 = 0 := by
        have := congrArg (fun z => z.coeff ⟨k, hk⟩) hU0
        simpa [Polynomial.coeff_zero_eq_eval_zero] using this
      have hasr0 : asReduce p (R₁.coeff ⟨k, hk⟩ - R₂.coeff ⟨k, hk⟩) = 0 := by
        rw [hk_diff]; exact asReduce_wp_eq_zero_of_coeff_zero p _ hUk0
      rw [asReduce_sub, hR₁_red ⟨k, hk⟩, hR₂_red ⟨k, hk⟩, sub_eq_zero] at hasr0
      rw [hasr0, sub_self] at hk_diff
      have hUk_zero : U.coeff ⟨k, hk⟩ = 0 := (wp_poly_eq_zero_iff p hUk0).mp hk_diff.symm
      intro i hi
      by_cases hilt : i.1 < k
      · exact hprev i hilt
      · have hieq : i = ⟨k, hk⟩ := Fin.ext (show i.1 = k by omega)
        rw [hieq]; exact ⟨hasr0, hUk_zero⟩
  have hall := hstep n le_rfl
  exact ⟨TruncatedWittVector.ext fun i => (hall i i.2).1,
    TruncatedWittVector.ext fun i => by rw [TruncatedWittVector.coeff_zero]; exact (hall i i.2).2⟩

/-- **Polynomial-Ball Subring `𝒪_{L[X], r} ≤ Polynomial L`:**
Polynomials `f ∈ L[X]` whose `j`-th coefficient satisfies `HasValGe v (f.coeff j) (-j * r)`
for ALL `j : ℕ`. -/
def polyBallSubring (r : ℝ) : Subring (Polynomial L) where
  carrier := { f | ∀ j : ℕ, HasValGe v (f.coeff j) (-(j : ℝ) * r) }
  mul_mem' := fun {f g} hf hg n => hasValGe_mul_poly_coeff v hf hg n
  one_mem' := fun j => by
    rw [Polynomial.coeff_one]
    split_ifs with h0
    · subst h0; right; simp [addVal_one]
    · exact hasValGe_zero v _
  add_mem' := fun {f g} hf hg j => by
    rw [Polynomial.coeff_add]; exact hasValGe_add v (hf j) (hg j)
  zero_mem' := fun j => by rw [Polynomial.coeff_zero]; exact hasValGe_zero v _
  neg_mem' := fun {f} hf j => by rw [Polynomial.coeff_neg]; exact hasValGe_neg v (hf j)

lemma polyBallSubring_asReduce {r : ℝ} {f : Polynomial L} (hf : f ∈ polyBallSubring v r) :
    asReduce p f ∈ polyBallSubring v r := by
  intro j
  by_cases hj0 : j = 0
  · subst hj0; rw [asReduce_coeff_zero]; exact hf 0
  · by_cases hd : p ∣ j
    · rw [asReduce_coeff_dvd p f hj0 hd]; exact hasValGe_zero v _
    · exact isCollapsedAt_of_all_coeffs v p f r (fun k _ => hf k) j (Nat.pos_of_ne_zero hj0) hd

lemma polyBallSubring_asReduceU {r : ℝ} {f : Polynomial L} (hf : f ∈ polyBallSubring v r) :
    asReduceU p f ∈ polyBallSubring v r := by
  intro j
  unfold asReduceU
  rw [coeff_finset_sum]
  apply hasValGe_sum
  intro n _
  rw [coeff_finset_sum]
  apply hasValGe_sum
  intro s hs
  rw [Finset.mem_range] at hs
  rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  split_ifs with hj_eq
  · have hn_spec := (splitP_spec p n).1
    have hfn := hf n
    have hfi := hasValGe_frobInv v p ((splitP p n).1 - s) hfn
    apply hasValGe_mono v _ hfi
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    have hpow_pos : (0 : ℝ) < (p : ℝ) ^ ((splitP p n).1 - s) := pow_pos hp_pos _
    rw [le_div_iff₀ hpow_pos]
    have hnat : j * p ^ ((splitP p n).1 - s) = n := by
      rw [← hj_eq, mul_right_comm, ← pow_add, Nat.add_sub_cancel' hs.le, ← hn_spec]
    have hcast : (j : ℝ) * (p : ℝ) ^ ((splitP p n).1 - s) = (n : ℝ) := by exact_mod_cast hnat
    rw [← hcast]; ring_nf; exact le_rfl
  · exact hasValGe_zero v _

/-- **Length-`n` Polynomial `W_n`-Collapse (`IsWnCollapsedAt`):**
`W ∈ W_n(L[X])` is `W_n`-collapsed at `r` iff EVERY coordinate of its canonical reduction
`wnReduce p W` is `W_1`-collapsed at `r`! -/
def IsWnCollapsedAt {n : ℕ} (W : Wn p n (Polynomial L)) (r : ℝ) : Prop :=
  ∀ i : Fin n, IsCollapsedAt v p ((wnReduce p W).coeff i) r

lemma wnReduce_mem_polyBallSubring_iff {n : ℕ} (W : Wn p n (Polynomial L)) (r : ℝ) :
    IsWnCollapsedAt v p W r ↔ ∀ i : Fin n, (wnReduce p W).coeff i ∈ polyBallSubring v r := by
  constructor
  · intro hcol i j
    have hred := wnReduce_coord_reduced p W i
    by_cases hj0 : j = 0
    · subst hj0
      have h0 := congrArg (fun z => z.coeff i) (wnReduce_eval_zero p W)
      simp only [coeff_wnEval, TruncatedWittVector.coeff_zero, ← Polynomial.coeff_zero_eq_eval_zero] at h0
      rw [h0]; exact hasValGe_zero v _
    · by_cases hd : p ∣ j
      · rw [← hred, asReduce_coeff_dvd p _ hj0 hd]; exact hasValGe_zero v _
      · have := hcol i j (Nat.pos_of_ne_zero hj0) hd
        rwa [hred] at this
  · intro hmem i j hj1 hnd
    rw [wnReduce_coord_reduced p W i]; exact hmem i j

/-- **Forward Open-Ball Constraint (`isWnCollapsedAt_eval_wnEq`):**
If `W` is `W_n`-collapsed at `r`, then `W(z) ≡_{℘_n} W(0)` for EVERY `z ∈ B°(0, r)`! -/
theorem isWnCollapsedAt_eval_wnEq
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    {n : ℕ} {W : Wn p n (Polynomial L)} {r : ℝ}
    (hcol : IsWnCollapsedAt v p W r) {z : L} (hz : HasValGt v z r) :
    WnEq p n (wnEval p W z) (wnEval p W 0) := by
  obtain ⟨U, _, hwp⟩ := wnReduce_sub_inWnWP p W
  have hdiff : wnEval p W z - wnEval p W 0 =
      wnEval p (wnReduce p W) z + wnWp p n (wnEval p U z) := by
    have hev := congrArg (fun X => wnEval p X z) hwp
    have hev1 : wnEval p ((W - wnConst p (wnEval p W 0)) - wnReduce p W) z =
        wnEval p W z - wnEval p W 0 - wnEval p (wnReduce p W) z := by
      unfold wnEval
      rw [map_sub, map_sub]
      have hcz : wnMap p n (Polynomial.evalRingHom z)
          (wnConst p (wnMap p n (Polynomial.evalRingHom 0) W)) =
          wnMap p n (Polynomial.evalRingHom 0) W := wnEval_const p _ z
      rw [hcz]
    have hev2 : wnEval p (wnWp p n U) z = wnWp p n (wnEval p U z) := wnMap_wp p n _ U
    rw [hev1, hev2] at hev
    rw [← hev]; abel
  unfold WnEq; rw [hdiff]
  apply inWnWP_add p _ ⟨wnEval p U z, rfl⟩
  apply inWnWP_of_val_lt_one p v hHensel
  intro i
  rw [coeff_wnEval]
  have hmem := (wnReduce_mem_polyBallSubring_iff v p W r).mp hcol i
  have h0 : ((wnReduce p W).coeff i).coeff 0 = 0 := by
    have := congrArg (fun z => z.coeff i) (wnReduce_eval_zero p W)
    simpa [Polynomial.coeff_zero_eq_eval_zero] using this
  have hgt : HasValGt v (((wnReduce p W).coeff i).eval z) 0 := by
    rw [Polynomial.eval_eq_sum]; unfold Polynomial.sum
    apply hasValGt_sum; intro j _
    dsimp only
    by_cases hj0 : j = 0
    · subst hj0; rw [h0, zero_mul]; exact hasValGt_zero v _
    · have hpow := hasValGt_pow v hz (Nat.pos_of_ne_zero hj0)
      have hmul := hasValGt_mul_of_ge_gt v (hmem j) hpow
      apply hasValGt_mono v _ hmul
      linarith
  exact (val_lt_one_iff_hasValGt_zero v _).mpr hgt

/-- **General Ball-Bounded Closure (`isWnCollapsedAt_of_polyBallSubring`):**
If `S ∈ W_n(L[X])` has `S(0) = 0` and every coordinate in `𝒪_{L[X], r}`, then `IsWnCollapsedAt v p S r`!
Proof: pure subring functoriality of `TruncatedWittVector p n` on `𝒪_{L[X], r}`! -/
theorem isWnCollapsedAt_of_polyBallSubring {n : ℕ} {S : Wn p n (Polynomial L)} {r : ℝ}
    (hS0 : wnEval p S 0 = 0) (hS_mem : ∀ i : Fin n, S.coeff i ∈ polyBallSubring v r) :
    IsWnCollapsedAt v p S r := by
  let B := polyBallSubring v r
  have : CharP B p :=
    ⟨fun m => by rw [← B.subtype_injective.eq_iff, map_natCast, map_zero, CharP.cast_eq_zero_iff (Polynomial L) p]⟩
  have hstep_mem : ∀ (k : ℕ) (hk : k < n) (X : Wn p n (Polynomial L)),
      (∀ i : Fin n, X.coeff i ∈ B) →
      (∀ i : Fin n, (wnReduceStep p k hk X).coeff i ∈ B) := by
    intro k hk X hX
    let XB : Wn p n B := TruncatedWittVector.mk p fun i => ⟨X.coeff i, hX i⟩
    have hXB : wnMap p n B.subtype XB = X := TruncatedWittVector.ext fun i => by simp [XB]
    let uB : B := ⟨asReduceU p (X.coeff ⟨k, hk⟩), polyBallSubring_asReduceU v p (hX ⟨k, hk⟩)⟩
    let stepB : Wn p n B := XB - wnWp p n (wnVShift p hk.le (wnTeich p (n - k) uB))
    have hstepB : wnMap p n B.subtype stepB = wnReduceStep p k hk X := by
      dsimp only [stepB, wnReduceStep]
      rw [map_sub, hXB, wnMap_wp, wnMap_VShift, wnMap_teich]; rfl
    intro i
    rw [← hstepB, coeff_wnMap]
    exact (stepB.coeff i).2
  have haux_mem : ∀ (j : ℕ) (hj : j ≤ n) (X : Wn p n (Polynomial L)),
      (∀ i : Fin n, X.coeff i ∈ B) →
      (∀ i : Fin n, (wnReduceAux p j hj X).coeff i ∈ B) := by
    intro j
    induction j with
    | zero => intro _ X hX; exact hX
    | succ j ih =>
      intro hj X hX
      exact hstep_mem j hj _ (ih (Nat.le_of_succ_le hj) X hX)
  rw [wnReduce_mem_polyBallSubring_iff]
  unfold wnReduce
  rw [hS0, show wnConst p (0 : Wn p n L) = 0 from map_zero (wnMap p n Polynomial.C), sub_zero]
  exact haux_mem n le_rfl S hS_mem

/-- Invariance of `wnReduce` under adding `℘_n(U)` with `U(0) = 0` and shifting by constants! -/
theorem wnReduce_eq_of_wnEq_poly_zero {n : ℕ} {W₁ W₂ U : Wn p n (Polynomial L)}
    (hU0 : wnEval p U 0 = 0)
    (hdiff : (W₁ - wnConst p (wnEval p W₁ 0)) - (W₂ - wnConst p (wnEval p W₂ 0)) = wnWp p n U) :
    wnReduce p W₁ = wnReduce p W₂ := by
  obtain ⟨U₁, hU₁0, hwp₁⟩ := wnReduce_sub_inWnWP p W₁
  obtain ⟨U₂, hU₂0, hwp₂⟩ := wnReduce_sub_inWnWP p W₂
  have hrel : wnReduce p W₁ - wnReduce p W₂ = wnWp p n (U - U₁ + U₂) := by
    rw [map_add, map_sub, ← hdiff, ← hwp₁, ← hwp₂]; abel
  have h0 : wnEval p (U - U₁ + U₂) 0 = 0 := by
    unfold wnEval at hU0 hU₁0 hU₂0 ⊢
    rw [map_add, map_sub, hU0, hU₁0, hU₂0, sub_self, zero_add]
  exact (wnReduce_unique p (wnReduce_eval_zero p W₁) (wnReduce_eval_zero p W₂)
    (wnReduce_coord_reduced p W₁) (wnReduce_coord_reduced p W₂) h0 hrel).1

theorem isWnCollapsedAt_zero {n : ℕ} (r : ℝ) :
    IsWnCollapsedAt v p (0 : Wn p n (Polynomial L)) r := by
  apply isWnCollapsedAt_of_polyBallSubring v p (map_zero _)
  intro i; rw [TruncatedWittVector.coeff_zero]; exact (polyBallSubring v r).zero_mem

/-- **Algebraic Closure of `IsWnCollapsedAt` under Witt Addition (`isWnCollapsedAt_add`):**
Holds for ALL `n ≥ 1` in 12 lines via subring functoriality on `𝒪_{L[X], r}`! -/
theorem isWnCollapsedAt_add {n : ℕ} {W₁ W₂ : Wn p n (Polynomial L)} {r : ℝ}
    (h1 : IsWnCollapsedAt v p W₁ r) (h2 : IsWnCollapsedAt v p W₂ r) :
    IsWnCollapsedAt v p (W₁ + W₂) r := by
  let B := polyBallSubring v r
  let R₁ := wnReduce p W₁
  let R₂ := wnReduce p W₂
  have hR₁_mem : ∀ i : Fin n, R₁.coeff i ∈ B := (wnReduce_mem_polyBallSubring_iff v p W₁ r).mp h1
  have hR₂_mem : ∀ i : Fin n, R₂.coeff i ∈ B := (wnReduce_mem_polyBallSubring_iff v p W₂ r).mp h2
  let R₁B : Wn p n B := TruncatedWittVector.mk p fun i => ⟨R₁.coeff i, hR₁_mem i⟩
  let R₂B : Wn p n B := TruncatedWittVector.mk p fun i => ⟨R₂.coeff i, hR₂_mem i⟩
  have hS_mem : ∀ i : Fin n, (R₁ + R₂).coeff i ∈ B := by
    intro i
    have hmap : wnMap p n B.subtype (R₁B + R₂B) = R₁ + R₂ := by
      rw [map_add]; congr 1 <;> (apply TruncatedWittVector.ext; intro j; simp [R₁B, R₂B])
    rw [← hmap, coeff_wnMap]; exact ((R₁B + R₂B).coeff i).2
  have hS0 : wnEval p (R₁ + R₂) 0 = 0 := by
    unfold wnEval; rw [map_add]
    change wnEval p R₁ 0 + wnEval p R₂ 0 = 0
    rw [wnReduce_eval_zero, wnReduce_eval_zero, add_zero]
  have hcolS : IsWnCollapsedAt v p (R₁ + R₂) r :=
    isWnCollapsedAt_of_polyBallSubring v p hS0 hS_mem
  obtain ⟨U₁, hU₁0, hwp₁⟩ := wnReduce_sub_inWnWP p W₁
  obtain ⟨U₂, hU₂0, hwp₂⟩ := wnReduce_sub_inWnWP p W₂
  have hreq : wnReduce p (W₁ + W₂) = wnReduce p (R₁ + R₂) := by
    apply wnReduce_eq_of_wnEq_poly_zero p (U := U₁ + U₂)
    · unfold wnEval at hU₁0 hU₂0 ⊢; rw [map_add, hU₁0, hU₂0, add_zero]
    · rw [hS0, show wnConst p (0 : Wn p n L) = 0 from map_zero (wnMap p n Polynomial.C), sub_zero,
        map_add, ← hwp₁, ← hwp₂]
      have hc : wnConst p (wnEval p (W₁ + W₂) 0) =
          wnConst p (wnEval p W₁ 0) + wnConst p (wnEval p W₂ 0) := by
        unfold wnConst wnEval; rw [map_add, map_add]
      rw [hc]; abel
  unfold IsWnCollapsedAt; rw [hreq]; exact hcolS

theorem isWnCollapsedAt_nsmul {n : ℕ} (k : ℕ) {W : Wn p n (Polynomial L)} {r : ℝ}
    (h : IsWnCollapsedAt v p W r) : IsWnCollapsedAt v p (k • W) r := by
  induction k with
  | zero => simpa using isWnCollapsedAt_zero v p r
  | succ k ih => rw [succ_nsmul]; exact isWnCollapsedAt_add v p ih h

theorem isWnCollapsedAt_zsmul {n : ℕ} (c : ZMod (p ^ n)) {W : Wn p n (Polynomial L)} {r : ℝ}
    (h : IsWnCollapsedAt v p W r) : IsWnCollapsedAt v p (wnZsmul p n c W) r :=
  isWnCollapsedAt_nsmul v p c.val h

/-- Compatibility of `wnReduce` with `V^k`, `truncate`, and `p^k •`! -/
theorem wnReduce_VShift {n k : ℕ} (hk : k ≤ n) (Y : Wn p (n - k) (Polynomial L)) :
    wnReduce p (wnVShift p hk Y) = wnVShift p hk (wnReduce p Y) := by
  obtain ⟨U, hU0, hwp⟩ := wnReduce_sub_inWnWP p Y
  have h0_Y : wnEval p (wnVShift p hk (wnReduce p Y)) 0 = 0 := by
    unfold wnEval; rw [wnMap_VShift]
    change wnVShift p hk (wnEval p (wnReduce p Y) 0) = 0
    rw [wnReduce_eval_zero, map_zero]
  have hred_V : ∀ i : Fin n, asReduce p ((wnVShift p hk (wnReduce p Y)).coeff i) =
      (wnVShift p hk (wnReduce p Y)).coeff i := by
    intro i; rw [coeff_wnVShift]
    split_ifs with hi
    · exact wnReduce_coord_reduced p Y ⟨i.1 - k, by omega⟩
    · exact asReduce_zero p
  obtain ⟨U', hU'0, hwp'⟩ := wnReduce_sub_inWnWP p (wnVShift p hk Y)
  have hrel : wnReduce p (wnVShift p hk Y) - wnVShift p hk (wnReduce p Y) =
      wnWp p n (wnVShift p hk U - U') := by
    rw [map_sub, wnVShift_wp, ← hwp, ← hwp', map_sub, map_sub]
    have hc : wnConst p (wnEval p (wnVShift p hk Y) 0) =
        wnVShift p hk (wnConst p (wnEval p Y 0)) := by
      unfold wnConst wnEval; rw [wnMap_VShift, wnMap_VShift]
    rw [hc]; abel
  have h0U : wnEval p (wnVShift p hk U - U') 0 = 0 := by
    unfold wnEval at hU0 hU'0 ⊢
    rw [map_sub, wnMap_VShift, hU0, map_zero, hU'0, sub_zero]
  exact (wnReduce_unique p (wnReduce_eval_zero p _) h0_Y (wnReduce_coord_reduced p _) hred_V
    h0U hrel).1

theorem isWnCollapsedAt_VShift_iff {n k : ℕ} (hk : k ≤ n)
    (Y : Wn p (n - k) (Polynomial L)) (r : ℝ) :
    IsWnCollapsedAt v p (wnVShift p hk Y) r ↔ IsWnCollapsedAt v p Y r := by
  unfold IsWnCollapsedAt
  rw [wnReduce_VShift]
  constructor
  · intro h j
    have hj := h ⟨j.1 + k, by omega⟩
    rw [coeff_wnVShift] at hj
    simpa [Nat.le_add_left, Nat.add_sub_cancel] using hj
  · intro h i
    rw [coeff_wnVShift]
    split_ifs with hi
    · exact h ⟨i.1 - k, by omega⟩
    · exact isCollapsedAt_zero v p r

theorem wnReduce_truncate {n m : ℕ} (hm : n ≤ m) (W : Wn p m (Polynomial L)) :
    TruncatedWittVector.truncate hm (wnReduce p W) =
      wnReduce p (TruncatedWittVector.truncate hm W) := by
  obtain ⟨U, hU0, hwp⟩ := wnReduce_sub_inWnWP p W
  obtain ⟨U', hU'0, hwp'⟩ := wnReduce_sub_inWnWP p (TruncatedWittVector.truncate hm W)
  have h0_tr : wnEval p (TruncatedWittVector.truncate hm (wnReduce p W)) 0 = 0 := by
    unfold wnEval; rw [← wnMap_truncate]
    change TruncatedWittVector.truncate hm (wnEval p (wnReduce p W) 0) = 0
    rw [wnReduce_eval_zero, map_zero]
  have hred_tr : ∀ i : Fin n, asReduce p ((TruncatedWittVector.truncate hm (wnReduce p W)).coeff i) =
      (TruncatedWittVector.truncate hm (wnReduce p W)).coeff i := by
    intro i; rw [TruncatedWittVector.coeff_truncate]; exact wnReduce_coord_reduced p W _
  have hrel : TruncatedWittVector.truncate hm (wnReduce p W) -
      wnReduce p (TruncatedWittVector.truncate hm W) =
      wnWp p n (U' - TruncatedWittVector.truncate hm U) := by
    rw [map_sub, ← wnWp_truncate, ← hwp, ← hwp', map_sub, map_sub]
    have hc : TruncatedWittVector.truncate hm (wnConst p (wnEval p W 0)) =
        wnConst p (wnEval p (TruncatedWittVector.truncate hm W) 0) := by
      unfold wnConst wnEval; rw [wnMap_truncate, wnMap_truncate]
    rw [hc]; abel
  have h0U : wnEval p (U' - TruncatedWittVector.truncate hm U) 0 = 0 := by
    unfold wnEval at hU0 hU'0 ⊢
    rw [map_sub, hU'0, ← wnMap_truncate, hU0, map_zero, sub_self]
  exact (wnReduce_unique p h0_tr (wnReduce_eval_zero p _) hred_tr (wnReduce_coord_reduced p _)
    h0U hrel).1

theorem wnReduce_p_pow_zsmul {n k : ℕ} (hk : k ≤ n) (W : Wn p n (Polynomial L)) :
    wnReduce p (wnZsmul p n ((p : ZMod (p ^ n)) ^ k) W) =
      wnVShift p hk (wnReduce p (TruncatedWittVector.truncate (Nat.sub_le n k) W)) := by
  have hfrob_sub : ∀ (s : ℕ) (X : Wn p (n - k) (Polynomial L)),
      wnEval p X 0 = 0 →
      ∃ U : Wn p (n - k) (Polynomial L), wnEval p U 0 = 0 ∧
        (wnFrob p (n - k))^[s] X - X = wnWp p (n - k) U := by
    intro s X hX0
    induction s with
    | zero => exact ⟨0, map_zero _, by rw [Function.iterate_zero_apply, sub_self, map_zero]⟩
    | succ s ih =>
      obtain ⟨U, hU0, hU⟩ := ih
      refine ⟨(wnFrob p (n - k))^[s] X + U, ?_, ?_⟩
      · unfold wnEval at hX0 hU0 ⊢
        rw [map_add, hU0, add_zero]
        have hf0 : ∀ t : ℕ, wnMap p (n - k) (Polynomial.evalRingHom (0 : L)) ((wnFrob p (n - k))^[t] X) = 0 := by
          intro t; induction t with
          | zero => exact hX0
          | succ t iht => rw [Function.iterate_succ_apply', wnMap_frob, iht, map_zero]
        exact hf0 s
      · rw [map_add, ← hU, wnWp_apply, Function.iterate_succ_apply']; abel
  let W0 := W - wnConst p (wnEval p W 0)
  have hW0_zero : wnEval p W0 0 = 0 := by
    unfold W0 wnEval; rw [map_sub]
    change wnEval p W 0 - wnEval p (wnConst p (wnEval p W 0)) 0 = 0
    rw [wnEval_const, sub_self]
  let T0 := TruncatedWittVector.truncate (Nat.sub_le n k) W0
  have hT0_zero : wnEval p T0 0 = 0 := by
    unfold T0 wnEval; rw [← wnMap_truncate]
    change TruncatedWittVector.truncate _ (wnEval p W0 0) = 0
    rw [hW0_zero, map_zero]
  obtain ⟨U, hU0, hU⟩ := hfrob_sub k T0 hT0_zero
  rw [← wnReduce_VShift p hk]
  apply wnReduce_eq_of_wnEq_poly_zero p (U := wnVShift p hk U)
  · unfold wnEval at hU0 ⊢; rw [wnMap_VShift, hU0, map_zero]
  · rw [wnVShift_wp, ← hU, map_sub]
    have h1 : wnZsmul p n ((p : ZMod (p ^ n)) ^ k) W -
        wnConst p (wnEval p (wnZsmul p n ((p : ZMod (p ^ n)) ^ k) W) 0) =
        wnZsmul p n ((p : ZMod (p ^ n)) ^ k) W0 := by
      unfold W0 wnConst wnEval
      rw [wnMap_zsmul, wnMap_zsmul, wnZsmul_sub]
    have h2 : wnVShift p hk (TruncatedWittVector.truncate (Nat.sub_le n k) W) -
        wnConst p (wnEval p (wnVShift p hk (TruncatedWittVector.truncate (Nat.sub_le n k) W)) 0) =
        wnVShift p hk T0 := by
      unfold T0 W0 wnConst wnEval
      rw [wnMap_VShift, wnMap_VShift, ← map_sub]
      congr 1
      rw [← wnMap_truncate, ← wnMap_truncate, ← map_sub]
    rw [h1, h2, wnZsmul_p_pow p hk]

theorem isWnCollapsedAt_p_pow_zsmul_iff {n k : ℕ} (hk : k ≤ n)
    (W : Wn p n (Polynomial L)) (r : ℝ) :
    IsWnCollapsedAt v p (wnZsmul p n ((p : ZMod (p ^ n)) ^ k) W) r ↔
      IsWnCollapsedAt v p (TruncatedWittVector.truncate (Nat.sub_le n k) W) r := by
  have h1 : IsWnCollapsedAt v p (wnZsmul p n ((p : ZMod (p ^ n)) ^ k) W) r ↔
      IsWnCollapsedAt v p (wnVShift p hk (TruncatedWittVector.truncate (Nat.sub_le n k) W)) r := by
    unfold IsWnCollapsedAt
    rw [wnReduce_p_pow_zsmul p hk, wnReduce_VShift p hk]
  rw [h1, isWnCollapsedAt_VShift_iff]

/-- **The `W_n`-Collapsed `ZMod (p^n)`-Submodule `V^(n)(W, r) ≤ (Fin m → ZMod (p^n))`:**
The exact submodule of `ℤ/p^nℤ`-linear combinations of `W_1, ..., W_m ∈ W_n(L[X])` that are
`W_n`-collapsed at `r`! -/
def wnCollapsedSubmodule {n m : ℕ} (W : Fin m → Wn p n (Polynomial L)) (r : ℝ) :
    Submodule (ZMod (p ^ n)) (Fin m → ZMod (p ^ n)) where
  carrier := { c | IsWnCollapsedAt v p (wnLinComb p W c) r }
  zero_mem' := by
    change IsWnCollapsedAt v p (wnLinComb p W 0) r
    rw [wnLinComb_zero]; exact isWnCollapsedAt_zero v p r
  add_mem' := fun {c d} hc hd => by
    change IsWnCollapsedAt v p (wnLinComb p W (c + d)) r
    rw [wnLinComb_add]; exact isWnCollapsedAt_add v p hc hd
  smul_mem' := fun a {c} hc => by
    change IsWnCollapsedAt v p (wnLinComb p W (a • c)) r
    rw [wnLinComb_smul]; exact isWnCollapsedAt_zsmul v p a hc

/-- **Forward Coupled `W_n` Coset Constraint (`coupled_Wn_submodule_constraint`):**
Every `c ∈ wnCollapsedSubmodule v p (shift W x₀) r` forces
`∑ c_i [W_i(x)]_n = ∑ c_i [W_i(x₀)]_n` for ALL `x ∈ B°(x₀, r)`! -/
theorem coupled_Wn_submodule_constraint
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    {n m : ℕ} (W : Fin m → Wn p n (Polynomial L)) (x₀ : L) (r : ℝ)
    {x : L} (hx : HasValGt v (x - x₀) r)
    {c : Fin m → ZMod (p ^ n)}
    (hc : c ∈ wnCollapsedSubmodule v p (fun i => wnShift p (W i) x₀) r) :
    WnEq p n (wnLinComb p (fun i => wnEval p (W i) x) c)
      (wnLinComb p (fun i => wnEval p (W i) x₀) c) := by
  have hev := isWnCollapsedAt_eval_wnEq v p hHensel hc hx
  have h1 : wnEval p (wnLinComb p (fun i => wnShift p (W i) x₀) c) (x - x₀) =
      wnLinComb p (fun i => wnEval p (W i) x) c := by
    unfold wnEval; rw [wnLinComb_map]
    refine congrArg (fun f => wnLinComb p f c) (funext fun i => ?_)
    change wnEval p (wnShift p (W i) x₀) (x - x₀) = wnEval p (W i) x
    rw [wnEval_shift, add_sub_cancel]
  have h2 : wnEval p (wnLinComb p (fun i => wnShift p (W i) x₀) c) 0 =
      wnLinComb p (fun i => wnEval p (W i) x₀) c := by
    unfold wnEval; rw [wnLinComb_map]
    refine congrArg (fun f => wnLinComb p f c) (funext fun i => ?_)
    change wnEval p (wnShift p (W i) x₀) 0 = wnEval p (W i) x₀
    rw [wnEval_shift, add_zero]
  rwa [h1, h2] at hev

end WnPolyCollapse

/-! ### Section 4: Mixed-Length Flag Shearing & `nonresonant_Wn_zero_ball_surjective` -/

section WnMultiRowSurjective

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]

/-! #### 4.1 Mixed-Length Witt Linear Combinations (`wnMixedComb`) -/

/-- Mixed-length `ZMod (p^k)`-linear combination of rows `W i : Wn p (len i) R`, truncating every
row with `k ≤ len i` to length `k` and ignoring rows with `len i < k` (where `v i = 0`). -/
def wnMixedComb {R : Type*} [CommRing R] [CharP R p] {m k : ℕ} {len : Fin m → ℕ}
    (W : ∀ i : Fin m, Wn p (len i) R) (v : Fin m → ZMod (p ^ k)) : Wn p k R :=
  ∑ i : Fin m, if h : k ≤ len i then wnZsmul p k (v i) (TruncatedWittVector.truncate h (W i)) else 0

omit [Fact p.Prime] [CharP L p] [PerfectRing L p] in
private lemma wnMixedComb_zero_vec {R : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
    {m k : ℕ} {len : Fin m → ℕ} (W : ∀ i : Fin m, Wn p (len i) R) :
    wnMixedComb p W (0 : Fin m → ZMod (p ^ k)) = 0 := by
  unfold wnMixedComb
  apply Finset.sum_eq_zero; intro i _
  split_ifs
  · exact wnZsmul_zero p k _
  · rfl

omit [Fact p.Prime] [CharP L p] [PerfectRing L p] in
private lemma wnMixedComb_add {R : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
    {m k : ℕ} {len : Fin m → ℕ} (W : ∀ i : Fin m, Wn p (len i) R)
    (v₁ v₂ : Fin m → ZMod (p ^ k)) :
    wnMixedComb p W (v₁ + v₂) = wnMixedComb p W v₁ + wnMixedComb p W v₂ := by
  unfold wnMixedComb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · exact wnZsmul_add_scalar p k (v₁ i) (v₂ i) _
  · simp

omit [Fact p.Prime] [CharP L p] [PerfectRing L p] in
private lemma wnMixedComb_smul {R : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
    {m k : ℕ} {len : Fin m → ℕ} (W : ∀ i : Fin m, Wn p (len i) R)
    (a : ZMod (p ^ k)) (v : Fin m → ZMod (p ^ k)) :
    wnMixedComb p W (a • v) = wnZsmul p k a (wnMixedComb p W v) := by
  unfold wnMixedComb
  have hpush : wnZsmul p k a (∑ i : Fin m,
      if h : k ≤ len i then wnZsmul p k (v i) (TruncatedWittVector.truncate h (W i)) else 0) =
      ∑ i : Fin m, wnZsmul p k a
        (if h : k ≤ len i then wnZsmul p k (v i) (TruncatedWittVector.truncate h (W i)) else 0) := by
    unfold wnZsmul; exact Finset.smul_sum
  rw [hpush]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [Pi.smul_apply, smul_eq_mul, wnZsmul_mul_scalar]
  · rw [wnZsmul_zero_el]

omit [Fact p.Prime] [CharP L p] [PerfectRing L p] in
private lemma wnMixedComb_map {R S : Type*} [CommRing R] [CommRing S] [CharP R p] [CharP S p]
    [Fact p.Prime] (φ : R →+* S) {m k : ℕ} {len : Fin m → ℕ}
    (W : ∀ i : Fin m, Wn p (len i) R) (v : Fin m → ZMod (p ^ k)) :
    wnMap p k φ (wnMixedComb p W v) =
      wnMixedComb p (fun i => wnMap p (len i) φ (W i)) v := by
  unfold wnMixedComb
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [wnMap_zsmul, wnMap_truncate]
  · exact map_zero _

omit [Fact p.Prime] [CharP L p] [PerfectRing L p] in
private lemma wnMixedComb_wnEq {R : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
    {m k : ℕ} {len : Fin m → ℕ} {X Y : ∀ i : Fin m, Wn p (len i) R}
    (v : Fin m → ZMod (p ^ k))
    (h : ∀ i : Fin m, k ≤ len i → v i ≠ 0 → WnEq p (len i) (X i) (Y i)) :
    WnEq p k (wnMixedComb p X v) (wnMixedComb p Y v) := by
  unfold wnMixedComb
  apply wnEq_sum; intro i _
  split_ifs with hle
  · by_cases hvi : v i = 0
    · rw [hvi, wnZsmul_zero, wnZsmul_zero]; exact wnEq_refl p 0
    · exact wnEq_zsmul p (v i) (wnEq_truncate p hle (h i hle hvi))
  · exact wnEq_refl p 0

omit [Fact p.Prime] [CharP L p] [PerfectRing L p] in
private lemma wnMixedComb_comp_sum {R : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
    {m k r : ℕ} {len : Fin m → ℕ} (W : ∀ i : Fin m, Wn p (len i) R)
    (vs : Fin r → (Fin m → ZMod (p ^ k))) (c : Fin r → ZMod (p ^ k)) :
    wnLinComb p (fun t => wnMixedComb p W (vs t)) c =
      wnMixedComb p W (∑ t : Fin r, c t • vs t) := by
  have hind : ∀ (s : Finset (Fin r)),
      (∑ t ∈ s, wnZsmul p k (c t) (wnMixedComb p W (vs t))) =
        wnMixedComb p W (∑ t ∈ s, c t • vs t) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [wnMixedComb_zero_vec]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, wnMixedComb_add, wnMixedComb_smul]
  exact hind Finset.univ

omit [CharP L p] [PerfectRing L p] in
private lemma coeff_zero_sum {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} (s : Finset ι) (f : ι → Wn p n R) :
    (∑ i ∈ s, f i).coeff ⟨0, hn⟩ = ∑ i ∈ s, (f i).coeff ⟨0, hn⟩ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_zero_add p hn, ih]

omit [PerfectRing L p] in
private lemma wnMixedComb_coeff_zero {m k : ℕ} {len : Fin m → ℕ}
    (hlen : ∀ i : Fin m, 1 ≤ len i) (hk : 1 ≤ k)
    (W : ∀ i : Fin m, Wn p (len i) (Polynomial L))
    (v : Fin m → ZMod p) (hsupp : ∀ i : Fin m, len i < k → v i = 0) :
    (wnMixedComb p W (fun i => liftPn p k (v i))).coeff ⟨0, hk⟩ =
      linComb p (fun i => (W i).coeff ⟨0, hlen i⟩) v := by
  unfold wnMixedComb linComb
  rw [coeff_zero_sum p hk]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hle
  · rw [coeff_zero_wnZsmul_zcast p hk, modPn_liftPn p hk, TruncatedWittVector.coeff_truncate]
    have hzc : (zcast p (v i) : Polynomial L) = Polynomial.C (zcast p (v i) : L) := by
      rw [← ZMod.natCast_zmod_val (v i), zcast_natCast, zcast_natCast, map_natCast]
    rw [hzc]; rfl
  · have hlt : len i < k := Nat.lt_of_not_le hle
    rw [hsupp i hlt, TruncatedWittVector.coeff_zero, zcast_zero, map_zero, zero_mul]

/-! #### 4.2 Length-Flag Shearing over `𝔽_p^m` (`fp_len_flag_shear`) & `ZMod (p^k)` Slice Lifting -/

omit [CharP L p] [PerfectRing L p] in
private theorem fp_len_flag_shear {m : ℕ} (len : Fin m → ℕ) (hlen : ∀ i : Fin m, 1 ≤ len i)
    (M : ℕ) (hM : ∀ i : Fin m, len i ≤ M)
    (V₁ : Submodule (ZMod p) (Fin m → ZMod p)) :
    ∃ (r s : ℕ) (lenY : Fin r → ℕ) (vY : Fin r → (Fin m → ZMod p))
      (lenZ : Fin s → ℕ) (vZ : Fin s → (Fin m → ZMod p)),
      r + s = m ∧
      (∑ t : Fin r, lenY t) + (∑ l : Fin s, lenZ l) = ∑ i : Fin m, len i ∧
      (∀ t : Fin r, 1 ≤ lenY t ∧ lenY t ≤ M ∧ vY t ∈ V₁ ∧ ∀ i : Fin m, len i < lenY t → vY t i = 0) ∧
      (∀ l : Fin s, 1 ≤ lenZ l ∧ lenZ l ≤ M ∧ ∀ i : Fin m, len i ≠ lenZ l → vZ l i = 0) ∧
      (∀ c : Fin r → ZMod p, (∑ t : Fin r, c t • vY t = 0) → c = 0) ∧
      (∀ d : Fin s → ZMod p, (∑ l : Fin s, d l • vZ l) ∈ V₁ → d = 0) ∧
      (∀ (k : ℕ) (w : Fin m → ZMod p), (∀ i : Fin m, len i ≠ k → w i = 0) →
        ∃ (cY : Fin r → ZMod p) (cZ : Fin s → ZMod p),
          (∀ t : Fin r, lenY t ≠ k → cY t = 0) ∧
          (∀ l : Fin s, lenZ l ≠ k → cZ l = 0) ∧
          ∀ i : Fin m, len i = k → w i = (∑ t : Fin r, cY t • vY t + ∑ l : Fin s, cZ l • vZ l) i) := by
  classical
  -- For each `k : Fin M` (representing length `k.1 + 1`), split the slice `I_k = {i | len i = k + 1}`!
  let sliceSet : Fin M → Finset (Fin m) := fun k => Finset.univ.filter fun i => len i = k.1 + 1
  let nk : Fin M → ℕ := fun k => (sliceSet k).card
  let ek : ∀ k : Fin M, sliceSet k ≃ Fin (nk k) := fun k => (sliceSet k).equivFin
  let Uk : ∀ k : Fin M, Submodule (ZMod p) (Fin (nk k) → ZMod p) := fun k =>
    { carrier := { u | ∃ w ∈ V₁, (∀ i : Fin m, len i < k.1 + 1 → w i = 0) ∧
        ∀ j : Fin (nk k), w ((ek k).symm j).1 = u j }
      zero_mem' := ⟨0, V₁.zero_mem, fun _ _ => rfl, fun _ => rfl⟩
      add_mem' := by
        rintro u₁ u₂ ⟨w₁, hw₁, hs₁, he₁⟩ ⟨w₂, hw₂, hs₂, he₂⟩
        refine ⟨w₁ + w₂, V₁.add_mem hw₁ hw₂, fun i hi => by simp [hs₁ i hi, hs₂ i hi], fun j => ?_⟩
        simp [he₁ j, he₂ j]
      smul_mem' := by
        rintro a u ⟨w, hw, hs, he⟩
        refine ⟨a • w, V₁.smul_mem a hw, fun i hi => by simp [hs i hi], fun j => ?_⟩
        simp [he j] }
  have hsplit_k : ∀ k : Fin M,
      ∃ (rk sk : ℕ) (ak : Fin rk → Fin (nk k) → ZMod p) (bk : Fin sk → Fin (nk k) → ZMod p),
        rk + sk = nk k ∧
        (∀ t : Fin rk, ak t ∈ Uk k) ∧
        (∀ c : Fin rk → ZMod p, (∑ t, c t • ak t = 0) → c = 0) ∧
        (∀ d : Fin sk → ZMod p, d ≠ 0 → (∑ l, d l • bk l) ∉ Uk k) ∧
        (∀ u : Fin (nk k) → ZMod p, ∃ c : Fin rk → ZMod p, ∃ d : Fin sk → ZMod p,
          u = ∑ t, c t • ak t + ∑ l, d l • bk l) := by
    intro k
    obtain ⟨rk, sk, ak, bk, hdim, ha_mem, ha_ind, hb_out, hspan, _⟩ := submodule_finBasis_split p (Uk k)
    exact ⟨rk, sk, ak, bk, hdim, ha_mem, ha_ind, hb_out, hspan⟩
  choose rk sk ak bk hdim_k hak_mem hak_ind hbk_out hspan_k using hsplit_k
  -- Lift each `ak k t` to `wY k t ∈ V₁` supported on `{i | k.1 + 1 ≤ len i}`!
  have hlift_k : ∀ (k : Fin M) (t : Fin (rk k)),
      ∃ w : Fin m → ZMod p, w ∈ V₁ ∧ (∀ i : Fin m, len i < k.1 + 1 → w i = 0) ∧
        ∀ j : Fin (nk k), w ((ek k).symm j).1 = ak k t j := fun k t => hak_mem k t
  choose wY hwY_V hwY_supp hwY_proj using hlift_k
  -- Zero-extend each `bk k l` to `wZ k l : Fin m → ZMod p` supported on `sliceSet k`!
  let wZ : ∀ (k : Fin M), Fin (sk k) → (Fin m → ZMod p) := fun k l i =>
    if hi : i ∈ sliceSet k then bk k l (ek k ⟨i, hi⟩) else 0
  have hwZ_supp (k : Fin M) (l : Fin (sk k)) (i : Fin m) (hne : len i ≠ k.1 + 1) : wZ k l i = 0 := by
    dsimp only [wZ]
    have hnot : i ∉ sliceSet k := fun h => hne (Finset.mem_filter.mp h).2
    exact dite_eq_right hnot
  have hwZ_proj (k : Fin M) (l : Fin (sk k)) (j : Fin (nk k)) :
      wZ k l ((ek k).symm j).1 = bk k l j := by
    dsimp only [wZ]
    have hmem : ((ek k).symm j).1 ∈ sliceSet k := ((ek k).symm j).2
    rw [dite_eq_left hmem]
    have hsub : (⟨((ek k).symm j).1, hmem⟩ : sliceSet k) = (ek k).symm j := Subtype.ext rfl
    rw [hsub, Equiv.apply_symm_apply]
  -- Flatten the Sigma types `Σ k : Fin M, Fin (rk k)` and `Σ k : Fin M, Fin (sk k)` via `Fintype.equivFin`!
  let TY := Σ k : Fin M, Fin (rk k)
  let TZ := Σ k : Fin M, Fin (sk k)
  let r := Fintype.card TY
  let s := Fintype.card TZ
  let eY : TY ≃ Fin r := Fintype.equivFin TY
  let eZ : TZ ≃ Fin s := Fintype.equivFin TZ
  let lenY : Fin r → ℕ := fun t => (eY.symm t).1.1 + 1
  let vY : Fin r → (Fin m → ZMod p) := fun t => wY (eY.symm t).1 (eY.symm t).2
  let lenZ : Fin s → ℕ := fun l => (eZ.symm l).1.1 + 1
  let vZ : Fin s → (Fin m → ZMod p) := fun l => wZ (eZ.symm l).1 (eZ.symm l).2
  have hvY_eq (k : Fin M) (t : Fin (rk k)) : vY (eY ⟨k, t⟩) = wY k t := by
    change (fun x : TY => wY x.1 x.2) (eY.symm (eY ⟨k, t⟩)) = wY k t
    rw [Equiv.symm_apply_apply]
  have hvZ_eq (k : Fin M) (l : Fin (sk k)) : vZ (eZ ⟨k, l⟩) = wZ k l := by
    change (fun x : TZ => wZ x.1 x.2) (eZ.symm (eZ ⟨k, l⟩)) = wZ k l
    rw [Equiv.symm_apply_apply]
  have hsum_nk : ∑ k : Fin M, nk k = m := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin M)) sliceSet := by
      intro k₁ _ k₂ _ hne
      change Disjoint (sliceSet k₁) (sliceSet k₂)
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      exact hne (Fin.ext (by omega))
    have hbi : Finset.univ.biUnion sliceSet = (Finset.univ : Finset (Fin m)) := by
      ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, sliceSet, Finset.mem_filter]
      exact ⟨fun _ => trivial, fun _ => ⟨⟨len i - 1, by have := hlen i; have := hM i; omega⟩, by
        have := hlen i; dsimp only; omega⟩⟩
    calc ∑ k : Fin M, nk k = (Finset.univ.biUnion sliceSet).card := (Finset.card_biUnion hdisj).symm
      _ = (Finset.univ : Finset (Fin m)).card := by rw [hbi]
      _ = m := Finset.card_fin m
  have hrs : r + s = m := by
    have hr_eq : r = ∑ k : Fin M, rk k := by
      dsimp only [r, TY]; simp only [Fintype.card_sigma, Fintype.card_fin]
    have hs_eq : s = ∑ k : Fin M, sk k := by
      dsimp only [s, TZ]; simp only [Fintype.card_sigma, Fintype.card_fin]
    rw [hr_eq, hs_eq, ← Finset.sum_add_distrib]
    simp_rw [hdim_k]; exact hsum_nk
  have hsum_len : (∑ t : Fin r, lenY t) + (∑ l : Fin s, lenZ l) = ∑ i : Fin m, len i := by
    have hY_sum : ∑ t : Fin r, lenY t = ∑ k : Fin M, rk k * (k.1 + 1) := by
      rw [Equiv.sum_comp eY.symm (fun x : TY => x.1.1 + 1), Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun k _ => by simp
    have hZ_sum : ∑ l : Fin s, lenZ l = ∑ k : Fin M, sk k * (k.1 + 1) := by
      rw [Equiv.sum_comp eZ.symm (fun x : TZ => x.1.1 + 1), Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun k _ => by simp
    rw [hY_sum, hZ_sum, ← Finset.sum_add_distrib]
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin M)) sliceSet := by
      intro k₁ _ k₂ _ hne
      change Disjoint (sliceSet k₁) (sliceSet k₂)
      rw [Finset.disjoint_left]; intro i hi₁ hi₂
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      exact hne (Fin.ext (by omega))
    have hbi : Finset.univ.biUnion sliceSet = (Finset.univ : Finset (Fin m)) := by
      ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, sliceSet, Finset.mem_filter]
      exact ⟨fun _ => trivial, fun _ => ⟨⟨len i - 1, by have := hlen i; have := hM i; omega⟩, by
        have := hlen i; dsimp only; omega⟩⟩
    calc ∑ k : Fin M, (rk k * (k.1 + 1) + sk k * (k.1 + 1))
        = ∑ k : Fin M, nk k * (k.1 + 1) := by
          refine Finset.sum_congr rfl fun k _ => by rw [← add_mul, hdim_k]
      _ = ∑ k : Fin M, ∑ i ∈ sliceSet k, len i := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have heq : ∑ i ∈ sliceSet k, len i = ∑ _i ∈ sliceSet k, (k.1 + 1) :=
            Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
          rw [heq, Finset.sum_const, smul_eq_mul]
      _ = ∑ i ∈ Finset.univ.biUnion sliceSet, len i := (Finset.sum_biUnion hdisj).symm
      _ = ∑ i : Fin m, len i := by rw [hbi]
  refine ⟨r, s, lenY, vY, lenZ, vZ, hrs, hsum_len, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    exact ⟨Nat.succ_pos _, (eY.symm t).1.2, hwY_V _ _, hwY_supp _ _⟩
  · intro l
    exact ⟨Nat.succ_pos _, (eZ.symm l).1.2, hwZ_supp _ _⟩
  · -- Linear independence of `vY`: pick minimal `k` where `c` is nonzero on slice `k`!
    intro c hc
    by_contra hc_ne
    let activeK : Finset (Fin M) := Finset.univ.filter fun k => ∃ t : Fin (rk k), c (eY ⟨k, t⟩) ≠ 0
    have hact_ne : activeK.Nonempty := by
      have hex : ∃ t : Fin r, c t ≠ 0 := by
        by_contra! hall; exact hc_ne (funext hall)
      rcases hex with ⟨t₀, ht₀⟩
      refine ⟨(eY.symm t₀).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eY.symm t₀).2, ?_⟩⟩
      simpa using ht₀
    obtain ⟨k₀, hk₀_mem, hk₀_min⟩ := Finset.exists_min_image activeK (fun k : Fin M => k.1) hact_ne
    let ck₀ : Fin (rk k₀) → ZMod p := fun t => c (eY ⟨k₀, t⟩)
    have hck₀_zero : ∑ t : Fin (rk k₀), ck₀ t • ak k₀ t = 0 := by
      ext j
      have hj := congrFun hc ((ek k₀).symm j).1
      rw [Finset.sum_apply, ← Equiv.sum_comp eY, Fintype.sum_sigma] at hj
      have hlen_j : len ((ek k₀).symm j).1 = k₀.1 + 1 :=
        (Finset.mem_filter.mp ((ek k₀).symm j).2).2
      rw [Finset.sum_eq_single k₀] at hj
      · simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hvY_eq, hwY_proj, ck₀, Pi.zero_apply] using hj
      · intro k _ hk_ne
        apply Finset.sum_eq_zero; intro t _
        simp only [Pi.smul_apply, smul_eq_mul, hvY_eq]
        by_cases hlt : k.1 < k₀.1
        · have hnot : k ∉ activeK := fun hm => Nat.not_lt.mpr (hk₀_min k hm) hlt
          have h0 : c (eY ⟨k, t⟩) = 0 := by
            by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ k, t, hne⟩)
          rw [h0, zero_mul]
        · have hgt : k₀.1 + 1 < k.1 + 1 := by
            have hne' : k.1 ≠ k₀.1 := fun h => hk_ne (Fin.ext h)
            omega
          rw [hwY_supp k t ((ek k₀).symm j).1 (by omega), mul_zero]
      · intro h; exact absurd (Finset.mem_univ k₀) h
    have hck₀ := hak_ind k₀ ck₀ hck₀_zero
    rcases (Finset.mem_filter.mp hk₀_mem).2 with ⟨t, ht⟩
    exact ht (congrFun hck₀ t)
  · -- Trivial intersection of `span vZ` with `V₁`: pick minimal `k` where `d` is nonzero on slice `k`!
    intro d hd_in
    by_contra hd_ne
    let activeK : Finset (Fin M) := Finset.univ.filter fun k => ∃ l : Fin (sk k), d (eZ ⟨k, l⟩) ≠ 0
    have hact_ne : activeK.Nonempty := by
      have hex : ∃ l : Fin s, d l ≠ 0 := by
        by_contra! hall; exact hd_ne (funext hall)
      rcases hex with ⟨l₀, hl₀⟩
      refine ⟨(eZ.symm l₀).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eZ.symm l₀).2, ?_⟩⟩
      simpa using hl₀
    obtain ⟨k₀, hk₀_mem, hk₀_min⟩ := Finset.exists_min_image activeK (fun k : Fin M => k.1) hact_ne
    let dk₀ : Fin (sk k₀) → ZMod p := fun l => d (eZ ⟨k₀, l⟩)
    have hdk₀_ne : dk₀ ≠ 0 := by
      intro h0
      rcases (Finset.mem_filter.mp hk₀_mem).2 with ⟨l, hl⟩
      exact hl (congrFun h0 l)
    let w := ∑ l : Fin s, d l • vZ l
    have hw_supp : ∀ i : Fin m, len i < k₀.1 + 1 → w i = 0 := by
      intro i hi
      dsimp only [w]
      rw [Finset.sum_apply, ← Equiv.sum_comp eZ, Fintype.sum_sigma]
      apply Finset.sum_eq_zero; intro k _
      apply Finset.sum_eq_zero; intro l _
      simp only [Pi.smul_apply, smul_eq_mul, hvZ_eq]
      by_cases hlt : k.1 < k₀.1
      · have hnot : k ∉ activeK := fun hm => Nat.not_lt.mpr (hk₀_min k hm) hlt
        have h0 : d (eZ ⟨k, l⟩) = 0 := by
          by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ k, l, hne⟩)
        rw [h0, zero_mul]
      · rw [hwZ_supp k l i (by omega), mul_zero]
    have hw_proj : ∀ j : Fin (nk k₀), w ((ek k₀).symm j).1 = (∑ l : Fin (sk k₀), dk₀ l • bk k₀ l) j := by
      intro j
      dsimp only [w]
      rw [Finset.sum_apply, ← Equiv.sum_comp eZ, Fintype.sum_sigma]
      have hlen_j : len ((ek k₀).symm j).1 = k₀.1 + 1 :=
        (Finset.mem_filter.mp ((ek k₀).symm j).2).2
      rw [Finset.sum_eq_single k₀]
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hvZ_eq, hwZ_proj, dk₀]
      · intro k _ hk_ne
        apply Finset.sum_eq_zero; intro l _
        simp only [Pi.smul_apply, smul_eq_mul, hvZ_eq]
        rw [hwZ_supp k l ((ek k₀).symm j).1 (fun heq => hk_ne (Fin.ext (by omega))), mul_zero]
      · intro h; exact absurd (Finset.mem_univ k₀) h
    have hin : (∑ l : Fin (sk k₀), dk₀ l • bk k₀ l) ∈ Uk k₀ :=
      ⟨w, hd_in, hw_supp, hw_proj⟩
    exact hbk_out k₀ dk₀ hdk₀_ne hin
  · -- Spanning on each length-`k` slice!
    intro k w _hw_supp
    by_cases hk_range : 1 ≤ k ∧ k ≤ M
    · let kf : Fin M := ⟨k - 1, by omega⟩
      have hkf_eq : kf.1 + 1 = k := by dsimp [kf]; omega
      let u : Fin (nk kf) → ZMod p := fun j => w ((ek kf).symm j).1
      obtain ⟨c_k, d_k, hu⟩ := hspan_k kf u
      let cY : Fin r → ZMod p := fun t =>
        if h : (eY.symm t).1 = kf then c_k (h ▸ (eY.symm t).2) else 0
      let cZ : Fin s → ZMod p := fun l =>
        if h : (eZ.symm l).1 = kf then d_k (h ▸ (eZ.symm l).2) else 0
      refine ⟨cY, cZ, ?_, ?_, ?_⟩
      · intro t hne
        dsimp only [cY]
        have hne' : (eY.symm t).1 ≠ kf := fun h => hne (by dsimp only [lenY]; rw [h, hkf_eq])
        exact dite_eq_right hne'
      · intro l hne
        dsimp only [cZ]
        have hne' : (eZ.symm l).1 ≠ kf := fun h => hne (by dsimp only [lenZ]; rw [h, hkf_eq])
        exact dite_eq_right hne'
      · intro i hi
        have himem : i ∈ sliceSet kf := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rw [hkf_eq]; exact hi⟩
        let j : Fin (nk kf) := ek kf ⟨i, himem⟩
        have hj_eq : ((ek kf).symm j).1 = i := by
          dsimp only [j]; rw [Equiv.symm_apply_apply]
        have huj := congrFun hu j
        dsimp only [u] at huj
        rw [hj_eq] at huj
        rw [huj]
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        congr 1
        · symm
          rw [← Equiv.sum_comp eY, Fintype.sum_sigma, Finset.sum_eq_single kf]
          · refine Finset.sum_congr rfl fun t _ => ?_
            have hcY_eq : cY (eY ⟨kf, t⟩) = c_k t := by
              dsimp only [cY]; rw [Equiv.symm_apply_apply]; simp
            rw [hcY_eq, hvY_eq, ← hj_eq, hwY_proj]
          · intro k' _ hk'
            apply Finset.sum_eq_zero; intro t _
            have h0 : cY (eY ⟨k', t⟩) = 0 := by
              dsimp only [cY]; rw [Equiv.symm_apply_apply]; exact dite_eq_right hk'
            rw [h0, zero_mul]
          · intro h; exact absurd (Finset.mem_univ kf) h
        · symm
          rw [← Equiv.sum_comp eZ, Fintype.sum_sigma, Finset.sum_eq_single kf]
          · refine Finset.sum_congr rfl fun l _ => ?_
            have hcZ_eq : cZ (eZ ⟨kf, l⟩) = d_k l := by
              dsimp only [cZ]; rw [Equiv.symm_apply_apply]; simp
            rw [hcZ_eq, hvZ_eq, ← hj_eq, hwZ_proj]
          · intro k' _ hk'
            apply Finset.sum_eq_zero; intro l _
            have h0 : cZ (eZ ⟨k', l⟩) = 0 := by
              dsimp only [cZ]; rw [Equiv.symm_apply_apply]; exact dite_eq_right hk'
            rw [h0, zero_mul]
          · intro h; exact absurd (Finset.mem_univ kf) h
    · refine ⟨0, 0, fun _ _ => rfl, fun _ _ => rfl, fun i hi => ?_⟩
      exfalso; exact hk_range ⟨hi ▸ hlen i, hi ▸ hM i⟩

omit [CharP L p] [PerfectRing L p] in
/-- `ZMod (p^k)` Hensel lifting of a slice-spanning family from `𝔽_p` to `ZMod (p^k)`. -/
private lemma zmod_ppow_span_on_slice {m r s k : ℕ} (hk : 1 ≤ k)
    (len : Fin m → ℕ) (lenY : Fin r → ℕ) (vY : Fin r → (Fin m → ZMod p))
    (lenZ : Fin s → ℕ) (vZ : Fin s → (Fin m → ZMod p))
    (hslice : ∀ w : Fin m → ZMod p, (∀ i : Fin m, len i ≠ k → w i = 0) →
      ∃ (cY : Fin r → ZMod p) (cZ : Fin s → ZMod p),
        (∀ t : Fin r, lenY t ≠ k → cY t = 0) ∧
        (∀ l : Fin s, lenZ l ≠ k → cZ l = 0) ∧
        ∀ i : Fin m, len i = k → w i = (∑ t : Fin r, cY t • vY t + ∑ l : Fin s, cZ l • vZ l) i)
    (w : Fin m → ZMod (p ^ k)) :
    ∃ (cY : Fin r → ZMod (p ^ k)) (cZ : Fin s → ZMod (p ^ k)),
      (∀ t : Fin r, lenY t ≠ k → cY t = 0) ∧
      (∀ l : Fin s, lenZ l ≠ k → cZ l = 0) ∧
      ∀ i : Fin m, len i = k →
        w i = (∑ t : Fin r, cY t * liftPn p k (vY t i) + ∑ l : Fin s, cZ l * liftPn p k (vZ l i)) := by
  have : NeZero (p ^ k) := ⟨(pow_pos (Fact.out : p.Prime).pos k).ne'⟩
  have hlift : ∀ d : ℕ, ∃ (cY : Fin r → ZMod (p ^ k)) (cZ : Fin s → ZMod (p ^ k)),
      (∀ t : Fin r, lenY t ≠ k → cY t = 0) ∧
      (∀ l : Fin s, lenZ l ≠ k → cZ l = 0) ∧
      ∀ i : Fin m, len i = k →
        ∃ q : ZMod (p ^ k),
          w i - (∑ t : Fin r, cY t * liftPn p k (vY t i) + ∑ l : Fin s, cZ l * liftPn p k (vZ l i)) =
            (p : ZMod (p ^ k)) ^ d * q := by
    intro d
    induction d with
    | zero =>
      exact ⟨0, 0, fun _ _ => rfl, fun _ _ => rfl, fun i _ => ⟨w i, by simp⟩⟩
    | succ d ih =>
      obtain ⟨cY₀, cZ₀, hY₀, hZ₀, hq⟩ := ih
      let q_fn : Fin m → ZMod (p ^ k) := fun i =>
        if hi : len i = k then Classical.choose (hq i hi) else 0
      have hq_spec (i : Fin m) (hi : len i = k) :
          w i - (∑ t : Fin r, cY₀ t * liftPn p k (vY t i) + ∑ l : Fin s, cZ₀ l * liftPn p k (vZ l i)) =
            (p : ZMod (p ^ k)) ^ d * q_fn i := by
        dsimp only [q_fn]; rw [dite_eq_left hi]; exact Classical.choose_spec (hq i hi)
      let rem : Fin m → ZMod p := fun i => if len i = k then modPn p hk (q_fn i) else 0
      obtain ⟨αY, αZ, hαY, hαZ, hrem⟩ := hslice rem (fun i hne => ite_eq_right hne)
      refine ⟨fun t => cY₀ t + (p : ZMod (p ^ k)) ^ d * liftPn p k (αY t),
        fun l => cZ₀ l + (p : ZMod (p ^ k)) ^ d * liftPn p k (αZ l),
        fun t hne => by dsimp only; rw [hY₀ t hne, hαY t hne]; simp [liftPn],
        fun l hne => by dsimp only; rw [hZ₀ l hne, hαZ l hne]; simp [liftPn], fun i hi => ?_⟩
      set S_step : ZMod (p ^ k) :=
        ∑ t : Fin r, liftPn p k (αY t) * liftPn p k (vY t i) +
        ∑ l : Fin s, liftPn p k (αZ l) * liftPn p k (vZ l i)
      have hmod_eq : modPn p hk (q_fn i - S_step) = 0 := by
        rw [map_sub, sub_eq_zero]
        have hr := hrem i hi
        dsimp only [rem] at hr
        rw [ite_eq_left hi] at hr
        rw [hr]
        dsimp only [S_step]
        rw [map_add, map_sum, map_sum]
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_mul, modPn_liftPn p hk]
      have hdvd_p : (p : ZMod (p ^ k)) ∣ (q_fn i - S_step) := by
        rw [show (p : ZMod (p ^ k)) = (p : ZMod (p ^ k)) ^ 1 by rw [pow_one],
          zmod_ppow_dvd_iff p hk, pow_one]
        have hval : modPn p hk ((q_fn i - S_step).val : ZMod (p ^ k)) = 0 := by
          rwa [ZMod.natCast_zmod_val]
        rw [map_natCast] at hval
        exact (ZMod.natCast_eq_zero_iff _ p).mp hval
      rcases hdvd_p with ⟨z, hz⟩
      refine ⟨z, ?_⟩
      have hexp :
          (∑ t : Fin r, (cY₀ t + (p : ZMod (p ^ k)) ^ d * liftPn p k (αY t)) * liftPn p k (vY t i) +
            ∑ l : Fin s, (cZ₀ l + (p : ZMod (p ^ k)) ^ d * liftPn p k (αZ l)) * liftPn p k (vZ l i)) =
          (∑ t : Fin r, cY₀ t * liftPn p k (vY t i) + ∑ l : Fin s, cZ₀ l * liftPn p k (vZ l i)) +
            (p : ZMod (p ^ k)) ^ d * S_step := by
        dsimp only [S_step]
        simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, mul_add]
        ring
      rw [hexp, ← sub_sub, hq_spec i hi, ← mul_sub, hz, pow_succ, mul_assoc]
  obtain ⟨cY, cZ, hY, hZ, hq⟩ := hlift k
  refine ⟨cY, cZ, hY, hZ, fun i hi => ?_⟩
  rcases hq i hi with ⟨q, hqi⟩
  have hpk : (p : ZMod (p ^ k)) ^ k = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [hpk, zero_mul] at hqi
  exact sub_eq_zero.mp hqi

/-! #### 4.3 Exact Length-`k` Demotion Bridge to `w2SecondaryPoly` (`wnDemote`) -/

/-- Demote a length-`k` (`k ≥ 2`) polynomial Witt vector `Y(X)` at center `z₁ : L` to a
length-`(k - 1)` polynomial Witt vector `wnDemote p hk Y z₁` vanishing at `0`! -/
def wnDemote {k : ℕ} (hk : 2 ≤ k) (Y : Wn p k (Polynomial L)) (z₁ : L) :
    Wn p (k - 1) (Polynomial L) :=
  wnTail p (by omega : 1 ≤ k)
    (wnReduceStep p 0 (by omega : 0 < k)
      (wnShift p Y z₁ - wnConst p (wnEval p Y z₁)))

theorem wnDemote_eval_zero {k : ℕ} (hk : 2 ≤ k) (Y : Wn p k (Polynomial L)) (z₁ : L) :
    wnEval p (wnDemote p hk Y z₁) 0 = 0 := by
  have hΔ0 : wnEval p (wnShift p Y z₁ - wnConst p (wnEval p Y z₁)) 0 = 0 := by
    unfold wnEval; rw [map_sub]
    change wnEval p (wnShift p Y z₁) 0 - wnEval p (wnConst p (wnEval p Y z₁)) 0 = 0
    rw [wnEval_shift, add_zero, wnEval_const, sub_self]
  have hR0 := wnReduceStep_eval_zero p (by omega : 0 < k) hΔ0
  ext j
  rw [coeff_wnEval, TruncatedWittVector.coeff_zero]
  dsimp only [wnDemote]
  rw [coeff_wnTail]
  have h := congrArg (fun z => z.coeff ⟨j.1 + 1, by omega⟩) hR0
  simpa only [coeff_wnEval, TruncatedWittVector.coeff_zero] using h

/-- **Exact Bridge to Wave 3 (`wnDemote_coeff_zero_eq_w2SecondaryPoly`):**
The `0`-th coordinate of the demoted length-`(k - 1)` Witt vector `wnDemote p hk Y z₁` is
**IDENTICALLY EQUAL** to `PerfectWittLengthTwo.w2SecondaryPoly p (w2Shift (toW2 (truncate₂ Y)) z₁)`! -/
theorem wnDemote_coeff_zero_eq_w2SecondaryPoly {k : ℕ} (hk : 2 ≤ k)
    (Y : Wn p k (Polynomial L)) (z₁ : L) :
    (wnDemote p hk Y z₁).coeff ⟨0, by omega⟩ =
      w2SecondaryPoly p (w2Shift (toW2 p (TruncatedWittVector.truncate hk Y)) z₁) := by
  set ΔY : Wn p k (Polynomial L) := wnShift p Y z₁ - wnConst p (wnEval p Y z₁)
  have hv0 : wnVShift p (Nat.zero_le k) (wnTeich p (k - 0) (asReduceU p (ΔY.coeff ⟨0, by omega⟩))) =
      wnTeich p k (asReduceU p (ΔY.coeff ⟨0, by omega⟩)) := by
    apply TruncatedWittVector.ext; intro i
    rw [coeff_wnVShift, dite_eq_left (Nat.zero_le i.1), coeff_wnTeich, coeff_wnTeich]
    simp
  have htr_red : TruncatedWittVector.truncate hk (wnReduceStep p 0 (by omega : 0 < k) ΔY) =
      TruncatedWittVector.truncate hk ΔY -
        wnWp p 2 (wnTeich p 2 (asReduceU p ((TruncatedWittVector.truncate hk ΔY).coeff 0))) := by
    unfold wnReduceStep
    rw [hv0, map_sub, wnWp_truncate, truncate_wnTeich]
    congr 3
    rw [TruncatedWittVector.coeff_truncate]; rfl
  have htoW2_Δ : toW2 p (TruncatedWittVector.truncate hk ΔY) =
      w2Sub p (w2Shift (toW2 p (TruncatedWittVector.truncate hk Y)) z₁)
        (Polynomial.C ((w2Shift (toW2 p (TruncatedWittVector.truncate hk Y)) z₁).1.eval 0),
         Polynomial.C ((w2Shift (toW2 p (TruncatedWittVector.truncate hk Y)) z₁).2.eval 0)) := by
    dsimp only [ΔY]
    rw [map_sub, toW2_sub]
    congr 1
    · apply Prod.ext <;>
        simp [toW2, w2Shift, TruncatedWittVector.coeff_truncate]
    · apply Prod.ext <;>
        simp [toW2, w2Shift, TruncatedWittVector.coeff_truncate, shiftPoly_eval]
  have hstep : toW2 p (TruncatedWittVector.truncate hk (wnReduceStep p 0 (by omega : 0 < k) ΔY)) =
      w2ReduceFst p (toW2 p (TruncatedWittVector.truncate hk ΔY)) := by
    rw [htr_red, toW2_sub, toW2_wp, toW2_teich]
    set w := toW2 p (TruncatedWittVector.truncate hk ΔY)
    have hw1 : (TruncatedWittVector.truncate hk ΔY).coeff 0 = w.1 := rfl
    have hw_sub : w2Sub p w (w2ReduceFst p w) = w2Wp p (asReduceU p w.1, 0) := by
      apply w2Add_right_cancel p (z := w2ReduceFst p w)
      rw [w2Sub_add_cancel, w2Wp_eq, wp_zero, zero_sub]
      dsimp only [w2ReduceFst, w2Add]
      apply Prod.ext
      · rw [wp_asReduceU]; ring
      · rw [wittS1_comm p (wp p (asReduceU p w.1)) (asReduce p w.1)]; ring
    apply w2Add_right_cancel p (z := w2Wp p (asReduceU p w.1, 0))
    rw [hw1, w2Sub_add_cancel, ← hw_sub, w2Add_comm, w2Sub_add_cancel]
  have hcoeff1 : (wnDemote p hk Y z₁).coeff ⟨0, by omega⟩ =
      (toW2 p (TruncatedWittVector.truncate hk (wnReduceStep p 0 (by omega : 0 < k) ΔY))).2 := by
    dsimp only [wnDemote, toW2]
    rw [coeff_wnTail, TruncatedWittVector.coeff_truncate]; rfl
  rw [hcoeff1, hstep, htoW2_Δ]
  rfl

/-- **Exact Demotion Evaluation Equivalence (`wnSub_zero_eq_VShift_demote`):**
When `shiftPoly (Y_0) z₁` is `W_1`-collapsed at `σ₁` and `HasValGt v δ σ₁`, we have
`Y(z₁ + δ) - Y(z₁) ≡_{℘_k} V(wnDemote(Y, z₁)(δ))` with ZERO higher-order error! -/
theorem wnSub_zero_eq_VShift_demote
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    {k : ℕ} (hk : 2 ≤ k) {Y : Wn p k (Polynomial L)} {z₁ δ : L} {σ₁ : ℝ}
    (hcol : IsCollapsedAt v p (shiftPoly (Y.coeff ⟨0, by omega⟩) z₁) σ₁)
    (hδ : HasValGt v δ σ₁) :
    WnEq p k (wnEval p Y (z₁ + δ) - wnEval p Y z₁)
      (wnVShift p (by omega : 1 ≤ k) (wnEval p (wnDemote p hk Y z₁) δ)) := by
  set ΔY : Wn p k (Polynomial L) := wnShift p Y z₁ - wnConst p (wnEval p Y z₁)
  set R : Wn p k (Polynomial L) := wnReduceStep p 0 (by omega : 0 < k) ΔY
  have hev_Δ : wnEval p ΔY δ = wnEval p Y (z₁ + δ) - wnEval p Y z₁ := by
    dsimp only [ΔY]; unfold wnEval; rw [map_sub]
    exact congrArg₂ (· - ·) (wnEval_shift p Y z₁ δ) (wnEval_const p (wnEval p Y z₁) δ)
  have hΔ_R : WnEq p k (wnEval p ΔY δ) (wnEval p R δ) := by
    obtain ⟨U, _, hU⟩ := wnReduceStep_sub_inWnWP p (by omega : 0 < k) ΔY
    exact wnEq_map p (Polynomial.evalRingHom δ) ⟨U, hU.symm⟩
  have hR0_eq : R.coeff ⟨0, by omega⟩ = asReduce p (ΔY.coeff ⟨0, by omega⟩) :=
    wnReduceStep_coeff_eq p (by omega : 0 < k) ΔY
  have hΔ0_coeff : ΔY.coeff ⟨0, by omega⟩ =
      shiftPoly (Y.coeff ⟨0, by omega⟩) z₁ - Polynomial.C ((Y.coeff ⟨0, by omega⟩).eval z₁) := by
    dsimp only [ΔY]
    rw [coeff_zero_sub p (by omega : 1 ≤ k), coeff_wnShift, coeff_wnConst, coeff_wnEval]
  have hΔ0_zero : (ΔY.coeff ⟨0, by omega⟩).coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hΔ0_coeff, Polynomial.eval_sub, shiftPoly_eval,
      add_zero, Polynomial.eval_C, sub_self]
  have hΔ0_col : IsCollapsedAt v p (ΔY.coeff ⟨0, by omega⟩) σ₁ := by
    intro j hj hnd
    have hj0 : j ≠ 0 := by omega
    rw [hΔ0_coeff, asReduce_sub, Polynomial.coeff_sub,
      show asReduce p (Polynomial.C ((Y.coeff ⟨0, by omega⟩).eval z₁)) =
          Polynomial.C ((Y.coeff ⟨0, by omega⟩).eval z₁) by
        rw [← Polynomial.monomial_zero_left, asReduce_monomial, splitP_zero, frobInv_zero],
      Polynomial.coeff_C, ite_eq_right_iff.mpr fun h => absurd h hj0, sub_zero]
    exact hcol j hj hnd
  have hR0_ge : ∀ j : ℕ, HasValGe v ((R.coeff ⟨0, by omega⟩).coeff j) (-(j : ℝ) * σ₁) := by
    rw [hR0_eq]; exact asReduce_all_ge_of_collapsed v p hΔ0_zero hΔ0_col
  have hR0_c0 : (R.coeff ⟨0, by omega⟩).coeff 0 = 0 := by
    rw [hR0_eq, asReduce_coeff_zero, hΔ0_zero]
  have hval_lt : v ((wnEval p R δ).coeff ⟨0, by omega⟩) < 1 := by
    rw [coeff_wnEval, val_lt_one_iff_hasValGt_zero, Polynomial.eval_eq_sum]
    unfold Polynomial.sum
    apply hasValGt_sum; intro j _
    dsimp only
    by_cases hj0 : j = 0
    · subst hj0; rw [hR0_c0, zero_mul]; exact hasValGt_zero v _
    · have hpow := hasValGt_pow v hδ (Nat.pos_of_ne_zero hj0)
      have hmul := hasValGt_mul_of_ge_gt v (hR0_ge j) hpow
      apply hasValGt_mono v _ hmul
      linarith
  have hV_eq := wnEq_VShift_tail_of_init_lt_one p v hHensel (by omega : 1 ≤ k) (x := wnEval p R δ)
    (fun i hi => by
      have hi0 : i = ⟨0, by omega⟩ := Fin.ext (show i.1 = 0 by omega)
      rw [hi0]; exact hval_lt)
  have htail_eq : wnTail p (by omega : 1 ≤ k) (wnEval p R δ) = wnEval p (wnDemote p hk Y z₁) δ := by
    ext j; simp [wnDemote, R, ΔY]
  rw [htail_eq] at hV_eq
  rw [← hev_Δ]
  exact wnEq_trans p hΔ_R hV_eq

omit [PerfectRing L p] in
/-- Exact lifting of a `0`-th coordinate `ASEq` into a `V`-shifted `WnEq` target! -/
private lemma exists_wnVShift_eq_of_asEq_zero {k : ℕ} (hk : 1 ≤ k) {x y : Wn p k L}
    (h : ASEq p (x.coeff ⟨0, hk⟩) (y.coeff ⟨0, hk⟩)) :
    ∃ η : Wn p (k - 1) L, WnEq p k (x - y) (wnVShift p hk η) := by
  rw [← wn_exact_seq_truncate p hk]
  rw [inWnWP_one_iff]
  rw [TruncatedWittVector.coeff_truncate]
  change InWP p ((x - y).coeff ⟨0, hk⟩)
  rw [coeff_zero_sub p hk]
  exact h

/-! #### 4.4 Reusable Block-1 Helpers (Mirroring `PerfectWittLengthTwo` Private Lemmas) -/

private theorem wn_solve_hom_block1
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {k D K₁ : ℕ} {τ₁ ε η₀ : ℝ}
    (g₁ : Fin k → Polynomial L) (β₁ : Fin k → L)
    (hg₁_0 : ∀ i : Fin k, (g₁ i).eval 0 = 0)
    (hdeg : ∀ i : Fin k, (g₁ i).natDegree ≤ D)
    (hK₁_ge1 : 1 ≤ K₁) (hK₁_nd : ¬ p ∣ K₁)
    (hcol : ∀ i : Fin k, IsCollapsedAt v p (g₁ i) τ₁)
    (hhigh : ∀ i : Fin k, ∀ j : ℕ, K₁ < j → ¬ p ∣ j →
      HasValGe v ((asReduce p (g₁ i)).coeff j) (-(j : ℝ) * τ₁ + η₀))
    (ha_hom : ∀ c : Fin k → ZMod p, c ≠ 0 →
      (∑ i : Fin k, zcast p (c i) * (asReduce p (g₁ i)).coeff K₁) ≠ 0 ∧
      addVal v (∑ i : Fin k, zcast p (c i) * (asReduce p (g₁ i)).coeff K₁) = -(K₁ : ℝ) * τ₁)
    {z_base : L} (hz_base_ne : z_base ≠ 0) (hz_base_hi : addVal v z_base < τ₁)
    (hε_eq : ε = τ₁ - addVal v z_base) (hε_η : (D : ℝ) * ε < η₀ / 2) :
    ∃ z₁ : L, z₁ ≠ 0 ∧ τ₁ - ε ≤ addVal v z₁ ∧ addVal v z₁ < τ₁ ∧
      ∀ i : Fin k, ASEq p ((g₁ i).eval z₁) (β₁ i) := by
  classical
  have hε_pos : 0 < ε := by rw [hε_eq]; exact sub_pos.mpr hz_base_hi
  let a_top : Fin k → L := fun i => (asReduce p (g₁ i)).coeff K₁
  by_cases hK1_eq : K₁ = 1
  · have hind_top : ∀ c : Fin k → ZMod p, c ≠ 0 →
        ¬ HasValGe v (∑ i : Fin k, zcast p (c i) * a_top i) (-(τ₁ - ε / 2)) := by
      intro c hc hge
      obtain ⟨hne_c, hval_c⟩ := ha_hom c hc
      have hval := hge.resolve_left hne_c
      rw [hval_c, hK1_eq] at hval; simp at hval; linarith
    obtain ⟨Z₀, hZ₀_gt, hZ₀_eq⟩ :=
      linear_open_ball_surjective v p hNontriv a_top (τ₁ - ε / 2) hind_top β₁
    have hha_hom1 : ∀ c : Fin k → ZMod p, c ≠ 0 →
        (∑ i : Fin k, zcast p (c i) * a_top i) ≠ 0 ∧
        addVal v (∑ i : Fin k, zcast p (c i) * a_top i) = -τ₁ := by
      intro c hc; obtain ⟨h1, h2⟩ := ha_hom c hc
      dsimp only [a_top]; rw [hK1_eq] at h1 h2 ⊢; exact ⟨h1, by simpa using h2⟩
    have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k :=
      pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) k
    obtain ⟨u_ker, hu_ne, hu_lo, hu_hi⟩ :=
      exists_addVal_between v p hNontriv
        (show τ₁ - ε / (2 * (p : ℝ) ^ k) < τ₁ by
          have : 0 < ε / (2 * (p : ℝ) ^ k) := div_pos hε_pos (by linarith)
          linarith)
    obtain ⟨w, hw_ne, hw_val, hw_ann⟩ :=
      kernel_perturbation_exact_val v p a_top τ₁ hha_hom1 hu_ne hu_hi
    have hw_lo : τ₁ - ε / 2 < addVal v w := by
      have h1 : (p : ℝ) ^ k * (τ₁ - addVal v u_ker) < ε / 2 := by
        have hlt : τ₁ - addVal v u_ker < ε / (2 * (p : ℝ) ^ k) := by linarith
        have hmul := (lt_div_iff₀ (show (0 : ℝ) < 2 * (p : ℝ) ^ k by linarith)).mp hlt
        linarith
      linarith
    have hw_hi : addVal v w < τ₁ := by
      have hpos : 0 < (p : ℝ) ^ k * (τ₁ - addVal v u_ker) := mul_pos hpk_pos (sub_pos.mpr hu_hi)
      linarith
    have hex_z1 : ∃ z₁ : L, z₁ ≠ 0 ∧ τ₁ - ε ≤ addVal v z₁ ∧ addVal v z₁ < τ₁ ∧
        ∀ i : Fin k, ASEq p (a_top i * z₁) (β₁ i) := by
      by_cases hZ0_ok : Z₀ ≠ 0 ∧ addVal v Z₀ < τ₁
      · refine ⟨Z₀, hZ0_ok.1, ?_, hZ0_ok.2, hZ₀_eq⟩
        have := hZ₀_gt.resolve_left hZ0_ok.1; linarith
      · have hZ0_gt_w : HasValGt v Z₀ (addVal v w) := by
          by_cases hZ0_ne : Z₀ = 0
          · exact Or.inl hZ0_ne
          · right
            have hge : τ₁ ≤ addVal v Z₀ := by
              by_contra! hlt; exact hZ0_ok ⟨hZ0_ne, hlt⟩
            linarith
        obtain ⟨hz1_ne, hz1_val⟩ := addVal_add_eq_of_hasValGt v hw_ne hZ0_gt_w
        refine ⟨w + Z₀, hz1_ne, by linarith, by linarith, fun i => ?_⟩
        rw [mul_add]
        have hw_as : ASEq p (a_top i * w) 0 := by simpa [ASEq] using hw_ann i
        simpa using asEq_add p hw_as (hZ₀_eq i)
    obtain ⟨z₁, hz₁_ne, hz₁_lo, hz₁_hi, hz₁_lin⟩ := hex_z1
    refine ⟨z₁, hz₁_ne, hz₁_lo, hz₁_hi, fun i => ?_⟩
    apply asEq_trans p (asReduce_eval_asEq p (g₁ i) z₁)
    set ri := asReduce p (g₁ i)
    have hri0 : ri.coeff 0 = 0 := by
      dsimp only [ri]; rw [asReduce_coeff_zero, Polynomial.coeff_zero_eq_eval_zero, hg₁_0 i]
    have hlin_part : ASEq p (ri.eval z₁) (a_top i * z₁) := by
      have hdiff : ri.eval z₁ - a_top i * z₁ =
          ∑ e ∈ ri.support.filter (fun e => 2 ≤ e), ri.coeff e * z₁ ^ e := by
        rw [Polynomial.eval_eq_sum]; unfold Polynomial.sum
        have hsplit : ri.support = (ri.support.filter (fun e => e < 2)) ∪
            (ri.support.filter (fun e => 2 ≤ e)) := by
          ext e; simp only [Finset.mem_union, Finset.mem_filter]; constructor
          · intro he; by_cases h2 : e < 2 <;> [exact Or.inl ⟨he, h2⟩; exact Or.inr ⟨he, by omega⟩]
          · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
        have hdisj : Disjoint (ri.support.filter (fun e => e < 2)) (ri.support.filter (fun e => 2 ≤ e)) := by
          rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
        conv_lhs => rw [hsplit, Finset.sum_union hdisj]
        have hsmall : ∑ e ∈ ri.support.filter (fun e => e < 2), ri.coeff e * z₁ ^ e =
            ri.coeff 0 * z₁ ^ 0 + ri.coeff 1 * z₁ ^ 1 := by
          have hsub : ri.support.filter (fun e => e < 2) ⊆ {0, 1} := by
            intro e he; simp only [Finset.mem_insert, Finset.mem_singleton]
            have := (Finset.mem_filter.mp he).2; omega
          rw [Finset.sum_subset hsub]
          · rw [Finset.sum_pair (by decide)]
          · intro n hn hnot
            have hc : ri.coeff n = 0 := by
              by_contra hne; apply hnot
              refine Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hne, ?_⟩
              simp at *; omega
            simp [hc]
        rw [hsmall, hri0, zero_mul, zero_add]
        have ha1 : ri.coeff 1 = a_top i := by dsimp only [a_top, ri]; rw [← hK1_eq]
        rw [ha1]; ring
      rw [ASEq, hdiff]; apply hHensel; rw [val_lt_one_iff_hasValGt_zero]
      apply hasValGt_sum; intro e he
      have he_mem := (Finset.mem_filter.mp he).1
      have he2 : 2 ≤ e := (Finset.mem_filter.mp he).2
      by_cases hd : p ∣ e
      · rw [asReduce_coeff_dvd p (g₁ i) (by omega) hd, zero_mul]; exact hasValGt_zero v _
      · have hge := hhigh i e (by omega) hd
        have hpow := hasValGe_pow v (Or.inr hz₁_lo : HasValGe v z₁ (τ₁ - ε)) e
        apply hasValGe_imp_hasValGt v _ (hasValGe_mul v hge hpow)
        have heD : e ≤ D := (Polynomial.le_natDegree_of_mem_supp e he_mem).trans
          ((asReduce_natDegree_le p _).trans (hdeg i))
        have heDr : (e : ℝ) ≤ (D : ℝ) := by exact_mod_cast heD
        nlinarith
    exact asEq_trans p hlin_part (hz₁_lin i)
  · have hK1_ge2 : 2 ≤ K₁ := by omega
    let σ_lin : ℝ := τ₁ + ((K₁ : ℝ) - 3 / 2) * ε
    let a_lin : Fin k → L := fun i => (K₁ : L) * a_top i * z_base ^ (K₁ - 1)
    have hK₁L_ne : (K₁ : L) ≠ 0 := by
      intro hz; rw [← zcast_natCast p K₁] at hz
      have h0 : (K₁ : ZMod p) = 0 := (ZMod.castHom (dvd_refl p) L).injective (by simpa [zcast] using hz)
      exact hK₁_nd ((ZMod.natCast_eq_zero_iff K₁ p).mp h0)
    have hind_lin : ∀ c : Fin k → ZMod p, c ≠ 0 →
        ¬ HasValGe v (∑ i : Fin k, zcast p (c i) * a_lin i) (-σ_lin) := by
      intro c hc hge
      have hfac : ∑ i : Fin k, zcast p (c i) * a_lin i =
          (K₁ : L) * (∑ i : Fin k, zcast p (c i) * a_top i) * z_base ^ (K₁ - 1) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by dsimp only [a_lin]; ring
      rw [hfac] at hge
      obtain ⟨hne_c, hval_c⟩ := ha_hom c hc
      have hprod_ne := mul_ne_zero (mul_ne_zero hK₁L_ne hne_c) (pow_ne_zero (K₁ - 1) hz_base_ne)
      have hval := hge.resolve_left hprod_ne
      rw [addVal_mul v (mul_ne_zero hK₁L_ne hne_c) (pow_ne_zero _ hz_base_ne),
        addVal_mul v hK₁L_ne hne_c, addVal_natCast_of_not_dvd v p hK₁_nd, hval_c,
        addVal_pow v hz_base_ne (K₁ - 1), Nat.cast_sub hK₁_ge1] at hval
      dsimp only [σ_lin] at hval; push_cast at hval
      rw [show addVal v z_base = τ₁ - ε by linarith] at hval; nlinarith
    let adj : Fin k → L := fun i => β₁ i - (g₁ i).eval z_base
    obtain ⟨δ₁, hδ₁_gt, hδ₁_eq⟩ :=
      linear_open_ball_surjective v p hNontriv a_lin σ_lin hind_lin adj
    have hσ_gt_zb : addVal v z_base < σ_lin := by
      have hK2r : (2 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK1_ge2
      dsimp only [σ_lin]; nlinarith
    obtain ⟨hz₁_ne, hz₁_val⟩ :=
      addVal_add_eq_of_hasValGt v hz_base_ne (hasValGt_mono v hσ_gt_zb.le hδ₁_gt)
    refine ⟨z_base + δ₁, hz₁_ne, by rw [hz₁_val]; linarith, by rw [hz₁_val]; exact hz_base_hi, fun i => ?_⟩
    have hD_nn : (0 : ℝ) ≤ (D : ℝ) * ε := mul_nonneg (Nat.cast_nonneg D) hε_pos.le
    have hlin := eval_shift_linearize_asEq v p hHensel (hdeg i) hK1_ge2 hε_pos
      (by linarith) (hcol i) (hhigh i) hz_base_ne (by linarith) hδ₁_gt
    apply asEq_trans p hlin
    have h2 := asEq_add p (asEq_refl p ((g₁ i).eval z_base)) (hδ₁_eq i)
    simpa [adj, a_lin, a_top] using h2

private lemma wn_exists_eps_safe_for_reduced_family {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : ι → Polynomial L) (hred : ∀ t : ι, asReduce p (P t) = P t)
    (τ₁ : ℝ) (K₁ : ℕ) :
    ∃ ε_safe : ℝ, 0 < ε_safe ∧
      ∀ t : ι, ∀ ε' : ℝ, 0 < ε' → ε' < ε_safe →
        (∀ me ∈ shiftCoeff1Pairs p (P t),
          (addVal v ((P t).coeff me.1) + ((me.1 - p ^ me.2 : ℕ) : ℝ) * τ₁) / (p : ℝ) ^ me.2 -
            ((me.1 : ℝ) / (p : ℝ) ^ me.2 - 1) * ε' ≠ -τ₁ - ((p : ℝ) * (K₁ : ℝ) - 1) * ε') ∧
        (∀ me₁ ∈ shiftCoeff1Pairs p (P t), ∀ me₂ ∈ shiftCoeff1Pairs p (P t), me₁ ≠ me₂ →
          (addVal v ((P t).coeff me₁.1) + ((me₁.1 - p ^ me₁.2 : ℕ) : ℝ) * τ₁) / (p : ℝ) ^ me₁.2 -
            ((me₁.1 : ℝ) / (p : ℝ) ^ me₁.2 - 1) * ε' ≠
          (addVal v ((P t).coeff me₂.1) + ((me₂.1 - p ^ me₂.2 : ℕ) : ℝ) * τ₁) / (p : ℝ) ^ me₂.2 -
            ((me₂.1 : ℝ) / (p : ℝ) ^ me₂.2 - 1) * ε') := by
  classical
  have hsingle : ∀ t : ι, ∃ ε_t : ℝ, 0 < ε_t ∧
      ∀ ε' : ℝ, 0 < ε' → ε' < ε_t →
        (∀ me ∈ shiftCoeff1Pairs p (P t),
          (addVal v ((P t).coeff me.1) + ((me.1 - p ^ me.2 : ℕ) : ℝ) * τ₁) / (p : ℝ) ^ me.2 -
            ((me.1 : ℝ) / (p : ℝ) ^ me.2 - 1) * ε' ≠ -τ₁ - ((p : ℝ) * (K₁ : ℝ) - 1) * ε') ∧
        (∀ me₁ ∈ shiftCoeff1Pairs p (P t), ∀ me₂ ∈ shiftCoeff1Pairs p (P t), me₁ ≠ me₂ →
          (addVal v ((P t).coeff me₁.1) + ((me₁.1 - p ^ me₁.2 : ℕ) : ℝ) * τ₁) / (p : ℝ) ^ me₁.2 -
            ((me₁.1 : ℝ) / (p : ℝ) ^ me₁.2 - 1) * ε' ≠
          (addVal v ((P t).coeff me₂.1) + ((me₂.1 - p ^ me₂.2 : ℕ) : ℝ) * τ₁) / (p : ℝ) ^ me₂.2 -
            ((me₂.1 : ℝ) / (p : ℝ) ^ me₂.2 - 1) * ε') := by
    intro t
    let L_set : Finset (Option (ℕ × ℕ)) := insert none ((shiftCoeff1Pairs p (P t)).image some)
    let a_line : Option (ℕ × ℕ) → ℝ
      | none => -τ₁
      | some me => (addVal v ((P t).coeff me.1) + ((me.1 - p ^ me.2 : ℕ) : ℝ) * τ₁) / (p : ℝ) ^ me.2
    let b_line : Option (ℕ × ℕ) → ℝ
      | none => (p : ℝ) * (K₁ : ℝ) - 1
      | some me => (me.1 : ℝ) / (p : ℝ) ^ me.2 - 1
    have hnd_of (me : ℕ × ℕ) (hme : me ∈ shiftCoeff1Pairs p (P t)) : ¬ p ∣ me.1 := by
      have hf := Finset.mem_filter.mp hme
      have hm := Finset.mem_erase.mp (Finset.mem_product.mp hf.1).1
      intro hd
      have h0 : (P t).coeff me.1 = 0 := by rw [← hred t]; exact asReduce_coeff_dvd p _ hm.1 hd
      exact Polynomial.mem_support_iff.mp hm.2 h0
    have hslope : ∀ x ∈ L_set, ∀ y ∈ L_set, x ≠ y → b_line x ≠ b_line y := by
      intro x hx y hy hxy
      cases x with
      | none =>
        cases y with
        | none => exact absurd rfl hxy
        | some me₂ =>
          have hme₂ : me₂ ∈ shiftCoeff1Pairs p (P t) := by
            rcases Finset.mem_insert.mp hy with h | h
            · exact absurd h (by simp)
            · rcases Finset.mem_image.mp h with ⟨z, hz, hzeq⟩; cases hzeq; exact hz
          exact (shiftCoeff1_slope_ne_wittCarry p (hnd_of me₂ hme₂)).symm
      | some me₁ =>
        have hme₁ : me₁ ∈ shiftCoeff1Pairs p (P t) := by
          rcases Finset.mem_insert.mp hx with h | h
          · exact absurd h (by simp)
          · rcases Finset.mem_image.mp h with ⟨z, hz, hzeq⟩; cases hzeq; exact hz
        cases y with
        | none => exact shiftCoeff1_slope_ne_wittCarry p (hnd_of me₁ hme₁)
        | some me₂ =>
          have hme₂ : me₂ ∈ shiftCoeff1Pairs p (P t) := by
            rcases Finset.mem_insert.mp hy with h | h
            · exact absurd h (by simp)
            · rcases Finset.mem_image.mp h with ⟨z, hz, hzeq⟩; cases hzeq; exact hz
          exact shiftCoeff1_slopes_distinct p (hnd_of me₁ hme₁) (hnd_of me₂ hme₂)
            (fun heq => hxy (congrArg some heq))
    obtain ⟨ε_t, hεt_pos, hεt⟩ := exists_eps_safe_affine_lines L_set a_line b_line hslope
    refine ⟨ε_t, hεt_pos, fun ε' hε' hlt => ⟨fun me hme => ?_, fun me₁ hme₁ me₂ hme₂ hne => ?_⟩⟩
    · exact hεt ε' hε' hlt (some me) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hme))
        none (Finset.mem_insert_self none _) (by simp)
    · exact hεt ε' hε' hlt (some me₁) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hme₁))
        (some me₂) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hme₂)) (by simp [hne])
  choose ε_fn hε_pos hε_prop using hsingle
  let T_all : Finset ι := Finset.univ
  have hTne : T_all.Nonempty := ⟨Classical.arbitrary ι, Finset.mem_univ _⟩
  refine ⟨T_all.inf' hTne ε_fn, (Finset.lt_inf'_iff hTne).mpr fun t _ => hε_pos t,
    fun t ε' hε' hlt => hε_prop t ε' hε' (hlt.trans_le (Finset.inf'_le ε_fn (Finset.mem_univ t)))⟩

private lemma wn_exists_bottom_block_data {n : ℕ} (hn : 0 < n)
    (allF : Fin n → Polynomial L) (σ : ℝ)
    (hbot : collapsedSubspace v p allF σ = ⊥) :
    let hact : ∀ c : Fin n → ZMod p, c ≠ 0 → (activeExps p (linComb p allF c)).Nonempty :=
      fun c hc => activeExps_nonempty_of_not_collapsed v p (fun hcol => by
        have hmem : c ∈ collapsedSubspace v p allF σ := hcol
        rw [hbot, Submodule.mem_bot] at hmem; exact hc hmem)
    ∃ (τ₁ : ℝ) (K₁ D : ℕ) (V₁ : Submodule (ZMod p) (Fin n → ZMod p)) (η₀ δτ : ℝ),
      σ < τ₁ ∧ 1 ≤ K₁ ∧ ¬ p ∣ K₁ ∧ 1 ≤ D ∧ V₁ ≠ ⊥ ∧ 0 < η₀ ∧ 0 < δτ ∧
      (∀ c : Fin n → ZMod p, (linComb p allF c).natDegree ≤ D) ∧
      (∀ c : Fin n → ZMod p, (hc : c ≠ 0) → τ₁ ≤ critRadius v p (linComb p allF c) (hact c hc)) ∧
      (∀ c ∈ V₁, IsCollapsedAt v p (linComb p allF c) τ₁ ∧
        ∀ j : ℕ, K₁ < j → ¬ p ∣ j → HasValGt v ((asReduce p (linComb p allF c)).coeff j) (-(j : ℝ) * τ₁)) ∧
      (∀ c ∈ V₁, (hc : c ≠ 0) →
        critRadius v p (linComb p allF c) (hact c hc) = τ₁ ∧
        topCritDeg v p (linComb p allF c) (hact c hc) = K₁ ∧
        (asReduce p (linComb p allF c)).coeff K₁ ≠ 0 ∧
        addVal v ((asReduce p (linComb p allF c)).coeff K₁) = -(K₁ : ℝ) * τ₁) ∧
      (∀ c : Fin n → ZMod p, (hc : c ≠ 0) →
        critRadius v p (linComb p allF c) (hact c hc) = τ₁ →
        ∀ k : ℕ, topCritDeg v p (linComb p allF c) (hact c hc) < k → ¬ p ∣ k →
          HasValGe v ((asReduce p (linComb p allF c)).coeff k) (-(k : ℝ) * τ₁ + η₀)) ∧
      (∀ c : Fin n → ZMod p, (hc : c ≠ 0) →
        τ₁ < critRadius v p (linComb p allF c) (hact c hc) →
        τ₁ + δτ ≤ critRadius v p (linComb p allF c) (hact c hc)) ∧
      (∀ c : Fin n → ZMod p, (hc : c ≠ 0) → c ∉ V₁ →
        critRadius v p (linComb p allF c) (hact c hc) = τ₁ →
        K₁ < topCritDeg v p (linComb p allF c) (hact c hc)) := by
  classical
  have hnc (c : Fin n → ZMod p) (hc : c ≠ 0) : ¬ IsCollapsedAt v p (linComb p allF c) σ := by
    intro hcol
    have hmem : c ∈ collapsedSubspace v p allF σ := hcol
    rw [hbot, Submodule.mem_bot] at hmem; exact hc hmem
  have hact (c : Fin n → ZMod p) (hc : c ≠ 0) : (activeExps p (linComb p allF c)).Nonempty :=
    activeExps_nonempty_of_not_collapsed v p (hnc c hc)
  let S : Finset (Fin n → ZMod p) := Finset.univ.erase 0
  have hSne : S.Nonempty := by
    let e0 : Fin n → ZMod p := fun k => if k = ⟨0, hn⟩ then 1 else 0
    refine ⟨e0, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    intro hz; have := congrFun hz ⟨0, hn⟩; simp [e0] at this
  let ρ : (Fin n → ZMod p) → ℝ := fun c =>
    if hc : c ≠ 0 then critRadius v p (linComb p allF c) (hact c hc) else σ
  let κ : (Fin n → ZMod p) → ℕ := fun c =>
    if hc : c ≠ 0 then topCritDeg v p (linComb p allF c) (hact c hc) else 0
  have hρ_eq (c : Fin n → ZMod p) (hc : c ≠ 0) :
      ρ c = critRadius v p (linComb p allF c) (hact c hc) := by dsimp only [ρ]; split_ifs; rfl
  have hκ_eq (c : Fin n → ZMod p) (hc : c ≠ 0) :
      κ c = topCritDeg v p (linComb p allF c) (hact c hc) := by dsimp only [κ]; split_ifs; rfl
  let τ₁ : ℝ := S.inf' hSne ρ
  have hστ₁ : σ < τ₁ := by
    rw [Finset.lt_inf'_iff hSne]; intro c hc
    have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
    rw [hρ_eq c hc0]; by_contra! hle
    exact hnc c hc0 ((isCollapsedAt_iff_critRadius_le v p (hact c hc0) σ).mpr hle)
  have hτ₁_le (c : Fin n → ZMod p) (hc : c ≠ 0) : τ₁ ≤ ρ c :=
    Finset.inf'_le ρ (Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩)
  let S₁ : Finset (Fin n → ZMod p) := S.filter (fun c => ρ c = τ₁)
  have hS₁ne : S₁.Nonempty := by
    obtain ⟨c, hc, heq⟩ := Finset.exists_mem_eq_inf' hSne ρ
    exact ⟨c, Finset.mem_filter.mpr ⟨hc, heq.symm⟩⟩
  let K₁ : ℕ := S₁.inf' hS₁ne κ
  obtain ⟨c₀, hc₀_mem, hc₀_K⟩ := Finset.exists_mem_eq_inf' hS₁ne κ
  have hc₀_ne : c₀ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hc₀_mem).1).1
  have hc₀_ρ : ρ c₀ = τ₁ := (Finset.mem_filter.mp hc₀_mem).2
  have hK₁_spec := topCritDeg_spec v p (linComb p allF c₀) (hact c₀ hc₀_ne)
  have hK₁_eq : K₁ = topCritDeg v p (linComb p allF c₀) (hact c₀ hc₀_ne) := by
    dsimp only [K₁]; rw [hc₀_K, hκ_eq c₀ hc₀_ne]
  have hK₁_ge1 : 1 ≤ K₁ := hK₁_eq ▸ hK₁_spec.1
  have hK₁_nd : ¬ p ∣ K₁ := hK₁_eq ▸ hK₁_spec.2.1
  let V₁ : Submodule (ZMod p) (Fin n → ZMod p) :=
    { carrier := { c | IsCollapsedAt v p (linComb p allF c) τ₁ ∧
          ∀ j : ℕ, K₁ < j → ¬ p ∣ j → HasValGt v ((asReduce p (linComb p allF c)).coeff j) (-(j : ℝ) * τ₁) }
      zero_mem' := by
        have hz : linComb p allF 0 = 0 := by simp [linComb]
        refine ⟨by rw [hz]; exact isCollapsedAt_zero v p τ₁, fun j _ _ => ?_⟩
        rw [hz, asReduce_zero, Polynomial.coeff_zero]; exact hasValGt_zero v _
      add_mem' := by
        rintro a b' ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
        refine ⟨by rw [linComb_add]; exact isCollapsedAt_add v p ha1 hb1, fun j hj hnd => ?_⟩
        rw [linComb_add, asReduce_add, Polynomial.coeff_add]
        exact hasValGt_add v (ha2 j hj hnd) (hb2 j hj hnd)
      smul_mem' := by
        rintro a c ⟨hc1, hc2⟩
        refine ⟨by rw [linComb_smul]; exact isCollapsedAt_zcast_smul v p a hc1, fun j hj hnd => ?_⟩
        rw [linComb_smul, asReduce_zcast_smul, Polynomial.coeff_C_mul]
        simpa using hasValGt_mul_of_ge_gt v (hasValGe_zcast v p a) (hc2 j hj hnd) }
  have hV₁_ne : V₁ ≠ ⊥ := by
    intro hVbot
    have hc₀_in : c₀ ∈ V₁ := by
      have hsp := topCritDeg_spec v p (linComb p allF c₀) (hact c₀ hc₀_ne)
      have hρ0 : critRadius v p (linComb p allF c₀) (hact c₀ hc₀_ne) = τ₁ := (hρ_eq c₀ hc₀_ne).symm.trans hc₀_ρ
      rw [hρ0, ← hK₁_eq] at hsp
      exact ⟨hsp.2.2.2.2.1, hsp.2.2.2.2.2⟩
    rw [hVbot, Submodule.mem_bot] at hc₀_in; exact hc₀_ne hc₀_in
  let D : ℕ := max 1 (Finset.univ.sup (fun k : Fin n => (allF k).natDegree))
  have hD1 : 1 ≤ D := le_max_left _ _
  have hdeg_comb (c : Fin n → ZMod p) : (linComb p allF c).natDegree ≤ D := by
    unfold linComb; refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]; refine ⟨Nat.zero_le _, fun k _ => ?_⟩
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Finset.le_sup (f := fun r : Fin n => (allF r).natDegree) (Finset.mem_univ k)).trans (le_max_right _ _))
  have hV₁_props : ∀ c ∈ V₁, (hc : c ≠ 0) →
      critRadius v p (linComb p allF c) (hact c hc) = τ₁ ∧
      topCritDeg v p (linComb p allF c) (hact c hc) = K₁ ∧
      (asReduce p (linComb p allF c)).coeff K₁ ≠ 0 ∧
      addVal v ((asReduce p (linComb p allF c)).coeff K₁) = -(K₁ : ℝ) * τ₁ := by
    intro c hcV hc0
    have hρle : critRadius v p (linComb p allF c) (hact c hc0) ≤ τ₁ :=
      (isCollapsedAt_iff_critRadius_le v p (hact c hc0) τ₁).mp hcV.1
    have hρge : τ₁ ≤ critRadius v p (linComb p allF c) (hact c hc0) := by
      rw [← hρ_eq c hc0]; exact hτ₁_le c hc0
    have hρeq : critRadius v p (linComb p allF c) (hact c hc0) = τ₁ := le_antisymm hρle hρge
    have hcS₁ : c ∈ S₁ := Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hc0, Finset.mem_univ c⟩, (hρ_eq c hc0).trans hρeq⟩
    have hKle : K₁ ≤ topCritDeg v p (linComb p allF c) (hact c hc0) := by
      rw [← hκ_eq c hc0]; exact Finset.inf'_le κ hcS₁
    have hsp := topCritDeg_spec v p (linComb p allF c) (hact c hc0)
    have hKge : topCritDeg v p (linComb p allF c) (hact c hc0) ≤ K₁ := by
      by_contra! hgt
      have hv := (hcV.2 _ hgt hsp.2.1).resolve_left hsp.2.2.1
      rw [hsp.2.2.2.1, hρeq] at hv; exact lt_irrefl _ hv
    have hKeq : topCritDeg v p (linComb p allF c) (hact c hc0) = K₁ := le_antisymm hKge hKle
    rw [hKeq, hρeq] at hsp
    exact ⟨hρeq, hKeq, hsp.2.2.1, hsp.2.2.2.1⟩
  have hex_η₀ : ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ c ∈ S₁, ∀ k : ℕ, κ c < k → ¬ p ∣ k →
      HasValGe v ((asReduce p (linComb p allF c)).coeff k) (-(k : ℝ) * τ₁ + η₀) := by
    let pairs : Finset ((Fin n → ZMod p) × ℕ) := S₁ ×ˢ Finset.range (D + 1)
    have hpne : pairs.Nonempty := ⟨(c₀, 0), Finset.mem_product.mpr ⟨hc₀_mem, Finset.mem_range.mpr (by omega)⟩⟩
    let gap : (Fin n → ZMod p) × ℕ → ℝ := fun ck =>
      if _hcond : κ ck.1 < ck.2 ∧ ¬ p ∣ ck.2 ∧ (asReduce p (linComb p allF ck.1)).coeff ck.2 ≠ 0 then
        addVal v ((asReduce p (linComb p allF ck.1)).coeff ck.2) + (ck.2 : ℝ) * τ₁
      else 1
    let η₀ := pairs.inf' hpne gap
    have hη_pos : 0 < η₀ := by
      rw [Finset.lt_inf'_iff hpne]; intro ck hck; dsimp only [gap]; split_ifs with hcond
      · have hcS₁ := (Finset.mem_product.mp hck).1
        have hc0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hcS₁).1).1
        have hρeq : critRadius v p (linComb p allF ck.1) (hact ck.1 hc0) = τ₁ :=
          (hρ_eq ck.1 hc0).symm.trans (Finset.mem_filter.mp hcS₁).2
        have hsp := topCritDeg_spec v p (linComb p allF ck.1) (hact ck.1 hc0)
        have hv := (hsp.2.2.2.2.2 ck.2 (by rw [← hκ_eq ck.1 hc0]; exact hcond.1) hcond.2.1).resolve_left hcond.2.2
        rw [hρeq] at hv; linarith
      · norm_num
    refine ⟨η₀, hη_pos, fun c hc k hk hnd => ?_⟩
    by_cases hck : (asReduce p (linComb p allF c)).coeff k = 0
    · exact Or.inl hck
    · right
      have hkD : k ≤ D := (Polynomial.le_natDegree_of_mem_supp k (Polynomial.mem_support_iff.mpr hck)).trans
        ((asReduce_natDegree_le p _).trans (hdeg_comb c))
      have hle : η₀ ≤ gap (c, k) :=
        Finset.inf'_le gap (Finset.mem_product.mpr ⟨hc, Finset.mem_range.mpr (Nat.lt_succ_of_le hkD)⟩)
      have hcond : κ c < k ∧ ¬ p ∣ k ∧ (asReduce p (linComb p allF c)).coeff k ≠ 0 := ⟨hk, hnd, hck⟩
      have hgeq : gap (c, k) = addVal v ((asReduce p (linComb p allF c)).coeff k) + (k : ℝ) * τ₁ := by
        dsimp only [gap]; exact dite_eq_left_iff.mpr fun h0 => absurd hcond h0
      rw [hgeq] at hle; linarith
  obtain ⟨η₀, hη₀_pos, hη₀_bound⟩ := hex_η₀
  have hex_δτ : ∃ δτ : ℝ, 0 < δτ ∧ ∀ c : Fin n → ZMod p, c ≠ 0 → τ₁ < ρ c → τ₁ + δτ ≤ ρ c := by
    let S₂ := S.filter (fun c => τ₁ < ρ c)
    by_cases hS₂ : S₂.Nonempty
    · let τ₂ := S₂.inf' hS₂ ρ
      have hlt : τ₁ < τ₂ := (Finset.lt_inf'_iff hS₂).mpr fun c hc => (Finset.mem_filter.mp hc).2
      refine ⟨τ₂ - τ₁, sub_pos.mpr hlt, fun c hc hgt => ?_⟩
      have hcS₂ : c ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩, hgt⟩
      linarith [Finset.inf'_le ρ hcS₂]
    · refine ⟨1, zero_lt_one, fun c hc hgt => ?_⟩
      exfalso; exact hS₂ ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩, hgt⟩⟩
  obtain ⟨δτ, hδτ_pos, hδτ_bound⟩ := hex_δτ
  refine ⟨τ₁, K₁, D, V₁, η₀, δτ, hστ₁, hK₁_ge1, hK₁_nd, hD1, hV₁_ne, hη₀_pos, hδτ_pos,
    hdeg_comb, fun c hc => by rw [← hρ_eq c hc]; exact hτ₁_le c hc, fun c hcV => hcV, hV₁_props,
    fun c hc hρ k hk hnd => ?_, fun c hc hgt => ?_, fun c hc hout hρ => ?_⟩
  · have hcS₁ : c ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩, (hρ_eq c hc).trans hρ⟩
    exact hη₀_bound c hcS₁ k (by rwa [hκ_eq c hc]) hnd
  · rw [← hρ_eq c hc] at hgt ⊢; exact hδτ_bound c hc hgt
  · by_contra! hKle
    have hsp := topCritDeg_spec v p (linComb p allF c) (hact c hc)
    rw [hρ] at hsp
    exact hout ⟨hsp.2.2.2.2.1, fun j hj hnd => hsp.2.2.2.2.2 j (lt_of_le_of_lt hKle hj) hnd⟩

omit [PerfectRing L p] in
private lemma wn_linComb_comp_sum {m k : ℕ} (F : Fin m → Polynomial L)
    (A : Fin k → Fin m → ZMod p) (c : Fin k → ZMod p) :
    linComb p (fun i => linComb p F (A i)) c = linComb p F (∑ i : Fin k, c i • A i) := by
  unfold linComb; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_apply, zcast_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => by
    rw [Pi.smul_apply, smul_eq_mul, zcast_mul, map_mul, mul_assoc]

omit [Fact p.Prime] [PerfectRing L p] in
private lemma wn_w2Shift_w2LinComb {m : ℕ} (W : Fin m → W2 (Polynomial L))
    (c : Fin m → ZMod (p ^ 2)) (z₁ : L) :
    w2Shift (w2LinComb p W c) z₁ = w2LinComb p (fun i => w2Shift (W i) z₁) c := by
  let φ : Polynomial L →+* Polynomial L := Polynomial.compRingHom (Polynomial.C z₁ + Polynomial.X)
  have h : ∀ x : W2 (Polynomial L), w2Shift x z₁ = w2Map φ x := fun _ => rfl
  rw [h]; simp_rw [h]; exact w2LinComb_map p φ W c

/-! #### 4.5 Main Strong Induction: `nonresonant_Wn_zero_ball_surjective` -/

/-- **UNIFIED MIXED-LENGTH NON-RESONANT `W_n`-SURJECTIVITY (`nonresonant_Wn_zero_ball_surjective`):**
Over ANY perfect rank-1 valued field `(L, v)` of characteristic `p` with `𝔪_L ⊆ ℘_1(L)` and
nontrivial valuation, let `W_1, ..., W_m` be polynomial Witt vectors of arbitrary positive lengths
`len_1, ..., len_m ≥ 1` vanishing at `0` whose `0`-th coordinates are jointly `W_1`-non-resonant
at `σ`. Then for EVERY target tuple `ξ_i ∈ W_{len_i}(L)`, there exists ONE shared witness `Z ∈ L`
with `HasValGt v Z σ` solving `W_i(Z) ≡_{℘_{len_i}} ξ_i` for ALL `i` simultaneously! -/
theorem nonresonant_Wn_zero_ball_surjective
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1) :
    ∀ (N : ℕ) (m : ℕ) (len : Fin m → ℕ) (hlen : ∀ i : Fin m, 1 ≤ len i),
      (∑ i : Fin m, len i) = N →
      ∀ (W : ∀ i : Fin m, Wn p (len i) (Polynomial L)) (σ : ℝ),
        (∀ i : Fin m, wnEval p (W i) 0 = 0) →
        collapsedSubspace v p (fun i => (W i).coeff ⟨0, hlen i⟩) σ = ⊥ →
        ∀ (ξ : ∀ i : Fin m, Wn p (len i) L),
          ∃ Z : L, HasValGt v Z σ ∧
            ∀ i : Fin m, WnEq p (len i) (wnEval p (W i) Z) (ξ i) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro m len hlen hN W σ hW0 hbot ξ
    classical
    -- Base case `m = 0`: vacuous!
    rcases eq_or_ne m 0 with rfl | hm0
    · exact ⟨0, hasValGt_zero v σ, fun i => i.elim0⟩
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    -- Pre-reduce coordinate `0` of every row `W i` via `wnReduceStep p 0`!
    let W' : ∀ i : Fin m, Wn p (len i) (Polynomial L) := fun i => wnReduceStep p 0 (hlen i) (W i)
    have hW'_coeff0 (i : Fin m) : (W' i).coeff ⟨0, hlen i⟩ = asReduce p ((W i).coeff ⟨0, hlen i⟩) :=
      wnReduceStep_coeff_eq p (hlen i) (W i)
    have hW'_red (i : Fin m) : asReduce p ((W' i).coeff ⟨0, hlen i⟩) = (W' i).coeff ⟨0, hlen i⟩ := by
      rw [hW'_coeff0]; exact asReduce_idempotent p _
    have hW'_0 (i : Fin m) : wnEval p (W' i) 0 = 0 := wnReduceStep_eval_zero p (hlen i) (hW0 i)
    have hW_W'_eval (i : Fin m) (z : L) : WnEq p (len i) (wnEval p (W i) z) (wnEval p (W' i) z) := by
      obtain ⟨U, _, hU⟩ := wnReduceStep_sub_inWnWP p (hlen i) (W i)
      exact wnEq_map p (Polynomial.evalRingHom z) ⟨U, hU.symm⟩
    let allF : Fin m → Polynomial L := fun i => (W' i).coeff ⟨0, hlen i⟩
    have hallF_0 (i : Fin m) : (allF i).eval 0 = 0 := by
      have h := congrArg (fun z => z.coeff ⟨0, hlen i⟩) (hW'_0 i)
      simpa only [coeff_wnEval, TruncatedWittVector.coeff_zero] using h
    have hallF_bot : collapsedSubspace v p allF σ = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro c hc
      have hc_orig : c ∈ collapsedSubspace v p (fun i => (W i).coeff ⟨0, hlen i⟩) σ := by
        change IsCollapsedAt v p (linComb p (fun i => (W i).coeff ⟨0, hlen i⟩) c) σ
        have hwp : InWP p (linComb p (fun i => (W i).coeff ⟨0, hlen i⟩) c - linComb p allF c) := by
          unfold linComb; rw [← Finset.sum_sub_distrib]
          apply inWP_sum; intro i _
          rw [← mul_sub]
          have hzc : Polynomial.C (zcast p (c i) : L) = (zcast p (c i) : Polynomial L) := by
            rw [← ZMod.natCast_zmod_val (c i), zcast_natCast, zcast_natCast, map_natCast]
          rw [hzc]; apply inWP_zcast_mul
          dsimp only [allF]; rw [hW'_coeff0]
          exact asReduce_sub_mem_wp_poly p _
        exact isCollapsedAt_of_asEq_poly v p hwp hc
      rw [hbot, Submodule.mem_bot] at hc_orig; exact hc_orig
    -- Extract bottom block `(τ₁, K₁, D, V₁, η₀, δτ)`!
    have hact (c : Fin m → ZMod p) (hc : c ≠ 0) : (activeExps p (linComb p allF c)).Nonempty :=
      activeExps_nonempty_of_not_collapsed v p (fun hcol => by
        have hmem : c ∈ collapsedSubspace v p allF σ := hcol
        rw [hallF_bot, Submodule.mem_bot] at hmem; exact hc hmem)
    obtain ⟨τ₁, K₁, D, V₁, η₀, δτ, hστ₁, hK₁_ge1, hK₁_nd, hD1, hV₁_ne, hη₀_pos, hδτ_pos,
        hdeg_comb, hτ₁_le, hV₁_mem, hV₁_props, hη₀_bound, hδτ_bound, hV₁_out_Kgt⟩ :=
      wn_exists_bottom_block_data v p hm_pos allF σ hallF_bot
    -- Perform length-flag shearing of `V₁`!
    let M : ℕ := Finset.univ.sup len
    have hM (i : Fin m) : len i ≤ M := Finset.le_sup (Finset.mem_univ i)
    obtain ⟨r, s, lenY, vY, lenZ, vZ, _hrs, hsum_len, hY_spec, hZ_spec, hvY_ind, hvZ_out, hslice_span⟩ :=
      fp_len_flag_shear p len hlen M hM V₁
    have hr_pos : 1 ≤ r := by
      by_contra hr0
      have hr_eq0 : r = 0 := by omega
      have hexV : ∃ w : Fin m → ZMod p, w ∈ V₁ ∧ w ≠ 0 := by
        by_contra! hall; apply hV₁_ne; rw [Submodule.eq_bot_iff]; intro w hw
        by_contra hne; exact hne (hall w hw)
      obtain ⟨w, hwV, hw0⟩ := hexV
      -- Decompose `w = ∑_{k=1}^M w_k` into slices and span each slice by `vZ`!
      have hspan_all : ∀ u : Fin m → ZMod p, ∃ d : Fin s → ZMod p, u = ∑ l : Fin s, d l • vZ l := by
        intro u
        have hslice_u : ∀ k : ℕ, ∃ d_k : Fin s → ZMod p,
            (∀ l, lenZ l ≠ k → d_k l = 0) ∧
            ∀ i : Fin m, len i = k → u i = (∑ l : Fin s, d_k l • vZ l) i := by
          intro k
          obtain ⟨cY, cZ, _, hZ_sup, hu_k⟩ := hslice_span k (fun i => if len i = k then u i else 0)
            (fun i hne => ite_eq_right hne)
          refine ⟨cZ, hZ_sup, fun i hi => ?_⟩
          have h := hu_k i hi
          rw [ite_eq_left hi] at h
          have hcY0 : ∑ t : Fin r, cY t • vY t = 0 :=
            Finset.sum_eq_zero fun t _ => (show False by have := t.2; omega).elim
          rw [hcY0, zero_add] at h; exact h
        choose dk hdk_sup hdk_eq using hslice_u
        refine ⟨fun l => dk (lenZ l) l, ?_⟩
        ext i
        rw [hdk_eq (len i) i rfl]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hlk : lenZ l = len i
        · rw [hlk]
        · rw [(hZ_spec l).2.2 i (Ne.symm hlk), mul_zero, mul_zero]
      obtain ⟨d, hd⟩ := hspan_all w
      have hd0 : d = 0 := hvZ_out d (hd ▸ hwV)
      apply hw0; rw [hd, hd0]; simp
    -- Form sheared mixed-length blocks `(W_Y, ξ_Y)` and `(W_Z, ξ_Z)`!
    let W_Y : ∀ t : Fin r, Wn p (lenY t) (Polynomial L) :=
      fun t => wnMixedComb p W' (fun i => liftPn p (lenY t) (vY t i))
    let ξ_Y : ∀ t : Fin r, Wn p (lenY t) L :=
      fun t => wnMixedComb p ξ (fun i => liftPn p (lenY t) (vY t i))
    let W_Z : ∀ l : Fin s, Wn p (lenZ l) (Polynomial L) :=
      fun l => wnMixedComb p W' (fun i => liftPn p (lenZ l) (vZ l i))
    let ξ_Z : ∀ l : Fin s, Wn p (lenZ l) L :=
      fun l => wnMixedComb p ξ (fun i => liftPn p (lenZ l) (vZ l i))
    have hWY_coeff0 (t : Fin r) : (W_Y t).coeff ⟨0, (hY_spec t).1⟩ = linComb p allF (vY t) :=
      wnMixedComb_coeff_zero p hlen (hY_spec t).1 W' (vY t) (hY_spec t).2.2.2
    have hWZ_coeff0 (l : Fin s) : (W_Z l).coeff ⟨0, (hZ_spec l).1⟩ = linComb p allF (vZ l) :=
      wnMixedComb_coeff_zero p hlen (hZ_spec l).1 W' (vZ l)
        (fun i hi => (hZ_spec l).2.2 i (Nat.ne_of_lt hi))
    -- Filter demoted `Y`-rows (`2 ≤ lenY t`) and build their `W_2`-truncations `W2_Y`!
    let demIdx : Finset (Fin r) := Finset.univ.filter fun t => 2 ≤ lenY t
    let r₂ : ℕ := demIdx.card
    let eD : demIdx ≃ Fin r₂ := demIdx.equivFin
    let tOf : Fin r₂ → Fin r := fun a => (eD.symm a).1
    have htOf_ge2 (a : Fin r₂) : 2 ≤ lenY (tOf a) := (Finset.mem_filter.mp (eD.symm a).2).2
    have htOf_inj : Function.Injective tOf := fun a b h =>
      eD.symm.injective (Subtype.ext h)
    let W2_Y : Fin r₂ → W2 (Polynomial L) :=
      fun a => toW2 p (TruncatedWittVector.truncate (htOf_ge2 a) (W_Y (tOf a)))
    have hW2_Y_fst (a : Fin r₂) : (W2_Y a).1 = linComb p allF (vY (tOf a)) := by
      dsimp only [W2_Y, toW2]
      rw [TruncatedWittVector.coeff_truncate]
      exact hWY_coeff0 (tOf a)
    -- Compute uniform `ε_safe > 0` avoiding ALL affine-line crossings across `(cD, cZ)`!
    let Pairs := (Fin r₂ → ZMod p) × (Fin s → ZMod p)
    let P_of : Pairs → Polynomial L := fun t =>
      asReduce p ((w2LinComb p W2_Y (fun a => liftP p (t.1 a))).2 +
        linComb p (fun l => (W_Z l).coeff ⟨0, (hZ_spec l).1⟩) t.2)
    obtain ⟨ε_safe, hε_safe_pos, hε_safe⟩ :=
      wn_exists_eps_safe_for_reduced_family v p P_of (fun _ => asReduce_idempotent p _) τ₁ K₁
    -- Choose `ε_ub > 0` and `z_base`!
    let fac : ℝ := ((K₁ : ℝ) - 3 / 4) + ((D : ℝ) - 1) * ((K₁ : ℝ) + 1 / 4) + 1
    have hfac_pos : 0 < fac := by
      have hK1r : (1 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK₁_ge1
      have hD1r : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
      dsimp only [fac]; nlinarith
    let ε_ub : ℝ := min (τ₁ - σ) (min (η₀ / (2 * (D : ℝ))) (min (δτ / fac) ε_safe))
    have hε_ub_pos : 0 < ε_ub := by
      have hD1r : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
      exact lt_min (sub_pos.mpr hστ₁)
        (lt_min (div_pos hη₀_pos (by linarith)) (lt_min (div_pos hδτ_pos hfac_pos) hε_safe_pos))
    obtain ⟨z_base, hz_base_ne, hz_base_lo, hz_base_hi⟩ :=
      exists_addVal_between v p hNontriv (show τ₁ - ε_ub < τ₁ by linarith)
    let ε : ℝ := τ₁ - addVal v z_base
    have hε_lt : ε < ε_ub := by dsimp only [ε]; linarith
    -- Solve Block 1 (`g₁ t = linComb allF (vY t)` targeting `β₁ t = (ξ_Y t).coeff 0`)!
    have hvY_ne (t : Fin r) : vY t ≠ 0 := by
      intro hz; let et : Fin r → ZMod p := fun u => if u = t then 1 else 0
      have h0 : ∑ u, et u • vY u = 0 := by
        have h1 : ∀ u, et u • vY u = if u = t then vY t else 0 := fun u => by
          dsimp [et]; split_ifs with h <;> [subst h; skip] <;> simp
        simp_rw [h1]; simp [hz]
      have := congrFun (hvY_ind et h0) t; simp [et] at this
    let g₁ : Fin r → Polynomial L := fun t => linComb p allF (vY t)
    let β₁ : Fin r → L := fun t => (ξ_Y t).coeff ⟨0, (hY_spec t).1⟩
    have hε_η : (D : ℝ) * ε < η₀ / 2 := by
      have h1 : ε < η₀ / (2 * (D : ℝ)) := hε_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hD1r : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
      have h2 := (lt_div_iff₀ (show (0 : ℝ) < 2 * (D : ℝ) by linarith)).mp h1
      linarith
    obtain ⟨z₁, hz₁_ne, hz₁_lo, hz₁_hi, hz₁_sol⟩ := wn_solve_hom_block1 v p hHensel hNontriv g₁ β₁
      (fun t => by dsimp [g₁]; rw [linComb_eval]; simp [hallF_0])
      (fun t => hdeg_comb (vY t)) hK₁_ge1 hK₁_nd
      (fun t => (hV₁_mem _ (hY_spec t).2.2.1).1)
      (fun t k hk hnd => by
        obtain ⟨hrρ, hrK, _, _⟩ := hV₁_props (vY t) (hY_spec t).2.2.1 (hvY_ne t)
        exact hη₀_bound (vY t) (hvY_ne t) hrρ k (by rwa [hrK]) hnd)
      (fun c hc => by
        let w := ∑ t : Fin r, c t • vY t
        have hwV : w ∈ V₁ := V₁.sum_mem fun t _ => V₁.smul_mem (c t) (hY_spec t).2.2.1
        have hw0 : w ≠ 0 := fun hz => hc (hvY_ind c hz)
        obtain ⟨_, _, hne, hval⟩ := hV₁_props w hwV hw0
        have hsum_eq : ∑ t : Fin r, zcast p (c t) * (asReduce p (g₁ t)).coeff K₁ =
            (asReduce p (linComb p allF w)).coeff K₁ := by
          rw [← wn_linComb_comp_sum p allF vY c]; unfold linComb
          rw [asReduce_sum, coeff_finset_sum]
          refine Finset.sum_congr rfl fun t _ => by rw [asReduce_zcast_smul, Polynomial.coeff_C_mul]; rfl
        rw [hsum_eq]; exact ⟨hne, hval⟩)
      hz_base_ne hz_base_hi rfl hε_η
    -- Shift to `σ₁ = τ₁ + (K₁ - 3/4) ε'` and verify every `g₁ t` is frozen at `σ₁`!
    let ε' : ℝ := τ₁ - addVal v z₁
    have hε'_pos : 0 < ε' := sub_pos.mpr hz₁_hi
    have hε'_le : ε' ≤ ε := by dsimp only [ε']; linarith
    let σ₁ : ℝ := τ₁ + ((K₁ : ℝ) - 3 / 4) * ε'
    have hg₁_frozen (t : Fin r) : IsCollapsedAt v p (shiftPoly (g₁ t) z₁) σ₁ := by
      obtain ⟨hrρ, hrK, _, _⟩ := hV₁_props (vY t) (hY_spec t).2.2.1 (hvY_ne t)
      exact block1_shift_collapsed v p (hdeg_comb (vY t)) hK₁_ge1 hε'_pos
        (by have hDnn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D; nlinarith)
        (hV₁_mem _ (hY_spec t).2.2.1).1
        (fun k hk hnd => hη₀_bound (vY t) (hvY_ne t) hrρ k (by rwa [hrK]) hnd)
        (by dsimp only [ε']; ring)
    -- Build the demoted mixed-length recursive system on `m' = s + r₂` rows!
    let len' : Fin (s + r₂) → ℕ := Fin.append lenZ (fun a => lenY (tOf a) - 1)
    have hlen' (idx : Fin (s + r₂)) : 1 ≤ len' idx := by
      refine Fin.addCases (fun l => ?_) (fun a => ?_) idx
      · simp only [len', Fin.append_left]; exact (hZ_spec l).1
      · simp only [len', Fin.append_right]; have := htOf_ge2 a; omega
    let W_Z_sh : ∀ l : Fin s, Wn p (lenZ l) (Polynomial L) :=
      fun l => wnShift p (W_Z l) z₁ - wnConst p (wnEval p (W_Z l) z₁)
    let W_Y_dem : ∀ a : Fin r₂, Wn p (lenY (tOf a) - 1) (Polynomial L) :=
      fun a => wnDemote p (htOf_ge2 a) (W_Y (tOf a)) z₁
    have hcast_eval : ∀ {a b : ℕ} (h : a = b) (X : Wn p a (Polynomial L)) (x : L),
        wnEval p (h ▸ X : Wn p b (Polynomial L)) x = h ▸ wnEval p X x := by
      intro a b h X x; subst h; rfl
    have hcast_coeff0 : ∀ {a b : ℕ} (h : a = b) (ha : 1 ≤ a) (hb : 1 ≤ b) (X : Wn p a (Polynomial L)),
        (h ▸ X : Wn p b (Polynomial L)).coeff ⟨0, hb⟩ = X.coeff ⟨0, ha⟩ := by
      intro a b h ha hb X; subst h; rfl
    have hcast_wnEq : ∀ {a b : ℕ} (h : a = b) (X Y : Wn p a L),
        WnEq p b (h ▸ X : Wn p b L) (h ▸ Y : Wn p b L) ↔ WnEq p a X Y := by
      intro a b h X Y; subst h; exact Iff.rfl
    have hlen'_left (l : Fin s) : lenZ l = len' (Fin.castAdd r₂ l) :=
      (Fin.append_left lenZ (fun a => lenY (tOf a) - 1) l).symm
    have hlen'_right (a : Fin r₂) : lenY (tOf a) - 1 = len' (Fin.natAdd s a) :=
      (Fin.append_right lenZ (fun a => lenY (tOf a) - 1) a).symm
    let W_new : ∀ idx : Fin (s + r₂), Wn p (len' idx) (Polynomial L) :=
      Fin.addCases (motive := fun idx => Wn p (len' idx) (Polynomial L))
        (fun l => hlen'_left l ▸ W_Z_sh l)
        (fun a => hlen'_right a ▸ W_Y_dem a)
    have hcast_zero : ∀ {a b : ℕ} (h : a = b), (h ▸ (0 : Wn p a L) : Wn p b L) = 0 := by
      intro a b h; subst h; rfl
    have hW_new_0 (idx : Fin (s + r₂)) : wnEval p (W_new idx) 0 = 0 := by
      refine Fin.addCases (fun l => ?_) (fun a => ?_) idx
      · simp only [W_new, Fin.addCases_left]
        rw [hcast_eval]
        have h0 : wnEval p (W_Z_sh l) 0 = 0 := by
          dsimp only [W_Z_sh]; unfold wnEval; rw [map_sub]
          have h1 := wnEval_shift p (W_Z l) z₁ 0
          rw [add_zero] at h1
          have h2 := wnEval_const p (wnEval p (W_Z l) z₁) 0
          exact sub_eq_zero.mpr (h1.trans h2.symm)
        rw [h0]; exact hcast_zero (hlen'_left l)
      · simp only [W_new, Fin.addCases_right]
        rw [hcast_eval, wnDemote_eval_zero p (htOf_ge2 a) (W_Y (tOf a)) z₁]
        exact hcast_zero (hlen'_right a)
    -- Verify joint `W_1`-non-resonance of `W_new` at `σ₁`!!
    have hnew_bot : collapsedSubspace v p (fun idx => (W_new idx).coeff ⟨0, hlen' idx⟩) σ₁ = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro c_all hc_all; by_contra hc_ne
      let cZ : Fin s → ZMod p := fun l => c_all (Fin.castAdd r₂ l)
      let cD : Fin r₂ → ZMod p := fun a => c_all (Fin.natAdd s a)
      let H_dem : Fin r₂ → Polynomial L := fun a => w2SecondaryPoly p (w2Shift (W2_Y a) z₁)
      let Q_comb : Polynomial L := linComb p (fun l => (W_Z l).coeff ⟨0, (hZ_spec l).1⟩) cZ
      have hcomb_eq : linComb p (fun idx => (W_new idx).coeff ⟨0, hlen' idx⟩) c_all =
          linComb p H_dem cD + (shiftPoly Q_comb z₁ - Polynomial.C (Q_comb.eval z₁)) := by
        have hZ_c0 (l : Fin s) :
            (W_Z_sh l).coeff ⟨0, (hZ_spec l).1⟩ =
              shiftPoly ((W_Z l).coeff ⟨0, (hZ_spec l).1⟩) z₁ -
                Polynomial.C (((W_Z l).coeff ⟨0, (hZ_spec l).1⟩).eval z₁) := by
          dsimp only [W_Z_sh]
          rw [coeff_zero_sub p (hZ_spec l).1, coeff_wnShift, coeff_wnConst, coeff_wnEval]
        have hY_c0 (a : Fin r₂) :
            (W_Y_dem a).coeff ⟨0, by have := htOf_ge2 a; omega⟩ = H_dem a :=
          wnDemote_coeff_zero_eq_w2SecondaryPoly p (htOf_ge2 a) (W_Y (tOf a)) z₁
        have hsh_Q : shiftPoly Q_comb z₁ - Polynomial.C (Q_comb.eval z₁) =
            linComb p (fun l => (W_Z_sh l).coeff ⟨0, (hZ_spec l).1⟩) cZ := by
          dsimp only [Q_comb]
          rw [shiftPoly_linComb, linComb_eval]; unfold linComb
          simp only [hZ_c0, mul_sub, Finset.sum_sub_distrib, ← map_mul, ← map_sum]
        rw [hsh_Q]; unfold linComb; rw [Fin.sum_univ_add, add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun a _ => ?_
          simp only [cD, W_new, Fin.addCases_right]
          rw [hcast_coeff0 _ (by have := htOf_ge2 a; omega) _, hY_c0 a]
        · refine Finset.sum_congr rfl fun l _ => ?_
          simp only [cZ, W_new, Fin.addCases_left]
          rw [hcast_coeff0 (hlen'_left l) (hZ_spec l).1 _]
      have hcol_comb : IsCollapsedAt v p
          (linComb p H_dem cD + (shiftPoly Q_comb z₁ - Polynomial.C (Q_comb.eval z₁))) σ₁ := by
        rw [← hcomb_eq]; exact hc_all
      by_cases hcD : cD = 0
      · -- Case `cD = 0`: `cZ ≠ 0`, so `w = ∑ cZ l • vZ l ∉ V₁`!
        have hcZ_ne : cZ ≠ 0 := by
          intro h0; apply hc_ne; ext idx
          refine Fin.addCases (fun l => congrFun h0 l) (fun a => congrFun hcD a) idx
        let w : Fin m → ZMod p := ∑ l : Fin s, cZ l • vZ l
        have hw_out : w ∉ V₁ := fun hwV => hcZ_ne (hvZ_out cZ hwV)
        have hw0 : w ≠ 0 := fun hz => hw_out (hz ▸ V₁.zero_mem)
        have hQ_eq : Q_comb = linComb p allF w := by
          dsimp only [Q_comb, w]
          have h1 : (fun l : Fin s => (W_Z l).coeff ⟨0, (hZ_spec l).1⟩) =
              fun l => linComb p allF (vZ l) := funext hWZ_coeff0
          rw [h1, wn_linComb_comp_sum]
        have hcol_w : IsCollapsedAt v p (shiftPoly (linComb p allF w) z₁) σ₁ := by
          rw [hcD, show linComb p H_dem 0 = 0 by simp [linComb], zero_add, hQ_eq] at hcol_comb
          intro j hj1 hnd
          have hj0 : j ≠ 0 := by omega
          have heq := hcol_comb j hj1 hnd
          rw [asReduce_sub, Polynomial.coeff_sub,
            show asReduce p (Polynomial.C ((linComb p allF w).eval z₁)) =
                Polynomial.C ((linComb p allF w).eval z₁) by
              rw [← Polynomial.monomial_zero_left, asReduce_monomial, splitP_zero, frobInv_zero],
            Polynomial.coeff_C, ite_eq_right_iff.mpr fun h => absurd h hj0, sub_zero] at heq
          exact heq
        rcases lt_or_eq_of_le (hτ₁_le w hw0) with hρgt | hρeq_symm
        · have hσ₁_ge : addVal v z₁ ≤ σ₁ := by
            have hK1r : (1 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK₁_ge1
            dsimp only [σ₁, ε']; nlinarith
          have hcol_orig := isCollapsedAt_of_shift_bound v p hD1 (hdeg_comb w) (Or.inr le_rfl) hσ₁_ge hcol_w
          have hρle := (isCollapsedAt_iff_critRadius_le v p (hact w hw0) _).mp hcol_orig
          have hρ_ge := hδτ_bound w hw0 hρgt
          have hε_δτ : ε < δτ / fac :=
            hε_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
          have hmul_lt := (lt_div_iff₀ hfac_pos).mp hε_δτ
          have hK1r : (1 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK₁_ge1
          have hD1r : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
          have hdiff_eq : σ₁ - addVal v z₁ = ((K₁ : ℝ) + 1 / 4) * ε' := by dsimp only [σ₁, ε']; ring
          rw [hdiff_eq] at hρle; dsimp only [σ₁, fac] at hρle hmul_lt; nlinarith
        · have hρw : critRadius v p (linComb p allF w) (hact w hw0) = τ₁ := hρeq_symm.symm
          have hKgt : K₁ < topCritDeg v p (linComb p allF w) (hact w hw0) := hV₁_out_Kgt w hw0 hw_out hρw
          exact complement_shift_not_collapsed v p (hdeg_comb w) hK₁_ge1 hε'_pos
            (by have hDnn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D; nlinarith)
            (hact w hw0) hρw hKgt (hη₀_bound w hw0 hρw)
            hz₁_ne (by dsimp only [ε']; ring) hcol_w
      · -- Case `cD ≠ 0`: Automatic `W_2`-Demotion via Wave 3's `w2_demotion_not_collapsed`!!
        have hcol_W2_sh (a : Fin r₂) : IsCollapsedAt v p (w2Shift (W2_Y a) z₁).1 σ₁ := by
          dsimp only [w2Shift]
          rw [hW2_Y_fst a]
          exact hg₁_frozen (tOf a)
        rw [isCollapsedAt_w2SecondaryPoly_linComb_iff v p (fun a => w2Shift (W2_Y a) z₁) hcol_W2_sh cD _] at hcol_comb
        let W_c := w2LinComb p W2_Y (fun a => liftP p (cD a))
        rw [← wn_w2Shift_w2LinComb p W2_Y (fun a => liftP p (cD a)) z₁] at hcol_comb
        let wD : Fin m → ZMod p := ∑ a : Fin r₂, cD a • vY (tOf a)
        have hwD_V₁ : wD ∈ V₁ := V₁.sum_mem fun a _ => V₁.smul_mem _ (hY_spec (tOf a)).2.2.1
        have hwD_ne : wD ≠ 0 := by
          intro hz; apply hcD
          let cFull : Fin r → ZMod p := fun t =>
            if h : t ∈ demIdx then cD (eD ⟨t, h⟩) else 0
          have hcFull_sum : ∑ t : Fin r, cFull t • vY t = 0 := by
            have h1 : ∑ t : Fin r, cFull t • vY t = ∑ t ∈ demIdx, cFull t • vY t := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun t _ => ?_
              dsimp only [cFull]
              by_cases h : t ∈ demIdx
              · have h2 : 2 ≤ lenY t := (Finset.mem_filter.mp h).2
                simp [h, h2]
              · have h2 : ¬ 2 ≤ lenY t := fun hle => h (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hle⟩)
                simp [h, h2]
            rw [h1, ← Finset.sum_coe_sort demIdx]
            rw [← Equiv.sum_comp eD.symm]
            have h2 : ∑ a : Fin r₂, cFull (eD.symm a).1 • vY (eD.symm a).1 = wD := by
              refine Finset.sum_congr rfl fun a _ => ?_
              dsimp only [cFull, tOf]
              rw [dite_eq_left (eD.symm a).2]
              have heq : (⟨(eD.symm a).1, (eD.symm a).2⟩ : demIdx) = eD.symm a := Subtype.ext rfl
              rw [heq, Equiv.apply_symm_apply]
            rw [h2]; exact hz
          have h0 := hvY_ind cFull hcFull_sum
          ext a
          have ha := congrFun h0 (tOf a)
          dsimp only [cFull, tOf] at ha
          rw [dite_eq_left (eD.symm a).2] at ha
          have heq : (⟨(eD.symm a).1, (eD.symm a).2⟩ : demIdx) = eD.symm a := Subtype.ext rfl
          rw [heq, Equiv.apply_symm_apply] at ha
          exact ha
        have hWc_fst : W_c.1 = linComb p allF wD := by
          dsimp only [W_c, wD]
          rw [w2LinComb_fst, ← wn_linComb_comp_sum p allF (fun a => vY (tOf a)) cD]
          unfold linComb
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [modP_liftP, hW2_Y_fst a]
          have hzc : (zcast p (cD a) : Polynomial L) = Polynomial.C (zcast p (cD a) : L) := by
            rw [← ZMod.natCast_zmod_val (cD a), zcast_natCast, zcast_natCast, map_natCast]
          rw [hzc]; rfl
        have hWc_red : asReduce p W_c.1 = W_c.1 := by
          rw [hWc_fst]; unfold linComb; rw [asReduce_sum]
          refine Finset.sum_congr rfl fun i _ => by
            rw [asReduce_zcast_smul, show asReduce p (allF i) = allF i from hW'_red i]
        have hWc_0 : W_c.1.eval 0 = 0 := by rw [hWc_fst, linComb_eval]; simp [hallF_0]
        obtain ⟨hwDρ, hwDK, _, _⟩ := hV₁_props wD hwD_V₁ hwD_ne
        have hρ_eq_wD : critRadius v p W_c.1 (hWc_fst ▸ hact wD hwD_ne) = τ₁ := by simpa [hWc_fst] using hwDρ
        have hK_eq_wD : topCritDeg v p W_c.1 (hWc_fst ▸ hact wD hwD_ne) = K₁ := by simpa [hWc_fst] using hwDK
        have hε'_safe : ε' < ε_safe :=
          hε'_le.trans_lt (hε_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
        obtain ⟨hav1, hav2⟩ := hε_safe (cD, cZ) ε' hε'_pos hε'_safe
        exact w2_demotion_not_collapsed v p hWc_red hWc_0 (hWc_fst ▸ hdeg_comb wD)
          (hWc_fst ▸ hact wD hwD_ne) hρ_eq_wD hK_eq_wD
          (fun k hk hnd => by
            have h1 := hη₀_bound wD hwD_ne hwDρ k (by rwa [hwDK]) hnd
            rwa [← hWc_fst, hWc_red] at h1)
          hε'_pos (by have hDnn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D; nlinarith)
          hz₁_ne (by dsimp only [ε']; ring) hav1 hav2 hcol_comb
    -- Prepare adjusted targets for the recursive call!
    have hWY_z1_c0 (t : Fin r) : ASEq p ((wnEval p (W_Y t) z₁).coeff ⟨0, (hY_spec t).1⟩)
        ((ξ_Y t).coeff ⟨0, (hY_spec t).1⟩) := by
      rw [coeff_wnEval, hWY_coeff0 t]; exact hz₁_sol t
    choose η_dem hη_dem using fun a : Fin r₂ =>
      exists_wnVShift_eq_of_asEq_zero p (by have := htOf_ge2 a; omega : 1 ≤ lenY (tOf a))
        (asEq_symm p (hWY_z1_c0 (tOf a)))
    let ξ_new : ∀ idx : Fin (s + r₂), Wn p (len' idx) L :=
      Fin.addCases (motive := fun idx => Wn p (len' idx) L)
        (fun l => hlen'_left l ▸ (ξ_Z l - wnEval p (W_Z l) z₁))
        (fun a => hlen'_right a ▸ η_dem a)
    -- Verify total length drops strictly: `∑ len' = N - r < N`!
    have hN'_lt : (∑ idx : Fin (s + r₂), len' idx) < N := by
      have hdem_sum : ∑ a : Fin r₂, (lenY (tOf a) - 1) = ∑ t : Fin r, (lenY t - 1) := by
        have hfilt : ∑ t : Fin r, (lenY t - 1) = ∑ t ∈ demIdx, (lenY t - 1) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases h2 : 2 ≤ lenY t
          · simp [h2]
          · have h1 := (hY_spec t).1
            have heq1 : lenY t = 1 := by omega
            simp [heq1]
        rw [hfilt, ← Finset.sum_coe_sort demIdx]
        exact Equiv.sum_comp eD.symm (fun x : demIdx => lenY x.1 - 1)
      have hsub_r : (∑ t : Fin r, (lenY t - 1)) + r = ∑ t : Fin r, lenY t := by
        calc (∑ t : Fin r, (lenY t - 1)) + r
            = (∑ t : Fin r, (lenY t - 1)) + ∑ _t : Fin r, 1 := by simp
          _ = ∑ t : Fin r, ((lenY t - 1) + 1) := (Finset.sum_add_distrib).symm
          _ = ∑ t : Fin r, lenY t := Finset.sum_congr rfl fun t _ => Nat.sub_add_cancel (hY_spec t).1
      have htot : (∑ idx : Fin (s + r₂), len' idx) + r = N := by
        rw [Fin.sum_univ_add]
        simp only [len', Fin.append_left, Fin.append_right]
        rw [hdem_sum, add_assoc, hsub_r, add_comm, hsum_len, hN]
      omega
    -- Invoke Strong IH on `N' = ∑ len' < N`!
    obtain ⟨δ₂, hδ₂_gt, hδ₂_sol⟩ :=
      ih (∑ idx : Fin (s + r₂), len' idx) hN'_lt (s + r₂) len' hlen' rfl W_new σ₁ hW_new_0 hnew_bot ξ_new
    -- Combine `Z := z₁ + δ₂`!
    have hσ₁_gt_z₁ : addVal v z₁ < σ₁ := by
      have hK1r : (1 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK₁_ge1
      dsimp only [σ₁, ε']; nlinarith
    obtain ⟨hZ_ne, hZ_val⟩ := addVal_add_eq_of_hasValGt v hz₁_ne (hasValGt_mono v hσ₁_gt_z₁.le hδ₂_gt)
    have hZ_gt : HasValGt v (z₁ + δ₂) σ := by
      right; rw [hZ_val]
      have h1 : ε < τ₁ - σ := hε_lt.trans_le (min_le_left _ _)
      linarith
    -- Verify EVERY `W_Z l` and EVERY `W_Y t` at `Z = z₁ + δ₂`!
    have hWZ_sol (l : Fin s) : WnEq p (lenZ l) (wnEval p (W_Z l) (z₁ + δ₂)) (ξ_Z l) := by
      have hl := hδ₂_sol (Fin.castAdd r₂ l)
      simp only [W_new, ξ_new, Fin.addCases_left] at hl
      rw [hcast_eval, hcast_wnEq] at hl
      have hev : wnEval p (W_Z_sh l) δ₂ =
          wnEval p (W_Z l) (z₁ + δ₂) - wnEval p (W_Z l) z₁ := by
        dsimp only [W_Z_sh]; unfold wnEval; rw [map_sub]
        exact congrArg₂ (· - ·) (wnEval_shift p (W_Z l) z₁ δ₂) (wnEval_const p (wnEval p (W_Z l) z₁) δ₂)
      rw [hev] at hl
      have hadd := wnEq_add p hl (wnEq_refl p (wnEval p (W_Z l) z₁))
      simpa only [sub_add_cancel] using hadd
    have hWY_sol (t : Fin r) : WnEq p (lenY t) (wnEval p (W_Y t) (z₁ + δ₂)) (ξ_Y t) := by
      by_cases h2 : 2 ≤ lenY t
      · have ht_mem : t ∈ demIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ t, h2⟩
        let a : Fin r₂ := eD ⟨t, ht_mem⟩
        have hta : tOf a = t := congrArg Subtype.val (eD.symm_apply_apply ⟨t, ht_mem⟩)
        have hcol_t : IsCollapsedAt v p (shiftPoly ((W_Y t).coeff ⟨0, by omega⟩) z₁) σ₁ := by
          rw [hWY_coeff0 t]; exact hg₁_frozen t
        have hsec := wnSub_zero_eq_VShift_demote v p hHensel h2 hcol_t hδ₂_gt
        have hdem_a := hδ₂_sol (Fin.natAdd s a)
        simp only [W_new, ξ_new, Fin.addCases_right] at hdem_a
        rw [hcast_eval, hcast_wnEq] at hdem_a
        have hV_a : WnEq p (lenY (tOf a))
            (wnVShift p (by have := htOf_ge2 a; omega : 1 ≤ lenY (tOf a))
              (wnEval p (wnDemote p (htOf_ge2 a) (W_Y (tOf a)) z₁) δ₂))
            (wnVShift p (by have := htOf_ge2 a; omega : 1 ≤ lenY (tOf a)) (η_dem a)) :=
          (wnEq_VShift_iff p _ _ _).mpr hdem_a
        have hchain_a : WnEq p (lenY (tOf a))
            (wnVShift p (by have := htOf_ge2 a; omega : 1 ≤ lenY (tOf a))
              (wnEval p (wnDemote p (htOf_ge2 a) (W_Y (tOf a)) z₁) δ₂))
            (ξ_Y (tOf a) - wnEval p (W_Y (tOf a)) z₁) :=
          wnEq_trans p hV_a (wnEq_symm p (hη_dem a))
        have hchain_t : WnEq p (lenY t)
            (wnVShift p (by omega : 1 ≤ lenY t) (wnEval p (wnDemote p h2 (W_Y t) z₁) δ₂))
            (ξ_Y t - wnEval p (W_Y t) z₁) := by
          have hgen : ∀ (t₁ t₂ : Fin r) (heq : t₁ = t₂) (h2₁ : 2 ≤ lenY t₁) (h2₂ : 2 ≤ lenY t₂),
              WnEq p (lenY t₁) (wnVShift p (by omega : 1 ≤ lenY t₁) (wnEval p (wnDemote p h2₁ (W_Y t₁) z₁) δ₂))
                (ξ_Y t₁ - wnEval p (W_Y t₁) z₁) →
              WnEq p (lenY t₂) (wnVShift p (by omega : 1 ≤ lenY t₂) (wnEval p (wnDemote p h2₂ (W_Y t₂) z₁) δ₂))
                (ξ_Y t₂ - wnEval p (W_Y t₂) z₁) := by
            intro t₁ t₂ heq _ _ h; subst heq; exact h
          exact hgen (tOf a) t hta (htOf_ge2 a) h2 hchain_a
        have hdiff := wnEq_trans p hsec hchain_t
        have hadd := wnEq_add p hdiff (wnEq_refl p (wnEval p (W_Y t) z₁))
        simpa only [sub_add_cancel] using hadd
      · have h1 : lenY t = 1 := by have := (hY_spec t).1; omega
        have hfr := isCollapsedAt_eval_asEq v p hHensel (hg₁_frozen t) hδ₂_gt
        simp only [shiftPoly_eval, add_zero] at hfr
        have has := asEq_trans p hfr (hz₁_sol t)
        have hcoeff_eq : ∀ {n_k : ℕ} (hn1 : n_k = 1) (hn : 1 ≤ n_k) (x y : Wn p n_k L),
            ASEq p (x.coeff ⟨0, hn⟩) (y.coeff ⟨0, hn⟩) →
            WnEq p n_k x y := by
          intro n_k hn1 hn x y hxy
          subst hn1
          exact (wnEq_one_iff p x y).mpr hxy
        apply hcoeff_eq h1 (hY_spec t).1
        rw [coeff_wnEval, hWY_coeff0 t]
        exact has
    -- Reconstruct EVERY `W' i` by downward induction on `d` (proving `∀ i, M - d < len i → solved`)!
    have hW'_down : ∀ d : ℕ, ∀ i : Fin m, M - d < len i →
        WnEq p (len i) (wnEval p (W' i) (z₁ + δ₂)) (ξ i) := by
      intro d
      induction d with
      | zero =>
        intro i hi
        have := hM i; omega
      | succ d ihd =>
        intro i₀ hi₀
        by_cases hgt : M - d < len i₀
        · exact ihd i₀ hgt
        · let k := len i₀
          have hk_ge1 : 1 ≤ k := hlen i₀
          have hk_eq : k = M - d := by omega
          have hgt_solved : ∀ j : Fin m, k < len j →
              WnEq p (len j) (wnEval p (W' j) (z₁ + δ₂)) (ξ j) :=
            fun j hj => ihd j (by omega)
          -- Span `e_{i₀}` on slice `k` over `ZMod (p^k)` via `zmod_ppow_span_on_slice`!
          let ei₀ : Fin m → ZMod (p ^ k) := fun j => if j = i₀ then 1 else 0
          obtain ⟨cY, cZ, hcY_sup, hcZ_sup, hspan_i₀⟩ :=
            zmod_ppow_span_on_slice p hk_ge1 len lenY vY lenZ vZ (hslice_span k) ei₀
          -- For every `t` with `lenY t = k`, split `vY t` into `len = k` part + `len > k` part!
          let vY_eq : Fin r → (Fin m → ZMod (p ^ k)) := fun t j =>
            if len j = k then liftPn p k (vY t j) else 0
          let vY_gt : Fin r → (Fin m → ZMod (p ^ k)) := fun t j =>
            if k < len j then liftPn p k (vY t j) else 0
          have hvY_eq_sol (t : Fin r) (htk : lenY t = k) :
              WnEq p k (wnMixedComb p (fun j => wnEval p (W' j) (z₁ + δ₂)) (vY_eq t))
                (wnMixedComb p ξ (vY_eq t)) := by
            have hsum_split : (fun j : Fin m => liftPn p k (vY t j)) = vY_eq t + vY_gt t := by
              ext j
              simp only [Pi.add_apply, vY_eq, vY_gt]
              by_cases hjk : len j = k
              · simp [hjk]
              · by_cases hjgt : k < len j
                · simp [hjk, hjgt]
                · have hjlt : len j < lenY t := by omega
                  rw [(hY_spec t).2.2.2 j hjlt]
                  simp [hjk, hjgt, liftPn]
            have hfull_t : WnEq p k
                (wnMixedComb p (fun j => wnEval p (W' j) (z₁ + δ₂)) (fun j => liftPn p k (vY t j)))
                (wnMixedComb p ξ (fun j => liftPn p k (vY t j))) := by
              have ht := hWY_sol t
              have hev_t : wnEval p (W_Y t) (z₁ + δ₂) =
                  wnMixedComb p (fun j => wnEval p (W' j) (z₁ + δ₂)) (fun j => liftPn p (lenY t) (vY t j)) :=
                wnMixedComb_map p (Polynomial.evalRingHom (z₁ + δ₂)) W' _
              rw [hev_t] at ht
              have hgen : ∀ {a b : ℕ} (hab : a = b),
                  WnEq p a (wnMixedComb p (fun j => wnEval p (W' j) (z₁ + δ₂)) (fun j => liftPn p a (vY t j)))
                    (wnMixedComb p ξ (fun j => liftPn p a (vY t j))) →
                  WnEq p b (wnMixedComb p (fun j => wnEval p (W' j) (z₁ + δ₂)) (fun j => liftPn p b (vY t j)))
                    (wnMixedComb p ξ (fun j => liftPn p b (vY t j))) := by
                intro a b hab h; subst hab; exact h
              exact hgen htk ht
            have hgt_t : WnEq p k
                (wnMixedComb p (fun j => wnEval p (W' j) (z₁ + δ₂)) (vY_gt t))
                (wnMixedComb p ξ (vY_gt t)) := by
              apply wnMixedComb_wnEq p (vY_gt t)
              intro j _ hjne
              have hjgt : k < len j := by
                by_contra hnot; exact hjne (ite_eq_right hnot)
              exact hgt_solved j hjgt
            rw [hsum_split, wnMixedComb_add, wnMixedComb_add] at hfull_t
            have hsub := wnEq_sub p hfull_t hgt_t
            simpa only [add_sub_cancel_right] using hsub
          let vZ_lift : Fin s → (Fin m → ZMod (p ^ k)) := fun l j => liftPn p k (vZ l j)
          have hvZ_sol (l : Fin s) (hlk : lenZ l = k) :
              WnEq p k (wnMixedComb p (fun j => wnEval p (W' j) (z₁ + δ₂)) (vZ_lift l))
                (wnMixedComb p ξ (vZ_lift l)) := by
            have hl := hWZ_sol l
            have hev_l : wnEval p (W_Z l) (z₁ + δ₂) =
                wnMixedComb p (fun j => wnEval p (W' j) (z₁ + δ₂)) (fun j => liftPn p (lenZ l) (vZ l j)) :=
              wnMixedComb_map p (Polynomial.evalRingHom (z₁ + δ₂)) W' _
            rw [hev_l] at hl
            have hgen : ∀ {a b : ℕ} (hab : a = b),
                WnEq p a (wnMixedComb p (fun j => wnEval p (W' j) (z₁ + δ₂)) (fun j => liftPn p a (vZ l j)))
                  (wnMixedComb p ξ (fun j => liftPn p a (vZ l j))) →
                WnEq p b (wnMixedComb p (fun j => wnEval p (W' j) (z₁ + δ₂)) (fun j => liftPn p b (vZ l j)))
                  (wnMixedComb p ξ (fun j => liftPn p b (vZ l j))) := by
              intro a b hab h; subst hab; exact h
            exact hgen hlk hl
          -- Combine `∑ cY t • vY_eq t + ∑ cZ l • vZ_lift l = ei₀`!
          have hvec_eq : (∑ t : Fin r, cY t • vY_eq t) + (∑ l : Fin s, cZ l • vZ_lift l) = ei₀ := by
            ext j
            by_cases hjk : len j = k
            · have hsp := hspan_i₀ j hjk
              rw [hsp]
              simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vY_eq, vZ_lift, hjk, ↓reduceIte]
            · have hne_i₀ : j ≠ i₀ := fun h => hjk (h ▸ rfl)
              simp only [ei₀, ite_eq_right hne_i₀, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              have h1 : ∑ t : Fin r, cY t * vY_eq t j = 0 :=
                Finset.sum_eq_zero fun t _ => by simp [vY_eq, hjk]
              have h2 : ∑ l : Fin s, cZ l * vZ_lift l j = 0 :=
                Finset.sum_eq_zero fun l _ => by
                  by_cases hlk : lenZ l = k
                  · dsimp only [vZ_lift]
                    rw [show vZ l j = 0 from (hZ_spec l).2.2 j (by omega)]
                    simp [liftPn]
                  · rw [hcZ_sup l hlk, zero_mul]
              rw [h1, h2, add_zero]
          have hcomb_ei₀ (F : ∀ j : Fin m, Wn p (len j) L) : wnMixedComb p F ei₀ = F i₀ := by
            unfold wnMixedComb
            rw [Finset.sum_eq_single i₀]
            · simp only [ei₀, ↓reduceIte, wnZsmul_one]
              rw [dite_eq_left (le_rfl : k ≤ len i₀)]
              ext r_idx; rw [TruncatedWittVector.coeff_truncate]; rfl
            · intro j _ hji
              simp only [ei₀, ite_eq_right hji]
              split_ifs
              · exact wnZsmul_zero p k _
              · rfl
            · intro h; exact absurd (Finset.mem_univ i₀) h
          rw [← hcomb_ei₀ (fun j => wnEval p (W' j) (z₁ + δ₂)), ← hcomb_ei₀ ξ, ← hvec_eq,
            wnMixedComb_add, wnMixedComb_add, ← wnMixedComb_comp_sum, ← wnMixedComb_comp_sum,
            ← wnMixedComb_comp_sum, ← wnMixedComb_comp_sum]
          apply wnEq_add
          · unfold wnLinComb; apply wnEq_sum; intro t _
            by_cases htk : lenY t = k
            · exact wnEq_zsmul p (cY t) (hvY_eq_sol t htk)
            · rw [hcY_sup t htk, wnZsmul_zero, wnZsmul_zero]; exact wnEq_refl p 0
          · unfold wnLinComb; apply wnEq_sum; intro l _
            by_cases hlk : lenZ l = k
            · exact wnEq_zsmul p (cZ l) (hvZ_sol l hlk)
            · rw [hcZ_sup l hlk, wnZsmul_zero, wnZsmul_zero]; exact wnEq_refl p 0
    refine ⟨z₁ + δ₂, hZ_gt, fun i => ?_⟩
    have hW'_sol := hW'_down M i (by have := hlen i; omega)
    exact wnEq_trans p (hW_W'_eval i (z₁ + δ₂)) hW'_sol

end WnMultiRowSurjective

/-! ### Section 5: Main Theorem — Exact Coupled All-Length `W_n` Image Theorem -/

section MainTheorems

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]

omit [CharP L p] [PerfectRing L p] in
/-- Any element `u : ZMod (p^n)` with `modPn u ≠ 0` is a unit in `ZMod (p^n)`. -/
private lemma zmod_ppow_unit_of_modPn_ne_zero {n : ℕ} (hn : 1 ≤ n) {u : ZMod (p ^ n)}
    (hu : modPn p hn u ≠ 0) : ∃ uinv : ZMod (p ^ n), uinv * u = 1 := by
  have : NeZero (p ^ n) := ⟨(pow_pos (Fact.out : p.Prime).pos n).ne'⟩
  -- Let `a := liftPn n (modPn u)⁻¹`, so `a * u = 1 - r` with `p ∣ r`, hence `r^n = 0`!
  let a : ZMod (p ^ n) := liftPn p n (modPn p hn u)⁻¹
  let r : ZMod (p ^ n) := 1 - a * u
  have hr_mod : modPn p hn r = 0 := by
    dsimp only [r, a]
    rw [map_sub, map_one, map_mul, modPn_liftPn p hn, inv_mul_cancel₀ hu, sub_self]
  have hr_dvd : (p : ZMod (p ^ n)) ∣ r := by
    rw [show (p : ZMod (p ^ n)) = (p : ZMod (p ^ n)) ^ 1 by rw [pow_one],
      zmod_ppow_dvd_iff p hn, pow_one]
    have hval : modPn p hn (r.val : ZMod (p ^ n)) = 0 := by rwa [ZMod.natCast_zmod_val]
    rw [map_natCast] at hval
    exact (ZMod.natCast_eq_zero_iff _ p).mp hval
  have hr_nilp : r ^ n = 0 := by
    rcases hr_dvd with ⟨q, hq⟩
    rw [hq, mul_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  refine ⟨(∑ j ∈ Finset.range n, r ^ j) * a, ?_⟩
  rw [mul_assoc, show a * u = 1 - r by dsimp only [r]; ring]
  have hgeom : (∑ j ∈ Finset.range n, r ^ j) * (1 - r) = 1 - r ^ n := by
    have h := geom_sum_mul r n
    calc (∑ j ∈ Finset.range n, r ^ j) * (1 - r)
        = -((∑ j ∈ Finset.range n, r ^ j) * (r - 1)) := by ring
      _ = -(r ^ n - 1) := by rw [h]
      _ = 1 - r ^ n := by ring
  rw [hgeom, hr_nilp, sub_zero]

/-- **MAIN THEOREM (`exact_coupled_Wn_image` — All-Length Survival of Coupled `W_n` Coset Image):**
Over ANY perfect rank-1 valued field `(L, v)` of characteristic `p` with `𝔪_L ⊆ ℘_1(L)` and
nontrivial valuation (covering both `𝔽_q((t))^perf` and `\widehat{𝔽_q((t))^perf}`), for EVERY
Witt length `n ≥ 1`, the joint image of `m` arbitrary coupled polynomial length-`n` Witt rows
`W_1(x), ..., W_m(x) ∈ W_n(L[X])` on an open ball `B°(x₀, r)` in `(W_n(L) / ℘_n(W_n(L)))^m` is
**EXACTLY** the `ℤ/p^nℤ`-submodule coset cut out by `wnCollapsedSubmodule v p (shift W x₀) r`! -/
theorem exact_coupled_Wn_image
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {n m : ℕ} (hn : 1 ≤ n)
    (W : Fin m → Wn p n (Polynomial L)) (x₀ : L) (r : ℝ) (ξ : Fin m → Wn p n L) :
    (∃ x : L, HasValGt v (x - x₀) r ∧ ∀ i : Fin m, WnEq p n (wnEval p (W i) x) (ξ i)) ↔
    (∀ c ∈ wnCollapsedSubmodule v p (fun i => wnShift p (W i) x₀) r,
      WnEq p n (wnLinComb p (fun i => wnEval p (W i) x₀) c) (wnLinComb p ξ c)) := by
  classical
  have : NeZero (p ^ n) := ⟨(pow_pos (Fact.out : p.Prime).pos n).ne'⟩
  constructor
  · rintro ⟨x, hx, hsol⟩ c hc
    have hcon := coupled_Wn_submodule_constraint v p hHensel W x₀ r hx hc
    have hξ : WnEq p n (wnLinComb p (fun i => wnEval p (W i) x) c) (wnLinComb p ξ c) :=
      wnEq_linComb p c hsol
    exact wnEq_trans p (wnEq_symm p hcon) hξ
  · intro haff
    let W_sh : Fin m → Wn p n (Polynomial L) := fun i => wnShift p (W i) x₀
    let V := wnCollapsedSubmodule v p W_sh r
    obtain ⟨e, a, ha_le, he_V, hspan, hmem_iff⟩ := zmod_ppow_submodule_split p hn V
    let raw : Fin m → Wn p n (Polynomial L) := fun i => wnLinComb p W_sh (e i)
    let red : Fin m → Wn p n (Polynomial L) := fun i => wnReduce p (raw i)
    have hraw_eval0 (c : Fin m → ZMod (p ^ n)) :
        wnEval p (wnLinComb p W_sh c) 0 = wnLinComb p (fun i => wnEval p (W i) x₀) c := by
      unfold wnEval; rw [wnLinComb_map]
      refine congrArg (fun f => wnLinComb p f c) (funext fun i => ?_)
      change wnEval p (wnShift p (W i) x₀) 0 = wnEval p (W i) x₀
      rw [wnEval_shift, add_zero]
    have hraw_eval_z (z : L) (c : Fin m → ZMod (p ^ n)) :
        wnEval p (wnLinComb p W_sh c) z = wnLinComb p (fun i => wnEval p (W i) (x₀ + z)) c := by
      unfold wnEval; rw [wnLinComb_map]
      refine congrArg (fun f => wnLinComb p f c) (funext fun i => ?_)
      change wnEval p (wnShift p (W i) x₀) z = wnEval p (W i) (x₀ + z)
      rw [wnEval_shift]
    -- Every `i` has coordinates `0 .. n - a i - 1` of `red i` `W_1`-collapsed at `r`!
    have hred_col_lt (i : Fin m) (j : Fin n) (hj : j.1 < n - a i) :
        IsCollapsedAt v p ((red i).coeff j) r := by
      have hcol_p : IsWnCollapsedAt v p (wnZsmul p n ((p : ZMod (p ^ n)) ^ (a i)) (raw i)) r := by
        have hmem := he_V i
        change IsWnCollapsedAt v p (wnLinComb p W_sh ((p : ZMod (p ^ n)) ^ (a i) • e i)) r at hmem
        rwa [wnLinComb_smul] at hmem
      rw [isWnCollapsedAt_p_pow_zsmul_iff v p (ha_le i)] at hcol_p
      have htr := hcol_p ⟨j.1, hj⟩
      rw [← wnReduce_truncate p (Nat.sub_le n (a i)), TruncatedWittVector.coeff_truncate] at htr
      have hfi : Fin.castLE (Nat.sub_le n (a i)) ⟨j.1, hj⟩ = j := Fin.ext rfl
      rwa [hfi] at htr
    -- Collect live indices `1 ≤ a i` and form their mixed-length tail system `(lenL, T_row)`!
    let liveIdx : Finset (Fin m) := Finset.univ.filter fun i => 1 ≤ a i
    let q : ℕ := liveIdx.card
    let eL : liveIdx ≃ Fin q := liveIdx.equivFin
    let iOf : Fin q → Fin m := fun t => (eL.symm t).1
    let lenL : Fin q → ℕ := fun t => a (iOf t)
    have hlenL (t : Fin q) : 1 ≤ lenL t := (Finset.mem_filter.mp (eL.symm t).2).2
    have hsub_len (t : Fin q) : n - (n - lenL t) = lenL t := Nat.sub_sub_self (ha_le (iOf t))
    have hcast_eval : ∀ {a₁ b₁ : ℕ} (h : a₁ = b₁) (X : Wn p a₁ (Polynomial L)) (z : L),
        wnEval p (h ▸ X : Wn p b₁ (Polynomial L)) z = h ▸ wnEval p X z := by
      intro a₁ b₁ h X z; subst h; rfl
    have hcast_coeff0 : ∀ {a₁ b₁ : ℕ} (h : a₁ = b₁) (ha₁ : 1 ≤ a₁) (hb₁ : 1 ≤ b₁)
        (X : Wn p a₁ (Polynomial L)),
        (h ▸ X : Wn p b₁ (Polynomial L)).coeff ⟨0, hb₁⟩ = X.coeff ⟨0, ha₁⟩ := by
      intro a₁ b₁ h ha₁ hb₁ X; subst h; rfl
    have hcast_wnEq : ∀ {a₁ b₁ : ℕ} (h : a₁ = b₁) (X Y : Wn p a₁ L),
        WnEq p b₁ (h ▸ X : Wn p b₁ L) (h ▸ Y : Wn p b₁ L) ↔ WnEq p a₁ X Y := by
      intro a₁ b₁ h X Y; subst h; exact Iff.rfl
    have hcast_zero : ∀ {a₁ b₁ : ℕ} (h : a₁ = b₁), (h ▸ (0 : Wn p a₁ L) : Wn p b₁ L) = 0 := by
      intro a₁ b₁ h; subst h; rfl
    let T_row : ∀ t : Fin q, Wn p (lenL t) (Polynomial L) :=
      fun t => hsub_len t ▸ wnTail p (Nat.sub_le n (lenL t)) (red (iOf t))
    have hT_eval0 (t : Fin q) : wnEval p (T_row t) 0 = 0 := by
      dsimp only [T_row]
      rw [hcast_eval]
      have h0 : wnEval p (wnTail p (Nat.sub_le n (lenL t)) (red (iOf t))) 0 = 0 := by
        ext j
        rw [coeff_wnEval, coeff_wnTail, TruncatedWittVector.coeff_zero]
        have h := congrArg (fun z => z.coeff ⟨j.1 + (n - lenL t), by omega⟩) (wnReduce_eval_zero p (raw (iOf t)))
        simpa only [coeff_wnEval, TruncatedWittVector.coeff_zero] using h
      rw [h0]; exact hcast_zero (hsub_len t)
    have hT_coeff0 (t : Fin q) :
        (T_row t).coeff ⟨0, hlenL t⟩ = (red (iOf t)).coeff ⟨n - lenL t, by have := hlenL t; omega⟩ := by
      dsimp only [T_row]
      rw [hcast_coeff0 (hsub_len t) (by have := hlenL t; have := ha_le (iOf t); omega) (hlenL t),
        coeff_wnTail]
      congr 1; exact Fin.ext (by simp)
    -- Verify joint `W_1`-non-resonance of `(T_row t).coeff 0` at `r`!
    have hT_bot : collapsedSubspace v p (fun t => (T_row t).coeff ⟨0, hlenL t⟩) r = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro c hc
      let d : Fin m → ZMod (p ^ n) := fun i =>
        if h : i ∈ liveIdx then (p : ZMod (p ^ n)) ^ (a i - 1) * liftPn p n (c (eL ⟨i, h⟩)) else 0
      -- Prove `∑ i, d i • e i ∈ V`!
      have hd_in_V : (∑ i : Fin m, d i • e i) ∈ V := by
        change IsWnCollapsedAt v p (wnLinComb p W_sh (∑ i : Fin m, d i • e i)) r
        rw [← wnLinComb_comp_sum p W_sh e d]
        -- Decompose each `wnZsmul p n (d i) (raw i)` into a `W_n`-collapsed part + `V^{n-1}([c_i * T_0])`!
        let topPoly : Fin m → Polynomial L := fun i =>
          if h : i ∈ liveIdx then
            (zcast p (c (eL ⟨i, h⟩)) : Polynomial L) * (T_row (eL ⟨i, h⟩)).coeff ⟨0, hlenL _⟩
          else 0
        have hterm_col (i : Fin m) :
            IsWnCollapsedAt v p
              (wnZsmul p n (d i) (raw i) -
                wnVShift p (Nat.sub_le n 1) (wnTeich p (n - (n - 1)) (topPoly i))) r := by
          by_cases hi : i ∈ liveIdx
          · have hai1 : 1 ≤ a i := (Finset.mem_filter.mp hi).2
            have hai_le : a i ≤ n := ha_le i
            let t : Fin q := eL ⟨i, hi⟩
            have hit : iOf t = i := congrArg Subtype.val (eL.symm_apply_apply ⟨i, hi⟩)
            have hdi : d i = liftPn p n (c t) * (p : ZMod (p ^ n)) ^ (a i - 1) := by
              dsimp only [d]; rw [dite_eq_left hi, mul_comm]
            have htop : topPoly i = (zcast p (c t) : Polynomial L) * (red i).coeff ⟨n - a i, by omega⟩ := by
              dsimp only [topPoly]; rw [dite_eq_left hi, hT_coeff0 t]
              have hgen : ∀ (i₁ i₂ : Fin m) (heq : i₁ = i₂) (h1 : n - a i₁ < n) (h2 : n - a i₂ < n),
                  (red i₁).coeff ⟨n - a i₁, h1⟩ = (red i₂).coeff ⟨n - a i₂, h2⟩ := by
                intro i₁ i₂ heq _ _; subst heq; rfl
              exact congrArg ((zcast p (c t) : Polynomial L) * ·) (hgen (iOf t) i hit _ _)
            -- Reduce `wnZsmul (p^{a i - 1}) (raw i)` via `wnReduce_p_pow_zsmul`!
            have hki_le : a i - 1 ≤ n := by omega
            set X : Wn p n (Polynomial L) :=
              wnVShift p hki_le (TruncatedWittVector.truncate (Nat.sub_le n (a i - 1)) (red i))
            have hX_eq_red : wnReduce p (wnZsmul p n ((p : ZMod (p ^ n)) ^ (a i - 1)) (raw i)) = X := by
              rw [wnReduce_p_pow_zsmul p hki_le (raw i), ← wnReduce_truncate p (Nat.sub_le n (a i - 1))]
            -- Split `X = init (n - 1) X + V^{n - 1} (tail (n - 1) X)`!
            have hX_split := wn_init_add_VShift p (Nat.sub_le n 1) X
            have htailX : wnTail p (Nat.sub_le n 1) X =
                wnTeich p (n - (n - 1)) ((red i).coeff ⟨n - a i, by omega⟩) := by
              apply TruncatedWittVector.ext; intro j
              have hj0 : j.1 = 0 := by omega
              rw [coeff_wnTail, coeff_wnTeich, ite_eq_left hj0]
              dsimp only [X]
              rw [coeff_wnVShift, dite_eq_left (by omega : a i - 1 ≤ j.1 + (n - 1)),
                TruncatedWittVector.coeff_truncate]
              congr 1; apply Fin.ext; simp only [Fin.val_castLE]; omega
            have hinitX_col : IsWnCollapsedAt v p (wnInit p (Nat.sub_le n 1) X) r := by
              apply isWnCollapsedAt_of_polyBallSubring v p
              · ext j; rw [coeff_wnEval, coeff_wnInit, TruncatedWittVector.coeff_zero]
                split_ifs with hlt
                · dsimp only [X]; rw [coeff_wnVShift]
                  split_ifs with hge
                  · rw [TruncatedWittVector.coeff_truncate]
                    have h := congrArg (fun z => z.coeff (Fin.castLE (Nat.sub_le n (a i - 1)) ⟨j.1 - (a i - 1), by omega⟩))
                      (wnReduce_eval_zero p (raw i))
                    simpa only [coeff_wnEval, TruncatedWittVector.coeff_zero] using h
                  · exact Polynomial.eval_zero
                · exact Polynomial.eval_zero
              · intro j; rw [coeff_wnInit]
                split_ifs with hlt
                · dsimp only [X]; rw [coeff_wnVShift]
                  split_ifs with hge
                  · rw [TruncatedWittVector.coeff_truncate]
                    let j' : Fin n := Fin.castLE (Nat.sub_le n (a i - 1)) ⟨j.1 - (a i - 1), by omega⟩
                    have hred_j := wnReduce_coord_reduced p (raw i) j'
                    have h0_j : ((red i).coeff j').coeff 0 = 0 := by
                      rw [Polynomial.coeff_zero_eq_eval_zero]
                      have h := congrArg (fun z => z.coeff j') (wnReduce_eval_zero p (raw i))
                      simpa only [coeff_wnEval, TruncatedWittVector.coeff_zero] using h
                    have hcol_j := hred_col_lt i j' (by dsimp only [j']; simp only [Fin.val_castLE]; omega)
                    intro deg
                    have hge_d := asReduce_all_ge_of_collapsed v p h0_j hcol_j deg
                    rwa [hred_j] at hge_d
                  · exact (polyBallSubring v r).zero_mem
                · exact (polyBallSubring v r).zero_mem
            -- Now scale by `liftPn p n (c t)`!
            have hred_diff : ∃ U : Wn p n (Polynomial L), wnEval p U 0 = 0 ∧
                wnZsmul p n ((p : ZMod (p ^ n)) ^ (a i - 1)) (raw i) -
                  wnConst p (wnEval p (wnZsmul p n ((p : ZMod (p ^ n)) ^ (a i - 1)) (raw i)) 0) - X =
                wnWp p n U := by
              rw [← hX_eq_red]
              exact wnReduce_sub_inWnWP p _
            rcases hred_diff with ⟨U, hU0, hU⟩
            have hscaled_col : IsWnCollapsedAt v p
                (wnZsmul p n (liftPn p n (c t)) (wnInit p (Nat.sub_le n 1) X)) r :=
              isWnCollapsedAt_zsmul v p (liftPn p n (c t)) hinitX_col
            have htop_scale : wnZsmul p n (liftPn p n (c t))
                (wnVShift p (Nat.sub_le n 1) (wnTail p (Nat.sub_le n 1) X)) =
                wnVShift p (Nat.sub_le n 1) (wnTeich p (n - (n - 1)) (topPoly i)) := by
              rw [htailX, wnZsmul_VShift_top p hn, modPn_liftPn p hn, htop]
            have hX_sub : wnZsmul p n (liftPn p n (c t)) X -
                wnVShift p (Nat.sub_le n 1) (wnTeich p (n - (n - 1)) (topPoly i)) =
                wnZsmul p n (liftPn p n (c t)) (wnInit p (Nat.sub_le n 1) X) := by
              conv_lhs => rw [← hX_split]
              rw [wnZsmul_add, htop_scale, add_sub_cancel_right]
            -- Relate `wnReduce` of our target to `wnReduce` of `wnZsmul (liftPn (c t)) (wnInit X)`!
            have hreq : wnReduce p (wnZsmul p n (d i) (raw i) -
                  wnVShift p (Nat.sub_le n 1) (wnTeich p (n - (n - 1)) (topPoly i))) =
                wnReduce p (wnZsmul p n (liftPn p n (c t)) (wnInit p (Nat.sub_le n 1) X)) := by
              apply wnReduce_eq_of_wnEq_poly_zero p (U := wnZsmul p n (liftPn p n (c t)) U)
              · unfold wnEval at hU0 ⊢; rw [wnMap_zsmul, hU0, wnZsmul_zero_el]
              · have htop0 : wnEval p (wnVShift p (Nat.sub_le n 1)
                    (wnTeich p (n - (n - 1)) (topPoly i))) 0 = 0 := by
                  ext j; rw [coeff_wnEval, coeff_wnVShift, TruncatedWittVector.coeff_zero]
                  split_ifs with hge
                  · rw [coeff_wnTeich]; split_ifs with hj0
                    · rw [htop, Polynomial.eval_mul]
                      have h := congrArg (fun z => z.coeff ⟨n - a i, by omega⟩) (wnReduce_eval_zero p (raw i))
                      simp only [coeff_wnEval, TruncatedWittVector.coeff_zero] at h
                      rw [h, mul_zero]
                    · exact Polynomial.eval_zero
                  · exact Polynomial.eval_zero
                have hinit0 : wnEval p (wnZsmul p n (liftPn p n (c t)) (wnInit p (Nat.sub_le n 1) X)) 0 = 0 := by
                  have h0i : wnEval p (wnInit p (Nat.sub_le n 1) X) 0 = 0 := by
                    ext l; rw [coeff_wnEval, coeff_wnInit, TruncatedWittVector.coeff_zero]
                    split_ifs
                    · dsimp only [X]; rw [coeff_wnVShift]; split_ifs
                      · rw [TruncatedWittVector.coeff_truncate]
                        have h := congrArg (fun z => z.coeff (Fin.castLE (Nat.sub_le n (a i - 1)) ⟨l.1 - (a i - 1), by omega⟩))
                          (wnReduce_eval_zero p (raw i))
                        simpa only [coeff_wnEval, TruncatedWittVector.coeff_zero] using h
                      · exact Polynomial.eval_zero
                    · exact Polynomial.eval_zero
                  unfold wnEval; rw [wnMap_zsmul]
                  change wnZsmul p n (liftPn p n (c t)) (wnEval p (wnInit p (Nat.sub_le n 1) X) 0) = 0
                  rw [h0i, wnZsmul_zero_el]
                rw [hinit0, show wnConst p (0 : Wn p n L) = 0 from map_zero _, sub_zero,
                  ← hX_sub, hdi, wnZsmul_mul_scalar]
                have hc_eval : wnConst p (wnEval p (wnZsmul p n (liftPn p n (c t))
                    (wnZsmul p n ((p : ZMod (p ^ n)) ^ (a i - 1)) (raw i)) -
                    wnVShift p (Nat.sub_le n 1) (wnTeich p (n - (n - 1)) (topPoly i))) 0) =
                    wnZsmul p n (liftPn p n (c t))
                      (wnConst p (wnEval p (wnZsmul p n ((p : ZMod (p ^ n)) ^ (a i - 1)) (raw i)) 0)) := by
                  have htop0' : wnMap p n (Polynomial.evalRingHom 0)
                      (wnVShift p (Nat.sub_le n 1) (wnTeich p (n - (n - 1)) (topPoly i))) = 0 := htop0
                  unfold wnConst wnEval
                  rw [map_sub, htop0', sub_zero, wnMap_zsmul, wnMap_zsmul]
                rw [hc_eval]
                have hwp_z : wnWp p n (wnZsmul p n (liftPn p n (c t)) U) =
                    wnZsmul p n (liftPn p n (c t)) (wnWp p n U) := by
                  unfold wnZsmul; exact map_nsmul _ _ _
                rw [hwp_z, ← hU, wnZsmul_sub, wnZsmul_sub]; abel
            unfold IsWnCollapsedAt; rw [hreq]; exact hscaled_col
          · have hdi0 : d i = 0 := by dsimp only [d]; exact dite_eq_right hi
            have htop0 : topPoly i = 0 := by dsimp only [topPoly]; exact dite_eq_right hi
            rw [hdi0, htop0, wnZsmul_zero, wnTeich_zero, map_zero, sub_self]
            exact isWnCollapsedAt_zero v p r
        -- Sum `hterm_col` over `i : Fin m` and add `V^{n-1}([∑ topPoly i])`!
        have hsum_col : ∀ (s : Finset (Fin m)) (F : Fin m → Wn p n (Polynomial L)),
            (∀ i ∈ s, IsWnCollapsedAt v p (F i) r) → IsWnCollapsedAt v p (∑ i ∈ s, F i) r := by
          intro s F hF
          induction s using Finset.induction_on with
          | empty => simpa using isWnCollapsedAt_zero v p r
          | insert x s hx ihs =>
            rw [Finset.sum_insert hx]
            exact isWnCollapsedAt_add v p (hF x (Finset.mem_insert_self x s))
              (ihs fun i hi => hF i (Finset.mem_insert_of_mem hi))
        have hdiff_col : IsWnCollapsedAt v p
            (wnLinComb p raw d - wnVShift p (Nat.sub_le n 1) (wnTeich p (n - (n - 1)) (∑ i : Fin m, topPoly i))) r := by
          have hrew : wnLinComb p raw d -
              wnVShift p (Nat.sub_le n 1) (wnTeich p (n - (n - 1)) (∑ i : Fin m, topPoly i)) =
              ∑ i : Fin m, (wnZsmul p n (d i) (raw i) -
                wnVShift p (Nat.sub_le n 1) (wnTeich p (n - (n - 1)) (topPoly i))) := by
            rw [Finset.sum_sub_distrib]; unfold wnLinComb; congr 1
            have hteich_sum : ∀ (s : Finset (Fin m)) (g : Fin m → Polynomial L),
                wnVShift p (Nat.sub_le n 1) (wnTeich p (n - (n - 1)) (∑ i ∈ s, g i)) =
                  ∑ i ∈ s, wnVShift p (Nat.sub_le n 1) (wnTeich p (n - (n - 1)) (g i)) := by
              intro s g; induction s using Finset.induction_on with
              | empty => simp [wnTeich_zero]
              | insert x s hx ihs =>
                rw [Finset.sum_insert hx, Finset.sum_insert hx, ← ihs, ← map_add]
                congr 1; apply TruncatedWittVector.ext; intro j
                have hj0 : j.1 = 0 := by omega
                have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
                rw [hj_eq, coeff_zero_add p (by omega : 1 ≤ n - (n - 1)), coeff_wnTeich,
                  coeff_wnTeich, coeff_wnTeich]; simp
            exact hteich_sum Finset.univ topPoly
          rw [hrew]; exact hsum_col Finset.univ _ fun i _ => hterm_col i
        have htop_sum_eq : ∑ i : Fin m, topPoly i = linComb p (fun t => (T_row t).coeff ⟨0, hlenL t⟩) c := by
          have h1 : ∑ i : Fin m, topPoly i = ∑ i ∈ liveIdx, topPoly i := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [topPoly]
            by_cases h : i ∈ liveIdx
            · have h1' : 1 ≤ a i := (Finset.mem_filter.mp h).2
              simp [h, h1']
            · have h1' : ¬ 1 ≤ a i := fun hle => h (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩)
              simp [h, h1']
          rw [h1, ← Finset.sum_coe_sort liveIdx, ← Equiv.sum_comp eL.symm]
          unfold linComb
          refine Finset.sum_congr rfl fun t _ => ?_
          dsimp only [topPoly]
          rw [dite_eq_left (eL.symm t).2]
          have hsub : (⟨(eL.symm t).1, (eL.symm t).2⟩ : liveIdx) = eL.symm t := Subtype.ext rfl
          rw [hsub, Equiv.apply_symm_apply]
          have hzc : (zcast p (c t) : Polynomial L) = Polynomial.C (zcast p (c t) : L) := by
            rw [← ZMod.natCast_zmod_val (c t), zcast_natCast, zcast_natCast, map_natCast]
          rw [hzc]
        have htop_col : IsWnCollapsedAt v p
            (wnVShift p (Nat.sub_le n 1) (wnTeich p (n - (n - 1)) (∑ i : Fin m, topPoly i))) r := by
          rw [isWnCollapsedAt_VShift_iff, htop_sum_eq]
          have h1 : IsWnCollapsedAt v p (wnTeich p (n - (n - 1)) (linComb p (fun t => (T_row t).coeff ⟨0, hlenL t⟩) c)) r ↔
              IsCollapsedAt v p (linComb p (fun t => (T_row t).coeff ⟨0, hlenL t⟩) c) r := by
            constructor
            · intro h; have h0 := h ⟨0, by omega⟩
              have hred0 : (wnReduce p (wnTeich p (n - (n - 1)) (linComb p (fun t => (T_row t).coeff ⟨0, hlenL t⟩) c))).coeff ⟨0, by omega⟩ =
                  asReduce p (linComb p (fun t => (T_row t).coeff ⟨0, hlenL t⟩) c -
                    Polynomial.C ((linComb p (fun t => (T_row t).coeff ⟨0, hlenL t⟩) c).eval 0)) := by
                have hn1 : n - (n - 1) = 1 := by omega
                have hgen : ∀ {k₁ : ℕ} (hk1 : k₁ = 1) (f : Polynomial L),
                    (wnReduce p (wnTeich p k₁ f)).coeff ⟨0, by omega⟩ =
                      asReduce p (f - Polynomial.C (f.eval 0)) := by
                  intro k₁ hk1 f; subst hk1
                  unfold wnReduce wnReduceAux
                  rw [wnReduceStep_coeff_eq p (by omega : 0 < 1)]
                  dsimp only [wnReduceAux]
                  rw [coeff_zero_sub p le_rfl, coeff_wnTeich, coeff_wnConst, coeff_wnEval, coeff_wnTeich]
                  simp
                exact hgen hn1 _
              rw [hred0] at h0
              intro j hj hnd
              have hj0 : j ≠ 0 := by omega
              have h0j := h0 j hj hnd
              rw [asReduce_idempotent, asReduce_sub, Polynomial.coeff_sub,
                show asReduce p (Polynomial.C ((linComb p (fun t => (T_row t).coeff ⟨0, hlenL t⟩) c).eval 0)) =
                    Polynomial.C ((linComb p (fun t => (T_row t).coeff ⟨0, hlenL t⟩) c).eval 0) by
                  rw [← Polynomial.monomial_zero_left, asReduce_monomial, splitP_zero, frobInv_zero],
                Polynomial.coeff_C, ite_eq_right hj0, sub_zero] at h0j
              exact h0j
            · intro hcol j
              have hj0 : j.1 = 0 := by omega
              have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
              rw [hj_eq]
              have hn1 : n - (n - 1) = 1 := by omega
              have hgen : ∀ {k₁ : ℕ} (hk1 : k₁ = 1) (f : Polynomial L),
                  (wnReduce p (wnTeich p k₁ f)).coeff ⟨0, by omega⟩ =
                    asReduce p (f - Polynomial.C (f.eval 0)) := by
                intro k₁ hk1 f; subst hk1
                unfold wnReduce wnReduceAux
                rw [wnReduceStep_coeff_eq p (by omega : 0 < 1)]
                dsimp only [wnReduceAux]
                rw [coeff_zero_sub p le_rfl, coeff_wnTeich, coeff_wnConst, coeff_wnEval, coeff_wnTeich]
                simp
              rw [hgen hn1 _]
              intro deg hdeg1 hnd
              have hdeg0 : deg ≠ 0 := by omega
              rw [asReduce_idempotent, asReduce_sub, Polynomial.coeff_sub,
                show asReduce p (Polynomial.C ((linComb p (fun t => (T_row t).coeff ⟨0, hlenL t⟩) c).eval 0)) =
                    Polynomial.C ((linComb p (fun t => (T_row t).coeff ⟨0, hlenL t⟩) c).eval 0) by
                  rw [← Polynomial.monomial_zero_left, asReduce_monomial, splitP_zero, frobInv_zero],
                Polynomial.coeff_C, ite_eq_right hdeg0, sub_zero]
              exact hcol deg hdeg1 hnd
          exact h1.mpr hc
        have hadd_col := isWnCollapsedAt_add v p hdiff_col htop_col
        simpa only [sub_add_cancel] using hadd_col
      have hdvd := (hmem_iff d).mp hd_in_V
      ext t
      have ht_mem : iOf t ∈ liveIdx := (eL.symm t).2
      have hdiv := hdvd (iOf t)
      dsimp only [d] at hdiv
      rw [dite_eq_left ht_mem] at hdiv
      have hsub : (⟨iOf t, ht_mem⟩ : liveIdx) = eL.symm t := Subtype.ext rfl
      rw [hsub, Equiv.apply_symm_apply] at hdiv
      rw [zmod_ppow_dvd_iff p (ha_le (iOf t))] at hdiv
      have ha_t1 : 1 ≤ a (iOf t) := hlenL t
      have ha_tn : a (iOf t) ≤ n := ha_le (iOf t)
      have hval_lt : p ^ (a (iOf t) - 1) * (c t).val < p ^ n := by
        have h1 : (c t).val < p := (c t).val_lt
        have h2 : p ^ (a (iOf t) - 1) * (c t).val < p ^ (a (iOf t) - 1) * p :=
          Nat.mul_lt_mul_of_pos_left h1 (pow_pos (Fact.out : p.Prime).pos _)
        have h3 : p ^ (a (iOf t) - 1) * p = p ^ (a (iOf t)) := by
          rw [← pow_succ, Nat.sub_add_cancel ha_t1]
        exact lt_of_lt_of_le (h3 ▸ h2) (Nat.pow_le_pow_right (Fact.out : p.Prime).pos ha_tn)
      have hval_eq : (((p : ZMod (p ^ n)) ^ (a (iOf t) - 1) * liftPn p n (c t)).val) =
          p ^ (a (iOf t) - 1) * (c t).val := by
        unfold liftPn
        rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.val_natCast, Nat.mod_eq_of_lt hval_lt]
      rw [hval_eq] at hdiv
      have hdvd_p : p ∣ (c t).val := by
        have hpow : p ^ (a (iOf t)) = p ^ (a (iOf t) - 1) * p := by
          rw [← pow_succ, Nat.sub_add_cancel ha_t1]
        rw [hpow] at hdiv
        exact (Nat.mul_dvd_mul_iff_left (pow_pos (Fact.out : p.Prime).pos _)).mp hdiv
      have h0 : (c t).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_p (c t).val_lt
      rw [← ZMod.natCast_zmod_val (c t), h0, Nat.cast_zero]; rfl
    -- Prepare targets `η_row : ∀ t : Fin q, Wn p (lenL t) L`!
    have hex_η : ∀ t : Fin q, ∃ η : Wn p (n - (n - lenL t)) L,
        WnEq p n (wnLinComb p ξ (e (iOf t)) - wnEval p (raw (iOf t)) 0)
          (wnVShift p (Nat.sub_le n (lenL t)) η) := by
      intro t
      rw [← wn_exact_seq_truncate p (Nat.sub_le n (lenL t))]
      have hp_aff := haff ((p : ZMod (p ^ n)) ^ (a (iOf t)) • e (iOf t)) (he_V (iOf t))
      rw [wnLinComb_smul, wnLinComb_smul] at hp_aff
      have h1 := wnEq_trans p (wnEq_symm p (wnEq_p_pow_zsmul p (ha_le (iOf t)) _))
        (wnEq_trans p hp_aff (wnEq_p_pow_zsmul p (ha_le (iOf t)) _))
      rw [wnEq_VShift_iff] at h1
      have h2 : WnEq p (n - a (iOf t))
          (TruncatedWittVector.truncate (Nat.sub_le n (a (iOf t))) (wnLinComb p ξ (e (iOf t))))
          (TruncatedWittVector.truncate (Nat.sub_le n (a (iOf t))) (wnEval p (raw (iOf t)) 0)) := by
        rw [hraw_eval0]; exact wnEq_symm p h1
      change InWnWP p (n - lenL t) (TruncatedWittVector.truncate (Nat.sub_le n (lenL t))
        (wnLinComb p ξ (e (iOf t)) - wnEval p (raw (iOf t)) 0))
      rw [map_sub]; exact h2
    choose η_raw hη_raw using hex_η
    let η_row : ∀ t : Fin q, Wn p (lenL t) L := fun t => hsub_len t ▸ η_raw t
    -- Invoke `nonresonant_Wn_zero_ball_surjective` on `(q, lenL, T_row, r, η_row)`!
    obtain ⟨z, hz_gt, hz_sol⟩ := nonresonant_Wn_zero_ball_surjective v p hHensel hNontriv
      (∑ t : Fin q, lenL t) q lenL hlenL rfl T_row r hT_eval0 hT_bot η_row
    refine ⟨x₀ + z, by simpa using hz_gt, fun k => ?_⟩
    -- Verify EVERY basis row `e i` (`i : Fin m`) at `x₀ + z`!
    have hbasis_sol (i : Fin m) :
        WnEq p n (wnLinComb p (fun s => wnEval p (W s) (x₀ + z)) (e i)) (wnLinComb p ξ (e i)) := by
      by_cases hi : i ∈ liveIdx
      · let t : Fin q := eL ⟨i, hi⟩
        have hit : iOf t = i := congrArg Subtype.val (eL.symm_apply_apply ⟨i, hi⟩)
        -- First `wnEval (raw i) z - wnEval (raw i) 0 ≡ wnEval (red i) z`!
        obtain ⟨U_r, _, hU_r⟩ := wnReduce_sub_inWnWP p (raw i)
        have hraw_red : WnEq p n (wnEval p (raw i) z - wnEval p (raw i) 0) (wnEval p (red i) z) := by
          have hmap := wnEq_map p (Polynomial.evalRingHom z) (⟨U_r, hU_r.symm⟩ :
            WnEq p n (raw i - wnConst p (wnEval p (raw i) 0)) (red i))
          have h1 : wnMap p n (Polynomial.evalRingHom z) (raw i - wnConst p (wnEval p (raw i) 0)) =
              wnEval p (raw i) z - wnEval p (raw i) 0 := by
            rw [map_sub]; exact congrArg (wnEval p (raw i) z - ·) (wnEval_const p _ z)
          rwa [h1] at hmap
        -- All coordinates `j < n - a i` of `wnEval (red i) z` have valuation `< 1`!
        have hlt_init : ∀ j : Fin n, j.1 < n - a i → v ((wnEval p (red i) z).coeff j) < 1 := by
          intro j hj
          have hcol_j := hred_col_lt i j hj
          have hred_j := wnReduce_coord_reduced p (raw i) j
          have h0_j : ((red i).coeff j).coeff 0 = 0 := by
            rw [Polynomial.coeff_zero_eq_eval_zero]
            have h := congrArg (fun w => w.coeff j) (wnReduce_eval_zero p (raw i))
            simpa only [coeff_wnEval, TruncatedWittVector.coeff_zero] using h
          have hge_j := asReduce_all_ge_of_collapsed v p h0_j hcol_j
          rw [coeff_wnEval, val_lt_one_iff_hasValGt_zero, Polynomial.eval_eq_sum]
          unfold Polynomial.sum; apply hasValGt_sum; intro d _
          dsimp only
          by_cases hd0 : d = 0
          · subst hd0; rw [h0_j, zero_mul]; exact hasValGt_zero v _
          · have hpow := hasValGt_pow v hz_gt (Nat.pos_of_ne_zero hd0)
            have hd_ge := hge_j d; rw [hred_j] at hd_ge
            exact hasValGt_mono v (by linarith) (hasValGt_mul_of_ge_gt v hd_ge hpow)
        have hV_red := wnEq_VShift_tail_of_init_lt_one p v hHensel (Nat.sub_le n (a i))
          (x := wnEval p (red i) z) hlt_init
        -- Match `wnTail (wnEval (red i) z)` with `η_raw t` via `hz_sol t`!
        have htz := hz_sol t
        dsimp only [T_row, η_row] at htz
        rw [hcast_eval, hcast_wnEq] at htz
        have htail_ev : wnTail p (Nat.sub_le n (lenL t)) (wnEval p (red (iOf t)) z) =
            wnEval p (wnTail p (Nat.sub_le n (lenL t)) (red (iOf t))) z := by
          ext j; simp
        rw [← htail_ev] at htz
        have hV_sol_t : WnEq p n
            (wnVShift p (Nat.sub_le n (lenL t)) (wnTail p (Nat.sub_le n (lenL t)) (wnEval p (red (iOf t)) z)))
            (wnLinComb p ξ (e (iOf t)) - wnEval p (raw (iOf t)) 0) :=
          wnEq_trans p ((wnEq_VShift_iff p _ _ _).mpr htz) (wnEq_symm p (hη_raw t))
        have hV_sol_i : WnEq p n
            (wnVShift p (Nat.sub_le n (a i)) (wnTail p (Nat.sub_le n (a i)) (wnEval p (red i) z)))
            (wnLinComb p ξ (e i) - wnEval p (raw i) 0) := by
          have hgen : ∀ (i₁ i₂ : Fin m) (heq : i₁ = i₂),
              WnEq p n (wnVShift p (Nat.sub_le n (a i₁)) (wnTail p (Nat.sub_le n (a i₁)) (wnEval p (red i₁) z)))
                (wnLinComb p ξ (e i₁) - wnEval p (raw i₁) 0) →
              WnEq p n (wnVShift p (Nat.sub_le n (a i₂)) (wnTail p (Nat.sub_le n (a i₂)) (wnEval p (red i₂) z)))
                (wnLinComb p ξ (e i₂) - wnEval p (raw i₂) 0) := by
            intro i₁ i₂ heq h; subst heq; exact h
          exact hgen (iOf t) i hit hV_sol_t
        have hdiff := wnEq_trans p (wnEq_trans p hraw_red hV_red) hV_sol_i
        have hadd := wnEq_add p hdiff (wnEq_refl p (wnEval p (raw i) 0))
        rw [sub_add_cancel, sub_add_cancel] at hadd
        rwa [← hraw_eval_z z (e i)]
      · have ha0 : a i = 0 := by
          have hnot : ¬ 1 ≤ a i := fun hle => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩)
          omega
        have hei_V : e i ∈ V := by
          have h := he_V i; rwa [ha0, pow_zero, one_smul] at h
        have hcon := coupled_Wn_submodule_constraint v p hHensel W x₀ r (x := x₀ + z)
          (by simpa using hz_gt) hei_V
        exact wnEq_trans p hcon (haff (e i) hei_V)
    -- Reconstruct `W k` at `x₀ + z` from `hspan ek`!
    let ek : Fin m → ZMod (p ^ n) := fun s => if s = k then 1 else 0
    obtain ⟨c, hek⟩ := hspan ek
    have hlin_ek (Y : Fin m → Wn p n L) : wnLinComb p Y ek = Y k := by
      unfold wnLinComb
      rw [Finset.sum_eq_single k]
      · simp [ek, wnZsmul_one]
      · intro s _ hsk; simp [ek, ite_eq_right hsk, wnZsmul_zero]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [← hlin_ek (fun s => wnEval p (W s) (x₀ + z)), ← hlin_ek ξ, hek,
      ← wnLinComb_comp_sum, ← wnLinComb_comp_sum]
    exact wnEq_linComb p c hbasis_sol

/-- **Corollary 1 (`nonresonant_coupled_Wn_surjective`):**
Whenever `wnCollapsedSubmodule v p (shift W x₀) r = ⊥`, EVERY target tuple `ξ : Fin m → Wn p n L`
is simultaneously realized modulo `℘_n(W_n(L))` by ONE shared witness `x ∈ B°(x₀, r)`! -/
theorem nonresonant_coupled_Wn_surjective
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {n m : ℕ} (hn : 1 ≤ n)
    (W : Fin m → Wn p n (Polynomial L)) (x₀ : L) (r : ℝ)
    (hnonres : wnCollapsedSubmodule v p (fun i => wnShift p (W i) x₀) r = ⊥)
    (ξ : Fin m → Wn p n L) :
    ∃ x : L, HasValGt v (x - x₀) r ∧ ∀ i : Fin m, WnEq p n (wnEval p (W i) x) (ξ i) := by
  rw [exact_coupled_Wn_image v p hHensel hNontriv hn]
  intro c hc
  rw [hnonres, Submodule.mem_bot] at hc
  subst hc
  rw [wnLinComb_zero, wnLinComb_zero]
  exact wnEq_refl p 0

/-! ### Section 6: Single-Row `(n + 1)`-Way Trichotomy & Monotone Shifted Critical Radii -/

/-- Critical radius of a single polynomial `f ∈ L[X]` in `WithBot ℝ` (`⊥` if `asReduce f` is constant). -/
def wnCoordRadius (f : Polynomial L) : WithBot ℝ :=
  if h : (activeExps p f).Nonempty then ↑(critRadius v p f h) else ⊥

theorem wnCoordRadius_le_iff (f : Polynomial L) (r : ℝ) :
    wnCoordRadius v p f ≤ (r : WithBot ℝ) ↔ IsCollapsedAt v p f r := by
  unfold wnCoordRadius
  by_cases h : (activeExps p f).Nonempty
  · rw [dite_eq_left h, WithBot.coe_le_coe]
    exact (isCollapsedAt_iff_critRadius_le v p h r).symm
  · rw [dite_eq_right h]
    simp only [bot_le, true_iff]
    by_contra hnc
    exact h (activeExps_nonempty_of_not_collapsed v p hnc)

/-- **Shifted Critical Radius `ρ_j(w, x₀) ∈ WithBot ℝ` (`j : Fin n`):**
The cumulative maximum of the `W_1`-critical radii of coordinates `0, ..., j` of
`wnReduce p (wnShift p w x₀)`! -/
def wnShiftedCritRadius {n : ℕ} (w : Wn p n (Polynomial L)) (x₀ : L) (j : Fin n) : WithBot ℝ :=
  (Finset.univ.filter fun i : Fin n => i.1 ≤ j.1).sup
    (fun i => wnCoordRadius v p ((wnReduce p (wnShift p w x₀)).coeff i))

/-- Monotonicity of shifted critical radii: `ρ_0 ≤ ρ_1 ≤ ... ≤ ρ_{n-1}`! -/
theorem wnShiftedCritRadius_mono {n : ℕ} (w : Wn p n (Polynomial L)) (x₀ : L)
    {i j : Fin n} (hij : i ≤ j) :
    wnShiftedCritRadius v p w x₀ i ≤ wnShiftedCritRadius v p w x₀ j := by
  unfold wnShiftedCritRadius
  apply Finset.sup_mono
  intro k hk
  rw [Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, hk.2.trans hij⟩

/-- Exact characterization of level-`k` truncation collapse via `wnShiftedCritRadius`! -/
theorem single_row_Wn_shifted_radii {n : ℕ} (w : Wn p n (Polynomial L)) (x₀ : L) (r : ℝ)
    (k : ℕ) (hk : k ≤ n) :
    IsWnCollapsedAt v p (TruncatedWittVector.truncate hk (wnShift p w x₀)) r ↔
      ∀ j : Fin n, j.1 < k → wnShiftedCritRadius v p w x₀ j ≤ (r : WithBot ℝ) := by
  unfold IsWnCollapsedAt
  rw [← wnReduce_truncate p hk]
  constructor
  · intro h j hj
    unfold wnShiftedCritRadius
    rw [Finset.sup_le_iff]
    intro i hi
    have hij : i.1 ≤ j.1 := (Finset.mem_filter.mp hi).2
    rw [wnCoordRadius_le_iff]
    have htr := h ⟨i.1, by omega⟩
    rw [TruncatedWittVector.coeff_truncate] at htr
    have hfi : Fin.castLE hk ⟨i.1, by omega⟩ = i := Fin.ext rfl
    rwa [hfi] at htr
  · intro h i
    rw [TruncatedWittVector.coeff_truncate]
    have hsup := h ⟨i.1, lt_of_lt_of_le i.2 hk⟩ i.2
    have hle : wnCoordRadius v p ((wnReduce p (wnShift p w x₀)).coeff (Fin.castLE hk i)) ≤
        wnShiftedCritRadius v p w x₀ ⟨i.1, lt_of_lt_of_le i.2 hk⟩ :=
      Finset.le_sup (f := fun t : Fin n => wnCoordRadius v p ((wnReduce p (wnShift p w x₀)).coeff t))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (Fin.castLE hk i), by simp⟩)
    exact (wnCoordRadius_le_iff v p _ r).mp (hle.trans hsup)

/-- **Exact Single-Row `(n + 1)`-Way Trichotomy (`single_row_Wn_trichotomy`):**
For ANY single polynomial length-`n` Witt vector `w ∈ W_n(L[X])` on `B°(x₀, r)`, if `k ∈ {0, ..., n}`
is the exact truncation collapse level (so `truncate_k (shift w x₀)` IS `W_k`-collapsed at `r`, while
`truncate_{k+1}` is NOT whenever `k < n`), then the image of `w` on `B°(x₀, r)` in `W_n(L)/℘_n` is
**EXACTLY** the fiber over `[truncate_k (w(x₀))]_k`:
- `k = 0`: **FULL SURJECTIVITY** onto `W_n(L) / ℘_n(W_n(L))`,
- `1 ≤ k < n`: **EXACT `V^k(W_{n-k}(L) / ℘_{n-k})`-COSET**,
- `k = n`: **SINGLETON `{[w(x₀)]_n}`**! -/
theorem single_row_Wn_trichotomy
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {n : ℕ} (hn : 1 ≤ n) (w : Wn p n (Polynomial L)) (x₀ : L) (r : ℝ)
    (k : ℕ) (hk : k ≤ n)
    (hcol_k : IsWnCollapsedAt v p (TruncatedWittVector.truncate hk (wnShift p w x₀)) r)
    (hnot_succ : ∀ hks : k + 1 ≤ n, ¬ IsWnCollapsedAt v p (TruncatedWittVector.truncate hks (wnShift p w x₀)) r)
    (ξ : Wn p n L) :
    (∃ x : L, HasValGt v (x - x₀) r ∧ WnEq p n (wnEval p w x) ξ) ↔
      WnEq p k (TruncatedWittVector.truncate hk (wnEval p w x₀)) (TruncatedWittVector.truncate hk ξ) := by
  have h1 := exact_coupled_Wn_image v p hHensel hNontriv hn (m := 1) (fun _ => w) x₀ r (fun _ => ξ)
  simp only [Fin.forall_fin_one] at h1
  rw [h1]
  have hlin1 (Y : Wn p n L) (c : Fin 1 → ZMod (p ^ n)) :
      wnLinComb p (fun _ : Fin 1 => Y) c = wnZsmul p n (c 0) Y := by
    unfold wnLinComb; simp
  have hlin1_poly (c : Fin 1 → ZMod (p ^ n)) :
      wnLinComb p (fun _ : Fin 1 => wnShift p w x₀) c = wnZsmul p n (c 0) (wnShift p w x₀) := by
    unfold wnLinComb; simp
  -- Exact characterization of `c ∈ wnCollapsedSubmodule` at `m = 1`: `p^{n - k} ∣ c 0`!
  have hmem_one (c : Fin 1 → ZMod (p ^ n)) :
      c ∈ wnCollapsedSubmodule v p (fun _ : Fin 1 => wnShift p w x₀) r ↔
        ((p : ZMod (p ^ n)) ^ (n - k)) ∣ c 0 := by
    change IsWnCollapsedAt v p (wnLinComb p (fun _ : Fin 1 => wnShift p w x₀) c) r ↔ _
    rw [hlin1_poly]
    constructor
    · intro hcol
      by_cases hc0 : c 0 = 0
      · rw [hc0]; exact dvd_zero _
      · obtain ⟨t, u, ht_lt, hu_mod, hc_eq⟩ := zmod_ppow_factor p hn hc0
        by_cases ht_ge : n - k ≤ t
        · rw [hc_eq]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ ht_ge) _
        · exfalso
          obtain ⟨uinv, huinv⟩ := zmod_ppow_unit_of_modPn_ne_zero p hn hu_mod
          have hsc := isWnCollapsedAt_zsmul v p uinv hcol
          rw [← wnZsmul_mul_scalar, hc_eq, mul_comm ((p : ZMod (p ^ n)) ^ t) u, ← mul_assoc,
            huinv, one_mul, isWnCollapsedAt_p_pow_zsmul_iff v p ht_lt.le] at hsc
          have hks : k + 1 ≤ n := by omega
          have hle_tr : k + 1 ≤ n - t := by omega
          apply hnot_succ hks
          intro j
          have hj := hsc (Fin.castLE hle_tr j)
          have htr_comp : TruncatedWittVector.truncate hle_tr
              (TruncatedWittVector.truncate (Nat.sub_le n t) (wnShift p w x₀)) =
              TruncatedWittVector.truncate hks (wnShift p w x₀) := by
            apply TruncatedWittVector.ext; intro i
            simp [TruncatedWittVector.coeff_truncate]
          rw [← htr_comp, ← wnReduce_truncate p hle_tr, TruncatedWittVector.coeff_truncate]
          exact hj
    · rintro ⟨q, hq⟩
      rw [hq, mul_comm, wnZsmul_mul_scalar]
      apply isWnCollapsedAt_zsmul v p q
      rw [isWnCollapsedAt_p_pow_zsmul_iff v p (Nat.sub_le n k)]
      have hsub : n - (n - k) = k := Nat.sub_sub_self hk
      have hgen : ∀ {a₁ b₁ : ℕ} (hab : a₁ = b₁) (ha : a₁ ≤ n) (hb : b₁ ≤ n),
          IsWnCollapsedAt v p (TruncatedWittVector.truncate hb (wnShift p w x₀)) r →
          IsWnCollapsedAt v p (TruncatedWittVector.truncate ha (wnShift p w x₀)) r := by
        intro a₁ b₁ hab ha hb h; subst hab; exact h
      exact hgen hsub (Nat.sub_le n (n - k)) hk hcol_k
  constructor
  · intro hall
    let c0 : Fin 1 → ZMod (p ^ n) := fun _ => (p : ZMod (p ^ n)) ^ (n - k)
    have hc0_mem : c0 ∈ wnCollapsedSubmodule v p (fun _ : Fin 1 => wnShift p w x₀) r :=
      (hmem_one c0).mpr dvd_rfl
    have heq := hall c0 hc0_mem
    rw [hlin1, hlin1] at heq
    dsimp only [c0] at heq
    have hV := wnEq_trans p (wnEq_symm p (wnEq_p_pow_zsmul p (Nat.sub_le n k) _))
      (wnEq_trans p heq (wnEq_p_pow_zsmul p (Nat.sub_le n k) _))
    rw [wnEq_VShift_iff] at hV
    have hsub : n - (n - k) = k := Nat.sub_sub_self hk
    have hgen : ∀ {a₁ b₁ : ℕ} (hab : a₁ = b₁) (ha : a₁ ≤ n) (hb : b₁ ≤ n),
        WnEq p a₁ (TruncatedWittVector.truncate ha (wnEval p w x₀)) (TruncatedWittVector.truncate ha ξ) →
        WnEq p b₁ (TruncatedWittVector.truncate hb (wnEval p w x₀)) (TruncatedWittVector.truncate hb ξ) := by
      intro a₁ b₁ hab ha hb h; subst hab; exact h
    exact hgen hsub (Nat.sub_le n (n - k)) hk hV
  · intro htr c hc
    obtain ⟨q, hq⟩ := (hmem_one c).mp hc
    rw [hlin1, hlin1, hq, mul_comm, wnZsmul_mul_scalar, wnZsmul_mul_scalar]
    apply wnEq_zsmul p q
    have hsub : n - (n - k) = k := Nat.sub_sub_self hk
    have htr' : WnEq p (n - (n - k))
        (TruncatedWittVector.truncate (Nat.sub_le n (n - k)) (wnEval p w x₀))
        (TruncatedWittVector.truncate (Nat.sub_le n (n - k)) ξ) := by
      have hgen : ∀ {a₁ b₁ : ℕ} (hab : a₁ = b₁) (ha : a₁ ≤ n) (hb : b₁ ≤ n),
          WnEq p b₁ (TruncatedWittVector.truncate hb (wnEval p w x₀)) (TruncatedWittVector.truncate hb ξ) →
          WnEq p a₁ (TruncatedWittVector.truncate ha (wnEval p w x₀)) (TruncatedWittVector.truncate ha ξ) := by
        intro a₁ b₁ hab ha hb h; subst hab; exact h
      exact hgen hsub (Nat.sub_le n (n - k)) hk htr
    exact wnEq_trans p (wnEq_p_pow_zsmul p (Nat.sub_le n k) _)
      (wnEq_trans p ((wnEq_VShift_iff p (Nat.sub_le n k) _ _).mpr htr')
        (wnEq_symm p (wnEq_p_pow_zsmul p (Nat.sub_le n k) _)))

/-- Existence of the unique exact collapse regime `k ∈ {0, ..., n}` for every single row `(w, x₀, r)`. -/
theorem single_row_Wn_exists_regime {n : ℕ} (w : Wn p n (Polynomial L)) (x₀ : L) (r : ℝ) :
    ∃ (k : ℕ) (hk : k ≤ n),
      IsWnCollapsedAt v p (TruncatedWittVector.truncate hk (wnShift p w x₀)) r ∧
      ∀ hks : k + 1 ≤ n, ¬ IsWnCollapsedAt v p (TruncatedWittVector.truncate hks (wnShift p w x₀)) r := by
  classical
  have hcol_dec : ∀ k : ℕ, ∃ b : Prop,
      b ↔ ∃ hk : k ≤ n, IsWnCollapsedAt v p (TruncatedWittVector.truncate hk (wnShift p w x₀)) r :=
    fun k => ⟨_, Iff.rfl⟩
  let S : Finset ℕ := (Finset.range (n + 1)).filter fun k =>
    ∃ hk : k ≤ n, IsWnCollapsedAt v p (TruncatedWittVector.truncate hk (wnShift p w x₀)) r
  have h0S : 0 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), Nat.zero_le n, fun i => i.elim0⟩
  let k := S.max' ⟨0, h0S⟩
  have hkS : k ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  obtain ⟨hk, hcol_k⟩ := (Finset.mem_filter.mp hkS).2
  refine ⟨k, hk, hcol_k, fun hks hcol_s => ?_⟩
  have hsS : k + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hks, hcol_s⟩
  have hle := Finset.le_max' S (k + 1) hsS
  omega

end MainTheorems

/-! ### Section 7: Quotient Group `WnQ` & Mixed Positive/Negative Boolean `W_n`-Reduction -/

section WnMixedBooleanReduction

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]

/-- Setoid of `WnEq p n` on `Wn p n L`, giving the quotient abelian group `W_n(L) / ℘_n(W_n(L))`. -/
def wnSetoid (n : ℕ) : Setoid (Wn p n L) where
  r := WnEq p n
  iseqv := ⟨wnEq_refl p, fun h => wnEq_symm p h, fun h1 h2 => wnEq_trans p h1 h2⟩

/-- The quotient abelian group `W_n(L) / ℘_n(W_n(L))`. -/
abbrev WnQ (L : Type*) [Field L] (p : ℕ) [Fact p.Prime] [CharP L p] (n : ℕ) :=
  Quotient (wnSetoid p n (L := L))

omit [PerfectRing L p] in
private def wnQ_add (n : ℕ) (x y : WnQ L p n) : WnQ L p n :=
  Quotient.liftOn₂ x y (fun a b => ⟦a + b⟧) fun _ _ _ _ h1 h2 =>
    Quotient.sound (wnEq_add p h1 h2)

omit [PerfectRing L p] in
private def wnQ_neg (n : ℕ) (x : WnQ L p n) : WnQ L p n :=
  Quotient.liftOn x (fun a => ⟦-a⟧) fun _ _ h =>
    Quotient.sound (wnEq_neg p h)

omit [PerfectRing L p] in
private def wnQ_zsmul (n : ℕ) (c : ZMod (p ^ n)) (x : WnQ L p n) : WnQ L p n :=
  Quotient.liftOn x (fun a => ⟦wnZsmul p n c a⟧) fun _ _ h =>
    Quotient.sound (wnEq_zsmul p c h)

instance wnQ_zero (n : ℕ) : Zero (WnQ L p n) := ⟨⟦0⟧⟩
instance wnQ_addInst (n : ℕ) : Add (WnQ L p n) := ⟨wnQ_add p n⟩
instance wnQ_negInst (n : ℕ) : Neg (WnQ L p n) := ⟨wnQ_neg p n⟩
instance wnQ_subInst (n : ℕ) : Sub (WnQ L p n) := ⟨fun x y => wnQ_add p n x (wnQ_neg p n y)⟩

instance wnQ_addCommGroup (n : ℕ) : AddCommGroup (WnQ L p n) where
  add := wnQ_add p n
  zero := ⟦0⟧
  neg := wnQ_neg p n
  sub := fun x y => wnQ_add p n x (wnQ_neg p n y)
  sub_eq_add_neg := fun _ _ => rfl
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z fun a b c =>
    Quotient.sound (by rw [add_assoc])
  zero_add := fun x => Quotient.inductionOn x fun a =>
    Quotient.sound (by rw [zero_add])
  add_zero := fun x => Quotient.inductionOn x fun a =>
    Quotient.sound (by rw [add_zero])
  add_comm := fun x y => Quotient.inductionOn₂ x y fun a b =>
    Quotient.sound (by rw [add_comm])
  neg_add_cancel := fun x => Quotient.inductionOn x fun a =>
    Quotient.sound (by rw [neg_add_cancel])
  nsmul := nsmulRec
  zsmul := zsmulRec

omit [PerfectRing L p] in
private lemma wnQ_mk_add (n : ℕ) (a b : Wn p n L) : (⟦a⟧ : WnQ L p n) + ⟦b⟧ = ⟦a + b⟧ := rfl

omit [PerfectRing L p] in
private lemma wnQ_mk_eq_iff (n : ℕ) (a b : Wn p n L) : (⟦a⟧ : WnQ L p n) = ⟦b⟧ ↔ WnEq p n a b :=
  Quotient.eq (r := wnSetoid p n)

omit [PerfectRing L p] in
private lemma wnQ_zsmul_add (n : ℕ) (c : ZMod (p ^ n)) (x y : WnQ L p n) :
    wnQ_zsmul p n c (x + y) = wnQ_zsmul p n c x + wnQ_zsmul p n c y :=
  Quotient.inductionOn₂ x y fun a b => Quotient.sound (by rw [wnZsmul_add])

omit [PerfectRing L p] in
private lemma wnQ_zsmul_zero_el (n : ℕ) (c : ZMod (p ^ n)) :
    wnQ_zsmul p n c (0 : WnQ L p n) = 0 :=
  Quotient.sound (by rw [wnZsmul_zero_el])

omit [PerfectRing L p] in
private lemma wnQ_zsmul_zero_scalar (n : ℕ) (x : WnQ L p n) :
    wnQ_zsmul p n 0 x = 0 :=
  Quotient.inductionOn x fun a => Quotient.sound (by rw [wnZsmul_zero])

omit [PerfectRing L p] in
private lemma wnQ_zsmul_one_scalar (n : ℕ) (x : WnQ L p n) :
    wnQ_zsmul p n 1 x = x :=
  Quotient.inductionOn x fun a => Quotient.sound (by rw [wnZsmul_one])

omit [PerfectRing L p] in
private lemma wnQ_zsmul_neg (n : ℕ) (c : ZMod (p ^ n)) (x : WnQ L p n) :
    wnQ_zsmul p n c (-x) = -wnQ_zsmul p n c x :=
  Quotient.inductionOn x fun a => Quotient.sound (by rw [wnZsmul_neg])

omit [PerfectRing L p] in
private lemma wnQ_zsmul_mul (n : ℕ) (a b : ZMod (p ^ n)) (x : WnQ L p n) :
    wnQ_zsmul p n a (wnQ_zsmul p n b x) = wnQ_zsmul p n (a * b) x :=
  Quotient.inductionOn x fun w => Quotient.sound (by rw [wnZsmul_mul_scalar])

omit [PerfectRing L p] in
private lemma wnQ_zsmul_add_scalar (n : ℕ) (a b : ZMod (p ^ n)) (x : WnQ L p n) :
    wnQ_zsmul p n (a + b) x = wnQ_zsmul p n a x + wnQ_zsmul p n b x :=
  Quotient.inductionOn x fun w => Quotient.sound (by rw [wnZsmul_add_scalar])

omit [PerfectRing L p] in
private lemma wnQ_mk_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Wn p n L) :
    (∑ i ∈ s, (⟦f i⟧ : WnQ L p n)) = ⟦∑ i ∈ s, f i⟧ := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, wnQ_mk_add]

omit [PerfectRing L p] in
private lemma wnQ_mk_linComb {n m : ℕ} (f : Fin m → Wn p n L) (c : Fin m → ZMod (p ^ n)) :
    (∑ i : Fin m, wnQ_zsmul p n (c i) ⟦f i⟧) = ⟦wnLinComb p f c⟧ := by
  have h : (fun i : Fin m => wnQ_zsmul p n (c i) ⟦f i⟧) = fun i => ⟦wnZsmul p n (c i) (f i)⟧ := rfl
  rw [h, wnQ_mk_sum]; rfl

/-- **Exact Mixed Positive + Negative Coupled All-Length `W_n` Boolean Reduction (`exact_coupled_Wn_mixed_boolean_iff`):**
Over ANY perfect rank-1 valued field `(L, v)` of char `p` with `𝔪_L ⊆ ℘_1(L)`, nontrivial valuation,
and infinite `L / ℘_1(L)`, for EVERY Witt length `n ≥ 1`, a finite conjunction of `m` positive
polynomial `W_n`-equations and `k` negative polynomial `W_n`-inequalities on `B°(x₀, r)` is
simultaneously solvable **iff** the positive system is solvable AND each single negative row `j` is
individually consistent with the positive system! -/
theorem exact_coupled_Wn_mixed_boolean_iff
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (hInf : ∀ s : Finset L, ∃ a : L, ∀ x ∈ s, ¬ ASEq p a x)
    {n m k : ℕ} (hn : 1 ≤ n)
    (W : Fin m → Wn p n (Polynomial L)) (ξ : Fin m → Wn p n L)
    (U : Fin k → Wn p n (Polynomial L)) (η : Fin k → Wn p n L)
    (x₀ : L) (r : ℝ) :
    (∃ x : L, HasValGt v (x - x₀) r ∧
      (∀ i : Fin m, WnEq p n (wnEval p (W i) x) (ξ i)) ∧
      (∀ j : Fin k, ¬ WnEq p n (wnEval p (U j) x) (η j))) ↔
    ((∃ x : L, HasValGt v (x - x₀) r ∧ ∀ i : Fin m, WnEq p n (wnEval p (W i) x) (ξ i)) ∧
     (∀ j : Fin k, ∃ x : L, HasValGt v (x - x₀) r ∧
      (∀ i : Fin m, WnEq p n (wnEval p (W i) x) (ξ i)) ∧ ¬ WnEq p n (wnEval p (U j) x) (η j))) := by
  classical
  constructor
  · rintro ⟨x, hx, hpos, hneg⟩
    exact ⟨⟨x, hx, hpos⟩, fun j => ⟨x, hx, hpos, hneg j⟩⟩
  · rintro ⟨⟨x_pos, hx_pos, hpos_sol⟩, hneg_each⟩
    let WU : Fin (m + k) → Wn p n (Polynomial L) := Fin.append W U
    let V_all := wnCollapsedSubmodule v p (fun t => wnShift p (WU t) x₀) r
    let V_proj : Submodule (ZMod (p ^ n)) (Fin k → ZMod (p ^ n)) :=
      { carrier := { c₂ | ∃ c₁ : Fin m → ZMod (p ^ n), Fin.append c₁ c₂ ∈ V_all }
        zero_mem' := ⟨0, by
          have h0 : Fin.append (0 : Fin m → ZMod (p ^ n)) (0 : Fin k → ZMod (p ^ n)) = 0 := by
            ext t; refine Fin.addCases (fun _ => by simp) (fun _ => by simp) t
          rw [h0]; exact V_all.zero_mem⟩
        add_mem' := by
          rintro x y ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
          refine ⟨u₁ + u₂, ?_⟩
          have heq : Fin.append (u₁ + u₂) (x + y) = Fin.append u₁ x + Fin.append u₂ y := by
            ext t; refine Fin.addCases (fun _ => by simp) (fun _ => by simp) t
          rw [heq]; exact V_all.add_mem hu₁ hu₂
        smul_mem' := by
          rintro a x ⟨u₁, hu₁⟩
          refine ⟨a • u₁, ?_⟩
          have heq : Fin.append (a • u₁) (a • x) = a • Fin.append u₁ x := by
            ext t; refine Fin.addCases (fun _ => by simp) (fun _ => by simp) t
          rw [heq]; exact V_all.smul_mem a hu₁ }
    -- Fiber abelian group `A ≤ (Fin k → WnQ L p n)` orthogonal to `V_proj`!
    let A : AddSubgroup (Fin k → WnQ L p n) :=
      { carrier := { δ | ∀ c ∈ V_proj, (∑ j : Fin k, wnQ_zsmul p n (c j) (δ j)) = 0 }
        zero_mem' := fun c _ => Finset.sum_eq_zero fun j _ => wnQ_zsmul_zero_el p n (c j)
        add_mem' := fun {a b} ha hb c hc => by
          simp only [Pi.add_apply, wnQ_zsmul_add, Finset.sum_add_distrib, ha c hc, hb c hc, add_zero]
        neg_mem' := fun {a} ha c hc => by
          simp only [Pi.neg_apply, wnQ_zsmul_neg, Finset.sum_neg_distrib, ha c hc, neg_zero] }
    let y_pos : Fin k → WnQ L p n := fun j => ⟦wnEval p (U j) x_pos⟧
    -- Every `δ ∈ A` lifts to a witness `x ∈ B°(x₀, r)` solving all positive rows and hitting `y_pos + δ`!
    have hrealize : ∀ δ : A, ∃ x : L, HasValGt v (x - x₀) r ∧
        (∀ i : Fin m, WnEq p n (wnEval p (W i) x) (ξ i)) ∧
        (∀ j : Fin k, (⟦wnEval p (U j) x⟧ : WnQ L p n) = y_pos j + δ.1 j) := by
      intro δ
      choose rawδ hrawδ using fun j : Fin k => Quotient.exists_rep (y_pos j + δ.1 j)
      let targ : Fin (m + k) → Wn p n L := Fin.append ξ rawδ
      have htarg_ok : ∀ c ∈ V_all,
          WnEq p n (wnLinComb p (fun t => wnEval p (WU t) x₀) c) (wnLinComb p targ c) := by
        intro c hc
        have hpos_c := coupled_Wn_submodule_constraint v p hHensel WU x₀ r hx_pos hc
        apply wnEq_trans p (wnEq_symm p hpos_c)
        rw [← wnQ_mk_eq_iff, ← wnQ_mk_linComb, ← wnQ_mk_linComb, Fin.sum_univ_add, Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          simp only [WU, targ, Fin.append_left]
          rw [(wnQ_mk_eq_iff p n _ _).mpr (hpos_sol i)]
        · have hneg_sum : (∑ j : Fin k, wnQ_zsmul p n (c (Fin.natAdd m j)) ⟦targ (Fin.natAdd m j)⟧) =
              (∑ j : Fin k, wnQ_zsmul p n (c (Fin.natAdd m j)) ⟦wnEval p (WU (Fin.natAdd m j)) x_pos⟧) +
              ∑ j : Fin k, wnQ_zsmul p n (c (Fin.natAdd m j)) (δ.1 j) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [WU, targ, Fin.append_right]
            rw [hrawδ j, wnQ_zsmul_add]
          have hc2_mem : (fun j : Fin k => c (Fin.natAdd m j)) ∈ V_proj := by
            refine ⟨fun i => c (Fin.castAdd k i), ?_⟩
            have heq : Fin.append (fun i => c (Fin.castAdd k i)) (fun j => c (Fin.natAdd m j)) = c := by
              ext t; refine Fin.addCases (fun _ => by simp) (fun _ => by simp) t
            rwa [heq]
          rw [hneg_sum, δ.2 _ hc2_mem, add_zero]
      obtain ⟨x, hx, hsol⟩ := (exact_coupled_Wn_image v p hHensel hNontriv hn WU x₀ r targ).mpr htarg_ok
      refine ⟨x, hx, fun i => by simpa [WU, targ] using hsol (Fin.castAdd k i), fun j => ?_⟩
      have hj := (wnQ_mk_eq_iff p n _ _).mpr (hsol (Fin.natAdd m j))
      simpa [WU, targ, hrawδ j] using hj
    -- Apply `zmod_ppow_submodule_split` to `V_proj` to prove every non-pinned coordinate has infinite index!
    obtain ⟨e, a, ha_le, he_V, hspan_proj, hmem_proj⟩ := zmod_ppow_submodule_split p hn V_proj
    let topV : L → Wn p n L := fun u => wnVShift p (Nat.sub_le n 1) (wnTeich p (n - (n - 1)) u)
    have htopV_eq_iff (u₁ u₂ : L) : WnEq p n (topV u₁) (topV u₂) ↔ ASEq p u₁ u₂ := by
      dsimp only [topV]
      rw [wnEq_VShift_iff]
      have hn1 : n - (n - 1) = 1 := by omega
      have hgen : ∀ {k₁ : ℕ} (hk1 : k₁ = 1),
          WnEq p k₁ (wnTeich p k₁ u₁) (wnTeich p k₁ u₂) ↔ ASEq p u₁ u₂ := by
        intro k₁ hk1; subst hk1
        rw [wnEq_one_iff, coeff_wnTeich, coeff_wnTeich]; simp
      exact hgen hn1
    have hcoord_dichot : ∀ j : Fin k,
        (∀ δ : A, δ.1 j = 0) ∨
        (∀ s : Finset A, ∃ δ : A, ∀ x ∈ s, (δ - x).1 j ≠ 0) := by
      intro j
      by_cases hall0 : ∀ δ : A, δ.1 j = 0
      · exact Or.inl hall0
      · right
        let ej : Fin k → ZMod (p ^ n) := fun l => if l = j then 1 else 0
        obtain ⟨cj, hej⟩ := hspan_proj ej
        -- Must have some `r₀ : Fin k` with `¬ (p ^ (a r₀) ∣ cj r₀)`!
        have hex_live : ∃ r₀ : Fin k, ¬ ((p : ZMod (p ^ n)) ^ (a r₀) ∣ cj r₀) := by
          by_contra! hdead
          have hej_V : ej ∈ V_proj := by rw [hej]; exact (hmem_proj cj).mpr hdead
          apply hall0; intro δ
          have h0 := δ.2 ej hej_V
          have hsingle : (∑ l : Fin k, wnQ_zsmul p n (ej l) (δ.1 l)) = δ.1 j := by
            rw [Finset.sum_eq_single j]
            · simp only [ej, ↓reduceIte, wnQ_zsmul_one_scalar]
            · intro l _ hlj; simp only [ej, ite_eq_right hlj, wnQ_zsmul_zero_scalar]
            · intro h; exact absurd (Finset.mem_univ j) h
          rwa [← hsingle]
        obtain ⟨r₀, hr₀⟩ := hex_live
        have hcj_ne : cj r₀ ≠ 0 := fun h0 => hr₀ (h0 ▸ dvd_zero _)
        obtain ⟨t, u, ht_lt, hu_mod, hcj_eq⟩ := zmod_ppow_factor p hn hcj_ne
        have ht_lt_a : t < a r₀ := by
          by_contra hge
          apply hr₀; rw [hcj_eq]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_of_not_lt hge)) _
        obtain ⟨uinv, huinv⟩ := zmod_ppow_unit_of_modPn_ne_zero p hn hu_mod
        -- For ANY `y : L`, build `δ_y : A` sending `e r₀ ↦ ⟦V^{n - 1 - t}([zcast (modPn uinv) * y])⟧` and `e r ↦ 0` (`r ≠ r₀`)!
        have hex_V_hit : ∀ y : L, ∃ δ : A, δ.1 j = ⟦topV y⟧ := by
          intro y
          let d_sh : ℕ := n - 1 - t
          have hd_le : d_sh ≤ n := by omega
          let g_r₀ : Wn p n L := wnVShift p hd_le (wnTeich p (n - d_sh) (zcast p (modPn p hn uinv) * y))
          -- Verify `p ^ (a r₀) • ⟦g_r₀⟧ = 0`!
          have hkill : wnQ_zsmul p n ((p : ZMod (p ^ n)) ^ (a r₀)) ⟦g_r₀⟧ = 0 := by
            change (⟦wnZsmul p n ((p : ZMod (p ^ n)) ^ (a r₀)) g_r₀⟧ : WnQ L p n) = ⟦0⟧
            rw [wnQ_mk_eq_iff]
            have h1 := wnEq_p_pow_zsmul p (ha_le r₀) g_r₀
            have htr0 : TruncatedWittVector.truncate (Nat.sub_le n (a r₀)) g_r₀ = 0 := by
              ext idx
              rw [TruncatedWittVector.coeff_truncate, TruncatedWittVector.coeff_zero]
              dsimp only [g_r₀]; rw [coeff_wnVShift]
              exact dite_eq_right (by simp only [Fin.val_castLE]; have := idx.2; dsimp only [d_sh]; omega)
            rw [htr0, map_zero] at h1; exact h1
          -- Verify `cj r₀ • ⟦g_r₀⟧ = ⟦topV y⟧`!
          have hhit : wnQ_zsmul p n (cj r₀) ⟦g_r₀⟧ = ⟦topV y⟧ := by
            rw [hcj_eq, mul_comm ((p : ZMod (p ^ n)) ^ t) u, ← wnQ_zsmul_mul]
            have hpt : wnQ_zsmul p n ((p : ZMod (p ^ n)) ^ t) ⟦g_r₀⟧ =
                ⟦topV (zcast p (modPn p hn uinv) * y)⟧ := by
              change (⟦wnZsmul p n ((p : ZMod (p ^ n)) ^ t) g_r₀⟧ : WnQ L p n) = _
              rw [wnQ_mk_eq_iff]
              have h1 := wnEq_p_pow_zsmul p ht_lt.le g_r₀
              have htr_g : wnVShift p ht_lt.le (TruncatedWittVector.truncate (Nat.sub_le n t) g_r₀) =
                  topV (zcast p (modPn p hn uinv) * y) := by
                ext idx
                rw [coeff_wnVShift]
                dsimp only [topV]; rw [coeff_wnVShift]
                by_cases h1_ge : n - 1 ≤ idx.1
                · have ht_ge : t ≤ idx.1 := by omega
                  rw [dite_eq_left ht_ge, dite_eq_left h1_ge, TruncatedWittVector.coeff_truncate]
                  dsimp only [g_r₀]
                  rw [coeff_wnVShift, dite_eq_left (by simp only [Fin.val_castLE]; dsimp only [d_sh]; omega),
                    coeff_wnTeich, coeff_wnTeich]
                  have hz1 : idx.1 - t - d_sh = 0 := by dsimp only [d_sh]; omega
                  have hz2 : idx.1 - (n - 1) = 0 := by omega
                  simp [hz1, hz2]
                · rw [dite_eq_right h1_ge]
                  by_cases ht_ge : t ≤ idx.1
                  · rw [dite_eq_left ht_ge, TruncatedWittVector.coeff_truncate]
                    dsimp only [g_r₀]; rw [coeff_wnVShift]
                    exact dite_eq_right (by simp only [Fin.val_castLE]; dsimp only [d_sh]; omega)
                  · exact dite_eq_right ht_ge
              rwa [htr_g] at h1
            rw [hpt]
            change (⟦wnZsmul p n u (topV (zcast p (modPn p hn uinv) * y))⟧ : WnQ L p n) = ⟦topV y⟧
            rw [wnQ_mk_eq_iff]
            dsimp only [topV]
            rw [wnZsmul_VShift_top p hn, ← mul_assoc, ← zcast_mul, ← map_mul, mul_comm u uinv,
              huinv, map_one, zcast_one, one_mul]
            exact wnEq_refl p _
          -- Build the functional `δ_raw : Fin k → WnQ L p n` from basis coordinates of `el l`!
          let el : Fin k → (Fin k → ZMod (p ^ n)) := fun l i => if i = l then 1 else 0
          choose fC hf_eq using fun l : Fin k => hspan_proj (el l)
          let δ_raw : Fin k → WnQ L p n := fun l => wnQ_zsmul p n (fC l r₀) ⟦g_r₀⟧
          have hwelldef : ∀ (c₁ c₂ : Fin k → ZMod (p ^ n)),
              (∑ r : Fin k, c₁ r • e r) = (∑ r : Fin k, c₂ r • e r) →
              wnQ_zsmul p n (c₁ r₀) ⟦g_r₀⟧ = wnQ_zsmul p n (c₂ r₀) ⟦g_r₀⟧ := by
            intro c₁ c₂ heq
            have hdiff0 : (∑ r : Fin k, (c₁ r - c₂ r) • e r) = 0 := by
              simp only [sub_smul, Finset.sum_sub_distrib, heq, sub_self]
            have hdiffV : (∑ r : Fin k, (c₁ r - c₂ r) • e r) ∈ V_proj := hdiff0 ▸ V_proj.zero_mem
            obtain ⟨q₀, hq₀⟩ := (hmem_proj _).mp hdiffV r₀
            have hsub0 : wnQ_zsmul p n (c₁ r₀ - c₂ r₀) ⟦g_r₀⟧ = 0 := by
              rw [hq₀, mul_comm, ← wnQ_zsmul_mul, hkill, wnQ_zsmul_zero_el]
            have hneg_sc : wnQ_zsmul p n (-c₂ r₀) ⟦g_r₀⟧ = -wnQ_zsmul p n (c₂ r₀) ⟦g_r₀⟧ := by
              have h := wnQ_zsmul_add_scalar p n (c₂ r₀) (-c₂ r₀) ⟦g_r₀⟧
              rw [add_neg_cancel, wnQ_zsmul_zero_scalar] at h
              exact eq_neg_of_add_eq_zero_right h.symm
            have hsub_eq : wnQ_zsmul p n (c₁ r₀) ⟦g_r₀⟧ - wnQ_zsmul p n (c₂ r₀) ⟦g_r₀⟧ = 0 := by
              rw [sub_eq_add_neg, ← hneg_sc, ← wnQ_zsmul_add_scalar, ← sub_eq_add_neg]
              exact hsub0
            exact sub_eq_zero.mp hsub_eq
          have hlin : ∀ (x c' : Fin k → ZMod (p ^ n)),
              x = ∑ r : Fin k, c' r • e r →
              (∑ l : Fin k, wnQ_zsmul p n (x l) (δ_raw l)) = wnQ_zsmul p n (c' r₀) ⟦g_r₀⟧ := by
            intro x c' hx
            have hx_el : x = ∑ l : Fin k, x l • el l := by
              ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, el]
              rw [Finset.sum_eq_single i]
              · simp
              · intro l _ hli; simp [ite_eq_right (Ne.symm hli)]
              · intro h; exact absurd (Finset.mem_univ i) h
            have hdecomp : x = ∑ r : Fin k, (∑ l : Fin k, x l * fC l r) • e r := by
              conv_lhs => rw [hx_el]
              simp_rw [hf_eq, Finset.smul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.sum_smul]
              refine Finset.sum_congr rfl fun l _ => by rw [mul_smul]
            have hsum_push : ∀ (s : Finset (Fin k)) (g : Fin k → ZMod (p ^ n)) (z : WnQ L p n),
                wnQ_zsmul p n (∑ l ∈ s, g l) z = ∑ l ∈ s, wnQ_zsmul p n (g l) z := by
              intro s g z
              induction s using Finset.induction_on with
              | empty => simp [wnQ_zsmul_zero_scalar]
              | insert a s ha ihs =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha, wnQ_zsmul_add_scalar, ihs]
            have h1 : (∑ l : Fin k, wnQ_zsmul p n (x l) (δ_raw l)) =
                wnQ_zsmul p n (∑ l : Fin k, x l * fC l r₀) ⟦g_r₀⟧ := by
              dsimp only [δ_raw]
              simp_rw [wnQ_zsmul_mul]
              exact (hsum_push Finset.univ (fun l => x l * fC l r₀) ⟦g_r₀⟧).symm
            rw [h1]
            exact hwelldef (fun r => ∑ l : Fin k, x l * fC l r) c' (hdecomp.symm.trans hx)
          have hδ_mem : δ_raw ∈ A := by
            intro c hc
            obtain ⟨c', hc_eq⟩ := hspan_proj c
            rw [hlin c c' hc_eq]
            obtain ⟨q₀, hq₀⟩ := (hmem_proj c').mp (hc_eq ▸ hc) r₀
            rw [hq₀, mul_comm, ← wnQ_zsmul_mul, hkill, wnQ_zsmul_zero_el]
          refine ⟨⟨δ_raw, hδ_mem⟩, ?_⟩
          have h1 := hlin ej cj hej
          have hlhs : (∑ l : Fin k, wnQ_zsmul p n (ej l) (δ_raw l)) = δ_raw j := by
            rw [Finset.sum_eq_single j]
            · simp only [ej, ↓reduceIte, wnQ_zsmul_one_scalar]
            · intro l _ hlj; simp only [ej, ite_eq_right hlj, wnQ_zsmul_zero_scalar]
            · intro h; exact absurd (Finset.mem_univ j) h
          rw [hlhs] at h1
          exact h1.trans hhit
        -- From `hex_V_hit` + `hInf`, prove infinite index of `ker (δ ↦ δ.1 j)`!
        intro s
        let f_opt : A → Option L := fun x =>
          if h : ∃ b : L, x.1 j = ⟦topV b⟧ then some (Classical.choose h) else none
        let sL : Finset L := s.biUnion fun x => match f_opt x with | none => ∅ | some b => {b}
        obtain ⟨u, hu⟩ := hInf sL
        obtain ⟨δ, hδ⟩ := hex_V_hit u
        refine ⟨δ, fun x hx heq0 => ?_⟩
        have hxj : x.1 j = ⟦topV u⟧ := by
          have hsub : δ.1 j - x.1 j = 0 := heq0
          rw [sub_eq_zero.mp hsub] at hδ; exact hδ
        have hex_b : ∃ b : L, x.1 j = ⟦topV b⟧ := ⟨u, hxj⟩
        have hb_mem : Classical.choose hex_b ∈ sL := by
          refine Finset.mem_biUnion.mpr ⟨x, hx, ?_⟩
          dsimp only [f_opt]
          split_ifs
          exact Finset.mem_singleton_self _
        have hb_eq : (⟦topV u⟧ : WnQ L p n) = ⟦topV (Classical.choose hex_b)⟧ :=
          hxj.symm.trans (Classical.choose_spec hex_b)
        rw [wnQ_mk_eq_iff, htopV_eq_iff] at hb_eq
        exact hu _ hb_mem hb_eq
    -- Split indices `j : Fin k` into live (infinite-index kernel) vs pinned, and invoke `bh_neumann_abelian_cosets`!
    let live_idx : Finset (Fin k) := Finset.univ.filter fun j => ¬ (∀ δ : A, δ.1 j = 0)
    let e_live := live_idx.equivFin
    let n_live := live_idx.card
    let H_sub : Fin n_live → AddSubgroup A := fun r_idx =>
      { carrier := { δ : A | δ.1 (e_live.symm r_idx).1 = 0 }
        zero_mem' := rfl
        add_mem' := fun {a b} ha hb => show a.1 (e_live.symm r_idx).1 + b.1 (e_live.symm r_idx).1 = 0 by
          change a.1 (e_live.symm r_idx).1 = 0 at ha
          change b.1 (e_live.symm r_idx).1 = 0 at hb
          rw [ha, hb, add_zero]
        neg_mem' := fun {a} ha => show -(a.1 (e_live.symm r_idx).1) = 0 by
          change a.1 (e_live.symm r_idx).1 = 0 at ha
          rw [ha, neg_zero] }
    have hH_inf (r_idx : Fin n_live) : ∀ s : Finset A, ∃ δ : A, ∀ x ∈ s, δ - x ∉ H_sub r_idx := by
      have hnot0 : ¬ (∀ δ : A, δ.1 (e_live.symm r_idx).1 = 0) :=
        (Finset.mem_filter.mp (e_live.symm r_idx).2).2
      exact (hcoord_dichot (e_live.symm r_idx).1).resolve_left hnot0
    let C : Finset (A × Fin n_live) := Finset.univ.biUnion fun r_idx : Fin n_live =>
      if h : ∃ g : A, y_pos (e_live.symm r_idx).1 + g.1 (e_live.symm r_idx).1 =
          ⟦η (e_live.symm r_idx).1⟧ then
        {(Classical.choose h, r_idx)}
      else ∅
    obtain ⟨δ_win, hδ_win⟩ := bh_neumann_abelian_cosets n_live H_sub hH_inf C
    obtain ⟨x_win, hx_win, hwin_pos, hwin_neg⟩ := hrealize δ_win
    refine ⟨x_win, hx_win, hwin_pos, fun j heq => ?_⟩
    have hq_eq : (⟦wnEval p (U j) x_win⟧ : WnQ L p n) = ⟦η j⟧ := (wnQ_mk_eq_iff p n _ _).mpr heq
    rw [hwin_neg j] at hq_eq
    by_cases hpin : ∀ δ : A, δ.1 j = 0
    · obtain ⟨x_j, hx_j, hxj_pos, hxj_neg⟩ := hneg_each j
      let δ_j_raw : Fin k → WnQ L p n := fun l => ⟦wnEval p (U l) x_j⟧ - y_pos l
      have hδ_j_in : δ_j_raw ∈ A := by
        intro c₂ ⟨c₁, hc_all⟩
        have hcon1 := coupled_Wn_submodule_constraint v p hHensel WU x₀ r hx_pos hc_all
        have hcon2 := coupled_Wn_submodule_constraint v p hHensel WU x₀ r hx_j hc_all
        have heq_both := wnEq_trans p hcon2 (wnEq_symm p hcon1)
        rw [← wnQ_mk_eq_iff, ← wnQ_mk_linComb, ← wnQ_mk_linComb, Fin.sum_univ_add, Fin.sum_univ_add] at heq_both
        have hpos_same :
            (∑ i : Fin m, wnQ_zsmul p n (Fin.append c₁ c₂ (Fin.castAdd k i))
              ⟦wnEval p (WU (Fin.castAdd k i)) x_j⟧) =
            ∑ i : Fin m, wnQ_zsmul p n (Fin.append c₁ c₂ (Fin.castAdd k i))
              ⟦wnEval p (WU (Fin.castAdd k i)) x_pos⟧ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [WU, Fin.append_left]
          rw [(wnQ_mk_eq_iff p n _ _).mpr (wnEq_trans p (hxj_pos i) (wnEq_symm p (hpos_sol i)))]
        rw [hpos_same] at heq_both
        have hneg_same := add_left_cancel heq_both
        have hsub0 : (∑ l : Fin k, wnQ_zsmul p n (c₂ l) (δ_j_raw l)) = 0 := by
          have hrew : (∑ l : Fin k, wnQ_zsmul p n (c₂ l) (δ_j_raw l)) =
              (∑ l : Fin k, wnQ_zsmul p n (c₂ l) ⟦wnEval p (U l) x_j⟧) -
              ∑ l : Fin k, wnQ_zsmul p n (c₂ l) (y_pos l) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun l _ => by
              dsimp only [δ_j_raw]; rw [sub_eq_add_neg, wnQ_zsmul_add, wnQ_zsmul_neg, ← sub_eq_add_neg]
          rw [hrew, sub_eq_zero]
          simpa [WU, y_pos] using hneg_same
        exact hsub0
      have h0j : δ_j_raw j = 0 := hpin ⟨δ_j_raw, hδ_j_in⟩
      have hwin0 : δ_win.1 j = 0 := hpin δ_win
      rw [hwin0, add_zero] at hq_eq
      have hxj_eq : (⟦wnEval p (U j) x_j⟧ : WnQ L p n) = ⟦η j⟧ := by
        rw [← hq_eq]; exact sub_eq_zero.mp h0j
      exact hxj_neg ((wnQ_mk_eq_iff p n _ _).mp hxj_eq)
    · have hj_live : j ∈ live_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpin⟩
      let r_idx := e_live ⟨j, hj_live⟩
      have hr_symm : (e_live.symm r_idx).1 = j :=
        congrArg Subtype.val (e_live.symm_apply_apply ⟨j, hj_live⟩)
      have hex_g : ∃ g : A, y_pos (e_live.symm r_idx).1 + g.1 (e_live.symm r_idx).1 =
          ⟦η (e_live.symm r_idx).1⟧ := by
        rw [hr_symm]; exact ⟨δ_win, hq_eq⟩
      have hmemC : (Classical.choose hex_g, r_idx) ∈ C := by
        refine Finset.mem_biUnion.mpr ⟨r_idx, Finset.mem_univ r_idx, ?_⟩
        split_ifs
        exact Finset.mem_singleton_self _
      apply hδ_win (Classical.choose hex_g, r_idx) hmemC
      change δ_win.1 (e_live.symm r_idx).1 - (Classical.choose hex_g).1 (e_live.symm r_idx).1 = 0
      have hg_spec : y_pos (e_live.symm r_idx).1 + (Classical.choose hex_g).1 (e_live.symm r_idx).1 =
          ⟦η (e_live.symm r_idx).1⟧ := Classical.choose_spec hex_g
      have hq_r : y_pos (e_live.symm r_idx).1 + δ_win.1 (e_live.symm r_idx).1 =
          ⟦η (e_live.symm r_idx).1⟧ := by
        rw [hr_symm]; exact hq_eq
      exact sub_eq_zero.mpr (add_left_cancel (hq_r.trans hg_spec.symm))

end WnMixedBooleanReduction

end MVLean.Research.LaurentDecidability.PerfectWittAllLength

