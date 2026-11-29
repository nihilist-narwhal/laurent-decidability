import MVLean.Research.LaurentDecidability.TateCurveDivisibility

/-!
# Wave 4 (W4-C1): Rank-2 Drinfeld Modules Over $\mathbb{F}_p((t))$

This module investigates the sole remaining characteristic-$p$-only arithmetic-geometry escape
hatch after the closure of split-multiplicative Tate curves (Waves 1 & 2): **rank-2 Drinfeld
$\mathbb{F}_p[T]$-modules**
$$\phi_T(X) = \theta X + g X^p + \Delta X^{p^2} \qquad (\Delta \in K^\times)$$
over a Henselian valued field $(K, v)$ of characteristic $p$.

## Main Results (Verdict: Exact Ore Factorization, Heisenberg Reduction & Complete Closure)

1. **Unconditional All-Prime Ore Factorization in $K\{\tau\}$ (`Tate–Drinfeld Split-Slope Regime`):**
   * `exists_unique_ore_unit` & `drinfeld_ore_factorization`: over ANY Henselian valued field
     $(K, v)$ of characteristic $p$, whenever $g \ne 0$, $\Delta \ne 0$, and
     $v(\Delta \theta^p) < v(g^{p+1})$ (equivalently $w(\Delta) + p w(\theta) > (p + 1) w(g)$,
     the exact Tate–Drinfeld split-slope / bad-reduction regime!), the monic reciprocal equation
     $W^{p+1} - W^p + \lambda = 0$ ($\lambda := \Delta \theta^p / g^{p+1} \in \mathfrak{m}$) yields
     a unique unit $U = W^{-1} \in 1 + \mathfrak{m}$ with $\lambda U^{p+1} - U + 1 = 0$, factoring
     $\phi_T$ **EXACTLY in $K\{\tau\}$** as a composition of two rank-1 operators:
     $$\phi_T = \psi_2 \circ \psi_1, \qquad \psi_1(X) = \gamma X + X^p,\quad \psi_2(Y) = \alpha Y + \Delta Y^p,$$
     with $\gamma = (\theta / g) U$ and $\alpha = g / U$ (zero field extensions, zero Tate series!).

2. **Exact All-Prime 2-Step Heisenberg Reduction & Exact $T$-Torsion Classification:**
   * `drinfeld_mem_range_iff_heisenberg`: whenever both rank-1 factors split ($-\gamma = c_1^{p-1}$,
     $-\alpha/\Delta = c_2^{p-1}$ — automatic for $p = 2$, and equivalent to
     $-\theta/g, -g/\Delta \in (K^\times)^{p-1}$ for odd $p$), for **EVERY** $y \in K$ (including
     arbitrarily deep poles!),
     $$y \in \phi_T(K) \iff \exists Z_2, Z_1 \in K,\quad \wp(Z_2) = \frac{y}{\Delta c_2^p} \;\land\; \wp(Z_1) = M Z_2,$$
     showing that split-slope rank-2 Drinfeld images collapse **strictly inside** 2-step
     Artin–Schreier Heisenberg predicates (Frontier W4-A) with connecting multiplier
     $M = c_2 / c_1^p$ satisfying $M^{p-1} = (\lambda U^{p+1})^{-1} = (U - 1)^{-1}$.
   * `drinfeld_connecting_multiplier_charTwo`: in char $2$, the exact closed-form identity
     $M - (\lambda^{-1} + 1) = \lambda U^4 \in \mathfrak{m} \subset \wp(K)$!
   * `drinfeld_connecting_multiplier_odd_char`: for every odd prime $p \ge 3$ with
     $\lambda = \mu^{p-1}$, $v(M - \zeta \mu^{-1}) \le v(\mu)^{p-2} < 1$, hence
     $M - \zeta \mu^{-1} \in \wp(K)$!
   * `drinfeld_full_torsion_charTwo_iff` & `drinfeld_torsion_rankOne_iff`: $K$-rational
     $T$-torsion $\phi[T](K) = \ker(\phi_T)$ is completely governed by Kummer $(p-1)$-th powers
     and a single rank-1 Artin–Schreier test on $\lambda^{-1}$!

3. **Complete All-Prime $\mathcal{O}_K$-Slice Reduction, $\Delta$-Erasure, & Non-Split Rigidity:**
   * `drinfeld_OK_slice_nonsplit_psi2_erasure`: for ANY prime $p$, whenever $v(g) = 1$,
     $v(\theta) < 1$, $v(\Delta)^{p-1} < v(\theta)^p$, and $-g/\Delta \notin (K^\times)^{p-1}$,
     $\phi_T(K) \cap \mathcal{O}_K = g \cdot \psi_1^{(0)}(K) \cap \mathcal{O}_K$ is **100%
     pointwise independent of $\Delta$** (yielding immediate divisible vs. non-divisible
     indistinguishability `drinfeld_nonsplit_divisible_vs_nondivisible_indistinguishable`)!
   * `drinfeld_OK_slice_charTwo_exact`: in char $2$, whenever $v(g) = 1$, $v(\theta) < 1$, and
     $v(\Delta) < v(\theta)^2$, for **EVERY** $y \in \mathcal{O}_K$,
     $$y \in \phi_T(K) \iff \frac{g y}{\theta^2} \in \wp(K) \;\lor\; \frac{g y}{\theta^2} + \frac{g^3}{\Delta \theta^2} + 1 \in \wp(K),$$
     yielding complete $\mathcal{O}_K$-slice + torsion indistinguishability under Referee §5A
     AS-equivalent spoofs (`drinfeld_OK_as_spoof_indistinguishable`) and $\Delta$-erasure whenever
     $\frac{g^3}{\Delta \theta^2} + 1 \notin \theta^{-2} \mathcal{O}_K + \wp(K)$
     (`drinfeld_OK_carlitz_erasure_charTwo`).
   * `drinfeld_nonsplit_single_slope_rigidity`: in the non-split / supersingular regime
     $v(g)^{p+1} < v(\Delta) v(\theta)^p$ with $v(\theta)/v(\Delta) \notin (\Gamma_0^\times)^{p^2 - 1}$,
     $\phi_T$ has zero $K$-rational $T$-torsion, is strictly valuation-monotone, covers the entire
     open Hensel disk $v(y)^{p^2 - 1} v(\Delta) < v(\theta)^{p^2}$, and satisfies a pure Presburger
     mod-$p^2$ valuation congruence $v(y) = v(\Delta) v(X)^{p^2}$ outside this disk!
-/

namespace MVLean.Research.LaurentDecidability.DrinfeldRankTwo

open Polynomial
open MVLean.Algebra.ValuedFields MVLean.Research.LaurentDecidability.TateDiv

universe u v

/-! ## Section 1: All-Prime Rank-2 Drinfeld Operators & Monic Hensel Primitives -/

section OperatorsAndHensel

variable {K : Type u} [Field K]

/-- Evaluation of a rank-2 Drinfeld operator $\phi_T(X) = \theta X + g X^p + \Delta X^{p^2}$. -/
def drinfeldEval (p : ℕ) (θ g Δ X : K) : K :=
  θ * X + g * X ^ p + Δ * X ^ (p ^ 2)

/-- Evaluation of a rank-1 linearized operator $\psi(X) = \gamma X + X^p$. -/
def rankOneEval (p : ℕ) (γ X : K) : K :=
  γ * X + X ^ p

/-- Artin–Schreier operator $\wp_p(x) = x^p - x$. -/
def wp (p : ℕ) (x : K) : K :=
  x ^ p - x

lemma drinfeldEval_add (p : ℕ) [Fact p.Prime] [CharP K p] (θ g Δ X Y : K) :
    drinfeldEval p θ g Δ (X + Y) = drinfeldEval p θ g Δ X + drinfeldEval p θ g Δ Y := by
  have hp2 : (X + Y) ^ (p ^ 2) = X ^ (p ^ 2) + Y ^ (p ^ 2) := by
    rw [sq, pow_mul, pow_mul, pow_mul, add_pow_char, add_pow_char]
  simp only [drinfeldEval, add_pow_char, hp2]
  ring

lemma drinfeldEval_zero (p : ℕ) [Fact p.Prime] (θ g Δ : K) :
    drinfeldEval p θ g Δ 0 = 0 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  simp [drinfeldEval, zero_pow hp, zero_pow (pow_ne_zero 2 hp)]

/-- Rank-2 Drinfeld operator as an additive homomorphism $K \to+ K$. -/
def drinfeldHom (p : ℕ) [Fact p.Prime] [CharP K p] (θ g Δ : K) : K →+ K where
  toFun := drinfeldEval p θ g Δ
  map_zero' := drinfeldEval_zero p θ g Δ
  map_add' := drinfeldEval_add p θ g Δ

lemma rankOneEval_add (p : ℕ) [Fact p.Prime] [CharP K p] (γ X Y : K) :
    rankOneEval p γ (X + Y) = rankOneEval p γ X + rankOneEval p γ Y := by
  simp only [rankOneEval, add_pow_char]
  ring

lemma rankOneEval_zero (p : ℕ) [Fact p.Prime] (γ : K) :
    rankOneEval p γ 0 = 0 := by
  simp [rankOneEval, zero_pow (Fact.out : p.Prime).ne_zero]

/-- Rank-1 linearized operator as an additive homomorphism $K \to+ K$. -/
def rankOneHom (p : ℕ) [Fact p.Prime] [CharP K p] (γ : K) : K →+ K where
  toFun := rankOneEval p γ
  map_zero' := rankOneEval_zero p γ
  map_add' := rankOneEval_add p γ

lemma wp_add (p : ℕ) [Fact p.Prime] [CharP K p] (x y : K) :
    wp p (x + y) = wp p x + wp p y := by
  simp only [wp, add_pow_char]
  ring

lemma wp_sub (p : ℕ) [Fact p.Prime] [CharP K p] (x y : K) :
    wp p (x - y) = wp p x - wp p y := by
  have h : (x - y) ^ p = x ^ p - y ^ p := by
    simpa only [frobenius_def] using (frobenius K p).map_sub x y
  simp only [wp, h]
  ring

lemma wp_zero (p : ℕ) [Fact p.Prime] : wp p (0 : K) = 0 := by
  simp [wp, zero_pow (Fact.out : p.Prime).ne_zero]

lemma wp_neg (p : ℕ) [Fact p.Prime] [CharP K p] (x : K) :
    wp p (-x) = -wp p x := by
  have h : (-x) ^ p = -(x ^ p) := by
    simpa only [frobenius_def] using (frobenius K p).map_neg x
  simp only [wp, h]
  ring

lemma wp_of_mem_primeField (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) :
    wp p (k : K) = 0 := by
  have h : ((k : K) ^ p) = (k : K) := by
    simpa only [frobenius_def] using map_natCast (frobenius K p) k
  simp [wp, h]

section HenselPrimitives

variable {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀) [HenselianLocalRing (ValRing v)]

omit [HenselianLocalRing (ValRing v)] in
/-- Helper: in any ring of characteristic $p$, `(p : ValRing v) = 0`. -/
lemma valRing_char_cast_zero (p : ℕ) [CharP K p] : ((p : ℕ) : ValRing v) = 0 := by
  apply Subtype.ext
  change (p : K) = 0
  exact CharP.cast_eq_zero K p

/-- **All-Prime Artin–Schreier Hensel Lemma:**
For ANY prime $p$ and ANY $c \in \mathfrak{m}$ ($v(c) < 1$), there is a unique $z \in \mathfrak{m}$
with $z^p - z = c$. -/
theorem exists_unique_wp_root (p : ℕ) [Fact p.Prime] [CharP K p] {c : K} (hc : v c < 1) :
    ∃! z : K, wp p z = c ∧ v z < 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let cO : ValRing v := ⟨c, hc.le⟩
  let f : Polynomial (ValRing v) := X ^ p - X - C cO
  have hf_monic : f.Monic := by
    have hsplit : f = X ^ p + (-X - C cO) := by simp only [f]; ring
    rw [hsplit]
    refine (monic_X_pow p).add_of_left ?_
    have h1 : (-X - C cO : Polynomial (ValRing v)).degree ≤ ((1 : ℕ) : WithBot ℕ) := by
      refine (degree_sub_le _ _).trans (max_le ?_ (degree_C_le.trans (by decide)))
      rw [degree_neg]; exact degree_X_le
    rw [degree_X_pow]
    exact lt_of_le_of_lt h1 (Nat.cast_lt.mpr (by omega))
  have hf_eval : v ((f.eval 0 : ValRing v) : K) < 1 := by
    have h0 : ((f.eval 0 : ValRing v) : K) = -c := by
      simp [f, cO, zero_pow (Fact.out : p.Prime).ne_zero]
    rw [h0, v.map_neg]; exact hc
  have hf_deriv : v ((f.derivative.eval 0 : ValRing v) : K) = 1 := by
    have hp0 : ((p : ℕ) : ValRing v) = 0 := valRing_char_cast_zero v p
    have hd : f.derivative = -1 := by
      simp only [f, derivative_sub, derivative_X_pow, derivative_X, derivative_C,
        hp0, map_zero, zero_mul, zero_sub, sub_zero]
    have h0 : ((f.derivative.eval 0 : ValRing v) : K) = -1 := by
      rw [hd]; simp
    rw [h0, v.map_neg, v.map_one]
  obtain ⟨zO, ⟨hz_root, hz_lt⟩, hz_uniq⟩ := hensel_lift_simple_root v f hf_monic 0 hf_eval hf_deriv
  have hz_lt' : v (zO : K) < 1 := by simpa using hz_lt
  have hz_eq : wp p (zO : K) = c := by
    have hr : zO ^ p - zO - cO = 0 := by simpa [f, IsRoot] using hz_root
    have hK := congrArg (fun x : ValRing v => (x : K)) hr
    change (zO : K) ^ p - (zO : K) - c = 0 at hK
    dsimp only [wp]; linear_combination hK
  refine ⟨(zO : K), ⟨hz_eq, hz_lt'⟩, ?_⟩
  rintro z' ⟨hz'_eq, hz'_lt⟩
  let z'O : ValRing v := ⟨z', hz'_lt.le⟩
  have hz'root : f.IsRoot z'O := by
    simp only [IsRoot, f, eval_sub, eval_pow, eval_X, eval_C]
    apply Subtype.ext
    change z' ^ p - z' - c = 0
    dsimp only [wp] at hz'_eq; linear_combination hz'_eq
  exact congrArg (fun x : ValRing v => (x : K)) (hz_uniq z'O ⟨hz'root, by simpa using hz'_lt⟩)

/-- **All-Prime Monic Perturbation Hensel Lemma ($W^p - W^{p-1} = c$):**
For ANY prime $p$ and ANY $c \in \mathfrak{m}$ ($v(c) < 1$), there is a unique $W \in 1 + \mathfrak{m}$
with $W^p - W^{p-1} = c$. -/
theorem exists_unique_monic_pow_sub_pred (p : ℕ) [Fact p.Prime] [CharP K p]
    {c : K} (hc : v c < 1) :
    ∃! W : K, W ^ p - W ^ (p - 1) = c ∧ v (W - 1) < 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let cO : ValRing v := ⟨c, hc.le⟩
  let f : Polynomial (ValRing v) := X ^ p - X ^ (p - 1) - C cO
  have hf_monic : f.Monic := by
    have hsplit : f = X ^ p + (-X ^ (p - 1) - C cO) := by simp only [f]; ring
    rw [hsplit]
    refine (monic_X_pow p).add_of_left ?_
    have h1 : (-X ^ (p - 1) - C cO : Polynomial (ValRing v)).degree ≤ ((p - 1 : ℕ) : WithBot ℕ) := by
      refine (degree_sub_le _ _).trans (max_le ?_ (degree_C_le.trans (Nat.cast_le.mpr (Nat.zero_le _))))
      rw [degree_neg, degree_X_pow]
    rw [degree_X_pow]
    exact lt_of_le_of_lt h1 (Nat.cast_lt.mpr (by omega))
  have hf_eval : v ((f.eval 1 : ValRing v) : K) < 1 := by
    have h1 : ((f.eval 1 : ValRing v) : K) = -c := by
      simp [f, cO]
    rw [h1, v.map_neg]; exact hc
  have hf_deriv : v ((f.derivative.eval 1 : ValRing v) : K) = 1 := by
    have hp0 : ((p : ℕ) : ValRing v) = 0 := valRing_char_cast_zero v p
    have hp1 : (((p - 1 : ℕ) : ValRing v)) = -1 := by
      apply Subtype.ext
      have hcast : ((p - 1 : ℕ) : K) + (1 : K) = (p : K) := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
      have hpK : (p : K) = 0 := CharP.cast_eq_zero K p
      change ((p - 1 : ℕ) : K) = -1
      linear_combination hcast + hpK
    have hd : f.derivative = X ^ (p - 1 - 1) := by
      simp only [f, derivative_sub, derivative_X_pow, derivative_C, hp0, hp1,
        map_zero, map_neg, map_one, zero_mul, zero_sub, sub_zero, neg_mul, one_mul, neg_neg]
    have h1 : ((f.derivative.eval 1 : ValRing v) : K) = 1 := by
      rw [hd]; simp
    rw [h1, v.map_one]
  obtain ⟨WO, ⟨hW_root, hW_lt⟩, hW_uniq⟩ := hensel_lift_simple_root v f hf_monic 1 hf_eval hf_deriv
  have hW_lt' : v ((WO : K) - 1) < 1 := by simpa using hW_lt
  have hW_eq : (WO : K) ^ p - (WO : K) ^ (p - 1) = c := by
    have hr : WO ^ p - WO ^ (p - 1) - cO = 0 := by simpa [f, IsRoot] using hW_root
    have hK := congrArg (fun x : ValRing v => (x : K)) hr
    change (WO : K) ^ p - (WO : K) ^ (p - 1) - c = 0 at hK
    linear_combination hK
  refine ⟨(WO : K), ⟨hW_eq, hW_lt'⟩, ?_⟩
  rintro W' ⟨hW'_eq, hW'_lt⟩
  have hW'_val : v W' = 1 := by
    simpa using val_eq_of_val_sub_lt v (x := W') (y := 1) (by simpa using hW'_lt)
  let W'O : ValRing v := ⟨W', hW'_val.le⟩
  have hW'root : f.IsRoot W'O := by
    simp only [IsRoot, f, eval_sub, eval_pow, eval_X, eval_C]
    apply Subtype.ext
    change W' ^ p - W' ^ (p - 1) - c = 0
    linear_combination hW'_eq
  exact congrArg (fun x : ValRing v => (x : K)) (hW_uniq W'O ⟨hW'root, by simpa using hW'_lt⟩)

omit [HenselianLocalRing (ValRing v)] in
/-- Helper: valuation of `1 + V + ... + V^(m-1)` is `1` whenever `v (V - 1) < 1` and `(m : K) ≠ 0`
(specifically `m = p - 1` in characteristic `p`). -/
lemma val_geom_sum_eq_one (p : ℕ) [Fact p.Prime] [CharP K p] {V : K} (hV : v (V - 1) < 1) :
    v (∑ i ∈ Finset.range (p - 1), V ^ i) = 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hV_val : v V = 1 := by
    simpa using val_eq_of_val_sub_lt v (x := V) (y := 1) (by simpa using hV)
  have hV_le : v V ≤ 1 := hV_val.le
  have hdiff_lt : v ((∑ i ∈ Finset.range (p - 1), V ^ i) - ((p - 1 : ℕ) : K)) < 1 := by
    have hsum : (∑ i ∈ Finset.range (p - 1), V ^ i) - ((p - 1 : ℕ) : K) =
        ∑ i ∈ Finset.range (p - 1), (V ^ i - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hsum]
    have hterm : ∀ i : ℕ, v (V ^ i - 1) < 1 := by
      intro i
      induction i with
      | zero => simp
      | succ k ih =>
        have hstep : V ^ (k + 1) - 1 = V ^ k * (V - 1) + (V ^ k - 1) := by ring
        rw [hstep]
        refine (v.map_add _ _).trans_lt (max_lt ?_ ih)
        rw [v.map_mul, map_pow]
        calc v V ^ k * v (V - 1) ≤ 1 * v (V - 1) :=
              mul_le_mul' (pow_le_one₀ zero_le hV_le) le_rfl
          _ = v (V - 1) := one_mul _
          _ < 1 := hV
    exact v.map_sum_lt' zero_lt_one (fun i _ => hterm i)
  have hm_eq : ((p - 1 : ℕ) : K) = -1 := by
    have hcast : ((p - 1 : ℕ) : K) + (1 : K) = (p : K) := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
    have hpK : (p : K) = 0 := CharP.cast_eq_zero K p
    linear_combination hcast + hpK
  rw [hm_eq] at hdiff_lt
  have hval := val_eq_of_val_sub_lt v (x := ∑ i ∈ Finset.range (p - 1), V ^ i) (y := -1)
    (by simpa [v.map_neg] using hdiff_lt)
  simpa [v.map_neg] using hval

/-- **All-Prime $(p - 1)$-th Root of Principal Units:**
For ANY prime $p$ and ANY principal unit $u \in 1 + \mathfrak{m}$, there exists a unique
$V \in 1 + \mathfrak{m}$ with $V^{p-1} = u$, and moreover $v(V - 1) = v(u - 1)$! -/
theorem exists_unique_principalUnit_root_pred (p : ℕ) [Fact p.Prime] [CharP K p]
    {u : K} (hu : v (u - 1) < 1) :
    ∃! V : K, V ^ (p - 1) = u ∧ v (V - 1) < 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hu_val : v u = 1 := by
    simpa using val_eq_of_val_sub_lt v (x := u) (y := 1) (by simpa using hu)
  let uO : ValRing v := ⟨u, hu_val.le⟩
  let f : Polynomial (ValRing v) := X ^ (p - 1) - C uO
  have hf_monic : f.Monic := by
    have hsplit : f = X ^ (p - 1) + (-C uO) := by simp only [f]; ring
    rw [hsplit]
    refine (monic_X_pow (p - 1)).add_of_left ?_
    rw [degree_neg, degree_X_pow]
    exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.mpr (show 0 < p - 1 by omega))
  have hf_eval : v ((f.eval 1 : ValRing v) : K) < 1 := by
    have h1 : ((f.eval 1 : ValRing v) : K) = 1 - u := by simp [f, uO]
    rw [h1, ← neg_sub u 1, v.map_neg]; exact hu
  have hf_deriv : v ((f.derivative.eval 1 : ValRing v) : K) = 1 := by
    have hp1 : (((p - 1 : ℕ) : ValRing v)) = -1 := by
      apply Subtype.ext
      have hcast : ((p - 1 : ℕ) : K) + (1 : K) = (p : K) := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
      have hpK : (p : K) = 0 := CharP.cast_eq_zero K p
      change ((p - 1 : ℕ) : K) = -1
      linear_combination hcast + hpK
    have hd : f.derivative = -(X ^ (p - 1 - 1)) := by
      simp only [f, derivative_sub, derivative_X_pow, derivative_C, hp1,
        map_neg, map_one, neg_mul, one_mul, sub_zero]
    have h1 : ((f.derivative.eval 1 : ValRing v) : K) = -1 := by
      rw [hd]; simp
    rw [h1, v.map_neg, v.map_one]
  obtain ⟨VO, ⟨hV_root, hV_lt⟩, hV_uniq⟩ := hensel_lift_simple_root v f hf_monic 1 hf_eval hf_deriv
  have hV_lt' : v ((VO : K) - 1) < 1 := by simpa using hV_lt
  have hV_eq : (VO : K) ^ (p - 1) = u := by
    have hr : VO ^ (p - 1) - uO = 0 := by simpa [f, IsRoot] using hV_root
    have hK := congrArg (fun x : ValRing v => (x : K)) hr
    change (VO : K) ^ (p - 1) - u = 0 at hK
    linear_combination hK
  refine ⟨(VO : K), ⟨hV_eq, hV_lt'⟩, ?_⟩
  rintro V' ⟨hV'_eq, hV'_lt⟩
  have hV'_val : v V' = 1 := by
    simpa using val_eq_of_val_sub_lt v (x := V') (y := 1) (by simpa using hV'_lt)
  let V'O : ValRing v := ⟨V', hV'_val.le⟩
  have hV'root : f.IsRoot V'O := by
    simp only [IsRoot, f, eval_sub, eval_pow, eval_X, eval_C]
    apply Subtype.ext
    change V' ^ (p - 1) - u = 0
    linear_combination hV'_eq
  exact congrArg (fun x : ValRing v => (x : K)) (hV_uniq V'O ⟨hV'root, by simpa using hV'_lt⟩)

omit [HenselianLocalRing (ValRing v)] in
/-- Exact valuation preservation for $(p - 1)$-th roots of principal units: $v(V - 1) = v(V^{p-1} - 1)$. -/
lemma val_sub_one_eq_of_pow_pred (p : ℕ) [Fact p.Prime] [CharP K p] {V : K}
    (hV : v (V - 1) < 1) :
    v (V ^ (p - 1) - 1) = v (V - 1) := by
  have hfac : V ^ (p - 1) - 1 = (V - 1) * ∑ i ∈ Finset.range (p - 1), V ^ i := by
    rw [mul_comm, geom_sum_mul]
  rw [hfac, v.map_mul, val_geom_sum_eq_one v p hV, mul_one]

end HenselPrimitives

end OperatorsAndHensel

/-! ## Section 2: Unconditional All-Prime Ore Factorization in $K\{\tau\}$ -/

section OreFactorization

variable {K : Type u} [Field K]
variable {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀) [HenselianLocalRing (ValRing v)]

/-- **All-Prime Ore Factorization Unit ($U \in 1 + \mathfrak{m}$ solving $\lambda U^{p+1} - U + 1 = 0$):**
Over ANY Henselian valued field $(K, v)$ of characteristic $p$ and ANY $\lambda \in \mathfrak{m}$,
substituting $W = U^{-1}$ converts $\lambda U^{p+1} - U + 1 = 0$ into the MONIC equation
$W^{p+1} - W^p + \lambda = 0$ (whose derivative at $W = 1$ in char $p$ is identically $1$!),
yielding a unique unit $U \in 1 + \mathfrak{m}$ with $v(U) = 1$ and $v(U - 1) = v(\lambda)$! -/
theorem exists_unique_ore_unit (p : ℕ) [Fact p.Prime] [CharP K p]
    {lam : K} (hlam : v lam < 1) :
    ∃! U : K, lam * U ^ (p + 1) - U + 1 = 0 ∧ v (U - 1) < 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let lamO : ValRing v := ⟨lam, hlam.le⟩
  let f : Polynomial (ValRing v) := X ^ (p + 1) - X ^ p + C lamO
  have hf_monic : f.Monic := by
    have hsplit : f = X ^ (p + 1) + (-X ^ p + C lamO) := by simp only [f]; ring
    rw [hsplit]
    refine (monic_X_pow (p + 1)).add_of_left ?_
    have h1 : (-X ^ p + C lamO : Polynomial (ValRing v)).degree ≤ (p : WithBot ℕ) := by
      refine (degree_add_le _ _).trans (max_le ?_ (degree_C_le.trans (Nat.cast_le.mpr (Nat.zero_le _))))
      rw [degree_neg, degree_X_pow]
    rw [degree_X_pow]
    exact lt_of_le_of_lt h1 (Nat.cast_lt.mpr (by omega))
  have hf_eval : v ((f.eval 1 : ValRing v) : K) < 1 := by
    have h1 : ((f.eval 1 : ValRing v) : K) = lam := by simp [f, lamO]
    rw [h1]; exact hlam
  have hf_deriv : v ((f.derivative.eval 1 : ValRing v) : K) = 1 := by
    have hp0 : ((p : ℕ) : ValRing v) = 0 := valRing_char_cast_zero v p
    have hp1 : (((p + 1 : ℕ) : ValRing v)) = 1 := by
      rw [Nat.cast_add, hp0, Nat.cast_one, zero_add]
    have hd : f.derivative = X ^ p := by
      simp only [f, derivative_add, derivative_sub, derivative_X_pow, derivative_C,
        hp0, hp1, map_one, map_zero, one_mul, zero_mul, sub_zero, add_zero, Nat.add_sub_cancel]
    have h1 : ((f.derivative.eval 1 : ValRing v) : K) = 1 := by
      rw [hd]; simp
    rw [h1, v.map_one]
  obtain ⟨WO, ⟨hW_root, hW_lt⟩, hW_uniq⟩ := hensel_lift_simple_root v f hf_monic 1 hf_eval hf_deriv
  have hW_lt' : v ((WO : K) - 1) < 1 := by simpa using hW_lt
  have hW_val : v (WO : K) = 1 := by
    simpa using val_eq_of_val_sub_lt v (x := (WO : K)) (y := 1) (by simpa using hW_lt')
  have hW_ne : (WO : K) ≠ 0 := fun h0 => by rw [h0, v.map_zero] at hW_val; exact zero_ne_one hW_val
  have hW_eq : (WO : K) ^ (p + 1) - (WO : K) ^ p + lam = 0 := by
    have hr : WO ^ (p + 1) - WO ^ p + lamO = 0 := by simpa [f, IsRoot] using hW_root
    exact congrArg (fun x : ValRing v => (x : K)) hr
  let U : K := (WO : K)⁻¹
  have hU_lt : v (U - 1) < 1 := by
    have hsub : U - 1 = -((WO : K) - 1) / (WO : K) := by
      dsimp only [U]; field_simp [hW_ne]; ring
    rw [hsub, map_div₀, v.map_neg, hW_val, div_one]
    exact hW_lt'
  have hU_eq : lam * U ^ (p + 1) - U + 1 = 0 := by
    dsimp only [U]
    rw [inv_pow]
    have hWp : (WO : K) ^ (p + 1) ≠ 0 := pow_ne_zero (p + 1) hW_ne
    have hmul : (WO : K) ^ (p + 1) * (lam * ((WO : K) ^ (p + 1))⁻¹ - (WO : K)⁻¹ + 1) =
        (WO : K) ^ (p + 1) - (WO : K) ^ p + lam := by
      rw [mul_add, mul_sub, mul_one, ← mul_assoc, mul_comm ((WO : K) ^ (p + 1)) lam, mul_assoc,
        mul_inv_cancel₀ hWp, mul_one, pow_succ, mul_assoc, mul_inv_cancel₀ hW_ne, mul_one]
      ring
    have h0 : (WO : K) ^ (p + 1) * (lam * ((WO : K) ^ (p + 1))⁻¹ - (WO : K)⁻¹ + 1) = 0 := by
      rw [hmul]; exact hW_eq
    exact (mul_eq_zero.mp h0).resolve_left hWp
  refine ⟨U, ⟨hU_eq, hU_lt⟩, ?_⟩
  rintro U' ⟨hU'_eq, hU'_lt⟩
  have hU'_val : v U' = 1 := by
    simpa using val_eq_of_val_sub_lt v (x := U') (y := 1) (by simpa using hU'_lt)
  have hU'_ne : U' ≠ 0 := fun h0 => by rw [h0, v.map_zero] at hU'_val; exact zero_ne_one hU'_val
  let W' : K := U'⁻¹
  have hW'_lt : v (W' - 1) < 1 := by
    have hsub : W' - 1 = -(U' - 1) / U' := by
      dsimp only [W']; field_simp [hU'_ne]; ring
    rw [hsub, map_div₀, v.map_neg, hU'_val, div_one]
    exact hU'_lt
  have hW'_val : v W' = 1 := by
    simpa using val_eq_of_val_sub_lt v (x := W') (y := 1) (by simpa using hW'_lt)
  let W'O : ValRing v := ⟨W', hW'_val.le⟩
  have hW'root : f.IsRoot W'O := by
    simp only [IsRoot, f, eval_add, eval_sub, eval_pow, eval_X, eval_C]
    apply Subtype.ext
    change W' ^ (p + 1) - W' ^ p + lam = 0
    dsimp only [W']
    have hU'p : U' ^ (p + 1) ≠ 0 := pow_ne_zero (p + 1) hU'_ne
    have hmul : U' ^ (p + 1) * ((U'⁻¹) ^ (p + 1) - (U'⁻¹) ^ p + lam) =
        lam * U' ^ (p + 1) - U' + 1 := by
      rw [inv_pow, inv_pow, mul_add, mul_sub, mul_inv_cancel₀ hU'p, pow_succ, mul_comm (U' ^ p) U',
        mul_assoc, mul_inv_cancel₀ (pow_ne_zero p hU'_ne), mul_one]
      ring
    have h0 : U' ^ (p + 1) * ((U'⁻¹) ^ (p + 1) - (U'⁻¹) ^ p + lam) = 0 := by
      rw [hmul]; exact hU'_eq
    exact (mul_eq_zero.mp h0).resolve_left hU'p
  have hWeq : W'O = WO := hW_uniq W'O ⟨hW'root, by simpa using hW'_lt⟩
  have hWeqK : U'⁻¹ = (WO : K) := congrArg (fun x : ValRing v => (x : K)) hWeq
  calc U' = (U'⁻¹)⁻¹ := (inv_inv U').symm
    _ = U := by rw [hWeqK]

/-- **THEOREM (Unconditional All-Prime Tate–Drinfeld Ore Factorization in $K\{\tau\}$):**
Over ANY Henselian valued field $(K, v)$ of characteristic $p$, for ANY rank-2 Drinfeld operator
$\phi_T(X) = \theta X + g X^p + \Delta X^{p^2}$ in the split-slope regime
$v(\Delta \theta^p) < v(g^{p+1})$ (with $g \ne 0$), there exist $U \in 1 + \mathfrak{m}$,
$\gamma = (\theta/g) U$, and $\alpha = g / U$ such that
$$\phi_T(X) = \alpha \cdot (\gamma X + X^p) + \Delta \cdot (\gamma X + X^p)^p$$
for ALL $X \in K$! -/
theorem drinfeld_ore_factorization (p : ℕ) [Fact p.Prime] [CharP K p]
    {θ g Δ : K} (hg : g ≠ 0) (hsplit : v (Δ * θ ^ p) < v (g ^ (p + 1))) :
    ∃ U : K,
      let lam := Δ * θ ^ p / g ^ (p + 1)
      let γ := (θ / g) * U
      let α := g / U
      v (U - 1) < 1 ∧
      v U = 1 ∧
      U ≠ 0 ∧
      lam * U ^ (p + 1) - U + 1 = 0 ∧
      v (U - 1) = v lam ∧
      α * γ = θ ∧
      α + Δ * γ ^ p = g ∧
      ∀ X : K, drinfeldEval p θ g Δ X = α * rankOneEval p γ X + Δ * (rankOneEval p γ X) ^ p := by
  set lam : K := Δ * θ ^ p / g ^ (p + 1)
  have hgp_pos : 0 < v (g ^ (p + 1)) :=
    zero_lt_iff.mpr (v.ne_zero_iff.mpr (pow_ne_zero (p + 1) hg))
  have hlam : v lam < 1 := by
    dsimp only [lam]
    rw [map_div₀, div_lt_one₀ hgp_pos]
    exact hsplit
  obtain ⟨U, ⟨hU_eq, hU_lt⟩, _⟩ := exists_unique_ore_unit v p hlam
  have hU_val : v U = 1 := by
    simpa using val_eq_of_val_sub_lt v (x := U) (y := 1) (by simpa using hU_lt)
  have hU_ne : U ≠ 0 := fun h0 => by rw [h0, v.map_zero] at hU_val; exact zero_ne_one hU_val
  have hU_sub_val : v (U - 1) = v lam := by
    have hsub : U - 1 = lam * U ^ (p + 1) := by linear_combination -hU_eq
    rw [hsub, v.map_mul, map_pow, hU_val, one_pow, mul_one]
  set γ : K := (θ / g) * U
  set α : K := g / U
  have hαγ : α * γ = θ := by
    dsimp only [α, γ]
    field_simp [hg, hU_ne]
  have hαΔ : α + Δ * γ ^ p = g := by
    dsimp only [α, γ]
    have hlam_eq : Δ * θ ^ p = lam * g ^ (p + 1) := by
      dsimp only [lam]; rw [div_mul_cancel₀ _ (pow_ne_zero (p + 1) hg)]
    have hmul : U * g ^ p * (g / U + Δ * ((θ / g) * U) ^ p) =
        g ^ (p + 1) * (1 + lam * U ^ (p + 1)) := by
      rw [mul_pow, div_pow, mul_add]
      have h1 : U * g ^ p * (g / U) = g ^ (p + 1) := by
        rw [pow_succ]; field_simp [hU_ne]
      have h2 : U * g ^ p * (Δ * (θ ^ p / g ^ p * U ^ p)) = (Δ * θ ^ p) * U ^ (p + 1) := by
        rw [pow_succ]
        field_simp [pow_ne_zero p hg]
      rw [h1, h2, hlam_eq]
      ring
    have h1lam : 1 + lam * U ^ (p + 1) = U := by linear_combination hU_eq
    rw [h1lam] at hmul
    have hprod : U * g ^ p * (g / U + Δ * ((θ / g) * U) ^ p - g) = 0 := by
      rw [mul_sub, hmul, pow_succ]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hU_ne (pow_ne_zero p hg)))
  refine ⟨U, hU_lt, hU_val, hU_ne, hU_eq, hU_sub_val, hαγ, hαΔ, ?_⟩
  intro X
  have hxp2 : (X ^ p) ^ p = X ^ (p ^ 2) := by rw [← pow_mul, sq]
  have hlin : α * (γ * X + X ^ p) + Δ * (γ ^ p * X ^ p + X ^ (p ^ 2)) =
      (α * γ) * X + (α + Δ * γ ^ p) * X ^ p + Δ * X ^ (p ^ 2) := by ring
  calc drinfeldEval p θ g Δ X
      = (α * γ) * X + (α + Δ * γ ^ p) * X ^ p + Δ * X ^ (p ^ 2) := by rw [hαγ, hαΔ]; rfl
    _ = α * (γ * X + X ^ p) + Δ * (γ ^ p * X ^ p + X ^ (p ^ 2)) := hlin.symm
    _ = α * rankOneEval p γ X + Δ * (rankOneEval p γ X) ^ p := by
        simp only [rankOneEval, add_pow_char, mul_pow, hxp2]

end OreFactorization

/-! ## Section 3: Exact 2-Step Heisenberg Reduction, Connecting Multiplier $M$, & $T$-Torsion -/

section HeisenbergAndTorsion

variable {K : Type u} [Field K]

/-- **Exact All-$K$ 2-Step Heisenberg Equivalence (Pure Field Algebra):**
Whenever $\phi_T = \psi_2 \circ \psi_1$ and BOTH rank-1 factors split ($-\gamma = c_1^{p-1}$,
$-\alpha/\Delta = c_2^{p-1}$ with $c_1, c_2, \Delta \ne 0$), for **EVERY** $y \in K$ (including
arbitrarily deep poles!),
$$y \in \phi_T(K) \iff \exists Z_2, Z_1 \in K,\quad \wp_p(Z_2) = \frac{y}{\Delta c_2^p} \;\land\; \wp_p(Z_1) = \frac{c_2}{c_1^p} Z_2!!$$
Thus every split-slope rank-2 Drinfeld image collapses strictly inside a 2-step Heisenberg
Artin–Schreier predicate (Frontier W4-A)! -/
theorem drinfeld_mem_range_iff_heisenberg (p : ℕ) [Fact p.Prime] [CharP K p]
    {θ g Δ γ α c₁ c₂ : K}
    (hΔ : Δ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hfac : ∀ X : K, drinfeldEval p θ g Δ X = α * rankOneEval p γ X + Δ * (rankOneEval p γ X) ^ p)
    (hγ : -γ = c₁ ^ (p - 1)) (hαΔ : -(α / Δ) = c₂ ^ (p - 1)) (y : K) :
    (∃ X : K, drinfeldEval p θ g Δ X = y) ↔
      ∃ Z₂ Z₁ : K, wp p Z₂ = y / (Δ * c₂ ^ p) ∧ wp p Z₁ = (c₂ / c₁ ^ p) * Z₂ := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hc₁p : c₁ ^ p = c₁ * c₁ ^ (p - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hp1, pow_succ, mul_comm]
  have hc₂p : c₂ ^ p = c₂ * c₂ ^ (p - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hp1, pow_succ, mul_comm]
  have hψ₁ : ∀ Z : K, rankOneEval p γ (c₁ * Z) = c₁ ^ p * wp p Z := by
    intro Z
    dsimp only [rankOneEval, wp]
    have hγ' : γ = -(c₁ ^ (p - 1)) := by linear_combination -hγ
    rw [hγ', mul_pow, hc₁p]; ring
  have hψ₂ : ∀ Z : K, α * (c₂ * Z) + Δ * (c₂ * Z) ^ p = Δ * c₂ ^ p * wp p Z := by
    intro Z
    dsimp only [wp]
    have hα' : α = -(Δ * c₂ ^ (p - 1)) := by
      have hm : -(α / Δ) * Δ = c₂ ^ (p - 1) * Δ := congrArg (· * Δ) hαΔ
      rw [neg_mul, div_mul_cancel₀ _ hΔ] at hm
      linear_combination -hm
    rw [hα', mul_pow, hc₂p]; ring
  have hΔc₂p : Δ * c₂ ^ p ≠ 0 := mul_ne_zero hΔ (pow_ne_zero p hc₂)
  have hc₁p_ne : c₁ ^ p ≠ 0 := pow_ne_zero p hc₁
  constructor
  · rintro ⟨X, hX⟩
    let Z₁ : K := X / c₁
    let Y : K := rankOneEval p γ X
    let Z₂ : K := Y / c₂
    refine ⟨Z₂, Z₁, ?_, ?_⟩
    · have hY_eq : c₂ * Z₂ = Y := mul_div_cancel₀ Y hc₂
      have hval : Δ * c₂ ^ p * wp p Z₂ = y := by
        rw [← hψ₂ Z₂, hY_eq]
        dsimp only [Y]; rw [← hfac X]; exact hX
      rw [← hval, mul_div_cancel_left₀ _ hΔc₂p]
    · have hX_eq : c₁ * Z₁ = X := mul_div_cancel₀ X hc₁
      have hY1 : c₁ ^ p * wp p Z₁ = c₂ * Z₂ := by
        rw [← hψ₁ Z₁, hX_eq, mul_div_cancel₀ Y hc₂]
      field_simp [hc₁p_ne]
      linear_combination hY1
  · rintro ⟨Z₂, Z₁, hZ₂, hZ₁⟩
    refine ⟨c₁ * Z₁, ?_⟩
    rw [hfac, hψ₁ Z₁]
    have hY_eq : c₁ ^ p * wp p Z₁ = c₂ * Z₂ := by
      rw [hZ₁]; field_simp [hc₁p_ne]
    rw [hY_eq, hψ₂ Z₂, hZ₂, mul_div_cancel₀ _ hΔc₂p]

/-- **Exact All-Prime Connecting Multiplier Identity:**
When $M = c_2 / c_1^p$ with $-\gamma = c_1^{p-1}$, $-\alpha/\Delta = c_2^{p-1}$, $\gamma = (\theta/g) U$,
$\alpha = g/U$, and $\lambda = \Delta \theta^p / g^{p+1}$ satisfies $\lambda U^{p+1} - U + 1 = 0$:
$$M^{p-1} = \frac{1}{\lambda U^{p+1}} = \frac{1}{U - 1}!!$$ -/
theorem drinfeld_connecting_multiplier_pow (p : ℕ) [Fact p.Prime] [CharP K p]
    {θ g Δ U c₁ c₂ : K}
    (hθ : θ ≠ 0) (hg : g ≠ 0) (hΔ : Δ ≠ 0) (hU : U ≠ 0)
    (hU_eq : (Δ * θ ^ p / g ^ (p + 1)) * U ^ (p + 1) - U + 1 = 0)
    (hc₁_eq : -((θ / g) * U) = c₁ ^ (p - 1))
    (hc₂_eq : -((g / U) / Δ) = c₂ ^ (p - 1)) :
    let lam := Δ * θ ^ p / g ^ (p + 1)
    let M := c₂ / c₁ ^ p
    M ^ (p - 1) = (lam * U ^ (p + 1))⁻¹ ∧ M ^ (p - 1) = (U - 1)⁻¹ := by
  have hneg1 : (-1 : K) ^ p = -1 := by
    simpa only [frobenius_def, map_one] using (frobenius K p).map_neg (1 : K)
  have h1 : (c₂ / c₁ ^ p) ^ (p - 1) = ((Δ * θ ^ p / g ^ (p + 1)) * U ^ (p + 1))⁻¹ := by
    rw [div_pow, ← pow_mul, mul_comm p (p - 1), pow_mul, ← hc₁_eq, ← hc₂_eq]
    have hpow_neg : (-((θ / g) * U)) ^ p = -((θ / g) ^ p * U ^ p) := by
      rw [show -((θ / g) * U) = (-1) * ((θ / g) * U) by ring, mul_pow, hneg1, mul_pow]
      ring
    rw [hpow_neg, div_pow, pow_succ g, pow_succ U]
    field_simp [hθ, hg, hΔ, hU]
  have h2 : (Δ * θ ^ p / g ^ (p + 1)) * U ^ (p + 1) = U - 1 := by
    linear_combination hU_eq
  exact ⟨h1, by rw [h1, h2]⟩

/-- **Characteristic-2 Exact Connecting Multiplier Identity:**
In characteristic $2$, $M = \frac{\alpha}{\Delta \gamma^2} = \frac{1}{\lambda U^3}$ satisfies the
EXACT rational identity
$$M - \left(\frac{g^3}{\Delta \theta^2} + 1\right) = \lambda U^4!!$$
Zero power series, zero truncation — whenever $v(\lambda) < 1$ and $v(U) = 1$, $M - (\lambda^{-1} + 1)$
lies directly in $\mathfrak{m} \subset \wp_2(K)$! -/
theorem drinfeld_connecting_multiplier_charTwo [CharP K 2]
    {θ g Δ U : K} (hθ : θ ≠ 0) (hg : g ≠ 0) (hΔ : Δ ≠ 0) (hU : U ≠ 0)
    (hU_eq : (Δ * θ ^ 2 / g ^ 3) * U ^ 3 - U + 1 = 0) :
    let lam := Δ * θ ^ 2 / g ^ 3
    let M := (g / U) / (Δ * ((θ / g) * U) ^ 2)
    M - (g ^ 3 / (Δ * θ ^ 2) + 1) = lam * U ^ 4 := by
  have h20 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  set lam : K := Δ * θ ^ 2 / g ^ 3
  have hlam_ne : lam ≠ 0 := div_ne_zero (mul_ne_zero hΔ (pow_ne_zero 2 hθ)) (pow_ne_zero 3 hg)
  have hM_eq : (g / U) / (Δ * ((θ / g) * U) ^ 2) = (lam * U ^ 3)⁻¹ := by
    dsimp only [lam]; field_simp [hθ, hg, hΔ, hU]
  have hinv_eq : g ^ 3 / (Δ * θ ^ 2) = lam⁻¹ := by
    dsimp only [lam]; field_simp [hθ, hg, hΔ]
  change (g / U) / (Δ * ((θ / g) * U) ^ 2) - (g ^ 3 / (Δ * θ ^ 2) + 1) = lam * U ^ 4
  rw [hM_eq, hinv_eq]
  have hlamU3 : lam * U ^ 3 = U - 1 := by linear_combination hU_eq
  have hcore : ∀ {L V : K}, L ≠ 0 → V ≠ 0 → L * V ^ 3 = V - 1 →
      (L * V ^ 3)⁻¹ - (L⁻¹ + 1) = L * V ^ 4 := by
    intro L V hL hV hLV
    field_simp [hL, hV]
    linear_combination -(1 + V * (L * V ^ 3 + V - 1)) * hLV + (1 - V ^ 3 + V ^ 2 - V) * h20
  exact hcore hlam_ne hU hlamU3

/-- **All-Odd-Prime Connecting Multiplier Approximation:**
For EVERY odd prime $p \ge 3$ over a Henselian valued field $(K, v)$ of char $p$, if
$\lambda = \mu^{p-1}$ ($\mu \in \mathfrak{m} \setminus \{0\}$) and $M^{p-1} = (\lambda U^{p+1})^{-1}$,
then there exists $\zeta \in K^\times$ with $\zeta^{p-1} = 1$ such that
$$v(M - \zeta \mu^{-1}) \le v(\mu)^{p-2} < 1, \qquad \text{hence } M - \zeta \mu^{-1} \in \wp_p(K)!!$$ -/
theorem drinfeld_connecting_multiplier_odd_char
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) [HenselianLocalRing (ValRing v)]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp2 : p ≠ 2)
    {μ U M : K} (hμ0 : μ ≠ 0) (hμ : v μ < 1)
    (hU_lt : v (U - 1) < 1) (hU_sub : v (U - 1) = v (μ ^ (p - 1)))
    (hM_pow : M ^ (p - 1) = (μ ^ (p - 1) * U ^ (p + 1))⁻¹) :
    ∃ ζ : K, ζ ^ (p - 1) = 1 ∧ v (M - ζ * μ⁻¹) ≤ v μ ^ (p - 2) ∧
      ∃ z : K, wp p z = M - ζ * μ⁻¹ := by
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have h2 := hp_prime.two_le; omega
  have hU_val : v U = 1 := by
    simpa using val_eq_of_val_sub_lt v (x := U) (y := 1) (by simpa using hU_lt)
  have hU_ne : U ≠ 0 := fun h0 => by rw [h0, v.map_zero] at hU_val; exact zero_ne_one hU_val
  set u : K := (U ^ (p + 1))⁻¹
  have hu_sub_le : v (u - 1) ≤ v μ ^ (p - 1) := by
    have hdiff : u - 1 = -(U ^ (p + 1) - 1) / U ^ (p + 1) := by
      dsimp only [u]; field_simp [pow_ne_zero (p + 1) hU_ne]; ring
    rw [hdiff, map_div₀, v.map_neg, map_pow, hU_val, one_pow, div_one]
    have hfac : U ^ (p + 1) - 1 = (U - 1) * ∑ i ∈ Finset.range (p + 1), U ^ i := by
      rw [mul_comm, geom_sum_mul]
    rw [hfac, v.map_mul, hU_sub, map_pow]
    have hsum_le : v (∑ i ∈ Finset.range (p + 1), U ^ i) ≤ 1 := by
      have hgen : ∀ n : ℕ, v (∑ i ∈ Finset.range n, U ^ i) ≤ 1 := by
        intro n
        induction n with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ]
          exact (v.map_add _ _).trans (max_le ih (by rw [map_pow, hU_val, one_pow]))
      exact hgen (p + 1)
    calc v μ ^ (p - 1) * v (∑ i ∈ Finset.range (p + 1), U ^ i)
        ≤ v μ ^ (p - 1) * 1 := mul_le_mul' le_rfl hsum_le
      _ = v μ ^ (p - 1) := mul_one _
  have hu_lt : v (u - 1) < 1 := hu_sub_le.trans_lt (pow_lt_one₀ zero_le hμ (by omega))
  obtain ⟨V, ⟨hV_eq, hV_lt⟩, _⟩ := exists_unique_principalUnit_root_pred v p hu_lt
  have hV_val : v V = 1 := by
    simpa using val_eq_of_val_sub_lt v (x := V) (y := 1) (by simpa using hV_lt)
  have hV_ne : V ≠ 0 := fun h0 => by rw [h0, v.map_zero] at hV_val; exact zero_ne_one hV_val
  have hV_sub_le : v (V - 1) ≤ v μ ^ (p - 1) := by
    rw [← val_sub_one_eq_of_pow_pred v p hV_lt, hV_eq]
    exact hu_sub_le
  set ζ : K := (μ * M) / V
  have hζ_pow : ζ ^ (p - 1) = 1 := by
    dsimp only [ζ]
    rw [div_pow, mul_pow, hM_pow, hV_eq]
    dsimp only [u]
    rw [mul_inv]
    field_simp [pow_ne_zero (p - 1) hμ0, pow_ne_zero (p + 1) hU_ne]
  have hζ_val : v ζ = 1 := by
    have hpow1 : v ζ ^ (p - 1) = 1 := by rw [← map_pow, hζ_pow, v.map_one]
    rcases lt_trichotomy (v ζ) 1 with hlt | heq | hgt
    · exact absurd hpow1 (pow_lt_one₀ zero_le hlt (by omega)).ne
    · exact heq
    · exact absurd hpow1 (one_lt_pow₀ hgt (by omega)).ne'
  have hM_diff : M - ζ * μ⁻¹ = ζ * μ⁻¹ * (V - 1) := by
    dsimp only [ζ]; field_simp [hμ0, hV_ne]
  have hdiff_le : v (M - ζ * μ⁻¹) ≤ v μ ^ (p - 2) := by
    rw [hM_diff, v.map_mul, v.map_mul, hζ_val, one_mul, map_inv₀]
    have hpow_split : v μ ^ (p - 1) = v μ * v μ ^ (p - 2) := by
      conv_lhs => rw [show p - 1 = (p - 2) + 1 by omega, pow_succ, mul_comm]
    have hμ_v_ne : v μ ≠ 0 := v.ne_zero_iff.mpr hμ0
    calc (v μ)⁻¹ * v (V - 1)
        ≤ (v μ)⁻¹ * v μ ^ (p - 1) := mul_le_mul' le_rfl hV_sub_le
      _ = (v μ)⁻¹ * (v μ * v μ ^ (p - 2)) := by rw [hpow_split]
      _ = v μ ^ (p - 2) := inv_mul_cancel_left₀ hμ_v_ne _
  have hdiff_lt : v (M - ζ * μ⁻¹) < 1 := hdiff_le.trans_lt (pow_lt_one₀ zero_le hμ (by omega))
  obtain ⟨z, ⟨hz_eq, _⟩, _⟩ := exists_unique_wp_root v p hdiff_lt
  exact ⟨ζ, hζ_pow, hdiff_le, z, hz_eq⟩

/-- **Rank-1 Torsion Criterion (Pure Kummer $(p - 1)$-th Power):**
For ANY prime $p$ and ANY field $K$ of char $p$, $\psi(X) = \gamma X + X^p$ has a nonzero root
in $K$ iff $-\gamma \in (K^\times)^{p-1}$! -/
theorem rankOne_nontrivial_ker_iff (p : ℕ) [Fact p.Prime] {γ : K} :
    (∃ X : K, X ≠ 0 ∧ rankOneEval p γ X = 0) ↔ ∃ c : K, c ≠ 0 ∧ c ^ (p - 1) = -γ := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  constructor
  · rintro ⟨X, hX, heq⟩
    refine ⟨X, hX, ?_⟩
    dsimp only [rankOneEval] at heq
    have hXp : X ^ p = X * X ^ (p - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hp1, pow_succ, mul_comm]
    rw [hXp] at heq
    have hfac : X * (γ + X ^ (p - 1)) = 0 := by linear_combination heq
    have h0 := (mul_eq_zero.mp hfac).resolve_left hX
    linear_combination h0
  · rintro ⟨c, hc, hce⟩
    refine ⟨c, hc, ?_⟩
    dsimp only [rankOneEval]
    have hcp : c ^ p = c * c ^ (p - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hp1, pow_succ, mul_comm]
    rw [hcp, hce]; ring

/-- **Characteristic-2 Full $K$-Rational $T$-Torsion Criterion:**
Over ANY Henselian valued field $(K, v)$ of characteristic $2$, in the split-slope regime
$v(\Delta \theta^2) < v(g^3)$ ($\theta, g, \Delta \ne 0$):
1. $\phi_T$ ALWAYS has the nonzero $K$-rational $T$-torsion point $\gamma = (\theta / g) U$;
2. $\phi[T](K)$ has full rank $2$ ($\exists X_2 \in K,\; \phi_T(X_2) = 0 \land X_2 \ne 0 \land X_2 \ne \gamma$)
   **IF AND ONLY IF** $\frac{g^3}{\Delta \theta^2} + 1 \in \wp_2(K)$! -/
theorem drinfeld_full_torsion_charTwo_iff
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) [HenselianLocalRing (ValRing v)] [CharP K 2]
    {θ g Δ : K} (hθ : θ ≠ 0) (hg : g ≠ 0) (hΔ : Δ ≠ 0)
    (hsplit : v (Δ * θ ^ 2) < v (g ^ 3)) :
    ∃ γ : K, γ ≠ 0 ∧ drinfeldEval 2 θ g Δ γ = 0 ∧
      ((∃ X₂ : K, drinfeldEval 2 θ g Δ X₂ = 0 ∧ X₂ ≠ 0 ∧ X₂ ≠ γ) ↔
        ∃ z : K, wp 2 z = g ^ 3 / (Δ * θ ^ 2) + 1) := by
  have h20 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  obtain ⟨U, hU_lt, hU_val, hU_ne, hU_eq, _, _, _, hfac⟩ :=
    drinfeld_ore_factorization v 2 hg (by simpa using hsplit)
  set γ : K := (θ / g) * U
  set α : K := g / U
  set lam : K := Δ * θ ^ 2 / g ^ 3
  set M : K := α / (Δ * γ ^ 2)
  have hγ_ne : γ ≠ 0 := mul_ne_zero (div_ne_zero hθ hg) hU_ne
  have hα_ne : α ≠ 0 := div_ne_zero hg hU_ne
  have hγ_root : rankOneEval 2 γ γ = 0 := by
    dsimp only [rankOneEval]; linear_combination (γ ^ 2) * h20
  have hφ_γ : drinfeldEval 2 θ g Δ γ = 0 := by
    rw [hfac, hγ_root]; ring
  have hM_diff : M - (g ^ 3 / (Δ * θ ^ 2) + 1) = lam * U ^ 4 :=
    drinfeld_connecting_multiplier_charTwo hθ hg hΔ hU_ne hU_eq
  have hlam_lt : v lam < 1 := by
    dsimp only [lam]
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr (v.ne_zero_iff.mpr (pow_ne_zero 3 hg)))]
    exact hsplit
  have hdiff_lt : v (M - (g ^ 3 / (Δ * θ ^ 2) + 1)) < 1 := by
    rw [hM_diff, v.map_mul, map_pow, hU_val, one_pow, mul_one]; exact hlam_lt
  obtain ⟨z₀, ⟨hz₀_eq, _⟩, _⟩ := exists_unique_wp_root v 2 hdiff_lt
  have hM_wp_iff : (∃ z : K, wp 2 z = M) ↔ (∃ z : K, wp 2 z = g ^ 3 / (Δ * θ ^ 2) + 1) := by
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z - z₀, ?_⟩
      rw [wp_sub, hz, hz₀_eq]; ring
    · rintro ⟨z, hz⟩
      refine ⟨z + z₀, ?_⟩
      rw [wp_add, hz, hz₀_eq]; ring
  refine ⟨γ, hγ_ne, hφ_γ, ?_⟩
  rw [← hM_wp_iff]
  constructor
  · rintro ⟨X₂, hX₂_root, hX₂_ne0, hX₂_neγ⟩
    set Y : K := rankOneEval 2 γ X₂
    have hY_ne0 : Y ≠ 0 := by
      intro hY0
      have hfacY : X₂ * (X₂ + γ) = 0 := by dsimp only [Y, rankOneEval] at hY0; linear_combination hY0
      rcases mul_eq_zero.mp hfacY with h0 | h1
      · exact hX₂_ne0 h0
      · apply hX₂_neγ; linear_combination h1 - γ * h20
    have hY_eq : Y = α / Δ := by
      rw [hfac] at hX₂_root
      have hfac2 : Y * (α + Δ * Y) = 0 := by linear_combination hX₂_root
      have hlin := (mul_eq_zero.mp hfac2).resolve_left hY_ne0
      field_simp [hΔ]
      linear_combination -hlin + (Δ * Y) * h20
    refine ⟨X₂ / γ, ?_⟩
    dsimp only [wp, M]
    have hdiv : (X₂ / γ) ^ 2 - X₂ / γ = Y / γ ^ 2 := by
      have h1 : γ ^ 2 * ((X₂ / γ) ^ 2 - X₂ / γ) = X₂ ^ 2 - γ * X₂ := by
        rw [mul_sub, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hγ_ne), sq γ, mul_assoc,
          mul_div_cancel₀ _ hγ_ne]
      have h2 : γ ^ 2 * (Y / γ ^ 2) = Y := mul_div_cancel₀ Y (pow_ne_zero 2 hγ_ne)
      apply mul_left_cancel₀ (pow_ne_zero 2 hγ_ne)
      rw [h1, h2]
      dsimp only [Y, rankOneEval]
      linear_combination -(γ * X₂) * h20
    rw [hdiv, hY_eq]
    field_simp [hΔ, hγ_ne]
  · rintro ⟨z, hz⟩
    refine ⟨γ * z, ?_, ?_, ?_⟩
    · have hY : rankOneEval 2 γ (γ * z) = α / Δ := by
        dsimp only [rankOneEval]
        have hstep : γ * (γ * z) + (γ * z) ^ 2 = γ ^ 2 * wp 2 z := by
          dsimp only [wp]; linear_combination (γ ^ 2 * z) * h20
        rw [hstep, hz]
        dsimp only [M]; field_simp [hΔ, hγ_ne]
      rw [hfac, hY]
      field_simp [hΔ]
      linear_combination (α ^ 2) * h20
    · intro h0
      have hz0 : z = 0 := (mul_eq_zero.mp h0).resolve_left hγ_ne
      rw [hz0, wp_zero] at hz
      have hM_ne : M ≠ 0 := div_ne_zero hα_ne (mul_ne_zero hΔ (pow_ne_zero 2 hγ_ne))
      exact hM_ne hz.symm
    · intro hγz
      have hz1 : z = 1 := by
        have hm : γ * (z - 1) = 0 := by linear_combination hγz
        exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hγ_ne)
      rw [hz1, show wp 2 (1 : K) = 0 by simp [wp]] at hz
      have hM_ne : M ≠ 0 := div_ne_zero hα_ne (mul_ne_zero hΔ (pow_ne_zero 2 hγ_ne))
      exact hM_ne hz.symm

end HeisenbergAndTorsion

/-! ## Section 4: Complete All-Prime $\mathcal{O}_K$-Slice Reduction, $\Delta$-Erasure, & Non-Split Rigidity -/

section ClosureTheorems

variable {K : Type u} [Field K]
variable {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀) [HenselianLocalRing (ValRing v)]

/-- **All-Prime Rank-1 Hensel Disk:**
For ANY prime $p$, ANY $\gamma \ne 0$, and ANY $z \in K$ with $v(z)^{p-1} < v(\gamma)^p$,
there exists $X \in K$ with $\gamma X + X^p = z$! -/
theorem rankOne_mem_range_of_hensel_disk (p : ℕ) [Fact p.Prime] [CharP K p]
    {γ z : K} (hγ : γ ≠ 0) (hz : v z ^ (p - 1) < v γ ^ p) :
    ∃ X : K, rankOneEval p γ X = z := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  by_cases hz0 : z = 0
  · exact ⟨0, by rw [hz0, rankOneEval_zero]⟩
  · set c : K := z ^ (p - 1) / γ ^ p
    have hγp_pos : 0 < v γ ^ p := pow_pos (zero_lt_iff.mpr (v.ne_zero_iff.mpr hγ)) p
    have hc : v c < 1 := by
      dsimp only [c]; rw [map_div₀, map_pow, map_pow, div_lt_one₀ hγp_pos]; exact hz
    obtain ⟨W, ⟨hW_eq, hW_lt⟩, _⟩ := exists_unique_monic_pow_sub_pred v p hc
    have hW_val : v W = 1 := by
      simpa using val_eq_of_val_sub_lt v (x := W) (y := 1) (by simpa using hW_lt)
    have hW_ne : W ≠ 0 := fun h0 => by rw [h0, v.map_zero] at hW_val; exact zero_ne_one hW_val
    refine ⟨z / (γ * W), ?_⟩
    dsimp only [rankOneEval]
    have hzp : z ^ p = z * z ^ (p - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hp1, pow_succ, mul_comm]
    have hWp : W ^ p = W * W ^ (p - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hp1, pow_succ, mul_comm]
    have hWc : W ^ p - W ^ (p - 1) = z ^ (p - 1) / γ ^ p := hW_eq
    have hmul : (γ ^ p * W ^ p) * (γ * (z / (γ * W)) + (z / (γ * W)) ^ p - z) =
        z * γ ^ p * (W ^ (p - 1) + z ^ (p - 1) / γ ^ p - W ^ p) := by
      rw [div_pow, mul_pow, hzp, hWp]
      field_simp [hγ, hW_ne]
    have h0 : (γ ^ p * W ^ p) * (γ * (z / (γ * W)) + (z / (γ * W)) ^ p - z) = 0 := by
      rw [hmul, show W ^ (p - 1) + z ^ (p - 1) / γ ^ p - W ^ p = 0 by linear_combination -hWc, mul_zero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left
      (mul_ne_zero (pow_ne_zero p hγ) (pow_ne_zero p hW_ne)))

/-- **All-Prime Principal-Unit Invariance of Rank-1 Images on $\mathcal{O}_K$:**
If $v(\gamma) < 1$ ($\gamma \ne 0$) and $v(U - 1)^p < v(\gamma)^p$ (in fact $v(U - 1) < v(\gamma)$!),
then the unit twist $\gamma \mapsto \gamma U$ does NOT change $\mathrm{range}(\gamma X + X^p) \cap \mathcal{O}_K$! -/
theorem rankOne_unit_twist_eq_on_valRing (p : ℕ) [Fact p.Prime] [CharP K p]
    {γ U : K} (hγ0 : γ ≠ 0) (hU_lt : v (U - 1) < 1)
    (hU_deep : v (U - 1) ^ (p * (p - 1)) < v γ ^ p)
    {z : K} (hz : v z ≤ 1) :
    (∃ X : K, rankOneEval p (γ * U) X = z) ↔ (∃ X : K, rankOneEval p γ X = z) := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  obtain ⟨V, ⟨hV_eq, hV_lt⟩, _⟩ := exists_unique_principalUnit_root_pred v p hU_lt
  have hV_val : v V = 1 := by
    simpa using val_eq_of_val_sub_lt v (x := V) (y := 1) (by simpa using hV_lt)
  have hV_ne : V ≠ 0 := fun h0 => by rw [h0, v.map_zero] at hV_val; exact zero_ne_one hV_val
  have hV_sub : v (V - 1) = v (U - 1) := by
    rw [← val_sub_one_eq_of_pow_pred v p hV_lt, hV_eq]
  have hVp_eq : V ^ p = V * U := by
    conv_lhs => rw [← Nat.sub_add_cancel hp1, pow_succ, mul_comm, hV_eq]
  have hscale : ∀ X : K, rankOneEval p (γ * U) (V * X) = V ^ p * rankOneEval p γ X := by
    intro X; dsimp only [rankOneEval]; rw [mul_pow, hVp_eq]; ring
  have hdiff_disk : ∀ w : K, v w ≤ 1 → v (w * (V ^ p - 1)) ^ (p - 1) < v γ ^ p := by
    intro w hw
    have hVp1 : V ^ p - 1 = (V - 1) ^ p := by
      have h := (frobenius K p).map_sub V 1
      simpa only [frobenius_def, map_one] using h.symm
    rw [hVp1, v.map_mul, map_pow, mul_pow, ← pow_mul, hV_sub]
    calc v w ^ (p - 1) * v (U - 1) ^ (p * (p - 1))
        ≤ 1 * v (U - 1) ^ (p * (p - 1)) := mul_le_mul' (pow_le_one₀ zero_le hw) le_rfl
      _ = v (U - 1) ^ (p * (p - 1)) := one_mul _
      _ < v γ ^ p := hU_deep
  constructor
  · rintro ⟨X, hX⟩
    have hX' : rankOneEval p γ (X / V) = z / V ^ p := by
      have h1 := hscale (X / V)
      rw [mul_div_cancel₀ X hV_ne, hX] at h1
      rw [h1, mul_div_cancel_left₀ _ (pow_ne_zero p hV_ne)]
    have hrem : z - z / V ^ p = (z / V ^ p) * (V ^ p - 1) := by
      field_simp [pow_ne_zero p hV_ne]
    have hrem_val : v (z / V ^ p) ≤ 1 := by
      rw [map_div₀, map_pow, hV_val, one_pow, div_one]; exact hz
    obtain ⟨X₀, hX₀⟩ := rankOne_mem_range_of_hensel_disk v p hγ0 (z := z - z / V ^ p) (by
      rw [hrem]; exact hdiff_disk (z / V ^ p) hrem_val)
    refine ⟨X / V + X₀, ?_⟩
    rw [rankOneEval_add, hX', hX₀]; ring
  · rintro ⟨X, hX⟩
    have hrem : z - V ^ p * z = (-z) * (V ^ p - 1) := by ring
    have hrem_val : v (-z) ≤ 1 := by rw [v.map_neg]; exact hz
    have hγU_ne : γ * U ≠ 0 := mul_ne_zero hγ0
      (fun h0 => by rw [h0, zero_sub, v.map_neg, v.map_one] at hU_lt; exact lt_irrefl 1 hU_lt)
    have hγU_val : v (γ * U) = v γ := by
      have hUv : v U = 1 := by simpa using val_eq_of_val_sub_lt v (x := U) (y := 1) (by simpa using hU_lt)
      rw [v.map_mul, hUv, mul_one]
    obtain ⟨X₀, hX₀⟩ := rankOne_mem_range_of_hensel_disk v p hγU_ne (z := z - V ^ p * z) (by
      rw [hrem, hγU_val]; exact hdiff_disk (-z) hrem_val)
    refine ⟨V * X + X₀, ?_⟩
    rw [rankOneEval_add, hscale, hX, hX₀]; ring

/-- Helper: Small Hensel lift for $\psi_2(Y) = \alpha Y + \Delta Y^p = y$ whenever $y \in \mathcal{O}_K$,
$v(\alpha) = 1$, and $v(\Delta) < 1$! Returns $Y_0 \in \mathcal{O}_K$ with $\psi_2(Y_0) = y$ and
$v(Y_0 - \alpha^{-1} y) \le v(\Delta)$. -/
lemma psi2_small_lift (p : ℕ) [Fact p.Prime] [CharP K p]
    {α Δ y : K} (hα : v α = 1) (hΔ : v Δ < 1) (hy : v y ≤ 1) :
    ∃ Y₀ : K, α * Y₀ + Δ * Y₀ ^ p = y ∧ v Y₀ ≤ 1 ∧ v (Y₀ - y / α) ≤ v Δ := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hα0 : α ≠ 0 := fun h0 => by rw [h0, v.map_zero] at hα; exact zero_ne_one hα
  by_cases hy0 : y = 0
  · subst hy0
    exact ⟨0, by simp [zero_pow (Fact.out : p.Prime).ne_zero], by simp, by simp⟩
  · set c : K := Δ * y ^ (p - 1) / α ^ p
    have hc_le : v c ≤ v Δ := by
      dsimp only [c]
      rw [map_div₀, v.map_mul, map_pow, map_pow, hα, one_pow, div_one]
      calc v Δ * v y ^ (p - 1) ≤ v Δ * 1 := mul_le_mul' le_rfl (pow_le_one₀ zero_le hy)
        _ = v Δ := mul_one _
    have hc : v c < 1 := hc_le.trans_lt hΔ
    obtain ⟨W, ⟨hW_eq, hW_lt⟩, _⟩ := exists_unique_monic_pow_sub_pred v p hc
    have hW_val : v W = 1 := by
      simpa using val_eq_of_val_sub_lt v (x := W) (y := 1) (by simpa using hW_lt)
    have hW_ne : W ≠ 0 := fun h0 => by rw [h0, v.map_zero] at hW_val; exact zero_ne_one hW_val
    set Y₀ : K := y / (α * W)
    have hY₀_eq : α * Y₀ + Δ * Y₀ ^ p = y := by
      dsimp only [Y₀]
      have hyp : y ^ p = y * y ^ (p - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hp1, pow_succ, mul_comm]
      have hWp : W ^ p = W * W ^ (p - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hp1, pow_succ, mul_comm]
      have hmul : (α ^ p * W ^ p) * (α * (y / (α * W)) + Δ * (y / (α * W)) ^ p - y) =
          y * α ^ p * (W ^ (p - 1) + c - W ^ p) := by
        dsimp only [c]; rw [div_pow, mul_pow, hyp, hWp]
        field_simp [hα0, hW_ne]
      have h0 : (α ^ p * W ^ p) * (α * (y / (α * W)) + Δ * (y / (α * W)) ^ p - y) = 0 := by
        rw [hmul, show W ^ (p - 1) + c - W ^ p = 0 by linear_combination -hW_eq, mul_zero]
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left
        (mul_ne_zero (pow_ne_zero p hα0) (pow_ne_zero p hW_ne)))
    have hY₀_le : v Y₀ ≤ 1 := by
      dsimp only [Y₀]; rw [map_div₀, v.map_mul, hα, hW_val, mul_one, div_one]; exact hy
    have hY₀_diff : v (Y₀ - y / α) ≤ v Δ := by
      have hd : Y₀ - y / α = -(Δ * Y₀ ^ p) / α := by
        field_simp [hα0]; linear_combination hY₀_eq
      rw [hd, map_div₀, v.map_neg, v.map_mul, map_pow, hα, div_one]
      calc v Δ * v Y₀ ^ p ≤ v Δ * 1 := mul_le_mul' le_rfl (pow_le_one₀ zero_le hY₀_le)
        _ = v Δ := mul_one _
    exact ⟨Y₀, hY₀_eq, hY₀_le, hY₀_diff⟩

/-- **W4-C1 Closure Theorem 1 (All-Prime Non-Split $\psi_2$ Complete $\Delta$-Erasure on $\mathcal{O}_K$):**
For ANY prime $p$ over ANY Henselian valued field $(K, v)$ of char $p$, let $v(g) = 1$,
$\theta \in \mathfrak{m} \setminus \{0\}$, and $\Delta \in \mathfrak{m} \setminus \{0\}$ satisfy
the deep Tate–Drinfeld threshold $v(\Delta)^{p-1} < v(\theta)^p$ (i.e. $w(\Delta) > \frac{p}{p-1} w(\theta)$).
If $-g / \Delta \notin (K^\times)^{p-1}$ (so $\ker(\psi_2) = 0$), then for **EVERY** $y \in \mathcal{O}_K$,
$$y \in \phi_T(K) \iff g^{-1} y \in \mathrm{range}\bigl((\theta/g) X + X^p\bigr)!!$$
The entire $\mathcal{O}_K$-slice $\phi_T(K) \cap \mathcal{O}_K$ is **100% INDEPENDENT OF $\Delta$**! -/
theorem drinfeld_OK_slice_nonsplit_psi2_erasure (p : ℕ) [Fact p.Prime] [CharP K p]
    {θ g Δ : K} (hθ0 : θ ≠ 0) (hθ : v θ < 1) (hg : v g = 1) (hΔ0 : Δ ≠ 0)
    (hdeep : v Δ ^ (p - 1) < v θ ^ p)
    (hnonsplit : ¬ ∃ c : K, c ≠ 0 ∧ c ^ (p - 1) = -(g / Δ))
    {y : K} (hy : v y ≤ 1) :
    (∃ X : K, drinfeldEval p θ g Δ X = y) ↔ (∃ X : K, rankOneEval p (θ / g) X = y / g) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hg0 : g ≠ 0 := fun h0 => by rw [h0, v.map_zero] at hg; exact zero_ne_one hg
  have hΔ : v Δ < 1 := by
    have hθp : v θ ^ p < 1 := pow_lt_one₀ zero_le hθ (by omega)
    have hΔp1 : v Δ ^ (p - 1) < 1 := hdeep.trans hθp
    by_contra hge; push Not at hge
    exact not_lt_of_ge (one_le_pow₀ hge) hΔp1
  have hsplit : v (Δ * θ ^ p) < v (g ^ (p + 1)) := by
    rw [v.map_mul, map_pow, map_pow, hg, one_pow]
    calc v Δ * v θ ^ p ≤ v Δ * 1 := mul_le_mul' le_rfl (pow_le_one₀ zero_le hθ.le)
      _ = v Δ := mul_one _
      _ < 1 := hΔ
  obtain ⟨U, hU_lt, hU_val, hU_ne, _, hU_sub, _, _, hfac⟩ := drinfeld_ore_factorization v p hg0 hsplit
  set γ : K := (θ / g) * U
  set α : K := g / U
  have hα_val : v α = 1 := by dsimp only [α]; rw [map_div₀, hg, hU_val, div_one]
  have hγ0 : γ ≠ 0 := mul_ne_zero (div_ne_zero hθ0 hg0) hU_ne
  have hγ_val : v γ = v θ := by dsimp only [γ]; rw [v.map_mul, map_div₀, hg, div_one, hU_val, mul_one]
  -- Step 1: ψ₂ is injective because -(α / Δ) = -(g / Δ) * U⁻¹ is NOT a (p-1)-th power!
  have hψ₂_inj : ∀ Y₁ Y₂ : K, α * Y₁ + Δ * Y₁ ^ p = α * Y₂ + Δ * Y₂ ^ p → Y₁ = Y₂ := by
    intro Y₁ Y₂ heq
    by_contra hne
    set Z : K := Y₁ - Y₂
    have hZ0 : Z ≠ 0 := sub_ne_zero.mpr hne
    have hZ_eq : α * Z + Δ * Z ^ p = 0 := by
      have hZp : Z ^ p = Y₁ ^ p - Y₂ ^ p := by
        simpa only [frobenius_def] using (frobenius K p).map_sub Y₁ Y₂
      dsimp only [Z]; rw [hZp]; linear_combination heq
    have hαΔ_pow : Z ^ (p - 1) = -(α / Δ) := by
      have hZp : Z ^ p = Z * Z ^ (p - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ p), pow_succ, mul_comm]
      rw [hZp] at hZ_eq
      have hlin := (mul_eq_zero.mp (by linear_combination hZ_eq : Z * (α + Δ * Z ^ (p - 1)) = 0)).resolve_left hZ0
      field_simp [hΔ0]; linear_combination hlin
    obtain ⟨V, ⟨hV_eq, hV_lt⟩, _⟩ := exists_unique_principalUnit_root_pred v p hU_lt
    have hV_val : v V = 1 := by simpa using val_eq_of_val_sub_lt v (x := V) (y := 1) (by simpa using hV_lt)
    have hV_ne : V ≠ 0 := fun h0 => by rw [h0, v.map_zero] at hV_val; exact zero_ne_one hV_val
    apply hnonsplit
    refine ⟨Z * V, mul_ne_zero hZ0 hV_ne, ?_⟩
    rw [mul_pow, hαΔ_pow, hV_eq]
    dsimp only [α]; field_simp [hΔ0, hU_ne]
  -- Step 2: Small Hensel lift Y₀ of y under ψ₂ with v (Y₀ - y/g) ≤ v Δ!
  obtain ⟨Y₀, hY₀_eq, hY₀_le, hY₀_diff⟩ := psi2_small_lift v p hα_val hΔ hy
  have hY₀_yg : v (Y₀ - y / g) ≤ v Δ := by
    have hsplit_d : Y₀ - y / g = (Y₀ - y / α) + (y / α - y / g) := by ring
    rw [hsplit_d]
    refine (v.map_add _ _).trans (max_le hY₀_diff ?_)
    have hya : y / α - y / g = (y / g) * (U - 1) := by dsimp only [α]; field_simp [hg0, hU_ne]
    rw [hya, v.map_mul, map_div₀, hg, div_one, hU_sub, map_div₀, v.map_mul, map_pow, map_pow, hg, one_pow, div_one]
    calc v y * (v Δ * v θ ^ p) ≤ 1 * (v Δ * 1) :=
          mul_le_mul' hy (mul_le_mul' le_rfl (pow_le_one₀ zero_le hθ.le))
      _ = v Δ := by rw [mul_one, one_mul]
  -- Step 3: Y₀ - y/g lies inside the Hensel disk of ψ₁, and ψ₁(K) cap O_K = ψ₁^(0)(K) cap O_K!
  have hrem_disk : v (Y₀ - y / g) ^ (p - 1) < v γ ^ p := by
    rw [hγ_val]
    exact (pow_le_pow_left' hY₀_yg (p - 1)).trans_lt hdeep
  have hU_deep : v (U - 1) ^ (p * (p - 1)) < v (θ / g) ^ p := by
    rw [hU_sub, map_div₀, v.map_mul, map_pow, map_pow, hg, one_pow, div_one, map_div₀, hg, div_one]
    have hbase : v Δ * v θ ^ p ≤ v Δ := by
      calc v Δ * v θ ^ p ≤ v Δ * 1 := mul_le_mul' le_rfl (pow_le_one₀ zero_le hθ.le)
        _ = v Δ := mul_one _
    have hpow_le : (v Δ * v θ ^ p) ^ (p * (p - 1)) ≤ v Δ ^ (p - 1) := by
      rw [pow_mul]
      calc ((v Δ * v θ ^ p) ^ p) ^ (p - 1) ≤ (v Δ ^ p) ^ (p - 1) :=
            pow_le_pow_left' (pow_le_pow_left' hbase p) (p - 1)
        _ ≤ v Δ ^ (p - 1) :=
            pow_le_pow_left' (by
              calc v Δ ^ p = v Δ * v Δ ^ (p - 1) := by
                    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ p), pow_succ, mul_comm]
                _ ≤ v Δ * 1 := mul_le_mul' le_rfl (pow_le_one₀ zero_le hΔ.le)
                _ = v Δ := mul_one _) (p - 1)
    exact hpow_le.trans_lt hdeep
  have hψ₁_equiv : (∃ X : K, rankOneEval p γ X = Y₀) ↔ (∃ X : K, rankOneEval p γ X = y / g) := by
    constructor
    · rintro ⟨X, hX⟩
      have hneg : v (y / g - Y₀) ^ (p - 1) < v γ ^ p := by
        rw [← neg_sub Y₀ (y / g), v.map_neg]; exact hrem_disk
      obtain ⟨X₀, hX₀⟩ := rankOne_mem_range_of_hensel_disk v p hγ0 hneg
      exact ⟨X + X₀, by rw [rankOneEval_add, hX, hX₀]; ring⟩
    · rintro ⟨X, hX⟩
      obtain ⟨X₀, hX₀⟩ := rankOne_mem_range_of_hensel_disk v p hγ0 hrem_disk
      exact ⟨X + X₀, by rw [rankOneEval_add, hX, hX₀]; ring⟩
  have hyg_le : v (y / g) ≤ 1 := by rw [map_div₀, hg, div_one]; exact hy
  calc (∃ X : K, drinfeldEval p θ g Δ X = y)
      ↔ (∃ X : K, rankOneEval p γ X = Y₀) := by
        constructor
        · rintro ⟨X, hX⟩
          rw [hfac] at hX
          exact ⟨X, hψ₂_inj _ Y₀ (hX.trans hY₀_eq.symm)⟩
        · rintro ⟨X, hX⟩
          exact ⟨X, by rw [hfac, hX]; exact hY₀_eq⟩
    _ ↔ (∃ X : K, rankOneEval p γ X = y / g) := hψ₁_equiv
    _ ↔ (∃ X : K, rankOneEval p (θ / g) X = y / g) :=
        rankOne_unit_twist_eq_on_valRing v p (div_ne_zero hθ0 hg0) hU_lt hU_deep hyg_le

/-- **Immediate Divisibility Corollary (Odd Prime $p$, Non-Split $\psi_2$):**
For ANY odd prime $p$ and ANY uniformizer $t$ ($v(t) < 1$), if $v(\Delta_1), v(\Delta_2)$ both lie
in the deep Tate–Drinfeld zone $v(\Delta_i)^{p-1} < v(\theta)^p$ and neither $-1/\Delta_1$ nor
$-1/\Delta_2$ is a $(p-1)$-th power (e.g., for $p = 3$ with $\Delta_1 = t^{q r}$ [$q \mid m_1$] vs.
$\Delta_2 = t^{q r + 1}$ [$q \nmid m_2$] — since $-1$ is a non-square in $\mathbb{F}_3((t))$!),
then $\phi_{\theta, 1, \Delta_1}(K) \cap \mathcal{O}_K = \phi_{\theta, 1, \Delta_2}(K) \cap \mathcal{O}_K$
**POINTWISE**! -/
theorem drinfeld_nonsplit_divisible_vs_nondivisible_indistinguishable (p : ℕ) [Fact p.Prime]
    [CharP K p] {θ Δ₁ Δ₂ : K} (hθ0 : θ ≠ 0) (hθ : v θ < 1) (hΔ₁0 : Δ₁ ≠ 0) (hΔ₂0 : Δ₂ ≠ 0)
    (hdeep₁ : v Δ₁ ^ (p - 1) < v θ ^ p) (hdeep₂ : v Δ₂ ^ (p - 1) < v θ ^ p)
    (hns₁ : ¬ ∃ c : K, c ≠ 0 ∧ c ^ (p - 1) = -(1 / Δ₁))
    (hns₂ : ¬ ∃ c : K, c ≠ 0 ∧ c ^ (p - 1) = -(1 / Δ₂))
    {y : K} (hy : v y ≤ 1) :
    (∃ X : K, drinfeldEval p θ 1 Δ₁ X = y) ↔ (∃ X : K, drinfeldEval p θ 1 Δ₂ X = y) := by
  rw [drinfeld_OK_slice_nonsplit_psi2_erasure v p hθ0 hθ v.map_one hΔ₁0 hdeep₁ hns₁ hy,
      drinfeld_OK_slice_nonsplit_psi2_erasure v p hθ0 hθ v.map_one hΔ₂0 hdeep₂ hns₂ hy]

/-- **W4-C1 Closure Theorem 2 (Exact Characteristic-2 $\mathcal{O}_K$-Slice Formula):**
Over ANY Henselian valued field $(K, v)$ of characteristic $2$, whenever $v(g) = 1$,
$\theta \in \mathfrak{m} \setminus \{0\}$, and $v(\Delta) < v(\theta)^2$ (i.e., $w(\Delta) > 2 w(\theta)$),
for **EVERY** $y \in \mathcal{O}_K$:
$$y \in \phi_T(K) \iff \frac{g y}{\theta^2} \in \wp_2(K) \;\lor\; \frac{g y}{\theta^2} + \frac{g^3}{\Delta \theta^2} + 1 \in \wp_2(K)!!$$
NOT an approximation — 100% pointwise exact on ALL of $\mathcal{O}_K$! -/
theorem drinfeld_OK_slice_charTwo_exact [CharP K 2]
    {θ g Δ : K} (hθ0 : θ ≠ 0) (hθ : v θ < 1) (hg : v g = 1) (hΔ0 : Δ ≠ 0)
    (hdeep : v Δ < v θ ^ 2) {y : K} (hy : v y ≤ 1) :
    (∃ X : K, drinfeldEval 2 θ g Δ X = y) ↔
      (∃ z : K, wp 2 z = g * y / θ ^ 2) ∨
      (∃ z : K, wp 2 z = g * y / θ ^ 2 + g ^ 3 / (Δ * θ ^ 2) + 1) := by
  have h20 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hg0 : g ≠ 0 := fun h0 => by rw [h0, v.map_zero] at hg; exact zero_ne_one hg
  have hΔ : v Δ < 1 := hdeep.trans (pow_lt_one₀ zero_le hθ (by decide))
  have hsplit : v (Δ * θ ^ 2) < v (g ^ 3) := by
    rw [v.map_mul, map_pow, map_pow, hg, one_pow]
    calc v Δ * v θ ^ 2 ≤ v Δ * 1 := mul_le_mul' le_rfl (pow_le_one₀ zero_le hθ.le)
      _ = v Δ := mul_one _
      _ < 1 := hΔ
  obtain ⟨U, hU_lt, hU_val, hU_ne, hU_eq, hU_sub, _, _, hfac⟩ :=
    drinfeld_ore_factorization v 2 hg0 (by simpa using hsplit)
  set γ : K := (θ / g) * U
  set α : K := g / U
  set lam : K := Δ * θ ^ 2 / g ^ 3
  set M : K := α / (Δ * γ ^ 2)
  have hα_val : v α = 1 := by dsimp only [α]; rw [map_div₀, hg, hU_val, div_one]
  have hγ0 : γ ≠ 0 := mul_ne_zero (div_ne_zero hθ0 hg0) hU_ne
  have hγ_val : v γ = v θ := by dsimp only [γ]; rw [v.map_mul, map_div₀, hg, div_one, hU_val, mul_one]
  have hα0 : α ≠ 0 := div_ne_zero hg0 hU_ne
  -- Step 1: Small Hensel lift Y₀ of y under ψ₂; all ψ₂-preimages of y are {Y₀, Y₀ + α/Δ}!
  obtain ⟨Y₀, hY₀_eq, _, hY₀_diff⟩ := psi2_small_lift v 2 hα_val hΔ hy
  have hψ₂_sols : ∀ Y : K, α * Y + Δ * Y ^ 2 = y ↔ Y = Y₀ ∨ Y = Y₀ + α / Δ := by
    intro Y
    constructor
    · intro hY
      have hdiff : (Y - Y₀) * (α + Δ * (Y - Y₀)) = 0 := by
        have hsq : (Y - Y₀) ^ 2 = Y ^ 2 - Y₀ ^ 2 := by
          simpa only [frobenius_def] using (frobenius K 2).map_sub Y Y₀
        calc (Y - Y₀) * (α + Δ * (Y - Y₀))
            = α * (Y - Y₀) + Δ * (Y - Y₀) ^ 2 := by ring
          _ = α * (Y - Y₀) + Δ * (Y ^ 2 - Y₀ ^ 2) := by rw [hsq]
          _ = 0 := by linear_combination hY - hY₀_eq
      rcases mul_eq_zero.mp hdiff with h0 | h1
      · exact Or.inl (sub_eq_zero.mp h0)
      · right; field_simp [hΔ0]; linear_combination h1 - α * h20
    · rintro (rfl | rfl)
      · exact hY₀_eq
      · rw [add_pow_char, div_pow]
        field_simp [hΔ0]
        linear_combination Δ * hY₀_eq + (α ^ 2) * h20
  -- Step 2: Y ∈ range(ψ₁) iff Y / γ^2 ∈ wp_2(K)!
  have hψ₁_iff : ∀ Y : K, (∃ X : K, rankOneEval 2 γ X = Y) ↔ (∃ z : K, wp 2 z = Y / γ ^ 2) := by
    intro Y
    constructor
    · rintro ⟨X, hX⟩
      refine ⟨X / γ, ?_⟩
      dsimp only [wp]; dsimp only [rankOneEval] at hX
      field_simp [hγ0]; linear_combination hX - (γ * X) * h20
    · rintro ⟨z, hz⟩
      refine ⟨γ * z, ?_⟩
      dsimp only [rankOneEval]; dsimp only [wp] at hz
      have hm := congrArg (γ ^ 2 * ·) hz
      rw [mul_div_cancel₀ Y (pow_ne_zero 2 hγ0)] at hm
      linear_combination hm + (γ ^ 2 * z) * h20
  -- Step 3: Compare Y₀ / γ^2 with g * y / θ^2 (difference in m ⊂ wp_2(K)!) and M with g^3/(Δ*θ^2)+1!
  have hY₀_yg : v (Y₀ - y / g) ≤ v Δ := by
    have hsplit_d : Y₀ - y / g = (Y₀ - y / α) + (y / α - y / g) := by ring
    rw [hsplit_d]
    refine (v.map_add _ _).trans (max_le hY₀_diff ?_)
    have hya : y / α - y / g = (y / g) * (U - 1) := by dsimp only [α]; field_simp [hg0, hU_ne]
    rw [hya, v.map_mul, map_div₀, hg, div_one, hU_sub, map_div₀, v.map_mul, map_pow, map_pow, hg, one_pow, div_one]
    calc v y * (v Δ * v θ ^ 2) ≤ 1 * (v Δ * 1) :=
          mul_le_mul' hy (mul_le_mul' le_rfl (pow_le_one₀ zero_le hθ.le))
      _ = v Δ := by rw [mul_one, one_mul]
  have hY₀_wp_diff : v (Y₀ / γ ^ 2 - g * y / θ ^ 2) < 1 := by
    have hsplit2 : Y₀ / γ ^ 2 - g * y / θ ^ 2 =
        (Y₀ - y / g) / γ ^ 2 + (g * y / θ ^ 2) * (U⁻¹ ^ 2 - 1) := by
      dsimp only [γ]; field_simp [hθ0, hg0, hU_ne]; ring
    rw [hsplit2]
    refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_div₀, map_pow, hγ_val, div_lt_one₀ (pow_pos (zero_lt_iff.mpr (v.ne_zero_iff.mpr hθ0)) 2)]
      exact hY₀_yg.trans_lt hdeep
    · have hUinv2 : U⁻¹ ^ 2 - 1 = (U - 1) ^ 2 / U ^ 2 := by
        field_simp [hU_ne]; linear_combination (U - U ^ 2) * h20
      rw [hUinv2, v.map_mul, map_div₀, v.map_mul, hg, one_mul, map_pow, map_div₀, map_pow, map_pow,
        hU_val, one_pow, div_one, hU_sub, map_div₀, v.map_mul, map_pow, map_pow, hg, one_pow, div_one]
      have hθ2_pos : 0 < v θ ^ 2 := pow_pos (zero_lt_iff.mpr (v.ne_zero_iff.mpr hθ0)) 2
      have hnum : (v Δ * v θ ^ 2) ^ 2 < v θ ^ 2 := by
        rw [mul_pow]
        have hΔ2 : v Δ ^ 2 < 1 := pow_lt_one₀ zero_le hΔ (by decide)
        calc v Δ ^ 2 * (v θ ^ 2) ^ 2 < 1 * (v θ ^ 2) ^ 2 :=
              mul_lt_mul_of_pos_right hΔ2 (pow_pos hθ2_pos 2)
          _ = v θ ^ 2 * v θ ^ 2 := by rw [one_mul, sq]
          _ < 1 * v θ ^ 2 := mul_lt_mul_of_pos_right (pow_lt_one₀ zero_le hθ (by decide)) hθ2_pos
          _ = v θ ^ 2 := one_mul _
      calc v y / v θ ^ 2 * (v Δ * v θ ^ 2) ^ 2
          = v y * ((v Δ * v θ ^ 2) ^ 2 / v θ ^ 2) := by rw [div_mul_eq_mul_div, mul_div_assoc]
        _ ≤ 1 * ((v Δ * v θ ^ 2) ^ 2 / v θ ^ 2) := mul_le_mul' hy le_rfl
        _ = (v Δ * v θ ^ 2) ^ 2 / v θ ^ 2 := one_mul _
        _ < 1 := (div_lt_one₀ hθ2_pos).mpr hnum
  obtain ⟨z₁, ⟨hz₁_eq, _⟩, _⟩ := exists_unique_wp_root v 2 hY₀_wp_diff
  have hM_diff : M - (g ^ 3 / (Δ * θ ^ 2) + 1) = lam * U ^ 4 :=
    drinfeld_connecting_multiplier_charTwo hθ0 hg0 hΔ0 hU_ne hU_eq
  have hM_lt : v (M - (g ^ 3 / (Δ * θ ^ 2) + 1)) < 1 := by
    rw [hM_diff, v.map_mul, map_pow, hU_val, one_pow, mul_one]
    dsimp only [lam]
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr (v.ne_zero_iff.mpr (pow_ne_zero 3 hg0)))]
    exact hsplit
  obtain ⟨z₂, ⟨hz₂_eq, _⟩, _⟩ := exists_unique_wp_root v 2 hM_lt
  have hstep1 : (∃ X : K, drinfeldEval 2 θ g Δ X = y) ↔
      (∃ X : K, rankOneEval 2 γ X = Y₀) ∨ (∃ X : K, rankOneEval 2 γ X = Y₀ + α / Δ) := by
    constructor
    · rintro ⟨X, hX⟩
      rw [hfac] at hX
      rcases (hψ₂_sols (rankOneEval 2 γ X)).mp hX with h0 | h1
      · exact Or.inl ⟨X, h0⟩
      · exact Or.inr ⟨X, h1⟩
    · rintro (⟨X, hX⟩ | ⟨X, hX⟩)
      · exact ⟨X, by rw [hfac, hX]; exact hY₀_eq⟩
      · exact ⟨X, by rw [hfac, hX]; exact (hψ₂_sols _).mpr (Or.inr rfl)⟩
  rw [hstep1, hψ₁_iff Y₀, hψ₁_iff (Y₀ + α / Δ)]
  refine or_congr ?_ ?_
  · constructor
    · rintro ⟨z, hz⟩; exact ⟨z - z₁, by rw [wp_sub, hz, hz₁_eq]; ring⟩
    · rintro ⟨z, hz⟩; exact ⟨z + z₁, by rw [wp_add, hz, hz₁_eq]; ring⟩
  · have haddM : (Y₀ + α / Δ) / γ ^ 2 = Y₀ / γ ^ 2 + M := by
      dsimp only [M]; field_simp [hΔ0, hγ0]
    rw [haddM]
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z - (z₁ + z₂), by rw [wp_sub, wp_add, hz, hz₁_eq, hz₂_eq]; ring⟩
    · rintro ⟨z, hz⟩
      exact ⟨z + (z₁ + z₂), by rw [wp_add, wp_add, hz, hz₁_eq, hz₂_eq]; ring⟩

/-- **Char-2 Referee §5A AS-Spoof Indistinguishability (Simultaneous $\mathcal{O}_K$-Slice + Torsion!):**
If $\Delta_1, \Delta_2$ both lie in the deep zone $v(\Delta_i) < v(\theta)^2$ and have AS-equivalent
$\lambda_i^{-1}$ ($\frac{g^3}{\Delta_1 \theta^2} - \frac{g^3}{\Delta_2 \theta^2} \in \wp_2(K)$ —
which allows changing $v(\Delta)$ arbitrarily across divisible/non-divisible and $2$-power/non-$2$-power
valuations!), then $\phi_1$ and $\phi_2$ have:
1. **IDENTICAL $\mathcal{O}_K$-images** ($\phi_1(K) \cap \mathcal{O}_K = \phi_2(K) \cap \mathcal{O}_K$), AND
2. **IDENTICAL full $K$-rational $T$-torsion status**! -/
theorem drinfeld_OK_as_spoof_indistinguishable [CharP K 2]
    {θ g Δ₁ Δ₂ : K} (hθ0 : θ ≠ 0) (hθ : v θ < 1) (hg : v g = 1) (hΔ₁0 : Δ₁ ≠ 0) (hΔ₂0 : Δ₂ ≠ 0)
    (hdeep₁ : v Δ₁ < v θ ^ 2) (hdeep₂ : v Δ₂ < v θ ^ 2)
    (has : ∃ w : K, wp 2 w = g ^ 3 / (Δ₁ * θ ^ 2) - g ^ 3 / (Δ₂ * θ ^ 2)) :
    (∀ y : K, v y ≤ 1 →
      ((∃ X : K, drinfeldEval 2 θ g Δ₁ X = y) ↔ (∃ X : K, drinfeldEval 2 θ g Δ₂ X = y))) ∧
    ((∃ z : K, wp 2 z = g ^ 3 / (Δ₁ * θ ^ 2) + 1) ↔
      (∃ z : K, wp 2 z = g ^ 3 / (Δ₂ * θ ^ 2) + 1)) := by
  obtain ⟨w, hw⟩ := has
  constructor
  · intro y hy
    rw [drinfeld_OK_slice_charTwo_exact v hθ0 hθ hg hΔ₁0 hdeep₁ hy,
        drinfeld_OK_slice_charTwo_exact v hθ0 hθ hg hΔ₂0 hdeep₂ hy]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨z, hz⟩; exact ⟨z - w, by rw [wp_sub, hz, hw]; ring⟩
    · rintro ⟨z, hz⟩; exact ⟨z + w, by rw [wp_add, hz, hw]; ring⟩
  · constructor
    · rintro ⟨z, hz⟩; exact ⟨z - w, by rw [wp_sub, hz, hw]; ring⟩
    · rintro ⟨z, hz⟩; exact ⟨z + w, by rw [wp_add, hz, hw]; ring⟩

/-- **Char-2 Complete Carlitz $\Delta$-Erasure on $\mathcal{O}_K$:**
Whenever $\frac{g^3}{\Delta \theta^2} + 1 \notin \theta^{-2} \mathcal{O}_K + \wp_2(K)$
(for monomials $\theta = t^a, \Delta = t^n$ with $g = 1$: whenever $\mathrm{odd}(n + 2a) > 2a$!),
$\phi_T(K) \cap \mathcal{O}_K = \frac{\theta^2}{g} \wp_2(K) \cap \mathcal{O}_K$ — 100% blind to $\Delta$! -/
theorem drinfeld_OK_carlitz_erasure_charTwo [CharP K 2]
    {θ g Δ : K} (hθ0 : θ ≠ 0) (hθ : v θ < 1) (hg : v g = 1) (hΔ0 : Δ ≠ 0)
    (hdeep : v Δ < v θ ^ 2)
    (hnohit : ∀ u : K, v u ≤ 1 → ¬ ∃ z : K, wp 2 z = g * u / θ ^ 2 + g ^ 3 / (Δ * θ ^ 2) + 1)
    {y : K} (hy : v y ≤ 1) :
    (∃ X : K, drinfeldEval 2 θ g Δ X = y) ↔ (∃ z : K, wp 2 z = g * y / θ ^ 2) := by
  rw [drinfeld_OK_slice_charTwo_exact v hθ0 hθ hg hΔ0 hdeep hy]
  exact ⟨fun h => h.resolve_right (hnohit y hy), Or.inl⟩

/-- **W4-C1 Closure Theorem 3 (Non-Split / Supersingular Single-Slope Valuation Rigidity — All Primes $p$):**
In the non-split regime $v(g)^{p+1} < v(\Delta) v(\theta)^p$ (including $g = 0$!), whenever
$v(\theta) / v(\Delta)$ is NOT a $(p^2 - 1)$-th power in $\Gamma_0$ (i.e.
$\forall \gamma \in \Gamma_0,\; v(\theta) \ne v(\Delta) \cdot \gamma^{p^2 - 1}$):
1. **Zero $T$-torsion:** $\phi_T(X) = 0 \implies X = 0$;
2. **Exact valuation monotonicity:** $v(\phi_T(X)) = \max(v(\theta) v(X),\; v(\Delta) v(X)^{p^2})$ for ALL $X \in K$;
3. **Exact open Hensel disk:** every $y \in K$ with $v(y)^{p^2 - 1} v(\Delta) < v(\theta)^{p^2}$ lies in $\phi_T(K)$;
4. **Pure Presburger mod-$p^2$ valuation congruence outside the disk:** every $y = \phi_T(X)$ with
   $v(\theta)^{p^2} \le v(y)^{p^2 - 1} v(\Delta)$ satisfies $v(y) = v(\Delta) v(X)^{p^2}$! -/
theorem drinfeld_nonsplit_single_slope_rigidity (p : ℕ) [Fact p.Prime] [CharP K p]
    {θ g Δ : K} (hθ0 : θ ≠ 0) (hΔ0 : Δ ≠ 0)
    (hnonsplit : v g ^ (p + 1) < v Δ * v θ ^ p)
    (hslope : ∀ γ : Γ₀, v θ ≠ v Δ * γ ^ (p ^ 2 - 1)) :
    (∀ X : K, drinfeldEval p θ g Δ X = 0 → X = 0) ∧
    (∀ X : K, v (drinfeldEval p θ g Δ X) = max (v θ * v X) (v Δ * v X ^ (p ^ 2))) ∧
    (∀ y : K, v y ^ (p ^ 2 - 1) * v Δ < v θ ^ (p ^ 2) → ∃ X : K, drinfeldEval p θ g Δ X = y) ∧
    (∀ X : K, v θ ^ (p ^ 2) ≤ v (drinfeldEval p θ g Δ X) ^ (p ^ 2 - 1) * v Δ →
      v (drinfeldEval p θ g Δ X) = v Δ * v X ^ (p ^ 2)) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp2_ge4 : 4 ≤ p ^ 2 := by
    have : 2 * 2 ≤ p * p := Nat.mul_le_mul hp2 hp2
    simpa [sq] using this
  have hθ_pos : 0 < v θ := zero_lt_iff.mpr (v.ne_zero_iff.mpr hθ0)
  have hΔ_pos : 0 < v Δ := zero_lt_iff.mpr (v.ne_zero_iff.mpr hΔ0)
  -- Core valuation identity for all X ∈ K
  have hval_eq : ∀ X : K, v (drinfeldEval p θ g Δ X) = max (v θ * v X) (v Δ * v X ^ (p ^ 2)) := by
    intro X
    by_cases hX0 : X = 0
    · subst hX0; rw [drinfeldEval_zero]; simp [zero_pow (pow_ne_zero 2 (Fact.out : p.Prime).ne_zero)]
    · have hX_pos : 0 < v X := zero_lt_iff.mpr (v.ne_zero_iff.mpr hX0)
      have hdistinct : v (θ * X) ≠ v (Δ * X ^ (p ^ 2)) := by
        intro heq
        rw [v.map_mul, v.map_mul, map_pow] at heq
        have hpow_split : v X ^ (p ^ 2) = v X * v X ^ (p ^ 2 - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ p ^ 2), pow_succ, mul_comm]
        rw [hpow_split, ← mul_assoc, mul_comm (v Δ) (v X), mul_assoc] at heq
        exact hslope (v X) (mul_right_cancel₀ hX_pos.ne' (by rw [heq, mul_comm]))
      have hmax_val : v (θ * X + Δ * X ^ (p ^ 2)) = max (v θ * v X) (v Δ * v X ^ (p ^ 2)) := by
        rw [v.map_add_of_distinct_val hdistinct, v.map_mul, v.map_mul, map_pow]
      have hg_lt : v (g * X ^ p) < max (v θ * v X) (v Δ * v X ^ (p ^ 2)) := by
        rw [v.map_mul, map_pow]
        set M := max (v θ * v X) (v Δ * v X ^ (p ^ 2))
        have hpow_lt : (v g * v X ^ p) ^ (p + 1) < M ^ (p + 1) := by
          rw [mul_pow, ← pow_mul]
          have hexp : p * (p + 1) = p + p ^ 2 := by rw [mul_add, mul_one, ← sq]; ring
          rw [hexp, pow_add (v X)]
          have hstep1 : v g ^ (p + 1) * (v X ^ p * v X ^ (p ^ 2)) <
              (v Δ * v θ ^ p) * (v X ^ p * v X ^ (p ^ 2)) :=
            mul_lt_mul_of_pos_right hnonsplit (mul_pos (pow_pos hX_pos p) (pow_pos hX_pos (p ^ 2)))
          have hstep2 : (v Δ * v θ ^ p) * (v X ^ p * v X ^ (p ^ 2)) =
              (v θ * v X) ^ p * (v Δ * v X ^ (p ^ 2)) := by rw [mul_pow]; ac_rfl
          have hstep3 : (v θ * v X) ^ p * (v Δ * v X ^ (p ^ 2)) ≤ M ^ p * M :=
            mul_le_mul' (pow_le_pow_left' (le_max_left _ _) p) (le_max_right _ _)
          have hstep4 : M ^ p * M = M ^ (p + 1) := (pow_succ M p).symm
          calc v g ^ (p + 1) * (v X ^ p * v X ^ (p ^ 2))
              < (v Δ * v θ ^ p) * (v X ^ p * v X ^ (p ^ 2)) := hstep1
            _ = (v θ * v X) ^ p * (v Δ * v X ^ (p ^ 2)) := hstep2
            _ ≤ M ^ p * M := hstep3
            _ = M ^ (p + 1) := hstep4
        by_contra hge; push Not at hge
        exact not_lt_of_ge (pow_le_pow_left' hge (p + 1)) hpow_lt
      have hrearr : drinfeldEval p θ g Δ X = (θ * X + Δ * X ^ (p ^ 2)) + g * X ^ p := by
        dsimp only [drinfeldEval]; ring
      rw [hrearr, v.map_add_of_distinct_val (by rw [hmax_val]; exact hg_lt.ne'),
        hmax_val, max_eq_left hg_lt.le]
  -- Part 1: Zero torsion
  have hker : ∀ X : K, drinfeldEval p θ g Δ X = 0 → X = 0 := by
    intro X hX
    have hv0 := hval_eq X
    rw [hX, v.map_zero] at hv0
    by_contra hX0
    have hpos : 0 < max (v θ * v X) (v Δ * v X ^ (p ^ 2)) :=
      lt_of_lt_of_le (mul_pos hθ_pos (zero_lt_iff.mpr (v.ne_zero_iff.mpr hX0))) (le_max_left _ _)
    exact hpos.ne hv0
  -- Part 3: Open Hensel disk via monic polynomial W^(p^2) - W^(p^2-1) - c₁*W^(p^2-p) - c₂ = 0
  have hdisk : ∀ y : K, v y ^ (p ^ 2 - 1) * v Δ < v θ ^ (p ^ 2) →
      ∃ X : K, drinfeldEval p θ g Δ X = y := by
    intro y hy
    by_cases hy0 : y = 0
    · exact ⟨0, by rw [hy0, drinfeldEval_zero]⟩
    · set c₁ : K := g * y ^ (p - 1) / θ ^ p
      set c₂ : K := Δ * y ^ (p ^ 2 - 1) / θ ^ (p ^ 2)
      have hc₂ : v c₂ < 1 := by
        dsimp only [c₂]
        rw [map_div₀, v.map_mul, map_pow, map_pow, div_lt_one₀ (pow_pos hθ_pos (p ^ 2)), mul_comm]
        exact hy
      have hc₁ : v c₁ < 1 := by
        have hpow : v c₁ ^ (p + 1) < 1 := by
          dsimp only [c₁]
          rw [map_div₀, v.map_mul, map_pow, map_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul]
          have he1 : (p - 1) * (p + 1) = p ^ 2 - 1 := by
            have : (p - 1) * (p + 1) + 1 = p * p := by
              zify [show 1 ≤ p by omega]; ring
            rw [sq]; omega
          have he2 : p * (p + 1) = p ^ 2 + p := by rw [mul_add, mul_one, sq]
          rw [he1, he2, pow_add (v θ), div_lt_one₀ (mul_pos (pow_pos hθ_pos (p ^ 2)) (pow_pos hθ_pos p))]
          calc v g ^ (p + 1) * v y ^ (p ^ 2 - 1)
              < (v Δ * v θ ^ p) * v y ^ (p ^ 2 - 1) :=
                mul_lt_mul_of_pos_right hnonsplit
                  (pow_pos (zero_lt_iff.mpr (v.ne_zero_iff.mpr hy0)) (p ^ 2 - 1))
            _ = (v y ^ (p ^ 2 - 1) * v Δ) * v θ ^ p := by ac_rfl
            _ < v θ ^ (p ^ 2) * v θ ^ p := mul_lt_mul_of_pos_right hy (pow_pos hθ_pos p)
        by_contra hge; push Not at hge
        exact not_lt_of_ge (one_le_pow₀ hge) hpow
      let c₁O : ValRing v := ⟨c₁, hc₁.le⟩
      let c₂O : ValRing v := ⟨c₂, hc₂.le⟩
      let f : Polynomial (ValRing v) :=
        X ^ (p ^ 2) - X ^ (p ^ 2 - 1) - C c₁O * X ^ (p ^ 2 - p) - C c₂O
      have hf_monic : f.Monic := by
        have hsplit : f = X ^ (p ^ 2) + (-X ^ (p ^ 2 - 1) - C c₁O * X ^ (p ^ 2 - p) - C c₂O) := by
          simp only [f]; ring
        rw [hsplit]
        refine (monic_X_pow (p ^ 2)).add_of_left ?_
        have hlt_deg : ∀ q : Polynomial (ValRing v), q.degree ≤ ((p ^ 2 - 1 : ℕ) : WithBot ℕ) →
            q.degree < (X ^ (p ^ 2) : Polynomial (ValRing v)).degree := by
          intro q hq
          rw [degree_X_pow]
          exact lt_of_le_of_lt hq (Nat.cast_lt.mpr (by omega))
        refine hlt_deg _ ((degree_sub_le _ _).trans (max_le ((degree_sub_le _ _).trans (max_le ?_ ?_)) ?_))
        · rw [degree_neg, degree_X_pow]
        · refine (degree_mul_le _ _).trans ?_
          rw [degree_X_pow]
          calc (C c₁O).degree + ((p ^ 2 - p : ℕ) : WithBot ℕ)
              ≤ (0 : WithBot ℕ) + ((p ^ 2 - p : ℕ) : WithBot ℕ) :=
                add_le_add degree_C_le le_rfl
            _ = ((p ^ 2 - p : ℕ) : WithBot ℕ) := zero_add _
            _ ≤ ((p ^ 2 - 1 : ℕ) : WithBot ℕ) := Nat.cast_le.mpr (by omega)
        · exact degree_C_le.trans (Nat.cast_le.mpr (Nat.zero_le _))
      have hf_eval : v ((f.eval 1 : ValRing v) : K) < 1 := by
        have h1 : ((f.eval 1 : ValRing v) : K) = -(c₁ + c₂) := by
          simp [f, c₁O, c₂O]; ring
        rw [h1, v.map_neg]
        exact (v.map_add _ _).trans_lt (max_lt hc₁ hc₂)
      have hf_deriv : v ((f.derivative.eval 1 : ValRing v) : K) = 1 := by
        have hp0 : ((p : ℕ) : ValRing v) = 0 := valRing_char_cast_zero v p
        have hp2_0 : ((p ^ 2 : ℕ) : ValRing v) = 0 := by rw [Nat.cast_pow, hp0, zero_pow (by decide)]
        have hp2_1 : (((p ^ 2 - 1 : ℕ) : ValRing v)) = -1 := by
          apply Subtype.ext
          have hcast : ((p ^ 2 - 1 : ℕ) : K) + (1 : K) = (p ^ 2 : K) := by
            rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega), Nat.cast_pow]
          have hpK : (p : K) = 0 := CharP.cast_eq_zero K p
          change ((p ^ 2 - 1 : ℕ) : K) = -1
          rw [hpK, zero_pow (by decide)] at hcast
          linear_combination hcast
        have hp2_p : (((p ^ 2 - p : ℕ) : ValRing v)) = 0 := by
          have hdvd : p ∣ p ^ 2 - p := by
            rw [sq]; exact ⟨p - 1, by rw [Nat.mul_sub_left_distrib, mul_one]⟩
          rcases hdvd with ⟨k, hk⟩
          rw [hk, Nat.cast_mul, hp0, zero_mul]
        have hd : f.derivative = X ^ (p ^ 2 - 1 - 1) := by
          simp only [f, derivative_sub, derivative_mul, derivative_C, derivative_X_pow,
            hp2_0, hp2_1, hp2_p, map_zero, map_neg, map_one, zero_mul, neg_mul, one_mul,
            mul_zero, zero_add, zero_sub, sub_zero, neg_neg]
        have h1 : ((f.derivative.eval 1 : ValRing v) : K) = 1 := by rw [hd]; simp
        rw [h1, v.map_one]
      obtain ⟨WO, ⟨hW_root, hW_lt⟩, _⟩ := hensel_lift_simple_root v f hf_monic 1 hf_eval hf_deriv
      have hW_val : v (WO : K) = 1 := by
        simpa using val_eq_of_val_sub_lt v (x := (WO : K)) (y := 1) (by simpa using hW_lt)
      have hW_ne : (WO : K) ≠ 0 := fun h0 => by rw [h0, v.map_zero] at hW_val; exact zero_ne_one hW_val
      have hW_eq : (WO : K) ^ (p ^ 2) - (WO : K) ^ (p ^ 2 - 1) - c₁ * (WO : K) ^ (p ^ 2 - p) - c₂ = 0 := by
        have hr : WO ^ (p ^ 2) - WO ^ (p ^ 2 - 1) - c₁O * WO ^ (p ^ 2 - p) - c₂O = 0 := by
          simpa [f, IsRoot] using hW_root
        exact congrArg (fun x : ValRing v => (x : K)) hr
      set W : K := (WO : K)
      refine ⟨y / (θ * W), ?_⟩
      dsimp only [drinfeldEval]
      have hWp1 : W ^ (p ^ 2) = W * W ^ (p ^ 2 - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ p ^ 2), pow_succ, mul_comm]
      have hWpp : W ^ (p ^ 2) = W ^ p * W ^ (p ^ 2 - p) := by
        conv_lhs => rw [← Nat.add_sub_of_le (show p ≤ p ^ 2 by nlinarith), pow_add]
      have hyp : y ^ p = y * y ^ (p - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ p), pow_succ, mul_comm]
      have hyp2 : y ^ (p ^ 2) = y * y ^ (p ^ 2 - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ p ^ 2), pow_succ, mul_comm]
      have hθpp : θ ^ (p ^ 2) = θ ^ p * θ ^ (p ^ 2 - p) := by
        conv_lhs => rw [← Nat.add_sub_of_le (show p ≤ p ^ 2 by nlinarith), pow_add]
      have hmul : (θ ^ (p ^ 2) * W ^ (p ^ 2)) *
          (θ * (y / (θ * W)) + g * (y / (θ * W)) ^ p + Δ * (y / (θ * W)) ^ (p ^ 2) - y) =
          y * θ ^ (p ^ 2) * (W ^ (p ^ 2 - 1) + c₁ * W ^ (p ^ 2 - p) + c₂ - W ^ (p ^ 2)) := by
        have h1 : (θ ^ (p ^ 2) * W ^ (p ^ 2)) * (θ * (y / (θ * W))) = y * θ ^ (p ^ 2) * W ^ (p ^ 2 - 1) := by
          rw [hWp1]; field_simp [hθ0, hW_ne]
        have h2 : (θ ^ (p ^ 2) * W ^ (p ^ 2)) * (g * (y / (θ * W)) ^ p) =
            y * θ ^ (p ^ 2) * (c₁ * W ^ (p ^ 2 - p)) := by
          dsimp only [c₁]; rw [div_pow, mul_pow, hyp, hWpp, hθpp]
          field_simp [pow_ne_zero p hθ0, pow_ne_zero p hW_ne]
        have h3 : (θ ^ (p ^ 2) * W ^ (p ^ 2)) * (Δ * (y / (θ * W)) ^ (p ^ 2)) = y * θ ^ (p ^ 2) * c₂ := by
          dsimp only [c₂]; rw [div_pow, mul_pow, hyp2]
          field_simp [pow_ne_zero (p ^ 2) hθ0, pow_ne_zero (p ^ 2) hW_ne]
        rw [mul_sub, mul_add, mul_add, h1, h2, h3]; ring
      have h0 : (θ ^ (p ^ 2) * W ^ (p ^ 2)) *
          (θ * (y / (θ * W)) + g * (y / (θ * W)) ^ p + Δ * (y / (θ * W)) ^ (p ^ 2) - y) = 0 := by
        rw [hmul, show W ^ (p ^ 2 - 1) + c₁ * W ^ (p ^ 2 - p) + c₂ - W ^ (p ^ 2) = 0 by
          linear_combination -hW_eq, mul_zero]
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left
        (mul_ne_zero (pow_ne_zero (p ^ 2) hθ0) (pow_ne_zero (p ^ 2) hW_ne)))
  -- Part 4: Pure mod-p^2 valuation congruence outside the Hensel disk
  have hout : ∀ X : K, v θ ^ (p ^ 2) ≤ v (drinfeldEval p θ g Δ X) ^ (p ^ 2 - 1) * v Δ →
      v (drinfeldEval p θ g Δ X) = v Δ * v X ^ (p ^ 2) := by
    intro X hge
    rw [hval_eq X] at hge ⊢
    rcases le_total (v θ * v X) (v Δ * v X ^ (p ^ 2)) with hle | hgt
    · exact max_eq_right hle
    · exfalso
      rw [max_eq_left hgt] at hge
      have hX_pos : 0 < v X := by
        by_contra h0; push Not at h0
        have hX0 : v X = 0 := le_antisymm h0 zero_le
        rw [hX0, mul_zero, zero_pow (by omega), zero_mul] at hge
        exact not_lt_of_ge hge (pow_pos hθ_pos (p ^ 2))
      have hpow_lt : v Δ * v X ^ (p ^ 2) < v θ * v X := lt_of_le_of_ne hgt (by
        intro heq
        have hpow_split : v X ^ (p ^ 2) = v X * v X ^ (p ^ 2 - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ p ^ 2), pow_succ, mul_comm]
        rw [hpow_split, ← mul_assoc, mul_comm (v Δ) (v X), mul_assoc] at heq
        exact hslope (v X) (mul_right_cancel₀ hX_pos.ne' (by rw [← heq, mul_comm])))
      have hcomp : (v θ * v X) ^ (p ^ 2 - 1) * v Δ < v θ ^ (p ^ 2) := by
        rw [mul_pow]
        have hsplit_θ : v θ ^ (p ^ 2) = v θ ^ (p ^ 2 - 1) * v θ := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ p ^ 2), pow_succ]
        have hpow_split : v X ^ (p ^ 2) = v X * v X ^ (p ^ 2 - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ p ^ 2), pow_succ, mul_comm]
        have hΔX : v Δ * v X ^ (p ^ 2 - 1) < v θ := by
          have h1 : v X * (v Δ * v X ^ (p ^ 2 - 1)) < v X * v θ := by
            have : v X * (v Δ * v X ^ (p ^ 2 - 1)) = v Δ * v X ^ (p ^ 2) := by
              rw [hpow_split]; ac_rfl
            rw [this, mul_comm (v X) (v θ)]; exact hpow_lt
          exact lt_of_mul_lt_mul_left' h1
        rw [hsplit_θ, mul_assoc, mul_comm (v X ^ (p ^ 2 - 1)) (v Δ)]
        exact mul_lt_mul_of_pos_left hΔX (pow_pos hθ_pos (p ^ 2 - 1))
      exact not_lt_of_ge hge hcomp
  exact ⟨hker, hval_eq, hdisk, hout⟩

end ClosureTheorems

end MVLean.Research.LaurentDecidability.DrinfeldRankTwo
