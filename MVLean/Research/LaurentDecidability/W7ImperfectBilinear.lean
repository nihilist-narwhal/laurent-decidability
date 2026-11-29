import MVLean.Research.LaurentDecidability.PosHeisLII
import MVLean.Research.LaurentDecidability.KillHeisCollision

/-!
# Wave 7 Pod 3 (`w7-imp-bilinear`): Imperfect Bilinear Hyperquadrics & Non-Open / Unbounded-Pole `Σ_3` Probes

This module formalizes the Frontier C (Negative Pivot) results across Targets **3A** and **3B**:

1. **Section 1 — Target 3A.1 (All-Prime Bilinear & Multilinear Hyperquadrics Over `𝔽_p((t))` vs. Perfect `L`):**
   - `laurent_wp_ray_telescoping`, `laurent_coeff_neg_eq_of_asEq`, `laurent_coeff_neg1_and_zero_eq_of_asEq`:
     exact all-prime (`p ≥ 2`) Artin–Schreier ray-sum invariance on every prime-to-`p` negative ray `-m`
     and constant-term invariance on `t⁻¹ 𝒪`.
   - `imperfect_Fp_polydisk_bilinear_dual_numbers`: over imperfect `K p = 𝔽_p((t))` for **every prime `p ≥ 2`**,
     the full exact image of `(t⁻² X, t⁻² Y, t⁻³ X Y)` on `𝔪_K × 𝔪_K` in `(K / ℘(K))³` is the
     dual-number multiplication graph `c₁ = a₁ b₁ ∧ c₀ = a₁ b₀ + a₀ b₁` in `𝔽_p[ε]/(ε²)`.
   - `imperfect_Fp_polydisk_bilinear_non_affine`: exact all-prime (`p ≥ 2`) generalization of Wave 6 Pod 2's
     char-2 hyperquadric `c = a * b` on the `t⁻¹`-slice (strictly non-affine & IP: `(t⁻¹, t⁻¹, 0)` is excluded).
   - `imperfect_Fp_polydisk_multilinear_hyperquadric`: exact all-prime `n`-fold multilinear hyperquadric
     `(t⁻² X₁, ..., t⁻² Xₙ, t^{-(n+1)} ∏ Xᵢ)` on `𝔪_Kⁿ` cutting out `c = ∏ aᵢ`.
   - `perfect_L_polydisk_bilinear_surjective_all_primes` & `perfect_L_global_bilinear_surjective_all_primes`:
     exact all-prime (`p ≥ 2`) contrast over ANY perfect rank-1 char-`p` valued field `(L, v)` with `𝔪_L ⊆ ℘(L)`:
     BOTH `(π⁻² X, π⁻² Y, π⁻³ X Y)` on `𝔪_L × 𝔪_L` AND global `(X, Y, π X Y)` on `L × L` surject onto all of `(L / ℘(L))³`.

2. **Section 2 — Target 3A.2 (Global `K × K` Odd-`p` Hyperquadric, Char-2 Contrast, & Moving-Depth Phase Transition):**
   - `imperfect_odd_p_global_bilinear_hyperquadric`: for every odd prime `p ≥ 3`, even globally on **all of `K × K`**
     (zero ball restriction!), `(X, Y, t X Y)` cuts out `c = a * b` on `(a t⁻², b t⁻², c t⁻³)` for all `a, b ∈ 𝔽_pˣ`.
   - `imperfect_char2_global_bilinear_collapse`: sharp char-2 contrast (`U = t⁻⁶, V = t⁻³ + t⁴` hits `(t⁻³, t⁻³, 0)`).
   - `moving_bilinear_same_depth_rigidity` & `moving_bilinear_H_S4_S3_S2_indistinguishable`: exact bijection
     `(U, V) = (y X, y Z) : 𝔪² ≃ (t^{-(d-1)} 𝒪)²` proves `(y X, y Z, c_M y² X Z)` depends solely on pole depth `d = -v(y)`
     (100% blind across `H`, odd-`p` `S₄`, char-2 `char2ProperS4`, `S₃`, and `S₂`).
   - **Exact Sharp Phase Transition of `(y X, y Z, t y² X Z)` on `𝔪 × 𝔪` (All Primes `p ≥ 2`):**
     - `moving_bilinear_rigid_odd_p_le_p` (`p ≥ 3, 2 ≤ d ≤ p`) & `moving_bilinear_rigid_char2_le_4` (`p = 2, 2 ≤ d ≤ 4`):
       exact rigid bilinear hyperquadric `c = a * b`;
     - `moving_bilinear_washout_odd_p_ge_succ` (`p ≥ 3, d ≥ p + 1`) & `moving_bilinear_washout_all_p_ge_sq_succ`
       (`p ≥ 2, d ≥ p² + 1`): complete washout onto all of `𝔽_p³` via an explicit 1-line Frobenius witness.

3. **Section 3 — Target 3B (`¬ hOpen` Cartier De-Inseparabilization & Unbounded-Pole `Σ_3` Collapse Laws):**
   - `cartierCoord`, `cartier_decomp`, `cartier_linear_indep`, `cartier_mem_O_sub_iff`: exact Cartier basis on `K p` & `𝒪_K`.
   - `cartier_deinseparabilization_K` & `cartier_deinseparabilization_O`: exact reduction of purely inseparable
     `xᵢᵖ`-linear systems `∑ aᵢ xᵢᵖ = b` over `K` and `𝒪_K` to separable `p × k` linear systems in Cartier coordinates.
   - `not_open_purely_insep_subspace_odd_p` & `cartier_basis_surj_O_p2`:
     explicit nowhere-dense (`¬ hOpen`) compact `𝒪_K` existential loci whose `Σ_3` sentences collapse cleanly.
   - `imperfect_odd_p_global_bilinear_z_iff`: for every odd `p ≥ 3` and every `z ∈ 𝒪_Kˣ`,
     `(∃ U V ∈ K, U ≡ t⁻¹ ∧ V ≡ t⁻¹ ∧ z t U V ≡ 0 mod ℘) ↔ z.coeff 1 = 0`.
   - `unbounded_pole_R1_inter_Rz_trivial_of_coeff1_ne_zero`, `asZero_pow_p_mul_wp_iff`, & `asZero_pow_2p_mul_wp_iff`:
     exact all-prime algebraic collapse laws for unbounded-pole `R₁ ∩ R_z` and `R₁ ∩ R_{w^p} ∩ R_{w^{2p}}` kernels.
-/

noncomputable section

namespace MVLean.Research.LaurentDecidability.W7ImperfectBilinear

/-! ## Section 1 (Target 3A.1): All-Prime Ray Sums, Bilinear & Multilinear Hyperquadrics, & Perfect `L` Contrast -/

section AllPrimeImperfectBilinear

open MVLean.Research.LaurentDecidability.MovingAS

variable {p : ℕ} [Fact p.Prime]

/-- Exact Artin–Schreier ray telescoping over `K p = 𝔽_p((t))` for every prime `p ≥ 2` and every
prime-to-`p` positive integer `m` (`1 ≤ m`, `¬ p ∣ m`): for any `z : K p` and `N : ℕ` with
`-(m * p^N) < z.order`, the sum of `(℘ z).coeff (-(m * p^k))` for `k = 0..N` vanishes identically. -/
theorem laurent_wp_ray_telescoping (z : K p) {m : ℕ} (hnd : ¬ p ∣ m) (N : ℕ)
    (hN : -((m * p ^ N : ℕ) : ℤ) < z.order) :
    ∑ k ∈ Finset.range (N + 1), (wp p z).coeff (-((m * p ^ k : ℕ) : ℤ)) = 0 := by
  have hp_ne : (p : ℤ) ≠ 0 := by exact_mod_cast prime_ne_zero (p := p)
  have hterm : ∀ k ∈ Finset.range (N + 1),
      (wp p z).coeff (-((m * p ^ k : ℕ) : ℤ)) =
        (if k = 0 then 0 else z.coeff (-((m * p ^ (k - 1) : ℕ) : ℤ))) -
          z.coeff (-((m * p ^ k : ℕ) : ℤ)) := by
    intro k _
    change (z ^ p - z).coeff (-((m * p ^ k : ℕ) : ℤ)) = _
    rw [HahnSeries.coeff_sub, coeff_pow_p]
    cases k with
    | zero =>
      simp only [pow_zero, mul_one, ↓reduceIte]
      have hnot : ¬ (p : ℤ) ∣ -(m : ℤ) := by
        rw [dvd_neg]
        intro h
        exact hnd (Int.ofNat_dvd.mp h)
      rw [ite_eq_right hnot]
    | succ k =>
      have hdvd : (p : ℤ) ∣ -((m * p ^ (k + 1) : ℕ) : ℤ) := by
        refine ⟨-((m * p ^ k : ℕ) : ℤ), ?_⟩
        push_cast [pow_succ]
        ring
      have hdiv : (-((m * p ^ (k + 1) : ℕ) : ℤ)) / (p : ℤ) = -((m * p ^ k : ℕ) : ℤ) := by
        have hmul : -((m * p ^ (k + 1) : ℕ) : ℤ) = (-((m * p ^ k : ℕ) : ℤ)) * (p : ℤ) := by
          push_cast [pow_succ]
          ring
        rw [hmul, Int.mul_ediv_cancel _ hp_ne]
      rw [ite_eq_left hdvd, hdiv, ite_eq_right (Nat.succ_ne_zero k)]
      simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ']
  simp only [↓reduceIte, zero_sub, Nat.add_sub_cancel, Nat.succ_ne_zero]
  have htele := Finset.sum_range_sub' (fun k => z.coeff (-((m * p ^ k : ℕ) : ℤ))) N
  rw [htele, pow_zero]
  have hlast : z.coeff (-((m * p ^ N : ℕ) : ℤ)) = 0 := HahnSeries.coeff_eq_zero_of_lt_order hN
  rw [hlast]
  ring

/-- If `x, y : K p` have zero coefficients along `-m * p^k` for all `k ≥ 1` (in particular whenever
they have no poles strictly deeper than `-m`), then `ASEq p x y` forces `x.coeff (-m) = y.coeff (-m)`. -/
theorem laurent_coeff_neg_eq_of_asEq {m : ℕ} (hm : 1 ≤ m) (hnd : ¬ p ∣ m)
    {x y : K p}
    (hx : ∀ k : ℕ, 1 ≤ k → x.coeff (-((m * p ^ k : ℕ) : ℤ)) = 0)
    (hy : ∀ k : ℕ, 1 ≤ k → y.coeff (-((m * p ^ k : ℕ) : ℤ)) = 0)
    (heq : ASEq p x y) : x.coeff (-(m : ℤ)) = y.coeff (-(m : ℤ)) := by
  obtain ⟨z, hz⟩ := heq
  let N : ℕ := Int.toNat (-z.order) + 1
  have hN : -((m * p ^ N : ℕ) : ℤ) < z.order := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hlt1 : N < p ^ N := lt_of_lt_of_le (Nat.lt_two_pow_self (n := N))
      (Nat.pow_le_pow_left hp2 N)
    have hle2 : p ^ N ≤ m * p ^ N := Nat.le_mul_of_pos_left _ (by omega)
    have hlt_z : (N : ℤ) < ((m * p ^ N : ℕ) : ℤ) := by exact_mod_cast lt_of_lt_of_le hlt1 hle2
    have hge : -z.order ≤ (Int.toNat (-z.order) : ℤ) := Int.self_le_toNat (-z.order)
    have hN_cast : (N : ℤ) = (Int.toNat (-z.order) : ℤ) + 1 := by dsimp only [N]; push_cast; rfl
    linarith
  have htele := laurent_wp_ray_telescoping (p := p) z hnd N hN
  rw [hz] at htele
  have hsum_single : ∀ w : K p, (∀ k : ℕ, 1 ≤ k → w.coeff (-((m * p ^ k : ℕ) : ℤ)) = 0) →
      ∑ k ∈ Finset.range (N + 1), w.coeff (-((m * p ^ k : ℕ) : ℤ)) = w.coeff (-(m : ℤ)) := by
    intro w hw
    rw [Finset.sum_range_succ', pow_zero, mul_one]
    have hrest : ∑ k ∈ Finset.range N, w.coeff (-((m * p ^ (k + 1) : ℕ) : ℤ)) = 0 :=
      Finset.sum_eq_zero fun k _ => hw (k + 1) (Nat.succ_pos k)
    rw [hrest, zero_add]
  have hsplit : ∑ k ∈ Finset.range (N + 1), (x - y).coeff (-((m * p ^ k : ℕ) : ℤ)) =
      ∑ k ∈ Finset.range (N + 1), x.coeff (-((m * p ^ k : ℕ) : ℤ)) -
      ∑ k ∈ Finset.range (N + 1), y.coeff (-((m * p ^ k : ℕ) : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _; exact HahnSeries.coeff_sub
  rw [hsplit, hsum_single x hx, hsum_single y hy] at htele
  exact sub_eq_zero.mp htele

/-- Specialization to `m = 1` (`t⁻¹` ray) and `t⁰` (constant term) on `t⁻¹ 𝒪` for ALL primes `p ≥ 2`:
if `x, y : K p` have no terms below `-1` and `ASEq p x y`, then BOTH `x.coeff (-1) = y.coeff (-1)`
AND `x.coeff 0 = y.coeff 0`! -/
theorem laurent_coeff_neg1_and_zero_eq_of_asEq {x y : K p}
    (hx : ∀ n : ℤ, n < -1 → x.coeff n = 0) (hy : ∀ n : ℤ, n < -1 → y.coeff n = 0)
    (heq : ASEq p x y) : x.coeff (-1) = y.coeff (-1) ∧ x.coeff 0 = y.coeff 0 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h1 : x.coeff (-1) = y.coeff (-1) := by
    have hlt_pow : ∀ k : ℕ, 1 ≤ k → -((1 * p ^ k : ℕ) : ℤ) < -1 := by
      intro k hk
      have hge : 2 ≤ p ^ k := le_trans hp2 (Nat.le_self_pow (by omega) p)
      have : (2 : ℤ) ≤ ((1 * p ^ k : ℕ) : ℤ) := by exact_mod_cast (by simpa using hge)
      linarith
    simpa using laurent_coeff_neg_eq_of_asEq (p := p) (m := 1) le_rfl
      (Fact.out : p.Prime).not_dvd_one
      (fun k hk => hx _ (hlt_pow k hk))
      (fun k hk => hy _ (hlt_pow k hk)) heq
  have hxy_O : x - y ∈ O_sub p := by
    rw [mem_O_sub_iff_coeff_neg_zero]
    intro n hn
    rw [HahnSeries.coeff_sub]
    by_cases hn1 : n = -1
    · subst hn1; rw [h1, sub_self]
    · rw [hx n (by omega), hy n (by omega), sub_self]
  have h0 : (x - y).coeff 0 = 0 := coeff_zero_eq_zero_of_asZero_of_mem_O hxy_O heq
  rw [HahnSeries.coeff_sub, sub_eq_zero] at h0
  exact ⟨h1, h0⟩

omit [Fact p.Prime] in
/-- Local helper: `single k r ∈ m_ideal p n` whenever `n ≤ k`. -/
private lemma single_mem_m_ideal {n : ℕ} {k : ℤ} (r : ZMod p) (hk : (n : ℤ) ≤ k) :
    (HahnSeries.single k r : K p) ∈ m_ideal p n := by
  rw [mem_m_ideal_iff_coeff_lt_zero]
  intro j hj
  rw [HahnSeries.coeff_single, ite_eq_right (by omega : j ≠ k)]

omit [Fact p.Prime] in
private lemma wt_le_orderTop_single (a : ℤ) (r : ZMod p) :
    wt a ≤ (HahnSeries.single a r : K p).orderTop := by
  by_cases hr : r = 0
  · rw [hr, map_zero, HahnSeries.orderTop_zero]; exact le_top
  · rw [orderTop_single_wt hr]

private lemma single_add' (a : ℤ) (r s : ZMod p) :
    (HahnSeries.single a (r + s) : K p) = HahnSeries.single a r + HahnSeries.single a s := by
  ext n; simp only [HahnSeries.coeff_add, HahnSeries.coeff_single]; split_ifs <;> simp

private lemma single_sub' (a : ℤ) (r s : ZMod p) :
    (HahnSeries.single a (r - s) : K p) = HahnSeries.single a r - HahnSeries.single a s := by
  ext n; simp only [HahnSeries.coeff_sub, HahnSeries.coeff_single]; split_ifs <;> simp

private lemma single_neg' (a : ℤ) (r : ZMod p) :
    (HahnSeries.single a (-r) : K p) = -(HahnSeries.single a r : K p) := by
  ext n; simp only [HahnSeries.coeff_neg, HahnSeries.coeff_single]; split_ifs <;> simp

/-- Local helper: product of `x, y ∈ 𝔪` has zero coefficients at `n ≤ 1`,
`(x * y).coeff 2 = x.coeff 1 * y.coeff 1`, and
`(x * y).coeff 3 = x.coeff 1 * y.coeff 2 + x.coeff 2 * y.coeff 1`. -/
private lemma mul_mem_m1_coeffs {x y : K p} (hx : x ∈ m_ideal p 1) (hy : y ∈ m_ideal p 1) :
    (∀ n : ℤ, n ≤ 1 → (x * y).coeff n = 0) ∧
    (x * y).coeff 2 = x.coeff 1 * y.coeff 1 ∧
    (x * y).coeff 3 = x.coeff 1 * y.coeff 2 + x.coeff 2 * y.coeff 1 := by
  have hle1 : ∀ n : ℤ, n ≤ 1 → (x * y).coeff n = 0 := by
    intro n hn
    have hxy : x * y ∈ m_ideal p 2 := by simpa using mul_mem_m_ideal hx hy
    exact (mem_m_ideal_iff_coeff_lt_zero 2 (x * y)).mp hxy n (by omega)
  have hsplit : ∀ u : K p, u ∈ m_ideal p 1 →
      ∃ r ∈ m_ideal p 3, u = HahnSeries.single 1 (u.coeff 1) + HahnSeries.single 2 (u.coeff 2) + r := by
    intro u hu
    refine ⟨u - (HahnSeries.single 1 (u.coeff 1) + HahnSeries.single 2 (u.coeff 2)), ?_, by ring⟩
    rw [mem_m_ideal_iff_coeff_lt_zero]
    intro k hk
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_single]
    have hk' : k ≤ 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk' with h0 | rfl | rfl
    · rw [(mem_m_ideal_iff_coeff_lt_zero 1 u).mp hu k (by omega),
        ite_eq_right (by omega : k ≠ 1), ite_eq_right (by omega : k ≠ 2)]
      simp
    · simp
    · simp
  obtain ⟨rx, hrx, hx_eq⟩ := hsplit x hx
  obtain ⟨ry, hry, hy_eq⟩ := hsplit y hy
  set sx : K p := HahnSeries.single 1 (x.coeff 1) + HahnSeries.single 2 (x.coeff 2)
  set sy : K p := HahnSeries.single 1 (y.coeff 1) + HahnSeries.single 2 (y.coeff 2)
  have hsx_sy : sx * sy =
      HahnSeries.single 2 (x.coeff 1 * y.coeff 1) +
      HahnSeries.single 3 (x.coeff 1 * y.coeff 2 + x.coeff 2 * y.coeff 1) +
      HahnSeries.single 4 (x.coeff 2 * y.coeff 2) := by
    dsimp only [sx, sy]
    rw [add_mul, mul_add, mul_add,
      HahnSeries.single_mul_single, HahnSeries.single_mul_single,
      HahnSeries.single_mul_single, HahnSeries.single_mul_single]
    norm_num
    abel
  have hprod_eq : x * y =
      HahnSeries.single 2 (x.coeff 1 * y.coeff 1) +
      HahnSeries.single 3 (x.coeff 1 * y.coeff 2 + x.coeff 2 * y.coeff 1) +
      (HahnSeries.single 4 (x.coeff 2 * y.coeff 2) + sx * ry + rx * y) := by
    have h1 : x * y = sx * sy + sx * ry + rx * y := by
      have hxy' : x * y = (sx + rx) * y := by rw [← hx_eq]
      rw [hxy', add_mul]
      have hsy' : sx * y = sx * (sy + ry) := by rw [← hy_eq]
      rw [hsy', mul_add]
    rw [h1, hsx_sy]
    abel
  have hrem_m4 : HahnSeries.single 4 (x.coeff 2 * y.coeff 2) + sx * ry + rx * y ∈ m_ideal p 4 := by
    have h1 : HahnSeries.single 4 (x.coeff 2 * y.coeff 2) ∈ m_ideal p 4 :=
      single_mem_m_ideal _ (by norm_num)
    have h2 : sx * ry ∈ m_ideal p 4 := by
      have ha : sx ∈ m_ideal p 1 :=
        add_mem_m_ideal (single_mem_m_ideal _ (by norm_num)) (single_mem_m_ideal _ (by norm_num))
      simpa using mul_mem_m_ideal ha hry
    have h3 : rx * y ∈ m_ideal p 4 := by simpa using mul_mem_m_ideal hrx hy
    exact add_mem_m_ideal (add_mem_m_ideal h1 h2) h3
  have hrem2 := (mem_m_ideal_iff_coeff_lt_zero 4 _).mp hrem_m4 2 (by norm_num)
  have hrem3 := (mem_m_ideal_iff_coeff_lt_zero 4 _).mp hrem_m4 3 (by norm_num)
  refine ⟨hle1, ?_, ?_⟩
  · rw [hprod_eq, HahnSeries.coeff_add, HahnSeries.coeff_add, hrem2, add_zero,
      HahnSeries.coeff_single_same, HahnSeries.coeff_single, ite_eq_right (by norm_num : (2 : ℤ) ≠ 3), add_zero]
  · rw [hprod_eq, HahnSeries.coeff_add, HahnSeries.coeff_add, hrem3, add_zero,
      HahnSeries.coeff_single, ite_eq_right (by norm_num : (3 : ℤ) ≠ 2), zero_add, HahnSeries.coeff_single_same]

/-- **THEOREM 3A.1a (Full All-Prime Dual-Number Bilinear Hyperquadric on `𝔪_K × 𝔪_K`):**
Over imperfect `K p = 𝔽_p((t))` for **EVERY prime `p ≥ 2`**, the full exact image of
`(t⁻² X, t⁻² Y, t⁻³ X Y)` on `𝔪_K × 𝔪_K` inside `(t⁻¹ 𝒪 / (℘ ∩ t⁻¹ 𝒪))³ ≅ (𝔽_p²)³`
is literally the dual-number multiplication graph in `𝔽_p[ε] / (ε²)`:
$$c_1 = a_1 b_1 \qquad\text{and}\qquad c_0 = a_1 b_0 + a_0 b_1.$$ -/
theorem imperfect_Fp_polydisk_bilinear_dual_numbers (a₁ a₀ b₁ b₀ c₁ c₀ : ZMod p) :
    let t_m2 : K p := HahnSeries.single (-2) 1
    let t_m3 : K p := HahnSeries.single (-3) 1
    (∃ x y : K p, x ∈ m_ideal p 1 ∧ y ∈ m_ideal p 1 ∧
      ASEq p (t_m2 * x) (HahnSeries.single (-1) a₁ + HahnSeries.C a₀) ∧
      ASEq p (t_m2 * y) (HahnSeries.single (-1) b₁ + HahnSeries.C b₀) ∧
      ASEq p (t_m3 * (x * y)) (HahnSeries.single (-1) c₁ + HahnSeries.C c₀)) ↔
    (c₁ = a₁ * b₁ ∧ c₀ = a₁ * b₀ + a₀ * b₁) := by
  intro t_m2 t_m3
  have htgt_lt : ∀ (r₁ r₀ : ZMod p) (n : ℤ), n < -1 →
      (HahnSeries.single (-1 : ℤ) r₁ + HahnSeries.C r₀ : K p).coeff n = 0 := by
    intro r₁ r₀ n hn
    rw [HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.C_apply, HahnSeries.coeff_single,
      ite_eq_right (by omega : n ≠ -1), ite_eq_right (by omega : n ≠ 0), add_zero]
  have htgt_m1 : ∀ (r₁ r₀ : ZMod p),
      (HahnSeries.single (-1 : ℤ) r₁ + HahnSeries.C r₀ : K p).coeff (-1) = r₁ := by
    intro r₁ r₀
    rw [HahnSeries.coeff_add, HahnSeries.coeff_single_same, HahnSeries.C_apply, HahnSeries.coeff_single,
      ite_eq_right (by norm_num : (-1 : ℤ) ≠ 0), add_zero]
  have htgt_0 : ∀ (r₁ r₀ : ZMod p),
      (HahnSeries.single (-1 : ℤ) r₁ + HahnSeries.C r₀ : K p).coeff 0 = r₀ := by
    intro r₁ r₀
    rw [HahnSeries.coeff_add, HahnSeries.coeff_single, ite_eq_right (by norm_num : (0 : ℤ) ≠ -1), zero_add,
      HahnSeries.C_apply, HahnSeries.coeff_single_same]
  constructor
  · rintro ⟨x, y, hx, hy, h1, h2, h3⟩
    have hx_lt : ∀ n : ℤ, n < -1 → (t_m2 * x).coeff n = 0 := by
      intro n hn; dsimp only [t_m2]; rw [HahnSeries.coeff_single_mul, one_mul]
      exact (mem_m_ideal_iff_coeff_lt_zero 1 x).mp hx _ (by omega)
    have hy_lt : ∀ n : ℤ, n < -1 → (t_m2 * y).coeff n = 0 := by
      intro n hn; dsimp only [t_m2]; rw [HahnSeries.coeff_single_mul, one_mul]
      exact (mem_m_ideal_iff_coeff_lt_zero 1 y).mp hy _ (by omega)
    obtain ⟨hxy_le1, hxy_2, hxy_3⟩ := mul_mem_m1_coeffs hx hy
    have hxy_lt : ∀ n : ℤ, n < -1 → (t_m3 * (x * y)).coeff n = 0 := by
      intro n hn; dsimp only [t_m3]; rw [HahnSeries.coeff_single_mul, one_mul]
      exact hxy_le1 _ (by omega)
    obtain ⟨ha1, ha0⟩ := laurent_coeff_neg1_and_zero_eq_of_asEq hx_lt (htgt_lt a₁ a₀) h1
    obtain ⟨hb1, hb0⟩ := laurent_coeff_neg1_and_zero_eq_of_asEq hy_lt (htgt_lt b₁ b₀) h2
    obtain ⟨hc1, hc0⟩ := laurent_coeff_neg1_and_zero_eq_of_asEq hxy_lt (htgt_lt c₁ c₀) h3
    dsimp only [t_m2] at ha1 ha0 hb1 hb0
    dsimp only [t_m3] at hc1 hc0
    rw [HahnSeries.coeff_single_mul, one_mul, htgt_m1] at ha1 hb1 hc1
    rw [HahnSeries.coeff_single_mul, one_mul, htgt_0] at ha0 hb0 hc0
    norm_num at ha1 ha0 hb1 hb0 hc1 hc0
    rw [hxy_2] at hc1
    rw [hxy_3] at hc0
    exact ⟨by rw [← hc1, ha1, hb1], by rw [← hc0, ha1, ha0, hb1, hb0]⟩
  · rintro ⟨rfl, rfl⟩
    let x : K p := HahnSeries.single 1 a₁ + HahnSeries.single 2 a₀
    let y : K p := HahnSeries.single 1 b₁ + HahnSeries.single 2 b₀
    refine ⟨x, y,
      add_mem_m_ideal (single_mem_m_ideal a₁ (by norm_num)) (single_mem_m_ideal a₀ (by norm_num)),
      add_mem_m_ideal (single_mem_m_ideal b₁ (by norm_num)) (single_mem_m_ideal b₀ (by norm_num)),
      ?_, ?_, ?_⟩
    · have heq : t_m2 * x = HahnSeries.single (-1) a₁ + HahnSeries.C a₀ := by
        dsimp only [t_m2, x]
        rw [mul_add, HahnSeries.single_mul_single, HahnSeries.single_mul_single,
          one_mul, one_mul, HahnSeries.C_apply]
        norm_num
      rw [heq]; exact asEq_refl _
    · have heq : t_m2 * y = HahnSeries.single (-1) b₁ + HahnSeries.C b₀ := by
        dsimp only [t_m2, y]
        rw [mul_add, HahnSeries.single_mul_single, HahnSeries.single_mul_single,
          one_mul, one_mul, HahnSeries.C_apply]
        norm_num
      rw [heq]; exact asEq_refl _
    · have hdiff : t_m3 * (x * y) - (HahnSeries.single (-1) (a₁ * b₁) + HahnSeries.C (a₁ * b₀ + a₀ * b₁)) =
          HahnSeries.single 1 (a₀ * b₀) := by
        dsimp only [t_m3, x, y]
        rw [add_mul, mul_add, mul_add, mul_add, mul_add, mul_add,
          HahnSeries.single_mul_single, HahnSeries.single_mul_single,
          HahnSeries.single_mul_single, HahnSeries.single_mul_single,
          HahnSeries.single_mul_single, HahnSeries.single_mul_single,
          HahnSeries.single_mul_single, HahnSeries.single_mul_single,
          one_mul, one_mul, one_mul, one_mul, HahnSeries.C_apply]
        norm_num
        abel
      change ASZero p (t_m3 * (x * y) - (HahnSeries.single (-1) (a₁ * b₁) + HahnSeries.C (a₁ * b₀ + a₀ * b₁)))
      rw [hdiff]
      exact asZero_of_mem_m (single_mem_m_ideal (a₀ * b₀) (by norm_num))

/-- **THEOREM 3A.1b (All-Prime Bilinear Hyperquadric on `𝔪_K × 𝔪_K` — Generalizing Pod 2 to ALL `p ≥ 2`):**
Over imperfect `K p = 𝔽_p((t))` for **EVERY prime `p ≥ 2`**, `(t⁻² X, t⁻² Y, t⁻³ X Y)` on
`𝔪_K × 𝔪_K` cuts out the exact bilinear hyperquadric `c = a * b` on the `t⁻¹`-slice, and is
strictly non-affine (excluding `(t⁻¹, t⁻¹, 0)` while attaining `(0,0,0), (t⁻¹,0,0), (0,t⁻¹,0), (t⁻¹,t⁻¹,t⁻¹)`). -/
theorem imperfect_Fp_polydisk_bilinear_non_affine :
    let t_m1 : K p := HahnSeries.single (-1) 1
    let t_m2 : K p := HahnSeries.single (-2) 1
    let t_m3 : K p := HahnSeries.single (-3) 1
    (∀ a b c : ZMod p,
      (∃ x y : K p, x ∈ m_ideal p 1 ∧ y ∈ m_ideal p 1 ∧
        ASEq p (t_m2 * x) (HahnSeries.single (-1) a) ∧
        ASEq p (t_m2 * y) (HahnSeries.single (-1) b) ∧
        ASEq p (t_m3 * (x * y)) (HahnSeries.single (-1) c)) ↔ c = a * b) ∧
    (¬ ∃ x y : K p, x ∈ m_ideal p 1 ∧ y ∈ m_ideal p 1 ∧
      ASEq p (t_m2 * x) t_m1 ∧ ASEq p (t_m2 * y) t_m1 ∧ ASEq p (t_m3 * (x * y)) 0) := by
  intro t_m1 t_m2 t_m3
  have hmain : ∀ a b c : ZMod p,
      (∃ x y : K p, x ∈ m_ideal p 1 ∧ y ∈ m_ideal p 1 ∧
        ASEq p (t_m2 * x) (HahnSeries.single (-1) a) ∧
        ASEq p (t_m2 * y) (HahnSeries.single (-1) b) ∧
        ASEq p (t_m3 * (x * y)) (HahnSeries.single (-1) c)) ↔ c = a * b := by
    intro a b c
    have h := imperfect_Fp_polydisk_bilinear_dual_numbers (p := p) a 0 b 0 c 0
    simp only [map_zero, add_zero, mul_zero, zero_mul, and_true] at h
    exact h
  refine ⟨hmain, fun hex => ?_⟩
  have h0 : (0 : K p) = HahnSeries.single (-1) 0 := by simp
  rw [h0] at hex
  have hc := (hmain 1 1 0).mp hex
  rw [mul_one] at hc
  exact zero_ne_one hc

/-- Local helper: product of `n` elements in `𝔪_K` lies in `𝔪_K^n` and has `n`-th coefficient
equal to the product of their `t¹`-coefficients. -/
private lemma prod_mem_m1_coeff {n : ℕ} (x : Fin n → K p) (hx : ∀ i, x i ∈ m_ideal p 1) :
    (∏ i : Fin n, x i) ∈ m_ideal p n ∧
    (∏ i : Fin n, x i).coeff (n : ℤ) = ∏ i : Fin n, (x i).coeff 1 := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Nat.cast_zero]
    refine ⟨by change wt 0 ≤ (1 : K p).orderTop; rw [HahnSeries.orderTop_one]; exact le_rfl, ?_⟩
    change (HahnSeries.single (0 : ℤ) (1 : ZMod p)).coeff 0 = 1
    rw [HahnSeries.coeff_single_same]
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    obtain ⟨hmem_prev, hcoeff_prev⟩ := ih (fun i => x i.castSucc) (fun i => hx i.castSucc)
    have hlast : x (Fin.last n) ∈ m_ideal p 1 := hx (Fin.last n)
    have hmem : (∏ i : Fin n, x i.castSucc) * x (Fin.last n) ∈ m_ideal p (n + 1) :=
      mul_mem_m_ideal hmem_prev hlast
    refine ⟨hmem, ?_⟩
    set P : K p := ∏ i : Fin n, x i.castSucc
    set q : K p := x (Fin.last n)
    have hP_split : P - HahnSeries.single (n : ℤ) (P.coeff (n : ℤ)) ∈ m_ideal p (n + 1) := by
      rw [mem_m_ideal_iff_coeff_lt_zero]
      intro k hk
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_single]
      by_cases hkn : k = (n : ℤ)
      · subst hkn; simp
      · rw [ite_eq_right hkn, sub_zero]
        exact (mem_m_ideal_iff_coeff_lt_zero n P).mp hmem_prev k (by omega)
    have hq_split : q - HahnSeries.single 1 (q.coeff 1) ∈ m_ideal p 2 := by
      rw [mem_m_ideal_iff_coeff_lt_zero]
      intro k hk
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_single]
      by_cases hk1 : k = 1
      · subst hk1; simp
      · rw [ite_eq_right hk1, sub_zero]
        exact (mem_m_ideal_iff_coeff_lt_zero 1 q).mp hlast k (by omega)
    have hrem : P * q - HahnSeries.single ((n + 1 : ℕ) : ℤ) (P.coeff (n : ℤ) * q.coeff 1) ∈ m_ideal p (n + 2) := by
      have hrew : P * q - HahnSeries.single ((n + 1 : ℕ) : ℤ) (P.coeff (n : ℤ) * q.coeff 1) =
          (P - HahnSeries.single (n : ℤ) (P.coeff (n : ℤ))) * q +
          HahnSeries.single (n : ℤ) (P.coeff (n : ℤ)) * (q - HahnSeries.single 1 (q.coeff 1)) := by
        rw [sub_mul, mul_sub, HahnSeries.single_mul_single, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; rfl]
        ring
      rw [hrew]
      have hs_mem : HahnSeries.single (n : ℤ) (P.coeff (n : ℤ)) ∈ m_ideal p n :=
        single_mem_m_ideal _ le_rfl
      exact add_mem_m_ideal (by simpa [add_assoc] using mul_mem_m_ideal hP_split hlast)
        (mul_mem_m_ideal hs_mem hq_split)
    have hc0 := (mem_m_ideal_iff_coeff_lt_zero (n + 2) _).mp hrem ((n + 1 : ℕ) : ℤ) (by omega)
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_same, sub_eq_zero] at hc0
    rw [hc0, hcoeff_prev]

/-- **THEOREM 3A.1c (All-Prime `n`-Fold Multilinear Hyperquadric on `𝔪_Kⁿ`):**
For EVERY prime `p ≥ 2`, EVERY `n : ℕ`, EVERY `a : Fin n → ZMod p`, and EVERY `c : ZMod p`,
the `(n + 1)`-row system `(t⁻² X₁, ..., t⁻² Xₙ, t^{-(n+1)} ∏ Xᵢ)` on `𝔪_Kⁿ` cuts out the
exact multilinear hyperquadric `c = ∏ i, a i` on the `t⁻¹`-slice! -/
theorem imperfect_Fp_polydisk_multilinear_hyperquadric {n : ℕ} (a : Fin n → ZMod p) (c : ZMod p) :
    (∃ x : Fin n → K p, (∀ i, x i ∈ m_ideal p 1) ∧
      (∀ i, ASEq p (HahnSeries.single (-2) 1 * x i) (HahnSeries.single (-1) (a i))) ∧
      ASEq p (HahnSeries.single (-((n + 1 : ℕ) : ℤ)) 1 * (∏ i, x i)) (HahnSeries.single (-1) c)) ↔
    c = ∏ i : Fin n, a i := by
  have hsingle_lt : ∀ (r : ZMod p) (k : ℤ), k < -1 → (HahnSeries.single (-1 : ℤ) r : K p).coeff k = 0 := by
    intro r k hk; rw [HahnSeries.coeff_single, ite_eq_right (by omega : k ≠ -1)]
  constructor
  · rintro ⟨x, hx, hrow, hprod⟩
    have hai : ∀ i : Fin n, (x i).coeff 1 = a i := by
      intro i
      have hx_lt : ∀ k : ℤ, k < -1 → (HahnSeries.single (-2) (1 : ZMod p) * x i).coeff k = 0 := by
        intro k hk; rw [HahnSeries.coeff_single_mul, one_mul]
        exact (mem_m_ideal_iff_coeff_lt_zero 1 (x i)).mp (hx i) _ (by omega)
      have h := (laurent_coeff_neg1_and_zero_eq_of_asEq hx_lt (hsingle_lt (a i)) (hrow i)).1
      rw [HahnSeries.coeff_single_mul, one_mul, HahnSeries.coeff_single_same] at h
      simpa using h
    obtain ⟨hmem_p, hcoeff_p⟩ := prod_mem_m1_coeff x hx
    have hp_lt : ∀ k : ℤ, k < -1 →
        (HahnSeries.single (-((n + 1 : ℕ) : ℤ)) (1 : ZMod p) * (∏ i, x i)).coeff k = 0 := by
      intro k hk; rw [HahnSeries.coeff_single_mul, one_mul]
      exact (mem_m_ideal_iff_coeff_lt_zero n _).mp hmem_p _ (by omega)
    have hc := (laurent_coeff_neg1_and_zero_eq_of_asEq hp_lt (hsingle_lt c) hprod).1
    rw [HahnSeries.coeff_single_mul, one_mul, HahnSeries.coeff_single_same] at hc
    have hexp : (-1 : ℤ) - -((n + 1 : ℕ) : ℤ) = (n : ℤ) := by push_cast; ring
    rw [hexp, hcoeff_p] at hc
    rw [← hc]
    exact Finset.prod_congr rfl fun i _ => hai i
  · rintro rfl
    refine ⟨fun i => HahnSeries.single 1 (a i), fun i => single_mem_m_ideal (a i) (by norm_num), fun i => ?_, ?_⟩
    · rw [HahnSeries.single_mul_single, one_mul]; norm_num; exact asEq_refl _
    · have hprod_eq : (∏ i : Fin n, (HahnSeries.single 1 (a i) : K p)) =
          HahnSeries.single (n : ℤ) (∏ i : Fin n, a i) := by
        clear * -
        induction n with
        | zero =>
          simp only [Finset.univ_eq_empty, Finset.prod_empty, Nat.cast_zero]
          rfl
        | succ n ih =>
          rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, ih fun i => a i.castSucc,
            HahnSeries.single_mul_single]
          congr 1
      rw [hprod_eq, HahnSeries.single_mul_single, one_mul,
        show -((n + 1 : ℕ) : ℤ) + (n : ℤ) = -1 by push_cast; ring]
      exact asEq_refl _

end AllPrimeImperfectBilinear

section AllPrimePerfectContrast

open MVLean.Research.LaurentDecidability.CoupledAS
open MVLean.Research.LaurentDecidability.BoundedASOverR1
open MVLean.Research.LaurentDecidability.HeisenbergPerfectR1
open MVLean.Research.LaurentDecidability.NonlinearHeisenbergL
open MVLean.Research.LaurentDecidability.PerfectWittAllLength
open MVLean.Research.LaurentDecidability.PosHeisLII

/-- **THEOREM 3A.1d (Exact All-Prime Perfect `L` Polydisk Contrast — ALL Primes `p ≥ 2`!):**
Over ANY perfect rank-1 characteristic-`p` valued field `(L, v)` with `𝔪_L ⊆ wp(L)` and any
`π ≠ 0` with `0 < addVal v π`, the EXACT SAME 2-variable system `(π⁻² X, π⁻² Y, π⁻³ X Y)`
on `𝔪_L × 𝔪_L = B°((0, 0), (0, 0))` **SURJECTS ONTO ALL OF `(L / wp(L))³`** for every prime `p ≥ 2`!
(Upgrading Wave 6 Pod 2's `perfect_L_polydisk_bilinear_surjective` from `p = 2` to ALL primes `p ≥ 2`.) -/
theorem perfect_L_polydisk_bilinear_surjective_all_primes
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    {π : L} (hπ_ne : π ≠ 0) (hπ_pos : 0 < addVal v π)
    (α β γ : L) :
    ∃ x y : L, HasValGt v x 0 ∧ HasValGt v y 0 ∧
      ASEq p (π⁻¹ ^ 2 * x) α ∧ ASEq p (π⁻¹ ^ 2 * y) β ∧ ASEq p (π⁻¹ ^ 3 * (x * y)) γ := by
  have hNontriv : ∃ π₀ : L, π₀ ≠ 0 ∧ v π₀ < 1 :=
    ⟨π, hπ_ne, (val_lt_one_iff_hasValGt_zero v π).mpr (Or.inr hπ_pos)⟩
  let X : MvPolynomial (Fin 2) L := MvPolynomial.X 0
  let Y : MvPolynomial (Fin 2) L := MvPolynomial.X 1
  let F : Fin 3 → MvPolynomial (Fin 2) L :=
    ![MvPolynomial.C (π⁻¹ ^ 2) * X, MvPolynomial.C (π⁻¹ ^ 2) * Y, MvPolynomial.C (π⁻¹ ^ 3) * (X * Y)]
  have hshift : ∀ f : MvPolynomial (Fin 2) L, mvShiftPoly f 0 = f := by
    intro f; unfold mvShiftPoly mvShiftPolyHom
    induction f using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.eval₂Hom_C]
    | add f g hf hg => rw [map_add, hf, hg]
    | mul_X f j hf => rw [map_mul, hf, MvPolynomial.eval₂Hom_X']; simp
  have hd_X : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ 0 := by
    intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
  have hd_Y : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ 0 := by
    intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
  have hd_XY : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ 0 := by
    intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
  have hp_ndvd1 : ¬ (p ∣ 1) := (Fact.out : p.Prime).not_dvd_one
  have hpr_X : ∃ i : Fin 2, ¬ (p ∣ (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) i) :=
    ⟨0, by simpa using hp_ndvd1⟩
  have hpr_Y : ∃ i : Fin 2, ¬ (p ∣ (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) i) :=
    ⟨1, by simpa using hp_ndvd1⟩
  have hpr_XY : ∃ i : Fin 2, ¬ (p ∣ (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) i) :=
    ⟨0, by simpa using hp_ndvd1⟩
  have hXY_mon : X * Y = MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) (1 : L) := by
    dsimp only [X, Y]; rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  have hlin_red : ∀ c : Fin 3 → ZMod p, mvAsReduce p (mvLinComb p (fun i => mvShiftPoly (F i) 0) c) =
      MvPolynomial.monomial (Finsupp.single 0 1) (zcast p (c 0) * π⁻¹ ^ 2) +
      MvPolynomial.monomial (Finsupp.single 1 1) (zcast p (c 1) * π⁻¹ ^ 2) +
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (zcast p (c 2) * π⁻¹ ^ 3) := by
    intro c
    have hlc : mvLinComb p (fun i => mvShiftPoly (F i) 0) c =
        MvPolynomial.monomial (Finsupp.single 0 1) (zcast p (c 0) * π⁻¹ ^ 2) +
        MvPolynomial.monomial (Finsupp.single 1 1) (zcast p (c 1) * π⁻¹ ^ 2) +
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (zcast p (c 2) * π⁻¹ ^ 3) := by
      unfold mvLinComb; rw [Fin.sum_univ_three]; dsimp only; rw [hshift, hshift, hshift]
      simp only [F, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hXY_mon]
      dsimp only [X, Y]
      rw [MvPolynomial.X, MvPolynomial.X, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        ← map_mul, ← map_mul, ← map_mul, MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial,
        MvPolynomial.C_mul_monomial, mul_one, mul_one, mul_one]
    rw [hlc, mvAsReduce_add, mvAsReduce_add, mvAsReduce_monomial, mvAsReduce_monomial, mvAsReduce_monomial,
      mvSplitP_of_prim p hpr_X, mvSplitP_of_prim p hpr_Y, mvSplitP_of_prim p hpr_XY,
      frobInv_zero, frobInv_zero, frobInv_zero]
  have hsub_bot : ∀ c ∈ mvCollapsedSubspace v p (fun i => mvShiftPoly (F i) 0) 0, c = 0 := by
    intro c hc
    have hkill : ∀ (a : ZMod p) (k : ℕ), 1 ≤ k → HasValGe v (zcast p a * π⁻¹ ^ k) 0 → a = 0 := by
      intro a k hk hge
      by_contra ha
      have ha_ne : (zcast p a : L) ≠ 0 := fun h0 =>
        ha ((ZMod.castHom (dvd_refl p) L).injective (by rwa [map_zero]))
      have hne : (zcast p a : L) * π⁻¹ ^ k ≠ 0 := mul_ne_zero ha_ne (pow_ne_zero k (inv_ne_zero hπ_ne))
      have hle := hge.resolve_left hne
      rw [addVal_mul v ha_ne (pow_ne_zero k (inv_ne_zero hπ_ne)), addVal_zcast v p ha, zero_add,
        addVal_pow v (inv_ne_zero hπ_ne) k, CoupledAS.addVal_inv v hπ_ne] at hle
      have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    have hcoeff_add : ∀ (d : Fin 2 →₀ ℕ) (f g : MvPolynomial (Fin 2) L),
        (f + g).coeff d = f.coeff d + g.coeff d := fun d f g =>
      DFunLike.congr_fun (AddMonoidAlgebra.coeff_add f g) d
    have h0 : c 0 = 0 := by
      have h := hc (Finsupp.single 0 1) hd_X hpr_X
      rw [hlin_red, hcoeff_add, hcoeff_add, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial] at h
      have h10 : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
        intro heq; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq; simp at this
      have h20 : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
        intro heq; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq; simp at this
      unfold mvDotR at h
      simp only [h10, h20, ↓reduceIte, add_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, neg_zero] at h
      exact hkill (c 0) 2 (by omega) h
    have h1 : c 1 = 0 := by
      have h := hc (Finsupp.single 1 1) hd_Y hpr_Y
      rw [hlin_red, hcoeff_add, hcoeff_add, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial] at h
      have h01 : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
        intro heq; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq; simp at this
      have h21 : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
        intro heq; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq; simp at this
      unfold mvDotR at h
      simp only [h01, h21, ↓reduceIte, zero_add, add_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, neg_zero] at h
      exact hkill (c 1) 2 (by omega) h
    have h2 : c 2 = 0 := by
      have h := hc (Finsupp.single 0 1 + Finsupp.single 1 1) hd_XY hpr_XY
      rw [hlin_red, hcoeff_add, hcoeff_add, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial] at h
      have h02 : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := by
        intro heq; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq; simp at this
      have h12 : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := by
        intro heq; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq; simp at this
      unfold mvDotR at h
      simp only [h02, h12, ↓reduceIte, zero_add, add_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, neg_zero] at h
      exact hkill (c 2) 3 (by omega) h
    ext i; fin_cases i <;> assumption
  have haff : ∀ c ∈ mvCollapsedSubspace v p (fun i => mvShiftPoly (F i) 0) 0,
      ASEq p (∑ i : Fin 3, zcast p (c i) * MvPolynomial.eval 0 (F i))
             (∑ i : Fin 3, zcast p (c i) * (![α, β, γ] : Fin 3 → L) i) := by
    intro c hc; rw [hsub_bot c hc]; simp [asEq_refl]
  obtain ⟨pt, hpt, hsol⟩ := (exact_multivar_W1_polydisk_image v p hHensel hNontriv F 0 0 ![α, β, γ]).mpr haff
  refine ⟨pt 0, pt 1, by simpa using hpt 0, by simpa using hpt 1,
    by simpa [F, X] using hsol 0, by simpa [F, Y] using hsol 1, by simpa [F, X, Y] using hsol 2⟩

/-- **THEOREM 3A.1e (Exact All-Prime Perfect `L` Global Contrast on `L × L`):**
Over ANY perfect rank-1 characteristic-`p` valued field `(L, v)` with `𝔪_L ⊆ wp(L)` and `π ≠ 0`
with `0 < addVal v π`, the global polynomial system `(X, Y, π X Y)` on ALL of `L × L` surjects
onto `(L / wp(L))³` (direct 3-line rescaling corollary of `perfect_L_polydisk_bilinear_surjective_all_primes`,
contrasting sharply with Section 2's global odd-prime obstruction `imperfect_odd_p_global_bilinear_hyperquadric`!). -/
theorem perfect_L_global_bilinear_surjective_all_primes
    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))
    (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    {π : L} (hπ_ne : π ≠ 0) (hπ_pos : 0 < addVal v π)
    (α β γ : L) :
    ∃ u w : L, ASEq p u α ∧ ASEq p w β ∧ ASEq p (π * (u * w)) γ := by
  obtain ⟨x, y, _, _, h1, h2, h3⟩ :=
    perfect_L_polydisk_bilinear_surjective_all_primes v p hHensel hπ_ne hπ_pos α β γ
  refine ⟨π⁻¹ ^ 2 * x, π⁻¹ ^ 2 * y, h1, h2, ?_⟩
  have heq : π * (π⁻¹ ^ 2 * x * (π⁻¹ ^ 2 * y)) = π⁻¹ ^ 3 * (x * y) := by
    field_simp [hπ_ne]
  rwa [heq]

end AllPrimePerfectContrast

/-! ## Section 2 (Target 3A.2): Global `K × K` Odd-Prime Hyperquadric, Char-2 Collapse, Same-Depth Rigidity, & Moving-Depth Phase Transition -/

section GlobalAndMovingBilinear

open MVLean.Research.LaurentDecidability.MovingAS
open MVLean.Research.LaurentDecidability.HeisenbergImperfectAS
open MVLean.Research.LaurentDecidability.KillHeisCollision

variable {p : ℕ} [Fact p.Prime]

/-- Local helper: for `w ∈ O_sub p`, `wp p w ∈ m_ideal p 1` (since `w₀^p - w₀ = 0` in `ZMod p`). -/
private lemma wp_mem_m_ideal_of_mem_O {w : K p} (hw : w ∈ O_sub p) : wp p w ∈ m_ideal p 1 := by
  rw [mem_m_ideal_iff_coeff_lt_zero]
  intro n hn
  have hn' : n < 0 ∨ n = 0 := by omega
  rcases hn' with hneg | rfl
  · exact (mem_O_sub_iff_coeff_neg_zero _).mp (sub_mem_O_sub (pow_p_mem_O_sub hw) hw) n hneg
  · exact coeff_zero_eq_zero_of_asZero_of_mem_O (sub_mem_O_sub (pow_p_mem_O_sub hw) hw) ⟨w, rfl⟩

/-- Local helper: if `w ∉ O_sub p`, then `w ≠ 0`, `w.order ≤ -1`, and `(wp p w).orderTop = wt (p * w.order)`. -/
private lemma orderTop_wp_of_not_mem_O {w : K p} (hw : w ∉ O_sub p) :
    w ≠ 0 ∧ w.order ≤ -1 ∧ (wp p w).orderTop = wt ((p : ℤ) * w.order) := by
  have hw_ne : w ≠ 0 := fun h0 => hw (h0 ▸ zero_mem_O_sub)
  have hw_neg : w.order ≤ -1 := by
    by_contra hge
    apply hw
    change wt 0 ≤ w.orderTop
    rw [orderTop_eq_wt_order hw_ne, wt_le_wt]; omega
  have hp1 : 1 < p := prime_one_lt (p := p)
  have hlt : (w ^ p).orderTop < w.orderTop := by
    rw [orderTop_pow_of_ne_zero hw_ne p, orderTop_eq_wt_order hw_ne, wt_lt_wt]; nlinarith
  have hwp : (wp p w).orderTop = wt ((p : ℤ) * w.order) := by
    rw [wp, sub_eq_add_neg,
      HahnSeries.orderTop_add_eq_left (by simpa [HahnSeries.orderTop_neg] using hlt),
      orderTop_pow_of_ne_zero hw_ne p]
  exact ⟨hw_ne, hw_neg, hwp⟩

/-- Local helper: `wp p (single (-1) c) = single (-p) c - single (-1) c`. -/
private lemma wp_single_neg1 (c : ZMod p) :
    wp p (HahnSeries.single (-1) c : K p) = HahnSeries.single (-(p : ℤ)) c - HahnSeries.single (-1) c := by
  dsimp [wp]
  have h := single_pow_p_pow (p := p) (-1) c 1
  simp only [pow_one] at h
  rw [h, show (p : ℤ) * (-1) = -(p : ℤ) by ring]

/-- Local helper: `ASEq p (single (-p^k) c) (single (-1) c)` for all `k : ℕ`. -/
private lemma asEq_single_neg_p_pow (c : ZMod p) (k : ℕ) :
    ASEq p (HahnSeries.single (-((p ^ k : ℕ) : ℤ)) c) (HahnSeries.single (-1) c) := by
  have h := asEq_pow_p_pow (p := p) (HahnSeries.single (-1) c : K p) k
  rw [single_pow_p_pow] at h
  simpa [mul_neg, mul_one] using h

/-- **THEOREM 3A.2a (Global `K × K` Odd-Prime Bilinear Hyperquadric — Zero Ball Restriction!):**
For **EVERY odd prime `p ≥ 3`** and **EVERY `a b c : ZMod p`** with `a ≠ 0` and `b ≠ 0`,
even over **ALL of `K × K`** (with zero valuation/polydisk restriction!), the pure-ring system
`(U, V, t U V)` cuts out the exact bilinear hyperquadric `c = a * b` on `(a t⁻², b t⁻², c t⁻³)`:
$$( \exists U, V \in \mathbb{F}_p((t)),\; U \equiv a t^{-2} \land V \equiv b t^{-2} \land t U V \equiv c t^{-3} \pmod{\wp} ) \iff c = a \cdot b.$$
(Note that at `p = 3`, `c t⁻³ ≡ c t⁻¹ mod ℘`; for `p ≥ 5`, `-3` is its own prime-to-`p` ray.) -/
theorem imperfect_odd_p_global_bilinear_hyperquadric (hp3 : 3 ≤ p)
    {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) (c : ZMod p) :
    (∃ U V : K p,
      ASEq p U (HahnSeries.single (-2) a) ∧
      ASEq p V (HahnSeries.single (-2) b) ∧
      ASEq p (HahnSeries.single 1 1 * (U * V)) (HahnSeries.single (-3) c)) ↔ c = a * b := by
  have hdich : ∀ (X : K p) (r : ZMod p), r ≠ 0 → ASEq p X (HahnSeries.single (-2) r) →
      (∃ m ∈ m_ideal p 1, X = HahnSeries.single (-2) r + m) ∨
      (X ≠ 0 ∧ X.order ≤ -(p : ℤ) ∧ (p : ℤ) ∣ X.order) := by
    intro X r hr ⟨w, hw⟩
    have hX : X = HahnSeries.single (-2) r + wp p w := by linear_combination -hw
    by_cases hwO : w ∈ O_sub p
    · exact Or.inl ⟨wp p w, wp_mem_m_ideal_of_mem_O hwO, hX⟩
    · obtain ⟨_, hw_neg, hwp_o⟩ := orderTop_wp_of_not_mem_O hwO
      have hlt_ord : (p : ℤ) * w.order + 1 ≤ -2 := by nlinarith
      have hXo : X.orderTop = wt ((p : ℤ) * w.order) := by
        rw [hX, add_comm]
        exact orderTop_add_eq_wt_of_lt hwp_o (by rw [orderTop_single_wt hr, wt_le_wt]; exact hlt_ord)
      obtain ⟨hX_ne, hX_ord⟩ := order_eq_of_orderTop_eq_wt hXo
      exact Or.inr ⟨hX_ne, by rw [hX_ord]; nlinarith, by rw [hX_ord]; exact dvd_mul_right _ _⟩
  have hsingle_ord : ∀ (r : ZMod p) (m : K p), r ≠ 0 → m ∈ m_ideal p 1 →
      (HahnSeries.single (-2) r + m).orderTop = wt (-2) := fun r m hr hm =>
    orderTop_add_eq_wt_of_lt (orderTop_single_wt hr) ((wt_le_wt.mpr (by norm_num)).trans hm)
  have hnot_dvd1 : ¬ (p : ℤ) ∣ (1 : ℤ) := by exact_mod_cast (Fact.out : p.Prime).not_dvd_one
  constructor
  · rintro ⟨U, V, hU, hV, hUV⟩
    have ht_o : (HahnSeries.single 1 (1 : ZMod p) : K p).orderTop = wt 1 :=
      orderTop_single_wt one_ne_zero
    have hc_le : wt (-3) ≤ (HahnSeries.single (-3) c : K p).orderTop := by
      by_cases hc0 : c = 0
      · subst hc0; simp [HahnSeries.orderTop_zero]
      · rw [orderTop_single_wt hc0]
    rcases hdich U a ha hU with ⟨m₁, hm₁, hU_eq⟩ | ⟨hU_ne, hU_le, hU_dvd⟩
    · rcases hdich V b hb hV with ⟨m₂, hm₂, hV_eq⟩ | ⟨hV_ne, hV_le, hV_dvd⟩
      · -- Both `U = a t⁻² + m₁` and `V = b t⁻² + m₂`: check `t U V - c t⁻³ = (a b - c) t⁻³ + R` (`R ∈ 𝒪`)!
        let R : K p := HahnSeries.single (-1) a * m₂ + HahnSeries.single (-1) b * m₁ +
          HahnSeries.single 1 1 * (m₁ * m₂)
        have hR_O : R ∈ O_sub p := by
          have h1 : HahnSeries.single (-1) a * m₂ ∈ O_sub p := by
            change wt 0 ≤ _
            exact (wt_le_wt.mpr (by norm_num)).trans (wt_le_orderTop_mul (wt_le_orderTop_single (-1) a) hm₂)
          have h2 : HahnSeries.single (-1) b * m₁ ∈ O_sub p := by
            change wt 0 ≤ _
            exact (wt_le_wt.mpr (by norm_num)).trans (wt_le_orderTop_mul (wt_le_orderTop_single (-1) b) hm₁)
          have h3 : HahnSeries.single 1 (1 : ZMod p) * (m₁ * m₂) ∈ O_sub p := by
            change wt 0 ≤ _
            exact (wt_le_wt.mpr (by norm_num)).trans (wt_le_orderTop_mul ht_o.ge (mul_mem_m_ideal hm₁ hm₂))
          exact add_mem_O_sub (add_mem_O_sub h1 h2) h3
        have hdiff_eq : HahnSeries.single 1 1 * (U * V) - HahnSeries.single (-3) c =
            HahnSeries.single (-3) (a * b - c) + R := by
          rw [hU_eq, hV_eq]
          dsimp only [R]
          have h1 : HahnSeries.single 1 (1 : ZMod p) *
              ((HahnSeries.single (-2) a + m₁) * (HahnSeries.single (-2) b + m₂)) =
              HahnSeries.single (-3) (a * b) +
              (HahnSeries.single (-1) a * m₂ + HahnSeries.single (-1) b * m₁ +
                HahnSeries.single 1 1 * (m₁ * m₂)) := by
            have ha1 : (HahnSeries.single 1 (1 : ZMod p) : K p) * HahnSeries.single (-2) a =
                HahnSeries.single (-1) a := by rw [HahnSeries.single_mul_single, one_mul]; norm_num
            have hb1 : (HahnSeries.single 1 (1 : ZMod p) : K p) * HahnSeries.single (-2) b =
                HahnSeries.single (-1) b := by rw [HahnSeries.single_mul_single, one_mul]; norm_num
            have hab : (HahnSeries.single 1 (1 : ZMod p) : K p) *
                (HahnSeries.single (-2) a * HahnSeries.single (-2) b) =
                HahnSeries.single (-3) (a * b) := by
              rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul]; norm_num
            calc HahnSeries.single 1 (1 : ZMod p) *
                  ((HahnSeries.single (-2) a + m₁) * (HahnSeries.single (-2) b + m₂))
                = HahnSeries.single 1 1 * (HahnSeries.single (-2) a * HahnSeries.single (-2) b) +
                  ((HahnSeries.single 1 1 * HahnSeries.single (-2) a) * m₂ +
                   (HahnSeries.single 1 1 * HahnSeries.single (-2) b) * m₁ +
                   HahnSeries.single 1 1 * (m₁ * m₂)) := by ring
              _ = _ := by rw [hab, ha1, hb1]
          rw [h1, single_sub']; ring
        have hAS : ASZero p (HahnSeries.single (-3) (a * b - c) + R) := by
          rwa [← hdiff_eq]
        by_contra hne_c
        have hd_ne : a * b - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hne_c)
        by_cases hp_eq3 : p = 3
        · subst hp_eq3
          have hred : ASEq 3 (HahnSeries.single (-3) (a * b - c)) (HahnSeries.single (-1) (a * b - c)) := by
            simpa using asEq_single_neg_p_pow (p := 3) (a * b - c) 1
          have hAS1 : ASZero 3 (HahnSeries.single (-1) (a * b - c) + R) := by
            have hrew : HahnSeries.single (-1) (a * b - c) + R =
                (HahnSeries.single (-3) (a * b - c) + R) -
                (HahnSeries.single (-3) (a * b - c) - HahnSeries.single (-1) (a * b - c)) := by ring
            rw [hrew]; exact asZero_sub hAS hred
          have ho1 : (HahnSeries.single (-1) (a * b - c) + R).orderTop = wt (-1) :=
            orderTop_add_eq_wt_of_lt (orderTop_single_wt hd_ne) hR_O
          obtain ⟨hne1, hord1⟩ := order_eq_of_orderTop_eq_wt ho1
          exact not_asZero_of_order_neg_not_dvd hne1 (by rw [hord1]; norm_num)
            (by rw [hord1, dvd_neg]; exact hnot_dvd1) hAS1
        · have hnd3 : ¬ (p : ℤ) ∣ (-3 : ℤ) := by
            rw [dvd_neg]
            intro h
            have hdvd : p ∣ 3 := Int.ofNat_dvd.mp h
            have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
            omega
          have ho3 : (HahnSeries.single (-3) (a * b - c) + R).orderTop = wt (-3) :=
            orderTop_add_eq_wt_of_lt (orderTop_single_wt hd_ne) ((wt_le_wt.mpr (by norm_num)).trans hR_O)
          obtain ⟨hne3, hord3⟩ := order_eq_of_orderTop_eq_wt ho3
          exact not_asZero_of_order_neg_not_dvd hne3 (by rw [hord3]; norm_num) (by rw [hord3]; exact hnd3) hAS
      · -- `U.order = -2`, `p ∣ V.order ≤ -p`: `order(t U V) = V.order - 1 ≤ -4 < -3`, `¬ p ∣ (V.order - 1)`!
        exfalso
        have hUo : U.orderTop = wt (-2) := by rw [hU_eq]; exact hsingle_ord a m₁ ha hm₁
        have hprod_o : (HahnSeries.single 1 1 * (U * V)).orderTop = wt (V.order - 1) := by
          rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, ht_o, hUo, orderTop_eq_wt_order hV_ne,
            ← wt_add, ← wt_add]; congr 1; ring
        have hdiff_o : (HahnSeries.single 1 1 * (U * V) - HahnSeries.single (-3) c).orderTop = wt (V.order - 1) :=
          orderTop_sub_eq_wt_of_lt hprod_o ((wt_le_wt.mpr (by omega)).trans hc_le)
        obtain ⟨hne, hord⟩ := order_eq_of_orderTop_eq_wt hdiff_o
        have hnd : ¬ (p : ℤ) ∣ (V.order - 1) := by
          intro h
          have : (p : ℤ) ∣ (1 : ℤ) := by
            have heq : (1 : ℤ) = V.order - (V.order - 1) := by ring
            rw [heq]; exact dvd_sub hV_dvd h
          exact hnot_dvd1 this
        exact not_asZero_of_order_neg_not_dvd hne (by rw [hord]; omega) (by rw [hord]; exact hnd) hUV
    · rcases hdich V b hb hV with ⟨m₂, hm₂, hV_eq⟩ | ⟨hV_ne, hV_le, hV_dvd⟩
      · -- `p ∣ U.order ≤ -p`, `V.order = -2`: `order(t U V) = U.order - 1 ≤ -4 < -3`!
        exfalso
        have hVo : V.orderTop = wt (-2) := by rw [hV_eq]; exact hsingle_ord b m₂ hb hm₂
        have hprod_o : (HahnSeries.single 1 1 * (U * V)).orderTop = wt (U.order - 1) := by
          rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, ht_o, orderTop_eq_wt_order hU_ne, hVo,
            ← wt_add, ← wt_add]; congr 1; ring
        have hdiff_o : (HahnSeries.single 1 1 * (U * V) - HahnSeries.single (-3) c).orderTop = wt (U.order - 1) :=
          orderTop_sub_eq_wt_of_lt hprod_o ((wt_le_wt.mpr (by omega)).trans hc_le)
        obtain ⟨hne, hord⟩ := order_eq_of_orderTop_eq_wt hdiff_o
        have hnd : ¬ (p : ℤ) ∣ (U.order - 1) := by
          intro h
          have : (p : ℤ) ∣ (1 : ℤ) := by
            have heq : (1 : ℤ) = U.order - (U.order - 1) := by ring
            rw [heq]; exact dvd_sub hU_dvd h
          exact hnot_dvd1 this
        exact not_asZero_of_order_neg_not_dvd hne (by rw [hord]; omega) (by rw [hord]; exact hnd) hUV
      · -- `p ∣ U.order ≤ -p` and `p ∣ V.order ≤ -p`: `order(t U V) = 1 + U.order + V.order ≤ -5 < -3`!
        exfalso
        have hprod_o : (HahnSeries.single 1 1 * (U * V)).orderTop = wt (1 + U.order + V.order) := by
          rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, ht_o, orderTop_eq_wt_order hU_ne,
            orderTop_eq_wt_order hV_ne, ← wt_add, ← wt_add]; congr 1; ring
        have hdiff_o : (HahnSeries.single 1 1 * (U * V) - HahnSeries.single (-3) c).orderTop =
            wt (1 + U.order + V.order) :=
          orderTop_sub_eq_wt_of_lt hprod_o ((wt_le_wt.mpr (by omega)).trans hc_le)
        obtain ⟨hne, hord⟩ := order_eq_of_orderTop_eq_wt hdiff_o
        have hnd : ¬ (p : ℤ) ∣ (1 + U.order + V.order) := by
          intro h
          have : (p : ℤ) ∣ (1 : ℤ) := by
            have heq : (1 : ℤ) = (1 + U.order + V.order) - (U.order + V.order) := by ring
            rw [heq]; exact dvd_sub h (dvd_add hU_dvd hV_dvd)
          exact hnot_dvd1 this
        exact not_asZero_of_order_neg_not_dvd hne (by rw [hord]; omega) (by rw [hord]; exact hnd) hUV
  · rintro rfl
    refine ⟨HahnSeries.single (-2) a, HahnSeries.single (-2) b, asEq_refl _, asEq_refl _, ?_⟩
    rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul]; norm_num
    exact asEq_refl _

/-- Corollary: over `𝔽_p((t))` for every odd prime `p ≥ 3`, `(X, Y, t X Y)` does NOT surject
onto `(K / ℘(K))³` even globally on all of `K × K` (missing `(t⁻², t⁻², 0)`), contrasting sharply
with `perfect_L_global_bilinear_surjective_all_primes`! -/
theorem imperfect_odd_p_global_bilinear_non_surjective (hp3 : 3 ≤ p) :
    ¬ ∃ U V : K p,
      ASEq p U (HahnSeries.single (-2) 1) ∧
      ASEq p V (HahnSeries.single (-2) 1) ∧
      ASEq p (HahnSeries.single 1 1 * (U * V)) 0 := by
  intro hex
  have h0 : (0 : K p) = HahnSeries.single (-3) 0 := by simp
  rw [h0] at hex
  have hc := (imperfect_odd_p_global_bilinear_hyperquadric (p := p) hp3 one_ne_zero one_ne_zero 0).mp hex
  rw [mul_one] at hc
  exact zero_ne_one hc

/-- **THEOREM 3A.2b (Sharp Characteristic-2 Global Collapse Contrast):**
In characteristic `p = 2`, the global parity obstruction vanishes: `U = t⁻⁶, V = t⁻³ + t⁴`
witnesses `U ≡ t⁻³, V ≡ t⁻³, t U V ≡ 0 (mod ℘)` globally in `K 2 = 𝔽_2((t))`! -/
theorem imperfect_char2_global_bilinear_collapse :
    ∃ U V : K 2,
      ASEq 2 U (HahnSeries.single (-3) 1) ∧
      ASEq 2 V (HahnSeries.single (-3) 1) ∧
      ASEq 2 (HahnSeries.single 1 1 * (U * V)) 0 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨HahnSeries.single (-6) 1, HahnSeries.single (-3) 1 + HahnSeries.single 4 1, ?_, ?_, ?_⟩
  · have h := asEq_pow_p (p := 2) (HahnSeries.single (-3) (1 : ZMod 2) : K 2)
    have hpow : (HahnSeries.single (-3) (1 : ZMod 2) : K 2) ^ 2 = HahnSeries.single (-6) 1 := by
      have h1 := single_pow_p_pow (p := 2) (-3) (1 : ZMod 2) 1
      rw [pow_one, show ((2 : ℕ) : ℤ) * (-3) = -6 by norm_num] at h1
      exact h1
    rwa [hpow] at h
  · change ASZero 2 (HahnSeries.single (-3) 1 + HahnSeries.single 4 1 - HahnSeries.single (-3) 1)
    rw [add_sub_cancel_left]
    exact asZero_of_mem_m (single_mem_m_ideal (p := 2) 1 (by norm_num))
  · change ASZero 2 (HahnSeries.single 1 1 * (HahnSeries.single (-6) 1 *
      (HahnSeries.single (-3) 1 + HahnSeries.single 4 1)) - 0)
    have hm1 : (HahnSeries.single 1 (1 : ZMod 2) : K 2) *
        (HahnSeries.single (-6) 1 * (HahnSeries.single (-3) 1 + HahnSeries.single 4 1)) =
        HahnSeries.single (-8) 1 + HahnSeries.single (-1) 1 := by
      simp only [mul_add, HahnSeries.single_mul_single, one_mul]
      norm_num
    rw [sub_zero, hm1]
    have h8 : ASEq 2 (HahnSeries.single (-8) (1 : ZMod 2)) (HahnSeries.single (-1) 1) := by
      simpa using asEq_single_neg_p_pow (p := 2) 1 3
    have h2z : (2 : K 2) = 0 := CharP.cast_eq_zero (K 2) 2
    have heq : (HahnSeries.single (-8) (1 : ZMod 2) : K 2) + HahnSeries.single (-1) 1 =
        HahnSeries.single (-8) 1 - HahnSeries.single (-1) 1 := by
      linear_combination HahnSeries.single (-1) (1 : ZMod 2) * h2z
    rw [heq]; exact h8

/-- **THEOREM 3A.2c (Exact Same-Depth Rigidity of Moving-Depth Bilinear Hyperquadrics — ALL Primes `p ≥ 2`):**
For EVERY prime `p ≥ 2`, EVERY multiplier `c_M : K p`, EVERY depth `d : ℕ`, EVERY pair `y₁, y₂ : K p`
of the same pole depth `v(y₁) = v(y₂) = -d`, and EVERY triple `(α, β, γ) ∈ (K p)³`, the exact joint
solvability of `(y X, y Z, c_M y² X Z) ≡ (α, β, γ) mod ℘` on `𝔪 × 𝔪` is **100% identical** for `y₁` and `y₂`
(proved via the unit bijection `(x', z') = (y₁ y₂⁻¹ x, y₁ y₂⁻¹ z)` on `𝔪 × 𝔪`, i.e., `(U, V) = (y X, y Z)`). -/
theorem moving_bilinear_same_depth_rigidity {d : ℕ} {y₁ y₂ : K p} (c_M α β γ : K p)
    (hy₁ : y₁.orderTop = wt (-(d : ℤ))) (hy₂ : y₂.orderTop = wt (-(d : ℤ))) :
    (∃ x z : K p, x ∈ m_ideal p 1 ∧ z ∈ m_ideal p 1 ∧
      ASEq p (y₁ * x) α ∧ ASEq p (y₁ * z) β ∧ ASEq p (c_M * y₁ ^ 2 * (x * z)) γ) ↔
    (∃ x z : K p, x ∈ m_ideal p 1 ∧ z ∈ m_ideal p 1 ∧
      ASEq p (y₂ * x) α ∧ ASEq p (y₂ * z) β ∧ ASEq p (c_M * y₂ ^ 2 * (x * z)) γ) := by
  have hdir : ∀ (a b : K p), a.orderTop = wt (-(d : ℤ)) → b.orderTop = wt (-(d : ℤ)) →
      (∃ x z : K p, x ∈ m_ideal p 1 ∧ z ∈ m_ideal p 1 ∧
        ASEq p (a * x) α ∧ ASEq p (a * z) β ∧ ASEq p (c_M * a ^ 2 * (x * z)) γ) →
      (∃ x z : K p, x ∈ m_ideal p 1 ∧ z ∈ m_ideal p 1 ∧
        ASEq p (b * x) α ∧ ASEq p (b * z) β ∧ ASEq p (c_M * b ^ 2 * (x * z)) γ) := by
    intro a b ha hb ⟨x, z, hx, hz, h1, h2, h3⟩
    obtain ⟨hb_ne, hb_ord⟩ := order_eq_of_orderTop_eq_wt hb
    let u : K p := a * b⁻¹
    have hu_O : u ∈ O_sub p := by
      change wt 0 ≤ (a * b⁻¹).orderTop
      rw [HahnSeries.orderTop_mul, ha, orderTop_inv_eq hb_ne, hb_ord, neg_neg, ← wt_add, neg_add_cancel]
    refine ⟨u * x, u * z, mul_O_mem_m_ideal hu_O hx, mul_O_mem_m_ideal hu_O hz, ?_, ?_, ?_⟩
    · have h : b * (u * x) = a * x := by
        dsimp only [u]; calc b * (a * b⁻¹ * x) = (b * b⁻¹) * (a * x) := by ring
          _ = a * x := by rw [mul_inv_cancel₀ hb_ne, one_mul]
      rwa [h]
    · have h : b * (u * z) = a * z := by
        dsimp only [u]; calc b * (a * b⁻¹ * z) = (b * b⁻¹) * (a * z) := by ring
          _ = a * z := by rw [mul_inv_cancel₀ hb_ne, one_mul]
      rwa [h]
    · have h : c_M * b ^ 2 * (u * x * (u * z)) = c_M * a ^ 2 * (x * z) := by
        dsimp only [u]
        calc c_M * b ^ 2 * (a * b⁻¹ * x * (a * b⁻¹ * z))
            = c_M * ((b * b⁻¹) ^ 2) * a ^ 2 * (x * z) := by ring
          _ = c_M * a ^ 2 * (x * z) := by rw [mul_inv_cancel₀ hb_ne, one_pow, mul_one]
      rwa [h]
  exact ⟨hdir y₁ y₂ hy₁ hy₂, hdir y₂ y₁ hy₂ hy₁⟩

/-- **Corollary (`moving_bilinear_H_S4_S3_S2_indistinguishable`):**
At EVERY scale `k : ℕ`, the moving-depth bilinear hyperquadric `(y X, y Z, c_M y² X Z)` on `𝔪 × 𝔪`
cannot distinguish `H = t^{-p^k}` from odd-`p` `S₄ = t^{-p^k} + t^{-p^{k-1}}`, char-2 proper
`char2ProperS4 k` (`k ≥ 2`), `S₃ = (1 + t^{p^r}) t^{-p^k}`, or any other pole of depth `p^k`! -/
theorem moving_bilinear_H_S4_S3_S2_indistinguishable (k : ℕ) (c_M α β γ : K p)
    {y_spoof : K p} (hy_spoof : y_spoof.orderTop = wt (-((p ^ k : ℕ) : ℤ))) :
    (∃ x z : K p, x ∈ m_ideal p 1 ∧ z ∈ m_ideal p 1 ∧
      ASEq p (HahnSeries.single (-((p ^ k : ℕ) : ℤ)) 1 * x) α ∧
      ASEq p (HahnSeries.single (-((p ^ k : ℕ) : ℤ)) 1 * z) β ∧
      ASEq p (c_M * (HahnSeries.single (-((p ^ k : ℕ) : ℤ)) 1) ^ 2 * (x * z)) γ) ↔
    (∃ x z : K p, x ∈ m_ideal p 1 ∧ z ∈ m_ideal p 1 ∧
      ASEq p (y_spoof * x) α ∧ ASEq p (y_spoof * z) β ∧ ASEq p (c_M * y_spoof ^ 2 * (x * z)) γ) :=
  moving_bilinear_same_depth_rigidity c_M α β γ (orderTop_single_wt one_ne_zero) hy_spoof

/-- **THEOREM 3A.2d (Sharp Moving-Depth Phase Transition — Rigid Regime, Odd `p ≥ 3`, `2 ≤ d ≤ p`):**
For EVERY odd prime `p ≥ 3`, EVERY `y : K p` of pole depth `d` with `2 ≤ d ≤ p`, and ALL `a b c : ZMod p`,
`(y X, y Z, t y² X Z)` on `𝔪 × 𝔪` STILL cuts out the exact rigid bilinear hyperquadric `c = a * b`! -/
theorem moving_bilinear_rigid_odd_p_le_p (hp3 : 3 ≤ p) {d : ℕ} (hd2 : 2 ≤ d) (hdp : d ≤ p)
    {y : K p} (hy : y.orderTop = wt (-(d : ℤ))) (a b c : ZMod p) :
    (∃ x z : K p, x ∈ m_ideal p 1 ∧ z ∈ m_ideal p 1 ∧
      ASEq p (y * x) (HahnSeries.single (-1) a) ∧
      ASEq p (y * z) (HahnSeries.single (-1) b) ∧
      ASEq p (HahnSeries.single 1 1 * y ^ 2 * (x * z)) (HahnSeries.single (-1) c)) ↔ c = a * b := by
  rw [moving_bilinear_same_depth_rigidity _ _ _ _ hy (orderTop_single_wt (a := -(d : ℤ)) one_ne_zero)]
  have hsingle_ord : ∀ (X : K p) (r : ZMod p),
      wt (-(d - 1 : ℤ)) ≤ X.orderTop → ASEq p X (HahnSeries.single (-1) r) →
      ∃ m ∈ m_ideal p 1, X = HahnSeries.single (-1) r + m := by
    intro X r hX_bd ⟨w, hw⟩
    have hX_eq : X = HahnSeries.single (-1) r + wp p w := by linear_combination -hw
    by_cases hwO : w ∈ O_sub p
    · exact ⟨wp p w, wp_mem_m_ideal_of_mem_O hwO, hX_eq⟩
    · exfalso
      obtain ⟨_, hw_neg, hwp_o⟩ := orderTop_wp_of_not_mem_O hwO
      have hr_ge : wt (-1) ≤ (HahnSeries.single (-1) r : K p).orderTop := by
        by_cases hr0 : r = 0
        · subst hr0; simp [HahnSeries.orderTop_zero]
        · rw [orderTop_single_wt hr0]
      have hXo : X.orderTop = wt ((p : ℤ) * w.order) := by
        rw [hX_eq, add_comm]
        exact orderTop_add_eq_wt_of_lt hwp_o ((wt_le_wt.mpr (by nlinarith)).trans hr_ge)
      rw [hXo, wt_le_wt] at hX_bd
      have hpz : (d : ℤ) ≤ (p : ℤ) := by exact_mod_cast hdp
      nlinarith
  constructor
  · rintro ⟨x, z, hx, hz, h1, h2, h3⟩
    set yd : K p := HahnSeries.single (-(d : ℤ)) 1
    have hyd_o : yd.orderTop = wt (-(d : ℤ)) := orderTop_single_wt one_ne_zero
    have hUx_bd : wt (-(d - 1 : ℤ)) ≤ (yd * x).orderTop := by
      have h := wt_le_orderTop_mul hyd_o.ge hx
      exact (wt_le_wt.mpr (by omega)).trans h
    have hVz_bd : wt (-(d - 1 : ℤ)) ≤ (yd * z).orderTop := by
      have h := wt_le_orderTop_mul hyd_o.ge hz
      exact (wt_le_wt.mpr (by omega)).trans h
    obtain ⟨m₁, hm₁, hU_eq⟩ := hsingle_ord (yd * x) a hUx_bd h1
    obtain ⟨m₂, hm₂, hV_eq⟩ := hsingle_ord (yd * z) b hVz_bd h2
    have hprod : HahnSeries.single 1 1 * yd ^ 2 * (x * z) =
        HahnSeries.single (-1) (a * b) +
        (HahnSeries.single 0 a * m₂ + HahnSeries.single 0 b * m₁ + HahnSeries.single 1 1 * (m₁ * m₂)) := by
      have hrew : HahnSeries.single 1 1 * yd ^ 2 * (x * z) =
          HahnSeries.single 1 1 * ((yd * x) * (yd * z)) := by ring
      rw [hrew, hU_eq, hV_eq]
      have ha0 : (HahnSeries.single 1 (1 : ZMod p) : K p) * HahnSeries.single (-1) a =
          HahnSeries.single 0 a := by rw [HahnSeries.single_mul_single, one_mul]; norm_num
      have hb0 : (HahnSeries.single 1 (1 : ZMod p) : K p) * HahnSeries.single (-1) b =
          HahnSeries.single 0 b := by rw [HahnSeries.single_mul_single, one_mul]; norm_num
      have hab : (HahnSeries.single 1 (1 : ZMod p) : K p) *
          (HahnSeries.single (-1) a * HahnSeries.single (-1) b) =
          HahnSeries.single (-1) (a * b) := by
        rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul]; norm_num
      calc HahnSeries.single 1 (1 : ZMod p) * ((HahnSeries.single (-1) a + m₁) * (HahnSeries.single (-1) b + m₂))
          = HahnSeries.single 1 1 * (HahnSeries.single (-1) a * HahnSeries.single (-1) b) +
            ((HahnSeries.single 1 1 * HahnSeries.single (-1) a) * m₂ +
             (HahnSeries.single 1 1 * HahnSeries.single (-1) b) * m₁ +
             HahnSeries.single 1 1 * (m₁ * m₂)) := by ring
        _ = _ := by rw [hab, ha0, hb0]
    have hR_m : HahnSeries.single 0 a * m₂ + HahnSeries.single 0 b * m₁ +
        HahnSeries.single 1 1 * (m₁ * m₂) ∈ m_ideal p 1 := by
      refine add_mem_m_ideal (add_mem_m_ideal ?_ ?_) ?_
      · exact mul_O_mem_m_ideal (by simpa [HahnSeries.C_apply] using C_mem_O_sub a) hm₂
      · exact mul_O_mem_m_ideal (by simpa [HahnSeries.C_apply] using C_mem_O_sub b) hm₁
      · exact mul_O_mem_m_ideal (m_ideal_subset_O_sub 1 (single_mem_m_ideal 1 (by norm_num)))
          (m_ideal_mono (by norm_num) (mul_mem_m_ideal hm₁ hm₂))
    rw [hprod] at h3
    have hlt_lhs : ∀ n : ℤ, n < -1 →
        (HahnSeries.single (-1) (a * b) +
          (HahnSeries.single 0 a * m₂ + HahnSeries.single 0 b * m₁ + HahnSeries.single 1 1 * (m₁ * m₂))).coeff n = 0 := by
      intro n hn
      rw [HahnSeries.coeff_add, HahnSeries.coeff_single, ite_eq_right (by omega : n ≠ -1), zero_add]
      exact (mem_m_ideal_iff_coeff_lt_zero 1 _).mp hR_m n (by omega)
    have hlt_rhs : ∀ n : ℤ, n < -1 → (HahnSeries.single (-1) c : K p).coeff n = 0 := by
      intro n hn; rw [HahnSeries.coeff_single, ite_eq_right (by omega : n ≠ -1)]
    have hEq := (laurent_coeff_neg1_and_zero_eq_of_asEq hlt_lhs hlt_rhs h3).1
    rw [HahnSeries.coeff_add, HahnSeries.coeff_single_same,
      (mem_m_ideal_iff_coeff_lt_zero 1 _).mp hR_m (-1) (by norm_num), add_zero,
      HahnSeries.coeff_single_same] at hEq
    exact hEq.symm
  · rintro rfl
    refine ⟨HahnSeries.single ((d - 1 : ℕ) : ℤ) a, HahnSeries.single ((d - 1 : ℕ) : ℤ) b,
      single_mem_m_ideal a (by omega), single_mem_m_ideal b (by omega), ?_, ?_, ?_⟩
    · rw [HahnSeries.single_mul_single, one_mul, show -(d : ℤ) + ((d - 1 : ℕ) : ℤ) = -1 by omega]
      exact asEq_refl _
    · rw [HahnSeries.single_mul_single, one_mul, show -(d : ℤ) + ((d - 1 : ℕ) : ℤ) = -1 by omega]
      exact asEq_refl _
    · rw [sq, HahnSeries.single_mul_single, HahnSeries.single_mul_single, HahnSeries.single_mul_single,
        HahnSeries.single_mul_single, one_mul, one_mul, one_mul,
        show (1 : ℤ) + (-(d : ℤ) + -(d : ℤ)) + (((d - 1 : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ)) = -1 by omega]
      exact asEq_refl _

/-- **THEOREM 3A.2e (Sharp Moving-Depth Phase Transition — Rigid Regime, Char `p = 2`, `2 ≤ d ≤ 4`):**
In characteristic `p = 2`, for EVERY `y : K 2` of pole depth `d` with `2 ≤ d ≤ 4` (including
`H(4) = t⁻⁴` and `char2ProperS4 2 = t⁻⁴ + t⁻² + t⁻¹`!), `(y X, y Z, t y² X Z)` on `𝔪 × 𝔪`
STILL cuts out the exact rigid bilinear hyperquadric `c = a * b`! -/
theorem moving_bilinear_rigid_char2_le_4 {d : ℕ} (hd2 : 2 ≤ d) (hd4 : d ≤ 4)
    {y : K 2} (hy : y.orderTop = wt (-(d : ℤ))) (a b c : ZMod 2) :
    (∃ x z : K 2, x ∈ m_ideal 2 1 ∧ z ∈ m_ideal 2 1 ∧
      ASEq 2 (y * x) (HahnSeries.single (-1) a) ∧
      ASEq 2 (y * z) (HahnSeries.single (-1) b) ∧
      ASEq 2 (HahnSeries.single 1 1 * y ^ 2 * (x * z)) (HahnSeries.single (-1) c)) ↔ c = a * b := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h2z : (2 : K 2) = 0 := CharP.cast_eq_zero (K 2) 2
  rw [moving_bilinear_same_depth_rigidity _ _ _ _ hy (orderTop_single_wt (a := -(d : ℤ)) one_ne_zero)]
  have hdecomp : ∀ (X : K 2) (r : ZMod 2),
      wt (-3) ≤ X.orderTop → ASEq 2 X (HahnSeries.single (-1) r) →
      ∃ (u : ZMod 2) (m : K 2), m ∈ m_ideal 2 1 ∧
        X = HahnSeries.single (-2) u + HahnSeries.single (-1) (r + u) + m := by
    intro X r hX_bd ⟨w, hw⟩
    have hX_eq : X = HahnSeries.single (-1) r + wp 2 w := by linear_combination -hw
    have hw_ge : wt (-1) ≤ w.orderTop := by
      by_contra hlt
      have hw_ne : w ≠ 0 := fun h0 => hlt (h0 ▸ by simp [HahnSeries.orderTop_zero])
      rw [orderTop_eq_wt_order hw_ne, wt_le_wt] at hlt
      have hwo_le : w.order ≤ -2 := by omega
      have hwp_o : (wp 2 w).orderTop = wt (2 * w.order) := by
        have h := (orderTop_wp_of_not_mem_O (p := 2) (w := w) (by
          intro hO; change wt 0 ≤ w.orderTop at hO; rw [orderTop_eq_wt_order hw_ne, wt_le_wt] at hO; omega)).2.2
        simpa using h
      have hr_ge : wt (-1) ≤ (HahnSeries.single (-1) r : K 2).orderTop := by
        by_cases hr0 : r = 0
        · subst hr0; simp [HahnSeries.orderTop_zero]
        · rw [orderTop_single_wt hr0]
      have hXo : X.orderTop = wt (2 * w.order) := by
        rw [hX_eq, add_comm]
        exact orderTop_add_eq_wt_of_lt hwp_o ((wt_le_wt.mpr (by omega)).trans hr_ge)
      rw [hXo, wt_le_wt] at hX_bd; omega
    set u : ZMod 2 := w.coeff (-1)
    set w₀ : K 2 := w - HahnSeries.single (-1) u
    have hw₀_O : w₀ ∈ O_sub 2 := by
      rw [mem_O_sub_iff_coeff_neg_zero]
      intro n hn
      dsimp only [w₀]; rw [HahnSeries.coeff_sub, HahnSeries.coeff_single]
      by_cases hn1 : n = -1
      · subst hn1; simp [u]
      · rw [ite_eq_right hn1, sub_zero]
        exact coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (wt_lt_wt.mpr (by omega)) hw_ge)
    refine ⟨u, wp 2 w₀, wp_mem_m_ideal_of_mem_O hw₀_O, ?_⟩
    have hw_split : w = HahnSeries.single (-1) u + w₀ := by dsimp only [w₀]; ring
    have hadd_neg : HahnSeries.single (-1) r + (HahnSeries.single (-2) u - HahnSeries.single (-1) u) =
        HahnSeries.single (-2) u + HahnSeries.single (-1) (r + u) := by
      rw [single_add']
      have h2s : (2 : K 2) * HahnSeries.single (-1) u = 0 := by rw [h2z, zero_mul]
      linear_combination -h2s
    have hwp2 : wp 2 (HahnSeries.single (-1) u) = HahnSeries.single (-2) u - HahnSeries.single (-1) u := by
      simpa using wp_single_neg1 (p := 2) u
    rw [hX_eq, hw_split, wp_add, hwp2, ← add_assoc, hadd_neg]
  constructor
  · rintro ⟨x, z, hx, hz, h1, h2, h3⟩
    set yd : K 2 := HahnSeries.single (-(d : ℤ)) 1
    have hyd_o : yd.orderTop = wt (-(d : ℤ)) := orderTop_single_wt one_ne_zero
    have hUx_bd : wt (-3) ≤ (yd * x).orderTop :=
      (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hyd_o.ge hx)
    have hVz_bd : wt (-3) ≤ (yd * z).orderTop :=
      (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hyd_o.ge hz)
    obtain ⟨u₁, m₁, hm₁, hU_eq⟩ := hdecomp (yd * x) a hUx_bd h1
    obtain ⟨v₁, m₂, hm₂, hV_eq⟩ := hdecomp (yd * z) b hVz_bd h2
    have hrew_prod : HahnSeries.single 1 1 * yd ^ 2 * (x * z) =
        HahnSeries.single 1 1 * ((yd * x) * (yd * z)) := by ring
    rw [hrew_prod] at h3
    -- First show `u₁ * v₁ = 0` via the `-3` ray invariant (no terms below `-3`)!
    have hU_ge2 : wt (-2) ≤ (yd * x).orderTop := by
      rw [hU_eq]
      exact wt_le_orderTop_add_same
        (wt_le_orderTop_add_same (wt_le_orderTop_single (-2) u₁)
          ((wt_le_wt.mpr (by norm_num)).trans (wt_le_orderTop_single (-1) (a + u₁))))
        ((wt_le_wt.mpr (by norm_num)).trans hm₁)
    have hV_ge2 : wt (-2) ≤ (yd * z).orderTop := by
      rw [hV_eq]
      exact wt_le_orderTop_add_same
        (wt_le_orderTop_add_same (wt_le_orderTop_single (-2) v₁)
          ((wt_le_wt.mpr (by norm_num)).trans (wt_le_orderTop_single (-1) (b + v₁))))
        ((wt_le_wt.mpr (by norm_num)).trans hm₂)
    have htUV_ge3 : wt (-3) ≤ (HahnSeries.single 1 1 * ((yd * x) * (yd * z))).orderTop := by
      have h := wt_le_orderTop_mul (orderTop_single_wt (a := (1 : ℤ)) one_ne_zero).ge (wt_le_orderTop_mul hU_ge2 hV_ge2)
      exact (wt_le_wt.mpr (by norm_num)).trans h
    have huv0 : u₁ * v₁ = 0 := by
      have hlt_lhs : ∀ k : ℕ, 1 ≤ k →
          (HahnSeries.single 1 1 * ((yd * x) * (yd * z))).coeff (-((3 * 2 ^ k : ℕ) : ℤ)) = 0 := by
        intro k hk
        apply coeff_eq_zero_of_lt_orderTop
        refine lt_of_lt_of_le (wt_lt_wt.mpr ?_) htUV_ge3
        have h2k : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
        have : (6 : ℤ) ≤ ((3 * 2 ^ k : ℕ) : ℤ) := by exact_mod_cast (by omega : 6 ≤ 3 * 2 ^ k)
        linarith
      have hlt_rhs : ∀ k : ℕ, 1 ≤ k → (HahnSeries.single (-1) c : K 2).coeff (-((3 * 2 ^ k : ℕ) : ℤ)) = 0 := by
        intro k hk
        rw [HahnSeries.coeff_single, ite_eq_right]
        have h2k : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
        have : (6 : ℤ) ≤ ((3 * 2 ^ k : ℕ) : ℤ) := by exact_mod_cast (by omega : 6 ≤ 3 * 2 ^ k)
        omega
      have h3eq := laurent_coeff_neg_eq_of_asEq (p := 2) (m := 3) (by norm_num) (by decide) hlt_lhs hlt_rhs h3
      have h3rhs : (HahnSeries.single (-1) c : K 2).coeff (-(3 : ℕ)) = 0 := by
        rw [HahnSeries.coeff_single, ite_eq_right (by norm_num : (-(3 : ℕ) : ℤ) ≠ -1)]
      rw [h3rhs] at h3eq
      -- Compute coeff (-3) of `t * U * V`!
      have hcoeff3 : (HahnSeries.single 1 1 * ((yd * x) * (yd * z))).coeff (-(3 : ℕ)) = u₁ * v₁ := by
        rw [hU_eq, hV_eq, HahnSeries.coeff_single_mul, one_mul]
        have heq_m4 : (-(3 : ℕ) : ℤ) - 1 = -4 := by norm_num
        rw [heq_m4]
        set R₁ : K 2 := HahnSeries.single (-1) (a + u₁) + m₁
        set R₂ : K 2 := HahnSeries.single (-1) (b + v₁) + m₂
        have hR₁_ge : wt (-1) ≤ R₁.orderTop :=
          wt_le_orderTop_add_same (wt_le_orderTop_single (-1) (a + u₁)) ((wt_le_wt.mpr (by norm_num)).trans hm₁)
        have hR₂_ge : wt (-1) ≤ R₂.orderTop :=
          wt_le_orderTop_add_same (wt_le_orderTop_single (-1) (b + v₁)) ((wt_le_wt.mpr (by norm_num)).trans hm₂)
        have hmul_sp : (HahnSeries.single (-2) u₁ + R₁) * (HahnSeries.single (-2) v₁ + R₂) =
            HahnSeries.single (-4) (u₁ * v₁) +
            (HahnSeries.single (-2) u₁ * R₂ + R₁ * HahnSeries.single (-2) v₁ + R₁ * R₂) := by
          rw [add_mul, mul_add, mul_add, HahnSeries.single_mul_single]; norm_num; ring
        have htail_ge3 : wt (-3) ≤
            (HahnSeries.single (-2) u₁ * R₂ + R₁ * HahnSeries.single (-2) v₁ + R₁ * R₂).orderTop := by
          refine wt_le_orderTop_add_same (wt_le_orderTop_add_same ?_ ?_) ?_
          · exact (wt_le_wt.mpr (by norm_num)).trans (wt_le_orderTop_mul (wt_le_orderTop_single (-2) u₁) hR₂_ge)
          · exact (wt_le_wt.mpr (by norm_num)).trans (wt_le_orderTop_mul hR₁_ge (wt_le_orderTop_single (-2) v₁))
          · exact (wt_le_wt.mpr (by norm_num)).trans (wt_le_orderTop_mul hR₁_ge hR₂_ge)
        rw [add_assoc (HahnSeries.single (-2) u₁), add_assoc (HahnSeries.single (-2) v₁), hmul_sp,
          HahnSeries.coeff_add, HahnSeries.coeff_single_same,
          coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (wt_lt_wt.mpr (by norm_num)) htail_ge3), add_zero]
      rw [hcoeff3] at h3eq
      exact h3eq
    -- Since `u₁ * v₁ = 0`, at least one of `u₁ = 0` or `v₁ = 0`!
    have hfinish : ∀ (r s w : ZMod 2) (n₁ n₂ : K 2), n₁ ∈ m_ideal 2 1 → n₂ ∈ m_ideal 2 1 →
        ASEq 2 (HahnSeries.single 1 1 *
          ((HahnSeries.single (-1) r + n₁) * (HahnSeries.single (-2) w + HahnSeries.single (-1) (s + w) + n₂)))
          (HahnSeries.single (-1) c) → c = r * s := by
      intro r s w n₁ n₂ hn₁ hn₂ hEq
      -- Expand `t * (r t⁻¹ + n₁) * (w t⁻² + (s+w) t⁻¹ + n₂) = r w (t⁻² + t⁻¹) + r s t⁻¹ + R` with `R ∈ O_sub 2`!
      let R : K 2 := HahnSeries.single 0 r * n₂ + n₁ * HahnSeries.single (-1) w +
        n₁ * HahnSeries.single 0 (s + w) + HahnSeries.single 1 1 * (n₁ * n₂)
      have hR_O : R ∈ O_sub 2 := by
        have hA : HahnSeries.single 0 r * n₂ ∈ O_sub 2 :=
          m_ideal_subset_O_sub 1 (mul_O_mem_m_ideal (by simpa [HahnSeries.C_apply] using C_mem_O_sub r) hn₂)
        have hB : n₁ * HahnSeries.single (-1) w ∈ O_sub 2 := by
          change wt 0 ≤ _
          have hw_ge : wt (-1) ≤ (HahnSeries.single (-1) w : K 2).orderTop := by
            by_cases h0 : w = 0; · subst h0; simp [HahnSeries.orderTop_zero]
            · rw [orderTop_single_wt h0]
          exact (wt_le_wt.mpr (by norm_num)).trans (wt_le_orderTop_mul hn₁ hw_ge)
        have hC : n₁ * HahnSeries.single 0 (s + w) ∈ O_sub 2 :=
          m_ideal_subset_O_sub 1 (by rw [mul_comm]; exact mul_O_mem_m_ideal (by simpa [HahnSeries.C_apply] using C_mem_O_sub (s + w)) hn₁)
        have hD : HahnSeries.single 1 (1 : ZMod 2) * (n₁ * n₂) ∈ O_sub 2 :=
          m_ideal_subset_O_sub 1 (mul_O_mem_m_ideal (m_ideal_subset_O_sub 1 (single_mem_m_ideal 1 (by norm_num)))
            (m_ideal_mono (by norm_num) (mul_mem_m_ideal hn₁ hn₂)))
        exact add_mem_O_sub (add_mem_O_sub (add_mem_O_sub hA hB) hC) hD
      have hexp : HahnSeries.single 1 1 *
          ((HahnSeries.single (-1) r + n₁) * (HahnSeries.single (-2) w + HahnSeries.single (-1) (s + w) + n₂)) =
          wp 2 (HahnSeries.single (-1) (r * w)) + HahnSeries.single (-1) (r * s) + R := by
        rw [wp_single_neg1]
        dsimp only [R]
        have s1 : (HahnSeries.single 1 (1 : ZMod 2) : K 2) * (HahnSeries.single (-1) r * HahnSeries.single (-2) w) =
            HahnSeries.single (-2) (r * w) := by
          rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul]; norm_num
        have s2 : (HahnSeries.single 1 (1 : ZMod 2) : K 2) * (HahnSeries.single (-1) r * HahnSeries.single (-1) (s + w)) =
            HahnSeries.single (-1) (r * s) + HahnSeries.single (-1) (r * w) := by
          rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul, mul_add, single_add']; norm_num
        have s3 : (HahnSeries.single 1 (1 : ZMod 2) : K 2) * HahnSeries.single (-1) r = HahnSeries.single 0 r := by
          rw [HahnSeries.single_mul_single, one_mul]; norm_num
        have s4 : (HahnSeries.single 1 (1 : ZMod 2) : K 2) * HahnSeries.single (-2) w = HahnSeries.single (-1) w := by
          rw [HahnSeries.single_mul_single, one_mul]; norm_num
        have s5 : (HahnSeries.single 1 (1 : ZMod 2) : K 2) * HahnSeries.single (-1) (s + w) = HahnSeries.single 0 (s + w) := by
          rw [HahnSeries.single_mul_single, one_mul]; norm_num
        have h2rw : (2 : K 2) * HahnSeries.single (-1) (r * w) = 0 := by rw [h2z, zero_mul]
        calc HahnSeries.single 1 (1 : ZMod 2) *
              ((HahnSeries.single (-1) r + n₁) * (HahnSeries.single (-2) w + HahnSeries.single (-1) (s + w) + n₂))
            = HahnSeries.single 1 1 * (HahnSeries.single (-1) r * HahnSeries.single (-2) w) +
              HahnSeries.single 1 1 * (HahnSeries.single (-1) r * HahnSeries.single (-1) (s + w)) +
              ((HahnSeries.single 1 1 * HahnSeries.single (-1) r) * n₂ +
               n₁ * (HahnSeries.single 1 1 * HahnSeries.single (-2) w) +
               n₁ * (HahnSeries.single 1 1 * HahnSeries.single (-1) (s + w)) +
               HahnSeries.single 1 1 * (n₁ * n₂)) := by ring
          _ = HahnSeries.single (-2) (r * w) + (HahnSeries.single (-1) (r * s) + HahnSeries.single (-1) (r * w)) +
              (HahnSeries.single 0 r * n₂ + n₁ * HahnSeries.single (-1) w +
                n₁ * HahnSeries.single 0 (s + w) + HahnSeries.single 1 1 * (n₁ * n₂)) := by
              rw [s1, s2, s3, s4, s5]
          _ = _ := by linear_combination h2rw
      rw [hexp] at hEq
      have hEq' : ASEq 2 (HahnSeries.single (-1) (r * s) + R) (HahnSeries.single (-1) c) := by
        have hsub : (HahnSeries.single (-1) (r * s) + R) - HahnSeries.single (-1) c =
            (wp 2 (HahnSeries.single (-1) (r * w)) + HahnSeries.single (-1) (r * s) + R - HahnSeries.single (-1) c) -
            wp 2 (HahnSeries.single (-1) (r * w)) := by ring
        change ASZero 2 _; rw [hsub]; exact asZero_sub hEq ⟨HahnSeries.single (-1) (r * w), rfl⟩
      have hlt_l : ∀ n : ℤ, n < -1 → (HahnSeries.single (-1) (r * s) + R).coeff n = 0 := by
        intro n hn; rw [HahnSeries.coeff_add, HahnSeries.coeff_single, ite_eq_right (by omega : n ≠ -1), zero_add]
        exact (mem_O_sub_iff_coeff_neg_zero R).mp hR_O n (by omega)
      have hlt_r : ∀ n : ℤ, n < -1 → (HahnSeries.single (-1) c : K 2).coeff n = 0 := by
        intro n hn; rw [HahnSeries.coeff_single, ite_eq_right (by omega : n ≠ -1)]
      have hc_eq := (laurent_coeff_neg1_and_zero_eq_of_asEq hlt_l hlt_r hEq').1
      rw [HahnSeries.coeff_add, HahnSeries.coeff_single_same,
        (mem_O_sub_iff_coeff_neg_zero R).mp hR_O (-1) (by norm_num), add_zero,
        HahnSeries.coeff_single_same] at hc_eq
      exact hc_eq.symm
    rcases mul_eq_zero.mp huv0 with hu0 | hv0
    · rw [hU_eq, hV_eq, hu0, map_zero, zero_add, add_zero] at h3
      exact hfinish a b v₁ m₁ m₂ hm₁ hm₂ h3
    · rw [hU_eq, hV_eq, hv0, map_zero, zero_add, add_zero] at h3
      rw [mul_comm (HahnSeries.single (-2) u₁ + HahnSeries.single (-1) (a + u₁) + m₁)] at h3
      rw [mul_comm a b]
      exact hfinish b a u₁ m₂ m₁ hm₂ hm₁ h3
  · rintro rfl
    refine ⟨HahnSeries.single ((d - 1 : ℕ) : ℤ) a, HahnSeries.single ((d - 1 : ℕ) : ℤ) b,
      single_mem_m_ideal a (by omega), single_mem_m_ideal b (by omega), ?_, ?_, ?_⟩
    · rw [HahnSeries.single_mul_single, one_mul, show -(d : ℤ) + ((d - 1 : ℕ) : ℤ) = -1 by omega]
      exact asEq_refl _
    · rw [HahnSeries.single_mul_single, one_mul, show -(d : ℤ) + ((d - 1 : ℕ) : ℤ) = -1 by omega]
      exact asEq_refl _
    · rw [sq, HahnSeries.single_mul_single, HahnSeries.single_mul_single, HahnSeries.single_mul_single,
        HahnSeries.single_mul_single, one_mul, one_mul, one_mul,
        show (1 : ℤ) + (-(d : ℤ) + -(d : ℤ)) + (((d - 1 : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ)) = -1 by omega]
      exact asEq_refl _

/-- Unified washout engine for `(y X, y Z, t y² X Z)` on `𝔪 × 𝔪`:
whenever `q = p ^ r` satisfies `q ≥ 3` and `q + 1 ≤ d`, the explicit 1-line Frobenius witness
`U := t^{-q} + (a - 1) t⁻¹`, `V := b t⁻¹ + (c - a b) t^{q - 2}`, `x := y⁻¹ U`, `z := y⁻¹ V`
hits **EVERY** triple `(a, b, c) ∈ 𝔽_p³` simultaneously! -/
private lemma moving_bilinear_washout_of_p_pow {r d : ℕ} (hq3 : 3 ≤ p ^ r) (hd : p ^ r + 1 ≤ d)
    {y : K p} (hy : y.orderTop = wt (-(d : ℤ))) (a b c : ZMod p) :
    ∃ x z : K p, x ∈ m_ideal p 1 ∧ z ∈ m_ideal p 1 ∧
      ASEq p (y * x) (HahnSeries.single (-1) a) ∧
      ASEq p (y * z) (HahnSeries.single (-1) b) ∧
      ASEq p (HahnSeries.single 1 1 * y ^ 2 * (x * z)) (HahnSeries.single (-1) c) := by
  set q : ℕ := p ^ r
  have hq3' : 3 ≤ q := hq3
  have hd' : q + 1 ≤ d := hd
  obtain ⟨hy_ne, hy_ord⟩ := order_eq_of_orderTop_eq_wt hy
  have hyinv_o : y⁻¹.orderTop = wt (d : ℤ) := by rw [orderTop_inv_eq hy_ne, hy_ord, neg_neg]
  let U : K p := HahnSeries.single (-(q : ℤ)) 1 + HahnSeries.single (-1) (a - 1)
  let V : K p := HahnSeries.single (-1) b + HahnSeries.single ((q - 2 : ℕ) : ℤ) (c - a * b)
  have hU_ge : wt (-(q : ℤ)) ≤ U.orderTop :=
    wt_le_orderTop_add_same (wt_le_orderTop_single (-(q : ℤ)) 1)
      ((wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_single (-1) (a - 1)))
  have hV_ge : wt (-1) ≤ V.orderTop :=
    wt_le_orderTop_add_same (wt_le_orderTop_single (-1) b)
      ((wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_single ((q - 2 : ℕ) : ℤ) (c - a * b)))
  refine ⟨y⁻¹ * U, y⁻¹ * V, ?_, ?_, ?_, ?_, ?_⟩
  · change wt 1 ≤ (y⁻¹ * U).orderTop
    exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hyinv_o.ge hU_ge)
  · change wt 1 ≤ (y⁻¹ * V).orderTop
    exact (wt_le_wt.mpr (by omega)).trans (wt_le_orderTop_mul hyinv_o.ge hV_ge)
  · have hyx : y * (y⁻¹ * U) = U := by rw [← mul_assoc, mul_inv_cancel₀ hy_ne, one_mul]
    rw [hyx]
    have hdiff : U - HahnSeries.single (-1) a = HahnSeries.single (-(q : ℤ)) 1 - HahnSeries.single (-1) 1 := by
      dsimp only [U]; rw [single_sub']; ring
    change ASZero p (U - HahnSeries.single (-1) a); rw [hdiff]
    exact asEq_single_neg_p_pow (p := p) 1 r
  · have hyz : y * (y⁻¹ * V) = V := by rw [← mul_assoc, mul_inv_cancel₀ hy_ne, one_mul]
    rw [hyz]
    have hdiff : V - HahnSeries.single (-1) b = HahnSeries.single ((q - 2 : ℕ) : ℤ) (c - a * b) := by
      dsimp only [V]; ring
    change ASZero p (V - HahnSeries.single (-1) b); rw [hdiff]
    exact asZero_of_mem_m (single_mem_m_ideal _ (by omega))
  · have hprod_eq : HahnSeries.single 1 1 * y ^ 2 * (y⁻¹ * U * (y⁻¹ * V)) = HahnSeries.single 1 1 * (U * V) := by
      calc HahnSeries.single 1 1 * y ^ 2 * (y⁻¹ * U * (y⁻¹ * V))
          = HahnSeries.single 1 1 * ((y * y⁻¹) ^ 2) * (U * V) := by ring
        _ = HahnSeries.single 1 1 * (U * V) := by rw [mul_inv_cancel₀ hy_ne, one_pow, mul_one]
    rw [hprod_eq]
    have hdiff : HahnSeries.single 1 1 * (U * V) - HahnSeries.single (-1) c =
        HahnSeries.C b * (HahnSeries.single (-(q : ℤ)) 1 - HahnSeries.single (-1) 1) +
        HahnSeries.single ((q - 2 : ℕ) : ℤ) ((a - 1) * (c - a * b)) := by
      dsimp only [U, V]
      have hq_cast : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by omega
      have t1 : (HahnSeries.single 1 (1 : ZMod p) : K p) *
          (HahnSeries.single (-(q : ℤ)) 1 * HahnSeries.single (-1) b) = HahnSeries.single (-(q : ℤ)) b := by
        rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul, one_mul,
          show (1 : ℤ) + (-(q : ℤ) + -1) = -(q : ℤ) by ring]
      have t2 : (HahnSeries.single 1 (1 : ZMod p) : K p) *
          (HahnSeries.single (-(q : ℤ)) 1 * HahnSeries.single ((q - 2 : ℕ) : ℤ) (c - a * b)) =
          HahnSeries.single (-1) (c - a * b) := by
        rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul, one_mul, hq_cast,
          show (1 : ℤ) + (-(q : ℤ) + ((q : ℤ) - 2)) = -1 by ring]
      have t3 : (HahnSeries.single 1 (1 : ZMod p) : K p) *
          (HahnSeries.single (-1) (a - 1) * HahnSeries.single (-1) b) =
          HahnSeries.single (-1) ((a - 1) * b) := by
        rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul]; norm_num
      have t4 : (HahnSeries.single 1 (1 : ZMod p) : K p) *
          (HahnSeries.single (-1) (a - 1) * HahnSeries.single ((q - 2 : ℕ) : ℤ) (c - a * b)) =
          HahnSeries.single ((q - 2 : ℕ) : ℤ) ((a - 1) * (c - a * b)) := by
        rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul, hq_cast,
          show (1 : ℤ) + (-1 + ((q : ℤ) - 2)) = (q : ℤ) - 2 by ring]
      have hCb1 : (HahnSeries.C b : K p) * HahnSeries.single (-(q : ℤ)) 1 = HahnSeries.single (-(q : ℤ)) b := by
        rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
      have hCb2 : (HahnSeries.C b : K p) * HahnSeries.single (-1) 1 = HahnSeries.single (-1) b := by
        rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
      have hsum_m1 : HahnSeries.single (-1) (c - a * b) + HahnSeries.single (-1) ((a - 1) * b) -
          HahnSeries.single (-1) c = -(HahnSeries.single (-1) b : K p) := by
        rw [← single_add', ← single_sub', show c - a * b + (a - 1) * b - c = -b by ring, single_neg']
      calc HahnSeries.single 1 (1 : ZMod p) *
            ((HahnSeries.single (-(q : ℤ)) 1 + HahnSeries.single (-1) (a - 1)) *
             (HahnSeries.single (-1) b + HahnSeries.single ((q - 2 : ℕ) : ℤ) (c - a * b))) -
            HahnSeries.single (-1) c
          = (HahnSeries.single 1 1 * (HahnSeries.single (-(q : ℤ)) 1 * HahnSeries.single (-1) b)) +
            ((HahnSeries.single 1 1 * (HahnSeries.single (-(q : ℤ)) 1 * HahnSeries.single ((q - 2 : ℕ) : ℤ) (c - a * b))) +
             (HahnSeries.single 1 1 * (HahnSeries.single (-1) (a - 1) * HahnSeries.single (-1) b)) -
             HahnSeries.single (-1) c) +
            (HahnSeries.single 1 1 * (HahnSeries.single (-1) (a - 1) * HahnSeries.single ((q - 2 : ℕ) : ℤ) (c - a * b))) := by ring
        _ = HahnSeries.single (-(q : ℤ)) b + (-HahnSeries.single (-1) b) +
            HahnSeries.single ((q - 2 : ℕ) : ℤ) ((a - 1) * (c - a * b)) := by rw [t1, t2, t3, t4, hsum_m1]
        _ = HahnSeries.C b * (HahnSeries.single (-(q : ℤ)) 1 - HahnSeries.single (-1) 1) +
            HahnSeries.single ((q - 2 : ℕ) : ℤ) ((a - 1) * (c - a * b)) := by
          rw [← hCb1, ← hCb2]; ring
    change ASZero p _; rw [hdiff]
    exact asZero_add (asZero_C_mul b (asEq_single_neg_p_pow (p := p) 1 r))
      (asZero_of_mem_m (single_mem_m_ideal _ (by omega)))

/-- **THEOREM 3A.2f (Sharp Moving-Depth Washout — Odd Primes `p ≥ 3`, ALL `d ≥ p + 1`):**
For EVERY odd prime `p ≥ 3` and EVERY `y : K p` of pole depth `d ≥ p + 1` (in particular EVERY
`y ∈ K^{p²} \ 𝒪`), `(y X, y Z, t y² X Z)` on `𝔪 × 𝔪` washes out completely onto ALL of `𝔽_p³`! -/
theorem moving_bilinear_washout_odd_p_ge_succ (hp3 : 3 ≤ p) {d : ℕ} (hd : p + 1 ≤ d)
    {y : K p} (hy : y.orderTop = wt (-(d : ℤ))) (a b c : ZMod p) :
    ∃ x z : K p, x ∈ m_ideal p 1 ∧ z ∈ m_ideal p 1 ∧
      ASEq p (y * x) (HahnSeries.single (-1) a) ∧
      ASEq p (y * z) (HahnSeries.single (-1) b) ∧
      ASEq p (HahnSeries.single 1 1 * y ^ 2 * (x * z)) (HahnSeries.single (-1) c) :=
  moving_bilinear_washout_of_p_pow (r := 1) (by simpa using hp3) (by simpa using hd) hy a b c

/-- **THEOREM 3A.2g (Sharp Moving-Depth Washout — ALL Primes `p ≥ 2`, ALL `d ≥ p² + 1`):**
For EVERY prime `p ≥ 2` (including `p = 2` at the sharp cutoff `d ≥ 5`!) and EVERY `y : K p`
of pole depth `d ≥ p² + 1` (in particular EVERY `y ∈ K^{p³} \ 𝒪`), `(y X, y Z, t y² X Z)` on `𝔪 × 𝔪`
washes out completely onto ALL of `𝔽_p³`! -/
theorem moving_bilinear_washout_all_p_ge_sq_succ {d : ℕ} (hd : p ^ 2 + 1 ≤ d)
    {y : K p} (hy : y.orderTop = wt (-(d : ℤ))) (a b c : ZMod p) :
    ∃ x z : K p, x ∈ m_ideal p 1 ∧ z ∈ m_ideal p 1 ∧
      ASEq p (y * x) (HahnSeries.single (-1) a) ∧
      ASEq p (y * z) (HahnSeries.single (-1) b) ∧
      ASEq p (HahnSeries.single 1 1 * y ^ 2 * (x * z)) (HahnSeries.single (-1) c) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq3 : 3 ≤ p ^ 2 := by nlinarith
  exact moving_bilinear_washout_of_p_pow (r := 2) hq3 hd hy a b c

end GlobalAndMovingBilinear

/-! ## Section 3 (Target 3B): Cartier De-Inseparabilization (`¬ hOpen`) & Unbounded-Pole `Σ_3` Collapse Laws -/

section CartierDeInseparabilizationAndUnboundedPole

open MVLean.Research.LaurentDecidability.MovingAS
open MVLean.Research.LaurentDecidability.KillHeisCollision

variable {p : ℕ} [Fact p.Prime]

/-- The `r`-th Cartier coordinate `λ_r(x)` (`r : Fin p`) on `K p = 𝔽_p((t))`, satisfying
`(cartierCoord p r x).coeff k = x.coeff (p * k + r)`. -/
def cartierCoord (p : ℕ) [Fact p.Prime] (r : Fin p) (x : K p) : K p where
  coeff k := x.coeff ((p : ℤ) * k + (r.1 : ℤ))
  isPWO_support' := by
    intro f
    have hp : (0 : ℤ) < (p : ℤ) := by exact_mod_cast prime_pos (p := p)
    let g : ℕ → { n // n ∈ x.support } := fun n => ⟨(p : ℤ) * (f n).1 + (r.1 : ℤ), (f n).2⟩
    obtain ⟨m, n, hmn, hle⟩ := x.isPWO_support g
    exact ⟨m, n, hmn, by
      change (f m).1 ≤ (f n).1
      change (p : ℤ) * (f m).1 + (r.1 : ℤ) ≤ (p : ℤ) * (f n).1 + (r.1 : ℤ) at hle
      nlinarith⟩

@[simp]
lemma cartierCoord_coeff (r : Fin p) (x : K p) (k : ℤ) :
    (cartierCoord p r x).coeff k = x.coeff ((p : ℤ) * k + (r.1 : ℤ)) := rfl

lemma cartierCoord_zero (r : Fin p) : cartierCoord p r (0 : K p) = 0 := by
  ext k; simp

lemma cartierCoord_add (r : Fin p) (x y : K p) :
    cartierCoord p r (x + y) = cartierCoord p r x + cartierCoord p r y := by
  ext k; simp

lemma cartierCoord_sub (r : Fin p) (x y : K p) :
    cartierCoord p r (x - y) = cartierCoord p r x - cartierCoord p r y := by
  ext k; simp

lemma cartierCoord_sum {ι : Type*} (s : Finset ι) (r : Fin p) (f : ι → K p) :
    cartierCoord p r (∑ i ∈ s, f i) = ∑ i ∈ s, cartierCoord p r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cartierCoord_zero]
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, cartierCoord_add, ih]

/-- Local helper: coefficient of `x^p * single r 1` at `n` is `x.coeff ((n - r)/p)` when `p ∣ (n - r)`
and `0` otherwise. -/
private lemma coeff_pow_p_mul_single (x : K p) (r : Fin p) (n : ℤ) :
    (x ^ p * HahnSeries.single (r.1 : ℤ) 1).coeff n =
      if (p : ℤ) ∣ (n - (r.1 : ℤ)) then x.coeff ((n - (r.1 : ℤ)) / (p : ℤ)) else 0 := by
  rw [mul_comm, HahnSeries.coeff_single_mul, one_mul, coeff_pow_p]

/-- **Exact Cartier Basis Decomposition (`cartier_decomp`):**
For EVERY prime `p ≥ 2` and EVERY `x : K p = 𝔽_p((t))`,
$$x = \sum_{r : \mathrm{Fin}\, p} (\lambda_r(x))^p \cdot t^r.$$ -/
theorem cartier_decomp (x : K p) :
    x = ∑ r : Fin p, (cartierCoord p r x) ^ p * HahnSeries.single (r.1 : ℤ) 1 := by
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast prime_pos (p := p)
  have hp_ne : (p : ℤ) ≠ 0 := ne_of_gt hp_pos
  ext n
  have hsum_coeff : (∑ r : Fin p, (cartierCoord p r x) ^ p * HahnSeries.single (r.1 : ℤ) 1).coeff n =
      ∑ r : Fin p, ((cartierCoord p r x) ^ p * HahnSeries.single (r.1 : ℤ) 1).coeff n := by
    induction (Finset.univ : Finset (Fin p)) using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has, HahnSeries.coeff_add, ih]
  rw [hsum_coeff]
  have hmod_nn : 0 ≤ n % (p : ℤ) := Int.emod_nonneg n hp_ne
  have hmod_lt : n % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos n hp_pos
  let r₀ : Fin p := ⟨(n % (p : ℤ)).toNat, by omega⟩
  have hr₀_cast : (r₀.1 : ℤ) = n % (p : ℤ) := Int.toNat_of_nonneg hmod_nn
  rw [Finset.sum_eq_single r₀]
  · rw [coeff_pow_p_mul_single]
    have hdvd : (p : ℤ) ∣ (n - (r₀.1 : ℤ)) := by
      refine ⟨n / (p : ℤ), ?_⟩
      have hdiv := Int.mul_ediv_add_emod n (p : ℤ)
      linarith
    rw [ite_eq_left hdvd, cartierCoord_coeff]
    have hdiv_eq : (n - (r₀.1 : ℤ)) / (p : ℤ) = n / (p : ℤ) := by
      have h1 : n - (r₀.1 : ℤ) = (p : ℤ) * (n / (p : ℤ)) := by
        have hdiv := Int.mul_ediv_add_emod n (p : ℤ); linarith
      rw [h1, Int.mul_ediv_cancel_left _ hp_ne]
    rw [hdiv_eq, hr₀_cast, Int.mul_ediv_add_emod]
  · intro r _ hne
    rw [coeff_pow_p_mul_single]
    apply ite_eq_right
    intro hdvd
    apply hne
    obtain ⟨q, hq⟩ := hdvd
    have hmod_eq : n % (p : ℤ) = (r.1 : ℤ) := by
      have h1 : n = (p : ℤ) * q + (r.1 : ℤ) := by linarith
      rw [h1, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by exact_mod_cast r.2)]
    ext
    have hr_val : (r.1 : ℤ) = (r₀.1 : ℤ) := by linarith
    exact_mod_cast hr_val
  · intro h; exact absurd (Finset.mem_univ r₀) h

/-- **Exact Cartier Coordinate Extraction (`cartierCoord_sum_pow_p`):**
For EVERY `f : Fin p → K p` and `r : Fin p`,
$$\lambda_r\Bigl(\sum_{s : \mathrm{Fin}\, p} (f\,s)^p \cdot t^s\Bigr) = f\,r.$$ -/
theorem cartierCoord_sum_pow_p (f : Fin p → K p) (r : Fin p) :
    cartierCoord p r (∑ s : Fin p, (f s) ^ p * HahnSeries.single (s.1 : ℤ) 1) = f r := by
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast prime_pos (p := p)
  have hp_ne : (p : ℤ) ≠ 0 := ne_of_gt hp_pos
  ext k
  rw [cartierCoord_coeff]
  have hsum_coeff : (∑ s : Fin p, (f s) ^ p * HahnSeries.single (s.1 : ℤ) 1).coeff ((p : ℤ) * k + (r.1 : ℤ)) =
      ∑ s : Fin p, ((f s) ^ p * HahnSeries.single (s.1 : ℤ) 1).coeff ((p : ℤ) * k + (r.1 : ℤ)) := by
    induction (Finset.univ : Finset (Fin p)) using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has, HahnSeries.coeff_add, ih]
  rw [hsum_coeff, Finset.sum_eq_single r]
  · rw [coeff_pow_p_mul_single, add_sub_cancel_right, ite_eq_left (dvd_mul_right _ _),
      Int.mul_ediv_cancel_left _ hp_ne]
  · intro s _ hne
    rw [coeff_pow_p_mul_single]
    apply ite_eq_right
    intro hdvd
    apply hne
    obtain ⟨q, hq⟩ := hdvd
    have hdiff : (p : ℤ) ∣ ((r.1 : ℤ) - (s.1 : ℤ)) := ⟨q - k, by linarith⟩
    have hlt_r : (r.1 : ℤ) < (p : ℤ) := by exact_mod_cast r.2
    have hlt_s : (s.1 : ℤ) < (p : ℤ) := by exact_mod_cast s.2
    obtain ⟨m, hm⟩ := hdiff
    have hm0 : m = 0 := by nlinarith
    rw [hm0, mul_zero] at hm
    have hrs : (s.1 : ℤ) = (r.1 : ℤ) := by linarith
    exact Fin.ext (by exact_mod_cast hrs)
  · intro h; exact absurd (Finset.mem_univ r) h

/-- **Cartier `K^p`-Linear Independence (`cartier_linear_indep`):**
`∑ s, (f s)^p * t^s = 0 ↔ ∀ s, f s = 0`. -/
theorem cartier_linear_indep (f : Fin p → K p) :
    (∑ s : Fin p, (f s) ^ p * HahnSeries.single (s.1 : ℤ) 1) = 0 ↔ ∀ s : Fin p, f s = 0 := by
  constructor
  · intro h s
    have h1 := congrArg (cartierCoord p s) h
    rw [cartierCoord_sum_pow_p, cartierCoord_zero] at h1
    exact h1
  · intro h
    apply Finset.sum_eq_zero; intro s _
    rw [h s, zero_pow (prime_ne_zero (p := p)), zero_mul]

/-- Equality via Cartier coordinates: `x = y ↔ ∀ r, λ_r(x) = λ_r(y)`. -/
theorem cartier_eq_iff (x y : K p) :
    x = y ↔ ∀ r : Fin p, cartierCoord p r x = cartierCoord p r y := by
  constructor
  · intro h r; rw [h]
  · intro h
    rw [cartier_decomp (p := p) x, cartier_decomp (p := p) y]
    apply Finset.sum_congr rfl; intro r _; rw [h r]

/-- **Exact `K^p`-Linearity of Cartier Coordinates (`cartierCoord_mul_pow_p`):**
`λ_r(a * b^p) = λ_r(a) * b` for all `a, b : K p` and `r : Fin p`! -/
theorem cartierCoord_mul_pow_p (r : Fin p) (a b : K p) :
    cartierCoord p r (a * b ^ p) = cartierCoord p r a * b := by
  have heq : a * b ^ p = ∑ s : Fin p, (cartierCoord p s a * b) ^ p * HahnSeries.single (s.1 : ℤ) 1 := by
    conv_lhs => rw [cartier_decomp (p := p) a]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro s _
    rw [mul_pow]; ring
  rw [heq, cartierCoord_sum_pow_p]

/-- **Valuation-Ring Compatibility (`cartier_mem_O_sub_iff`):**
`x ∈ 𝒪_K ↔ ∀ r : Fin p, λ_r(x) ∈ 𝒪_K`. -/
theorem cartier_mem_O_sub_iff (x : K p) :
    x ∈ O_sub p ↔ ∀ r : Fin p, cartierCoord p r x ∈ O_sub p := by
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast prime_pos (p := p)
  constructor
  · intro hx r
    rw [mem_O_sub_iff_coeff_neg_zero] at hx ⊢
    intro k hk
    rw [cartierCoord_coeff]
    have hr_lt : (r.1 : ℤ) < (p : ℤ) := by exact_mod_cast r.2
    exact hx _ (by nlinarith)
  · intro h
    rw [mem_O_sub_iff_coeff_neg_zero]
    intro n hn
    have hmod_nn : 0 ≤ n % (p : ℤ) := Int.emod_nonneg n (ne_of_gt hp_pos)
    have hmod_lt : n % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos n hp_pos
    let r₀ : Fin p := ⟨(n % (p : ℤ)).toNat, by omega⟩
    have hr₀_cast : (r₀.1 : ℤ) = n % (p : ℤ) := Int.toNat_of_nonneg hmod_nn
    have hdiv_neg : n / (p : ℤ) < 0 := by
      have hdiv := Int.mul_ediv_add_emod n (p : ℤ); nlinarith
    have h0 := (mem_O_sub_iff_coeff_neg_zero _).mp (h r₀) (n / (p : ℤ)) hdiv_neg
    rw [cartierCoord_coeff, hr₀_cast, Int.mul_ediv_add_emod] at h0
    exact h0

/-- **THEOREM 3B.1a (Cartier De-Inseparabilization Over `K = 𝔽_p((t))`):**
Every purely inseparable `xᵢᵖ`-linear equation `∑ aᵢ xᵢᵖ = b` over `K p` reduces identically
to the separable `p × k` linear system `∀ r : Fin p, ∑ λ_r(aᵢ) xᵢ = λ_r(b)` in `x : Fin k → K p`! -/
theorem cartier_deinseparabilization_K {k : ℕ} (a : Fin k → K p) (b : K p) :
    (∃ x : Fin k → K p, ∑ i : Fin k, a i * (x i) ^ p = b) ↔
    (∃ x : Fin k → K p, ∀ r : Fin p, ∑ i : Fin k, cartierCoord p r (a i) * x i = cartierCoord p r b) := by
  constructor <;> (rintro ⟨x, hx⟩; refine ⟨x, ?_⟩)
  · intro r
    have h := congrArg (cartierCoord p r) hx
    rw [cartierCoord_sum] at h
    simpa [cartierCoord_mul_pow_p] using h
  · rw [cartier_eq_iff (p := p)]
    intro r
    rw [cartierCoord_sum]
    simpa [cartierCoord_mul_pow_p] using hx r

/-- **THEOREM 3B.1b (Cartier De-Inseparabilization Over Compact `𝒪_K = 𝔽_p[[t]]`):**
Every purely inseparable `xᵢᵖ`-linear equation `∑ aᵢ xᵢᵖ = b` with integral witnesses `xᵢ ∈ 𝒪_K`
reduces identically to the separable `p × k` linear system `∀ r : Fin p, ∑ λ_r(aᵢ) xᵢ = λ_r(b)` over `𝒪_K`! -/
theorem cartier_deinseparabilization_O {k : ℕ} (a : Fin k → K p) (b : K p) :
    (∃ x : Fin k → K p, (∀ i, x i ∈ O_sub p) ∧ ∑ i : Fin k, a i * (x i) ^ p = b) ↔
    (∃ x : Fin k → K p, (∀ i, x i ∈ O_sub p) ∧
      ∀ r : Fin p, ∑ i : Fin k, cartierCoord p r (a i) * x i = cartierCoord p r b) := by
  constructor <;> (rintro ⟨x, hxO, hx⟩; refine ⟨x, hxO, ?_⟩)
  · intro r
    have h := congrArg (cartierCoord p r) hx
    rw [cartierCoord_sum] at h
    simpa [cartierCoord_mul_pow_p] using h
  · rw [cartier_eq_iff (p := p)]
    intro r
    rw [cartierCoord_sum]
    simpa [cartierCoord_mul_pow_p] using hx r

/-- **THEOREM 3B.1c (Explicit Non-Open `¬ hOpen` Purely Inseparable Locus & `Σ_3 → ∃` Collapse, ALL Odd `p ≥ 3`):**
For EVERY odd prime `p ≥ 3`, consider the compact `𝒪_K` purely inseparable locus
`S := {w ∈ 𝒪_K | ∃ x₁ x₂ ∈ 𝒪_K, x₁^p + t * x₂^p = w}`:
1. `w ∈ S ↔ w ∈ 𝒪_K ∧ ∀ r : Fin p, 2 ≤ r.1 → λ_r(w) = 0`;
2. `S` is **strictly NOT `t`-adically open** (`¬ hOpen` at `0`): `0 ∈ S`, yet for EVERY `N : ℕ`,
   `t^{p N + 2} ∈ 𝔪^N` satisfies `t^{p N + 2} ∉ S`;
3. Nevertheless, the compact `Σ_3` property `∀ y ∈ 𝒪_K, z + y^p ∈ S` collapses to the pure
   condition `∀ r ≥ 2, λ_r(z) = 0` — witnessed already by the polynomial `z = 1 + t`! -/
theorem not_open_purely_insep_subspace_odd_p (hp3 : 3 ≤ p) :
    let S : Set (K p) := { w | w ∈ O_sub p ∧ ∃ x₁ x₂ : K p, x₁ ∈ O_sub p ∧ x₂ ∈ O_sub p ∧
      x₁ ^ p + HahnSeries.single 1 1 * x₂ ^ p = w }
    (∀ w : K p, w ∈ S ↔ w ∈ O_sub p ∧ ∀ r : Fin p, 2 ≤ r.1 → cartierCoord p r w = 0) ∧
    ((0 : K p) ∈ S ∧ ∀ N : ℕ, HahnSeries.single ((p * N + 2 : ℕ) : ℤ) 1 ∈ m_ideal p N ∧
      HahnSeries.single ((p * N + 2 : ℕ) : ℤ) 1 ∉ S) ∧
    (∀ z ∈ O_sub p,
      (∀ y ∈ O_sub p, z + y ^ p ∈ S) ↔ ∀ r : Fin p, 2 ≤ r.1 → cartierCoord p r z = 0) ∧
    (1 + HahnSeries.single 1 (1 : ZMod p) ∈ O_sub p ∧
      ∀ y ∈ O_sub p, (1 + HahnSeries.single 1 1) + y ^ p ∈ S) := by
  intro S
  have hcar1 : ∀ r : Fin p, cartierCoord p r (1 : K p) = if r.1 = 0 then 1 else 0 := by
    intro r; ext k; rw [cartierCoord_coeff]
    change (HahnSeries.single (0 : ℤ) (1 : ZMod p)).coeff ((p : ℤ) * k + (r.1 : ℤ)) = _
    rw [HahnSeries.coeff_single]
    by_cases hr : r.1 = 0
    · rw [ite_eq_left hr, hr, Nat.cast_zero, add_zero]
      conv_rhs => change (HahnSeries.single (0 : ℤ) (1 : ZMod p)).coeff k; rw [HahnSeries.coeff_single]
      have hp_ne : (p : ℤ) ≠ 0 := by exact_mod_cast prime_ne_zero (p := p)
      by_cases hk0 : k = 0
      · subst hk0; rw [mul_zero, ite_eq_left rfl]
      · rw [ite_eq_right (mul_ne_zero hp_ne hk0), ite_eq_right hk0]
    · rw [ite_eq_right hr, HahnSeries.coeff_zero]
      apply ite_eq_right
      intro h0
      have hr_lt : (r.1 : ℤ) < (p : ℤ) := by exact_mod_cast r.2
      have hk0 : k = 0 := by nlinarith
      subst hk0; rw [mul_zero, zero_add] at h0
      exact hr (by exact_mod_cast h0)
  have hcart : ∀ r : Fin p, cartierCoord p r (HahnSeries.single 1 (1 : ZMod p)) = if r.1 = 1 then 1 else 0 := by
    intro r; ext k; rw [cartierCoord_coeff, HahnSeries.coeff_single]
    by_cases hr : r.1 = 1
    · rw [ite_eq_left hr, hr, Nat.cast_one]
      conv_rhs => change (HahnSeries.single (0 : ℤ) (1 : ZMod p)).coeff k; rw [HahnSeries.coeff_single]
      have hp_ne : (p : ℤ) ≠ 0 := by exact_mod_cast prime_ne_zero (p := p)
      by_cases hk0 : k = 0
      · subst hk0; rw [mul_zero, zero_add, ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right (by intro h; exact mul_ne_zero hp_ne hk0 (by linarith)), ite_eq_right hk0]
    · rw [ite_eq_right hr, HahnSeries.coeff_zero]
      apply ite_eq_right
      intro h1
      have hr_lt : (r.1 : ℤ) < (p : ℤ) := by exact_mod_cast r.2
      have hk0 : k = 0 := by nlinarith
      subst hk0; rw [mul_zero, zero_add] at h1
      exact hr (by exact_mod_cast h1)
  have hS_iff : ∀ w : K p, w ∈ S ↔ w ∈ O_sub p ∧ ∀ r : Fin p, 2 ≤ r.1 → cartierCoord p r w = 0 := by
    intro w
    constructor
    · rintro ⟨hwO, x₁, x₂, _, _, hxeq⟩
      refine ⟨hwO, fun r hr => ?_⟩
      have h := congrArg (cartierCoord p r) hxeq
      rw [cartierCoord_add, ← one_mul (x₁ ^ p), cartierCoord_mul_pow_p, cartierCoord_mul_pow_p,
        hcar1, hcart, ite_eq_right (by omega), ite_eq_right (by omega), zero_mul, zero_mul, add_zero] at h
      exact h.symm
    · rintro ⟨hwO, hvan⟩
      have hcarO := (cartier_mem_O_sub_iff w).mp hwO
      refine ⟨hwO, cartierCoord p ⟨0, by omega⟩ w, cartierCoord p ⟨1, by omega⟩ w,
        hcarO ⟨0, by omega⟩, hcarO ⟨1, by omega⟩, ?_⟩
      rw [cartier_eq_iff (p := p)]
      intro r
      rw [cartierCoord_add, ← one_mul ((cartierCoord p ⟨0, by omega⟩ w) ^ p),
        cartierCoord_mul_pow_p, cartierCoord_mul_pow_p, hcar1, hcart]
      by_cases hr0 : r.1 = 0
      · have hr_eq : r = ⟨0, by omega⟩ := Fin.ext hr0
        rw [ite_eq_left hr0, ite_eq_right (by omega), one_mul, zero_mul, add_zero, hr_eq]
      · by_cases hr1 : r.1 = 1
        · have hr_eq : r = ⟨1, by omega⟩ := Fin.ext hr1
          rw [ite_eq_right hr0, ite_eq_left hr1, zero_mul, one_mul, zero_add, hr_eq]
        · rw [ite_eq_right hr0, ite_eq_right hr1, zero_mul, zero_mul, add_zero]
          exact (hvan r (by omega)).symm
  have hnot_open : (0 : K p) ∈ S ∧ ∀ N : ℕ, HahnSeries.single ((p * N + 2 : ℕ) : ℤ) 1 ∈ m_ideal p N ∧
      HahnSeries.single ((p * N + 2 : ℕ) : ℤ) 1 ∉ S := by
    refine ⟨(hS_iff 0).mpr ⟨zero_mem_O_sub, fun r _ => cartierCoord_zero r⟩, fun N => ?_⟩
    refine ⟨single_mem_m_ideal 1 (by
      have : N ≤ p * N + 2 := by nlinarith
      exact_mod_cast this), fun hmem => ?_⟩
    have hvan := ((hS_iff _).mp hmem).2 ⟨2, by omega⟩ le_rfl
    have hc := congrArg (fun f : K p => f.coeff (N : ℤ)) hvan
    rw [cartierCoord_coeff, HahnSeries.coeff_zero, HahnSeries.coeff_single] at hc
    have heq : (p : ℤ) * (N : ℤ) + ((⟨2, by omega⟩ : Fin p).1 : ℤ) = ((p * N + 2 : ℕ) : ℤ) := by
      simp [Nat.cast_add, Nat.cast_mul]
    rw [heq, ite_eq_left rfl] at hc
    exact one_ne_zero hc
  have hsig3 : ∀ z ∈ O_sub p,
      (∀ y ∈ O_sub p, z + y ^ p ∈ S) ↔ ∀ r : Fin p, 2 ≤ r.1 → cartierCoord p r z = 0 := by
    intro z hzO
    constructor
    · intro hall r hr
      have h0 := hall 0 zero_mem_O_sub
      rw [zero_pow (prime_ne_zero (p := p)), add_zero] at h0
      exact ((hS_iff z).mp h0).2 r hr
    · intro hvan y hyO
      rw [hS_iff]
      refine ⟨add_mem_O_sub hzO (pow_p_mem_O_sub hyO), fun r hr => ?_⟩
      rw [cartierCoord_add, ← one_mul (y ^ p), cartierCoord_mul_pow_p, hcar1,
        ite_eq_right (by omega), zero_mul, add_zero]
      exact hvan r hr
  have h1t_O : (1 : K p) + HahnSeries.single 1 1 ∈ O_sub p :=
    add_mem_O_sub (by simpa [HahnSeries.C_apply] using C_mem_O_sub (p := p) 1)
      (m_ideal_subset_O_sub 1 (single_mem_m_ideal 1 le_rfl))
  have h1t_good : ∀ y ∈ O_sub p, (1 + HahnSeries.single 1 1) + y ^ p ∈ S := by
    rw [hsig3 _ h1t_O]
    intro r hr
    rw [cartierCoord_add, hcar1, hcart, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  exact ⟨hS_iff, hnot_open, hsig3, h1t_O, h1t_good⟩

/-- **THEOREM 3B.1d (Exact Char-2 Compact Cartier-Basis Surjectivity `Σ_3 → ∃` Collapse):**
Over `K 2 = 𝔽_2((t))`, for EVERY `z ∈ 𝒪_K`,
$$(\forall y \in \mathcal{O}_K,\; \exists x_0, x_1 \in \mathcal{O}_K,\; x_0^2 + z x_1^2 = y) \iff z.\mathrm{coeff}\; 1 \neq 0!$$
(Directly realizing Cartier De-Inseparabilization `det = λ_1(z) ∈ 𝒪_Kˣ ⇔ z_1 ≠ 0` — an open `∃` condition
blind to algebraicity vs. transcendence, witnessed by `z = 1 + t`!) -/
theorem cartier_basis_surj_O_p2 {z : K 2} (hzO : z ∈ O_sub 2) :
    (∀ y ∈ O_sub 2, ∃ x₀ x₁ : K 2, x₀ ∈ O_sub 2 ∧ x₁ ∈ O_sub 2 ∧ x₀ ^ 2 + z * x₁ ^ 2 = y) ↔
    z.coeff 1 ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hz1O : cartierCoord 2 ⟨1, by omega⟩ z ∈ O_sub 2 := (cartier_mem_O_sub_iff z).mp hzO ⟨1, by omega⟩
  have hcar1 : ∀ r : Fin 2, cartierCoord 2 r (1 : K 2) = if r.1 = 0 then 1 else 0 := by
    intro r; ext k; rw [cartierCoord_coeff]
    change (HahnSeries.single (0 : ℤ) (1 : ZMod 2)).coeff (2 * k + (r.1 : ℤ)) = _
    rw [HahnSeries.coeff_single]
    fin_cases r
    · simp only [↓reduceIte, Nat.cast_zero, add_zero]
      change (if 2 * k = 0 then (1 : ZMod 2) else 0) = (HahnSeries.single (0 : ℤ) 1).coeff k
      rw [HahnSeries.coeff_single]
      by_cases hk : k = 0
      · subst hk; simp
      · rw [ite_eq_right (by omega : 2 * k ≠ 0), ite_eq_right hk]
    · simp only [one_ne_zero, ↓reduceIte, Nat.cast_one, HahnSeries.coeff_zero]
      exact ite_eq_right (by omega : 2 * k + 1 ≠ 0)
  constructor
  · intro hall hc1
    obtain ⟨x₀, x₁, hx₀, hx₁, hxeq⟩ := hall (HahnSeries.single 1 1)
      (m_ideal_subset_O_sub 1 (single_mem_m_ideal 1 le_rfl))
    have h1 := congrArg (cartierCoord 2 ⟨1, by omega⟩) hxeq
    rw [cartierCoord_add, ← one_mul (x₀ ^ 2), cartierCoord_mul_pow_p, cartierCoord_mul_pow_p,
      hcar1, ite_eq_right (by decide : (1 : ℕ) ≠ 0), zero_mul, zero_add] at h1
    have hcoeff0 := congrArg (fun f : K 2 => f.coeff 0) h1
    have hz1_m1 : cartierCoord 2 ⟨1, by omega⟩ z ∈ m_ideal 2 1 := by
      rw [mem_m_ideal_iff_coeff_lt_zero]
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0; rw [cartierCoord_coeff]; simpa using hc1
      · exact (mem_O_sub_iff_coeff_neg_zero _).mp hz1O k (by omega)
    have hprod_m1 : cartierCoord 2 ⟨1, by omega⟩ z * x₁ ∈ m_ideal 2 1 := by
      rw [mul_comm]; exact mul_O_mem_m_ideal hx₁ hz1_m1
    rw [(mem_m_ideal_iff_coeff_lt_zero 1 _).mp hprod_m1 0 (by norm_num),
      cartierCoord_coeff, HahnSeries.coeff_single] at hcoeff0
    simp at hcoeff0
  · intro hc1 y hyO
    have hz1_unit : cartierCoord 2 ⟨1, by omega⟩ z ∈ O_units 2 := by
      change (cartierCoord 2 ⟨1, by omega⟩ z).orderTop = wt 0
      have hne : cartierCoord 2 ⟨1, by omega⟩ z ≠ 0 := by
        intro h0
        have hc := congrArg (fun f : K 2 => f.coeff 0) h0
        rw [cartierCoord_coeff, HahnSeries.coeff_zero] at hc
        exact hc1 (by simpa using hc)
      have hge : 0 ≤ (cartierCoord 2 ⟨1, by omega⟩ z).order := by
        have h : wt 0 ≤ (cartierCoord 2 ⟨1, by omega⟩ z).orderTop := hz1O
        rwa [orderTop_eq_wt_order hne, wt_le_wt] at h
      have hle : (cartierCoord 2 ⟨1, by omega⟩ z).order ≤ 0 := by
        by_contra hgt
        have hc := HahnSeries.coeff_eq_zero_of_lt_order (x := cartierCoord 2 ⟨1, by omega⟩ z) (i := (0 : ℤ)) (by omega)
        rw [cartierCoord_coeff] at hc; exact hc1 (by simpa using hc)
      rw [orderTop_eq_wt_order hne, show (cartierCoord 2 ⟨1, by omega⟩ z).order = (0 : ℤ) by omega]
    have hinvO : (cartierCoord 2 ⟨1, by omega⟩ z)⁻¹ ∈ O_sub 2 :=
      O_units_subset_O_sub (inv_mem_O_units hz1_unit)
    have hne1 : cartierCoord 2 (1 : Fin 2) z ≠ 0 := O_units_ne_zero hz1_unit
    have hy0O := (cartier_mem_O_sub_iff y).mp hyO ⟨0, by omega⟩
    have hy1O := (cartier_mem_O_sub_iff y).mp hyO ⟨1, by omega⟩
    have hz0O := (cartier_mem_O_sub_iff z).mp hzO ⟨0, by omega⟩
    let x₁ : K 2 := (cartierCoord 2 ⟨1, by omega⟩ z)⁻¹ * cartierCoord 2 ⟨1, by omega⟩ y
    let x₀ : K 2 := cartierCoord 2 ⟨0, by omega⟩ y - cartierCoord 2 ⟨0, by omega⟩ z * x₁
    have hx₁O : x₁ ∈ O_sub 2 := mul_mem_O_sub hinvO hy1O
    have hx₀O : x₀ ∈ O_sub 2 := sub_mem_O_sub hy0O (mul_mem_O_sub hz0O hx₁O)
    refine ⟨x₀, x₁, hx₀O, hx₁O, ?_⟩
    rw [cartier_eq_iff (p := 2)]
    intro r
    rw [cartierCoord_add, ← one_mul (x₀ ^ 2), cartierCoord_mul_pow_p, cartierCoord_mul_pow_p, hcar1]
    fin_cases r
    · simp only [Fin.zero_eta, ↓reduceIte, one_mul, x₀]; ring
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, zero_mul, zero_add, x₁]
      rw [← mul_assoc, mul_inv_cancel₀ hne1, one_mul]

/-- **THEOREM 3B.2a (Global Odd-Prime `z`-Twisted Bilinear Criterion — ALL Odd `p ≥ 3`):**
For EVERY odd prime `p ≥ 3` and EVERY unit `z ∈ 𝒪_Kˣ`,
$$(\exists U, V \in \mathbb{F}_p((t)),\; U \equiv t^{-1} \land V \equiv t^{-1} \land z t U V \equiv 0 \pmod{\wp}) \iff z.\mathrm{coeff}\; 1 = 0!$$
(When `z₁ ≠ 0`, NO solution exists anywhere in `K × K` at ANY pole depth; when `z₁ = 0`, an explicit
depth-`p` witness `U = t⁻ᵖ`, `V = z⁻¹(z₀ t⁻¹ - z₀ t^{p-2})` solves it immediately — showing the
unbounded-pole bilinear-`z` probe collapses strictly to a 1-digit jet condition!) -/
theorem imperfect_odd_p_global_bilinear_z_iff (hp3 : 3 ≤ p) {z : K p} (hz : z ∈ O_units p) :
    (∃ U V : K p,
      ASEq p U (HahnSeries.single (-1) 1) ∧
      ASEq p V (HahnSeries.single (-1) 1) ∧
      ASEq p (z * HahnSeries.single 1 1 * (U * V)) 0) ↔ z.coeff 1 = 0 := by
  have hzO : z ∈ O_sub p := O_units_subset_O_sub hz
  have hz_ne : z ≠ 0 := O_units_ne_zero hz
  have hz_ord : z.order = 0 := (order_eq_of_orderTop_eq_wt hz).2
  have hz0_ne : z.coeff 0 ≠ 0 := by rw [← hz_ord]; exact coeff_order_ne_zero' hz_ne
  have hnot_dvd1 : ¬ (p : ℤ) ∣ (1 : ℤ) := by exact_mod_cast (Fact.out : p.Prime).not_dvd_one
  have hdich : ∀ X : K p, ASEq p X (HahnSeries.single (-1) 1) →
      (∃ m ∈ m_ideal p 1, X = HahnSeries.single (-1) 1 + m) ∨
      (∃ N : ℕ, 1 ≤ N ∧ X.orderTop = wt (-((p * N : ℕ) : ℤ)) ∧
        X.coeff (-((p * N : ℕ) : ℤ)) ≠ 0 ∧ X.coeff (1 - ((p * N : ℕ) : ℤ)) = 0) := by
    intro X ⟨w, hw⟩
    have hX : X = HahnSeries.single (-1) 1 + wp p w := by linear_combination -hw
    by_cases hwO : w ∈ O_sub p
    · exact Or.inl ⟨wp p w, wp_mem_m_ideal_of_mem_O hwO, hX⟩
    · obtain ⟨hw_ne, hw_neg, hwp_o⟩ := orderTop_wp_of_not_mem_O hwO
      let N : ℕ := (-w.order).toNat
      have hN1 : 1 ≤ N := by omega
      have hw_ord : w.order = -(N : ℤ) := by dsimp only [N]; omega
      have hwp_o' : (wp p w).orderTop = wt (-((p * N : ℕ) : ℤ)) := by
        rw [hwp_o, hw_ord]; congr 1; push_cast; ring
      have hXo : X.orderTop = wt (-((p * N : ℕ) : ℤ)) := by
        rw [hX, add_comm]
        exact orderTop_add_eq_wt_of_lt hwp_o' (by
          rw [orderTop_single_wt one_ne_zero, wt_le_wt]
          have : 3 ≤ p * N := by nlinarith
          omega)
      obtain ⟨hX_ne, hX_ord⟩ := order_eq_of_orderTop_eq_wt hXo
      have hcoeff_top : X.coeff (-((p * N : ℕ) : ℤ)) ≠ 0 := by
        rw [← hX_ord]; exact coeff_order_ne_zero' hX_ne
      have hcoeff_next : X.coeff (1 - ((p * N : ℕ) : ℤ)) = 0 := by
        have hne_neg1 : 1 - ((p * N : ℕ) : ℤ) ≠ -1 := by
          have : 3 ≤ p * N := by nlinarith
          omega
        rw [hX, HahnSeries.coeff_add, HahnSeries.coeff_single, ite_eq_right hne_neg1, zero_add]
        change (w ^ p - w).coeff (1 - ((p * N : ℕ) : ℤ)) = 0
        rw [HahnSeries.coeff_sub, coeff_pow_p]
        have hnd : ¬ (p : ℤ) ∣ (1 - ((p * N : ℕ) : ℤ)) := by
          intro h
          have : (p : ℤ) ∣ (1 : ℤ) := by
            have heq : (1 : ℤ) = (1 - ((p * N : ℕ) : ℤ)) + (p : ℤ) * (N : ℤ) := by push_cast; ring
            rw [heq]; exact dvd_add h (dvd_mul_right _ _)
          exact hnot_dvd1 this
        rw [ite_eq_right hnd, zero_sub, neg_eq_zero]
        apply HahnSeries.coeff_eq_zero_of_lt_order
        rw [hw_ord]
        have : 2 * N < p * N := by nlinarith
        push_cast; omega
      exact Or.inr ⟨N, hN1, hXo, hcoeff_top, hcoeff_next⟩
  constructor
  · rintro ⟨U, V, hU, hV, hUV⟩
    by_contra hz1_ne
    have hUV0 : ASZero p (z * HahnSeries.single 1 1 * (U * V)) := by
      simpa [ASEq, sub_zero] using hUV
    have ht_o : (HahnSeries.single 1 (1 : ZMod p) : K p).orderTop = wt 1 :=
      orderTop_single_wt one_ne_zero
    -- Helper for the mixed case `X` has deep pole `-p N` with `X.coeff (1 - p N) = 0`, `Y = t⁻¹ + m`!
    have hmixed : ∀ (X Y : K p) (N : ℕ) (m : K p), 1 ≤ N → m ∈ m_ideal p 1 →
        X.orderTop = wt (-((p * N : ℕ) : ℤ)) →
        X.coeff (-((p * N : ℕ) : ℤ)) ≠ 0 → X.coeff (1 - ((p * N : ℕ) : ℤ)) = 0 →
        Y = HahnSeries.single (-1) 1 + m →
        ¬ ASZero p (z * HahnSeries.single 1 1 * (X * Y)) := by
      intro X Y N m hN1 hm hXo hX_top hX_next hY_eq hAS
      let W : K p := z * (HahnSeries.single 1 1 * Y)
      have hP_eq : z * HahnSeries.single 1 1 * (X * Y) = W * X := by dsimp only [W]; ring
      rw [hP_eq] at hAS
      have htY : HahnSeries.single 1 (1 : ZMod p) * Y = 1 + HahnSeries.single 1 1 * m := by
        rw [hY_eq, mul_add, HahnSeries.single_mul_single, one_mul]
        norm_num
      have htm_m2 : HahnSeries.single 1 (1 : ZMod p) * m ∈ m_ideal p 2 := by
        exact mul_mem_m_ideal (m := 1) (n := 1) (single_mem_m_ideal (p := p) 1 le_rfl) hm
      have hW_eq : W = z + z * (HahnSeries.single 1 1 * m) := by dsimp only [W]; rw [htY, mul_add, mul_one]
      have hW_o : W.orderTop = wt 0 := by
        rw [hW_eq]
        exact orderTop_add_eq_wt_of_lt hz ((wt_le_wt.mpr (by norm_num)).trans (mul_O_mem_m_ideal hzO htm_m2))
      have hW_split : W - (HahnSeries.C (z.coeff 0) + HahnSeries.single 1 (z.coeff 1)) ∈ m_ideal p 2 := by
        rw [mem_m_ideal_iff_coeff_lt_zero]
        intro k hk
        rw [hW_eq, HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_add,
          (mem_m_ideal_iff_coeff_lt_zero 2 _).mp (mul_O_mem_m_ideal hzO htm_m2) k hk, add_zero,
          HahnSeries.C_apply, HahnSeries.coeff_single, HahnSeries.coeff_single]
        have hk' : k < 0 ∨ k = 0 ∨ k = 1 := by omega
        rcases hk' with hneg | rfl | rfl
        · rw [(mem_O_sub_iff_coeff_neg_zero z).mp hzO k hneg,
            ite_eq_right (by omega : k ≠ 0), ite_eq_right (by omega : k ≠ 1)]; simp
        · simp
        · simp
      let RW : K p := W - (HahnSeries.C (z.coeff 0) + HahnSeries.single 1 (z.coeff 1))
      let u₀ : ZMod p := X.coeff (-((p * N : ℕ) : ℤ))
      let RX : K p := X - HahnSeries.single (-((p * N : ℕ) : ℤ)) u₀
      have hRX_ge : wt (2 - ((p * N : ℕ) : ℤ)) ≤ RX.orderTop := by
        by_cases hRX0 : RX = 0
        · rw [hRX0, HahnSeries.orderTop_zero]; exact le_top
        · rw [orderTop_eq_wt_order hRX0, wt_le_wt]
          by_contra hlt
          have hord_lt : RX.order < 2 - ((p * N : ℕ) : ℤ) := by omega
          have h0 : RX.coeff RX.order = 0 := by
            have hc : RX.order < -((p * N : ℕ) : ℤ) ∨ RX.order = -((p * N : ℕ) : ℤ) ∨
                RX.order = 1 - ((p * N : ℕ) : ℤ) := by omega
            have hrew : RX.coeff RX.order = X.coeff RX.order -
                (HahnSeries.single (-((p * N : ℕ) : ℤ)) u₀).coeff RX.order := HahnSeries.coeff_sub
            rw [hrew, HahnSeries.coeff_single]
            rcases hc with hlt2 | heq | heq
            · rw [coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (wt_lt_wt.mpr hlt2) hXo.ge),
                ite_eq_right (by omega), sub_zero]
            · rw [heq, ite_eq_left rfl]; dsimp only [u₀]; exact sub_self _
            · rw [heq, hX_next, ite_eq_right (by omega), sub_zero]
          exact coeff_order_ne_zero' hRX0 h0
      have hWX_o : (W * X).orderTop = wt (-((p * N : ℕ) : ℤ)) := by
        rw [HahnSeries.orderTop_mul, hW_o, hXo, ← wt_add, zero_add]
      have hWX_coeff : (W * X).coeff (1 - ((p * N : ℕ) : ℤ)) = z.coeff 1 * u₀ := by
        have hdecomp : W * X =
            HahnSeries.single (-((p * N : ℕ) : ℤ)) (z.coeff 0 * u₀) +
            HahnSeries.single (1 - ((p * N : ℕ) : ℤ)) (z.coeff 1 * u₀) +
            ((HahnSeries.C (z.coeff 0) + HahnSeries.single 1 (z.coeff 1)) * RX + RW * X) := by
          have hW_rew : W = (HahnSeries.C (z.coeff 0) + HahnSeries.single 1 (z.coeff 1)) + RW := by
            dsimp only [RW]; ring
          have hX_rew : X = HahnSeries.single (-((p * N : ℕ) : ℤ)) u₀ + RX := by
            dsimp only [RX]; ring
          have hm1 : (HahnSeries.C (z.coeff 0) : K p) * HahnSeries.single (-((p * N : ℕ) : ℤ)) u₀ =
              HahnSeries.single (-((p * N : ℕ) : ℤ)) (z.coeff 0 * u₀) := by
            rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add]
          have hm2 : (HahnSeries.single 1 (z.coeff 1) : K p) * HahnSeries.single (-((p * N : ℕ) : ℤ)) u₀ =
              HahnSeries.single (1 - ((p * N : ℕ) : ℤ)) (z.coeff 1 * u₀) := by
            rw [HahnSeries.single_mul_single, sub_eq_add_neg]
          calc W * X = ((HahnSeries.C (z.coeff 0) + HahnSeries.single 1 (z.coeff 1)) + RW) * X := by
                conv_lhs => rw [hW_rew]
            _ = (HahnSeries.C (z.coeff 0) + HahnSeries.single 1 (z.coeff 1)) *
                  (HahnSeries.single (-((p * N : ℕ) : ℤ)) u₀ + RX) + RW * X := by
                rw [add_mul]; conv_lhs => arg 1; arg 2; rw [hX_rew]
            _ = _ := by rw [mul_add, add_mul, hm1, hm2]; ring
        have hrem_ge : wt (2 - ((p * N : ℕ) : ℤ)) ≤
            ((HahnSeries.C (z.coeff 0) + HahnSeries.single 1 (z.coeff 1)) * RX + RW * X).orderTop := by
          have hhead_O : HahnSeries.C (z.coeff 0) + HahnSeries.single 1 (z.coeff 1) ∈ O_sub p :=
            add_mem_O_sub (C_mem_O_sub _) (m_ideal_subset_O_sub 1 (single_mem_m_ideal _ le_rfl))
          refine wt_le_orderTop_add_same ?_ ?_
          · have h := wt_le_orderTop_mul hhead_O hRX_ge
            rwa [zero_add] at h
          · have h := wt_le_orderTop_mul hW_split hXo.ge
            exact (wt_le_wt.mpr (by omega)).trans h
        rw [hdecomp, HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_single,
          ite_eq_right (by omega : 1 - ((p * N : ℕ) : ℤ) ≠ -((p * N : ℕ) : ℤ)), zero_add,
          HahnSeries.coeff_single_same,
          coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (wt_lt_wt.mpr (by omega)) hrem_ge), add_zero]
      -- Apply `laurent_coeff_neg_eq_of_asEq` at `m = p * N - 1` (`¬ p ∣ m`)!
      let m_ray : ℕ := p * N - 1
      have hpn3 : 3 ≤ p * N := by nlinarith
      have hm_eq : m_ray + 1 = p * N := by dsimp only [m_ray]; omega
      have hm_ge1 : 1 ≤ m_ray := by omega
      have hm_nd : ¬ p ∣ m_ray := by
        intro hd
        have : p ∣ 1 := by
          have hd2 : p ∣ m_ray + 1 := by rw [hm_eq]; exact dvd_mul_right p N
          exact (Nat.dvd_add_right hd).mp hd2
        exact (Fact.out : p.Prime).not_dvd_one this
      have hWX_ray_zero : ∀ k : ℕ, 1 ≤ k → (W * X).coeff (-((m_ray * p ^ k : ℕ) : ℤ)) = 0 := by
        intro k hk
        apply coeff_eq_zero_of_lt_orderTop
        refine lt_of_lt_of_le (wt_lt_wt.mpr ?_) hWX_o.ge
        have hpk : p ≤ p ^ k := Nat.le_self_pow (by omega) p
        have hlt_nat : p * N < m_ray * p ^ k := by
          have h1 : p * N < m_ray * p := by nlinarith
          exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left m_ray hpk)
        have hlt_z : ((p * N : ℕ) : ℤ) < ((m_ray * p ^ k : ℕ) : ℤ) := by exact_mod_cast hlt_nat
        linarith
      have h0eq := laurent_coeff_neg_eq_of_asEq (p := p) hm_ge1 hm_nd hWX_ray_zero
        (fun _ _ => HahnSeries.coeff_zero) (by simpa [ASEq, sub_zero] using hAS : ASEq p (W * X) 0)
      rw [show -(m_ray : ℤ) = 1 - ((p * N : ℕ) : ℤ) by dsimp only [m_ray]; omega,
        hWX_coeff, HahnSeries.coeff_zero] at h0eq
      exact mul_ne_zero hz1_ne hX_top h0eq
    rcases hdich U hU with ⟨m₁, hm₁, hU_eq⟩ | ⟨N₁, hN₁, hUo, hU_top, hU_next⟩
    · rcases hdich V hV with ⟨m₂, hm₂, hV_eq⟩ | ⟨N₂, hN₂, hVo, hV_top, hV_next⟩
      · -- Both `t⁻¹ + m`: `order(z * t * U * V) = -1`, impossible!
        have hUo : U.orderTop = wt (-1) := by
          rw [hU_eq]; exact orderTop_add_eq_wt_of_lt (orderTop_single_wt one_ne_zero) ((wt_le_wt.mpr (by norm_num)).trans hm₁)
        have hVo : V.orderTop = wt (-1) := by
          rw [hV_eq]; exact orderTop_add_eq_wt_of_lt (orderTop_single_wt one_ne_zero) ((wt_le_wt.mpr (by norm_num)).trans hm₂)
        have hPo : (z * HahnSeries.single 1 1 * (U * V)).orderTop = wt (-1) := by
          rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul,
            hz, ht_o, hUo, hVo, ← wt_add, ← wt_add, ← wt_add]; norm_num
        obtain ⟨hne, ho⟩ := order_eq_of_orderTop_eq_wt hPo
        exact not_asZero_of_order_neg_not_dvd hne (by rw [ho]; norm_num)
          (by rw [ho, dvd_neg]; exact hnot_dvd1) hUV0
      · -- `U = t⁻¹ + m₁`, `V` deep pole `-p N₂`!
        rw [mul_comm U V] at hUV0
        exact hmixed V U N₂ m₁ hN₂ hm₁ hVo hV_top hV_next hU_eq hUV0
    · rcases hdich V hV with ⟨m₂, hm₂, hV_eq⟩ | ⟨N₂, hN₂, hVo, _, _⟩
      · -- `U` deep pole `-p N₁`, `V = t⁻¹ + m₂`!
        exact hmixed U V N₁ m₂ hN₁ hm₂ hUo hU_top hU_next hV_eq hUV0
      · -- Both deep poles `-p N₁, -p N₂`: `order = 1 - p(N₁ + N₂) < 0`, `¬ p ∣ order`!
        have hPo : (z * HahnSeries.single 1 1 * (U * V)).orderTop =
            wt (1 - ((p * (N₁ + N₂) : ℕ) : ℤ)) := by
          rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul,
            hz, ht_o, hUo, hVo, ← wt_add, ← wt_add, ← wt_add]
          congr 1; push_cast; ring
        obtain ⟨hne, ho⟩ := order_eq_of_orderTop_eq_wt hPo
        have hneg : (z * HahnSeries.single 1 1 * (U * V)).order < 0 := by
          rw [ho]; have : 6 ≤ p * (N₁ + N₂) := by nlinarith
          omega
        have hnd : ¬ (p : ℤ) ∣ (z * HahnSeries.single 1 1 * (U * V)).order := by
          rw [ho]; intro h
          have : (p : ℤ) ∣ (1 : ℤ) := by
            have heq : (1 : ℤ) = (1 - ((p * (N₁ + N₂) : ℕ) : ℤ)) + (p : ℤ) * ((N₁ + N₂ : ℕ) : ℤ) := by
              push_cast; ring
            rw [heq]; exact dvd_add h (dvd_mul_right _ _)
          exact hnot_dvd1 this
        exact not_asZero_of_order_neg_not_dvd hne hneg hnd hUV0
  · intro hz1
    let z₀ : ZMod p := z.coeff 0
    let U : K p := HahnSeries.single (-(p : ℤ)) 1
    let V : K p := z⁻¹ * (HahnSeries.single (-1) z₀ - HahnSeries.single ((p - 2 : ℕ) : ℤ) z₀)
    refine ⟨U, V, by simpa [U] using asEq_single_neg_p_pow (p := p) 1 1, ?_, ?_⟩
    · -- Show `V - t⁻¹ ∈ m_ideal p 1 ⊆ ℘(K)`!
      have hz_sub_m2 : z - HahnSeries.C z₀ ∈ m_ideal p 2 := by
        rw [mem_m_ideal_iff_coeff_lt_zero]
        intro k hk
        rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single]
        have hk' : k < 0 ∨ k = 0 ∨ k = 1 := by omega
        rcases hk' with hneg | rfl | rfl
        · rw [(mem_O_sub_iff_coeff_neg_zero z).mp hzO k hneg, ite_eq_right (by omega), sub_zero]
        · simp [z₀]
        · rw [hz1, ite_eq_right (by norm_num), sub_zero]
      have hV_diff : V - HahnSeries.single (-1) 1 =
          z⁻¹ * (-(z - HahnSeries.C z₀) * HahnSeries.single (-1) 1 -
            HahnSeries.single ((p - 2 : ℕ) : ℤ) z₀) := by
        dsimp only [V]
        have hCz : (HahnSeries.C z₀ : K p) * HahnSeries.single (-1) 1 = HahnSeries.single (-1) z₀ := by
          rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
        calc z⁻¹ * (HahnSeries.single (-1) z₀ - HahnSeries.single ((p - 2 : ℕ) : ℤ) z₀) - HahnSeries.single (-1) 1
            = z⁻¹ * (HahnSeries.single (-1) z₀ - HahnSeries.single ((p - 2 : ℕ) : ℤ) z₀) -
              (z⁻¹ * z) * HahnSeries.single (-1) 1 := by rw [inv_mul_cancel₀ hz_ne, one_mul]
          _ = z⁻¹ * (-(z - HahnSeries.C z₀) * HahnSeries.single (-1) 1 -
              HahnSeries.single ((p - 2 : ℕ) : ℤ) z₀) := by rw [neg_mul, sub_mul, hCz]; ring
      change ASZero p (V - HahnSeries.single (-1) 1)
      rw [hV_diff]
      apply asZero_of_mem_m
      apply mul_O_mem_m_ideal (O_units_subset_O_sub (inv_mem_O_units hz))
      refine sub_mem_m_ideal ?_ (single_mem_m_ideal z₀ (by omega))
      change wt 1 ≤ (-(z - HahnSeries.C z₀) * HahnSeries.single (-1) 1).orderTop
      rw [neg_mul, HahnSeries.orderTop_neg]
      exact (wt_le_wt.mpr (by norm_num)).trans
        (wt_le_orderTop_mul hz_sub_m2 (orderTop_single_wt (a := (-1 : ℤ)) one_ne_zero).ge)
    · -- Show `z * t * (U * V) = wp p (single (-1) z₀)`!
      change ASZero p (z * HahnSeries.single 1 1 * (U * V) - 0)
      rw [sub_zero]
      have heq : z * HahnSeries.single 1 1 * (U * V) = wp p (HahnSeries.single (-1) z₀) := by
        dsimp only [U, V]
        have hzinv : z * HahnSeries.single 1 1 *
            (HahnSeries.single (-(p : ℤ)) 1 * (z⁻¹ * (HahnSeries.single (-1) z₀ - HahnSeries.single ((p - 2 : ℕ) : ℤ) z₀))) =
            HahnSeries.single 1 1 * (HahnSeries.single (-(p : ℤ)) 1 *
              (HahnSeries.single (-1) z₀ - HahnSeries.single ((p - 2 : ℕ) : ℤ) z₀)) := by
          calc _ = (z * z⁻¹) * (HahnSeries.single 1 1 * (HahnSeries.single (-(p : ℤ)) 1 *
                  (HahnSeries.single (-1) z₀ - HahnSeries.single ((p - 2 : ℕ) : ℤ) z₀))) := by ring
            _ = _ := by rw [mul_inv_cancel₀ hz_ne, one_mul]
        rw [hzinv]
        simp only [mul_sub, HahnSeries.single_mul_single, one_mul, wp_single_neg1]
        have hp_cast : ((p - 2 : ℕ) : ℤ) = (p : ℤ) - 2 := by omega
        rw [hp_cast, show (1 : ℤ) + (-(p : ℤ) + -1) = -(p : ℤ) by ring,
          show (1 : ℤ) + (-(p : ℤ) + ((p : ℤ) - 2)) = -1 by ring]
      exact ⟨HahnSeries.single (-1) z₀, heq.symm⟩

/-- **THEOREM 3B.2b (Exact Unbounded-Pole `R₁ ∩ R_z` Collapse Law — ALL Primes `p ≥ 2`):**
For EVERY prime `p ≥ 2` and EVERY `z ∈ 𝒪_K` with `z.coeff 1 ≠ 0` (whether polynomial, rational,
algebraic, or transcendental!), EVERY `y ∈ K p` satisfying `y ∈ ℘(K) ∧ z * y ∈ ℘(K)` lies in `𝔪_K`!
That is, `(R₁ ∩ R_z) / 𝔪_K = {0}` identically, proving total blindness of `R₁ ∩ R_z` to algebraicity! -/
theorem unbounded_pole_R1_inter_Rz_trivial_of_coeff1_ne_zero {z : K p} (hzO : z ∈ O_sub p)
    (hz1 : z.coeff 1 ≠ 0) {y : K p} (hy : ASZero p y) (hzy : ASZero p (z * y)) :
    y ∈ m_ideal p 1 := by
  obtain ⟨u, rfl⟩ := hy
  by_cases huO : u ∈ O_sub p
  · exact wp_mem_m_ideal_of_mem_O huO
  · exfalso
    obtain ⟨_, hu_neg, hwp_o⟩ := orderTop_wp_of_not_mem_O huO
    have hz_sub_o : (z - HahnSeries.C (z.coeff 0)).orderTop = wt 1 := by
      have hne : z - HahnSeries.C (z.coeff 0) ≠ 0 := by
        intro h0
        have hc := congrArg (fun f : K p => f.coeff 1) h0
        rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single,
          ite_eq_right (by norm_num : (1 : ℤ) ≠ 0), sub_zero, HahnSeries.coeff_zero] at hc
        exact hz1 hc
      have hm1 : z - HahnSeries.C (z.coeff 0) ∈ m_ideal p 1 := by
        rw [mem_m_ideal_iff_coeff_lt_zero]
        intro k hk
        rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single]
        have hk' : k < 0 ∨ k = 0 := by omega
        rcases hk' with hneg | rfl
        · rw [(mem_O_sub_iff_coeff_neg_zero z).mp hzO k hneg, ite_eq_right (by omega), sub_zero]
        · simp
      have hge : 1 ≤ (z - HahnSeries.C (z.coeff 0)).order := by
        have h : wt 1 ≤ (z - HahnSeries.C (z.coeff 0)).orderTop := hm1
        rwa [orderTop_eq_wt_order hne, wt_le_wt] at h
      have hle : (z - HahnSeries.C (z.coeff 0)).order ≤ 1 := by
        by_contra hgt
        have hc := HahnSeries.coeff_eq_zero_of_lt_order (x := z - HahnSeries.C (z.coeff 0)) (i := (1 : ℤ)) (by omega)
        rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single,
          ite_eq_right (by norm_num : (1 : ℤ) ≠ 0), sub_zero] at hc
        exact hz1 hc
      have ho1 : (z - HahnSeries.C (z.coeff 0)).order = 1 := by omega
      rw [orderTop_eq_wt_order hne, ho1]
    have hAS : ASZero p ((z - HahnSeries.C (z.coeff 0)) * wp p u) := by
      rw [sub_mul]
      exact asZero_sub hzy (asZero_C_mul (z.coeff 0) ⟨u, rfl⟩)
    have hPo : ((z - HahnSeries.C (z.coeff 0)) * wp p u).orderTop = wt (1 + (p : ℤ) * u.order) := by
      rw [HahnSeries.orderTop_mul, hz_sub_o, hwp_o, ← wt_add]
    obtain ⟨hne, ho⟩ := order_eq_of_orderTop_eq_wt hPo
    have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).two_le
    have hneg : ((z - HahnSeries.C (z.coeff 0)) * wp p u).order < 0 := by rw [ho]; nlinarith
    have hnd : ¬ (p : ℤ) ∣ ((z - HahnSeries.C (z.coeff 0)) * wp p u).order := by
      rw [ho]; intro h
      have h1 : (p : ℤ) ∣ (1 : ℤ) := by
        have heq : (1 : ℤ) = (1 + (p : ℤ) * u.order) - (p : ℤ) * u.order := by ring
        rw [heq]; exact dvd_sub h (dvd_mul_right _ _)
      exact (Fact.out : p.Prime).not_dvd_one (Int.ofNat_dvd.mp h1)
    exact not_asZero_of_order_neg_not_dvd hne hneg hnd hAS

/-- **THEOREM 3B.2c (Exact `p`-th Power & Higher-Power `R₁ ∩ R_{w^p} ∩ R_{w^{2p}}` Identity — ALL Primes `p ≥ 2`):**
For EVERY prime `p ≥ 2` and ALL `w, u : K p`:
1. `w^p * ℘(u) ∈ ℘(K) ↔ (w - w^p) * u ∈ ℘(K)`;
2. `w^{2p} * ℘(u) ∈ ℘(K) ↔ (w^2 - w^{2p}) * u ∈ ℘(K)` (explaining why `R₁ ∩ R_{w^p} ∩ R_{w^{2p}}`
   collapses identically to `{0}` whenever `v(w - w^p) = 1`!). -/
theorem asZero_pow_p_mul_wp_iff (w u : K p) :
    ASZero p (w ^ p * wp p u) ↔ ASZero p ((w - w ^ p) * u) := by
  have hid : w ^ p * wp p u - (w - w ^ p) * u = wp p (w * u) := by
    dsimp only [wp]; rw [mul_pow]; ring
  constructor
  · intro h
    have hrew : (w - w ^ p) * u = w ^ p * wp p u - wp p (w * u) := by linear_combination -hid
    rw [hrew]; exact asZero_sub h ⟨w * u, rfl⟩
  · intro h
    have hrew : w ^ p * wp p u = (w - w ^ p) * u + wp p (w * u) := by linear_combination hid
    rw [hrew]; exact asZero_add h ⟨w * u, rfl⟩

theorem asZero_pow_2p_mul_wp_iff (w u : K p) :
    ASZero p (w ^ (2 * p) * wp p u) ↔ ASZero p ((w ^ 2 - w ^ (2 * p)) * u) := by
  have h1 : w ^ (2 * p) = (w ^ 2) ^ p := by rw [pow_mul]
  rw [h1]
  exact asZero_pow_p_mul_wp_iff (w ^ 2) u

end CartierDeInseparabilizationAndUnboundedPole

end MVLean.Research.LaurentDecidability.W7ImperfectBilinear
