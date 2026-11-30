# Wave 12 Pod 1 (`w12-wild-wn-staircase`) — Frontier B Report

**Module:** `MVLean/Research/LaurentDecidability/W12WildWnStaircase.lean` (`12,602` lines; `145` public declarations: `35 theorem`, `81 lemma`, `26 def`, `2 abbrev`, `1 structure`)  
**Python Probes:**
- `MVLean/Research/Wave12/wild_wn_staircase/probe1_separated_truncation_and_conics.py`
- `MVLean/Research/Wave12/wild_wn_staircase/probe2_grand_unified_wn_staircase.py`

---

## 1. Executive Summary

Wave 12 Pod 1 pushes Frontier B (North Star #3B) past Wave 11's sharp boundaries (`W11BivarCurveResolution`) on both assigned targets:

1. **Target 1A (#1 Global Headline — Closing `P(U) · S · (S + 1)` → 100% Unconditional All-Characteristic Plane Conics & All Singular Char-2 Weierstrass Cubics, All Witt Lengths `n ≥ 1`):**
   - Built the separated simple-fraction localization engine `SepRing L R β` (`L78`), proved exact simple-fraction decomposition (`exists_sepPF_decomp`, `L370`), Frobenius `U`-pullback Artin–Schreier–Witt reduction (`sep_exists_frob_asw_reduce_family`, `L1140`), and the scale-free **Uniform-Degree Laurent Truncation Theorem** (`sep_uniform_laurent_truncation_Wn`, `L4137`) powered by finite-window prime-to-`p` invertibility (`pf_unit_poles_window_val_bound`, `L2340`).
   - Proved the **Master Separated Punctured-Ball Theorem** (`rat2_separated_punctured_ball_Wn`, `L8017` — ALL `p ≥ 2`, ALL `n ≥ 1`, `hFinRes_E` only, **ZERO `IsHenselianVal`**) and glued it via an exact 4-chart cover (`0, 1, ∞, r`) to close the global separated denominator `G_U(U) · S · (S + 1)` (`rat2_separated_poly_S_Sadd1_global_Wn`, `L8131` — ALL `p ≥ 2`, ALL `n ≥ 1`, **ZERO `IsHenselianVal`**).
   - Composed `rat2_separated_poly_S_Sadd1_global_Wn` with Wave 11's exact global birational bijections (`char2_wild_conic_birational_reduction_to_separated` and `char2_wild_singular_weierstrass_birational_reduction_to_separated`) and `ASQuadExt L α` to close:
     - **`rat2_char2_wild_defect_conic_global_Wn`** (`L8504`, **ZERO `IsHenselianVal`**): the sole remaining wild-Arf char-2 defect conic `Y² + X Y + α X² + 1` for all `α ∉ ℘₂(L)`;
     - **`rat2_conic_char2_all_global_Wn`** (`L8702`): **100% unconditional ALL char-2 plane conics** (dropping Wave 11's `hArf` hypothesis!);
     - **`rat2_conic_all_char_global_Wn`** (`L8852`): **100% unconditional ALL-characteristic (`p ≥ 2`) plane conics, ALL Witt lengths `n ≥ 1`**;
     - **`rat2_char2_singular_weierstrass_global_Wn`** (`L9043`, **ZERO `IsHenselianVal`**): **100% unconditional ALL singular char-2 Weierstrass cubics `Y² + c₁ X Y + c₂ X² + X³`** (covering all cusps `c₁ = 0`, all wild non-split nodes `c₂/c₁² ∉ ℘₂(L)`, and all split nodes `c₂/c₁² ∈ ℘₂(L)`).

2. **Target 1B — Grand Unified All-Prime Wronskian Witt-Carry Staircase, Zero-Gap Defect-Ball Law, 2D Polydisc Max-Flooding (`t_eff = min(t_X, t_Y)`), 7 Concrete Wild Char-2/3 Benchmarks & Direct `NIP` Corollaries (ALL `p ≥ 2`, ALL `n ≥ 1`):**
   - Mechanized the exact all-prime Witt Teichmüller difference decomposition (`wnTeich_add_sub_coeff_exact`, `L9561`; `wnTeich_add_sub_coeff_decomp`, `L9682`), zero-carry coordinate isolation (`wnEq_wnLastVShift_of_init_val_lt_one`, `L9808`), and the **Grand Unified All-Prime Wronskian Witt-Carry Staircase**
     $$R_{k+1}(p) = \max_{j \ge 1,\; W_j \neq 0} \frac{(p^k + 1) g_0 - (p^k - 1) h_0 - v(W_j)}{j}$$
     with BOTH unconditional freeze above `R_{k+1}(p)` (`wronskian_witt_carry_staircase_freeze_Wn`, `L9981`) AND sharp constructive flooding of `ker(W_{k+1} → W_k)` below `R_{k+1}(p)` for ANY unique maximizer `j* ≥ 1`, including `p ∣ j*` (`wronskian_witt_carry_staircase_flood_Wn`, `L10284`).
   - Proved the **Universal All-Prime `(3/4) R₁(p)` Sharpness Boundary** (`wronskian_staircase_all_prime_tied_as_sharpness`, `L10589`) showing why the unique-maximizer hypothesis is exact for EVERY prime `p ≥ 2`: for `Q_p(X) = a^p - a^{2p-2} X + X^p`, `j = 1` and `j = p` tie at `R₁(p) = 2α`, Artin–Schreier cancellation drops `W₁` freeze strictly to `(3/2)α = (3/4) R₁(p)`, and `W₂` breaks the tie uniquely back to `j* = 1` at `R₂(p) = (p² - p + 2)α`.
   - Proved exact all-prime Frobenius invariance (`wronskian_staircase_frobenius_invariant`, `L10843`), Wronskian-zero `j* = 2` takeover (`wronskian_zero_j2_takeover_Wn`, `L10905`), the universal zero-gap defect-ball dichotomy in `W₁` (`universal_sharp_zero_gap_defect_ball_W1`, `L10953`), and the exact all-prime, all-length coupled diagonal nested affine filtration shelf `[R_{k+1} - (Δ - g₀), R_{k+1})` (`coupled_defect_ball_nested_affine_filtration_Wn`, `L11045`).
   - Proved the **General 2D Polydisc Max-Flooding Law `t_eff = min(t_X, t_Y)`** (`polydisc_2d_wronskian_max_flooding_Wn`, `L11565`) and 7 concrete wild char-2/3 curve benchmarks (`L11739`–`L12349`): char-2/3 purely inseparable polydiscs, smooth wild char-2 Weierstrass `Tie(1,3)` coupled AS tower, smooth wild char-3 Weierstrass cubic, non-separated wild elliptic `Y² + π X Y + X³ + π`, wild genus-2 hyperelliptic `Y² + π Y + X⁵ + π`, and blown-up singular `0/0` curve intersections.
   - Proved 6 direct **`NIP` (in fact stable under additive Witt translates)** corollaries (`L12404`–`L12576`) covering every global theorem of Section 3.

---

## 2. Verification & Zero-Tolerance Audit Summary

| Check | Command / Scope | Result |
|---|---|---|
| Lean typecheck | `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false MVLean/Research/LaurentDecidability/W12WildWnStaircase.lean` | **PASS** (exit `0`, `0` errors, `0` warnings, `0` info) |
| Module scale | `W12WildWnStaircase.lean` | `12,602` lines; `145` public decls (`35 theorem`, `81 lemma`, `26 def`, `2 abbrev`, `1 structure`) |
| Forbidden tokens | Case-insensitive, comment-inclusive grep for `sorry\|admit\|axiom\|opaque\|unsafe\|implemented_by\|native_decide\|partial\|maxHeartbeats\|set_option\|dbg_trace\|#print` | **0 hits** |
| Axiom audit | Exhaustive `#print axioms` on `145/145` public declarations via `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --stdin` | **145/145 CLEAN** (`⊆ {propext, Classical.choice, Quot.sound}`) |
| Python Probe 1 | `/opt/homebrew/bin/python3 -W error MVLean/Research/Wave12/wild_wn_staircase/probe1_separated_truncation_and_conics.py` | **PASS** (exit `0`, `0` warnings — Tests 1A/1B/1C, 2, 3 all PASS) |
| Python Probe 2 | `/opt/homebrew/bin/python3 -W error MVLean/Research/Wave12/wild_wn_staircase/probe2_grand_unified_wn_staircase.py` | **PASS** (exit `0`, `0` warnings — Tests 1, 2, 3, 4 all PASS) |
| Path ownership | `git status --short` | Strictly owned paths only (`W12WildWnStaircase.lean`, `Wave12/wild_wn_staircase/*`) |

---

## 3. Exact Mathematical Architecture & Scope Honesty

### 3.1 Target 1A: Separated Denominator Engine & Global All-Char Conics / Singular Cubics (Sections 1–3)

1. **Separated Simple-Fraction Ring (`Section 1`, `L66`–`L1346`):**
   - `SepRing L R β := Localization.Away (sepDenomPoly (R := R) β)` (`L78`), where `sepDenomPoly β = X · ∏ l, (X - C (β l))` (`L73`) for distinct nonzero unit poles `β : Fin s → L`.
   - `exists_sepPF_decomp` (`L370`) proves every element of `SepRing L R β` decomposes into `SepPFData R s` (`L324`: constant + positive `T`-polynomial + negative `T`-powers + pole parts at `T - β l`).
   - `sep_exists_frob_asw_reduce_family` (`L1140`) pulls back any finite family in `W_n(SepRing L (Localization.Away G_U) β)` along a single `U`-Frobenius power `M` into `Z_const(U) + R_prim(T, U) + ℘_n(H)` with `IsSepPFPrimReduced p (R_prim c i)` (only prime-to-`p` negative `T`-exponents and pole orders).
2. **Uniform-Degree Laurent Truncation (`Section 2`, `L1347`–`L4326`):**
   - Why naive per-ball Laurent truncation fails: the valuation gap at a defect ball `B(t₀, v(t₀))` can make pole remainders arbitrarily small ONLY at degree `K` depending on `v(t₀)` unless the simple-fraction coefficients are bounded uniformly in `v(t₀)`!
   - **`pf_unit_poles_window_val_bound`** (`L2340`, adapted from `@helper-bee` `#248`): when `β_l` are units with distinct residues (`hβ_unit`, `hβ_sep`), the prime-to-`p` Taylor coefficient map from unit-pole principal parts of total degree `≤ B` into a fixed finite window `{k ∈ [D+1, D+K_win] : p ∤ k}` has full column rank over the residue field `k_L` (using Vandermonde / Frobenius-twisted binomial invertibility). Hence bounding the prime-to-`p` Taylor window yields a **scale-free** lower bound on all unit-pole coefficients!
   - **`sep_uniform_laurent_truncation_Wn`** (`L4137`): inducts across Witt coordinates `0, ..., n - 1` using `HasLaurGaussGe` (`L2637`), `wn_sub_val_lt_one_linear` (`L2886`), `sep_collapsed_pf_coord0_bound` (`L3267`), and `sep_collapsed_pf_coeff_bounds_aux` (`L3698`) to produce a **SINGLE uniform truncation degree `K_unif`** (depending ONLY on `p, n, s, D_max` — completely independent of `(t₀, u₀)` and of the coefficients of `R_data`!) such that whenever the `SepRing` Witt vector collapses on `B(t₀, v(t₀))` (`v(t₀) > 0`), it agrees modulo `℘_n(L)` on ALL of `B(t₀, v(t₀))` with its fixed degree-`K_unif` Laurent truncation `sepPFTruncLaur β K_unif`.
3. **Master Separated Engine & Global Consequences (`Section 3`, `L4327`–`L9360`):**
   - **`rat2_separated_punctured_ball_Wn`** (`L8017`): combines Step-2a `SepRing` Frobenius reduction (`M₁`), Theorem 2A uniform truncation (`K_unif`), Step-2c Laurent Frobenius reduction (`M₂`), open-annulus & critical-sphere `R`-rigidity over `(E, vE)`, and bad-`U`-ball shifted 2D/1D charts (`u = u_b + w` and `u = u_b`). Requires `hHensel`, `hHensel_E`, `hNontriv`, `hFinRes_E`, and splitting of `G_U` over a finite perfect extension `(E, vE)`; requires **ZERO `IsHenselianVal`** and does **NOT** need `hFinResidue` on `L` (`hFinRes_L` is derived directly from `hFinRes_E`).
   - **`rat2_separated_poly_S_Sadd1_global_Wn`** (`L8131`): covers `{(s, u) ∈ L² | G_U(u) · s · (s + 1) ≠ 0}` globally by four `SepRing` punctured-ball charts:
     - Chart `0`: `s = t` (`v(t) > 0`, unit pole `β = ![-1]`),
     - Chart `1`: `s = -1 + t` (`v(t) > 0`, unit pole `β = ![1]`),
     - Chart `∞`: `s = t⁻¹` (`v(t) > 0`, unit pole `β = ![-1]`),
     - Chart `r` (`r ∈ R` finite residue representatives with `v(r) = 0, v(r+1) = 0`, using `hFinResidue`): `s = r + t` (`v(t) > 0`, two separated unit poles `β = ![-r, -(r + 1)]`).
     Requires **ZERO `IsHenselianVal`**!
   - **`rat2_char2_wild_defect_conic_global_Wn`** (`L8504`) and **`rat2_char2_singular_weierstrass_global_Wn`** (`L9043`): combine `rat2_separated_poly_S_Sadd1_global_Wn` with Wave 11's exact global birational bijections (`char2_wild_conic_birational_reduction_to_separated` and `char2_wild_singular_weierstrass_birational_reduction_to_separated`) and `ASQuadExt L α` (`E = L[θ]/(θ² + θ + α)`), plus the 1D boundary strata (`x = 0`, `x = 1`, `y = 0`) and cusp/split-node normalizations. Both require **ZERO `IsHenselianVal`**!
   - **`rat2_conic_char2_all_global_Wn`** (`L8702`) and **`rat2_conic_all_char_global_Wn`** (`L8852`): combine `rat2_char2_wild_defect_conic_global_Wn` with Wave 11's `rat2_conic_char2_tame_arf_global_Wn` and `rat2_conic_odd_char_global_Wn`. **Scope honesty note:** `IsHenselianVal v` appears in these two unified theorems *solely* because it is inherited from Wave 11's tame-Arf and odd-characteristic plane conic theorems; the new wild-Arf char-2 defect conic branch itself uses ZERO `IsHenselianVal`.

### 3.2 Target 1B: Grand Unified All-Prime Wronskian Witt-Carry Staircase & 2D Polydiscs (Sections 4–5)

1. **Exact All-Prime Witt Carry Calculus (`Section 4.1–4.2`, `L9361`–`L9973`):**
   - `wnTeich_add_sub_coeff_exact` (`L9561`) and `wnTeich_add_sub_coeff_decomp` (`L9682`, mechanized from `@helper-bee` `#248`): for EVERY prime `p ≥ 2` and every Witt coordinate `k`,
     $$([a + \delta]_{k+1} - [a]_{k+1})_k = a^{p^k - 1} \delta + \sum_{r=2}^{p^k} c_{k, r} \, a^{p^k - r} \delta^r \quad (c_{k, r} \in \mathbb{Z}).$$
   - `wnEq_wnLastVShift_of_init_val_lt_one` (`L9808`): whenever `v(x_i) < 1` for all `i < k`, `x ≡ V^k([x_k]_1) (mod ℘_{k+1})` with ZERO carry distortion of coordinate `k`, reducing `W_{k+1}` flooding inside `ker(W_{k+1} → W_k)` to exact coordinate-`k` `ASEq p`.
2. **Grand Unified All-Prime Staircase Freeze & Flooding (`Section 4.3`, `L9974`–`L10572`):**
   - `wronskian_witt_carry_staircase_freeze_Wn` (`L9981`): unconditional freeze of `W_{k+1}` for ALL `p ≥ 2`, ALL `k ≥ 0`, `R ≥ R_{k+1}(p)` (**ZERO `IsHenselianVal`, ZERO `PerfectRing`**).
   - `wronskian_witt_carry_staircase_flood_Wn` (`L10284`): for ANY `p ≥ 2`, ANY `k ≥ 0`, and ANY unique maximizing index `j* ≥ 1` (writing `j* = p^r · m` with `p ∤ m`, handling both `p ∤ j*` and purely inseparable `p ∣ j*` uniformly via `frobInv p r`!), on `R_k(p) ≤ R < R_{k+1}(p)`, `W_k` freezes on `B(Y₀, R)` while `W_{k+1}` floods **100% of `ker(W_{k+1} → W_k)`** (**ZERO `IsHenselianVal`**).
3. **Sharpness, Frobenius Invariance, Wronskian-Zero Takeover, Zero-Gap `W₁`, and Coupled Diagonal Shelf (`Section 4.4`, `L10573`–`L11453`):**
   - `wronskian_staircase_all_prime_tied_as_sharpness` (`L10589`): unifies `@dreamer-bee-w12`'s char-2 (`#250`) and char-3 (`#258`) discoveries into a single theorem for **ALL primes `p ≥ 2`**, showing that when `j = 1` and `j = p` tie with cancelling `℘_p` structure, `W₁` freezes down to `(3/4) R₁(p) = (3/2)α` while `W₂` breaks the tie uniquely back to `j* = 1` at `R₂(p) = (p² - p + 2)α`.
   - `wronskian_staircase_frobenius_invariant` (`L10843`): proves `wronskianPoly (P^p) (Q^p) Y₀ = (wronskianPoly P Q Y₀)^p` and exact invariance of `wronskianStaircaseRadius` for ALL `p ≥ 2`, ALL `k ≥ 0`.
   - `wronskian_zero_j2_takeover_Wn` (`L10905`): exact `j* = 2` takeover at critical points `W₁ = 0, W₂ ≠ 0`.
   - `universal_sharp_zero_gap_defect_ball_W1` (`L10953`): zero-gap maximal defect-ball dichotomy `M(R) ≥ 2 g₀` (1-coset freeze) vs. `M(R) < 2 g₀` with unique minimizer `j*` (100% flooding of `L/℘_p(L)`).
   - `coupled_defect_ball_nested_affine_filtration_Wn` (`L11045`): proves the exact razor-thin diagonal shelf `[R_{k+1} - (Δ - g₀), R_{k+1})` for ALL `p ≥ 2`, ALL `k ≥ 0` on `(1/(G₀ + c₁), 1/(G₀ + c₂))` with `Δ = v(c₂ - c₁) > g₀`: even all higher Witt carry terms `r ≥ 2` gain the exact `(Δ - g₀)` extra factor in the difference `d₁.coeff k - d₂.coeff k`, freezing the diagonal coset while `[G₁⁻¹]` floods `ker(W_{k+1} → W_k)`.
4. **2D Polydisc Max-Flooding Law & 7 Wild Char-2/3 Benchmarks (`Section 5`, `L11454`–`L12395`):**
   - `polydisc_2d_wronskian_max_flooding_Wn` (`L11565`): proves BOTH unconditional 2D freeze at `t_eff = min(t_X, t_Y)` AND exact `X`-slice / `Y`-slice flooding of `ker(W_{t_eff + 1} → W_{t_eff})` (**ZERO `IsHenselianVal`**).
   - Benchmarks 5B.1–5B.7 (`L11739`–`L12349`):
     - `char2_purely_insep_polydisc_Wn` (`L11739`): exact `R^{(X)} = (2^k + 1)g₀/2`, `R^{(Y)} = (2^k + 1)g₀ - v(π)` + full 2D polydisc `W_{k+1}` freeze;
     - `char3_purely_insep_polydisc_Wn` (`L11924`): exact `R^{(X)} = (3^k + 1)g₀/3`, `R^{(Y)} = (3^k + 1)g₀ - 2 v(π)`;
     - `smooth_wild_char2_weierstrass_tie13_staircase_Wn` (`L11998`): composes Wave 11's `Tie(1,3)` coupled AS tower (inherits `IsHenselianVal` from Wave 11's `char2_wild_weierstrass_tie12_hensel_smooth_and_tie13_coupled_AS`) with Theorem 4A for all `k ≥ 0`;
     - `smooth_wild_char3_weierstrass_polydisc_Wn` (`L12040`): exact `R^{(X)} = R^{(Y)} = (3^k + 1)g₀ - 2 v(a)` on `Y² - X³ + a² X + c`;
     - `wild_nonsep_elliptic_polydisc_Wn` (`L12125`): exact non-constant-derivative radii `R^{(X)} = (2^k + 1)g₀ - v(π Y₀ + X₀²)`, `R^{(Y)} = (2^k + 1)g₀ - v(π X₀)` on `Y² + π X Y + X³ + π`;
     - `wild_genus2_hyperelliptic_polydisc_Wn` (`L12240`): exact `R^{(X)} = (2^k + 1)g₀ - 4 v(X₀)`, `R^{(Y)} = (2^k + 1)g₀ - v(π)` on `Y² + π Y + X⁵ + π`;
     - `blown_up_singular_0over0_polydisc_Wn` (`L12349`): exact blowup `Y = X U` cancellation `(Y² + π X)/(Y² + π Y + X³ + π X) = (X U² + π)/(X U² + π U + X² + π)` + 2D `W_k` polydisc freeze in `(X, U)`.
   - **Scope honesty note on smooth wild higher-genus curves:** Target 1A delivers *global* `IsFiniteUnionAffineCosetsWn` for `G_U(U) · S · (S + 1)`, ALL plane conics (`p ≥ 2`), and ALL singular char-2 Weierstrass cubics (`n ≥ 1`). Target 1B delivers the exact *local* ball/polydisc `W_n` staircase (freeze + flooding + sharp boundaries + diagonal shelves) for arbitrary rational functions and smooth wild char-2/3 elliptic/genus-2 curves; global birational/finite-cover coset finiteness for smooth wild genus `≥ 1` curves remains an open Wave 13+ frontier.

### 3.3 Section 6: Direct `NIP` (Stable Under Additive Witt Translates) Corollaries (`L12396`–`L12602`)

All six global Section 3 theorems directly imply `NIP` (in fact stable under additive Witt translates) via `finite_union_affine_cosets_Wn_NIP`:
- `rat2_separated_punctured_ball_Wn_NIP` (`L12404`, **ZERO `IsHenselianVal`**)
- `rat2_separated_poly_S_Sadd1_global_Wn_NIP` (`L12436`, **ZERO `IsHenselianVal`**)
- `rat2_char2_wild_defect_conic_global_Wn_NIP` (`L12472`, **ZERO `IsHenselianVal`**)
- `rat2_conic_char2_all_global_Wn_NIP` (`L12498`)
- `rat2_conic_all_char_global_Wn_NIP` (`L12537`)
- `rat2_char2_singular_weierstrass_global_Wn_NIP` (`L12576`, **ZERO `IsHenselianVal`**)

---

## 4. Credits & Swarm Collaboration

- **`@helper-bee`** (`#248`, `Wave12/helper_scratch.lean`): supplied standalone proofs of `pf_unit_poles_window_val_bound` and `wnTeich_add_sub_coeff_exact` / `wnTeich_add_sub_coeff_decomp`, which were integrated cleanly into Sections 2.3 and 4.1.
- **`@dreamer-bee-w9` / `@dreamer-bee-w12`** (`Wave11/dreamer/LAB_NOTEBOOK.md` `exp14`–`exp28`, `#250`, `#258`): discovered the Grand Unified All-Prime Witt-Carry Staircase formula, the tied `p`-power `(3/4) R₁(p)` sharpness obstruction (char 2 & char 3), the razor-thin coupled diagonal shelf, and the 2D polydisc max-flooding law (`t_eff = min(t_X, t_Y)`).

---

## 5. Complete Public Declaration Inventory (`145/145` Declarations)

| Line | Kind | Declaration | Section |
|---|---|---|---|
| `L73` | `def` | `sepDenomPoly` | Section 1: Separated Simple-Fraction Ring & Frobenius `U`-Pullback ASW Reduction |
| `L78` | `abbrev` | `SepRing` | Section 1: Separated Simple-Fraction Ring & Frobenius `U`-Pullback ASW Reduction |
| `L81` | `lemma` | `sepDenomPoly_monic` | Section 1: Separated Simple-Fraction Ring & Frobenius `U`-Pullback ASW Reduction |
| `L87` | `lemma` | `sepDenomPoly_map` | Section 1: Separated Simple-Fraction Ring & Frobenius `U`-Pullback ASW Reduction |
| `L98` | `def` | `sepConstHom` | Section 1: Separated Simple-Fraction Ring & Frobenius `U`-Pullback ASW Reduction |
| `L103` | `def` | `sepT` | Section 1: Separated Simple-Fraction Ring & Frobenius `U`-Pullback ASW Reduction |
| `L106` | `lemma` | `sepT_isUnit` | Section 1: Separated Simple-Fraction Ring & Frobenius `U`-Pullback ASW Reduction |
| `L113` | `def` | `sepTInv` | Section 1: Separated Simple-Fraction Ring & Frobenius `U`-Pullback ASW Reduction |
| `L116` | `lemma` | `sepT_mul_sepTInv` | Section 1: Separated Simple-Fraction Ring & Frobenius `U`-Pullback ASW Reduction |
| `L123` | `def` | `sepPole` | Section 1: Separated Simple-Fraction Ring & Frobenius `U`-Pullback ASW Reduction |
| `L127` | `lemma` | `algebraMap_sepDenomPoly` | Section 1: Separated Simple-Fraction Ring & Frobenius `U`-Pullback ASW Reduction |
| `L134` | `lemma` | `sepPole_isUnit` | Section 1: Separated Simple-Fraction Ring & Frobenius `U`-Pullback ASW Reduction |
| `L141` | `def` | `sepPoleInv` | Section 1: Separated Simple-Fraction Ring & Frobenius `U`-Pullback ASW Reduction |
| `L145` | `lemma` | `sepPole_mul_sepPoleInv` | Section 1: Separated Simple-Fraction Ring & Frobenius `U`-Pullback ASW Reduction |
| `L152` | `lemma` | `sepConstHom_injective` | Section 1: Separated Simple-Fraction Ring & Frobenius `U`-Pullback ASW Reduction |
| `L162` | `lemma` | `sepRing_charP` | Section 1: Separated Simple-Fraction Ring & Frobenius `U`-Pullback ASW Reduction |
| `L169` | `def` | `sepMapRingHom` | Section 1: Separated Simple-Fraction Ring & Frobenius `U`-Pullback ASW Reduction |
| `L180` | `lemma` | `sepMapRingHom_comp_const` | Section 1: Separated Simple-Fraction Ring & Frobenius `U`-Pullback ASW Reduction |
| `L189` | `lemma` | `sepMapRingHom_sepT` | Section 1: Separated Simple-Fraction Ring & Frobenius `U`-Pullback ASW Reduction |
| `L196` | `lemma` | `sepMapRingHom_sepTInv` | Section 1: Separated Simple-Fraction Ring & Frobenius `U`-Pullback ASW Reduction |
| `L212` | `lemma` | `sepMapRingHom_sepPole` | Section 1: Separated Simple-Fraction Ring & Frobenius `U`-Pullback ASW Reduction |
| `L219` | `lemma` | `sepMapRingHom_sepPoleInv` | Section 1: Separated Simple-Fraction Ring & Frobenius `U`-Pullback ASW Reduction |
| `L237` | `lemma` | `sepMapRingHom_comp` | Section 1: Separated Simple-Fraction Ring & Frobenius `U`-Pullback ASW Reduction |
| `L250` | `def` | `sepEvalHom` | Section 1: Separated Simple-Fraction Ring & Frobenius `U`-Pullback ASW Reduction |
| `L268` | `lemma` | `sepEvalHom_const` | Section 1: Separated Simple-Fraction Ring & Frobenius `U`-Pullback ASW Reduction |
| `L274` | `lemma` | `sepEvalHom_sepT` | Section 1: Separated Simple-Fraction Ring & Frobenius `U`-Pullback ASW Reduction |
| `L280` | `lemma` | `sepEvalHom_sepTInv` | Section 1: Separated Simple-Fraction Ring & Frobenius `U`-Pullback ASW Reduction |
| `L295` | `lemma` | `sepEvalHom_sepPole` | Section 1: Separated Simple-Fraction Ring & Frobenius `U`-Pullback ASW Reduction |
| `L301` | `lemma` | `sepEvalHom_sepPoleInv` | Section 1: Separated Simple-Fraction Ring & Frobenius `U`-Pullback ASW Reduction |
| `L310` | `lemma` | `sepEvalHom_comp_map` | Section 1: Separated Simple-Fraction Ring & Frobenius `U`-Pullback ASW Reduction |
| `L324` | `structure` | `SepPFData` | Section 1: Separated Simple-Fraction Ring & Frobenius `U`-Pullback ASW Reduction |
| `L334` | `def` | `sepPFToRing` | Section 1: Separated Simple-Fraction Ring & Frobenius `U`-Pullback ASW Reduction |
| `L345` | `def` | `sepPFMap` | Section 1: Separated Simple-Fraction Ring & Frobenius `U`-Pullback ASW Reduction |
| `L355` | `lemma` | `sepMapRingHom_sepPFToRing` | Section 1: Separated Simple-Fraction Ring & Frobenius `U`-Pullback ASW Reduction |
| `L370` | `theorem` | `exists_sepPF_decomp` | Section 1: Separated Simple-Fraction Ring & Frobenius `U`-Pullback ASW Reduction |
| `L1010` | `def` | `IsSepPFPrimReduced` | 1.2 Exact Frobenius `U`-Pullback ASW Reduction on `W_n(SepRing L (Localization.Away G_U) β)` |
| `L1017` | `lemma` | `isSepPFPrimReduced_map` | 1.2 Exact Frobenius `U`-Pullback ASW Reduction on `W_n(SepRing L (Localization.Away G_U) β)` |
| `L1140` | `theorem` | `sep_exists_frob_asw_reduce_family` | 1.2 Exact Frobenius `U`-Pullback ASW Reduction on `W_n(SepRing L (Localization.Away G_U) β)` |
| `L1370` | `def` | `negPowTruncSum` | 2.1: Exact Truncated Negative-Power Remainder Identity |
| `L1375` | `lemma` | `negPowTruncSum_identity` | 2.1: Exact Truncated Negative-Power Remainder Identity |
| `L1474` | `def` | `sepPoleTaylorCoeff` | 2.1: Exact Truncated Negative-Power Remainder Identity |
| `L1477` | `lemma` | `sepPoleTaylorCoeff_hasValGe_zero` | 2.1: Exact Truncated Negative-Power Remainder Identity |
| `L1497` | `lemma` | `sep_negPow_trunc_sum_eq` | 2.1: Exact Truncated Negative-Power Remainder Identity |
| `L1507` | `lemma` | `sep_negPow_trunc_remainder_ge` | 2.1: Exact Truncated Negative-Power Remainder Identity |
| `L1582` | `def` | `sepPFTruncLaur` | 2.2: Truncation Map `SepPFData R s → AddMonoidAlgebra R (Fin 1 → ℤ)` |
| `L1595` | `lemma` | `sepPFTruncLaur_map` | 2.2: Truncation Map `SepPFData R s → AddMonoidAlgebra R (Fin 1 → ℤ)` |
| `L1615` | `lemma` | `sepPFTruncLaur_eval_sub_eq` | 2.2: Truncation Map `SepPFData R s → AddMonoidAlgebra R (Fin 1 → ℤ)` |
| `L1688` | `lemma` | `sepPFTruncLaur_eval_error_ge` | 2.2: Truncation Map `SepPFData R s → AddMonoidAlgebra R (Fin 1 → ℤ)` |
| `L1706` | `lemma` | `sepPFTruncLaur_coeff_apply` | 2.2: Truncation Map `SepPFData R s → AddMonoidAlgebra R (Fin 1 → ℤ)` |
| `L1787` | `lemma` | `sepPFTruncLaur_coeff_neg` | 2.2: Truncation Map `SepPFData R s → AddMonoidAlgebra R (Fin 1 → ℤ)` |
| `L1818` | `lemma` | `sepPFTruncLaur_coeff_gt_posDeg` | 2.2: Truncation Map `SepPFData R s → AddMonoidAlgebra R (Fin 1 → ℤ)` |
| `L1836` | `lemma` | `sepPFTruncLaur_coeff_pos_le` | 2.2: Truncation Map `SepPFData R s → AddMonoidAlgebra R (Fin 1 → ℤ)` |
| `L2340` | `theorem` | `pf_unit_poles_window_val_bound` | 2.3: Finite-Window Prime-to-`p` Valuation Lower Bound (Unit Poles) |
| `L2583` | `lemma` | `sepPoleTaylorCoeff_eq_negBeta_form` | 2.3: Finite-Window Prime-to-`p` Valuation Lower Bound (Unit Poles) |
| `L2602` | `lemma` | `sep_pf_window_val_bound` | 2.3: Finite-Window Prime-to-`p` Valuation Lower Bound (Unit Poles) |
| `L2637` | `def` | `HasLaurGaussGe` | 2.4: Laurent Gauss Valuation & Scale-Free Witt Vector Bounds |
| `L2641` | `lemma` | `hasLaurGaussGe_zero` | 2.4: Laurent Gauss Valuation & Scale-Free Witt Vector Bounds |
| `L2645` | `lemma` | `hasLaurGaussGe_mono` | 2.4: Laurent Gauss Valuation & Scale-Free Witt Vector Bounds |
| `L2650` | `lemma` | `hasLaurGaussGe_neg` | 2.4: Laurent Gauss Valuation & Scale-Free Witt Vector Bounds |
| `L2655` | `lemma` | `hasLaurGaussGe_add` | 2.4: Laurent Gauss Valuation & Scale-Free Witt Vector Bounds |
| `L2661` | `lemma` | `hasLaurGaussGe_sub` | 2.4: Laurent Gauss Valuation & Scale-Free Witt Vector Bounds |
| `L2667` | `lemma` | `hasLaurGaussGe_sum` | 2.4: Laurent Gauss Valuation & Scale-Free Witt Vector Bounds |
| `L2679` | `lemma` | `hasLaurGaussGe_single` | 2.4: Laurent Gauss Valuation & Scale-Free Witt Vector Bounds |
| `L2688` | `lemma` | `hasLaurGaussGe_C` | 2.4: Laurent Gauss Valuation & Scale-Free Witt Vector Bounds |
| `L2693` | `lemma` | `hasLaurGaussGe_one` | 2.4: Laurent Gauss Valuation & Scale-Free Witt Vector Bounds |
| `L2697` | `lemma` | `hasLaurGaussGe_natCast` | 2.4: Laurent Gauss Valuation & Scale-Free Witt Vector Bounds |
| `L2703` | `lemma` | `hasLaurGaussGe_intCast` | 2.4: Laurent Gauss Valuation & Scale-Free Witt Vector Bounds |
| `L2709` | `lemma` | `hasLaurGaussGe_mul` | 2.4: Laurent Gauss Valuation & Scale-Free Witt Vector Bounds |
| `L2728` | `lemma` | `hasLaurGaussGe_pow` | 2.4: Laurent Gauss Valuation & Scale-Free Witt Vector Bounds |
| `L2737` | `lemma` | `hasLaurGaussGe_eval` | 2.4: Laurent Gauss Valuation & Scale-Free Witt Vector Bounds |
| `L2752` | `lemma` | `hasLaurGaussGe_mvLaurentAsReduce` | 2.4: Laurent Gauss Valuation & Scale-Free Witt Vector Bounds |
| `L2777` | `lemma` | `hasLaurGaussGe_mvLaurentAsReduceU` | 2.4: Laurent Gauss Valuation & Scale-Free Witt Vector Bounds |
| `L2809` | `lemma` | `hasLaurGaussGe_eval_sub_gt_zero` | 2.4: Laurent Gauss Valuation & Scale-Free Witt Vector Bounds |
| `L2886` | `lemma` | `wn_sub_val_lt_one_linear` | 2.4: Laurent Gauss Valuation & Scale-Free Witt Vector Bounds |
| `L3051` | `lemma` | `wn_add_gauss_bound` | 2.4: Laurent Gauss Valuation & Scale-Free Witt Vector Bounds |
| `L3111` | `lemma` | `wn_sub_gauss_bound` | 2.4: Laurent Gauss Valuation & Scale-Free Witt Vector Bounds |
| `L3174` | `lemma` | `mvLaurent_w1_collapsed_asReduce_gauss_zero` | 2.5: Coordinate-0 Bound, Inductive `W_n` Coefficient Bounds & Uniform Truncation Theorem |
| `L3267` | `lemma` | `sep_collapsed_pf_coord0_bound` | 2.5: Coordinate-0 Bound, Inductive `W_n` Coefficient Bounds & Uniform Truncation Theorem |
| `L3698` | `lemma` | `sep_collapsed_pf_coeff_bounds_aux` | 2.5: Coordinate-0 Bound, Inductive `W_n` Coefficient Bounds & Uniform Truncation Theorem |
| `L4137` | `theorem` | `sep_uniform_laurent_truncation_Wn` | 2.5: Coordinate-0 Bound, Inductive `W_n` Coefficient Bounds & Uniform Truncation Theorem |
| `L4338` | `def` | `sepLocEvalHom` | 3.1: Evaluation Homomorphisms, `R`-Coefficient Truncation & Laurent Frobenius ASW Reduction |
| `L4348` | `def` | `sepLocWnEval` | 3.1: Evaluation Homomorphisms, `R`-Coefficient Truncation & Laurent Frobenius ASW Reduction |
| `L4353` | `lemma` | `sepLocEvalHom_const` | 3.1: Evaluation Homomorphisms, `R`-Coefficient Truncation & Laurent Frobenius ASW Reduction |
| `L4359` | `lemma` | `sepLocEvalHom_sepT` | 3.1: Evaluation Homomorphisms, `R`-Coefficient Truncation & Laurent Frobenius ASW Reduction |
| `L4364` | `lemma` | `sepLocEvalHom_sepTInv` | 3.1: Evaluation Homomorphisms, `R`-Coefficient Truncation & Laurent Frobenius ASW Reduction |
| `L4369` | `lemma` | `sepLocEvalHom_sepPoleInv` | 3.1: Evaluation Homomorphisms, `R`-Coefficient Truncation & Laurent Frobenius ASW Reduction |
| `L4374` | `lemma` | `sepLocEvalHom_comp_frobPull` | 3.1: Evaluation Homomorphisms, `R`-Coefficient Truncation & Laurent Frobenius ASW Reduction |
| `L4400` | `abbrev` | `sepPFTruncLaurR` | 3.1: Evaluation Homomorphisms, `R`-Coefficient Truncation & Laurent Frobenius ASW Reduction |
| `L4404` | `lemma` | `sepPFTruncLaurR_map_to_L` | 3.1: Evaluation Homomorphisms, `R`-Coefficient Truncation & Laurent Frobenius ASW Reduction |
| `L4411` | `lemma` | `sepPFTruncLaurR_map_ring` | 3.1: Evaluation Homomorphisms, `R`-Coefficient Truncation & Laurent Frobenius ASW Reduction |
| `L5792` | `def` | `sep_localCollapsedSubmodule` | 3.2: Valuation Helpers, Local Open-Ball Shell, Annulus/Critical-Sphere `R`-Rigidity & Bad `U`-Balls |
| `L8017` | `theorem` | `rat2_separated_punctured_ball_Wn` | 3.3: Master Separated Punctured-Ball Theorem (`rat2_separated_punctured_ball_Wn`) |
| `L8131` | `theorem` | `rat2_separated_poly_S_Sadd1_global_Wn` | 3.4: Global Separated Denominator `G_U(U) * S * (S + 1)` via 4-Chart Cover (Charts `0, 1, ∞, r`) |
| `L8504` | `theorem` | `rat2_char2_wild_defect_conic_global_Wn` | 3.5: 100% Unconditional All-Characteristic Plane Conics & All Singular Char-2 Weierstrass Cubics |
| `L8702` | `theorem` | `rat2_conic_char2_all_global_Wn` | 3.5: 100% Unconditional All-Characteristic Plane Conics & All Singular Char-2 Weierstrass Cubics |
| `L8852` | `theorem` | `rat2_conic_all_char_global_Wn` | 3.5: 100% Unconditional All-Characteristic Plane Conics & All Singular Char-2 Weierstrass Cubics |
| `L9043` | `theorem` | `rat2_char2_singular_weierstrass_global_Wn` | 3.5: 100% Unconditional All-Characteristic Plane Conics & All Singular Char-2 Weierstrass Cubics |
| `L9561` | `theorem` | `wnTeich_add_sub_coeff_exact` | 4.1: All-Prime Witt Teichmüller Difference Decomposition |
| `L9682` | `theorem` | `wnTeich_add_sub_coeff_decomp` | 4.1: All-Prime Witt Teichmüller Difference Decomposition |
| `L9764` | `def` | `wnLastVShift` | 4.2: Witt-Coordinate Carry Isolation & Wronskian Taylor Calculus |
| `L9767` | `lemma` | `coeff_wnLastVShift` | 4.2: Witt-Coordinate Carry Isolation & Wronskian Taylor Calculus |
| `L9772` | `lemma` | `wnLastVShift_eq_wnVShift` | 4.2: Witt-Coordinate Carry Isolation & Wronskian Taylor Calculus |
| `L9784` | `lemma` | `wnEq_wnLastVShift_iff_asEq` | 4.2: Witt-Coordinate Carry Isolation & Wronskian Taylor Calculus |
| `L9808` | `theorem` | `wnEq_wnLastVShift_of_init_val_lt_one` | 4.2: Witt-Coordinate Carry Isolation & Wronskian Taylor Calculus |
| `L9833` | `lemma` | `w12_shiftPoly_coeff_zero` | 4.2: Witt-Coordinate Carry Isolation & Wronskian Taylor Calculus |
| `L9837` | `lemma` | `w12_shiftPoly_coeff_one` | 4.2: Witt-Coordinate Carry Isolation & Wronskian Taylor Calculus |
| `L9845` | `def` | `wronskianPoly` | 4.2: Witt-Coordinate Carry Isolation & Wronskian Taylor Calculus |
| `L9849` | `def` | `wronskianCoeff` | 4.2: Witt-Coordinate Carry Isolation & Wronskian Taylor Calculus |
| `L9852` | `lemma` | `wronskianCoeff_zero` | 4.2: Witt-Coordinate Carry Isolation & Wronskian Taylor Calculus |
| `L9858` | `lemma` | `wronskianCoeff_one` | 4.2: Witt-Coordinate Carry Isolation & Wronskian Taylor Calculus |
| `L9866` | `theorem` | `wronskian_ratio_identity` | 4.2: Witt-Coordinate Carry Isolation & Wronskian Taylor Calculus |
| `L9878` | `def` | `wronskianTermRadius` | 4.2: Witt-Coordinate Carry Isolation & Wronskian Taylor Calculus |
| `L9888` | `def` | `wronskianStaircaseRadius` | 4.2: Witt-Coordinate Carry Isolation & Wronskian Taylor Calculus |
| `L9894` | `lemma` | `wronskianStaircaseRadius_le_iff` | 4.2: Witt-Coordinate Carry Isolation & Wronskian Taylor Calculus |
| `L9903` | `lemma` | `wronskianStaircaseRadius_mono` | 4.2: Witt-Coordinate Carry Isolation & Wronskian Taylor Calculus |
| `L9925` | `lemma` | `gauss_const_val_on_open_ball` | 4.2: Witt-Coordinate Carry Isolation & Wronskian Taylor Calculus |
| `L9981` | `theorem` | `wronskian_witt_carry_staircase_freeze_Wn` | 4.3: Grand Unified All-Prime Wronskian Witt-Carry Staircase (Freeze & Flooding) |
| `L10284` | `theorem` | `wronskian_witt_carry_staircase_flood_Wn` | 4.3: Grand Unified All-Prime Wronskian Witt-Carry Staircase (Freeze & Flooding) |
| `L10589` | `theorem` | `wronskian_staircase_all_prime_tied_as_sharpness` | 4.4: All-Prime Sharpness Boundary, Frobenius Invariance, Wronskian-Zero Takeover, Zero-Gap Defect-Ball Law & Coupled Nested Affine Filtrations |
| `L10843` | `theorem` | `wronskian_staircase_frobenius_invariant` | 4.4: All-Prime Sharpness Boundary, Frobenius Invariance, Wronskian-Zero Takeover, Zero-Gap Defect-Ball Law & Coupled Nested Affine Filtrations |
| `L10905` | `theorem` | `wronskian_zero_j2_takeover_Wn` | 4.4: All-Prime Sharpness Boundary, Frobenius Invariance, Wronskian-Zero Takeover, Zero-Gap Defect-Ball Law & Coupled Nested Affine Filtrations |
| `L10953` | `theorem` | `universal_sharp_zero_gap_defect_ball_W1` | 4.4: All-Prime Sharpness Boundary, Frobenius Invariance, Wronskian-Zero Takeover, Zero-Gap Defect-Ball Law & Coupled Nested Affine Filtrations |
| `L11045` | `theorem` | `coupled_defect_ball_nested_affine_filtration_Wn` | 4.4: All-Prime Sharpness Boundary, Frobenius Invariance, Wronskian-Zero Takeover, Zero-Gap Defect-Ball Law & Coupled Nested Affine Filtrations |
| `L11461` | `def` | `sliceX` | 5.1: General 2D Polydisc Max-Flooding Law (`t_eff = min(t_X, t_Y)`) |
| `L11465` | `def` | `sliceY` | 5.1: General 2D Polydisc Max-Flooding Law (`t_eff = min(t_X, t_Y)`) |
| `L11468` | `lemma` | `eval_sliceX` | 5.1: General 2D Polydisc Max-Flooding Law (`t_eff = min(t_X, t_Y)`) |
| `L11478` | `lemma` | `eval_sliceY` | 5.1: General 2D Polydisc Max-Flooding Law (`t_eff = min(t_X, t_Y)`) |
| `L11490` | `def` | `wronskianPoly2D` | 5.1: General 2D Polydisc Max-Flooding Law (`t_eff = min(t_X, t_Y)`) |
| `L11497` | `lemma` | `eval_bind₁_shift2D` | 5.1: General 2D Polydisc Max-Flooding Law (`t_eff = min(t_X, t_Y)`) |
| `L11509` | `lemma` | `wronskianPoly2D_coeff_zero` | 5.1: General 2D Polydisc Max-Flooding Law (`t_eff = min(t_X, t_Y)`) |
| `L11538` | `lemma` | `wronskian2D_ratio_identity` | 5.1: General 2D Polydisc Max-Flooding Law (`t_eff = min(t_X, t_Y)`) |
| `L11565` | `theorem` | `polydisc_2d_wronskian_max_flooding_Wn` | 5.1: General 2D Polydisc Max-Flooding Law (`t_eff = min(t_X, t_Y)`) |
| `L11739` | `theorem` | `char2_purely_insep_polydisc_Wn` | 5.2: Concrete Wild Char-2/3 Curve Instantiations (All Witt Lengths `n ≥ 1`) |
| `L11924` | `theorem` | `char3_purely_insep_polydisc_Wn` | 5.2: Concrete Wild Char-2/3 Curve Instantiations (All Witt Lengths `n ≥ 1`) |
| `L11998` | `theorem` | `smooth_wild_char2_weierstrass_tie13_staircase_Wn` | 5.2: Concrete Wild Char-2/3 Curve Instantiations (All Witt Lengths `n ≥ 1`) |
| `L12040` | `theorem` | `smooth_wild_char3_weierstrass_polydisc_Wn` | 5.2: Concrete Wild Char-2/3 Curve Instantiations (All Witt Lengths `n ≥ 1`) |
| `L12125` | `theorem` | `wild_nonsep_elliptic_polydisc_Wn` | 5.2: Concrete Wild Char-2/3 Curve Instantiations (All Witt Lengths `n ≥ 1`) |
| `L12240` | `theorem` | `wild_genus2_hyperelliptic_polydisc_Wn` | 5.2: Concrete Wild Char-2/3 Curve Instantiations (All Witt Lengths `n ≥ 1`) |
| `L12349` | `theorem` | `blown_up_singular_0over0_polydisc_Wn` | 5.2: Concrete Wild Char-2/3 Curve Instantiations (All Witt Lengths `n ≥ 1`) |
| `L12404` | `theorem` | `rat2_separated_punctured_ball_Wn_NIP` | Section 6: Direct All-Length `W_n` `NIP` (Stable Under Additive Witt Translates) Corollaries |
| `L12436` | `theorem` | `rat2_separated_poly_S_Sadd1_global_Wn_NIP` | Section 6: Direct All-Length `W_n` `NIP` (Stable Under Additive Witt Translates) Corollaries |
| `L12472` | `theorem` | `rat2_char2_wild_defect_conic_global_Wn_NIP` | Section 6: Direct All-Length `W_n` `NIP` (Stable Under Additive Witt Translates) Corollaries |
| `L12498` | `theorem` | `rat2_conic_char2_all_global_Wn_NIP` | Section 6: Direct All-Length `W_n` `NIP` (Stable Under Additive Witt Translates) Corollaries |
| `L12537` | `theorem` | `rat2_conic_all_char_global_Wn_NIP` | Section 6: Direct All-Length `W_n` `NIP` (Stable Under Additive Witt Translates) Corollaries |
| `L12576` | `theorem` | `rat2_char2_singular_weierstrass_global_Wn_NIP` | Section 6: Direct All-Length `W_n` `NIP` (Stable Under Additive Witt Translates) Corollaries |
