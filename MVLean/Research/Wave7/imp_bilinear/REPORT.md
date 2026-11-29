# Wave 7 Pod 3 (`w7-imp-bilinear`) — Technical Report

**Frontier:** Frontier C (Negative Pivot) — Imperfect Bilinear Hyperquadrics & Non-Open / Unbounded-Pole $\Sigma_3$ Probes over $\mathbb{F}_p((t))$  
**Lean Formalization:** [`W7ImperfectBilinear.lean`](../../LaurentDecidability/W7ImperfectBilinear.lean) (2,140 lines; 37 public declarations = 31 public theorems + 5 public lemmas + 1 public definition; **0 errors, 0 warnings, 0 info messages, 0 `sorry`/`admit`/custom axioms**; every public declaration depends strictly on `[propext, Classical.choice, Quot.sound]`).  
**Computational Probe Suite:** 7 exact $\mathbb{F}_p((t))$ Laurent-series scripts in [`Wave7/imp_bilinear/`](./) (all verified under `/opt/homebrew/bin/python3 -W error`, exit code 0).  
**Peer Collaboration:** Direct board exchange (`#13–#15`) with Pod 4 (`w7-sig3-abhy`) on Cartier De-Inseparabilization transfer boundaries across $p \ge 2$.

---

## Executive Summary

| Target | Question / Corridor | Verdict | Verification Tier & Headline Results |
| :--- | :--- | :--- | :--- |
| **3A.1** | Odd-prime $p \ge 3$ analog of char-2 polydisk bilinear hyperquadric $(t^{-2} X, t^{-2} Y, t^{-3} X Y)$ on $\mathfrak{m}^2$ vs. perfect $L$ | **PROVED FOR ALL PRIMES $p \ge 2$!** Full image in $(K/\wp)^3$ is literally the dual-number multiplication graph in $\mathbb{F}_p[\varepsilon]/(\varepsilon^2)$ ($|{\rm im}| = p^4$), whose $t^{-1}$-slice is $c = a \cdot b$ (plus $n$-fold multilinear $c = \prod a_i$), contrasted with **full surjectivity onto $(L/\wp)^3$** over every perfect rank-1 $(L, v)$ for all $p \ge 2$. | **Lean-verified (all $p \ge 2$):** `imperfect_Fp_polydisk_bilinear_dual_numbers`, `imperfect_Fp_polydisk_bilinear_non_affine`, `imperfect_Fp_polydisk_multilinear_hyperquadric`, `perfect_L_polydisk_bilinear_surjective_all_primes`, `perfect_L_global_bilinear_surjective_all_primes`. **Computational:** `probe_3A_bilinear_moving.py` Exp 1. |
| **3A.2 (Global)** | Does the imperfect bilinear hyperquadric survive **globally on all of $K \times K$** (zero ball restriction)? | **SHARP ODD-$p$ vs. CHAR-2 DICHOTOMY!** For every odd $p \ge 3$, $(X, Y, t X Y)$ STILL cuts out $c = a \cdot b$ on $(a t^{-2}, b t^{-2}, c t^{-3})$ ($a, b \neq 0$) **globally on all of $K \times K$** (contrasting with global surjectivity over perfect $L$!). At $p = 2$, parity collapses via $U = t^{-6}, V = t^{-3} + t^4 \mapsto (t^{-3}, t^{-3}, 0)$. | **Lean-verified:** `imperfect_odd_p_global_bilinear_hyperquadric`, `imperfect_odd_p_global_bilinear_non_surjective`, `imperfect_char2_global_bilinear_collapse`. **Computational:** `probe_3A_couplings.py` Exp 1. |
| **3A.2 (Moving)** | Can moving-depth bilinear hyperquadrics $(y X, y Z, M X Z)$ or valuation / Frobenius / Heisenberg / radical couplings break $K^{p^N}$-decoupling ($H$ vs. $S_4, S_4^{(2)}, S_3, S_2$)? | **COMPLETE MOVING-DEPTH WASHOUT PROVED!** (1) Exact same-depth bijection $(U, V) = (y X, y Z)$ renders $(y X, y Z, c_M y^2 X Z)$ 100% blind to $H$ vs. $S_4, S_4^{(2)}, S_3, S_2$ at every scale $k$. (2) Sharp phase transition for $M = t y^2$: rigid $c = a b$ for $d \le p$ (odd $p$) and $d \le 4$ ($p = 2$); total washout onto all of $\mathbb{F}_p^3$ for $d \ge p+1$ (odd $p$) and $d \ge 5$ ($p = 2$). (3) Frobenius-coupled $y^2 X^{p^r} Z$ transiently separates $H$ at locked $k = r+1$ and washes out completely at $k \ge r+2$; $M = y, t^{\pm 1} y$, radicals $\mathrm{Rad}(R_y, M)$, and $R_y^{(\mathrm{Heis},1)}$-restricted forms all collide identically at scale. | **Lean-verified (all $p \ge 2$):** `moving_bilinear_same_depth_rigidity`, `moving_bilinear_H_S4_S3_S2_indistinguishable`, `moving_bilinear_rigid_odd_p_le_p`, `moving_bilinear_rigid_char2_le_4`, `moving_bilinear_washout_odd_p_ge_succ`, `moving_bilinear_washout_all_p_ge_sq_succ`. **Computational:** `probe_3A_bilinear_moving.py`, `probe_3A_couplings.py`, `probe_3A_frob_bilinear.py`, `probe_3A_heis_cartier_washout.py`. |
| **3B.1 ($\neg\mathrm{hOpen}$)** | Non-Krasner-open inner $\exists$-loci on compact $\mathcal{O}_K^m$ (purely inseparable / Cartier-locked / singular cusps / mixed wild-AS) | **ALL TESTED CORRIDORS COLLAPSE!** (1) **Cartier De-Inseparabilization:** Every $\sum a_i x_i^p = b$ (over $K$ or $\mathcal{O}_K$) reduces identically to a separable $p \times k$ linear system $\sum \lambda_r(a_i) x_i = \lambda_r(b)$, collapsing $\Sigma_3 \to \exists$ / jet conditions; even nowhere-dense $x_1^p + t x_2^p = z + y^p$ ($\neg\mathrm{hOpen}$ at $0$) collapses to $\forall r \ge 2, \lambda_r(z) = 0$. (2) Char-2 singular cusp $S_{\mathrm{cusp}} = \{x_1^2 + x_2^3 : x_1, x_2 \in \mathfrak{m}\}$ contains all of $\mathfrak{m}^6$ via Hensel root $v(s) + s v(s)^3 = u(s)$ in $\mathbb{F}_2[[s]]$ with $s = t^2$ (sharp at $t^5 \notin S_{\mathrm{cusp}}$). (3) Per Pod 4 (`#15`), Cartier De-Inseparabilization transfers unconditionally for all $p \ge 2$ in the $y$-free and full-row-rank regimes. | **Lean-verified:** `cartierCoord` + 11 basis/de-inseparabilization lemmas (`cartier_decomp`, `cartier_deinseparabilization_K`, `cartier_deinseparabilization_O`), `not_open_purely_insep_subspace_odd_p`, `cartier_basis_surj_O_p2`. **Computational:** `probe_3B_nonopen_compact.py`, `probe_3B_extra_corridors.py` Exp 4. **Joint w/ Pod 4 (`#15`):** `stdCoarsen` transfer for all $p \ge 2$. |
| **3B.2 ($v(y) \to -\infty$)** | Unbounded-pole $\forall y$ probes (bilinear-$z$, multi-power & Frobenius-power AS kernels, $z$-twisted $\mathrm{Heis}/W_2$, nonlinear `(W-Disj)` covers) | **ALL TESTED CORRIDORS COLLAPSE!** (1) Global odd-$p$ bilinear-$z$ probe $(U, V, z t U V) \to (t^{-1}, t^{-1}, 0)$ collapses strictly to the 1-digit jet condition $z_1 = 0$. (2) $R_1 \cap R_z = \mathfrak{m}$ whenever $z_1 \neq 0$, and $R_1 \cap R_z \cap R_{z^2}$, $R_1 \cap R_{z^p} \cap R_{z^{p^2}}$, $z$-twisted $\mathrm{Heis}/W_2$, and 2-/3-branch `(W-Disj)` covers all collapse uniformly across algebraic & transcendental series. | **Lean-verified:** `imperfect_odd_p_global_bilinear_z_iff`, `unbounded_pole_R1_inter_Rz_trivial_of_coeff1_ne_zero`, `asZero_pow_p_mul_wp_iff`, `asZero_pow_2p_mul_wp_iff`. **Computational:** `probe_3B_unbounded_pole.py`, `probe_3B_extra_corridors.py` Exp 1–3. |

---

## 1. Target 3A.1 — All-Prime Dual-Number Bilinear & Multilinear Hyperquadrics vs. Perfect $L$

### 1.1 Exact Ray-Sum Invariance and the Dual-Number Hyperquadric (Lean-Verified, All $p \ge 2$)

Working in `K p := LaurentSeries (ZMod p)` with `wp p z := z ^ p - z` and `ASEq p x y := ASZero p (x - y)`, Section 1 of `W7ImperfectBilinear.lean` first establishes exact Artin–Schreier ray telescoping along every prime-to-$p$ negative ray $-m$ for **all primes $p \ge 2$**:

- **`laurent_wp_ray_telescoping`** (L64): For any $z \in K$, any $m \in \mathbb{N}$ with $p \nmid m$, and any $N$ with $-m p^N < z.\mathrm{order}$, $\sum_{k=0}^{N} (\wp z).\mathrm{coeff}(-m p^k) = 0$.
- **`laurent_coeff_neg_eq_of_asEq`** (L105) & **`laurent_coeff_neg1_and_zero_eq_of_asEq`** (L141): If $x, y \in t^{-1} \mathcal{O}_K$ satisfy $x \equiv y \pmod{\wp(K)}$, then **both** $x.\mathrm{coeff}(-1) = y.\mathrm{coeff}(-1)$ and $x.\mathrm{coeff}(0) = y.\mathrm{coeff}(0)$.

This generalizes Wave 6 Pod 2's char-2 polydisk hyperquadric $(t^{-2} X, t^{-2} Y, t^{-3} X Y)$ on $\mathfrak{m}_K \times \mathfrak{m}_K$ cleanly to **every prime $p \ge 2$**—and identifies its exact full image in $(K/\wp(K))^3$:

1. **`imperfect_Fp_polydisk_bilinear_dual_numbers`** (L265): For **every prime $p \ge 2$** and every $a_1, a_0, b_1, b_0, c_1, c_0 \in \mathbb{F}_p$,
   $$\Bigl(\exists x, y \in \mathfrak{m}_K,\; t^{-2} x \equiv a_1 t^{-1} + a_0 \land t^{-2} y \equiv b_1 t^{-1} + b_0 \land t^{-3} x y \equiv c_1 t^{-1} + c_0 \pmod{\wp(K)}\Bigr)$$
   $$\iff \bigl(c_1 = a_1 b_1 \;\land\; c_0 = a_1 b_0 + a_0 b_1\bigr).$$
   That is, the exact full image on $\mathfrak{m}_K^2$ inside $(t^{-1}\mathcal{O}_K / (\wp \cap t^{-1}\mathcal{O}_K))^3 \cong (\mathbb{F}_p^2)^3$ is literally the multiplication graph of the dual numbers $\mathbb{F}_p[\varepsilon]/(\varepsilon^2)$ (cardinality $p^4$, strictly nonlinear and non-affine!).
2. **`imperfect_Fp_polydisk_bilinear_non_affine`** (L350): Restricting to the $t^{-1}$-slice ($a_0 = b_0 = c_0 = 0$) cuts out $c = a \cdot b$ for all primes $p \ge 2$, and explicitly excludes $(t^{-1}, t^{-1}, 0)$ while realizing $(0,0,0), (t^{-1},0,0), (0,t^{-1},0), (t^{-1},t^{-1},t^{-1})$ (exact all-prime $\mathrm{IP}$/non-affine witness).
3. **`imperfect_Fp_polydisk_multilinear_hyperquadric`** (L433): For every prime $p \ge 2$ and every $n \in \mathbb{N}$, the $(n+1)$-row system $(t^{-2} X_1, \dots, t^{-2} X_n, t^{-(n+1)} \prod_{i=1}^n X_i)$ on $\mathfrak{m}_K^n$ cuts out the exact $n$-fold multilinear hyperquadric $c = \prod_{i=1}^n a_i$ on the $t^{-1}$-slice.

### 1.2 Exact All-Prime Perfect $L$ Contrast (Lean-Verified, All $p \ge 2$)

Reusing Wave 6 Pod 2's `exact_multivar_W1_polydisk_image` from `PosHeisLII.lean`, we upgrade Pod 2's char-2 surjectivity theorem to **all primes $p \ge 2$**—both on the polydisk $\mathfrak{m}_L^2$ and globally on $L^2$:

- **`perfect_L_polydisk_bilinear_surjective_all_primes`** (L495): Over **any** perfect rank-1 characteristic-$p$ valued field $(L, v)$ with $\mathfrak{m}_L \subseteq \wp(L)$ and any $\pi \neq 0$ with $v(\pi) < 1$, the exact same system $(\pi^{-2} X, \pi^{-2} Y, \pi^{-3} X Y)$ on $\mathfrak{m}_L \times \mathfrak{m}_L$ **surjects onto all of $(L/\wp(L))^3$** (since the three monomials $X, Y, X Y$ are all primitive modulo $p$, so `mvCollapsedSubspace` vanishes identically!).
- **`perfect_L_global_bilinear_surjective_all_primes`** (L611): Rescaling $U = \pi^{-2} X, V = \pi^{-2} Y$ proves immediately that the global system $(U, V, \pi U V)$ on **all of $L \times L$** surjects onto $(L/\wp(L))^3$ for every prime $p \ge 2$.

### 1.3 Computational Sanity Check (`probe_3A_bilinear_moving.py`, Exp 1)

| Prime $p$ | Exact $|{\rm im}|$ on $\mathfrak{m}_K^2$ | Dual-Number Match ($p^4$) | Exact $|t^{-1}\text{-slice}|$ | $c = a b$ Match ($p^2$) & $(1,1,0)$ Excluded | $n = 3$ Trilinear $|t^{-1}\text{-slice}|$ ($d = a b c$) |
| :---: | :---: | :---: | :---: | :---: | :---: |
| **2** | 16 | True ($2^4 = 16$) | 4 | True ($2^2 = 4$, excluded = True) | 8 (exact match = True) |
| **3** | 81 | True ($3^4 = 81$) | 9 | True ($3^2 = 9$, excluded = True) | 27 (exact match = True) |
| **5** | 625 | True ($5^4 = 625$) | 25 | True ($5^2 = 25$, excluded = True) | — |

---

## 2. Target 3A.2 — Global Odd-$p$ Surprise, Char-2 Collapse, & Complete Moving-Depth Washout

### 2.1 Global $K \times K$ Odd-Prime Hyperquadric vs. Char-2 Collapse (Lean-Verified)

A striking new discovery of Wave 7 Pod 3 is that over imperfect $\mathbb{F}_p((t))$ for **every odd prime $p \ge 3$**, removing the polydisk restriction $\mathfrak{m}_K^2$ **still does not restore surjectivity**!

- **`imperfect_odd_p_global_bilinear_hyperquadric`** (L685) & **`imperfect_odd_p_global_bilinear_non_surjective`** (L843): For every odd prime $p \ge 3$ and every $a, b \in \mathbb{F}_p^\times, c \in \mathbb{F}_p$,
  $$\Bigl(\exists U, V \in \mathbb{F}_p((t)),\; U \equiv a t^{-2} \land V \equiv b t^{-2} \land t U V \equiv c t^{-3} \pmod{\wp(K)}\Bigr) \iff c = a \cdot b.$$
  *Proof mechanism:* Any $U \equiv a t^{-2}$ ($a \neq 0$) either equals $a t^{-2} + m_1$ ($m_1 \in \mathfrak{m}$) or has a deep pole $v(U) = -p N \le -p \le -3$ divisible by $p$. In all three pole-escape combinations, the product $t U V$ has a strictly dominant leading pole strictly deeper than $-3$ of residue class $\not\equiv 0 \pmod p$:
  - $(v(U), v(V)) = (-2, -p N) \implies v(t U V) = -p N - 1 \equiv -1 \pmod p$;
  - $(v(U), v(V)) = (-p N, -2) \implies v(t U V) = -p N - 1 \equiv -1 \pmod p$;
  - $(v(U), v(V)) = (-p N_1, -p N_2) \implies v(t U V) = 1 - p(N_1 + N_2) \equiv 1 \pmod p$.
  Thus $(t^{-2}, t^{-2}, 0)$ is excluded **globally on all of $K \times K$** for every odd $p \ge 3$, contrasting directly with `perfect_L_global_bilinear_surjective_all_primes`!
- **`imperfect_char2_global_bilinear_collapse`** (L858): In characteristic $p = 2$, $2 \mid (-2)$, so the parity obstruction evaporates on the odd ray $-3$: the explicit global witness $U = t^{-6}, V = t^{-3} + t^4$ satisfies $U \equiv t^{-3}$, $V \equiv t^{-3}$, and $t U V = t^{-8} + t^{-1} = \wp(t^{-4} + t^{-2} + t^{-1}) \equiv 0 \pmod{\wp(\mathbb{F}_2((t)))}$!
- **Computational Confirmation (`probe_3A_couplings.py` Exp 1):** Checked 324 global pairs at $p = 3$ and 10,000 global pairs at $p = 5$ with $a, b \neq 0$ (0 violations of $c = a b$ on rays $-1$ and $-3$ respectively; when $a = 0, b = 1$, all $c \in \mathbb{F}_p$ are hit), plus exact char-2 witness verification.

### 2.2 Same-Depth Rigidity & Sharp Moving-Depth Phase Transition (Lean-Verified, All $p \ge 2$)

To test whether moving-depth imperfect bilinear hyperquadrics $(y X, y Z, M X Z)$ on $\mathfrak{m}_K \times \mathfrak{m}_K$ can distinguish $H = t^{-p^k}$ from $S_4, S_4^{(2)}, S_3, S_2$ inside $K^{p^N} \setminus \mathcal{O}$, we proved **two complementary washout theorems**:

1. **Exact Same-Depth Rigidity (`moving_bilinear_same_depth_rigidity` L895 & `moving_bilinear_H_S4_S3_S2_indistinguishable` L933):**
   For **every prime $p \ge 2$**, every multiplier $c_M \in K$, every depth $d \in \mathbb{N}$, and any $y_1, y_2 \in K$ with $v(y_1) = v(y_2) = -d$, the unit bijection $(x', z') = (y_1 y_2^{-1} x, y_1 y_2^{-1} z)$ on $\mathfrak{m}_K \times \mathfrak{m}_K$ maps $(y_1 x, y_1 z, c_M y_1^2 x z)$ identically to $(y_2 x', y_2 z', c_M y_2^2 x' z')$. Consequently, **no** moving-depth bilinear hyperquadric with $M = c_M y^2$ can ever distinguish $H(p^k)$ from odd-$p$ $S_4$, char-2 proper `char2ProperS4`, $S_3$, or $S_2$ at any scale $k$!
2. **Exact Sharp Moving-Depth Phase Transition for $M = t y^2$ (All Primes $p \ge 2$):**
   Writing $U = y X, V = y Z \in t^{-(d-1)} \mathcal{O}_K$, the moving-depth hyperquadric $(y X, y Z, t y^2 X Z) \equiv (a t^{-1}, b t^{-1}, c t^{-1}) \pmod{\wp}$ exhibits an **exact cutoff** separating a small-depth rigid regime from total asymptotic washout:
   - **Rigid Regime (`moving_bilinear_rigid_odd_p_le_p` L946 & `moving_bilinear_rigid_char2_le_4` L1041):**
     - Odd $p \ge 3$, $2 \le d \le p$: exact hyperquadric $c = a \cdot b$ (no pole of depth $\ge p$ fits in $t^{-(d-1)} \mathcal{O}_K$).
     - Char $p = 2$, $2 \le d \le 4$ (including $H(4)$ and `char2ProperS4 2`): even though $t^{-2} + t^{-1} \in t^{-3} \mathcal{O}_K$ fits, the $-3$ ray forces $u_1 v_1 = 0$ and the remaining cross-term $r w (t^{-2} + t^{-1}) = \wp(r w t^{-1})$ vanishes mod $\wp$, keeping $c = a \cdot b$ rigidly intact!
   - **Total Washout Regime (`moving_bilinear_washout_odd_p_ge_succ` L1353 & `moving_bilinear_washout_all_p_ge_sq_succ` L1365):**
     - Odd $p \ge 3$, all $d \ge p + 1$ (every $y \in K^{p^2} \setminus \mathcal{O}$); and all $p \ge 2$, all $d \ge p^2 + 1$ (including $p = 2$ at the sharp cutoff $d \ge 5$, every $y \in K^{p^3} \setminus \mathcal{O}$): taking $q = p^r \ge 3$ with $q + 1 \le d$, the explicit 1-line witness
       $$U := t^{-q} + (a - 1) t^{-1}, \qquad V := b t^{-1} + (c - a b) t^{q - 2}, \qquad (x, z) := (y^{-1} U, y^{-1} V) \in \mathfrak{m}_K^2$$
       satisfies $t U V - c t^{-1} = b (t^{-q} - t^{-1}) + (a-1)(c-ab) t^{q-2} \in \wp(K)$, **washing out completely onto all of $\mathbb{F}_p^3$**!

Exact exhaustive verification from `probe_3A_heis_cartier_washout.py` Exp 1:

| Prime $p$ | Sharp Rigid Cutoff | Verified Exhaustively Rigid ($c = a b$) | Verified Total Washout (All $p^3$ Triples Hit) |
| :---: | :---: | :---: | :---: |
| **2** | $d \le 4$ vs. $d \ge 5$ | $d = 2, 3, 4$ | $d = 5, 6$ (**8/8** triples) |
| **3** | $d \le 3$ vs. $d \ge 4$ | $d = 2, 3$ | $d = 4, 5$ (**27/27** triples) |
| **5** | $d \le 5$ vs. $d \ge 6$ | $d = 2, 3, 4, 5$ | $d = 6$ (**125/125** triples) |

### 2.3 Exhaustive Stress-Test of Coupled / Iterated Bilinear Forms (Computational)

To ensure no variant with $M \neq c_M y^2$, Frobenius twisting, radical extraction, or Heisenberg pre-filtering escapes washout, we ran four exact $\mathbb{F}_p((t))$ computational suites comparing $H(p^k)$ against $S_4$ (including char-2 proper $S_4^{(2)}$), $S_3$, $S_2$, and $S_1$:

1. **Lower-Degree Multipliers $M \in \{y, t y, t^{-1} y\}$ on $R_y \times R_y$ (`probe_3A_bilinear_moving.py` Exp 2 & `probe_3A_couplings.py` Exp 2–3):**
   - At $p = 2, d = 8$, $M = t^{-1} y$ showed a low-scale size-13 set shift between $H$ and $S_4^{(2)}$ (same $|{\rm im}| = 13$). **At the next scale $p = 2, d = 16$ ($k = 4$), all three multipliers $M \in \{y, t y, t^{-1} y\}$ collide 100% literally as sets (`EQ_H`) across $H(16), S_4^{(2)}(16), S_3(K^{p^2}), S_3(K^p), S_2(K^{p^2})$**, with identical set sizes $|{\rm im}| = 16, 126, 255$ respectively!
   - At $p = 3, d = 9$ ($k = 2$), $M \in \{y, t y, t^{-1} y\}$ already collide literally (`EQ_H`, $|{\rm im}| = 9, 3, 9$) across $H, S_4, S_3(r=1), S_2$.
2. **Bilinear Radicals $\mathrm{Rad}(R_y, M) := \{u \in R_y : \forall v \in R_y,\; M u v \in \wp(K)\}$ (`probe_3A_couplings.py` Exp 4):**
   - For all three $M \in \{y, t^{-1} y, t y^2\}$, $\mathrm{Rad}(R_y, M)$ matches **100% identically** in both codimension and valuation spectrum across $H, S_4, S_{3,\mathrm{hi}}, S_{3,r=1}, S_2$ at every tested scale:
     - $p = 2, d = 8$: codims `3 / 3 / 8`; $p = 2, d = 16$: codims `7 / 7 / 20`;
     - $p = 3, d = 9$: codims `2 / 2 / 7`; $p = 3, d = 27$: codims `8 / 8 / 31`.
3. **Frobenius-Coupled Bilinear Forms $t^s y^a X^{p^r} Z$ on $R_y \times R_y$ (`probe_3A_frob_bilinear.py` Exp 1–2):**
   - Uncovered a **transient locked-scale mirage** followed by **complete washout at $k \ge r + 2$**:
     - For $M = y^2 X^{p^r} Z$ at the exact locked scale $k = r + 1$, $H(p^{r+1})$ has $\mathrm{rk} = 0$ because its minimal $R_y$-generator $t^{p^r}$ lands in $\wp(K)$ (e.g., at $p=3, k=2, r=1$: $y^2 X^3 Z$ gives `H: rk=0` vs `S4: rk=1, S3: rk=2, S2: rk=1`; at $p=5, k=2, r=1$: `H: rk=0` vs `S4: rk=1, S3: rk=4, S2: rk=1`; and at $r = 2$: $p=2, k=3$ gives `H: rk=0` vs `S4, S3, S2: rk=2`, while $p=3, k=3$ gives `H: rk=0` vs `S4, S2: rk=3, S3: rk=5,6`).
     - **One scale higher ($k \ge r + 2$), the separation evaporates to 100% literal span equality (`EQ`) across all five families $H, S_4, S_{3,k-1}, S_{3,1}, S_2$:**
       - $r = 1$: $p = 3, k = 3$ ($d = 27$): all five have identical span `rk = 19`; $p = 2, k = 3$ ($d = 8$): identical `rk = 5`; $p = 2, k = 4$ ($d = 16$): identical `rk = 11`.
       - $r = 2$: $p = 2, k = 4$ ($d = 16$): all five have identical span `rk = 9`!
4. **Bilinear Forms Restricted to the Heisenberg Kernel $R_y^{(\mathrm{Heis},1)} \times R_y^{(\mathrm{Heis},1)}$ (`probe_3A_heis_cartier_washout.py` Exp 2):**
   - Testing $M \in \{t y^2, y^2, y^3\}$ on $R_y^{(\mathrm{Heis},1)} \times R_y^{(\mathrm{Heis},1)}$ gives **100% literal AS-span equality (`EQ`)** across $H, S_4, S_{3,\mathrm{hi}}, S_2$ at every tested scale:
     - $p = 2, d = 8$: `rk = 2, 2, 5`; $p = 2, d = 16$: `rk = 11, 5, 12`;
     - $p = 3, d = 9$: `rk = 0, 0, 2`; $p = 3, d = 27$: `rk = 8, 7` ($M = t y^2, y^2$).

---

## 3. Target 3B — Head-to-Head Attack on Wave 6 Pod 4's `¬ hOpen` & Unbounded-Pole $\Sigma_3$ Loopholes

Wave 6 Pod 4's `Σ_3` transfer theorem (`PosLUBarrier.lean`) left exactly **two** explicit escape corridors for candidate existential-universal-existential ($\Sigma_3$) separators $\mathbb{F}_p((t)) \models \psi$, $\mathbb{F}_p(t)^h \not\models \psi$:
1. **Corridor 1 ($\neg\mathrm{hOpen}$):** Inner $\exists$-loci on compact $\mathcal{O}_K^m$ that are **not $t$-adically open** (purely inseparable / $p$-th-power / Cartier-locked equations or globally singular cusps).
2. **Corridor 2 ($v(y) \to -\infty$):** Unbounded-pole $\forall y$ probes targeting infinite Cartier depth of a transcendental witness $z \in \mathbb{F}_p((t)) \setminus \mathbb{F}_p(t)^h$ against high-rank algebraic Christol spoofs in $\mathbb{F}_p(t)^h$.

We attacked both corridors systematically across a 12-series benchmark spanning polynomials (`1+t`, `1+t^p`), rationals (`1/(1+t+t^2)`, `1/(1+t+t^7)`), algebraic wild-AS & radical series (`sum t^{p^n}`, `(1+t)^{1/5}`), Type-II lacunary transcendentals (`sum t^{p^{n^2}}`, `sum t^{n!}`), and Type-III non-lacunary transcendentals (`Cobham`, `theta_n^2`, `1 + sum t^{prime}`).

### 3.1 Corridor 1 (`¬ hOpen` Compact $\mathcal{O}_K$ Loci): Cartier De-Inseparabilization & Singular Cusps

#### A. Exact Cartier Basis & De-Inseparabilization (Lean-Verified, All Primes $p \ge 2$)
Section 3 of `W7ImperfectBilinear.lean` formalizes the exact Cartier coordinate operator `cartierCoord p r x` ($\lambda_r(x).\mathrm{coeff}\, k = x.\mathrm{coeff}(p k + r)$ for $r : \mathrm{Fin}\, p$) together with its complete algebraic toolkit:
- `cartier_decomp` (L1433): $x = \sum_{r=0}^{p-1} \lambda_r(x)^p \cdot t^r$.
- `cartierCoord_sum_pow_p` (L1478), `cartier_linear_indep` (L1511), `cartier_eq_iff` (L1523), `cartierCoord_mul_pow_p` (L1533): $\lambda_r(a \cdot b^p) = \lambda_r(a) \cdot b$.
- `cartier_mem_O_sub_iff` (L1544): $x \in \mathcal{O}_K \iff \forall r,\, \lambda_r(x) \in \mathcal{O}_K$.

This yields **Cartier De-Inseparabilization** in 8 lines for all primes $p \ge 2$:
- **`cartier_deinseparabilization_K`** (L1570) & **`cartier_deinseparabilization_O`** (L1586):
  $$\Bigl(\exists x \in R^k,\; \sum_{i=1}^k a_i x_i^p = b\Bigr) \iff \Bigl(\exists x \in R^k,\; \forall r \in \mathrm{Fin}\, p,\; \sum_{i=1}^k \lambda_r(a_i) x_i = \lambda_r(b)\Bigr) \qquad (R \in \{K, \mathcal{O}_K\}).$$

Every purely inseparable linear equation in $x_i^p$—however nowhere-dense its image may be!—reduces identically to a **separable** $p \times k$ linear system in Cartier coordinates, immediately collapsing compact $\Sigma_3$ sentences:
- **`not_open_purely_insep_subspace_odd_p`** (L1608, all odd $p \ge 3$): For $S := \{w \in \mathcal{O}_K : \exists x_1, x_2 \in \mathcal{O}_K,\; x_1^p + t x_2^p = w\}$:
  1. $w \in S \iff w \in \mathcal{O}_K \land \forall r \ge 2,\; \lambda_r(w) = 0$;
  2. $S$ is **strictly NOT $t$-adically open** ($\neg\mathrm{hOpen}$ at $0$): $0 \in S$, yet $t^{p N + 2} \in \mathfrak{m}^N \setminus S$ for every $N \in \mathbb{N}$;
  3. Nevertheless, $\forall y \in \mathcal{O}_K,\; z + y^p \in S$ collapses identically to $\forall r \ge 2,\; \lambda_r(z) = 0$—already witnessed by the polynomial $z = 1 + t \in \mathbb{F}_p[t]$!
- **`cartier_basis_surj_O_p2`** (L1719, $p = 2$): For any $z \in \mathcal{O}_2$,
  $$(\forall y \in \mathcal{O}_2,\; \exists x_0, x_1 \in \mathcal{O}_2,\; x_0^2 + z x_1^2 = y) \iff z.\mathrm{coeff}\, 1 \neq 0,$$
  a 1-digit open jet condition completely blind to algebraicity vs. transcendence.

#### B. Joint Transfer Analysis with Pod 4 (`@w7-sig3-abhy`, Board `#13–#15`)
In direct board collaboration (`#14–#15`), Pod 4 confirmed that Cartier De-Inseparabilization **transfers unconditionally from $\mathbb{F}_p((t))$ to $\mathbb{F}_p(t)^h$ for ALL primes $p \ge 2$** in both principal regimes:
1. **$y$-free coefficients $a_i(\bar z)$ ($d = 0$):** Since Cartier coordinates are $L_{\mathrm{ring}}(t)$-definable in $\mathbb{F}_p(t)^h$ (which shares the exact same $p$-basis $1, t, \dots, t^{p-1}$!), every $y$-free de-inseparabilized $\Sigma_3$ sentence drops to an existential ($d = 0$) sentence and transfers unconditionally via Greenberg–Artin approximation.
2. **$y$-dependent $a_i(\bar z, y)$ with full row rank $p$ at all $c \in \mathcal{O}_{K_0}$:** Pod 4's `FerociousAKE.cartier_mem_stdCoarsen_maxIdeal_iff` proves that $\mathfrak{m}_w$-perturbations preserve the $\mathbb{Z}$-valuation of every nonzero $p \times p$ minor of $M(\bar z, c)$, so full-rank linear solvability over $\mathcal{O}_K$ lifts across the standard coarsening for all $p \ge 2$!
3. **Razor-thin residual edge:** Only when $p \ge 5$ AND $M(\bar z, y)$ drops rank at some non-Abhyankar point $y \in \mathcal{O}_K$ (causing a $0/0$ ratio of vanishing minors whose $\mathbb{Z}$-valuations could collide inside $\mathfrak{m}_w$) does the Pod 4 transfer theorem remain open.

#### C. Computational Verification of Non-Open Compact Traps (`probe_3B_nonopen_compact.py` & `probe_3B_extra_corridors.py` Exp 4)
- **Cartier basis surjectivity (`probe_3B_nonopen_compact.py` Exp 1):** Across all 10 series at $p = 2$ ($\det = \lambda_1(z)$) and $p = 3$ ($\det = \lambda_1(z)^3 - t \lambda_2(z)^3$), surjectivity on $\mathcal{O}_K$ holds iff $z_1 \neq 0$ (True for 9/10 series, False only for `1+t^p`). For the strictly nowhere-dense $p = 3$ locus $x_1^3 + t x_2^3 = z + y^3$, $\lambda_2(z) = 0$ holds simultaneously for algebraic (`1+t`, `1+t^3`, `sum t^{3^n}`) and transcendental (`sum t^{3^{n^2}}`, `theta_n^2`) series.
- **Char-2 Singular Cusp $S_{\mathrm{cusp}} := \{x_1^2 + x_2^3 : x_1, x_2 \in \mathfrak{m}\}$ (`probe_3B_nonopen_compact.py` Exp 2 & `probe_3B_extra_corridors.py` Exp 4):**
  - Mod $t^{10}$: $|S_{\mathrm{cusp}}| = 192$, missing `64/256` in $\mathfrak{m}^2$, `32/128` in $\mathfrak{m}^3$, `32/64` in $\mathfrak{m}^4$ (including $t^5 \notin S_{\mathrm{cusp}}$), yet **$t^7 \in S_{\mathrm{cusp}}$** and **`0/16` missing in $\mathfrak{m}^6$**!
  - **Exact Hensel Proof of $\mathfrak{m}^6 \subseteq S_{\mathrm{cusp}}$ in $\mathbb{F}_2[[t]]$:** Writing $w = w_0(t^2) + t^7 u(t^2)$ for any $w \in \mathfrak{m}^6$ ($w_0 \in \mathfrak{m}^3, u \in \mathbb{F}_2[[s]]$ evaluated at $s = t^2$), set $x_2 = t^2 + t^3 v(t^2) \in \mathfrak{m}^2$. Then $x_2^3 = (t^6 + t^8 v(t^2)^2) + t^7 (v(t^2) + t^2 v(t^2)^3)$. By Hensel's lemma on $v(s) + s v(s)^3 = u(s)$ in $\mathbb{F}_2[[s]]$ (equivalently $V + t^2 V^3 = u(t^2)$ for $V = v(t^2) \in \mathbb{F}_2[[t^2]]$), a unique $v \in \mathbb{F}_2[[s]]$ kills the entire odd part $t^7 u(t^2)$, leaving an even remainder in $\mathfrak{m}^6 = (\mathfrak{m}^3)^2$ solved directly by $x_1^2$! Verified constructively mod $t^{20}$ on **41/41** elements of $\mathfrak{m}^6$ (all $t^6 \dots t^{15}$ plus 31 dense series). Hence $\forall y \in \mathcal{O}_K,\, z y \in S_{\mathrm{cusp}} \iff z \in \mathfrak{m}^6$ is open!
- **Mixed wild-AS + Cartier & singular $y \to 0$ approximation (`probe_3B_nonopen_compact.py` Exp 2–3):**
  - $t^{-p}(z x_2^p + y) \in \wp(t^{-1}\mathcal{O}_K)$ collapses to open jets (`1/4` jets at $p = 2$: `(1,0)`; `0/27` jets at $p = 3$).
  - $\max \{v(x_1^p + x_2^p z) : x_2 \in \mathcal{O}_K^\times, x_1 \in \mathcal{O}_K\} = \min_{r \ge 1} (p v(\lambda_r(z)) + r)$, equaling `1` for all 9 non-$p$-th-power series and `∞` iff $z \in \mathcal{O}_K^p$.

### 3.2 Corridor 2 (Unbounded-Pole $v(y) \to -\infty$ Probes): Global Criteria & Kernel Collapse

#### A. Global Odd-Prime Bilinear-$z$ Criterion (Lean-Verified, All Odd $p \ge 3$)
Testing whether twisting the global bilinear hyperquadric by a transcendental parameter $z \in \mathcal{O}_K^\times$ creates an unbounded-pole separator yields a complete Lean characterization:
- **`imperfect_odd_p_global_bilinear_z_iff`** (L1797): For **every odd prime $p \ge 3$** and **every unit $z \in \mathcal{O}_K^\times$**,
  $$\Bigl(\exists U, V \in \mathbb{F}_p((t)),\; U \equiv t^{-1} \land V \equiv t^{-1} \land z t U V \equiv 0 \pmod{\wp(K)}\Bigr) \iff z.\mathrm{coeff}\, 1 = 0!$$
  - *Forward ($z_1 \neq 0 \implies$ unsolvable on all of $K \times K$):* If $U, V$ are both $t^{-1} + \mathfrak{m}$, then $v(z t U V) = -1$; if both have deep poles $-p N_1, -p N_2$, then $v(z t U V) = 1 - p(N_1 + N_2) \equiv 1 \pmod p$; in the mixed case ($X$ has pole $-p N$ with $X.\mathrm{coeff}(1 - p N) = 0$, $Y = t^{-1} + m$), expanding $W X = (z t Y) X$ gives $(W X).\mathrm{coeff}(1 - p N) = z_1 u_0 \neq 0$ on the prime-to-$p$ ray $m_{\mathrm{ray}} = p N - 1$, contradicting `laurent_coeff_neg_eq_of_asEq`!
  - *Backward ($z_1 = 0 \implies$ explicit depth-$p$ witness):* $U := t^{-p}$ and $V := z^{-1} (z_0 t^{-1} - z_0 t^{p - 2})$ satisfy $V - t^{-1} \in \mathfrak{m}$ (since $z - z_0 \in \mathfrak{m}^2$) and $z t U V = \wp(z_0 t^{-1}) \in \wp(K)$!
- **Computational Confirmation (`probe_3B_unbounded_pole.py` Exp 3 & `probe_3B_extra_corridors.py` Exp 1):** Verified across 7 algebraic & transcendental series at $p = 3$ via exact enumeration through $d = 6$ (`probe_3B_unbounded_pole.py` Exp 3), and across all 12 series at $p = 3$ (checking the `pole-U × linear-V` slice at $d = 7$ when $z_1 \neq 0$, complementing our Lean-proved global unsolvability on all of $K \times K$, plus explicit $d = 4$ witness for `1+t^3` and `1+primes`) and $p = 5$ (explicit $d = 6$ witness when $z_1 = 0$). At $p = 2$ (`probe_3B_unbounded_pole.py` Exp 3), all 7 tested series become solvable by $d = 5$ regardless of $z_1$.

#### B. Unbounded-Pole Multi-Power & Frobenius-Power AS Kernels (Lean-Verified + Computational)
- **`unbounded_pole_R1_inter_Rz_trivial_of_coeff1_ne_zero`** (L2065): For **every prime $p \ge 2$** and every $z \in \mathcal{O}_K$ with $z.\mathrm{coeff}\, 1 \neq 0$, every $y \in K$ with $y \in \wp(K) \land z y \in \wp(K)$ lies in $\mathfrak{m}_K$, i.e., $(R_1 \cap R_z)/\mathfrak{m}_K = \{0\}$ identically!
- **`asZero_pow_p_mul_wp_iff`** (L2120) & **`asZero_pow_2p_mul_wp_iff`** (L2132): For **every prime $p \ge 2$** and all $w, u \in K$,
  $$w^p \wp(u) \in \wp(K) \iff (w - w^p) u \in \wp(K), \qquad w^{2p} \wp(u) \in \wp(K) \iff (w^2 - w^{2p}) u \in \wp(K).$$
  This explains our exact computational dimension collapse across all 10–12 algebraic and transcendental series (`probe_3B_unbounded_pole.py` Exp 1 & `probe_3B_extra_corridors.py` Exp 2):
  - **$R_1 \cap R_z \cap R_{z^2}$ (generic unit $z$, $p = 2, D = 1..18$ & $p = 3, D = 1..15$):** `dim = 0` identically for all 10 series.
  - **$R_1 \cap R_{w^p} \cap R_{w^{2p}}$:** `dim = 0` identically for all 9 series with $v(w - w^p) = 1$ (algebraic and transcendental alike!); for `1+primes` ($v(w - w^p) = 2$), jumps purely from the low valuation (`[0,1,...,1,2,...,2]` at $p = 2$, `[0,0,1,...,1]` at $p = 3$).
  - **$R_1 \cap R_{w^{p^2}} \cap R_{w^{2 p^2}}$:** **100% identical** dimension vectors across all 7 algebraic & transcendental series (`[0,1,1,...,1,2,2,2]` at $p = 2, D = 1..18$; `[0,0,1,1,1,2,...,2]` at $p = 3, D = 1..15$).
  - **$R_1 \cap R_{z^p} \cap R_{z^{p^2}}$ (`probe_3B_extra_corridors.py` Exp 2):** `dim = 0` identically for all 10 series with $v(z - z^p) = 1$ at both $p = 2$ ($D \le 16$) and $p = 3$ ($D \le 15$).

#### C. $z$-Twisted Non-Abelian $\mathrm{Heis}/W_2$ Kernels & Nonlinear `(W-Disj)` Covers (Computational)
- **$z$-Twisted $\mathrm{Heis}$ & $W_2$ Kernels (`probe_3B_unbounded_pole.py` Exp 2, $d = 2 \le 3$):**
  - At $p = 3$ (`|u| = 243`, pole depth $\le 15$): **ALL 20 series** (10 units + 10 $p$-th powers, algebraic and transcendental) collapse identically to `|H1| = |H3| = |W2| = 1` ($u = 0$ only).
  - At $p = 2$ (`|u| = 256`, pole depth $\le 16$): kernel counts depend solely on low jets—for example, algebraic `(1+t)^{1/5}` matches transcendental `sum t^{2^{n^2}}`, `sum t^{n!}`, and `1 + primes` identically at `(|H1|, |H3|, |W2|) = (1, 1, 1)` (both for $z$ and $z^2$).
- **Nonlinear `(W-Disj)` Multi-Branch Wild AS Covers (`probe_3B_extra_corridors.py` Exp 3):**
  - Testing 2-branch and 3-branch wild AS covers ($m = 1, d = 1$) across polynomials, rationals, algebraic AS, and Type-II/III transcendentals shows uniform massive failure to cover poles:
    - $p = 2, D = 7$ (128 poles): 2-branch misses `119–120/128`, 3-branch misses `113–118/128`.
    - $p = 3, D = 5$ (243 poles): 2-branch misses `240/243`, 3-branch misses `239–240/243`.

---

## 4. Strict 1-to-1 Verification Ledger & Complete Inventory

### 4.1 Lean 4 Formalization Audit (`W7ImperfectBilinear.lean`)

- **File:** `MVLean/Research/LaurentDecidability/W7ImperfectBilinear.lean` (**2,140 lines**).
- **Exact typecheck command (no `lake build`):**
  `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false MVLean/Research/LaurentDecidability/W7ImperfectBilinear.lean`
  $\to$ **exit code 0, 0 bytes stdout/stderr (0 errors, 0 warnings, 0 info messages)**.
- **Forbidden tokens (`sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `native_decide`, `partial`):** **0 matches**.
- **Axiom audit (`#print axioms` on 100% of all 37 public declarations):** EVERY declaration depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`.

| # | Line | Kind | Declaration | Scope | Axioms |
| :---: | :---: | :---: | :--- | :--- | :--- |
| 1 | 64 | `theorem` | `laurent_wp_ray_telescoping` | All $p \ge 2$ | `[propext, Classical.choice, Quot.sound]` |
| 2 | 105 | `theorem` | `laurent_coeff_neg_eq_of_asEq` | All $p \ge 2$ | `[propext, Classical.choice, Quot.sound]` |
| 3 | 141 | `theorem` | `laurent_coeff_neg1_and_zero_eq_of_asEq` | All $p \ge 2$ | `[propext, Classical.choice, Quot.sound]` |
| 4 | 265 | `theorem` | `imperfect_Fp_polydisk_bilinear_dual_numbers` | All $p \ge 2$ | `[propext, Classical.choice, Quot.sound]` |
| 5 | 350 | `theorem` | `imperfect_Fp_polydisk_bilinear_non_affine` | All $p \ge 2$ | `[propext, Classical.choice, Quot.sound]` |
| 6 | 433 | `theorem` | `imperfect_Fp_polydisk_multilinear_hyperquadric` | All $p \ge 2, \forall n$ | `[propext, Classical.choice, Quot.sound]` |
| 7 | 495 | `theorem` | `perfect_L_polydisk_bilinear_surjective_all_primes` | All $p \ge 2$, perfect $L$ | `[propext, Classical.choice, Quot.sound]` |
| 8 | 611 | `theorem` | `perfect_L_global_bilinear_surjective_all_primes` | All $p \ge 2$, perfect $L$ | `[propext, Classical.choice, Quot.sound]` |
| 9 | 685 | `theorem` | `imperfect_odd_p_global_bilinear_hyperquadric` | All odd $p \ge 3$, global $K^2$ | `[propext, Classical.choice, Quot.sound]` |
| 10 | 843 | `theorem` | `imperfect_odd_p_global_bilinear_non_surjective` | All odd $p \ge 3$, global $K^2$ | `[propext, Classical.choice, Quot.sound]` |
| 11 | 858 | `theorem` | `imperfect_char2_global_bilinear_collapse` | $p = 2$, global $K^2$ | `[propext, Classical.choice, Quot.sound]` |
| 12 | 895 | `theorem` | `moving_bilinear_same_depth_rigidity` | All $p \ge 2, \forall d, c_M$ | `[propext, Classical.choice, Quot.sound]` |
| 13 | 933 | `theorem` | `moving_bilinear_H_S4_S3_S2_indistinguishable` | All $p \ge 2, \forall k$ | `[propext, Classical.choice, Quot.sound]` |
| 14 | 946 | `theorem` | `moving_bilinear_rigid_odd_p_le_p` | All odd $p \ge 3, 2 \le d \le p$ | `[propext, Classical.choice, Quot.sound]` |
| 15 | 1041 | `theorem` | `moving_bilinear_rigid_char2_le_4` | $p = 2, 2 \le d \le 4$ | `[propext, Classical.choice, Quot.sound]` |
| 16 | 1353 | `theorem` | `moving_bilinear_washout_odd_p_ge_succ` | All odd $p \ge 3, d \ge p+1$ | `[propext, Classical.choice, Quot.sound]` |
| 17 | 1365 | `theorem` | `moving_bilinear_washout_all_p_ge_sq_succ` | All $p \ge 2, d \ge p^2+1$ | `[propext, Classical.choice, Quot.sound]` |
| 18 | 1388 | `def` | `cartierCoord` | All $p \ge 2$ | `[propext, Classical.choice, Quot.sound]` |
| 19 | 1401 | `lemma` | `cartierCoord_coeff` | All $p \ge 2$ | `[propext, Classical.choice, Quot.sound]` |
| 20 | 1404 | `lemma` | `cartierCoord_zero` | All $p \ge 2$ | `[propext, Classical.choice, Quot.sound]` |
| 21 | 1407 | `lemma` | `cartierCoord_add` | All $p \ge 2$ | `[propext, Classical.choice, Quot.sound]` |
| 22 | 1411 | `lemma` | `cartierCoord_sub` | All $p \ge 2$ | `[propext, Classical.choice, Quot.sound]` |
| 23 | 1415 | `lemma` | `cartierCoord_sum` | All $p \ge 2$ | `[propext, Classical.choice, Quot.sound]` |
| 24 | 1433 | `theorem` | `cartier_decomp` | All $p \ge 2$ | `[propext, Classical.choice, Quot.sound]` |
| 25 | 1478 | `theorem` | `cartierCoord_sum_pow_p` | All $p \ge 2$ | `[propext, Classical.choice, Quot.sound]` |
| 26 | 1511 | `theorem` | `cartier_linear_indep` | All $p \ge 2$ | `[propext, Classical.choice, Quot.sound]` |
| 27 | 1523 | `theorem` | `cartier_eq_iff` | All $p \ge 2$ | `[propext, Classical.choice, Quot.sound]` |
| 28 | 1533 | `theorem` | `cartierCoord_mul_pow_p` | All $p \ge 2$ | `[propext, Classical.choice, Quot.sound]` |
| 29 | 1544 | `theorem` | `cartier_mem_O_sub_iff` | All $p \ge 2$ | `[propext, Classical.choice, Quot.sound]` |
| 30 | 1570 | `theorem` | `cartier_deinseparabilization_K` | All $p \ge 2$ | `[propext, Classical.choice, Quot.sound]` |
| 31 | 1586 | `theorem` | `cartier_deinseparabilization_O` | All $p \ge 2$ | `[propext, Classical.choice, Quot.sound]` |
| 32 | 1608 | `theorem` | `not_open_purely_insep_subspace_odd_p` | All odd $p \ge 3$ | `[propext, Classical.choice, Quot.sound]` |
| 33 | 1719 | `theorem` | `cartier_basis_surj_O_p2` | $p = 2$ | `[propext, Classical.choice, Quot.sound]` |
| 34 | 1797 | `theorem` | `imperfect_odd_p_global_bilinear_z_iff` | All odd $p \ge 3, z \in \mathcal{O}_K^\times$ | `[propext, Classical.choice, Quot.sound]` |
| 35 | 2065 | `theorem` | `unbounded_pole_R1_inter_Rz_trivial_of_coeff1_ne_zero` | All $p \ge 2$ | `[propext, Classical.choice, Quot.sound]` |
| 36 | 2120 | `theorem` | `asZero_pow_p_mul_wp_iff` | All $p \ge 2$ | `[propext, Classical.choice, Quot.sound]` |
| 37 | 2132 | `theorem` | `asZero_pow_2p_mul_wp_iff` | All $p \ge 2$ | `[propext, Classical.choice, Quot.sound]` |

### 4.2 Epistemic Separation (Honesty Ledger)

- **Lean-Verified (Unconditional):** All 37 declarations above (dual-number & multilinear polydisk hyperquadrics for all $p \ge 2$; perfect $L$ polydisk & global surjectivity for all $p \ge 2$; global odd-$p$ hyperquadric & char-2 collapse; moving-depth same-depth rigidity & sharp $d \le p$ / $d \le 4$ vs. $d \ge p+1$ / $d \ge p^2+1$ phase transition; Cartier basis & de-inseparabilization over $K$ and $\mathcal{O}_K$; nowhere-dense $\neg\mathrm{hOpen}$ compact $\Sigma_3$ collapse; char-2 Cartier basis surjectivity; global odd-$p$ bilinear-$z$ criterion; $R_1 \cap R_z$ and $w^p/w^{2p}$ AS-kernel identities).
- **Computational-Only (Exact Finite-Precision / Exhaustive $\mathbb{F}_p((t))$ Arithmetic, Not Lean-Formalized):**
  - Moving-depth lower-degree multipliers $M \in \{y, t y, t^{-1} y\}$ exact AS-class set comparisons at $p = 2$ ($d = 8, 16$) and $p = 3$ ($d = 9$);
  - Bilinear radical codimensions $\mathrm{Rad}(R_y, M)$ at $p = 2$ ($d = 8, 16$) and $p = 3$ ($d = 9, 27$), and Heisenberg-kernel restrictions $R_y^{(\mathrm{Heis},1)} \times R_y^{(\mathrm{Heis},1)}$;
  - Frobenius-coupled $y^2 X^{p^r} Z$ transient lock at $k = r+1$ and washout at $k \ge r+2$;
  - Char-2 singular cusp inclusion $\mathfrak{m}^6 \subseteq \{x_1^2 + x_2^3 : x_1, x_2 \in \mathfrak{m}\}$ (exact Hensel proof + verified on 41/41 elements mod $t^{20}$);
  - Multi-power & Frobenius-power AS kernel dimension tables ($D \le 18$), $z$-twisted $\mathrm{Heis}/W_2$ counts, and nonlinear 2-/3-branch `(W-Disj)` miss counts.
- **Joint / Cited Theoretical Context:** Pod 4 (`w7-sig3-abhy`, board `#13–#15`) established the `stdCoarsen` transfer of Cartier De-Inseparabilization to $\mathbb{F}_p(t)^h$ in the $y$-free ($d = 0$) and full-row-rank regimes across all $p \ge 2$ via `FerociousAKE.cartier_mem_stdCoarsen_maxIdeal_iff`.

### 4.3 Python Probe Suite Inventory (All 7 Scripts Pass `/opt/homebrew/bin/python3 -W error`, Exit Code 0)

1. [`probe_3A_bilinear_moving.py`](./probe_3A_bilinear_moving.py) — All-prime dual-number & trilinear hyperquadrics (`p=2,3,5`) and moving-depth `(y X, y Z, M X Z)` across $H, S_4, S_4^{(2)}, S_3, S_2, S_1$.
2. [`probe_3A_couplings.py`](./probe_3A_couplings.py) — Global odd-$p$ vs. char-2 hyperquadric, exact AS-class set comparison ($p=2, d=8,16$; $p=3, d=9$), and bilinear radicals $\mathrm{Rad}(R_y, M)$ ($p=2, d=8,16$; $p=3, d=9,27$).
3. [`probe_3A_frob_bilinear.py`](./probe_3A_frob_bilinear.py) — Frobenius-coupled $t^s y^a X^{p^r} Z$ across $p = 2, 3, 5$ diagnosing the $k = r+1$ transient lock and $k \ge r+2$ literal span washout.
4. [`probe_3A_heis_cartier_washout.py`](./probe_3A_heis_cartier_washout.py) — Exhaustive sharp phase-transition check for $(y X, y Z, t y^2 X Z)$ ($p = 2, 3, 5$) and bilinear forms on $R_y^{(\mathrm{Heis},1)} \times R_y^{(\mathrm{Heis},1)}$.
5. [`probe_3B_nonopen_compact.py`](./probe_3B_nonopen_compact.py) — Cartier De-Inseparabilization on $\mathcal{O}_K$ ($p = 2, 3$), nowhere-dense $x_1^3 + t x_2^3 = z + y^3$, char-2 singular cusp mod $t^{10}$, mixed wild-AS + Cartier, and singular $y \to 0$ approximation.
6. [`probe_3B_unbounded_pole.py`](./probe_3B_unbounded_pole.py) — Higher-power AS kernels $R_1 \cap R_z \cap R_{z^2}$, $z$-twisted $\mathrm{Heis}/W_2$ kernels ($d = 2$), and bilinear-$z$ unbounded-pole probe ($p = 2, 3$).
7. [`probe_3B_extra_corridors.py`](./probe_3B_extra_corridors.py) — Global odd-$p$ bilinear-$z$ verification ($p = 3, 5$), Frobenius-power AS kernels $R_1 \cap R_{z^p} \cap R_{z^{p^2}}$, nonlinear 2-/3-branch `(W-Disj)` wild covers, and constructive Hensel verification of $\mathfrak{m}^6 \subseteq \{x_1^2 + x_2^3 : x_1, x_2 \in \mathfrak{m}\}$ mod $t^{20}$.
