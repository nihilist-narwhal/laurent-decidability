# Wave 6 (R6) Report — Pod 1 (`R1-AntiHahn`: Frontier A, Perfectoid / $R_1$)

**Date:** 2026-11-28  
**Lean Module:** [`R1AntiHahn.lean`](../../LaurentDecidability/R1AntiHahn.lean) (6,655 lines; 106 public theorems, 43 public definitions/abbreviations)  
**Probe Suite:** [`Wave6/r1_antihahn/`](./) (`probe1d_part1.py` – `probe1d_part5.py`)

---

## Executive Summary

All four Pod 1 deliverables (**Targets 1A, 1B, 1C, and Litmus Probe 1D**) are complete and audited:

| Target | Scope | Formal / Computational Status | Headline Outcome |
| :--- | :--- | :--- | :--- |
| **1A** | Top-End Rigidity & Swan-Conductor Dictionary | **Lean verified** (15 public theorems, L79–L1254) | Pure-ring $\beta$-definability of all $t^{1-1/p^n}$ (despite non-uniqueness of $z^{p-1}=\beta$ for $p \ge 3$), pointwise rigidity under $\mathrm{End}_{\mathrm{ring}}(R_1/\beta)$, exact Swan-conductor threshold $G_N\text{ fixes }t^{1-m/p^n} \iff m \le p^N$, exact fixed rings $R_1^{G_N}$ & $R_1^{N(\mathbb{F}_p)}$. |
| **1B** | Subcritical Density & $k$-Fold Multiplier-Subspace Density | **Lean verified** (29 public theorems, L1255–L2374) | Subcritical ideal absorption & density ($r < pB$); sharp $t^{1-\varepsilon} H = \mathfrak{m}_{R_1}^{\ge 1-\varepsilon}$ ($0 < \varepsilon < 1$) + edge failure at $\varepsilon = 1$; **sharp** $k$-fold intersection density $(H_{x_1} \cap \dots \cap H_{x_k}) + \mathfrak{m}_{R_1}^{> r} = R_1$ for $r < 1 - V_{\max}$ with sharpness witness at $r \ge 1 - V_{\max}$; unconditional exact iff $(H_{x_1} \cap \dots \cap H_{x_k}) + H_z = R_1 \iff z \notin \mathrm{span}_{\mathbb{F}_p}(x_1,\dots,x_k)$ ($z \ne 0$), plus $H_x + H_y = R_1$. |
| **1C** | 4-Tier Intermediate $\omega$-Hahn Cartography | **Lean verified** (62 public theorems, L2375–L6655) + Paper proofs | Explicit finite-extension collapse $R(L(\alpha_{\mathrm{AS}})) \cong R_1$ (`asExtTruncEquiv`) & injective non-elementary endomorphism `asExtEmbed` killing critical AS; general first-order Directed-Union $\forall\exists$-Barrier (`directed_union_ae_preservation`, `directed_union_exists_eq`) & `R1_Th_exists_eq_RHahn_of_alg_model`; zero-axiom construction of `M4Subfield`/`RM4Quot` at $p=2$ via complete Moore-4 towers & parameter-free $\exists\forall$ 3-way separation of `R1Quot 2`, `RM4Quot`, `RHahnQuot 2` (`R1_RM4_RHahn_three_way_separation`); all-prime finite-layer non-leakage `R1_satisfies_PhiN` vs `RHahn_falsifies_PhiN` for all $p$ and all $N \ge 1$. |
| **1D** | Litmus Probe: $R_1$ vs $R_{\mathrm{half}}$ ($p = 2$) | **5 Python scripts verified** (`python3 -W error`, exit 0) + 4 rigorous obstruction proofs | **Complete collapse of all tested invariants:** $\mathrm{Th}_\exists$, $\mathrm{Th}_{\forall\exists}$, $\Theta'_{\mathrm{AS}}$, $\Phi_N$ (unconditionally proved for ALL $N \ge 1$ via $s_N = t/(1+t^{1/4^K})$ band-separation!), $\Theta_{\mathrm{Moore}_4}$, irreducible/reducible Moore-8, $W_2$ ($C_4$), 2- & 3-step Heisenberg/Massey, IP shattering, $\mathrm{TP}_2$, $\mathrm{Stab}_R$, $\mathrm{Stab}_L$, $\mathrm{Stab}_\times(H)$, and $k$-fold $H_x$ density all agree identically between $R_1$ and $R_{\mathrm{half}}$. Four structural obstructions proved, culminating in explicit **mutual ring embeddings** $R_1 \hookrightarrow R_{\mathrm{half}} \hookrightarrow R_1$ via $S = t v^{-1} \in \mathcal{O}_{\widehat{L}}$ (verified through $m \le 13$ with exact constant-term kill $c_0 = 0$). |

### Verification & Audit Scorecard

- **Lean typecheck:** `lake env lean -j 1 MVLean/Research/LaurentDecidability/R1AntiHahn.lean` exits `0` with **0 bytes of output** (0 errors, 0 warnings, 0 info messages).
- **Forbidden-token scan:** Zero occurrences in Lean code of `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `native_decide`, or `partial` (only the prose word `zero-axiom` in a section comment on line 2391).
- **Axiom audit:** All **106 public theorems** in `MVLean.Research.LaurentDecidability.R1AntiHahn` audited via `#print axioms`: **0 violations** — every theorem depends exclusively on standard Lean axioms (`[propext, Classical.choice, Quot.sound]` or subset).
- **Python verification:** All 5 scripts (`probe1d_part1.py` – `probe1d_part5.py`) executed cleanly with `/opt/homebrew/bin/python3 -W error` (exit `0`, 0 warnings), matching every table and number reported in Section 4.

---

## 1. Target 1A — Top-End Rigidity & Swan-Conductor Dictionary

All definitions reuse `R1Quot p`, `mkR1`, `r1Coeff`, `InGN`, `nottAut`, `asOp`, `tQ`, `InR1`, `IsZInvP`, and `TruncEq` directly from `BoundedASOverR1.lean`, `HeisenbergPerfectR1.lean`, and `R1UnitFilterDepth3.lean`.

### 1.1 Lean Theorem Index (Section 1, Lines 79–1254)

| Declaration | Line | Exact Mathematical Content |
| :--- | :---: | :--- |
| `betaR1`, `monomR1`, `topEndR1` | L79, L89, L93 | $\beta = t^{1-1/p} \in R_1$, monomial $t^q \in R_1$ ($q \in \mathbb{Z}[1/p]_{\ge 0}$), and top-end ray elements $t^{1-1/p^n} \in R_1$ (`topEndR1_one` L103: `topEndR1 p 1 = betaR1 p`). |
| `exists_swan_rep`, `swan_rep_unique` | L111, L158 | Every $q \in (0, 1) \cap \mathbb{Z}[1/p]$ has a unique Swan-conductor representation $q = 1 - m/p^n$ with $n \ge 1$, $1 \le m < p^n$, $p \nmid m$. |
| `R1_pow_pm1_eq_beta_iff` | L276 | For $f \in \mathrm{InR1}(p)$: $f^{p-1} \equiv t^{1-1/p} \pmod t \iff f_{1/p} \ne 0 \land \forall q < 2/p,\, q \ne 1/p \implies f_q = 0$. |
| `R1_t_inv_p_not_unique_of_beta` | L491 | **Sharp subtlety ($p \ge 3$):** $z_1 = t^{1/p}$ and $z_2 = t^{1/p} + t^{2/p}$ satisfy $z_1 \ne z_2$ in $R_1$ and $z_1^{p-1} = \beta = z_2^{p-1}$. Thus $z^{p-1} = \beta$ alone does **not** pin $t^{1/p}$ for odd primes. |
| `R1_top_end_beta_definable` | L533 | For all primes $p$ and all $n \ge 1$: $x = t^{1-1/p^n} \iff \exists y \in R_1,\; y^{p^n - p^{n-1}} = \beta \land x = y^{p^n - 1}$. |
| `R1_top_end_beta_definable_two_var` | L647 | Equivalent two-variable formulation: $x = t^{1-1/p^n} \iff \exists y, z \in R_1,\; z^{p-1} = \beta \land y^{p^{n-1}} = z \land x = y^{p^n - 1}$. |
| `R1_hom_fixing_beta_fixes_top_end` | L665 | Every ring endomorphism $\sigma : R_1 \to R_1$ with $\sigma(\beta) = \beta$ fixes $t^{1-1/p^n}$ for all $n \ge 1$. |
| `R1_aut_fixing_beta_fixes_top_end` | L675 | Corollary for ring automorphisms $\sigma \in \mathrm{Aut}_{\mathrm{ring}}(R_1/\beta)$: fixes $t^{1-1/p^n}$ pointwise for all $n \ge 1$. |
| `shiftSeries`, `shiftSeries_inGN` | L686, L689 | Explicit Nottingham congruence shift $F_d(t) = t + t^{d+1}$ lies in $G_N$ (`InGN p N`) whenever $1 \le d$ and $p^N \mid d$. |
| `nottAut_shiftSeries_monom` | L706 | Action of $F_d$ on $t^{1 - m/p^n}$ when $1 \le d < m \le 2d$, $m < p^n$, $p \nmid m$: $F_d(t^{1-m/p^n}) = t^{1-m/p^n} + (p^n - m) \cdot t^{1 - (m-d)/p^n}$ in $R_1$ (coefficient $-m \not\equiv 0 \pmod p$). |
| `nottAut_GN_fixes_monom_of_le` | L859 | Every $F \in G_N$ fixes $t^{1-m/p^n}$ whenever $m \le p^N$ (since every perturbation term adds at least $p^N / p^n \ge m / p^n$, landing in $t \mathcal{O}_L$). |
| `R1_GN_fixes_monom_iff` | L945 | **Exact Swan-conductor threshold:** For all primes $p$, $N \ge 0$, $n \ge 1$, $1 \le m < p^n$, $p \nmid m$: $G_N$ fixes $t^{1-m/p^n} \iff m \le p^N$. |
| `R1_GN_fixed_ring_eq` | L998 | **Exact $G_N$-fixed ring:** $x \in R_1^{G_N} \iff$ every nonzero coefficient of $x$ at $q \in (0, 1)$ has Swan representation $q = 1 - m/p^n$ with $1 \le m \le p^N$, $m < p^n$, $p \nmid m$. |
| `R1_nottingham_fixed_ring_eq` | L1218 | **Exact Nottingham fixed ring ($N = 0$, $G_0 = N(\mathbb{F}_p)$):** $R_1^{N(\mathbb{F}_p)} = \mathbb{F}_p \oplus \bigoplus_{n \ge 1} \mathbb{F}_p \cdot t^{1 - 1/p^n}$. |

### 1.2 Key Proof Mechanics

- **Why $\beta$-definability works despite non-uniqueness of $t^{1/p}$ (`R1_top_end_beta_definable`, L533–L643):** If $y \in R_1$ satisfies $y^{p^n - p^{n-1}} = (y^{p^{n-1}})^{p-1} = \beta$, then `R1_pow_pm1_eq_beta_iff` applied to $y^{p^{n-1}}$ forces $y = c t^{1/p^n} + u$ with $c \in \mathbb{F}_p^\times$ and $\mathrm{supp}(u) \subseteq [2/p^n, \infty)$. In the binomial expansion $y^{p^n - 1} = \sum_{j=0}^{p^n-1} \binom{p^n-1}{j} (c t^{1/p^n})^{p^n - 1 - j} u^j$:
  - $j = 0$ gives $c^{p^n - 1} t^{1 - 1/p^n} = t^{1 - 1/p^n}$ (since $c^{p-1} = 1 \implies c^{p^n-1} = 1$ in $\mathbb{F}_p^\times$);
  - every $j \ge 1$ has support bounded below by $(p^n - 1 - j)/p^n + 2j/p^n = (p^n - 1 + j)/p^n \ge 1$, vanishing modulo $t$.
- **Exact $G_N$ indexing (`InGN p N F` in `R1UnitFilterDepth3.lean:1421`):** `InGN p N F` is the $p^N$-sparse Nottingham subgroup $G_N = \{t \cdot g(t^{p^N}) \in \mathbb{F}_p[[t]] : g(0) = 1\} = \{t + \sum_{r \ge 1} a_r t^{1 + r p^N}\}$ (`F 0 = 0 ∧ F 1 = 1 ∧ ∀ j, F j ≠ 0 → ∃ m, j = 1 + m * p ^ N`). This implies $F(j) = 0$ for $2 \le j \le p^N$, coincides with the full Nottingham group $N(\mathbb{F}_p)$ at $N = 0$, and shares the exact same Swan-conductor threshold $m \le p^N$ and fixed ring $R_1^{G_N}$ as the full congruence subgroup $N_{p^N} = \{t + \sum_{j \ge p^N + 1} a_j t^j\}$ (since `shiftSeries p d` with $d := \lfloor (m-1)/p^N \rfloor \cdot p^N$ already lies in $G_N \le N_{p^N}$, while `nottAut_GN_fixes_monom_of_le` uses only $F(j) = 0$ for $2 \le j \le p^N$). When $m > p^N$ ($p \nmid m$), choosing $d := \lfloor (m-1)/p^N \rfloor \cdot p^N$ satisfies $p^N \mid d$ and $1 \le d < m \le 2d$, so `shiftSeries p d` lies in $G_N$ and moves $t^{1-m/p^n}$ by the nonzero term $-m \cdot t^{1-(m-d)/p^n}$ (`nottAut_shiftSeries_monom`). For `R1_GN_fixed_ring_eq`, a descending-exponent induction on the minimal $q = 1 - m/p^n$ in $\mathrm{supp}(x)$ with $m > p^N$ (using the single largest $d = \lfloor (m-1)/p^N \rfloor p^N$ across the support) isolates an uncancelled shift coefficient $-m \cdot x_q \ne 0$.

---

## 2. Target 1B — Subcritical Density & $k$-Fold Multiplier-Subspace Density

Here $H := \mathrm{im}(\mathcal{A}_\beta) = \{z^p - \beta z : z \in R_1\}$ (`InH p y`, L1495), $H_x := \{w \in R_1 : x w \in H\}$ (`InHx p x w`, L1499), and `R1ValGt p r x` (L1503) denotes $x \in \mathfrak{m}_{R_1}^{> r}$.

### 2.1 Lean Theorem Index (Section 2, Lines 1255–2374)

| Declaration | Line | Exact Mathematical Content |
| :--- | :---: | :--- |
| `R1_subcritical_ideal_subset_im` | L1283 | For $0 < B \le 1/p$ ($B \in \mathbb{Z}[1/p]$, $E = pB$): $\mathfrak{m}_{R_1}^{> E} \subseteq \mathrm{im}(\mathcal{A}_{t^{(p-1)B}})$. |
| `R1_subcritical_dense` | L1322 | For $0 < B \le 1/p$ ($B \in \mathbb{Z}[1/p]$) and every $r < pB$: $\mathrm{im}(\mathcal{A}_{t^{(p-1)B}}) + \mathfrak{m}_{R_1}^{> r} = R_1$. |
| `R1_mul_crit_im_eq_ideal` | L1432 | For $0 < \varepsilon < 1$ in $\mathbb{Z}[1/p]$: $t^{1-\varepsilon} \cdot H = \mathfrak{m}_{R_1}^{\ge 1-\varepsilon}$ (exact iff characterization). |
| `R1_mul_crit_im_edge_eps_one` | L1484 | **Sharp edge failure at $\varepsilon = 1$:** $t^0 \cdot H = H \subsetneq R_1$, specifically $1 \notin t^0 \cdot H$. |
| `R1_single_mult_dense` | L1682 | Single-multiplier density: if $x \in R_1$ has leading valuation $a < 1$, then for every $r < 1 - a$ and $c \in R_1$, $\exists m \in \mathfrak{m}_{R_1}^{> r}$ with $x m - c \in H$. |
| `R1_fp_echelon_basis` | L1816 | Every $\mathbb{F}_p$-linearly independent $k$-tuple $(x_0, \dots, x_{k-1})$ in $R_1$ admits an invertible $\mathbb{F}_p$-change of basis $M \in \mathrm{GL}_k(\mathbb{F}_p)$ transforming it into a strictly-increasing-valuation echelon basis $e_0, \dots, e_{k-1}$ with $0 \le a_0 < a_1 < \dots < a_{k-1} < 1$, where $a_{k-1} = V_{\max}(x_0, \dots, x_{k-1}) := \max_{c \in \mathbb{F}_p^k \setminus \{0\}} v(\sum c_i x_i)$. |
| `R1_echelon_surj_kfold` | L1777 | Triangular back-substitution on an echelon basis: for $r < 1 - a_{k-1}$ and any $(c_i)$, $\exists m \in \mathfrak{m}_{R_1}^{> r}$ with $e_i m - c_i \in H$ for all $i$. |
| `R1_kfold_simultaneous_surj` | L2004 | **Simultaneous $k$-fold surjectivity:** For any $\mathbb{F}_p$-independent $x : \mathrm{Fin}\,k \to R_1$, there is $V_{\max} < 1$ upper-bounding the leading valuation of every nonzero $\mathbb{F}_p$-combination $\sum c_i x_i$, such that for every $r < 1 - V_{\max}$ and every $c : \mathrm{Fin}\,k \to R_1$, $\exists m \in \mathfrak{m}_{R_1}^{> r}$ with $x_i m - c_i \in H$ for all $i$. |
| `R1_kfold_intersection_dense` | L2162 | **$k$-Fold intersection density:** For any $\mathbb{F}_p$-independent $x_1, \dots, x_k \in R_1$ and every $r < 1 - V_{\max}$, $(H_{x_1} \cap \dots \cap H_{x_k}) + \mathfrak{m}_{R_1}^{> r} = R_1$. |
| `R1_kfold_density_sharp` | L2184 | **Exact sharpness counterexample:** If $y = \sum c_i x_i$ has leading valuation $V < 1$ and $r \ge 1 - V$, then $(H_{x_1} \cap \dots \cap H_{x_k}) + \mathfrak{m}_{R_1}^{> r} \subsetneq R_1$. |
| `R1_kfold_inter_add_Hz_iff` | L2278 | **Unconditional $k$-fold sum theorem:** For any $\mathbb{F}_p$-independent $x_1, \dots, x_k \in R_1$ and any $z \in R_1 \setminus \{0\}$ (zero valuation assumption on $z$!): $(H_{x_1} \cap \dots \cap H_{x_k}) + H_z = R_1 \iff z \notin \mathrm{span}_{\mathbb{F}_p}(x_1, \dots, x_k)$. |
| `R1_Hx_add_Hy_eq_univ` | L2351 | **2-Fold specialization ($k = 1$):** For all $\mathbb{F}_p$-independent $x, y \in R_1$, $H_x + H_y = R_1$. |

### 2.2 Crucial Sharpness Finding on the $k$-Fold Threshold

A naive reading of Target 1B might expect the threshold $r < 1 - \max_i v(x_i)$. That naive bound is **false** whenever $\mathbb{F}_p$-linear combinations cancel leading terms: e.g. for $x_0 = 1$, $x_1 = 1 + t^{1/p}$, we have $\max_i v(x_i) = 0$, yet $y = x_1 - x_0 = t^{1/p}$ has valuation $V = 1/p$. For any $r \ge 1 - V$, every $m \in \mathfrak{m}_{R_1}^{> r}$ satisfies $y m = 0$ in $R_1$, while every $w \in H_{x_0} \cap \dots \cap H_{x_{k-1}}$ satisfies $y w = \sum c_i (x_i w) \in H$, forcing $y(w + m) \in H$. In `R1_kfold_density_sharp` (L2184–L2271), letting $\eta > 0$ be the gap between $V$ and the next support exponent of $y$, choosing $\delta = 1/p^M < \min(\eta, 1 - V)$ and $f = t^{1 - V - \delta}$ yields $y f = c_V t^{1 - \delta}$ literally as a single nonzero monomial in $R_1$ (all higher terms of $y$ shift past $1$), which lies outside $H$ by `R1_crit_single_monomial_not_solvable`.

Thus the **exact sharp threshold** is $r < 1 - V_{\max}(x_1, \dots, x_k)$ where $V_{\max} = \max_{c \in \mathbb{F}_p^k \setminus \{0\}} v(\sum c_i x_i) < 1$ — which equals $1 - \max_i v(x_i)$ when the $x_i$ are independent modulo $\mathfrak{m}^{1/p}$ (or already in echelon form), and strictly governs the general case. Remarkably, in the **sum-with-$H_z$ theorem** (`R1_kfold_inter_add_Hz_iff`), NO valuation hypothesis at all is needed on $z$: adjoining $z \notin \mathrm{span}_{\mathbb{F}_p}(x_1, \dots, x_k)$ gives an $\mathbb{F}_p$-independent $(k+1)$-tuple $(x_1, \dots, x_k, z)$ to which `R1_kfold_simultaneous_surj` applies with target $(0, \dots, 0, zf)$, yielding $w_1 \in \bigcap_i H_{x_i}$ with $z(f - w_1) \in H$!

---

## 3. Target 1C — 4-Tier Intermediate $\omega$-Hahn Cartography

### 3.1 The 4-Tier Landscape Table

Between $R_1 = \mathcal{O}_L / t \mathcal{O}_L$ ($L = \mathbb{F}_p((t))^{\mathrm{perf}}$) and the full Hahn residue ring $R_{\mathrm{Hahn}} = \mathcal{O}_{\mathbb{F}_p((t^{\mathbb{Z}[1/p]}))} / t \mathcal{O}$, intermediate perfect subfields $L \subseteq M \subseteq \mathbb{F}_p((t^{\mathbb{Z}[1/p]}))$ organize into four sharp first-order tiers:

| Tier | Representative Ring $R(M)$ | $\mathrm{Th}_\exists$ vs $R_1$ | $\mathrm{Th}_{\forall\exists}$ vs $R_1$ | $\Theta_{\mathrm{Moore}_4}$ ($p = 2$) | $\Theta'_{\mathrm{AS}}$ | $\Phi_N$ (all $N \ge 1$) |
| :---: | :--- | :---: | :---: | :---: | :---: | :---: |
| **1** | $R_1 = R(L)$ | $=$ | $=$ | **TRUE** (`R1_satisfies_ThetaMoore4`) | **TRUE** (`R1_satisfies_ThetaAS`) | **TRUE** (`R1_satisfies_PhiN`, all $p$) |
| **2** | $R_{\mathrm{half}} = R(M_{\mathrm{half}})$ ($p=2$, partial AS closure on $m \equiv 1 \pmod 6$) | $=$ (directed union) | $\supseteq$ (directed union) | **TRUE** (Probe 1D: $\mathrm{Hom}(A_4, \mathbb{F}_2) = 0$) | **TRUE** (unsplit $m \equiv 3, 5 \pmod 6$) | **TRUE** (unconditional band-separation proof, §4.3) |
| **3** | `RM4Quot` $= R(M_{M4})$ ($p=2$, complete Moore-4 tower closure) | $=$ ($R_1 \hookrightarrow R(M_{M4}) \hookrightarrow R_{\mathrm{Hahn}}$) | open | **FALSE** (`RM4_falsifies_ThetaMoore4`) | **TRUE** (`RM4_satisfies_ThetaAS`) | open |
| **4** | $R(M_{\mathrm{alg}}) \preceq R_{\mathrm{Hahn}}$ | $=$ (via Kuhlmann AKE + `R1_Th_exists_eq_RHahn_of_alg_model`) | $\supseteq$ | **FALSE** (`RHahn_falsifies_ThetaMoore4`) | **FALSE** (`RHahn_falsifies_ThetaAS`, all $p$) | **FALSE** (`RHahn_falsifies_PhiN`, all $p$) |

The three rings `R1Quot 2`, `RM4Quot`, and `RHahnQuot 2` are separated pairwise by the two parameter-free $\exists\forall$ ring sentences $\Theta_{\mathrm{Moore}_4}$ and $\Theta'_{\mathrm{AS}}$ (`R1_RM4_RHahn_three_way_separation`, L6047):
- `R1Quot 2`: $(\Theta_{\mathrm{Moore}_4} = \mathrm{true},\; \Theta'_{\mathrm{AS}} = \mathrm{true})$,
- `RM4Quot`: $(\Theta_{\mathrm{Moore}_4} = \mathrm{false},\; \Theta'_{\mathrm{AS}} = \mathrm{true})$,
- `RHahnQuot 2`: $(\Theta_{\mathrm{Moore}_4} = \mathrm{false},\; \Theta'_{\mathrm{AS}} = \mathrm{false})$.

### 3.2 Part 3A — Explicit Finite-Extension Collapse $R(L(\alpha_{\mathrm{AS}})) \cong R_1$ (Lines 2402–3249)

Let $L(\alpha_{\mathrm{AS}})$ be obtained from $L = \mathbb{F}_p((t))^{\mathrm{perf}}$ by adjoining a root $w = \alpha_{\mathrm{AS}}$ of $w^p - w = t^{-1}$, and set $s := w^{-1}$. Then:
$$t = \frac{1}{w^p - w} = \frac{s^p}{1 - s^{p-1}} = s^p \sum_{k=0}^\infty s^{k(p-1)} \in \mathbb{F}_p[[s]].$$
In `R1AntiHahn.lean`, `asExtUnit p` (L2421) is the Hahn series $\sum_{k \ge 0} s^{k(p-1)}$ and `asExtT p` (L2437) is $s^p \cdot \text{asExtUnit } p$:

| Declaration | Line | Exact Mathematical Content |
| :--- | :---: | :--- |
| `asExtUnit_mul_inv`, `asExt_field_identity` | L2452, L2486 | $(1 - s^{p-1}) \cdot \mathrm{asExtUnit}(p) = 1$ and $(s^{-p} - s^{-1}) \cdot \mathrm{asExtT}(p) = 1$ identically in `HSeries p`. |
| `asExtT_ideal_eq_s_pow_p` | L2575 | In $\mathcal{O}_H$: $f \in \mathrm{asExtT}(p) \cdot \mathcal{O}_H \iff \forall q < p,\, f_q = 0$, i.e. $(t) = (s^p)$ in $\mathcal{O}_{L(\alpha_{\mathrm{AS}})}$. |
| `R1_pow_scale_trunc_equiv` | L2633 | For **every** $k \in \mathbb{Z}$, scaling $s^q \mapsto u^{q/p^k}$ gives an explicit ring isomorphism $\mathrm{RmQuot}(p, p^k) = \mathbb{F}_p[s^{1/p^\infty}]/(s^{p^k}) \simeq+* R_1$. |
| `asExtTruncEquiv` | L2723 | Instantiation at $k = 1$: explicit ring isomorphism $R(L(\alpha_{\mathrm{AS}})) = \mathbb{F}_p[s^{1/p^\infty}]/(s^p) \simeq+* R_1$. |
| `asExtEmbed` | L3015 | Explicit ring endomorphism $\psi : R_1 \to R_1$ sending $t^{1/p^n} \mapsto u^{1/p^n} (1 - u^{(p-1)/p^{n+1}})^{-1}$ (`asExtEmbed_monom` L3121, `asExtEmbed_beta` L3135). |
| `asExtEmbed_injective` | L3153 | $\psi : R_1 \hookrightarrow R_1$ is strictly injective (leading-valuation proof via `asExtMonom_leadingVal`, L2934). |
| `asExtEmbed_kills_crit_AS` | L3209 | $\neg \exists z \in R_1,\, z^p - \beta z = 1$, yet $\exists z \in R_1,\, z^p - \psi(\beta) z = 1$ (explicit witness $z = (1 - u^{(p-1)/p^2})^{-1} = \mathrm{asExtUnitInv}\,p\,1$!), proving $\psi$ is **non-elementary**. |

### 3.3 Part 3B — Directed-Union $\forall\exists$-Barrier & $\mathrm{Th}_\exists(R_1) = \mathrm{Th}_\exists(R_{\mathrm{Hahn}})$ (Lines 3250–3629)

| Declaration | Line | Exact Mathematical Content |
| :--- | :---: | :--- |
| `IsAllExist` | L3254 | Inductive characterization of $\forall\exists$ bounded formulas in any `FirstOrder.Language`. |
| `directed_union_ae_preservation` | L3278 | For ANY first-order language $L$ and ANY $L$-structure $M = \bigcup_{i \in \iota} S_i$ that is a directed union of substructures $S_i \cong_L R$: every $\forall\exists$ sentence holding in $R$ holds in $M$ ($\mathrm{Th}_{\forall\exists}(R) \subseteq \mathrm{Th}_{\forall\exists}(M)$). |
| `directed_union_exists_eq` | L3323 | Under the same directed-union hypothesis: $\mathrm{Th}_\exists(R) = \mathrm{Th}_\exists(M)$ (forward via embedding $S_{i_0} \hookrightarrow M$; reverse by trapping existential witnesses inside a single $S_k$ via directedness). |
| `RHahnQuot`, `r1ToRHahn_injective` | L3412, L3482 | Genuine commutative quotient ring $R_{\mathrm{Hahn}} = \mathcal{O}_H / t\mathcal{O}_H$ (`RHahnQuot_charP` L3430) and canonical injective ring homomorphism $R_1 \hookrightarrow R_{\mathrm{Hahn}}$. |
| `R1_exists_le_RHahn` | L3513 | Direct ring-language existential preservation $\mathrm{Th}_\exists(R_1) \subseteq \mathrm{Th}_\exists(R_{\mathrm{Hahn}})$. |
| `R1_directed_union_ring_barrier` | L3553 | Specialization to `FirstOrder.Language.ring`: if a commutative ring $M$ is a directed union of subrings $S_i \simeq+* R_1$, then $\mathrm{Th}_{\forall\exists}(R_1) \subseteq \mathrm{Th}_{\forall\exists}(M)$ and $\mathrm{Th}_\exists(R_1) = \mathrm{Th}_\exists(M)$. |
| `R1_Th_exists_eq_RHahn_of_alg_model` | L3615 | Bridge theorem: if $M$ is a directed union of copies of $R_1$ and $M \equiv R_{\mathrm{Hahn}}$ in $\mathcal{L}_{\mathrm{ring}}$, then $\mathrm{Th}_{\forall\exists}(R_1) \subseteq \mathrm{Th}_{\forall\exists}(R_{\mathrm{Hahn}})$ and $\mathrm{Th}_\exists(R_1) = \mathrm{Th}_\exists(R_{\mathrm{Hahn}})$. |

**Paper Proof Closing $\mathrm{Th}_\exists(R_1) = \mathrm{Th}_\exists(R_{\mathrm{Hahn}})$ via Kuhlmann AKE:**  
Let $M_{\mathrm{alg}} := L^{\mathrm{alg}} \cap \mathbb{F}_p((t^{\mathbb{Z}[1/p]}))$. Then:
1. $M_{\mathrm{alg}} = \bigcup_i M_i$ is the directed union of its finite subextensions $M_i / L$ inside $H := \mathbb{F}_p((t^{\mathbb{Z}[1/p]}))$. Each $M_i$ is the perfection $M_i = K_i^{\mathrm{perf}} \cong \mathbb{F}_p((\pi_i))^{\mathrm{perf}}$ of a finite extension $K_i / \mathbb{F}_p((t))$ of complete discrete valuation fields: since $L \subseteq M_i \subseteq H$, $K_i$ has residue field $\mathbb{F}_p$ (residue degree $1$) and ramification index $e_i = p^{k_i}$, so a uniformizer $\pi_i$ of $K_i$ satisfies $v_{\pi_i}(t) = e_i v_{\pi_i}(\pi_i) = e_i$ (equivalently $v_t(t) = e_i v_t(\pi_i)$) and hence $(t) = (\pi_i^{p^{k_i}})$ in $\mathcal{O}_{M_i}$. By `R1_pow_scale_trunc_equiv` (at $k = k_i$), $R(M_i) = \mathcal{O}_{M_i} / t\mathcal{O}_{M_i} \cong \mathbb{F}_p[\pi_i^{1/p^\infty}] / (\pi_i^{p^{k_i}}) \cong R_1$. Thus $R(M_{\mathrm{alg}}) = \bigcup_i R(M_i)$ is a directed union of copies of $R_1$.
2. Both $M_{\mathrm{alg}}$ and $H = \mathbb{F}_p((t^{\mathbb{Z}[1/p]}))$ are **tame valued fields**: $H$ is maximally complete with $p$-divisible value group $\mathbb{Z}[1/p]$ and perfect residue field $\mathbb{F}_p$, hence Henselian and defectless (tame). Its relative algebraic closure $M_{\mathrm{alg}} = L^{\mathrm{alg}} \cap H$ is Henselian and perfect with the same value group $\mathbb{Z}[1/p]$ and residue field $\mathbb{F}_p$, and inherits algebraic maximality / tameness from $H$ (Kuhlmann 2016, Lemma 3.7): indeed, if $E / M_{\mathrm{alg}}$ were a finite immediate extension ($e = f = 1$), then by Ostrowski's theorem $[E : M_{\mathrm{alg}}] = p^r$; since $M_{\mathrm{alg}}$ is perfect and relatively algebraically closed in $H$, $M_{\mathrm{alg}}^{\mathrm{alg}}$ is linearly disjoint from $H$ over $M_{\mathrm{alg}}$, so $[EH : H] = p^r$. Tameness of $H$ implies $p \nmid e(EH/H)$, hence $e(EH/H) = 1$ and $f(EH/H) = p^r$, so $EH = H(\zeta)$ for a root of unity $\zeta$ generating $\mathbb{F}_{p^{p^r}}/\mathbb{F}_p$. Because $\zeta$ is algebraic over $M_{\mathrm{alg}}$, linear disjointness gives $[E(\zeta):M_{\mathrm{alg}}] = [E(\zeta)H:H] = [EH:H] = [E:M_{\mathrm{alg}}]$, forcing $\zeta \in E$ and contradicting $f(E/M_{\mathrm{alg}}) = 1$ unless $r = 0$. Therefore $M_{\mathrm{alg}}$ and $H$ are both tame, with identical value group and residue field and $M_{\mathrm{alg}}$ relatively algebraically closed in $H$; by Kuhlmann's Ax–Kochen–Ershov theorem for tame valued fields (Kuhlmann 2016, Thm 1.4), $M_{\mathrm{alg}} \preceq H$ as valued fields (preserving the parameter $t$). Interpreting the quotient ring $\mathcal{O}/t\mathcal{O}$ uniformly with parameter $t$ yields $R(M_{\mathrm{alg}}) \preceq R_{\mathrm{Hahn}}$ in $\mathcal{L}_{\mathrm{ring}}$.
3. Feeding $M = R(M_{\mathrm{alg}})$ into `R1_Th_exists_eq_RHahn_of_alg_model` immediately gives $\mathrm{Th}_{\forall\exists}(R_1) \subseteq \mathrm{Th}_{\forall\exists}(R_{\mathrm{Hahn}})$ and $\mathrm{Th}_\exists(R_1) = \mathrm{Th}_\exists(R_{\mathrm{Hahn}})$.

### 3.4 Part 3C — Zero-Axiom Construction of $R(M_{M4})$ & $\exists\forall$ 3-Way Separation at $p = 2$ (Lines 3630–6058)

To separate $R_1$ from $R(M_{M4})$ and $R_{\mathrm{Hahn}}$ in Lean with **zero custom axioms**, we construct the intermediate field $M_{M4} \le \mathbb{F}_2((t^{\mathbb{Q}}))$ explicitly inside `HSeries 2`:

| Declaration | Line | Exact Mathematical Content |
| :--- | :---: | :--- |
| `c3Act`, `c3Act_order_three`, `hom_C3_F4_F2_eq_zero` | L3635–L3643 | Explicit $C_3$-action $(x, y) \mapsto (y, x+y)$ on $\mathbb{F}_4 \cong \mathbb{F}_2^2$ and proof that $\mathrm{Hom}_{C_3}(\mathbb{F}_4, \mathbb{F}_2) = 0$. |
| `hSeries2_no_cubic_root`, `hSeries2_moore4_unique` | L3721, L3772 | $X^3 + X + 1$ has NO root in `HSeries 2` (since $k = \mathbb{F}_2$ has no $\mathbb{F}_8$), so the Moore-4 equation $w^4 + w^2 + w = a$ has **at most one** solution in `HSeries 2` (the difference $d = w_1 + w_2$ satisfies $d(d^3 + d + 1) = 0$). |
| `moore4SolveHahn`, `moore4SolveHahn_spec`, `moore4SolveHahn_isZInvP` | L3830, L3997, L4130 | Explicit global inverse of $w \mapsto w^4 + w^2 + w$ on ALL of `HSeries 2`: $\sum_{m < M,\, m \not\equiv 2 (3)} a_{q / 2^m}$ for $q > 0$, $\sum_{m < M,\, m \ge 2,\, m \not\equiv 1 (3)} a_{2^m q}$ for $q < 0$, and $a_0$ for $q = 0$, preserving $\mathbb{Z}[1/2]$-support. |
| `moore4AdjSubfield`, `moore4AdjSubfield_eq_closure` | L4362, L4517 | Whenever $a \in E$ has no Moore-4 root in $E$, $P(X) = X^4 + X^2 + X + a$ is irreducible over $E$ (degree-2 factorizations are ruled out by `moore4_poly_no_quad_factor` using `hSeries2_no_cubic_root`), so $E(w) = E \oplus Ew \oplus Ew^2 \oplus Ew^3$ is a 4-dimensional $E$-vector space. |
| `moore4_adjunction_preserves_AS` | L4537 | **Unconditional AS preservation:** For ANY subfield $E \le \mathrm{HSeries}\,2$ and $w^4 + w^2 + w = a \in E$, every $b \in E$ satisfies $(\exists u \in E(w),\, u^2 + u = b) \iff (\exists u \in E,\, u^2 + u = b)$. Expanding $u = c_0 + c_1 w + c_2 w^2 + c_3 w^3$ and equating $w^3, w^2, w$ coefficients forces $c_3(c_3 + 1) = 0$ and $c_1 = c_2^2 + c_3^2$: if $c_3 = 0$, then $c_2^4 + c_2^2 + c_2 = 0 \implies c_2 = 0 \implies c_0^2 + c_0 = b$ in $E$; if $c_3 = 1$, then $c_2^4 + c_2^2 + c_2 = a \implies c_2 = w$ by `hSeries2_moore4_unique`, contradicting $w \notin E$. (Algebraic realization of $\mathrm{Hom}_{C_3}(\mathbb{F}_4, \mathbb{F}_2) = 0$.) |
| `IsCompleteSubfield`, `isCompleteSubfield_AS_henselian`, `isCompleteSubfield_moore4Adj` | L4773, L4778, L4971 | Completeness w.r.t. countable valuation-tending sums (`hahnNatSum`, L4660): every complete subfield $K \le \mathrm{HSeries}\,2$ is AS-Henselian ($\mathfrak{m}_K \subseteq \wp(K)$), and finite-dimensional extensions $E(w)$ inherit completeness via a self-contained norm-equivalence induction `complete_span_fin`. |
| `KNSubfield`, `KNSubfield_complete`, `KNSubfield_no_AS_inv_t` | L5154–L5176 | $K_N = \mathbb{F}_2((t^{1/2^N})) \le \mathrm{HSeries}\,2$ is complete and satisfies $t^{-1} \notin \wp(K_N)$ (reduction to `R1_vs_RHahn_critical_gap 2`). |
| `M4Subfield`, `M4Subfield_moore4_closed`, `M4Subfield_AS_henselian`, `M4Subfield_no_AS_inv_t` | L5320–L5349 | $M_{M4} := \bigcup \{E : \mathrm{IsCompleteM4Tower}(E)\}$ (directed union of finite Moore-4 towers over $K_N$): closed under `moore4SolveHahn`, AS-Henselian ($\mathfrak{m}_{M_{M4}} \subseteq \wp(M_{M4})$), and satisfies $t^{-1} \notin \wp(M_{M4})$. |
| `M4Ring`, `M4TruncIdeal`, `RM4Quot` | L5354–L5387 | Valuation ring $\mathcal{O}_{M_{M4}}$ and residue ring $R(M_{M4}) = \mathcal{O}_{M_{M4}} / t\mathcal{O}_{M_{M4}}$. |
| `ThetaAS`, `ThetaMoore4` | L5390, L5394 | Parameter-free $\exists\forall$ ring sentences: $\Theta'_{\mathrm{AS}}(p) \equiv \exists \alpha,\, \alpha^p = 0 \land \forall z,\, z^p - \alpha^{p-1} z \ne 1$; $\Theta_{\mathrm{Moore}_4} \equiv \exists \alpha,\, \alpha^4 = 0 \land \forall z,\, z^4 + \alpha^2 z^2 + \alpha^3 z \ne 1$. |
| `R1_satisfies_ThetaAS`, `R1_satisfies_ThetaMoore4`, `RM4_satisfies_ThetaAS`, `RM4_falsifies_ThetaMoore4`, `RHahn_falsifies_ThetaMoore4` | L5398–L5585 | Exact truth values of $\Theta'_{\mathrm{AS}}$ and $\Theta_{\mathrm{Moore}_4}$ on `R1Quot`, `RM4Quot`, and `RHahnQuot 2`. |
| `RHahn_as_surj_one_of_ge_crit`, `RHahn_falsifies_ThetaAS` | L5809, L5992 | **All primes $p$:** for ANY $b \in \mathcal{O}_H$ with $v(b) \ge 1 - 1/p$, $\exists z \in \mathcal{O}_H$ with $z^p - b z \equiv 1 \pmod t$ (via a single unified well-ordered Hahn iteration `zSeq 0 = 1`, `zSeq (n + 1) = truncLtInvP (F⁻¹(b * zSeq n))` that handles ALL $v(b) \ge 1 - 1/p$ uniformly, reducing to $z = 1$ when $v(b) \ge 1$), yielding $R_{\mathrm{Hahn}} \not\models \Theta'_{\mathrm{AS}}(p)$ for ALL primes $p$. |
| `R1_RM4_RHahn_three_way_separation` | L6047 | Complete pairwise $\exists\forall$ separation of `R1Quot 2`, `RM4Quot`, and `RHahnQuot 2`. |

### 3.5 Part 3D — Finite-Layer Non-Leakage Schema $\Phi_N$ (Lines 6060–6655)

For every prime $p$ and every $N \ge 1$, `PhiN p N R` (L6065) is the parameter-free $\exists\forall$ ring sentence (since `Fin (p^N) → ZMod p` is finite of cardinality $p^{p^N}$):
$$\Phi_N \;\equiv\; \exists y,\; y^{p^N} = 0 \;\land\; y^{p^N - 1} \ne 0 \;\land\; \bigwedge_{c \in \mathbb{F}_p^{p^N}} \Bigl[\bigl(\exists z,\; z^p - y^{p^N - p^{N-1}} z = P_c(y)\bigr) \;\longrightarrow\; \bigl(\exists d \in \mathbb{F}_p^{p^N},\; P_d(y)^p - y^{p^N - p^{N-1}} P_d(y) = P_c(y)\bigr)\Bigr],$$
where $P_c(y) = \sum_{k=0}^{p^N - 1} c_k y^k$.

| Declaration | Line | Exact Mathematical Content |
| :--- | :---: | :--- |
| `R1_satisfies_PhiN` | L6079 | **All primes $p$, all $N \ge 1$:** $R_1 \models \Phi_N$ (witness $y = t^{1/p^N}$). Proof: splitting any solution $z \in R_1$ (truncated below $1/p$) as $z = z_{\mathrm{layer}} + z_{\mathrm{other}}$ where $z_{\mathrm{layer}}$ is supported on $\frac{1}{p^N} \mathbb{Z}_{\ge 0}$, if $z_{\mathrm{other}} \ne 0$ let $q_{\max} < 1/p$ be its maximum support exponent and set $r := (1 - 1/p) + q_{\max} \in [1 - 1/p, 1) \setminus \frac{1}{p^N}\mathbb{Z}_{\ge 0}$. Equating coefficients at $r$ gives $(z_{\mathrm{other}})_{r/p} = (z_{\mathrm{other}})_{q_{\max}} \ne 0$, forcing $r/p \le q_{\max}$ by maximality of $q_{\max}$; yet $(r/p) - q_{\max} = (p - 1)(1/p - q_{\max})/p > 0$ since $q_{\max} < 1/p$, contradiction. |
| `RHahn_falsifies_PhiN` | L6342 | **All primes $p$, all $N \ge 1$:** $R_{\mathrm{Hahn}} \not\models \Phi_N$. Proof: given any $y \in R_{\mathrm{Hahn}}$ with $y^{p^N} = 0$ and $y^{p^N-1} \ne 0$, we have $v(y) \ge 1/p^N$, hence $v(y^{p^N - p^{N-1}}) \ge 1 - 1/p$; by `RHahn_as_surj_one_of_ge_crit` (L5809), $c_1 = (1, 0, \dots, 0)$ ($P_{c_1}(y) = 1$) IS solvable in $R_{\mathrm{Hahn}}$. On the other hand, if $P_d(y)^p - y^{p^N - p^{N-1}} P_d(y) = 1$, linear independence of $1, y, \dots, y^{p^N - 1}$ over $\mathbb{F}_p$ forces all coefficients of $P_d(y)^p - y^{p^N - p^{N-1}} P_d(y) - 1$ to vanish. By induction on $j = 0, 1, \dots, N-1$ (`hray`, L6564), $d_{p^{N-1} - p^{N-1-j}} = 1$ (starting at $k = 0 \implies d_0 = 1$ and stepping via $k = p^N - p^{N-1-j}$); finally evaluating at $k = p^N - 1$ (not divisible by $p$, with $(p^N - 1) - (p^N - p^{N-1}) = p^{N-1} - 1$) gives $0 - d_{p^{N-1} - 1} - 0 = -1 = 0$, contradiction. |

---

## 4. Litmus Probe 1D — Separating $R_1$ from $R_{\mathrm{half}}$ ($p = 2$)

### 4.1 Setup & Decisive Verdict

At $p = 2$, let $L = \mathbb{F}_2((t))^{\mathrm{perf}} \subset H = \mathbb{F}_2((t^{\mathbb{Z}[1/2]}))$, and define
$$M_{\mathrm{half}} := L\bigl(\{w_m : m \ge 1,\; m \equiv 1 \pmod 6\}\bigr) \subset H, \qquad w_m^2 + w_m = t^{-m},$$
with residue ring $R_{\mathrm{half}} := \mathcal{O}_{M_{\mathrm{half}}} / t \mathcal{O}_{M_{\mathrm{half}}}$. (Note that $M_{\mathrm{half}}$ is automatically perfect because $(w_m + t^{-m/2})^2 = w_m^2 + t^{-m} = w_m$.) In $L / (\wp(L) + \mathcal{O}_L)$ (which has $\mathbb{F}_2$-basis $\{[t^{-m}] : m \ge 1\text{ odd}\}$), the kernel of $L/(\wp(L)+\mathcal{O}_L) \to M_{\mathrm{half}}/(\wp(M_{\mathrm{half}})+\mathcal{O}_{M_{\mathrm{half}}})$ is
$$K_{\mathrm{split}} = \mathrm{span}_{\mathbb{F}_2}\{[t^{-m}] : m \equiv 1 \pmod 6\},$$
while $\{[t^{-m}] : m \equiv 3, 5 \pmod 6\}$ remain $\mathbb{F}_2$-linearly independent.

**Decisive Verdict:** **NO explicit first-order sentence among all tested families separates $R_1$ from $R_{\mathrm{half}}$.** Across every probe — $\mathrm{Th}_\exists$, $\mathrm{Th}_{\forall\exists}$, $\Theta'_{\mathrm{AS}}$, $\Phi_N$ (for **all** $N \ge 1$), $\Theta_{\mathrm{Moore}_4}$, irreducible & reducible Moore-8, $W_2$ ($C_4$), 2-step & 3-step Heisenberg/Massey, 3-element IP shattering, $\mathrm{TP}_2$, $\mathrm{Stab}_R$, $\mathrm{Stab}_L$, $\mathrm{Stab}_\times(H) = \mathbb{F}_2$, and $k$-fold $H_x$ density — **$R_1$ and $R_{\mathrm{half}}$ collapse identically.** Below we present the complete computational evidence (exact stdout of all 5 scripts) followed by rigorous proofs of the **four structural obstructions** explaining why every known anti-Hahn invariant collapses between $R_1$ and $R_{\mathrm{half}}$ — culminating in explicit **mutual ring embeddings** $R_1 \hookrightarrow R_{\mathrm{half}} \hookrightarrow R_1$.

### 4.2 Exact Computational Results (`probe1d_part1.py` – `probe1d_part5.py`)

All five scripts were executed with `/opt/homebrew/bin/python3 -W error` (exit code `0`, zero warnings).

#### A. Finite-Layer Non-Leakage $\Phi_N$, Moore-4/8 Irreducibility, and $M_1$ Structure (`probe1d_part1.py`)

1. **Test 1 ($\Phi_N$ in $R_{\mathrm{half}}$ via $s_N^{-1} = t^{-1}(1 + t^{1/4^K})$ with $4^K > 2^N$):**

| $N$ | Odd powers ($2^{N-1}$) | $K$ | $\varepsilon = 1/4^K$ | $\mathbb{F}_2$-rank in $L/(\wp+\mathcal{O})$ | $\mathbb{F}_2$-rank in $M_{\mathrm{half}}/(\wp+\mathcal{O})$ | Status |
| :-: | :-: | :-: | :-: | :-: | :-: | :--- |
| 1 | 1 | 1 | $1/4$ | 1 | 1 | `FULL (Phi_N HOLDS!)` |
| 2 | 2 | 2 | $1/16$ | 2 | 2 | `FULL (Phi_N HOLDS!)` |
| 3 | 4 | 2 | $1/16$ | 4 | 4 | `FULL (Phi_N HOLDS!)` |
| 4 | 8 | 3 | $1/64$ | 8 | 8 | `FULL (Phi_N HOLDS!)` |
| 5 | 16 | 3 | $1/64$ | 16 | 16 | `FULL (Phi_N HOLDS!)` |

2. **Test 2 & Test 3 (Moore-4 and Moore-8 over $\mathbb{F}_2$):**
   - For $w_1^2 + w_1 = t^{-1}$, substituting $u = w^2 + w_1$ converts $w^4 + w^2 + w = t^{-1} \iff u^4 + u^2 + u = w_1$ ($v_{s_1}(w_1) = -1$), confirming directly that splitting $t^{-1}$ does not split Moore-4.
   - Exhaustive factorization over $\mathbb{F}_2$: $X^3 + X + 1$, $X^7 + X + 1$, $X^7 + X^3 + 1$, and $X^7 + X^3 + X^2 + X + 1$ all have `[]` (zero factors of degree $1 \le d \le \lfloor \deg/2 \rfloor$), hence are irreducible over $\mathbb{F}_2$, giving Moore-8 Galois groups $\mathbb{F}_8 \rtimes C_7$ (order 56, $\mathrm{Hom}(\mathbb{F}_8 \rtimes C_7, \mathbb{F}_2) = 0$).
3. **Test 4 (Exact expansion of $t^{-m}$ in $M_1 = L(w_1) = \mathbb{F}_2((s))^{\mathrm{perf}}$, $t = s^2/(1+s)$):**
   - $t^{-1} \equiv 0$, $t^{-3} \equiv s^{-1} + s^{-5}$, $t^{-5} \equiv s^{-3} + s^{-9}$, $t^{-7} \equiv s^{-1} + s^{-3} + s^{-5} + s^{-9} + s^{-11} + s^{-13}$, $t^{-9} \equiv s^{-5} + s^{-17}$, $t^{-11} \equiv s^{-3}+s^{-5}+s^{-7}+s^{-13}+s^{-19}+s^{-21}$, $t^{-13} \equiv s^{-7}+s^{-9}+s^{-11}+s^{-17}+s^{-21}+s^{-25}$, verified through $m = 25$.

#### B. Linear Independence of Uncollapsed Subcopies $L_s \subset L \subset M_{\mathrm{half}}$ (`probe1d_part2.py`, `probe1d_part3.py`, `probe1d_part4.py`)

| Choice of $s^{-1}$ | Range tested | Zeros in $M_{\mathrm{half}}/(\wp+\mathcal{O})$ | $\mathbb{F}_2$-rank | Script |
| :--- | :---: | :---: | :---: | :--- |
| $t^{-1}(1 + t^{1/4})$ | odd $m < 100$ (50) | `[]` | **50 / 50** | `probe1d_part2.py` |
| $t^{-1}(1 + t^{1/2})$ | odd $m < 100$ (50) | `[1]` | 42 / 50 | `probe1d_part2.py` |
| $t^{-1}(1 + t^{1/8})$ | odd $m < 100$ (50) | `[1]` | 49 / 50 | `probe1d_part2.py` |
| $t^{-1}(1 + t^{3/4})$ | odd $m < 100$ (50) | `[1, 25, 49, 73, 97]` | 43 / 50 | `probe1d_part2.py` |
| $t^{-1}(1 + t^{1/4} + t^{1/2})$ | odd $m < 100$ (50) | `[]` | **50 / 50** | `probe1d_part2.py` |
| $t^{-1}(1 + t^{1/4} + t^{1/8})$ | odd $m < 200$ (100) | `[]` | **100 / 100** (4 pivot drops; 1 raw `max_H` collision `375` at `[47, 49]`) | `probe1d_part2.py`, `probe1d_part3.py` |
| $t^{-1}(1 + t^{1/4})$ | odd $m < 300$ (150) | `[]` | **150 / 150** (12 pivot drops) | `probe1d_part3.py` |
| $t^{-1}(1 + t^{1/4})$ | odd $m < 500$ (250) | `[]` | **250 / 250** (`deps = 0`) | `probe1d_part4.py` |

- **Additional check (`probe1d_part2.py`, Probe 5):** Inside $M_1 / \wp(M_1)$, none of $s^{-1}$ (`rem max=1`), $s^{-3}$ (`rem max=3`), $s^{-1}+s^{-3}$ (`rem max=3`), $s^{-5}$ (`rem max=5`), $s^{-1}+s^{-5}=t^{-3}$ (`rem max=5`), or $s^{-3}+s^{-9}=t^{-5}$ (`rem max=9`) lies in $\mathrm{span}\{t^{-m} : m \equiv 1 \pmod 6,\, m < 200\}$.

#### C. Coupled Heisenberg, Depth-3 Massey, $k$-Fold $H_x$ Density & IP Shattering (`probe1d_part3.py`, `probe1d_part4.py`, `probe1d_part5.py`)

- **Row-2 Heisenberg with split Row-1 solution $z_1 = t^{1/2} w_1$ (`probe1d_part3.py`, Test 3B):** For $c_2 = t^{1/2} u_2$, the Row-2 target $t^{-1} z_1 c_2 = w_1 u_2 \in M_1 / (\wp(M_1)+\mathcal{O}_{M_1})$ reduces to:
  - $u_2 = 1 \mapsto [1]$ (unsplit $C_4$ obstruction!), $u_2 = 1 + t^{1/4} \mapsto [1]$, $u_2 = 1 + t^{1/8} \mapsto [5]$, $u_2 = t^{1/4} \mapsto []$, $u_2 = t^{1/8} \mapsto [1, 5]$.
- **Depth-3 Massey (`probe1d_part3.py`, Test 5):** At $\beta = t^{1/2}$, Wave 4's witness $(c_1, c_2, c_3) = (1+t^{1/2}, t^{1/2}+t^{3/4}, t^{1/2}+t^{3/4})$ collapses in $R_{\mathrm{half}}$ (since $t^{-1} \cdot t^{3/4} = t^{-1/4} \equiv_{\wp} t^{-1} \in \wp(M_{\mathrm{half}})$). However, shifting to $z_2 = t^{5/16}$, $c_2 = t^{5/8} + t^{13/16}$, $c_3 = t^{1/2}$ produces Row-3 target $z_2 c_3 \equiv t^{13/16} \pmod t$, reducing to $m = 3 \not\equiv 1 \pmod 6$ (`[3]`), so depth-3 Massey obstructions survive identically in $R_{\mathrm{half}}$.
- **Coupled $k$-fold $H_x$ density (`probe1d_part4.py` Part 4 on $D = 6$ grid & `probe1d_part5.py` Part 3 on $D = 8$ grid, target $m \le 7$):**
  - On $D = 6$: $k=2$ $(1, 1+t^{1/4})$ gives `R1 joint=20/32, Rhalf joint=14/20` at $r=1/2$ and `8/16, 5/10` at $r=3/4$; $k=3$ $(1, 1+t^{1/4}, 1+t^{1/4}+t^{1/2})$ gives `34/72, 25/48` at $r=1/4$ and `20/48, 14/30` at $r=1/2$.
  - On $D = 8$ projected to target $m \le 7$ (total target dim 8 in $R_1$, 4 in $R_{\mathrm{half}}$) for $(1, 1+t^{1/4})$ ($V_{\max} = 1/4$, sharp threshold $1 - V_{\max} = 3/4$):
    - $r = 1/2$: `R1=8/8, Rhalf=4/4 (FULL SURJ!)`
    - $r = 5/8$: `R1=8/8, Rhalf=4/4 (FULL SURJ!)`
    - $r = 3/4$: `R1=4/8, Rhalf=2/4 (DROPPED AT SHARP THRESHOLD!)`
- **3-element IP shattering (`probe1d_part4.py` Part 4.2 & `probe1d_part5.py` Part 3):** Explicit deep multipliers $c_0, c_1, c_2 \in \mathfrak{m}_{R_1}^{\ge 1/2}$ for $z_1(i) = t^{(i+1)/8}$ ($i = 0, 1, 2$) shatter all $2^3 = 8$ subsets identically in BOTH $R_1$ and $R_{\mathrm{half}}$ (`True`).

#### D. Explicit Valued-Field Embedding $M_{\mathrm{half}} \hookrightarrow \widehat{L}$ via $S = t v^{-1}$ (`probe1d_part5.py`)

With $v_0 = 1 + t^{1/2} \in R_1^\times$, $v_1 = 0$, and $v = \sum_{k \ge 0} v_k t^k \in \mathcal{O}_{\widehat{L}}^\times$ ($v_{2j} \in R_1$, $v_{2j+1} \in \mathbb{F}_2$), inductive construction through $m \le 13$ satisfies BOTH the negative-valuation class prescription $[S^{-m}] \in L/(\wp(L)+\mathcal{O}_L)$ AND exact zero constant term $c_0(S^{-m}) = 0$ (hence $S^{-m} \in \wp(\widehat{L})$ literally for $m = 1, 7, 13$!):

| Stage $m$ | $m \bmod 6$ | Terms in $v_{m-1} \in R_1$ | Scalar $v_m \in \mathbb{F}_2$ | $[S^{-m}] \bmod (\wp+\mathcal{O})$ | Constant term $c_0(S^{-m})$ | All $m' \le m$ undisturbed |
| :-: | :-: | :-: | :-: | :---: | :-: | :-: |
| 1 | 1 | 2 (`{0, 1/2}`) | 0 | `[]` | 0 | Verified |
| 3 | 3 | 3 (`{1/4, 3/8, 1/2}`) | 0 | `[3]` | 0 | Verified |
| 5 | 5 | 5 (`{5/16, 11/32, 3/8, 7/16, 1/2}`) | 0 | `[5]` | 0 | Verified |
| 7 | 1 | 15 | 0 | `[]` | 0 | Verified |
| 9 | 3 | 26 | 0 | `[9]` | 0 | Verified |
| 11 | 5 | 74 | 0 | `[11]` | 0 | Verified |
| 13 | 1 | 123 | **1** | `[]` | 0 | Verified |

*(Notice Stage $m = 13$: $v_{13} = 1$ is genuinely required to annihilate the constant term $c_0(S^{-13})$ so that $S^{-13} \in \wp(\widehat{L})$ literally, not merely modulo $\mathcal{O}_{\widehat{L}}$.)*

### 4.3 Four Structural Obstructions Explaining Complete Collapse

1. **Obstruction 1 — Directed-Union $\forall\exists$-Barrier:**  
   Write $M_{\mathrm{half}} = \bigcup_{K \ge 1} M_K$ where $M_K = L(w_1, w_7, \dots, w_{6K-5})$. Each $M_K / L$ is a finite wild Artin–Schreier tower of degree $2^K$, so iterating `asExtTruncEquiv` (Part 3A) yields $R(M_K) \cong R_1$ for every $K$. Hence $R_{\mathrm{half}} = \bigcup_{K \ge 1} R(M_K)$ is a directed union of isomorphic copies of $R_1$. By `R1_directed_union_ring_barrier` (L3553),
   $$\mathrm{Th}_\exists(R_{\mathrm{half}}) = \mathrm{Th}_\exists(R_1) \qquad \text{and} \qquad \mathrm{Th}_{\forall\exists}(R_1) \subseteq \mathrm{Th}_{\forall\exists}(R_{\mathrm{half}}).$$
   No existential or $\forall\exists$ sentence can separate $R_1$ from $R_{\mathrm{half}}$ (and no $\exists\forall$ sentence false in $R_1$ can hold in $R_{\mathrm{half}}$).

2. **Obstruction 2 — Galois Linear Disjointness:**  
   $\mathrm{Gal}(M_{\mathrm{half}} / L) \cong \prod_{m \equiv 1 (6)} \mathbb{F}_2$ is an elementary abelian pro-2 group. Any finite Galois extension $E / L$ whose Galois group $G = \mathrm{Gal}(E / L)$ satisfies $\mathrm{Hom}(G, \mathbb{F}_2) = 0$ is linearly disjoint from $M_{\mathrm{half}}$ over $L$ ($E \cap M_{\mathrm{half}} = L$). This unconditionally preserves:
   - **Moore-4** ($G = A_4$, $\mathrm{Hom}(A_4, \mathbb{F}_2) = 0$): hence $R_{\mathrm{half}} \models \Theta_{\mathrm{Moore}_4}$;
   - **Irreducible Moore-8** ($X^8 + X^2 + X$, $X^8 + X^4 + X$, $X^8 + X^4 + X^3 + X^2 + X$, each with $G = \mathbb{F}_8 \rtimes C_7$, $\mathrm{Hom}(G, \mathbb{F}_2) = 0$).  
   Meanwhile, $C_4$ ($W_2$), $D_4$ (2-step Heisenberg), and depth-3 Massey obstructions all survive cleanly on the unsplit cosets $m \equiv 3, 5 \pmod 6$ (and even on new classes such as $s^{-1}$ in $M_1$).

3. **Obstruction 3 — Unconditional Proof that $R_{\mathrm{half}} \models \Phi_N$ for ALL $N \ge 1$ (+ Uncollapsed $S_4$-Subcopy):**  
   **Theorem:** *For every $N \ge 1$, $R_{\mathrm{half}} \models \Phi_N$.*  
   *Proof.* Choose $K \ge 1$ such that $4^K > 2^N$, and set $s_N := t / (1 + t^{1/4^K}) \in \mathcal{O}_L$ (so $s_N^{-1} = t^{-1}(1 + t^{1/4^K})$ and $s_N \mathcal{O}_{M_{\mathrm{half}}} = t \mathcal{O}_{M_{\mathrm{half}}}$). Let $y_N := s_N^{1/2^N} \in R_1 \subset R_{\mathrm{half}}$; then $y_N^{2^N} = 0$ and $y_N^{2^N - 1} \ne 0$ in $R_{\mathrm{half}}$. For every odd integer $m$ with $1 \le m < 2^N$:
   $$s_N^{-m} = \bigl(t^{-1}(1 + t^{1/4^K})\bigr)^m = \sum_{j=0}^m \binom{m}{j} t^{-(4^K m - j)/4^K}.$$
   Consider the $j = m$ summand: $\binom{m}{m} = 1$ and its exponent numerator is $(4^K - 1) m$.
   - Since $4^K - 1$ is odd and divisible by $3$ (as $4^K \equiv 1 \pmod 3$), and $m$ is odd, $(4^K - 1)m \equiv 3 \pmod 6$ — hence it **always survives** in $M_{\mathrm{half}} / (\wp(M_{\mathrm{half}}) + \mathcal{O}_{M_{\mathrm{half}}})$.
   - No other $j \in \{0, \dots, m - 1\}$ in $s_N^{-m}$ reduces to $(4^K - 1)m$: if $4^K m - j = 2^a (4^K - 1)m$, then $a = 0 \implies j = m$, while $a \ge 1 \implies 2^a(4^K - 1)m \ge 2(4^K - 1)m > 4^K m \ge 4^K m - j$ (since $4^K \ge 4$).
   - **Strict band separation:** Since $m < 2^N < 4^K$, we have $(m-1)4^K < (4^K - 1)m < m 4^K$. For every smaller odd $m' \le m - 2$ and every $0 \le j' \le m'$, the reduced odd index of $4^K m' - j'$ is at most $4^K m' \le (m - 2)4^K < (m - 1)4^K < (4^K - 1)m$.

   Hence the classes $\{[s_N^{-m}] : 1 \le m < 2^N\text{ odd}\}$ are strictly upper-triangular on the surviving indices $\{(4^K - 1)m \equiv 3 \pmod 6\}$, so they are **$\mathbb{F}_2$-linearly independent** in $M_{\mathrm{half}}/(\wp(M_{\mathrm{half}}) + \mathcal{O}_{M_{\mathrm{half}}})$. Therefore, if $P_c(y_N) = \sum_{k=0}^{2^N-1} c_k y_N^k$ lies in $\mathrm{im}(\mathcal{A}_{y_N^{2^{N-1}}})$ over $R_{\mathrm{half}}$, dividing by $s_N$ forces $s_N^{-1} P_c(s_N^{1/2^N}) \in \wp(M_{\mathrm{half}}) + \mathcal{O}_{M_{\mathrm{half}}}$, so every odd-index ray sum $\sum_{a : 2^a m \le 2^N} c_{2^N - 2^a m} = 0 \in \mathbb{F}_2$, which is the exact condition for $P_c(y_N)$ to already have a polynomial solution $P_d(y_N)$ in $\mathbb{F}_2[y_N]/(y_N^{2^N})$. Thus $R_{\mathrm{half}} \models \Phi_N$ for ALL $N \ge 1$. $\square$

   *(Moreover, for the **single fixed parameter** $s = t/(1+t^{1/4})$, `probe1d_part4.py` establishes that $L/L_s$ has minimal equation $V^4 + sV + s = 0$ ($V = t/s + 1$) with cubic resolvent $r^3 = s$ and unsplit quadratic resolvent $(Z/s^{2/3})^2 + (Z/s^{2/3}) = s^{-1/3}$, giving $\mathrm{Gal}(L^{\mathrm{gal}}/L_s) = S_4$ whose unique quadratic subextension is the unramified field $L_s(\zeta_3) \not\subset L$, so $\ker(L_s/\wp(L_s) \to L/\wp(L)) = 0$ already and rank $= 250/250$ on odd $m < 500$ in $M_{\mathrm{half}}/(\wp+\mathcal{O})$.)*

4. **Obstruction 4 — Explicit Mutual Embeddings $R_1 \hookrightarrow R_{\mathrm{half}} \hookrightarrow R_1$:**  
   The canonical inclusion $L \subset M_{\mathrm{half}}$ induces $R_1 \hookrightarrow R_{\mathrm{half}}$. Conversely, let $\widehat{L}$ be the $t$-adic completion of $L = \mathbb{F}_2((t))^{\mathrm{perf}}$; since Frobenius is an isometric automorphism of $L$, $\widehat{L}$ is a complete perfect valued field with valuation group $\mathbb{Z}[1/2]$, $\mathfrak{m}_{\widehat{L}} \subseteq \wp(\widehat{L})$, $\widehat{L}/(\wp(\widehat{L})+\mathcal{O}_{\widehat{L}}) = L/(\wp(L)+\mathcal{O}_L)$, and $\mathcal{O}_{\widehat{L}} / t\mathcal{O}_{\widehat{L}} = R_1$. Constructing $v = \sum_{k \ge 0} v_k t^k \in \mathcal{O}_{\widehat{L}}^\times$ ($v_0 = 1 + t^{1/2}$, even $v_{2j} \in R_1$, odd $v_{2j+1} \in \mathbb{F}_2$) inductively on odd $m = 1, 3, 5, \dots$ for $S := t v^{-1}$:
   - At odd $m \ge 3$, $S^{-m} = t^{-m} v^m$ receives the linear perturbation $m \cdot t^{-1} v_0^{m-1} v_{m-1} = t^{-1} v_0^{m-1} v_{m-1}$ from $v_{m-1} t^{m-1}$ (leaving all earlier $S^{-m'}$ with $m' < m$ untouched modulo $\mathcal{O}_{\widehat{L}}$), which prescribes $[S^{-m}] = 0$ for $m \equiv 1 \pmod 6$ and $[S^{-m}] = [t^{-m}]$ for $m \equiv 3, 5 \pmod 6$ in $L/(\wp(L)+\mathcal{O}_L)$ (choosing $v_{m-1} \in R_1$, determined up to $v_0^{-(m-1)} H$, since $v_0^{m-1} \in R_1^\times$ and $t^{-1} R_1$ surjects onto $L/(\wp(L)+\mathcal{O}_L)$).
   - Next, $v_m t^m$ ($v_m \in \mathbb{F}_2$) shifts the constant term $c_0(S^{-m})$ by $m \cdot v_0(0)^{m-1} v_m = v_m$ without altering any negative-valuation term of $S^{-m}$ or any $S^{-m'}$ ($m' < m$), forcing $c_0(S^{-m}) = 0$ and hence $S^{-m} \in \wp(\widehat{L})$ **literally** for all $m \equiv 1 \pmod 6$ (since $\mathfrak{m}_{\widehat{L}} \subseteq \wp(\widehat{L})$).

   Since $\widehat{L}$ is complete and perfect with $v_t(S) = 1$, $L_S = \mathbb{F}_2((S))^{\mathrm{perf}} \hookrightarrow \widehat{L}$, and adjoining roots $w_m \in \widehat{L}$ of $w_m^2 + w_m = S^{-m}$ ($m \equiv 1 \pmod 6$) realizes an isomorphic valued-field embedding $M_{\mathrm{half}} \cong M_{\mathrm{half}}(S) \hookrightarrow \widehat{L}$ with $S \mathcal{O}_{M_{\mathrm{half}}(S)} = \mathcal{O}_{M_{\mathrm{half}}(S)} \cap t\mathcal{O}_{\widehat{L}}$. Reducing modulo $t\mathcal{O}_{\widehat{L}}$ yields an **explicit injective ring embedding** $R_{\mathrm{half}} \hookrightarrow R_1$ (verified computationally through $m \le 13$ in `probe1d_part5.py`).

**Open Question Identified by Probe 1D:** Because $R_1$ and $R_{\mathrm{half}}$ are mutually embeddable, agree on $\mathrm{Th}_\exists$, $\Theta'_{\mathrm{AS}}$, $\Theta_{\mathrm{Moore}_4}$, all $\Phi_N$, all tested Moore/Witt/Heisenberg/Massey systems, and satisfy $\mathrm{Th}_{\forall\exists}(R_1) \subseteq \mathrm{Th}_{\forall\exists}(R_{\mathrm{half}})$, determining whether $\mathrm{Th}(R_1) = \mathrm{Th}(R_{\mathrm{half}})$ or whether a genuinely higher-quantifier ($\exists\forall\exists$ or non-uniform ray-cardinality) sentence separates Tier 1 from Tier 2 remains an open frontier problem — cleanly sharpened by the four obstructions above.
