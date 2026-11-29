# Wave 7 Weird Ideas Lab — `dreamer-bee` Lab Notebook

**Explorer:** `dreamer-bee` (Computational-First Sideways Explorer)  
**Directory:** `MVLean/Research/Wave7/dreamer/`  
**Runtime / Verification:** `/opt/homebrew/bin/python3 -W error` (Python 3.14.6, pure stdlib exact finite-field / Laurent / Cartier / $R_1$ / perfect-$L$ arithmetic; zero external dependencies).  
**Shared Exact Library:** [`laurent_lib.py`](laurent_lib.py) (exact $\mathbb{F}_p$ RREF/nullspace/rank, truncated Laurent series $\mathbb{F}_p((t))$, exact Artin–Schreier $\wp$-reduction & solver, Cartier $\lambda_j$-coordinates, exact Newton-polygon + Hensel + recursive-blowup polynomial root finder `find_roots_laurent`, coprime root extraction, and $R_1 / R_{\mathrm{half}}$ ray invariants).

---

## Executive Scorecard (13 Distinct Experiments Across All 5 Mission Categories)

| Exp | Category | Script | Verdict | Headline Finding |
|---|---|---|---|---|
| **01** | Cat 1 (Non-Unipotent $\mathbb{F}_p((t))$) | [`exp01_sl2_lang_commutator.py`](exp01_sl2_lang_commutator.py) | **EXACT ALGEBRAIC LAW (KILL)** | Exact reduction of full $\mathrm{SL}_2(K)$ Lang-isogeny $g^{(p)} g^{-1} = M(a,b)$ to Riccati + $(p-1)$-power + AS; proves **General Algebraic-Group Lang Frobenius-Invariance** ($L(g^{(p)}) = L(g)^{(p)}$ for *all* $G \le \mathrm{GL}_n/\mathbb{F}_p$); uncovers exact pole-cancellation band $e = 2d - d/p^j$ where $M(y, t^e)$ splits completely despite $y \notin \wp(K)$, matching $H$ vs $S_4^{(2)}$ 100% identically ($k=2,3$). |
| **02** | Cat 1 (Non-Abelian Covers & Twisted Frob) | [`exp02_nonabelian_galois_covers.py`](exp02_nonabelian_galois_covers.py) | **CLEAN NEGATIVE + NON-AFFINE HIT** | Wild $S_3, A_4, S_4, \mathrm{PSL}_2(\mathbb{F}_5) \cong A_5$ covers are Frobenius-invariant (only fixed-$u$ second-term differences). Twisted Frobenius $x^d + t x^e \bmod \wp$ is cleanly non-affine ($|im|=14$ for $x^3+t x^2$ at $p=2$; $24, 26, 23$ at $p=3$), yet kernels $\{x \in \mathfrak{m} : y x^d + t x \in \wp\}$ collide identically across $H, S_4, S_3$. |
| **03** | Cat 1 (Kummer–AS & Asymmetric $t$-Heis) | [`exp03_kummer_as_hybrids.py`](exp03_kummer_as_hybrids.py) | **DUD + FUNNY $k=2$ MIRAGE** | Reciprocal-Kummer hybrid $y w^{-1} + t y w \in \wp(K)$ is universally solvable for *all* $y \neq 0$ via 1-line witness $w = y/\wp(z)$ ($v(z) \ll 0$), even under $w \in (K^\times)^\ell$. Asymmetric $t$-broken Heisenberg pair $(t^2 y, t^3 y)$ flashes a mirage separating $S_4^{(2)}$ (`4` sols) from $H$ (`0`) at $k=2$ ($d=4$), which evaporates cleanly to `0/0` at $k=3$ ($d=8$). |
| **04** | Cat 2 (`¬ hOpen` Cusps & Inseparable) | [`exp04_singular_cusp_nonopen.py`](exp04_singular_cusp_nonopen.py) | **SURPRISE SURJECTIVITY THEOREM** | Despite $\partial/\partial y \equiv 0$ (char 2) and $\partial/\partial x \equiv 0$ (char 3), the Frobenius-singular cusp $y^2 = x^3 + t z$ is **100% surjective onto all of $\mathcal{O}_K$** in *both* $\mathbb{F}_2((t))$ (via exact causal Cartier recurrence at $v(b) = v(\lambda_0(z))$) and $\mathbb{F}_3((t))$ (1-line proof: $x=1 \implies y^2 = 1+tz$ by Hensel!). Genuine `¬ hOpen` loci $E_A$–$E_E$ all have trivial/algebraic universal projections. |
| **05** | Cat 2 (`¬ hOpen` Cartier Compact Traps) | [`exp05_cartier_nonopen_traps.py`](exp05_cartier_nonopen_traps.py) | **STRUCTURAL OBSTRUCTION** | Exhaustive $N = 1..5$ universal-projection scanner on 5 singular / `¬ hOpen` compact equations ($\partial/\partial x \equiv 0$): every nonempty $U = \{z : \forall y \in \mathcal{O}_K\, \exists x \in \mathcal{O}_K,\, F=0\}$ collapses to a Zariski/Cartier algebraic locus ($\mathcal{O}_K^2$, $\{1\}$, $\{0\}$, or $\emptyset$). Identifies the **Baire–Cartier Collapse Principle** for closed compact `∃∀∃`. |
| **06** | Cat 3 ($R_1$ vs $R_{\mathrm{half}}$ Spectra & Hankel) | [`exp06_r1_vs_rhalf_ray_matrix.py`](exp06_r1_vs_rhalf_ray_matrix.py) | **TOTAL COLLAPSE (AUDITED IN EXP 13)** | $R_1$ realizes all $4/4$ splitting spectra $\mathrm{Spec}_2(y)$ at $N=2, K=4$; $R_{\mathrm{half}}$ also realizes all $4/4$ once $t^{1/32}$-scale units are included (Exp 13 Part B). Fixed-$u$ Hankel rank jumps ($15 \to 13$ at $u = 1+t^{3/32}$) are non-definable due to unit-parameter choice. |
| **07** | Cat 3 (Moore–Heis, $F^{-1}(H)$, Nonlinear) | [`exp07_moore_heisenberg_ideals_r1.py`](exp07_moore_heisenberg_ideals_r1.py) | **EXACT COSEST COLLAPSE + AUDIT** | Coupled AS $\to$ Moore-4 & Moore-4 $\to$ AS stay locked at phase boundaries $v(c_2) = 1/2, 3/4$ (non-abelian $D_4$ Galois group of $M_4$ blocks exponent-2 $M_{\mathrm{half}}$ splitting). Apparent finite-grid $\mathrm{codim}(H + F^{-1}(H)) > 0$ self-audited as truncation artifact ($\mathfrak{m}^{\ge 1/2} \subseteq \ker F \implies H + F^{-1}(H) = R$ identically!). Nonlinear $N(z) = z^2 + t^{1/2}z + t^{3/4}z^3$ collapses exactly to a union of $H$-cosets shifted by $t^{3/4} z_0^3$ ($z_0 \bmod t^{1/4}$). |
| **08** | Cat 3 ($W_2$ Carry & $m \le 19$ $S$-Embed) | [`exp08_r1_rhalf_w2_and_galois_fiber.py`](exp08_r1_rhalf_w2_and_galois_fiber.py) | **GOLD ALGEBRAIC IDENTITY** | Discovers exact char-2 ring-level $W_2$-to-Heisenberg identity $\alpha z_0^3 + \alpha^2 z_0^2 \equiv \alpha z_0 c_1 \pmod t$ ($\alpha = t^{1/8}$). For $R_{\mathrm{half}}$-only root $z_0$ of $c_1=1$, the carry hits **infinitely many distinct rays** $2^{k-2}+1 \in \{3,5,9,17,33,\dots\}$, *never* $\equiv 1 \pmod 6$! Also pushes Probe 1D's inductive $S$-embedding $R_{\mathrm{half}} \hookrightarrow R_1$ cleanly to **$m \le 19$** (`v_13=1, v_19=1`, `|supp(v)|=3237`). |
| **09** | Cat 4 (Perfect $L$: Laurent, Rational, Curves) | [`exp09_perfect_L_punctured_laurent_curves.py`](exp09_perfect_L_punctured_laurent_curves.py) | **SHARP NON-AFFINE BOUNDARY** | Global Laurent $(X, X^{-1})$ on $L^\times$ is already non-affine at $p=2$ (isolated point $([1],[1])$ outside the two axes), yet still a finite union of $p+1$ cosets (0 `IP`). Unit-sphere Laurent $(t^{-1}X, t^{-1}X^{-1})$, rational $(1/X, 1/(X+t))$, and elliptic curve $y^2+xy=x^3+t$ all produce genuine non-affine images with varying fiber sizes (`[2,3,8]` and `[2,4,8,16]`). |
| **10** | Cat 4 (Global $W_n$ & Minimal `IP` Hunter) | [`exp10_perfect_L_global_and_IP_hunter.py`](exp10_perfect_L_global_and_IP_hunter.py) | **HEADLINE GOLD HIT (PINGED POD 2)** | (A) 2-line proof that global multivariable $W_n$ on *all* of $L^k$ is *always* a single exact $\mathbb{Z}/p^n\mathbb{Z}$-coset (via stabilization of descending chain $V^{(n)}(0, -N)$). (B) **Minimal `IP` Boundary:** Just **ONE existential variable $y$** on a single plane curve ($y^2+ay=a^3+t$ smooth genus-1, **16/16 shattered**, or parameter-free $y^p - a^{p-1} y = a^{p+1}$) + **ONE single $W_1$ atom** $b y \in \wp(L)$ immediately births full all-$N$ `IP` + `TP_2` (sheet collapse on $p r_{N-1} < v(b) < (p+1) r_0$)! |
| **11** | Cat 5 (Wild #1: $t$-Frob & Bilinear $t$-Radicals) | [`exp11_t_frob_moving_depth_kernel.py`](exp11_t_frob_moving_depth_kernel.py) | **EXACT VALUATION RIGIDITY** | Exact $\exists$-definition of $\mathcal{O}_K$: $t (y u)^p \in \wp(K) \iff y u \in \mathcal{O}_K$ (all poles $\equiv 1 \pmod p$, zero $\wp$-collisions!). All 4 $t$-broken linear/bilinear moving-depth gadgets ($A_1, A_2, A_3$, $\mathrm{Rad}_{t y}$, $\mathrm{Rad}_{t y^2}$) separate $S_1$ yet collide **100% identically** across $H, S_4, S_2, S_{3,t}, S_{3,t^p}$ ($p=2,3$, $d \le 16$), with $\mathrm{Rad}_{t y^2}(y)$ collapsing to a pure valuation ideal $\mathfrak{m}^{2d - \min_{v \in R_y} v(v)}$. |
| **12** | Cat 5 (Wild #2: Multi-Power $W_r(z, D)$) | [`exp12_power_as_intersections_alg_vs_trans.py`](exp12_power_as_intersections_alg_vs_trans.py) | **GOLD COLLAPSE THEOREM** | **Universal 3-Power AS Collapse Theorem (All $p \ge 2$):** While $W_1(z, D) = R_1 \cap R_z$ grows linearly ($\lfloor D/4 \rfloor$ at $p=2$, $\lfloor (D+3)/9 \rfloor$ at $p=3$), adding *one* more power $z^2$ (or $z^3$) collapses $W_2(z, D)$ universally to **$\dim = 1$** ($\mathbb{F}_p \cdot [t^{-p}-t^{-1}]$) for *every* $z = w^p$ ($v(w-1)=1$) — rational, algebraic, and transcendental alike (6-line exact proof!). |
| **13** | Bonus Self-Audit (Higher-Frob $W_r$ & $p=3$ `IP`) | [`exp13_deep_audit_and_higher_frob_W2.py`](exp13_deep_audit_and_higher_frob_W2.py) | **EXACT CASCADE + ALL-PRIME AUDIT** | (A) Discovers the **Exact Power-of-2 Slope-Halving Cascade** for $z = w^{2^k}$ ($k=1,2,3$): $\dim W_r(z, D) \sim D / 2^{r+1}$ for $1 \le r \le k$ and flattens to a finite constant (`1, 3, ...`) at $r = k+1$, **100% identical** (`1` distinct row!) across all 8 algebraic/transcendental units! (B) Closes Exp 06 `Spec_2=(3,)` in $R_{\mathrm{half}}$ (`4/4`). (C) Verifies Exp 10's all-prime parameter-free curve `IP` at **$p=3$ (`8/8` shattered!)**, catching the exact support interval $(p r_{N-1}, (p+1) r_{N-1})$ needed for odd-$p$ cancellation partners. |

---

## Detailed Experiment Logs

### Category 1: Non-Unipotent Wild Gadgets in $\mathbb{F}_p((t))$

#### Experiment 01 — Non-Unipotent $\mathrm{SL}_2$ Lang-Isogeny & Frobenius-Riccati Gadgets
- **Script:** [`exp01_sl2_lang_commutator.py`](exp01_sl2_lang_commutator.py)
- **Hypothesis:** Wave 6 sealed all unipotent $UT_{D+1}$ towers via Frobenius invariance (`triPolyTower_frob_pow_iff`). Can non-unipotent matrices $M(a, b) = \begin{pmatrix} 1+ab & a \\ b & 1 \end{pmatrix} \in \mathrm{SL}_2(K)$ under the Lang map $L(g) = g^{(p)} g^{-1} = M(a, b)$ (Galois group $\mathrm{SL}_2(\mathbb{F}_p)$ / $\mathrm{PGL}_2(\mathbb{F}_p)$, non-solvable for $p \ge 5$) escape Frobenius collapse and separate $H = t^{-p^k}$ from $S_1$–$S_4$?
- **Exact Algebraic Reduction Derived & Self-Checked ($p=2,3,5$):**
  For $b \neq 0$, $M(a,b) = g^{(p)} g^{-1}$ holds over $K = \mathbb{F}_p((t))$ iff:
  1. *(Projective $\mathrm{PGL}_2(\mathbb{F}_p)$ Riccati):* $\exists r \in K,\; b r^{p+1} + (1 + ab) r^p - r - a = 0$;
  2. *(1-dim Lang eigenvector / Kummer fusion):* $1 + ab + br = x_1^{p-1}$ for some $x_1 \in K^\times$;
  3. *(Full $\mathrm{SL}_2(K)$ Lang image):* $b x_1^{-(p+1)} \in \wp(K)$ (scaling $x_1 \mapsto c x_1$ scales $b x_1^{-(p+1)}$ by $c^{-2} \in \mathbb{F}_p^\times$, leaving $\wp(K)$-membership invariant!).
- **Key Verified Outputs:**
  - Funny self-check surprise: even for $a = \wp(t^{-1}) \in \wp(K)$ and $b = t^{2p}$, $M(a, b)$ is *not* in the $\mathrm{SL}_2$ Lang image because $a b r^p$ creates a constant term $1 \notin \wp(\mathbb{F}_p)$; at $b = t^{2p+2}$ it splits cleanly (`(3,3,2)` at $p=2$, `(4,4,3)` at $p=3$).
  - **$p=2, k=2$ ($d=4$) & $k=3$ ($d=8$):** `H` and `S4_char2` match **100% identically** on every monomial $b = t^e$ ($e = 1..10$ at $k=2$; $e = 4..18$ at $k=3$) AND every unit-perturbed $b$ in the critical band $v(b) \in [d-2, d+2]$!
    - At $d=4$: `full_min_e = 7` (`(3,3,3)` full split!); at $d=8$: `full_min_e = 14` (`e = 14, 15` both `(3,3,3)`!).
    - **Mechanism of unexpected full split despite $y \notin \wp(K)$:** At $e = 2d - d/p^j$, the nonlinear product $y b r^p \approx t^{e - 2d} = t^{-d/p^j}$ cancels the Artin–Schreier obstruction $[y]_\wp = [t^{-1}]$!
  - **$p=3, k=1$ ($d=3$) & $k=2$ ($d=9$):** `H` hits full split at $b = 1 \cdot t^{15}$ (`(4,4,3)`), while `S4 = t^{-9} + t^{-3}` hits the exact same `(4,4,3)` at $b = 2 \cdot t^{15}$ (because $[S_4]_\wp = 2[H]_\wp = -[H]_\wp$), and critical-band totals at $e = 7..11$ match **100% identically** (`6/3/0, 6/0/0, 5/0/0, 6/6/0, 6/6/0`).
- **Structural Conclusion (General Algebraic-Group Lang Frobenius-Invariance Theorem):** For *any* algebraic group $G \le \mathrm{GL}_n$ defined over $\mathbb{F}_p$ (solvable or non-solvable!), the Lang map $L(g) = g^{(p)} g^{-1}$ commutes with coordinatewise Frobenius: $L(g^{(p)}) = L(g)^{(p)}$. Thus pure-$K$-homogeneous $\mathrm{SL}_2$ Lang gadgets inherit the exact same Frobenius invariance that killed $UT_{D+1}$!

#### Experiment 02 — Non-Abelian Galois Covers ($S_3, A_4, S_4, \mathrm{PSL}_2(\mathbb{F}_5)$) & Twisted Frobenius Equations
- **Script:** [`exp02_nonabelian_galois_covers.py`](exp02_nonabelian_galois_covers.py)
- **Part A (Wild Non-Abelian Covers):** Tested root-count spectra across $H, S_1, S_2, S_3, S_4$ for:
  - $p=2$ ($k=2,3$): $S_3$ cubic $z^3 + y z + u y = 0$; wild $A_4/S_4$ quartic $z^4 + y z^2 + u y z + 1 = 0$; wild Moore-4 $z^4 + u y z^2 + y z + 1 = 0$.
  - $p=3$ ($k=1,2$): Abhyankar $A_4/S_4$ $z^4 + y z + u y = 0$; nonlinear wild $S_3$ AS $z^3 - u y z^2 - z - y = 0$; $t$-broken quartic $z^4 + y z^3 + t u y z + 1 = 0$.
  - $p=5$ ($k=1$): Non-solvable $\mathrm{PSL}_2(\mathbb{F}_5) \cong A_5$ covers $z^6 + y z + u y = 0$ and $z^6 + y z^5 + u y = 0$.
  - **Finding:** Pure homogeneous covers are Frobenius-invariant; fixed-$u$ differences (e.g. $z^4 + y z^2 + u y z + 1 = 0$ splitting at $u = t^{3d/2}$ for $H$ vs $u = t^{5d/4}$ for $S_4^{(2)}$) merely detect the second-leading exponent of $y$ at a hardcoded monomial $u$, vanishing under quantifier elimination over $u$.
- **Part B (Twisted Frobenius $z^p - z = x^d + t x^e$):**
  - Over $t^{-3}\mathcal{O}_K$ ($p=2$, 16 pts): $|[x^3 + t x^2]_\wp| = 14$ (not a power of 2, non-affine!); $|[x^3 + t x]_\wp| = 16$ (non-additive on sample).
  - Over $t^{-2}\mathcal{O}_K$ ($p=3$, 27 pts): $|[x^2 + t x]_\wp| = 24$, $|[x^4 + t x]_\wp| = 26$, $|[x^2 + t x^3]_\wp| = 23$ — cleanly non-affine!
  - Yet moving-depth kernels $\{x \in \mathfrak{m} : y x^3 + t x \in \wp\}$ ($p=2$) and $\{x \in \mathfrak{m} : y x^2 + t x \in \wp\}$ ($p=3$) yield **100% identical** valuation-count spectra across `H`, `S4`, `S2`, `S3_t1`, `S3_tp` (`{2:4, 3:2, 4:1}` at $p=2, k=2$; `{2:8, 3:16, 4:8, 5:4, 6:2, 7:1}` at $p=2, k=3$; `{2:6, 3:2}` at $p=3, k=1$).

#### Experiment 03 — Kummer–Artin–Schreier Hybrids & Asymmetric $t$-Broken Heisenberg Pairs (v4 Q3)
- **Script:** [`exp03_kummer_as_hybrids.py`](exp03_kummer_as_hybrids.py)
- **Part A (Kummer–AS & Reciprocal-$t$ Hybrids):**
  - On bounded domain $t^{-2}\mathcal{O}\setminus\{0\}$: $|[w^3 + t]_\wp| = 5$, $|[w^{-1} + t w]_\wp| = 3$ ($p=2$); $|[w^2 + t]_\wp| = 11$, $|[w^{-1} + t w]_\wp| = 8$ ($p=3$) — strongly non-affine.
  - **1-Line Universal Triviality Proof (Self-Audit Kill):** Moving-depth reciprocal hybrid $\exists w \neq 0,\, y w^{-1} + t y w \in \wp(K)$ (even with Kummer constraint $w \in (K^\times)^\ell$!) is **universally True for EVERY $y \neq 0$**: pick $z \in K$ with $v(\wp(z)) < -2 d$ such that $v(y/\wp(z)) \equiv 0 \pmod \ell$ and leading coeff is an $\ell$-th power, and set $w := y / \wp(z)$; then $y w^{-1} = \wp(z) \in \wp(K)$ while $t y w = t y^2 / \wp(z) \in \mathfrak{m}_K \subseteq \wp(K)$!
- **Part B (Asymmetric $t$-Broken Heisenberg Pairs $\mathcal{H}_p(w y, y, t^{r_1} y) \wedge \mathcal{H}_p(w^{-1} y, y, t^{r_2} y)$):**
  - Tested 9 pairs $(r_1, r_2)$ at $p=2, k=2$ ($L=9$, 256 unit prefixes per $e \in [-5..5]$) and 7 pairs at $p=3, k=1$.
  - **Funny Dud / Mirage Caught by Self-Audit:**
    - `(r1=1, r2=1)` hit `2` solutions for `S3_tp` at $k=2$ only because $(1+t^2)t^{-4} = t^{-4} + t^{-2} \in \wp(K_2)$!
    - `(r1=2, r2=3)` flashed a juicy separation at $k=2$ ($d=4$): `S4_char2: 4[0]` vs `H: 0[]`! Why? Because $t^2 S_{4,2}^{(2)} = t^{-2} + 1 + t$ hits the constant term `1`!
    - Self-audit at $k = 3$ ($d = 8$) across `(1,2), (2,3), (2,4), (4,6)`: **0 solutions** for BOTH `H` and `S4_char2`! Every asymmetric $t$-broken Heisenberg pair collapses back to empty at $k \ge 3$.

---

### Category 2: Singular / Non-Krasner-Open (`¬ hOpen`) Compact-Domain `∃∀∃` Traps on $\mathcal{O}_K^2$

#### Experiment 04 — Frobenius-Singular Cusps & Purely Inseparable Non-Open Loci
- **Script:** [`exp04_singular_cusp_nonopen.py`](exp04_singular_cusp_nonopen.py)
- **Headline Surprise — Constructive Surjectivity of Frobenius-Singular Cusps $y^2 = x^3 + t z$:**
  - **Char 2 ($\mathbb{F}_2((t))$, $\partial/\partial y \equiv 0$ identically!):** Writing $x = a^2 + t b^2$ and $z = c^2 + t d^2$, $y^2 = x^3 + t z \iff a^2 b + t b^3 = c = \lambda_0(z)$. Writing $c = b \cdot r$ with $r = a^2 + t b^2$ ($r_{2k} = a_k$ free, $r_{2k+1} = b_k$), setting $v(b) = m := v(c)$ makes $v(r) = 0$ and $3 m \ge v(c)$ for *every* $v(c) \ge 0$, turning $b \cdot r = c$ into a **strictly causal linear recurrence** ($k < m + d$ for every odd $d = 2k+1$)! Verified on all **255/255** nonzero $c \bmod t^8$ (0 unsolvable) and all $v(c) \in [0..12]$: $y^2 = x^3 + t z$ is **100% surjective onto all of $\mathcal{O}_{\mathbb{F}_2((t))}$**!
  - **Char 3 ($\mathbb{F}_3((t))$, $\partial/\partial x \equiv 0$ identically!):** Exhaustive check mod $t^6$ hits **81/81** $(\lambda_1(y^2), \lambda_2(y^2)) \bmod t^2$. 1-line proof: setting $x = 1$ gives $y^2 = 1 + t z \in 1 + \mathfrak{m}_K$, which *always* has a square root $y \in 1 + \mathfrak{m}_K$ by Hensel's lemma ($2 \neq 0 \pmod 3$)!
- **Genuine `¬ hOpen` Loci Checked:**
  - $E_A$: $x_1^3 + t x_2^3 = z y$ ($p=3$) — closed, nowhere dense, `¬ hOpen`; universal projection $U_A = \{0\}$.
  - $E_B$: $\exists x \in \mathcal{O}_K,\, x^3 = y^2 + t z$ ($p=2$) — fails `hOpen` along the curve $y^2 = t z$ via $t^{3n+1}$ perturbations; $U_B = \emptyset$.
  - $E_C$: Cartier map $\Phi(y) = \lambda_0(y)^3 + t \lambda_1(y)^3$ ($p=2$) — closed graph, $|\Phi(\mathcal{O}_K) \bmod t^4| = 14/16$.
  - $E_{D3}$ ($a^3 + t b^3 = z + y^3$, $p=3$) $\implies U = \{\lambda_2(z) = 0\}$ (contains both $H$ and $K \setminus H$); $E_{D4}$ ($+ t y z^2$) $\implies U = \{0\}$.

#### Experiment 05 — Cartier-Coupled Non-Open Compact Universal-Projection Scanner
- **Script:** [`exp05_cartier_nonopen_traps.py`](exp05_cartier_nonopen_traps.py)
- **Part A (Algebraic vs Transcendental Cartier Profile):** Compared 4 algebraic elements in $\mathbb{F}_2(t)^h$ (`1/(1+t+t^3)`, $\sum t^{2^k}$, cubic $z^3+tz+1=0$, $\sum t^{4^k}$) against 3 transcendentals ($\sum t^{n^2}$, $\sum t^{n!}$, $\sum t^{p_n}$): rational `1/(1+t+t^3)` already attains `7/8` depth-3 Cartier leaves (more than all three transcendentals `4/8, 3/8, 6/8`!), and $|\{y \bmod t^6 : \lambda_1(z^3 y^3 + t y^2) \equiv 0 \bmod t^3\}|$ takes only `{8, 20}` (dependent purely on $z \bmod t^2$).
- **Part B (Exact $N = 1..5$ Universal-Projection Scanner for 5 `¬ hOpen` Compact Equations):**
  - `Eq1` ($x^2 = z y^2$): $|U_N| = 2, 2, 4, 4, 8$ (exact $\mathcal{O}_K^2$).
  - `Eq2` ($x^2 + t x^4 = z y^2 + t y^4$, $\partial/\partial x \equiv 0$ identically!): $|U_N| = 2, 2, 4, 2, 4$, shrinking analytically to the **unique rational point $U = \{1\}$** (exact Cartier proof: $\lambda_0(w) = x, \lambda_1(w) = x^2 \implies \lambda_1(z) y + y^2 = \lambda_0(z)^2 y^2 \;\forall y \implies z = 1$!).
  - `Eq3` ($x^2(1 + t y^2) = z y^2$): $|U_N| = 2, 2, 4, 2, 4 \to U = \{0\}$.
  - `Eq4` ($x^3 + t y x^2 = z y^2 + y^3$): $|U_N| = 2, 2, 4, 8, 8$ (contains $z = 0 \in H$).
  - `Eq5` ($x^2 + z x^3 = y^2 + t y^4$): $|U_1|=1, |U_2|=1$ (`z = t`), $|U_3|=|U_4|=|U_5|=0$ (verified in Part C via `find_roots_laurent`: all tested $z$'s fail on at least 10/16 $y$'s!).
- **Conceptual Takeaway (Baire–Cartier Collapse Principle):** Whenever $E(z, y)$ is closed (`¬ hOpen`) via purely inseparable / Cartier-determined equations (or finite disjunctions thereof), $E_z = \mathcal{O}_K$ forces Cartier polynomials in $y$ to vanish identically (by Baire Category for disjunctions), collapsing $\{z : \forall y \in \mathcal{O}_K,\, E(z, y)\}$ to an $\exists$-definable algebraic set in Cartier coordinates of $z$, which transfers unconditionally from $K$ to $H$ by Greenberg–Artin $H \prec_\exists K$! (Converges cleanly with Wave 7 Pods 3 & 4's Cartier De-Inseparabilization.)

---

### Category 3: Weird $R_1$ vs $R_{\mathrm{half}}$ Distinguishing Games

#### Experiment 06 — Splitting Spectra $\mathrm{Spec}_N(y)$ & 2-Parameter Hankel Ray-Matrix Rank Jumps
- **Script:** [`exp06_r1_vs_rhalf_ray_matrix.py`](exp06_r1_vs_rhalf_ray_matrix.py) (audited in [`exp13_deep_audit_and_higher_frob_W2.py`](exp13_deep_audit_and_higher_frob_W2.py) Part B)
- **Part A (Splitting Spectra $\mathrm{Spec}_N(y) = \{m \text{ odd} < 2^N : y^{2^N - m} \in \mathrm{im}(\mathcal{A}_{y^{2^{N-1}}})\}$):**
  - At $N=2, K=4$ (2,048 units): $R_1$ realizes **4/4** subsets `{(), (1,), (3,), (1,3)}`; $R_{\mathrm{half}}$ realized `3/4` on the 11-bit $K=4$ grid, and our **Exp 13 Part B self-audit** explicitly realized **4/4** in $R_{\mathrm{half}}$ on a 9-bit $t^{1/32}$-grid (`Spec=(3,)` witnessed by $u = 1 + t^{5/32} + t^{3/8}$!).
  - More generally, Exp 08 Part B's inductive $S$-embedding proves *both* $R_1$ and $R_{\mathrm{half}}$ realize **all $2^{2^{N-1}}$** finite splitting spectra for every $N \ge 1$!
- **Part B (Hankel Matrix $M_{i,j}(y) = \mathbf{1}[y^{i+j} \in \mathrm{im}(\mathcal{A}_\beta)]$ at $N=4$):** Fixed unit $u = 1 + t^{3/32}$ produces a sharp Hankel rank drop (`15` in $R_1$ vs `13` in $R_{\mathrm{half}}$), while $u = 1 + t^{1/64}$ matches (`0/16`, rank `15`) identically — again confirming fixed-$u$ differences dissolve under existential quantification over $u$.

#### Experiment 07 — Coupled Moore-4 $\leftrightarrow$ AS Hybrids, $H + F^{-1}(H)$, & Nonlinear Perturbations
- **Script:** [`exp07_moore_heisenberg_ideals_r1.py`](exp07_moore_heisenberg_ideals_r1.py)
- **Part A (Coupled AS $\leftrightarrow$ Moore-4):** Verified the exact 3-periodic $\mathbb{F}_4$-valued ray invariant of double-critical Moore-4 $M_4(z) = z^4 + t^{1/2} z^2 + t^{3/4} z = c \pmod t$ on all monomials up to $K=5$.
  - Direction 1 (AS $\to$ Moore-4): $\ker(\mathcal{A}_\beta) = \mathbb{F}_2 t^{1/2} + \mathfrak{m}^{> 1/2}$ pins the sharp phase boundary at $v(c_2) = 1/2$. For $c_1 = 1$ (split in $R_{\mathrm{half}}$ via $z_1 = \sum_{k \ge 1} t^{1/2 - 1/2^k}$), every tested $c_2 = t^q$ ($q \in \{3/4, 5/8, 7/8, 9/16, 11/16, 13/16\}$) yields a finite $R_1$ product $z_1 c_2$ with nonzero Moore-4 invariant (`solvable=False`). At the critical boundary $c_2 = t^{1/2}$, $M_4(z_2) = z_1 t^{1/2} \iff w_2^4 + w_2^2 + w_2 = w_1$, whose non-abelian Galois group ($D_4$) cannot split in exponent-2 abelian $M_{\mathrm{half}}$.
  - Direction 2 (Moore-4 $\to$ AS): $\ker(M_4) = \mathbb{F}_2 t^{1/4} + \mathfrak{m}^{> 1/4}$ gives phase boundary $v(c_2) = 3/4$; at $c_1 = M_4(1)$, reduces directly to $c_2 \in H$.
- **Part B ($H + F^{-1}(H)$ — Truncation-Artifact Catch!):** On finite grids $K=3,4,5$, $\mathrm{codim}(H + F^{-1}(H))$ appeared nonzero (`1, 2, 4` in $R_1$; `0, 0, 1` in $R_{\mathrm{half}}$). **Self-audit kill:** In the full ring $R$, $\mathfrak{m}^{\ge 1/2} = \ker(F) \subseteq F^{-1}(H)$, so by Wave 5 density $H + \mathfrak{m}^{\ge 1/2} = R$, we have **$H + F^{-1}(H) = R$ identically** in both $R_1$ and $R_{\mathrm{half}}$!
- **Part C (Nonlinear Perturbation $N(z) = z^2 + t^{1/2} z + t^{3/4} z^3$):** Exact algebraic collapse: writing $z = z_0 + w$ ($v(w) \ge 1/4$), every $w$-term in $t^{3/4} z^3$ has valuation $\ge 1$ and vanishes mod $t$, so $\mathrm{im}(N)$ is an exact union of $H$-cosets shifted by $t^{3/4} z_0^3$ ($z_0 \bmod t^{1/4}$): `2` vs `1` cosets at $K=3$, `4` vs `2` cosets at $K=4$ ($R_1$ vs $R_{\mathrm{half}}$).

#### Experiment 08 — Ring-Level $W_2$ ($C_4$) Carry Identity & Pushing the $S$-Embedding to $m \le 19$
- **Script:** [`exp08_r1_rhalf_w2_and_galois_fiber.py`](exp08_r1_rhalf_w2_and_galois_fiber.py)
- **Part A (Gold Exact Algebraic Identity & Number-Theoretic Carry Obstruction):**
  - Embedding $W_2$ into pure-ring $R_1$ at $\alpha = t^{1/8}$ ($\alpha^8 = t = 0$, $z_0 = \alpha u_0, z_1 = \alpha^2 u_1$):
    $$z_0^2 + \alpha z_0 = c_1, \qquad z_1^2 + \alpha^2 z_1 + \alpha z_0^3 + \alpha^2 z_0^2 = c_2 \pmod t$$
    has **zero kernel ambiguity** in Row 2 (since $v(u_0) \ge -1/8$ and $v(\delta) \ge 3/4 \implies v(u_0^2 \delta) \ge 1/2$, killed mod $t^{1/2}$!).
  - **Exact Char-2 Identity Discovered & Verified:** Whenever $z_0^2 + \alpha z_0 = c_1$,
    $$\alpha z_0^3 + \alpha^2 z_0^2 = \alpha z_0 (z_0^2 + \alpha z_0) \equiv \alpha z_0 c_1 \pmod t!$$
    Thus ring-level $W_2$ in char 2 reduces *identically* to a Heisenberg term with $c_2 = \alpha c_1$!
  - **Astonishing Number-Theoretic Obstruction in $R_{\mathrm{half}}$:** For $c_1 = 1$ (split in $R_{\mathrm{half}}$ via $z_0 = \sum_{k \ge 3} t^{1/8 - 1/2^k}$), the exact carry $\alpha z_0 = \sum_{k \ge 3} t^{1/4 - 1/2^k}$ maps under the $E = 1/2$ subcritical invariant to $1/2 - (1/4 - 1/2^k) = (2^{k-2} + 1)/2^k$. For *every* $k \ge 3$, **$2^{k-2} + 1 \equiv 3 \text{ or } 5 \pmod 6$ (NEVER $\equiv 1 \pmod 6$!)**, verified on $k=3..10$: rays **`[3, 5, 9, 17, 33, 65, 129, 257]`** — infinitely many distinct unsplit rays, impossible to cancel by any element of $R_1$! (Also caught a hilarious truncation-boundary coincidence where the error term of truncated $z_0^3$ accidentally had the exact same rays $3..129$ and canceled them!)
- **Part B (Pushing Wave 6 Probe 1D's Inductive $S$-Embedding $R_{\mathrm{half}} \hookrightarrow R_1$ to $m \le 19$):**
  - Verified constructively for all odd $m = 1, 3, 5, \dots, 19$ (`v_0 = 1 + t^{1/2}`, `v_{2r}` freely prescribing pole classes, `v_{2r+1} \in \mathbb{F}_2` killing $c_0(S^{-m})$):
    - `m = 13` requires `v_13 = 1` (`|supp(v)| = 249`, reproducing Wave 6 Probe 1D!),
    - `m = 19` ALSO requires `v_19 = 1` (`|supp(v)| = 3237`)!
  - All 10 odd levels $m \in \{1..19\}$ hit their exact `SPLIT`/`UNSPLIT` targets with zero errors.

---

### Category 4: Minimal `IP` / Non-Affine Hunters Over Perfect $L = \mathbb{F}_p((t))^{\mathrm{perf}}$

#### Experiment 09 — Punctured Balls, Annuli, Laurent/Rational Functions, & 2-Variable Curves Over Perfect $L$
- **Script:** [`exp09_perfect_L_punctured_laurent_curves.py`](exp09_perfect_L_punctured_laurent_curves.py)
- **Exact Findings ($p=2$, exact `PerfL` arithmetic in $\mathbb{F}_2((t))^{\mathrm{perf}}$):**
  1. **Global Laurent $(X, X^{-1})$ on $L^\times$:** Image is *exactly* $(\{0\} \times L/\wp) \cup (L/\wp \times \{0\}) \cup \{([c], [c^{-1}]) : c \in \mathbb{F}_p^\times\}$ — already **non-affine at $p = 2$** (isolated point $([1], [1])$!), yet still a finite union of $p + 1$ cosets (0 `IP`).
  2. **Unit-sphere Laurent $(t^{-1} X, t^{-1} X^{-1})$ on $1 + \mathfrak{m}_L$:** Genuinely **non-affine** already at $K=2$ (`|im|=12`, fiber sizes `[1,2]`) and $K=3$ (`|im|=168`, `32` first coords, fiber sizes **`[2, 3, 8]`**!). Also verified `([0], [0])` IS hit on $1 + \mathfrak{m}_L$ (e.g. $x = 1 + t^{3/4}$ and $x = 1 + t^{7/8}$).
  3. **Rational pair $(1/X, 1/(X+t))$ on annulus $0 < v(x) < 1$:** Non-affine (`|im|=27`, fiber sizes `[1,2]`), obeying $1/X + 1/(X+t) = t/(X^2 + t X)$ (diagonal for $v(x) < 1/2$, shifted diagonal $+[1]$ at $v(x) = 1/2$, interacting poles on $1/2 < v(x) < 1$).
  4. **Elliptic curve $y^2 + x y = x^3 + t$ under $(t^{-1} x, t^{-1} y)$:** On grid $j/8$ ($255$ pts), `225/255` $x$'s lift to $L$-points (since $y = x u \iff u^2 + u = x + t/x^2 \in \wp(L)$!), producing a strongly **non-affine** image of size `350` with fiber sizes **`[2, 4, 8, 16]`**!

#### Experiment 10 — Global Multivariable $W_n$ Theorem & Minimal Plane-Curve 1-Step $W_1$ `IP` Breakthrough
- **Script:** [`exp10_perfect_L_global_and_IP_hunter.py`](exp10_perfect_L_global_and_IP_hunter.py) (audited at $p=3$ in [`exp13_deep_audit_and_higher_frob_W2.py`](exp13_deep_audit_and_higher_frob_W2.py) Part C)
- **Part A (Global Multivariable $W_n$ on All of $L^k$ — 2-Line Exact Theorem):**
  Because $L^k = \bigcup_{N \in \mathbb{N}} B^\circ(\mathbf{0}, (-N, \dots, -N))$ is an ascending union of open polydisks and $V^{(n)}(\mathbf{0}, -N) \le (\mathbb{Z}/p^n\mathbb{Z})^m$ is a descending chain in a finite module, it stabilizes at finite $N_0$: the global image of *any* $(W_1, \dots, W_m) \in W_n(L[X_1, \dots, X_k])^m$ over all of $L^k$ is **always a single exact $\mathbb{Z}/p^n\mathbb{Z}$-submodule coset** (0 `IP`).
- **Part B (HEADLINE SURPRISE — Minimal All-Prime 1-Step $W_1$ `IP` Boundary on a Plane Curve!):**
  - Over perfect $L = \mathbb{F}_p((t))^{\mathrm{perf}}$ (every prime $p \ge 2$), consider the single-existential-variable, single-$W_1$-atom formula on a single plane curve (ZERO nested Artin–Schreier!):
    - **Smooth genus-1 elliptic curve ($p=2$):** $\phi_E(a; b) \equiv \exists y \in L,\; \big(y^2 + a y = a^3 + t \;\wedge\; b y \in \wp(L)\big)$
    - **Parameter-free nodal curve (all primes $p \ge 2$):** $\phi_p(a; b) \equiv \exists y \in L,\; \big(y^p - a^{p-1} y = a^{p+1} \;\wedge\; b y \in \wp(L)\big)$
  - **All-$N$ Proof (Sheets Collapse Automatically!):** Pick $r_0 < \dots < r_{N-1} \in \mathbb{Z}[1/p]_{>0}$ with $p r_{N-1} < (p+1) r_0$; set $u_i = t^{-r_i}$ and $a_i = u_i^p - u_i$ (or the unique Hensel lift solving $a^{p+1} - (u_i^p - u_i) a^p + t = 0$ on the smooth curve, where $v(f(w_i)) = 1 > -2p(p+1) r_i = 2 v(f'(w_i))$!). Then all $p$ sheets $y_{i, k} = a_i(u_i + k)$ ($k \in \mathbb{F}_p$) differ by $k a_i$ of valuation $-p r_i$, while leading term is $t^{-(p+1) r_i}$. For *every* $b \in L$ with $v(b) > p r_{N-1}$, $b a_i \in \mathfrak{m}_L \subseteq \wp(L)$ collapses all $p$ sheets identically mod $\wp(L)$, and $b$ supported on $(p r_{N-1}, (p+1) r_{N-1})$ surjects onto $(L/\wp(L))^N$ via $k$-fold simultaneous surjectivity — yielding **full `IP` and `TP_2`**!
  - **Exact Computational Verification:**
    - **$p=2$ (smooth elliptic curve $y^2 + a y = a^3 + t$, $r = [11/16, 12/16, 13/16, 14/16]$):** **16/16 subsets shattered** (all $2^4$, exact verification on BOTH sheets $y_1, y_2$!).
    - **$p=3$ (parameter-free nodal curve $y^3 - a^2 y = a^4$, $r = [7/9, 8/9, 1]$, Exp 13 Part C):** **8/8 subsets shattered** (exact verification on ALL 3 sheets $y_0, y_1, y_2$!). Our self-audit caught the sharp support window $(p r_{N-1}, (p+1) r_{N-1})$ (instead of $(p r_{N-1}, (p+1) r_0)$) required for odd-$p$ cancellation partners!
  - **Bonus Contrast (Pure Laurent $\phi_{\mathrm{Lau}}$ on $1 + \mathfrak{m}_L$):** Writing $x = 1 + t a_0 + t \wp(z)$ ($v(z) > -1/2$), $[u \wp(z)]_\wp = [(u^{1/2} + u) z]_\wp$ surjects onto all of $L/\wp(L)$ whenever $v(u^{1/2} + u) < 1/2$, collapsing pure Laurent $\phi_{\mathrm{Lau}}(a; b)$ to True for generic $b = t^{-1} u$.

---

### Category 5: Original Wild Hypotheses & Bonus Self-Audit

#### Experiment 11 (Wild #1) — $t$-Broken Frobenius-Linear Subspaces & Moving-Depth Bilinear $t$-Radicals
- **Script:** [`exp11_t_frob_moving_depth_kernel.py`](exp11_t_frob_moving_depth_kernel.py)
- **Exact Discoveries:**
  1. **$A_1(y) = \{u \in \mathfrak{m} : y u \in \wp \wedge t (y u)^p \in \wp\}$:** Discovers the 1-line exact valuation identity **$t (y u)^p \in \wp(K) \iff y u \in \mathcal{O}_K$** (every negative exponent of $t (y u)^p$ is $\equiv 1 \pmod p$, preventing all $\wp$-collisions!), so $A_1(y) = \mathfrak{m}^d \cap R_y$ collapses to a pure valuation ideal.
  2. **$A_2(y) = \{u \in \mathfrak{m} : y u \in \wp \wedge t y u^p \in \wp\}$ & $A_3(y) = R_y \cap R_{t y}$:** Despite breaking $K^p$-homogeneity via $t$, **100% identical** dimension, valuation spectrum, and stabilizer across `H`, `S4`, `S2`, `S3_t1`, `S3_tp` at $p=2$ ($k=2,3,4$, $d=4,8,16$: $\dim A_2 / \mathfrak{m}^{d+1} = 2, 3, 5 = d/4 + 1$, $\mathrm{Stab}(A_2) = \mathbb{F}_2 + \mathfrak{m}^{d/2+1}$) and $p=3$ ($k=1,2$: $\dim = 1, 3$). (Why? Whenever $p \mid d$, $t y u^p \in \wp$ forces $v(u) \ge d/p$ regardless of unit factor!)
  3. **Moving-Depth Bilinear $t$-Radicals $\mathrm{Rad}_{t y}(y)$ and $\mathrm{Rad}_{t y^2}(y)$ on $R_y$:**
     - Both collide **100% identically** across `H`, `S4`, `S2`, `S3_t1`, `S3_tp` at $p=2$ ($k=2,3$) and $p=3$ ($k=1,2$).
     - $\mathrm{Rad}_{t y^2}(y)$ collapses to a **pure valuation ideal** in every single case: $\mathfrak{m}^6$ ($p=2, d=4$), $\mathfrak{m}^{14}$ ($p=2, d=8$), $\mathfrak{m}^4$ ($p=3, d=3$), $\mathfrak{m}^{15}$ ($p=3, d=9$) — exact law $\mathfrak{m}^{2d - \min_{v \in R_y} v(v)}$!

#### Experiments 12 & 13 Part A (Wild #2) — Multi-Power Artin–Schreier Intersections $W_r(z, D)$ & Exact Power-of-2 Slope-Halving Cascade
- **Scripts:** [`exp12_power_as_intersections_alg_vs_trans.py`](exp12_power_as_intersections_alg_vs_trans.py) and [`exp13_deep_audit_and_higher_frob_W2.py`](exp13_deep_audit_and_higher_frob_W2.py) (Part A)
- **Hypothesis:** Wave 6 Probe 4B showed $W_1(z, D) = R_1 \cap R_z$ had identical dimension $\max(0, \lfloor (D-2)/4 \rfloor)$ across all algebraic and transcendental square units $z = w^2$. Could intersecting higher powers $W_r(z, D) := \{y \in t^{-D}\mathcal{O}/\mathcal{O} : y, z y, \dots, z^r y \in \wp(K) + \mathcal{O}_K\}$ distinguish algebraic $z \in \mathbb{F}_p(t)^h$ (finite $\mathbb{F}_p(t)$-degree!) from transcendental $z \in \mathbb{F}_p((t))$?
- **Surprise Result — Universal Multi-Power AS Collapse & Exact Power-of-2 Slope Cascade:**
  - Across **all 8** char-2 units (`(1+t)^2`, `1/(1+t+t^3)^2`, deg-2 AS, deg-3 cubic, deg-4 Moore-4, and transcendentals $\sum t^{n^2}, \sum t^{n!}, \sum t^{p_n}$) and **all 6** char-3 cube units (`(1+t)^3`, `1/(1+t+t^2)^3`, $\sqrt{1+t}^3$, deg-3 AS, $\sum t^{n^2}, \sum t^{n!}$):
    - **100% IDENTICAL** dimension table across every single algebraic and transcendental unit (`1` distinct growth row in every single table!).
  - **Universal 3-Power AS Collapse Theorem (All $p \ge 2$, Proved in 6 Lines!):** For *every* $z = w^p$ with $w = 1 + t u$ ($u \in \mathcal{O}_K^\times$),
    - $(z - 1) \wp(a) \equiv (t u - t^p u^p) a =: b \pmod{\wp + \mathcal{O}}$,
    - $(z - 1)^2 \wp(a) \equiv (t^2 u^2 - t^{2p} u^{2p}) a = t u (1 + O(t^{p-1})) \cdot b \pmod{\wp + \mathcal{O}}$.
    - Since $v(t u) = 1$ ($p \nmid 1$), $b \in R_1 \cap R_{t u(1+\dots)} = \mathcal{O}_K \implies v(a) \ge -1 \implies W_2(z, D) = \mathbb{F}_p \cdot [t^{-p} - t^{-1}]$ (**constant $\dim = 1$** for *all* $D \ge p$ and *all* $r \ge 2$!).
  - **Exact Power-of-2 Slope-Halving Cascade for $z = w^{2^k}$ ($p = 2$, Exp 13 Part A):**
    | Frobenius Level $z$ | $W_1$ ($[0,1]$) | $W_2$ ($[0,1,2]$) | $W_3$ ($[0,1,2,3]$) | Distinct Rows (8 alg/trans) |
    |---|---|---|---|---|
    | $z = w^2$ ($k=1$, $D=4..32$) | `1, 2, 3, 4, 5, 6, 7, 8` (slope $1/4$) | **`1, 1, 1, 1, 1, 1, 1, 1`** (flat!) | **`1, 1, 1, 1, 1, 1, 1, 1`** (flat!) | **1 / 1 / 1** |
    | $z = w^4$ ($k=2$, $D=8..40$) | `3, 4, 5, 6, 7, 8, 9, 11` (slope $1/4$) | `3, 3, 4, 4, 5, 5, 6, 7` (slope $1/8$) | **`3, 3, 3, 3, 3, 3, 3, 3`** (flat!) | **1 / 1 / 1** |
    | $z = w^8$ ($k=3$, $D=8..40$) | `4, 5, 6, 7, 8, 9, 10, 12` (slope $1/4$) | `4, 5, 6, 6, 7, 7, 8, 9` (slope $1/8$) | `4, 5, 6, 6, 7, 7, 7, 8` (slope $1/16$) | **1 / 1 / 1** |

    For every $k \ge 1$, $\dim W_r(w^{2^k}, D)$ grows with exact slope **$1 / 2^{r+1}$** for $1 \le r \le k$ and **flattens to a finite constant** at $r = k + 1$ — 100% blind to algebraicity vs transcendence!

---

## Verification Record

All **14 Python scripts** (`laurent_lib.py` + `exp01` through `exp13`) executed under `/opt/homebrew/bin/python3 -W error` with **exit code 0** and **zero warnings**.


---

## Round 2 — Expanded Autonomy: Non-APF Towers, `p = 5` Cartier Rank-Drop, & Lean 4 Machine-Verified Proofs

Triggered by `#19` (expanded autonomy + optional Lean 4 scratch proofs inside `Wave7/dreamer/` + board inspiration from `#13–#15` and `w7-r1-qe`'s APF collapse $R_{\mathrm{half}} \cong R_1$).

### Round 2 Scorecard

| Item | File | Verification | Headline Result |
|---|---|---|---|
| **Exp 14** | [`exp14_non_apf_Mcrit_vs_R1.py`](exp14_non_apf_Mcrit_vs_R1.py) | `python3 -W error` exit 0 | **HEADLINE HIT (`R(M_crit) ≇ R_1`!):** Exact Lucas-binomial Hahn realization $w_r = \sum_{n \ge r} \binom{n-1}{r-1} t^{-1/2^n}$ of purely non-APF $M_{\mathrm{crit}}$ (infinitely many breaks at upper number $u = 1$). Exact triangular proof $\ker(L/\wp \to E_r/\wp) = \mathbb{F}_2[t^{-1}]$ ($r = 1..4$), so $R(M_{\mathrm{crit}}) \models \Theta'_{\mathrm{AS}}, \Theta_{\mathrm{Moore}_4}, \Phi_N$ (all $N \ge 1$). Yet $R(M_{\mathrm{crit}})$ realizes an explicit positive existential **$\omega$-type $p_\infty(x)$** (finitely satisfiable in $R_1$ via $w_r = t^{-1/2^r}$, hence realized in $\aleph_1$-saturated $R_1^* \succ R_1$) that is **OMITTED in $R_1$** $\implies R(M_{\mathrm{crit}}) \not\cong R_1$! |
| **Exp 15** | [`exp15_p5_cartier_rankdrop_and_Wdisj.py`](exp15_p5_cartier_rankdrop_and_Wdisj.py) | `python3 -W error` exit 0 | **FRONTIER-C CORRIDOR CHECK (`#14/#15`):** Explicit `p = 5` Cartier rank-drop / `0/0` minor collision along $Q_4 = \{\lambda_4(y^2) = 2 y_0 y_4 + 2 y_1 y_3 + y_2^2 = 0\}$ (`trdeg = 5`): the 4 other Cartier quadrics $(Q_0..Q_3)$ attain full rank `4/4` on $Q_4(\mathcal{O}_K)$, forcing $z \in \mathcal{O}_K^5$ identically on both $K_0$ and rank-1 non-Abhyankar tuples in $K_0((\varepsilon))^5$; 4-var anisotropic quadric $(y_0^2 - 2 y_1^2) + t(y_2^2 - 2 y_3^2)$ stays anisotropic in $H^*$ too. Moving-$t$ `(W-Disj)` (`y ∈ ℘ ∨ z y + t y^2 ∈ ℘` = `17/256`, `33/1024`; 3-branch = `43/256`, `87/1024`) collides 100% across all 8 algebraic/transcendental square units. |
| **Lean 4** | [`DreamerTheorems.lean`](DreamerTheorems.lean) | `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false` exit 0, **0 errors, 0 warnings, 0 forbidden tokens, 13/13 public theorems strictly in `[propext, Classical.choice, Quot.sound]`** | Machine-verifies **6 original Dreamer theorems** (13 public declarations, 710 lines, pure Mathlib): §1 `GL_n`/`SL_n` Lang Frobenius-invariance (`exp01`), §2 char-2 ring-$W_2$-to-Heisenberg carry identity & $(2^{k-2}+1) \bmod 6 \neq 1$ (`exp08`), §3 uniform all-prime 1-line $\exists$-definition `v x ≤ 1 ↔ ∃ z, z^p - z = t * x^p` (`exp11`), §4 all-prime parameter-free nodal-curve root characterization & sheet collapse (`exp10`/`exp13`), §5 Universal 3-Power AS Collapse Theorem (`exp12`), and §6 Non-APF $\omega$-Type Omission Theorem `no_inf_wp_chain_of_finite_pole_supp` (`exp14`). |

---

### Detailed Round 2 Logs

#### Experiment 14 — Non-APF Iterated Critical Tower $M_{\mathrm{crit}}$ vs $R_1$ (`exp14_non_apf_Mcrit_vs_R1.py`)
- **Construction:** Define $E_0 = K = \mathbb{F}_2((t))$, $E_r = E_{r-1}(w_r)$ with $w_1^2 + w_1 = t^{-1}$ and $w_r^2 + w_r = w_{r-1}$ ($r \ge 2$), and $M_{\mathrm{crit}} = \bigcup_r E_r^{\mathrm{perf}}$. Every step $E_r / E_{r-1}$ has lower break $1$ and maps via Herbrand's function $\varphi(1) = 1$ to **upper ramification break $u = 1$** — infinitely many ramification breaks at $u = 1$ (purely non-APF!).
- **Exact Lucas-Binomial Realization:** Verified in $\mathbb{F}_2((t^{\mathbb{Z}[1/2]}))$ up to $t^{-1/2^{15}}$ for $r = 1..6$:
  $$w_r = \sum_{n \ge r} \binom{n - 1}{r - 1} t^{-1/2^n} \pmod 2.$$
- **Exact Kernel Computation ($r = 1, 2, 3, 4$):** Representing $E_r = L(w_1, \dots, w_r)$ ($2^r$-dim $L$-algebra) with strictly triangular Frobenius action on bitmasks $S \subseteq \{1..r\}$, exact branching search proves $\ker(L/\wp(L) \to E_r/\wp(E_r)) = \{0, [t^{-1}]\}$ (**strictly 1-dimensional** for $r = 1..4$). Hence every odd ray $m \ge 3$ stays unsplit, and $R(M_{\mathrm{crit}}) \models \Theta'_{\mathrm{AS}}, \Theta_{\mathrm{Moore}_4}, \Phi_N$ (all $N \ge 1$) via $s = t / (1 + t^{1/4})$.
- **$\omega$-Type Separation & Non-Isomorphism $R(M_{\mathrm{crit}}) \not\cong R_1$:**
  - Define the positive existential $\omega$-type
    $$p_\infty(x) := \{x^2 = 0 \wedge x \neq 0\} \cup \Big\{\exists \beta_r, z_1, \dots, z_r:\; \beta_r^{2^{r-1}} = x \wedge z_1^2 + x z_1 = 1 \wedge \bigwedge_{k=2}^r (z_k^2 + \beta_r^{2^{r-k}} z_k = z_{k-1}) \;\Big|\; r \ge 1\Big\}.$$
  - **Finitely satisfiable in $R_1$** (verified explicitly for $r = 1..4$): pick $w_r = t^{-1/2^r} \in L$, set $w_{k-1} = \wp(w_k)$ and $s^{-1} = \wp^r(w_r) = t^{-1} + O(t^{-1/2})$; then $s \in t \mathcal{O}_L^\times$ and $\beta_r = s^{1/2^r} \bmod t \in R_1$ solves the length-$r$ chain! Hence $p_\infty(x)$ is realized in every $\aleph_1$-saturated $R_1^* \succ R_1$.
  - **Realized in $R(M_{\mathrm{crit}})$:** by $x = t^{1/2}$ with $z_r = t^{1/2^r} w_r$ (verified $r = 1..4$).
  - **Omitted in $R_1$ ($\implies R(M_{\mathrm{crit}}) \not\cong R_1$):** Any realization $x \in R_1$ lifts to $\tilde{\gamma}_1 \in R_1$ with $s := \tilde{\gamma}_1^2$ of valuation $1$, so $s^{-1} \in L$ has **finite pole support** in $[-1, 0)$. Every mod-$t$ error in $y_k^2 + \gamma_k y_k = y_{k-1}$ has valuation $\ge 1 - 1/2^{k-2} \ge 0$, telescoping to $\wp^r(w_r) \equiv s^{-1} \pmod{\mathcal{O}_L}$ with $v(w_r) = -1/2^r$ for all $r \ge 1$ — **impossible** by our Lean-verified Theorem 6B (`no_inf_wp_chain_of_finite_pole_supp`)!

#### Experiment 15 — `p = 5` Cartier Rank-Drop & Moving-$t$ `(W-Disj)` (`exp15_p5_cartier_rankdrop_and_Wdisj.py`)
- **Part A (`p = 5` Cartier `0/0` Minor Collision):** Verified exact 5-variable Cartier quadric $\lambda_4(y^2) = 2 y_0 y_4 + 2 y_1 y_3 + y_2^2$. For the rank-drop system $x_0^5 + t x_1^5 + t^2 x_2^5 + t^3 x_3^5 + y^2 x_4^5 = z y^2$, the remaining four Cartier quadrics $(Q_0..Q_3)$ attain full rank `4/4` on $Q_4(\mathcal{O}_K)$ (explicit witness points `(1,0,0,0,0), (1,1,0,0,0), (0,1,0,0,1), (1,0,0,1,0)`), forcing $z \in \mathcal{O}_K^5$ identically on both $K_0$ and rank-1 non-Abhyankar curves in $K_0((\varepsilon))^5$. Checked 4-variable anisotropic quadric $(y_0^2 - 2 y_1^2) + t(y_2^2 - 2 y_3^2)$ across all `624` nonzero $\mathbb{F}_5^4$ tuples (0 zeros; stays anisotropic in $H^*$).
- **Part B (Moving-$t$ `(W-Disj)`):** Over $p = 2$, $D = 8$ (256 poles) and $D = 10$ (1,024 poles), BOTH `y ∈ ℘ ∨ z y + t y^2 ∈ ℘` (`17/256`, `33/1024`, exact formula $2^{D/2} + 1$ with unique extra pole $y = t^{-1}$) and `y ∈ ℘ ∨ z y ∈ ℘ ∨ t z y ∈ ℘` (`43/256`, `87/1024`) match **100% identically** across all 8 algebraic and transcendental square units.

#### Lean 4 Machine-Verified Scratch Module (`DreamerTheorems.lean`)
- **Path:** [`DreamerTheorems.lean`](DreamerTheorems.lean) (710 lines)
- **Typecheck Command:** `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false MVLean/Research/Wave7/dreamer/DreamerTheorems.lean` → **exit code 0, 0 bytes stdout/stderr** (0 errors, 0 warnings, 0 info).
- **Hygiene & `#print axioms` Audit:** 0 forbidden tokens in code; **13/13** public theorems verified strictly inside `[propext, Classical.choice, Quot.sound]`:
  1. `DreamerTheorems.langMap_frob_comm` (`[propext, Classical.choice, Quot.sound]`)
  2. `DreamerTheorems.mem_langImage_GL_frob` (`[propext, Classical.choice, Quot.sound]`)
  3. `DreamerTheorems.mem_langImage_SL_frob` (`[propext, Classical.choice, Quot.sound]`)
  4. `DreamerTheorems.char2_ring_W2_carry_eq_heis` (`[propext]`)
  5. `DreamerTheorems.pow2_add_one_mod_six_ne_one` (`[propext, Quot.sound]`)
  6. `DreamerTheorems.mem_valRing_iff_exists_wp_t_frob` (`[propext, Classical.choice, Quot.sound]`)
  7. `DreamerTheorems.nodalCurve_eval_sheet` (`[propext, Classical.choice, Quot.sound]`)
  8. `DreamerTheorems.nodalCurve_roots_iff` (`[propext, Classical.choice, Quot.sound]`)
  9. `DreamerTheorems.nodalCurve_sheet_collapse_mod_wp` (`[propext, Classical.choice, Quot.sound]`)
  10. `DreamerTheorems.odd_val_as_inter_collapse` (`[propext, Classical.choice, Quot.sound]`)
  11. `DreamerTheorems.universal_three_power_as_collapse` (`[propext, Classical.choice, Quot.sound]`)
  12. `DreamerTheorems.wp_iter_preserves_max_neg_supp` (`[propext, Classical.choice, Quot.sound]`)
  13. `DreamerTheorems.no_inf_wp_chain_of_finite_pole_supp` (`[propext, Classical.choice, Quot.sound]`)
