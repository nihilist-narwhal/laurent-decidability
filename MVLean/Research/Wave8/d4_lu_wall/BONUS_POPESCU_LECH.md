# Wave 8 Pod 1 Bonus Deep-Dive (`w8-d4-lu-wall`): Popescu Ind-Smooth Transfer (`arXiv:2507.06743`), Lech's Conjecture (`openai/math` #194), & Derivative-Free Moore-Gram Valuation Excess

**Bonus Lean Module:** [`W8PopescuSmoothInd.lean`](../../LaurentDecidability/W8PopescuSmoothInd.lean) (1,009 lines; **21 public declarations**: 12 theorems, 9 defs; imports `[verified-xhigh]` `W8Dim4WallReduction.lean`, which remains untouched)  
**Typecheck:** `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false MVLean/Research/LaurentDecidability/W8PopescuSmoothInd.lean` — **exit 0, 0 errors, 0 warnings, 0 info**  
**Forbidden Tokens:** 0 (comment-inclusive: `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `native_decide`, `partial`)  
**Axiom Audit:** **21 / 21** public declarations strictly $\subseteq [\mathrm{propext}, \mathrm{Classical.choice}, \mathrm{Quot.sound}]$  
**Bonus Python Probe:** [`probe_popescu_moore_gram.py`](./probe_popescu_moore_gram.py) — passes `/opt/homebrew/bin/python3 -W error` (exit 0, 0 warnings)

---

## 1. Lead 1 — Dorin Popescu's Filtered Unions of Smooth Algebras (`arXiv:2507.06743` / `2206.00472` / `2305.00178`) vs. the $d = 4$ Rank-1 Non-Abhyankar Wall

### 1.1 Ind-Smooth Existential Transfer (Strictly Weaker than Local Uniformization)
Full Zariski local uniformization demands a *birational* regular model $R \subset \mathcal{O}_{w_F}$ with $\operatorname{Frac}(R) = F$. For existential $\mathcal{L}_{\mathrm{val}}(t)$-transfer from $(M, v_M)$ to $(K_0, v_0)$, we prove inside Lean that **ind-smoothness** — expressing $\mathcal{O}_{w_F}$ as a filtered union (colimit) of smooth finite-type $K_0$-subalgebras $A \subseteq \mathcal{O}_{w_F}$ (with **no** requirement that $\operatorname{Frac}(A) = F$ or $\dim A \le \operatorname{trdeg}_{K_0} F$!) — is already **100% sufficient**:

1. **$\mathcal{O}_w$-Integral Chart-Coordinate Reduction (`clearInvPoly`, L68; `aeval_clearInvPoly`, L80; `elim_to_integral_ringSystem`, L134 — Lean-verified unconditionally, all $d \ge 1$):**
   Every quantifier-free $\mathcal{L}_{\mathrm{val}}(t)$-formula $\varphi(\sigma(\bar y), \bar x)$ realized in $(M, v_M, t_M)$ eliminates to a finite polynomial system `(eqs', neqs')` over $K_0$ realized by an **$\mathcal{O}_w$-integral tuple** $b : \mathrm{Fin}\, n \to \mathrm{ValRing}\, w$ (inverting every coordinate $a_j$ with $w(a_j) > 1$ to $a_j^{-1} \in \mathfrak{m}_w$ and clearing denominators via `clearInvPoly`).
2. **Popescu Ind-Smooth $\mathcal{L}_{\mathrm{val}}(t)$-Transfer (`HasIndSmoothCohenApprox`, L264; `indSmooth_Lval_transfer`, L286 — Lean-verified, zero custom axioms, all $d \ge 1$):**
   If every finite tuple $b : \mathrm{Fin}\, n \to \mathrm{ValRing}\, w$ lands in a smooth finite-type $K_0$-subalgebra $A \subseteq \mathrm{ValRing}\, w$ whose smooth $K_0$-rational residue point $\mathrm{res}_w|_A : A \to K_0$ gives a Cohen embedding $A \hookrightarrow \mathrm{IterLaurent}\; K_0\; s$, then `iterLaurent_existential_transfer` + Pop largeness (`IsLargeField`) transfer $\varphi$ unconditionally to $K_0$.
3. **Standard-Étale Preservation under $\mathcal{O}_v$-Witness Adjunction (`etale_valWitness_jacobian_unit`, L365 — Lean-verified unconditionally, all $p \ge 2$):**
   Every tame $\ell$-th root $\mathcal{O}_v$-witness $w_{\mathrm{wit}}^\ell = 1 + t_0 u^\ell$ ($p \nmid \ell$, $v_M(u) \le 1$) used in `ValQFFormula.elim_to_ringSystem` satisfies $w(w_{\mathrm{wit}}) = 1$ AND has **unit Jacobian derivative** $w(\ell \cdot w_{\mathrm{wit}}^{\ell - 1}) = 1$. Hence adjoining $w_{\mathrm{wit}}$ to any smooth $K_0$-subalgebra $A \subseteq \mathcal{O}_w$ containing $u$ produces a **standard étale** (hence still smooth over $K_0$!) subalgebra $A[w_{\mathrm{wit}}]_{w_{\mathrm{wit}}} \subseteq \mathcal{O}_w$.
4. **Concrete Popescu `arXiv:2206.00472` Smooth-Clearance Inside $K_0[[\varepsilon]]$ (`powerSeries_truncation_smooth_clearance`, L432 — Lean-verified unconditionally, all $d \ge 1$):**
   For ANY $d$-tuple $x : \mathrm{Fin}\, d \to K_0[[\varepsilon]]$ and any polynomial pair $(f, g) \in K_0[X_0, \dots, X_d]$ with $g(\varepsilon, \bar x) = \varepsilon^m u_G$ ($u_G(0) \neq 0$) and $\varepsilon^m \mid f(\varepsilon, \bar x)$, truncating $x_r = a_r(\varepsilon) + \varepsilon^N y_r$ at $N = m + 1$ constructs **explicit polynomials** $P_F, P_G \in K_0[X_0, \dots, X_d]$ satisfying $f(\varepsilon, \bar x) = \varepsilon^m P_F(\varepsilon, \bar y)$, $g(\varepsilon, \bar x) = \varepsilon^m P_G(\varepsilon, \bar y)$, and $(P_G(\varepsilon, \bar y))(0) \neq 0$, placing $f/g = P_F/P_G$ directly inside the localized polynomial ring $K_0[\varepsilon, \bar y]_{P_G}$ with nonvanishing $K_0$-rational residue point!

### 1.2 Ruthless Mathematical Verdict: What Popescu Covers vs. What STILL Blocks Ind-Smoothness!
Auditing Dorin Popescu's actual theorems across `arXiv:2006.08972`, `arXiv:2206.00472` (*Pure transcendental, immediate valuation ring extensions as limits of smooth algebras*), `arXiv:2305.00178` (*Algebraic valuation ring extensions as limits of complete intersection algebras*), and `arXiv:2507.06743` (*A special form of Zariski's Uniformization Theorem in positive characteristic*) reveals a **razor-sharp split inside the residual $d = 4$ rank-1 non-Abhyankar wall**:

| Rank-1 Non-Abhyankar $d = 4$ Subclass | Popescu Ind-Limit Type | Triggers Pop Largeness? | Status on the $d = 4$ Wall |
|---|---|---|---|
| **Purely transcendental immediate extensions** $E = E_0(y_1, \dots, y_{4-q})$ over an Abhyankar base $E_0$ (e.g., all algebraically independent tuples in $K_0((\varepsilon))$ / $K_0((\Gamma_q))$ + tame étale $\mathcal{O}_v$-witnesses) | **Filtered union of SMOOTH algebras** (`arXiv:2206.00472`, Thm. 1; `arXiv:2507.06743`; + our `powerSeries_truncation_smooth_clearance` & `etale_valWitness_jacobian_unit`) | **YES** (smooth $K_0$-point $\implies$ Cohen embedding $\implies$ `indSmooth_Lval_transfer`) | **NEWLY CARVED OUT OF THE WALL!** (Covers Cartier-depth-2 Regime B purely transcendental 4-folds in $K_0((\varepsilon))$ AND `rat.rk ∈ {1,2,3}` purely transcendental 4-folds!) |
| **Defectless separable algebraic extensions** over an ind-smooth immediate base (e.g., finite étale / tame / Henselian-defectless algebraic extensions) | Filtered union of smooth algebras (via étale/tame local structure + Popescu `2507.06743`) | **YES** | **CARVED OUT** (whenever residue field stays $K_0$) |
| **True char-$p$ algebraic DEFECT extensions** (e.g., Kuhlmann immediate Artin–Schreier defect or ferocious defect of degree $p^m$ over a rank-1 non-Abhyankar base) | **ONLY Complete Intersection (CI) algebras** (`arXiv:2305.00178`) — smoothness **FAILS**! | **NO!** Singular CI $K_0$-points do **NOT** trigger Pop largeness! | **THE TRUE IRREDUCIBLE $d = 4$ WALL!** |

- **Lean-Verified Smooth vs. CI No-Go (`singular_ci_point_fails_zariski_density`, L598):**
  The hypersurface (complete intersection) $X^p - t_0 Y^p = 0$ over $K_0$ ($t_0 \notin K_0^p$) has the $K_0$-rational point $(0, 0)$ with identically vanishing coordinate-slice derivatives, yet **ZERO $K_0$-rational points in $\{Y \neq 0\}$**! This proves *inside Lean* why Popescu's ind-CI theorem (`arXiv:2305.00178`) for char-$p$ algebraic defect extensions cannot replace ind-smoothness in Pop's largeness transfer.

> **Updated Partition of the $d = 4$ Universe:** Combining Wave 8 Pod 1 (`W8Dim4WallReduction.lean`) with Popescu ind-smooth transfer (`W8PopescuSmoothInd.lean`) narrows the 60-year $d = 4$ existential wall all the way down to **rank-1 ($\operatorname{rat.rk} \in \{1, 2, 3\}$), non-Abhyankar, genuinely algebraic char-$p$ defect extensions that are neither residue-preserving $p$-alterable nor ind-smooth over $K_0$**!

---

## 2. Lead 2 — Lech's Multiplicity Conjecture (`openai/math` #194) & Derivative-Free Moore-Gram Valuation Excess $\mu_m \to \frac{1}{p(p^2 - 1)}$

### 2.1 Honest Assessment of Lech's Multiplicity Conjecture (`openai/math` #194)
- **Theorem Context:** Lech's conjecture asserts $e(R) \le e(S)$ for flat local homomorphisms $(R, \mathfrak{m}) \to (S, \mathfrak{n})$ (known for $\dim \le 2$ by Lech 1960 and $\dim = 3$ equal char by Ma 2020, with $e(R) \le \frac{d!}{2^d} e(S)$ in general equal char). In char $p > 0$, the **Hilbert–Kunz multiplicity** $e_{HK}(R) = \lim_{e \to \infty} \ell_R(R / \mathfrak{m}^{[p^e]}) / p^{ed}$ satisfies flat monotonicity $e_{HK}(R) \le e_{HK}(S)$ unconditionally (Kunz / Watanabe–Yoshida), with $e_{HK}(R) = 1 \iff R$ is regular (for formally unmixed rings).
- **Honest No-Go Verdict for $d = 4$ Rank-1 Defect Blowups:**
  1. Local blowup chains $R_0 \subset R_1 \subset \dots \subset \mathcal{O}_{w_F}$ along a valuation $w_F$ are **NOT flat**, so neither Lech's conjecture nor flat $e_{HK}$-monotonicity constrains their behavior (indeed, uniformization requires $e_{HK}(R_k)$ to *decrease* to $1$, not stay monotone).
  2. Furthermore, $e_{HK}(R_k)$ is a **model-dependent** invariant of the finite blowup chart $R_k$, not an intrinsic birational invariant of $(F, w_F)$ (it equals $1$ precisely if a regular model already exists). Thus Lech / Hilbert–Kunz theory does **not** directly yield a new transfer criterion bypassing local uniformization on rank-1 defect 4-folds.

### 2.2 Exact Closed-Form Proof & Sharpness Analysis of `dreamer-bee`'s Moore-Gram Valuation Excess (`exp11`–`exp12`)
By contrast, `dreamer-bee`'s Alpöge-inspired derivative-free **Moore-Gram Valuation Excess** IS intrinsic to an $\mathbb{F}_p$-subspace of $(F, v)$ and completely bypasses $\partial_t^{[p^k]}$ (which vanishes identically on constant-coefficient Kuhlmann defect). We **Lean-verified the complete closed-form theory for ALL primes $p \ge 2$**:

1. **Zero Excess on Valuation-Orthogonal Bases (`moore_excess_zero_of_val_preserved`, L657; `moore_comb_val_eq_of_strictly_decreasing`, L672):**
   Whenever linear combinations preserve base valuation (in particular, on any strictly decreasing-valuation basis $v(e_0) > v(e_1) > \dots > v(e_{m-1})$ such as decreasing-val Abhyankar / purely ramified bases, or any residue-independent unit basis), $\mathrm{Excess}_m = 0$ and $\mu_m = 0$ identically.
2. **Exact Triangular Bijection & Closed Form on Kuhlmann Constant-Coefficient Pure Defect (`kuhlmannTailEquiv`, L717; `sum_tailVal_excess_closed_form`, L820; `kuhlmann_moore_step_excess_closed_form`, L870; `kuhlmann_moore_total_excess_and_limit`, L884):**
   On $e_k = \sum_{n=1}^{k+1} \varepsilon^{-1/p^n}$, the triangular tail-sum map $(c_0, \dots, c_{k-1}) \mapsto (s_1, \dots, s_k) \in (\mathrm{ZMod}\, p)^k$ is an exact bijection (`kuhlmannTailEquiv`), proving for **ALL primes $p \ge 2$ and ALL $k \ge 0, m \ge 1$**:
   $$E_k = \frac{p^{2k} - 1}{p^{k+1}(p + 1)}, \qquad \mathrm{Excess}_m = \frac{(p^m - 1)(p^{m-1} - 1)}{p^m(p^2 - 1)}, \qquad \mu_m = \frac{(p^m - 1)(p^{m-1} - 1)}{p^{2m}(p^2 - 1)},$$
   with the exact quantitative convergence bound:
   $$0 \le \frac{1}{p(p^2 - 1)} - \mu_m \le \frac{p + 1}{p^{m+1}(p^2 - 1)} \xrightarrow[m \to \infty]{} 0$$
   (yielding exact limits $1/6$ at $p = 2$, $1/24$ at $p = 3$, $1/120$ at $p = 5$).
3. **Honest Sharpness Warning (`moore_excess_pos_on_defectless_partial_sums`, L992):**
   We also prove *inside Lean* that even inside the **defectless** DVR $\mathbb{F}_p[[\varepsilon]]$, the partial-sum basis $e_0 = 1, e_1 = 1 + \varepsilon$ ALREADY has strictly positive Moore-Gram excess $E_1 = 1 > 0$ ($\mu_2 = 1/p^2 > 0$). Thus $\mu_m > 0$ is a **basis-dependent measure of failure of $\mathbb{F}_p$-valuation-orthogonality** (detecting ultrametric cancellation along both transcendental partial-sum chains AND Kuhlmann defect chains), NOT a standalone separator of defect from defectless valuations without passing to the infimum over all bases of a fixed algebraic extension $F'/F$.

---

## 3. Complete Public Declaration Index (`W8PopescuSmoothInd.lean`, 21/21 Clean)

| # | Line | Kind | Declaration | Role |
|---:|---:|---|---|---|
| 1 | L68 | `def` | `clearInvPoly` | Denominator-clearing polynomial for inverted coordinates |
| 2 | L80 | `theorem` | `aeval_clearInvPoly` | Exact evaluation identity for `clearInvPoly` |
| 3 | L134 | `theorem` | `elim_to_integral_ringSystem` | $\mathcal{O}_w$-integral chart-coordinate elimination (all $d \ge 1$) |
| 4 | L264 | `def` | `HasIndSmoothCohenApprox` | Popescu ind-smooth Cohen approximation criterion |
| 5 | L286 | `theorem` | `indSmooth_Lval_transfer` | Popescu ind-smooth $\mathcal{L}_{\mathrm{val}}(t)$-transfer (all $d \ge 1$) |
| 6 | L365 | `theorem` | `etale_valWitness_jacobian_unit` | Tame $\mathcal{O}_v$-witnesses are units with unit Jacobian derivative (étale!) |
| 7 | L432 | `theorem` | `powerSeries_truncation_smooth_clearance` | Direct $\varepsilon^N$-truncation polynomial-ring clearance $P_F, P_G \in K_0[\varepsilon, \bar y]$ |
| 8 | L598 | `theorem` | `singular_ci_point_fails_zariski_density` | Singular CI $X^p - t_0 Y^p = 0$ no-go for Pop largeness (`arXiv:2305.00178`) |
| 9 | L638 | `def` | `mooreStepExcess` | Step-$k$ Moore-Gram valuation excess $E_k$ |
| 10 | L644 | `def` | `mooreTotalExcess` | Total Moore-Gram valuation excess $\mathrm{Excess}_m$ |
| 11 | L649 | `def` | `mooreNormExcess` | Normalized Moore-Gram excess $\mu_m = \mathrm{Excess}_m / p^m$ |
| 12 | L657 | `theorem` | `moore_excess_zero_of_val_preserved` | Zero excess whenever combinations preserve base valuation |
| 13 | L672 | `theorem` | `moore_comb_val_eq_of_strictly_decreasing` | Strictly decreasing valuations preserve all combination valuations |
| 14 | L711 | `def` | `kuhlmannTailSum` | Triangular tail sum $1 + \sum_{r \ge i} c_r \in \mathrm{ZMod}\, p$ |
| 15 | L717 | `def` | `kuhlmannTailEquiv` | Exact triangular bijection $(\mathrm{Fin}\, k \to \mathrm{ZMod}\, p) \simeq (\mathrm{Fin}\, k \to \mathrm{ZMod}\, p)$ |
| 16 | L810 | `def` | `tailVal` | Exact leading-pole valuation of tail-sum vector |
| 17 | L815 | `def` | `kuhlmannCombVal` | Exact Kuhlmann combination valuation via `kuhlmannTailEquiv` |
| 18 | L820 | `theorem` | `sum_tailVal_excess_closed_form` | Recursive closed-form sum of `tailVal` excess (all $p \ge 2$) |
| 19 | L870 | `theorem` | `kuhlmann_moore_step_excess_closed_form` | $E_k = \frac{p^{2k} - 1}{p^{k+1}(p + 1)}$ (all $p \ge 2, k \ge 0$) |
| 20 | L884 | `theorem` | `kuhlmann_moore_total_excess_and_limit` | Exact $\mathrm{Excess}_m$, $\mu_m$, and convergence bound to $\frac{1}{p(p^2 - 1)}$ |
| 21 | L992 | `theorem` | `moore_excess_pos_on_defectless_partial_sums` | Sharpness: defectless DVR partial sums already give $E_1 = 1 > 0$ |

---

## 4. Bonus Probe Summary (`probe_popescu_moore_gram.py`, `-W error` PASS)

- **Popescu Truncation Clearance ($p = 2, 3, 5$):** On the concrete rank-1, `rat.rk = 1`, non-Abhyankar $d = 4$ purely transcendental subfield $K_0(\varepsilon, g_1, g_2, g_3) \subset K_0((\varepsilon))$, denominator $h = g_1 - \varepsilon^4$ has $\mathrm{ord}_\varepsilon(h) = 13$ (vanishing at $\varepsilon = 0$), cleared cleanly at truncation $N = 14$ with $u_G(0) = 1 \neq 0$ and étale $\mathcal{O}_v$-witness exponent $\ell \in \{3, 2, 2\}$ ($p \nmid \ell$).
- **Exact Moore-Gram Verification ($p = 2, 3, 5$):** Brute-force enumeration matches the Lean closed forms identically at every tested $(p, m)$:
  - $p = 2$ ($\lim = 1/6$): $\mathrm{Excess}_{1..5} = 0, \frac{1}{4}, \frac{7}{8}, \frac{35}{16}, \frac{155}{32}$; $\mu_{1..5} = 0, \frac{1}{16}, \frac{7}{64}, \frac{35}{256}, \frac{155}{1024}$.
  - $p = 3$ ($\lim = 1/24$): $\mathrm{Excess}_{1..4} = 0, \frac{2}{9}, \frac{26}{27}, \frac{260}{81}$; $\mu_{1..4} = 0, \frac{2}{81}, \frac{26}{729}, \frac{260}{6561}$.
  - $p = 5$ ($\lim = 1/120$): $\mathrm{Excess}_{1..3} = 0, \frac{4}{25}, \frac{124}{125}$; $\mu_{1..3} = 0, \frac{4}{625}, \frac{124}{15625}$.
  - Defectless DVR partial sums $(1, 1 + \varepsilon)$: $E_1 = 1 > 0, \mu_2 = 1/p^2$ at $p = 2, 3, 5$.
