#set document(
  title: "On the First-Order Theory of F_p((t)): Waves 1–3 Structural Cartography & Update Note (v2)",
  author: "Prepared for Mariana Vicaría",
)

#set page(
  paper: "us-letter",
  margin: (top: 0.78in, bottom: 0.78in, left: 0.85in, right: 0.85in),
  numbering: "1",
  number-align: center,
  header: context {
    if counter(page).get().first() > 1 [
      #set text(size: 8.3pt, fill: luma(100))
      #smallcaps[On the First-Order Theory of $FF_p ((t))$ --- Update Note (v2)]
      #h(1fr)
      #smallcaps[November 2026]
      #v(-4pt)
      #line(length: 100%, stroke: 0.4pt + luma(180))
    ]
  },
)

#set text(
  font: "New Computer Modern",
  size: 9.8pt,
  lang: "en",
)

#show math.equation: set text(font: "New Computer Modern Math", size: 9.8pt)
#set par(justify: true, leading: 0.60em, first-line-indent: 0pt, spacing: 0.62em)
#set heading(numbering: "1.1.")

// Mathematical shorthand macros
#let Fp = $FF_p$
#let Fq = $FF_q$
#let F2 = $FF_2$
#let F3 = $FF_3$
#let F4 = $FF_4$
#let Qp = $QQ_p$
#let Q2 = $QQ_2$
#let Zp = $ZZ_p$
#let Ocal = $cal(O)$
#let Acal = $cal(A)$
#let Ccal = $cal(C)$
#let Hcal = $cal(H)$
#let Ical = $cal(I)$
#let Rcal = $cal(R)$
#let Ucal = $cal(U)$
#let mfrak = $frak(m)$
#let wp = $℘$
#let varpi = $pi.alt$
#let perf = $sans("perf")$
#let hahn = $sans("Hahn")$
#let sing = $sans("sing")$
#let TP2 = $sans("TP")_2$
#let Stab = $op("Stab")$
#let Ann = $op("Ann")$
#let res = $op("res")$
#let Th = $op("Th")$
#let RV = $op("RV")$
#let Bal = $op("Bal")$
#let Heis = $op("Heis")$
#let equivT = $scripts(equiv)_T$
#let leT = $scripts(<=)_T$
#let Lval = $cal(L)_("val")$
#let Lring = $cal(L)_("ring")$
#let Loag = $cal(L)_("oag")$

// Clean clickable citations (always upright, even inside italic theorems)
#let c(k) = link(label("ref-" + k))[#text(style: "normal")[[#k]]]
#let cs(a, b) = [#link(label("ref-" + a))[#text(style: "normal")[[#a]]], #link(label("ref-" + b))[#text(style: "normal")[[#b]]]]

// Subtle verification badges (non-intrusive for pen-and-paper reading)
#let lv-raw = box[#text(size: 7.8pt, fill: rgb("#2d5a3c"), weight: "regular", style: "normal")[\[#smallcaps[Lean-verified]\]]]
#let pv-raw = box[#text(size: 7.8pt, fill: rgb("#4a5568"), weight: "regular", style: "normal")[\[#smallcaps[paper + comp.]\]]]
#let lv = [#h(0.3em)#lv-raw]
#let pv = [#h(0.3em)#pv-raw]

// Theorem counter reset per section
#let thm-counter = counter("thm")

#show heading.where(level: 1): it => {
  thm-counter.update(0)
  v(0.95em, weak: true)
  block(breakable: false)[
    #set text(size: 11.4pt, weight: "bold")
    #it
    #v(0.14em)
  ]
}

#show heading.where(level: 2): it => {
  v(0.72em, weak: true)
  block(breakable: false)[
    #set text(size: 10.1pt, weight: "bold")
    #it
    #v(0.10em)
  ]
}

// Theorem-like environments (kept intact across page breaks)
#let env-box(kind, title: none, tag: none, accent: rgb("#2b4c7e"), bg: rgb("#f7f9fc"), italic: true, breakable: false, body) = {
  thm-counter.step()
  block(
    width: 100%,
    inset: (left: 8.5pt, right: 8pt, top: 5.5pt, bottom: 5.5pt),
    stroke: (left: 2pt + accent),
    fill: bg,
    radius: (right: 2pt),
    breakable: breakable,
    above: 0.62em,
    below: 0.62em,
  )[
    #strong[#kind #context {
      let s = counter(heading).get().first()
      [#s.#thm-counter.display()]
    }]#if title != none [ (#title)]#strong[.]#if tag != none [#tag]
    #h(0.22em)
    #if italic { set text(style: "italic"); body } else { body }
  ]
}

#let theorem(title: none, tag: none, breakable: false, body) = env-box("Theorem", title: title, tag: tag, breakable: breakable, body)
#let proposition(title: none, tag: none, breakable: false, body) = env-box("Proposition", title: title, tag: tag, accent: rgb("#3b6064"), bg: rgb("#f7faf9"), breakable: breakable, body)
#let counterexample(title: none, tag: none, breakable: false, body) = env-box("Counterexample", title: title, tag: tag, accent: rgb("#8c2f39"), bg: rgb("#fdf7f7"), italic: false, breakable: breakable, body)
#let idea(title: "Idea / Mechanism", body) = {
  block(above: 0.25em, below: 0.62em, inset: (left: 8pt), breakable: true)[
    #emph[#title.]#h(0.3em)#body
  ]
}
#let caveat(title: "Scope caveat", body) = {
  block(above: 0.2em, below: 0.58em, inset: (left: 8pt), breakable: true)[
    #emph[#title.]#h(0.3em)#text(fill: luma(45))[#body]
  ]
}
#let openq(label-str, title, body) = {
  block(
    width: 100%,
    inset: (x: 9pt, y: 6pt),
    stroke: 0.7pt + rgb("#b07d2b"),
    fill: rgb("#fffcf5"),
    radius: 3pt,
    breakable: false,
    above: 0.58em,
    below: 0.58em,
  )[
    #text(weight: "bold", fill: rgb("#7c5310"))[#label-str --- #title.] #body
  ]
}

// ==================== TITLE BLOCK ====================
#align(center)[
  #text(size: 14.2pt, weight: "bold")[
    On the First-Order Theory of $Fp((t))$:\
    Waves 1--3 Structural Cartography & Update Note (v2)
  ]
  #v(0.22em)
  #text(size: 9.8pt, style: "italic", fill: luma(60))[
    Abelian Wild Ramification Tamed, the Non-Abelian Heisenberg & Ferocious REL Walls, and Three Errata to Note v1
  ]
  #v(0.30em)
  #text(size: 9.1pt)[
    Simplified Theorem-Focused Update for Mariana Vicaría #h(0.75em)$dot.c$#h(0.75em) 28 November 2026
  ]
]

#v(0.32em)

// ==================== EXECUTIVE SCORECARD ====================
#block(
  width: 100%,
  inset: (x: 10pt, y: 7pt),
  stroke: 0.7pt + rgb("#2b4c7e"),
  fill: rgb("#f7f9fc"),
  radius: 2.5pt,
  breakable: false,
)[
  *Honest Calibration & One-Sentence Thesis.*
  Neither $Th(Fp((t)))$ nor $Th(R_1)$ (equivalently $Th(Qp(p^(1\/p^oo)))$ and $Th(Fp((t))^(perf, and))$) has been proved decidable or undecidable; both overarching problems remain open. Across Waves 1--3, however, ten independent machine-checked theorems (plus exact computational probes) resolve every concrete follow-up question from Note v1 and your feedback, converging onto one sharp structural law:
  #v(0.28em)
  #align(center)[
    #block(width: 96%, inset: (x: 8pt, y: 4.5pt), fill: white, stroke: 0.5pt + rgb("#b8c8dc"), radius: 2pt)[
      #emph[Abelian wild ramification is tamed on both sides by Frobenius--Moore linearization; the genuine open wall of both $Th(R_1)$ and $Th(Fp((t)))$ begins sharply at *non-abelian wild #box[pro-$p$] inertia* (Heisenberg Massey products at $v = 1 - 1\/p$) and *#box[defect-$p$] ferocious REL*.]
    ]
  ]
  #v(0.22em)
  #set text(size: 9.1pt)
  *Convention:* We use *additive valuations $v$* throughout ($v(t) = 1$, $Ocal = \{v >= 0\}$, $mfrak = \{v > 0\}$, open ball $B^circle.small (x_0, r) = \{v(x - x_0) > r\}$). Results marked #smallcaps[Lean-verified] have complete, independently axiom-audited machine proofs; we omit routine proof mechanics in favor of clean statements, brief conceptual mechanisms, and honest scope boundaries.
]

#v(0.35em)

// Compact 10-result scorecard across Waves 1-3
#align(center)[
  #block(breakable: false)[
    #set text(size: 8.3pt)
    #table(
      columns: (3.0em, 5.8em, 1fr, auto),
      inset: (x: 4.5pt, y: 3.3pt),
      stroke: 0.35pt + luma(175),
      fill: (x, y) => if y == 0 { luma(236) } else if calc.odd(y) { none } else { luma(249) },
      align: (center, center, left, center),
      [*Wave*], [*Track*], [*Headline Result (Waves 1--3 Cumulative Cartography)*], [*Status*],
      [W1], [Pos-1], [Six-way tilting collapse to $R_1$; $exists forall$ separation $Theta'_("AS")$; complete $w$-defectlessness of $(N, w)$ & Hasse--Arf different floor refuting $"Wild"_1$], [#smallcaps[Lean] + #smallcaps[paper]],
      [W1], [Pos-2], [Exact coupled $W_1$ polynomial affine image on open balls over perfect $L$; sharp imperfect $F3((t))$ quadratic hypersurface], [#smallcaps[Lean-verified]],
      [W1], [Neg-A], [Universal $K^p$ kernel-sum collapse & $W_1$ Two-Scale Reciprocal-Linear Decoupling on $K^(p^6) without Ocal$], [#smallcaps[Lean-verified]],
      [W1], [Neg-B], [$Qp$ characteristic-independence litmus wall on $E_a$ (incl. $p=2,3$); periodic & all-$N$ Kummer spoof barriers], [#smallcaps[Lean-verified]],
      [W2], [Kill N2], [Unconditional Henselian $V_2, V_3$ surjectivity; zero-error #box[char-$2$] node-chart law $U in K^2 or a U in K^2$; all 4 N2 Closure Theorems], [#smallcaps[Lean-verified]],
      [W2], [Kill N1(a)], [Unit-invariant stratified-cone collapse on $R_(z^p)$; bilinear surjectivity; rigid-step shell identity & translation ($D >= 2$)], [#smallcaps[Lean-verified]],
      [W2], [Kill N1(b)], [Exact $W_2 (K)\/wp_2$ carry & $p^2$-cutoff; #box[$K^(p^2)$-lifted] $W_2$ Two-Scale Decoupling on $K^(p^(12))$ with universal margin $(3p^2 - 5p + 1)\/(2p^2) >= 3\/8$], [#smallcaps[Lean-verified]],
      [W3], [Pos P-W2], [Exact coupled $W_2$ polynomial #box[$ZZ\/p^2 ZZ$-coset] image over perfect $L$ via *Affine-Slope Automatic Demotion*; B. H. Neumann mixed Boolean decidability; imperfect $F2((t))$ failure], [#smallcaps[Lean-verified]],
      [W3], [Pos P1(ii)], [6-regime $R_1$ vs. $R_hahn$ classification; subcritical coupled affine survival in $R_1$; #box[degree-$4$] Moore #box[$F4$-ray] wall; *sharp Heisenberg transition at $v(c_2) = 1\/2$*], [#smallcaps[Lean-verified]],
      [W3], [Pos P2], [Coarsening Parity $k_w tilde.equiv Fp((t))$ for both $N$ and $H^*$; general #box[degree-$p$] ferocious derivative non-cancellation; *explicit REL counterexample*; Hahn $R_1$-invariance (Erratum 1)], [#smallcaps[Lean] + #smallcaps[paper]],
    )
  ]
]

// ==================== SECTION 1 ====================
= The Three Flagship Positive & Structural Theorems (Waves 1 & 3)

Let $K = Fp((t))$, $H = Fp(t)^h$, $P = K^perf$, $H^perf = Fp(t)^(h,perf)$, $L = hat(P)$, and $R_1 = Ocal_L \/ t Ocal_L = Fp[t^(1\/p^oo)] \/ (t)$. Recall from Note v1 (Jahnke--Kartas #c("JK25") §§4.4--5.1, Kartas #c("Kar24") Thm. A) the *Six-Way Turing Equivalence* collapsing the entire mixed- and equal-characteristic perfectoid program to the single countable chain ring $R_1$:
$ Th_(Lval)(Qp(p^(1\/p^oo))) equivT Th_(Lval)(Qp(zeta_(p^oo))) equivT Th_(Lval(t))(H^perf) equivT Th_(Lval(t))(P) equivT Th_(Lval(t))(L) equivT Th_(Lring)(R_1). $
Wave 3 pushed strictly past Wave 1 along all three positive corridors: length-$2$ Witt vectors over $L$, bounded coupled systems and non-abelian inertia inside $R_1$, and ferocious coarsening on $(N, w)$ vs. $(H^*, w)$.

== Exact Coupled $W_1$ and $W_2$ Polynomial Images Over Perfect $L$ --- And Sharp Imperfect Failures

Let $(L, v)$ be *any* perfect characteristic-$p$ field with a nontrivial rank-$1$ additive valuation satisfying $mfrak_L subset.eq wp_1 (L)$ (covering $P$, $L = hat(P)$, and tame Hahn fields simultaneously; completeness is not needed). Denote length-$2$ Witt vectors by $W_2 (L) = L times L$ with addition $(x_0, x_1) +_(W_2) (y_0, y_1) = (x_0 + y_0, x_1 + y_1 + S_1 (x_0, y_0))$, where $S_1 (X, Y) = -sum_(k=1)^(p-1) (1\/p binom(p, k) mod p) X^k Y^(p-k)$, Verschiebung $V(a) = (0, a)$, Frobenius $F(x_0, x_1) = (x_0^p, x_1^p)$, and Artin--Schreier--Witt operator $wp_2 = F - op("id")$. Modulo $wp_2 (W_2 (L))$, $W_2 (L) \/ wp_2 (W_2 (L))$ is a $ZZ\/p^2 ZZ$-module fitting into the short exact sequence $0 -> L\/wp_1 (L) -> W_2 (L)\/wp_2 (W_2 (L)) -> L\/wp_1 (L) -> 0$ (via $V$ and first-coordinate projection $pi_1$).

For $W_1, dots, W_m in W_2 (L[X])$ and an open ball $B^circle.small (x_0, r) subset.eq L$, a linear combination $c in (ZZ\/p^2 ZZ)^m$ lies in the *$W_2$-collapsed submodule* $V^((2))(x_0, r) <= (ZZ\/p^2 ZZ)^m$ iff both the $W_1$-reduced first coordinate and the shifted secondary Verschiebung polynomial of $sum c_i W_i (x_0 + delta)$ collapse into $mfrak_L$ on $v(delta) > r$ (analogously $V^((1))(x_0, r) <= Fp^m$ for $W_1$).

#theorem(title: "Exact Coupled " + $W_1$ + " & " + $W_2$ + " Polynomial Images Over Perfect " + $L$, tag: lv)[
  For every prime $p$, every $m >= 1$, every $m$-tuple of polynomial Witt rows $W_i (X) = (f_i (X), g_i (X)) in W_2 (L[X])$, and every open ball $B^circle.small (x_0, r) subset.eq L$:
  + *Exact $ZZ\/p^2 ZZ$-Submodule Coset Image (extending $W_1$):* The joint image of $(W_1, dots, W_m)$ on $B^circle.small (x_0, r)$ in $(W_2 (L)\/wp_2 (W_2 (L)))^m$ is *precisely* the coset cut out by $V^((2))(x_0, r)$:
    $ (exists x in B^circle.small (x_0, r), med forall i, med W_i (x) scripts(equiv)_2 xi_i) <==> forall c in V^((2))(x_0, r), med sum_(i=1)^m c_i [W_i (x_0)]_2 = sum_(i=1)^m c_i [xi_i]_2. $
    In particular, at $W_1$ the joint image is an exact affine $Fp$-subspace, and when $V^((2))(x_0, r) = 0$ the evaluation map surjects onto all of $(W_2 (L)\/wp_2 (W_2 (L)))^m$ with zero nonlinear or Massey obstruction.
  + *Single-Row $W_2$-Trichotomy & Shifted Critical Radius:* For $m = 1$, the image on $B^circle.small (x_0, r)$ is full ($r < rho_1$), the exact Verschiebung fiber coset $[W(x_0)]_2 + V(L\/wp_1 (L))$ ($rho_1 <= r < rho_2$), or a singleton ($r >= rho_2$). For $(a_0 + a_1 X, 0)$ with $v(a_0) < 0$, the carry $-S_1 (a_0, a_1 X)$ strictly shifts $rho_2 = -v(a_1) + (p-1)(-v(a_0)) > rho_1 = -v(a_1)$.
  + *Full Mixed Positive/Negative Boolean Decidability:* Whenever $L\/wp_1 (L)$ is infinite (sharp: false over tame Hahn fields where $|L\/wp_1 (L)| = p$), *B. H. Neumann's Lemma* #c("Neu54") implies that a finite conjunction of positive $W_2$-equations and negated $W_2$-inequalities on $B^circle.small (x_0, r)$ is solvable iff the positive system is solvable and no single negated clause holds identically on its coset.
]

#idea[
  Smith Normal Form splits $(ZZ\/p^2 ZZ)^m$ over $V^((2))(x_0, r)$ into collapsed, $V$-pure ($b$ rows), and free ($d$ rows) blocks whose combined $(d+b)$-tuple is jointly $W_1$-non-resonant. Inducting bottom-up on #box[$ZZ\/p^2 ZZ$-length] $2d + b$: solving the minimal lexicographic block at valuation $tau_1 - epsilon'$ freezes its first coordinates and *demotes* its free rows into $V$-pure secondary rows. Crucially, *Affine-Slope Automatic Demotion* guarantees zero cancellation: the dominant Witt carry $-S_1$ contributes a linear coefficient whose valuation slope in $-epsilon'$ is the *integer* $p K_1 - 1$, whereas every competing reduced monomial $(m, e)$ ($p divides.not m$) has slope $m\/p^e - 1$, which can *never* equal $p K_1 - 1$ (else $m = p^(e+1) K_1$, contradicting $p divides.not m$)!
]

#counterexample(title: "Sharp Imperfect Failures at Both " + $W_1$ + " and " + $W_2$, tag: lv)[
  Perfection is strictly essential on both levels:
  + *Length $1$ ($F3((t))$):* $(X, X^2)$ on $B^circle.small (t^(-2), -2)$ cuts out the non-affine quadratic hypersurface $psi_(-2)(beta) = psi_(-1)(alpha)^2 + 2 alpha_0 mod 3$ (and $(t^(-5) X, t^(-7) X^3)$ on $B^circle.small (t, 1)$ over $F2((t))$ has truncated image size $12$, not a power of $2$ #pv).
  + *Length $2$ ($F2((t))$, already at $m = 1$ linear!):* For $(t^(-2) X, 0)$ on $B^circle.small (0, 0) = mfrak$, the $W_1$-image hits all poles $t^(-1)$, yet the entire fiber over $pi_1 = 0$ in $W_2 (F2((t)))\/wp_2$ collapses to $0$: in particular $[(0, 1)]_2$ is *never hit* (whereas over perfect $L$, $(t^(-2) X, 0)$ surjects onto all of $W_2 (L)\/wp_2$, with $x = t + t^(3\/2)$ already hitting a nontrivial $V$-class).
]

== The 5-Layer $exists forall$ Phase Diagram of $R_1$ vs. $R_hahn$ & the Non-Abelian Heisenberg Transition

To probe $Th_(Lring)(R_1)$ directly against its decidable tame twin $R_hahn = Ocal_(Fp((t^(ZZ[1\/p])))) \/ t Ocal$ (Kuhlmann #c("Kuh16")), we mapped the exact $exists forall$ boundary of single-row, coupled, higher-degree Moore, and nested Artin--Schreier equations inside $R_1$. Write $Acal_beta (z) := z^p - beta z mod t$.

#theorem(title: "Six-Regime Law, Subcritical Coupled Survival, and Higher-Degree Moore Wall in " + $R_1$, tag: lv)[
  + *Complete 6-Regime Single-Row Classification:* Writing nonzero $beta = u_0 t^alpha tilde(u)$ ($u_0 in Fp^times$, $tilde(u) in 1 + mfrak_(R_1)$) and removing $tilde(u)$ via constructive Hensel #box[$(p-1)$-th] roots, set $B := alpha\/(p-1)$, $E := p B$:
    - *Zero ($beta = 0$) & Supercritical ($alpha > 1 - 1\/p$):* Surjective ($dim = 0$) in both $R_1$ and $R_hahn$.
    - *Unit ($alpha = 0$):* Identical codimension $<= 1$ in both ($tilde(c)_0 = 0$ if $u_0 = 1$).
    - *Critical ($alpha = 1 - 1\/p$), Subcritical non-$ZZ[1\/p]$ ($B in.not ZZ[1\/p]$, e.g. $p=3, alpha=1\/3, B=1\/6$), and Subcritical $ZZ[1\/p]$ ($0 < B < 1\/p$):* $dim_(Fp)(R_hahn \/ Acal_beta) <= 1$, whereas $dim_(Fp)(R_1 \/ Acal_beta) = oo$, cut out precisely by the twisted ray invariants $Psi_(u_0, delta_0)^((E))(tilde(c)) = sum_(k >= 0) u_0^(-k) tilde(c)_(E - delta_0\/p^k) = 0$ ($delta_0 in (B, E]$) together with the threshold digit $tilde(c)_E = 0$ whenever $E < 1$ and $u_0 = 1$. Across the critical shell $v(varpi) = 1\/p$,
      $ (exists z in R_1, med z^p - varpi^(p-1) z equiv 1 mod t) <==> varpi^(-1) in wp(L) + Ocal_L $
      (so $varpi_1 = t^(1\/2)$ fails while $varpi_2 = t^(1\/2) + t^(3\/4)$ is solved by $z = 1 + t^(1\/4)$), and $Theta''_("AS") equiv exists beta, forall z, (beta^p = 0 and z^p - beta z != 1)$ separates $R_1$ from $R_hahn$, witnessed in $R_1$ by any monomial $beta = t^alpha$ with $alpha in [1\/p, 1 - 1\/p] inter ZZ[1\/p]$ (while failing in $R_hahn$ for every $beta$ with $beta^p = 0$).
  + *Positive Survival of Coupled Valuation-Bounded AS Over $L$ and $R_1$:* For any $B_i >= 0$, bounding $v(y_i) >= -B_i$ in $wp(y_i) = f_i (x) - alpha_i$ over $L$ is redundant once $v(f_i (x) - alpha_i) >= -p B_i$. For *any* fixed subcritical $0 < v(varpi_i) < 1\/p$ and *any* integral polynomials $g_1, dots, g_m in Ocal_L [X]$ (linear or nonlinear!), the canonical transfer $z^p - varpi_i^(p-1) z equiv g_i (x) - c_i mod t <==> varpi_i^(-p)(g_i (x) - c_i) in wp(L)$ transports Theorem 1.1 verbatim into $R_1$: on every open ball in $Ocal_L$, the joint image in $product (R_1 \/ Acal_(varpi_i^(p-1)))$ is an *exact affine $Fp$-subspace* (and on all of $R_1$ a union of $<= p$ affine subspaces, decidable for all Boolean combinations via B. H. Neumann). *(Finite-layer non-affineness, e.g. $|op("Im")| = 24$ in $R_1^((2))$ at $p=3$, stabilizes immediately to $81 = 3^4$ one layer deeper in $R_1^((3))$ #pv.)*
  + *Higher-Degree Moore Wall:* Every degree-$p^n$ Moore polynomial $z^(p^n) + sum_(k < n) beta_k z^(p^k) equiv c mod t$ is unconditionally surjective on $R_1$ once $v(beta_k) > 1 - p^(-(n-k))$. At the irreducible double-critical degree-$4$ equation $z^4 + t^(1\/2) z^2 + t^(3\/4) z equiv c mod t$ over $F2$, solvability in $R_1$ is governed by a *3-periodic $F4$-valued ray invariant* ($S_0 = S_1 = S_2$ on every primitive ray $delta_0 in (1\/2, 1]$, codimension $2$ per ray), while $c = 1$ fails in $R_1$ yet has the explicit period-$3$ Fibonacci Hahn root $sum_(k >= 2, thin k equiv.not 1 mod 3) t^(1\/4 - 2^(-k))$ in $R_hahn$.
]

Most strikingly, feeding the Artin--Schreier root of Row 1 *multiplicatively* into Row 2 exposes the simplest non-abelian wild-inertia phase transition inside $R_1$:

#theorem(title: "Sharp 2-Step Nested Heisenberg Phase Transition in " + $R_1$, tag: lv)[
  Consider the #box[$2$-step] nested critical system over $R_1$ at $p = 2$:
  $ z_1^2 + t^(1\/2) z_1 equiv c_1 mod t, wide z_2^2 + t^(1\/2) z_2 equiv z_1 c_2 mod t. $
  Because the critical kernel is *exactly* $ker(Acal_(t^(1-1\/p))) = mfrak_(R_1)^(1\/p)$, there is a razor-sharp phase transition at $v(c_2) = 1\/2$:
  + *Shallow Regime ($0 <= v(c_2) < 1\/2$):* Complete collapse! For every $c_2 = t^gamma u$ ($0 <= gamma < 1\/2$) and every Row-1-solvable $c_1$, shifting $z_1 |-> z_1 + h$ ($h in mfrak_(R_1)^(1\/2)$) annihilates every Row-2 ray invariant simultaneously, making the system unconditionally solvable in $R_1$.
  + *Deep Regime ($v(c_2) >= 1\/2$):* For every $h in mfrak_(R_1)^(1\/2)$, $h c_2 equiv 0 mod t$, so $z_1 c_2 mod t$ is *canonically independent of the Row-1 root $z_1$*. At $c_2 = t^(1\/2) + t^(3\/4)$ (solvable alone!), $c_1 = 1 + t^(1\/2)$ is jointly solvable ($z_1 = 1, z_2 = t^(1\/4)$), whereas $c'_1 = t^(1\/4) + t^(5\/8)$ is solvable alone ($z_1 = t^(1\/8)$) yet has *no* joint solution in $R_1^2$ (bilinear Massey-product obstruction on ray $delta_0 = 3\/4$), while *admitting* a joint solution in $R_hahn^2$.
]

#idea[
  Theorem 1.3(2) shows that fixed-scale unnested abelian AS systems stay completely affine/Presburger inside $R_1$ (inducing only linear valuation cuts). By contrast, Theorems 1.3(3) and 1.4 show that no abelian/additive axiom scheme can capture $Th_(exists forall)(R_1)$ relative to $R_hahn$: deep nested Heisenberg towers generate genuine non-abelian Massey-product obstructions right alongside $R_1$'s $TP2$ comb.
]

== Ferocious Coarsening Parity $(N, w)$ vs. $(H^*, w)$, the REL Counterexample, & Mariana's Point 1

Your key observation after Note v1 turned our coarsening study into a direct, non-circular test of $Fp(t)^h equiv Fp((t))$: because $Fp[t]_((t))$ is excellent, $H = Fp(t)^h$ is completely defectless, and any $aleph_1$-saturated $H^* succ Fp(t)^h$ has coarsened residue field $k_w (H^*) = Fp((t))$ *literally*---identical to $k_w (N)$ for $N succ Fp((t))$. Thus a "Ferocious AKE principle" for $(N, w)$ would *not* be circular: it would immediately settle $Fp(t)^h equiv Fp((t))$, while any separator refutes it!

#theorem(title: "Coarsening Parity, Cartier Compatibility, & General Degree-" + $p$ + " Ferocity", tag: lv)[
  Let $(M, v)$ be any characteristic-$p$ Henselian valued field with maximal uniformizer $t$, $ZZ$-group $Gamma_v$, residue field $Fp$, and countable $t$-adic digit realization (capturing *both* nonstandard $N succ Fp((t))$ and $aleph_1$-saturated $H^* succ Fp(t)^h$), and set $w := v \/ ZZ v(t)$.
  + *Exact Coarsening Parity:* $(M, w)$ is Henselian, has completely divisible value group $Gamma_w = Gamma_v \/ ZZ v(t)$, satisfies $Ocal_w = Ocal_v [1\/t]$ and $mfrak_w = inter.big_(m >= 1) t^m Ocal_v$, and admits canonical ring isomorphisms $Ocal_v \/ (mfrak_w inter Ocal_v) tilde.equiv Fp[[t]]$ and $k_w tilde.equiv Fp((t))$ sending $res_w (t) |-> t$. Both $(N, w)$ and $(H^*, w)$ are completely $w$-defectless ($d_w = e_w = 1$) #pv.
  + *Cartier $lambda$-Orthogonality & Coefficient Fields:* Cartier coordinates $x = sum_(j=0)^(p-1) lambda_j (x)^p t^j$ satisfy $v(x) = min_j (p v(lambda_j (x)) + j)$, preserve $Ocal_v, Ocal_w, mfrak_w$, and commute with $res_w$. Although naive $mfrak_w$-adic Cohen lifting fails in $H^*$ ($mfrak_w^(p^n) = mfrak_w != 0$) and $Fp((t))\/Fp(t)$ has no separating transcendence basis, *Artin--Greenberg existential closure* #cs("Gre66", "Art69") lifts $Fp((t))$ into a $lambda$-closed coefficient field $sigma(Fp((t))) subset Ocal_(H^*, w)$ in any $(2^(aleph_0))^+$-saturated $H^*$ #pv, while every coefficient field mapping onto $k_w$ is automatically *relatively algebraically closed*.
  + *General Degree-$p$ Ferocious Derivative Non-Cancellation:* Every monic $f(Z) = Z^p + sum_(j=1)^(p-1) a_j Z^j - c in Ocal_w [Z]$ with $a_j in mfrak_w$ and $overline(c) in.not k_w^p$ is irreducible over $M$ (direct valuation Gauss lemma, no UFD needed). After a single $lambda_0$-shift making $v(c) in.not p Gamma_M$ (which preserves $a_j in mfrak_w$), any root $theta$ satisfies $p v_E (theta) = v(c)$, forcing all $p-1$ derivative summands $j a_j theta^(j-1)$ into *pairwise distinct cosets of $Gamma_M$* with *zero cancellation*:
    $ v_E (f' (theta)) = min_(1 <= j < p) (v(a_j) + (j - 1) v_E (theta)), wide w_E (f' (theta)) = min_(1 <= j < p) w(a_j) > 0. $
]

Note that neither $(N, w)$, nor $(H^*, w)$, nor even the Hahn field $Fp((t))((s^QQ))$ is *separably tame* in the sense of Kuhlmann--Pal #c("KP16") (which requires perfect $k_w$). Why can't we run a Kuhlmann-style Relative Embedding Lemma (REL) back-and-forth between $(N, w)$ and $(H^*, w)$ preserving $lambda$-closure? Beyond infinite Cartier-tree closure (where algebraic elements of $Fp(t)^h$ have finite-dimensional Christol orbit while transcendental $Fp((t))$ series have unbounded rank #pv), *naive REL fails outright because subfield defect disappears ambiguously into ferocity*:

#counterexample(title: "Explicit Ultraproduct Counterexample to Naive Ferocious REL & " + $forall exists$ + " Barrier")[
  + *Failure of Naive $lambda$-Closed REL* (#lv-raw finite-level arithmetic; #pv-raw ultraproduct): In a nonprincipal ultrapower $N = Fp((t))_Ucal$, consider the three elements (with $m = floor(n\/3)$)
    $ a_1^* := ((t^(-p) - t^(-1))^(p^n))_Ucal, quad a_2^* := (t^(-p^(n+1)))_Ucal, quad a_3^* := (t^(-p^(n+1)) + (t^(-1 - p^m))^(p^m))_Ucal, $
    together with their #box[$p^k$-th] roots $r_(i,k)^*$. All three have identical valuation, vanishing $j >= 1$ Cartier coordinates, and #box[$p^k$-root] ratios $r_(i,k)^* \/ r_(2,k)^* in 1 + mfrak_(N, w)$ for every fixed $k in NN$. Thus their Henselizations $F_1^((i)) := Fp((t))(r_(i,0)^*, r_(i,1)^*, dots)^h subset N$ are *pairwise isomorphic Henselian, #box[$lambda$-closed], #box[$p$-divisible-$Gamma_w$] valued subfields* with $k_w = Fp((t))$---yet their identical #box[defect-$p$] equation $Y^p - Y = a_i^*$ disappears inside $N$ in all *three* incompatible ways: *splitting* ($a_1^* in wp(N)$ via $z^* = (t^(-p^n))_Ucal$), *$w$-unramified* ($a_2^* equiv t^(-1) in.not wp(N)$), and *$w$-ferocious* ($a_3^* equiv t^(-1) + t^(-1-p^m)$)! Hence any valid Ferocious AKE back-and-forth must preserve *$v$-defectlessness + $lambda$-closure simultaneously*, directly meeting positive-characteristic local uniformization.
  + *Sharp $forall exists$ Separator Barrier for $Fp(t)^h$ vs. $Fp((t))$* (#lv-raw + #pv-raw): By Artin--Greenberg existential closure $Fp(t)^h scripts(prec)_exists Fp((t))$ (matching Anscombe--Fehm #c("AF16") on $Th_exists$ and Anscombe--Koenigsmann #c("AK14") for $emptyset$-definability of $Ocal$), every $forall exists$ sentence true in $Fp((t))$ holds automatically in $Fp(t)^h$. Any $forall exists$ separator must therefore hold on $Fp(t)^h$ and fail on a nonempty subset of $Fp((t))$ with *empty valuation interior*---unconditionally eliminating all Artin--Schreier predicates (proved valuation-clopen in Lean), Cartier-AS, ferocious irreducibility, and proper/projective witnesses (by compactness). Moreover, for any closed matrix, witnesses along $y_n -> y_0$ must have *unbounded pole depth* $v(arrow(x)_n) -> -oo$.
]

#block(breakable: false)[
  Finally, the exact same Hahn valuation machinery cleanly settles *your Point 1 ($L^("eq")$ vs. $R_1^("eq")$)* from Note v1:
  #theorem(title: "Hahn Truncation-Ring Invariance --- Resolving Point 1 (" + $L^("eq")$ + " vs. " + $R_1^("eq")$ + ")", tag: lv)[
    For *any* valued field $(L, v)$ with $0 < v(t) < oo$ and *any* linearly ordered abelian group $G$, the Hahn series field $L((s^G))$ with composite lexicographic valuation $v^* = v compose v_s$ satisfies $Ocal_(v^*) \/ t Ocal_(v^*) tilde.equiv Ocal_v \/ t Ocal_v$, while every $g > 0$ in $G$ produces a strictly new coarse Archimedean class ($v^*(s^g) > v^*(a)$ for all $a in L^times$). Consequently, taking $L = Fp((t))^(perf, and)$ and $G = QQ^((kappa))$ gives $(L, v_t, t) prec (L((s^(QQ^((kappa))))), v^*, t)$ by Jahnke--Kartas AKE #c("JK25") (§§4.4--5.1) with *unchanged countable $R_1$* while $|Gamma|, |L\/Ocal_L|, |RV|, |Bal| >= kappa$: hence *none of $Gamma, L\/Ocal_L, RV, Bal$ is internal to $R_1$ inside $L^("eq")$* #pv.
  ]
]

// ==================== SECTION 2 ====================
= Complete Closure of Wave-1 Negative Frontiers: The Wave-2 Triple Kill

In Note v1, three concrete Negative-Track corridors remained standing on imperfect $K = Fp((t))$: length-$2$ Witt vectors *N1(b)*, scale-locked nonlinear AS *N1(a)*, and infinite-dimensional characteristic-$p$ Tate descent *N2*. Following your three mid-flight stress-tests (giant Witt carry $S_1 (w_0, eta)$, rigid-step $v(delta) = v(y) + 1$, and Weierstrass-coordinate coupling on $E_a$), Wave 2 *closed all three corridors* against the four benchmark spoofs (non-$p$-power $t^(-m)$, AS-equivalent $(t^(-1)+wp(t^(-d)))^(p^k)$, $K^p$-unit twists $(1+c t^(p^r))t^(-p^n)$, and multi-digit Frobenius iterates $(t^(-p)+t^(-1))^(p^k)$).

== Frontier N1(b) Decisive Kill: Length-$2$ Artin--Schreier--Witt $W_2 (K)\/wp_2 (W_2 (K))$

You specifically asked whether the giant Witt carry $S_1 (w_0, eta^((1)))$ breaks Wave 1's two-scale reciprocal-linear decoupling when lifted from $W_1 (K)\/wp_1$ to $W_2 (K)\/wp_2$. Genuine new structure *does* appear: unlike $R_y^((1))$, the $W_2$-kernel $R_y^((2)) := \{u in mfrak : (u y, 0) in wp_2 (W_2 (K))\}$ is lift-sensitive, non-additive, and has non-subring stabilizer (all verified in Lean at $p=2$), and in exact bitmask $F2((t))$ computations $S_1 (w_0, eta^((1)))$ indeed injects giant poles of depth up to 188,160 #pv! Nevertheless, lifting *both* $w_0$ and $eta^((1))$ into $K^(p^2)$ at a single adjusted scale defeats $W_2$ across all primes:

#theorem(title: "Length-2 Witt Collapse & " + $W_2$ + " Two-Scale Decoupling on " + $K^(p^(12))$, tag: lv)[
  + *$p^2$-Cutoff & Universal $K^(p^2)$ Sum Collapse:* For every $y in K$ with $v(y) = -M < 0$ and $p^2 divides.not M$, $(y, 0) in.not wp_2 (W_2 (K))$; for $y = y_0^(p^2), z = z_0^(p^2) in K^(p^2) without Ocal$ with $v(z) < v(y) = -p^2 m_0$, the projected kernel sum $(R_y^((2)) + R_z^((2))) mod mfrak^(p^2 m_0 + 1)$ collapses uniformly to an explicit $(p, m_0)$-only-dependent subset of $K^(p^2) mod mfrak^(p^2 m_0 + 1)$ (independent of $v(z)$ and of all unit/higher digits of $y_0, z_0$).
  + *Decisive Kill of All 4 Linear + Reciprocal $W_2$ Equations (All Primes $p >= 2$):* Let $y in K^(p^(12)) without Ocal$ and fix any inner conductor bound $B >= 0$. There exists an outer commitment $u in K^(p^8)$ of depth $U = p^8 d_u$ such that for *any* four $W_2$-targets $beta_1, dots, beta_4$ of depth $<= B$, there exists $w = w_0 + eta^((1)) + eta^((2)) in K$ ($v(w) < v(u)$) solving *all four coupled length-$2$ Witt equations simultaneously*:
    $ [(w, 0)]_2 = [beta_1]_2, quad [(y w, 0)]_2 = [beta_2]_2, quad [(u^2 w^(-1), 0)]_2 = [beta_3]_2, quad [(y u^2 w^(-1), 0)]_2 = [beta_4]_2. $
]

#idea[
  Choose $w_0 = zeta^(-p^2)$ at adjusted inner scale $alpha = 2 - 1\/(2p)$ ($W approx alpha U$), and pick $eta^((1)) = eta_s^(p^2) in K^(p^2)$ solving the first-coordinate linear rows. Because $w_0 + eta^((1)) in K^(p^2)$, Frobenius invariance $[F^2 (x)]_2 = [x]_2$ collapses the Swan conductor of the giant carry $S_1 (w_0, eta^((1)))$ by a factor of $p^2$! A single positive-valuation linear perturbation $eta^((2))$ then kills the secondary residual via a length-$2$ Moore system without disturbing the nonlinear reciprocal equations $u^2 w^(-1), y u^2 w^(-1)$, with exact normalized valuation margin $(3 p^2 - 5 p + 1)\/(2 p^2) >= 3\/8 > 0$ for every prime $p >= 2$ (verified to exact zero in Python for depth-188,160 carries).
]

#caveat[
  In Theorem 2.1(2), the inner bound $B$ is fixed before choosing outer $u$. For shifted collision-zone coordinates $(w - u, u - u^2 w^(-1))$, the exact perturbation lemma still defeats all 8 classes at $p = 2$ on paper ($N_2 = 5$, margin $17\/16 > 1$), whereas for odd $p >= 3$ shifted coordinates produce cross-terms outside the simple zero-perturbation lemma.
]

== Frontier N1(a) Clean Kill: Scale-Locked Nonlinear Imperfect Artin--Schreier

You also proposed a sharp rigid-step probe directly targeting Counterexample 1.2(1): fix $y$ of pole depth $M$, force $v(delta) = v(y) + 1 = 1 - M$ (blocking $K^(p^N)$ descent!), and test cross-terms $([delta], [(y + delta)^d - y^d])$ across spoofs. Both this rigid-step probe and nonlinear maps on the locked zero-kernel $R_(z^p)$ collapse cleanly:

#theorem(title: "Rigid-Step Invariance & Stratified-Cone Collapse on " + $R_(z^p)$, tag: lv)[
  + *Answer to Rigid-Step Perturbation ($v(delta) = 1 - M$):* Whenever $v(y_2 - y_1) >= D - M$ with $D >= 2$ (covering all Spoof 2, all Spoof 3 with $r >= 1$, and all Spoof 4 with $n >= 1$), the ultrametric shell $\{x : v(x - y_i) = 1 - M\}$ is *literally identical* for $y_1$ and $y_2$; the joint image $\{([delta], [(y_2 + delta)^d - y_2^d])\}$ equals that of $y_1$ translated by the fixed constant vector $([y_1 - y_2], [y_1^d - y_2^d])$ (leaving all bounded-pole slices $B <= M$ invariant #pv); and whenever $p divides M$, all rigid-step zero-fibers ($delta$, $y delta$, $(y+delta)^2 - y^2$ for $p >= 3$, $(y+delta)^3 - y^3$ for $p = 2$) are *identically empty*.
  + *Unit-Invariant Stratified-Cone Classification:* For every $y = z^p in K^p without Ocal$ ($v(z) = -m$) and every polynomial $g(u) = c_d u^d + dots in Ocal[u]$ with $c_d in Ocal^times$ and $p divides.not d$, the nonlinear image $\{[g(u) y] : u in R_y\}$ is *precisely* an explicit stratified cone determined solely by $(p, d, m, c_d mod mfrak)$---completely invariant under multiplying $z$ by arbitrary units (killing Spoofs 3 and 4 identically!) and independent of all higher terms of $g$. Moreover, the bilinear pairing $(u, v) |-> [u v z^p]$ on $R_(z^p)^2$ surjects onto the entire linear ray box, and $R_(z^p) inter R_(z^(2p))$ descends one Frobenius layer ($p >= 3$).
  + *Sharpness:* Outside $K^p$, $y_("bad") = (1+t) t^(-12) in.not K^3$ breaks the cone at $psi_(-5)(u^2 y_("bad")) = 2 != 0$.
]

#idea[
  Splitting $u = u_0^p + r in R_(z^p)$ forces $v(r) >= (p-1)m + 1$, which linearizes $(u_0^p + r)^j z^p$ modulo $mfrak$ into a strictly lower-triangular digit operator with nonzero diagonal $d c_d u_(0,a)^(d-1) c_0$, leaving the final digit $u_(0,m)$ free to clear the constant term.
]

#caveat[
  Theorem 2.2(2) requires $p divides.not d$ (excluding leading terms like $u^2 + u^3$ at $p = 2$ where $u^2 z^2 equiv u z mod wp$ has zero derivative), and simultaneous multi-degree slices $([u^2 y], [u^3 y])$ can distinguish spoofs if one coordinate is left *unbounded* at moving depth $Theta(m)$ (while collapsing identically whenever both coordinates have fixed constant bound $B << m$).
]

== Frontier N2 Strong Kill: Characteristic-$p$ Tate Descent on $E_a$

To escape Wave 1's $Qp$ litmus wall on $E_a : y^2 + x y = x^3 + a$ ($v(a) = n > 0$), Wave 2 attacked the genuinely characteristic-$p$, infinite-dimensional descent quotient $E_a (K)\/[p^k] E_a (K) tilde.equiv K^times \/ chevron.l (K^times)^(p^k), q(a) chevron.r$ coupled with $K\/wp(K)$:

#theorem(title: "Unconditional " + $V_2, V_3$ + " Surjectivity, Exact Char-2 Node-Chart Law, & Four N2 Closure Theorems", tag: lv)[
  + *All-Prime Frobenius & Unconditional Henselian $V_2, V_3$ Surjectivity:* Pure-field characterizations determine the exact image of $F_p : E_a (K) -> E_(a^p)(K)$ for every prime $p$; over any Henselian valued field of characteristic $2$ or $3$, Verschiebung $V_2 : E_(a^2)(K) -> E_a (K)$ and $V_3 : E_(a^3)(K) -> E_a (K)$ are *unconditionally surjective across every stratum* (including singular midpoint $v(U) = n\/2$, $2$-torsion, and $E_a^0$).
  + *Zero-Error Characteristic-$2$ Node-Chart Descent Law:* On the entire singular tube $E_a^sing (K) tilde.equiv \{U in mfrak : v(U) < n\}$,
    $ P in [2] E_a (K) <==> U(P) in K^2 or a U(P) in K^2, $
    with *zero error term and zero Tate series*!
  + *Four N2 Closure Theorems:* Across all primes $p$ and all $k >= 1$, the infinite-dimensional formal-group quotient $(1+mfrak)\/(1+mfrak)^(p^k)$ is *completely uniform in $a$*, while the $a$-dependent kernel $chevron.l q(a) chevron.r$ is blind to every modulus coprime to $p$: divisible vs. non-divisible pairs $(b_1 = J(t^(q r)), b_2 = J(t^(q r + p^k)))$ ($p divides.not q$) have literally indistinguishable $p^k$-descent and node-chart Artin--Schreier images, and the char-$2$ descent-AS annihilator ideal depends solely on $floor(n\/2) + 1$ (pure Presburger!).
]

#idea[
  Because $V_2$ and $V_3$ are unconditionally surjective on $E_a (K)$, $[p] E_a (K) = V_p (F_p (E_a (K)))$ depends only on $F_p$-images (pure $p$-th powers!) and the rank-$1$ cyclic quotient $ZZ\/gcd(p^k, n) ZZ$, which carries zero prime-to-$p$ divisibility information.
]

#caveat(title: "Direct answer to your Weierstrass-coordinate coupling caveat")[
  Against same-valuation Kummer spoofs $b_1 = t^n$ vs. $b_2 = t^n w^2$ ($w = 1 + t^r$), the criterion $U in K^2 or b_i U in K^2$ is literally identical on the same tube while $v(x(P_(b_2)(u)) - x(P_(b_1)(u))) > 2r$, uniformly defeating every fixed-depth Weierstrass probe. Against distinct-valuation pairs $(t^(q r), t^(q r + 2^k))$, raw Weierstrass $x(P) = U + b_i\/U$ *does* differ near the midpoint $v(u) approx m_1\/2$ (and similarly higher $[4]E_a$ / char-$3$ $[3]E_a$ exhibit principal-unit deviations in raw $U$)---yet because $x(P) = U + b\/U$ and those deviations are explicit *fixed-degree algebraic functions of $(b, U)$* with no $n$-unbounded elliptic iteration, coupling them with AS simply lands back inside the pure-field N1 regime already sealed off by Theorems 2.1--2.2!
]

// ==================== SECTION 3 ====================
= Three Corrections to Note v1 (Errata Summary)

We are grateful for the three sharp catches you flagged in Note v1; each is now cleanly resolved and incorporated above:

#block(
  width: 100%,
  inset: (x: 9.5pt, y: 6.5pt),
  stroke: 0.6pt + rgb("#8c2f39"),
  fill: rgb("#fdf9f9"),
  radius: 2.5pt,
  breakable: false,
)[
  + *Erratum 1 --- $L^("eq")$ vs. $R_1^("eq")$ (Note v1 Prop. 1.7(3)):* Note v1 overstated that countable ball-internality puts a hypothetical countable copy $K_0 equiv Fp((t))$ inside $R_1^("eq")$ rather than $L^("eq")$. *Correction:* By Theorem 1.7 ($L prec L((s^(QQ^((kappa)))))$ with unchanged countable $R_1$), *none* of $Gamma, L\/Ocal_L, RV, Bal$ is internal to $R_1$ inside $L^("eq")$. Three levels must stay strictly separate: (i) *inside $L^("eq")$*, $0$-dimensional imaginaries depend on both $R_1$ and $Gamma$; (ii) *as a standalone pure ring*, whether $R_1^("eq")$ interprets $ZZ[1\/p]$ or a countable $K_0 equiv Fp((t))$ remains genuinely open (though as an abstract abelian group forgetting valuation/module structure, $L\/Ocal_L tilde.equiv L\/wp(L)$ is interpretable in $R_1$); (iii) *at the Turing-degree level*, the Six-Way Equivalence $Th_(Lval(t))(L) equivT Th_(Lring)(R_1)$ is completely unaffected because $Th_(Loag)(ZZ[1\/p], 1)$ is independently decidable.
  + *Erratum 2 --- Witt Carry vs. Frobenius Invariance in $W_2$ (Note v1 Question N1):* Note v1 loosely remarked that the Witt carry $S_1$ breaks $[x^p] = [x]$ in $W_2 (K)\/wp_2 (W_2 (K))$. *Correction:* Simultaneous Frobenius invariance $[F(x)]_2 = [x]_2$ holds *verbatim* in $W_2 (K)\/wp_2 (W_2 (K))$ (since $F(x) -_(W_2) x = wp_2 (x)$ by definition!). What $S_1 (w_0, eta)$ actually breaks is *additive superposition* of first-coordinate lifts: $(w_0 + eta, 0) = (w_0, 0) +_(W_2) (eta, 0) -_(W_2) (0, S_1 (w_0, eta))$. (Ironically, it is precisely $[F^2 (x)]_2 = [x]_2$ that powers Theorem 2.1's kill of N1(b)!)
  + *Erratum 3 --- Section 6 Mixed-Char $RV_0$ vs. $RV_1$ Indexing (Note v1 §6, additive $v$, extending #c("RKV26")):* Note v1 compressed the level-$0$ and level-$1$ $RV$ counterexamples into one phrase ("level-$1$ $RV_1$ fails in $Qp$ for every $p$"). *Correction:* Unshifted level-$0$ $RV_0 := K^times \/ (1 + mfrak)$ fails in $Qp$ for *every* prime $p$ via $1 + p in.not (Qp^times)^p$. By contrast, shifted level-$1$ $RV_1 := K^times \/ (1 + p mfrak)$ ($v(x - 1) > v(p)$) *does* suffice for unramified odd $p$ (e.g. $Qp$, $p >= 3$), and fails only at $p = 2$ (via $1 + 4 in.not (Q2^times)^2$) or once $(p-1) divides e$ (e.g. $Qp(zeta_p)$, hitting the Artin--Schreier barrier at $(p\/(p-1)) v(p)$), which is why the uniform ramification-independent threshold is $m^*(p, p) = 2$.
]

// ==================== SECTION 4 ====================
= The Two Active Wave-4 Frontiers & Three Questions for Your Reaction

With fixed-length abelian Artin--Schreier--Witt cohomology ($W_1, W_2$) and $1$-dimensional Tate curves ($E_a$) cleanly mapped and closed on the negative side, our Wave-4 work is now probing the *only two genuinely new mechanisms* left standing:

+ *Active Wave-4 Frontier A --- Non-Abelian Heisenberg ($D_4 \/ Heis_3 (Fp)$) Across $Fp((t))$, $L$, and $R_1$:* Consider the pure-ring definable #box[$2$-step] non-abelian Heisenberg predicate
  $ Hcal(a, b, c) <==> exists z_1, z_2, quad z_1^p - z_1 = a and z_2^p - z_2 = z_1 b + c. $
  Unlike $W_2$ (where $z_1$ only couples to $a$ itself via $S_1$), here $z_1$ multiplies an *independent* element $b$, turning the solution locus into a union of $p$ bilinearly coupled cosets. We are testing simultaneously (i) over imperfect $Fp((t))$, whether self-coupled kernels $\{u in mfrak : Hcal(u y, y, 0)\}$ defeat two-scale decoupling and breach the four benchmark spoofs of §2; (ii) over perfect $L$, whether open-ball affineness survives or breaks for $wp(z_1) = f_1 (x) - alpha, med wp(z_2) = z_1 f_2 (x) + f_3 (x) - beta$; and (iii) inside $R_1$, mapping the full multi-parameter and #box[depth-$k$] Heisenberg phase diagram past Theorem 1.4.
+ *Active Wave-4 Frontier B --- Rank-$2$ Drinfeld $Fp[T]$-Modules Over $Fp((t))$:* The sole remaining arithmetic-geometry escape hatch from Wave 2 is the pure-ring definable additive polynomial
  $ phi_T (X) = theta X + g X^p + Delta X^(p^2) wide (theta in mfrak without \{0\}, thick g in Ocal^times, thick v(Delta) = n > 0), $
  which *does not exist in characteristic $0$* (completely bypassing the $Qp$ litmus wall!) and carries an *additive* Tate--Drinfeld uniformization with an infinite-dimensional cokernel $K \/ phi_T (K)$ varying with $(theta, g, Delta)$. We are testing whether $K \/ phi_T (K)$ detects divisibility $v(Delta_1) divides v(Delta_2)$ or reduces via Hensel--Moore factorization back to rank-$1$ $K \/ wp(K)$ plus bounded-period Newton-polygon congruences.

We would be especially grateful for your instinct on three sharp questions:

#openq("Q1", "Defectless " + $lambda$ + "-Closed REL vs. 3-Quantifier Separators for " + $Fp(t)^h equiv Fp((t))$)[
  Given Coarsening Parity (Theorem 1.5), our ultraproduct counterexample to naive $lambda$-closed REL (Counterexample 1.6(1)), and the $forall exists$ empty-interior/unbounded-pole barrier (Counterexample 1.6(2)): do you see a natural valuation-theoretic closure condition stronger than $lambda$-closure that restores REL without full char-$p$ local uniformization, or do you expect $Fp(t)^h equiv.not Fp((t))$ at $>= 3$ quantifier alternations?
]

#openq("Q2", "Non-Abelian Wild Inertia & the Fate of " + $Th(R_1)$)[
  Because $W_1$, subcritical coupled bounded AS in $R_1$, and full coupled $W_2$ all linearize over $L$, while the first genuine obstruction inside $R_1$ appears sharply at degree-$4$ Moore ($F4$-rays) and #box[$2$-step] nested Heisenberg Massey products at $v(c_2) = 1 - 1\/p$ (Theorems 1.3--1.4): does this hierarchy feel like the missing recursive axiom schema for $R_1$ (alongside a tame $TP2$ control), or a pathway toward encoding an undecidable combinatorial structure inside $R_1$?
]

#openq("Q3", "Wave-4 Priority --- Non-Abelian Heisenberg vs. Rank-2 Drinfeld Modules")[
  Between non-abelian Heisenberg extensions $Hcal(a, b, c)$ and rank-$2$ Drinfeld modules $phi_T (X) = theta X + g X^p + Delta X^(p^2)$, which looks to you like the sharper acid test for $Fp((t))$ (either as a genuine negative-track breach or as the next positive collapse theorem)?
]

#v(0.25em)

// ==================== BIBLIOGRAPHY ====================
#heading(level: 1, numbering: none)[References]
#set text(size: 8.6pt)
#set par(leading: 0.54em, spacing: 0.35em)

#let refrow(key, body) = (
  [*[#key]*#label("ref-" + key)],
  body,
)

#grid(
  columns: (4.4em, 1fr),
  column-gutter: 0.45em,
  row-gutter: 0.36em,
  align: (left, left),
  ..refrow("AF16")[S. Anscombe and A. Fehm, _The existential theory of equicharacteristic henselian valued fields_, Algebra & Number Theory *10* (2016), 665--683 (`arXiv:1501.04522`).],
  ..refrow("AK14")[S. Anscombe and J. Koenigsmann, _An existential $emptyset$-definition of $Fp[[t]]$ in $Fp((t))$_, J. Symbolic Logic *79* (2014), 1336--1343 (`arXiv:1306.6760`).],
  ..refrow("Art69")[M. Artin, _Algebraic approximation of structures over complete local rings_, Publ. Math. IHÉS *36* (1969), 23--58.],
  ..refrow("Gre66")[M. J. Greenberg, _Rational points in Henselian discrete valuation rings_, Publ. Math. IHÉS *31* (1966), 59--64.],
  ..refrow("JK25")[F. Jahnke and K. Kartas, _Beyond the Fontaine--Wintenberger theorem_, J. Amer. Math. Soc. *38* (2025), no. 4, 997--1047 (`arXiv:2304.05881`).],
  ..refrow("Kar24")[K. Kartas, _Decidability via the tilting correspondence_, Algebra & Number Theory *18* (2024) (`arXiv:2001.04424`).],
  ..refrow("KP16")[F.-V. Kuhlmann and K. Pal, _The model theory of separably tame fields_, J. Algebra *447* (2016), 74--108 (`arXiv:1203.1645`).],
  ..refrow("Kuh16")[F.-V. Kuhlmann, _The algebra and model theory of tame valued fields_, J. Reine Angew. Math. *719* (2016), 1--43 (`arXiv:1304.0194`).],
  ..refrow("Neu54")[B. H. Neumann, _Groups covered by permutable subsets_, J. London Math. Soc. *29* (1954), 236--248.],
  ..refrow("RKV26")[S. Rideau-Kikuchi and M. Vicaría, _Imaginaries in equicharacteristic zero henselian fields_, Forum of Mathematics, Sigma *14* (2026), e96 (`arXiv:2311.00657`).],
)
