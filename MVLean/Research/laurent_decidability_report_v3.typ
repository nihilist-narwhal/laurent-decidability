#set document(
  title: "On the First-Order Theory of F_p((t)): Five-Wave Structural Cartography & Complete Research Report (v3)",
  author: "Prepared for Mariana Vicaría",
)

#set page(
  paper: "us-letter",
  margin: (top: 0.74in, bottom: 0.74in, left: 0.80in, right: 0.80in),
  numbering: "1",
  number-align: center,
  header: context {
    if counter(page).get().first() > 1 [
      #set text(size: 8.2pt, fill: luma(100))
      #smallcaps[On the First-Order Theory of $FF_p ((t))$ --- Five-Wave Report (v3)]
      #h(1fr)
      #smallcaps[November 2026]
      #v(-4pt)
      #line(length: 100%, stroke: 0.4pt + luma(180))
    ]
  },
)

#set text(
  font: "New Computer Modern",
  size: 9.6pt,
  lang: "en",
)

#show math.equation: set text(font: "New Computer Modern Math", size: 9.6pt)
#set par(justify: true, leading: 0.58em, first-line-indent: 0pt, spacing: 0.58em)
#set heading(numbering: "1.1.")

// Mathematical shorthand macros
#let Fp = $FF_p$
#let Fq = $FF_q$
#let F2 = $FF_2$
#let F3 = $FF_3$
#let F4 = $FF_4$
#let Qp = $QQ_p$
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
#let IP = $sans("IP")$
#let NIP = $sans("NIP")$
#let TP2 = $sans("TP")_2$
#let Stab = $op("Stab")$
#let Rad = $op("Rad")$
#let Ann = $op("Ann")$
#let Aut = $op("Aut")$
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
#let lv-raw = box[#text(size: 7.6pt, fill: rgb("#2d5a3c"), weight: "regular", style: "normal")[\[#smallcaps[Lean-verified]\]]]
#let pv-raw = box[#text(size: 7.6pt, fill: rgb("#4a5568"), weight: "regular", style: "normal")[\[#smallcaps[paper + comp.]\]]]
#let lv = [#h(0.28em)#lv-raw]
#let pv = [#h(0.28em)#pv-raw]

// Theorem counter reset per section
#let thm-counter = counter("thm")

#show heading.where(level: 1): it => {
  thm-counter.update(0)
  v(0.88em, weak: true)
  block(breakable: false)[
    #set text(size: 11.2pt, weight: "bold")
    #it
    #v(0.12em)
  ]
}

#show heading.where(level: 2): it => {
  v(0.66em, weak: true)
  block(breakable: false)[
    #set text(size: 9.9pt, weight: "bold")
    #it
    #v(0.08em)
  ]
}

// Theorem-like environments (kept intact across page breaks; upright citations preserved)
#let env-box(kind, title: none, tag: none, accent: rgb("#2b4c7e"), bg: rgb("#f7f9fc"), italic: true, breakable: false, body) = {
  thm-counter.step()
  block(
    width: 100%,
    inset: (left: 8pt, right: 7.5pt, top: 5pt, bottom: 5pt),
    stroke: (left: 2pt + accent),
    fill: bg,
    radius: (right: 2pt),
    breakable: breakable,
    above: 0.56em,
    below: 0.56em,
  )[
    #strong[#kind #context {
      let s = counter(heading).get().first()
      [#s.#thm-counter.display()]
    }]#if title != none [ (#title)]#strong[.]#if tag != none [#tag]
    #h(0.20em)
    #if italic { set text(style: "italic"); body } else { body }
  ]
}

#let theorem(title: none, tag: none, breakable: false, body) = env-box("Theorem", title: title, tag: tag, breakable: breakable, body)
#let counterexample(title: none, tag: none, breakable: false, body) = env-box("Counterexample", title: title, tag: tag, accent: rgb("#8c2f39"), bg: rgb("#fdf7f7"), italic: false, breakable: breakable, body)
#let idea(title: "Idea / Mechanism", body) = {
  block(above: 0.22em, below: 0.56em, inset: (left: 7.5pt), breakable: true)[
    #emph[#title.]#h(0.28em)#body
  ]
}
#let caveat(title: "Scope caveat", body) = {
  block(above: 0.18em, below: 0.54em, inset: (left: 7.5pt), breakable: true)[
    #emph[#title.]#h(0.28em)#text(fill: luma(45))[#body]
  ]
}
#let remark(title: "Remark", body) = {
  block(
    width: 100%,
    inset: (x: 8.5pt, y: 5.5pt),
    stroke: (left: 2pt + rgb("#3b6064")),
    fill: rgb("#f5f9f9"),
    radius: (right: 2pt),
    breakable: false,
    above: 0.50em,
    below: 0.54em,
  )[
    *#title.* #body
  ]
}
#let openq(label-str, title, body) = {
  block(
    width: 100%,
    inset: (x: 8.5pt, y: 5.5pt),
    stroke: 0.7pt + rgb("#b07d2b"),
    fill: rgb("#fffcf5"),
    radius: 3pt,
    breakable: false,
    above: 0.52em,
    below: 0.52em,
  )[
    #text(weight: "bold", fill: rgb("#7c5310"))[#label-str --- #title.] #body
  ]
}

// ==================== TITLE BLOCK ====================
#align(center)[
  #text(size: 13.8pt, weight: "bold")[
    On the First-Order Theory of $Fp((t))$:\
    Five-Wave Structural Cartography & Complete Research Report (v3)
  ]
  #v(0.20em)
  #text(size: 9.5pt, style: "italic", fill: luma(60))[
    All-Length Witt Decidability, the Non-Abelian Heisenberg & $R_1$ Forks, Ferocious Coarsening, and the Four-Layer Negative Kill Suite
  ]
  #v(0.26em)
  #text(size: 8.9pt)[
    Self-Contained Pen-and-Paper Synthesis for Mariana Vicaría #h(0.7em)$dot.c$#h(0.7em) 28 November 2026
  ]
]

#v(0.24em)

// ==================== EXECUTIVE SCORECARD ====================
#block(
  width: 100%,
  inset: (x: 9.5pt, y: 6pt),
  stroke: 0.7pt + rgb("#2b4c7e"),
  fill: rgb("#f7f9fc"),
  radius: 2.5pt,
  breakable: false,
)[
  *Honest Calibration & Five-Wave Synthesis.*
  Neither $Th(Fp((t)))$ nor $Th(R_1)$ (equivalently $Th(Fp((t))^(perf, and))$, $Th(Qp(p^(1\/p^oo)))$, and $Th(Qp(zeta_(p^oo)))$) has been proved decidable or undecidable; both overarching problems remain open. Across five coordinated positive/negative waves, however, sixteen independent machine-verified theorem suites (paired with exact computational stress-tests) map out the complete algebraic landscape of both problems:
  #v(0.22em)
  #align(center)[
    #block(width: 97%, inset: (x: 7.5pt, y: 4pt), fill: white, stroke: 0.5pt + rgb("#b8c8dc"), radius: 2pt)[
      #emph[Over perfect $L$, every finite-length coupled Witt system $W_n$ ($n >= 1$) and open-ball existential nonlinear Heisenberg curve stays tame (finite unions of submodule cosets); inside truncated $R_1$ (and completed perfectoid fields), explicit $IP + TP2$ wildness coexists with complete collapse of every natural arithmetic encoding; and over imperfect $Fp((t))$, every abelian, Tate-curve, rank-$2$ Drinfeld, and two-scale Heisenberg attack collapses---leaving two razor-sharp surviving walls.]
    ]
  ]
  #v(0.18em)
  #set text(size: 8.9pt)
  *Convention:* We use *additive valuations $v$* throughout ($v(t) = 1$, $Ocal = \{v >= 0\}$, $mfrak = \{v > 0\}$, open ball $B^circle.small (x_0, r) = \{v(x - x_0) > r\}$, closed ball $overline(B)(x_0, r) = \{v(x - x_0) >= r\}$). Tags #lv-raw mark results with complete, independently axiom-audited machine proofs; tags #pv-raw mark pen-and-paper proofs and exact computational probes.
]

#v(0.26em)

// Compact 16-result scorecard across Waves 1-5 (strictly Laurent decidability track)
#align(center)[
  #block(breakable: false)[
    #set text(size: 7.75pt)
    #table(
      columns: (3.1em, 6.2em, 1fr, auto),
      inset: (x: 4pt, y: 2.55pt),
      stroke: 0.35pt + luma(175),
      fill: (x, y) => if y == 0 { luma(236) } else if calc.odd(y) { none } else { luma(249) },
      align: (center, center, left, center),
      [*Wave*], [*Track*], [*Headline Result (Complete 16-Module Five-Wave Cartography)*], [*Status*],
      [W1], [Pos-1], [Six-way tilting collapse to $R_1$; $exists forall$ separation $Theta'_("AS")$; $w$-defectlessness of $(N, w)$ & Hasse--Arf floor refuting $"Wild"_1$], [#smallcaps[Lean] + #smallcaps[paper]],
      [W1], [Pos-2], [Exact coupled $W_1$ polynomial affine image on open balls over perfect $L$; sharp imperfect $F3((t))$ quadratic hypersurface], [#smallcaps[Lean-verified]],
      [W1], [Neg-A], [Universal $K^p$ kernel-sum collapse & $W_1$ Two-Scale Reciprocal-Linear Decoupling on $K^(p^6) without Ocal$], [#smallcaps[Lean-verified]],
      [W1], [Neg-B], [$Qp$ characteristic-independence litmus wall on $E_a$ (incl. $p=2,3$); periodic & all-$N$ Kummer spoof barriers], [#smallcaps[Lean-verified]],
      [W2], [Kill N2], [Unconditional Henselian $V_2, V_3$ surjectivity; zero-error #box[char-$2$] node-chart law $U in K^2 or a U in K^2$; all 4 N2 Closure Theorems], [#smallcaps[Lean-verified]],
      [W2], [Kill N1(a)], [Unit-invariant stratified-cone collapse on $R_(z^p)$; bilinear surjectivity; rigid-step shell identity & translation ($D >= 2$)], [#smallcaps[Lean-verified]],
      [W2], [Kill N1(b)], [Exact $W_2 (K)\/wp_2$ carry & $p^2$-cutoff; mod-$mfrak^(p^2 m_0 + 1)$ sum collapse; $W_2$ Two-Scale Decoupling on $K^(p^(12))$ (margin $>= 3\/8$)], [#smallcaps[Lean-verified]],
      [W3], [Pos P-W2], [Exact coupled $W_2$ #box[$ZZ\/p^2 ZZ$-coset] image over perfect $L$ (*Affine-Slope Automatic Demotion*); B. H. Neumann; imperfect $F2((t))$ failure], [#smallcaps[Lean-verified]],
      [W3], [Pos P1(ii)], [6-regime $R_1$ vs. $R_hahn$ classification; subcritical coupled affine survival in $R_1$; #box[deg-$4$] Moore #box[$F4$-ray] wall; $v(c_2) = 1\/2$ transition], [#smallcaps[Lean-verified]],
      [W3], [Pos P2], [Coarsening Parity $k_w tilde.equiv Fp((t))$ for both $N, H^*$; #box[deg-$p$] ferocious derivative non-cancellation; *REL counterexample*; Hahn $R_1$-invariance], [#smallcaps[Lean] + #smallcaps[paper]],
      [W4], [Kill Drinf.], [All-prime Henselian Ore factorization $phi_T = psi_2 compose psi_1$; *exact all-$K$ reduction to 2-step Heisenberg*; deep $Ocal_K$ $Delta$-erasure & rigidity], [#smallcaps[Lean-verified]],
      [W4], [Pos $L\/R_1$], [All-prime 3-parameter $R_1$ boundary $gamma_"crit"$; *explicit all-prime $IP$ & $TP2$ in $R_1$ and $L = hat(P)$*; depth-$3$ Massey; joint $(alpha, beta)$ break], [#smallcaps[Lean-verified]],
      [W4], [Kill Heis.], [First genuine break of same-depth unit-rigidity ($H$ vs. $S_3$) on $Fp((t))$; yet $S_4$ collision, rigid radicals, & 4-eq decoupling on $K^(p^(10))$], [#smallcaps[Lean-verified]],
      [W5], [Kill $R_1$], [Genuine Nottingham $G_N <= Aut(R_1\/overline(a))$ killing monomials at ALL ranks; depth-$d$/cross-depth-$3$ washout; density killing $F_1, F_2$; exact $Stab_(R,L)$], [#smallcaps[Lean-verified]],
      [W5], [Pos Heis.-$L$], [3 single-affine breaks vs. pos-val $f_2$ peeling, collapsed-$f_1$ $<= p$-affine union, & Bézout + Chord-Newton surjectivity on nonlinear curves + $W_1$], [#smallcaps[Lean-verified]],
      [W5], [Pos $W_n$], [*All-length ($n >= 1$) coupled $W_n (L)\/wp_n$ coset theorem* via subring functoriality & SNF; #box[$(n+1)$-way] trichotomy; mixed Boolean decidability], [#smallcaps[Lean-verified]],
    )
  ]
]

// ==================== SECTION 1 ====================
= Perfectoid & Perfect Rank-1 Fields $(L, v)$: All-Length Witt Survival & the Heisenberg QE Boundary (Waves 1, 3, 5)

Let $K = Fp((t))$, $H = Fp(t)^h$, $P = K^perf$, $H^perf = Fp(t)^(h,perf)$, $L = hat(P)$, and $R_1 = Ocal_L \/ t Ocal_L = Fp[t^(1\/p^oo)] \/ (t)$. By Jahnke--Kartas #c("JK25") (§§4.4--5.1) and Kartas #c("Kar24") (Thm. A), the entire mixed- and equal-characteristic perfectoid decidability program collapses to the single countable chain ring $R_1$ via the *Six-Way Turing Equivalence*:
$ Th_(Lval)(Qp(p^(1\/p^oo))) equivT Th_(Lval)(Qp(zeta_(p^oo))) equivT Th_(Lval(t))(H^perf) equivT Th_(Lval(t))(P) equivT Th_(Lval(t))(L) equivT Th_(Lring)(R_1). $
Moreover, $R_1$ is strictly separated from its decidable tame twin $R_hahn = Ocal_(Fp((t^(ZZ[1\/p])))) \/ t Ocal$ (Kuhlmann #c("Kuh16")) already at the parameter-free $exists forall$ level by $Theta'_("AS") equiv exists alpha, forall z, (alpha^p = 0 and z^p - alpha^(p-1) z != 1)$ #lv (witnessed by $alpha = t^(1\/p)$ in $R_1$, false in $R_hahn$). Across Waves 1, 3, and 5, we mapped the exact existential and Boolean boundary of coupled abelian and non-abelian wild equations over perfect rank-$1$ fields $(L, v)$.

== Flagship All-Length Coupled Witt Theorem $W_n (L)\/wp_n (W_n (L))$ ($n >= 1$)

Let $(L, v)$ be *any* perfect characteristic-$p$ field equipped with a nontrivial rank-$1$ additive valuation satisfying $mfrak_L subset.eq wp_1 (L)$ (*zero completeness assumption*---simultaneously covering $P$, $L = hat(P)$, and maximal Hahn fields). For every finite length $n >= 1$, let $W_n (R)$ denote the ring of $p$-typical length-$n$ truncated Witt vectors with Frobenius $F$, Verschiebung $V$, truncation $op("trunc")_k : W_n -> W_k$, and Artin--Schreier--Witt endomorphism $wp_n = F - op("id")$, writing $x scripts(equiv)_n y$ for $x - y in wp_n (W_n (L))$. Then $W_n (L)\/wp_n (W_n (L))$ is a $ZZ\/p^n ZZ$-module fitting into exact sequences $0 -> W_(n-1) (L)\/wp_(n-1) -> W_n (L)\/wp_n -> L\/wp_1 -> 0$ with $p^k dot.c [x]_n = [V^k (op("trunc")_(n-k) (x))]_n$ and completeness-free open-ball triviality $mfrak_L^n subset.eq wp_n (W_n (L))$.

For any $m$-tuple $W_1, dots, W_m in W_n (L[X])$ and open ball $B^circle.small (x_0, r) subset.eq L$, iteratively Artin--Schreier-reducing coordinates $0, 1, dots, n-1$ produces a canonical reduced polynomial Witt vector; a combination $c in (ZZ\/p^n ZZ)^m$ lies in the *$W_n$-collapsed submodule* $V^((n))(x_0, r) <= (ZZ\/p^n ZZ)^m$ iff every reduced coordinate of $sum c_i W_i (x_0 + delta)$ collapses into $mfrak_L$ on $v(delta) > r$. Wave 5 lifted Wave 1 ($n = 1$) and Wave 3 ($n = 2$) unconditionally to *all* finite lengths $n >= 1$, ruling out any $W_3$-or-higher Witt obstruction:

#theorem(title: "Exact All-Length Coupled " + $W_n$ + " Polynomial Images Over Perfect " + $L$, tag: lv)[
  For every prime $p$, every finite Witt length $n >= 1$, every $m >= 0$, every $m$-tuple $W_1, dots, W_m in W_n (L[X])$, and every open ball $B^circle.small (x_0, r) subset.eq L$:
  + *Exact $ZZ\/p^n ZZ$-Submodule Coset Image:* The joint image of $(W_1, dots, W_m)$ on $B^circle.small (x_0, r)$ in $(W_n (L)\/wp_n (W_n (L)))^m$ is *precisely* the coset cut out by $V^((n))(x_0, r) <= (ZZ\/p^n ZZ)^m$:
    $ (exists x in B^circle.small (x_0, r), med forall i, med W_i (x) scripts(equiv)_n xi_i) <==> forall c in V^((n))(x_0, r), med sum_(i=1)^m c_i [W_i (x_0)]_n = sum_(i=1)^m c_i [xi_i]_n. $
    In particular, whenever $V^((n))(x_0, r) = 0$, the evaluation map surjects jointly onto all of $(W_n (L)\/wp_n (W_n (L)))^m$ with zero higher-carry or Massey obstruction.
  + *Monotone Shifted Critical Radii & Single-Row $(n+1)$-Way Trichotomy:* For a single row $w in W_n (L[X])$, there exist monotone critical radii $rho_0 <= rho_1 <= dots <= rho_(n-1)$ such that $op("trunc")_k (w(x_0 + delta))$ is $W_k$-collapsed at $r$ iff $rho_j <= r$ for all $j < k$. Every $(w, x_0, r)$ falls into a unique regime $k in \{0, 1, dots, n\}$ with exact image $[w(x_0)]_n + V^k (W_(n-k) (L)\/wp_(n-k))$: full surjectivity ($k = 0$), exact $V^k$-coset ($1 <= k < n$), or singleton ($k = n$). At $n = 2$ for $(a_0 + a_1 X, 0)$ with $v(a_0) < 0$, the carry $-S_1 (a_0, a_1 X)$ strictly shifts $rho_1 = -v(a_1) + (p-1)(-v(a_0)) > rho_0 = -v(a_1)$.
  + *Full Mixed Positive/Negative Boolean Decidability:* Whenever $L\/wp_1 (L)$ is infinite (sharp: false over maximal Hahn fields where $|L\/wp_1 (L)| = p$), *B. H. Neumann's Lemma* #c("Neu54") implies that a finite conjunction of positive $W_n$-equations and negated $W_n$-inequalities on $B^circle.small (x_0, r)$ is solvable iff the positive system is solvable and no single negated clause holds identically on its coset.
]

#idea[
  Four algebraic engines eliminate all manual higher-carry formulas $S_2, dots, S_(n-1)$: (i) *Subring functoriality* of $W_n$ on the ball-bounded polynomial subring $\{f in L[X] : forall j, med v(f_j) + j r >= 0\}$ closes $W_n$-collapse under Witt addition in one stroke for all $n >= 1$; (ii) *Smith Normal Form* over the finite chain ring $ZZ\/p^n ZZ$ splits $V^((n))$ into homogeneous $V^k$-pure blocks; (iii) *Mixed-length strong induction* on total length $N = sum ell_i$ peels the lowest active block via length-flag shearing and bridges the $0$-th coordinate of every length-$k$ demotion ($k >= 2$) verbatim to length-$2$ *Affine-Slope Automatic Demotion* (stratified by $v_p ("slope" + 1)$: the dominant carry $-S_1$ has integer slope $p K_1 - 1$, which can never cancel a reduced monomial slope $m\/p^e - 1$ since $p divides.not m$); and (iv) *Uniform top-Verschiebung shifts* $V^(n-1)(L\/wp_1 (L))$ give infinite index for B. H. Neumann.
]

#counterexample(title: "Sharp Imperfect Failures at Both " + $W_1$ + " and " + $W_2$, tag: lv)[
  Perfection is strictly essential already at lengths $1$ and $2$:
  + *Length $1$ ($F3((t))$):* $(X, X^2)$ on $B^circle.small (t^(-2), -2)$ cuts out the non-affine quadratic hypersurface $psi_(-2)(beta) = psi_(-1)(alpha)^2 + 2 alpha_0 mod 3$ (and $(t^(-5) X, t^(-7) X^3)$ on $B^circle.small (t, 1)$ over $F2((t))$ has truncated image size $12$, not a power of $2$ #pv).
  + *Length $2$ ($F2((t))$, already at $m = 1$ linear!):* For $(t^(-2) X, 0)$ on $B^circle.small (0, 0) = mfrak$, the $W_1$-image hits all poles $t^(-1)$, yet the entire fiber over $pi_1 = 0$ in $W_2 (F2((t)))\/wp_2$ collapses to $0$: in particular $[(0, 1)]_2$ is *never hit* (whereas over perfect $L$, $(t^(-2) X, 0)$ surjects onto all of $W_2 (L)\/wp_2$, with $x = t + t^(3\/2)$ hitting a nontrivial $V$-class).
]

== Exact Non-Abelian Heisenberg QE Boundary Over Perfect Rank-1 $(L, v)$

Stepping past abelian $W_n$ to the simplest non-abelian wild #box[pro-$p$] system on a ball $B subset.eq L$,
$ wp(z_1) = f_1 (x) - alpha, wide wp(z_(2,i)) = z_1 f_(2,i) (x) + f_(3,i) (x) - beta_i wide (1 <= i <= m), $
geometrically asks whether *positive-genus Artin--Schreier curves* still have affine images in Row 2. Waves 4--5 pinned down the exact make-or-break boundary: *single-affine QE breaks in three sharp ways*, yet *finite-Boolean-of-affine ($<= p$ cosets) and nonlinear Chord-Newton surjectivity survive unconditionally on open balls* (zero $IP$ or $TP2$ wildness emerges on open balls!).

#counterexample(title: "Three Clean Breaks of Single-Affine QE Over Perfect " + $L$, tag: lv)[
  Over any perfect rank-$1$ char-$p$ valued field $(L, v)$ with nontrivial valuation and $mfrak_L subset.eq wp(L)$:
  + *Joint $(alpha, beta)$ Non-Affineness (Linear & Uncollapsed Nonlinear $f_1$):* Even for linear $(X, pi^(-1) X, 0)$ on $B^circle.small (0, v(pi))$ ($v(pi) > 0$), the joint $(alpha, beta)$-locus breaks $3$-point affineness and fails to descend to $(L\/wp(L))^2$ (with $alpha_1 = -wp(pi^(-1)) equiv 0 mod wp(L)$). For *uncollapsed nonlinear* $f_1 (X) = X^d$ ($d >= 2, p divides.not d$, all $p$, all $r < 0$), the Leibniz-tuned system $wp(z_1) = x^d - alpha, med wp(z_2) = z_1 (x - x^p) - x^(d+p) - beta$ jumps discontinuously from singleton $\{[0]\}$ at $alpha = 0$ to *all of $L\/wp(L)$* at $alpha = 1$.
  + *Fixed-$alpha$ Open-Ball Multi-Row $p$-Line Union ($m = 2$, all $p >= 2$):* On $B^circle.small (0, v(pi)\/2)$ at fixed $alpha = 0$, the coupled system $wp(z_1) = x^2, med wp(z_(2,1)) = z_1 (pi^(-1) x) - beta_1, med wp(z_(2,2)) = pi^(-1) x - beta_2$ cuts out the exact union of $p$ distinct lines $union.big_(k in Fp) \{(k gamma, gamma)\}$ in $(L\/wp(L))^2$---strictly non-affine whenever $dim_(Fp)(L\/wp(L)) >= 2$.
  + *Exact Critical Boundary $r = rho(X^2) = 0$ (odd $p >= 3$, residue field $Fp$, fixed $alpha = 1$):* For $wp(z_1) = x^2 - 1, med wp(z_(2,1)) = z_1 - beta_1, med wp(z_(2,2)) = z_1 x - beta_2$, the open ball $B^circle.small (0, 0)$ is *empty*, whereas the closed ball $overline(B)(0, 0)$ cuts out an exact non-affine $2$-line union $\{(k, plus.minus k) : k in Fp\}$ of size $2p - 1$.
]

#theorem(title: "Survival of Finite-Boolean-of-Affine & Nonlinear Chord-Newton Surjectivity on Open Balls", tag: lv)[
  Over any perfect rank-$1$ char-$p$ valued field $(L, v)$ with nontrivial valuation and $mfrak_L subset.eq wp(L)$:
  + *Positive-Valuation $f_(2,i)$ Complete $z_1$-Elimination:* Whenever every $f_(2,i)$ has uniform positive valuation on $B^circle.small (x_0, r)$, iterated *Heisenberg--Leibniz peeling* $wp(gamma z) = gamma^p wp(z) + z wp(gamma)$ eliminates $z_1$ completely, reducing the entire non-abelian system equivalently to an $(m+1)$-row abelian $W_1$ system and forcing an *exact affine $Fp$-subspace* image for arbitrary (collapsed or uncollapsed) $f_1$ and arbitrary $m >= 1$.
  + *Linear Uncollapsed & Collapsed-$f_1$ Finite Union ($<= p$):* For uncollapsed linear $f_1$ at fixed $alpha$, bijective open-ball $z_1$-parametrization yields an exact affine $Fp$-subspace ($m = 1$: singleton or full). For *arbitrary collapsed $f_1$* and *arbitrary $m >= 1$ coupled Row-2 rows* at fixed $alpha$, the image on $B^circle.small (x_0, r)$ is either $emptyset$ or an *exact finite union of $<= p$ affine $Fp$-subspaces* $union.big_(k in Fp) A_k$ (tight by Counterexample 1.3(2); at $m = 1$, trichotomy: empty, finite coset of size $1$ or $p$, or full $L\/wp(L)$).
  + *Uncollapsed Nonlinear Artin--Schreier Curves & Coupled $W_1$ Surjectivity (under simple-root Henselianity of $Ocal_L$):* For any $f_1 in L[X]$ whose shifted polynomial $f_1 (x_0 + Z)$ has a minimal non-$p$-divisible Newton-polygon edge $a_d Z^d$ ($p divides.not d$, arbitrary non-$d$-th-power $a_d in L^times$) of Gauss valuation $mu_1 (r) = v(a_d) + d r < 0$:
    - *General $f_2$ (shallow $alpha$):* For any nonzero $f_2 in L[X]$ with supercritical Gauss bound $mu_1 (r)\/p + nu_2 (r) < 0$, $f_3 = 0$, and $v(alpha - f_1 (x_0)) > mu_1 (r)$, the open-ball Heisenberg system surjects onto *all of $L\/wp(L)$*.
    - *Constant $f_2 = c$ (arbitrarily deep $alpha$):* For any $c in L^times$ with $mu_1 (r)\/p + v(c) < 0$, $f_3 = 0$, and *every* $alpha in L$, the system $wp(z_1) = f_1 (x) - alpha, med wp(z_2) = c z_1 - beta$ surjects onto *all of $L\/wp(L)$*.
    - *Nonlinear Curve + Independent $W_1$ Row:* For all $d >= 2$ ($p divides.not d$), $a in L^times$, and $r < 0$ with $v(a) + (d-1) r < 0$, the coupled system $wp(z_1) = a x^d, med wp(z_2) = z_1 x - beta, med wp(w) = x - gamma$ on $B^circle.small (0, r)$ surjects *simultaneously onto all of $(L\/wp(L))^2$*.
]

#idea[
  In (2), completeness is avoided via the finite Hensel truncation polynomial $Q_K (U) = -sum_(j < K) U^(p^j)$, whose error drops into $mfrak_L$ once $p^K delta$ dominates $f_(2,i)$. In (3), Bézout's identity $p e = 1 + m d$ converts $a_d (a_d^m u_0^p)^d = (a_d^e u_0^d)^p in L^p$ with *zero $d$-th root extraction*; algebraic *Chord-Newton iteration* $W_(k+1) = W_k - d^(-1)(W_k^d + E(W_k) - 1 - C_delta)$ then approximates the true curve uniformly on $B^circle.small (0, v(u_0) + eta)$ by polynomials whose reduced linear coefficients have strictly separated valuations, transferring Theorem 1.1 directly onto the curve!
]

#caveat[
  Setting $gamma = c in L without Fp$ in the Leibniz identity gives $z_1 (c - c^p) + (-c^p f_1 (x)) equiv -c^p alpha mod wp(L)$, collapsing Row 2 to a singleton even for uncollapsed $f_1$ and constant $f_2 = c - c^p$; thus general nonzero $f_3$ requires a *Leibniz normal form* modulo $wp(L[X] z_1)$. Two simultaneous uncollapsed nonlinear curves also pass computational tests #pv and await iterated Chord-Newton formalization.
]

// ==================== SECTION 2 ====================
= Truncated Ring $R_1$: Explicit $IP\/TP2$ Wildness vs. Complete Arithmetic Collapse (Waves 3, 4, 5)

To attack $Th_(Lring)(R_1)$ (and hence all six theories in §1) directly against its decidable tame twin $R_hahn$ #c("Kuh16"), Waves 3--5 mapped the complete hierarchy of single-row, coupled, higher-degree Moore, multi-parameter Heisenberg, depth-$d$, automorphism, density, and $forall$-stabilizer formulas inside $R_1 = Fp[t^(1\/p^oo)] \/ (t)$. Write $Acal_beta (z) := z^p - beta z mod t$.

== Six-Regime Single-Row Law, Subcritical Coupled Survival, & Degree-$4$ Moore Wall

#theorem(title: "Six-Regime Law, Subcritical Coupled Survival, & Higher-Degree Moore Wall in " + $R_1$, tag: lv)[
  + *Complete 6-Regime Single-Row Classification:* Writing nonzero $beta = u_0 t^alpha tilde(u)$ ($u_0 in Fp^times$, $tilde(u) in 1 + mfrak_(R_1)$) and removing $tilde(u)$ via constructive Hensel #box[$(p-1)$-th] roots, set $B := alpha\/(p-1)$, $E := p B$:
    - *Zero ($beta = 0$) & Supercritical ($alpha > 1 - 1\/p$):* Surjective ($dim = 0$) in both $R_1$ and $R_hahn$.
    - *Unit ($alpha = 0$):* Identical codimension $<= 1$ in both ($tilde(c)_0 = 0$ if $u_0 = 1$).
    - *Critical ($alpha = 1 - 1\/p$), Subcritical non-$ZZ[1\/p]$ ($B in.not ZZ[1\/p]$), and Subcritical $ZZ[1\/p]$ ($0 < B < 1\/p$):* $dim_(Fp)(R_hahn \/ Acal_beta) <= 1$, whereas $dim_(Fp)(R_1 \/ Acal_beta) = oo$, cut out precisely by the twisted ray invariants $Psi_(u_0, delta_0)^((E))(tilde(c)) = sum_(k >= 0) u_0^(-k) tilde(c)_(E - delta_0\/p^k) = 0$ ($delta_0 in (B, E]$) together with the threshold digit $tilde(c)_E = 0$ whenever $E < 1$ and $u_0 = 1$. Across the critical shell $v(varpi) = 1\/p$,
      $ (exists z in R_1, med z^p - varpi^(p-1) z equiv 1 mod t) <==> varpi^(-1) in wp(L) + Ocal_L, $
      and $Theta''_("AS") equiv exists beta, forall z, (beta^p = 0 and z^p - beta z != 1)$ separates $R_1$ from $R_hahn$, witnessed in $R_1$ by any monomial $beta = t^alpha$ with $alpha in [1\/p, 1 - 1\/p] inter ZZ[1\/p]$ (while failing in $R_hahn$ for every $beta$ with $beta^p = 0$).
  + *Positive Survival of Coupled Valuation-Bounded AS in $R_1$:* For any fixed subcritical $0 < v(varpi_i) < 1\/p$ and any integral polynomials $g_1, dots, g_m in Ocal_L [X]$ (linear or nonlinear), the transfer $z^p - varpi_i^(p-1) z equiv g_i (x) - c_i mod t <==> varpi_i^(-p)(g_i (x) - c_i) in wp(L)$ transports Theorem 1.1 verbatim into $R_1$: on every open ball in $Ocal_L$, the joint image in $product (R_1 \/ Acal_(varpi_i^(p-1)))$ is an *exact affine $Fp$-subspace* (and on all of $R_1$ a union of $<= p$ affine subspaces, decidable for all Boolean combinations via B. H. Neumann #c("Neu54")).
  + *Higher-Degree Moore Wall:* Every degree-$p^n$ Moore polynomial $z^(p^n) + sum_(k < n) beta_k z^(p^k) equiv c mod t$ is unconditionally surjective on $R_1$ once $v(beta_k) > 1 - p^(-(n-k))$. At the irreducible double-critical degree-$4$ equation $z^4 + t^(1\/2) z^2 + t^(3\/4) z equiv c mod t$ over $F2$, solvability in $R_1$ is governed by a *3-periodic $F4$-valued ray invariant* ($S_0 = S_1 = S_2$ on every primitive ray $delta_0 in (1\/2, 1]$, codimension $2$ per ray), while $c = 1$ fails in $R_1$ yet admits the explicit period-$3$ Fibonacci Hahn root $sum_(k >= 2, thin k equiv.not 1 mod 3) t^(1\/4 - 2^(-k))$ in $R_hahn$.
]

== All-Prime Phase Boundary, Explicit $IP$ & $TP2$ in $R_1$ and Completed Perfectoid Fields, & Depth-$3$ Massey Wall

Feeding the Row-1 Artin--Schreier root multiplicatively into Row 2 triggers an immediate combinatorial explosion inside $R_1$---and therefore inside *completed* perfectoid fields as well:

#theorem(title: "All-Prime 3-Parameter Phase Boundary, Explicit " + $IP$ + " & " + $TP2$ + ", & Depth-3 Massey Separation", tag: lv)[
  For every prime $p$ and all $B, B_1, B_2 in (0, 1\/p] inter ZZ[1\/p]$:
  + *Exact Kernel & Universal 3-Parameter Phase Boundary:* $ker(Acal_(t^((p-1)B))) = Fp t^B + mfrak_(R_1)^(1 - (p-1)B)$. The #box[$2$-step] nested system $Acal_(t^((p-1)B_1)) (z_1) equiv c_1, med Acal_(t^((p-1)B_2)) (z_2) equiv z_1 c_2 mod t$ has a razor-sharp phase boundary at
    $ gamma_"crit" (B_1, B_2) := (p - 1) B_1 + p B_2 - 1 $
    (specializing at $p = 2, B_1 = B_2 = 1\/2$ to $v(c_2) = 1\/2$):
    - *Shallow ($v(c_2) < gamma_"crit"$):* Complete collapse! Shifting $z_1$ by $mfrak_(R_1)^(1 - (p-1)B_1)$ annihilates every Row-2 ray invariant and $E_2$-digit simultaneously, making the system unconditionally solvable for every Row-1-solvable $c_1$.
    - *Deep ($v(c_2) > gamma_"crit"$, or $v(c_2) >= gamma_"crit"$ when $p B_2 = 1$):* Canonically reduces to a finite $Fp$-coset independent of the small kernel shift, with an explicit all-prime Massey obstruction ($B_1 = 1\/p^2, B_2 = 1\/p, gamma = (p-1)\/p^2$) failing in $R_1$ yet solvable in $R_hahn$.
  + *Explicit Parameter-Free All-Prime $IP$ and $TP2$ in $R_1$:* Consider the parameter-free pure-ring existential formulas
    $ phi_(IP)(c_1; beta, c_2) equiv exists z_1, z_2, med (Acal_beta (z_1) = c_1 and Acal_beta (z_2) = z_1 c_2), \
      phi_(TP2)(c_1; beta, c_2, d) equiv exists z_1, z_2, med (Acal_beta (z_1) = c_1 and Acal_beta (z_2) = z_1 c_2 - d). $
    Taking $beta = t^(1 - 1\/p)$:
    - *Independence Property ($IP$):* For every $N in NN$, there exist $c_1 (0), dots, c_1 (N-1) in R_1$ shattered across all $2^N$ subsets $S subset.eq \{0, dots, N-1\}$ by single deep parameters $c_2 (S) in R_1$ ($phi_(IP)(c_1 (i); beta, c_2 (S)) <==> i in S$).
    - *Tree Property of the Second Kind ($TP2$):* There exist $c_2 (r), d(r, s) in R_1$ ($r, s in NN$) such that every row $r$ is $2$-inconsistent ($s_1 != s_2 ==> not exists c_1, med phi_(TP2)(c_1; beta, c_2 (r), d(r, s_1)) and phi_(TP2)(c_1; beta, c_2 (r), d(r, s_2))$), while *every* finite path $f : \{0, dots, M-1\} -> NN$ is simultaneously realized by a single $c_1 in R_1$---whereas over $R_hahn$, $c_1 = 0$ solves the *entire infinite array*.
  + *All-Prime Depth-$3$ Massey Separation:* Taking $c_1 = 1 - t^(1-1\/p)$ and $c_2 = c_3 = t^(1-1\/p) - t^(1-1\/p^2)$, Rows 1--2 are solvable in $R_1$, yet no depth-$3$ solution $(z_1, z_2, z_3) in R_1^3$ exists (canonical Row-3 target $t^(1-1\/p^2) mod t$), while a solution exists in $R_hahn^3$.
]

#remark(title: [Why Completed Perfectoid Fields Also Inherit Explicit #IP and #TP2])[
  Because $t Ocal_P$ is an *open* ideal in the rank-$1$ $t$-adic topology on $P = Fp((t))^perf$ (and geometric ray exponents $q_k = 1\/p - delta_0\/p^(k+1) arrow.tr 1\/p < 1$ never tend to $+oo$, hence never form Cauchy sequences in $P$), Cauchy completion leaves the discrete quotient literally unchanged: $Ocal_(hat(P)) \/ t Ocal_(hat(P)) tilde.equiv Ocal_P \/ t Ocal_P = R_1$ (matching $P prec hat(P)$ by Jahnke--Kartas #c("JK25") Cor. 5.2.2(i)). Consequently, *every structure in the Six-Way Turing Equivalence---including the completed perfectoid fields $L = Fp((t))^(perf, and)$ and $Qp(p^(1\/p^oo))^and$---inherits explicit all-prime $IP$ and $TP2$ directly from Theorem 2.2(2)*. Only the *spherically complete* maximal Hahn field $Fp((t^(ZZ[1\/p])))$ (with truncation ring $R_hahn$) dissolves them!
]

== Complete Closure of the Pheidas $A = p^k B$ Undecidability Path Inside $R_1$ (Wave 5)

Does the $IP + TP2$ wildness of Theorem 2.2 let one interpret Pheidas's $A = p^k B$ relation (and thus undecidability!) inside pure-ring $R_1$? On *pure monomials*, single-row AS already detects $A = p^k B$, and at $p = 2$, pure monomials $z_1 = t^a$ uniquely pin $a = 1\/4$ against $t^(1\/2) + t^(5\/8)$ #lv. Wave 5 tested every natural mechanism to strip unit tails---automorphisms, arbitrary depth-$d$ and cross-coupled depth-$3$ chains, valuation-topology density, unit-invariant Pheidas filters, and $forall$-quantified stabilizers---resulting in a *complete kill*:

#theorem(title: "Nottingham Automorphisms, Arbitrary-Depth Washout, Density, & " + $forall$ + "-Stabilizers in " + $R_1$, tag: lv)[
  Set $beta = t^(1 - 1\/p)$ and $E(c_1, c_2) equiv exists z_1, z_2 in R_1, med (Acal_beta (z_1) = c_1 and Acal_beta (z_2) = z_1 c_2)$:
  + *Nottingham Group Automorphisms & All-Quantifier Kill of Pure Monomials:* Every integer-exponent formal power series $F(t) = t + sum_(j >= 2) F(j) t^j in Fp[[t]]$ induces a genuine bijective ring automorphism $sigma_F in Aut_op("ring")(R_1)$ preserving exact leading valuations. (Sharp subtlety: naive fractional unit twists such as $u = 1 + t^(1\/4)$ at $p = 2$ are *not* surjective on $R_1$, because any compositional inverse accumulates along $(1 - 4^(-n))\/3 arrow.tr 1\/3 < 1$ inside $R_hahn without R_1$!) Any finite parameter tuple $overline(a) in R_1^r$ lies in a finite layer $Fp[t^(1\/p^N)] \/ (t)$ fixed pointwise by the congruence subgroup $G_N = \{t dot.c g(t^(p^N)) : g(0) = 1\}$, yet every $x in R_1$ of leading exponent $1\/p^(N+k)$ has orbit size $|G_N dot.c x| >= p^(p^k - 1)$. Hence *no first-order formula of any quantifier complexity (with arbitrary finite parameters)* can define the pure monomials $\{c t^q\}$ or any bounded valuation cross-section in $R_1$.
  + *Arbitrary Depth-$d$ Linear & Cross-Coupled Depth-$3$ Heisenberg Washout:* For every prime $p$, every depth $d in NN$, every $a in [0, 1\/p) inter ZZ[1\/p]$, and arbitrary deep unit-twisted $c_i = t^(1-1\/p) u_i$ ($u_i in R_1^times$), both linear depth-$d$ chains $Acal_beta (z_i) equiv z_(i-1) c_i mod t$ ($1 <= i <= d$) and cross-coupled depth-$3$ chains $Acal_beta (z_2) equiv z_1 c_2 and Acal_beta (z_3) equiv z_1 z_2 c_3 mod t$ admit solutions with $v(z_0) = a$ (resp. $v(z_1) = a$). The cross-coupled chain splits sharply at $a = 1\/(p(p+1))$: $z_3 = 0$ suffices for $a >= 1\/(p(p+1))$, and a one-shot linearized perturbation $delta z_2$ near $1\/p - a$ kills every ray sum with zero quadratic mod-$t$ feedback for $a < 1\/(p(p+1))$.
  + *Valuation-Topology Density & Collapse of Unit-Invariant Pheidas Filters:* For every $epsilon > 0$, $op("im")(Acal_beta) + mfrak_(R_1)^(> 1 - epsilon) = R_1$. Consequently, both unit-invariant Pheidas filters
    $ F_1 (x, y) equiv exists u in R_1^times, med x u + y in op("im")(Acal_beta) quad (x != 0), wide F_2 (x, y) equiv exists m in mfrak_(R_1), med x + y + y m in op("im")(Acal_beta) quad (y != 0) $
    collapse unconditionally to *True* (identical on same-ray and off-ray pairs!).
  + *Exact $forall$-Stabilizers & 1-Step-Only Frobenius Shift:* For $c_1 = Acal_beta (z_1)$ with $v(z_1) = a in [0, 1\/p)$ and arbitrary unit tail on $z_1$:
    - *Right stabilizer:* $Stab_R (c_1) := \{h in R_1 : forall x, med E(c_1, x) -> E(c_1, h x)\} = (Fp^times + mfrak_(R_1)^(1\/p - a)) union mfrak_(R_1)^(1 - a)$ (depends *purely* on the valuation $a$, 100% unit-invariant);
    - *Kernel inclusion:* $(forall x, med E(c_1, x) -> E(c'_1, x)) <==> z'_1 in Fp z_1 mod mfrak_(R_1)^(1\/p)$;
    - *Left stabilizer ($1$-step vs. $2$-step contrast):* $Stab_L (t^(1-alpha) u_2) := \{h : forall c_1, med E(c_1, t^(1-alpha) u_2) -> E(h c_1, t^(1-alpha) u_2)\}$ *does* contain the $1$-step Frobenius shift $t^(1 - p alpha) u_2^p$ for every $alpha in (0, 1\/p^2] inter ZZ[1\/p]$ (including non-$p$-power $alpha$!) and every $u_2 in R_1^times$, whereas the $2$-step shift $t^(1 - p^2 alpha)$ *fails* for every $alpha in (0, 1\/p^3] inter ZZ[1\/p]$---recovering only fixed $1$-step Frobenius, never unbounded $A = p^k B$.
]

#idea[
  Because every Nottingham automorphism $sigma_F in Aut_op("ring")(R_1)$ preserves exact leading valuations, (1) eliminates monomial-selection / cross-section routes at all quantifier ranks while (2)--(4) independently close purely valuation-invariant depth-$d$ and $forall$-stabilizer routes. Together, Theorems 2.2 and 2.3 establish a sharp analogy to decidable wild structures (such as the random graph or pseudofinite fields): $R_1$'s $IP + TP2$ wildness has resisted every natural arithmetic encoding, tilting the perfectoid fork noticeably toward *decidability of $Th(R_1)$ via a non-$NIP$ wild-inertia axiomatization*.
]

// ==================== SECTION 3 ====================
= Imperfect $Fp((t))$ Positive Structure: Ferocious Coarsening & the REL Wall (Waves 1 & 3)

Turning to imperfect $K = Fp((t))$ and its elementary extensions $N succ Fp((t))$, recall from Wave 1 why the Jahnke--Kartas #c("JK25") (Lemmas 4.1.1--4.1.2) small-different mechanism separates perfect from imperfect fields: over any perfect $(P, v)$, extracting #box[$p^r$-th] roots shrinks derivative valuations arbitrarily via $v_E ((f^((r)))'(u^(1\/p^r))) = v_E (f'(u)) \/ p^r -> 0$, making coarsening $(N_P, w)$ unramified and tame #lv, whereas by contrast, over imperfect $K = Fp((t))$ (where $t in.not K^p$), $X^p - t$ has identically zero derivative and the Artin--Schreier Hasse--Arf different floor strictly refutes $"Wild"_1$ on $(N, w)$ #lv.

Your key insight after Note v1 turned coarsening into a direct, non-circular test of $Fp(t)^h equiv Fp((t))$: because $Fp[t]_((t))$ is excellent, $H = Fp(t)^h$ is completely defectless, and any $aleph_1$-saturated $H^* succ Fp(t)^h$ has coarsened residue field $k_w (H^*) = Fp((t))$ *literally*---identical to $k_w (N)$ for $N succ Fp((t))$. Thus a "Ferocious AKE principle" for $(N, w)$ would immediately settle $Fp(t)^h equiv Fp((t))$, while any separator refutes it!

#theorem(title: "Coarsening Parity, Cartier Compatibility, & General Degree-" + $p$ + " Ferocity", tag: lv)[
  Let $(M, v)$ be any characteristic-$p$ Henselian valued field with maximal uniformizer $t$, $ZZ$-group $Gamma_v$, residue field $Fp$, and countable $t$-adic digit realization (capturing *both* nonstandard $N succ Fp((t))$ and $aleph_1$-saturated $H^* succ Fp(t)^h$), and set $w := v \/ ZZ v(t)$.
  + *Exact Coarsening Parity:* $(M, w)$ is Henselian, has completely divisible value group $Gamma_w = Gamma_v \/ ZZ v(t)$, satisfies $Ocal_w = Ocal_v [1\/t]$ and $mfrak_w = inter.big_(m >= 1) t^m Ocal_v$, and admits canonical ring isomorphisms $Ocal_v \/ (mfrak_w inter Ocal_v) tilde.equiv Fp[[t]]$ and $k_w tilde.equiv Fp((t))$ sending $res_w (t) |-> t$. Both $(N, w)$ and $(H^*, w)$ are completely $w$-defectless ($d_w = e_w = 1$) #pv.
  + *Cartier $lambda$-Orthogonality & Coefficient Fields:* Cartier coordinates $x = sum_(j=0)^(p-1) lambda_j (x)^p t^j$ satisfy $v(x) = min_j (p v(lambda_j (x)) + j)$, preserve $Ocal_v, Ocal_w, mfrak_w$, and commute with $res_w$. Although naive $mfrak_w$-adic Cohen lifting fails in $H^*$ ($mfrak_w^(p^n) = mfrak_w != 0$) and $Fp((t))\/Fp(t)$ has no separating transcendence basis, *Artin--Greenberg existential closure* #cs("Gre66", "Art69") lifts $Fp((t))$ into a $lambda$-closed coefficient field $sigma(Fp((t))) subset Ocal_(H^*, w)$ in any $(2^(aleph_0))^+$-saturated $H^*$ #pv, while every coefficient field mapping onto $k_w$ is automatically *relatively algebraically closed*.
  + *General Degree-$p$ Ferocious Derivative Non-Cancellation:* Every monic $f(Z) = Z^p + sum_(j=1)^(p-1) a_j Z^j - c in Ocal_w [Z]$ with $a_j in mfrak_w$ and $overline(c) in.not k_w^p$ is irreducible over $M$ (direct valuation Gauss lemma, no UFD needed). After a single $lambda_0$-shift making $v(c) in.not p Gamma_M$ (which preserves $a_j in mfrak_w$), any root $theta$ satisfies $p v_E (theta) = v(c)$, forcing all $p-1$ derivative summands $j a_j theta^(j-1)$ into *pairwise distinct cosets of $Gamma_M$* with *zero cancellation*:
    $ v_E (f' (theta)) = min_(1 <= j < p) (v(a_j) + (j - 1) v_E (theta)), wide w_E (f' (theta)) = min_(1 <= j < p) w(a_j) > 0. $
]

Neither $(N, w)$, nor $(H^*, w)$, nor even the Hahn field $Fp((t))((s^QQ))$ is *separably tame* in the sense of Kuhlmann--Pal #c("KP16") (which requires perfect $k_w$). Why can't one run a Kuhlmann-style Relative Embedding Lemma (REL) back-and-forth preserving $lambda$-closure? Beyond infinite Cartier-tree closure (where algebraic elements of $Fp(t)^h$ have finite-dimensional Christol orbit while transcendental $Fp((t))$ series have unbounded rank #pv), *naive REL fails outright because subfield defect disappears ambiguously into ferocity*:

#counterexample(title: "Explicit Ultraproduct Counterexample to Naive Ferocious REL & " + $forall exists$ + " Barrier")[
  + *Failure of Naive $lambda$-Closed REL* (#lv-raw finite-level arithmetic; #pv-raw ultraproduct): In a nonprincipal ultrapower $N = Fp((t))_Ucal$, consider the three elements (with $m = floor(n\/3)$)
    $ a_1^* := ((t^(-p) - t^(-1))^(p^n))_Ucal, quad a_2^* := (t^(-p^(n+1)))_Ucal, quad a_3^* := (t^(-p^(n+1)) + (t^(-1 - p^m))^(p^m))_Ucal, $
    together with their #box[$p^k$-th] roots $r_(i,k)^*$. All three have identical valuation, vanishing $j >= 1$ Cartier coordinates, and #box[$p^k$-root] ratios $r_(i,k)^* \/ r_(2,k)^* in 1 + mfrak_(N, w)$ for every fixed $k in NN$. Thus their Henselizations $F_1^((i)) := Fp((t))(r_(i,0)^*, r_(i,1)^*, dots)^h subset N$ are *pairwise isomorphic Henselian, #box[$lambda$-closed], #box[$p$-divisible-$Gamma_w$] valued subfields* with $k_w = Fp((t))$---yet their identical #box[defect-$p$] equation $Y^p - Y = a_i^*$ disappears inside $N$ in all *three* incompatible ways: *splitting* ($a_1^* in wp(N)$ via $z^* = (t^(-p^n))_Ucal$), *$w$-unramified* ($a_2^* equiv t^(-1) in.not wp(N)$), and *$w$-ferocious* ($a_3^* equiv t^(-1) + t^(-1-p^m)$)! Hence any valid Ferocious AKE back-and-forth must preserve *$v$-defectlessness + $lambda$-closure simultaneously*, directly meeting positive-characteristic local uniformization.
  + *Sharp $forall exists$ Separator Barrier for $Fp(t)^h$ vs. $Fp((t))$* (#lv-raw + #pv-raw): By Artin--Greenberg existential closure $Fp(t)^h scripts(prec)_exists Fp((t))$ (matching Anscombe--Fehm #c("AF16") on $Th_exists$ and Anscombe--Koenigsmann #c("AK14") for $emptyset$-definability of $Ocal$), every $forall exists$ sentence true in $Fp((t))$ holds automatically in $Fp(t)^h$. Any $forall exists$ separator must therefore hold on $Fp(t)^h$ and fail on a nonempty subset of $Fp((t))$ with *empty valuation interior*---unconditionally eliminating all Artin--Schreier predicates (proved valuation-clopen), Cartier-AS, ferocious irreducibility, and proper/projective witnesses (by compactness). Moreover, for any closed matrix, witnesses along $y_n -> y_0$ must have *unbounded pole depth* $v(arrow(x)_n) -> -oo$.
]

#block(breakable: false)[
  The same Hahn valuation machinery also cleanly settles *your Point 1 ($L^("eq")$ vs. $R_1^("eq")$)* from Note v1:
  #theorem(title: "Hahn Truncation-Ring Invariance --- Resolving Point 1 (" + $L^("eq")$ + " vs. " + $R_1^("eq")$ + ")", tag: lv)[
    For *any* valued field $(L, v)$ with $0 < v(t) < oo$ and *any* linearly ordered abelian group $G$, the Hahn series field $L((s^G))$ with composite lexicographic valuation $v^* = v compose v_s$ satisfies $Ocal_(v^*) \/ t Ocal_(v^*) tilde.equiv Ocal_v \/ t Ocal_v$, while every $g > 0$ in $G$ produces a strictly new coarse Archimedean class ($v^*(s^g) > v^*(a)$ for all $a in L^times$). Consequently, taking $L = Fp((t))^(perf, and)$ and $G = QQ^((kappa))$ gives $(L, v_t, t) prec (L((s^(QQ^((kappa))))), v^*, t)$ by Jahnke--Kartas AKE #c("JK25") (§§4.4--5.1) with *unchanged countable $R_1$* while $|Gamma|, |L\/Ocal_L|, |RV|, |Bal| >= kappa$: hence *none of $Gamma, L\/Ocal_L, RV, Bal$ is internal to $R_1$ inside $L^("eq")$* #pv.
  ]
]

// ==================== SECTION 4 ====================
= Imperfect $Fp((t))$ Negative Track: The Complete Four-Layer Kill Suite (Waves 1, 2, 4)

On the negative (undecidability) side over imperfect $K = Fp((t))$, every candidate strategy to define a Pheidas $p$-power predicate $H := \{t^(-p^k)\}$ or divisibility $v(a) divides v(b)$ was ruthlessly stress-tested against the *four benchmark spoof families*:
$ S_1 : t^(-m) med (p divides.not m), quad S_2 : (t^(-1) + wp(t^(-d)))^(p^k), quad S_3 : (1 + c t^(p^r)) t^(-p^n), quad S_4 : (t^(-p) + t^(-1))^(p^k). $
Across Waves 1, 2, and 4, *all four major negative-track layers*---abelian $W_1$/$W_2$, scale-locked nonlinear AS, non-abelian $2$-step Heisenberg, and arithmetic geometry (split-multiplicative Tate curves $E_a$ and rank-$2$ Drinfeld modules $phi_T$)---collapsed cleanly.

== Layer 1: Abelian $W_1, W_2$ Two-Scale Decoupling & Scale-Locked Nonlinear Kill (Waves 1--2)

Answering your mid-flight stress-tests on the giant Witt carry $S_1 (w_0, eta)$ (which genuinely breaks additivity, lift-invariance, and stabilizer subring closure in $R_y^((2)) := \{u in mfrak : (u y, 0) in wp_2 (W_2 (K))\}$ and injects poles of depth up to 188,160 in exact $F2((t))$ computations #pv!) and on rigid-step perturbations $v(delta) = v(y) + 1$ targeting Counterexample 1.2(1):

#theorem(title: "Abelian " + $W_1, W_2$ + " Two-Scale Decoupling, Rigid-Step Invariance, & Stratified-Cone Collapse", tag: lv)[
  Over $K = Fp((t))$ for every prime $p >= 2$:
  + *Abelian $W_1$ & $W_2$ Kernel Collapse:* At $W_1$, $R_y + R_z$ collapses uniformly on $K^p without Ocal$, and Two-Scale Reciprocal-Linear Decoupling defeats all bounded-depth $W_1$ moving-multiplier probes on $K^(p^6) without Ocal$. At $W_2$, $(y, 0) in.not wp_2 (W_2 (K))$ whenever $v(y) = -M < 0$ with $p^2 divides.not M$; for $y = y_0^(p^2), z = z_0^(p^2) in K^(p^2) without Ocal$ with $v(z) < v(y) = -p^2 m_0$, $(R_y^((2)) + R_z^((2))) mod mfrak^(p^2 m_0 + 1)$ collapses uniformly to an explicit $(p, m_0)$-only-dependent subset of $K^(p^2) mod mfrak^(p^2 m_0 + 1)$ (independent of $v(z)$ and all unit/higher digits of $y_0, z_0$).
  + *Decisive Kill of All 4 Coupled $W_2$ Equations on $K^(p^(12))$:* For any $y in K^(p^(12)) without Ocal$ and any fixed inner conductor bound $B >= 0$, there exists an outer commitment $u in K^(p^8)$ ($U = p^8 d_u$) such that for *any* four $W_2$-targets $beta_1, dots, beta_4$ of depth $<= B$, there exists $w = w_0 + eta^((1)) + eta^((2)) in K$ ($v(w) < v(u)$) solving all four equations simultaneously:
    $ [(w, 0)]_2 = [beta_1]_2, quad [(y w, 0)]_2 = [beta_2]_2, quad [(u^2 w^(-1), 0)]_2 = [beta_3]_2, quad [(y u^2 w^(-1), 0)]_2 = [beta_4]_2. $
  + *Rigid-Step Invariance ($v(delta) = 1 - M$) & Stratified-Cone Collapse on $R_(z^p)$:* Whenever $v(y_2 - y_1) >= D - M$ ($D >= 2$, covering $S_2$, $S_3$ with $r >= 1$, $S_4$ with $n >= 1$), the ultrametric shell $\{x : v(x - y_i) = 1 - M\}$ is literally identical, the joint image $\{([delta], [(y_2 + delta)^d - y_2^d])\}$ equals that of $y_1$ translated by $([y_1 - y_2], [y_1^d - y_2^d])$ (leaving all bounded-pole slices $B <= M$ invariant #pv), and all rigid-step zero-fibers are identically empty when $p divides M$. For $y = z^p in K^p without Ocal$ ($v(z) = -m$, leading coefficient $z_(-m) in Fp^times$) and $g(u) = c_d u^d + c_(d+1) u^(d+1) + dots in Fp[u]$ ($d >= 2, c_d in Fp^times, p divides.not d$), $\{[g(u) y] : u in R_y\}$ is an explicit *unit-invariant stratified cone* determined solely by $(p, d, m, c_d z_(-m))$ (independent of all $1 + mfrak$ unit digits of $z$ and all higher terms of $g$; bilinear pairing $u v z^p$ surjects onto the linear ray box for $m >= 2$; sharp outside $K^p$ via $y_("bad") = (1+t) t^(-12) in.not K^3$).
]

#idea[
  For (2), lifting *both* $w_0 = (zeta^(-p^2))^(p^2) = zeta^(-p^4)$ (at scale $alpha = 2 - 1\/(2p)$) and $eta^((1)) in K^(p^2)$ lets simultaneous Frobenius invariance $[F^2 (x)]_2 = [x]_2$ collapse the Swan conductor of the giant carry $S_1 (w_0, eta^((1)))$ by $p^2$, allowing a single positive-valuation linear perturbation $eta^((2))$ to clear the secondary residual with exact normalized margin $(3 p^2 - 5 p + 1)\/(2 p^2) >= 3\/8 > 0$ for all $p >= 2$. For (3), splitting $u = u_0^p + r in R_(z^p)$ forces $v(r) >= (p-1)m + 1$, turning $(u_0^p + r)^j z^p mod mfrak$ into a lower-triangular digit operator with nonzero diagonal $d c_d u_(0,a)^(d-1) c_0$.
]

#caveat[
  In (2), $B$ is fixed before choosing $u$; shifted collision-zone coordinates $(w - u, u - u^2 w^(-1))$ still collapse at $p = 2$ on paper ($N_2 = 5$, margin $17\/16 > 1$), while odd $p >= 3$ produces cross-terms outside the simple zero-perturbation lemma. In (3), $p divides.not d$ excludes leading terms like $u^2 + u^3$ at $p = 2$, and multi-degree slices $([u^2 y], [u^3 y])$ can separate spoofs if one coordinate is left *unbounded* at moving depth $Theta(m)$ (while collapsing whenever both have fixed bound $B << m$).
]

#block(breakable: false)[
  == Layer 2: Non-Abelian $2$-Step Heisenberg Over Imperfect $Fp((t))$ (Wave 4)

  Define the pure-ring #box[$2$-step] non-abelian Heisenberg predicate over $K = Fp((t))$ by
  $ Hcal_p (a, b, c) <==> exists z_1, z_2 in K, wide z_1^p - z_1 = a and z_2^p - z_2 = z_1 b + c, $
]
together with the self-coupled kernel $R_y^((Heis, 1)) := \{u in mfrak : Hcal_p (u y, y, 0)\}$ and the left/right bilinear radicals $Rad_L (y) := \{u in mfrak : forall v in mfrak, med Hcal_p (u y, v y, 0)\}$ and $Rad_R (y) := \{v in mfrak : forall u in R_y, med Hcal_p (u y, v y, 0)\}$. Non-abelian coupling achieves the *first genuine break of Wave 1--2 abelian unit-rigidity*---yet still collapses under Spoof 4, radical rigidity, and $4$-equation non-abelian two-scale decoupling:

#theorem(title: "Unit-Rigidity Break, Pure-Valuation Bilinear Radicals, & 4-Equation Two-Scale Kill", tag: lv)[
  Over $K = Fp((t))$ for every prime $p >= 2$:
  + *First Genuine Break of Same-Depth Unit-Rigidity --- Yet Spoof-4 Collision:* $R_y^((Heis, 1))$ is an $Fp$-subspace of $R_y$ containing $mfrak^(2d+1)$ ($d = -v(y)$), with $mfrak^(2d) subset.eq R_y^((Heis, 1)) <==> y in Fp^times + wp(K)$ (and at $p = 2$, diagonal $Hcal_2 (a, a, c) <==> (a, c) in wp_2 (W_2 (K))$). Like $W_2$, $R_y^((Heis, 1))$ breaks $Ocal$-lift invariance ($p = 2$: $t^(-2)$ vs. $t^(-2) + 1$); crucially, unlike *both* $W_1$ and $W_2$, it *breaks same-depth stabilizer rigidity* ($p = 3, d = 3$ and $p = 2, d = 4$: separating $H : t^(-d)$ from Spoof $S_3 : (1+t) t^(-d)$!). *Yet* Spoof $S_4$ collides identically with $H$: at $p = 3$, $R_(t^(-3) + t^(-1))^((Heis, 1)) = R_(t^(-3))^((Heis, 1))$ (and at $d = 9$, $S_2, S_4$ match $Stab(R_(t^(-9))^((Heis, 1)))$ #pv).
  + *Complete Pole-Depth Rigidity of Both Bilinear Radicals:* For every $y in K without Ocal$ of pole depth $d = -v(y) >= 1$, both bilinear radicals depend *exclusively* on $d$, erasing all unit-tail and Pheidas information:
    $ Rad_L (y) = mfrak^(2d), wide Rad_R (y) = cases(mfrak^d & quad (1 <= d <= p), mfrak^(d + floor((d-1)\/p) + 1) & quad (d > p)). $
  + *4-Equation Non-Abelian Two-Scale Decoupling on $K^(p^(10))$:* Uniformly for all primes $p >= 2$, every $y = y_0^(p^(10)) in K^(p^(10)) without Ocal$ ($d_0 = -v(y_0) >= 1$), and any fixed targets $c_1, c_2, c_3$ of pole depth $B < p d_0$, there exists a #box[$3$-stage] witness $w = w_0 + eta_1 + eta_2 + eta_3 in K$ ($v(w) = -(2 - 1\/p^2) d$) solving *all four* coupled non-abelian equations simultaneously:
    $ Hcal_p (w y, y, c_1), quad Hcal_p (w^(-1) y, y, c_2), quad Hcal_p (w y, w y, c_3), quad Hcal_p (w^(-1) y, w^(-1) y, 0). $
    Consequently, bounded-offset moving-multiplier Heisenberg bundles are *completely indistinguishable* across $H$ and all four benchmark spoof families ($S_1$--$S_4$).
]

#idea[
  Simultaneous Frobenius invariance $Hcal_p (a^(p^n), b^(p^n), c^(p^n)) <==> Hcal_p (a, b, c)$ and small-first-slot linearization ($p A - d >= 1$) decouple the reciprocal slots from the linear slots: at $v(w) = -(2 - 1\/p^2) d$, the reciprocal linearization margin is $(p^2 - p - 1) p^9 d_0 >= 1$ and the Eq. 1 / Eq. 3 cross-term immunities hold with huge positive margins ($>= 1264 d_0$ and $>= 880 d_0$) for every prime $p >= 2$.
]

#caveat[
  Theorem 4.2(3) requires bounded target depth $B < p d_0$; three genuinely non-abelian probes remain outside its scope: (i) cross-coupled $Hcal_p (w y, w^(-1) y, c_5)$ where neither slot is fixed, (ii) depth-$3$ nilpotent wild towers, and (iii) $forall exists$ stabilizer comparisons comparing $R_y^((Heis, 1))$ against $R_(y^p)^((Heis, 1))$ (exploiting the genuine $H$ vs. $S_3$ break of (1) to test whether $S_4$ can also be eliminated!).
]

== Layers 3 & 4: Arithmetic Geometry Sealed --- Split-Multiplicative Tate Curves $E_a$ & Rank-$2$ Drinfeld Modules $phi_T$ (Waves 1, 2, 4)

Could higher-dimensional or non-abelian arithmetic geometry over $Fp((t))$ escape the pure-field two-scale wall? Wave 1 first proved a *$Qp$ characteristic-independence litmus wall* on the split-multiplicative Tate curve $E_a : y^2 + x y = x^3 + a$ ($v(a) = n > 0$, including $p = 2, 3$): any characteristic-independent formula on $E_a$ that detects $v(a) divides v(b)$ in $Fp((t))$ would also do so in decidable $Qp$! Wave 2 then sealed off the genuinely characteristic-$p$, infinite-dimensional $p^k$-descent quotient $E_a (K)\/[p^k] E_a (K) tilde.equiv K^times \/ chevron.l (K^times)^(p^k), q(a) chevron.r$:

#theorem(title: "Split-Multiplicative Tate Curves " + $E_a$ + ": Unconditional " + $V_2, V_3$ + " Surjectivity & Node-Chart Closure", tag: lv)[
  + *All-Prime Frobenius & Unconditional Henselian $V_2, V_3$ Surjectivity:* Pure-field criteria determine the exact image of $F_p : E_a (K) -> E_(a^p) (K)$ for every prime $p$; over any Henselian valued field of characteristic $2$ or $3$, Verschiebung $V_2 : E_(a^2) (K) -> E_a (K)$ and $V_3 : E_(a^3) (K) -> E_a (K)$ are *unconditionally surjective across every stratum* (including singular midpoint $v(U) = n\/2$, $2$-torsion, and $E_a^0$).
  + *Zero-Error Characteristic-$2$ Node-Chart Descent Law:* On the entire singular tube $E_a^sing (K) tilde.equiv \{U in mfrak : v(U) < n\}$,
    $ P in [2] E_a (K) <==> U(P) in K^2 or a U(P) in K^2, $
    with *zero error term and zero Tate series*.
  + *Four N2 Closure Theorems:* For all primes $p$ and $k >= 1$, $(1+mfrak)\/(1+mfrak)^(p^k)$ is *completely uniform in $a$*, while $chevron.l q(a) chevron.r$ is blind to every modulus coprime to $p$: for inverse Tate series $q(J(s)) = s$, divisible vs. non-divisible pairs $(b_1 = J(t^(q r)), b_2 = J(t^(q r + p^k)))$ ($p divides.not q$; directly $b_1 = t^(q r), b_2 = t^(q r + 2^k)$ in char-$2$ node-chart descent) have indistinguishable $p^k$-descent and node-chart Artin--Schreier images, and the char-$2$ descent-AS annihilator ideal $Ann_2 (a) := \{z : forall P in E_a^sing inter [2]E_a, med z\/U(P) in wp(K)\}$ omits every square valuation in $(0, n)$ and collapses over $F2((t))$ to $mfrak^(2 floor((n-1)\/2) + 1)$ ($mfrak^n$ for $n$ odd, $mfrak^(n-1)$ for $n$ even #pv, pure Presburger!).
]

#caveat(title: "Answer to your Weierstrass-coordinate coupling caveat")[
  Against same-valuation Kummer spoofs $b_1 = t^n$ vs. $b_2 = t^n w^2$ ($w = 1 + t^r$), $U in K^2 or b_i U in K^2$ is identical on the same tube while $v(x(P_(b_2)(u)) - x(P_(b_1)(u))) > 2 r$, uniformly defeating every fixed-depth Weierstrass probe. Against distinct-valuation pairs $(t^(q r), t^(q r + 2^k))$, raw Weierstrass $x(P) = U + b_i\/U$ differs near the midpoint $v(u) approx m_1\/2$ (and higher $[4]E_a$ / char-$3$ $[3]E_a$ show principal-unit deviations in raw $U$)---yet because $x(P) = U + b\/U$ and those deviations are *fixed-degree algebraic functions of $(b, U)$* with no $n$-unbounded elliptic iteration, coupling them with AS simply lands back inside Theorem 4.1!
]

This left a *single* characteristic-$p$-only arithmetic-geometry escape hatch (completely nonexistent in characteristic $0$, hence bypassing the $Qp$ litmus wall): *rank-$2$ Drinfeld $Fp[T]$-modules* $phi_T (X) = theta X + g X^p + Delta X^(p^2)$ ($theta, Delta != 0$). Wave 4 proved an unexpected *exact structural collapse*: rank-$2$ Drinfeld modules do *not* escape $2$-step Heisenberg wild inertia---they factor straight into it across *all* of $K$!

#theorem(title: "Rank-2 Drinfeld Modules: Henselian Ore Factorization, All-" + $K$ + " Heisenberg Reduction, & Deep Erasure", tag: lv)[
  Over *any* Henselian valued field $(K, v)$ of characteristic $p$ (written in additive valuation $v$), consider $phi_T (X) = theta X + g X^p + Delta X^(p^2)$ with $theta, Delta != 0$:
  + *All-Prime Henselian Ore Factorization:* Throughout the split-slope Tate--Drinfeld regime $v(Delta) + p v(theta) > (p + 1) v(g)$ ($g != 0$, so $lambda := Delta theta^p \/ g^(p+1) in mfrak$), substituting $W = U^(-1)$ turns $lambda U^(p+1) - U + 1 = 0$ into monic $W^(p+1) - W^p + lambda = 0$ with $f'(1) = 1$, yielding a unique unit $U in 1 + mfrak$ ($v(U - 1) = v(lambda)$) and an exact Ore factorization $phi_T = psi_2 compose psi_1$ in $K\{tau\}$ with $psi_1 (X) = gamma X + X^p$ ($gamma = (theta\/g) U$) and $psi_2 (Y) = alpha Y + Delta Y^p$ ($alpha = g\/U$).
  + *Exact All-$K$ Reduction to $2$-Step Heisenberg:* Whenever both Ore factors split ($-gamma = c_1^(p-1)$, $-alpha\/Delta = c_2^(p-1)$), for *every* $y in K$ (including arbitrarily deep poles and the entire intermediate band!),
    $ y in phi_T (K) <==> exists Z_2, Z_1 in K, med (wp(Z_2) = y\/(Delta c_2^p) and wp(Z_1) = M dot.c Z_2) <==> Hcal_p (y\/(Delta c_2^p), M, 0), $
    where the connecting multiplier $M := c_2 \/ c_1^p$ satisfies $M^(p-1) = (lambda U^(p+1))^(-1) = (U - 1)^(-1)$, the *exact* char-$2$ rational identity $M - (g^3\/(Delta theta^2) + 1) = lambda U^4 in mfrak$, and for odd $p >= 3$ (with $lambda = mu^(p-1)$) the Henselian bound $v(M - zeta mu^(-1)) >= (p - 2) v(mu) > 0$ ($zeta^(p-1) = 1$, hence $M - zeta mu^(-1) in wp(K)$).
  + *Deep $Ocal_K$-Slice $Delta$-Erasure & Spoof Collapse ($v(g) = 0, v(theta) > 0, v(Delta) > (p\/(p-1)) v(theta)$):*
    - *All-prime non-split $psi_2$ erasure:* Whenever $-g\/Delta in.not (K^times)^(p-1)$, $phi_T (K) inter Ocal_K = g dot.c op("range")((theta\/g) X + X^p) inter Ocal_K$ is *100% independent of $Delta$* (making divisible vs. non-divisible pairs like $Delta_1 = t^(q r), Delta_2 = t^(q r + 1)$ over $F3((t))$ pointwise indistinguishable on $Ocal_K$!).
    - *Exact char-$2$ formula & Carlitz erasure:* For every $y in Ocal_K$,
      $ y in phi_T (K) <==> g y\/theta^2 in wp_2 (K) or g y\/theta^2 + g^3\/(Delta theta^2) + 1 in wp_2 (K). $
      Thus AS-equivalent shifts $g^3\/(Delta_1 theta^2) - g^3\/(Delta_2 theta^2) in wp_2 (K)$ have *identical* $Ocal_K$-images and full $T$-torsion status; and whenever $g^3\/(Delta theta^2) + 1 in.not theta^(-2) Ocal_K + wp_2 (K)$, $Delta$ is erased completely ($phi_T (K) inter Ocal_K = (theta^2\/g) wp_2 (K) inter Ocal_K$).
  + *Non-Split / Supersingular Single-Slope Valuation Rigidity:* Whenever $(p+1) v(g) > v(Delta) + p v(theta)$ (including $g = 0$) and $(p^2 - 1) divides.not (v(theta) - v(Delta))$ in $Gamma$, $phi_T$ has zero $T$-torsion, exact valuation monotonicity $v(phi_T (X)) = min(v(theta) + v(X), med v(Delta) + p^2 v(X))$, full open Hensel disk $(p^2 - 1) v(y) + v(Delta) > p^2 v(theta)$, and pure Presburger mod-$p^2$ valuation congruence $v(phi_T (X)) = v(Delta) + p^2 v(X)$ outside the disk.
]

#idea[
  Theorem 4.4(2) seals the entire arithmetic-geometry flank in one conceptual stroke: split rank-$2$ Drinfeld actions *are* $2$-step Heisenberg predicates across all of $K$ (including every pole depth), so every Drinfeld probe either collapses on $Ocal_K$ via (3), becomes valuationally rigid via (4), or lands strictly inside Theorem 4.2! _(Computational probes confirm that iterated $phi_(T^2)$ likewise collapses on $Ocal_K$ with trivial stabilizer $F2 + mfrak^(2a+1)$ #pv.)_
]

// ==================== SECTION 5 ====================
= Corrections to Note v1, Post-Wave-5 Frontiers, & Questions for Reaction

== Two Corrections to Note v1 (Errata Summary)

We are grateful for the sharp catches you flagged in Note v1; both Laurent-series / perfectoid corrections are cleanly resolved and built into the theorems above:

#block(
  width: 100%,
  inset: (x: 9pt, y: 6pt),
  stroke: 0.6pt + rgb("#8c2f39"),
  fill: rgb("#fdf9f9"),
  radius: 2.5pt,
  breakable: false,
)[
  + *Erratum 1 --- $L^("eq")$ vs. $R_1^("eq")$ (Note v1 Prop. 1.7(3)):* Note v1 overstated that countable ball-internality puts a hypothetical countable copy $K_0 equiv Fp((t))$ inside $R_1^("eq")$ rather than $L^("eq")$. *Correction:* By Theorem 3.3 ($L prec L((s^(QQ^((kappa)))))$ with unchanged countable $R_1$), *none* of $Gamma, L\/Ocal_L, RV, Bal$ is internal to $R_1$ inside $L^("eq")$. Three levels must stay strictly separate: (i) *inside $L^("eq")$*, $0$-dimensional imaginaries depend on both $R_1$ and $Gamma$; (ii) *as a standalone pure ring*, whether $R_1^("eq")$ interprets $ZZ[1\/p]$ or a countable $K_0 equiv Fp((t))$ remains genuinely open (though as an abstract abelian group forgetting valuation/module structure, $L\/Ocal_L tilde.equiv L\/wp(L)$ is interpretable in $R_1$); (iii) *at the Turing-degree level*, the Six-Way Equivalence $Th_(Lval(t))(L) equivT Th_(Lring)(R_1)$ is unaffected because $Th_(Loag)(ZZ[1\/p], 1)$ is independently decidable.
  + *Erratum 2 --- Witt Carry vs. Frobenius Invariance in $W_2$ (Note v1 Question N1):* Note v1 loosely remarked that the Witt carry $S_1$ breaks $[x^p] = [x]$ in $W_2 (K)\/wp_2 (W_2 (K))$. *Correction:* Simultaneous Frobenius invariance $[F(x)]_2 = [x]_2$ holds *verbatim* in $W_2 (K)\/wp_2 (W_2 (K))$ (since $F(x) -_(W_2) x = wp_2 (x)$ by definition!). What $S_1 (w_0, eta)$ actually breaks is *additive superposition* of first-coordinate lifts: $(w_0 + eta, 0) = (w_0, 0) +_(W_2) (eta, 0) -_(W_2) (0, S_1 (w_0, eta))$. (Ironically, it is precisely $[F^2 (x)]_2 = [x]_2$ that powers the kill of $W_2$ in Theorem 4.1(2)!)
]

== The Exact Surviving Post-Wave-5 Frontiers & Three Questions for Your Reaction

After five waves, the two overarching problems have sharpened into three concrete, narrow open frontiers:
+ *Frontier A --- Perfectoid / $R_1$ Complete Axiomatization vs. Purely Valuation-Invariant $Sigma_3\/Pi_3$ Scaling:* With all finite Witt lengths $W_n$ ($n >= 1$) completely tamed over $L$ (Theorem 1.1), open-ball nonlinear Heisenberg curves tamed into finite unions of affine subspaces (Theorem 1.4), and Nottingham automorphisms + depth-$d$ washout + density + $forall$-stabilizers sealing every natural Pheidas encoding in $R_1$ (Theorem 2.3), the evidence on the perfectoid fork now tilts noticeably toward *decidability of $Th(R_1)$ via a non-$NIP$ axiomatization* (combining Presburger valuation axioms for $[0, 1) inter ZZ[1\/p]$, semiperfection, and an effective wild-inertia / Moore / Heisenberg ray-existence schema). The *sole* surviving negative escape inside $R_1$ is a purely valuation-invariant, non-stabilizer, higher-alternation ($Sigma_3\/Pi_3$) formula defining $v(x) = p^k v(y)$ without selecting monomials or bounded cross-sections.
+ *Frontier B --- Nonlinear Coupled Curves & Leibniz Normal Form Over Perfect $L$:* Completing Theorem 1.4 on the two remaining open edges: (i) Leibniz normal-form reduction of general $(f_1, f_2, f_3)$ modulo $wp(L[X] z_1)$ in the uncollapsed nonlinear regime, and (ii) two simultaneous uncollapsed nonlinear Artin--Schreier curves via iterated Chord-Newton (plus multivariable $W_n$ varieties).
+ *Frontier C --- Imperfect $Fp((t))$ Dual Knife-Edge:* On the *negative side*, testing $forall exists$ stabilizer comparisons $R_y^((Heis, 1))$ vs. $R_(y^p)^((Heis, 1))$ (leveraging the genuine $H$ vs. $S_3$ unit-rigidity break of Theorem 4.2(1) to test whether $S_4$ can also be eliminated), cross-coupled $Hcal_p (w y, w^(-1) y, c_5)$, and depth-$3$ nilpotent wild towers. On the *positive side*, determining whether a defectless-in-$N$ $lambda$-closed closure condition restores REL past Counterexample 3.2(1) (Kuhlmann's local uniformization program), or whether a concrete $exists forall exists$ non-Christol sentence separates $Fp(t)^h$ from $Fp((t))$.

We would be deeply grateful for your instinct on three focused questions:

#openq("Q1", "Non-NIP Axiomatization of " + $Th(R_1)$ + " vs. Purely Valuation-Invariant " + $Sigma_3\/Pi_3$ + " Coding")[
  Given that $R_1$ (and $L = Fp((t))^(perf, and)$) carries explicit existential $IP + TP2$ (Theorem 2.2), yet all finite-length coupled $W_n$ systems linearize over $L$ (Theorem 1.1) and Nottingham automorphisms, depth-$d$ washout, density, and $forall$-stabilizers collapse every natural Pheidas route in $R_1$ (Theorem 2.3): do you see a plausible effective *non-$NIP$* axiom schema for $Th_(Lring)(R_1)$ (analogous to pseudofinite fields or PAC/wildly ramified models), or a purely valuation-invariant $Sigma_3\/Pi_3$ formula in $R_1$ that could still capture $v(x) = p^k v(y)$?
]

#openq("Q2", "Defectless " + $lambda$ + "-Closed REL vs. 3-Quantifier Separators for " + $Fp(t)^h equiv Fp((t))$)[
  Given Coarsening Parity (Theorem 3.1), our 3-mode ultraproduct counterexample to naive $lambda$-closed REL (Counterexample 3.2(1)), and the $forall exists$ empty-interior/unbounded-pole barrier (Counterexample 3.2(2)): do you see a natural valuation-theoretic closure condition stronger than $lambda$-closure that restores REL without full char-$p$ local uniformization, or do you expect $Fp(t)^h equiv.not Fp((t))$ at $>= 3$ quantifier alternations?
]

#openq("Q3", "Exploiting the Wave-4 Non-Abelian Unit-Rigidity Break Over Imperfect " + $Fp((t))$)[
  With abelian $W_1, W_2$, Tate curves $E_a$, and rank-$2$ Drinfeld modules $phi_T$ all closed (Theorems 4.1, 4.3, 4.4), the *only* place where imperfect $Fp((t))$ broke unit-rigidity is the non-abelian Heisenberg kernel $R_y^((Heis, 1))$ separating $H$ from $S_3$ (Theorem 4.2(1)). Do you view $forall exists$ stabilizer comparisons across $(y, y^p)$ or depth-$3$ nilpotent wild towers as a viable breach of $S_4$, or do you expect higher-depth two-scale Frobenius decoupling to close them as well?
]

#v(0.22em)

// ==================== BIBLIOGRAPHY ====================
#heading(level: 1, numbering: none)[References]
#set text(size: 8.5pt)
#set par(leading: 0.52em, spacing: 0.34em)

#let refrow(key, body) = (
  [*[#key]*#label("ref-" + key)],
  body,
)

#grid(
  columns: (4.4em, 1fr),
  column-gutter: 0.45em,
  row-gutter: 0.34em,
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
)
